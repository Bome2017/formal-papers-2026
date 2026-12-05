module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Argyrios Gerogiannis,
   Subhonmesh Bose, Venugopal V. Veeravalli, "Learning Where to Look: UCB-Driven Controlled
   Sensing for Quickest Change Detection", arXiv:2603.28563 (v1),
   https://arxiv.org/abs/2603.28563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28563.PAUCBCuSum

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density

/-!
# Repaired Lemma 4 and First-Order Asymptotic Bounds for PA-UCB-CuSum

This module formalizes the optimal affected arm set $\mathcal{A}^*$, the repaired finite-window
expected detection delay upper bound (Lemma 4), and the repaired first-order asymptotic
$\mathrm{WADD}$ bounds and optimality corollaries (Theorem 2) for the Per-Action UCB-CuSum
($\mathrm{PA\text{-}UCB\text{-}CuSum}$) procedure from Section 3.2 and Appendix B of *Learning
Where to Look: UCB-Driven Controlled Sensing for Quickest Change Detection* (`arXiv:2603.28563v1`).

## Main declarations

* `Papers.arxiv_2603_28563.optimalAffectedArms`, `Papers.arxiv_2603_28563.blockArmLLR`:
  set of affected arms maximizing $D(f_{a,1} \,\|\, f_{a,0})$ and window-aggregated per-arm
  log-likelihood ratio sums.
* `Papers.arxiv_2603_28563.lemma4_delay_zero_le_of_twoSided`,
  `Papers.arxiv_2603_28563.lemma4_delay_zero_le`,
  `Papers.arxiv_2603_28563.lemma4_delay_zero_le_of_unique`: repaired immediate-change expected
  delay upper bounds accounting for optimal-arm tie multiplicity
  $m_{\mathrm{opt}} = |\mathcal{A}^*|$ and two-variance sub-Gaussian regret.
* `Papers.arxiv_2603_28563.paUcbCuSum_asymptotic_bound_general`,
  `Papers.arxiv_2603_28563.paUcbCuSum_asymptotic_optimality_of_unique`,
  `Papers.arxiv_2603_28563.paUcbCuSum_eventually_bound_general`,
  `Papers.arxiv_2603_28563.paUcbCuSum_eventually_optimality_of_unique`,
  `Papers.arxiv_2603_28563.paUcbCuSum_tendsto_max_ratio_general`,
  `Papers.arxiv_2603_28563.paUcbCuSum_tendsto_max_ratio_of_unique`: repaired asymptotic
  $\mathrm{WADD}$ bounds for general affected sets $\mathcal{A}$ and exact first-order
  optimality when $\mathcal{A}^*$ is a singleton.

## Source correspondence

From `arxiv.tex` (`arXiv:2603.28563v1`):

* Section 3.2 and Appendix B:
  `optimalAffectedArms`, `lemma4_delay_zero_le_of_twoSided`, `lemma4_delay_zero_le`,
  `lemma4_delay_zero_le_of_unique`, `paUcbCuSum_asymptotic_bound_general`,
  `paUcbCuSum_asymptotic_optimality_of_unique`, and filter-limit corollaries.

## Formalization Notes

In `arxiv.tex` (`arXiv:2603.28563v1`, Section 3.2 and Appendix B):

1. **Multiplicity of optimal affected arms**: Lemma 4 maximizes over $a \in [K]$ rather than
   $a \in \mathcal{A}$ and treats $a^*$ as unique. When
   $\mathcal{A}^* = \{a \in \mathcal{A} : D(f_{a,1} \,\|\, f_{a,0}) = I_{\mathcal{A}}\}$ has
   cardinality $m_{\mathrm{opt}} = |\mathcal{A}^*| \ge 2$, UCB splits pulls across $\mathcal{A}^*$,
   dividing the per-arm drift lower bound by $m_{\mathrm{opt}}$ and scaling the asymptotic
   $\mathrm{WADD}$ upper bound by $m_{\mathrm{opt}}$.
2. **Unaffected-arm variance proxy and second-moment cross-terms**: Unaffected arms $a \notin
\mathcal{A}$ follow $f_{a,0}$
   with two-sided sub-Gaussian proxy $v' \ge v$. Dropping indicators on off-diagonal LLR products
   in Lemma 4 is invalid when the product is negative; Cauchy–Schwarz directly yields
   $\mathbb{E}[(Y_{a^*, i})^2 \mid \mathcal{G}_{i-1}] \le W^2 (v + I_{\mathcal{A}}^2)$.
   Equations `(36)`–`(38)` also contain an index typo writing $A_i = a^*$ for $A_j = a^*$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2603_28563

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

/-! ### Optimal Affected Arms, Repaired Lemma 4, and Repaired Theorem 2 -/

section RepairedLemma4AndTheorem2

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

/-- Subset of optimal affected arms
$\mathcal{A}^* = \{a \in \mathcal{A} : D(f_{a,1} \| f_{a,0}) = I_{\mathcal{A}}\}$. -/
noncomputable def optimalAffectedArms (M : BanditQCDModel α K) (A_set : Finset (Fin K)) :
    Finset (Fin K) :=
  @Finset.filter _ (fun a ↦ M.klDiv a = M.maxKL A_set) (Classical.decPred _) A_set

/-- Definitional equation for `optimalAffectedArms`. -/
theorem optimalAffectedArms_def (M : BanditQCDModel α K) (A_set : Finset (Fin K)) :
    optimalAffectedArms M A_set =
      @Finset.filter _ (fun a ↦ M.klDiv a = M.maxKL A_set) (Classical.decPred _) A_set := rfl

@[simp] theorem mem_optimalAffectedArms (M : BanditQCDModel α K) (A_set : Finset (Fin K))
    (a : Fin K) :
    a ∈ optimalAffectedArms M A_set ↔ a ∈ A_set ∧ M.klDiv a = M.maxKL A_set := Finset.mem_filter

/-- `optimalAffectedArms M A_set` is a subset of `A_set`. -/
theorem optimalAffectedArms_subset (M : BanditQCDModel α K) (A_set : Finset (Fin K)) :
    optimalAffectedArms M A_set ⊆ A_set := Finset.filter_subset _ A_set

/-- When `A_set` is nonempty, `optimalAffectedArms M A_set` is nonempty. -/
theorem optimalAffectedArms_nonempty (M : BanditQCDModel α K) {A_set : Finset (Fin K)}
    (hA : A_set.Nonempty) : (optimalAffectedArms M A_set).Nonempty := by
  obtain ⟨a, ha, hkl⟩ := M.exists_eq_maxKL hA
  exact ⟨a, (mem_optimalAffectedArms M A_set a).mpr ⟨ha, hkl⟩⟩

/-- When `A_set` is nonempty, `(optimalAffectedArms M A_set).card ≥ 1`. -/
theorem one_le_card_optimalAffectedArms (M : BanditQCDModel α K) {A_set : Finset (Fin K)}
    (hA : A_set.Nonempty) : 1 ≤ (optimalAffectedArms M A_set).card :=
  (optimalAffectedArms_nonempty M hA).card_pos

/-- Characterization of `M.armGap A_set a = 0` via membership in `optimalAffectedArms M A_set`. -/
theorem armGap_eq_zero_iff_mem_optimalAffectedArms {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} (hA : A_set.Nonempty) (a : Fin K) :
    M.armGap A_set a = 0 ↔ a ∈ optimalAffectedArms M A_set := by
  rw [M.armGap_def, sub_eq_zero, mem_optimalAffectedArms]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hkl⟩ ↦ by rw [M.armMean_of_mem ha, hkl]⟩
  by_cases ha : a ∈ A_set
  · rw [M.armMean_of_mem ha] at h; exact ⟨ha, h.symm⟩
  · rw [M.armMean_of_notMem ha] at h
    have hneg : -M.revKlDiv a < 0 := neg_lt_zero.mpr (hsub.revKlDiv_pos a)
    have hpos : 0 < M.maxKL A_set := M.maxKL_pos hA hsub.klDiv_pos; linarith

/-- Characterization of `0 < M.armGap A_set a` via non-membership in `optimalAffectedArms`. -/
theorem armGap_pos_iff_notMem_optimalAffectedArms {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} (hA : A_set.Nonempty) (a : Fin K) :
    0 < M.armGap A_set a ↔ a ∉ optimalAffectedArms M A_set := by
  rw [← armGap_eq_zero_iff_mem_optimalAffectedArms hsub hA a]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (hsub.armGap_nonneg hA a) (Ne.symm h)⟩

/-- When `a_star ∈ A_set` strictly dominates all other arms in `A_set`,
`M.maxKL A_set = M.klDiv a_star` and `optimalAffectedArms M A_set = {a_star}`. -/
theorem optimalAffectedArms_eq_singleton_of_unique (M : BanditQCDModel α K)
    {A_set : Finset (Fin K)} {a_star : Fin K} (ha_star : a_star ∈ A_set)
    (hunique : ∀ a ∈ A_set, a ≠ a_star → M.klDiv a < M.klDiv a_star) :
    M.maxKL A_set = M.klDiv a_star ∧ optimalAffectedArms M A_set = {a_star} := by
  have hA : A_set.Nonempty := ⟨a_star, ha_star⟩
  have hmax : M.maxKL A_set = M.klDiv a_star := by
    refine le_antisymm ?_ (M.le_maxKL ha_star)
    rw [M.maxKL_of_nonempty hA]; refine Finset.sup'_le hA _ fun a ha ↦ ?_
    by_cases h : a = a_star; · rw [h]
    · exact (hunique a ha h).le
  refine ⟨hmax, ?_⟩; ext a; simp only [mem_optimalAffectedArms, Finset.mem_singleton, hmax]
  refine ⟨fun ⟨ha, hkl⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨ha_star, rfl⟩⟩
  by_contra hne; exact (hunique a ha hne).ne hkl

/-- Window-aggregated per-arm log-likelihood ratio sum
$Y_{a, i}^A = \sum_{j = i W}^{(i + 1) W - 1} \mathbb{I}\{A_j = a\} \mathrm{LLR}(a, X_{a, j})$. -/
noncomputable def blockArmLLR (M : BanditQCDModel α K) (A : ControlPolicy α K) (W : ℕ)
    (a : Fin K) (i : ℕ) (ω : SampleSpace α K) : ℝ :=
  ∑ j ∈ Finset.Ico (i * W) ((i + 1) * W), if A.action j ω = a then M.llr a (ω (j, a)) else 0

/-- Definitional equation for `blockArmLLR`. -/
theorem blockArmLLR_def (M : BanditQCDModel α K) (A : ControlPolicy α K) (W : ℕ)
    (a : Fin K) (i : ℕ) (ω : SampleSpace α K) :
    blockArmLLR M A W a i ω =
      ∑ j ∈ Finset.Ico (i * W) ((i + 1) * W),
        if A.action j ω = a then M.llr a (ω (j, a)) else 0 := rfl

private lemma blockArmLLR_paUcbCuSumPolicy_shift (M : BanditQCDModel α K) [NeZero K] {v : ℝ}
    {W : ℕ} (hW : 1 ≤ W) (a : Fin K) (i : ℕ) (ω : SampleSpace α K) :
    blockArmLLR M (paUcbCuSumPolicy M v W) W a i ω =
      blockArmLLR M (paUcbCuSumPolicy M v W) W a 0 (shiftSample (i * W) ω) := by
  simp only [blockArmLLR_def, zero_mul, zero_add, one_mul, Nat.Ico_zero_eq_range]
  have hico : Finset.Ico (i * W) ((i + 1) * W) = Finset.Ico (0 + i * W) (W + i * W) := by
    rw [zero_add, Nat.add_mul, one_mul, Nat.add_comm]
  rw [hico, ← Finset.sum_Ico_add'
    (fun j ↦ if (paUcbCuSumPolicy M v W).action j ω = a then M.llr a (ω (j, a)) else 0)
    0 W (i * W), Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hact : (paUcbCuSumPolicy M v W).action (r + i * W) ω =
      (paUcbCuSumPolicy M v W).action r (shiftSample (i * W) ω) := by
    rw [Nat.add_comm r (i * W)]; simp only [paUcbCuSumPolicy_action]
    exact (restartedUCB_shift v (by omega : 0 < W) _ i r ω).trans
      (restartedUCB_congr v W (fun a' k ↦ by simp [shiftSample_apply, Nat.add_comm]) r)
  rw [hact]
  simp only [shiftSample_apply, Nat.add_comm r (i * W)]

private lemma paCuSumStat_ge_add_sum_Ico (M : BanditQCDModel α K) (A : ControlPolicy α K)
    {m₀ n : ℕ} (hmn : m₀ ≤ n) (a : Fin K) (ω : SampleSpace α K) :
    paCuSumStat M A m₀ a ω +
      (∑ j ∈ Finset.Ico m₀ n, if A.action j ω = a then M.llr a (ω (j, a)) else 0) ≤
      paCuSumStat M A n a ω := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, paCuSumStat_succ]; split_ifs with ha
    · linarith [le_max_left (paCuSumStat M A k a ω) 0]
    · linarith

private lemma partialSumProcess_blockArmLLR_le_paCuSumStat (M : BanditQCDModel α K)
    (A : ControlPolicy α K) (W k : ℕ) (a : Fin K) (ω : SampleSpace α K) :
    partialSumProcess (blockArmLLR M A W a) k ω ≤ paCuSumStat M A (k * W) a ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [partialSumProcess_succ]
    have hstep := paCuSumStat_ge_add_sum_Ico M A (Nat.mul_le_mul_right W (Nat.le_succ k)) a ω
    change partialSumProcess (blockArmLLR M A W a) k ω + blockArmLLR M A W a k ω ≤ _
    rw [blockArmLLR_def]; linarith

private lemma finset_pigeonhole_average {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {B : ℝ} (hsum : B ≤ ∑ x ∈ s, f x) :
    ∃ x ∈ s, B / (s.card : ℝ) ≤ f x := by
  by_contra hall; push Not at hall
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hlt : ∑ x ∈ s, f x < ∑ _ ∈ s, (B / (s.card : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hs hall
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ B hcard.ne'] at hlt; linarith

/-- Pigeonhole pull-count lower bound on `optimalAffectedArms M A_set`: in block `0`, there exists
an optimal affected arm `a_star ∈ optimalAffectedArms M A_set` whose expected pull count is at
least `(W - ∑_{a : Δ_a > 0} (2 + (8 v_a + 16 v log W) / Δ_a²)) / |A*|`. -/
theorem exists_optimalAffectedArm_expected_pullCount_ge [NeZero K] {M : BanditQCDModel α K}
    {v v' : ℝ} (hsub : HasSubgaussianLLR M v) (htwo : HasTwoSidedSubgaussianLLR M v')
    {W : ℕ} (hW : 1 ≤ W) {A_set : Finset (Fin K)} (hA : A_set.Nonempty) :
    let A := paUcbCuSumPolicy M v W
    let v_arm : Fin K → ℝ := fun a ↦ if a ∈ A_set then v else v'
    let S_sub := @Finset.filter _ (fun b ↦ 0 < M.armGap A_set b) (Classical.decPred _) Finset.univ
    ∃ a_star ∈ optimalAffectedArms M A_set,
      ((W : ℝ) - ∑ a ∈ S_sub,
        (2 + (8 * v_arm a + 16 * v * Real.log (W : ℝ)) / (M.armGap A_set a) ^ 2)) /
        ((optimalAffectedArms M A_set).card : ℝ) ≤
        ∫ ω, (pullCount (fun i ↦ A.action i ω) 0 W a_star : ℝ) ∂(M.postLaw 0 A_set) := by
  classical
  intro A v_arm S_sub
  let P := M.postLaw 0 A_set
  let R : Fin K → ℕ → SampleSpace α K → ℝ := fun a t ω ↦ M.llr a (ω (t, a))
  have hv_arm : ∀ a, 0 ≤ v_arm a := fun a ↦ by
    dsimp only [v_arm]; split_ifs; exacts [hsub.nonneg_v, htwo.nonneg_v]
  have hA_meas : ∀ t, Measurable[fullFiltration α K t] (A.action t) :=
    fun t ↦ (A.adapted t).mono (A.filtration_le_fullFiltration t) le_rfl
  have hR_meas : ∀ a t, Measurable[fullFiltration α K (t + 1)] (R a t) := by
    intro a t
    have hcoord : Measurable[fullFiltration α K (t + 1)]
        (fun ω : SampleSpace α K ↦ ω (t, a)) := by
      rw [fullFiltration_eq_blockSigma]
      exact TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun (q : ℕ × Fin K) (ω : SampleSpace α K) ↦ ω q)
        (S := {q : ℕ × Fin K | q.1 < t + 1}) (i := (t, a))
        (Set.mem_ofPred_eq.mpr (Nat.lt_succ_self t))
    exact (M.measurable_llr a).comp hcoord
  have hindep : ∀ a t, Indep (fullFiltration α K t)
      (MeasurableSpace.comap (R a t) inferInstance) P := by
    intro a t
    have hleft : MeasurableSpace.comap (R a t) inferInstance ≤
        MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (t, a)) inferInstance := by
      change MeasurableSpace.comap ((M.llr a) ∘ fun ω : SampleSpace α K ↦ ω (t, a)) inferInstance ≤
        _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (M.measurable_llr a).comap_le
    exact (indep_of_indep_of_le_left
      (indep_coord_fullFiltration_postLaw M 0 A_set t a) hleft).symm
  have hsg : ∀ a t, HasSubgaussianMGF (fun ω ↦ R a t ω - M.armMean A_set a)
      ⟨v_arm a, hv_arm a⟩ P := by
    intro a t; by_cases ha : a ∈ A_set
    · have hmap : HasSubgaussianMGF (fun x ↦ M.llr a x - M.klDiv a)
          ⟨v, hsub.nonneg_v⟩ (P.map (fun ω : SampleSpace α K ↦ ω (t, a))) := by
        rw [M.postLaw_map_eval 0 A_set t a, ite_eq_left ⟨Nat.zero_le t, ha⟩]
        exact hsub.hasSubgaussianMGF_postMeasure a
      simpa [R, v_arm, ha, M.armMean_of_mem ha, Function.comp_def] using
        hmap.of_map (Y := fun ω : SampleSpace α K ↦ ω (t, a))
          (measurable_pi_apply (t, a)).aemeasurable
    · simpa [R, v_arm, ha] using htwo.hasSubgaussianMGF_obs_postLaw (Nat.zero_le t) A_set a
  have hA_ucb : ∀ t < W, ∀ ω,
      A.action t ω = ucbStep v W (windowHist (fun i ↦ A.action i ω)
        (fun i ↦ R (A.action i ω) i ω) 0 t) := by
    intro t ht ω; change restartedUCB v W R t ω = _
    rw [restartedUCB_eq_ucbTrajectory_of_lt v W R ht ω,
      ucbTrajectory_eq_ucbWindowAction, ucbWindowAction_def]
    congr 1; simp only [windowHist_def, zero_add]
    refine List.map_congr_left fun k hk ↦ ?_
    have hk_eq : ucbTrajectory v W R 0 k ω = A.action k ω :=
      (restartedUCB_eq_ucbTrajectory_of_lt v W R ((List.mem_range.mp hk).trans ht) ω).symm
    simp only [Nat.sub_zero, hk_eq]
  obtain ⟨a₀, ha₀_opt⟩ := optimalAffectedArms_nonempty M hA
  have ha₀_mem : a₀ ∈ A_set := optimalAffectedArms_subset M A_set ha₀_opt
  have ha₀_mean : M.armMean A_set a₀ = M.maxKL A_set := by
    rw [M.armMean_of_mem ha₀_mem, (mem_optimalAffectedArms M A_set a₀).mp ha₀_opt |>.2]
  have hsub_bound : ∀ a ∈ S_sub,
      ∫ ω, (pullCount (fun i ↦ A.action i ω) 0 W a : ℝ) ∂P ≤
        2 + (8 * v_arm a + 16 * v * Real.log (W : ℝ)) / (M.armGap A_set a) ^ 2 := by
    intro a ha
    have hΔ_pos : 0 < M.armGap A_set a := (Finset.mem_filter.mp ha).2
    have hΔ_eq : M.armMean A_set a₀ - M.armMean A_set a = M.armGap A_set a := by
      rw [ha₀_mean, M.armGap_def]
    have hmgf : ∀ a' t (θ : ℝ),
        ∫ ω, Real.exp (θ * (R a' t ω - M.armMean A_set a')) ∂P ≤
          Real.exp (v_arm a' / 2 * θ ^ 2) := by
      intro a' t θ
      have h1 := (hsg a' t).mgf_le θ; rw [ProbabilityTheory.mgf] at h1
      exact h1.trans_eq (by
        change Real.exp (v_arm a' * θ ^ 2 / 2) = Real.exp (v_arm a' / 2 * θ ^ 2); congr 1; ring)
    have hbound := ucb_pullCount_subopt_le_two_var (a_star := a₀) hW hsub.nonneg_v hv_arm hA_meas
      hR_meas hindep (fun a' t θ ↦ (hsg a' t).integrable_exp_mul θ) hmgf hA_ucb
      (by simp [v_arm, ha₀_mem]) (by rwa [hΔ_eq])
    rwa [hΔ_eq] at hbound
  have hint_cnt : ∀ a : Fin K,
      Integrable (fun ω ↦ (pullCount (fun i ↦ A.action i ω) 0 W a : ℝ)) P := by
    intro a; have heq : (fun ω ↦ (pullCount (fun i ↦ A.action i ω) 0 W a : ℝ)) =
        fun ω ↦ ∑ t ∈ Finset.range W, {ω' | A.action t ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω; rw [pullCount_eq_sum, Nat.Ico_zero_eq_range, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; by_cases h : A.action t ω = a <;> simp [h]
    rw [heq]; exact integrable_finsetSum _ fun t _ ↦ (integrable_const (1 : ℝ)).indicator
      ((fullFiltration α K).le t _ (hA_meas t (measurableSet_singleton a)))
  have hsum_W : ∑ a : Fin K, ∫ ω, (pullCount (fun i ↦ A.action i ω) 0 W a : ℝ) ∂P = (W : ℝ) := by
    rw [← integral_finsetSum _ fun a _ ↦ hint_cnt a]
    have hpt : (fun ω ↦ ∑ a : Fin K, (pullCount (fun i ↦ A.action i ω) 0 W a : ℝ)) =
        fun _ ↦ (W : ℝ) := by
      ext ω; rw [← Nat.cast_sum, sum_pullCount _ (Nat.zero_le W), Nat.sub_zero]
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hpart : ∑ a : Fin K, ∫ ω, (pullCount (fun i ↦ A.action i ω) 0 W a : ℝ) ∂P =
      (∑ a ∈ optimalAffectedArms M A_set, ∫ ω, (pullCount (fun i ↦ A.action i ω) 0 W a : ℝ) ∂P) +
        (∑ a ∈ S_sub, ∫ ω, (pullCount (fun i ↦ A.action i ω) 0 W a : ℝ) ∂P) := by
    have hunion : optimalAffectedArms M A_set ∪ S_sub = Finset.univ := by
      ext a; simp only [Finset.mem_union, Finset.mem_univ, iff_true, S_sub, Finset.mem_filter,
        true_and, armGap_pos_iff_notMem_optimalAffectedArms hsub hA a]; exact em _
    have hdisj : Disjoint (optimalAffectedArms M A_set) S_sub := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      exact (armGap_pos_iff_notMem_optimalAffectedArms hsub hA a).mp
        (Finset.mem_filter.mp ha2).2 ha1
    rw [← hunion, Finset.sum_union hdisj]
  have hopt_sum_ge :
      (W : ℝ) - ∑ a ∈ S_sub,
        (2 + (8 * v_arm a + 16 * v * Real.log (W : ℝ)) / (M.armGap A_set a) ^ 2) ≤
        ∑ a ∈ optimalAffectedArms M A_set,
          ∫ ω, (pullCount (fun i ↦ A.action i ω) 0 W a : ℝ) ∂P := by
    linarith [Finset.sum_le_sum hsub_bound]
  exact finset_pigeonhole_average (optimalAffectedArms M A_set)
    (optimalAffectedArms_nonempty M hA) _ hopt_sum_ge

private abbrev fullFiltrationBlock (W : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (SampleSpace α K)) where
  seq i := fullFiltration α K (i * W)
  mono' _ _ hij := (fullFiltration α K).mono (Nat.mul_le_mul_right W hij)
  le' i := (fullFiltration α K).le (i * W)

private lemma integrable_and_integral_eval_postLaw (M : BanditQCDModel α K)
    (A_set : Finset (Fin K)) (j : ℕ) {a : Fin K} (ha : a ∈ A_set) {g : α → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g (M.postMeasure a)) :
    Integrable (fun ω : SampleSpace α K ↦ g (ω (j, a))) (M.postLaw 0 A_set) ∧
      ∫ ω : SampleSpace α K, g (ω (j, a)) ∂(M.postLaw 0 A_set) =
        ∫ x, g x ∂(M.postMeasure a) := by
  let P := M.postLaw 0 A_set
  have heval : Measurable (fun ω : SampleSpace α K ↦ ω (j, a)) := measurable_pi_apply (j, a)
  have hmap : P.map (fun ω ↦ ω (j, a)) = M.postMeasure a := by
    rw [M.postLaw_map_eval 0 A_set j a, ite_eq_left ⟨Nat.zero_le j, ha⟩]
  have hcomp : AEStronglyMeasurable g (P.map (fun ω ↦ ω (j, a))) := by
    rw [hmap]; exact hg_meas.aestronglyMeasurable
  refine ⟨(integrable_map_measure hcomp heval.aemeasurable).mp (by rwa [hmap]), ?_⟩
  rw [← integral_map heval.aemeasurable hcomp, hmap]

/-- **Repaired Lemma 4 (`lem:E1_upp_PA_UCB_CuSum`, two-variance explicit form)**: for `1 ≤ W`,
`0 < b`, and positive effective block drift `η > 0`, the expected detection delay of `PA-UCB-CuSum`
at change-point `0` satisfies the quadratic-overshoot level-crossing bound. -/
theorem lemma4_delay_zero_le_of_twoSided [NeZero K] {M : BanditQCDModel α K} {v v' : ℝ}
    (hsub : HasSubgaussianLLR M v) (htwo : HasTwoSidedSubgaussianLLR M v')
    {W : ℕ} (hW : 1 ≤ W) {b : ℝ} (hb : 0 < b) {A_set : Finset (Fin K)} (hA : A_set.Nonempty)
    (hη_pos : 0 < (W : ℝ) * (M.maxKL A_set / ((optimalAffectedArms M A_set).card : ℝ)) -
      (M.maxKL A_set / ((optimalAffectedArms M A_set).card : ℝ)) *
        ∑ a ∈ @Finset.filter _ (fun d ↦ 0 < M.armGap A_set d) (Classical.decPred _) Finset.univ,
          (2 + (8 * (if a ∈ A_set then v else v') + 16 * v * Real.log (W : ℝ)) /
            (M.armGap A_set a) ^ 2)) :
    let A := paUcbCuSumPolicy M v W
    let T := paCuSumStoppingTime M A b
    let m_opt : ℝ := ((optimalAffectedArms M A_set).card : ℝ)
    let I_eff : ℝ := M.maxKL A_set / m_opt
    let v_arm : Fin K → ℝ := fun a ↦ if a ∈ A_set then v else v'
    let S_sub := @Finset.filter _ (fun d ↦ 0 < M.armGap A_set d) (Classical.decPred _) Finset.univ
    let η : ℝ := (W : ℝ) * I_eff - I_eff *
      ∑ a ∈ S_sub, (2 + (8 * v_arm a + 16 * v * Real.log (W : ℝ)) / (M.armGap A_set a) ^ 2)
    let M₂ : ℝ := (W : ℝ) ^ 2 * (v + (M.maxKL A_set) ^ 2)
    ∫ ω, delayRV T 0 ω ∂(M.postLaw 0 A_set) ≤
      (W : ℝ) * (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) := by
  classical
  intro A T m_opt I_eff v_arm S_sub η M₂
  let P := M.postLaw 0 A_set
  obtain ⟨a_star, ha_star_opt, ha_star_pulls⟩ :=
    exists_optimalAffectedArm_expected_pullCount_ge hsub htwo hW hA
  have ha_star_mem : a_star ∈ A_set := optimalAffectedArms_subset M A_set ha_star_opt
  have ha_star_kl : M.klDiv a_star = M.maxKL A_set :=
    (mem_optimalAffectedArms M A_set a_star).mp ha_star_opt |>.2
  have hI_pos : 0 < M.maxKL A_set := M.maxKL_pos hA hsub.klDiv_pos
  have hM₂_nonneg : 0 ≤ M₂ := by have hv := hsub.nonneg_v; dsimp only [M₂]; positivity
  let 𝒢 := fullFiltrationBlock (α := α) (K := K) W
  let Y : ℕ → SampleSpace α K → ℝ := blockArmLLR M A W a_star
  have hY_meas : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Y i) := by
    intro i; refine stronglyMeasurable_sum_fin _ _ fun j hj ↦ ?_
    have hj_lt : j < (i + 1) * W := (Finset.mem_Ico.mp hj).2
    have hE : MeasurableSet[𝒢 (i + 1)] {ω | A.action j ω = a_star} :=
      (fullFiltration α K).mono hj_lt.le _ (A.filtration_le_fullFiltration j _
        (A.measurable_action_filtration j (measurableSet_singleton a_star)))
    have hcoord : Measurable[𝒢 (i + 1)] (fun ω : SampleSpace α K ↦ ω (j, a_star)) := by
      change Measurable[fullFiltration α K ((i + 1) * W)] _
      rw [fullFiltration_eq_blockSigma]
      exact TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun (q : ℕ × Fin K) (ω : SampleSpace α K) ↦ ω q)
        (S := {q : ℕ × Fin K | q.1 < (i + 1) * W}) (i := (j, a_star))
        (Set.mem_ofPred_eq.mpr hj_lt)
    have hllr : StronglyMeasurable[𝒢 (i + 1)]
        (fun ω : SampleSpace α K ↦ M.llr a_star (ω (j, a_star))) :=
      ((M.measurable_llr a_star).comp hcoord).stronglyMeasurable
    have heq : (fun ω ↦ if A.action j ω = a_star then M.llr a_star (ω (j, a_star)) else 0) =
        {ω | A.action j ω = a_star}.indicator (fun ω ↦ M.llr a_star (ω (j, a_star))) := by
      ext ω; by_cases h : A.action j ω = a_star <;> simp [h]
    rw [heq]; exact hllr.indicator hE
  have hint_arm : Integrable (M.llr a_star) (M.postMeasure a_star) := by
    rw [M.postMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (M.measurable_postDensity a_star).aemeasurable (ae_of_all _ (M.nonneg_postDensity a_star))]
    convert hsub.integrable_llr_mul_postDensity a_star using 2 with x
    rw [smul_eq_mul, mul_comm]
  have hU_props : ∀ j : ℕ,
      Integrable (fun ω : SampleSpace α K ↦ M.llr a_star (ω (j, a_star))) P ∧
      ∫ ω : SampleSpace α K, M.llr a_star (ω (j, a_star)) ∂P = M.maxKL A_set ∧
      MemLp (fun ω : SampleSpace α K ↦ M.llr a_star (ω (j, a_star))) 2 P ∧
      ∫ ω : SampleSpace α K, (M.llr a_star (ω (j, a_star))) ^ 2 ∂P ≤ v + (M.maxKL A_set) ^ 2 := by
    intro j
    obtain ⟨hint, heq_m⟩ := integrable_and_integral_eval_postLaw M A_set j ha_star_mem
      (M.measurable_llr a_star) hint_arm
    obtain ⟨hsq_int, heq_sq⟩ := integrable_and_integral_eval_postLaw M A_set j ha_star_mem
      ((M.measurable_llr a_star).pow_const 2) (hsub.integrable_sq_postMeasure a_star)
    have hmem2 : MemLp (fun ω : SampleSpace α K ↦ M.llr a_star (ω (j, a_star))) 2 P :=
      (memLp_two_iff_integrable_sq
        ((M.measurable_llr a_star).comp (measurable_pi_apply (j, a_star))).aestronglyMeasurable).mpr
        hsq_int
    refine ⟨hint, ?_, hmem2, ?_⟩
    · rw [heq_m, ← M.klDiv_eq_integral_postMeasure a_star, ha_star_kl]
    · rw [heq_sq, ← ha_star_kl]; exact hsub.integral_sq_postMeasure_le a_star
  have hY0_L2 : MemLp (Y 0) 2 P := by
    have heq : Y 0 = fun ω ↦ ∑ j ∈ Finset.range W,
        {ω' | A.action j ω' = a_star}.indicator (fun ω' ↦ M.llr a_star (ω' (j, a_star))) ω := by
      ext ω; simp [Y, blockArmLLR_def, Set.indicator_apply]
    rw [heq]; refine memLp_finsetSum _ fun j _ ↦ (hU_props j).2.2.1.indicator
      ((A.measurable_action j) (measurableSet_singleton a_star)).nullMeasurableSet
  have hY_L2 : ∀ i, MemLp (Y i) 2 P := by
    intro i; have hshift : Y i = (Y 0) ∘ (shiftSample (i * W)) :=
      funext (blockArmLLR_paUcbCuSumPolicy_shift M hW a_star i)
    rw [hshift]; exact hY0_L2.comp_measurePreserving
      ⟨measurable_shiftSample (i * W), map_shiftSample_postLaw M (Nat.zero_le (i * W)) A_set⟩
  have hY0_mean : η ≤ ∫ ω, Y 0 ω ∂P := by
    have hterm : ∀ j ∈ Finset.range W,
        ∫ ω, (if A.action j ω = a_star then M.llr a_star (ω (j, a_star)) else 0) ∂P =
          (∫ ω, (if A.action j ω = a_star then (1 : ℝ) else 0) ∂P) * M.maxKL A_set := by
      intro j _; let Ej : Set (SampleSpace α K) := {ω | A.action j ω = a_star}
      have hEj_ft : MeasurableSet[fullFiltration α K j] Ej := A.filtration_le_fullFiltration j _
        (A.measurable_action_filtration j (measurableSet_singleton a_star))
      have hEj : MeasurableSet Ej := (fullFiltration α K).le j _ hEj_ft
      have hce_U : P[fun ω : SampleSpace α K ↦ M.llr a_star (ω (j, a_star)) |
          fullFiltration α K j] =ᵐ[P] fun _ ↦ M.maxKL A_set :=
        (condExp_indep_coord ((fullFiltration α K).le j) j a_star
          (indep_coord_fullFiltration_postLaw M 0 A_set j a_star) (M.measurable_llr a_star)).trans
          (by rw [(hU_props j).2.1])
      have heq1 : (fun ω ↦ if A.action j ω = a_star then M.llr a_star (ω (j, a_star)) else 0) =
          Ej.indicator (fun ω ↦ M.llr a_star (ω (j, a_star))) := by
        ext ω; simp [Ej, Set.indicator_apply]
      have heq2 : (fun ω ↦ if A.action j ω = a_star then (1 : ℝ) else 0) =
          Ej.indicator (fun _ ↦ (1 : ℝ)) := by ext ω; simp [Ej, Set.indicator_apply]
      rw [heq1, heq2, integral_indicator hEj,
        ← setIntegral_condExp ((fullFiltration α K).le j) (hU_props j).1 hEj_ft,
        setIntegral_congr_ae hEj (hce_U.mono fun _ hx _ ↦ hx),
        setIntegral_const, smul_eq_mul, integral_indicator hEj, setIntegral_const,
        smul_eq_mul, mul_one]
    have hint_j : ∀ j ∈ Finset.range W,
        Integrable (fun ω ↦ if A.action j ω = a_star
          then M.llr a_star (ω (j, a_star)) else 0) P := by
      intro j _
      have heq : (fun ω ↦ if A.action j ω = a_star then M.llr a_star (ω (j, a_star)) else 0) =
          {ω | A.action j ω = a_star}.indicator (fun ω ↦ M.llr a_star (ω (j, a_star))) := by
        ext ω; simp [Set.indicator_apply]
      rw [heq]; exact (hU_props j).1.indicator
        ((A.measurable_action j) (measurableSet_singleton a_star))
    have hint_ind : ∀ j ∈ Finset.range W,
        Integrable (fun ω ↦ if A.action j ω = a_star then (1 : ℝ) else 0) P := by
      intro j _
      have heq : (fun ω ↦ if A.action j ω = a_star then (1 : ℝ) else 0) =
          {ω | A.action j ω = a_star}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Set.indicator_apply]
      rw [heq]; exact (integrable_const (1 : ℝ)).indicator
        ((A.measurable_action j) (measurableSet_singleton a_star))
    have hmean_eq : ∫ ω, Y 0 ω ∂P =
        (∫ ω, (pullCount (fun i ↦ A.action i ω) 0 W a_star : ℝ) ∂P) * M.maxKL A_set := by
      simp only [Y, blockArmLLR_def, zero_mul, zero_add, one_mul, Nat.Ico_zero_eq_range]
      rw [integral_finsetSum _ hint_j, Finset.sum_congr rfl fun j hj ↦ hterm j hj,
        ← Finset.sum_mul, ← integral_finsetSum _ hint_ind]
      congr 2 with ω; rw [pullCount_eq_sum, Nat.Ico_zero_eq_range, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases h : A.action j ω = a_star <;> simp [h]
    rw [hmean_eq]
    have hmul := mul_le_mul_of_nonneg_right ha_star_pulls hI_pos.le
    dsimp only [A, v_arm, S_sub] at hmul
    have h_alg : ((W : ℝ) - ∑ a ∈ S_sub,
        (2 + (8 * v_arm a + 16 * v * Real.log (W : ℝ)) / (M.armGap A_set a) ^ 2)) / m_opt *
        M.maxKL A_set = η := by dsimp only [η, I_eff, m_opt, v_arm, S_sub]; ring
    linarith
  have hY0_sq : ∫ ω, (Y 0 ω) ^ 2 ∂P ≤ M₂ := by
    have hpt : ∀ ω, (Y 0 ω) ^ 2 ≤ (W : ℝ) * ∑ j ∈ Finset.range W,
        (M.llr a_star (ω (j, a_star))) ^ 2 := by
      intro ω; simp only [Y, blockArmLLR_def, zero_mul, zero_add, one_mul, Nat.Ico_zero_eq_range]
      calc (∑ j ∈ Finset.range W,
              if A.action j ω = a_star then M.llr a_star (ω (j, a_star)) else 0) ^ 2
          ≤ ((Finset.range W).card : ℝ) * ∑ j ∈ Finset.range W,
              (if A.action j ω = a_star then M.llr a_star (ω (j, a_star)) else 0) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ (W : ℝ) * ∑ j ∈ Finset.range W, (M.llr a_star (ω (j, a_star))) ^ 2 := by
            rw [Finset.card_range]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg W)
            split_ifs; · exact le_rfl
            · simp [sq_nonneg]
    have hsq_int : ∀ j ∈ Finset.range W,
        Integrable (fun ω : SampleSpace α K ↦ (M.llr a_star (ω (j, a_star))) ^ 2) P :=
      fun j _ ↦ (hU_props j).2.2.1.integrable_sq
    calc ∫ ω, (Y 0 ω) ^ 2 ∂P
        ≤ ∫ ω, (W : ℝ) * ∑ j ∈ Finset.range W, (M.llr a_star (ω (j, a_star))) ^ 2 ∂P :=
          integral_mono hY0_L2.integrable_sq
            ((integrable_finsetSum _ hsq_int).const_mul (W : ℝ)) hpt
      _ = (W : ℝ) * ∑ j ∈ Finset.range W, ∫ ω, (M.llr a_star (ω (j, a_star))) ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ hsq_int]
      _ ≤ (W : ℝ) * ∑ _ ∈ Finset.range W, (v + (M.maxKL A_set) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hU_props j).2.2.2)
            (Nat.cast_nonneg W)
      _ = M₂ := by simp [M₂]; ring
  have hY0_amb : @Measurable (SampleSpace α K) ℝ MeasurableSpace.pi Real.measurableSpace (Y 0) :=
    (hY_meas 0).measurable.mono (𝒢.le 1) le_rfl
  have hY_drift : ∀ i, (fun _ : SampleSpace α K ↦ η) ≤ᵐ[P] P[Y i | 𝒢 i] := by
    intro i; have hshift : Y i = fun ω ↦ Y 0 (shiftSample (i * W) ω) :=
      funext (blockArmLLR_paUcbCuSumPolicy_shift M hW a_star i)
    rw [hshift]; filter_upwards [condExp_shiftSample_eq M 0 (i * W) (Nat.zero_le _) A_set
      hY0_amb (le_refl (fullFiltration α K (i * W)))] with ω hω
    exact hY0_mean.trans_eq hω.symm
  have hY_sq : ∀ i, P[fun ω ↦ (Y i ω) ^ 2 | 𝒢 i] ≤ᵐ[P] fun _ ↦ M₂ := by
    intro i; have hshift : (fun ω ↦ (Y i ω) ^ 2) = fun ω ↦ (Y 0 (shiftSample (i * W) ω)) ^ 2 := by
      ext ω; change (blockArmLLR M (paUcbCuSumPolicy M v W) W a_star i ω) ^ 2 = _
      rw [blockArmLLR_paUcbCuSumPolicy_shift M hW a_star i ω]
    rw [hshift]; filter_upwards [condExp_shiftSample_eq M 0 (i * W) (Nat.zero_le _) A_set
      (hY0_amb.pow_const 2) (le_refl (fullFiltration α K (i * W)))] with ω hω
    calc (M.postLaw 0 A_set)[fun ω ↦ (Y 0 (shiftSample (i * W) ω)) ^ 2 |
            fullFiltration α K (i * W)] ω
        = ∫ ω, (Y 0 ω) ^ 2 ∂(M.postLaw 0 A_set) := hω
      _ ≤ M₂ := hY0_sq
  let L_b := levelCrossingTime Y b
  have hae_Lb : ∀ᵐ ω ∂P, L_b ω ≠ ⊤ :=
    ae_levelCrossingTime_ne_top hb hη_pos hM₂_nonneg hY_meas hY_L2 hY_drift hY_sq
  have hint_Lb : Integrable (fun ω ↦ ((L_b ω).untopA : ℝ)) P :=
    integrable_untopA_levelCrossingTime hb hη_pos hM₂_nonneg hY_meas hY_L2 hY_drift hY_sq
  have hdom : delayRV T 0 ≤ᵐ[P] fun ω ↦ (W : ℝ) * ((L_b ω).untopA : ℝ) := by
    filter_upwards [hae_Lb] with ω hω
    cases hk : L_b ω with
    | top => exact False.elim (hω hk)
    | coe k =>
      have hk_ne : L_b ω ≠ ⊤ := by simp [hk]
      have hk1 : 1 ≤ k := by
        have h1 : ((1 : ℕ) : WithTop ℕ) ≤ L_b ω := one_le_levelCrossingTime (Y := Y) hb ω
        rw [hk] at h1; exact WithTop.coe_le_coe.mp h1
      have hge_b : b ≤ stoppedValue (partialSumProcess Y) L_b ω :=
        stoppedValue_partialSumProcess_ge_of_ne_top hk_ne
      have hstop_eq : stoppedValue (partialSumProcess Y) L_b ω = partialSumProcess Y k ω := by
        change partialSumProcess Y (L_b ω).untopA ω = partialSumProcess Y k ω; rw [hk]; rfl
      rw [hstop_eq] at hge_b
      have hstat_ge : b ≤ paCuSumMaxStat M A (k * W) ω :=
        (hge_b.trans (partialSumProcess_blockArmLLR_le_paCuSumStat M A W k a_star ω)).trans
          (Finset.le_sup' (fun a' ↦ paCuSumStat M A (k * W) a' ω) (Finset.mem_univ a_star))
      have hT_le : T ω ≤ ((k * W : ℕ) : WithTop ℕ) :=
        (paCuSumStoppingTime_le_iff M A).mpr ⟨k * W, Nat.mul_pos hk1 hW, le_rfl, hstat_ge⟩
      have hd_le := delayRV_le_of_le (T := T) (ω := ω) (k := k * W) 0 hT_le
      rw [Nat.sub_zero, Nat.cast_mul, mul_comm] at hd_le
      change delayRV T 0 ω ≤ (W : ℝ) * (((k : WithTop ℕ)).untopA : ℝ)
      rw [natCast_eq_some k]; exact hd_le
  have hd_int : Integrable (delayRV T 0) P :=
    integrable_delayRV_paCuSumStoppingTime_postLaw M hsub A 0 A_set b
  calc ∫ ω, delayRV T 0 ω ∂P
      ≤ ∫ ω, (W : ℝ) * ((L_b ω).untopA : ℝ) ∂P :=
        integral_mono_ae hd_int (hint_Lb.const_mul (W : ℝ)) hdom
    _ = (W : ℝ) * ∫ ω, ((L_b ω).untopA : ℝ) ∂P := integral_const_mul _ _
    _ ≤ (W : ℝ) * (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) :=
        mul_le_mul_of_nonneg_left
          (expected_levelCrossingTime_le hb hη_pos hM₂_nonneg hY_meas hY_L2 hY_drift hY_sq)
          (Nat.cast_nonneg W)

/-- **Repaired Lemma 4 (`lem:E1_upp_PA_UCB_CuSum`, `HasSubgaussianLLR`-only form)**: there exist
nonnegative constants `C₀, C_reg ≥ 0` (independent of `W` and `b`) such that with effective drift
`η = W * (I_A / m_opt) - (C₀ + C_reg * log W) > 0` and `M₂ = W ^ 2 * (v + I_A ^ 2)`,
`E_{0, A_set}[delayRV T 0] ≤ W * (b / η + 2 * √(M₂ * b) / (η * √η) + M₂ / η ^ 2)`. -/
theorem lemma4_delay_zero_le [NeZero K] {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} (hA : A_set.Nonempty) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C_reg : ℝ, 0 ≤ C_reg ∧
      ∀ W : ℕ, 1 ≤ W → ∀ b : ℝ, 0 < b →
        let m_opt : ℝ := ((optimalAffectedArms M A_set).card : ℝ)
        let I_eff : ℝ := M.maxKL A_set / m_opt
        let η : ℝ := (W : ℝ) * I_eff - (C₀ + C_reg * Real.log (W : ℝ))
        let M₂ : ℝ := (W : ℝ) ^ 2 * (v + (M.maxKL A_set) ^ 2)
        0 < η →
          ∫ ω, delayRV (paCuSumStoppingTime M (paUcbCuSumPolicy M v W) b) 0 ω ∂(M.postLaw 0 A_set) ≤
            (W : ℝ) * (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) := by
  classical
  obtain ⟨v', _, htwo⟩ := hsub.exists_twoSidedSubgaussianLLR
  let m_opt : ℝ := ((optimalAffectedArms M A_set).card : ℝ)
  let I_eff : ℝ := M.maxKL A_set / m_opt
  let v_arm : Fin K → ℝ := fun a ↦ if a ∈ A_set then v else v'
  let S_sub := @Finset.filter _ (fun d ↦ 0 < M.armGap A_set d) (Classical.decPred _) Finset.univ
  let C₀ : ℝ := I_eff * ∑ a ∈ S_sub, (2 + 8 * v_arm a / (M.armGap A_set a) ^ 2)
  let C_reg : ℝ := I_eff * ∑ a ∈ S_sub, (16 * v / (M.armGap A_set a) ^ 2)
  have hv_arm : ∀ a, 0 ≤ v_arm a := fun a ↦ by
    dsimp only [v_arm]; split_ifs; exacts [hsub.nonneg_v, htwo.nonneg_v]
  have hI_eff : 0 < I_eff := div_pos (M.maxKL_pos hA hsub.klDiv_pos)
    (Nat.cast_pos.mpr (one_le_card_optimalAffectedArms M hA))
  refine ⟨C₀, mul_nonneg hI_eff.le (Finset.sum_nonneg fun a _ ↦ by have := hv_arm a; positivity),
    C_reg, mul_nonneg hI_eff.le (Finset.sum_nonneg fun a _ ↦ by have := hsub.nonneg_v; positivity),
    fun W hW b hb hη_pos ↦ ?_⟩
  have hη_eq : (W : ℝ) * I_eff - (C₀ + C_reg * Real.log (W : ℝ)) =
      (W : ℝ) * I_eff - I_eff * ∑ a ∈ S_sub,
        (2 + (8 * v_arm a + 16 * v * Real.log (W : ℝ)) / (M.armGap A_set a) ^ 2) := by
    dsimp only [C₀, C_reg]
    have hsum : (∑ a ∈ S_sub, (2 + 8 * v_arm a / (M.armGap A_set a) ^ 2)) +
        (∑ a ∈ S_sub, (16 * v / (M.armGap A_set a) ^ 2)) * Real.log (W : ℝ) =
        ∑ a ∈ S_sub, (2 + (8 * v_arm a + 16 * v * Real.log (W : ℝ)) / (M.armGap A_set a) ^ 2) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [mul_assoc I_eff, ← mul_add, hsum]
  have hbound := lemma4_delay_zero_le_of_twoSided hsub htwo hW hb hA (by rwa [← hη_eq])
  dsimp only at hbound ⊢; rwa [hη_eq]

/-- **Repaired Lemma 4 (unique optimal affected arm)**: when `a_star ∈ A_set` strictly dominates
every other arm in `A_set`, `m_opt = 1` and `I_eff = M.klDiv a_star`. -/
theorem lemma4_delay_zero_le_of_unique [NeZero K] {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} {a_star : Fin K}
    (ha_star : a_star ∈ A_set)
    (hunique : ∀ a ∈ A_set, a ≠ a_star → M.klDiv a < M.klDiv a_star) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C_reg : ℝ, 0 ≤ C_reg ∧
      ∀ W : ℕ, 1 ≤ W → ∀ b : ℝ, 0 < b →
        let η : ℝ := (W : ℝ) * M.klDiv a_star - (C₀ + C_reg * Real.log (W : ℝ))
        let M₂ : ℝ := (W : ℝ) ^ 2 * (v + (M.klDiv a_star) ^ 2)
        0 < η →
          ∫ ω, delayRV (paCuSumStoppingTime M (paUcbCuSumPolicy M v W) b) 0 ω ∂(M.postLaw 0 A_set) ≤
            (W : ℝ) * (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) := by
  obtain ⟨hmax, hopt⟩ := optimalAffectedArms_eq_singleton_of_unique M ha_star hunique
  obtain ⟨C₀, hC₀, C_reg, hC_reg, hbound⟩ := lemma4_delay_zero_le hsub ⟨a_star, ha_star⟩
  refine ⟨C₀, hC₀, C_reg, hC_reg, fun W hW b hb hη_pos ↦ ?_⟩
  have hcard : ((optimalAffectedArms M A_set).card : ℝ) = 1 := by simp [hopt]
  have h1 := hbound W hW b hb; dsimp only at h1 ⊢; rw [hmax, hcard, div_one] at h1; exact h1 hη_pos

/-- **Repaired Theorem 2 (general affected subset `A_set`)**: for any nonempty affected arm set
`A_set`, `PA-UCB-CuSum` with `b = log γ` satisfies `MTFA ≥ γ` and achieves asymptotic `WADD`
bounded by `(1 + ε) * (|A*| * (log γ / I_A))` as `γ, W → ∞` with `W = o(log γ)`. -/
theorem paUcbCuSum_asymptotic_bound_general [NeZero K] {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} (hA : A_set.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W₀ : ℕ, 2 ≤ W₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ W : ℕ, W₀ ≤ W → ∀ γ : ℝ, 1 < γ → (W : ℝ) ≤ δ * Real.log γ →
        let A := paUcbCuSumPolicy M v W
        let T := paCuSumStoppingTime M A (Real.log γ)
        ENNReal.ofReal γ ≤ M.mtfa T ∧
        M.wadd A_set A T ≤
          ENNReal.ofReal ((1 + ε) * (((optimalAffectedArms M A_set).card : ℝ) *
            (Real.log γ / M.maxKL A_set))) := by
  obtain ⟨C₀, hC₀, C_reg, hC_reg, hlem4⟩ := lemma4_delay_zero_le hsub hA
  let m_opt : ℝ := ((optimalAffectedArms M A_set).card : ℝ)
  let I_eff : ℝ := M.maxKL A_set / m_opt; let C₂ : ℝ := v + (M.maxKL A_set) ^ 2
  have hI_pos : 0 < M.maxKL A_set := M.maxKL_pos hA hsub.klDiv_pos
  have hm_pos : 0 < m_opt := Nat.cast_pos.mpr (one_le_card_optimalAffectedArms M hA)
  have hC₂ : 0 ≤ C₂ := by have hv := hsub.nonneg_v; dsimp only [C₂]; positivity
  obtain ⟨W₀, hW₀, δ, hδ, hasymp⟩ :=
    asymptotic_window_delay_bound (div_pos hI_pos hm_pos) hC₀ hC_reg hC₂ hε
  refine ⟨W₀, hW₀, δ, hδ, fun W hW γ hγ hw_δ ↦ ?_⟩; intro A T
  have hW1 : 1 ≤ W := by omega
  have hb_pos : 0 < Real.log γ := Real.log_pos hγ
  refine ⟨ofReal_le_mtfa_paCuSumStoppingTime_log M A (zero_lt_one.trans hγ), ?_⟩
  obtain ⟨hη_pos, hratio⟩ := hasymp W hW γ hγ hw_δ; dsimp only at hη_pos hratio
  have hdelay0 := hlem4 W hW1 (Real.log γ) hb_pos hη_pos
  have hwadd := wadd_paCuSum_le_add_delay_zero hsub hW1 hb_pos hA
  have hdiv_eq : Real.log γ / I_eff = m_opt * (Real.log γ / M.maxKL A_set) := by
    dsimp only [I_eff]; field_simp [hI_pos.ne', hm_pos.ne']
  refine hwadd.trans (ENNReal.ofReal_le_ofReal ?_)
  calc (W : ℝ) + ∫ ω, delayRV T 0 ω ∂(M.postLaw 0 A_set)
      ≤ (W : ℝ) + (W : ℝ) * (Real.log γ / _ +
          2 * Real.sqrt ((W : ℝ) ^ 2 * C₂ * Real.log γ) / (_ * Real.sqrt _) +
          (W : ℝ) ^ 2 * C₂ / _ ^ 2) := add_le_add_right hdelay0 (W : ℝ)
    _ ≤ (1 + ε) * (Real.log γ / I_eff) := hratio
    _ = (1 + ε) * (m_opt * (Real.log γ / M.maxKL A_set)) := by rw [hdiv_eq]

/-- **Repaired Theorem 2 (`thm:PA_UCB_CuSum_opt`, unique optimal affected arm)**: when
`a_star ∈ A_set` strictly dominates every other arm in `A_set`, `PA-UCB-CuSum` with `b = log γ`
satisfies `MTFA ≥ γ` and achieves first-order asymptotic optimality
`WADD ≤ (1 + ε) * (log γ / D(f_{a*,1} ‖ f_{a*,0}))` as `γ, W → ∞` with `W = o(log γ)`. -/
theorem paUcbCuSum_asymptotic_optimality_of_unique [NeZero K] {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} {a_star : Fin K}
    (ha_star : a_star ∈ A_set)
    (hunique : ∀ a ∈ A_set, a ≠ a_star → M.klDiv a < M.klDiv a_star)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W₀ : ℕ, 2 ≤ W₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ W : ℕ, W₀ ≤ W → ∀ γ : ℝ, 1 < γ → (W : ℝ) ≤ δ * Real.log γ →
        let A := paUcbCuSumPolicy M v W
        let T := paCuSumStoppingTime M A (Real.log γ)
        ENNReal.ofReal γ ≤ M.mtfa T ∧
        M.wadd A_set A T ≤ ENNReal.ofReal ((1 + ε) * (Real.log γ / M.klDiv a_star)) := by
  obtain ⟨hmax, hopt⟩ := optimalAffectedArms_eq_singleton_of_unique M ha_star hunique
  obtain ⟨W₀, hW₀, δ, hδ, hbound⟩ := paUcbCuSum_asymptotic_bound_general hsub ⟨a_star, ha_star⟩ hε
  refine ⟨W₀, hW₀, δ, hδ, fun W hW γ hγ hw_δ ↦ ?_⟩
  have h1 := hbound W hW γ hγ hw_δ; dsimp only at h1 ⊢
  have hcard : ((optimalAffectedArms M A_set).card : ℝ) = 1 := by simp [hopt]
  rwa [hmax, hcard, one_mul] at h1

/-- Filter-limit `∀ᶠ` bound for `PA-UCB-CuSum` on an arbitrary nonempty affected arm subset. -/
theorem paUcbCuSum_eventually_bound_general [NeZero K] {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} (hA : A_set.Nonempty)
    {ι : Type*} {l : Filter ι} {γ : ι → ℝ} {W : ι → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hγ : Tendsto γ l atTop) (hW : Tendsto (fun n ↦ (W n : ℝ)) l atTop)
    (hW_ratio : Tendsto (fun n ↦ (W n : ℝ) / Real.log (γ n)) l (𝓝 0)) :
    ∀ᶠ n in l,
      let A := paUcbCuSumPolicy M v (W n)
      let T := paCuSumStoppingTime M A (Real.log (γ n))
      ENNReal.ofReal (γ n) ≤ M.mtfa T ∧
      M.wadd A_set A T ≤
        ENNReal.ofReal ((1 + ε) * (((optimalAffectedArms M A_set).card : ℝ) *
          (Real.log (γ n) / M.maxKL A_set))) := by
  obtain ⟨W₀, _, δ, hδ, hbound⟩ := paUcbCuSum_asymptotic_bound_general hsub hA hε
  have hev_W : ∀ᶠ n in l, W₀ ≤ W n := by
    filter_upwards [hW.eventually (eventually_ge_atTop (W₀ : ℝ))] with n hn
    exact Nat.cast_le.mp hn
  have hev_γ : ∀ᶠ n in l, 1 < γ n := hγ.eventually (eventually_gt_atTop 1)
  have hev_ratio : ∀ᶠ n in l, (W n : ℝ) / Real.log (γ n) < δ :=
    (tendsto_order.mp hW_ratio).2 δ hδ
  filter_upwards [hev_W, hev_γ, hev_ratio] with n hWn hγn hratio_n
  exact hbound (W n) hWn (γ n) hγn ((div_lt_iff₀ (Real.log_pos hγn)).mp hratio_n).le

/-- Filter-limit `∀ᶠ` asymptotic optimality for `PA-UCB-CuSum` with a unique optimal
affected arm. -/
theorem paUcbCuSum_eventually_optimality_of_unique [NeZero K] {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} {a_star : Fin K}
    (ha_star : a_star ∈ A_set)
    (hunique : ∀ a ∈ A_set, a ≠ a_star → M.klDiv a < M.klDiv a_star)
    {ι : Type*} {l : Filter ι} {γ : ι → ℝ} {W : ι → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hγ : Tendsto γ l atTop) (hW : Tendsto (fun n ↦ (W n : ℝ)) l atTop)
    (hW_ratio : Tendsto (fun n ↦ (W n : ℝ) / Real.log (γ n)) l (𝓝 0)) :
    ∀ᶠ n in l,
      let A := paUcbCuSumPolicy M v (W n)
      let T := paCuSumStoppingTime M A (Real.log (γ n))
      ENNReal.ofReal (γ n) ≤ M.mtfa T ∧
      M.wadd A_set A T ≤ ENNReal.ofReal ((1 + ε) * (Real.log (γ n) / M.klDiv a_star)) := by
  obtain ⟨hmax, hopt⟩ := optimalAffectedArms_eq_singleton_of_unique M ha_star hunique
  have hev := paUcbCuSum_eventually_bound_general hsub ⟨a_star, ha_star⟩ hε hγ hW hW_ratio
  filter_upwards [hev] with n hn
  have hcard : ((optimalAffectedArms M A_set).card : ℝ) = 1 := by simp [hopt]
  rwa [hmax, hcard, one_mul] at hn

/-- Filter-limit `Tendsto` upper-ratio convergence for `PA-UCB-CuSum` on a general nonempty
affected arm subset. -/
theorem paUcbCuSum_tendsto_max_ratio_general [NeZero K] {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} (hA : A_set.Nonempty)
    {ι : Type*} {l : Filter ι} {γ : ι → ℝ} {W : ι → ℕ}
    (hγ : Tendsto γ l atTop) (hW : Tendsto (fun n ↦ (W n : ℝ)) l atTop)
    (hW_ratio : Tendsto (fun n ↦ (W n : ℝ) / Real.log (γ n)) l (𝓝 0)) :
    Tendsto (fun n ↦
      let A := paUcbCuSumPolicy M v (W n)
      let T := paCuSumStoppingTime M A (Real.log (γ n))
      max ((M.wadd A_set A T).toReal /
        (((optimalAffectedArms M A_set).card : ℝ) * (Real.log (γ n) / M.maxKL A_set))) 1)
      l (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hev := paUcbCuSum_eventually_bound_general hsub hA (half_pos hε) hγ hW hW_ratio
  have hev_γ : ∀ᶠ n in l, 1 < γ n := hγ.eventually (eventually_gt_atTop 1)
  have hI_pos : 0 < M.maxKL A_set := M.maxKL_pos hA hsub.klDiv_pos
  have hm_pos : 0 < ((optimalAffectedArms M A_set).card : ℝ) :=
    Nat.cast_pos.mpr (one_le_card_optimalAffectedArms M hA)
  filter_upwards [hev, hev_γ] with n ⟨_, hwadd⟩ hγn
  let An := paUcbCuSumPolicy M v (W n)
  let Tn := paCuSumStoppingTime M An (Real.log (γ n))
  have hwadd' : M.wadd A_set An Tn ≤ ENNReal.ofReal ((1 + ε / 2) *
      (((optimalAffectedArms M A_set).card : ℝ) * (Real.log (γ n) / M.maxKL A_set))) := hwadd
  have hb_pos : 0 < Real.log (γ n) := Real.log_pos hγn
  let denom := ((optimalAffectedArms M A_set).card : ℝ) * (Real.log (γ n) / M.maxKL A_set)
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  have hreal_le : (M.wadd A_set An Tn).toReal ≤ (1 + ε / 2) * denom := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hwadd'
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hmax_le : max ((M.wadd A_set An Tn).toReal / denom) 1 ≤ 1 + ε / 2 :=
    max_le ((div_le_iff₀ hdenom_pos).mpr hreal_le) (by linarith)
  have hmax_ge : 1 ≤ max ((M.wadd A_set An Tn).toReal / denom) 1 := le_max_right _ _
  change dist (max ((M.wadd A_set An Tn).toReal / denom) 1) 1 < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmax_ge)]; linarith

/-- Filter-limit `Tendsto` upper-ratio convergence for `PA-UCB-CuSum` with a unique optimal
affected arm. -/
theorem paUcbCuSum_tendsto_max_ratio_of_unique [NeZero K] {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} {a_star : Fin K}
    (ha_star : a_star ∈ A_set)
    (hunique : ∀ a ∈ A_set, a ≠ a_star → M.klDiv a < M.klDiv a_star)
    {ι : Type*} {l : Filter ι} {γ : ι → ℝ} {W : ι → ℕ}
    (hγ : Tendsto γ l atTop) (hW : Tendsto (fun n ↦ (W n : ℝ)) l atTop)
    (hW_ratio : Tendsto (fun n ↦ (W n : ℝ) / Real.log (γ n)) l (𝓝 0)) :
    Tendsto (fun n ↦
      let A := paUcbCuSumPolicy M v (W n)
      let T := paCuSumStoppingTime M A (Real.log (γ n))
      max ((M.wadd A_set A T).toReal / (Real.log (γ n) / M.klDiv a_star)) 1)
      l (𝓝 1) := by
  obtain ⟨hmax, hopt⟩ := optimalAffectedArms_eq_singleton_of_unique M ha_star hunique
  have hcard : ((optimalAffectedArms M A_set).card : ℝ) = 1 := by simp [hopt]
  simpa only [hmax, hcard, one_mul] using
    paUcbCuSum_tendsto_max_ratio_general hsub ⟨a_star, ha_star⟩ hγ hW hW_ratio

end RepairedLemma4AndTheorem2

end Papers.arxiv_2603_28563
