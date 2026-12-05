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

public import PaperLib.Statistics.Sequential.ChangePoint
public import Papers.arxiv_2603_28563.BanditRegret
public import Papers.arxiv_2603_28563.LevelCrossing
public import Papers.arxiv_2603_28563.ProblemFormulation
public import Papers.arxiv_2603_28563.SampleSpace
public import Papers.arxiv_2603_28563.UCBPolicy

import PaperLib.Statistics.Sequential.ConfidenceSequence
import PaperLib.Statistics.Sequential.Ville
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density

/-!
# UCB-CuSum Procedure: False-Alarm Control and Change-Point Shift Reduction

This module formalizes the UCB-CuSum bandit quickest change detection procedure, its pre-change
mean time to false alarm ($\mathrm{MTFA}$) lower bound, and the change-point shift reduction
(Lemma 1) from Section 3.1 and Appendix A of *Learning Where to Look: UCB-Driven Controlled Sensing
for Quickest Change Detection* (`arXiv:2603.28563v1`).

## Main declarations

* `Papers.arxiv_2603_28563.cuSumStat`,
  `Papers.arxiv_2603_28563.cuSumStoppingTime`,
  `Papers.arxiv_2603_28563.ucbCuSumPolicy`: the aggregated CuSum statistic, its alarm stopping
  time, and the periodically restarted UCB control policy.
* `Papers.arxiv_2603_28563.ofReal_exp_le_mtfa_cuSumStoppingTime`,
  `Papers.arxiv_2603_28563.ofReal_le_mtfa_cuSumStoppingTime_log`,
  `Papers.arxiv_2603_28563.ofReal_le_mtfa_ucbCuSum`: pre-change false-alarm $\mathrm{MTFA}$
  lower bounds for arbitrary causal control policies and UCB-CuSum.
* `Papers.arxiv_2603_28563.cuSumFrom`,
  `Papers.arxiv_2603_28563.cuSumFromStoppingTime`,
  `Papers.arxiv_2603_28563.lemma1_condExp_delay_le`,
  `Papers.arxiv_2603_28563.wadd_cuSum_le_add_delay_zero`: suffix-restarted CuSum statistic and
  reduction of arbitrary change-point conditional delay to the immediate-change expectation.

## Source correspondence

From `arxiv.tex` (`arXiv:2603.28563v1`):

* Section 3.1, Equations `(5)`–`(10)` and Algorithm 1: `cuSumStat`,
  `cuSumStoppingTime`, `ucbCuSumPolicy`.
* Section 3.1, Theorem 1 MTFA bound:
  `ofReal_exp_le_mtfa_cuSumStoppingTime`, `ofReal_le_mtfa_cuSumStoppingTime_log`,
  `ofReal_le_mtfa_ucbCuSum`.
* Appendix A, Lemma 1, Equations `(21)`–`(24)`: `cuSumFrom`,
  `cuSumFromStoppingTime`, `lemma1_condExp_delay_le`, `wadd_cuSum_le_add_delay_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2603_28563

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

private lemma withTop_eq_of_forall_coe_le {t₁ t₂ : WithTop ℕ}
    (h : ∀ n : ℕ, t₁ ≤ (n : WithTop ℕ) ↔ t₂ ≤ (n : WithTop ℕ)) : t₁ = t₂ := by
  cases t₁ with
  | top =>
    cases t₂ with
    | top => rfl
    | coe m => exact absurd ((h m).mpr le_rfl) (by simp)
  | coe m₁ =>
    cases t₂ with
    | top => exact absurd ((h m₁).mp le_rfl) (by simp)
    | coe m₂ =>
      exact congrArg Nat.cast (le_antisymm
        (WithTop.coe_le_coe.mp ((h m₂).mpr le_rfl))
        (WithTop.coe_le_coe.mp ((h m₁).mp le_rfl)))

/-! ### UCB-CuSum Statistic, Stopping Time, and Policy -/

section Definitions

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

/-- Aggregated log-likelihood-ratio CuSum statistic
$C_n^A = \max(C_{n-1}^A, 0) + \mathrm{LLR}(A_n, X_{A_n, n})$ with $C_0^A = 0$. -/
noncomputable def cuSumStat (M : BanditQCDModel α K) (A : ControlPolicy α K) :
    ℕ → SampleSpace α K → ℝ
  | 0, _ => 0
  | n + 1, ω => max (cuSumStat M A n ω) 0 + M.llr (A.action n ω) (ω (n, A.action n ω))

/-- Definitional recursion for `cuSumStat`. -/
theorem cuSumStat_def (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ)
    (ω : SampleSpace α K) :
    cuSumStat M A n ω = match n with
      | 0 => 0
      | k + 1 => max (cuSumStat M A k ω) 0 + M.llr (A.action k ω) (ω (k, A.action k ω)) := by
  cases n <;> rfl

/-- At time `0`, `cuSumStat M A 0 ω` equals `0`. -/
@[simp, grind =]
theorem cuSumStat_zero (M : BanditQCDModel α K) (A : ControlPolicy α K) (ω : SampleSpace α K) :
    cuSumStat M A 0 ω = 0 := rfl

/-- One-step recursion for `cuSumStat`. -/
@[simp, grind =]
theorem cuSumStat_succ (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ)
    (ω : SampleSpace α K) :
    cuSumStat M A (n + 1) ω =
      max (cuSumStat M A n ω) 0 + M.llr (A.action n ω) (ω (n, A.action n ω)) := rfl

/-- Measurability of the selected-arm log-likelihood ratio at step `n` with respect to
`A.filtration (n + 1)`. -/
theorem measurable_action_obs_llr (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ) :
    Measurable[A.filtration (n + 1)]
      (fun ω : SampleSpace α K ↦ M.llr (A.action n ω) (ω (n, A.action n ω))) := by
  have hact : Measurable[A.filtration (n + 1)] (A.action n) :=
    (A.measurable_action_filtration n).mono (A.filtration.mono n.le_succ) le_rfl
  exact M.measurable_uncurry_llr.comp (hact.prodMk (A.measurable_obs_action n))

/-- `cuSumStat M A` is strongly adapted to the policy observation filtration `A.filtration`. -/
theorem stronglyAdapted_cuSumStat (M : BanditQCDModel α K) (A : ControlPolicy α K) :
    StronglyAdapted A.filtration (cuSumStat M A)
  | 0 => @stronglyMeasurable_const _ _ (A.filtration 0) _ 0
  | n + 1 => by
      have hprev : StronglyMeasurable[A.filtration (n + 1)] (cuSumStat M A n) :=
        (stronglyAdapted_cuSumStat M A n).mono (A.filtration.mono n.le_succ)
      have hmax : StronglyMeasurable[A.filtration (n + 1)]
          (fun ω : SampleSpace α K ↦ max (cuSumStat M A n ω) 0) := by
        let _ : MeasurableSpace (SampleSpace α K) := A.filtration (n + 1)
        exact hprev.sup stronglyMeasurable_const
      exact hmax.add (measurable_action_obs_llr M A n).stronglyMeasurable

/-- Strong measurability of `cuSumStat M A n` with respect to `A.filtration n`. -/
theorem stronglyMeasurable_cuSumStat (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ) :
    StronglyMeasurable[A.filtration n] (cuSumStat M A n) :=
  stronglyAdapted_cuSumStat M A n

/-- Positive part `max (cuSumStat M A n ω) 0` coincides with `cusumProcess` on the selected
log-likelihood-ratio increments. -/
theorem max_cuSumStat_eq_cusumProcess (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ)
    (ω : SampleSpace α K) :
    max (cuSumStat M A n ω) 0 =
      cusumProcess (fun k ω' ↦ M.llr (A.action k ω') (ω' (k, A.action k ω'))) n ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [cuSumStat_succ, cusumProcess_succ, ih]

/-- Partial sum of selected log-likelihood ratios is bounded above by `max (cuSumStat M A n ω) 0`.
-/
theorem sum_range_le_max_cuSumStat (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ)
    (ω : SampleSpace α K) :
    (∑ j ∈ Finset.range n, M.llr (A.action j ω) (ω (j, A.action j ω))) ≤
      max (cuSumStat M A n ω) 0 := by
  rw [max_cuSumStat_eq_cusumProcess]
  exact sum_range_le_cusumProcess (fun k ω' ↦ M.llr (A.action k ω') (ω' (k, A.action k ω'))) n ω

/-- Alarm stopping time $T_b^A = \inf \{n \ge 1 : C_n^A \ge b\}$ for `cuSumStat M A`. -/
noncomputable def cuSumStoppingTime (M : BanditQCDModel α K) (A : ControlPolicy α K) (b : ℝ) :
    SampleSpace α K → WithTop ℕ :=
  hittingAfter (cuSumStat M A) (Set.Ici b) 1

/-- Definitional formula for `cuSumStoppingTime`. -/
theorem cuSumStoppingTime_def (M : BanditQCDModel α K) (A : ControlPolicy α K) (b : ℝ) :
    cuSumStoppingTime M A b = hittingAfter (cuSumStat M A) (Set.Ici b) 1 := rfl

/-- `cuSumStoppingTime M A b` is an `A.filtration`-stopping time. -/
theorem isStoppingTime_cuSumStoppingTime (M : BanditQCDModel α K) (A : ControlPolicy α K) (b : ℝ) :
    IsStoppingTime A.filtration (cuSumStoppingTime M A b) :=
  (stronglyAdapted_cuSumStat M A).adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- `cuSumStoppingTime M A b` is always at least `1`. -/
theorem one_le_cuSumStoppingTime (M : BanditQCDModel α K) (A : ControlPolicy α K) (b : ℝ)
    (ω : SampleSpace α K) :
    (1 : WithTop ℕ) ≤ cuSumStoppingTime M A b ω :=
  le_hittingAfter (u := cuSumStat M A) (s := Set.Ici b) (n := 1) ω

/-- Characterization of `cuSumStoppingTime M A b ω ≤ n`. -/
theorem cuSumStoppingTime_le_iff (M : BanditQCDModel α K) (A : ControlPolicy α K) {b : ℝ} {n : ℕ}
    {ω : SampleSpace α K} :
    cuSumStoppingTime M A b ω ≤ (n : WithTop ℕ) ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ b ≤ cuSumStat M A k ω := by
  rw [cuSumStoppingTime_def, natCast_eq_some, hittingAfter_le_iff]
  simp only [Set.mem_Icc, Set.mem_Ici]
  exact ⟨fun ⟨k, ⟨hk1, hkn⟩, hbk⟩ ↦ ⟨k, hk1, hkn, hbk⟩,
    fun ⟨k, hk1, hkn, hbk⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hbk⟩⟩

/-- For any positive threshold `0 < b`, `cuSumStoppingTime M A b` coincides with
`cusumStoppingTime` on the selected log-likelihood-ratio increments. -/
theorem cuSumStoppingTime_eq_cusumStoppingTime (M : BanditQCDModel α K) (A : ControlPolicy α K)
    {b : ℝ} (hb : 0 < b) :
    cuSumStoppingTime M A b =
      cusumStoppingTime (fun k ω ↦ M.llr (A.action k ω) (ω (k, A.action k ω))) b := by
  ext ω
  refine withTop_eq_of_forall_coe_le fun n ↦ ?_
  rw [cuSumStoppingTime_le_iff, cusumStoppingTime_le_iff]
  constructor
  · rintro ⟨k, _, hkn, hbk⟩
    refine ⟨k, hkn, ?_⟩
    rw [← max_cuSumStat_eq_cusumProcess]
    exact hbk.trans (le_max_left _ _)
  · rintro ⟨k, hkn, hbk⟩
    rw [← max_cuSumStat_eq_cusumProcess] at hbk
    have hk_ne : k ≠ 0 := by
      rintro rfl
      simp only [cuSumStat_zero, max_self] at hbk
      exact hb.not_ge hbk
    have hmax : b ≤ cuSumStat M A k ω := by
      rcases le_total 0 (cuSumStat M A k ω) with h0 | h0
      · rwa [max_eq_left h0] at hbk
      · rw [max_eq_right h0] at hbk; exact absurd hbk hb.not_ge
    exact ⟨k, Nat.one_le_iff_ne_zero.mpr hk_ne, hkn, hmax⟩

/-- Periodically restarted UCB control policy $A_{\mathrm{UCB}}$ with variance proxy `v` and window
length `W`. -/
noncomputable def ucbCuSumPolicy (M : BanditQCDModel α K) [NeZero K] (v : ℝ) (W : ℕ) :
    ControlPolicy α K where
  action := restartedUCB v W (fun a n ω ↦ M.llr a (ω (n, a)))
  adapted n := by
    classical
    let R : Fin K → ℕ → SampleSpace α K → ℝ := fun a k ω ↦ M.llr a (ω (k, a))
    let act : ℕ → SampleSpace α K → Fin K := restartedUCB v W R
    change Measurable[obsFiltrationAux act n] (act n)
    induction n using Nat.strongRecOn with
    | ind n ih =>
      let m₀ : ℕ := (n / W) * W
      let t : ℕ := n % W
      have hm₀_add_t : m₀ + t = n := by
        dsimp only [m₀, t]; rw [Nat.mul_comm]; exact Nat.div_add_mod n W
      have hact_sub : ∀ k < t, act (m₀ + k) = ucbTrajectory v W R m₀ k := by
        intro k hk
        ext ω
        dsimp only [act, m₀]
        rw [restartedUCB_def]
        by_cases hW0 : W = 0
        · subst hW0; simp [t] at hk ⊢
        · have hW : 0 < W := Nat.pos_of_ne_zero hW0
          have htW : t < W := Nat.mod_lt n hW
          have hkt : k < W := hk.trans htW
          have hdiv : ((n / W) * W + k) / W = n / W := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hkt, zero_add]
          have hmod : ((n / W) * W + k) % W = k := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkt]
          rw [hdiv, hmod]
      have hact_eq : act n =
          fun ω ↦ ucbWindowAction v W (fun i ↦ act i ω) (fun i ↦ R (act i ω) i ω) m₀ t := by
        ext ω
        dsimp only [act, m₀, t]
        rw [restartedUCB_def, ucbTrajectory_eq_ucbWindowAction, ucbWindowAction_def, windowHist_def]
        congr 1
        apply congrArg (ucbStep v W)
        refine List.map_congr_left fun k hk ↦ ?_
        have hk_lt : k < n % W := List.mem_range.mp hk
        have hsub : (n / W) * W + k - (n / W) * W = k :=
          Nat.add_sub_cancel_left ((n / W) * W) k
        have heq_k : ucbTrajectory v W R ((n / W) * W) k ω = act ((n / W) * W + k) ω := by
          simpa [m₀] using (congrFun (hact_sub k hk_lt) ω).symm
        simp only [hsub, heq_k]
        dsimp only [act]
      rw [hact_eq]
      refine measurable_ucbWindowAction v W m₀ t fun k hk ↦ ?_
      have hmk_lt : m₀ + k < n := by omega
      have hmk1_le : m₀ + k + 1 ≤ n := by omega
      have hact_k_prev : Measurable[obsFiltrationAux act (m₀ + k)] (act (m₀ + k)) :=
        ih (m₀ + k) hmk_lt
      have hact_k_n : Measurable[obsFiltrationAux act n] (act (m₀ + k)) :=
        hact_k_prev.mono (obsFiltrationAux_mono act hmk_lt.le) le_rfl
      have hact_k_succ : Measurable[obsFiltrationAux act (m₀ + k + 1)] (act (m₀ + k)) :=
        hact_k_prev.mono (obsFiltrationAux_mono act (Nat.le_succ _)) le_rfl
      have hobs_k_succ : Measurable[obsFiltrationAux act (m₀ + k + 1)]
          (fun ω : SampleSpace α K ↦ ω (m₀ + k, act (m₀ + k) ω)) :=
        Measurable.of_comap_le le_sup_right
      have hrew_k_succ : Measurable[obsFiltrationAux act (m₀ + k + 1)]
          (fun ω : SampleSpace α K ↦ R (act (m₀ + k) ω) (m₀ + k) ω) :=
        M.measurable_uncurry_llr.comp (hact_k_succ.prodMk hobs_k_succ)
      exact ⟨hact_k_n, hrew_k_succ.mono (obsFiltrationAux_mono act hmk1_le) le_rfl⟩

/-- Definitional formula for `(ucbCuSumPolicy M v W).action`. -/
theorem ucbCuSumPolicy_def (M : BanditQCDModel α K) [NeZero K] (v : ℝ) (W : ℕ) :
    (ucbCuSumPolicy M v W).action = restartedUCB v W (fun a n ω ↦ M.llr a (ω (n, a))) := rfl

/-- Pointwise evaluation of `(ucbCuSumPolicy M v W).action`. -/
@[simp]
theorem ucbCuSumPolicy_action_apply (M : BanditQCDModel α K) [NeZero K] (v : ℝ) (W n : ℕ)
    (ω : SampleSpace α K) :
    (ucbCuSumPolicy M v W).action n ω =
      restartedUCB v W (fun a k ω' ↦ M.llr a (ω' (k, a))) n ω := rfl

/-- Within the first window `t < W`, `ucbCuSumPolicy` matches `ucbStep` on its realized LLR
history. -/
theorem ucbCuSumPolicy_action_eq_ucbStep (M : BanditQCDModel α K) [NeZero K] (v : ℝ) (W : ℕ)
    {t : ℕ} (ht : t < W) (ω : SampleSpace α K) :
    (ucbCuSumPolicy M v W).action t ω =
      ucbStep v W (windowHist (fun i ↦ (ucbCuSumPolicy M v W).action i ω)
        (fun i ↦ M.llr ((ucbCuSumPolicy M v W).action i ω)
          (ω (i, (ucbCuSumPolicy M v W).action i ω)))
        0 t) := by
  rw [ucbCuSumPolicy_action_apply, restartedUCB_eq_ucbTrajectory_of_lt v W _ ht ω,
    ucbTrajectory_eq_ucbWindowAction, ucbWindowAction_def, windowHist_def]
  apply congrArg (ucbStep v W)
  refine List.map_congr_left fun k hk ↦ ?_
  have hk_lt : k < W := (List.mem_range.mp hk).trans ht
  simp only [zero_add, Nat.sub_zero, ucbCuSumPolicy_action_apply,
    restartedUCB_eq_ucbTrajectory_of_lt v W _ hk_lt ω]

omit [MeasurableSpace α] in
private lemma ucbTrajectory_congr_omega [NeZero K] (v : ℝ) (W : ℕ)
    (R : Fin K → ℕ → SampleSpace α K → ℝ) (f : SampleSpace α K → SampleSpace α K) :
    ∀ t : ℕ, ∀ m₀ : ℕ, ∀ ω : SampleSpace α K,
      ucbTrajectory v W (fun a i ω' ↦ R a i (f ω')) m₀ t ω = ucbTrajectory v W R m₀ t (f ω) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro m₀ ω
    rw [ucbTrajectory_def, ucbTrajectory_def]
    congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    rw [ih k k.2 m₀ ω]

/-- Block-shift invariance of `ucbCuSumPolicy` across restart multiples `q * W` (`0 < W`). -/
theorem ucbCuSumPolicy_action_shift (M : BanditQCDModel α K) [NeZero K] (v : ℝ) {W : ℕ}
    (hW : 0 < W) (q k : ℕ) (ω : SampleSpace α K) :
    (ucbCuSumPolicy M v W).action (q * W + k) ω =
      (ucbCuSumPolicy M v W).action k (shiftSample (q * W) ω) := by
  rw [ucbCuSumPolicy_action_apply, ucbCuSumPolicy_action_apply,
    restartedUCB_shift v hW (fun a i ω' ↦ M.llr a (ω' (i, a))) q k ω,
    restartedUCB_def, restartedUCB_def]
  exact ucbTrajectory_congr_omega v W (fun a i ω' ↦ M.llr a (ω' (i, a)))
    (shiftSample (q * W)) (k % W) ((k / W) * W) ω

end Definitions

/-! ### Conditional Expectation Helper and Pre-Change MTFA Lower Bound -/

section ConditionalAndMTFA

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

/-- Measurability of the time-`t`, arm-`a` coordinate projection with respect to
`fullFiltration α K (t + 1)`. -/
theorem measurable_coord_fullFiltration (t : ℕ) (a : Fin K) :
    Measurable[fullFiltration α K (t + 1)] (fun ω : SampleSpace α K ↦ ω (t, a)) := by
  rw [fullFiltration_eq_blockSigma]
  exact TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun (q : ℕ × Fin K) (ω : SampleSpace α K) ↦ ω q)
    (S := {q : ℕ × Fin K | q.1 < t + 1}) (Nat.lt_succ_self t)

/-- Independence of time-`n`, arm-`a` coordinate from `A.filtration n` under any product-type law
whose `n`-th row is independent of `fullFiltration α K n`. -/
theorem indep_coord_filtration {P : Measure (SampleSpace α K)} (A : ControlPolicy α K)
    {n : ℕ}
    (hindep : ∀ a : Fin K, Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a))
      inferInstance) (fullFiltration α K n) P) (a : Fin K) :
    Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a)) inferInstance)
      (A.filtration n) P :=
  ProbabilityTheory.indep_of_indep_of_le_right (hindep a) (A.filtration_le_fullFiltration n)

/-- Integrability and conditional expectation formula for a randomized-arm observable
`ω ↦ g (A.action n ω) (ω (n, A.action n ω))` given `A.filtration n`. -/
theorem integrable_and_condExp_action_obs {P : Measure (SampleSpace α K)}
    [IsProbabilityMeasure P] (A : ControlPolicy α K) (n : ℕ)
    (hindep : ∀ a : Fin K, Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a))
      inferInstance) (A.filtration n) P)
    (g : Fin K → α → ℝ) (hg_meas : ∀ a, Measurable (g a))
    (hg_int : ∀ a, Integrable (g a) (P.map (fun ω : SampleSpace α K ↦ ω (n, a)))) :
    Integrable (fun ω : SampleSpace α K ↦ g (A.action n ω) (ω (n, A.action n ω))) P ∧
      P[fun ω : SampleSpace α K ↦ g (A.action n ω) (ω (n, A.action n ω)) | A.filtration n] =ᵐ[P]
        fun ω ↦ ∫ x, g (A.action n ω) x ∂(P.map (fun ω' : SampleSpace α K ↦
          ω' (n, A.action n ω))) := by
  classical
  let Y : Fin K → SampleSpace α K → α := fun a ω ↦ ω (n, a)
  let f : Fin K → SampleSpace α K → ℝ := fun a ω ↦ g a (Y a ω)
  let μ : Fin K → ℝ := fun a ↦ ∫ x, g a x ∂(P.map (Y a))
  let E : Fin K → Set (SampleSpace α K) := fun a ↦ {ω | A.action n ω = a}
  have hf_int : ∀ a : Fin K, Integrable (f a) P := fun a ↦
    (integrable_map_measure (hg_meas a).aestronglyMeasurable
      (measurable_pi_apply (n, a)).aemeasurable).mp (hg_int a)
  have hf_integral : ∀ a : Fin K, ∫ ω, f a ω ∂P = μ a := fun a ↦
    (integral_map (φ := Y a) (f := g a) (measurable_pi_apply (n, a)).aemeasurable
      (hg_int a).aestronglyMeasurable).symm
  have hE_ft : ∀ a : Fin K, MeasurableSet[A.filtration n] (E a) := fun a ↦
    A.measurable_action_filtration n (measurableSet_singleton a)
  have hE_amb : ∀ a : Fin K, MeasurableSet (E a) := fun a ↦ A.filtration.le n _ (hE_ft a)
  have hdecomp : (fun ω : SampleSpace α K ↦ g (A.action n ω) (ω (n, A.action n ω))) =
      fun ω ↦ ∑ a : Fin K, (E a).indicator (f a) ω := by
    ext ω
    rw [Finset.sum_eq_single (A.action n ω)]
    · simp [E, f, Y]
    · intro b _ hba
      rw [Set.indicator_of_notMem (by simp [E, Ne.symm hba])]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hint_ind : ∀ a : Fin K, Integrable ((E a).indicator (f a)) P := fun a ↦
    (hf_int a).indicator (hE_amb a)
  have hint_total : Integrable (fun ω ↦ g (A.action n ω) (ω (n, A.action n ω))) P := by
    rw [hdecomp]; exact integrable_finsetSum _ fun a _ ↦ hint_ind a
  refine ⟨hint_total, ?_⟩
  have hce_arm : ∀ a : Fin K, P[(E a).indicator (f a) | A.filtration n] =ᵐ[P]
      (E a).indicator (fun _ ↦ μ a) := by
    intro a
    have hY_le : MeasurableSpace.comap (Y a) inferInstance ≤
        (inferInstance : MeasurableSpace (SampleSpace α K)) :=
      (measurable_pi_apply (n, a)).comap_le
    have hf_sm : StronglyMeasurable[MeasurableSpace.comap (Y a) inferInstance] (f a) :=
      (hg_meas a).stronglyMeasurable.comp_measurable (comap_measurable (Y a))
    have hce_f : P[f a | A.filtration n] =ᵐ[P] fun _ ↦ μ a :=
      (condExp_indep_eq hY_le (A.filtration.le n) hf_sm (hindep a)).trans
        (by rw [hf_integral a])
    filter_upwards [condExp_indicator (hf_int a) (hE_ft a), hce_f] with ω h1 h2
    rw [h1]
    by_cases hω : ω ∈ E a
    · rw [Set.indicator_of_mem hω, h2, Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  have hce_sum : ∀ s : Finset (Fin K),
      P[fun ω ↦ ∑ a ∈ s, (E a).indicator (f a) ω | A.filtration n] =ᵐ[P]
        fun ω ↦ ∑ a ∈ s, (E a).indicator (fun _ ↦ μ a) ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 : (fun ω ↦ ∑ b ∈ insert a s, (E b).indicator (f b) ω) =
          (E a).indicator (f a) + fun ω ↦ ∑ b ∈ s, (E b).indicator (f b) ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [h1]
      filter_upwards [condExp_add (hint_ind a) (integrable_finsetSum s fun b _ ↦ hint_ind b)
          (A.filtration n), hce_arm a, ih] with ω hadd ha_eq hs_eq
      rw [hadd, Pi.add_apply, ha_eq, hs_eq]
      simp [Finset.sum_insert ha]
  rw [hdecomp]
  filter_upwards [hce_sum Finset.univ] with ω hω
  rw [hω]
  rw [Finset.sum_eq_single (A.action n ω)]
  · simp [E, μ, Y]
  · intro b _ hba
    rw [Set.indicator_of_notMem (by simp [E, Ne.symm hba])]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Integrability of `exp (M.llr a x)` with respect to the pre-change measure `M.preMeasure a`. -/
theorem integrable_exp_llr_preMeasure (M : BanditQCDModel α K) (a : Fin K) :
    Integrable (fun x ↦ Real.exp (M.llr a x)) (M.preMeasure a) := by
  rw [M.preMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (M.measurable_preDensity a).aemeasurable (ae_of_all _ (M.nonneg_preDensity a))]
  convert M.integrable_postDensity a using 2 with x
  rw [smul_eq_mul, mul_comm, M.exp_llr_mul_preDensity a x]

/-- **Pre-change MTFA lower bound**: for any causal control policy `A` and positive threshold
`0 < b`, `ENNReal.ofReal (Real.exp b) ≤ M.mtfa (cuSumStoppingTime M A b)`. -/
theorem ofReal_exp_le_mtfa_cuSumStoppingTime (M : BanditQCDModel α K) (A : ControlPolicy α K)
    {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal (Real.exp b) ≤ M.mtfa (cuSumStoppingTime M A b) := by
  let Z : ℕ → SampleSpace α K → ℝ := fun n ω ↦ M.llr (A.action n ω) (ω (n, A.action n ω))
  have hZ_meas : ∀ n, StronglyMeasurable[A.filtration (n + 1)] (Z n) :=
    fun n ↦ (measurable_action_obs_llr M A n).stronglyMeasurable
  have hstep : ∀ n : ℕ, Integrable (fun ω ↦ Real.exp (Z n ω)) M.preLaw ∧
      M.preLaw[fun ω ↦ Real.exp (Z n ω) | A.filtration n] =ᵐ[M.preLaw] 1 := by
    intro n
    have hind : ∀ a : Fin K, Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a))
        inferInstance) (A.filtration n) M.preLaw :=
      indep_coord_filtration A (indep_coord_fullFiltration_preLaw M n)
    obtain ⟨hint, hce⟩ := integrable_and_condExp_action_obs A n hind
      (fun a x ↦ Real.exp (M.llr a x)) (fun a ↦ (M.measurable_llr a).exp)
      (fun a ↦ by rw [M.preLaw_map_eval n a]; exact integrable_exp_llr_preMeasure M a)
    refine ⟨hint, hce.trans (Eventually.of_forall fun ω ↦ ?_)⟩
    simp only [Pi.one_apply]
    rw [M.preLaw_map_eval n (A.action n ω), M.integral_exp_llr_preMeasure (A.action n ω)]
  rw [M.mtfa_def, cuSumStoppingTime_eq_cusumStoppingTime M A hb]
  exact ofReal_exp_le_lintegral_cusumStoppingTime hb hZ_meas
    (fun n ↦ (hstep n).1) (fun n ↦ (hstep n).2.le)

/-- **Logarithmic MTFA calibration**: for any causal control policy `A` and `0 < γ`, setting
`b = Real.log γ` guarantees `ENNReal.ofReal γ ≤ M.mtfa (cuSumStoppingTime M A (Real.log γ))`. -/
theorem ofReal_le_mtfa_cuSumStoppingTime_log (M : BanditQCDModel α K) (A : ControlPolicy α K)
    {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal γ ≤ M.mtfa (cuSumStoppingTime M A (Real.log γ)) := by
  rcases lt_or_ge 1 γ with hγ1 | hγ1
  · simpa only [Real.exp_log hγ] using
      ofReal_exp_le_mtfa_cuSumStoppingTime M A (Real.log_pos hγ1)
  · calc ENNReal.ofReal γ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hγ1
      _ = ∫⁻ _, (1 : ℝ≥0∞) ∂M.preLaw := by simp
      _ ≤ ∫⁻ ω, ENat.toENNReal (cuSumStoppingTime M A (Real.log γ) ω) ∂M.preLaw :=
          lintegral_mono fun ω ↦
            ENat.toENNReal_one.symm.trans_le
              (ENat.toENNReal_mono (one_le_cuSumStoppingTime M A (Real.log γ) ω))
      _ = M.mtfa (cuSumStoppingTime M A (Real.log γ)) := rfl

/-- Pre-change MTFA lower bound specialized to `ucbCuSumPolicy M v W` at threshold `Real.log γ`.
-/
theorem ofReal_le_mtfa_ucbCuSum (M : BanditQCDModel α K) [NeZero K] (v : ℝ) (W : ℕ) {γ : ℝ}
    (hγ : 0 < γ) :
    ENNReal.ofReal γ ≤ M.mtfa (cuSumStoppingTime M (ucbCuSumPolicy M v W) (Real.log γ)) :=
  ofReal_le_mtfa_cuSumStoppingTime_log M (ucbCuSumPolicy M v W) hγ

end ConditionalAndMTFA

/-! ### Suffix-Restarted CuSum, Post-Change Finiteness, and Lemma 1 -/

section Lemma1

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

/-- Suffix-restarted CuSum statistic $C_{\ell:n}^A$ initialized at $0$ for $n \le \ell$ and
evolving via $C_{\ell:n+1}^A = \max(C_{\ell:n}^A, 0) + \mathrm{LLR}(A_n, X_{A_n, n})$ for
$n \ge \ell$. -/
noncomputable def cuSumFrom (M : BanditQCDModel α K) (A : ControlPolicy α K) (ℓ : ℕ) :
    ℕ → SampleSpace α K → ℝ
  | 0, _ => 0
  | n + 1, ω =>
      if n < ℓ then 0
      else max (cuSumFrom M A ℓ n ω) 0 + M.llr (A.action n ω) (ω (n, A.action n ω))

/-- Definitional recursion for `cuSumFrom`. -/
theorem cuSumFrom_def (M : BanditQCDModel α K) (A : ControlPolicy α K) (ℓ n : ℕ)
    (ω : SampleSpace α K) :
    cuSumFrom M A ℓ n ω = match n with
      | 0 => 0
      | k + 1 => if k < ℓ then 0
          else max (cuSumFrom M A ℓ k ω) 0 + M.llr (A.action k ω) (ω (k, A.action k ω)) := by
  cases n <;> rfl

/-- For `n ≤ ℓ`, `cuSumFrom M A ℓ n ω` vanishes identically. -/
@[simp]
theorem cuSumFrom_of_le (M : BanditQCDModel α K) (A : ControlPolicy α K) {ℓ n : ℕ} (h : n ≤ ℓ)
    (ω : SampleSpace α K) :
    cuSumFrom M A ℓ n ω = 0 := by
  cases n with
  | zero => rfl
  | succ k => simp [cuSumFrom, Nat.lt_of_succ_le h]

/-- One-step recursion for `cuSumFrom M A ℓ` when `ℓ ≤ n`. -/
theorem cuSumFrom_succ_of_le (M : BanditQCDModel α K) (A : ControlPolicy α K) {ℓ n : ℕ}
    (h : ℓ ≤ n) (ω : SampleSpace α K) :
    cuSumFrom M A ℓ (n + 1) ω =
      max (cuSumFrom M A ℓ n ω) 0 + M.llr (A.action n ω) (ω (n, A.action n ω)) := by
  simp [cuSumFrom, not_lt.mpr h]

/-- At `ℓ = 0`, `cuSumFrom M A 0` coincides with `cuSumStat M A`. -/
theorem cuSumFrom_zero_left (M : BanditQCDModel α K) (A : ControlPolicy α K) :
    cuSumFrom M A 0 = cuSumStat M A := by
  ext n ω
  induction n with
  | zero => rfl
  | succ n ih => rw [cuSumFrom_succ_of_le M A (Nat.zero_le n), cuSumStat_succ, ih]

/-- For `ℓ + 1 ≤ n`, `cuSumFrom M A ℓ n ω ≤ cuSumStat M A n ω`. -/
theorem cuSumFrom_le_cuSumStat (M : BanditQCDModel α K) (A : ControlPolicy α K) {ℓ n : ℕ}
    (h : ℓ + 1 ≤ n) (ω : SampleSpace α K) :
    cuSumFrom M A ℓ n ω ≤ cuSumStat M A n ω := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [cuSumFrom_succ_of_le M A le_rfl, cuSumFrom_of_le M A le_rfl, cuSumStat_succ]
    simp
  | succ k hk ih =>
    rw [cuSumFrom_succ_of_le M A (Nat.le_of_succ_le hk), cuSumStat_succ]
    gcongr

/-- Suffix-restarted CuSum stopping time
$T_{b, \ell}^A = \inf \{n \ge \ell + 1 : C_{\ell:n}^A \ge b\}$. -/
noncomputable def cuSumFromStoppingTime (M : BanditQCDModel α K) (A : ControlPolicy α K) (ℓ : ℕ)
    (b : ℝ) : SampleSpace α K → WithTop ℕ :=
  hittingAfter (cuSumFrom M A ℓ) (Set.Ici b) (ℓ + 1)

/-- Definitional formula for `cuSumFromStoppingTime`. -/
theorem cuSumFromStoppingTime_def (M : BanditQCDModel α K) (A : ControlPolicy α K) (ℓ : ℕ)
    (b : ℝ) :
    cuSumFromStoppingTime M A ℓ b = hittingAfter (cuSumFrom M A ℓ) (Set.Ici b) (ℓ + 1) := rfl

/-- `cuSumFromStoppingTime M A ℓ b ω` is at least `ℓ + 1`. -/
theorem succ_le_cuSumFromStoppingTime (M : BanditQCDModel α K) (A : ControlPolicy α K) (ℓ : ℕ)
    (b : ℝ) (ω : SampleSpace α K) :
    ((ℓ + 1 : ℕ) : WithTop ℕ) ≤ cuSumFromStoppingTime M A ℓ b ω :=
  le_hittingAfter (u := cuSumFrom M A ℓ) (s := Set.Ici b) (n := ℓ + 1) ω

/-- Pathwise dominance `cuSumStoppingTime M A b ω ≤ cuSumFromStoppingTime M A ℓ b ω`. -/
theorem cuSumStoppingTime_le_cuSumFromStoppingTime (M : BanditQCDModel α K) (A : ControlPolicy α K)
    (ℓ : ℕ) (b : ℝ) (ω : SampleSpace α K) :
    cuSumStoppingTime M A b ω ≤ cuSumFromStoppingTime M A ℓ b ω := by
  cases h : cuSumFromStoppingTime M A ℓ b ω with
  | top => exact le_top
  | coe k =>
    have hle : cuSumFromStoppingTime M A ℓ b ω ≤ (k : WithTop ℕ) := h.le
    rw [cuSumFromStoppingTime_def, natCast_eq_some, hittingAfter_le_iff] at hle
    obtain ⟨j, ⟨hj1, hjk⟩, hbj⟩ := hle
    exact (cuSumStoppingTime_le_iff M A).mpr ⟨j, (Nat.le_add_left 1 ℓ).trans hj1, hjk,
      (Set.mem_Ici.mp hbj).trans (cuSumFrom_le_cuSumStat M A hj1 ω)⟩

/-- At `ℓ = 0`, `cuSumFromStoppingTime M A 0 b` coincides with `cuSumStoppingTime M A b`. -/
theorem cuSumFromStoppingTime_zero_left (M : BanditQCDModel α K) (A : ControlPolicy α K) (b : ℝ) :
    cuSumFromStoppingTime M A 0 b = cuSumStoppingTime M A b := by
  simp [cuSumFromStoppingTime_def, cuSumFrom_zero_left, cuSumStoppingTime_def]

private lemma cuSumFrom_ucb_block_shift (M : BanditQCDModel α K) [NeZero K] (v : ℝ) {W : ℕ}
    (hW : 0 < W) (q : ℕ) :
    ∀ k : ℕ, ∀ ω : SampleSpace α K,
      cuSumFrom M (ucbCuSumPolicy M v W) (q * W) (q * W + k) ω =
        cuSumStat M (ucbCuSumPolicy M v W) k (shiftSample (q * W) ω) := by
  let A := ucbCuSumPolicy M v W
  intro k
  induction k with
  | zero =>
    intro ω
    rw [Nat.add_zero, cuSumFrom_of_le M A le_rfl, cuSumStat_zero]
  | succ k ih =>
    intro ω
    have hidx : q * W + (k + 1) = (q * W + k) + 1 := (Nat.add_assoc _ _ _).symm
    rw [hidx, cuSumFrom_succ_of_le M A (Nat.le_add_right (q * W) k), ih ω, cuSumStat_succ,
      ucbCuSumPolicy_action_shift M v hW q k ω, shiftSample_apply]

/-- Block-shift decomposition of `cuSumFromStoppingTime` for `ucbCuSumPolicy` at restart index
`q * W` (`0 < W`). -/
theorem cuSumFromStoppingTime_ucb_block_shift (M : BanditQCDModel α K) [NeZero K] (v : ℝ) {W : ℕ}
    (hW : 0 < W) (b : ℝ) (q : ℕ) (ω : SampleSpace α K) :
    cuSumFromStoppingTime M (ucbCuSumPolicy M v W) (q * W) b ω =
      ((q * W : ℕ) : WithTop ℕ) + cuSumStoppingTime M (ucbCuSumPolicy M v W) b
        (shiftSample (q * W) ω) := by
  let A := ucbCuSumPolicy M v W
  let ℓ := q * W
  refine withTop_eq_of_forall_coe_le fun n ↦ ?_
  by_cases hn : n < ℓ + 1
  · have h1 : ¬ cuSumFromStoppingTime M A ℓ b ω ≤ (n : WithTop ℕ) := by
      intro hle
      have hge : q * W + 1 ≤ n := by
        exact_mod_cast (succ_le_cuSumFromStoppingTime M A ℓ b ω).trans hle
      dsimp only [ℓ] at hn
      omega
    have h2 : ¬ ((ℓ : WithTop ℕ) + cuSumStoppingTime M A b (shiftSample ℓ ω) ≤
        (n : WithTop ℕ)) := by
      intro hle
      have hge1 : (ℓ : WithTop ℕ) + (1 : WithTop ℕ) ≤
          (ℓ : WithTop ℕ) + cuSumStoppingTime M A b (shiftSample ℓ ω) := by
        gcongr
        exact one_le_cuSumStoppingTime M A b (shiftSample ℓ ω)
      have hcast : ((ℓ + 1 : ℕ) : WithTop ℕ) = (ℓ : WithTop ℕ) + (1 : WithTop ℕ) :=
        Nat.cast_add ℓ 1
      have hge : q * W + 1 ≤ n := by
        exact_mod_cast (hcast.trans_le hge1).trans hle
      dsimp only [ℓ] at hn
      omega
    exact iff_of_false h1 h2
  · push Not at hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ℓ + m := ⟨n - ℓ, by omega⟩
    have hm1 : 1 ≤ m := by omega
    rw [cuSumFromStoppingTime_def, natCast_eq_some, hittingAfter_le_iff]
    dsimp only [ℓ]
    have hadd_le : ((q * W : ℕ) : WithTop ℕ) +
        cuSumStoppingTime M (ucbCuSumPolicy M v W) b (shiftSample (q * W) ω) ≤
          ((q * W + m : ℕ) : WithTop ℕ) ↔
        cuSumStoppingTime M (ucbCuSumPolicy M v W) b (shiftSample (q * W) ω) ≤
          (m : WithTop ℕ) := by
      rw [natCast_eq_some (q * W), natCast_eq_some (q * W + m), natCast_eq_some m]
      cases cuSumStoppingTime M (ucbCuSumPolicy M v W) b (shiftSample (q * W) ω) with
      | top => simp only [add_top, top_le_iff, WithTop.coe_ne_top]
      | coe a => exact_mod_cast (Nat.add_le_add_iff_left (n := q * W) (m := a) (k := m))
    refine Iff.trans ?_
      (hadd_le.trans (cuSumStoppingTime_le_iff M (ucbCuSumPolicy M v W))).symm
    constructor
    · rintro ⟨j, ⟨hj1, hjm⟩, hbj⟩
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = q * W + k := ⟨j - q * W, by omega⟩
      refine ⟨k, by omega, by omega, ?_⟩
      simpa only [← cuSumFrom_ucb_block_shift M v hW q k ω] using Set.mem_Ici.mp hbj
    · rintro ⟨k, hk1, hkm, hbk⟩
      refine ⟨q * W + k, ⟨by omega, by omega⟩, ?_⟩
      rw [Set.mem_Ici, cuSumFrom_ucb_block_shift M v hW q k ω]
      exact hbk

private lemma exists_pos_llr_threshold_of_hasSubgaussianLLR (M : BanditQCDModel α K) [NeZero K]
    {v : ℝ} (hsg : HasSubgaussianLLR M v) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ a : Fin K,
      p ≤ (M.preMeasure a).real {x | δ ≤ M.llr a x} ∧
        p ≤ (M.postMeasure a).real {x | δ ≤ M.llr a x} := by
  classical
  have hpre_pos : ∀ a : Fin K, 0 < (M.preMeasure a) {x | 0 < M.llr a x} := by
    intro a
    rw [pos_iff_ne_zero]
    intro hzero
    have hae_le : ∀ᵐ x ∂(M.preMeasure a), M.llr a x ≤ 0 := by
      rw [ae_iff]; convert hzero using 2 with x; simp
    have hf_nn : 0 ≤ᵐ[M.preMeasure a] fun x ↦ 1 - Real.exp (M.llr a x) := by
      filter_upwards [hae_le] with x hx
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx)
    have hf_int : Integrable (fun x ↦ 1 - Real.exp (M.llr a x)) (M.preMeasure a) :=
      (integrable_const 1).sub (integrable_exp_llr_preMeasure M a)
    have hf_zero : ∫ x, (1 - Real.exp (M.llr a x)) ∂(M.preMeasure a) = 0 := by
      rw [integral_sub (integrable_const 1) (integrable_exp_llr_preMeasure M a),
        integral_const, probReal_univ, one_smul, M.integral_exp_llr_preMeasure a, sub_self]
    have hae_eq := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp hf_zero
    have hae_llr : M.llr a =ᵐ[M.preMeasure a] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae_eq] with x hx
      have hexp : Real.exp (M.llr a x) = 1 := (sub_eq_zero.mp hx).symm
      rw [← Real.log_exp (M.llr a x), hexp, Real.log_one]
    have hrev0 : M.revKlDiv a = 0 := by
      rw [M.revKlDiv_eq_integral_preMeasure a]
      have hneg : (fun x ↦ -M.llr a x) =ᵐ[M.preMeasure a] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae_llr] with x hx; simp [hx]
      rw [integral_congr_ae hneg, integral_zero]
    exact (hsg.revKlDiv_pos a).ne' hrev0
  have hpost_pos : ∀ a : Fin K, 0 < (M.postMeasure a) {x | 0 < M.llr a x} := by
    intro a
    rw [pos_iff_ne_zero]
    intro hzero
    exact (hpre_pos a).ne' (M.preMeasure_absolutelyContinuous_postMeasure a hzero)
  have hunion : ∀ a : Fin K,
      {x | 0 < M.llr a x} = ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ M.llr a x} := by
    intro a; ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (by positivity) hn
  have hex_pre : ∀ a : Fin K,
      ∃ n : ℕ, 0 < (M.preMeasure a).real {x | 1 / ((n : ℝ) + 1) ≤ M.llr a x} := by
    intro a
    by_contra! hall
    have hnull : ∀ n : ℕ, (M.preMeasure a) {x | 1 / ((n : ℝ) + 1) ≤ M.llr a x} = 0 := by
      intro n
      have h0 : (M.preMeasure a).real {x | 1 / ((n : ℝ) + 1) ≤ M.llr a x} = 0 :=
        le_antisymm (hall n) measureReal_nonneg
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top _ _)
    have hu := measure_iUnion_null hnull
    rw [← hunion a] at hu
    exact (hpre_pos a).ne' hu
  have hex_post : ∀ a : Fin K,
      ∃ n : ℕ, 0 < (M.postMeasure a).real {x | 1 / ((n : ℝ) + 1) ≤ M.llr a x} := by
    intro a
    by_contra! hall
    have hnull : ∀ n : ℕ, (M.postMeasure a) {x | 1 / ((n : ℝ) + 1) ≤ M.llr a x} = 0 := by
      intro n
      have h0 : (M.postMeasure a).real {x | 1 / ((n : ℝ) + 1) ≤ M.llr a x} = 0 :=
        le_antisymm (hall n) measureReal_nonneg
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top _ _)
    have hu := measure_iUnion_null hnull
    rw [← hunion a] at hu
    exact (hpost_pos a).ne' hu
  choose n_pre hn_pre using hex_pre
  choose n_post hn_post using hex_post
  let N : ℕ := Finset.univ.sup (fun a ↦ max (n_pre a) (n_post a))
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hle_pre : ∀ a : Fin K, 0 < (M.preMeasure a).real {x | δ ≤ M.llr a x} := by
    intro a
    have hna : n_pre a ≤ N := (le_max_left _ _).trans
      (Finset.le_sup (f := fun b ↦ max (n_pre b) (n_post b)) (Finset.mem_univ a))
    have hδ_le : δ ≤ 1 / ((n_pre a : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.succ_le_succ hna)
    exact lt_of_lt_of_le (hn_pre a)
      (measureReal_mono (fun _ hx ↦ hδ_le.trans hx) (measure_ne_top _ _))
  have hle_post : ∀ a : Fin K, 0 < (M.postMeasure a).real {x | δ ≤ M.llr a x} := by
    intro a
    have hna : n_post a ≤ N := (le_max_right _ _).trans
      (Finset.le_sup (f := fun b ↦ max (n_pre b) (n_post b)) (Finset.mem_univ a))
    have hδ_le : δ ≤ 1 / ((n_post a : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.succ_le_succ hna)
    exact lt_of_lt_of_le (hn_post a)
      (measureReal_mono (fun _ hx ↦ hδ_le.trans hx) (measure_ne_top _ _))
  let p : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun a ↦ min ((M.preMeasure a).real {x | δ ≤ M.llr a x})
      ((M.postMeasure a).real {x | δ ≤ M.llr a x}))
  have hp_pos : 0 < p := by
    rw [Finset.lt_inf'_iff]; intro a _; exact lt_min (hle_pre a) (hle_post a)
  have hp_le_one : p ≤ 1 := by
    obtain ⟨a₀⟩ := (inferInstance : Nonempty (Fin K))
    have hle1 : (M.preMeasure a₀).real {x | δ ≤ M.llr a₀ x} ≤ 1 := by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    exact (Finset.inf'_le _ (Finset.mem_univ a₀)).trans ((min_le_left _ _).trans hle1)
  refine ⟨δ, hδ_pos, p, hp_pos, hp_le_one, fun a ↦ ?_⟩
  have ha := Finset.inf'_le (f := fun b ↦ min ((M.preMeasure b).real {x | δ ≤ M.llr b x})
    ((M.postMeasure b).real {x | δ ≤ M.llr b x})) (Finset.mem_univ a)
  exact ⟨ha.trans (min_le_left _ _), ha.trans (min_le_right _ _)⟩

private lemma toENNReal_eq_tsum_ite_lt (t : WithTop ℕ) :
    ENat.toENNReal t = ∑' n : ℕ, if (n : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0 := by
  cases t with
  | top =>
    refine ENat.toENNReal_top.trans ?_
    symm
    have hite : ∀ n : ℕ, (if (n : WithTop ℕ) < (⊤ : WithTop ℕ) then (1 : ℝ≥0∞) else 0) = 1 :=
      fun n ↦ ite_eq_left (WithTop.coe_lt_top n)
    simp_rw [hite]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  | coe k =>
    refine (ENat.toENNReal_coe k).trans ?_
    symm
    rw [tsum_eq_sum (s := Finset.range k)]
    · calc (∑ n ∈ Finset.range k, if (n : WithTop ℕ) < (k : WithTop ℕ) then (1 : ℝ≥0∞) else 0)
          = ∑ _ ∈ Finset.range k, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun n hn ↦
              ite_eq_left (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hn))
        _ = (k : ℝ≥0∞) := by simp
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      exact ite_eq_right (not_lt.mpr (WithTop.coe_le_coe.mpr hn))

private lemma lintegral_toENNReal_eq_tsum_measure_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂P = ∑' n : ℕ, P {ω | (n : WithTop ℕ) < τ ω} := by
  have hmeas : ∀ n : ℕ,
      Measurable (fun ω : Ω ↦ if (n : WithTop ℕ) < τ ω then (1 : ℝ≥0∞) else 0) := by
    intro n
    have hs : MeasurableSet {ω : Ω | (n : WithTop ℕ) < τ ω} := ℱ.le n _ (hτ.measurableSet_gt n)
    exact Measurable.ite hs measurable_const measurable_const
  simp_rw [toENNReal_eq_tsum_ite_lt]
  rw [lintegral_tsum (fun n ↦ (hmeas n).aemeasurable)]
  refine tsum_congr fun n ↦ ?_
  have hs : MeasurableSet {ω : Ω | (n : WithTop ℕ) < τ ω} := ℱ.le n _ (hτ.measurableSet_gt n)
  have heq : (fun ω : Ω ↦ if (n : WithTop ℕ) < τ ω then (1 : ℝ≥0∞) else 0) =
      {ω : Ω | (n : WithTop ℕ) < τ ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext ω; simp [Set.indicator_apply]
  rw [heq, lintegral_indicator hs, setLIntegral_const, one_mul]

private lemma tsum_ofReal_pow_div_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {N : ℕ} (hN : 1 ≤ N) :
    (∑' n : ℕ, ENNReal.ofReal (r ^ (n / N))) ≤ ENNReal.ofReal ((N : ℝ) / (1 - r)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hblock : ∀ M : ℕ,
      (∑ n ∈ Finset.range (M * N), ENNReal.ofReal (r ^ (n / N))) =
        ENNReal.ofReal ((N : ℝ) * ∑ k ∈ Finset.range M, r ^ k) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hmul : (M + 1) * N = M * N + N := Nat.succ_mul M N
      rw [hmul, ← Finset.sum_range_add_sum_Ico (fun n ↦ ENNReal.ofReal (r ^ (n / N)))
        (Nat.le_add_right (M * N) N), ih]
      have hico : (∑ n ∈ Finset.Ico (M * N) (M * N + N), ENNReal.ofReal (r ^ (n / N))) =
          ENNReal.ofReal ((N : ℝ) * r ^ M) := by
        have hcongr : (∑ n ∈ Finset.Ico (M * N) (M * N + N), ENNReal.ofReal (r ^ (n / N))) =
            ∑ _ ∈ Finset.Ico (M * N) (M * N + N), ENNReal.ofReal (r ^ M) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          have hdiv : n / N = M := by
            obtain ⟨j, rfl⟩ : ∃ j, n = M * N + j := ⟨n - M * N, by omega⟩
            have hj : j < N := by omega
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hj, zero_add]
          rw [hdiv]
        rw [hcongr]
        simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      rw [hico, ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg N)
            (Finset.sum_nonneg fun k _ ↦ pow_nonneg hr0 k))
          (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0 M)),
        Finset.sum_range_succ, mul_add]
  have hgeom : ∀ M : ℕ, (N : ℝ) * ∑ k ∈ Finset.range M, r ^ k ≤ (N : ℝ) / (1 - r) := by
    intro M
    have htele : (1 - r) * ∑ k ∈ Finset.range M, r ^ k = 1 - r ^ M := by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hsum_le : ∑ k ∈ Finset.range M, r ^ k ≤ 1 / (1 - r) :=
      (le_div_iff₀ h1r).mpr (by linarith [pow_nonneg hr0 M])
    calc (N : ℝ) * ∑ k ∈ Finset.range M, r ^ k ≤ (N : ℝ) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg N)
      _ = (N : ℝ) / (1 - r) := by ring
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun m ↦ ?_
  have hm_le : m ≤ (m + 1) * N := by
    calc m ≤ m + 1 := Nat.le_succ m
      _ = (m + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (m + 1) * N := Nat.mul_le_mul_left (m + 1) hN
  calc (∑ n ∈ Finset.range m, ENNReal.ofReal (r ^ (n / N)))
      ≤ ∑ n ∈ Finset.range ((m + 1) * N), ENNReal.ofReal (r ^ (n / N)) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hm_le)
    _ = ENNReal.ofReal ((N : ℝ) * ∑ k ∈ Finset.range (m + 1), r ^ k) := hblock (m + 1)
    _ ≤ ENNReal.ofReal ((N : ℝ) / (1 - r)) := ENNReal.ofReal_le_ofReal (hgeom (m + 1))

private lemma lintegral_cuSumStoppingTime_lt_top_postLaw (M : BanditQCDModel α K) [NeZero K]
    {v : ℝ} (hsg : HasSubgaussianLLR M v) (A : ControlPolicy α K) (ν : ℕ)
    (A_set : Finset (Fin K)) {b : ℝ} (_hb : 0 < b) :
    ∫⁻ ω, ENat.toENNReal (cuSumStoppingTime M A b ω) ∂(M.postLaw ν A_set) < ⊤ := by
  let P := M.postLaw ν A_set
  let τ := cuSumStoppingTime M A b
  let Z : ℕ → SampleSpace α K → ℝ := fun t ω ↦ M.llr (A.action t ω) (ω (t, A.action t ω))
  have hτ : IsStoppingTime A.filtration τ := isStoppingTime_cuSumStoppingTime M A b
  obtain ⟨δ, hδ_pos, p, hp_pos, hp_le_one, hp_arm⟩ :=
    exists_pos_llr_threshold_of_hasSubgaussianLLR M hsg
  let m : ℕ := ⌈b / δ⌉₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hmb : b ≤ (m : ℝ) * δ := by
    have hceil : b / δ ≤ (⌈b / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hm_ge : b / δ ≤ (m : ℝ) := hceil.trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hδ_pos).mp hm_ge
  let g : Fin K → α → ℝ := fun a x ↦ if δ ≤ M.llr a x then (1 : ℝ) else 0
  have hg_meas : ∀ a, Measurable (g a) := fun a ↦
    Measurable.ite (measurableSet_le measurable_const (M.measurable_llr a))
      measurable_const measurable_const
  have hg_int_μ : ∀ (a : Fin K) (μ : Measure α) [IsProbabilityMeasure μ], Integrable (g a) μ := by
    intro a μ _
    exact Integrable.of_bound (hg_meas a).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by dsimp only [g]; split_ifs <;> simp)
  have hg_int_eq : ∀ (a : Fin K) (μ : Measure α),
      ∫ x, g a x ∂μ = μ.real {x | δ ≤ M.llr a x} := by
    intro a μ
    have hm : MeasurableSet {x | δ ≤ M.llr a x} :=
      measurableSet_le measurable_const (M.measurable_llr a)
    have heq : g a = {x | δ ≤ M.llr a x}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; simp [g, Set.indicator_apply]
    rw [heq, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  have hind_step : ∀ (t : ℕ) {B : Set (SampleSpace α K)} (hB : MeasurableSet[A.filtration t] B),
      p * P.real B ≤ P.real (B ∩ {ω | δ ≤ Z t ω}) := by
    intro t B hB
    have hg_int : ∀ a, Integrable (g a) (P.map (fun ω ↦ ω (t, a))) := by
      intro a
      have : IsProbabilityMeasure (P.map (fun ω : SampleSpace α K ↦ ω (t, a))) := by
        rw [M.postLaw_map_eval ν A_set t a]; split_ifs <;> infer_instance
      exact hg_int_μ a _
    have hind : ∀ a : Fin K, Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (t, a))
        inferInstance) (A.filtration t) P :=
      indep_coord_filtration A (indep_coord_fullFiltration_postLaw M ν A_set t)
    obtain ⟨hint_g, hce_g⟩ := integrable_and_condExp_action_obs A t hind g hg_meas hg_int
    have hZ_meas : MeasurableSet {ω | δ ≤ Z t ω} :=
      measurableSet_le measurable_const ((measurable_action_obs_llr M A t).mono
        (A.filtration.le (t + 1)) le_rfl)
    have hB_amb : MeasurableSet B := A.filtration.le t _ hB
    have hg_eq : (fun ω : SampleSpace α K ↦ g (A.action t ω) (ω (t, A.action t ω))) =
        {ω | δ ≤ Z t ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [g, Z, Set.indicator_apply]
    have hce_ge : ∀ᵐ ω ∂P, p ≤ P[fun ω' ↦ g (A.action t ω') (ω' (t, A.action t ω')) |
        A.filtration t] ω := by
      filter_upwards [hce_g] with ω hω
      rw [hω, M.postLaw_map_eval ν A_set t (A.action t ω)]
      by_cases hcond : ν ≤ t ∧ A.action t ω ∈ A_set
      · rw [ite_eq_left hcond, hg_int_eq]; exact (hp_arm (A.action t ω)).2
      · rw [ite_eq_right hcond, hg_int_eq]; exact (hp_arm (A.action t ω)).1
    calc p * P.real B = ∫ _ in B, p ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in B, P[fun ω' ↦ g (A.action t ω') (ω' (t, A.action t ω')) | A.filtration t] ω ∂P :=
          setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top P B))
            integrable_condExp.integrableOn (ae_restrict_of_ae hce_ge)
      _ = ∫ ω in B, g (A.action t ω) (ω (t, A.action t ω)) ∂P :=
          setIntegral_condExp (A.filtration.le t) hint_g hB
      _ = ∫ ω in B, {ω' | δ ≤ Z t ω'}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by simp_rw [hg_eq]
      _ = ∫ ω, (B ∩ {ω' | δ ≤ Z t ω'}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [← integral_indicator hB_amb, Set.indicator_indicator, Set.inter_comm]
      _ = P.real (B ∩ {ω | δ ≤ Z t ω}) := by
          rw [integral_indicator (hB_amb.inter hZ_meas), setIntegral_const, smul_eq_mul, mul_one]
  let E : ℕ → Set (SampleSpace α K) := fun r ↦ {ω | ((r * m : ℕ) : WithTop ℕ) < τ ω}
  have hE_meas : ∀ r : ℕ, MeasurableSet[A.filtration (r * m)] (E r) :=
    fun r ↦ hτ.measurableSet_gt (r * m)
  have hdecay : ∀ r : ℕ, P.real (E (r + 1)) ≤ (1 - p ^ m) * P.real (E r) := by
    intro r
    let B : ℕ → Set (SampleSpace α K) := Nat.rec (E r)
      (fun k S ↦ S ∩ {ω | δ ≤ Z (r * m + k) ω})
    have hB_meas : ∀ k : ℕ, MeasurableSet[A.filtration (r * m + k)] (B k) := by
      intro k
      induction k with
      | zero => simpa [B] using hE_meas r
      | succ k ih =>
        refine (A.filtration.mono (Nat.le_succ _) _ ih).inter ?_
        exact measurableSet_le measurable_const (measurable_action_obs_llr M A (r * m + k))
    have hB_prob : ∀ k : ℕ, p ^ k * P.real (E r) ≤ P.real (B k) := by
      intro k
      induction k with
      | zero => simp [B]
      | succ k ih =>
        calc p ^ (k + 1) * P.real (E r) = p * (p ^ k * P.real (E r)) := by ring
          _ ≤ p * P.real (B k) := mul_le_mul_of_nonneg_left ih hp_pos.le
          _ ≤ P.real (B (k + 1)) := hind_step (r * m + k) (hB_meas k)
    have hB_mem : ∀ k : ℕ, ∀ ω ∈ B k, ω ∈ E r ∧ ∀ j < k, δ ≤ Z (r * m + j) ω := by
      intro k
      induction k with
      | zero => intro ω hω; exact ⟨hω, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro ω ⟨hωk, hZk⟩
        obtain ⟨hEr, hlt⟩ := ih ω hωk
        refine ⟨hEr, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | rfl
        · exact hlt j hlt'
        · exact hZk
    have hBm_sub : B m ⊆ E r \ E (r + 1) := by
      intro ω hω
      obtain ⟨hEr, hZ_all⟩ := hB_mem m ω hω
      refine ⟨hEr, fun h_gt ↦ ?_⟩
      have hdrift_j : ∀ j : ℕ, 1 ≤ j → j ≤ m → (j : ℝ) * δ ≤ cuSumStat M A (r * m + j) ω := by
        intro j hj1 hjm
        induction j, hj1 using Nat.le_induction with
        | base =>
          rw [cuSumStat_succ]
          have hZ0 := hZ_all 0 (by omega)
          rw [Nat.add_zero] at hZ0
          simp only [Nat.cast_one, one_mul]
          linarith [le_max_right (cuSumStat M A (r * m) ω) 0]
        | succ j hj1 ih =>
          have hidx : r * m + (j + 1) = (r * m + j) + 1 := (Nat.add_assoc _ _ _).symm
          rw [hidx, cuSumStat_succ]
          have hZj := hZ_all j (by omega)
          have hih := ih (Nat.le_of_succ_le hjm)
          push_cast
          linarith [le_max_left (cuSumStat M A (r * m + j) ω) 0]
      have hCm : b ≤ cuSumStat M A ((r + 1) * m) ω := by
        rw [Nat.succ_mul]
        exact hmb.trans (hdrift_j m hm1 le_rfl)
      have hτ_le : τ ω ≤ (((r + 1) * m : ℕ) : WithTop ℕ) := by
        rw [cuSumStoppingTime_le_iff]
        exact ⟨(r + 1) * m, Nat.mul_pos (Nat.succ_pos r) hm1, le_rfl, hCm⟩
      exact h_gt.not_ge hτ_le
    have hE_sub : E (r + 1) ⊆ E r := fun ω hω ↦
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.mul_le_mul_right m (Nat.le_succ r))) hω
    have hE1_amb : MeasurableSet (E (r + 1)) := A.filtration.le ((r + 1) * m) _ (hE_meas (r + 1))
    have hdiff : P.real (E r \ E (r + 1)) = P.real (E r) - P.real (E (r + 1)) :=
      measureReal_sdiff hE_sub hE1_amb (measure_ne_top P _)
    have hBm_le : p ^ m * P.real (E r) ≤ P.real (E r) - P.real (E (r + 1)) := by
      rw [← hdiff]
      exact (hB_prob m).trans (measureReal_mono hBm_sub (measure_ne_top P _))
    linarith
  have hE_pow : ∀ r : ℕ, P.real (E r) ≤ (1 - p ^ m) ^ r := by
    intro r
    induction r with
    | zero =>
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    | succ r ih =>
      have h1pm : 0 ≤ 1 - p ^ m := sub_nonneg.mpr (pow_le_one₀ hp_pos.le hp_le_one)
      calc P.real (E (r + 1)) ≤ (1 - p ^ m) * P.real (E r) := hdecay r
        _ ≤ (1 - p ^ m) * (1 - p ^ m) ^ r := mul_le_mul_of_nonneg_left ih h1pm
        _ = (1 - p ^ m) ^ (r + 1) := (pow_succ' _ r).symm
  rw [lintegral_toENNReal_eq_tsum_measure_gt hτ]
  have hterm_le : ∀ n : ℕ,
      P {ω | (n : WithTop ℕ) < τ ω} ≤ ENNReal.ofReal ((1 - p ^ m) ^ (n / m)) := by
    intro n
    have hsub : {ω | (n : WithTop ℕ) < τ ω} ⊆ E (n / m) := fun ω hω ↦
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.div_mul_le_self n m)) hω
    calc P {ω | (n : WithTop ℕ) < τ ω} ≤ P (E (n / m)) := measure_mono hsub
      _ = ENNReal.ofReal (P.real (E (n / m))) := (ofReal_measureReal (measure_ne_top P _)).symm
      _ ≤ ENNReal.ofReal ((1 - p ^ m) ^ (n / m)) := ENNReal.ofReal_le_ofReal (hE_pow (n / m))
  exact (tsum_le_tsum hterm_le).trans_lt
    ((tsum_ofReal_pow_div_le (sub_nonneg.mpr (pow_le_one₀ hp_pos.le hp_le_one))
      (sub_lt_self 1 (pow_pos hp_pos m)) hm1).trans_lt ENNReal.ofReal_lt_top)

/-- Under `HasSubgaussianLLR M v`, `cuSumStoppingTime M A b` (`0 < b`) is `M.postLaw ν A_set`-a.s.
finite for every causal policy `A`, change-point `ν`, and affected subset `A_set`. -/
theorem ae_cuSumStoppingTime_ne_top_postLaw (M : BanditQCDModel α K) [NeZero K] {v : ℝ}
    (hsg : HasSubgaussianLLR M v) (A : ControlPolicy α K) (ν : ℕ) (A_set : Finset (Fin K))
    {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂(M.postLaw ν A_set), cuSumStoppingTime M A b ω ≠ ⊤ :=
  (isStoppingTime_cuSumStoppingTime M A b).ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_cuSumStoppingTime_lt_top_postLaw M hsg A ν A_set hb).ne

/-- Under `HasSubgaussianLLR M v`, the detection delay `delayRV (cuSumStoppingTime M A b) ν` is
`M.postLaw ν A_set`-integrable for every causal policy `A`, `ν : ℕ`, `A_set`, and `0 < b`. -/
theorem integrable_delayRV_cuSumStoppingTime_postLaw (M : BanditQCDModel α K) [NeZero K] {v : ℝ}
    (hsg : HasSubgaussianLLR M v) (A : ControlPolicy α K) (ν : ℕ) (A_set : Finset (Fin K))
    {b : ℝ} (hb : 0 < b) :
    Integrable (delayRV (cuSumStoppingTime M A b) ν) (M.postLaw ν A_set) := by
  let P := M.postLaw ν A_set
  let τ := cuSumStoppingTime M A b
  have hτ : IsStoppingTime A.filtration τ := isStoppingTime_cuSumStoppingTime M A b
  have hfin := ae_cuSumStoppingTime_ne_top_postLaw M hsg A ν A_set hb
  have hlt := lintegral_cuSumStoppingTime_lt_top_postLaw M hsg A ν A_set hb
  have hm : Measurable (delayRV τ ν) := measurable_delayRV hτ.measurable' ν
  refine ⟨hm.stronglyMeasurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (delayRV_nonneg τ ν))).mpr ?_⟩
  have hae_le : ∀ᵐ ω ∂P, ENNReal.ofReal (delayRV τ ν ω) ≤ ENat.toENNReal (τ ω) := by
    filter_upwards [hfin] with ω hω
    lift τ ω to ℕ using hω with k hk
    rw [delayRV_of_coe ν hk.symm]
    exact (ENNReal.ofReal_natCast (k - ν)).trans_le
      ((Nat.cast_le.mpr (Nat.sub_le k ν)).trans_eq (ENat.toENNReal_coe k).symm)
  exact (lintegral_mono_ae hae_le).trans_lt hlt

/-- **Lemma 1 (change-point shift reduction)**: for `1 ≤ W`, `0 < b`, `HasSubgaussianLLR M v`,
and nonempty `A_set`, the conditional expected delay of UCB-CuSum given `A.filtration ν` under
`M.postLaw ν A_set` is bounded almost surely by `W` plus the immediate-change expected delay at
`ν = 0`. -/
theorem lemma1_condExp_delay_le (M : BanditQCDModel α K) [NeZero K] {v : ℝ}
    (hsg : HasSubgaussianLLR M v) {W : ℕ} (hW : 1 ≤ W) {b : ℝ} (hb : 0 < b)
    (ν : ℕ) {A_set : Finset (Fin K)} (_hA : A_set.Nonempty) :
    ∀ᵐ ω ∂(M.postLaw ν A_set),
      (M.postLaw ν A_set)[delayRV (cuSumStoppingTime M (ucbCuSumPolicy M v W) b) ν |
        (ucbCuSumPolicy M v W).filtration ν] ω ≤
        (W : ℝ) + ∫ ω', delayRV (cuSumStoppingTime M (ucbCuSumPolicy M v W) b) 0 ω'
          ∂(M.postLaw 0 A_set) := by
  let A := ucbCuSumPolicy M v W
  let τ := cuSumStoppingTime M A b
  let q : ℕ := (ν + W - 1) / W
  let ℓ : ℕ := q * W
  let τ_from := cuSumFromStoppingTime M A ℓ b
  let P_ν := M.postLaw ν A_set
  let P_0 := M.postLaw 0 A_set
  have hW_pos : 0 < W := Nat.zero_lt_of_lt hW
  have hdm : q * W + (ν + W - 1) % W = ν + W - 1 := by
    dsimp only [q]; rw [Nat.mul_comm]; exact Nat.div_add_mod (ν + W - 1) W
  have hmod : (ν + W - 1) % W < W := Nat.mod_lt (ν + W - 1) hW_pos
  have hνℓ : ν ≤ ℓ := by dsimp only [ℓ]; omega
  have hℓ_sub : ℓ - ν ≤ W := by dsimp only [ℓ]; omega
  have hfin0 : ∀ᵐ ω' ∂P_0, τ ω' ≠ ⊤ := ae_cuSumStoppingTime_ne_top_postLaw M hsg A 0 A_set hb
  have hint0 : Integrable (delayRV τ 0) P_0 :=
    integrable_delayRV_cuSumStoppingTime_postLaw M hsg A 0 A_set hb
  have hint_ν : Integrable (delayRV τ ν) P_ν :=
    integrable_delayRV_cuSumStoppingTime_postLaw M hsg A ν A_set hb
  have hmap : P_ν.map (shiftSample ℓ) = P_0 := map_shiftSample_postLaw M hνℓ A_set
  have hfin_shift : ∀ᵐ ω ∂P_ν, τ (shiftSample ℓ ω) ≠ ⊤ := by
    rw [← hmap] at hfin0
    exact ae_of_ae_map (measurable_shiftSample ℓ).aemeasurable hfin0
  have hint_shift : Integrable (fun ω ↦ delayRV τ 0 (shiftSample ℓ ω)) P_ν := by
    have hτ_meas : Measurable (delayRV τ 0) :=
      measurable_delayRV (isStoppingTime_cuSumStoppingTime M A b).measurable' 0
    refine (integrable_map_measure hτ_meas.aestronglyMeasurable
      (measurable_shiftSample ℓ).aemeasurable).mp ?_
    rwa [hmap]
  have hint_rhs : Integrable (fun ω ↦ ((ℓ - ν : ℕ) : ℝ) + delayRV τ 0 (shiftSample ℓ ω)) P_ν :=
    (integrable_const _).add hint_shift
  have hpt_ae : delayRV τ ν ≤ᵐ[P_ν] fun ω ↦ ((ℓ - ν : ℕ) : ℝ) + delayRV τ 0 (shiftSample ℓ ω) := by
    filter_upwards [hfin_shift] with ω hω_ne
    have hshift_eq : τ_from ω = (ℓ : WithTop ℕ) + τ (shiftSample ℓ ω) :=
      cuSumFromStoppingTime_ucb_block_shift M v hW_pos b q ω
    have hle_from : τ ω ≤ τ_from ω := cuSumStoppingTime_le_cuSumFromStoppingTime M A ℓ b ω
    lift τ (shiftSample ℓ ω) to ℕ using hω_ne with k hk
    have hfrom_coe : τ_from ω = ((ℓ + k : ℕ) : WithTop ℕ) :=
      hshift_eq.trans (WithTop.coe_add ℓ k).symm
    have hτ_le_coe : τ ω ≤ ((ℓ + k : ℕ) : WithTop ℕ) := hle_from.trans_eq hfrom_coe
    calc delayRV τ ν ω ≤ (((ℓ + k) - ν : ℕ) : ℝ) := delayRV_le_of_le ν hτ_le_coe
      _ = (((ℓ - ν) + k : ℕ) : ℝ) := by congr 1; omega
      _ = ((ℓ - ν : ℕ) : ℝ) + (k : ℝ) := Nat.cast_add (ℓ - ν) k
      _ = ((ℓ - ν : ℕ) : ℝ) + delayRV τ 0 (shiftSample ℓ ω) := by
          rw [delayRV_of_coe 0 hk.symm]; simp
  have hce_mono := condExp_mono (m := A.filtration ν) hint_ν hint_rhs hpt_ae
  have hce_add := condExp_add (integrable_const ((ℓ - ν : ℕ) : ℝ)) hint_shift (A.filtration ν)
  have hind_shift : Indep (MeasurableSpace.comap (shiftSample (α := α) (K := K) ℓ) inferInstance)
      (A.filtration ν) P_ν :=
    ProbabilityTheory.indep_of_indep_of_le_right
      (indep_shiftSample_fullFiltration_postLaw M ν A_set ℓ)
      ((A.filtration_le_fullFiltration ν).trans ((fullFiltration α K).mono hνℓ))
  have hτ_meas0 : Measurable (delayRV τ 0) :=
    measurable_delayRV (isStoppingTime_cuSumStoppingTime M A b).measurable' 0
  have hτ_sm : StronglyMeasurable[MeasurableSpace.comap (shiftSample (α := α) (K := K) ℓ)
      inferInstance] (fun ω ↦ delayRV τ 0 (shiftSample ℓ ω)) :=
    (hτ_meas0.comp (comap_measurable _)).stronglyMeasurable
  have hce_indep : P_ν[fun ω ↦ delayRV τ 0 (shiftSample ℓ ω) | A.filtration ν] =ᵐ[P_ν]
      fun _ ↦ ∫ ω', delayRV τ 0 ω' ∂P_0 := by
    refine (condExp_indep_eq (measurable_shiftSample ℓ).comap_le (A.filtration.le ν) hτ_sm
      hind_shift).trans ?_
    have hint_eq : ∫ ω, delayRV τ 0 (shiftSample ℓ ω) ∂P_ν = ∫ ω', delayRV τ 0 ω' ∂P_0 := by
      have hasm0 : AEStronglyMeasurable (delayRV τ 0) (P_ν.map (shiftSample ℓ)) :=
        hmap.symm ▸ hτ_meas0.aestronglyMeasurable
      rw [← hmap]
      exact (integral_map (f := delayRV τ 0) (measurable_shiftSample ℓ).aemeasurable hasm0).symm
    rw [hint_eq]
  have hadd_fn : (fun ω ↦ ((ℓ - ν : ℕ) : ℝ) + delayRV τ 0 (shiftSample ℓ ω)) =
      (fun _ ↦ ((ℓ - ν : ℕ) : ℝ)) + (fun ω ↦ delayRV τ 0 (shiftSample ℓ ω)) := rfl
  rw [hadd_fn] at hce_mono
  filter_upwards [hce_mono, hce_add, hce_indep] with ω h1 h2 h3
  rw [h2, Pi.add_apply, condExp_const (A.filtration.le ν), h3] at h1
  have hW_cast : ((ℓ - ν : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast hℓ_sub
  linarith

/-- Worst-case average detection delay (`WADD`) upper bound from Lemma 1: for `1 ≤ W`, `0 < b`,
`HasSubgaussianLLR M v`, and nonempty `A_set`, `M.wadd` is bounded by `W` plus the immediate-change
expected delay at `ν = 0`. -/
theorem wadd_cuSum_le_add_delay_zero (M : BanditQCDModel α K) [NeZero K] {v : ℝ}
    (hsg : HasSubgaussianLLR M v) {W : ℕ} (hW : 1 ≤ W) {b : ℝ} (hb : 0 < b)
    {A_set : Finset (Fin K)} (hA : A_set.Nonempty) :
    M.wadd A_set (ucbCuSumPolicy M v W) (cuSumStoppingTime M (ucbCuSumPolicy M v W) b) ≤
      ENNReal.ofReal ((W : ℝ) + ∫ ω', delayRV (cuSumStoppingTime M (ucbCuSumPolicy M v W) b) 0 ω'
        ∂(M.postLaw 0 A_set)) :=
  M.wadd_le_ofReal_of_condExp_le A_set (ucbCuSumPolicy M v W)
    (cuSumStoppingTime M (ucbCuSumPolicy M v W) b)
    (fun ν ↦ ae_cuSumStoppingTime_ne_top_postLaw M hsg (ucbCuSumPolicy M v W) ν A_set hb)
    (fun ν ↦ integrable_delayRV_cuSumStoppingTime_postLaw M hsg (ucbCuSumPolicy M v W) ν A_set hb)
    _ (fun ν ↦ lemma1_condExp_delay_le M hsg hW hb ν hA)

end Lemma1

end Papers.arxiv_2603_28563
