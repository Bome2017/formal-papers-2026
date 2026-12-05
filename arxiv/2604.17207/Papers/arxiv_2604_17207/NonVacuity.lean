module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enoch Hyunwook Kang, "Demystifying the
   Unreasonable Effectiveness of Greedy Alignment Methods", arXiv:2604.17207,
   https://arxiv.org/abs/2604.17207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17207.RLHFProcess

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witness (`arXiv:2604.17207`)

This module constructs an explicit, non-degenerate finite-context (`X = Fin 2`), multi-action
(`A = WitnessAction`, `{0, 1, 2} ⊂ ℝ`), two-truth (`P = Fin 2`) online alignment instance
satisfying all hypotheses of Theorems `thm:np_bounded_regret` (`bounded_regret_online_rlhf`) and
`thm:np_bounded_regret_dpo` (`bounded_regret_online_dpo`) simultaneously, including the actual
Ionescu–Tulcea trajectory process `buildOnlineRLHFProcess`, strictly positive minimum reward gap
`Δ_min = 3`, strictly positive maximum gap `Δ_max = 3`, and strictly positive one-step regret
`G_0(R_1) = 3` between distinct truths.
-/

public section

namespace Papers.arxiv_2604_17207

open MeasureTheory ProbabilityTheory Real Finset Set
open PaperLib.InformationTheory
open scoped ENNReal NNReal Topology

section Witness

/-- Three-action Euclidean action space `{0, 1, 2} ⊂ ℝ` for the concrete witness. -/
@[ext]
structure WitnessAction where
  /-- Underlying `Fin 3` action index. -/
  val : Fin 3
deriving DecidableEq

instance instFintypeWitnessAction : Fintype WitnessAction :=
  Fintype.ofEquiv (Fin 3) ⟨WitnessAction.mk, WitnessAction.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instMetricSpaceWitnessAction : MetricSpace WitnessAction :=
  MetricSpace.induced (fun a ↦ (a.val.1 : ℝ))
    (fun _ _ h ↦ WitnessAction.ext (Fin.ext (Nat.cast_injective h))) inferInstance

instance instMeasurableSpaceWitnessAction : MeasurableSpace WitnessAction := borel WitnessAction

instance instBorelSpaceWitnessAction : BorelSpace WitnessAction := ⟨rfl⟩

instance instDiscreteMeasurableSpaceWitnessAction : DiscreteMeasurableSpace WitnessAction where
  forall_measurableSet s := (isOpen_discrete s).measurableSet

private lemma discreteMeasurable_trajCoord (i : ℕ) :
    DiscreteMeasurableSpace (TrajCoord (Fin 2) WitnessAction 2 i) := by
  cases i with
  | zero =>
    change DiscreteMeasurableSpace PUnit
    infer_instance
  | succ _ =>
    change DiscreteMeasurableSpace (Fin 2 × (Fin 2 → WitnessAction) × Fin 2)
    infer_instance

private lemma finite_historyPrefix (s : ℕ) :
    Finite (HistoryPrefix (Fin 2) WitnessAction 2 s) := by
  have : ∀ i : Finset.Iic s, Finite (TrajCoord (Fin 2) WitnessAction 2 i.1) := fun i ↦ by
    cases h : i.1 with
    | zero => change Finite PUnit; infer_instance
    | succ _ => change Finite (Fin 2 × (Fin 2 → WitnessAction) × Fin 2); infer_instance
  infer_instance

private lemma discreteMeasurable_historyPrefix (s : ℕ) :
    DiscreteMeasurableSpace (HistoryPrefix (Fin 2) WitnessAction 2 s) where
  forall_measurableSet t := by
    have := finite_historyPrefix s
    have hsingle : ∀ h : HistoryPrefix (Fin 2) WitnessAction 2 s,
        MeasurableSet ({h} : Set _) := fun h ↦ by
      have hEq : ({h} : Set (HistoryPrefix (Fin 2) WitnessAction 2 s)) =
          ⋂ i : Finset.Iic s, (fun g : HistoryPrefix (Fin 2) WitnessAction 2 s ↦ g i) ⁻¹'
            {h i} := by
        ext g; simp [funext_iff]
      rw [hEq]
      refine MeasurableSet.iInter fun i ↦ ?_
      have := discreteMeasurable_trajCoord i.1
      exact measurable_pi_apply i (MeasurableSet.of_discrete)
    rw [← Set.biUnion_of_singleton t]
    exact (Set.toFinite t).measurableSet_biUnion fun h _ ↦ hsingle h

/-- Uniform probability measure on `Fin 2`. -/
noncomputable def witnessContextDist : Measure (Fin 2) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1

instance instIsProbabilityMeasureWitnessContextDist : IsProbabilityMeasure witnessContextDist where
  measure_univ := by
    simp only [witnessContextDist, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

/-- Uniform probability measure on `WitnessAction`. -/
noncomputable def witnessActionDist : Measure WitnessAction :=
  (3 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨0⟩ + (3 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨1⟩ +
    (3 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨2⟩

instance instIsProbabilityMeasureWitnessActionDist : IsProbabilityMeasure witnessActionDist where
  measure_univ := by
    simp only [witnessActionDist, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    have h : (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = 3 * (3 : ℝ≥0∞)⁻¹ := by
      rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num]
      ring
    rw [h]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

/-- Uniform reference policy kernel `π₀ : Fin 2 → Δ(WitnessAction)`. -/
noncomputable def witnessRefPolicy : Kernel (Fin 2) WitnessAction :=
  Kernel.const (Fin 2) witnessActionDist

instance instIsMarkovKernelWitnessRefPolicy : IsMarkovKernel witnessRefPolicy := by
  dsimp only [witnessRefPolicy]
  infer_instance

theorem supportAt_witnessRefPolicy (x : Fin 2) :
    supportAt witnessRefPolicy x = Set.univ := by
  ext a
  simp only [supportAt_eq_support, witnessRefPolicy, Kernel.const_apply, Set.mem_univ, iff_true,
    Measure.mem_support_iff_forall]
  intro U hU
  have haU : a ∈ U := mem_of_mem_nhds hU
  have hsingle : (0 : ℝ≥0∞) < witnessActionDist {a} := by
    rcases a with ⟨a⟩
    fin_cases a <;>
      simp [witnessActionDist, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  exact lt_of_lt_of_le hsingle (measure_mono (Set.singleton_subset_iff.mpr haU))

/-- Raw centered reward values for the two-truth witness on `Fin 2 × WitnessAction`:
- Truth `0`: `(2, -1, -1)` on context `0`, `(-1, -1, 2)` on context `1`.
- Truth `1`: `(-1, 2, -1)` on context `0`, `(2, -1, -1)` on context `1`. -/
def witnessRewardFun (p : Fin 2) : Fin 2 × WitnessAction → ℝ
  | (0, ⟨0⟩) => if p = 0 then 2 else -1
  | (0, ⟨1⟩) => if p = 0 then -1 else 2
  | (0, ⟨2⟩) => -1
  | (1, ⟨0⟩) => if p = 0 then -1 else 2
  | (1, ⟨1⟩) => -1
  | (1, ⟨2⟩) => if p = 0 then 2 else -1

/-- The two-truth witness reward family as `BoundedReward witnessRefPolicy`. -/
def witnessReward (p : Fin 2) : BoundedReward witnessRefPolicy where
  toFun := witnessRewardFun p
  measurable_toFun := Measurable.of_discrete
  memℓp_support := Memℓp.all _

private lemma witnessReward_apply (p : Fin 2) (q : Fin 2 × WitnessAction) :
    witnessReward p q = witnessRewardFun p q := by rfl

/-- Canonical deterministic tie-breaking argmax selector on `WitnessAction`. -/
noncomputable def witnessSelector (r : Fin 2 × WitnessAction → ℝ) (x : Fin 2) : WitnessAction := by
  classical
  exact if r (x, ⟨1⟩) ≤ r (x, ⟨0⟩) ∧ r (x, ⟨2⟩) ≤ r (x, ⟨0⟩) then ⟨0⟩
    else if r (x, ⟨2⟩) ≤ r (x, ⟨1⟩) then ⟨1⟩ else ⟨2⟩

theorem witnessSelector_values :
    witnessSelector (witnessReward 0) 0 = ⟨0⟩ ∧
    witnessSelector (witnessReward 0) 1 = ⟨2⟩ ∧
    witnessSelector (witnessReward 1) 0 = ⟨1⟩ ∧
    witnessSelector (witnessReward 1) 1 = ⟨0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [witnessSelector, witnessReward_apply, witnessRewardFun] <;> norm_num

/-- Concrete measurable ERM rule selecting between `witnessReward 0` and `witnessReward 1`. -/
noncomputable def witnessERMRule (s : ℕ) (h : HistoryPrefix (Fin 2) WitnessAction 2 s) :
    BoundedReward witnessRefPolicy := by
  classical
  exact if s = 0 then zeroBoundedReward witnessRefPolicy
    else if empiricalRisk s (fun k ↦ prefixXs h k 0) (fun k ↦ prefixAs h k (fun _ ↦ ⟨0⟩))
        (fun k ↦ prefixYs h k 0) (witnessReward 0) ≤
      empiricalRisk s (fun k ↦ prefixXs h k 0) (fun k ↦ prefixAs h k (fun _ ↦ ⟨0⟩))
        (fun k ↦ prefixYs h k 0) (witnessReward 1)
    then witnessReward 0 else witnessReward 1

theorem witness_isSupportArgMaxSelector :
    IsSupportArgMaxSelector witnessRefPolicy (witnessReward '' Set.univ) witnessSelector where
  measurable_mem _ _ := Measurable.of_discrete
  measurable_zero := Measurable.of_discrete
  mem_argMax R _ x := by
    rw [mem_argMaxSet_iff]
    refine ⟨by rw [supportAt_witnessRefPolicy]; trivial, fun b _ ↦ ?_⟩
    classical
    dsimp only [witnessSelector]
    rcases b with ⟨b⟩
    split_ifs with h0 h1
    · fin_cases b <;> [exact le_rfl; exact h0.1; exact h0.2]
    · fin_cases b
      · by_contra hlt
        push Not at hlt
        exact h0 ⟨hlt.le, h1.trans hlt.le⟩
      · exact le_rfl
      · exact h1
    · push Not at h1
      fin_cases b
      · by_contra hlt
        push Not at hlt
        change R (x, ⟨2⟩) < R (x, ⟨0⟩) at hlt
        exact h0 ⟨by linarith, hlt.le⟩
      · exact h1.le
      · exact le_rfl
  zero_mem_support x := by rw [supportAt_witnessRefPolicy]; trivial
  support_ext R₁ R₂ x h := by
    have h0 := h ⟨0⟩ (by rw [supportAt_witnessRefPolicy]; trivial)
    have h1 := h ⟨1⟩ (by rw [supportAt_witnessRefPolicy]; trivial)
    have h2 := h ⟨2⟩ (by rw [supportAt_witnessRefPolicy]; trivial)
    classical
    simp only [witnessSelector, h0, h1, h2]

theorem witness_compactContinuousRewardClass :
    CompactContinuousRewardClass witnessContextDist witnessRefPolicy
      (witnessReward '' Set.univ) where
  isCompact := (Set.finite_univ.image witnessReward).isCompact
  continuousOn_support _ _ := ae_of_all _ fun _ ↦ continuous_of_discreteTopology.continuousOn
  centered := by
    rintro _ ⟨p, _, rfl⟩
    rw [isCentered_iff]
    intro x
    change ∫ a, witnessRewardFun p (x, a) ∂witnessActionDist = 0
    rw [integral_fintype Integrable.of_finite]
    have hcard : ∀ a : WitnessAction, witnessActionDist.real {a} = (1 / 3 : ℝ) := fun ⟨a⟩ ↦ by
      fin_cases a <;>
        simp [Measure.real, witnessActionDist, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    have hsum : ∑ a : WitnessAction, witnessActionDist.real {a} • witnessRewardFun p (x, a) =
        ∑ a : Fin 3, (1 / 3 : ℝ) * witnessRewardFun p (x, ⟨a⟩) := by
      refine Fintype.sum_equiv
        ⟨WitnessAction.val, WitnessAction.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun a ↦ ?_
      simp [hcard a, smul_eq_mul]
    rw [hsum, Fin.sum_univ_three]
    fin_cases p <;> fin_cases x <;> simp [witnessRewardFun] <;> ring

theorem witness_hasRewardGap :
    HasRewardGap witnessContextDist witnessRefPolicy witnessSelector Set.univ witnessReward 3 where
  gap_pos := by norm_num
  gap_ae p _ := ae_of_all _ fun x ⟨a⟩ _ hne ↦ by
    obtain ⟨h00, h01, h10, h11⟩ := witnessSelector_values
    fin_cases p <;> fin_cases x <;> fin_cases a <;>
      simp [h00, h01, h10, h11, witnessReward_apply, witnessRewardFun] at hne ⊢ <;> norm_num

/-- Non-degenerate joint-hypothesis witness theorem: all hypotheses of Theorems
`thm:np_bounded_regret` (`bounded_regret_online_rlhf`) and `thm:np_bounded_regret_dpo`
(`bounded_regret_online_dpo`) are simultaneously satisfied on the concrete `X = Fin 2`,
`A = WitnessAction` (`|A| = 3`), `K = 2`, two-truth Ionescu–Tulcea greedy online alignment instance,
with strictly positive one-step regret `G_0(R_1) = 3` and bounded cumulative regret for both RLHF
and DPO. -/
theorem nonvacuity_greedy_online_alignment :
    let proc := fun (p : Fin 2) (_ : p ∈ (Set.univ : Set (Fin 2))) ↦
      buildOnlineRLHFProcess (K := 2) witnessContextDist witnessRefPolicy 1
        (witnessReward p) witnessERMRule (fun s ↦ by
          have := finite_historyPrefix s
          have := discreteMeasurable_historyPrefix s
          exact Measurable.of_discrete)
    let Rhat := fun (p : Fin 2) (hp : p ∈ (Set.univ : Set (Fin 2))) (t : ℕ)
        (ω : (proc p hp).Ω) ↦ witnessERMRule t (Preorder.frestrictLe t ω)
    CompactContinuousRewardClass witnessContextDist witnessRefPolicy (witnessReward '' Set.univ) ∧
    HasRewardGap witnessContextDist witnessRefPolicy witnessSelector Set.univ witnessReward 3 ∧
    IsSupportArgMaxSelector witnessRefPolicy (witnessReward '' Set.univ) witnessSelector ∧
    IsGreedyOnlineRLHF 2 witnessContextDist witnessRefPolicy 1 witnessSelector Set.univ
      witnessReward proc Rhat ∧
    oneStepRegret witnessContextDist witnessSelector (witnessReward 0) (witnessReward 1) = 3 ∧
    ∃ C : ℝ,
      (∀ (p : Fin 2) (hp : p ∈ (Set.univ : Set (Fin 2))) (T : ℕ),
        cumulativeRegret (proc p hp).P witnessContextDist witnessSelector (witnessReward p)
          (fun t ω ↦ Rhat p hp t ω) T ≤ C) ∧
      (∀ (p : Fin 2) (hp : p ∈ (Set.univ : Set (Fin 2))) (T : ℕ),
        ∑ t ∈ Finset.range T,
          ∫ ω, dpoOneStepRegret witnessContextDist witnessSelector (witnessReward p)
            (witnessSelector (Rhat p hp t ω)) ∂(proc p hp).P ≤ C) := by
  intro proc Rhat
  have hRLHF : IsGreedyOnlineRLHF 2 witnessContextDist witnessRefPolicy 1 witnessSelector
      Set.univ witnessReward proc Rhat := by
    refine isGreedyOnlineRLHF_build witnessContextDist witnessRefPolicy 1 witnessSelector
      Set.univ witnessReward witnessERMRule
      (fun s ↦ by
        have := finite_historyPrefix s
        have := discreteMeasurable_historyPrefix s
        exact Measurable.of_discrete)
      ?_ ?_ ?_
    · intro h; simp [witnessERMRule]
    · intro t ht ω
      have ht0 : t ≠ 0 := by omega
      have hxs : ∀ s ∈ Finset.range t,
          prefixXs (Preorder.frestrictLe t ω) s 0 = (ω (s + 1)).1 := fun s hs ↦ by
        rw [prefixXs_of_le _ _ (Nat.succ_le_of_lt (Finset.mem_range.mp hs)),
          Preorder.frestrictLe_apply]
      have has : ∀ s ∈ Finset.range t,
          prefixAs (Preorder.frestrictLe t ω) s (fun _ ↦ ⟨0⟩) = (ω (s + 1)).2.1 := fun s hs ↦ by
        rw [prefixAs_of_le _ _ (Nat.succ_le_of_lt (Finset.mem_range.mp hs)),
          Preorder.frestrictLe_apply]
      have hys : ∀ s ∈ Finset.range t,
          prefixYs (Preorder.frestrictLe t ω) s 0 = (ω (s + 1)).2.2 := fun s hs ↦ by
        rw [prefixYs_of_le _ _ (Nat.succ_le_of_lt (Finset.mem_range.mp hs)),
          Preorder.frestrictLe_apply]
      have hemp (R' : BoundedReward witnessRefPolicy) :
          empiricalRisk t (fun s ↦ prefixXs (Preorder.frestrictLe t ω) s 0)
            (fun s ↦ prefixAs (Preorder.frestrictLe t ω) s (fun _ ↦ ⟨0⟩))
            (fun s ↦ prefixYs (Preorder.frestrictLe t ω) s 0) R' =
          empiricalRisk t (fun s ↦ (ω (s + 1)).1) (fun s ↦ (ω (s + 1)).2.1)
            (fun s ↦ (ω (s + 1)).2.2) R' :=
        empiricalRisk_congr t R' hxs has hys
      rw [isERMMinimizer_iff]
      dsimp only [witnessERMRule]
      simp only [ht0, ↓reduceIte]
      split_ifs with hle
      · refine ⟨⟨0, Set.mem_univ _, rfl⟩, ?_⟩
        rintro _ ⟨q, _, rfl⟩
        fin_cases q
        · exact le_rfl
        · simpa [hemp] using hle
      · refine ⟨⟨1, Set.mem_univ _, rfl⟩, ?_⟩
        rintro _ ⟨q, _, rfl⟩
        fin_cases q
        · push Not at hle; simpa [hemp] using hle.le
        · exact le_rfl
    · intro p _ t
      have := discreteMeasurable_historyPrefix t
      exact Measurable.of_discrete
  have hreg : oneStepRegret witnessContextDist witnessSelector (witnessReward 0)
      (witnessReward 1) = 3 := by
    rw [oneStepRegret_eq_integral, integral_fintype Integrable.of_finite]
    obtain ⟨h00, h01, h10, h11⟩ := witnessSelector_values
    have hcard : ∀ x : Fin 2, witnessContextDist.real {x} = (1 / 2 : ℝ) := fun x ↦ by
      fin_cases x <;>
        simp [Measure.real, witnessContextDist, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    simp only [hcard, smul_eq_mul, Fin.sum_univ_two, h00, h01, h10, h11, witnessReward_apply,
      witnessRewardFun]
    norm_num
  obtain ⟨_, _, _, _, hC_rlhf, _, _⟩ :=
    bounded_regret_online_rlhf (le_refl 2) zero_lt_one (Set.univ_nonempty (α := Fin 2))
      witness_compactContinuousRewardClass witness_hasRewardGap
      witness_isSupportArgMaxSelector hRLHF
  obtain ⟨_, _, _, _, hC_dpo, _, _⟩ :=
    bounded_regret_online_dpo zero_lt_one (Set.univ_nonempty (α := Fin 2))
      witness_compactContinuousRewardClass witness_hasRewardGap
      witness_isSupportArgMaxSelector hRLHF
  refine ⟨witness_compactContinuousRewardClass, witness_hasRewardGap,
    witness_isSupportArgMaxSelector, hRLHF, hreg,
    max _ _, fun p hp T ↦ (hC_rlhf p hp T).trans (le_max_left _ _),
    fun p hp T ↦ (hC_dpo p hp T).trans (le_max_right _ _)⟩

end Witness

end Papers.arxiv_2604_17207
