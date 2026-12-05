module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilun Chen, Jiaqi Lu, "Bandit Allocational
   Instability", arXiv:2602.07472 (v1), https://arxiv.org/abs/2602.07472v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07472.FluidBalance

/-!
# Bandit Allocational Instability: UCB-f Algorithm and Pull-Count Concentration

This module formalizes the `UCB-f` bandit algorithm and multi-arm policy family, proves their
standing symmetry and exploration regularity properties, develops the stopped-sum exponential
supermartingale concentration inequality for sub-Gaussian arm rewards, and establishes the uniform
fourth-moment right-tail and left-tail deviation bounds around the deterministic fluid balance
approximation from:

* Yilun Chen, Jiaqi Lu, *"Bandit Allocational Instability"*, arXiv:2602.07472v1.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_07472.ucbIndex`, `Papers.arxiv_2602_07472.ucbActiveSet`,
  `Papers.arxiv_2602_07472.uniformFinsetMeasure`, `Papers.arxiv_2602_07472.ucbFKernel`,
  `Papers.arxiv_2602_07472.ucbFAlgorithm`, `Papers.arxiv_2602_07472.ucbFPolicy`: the `UCB-f`
  upper confidence bound index, candidate arm set, uniform tie-breaking kernel, single-`K`
  algorithm, and multi-arm policy family.
* `Papers.arxiv_2602_07472.IsUCBTrajectory`,
  `Papers.arxiv_2602_07472.measure_compl_isUCBTrajectory_eq_zero`,
  `Papers.arxiv_2602_07472.one_le_pullCount_of_isUCBTrajectory`,
  `Papers.arxiv_2602_07472.isRegularAlgorithm_ucbFAlgorithm`,
  `Papers.arxiv_2602_07472.isRegularPolicy_ucbFPolicy`: almost-sure initialization guarantees and
  regularity of `UCB-f`.
* `Papers.arxiv_2602_07472.stoppedRewardSum`, `Papers.arxiv_2602_07472.stoppedPullCount`,
  `Papers.arxiv_2602_07472.ucbStoppedDiff`, `Papers.arxiv_2602_07472.ucbStoppedVar`,
  `Papers.arxiv_2602_07472.lintegral_exp_ucbStoppedDiff_le_one`,
  `Papers.arxiv_2602_07472.measureReal_ucbStoppedDiff_ge_le`: stopped empirical-mean differences
  and sub-Gaussian exponential tail inequality.
* `Papers.arxiv_2602_07472.ucbF_pullCount_tail_bound_sum`,
  `Papers.arxiv_2602_07472.ucbF_pullCount_right_tail_le`,
  `Papers.arxiv_2602_07472.ucbF_pullCount_left_tail_le`,
  `Papers.arxiv_2602_07472.exists_ucbF_pullCount_tail_bounds_of_fluidGrowth`,
  `Papers.arxiv_2602_07472.exists_ucbF_pullCount_tail_bounds`: crossing decomposition and uniform
  fourth-moment right-tail and left-tail deviation bounds for `N_{i, T} - n_i^T`.

## Source correspondence

* `Arxiv_main.tex`, Section 4 and
  Appendix C: `\label{algo: ucb_f}`, and
  `\label{lem:N_i_tail_bound}`.

## Formalization notes

* `\label{lem:N_i_tail_bound}` is established both under the structural fluid growth condition
  (`HasSubgaussianFluidGrowth`, covering `\gamma = 1 / 2` in
  `\label{cor:platform-value-lower-bound}`) and under eventual exploration monotonicity
  (`IsAdmissibleExploration`); see `Papers/arxiv_2602_07472/FluidBalance.lean` for the accompanying
  counterexamples to global monotonicity from `t = 2`.
-/

public section

namespace Papers.arxiv_2602_07472

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Local measurable-space instance on `History K t` for kernel and integral synthesis. -/
local instance instMeasurableSpaceHistoryLocal (K t : ℕ) : MeasurableSpace (History K t) :=
  instMeasurableSpaceHistory K t

/-! ### 1. The UCB-f Algorithm, Multi-Arm Policy Family, and Regularity -/

/-- The upper confidence bound (`UCB-f`) index `\widehat{\mu}_{i, t} + f(t + 1) / \sqrt{N_{i, t}}`
evaluated after `t` rounds of history. -/
noncomputable def ucbIndex {K : ℕ} (f : ℕ → ℝ) (t : ℕ) (h : History K t) (i : Fin K) : ℝ :=
  empiricalMean i t h + f (t + 1) / √(pullCount i t h : ℝ)
theorem ucbIndex_def {K : ℕ} (f : ℕ → ℝ) (t : ℕ) (h : History K t) (i : Fin K) :
    ucbIndex f t h i = empiricalMean i t h + f (t + 1) / √(pullCount i t h : ℝ) := by rfl
/-- Measurability of the `UCB-f` index `ucbIndex f t · i` on `t`-round histories. -/
@[fun_prop]
theorem measurable_ucbIndex {K : ℕ} (f : ℕ → ℝ) (t : ℕ) (i : Fin K) :
    Measurable fun h : History K t ↦ ucbIndex f t h i :=
  (measurable_empiricalMean i t).add (measurable_const.div ((measurable_coe_pullCount i t).sqrt))

/-- The set of candidate arms eligible to be selected by `UCB-f` after `t` rounds: during the
initialization rounds `t < K` it consists of least-pulled arms, and for `t ≥ K` it consists of arms
maximizing `ucbIndex f t h`. -/
noncomputable def ucbActiveSet {K : ℕ} (f : ℕ → ℝ) (t : ℕ) (h : History K t) : Finset (Fin K) := by
  classical
  exact if t < K then
    Finset.univ.filter fun i : Fin K ↦ ∀ j : Fin K, pullCount i t h ≤ pullCount j t h
  else
    Finset.univ.filter fun i : Fin K ↦ ∀ j : Fin K, ucbIndex f t h j ≤ ucbIndex f t h i
/-- Characterization of membership in `ucbActiveSet f t h` during initialization (`t < K`). -/
theorem mem_ucbActiveSet_of_lt {K : ℕ} (f : ℕ → ℝ) {t : ℕ} (ht : t < K) (h : History K t)
    (i : Fin K) : i ∈ ucbActiveSet f t h ↔ ∀ j : Fin K, pullCount i t h ≤ pullCount j t h := by
  simp [ucbActiveSet, ht]
/-- Characterization of membership in `ucbActiveSet f t h` after initialization (`K ≤ t`). -/
theorem mem_ucbActiveSet_of_ge {K : ℕ} (f : ℕ → ℝ) {t : ℕ} (ht : K ≤ t) (h : History K t)
    (i : Fin K) : i ∈ ucbActiveSet f t h ↔ ∀ j : Fin K, ucbIndex f t h j ≤ ucbIndex f t h i := by
  simp [ucbActiveSet, not_lt.mpr ht]

/-- Whenever `K > 0`, `ucbActiveSet f t h` is nonempty for every round `t` and history `h`. -/
theorem ucbActiveSet_nonempty {K : ℕ} [NeZero K] (f : ℕ → ℝ) (t : ℕ) (h : History K t) :
    (ucbActiveSet f t h).Nonempty := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp (NeZero.pos K)
  by_cases ht : t < K
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j : Fin K ↦ pullCount j t h)
      Finset.univ_nonempty
    exact ⟨i, (mem_ucbActiveSet_of_lt f ht h i).mpr fun j ↦ hi j (Finset.mem_univ j)⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin K ↦ ucbIndex f t h j)
      Finset.univ_nonempty
    exact ⟨i, (mem_ucbActiveSet_of_ge f (not_lt.mp ht) h i).mpr fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Measurability of the event `{h | i ∈ ucbActiveSet f t h}`. -/
theorem measurableSet_mem_ucbActiveSet {K : ℕ} (f : ℕ → ℝ) (t : ℕ) (i : Fin K) :
    MeasurableSet {h : History K t | i ∈ ucbActiveSet f t h} := by
  by_cases ht : t < K
  · have heq : {h : History K t | i ∈ ucbActiveSet f t h} =
        ⋂ j : Fin K, {h : History K t | pullCount i t h ≤ pullCount j t h} := by
      ext h; simp [mem_ucbActiveSet_of_lt f ht h i]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_pullCount i t) (measurable_pullCount j t)
  · have heq : {h : History K t | i ∈ ucbActiveSet f t h} =
        ⋂ j : Fin K, {h : History K t | ucbIndex f t h j ≤ ucbIndex f t h i} := by
      ext h; simp [mem_ucbActiveSet_of_ge f (not_lt.mp ht) h i]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_ucbIndex f t j) (measurable_ucbIndex f t i)

/-- Measurability of the level set `{h | ucbActiveSet f t h = A}` for any `A : Finset (Fin K)`. -/
theorem measurableSet_ucbActiveSet_eq {K : ℕ} (f : ℕ → ℝ) (t : ℕ) (A : Finset (Fin K)) :
    MeasurableSet {h : History K t | ucbActiveSet f t h = A} := by
  have heq : {h : History K t | ucbActiveSet f t h = A} =
      ⋂ i : Fin K, if i ∈ A then {h : History K t | i ∈ ucbActiveSet f t h}
        else {h : History K t | i ∈ ucbActiveSet f t h}ᶜ := by
    ext h; simp only [Finset.ext_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun i ↦ ?_; by_cases hi : i ∈ A <;> simp [hi]
  rw [heq]; refine MeasurableSet.iInter fun i ↦ ?_; split_ifs
  · exact measurableSet_mem_ucbActiveSet f t i
  · exact (measurableSet_mem_ucbActiveSet f t i).compl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (U : Set α) : (∑ i ∈ s, μ i) U = ∑ i ∈ s, μ i U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Uniform probability distribution over a finite subset `A : Finset (Fin K)` of arms, used for
symmetric tie-breaking in `UCB-f`. -/
noncomputable def uniformFinsetMeasure {K : ℕ} (A : Finset (Fin K)) : Measure (Fin K) :=
  ∑ i ∈ A, ((A.card : ℝ≥0∞)⁻¹) • Measure.dirac i
theorem uniformFinsetMeasure_def {K : ℕ} (A : Finset (Fin K)) :
    uniformFinsetMeasure A = ∑ i ∈ A, ((A.card : ℝ≥0∞)⁻¹) • Measure.dirac i := by rfl

/-- For any nonempty `A : Finset (Fin K)`, `uniformFinsetMeasure A` is a probability measure. -/
theorem isProbabilityMeasure_uniformFinsetMeasure {K : ℕ} {A : Finset (Fin K)}
    (hA : A.Nonempty) : IsProbabilityMeasure (uniformFinsetMeasure A) := by
  refine ⟨?_⟩; rw [uniformFinsetMeasure, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hA.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- The uniform measure on `A` assigns measure `0` to the complement `(A : Set (Fin K))ᶜ`. -/
theorem uniformFinsetMeasure_compl_self {K : ℕ} (A : Finset (Fin K)) :
    uniformFinsetMeasure A (A : Set (Fin K))ᶜ = 0 := by
  rw [uniformFinsetMeasure, finset_sum_measure_apply]; refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [smul_apply, Measure.dirac_apply' i MeasurableSet.of_discrete,
    Set.indicator_of_notMem (by simp [hi]), smul_zero]

private lemma measurable_uniformFinsetMeasure_ucbActiveSet {K : ℕ} (f : ℕ → ℝ) (t : ℕ) :
    Measurable fun h : History K t ↦ uniformFinsetMeasure (ucbActiveSet f t h) := by
  classical
  intro U _
  let S := Finset.univ.filter (fun A : Finset (Fin K) ↦ uniformFinsetMeasure A ∈ U)
  have hpre : (fun h : History K t ↦ uniformFinsetMeasure (ucbActiveSet f t h)) ⁻¹' U =
      ⋃ A ∈ (S : Set (Finset (Fin K))), {h : History K t | ucbActiveSet f t h = A} := by
    ext h; simp [S]
  rw [hpre]
  exact MeasurableSet.biUnion (Finset.countable_toSet S) fun A _ ↦
    measurableSet_ucbActiveSet_eq f t A

/-- The single-step Markov decision kernel of `UCB-f` at round `t`, sampling uniformly from
`ucbActiveSet f t h`. -/
noncomputable def ucbFKernel {K : ℕ} (f : ℕ → ℝ) (t : ℕ) : Kernel (History K t) (Fin K) where
  toFun h := uniformFinsetMeasure (ucbActiveSet f t h)
  measurable' := measurable_uniformFinsetMeasure_ucbActiveSet f t
@[simp, grind =]
theorem ucbFKernel_apply {K : ℕ} (f : ℕ → ℝ) (t : ℕ) (h : History K t) :
    ucbFKernel (K := K) f t h = uniformFinsetMeasure (ucbActiveSet f t h) := by rfl
/-- Whenever `K > 0`, `ucbFKernel f t` is a Markov kernel. -/
instance instIsMarkovKernelUcbFKernel {K : ℕ} [NeZero K] (f : ℕ → ℝ) (t : ℕ) :
    IsMarkovKernel (ucbFKernel (K := K) f t) :=
  ⟨fun h ↦ isProbabilityMeasure_uniformFinsetMeasure (ucbActiveSet_nonempty f t h)⟩

/-- **The `UCB-f` bandit algorithm** on `K` arms. -/
noncomputable def ucbFAlgorithm (K : ℕ) [NeZero K] (f : ℕ → ℝ) : BanditAlgorithm K where
  rule _ t := ucbFKernel f t
  isMarkovKernel _ _ := inferInstance
@[simp, grind =]
theorem ucbFAlgorithm_rule {K : ℕ} [NeZero K] (f : ℕ → ℝ) (T t : ℕ) :
    (ucbFAlgorithm K f).rule T t = ucbFKernel f t := by rfl

/-- **The `UCB-f` multi-arm bandit policy family** assigning `ucbFAlgorithm K f` to every positive
arm count `K`. -/
noncomputable def ucbFPolicy (f : ℕ → ℝ) : BanditPolicy where
  alg K _ := ucbFAlgorithm K f
@[simp, grind =]
theorem ucbFPolicy_alg (f : ℕ → ℝ) (K : ℕ) [NeZero K] :
    (ucbFPolicy f).alg K = ucbFAlgorithm K f := by rfl

/-- Predicate characterizing `t`-round trajectories along which every selected action lies in
`ucbActiveSet f s h_s`. -/
def IsUCBTrajectory {K : ℕ} (f : ℕ → ℝ) : (t : ℕ) → History K t → Prop
  | 0, _ => True
  | t + 1, ((h, a), _) => IsUCBTrajectory f t h ∧ a ∈ ucbActiveSet f t h
@[simp]
theorem isUCBTrajectory_zero {K : ℕ} (f : ℕ → ℝ) (h : History K 0) :
    IsUCBTrajectory f 0 h := by trivial
@[simp, grind =]
theorem isUCBTrajectory_succ {K : ℕ} (f : ℕ → ℝ) (t : ℕ) (h : History K t) (a : Fin K) (r : ℝ) :
    IsUCBTrajectory f (t + 1) ((h, a), r) ↔ IsUCBTrajectory f t h ∧ a ∈ ucbActiveSet f t h := by
  rfl

/-- Measurability of the `UCB-f` support trajectory event `{h | IsUCBTrajectory f t h}`. -/
theorem measurableSet_isUCBTrajectory {K : ℕ} (f : ℕ → ℝ) :
    (t : ℕ) → MeasurableSet {h : History K t | IsUCBTrajectory f t h}
  | 0 => MeasurableSet.univ
  | t + 1 => by
    have ih := measurableSet_isUCBTrajectory (K := K) f t
    have heq : {p : History K (t + 1) | IsUCBTrajectory f (t + 1) p} =
        ((fun p : (History K t × Fin K) × ℝ ↦ p.1.1) ⁻¹'
          {h : History K t | IsUCBTrajectory f t h}) ∩
        (⋃ a : Fin K, ((fun p : (History K t × Fin K) × ℝ ↦ p.1.1) ⁻¹'
            {h : History K t | a ∈ ucbActiveSet f t h}) ∩
          ((fun p : (History K t × Fin K) × ℝ ↦ p.1.2) ⁻¹' {a})) := by ext ⟨⟨h, a⟩, r⟩; simp
    rw [heq]
    exact (ih.preimage (measurable_fst.comp measurable_fst)).inter
      (MeasurableSet.iUnion fun a ↦
        ((measurableSet_mem_ucbActiveSet f t a).preimage (measurable_fst.comp measurable_fst)).inter
          ((measurableSet_singleton a).preimage (measurable_snd.comp measurable_fst)))

/-- Under `interactionMeasureAux (ucbFAlgorithm K f) ν T t`, trajectories outside
`IsUCBTrajectory f t` have measure `0`. -/
theorem measure_compl_isUCBTrajectory_eq_zero {K : ℕ} [NeZero K] (f : ℕ → ℝ)
    (ν : BanditInstance K) (T : ℕ) :
    (t : ℕ) → interactionMeasureAux (ucbFAlgorithm K f) ν T t
      {h : History K t | ¬IsUCBTrajectory f t h} = 0
  | 0 => by simp
  | t + 1 => by
    set μt := interactionMeasureAux (ucbFAlgorithm K f) ν T t
    set ρ := μt ⊗ₘ (ucbFAlgorithm K f).rule T t
    have hmeas_bad : MeasurableSet {p : History K (t + 1) | ¬IsUCBTrajectory f (t + 1) p} :=
      (measurableSet_isUCBTrajectory f (t + 1)).compl
    let B : Set (History K t × Fin K) :=
      {ha | ¬(IsUCBTrajectory f t ha.1 ∧ ha.2 ∈ ucbActiveSet f t ha.1)}
    have hB_meas : MeasurableSet B := by
      have h1 : {ha : History K t × Fin K |
          IsUCBTrajectory f t ha.1 ∧ ha.2 ∈ ucbActiveSet f t ha.1} =
          (Prod.fst ⁻¹' {h : History K t | IsUCBTrajectory f t h}) ∩
          (⋃ a : Fin K, (Prod.fst ⁻¹' {h : History K t | a ∈ ucbActiveSet f t h}) ∩
            (Prod.snd ⁻¹' {a})) := by ext ⟨h, a⟩; simp
      exact (h1 ▸ ((measurableSet_isUCBTrajectory f t).preimage measurable_fst).inter
        (MeasurableSet.iUnion fun a ↦
          ((measurableSet_mem_ucbActiveSet f t a).preimage measurable_fst).inter
            ((measurableSet_singleton a).preimage measurable_snd))).compl
    have hstep1 : interactionMeasureAux (ucbFAlgorithm K f) ν T (t + 1)
        {p : History K (t + 1) | ¬IsUCBTrajectory f (t + 1) p} = ρ B := by
      rw [interactionMeasureAux_succ, Measure.compProd_apply hmeas_bad]
      have hfib : ∀ ha : History K t × Fin K,
          rewardKernel ν t ha
            (Prod.mk ha ⁻¹' {p : History K (t + 1) | ¬IsUCBTrajectory f (t + 1) p}) =
          B.indicator 1 ha := fun ⟨h, a⟩ ↦ by
        by_cases hha : IsUCBTrajectory f t h ∧ a ∈ ucbActiveSet f t h
        · have hpre : Prod.mk (h, a) ⁻¹'
              {p : History K (t + 1) | ¬IsUCBTrajectory f (t + 1) p} = ∅ := by ext r; simp [hha]
          rw [hpre, measure_empty, Set.indicator_of_notMem (not_not.mpr hha)]
        · have hpre : Prod.mk (h, a) ⁻¹'
              {p : History K (t + 1) | ¬IsUCBTrajectory f (t + 1) p} = Set.univ := by
            ext r; simp [hha]
          have hmemB : (h, a) ∈ B := hha
          rw [hpre, rewardKernel_apply, measure_univ, Set.indicator_of_mem hmemB, Pi.one_apply]
      simp_rw [hfib]; exact lintegral_indicator_one hB_meas
    rw [hstep1, Measure.compProd_apply hB_meas]
    let C : Set (History K t) := {h' : History K t | ¬IsUCBTrajectory f t h'}
    have hC_meas : MeasurableSet C := (measurableSet_isUCBTrajectory f t).compl
    have hfib2 : ∀ h : History K t,
        (ucbFAlgorithm K f).rule T t h (Prod.mk h ⁻¹' B) ≤ C.indicator 1 h := fun h ↦ by
      by_cases hh : IsUCBTrajectory f t h
      · have hpre : Prod.mk h ⁻¹' B = (ucbActiveSet f t h : Set (Fin K))ᶜ := by ext a; simp [B, hh]
        rw [hpre, ucbFAlgorithm_rule, ucbFKernel_apply, uniformFinsetMeasure_compl_self]
        exact zero_le
      · have hmemC : h ∈ C := hh; rw [Set.indicator_of_mem hmemC, Pi.one_apply]; exact prob_le_one
    have hle : ρ B ≤ 0 := by
      rw [Measure.compProd_apply hB_meas]; refine (lintegral_mono hfib2).trans ?_
      rw [lintegral_indicator_one hC_meas]
      exact (measure_compl_isUCBTrajectory_eq_zero f ν T t).le
    exact le_antisymm ((Measure.compProd_apply hB_meas).symm.le.trans hle) zero_le

/-- Along any `UCB-f` trajectory during the first `K` rounds (`t ≤ K`), each arm is pulled at most
once. -/
theorem pullCount_le_one_of_isUCBTrajectory {K : ℕ} (f : ℕ → ℝ) :
    ∀ {t : ℕ}, t ≤ K → ∀ {h : History K t},
      IsUCBTrajectory f t h → ∀ i : Fin K, pullCount i t h ≤ 1
  | 0, _, _, _, _ => by simp
  | t + 1, ht, ((h, a), r), ⟨hh, ha⟩, i => by
    have ih := pullCount_le_one_of_isUCBTrajectory f (Nat.le_of_succ_le ht) hh
    have hmin := (mem_ucbActiveSet_of_lt f (Nat.lt_of_succ_le ht) h a).mp ha
    have ha0 : pullCount a t h = 0 := by
      by_contra hne
      have h1 : ∀ j : Fin K, 1 ≤ pullCount j t h := fun j ↦
        (Nat.one_le_iff_ne_zero.mpr hne).trans (hmin j)
      have hsum : K ≤ t := by
        calc K = ∑ _ : Fin K, 1 := by simp
          _ ≤ ∑ j : Fin K, pullCount j t h := Finset.sum_le_sum fun j _ ↦ h1 j
          _ = t := sum_pullCount t h
      omega
    simp only [pullCount_succ]; split_ifs with hai
    · subst hai; omega
    · exact ih i

/-- After `K` rounds along any `UCB-f` trajectory, every arm has been pulled exactly once. -/
theorem pullCount_eq_one_of_isUCBTrajectory {K : ℕ} (f : ℕ → ℝ) {h : History K K}
    (hh : IsUCBTrajectory f K h) (i : Fin K) : pullCount i K h = 1 := by
  have hle : ∀ j : Fin K, pullCount j K h ≤ 1 := pullCount_le_one_of_isUCBTrajectory f le_rfl hh
  have hsum : ∑ j : Fin K, pullCount j K h = ∑ _ : Fin K, 1 := by rw [sum_pullCount K h]; simp
  exact (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp hsum i (Finset.mem_univ i)

/-- For all `t ≥ K`, along any `UCB-f` trajectory every arm has been pulled at least once. -/
theorem one_le_pullCount_of_isUCBTrajectory {K : ℕ} (f : ℕ → ℝ) {t : ℕ} (ht : K ≤ t) :
    ∀ {h : History K t}, IsUCBTrajectory f t h → ∀ i : Fin K, 1 ≤ pullCount i t h := by
  induction t, ht using Nat.le_induction with
  | base => intro h hh i; exact (pullCount_eq_one_of_isUCBTrajectory f hh i).ge
  | succ s _ ih =>
    rintro ⟨⟨h, a⟩, r⟩ ⟨hh, _⟩ i; simp only [pullCount_succ]
    exact (ih hh i).trans (Nat.le_add_right _ _)

/-- Permuting the arms of a bandit instance `ν` by `τ : Equiv.Perm (Fin K)`. -/
noncomputable def BanditInstance.permute {K : ℕ} (ν : BanditInstance K)
    (τ : Equiv.Perm (Fin K)) : BanditInstance K where
  law i := ν.law (τ.symm i)
  isProb i := ν.isProb (τ.symm i)
  integrable_id i := ν.integrable_id (τ.symm i)

@[simp, grind =]
theorem BanditInstance.permute_law {K : ℕ} (ν : BanditInstance K) (τ : Equiv.Perm (Fin K))
    (i : Fin K) : (ν.permute τ).law i = ν.law (τ.symm i) := by rfl

/-- Applying an arm permutation `τ : Equiv.Perm (Fin K)` to all actions in a `t`-round history. -/
def mapHistory {K : ℕ} (τ : Equiv.Perm (Fin K)) : (t : ℕ) → History K t → History K t
  | 0, _ => PUnit.unit
  | t + 1, ((h, a), r) => ((mapHistory τ t h, τ a), r)

@[simp, grind =]
theorem mapHistory_zero {K : ℕ} (τ : Equiv.Perm (Fin K)) (h : History K 0) :
    mapHistory τ 0 h = PUnit.unit := by rfl

@[simp, grind =]
theorem mapHistory_succ {K : ℕ} (τ : Equiv.Perm (Fin K)) (t : ℕ) (h : History K t) (a : Fin K)
    (r : ℝ) : mapHistory τ (t + 1) ((h, a), r) = ((mapHistory τ t h, τ a), r) := by rfl

/-- Measurability of `mapHistory τ t` on `History K t`. -/
@[fun_prop]
theorem measurable_mapHistory {K : ℕ} (τ : Equiv.Perm (Fin K)) :
    (t : ℕ) → Measurable (mapHistory τ t)
  | 0 => measurable_const
  | t + 1 => by
    have ih := measurable_mapHistory τ t
    change Measurable fun p : (History K t × Fin K) × ℝ ↦ ((mapHistory τ t p.1.1, τ p.1.2), p.2)
    exact ((ih.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_of_countable (f := τ) |>.comp (measurable_snd.comp measurable_fst))).prodMk
      measurable_snd

@[simp]
theorem pullCount_mapHistory {K : ℕ} (τ : Equiv.Perm (Fin K)) (i : Fin K) :
    (t : ℕ) → (h : History K t) → pullCount (τ i) t (mapHistory τ t h) = pullCount i t h
  | 0, _ => by rfl
  | t + 1, ((h, a), r) => by
    simp [mapHistory_succ, pullCount_mapHistory τ i t h, τ.injective.eq_iff]

@[simp]
theorem rewardSum_mapHistory {K : ℕ} (τ : Equiv.Perm (Fin K)) (i : Fin K) :
    (t : ℕ) → (h : History K t) → rewardSum (τ i) t (mapHistory τ t h) = rewardSum i t h
  | 0, _ => by rfl
  | t + 1, ((h, a), r) => by
    simp [mapHistory_succ, rewardSum_mapHistory τ i t h, τ.injective.eq_iff]

@[simp]
theorem empiricalMean_mapHistory {K : ℕ} (τ : Equiv.Perm (Fin K)) (i : Fin K) (t : ℕ)
    (h : History K t) :
    empiricalMean (τ i) t (mapHistory τ t h) = empiricalMean i t h := by
  simp [empiricalMean_def]

@[simp]
theorem ucbIndex_mapHistory {K : ℕ} (τ : Equiv.Perm (Fin K)) (f : ℕ → ℝ) (t : ℕ)
    (h : History K t) (i : Fin K) :
    ucbIndex f t (mapHistory τ t h) (τ i) = ucbIndex f t h i := by
  simp [ucbIndex_def]

private lemma mem_ucbActiveSet_mapHistory {K : ℕ} (τ : Equiv.Perm (Fin K)) (f : ℕ → ℝ) (t : ℕ)
    (h : History K t) (i : Fin K) :
    τ i ∈ ucbActiveSet f t (mapHistory τ t h) ↔ i ∈ ucbActiveSet f t h := by
  by_cases ht : t < K
  · rw [mem_ucbActiveSet_of_lt f ht (mapHistory τ t h) (τ i), mem_ucbActiveSet_of_lt f ht h i]
    refine ⟨fun H j ↦ by simpa using H (τ j), fun H j ↦ ?_⟩
    have h2 := pullCount_mapHistory τ (τ.symm j) t h; rw [τ.apply_symm_apply] at h2
    rw [pullCount_mapHistory, h2]; exact H (τ.symm j)
  · have hge := not_lt.mp ht
    rw [mem_ucbActiveSet_of_ge f hge (mapHistory τ t h) (τ i), mem_ucbActiveSet_of_ge f hge h i]
    refine ⟨fun H j ↦ by simpa using H (τ j), fun H j ↦ ?_⟩
    have h2 := ucbIndex_mapHistory τ f t h (τ.symm j); rw [τ.apply_symm_apply] at h2
    rw [ucbIndex_mapHistory, h2]; exact H (τ.symm j)

private lemma ucbActiveSet_mapHistory {K : ℕ} (τ : Equiv.Perm (Fin K)) (f : ℕ → ℝ) (t : ℕ)
    (h : History K t) :
    ucbActiveSet f t (mapHistory τ t h) = (ucbActiveSet f t h).map τ.toEmbedding := by
  ext j; obtain ⟨i, rfl⟩ := τ.surjective j; simp [mem_ucbActiveSet_mapHistory]

private lemma uniformFinsetMeasure_map_equiv {K : ℕ} (τ : Equiv.Perm (Fin K))
    (A : Finset (Fin K)) :
    uniformFinsetMeasure (A.map τ.toEmbedding) = (uniformFinsetMeasure A).map τ := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) hs, uniformFinsetMeasure, uniformFinsetMeasure,
    finset_sum_measure_apply, finset_sum_measure_apply, Finset.card_map, Finset.sum_map,
    Equiv.coe_toEmbedding]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ (hs.preimage (measurable_of_countable _))]; rfl

private lemma interactionMeasureAux_ucbF_permute {K : ℕ} [NeZero K] (f : ℕ → ℝ)
    (ν : BanditInstance K) (τ : Equiv.Perm (Fin K)) (T : ℕ) :
    (t : ℕ) → interactionMeasureAux (ucbFAlgorithm K f) (ν.permute τ) T t =
      (interactionMeasureAux (ucbFAlgorithm K f) ν T t).map (mapHistory τ t)
  | 0 => by rw [interactionMeasureAux_zero, interactionMeasureAux_zero]; exact Measure.map_id.symm
  | t + 1 => by
    have ih := interactionMeasureAux_ucbF_permute f ν τ T t
    set μt := interactionMeasureAux (ucbFAlgorithm K f) ν T t
    refine Measure.ext fun s hs ↦ ?_
    rw [interactionMeasureAux_succ, Measure.compProd_apply hs]
    have hm1 : Measurable fun ha : History K t × Fin K ↦
        rewardKernel (ν.permute τ) t ha (Prod.mk ha ⁻¹' s) :=
      Kernel.measurable_kernel_prodMk_left (α := History K t × Fin K) (β := ℝ) hs
    rw [Measure.lintegral_compProd hm1]
    have hm2 : Measurable fun h : History K t ↦
        ∫⁻ a, rewardKernel (ν.permute τ) t (h, a) (Prod.mk (h, a) ⁻¹' s)
          ∂((ucbFAlgorithm K f).rule T t h) := hm1.lintegral_kernel_prod_right
    rw [ih, lintegral_map (μ := μt) hm2 (measurable_mapHistory τ t)]
    have hs' : MeasurableSet (mapHistory τ (t + 1) ⁻¹' s) :=
      hs.preimage (measurable_mapHistory τ (t + 1))
    have hm1' : Measurable fun ha : History K t × Fin K ↦
        rewardKernel ν t ha (Prod.mk ha ⁻¹' (mapHistory τ (t + 1) ⁻¹' s)) :=
      Kernel.measurable_kernel_prodMk_left (α := History K t × Fin K) (β := ℝ) hs'
    rw [Measure.map_apply (measurable_mapHistory τ (t + 1)) hs, interactionMeasureAux_succ,
      Measure.compProd_apply hs', Measure.lintegral_compProd hm1']
    refine lintegral_congr fun h ↦ ?_
    change ∫⁻ a, rewardKernel (ν.permute τ) t (mapHistory τ t h, a)
        (Prod.mk (mapHistory τ t h, a) ⁻¹' s)
        ∂(uniformFinsetMeasure (ucbActiveSet f t (mapHistory τ t h))) =
      ∫⁻ a, rewardKernel ν t (h, a) (Prod.mk (h, a) ⁻¹' (mapHistory τ (t + 1) ⁻¹' s))
        ∂(uniformFinsetMeasure (ucbActiveSet f t h))
    rw [ucbActiveSet_mapHistory, uniformFinsetMeasure_map_equiv,
      lintegral_map (μ := uniformFinsetMeasure (ucbActiveSet f t h))
        (measurable_of_countable _) (measurable_of_countable _)]
    refine lintegral_congr fun a ↦ ?_; simp [rewardKernel_apply, mapHistory_succ, Set.preimage]

/-- **`UCB-f` is a regular bandit algorithm**: identical arm distributions receive equal expected
pulls, and every arm is pulled at least once in expectation whenever `T ≥ K`. -/
theorem isRegularAlgorithm_ucbFAlgorithm {K : ℕ} [NeZero K] (f : ℕ → ℝ) :
    IsRegularAlgorithm (ucbFAlgorithm K f) where
  symm_expectedPulls ν T i j hij := by
    let τ := Equiv.swap i j
    have hlaw : (ν.permute τ).law = ν.law := by
      ext k : 1; simp only [BanditInstance.permute_law, τ, Equiv.symm_swap]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hperm : ν.permute τ = ν := by
      cases ν with | mk law isProb int_id => dsimp [BanditInstance.permute] at hlaw ⊢; congr
    have hmeas := interactionMeasureAux_ucbF_permute f ν τ T T
    rw [hperm] at hmeas
    rw [expectedPulls_def, expectedPulls_def, interactionMeasure_def]
    have heq_j : ∫ h, (pullCount j T h : ℝ) ∂(interactionMeasureAux (ucbFAlgorithm K f) ν T T) =
        ∫ h, (pullCount (τ i) T h : ℝ)
          ∂((interactionMeasureAux (ucbFAlgorithm K f) ν T T).map (mapHistory τ T)) := by
      rw [← hmeas, Equiv.swap_apply_left]
    rw [heq_j, integral_map (measurable_mapHistory τ T).aemeasurable
      (measurable_coe_pullCount (τ i) T).aestronglyMeasurable]; simp
  one_le_expectedPulls ν T i hKT := by
    rw [expectedPulls_def, interactionMeasure_def]
    set P := interactionMeasureAux (ucbFAlgorithm K f) ν T T
    have hae : ∀ᵐ h ∂P, (1 : ℝ) ≤ (pullCount i T h : ℝ) := by
      rw [ae_iff]
      refine measure_mono_null (fun h hh ↦ ?_) (measure_compl_isUCBTrajectory_eq_zero f ν T T)
      exact fun htraj ↦ hh (Nat.one_le_cast.mpr (one_le_pullCount_of_isUCBTrajectory f hKT htraj i))
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂P := by simp
      _ ≤ ∫ h, (pullCount i T h : ℝ) ∂P :=
        integral_mono_ae (integrable_const _) (integrable_pullCount i T P) hae

/-- **`UCB-f` is a regular multi-arm bandit policy family** across all arm counts `K ≥ 2`. -/
theorem isRegularPolicy_ucbFPolicy (f : ℕ → ℝ) : IsRegularPolicy (ucbFPolicy f) :=
  fun _ _ _ ↦ isRegularAlgorithm_ucbFAlgorithm f

/-! ### 2. Stopped-Sum Sub-Gaussian Concentration -/

/-- The stopped centered cumulative reward of arm `k` up to its first `m` pulls along a `t`-round
history: `\sum_{s=1}^t (r_s - \mu_k) \mathbf{1}\{A_s = k \wedge N_{k, s-1} < m\}`. -/
def stoppedRewardSum {K : ℕ} (μ : Fin K → ℝ) (k : Fin K) (m : ℕ) : (t : ℕ) → History K t → ℝ
  | 0, _ => 0
  | t + 1, ((h, a), r) =>
    stoppedRewardSum μ k m t h + if a = k ∧ pullCount k t h < m then r - μ k else 0

@[simp, grind =]
theorem stoppedRewardSum_zero {K : ℕ} (μ : Fin K → ℝ) (k : Fin K) (m : ℕ) (h : History K 0) :
    stoppedRewardSum μ k m 0 h = 0 := by rfl

@[simp, grind =]
theorem stoppedRewardSum_succ {K : ℕ} (μ : Fin K → ℝ) (k : Fin K) (m t : ℕ) (h : History K t)
    (a : Fin K) (r : ℝ) :
    stoppedRewardSum μ k m (t + 1) ((h, a), r) =
      stoppedRewardSum μ k m t h + if a = k ∧ pullCount k t h < m then r - μ k else 0 := by rfl

/-- Measurability of `stoppedRewardSum μ k m t` on `t`-round histories. -/
@[fun_prop]
theorem measurable_stoppedRewardSum {K : ℕ} (μ : Fin K → ℝ) (k : Fin K) (m : ℕ) :
    (t : ℕ) → Measurable (stoppedRewardSum μ k m t)
  | 0 => measurable_const
  | t + 1 => by
    have ih := measurable_stoppedRewardSum μ k m t
    change Measurable fun p : (History K t × Fin K) × ℝ ↦
      stoppedRewardSum μ k m t p.1.1 +
        if p.1.2 = k ∧ pullCount k t p.1.1 < m then p.2 - μ k else 0
    have hcond : MeasurableSet {p : (History K t × Fin K) × ℝ |
        p.1.2 = k ∧ pullCount k t p.1.1 < m} :=
      ((measurableSet_singleton k).preimage (measurable_snd.comp measurable_fst)).inter
        (measurableSet_lt ((measurable_pullCount k t).comp (measurable_fst.comp measurable_fst))
          measurable_const)
    exact (ih.comp (measurable_fst.comp measurable_fst)).add
      (Measurable.ite hcond (measurable_snd.sub measurable_const) measurable_const)

/-- When `pullCount k t h ≤ m`, `stoppedRewardSum μ k m t h` equals
`rewardSum k t h - N_{k, t} * \mu_k`. -/
theorem stoppedRewardSum_eq_of_le {K : ℕ} (μ : Fin K → ℝ) (k : Fin K) (m : ℕ) :
    (t : ℕ) → (h : History K t) → pullCount k t h ≤ m →
      stoppedRewardSum μ k m t h = rewardSum k t h - (pullCount k t h : ℝ) * μ k
  | 0, _, _ => by simp
  | t + 1, ((h, a), r), hle => by
    simp only [pullCount_succ] at hle
    have hle' : pullCount k t h ≤ m := by split_ifs at hle <;> omega
    simp only [stoppedRewardSum_succ, rewardSum_succ, pullCount_succ,
      stoppedRewardSum_eq_of_le μ k m t h hle']
    by_cases hak : a = k
    · subst hak; have hlt : pullCount a t h < m := by simp at hle; omega
      simp [hlt]; ring
    · simp [hak]

/-- At the moment when `pullCount k t h = m` (`m > 0`), `stoppedRewardSum / m` equals the centered
empirical mean `\widehat{\mu}_{k, t} - \mu_k`. -/
theorem stoppedRewardSum_div_eq_empiricalMean_sub {K : ℕ} (μ : Fin K → ℝ) (k : Fin K) {m : ℕ}
    (hm : 0 < m) (t : ℕ) (h : History K t) (hpull : pullCount k t h = m) :
    stoppedRewardSum μ k m t h / (m : ℝ) = empiricalMean k t h - μ k := by
  rw [stoppedRewardSum_eq_of_le μ k m t h hpull.le, empiricalMean_def, hpull, sub_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

/-- Once `m ≤ pullCount k t h`, the stopped reward sum is frozen at step `t + 1`. -/
theorem stoppedRewardSum_succ_of_le {K : ℕ} (μ : Fin K → ℝ) (k : Fin K) (m t : ℕ)
    (h : History K t) (a : Fin K) (r : ℝ) (hle : m ≤ pullCount k t h) :
    stoppedRewardSum μ k m (t + 1) ((h, a), r) = stoppedRewardSum μ k m t h := by
  have hnot : ¬(a = k ∧ pullCount k t h < m) := fun ⟨_, hlt⟩ ↦ not_lt_of_ge hle hlt; simp [hnot]

/-- When `a ≠ k`, the stopped reward sum of arm `k` does not change at step `t + 1`. -/
theorem stoppedRewardSum_succ_of_ne {K : ℕ} (μ : Fin K → ℝ) (k : Fin K) (m t : ℕ)
    (h : History K t) {a : Fin K} (hne : a ≠ k) (r : ℝ) :
    stoppedRewardSum μ k m (t + 1) ((h, a), r) = stoppedRewardSum μ k m t h := by
  simp [hne]

/-- The stopped pull count `\min(N_{k, t}, m)` of arm `k` capped at `m`. -/
def stoppedPullCount {K : ℕ} (k : Fin K) (m t : ℕ) (h : History K t) : ℕ :=
  min (pullCount k t h) m

theorem stoppedPullCount_def {K : ℕ} (k : Fin K) (m t : ℕ) (h : History K t) :
    stoppedPullCount k m t h = min (pullCount k t h) m := by rfl

/-- Measurability of `stoppedPullCount k m t` on `t`-round histories. -/
@[fun_prop]
theorem measurable_stoppedPullCount {K : ℕ} (k : Fin K) (m t : ℕ) :
    Measurable (stoppedPullCount k m t) :=
  (measurable_pullCount k t).min measurable_const

/-- The stopped pull count `stoppedPullCount k m t h` never exceeds `m`. -/
theorem stoppedPullCount_le {K : ℕ} (k : Fin K) (m t : ℕ) (h : History K t) :
    stoppedPullCount k m t h ≤ m :=
  Nat.min_le_right _ _

/-- One-step recursion for `stoppedPullCount k m`. -/
theorem stoppedPullCount_succ {K : ℕ} (k : Fin K) (m t : ℕ) (h : History K t) (a : Fin K) (r : ℝ) :
    stoppedPullCount k m (t + 1) ((h, a), r) =
      stoppedPullCount k m t h + if a = k ∧ pullCount k t h < m then 1 else 0 := by
  simp only [stoppedPullCount, pullCount_succ]; split_ifs <;> omega

/-- Difference of stopped empirical-mean deviations between arms `i` and `j` at round `t`. -/
noncomputable def ucbStoppedDiff {K : ℕ} (ν : BanditInstance K) (i j : Fin K) (m_i m_j t : ℕ)
    (h : History K t) : ℝ :=
  stoppedRewardSum (armMean ν) i m_i t h / (m_i : ℝ) -
    stoppedRewardSum (armMean ν) j m_j t h / (m_j : ℝ)

theorem ucbStoppedDiff_def {K : ℕ} (ν : BanditInstance K) (i j : Fin K) (m_i m_j t : ℕ)
    (h : History K t) :
    ucbStoppedDiff ν i j m_i m_j t h =
      stoppedRewardSum (armMean ν) i m_i t h / (m_i : ℝ) -
        stoppedRewardSum (armMean ν) j m_j t h / (m_j : ℝ) := by rfl

/-- Measurability of `ucbStoppedDiff ν i j m_i m_j t`. -/
@[fun_prop]
theorem measurable_ucbStoppedDiff {K : ℕ} (ν : BanditInstance K) (i j : Fin K) (m_i m_j t : ℕ) :
    Measurable (ucbStoppedDiff ν i j m_i m_j t) :=
  ((measurable_stoppedRewardSum (armMean ν) i m_i t).div measurable_const).sub
    ((measurable_stoppedRewardSum (armMean ν) j m_j t).div measurable_const)

/-- Stopped variance proxy `(\min(N_{i, t}, m_i) / m_i^2) + (\min(N_{j, t}, m_j) / m_j^2)`
associated with `ucbStoppedDiff ν i j m_i m_j t`. -/
noncomputable def ucbStoppedVar {K : ℕ} (i j : Fin K) (m_i m_j t : ℕ) (h : History K t) : ℝ :=
  (stoppedPullCount i m_i t h : ℝ) / (m_i : ℝ) ^ 2 +
    (stoppedPullCount j m_j t h : ℝ) / (m_j : ℝ) ^ 2

theorem ucbStoppedVar_def {K : ℕ} (i j : Fin K) (m_i m_j t : ℕ) (h : History K t) :
    ucbStoppedVar i j m_i m_j t h =
      (stoppedPullCount i m_i t h : ℝ) / (m_i : ℝ) ^ 2 +
        (stoppedPullCount j m_j t h : ℝ) / (m_j : ℝ) ^ 2 := by rfl

/-- Measurability of `ucbStoppedVar i j m_i m_j t`. -/
@[fun_prop]
theorem measurable_ucbStoppedVar {K : ℕ} (i j : Fin K) (m_i m_j t : ℕ) :
    Measurable (ucbStoppedVar i j m_i m_j t) :=
  ((measurable_from_nat.comp (measurable_stoppedPullCount i m_i t)).div measurable_const).add
    ((measurable_from_nat.comp (measurable_stoppedPullCount j m_j t)).div measurable_const)

/-- Deterministic cap `ucbStoppedVar i j m_i m_j t h ≤ 1 / m_i + 1 / m_j` for `m_i, m_j > 0`. -/
theorem ucbStoppedVar_le {K : ℕ} (i j : Fin K) {m_i m_j : ℕ} (hmi : 0 < m_i) (hmj : 0 < m_j)
    (t : ℕ) (h : History K t) : ucbStoppedVar i j m_i m_j t h ≤ 1 / (m_i : ℝ) + 1 / (m_j : ℝ) := by
  unfold ucbStoppedVar
  have h1 : (stoppedPullCount i m_i t h : ℝ) / (m_i : ℝ) ^ 2 ≤ 1 / (m_i : ℝ) := by
    have hmi_pos : (0 : ℝ) < m_i := Nat.cast_pos.mpr hmi
    calc (stoppedPullCount i m_i t h : ℝ) / (m_i : ℝ) ^ 2
        ≤ (m_i : ℝ) / (m_i : ℝ) ^ 2 := by gcongr; exact_mod_cast stoppedPullCount_le i m_i t h
      _ = 1 / (m_i : ℝ) := by field_simp [hmi_pos.ne']
  have h2 : (stoppedPullCount j m_j t h : ℝ) / (m_j : ℝ) ^ 2 ≤ 1 / (m_j : ℝ) := by
    have hmj_pos : (0 : ℝ) < m_j := Nat.cast_pos.mpr hmj
    calc (stoppedPullCount j m_j t h : ℝ) / (m_j : ℝ) ^ 2
        ≤ (m_j : ℝ) / (m_j : ℝ) ^ 2 := by gcongr; exact_mod_cast stoppedPullCount_le j m_j t h
      _ = 1 / (m_j : ℝ) := by field_simp [hmj_pos.ne']
  linarith

private lemma lintegral_exp_add_sub_armMean_le {M σ : ℝ} {K : ℕ} {ν : BanditInstance K}
    (hν : IsSubgaussianInstance M σ ν) (k : Fin K) (A c : ℝ) :
    ∫⁻ r, ENNReal.ofReal (Real.exp (A + c * (r - armMean ν k) - σ ^ 2 * c ^ 2 / 2))
      ∂(ν.law k) ≤ ENNReal.ofReal (Real.exp A) := by
  have hrew : ∀ r : ℝ,
      ENNReal.ofReal (Real.exp (A + c * (r - armMean ν k) - σ ^ 2 * c ^ 2 / 2)) =
        ENNReal.ofReal (Real.exp (A - σ ^ 2 * c ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (c * (r - armMean ν k))) := fun r ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
  simp_rw [hrew]; rw [lintegral_const_mul _ (by fun_prop)]
  have hsub := hν.hasSubgaussianMGF k
  have hlint : ∫⁻ r, ENNReal.ofReal (Real.exp (c * (r - armMean ν k))) ∂(ν.law k) =
      ENNReal.ofReal (mgf (fun r ↦ r - armMean ν k) (ν.law k) c) :=
    (ofReal_integral_eq_lintegral_ofReal (hsub.integrable_exp_mul c)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  rw [hlint]
  calc ENNReal.ofReal (Real.exp (A - σ ^ 2 * c ^ 2 / 2)) *
        ENNReal.ofReal (mgf (fun r ↦ r - armMean ν k) (ν.law k) c)
      ≤ ENNReal.ofReal (Real.exp (A - σ ^ 2 * c ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (NNReal.mk (σ ^ 2) (sq_nonneg σ) * c ^ 2 / 2)) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal (hsub.mgf_le c)) _
    _ = ENNReal.ofReal (Real.exp A) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; simp

/-- Exponential supermartingale bound for `ucbStoppedDiff` under any bandit algorithm `π` on a
`σ`-sub-Gaussian instance `ν`. -/
theorem lintegral_exp_ucbStoppedDiff_le_one {M σ : ℝ} {K : ℕ} (π : BanditAlgorithm K)
    {ν : BanditInstance K} (hν : IsSubgaussianInstance M σ ν) {i j : Fin K} (hne : i ≠ j)
    (m_i m_j : ℕ) (l : ℝ) (T : ℕ) :
    (t : ℕ) → ∫⁻ h, ENNReal.ofReal (Real.exp (l * ucbStoppedDiff ν i j m_i m_j t h -
      (l ^ 2 * σ ^ 2 / 2) * ucbStoppedVar i j m_i m_j t h)) ∂(interactionMeasureAux π ν T t) ≤ 1
  | 0 => by simp [interactionMeasureAux_zero, ucbStoppedDiff, ucbStoppedVar, stoppedPullCount]
  | t + 1 => by
    have ih := lintegral_exp_ucbStoppedDiff_le_one π hν hne m_i m_j l T t
    set μt := interactionMeasureAux π ν T t
    let M_step : (s : ℕ) → History K s → ℝ≥0∞ := fun s h ↦
      ENNReal.ofReal (Real.exp (l * ucbStoppedDiff ν i j m_i m_j s h -
        (l ^ 2 * σ ^ 2 / 2) * ucbStoppedVar i j m_i m_j s h))
    have hM_meas : ∀ s, Measurable (M_step s) := fun s ↦ by unfold M_step; fun_prop
    rw [interactionMeasureAux_succ]
    change ∫⁻ p, M_step (t + 1) p ∂((μt ⊗ₘ π.rule T t) ⊗ₘ rewardKernel ν t) ≤ 1
    rw [Measure.lintegral_compProd (hM_meas (t + 1))]
    have hinner : ∀ ha : History K t × Fin K,
        ∫⁻ r, M_step (t + 1) (ha, r) ∂(rewardKernel ν t ha) ≤ M_step t ha.1 := by
      rintro ⟨h, a⟩; rw [rewardKernel_apply]
      set A := l * ucbStoppedDiff ν i j m_i m_j t h -
        (l ^ 2 * σ ^ 2 / 2) * ucbStoppedVar i j m_i m_j t h
      by_cases hi : a = i ∧ pullCount i t h < m_i
      · have hrew : ∀ r : ℝ, M_step (t + 1) ((h, a), r) =
            ENNReal.ofReal (Real.exp (A + (l / (m_i : ℝ)) * (r - armMean ν i) -
              σ ^ 2 * (l / (m_i : ℝ)) ^ 2 / 2)) := fun r ↦ by
          dsimp only [M_step, A, ucbStoppedDiff, ucbStoppedVar]; congr 2
          simp [stoppedRewardSum_succ, stoppedPullCount_succ, hi, hne]; ring
        simp_rw [hrew, hi.1]; exact lintegral_exp_add_sub_armMean_le hν i A (l / (m_i : ℝ))
      · by_cases hj : a = j ∧ pullCount j t h < m_j
        · have hrew : ∀ r : ℝ, M_step (t + 1) ((h, a), r) =
              ENNReal.ofReal (Real.exp (A + (-l / (m_j : ℝ)) * (r - armMean ν j) -
                σ ^ 2 * (-l / (m_j : ℝ)) ^ 2 / 2)) := fun r ↦ by
            dsimp only [M_step, A, ucbStoppedDiff, ucbStoppedVar]; congr 2
            simp [stoppedRewardSum_succ, stoppedPullCount_succ, hj, hne.symm]; ring
          simp_rw [hrew, hj.1]; exact lintegral_exp_add_sub_armMean_le hν j A (-l / (m_j : ℝ))
        · have hrew : ∀ r : ℝ, M_step (t + 1) ((h, a), r) = M_step t h := fun r ↦ by
            dsimp only [M_step, ucbStoppedDiff, ucbStoppedVar]
            simp [stoppedRewardSum_succ, stoppedPullCount_succ, hi, hj]
          simp_rw [hrew, lintegral_const, measure_univ, mul_one]; exact le_rfl
    refine (lintegral_mono hinner).trans ?_
    rw [Measure.lintegral_compProd (f := fun ha : History K t × Fin K ↦ M_step t ha.1)
      ((hM_meas t).comp measurable_fst)]
    simpa [lintegral_const, measure_univ, mul_one] using ih

/-- Sub-Gaussian tail bound for the stopped empirical-mean difference `ucbStoppedDiff`. -/
theorem measureReal_ucbStoppedDiff_ge_le {M σ : ℝ} {K : ℕ} (π : BanditAlgorithm K)
    {ν : BanditInstance K} (hν : IsSubgaussianInstance M σ ν) {i j : Fin K} (hne : i ≠ j)
    {m_i m_j : ℕ} (hmi : 0 < m_i) (hmj : 0 < m_j) (T : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (interactionMeasure π ν T).real {h : History K T | x ≤ ucbStoppedDiff ν i j m_i m_j T h} ≤
      Real.exp (-x ^ 2 / (2 * σ ^ 2 * (1 / (m_i : ℝ) + 1 / (m_j : ℝ)))) := by
  set P := interactionMeasure π ν T; set v : ℝ := 1 / (m_i : ℝ) + 1 / (m_j : ℝ)
  have hmi_pos : (0 : ℝ) < m_i := Nat.cast_pos.mpr hmi
  have hmj_pos : (0 : ℝ) < m_j := Nat.cast_pos.mpr hmj
  have hv_pos : 0 < v := by positivity
  have hσ_pos : 0 < σ := hν.σ_pos
  set l : ℝ := x / (σ ^ 2 * v); have hl_nonneg : 0 ≤ l := by positivity
  let g : History K T → ℝ≥0∞ := fun h ↦
    ENNReal.ofReal (Real.exp (l * ucbStoppedDiff ν i j m_i m_j T h -
      (l ^ 2 * σ ^ 2 / 2) * ucbStoppedVar i j m_i m_j T h))
  have hg_meas : AEMeasurable g P := (by unfold g; fun_prop : Measurable g).aemeasurable
  have hlint : ∫⁻ h, g h ∂P ≤ 1 := by
    rw [show P = interactionMeasureAux π ν T T from interactionMeasure_def π ν T]
    exact lintegral_exp_ucbStoppedDiff_le_one π hν hne m_i m_j l T T
  set c := ENNReal.ofReal (Real.exp (x ^ 2 / (2 * σ ^ 2 * v)))
  have hsub : {h : History K T | x ≤ ucbStoppedDiff ν i j m_i m_j T h} ⊆ {h | c ≤ g h} := by
    intro h hh; dsimp only [Set.mem_ofPred_eq, c, g] at hh ⊢
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hvar := ucbStoppedVar_le i j hmi hmj T h
    have h1 := mul_le_mul_of_nonneg_left hh hl_nonneg
    have h2 : (l ^ 2 * σ ^ 2 / 2) * ucbStoppedVar i j m_i m_j T h ≤ (l ^ 2 * σ ^ 2 / 2) * v :=
      mul_le_mul_of_nonneg_left hvar (by positivity)
    have h3 : x ^ 2 / (2 * σ ^ 2 * v) = l * x - (l ^ 2 * σ ^ 2 / 2) * v := by
      dsimp [l]; field_simp [hσ_pos.ne', hv_pos.ne']; ring
    linarith
  have hmarkov : c * P {h : History K T | x ≤ ucbStoppedDiff ν i j m_i m_j T h} ≤ 1 :=
    (mul_le_mul_right (measure_mono hsub) c).trans
      ((mul_meas_ge_le_lintegral₀ hg_meas c).trans hlint)
  have hle_enn : P {h : History K T | x ≤ ucbStoppedDiff ν i j m_i m_j T h} ≤
      ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * σ ^ 2 * v))) := by
    calc P {h : History K T | x ≤ ucbStoppedDiff ν i j m_i m_j T h}
        = (ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * σ ^ 2 * v))) * c) *
            P {h : History K T | x ≤ ucbStoppedDiff ν i j m_i m_j T h} := by
          dsimp [c]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_div, neg_add_cancel,
            Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * σ ^ 2 * v))) *
            (c * P {h : History K T | x ≤ ucbStoppedDiff ν i j m_i m_j T h}) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * σ ^ 2 * v))) * 1 := mul_le_mul_right hmarkov _
      _ = ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * σ ^ 2 * v))) := mul_one _
  rw [Measure.real, ← ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn

/-! ### 3. Fluid Crossing Decomposition and Fourth-Moment Tail Bounds -/

private lemma exists_crossing_ucbStoppedDiff {K : ℕ} (hK : 2 ≤ K) (ν : BanditInstance K)
    (f : ℕ → ℝ) (i : Fin K) {m_0 : ℕ} (hm0 : K ≤ m_0) :
    ∀ (s : ℕ) (h : History K s), IsUCBTrajectory f s h → m_0 < pullCount i s h →
      ∃ t ∈ Finset.Ico m_0 s, ∃ j ∈ Finset.univ.erase i, ∃ m ∈ Finset.Icc 1 (t + 1),
        m ≤ pullCount j s h ∧
        (K - 1 : ℝ) * ((m : ℝ) - fluidPulls ν f (t + 1) j) ≤
          (t : ℝ) - (m_0 : ℝ) - ∑ k ∈ Finset.univ.erase i, fluidPulls ν f (t + 1) k ∧
        f (t + 1) * (1 / √(m : ℝ) - 1 / √(m_0 : ℝ)) + (armMean ν j - armMean ν i) ≤
          ucbStoppedDiff ν i j m_0 m s h
  | 0, h, _, hgt => by simp [pullCount_zero] at hgt
  | s + 1, ((h, a), r), ⟨hh, ha⟩, hgt => by
    by_cases hprev : m_0 < pullCount i s h
    · obtain ⟨t, ht, j, hj, m, hm, hmj_le, hpig, hdiff⟩ :=
        exists_crossing_ucbStoppedDiff hK ν f i hm0 s h hh hprev
      refine ⟨t, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1,
        (Finset.mem_Ico.mp ht).2.trans (Nat.lt_succ_self s)⟩, j, hj, m, hm, ?_, hpig, ?_⟩
      · simp only [pullCount_succ]; exact hmj_le.trans (Nat.le_add_right _ _)
      · unfold ucbStoppedDiff at hdiff ⊢
        rw [stoppedRewardSum_succ_of_le _ i m_0 s h a r hprev.le,
          stoppedRewardSum_succ_of_le _ j m s h a r hmj_le]; exact hdiff
    · have hle : pullCount i s h ≤ m_0 := not_lt.mp hprev
      have hai : a = i := by
        by_contra hne; simp only [pullCount_succ, hne, ↓reduceIte, add_zero] at hgt; omega
      have heq : pullCount i s h = m_0 := by
        simp only [pullCount_succ, hai, ↓reduceIte] at hgt; omega
      have hms : m_0 ≤ s := heq ▸ pullCount_le i s h; have hKs : K ≤ s := hm0.trans hms
      have hne_erase : (Finset.univ.erase i).Nonempty := by
        have : NeZero K := ⟨by omega⟩
        rw [Finset.erase_nonempty (Finset.mem_univ i), ← Finset.one_lt_card_iff_nontrivial]
        simp; omega
      obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image (Finset.univ.erase i)
        (fun k : Fin K ↦ (pullCount k s h : ℝ) - fluidPulls ν f (s + 1) k) hne_erase
      set m := pullCount j s h
      have h1m : 1 ≤ m := one_le_pullCount_of_isUCBTrajectory f hKs hh j
      have hms_j : m ≤ s := pullCount_le j s h; have hj_ne : j ≠ i := (Finset.mem_erase.mp hj_mem).1
      refine ⟨s, Finset.mem_Ico.mpr ⟨hms, Nat.lt_succ_self s⟩, j, hj_mem, m,
        Finset.mem_Icc.mpr ⟨h1m, hms_j.trans (Nat.le_succ s)⟩, by simp [pullCount_succ, m], ?_, ?_⟩
      · have hcard : ((Finset.univ.erase i).card : ℝ) = (K - 1 : ℝ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
            Nat.cast_sub (by omega), Nat.cast_one]
        have hsum_p : ∑ k ∈ Finset.univ.erase i, (pullCount k s h : ℝ) = (s : ℝ) - (m_0 : ℝ) := by
          have htot : (∑ k ∈ Finset.univ.erase i, pullCount k s h) + pullCount i s h = s := by
            rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), sum_pullCount s h]
          have htot_r : (∑ k ∈ Finset.univ.erase i, (pullCount k s h : ℝ)) +
              (pullCount i s h : ℝ) = (s : ℝ) := by exact_mod_cast htot
          rw [heq] at htot_r; linarith
        calc (K - 1 : ℝ) * ((m : ℝ) - fluidPulls ν f (s + 1) j)
            = ∑ _ ∈ Finset.univ.erase i, ((m : ℝ) - fluidPulls ν f (s + 1) j) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ ∑ k ∈ Finset.univ.erase i, ((pullCount k s h : ℝ) - fluidPulls ν f (s + 1) k) :=
              Finset.sum_le_sum fun k hk ↦ hj_min k hk
          _ = (s : ℝ) - (m_0 : ℝ) - ∑ k ∈ Finset.univ.erase i, fluidPulls ν f (s + 1) k := by
              rw [Finset.sum_sub_distrib, hsum_p]
      · have hucb := (mem_ucbActiveSet_of_ge f hKs h i).mp (hai ▸ ha) j
        rw [ucbIndex_def, ucbIndex_def, heq] at hucb; unfold ucbStoppedDiff
        rw [stoppedRewardSum_succ_of_le _ i m_0 s h a r heq.ge,
          stoppedRewardSum_succ_of_ne _ j m s h (hai.trans_ne hj_ne.symm) r,
          stoppedRewardSum_div_eq_empiricalMean_sub _ i (by omega) s h heq,
          stoppedRewardSum_div_eq_empiricalMean_sub _ j h1m s h rfl]
        have hmul_sub : f (s + 1) * (1 / √(m : ℝ) - 1 / √(m_0 : ℝ)) =
            f (s + 1) / √(pullCount j s h : ℝ) - f (s + 1) / √(m_0 : ℝ) := by dsimp [m]; ring
        linarith

private lemma div_two_le_sqrt_add_mul_inv_sqrt_sub {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b / (2 * (a + b)) ≤ √(a + b) * (1 / √a - 1 / √(a + b)) := by
  set x := √a; set y := √(a + b)
  have hx : 0 < x := Real.sqrt_pos.mpr ha; have hy : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha.le; have hy2 : y ^ 2 = a + b := Real.sq_sqrt (by linarith)
  have hb_eq : b = y ^ 2 - x ^ 2 := by linarith
  have h1 : √(a + b) * (1 / √a - 1 / √(a + b)) = (y - x) / x := by
    change y * (1 / x - 1 / y) = (y - x) / x; field_simp [hx.ne', hy.ne']
  have h2 : b / (2 * (a + b)) = (y ^ 2 - x ^ 2) / (2 * y ^ 2) := by rw [← hy2, hb_eq]
  rw [h1, h2, div_le_div_iff₀ (by positivity) hx]
  have := mul_nonneg (by linarith : 0 ≤ y - x)
    (add_nonneg (mul_nonneg hy.le (by linarith : 0 ≤ y - x)) (by linarith : 0 ≤ y ^ 2 - x ^ 2))
  nlinarith

private lemma div_two_le_sqrt_mul_inv_sqrt_sub {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b / (2 * (a + b)) ≤ √a * (1 / √a - 1 / √(a + b)) := by
  set x := √a; set y := √(a + b)
  have hx : 0 < x := Real.sqrt_pos.mpr ha; have hy : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha.le; have hy2 : y ^ 2 = a + b := Real.sq_sqrt (by linarith)
  have hb_eq : b = y ^ 2 - x ^ 2 := by linarith
  have h1 : √a * (1 / √a - 1 / √(a + b)) = (y - x) / y := by
    change x * (1 / x - 1 / y) = (y - x) / y; field_simp [hx.ne', hy.ne']
  have h2 : b / (2 * (a + b)) = (y ^ 2 - x ^ 2) / (2 * y ^ 2) := by rw [← hy2, hb_eq]
  rw [h1, h2, div_le_div_iff₀ (by positivity) hy]
  have : 0 ≤ y * (y - x) ^ 2 := mul_nonneg hy.le (sq_nonneg _); nlinarith

private lemma inv_sqrt_sub_mono_right {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : a ≤ b₁) (hb : b₁ ≤ b₂) :
    1 / √a - 1 / √b₁ ≤ 1 / √a - 1 / √b₂ :=
  sub_le_sub_left (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (ha.trans_le hb₁))
    (Real.sqrt_le_sqrt hb)) _

private lemma variance_ratio_left {y₁ m A B : ℝ} (hy₁ : 0 < y₁) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hle : y₁ ≤ m) : (√y₁ * A) ^ 2 / 2 ≤ (A + B) ^ 2 / (1 / y₁ + 1 / m) := by
  have hm : 0 < m := hy₁.trans_le hle; have h1 : 0 < 1 / y₁ + 1 / m := by positivity
  have hsum : 1 / y₁ + 1 / m ≤ 2 / y₁ := by
    have : 1 / m ≤ 1 / y₁ := one_div_le_one_div_of_le hy₁ hle
    rw [show 2 / y₁ = 1 / y₁ + 1 / y₁ by ring]; linarith
  have hA2 : A ^ 2 ≤ (A + B) ^ 2 := by nlinarith
  calc (√y₁ * A) ^ 2 / 2 = A ^ 2 / (2 / y₁) := by
        rw [mul_pow, Real.sq_sqrt hy₁.le]; field_simp [hy₁.ne']
    _ ≤ (A + B) ^ 2 / (2 / y₁) := div_le_div_of_nonneg_right hA2 (by positivity)
    _ ≤ (A + B) ^ 2 / (1 / y₁ + 1 / m) := div_le_div_of_nonneg_left (sq_nonneg _) h1 hsum

private lemma pure_variance_ratio_ge {K q₁ w n_i n_j m : ℝ} (hK : 2 ≤ K) (hq₁ : 0 < q₁)
    (hqw : q₁ ≤ w) (hni : 0 < n_i) (hm : 0 < m) (hmin : min n_i n_j ≤ w)
    (hm_nj : m + q₁ / (K - 1) ≤ n_j) :
    let y₁ := n_i + q₁ / 2; let y₂ := m + q₁ / (K - 1)
    let A := 1 / √n_i - 1 / √y₁; let B := 1 / √m - 1 / √y₂
    (q₁ / (8 * K * w)) ^ 2 / 2 ≤ (A + B) ^ 2 / (1 / y₁ + 1 / m) := by
  intro y₁ y₂ A B
  have hK1 : 0 < K - 1 := by linarith
  have hqK1 : 0 < q₁ / (K - 1) := div_pos hq₁ hK1
  have hy₁ : 0 < y₁ := by dsimp [y₁]; positivity
  have hw : 0 < w := hq₁.trans_le hqw
  have hA : 0 ≤ A := sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hni)
    (Real.sqrt_le_sqrt (by dsimp [y₁]; linarith)))
  have hB : 0 ≤ B := sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm)
    (Real.sqrt_le_sqrt (by dsimp [y₂]; linarith)))
  rcases le_total y₁ m with hcase | hcase
  · have hni_w : n_i ≤ w := (le_min le_rfl (by dsimp [y₁] at hcase; linarith)).trans hmin
    have hA_low : q₁ / (8 * K * w) ≤ √y₁ * A := by
      refine (le_trans ?_ (div_two_le_sqrt_add_mul_inv_sqrt_sub hni (by positivity : 0 ≤ q₁ / 2)))
      rw [div_div, show 2 * (2 * (n_i + q₁ / 2)) = 4 * n_i + 2 * q₁ by ring]
      exact div_le_div_of_nonneg_left hq₁.le (by positivity) (by nlinarith)
    have hsq : (q₁ / (8 * K * w)) ^ 2 / 2 ≤ (√y₁ * A) ^ 2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA_low 2) (by norm_num)
    exact hsq.trans (variance_ratio_left hy₁ hA hB hcase)
  · have hm_w : m ≤ w + q₁ / 2 := by
      have : m - q₁ / 2 ≤ min n_i n_j := le_min (by dsimp [y₁] at hcase; linarith) (by linarith)
      linarith
    have hB_low : q₁ / (8 * K * w) ≤ √m * B := by
      refine (le_trans ?_ (div_two_le_sqrt_mul_inv_sqrt_sub hm hqK1.le))
      have hrew : (q₁ / (K - 1)) / (2 * (m + q₁ / (K - 1))) =
          q₁ / (2 * (K - 1) * m + 2 * q₁) := by field_simp [hK1.ne']
      rw [hrew]; exact div_le_div_of_nonneg_left hq₁.le (by positivity) (by nlinarith)
    have hsq : (q₁ / (8 * K * w)) ^ 2 / 2 ≤ (√m * B) ^ 2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hB_low 2) (by norm_num)
    simpa [add_comm] using hsq.trans (variance_ratio_left hm hB hA hcase)

private lemma ucb_crossing_exponent_ge {σ : ℝ} {K : ℕ} (hK : 2 ≤ K) (hσ : 0 < σ)
    (ν : BanditInstance K) {f : ℕ → ℝ} {t₀ : ℕ} (ht₀ : 2 ≤ t₀) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hft₀ : 0 < f t₀) (hf_mono : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hf_log : ∀ t : ℕ, t₀ ≤ t → c₁ * Real.log (t : ℝ) ≤ f t)
    (hpull_mono : ∀ k : Fin K, ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
      fluidPulls ν f t₁ k ≤ fluidPulls ν f t₂ k)
    (hdiv_mono : ∀ k : Fin K, ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
      fluidPulls ν f t₁ k / f t₁ ≤ fluidPulls ν f t₂ k / f t₂)
    {T : ℕ} (i : Fin K) {q : ℝ}
    (hq : max 2 ((Real.log (T : ℝ) / f T) *
      min (fluidPulls ν f T i) (secondBestFluidPulls ν f T)) ≤ q)
    {m_0 t m : ℕ} {j : Fin K} (hm0_eq : m_0 = ⌊fluidPulls ν f T i + q⌋₊)
    (hm0 : max K t₀ ≤ m_0) (ht : t ∈ Finset.Ico m_0 T) (hj : j ∈ Finset.univ.erase i)
    (hm : m ∈ Finset.Icc 1 (t + 1))
    (hpig : (K - 1 : ℝ) * ((m : ℝ) - fluidPulls ν f (t + 1) j) ≤
      (t : ℝ) - (m_0 : ℝ) - ∑ k ∈ Finset.univ.erase i, fluidPulls ν f (t + 1) k) :
    let x := f (t + 1) * (1 / √(m : ℝ) - 1 / √(m_0 : ℝ)) + (armMean ν j - armMean ν i)
    let c₀ := (min 1 c₁) ^ 2 / (256 * σ ^ 2 * (K : ℝ) ^ 2)
    0 ≤ x ∧ c₀ * (Real.log ((t + 1 : ℕ) : ℝ)) ^ 2 ≤
      x ^ 2 / (2 * σ ^ 2 * (1 / (m_0 : ℝ) + 1 / (m : ℝ))) := by
  have ht_ge : m_0 ≤ t := (Finset.mem_Ico.mp ht).1
  have ht_lt : t < T := (Finset.mem_Ico.mp ht).2
  have hm0_K : K ≤ m_0 := (le_max_left _ _).trans hm0
  have hm0_t0 : t₀ ≤ m_0 := (le_max_right _ _).trans hm0
  have ht1_t0 : t₀ ≤ t + 1 := by omega
  have ht1_leT : t + 1 ≤ T := by omega
  have h1m : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
  have hf_t1 : 0 < f (t + 1) := hft₀.trans_le (hf_mono le_rfl ht1_t0)
  have hf_T : 0 < f T := hf_t1.trans_le (hf_mono ht1_t0 ht1_leT)
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hq_log := (le_max_right _ _).trans hq
  have hn_mono_i := hpull_mono i ht1_t0 ht1_leT
  have hm0_gt : fluidPulls ν f T i + q - 1 < (m_0 : ℝ) := hm0_eq ▸ Nat.sub_one_lt_floor _
  have hsum_fl : ∑ k ∈ Finset.univ.erase i, fluidPulls ν f (t + 1) k =
      ((t + 1 : ℕ) : ℝ) - fluidPulls ν f (t + 1) i := by
    have htot := sum_fluidPulls ν f (t + 1) (by omega) hf_t1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at htot; linarith
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK1_pos : (0 : ℝ) < (K - 1 : ℝ) := by linarith
  have hm_le_fl : (m : ℝ) + q / (K - 1 : ℝ) ≤ fluidPulls ν f (t + 1) j := by
    have h1 : ((m : ℝ) - fluidPulls ν f (t + 1) j) * (K - 1 : ℝ) ≤ -q := by
      rw [hsum_fl, Nat.cast_add, Nat.cast_one] at hpig; linarith
    have h2 := (le_div_iff₀ hK1_pos).mpr h1; linarith [neg_div (K - 1 : ℝ) q]
  set n_i := fluidPulls ν f (t + 1) i; set n_j := fluidPulls ν f (t + 1) j
  set n_2 := secondBestFluidPulls ν f (t + 1)
  have hni_pos : 0 < n_i := fluidPulls_pos ν f (Nat.succ_pos t) hf_t1 i
  have hn2_pos : 0 < n_2 := by
    dsimp [n_2]; rw [secondBestFluidPulls_eq ν f (t + 1) hK]
    exact fluidPulls_pos ν f (Nat.succ_pos t) hf_t1 _
  set w := min n_i n_2; have hw_pos : 0 < w := lt_min hni_pos hn2_pos
  set q₁ := min q w; have hq₁_pos : 0 < q₁ := lt_min (by linarith) hw_pos
  have hq₁_le_q : q₁ ≤ q := min_le_left _ _; have hq₁_le_w : q₁ ≤ w := min_le_right _ _
  set y₁ := n_i + q₁ / 2; set y₂ := (m : ℝ) + q₁ / (K - 1 : ℝ)
  have hy₁_pos : 0 < y₁ := by positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr h1m
  have hy₁_le_m0 : y₁ ≤ (m_0 : ℝ) := by dsimp [y₁]; linarith
  have hy₂_le_nj : y₂ ≤ n_j := by
    dsimp [y₂]; linarith [div_le_div_of_nonneg_right hq₁_le_q hK1_pos.le]
  set A := 1 / √n_i - 1 / √y₁; set B := 1 / √(m : ℝ) - 1 / √y₂
  have hA_nonneg : 0 ≤ A := sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hni_pos)
    (Real.sqrt_le_sqrt (by dsimp [y₁]; linarith)))
  have hB_nonneg : 0 ≤ B := sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm_pos)
    (Real.sqrt_le_sqrt (by dsimp [y₂]; linarith [div_pos hq₁_pos hK1_pos])))
  have hbal := fluid_balance_eq ν f (Nat.succ_pos t) hf_t1 i j
  set x := f (t + 1) * (1 / √(m : ℝ) - 1 / √(m_0 : ℝ)) + (armMean ν j - armMean ν i)
  have hx_ge : f (t + 1) * (A + B) ≤ x := by
    have hx_eq : x = f (t + 1) * ((1 / √n_i - 1 / √(m_0 : ℝ)) + (1 / √(m : ℝ) - 1 / √n_j)) := by
      dsimp [x, n_i, n_j]
      have : armMean ν j - armMean ν i = f (t + 1) / √n_i - f (t + 1) / √n_j := by linarith
      rw [this]; ring
    rw [hx_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (inv_sqrt_sub_mono_right hni_pos (by dsimp [y₁]; linarith) hy₁_le_m0)
      (inv_sqrt_sub_mono_right hm_pos (by dsimp [y₂]; linarith [div_pos hq₁_pos hK1_pos])
        hy₂_le_nj)) hf_t1.le
  have hx_nonneg : 0 ≤ x := (mul_nonneg hf_t1.le (add_nonneg hA_nonneg hB_nonneg)).trans hx_ge
  refine ⟨hx_nonneg, ?_⟩
  have hratio_ge : (q₁ / (8 * (K : ℝ) * w)) ^ 2 / 2 ≤ (A + B) ^ 2 / (1 / y₁ + 1 / (m : ℝ)) :=
    pure_variance_ratio_ge hK_ge2 hq₁_pos hq₁_le_w hni_pos hm_pos
      (min_fluidPulls_le_min_secondBestFluidPulls ν f (t + 1) hK hj_ne) hy₂_le_nj
  set c₁' := min 1 c₁
  have hc₁'_pos : 0 < c₁' := lt_min zero_lt_one hc₁
  have hlog_t1_pos : 0 < Real.log ((t + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < t + 1))
  have hlog_t1_le_T : Real.log ((t + 1 : ℕ) : ℝ) ≤ Real.log (T : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast ht1_leT)
  have hw_div_le : w / f (t + 1) ≤
      min (fluidPulls ν f T i) (secondBestFluidPulls ν f T) / f T := by
    rw [← min_div_div_right hf_t1.le, ← min_div_div_right hf_T.le]
    refine min_le_min (hdiv_mono i ht1_t0 ht1_leT) ?_
    dsimp [n_2]
    rw [secondBestFluidPulls_eq ν f (t + 1) hK, secondBestFluidPulls_eq ν f T hK]
    exact hdiv_mono (secondOptArm ν hK) ht1_t0 ht1_leT
  have hfq₁_ge : c₁' * Real.log ((t + 1 : ℕ) : ℝ) * w ≤ f (t + 1) * q₁ := by
    dsimp [q₁]; rw [mul_min_of_nonneg _ _ hf_t1.le]; refine le_min ?_ ?_
    · have h1 : Real.log ((t + 1 : ℕ) : ℝ) * (w / f (t + 1)) ≤ q := by
        calc Real.log ((t + 1 : ℕ) : ℝ) * (w / f (t + 1))
            ≤ Real.log (T : ℝ) *
                (min (fluidPulls ν f T i) (secondBestFluidPulls ν f T) / f T) :=
              mul_le_mul hlog_t1_le_T hw_div_le (div_nonneg hw_pos.le hf_t1.le)
                (hlog_t1_pos.le.trans hlog_t1_le_T)
          _ = (Real.log (T : ℝ) / f T) *
                min (fluidPulls ν f T i) (secondBestFluidPulls ν f T) := by ring
          _ ≤ q := hq_log
      have h2 : Real.log ((t + 1 : ℕ) : ℝ) * w ≤ f (t + 1) * q := by
        have := mul_le_mul_of_nonneg_left h1 hf_t1.le
        rwa [← mul_assoc, mul_comm (f (t + 1)), mul_assoc, mul_div_cancel₀ _ hf_t1.ne'] at this
      have hc₁'_le1 : c₁' ≤ 1 := min_le_left _ _
      calc c₁' * Real.log ((t + 1 : ℕ) : ℝ) * w
          ≤ 1 * Real.log ((t + 1 : ℕ) : ℝ) * w := by gcongr
        _ ≤ f (t + 1) * q := by linarith
    · have hc₁'_le : c₁' ≤ c₁ := min_le_right _ _
      have hft_ge : c₁' * Real.log ((t + 1 : ℕ) : ℝ) ≤ f (t + 1) :=
        (mul_le_mul_of_nonneg_right hc₁'_le hlog_t1_pos.le).trans (hf_log (t + 1) ht1_t0)
      exact mul_le_mul_of_nonneg_right hft_ge hw_pos.le
  have hbase_le : c₁' * Real.log ((t + 1 : ℕ) : ℝ) / (8 * (K : ℝ)) ≤
      f (t + 1) * (q₁ / (8 * (K : ℝ) * w)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc c₁' * Real.log ((t + 1 : ℕ) : ℝ) / (8 * (K : ℝ)) * (8 * (K : ℝ) * w)
        = c₁' * Real.log ((t + 1 : ℕ) : ℝ) * w := by field_simp [hK_ge2]
      _ ≤ f (t + 1) * q₁ := hfq₁_ge
  have hbase_sq : (c₁' * Real.log ((t + 1 : ℕ) : ℝ) / (8 * (K : ℝ))) ^ 2 ≤
      (f (t + 1)) ^ 2 * (q₁ / (8 * (K : ℝ) * w)) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hbase_le 2).trans_eq (mul_pow _ _ _)
  have hvar_mono : 1 / (m_0 : ℝ) + 1 / (m : ℝ) ≤ 1 / y₁ + 1 / (m : ℝ) :=
    add_le_add_left (one_div_le_one_div_of_le hy₁_pos hy₁_le_m0) _
  have hx_sq : (f (t + 1)) ^ 2 * (A + B) ^ 2 ≤ x ^ 2 :=
    (mul_pow (f (t + 1)) (A + B) 2).symm.le.trans
      (pow_le_pow_left₀ (mul_nonneg hf_t1.le (add_nonneg hA_nonneg hB_nonneg)) hx_ge 2)
  have hm0_pos : (0 : ℝ) < m_0 := Nat.cast_pos.mpr (by omega)
  calc (c₁' ^ 2 / (256 * σ ^ 2 * (K : ℝ) ^ 2)) * (Real.log ((t + 1 : ℕ) : ℝ)) ^ 2
      = ((c₁' * Real.log ((t + 1 : ℕ) : ℝ) / (8 * (K : ℝ))) ^ 2 / 2) / (2 * σ ^ 2) := by ring
    _ ≤ ((f (t + 1)) ^ 2 * ((q₁ / (8 * (K : ℝ) * w)) ^ 2 / 2)) / (2 * σ ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ ((f (t + 1)) ^ 2 * ((A + B) ^ 2 / (1 / y₁ + 1 / (m : ℝ)))) / (2 * σ ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_ge (sq_nonneg _))
          (by positivity)
    _ = ((f (t + 1)) ^ 2 * (A + B) ^ 2) / (2 * σ ^ 2 * (1 / y₁ + 1 / (m : ℝ))) := by
        rw [← mul_div_assoc, div_div, mul_comm (1 / y₁ + 1 / (m : ℝ)) (2 * σ ^ 2)]
    _ ≤ x ^ 2 / (2 * σ ^ 2 * (1 / y₁ + 1 / (m : ℝ))) :=
        div_le_div_of_nonneg_right hx_sq (by positivity)
    _ ≤ x ^ 2 / (2 * σ ^ 2 * (1 / (m_0 : ℝ) + 1 / (m : ℝ))) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hvar_mono (by positivity))

private lemma measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] (P : Measure α)
    (s : Finset ι) (E : ι → Set α) :
    P.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

/-- Exponential crossing-sum upper bound for `P_ν(N_{i, T} > n_i^T + q)` under `UCB-f`. -/
theorem ucbF_pullCount_tail_bound_sum {M σ : ℝ} {K : ℕ} [NeZero K]
    {ν : BanditInstance K} (hν : IsSubgaussianInstance M σ ν) {f : ℕ → ℝ} {t₀ : ℕ}
    (ht₀ : 2 ≤ t₀) {c₁ : ℝ} (hc₁ : 0 < c₁) (hft₀ : 0 < f t₀)
    (hf_mono : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hf_log : ∀ t : ℕ, t₀ ≤ t → c₁ * Real.log (t : ℝ) ≤ f t)
    (hpull_mono : ∀ k : Fin K, ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
      fluidPulls ν f t₁ k ≤ fluidPulls ν f t₂ k)
    (hdiv_mono : ∀ k : Fin K, ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
      fluidPulls ν f t₁ k / f t₁ ≤ fluidPulls ν f t₂ k / f t₂)
    (T : ℕ) (i : Fin K) {q : ℝ}
    (hq : max 2 ((Real.log (T : ℝ) / f T) *
      min (fluidPulls ν f T i) (secondBestFluidPulls ν f T)) ≤ q)
    (hm0 : max K t₀ ≤ ⌊fluidPulls ν f T i + q⌋₊) :
    let c₀ := (min 1 c₁) ^ 2 / (256 * σ ^ 2 * (K : ℝ) ^ 2)
    (interactionMeasure (ucbFAlgorithm K f) ν T).real
      {h : History K T | fluidPulls ν f T i + q < (pullCount i T h : ℝ)} ≤
    ∑ t ∈ Finset.Ico ⌊fluidPulls ν f T i + q⌋₊ T,
      (K - 1 : ℝ) * ((t + 1 : ℕ) : ℝ) * Real.exp (-c₀ * (Real.log ((t + 1 : ℕ) : ℝ)) ^ 2) := by
  intro c₀; set P := interactionMeasure (ucbFAlgorithm K f) ν T
  set m_0 := ⌊fluidPulls ν f T i + q⌋₊
  have hK : 2 ≤ K := hν.two_le_arms; have hσ : 0 < σ := hν.σ_pos
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hfl_nn : 0 ≤ fluidPulls ν f T i + q := add_nonneg (fluidPulls_nonneg ν f T i) (by linarith)
  have hm0_K : K ≤ m_0 := (le_max_left _ _).trans hm0
  let E (t : ℕ) (j : Fin K) (m : ℕ) : Set (History K T) :=
    if (K - 1 : ℝ) * ((m : ℝ) - fluidPulls ν f (t + 1) j) ≤
        (t : ℝ) - (m_0 : ℝ) - ∑ k ∈ Finset.univ.erase i, fluidPulls ν f (t + 1) k then
      {h : History K T | f (t + 1) * (1 / √(m : ℝ) - 1 / √(m_0 : ℝ)) +
        (armMean ν j - armMean ν i) ≤ ucbStoppedDiff ν i j m_0 m T h}
    else ∅
  have hsub : {h : History K T | fluidPulls ν f T i + q < (pullCount i T h : ℝ)} ⊆
      {h : History K T | ¬IsUCBTrajectory f T h} ∪
        ⋃ t ∈ Finset.Ico m_0 T, ⋃ j ∈ Finset.univ.erase i, ⋃ m ∈ Finset.Icc 1 (t + 1),
          E t j m := by
    intro h hh; by_cases htraj : IsUCBTrajectory f T h
    · right; have hm0_lt : m_0 < pullCount i T h := Nat.floor_lt hfl_nn |>.mpr hh
      obtain ⟨t, ht, j, hj, m, hm, _, hpig, hdiff⟩ :=
        exists_crossing_ucbStoppedDiff hK ν f i hm0_K T h htraj hm0_lt
      refine Set.mem_biUnion ht (Set.mem_biUnion hj (Set.mem_biUnion hm ?_))
      dsimp only [E]; split_ifs; exact hdiff
    · exact Or.inl htraj
  have hnull : P.real {h : History K T | ¬IsUCBTrajectory f T h} = 0 := by
    simp [Measure.real, P, interactionMeasure_def, measure_compl_isUCBTrajectory_eq_zero]
  have hunion : P.real {h : History K T | fluidPulls ν f T i + q < (pullCount i T h : ℝ)} ≤
      ∑ t ∈ Finset.Ico m_0 T, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ Finset.Icc 1 (t + 1),
        P.real (E t j m) := by
    refine (measureReal_mono hsub (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans ?_)
    rw [hnull, zero_add]
    refine (measureReal_biUnion_finset_le P _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    refine (measureReal_biUnion_finset_le P _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact measureReal_biUnion_finset_le P _ _
  refine hunion.trans (Finset.sum_le_sum fun t ht ↦ ?_)
  have hterm : ∀ j ∈ Finset.univ.erase i, ∀ m ∈ Finset.Icc 1 (t + 1),
      P.real (E t j m) ≤ Real.exp (-c₀ * (Real.log ((t + 1 : ℕ) : ℝ)) ^ 2) := by
    intro j hj m hm; dsimp only [E]; split_ifs with hpig
    · obtain ⟨hx, hexp⟩ := ucb_crossing_exponent_ge hK hσ ν ht₀ hc₁ hft₀ hf_mono hf_log
        hpull_mono hdiv_mono i hq rfl hm0 ht hj hm hpig
      have hj_ne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hm0_pos : 0 < m_0 := by omega
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      refine (measureReal_ucbStoppedDiff_ge_le (ucbFAlgorithm K f) hν hj_ne hm0_pos hm_pos T
        hx).trans ?_
      rw [neg_div, neg_mul]; exact Real.exp_le_exp.mpr (neg_le_neg hexp)
    · rw [measureReal_empty]; exact (Real.exp_pos _).le
  have hcard_j : ((Finset.univ.erase i).card : ℝ) = (K - 1 : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hcard_m : ((Finset.Icc 1 (t + 1)).card : ℝ) = ((t + 1 : ℕ) : ℝ) := by simp
  calc ∑ j ∈ Finset.univ.erase i, ∑ m ∈ Finset.Icc 1 (t + 1), P.real (E t j m)
      ≤ ∑ _ ∈ Finset.univ.erase i, ∑ _ ∈ Finset.Icc 1 (t + 1),
          Real.exp (-c₀ * (Real.log ((t + 1 : ℕ) : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun m hm ↦ hterm j hj m hm
    _ = (K - 1 : ℝ) * ((t + 1 : ℕ) : ℝ) *
          Real.exp (-c₀ * (Real.log ((t + 1 : ℕ) : ℝ)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_j, Finset.sum_const, nsmul_eq_mul, hcard_m,
          mul_assoc]

private lemma inv_add_one_pow_five_le {u : ℝ} (hu : 0 < u) :
    1 / (u + 1) ^ 5 ≤ (1 / u ^ 4 - 1 / (u + 1) ^ 4) / 4 := by
  have hu1 : 0 < u + 1 := by linarith
  rw [div_sub_div _ _ (pow_ne_zero 4 hu.ne') (pow_ne_zero 4 hu1.ne'), div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hident : (1 * (u + 1) ^ 4 - u ^ 4 * 1) * (u + 1) ^ 5 - 1 * (u ^ 4 * (u + 1) ^ 4 * 4) =
      (u + 1) ^ 4 * (10 * u ^ 3 + 10 * u ^ 2 + 5 * u + 1) := by ring
  have hnn : 0 ≤ (u + 1) ^ 4 * (10 * u ^ 3 + 10 * u ^ 2 + 5 * u + 1) := by positivity
  linarith

private lemma mul_exp_neg_mul_sq_log_le {c x : ℝ} (hx : 1 ≤ x) (hlog : 6 ≤ c * Real.log x) :
    x * Real.exp (-c * (Real.log x) ^ 2) ≤ 1 / x ^ 5 := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx; have hlog_nn := Real.log_nonneg hx
  have h1 : -c * (Real.log x) ^ 2 ≤ -((6 : ℕ) : ℝ) * Real.log x := by push_cast; nlinarith
  have h2 : Real.exp (-((6 : ℕ) : ℝ) * Real.log x) = (x ^ 6)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hx_pos]
  calc x * Real.exp (-c * (Real.log x) ^ 2)
      ≤ x * Real.exp (-((6 : ℕ) : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hx_pos.le
    _ = 1 / x ^ 5 := by rw [h2]; field_simp [hx_pos.ne']

private lemma sum_Ico_sub {g : ℕ → ℝ} {m_0 : ℕ} :
    ∀ {T : ℕ}, m_0 ≤ T → ∑ t ∈ Finset.Ico m_0 T, (g t - g (t + 1)) = g m_0 - g T := by
  intro T hle; induction T, hle using Nat.le_induction with
  | base => simp
  | succ s hle ih => rw [Finset.sum_Ico_succ_top hle, ih]; ring

private lemma sum_Ico_sub_inv_pow_four_le (m_0 T : ℕ) :
    ∑ t ∈ Finset.Ico m_0 T, (1 / (t : ℝ) ^ 4 - 1 / ((t + 1 : ℕ) : ℝ) ^ 4) ≤
      1 / (m_0 : ℝ) ^ 4 := by
  by_cases hle : m_0 ≤ T
  · rw [sum_Ico_sub (g := fun t : ℕ ↦ 1 / (t : ℝ) ^ 4) hle]
    linarith [show (0 : ℝ) ≤ 1 / (T : ℝ) ^ 4 by positivity]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity

/-- **Finite-horizon fourth-moment right-tail bound for `UCB-f` arm pull counts**: `P_ν(N_{i, T}
- n_i^T > q) ≤ (K - 1) / (4 q^4)`. -/
theorem ucbF_pullCount_right_tail_le {M σ : ℝ} {K : ℕ} [NeZero K]
    {ν : BanditInstance K} (hν : IsSubgaussianInstance M σ ν) {f : ℕ → ℝ} {t₀ : ℕ}
    (ht₀ : 2 ≤ t₀) {c₁ : ℝ} (hc₁ : 0 < c₁) (hft₀ : 0 < f t₀)
    (hf_mono : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hf_log : ∀ t : ℕ, t₀ ≤ t → c₁ * Real.log (t : ℝ) ≤ f t)
    (hpull_mono : ∀ k : Fin K, ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
      fluidPulls ν f t₁ k ≤ fluidPulls ν f t₂ k)
    (hdiv_mono : ∀ k : Fin K, ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
      fluidPulls ν f t₁ k / f t₁ ≤ fluidPulls ν f t₂ k / f t₂)
    (T : ℕ) (i : Fin K) {q : ℝ}
    (hq : max 2 ((Real.log (T : ℝ) / f T) *
      min (fluidPulls ν f T i) (secondBestFluidPulls ν f T)) ≤ q)
    (hni : max (max (K : ℝ) (t₀ : ℝ))
      (Real.exp (6 / ((min 1 c₁) ^ 2 / (256 * σ ^ 2 * (K : ℝ) ^ 2)))) ≤ fluidPulls ν f T i) :
    (interactionMeasure (ucbFAlgorithm K f) ν T).real
      {h : History K T | fluidPulls ν f T i + q < (pullCount i T h : ℝ)} ≤
    (K - 1 : ℝ) / (4 * q ^ 4) := by
  set c₀ := (min 1 c₁) ^ 2 / (256 * σ ^ 2 * (K : ℝ) ^ 2)
  set m_0 := ⌊fluidPulls ν f T i + q⌋₊
  have hK : 2 ≤ K := hν.two_le_arms; have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK1_nn : (0 : ℝ) ≤ K - 1 := by linarith
  have hσ : 0 < σ := hν.σ_pos
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]; have : 0 < min 1 c₁ := lt_min zero_lt_one hc₁; positivity
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hKt0_ni : max (K : ℝ) (t₀ : ℝ) ≤ fluidPulls ν f T i := (le_max_left _ _).trans hni
  have hK_ni : (K : ℝ) ≤ fluidPulls ν f T i := (le_max_left _ _).trans hKt0_ni
  have hexp_ni : Real.exp (6 / c₀) ≤ fluidPulls ν f T i := (le_max_right _ _).trans hni
  have hm0 : max K t₀ ≤ m_0 := by
    refine Nat.le_floor ?_
    rw [Nat.cast_max]; linarith
  have hm0_gt : fluidPulls ν f T i + q - 1 < (m_0 : ℝ) := Nat.sub_one_lt_floor _
  have hq_m0 : q ≤ (m_0 : ℝ) := by linarith
  refine (ucbF_pullCount_tail_bound_sum hν ht₀ hc₁ hft₀ hf_mono hf_log hpull_mono hdiv_mono T i hq
    hm0).trans ?_
  have hterm : ∀ t ∈ Finset.Ico m_0 T,
      (K - 1 : ℝ) * ((t + 1 : ℕ) : ℝ) * Real.exp (-c₀ * (Real.log ((t + 1 : ℕ) : ℝ)) ^ 2) ≤
        ((K - 1 : ℝ) / 4) * (1 / (t : ℝ) ^ 4 - 1 / ((t + 1 : ℕ) : ℝ) ^ 4) := fun t ht ↦ by
    have ht_ge : m_0 ≤ t := (Finset.mem_Ico.mp ht).1
    have hm0_K : K ≤ m_0 := (le_max_left _ _).trans hm0
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have ht1_ge1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + 1)
    have hexp_le : Real.exp (6 / c₀) ≤ ((t + 1 : ℕ) : ℝ) := by
      have : (m_0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
      push_cast; linarith
    have hlog_ge : 6 ≤ c₀ * Real.log ((t + 1 : ℕ) : ℝ) := by
      rw [← div_le_iff₀' hc₀_pos, ← Real.log_exp (6 / c₀)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hstep1 := mul_exp_neg_mul_sq_log_le ht1_ge1 hlog_ge
    have hstep2 : 1 / ((t + 1 : ℕ) : ℝ) ^ 5 ≤
        (1 / (t : ℝ) ^ 4 - 1 / ((t + 1 : ℕ) : ℝ) ^ 4) / 4 := by
      simpa [Nat.cast_add, Nat.cast_one] using inv_add_one_pow_five_le ht_pos
    calc (K - 1 : ℝ) * ((t + 1 : ℕ) : ℝ) * Real.exp (-c₀ * (Real.log ((t + 1 : ℕ) : ℝ)) ^ 2)
        = (K - 1 : ℝ) *
            (((t + 1 : ℕ) : ℝ) * Real.exp (-c₀ * (Real.log ((t + 1 : ℕ) : ℝ)) ^ 2)) :=
          mul_assoc _ _ _
      _ ≤ (K - 1 : ℝ) * ((1 / (t : ℝ) ^ 4 - 1 / ((t + 1 : ℕ) : ℝ) ^ 4) / 4) :=
          mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hK1_nn
      _ = ((K - 1 : ℝ) / 4) * (1 / (t : ℝ) ^ 4 - 1 / ((t + 1 : ℕ) : ℝ) ^ 4) := by ring
  calc ∑ t ∈ Finset.Ico m_0 T,
        (K - 1 : ℝ) * ((t + 1 : ℕ) : ℝ) * Real.exp (-c₀ * (Real.log ((t + 1 : ℕ) : ℝ)) ^ 2)
      ≤ ∑ t ∈ Finset.Ico m_0 T,
          ((K - 1 : ℝ) / 4) * (1 / (t : ℝ) ^ 4 - 1 / ((t + 1 : ℕ) : ℝ) ^ 4) :=
        Finset.sum_le_sum hterm
    _ = ((K - 1 : ℝ) / 4) *
          ∑ t ∈ Finset.Ico m_0 T, (1 / (t : ℝ) ^ 4 - 1 / ((t + 1 : ℕ) : ℝ) ^ 4) := by
        rw [← Finset.mul_sum]
    _ ≤ ((K - 1 : ℝ) / 4) * (1 / (m_0 : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (sum_Ico_sub_inv_pow_four_le m_0 T) (by positivity)
    _ ≤ ((K - 1 : ℝ) / 4) * (1 / q ^ 4) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hq_m0 4))
          (by positivity)
    _ = (K - 1 : ℝ) / (4 * q ^ 4) := by ring

/-- **Finite-horizon fourth-moment left-tail bound for `UCB-f` arm pull counts**: `P_ν(N_{i, T}
- n_i^T < -q) ≤ (K - 1)^6 / (4 q^4)`. -/
theorem ucbF_pullCount_left_tail_le {M σ : ℝ} {K : ℕ} [NeZero K]
    {ν : BanditInstance K} (hν : IsSubgaussianInstance M σ ν) {f : ℕ → ℝ} {t₀ : ℕ}
    (ht₀ : 2 ≤ t₀) {c₁ : ℝ} (hc₁ : 0 < c₁) (hft₀ : 0 < f t₀)
    (hf_mono : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hf_log : ∀ t : ℕ, t₀ ≤ t → c₁ * Real.log (t : ℝ) ≤ f t)
    (hpull_mono : ∀ k : Fin K, ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
      fluidPulls ν f t₁ k ≤ fluidPulls ν f t₂ k)
    (hdiv_mono : ∀ k : Fin K, ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
      fluidPulls ν f t₁ k / f t₁ ≤ fluidPulls ν f t₂ k / f t₂)
    {T : ℕ} (hT : t₀ ≤ T) (i : Fin K) {q : ℝ}
    (hq : ∀ j ≠ i, max 2 ((Real.log (T : ℝ) / f T) *
      min (fluidPulls ν f T j) (secondBestFluidPulls ν f T)) ≤ q / (K - 1 : ℝ))
    (hni : ∀ j ≠ i, max (max (K : ℝ) (t₀ : ℝ))
      (Real.exp (6 / ((min 1 c₁) ^ 2 / (256 * σ ^ 2 * (K : ℝ) ^ 2)))) ≤ fluidPulls ν f T j) :
    (interactionMeasure (ucbFAlgorithm K f) ν T).real
      {h : History K T | (pullCount i T h : ℝ) < fluidPulls ν f T i - q} ≤
    (K - 1 : ℝ) ^ 6 / (4 * q ^ 4) := by
  set P := interactionMeasure (ucbFAlgorithm K f) ν T
  have hK : 2 ≤ K := hν.two_le_arms; have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK1_pos : (0 : ℝ) < (K - 1 : ℝ) := by linarith
  have hf_T : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT)
  have hcard : ((Finset.univ.erase i).card : ℝ) = (K - 1 : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hsub : {h : History K T | (pullCount i T h : ℝ) < fluidPulls ν f T i - q} ⊆
      ⋃ j ∈ Finset.univ.erase i,
        {h : History K T | fluidPulls ν f T j + q / (K - 1 : ℝ) < (pullCount j T h : ℝ)} := by
    intro h hh; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hsum_le : ∑ j ∈ Finset.univ.erase i, (pullCount j T h : ℝ) ≤
        ∑ j ∈ Finset.univ.erase i, (fluidPulls ν f T j + q / (K - 1 : ℝ)) :=
      Finset.sum_le_sum fun j hj ↦ hnot j hj
    have htot_p : (∑ j ∈ Finset.univ.erase i, (pullCount j T h : ℝ)) +
        (pullCount i T h : ℝ) = (T : ℝ) := by
      have := sum_pullCount T h; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at this
      exact_mod_cast this
    have htot_f : (∑ j ∈ Finset.univ.erase i, fluidPulls ν f T j) +
        fluidPulls ν f T i = (T : ℝ) := by
      have := sum_fluidPulls ν f T (by omega) hf_T
      rwa [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at this
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      mul_div_cancel₀ _ hK1_pos.ne'] at hsum_le
    dsimp only [Set.mem_ofPred_eq] at hh; linarith
  have hq_pos : 0 < q := by
    have hne : (Finset.univ.erase i).Nonempty := by
      rw [Finset.erase_nonempty (Finset.mem_univ i), ← Finset.one_lt_card_iff_nontrivial]
      simp; omega
    obtain ⟨j, hj⟩ := hne
    have h2 : 2 ≤ q / (K - 1 : ℝ) := (le_max_left _ _).trans (hq j (Finset.mem_erase.mp hj).1)
    have := mul_le_mul_of_nonneg_right h2 hK1_pos.le
    rw [div_mul_cancel₀ _ hK1_pos.ne'] at this; linarith
  calc P.real {h : History K T | (pullCount i T h : ℝ) < fluidPulls ν f T i - q}
      ≤ ∑ j ∈ Finset.univ.erase i, P.real
          {h : History K T | fluidPulls ν f T j + q / (K - 1 : ℝ) < (pullCount j T h : ℝ)} :=
        (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le P _ _)
    _ ≤ ∑ _ ∈ Finset.univ.erase i, (K - 1 : ℝ) / (4 * (q / (K - 1 : ℝ)) ^ 4) :=
        Finset.sum_le_sum fun j hj ↦
          ucbF_pullCount_right_tail_le hν ht₀ hc₁ hft₀ hf_mono hf_log hpull_mono hdiv_mono T j
            (hq j (Finset.mem_erase.mp hj).1) (hni j (Finset.mem_erase.mp hj).1)
    _ = (K - 1 : ℝ) ^ 6 / (4 * q ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        field_simp [hK1_pos.ne', hq_pos.ne']

/-- **Uniform fourth-moment right-tail and left-tail deviation bounds under structural fluid
growth**: for any `f` satisfying `HasSubgaussianFluidGrowth M K f`,
there exists a threshold horizon `T_min ≥ 2` such that both tail bounds hold uniformly across all
`ν ∈ SubgaussianClass M σ K`, `T ≥ T_min`, and `i : Fin K`. -/
theorem exists_ucbF_pullCount_tail_bounds_of_fluidGrowth {M σ : ℝ} {K : ℕ} [NeZero K]
    (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : HasSubgaussianFluidGrowth M K f) :
    ∃ T_min : ℕ, 2 ≤ T_min ∧
      ∀ ν ∈ SubgaussianClass M σ K, ∀ T ≥ T_min, ∀ i : Fin K,
        (∀ q : ℝ, (Real.log (T : ℝ) / f T) *
            min (fluidPulls ν f T i) (secondBestFluidPulls ν f T) ≤ q →
          (interactionMeasure (ucbFAlgorithm K f) ν T).real
            {h : History K T | fluidPulls ν f T i + q < (pullCount i T h : ℝ)} ≤
            (K - 1 : ℝ) / (4 * q ^ 4)) ∧
        (∀ q : ℝ, ((K - 1 : ℝ) * Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T ≤ q →
          (interactionMeasure (ucbFAlgorithm K f) ν T).real
            {h : History K T | (pullCount i T h : ℝ) < fluidPulls ν f T i - q} ≤
            (K - 1 : ℝ) ^ 6 / (4 * q ^ 4)) := by
  rw [hasSubgaussianFluidGrowth_def] at hf
  rcases hf with ⟨t₀, ht₀, c₁, hc₁, hft₀, hf_mono, hf_log, hpull_mono, hdiv_mono,
    htend_pull, htend_div, htend_sec⟩
  set c₀ := (min 1 c₁) ^ 2 / (256 * σ ^ 2 * (K : ℝ) ^ 2)
  set B := max (max (K : ℝ) (t₀ : ℝ)) (Real.exp (6 / c₀))
  have hev_pull : ∀ᶠ T : ℕ in atTop, ∀ k ∈ (Finset.univ : Finset (Fin K)),
      B ≤ sInf ((fun ν ↦ fluidPulls ν f T k) '' SubgaussianClass M σ K) :=
    (Filter.eventually_all_finset _).mpr fun k _ ↦ (htend_pull hσ k).eventually_ge_atTop B
  have hev_div : ∀ᶠ T : ℕ in atTop, ∀ k ∈ (Finset.univ : Finset (Fin K)),
      2 ≤ sInf ((fun ν ↦ fluidPulls ν f T k / f T) '' SubgaussianClass M σ K) :=
    (Filter.eventually_all_finset _).mpr fun k _ ↦ (htend_div hσ k).eventually_ge_atTop 2
  have hev_sec : ∀ᶠ T : ℕ in atTop,
      2 ≤ sInf ((fun ν ↦ secondBestFluidPulls ν f T / f T) '' SubgaussianClass M σ K) :=
    (htend_sec hσ).eventually_ge_atTop 2
  have hev_all := ((hev_pull.and hev_div).and hev_sec).and
    (eventually_ge_atTop (max t₀ ⌈Real.exp 1⌉₊))
  obtain ⟨T_min, hT_min⟩ := Filter.eventually_atTop.mp hev_all
  have hT_min_ge : 2 ≤ T_min := by
    have := (hT_min T_min le_rfl).2
    exact ht₀.trans ((le_max_left t₀ ⌈Real.exp 1⌉₊).trans this)
  refine ⟨T_min, hT_min_ge, fun ν hν T hT i ↦ ?_⟩
  obtain ⟨⟨⟨hB_inf, hdiv_inf⟩, hsec_inf⟩, hT_base⟩ := hT_min T hT
  have hT_t0 : t₀ ≤ T := (le_max_left _ _).trans hT_base
  have hT_exp1 : Real.exp 1 ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right t₀ ⌈Real.exp 1⌉₊).trans hT_base)
  have hlogT_ge1 : 1 ≤ Real.log (T : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hT_exp1
  have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT_t0)
  have hpull_B : ∀ k : Fin K, B ≤ fluidPulls ν f T k := fun k ↦
    (hB_inf k (Finset.mem_univ k)).trans
      (csInf_le ⟨0, by rintro _ ⟨ν', _, rfl⟩; exact fluidPulls_nonneg ν' f T k⟩ ⟨ν, hν, rfl⟩)
  have hdiv_ge2 : ∀ k : Fin K, 2 ≤ fluidPulls ν f T k / f T := fun k ↦
    (hdiv_inf k (Finset.mem_univ k)).trans
      (csInf_le ⟨0, by rintro _ ⟨ν', _, rfl⟩; exact div_nonneg (fluidPulls_nonneg ν' f T k) hfT.le⟩
        ⟨ν, hν, rfl⟩)
  have hsec_ge2 : 2 ≤ secondBestFluidPulls ν f T / f T :=
    hsec_inf.trans (csInf_le ⟨0, by
      rintro _ ⟨ν', _, rfl⟩; exact div_nonneg (secondBestFluidPulls_nonneg ν' f T) hfT.le⟩
      ⟨ν, hν, rfl⟩)
  have hthresh_ge2 : ∀ k : Fin K,
      2 ≤ (Real.log (T : ℝ) / f T) * min (fluidPulls ν f T k) (secondBestFluidPulls ν f T) := by
    intro k
    have hmin_ge2 : 2 ≤ min (fluidPulls ν f T k / f T) (secondBestFluidPulls ν f T / f T) :=
      le_min (hdiv_ge2 k) hsec_ge2
    calc (2 : ℝ) = 1 * 2 := by ring
      _ ≤ Real.log (T : ℝ) *
            min (fluidPulls ν f T k / f T) (secondBestFluidPulls ν f T / f T) :=
          mul_le_mul hlogT_ge1 hmin_ge2 (by norm_num) (zero_le_one.trans hlogT_ge1)
      _ = Real.log (T : ℝ) *
            (min (fluidPulls ν f T k) (secondBestFluidPulls ν f T) / f T) := by
          rw [min_div_div_right hfT.le]
      _ = (Real.log (T : ℝ) / f T) *
            min (fluidPulls ν f T k) (secondBestFluidPulls ν f T) := by ring
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · exact ucbF_pullCount_right_tail_le hν ht₀ hc₁ hft₀ hf_mono hf_log
      (hpull_mono hσ ν hν) (hdiv_mono hσ ν hν) T i
      (max_le ((hthresh_ge2 i).trans hq) hq) (hpull_B i)
  · have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hK1_pos : (0 : ℝ) < (K - 1 : ℝ) := by linarith
    have hq_div : (Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T ≤ q / (K - 1 : ℝ) := by
      rw [le_div_iff₀ hK1_pos]
      calc (Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T * (K - 1 : ℝ)
          = ((K - 1 : ℝ) * Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T := by ring
        _ ≤ q := hq
    refine ucbF_pullCount_left_tail_le hν ht₀ hc₁ hft₀ hf_mono hf_log
      (hpull_mono hσ ν hν) (hdiv_mono hσ ν hν) hT_t0 i (fun j _ ↦ ?_) (fun j _ ↦ hpull_B j)
    have hle_sec : (Real.log (T : ℝ) / f T) *
        min (fluidPulls ν f T j) (secondBestFluidPulls ν f T) ≤ q / (K - 1 : ℝ) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (div_nonneg (zero_le_one.trans hlogT_ge1) hfT.le)).trans hq_div
    exact max_le ((hthresh_ge2 j).trans hle_sec) hle_sec

/-- **Uniform fourth-moment right-tail and left-tail deviation bounds for `UCB-f`** under an
admissible exploration function `IsAdmissibleExploration f`. -/
theorem exists_ucbF_pullCount_tail_bounds {M σ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    ∃ T_min : ℕ, 2 ≤ T_min ∧
      ∀ ν ∈ SubgaussianClass M σ K, ∀ T ≥ T_min, ∀ i : Fin K,
        (∀ q : ℝ, (Real.log (T : ℝ) / f T) *
            min (fluidPulls ν f T i) (secondBestFluidPulls ν f T) ≤ q →
          (interactionMeasure (ucbFAlgorithm K f) ν T).real
            {h : History K T | fluidPulls ν f T i + q < (pullCount i T h : ℝ)} ≤
            (K - 1 : ℝ) / (4 * q ^ 4)) ∧
        (∀ q : ℝ, ((K - 1 : ℝ) * Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T ≤ q →
          (interactionMeasure (ucbFAlgorithm K f) ν T).real
            {h : History K T | (pullCount i T h : ℝ) < fluidPulls ν f T i - q} ≤
            (K - 1 : ℝ) ^ 6 / (4 * q ^ 4)) :=
  exists_ucbF_pullCount_tail_bounds_of_fluidGrowth hσ hK (hf.hasSubgaussianFluidGrowth hM hK)

end Papers.arxiv_2602_07472
