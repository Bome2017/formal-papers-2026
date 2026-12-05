module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, V. Arvind
   Rameshwar, "The Asymptotics of Language Model Alignment with Memory", arXiv:2610.01828 (v1),
   https://arxiv.org/abs/2610.01828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01828.KLConstrainedRL

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Large Deviation Principle for Average Reward and Rate-Constrained Duality

Formalization of Section 4 (`LDP for average reward`: Theorem 4.1, Theorem 2.4, and Lemma 4.2)
and Appendices F–G of Haricharan Balasundaram and V. Arvind Rameshwar,
*"The Asymptotics of Language Model Alignment with Memory"* (`arXiv:2610.01828v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Markovian Sanov LDP for empirical pair transitions (`Theorem 4.1`, `thm:markov_ldp`)**:
   `empiricalPairMeasure_hasLDP` and `markovSanovRateMatrix_eq_cases`.
2. **Contraction LDP and properties of the average-reward rate function (`Theorem 2.4`,
   `thm:rate_kl_value`)**: `pairAvgReward`, `avgReward`, `avgRewardRate`,
   `isGoodRateFunction_avgRewardRate`, `hasLDP_avgReward`, `avgRewardRate_eq_sInf_flow`,
   `exists_flow_eq_avgRewardRate`, `avgRewardRate_convex`, and `avgRewardRate_mean_eq_zero`.
3. **Equivalence of KL-constrained reward maximization and rate-sublevel maximization
   (`Lemma 4.2`, `lem:s_t_equality`)**: `optimalFlowReward` (`s_δ`), `ldpRateSublevelMax` (`t_δ`),
   `optimalFlowReward_eq_ldpRateSublevelMax`, and `optimalFlowReward_eq_flowExpectedReward`.

## Source correspondence

* `main_content.tex` (Section 2.3 lines 135–145; Section 4
  lines 336–366) and `appendices_content.tex` (Appendices F–G,
  lines 134–204).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory InformationTheory Set Topology
open TauCeti.Probability
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2610_01828

/-! ### 1. Markovian Sanov LDP for empirical transition frequencies (Theorem 4.1) -/

section EmpiricalTransitionLDP

variable {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [TopologicalSpace Y] [DiscreteTopology Y] [BorelSpace Y]

/-- **Theorem 4.1 (`thm:markov_ldp`, LDP clause)**: for an irreducible stochastic transition
matrix `P` and initial distribution `π`, the empirical pair transition measures
`empiricalPairMeasure ω m` under `markovChainLaw` satisfy an LDP at speed `(m + 1)⁻¹` with good
rate function `markovSanovRateMatrix P hP`. -/
theorem empiricalPairMeasure_hasLDP {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {π : Y → ℝ} (hπ : IsProbDist π) :
    HasLDP atTop (fun m : ℕ ↦ ⟨((m + 1 : ℕ) : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩)
      (fun m : ℕ ↦ (markovChainLaw hπ.toPMF.toMeasure (markovKernelOfMatrix P hP)).map
        (fun ω ↦ empiricalPairMeasure ω m)) (markovSanovRateMatrix P hP) :=
  hasLDP_empiricalPairMeasure_markovChainLaw hP hIrr hπ

omit [Nonempty Y] in
/-- **Theorem 4.1 (`thm:markov_ldp`, piecewise rate formula)**: `markovSanovRateMatrix P hP θ`
equals `markovKLDiv μ p P` when `θ` has stationary flow marginals `(μ, p)`, and `∞` when `θ` is
not shift-invariant; moreover, it is a good rate function. -/
theorem markovSanovRateMatrix_eq_cases {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (θ : ProbabilityMeasure (Y × Y)) :
    IsGoodRateFunction (markovSanovRateMatrix P hP) ∧
      (∀ {μ : Y → ℝ} {p : Matrix Y Y ℝ}, IsProbDist μ → IsStochasticMatrix p →
        IsStationaryMeasure p μ →
        (∀ i j, (θ : Measure (Y × Y)).real {(i, j)} = μ i * p i j) →
        markovSanovRateMatrix P hP θ = markovKLDiv μ p P) ∧
      (¬ IsShiftInvariantPair θ → markovSanovRateMatrix P hP θ = ∞) := by
  refine ⟨?_, ?_, ?_⟩
  · have hfn : markovSanovRateMatrix P hP = markovSanovRate (markovKernelOfMatrix P hP) :=
      funext fun η ↦ markovSanovRateMatrix_def P hP η
    rw [hfn]
    exact isGoodRateFunction_markovSanovRate (markovKernelOfMatrix P hP)
  · intro μ p hμ hp hstat hθ_eq
    have hshift : IsShiftInvariantPair θ := by
      rw [isShiftInvariantPair_iff]
      intro j
      simp only [hθ_eq]
      rw [← Finset.mul_sum]
      simp only [hp.row_sum, mul_one]
      exact congr_fun ((ProbabilityTheory.isStationaryMeasure_iff p μ).mp hstat) j
    exact markovSanovRateMatrix_eq_markovKLDiv P hP hshift hμ hp hθ_eq
  · intro hnot
    rw [markovSanovRateMatrix_def]
    exact markovSanovRate_of_not_isShiftInvariantPair (markovKernelOfMatrix P hP) hnot

end EmpiricalTransitionLDP

/-! ### 2. Average reward functional, contraction LDP, and rate function (Theorem 2.4) -/

section AverageRewardRate

variable {Y : Type*} [Fintype Y]

/-- Linear average reward `∑ i j, θ {(i, j)} * r i j` associated with a pair probability measure
`θ : ProbabilityMeasure (Y × Y)` (Eq. `eqn:S_m_continuous_defn`). -/
@[expose] noncomputable def pairAvgReward [MeasurableSpace Y]
    (r : Matrix Y Y ℝ) (θ : ProbabilityMeasure (Y × Y)) : ℝ :=
  ∑ i : Y, ∑ j : Y, (θ : Measure (Y × Y)).real {(i, j)} * r i j

/-- Definitional expansion of `pairAvgReward`. -/
theorem pairAvgReward_def [MeasurableSpace Y]
    (r : Matrix Y Y ℝ) (θ : ProbabilityMeasure (Y × Y)) :
    pairAvgReward r θ = ∑ i : Y, ∑ j : Y, (θ : Measure (Y × Y)).real {(i, j)} * r i j := rfl

/-- Evaluation of `pairAvgReward r` on `stationaryPairMeasure P hP hIrr`. -/
theorem pairAvgReward_stationaryPairMeasure [Nonempty Y] [DecidableEq Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (r : Matrix Y Y ℝ) :
    pairAvgReward r (stationaryPairMeasure P hP hIrr) =
      flowExpectedReward r (hIrr.isUnichain hP).stationary P := by
  rw [pairAvgReward_def, flowExpectedReward_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityMeasure.measureReal_eq_coe_coeFn, stationaryPairMeasure_real_singleton]

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  refine Finset.induction_on Finset.univ continuous_const fun i s hi ih ↦ ?_
  simp_rw [Finset.sum_insert hi]
  exact (hf i).add ih

/-- Continuity of `pairAvgReward r` on `ProbabilityMeasure (Y × Y)` endowed with the weak
topology (used for the contraction principle in Theorem `thm:rate_kl_value`). -/
theorem continuous_pairAvgReward [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (r : Matrix Y Y ℝ) :
    Continuous (pairAvgReward r) := by
  unfold pairAvgReward
  refine continuous_sum_univ _ fun i ↦ continuous_sum_univ _ fun j ↦ ?_
  exact (continuous_measureReal_singleton (i, j)).mul continuous_const

/-- Empirical average reward `S_m(y^{m+1}) = (1 / m) * r(y^{m+1})` over `m` transitions
(Section 2.3, line 135). -/
@[expose] noncomputable def avgReward (r : Matrix Y Y ℝ) (m : ℕ) (y : Fin (m + 1) → Y) : ℝ :=
  decomposedReward r m y / (m : ℝ)

omit [Fintype Y] in
/-- Definitional expansion of `avgReward`. -/
theorem avgReward_def (r : Matrix Y Y ℝ) (m : ℕ) (y : Fin (m + 1) → Y) :
    avgReward r m y = decomposedReward r m y / (m : ℝ) := rfl

/-- Identification of `avgReward r (m + 1) y` with `pairAvgReward r (seqEmpiricalPairMeasure y)`
(Eq. `eqn:S_m_continuous_defn`). -/
theorem avgReward_succ_eq_pairAvgReward [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r : Matrix Y Y ℝ) (m : ℕ) (y : Fin (m + 2) → Y) :
    avgReward r (m + 1) y = pairAvgReward r (seqEmpiricalPairMeasure y) := by
  rw [avgReward_def, pairAvgReward_def, decomposedReward_eq_sum_seqEmpiricalPairMeasure]
  push_cast
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ hm

/-- Uniform lower and upper bounds on `avgReward r (m + 1) y`. -/
theorem avgReward_succ_mem_Icc [Nonempty Y] (r : Matrix Y Y ℝ) (m : ℕ) (y : Fin (m + 2) → Y) :
    avgReward r (m + 1) y ∈ Set.Icc
      (Finset.univ.inf' Finset.univ_nonempty (fun ab : Y × Y ↦ r ab.1 ab.2))
      (Finset.univ.sup' Finset.univ_nonempty (fun ab : Y × Y ↦ r ab.1 ab.2)) := by
  let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun ab : Y × Y ↦ r ab.1 ab.2)
  let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun ab : Y × Y ↦ r ab.1 ab.2)
  have hsum_lo : ((m + 1 : ℕ) : ℝ) * rMin ≤ decomposedReward r (m + 1) y := by
    rw [decomposedReward_def]
    calc ((m + 1 : ℕ) : ℝ) * rMin
        = ∑ _i : Fin (m + 1), rMin := by simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin (m + 1), r (y i.castSucc) (y i.succ) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.inf'_le (fun ab : Y × Y ↦ r ab.1 ab.2)
              (Finset.mem_univ (y i.castSucc, y i.succ))
  have hsum_hi : decomposedReward r (m + 1) y ≤ ((m + 1 : ℕ) : ℝ) * rMax := by
    rw [decomposedReward_def]
    calc ∑ i : Fin (m + 1), r (y i.castSucc) (y i.succ)
        ≤ ∑ _i : Fin (m + 1), rMax :=
          Finset.sum_le_sum fun i _ ↦
            Finset.le_sup' (fun ab : Y × Y ↦ r ab.1 ab.2)
              (Finset.mem_univ (y i.castSucc, y i.succ))
      _ = ((m + 1 : ℕ) : ℝ) * rMax := by simp [nsmul_eq_mul]
  rw [Set.mem_Icc]
  change rMin ≤ avgReward r (m + 1) y ∧ avgReward r (m + 1) y ≤ rMax
  rw [avgReward_def]
  push_cast at hsum_lo hsum_hi ⊢
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact ⟨(le_div_iff₀ hm_pos).mpr (by linarith), (div_le_iff₀ hm_pos).mpr (by linarith)⟩

/-- Contracted LDP rate function
`J̃(s) = inf { markovSanovRateMatrix P hP θ | pairAvgReward r θ = s }`
for the empirical average reward `S_m` (Theorem `thm:rate_kl_value`). -/
@[expose] noncomputable def avgRewardRate [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Matrix Y Y ℝ) (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ) (s : ℝ) : ℝ≥0∞ :=
  contractedRate (pairAvgReward r) (markovSanovRateMatrix P hP) s

/-- Definitional expansion of `avgRewardRate`. -/
theorem avgRewardRate_def [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Matrix Y Y ℝ) (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ) (s : ℝ) :
    avgRewardRate P hP r s =
      contractedRate (pairAvgReward r) (markovSanovRateMatrix P hP) s := rfl

/-- **Theorem 2.4 (`thm:rate_kl_value`, goodness clause)**: `avgRewardRate P hP r` is a good
rate function on `ℝ` (Dembo–Zeitouni Theorem 4.2.1). -/
theorem isGoodRateFunction_avgRewardRate [DecidableEq Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ) :
    IsGoodRateFunction (avgRewardRate P hP r) := by
  have hfn1 : avgRewardRate P hP r =
      contractedRate (pairAvgReward r) (markovSanovRateMatrix P hP) :=
    funext fun s ↦ avgRewardRate_def P hP r s
  have hfn2 : markovSanovRateMatrix P hP = markovSanovRate (markovKernelOfMatrix P hP) :=
    funext fun θ ↦ markovSanovRateMatrix_def P hP θ
  rw [hfn1, hfn2]
  exact (isGoodRateFunction_markovSanovRate (markovKernelOfMatrix P hP)).contractedRate
    (continuous_pairAvgReward r)

/-- Law bridge identifying the distribution of `avgReward r (m + 1)` under `markovSeqDist` with
the pushforward of `empiricalPairMeasure · m` under `pairAvgReward r`. -/
theorem map_markovSeqDist_avgReward_eq [DecidableEq Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (r : Matrix Y Y ℝ) (m : ℕ) :
    ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure).map (avgReward r (m + 1)) =
      ((markovChainLaw hπ.toPMF.toMeasure (markovKernelOfMatrix P hP)).map
        (fun ω ↦ empiricalPairMeasure ω m)).map (pairAvgReward r) := by
  have hprefix : ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure) =
      (markovChainLaw hπ.toPMF.toMeasure (markovKernelOfMatrix P hP)).map
        (fun ω (i : Fin (m + 2)) ↦ ω i.1) := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      IsProbDist.toPMF_apply, markovSeqDist_eq_markovChainLaw hπ hP (m + 1) y]
  have hmeas_pref : Measurable (fun ω : ℕ → Y ↦ fun i : Fin (m + 2) ↦ ω i.1) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmeas_avg : Measurable (avgReward r (m + 1)) := Measurable.of_discrete
  have hmeas_pair : Measurable (pairAvgReward r) := (continuous_pairAvgReward r).measurable
  rw [hprefix, Measure.map_map hmeas_avg hmeas_pref,
    Measure.map_map hmeas_pair (measurable_empiricalPairMeasure m)]
  congr 1
  ext ω
  simp only [Function.comp_apply, empiricalPairMeasure_eq_seqEmpiricalPairMeasure,
    avgReward_succ_eq_pairAvgReward]

/-- **Theorem 2.4 (`thm:rate_kl_value`, LDP clause)**: the empirical average reward
`avgReward r (m + 1)` under `markovSeqDist π P (m + 1)` satisfies an LDP at speed `(m + 1)⁻¹`
with good rate function `avgRewardRate P hP r`. -/
theorem hasLDP_avgReward [Nonempty Y] [DecidableEq Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (r : Matrix Y Y ℝ) :
    HasLDP atTop (fun m : ℕ ↦ ⟨((m + 1 : ℕ) : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩)
      (fun m : ℕ ↦ ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure).map
        (avgReward r (m + 1))) (avgRewardRate P hP r) := by
  have hgood : IsGoodRateFunction (markovSanovRateMatrix P hP) := by
    have hfn : markovSanovRateMatrix P hP = markovSanovRate (markovKernelOfMatrix P hP) :=
      funext fun θ ↦ markovSanovRateMatrix_def P hP θ
    rw [hfn]
    exact isGoodRateFunction_markovSanovRate (markovKernelOfMatrix P hP)
  have hldp := (empiricalPairMeasure_hasLDP hP hIrr hπ).map hgood (continuous_pairAvgReward r)
  have hrate_fn : contractedRate (pairAvgReward r) (markovSanovRateMatrix P hP) =
      avgRewardRate P hP r := funext fun s ↦ (avgRewardRate_def P hP r s).symm
  rw [hrate_fn] at hldp
  refine ⟨hldp.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · simpa only [map_markovSeqDist_avgReward_eq hπ hP r] using hldp.lower_bound G hG
  · simpa only [map_markovSeqDist_avgReward_eq hπ hP r] using hldp.upper_bound F hF

/-- **Theorem 2.4 (`thm:rate_kl_value`, variational flow representation)**: `avgRewardRate P hP r s`
equals the infimum of `markovKLDiv μ p P` over all stationary flow pairs `(μ, p)` achieving
expected reward `flowExpectedReward r μ p = s`. -/
theorem avgRewardRate_eq_sInf_flow [DecidableEq Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ) (s : ℝ) :
    avgRewardRate P hP r s =
      sInf {v : ℝ≥0∞ | ∃ (μ : Y → ℝ) (p : Matrix Y Y ℝ),
        IsProbDist μ ∧ IsStochasticMatrix p ∧ IsStationaryMeasure p μ ∧
        flowExpectedReward r μ p = s ∧ markovKLDiv μ p P = v} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro v ⟨μ, p, hμ, hp, hstat, hrew, rfl⟩
    let θ : ProbabilityMeasure (Y × Y) :=
      ⟨markovPairMeasure μ p, isProbabilityMeasure_markovPairMeasure hμ hp⟩
    have hθ_sing : ∀ i j, (θ : Measure (Y × Y)).real {(i, j)} = μ i * p i j := fun i j ↦ by
      rw [ProbabilityMeasure.coe_mk, measureReal_def, markovPairMeasure_singleton,
        ENNReal.toReal_ofReal (mul_nonneg (hμ.nonneg i) (hp.nonneg i j))]
    have hshift : IsShiftInvariantPair θ := by
      rw [isShiftInvariantPair_iff]
      intro j
      simp only [hθ_sing]
      rw [← Finset.mul_sum]
      simp only [hp.row_sum, mul_one]
      exact congr_fun ((ProbabilityTheory.isStationaryMeasure_iff p μ).mp hstat) j
    have hpair_rew : pairAvgReward r θ = s := by
      rw [pairAvgReward_def, ← hrew, flowExpectedReward_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hθ_sing]
    calc avgRewardRate P hP r s
        ≤ markovSanovRateMatrix P hP θ := by
          rw [avgRewardRate_def, ← hpair_rew]
          exact contractedRate_le
      _ = markovKLDiv μ p P :=
          markovSanovRateMatrix_eq_markovKLDiv P hP hshift hμ hp hθ_sing
  · rw [avgRewardRate_def, le_contractedRate_iff]
    intro θ hθ_rew
    by_cases hshift : IsShiftInvariantPair θ
    · obtain ⟨μ, p, hμ, hp, hstat, hθ_sing⟩ :=
        exists_stationary_of_isShiftInvariantPair P hP hshift
      have hrate := markovSanovRateMatrix_eq_markovKLDiv P hP hshift hμ hp hθ_sing
      have hrew : flowExpectedReward r μ p = s := by
        rw [← hθ_rew, pairAvgReward_def, flowExpectedReward_def]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hθ_sing]
      rw [hrate]
      exact sInf_le ⟨μ, p, hμ, hp, hstat, hrew, rfl⟩
    · have htop : markovSanovRateMatrix P hP θ = ∞ := by
        rw [markovSanovRateMatrix_def]
        exact markovSanovRate_of_not_isShiftInvariantPair (markovKernelOfMatrix P hP) hshift
      rw [htop]
      exact le_top

/-- Attainment of `avgRewardRate P hP r s` by a stationary flow pair `(μ, p)` whenever
`avgRewardRate P hP r s ≠ ∞`. -/
theorem exists_flow_eq_avgRewardRate [DecidableEq Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ) {s : ℝ}
    (hs : avgRewardRate P hP r s ≠ ∞) :
    ∃ (μ : Y → ℝ) (p : Matrix Y Y ℝ),
      IsProbDist μ ∧ IsStochasticMatrix p ∧ IsStationaryMeasure p μ ∧
      flowExpectedReward r μ p = s ∧ markovKLDiv μ p P = avgRewardRate P hP r s := by
  have hgood : IsGoodRateFunction (markovSanovRateMatrix P hP) := by
    have hfn : markovSanovRateMatrix P hP = markovSanovRate (markovKernelOfMatrix P hP) :=
      funext fun θ ↦ markovSanovRateMatrix_def P hP θ
    rw [hfn]
    exact isGoodRateFunction_markovSanovRate (markovKernelOfMatrix P hP)
  obtain ⟨θ, hθ_rew, hθ_rate⟩ := hgood.exists_eq_contractedRate (continuous_pairAvgReward r) hs
  have hshift : IsShiftInvariantPair θ := by
    by_contra hnot
    have htop : markovSanovRateMatrix P hP θ = ∞ := by
      rw [markovSanovRateMatrix_def]
      exact markovSanovRate_of_not_isShiftInvariantPair (markovKernelOfMatrix P hP) hnot
    exact hs (hθ_rate.symm.trans htop)
  obtain ⟨μ, p, hμ, hp, hstat, hθ_sing⟩ :=
    exists_stationary_of_isShiftInvariantPair P hP hshift
  refine ⟨μ, p, hμ, hp, hstat, ?_, ?_⟩
  · rw [← hθ_rew, pairAvgReward_def, flowExpectedReward_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hθ_sing]
  · rw [← markovSanovRateMatrix_eq_markovKLDiv P hP hshift hμ hp hθ_sing, hθ_rate,
      ← avgRewardRate_def]

/-- Sublevel membership characterization for `avgRewardRate P hP r` at finite budget `δ ≥ 0`
(Appendix G, Eq. `eqn:s_t_equality`). -/
theorem avgRewardRate_le_ofReal_iff [DecidableEq Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ) (s δ : ℝ) :
    avgRewardRate P hP r s ≤ ENNReal.ofReal δ ↔
      ∃ (μ : Y → ℝ) (p : Matrix Y Y ℝ),
        IsProbDist μ ∧ IsStochasticMatrix p ∧ IsStationaryMeasure p μ ∧
        markovKLDiv μ p P ≤ ENNReal.ofReal δ ∧ flowExpectedReward r μ p = s := by
  constructor
  · intro hle
    have hs_ne : avgRewardRate P hP r s ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    obtain ⟨μ, p, hμ, hp, hstat, hrew, hkl⟩ := exists_flow_eq_avgRewardRate hP r hs_ne
    refine ⟨μ, p, hμ, hp, hstat, hkl.le.trans hle, hrew⟩
  · rintro ⟨μ, p, hμ, hp, hstat, hkl, hrew⟩
    rw [avgRewardRate_eq_sInf_flow]
    have hmem : markovKLDiv μ p P ∈ {v : ℝ≥0∞ | ∃ (μ' : Y → ℝ) (p' : Matrix Y Y ℝ),
        IsProbDist μ' ∧ IsStochasticMatrix p' ∧ IsStationaryMeasure p' μ' ∧
        flowExpectedReward r μ' p' = s ∧ markovKLDiv μ' p' P = v} :=
      ⟨μ, p, hμ, hp, hstat, hrew, rfl⟩
    exact (sInf_le hmem).trans hkl

/-- Vanishing of `avgRewardRate P hP r` at the unaligned stationary expected reward
`s₀ = flowExpectedReward r π_P P` (Appendix G, line 239). -/
theorem avgRewardRate_mean_eq_zero [Nonempty Y] [DecidableEq Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (r : Matrix Y Y ℝ) :
    avgRewardRate P hP r (flowExpectedReward r (hIrr.isUnichain hP).stationary P) = 0 := by
  refine le_antisymm ?_ bot_le
  calc avgRewardRate P hP r (flowExpectedReward r (hIrr.isUnichain hP).stationary P)
      = avgRewardRate P hP r (pairAvgReward r (stationaryPairMeasure P hP hIrr)) := by
        rw [pairAvgReward_stationaryPairMeasure]
    _ ≤ markovSanovRateMatrix P hP (stationaryPairMeasure P hP hIrr) := contractedRate_le
    _ = 0 := (markovSanovRateMatrix_eq_zero_iff P hP hIrr _).mpr rfl

/-- Convexity of `avgRewardRate P hP r` on its effective domain (Appendix G, Eq. (244)). -/
theorem avgRewardRate_convex [DecidableEq Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ)
    {s₁ s₂ : ℝ} (hs₁ : avgRewardRate P hP r s₁ ≠ ∞) (hs₂ : avgRewardRate P hP r s₂ ≠ ∞)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    avgRewardRate P hP r (a * s₁ + b * s₂) ≤
      ENNReal.ofReal a * avgRewardRate P hP r s₁ + ENNReal.ofReal b * avgRewardRate P hP r s₂ := by
  have hgood : IsGoodRateFunction (markovSanovRateMatrix P hP) := by
    have hfn : markovSanovRateMatrix P hP = markovSanovRate (markovKernelOfMatrix P hP) :=
      funext fun θ ↦ markovSanovRateMatrix_def P hP θ
    rw [hfn]
    exact isGoodRateFunction_markovSanovRate (markovKernelOfMatrix P hP)
  obtain ⟨θ₁, hθ₁_rew, hθ₁_rate⟩ := hgood.exists_eq_contractedRate (continuous_pairAvgReward r) hs₁
  obtain ⟨θ₂, hθ₂_rew, hθ₂_rate⟩ := hgood.exists_eq_contractedRate (continuous_pairAvgReward r) hs₂
  let μ_mix : Measure (Y × Y) :=
    ENNReal.ofReal a • (θ₁ : Measure (Y × Y)) + ENNReal.ofReal b • (θ₂ : Measure (Y × Y))
  have hmix_prob : IsProbabilityMeasure μ_mix := by
    refine ⟨?_⟩
    simp [μ_mix, add_apply, smul_apply, smul_eq_mul, ← ENNReal.ofReal_add ha hb, hab]
  let θ : ProbabilityMeasure (Y × Y) := ⟨μ_mix, hmix_prob⟩
  have hθ_sing : ∀ i j : Y,
      (θ : Measure (Y × Y)).real {(i, j)} =
        a * (θ₁ : Measure (Y × Y)).real {(i, j)} + b * (θ₂ : Measure (Y × Y)).real {(i, j)} := by
    intro i j
    simp only [θ, ProbabilityMeasure.coe_mk, μ_mix, measureReal_def, add_apply,
      smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  have hθ_rew : pairAvgReward r θ = a * s₁ + b * s₂ := by
    rw [pairAvgReward_def, ← hθ₁_rew, ← hθ₂_rew, pairAvgReward_def, pairAvgReward_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hθ_sing]; ring
  calc avgRewardRate P hP r (a * s₁ + b * s₂)
      = avgRewardRate P hP r (pairAvgReward r θ) := by rw [hθ_rew]
    _ ≤ markovSanovRateMatrix P hP θ := contractedRate_le
    _ ≤ ENNReal.ofReal a * markovSanovRateMatrix P hP θ₁ +
          ENNReal.ofReal b * markovSanovRateMatrix P hP θ₂ := by
        rw [markovSanovRateMatrix_def, markovSanovRateMatrix_def, markovSanovRateMatrix_def]
        exact convex_markovSanovRate (markovKernelOfMatrix P hP) ha hb hab hθ_sing
    _ = ENNReal.ofReal a * avgRewardRate P hP r s₁ +
          ENNReal.ofReal b * avgRewardRate P hP r s₂ := by
        rw [hθ₁_rate, hθ₂_rate, ← avgRewardRate_def, ← avgRewardRate_def]

end AverageRewardRate

/-! ### 3. Duality between KL-constrained flow optimum `s_δ` and rate sublevel `t_δ` (Lemma 4.2) -/

section FlowRateDuality

variable {Y : Type*} [Fintype Y]

/-- Optimal stationary flow reward `s_δ` under edge-KL budget `δ`
(Eq. `eqn:optimization_problem_with_flow`). -/
@[expose] noncomputable def optimalFlowReward [MeasurableSpace Y]
    (P r : Matrix Y Y ℝ) (δ : ℝ) : ℝ :=
  sSup {s : ℝ | ∃ (μ : Y → ℝ) (p : Matrix Y Y ℝ),
    IsProbDist μ ∧ IsStochasticMatrix p ∧ IsStationaryMeasure p μ ∧
    markovKLDiv μ p P ≤ ENNReal.ofReal δ ∧ flowExpectedReward r μ p = s}

/-- Definitional expansion of `optimalFlowReward`. -/
theorem optimalFlowReward_def [MeasurableSpace Y]
    (P r : Matrix Y Y ℝ) (δ : ℝ) :
    optimalFlowReward P r δ =
      sSup {s : ℝ | ∃ (μ : Y → ℝ) (p : Matrix Y Y ℝ),
        IsProbDist μ ∧ IsStochasticMatrix p ∧ IsStationaryMeasure p μ ∧
        markovKLDiv μ p P ≤ ENNReal.ofReal δ ∧ flowExpectedReward r μ p = s} := rfl

/-- Maximum average reward `t_δ = sup { s | J̃(s) ≤ δ }` whose LDP rate does not exceed `δ`
(Section 4, line 359). -/
@[expose] noncomputable def ldpRateSublevelMax [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Matrix Y Y ℝ) (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ) (δ : ℝ) : ℝ :=
  sSup {s : ℝ | avgRewardRate P hP r s ≤ ENNReal.ofReal δ}

/-- Definitional expansion of `ldpRateSublevelMax`. -/
theorem ldpRateSublevelMax_def [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Matrix Y Y ℝ) (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ) (δ : ℝ) :
    ldpRateSublevelMax P hP r δ =
      sSup {s : ℝ | avgRewardRate P hP r s ≤ ENNReal.ofReal δ} := rfl

/-- **Lemma 4.2 (`lem:s_t_equality`, Appendix G)**: the optimal flow-constrained reward `s_δ`
equals the LDP rate-sublevel maximum `t_δ`. -/
theorem optimalFlowReward_eq_ldpRateSublevelMax [DecidableEq Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ) (δ : ℝ) :
    optimalFlowReward P r δ = ldpRateSublevelMax P hP r δ := by
  rw [optimalFlowReward_def, ldpRateSublevelMax_def]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  exact (avgRewardRate_le_ofReal_iff hP r s δ).symm

/-- Upper bound on the feasible flow reward set for `optimalFlowReward`. -/
theorem bddAbove_flowRewardSet [Nonempty Y] [MeasurableSpace Y]
    (P r : Matrix Y Y ℝ) (δ : ℝ) :
    BddAbove {s : ℝ | ∃ (μ : Y → ℝ) (p : Matrix Y Y ℝ),
      IsProbDist μ ∧ IsStochasticMatrix p ∧ IsStationaryMeasure p μ ∧
      markovKLDiv μ p P ≤ ENNReal.ofReal δ ∧ flowExpectedReward r μ p = s} := by
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun ab : Y × Y ↦ r ab.1 ab.2), ?_⟩
  rintro s ⟨μ, p, hμ, hp, _, _, rfl⟩
  let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun ab : Y × Y ↦ r ab.1 ab.2)
  rw [flowExpectedReward_def]
  calc ∑ a : Y, ∑ b : Y, μ a * p a b * r a b
      ≤ ∑ a : Y, ∑ b : Y, μ a * p a b * rMax :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun ab : Y × Y ↦ r ab.1 ab.2) (Finset.mem_univ (a, b)))
            (mul_nonneg (hμ.nonneg a) (hp.nonneg a b))
    _ = rMax := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hp.row_sum, mul_one, hμ.sum_eq_one, one_mul]

/-- Identification of `optimalFlowReward P r δ` with the tilted stationary expected reward
`flowExpectedReward r μ_β p_β` whenever `β ≥ 0` solves `markovEdgeKL p_β P μ_β = δ`
(Theorem 3.2 + Lemma 4.2). -/
theorem optimalFlowReward_eq_flowExpectedReward [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (r : Matrix Y Y ℝ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ_nn : 0 ≤ δ)
    (hδ : markovEdgeKL (stationaryTiltedMatrix P r β) P (stationaryTiltedDist P r β) = δ) :
    optimalFlowReward P r δ =
      flowExpectedReward r (stationaryTiltedDist P r β) (stationaryTiltedMatrix P r β) := by
  set p := stationaryTiltedMatrix P r β
  set μ := stationaryTiltedDist P r β
  have hμ_prob : IsProbDist μ := isProbDist_stationaryTiltedDist hIrr r β
  have hp_stoch : IsStochasticMatrix p := isStochasticMatrix_stationaryTiltedMatrix hIrr r β
  have hstat : IsStationaryMeasure p μ := isStationaryMeasure_stationaryTiltedDist hIrr r β
  have hsupp : ∀ a b : Y, P a b = 0 → μ a * p a b = 0 := fun a b hP0 ↦ by
    have hp0 : p a b = 0 := by
      dsimp only [p]
      rw [stationaryTiltedMatrix_apply, tiltedTransitionMatrix_apply, hP0]; simp
    rw [hp0, mul_zero]
  have hkl_eq : markovKLDiv μ p P = ENNReal.ofReal δ := by
    rw [markovKLDiv_eq_ofReal_sum hμ_prob hp_stoch hP hsupp, ← markovEdgeKL_def, hδ]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨flowExpectedReward r μ p, ⟨μ, p, hμ_prob, hp_stoch, hstat, hkl_eq.le, rfl⟩⟩ ?_
    rintro s ⟨μ', p', hμ', hp', hstat', hkl', rfl⟩
    have hsupp' : ∀ a b : Y, P a b = 0 → μ' a * p' a b = 0 := by
      intro a b hP0
      by_contra hne
      have hpos : 0 < μ' a * p' a b :=
        lt_of_le_of_ne (mul_nonneg (hμ'.nonneg a) (hp'.nonneg a b)) (Ne.symm hne)
      have htop : markovKLDiv μ' p' P = ∞ :=
        markovKLDiv_eq_top_of_pos_of_nonpos (le_of_eq hP0) (hμ'.nonneg a) hpos
      rw [htop] at hkl'
      exact ENNReal.ofReal_ne_top (top_unique hkl')
    have hkl'_real : markovEdgeKL p' P μ' ≤ δ := by
      rw [markovKLDiv_eq_ofReal_sum hμ' hp' hP hsupp', ← markovEdgeKL_def] at hkl'
      exact (ENNReal.ofReal_le_ofReal_iff hδ_nn).mp hkl'
    exact stationaryTilted_isOptimal_flow_of_eq_delta hIrr r hβ hδ hμ' hp' hstat' hsupp' hkl'_real
  · exact le_csSup (bddAbove_flowRewardSet P r δ)
      ⟨μ, p, hμ_prob, hp_stoch, hstat, hkl_eq.le, rfl⟩

end FlowRateDuality

end Papers.arxiv_2610_01828
