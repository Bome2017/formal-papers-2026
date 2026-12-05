module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles",
   arXiv:2607.22211v1, https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22211.Baseline
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Objective Fitness via the Hypervolume Indicator and Pareto Rank

Formalization of Section 3.3 (`\S 3.3`, lines 798–928) of Konstantin Fackeldey and Christof
Schütte, *Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles*
(`arXiv:2607.22211v1`), proved under standard Lean axioms.

## Main declarations

- **Hypervolume indicator & monotonicity**: `hvBox`, `hvRegion`, `hypervolume`, `popHypervolume`,
  `optimalHypervolume`, `optimalPopHypervolume`, `measurableSet_hvRegion`,
  `volume_hvRegion_ne_top`, `hypervolume_nonneg`, `hypervolume_empty`, `hypervolume_singleton`,
  `hypervolume_mono`, `hypervolume_lt_insert_of_not_dominated`,
  `popHypervolume_le_optimalPopHypervolume`, `exists_eq_optimalPopHypervolume`,
  `optimalPopHypervolume_le_optimalHypervolume`,
  `optimalPopHypervolume_eq_optimalHypervolume_of_card_le`,
  `optimalPopHypervolume_eq_optimalHypervolume_of_dominating`.
- **Hypervolume elitism**: `IsHVTopN`, `defaultHVTopN`, `isHVTopN_defaultHVTopN`,
  `popHypervolume_le_of_isHVTopN`, `ae_popHypervolume_mono_adaptivePathLaw`,
  `ae_popHypervolume_mono_staticChainLaw`.
- **Counterexamples to literal `\label{thm:hv-htb}`**: `hvUnionEscapeSet`, `hvGlobalTargetSet`,
  `exists_counterexample_hv_target_empty`,
  `exists_counterexample_hv_union_gain_without_replacement_gain`.
- **Repaired convergence, layered hitting time, and memory hierarchy**: `IsHVGapPartition`,
  `hvTargetSet`, `hvTargetSet_optimalPopHypervolume_nonempty`, `hvBandLevel`, `hvBandLevel_le`,
  `hvBandLevel_mono_of_le`, `succ_le_hvBandLevel_iff`, `hvBandLevel_eq_iff_mem_hvTargetSet`,
  `hvActiveBands`, `hvActiveBands_subset_filter`, `hvHittingTime`, `hvLevelSojourn`,
  `hvReplacementEscapeSet`, `hvBandLevel_ge_succ_of_isHVTopN`, `hvFullSingleEscapeProb`,
  `hvFullBatchEscapeProb`, `le_hvFullSingleEscapeProb_of_uniformFloor`,
  `stepPMF_toMeasure_hvBandLevel_ge_succ`, `hv_conv_and_htb`, `hvWindowOfHistory`,
  `hvWindowPathLaw`, `hvWindowSingleEscapeProb`, `hvWindowBatchEscapeProb`,
  `hv_conv_and_htb_window`, `HasHVMonotoneLearning`, `hvWindowSingleEscapeProb_mono`,
  `hvWindowBatchEscapeProb_mono`, `hvWindow_htb_sum_anti`,
  `hvWindow_htb_sum_anti_of_uniformFloor`.
- **Pareto-rank variant**: `StrictParetoDom`, `wellFounded_strictParetoDom`, `paretoRank`,
  `paretoRank_eq_zero_iff`, `paretoRank_lt_of_strictParetoDom`, `exists_paretoRank_eq_zero`,
  `paretoRankFitness`, `optimalFitness_paretoRankFitness`, `targetSet_paretoRankFitness_zero`,
  `paretoRank_conv_adaptive`, `paretoRank_htb_pool_dependent`.

## Source correspondence

`paper-FINAL-for-SubmissionArxiv.tex` (`\S 3.3`, ll. 798–928):
`\label{def:hv}`, memory-dependence transfer (ll. 902–918), and Pareto-rank remark
(ll. 920–927).

## Formalization Notes

Two statement discrepancies in `\label{thm:hv-htb}` (ll. 848–900):
1. For $|\mathcal{X}| > N$, $\mathcal{H}^* = \mathcal{H}(\mathcal{X})$ can exceed
   $\max_{P \in \Omega_N} \mathcal{H}(P)$, leaving
   $\mathcal{N}_\varepsilon^{\mathrm{HV}} = \{P \in \Omega_N : \mathcal{H}(P) \ge \mathcal{H}^* -
   \varepsilon\}$ empty even under strict reference dominance, uniform positivity, and union-band
   attainability (`exists_counterexample_hv_target_empty`).
2. Even when $\max_{P \in \Omega_N} \mathcal{H}(P) = \mathcal{H}^*$, a single proposal $y$
   raising $\mathcal{H}(P \cup \{y\})$ need not raise $\max_{Q \in \Omega_N,\, Q \subseteq
   P \cup \{y\}} \mathcal{H}(Q)$ under size-$N$ hypervolume elitism
   (`exists_counterexample_hv_union_gain_without_replacement_gain`). Formulating band attainability
   via size-$N$ replacement (`hvReplacementEscapeSet`) relative to an attainable target threshold
   repairs the theorem and its memory-hierarchy corollaries (`hv_conv_and_htb`).
-/

public section

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2607_22211

/-! ### 1. Hypervolume indicator and monotonicity -/

section HypervolumeDefs
variable {X : Type*} {d N : ℕ}

/-- Dominated hyperrectangle $[r, \Phi(x)] \subseteq \mathbb{R}^d$. -/
def hvBox (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (x : X) : Set (Fin d → ℝ) := Set.Icc r (Φ x)
lemma hvBox_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) :
    hvBox r Φ = fun x ↦ Set.Icc r (Φ x) := (rfl)
@[simp] lemma hvBox_apply (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (x : X) :
    hvBox r Φ x = Set.Icc r (Φ x) := (rfl)
/-- Dominated objective-space region $\bigcup_{x \in S} [r, \Phi(x)] \subseteq \mathbb{R}^d$. -/
def hvRegion (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (S : Set X) : Set (Fin d → ℝ) :=
  ⋃ x ∈ S, hvBox r Φ x
lemma hvRegion_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) :
    hvRegion r Φ = fun S ↦ ⋃ x ∈ S, hvBox r Φ x := (rfl)
@[simp] lemma hvRegion_apply (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (S : Set X) :
    hvRegion r Φ S = ⋃ x ∈ S, hvBox r Φ x := (rfl)
/-- Hypervolume $\mathcal{H}(S) = \lambda_d(\bigcup_{x \in S} [r, \Phi(x)])$ of $S \subseteq X$. -/
noncomputable def hypervolume (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (S : Set X) : ℝ :=
  (MeasureTheory.volume (hvRegion r Φ S)).toReal
lemma hypervolume_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) :
    hypervolume r Φ = fun S ↦ (MeasureTheory.volume (hvRegion r Φ S)).toReal := (rfl)
@[simp] lemma hypervolume_apply (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (S : Set X) :
    hypervolume r Φ S = (MeasureTheory.volume (hvRegion r Φ S)).toReal := (rfl)
/-- Coercion from a size-$N$ population $P \in \Omega_N$ to its underlying subset of $X$. -/
instance instCoeOutPopulationSet (X : Type*) (N : ℕ) : CoeOut (Population X N) (Set X) where
  coe P := (P.1 : Set X)
/-- Hypervolume $\mathcal{H}(P)$ of a population $P \in \Omega_N$. -/
noncomputable def popHypervolume (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (P : Population X N) : ℝ :=
  hypervolume r Φ (P : Set X)
lemma popHypervolume_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) :
    (@popHypervolume X d N r Φ) = fun P : Population X N ↦ hypervolume r Φ (P : Set X) := (rfl)
@[simp] lemma popHypervolume_apply (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (P : Population X N) :
    popHypervolume r Φ P = hypervolume r Φ (P : Set X) := (rfl)
/-- Global hypervolume $\mathcal{H}^* = \mathcal{H}(\mathcal{X})$ of the entire space $X$. -/
noncomputable def optimalHypervolume (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) : ℝ :=
  hypervolume r Φ (Set.univ : Set X)
lemma optimalHypervolume_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) :
    optimalHypervolume r Φ = hypervolume r Φ (Set.univ : Set X) := (rfl)
/-- Maximum hypervolume $\max_{P \in \Omega_N} \mathcal{H}(P)$ over size-$N$ populations. -/
noncomputable def optimalPopHypervolume (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (N : ℕ)
    [Fintype X] [Nonempty (Population X N)] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (popHypervolume r Φ (N := N))
lemma optimalPopHypervolume_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (N : ℕ)
    [Fintype X] [Nonempty (Population X N)] : optimalPopHypervolume r Φ N =
      Finset.univ.sup' Finset.univ_nonempty (popHypervolume r Φ (N := N)) := (rfl)
private lemma volume_hvBox_ne_top (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (x : X) :
    MeasureTheory.volume (hvBox r Φ x) ≠ ⊤ := by
  rw [hvBox_apply, Real.volume_Icc_pi]; exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
/-- For finite $S \subseteq X$, `hvRegion r Φ S` is Borel measurable in $\mathbb{R}^d$. -/
theorem measurableSet_hvRegion (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) {S : Set X} (hS : S.Finite) :
    MeasurableSet (hvRegion r Φ S) := by
  rw [hvRegion_apply]; exact hS.measurableSet_biUnion fun _ _ ↦ measurableSet_Icc
/-- For finite $S \subseteq X$, `hvRegion r Φ S` has finite $d$-dimensional Lebesgue measure. -/
theorem volume_hvRegion_ne_top (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) {S : Set X} (hS : S.Finite) :
    MeasureTheory.volume (hvRegion r Φ S) ≠ ⊤ := by
  rw [hvRegion_apply]
  exact MeasureTheory.measure_biUnion_ne_top hS fun x _ ↦ volume_hvBox_ne_top r Φ x
/-- Hypervolume is nonnegative. -/
theorem hypervolume_nonneg (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (S : Set X) :
    0 ≤ hypervolume r Φ S := ENNReal.toReal_nonneg
/-- The hypervolume of the empty set is zero. -/
theorem hypervolume_empty (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) :
    hypervolume r Φ (∅ : Set X) = 0 := by simp [hypervolume_apply, hvRegion_apply]
/-- When $r \le \Phi(x)$ coordinatewise, $\mathcal{H}(\{x\}) = \prod_{i=1}^d (\Phi_i(x) - r_i)$. -/
theorem hypervolume_singleton (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) {x : X} (hr : r ≤ Φ x) :
    hypervolume r Φ ({x} : Set X) = ∏ i : Fin d, (Φ x i - r i) := by
  rw [hypervolume_apply, hvRegion_apply, Set.biUnion_singleton, hvBox_apply,
    Real.volume_Icc_pi_toReal hr]

/-- Monotonicity of $\mathcal{H}$: $S \subseteq S'$ with $S'$ finite implies
$\mathcal{H}(S) \le \mathcal{H}(S')$. -/
theorem hypervolume_mono (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) {S S' : Set X}
    (hsub : S ⊆ S') (hfin : S'.Finite) : hypervolume r Φ S ≤ hypervolume r Φ S' := by
  rw [hypervolume_apply, hypervolume_apply]
  refine ENNReal.toReal_mono (volume_hvRegion_ne_top r Φ hfin) (MeasureTheory.measure_mono ?_)
  intro z hz; rw [hvRegion_apply, Set.mem_iUnion₂] at hz ⊢
  obtain ⟨x, hx, hzx⟩ := hz; exact ⟨x, hsub hx, hzx⟩

/-- Strict monotonicity of $\mathcal{H}$ under non-dominated insertion. -/
theorem hypervolume_lt_insert_of_not_dominated (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) {S : Set X}
    (hS : S.Finite) {y : X} (hr : ∀ i : Fin d, r i < Φ y i) (hnd : ∀ x ∈ S, ¬ Φ y ≤ Φ x) :
    hypervolume r Φ S < hypervolume r Φ (insert y S) := by
  classical
  let coords (i : Fin d) : Finset ℝ :=
    insert (r i) ((hS.toFinset.filter fun x ↦ Φ x i < Φ y i).image fun x ↦ Φ x i)
  let a : Fin d → ℝ := fun i ↦ (coords i).max' (Finset.insert_nonempty _ _)
  have ha_lt (i : Fin d) : a i < Φ y i :=
    (Finset.max'_lt_iff (coords i) _).mpr fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv_img
      · exact hr i
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv_img; exact (Finset.mem_filter.mp hx).2
  let m : Fin d → ℝ := fun i ↦ (a i + Φ y i) / 2
  have hm_lt (i : Fin d) : m i < Φ y i := by have := ha_lt i; dsimp [m]; linarith
  have hdisj : Disjoint (Set.Icc m (Φ y)) (hvRegion r Φ S) :=
    Set.disjoint_left.mpr fun z hz hzS ↦ by
      rw [hvRegion_apply, Set.mem_iUnion₂] at hzS; obtain ⟨x, hxS, hzx⟩ := hzS
      have hnot := hnd x hxS; rw [Pi.le_def, not_forall] at hnot; obtain ⟨i, hnot_le⟩ := hnot
      have hle_a : Φ x i ≤ a i := Finset.le_max' (coords i) (Φ x i) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset hS).mpr hxS, lt_of_not_ge hnot_le⟩, rfl⟩))
      have := hz.1 i; have := hzx.2 i; have := ha_lt i; dsimp [m] at *; linarith
  let D := hvRegion r Φ (insert y S) \ hvRegion r Φ S
  have hsub_diff : Set.Icc m (Φ y) ⊆ D := fun z hz ↦
    ⟨by rw [hvRegion_apply, Set.mem_iUnion₂]
        exact ⟨y, Set.mem_insert y S, Set.Icc_subset_Icc (fun i ↦ by
          have := Finset.le_max' (coords i) (r i) (Finset.mem_insert_self _ _)
          have := ha_lt i; dsimp [m]; linarith) le_rfl hz⟩,
      fun hzS ↦ Set.disjoint_left.mp hdisj hz hzS⟩
  have hvol_pos : 0 < (MeasureTheory.volume (Set.Icc m (Φ y))).toReal := by
    rw [Real.volume_Icc_pi_toReal (fun i ↦ (hm_lt i).le)]
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hm_lt i)
  have hsub_reg : hvRegion r Φ S ⊆ hvRegion r Φ (insert y S) := fun z hz ↦ by
    rw [hvRegion_apply, Set.mem_iUnion₂] at hz ⊢
    obtain ⟨x, hx, hzx⟩ := hz; exact ⟨x, Set.mem_insert_of_mem y hx, hzx⟩
  have hadd : MeasureTheory.volume (hvRegion r Φ (insert y S)) =
      MeasureTheory.volume (hvRegion r Φ S) + MeasureTheory.volume D := by
    rw [← MeasureTheory.measure_union disjoint_sdiff_self_right
      ((measurableSet_hvRegion r Φ (hS.insert y)).diff (measurableSet_hvRegion r Φ hS)),
      Set.union_sdiff_cancel hsub_reg]
  have hne_diff : MeasureTheory.volume D ≠ ⊤ := ne_top_of_le_ne_top
    (volume_hvRegion_ne_top r Φ (hS.insert y)) (MeasureTheory.measure_mono Set.sdiff_subset)
  have hdiff_ge := ENNReal.toReal_mono hne_diff (MeasureTheory.measure_mono hsub_diff)
  rw [hypervolume_apply, hypervolume_apply, hadd,
    ENNReal.toReal_add (volume_hvRegion_ne_top r Φ hS) hne_diff]; linarith

/-- Every size-$N$ population has hypervolume at most `optimalPopHypervolume r Φ N`. -/
theorem popHypervolume_le_optimalPopHypervolume (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    [Fintype X] [Nonempty (Population X N)] (P : Population X N) :
    popHypervolume r Φ P ≤ optimalPopHypervolume r Φ N :=
  Finset.le_sup' (popHypervolume r Φ) (Finset.mem_univ P)

/-- There exists a size-$N$ population attaining `optimalPopHypervolume r Φ N`. -/
theorem exists_eq_optimalPopHypervolume (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (N : ℕ)
    [Fintype X] [Nonempty (Population X N)] :
    ∃ P : Population X N, popHypervolume r Φ P = optimalPopHypervolume r Φ N :=
  let ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (popHypervolume r Φ (N := N))
  ⟨P, hP.symm⟩

/-- `optimalPopHypervolume r Φ N` never exceeds the global hypervolume `optimalHypervolume r Φ`. -/
theorem optimalPopHypervolume_le_optimalHypervolume (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (N : ℕ)
    [Fintype X] [Nonempty (Population X N)] :
    optimalPopHypervolume r Φ N ≤ optimalHypervolume r Φ :=
  Finset.sup'_le _ _ fun _ _ ↦ hypervolume_mono r Φ (Set.subset_univ _) (Set.toFinite _)

/-- If a subset $D \subseteq X$ of size $\le N \le |X|$ dominates every point of $X$ above $r$,
then `optimalPopHypervolume r Φ N = optimalHypervolume r Φ`. -/
theorem optimalPopHypervolume_eq_optimalHypervolume_of_dominating (r : Fin d → ℝ)
    (Φ : X → Fin d → ℝ) (N : ℕ) [Fintype X] [Nonempty (Population X N)] (hN : N ≤ Fintype.card X)
    (D : Finset X) (hD_card : D.card ≤ N) (hdom : ∀ x : X, r ≤ Φ x → ∃ y ∈ D, Φ x ≤ Φ y) :
    optimalPopHypervolume r Φ N = optimalHypervolume r Φ := by
  classical
  apply le_antisymm (optimalPopHypervolume_le_optimalHypervolume r Φ N)
  obtain ⟨Pset, hDP, hPcard⟩ := Finset.exists_superset_card_eq hD_card hN
  have hleP : optimalHypervolume r Φ ≤ hypervolume r Φ (Pset : Set X) := by
    rw [optimalHypervolume_def, hypervolume_apply, hypervolume_apply]
    refine ENNReal.toReal_mono (volume_hvRegion_ne_top r Φ (Set.toFinite _))
      (MeasureTheory.measure_mono fun z hz ↦ ?_)
    rw [hvRegion_apply, Set.mem_iUnion₂] at hz ⊢; obtain ⟨x, -, hzx⟩ := hz
    obtain ⟨y, hyD, hxy⟩ := hdom x fun i ↦ (hzx.1 i).trans (hzx.2 i)
    exact ⟨y, hDP hyD, ⟨hzx.1, fun i ↦ (hzx.2 i).trans (hxy i)⟩⟩
  exact hleP.trans (popHypervolume_le_optimalPopHypervolume r Φ (⟨Pset, hPcard⟩ : Population X N))

/-- When $|X| \le N$, `optimalPopHypervolume r Φ N = optimalHypervolume r Φ`. -/
theorem optimalPopHypervolume_eq_optimalHypervolume_of_card_le (r : Fin d → ℝ)
    (Φ : X → Fin d → ℝ) (N : ℕ) [Fintype X] [Nonempty (Population X N)]
    (hcard : Fintype.card X ≤ N) : optimalPopHypervolume r Φ N = optimalHypervolume r Φ := by
  obtain ⟨P₀⟩ := ‹Nonempty (Population X N)›
  have hle : N ≤ Fintype.card X := P₀.2 ▸ P₀.1.card_le_univ
  exact optimalPopHypervolume_eq_optimalHypervolume_of_dominating r Φ N hle Finset.univ
    (by simp [le_antisymm hcard hle]) fun x _ ↦ ⟨x, Finset.mem_univ x, le_rfl⟩

end HypervolumeDefs

/-! ### 2. Hypervolume elitism -/

section HypervolumeElitism
variable {X : Type*} {d N M : ℕ}

/-- Hypervolume elitist selection predicate: $P' \in \Omega_N$ maximizes $\mathcal{H}(Q)$ among
all size-$N$ subsets $Q \subseteq P \cup \mathrm{range}(c)$. -/
def IsHVTopN (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (P : Population X N) (c : Fin M → X)
    (P' : Population X N) : Prop :=
  (P' : Set X) ⊆ (P : Set X) ∪ Set.range c ∧
    ∀ Q : Population X N, (Q : Set X) ⊆ (P : Set X) ∪ Set.range c →
      popHypervolume r Φ Q ≤ popHypervolume r Φ P'
lemma isHVTopN_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (P : Population X N) (c : Fin M → X)
    (P' : Population X N) : IsHVTopN r Φ P c P' = ((P' : Set X) ⊆ (P : Set X) ∪ Set.range c ∧
      ∀ Q : Population X N, (Q : Set X) ⊆ (P : Set X) ∪ Set.range c →
        popHypervolume r Φ Q ≤ popHypervolume r Φ P') := (rfl)
@[simp, grind =] lemma isHVTopN_iff {r : Fin d → ℝ} {Φ : X → Fin d → ℝ} {P : Population X N}
    {c : Fin M → X} {P' : Population X N} :
    IsHVTopN r Φ P c P' ↔ (P' : Set X) ⊆ (P : Set X) ∪ Set.range c ∧
      ∀ Q : Population X N, (Q : Set X) ⊆ (P : Set X) ∪ Set.range c →
        popHypervolume r Φ Q ≤ popHypervolume r Φ P' := (Iff.rfl)

/-- Hypervolume elitism never decreases population hypervolume: $\mathcal{H}(P) \le
\mathcal{H}(P')$. -/
theorem popHypervolume_le_of_isHVTopN {r : Fin d → ℝ} {Φ : X → Fin d → ℝ} {P : Population X N}
    {c : Fin M → X} {P' : Population X N} (h : IsHVTopN r Φ P c P') :
    popHypervolume r Φ P ≤ popHypervolume r Φ P' := (isHVTopN_iff.mp h).2 P Set.subset_union_left
/-- Canonical hypervolume top-$N$ selector maximizing $\mathcal{H}(Q)$ over $Q \subseteq P \cup
\mathrm{range}(c)$. -/
noncomputable def defaultHVTopN [Fintype X] (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    (P : Population X N) (c : Fin M → X) : Population X N :=
  ((@Finset.filter (Population X N) (fun Q ↦ (Q : Set X) ⊆ (P : Set X) ∪ Set.range c)
    (Classical.decPred _) Finset.univ).toList.argmax (popHypervolume r Φ)).getD P
/-- The canonical selector `defaultHVTopN` satisfies `IsHVTopN`. -/
theorem isHVTopN_defaultHVTopN [Fintype X] (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    (P : Population X N) (c : Fin M → X) : IsHVTopN r Φ P c (defaultHVTopN r Φ P c) := by
  rw [isHVTopN_iff, defaultHVTopN]; let dP := Classical.decPred fun Q : Population X N ↦
    (Q : Set X) ⊆ (P : Set X) ∪ Set.range c
  cases hmax : (@Finset.filter _ _ dP Finset.univ).toList.argmax (popHypervolume r Φ) with
  | none => exact absurd (List.argmax_eq_none.mp hmax) (List.ne_nil_of_mem (Finset.mem_toList.mpr
      ((@Finset.mem_filter _ _ dP _ _).mpr ⟨Finset.mem_univ P, Set.subset_union_left⟩)))
  | some P' => exact ⟨((@Finset.mem_filter _ _ dP _ _).mp (Finset.mem_toList.mp
      (List.argmax_mem hmax))).2, fun Q hQ ↦ List.le_of_mem_argmax (Finset.mem_toList.mpr
      ((@Finset.mem_filter _ _ dP _ _).mpr ⟨Finset.mem_univ Q, hQ⟩)) hmax⟩

/-- Population hypervolume is a.s.\ non-decreasing at every round of `adaptivePathLaw` under
`IsHVTopN`. -/
theorem ae_popHypervolume_mono_adaptivePathLaw [Fintype X] (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    (ν₀ : Measure (Population X N)) [SFinite ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsHVTopN r Φ P c (sel P c)) (t : ℕ) :
    ∀ᵐ ω ∂(adaptivePathLaw ν₀ F M sel),
      popHypervolume r Φ (ω t) ≤ popHypervolume r Φ (ω (t + 1)) := by
  let bad : Set (((_ : Finset.Iic t) → Population X N) × Population X N) :=
    {p | ¬ popHypervolume r Φ (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩) ≤ popHypervolume r Φ p.2}
  have hbad : MeasurableSet bad := MeasurableSet.of_discrete
  have hpair : Measurable (fun ω : ℕ → Population X N ↦ (Preorder.frestrictLe t ω, ω (t + 1))) :=
    (Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  rw [ae_iff]; change (adaptivePathLaw ν₀ F M sel)
    ((fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1))) ⁻¹' bad) = 0
  rw [← Measure.map_apply hpair hbad, adaptivePathLaw_def,
    ← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite,
    Measure.compProd_apply hbad]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun u ↦ ?_)
  change (adaptiveStepKernel F M sel t u) (Prod.mk u ⁻¹' bad) = 0
  rw [adaptiveStepKernel_apply, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
  refine Set.disjoint_left.mpr fun P' hmem hnot ↦ ?_
  rw [stepPMF_def, PMF.mem_support_map_iff] at hmem
  obtain ⟨c, -, rfl⟩ := hmem; exact hnot (popHypervolume_le_of_isHVTopN (hsel _ c))

/-- Population hypervolume is a.s.\ non-decreasing at every round of `staticChainLaw` under
`IsHVTopN`. -/
theorem ae_popHypervolume_mono_staticChainLaw [Fintype X] (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    (ν₀ : Measure (Population X N)) [SFinite ν₀] (G : Population X N → PMF X)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsHVTopN r Φ P c (sel P c)) (t : ℕ) :
    ∀ᵐ ω ∂(staticChainLaw ν₀ G M sel),
      popHypervolume r Φ (ω t) ≤ popHypervolume r Φ (ω (t + 1)) := by
  let bad : Set (Population X N × Population X N) :=
    {p | ¬ popHypervolume r Φ p.1 ≤ popHypervolume r Φ p.2}
  have hpair : Measurable (fun ω : ℕ → Population X N ↦ (ω t, ω (t + 1))) :=
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  rw [ae_iff]
  change (staticChainLaw ν₀ G M sel) ((fun ω ↦ (ω t, ω (t + 1))) ⁻¹' bad) = 0
  rw [← Measure.map_apply hpair MeasurableSet.of_discrete, staticChainLaw_def,
    TauCeti.Probability.markovChainLaw_map_pair_succ ν₀ (stepKernel G M sel) t,
    Measure.compProd_apply MeasurableSet.of_discrete]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun P ↦ ?_)
  change (stepKernel G M sel P) (Prod.mk P ⁻¹' bad) = 0
  rw [stepKernel_apply, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
  refine Set.disjoint_left.mpr fun P' hmem hnot ↦ ?_
  rw [stepPMF_def, PMF.mem_support_map_iff] at hmem
  obtain ⟨c, -, rfl⟩ := hmem; exact hnot (popHypervolume_le_of_isHVTopN (hsel P c))

end HypervolumeElitism

/-! ### 3. Genuine counterexamples to literal statements in Section 3.3 -/

section Counterexamples
variable {X : Type*} {d N : ℕ}

/-- Literal union-gain escape set $\{y \in X : \mathcal{H}(P \cup \{y\}) \ge \mathcal{H}(P) +
\Delta\}$. -/
def hvUnionEscapeSet (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (P : Population X N) (Δ : ℝ) : Set X :=
  {y : X | popHypervolume r Φ P + Δ ≤ hypervolume r Φ (insert y (P : Set X))}
lemma hvUnionEscapeSet_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (P : Population X N) (Δ : ℝ) :
    hvUnionEscapeSet r Φ P Δ =
      {y : X | popHypervolume r Φ P + Δ ≤ hypervolume r Φ (insert y (P : Set X))} := (rfl)
@[simp, grind =] lemma mem_hvUnionEscapeSet_iff {r : Fin d → ℝ} {Φ : X → Fin d → ℝ}
    {P : Population X N} {Δ : ℝ} {y : X} : y ∈ hvUnionEscapeSet r Φ P Δ ↔
      popHypervolume r Φ P + Δ ≤ hypervolume r Φ (insert y (P : Set X)) := (Iff.rfl)

/-- Literal global-optimum hypervolume target set
$\mathcal{N}_\varepsilon^{\mathrm{HV}} = \{P \in \Omega_N : \mathcal{H}(P) \ge \mathcal{H}^* -
\varepsilon\}$. -/
def hvGlobalTargetSet (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (ε : ℝ) : Set (Population X N) :=
  {P : Population X N | optimalHypervolume r Φ - ε ≤ popHypervolume r Φ P}
lemma hvGlobalTargetSet_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (ε : ℝ) :
    hvGlobalTargetSet (N := N) r Φ ε =
      {P : Population X N | optimalHypervolume r Φ - ε ≤ popHypervolume r Φ P} := (rfl)
@[simp, grind =] lemma mem_hvGlobalTargetSet_iff {r : Fin d → ℝ} {Φ : X → Fin d → ℝ} {ε : ℝ}
    {P : Population X N} : P ∈ hvGlobalTargetSet (N := N) r Φ ε ↔
      optimalHypervolume r Φ - ε ≤ popHypervolume r Φ P := (Iff.rfl)

private lemma hypervolume_pair_eq (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (x y : X)
    (hrx : r ≤ Φ x) (hry : r ≤ Φ y) : hypervolume r Φ ({x, y} : Set X) =
      (∏ i : Fin d, (Φ x i - r i)) + (∏ i : Fin d, (Φ y i - r i)) -
        (∏ i : Fin d, (min (Φ x i) (Φ y i) - r i)) := by
  let A := Set.Icc r (Φ x); let B := Set.Icc r (Φ y)
  have hreg : hvRegion r Φ ({x, y} : Set X) = A ∪ B := by ext z; simp [A, B]
  have hinter : A ∩ B = Set.Icc r (Φ x ⊓ Φ y) := by rw [Set.Icc_inter_Icc, sup_idem]
  have hA : MeasureTheory.volume A ≠ ⊤ := volume_hvBox_ne_top r Φ x
  have hB : MeasureTheory.volume B ≠ ⊤ := volume_hvBox_ne_top r Φ y
  have hAB : MeasureTheory.volume (A ∪ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) (MeasureTheory.measure_union_le A B)
  have hInt : MeasureTheory.volume (A ∩ B) ≠ ⊤ :=
    ne_top_of_le_ne_top hA (MeasureTheory.measure_mono Set.inter_subset_left)
  have hreal : (MeasureTheory.volume (A ∪ B)).toReal + (MeasureTheory.volume (A ∩ B)).toReal =
      (MeasureTheory.volume A).toReal + (MeasureTheory.volume B).toReal := by
    rw [← ENNReal.toReal_add hAB hInt,
      MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume) A
        (measurableSet_Icc (a := r) (b := Φ y)),
      show MeasureTheory.volume A + MeasureTheory.volume (Set.Icc r (Φ y)) =
        MeasureTheory.volume A + MeasureTheory.volume B from rfl,
      ENNReal.toReal_add hA hB]
  rw [Real.volume_Icc_pi_toReal hrx, Real.volume_Icc_pi_toReal hry, hinter,
    Real.volume_Icc_pi_toReal (le_inf hrx hry)] at hreal
  change (MeasureTheory.volume (A ∪ B)).toReal + ∏ i : Fin d, (min (Φ x i) (Φ y i) - r i) =
      (∏ i : Fin d, (Φ x i - r i)) + (∏ i : Fin d, (Φ y i - r i)) at hreal
  rw [hypervolume_apply, hreg]; linarith

/-- Counterexample 1: on $X = \mathrm{Fin}\,2$, $d = 2$, $N = 1$, $M = 1$, $r = 0$,
$\Phi(0) = (2, 1)$, $\Phi(1) = (1, 2)$, and $\varepsilon = 1/2$, strict reference dominance,
uniform floor $\alpha = 1/2$, and union-band attainability hold, yet $\mathcal{H}^* = 3$ while
every size-$1$ population has $\mathcal{H}(P) = 2$, so $\mathcal{N}_\varepsilon^{\mathrm{HV}} =
\emptyset$ and the hitting time is identically $\infty$. -/
theorem exists_counterexample_hv_target_empty :
    let r : Fin 2 → ℝ := 0
    let Φ : Fin 2 → Fin 2 → ℝ := fun x ↦ if x = 0 then ![2, 1] else ![1, 2]
    let ε : ℝ := 1 / 2
    (∀ (x : Fin 2) (i : Fin 2), r i < Φ x i) ∧ optimalHypervolume r Φ = 3 ∧
      (∀ P : Population (Fin 2) 1, popHypervolume r Φ P = 2) ∧
      (∀ P : Population (Fin 2) 1, (hvUnionEscapeSet r Φ P 1).Nonempty) ∧
      HasUniformFloor (1 / 2 : ℝ) (uniformPMF (Fin 2)) ∧
      hvGlobalTargetSet (N := 1) r Φ ε = ∅ ∧
      (∀ P₀ : Population (Fin 2) 1,
        (staticChainLaw (Measure.dirac P₀) (fun _ ↦ uniformPMF (Fin 2)) 1
          (defaultHVTopN r Φ)).real
          {ω : ℕ → Population (Fin 2) 1 |
            MeasureTheory.hittingAfter (fun t ω' ↦ ω' t)
              (hvGlobalTargetSet (N := 1) r Φ ε) 0 ω < ⊤} = 0) := by
  let r : Fin 2 → ℝ := 0
  let Φ : Fin 2 → Fin 2 → ℝ := fun x ↦ if x = 0 then ![2, 1] else ![1, 2]
  let ε : ℝ := 1 / 2
  have hr_lt : ∀ (x : Fin 2) (i : Fin 2), r i < Φ x i := fun x i ↦ by
    fin_cases x <;> fin_cases i <;> simp [r, Φ]
  have hr_le : ∀ x : Fin 2, r ≤ Φ x := fun x i ↦ (hr_lt x i).le
  have hpair01 : hypervolume r Φ ({(0 : Fin 2), 1} : Set (Fin 2)) = 3 := by
    rw [hypervolume_pair_eq r Φ 0 1 (hr_le 0) (hr_le 1), Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two]; norm_num [r, Φ]
  have hopt : optimalHypervolume r Φ = 3 := by
    rw [optimalHypervolume_def, show (Set.univ : Set (Fin 2)) = {0, 1} by
      ext x; fin_cases x <;> simp, hpair01]
  have hpop : ∀ P : Population (Fin 2) 1, popHypervolume r Φ P = 2 := fun P ↦ by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp P.2
    rw [popHypervolume_apply, show (P : Set (Fin 2)) = {x} by simp [hx],
      hypervolume_singleton r Φ (hr_le x), Fin.prod_univ_two]
    fin_cases x <;> norm_num [r, Φ]
  have hunion : ∀ P : Population (Fin 2) 1, (hvUnionEscapeSet r Φ P 1).Nonempty := fun P ↦ by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp P.2
    have hset : (P : Set (Fin 2)) = {x} := by simp [hx]
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1) with rfl | rfl
    · exact ⟨1, by rw [mem_hvUnionEscapeSet_iff, hpop P, hset,
        show insert (1 : Fin 2) ({(0 : Fin 2)} : Set (Fin 2)) = {0, 1} by
          ext z; fin_cases z <;> simp, hpair01]; norm_num⟩
    · exact ⟨0, by rw [mem_hvUnionEscapeSet_iff, hpop P, hset, hpair01]; norm_num⟩
  have hfloor : HasUniformFloor (1 / 2 : ℝ) (uniformPMF (Fin 2)) :=
    hasUniformFloor_iff.mpr ⟨by norm_num, fun x ↦ by rw [toReal_uniformPMF_apply]; norm_num⟩
  have hempty : hvGlobalTargetSet (N := 1) r Φ ε = ∅ := by
    ext P; rw [Set.mem_empty_iff_false, iff_false, mem_hvGlobalTargetSet_iff, hopt, hpop P]
    norm_num [ε]
  refine ⟨hr_lt, hopt, hpop, hunion, hfloor, hempty, fun P₀ ↦ ?_⟩
  rw [show {ω : ℕ → Population (Fin 2) 1 | MeasureTheory.hittingAfter (fun t ω' ↦ ω' t)
      (hvGlobalTargetSet (N := 1) r Φ ε) 0 ω < ⊤} = ∅ by
    ext ω; simp [hempty, MeasureTheory.hittingAfter_empty], MeasureTheory.measureReal_empty]

/-- Counterexample 2: on $X = \mathrm{Fin}\,4$, $d = 2$, $N = 2$, $r = 0$,
$\Phi(0) = (3, 1)$, $\Phi(1) = (1, 3)$, $\Phi(2) = (2, 2)$, $\Phi(3) = (3, 3)$, and
$P_0 = \{0, 1\}$, we have $\max_{P \in \Omega_2} \mathcal{H}(P) = \mathcal{H}^* = 9$,
$\mathcal{H}(P_0) = 5$, and $\mathcal{H}(P_0 \cup \{2\}) = 6 \ge \mathcal{H}(P_0) + 1$, yet every
size-$2$ subset $Q \subseteq P_0 \cup \{2\}$ satisfies $\mathcal{H}(Q) = 5$. -/
theorem exists_counterexample_hv_union_gain_without_replacement_gain :
    let r : Fin 2 → ℝ := 0
    let Φ : Fin 4 → Fin 2 → ℝ := fun x ↦
      if x = 0 then ![3, 1] else if x = 1 then ![1, 3] else if x = 2 then ![2, 2] else ![3, 3]
    let P₀ : Population (Fin 4) 2 := ⟨{0, 1}, by decide⟩
    let _ : Nonempty (Population (Fin 4) 2) := ⟨P₀⟩
    (∀ (x : Fin 4) (i : Fin 2), r i < Φ x i) ∧
      optimalPopHypervolume r Φ 2 = 9 ∧ optimalHypervolume r Φ = 9 ∧
      popHypervolume r Φ P₀ = 5 ∧
      hypervolume r Φ (insert (2 : Fin 4) (P₀ : Set (Fin 4))) = 6 ∧
      (2 : Fin 4) ∈ hvUnionEscapeSet r Φ P₀ 1 ∧
      (∀ Q : Population (Fin 4) 2,
        (Q : Set (Fin 4)) ⊆ insert (2 : Fin 4) (P₀ : Set (Fin 4)) →
          popHypervolume r Φ Q = 5) := by
  let r : Fin 2 → ℝ := 0
  let Φ : Fin 4 → Fin 2 → ℝ := fun x ↦
    if x = 0 then ![3, 1] else if x = 1 then ![1, 3] else if x = 2 then ![2, 2] else ![3, 3]
  let P₀ : Population (Fin 4) 2 := ⟨{0, 1}, by decide⟩
  let _ : Nonempty (Population (Fin 4) 2) := ⟨P₀⟩
  have hr_lt : ∀ (x : Fin 4) (i : Fin 2), r i < Φ x i := fun x i ↦ by
    fin_cases x <;> fin_cases i <;> simp [r, Φ]
  have hr_le : ∀ x : Fin 4, r ≤ Φ x := fun x i ↦ (hr_lt x i).le
  have hdom3 : ∀ x : Fin 4, Φ x ≤ Φ 3 := fun x i ↦ by fin_cases x <;> fin_cases i <;> norm_num [Φ]
  have hopt_univ : optimalHypervolume r Φ = 9 := by
    have hreg : hvRegion r Φ (Set.univ : Set (Fin 4)) = Set.Icc r (Φ 3) := Set.Subset.antisymm
      (fun z hz ↦ by
        rw [hvRegion_apply, Set.mem_iUnion₂] at hz; obtain ⟨x, -, hzx⟩ := hz
        exact ⟨hzx.1, fun i ↦ (hzx.2 i).trans (hdom3 x i)⟩)
      (fun z hz ↦ by rw [hvRegion_apply, Set.mem_iUnion₂]; exact ⟨3, Set.mem_univ 3, hz⟩)
    rw [optimalHypervolume_def, hypervolume_apply, hreg, Real.volume_Icc_pi_toReal (hr_le 3),
      Fin.prod_univ_two]; norm_num [r, Φ]
  have hopt_pop : optimalPopHypervolume r Φ 2 = 9 := by
    rw [optimalPopHypervolume_eq_optimalHypervolume_of_dominating r Φ 2 (by decide) {3}
      (by decide) (fun x _ ↦ ⟨3, Finset.mem_singleton_self 3, hdom3 x⟩), hopt_univ]
  have hpair (a b : Fin 4) (ha : a = 0 ∨ a = 1) (hb : b = 1 ∨ b = 2) (hab : a ≠ b) :
      hypervolume r Φ ({a, b} : Set (Fin 4)) = 5 := by
    rw [hypervolume_pair_eq r Φ a b (hr_le a) (hr_le b), Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | norm_num [r, Φ]
  have hpair01 := hpair 0 1 (Or.inl rfl) (Or.inl rfl) (by decide)
  have hP0_hv : popHypervolume r Φ P₀ = 5 := by
    rw [popHypervolume_apply, show (P₀ : Set (Fin 4)) = {0, 1} by ext x; simp [P₀], hpair01]
  have htriple : hypervolume r Φ (insert (2 : Fin 4) (P₀ : Set (Fin 4))) = 6 := by
    let U := hvRegion r Φ ({(0 : Fin 4), 1} : Set (Fin 4))
    let C := Set.pi Set.univ fun i : Fin 2 ↦
      Set.Ioc ((![1, 1] : Fin 2 → ℝ) i) ((![2, 2] : Fin 2 → ℝ) i)
    have hsplit : hvRegion r Φ (insert (2 : Fin 4) (P₀ : Set (Fin 4))) = U ∪ C := by
      ext z; simp only [hvRegion_apply, Set.mem_iUnion, hvBox_apply, Set.mem_insert_iff,
        Finset.mem_coe, P₀, Finset.mem_insert, Finset.mem_singleton, Set.mem_union, U, C,
        Set.mem_Icc, Set.mem_univ_pi, Set.mem_Ioc, Pi.le_def, Fin.forall_fin_two]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, ⟨⟨hz0, hz1⟩, ⟨hu0, hu1⟩⟩⟩
        · norm_num [r, Φ] at hz0 hz1 hu0 hu1
          by_cases h1 : z 0 ≤ 1
          · exact Or.inl ⟨1, Or.inr rfl, by norm_num [r, Φ]; exact ⟨⟨hz0, hz1⟩, h1, by linarith⟩⟩
          · by_cases h2 : z 1 ≤ 1
            · exact Or.inl ⟨0, Or.inl rfl, by norm_num [r, Φ]; exact ⟨⟨hz0, hz1⟩, by linarith, h2⟩⟩
            · exact Or.inr (by norm_num; exact ⟨⟨by linarith, hu0⟩, by linarith, hu1⟩)
        · exact Or.inl ⟨0, Or.inl rfl, ⟨hz0, hz1⟩, ⟨hu0, hu1⟩⟩
        · exact Or.inl ⟨1, Or.inr rfl, ⟨hz0, hz1⟩, ⟨hu0, hu1⟩⟩
      · rintro (⟨x, rfl | rfl, h⟩ | ⟨⟨hl0, hu0⟩, ⟨hl1, hu1⟩⟩)
        · exact ⟨0, Or.inr (Or.inl rfl), h⟩
        · exact ⟨1, Or.inr (Or.inr rfl), h⟩
        · exact ⟨2, Or.inl rfl, by
            norm_num [r, Φ] at *; exact ⟨⟨by linarith, by linarith⟩, hu0, hu1⟩⟩
    have hdisj : Disjoint U C := Set.disjoint_left.mpr fun z hzU hzC ↦ by
      simp only [U, hvRegion_apply, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
        hvBox_apply, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two] at hzU
      simp only [C, Set.mem_univ_pi, Set.mem_Ioc, Fin.forall_fin_two] at hzC
      rcases hzU with ⟨x, rfl | rfl, -, hu⟩ <;>
        (norm_num [r, Φ] at hu hzC; linarith [hu.1, hu.2, hzC.1.1, hzC.2.1])
    have hC_vol : MeasureTheory.volume C = 1 := by
      rw [Real.volume_pi_Ioc, Fin.prod_univ_two]; norm_num
    rw [hypervolume_apply, hsplit,
      MeasureTheory.measure_union hdisj (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc),
      ENNReal.toReal_add (volume_hvRegion_ne_top r Φ (Set.toFinite _))
        (hC_vol ▸ ENNReal.one_ne_top),
      show (MeasureTheory.volume U).toReal = 5 from hpair01, hC_vol, ENNReal.toReal_one]
    norm_num
  have hmem_union : (2 : Fin 4) ∈ hvUnionEscapeSet r Φ P₀ 1 := by
    rw [mem_hvUnionEscapeSet_iff, hP0_hv, htriple]; norm_num
  refine ⟨hr_lt, hopt_pop, hopt_univ, hP0_hv, htriple, hmem_union, fun Q hQ ↦ ?_⟩
  have hfin_enum : ∀ S : Finset (Fin 4), S ⊆ {2, 0, 1} → S.card = 2 →
      S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} := by decide
  have hQ_sub : Q.1 ⊆ ({2, 0, 1} : Finset (Fin 4)) := fun x hx ↦ by
    have hx' : x ∈ insert (2 : Fin 4) (P₀ : Set (Fin 4)) := hQ hx; simpa [P₀] using hx'
  rcases hfin_enum Q.1 hQ_sub Q.2 with h01 | h02 | h12
  · rw [popHypervolume_apply, show (Q : Set (Fin 4)) = {0, 1} by simp [h01], hpair01]
  · rw [popHypervolume_apply, show (Q : Set (Fin 4)) = {0, 2} by simp [h02],
      hpair 0 2 (Or.inl rfl) (Or.inr rfl) (by decide)]
  · rw [popHypervolume_apply, show (Q : Set (Fin 4)) = {1, 2} by simp [h12],
      hpair 1 2 (Or.inr rfl) (Or.inr rfl) (by decide)]
end Counterexamples

/-! ### 4. Repaired hypervolume convergence, layered hitting time, and memory hierarchy -/

section RepairedHVConvergenceAndHTB
variable {X : Type*} {d N M K : ℕ}

/-- Partition $0 = \delta_0 < \delta_1 < \dots < \delta_K = H_{\mathrm{span}}$ of a hypervolume
span into $K$ bands. -/
def IsHVGapPartition (δ : Fin (K + 1) → ℝ) (Hspan : ℝ) : Prop :=
  δ 0 = 0 ∧ δ (Fin.last K) = Hspan ∧ StrictMono δ
lemma isHVGapPartition_def (δ : Fin (K + 1) → ℝ) (Hspan : ℝ) :
    IsHVGapPartition δ Hspan = (δ 0 = 0 ∧ δ (Fin.last K) = Hspan ∧ StrictMono δ) := (rfl)
@[simp, grind =] lemma isHVGapPartition_iff {δ : Fin (K + 1) → ℝ} {Hspan : ℝ} :
    IsHVGapPartition δ Hspan ↔ δ 0 = 0 ∧ δ (Fin.last K) = Hspan ∧ StrictMono δ := (Iff.rfl)
/-- Hypervolume target set $\{P \in \Omega_N : \mathcal{H}(P) \ge H_{\mathrm{target}}\}$. -/
def hvTargetSet (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ) : Set (Population X N) :=
  {P : Population X N | Htarget ≤ popHypervolume r Φ P}
lemma hvTargetSet_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ) :
    hvTargetSet (N := N) r Φ Htarget =
      {P : Population X N | Htarget ≤ popHypervolume r Φ P} := (rfl)
@[simp, grind =] lemma mem_hvTargetSet_iff {r : Fin d → ℝ} {Φ : X → Fin d → ℝ} {Htarget : ℝ}
    {P : Population X N} :
    P ∈ hvTargetSet (N := N) r Φ Htarget ↔ Htarget ≤ popHypervolume r Φ P := (Iff.rfl)
/-- For $\varepsilon \ge 0$, `hvTargetSet r Φ (optimalPopHypervolume r Φ N - ε)` is nonempty. -/
theorem hvTargetSet_optimalPopHypervolume_nonempty (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    [Fintype X] [Nonempty (Population X N)] {ε : ℝ} (hε : 0 ≤ ε) :
    (hvTargetSet (N := N) r Φ (optimalPopHypervolume r Φ N - ε)).Nonempty :=
  let ⟨P, hP⟩ := exists_eq_optimalPopHypervolume r Φ N
  ⟨P, by rw [mem_hvTargetSet_iff, hP]; linarith⟩
/-- Hypervolume band level $\ell^{\mathrm{HV}}(P) \in \{0, \dots, K\}$ counting how many band
thresholds $H_{\mathrm{target}} - \delta_{K - (j + 1)}$ ($j < K$) are attained by
$\mathcal{H}(P)$. -/
noncomputable def hvBandLevel (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (P : Population X N) : ℕ :=
  @Finset.card (Fin K) (@Finset.filter (Fin K)
    (fun j : Fin K ↦ Htarget - δ ⟨K - (j.1 + 1), by omega⟩ ≤ popHypervolume r Φ P)
    (Classical.decPred _) Finset.univ)
lemma hvBandLevel_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ) (δ : Fin (K + 1) → ℝ)
    (P : Population X N) : hvBandLevel r Φ Htarget δ P =
      @Finset.card (Fin K) (@Finset.filter (Fin K)
        (fun j : Fin K ↦ Htarget - δ ⟨K - (j.1 + 1), by omega⟩ ≤ popHypervolume r Φ P)
        (Classical.decPred _) Finset.univ) := (rfl)
/-- Every population has hypervolume band level at most $K$. -/
theorem hvBandLevel_le (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ) (δ : Fin (K + 1) → ℝ)
    (P : Population X N) : hvBandLevel r Φ Htarget δ P ≤ K := by
  rw [hvBandLevel_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)
/-- Monotonicity of `hvBandLevel` with respect to `popHypervolume`. -/
theorem hvBandLevel_mono_of_le {r : Fin d → ℝ} {Φ : X → Fin d → ℝ} {Htarget : ℝ}
    {δ : Fin (K + 1) → ℝ} {P Q : Population X N} (h : popHypervolume r Φ P ≤ popHypervolume r Φ Q) :
    hvBandLevel r Φ Htarget δ P ≤ hvBandLevel r Φ Htarget δ Q := by
  rw [hvBandLevel_def, hvBandLevel_def]
  exact Finset.card_le_card fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans h⟩
/-- Threshold characterization: under `IsHVGapPartition δ Hspan`, $k + 1 \le \ell^{\mathrm{HV}}(P)$
iff $\mathcal{H}(P) \ge H_{\mathrm{target}} - \delta_{K - (k + 1)}$. -/
theorem succ_le_hvBandLevel_iff {r : Fin d → ℝ} {Φ : X → Fin d → ℝ} {Htarget Hspan : ℝ}
    {δ : Fin (K + 1) → ℝ} (hδ : IsHVGapPartition δ Hspan) {P : Population X N} (k : Fin K) :
    k.1 + 1 ≤ hvBandLevel r Φ Htarget δ P ↔
      Htarget - δ ⟨K - (k.1 + 1), by omega⟩ ≤ popHypervolume r Φ P := by
  have hmono_δ := (isHVGapPartition_iff.mp hδ).2.2.monotone; rw [hvBandLevel_def]
  let S : Finset (Fin K) := @Finset.filter (Fin K)
    (fun j : Fin K ↦ Htarget - δ ⟨K - (j.1 + 1), by omega⟩ ≤ popHypervolume r Φ P)
    (Classical.decPred _) Finset.univ
  change k.1 + 1 ≤ S.card ↔ Htarget - δ ⟨K - (k.1 + 1), by omega⟩ ≤ popHypervolume r Φ P
  refine ⟨fun hcard ↦ ?_, fun hk_le ↦ (Fin.card_Iic k) ▸ Finset.card_le_card fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
  · by_contra hnot
    have hsub : S ⊆ Finset.Iio k := fun j hj ↦ by
      rw [Finset.mem_Iio, Fin.lt_def]; by_contra hge
      have hkj : k.1 ≤ j.1 := not_lt.mp hge
      have hle : δ ⟨K - (j.1 + 1), by omega⟩ ≤ δ ⟨K - (k.1 + 1), by omega⟩ :=
        hmono_δ (Fin.mk_le_mk.mpr (by omega))
      exact hnot ((by linarith : Htarget - δ ⟨K - (k.1 + 1), by omega⟩ ≤
        Htarget - δ ⟨K - (j.1 + 1), by omega⟩).trans (Finset.mem_filter.mp hj).2)
    have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio k); omega
  · have hjk : j.1 ≤ k.1 := Fin.le_def.mp (Finset.mem_Iic.mp hj)
    have hle : δ ⟨K - (k.1 + 1), by omega⟩ ≤ δ ⟨K - (j.1 + 1), by omega⟩ :=
      hmono_δ (Fin.mk_le_mk.mpr (by omega))
    linarith
/-- When $K \ge 1$ and `IsHVGapPartition δ Hspan`, $\ell^{\mathrm{HV}}(P) = K$ iff
$P \in \mathrm{hvTargetSet}\,r\,\Phi\,H_{\mathrm{target}}$. -/
theorem hvBandLevel_eq_iff_mem_hvTargetSet [NeZero K] {r : Fin d → ℝ} {Φ : X → Fin d → ℝ}
    {Htarget Hspan : ℝ} {δ : Fin (K + 1) → ℝ} (hδ : IsHVGapPartition δ Hspan)
    (P : Population X N) :
    hvBandLevel r Φ Htarget δ P = K ↔ P ∈ hvTargetSet (N := N) r Φ Htarget := by
  have hpos : 0 < K := NeZero.pos K
  have hle_iff : K ≤ hvBandLevel r Φ Htarget δ P ↔
      Htarget - δ ⟨K - K, by omega⟩ ≤ popHypervolume r Φ P := by
    simpa [Nat.sub_add_cancel hpos] using succ_le_hvBandLevel_iff (r := r) (Φ := Φ)
      (Htarget := Htarget) hδ ⟨K - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hδ0 : δ ⟨K - K, by omega⟩ = 0 := by
    rw [show (⟨K - K, by omega⟩ : Fin (K + 1)) = 0 by ext; simp, (isHVGapPartition_iff.mp hδ).1]
  rw [hδ0, sub_zero, ← mem_hvTargetSet_iff] at hle_iff
  exact ⟨fun h ↦ hle_iff.mp h.ge,
    fun h ↦ le_antisymm (hvBandLevel_le r Φ Htarget δ P) (hle_iff.mpr h)⟩
/-- Active (inhabited) hypervolume bands $k < K$ at or above $\ell^{\mathrm{HV}}(P_0)$. -/
noncomputable def hvActiveBands (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (P₀ : Population X N) : Finset (Fin K) :=
  @Finset.filter (Fin K) (fun k : Fin K ↦ hvBandLevel r Φ Htarget δ P₀ ≤ k.1 ∧
    ∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1) (Classical.decPred _) Finset.univ
lemma hvActiveBands_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (P₀ : Population X N) : hvActiveBands r Φ Htarget δ P₀ =
      @Finset.filter (Fin K) (fun k : Fin K ↦ hvBandLevel r Φ Htarget δ P₀ ≤ k.1 ∧
        ∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1)
        (Classical.decPred _) Finset.univ := (rfl)
@[simp, grind =] lemma mem_hvActiveBands_iff {r : Fin d → ℝ} {Φ : X → Fin d → ℝ}
    {Htarget : ℝ} {δ : Fin (K + 1) → ℝ} {P₀ : Population X N} {k : Fin K} :
    k ∈ hvActiveBands r Φ Htarget δ P₀ ↔ hvBandLevel r Φ Htarget δ P₀ ≤ k.1 ∧
      ∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1 := by
  rw [hvActiveBands_def]
  exact (@Finset.mem_filter (Fin K) _ (Classical.decPred _) Finset.univ k).trans
    (and_iff_right (Finset.mem_univ k))
/-- Active bands form a subset of all bands at or above $\ell^{\mathrm{HV}}(P_0)$. -/
theorem hvActiveBands_subset_filter (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (P₀ : Population X N) : hvActiveBands r Φ Htarget δ P₀ ⊆
      Finset.univ.filter (fun k : Fin K ↦ hvBandLevel r Φ Htarget δ P₀ ≤ k.1) := fun k hk ↦
  Finset.mem_filter.mpr ⟨Finset.mem_univ k, (mem_hvActiveBands_iff.mp hk).1⟩

/-- Hitting time $\tau^{\mathrm{HV}}$ of `hvTargetSet r Φ Htarget`. -/
noncomputable def hvHittingTime {Ω : Type*} (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (Pseq : ℕ → Ω → Population X N) : Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter Pseq (hvTargetSet (N := N) r Φ Htarget) 0
lemma hvHittingTime_def {Ω : Type*} (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (Pseq : ℕ → Ω → Population X N) : hvHittingTime r Φ Htarget Pseq =
      MeasureTheory.hittingAfter Pseq (hvTargetSet (N := N) r Φ Htarget) 0 := (rfl)
@[simp] lemma hvHittingTime_apply {Ω : Type*} (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (Pseq : ℕ → Ω → Population X N) (ω : Ω) : hvHittingTime r Φ Htarget Pseq ω =
      MeasureTheory.hittingAfter Pseq (hvTargetSet (N := N) r Φ Htarget) 0 ω := (rfl)
/-- Sojourn time $|\{t \in \mathbb{N} : \ell^{\mathrm{HV}}(P_t(\omega)) = j\}|$ at band $j$. -/
noncomputable def hvLevelSojourn {Ω : Type*} (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (Pseq : ℕ → Ω → Population X N) (j : ℕ) (ω : Ω) : ℕ∞ :=
  {t : ℕ | hvBandLevel r Φ Htarget δ (Pseq t ω) = j}.encard
lemma hvLevelSojourn_def {Ω : Type*} (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (Pseq : ℕ → Ω → Population X N) (j : ℕ) :
    hvLevelSojourn r Φ Htarget δ Pseq j =
      fun ω ↦ {t : ℕ | hvBandLevel r Φ Htarget δ (Pseq t ω) = j}.encard := (rfl)
@[simp] lemma hvLevelSojourn_apply {Ω : Type*} (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (Pseq : ℕ → Ω → Population X N) (j : ℕ) (ω : Ω) :
    hvLevelSojourn r Φ Htarget δ Pseq j ω =
      {t : ℕ | hvBandLevel r Φ Htarget δ (Pseq t ω) = j}.encard := (rfl)
/-- Repaired single-molecule replacement escape set at band $k < K$: molecules $y \in X$ for which
some size-$N$ population $Q \subseteq P \cup \{y\}$ meets threshold $H_{\mathrm{target}} -
\delta_{K - (k + 1)}$. -/
def hvReplacementEscapeSet (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ) (δ : Fin (K + 1) → ℝ)
    (k : Fin K) (P : Population X N) : Set X :=
  {y : X | ∃ Q : Population X N, (Q : Set X) ⊆ insert y (P : Set X) ∧
    Htarget - δ ⟨K - (k.1 + 1), by omega⟩ ≤ popHypervolume r Φ Q}
lemma hvReplacementEscapeSet_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (k : Fin K) (P : Population X N) :
    hvReplacementEscapeSet r Φ Htarget δ k P =
      {y : X | ∃ Q : Population X N, (Q : Set X) ⊆ insert y (P : Set X) ∧
        Htarget - δ ⟨K - (k.1 + 1), by omega⟩ ≤ popHypervolume r Φ Q} := (rfl)
@[simp, grind =] lemma mem_hvReplacementEscapeSet_iff {r : Fin d → ℝ} {Φ : X → Fin d → ℝ}
    {Htarget : ℝ} {δ : Fin (K + 1) → ℝ} {k : Fin K} {P : Population X N} {y : X} :
    y ∈ hvReplacementEscapeSet r Φ Htarget δ k P ↔
      ∃ Q : Population X N, (Q : Set X) ⊆ insert y (P : Set X) ∧
        Htarget - δ ⟨K - (k.1 + 1), by omega⟩ ≤ popHypervolume r Φ Q := (Iff.rfl)
/-- If any batch proposal $c_i$ lies in `hvReplacementEscapeSet r Φ Htarget δ k P` and
`IsHVTopN r Φ P c P'`, then `P'` reaches band level at least $k + 1$. -/
theorem hvBandLevel_ge_succ_of_isHVTopN {r : Fin d → ℝ} {Φ : X → Fin d → ℝ} {Htarget Hspan : ℝ}
    {δ : Fin (K + 1) → ℝ} (hδ : IsHVGapPartition δ Hspan) {P P' : Population X N} {c : Fin M → X}
    (hsel : IsHVTopN r Φ P c P') {k : Fin K} {i : Fin M}
    (hi : c i ∈ hvReplacementEscapeSet r Φ Htarget δ k P) :
    k.1 + 1 ≤ hvBandLevel r Φ Htarget δ P' := by
  obtain ⟨Q, hQsub, hQhv⟩ := mem_hvReplacementEscapeSet_iff.mp hi
  have hQ_range : (Q : Set X) ⊆ (P : Set X) ∪ Set.range c := fun x hx ↦
    (Set.mem_insert_iff.mp (hQsub hx)).elim (fun h ↦ Set.mem_union_right _ ⟨i, h.symm⟩)
      (Set.mem_union_left _)
  exact (succ_le_hvBandLevel_iff hδ k).mpr (hQhv.trans ((isHVTopN_iff.mp hsel).2 Q hQ_range))
/-- Worst-case single-proposal hypervolume escape probability $q_k^{\mathrm{HV}}$ at band $k < K$
for a history-dependent proposal kernel family `F`. -/
noncomputable def hvFullSingleEscapeProb (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X)) (k : Fin K) : ℝ :=
  sInf {q : ℝ | ∃ (t : ℕ) (h : Fin (t + 1) → Population X N),
    hvBandLevel r Φ Htarget δ (h (Fin.last t)) = k.1 ∧
      q = pmfSetProb (F t h (h (Fin.last t)))
        (hvReplacementEscapeSet r Φ Htarget δ k (h (Fin.last t)))}
lemma hvFullSingleEscapeProb_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X)) (k : Fin K) :
    hvFullSingleEscapeProb r Φ Htarget δ F k =
      sInf {q : ℝ | ∃ (t : ℕ) (h : Fin (t + 1) → Population X N),
        hvBandLevel r Φ Htarget δ (h (Fin.last t)) = k.1 ∧
          q = pmfSetProb (F t h (h (Fin.last t)))
            (hvReplacementEscapeSet r Φ Htarget δ k (h (Fin.last t)))} := (rfl)
/-- Batch hypervolume escape probability $p_k^{\mathrm{HV}} = 1 - (1 - q_k^{\mathrm{HV}})^M$. -/
noncomputable def hvFullBatchEscapeProb (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X)) (M : ℕ)
    (k : Fin K) : ℝ := batchEscapeProb (hvFullSingleEscapeProb r Φ Htarget δ F k) M
lemma hvFullBatchEscapeProb_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X)) (M : ℕ)
    (k : Fin K) : hvFullBatchEscapeProb r Φ Htarget δ F M k =
      batchEscapeProb (hvFullSingleEscapeProb r Φ Htarget δ F k) M := (rfl)
@[simp] lemma hvFullBatchEscapeProb_apply (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X)) (M : ℕ)
    (k : Fin K) : hvFullBatchEscapeProb r Φ Htarget δ F M k =
      batchEscapeProb (hvFullSingleEscapeProb r Φ Htarget δ F k) M := (rfl)
lemma hvFullSingleEscapeProb_nonneg (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X)) (k : Fin K) :
    0 ≤ hvFullSingleEscapeProb r Φ Htarget δ F k :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hq⟩ ↦ hq ▸ pmfSetProb_nonneg _ _
lemma hvFullSingleEscapeProb_le_pmfSetProb (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X)) (k : Fin K) (t : ℕ)
    {h : Fin (t + 1) → Population X N} (hh : hvBandLevel r Φ Htarget δ (h (Fin.last t)) = k.1) :
    hvFullSingleEscapeProb r Φ Htarget δ F k ≤
      pmfSetProb (F t h (h (Fin.last t)))
        (hvReplacementEscapeSet r Φ Htarget δ k (h (Fin.last t))) :=
  csInf_le ⟨0, fun _ ⟨_, _, _, hq⟩ ↦ hq ▸ pmfSetProb_nonneg _ _⟩ ⟨t, h, hh, rfl⟩
private lemma hvFullSingleEscapeProb_eq_zero_of_not_inh (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    (Htarget : ℝ) (δ : Fin (K + 1) → ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X)) {k : Fin K}
    (hne : ¬ ∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1) :
    hvFullSingleEscapeProb r Φ Htarget δ F k = 0 := by
  rw [hvFullSingleEscapeProb_def, show {q : ℝ | ∃ (t : ℕ) (h : Fin (t + 1) → Population X N),
      hvBandLevel r Φ Htarget δ (h (Fin.last t)) = k.1 ∧
        q = pmfSetProb (F t h (h (Fin.last t)))
          (hvReplacementEscapeSet r Φ Htarget δ k (h (Fin.last t)))} = ∅ by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun t h hh _ ↦ hne ⟨h (Fin.last t), hh⟩, Real.sInf_empty]
lemma hvFullSingleEscapeProb_le_one (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X)) (k : Fin K) :
    hvFullSingleEscapeProb r Φ Htarget δ F k ≤ 1 := by
  by_cases hne : ∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1
  · obtain ⟨P, hP⟩ := hne
    exact (hvFullSingleEscapeProb_le_pmfSetProb r Φ Htarget δ F k 0 (h := fun _ ↦ P) hP).trans
      (pmfSetProb_le_one _ _)
  · rw [hvFullSingleEscapeProb_eq_zero_of_not_inh r Φ Htarget δ F hne]; norm_num
/-- Under uniform floor $\alpha > 0$ and replacement attainability, every inhabited band $k < K$
satisfies $\alpha \le q_k^{\mathrm{HV}}$. -/
theorem le_hvFullSingleEscapeProb_of_uniformFloor [Finite X] (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    (Htarget : ℝ) (δ : Fin (K + 1) → ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X)) {α : ℝ}
    (hpos : ∀ t h, HasUniformFloor α (F t h (h (Fin.last t)))) {k : Fin K}
    (hk_inh : ∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1)
    (hatt : ∀ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1 →
      (hvReplacementEscapeSet r Φ Htarget δ k P).Nonempty) :
    α ≤ hvFullSingleEscapeProb r Φ Htarget δ F k := by
  obtain ⟨P₀, hP₀⟩ := hk_inh; rw [hvFullSingleEscapeProb_def]
  refine le_csInf ⟨pmfSetProb (F 0 (fun _ ↦ P₀) P₀)
    (hvReplacementEscapeSet r Φ Htarget δ k P₀), 0, fun _ ↦ P₀, hP₀, rfl⟩ ?_
  rintro _ ⟨t, h, hh, rfl⟩; obtain ⟨y, hy⟩ := hatt (h (Fin.last t)) hh
  have h1 : (1 : ℝ) ≤ (Set.ncard (hvReplacementEscapeSet r Φ Htarget δ k (h (Fin.last t))) : ℝ) :=
    by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hy⟩
  exact ((mul_one α).symm.trans_le (mul_le_mul_of_nonneg_left h1 (hpos t h).pos.le)).trans
    (mul_ncard_le_pmfSetProb (hpos t h) _)

private noncomputable def hvBandEmb (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (P : Population X N) : Population (Fin (K + 1)) 1 :=
  ⟨{⟨hvBandLevel r Φ Htarget δ P, Nat.lt_succ_of_le (hvBandLevel_le r Φ Htarget δ P)⟩},
    Finset.card_singleton _⟩

private lemma hvBandEmb_level_eq (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (P : Population X N) :
    levelNat (fun j : Fin (K + 1) ↦ (j.1 : ℝ)) 0 (hvBandEmb r Φ Htarget δ P) =
      hvBandLevel r Φ Htarget δ P := by
  let φK : Fin (K + 1) → ℝ := fun j ↦ (j.1 : ℝ)
  have hnum : numLevels φK = K + 1 := by
    rw [numLevels_def, fitnessImage_def, Finset.card_image_of_injective _
      (fun a b h ↦ Fin.ext (Nat.cast_injective h)), Finset.card_univ, Fintype.card_fin]
  have hval : ∀ j : Fin (numLevels φK), levelVal φK j = (j.1 : ℝ) := fun j ↦ by
    have huniq := Finset.orderEmbOfFin_unique (s := fitnessImage φK) (rfl : (fitnessImage φK).card =
      numLevels φK) (f := fun i : Fin (numLevels φK) ↦ (i.1 : ℝ))
      (fun i ↦ mem_fitnessImage_iff.mpr ⟨Fin.cast hnum i, rfl⟩) (fun _ _ h ↦ Nat.cast_lt.mpr h)
    rw [levelVal_def]; exact (congrFun huniq j).symm
  have hopt : optimalFitness φK = (K : ℝ) := le_antisymm
    (optimalFitness_le_iff.mpr fun j ↦ by
      change (j.1 : ℝ) ≤ (K : ℝ); exact_mod_cast Nat.le_of_lt_succ j.2)
    (le_optimalFitness φK (Fin.last K))
  have htarg : (targetLevel φK 0).1 = K := by
    have hle := targetLevel_le_iff φK (ε := 0) le_rfl (j := ⟨K, hnum.symm ▸ Nat.lt_succ_self K⟩)
    have h2 := optimalFitness_sub_le_levelVal_targetLevel φK (ε := 0) le_rfl
    rw [hopt, sub_zero, hval] at hle h2; exact le_antisymm (hle.mpr le_rfl) (by exact_mod_cast h2)
  have hrank : (eliteRank φK (hvBandEmb r Φ Htarget δ P)).1 = hvBandLevel r Φ Htarget δ P := by
    have h := levelVal_eliteRank φK (hvBandEmb r Φ Htarget δ P)
    rw [hval, eliteFitness_def] at h; simp only [hvBandEmb, Finset.sup'_singleton, φK] at h
    exact Nat.cast_injective h
  rw [levelNat_def, level_def]
  change min (targetLevel φK 0).1 (eliteRank φK (hvBandEmb r Φ Htarget δ P)).1 =
    hvBandLevel r Φ Htarget δ P
  rw [htarg, hrank, Nat.min_eq_right (hvBandLevel_le r Φ Htarget δ P)]
private lemma hittingAfter_hvBandLevel_eq [NeZero K] (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    (Htarget : ℝ) {Hspan : ℝ} {δ : Fin (K + 1) → ℝ} (hδ : IsHVGapPartition δ Hspan)
    (ω : ℕ → Population X N) :
    MeasureTheory.hittingAfter (fun t (_ : Unit) ↦ hvBandLevel r Φ Htarget δ (ω t))
        (Set.Ici K) 0 () =
      hvHittingTime r Φ Htarget (fun t (ω' : ℕ → Population X N) ↦ ω' t) ω := by
  have hmem (t : ℕ) : hvBandLevel r Φ Htarget δ (ω t) ∈ Set.Ici K ↔
      ω t ∈ hvTargetSet (N := N) r Φ Htarget := by
    rw [← hvBandLevel_eq_iff_mem_hvTargetSet hδ, Set.mem_Ici]
    exact ⟨fun h ↦ le_antisymm (hvBandLevel_le r Φ Htarget δ (ω t)) h, fun h ↦ h.ge⟩
  have hset : {i : ℕ | 0 ≤ i ∧ hvBandLevel r Φ Htarget δ (ω i) ∈ Set.Ici K} =
      {i : ℕ | 0 ≤ i ∧ ω i ∈ hvTargetSet (N := N) r Φ Htarget} := by ext t; simp [hmem]
  simp only [hvHittingTime_apply, MeasureTheory.hittingAfter_def]
  split_ifs with h1 h2 h2
  · rw [hset]
  · obtain ⟨j, hj0, hj⟩ := h1; exact absurd ⟨j, hj0, (hmem j).mp hj⟩ h2
  · obtain ⟨j, hj0, hj⟩ := h2; exact absurd ⟨j, hj0, (hmem j).mpr hj⟩ h1
  · rfl
/-- One-step probability lower bound for advancing to hypervolume band level $\ge k + 1$ under
`IsHVTopN`. -/
theorem stepPMF_toMeasure_hvBandLevel_ge_succ [Fintype X] (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    {Htarget Hspan : ℝ} {δ : Fin (K + 1) → ℝ} (hδ : IsHVGapPartition δ Hspan)
    (sel : Population X N → (Fin M → X) → Population X N) (P : Population X N)
    (hsel : ∀ c : Fin M → X, IsHVTopN r Φ P c (sel P c)) (p : PMF X) (k : Fin K) :
    ENNReal.ofReal (batchEscapeProb (pmfSetProb p (hvReplacementEscapeSet r Φ Htarget δ k P)) M) ≤
      (stepPMF M sel (fun _ ↦ p) P).toMeasure
        {P' : Population X N | k.1 + 1 ≤ hvBandLevel r Φ Htarget δ P'} := by
  let Esc := hvReplacementEscapeSet r Φ Htarget δ k P
  let S' : Set (Population X N) := {P' : Population X N | k.1 + 1 ≤ hvBandLevel r Φ Htarget δ P'}
  have hsub : sel P ⁻¹' S'ᶜ ⊆ {c : Fin M → X | ∀ i : Fin M, c i ∉ Esc} := fun c hc i hci ↦
    (Set.mem_compl_iff _ _).mp hc (hvBandLevel_ge_succ_of_isHVTopN hδ (hsel c) hci)
  have hcompl : (stepPMF M sel (fun _ ↦ p) P).toMeasure S' =
      1 - (stepPMF M sel (fun _ ↦ p) P).toMeasure S'ᶜ :=
    ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
      (by rw [measure_add_measure_compl MeasurableSet.of_discrete, measure_univ])
  have hle_compl : (stepPMF M sel (fun _ ↦ p) P).toMeasure S'ᶜ ≤
      ENNReal.ofReal ((1 - pmfSetProb p Esc) ^ M) := by
    calc (stepPMF M sel (fun _ ↦ p) P).toMeasure S'ᶜ
        = (prodPMF (fun _ : Fin M ↦ p)).toOuterMeasure (sel P ⁻¹' S'ᶜ) := by
          rw [stepPMF_def, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
      _ ≤ (prodPMF (fun _ : Fin M ↦ p)).toOuterMeasure {c : Fin M → X | ∀ i : Fin M, c i ∉ Esc} :=
          (prodPMF (fun _ : Fin M ↦ p)).toOuterMeasure.mono hsub
      _ = ENNReal.ofReal ((1 - pmfSetProb p Esc) ^ M) := by
          rw [prodPMF_outer_forall_notMem, ← ofReal_pmfSetProb p Esc, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_sub 1 (pmfSetProb_nonneg p _),
            ← ENNReal.ofReal_pow (sub_nonneg.mpr (pmfSetProb_le_one p _))]
  rw [batchEscapeProb_def, hcompl,
    ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr (pmfSetProb_le_one p _)) M),
    ENNReal.ofReal_one]
  exact tsub_le_tsub_left hle_compl 1
private theorem hv_band_sojourn_le [Fintype X]
    (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) {Htarget Hspan : ℝ} {δ : Fin (K + 1) → ℝ}
    (hδ : IsHVGapPartition δ Hspan) {P₀ : Population X N}
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsHVTopN r Φ P c (sel P c)) {p_k : ℝ} (hp0 : 0 < p_k) (hp1 : p_k ≤ 1)
    (hae_mono : ∀ᵐ ω ∂(adaptivePathLaw (Measure.dirac P₀) F M sel),
      Monotone (fun t ↦ levelNat (fun j : Fin (K + 1) ↦ (j.1 : ℝ)) 0
        (hvBandEmb r Φ Htarget δ (ω t))))
    (k : Fin K) (hle_p : ∀ (t : ℕ) (h : Fin (t + 1) → Population X N),
      hvBandLevel r Φ Htarget δ (h (Fin.last t)) = k.1 →
      p_k ≤ batchEscapeProb (pmfSetProb (F t h (h (Fin.last t)))
        (hvReplacementEscapeSet r Φ Htarget δ k (h (Fin.last t)))) M) :
    let μ := adaptivePathLaw (Measure.dirac P₀) F M sel
    let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
    (∀ s : ℕ, μ.real {ω | (s : ℕ∞) < hvLevelSojourn r Φ Htarget δ Pseq k.1 ω} ≤ (1 - p_k) ^ s) ∧
      (∀ᵐ ω ∂μ, hvLevelSojourn r Φ Htarget δ Pseq k.1 ω < ⊤) ∧
      Integrable (fun ω ↦ ((hvLevelSojourn r Φ Htarget δ Pseq k.1 ω).toNat : ℝ)) μ ∧
      (∫ ω, ((hvLevelSojourn r Φ Htarget δ Pseq k.1 ω).toNat : ℝ) ∂μ ≤ 1 / p_k) := by
  let μ := adaptivePathLaw (Measure.dirac P₀) F M sel
  let Qseq : ℕ → (ℕ → Population X N) → Population (Fin (K + 1)) 1 :=
    fun t ω ↦ hvBandEmb r Φ Htarget δ (ω t)
  let φK : Fin (K + 1) → ℝ := fun j ↦ (j.1 : ℝ)
  have hQ_adapt : Adapted Filtration.piLE Qseq :=
    fun t ↦ (Measurable.of_discrete (f := hvBandEmb r Φ Htarget δ)).comp (Filtration.adapted_piLE t)
  have hstep : ∀ (t₀ s : ℕ) (B : Set (ℕ → Population X N)),
      MeasurableSet[Filtration.piLE (t₀ + s)] B →
      B ⊆ {ω | levelHittingTime φK 0 Qseq k.1 ω = (t₀ : WithTop ℕ) ∧
        levelNat φK 0 (Qseq (t₀ + s) ω) = k.1} →
      μ.real (B ∩ {ω | levelNat φK 0 (Qseq (t₀ + s + 1) ω) ≤ k.1}) ≤ (1 - p_k) * μ.real B := by
    intro t₀ s B hB hBsub
    let C_stay : Set (Population X N) := {P' | hvBandLevel r Φ Htarget δ P' ≤ k.1}
    rw [show {ω : ℕ → Population X N | levelNat φK 0 (Qseq (t₀ + s + 1) ω) ≤ k.1} =
        (fun ω ↦ ω (t₀ + s + 1)) ⁻¹' C_stay by ext ω; simp [C_stay, Qseq, φK, hvBandEmb_level_eq]]
    refine adaptivePathLaw_inter_succ_le_real (Measure.dirac P₀) F sel (t₀ + s) hB C_stay
      (sub_nonneg.mpr hp1) fun ω hωB ↦ ?_
    have hlev : hvBandLevel r Φ Htarget δ (ω (t₀ + s)) = k.1 := by
      simpa [Qseq, φK, hvBandEmb_level_eq] using (hBsub hωB).2
    let hist : Fin (t₀ + s + 1) → Population X N := fun i ↦ ω i.1
    let p := F (t₀ + s) hist (ω (t₀ + s))
    have hc : (stepPMF M sel (fun _ ↦ p) (ω (t₀ + s))).toMeasure C_stay =
        1 - (stepPMF M sel (fun _ ↦ p) (ω (t₀ + s))).toMeasure
          {P' | k.1 + 1 ≤ hvBandLevel r Φ Htarget δ P'} := by
      rw [show C_stay = ({P' | k.1 + 1 ≤ hvBandLevel r Φ Htarget δ P'})ᶜ by ext P'; simp [C_stay]]
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
        (by rw [add_comm, measure_add_measure_compl MeasurableSet.of_discrete, measure_univ])
    rw [show stepPMF M sel (F (t₀ + s) hist) (ω (t₀ + s)) =
        stepPMF M sel (fun _ ↦ p) (ω (t₀ + s)) by simp [stepPMF_def, p],
      hc, ENNReal.ofReal_sub 1 hp0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left ((ENNReal.ofReal_le_ofReal (hle_p (t₀ + s) hist hlev)).trans
      (stepPMF_toMeasure_hvBandLevel_ge_succ r Φ hδ sel (ω (t₀ + s)) (hsel (ω (t₀ + s))) p k)) 1
  have hsum : Summable (fun s : ℕ ↦ ∏ _j ∈ Finset.range s, (1 - p_k)) := by
    simp_rw [Finset.prod_const, Finset.card_range]
    exact summable_geometric_of_lt_one (sub_nonneg.mpr hp1) (by linarith)
  obtain ⟨htail, hae, hint, hle⟩ :=
    inhomogeneous_sojourn_le μ Filtration.piLE φK 0 Qseq hQ_adapt k.1
      hae_mono (fun _ ↦ p_k) (fun _ ↦ ⟨hp0.le, hp1⟩) hsum hstep
  simp only [levelSojourn_apply, Qseq, φK, hvBandEmb_level_eq,
    Finset.prod_const, Finset.card_range] at htail hae hint hle
  exact ⟨htail, hae, hint, hle.trans_eq (by
    rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hp1) (by linarith), one_div]; ring_nf)⟩

/-- Repaired multi-objective convergence and layered hitting-time bound on
`adaptivePathLaw`: a.s.\ monotonicity and absorption, per-band $(1-\beta)^s$ and hitting-time
$K(1-\beta)^{\lfloor T/K \rfloor}$ tails, a.s.\ finiteness, integrability, positive active-band
batch escape probabilities, and $\mathbb{E}[\tau^{\mathrm{HV}} \mid P_0] \le
\sum_{k \in \mathrm{active}} 1 / (1 - (1 - q_k^{\mathrm{HV}})^M)$. -/
theorem hv_conv_and_htb [Fintype X] [Nonempty X] [NeZero K] (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    {Htarget Hspan α : ℝ} {δ : Fin (K + 1) → ℝ} (hδ : IsHVGapPartition δ Hspan) (hM : 1 ≤ M)
    (P₀ : Population X N) (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsHVTopN r Φ P c (sel P c))
    (hpos : ∀ t h, HasUniformFloor α (F t h (h (Fin.last t))))
    (hatt : ∀ (k : Fin K) (P : Population X N), hvBandLevel r Φ Htarget δ P = k.1 →
      (hvReplacementEscapeSet r Φ Htarget δ k P).Nonempty) :
    let μ := adaptivePathLaw (Measure.dirac P₀) F M sel
    let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
    let β : ℝ := batchEscapeProb α M
    0 < β ∧ β ≤ 1 ∧
      (∀ᵐ ω ∂μ, Monotone (fun t ↦ popHypervolume r Φ (ω t)) ∧
        Monotone (fun t ↦ hvBandLevel r Φ Htarget δ (ω t)) ∧
        ∀ t s : ℕ, t ≤ s → ω t ∈ hvTargetSet (N := N) r Φ Htarget →
          ω s ∈ hvTargetSet (N := N) r Φ Htarget) ∧
      (∀ (k : Fin K) (s : ℕ),
        μ.real {ω | (s : ℕ∞) < hvLevelSojourn r Φ Htarget δ Pseq k.1 ω} ≤ (1 - β) ^ s) ∧
      (∀ T : ℕ, μ.real {ω | (T : WithTop ℕ) < hvHittingTime r Φ Htarget Pseq ω} ≤
        (K : ℝ) * (1 - β) ^ (T / K)) ∧
      (∀ᵐ ω ∂μ, hvHittingTime r Φ Htarget Pseq ω < ⊤) ∧
      Integrable (fun ω ↦ (ENat.toNat (hvHittingTime r Φ Htarget Pseq ω) : ℝ)) μ ∧
      (∀ k ∈ hvActiveBands r Φ Htarget δ P₀, 0 < hvFullBatchEscapeProb r Φ Htarget δ F M k) ∧
      (∫ ω, (ENat.toNat (hvHittingTime r Φ Htarget Pseq ω) : ℝ) ∂μ ≤
        ∑ k ∈ hvActiveBands r Φ Htarget δ P₀, 1 / hvFullBatchEscapeProb r Φ Htarget δ F M k) ∧
      (∑ k ∈ hvActiveBands r Φ Htarget δ P₀, 1 / hvFullBatchEscapeProb r Φ Htarget δ F M k =
        ∑ k ∈ hvActiveBands r Φ Htarget δ P₀,
          1 / (1 - (1 - hvFullSingleEscapeProb r Φ Htarget δ F k) ^ M)) := by
  let μ := adaptivePathLaw (Measure.dirac P₀) F M sel
  let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
  let Qseq : ℕ → (ℕ → Population X N) → Population (Fin (K + 1)) 1 :=
    fun t ω ↦ hvBandEmb r Φ Htarget δ (ω t)
  let φK : Fin (K + 1) → ℝ := fun j ↦ (j.1 : ℝ); let β : ℝ := batchEscapeProb α M
  have hfloor₀ := hpos 0 (fun _ ↦ P₀)
  have hα1 : α ≤ 1 := hfloor₀.le_inv_card.trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := X)))
  have hβ0 : 0 < β := batchEscapeProb_pos hfloor₀.pos hα1 hM
  have hβ1 : β ≤ 1 := batchEscapeProb_le_one hα1 M
  have hae_init : ∀ᵐ ω ∂μ, ω 0 = P₀ := by
    rw [ae_iff, show μ {ω : ℕ → Population X N | ¬ ω 0 = P₀} = (μ.map (fun ω ↦ ω 0)) {P₀}ᶜ by
      rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]; rfl,
      adaptivePathLaw_map_eval_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
  have hae_mono_all : ∀ᵐ ω ∂μ, Monotone (fun t ↦ popHypervolume r Φ (ω t)) ∧
      Monotone (fun t ↦ hvBandLevel r Φ Htarget δ (ω t)) ∧
      ∀ t s : ℕ, t ≤ s → ω t ∈ hvTargetSet (N := N) r Φ Htarget →
        ω s ∈ hvTargetSet (N := N) r Φ Htarget := by
    filter_upwards [ae_all_iff.mpr
      (ae_popHypervolume_mono_adaptivePathLaw r Φ (Measure.dirac P₀) F sel hsel)] with ω hω
    have hm_hv := monotone_nat_of_le_succ hω
    exact ⟨hm_hv, fun _ _ hts ↦ hvBandLevel_mono_of_le (hm_hv hts),
      fun _ _ hts ht ↦ ht.trans (hm_hv hts)⟩
  have hae_mono_Q : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φK 0 (Qseq t ω)) :=
    hae_mono_all.mono fun _ hω ↦ by simpa only [Qseq, φK, hvBandEmb_level_eq] using hω.2.1
  have hsoj_zero : ∀ {k : Fin K},
      (¬ ∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1) →
      ∀ ω, hvLevelSojourn r Φ Htarget δ Pseq k.1 ω = 0 := fun hinh ω ↦ by
    rw [hvLevelSojourn_apply, Set.encard_eq_zero]
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ hinh ⟨Pseq t ω, h⟩
  have hper_band : ∀ k : Fin K,
      (∀ s : ℕ, μ.real {ω | (s : ℕ∞) < hvLevelSojourn r Φ Htarget δ Pseq k.1 ω} ≤ (1 - β) ^ s) ∧
      (∀ᵐ ω ∂μ, hvLevelSojourn r Φ Htarget δ Pseq k.1 ω < ⊤) ∧
      Integrable (fun ω ↦ ((hvLevelSojourn r Φ Htarget δ Pseq k.1 ω).toNat : ℝ)) μ ∧
      ((∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1) →
        0 < hvFullBatchEscapeProb r Φ Htarget δ F M k ∧
        ∫ ω, ((hvLevelSojourn r Φ Htarget δ Pseq k.1 ω).toNat : ℝ) ∂μ ≤
          1 / hvFullBatchEscapeProb r Φ Htarget δ F M k) := fun k ↦ by
    by_cases hinh : ∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1
    · have hα_qk := le_hvFullSingleEscapeProb_of_uniformFloor r Φ Htarget δ F hpos hinh (hatt k)
      have hqk1 := hvFullSingleEscapeProb_le_one r Φ Htarget δ F k
      have hpk_ge : β ≤ hvFullBatchEscapeProb r Φ Htarget δ F M k :=
        batchEscapeProb_mono hα_qk hqk1 M
      obtain ⟨htail_k, hae_k, hint_k, hle_k⟩ := hv_band_sojourn_le r Φ hδ F sel hsel
        (hβ0.trans_le hpk_ge) (batchEscapeProb_le_one hqk1 M) hae_mono_Q k fun t _ hh ↦
        batchEscapeProb_mono (hvFullSingleEscapeProb_le_pmfSetProb r Φ Htarget δ F k t hh)
          (pmfSetProb_le_one _ _) M
      refine ⟨fun s ↦ (htail_k s).trans (pow_le_pow_left₀
        (sub_nonneg.mpr (batchEscapeProb_le_one hqk1 M)) ?_ s), hae_k, hint_k,
        fun _ ↦ ⟨hβ0.trans_le hpk_ge, hle_k⟩⟩
      have hpk' := hpk_ge; rw [hvFullBatchEscapeProb_apply] at hpk'; linarith
    · have hzero := hsoj_zero hinh
      refine ⟨fun s ↦ by
        simp only [hzero, not_lt_zero, Set.ofPred_false, measureReal_empty]; positivity,
        Filter.Eventually.of_forall fun ω ↦ by rw [hzero ω]; exact WithTop.coe_lt_top 0,
        by simp_rw [hzero, ENat.toNat_zero, Nat.cast_zero]; exact integrable_zero _ _ μ,
        fun h ↦ absurd h hinh⟩
  have hae_fin : ∀ᵐ ω ∂μ, hvHittingTime r Φ Htarget Pseq ω < ⊤ := by
    filter_upwards [hae_mono_all, ae_all_iff.mpr fun k ↦ (hper_band k).2.1] with ω _ hsoj
    by_contra htop
    have hlt_K (t : ℕ) : hvBandLevel r Φ Htarget δ (ω t) < K := by
      have hnot := MeasureTheory.hittingAfter_eq_top_iff.mp (top_unique (not_lt.mp htop)) t
        (Nat.zero_le t)
      rw [← hvBandLevel_eq_iff_mem_hvTargetSet hδ] at hnot
      exact lt_of_le_of_ne (hvBandLevel_le r Φ Htarget δ (ω t)) hnot
    exact Set.infinite_univ ((Set.finite_iUnion fun k : Fin K ↦
      Set.encard_lt_top_iff.mp (hsoj k)).subset fun t _ ↦
        Set.mem_iUnion.mpr ⟨⟨hvBandLevel r Φ Htarget δ (ω t), hlt_K t⟩, rfl⟩)
  have htail_T : ∀ T : ℕ, μ.real {ω | (T : WithTop ℕ) < hvHittingTime r Φ Htarget Pseq ω} ≤
      (K : ℝ) * (1 - β) ^ (T / K) := fun T ↦ by
    have hsub_ae : {ω | (T : WithTop ℕ) < hvHittingTime r Φ Htarget Pseq ω} ≤ᵐ[μ]
        ⋃ k : Fin K, {ω | ((T / K : ℕ) : ℕ∞) < hvLevelSojourn r Φ Htarget δ Pseq k.1 ω} := by
      filter_upwards [hae_fin, hae_mono_all] with ω hfin hω
      change (T : WithTop ℕ) < hvHittingTime r Φ Htarget Pseq ω →
        ω ∈ ⋃ k : Fin K, {ω' | ((T / K : ℕ) : ℕ∞) < hvLevelSojourn r Φ Htarget δ Pseq k.1 ω'}
      intro hT
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
      have hT_nat : T < ENat.toNat (hvHittingTime r Φ Htarget Pseq ω) := by
        rw [← hn] at hT ⊢; exact WithTop.coe_lt_coe.mp hT
      have hht := hittingAfter_hvBandLevel_eq r Φ Htarget hδ ω
      have hsum_soj := hittingAfter_eq_sum_sojourn (L := fun t ↦ hvBandLevel r Φ Htarget δ (ω t))
        hω.2.1 (K := K) (hht.symm ▸ hfin)
      rw [hht] at hsum_soj; by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
      have hle_sum : (ENat.toNat (hvHittingTime r Φ Htarget Pseq ω) : ℕ∞) ≤
          ∑ _k ∈ Finset.Ico (hvBandLevel r Φ Htarget δ (ω 0)) K, ((T / K : ℕ) : ℕ∞) :=
        hsum_soj ▸ Finset.sum_le_sum fun k hk ↦ hnot ⟨k, (Finset.mem_Ico.mp hk).2⟩
      have hcard_le : (Finset.Ico (hvBandLevel r Φ Htarget δ (ω 0)) K).card ≤ K := by
        rw [Nat.card_Ico]; omega
      rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_mul] at hle_sum
      have := (Nat.cast_le.mp hle_sum).trans (Nat.mul_le_mul_right _ hcard_le)
      have := Nat.mul_div_le T K; omega
    have hle_r := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
      ((measure_mono_ae hsub_ae).trans (measure_iUnion_fintype_le μ _))
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hle_r
    exact hle_r.trans ((Finset.sum_le_sum fun k _ ↦ (hper_band k).1 (T / K)).trans_eq (by simp))
  have hae_sum : (fun ω ↦ (ENat.toNat (hvHittingTime r Φ Htarget Pseq ω) : ℝ)) =ᵐ[μ]
      fun ω ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ hvBandLevel r Φ Htarget δ P₀ ≤ k.1),
        ((hvLevelSojourn r Φ Htarget δ Pseq k.1 ω).toNat : ℝ) := by
    filter_upwards [hae_init, hae_mono_all, hae_fin] with ω h0 hω hfin
    have hht := hittingAfter_hvBandLevel_eq r Φ Htarget hδ ω
    have hsum_enat := hittingAfter_eq_sum_sojourn (L := fun t ↦ hvBandLevel r Φ Htarget δ (ω t))
      hω.2.1 (K := K) (hht.symm ▸ hfin)
    rw [hht, h0] at hsum_enat
    have hfin_k : ∀ k ∈ Finset.Ico (hvBandLevel r Φ Htarget δ P₀) K,
        hvLevelSojourn r Φ Htarget δ Pseq k ω ≠ ⊤ := fun k hk htop ↦
      ENat.natCast_ne_top _ (hsum_enat ▸ top_unique (htop ▸
        Finset.single_le_sum (f := fun j ↦ hvLevelSojourn r Φ Htarget δ Pseq j ω)
          (fun _ _ ↦ bot_le) hk))
    have hnat : ENat.toNat (hvHittingTime r Φ Htarget Pseq ω) =
        ∑ k ∈ Finset.Ico (hvBandLevel r Φ Htarget δ P₀) K,
          (hvLevelSojourn r Φ Htarget δ Pseq k ω).toNat := by
      apply Nat.cast_injective (R := ℕ∞); rw [hsum_enat, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k hk ↦ (ENat.natCast_toNat (hfin_k k hk)).symm
    rw [hnat, Nat.cast_sum]
    refine (Finset.sum_nbij' (fun k : Fin K ↦ k.1) (fun n : ℕ ↦ Fin.ofNat K n)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
      (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Fin.ofNat, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hn).2]
          using (Finset.mem_Ico.mp hn).1⟩)
      (fun k _ ↦ by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt k.2])
      (fun n hn ↦ by simp [Fin.ofNat, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hn).2])
      (fun _ _ ↦ rfl)).symm
  let S_idx := Finset.univ.filter fun k : Fin K ↦ hvBandLevel r Φ Htarget δ P₀ ≤ k.1
  have hint_all (k : Fin K) (_ : k ∈ S_idx) := (hper_band k).2.2.1
  have hsum_eq : ∑ k ∈ hvActiveBands r Φ Htarget δ P₀,
      ∫ ω, ((hvLevelSojourn r Φ Htarget δ Pseq k.1 ω).toNat : ℝ) ∂μ =
      ∑ k ∈ S_idx, ∫ ω, ((hvLevelSojourn r Φ Htarget δ Pseq k.1 ω).toNat : ℝ) ∂μ :=
    Finset.sum_subset (hvActiveBands_subset_filter r Φ Htarget δ P₀) fun k hkf hka ↦ by
      simp_rw [hsoj_zero fun hinh ↦
        hka (mem_hvActiveBands_iff.mpr ⟨(Finset.mem_filter.mp hkf).2, hinh⟩),
        ENat.toNat_zero, Nat.cast_zero, integral_zero]
  refine ⟨hβ0, hβ1, hae_mono_all, fun k ↦ (hper_band k).1, htail_T, hae_fin,
    (integrable_finsetSum S_idx hint_all).congr hae_sum.symm,
    fun k hk ↦ ((hper_band k).2.2.2 (mem_hvActiveBands_iff.mp hk).2).1, ?_,
    by simp [batchEscapeProb_def]⟩
  rw [integral_congr_ae hae_sum, integral_finsetSum S_idx hint_all, ← hsum_eq]
  exact Finset.sum_le_sum fun k hk ↦ ((hper_band k).2.2.2 (mem_hvActiveBands_iff.mp hk).2).2

/-- Sliding window of the last $m$ populations extracted from history $(P_0, \dots, P_t)$. -/
def hvWindowOfHistory (m : ℕ) (t : ℕ) (h : Fin (t + 1) → Population X N) : Fin m → Population X N :=
  fun i ↦ h ⟨t + 1 + i.1 - m, by omega⟩
lemma hvWindowOfHistory_last {m : ℕ} [NeZero m] (t : ℕ) (h : Fin (t + 1) → Population X N) :
    hvWindowOfHistory m t h ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ = h (Fin.last t) := by
  have hm := NeZero.pos m; exact congrArg h (Fin.ext (by dsimp [Fin.last]; omega))
/-- $m$-step window path law for hypervolume generative selection. -/
noncomputable def hvWindowPathLaw [Fintype X] (ν₀ : Measure (Population X N)) (m : ℕ)
    (G : (Fin m → Population X N) → Population X N → PMF X)
    (sel : Population X N → (Fin M → X) → Population X N) : Measure (ℕ → Population X N) :=
  adaptivePathLaw ν₀ (fun t h ↦ G (hvWindowOfHistory m t h)) M sel
lemma hvWindowPathLaw_def [Fintype X] (ν₀ : Measure (Population X N)) (m : ℕ)
    (G : (Fin m → Population X N) → Population X N → PMF X)
    (sel : Population X N → (Fin M → X) → Population X N) : hvWindowPathLaw ν₀ m G sel =
      adaptivePathLaw ν₀ (fun t h ↦ G (hvWindowOfHistory m t h)) M sel := (rfl)
/-- Worst-case $m$-step window hypervolume escape probability $q_k^{m, \mathrm{HV}}$. -/
noncomputable def hvWindowSingleEscapeProb (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (m : ℕ) [NeZero m]
    (G : (Fin m → Population X N) → Population X N → PMF X) (k : Fin K) : ℝ :=
  sInf {q : ℝ | ∃ w : Fin m → Population X N,
    hvBandLevel r Φ Htarget δ (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) = k.1 ∧
      q = pmfSetProb (G w (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩))
        (hvReplacementEscapeSet r Φ Htarget δ k
          (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩))}
lemma hvWindowSingleEscapeProb_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (m : ℕ) [NeZero m]
    (G : (Fin m → Population X N) → Population X N → PMF X) (k : Fin K) :
    hvWindowSingleEscapeProb r Φ Htarget δ m G k =
      sInf {q : ℝ | ∃ w : Fin m → Population X N,
        hvBandLevel r Φ Htarget δ (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) = k.1 ∧
          q = pmfSetProb (G w (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩))
            (hvReplacementEscapeSet r Φ Htarget δ k
              (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩))} := (rfl)
/-- Batch $m$-step hypervolume escape probability $p_k^{m,\mathrm{HV}}$. -/
noncomputable def hvWindowBatchEscapeProb (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (m : ℕ) [NeZero m]
    (G : (Fin m → Population X N) → Population X N → PMF X) (M : ℕ) (k : Fin K) : ℝ :=
  batchEscapeProb (hvWindowSingleEscapeProb r Φ Htarget δ m G k) M
lemma hvWindowBatchEscapeProb_def (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (m : ℕ) [NeZero m]
    (G : (Fin m → Population X N) → Population X N → PMF X) (M : ℕ) (k : Fin K) :
    hvWindowBatchEscapeProb r Φ Htarget δ m G M k =
      batchEscapeProb (hvWindowSingleEscapeProb r Φ Htarget δ m G k) M := (rfl)
@[simp] lemma hvWindowBatchEscapeProb_apply (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (m : ℕ) [NeZero m]
    (G : (Fin m → Population X N) → Population X N → PMF X) (M : ℕ) (k : Fin K) :
    hvWindowBatchEscapeProb r Φ Htarget δ m G M k =
      batchEscapeProb (hvWindowSingleEscapeProb r Φ Htarget δ m G k) M := (rfl)
private lemma hvWindowSingleEscapeProb_bddBelow (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (m : ℕ) [NeZero m]
    (G : (Fin m → Population X N) → Population X N → PMF X) (k : Fin K) :
    BddBelow {q : ℝ | ∃ w : Fin m → Population X N,
      hvBandLevel r Φ Htarget δ (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) = k.1 ∧
        q = pmfSetProb (G w (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩))
          (hvReplacementEscapeSet r Φ Htarget δ k
            (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩))} :=
  ⟨0, fun _ ⟨_, _, hq⟩ ↦ hq ▸ pmfSetProb_nonneg _ _⟩
private lemma hvWindowBatchEscapeProb_pos_of_uniformFloor [Finite X] (r : Fin d → ℝ)
    (Φ : X → Fin d → ℝ) (Htarget : ℝ) (δ : Fin (K + 1) → ℝ) (m : ℕ) [NeZero m]
    (G : (Fin m → Population X N) → Population X N → PMF X) {α : ℝ} (hM : 1 ≤ M)
    (hpos : ∀ w : Fin m → Population X N,
      HasUniformFloor α (G w (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩)))
    (hatt : ∀ (k : Fin K) (P : Population X N), hvBandLevel r Φ Htarget δ P = k.1 →
      (hvReplacementEscapeSet r Φ Htarget δ k P).Nonempty)
    {k : Fin K} (hinh : ∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1) :
    0 < hvWindowBatchEscapeProb r Φ Htarget δ m G M k := by
  obtain ⟨P, hP⟩ := hinh; rw [hvWindowBatchEscapeProb_apply]
  refine batchEscapeProb_pos ((hpos (fun _ ↦ P)).pos.trans_le ?_) ?_ hM
  · rw [hvWindowSingleEscapeProb_def]
    refine le_csInf ⟨_, fun _ ↦ P, hP, rfl⟩ fun _ ⟨w, hw, hq⟩ ↦ hq ▸ ?_
    let S := hvReplacementEscapeSet r Φ Htarget δ k
      (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩)
    obtain ⟨y, hy⟩ := hatt k _ hw
    exact ((mul_one α).symm.trans_le (mul_le_mul_of_nonneg_left
      (Nat.one_le_cast.mpr ((Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hy⟩))
      (hpos w).pos.le)).trans (mul_ncard_le_pmfSetProb (hpos w) S)
  · rw [hvWindowSingleEscapeProb_def]
    exact (csInf_le (hvWindowSingleEscapeProb_bddBelow r Φ Htarget δ m G k)
      ⟨fun _ ↦ P, hP, rfl⟩).trans (pmfSetProb_le_one _ _)
/-- $m$-step window specialization of `hv_conv_and_htb` (ll. 911–913). -/
theorem hv_conv_and_htb_window [Fintype X] [Nonempty X] [NeZero K] {m : ℕ} [NeZero m]
    (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) {Htarget Hspan α : ℝ} {δ : Fin (K + 1) → ℝ}
    (hδ : IsHVGapPartition δ Hspan) (hM : 1 ≤ M) (P₀ : Population X N)
    (G : (Fin m → Population X N) → Population X N → PMF X)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsHVTopN r Φ P c (sel P c))
    (hpos : ∀ w : Fin m → Population X N,
      HasUniformFloor α (G w (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩)))
    (hatt : ∀ (k : Fin K) (P : Population X N), hvBandLevel r Φ Htarget δ P = k.1 →
      (hvReplacementEscapeSet r Φ Htarget δ k P).Nonempty) :
    let μ := hvWindowPathLaw (Measure.dirac P₀) m G sel
    let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
    (∀ᵐ ω ∂μ, hvHittingTime r Φ Htarget Pseq ω < ⊤) ∧
      (∀ k ∈ hvActiveBands r Φ Htarget δ P₀,
        0 < hvWindowBatchEscapeProb r Φ Htarget δ m G M k) ∧
      (∫ ω, (ENat.toNat (hvHittingTime r Φ Htarget Pseq ω) : ℝ) ∂μ ≤
        ∑ k ∈ hvActiveBands r Φ Htarget δ P₀,
          1 / hvWindowBatchEscapeProb r Φ Htarget δ m G M k) := by
  let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
    fun t h ↦ G (hvWindowOfHistory m t h)
  have hposF : ∀ t h, HasUniformFloor α (F t h (h (Fin.last t))) := fun t h ↦ by
    have := hpos (hvWindowOfHistory m t h); rwa [hvWindowOfHistory_last] at this
  obtain ⟨_, _, _, _, _, hae_fin, _, _, hhtb, _⟩ :=
    hv_conv_and_htb r Φ hδ hM P₀ F sel hsel hposF hatt
  have hwin_pos (k : Fin K) (hk : k ∈ hvActiveBands r Φ Htarget δ P₀) :=
    hvWindowBatchEscapeProb_pos_of_uniformFloor r Φ Htarget δ m G hM hpos hatt
      (mem_hvActiveBands_iff.mp hk).2
  refine ⟨hae_fin, hwin_pos, hhtb.trans (Finset.sum_le_sum fun k hk ↦ ?_)⟩
  obtain ⟨P, hP⟩ := (mem_hvActiveBands_iff.mp hk).2
  have hq_le : hvWindowSingleEscapeProb r Φ Htarget δ m G k ≤
      hvFullSingleEscapeProb r Φ Htarget δ F k := by
    rw [hvFullSingleEscapeProb_def]
    refine le_csInf ⟨_, 0, fun _ ↦ P, hP, rfl⟩ fun _ ⟨t, h, hh, hq⟩ ↦ hq ▸ ?_
    rw [hvWindowSingleEscapeProb_def]
    exact csInf_le (hvWindowSingleEscapeProb_bddBelow r Φ Htarget δ m G k)
      ⟨hvWindowOfHistory m t h, by rw [hvWindowOfHistory_last]; exact hh,
        by rw [hvWindowOfHistory_last]⟩
  exact one_div_le_one_div_of_le (hwin_pos k hk)
    (by rw [hvWindowBatchEscapeProb_apply, hvFullBatchEscapeProb_apply]
        exact batchEscapeProb_mono hq_le (hvFullSingleEscapeProb_le_one r Φ Htarget δ F k) M)
/-- Monotone hypervolume learning across memory depths $m \to m + 1$ (ll. 914–917). -/
def HasHVMonotoneLearning (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ) (δ : Fin (K + 1) → ℝ)
    (G : (m : ℕ) → (Fin m → Population X N) → Population X N → PMF X) : Prop :=
  ∀ (m : ℕ) [NeZero m] (w : Fin (m + 1) → Population X N) (k : Fin K),
    hvBandLevel r Φ Htarget δ (w (Fin.last m)) = k.1 →
      pmfSetProb (G m (Fin.tail w) (w (Fin.last m)))
          (hvReplacementEscapeSet r Φ Htarget δ k (w (Fin.last m))) ≤
        pmfSetProb (G (m + 1) w (w (Fin.last m)))
          (hvReplacementEscapeSet r Φ Htarget δ k (w (Fin.last m)))
/-- Under monotone hypervolume learning, $q_k^{m + 1, \mathrm{HV}} \ge q_k^{m, \mathrm{HV}}$ for
every inhabited band $k < K$ (ll. 914–917). -/
theorem hvWindowSingleEscapeProb_mono (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (G : (m : ℕ) → (Fin m → Population X N) → Population X N → PMF X)
    (hmono : HasHVMonotoneLearning r Φ Htarget δ G) (m : ℕ) [NeZero m] {k : Fin K}
    (hk_inh : ∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1) :
    hvWindowSingleEscapeProb r Φ Htarget δ m (G m) k ≤
      hvWindowSingleEscapeProb r Φ Htarget δ (m + 1) (G (m + 1)) k := by
  obtain ⟨P₀, hP₀⟩ := hk_inh; rw [hvWindowSingleEscapeProb_def (m := m + 1)]
  refine le_csInf ⟨_, fun _ ↦ P₀, hP₀, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  have hlast_eq : (⟨(m + 1) - 1, Nat.sub_lt (NeZero.pos (m + 1)) Nat.one_pos⟩ : Fin (m + 1)) =
      Fin.last m := by ext; simp
  have htail_last : Fin.tail w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ = w (Fin.last m) :=
    congrArg w (Fin.ext (by have := NeZero.pos m; dsimp [Fin.succ, Fin.last]; omega))
  rw [hlast_eq] at hw ⊢
  exact (csInf_le (hvWindowSingleEscapeProb_bddBelow r Φ Htarget δ m (G m) k)
    ⟨Fin.tail w, by rw [htail_last]; exact hw, by rw [htail_last]⟩).trans (hmono m w k hw)
/-- Monotonicity of batch hypervolume escape probabilities $p_k^{m+1,\mathrm{HV}} \ge
p_k^{m,\mathrm{HV}}$. -/
theorem hvWindowBatchEscapeProb_mono (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (G : (m : ℕ) → (Fin m → Population X N) → Population X N → PMF X)
    (hmono : HasHVMonotoneLearning r Φ Htarget δ G) (m : ℕ) [NeZero m] {k : Fin K}
    (hk_inh : ∃ P : Population X N, hvBandLevel r Φ Htarget δ P = k.1) :
    hvWindowBatchEscapeProb r Φ Htarget δ m (G m) M k ≤
      hvWindowBatchEscapeProb r Φ Htarget δ (m + 1) (G (m + 1)) M k :=
  let ⟨P₀, hP₀⟩ := hk_inh
  batchEscapeProb_mono (hvWindowSingleEscapeProb_mono r Φ Htarget δ G hmono m ⟨P₀, hP₀⟩)
    ((csInf_le (hvWindowSingleEscapeProb_bddBelow r Φ Htarget δ (m + 1) (G (m + 1)) k)
      ⟨fun _ ↦ P₀, hP₀, rfl⟩).trans (pmfSetProb_le_one _ _)) M
/-- Hypervolume memory hierarchy: under monotone learning and positive window escape
probabilities on active bands, the layered hitting-time upper bound decreases as memory depth
increases from $m$ to $m + 1$ (ll. 914–917). -/
theorem hvWindow_htb_sum_anti (r : Fin d → ℝ) (Φ : X → Fin d → ℝ) (Htarget : ℝ)
    (δ : Fin (K + 1) → ℝ) (P₀ : Population X N)
    (G : (m : ℕ) → (Fin m → Population X N) → Population X N → PMF X)
    (hmono : HasHVMonotoneLearning r Φ Htarget δ G) (m : ℕ) [NeZero m]
    (hpos : ∀ k ∈ hvActiveBands r Φ Htarget δ P₀,
      0 < hvWindowBatchEscapeProb r Φ Htarget δ m (G m) M k) :
    (∑ k ∈ hvActiveBands r Φ Htarget δ P₀,
        1 / hvWindowBatchEscapeProb r Φ Htarget δ (m + 1) (G (m + 1)) M k) ≤
      ∑ k ∈ hvActiveBands r Φ Htarget δ P₀,
        1 / hvWindowBatchEscapeProb r Φ Htarget δ m (G m) M k :=
  Finset.sum_le_sum fun k hk ↦ one_div_le_one_div_of_le (hpos k hk)
    (hvWindowBatchEscapeProb_mono r Φ Htarget δ G hmono m (mem_hvActiveBands_iff.mp hk).2)
/-- Uniform-floor variant of `hvWindow_htb_sum_anti` on `hvActiveBands` (ll. 914–917). -/
theorem hvWindow_htb_sum_anti_of_uniformFloor [Finite X] (r : Fin d → ℝ) (Φ : X → Fin d → ℝ)
    (Htarget : ℝ) (δ : Fin (K + 1) → ℝ) (P₀ : Population X N)
    (G : (m : ℕ) → (Fin m → Population X N) → Population X N → PMF X)
    (hmono : HasHVMonotoneLearning r Φ Htarget δ G) (m : ℕ) [NeZero m] {α : ℝ} (hM : 1 ≤ M)
    (hpos : ∀ w : Fin m → Population X N,
      HasUniformFloor α (G m w (w ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩)))
    (hatt : ∀ (k : Fin K) (P : Population X N), hvBandLevel r Φ Htarget δ P = k.1 →
      (hvReplacementEscapeSet r Φ Htarget δ k P).Nonempty) :
    (∑ k ∈ hvActiveBands r Φ Htarget δ P₀,
        1 / hvWindowBatchEscapeProb r Φ Htarget δ (m + 1) (G (m + 1)) M k) ≤
      ∑ k ∈ hvActiveBands r Φ Htarget δ P₀,
        1 / hvWindowBatchEscapeProb r Φ Htarget δ m (G m) M k :=
  hvWindow_htb_sum_anti r Φ Htarget δ P₀ G hmono m fun _ hk ↦
    hvWindowBatchEscapeProb_pos_of_uniformFloor r Φ Htarget δ m (G m) hM hpos hatt
      (mem_hvActiveBands_iff.mp hk).2
end RepairedHVConvergenceAndHTB

/-! ### 5. Pareto-rank variant (Remark, lines 920–927) -/

section ParetoRankVariant
variable {X : Type*} {d : ℕ}

/-- Strict Pareto dominance: $y$ strictly dominates $x$ under $\Phi$ iff $\Phi_i(x) \le \Phi_i(y)$
for all $i$ and $\Phi(x) \ne \Phi(y)$. -/
def StrictParetoDom (Φ : X → Fin d → ℝ) (y x : X) : Prop :=
  (∀ i : Fin d, Φ x i ≤ Φ y i) ∧ Φ x ≠ Φ y
lemma strictParetoDom_def (Φ : X → Fin d → ℝ) (y x : X) :
    StrictParetoDom Φ y x = ((∀ i : Fin d, Φ x i ≤ Φ y i) ∧ Φ x ≠ Φ y) := (rfl)
@[simp, grind =] lemma strictParetoDom_iff {Φ : X → Fin d → ℝ} {y x : X} :
    StrictParetoDom Φ y x ↔ (∀ i : Fin d, Φ x i ≤ Φ y i) ∧ Φ x ≠ Φ y := (Iff.rfl)

/-- Irreflexivity of `StrictParetoDom Φ`. -/
instance instIrreflStrictParetoDom (Φ : X → Fin d → ℝ) : Std.Irrefl (StrictParetoDom Φ) where
  irrefl _ h := h.2 rfl

/-- Transitivity of `StrictParetoDom Φ`. -/
instance instIsTransStrictParetoDom (Φ : X → Fin d → ℝ) : IsTrans X (StrictParetoDom Φ) where
  trans _ _ _ hxy hyz :=
    ⟨fun i ↦ (hyz.1 i).trans (hxy.1 i), fun hxz ↦ hyz.2 (funext fun i ↦
      le_antisymm (hyz.1 i) (hxz ▸ hxy.1 i))⟩

/-- Well-foundedness of `StrictParetoDom Φ` on finite $X$. -/
theorem wellFounded_strictParetoDom [Finite X] (Φ : X → Fin d → ℝ) :
    WellFounded (StrictParetoDom Φ) := Finite.wellFounded_of_trans_of_irrefl (StrictParetoDom Φ)

/-- Iterative non-domination (Pareto) rank on finite $X$: `paretoRank Φ x = 0` iff $x$ is
Pareto-efficient, and `1 + max {paretoRank Φ y | StrictParetoDom Φ y x}` otherwise. -/
noncomputable def paretoRank [Fintype X] (Φ : X → Fin d → ℝ) : X → ℕ :=
  (wellFounded_strictParetoDom Φ).fix fun x rec ↦
    let doms : Finset X := @Finset.filter X (fun y : X ↦ StrictParetoDom Φ y x)
      (Classical.decPred _) Finset.univ
    if h : doms.Nonempty then
      (doms.attach.image fun y ↦ rec y.1
        ((@Finset.mem_filter X _ (Classical.decPred _) Finset.univ y.1).mp y.2).2).max'
        (Finset.Nonempty.image h.attach _) + 1
    else 0

private lemma paretoRank_eq [Fintype X] (Φ : X → Fin d → ℝ) (x : X) :
    paretoRank Φ x =
      let doms : Finset X := @Finset.filter X (fun y : X ↦ StrictParetoDom Φ y x)
        (Classical.decPred _) Finset.univ
      if h : doms.Nonempty then
        (doms.attach.image fun y ↦ paretoRank Φ y.1).max'
          (Finset.Nonempty.image h.attach _) + 1
      else 0 := by
  conv_lhs => rw [paretoRank, WellFounded.fix_eq]
  rfl

/-- $x \in X$ has Pareto rank $0$ iff no $y \in X$ strictly dominates it. -/
theorem paretoRank_eq_zero_iff [Fintype X] (Φ : X → Fin d → ℝ) (x : X) :
    paretoRank Φ x = 0 ↔ ∀ y : X, ¬ StrictParetoDom Φ y x := by
  classical
  rw [paretoRank_eq]
  let doms : Finset X := @Finset.filter X (fun y : X ↦ StrictParetoDom Φ y x)
    (Classical.decPred _) Finset.univ
  have hmem (y : X) : y ∈ doms ↔ StrictParetoDom Φ y x := by
    dsimp only [doms]; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ y)
  change (if h : doms.Nonempty then
      (doms.attach.image fun y ↦ paretoRank Φ y.1).max' (Finset.Nonempty.image h.attach _) + 1
    else 0) = 0 ↔ ∀ y : X, ¬ StrictParetoDom Φ y x
  by_cases h : doms.Nonempty
  · simp only [h, ↓reduceDIte]
    exact ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero _),
      fun hall ↦ let ⟨y, hy⟩ := h; absurd ((hmem y).mp hy) (hall y)⟩
  · simp only [h, ↓reduceDIte]
    exact ⟨fun _ y hy ↦ h ⟨y, (hmem y).mpr hy⟩, fun _ ↦ trivial⟩

/-- Strict Pareto dominance strictly lowers `paretoRank`. -/
theorem paretoRank_lt_of_strictParetoDom [Fintype X] (Φ : X → Fin d → ℝ) {y x : X}
    (hyx : StrictParetoDom Φ y x) : paretoRank Φ y < paretoRank Φ x := by
  classical
  rw [paretoRank_eq Φ x]
  let doms : Finset X := @Finset.filter X (fun z : X ↦ StrictParetoDom Φ z x)
    (Classical.decPred _) Finset.univ
  have hy_mem : y ∈ doms := by
    dsimp only [doms]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyx⟩
  have hne : doms.Nonempty := ⟨y, hy_mem⟩
  change paretoRank Φ y < if h : doms.Nonempty then
    (doms.attach.image fun z ↦ paretoRank Φ z.1).max' (Finset.Nonempty.image h.attach _) + 1 else 0
  simp only [hne, ↓reduceDIte]
  refine Nat.lt_succ_of_le (Finset.le_max' _ _ ?_)
  exact Finset.mem_image.mpr ⟨⟨y, hy_mem⟩, Finset.mem_attach _ _, rfl⟩
/-- Every finite nonempty space $X$ contains at least one Pareto-efficient molecule of rank $0$. -/
theorem exists_paretoRank_eq_zero [Fintype X] [Nonempty X] (Φ : X → Fin d → ℝ) :
    ∃ x : X, paretoRank Φ x = 0 := by
  obtain ⟨x, -, hx_min⟩ := Finset.exists_min_image Finset.univ (paretoRank Φ) Finset.univ_nonempty
  exact ⟨x, (paretoRank_eq_zero_iff Φ x).mpr fun y hyx ↦
    (not_le_of_gt (paretoRank_lt_of_strictParetoDom Φ hyx)) (hx_min y (Finset.mem_univ y))⟩
/-- Scalarized Pareto-rank fitness $\varphi_{\mathrm{rank}}(x) = -\mathrm{paretoRank}(\Phi, x)$. -/
noncomputable def paretoRankFitness [Fintype X] (Φ : X → Fin d → ℝ) (x : X) : ℝ :=
  -(paretoRank Φ x : ℝ)
lemma paretoRankFitness_def [Fintype X] (Φ : X → Fin d → ℝ) :
    paretoRankFitness Φ = fun x ↦ -(paretoRank Φ x : ℝ) := (rfl)
@[simp] lemma paretoRankFitness_apply [Fintype X] (Φ : X → Fin d → ℝ) (x : X) :
    paretoRankFitness Φ x = -(paretoRank Φ x : ℝ) := (rfl)
/-- The global optimum of `paretoRankFitness Φ` is $0$. -/
theorem optimalFitness_paretoRankFitness [Fintype X] [Nonempty X] (Φ : X → Fin d → ℝ) :
    optimalFitness (paretoRankFitness Φ) = 0 := by
  apply le_antisymm
  · rw [optimalFitness_le_iff]; intro x; rw [paretoRankFitness_apply]
    linarith [Nat.cast_nonneg (α := ℝ) (paretoRank Φ x)]
  · obtain ⟨x, hx⟩ := exists_paretoRank_eq_zero Φ
    simpa [paretoRankFitness_apply, hx] using le_optimalFitness (paretoRankFitness Φ) x
/-- The $0$-tolerance target set of `paretoRankFitness Φ` is the Pareto-efficient front of $X$. -/
theorem targetSet_paretoRankFitness_zero [Fintype X] [Nonempty X] (Φ : X → Fin d → ℝ) :
    targetSet (paretoRankFitness Φ) 0 = {x : X | ∀ y : X, ¬ StrictParetoDom Φ y x} := by
  ext x; rw [mem_targetSet_iff, optimalFitness_paretoRankFitness, sub_zero, paretoRankFitness_apply,
    Set.mem_ofPred_eq, ← paretoRank_eq_zero_iff Φ x]
  exact ⟨fun h ↦ Nat.le_zero.mp (by exact_mod_cast (by linarith : (paretoRank Φ x : ℝ) ≤ 0)),
    fun h ↦ by simp [h]⟩
/-- Direct instantiation of `base_conv_adaptive` on `paretoRankFitness Φ` (ll. 920–927). -/
theorem paretoRank_conv_adaptive [Fintype X] [Nonempty X] [DecidableEq X] {N M : ℕ} [NeZero N]
    (Φ : X → Fin d → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M) (ν₀ : Measure (Population X N))
    [IsProbabilityMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN (paretoRankFitness Φ) P c (sel P c))
    (hpos : ∀ t hist P, HasUniformFloor α (F t hist P)) :
    let φ := paretoRankFitness Φ
    let β : ℝ := batchEscapeProb α M
    0 < β ∧ β ≤ 1 ∧
      (∀ T : ℕ, (adaptivePathLaw ν₀ F M sel).real
        {ω : ℕ → Population X N | (T : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} ≤
        (1 - β) ^ T) ∧
      (∀ᵐ ω ∂(adaptivePathLaw ν₀ F M sel), hittingTime φ ε (fun t ω ↦ ω t) ω < ⊤) ∧
      Integrable (fun ω ↦ (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ))
        (adaptivePathLaw ν₀ F M sel) ∧
      (∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(adaptivePathLaw ν₀ F M sel) ≤ 1 / β) :=
  base_conv_adaptive (paretoRankFitness Φ) hε hM ν₀ F sel hsel hpos
/-- Direct instantiation of `base_htb_pool_dependent` on `paretoRankFitness Φ` (ll. 920–927). -/
theorem paretoRank_htb_pool_dependent [Fintype X] [Nonempty X] [DecidableEq X] {N M : ℕ} [NeZero N]
    (Φ : X → Fin d → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M) (P₀ : Population X N)
    (Gseq : ℕ → Population X N → PMF X) (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN (paretoRankFitness Φ) P c (sel P c))
    (hpos : ∀ t P, HasUniformFloor α (Gseq t P)) :
    let φ := paretoRankFitness Φ
    let μ := adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) M sel
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ) ∂μ ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / batchEscapeProb (singleEscapeProb φ ε Gseq k) M :=
  base_htb_pool_dependent (paretoRankFitness Φ) hε hM P₀ Gseq sel hsel hpos
end ParetoRankVariant
end Papers.arxiv_2607_22211
