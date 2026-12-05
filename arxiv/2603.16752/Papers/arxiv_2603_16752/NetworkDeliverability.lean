module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Caelenberg, Akylas
   Stratigakos, Elina Spyrou, "Constructing Deployment Scenarios for Reserve Deliverability via
   Adaptive Robust Optimization", arXiv:2603.16752, https://arxiv.org/abs/2603.16752. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16752.AdaptiveRobustReformulation
public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF

/-!
# Cut-Set Reserve Deliverability, Five-Bus Benchmark, and Congestion Headroom

Physical power-network reserve deliverability analysis, cut-set congestion bottlenecks,
the illustrative five-bus system, and the energy-curtailment transmission-headroom mechanism,
formalized under standard Lean axioms.

## Main declarations

- `LineIncidence`, `IsKclConsistentPTDF`, `isKclConsistentPTDF_of_slackReducedPTDF`,
  `IsGenAtBus`: directed transmission incidence, Kirchhoff's Current Law (KCL) consistency of PTDF
  matrices, and generator-to-bus incidence assignment.
- `cutHeadroom`, `cutSlack`, `cut_slack_lower_bound`, `undeliverable_of_cut_bottleneck`,
  `deliverable_of_headroom_and_local_reserve`, `deliverable_of_nodal_reserve`: general cut-set
  reserve deliverability slack lower bound, congestion-driven reserve undeliverability under
  cut bottlenecks, and deliverability restoration via transmission headroom or local reserves.
- `fiveBusInc`, `fiveBusPtdf`, `fiveBusGenBus`, `fiveBusGrid`, `fiveBusForecast`,
  `isKclConsistentPTDF_fiveBus`, `fiveBusDswSchedule`, `fiveBusDswSchedule_undeliverable`,
  `fiveBusCcgSchedule`, `worstCaseRtValue_fiveBusCcgSchedule`: exact five-bus DC-OPF benchmark
  with Laplacian inverse entries over `1 / 11`, showing `DSW` reserve undeliverability under
  cut congestion and zero-violation restoration under `CCG`.
- `twoBusCurtailInc`, `twoBusCurtailGrid`, `twoBusCurtailForecast`, `twoBusNoCurtailSchedule`,
  `twoBusCurtailSchedule`, `curtailment_eliminates_rt_violation`: two-bus witness showing how
  adjusting day-ahead dispatch increases recourse transmission headroom $f^{\max} - \dot{f}^e$
  and eliminates real-time line violations.

## Source correspondence

From `main.tex` and `5bus.tex`
(`arXiv:2603.16752v1`):
- Section II-A: DC-OPF PTDF and generator incidence balance.
- Section IV-B & `5bus.tex`: modified IEEE 5-bus system
  comparing `DSW` and `CCG` reserve deliverability.
- Section IV-C: DA energy-dispatch curtailment creating
  recourse transmission headroom $f^{\max} - \dot{f}^e$.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2603_16752

/-! ### 1. Directed Line Incidence, KCL Consistency, and Generator Assignment -/

/-- Directed bus-incidence endpoints for transmission lines in a power network. -/
@[ext]
structure LineIncidence (N L : Type*) where
  /-- Sending (tail) bus of each transmission line. -/
  fromBus : L → N
  /-- Receiving (head) bus of each transmission line. -/
  toBus : L → N

/-- Kirchhoff's Current Law (KCL) consistency for a power grid's PTDF matrix with respect to
directed line incidence `inc`: for every balanced nodal net injection vector `P` (`∑ n, P n = 0`),
the net branch outflow induced by `grid.ptdf *ᵥ P` at each bus `n` equals `P n`. -/
def IsKclConsistentPTDF {N L G : Type*} [Fintype N] [Fintype L] [Fintype G] [DecidableEq N]
    (grid : PowerGrid N L G) (inc : LineIncidence N L) : Prop :=
  ∀ P : N → ℝ, (∑ n, P n = 0) →
    (-ElectricalNetwork.directedIncidenceMatrix inc.fromBus inc.toBus) *ᵥ (grid.ptdf *ᵥ P) = P

lemma isKclConsistentPTDF_def {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    [DecidableEq N] (grid : PowerGrid N L G) (inc : LineIncidence N L) :
    IsKclConsistentPTDF grid inc =
      (∀ P : N → ℝ, (∑ n, P n = 0) →
        (-ElectricalNetwork.directedIncidenceMatrix inc.fromBus inc.toBus) *ᵥ
          (grid.ptdf *ᵥ P) = P) := rfl

@[grind =]
lemma isKclConsistentPTDF_iff {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    [DecidableEq N] (grid : PowerGrid N L G) (inc : LineIncidence N L) :
    IsKclConsistentPTDF grid inc ↔
      ∀ P : N → ℝ, (∑ n, P n = 0) → ∀ n : N,
        ∑ l : L, ((if n = inc.fromBus l then (1 : ℝ) else 0) -
          (if n = inc.toBus l then 1 else 0)) * (grid.ptdf *ᵥ P) l = P n := by
  rw [isKclConsistentPTDF_def]
  refine forall₂_congr fun P _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun n ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply,
    ElectricalNetwork.directedIncidenceMatrix_apply, neg_sub]

/-- Any PTDF matrix constructed via `ElectricalNetwork.slackReducedPTDF` with a nonsingular
slack-reduced bus susceptance matrix is KCL-consistent. -/
theorem isKclConsistentPTDF_of_slackReducedPTDF {N L G : Type*}
    [Fintype N] [Fintype L] [Fintype G] [DecidableEq N] [DecidableEq L]
    (grid : PowerGrid N L G) (inc : LineIncidence N L) (b : L → ℝ) (s : N)
    (hdet : IsUnit (ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix inc.fromBus inc.toBus b) s).det)
    (hptdf : grid.ptdf = ElectricalNetwork.slackReducedPTDF inc.fromBus inc.toBus b s) :
    IsKclConsistentPTDF grid inc := by
  rw [isKclConsistentPTDF_def, hptdf]
  intro P hbal
  set B := ElectricalNetwork.busSusceptanceMatrix inc.fromBus inc.toBus b
  set R := ElectricalNetwork.slackReducedMatrix B s
  set θ := ElectricalNetwork.slackLiftMatrix s R⁻¹ *ᵥ P
  have hBθ : B *ᵥ θ = P :=
    ElectricalNetwork.busSusceptanceMatrix_mulVec_slackLift_eq hdet hbal
  have hFlow : ElectricalNetwork.slackReducedPTDF inc.fromBus inc.toBus b s *ᵥ P =
      ElectricalNetwork.lineSusceptanceMatrix inc.fromBus inc.toBus b *ᵥ θ := by
    rw [← hBθ]
    exact ElectricalNetwork.slackReducedPTDF_mulVec_busSusceptanceMatrix hdet θ
  rw [hFlow, Matrix.mulVec_mulVec, ← ElectricalNetwork.busSusceptanceMatrix_def, hBθ]

/-- Generator-to-bus incidence consistency: each generator `g : G` injects all of its active
power output at a unique assigned bus `busOf g : N`. -/
def IsGenAtBus {N L G : Type*} [Fintype N] [Fintype L] [Fintype G] [DecidableEq N]
    (grid : PowerGrid N L G) (busOf : G → N) : Prop :=
  grid.genBus = ElectricalNetwork.assignmentMatrix busOf

lemma isGenAtBus_def {N L G : Type*} [Fintype N] [Fintype L] [Fintype G] [DecidableEq N]
    (grid : PowerGrid N L G) (busOf : G → N) :
    IsGenAtBus grid busOf = (grid.genBus = ElectricalNetwork.assignmentMatrix busOf) := rfl

@[grind =]
lemma isGenAtBus_iff {N L G : Type*} [Fintype N] [Fintype L] [Fintype G] [DecidableEq N]
    (grid : PowerGrid N L G) (busOf : G → N) :
    IsGenAtBus grid busOf ↔
      ∀ n g, grid.genBus n g = if busOf g = n then (1 : ℝ) else 0 := by
  rw [isGenAtBus_def]
  exact ⟨fun h n g ↦ by rw [h, ElectricalNetwork.assignmentMatrix_apply],
    fun h ↦ Matrix.ext fun n g ↦ by rw [h, ElectricalNetwork.assignmentMatrix_apply]⟩

private lemma sum_genBus_mulVec_subset {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    [DecidableEq N] {grid : PowerGrid N L G} {busOf : G → N}
    (hgen : IsGenAtBus grid busOf) (S : Finset N) (p : G → ℝ) :
    ∑ n ∈ S, (grid.genBus *ᵥ p) n = ∑ g : G, if busOf g ∈ S then p g else 0 := by
  rw [isGenAtBus_iff] at hgen
  simp only [Matrix.mulVec, dotProduct, hgen]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg : busOf g ∈ S <;> simp [hg]

private lemma sum_genBus_mulVec {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    [DecidableEq N] {grid : PowerGrid N L G} {busOf : G → N}
    (hgen : IsGenAtBus grid busOf) (p : G → ℝ) :
    ∑ n : N, (grid.genBus *ᵥ p) n = ∑ g : G, p g := by
  simpa using sum_genBus_mulVec_subset hgen Finset.univ p

/-! ### 2. Cut-Set Reserve Deliverability Lower Bound and Congestion Bottlenecks -/

/-- Available real-time transmission headroom for power transfer out of bus subset `S` into `Sᶜ`
under day-ahead schedule `x`. -/
def cutHeadroom {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [DecidableEq N]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (inc : LineIncidence N L)
    (x : DayAheadSchedule G) (S : Finset N) : ℝ :=
  ∑ l : L,
    ((if inc.fromBus l ∈ S ∧ inc.toBus l ∉ S then grid.lineMax l - daFlow grid fc x l else 0) +
     (if inc.fromBus l ∉ S ∧ inc.toBus l ∈ S then grid.lineMax l + daFlow grid fc x l else 0))

lemma cutHeadroom_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [DecidableEq N]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (inc : LineIncidence N L)
    (x : DayAheadSchedule G) (S : Finset N) :
    cutHeadroom grid fc inc x S = ∑ l : L,
      ((if inc.fromBus l ∈ S ∧ inc.toBus l ∉ S then grid.lineMax l - daFlow grid fc x l else 0) +
       (if inc.fromBus l ∉ S ∧ inc.toBus l ∈ S then grid.lineMax l + daFlow grid fc x l else 0)) :=
  rfl

@[simp, grind =]
lemma cutHeadroom_apply {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G] [DecidableEq N]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (inc : LineIncidence N L)
    (x : DayAheadSchedule G) (S : Finset N) :
    cutHeadroom grid fc inc x S = ∑ l : L,
      ((if inc.fromBus l ∈ S ∧ inc.toBus l ∉ S then grid.lineMax l - daFlow grid fc x l else 0) +
       (if inc.fromBus l ∉ S ∧ inc.toBus l ∈ S then grid.lineMax l + daFlow grid fc x l else 0)) :=
  rfl

/-- Total real-time upward generation and line-flow violation slack across generators in `Sᶜ`
and cut lines between `S` and `Sᶜ`. -/
def cutSlack {L G N : Type*} [Fintype L] [Fintype G] [DecidableEq N]
    (inc : LineIncidence N L) (busOf : G → N) (y : RealTimeRecourse L G)
    (S : Finset N) : ℝ :=
  (∑ g : G, if busOf g ∉ S then y.slackGenUp g else 0) +
    ∑ l : L,
      ((if inc.fromBus l ∈ S ∧ inc.toBus l ∉ S then y.slackLineUp l else 0) +
       (if inc.fromBus l ∉ S ∧ inc.toBus l ∈ S then y.slackLineDown l else 0))

lemma cutSlack_def {L G N : Type*} [Fintype L] [Fintype G] [DecidableEq N]
    (inc : LineIncidence N L) (busOf : G → N) (y : RealTimeRecourse L G)
    (S : Finset N) :
    cutSlack inc busOf y S =
      (∑ g : G, if busOf g ∉ S then y.slackGenUp g else 0) +
        ∑ l : L,
          ((if inc.fromBus l ∈ S ∧ inc.toBus l ∉ S then y.slackLineUp l else 0) +
           (if inc.fromBus l ∉ S ∧ inc.toBus l ∈ S then y.slackLineDown l else 0)) := rfl

@[simp, grind =]
lemma cutSlack_apply {L G N : Type*} [Fintype L] [Fintype G] [DecidableEq N]
    (inc : LineIncidence N L) (busOf : G → N) (y : RealTimeRecourse L G)
    (S : Finset N) :
    cutSlack inc busOf y S =
      (∑ g : G, if busOf g ∉ S then y.slackGenUp g else 0) +
        ∑ l : L,
          ((if inc.fromBus l ∈ S ∧ inc.toBus l ∉ S then y.slackLineUp l else 0) +
           (if inc.fromBus l ∉ S ∧ inc.toBus l ∈ S then y.slackLineDown l else 0)) := rfl

private lemma sum_cut_flow_eq {N L : Type*} [Fintype L] [DecidableEq N]
    (inc : LineIncidence N L) (f : L → ℝ) (S : Finset N) :
    ∑ n ∈ S, ((-ElectricalNetwork.directedIncidenceMatrix inc.fromBus inc.toBus) *ᵥ f) n =
      ∑ l : L,
        ((if inc.fromBus l ∈ S ∧ inc.toBus l ∉ S then f l else 0) -
         (if inc.fromBus l ∉ S ∧ inc.toBus l ∈ S then f l else 0)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply,
    ElectricalNetwork.directedIncidenceMatrix_apply, neg_sub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq']
  by_cases h1 : inc.fromBus l ∈ S <;> by_cases h2 : inc.toBus l ∈ S <;> simp [h1, h2]

private lemma cutSlack_le_totalSlack {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [DecidableEq N] {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {x : DayAheadSchedule G} {ξ : N → ℝ} {y : RealTimeRecourse L G}
    (inc : LineIncidence N L) (busOf : G → N) (S : Finset N)
    (hy : IsRtFeasible grid fc x ξ y) :
    cutSlack inc busOf y S ≤
      (∑ g, y.slackGenUp g) + (∑ g, y.slackGenDown g) +
        (∑ l, y.slackLineUp l) + (∑ l, y.slackLineDown l) := by
  rw [cutSlack_apply, Finset.sum_add_distrib]
  have h1 : (∑ g : G, if busOf g ∉ S then y.slackGenUp g else 0) ≤ ∑ g, y.slackGenUp g :=
    Finset.sum_le_sum fun g _ ↦ by by_cases h : busOf g ∈ S <;> simp [h, hy.slackGenUpNonneg g]
  have h2 : (∑ l : L, if inc.fromBus l ∈ S ∧ inc.toBus l ∉ S then y.slackLineUp l else 0) ≤
      ∑ l, y.slackLineUp l :=
    Finset.sum_le_sum fun l _ ↦ by
      by_cases h : inc.fromBus l ∈ S ∧ inc.toBus l ∉ S <;> simp [h, hy.slackLineUpNonneg l]
  have h3 : (∑ l : L, if inc.fromBus l ∉ S ∧ inc.toBus l ∈ S then y.slackLineDown l else 0) ≤
      ∑ l, y.slackLineDown l :=
    Finset.sum_le_sum fun l _ ↦ by
      by_cases h : inc.fromBus l ∉ S ∧ inc.toBus l ∈ S <;> simp [h, hy.slackLineDownNonneg l]
  linarith [Finset.univ.sum_nonneg fun g _ ↦ hy.slackGenDownNonneg g]

/-- **General cut-set reserve deliverability slack lower bound**: across any bus cut `S : Finset N`,
the total real-time violation slack on generators in `Sᶜ` and cut lines between `S` and `Sᶜ` is
bounded below by the net out-of-`S` demand error minus local upward reserve in `Sᶜ` minus available
cut transmission headroom. -/
theorem cut_slack_lower_bound {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [DecidableEq N] {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {inc : LineIncidence N L} {busOf : G → N}
    (hkcl : IsKclConsistentPTDF grid inc) (hgen : IsGenAtBus grid busOf)
    {x : DayAheadSchedule G} {ξ : N → ℝ} {y : RealTimeRecourse L G}
    (hy : IsRtFeasible grid fc x ξ y) (S : Finset N) :
    (∑ n ∈ Sᶜ, ξ n) - (∑ g : G, if busOf g ∉ S then x.resUp g else 0) -
        cutHeadroom grid fc inc x S ≤
      cutSlack inc busOf y S := by
  let P : N → ℝ := grid.genBus *ᵥ y.recGen - ξ
  have hbal : ∑ n : N, P n = 0 := by
    simp only [P, Pi.sub_apply, Finset.sum_sub_distrib, sum_genBus_mulVec hgen,
      hy.powerBalance, aggError_apply, sub_self]
  have hkclP := hkcl P hbal
  let f : L → ℝ := grid.ptdf *ᵥ P
  have hCutFlow : ∑ n ∈ S, P n = ∑ l : L,
      ((if inc.fromBus l ∈ S ∧ inc.toBus l ∉ S then f l else 0) -
       (if inc.fromBus l ∉ S ∧ inc.toBus l ∈ S then f l else 0)) := by
    rw [← hkclP]
    exact sum_cut_flow_eq inc f S
  have hSplitGen : (∑ g : G, if busOf g ∈ S then y.recGen g else 0) +
      (∑ g : G, if busOf g ∉ S then y.recGen g else 0) = ∑ g : G, y.recGen g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by by_cases hg : busOf g ∈ S <;> simp [hg]
  have hSplitDem : (∑ n ∈ S, ξ n) + (∑ n ∈ Sᶜ, ξ n) = ∑ n : N, ξ n :=
    Finset.sum_add_sum_compl S ξ
  have hCutNode : ∑ n ∈ S, P n =
      (∑ n ∈ Sᶜ, ξ n) - ∑ g : G, if busOf g ∉ S then y.recGen g else 0 := by
    simp only [P, Pi.sub_apply, Finset.sum_sub_distrib, sum_genBus_mulVec_subset hgen S]
    have hBalGen : ∑ g : G, y.recGen g = ∑ n : N, ξ n := by
      simpa [aggError_apply] using hy.powerBalance
    linarith
  have hGenBound : (∑ g : G, if busOf g ∉ S then y.recGen g else 0) ≤
      (∑ g : G, if busOf g ∉ S then x.resUp g else 0) +
        (∑ g : G, if busOf g ∉ S then y.slackGenUp g else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    by_cases hg : busOf g ∈ S
    · simp [hg]
    · simp [hg, hy.genUpper g]
  have hLineBound : ∑ l : L,
      ((if inc.fromBus l ∈ S ∧ inc.toBus l ∉ S then f l else 0) -
       (if inc.fromBus l ∉ S ∧ inc.toBus l ∈ S then f l else 0)) ≤
      cutHeadroom grid fc inc x S + ∑ l : L,
        ((if inc.fromBus l ∈ S ∧ inc.toBus l ∉ S then y.slackLineUp l else 0) +
         (if inc.fromBus l ∉ S ∧ inc.toBus l ∈ S then y.slackLineDown l else 0)) := by
    rw [cutHeadroom_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd h1.1 h2.1
    · simp only [sub_zero, add_zero]
      exact hy.lineFlowUpper l
    · simp only [zero_sub, zero_add]
      exact hy.lineFlowLower l
    · simp only [sub_self, add_zero, le_refl]
  rw [cutSlack_apply]
  linarith

/-- Lower bound on `rtValue` in terms of a congested cut-set bottleneck. -/
theorem rtValue_pos_of_cut_bottleneck {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [DecidableEq N]
    {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {inc : LineIncidence N L} {busOf : G → N}
    (hkcl : IsKclConsistentPTDF grid inc) (hgen : IsGenAtBus grid busOf)
    (hviol : 0 < grid.violPenalty) (x : DayAheadSchedule G) (ξ : N → ℝ) (S : Finset N)
    (hbottleneck : (∑ g : G, if busOf g ∉ S then x.resUp g else 0) +
      cutHeadroom grid fc inc x S < ∑ n ∈ Sᶜ, ξ n) :
    0 < rtValue grid fc x ξ := by
  set deficit : ℝ := (∑ n ∈ Sᶜ, ξ n) -
    (∑ g : G, if busOf g ∉ S then x.resUp g else 0) - cutHeadroom grid fc inc x S
  have hdefPos : 0 < deficit := by simp only [deficit]; linarith
  have hPenPos : 0 < grid.violPenalty * deficit := mul_pos hviol hdefPos
  obtain ⟨y₀, hy₀⟩ := complete_recourse_nonempty grid fc x ξ
  have hLeInf : grid.violPenalty * deficit ≤ rtValue grid fc x ξ := by
    rw [rtValue_apply]
    refine le_csInf ⟨rtPenalty grid y₀, y₀, hy₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [rtPenalty_apply]
    refine mul_le_mul_of_nonneg_left ?_ hviol.le
    exact (cut_slack_lower_bound hkcl hgen hy S).trans (cutSlack_le_totalSlack inc busOf S hy)
  exact hPenPos.trans_le hLeInf

/-- **Congestion-driven reserve undeliverability**: whenever a bus cut `S` has net out-of-`S`
demand error exceeding local upward reserve in `Sᶜ` plus cut transmission headroom for an
uncertainty-set realization `ξ ∈ uncertaintySet fc`, both `rtValue grid fc x ξ` and
`worstCaseRtValue grid fc x` are strictly positive. -/
theorem undeliverable_of_cut_bottleneck {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K] [DecidableEq N]
    {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {inc : LineIncidence N L} {busOf : G → N}
    (hkcl : IsKclConsistentPTDF grid inc) (hgen : IsGenAtBus grid busOf)
    (hviol : 0 < grid.violPenalty) (x : DayAheadSchedule G) {ξ : N → ℝ}
    (hξ : ξ ∈ uncertaintySet fc) (S : Finset N)
    (hbottleneck : (∑ g : G, if busOf g ∉ S then x.resUp g else 0) +
      cutHeadroom grid fc inc x S < ∑ n ∈ Sᶜ, ξ n) :
    0 < rtValue grid fc x ξ ∧ 0 < worstCaseRtValue grid fc x := by
  have hrt : 0 < rtValue grid fc x ξ :=
    rtValue_pos_of_cut_bottleneck hkcl hgen hviol x ξ S hbottleneck
  have hle : rtValue grid fc x ξ ≤ worstCaseRtValue grid fc x := by
    rw [worstCaseRtValue_apply]
    exact le_csSup ((isCompact_uncertaintySet fc).image
      (continuous_rtValue grid fc x hviol.le)).bddAbove ⟨ξ, hξ, rfl⟩
  exact ⟨hrt, hrt.trans_le hle⟩

/-- **Deliverability restoration via headroom and local reserve**: if a recourse redispatch `pRec`
balances `aggError ξ` within scheduled upward and downward reserves and its net nodal imbalance
`grid.genBus *ᵥ pRec - ξ` induces line flows within available transmission headroom
`lineMax ± daFlow`, then `rtValue grid fc x ξ = 0`. -/
theorem deliverable_of_headroom_and_local_reserve {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (hviol : 0 ≤ grid.violPenalty)
    (pRec : G → ℝ) (hbal : (∑ g, pRec g) = aggError ξ)
    (hup : ∀ g, pRec g ≤ x.resUp g) (hdn : ∀ g, -pRec g ≤ x.resDown g)
    (hflowUp : ∀ l, (grid.ptdf *ᵥ (grid.genBus *ᵥ pRec - ξ)) l ≤
      grid.lineMax l - daFlow grid fc x l)
    (hflowDn : ∀ l, -(grid.ptdf *ᵥ (grid.genBus *ᵥ pRec - ξ)) l ≤
      grid.lineMax l + daFlow grid fc x l) :
    rtValue grid fc x ξ = 0 := by
  let y : RealTimeRecourse L G := ⟨pRec, 0, 0, 0, 0⟩
  have hy : IsRtFeasible grid fc x ξ y :=
    ⟨hbal, fun l ↦ by simpa [y] using hflowUp l, fun l ↦ by simpa [y] using hflowDn l,
      fun g ↦ by simpa [y] using hup g, fun g ↦ by simpa [y] using hdn g,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  exact le_antisymm ((rtValue_le_of_isRtFeasible hviol hy).trans (by simp [y, rtPenalty_apply]))
    (rtValue_nonneg grid fc x ξ hviol)

/-- **Pure nodal reserve deliverability**: if a day-ahead feasible schedule `x` admits a local
recourse dispatch `pRec` matching the nodal forecast error `grid.genBus *ᵥ pRec = ξ` within
scheduled reserves, then `rtValue grid fc x ξ = 0` regardless of transmission congestion. -/
theorem deliverable_of_nodal_reserve {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ)
    (hx : IsDaFeasible grid fc x) (hviol : 0 ≤ grid.violPenalty)
    (pRec : G → ℝ) (hnodal : grid.genBus *ᵥ pRec = ξ)
    (hbal : (∑ g, pRec g) = aggError ξ)
    (hup : ∀ g, pRec g ≤ x.resUp g) (hdn : ∀ g, -pRec g ≤ x.resDown g) :
    rtValue grid fc x ξ = 0 := by
  refine deliverable_of_headroom_and_local_reserve grid fc x ξ hviol pRec hbal hup hdn ?_ ?_
  · intro l
    rw [hnodal, sub_self, Matrix.mulVec_zero, Pi.zero_apply]
    linarith [hx.lineFlowUpper l]
  · intro l
    rw [hnodal, sub_self, Matrix.mulVec_zero, Pi.zero_apply, neg_zero]
    linarith [hx.lineFlowLower l]

private lemma worstCaseRtValue_eq_zero_of_forall {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Nonempty G] [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {x : DayAheadSchedule G}
    (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) (hviol : 0 ≤ grid.violPenalty)
    (hzero : ∀ ξ ∈ uncertaintySet fc, rtValue grid fc x ξ = 0) :
    worstCaseRtValue grid fc x = 0 := by
  obtain ⟨ξ₀, hξ₀⟩ := uncertaintySet_nonempty fc h0 h1
  rw [worstCaseRtValue_apply]
  refine le_antisymm (csSup_le ⟨rtValue grid fc x ξ₀, ξ₀, hξ₀, rfl⟩ ?_) ?_
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact (hzero ξ hξ).le
  · have hle := le_csSup ((isCompact_uncertaintySet fc).image
      (continuous_rtValue grid fc x hviol)).bddAbove ⟨ξ₀, hξ₀, rfl⟩
    rwa [hzero ξ₀ hξ₀] at hle

/-! ### 3. Illustrative Five-Bus Network Benchmark (`5bus.tex` & Section IV-B) -/

/-- Directed transmission incidence for the modified IEEE 5-bus network (`5bus.tex`), with
zero-based bus indices `0, 1, 2, 3, 4` corresponding to buses `1, 2, 3, 4, 5` and six lines
`0: 1-2`, `1: 1-4`, `2: 1-5`, `3: 2-3`, `4: 3-4`, `5: 4-5`. -/
def fiveBusInc : LineIncidence (Fin 5) (Fin 6) where
  fromBus := ![0, 0, 0, 1, 2, 3]
  toBus := ![1, 3, 4, 2, 3, 4]

/-- Exact DC-OPF PTDF matrix for the 5-bus network with unit line susceptances and slack bus `0`
(bus 1), computed from the reduced Laplacian inverse over `1 / 11`. -/
def fiveBusPtdf : Matrix (Fin 6) (Fin 5) ℝ :=
  Matrix.of fun l n ↦ match l, n with
    | 0, 0 => 0 | 0, 1 => -8 / 11 | 0, 2 => -5 / 11 | 0, 3 => -2 / 11 | 0, 4 => -1 / 11
    | 1, 0 => 0 | 1, 1 => -2 / 11 | 1, 2 => -4 / 11 | 1, 3 => -6 / 11 | 1, 4 => -3 / 11
    | 2, 0 => 0 | 2, 1 => -1 / 11 | 2, 2 => -2 / 11 | 2, 3 => -3 / 11 | 2, 4 => -7 / 11
    | 3, 0 => 0 | 3, 1 =>  3 / 11 | 3, 2 => -5 / 11 | 3, 3 => -2 / 11 | 3, 4 => -1 / 11
    | 4, 0 => 0 | 4, 1 =>  3 / 11 | 4, 2 =>  6 / 11 | 4, 3 => -2 / 11 | 4, 4 => -1 / 11
    | 5, 0 => 0 | 5, 1 =>  1 / 11 | 5, 2 =>  2 / 11 | 5, 3 =>  3 / 11 | 5, 4 => -4 / 11

private def fiveBusReducedInv :
    Matrix {v : Fin 5 // v ≠ 0} {v : Fin 5 // v ≠ 0} ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 1 => 8 / 11 | 1, 2 =>  5 / 11 | 1, 3 => 2 / 11 | 1, 4 => 1 / 11
    | 2, 1 => 5 / 11 | 2, 2 => 10 / 11 | 2, 3 => 4 / 11 | 2, 4 => 2 / 11
    | 3, 1 => 2 / 11 | 3, 2 =>  4 / 11 | 3, 3 => 6 / 11 | 3, 4 => 3 / 11
    | 4, 1 => 1 / 11 | 4, 2 =>  2 / 11 | 4, 3 => 3 / 11 | 4, 4 => 7 / 11
    | _, _ => 0

private def nonSlackFin5Equiv : Fin 4 ≃ {v : Fin 5 // v ≠ 0} where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun k := ⟨k.1.val - 1, by obtain ⟨⟨v, hv⟩, hne⟩ := k; omega⟩
  left_inv i := by ext; simp
  right_inv k := by ext; obtain ⟨⟨v, hv⟩, hne⟩ := k; simp at hne ⊢; omega

private lemma sum_subtype_ne_zero_fin5 (f : {v : Fin 5 // v ≠ 0} → ℝ) :
    (∑ k : {v : Fin 5 // v ≠ 0}, f k) =
      f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ := by
  rw [← Fintype.sum_equiv nonSlackFin5Equiv (fun i ↦ f (nonSlackFin5Equiv i)) f (fun _ ↦ rfl),
    Fin.sum_univ_four]
  rfl

private lemma fiveBusReduced_mul_inv :
    ElectricalNetwork.slackReducedMatrix
        (ElectricalNetwork.busSusceptanceMatrix fiveBusInc.fromBus fiveBusInc.toBus (fun _ ↦ 1))
        0 *
      fiveBusReducedInv = 1 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.mul_apply, sum_subtype_ne_zero_fin5]
  fin_cases i <;> fin_cases j <;>
    (try exact absurd rfl hi) <;> (try exact absurd rfl hj) <;>
    simp [ElectricalNetwork.slackReducedMatrix_apply, ElectricalNetwork.busSusceptanceMatrix_def,
      Matrix.mul_apply, ElectricalNetwork.directedIncidenceMatrix_apply,
      ElectricalNetwork.lineSusceptanceMatrix_apply, fiveBusInc, fiveBusReducedInv,
      Fin.sum_univ_six] <;>
    norm_num

/-- Certification that `fiveBusPtdf` equals the exact DC-OPF slack-reduced PTDF matrix of the
5-bus network (`fiveBusInc`) with unit susceptances and slack bus `0` (bus 1). -/
theorem fiveBusPtdf_eq_slackReducedPTDF :
    fiveBusPtdf = ElectricalNetwork.slackReducedPTDF
      fiveBusInc.fromBus fiveBusInc.toBus (fun _ ↦ 1) 0 := by
  have hInv : (ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix fiveBusInc.fromBus fiveBusInc.toBus (fun _ ↦ 1))
      0)⁻¹ = fiveBusReducedInv :=
    Matrix.inv_eq_right_inv fiveBusReduced_mul_inv
  ext l n
  rw [ElectricalNetwork.slackReducedPTDF_def, Matrix.mul_apply, hInv, Fin.sum_univ_five]
  fin_cases l <;> fin_cases n <;>
    simp [fiveBusPtdf, fiveBusInc, ElectricalNetwork.lineSusceptanceMatrix_apply,
      ElectricalNetwork.slackLiftMatrix_apply, fiveBusReducedInv] <;>
    norm_num

/-- Generator bus assignment for the 5-bus network (`5bus.tex`): conventional generators at buses
1, 3, 4, and 5 (`0, 2, 3, 4` in `Fin 5`). -/
def fiveBusGenBus : Fin 4 → Fin 5 := ![0, 2, 3, 4]

/-- Power grid parameters for the illustrative 5-bus system (`5bus.tex` and Section IV-B). -/
def fiveBusGrid : PowerGrid (Fin 5) (Fin 6) (Fin 4) where
  ptdf := fiveBusPtdf
  genBus := ElectricalNetwork.assignmentMatrix fiveBusGenBus
  lineMax := ![5, 13 / 11, 27 / 11, 5, 5, 40 / 11]
  genMin := ![0, 0, 0, 0]
  genMax := ![10, 10, 10, 10]
  costEnergy := ![20, 10, 30, 50]
  costResUp := ![10, 15, 10, 5]
  costResDown := ![5, 5, 5, 5]
  violPenalty := 1000

/-- KCL consistency of `fiveBusGrid` with respect to `fiveBusInc`. -/
theorem isKclConsistentPTDF_fiveBus : IsKclConsistentPTDF fiveBusGrid fiveBusInc := by
  set R := ElectricalNetwork.slackReducedMatrix
    (ElectricalNetwork.busSusceptanceMatrix fiveBusInc.fromBus fiveBusInc.toBus (fun _ ↦ 1)) 0
  have hUnit : IsUnit R.det := IsUnit.of_mul_eq_one fiveBusReducedInv.det
    (by simpa [Matrix.det_mul] using congr_arg Matrix.det fiveBusReduced_mul_inv)
  exact isKclConsistentPTDF_of_slackReducedPTDF fiveBusGrid fiveBusInc (fun _ ↦ 1) 0
    hUnit fiveBusPtdf_eq_slackReducedPTDF

/-- Generator bus assignment consistency of `fiveBusGrid`. -/
theorem isGenAtBus_fiveBus : IsGenAtBus fiveBusGrid fiveBusGenBus := rfl

/-- Net demand forecast and wind forecast-error scenario sample for the 5-bus benchmark
($\alpha = 0.95$, with wind plants at buses 3 and 5). -/
def fiveBusForecast : DemandForecast (Fin 5) (Fin 4) where
  nominal := ![0, 3, 5, 3, 0]
  scenarios := ![
    ![0, 0, -2, 0,  0],
    ![0, 0, -1, 0,  0],
    ![0, 0,  2, 0, -1],
    ![0, 0,  2, 0,  0]
  ]
  reliability := 19 / 20

private lemma fiveBus_scenarioAggError_le (k : Fin 4) :
    -2 ≤ scenarioAggError fiveBusForecast k ∧ scenarioAggError fiveBusForecast k ≤ 2 := by
  fin_cases k <;> simp [scenarioAggError_apply, fiveBusForecast, Fin.sum_univ_five] <;> norm_num

private lemma fiveBus_scenarioAggError_ends :
    scenarioAggError fiveBusForecast 0 = -2 ∧ scenarioAggError fiveBusForecast 3 = 2 :=
  ⟨by simp [scenarioAggError_apply, fiveBusForecast, Fin.sum_univ_five],
   by simp [scenarioAggError_apply, fiveBusForecast, Fin.sum_univ_five]⟩

/-- System-wide upward reserve requirement $\hat{\rho}^+ = 2$ for `fiveBusForecast`. -/
theorem reqResUp_fiveBusForecast : reqResUp fiveBusForecast = 2 := by
  rw [reqResUp_apply]
  refine empiricalQuantile_eq_of_cdf_bounds (scenarioAggError fiveBusForecast)
    (by norm_num [fiveBusForecast]) (by norm_num [fiveBusForecast]) (fun y hy ↦ ?_) ?_
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply, Fin.sum_univ_four]
    have hLe1 : ∀ k : Fin 4,
        (Set.Iic y).indicator (1 : ℝ → ℝ) (scenarioAggError fiveBusForecast k) ≤ 1 :=
      fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    have hind3 : (Set.Iic y).indicator (1 : ℝ → ℝ) (scenarioAggError fiveBusForecast 3) = 0 :=
      Set.indicator_of_notMem (by rw [fiveBus_scenarioAggError_ends.2]; exact not_le_of_gt hy) _
    rw [show ((Fintype.card (Fin 4) : ℕ) : ℝ)⁻¹ = 1 / 4 by norm_num,
      show (1 + fiveBusForecast.reliability) / 2 = 39 / 40 by norm_num [fiveBusForecast], hind3]
    linarith [hLe1 0, hLe1 1, hLe1 2]
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply]
    have hind : ∀ k : Fin 4,
        (Set.Iic (2 : ℝ)).indicator (1 : ℝ → ℝ) (scenarioAggError fiveBusForecast k) = 1 :=
      fun k ↦ Set.indicator_of_mem (Set.mem_Iic.mpr (fiveBus_scenarioAggError_le k).2) _
    simp only [hind, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    norm_num [fiveBusForecast]

/-- System-wide downward reserve requirement $\hat{\rho}^- = -2$ for `fiveBusForecast`. -/
theorem reqResDown_fiveBusForecast : reqResDown fiveBusForecast = -2 := by
  rw [reqResDown_apply]
  refine empiricalQuantile_eq_of_cdf_bounds (scenarioAggError fiveBusForecast)
    (by norm_num [fiveBusForecast]) (by norm_num [fiveBusForecast]) (fun y hy ↦ ?_) ?_
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply]
    have hind : ∀ k : Fin 4,
        (Set.Iic y).indicator (1 : ℝ → ℝ) (scenarioAggError fiveBusForecast k) = 0 :=
      fun k ↦ Set.indicator_of_notMem
        (not_le_of_gt (hy.trans_le (fiveBus_scenarioAggError_le k).1)) _
    simp only [hind, Finset.sum_const_zero, mul_zero]
    norm_num [fiveBusForecast]
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply, Fin.sum_univ_four]
    have hind0 : (Set.Iic (-2 : ℝ)).indicator (1 : ℝ → ℝ)
        (scenarioAggError fiveBusForecast 0) = 1 :=
      Set.indicator_of_mem (Set.mem_Iic.mpr fiveBus_scenarioAggError_ends.1.le) _
    have hNn : ∀ k : Fin 4,
        0 ≤ (Set.Iic (-2 : ℝ)).indicator (1 : ℝ → ℝ) (scenarioAggError fiveBusForecast k) :=
      fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rw [show ((Fintype.card (Fin 4) : ℕ) : ℝ)⁻¹ = 1 / 4 by norm_num,
      show (1 - fiveBusForecast.reliability) / 2 = 1 / 40 by norm_num [fiveBusForecast], hind0]
    linarith [hNn 1, hNn 2, hNn 3]

/-- Nodal box lower bound for `fiveBusForecast`. -/
theorem boxLower_fiveBusForecast : boxLower fiveBusForecast = ![0, 0, -2, 0, -1] := by
  ext n; rw [boxLower_apply]
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
  · fin_cases n <;> dsimp <;>
      [exact Finset.inf'_le (f := fun k ↦ fiveBusForecast.scenarios k 0) (Finset.mem_univ 0);
       exact Finset.inf'_le (f := fun k ↦ fiveBusForecast.scenarios k 1) (Finset.mem_univ 0);
       exact Finset.inf'_le (f := fun k ↦ fiveBusForecast.scenarios k 2) (Finset.mem_univ 0);
       exact Finset.inf'_le (f := fun k ↦ fiveBusForecast.scenarios k 3) (Finset.mem_univ 0);
       exact Finset.inf'_le (f := fun k ↦ fiveBusForecast.scenarios k 4) (Finset.mem_univ 2)]
  · fin_cases n <;> fin_cases k <;> norm_num [fiveBusForecast]

/-- Nodal box upper bound for `fiveBusForecast`. -/
theorem boxUpper_fiveBusForecast : boxUpper fiveBusForecast = ![0, 0, 2, 0, 0] := by
  ext n; rw [boxUpper_apply]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_) ?_
  · fin_cases n <;> fin_cases k <;> norm_num [fiveBusForecast]
  · fin_cases n <;> dsimp <;>
      [exact Finset.le_sup' (f := fun k ↦ fiveBusForecast.scenarios k 0) (Finset.mem_univ 0);
       exact Finset.le_sup' (f := fun k ↦ fiveBusForecast.scenarios k 1) (Finset.mem_univ 0);
       exact Finset.le_sup' (f := fun k ↦ fiveBusForecast.scenarios k 2) (Finset.mem_univ 2);
       exact Finset.le_sup' (f := fun k ↦ fiveBusForecast.scenarios k 3) (Finset.mem_univ 0);
       exact Finset.le_sup' (f := fun k ↦ fiveBusForecast.scenarios k 4) (Finset.mem_univ 0)]

/-- Day-ahead `DSW` schedule for the 5-bus benchmark: generator at bus 5 (`3 : Fin 4`) supplies
all upward reserve (`resUp 3 = 2`), while line `1-5` is congested and lines `1-4`, `4-5` have
only `1 / 11` headroom. -/
def fiveBusDswSchedule : DayAheadSchedule (Fin 4) where
  gen := ![2, 2, 1, 6]
  resUp := ![0, 0, 0, 2]
  resDown := ![0, 2, 0, 1]

private lemma isDaFeasible_fiveBus_of_resUp {ru₁ ru₃ : ℝ} (hsum : ru₁ + ru₃ = 2)
    (h1 : 0 ≤ ru₁ ∧ ru₁ ≤ 8) (h3 : 0 ≤ ru₃ ∧ ru₃ ≤ 4) :
    IsDaFeasible fiveBusGrid fiveBusForecast ⟨![2, 2, 1, 6], ![0, ru₁, 0, ru₃], ![0, 2, 0, 1]⟩ := by
  rw [isDaFeasible_iff, reqResUp_fiveBusForecast, reqResDown_fiveBusForecast]
  refine ⟨by simp [fiveBusForecast, Fin.sum_univ_four, Fin.sum_univ_five]; norm_num,
    by simp [Fin.sum_univ_four]; linarith, by simp [Fin.sum_univ_four],
    fun l ↦ ?_, fun l ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  all_goals
    first
    | (fin_cases l <;>
        simp [daFlow_apply, fiveBusGrid, fiveBusPtdf, fiveBusGenBus, fiveBusForecast,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_five] <;>
        norm_num)
    | (fin_cases g <;> simp [fiveBusGrid] <;> linarith)

/-- Day-ahead feasibility of `fiveBusDswSchedule`. -/
theorem isDaFeasible_fiveBusDswSchedule :
    IsDaFeasible fiveBusGrid fiveBusForecast fiveBusDswSchedule :=
  isDaFeasible_fiveBus_of_resUp (by norm_num) (by norm_num) (by norm_num)

/-- Exact DA congestion profile of `fiveBusDswSchedule`: line `1-5` (`2 : Fin 6`) is at its thermal
limit while lines `1-4` (`1 : Fin 6`) and `4-5` (`5 : Fin 6`) are near-congested with `1 / 11`
headroom. -/
theorem fiveBusDswSchedule_da_congestion :
    daFlow fiveBusGrid fiveBusForecast fiveBusDswSchedule 2 = -fiveBusGrid.lineMax 2 ∧
      fiveBusGrid.lineMax 1 - daFlow fiveBusGrid fiveBusForecast fiveBusDswSchedule 1 = 1 / 11 ∧
      fiveBusGrid.lineMax 5 + daFlow fiveBusGrid fiveBusForecast fiveBusDswSchedule 5 = 1 / 11 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [daFlow_apply, fiveBusGrid, fiveBusPtdf, fiveBusGenBus, fiveBusDswSchedule,
      fiveBusForecast, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_five] <;>
    norm_num

/-- Worst-case deployment scenario `![0, 0, 2, 0, -1]` for `fiveBusDswSchedule`, representing a
negative Wind 1 forecast error (positive net demand error `+2`) at bus 3 and an opposite-sign
error `-1` at bus 5. -/
def fiveBusWorstCaseError : Fin 5 → ℝ := ![0, 0, 2, 0, -1]

/-- Membership of `fiveBusWorstCaseError` in `uncertaintySet fiveBusForecast`. -/
theorem fiveBusWorstCaseError_mem_uncertaintySet :
    fiveBusWorstCaseError ∈ uncertaintySet fiveBusForecast := by
  rw [mem_uncertaintySet_iff, reqResUp_fiveBusForecast, reqResDown_fiveBusForecast,
    boxLower_fiveBusForecast, boxUpper_fiveBusForecast]
  refine ⟨⟨by simp [aggError_apply, fiveBusWorstCaseError, Fin.sum_univ_five]; norm_num,
      by simp [aggError_apply, fiveBusWorstCaseError, Fin.sum_univ_five]⟩,
    fun n ↦ ?_, fun n ↦ ?_⟩
  · fin_cases n <;> dsimp <;> norm_num [fiveBusWorstCaseError]
  · fin_cases n <;> dsimp <;> norm_num [fiveBusWorstCaseError]

/-- Even though `fiveBusDswSchedule` procures enough system-wide upward reserve
(`aggError fiveBusWorstCaseError ≤ ∑ g, fiveBusDswSchedule.resUp g`), cut-set congestion around
bus 5 renders its reserves undeliverable (`0 < rtValue` and `0 < worstCaseRtValue`). -/
theorem fiveBusDswSchedule_undeliverable :
    aggError fiveBusWorstCaseError ≤ ∑ g, fiveBusDswSchedule.resUp g ∧
      0 < rtValue fiveBusGrid fiveBusForecast fiveBusDswSchedule fiveBusWorstCaseError ∧
      0 < worstCaseRtValue fiveBusGrid fiveBusForecast fiveBusDswSchedule := by
  have hGlobal : aggError fiveBusWorstCaseError ≤ ∑ g, fiveBusDswSchedule.resUp g := by
    simp [aggError_apply, fiveBusWorstCaseError, fiveBusDswSchedule,
      Fin.sum_univ_four, Fin.sum_univ_five]
  have hBottleneck :
      (∑ g : Fin 4, if fiveBusGenBus g ∉ ({4} : Finset (Fin 5)) then
          fiveBusDswSchedule.resUp g else 0) +
        cutHeadroom fiveBusGrid fiveBusForecast fiveBusInc fiveBusDswSchedule {4} <
      ∑ n ∈ ({4} : Finset (Fin 5))ᶜ, fiveBusWorstCaseError n := by
    have hRes : (∑ g : Fin 4, if fiveBusGenBus g ∉ ({4} : Finset (Fin 5)) then
        fiveBusDswSchedule.resUp g else 0) = 0 := by
      simp [Fin.sum_univ_four, fiveBusGenBus, fiveBusDswSchedule]
    have hHead :
        cutHeadroom fiveBusGrid fiveBusForecast fiveBusInc fiveBusDswSchedule {4} = 1 / 11 := by
      simp [cutHeadroom_apply, Fin.sum_univ_six, fiveBusInc, fiveBusGrid, daFlow_apply,
        fiveBusPtdf, fiveBusGenBus, fiveBusDswSchedule, fiveBusForecast,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_five]
      norm_num
    have hDem : ∑ n ∈ ({4} : Finset (Fin 5))ᶜ, fiveBusWorstCaseError n = 2 := by
      have hCompl : ({4} : Finset (Fin 5))ᶜ = {0, 1, 2, 3} := by decide
      rw [hCompl]; simp [fiveBusWorstCaseError]
    linarith
  exact ⟨hGlobal, undeliverable_of_cut_bottleneck isKclConsistentPTDF_fiveBus isGenAtBus_fiveBus
    (by norm_num [fiveBusGrid]) fiveBusDswSchedule fiveBusWorstCaseError_mem_uncertaintySet
    {4} hBottleneck⟩

/-- Day-ahead `CCG` schedule for the 5-bus benchmark: retains the same DA energy dispatch
`![2, 2, 1, 6]` while shifting upward reserve to bus 3 (`resUp = ![0, 2, 0, 0]`). -/
def fiveBusCcgSchedule : DayAheadSchedule (Fin 4) where
  gen := ![2, 2, 1, 6]
  resUp := ![0, 2, 0, 0]
  resDown := ![0, 2, 0, 1]

/-- Day-ahead feasibility of `fiveBusCcgSchedule`. -/
theorem isDaFeasible_fiveBusCcgSchedule :
    IsDaFeasible fiveBusGrid fiveBusForecast fiveBusCcgSchedule :=
  isDaFeasible_fiveBus_of_resUp (by norm_num) (by norm_num) (by norm_num)

/-- Shifting upward reserve to bus 3 in `fiveBusCcgSchedule` completely eliminates real-time
reserve undeliverability across the entire uncertainty set `uncertaintySet fiveBusForecast`. -/
theorem worstCaseRtValue_fiveBusCcgSchedule :
    worstCaseRtValue fiveBusGrid fiveBusForecast fiveBusCcgSchedule = 0 := by
  refine worstCaseRtValue_eq_zero_of_forall (by norm_num [fiveBusForecast])
    (by norm_num [fiveBusForecast]) (by norm_num [fiveBusGrid]) fun ξ hξ ↦ ?_
  rw [mem_uncertaintySet_iff, boxLower_fiveBusForecast, boxUpper_fiveBusForecast] at hξ
  rcases hξ with ⟨_, hLo, hHi⟩
  have h0 : ξ 0 = 0 := le_antisymm (by simpa using hHi 0) (by simpa using hLo 0)
  have h1 : ξ 1 = 0 := le_antisymm (by simpa using hHi 1) (by simpa using hLo 1)
  have h2Lo : -2 ≤ ξ 2 := by simpa using hLo 2
  have h2Hi : ξ 2 ≤ 2 := by simpa using hHi 2
  have h3 : ξ 3 = 0 := le_antisymm (by simpa using hHi 3) (by simpa using hLo 3)
  have h4Lo : -1 ≤ ξ 4 := by simpa using hLo 4
  have h4Hi : ξ 4 ≤ 0 := by simpa using hHi 4
  let pRec : Fin 4 → ℝ := ![0, ξ 2, 0, ξ 4]
  refine deliverable_of_nodal_reserve fiveBusGrid fiveBusForecast fiveBusCcgSchedule ξ
    isDaFeasible_fiveBusCcgSchedule (by norm_num [fiveBusGrid]) pRec
    (by ext n; fin_cases n <;> simp [pRec, fiveBusGrid, fiveBusGenBus, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, h0, h1, h3])
    (by simp [pRec, aggError_apply, Fin.sum_univ_four, Fin.sum_univ_five, h0, h1, h3])
    (fun g ↦ by fin_cases g <;> simp [pRec, fiveBusCcgSchedule] <;> linarith)
    (fun g ↦ by fin_cases g <;> simp [pRec, fiveBusCcgSchedule] <;> linarith)

/-! ### 4. Two-Bus Energy-Curtailment Transmission-Headroom Witness (Section IV-C) -/

/-- Directed transmission incidence for the two-bus energy-curtailment witness (`0 → 1`). -/
def twoBusCurtailInc : LineIncidence (Fin 2) (Fin 1) where
  fromBus := fun _ ↦ 0
  toBus := fun _ ↦ 1

/-- Two-bus power grid witnessing how DA energy-dispatch curtailment creates recourse transmission
headroom (`fmax - daFlow`) to eliminate RT line violations. -/
def twoBusCurtailGrid : PowerGrid (Fin 2) (Fin 1) (Fin 2) where
  ptdf := Matrix.of fun _ n ↦ if n = 0 then 0 else -1
  genBus := ElectricalNetwork.assignmentMatrix ![0, 1]
  lineMax := ![10]
  genMin := ![0, 0]
  genMax := ![12, 10]
  costEnergy := ![0, 20]
  costResUp := ![5, 5]
  costResDown := ![5, 5]
  violPenalty := 1000

/-- KCL consistency of `twoBusCurtailGrid` with respect to `twoBusCurtailInc`. -/
theorem isKclConsistentPTDF_twoBusCurtail :
    IsKclConsistentPTDF twoBusCurtailGrid twoBusCurtailInc := by
  rw [isKclConsistentPTDF_iff]
  intro P hbal n
  rw [Fin.sum_univ_two] at hbal
  fin_cases n <;>
    simp [twoBusCurtailGrid, twoBusCurtailInc, Matrix.mulVec, dotProduct, Fin.sum_univ_two];
    linarith

/-- Two-bus net demand forecast with uncertain net demand at bus 1 ($\alpha = 1 / 2$). -/
def twoBusCurtailForecast : DemandForecast (Fin 2) (Fin 2) where
  nominal := ![0, 10]
  scenarios := ![ ![0, -2], ![0, 2] ]
  reliability := 1 / 2

private lemma twoBus_scenarioAggError_le (k : Fin 2) :
    -2 ≤ scenarioAggError twoBusCurtailForecast k ∧
      scenarioAggError twoBusCurtailForecast k ≤ 2 := by
  fin_cases k <;> simp [scenarioAggError_apply, twoBusCurtailForecast, Fin.sum_univ_two]

private lemma twoBus_scenarioAggError_ends :
    scenarioAggError twoBusCurtailForecast 0 = -2 ∧
      scenarioAggError twoBusCurtailForecast 1 = 2 :=
  ⟨by simp [scenarioAggError_apply, twoBusCurtailForecast, Fin.sum_univ_two],
   by simp [scenarioAggError_apply, twoBusCurtailForecast, Fin.sum_univ_two]⟩

private lemma reqResUp_twoBusCurtailForecast : reqResUp twoBusCurtailForecast = 2 := by
  rw [reqResUp_apply]
  refine empiricalQuantile_eq_of_cdf_bounds (scenarioAggError twoBusCurtailForecast)
    (by norm_num [twoBusCurtailForecast]) (by norm_num [twoBusCurtailForecast]) (fun y hy ↦ ?_) ?_
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply, Fin.sum_univ_two]
    have hLe1 : (Set.Iic y).indicator (1 : ℝ → ℝ) (scenarioAggError twoBusCurtailForecast 0) ≤ 1 :=
      Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    have hind1 : (Set.Iic y).indicator (1 : ℝ → ℝ) (scenarioAggError twoBusCurtailForecast 1) = 0 :=
      Set.indicator_of_notMem (by rw [twoBus_scenarioAggError_ends.2]; exact not_le_of_gt hy) _
    rw [show ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ = 1 / 2 by norm_num,
      show (1 + twoBusCurtailForecast.reliability) / 2 = 3 / 4 by norm_num [twoBusCurtailForecast],
      hind1]
    linarith
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply]
    have hind : ∀ k : Fin 2,
        (Set.Iic (2 : ℝ)).indicator (1 : ℝ → ℝ) (scenarioAggError twoBusCurtailForecast k) = 1 :=
      fun k ↦ Set.indicator_of_mem (Set.mem_Iic.mpr (twoBus_scenarioAggError_le k).2) _
    simp only [hind, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    norm_num [twoBusCurtailForecast]

private lemma reqResDown_twoBusCurtailForecast : reqResDown twoBusCurtailForecast = -2 := by
  rw [reqResDown_apply]
  refine empiricalQuantile_eq_of_cdf_bounds (scenarioAggError twoBusCurtailForecast)
    (by norm_num [twoBusCurtailForecast]) (by norm_num [twoBusCurtailForecast]) (fun y hy ↦ ?_) ?_
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply]
    have hind : ∀ k : Fin 2,
        (Set.Iic y).indicator (1 : ℝ → ℝ) (scenarioAggError twoBusCurtailForecast k) = 0 :=
      fun k ↦ Set.indicator_of_notMem
        (not_le_of_gt (hy.trans_le (twoBus_scenarioAggError_le k).1)) _
    simp only [hind, Finset.sum_const_zero, mul_zero]
    norm_num [twoBusCurtailForecast]
  · rw [ProbabilityTheory.empiricalCdfOfFintype_apply, Fin.sum_univ_two]
    have hind0 : (Set.Iic (-2 : ℝ)).indicator (1 : ℝ → ℝ)
        (scenarioAggError twoBusCurtailForecast 0) = 1 :=
      Set.indicator_of_mem (Set.mem_Iic.mpr twoBus_scenarioAggError_ends.1.le) _
    have hNn : 0 ≤ (Set.Iic (-2 : ℝ)).indicator (1 : ℝ → ℝ)
        (scenarioAggError twoBusCurtailForecast 1) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rw [show ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ = 1 / 2 by norm_num,
      show (1 - twoBusCurtailForecast.reliability) / 2 = 1 / 4 by norm_num [twoBusCurtailForecast],
      hind0]
    linarith

private lemma boxLower_twoBusCurtailForecast :
    boxLower twoBusCurtailForecast = ![0, -2] := by
  ext n; rw [boxLower_apply]
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
  · fin_cases n <;> dsimp <;>
      [exact Finset.inf'_le (f := fun k ↦ twoBusCurtailForecast.scenarios k 0) (Finset.mem_univ 0);
       exact Finset.inf'_le (f := fun k ↦ twoBusCurtailForecast.scenarios k 1) (Finset.mem_univ 0)]
  · fin_cases n <;> fin_cases k <;> norm_num [twoBusCurtailForecast]

private lemma boxUpper_twoBusCurtailForecast :
    boxUpper twoBusCurtailForecast = ![0, 2] := by
  ext n; rw [boxUpper_apply]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_) ?_
  · fin_cases n <;> fin_cases k <;> norm_num [twoBusCurtailForecast]
  · fin_cases n <;> dsimp <;>
      [exact Finset.le_sup' (f := fun k ↦ twoBusCurtailForecast.scenarios k 0) (Finset.mem_univ 0);
       exact Finset.le_sup' (f := fun k ↦ twoBusCurtailForecast.scenarios k 1) (Finset.mem_univ 1)]

/-- Uncurtailed two-bus DA schedule (`gen = ![10, 0]`): saturates line `0 → 1` at `10`, leaving
zero recourse transmission headroom. -/
def twoBusNoCurtailSchedule : DayAheadSchedule (Fin 2) where
  gen := ![10, 0]
  resUp := ![2, 0]
  resDown := ![2, 0]

/-- Curtailed two-bus DA schedule (`gen = ![8, 2]`): backs down DA dispatch at bus 0 by `2` MW
while holding the reserve schedule fixed, creating `2` MW of recourse transmission headroom. -/
def twoBusCurtailSchedule : DayAheadSchedule (Fin 2) where
  gen := ![8, 2]
  resUp := ![2, 0]
  resDown := ![2, 0]

private lemma isDaFeasible_twoBusCurtail_of_gen {p₀ p₁ : ℝ} (hbal : p₀ + p₁ = 10)
    (hp₀ : 2 ≤ p₀ ∧ p₀ ≤ 10) :
    IsDaFeasible twoBusCurtailGrid twoBusCurtailForecast ⟨![p₀, p₁], ![2, 0], ![2, 0]⟩ := by
  rw [isDaFeasible_iff, reqResUp_twoBusCurtailForecast, reqResDown_twoBusCurtailForecast]
  refine ⟨by simp [twoBusCurtailForecast, Fin.sum_univ_two, hbal],
    by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two],
    fun l ↦ ?_, fun l ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  all_goals
    first
    | (fin_cases l; simp [daFlow_apply, twoBusCurtailGrid, twoBusCurtailForecast,
        ElectricalNetwork.assignmentMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two];
        linarith)
    | (fin_cases g <;> simp [twoBusCurtailGrid] <;> linarith)

/-- **Energy-curtailment transmission-headroom witness**: curtailing DA energy dispatch at bus 0
from `10` to `8` (`twoBusCurtailSchedule` vs. `twoBusNoCurtailSchedule`) strictly increases
recourse transmission headroom $f^{\max} - \dot{f}^e$ from `0` to `2` and eliminates RT line
violations across the entire uncertainty set. -/
theorem curtailment_eliminates_rt_violation :
    IsDaFeasible twoBusCurtailGrid twoBusCurtailForecast twoBusNoCurtailSchedule ∧
      IsDaFeasible twoBusCurtailGrid twoBusCurtailForecast twoBusCurtailSchedule ∧
      twoBusCurtailSchedule.gen 0 < twoBusNoCurtailSchedule.gen 0 ∧
      twoBusCurtailGrid.lineMax 0 -
          daFlow twoBusCurtailGrid twoBusCurtailForecast twoBusNoCurtailSchedule 0 <
        twoBusCurtailGrid.lineMax 0 -
          daFlow twoBusCurtailGrid twoBusCurtailForecast twoBusCurtailSchedule 0 ∧
      0 < worstCaseRtValue twoBusCurtailGrid twoBusCurtailForecast twoBusNoCurtailSchedule ∧
      worstCaseRtValue twoBusCurtailGrid twoBusCurtailForecast twoBusCurtailSchedule = 0 := by
  have hDaNo : IsDaFeasible twoBusCurtailGrid twoBusCurtailForecast twoBusNoCurtailSchedule :=
    isDaFeasible_twoBusCurtail_of_gen (by norm_num) (by norm_num)
  have hDaYes : IsDaFeasible twoBusCurtailGrid twoBusCurtailForecast twoBusCurtailSchedule :=
    isDaFeasible_twoBusCurtail_of_gen (by norm_num) (by norm_num)
  have hGenCurtail : twoBusCurtailSchedule.gen 0 < twoBusNoCurtailSchedule.gen 0 := by
    simp [twoBusCurtailSchedule, twoBusNoCurtailSchedule]; norm_num
  have hHeadroom :
      twoBusCurtailGrid.lineMax 0 -
          daFlow twoBusCurtailGrid twoBusCurtailForecast twoBusNoCurtailSchedule 0 <
        twoBusCurtailGrid.lineMax 0 -
          daFlow twoBusCurtailGrid twoBusCurtailForecast twoBusCurtailSchedule 0 := by
    simp [daFlow_apply, twoBusCurtailGrid, twoBusNoCurtailSchedule, twoBusCurtailSchedule,
      twoBusCurtailForecast, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hWorstPos :
      0 < worstCaseRtValue twoBusCurtailGrid twoBusCurtailForecast twoBusNoCurtailSchedule := by
    let ξwc : Fin 2 → ℝ := ![0, 2]
    have hξMem : ξwc ∈ uncertaintySet twoBusCurtailForecast := by
      rw [mem_uncertaintySet_iff, reqResUp_twoBusCurtailForecast, reqResDown_twoBusCurtailForecast,
        boxLower_twoBusCurtailForecast, boxUpper_twoBusCurtailForecast]
      refine ⟨⟨by simp [aggError_apply, ξwc, Fin.sum_univ_two],
          by simp [aggError_apply, ξwc, Fin.sum_univ_two]⟩, fun n ↦ ?_, fun n ↦ ?_⟩
      · fin_cases n <;> dsimp <;> norm_num [ξwc]
      · fin_cases n <;> dsimp <;> norm_num [ξwc]
    have hBottleneck :
        (∑ g : Fin 2, if (![0, 1] : Fin 2 → Fin 2) g ∉ ({0} : Finset (Fin 2)) then
            twoBusNoCurtailSchedule.resUp g else 0) +
          cutHeadroom twoBusCurtailGrid twoBusCurtailForecast twoBusCurtailInc
            twoBusNoCurtailSchedule {0} <
        ∑ n ∈ ({0} : Finset (Fin 2))ᶜ, ξwc n := by
      rw [show ({0} : Finset (Fin 2))ᶜ = {1} by decide]
      simp [Fin.sum_univ_two, cutHeadroom_apply, twoBusCurtailInc, twoBusCurtailGrid,
        daFlow_apply, twoBusNoCurtailSchedule, twoBusCurtailForecast, Matrix.mulVec,
        dotProduct, ξwc]
    exact (undeliverable_of_cut_bottleneck isKclConsistentPTDF_twoBusCurtail rfl
      (by norm_num [twoBusCurtailGrid]) twoBusNoCurtailSchedule hξMem {0} hBottleneck).2
  have hWorstZero :
      worstCaseRtValue twoBusCurtailGrid twoBusCurtailForecast twoBusCurtailSchedule = 0 := by
    refine worstCaseRtValue_eq_zero_of_forall (by norm_num [twoBusCurtailForecast])
      (by norm_num [twoBusCurtailForecast]) (by norm_num [twoBusCurtailGrid]) fun ξ hξ ↦ ?_
    rw [mem_uncertaintySet_iff, boxLower_twoBusCurtailForecast,
      boxUpper_twoBusCurtailForecast] at hξ
    rcases hξ with ⟨_, hLo, hHi⟩
    have h0 : ξ 0 = 0 := le_antisymm (by simpa using hHi 0) (by simpa using hLo 0)
    have h1Lo : -2 ≤ ξ 1 := by simpa using hLo 1
    have h1Hi : ξ 1 ≤ 2 := by simpa using hHi 1
    let pRec : Fin 2 → ℝ := ![ξ 1, 0]
    refine deliverable_of_headroom_and_local_reserve twoBusCurtailGrid twoBusCurtailForecast
      twoBusCurtailSchedule ξ (by norm_num [twoBusCurtailGrid]) pRec
      (by simp [pRec, aggError_apply, Fin.sum_univ_two, h0])
      (fun g ↦ by fin_cases g <;> simp [pRec, twoBusCurtailSchedule]; linarith)
      (fun g ↦ by fin_cases g <;> simp [pRec, twoBusCurtailSchedule]; linarith)
      (fun l ↦ by fin_cases l; simp [daFlow_apply, twoBusCurtailGrid, twoBusCurtailSchedule,
        twoBusCurtailForecast, pRec, ElectricalNetwork.assignmentMatrix_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith)
      (fun l ↦ by fin_cases l; simp [daFlow_apply, twoBusCurtailGrid, twoBusCurtailSchedule,
        twoBusCurtailForecast, pRec, ElectricalNetwork.assignmentMatrix_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith)
  exact ⟨hDaNo, hDaYes, hGenCurtail, hHeadroom, hWorstPos, hWorstZero⟩

end Papers.arxiv_2603_16752
