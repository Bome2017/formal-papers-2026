module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Hoang, Zhengyi Wang, Leila Zerrouki,
   Daniel Delahaye, "Regulation Zero 2: A Flow-Centric Sequential Regulation Planning Framework
   to Counter Regulation Cascading in Pre-tactical Air Traffic Flow Management",
   arXiv:2604.19641v1, https://arxiv.org/abs/2604.19641v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2604_19641.RegularizedPolicy
public import Papers.arxiv_2604_19641.SlotAllocation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flow-Centric DCB Heuristics, Footprint Graphs, Rate Initialization, and Hierarchical MCTS

Formalizes the flow-centric Demand-Capacity Balancing (DCB) heuristics (`NomRel` and `InLoad`),
Jaccard demand-impact similarity and flight-footprint similarity graphs, overload-weighted demand
shares and candidate entry-rate initialization, and the hierarchical Monte-Carlo Tree Search (MCTS)
priors, exploration decay, value backups, and regularized-policy bridge from Hoang, Wang, Zerrouki,
and Delahaye, *Regulation Zero 2: A Flow-Centric Sequential Regulation Planning Framework to Counter
Regulation Cascading in Pre-tactical Air Traffic Flow Management* (`arXiv:2604.19641v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_19641.flightFootprint`, `Papers.arxiv_2604_19641.flowFootprint`,
  `Papers.arxiv_2604_19641.flowMinEntry`, `Papers.arxiv_2604_19641.flowMaxEntry`,
  `Papers.arxiv_2604_19641.touchedWindow`, `Papers.arxiv_2604_19641.hotVolumes`,
  `Papers.arxiv_2604_19641.touchedCells`, `Papers.arxiv_2604_19641.hotCellsAt`,
  `Papers.arxiv_2604_19641.hotCells`: flight/flow footprints, touched time-bin windows, and hot
  volumes/cells.
- `Papers.arxiv_2604_19641.flowWithinBinEntries`, `Papers.arxiv_2604_19641.flowRollingDemand`,
  `Papers.arxiv_2604_19641.sum_finpartition_flowRollingDemand`,
  `Papers.arxiv_2604_19641.nomRel`, `Papers.arxiv_2604_19641.overflowWindow`,
  `Papers.arxiv_2604_19641.inLoadAft`, `Papers.arxiv_2604_19641.inLoadBef`,
  `Papers.arxiv_2604_19641.inLoad`, `Papers.arxiv_2604_19641.inLoadAft_sub_inLoadBef_le`:
  flow-attributed rolling-hour demand partition decomposition, Nominal Relief (`NomRel`), and
  Induced Overload (`InLoad`) bounds.
- `Papers.arxiv_2604_19641.setJaccard`, `Papers.arxiv_2604_19641.footprintJaccard`,
  `Papers.arxiv_2604_19641.EGLMUVertex`, `Papers.arxiv_2604_19641.jaccard_eglmu_figure6`,
  `Papers.arxiv_2604_19641.footprintSimilarityGraph`, `Papers.arxiv_2604_19641.flowSelector`:
  Jaccard demand-impact similarity, EGLMU airspace benchmark, thresholded similarity graph, and
  monotonic connected-component refinement.
- `Papers.arxiv_2604_19641.hotspotEffectiveWindow`, `Papers.arxiv_2604_19641.minWindowCapacity`,
  `Papers.arxiv_2604_19641.overloadWeight`, `Papers.arxiv_2604_19641.weightedDemandShare`,
  `Papers.arxiv_2604_19641.hourlyFlowDemand`, `Papers.arxiv_2604_19641.nominalRate`,
  `Papers.arxiv_2604_19641.candidateRateGrid`: conservative hotspot capacity, overload-weighted
  demand shares, nominal metering rates, and multiplicative grid perturbations.
- `Papers.arxiv_2604_19641.planTransitionPMF`, `Papers.arxiv_2604_19641.discountedReturn`,
  `Papers.arxiv_2604_19641.trajectoryStepRewards`,
  `Papers.arxiv_2604_19641.discountedReturn_one_trajectoryStepRewards`,
  `Papers.arxiv_2604_19641.hotspotSeverity`, `Papers.arxiv_2604_19641.hotspotPriorPMF`,
  `Papers.arxiv_2604_19641.abs_puctScore_sub_le_of_linear_visits`,
  `Papers.arxiv_2604_19641.MCTSNodeStats`, `Papers.arxiv_2604_19641.backupList_from_zero`,
  `Papers.arxiv_2604_19641.optHotspotPMF_hotspotPriorPMF_eq_gibbsPMF`,
  `Papers.arxiv_2604_19641.regulationZero_regularized_policy_bridge`: MCTS transition kernel,
  discounted return telescoping, tempered softmax hotspot prior, PUCT exploration decay, node
  value backups, and nested KL-regularized policy bridge.

## Source correspondence

- Section III-B1: `flightFootprint`,
  `flowFootprint`, `flowMinEntry`, `flowMaxEntry`, `touchedWindow`, `touchedWindow_nonempty_iff`,
  `entryBin_mem_touchedWindow`.
- Section III-B2: `hotVolumes`, `touchedCells`, `hotCellsAt`,
  `hotCells`, `flowWithinBinEntries`, `flowRollingDemand`, `sum_finpartition_flowRollingDemand`,
  `nomRel`, `overflowWindow`, `overflowCells`, `inLoadAft`, `inLoadBef`, `inLoad`,
  `inLoadBef_le_inLoadAft`, `inLoad_nonpos`, `inLoadAft_sub_inLoadBef_le`.
- Section III-C1: `setJaccard`, `footprintJaccard`, `EGLMUVertex`,
  `jaccard_eglmu_figure6`, `footprintSimilarityGraph`, `footprintSimilarityGraph_anti`,
  `footprintSimilarityGraph_connectedComponentMk_supp_anti`, `flowSelector`,
  `hotspotEffectiveWindow`, `minWindowCapacity`, `overloadWeight`, `weightedDemandShare`,
  `hourlyFlowDemand`, `nominalRate`, `candidateRateGrid`.
- Section III-D and Appendix A.1:
  `planTransitionPMF`, `discountedReturn`, `trajectoryStepRewards`,
  `discountedReturn_one_trajectoryStepRewards`, `hotspotSeverity`,
  `hotspotSeverity_pos_of_isHotspot`, `hotspotPriorPMF`, `hotspotPriorPMF_ne_zero`,
  `abs_puctScore_sub_le_of_linear_visits`, `MCTSNodeStats`, `qValue`, `backupStep`, `backupList`,
  `backupList_from_zero`, `optHotspotPMF_hotspotPriorPMF_eq_gibbsPMF`,
  `regulationZero_regularized_policy_bridge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19641

open scoped BigOperators

/-! ### Flight and Flow Footprints, Touched Windows, `NomRel`, and `InLoad` -/

/-- Traffic-volume footprint $\mathrm{Foot}(f) = \{v \in \mathcal{V} : e_{v,f} \text{ defined}\}$
of a flight `f`. -/
def flightFootprint {V F : Type*} [Fintype V] (entryTime : V → F → Option ℝ) (f : F) : Finset V :=
  Finset.univ.filter fun v ↦ (entryTime v f).isSome

/-- Definitional unfolding of `flightFootprint`. -/
lemma flightFootprint_def {V F : Type*} [Fintype V] (entryTime : V → F → Option ℝ) (f : F) :
    flightFootprint entryTime f = Finset.univ.filter fun v ↦ (entryTime v f).isSome := by rfl

/-- Membership characterization for `flightFootprint`. -/
@[simp, grind =] lemma mem_flightFootprint_iff {V F : Type*} [Fintype V]
    {entryTime : V → F → Option ℝ} {f : F} {v : V} :
    v ∈ flightFootprint entryTime f ↔ (entryTime v f).isSome := by simp [flightFootprint]

/-- Flow footprint $\mathrm{Foot}(\mathcal{C}) = \bigcup_{f \in \mathcal{C}} \mathrm{Foot}(f)$ of a
flight set `C`. -/
def flowFootprint {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (C : Finset F) : Finset V :=
  C.biUnion (flightFootprint entryTime)

/-- Definitional unfolding of `flowFootprint`. -/
lemma flowFootprint_def {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (C : Finset F) :
    flowFootprint entryTime C = C.biUnion (flightFootprint entryTime) := by rfl

/-- The footprint of the empty flow is empty. -/
@[simp, grind =] lemma flowFootprint_empty {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) : flowFootprint entryTime (∅ : Finset F) = ∅ := by
  simp [flowFootprint]

/-- Membership characterization for `flowFootprint`. -/
@[simp, grind =] lemma mem_flowFootprint_iff {V F : Type*} [Fintype V] [DecidableEq V]
    {entryTime : V → F → Option ℝ} {C : Finset F} {v : V} :
    v ∈ flowFootprint entryTime C ↔ ∃ f ∈ C, (entryTime v f).isSome := by simp [flowFootprint]

/-- Subset of flights in `C` traversing volume `v`. -/
def flowTraversingFlights {V F : Type*} (entryTime : V → F → Option ℝ) (v : V) (C : Finset F) :
    Finset F :=
  C.filter fun f ↦ (entryTime v f).isSome

/-- Definitional unfolding of `flowTraversingFlights`. -/
lemma flowTraversingFlights_def {V F : Type*} (entryTime : V → F → Option ℝ) (v : V)
    (C : Finset F) :
    flowTraversingFlights entryTime v C = C.filter fun f ↦ (entryTime v f).isSome := by rfl

/-- Membership characterization for `flowTraversingFlights`. -/
@[simp, grind =] lemma mem_flowTraversingFlights_iff {V F : Type*} {entryTime : V → F → Option ℝ}
    {v : V} {C : Finset F} {f : F} :
    f ∈ flowTraversingFlights entryTime v C ↔ f ∈ C ∧ (entryTime v f).isSome := by
  simp [flowTraversingFlights]

/-- `flowTraversingFlights` at `v` is nonempty if and only if `v ∈ flowFootprint entryTime C`. -/
lemma flowTraversingFlights_nonempty_iff {V F : Type*} [Fintype V] [DecidableEq V]
    {entryTime : V → F → Option ℝ} {v : V} {C : Finset F} :
    (flowTraversingFlights entryTime v C).Nonempty ↔ v ∈ flowFootprint entryTime C := by
  simp [Finset.Nonempty]

/-- Earliest entry timestamp
$e_{v,\min} = \min_{f \in \mathcal{C},\,v \in \mathrm{Foot}(f)} e_{v,f}$
of flow `C` into volume `v ∈ flowFootprint entryTime C`. -/
noncomputable def flowMinEntry {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) {v : V} {C : Finset F}
    (hv : v ∈ flowFootprint entryTime C) : ℝ :=
  (flowTraversingFlights entryTime v C).inf' (flowTraversingFlights_nonempty_iff.mpr hv)
    fun f ↦ (entryTime v f).getD 0

/-- Definitional unfolding of `flowMinEntry`. -/
lemma flowMinEntry_def {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) {v : V} {C : Finset F}
    (hv : v ∈ flowFootprint entryTime C) :
    flowMinEntry entryTime hv =
      (flowTraversingFlights entryTime v C).inf' (flowTraversingFlights_nonempty_iff.mpr hv)
        fun f ↦ (entryTime v f).getD 0 := by rfl

/-- Latest entry timestamp
$e_{v,\max} = \max_{f \in \mathcal{C},\,v \in \mathrm{Foot}(f)} e_{v,f}$
of flow `C` into volume `v ∈ flowFootprint entryTime C`. -/
noncomputable def flowMaxEntry {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) {v : V} {C : Finset F}
    (hv : v ∈ flowFootprint entryTime C) : ℝ :=
  (flowTraversingFlights entryTime v C).sup' (flowTraversingFlights_nonempty_iff.mpr hv)
    fun f ↦ (entryTime v f).getD 0

/-- Definitional unfolding of `flowMaxEntry`. -/
lemma flowMaxEntry_def {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) {v : V} {C : Finset F}
    (hv : v ∈ flowFootprint entryTime C) :
    flowMaxEntry entryTime hv =
      (flowTraversingFlights entryTime v C).sup' (flowTraversingFlights_nonempty_iff.mpr hv)
        fun f ↦ (entryTime v f).getD 0 := by rfl

/-- `flowMinEntry` lower-bounds the entry time of every flight in `C` traversing `v`. -/
lemma flowMinEntry_le_of_mem {V F : Type*} [Fintype V] [DecidableEq V]
    {entryTime : V → F → Option ℝ} {v : V} {C : Finset F}
    (hv : v ∈ flowFootprint entryTime C) {f : F} {e : ℝ}
    (hf : f ∈ C) (he : entryTime v f = some e) : flowMinEntry entryTime hv ≤ e := by
  have hmem : f ∈ flowTraversingFlights entryTime v C := by simp [hf, he]
  have hle := Finset.inf'_le (fun g ↦ (entryTime v g).getD 0) hmem
  rw [flowMinEntry_def]
  simpa only [he, Option.getD_some] using hle

/-- `flowMaxEntry` upper-bounds the entry time of every flight in `C` traversing `v`. -/
lemma le_flowMaxEntry_of_mem {V F : Type*} [Fintype V] [DecidableEq V]
    {entryTime : V → F → Option ℝ} {v : V} {C : Finset F}
    (hv : v ∈ flowFootprint entryTime C) {f : F} {e : ℝ}
    (hf : f ∈ C) (he : entryTime v f = some e) : e ≤ flowMaxEntry entryTime hv := by
  have hmem : f ∈ flowTraversingFlights entryTime v C := by simp [hf, he]
  have hle := Finset.le_sup' (fun g ↦ (entryTime v g).getD 0) hmem
  rw [flowMaxEntry_def]
  simpa only [he, Option.getD_some] using hle

/-- `flowMinEntry` is attained by some flight in `C` traversing `v`. -/
lemma exists_mem_eq_flowMinEntry {V F : Type*} [Fintype V] [DecidableEq V]
    {entryTime : V → F → Option ℝ} {v : V} {C : Finset F}
    (hv : v ∈ flowFootprint entryTime C) :
    ∃ f ∈ C, entryTime v f = some (flowMinEntry entryTime hv) := by
  obtain ⟨f, hf, hval⟩ := Finset.exists_mem_eq_inf'
    (flowTraversingFlights_nonempty_iff.mpr hv) fun g ↦ (entryTime v g).getD 0
  obtain ⟨hfC, hs⟩ := mem_flowTraversingFlights_iff.mp hf
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
  rw [← flowMinEntry_def entryTime hv, he, Option.getD_some] at hval
  exact ⟨f, hfC, hval ▸ he⟩

/-- `flowMaxEntry` is attained by some flight in `C` traversing `v`. -/
lemma exists_mem_eq_flowMaxEntry {V F : Type*} [Fintype V] [DecidableEq V]
    {entryTime : V → F → Option ℝ} {v : V} {C : Finset F}
    (hv : v ∈ flowFootprint entryTime C) :
    ∃ f ∈ C, entryTime v f = some (flowMaxEntry entryTime hv) := by
  obtain ⟨f, hf, hval⟩ := Finset.exists_mem_eq_sup'
    (flowTraversingFlights_nonempty_iff.mpr hv) fun g ↦ (entryTime v g).getD 0
  obtain ⟨hfC, hs⟩ := mem_flowTraversingFlights_iff.mp hf
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
  rw [← flowMaxEntry_def entryTime hv, he, Option.getD_some] at hval
  exact ⟨f, hfC, hval ▸ he⟩

/-- `flowMinEntry` never exceeds `flowMaxEntry`. -/
lemma flowMinEntry_le_flowMaxEntry {V F : Type*} [Fintype V] [DecidableEq V]
    {entryTime : V → F → Option ℝ} {v : V} {C : Finset F}
    (hv : v ∈ flowFootprint entryTime C) :
    flowMinEntry entryTime hv ≤ flowMaxEntry entryTime hv := by
  obtain ⟨f, hfC, he⟩ := exists_mem_eq_flowMinEntry hv
  exact le_flowMaxEntry_of_mem hv hfC he

/-- Touched time-bin window
$\mathcal{I}_{v,\mathcal{C}} = [b(e_{v,\min}), b(e_{v,\max})]_{\mathbb{Z}}$
when $v \in \mathrm{Foot}(\mathcal{C})$, and $\emptyset$ otherwise. -/
noncomputable def touchedWindow {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (v : V) (C : Finset F) : Finset ℤ :=
  if hv : v ∈ flowFootprint entryTime C then
    discreteInterval (entryBin (flowMinEntry entryTime hv)) (entryBin (flowMaxEntry entryTime hv))
  else ∅

/-- Definitional unfolding of `touchedWindow`. -/
lemma touchedWindow_def {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (v : V) (C : Finset F) :
    touchedWindow entryTime v C =
      if hv : v ∈ flowFootprint entryTime C then
        discreteInterval (entryBin (flowMinEntry entryTime hv))
          (entryBin (flowMaxEntry entryTime hv))
      else ∅ := by rfl

/-- The touched window of the empty flow at any volume is empty. -/
@[simp, grind =] lemma touchedWindow_empty {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (v : V) : touchedWindow entryTime v (∅ : Finset F) = ∅ := by
  simp [touchedWindow]

/-- Outside `flowFootprint entryTime C`, `touchedWindow` is empty. -/
lemma touchedWindow_eq_empty_of_notMem {V F : Type*} [Fintype V] [DecidableEq V]
    {entryTime : V → F → Option ℝ} {v : V} {C : Finset F}
    (hv : v ∉ flowFootprint entryTime C) : touchedWindow entryTime v C = ∅ := by
  simp [touchedWindow, hv]

/-- `touchedWindow entryTime v C` is nonempty if and only if `v ∈ flowFootprint entryTime C`. -/
@[simp] theorem touchedWindow_nonempty_iff {V F : Type*} [Fintype V] [DecidableEq V]
    {entryTime : V → F → Option ℝ} {v : V} {C : Finset F} :
    (touchedWindow entryTime v C).Nonempty ↔ v ∈ flowFootprint entryTime C := by
  by_cases hv : v ∈ flowFootprint entryTime C
  · simp only [touchedWindow, hv, ↓reduceDIte, iff_true]
    exact ⟨entryBin (flowMinEntry entryTime hv),
      mem_discreteInterval_iff.mpr ⟨le_rfl, entryBin_mono (flowMinEntry_le_flowMaxEntry hv)⟩⟩
  · simp [touchedWindow, hv]

/-- Every flight `f ∈ C` entering `v` at timestamp `e` lands in `touchedWindow entryTime v C`. -/
theorem entryBin_mem_touchedWindow {V F : Type*} [Fintype V] [DecidableEq V]
    {entryTime : V → F → Option ℝ} {v : V} {C : Finset F} {f : F} {e : ℝ}
    (hf : f ∈ C) (he : entryTime v f = some e) : entryBin e ∈ touchedWindow entryTime v C := by
  have hv : v ∈ flowFootprint entryTime C := mem_flowFootprint_iff.mpr ⟨f, hf, by simp [he]⟩
  simp only [touchedWindow, hv, ↓reduceDIte, mem_discreteInterval_iff]
  exact ⟨entryBin_mono (flowMinEntry_le_of_mem hv hf he),
    entryBin_mono (le_flowMaxEntry_of_mem hv hf he)⟩

/-- Hot volumes $\mathrm{HV}(\mathcal{C}) = \mathrm{Foot}(\mathcal{C}) \cap
\{v \in \mathcal{V} : \exists t \in \mathcal{I}_{v,\mathcal{C}},\, D_{v,t} \ge C_{v,t}\}$. -/
noncomputable def hotVolumes {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) : Finset V :=
  (flowFootprint entryTime C).filter fun v ↦
    ∃ t ∈ touchedWindow entryTime v C, cap v t ≤ rollingDemand entryTime v t

/-- Definitional unfolding of `hotVolumes`. -/
lemma hotVolumes_def {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) :
    hotVolumes entryTime cap C =
      (flowFootprint entryTime C).filter fun v ↦
        ∃ t ∈ touchedWindow entryTime v C, cap v t ≤ rollingDemand entryTime v t := by rfl

/-- Membership characterization for `hotVolumes`. -/
@[simp, grind =] theorem mem_hotVolumes_iff {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {C : Finset F} {v : V} :
    v ∈ hotVolumes entryTime cap C ↔
      v ∈ flowFootprint entryTime C ∧
        ∃ t ∈ touchedWindow entryTime v C, cap v t ≤ rollingDemand entryTime v t := by
  simp [hotVolumes]

/-- Touched volume-window pairs $\mathrm{TC}(\mathcal{C}) =
\{(v, \mathcal{I}_{v,\mathcal{C}}) : v \in \mathrm{Foot}(\mathcal{C})\}$. -/
noncomputable def touchedCells {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (C : Finset F) : Finset (V × Finset ℤ) :=
  (flowFootprint entryTime C).image fun v ↦ (v, touchedWindow entryTime v C)

/-- Definitional unfolding of `touchedCells`. -/
lemma touchedCells_def {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (C : Finset F) :
    touchedCells entryTime C =
      (flowFootprint entryTime C).image fun v ↦ (v, touchedWindow entryTime v C) := by rfl

/-- Membership characterization for `touchedCells`. -/
@[simp, grind =] lemma mem_touchedCells_iff {V F : Type*} [Fintype V] [DecidableEq V]
    {entryTime : V → F → Option ℝ} {C : Finset F} {p : V × Finset ℤ} :
    p ∈ touchedCells entryTime C ↔
      p.1 ∈ flowFootprint entryTime C ∧ p.2 = touchedWindow entryTime p.1 C := by
  rcases p with ⟨v, I⟩
  simp only [touchedCells, Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨u, hu, huv, huI⟩ ↦ huv ▸ ⟨hu, huI.symm⟩, fun ⟨hv, hI⟩ ↦ ⟨v, hv, rfl, hI.symm⟩⟩

/-- Hot time bins $\mathrm{HC}_v(\mathcal{C}) = \mathcal{I}_{v,\mathcal{C}} \cap
\{t : D_{v,t} \ge C_{v,t}\}$ touched by flow `C` at volume `v`. -/
noncomputable def hotCellsAt {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (v : V) (C : Finset F) : Finset ℤ :=
  (touchedWindow entryTime v C).filter fun t ↦ cap v t ≤ rollingDemand entryTime v t

/-- Definitional unfolding of `hotCellsAt`. -/
lemma hotCellsAt_def {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (v : V) (C : Finset F) :
    hotCellsAt entryTime cap v C =
      (touchedWindow entryTime v C).filter fun t ↦ cap v t ≤ rollingDemand entryTime v t := by rfl

/-- Membership characterization for `hotCellsAt`. -/
@[simp, grind =] lemma mem_hotCellsAt_iff {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {v : V} {C : Finset F} {t : ℤ} :
    t ∈ hotCellsAt entryTime cap v C ↔
      t ∈ touchedWindow entryTime v C ∧ cap v t ≤ rollingDemand entryTime v t := by
  simp [hotCellsAt]

/-- The empty flow has no hot time bins at any volume. -/
@[simp, grind =] lemma hotCellsAt_empty {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (v : V) :
    hotCellsAt entryTime cap v (∅ : Finset F) = ∅ := by simp [hotCellsAt]

/-- `hotCellsAt entryTime cap v C` is nonempty if and only if `v ∈ hotVolumes entryTime cap C`. -/
lemma hotCellsAt_nonempty_iff {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {v : V} {C : Finset F} :
    (hotCellsAt entryTime cap v C).Nonempty ↔ v ∈ hotVolumes entryTime cap C := by
  rw [Finset.Nonempty, mem_hotVolumes_iff]
  simp only [mem_hotCellsAt_iff]
  exact ⟨fun ⟨t, ht, hcap⟩ ↦ ⟨touchedWindow_nonempty_iff.mp ⟨t, ht⟩, t, ht, hcap⟩,
    fun ⟨_, t, ht, hcap⟩ ↦ ⟨t, ht, hcap⟩⟩

/-- Hot volume-cell pairs $\mathrm{HC}(\mathcal{C}) =
\{(v, \mathrm{HC}_v(\mathcal{C})) : v \in \mathrm{Foot}(\mathcal{C})\}$. -/
noncomputable def hotCells {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) : Finset (V × Finset ℤ) :=
  (flowFootprint entryTime C).image fun v ↦ (v, hotCellsAt entryTime cap v C)

/-- Definitional unfolding of `hotCells`. -/
lemma hotCells_def {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) :
    hotCells entryTime cap C =
      (flowFootprint entryTime C).image fun v ↦ (v, hotCellsAt entryTime cap v C) := by rfl

/-- Membership characterization for `hotCells`. -/
@[simp, grind =] lemma mem_hotCells_iff {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {C : Finset F} {p : V × Finset ℤ} :
    p ∈ hotCells entryTime cap C ↔
      p.1 ∈ flowFootprint entryTime C ∧ p.2 = hotCellsAt entryTime cap p.1 C := by
  rcases p with ⟨v, I⟩
  simp only [hotCells, Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨u, hu, huv, huI⟩ ↦ huv ▸ ⟨hu, huI.symm⟩, fun ⟨hv, hI⟩ ↦ ⟨v, hv, rfl, hI.symm⟩⟩

/-- Within-bin entry count $E_{v,t,\mathcal{C}}^{(s)}$ attributed to a flight subset `C` under
delay vector `d`, vanishing outside `timeBinSet`. -/
noncomputable def flowWithinBinEntries {V F : Type*}
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) (C : Finset F) : ℕ :=
  if t ∈ timeBinSet then
    (C.filter fun f : F ↦ ∃ e, entryTime v f = some e ∧ entryBin (e + d f) = t).card
  else 0

/-- Definitional unfolding of `flowWithinBinEntries`. -/
lemma flowWithinBinEntries_def {V F : Type*}
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) (C : Finset F) :
    flowWithinBinEntries entryTime d v t C =
      if t ∈ timeBinSet then
        (C.filter fun f : F ↦ ∃ e, entryTime v f = some e ∧ entryBin (e + d f) = t).card
      else 0 := by rfl

/-- The empty flow contributes zero within-bin entries. -/
@[simp, grind =] lemma flowWithinBinEntries_empty {V F : Type*}
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) :
    flowWithinBinEntries entryTime d v t (∅ : Finset F) = 0 := by simp [flowWithinBinEntries]

/-- Over the full flight set `Finset.univ`, `flowWithinBinEntries` equals
`withinBinEntriesWithDelay`. -/
@[simp, grind =] lemma flowWithinBinEntries_univ {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) :
    flowWithinBinEntries entryTime d v t Finset.univ =
      withinBinEntriesWithDelay entryTime d v t := by
  rw [flowWithinBinEntries_def, withinBinEntriesWithDelay_def]

/-- Monotonicity of `flowWithinBinEntries` with respect to flight-set inclusion. -/
lemma flowWithinBinEntries_mono {V F : Type*}
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ)
    {C₁ C₂ : Finset F} (hsub : C₁ ⊆ C₂) :
    flowWithinBinEntries entryTime d v t C₁ ≤ flowWithinBinEntries entryTime d v t C₂ := by
  rw [flowWithinBinEntries_def, flowWithinBinEntries_def]
  split_ifs with ht
  · exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  · exact le_rfl

/-- Additivity of `flowWithinBinEntries` across disjoint flight sets. -/
lemma flowWithinBinEntries_disjoint_add {V F : Type*} [DecidableEq F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ)
    {C₁ C₂ : Finset F} (hdisj : Disjoint C₁ C₂) :
    flowWithinBinEntries entryTime d v t (C₁ ∪ C₂) =
      flowWithinBinEntries entryTime d v t C₁ + flowWithinBinEntries entryTime d v t C₂ := by
  rw [flowWithinBinEntries_def, flowWithinBinEntries_def, flowWithinBinEntries_def]
  split_ifs with ht
  · rw [Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
  · rfl

private lemma flowWithinBinEntries_biUnion {V F : Type*} [DecidableEq F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ)
    {parts : Finset (Finset F)} (hdisj : (parts : Set (Finset F)).PairwiseDisjoint id) :
    flowWithinBinEntries entryTime d v t (parts.biUnion id) =
      ∑ C ∈ parts, flowWithinBinEntries entryTime d v t C := by
  classical
  induction parts using Finset.induction_on with
  | empty => simp
  | insert A s hAs ih =>
    have hdisj_As : Disjoint A (s.biUnion id) := by
      rw [Finset.disjoint_left]
      intro f hfA hfs
      rcases Finset.mem_biUnion.mp hfs with ⟨B, hBs, hfB⟩
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_insert_self A s) (Finset.mem_insert_of_mem hBs)
          (ne_of_mem_of_not_mem hBs hAs).symm) hfA hfB
    rw [Finset.biUnion_insert, Finset.sum_insert hAs, id_eq,
      flowWithinBinEntries_disjoint_add entryTime d v t hdisj_As,
      ih (hdisj.subset (Finset.subset_insert A s))]

/-- Rolling-hour entry demand
$D_{v,t,\mathcal{C}}^{(s)} = \sum_{k=0}^{3} E_{v,t+k,\mathcal{C}}^{(s)}$
attributed to flight subset `C` under delay vector `d`. -/
noncomputable def flowRollingDemand {V F : Type*}
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) (C : Finset F) : ℕ :=
  ∑ k ∈ Finset.Icc (0 : ℤ) 3, flowWithinBinEntries entryTime d v (t + k) C

/-- Definitional unfolding of `flowRollingDemand`. -/
lemma flowRollingDemand_def {V F : Type*}
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) (C : Finset F) :
    flowRollingDemand entryTime d v t C =
      ∑ k ∈ Finset.Icc (0 : ℤ) 3, flowWithinBinEntries entryTime d v (t + k) C := by rfl

/-- The empty flow contributes zero rolling-hour demand. -/
@[simp, grind =] lemma flowRollingDemand_empty {V F : Type*}
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) :
    flowRollingDemand entryTime d v t (∅ : Finset F) = 0 := by simp [flowRollingDemand]

/-- Over `Finset.univ`, `flowRollingDemand` recovers network-wide `rollingDemandWithDelay`. -/
@[simp, grind =] theorem flowRollingDemand_univ {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) :
    flowRollingDemand entryTime d v t Finset.univ = rollingDemandWithDelay entryTime d v t := by
  simp [flowRollingDemand, rollingDemandWithDelay_def]

/-- Monotonicity of `flowRollingDemand` with respect to flight-set inclusion. -/
theorem flowRollingDemand_mono {V F : Type*}
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ)
    {C₁ C₂ : Finset F} (hsub : C₁ ⊆ C₂) :
    flowRollingDemand entryTime d v t C₁ ≤ flowRollingDemand entryTime d v t C₂ :=
  Finset.sum_le_sum fun k _ ↦ flowWithinBinEntries_mono entryTime d v (t + k) hsub

/-- Flow-attributed rolling-hour demand never exceeds total rolling-hour demand. -/
lemma flowRollingDemand_le_rollingDemandWithDelay {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) (C : Finset F) :
    flowRollingDemand entryTime d v t C ≤ rollingDemandWithDelay entryTime d v t := by
  rw [← flowRollingDemand_univ]
  exact flowRollingDemand_mono entryTime d v t (Finset.subset_univ C)

/-- Additivity of `flowRollingDemand` across disjoint flight sets. -/
theorem flowRollingDemand_disjoint_add {V F : Type*} [DecidableEq F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ)
    {C₁ C₂ : Finset F} (hdisj : Disjoint C₁ C₂) :
    flowRollingDemand entryTime d v t (C₁ ∪ C₂) =
      flowRollingDemand entryTime d v t C₁ + flowRollingDemand entryTime d v t C₂ := by
  simp only [flowRollingDemand, flowWithinBinEntries_disjoint_add entryTime d v _ hdisj,
    Finset.sum_add_distrib]

/-- Exact flow-demand decomposition across any finite partition `P` of `Finset.univ : Finset F`. -/
theorem sum_finpartition_flowRollingDemand {V F : Type*} [Fintype F] [DecidableEq F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ)
    (P : Finpartition (Finset.univ : Finset F)) :
    ∑ C ∈ P.parts, flowRollingDemand entryTime d v t C =
      rollingDemandWithDelay entryTime d v t := by
  calc ∑ C ∈ P.parts, flowRollingDemand entryTime d v t C
      = ∑ k ∈ Finset.Icc (0 : ℤ) 3,
          ∑ C ∈ P.parts, flowWithinBinEntries entryTime d v (t + k) C := by
        simp only [flowRollingDemand_def]; exact Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc (0 : ℤ) 3,
          flowWithinBinEntries entryTime d v (t + k) (P.parts.biUnion id) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [flowWithinBinEntries_biUnion entryTime d v (t + k) P.supIndep.pairwiseDisjoint]
    _ = flowRollingDemand entryTime d v t Finset.univ := by
        rw [P.biUnion_parts, ← flowRollingDemand_def]
    _ = rollingDemandWithDelay entryTime d v t := flowRollingDemand_univ entryTime d v t

/-- Nominal Relief heuristic $\mathrm{NomRel}(\mathcal{C}) =
\sum_{v \in \mathcal{V}} \sum_{t \in \mathrm{HC}_v(\mathcal{C})} D_{v,t,\mathcal{C}}$ measuring the
optimistic demand-relief potential of evacuating flow `C` from its hot cells. -/
noncomputable def nomRel {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) : ℝ :=
  ∑ v : V, ∑ t ∈ hotCellsAt entryTime cap v C, (flowRollingDemand entryTime 0 v t C : ℝ)

/-- Definitional unfolding of `nomRel`. -/
lemma nomRel_def {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) :
    nomRel entryTime cap C =
      ∑ v : V, ∑ t ∈ hotCellsAt entryTime cap v C,
        (flowRollingDemand entryTime 0 v t C : ℝ) := by rfl

/-- `NomRel` of the empty flow is zero. -/
@[simp, grind =] theorem nomRel_empty {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) :
    nomRel entryTime cap (∅ : Finset F) = 0 := by simp [nomRel]

/-- `NomRel` is always nonnegative. -/
theorem nomRel_nonneg {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) :
    0 ≤ nomRel entryTime cap C :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `NomRel` never exceeds the total baseline demand across `C`'s hot cells. -/
theorem nomRel_le_sum_hotCellsAt_rollingDemand {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) :
    nomRel entryTime cap C ≤
      ∑ v : V, ∑ t ∈ hotCellsAt entryTime cap v C, (rollingDemand entryTime v t : ℝ) := by
  refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
  rw [rollingDemand_def]
  exact Nat.cast_le.mpr (flowRollingDemand_le_rollingDemandWithDelay entryTime 0 v t C)

/-- Post-window overflow bin set $\mathcal{I}_{v,\mathcal{C}}^+ = \{t+1, t+2, t+3, t+4\}$ where
$t = b(e_{v,\max})$ when $v \in \mathrm{Foot}(\mathcal{C})$, and $\emptyset$ otherwise. -/
noncomputable def overflowWindow {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (v : V) (C : Finset F) : Finset ℤ :=
  if hv : v ∈ flowFootprint entryTime C then
    let t := entryBin (flowMaxEntry entryTime hv)
    {t + 1, t + 2, t + 3, t + 4}
  else ∅

/-- Definitional unfolding of `overflowWindow`. -/
lemma overflowWindow_def {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (v : V) (C : Finset F) :
    overflowWindow entryTime v C =
      if hv : v ∈ flowFootprint entryTime C then
        let t := entryBin (flowMaxEntry entryTime hv)
        {t + 1, t + 2, t + 3, t + 4}
      else ∅ := by rfl

/-- The overflow window of the empty flow is empty. -/
@[simp, grind =] lemma overflowWindow_empty {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (v : V) :
    overflowWindow entryTime v (∅ : Finset F) = ∅ := by simp [overflowWindow]

/-- Overflow volume-cell pairs $\mathrm{OC}(\mathcal{C}) =
\{(v, \mathcal{I}_{v,\mathcal{C}}^+) : v \in \mathrm{Foot}(\mathcal{C})\}$. -/
noncomputable def overflowCells {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (C : Finset F) : Finset (V × Finset ℤ) :=
  (flowFootprint entryTime C).image fun v ↦ (v, overflowWindow entryTime v C)

/-- Definitional unfolding of `overflowCells`. -/
lemma overflowCells_def {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (C : Finset F) :
    overflowCells entryTime C =
      (flowFootprint entryTime C).image fun v ↦ (v, overflowWindow entryTime v C) := by rfl

/-- `touchedWindow` and `overflowWindow` are disjoint at every volume. -/
lemma disjoint_touchedWindow_overflowWindow {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (v : V) (C : Finset F) :
    Disjoint (touchedWindow entryTime v C) (overflowWindow entryTime v C) := by
  by_cases hv : v ∈ flowFootprint entryTime C
  · rw [Finset.disjoint_left]
    intro x hxt hxo
    simp only [touchedWindow, overflowWindow, hv, ↓reduceDIte, mem_discreteInterval_iff,
      Finset.mem_insert, Finset.mem_singleton] at hxt hxo
    omega
  · simp [touchedWindow, overflowWindow, hv]

/-- Pessimistic post-shift overflow excess
$\mathrm{InLoad\_Aft}(\mathcal{C}) = \sum_{v \in \mathcal{V}} \left(
\sum_{t \in \mathcal{I}_{v,\mathcal{C}}^+} D_{v,t} +
\sum_{t \in \mathcal{I}_{v,\mathcal{C}}} D_{v,t,\mathcal{C}} -
\sum_{t \in \mathcal{I}_{v,\mathcal{C}}^+} C_{v,t}\right)_+$. -/
noncomputable def inLoadAft {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) : ℝ :=
  ∑ v : V, posPart
    ((∑ t ∈ overflowWindow entryTime v C, (rollingDemand entryTime v t : ℝ)) +
      (∑ t ∈ touchedWindow entryTime v C, (flowRollingDemand entryTime 0 v t C : ℝ)) -
      (∑ t ∈ overflowWindow entryTime v C, (cap v t : ℝ)))

/-- Definitional unfolding of `inLoadAft`. -/
lemma inLoadAft_def {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) :
    inLoadAft entryTime cap C =
      ∑ v : V, posPart
        ((∑ t ∈ overflowWindow entryTime v C, (rollingDemand entryTime v t : ℝ)) +
          (∑ t ∈ touchedWindow entryTime v C, (flowRollingDemand entryTime 0 v t C : ℝ)) -
          (∑ t ∈ overflowWindow entryTime v C, (cap v t : ℝ))) := by rfl

/-- Baseline pre-shift overflow excess
$\mathrm{InLoad\_Bef}(\mathcal{C}) = \sum_{v \in \mathcal{V}} \left(
\sum_{t \in \mathcal{I}_{v,\mathcal{C}}^+} D_{v,t} -
\sum_{t \in \mathcal{I}_{v,\mathcal{C}}^+} C_{v,t}\right)_+$. -/
noncomputable def inLoadBef {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) : ℝ :=
  ∑ v : V, posPart
    ((∑ t ∈ overflowWindow entryTime v C, (rollingDemand entryTime v t : ℝ)) -
      (∑ t ∈ overflowWindow entryTime v C, (cap v t : ℝ)))

/-- Definitional unfolding of `inLoadBef`. -/
lemma inLoadBef_def {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) :
    inLoadBef entryTime cap C =
      ∑ v : V, posPart
        ((∑ t ∈ overflowWindow entryTime v C, (rollingDemand entryTime v t : ℝ)) -
          (∑ t ∈ overflowWindow entryTime v C, (cap v t : ℝ))) := by rfl

/-- Induced Overload heuristic $\mathrm{InLoad}(\mathcal{C}) =
\mathrm{InLoad\_Bef}(\mathcal{C}) - \mathrm{InLoad\_Aft}(\mathcal{C})$. -/
noncomputable def inLoad {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) : ℝ :=
  inLoadBef entryTime cap C - inLoadAft entryTime cap C

/-- Definitional unfolding of `inLoad`. -/
lemma inLoad_def {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) :
    inLoad entryTime cap C = inLoadBef entryTime cap C - inLoadAft entryTime cap C := by rfl

/-- `InLoad` of the empty flow is zero. -/
@[simp, grind =] lemma inLoad_empty {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) :
    inLoad entryTime cap (∅ : Finset F) = 0 := by simp [inLoad, inLoadBef, inLoadAft, posPart_def]

/-- Shifting nonnegative flow demand into the overflow window never decreases overflow excess:
`inLoadBef ≤ inLoadAft`. -/
theorem inLoadBef_le_inLoadAft {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) :
    inLoadBef entryTime cap C ≤ inLoadAft entryTime cap C := by
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hy : 0 ≤ ∑ t ∈ touchedWindow entryTime v C, (flowRollingDemand entryTime 0 v t C : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [posPart_def, posPart_def]
  exact max_le_max_right 0 (by linarith)

/-- `inLoad` is always nonpositive ($\mathrm{InLoad}(\mathcal{C}) \le 0$). -/
theorem inLoad_nonpos {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) :
    inLoad entryTime cap C ≤ 0 :=
  sub_nonpos.mpr (inLoadBef_le_inLoadAft entryTime cap C)

/-- Two-sided sandwich bound $0 \le \mathrm{InLoad\_Aft}(\mathcal{C}) -
\mathrm{InLoad\_Bef}(\mathcal{C}) \le \sum_{v \in \mathrm{Foot}(\mathcal{C})}
\sum_{t \in \mathcal{I}_{v,\mathcal{C}}} D_{v,t,\mathcal{C}}$ on induced overflow excess. -/
theorem inLoadAft_sub_inLoadBef_le {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (C : Finset F) :
    0 ≤ inLoadAft entryTime cap C - inLoadBef entryTime cap C ∧
      inLoadAft entryTime cap C - inLoadBef entryTime cap C ≤
        ∑ v ∈ flowFootprint entryTime C, ∑ t ∈ touchedWindow entryTime v C,
          (flowRollingDemand entryTime 0 v t C : ℝ) := by
  refine ⟨sub_nonneg.mpr (inLoadBef_le_inLoadAft entryTime cap C), ?_⟩
  rw [inLoadAft_def, inLoadBef_def, ← Finset.sum_sub_distrib]
  have hsum_eq :
      (∑ v ∈ flowFootprint entryTime C, ∑ t ∈ touchedWindow entryTime v C,
        (flowRollingDemand entryTime 0 v t C : ℝ)) =
      ∑ v : V, ∑ t ∈ touchedWindow entryTime v C,
        (flowRollingDemand entryTime 0 v t C : ℝ) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    rw [touchedWindow_eq_empty_of_notMem hv, Finset.sum_empty]
  rw [hsum_eq]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  set x := (∑ t ∈ overflowWindow entryTime v C, (rollingDemand entryTime v t : ℝ)) -
    (∑ t ∈ overflowWindow entryTime v C, (cap v t : ℝ))
  set y := ∑ t ∈ touchedWindow entryTime v C, (flowRollingDemand entryTime 0 v t C : ℝ)
  have hy : 0 ≤ y := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hrew : (∑ t ∈ overflowWindow entryTime v C, (rollingDemand entryTime v t : ℝ)) + y -
      (∑ t ∈ overflowWindow entryTime v C, (cap v t : ℝ)) = x + y := by dsimp [x]; ring
  rw [hrew, posPart_def, posPart_def, sub_le_iff_le_add']
  exact max_le (by linarith [le_max_left x 0]) (add_nonneg (le_max_right x 0) hy)

/-! ### Jaccard Similarity, Footprint Graphs, and Rate Initialization -/

/-- Jaccard similarity $|A \cap B| / |A \cup B|$ between finite sets `A` and `B`, taking value `0`
when `A ∪ B` is empty. -/
noncomputable def setJaccard {α : Type*} [DecidableEq α] (A B : Finset α) : ℝ :=
  if (A ∪ B).card = 0 then 0 else ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ)

/-- Definitional unfolding of `setJaccard`. -/
lemma setJaccard_def {α : Type*} [DecidableEq α] (A B : Finset α) :
    setJaccard A B =
      if (A ∪ B).card = 0 then 0 else ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) := by rfl

/-- Jaccard similarity of two empty sets is `0`. -/
@[simp, grind =] theorem setJaccard_empty {α : Type*} [DecidableEq α] :
    setJaccard (∅ : Finset α) ∅ = 0 := by simp [setJaccard]

/-- Jaccard similarity is always nonnegative. -/
theorem setJaccard_nonneg {α : Type*} [DecidableEq α] (A B : Finset α) : 0 ≤ setJaccard A B := by
  rw [setJaccard_def]; split_ifs
  · exact le_rfl
  · positivity

/-- Jaccard similarity never exceeds `1`. -/
theorem setJaccard_le_one {α : Type*} [DecidableEq α] (A B : Finset α) : setJaccard A B ≤ 1 := by
  rw [setJaccard_def]; split_ifs with h0
  · norm_num
  · exact div_le_one_of_le₀
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_union)) (Nat.cast_nonneg _)

/-- Symmetry of Jaccard similarity. -/
theorem setJaccard_comm {α : Type*} [DecidableEq α] (A B : Finset α) :
    setJaccard A B = setJaccard B A := by
  simp only [setJaccard_def, Finset.union_comm A B, Finset.inter_comm A B]

/-- Jaccard similarity of any nonempty finite set with itself equals `1`. -/
theorem setJaccard_self_of_nonempty {α : Type*} [DecidableEq α] {A : Finset α} (hA : A.Nonempty) :
    setJaccard A A = 1 := by simp [setJaccard, hA.ne_empty]

/-- Demand-impact Jaccard similarity
$s_h(f, g) = |\mathrm{Foot}(f) \cap \mathrm{Foot}(g)| / |\mathrm{Foot}(f) \cup \mathrm{Foot}(g)|$
between the traffic-volume footprints of flights `f` and `g`. -/
noncomputable def footprintJaccard {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (f g : F) : ℝ :=
  setJaccard (flightFootprint entryTime f) (flightFootprint entryTime g)

/-- Definitional unfolding of `footprintJaccard`. -/
lemma footprintJaccard_def {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (f g : F) :
    footprintJaccard entryTime f g =
      setJaccard (flightFootprint entryTime f) (flightFootprint entryTime g) := by rfl

/-- Nonnegativity `0 ≤ footprintJaccard`. -/
lemma footprintJaccard_nonneg {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (f g : F) : 0 ≤ footprintJaccard entryTime f g :=
  setJaccard_nonneg _ _

/-- Upper bound `footprintJaccard ≤ 1`. -/
lemma footprintJaccard_le_one {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (f g : F) : footprintJaccard entryTime f g ≤ 1 :=
  setJaccard_le_one _ _

/-- Symmetry of `footprintJaccard`. -/
lemma footprintJaccard_comm {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (f g : F) :
    footprintJaccard entryTime f g = footprintJaccard entryTime g f :=
  setJaccard_comm _ _

/-- Six European traffic volumes in the EGLMU demand-impact similarity example. -/
inductive EGLMUVertex
  /-- Traffic volume `LFMWMFDZ`. -/
  | LFMWMFDZ
  /-- Hotspot traffic volume `EGLMU`. -/
  | EGLMU
  /-- Traffic volume `LFMAIET`. -/
  | LFMAIET
  /-- Traffic volume `LFMMFDZ`. -/
  | LFMMFDZ
  /-- Traffic volume `LFMRAES`. -/
  | LFMRAES
  /-- Traffic volume `LFFOPKZ`. -/
  | LFFOPKZ
  deriving DecidableEq

/-- Finite enumeration of the six traffic volumes in `EGLMUVertex`. -/
instance instFintypeEGLMUVertex : Fintype EGLMUVertex where
  elems := {.LFMWMFDZ, .EGLMU, .LFMAIET, .LFMMFDZ, .LFMRAES, .LFFOPKZ}
  complete x := by cases x <;> decide

open EGLMUVertex in
/-- Concrete EGLMU demand-impact similarity benchmark: two four-volume flight footprints sharing
`{LFMWMFDZ, EGLMU}` across six total volumes have Jaccard similarity `2 / 6 = 1 / 3`. -/
theorem jaccard_eglmu_figure6 :
    setJaccard
      ({LFMWMFDZ, EGLMU, LFMAIET, LFMMFDZ} : Finset EGLMUVertex)
      ({LFMWMFDZ, EGLMU, LFMRAES, LFFOPKZ} : Finset EGLMUVertex) = 1 / 3 := by
  let A : Finset EGLMUVertex := {LFMWMFDZ, EGLMU, LFMAIET, LFMMFDZ}
  let B : Finset EGLMUVertex := {LFMWMFDZ, EGLMU, LFMRAES, LFFOPKZ}
  have hinter : (A ∩ B).card = 2 := by decide
  have hunion : (A ∪ B).card = 6 := by decide
  change setJaccard A B = 1 / 3
  rw [setJaccard_def, hinter, hunion]; norm_num

/-- Flight-footprint similarity graph on `F` with edges between distinct flights satisfying
`τMin ≤ footprintJaccard entryTime f g`. -/
def footprintSimilarityGraph {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (τMin : ℝ) : SimpleGraph F where
  Adj f g := f ≠ g ∧ τMin ≤ footprintJaccard entryTime f g
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [footprintJaccard_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `footprintSimilarityGraph`. -/
@[simp, grind =] lemma footprintSimilarityGraph_adj {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) (τMin : ℝ) (f g : F) :
    (footprintSimilarityGraph entryTime τMin).Adj f g ↔
      f ≠ g ∧ τMin ≤ footprintJaccard entryTime f g := Iff.rfl

/-- Increasing the Jaccard threshold `τMin` removes edges monotonically from
`footprintSimilarityGraph`. -/
theorem footprintSimilarityGraph_anti {V F : Type*} [Fintype V] [DecidableEq V]
    (entryTime : V → F → Option ℝ) :
    Antitone (footprintSimilarityGraph entryTime : ℝ → SimpleGraph F) :=
  fun _ _ hτ _ _ hadj ↦ ⟨hadj.1, hτ.trans hadj.2⟩

/-- Increasing `τMin` shrinks connected-component supports around every flight `f`. -/
theorem footprintSimilarityGraph_connectedComponentMk_supp_anti {V F : Type*}
    [Fintype V] [DecidableEq V] (entryTime : V → F → Option ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (f : F) :
    ((footprintSimilarityGraph entryTime τ₂).connectedComponentMk f).supp ⊆
      ((footprintSimilarityGraph entryTime τ₁).connectedComponentMk f).supp :=
  SimpleGraph.ConnectedComponent.connectedComponentMk_supp_subset_supp
    (footprintSimilarityGraph_anti entryTime hτ)
    ((footprintSimilarityGraph entryTime τ₁).connectedComponentMk f)
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem

/-- Every connected component of `footprintSimilarityGraph` at a higher threshold `τ₂` is contained
in the support of its image component at threshold `τ₁ ≤ τ₂`. -/
theorem footprintSimilarityGraph_connectedComponent_supp_subset {V F : Type*}
    [Fintype V] [DecidableEq V] (entryTime : V → F → Option ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (C : (footprintSimilarityGraph entryTime τ₂).ConnectedComponent) :
    C.supp ⊆
      (C.map (SimpleGraph.Hom.ofLE (footprintSimilarityGraph_anti entryTime hτ))).supp := by
  refine C.ind fun f ↦ ?_
  simpa using footprintSimilarityGraph_connectedComponentMk_supp_anti entryTime hτ f

/-- Boolean flow-selection indicator $\kappa_{\mathcal{C}}(f) = \mathbf{1}[f \in \mathcal{C}]$. -/
def flowSelector {F : Type*} [DecidableEq F] (C : Finset F) (f : F) : Bool := decide (f ∈ C)

/-- Definitional unfolding of `flowSelector`. -/
lemma flowSelector_def {F : Type*} [DecidableEq F] (C : Finset F) (f : F) :
    flowSelector C f = decide (f ∈ C) := by rfl

/-- Boolean membership characterization for `flowSelector`. -/
@[simp, grind =] lemma flowSelector_eq_true_iff {F : Type*} [DecidableEq F]
    {C : Finset F} {f : F} : flowSelector C f = true ↔ f ∈ C := decide_eq_true_iff

/-- Effective active bin window $I_h^{\mathrm{eff}} = [t_{i,h}, t_{f,h} + \Delta_r]_{\mathbb{Z}}
\cap \mathcal{T}$ of a hotspot `h`. -/
def hotspotEffectiveWindow {V : Type*} (h : Hotspot V) : Finset ℤ :=
  discreteInterval h.tStart (h.tEnd + releaseMargin) ∩ timeBinSet

/-- Definitional unfolding of `hotspotEffectiveWindow`. -/
lemma hotspotEffectiveWindow_def {V : Type*} (h : Hotspot V) :
    hotspotEffectiveWindow h =
      discreteInterval h.tStart (h.tEnd + releaseMargin) ∩ timeBinSet := by rfl

/-- Membership characterization for `hotspotEffectiveWindow`. -/
@[simp, grind =] lemma mem_hotspotEffectiveWindow_iff {V : Type*} {h : Hotspot V} {t : ℤ} :
    t ∈ hotspotEffectiveWindow h ↔
      (h.tStart ≤ t ∧ t ≤ h.tEnd + releaseMargin) ∧ (0 ≤ t ∧ t ≤ 95) := by
  simp [hotspotEffectiveWindow]

/-- Every valid hotspot `h` has `h.tStart ∈ hotspotEffectiveWindow h`. -/
lemma tStart_mem_hotspotEffectiveWindow_of_isHotspot {V F : Type*} [Fintype F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {d : F → ℝ} {h : Hotspot V}
    (hh : IsHotspot entryTime cap d h) : h.tStart ∈ hotspotEffectiveWindow h := by
  rcases (isHotspot_iff entryTime cap d h).mp hh with ⟨hle, hsub, _, _, _⟩
  have htb : h.tStart ∈ timeBinSet := hsub (mem_discreteInterval_iff.mpr ⟨le_rfl, hle⟩)
  rw [mem_hotspotEffectiveWindow_iff, ← mem_timeBinSet_iff, releaseMargin_def]
  exact ⟨⟨le_rfl, by omega⟩, htb⟩

/-- `hotspotEffectiveWindow h` is nonempty whenever `IsHotspot entryTime cap d h` holds. -/
theorem hotspotEffectiveWindow_nonempty_of_isHotspot {V F : Type*} [Fintype F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {d : F → ℝ} {h : Hotspot V}
    (hh : IsHotspot entryTime cap d h) : (hotspotEffectiveWindow h).Nonempty :=
  ⟨h.tStart, tStart_mem_hotspotEffectiveWindow_of_isHotspot hh⟩

/-- Conservative minimum hourly capacity $C_{\min}(h) = \min_{t \in I_h^{\mathrm{eff}}} C_{v_h,t}$
across a nonempty `hotspotEffectiveWindow h`. -/
def minWindowCapacity {V : Type*} (cap : V → ℤ → ℕ) (h : Hotspot V)
    (hne : (hotspotEffectiveWindow h).Nonempty) : ℕ :=
  (hotspotEffectiveWindow h).inf' hne (cap h.vol)

/-- Definitional unfolding of `minWindowCapacity`. -/
lemma minWindowCapacity_def {V : Type*} (cap : V → ℤ → ℕ) (h : Hotspot V)
    (hne : (hotspotEffectiveWindow h).Nonempty) :
    minWindowCapacity cap h hne = (hotspotEffectiveWindow h).inf' hne (cap h.vol) := by rfl

/-- `minWindowCapacity` lower-bounds declared capacity at every bin in
`hotspotEffectiveWindow h`. -/
lemma minWindowCapacity_le {V : Type*} (cap : V → ℤ → ℕ) (h : Hotspot V)
    (hne : (hotspotEffectiveWindow h).Nonempty) {t : ℤ} (ht : t ∈ hotspotEffectiveWindow h) :
    minWindowCapacity cap h hne ≤ cap h.vol t :=
  Finset.inf'_le (cap h.vol) ht

/-- Overload-emphasizing bin weight $\omega_t = (D_{v,t}^{(s)} - C_{v,t})_+ + \varepsilon$. -/
noncomputable def overloadWeight {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ)
    (ε : ℝ) (v : V) (t : ℤ) : ℝ :=
  (overload (rollingDemandWithDelay entryTime d v t) (cap v t) : ℝ) + ε

/-- Definitional unfolding of `overloadWeight`. -/
lemma overloadWeight_def {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ)
    (ε : ℝ) (v : V) (t : ℤ) :
    overloadWeight entryTime cap d ε v t =
      (overload (rollingDemandWithDelay entryTime d v t) (cap v t) : ℝ) + ε := by rfl

/-- `overloadWeight` is bounded below by `ε`. -/
lemma le_overloadWeight {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ)
    (ε : ℝ) (v : V) (t : ℤ) : ε ≤ overloadWeight entryTime cap d ε v t := by
  rw [overloadWeight_def]
  linarith [Nat.cast_nonneg (α := ℝ) (overload (rollingDemandWithDelay entryTime d v t) (cap v t))]

/-- Strict positivity of `overloadWeight` when `0 < ε`. -/
lemma overloadWeight_pos {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ)
    {ε : ℝ} (hε : 0 < ε) (v : V) (t : ℤ) : 0 < overloadWeight entryTime cap d ε v t :=
  lt_of_lt_of_le hε (le_overloadWeight entryTime cap d ε v t)

/-- Overload-weighted share
$p(S \mid s) = \frac{\sum_{t \in I_h^{\mathrm{eff}}} \omega_t D_{v_h,t}^{(s)}(S)}
{\sum_{t \in I_h^{\mathrm{eff}}} \omega_t D_{v_h,t}^{(s)}}$ of demand in `hotspotEffectiveWindow h`
attributed to flight subset `S`. -/
noncomputable def weightedDemandShare {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ)
    (ε : ℝ) (h : Hotspot V) (S : Finset F) : ℝ :=
  (∑ t ∈ hotspotEffectiveWindow h,
    overloadWeight entryTime cap d ε h.vol t *
      (flowRollingDemand entryTime d h.vol t S : ℝ)) /
  (∑ t ∈ hotspotEffectiveWindow h,
    overloadWeight entryTime cap d ε h.vol t *
      (rollingDemandWithDelay entryTime d h.vol t : ℝ))

/-- Definitional unfolding of `weightedDemandShare`. -/
lemma weightedDemandShare_def {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ)
    (ε : ℝ) (h : Hotspot V) (S : Finset F) :
    weightedDemandShare entryTime cap d ε h S =
      (∑ t ∈ hotspotEffectiveWindow h,
        overloadWeight entryTime cap d ε h.vol t *
          (flowRollingDemand entryTime d h.vol t S : ℝ)) /
      (∑ t ∈ hotspotEffectiveWindow h,
        overloadWeight entryTime cap d ε h.vol t *
          (rollingDemandWithDelay entryTime d h.vol t : ℝ)) := by rfl

/-- Strict positivity of the denominator of `weightedDemandShare` whenever `0 < ε` and `h` has
positive rolling-hour demand in at least one bin of `hotspotEffectiveWindow h`. -/
theorem weightedDemandShare_denom_pos {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ)
    {ε : ℝ} (hε : 0 < ε) (h : Hotspot V)
    (hdem : ∃ t ∈ hotspotEffectiveWindow h, 0 < rollingDemandWithDelay entryTime d h.vol t) :
    0 < ∑ t ∈ hotspotEffectiveWindow h,
      overloadWeight entryTime cap d ε h.vol t *
        (rollingDemandWithDelay entryTime d h.vol t : ℝ) := by
  rcases hdem with ⟨t₀, ht₀, hd₀⟩
  refine Finset.sum_pos' (fun t _ ↦ mul_nonneg
    (overloadWeight_pos entryTime cap d hε h.vol t).le (Nat.cast_nonneg _)) ⟨t₀, ht₀, ?_⟩
  exact mul_pos (overloadWeight_pos entryTime cap d hε h.vol t₀) (Nat.cast_pos.mpr hd₀)

/-- Every valid hotspot `IsHotspot entryTime cap d h` has strictly positive denominator in
`weightedDemandShare` for `0 < ε`. -/
theorem weightedDemandShare_denom_pos_of_isHotspot {V F : Type*} [Fintype F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {d : F → ℝ}
    {ε : ℝ} (hε : 0 < ε) {h : Hotspot V} (hh : IsHotspot entryTime cap d h) :
    0 < ∑ t ∈ hotspotEffectiveWindow h,
      overloadWeight entryTime cap d ε h.vol t *
        (rollingDemandWithDelay entryTime d h.vol t : ℝ) := by
  refine weightedDemandShare_denom_pos entryTime cap d hε h
    ⟨h.tStart, tStart_mem_hotspotEffectiveWindow_of_isHotspot hh, ?_⟩
  rcases (isHotspot_iff entryTime cap d h).mp hh with ⟨hle, _, hov, _, _⟩
  have hpos := hov h.tStart (mem_discreteInterval_iff.mpr ⟨le_rfl, hle⟩)
  rw [overload_def] at hpos; omega

/-- For `0 < ε` and any hotspot `h` with positive demand in `hotspotEffectiveWindow h`,
`weightedDemandShare` lies in `[0, 1]`. -/
theorem weightedDemandShare_mem_Icc {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ)
    {ε : ℝ} (hε : 0 < ε) (h : Hotspot V)
    (hdem : ∃ t ∈ hotspotEffectiveWindow h, 0 < rollingDemandWithDelay entryTime d h.vol t)
    (S : Finset F) :
    0 ≤ weightedDemandShare entryTime cap d ε h S ∧
      weightedDemandShare entryTime cap d ε h S ≤ 1 := by
  have hden := weightedDemandShare_denom_pos entryTime cap d hε h hdem
  have hnum_nn : 0 ≤ ∑ t ∈ hotspotEffectiveWindow h,
      overloadWeight entryTime cap d ε h.vol t *
        (flowRollingDemand entryTime d h.vol t S : ℝ) :=
    Finset.sum_nonneg fun t _ ↦
      mul_nonneg (overloadWeight_pos entryTime cap d hε h.vol t).le (Nat.cast_nonneg _)
  have hnum_le : (∑ t ∈ hotspotEffectiveWindow h,
      overloadWeight entryTime cap d ε h.vol t *
        (flowRollingDemand entryTime d h.vol t S : ℝ)) ≤
      ∑ t ∈ hotspotEffectiveWindow h,
        overloadWeight entryTime cap d ε h.vol t *
          (rollingDemandWithDelay entryTime d h.vol t : ℝ) :=
    Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (flowRollingDemand_le_rollingDemandWithDelay entryTime d h.vol t S))
      (overloadWeight_pos entryTime cap d hε h.vol t).le
  rw [weightedDemandShare_def]
  exact ⟨div_nonneg hnum_nn hden.le, div_le_one_of_le₀ hnum_le hden.le⟩

/-- Whenever `0 < ε` and `IsHotspot entryTime cap d h` holds, `weightedDemandShare` has strictly
positive denominator and satisfies `0 ≤ p(S | s) ≤ 1`. -/
theorem weightedDemandShare_mem_Icc_of_isHotspot {V F : Type*} [Fintype F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {d : F → ℝ}
    {ε : ℝ} (hε : 0 < ε) {h : Hotspot V} (hh : IsHotspot entryTime cap d h) (S : Finset F) :
    0 ≤ weightedDemandShare entryTime cap d ε h S ∧
      weightedDemandShare entryTime cap d ε h S ≤ 1 := by
  rcases (isHotspot_iff entryTime cap d h).mp hh with ⟨hle, _, hov, _, _⟩
  have hpos := hov h.tStart (mem_discreteInterval_iff.mpr ⟨le_rfl, hle⟩)
  rw [overload_def] at hpos
  exact weightedDemandShare_mem_Icc entryTime cap d hε h
    ⟨h.tStart, tStart_mem_hotspotEffectiveWindow_of_isHotspot hh, by omega⟩ S

/-- Across any finite partition `P` of `Finset.univ : Finset F` at a valid hotspot with `0 < ε`,
the flow demand shares `weightedDemandShare` sum to `1`. -/
theorem sum_finpartition_weightedDemandShare {V F : Type*} [Fintype F] [DecidableEq F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {d : F → ℝ}
    {ε : ℝ} (hε : 0 < ε) {h : Hotspot V} (hh : IsHotspot entryTime cap d h)
    (P : Finpartition (Finset.univ : Finset F)) :
    ∑ C ∈ P.parts, weightedDemandShare entryTime cap d ε h C = 1 := by
  have hden := weightedDemandShare_denom_pos_of_isHotspot hε hh
  simp only [weightedDemandShare_def, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hnum : (∑ x ∈ hotspotEffectiveWindow h, ∑ y ∈ P.parts,
      overloadWeight entryTime cap d ε h.vol x *
        (flowRollingDemand entryTime d h.vol x y : ℝ)) =
      ∑ x ∈ hotspotEffectiveWindow h,
        overloadWeight entryTime cap d ε h.vol x *
          (rollingDemandWithDelay entryTime d h.vol x : ℝ) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum, ← Nat.cast_sum, sum_finpartition_flowRollingDemand]
  rw [hnum, div_self hden.ne']

/-- Flow demand contribution $D_{v_h}(S)$ over `hotspotEffectiveWindow h` normalized to the
60-minute hourly time scale. -/
noncomputable def hourlyFlowDemand {V F : Type*}
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (h : Hotspot V) (S : Finset F) : ℝ :=
  (60 / binWidth) *
    (∑ t ∈ hotspotEffectiveWindow h, (flowWithinBinEntries entryTime d h.vol t S : ℝ)) /
    ((hotspotEffectiveWindow h).card : ℝ)

/-- Definitional unfolding of `hourlyFlowDemand`. -/
lemma hourlyFlowDemand_def {V F : Type*}
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (h : Hotspot V) (S : Finset F) :
    hourlyFlowDemand entryTime d h S =
      (60 / binWidth) *
        (∑ t ∈ hotspotEffectiveWindow h, (flowWithinBinEntries entryTime d h.vol t S : ℝ)) /
        ((hotspotEffectiveWindow h).card : ℝ) := by rfl

/-- Initial nominal entry rate $\tau_0(S) = \min(C_{\min}(h)\,p(S \mid s),\, D_{v_h}(S))$. -/
noncomputable def nominalRate {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ)
    (ε : ℝ) (h : Hotspot V) (hne : (hotspotEffectiveWindow h).Nonempty) (S : Finset F) : ℝ :=
  min ((minWindowCapacity cap h hne : ℝ) * weightedDemandShare entryTime cap d ε h S)
    (hourlyFlowDemand entryTime d h S)

/-- Definitional unfolding of `nominalRate`. -/
lemma nominalRate_def {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ)
    (ε : ℝ) (h : Hotspot V) (hne : (hotspotEffectiveWindow h).Nonempty) (S : Finset F) :
    nominalRate entryTime cap d ε h hne S =
      min ((minWindowCapacity cap h hne : ℝ) * weightedDemandShare entryTime cap d ε h S)
        (hourlyFlowDemand entryTime d h S) := by rfl

/-- At any valid hotspot with `0 < ε`, `nominalRate` lies in `[0, minWindowCapacity cap h hne]`. -/
theorem nominalRate_mem_Icc_of_isHotspot {V F : Type*} [Fintype F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {d : F → ℝ}
    {ε : ℝ} (hε : 0 < ε) {h : Hotspot V} (hh : IsHotspot entryTime cap d h)
    (hne : (hotspotEffectiveWindow h).Nonempty) (S : Finset F) :
    0 ≤ nominalRate entryTime cap d ε h hne S ∧
      nominalRate entryTime cap d ε h hne S ≤ (minWindowCapacity cap h hne : ℝ) := by
  obtain ⟨hp₀, hp₁⟩ := weightedDemandShare_mem_Icc_of_isHotspot hε hh S
  have hhd : 0 ≤ hourlyFlowDemand entryTime d h S := by
    rw [hourlyFlowDemand_def]
    have hbw := binWidth_pos
    have hsum : 0 ≤ ∑ t ∈ hotspotEffectiveWindow h,
        (flowWithinBinEntries entryTime d h.vol t S : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    positivity
  rw [nominalRate_def]
  exact ⟨le_min (mul_nonneg (Nat.cast_nonneg _) hp₀) hhd, (min_le_left _ _).trans
    ((mul_le_mul_of_nonneg_left hp₁ (Nat.cast_nonneg _)).trans_eq (mul_one _))⟩

/-- Multiplicative grid $\mathcal{T}(S) = \{\tau_0(S) \cdot (1 + \gamma) : \gamma \in \Gamma\}$
of candidate metering rates around `nominalRate`. -/
noncomputable def candidateRateGrid {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ)
    (ε : ℝ) (h : Hotspot V) (hne : (hotspotEffectiveWindow h).Nonempty)
    (S : Finset F) (Γ : Finset ℝ) : Finset ℝ :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  Γ.image fun γ ↦ nominalRate entryTime cap d ε h hne S * (1 + γ)

/-- Membership characterization for `candidateRateGrid`. -/
@[simp, grind =] lemma mem_candidateRateGrid_iff {V F : Type*} [Fintype F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {d : F → ℝ}
    {ε : ℝ} {h : Hotspot V} {hne : (hotspotEffectiveWindow h).Nonempty}
    {S : Finset F} {Γ : Finset ℝ} {r : ℝ} :
    r ∈ candidateRateGrid entryTime cap d ε h hne S Γ ↔
      ∃ γ ∈ Γ, nominalRate entryTime cap d ε h hne S * (1 + γ) = r := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  exact Finset.mem_image

/-! ### Hierarchical MCTS, Softmax Priors, Value Backups, and Regularized Policy Bridge -/

/-- Deterministic regulation-plan transition kernel
$P(\cdot \mid s, \rho) = \delta_{s \mathbin{\Vert} [\rho]}$. -/
noncomputable def planTransitionPMF {V F : Type*}
    (s : RegulationPlan V F) (ρ : Regulation V F) : PMF (RegulationPlan V F) :=
  PMF.pure (s ++ [ρ])

/-- Definitional unfolding of `planTransitionPMF`. -/
lemma planTransitionPMF_def {V F : Type*} (s : RegulationPlan V F) (ρ : Regulation V F) :
    planTransitionPMF s ρ = PMF.pure (s ++ [ρ]) := by rfl

/-- `planTransitionPMF s ρ` assigns probability `1` to `s ++ [ρ]`. -/
@[simp, grind =] lemma planTransitionPMF_apply_self {V F : Type*}
    (s : RegulationPlan V F) (ρ : Regulation V F) :
    planTransitionPMF s ρ (s ++ [ρ]) = 1 := PMF.pure_apply_self (s ++ [ρ])

/-- `planTransitionPMF s ρ` assigns probability `0` to every state `s' ≠ s ++ [ρ]`. -/
lemma planTransitionPMF_apply_of_ne {V F : Type*}
    (s : RegulationPlan V F) (ρ : Regulation V F) {s' : RegulationPlan V F}
    (hne : s' ≠ s ++ [ρ]) : planTransitionPMF s ρ s' = 0 := PMF.pure_apply_of_ne _ _ hne

/-- Cumulative discounted trajectory return $\sum_{t=0}^{T-1} \gamma^t r_t$ along a step-reward
list `rewards`. -/
def discountedReturn (γ : ℝ) : List ℝ → ℝ
  | [] => 0
  | r :: rs => r + γ * discountedReturn γ rs

/-- Base case `discountedReturn γ [] = 0`. -/
@[simp, grind =] lemma discountedReturn_nil (γ : ℝ) : discountedReturn γ [] = 0 := by rfl

/-- Recursive step `discountedReturn γ (r :: rs) = r + γ * discountedReturn γ rs`. -/
@[simp, grind =] lemma discountedReturn_cons (γ r : ℝ) (rs : List ℝ) :
    discountedReturn γ (r :: rs) = r + γ * discountedReturn γ rs := by rfl

/-- Explicit power-sum expansion $\sum_{t=0}^{T-1} \gamma^t r_t$ of `discountedReturn`. -/
theorem discountedReturn_eq_sum_fin (γ : ℝ) (rewards : List ℝ) :
    discountedReturn γ rewards =
      ∑ k : Fin rewards.length, γ ^ (k : ℕ) * rewards[k.1] := by
  induction rewards with
  | nil => simp
  | cons r rs ih =>
    rw [discountedReturn_cons, ih]; symm
    change ∑ k : Fin (rs.length + 1), γ ^ (k : ℕ) * (r :: rs)[k.1] = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero, Fin.val_succ, pow_succ',
      List.getElem_cons_succ, mul_assoc, ← Finset.mul_sum]

/-- At undiscounted factor `γ = 1`, `discountedReturn 1 rewards` equals `rewards.sum`. -/
@[simp] lemma discountedReturn_one (rewards : List ℝ) :
    discountedReturn 1 rewards = rewards.sum := by
  induction rewards with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Step-by-step objective improvement list $\Delta J_0, \ldots, \Delta J_{T-1}$ generated along a
regulation sequence `s` starting from initial partial plan `s₀`. -/
noncomputable def trajectoryStepRewards {V F : Type*} [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wDelay : ℝ) : RegulationPlan V F → RegulationPlan V F → List ℝ
  | _, [] => []
  | s₀, ρ :: s =>
    stepImprovement entryTime cap earlyMargin wDelay s₀ ρ ::
      trajectoryStepRewards entryTime cap earlyMargin wDelay (s₀ ++ [ρ]) s

/-- Base case for `trajectoryStepRewards` on an empty extension sequence. -/
@[simp, grind =] lemma trajectoryStepRewards_nil {V F : Type*} [Fintype V] [Fintype F]
    [LinearOrder F] (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wDelay : ℝ) (s₀ : RegulationPlan V F) :
    trajectoryStepRewards entryTime cap earlyMargin wDelay s₀ [] = [] := by rfl

/-- Step equation for `trajectoryStepRewards` on `ρ :: s`. -/
@[simp, grind =] lemma trajectoryStepRewards_cons {V F : Type*} [Fintype V] [Fintype F]
    [LinearOrder F] (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wDelay : ℝ) (s₀ : RegulationPlan V F) (ρ : Regulation V F)
    (s : RegulationPlan V F) :
    trajectoryStepRewards entryTime cap earlyMargin wDelay s₀ (ρ :: s) =
      stepImprovement entryTime cap earlyMargin wDelay s₀ ρ ::
        trajectoryStepRewards entryTime cap earlyMargin wDelay (s₀ ++ [ρ]) s := by rfl

/-- At `γ = 1`, the cumulative trajectory return along `s` from `s₀` telescopes to the exact
plan-objective improvement $J(s_0) - J(s_0 \mathbin{\Vert} s)$. -/
theorem discountedReturn_one_trajectoryStepRewards {V F : Type*}
    [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wDelay : ℝ) (s₀ s : RegulationPlan V F) :
    discountedReturn 1 (trajectoryStepRewards entryTime cap earlyMargin wDelay s₀ s) =
      planObjective entryTime cap earlyMargin wDelay s₀ -
        planObjective entryTime cap earlyMargin wDelay (s₀ ++ s) := by
  induction s generalizing s₀ with
  | nil => simp
  | cons ρ tail ih =>
    rw [trajectoryStepRewards_cons, discountedReturn_cons, one_mul, ih (s₀ ++ [ρ]),
      stepImprovement_def, List.append_assoc, List.singleton_append]
    ring

/-- Cumulative exceedance severity
$\phi(h \mid s) = \sum_{t \in [t_{i,h}, t_{f,h}]_{\mathbb{Z}}} (D_{v_h,t}^{(s)} - C_{v_h,t})_+$
of hotspot segment `h` under flight delay vector `d`. -/
noncomputable def hotspotSeverity {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ) (h : Hotspot V) : ℝ :=
  ∑ t ∈ discreteInterval h.tStart h.tEnd,
    (overload (rollingDemandWithDelay entryTime d h.vol t) (cap h.vol t) : ℝ)

/-- Definitional unfolding of `hotspotSeverity`. -/
lemma hotspotSeverity_def {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ) (h : Hotspot V) :
    hotspotSeverity entryTime cap d h =
      ∑ t ∈ discreteInterval h.tStart h.tEnd,
        (overload (rollingDemandWithDelay entryTime d h.vol t) (cap h.vol t) : ℝ) := by rfl

/-- `hotspotSeverity` is strictly positive for every valid hotspot `IsHotspot entryTime cap d h`. -/
theorem hotspotSeverity_pos_of_isHotspot {V F : Type*} [Fintype F]
    {entryTime : V → F → Option ℝ} {cap : V → ℤ → ℕ} {d : F → ℝ} {h : Hotspot V}
    (hh : IsHotspot entryTime cap d h) : 0 < hotspotSeverity entryTime cap d h := by
  rcases (isHotspot_iff entryTime cap d h).mp hh with ⟨hle, _, hov, _, _⟩
  rw [hotspotSeverity_def]
  exact Finset.sum_pos (fun t ht ↦ Nat.cast_pos.mpr (hov t ht))
    ⟨h.tStart, mem_discreteInterval_iff.mpr ⟨le_rfl, hle⟩⟩

/-- Tempered softmax hotspot prior
$P_H(h \mid s) = \exp(\phi(h)/\tau) / \sum_{h'} \exp(\phi(h')/\tau)$. -/
noncomputable def hotspotPriorPMF {H : Type*} [Fintype H] [Nonempty H]
    (τ : ℝ) (φ : H → ℝ) : PMF H :=
  ProbabilityTheory.gibbsPMF τ φ

/-- Definitional unfolding of `hotspotPriorPMF`. -/
lemma hotspotPriorPMF_def {H : Type*} [Fintype H] [Nonempty H] (τ : ℝ) (φ : H → ℝ) :
    hotspotPriorPMF τ φ = ProbabilityTheory.gibbsPMF τ φ := by rfl

/-- Pointwise real probability mass of `hotspotPriorPMF` equals `ProbabilityTheory.gibbsWeight`. -/
@[simp, grind =] lemma toReal_hotspotPriorPMF_apply {H : Type*} [Fintype H] [Nonempty H]
    (τ : ℝ) (φ : H → ℝ) (h : H) :
    (hotspotPriorPMF τ φ h).toReal = ProbabilityTheory.gibbsWeight τ φ h :=
  ProbabilityTheory.toReal_gibbsPMF_apply τ φ h

/-- `hotspotPriorPMF τ φ` assigns strictly positive probability (`≠ 0`) to every hotspot `h`. -/
theorem hotspotPriorPMF_ne_zero {H : Type*} [Fintype H] [Nonempty H]
    (τ : ℝ) (φ : H → ℝ) (h : H) : hotspotPriorPMF τ φ h ≠ 0 := by
  rw [hotspotPriorPMF_def, ProbabilityTheory.gibbsPMF_apply]
  exact (ENNReal.ofReal_pos.mpr (ProbabilityTheory.gibbsWeight_pos τ φ h)).ne'

/-- PUCT exploration bonus decay: along any action `a` receiving at least a linear fraction
`α * ∑ b, n b` (`α > 0`) of total visits `∑ b, n b ≥ 1`, the gap between `puctScore` and the
greedy estimate `Q a` decays at rate $|c_{\mathrm{PUCT}}| / (\alpha \sqrt{\sum_b n(b)})$. -/
theorem abs_puctScore_sub_le_of_linear_visits {A : Type*} [Fintype A]
    (Q : A → ℝ) (P : PMF A) (n : A → ℕ) (cPUCT : ℝ) {α : ℝ} (hα : 0 < α)
    (hN : 1 ≤ ∑ b : A, (n b : ℝ)) {a : A}
    (hna : α * (∑ b : A, (n b : ℝ)) ≤ (n a : ℝ)) :
    |puctScore Q P n cPUCT a - Q a| ≤
      |cPUCT| / (α * Real.sqrt (∑ b : A, (n b : ℝ))) := by
  set N : ℝ := ∑ b : A, (n b : ℝ)
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hαN_pos : 0 < α * N := mul_pos hα hN_pos
  have hden_pos : 0 < 1 + (n a : ℝ) := by linarith
  have hp_nn : 0 ≤ (P a).toReal := ENNReal.toReal_nonneg
  have hp_le : (P a).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one a)
  have hdiff : puctScore Q P n cPUCT a - Q a =
      cPUCT * (P a).toReal * (Real.sqrt N / (1 + (n a : ℝ))) := by
    rw [puctScore_def]; dsimp [N]; ring
  have hfrac_le : Real.sqrt N / (1 + (n a : ℝ)) ≤ 1 / (α * Real.sqrt N) := by
    have hstep : Real.sqrt N / (1 + (n a : ℝ)) ≤ Real.sqrt N / (α * N) :=
      div_le_div_of_nonneg_left hsqrt_pos.le hαN_pos (by linarith)
    have hsq : Real.sqrt N / (α * N) = 1 / (α * Real.sqrt N) := by
      rw [div_eq_div_iff hαN_pos.ne' (mul_pos hα hsqrt_pos).ne']
      calc Real.sqrt N * (α * Real.sqrt N)
          = α * (Real.sqrt N * Real.sqrt N) := by ring
        _ = 1 * (α * N) := by rw [Real.mul_self_sqrt hN_pos.le, one_mul]
    exact hstep.trans_eq hsq
  rw [hdiff, abs_mul, abs_mul, abs_of_nonneg hp_nn, abs_of_pos (div_pos hsqrt_pos hden_pos)]
  calc |cPUCT| * (P a).toReal * (Real.sqrt N / (1 + (n a : ℝ)))
      ≤ |cPUCT| * 1 * (1 / (α * Real.sqrt N)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp_le (abs_nonneg _)) hfrac_le
          (div_nonneg hsqrt_pos.le hden_pos.le) (mul_nonneg (abs_nonneg _) zero_le_one)
    _ = |cPUCT| / (α * Real.sqrt N) := by ring

/-- MCTS tree-node statistics $(n(s, h, r), W(s, h, r))$ storing visit count and cumulative
backed-up return. -/
@[ext]
structure MCTSNodeStats where
  /-- Number of simulation backups $n(s, h, r)$ through the node. -/
  visits : ℕ
  /-- Cumulative backed-up trajectory return $W(s, h, r)$. -/
  totalValue : ℝ

/-- Empirical action-value estimate $Q(s, h, r) = W(s, h, r) / n(s, h, r)$ of `MCTSNodeStats`. -/
noncomputable def qValue (stats : MCTSNodeStats) : ℝ := stats.totalValue / (stats.visits : ℝ)

/-- Definitional unfolding of `qValue`. -/
lemma qValue_def (stats : MCTSNodeStats) :
    qValue stats = stats.totalValue / (stats.visits : ℝ) := by rfl

/-- Single-simulation MCTS backup update $(n, W) \mapsto (n + 1, W + G)$. -/
def backupStep (stats : MCTSNodeStats) (G : ℝ) : MCTSNodeStats :=
  ⟨stats.visits + 1, stats.totalValue + G⟩

/-- Definitional unfolding of `backupStep`. -/
lemma backupStep_def (stats : MCTSNodeStats) (G : ℝ) :
    backupStep stats G = ⟨stats.visits + 1, stats.totalValue + G⟩ := by rfl

/-- Multi-simulation MCTS backup fold across a list `returns` of trajectory returns. -/
def backupList (stats : MCTSNodeStats) (returns : List ℝ) : MCTSNodeStats :=
  returns.foldl backupStep stats

/-- Definitional unfolding of `backupList`. -/
lemma backupList_def (stats : MCTSNodeStats) (returns : List ℝ) :
    backupList stats returns = returns.foldl backupStep stats := by rfl

/-- Visit count after `backupList` equals `stats.visits + returns.length`. -/
@[simp, grind =] lemma backupList_visits (stats : MCTSNodeStats) (returns : List ℝ) :
    (backupList stats returns).visits = stats.visits + returns.length := by
  induction returns generalizing stats with
  | nil => simp [backupList]
  | cons G rs ih =>
    simp only [backupList, List.foldl_cons, List.length_cons]
    rw [← backupList_def, ih]; dsimp [backupStep]; omega

/-- Cumulative value after `backupList` equals `stats.totalValue + returns.sum`. -/
@[simp, grind =] lemma backupList_totalValue (stats : MCTSNodeStats) (returns : List ℝ) :
    (backupList stats returns).totalValue = stats.totalValue + returns.sum := by
  induction returns generalizing stats with
  | nil => simp [backupList]
  | cons G rs ih =>
    simp only [backupList, List.foldl_cons, List.sum_cons]
    rw [← backupList_def, ih]; dsimp [backupStep]; ring

/-- Starting from `(0, 0)`, backing up $m \ge 1$ simulation returns $[G_1, \ldots, G_m]$ yields
`visits = m`, `totalValue = ∑ G_i`, and exact sample-mean estimate `qValue = (∑ G_i) / m`. -/
theorem backupList_from_zero (returns : List ℝ) (hm : 1 ≤ returns.length) :
    (backupList ⟨0, 0⟩ returns).visits = returns.length ∧
      (backupList ⟨0, 0⟩ returns).totalValue = returns.sum ∧
      0 < (returns.length : ℝ) ∧
      qValue (backupList ⟨0, 0⟩ returns) = returns.sum / (returns.length : ℝ) := by
  refine ⟨by simp, by simp, Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm), ?_⟩
  simp [qValue]

/-- Exact Boltzmann composition for `optHotspotPMF` under the tempered softmax prior
`hotspotPriorPMF τ0 φ`: tilting `hotspotPriorPMF τ0 φ` by `exp(U(h) / τH)` yields
`ProbabilityTheory.gibbsPMF 1 (fun h ↦ φ h / τ0 + U h / τH)`. -/
theorem optHotspotPMF_hotspotPriorPMF_eq_gibbsPMF {H : Type*} [Fintype H] [Nonempty H]
    (τ0 τH : ℝ) (φ U : H → ℝ) :
    optHotspotPMF τH (hotspotPriorPMF τ0 φ) (hotspotPriorPMF_ne_zero τ0 φ) U =
      ProbabilityTheory.gibbsPMF 1 (fun h ↦ φ h / τ0 + U h / τH) := by
  set Z₀ : ℝ := ∑ b : H, Real.exp (φ b / τ0)
  have hZ₀ : 0 < Z₀ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  ext h
  rw [optHotspotPMF_apply, ProbabilityTheory.gibbsPMF_apply]
  congr 1
  rw [optHotspotWeight_def, ProbabilityTheory.gibbsWeight_def]
  have hterm : ∀ h' : H,
      (hotspotPriorPMF τ0 φ h').toReal * Real.exp (U h' / τH) =
        Real.exp ((φ h' / τ0 + U h' / τH) / 1) / Z₀ := fun h' ↦ by
    rw [toReal_hotspotPriorPMF_apply, ProbabilityTheory.gibbsWeight_def, div_one, Real.exp_add]
    dsimp [Z₀]; ring
  simp_rw [hterm, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ hZ₀.ne' _ _

/-- Complete Regulation Zero nested policy optimization bridge instantiating the mixed
forward/reverse KL policy decomposition with the tempered softmax hotspot prior
`PH = hotspotPriorPMF τ0 φ` (whose full support is guaranteed unconditionally) and identifying the
optimal outer hotspot policy with `ProbabilityTheory.gibbsPMF 1 (fun h ↦ φ h / τ0 + U h / τH)`. -/
theorem regulationZero_regularized_policy_bridge {H R : Type*}
    [Fintype H] [Nonempty H] [Fintype R] [Nonempty R]
    (q : H → R → ℝ) (τ0 : ℝ) {τH : ℝ} (hτ : 0 < τH)
    {lamR : H → ℝ} (hlam : ∀ h, 0 < lamR h) (φ : H → ℝ)
    (PR : H → PMF R) (hPR : ∀ h r, PR h r ≠ 0) :
    let PH : PMF H := hotspotPriorPMF τ0 φ
    let U : H → ℝ := fun h ↦ innerOptValue (q h) (hlam h) (PR h) (hPR h)
    let πR_bar : H → PMF R := fun h ↦ optProposalPMF (q h) (hlam h) (PR h) (hPR h)
    let πH_bar : PMF H := optHotspotPMF τH PH (hotspotPriorPMF_ne_zero τ0 φ) U
    πH_bar = ProbabilityTheory.gibbsPMF 1 (fun h ↦ φ h / τ0 + U h / τH) ∧
      policyRegularizer τH lamR PH PR πH_bar πR_bar ≠ ⊤ ∧
      regularizedObjReal q τH lamR PH PR πH_bar πR_bar = outerOptValue τH PH U ∧
      (∀ (πH : PMF H) (πR : H → PMF R),
        regularizedObjEReal q τH lamR PH PR πH πR ≤ (outerOptValue τH PH U : EReal)) ∧
      (∀ (πH : PMF H) (πR : H → PMF R),
        regularizedObjEReal q τH lamR PH PR πH πR = (outerOptValue τH PH U : EReal) ↔
          πH = πH_bar ∧ πR = πR_bar) ∧
      (⨆ (πH : PMF H) (πR : H → PMF R), regularizedObjEReal q τH lamR PH PR πH πR) =
        (outerOptValue τH PH U : EReal) := by
  intro PH U πR_bar πH_bar
  obtain ⟨hfin, hreal, _, hle, heq, hsup⟩ :=
    proposition_regularized_policy_decomposition q hτ hlam PH (hotspotPriorPMF_ne_zero τ0 φ) PR hPR
  exact ⟨optHotspotPMF_hotspotPriorPMF_eq_gibbsPMF τ0 τH φ U, hfin, hreal, hle, heq, hsup⟩

end Papers.arxiv_2604_19641
