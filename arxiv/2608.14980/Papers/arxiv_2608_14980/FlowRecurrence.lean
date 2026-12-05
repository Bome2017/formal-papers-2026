module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lin Niu, Yi Wang, and Yufeng Zhang, "Birkhoff center and recurrent behavior of differentially
positive systems on a homogeneous space", arXiv:2608.14980 (v1), https://arxiv.org/abs/2608.14980.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.Flow.TrajectoryEquiv
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.OmegaLimit

/-!
# Flow Orbits, Recurrence, Birkhoff Center, IP-Sets, Poincaré Recurrence, and Separation Index

This module establishes the topological dynamics, ergodic recurrence, IP-set return-time, and
metric separation-index foundations inside `Papers.«arxiv-2608.14980»` used in the analysis of the
Birkhoff center of strongly differentially positive systems:

1. **Orbits, recurrence, and Birkhoff center**:
   positive and negative semiorbits $O^+(x)$, $O^-(x)$, full orbit $O(x)$, recurrent points
   $\mathcal{R}(\varphi) = \{x \mid x \in \omega_\varphi(x)\}$, the Birkhoff center
   $\mathcal{B}(\varphi) = \overline{\mathcal{R}(\varphi)}$, invariance and closedness properties,
   and invariance of every connected component of an invariant set (in particular of
   $\mathcal{B}(\varphi)$).
2. **Precompact forward-orbit $\omega$-limit sets**:
   tail-closure intersection representation $\omega_\varphi(x) = \bigcap_{s \ge 0}
   \overline{O^+(\varphi_s(x))}$, nonemptiness, compactness, and connectedness of
   $\omega_\varphi(x)$ when $\overline{O^+(x)}$ is compact in a Hausdorff space, plus the
   singleton-limit characterization for recurrent points.
3. **IP-sets and return-time theorem**:
   IP-sets $S \subseteq \mathbb{R}^+$, periodic window sets $\mathcal{T}(\tau, \varepsilon)$,
   return-time sets $N(z, \theta)$, pigeonhole intersection of IP-sets with periodic windows,
   inductive construction of an IP-set of return times in $N(z, \theta)$ with generators bounded
   below by $\tau$, and the corollary $N(z, \theta) \cap \mathcal{T}(\tau, \varepsilon) \neq
   \emptyset$ for every recurrent point $z$.
4. **Poincaré recurrence and Birkhoff center**:
   for a continuous $\mathbb{R}$-flow preserving a Borel probability measure $\mu$ on a
   second-countable pseudometric space, $\mathrm{supp}(\mu) \subseteq \mathcal{B}(\varphi)$.
5. **Separation index and Hausdorff inequality**:
   the separation index $\underline{\mathrm{dist}}(A, B) = \inf_{a \in A, b \in B} d(a, b)$,
   its monotonicity, symmetry, singleton reduction to `Metric.infDist`, positivity for disjoint
   compact and closed nonempty sets, and the Hausdorff-perturbation inequality
   $\underline{\mathrm{dist}}(A, B) \le \underline{\mathrm{dist}}(A, C) + d_{\mathcal{H}}(B, C)$.

## Main declarations

* `posSemiorbit`, `negSemiorbit`, `fullOrbit`,
  `fullOrbit_eq_posSemiorbit_union_negSemiorbit`, `isConnected_posSemiorbit`,
  `omegaLimitPt_subset_closure_posSemiorbit`.
* `IsRecurrentPt`, `recurrentSet`, `birkhoffCenter`, `isRecurrentPt_apply_iff`,
  `isInvariant_recurrentSet`, `isInvariant_birkhoffCenter`, `isClosed_birkhoffCenter`,
  `posSemiorbit_subset_recurrentSet_of_isRecurrentPt`,
  `fullOrbit_subset_omegaLimitPt_of_isRecurrentPt`,
  `mapsTo_connectedComponentIn_of_isInvariant`, `isInvariant_connectedComponentIn_birkhoffCenter`.
* `omegaLimitPt_eq_iInter_closure`, `nonempty_omegaLimitPt_of_isCompact_closure_posSemiorbit`,
  `isCompact_omegaLimitPt_of_isCompact_closure_posSemiorbit`,
  `isConnected_omegaLimitPt_of_isCompact_closure_posSemiorbit`,
  `omegaLimitPt_eq_singleton_iff_isStationaryPt`, `nontrivial_omegaLimitPt_of_not_isStationaryPt`.
* `IsIPSet`, `returnTimeSet`, `periodicWindowSet`,
  `IsIPSet.inter_periodicWindowSet_nonempty`, `IsIPSet.inter_periodicWindowSet_nonneg_nonempty`,
  `exists_isIPSet_ge_subset_returnTimeSet`, `returnTimeSet_inter_periodicWindowSet_nonempty`.
* `support_subset_birkhoffCenter`.
* `sepDist`, `sepDist_le_dist`, `le_sepDist_of_forall`, `sepDist_nonneg`, `sepDist_comm`,
  `sepDist_mono_left`, `sepDist_mono_right`, `sepDist_singleton_left`,
  `sepDist_pos_of_isCompact_isClosed_disjoint`, `sepDist_le_sepDist_add_hausdorffDist`.

## Source correspondence

* Formalized from `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`):
  * Section `\label{SDP}` (flow semiorbits, orbits, $\omega$-limit set properties, recurrent
    points, Birkhoff center): `posSemiorbit`, `negSemiorbit`, `fullOrbit`, `IsRecurrentPt`,
    `recurrentSet`, `birkhoffCenter`, `omegaLimitPt_eq_iInter_closure`,
    `nonempty_omegaLimitPt_of_isCompact_closure_posSemiorbit`,
    `isCompact_omegaLimitPt_of_isCompact_closure_posSemiorbit`,
    `isConnected_omegaLimitPt_of_isCompact_closure_posSemiorbit`.
  * Section `\label{mr}` (invariant probability measure support in $\mathcal{B}(\varphi)$, used
    for `\label{Thm_2.2}`): `support_subset_birkhoffCenter`.
  * Section `\label{s3.2}` (separation index, `\label{dis_2}`, and Remark on IP-sets):
    `sepDist`, `sepDist_le_sepDist_add_hausdorffDist`, `IsIPSet`, `returnTimeSet`,
    `periodicWindowSet`, `exists_isIPSet_ge_subset_returnTimeSet`,
    `returnTimeSet_inter_periodicWindowSet_nonempty`.
-/

@[expose] public section

namespace Papers.arxiv_2608_14980

open Filter Function Set Topology

/-! ### 1. Orbits, recurrence, and Birkhoff center -/

section OrbitsAndRecurrence

variable {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)

/-- The positive semiorbit $O^+(x) = \{\varphi_t(x) \mid t \ge 0\}$ of a point $x \in X$ under a
continuous $\mathbb{R}$-flow $\varphi$. -/
def posSemiorbit (x : X) : Set X :=
  {y | ∃ t : ℝ, 0 ≤ t ∧ φ t x = y}

lemma posSemiorbit_def (x : X) :
    posSemiorbit φ x = {y | ∃ t : ℝ, 0 ≤ t ∧ φ t x = y} := rfl

@[simp, grind =]
lemma mem_posSemiorbit_iff {φ : Flow ℝ X} {x y : X} :
    y ∈ posSemiorbit φ x ↔ ∃ t : ℝ, 0 ≤ t ∧ φ t x = y := Iff.rfl

lemma mem_posSemiorbit_self (x : X) : x ∈ posSemiorbit φ x :=
  ⟨0, le_rfl, φ.map_zero_apply x⟩

lemma posSemiorbit_eq_image_Ici (x : X) :
    posSemiorbit φ x = (fun t : ℝ ↦ φ t x) '' Ici 0 := by
  ext y
  simp [mem_posSemiorbit_iff]

/-- The positive semiorbit $O^+(x)$ of any point under a continuous $\mathbb{R}$-flow is
connected. -/
theorem isConnected_posSemiorbit (x : X) : IsConnected (posSemiorbit φ x) := by
  rw [posSemiorbit_eq_image_Ici]
  exact isConnected_Ici.image _ (φ.continuous continuous_id continuous_const).continuousOn

/-- Shifting a point forward by $t \ge 0$ shrinks its positive semiorbit:
$O^+(\varphi_t(x)) \subseteq O^+(x)$. -/
theorem posSemiorbit_apply_subset {t : ℝ} (ht : 0 ≤ t) (x : X) :
    posSemiorbit φ (φ t x) ⊆ posSemiorbit φ x := by
  rintro y ⟨s, hs, rfl⟩
  exact ⟨s + t, add_nonneg hs ht, by rw [φ.map_add]⟩

/-- The $\omega$-limit set $\omega_\varphi(x)$ is contained in $\overline{O^+(x)}$. -/
theorem omegaLimitPt_subset_closure_posSemiorbit (x : X) :
    φ.omegaLimitPt x ⊆ closure (posSemiorbit φ x) := by
  intro y hy
  rw [Flow.mem_omegaLimitPt_iff_mapClusterPt, mapClusterPt_iff_frequently] at hy
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨t, ht, hty⟩ := frequently_atTop.mp (hy U hU) 0
  exact ⟨φ t x, hty, t, ht, rfl⟩

/-- The negative semiorbit $O^-(x) = \{\varphi_t(x) \mid t \le 0\}$ of a point $x \in X$ under a
continuous $\mathbb{R}$-flow $\varphi$. -/
def negSemiorbit (x : X) : Set X :=
  {y | ∃ t : ℝ, t ≤ 0 ∧ φ t x = y}

lemma negSemiorbit_def (x : X) :
    negSemiorbit φ x = {y | ∃ t : ℝ, t ≤ 0 ∧ φ t x = y} := rfl

@[simp, grind =]
lemma mem_negSemiorbit_iff {φ : Flow ℝ X} {x y : X} :
    y ∈ negSemiorbit φ x ↔ ∃ t : ℝ, t ≤ 0 ∧ φ t x = y := Iff.rfl

lemma mem_negSemiorbit_self (x : X) : x ∈ negSemiorbit φ x :=
  ⟨0, le_rfl, φ.map_zero_apply x⟩

/-- The full orbit $O(x) = \{\varphi_t(x) \mid t \in \mathbb{R}\}$ of a point $x \in X$ under a
continuous $\mathbb{R}$-flow $\varphi$. -/
def fullOrbit (x : X) : Set X :=
  {y | ∃ t : ℝ, φ t x = y}

lemma fullOrbit_def (x : X) :
    fullOrbit φ x = {y | ∃ t : ℝ, φ t x = y} := rfl

@[simp, grind =]
lemma mem_fullOrbit_iff {φ : Flow ℝ X} {x y : X} :
    y ∈ fullOrbit φ x ↔ ∃ t : ℝ, φ t x = y := Iff.rfl

lemma mem_fullOrbit_self (x : X) : x ∈ fullOrbit φ x :=
  ⟨0, φ.map_zero_apply x⟩

/-- The full orbit $O(x)$ is the union of the positive and negative semiorbits
$O^+(x) \cup O^-(x)$. -/
theorem fullOrbit_eq_posSemiorbit_union_negSemiorbit (x : X) :
    fullOrbit φ x = posSemiorbit φ x ∪ negSemiorbit φ x := by
  ext y
  simp only [mem_fullOrbit_iff, mem_union, mem_posSemiorbit_iff, mem_negSemiorbit_iff]
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_total 0 t with ht | ht
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) <;> exact ⟨t, rfl⟩

/-- A point $x \in X$ is recurrent for $\varphi$ if $x \in \omega_\varphi(x)$. -/
def IsRecurrentPt (x : X) : Prop :=
  x ∈ φ.omegaLimitPt x

lemma isRecurrentPt_def (x : X) :
    IsRecurrentPt φ x = (x ∈ φ.omegaLimitPt x) := rfl

@[simp, grind =]
lemma isRecurrentPt_iff {φ : Flow ℝ X} {x : X} :
    IsRecurrentPt φ x ↔ x ∈ φ.omegaLimitPt x := Iff.rfl

/-- The set $\mathcal{R}(\varphi) = \{x \in X \mid x \in \omega_\varphi(x)\}$ of all recurrent
points of $\varphi$. -/
def recurrentSet : Set X :=
  {x | IsRecurrentPt φ x}

lemma recurrentSet_def :
    recurrentSet φ = {x | IsRecurrentPt φ x} := rfl

@[simp, grind =]
lemma mem_recurrentSet_iff {φ : Flow ℝ X} {x : X} :
    x ∈ recurrentSet φ ↔ IsRecurrentPt φ x := Iff.rfl

/-- The Birkhoff center $\mathcal{B}(\varphi) = \overline{\mathcal{R}(\varphi)}$ of $\varphi$. -/
def birkhoffCenter : Set X :=
  closure (recurrentSet φ)

lemma birkhoffCenter_def :
    birkhoffCenter φ = closure (recurrentSet φ) := rfl

lemma recurrentSet_subset_birkhoffCenter : recurrentSet φ ⊆ birkhoffCenter φ :=
  subset_closure

/-- Recurrence is invariant along orbits: $\varphi_t(x)$ is recurrent iff $x$ is recurrent. -/
theorem isRecurrentPt_apply_iff (t : ℝ) (x : X) :
    IsRecurrentPt φ (φ t x) ↔ IsRecurrentPt φ x := by
  simp only [isRecurrentPt_iff, Flow.omegaLimitPt_apply]
  exact (φ.isInvariant_omegaLimitPt x).flow_apply_mem_iff t

/-- The set of recurrent points $\mathcal{R}(\varphi)$ is $\varphi$-invariant. -/
theorem isInvariant_recurrentSet : IsInvariant φ (recurrentSet φ) := fun t x hx ↦ by
  rwa [mem_recurrentSet_iff, isRecurrentPt_apply_iff]

/-- The Birkhoff center $\mathcal{B}(\varphi)$ is $\varphi$-invariant. -/
theorem isInvariant_birkhoffCenter : IsInvariant φ (birkhoffCenter φ) :=
  (isInvariant_recurrentSet φ).closure

/-- The Birkhoff center $\mathcal{B}(\varphi)$ is closed. -/
theorem isClosed_birkhoffCenter : IsClosed (birkhoffCenter φ) :=
  isClosed_closure

/-- Every point in the positive semiorbit of a recurrent point is recurrent. -/
theorem posSemiorbit_subset_recurrentSet_of_isRecurrentPt {x : X} (hx : IsRecurrentPt φ x) :
    posSemiorbit φ x ⊆ recurrentSet φ := by
  rintro y ⟨t, _, rfl⟩
  exact isInvariant_recurrentSet φ t hx

/-- The entire orbit of a recurrent point lies in its $\omega$-limit set. -/
theorem fullOrbit_subset_omegaLimitPt_of_isRecurrentPt {x : X} (hx : IsRecurrentPt φ x) :
    fullOrbit φ x ⊆ φ.omegaLimitPt x := by
  rintro y ⟨t, rfl⟩
  exact φ.isInvariant_omegaLimitPt x t hx

/-- If a closed $\varphi$-invariant set $S$ contains $x$, then $\omega_\varphi(x) \subseteq S$. -/
theorem omegaLimitPt_subset_of_mem_of_isClosed_of_isInvariant {S : Set X} (hScl : IsClosed S)
    (hSinv : IsInvariant φ S) {x : X} (hx : x ∈ S) :
    φ.omegaLimitPt x ⊆ S := by
  refine (omegaLimitPt_subset_closure_posSemiorbit φ x).trans (hScl.closure_subset_iff.mpr ?_)
  rintro y ⟨t, _, rfl⟩
  exact hSinv t hx

/-- Every connected component of a $\varphi$-invariant set $S$ is $\varphi$-invariant. -/
theorem mapsTo_connectedComponentIn_of_isInvariant {S : Set X} (hS : IsInvariant φ S) (a : X) :
    IsInvariant φ (connectedComponentIn S a) := by
  intro t b hb
  have hcomp_eq : connectedComponentIn S a = connectedComponentIn S b :=
    connectedComponentIn_eq hb
  have hbS : b ∈ S := connectedComponentIn_subset S a hb
  have horb_sub : fullOrbit φ b ⊆ S := by
    rintro y ⟨s, rfl⟩
    exact hS s hbS
  have horb_conn : IsPreconnected (fullOrbit φ b) := by
    have heq : fullOrbit φ b = (fun s : ℝ ↦ φ s b) '' univ := by
      ext y; simp [mem_fullOrbit_iff]
    rw [heq]
    exact isPreconnected_univ.image _ (φ.continuous continuous_id continuous_const).continuousOn
  have hsub : fullOrbit φ b ⊆ connectedComponentIn S b :=
    horb_conn.subset_connectedComponentIn (mem_fullOrbit_self φ b) horb_sub
  rw [hcomp_eq]
  exact hsub ⟨t, rfl⟩

/-- Every connected component of the Birkhoff center $\mathcal{B}(\varphi)$ is
$\varphi$-invariant. -/
theorem isInvariant_connectedComponentIn_birkhoffCenter (a : X) :
    IsInvariant φ (connectedComponentIn (birkhoffCenter φ) a) :=
  mapsTo_connectedComponentIn_of_isInvariant φ (isInvariant_birkhoffCenter φ) a

end OrbitsAndRecurrence

section TopologyHelpers

variable {X : Type*} [TopologicalSpace X]

/-- If a connected set $S$ meets both an open set $U$ and the complement of $\overline{U}$, then
$S$ meets the boundary $\overline{U} \setminus U$. -/
theorem isConnected_exists_mem_frontier_of_nonempty_inter {S U : Set X}
    (hS : IsConnected S) (hU : IsOpen U) (hne₁ : (S ∩ U).Nonempty)
    (hne₂ : (S ∩ (closure U)ᶜ).Nonempty) :
    (S ∩ (closure U \ U)).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : S ⊆ U ∪ (closure U)ᶜ := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · right
      intro hcl
      have hzmem : z ∈ S ∩ (closure U \ U) := ⟨hz, hcl, hzU⟩
      rw [h] at hzmem
      exact hzmem
  have hdisj : S ∩ (U ∩ (closure U)ᶜ) = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hzU hnc
    exact hnc (subset_closure hzU)
  obtain ⟨z, hz⟩ := hS.isPreconnected U (closure U)ᶜ hU isClosed_closure.isOpen_compl hsub hne₁ hne₂
  rw [hdisj] at hz
  exact hz

/-- Every connected component of a closed set is closed. -/
theorem isClosed_connectedComponentIn {S : Set X} (hS : IsClosed S) (a : X) :
    IsClosed (connectedComponentIn S a) := by
  by_cases ha : a ∈ S
  · rw [connectedComponentIn_eq_image ha]
    exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty ha]
    exact isClosed_empty

end TopologyHelpers

/-! ### 2. Precompact forward-orbit $\omega$-limit set properties -/

section PrecompactOmegaLimit

variable {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)

private lemma posSemiorbit_apply_eq_image_Ici (s : ℝ) (x : X) :
    posSemiorbit φ (φ s x) = (fun t : ℝ ↦ φ t x) '' Ici s := by
  ext y
  simp only [mem_posSemiorbit_iff, mem_image, mem_Ici]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + s, by linarith, by rw [φ.map_add]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - s, sub_nonneg.mpr ht, by rw [← φ.map_add, sub_add_cancel]⟩

/-- The $\omega$-limit set equals the intersection of the closures of the forward tails
$O^+(\varphi_s(x))$ over all $s \ge 0$. -/
theorem omegaLimitPt_eq_iInter_closure (x : X) :
    φ.omegaLimitPt x = ⋂ s ∈ Ici (0 : ℝ), closure (posSemiorbit φ (φ s x)) := by
  have h1 : φ.omegaLimitPt x = {y | MapClusterPt y atTop (fun t : ℝ ↦ φ t x)} := by
    ext y; exact Flow.mem_omegaLimitPt_iff_mapClusterPt
  rw [h1, TauCeti.setOf_mapClusterPt_atTop_eq_iInter (fun t : ℝ ↦ φ t x) 0]
  ext y
  simp only [mem_iInter, posSemiorbit_apply_eq_image_Ici]
  exact ⟨fun h s hs ↦ h ⟨s, hs⟩, fun h s ↦ h s.1 s.2⟩

/-- If $\overline{O^+(x)}$ is compact, then $\omega_\varphi(x)$ is nonempty. -/
theorem nonempty_omegaLimitPt_of_isCompact_closure_posSemiorbit {x : X}
    (hK : IsCompact (closure (posSemiorbit φ x))) :
    (φ.omegaLimitPt x).Nonempty := by
  have hmaps : Tendsto (fun t : ℝ ↦ φ t x) atTop (𝓟 (closure (posSemiorbit φ x))) := by
    rw [tendsto_principal]
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact subset_closure ⟨t, ht, rfl⟩
  obtain ⟨y, -, hy⟩ := hK.exists_mapClusterPt hmaps
  exact ⟨y, Flow.mem_omegaLimitPt_iff_mapClusterPt.mpr hy⟩

/-- If $\overline{O^+(x)}$ is compact, then $\omega_\varphi(x)$ is compact. -/
theorem isCompact_omegaLimitPt_of_isCompact_closure_posSemiorbit {x : X}
    (hK : IsCompact (closure (posSemiorbit φ x))) :
    IsCompact (φ.omegaLimitPt x) :=
  hK.of_isClosed_subset (φ.isClosed_omegaLimitPt x) (omegaLimitPt_subset_closure_posSemiorbit φ x)

/-- On a Hausdorff space, if $\overline{O^+(x)}$ is compact, then $\omega_\varphi(x)$ is
connected. -/
theorem isConnected_omegaLimitPt_of_isCompact_closure_posSemiorbit [T2Space X] {x : X}
    (hK : IsCompact (closure (posSemiorbit φ x))) :
    IsConnected (φ.omegaLimitPt x) := by
  refine ⟨nonempty_omegaLimitPt_of_isCompact_closure_posSemiorbit φ hK, ?_⟩
  have h1 : φ.omegaLimitPt x = {y | MapClusterPt y atTop (fun t : ℝ ↦ φ t x)} := by
    ext y; exact Flow.mem_omegaLimitPt_iff_mapClusterPt
  rw [h1]
  refine TauCeti.isPreconnected_setOf_mapClusterPt_atTop (a := (0 : ℝ)) hK
    (φ.continuous continuous_id continuous_const).continuousOn fun t ht ↦ ?_
  exact subset_closure ⟨t, ht, rfl⟩

/-- For a recurrent point $x$ on a $T_2$ space, $\omega_\varphi(x) = \{x\}$ iff $x$ is a
stationary point of $\varphi$. -/
theorem omegaLimitPt_eq_singleton_iff_isStationaryPt [T2Space X] {x : X}
    (hx : IsRecurrentPt φ x) :
    φ.omegaLimitPt x = {x} ↔ φ.IsStationaryPt x := by
  constructor
  · intro heq t
    have hmem : φ t x ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x t hx
    rw [heq, mem_singleton_iff] at hmem
    exact hmem
  · intro hstat
    ext y
    rw [Flow.mem_omegaLimitPt_iff_mapClusterPt, mem_singleton_iff]
    have hconst : (fun t : ℝ ↦ φ t x) = fun _ ↦ x := funext fun t ↦ hstat t
    rw [hconst]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ tendsto_const_nhds.mapClusterPt⟩
    have : (𝓝 y ⊓ map (fun _ : ℝ ↦ x) atTop).NeBot := hy
    have hct : Tendsto (fun _ : ℝ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
    exact tendsto_nhds_unique (f := id)
      (tendsto_id.mono_left inf_le_left)
      (tendsto_id.mono_left (inf_le_right.trans hct))

/-- If a recurrent point $x$ is not stationary, then $\omega_\varphi(x)$ is nontrivial (contains
at least two distinct points). -/
theorem nontrivial_omegaLimitPt_of_not_isStationaryPt {x : X}
    (hx : IsRecurrentPt φ x) (hns : ¬ φ.IsStationaryPt x) :
    (φ.omegaLimitPt x).Nontrivial := by
  rw [Flow.isStationaryPt_iff, not_forall] at hns
  obtain ⟨t, ht⟩ := hns
  exact ⟨φ t x, φ.isInvariant_omegaLimitPt x t hx, x, hx, ht⟩

end PrecompactOmegaLimit

/-! ### 3. IP-sets and return-time theorem -/

section IPSets

/-- A subset $S \subseteq \mathbb{R}$ is an IP-set if there exists a sequence
$(p_i)_{i \in \mathbb{N}}$ of positive real numbers such that $S$ consists of all nonempty
finite sums of distinct terms of $(p_i)$. -/
def IsIPSet (S : Set ℝ) : Prop :=
  ∃ p : ℕ → ℝ, (∀ i, 0 < p i) ∧ S = {r | ∃ F : Finset ℕ, F.Nonempty ∧ r = ∑ i ∈ F, p i}

lemma isIPSet_def (S : Set ℝ) :
    IsIPSet S =
      (∃ p : ℕ → ℝ, (∀ i, 0 < p i) ∧ S = {r | ∃ F : Finset ℕ, F.Nonempty ∧ r = ∑ i ∈ F, p i}) :=
  rfl

@[simp, grind =]
lemma isIPSet_iff {S : Set ℝ} :
    IsIPSet S ↔
      ∃ p : ℕ → ℝ, (∀ i, 0 < p i) ∧ S = {r | ∃ F : Finset ℕ, F.Nonempty ∧ r = ∑ i ∈ F, p i} :=
  Iff.rfl

/-- The return-time set $N(z, \theta) = \{t > 0 \mid d(\varphi_t(z), z) < \theta\}$ of a point
$z$ under a flow $\varphi$ on a pseudometric space. -/
def returnTimeSet {X : Type*} [PseudoMetricSpace X] (φ : Flow ℝ X) (z : X) (θ : ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ dist (φ t z) z < θ}

lemma returnTimeSet_def {X : Type*} [PseudoMetricSpace X] (φ : Flow ℝ X) (z : X) (θ : ℝ) :
    returnTimeSet φ z θ = {t : ℝ | 0 < t ∧ dist (φ t z) z < θ} := rfl

@[simp, grind =]
lemma mem_returnTimeSet_iff {X : Type*} [PseudoMetricSpace X] {φ : Flow ℝ X}
    {z : X} {θ t : ℝ} :
    t ∈ returnTimeSet φ z θ ↔ 0 < t ∧ dist (φ t z) z < θ := Iff.rfl

/-- The periodic window set
$\mathcal{T}(\tau, \varepsilon) =
\{n\tau + t \mid n \in \mathbb{N},\; n \ge 1,\; |t| < \varepsilon\}$. -/
def periodicWindowSet (τ ε : ℝ) : Set ℝ :=
  {s : ℝ | ∃ (n : ℕ) (t : ℝ), 1 ≤ n ∧ |t| < ε ∧ s = n * τ + t}

lemma periodicWindowSet_def (τ ε : ℝ) :
    periodicWindowSet τ ε = {s : ℝ | ∃ (n : ℕ) (t : ℝ), 1 ≤ n ∧ |t| < ε ∧ s = n * τ + t} := rfl

@[simp, grind =]
lemma mem_periodicWindowSet_iff {τ ε s : ℝ} :
    s ∈ periodicWindowSet τ ε ↔ ∃ (n : ℕ) (t : ℝ), 1 ≤ n ∧ |t| < ε ∧ s = n * τ + t := Iff.rfl

/-- Pigeonhole lemma for finite partial sums modulo $\tau$: given any sequence $p : \mathbb{N} \to
\mathbb{R}$ and $\tau, \varepsilon > 0$, there exist $a < b$ such that the block sum
$s = \sum_{i \in [a, b)} p_i$ differs from an integer multiple of $\tau$ by strictly less than
$\varepsilon$. -/
private lemma exists_Ico_sum_near_mul (p : ℕ → ℝ) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (a b : ℕ) (m : ℤ) (t : ℝ), a < b ∧ |t| < ε ∧
      ∑ i ∈ Finset.Ico a b, p i = (m : ℝ) * τ + t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (τ / ε)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    exact not_lt_of_ge (div_nonneg hτ.le hε.le) (by simpa using hN)
  let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, p i
  let f : Fin (N + 1) → Fin N := fun k ↦
    ⟨Nat.floor ((N : ℝ) * Int.fract (S k.1 / τ)), by
      have hlt : (N : ℝ) * Int.fract (S k.1 / τ) < (N : ℝ) := by
        calc (N : ℝ) * Int.fract (S k.1 / τ) < (N : ℝ) * 1 :=
              mul_lt_mul_of_pos_left (Int.fract_lt_one _) (Nat.cast_pos.mpr hNpos)
          _ = (N : ℝ) := mul_one _
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by
    simp only [Fintype.card_fin]; exact Nat.lt_succ_self N
  obtain ⟨j, k, hjk, hfjk⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hjk_val : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
  suffices hmain : ∀ a b : ℕ, a < b →
      Nat.floor ((N : ℝ) * Int.fract (S a / τ)) = Nat.floor ((N : ℝ) * Int.fract (S b / τ)) →
      ∃ (m : ℤ) (t : ℝ), |t| < ε ∧ ∑ i ∈ Finset.Ico a b, p i = (m : ℝ) * τ + t by
    rcases lt_or_gt_of_ne hjk_val with hlt | hgt
    · obtain ⟨m, t, ht, hsum⟩ := hmain j.1 k.1 hlt (congrArg Fin.val hfjk)
      exact ⟨j.1, k.1, m, t, hlt, ht, hsum⟩
    · obtain ⟨m, t, ht, hsum⟩ := hmain k.1 j.1 hgt (congrArg Fin.val hfjk).symm
      exact ⟨k.1, j.1, m, t, hgt, ht, hsum⟩
  intro a b hab hfl
  set u := Int.fract (S a / τ)
  set v := Int.fract (S b / τ)
  have hu0 : 0 ≤ (N : ℝ) * u := mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _)
  have hv0 : 0 ≤ (N : ℝ) * v := mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _)
  have hu_ge : (Nat.floor ((N : ℝ) * u) : ℝ) ≤ (N : ℝ) * u := Nat.floor_le hu0
  have hu_lt : (N : ℝ) * u < (Nat.floor ((N : ℝ) * u) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv_ge : (Nat.floor ((N : ℝ) * v) : ℝ) ≤ (N : ℝ) * v := Nat.floor_le hv0
  have hv_lt : (N : ℝ) * v < (Nat.floor ((N : ℝ) * v) : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hfl] at hu_ge hu_lt
  have habs_N : |(N : ℝ) * (v - u)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have habs_uv : |v - u| < 1 / (N : ℝ) := by
    rw [mul_sub, ← mul_sub, abs_mul, abs_of_pos hNreal] at habs_N
    rw [lt_div_iff₀' hNreal]; exact habs_N
  have hN_inv : τ / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNreal]
    exact (div_lt_iff₀ hε).mp hN |>.trans_eq (mul_comm _ _)
  have hsum_eq : ∑ i ∈ Finset.Ico a b, p i = S b - S a := by
    have hadd := Finset.sum_range_add_sum_Ico p hab.le
    dsimp only [S]
    linarith
  refine ⟨⌊S b / τ⌋ - ⌊S a / τ⌋, (v - u) * τ, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hτ]
    calc |v - u| * τ < (1 / (N : ℝ)) * τ := mul_lt_mul_of_pos_right habs_uv hτ
      _ = τ / (N : ℝ) := by ring
      _ < ε := hN_inv
  · have hSb : S b = (⌊S b / τ⌋ : ℝ) * τ + v * τ := by
      have h := Int.floor_add_fract (S b / τ)
      have h' : (⌊S b / τ⌋ : ℝ) * τ + v * τ = (S b / τ) * τ := by
        rw [← add_mul, h]
      rw [div_mul_cancel₀ _ hτ.ne'] at h'
      exact h'.symm
    have hSa : S a = (⌊S a / τ⌋ : ℝ) * τ + u * τ := by
      have h := Int.floor_add_fract (S a / τ)
      have h' : (⌊S a / τ⌋ : ℝ) * τ + u * τ = (S a / τ) * τ := by
        rw [← add_mul, h]
      rw [div_mul_cancel₀ _ hτ.ne'] at h'
      exact h'.symm
    have hdiff : S b - S a =
        ((⌊S b / τ⌋ : ℝ) * τ + v * τ) - ((⌊S a / τ⌋ : ℝ) * τ + u * τ) :=
      congrArg₂ (· - ·) hSb hSa
    calc ∑ i ∈ Finset.Ico a b, p i
        = S b - S a := hsum_eq
      _ = ((⌊S b / τ⌋ : ℝ) * τ + v * τ) - ((⌊S a / τ⌋ : ℝ) * τ + u * τ) := hdiff
      _ = ((⌊S b / τ⌋ - ⌊S a / τ⌋ : ℤ) : ℝ) * τ + (v - u) * τ := by push_cast; ring

/-- Every IP-set generated by terms bounded below by $\tau > 0$ meets the periodic window set
$\mathcal{T}(\tau, \varepsilon)$ (with $n \ge 1$) for every $\varepsilon > 0$. -/
theorem IsIPSet.inter_periodicWindowSet_nonempty {p : ℕ → ℝ} {S : Set ℝ} {τ ε : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (hp : ∀ i, τ ≤ p i)
    (hS : S = {r | ∃ F : Finset ℕ, F.Nonempty ∧ r = ∑ i ∈ F, p i}) :
    (S ∩ periodicWindowSet τ ε).Nonempty := by
  let ε' := min ε τ
  have hε' : 0 < ε' := lt_min hε hτ
  obtain ⟨a, b, m, t, hab, ht, hsum⟩ := exists_Ico_sum_near_mul p hτ hε'
  have hsum_ge : τ ≤ ∑ i ∈ Finset.Ico a b, p i := by
    have ha_mem : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hab⟩
    calc τ ≤ p a := hp a
      _ ≤ ∑ i ∈ Finset.Ico a b, p i :=
        Finset.single_le_sum (fun i _ ↦ hτ.le.trans (hp i)) ha_mem
  have ht_lt_τ : t < τ := (le_abs_self t).trans_lt (ht.trans_le (min_le_right ε τ))
  have hm_pos : (0 : ℤ) < m := by
    by_contra hm_le
    push Not at hm_le
    have hmr : (m : ℝ) ≤ 0 := by exact_mod_cast hm_le
    have h1 : (m : ℝ) * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hmr hτ.le
    linarith
  have hm_ge : (1 : ℤ) ≤ m := hm_pos
  refine ⟨∑ i ∈ Finset.Ico a b, p i, ?_, ?_⟩
  · rw [hS]
    exact ⟨Finset.Ico a b, Finset.nonempty_Ico.mpr hab, rfl⟩
  · refine ⟨m.toNat, t, ?_, ht.trans_le (min_le_left ε τ), ?_⟩
    · omega
    · have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (le_of_lt hm_pos)
      rw [hcast]
      exact hsum

/-- Every positive IP-set $S \subseteq \mathbb{R}^+$ meets the non-negative periodic window set
$\{n\tau + t \mid n \in \mathbb{N},\; |t| < \varepsilon\}$ for every $\tau > 0$ and
$\varepsilon > 0$. -/
theorem IsIPSet.inter_periodicWindowSet_nonneg_nonempty {S : Set ℝ} {τ ε : ℝ}
    (hS : IsIPSet S) (hτ : 0 < τ) (hε : 0 < ε) :
    (S ∩ {s : ℝ | ∃ (n : ℕ) (t : ℝ), |t| < ε ∧ s = n * τ + t}).Nonempty := by
  rcases hS with ⟨p, hp, rfl⟩
  let ε' := min ε τ
  have hε' : 0 < ε' := lt_min hε hτ
  obtain ⟨a, b, m, t, hab, ht, hsum⟩ := exists_Ico_sum_near_mul p hτ hε'
  have hsum_pos : 0 < ∑ i ∈ Finset.Ico a b, p i :=
    Finset.sum_pos (fun i _ ↦ hp i) (Finset.nonempty_Ico.mpr hab)
  have ht_lt_τ : t < τ := (le_abs_self t).trans_lt (ht.trans_le (min_le_right ε τ))
  have hm_nonneg : (0 : ℤ) ≤ m := by
    by_contra hm_neg
    push Not at hm_neg
    have hmr : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
    have h1 : (m : ℝ) * τ ≤ -τ := by nlinarith
    linarith
  refine ⟨∑ i ∈ Finset.Ico a b, p i, ⟨Finset.Ico a b, Finset.nonempty_Ico.mpr hab, rfl⟩,
    m.toNat, t, ht.trans_le (min_le_left ε τ), ?_⟩
  have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm_nonneg
  rw [hcast]
  exact hsum

section ReturnTimeIP

variable {X : Type*} [PseudoMetricSpace X]

/-- Helper step for building an IP-set inside `returnTimeSet φ z θ`: given finitely many
already-chosen times whose nonempty subset sums $s$ all satisfy $d(\varphi_s(z), z) < \theta$,
there exists a new return time $p \ge \tau$ such that adding $p$ to any subset sum still lands
strictly inside the $\theta$-ball around $z$. -/
private lemma exists_next_return_time (φ : Flow ℝ X) {z : X} (hz : z ∈ recurrentSet φ)
    {θ τ : ℝ} (hθ : 0 < θ) (S : Finset ℝ) (hS : ∀ s ∈ S, dist (φ s z) z < θ) :
    ∃ p : ℝ, τ ≤ p ∧ dist (φ p z) z < θ ∧ ∀ s ∈ S, dist (φ (p + s) z) z < θ := by
  have hnhds : ∀ s ∈ S, {x : X | dist (φ s x) z < θ} ∈ 𝓝 z := by
    intro s hs
    have hopen : IsOpen ((fun x : X ↦ φ s x) ⁻¹' Metric.ball z θ) :=
      Metric.isOpen_ball.preimage (φ.continuous_toFun s)
    exact hopen.mem_nhds (by simpa [Metric.mem_ball] using hS s hs)
  have hU_mem : Metric.ball z θ ∩ (⋂ s ∈ S, {x : X | dist (φ s x) z < θ}) ∈ 𝓝 z :=
    Filter.inter_mem (Metric.ball_mem_nhds z hθ) ((Filter.biInter_finset_mem S).mpr hnhds)
  rw [mem_recurrentSet_iff, isRecurrentPt_iff, Flow.mem_omegaLimitPt_iff_mapClusterPt,
    mapClusterPt_iff_frequently] at hz
  obtain ⟨p, hpτ, hpU⟩ := frequently_atTop.mp (hz _ hU_mem) τ
  refine ⟨p, hpτ, Metric.mem_ball.mp hpU.1, fun s hs ↦ ?_⟩
  have hmem := (mem_iInter₂.mp hpU.2) s hs
  simpa only [mem_ofPred_eq, add_comm p s, ← φ.map_add] using hmem

/-- For any recurrent point $z \in \mathcal{R}(\varphi)$ on a pseudometric space and any
$\theta > 0$, $\tau > 0$, there exists a sequence $(p_i)_{i \in \mathbb{N}}$ with $p_i \ge \tau$
for all $i$ whose IP-set of nonempty finite sums is contained in the return-time set
$N(z, \theta)$. -/
theorem exists_isIPSet_ge_subset_returnTimeSet (φ : Flow ℝ X) {z : X} (hz : z ∈ recurrentSet φ)
    {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) :
    ∃ p : ℕ → ℝ, (∀ i, τ ≤ p i) ∧
      {r | ∃ F : Finset ℕ, F.Nonempty ∧ r = ∑ i ∈ F, p i} ⊆ returnTimeSet φ z θ := by
  classical
  -- Build prefixes `(p 0, ..., p (n - 1))` recursively together with the invariant that every
  -- nonempty subset sum lies in `ball z θ`.
  let P (n : ℕ) := {f : Fin n → ℝ // (∀ i, τ ≤ f i) ∧
    ∀ F : Finset (Fin n), F.Nonempty → dist (φ (∑ i ∈ F, f i) z) z < θ}
  have hstep : ∀ (n : ℕ) (prev : P n), ∃ next : P (n + 1),
      ∀ i : Fin n, next.1 i.castSucc = prev.1 i := by
    intro n ⟨f, hfτ, hfsum⟩
    let S : Finset ℝ :=
      (Finset.univ.powerset.filter Finset.Nonempty).image (fun F : Finset (Fin n) ↦ ∑ i ∈ F, f i)
    have hS : ∀ s ∈ S, dist (φ s z) z < θ := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨F, hF, rfl⟩
      exact hfsum F (Finset.mem_filter.mp hF).2
    obtain ⟨q, hqτ, hqball, hqS⟩ := exists_next_return_time φ hz hθ S hS
    refine ⟨⟨Fin.snoc f q, ?_, ?_⟩, fun i ↦ by simp only [Fin.snoc_castSucc]⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa only [Fin.snoc_last] using hqτ
      · intro j; simpa only [Fin.snoc_castSucc] using hfτ j
    · intro F hF
      by_cases hlast : Fin.last n ∈ F
      · let G : Finset (Fin n) := Finset.univ.filter fun j ↦ j.castSucc ∈ F
        have hsum_eq : ∑ i ∈ F, Fin.snoc f q i = q + ∑ j ∈ G, f j := by
          rw [← Finset.add_sum_erase _ _ hlast, Fin.snoc_last]
          congr 1
          refine (Finset.sum_bij (fun (j : Fin n) _ ↦ j.castSucc) ?_ ?_ ?_ ?_).symm
          · intro j hj
            exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h
            exact Fin.castSucc_injective n h
          · intro i hi
            rcases Finset.mem_erase.mp hi with ⟨hne, hiF⟩
            refine ⟨i.castPred hne, ?_, Fin.castSucc_castPred i hne⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.castSucc_castPred]⟩
          · intro j _
            simp only [Fin.snoc_castSucc]
        rw [hsum_eq]
        by_cases hG : G.Nonempty
        · refine hqS (∑ j ∈ G, f j) ?_
          exact Finset.mem_image.mpr
            ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ G), hG⟩, rfl⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hG, Finset.sum_empty, add_zero]
          exact hqball
      · let G : Finset (Fin n) := Finset.univ.filter fun j ↦ j.castSucc ∈ F
        have hG : G.Nonempty := by
          obtain ⟨i, hiF⟩ := hF
          have hne : i ≠ Fin.last n := fun h ↦ hlast (h ▸ hiF)
          exact ⟨i.castPred hne,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.castSucc_castPred]⟩⟩
        have hsum_eq : ∑ i ∈ F, Fin.snoc f q i = ∑ j ∈ G, f j := by
          refine (Finset.sum_bij (fun (j : Fin n) _ ↦ j.castSucc) ?_ ?_ ?_ ?_).symm
          · intro j hj
            exact (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h
            exact Fin.castSucc_injective n h
          · intro i hi
            have hne : i ≠ Fin.last n := fun h ↦ hlast (h ▸ hi)
            refine ⟨i.castPred hne, ?_, Fin.castSucc_castPred i hne⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.castSucc_castPred]⟩
          · intro j _
            simp only [Fin.snoc_castSucc]
        rw [hsum_eq]
        exact hfsum G hG
  let seq : ∀ n : ℕ, P n := Nat.rec
    ⟨Fin.elim0, fun i ↦ i.elim0, fun F hF ↦ (hF.choose.elim0)⟩
    (fun n prev ↦ (hstep n prev).choose)
  have hseq_compat : ∀ (n : ℕ) (i : Fin n), (seq (n + 1)).1 i.castSucc = (seq n).1 i :=
    fun n i ↦ (hstep n (seq n)).choose_spec i
  have hseq_mono : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (seq n).1 (Fin.castLE hmn i) = (seq m).1 i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      change (seq (k + 1)).1 (Fin.castLE hmk i).castSucc = (seq m).1 i
      rw [hseq_compat k (Fin.castLE hmk i), ih i]
  let p : ℕ → ℝ := fun i ↦ (seq (i + 1)).1 (Fin.last i)
  have hp_eq : ∀ {n : ℕ} (i : Fin n), (seq n).1 i = p i.1 := by
    intro n i
    have hle : i.1 + 1 ≤ n := i.2
    have h1 := hseq_mono hle (Fin.last i.1)
    have hcast : Fin.castLE hle (Fin.last i.1) = i := Fin.ext rfl
    rw [hcast] at h1
    exact h1
  refine ⟨p, fun i ↦ (seq (i + 1)).2.1 (Fin.last i), ?_⟩
  rintro r ⟨F, hF, rfl⟩
  have hr_pos : 0 < ∑ i ∈ F, p i :=
    Finset.sum_pos (fun i _ ↦ hτ.trans_le ((seq (i + 1)).2.1 (Fin.last i))) hF
  refine ⟨hr_pos, ?_⟩
  let N : ℕ := F.sup id + 1
  have hF_lt : ∀ i ∈ F, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let G : Finset (Fin N) := Finset.univ.filter fun j ↦ j.1 ∈ F
  have hG : G.Nonempty := by
    obtain ⟨i, hi⟩ := hF
    exact ⟨⟨i, hF_lt i hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsum_eq : ∑ i ∈ F, p i = ∑ j ∈ G, (seq N).1 j := by
    refine Finset.sum_bij (fun i hi ↦ (⟨i, hF_lt i hi⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · intro i₁ _ i₂ _ h
      exact congrArg Fin.val h
    · intro j hj
      exact ⟨j.1, (Finset.mem_filter.mp hj).2, Fin.eta j j.2⟩
    · intro i hi
      exact (hp_eq ⟨i, hF_lt i hi⟩).symm
  rw [hsum_eq]
  exact (seq N).2.2 G hG

/-- For every recurrent point $z \in \mathcal{R}(\varphi)$ on a pseudometric space and every
$\theta, \tau, \varepsilon > 0$, the return-time set $N(z, \theta)$ intersects the periodic
window set $\mathcal{T}(\tau, \varepsilon)$. -/
theorem returnTimeSet_inter_periodicWindowSet_nonempty (φ : Flow ℝ X) {z : X}
    (hz : z ∈ recurrentSet φ) {θ τ ε : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (hε : 0 < ε) :
    (returnTimeSet φ z θ ∩ periodicWindowSet τ ε).Nonempty := by
  obtain ⟨p, hp, hsub⟩ := exists_isIPSet_ge_subset_returnTimeSet φ hz hθ hτ
  obtain ⟨t, htS, htW⟩ :=
    IsIPSet.inter_periodicWindowSet_nonempty hτ hε hp (S := _) rfl
  exact ⟨t, hsub htS, htW⟩

end ReturnTimeIP

end IPSets

/-! ### 4. Poincaré recurrence and support of invariant probability measures -/

section PoincareRecurrence

open MeasureTheory

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- By Poincaré recurrence, the support of any $\varphi$-invariant Borel probability measure $\mu$
on a second-countable pseudometric space is contained in the Birkhoff center
$\mathcal{B}(\varphi)$. -/
theorem support_subset_birkhoffCenter (φ : Flow ℝ X) (μ : Measure X)
    [IsProbabilityMeasure μ] (hμ : ∀ t : ℝ, MeasurePreserving (φ t) μ μ) :
    μ.support ⊆ birkhoffCenter φ := by
  have hcons : Conservative (φ 1) μ := (hμ 1).conservative
  have hae : ∀ᵐ x ∂μ, ∀ s ∈ 𝓝 x, ∃ᶠ n in atTop, (φ 1)^[n] x ∈ s :=
    hcons.ae_frequently_mem_of_mem_nhds
  have hiter : ∀ (n : ℕ) (x : X), (φ 1)^[n] x = φ (n : ℝ) x := by
    intro n
    induction n with
    | zero => intro x; simp [φ.map_zero_apply]
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih x, ← φ.map_add, Nat.cast_succ, add_comm]
  have hae_rec : ∀ᵐ x ∂μ, x ∈ recurrentSet φ := by
    refine hae.mono fun x hx ↦ ?_
    rw [mem_recurrentSet_iff, isRecurrentPt_iff, Flow.mem_omegaLimitPt_iff_mapClusterPt,
      mapClusterPt_iff_frequently]
    intro U hU
    rw [frequently_atTop]
    intro a
    obtain ⟨N, hNa⟩ := exists_nat_ge a
    obtain ⟨n, hnN, hnx⟩ := frequently_atTop.mp (hx U hU) N
    refine ⟨(n : ℝ), hNa.trans (Nat.cast_le.mpr hnN), ?_⟩
    rwa [← hiter n x]
  have hae_birk : birkhoffCenter φ ∈ ae μ :=
    hae_rec.mono fun _ hx ↦ recurrentSet_subset_birkhoffCenter φ hx
  exact Measure.support_subset_of_isClosed (isClosed_birkhoffCenter φ) hae_birk

end PoincareRecurrence

/-! ### 5. Separation index and Hausdorff inequality -/

section SeparationIndex

open Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- The separation index $\underline{\mathrm{dist}}(A, B) = \inf_{a \in A, b \in B} d(a, b)$
between two subsets $A, B \subseteq X$ of a pseudometric space. -/
noncomputable def sepDist (A B : Set X) : ℝ :=
  sInf ((fun p : X × X ↦ dist p.1 p.2) '' (A ×ˢ B))

lemma sepDist_def (A B : Set X) :
    sepDist A B = sInf ((fun p : X × X ↦ dist p.1 p.2) '' (A ×ˢ B)) := rfl

private lemma bddBelow_image_dist (A B : Set X) :
    BddBelow ((fun p : X × X ↦ dist p.1 p.2) '' (A ×ˢ B)) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact dist_nonneg⟩

/-- The separation index $\underline{\mathrm{dist}}(A, B)$ is at most $d(a, b)$ for any
$a \in A$ and $b \in B$. -/
theorem sepDist_le_dist {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    sepDist A B ≤ dist a b :=
  csInf_le (bddBelow_image_dist A B) ⟨(a, b), ⟨ha, hb⟩, rfl⟩

/-- If $r \le d(a, b)$ for all $a \in A$ and $b \in B$, and both $A, B$ are nonempty, then
$r \le \underline{\mathrm{dist}}(A, B)$. -/
theorem le_sepDist_of_forall {A B : Set X} {r : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hr : ∀ a ∈ A, ∀ b ∈ B, r ≤ dist a b) :
    r ≤ sepDist A B := by
  refine le_csInf ((hA.prod hB).image _) ?_
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  exact hr a ha b hb

/-- The separation index is always nonnegative. -/
theorem sepDist_nonneg (A B : Set X) : 0 ≤ sepDist A B := by
  by_cases h : (A ×ˢ B).Nonempty
  · refine le_csInf (h.image _) ?_
    rintro _ ⟨p, _, rfl⟩
    exact dist_nonneg
  · rw [not_nonempty_iff_eq_empty] at h
    simp [sepDist_def, h]

/-- Symmetry of the separation index: $\underline{\mathrm{dist}}(A, B) =
\underline{\mathrm{dist}}(B, A)$. -/
theorem sepDist_comm (A B : Set X) : sepDist A B = sepDist B A := by
  have heq : (fun p : X × X ↦ dist p.1 p.2) '' (A ×ˢ B) =
      (fun p : X × X ↦ dist p.1 p.2) '' (B ×ˢ A) := by
    ext r
    simp only [mem_image, mem_prod, Prod.exists]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨b, a, ⟨hb, ha⟩, by rwa [dist_comm]⟩,
      fun ⟨b, a, ⟨hb, ha⟩, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, by rwa [dist_comm]⟩⟩
  rw [sepDist_def, sepDist_def, heq]

/-- Antitonicity of `sepDist` in the first argument (guarded by nonemptiness). -/
theorem sepDist_mono_left {A₁ A₂ B : Set X} (hA₁ : A₁.Nonempty) (hB : B.Nonempty)
    (hsub : A₁ ⊆ A₂) :
    sepDist A₂ B ≤ sepDist A₁ B :=
  le_sepDist_of_forall hA₁ hB fun _ ha _ hb ↦ sepDist_le_dist (hsub ha) hb

/-- Antitonicity of `sepDist` in the second argument (guarded by nonemptiness). -/
theorem sepDist_mono_right {A B₁ B₂ : Set X} (hA : A.Nonempty) (hB₁ : B₁.Nonempty)
    (hsub : B₁ ⊆ B₂) :
    sepDist A B₂ ≤ sepDist A B₁ :=
  le_sepDist_of_forall hA hB₁ fun _ ha _ hb ↦ sepDist_le_dist ha (hsub hb)

/-- For a singleton left argument, $\underline{\mathrm{dist}}(\{x\}, B) = d(x, B)$. -/
@[simp, grind =]
theorem sepDist_singleton_left (x : X) (B : Set X) :
    sepDist {x} B = infDist x B := by
  by_cases hB : B.Nonempty
  · apply le_antisymm
    · rw [le_infDist hB]
      intro b hb
      exact sepDist_le_dist (mem_singleton x) hb
    · refine le_sepDist_of_forall (singleton_nonempty x) hB ?_
      rintro a rfl b hb
      exact infDist_le_dist_of_mem hb
  · rw [not_nonempty_iff_eq_empty] at hB
    subst hB
    simp [sepDist_def, infDist_empty]

/-- If $A$ is compact and nonempty, $B$ is closed and nonempty, and $A \cap B = \emptyset$, then
$\underline{\mathrm{dist}}(A, B) > 0$. -/
theorem sepDist_pos_of_isCompact_isClosed_disjoint {A B : Set X}
    (hAcpt : IsCompact A) (hAne : A.Nonempty) (hBcl : IsClosed B) (hBne : B.Nonempty)
    (hdisj : Disjoint A B) :
    0 < sepDist A B := by
  obtain ⟨a₀, ha₀A, ha₀min⟩ :=
    hAcpt.exists_isMinOn hAne (continuous_infDist_pt B).continuousOn
  have ha₀notB : a₀ ∉ closure B := by
    rw [hBcl.closure_eq]
    exact disjoint_left.mp hdisj ha₀A
  have hpos : 0 < infDist a₀ B := (infDist_pos_iff_notMem_closure hBne).mp ha₀notB
  refine hpos.trans_le (le_sepDist_of_forall hAne hBne fun a ha b hb ↦ ?_)
  exact (ha₀min ha).trans (infDist_le_dist_of_mem hb)

/-- Hausdorff-perturbation inequality for the separation index:
$\underline{\mathrm{dist}}(A, B) \le \underline{\mathrm{dist}}(A, C) + d_{\mathcal{H}}(B, C)$
whenever $A, B, C$ are nonempty and $d_{\mathcal{H}}^{\mathrm{ext}}(B, C) < \infty$. -/
theorem sepDist_le_sepDist_add_hausdorffDist {A B C : Set X}
    (hA : A.Nonempty) (hC : C.Nonempty) (hfin : hausdorffEDist B C ≠ ⊤) :
    sepDist A B ≤ sepDist A C + hausdorffDist B C := by
  have hfin' : hausdorffEDist C B ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have hB : B.Nonempty := nonempty_of_hausdorffEDist_ne_top hC hfin'
  have hle : sepDist A B - hausdorffDist B C ≤ sepDist A C := by
    refine le_sepDist_of_forall hA hC fun a ha c hc ↦ ?_
    have hinf : infDist a B ≤ infDist a C + hausdorffDist C B :=
      infDist_le_infDist_add_hausdorffDist hfin'
    have hsep_inf : sepDist A B ≤ infDist a B := by
      rw [← sepDist_singleton_left]
      exact sepDist_mono_left (singleton_nonempty a) hB (singleton_subset_iff.mpr ha)
    have hinf_dist : infDist a C ≤ dist a c := infDist_le_dist_of_mem hc
    rw [hausdorffDist_comm] at hinf
    linarith
  linarith

end SeparationIndex

end Papers.arxiv_2608_14980

end
