module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Reiter Sørensen, Heidi Søgaard
   Christensen, Rasmus Rask Kragh Jørgensen, Martin Bøgsted, "Bounds on the Posterior-to-Prior
   Ratios for Inclusion Belief under Bounded Differential Privacy", arXiv:2608.30473,
   https://arxiv.org/abs/2608.30473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.ProbabilisticDP
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.Measure.UnitIntervalMap
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Quantile

/-!
# Core Definitions and Preliminaries for Inclusion Belief under Bounded Differential Privacy

Foundational carriers, differential-privacy notions, Gaussian mechanism, and Bayesian
inclusion-belief definitions of Sørensen, Christensen, Jørgensen, and Bøgsted
(`arXiv:2608.30473`), proved under standard Lean axioms:

- Data universes (`\label{def:datauniverse}`): `SimpleGraph X` and `dataUniverseDist`.
- Bounded datasets (`\label{eq:domainGaussianMechanism}`, `\label{eq:Hammeren}`):
  `FixedSizeDataset`, `PopulationDataset`, `datasetHammingDist`, `replaceOneGraph`, and exact
  shortest-path equality `edist_replaceOneGraph_eq`.
- Data-release mechanisms (`\label{def:datareleasemechanism}`, `\label{eq:probmeasure}`) and
  approximate, pure, and probabilistic DP (`\label{def:adp}`, `\label{def:pdp}`).
- Concrete `stdNormalSeed`, `gaussianMechanism` (`\label{eq:gaussianMechanism}`), and
  `l2Sensitivity`.
- Bayesian inclusion belief (`\label{eq:intensitymeasure}`, `\label{eq:conditionalmeasure}`,
  `\label{eq:inclusionInference}`, `\label{eq:auxiliaryEvent}`, `\label{eq:postpriorratio}`):
  `mechDensity`, `intensityMeasure`, `condMechDensity`, `posteriorMeasure`, `inclusionEvent`,
  `auxEvent`, `priorInclusionProb`, and `posteriorToPriorRatio`.
-/

public section

namespace Papers.arxiv_2608_30473

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Matrix

/-! ## 1. Data Universe and Graph Shortest-Path Extended Metric -/

section DataUniverse

variable {X : Type*}

/-- Shortest-path extended distance $d(x, x') \in [0, \infty]$ on a graph `G : SimpleGraph X`. -/
noncomputable def dataUniverseDist (G : SimpleGraph X) (x x' : X) : ℝ≥0∞ := (G.edist x x' : ℝ≥0∞)
/-- Unapplied unfolding formula for `dataUniverseDist`. -/
theorem dataUniverseDist_def (G : SimpleGraph X) :
    dataUniverseDist G = fun x x' ↦ (G.edist x x' : ℝ≥0∞) := by rfl
/-- Pointwise unfolding formula for `dataUniverseDist`. -/
theorem dataUniverseDist_apply (G : SimpleGraph X) (x x' : X) :
    dataUniverseDist G x x' = (G.edist x x' : ℝ≥0∞) := by rfl
/-- Self-distance in a data universe vanishes. -/
@[simp] theorem dataUniverseDist_self (G : SimpleGraph X) (x : X) :
    dataUniverseDist G x x = 0 := by simp [dataUniverseDist]

/-- The data-universe extended distance vanishes if and only if the two datasets are equal. -/
@[simp] theorem dataUniverseDist_eq_zero_iff (G : SimpleGraph X) (x x' : X) :
    dataUniverseDist G x x' = 0 ↔ x = x' := by
  rw [dataUniverseDist, ← ENat.toENNReal_zero, ENat.toENNReal_inj, SimpleGraph.edist_eq_zero_iff]
/-- Symmetry of the data-universe extended distance. -/
theorem dataUniverseDist_comm (G : SimpleGraph X) (x x' : X) :
    dataUniverseDist G x x' = dataUniverseDist G x' x := by
  simp only [dataUniverseDist, SimpleGraph.edist_comm]
/-- Triangle inequality for the data-universe extended distance. -/
theorem dataUniverseDist_triangle (G : SimpleGraph X) (x y z : X) :
    dataUniverseDist G x z ≤ dataUniverseDist G x y + dataUniverseDist G y z := by
  rw [dataUniverseDist, dataUniverseDist, dataUniverseDist, ← ENat.toENNReal_add,
    ENat.toENNReal_le]
  exact G.edist_triangle

/-- The data-universe distance is $\infty$ iff $x$ and $x'$ are not connected in $G$. -/
@[simp] theorem dataUniverseDist_eq_top_iff (G : SimpleGraph X) (x x' : X) :
    dataUniverseDist G x x' = ⊤ ↔ ¬ G.Reachable x x' := by
  rw [dataUniverseDist, ← ENat.toENNReal_top, ENat.toENNReal_inj,
    ← not_iff_not, not_not, ← ne_eq, SimpleGraph.edist_ne_top_iff_reachable]

/-- The data-universe distance equals $k \in \mathbb{N}$ iff $x$ and $x'$ are connected by a
shortest walk of length $k$. -/
theorem dataUniverseDist_eq_natCast_iff (G : SimpleGraph X) (x x' : X) (k : ℕ) :
    dataUniverseDist G x x' = k ↔
      (∃ p : G.Walk x x', p.length = k) ∧ ∀ p : G.Walk x x', k ≤ p.length := by
  rw [dataUniverseDist, ← ENat.toENNReal_coe, ENat.toENNReal_inj]
  refine ⟨fun h ↦ ⟨SimpleGraph.exists_walk_of_edist_eq_coe h, fun p ↦ ?_⟩, ?_⟩
  · exact Nat.cast_le.mp (h ▸ G.edist_le p)
  · rintro ⟨⟨p₀, hp₀⟩, hmin⟩
    refine le_antisymm (by simpa [hp₀] using G.edist_le p₀) ?_
    rw [SimpleGraph.edist_eq_sInf]
    exact le_sInf fun _ ⟨p, hp⟩ ↦ hp ▸ Nat.cast_le.mpr (hmin p)

/-- Two datasets have unit distance $d(x, x') = 1$ iff they are adjacent in $G$. -/
@[simp] theorem dataUniverseDist_eq_one_iff_adj (G : SimpleGraph X) (x x' : X) :
    dataUniverseDist G x x' = 1 ↔ G.Adj x x' := by
  rw [dataUniverseDist, ← ENat.toENNReal_one, ENat.toENNReal_inj,
    SimpleGraph.edist_eq_one_iff_adj]

end DataUniverse

/-! ## 2. Bounded Fixed-Size Datasets, Set-Difference Hamming Distance, and Replace-One Graph -/

/-- Collection $\mathcal{X} = 2^{\mathcal{D}}|_m$ of finite datasets of cardinality $m$. -/
abbrev FixedSizeDataset (D : Type*) (m : ℕ) : Type _ := {s : Finset D // s.card = m}
/-- Collection $2^P|_m$ of datasets of size $m$ drawn from population `Fin n`. -/
abbrev PopulationDataset (n m : ℕ) : Type := FixedSizeDataset (Fin n) m

/-- Bounded replace-one neighbour graph on `FixedSizeDataset D m`. -/
def replaceOneGraph (D : Type*) (m : ℕ) : SimpleGraph (FixedSizeDataset D m) where
  Adj x x' := x ≠ x' ∧ ∃ s : Finset D, s.card + 1 = m ∧ s ⊆ x.1 ∧ s ⊆ x'.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨s, hs, hx, hx'⟩ := h.2; ⟨s, hs, hx', hx⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Unfolding characterization of adjacency in `replaceOneGraph`. -/
theorem replaceOneGraph_adj_iff {D : Type*} {m : ℕ} (x x' : FixedSizeDataset D m) :
    (replaceOneGraph D m).Adj x x' ↔
      x ≠ x' ∧ ∃ s : Finset D, s.card + 1 = m ∧ s ⊆ x.1 ∧ s ⊆ x'.1 := by rfl
/-- Bounded replace-one neighbour graph on `PopulationDataset n m`. -/
abbrev populationGraph (n m : ℕ) : SimpleGraph (PopulationDataset n m) :=
  replaceOneGraph (Fin n) m

section DatasetHamming

variable {D : Type*} [DecidableEq D] {m : ℕ}

/-- Bounded-dataset Hamming distance $d(x, x') = |x \setminus x'|$. -/
def datasetHammingDist (x x' : FixedSizeDataset D m) : ℕ := (x.1 \ x'.1).card
/-- Unapplied unfolding formula for `datasetHammingDist`. -/
theorem datasetHammingDist_def :
    datasetHammingDist (D := D) (m := m) = fun x x' ↦ (x.1 \ x'.1).card := by rfl
/-- Pointwise unfolding formula for `datasetHammingDist`. -/
theorem datasetHammingDist_apply (x x' : FixedSizeDataset D m) :
    datasetHammingDist x x' = (x.1 \ x'.1).card := by rfl
/-- Indicator-sum representation $d(x, x') = \sum_{a \in x} \mathbf{1}_{a \notin x'}$. -/
theorem datasetHammingDist_eq_sum_indicator (x x' : FixedSizeDataset D m) :
    datasetHammingDist x x' = ∑ a ∈ x.1, if a ∉ x'.1 then 1 else 0 := by
  rw [datasetHammingDist_apply, Finset.sdiff_eq_filter, Finset.card_filter]
/-- Self-distance vanishes for `datasetHammingDist`. -/
@[simp] theorem datasetHammingDist_self (x : FixedSizeDataset D m) :
    datasetHammingDist x x = 0 := by simp [datasetHammingDist]
/-- Symmetry of `datasetHammingDist` on fixed-size datasets of equal cardinality $m$. -/
theorem datasetHammingDist_comm (x x' : FixedSizeDataset D m) :
    datasetHammingDist x x' = datasetHammingDist x' x := by
  have h1 := Finset.card_sdiff_add_card_inter x.1 x'.1
  have h2 := Finset.card_sdiff_add_card_inter x'.1 x.1
  rw [Finset.inter_comm, x'.2] at h2; rw [x.2] at h1
  rw [datasetHammingDist, datasetHammingDist]; omega
/-- `datasetHammingDist x x' = 0` holds if and only if $x = x'$. -/
@[simp] theorem datasetHammingDist_eq_zero_iff (x x' : FixedSizeDataset D m) :
    datasetHammingDist x x' = 0 ↔ x = x' := by
  rw [datasetHammingDist, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h ↦ Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [x.2, x'.2])),
    fun h ↦ h ▸ Finset.Subset.rfl⟩
/-- Triangle inequality for `datasetHammingDist`. -/
theorem datasetHammingDist_triangle (x y z : FixedSizeDataset D m) :
    datasetHammingDist x z ≤ datasetHammingDist x y + datasetHammingDist y z := by
  rw [datasetHammingDist, datasetHammingDist, datasetHammingDist]
  have hsub : x.1 \ z.1 ⊆ (x.1 \ y.1) ∪ (y.1 \ z.1) := fun a ha ↦ by
    rw [Finset.mem_sdiff] at ha; rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    exact if hay : a ∈ y.1 then Or.inr ⟨hay, ha.2⟩ else Or.inl ⟨ha.1, hay⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Two fixed-size datasets are adjacent in `replaceOneGraph D m` iff their Hamming distance is
$1$. -/
@[simp] theorem replaceOneGraph_adj_iff_datasetHammingDist_eq_one (x x' : FixedSizeDataset D m) :
    (replaceOneGraph D m).Adj x x' ↔ datasetHammingDist x x' = 1 := by
  rw [replaceOneGraph_adj_iff]
  refine ⟨?_, fun h1 ↦ ?_⟩
  · rintro ⟨hne, s, _, hsx, hsx'⟩
    have hpos := Nat.pos_of_ne_zero (mt (datasetHammingDist_eq_zero_iff x x').mp hne)
    have hle := Finset.card_le_card (Finset.subset_inter hsx hsx')
    have hsum := Finset.card_sdiff_add_card_inter x.1 x'.1
    rw [x.2] at hsum; rw [datasetHammingDist_apply] at hpos ⊢; omega
  · have hne : x ≠ x' := by rintro rfl; simp at h1
    refine ⟨hne, x.1 ∩ x'.1, ?_, Finset.inter_subset_left, Finset.inter_subset_right⟩
    have hsum := Finset.card_sdiff_add_card_inter x.1 x'.1
    rw [x.2] at hsum; rw [datasetHammingDist_apply] at h1; omega

/-- Adjacency in `replaceOneGraph D m` iff $x'$ swaps one $a \in x$ for one $b \notin x$. -/
theorem replaceOneGraph_adj_iff_exists_insert_erase (x x' : FixedSizeDataset D m) :
    (replaceOneGraph D m).Adj x x' ↔
      ∃ a ∈ x.1, ∃ b ∉ x.1, x'.1 = insert b (x.1.erase a) := by
  rw [replaceOneGraph_adj_iff_datasetHammingDist_eq_one]
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · have h1' : datasetHammingDist x' x = 1 := by rwa [datasetHammingDist_comm]
    rw [datasetHammingDist_apply, Finset.card_eq_one] at h1 h1'
    rcases h1 with ⟨a, ha⟩; rcases h1' with ⟨b, hb⟩
    have hax : a ∈ x.1 ∧ a ∉ x'.1 :=
      by simpa [Finset.mem_sdiff] using (ha ▸ Finset.mem_singleton_self a : a ∈ x.1 \ x'.1)
    have hbx : b ∈ x'.1 ∧ b ∉ x.1 :=
      by simpa [Finset.mem_sdiff] using (hb ▸ Finset.mem_singleton_self b : b ∈ x'.1 \ x.1)
    refine ⟨a, hax.1, b, hbx.2, ?_⟩
    ext z; simp only [Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun hz' ↦ ?_, ?_⟩
    · exact if hzx : z ∈ x.1 then Or.inr ⟨fun hza ↦ hax.2 (hza ▸ hz'), hzx⟩
        else Or.inl (by simpa [hb] using (Finset.mem_sdiff.mpr ⟨hz', hzx⟩ : z ∈ x'.1 \ x.1))
    · rintro (rfl | ⟨hne, hzx⟩)
      · exact hbx.1
      · by_contra hz'
        exact hne (by simpa [ha] using (Finset.mem_sdiff.mpr ⟨hzx, hz'⟩ : z ∈ x.1 \ x'.1))
  · rintro ⟨a, ha, b, hb, hx'⟩
    have hsdiff : x.1 \ x'.1 = {a} := by
      ext z
      simp only [hx', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      refine ⟨fun ⟨hzx, hz'⟩ ↦ ?_, ?_⟩
      · push Not at hz'; by_contra hza; exact hz'.2 hza hzx
      · rintro rfl; exact ⟨ha, fun h ↦ h.elim (fun hab ↦ hb (hab ▸ ha)) fun h ↦ h.1 rfl⟩
    rw [datasetHammingDist_apply, hsdiff, Finset.card_singleton]

private theorem edist_replaceOneGraph_le_aux :
    ∀ (k : ℕ) (x x' : FixedSizeDataset D m),
      datasetHammingDist x x' = k → (replaceOneGraph D m).edist x x' ≤ k
  | 0, x, x', hk => by rw [(datasetHammingDist_eq_zero_iff x x').mp hk]; simp
  | k + 1, x, x', hk => by
      have hpos1 : (x.1 \ x'.1).Nonempty := by
        rw [← Finset.card_pos, ← datasetHammingDist_apply, hk]; omega
      have hpos2 : (x'.1 \ x.1).Nonempty := by
        rw [← Finset.card_pos, ← datasetHammingDist_apply, datasetHammingDist_comm, hk]; omega
      rcases hpos1 with ⟨a, ha⟩; rcases hpos2 with ⟨b, hb⟩
      rw [Finset.mem_sdiff] at ha hb
      have hb_ne : b ∉ x.1.erase a := fun h ↦ hb.2 (Finset.mem_of_mem_erase h)
      have hy_card : (insert b (x.1.erase a)).card = m := by
        rw [Finset.card_insert_of_notMem hb_ne, Finset.card_erase_add_one ha.1, x.2]
      let y : FixedSizeDataset D m := ⟨insert b (x.1.erase a), hy_card⟩
      have hadj := (replaceOneGraph_adj_iff_exists_insert_erase x y).mpr ⟨a, ha.1, b, hb.2, rfl⟩
      have hy_dist : datasetHammingDist y x' = k := by
        have hsdiff : y.1 \ x'.1 = (x.1 \ x'.1).erase a := by
          ext z; simp only [y, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hzb ↦ absurd (hzb ▸ hb.1) h2) fun h ↦ ⟨h.1, h.2, h2⟩,
            fun ⟨hne, hzx, hzx'⟩ ↦ ⟨Or.inr ⟨hne, hzx⟩, hzx'⟩⟩
        rw [datasetHammingDist_apply, hsdiff,
          Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha), ← datasetHammingDist_apply, hk]
        omega
      have hed_xy := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
      have hed_yx' := edist_replaceOneGraph_le_aux k y x' hy_dist
      calc (replaceOneGraph D m).edist x x'
          ≤ (replaceOneGraph D m).edist x y + (replaceOneGraph D m).edist y x' :=
            (replaceOneGraph D m).edist_triangle
        _ ≤ 1 + k := by rw [hed_xy]; gcongr
        _ = (↑(k + 1) : ℕ∞) := by push_cast; rw [add_comm]

private theorem walk_length_ge_datasetHammingDist {x x' : FixedSizeDataset D m}
    (w : (replaceOneGraph D m).Walk x x') : datasetHammingDist x x' ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj _ ih =>
      have huv := (replaceOneGraph_adj_iff_datasetHammingDist_eq_one u v).mp hadj
      have htri := datasetHammingDist_triangle u v z
      simp only [SimpleGraph.Walk.length_cons]; omega

/-- Shortest-path extended distance in `replaceOneGraph D m` equals `datasetHammingDist`. -/
theorem edist_replaceOneGraph_eq (x x' : FixedSizeDataset D m) :
    (replaceOneGraph D m).edist x x' = datasetHammingDist x x' := by
  refine le_antisymm (edist_replaceOneGraph_le_aux (datasetHammingDist x x') x x' rfl) ?_
  rw [SimpleGraph.edist_eq_sInf]
  exact le_sInf fun _ ⟨w, hw⟩ ↦ hw ▸ Nat.cast_le.mpr (walk_length_ge_datasetHammingDist w)
/-- On `replaceOneGraph D m`, `dataUniverseDist` coincides with `datasetHammingDist`. -/
theorem dataUniverseDist_replaceOneGraph (x x' : FixedSizeDataset D m) :
    dataUniverseDist (replaceOneGraph D m) x x' = datasetHammingDist x x' := by
  rw [dataUniverseDist_apply, edist_replaceOneGraph_eq, ENat.toENNReal_coe]

end DatasetHamming

/-- Every pair of fixed-size datasets of size $m$ is connected in `replaceOneGraph D m`. -/
theorem reachable_replaceOneGraph {D : Type*} {m : ℕ} (x x' : FixedSizeDataset D m) :
    (replaceOneGraph D m).Reachable x x' := by
  classical
  apply SimpleGraph.reachable_of_edist_ne_top
  rw [edist_replaceOneGraph_eq]; exact ENat.natCast_ne_top _

/-! ## 3. Randomized Data-Release Mechanisms and Induced Output Laws -/

/-- Randomized data-release mechanism $M : \mathcal{X} \times [0, 1] \to \mathcal{T}$ whose
partial map $M(x, \cdot)$ on `unitInterval` is measurable for every dataset $x$. -/
@[ext]
structure DataReleaseMechanism (X T : Type*) [MeasurableSpace T] where
  /-- Underlying deterministic evaluation map $M(x, u)$ driven by uniform seed $u \in [0, 1]$. -/
  toFun : X → unitInterval → T
  /-- Measurability of $u \mapsto M(x, u)$ for every dataset $x \in \mathcal{X}$. -/
  measurable_apply : ∀ x : X, Measurable (toFun x)

section MechanismAPI

variable {X T : Type*} [MeasurableSpace T]

/-- Coercion of a `DataReleaseMechanism` to `X → unitInterval → T`. -/
instance instCoeFunDataReleaseMechanism :
    CoeFun (DataReleaseMechanism X T) (fun _ ↦ X → unitInterval → T) :=
  ⟨DataReleaseMechanism.toFun⟩
/-- Evaluation of a constructed `DataReleaseMechanism` on `(x, u)`. -/
@[simp] theorem DataReleaseMechanism.mk_apply (f : X → unitInterval → T)
    (hf : ∀ x : X, Measurable (f x)) (x : X) (u : unitInterval) :
    (DataReleaseMechanism.mk f hf) x u = f x u := by rfl
/-- Measurability of `u ↦ M x u` for any `M : DataReleaseMechanism X T` and `x : X`. -/
theorem DataReleaseMechanism.measurable (M : DataReleaseMechanism X T) (x : X) :
    Measurable (M x) := by exact M.measurable_apply x

/-- Output probability measure $P_x = \lambda \circ M(x, \cdot)^{-1}$ induced on `T` by driving
`M x` with Lebesgue measure on `unitInterval`. -/
noncomputable def DataReleaseMechanism.law (M : DataReleaseMechanism X T) (x : X) : Measure T :=
  (volume : Measure unitInterval).map (M x)
/-- Unfolding formula for `DataReleaseMechanism.law`. -/
theorem DataReleaseMechanism.law_def (M : DataReleaseMechanism X T) (x : X) :
    M.law x = (volume : Measure unitInterval).map (M x) := by rfl
/-- Evaluation $P_x(S) = \lambda(\{u \in [0, 1] \mid M(x, u) \in S\})$ on measurable $S$. -/
@[simp] theorem DataReleaseMechanism.law_apply (M : DataReleaseMechanism X T) (x : X) {S : Set T}
    (hS : MeasurableSet S) : M.law x S = (volume : Measure unitInterval) {u | M x u ∈ S} := by
  exact Measure.map_apply (M.measurable x) hS
/-- Real-valued evaluation of $P_x(S)$ on measurable $S$. -/
theorem DataReleaseMechanism.law_real_apply (M : DataReleaseMechanism X T) (x : X) {S : Set T}
    (hS : MeasurableSet S) :
    (M.law x).real S = (volume : Measure unitInterval).real {u | M x u ∈ S} := by
  simp [Measure.real, M.law_apply x hS]

/-- Bridge expressing $P_x(S)$ directly via ambient Lebesgue measure on `Set.Icc (0 : ℝ) 1`. -/
theorem DataReleaseMechanism.law_eq_volume_Icc (M : DataReleaseMechanism X T) (x : X) {S : Set T}
    (hS : MeasurableSet S) :
    M.law x S =
      (volume : Measure ℝ) {r : ℝ | ∃ hr : r ∈ Set.Icc (0 : ℝ) 1, M x ⟨r, hr⟩ ∈ S} := by
  rw [M.law_apply x hS, unitInterval.volume_apply]
  congr 1; ext r; simp only [Set.mem_image, Set.mem_ofPred]
  exact ⟨fun ⟨⟨r, hr⟩, hMr, heq⟩ ↦ heq ▸ ⟨hr, hMr⟩, fun ⟨hr, hMr⟩ ↦ ⟨⟨r, hr⟩, hMr, rfl⟩⟩

/-- For every dataset $x$, the output distribution `M.law x` is a probability measure. -/
instance DataReleaseMechanism.instIsProbabilityMeasureLaw (M : DataReleaseMechanism X T) (x : X) :
    IsProbabilityMeasure (M.law x) := by
  rw [DataReleaseMechanism.law_def]
  exact (Measure.isProbabilityMeasure_map_iff (M.measurable x).aemeasurable).mpr inferInstance

end MechanismAPI

/-! ## 4. Approximate, Pure, and Probabilistic Differential Privacy -/

section DPDefs

variable {X T : Type*} [MeasurableSpace T]

/-- $(\varepsilon, \delta)$-approximate differential privacy on data universe `G`:
$\varepsilon, \delta \ge 0$ and $P_x(S) \le e^\varepsilon P_{x'}(S) + \delta$ for all $d(x,x')=1$
and measurable $S \subseteq T$. -/
def IsApproxDPMechanism (G : SimpleGraph X) (M : DataReleaseMechanism X T) (ε δ : ℝ) : Prop :=
  0 ≤ ε ∧ 0 ≤ δ ∧ ∀ x x' : X, dataUniverseDist G x x' = 1 →
    ∀ S : Set T, MeasurableSet S → (M.law x).real S ≤ Real.exp ε * (M.law x').real S + δ
/-- Unfolding equality for `IsApproxDPMechanism`. -/
theorem isApproxDPMechanism_def (G : SimpleGraph X) (M : DataReleaseMechanism X T) (ε δ : ℝ) :
    IsApproxDPMechanism G M ε δ =
      (0 ≤ ε ∧ 0 ≤ δ ∧ ∀ x x' : X, dataUniverseDist G x x' = 1 →
        ∀ S : Set T, MeasurableSet S →
          (M.law x).real S ≤ Real.exp ε * (M.law x').real S + δ) := by rfl
/-- Logical characterization of `IsApproxDPMechanism`. -/
@[simp] theorem isApproxDPMechanism_iff (G : SimpleGraph X) (M : DataReleaseMechanism X T)
    (ε δ : ℝ) :
    IsApproxDPMechanism G M ε δ ↔
      0 ≤ ε ∧ 0 ≤ δ ∧ ∀ x x' : X, dataUniverseDist G x x' = 1 →
        ∀ S : Set T, MeasurableSet S →
          (M.law x).real S ≤ Real.exp ε * (M.law x').real S + δ := by rfl
/-- Graph-adjacency characterization of `IsApproxDPMechanism`. -/
theorem isApproxDPMechanism_iff_adj (G : SimpleGraph X) (M : DataReleaseMechanism X T) (ε δ : ℝ) :
    IsApproxDPMechanism G M ε δ ↔
      0 ≤ ε ∧ 0 ≤ δ ∧ ∀ x x' : X, G.Adj x x' →
        ∀ S : Set T, MeasurableSet S →
          (M.law x).real S ≤ Real.exp ε * (M.law x').real S + δ := by
  simp only [isApproxDPMechanism_iff, dataUniverseDist_eq_one_iff_adj]

/-- Bridge between `IsApproxDPMechanism` and `InformationTheory.IsApproxIndistinguishable` on
adjacent dataset laws. -/
theorem isApproxDPMechanism_iff_isApproxIndistinguishable (G : SimpleGraph X)
    (M : DataReleaseMechanism X T) (ε δ : ℝ) :
    IsApproxDPMechanism G M ε δ ↔
      0 ≤ ε ∧ 0 ≤ δ ∧ ∀ x x' : X, G.Adj x x' →
        InformationTheory.IsApproxIndistinguishable ε δ (M.law x) (M.law x') := by
  rw [isApproxDPMechanism_iff_adj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x x' hadj ↦ ?_, fun h x x' hadj S hS ↦ ?_⟩
  · rw [InformationTheory.isApproxIndistinguishable_iff_forall]
    exact fun S hS ↦ (InformationTheory.approxIndistinguishableReal_iff _ _ _ _).mpr
      ⟨h x x' hadj S hS, h x' x hadj.symm S hS⟩
  · exact ((h x x' hadj).approxIndistinguishableReal hS).le_exp_mul_add_left

/-- Pure $\varepsilon$-differential privacy is $(\varepsilon, 0)$-approximate DP. -/
def IsPureDPMechanism (G : SimpleGraph X) (M : DataReleaseMechanism X T) (ε : ℝ) : Prop :=
  IsApproxDPMechanism G M ε 0
/-- Unfolding equality for `IsPureDPMechanism`. -/
theorem isPureDPMechanism_def (G : SimpleGraph X) (M : DataReleaseMechanism X T) (ε : ℝ) :
    IsPureDPMechanism G M ε = IsApproxDPMechanism G M ε 0 := by rfl
/-- Logical characterization of `IsPureDPMechanism`. -/
@[simp] theorem isPureDPMechanism_iff (G : SimpleGraph X) (M : DataReleaseMechanism X T) (ε : ℝ) :
    IsPureDPMechanism G M ε ↔ IsApproxDPMechanism G M ε 0 := by rfl

/-- Two-sided multiplicative bound $e^{-\varepsilon} P_{x'}(S) \le P_x(S) \le e^\varepsilon
P_{x'}(S)$ for pure $\varepsilon$-DP mechanisms on neighbouring datasets. -/
theorem IsPureDPMechanism.exp_neg_mul_le_and_le_exp_mul {G : SimpleGraph X}
    {M : DataReleaseMechanism X T} {ε : ℝ} (h : IsPureDPMechanism G M ε) {x x' : X}
    (hd : dataUniverseDist G x x' = 1) {S : Set T} (hS : MeasurableSet S) :
    Real.exp (-ε) * (M.law x').real S ≤ (M.law x).real S ∧
      (M.law x).real S ≤ Real.exp ε * (M.law x').real S := by
  rw [isPureDPMechanism_iff, isApproxDPMechanism_iff] at h
  rcases h with ⟨_, _, hdp⟩
  have h1 : (M.law x).real S ≤ Real.exp ε * (M.law x').real S := by simpa using hdp x x' hd S hS
  have hd' : dataUniverseDist G x' x = 1 := by rwa [dataUniverseDist_comm]
  have h2 : (M.law x').real S ≤ Real.exp ε * (M.law x).real S := by simpa using hdp x' x hd' S hS
  refine ⟨?_, h1⟩
  calc Real.exp (-ε) * (M.law x').real S
      ≤ Real.exp (-ε) * (Real.exp ε * (M.law x).real S) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
    _ = (Real.exp (-ε) * Real.exp ε) * (M.law x).real S := by ring
    _ = (M.law x).real S := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- $(\varepsilon, \delta)$-probabilistic differential privacy on data universe `G`:
$\varepsilon, \delta \ge 0$ and for every $d(x, x') = 1$ there exists an $\varepsilon$-bad region
$B$ with $P_x(B) \le \delta$. -/
def IsProbDPMechanism (G : SimpleGraph X) (M : DataReleaseMechanism X T) (ε δ : ℝ) : Prop :=
  0 ≤ ε ∧ 0 ≤ δ ∧ ∀ x x' : X, dataUniverseDist G x x' = 1 →
    ∃ B : Set T, InformationTheory.IsProbabilisticBadRegion ε (M.law x) (M.law x') B ∧
      (M.law x).real B ≤ δ
/-- Unfolding equality for `IsProbDPMechanism`. -/
theorem isProbDPMechanism_def (G : SimpleGraph X) (M : DataReleaseMechanism X T) (ε δ : ℝ) :
    IsProbDPMechanism G M ε δ =
      (0 ≤ ε ∧ 0 ≤ δ ∧ ∀ x x' : X, dataUniverseDist G x x' = 1 →
        ∃ B : Set T, InformationTheory.IsProbabilisticBadRegion ε (M.law x) (M.law x') B ∧
          (M.law x).real B ≤ δ) := by rfl
/-- Logical characterization of `IsProbDPMechanism`. -/
@[simp] theorem isProbDPMechanism_iff (G : SimpleGraph X) (M : DataReleaseMechanism X T)
    (ε δ : ℝ) :
    IsProbDPMechanism G M ε δ ↔
      0 ≤ ε ∧ 0 ≤ δ ∧ ∀ x x' : X, dataUniverseDist G x x' = 1 →
        ∃ B : Set T, InformationTheory.IsProbabilisticBadRegion ε (M.law x) (M.law x') B ∧
          (M.law x).real B ≤ δ := by rfl

/-- Explicit bad-region characterization of `IsProbDPMechanism` in terms of $S \setminus B$. -/
theorem isProbDPMechanism_iff_explicit (G : SimpleGraph X) (M : DataReleaseMechanism X T)
    (ε δ : ℝ) :
    IsProbDPMechanism G M ε δ ↔
      0 ≤ ε ∧ 0 ≤ δ ∧ ∀ x x' : X, dataUniverseDist G x x' = 1 →
        ∃ B : Set T, MeasurableSet B ∧ (M.law x).real B ≤ δ ∧
          ∀ S : Set T, MeasurableSet S →
            Real.exp (-ε) * (M.law x').real (S \ B) ≤ (M.law x).real (S \ B) ∧
              (M.law x).real (S \ B) ≤ Real.exp ε * (M.law x').real (S \ B) := by
  rw [isProbDPMechanism_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x x' ↦
    imp_congr_right fun _ ↦ exists_congr fun B ↦ ?_
  rw [InformationTheory.isProbabilisticBadRegion_iff]; tauto

/-- Bridge between `IsProbDPMechanism` and `InformationTheory.IsProbIndistinguishable` on
adjacent dataset laws. -/
theorem isProbDPMechanism_iff_isProbIndistinguishable (G : SimpleGraph X)
    (M : DataReleaseMechanism X T) (ε δ : ℝ) :
    IsProbDPMechanism G M ε δ ↔
      0 ≤ ε ∧ 0 ≤ δ ∧ ∀ x x' : X, G.Adj x x' →
        InformationTheory.IsProbIndistinguishable ε δ (M.law x) (M.law x') := by
  simp only [isProbDPMechanism_iff, dataUniverseDist_eq_one_iff_adj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x x' hadj ↦ ?_, fun h x x' hadj ↦ ?_⟩
  · rw [InformationTheory.isProbIndistinguishable_iff,
      InformationTheory.isOneSidedProbIndistinguishable_iff_exists,
      InformationTheory.isOneSidedProbIndistinguishable_iff_exists]
    exact ⟨h x x' hadj, h x' x hadj.symm⟩
  · rw [← InformationTheory.isOneSidedProbIndistinguishable_iff_exists]
    exact (h x x' hadj).oneSided_left

end DPDefs

/-! ## 5. Concrete Standard Normal Seed, Gaussian Mechanism, and $\ell_2$-Sensitivity -/

private theorem exists_measurePreserving_stdNormalSeed (q : ℕ) :
    ∃ g : unitInterval → EuclideanSpace ℝ (Fin q),
      MeasurePreserving g volume (stdGaussian (EuclideanSpace ℝ (Fin q))) :=
  (stdGaussian (EuclideanSpace ℝ (Fin q))).exists_measurePreserving_from_unitInterval

/-- Concrete parameter-free measurable map $\Phi^{-1} : [0, 1] \to \mathbb{R}^q$ transporting
Lebesgue measure on `unitInterval` to `stdGaussian (EuclideanSpace ℝ (Fin q))`. -/
noncomputable def stdNormalSeed (q : ℕ) : unitInterval → EuclideanSpace ℝ (Fin q) :=
  (exists_measurePreserving_stdNormalSeed q).choose
/-- `stdNormalSeed q` is measure-preserving from `volume` on `unitInterval` to `stdGaussian`. -/
theorem measurePreserving_stdNormalSeed (q : ℕ) :
    MeasurePreserving (stdNormalSeed q) volume (stdGaussian (EuclideanSpace ℝ (Fin q))) := by
  exact (exists_measurePreserving_stdNormalSeed q).choose_spec
/-- `stdNormalSeed q` is measurable. -/
theorem measurable_stdNormalSeed (q : ℕ) : Measurable (stdNormalSeed q) := by
  exact (measurePreserving_stdNormalSeed q).measurable
/-- Pushforward of `volume` on `unitInterval` by `stdNormalSeed q` equals `stdGaussian`. -/
theorem map_stdNormalSeed (q : ℕ) :
    (volume : Measure unitInterval).map (stdNormalSeed q) =
      stdGaussian (EuclideanSpace ℝ (Fin q)) := by
  exact (measurePreserving_stdNormalSeed q).map_eq

section GaussianMech

variable {X : Type*} {q : ℕ}

/-- Classical Gaussian mechanism $M(x, u) = f(x) + \sigma \Phi^{-1}(u)$ on $\mathbb{R}^q$. -/
noncomputable def gaussianMechanism (f : X → EuclideanSpace ℝ (Fin q)) (σ : ℝ) :
    DataReleaseMechanism X (EuclideanSpace ℝ (Fin q)) where
  toFun x u := f x + σ • stdNormalSeed q u
  measurable_apply _ := measurable_const.add ((measurable_stdNormalSeed q).const_smul σ)
/-- Unfolding formula for `gaussianMechanism`. -/
theorem gaussianMechanism_def (f : X → EuclideanSpace ℝ (Fin q)) (σ : ℝ) :
    (gaussianMechanism f σ : X → unitInterval → EuclideanSpace ℝ (Fin q)) =
      fun x u ↦ f x + σ • stdNormalSeed q u := by rfl
/-- Pointwise evaluation of `gaussianMechanism`. -/
@[simp] theorem gaussianMechanism_apply (f : X → EuclideanSpace ℝ (Fin q)) (σ : ℝ) (x : X)
    (u : unitInterval) : gaussianMechanism f σ x u = f x + σ • stdNormalSeed q u := by rfl

/-- Output law of `gaussianMechanism f σ` at $x$ is $\mathcal{N}_q(f(x), \sigma^2 I_q)$. -/
theorem law_gaussianMechanism (f : X → EuclideanSpace ℝ (Fin q)) (σ : ℝ) (x : X) :
    (gaussianMechanism f σ).law x =
      multivariateGaussian (f x) ((σ ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
  have hmap : (gaussianMechanism f σ).law x =
      ((stdGaussian (EuclideanSpace ℝ (Fin q))).map (σ • ·)).map (f x + ·) := by
    have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin q) ↦ f x + z) :=
      measurable_const.add measurable_id
    have hm2 : Measurable (fun z : EuclideanSpace ℝ (Fin q) ↦ σ • z) :=
      measurable_id.const_smul σ
    rw [DataReleaseMechanism.law_def, ← map_stdNormalSeed q,
      Measure.map_map hm1 hm2, Measure.map_map (hm1.comp hm2) (measurable_stdNormalSeed q)]
    rfl
  have hpsd : ((σ ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have _ :
      IsFiniteMeasure (((stdGaussian (EuclideanSpace ℝ (Fin q))).map (σ • ·)).map (f x + ·)) :=
    hmap ▸ inferInstance
  rw [hmap]
  apply Measure.ext_of_charFun; ext t
  rw [charFun_map_const_add, charFun_map_smul, charFun_stdGaussian,
    charFun_multivariateGaussian hpsd, ← Complex.exp_add, real_inner_comm]
  congr 1
  have hnorm : ‖σ • t‖ ^ 2 = σ ^ 2 * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hdot : t.ofLp ⬝ᵥ (((σ ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ t.ofLp) =
      σ ^ 2 * ‖t‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [← Complex.ofReal_pow, hnorm, hdot]; push_cast; ring

/-- $\ell_2$-sensitivity $\Delta_2 f = \sup_{d(x, x') = 1} \|f(x) - f(x')\|_2$ of $f$ with respect
to `G`. -/
noncomputable def l2Sensitivity (G : SimpleGraph X) (f : X → EuclideanSpace ℝ (Fin q)) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ | ∃ x x' : X, G.Adj x x' ∧ r = ‖f x - f x'‖})
/-- Unfolding formula for `l2Sensitivity`. -/
theorem l2Sensitivity_def (G : SimpleGraph X) (f : X → EuclideanSpace ℝ (Fin q)) :
    l2Sensitivity G f =
      sSup (insert (0 : ℝ) {r : ℝ | ∃ x x' : X, G.Adj x x' ∧ r = ‖f x - f x'‖}) := by rfl
/-- `l2Sensitivity G f` is always non-negative. -/
theorem l2Sensitivity_nonneg (G : SimpleGraph X) (f : X → EuclideanSpace ℝ (Fin q)) :
    0 ≤ l2Sensitivity G f := by
  rw [l2Sensitivity_def]
  by_cases hbdd : BddAbove (insert (0 : ℝ) {r : ℝ | ∃ x x' : X, G.Adj x x' ∧ r = ‖f x - f x'‖})
  · exact le_csSup hbdd (Set.mem_insert 0 _)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- For adjacent $x, x'$, $\|f(x) - f(x')\|_2 \le \Delta_2 f$ when adjacent differences are
bounded above. -/
theorem norm_sub_le_l2Sensitivity {G : SimpleGraph X} {f : X → EuclideanSpace ℝ (Fin q)}
    (hbdd : BddAbove {r : ℝ | ∃ x x' : X, G.Adj x x' ∧ r = ‖f x - f x'‖})
    {x x' : X} (hadj : G.Adj x x') : ‖f x - f x'‖ ≤ l2Sensitivity G f := by
  rw [l2Sensitivity_def]
  exact le_csSup (hbdd.insert 0) (Set.mem_insert_of_mem 0 ⟨x, x', hadj, rfl⟩)

/-- Boundedness of `Set.range f` implies boundedness above of adjacent query differences. -/
theorem bddAbove_l2Sensitivity_of_isBounded (G : SimpleGraph X)
    {f : X → EuclideanSpace ℝ (Fin q)} (hf : Bornology.IsBounded (Set.range f)) :
    BddAbove {r : ℝ | ∃ x x' : X, G.Adj x x' ∧ r = ‖f x - f x'‖} := by
  rcases Metric.isBounded_iff.mp hf with ⟨C, hC⟩
  refine ⟨C, ?_⟩; rintro r ⟨x, x', _, rfl⟩
  exact dist_eq_norm (f x) (f x') ▸ hC (Set.mem_range_self x) (Set.mem_range_self x')

/-- When `G` has at least one edge, `l2Sensitivity G f` equals the raw supremum over
$d(x, x') = 1$. -/
theorem l2Sensitivity_eq_sSup_of_adj (G : SimpleGraph X) (f : X → EuclideanSpace ℝ (Fin q))
    (hne : ∃ x x' : X, G.Adj x x') :
    l2Sensitivity G f =
      sSup {r : ℝ | ∃ x x' : X, dataUniverseDist G x x' = 1 ∧ r = ‖f x - f x'‖} := by
  have hset : {r : ℝ | ∃ x x' : X, dataUniverseDist G x x' = 1 ∧ r = ‖f x - f x'‖} =
      {r : ℝ | ∃ x x' : X, G.Adj x x' ∧ r = ‖f x - f x'‖} := by
    ext r; simp only [Set.mem_ofPred, dataUniverseDist_eq_one_iff_adj]
  rw [l2Sensitivity_def, hset]
  let A := {r : ℝ | ∃ x x' : X, G.Adj x x' ∧ r = ‖f x - f x'‖}
  rcases hne with ⟨x₀, x₀', h0⟩
  have hmem : ‖f x₀ - f x₀'‖ ∈ A := ⟨x₀, x₀', h0, rfl⟩
  by_cases hbdd : BddAbove A
  · refine le_antisymm (csSup_le (Set.insert_nonempty 0 A) ?_)
      (csSup_le_csSup (hbdd.insert 0) ⟨‖f x₀ - f x₀'‖, hmem⟩ (Set.subset_insert 0 A))
    rintro r (rfl | hr)
    · exact (norm_nonneg _).trans (le_csSup hbdd hmem)
    · exact le_csSup hbdd hr
  · have hbdd' : ¬ BddAbove (insert (0 : ℝ) A) := fun h ↦ hbdd (h.mono (Set.subset_insert 0 A))
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd']

end GaussianMech

/-! ## 6. Bayesian Inclusion-Belief Carriers and Finite-Population Mixture Expansion -/

section MechDensity

variable {X T : Type*} [MeasurableSpace T]

/-- Radon–Nikodym density $p_x(t) = \frac{dP_x}{d\nu}(t)$ of `M.law x` against $\nu$. -/
noncomputable def mechDensity (M : DataReleaseMechanism X T) (ν : Measure T) (x : X) (t : T) :
    ℝ := ((M.law x).rnDeriv ν t).toReal
/-- Unfolding formula for `mechDensity`. -/
theorem mechDensity_def (M : DataReleaseMechanism X T) (ν : Measure T) (x : X) (t : T) :
    mechDensity M ν x t = ((M.law x).rnDeriv ν t).toReal := by rfl
/-- Non-negativity of the mechanism density $p_x(t) \ge 0$. -/
theorem mechDensity_nonneg (M : DataReleaseMechanism X T) (ν : Measure T) (x : X) (t : T) :
    0 ≤ mechDensity M ν x t := by exact ENNReal.toReal_nonneg
/-- Measurability of $t \mapsto p_x(t)$ for each dataset $x$. -/
theorem measurable_mechDensity (M : DataReleaseMechanism X T) (ν : Measure T) (x : X) :
    Measurable (mechDensity M ν x) := by exact ((M.law x).measurable_rnDeriv ν).ennreal_toReal
/-- Integrating `mechDensity` over $S \subseteq T$ recovers $(P_x)(S)$ when $P_x \ll \nu$. -/
theorem setIntegral_mechDensity (M : DataReleaseMechanism X T) (ν : Measure T) [SigmaFinite ν]
    (x : X) (habs : M.law x ≪ ν) (S : Set T) :
    ∫ t in S, mechDensity M ν x t ∂ν = (M.law x).real S := by
  exact Measure.setIntegral_toReal_rnDeriv habs S

end MechDensity

/-- Inclusion event $I_i = \{\omega \in \Omega \mid i \in X(\omega)\}$. -/
def inclusionEvent {Ω : Type*} {n m : ℕ} (X : Ω → PopulationDataset n m) (i : Fin n) : Set Ω :=
  {ω : Ω | i ∈ (X ω).1}
/-- Unfolding formula for `inclusionEvent`. -/
theorem inclusionEvent_def {Ω : Type*} {n m : ℕ} (X : Ω → PopulationDataset n m) (i : Fin n) :
    inclusionEvent X i = {ω : Ω | i ∈ (X ω).1} := by rfl
/-- Membership characterization for `inclusionEvent`. -/
@[simp] theorem mem_inclusionEvent {Ω : Type*} {n m : ℕ} (X : Ω → PopulationDataset n m)
    (i : Fin n) (ω : Ω) : ω ∈ inclusionEvent X i ↔ i ∈ (X ω).1 := by rfl
/-- Measurability of `inclusionEvent X i` for measurable `X`. -/
theorem measurableSet_inclusionEvent {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (i : Fin n) :
    MeasurableSet (inclusionEvent X i) := by
  exact hX (MeasurableSet.of_discrete (s := {x : PopulationDataset n m | i ∈ x.1}))

/-- All-but-one auxiliary event
$\mathcal{A} = \{\omega \in \Omega \mid x^- \subseteq X(\omega)\}$. -/
def auxEvent {Ω : Type*} {n m : ℕ} (X : Ω → PopulationDataset n m) (xminus : Finset (Fin n)) :
    Set Ω := {ω : Ω | xminus ⊆ (X ω).1}
/-- Unfolding formula for `auxEvent`. -/
theorem auxEvent_def {Ω : Type*} {n m : ℕ} (X : Ω → PopulationDataset n m)
    (xminus : Finset (Fin n)) : auxEvent X xminus = {ω : Ω | xminus ⊆ (X ω).1} := by rfl
/-- Membership characterization for `auxEvent`. -/
@[simp] theorem mem_auxEvent {Ω : Type*} {n m : ℕ} (X : Ω → PopulationDataset n m)
    (xminus : Finset (Fin n)) (ω : Ω) : ω ∈ auxEvent X xminus ↔ xminus ⊆ (X ω).1 := by rfl
/-- Measurability of `auxEvent X xminus` for measurable `X`. -/
theorem measurableSet_auxEvent {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (xminus : Finset (Fin n)) :
    MeasurableSet (auxEvent X xminus) := by
  exact hX (MeasurableSet.of_discrete (s := {x : PopulationDataset n m | xminus ⊆ x.1}))

/-- Prior conditional inclusion probability $\mathbb{P}(I_i \mid \mathcal{A}) =
\mathbb{P}(I_i \cap \mathcal{A}) / \mathbb{P}(\mathcal{A})$. -/
noncomputable def priorInclusionProb {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} (P : Measure Ω)
    (X : Ω → PopulationDataset n m) (i : Fin n) (xminus : Finset (Fin n)) : ℝ :=
  P.real (inclusionEvent X i ∩ auxEvent X xminus) / P.real (auxEvent X xminus)
/-- Unfolding formula for `priorInclusionProb`. -/
theorem priorInclusionProb_def {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} (P : Measure Ω)
    (X : Ω → PopulationDataset n m) (i : Fin n) (xminus : Finset (Fin n)) :
    priorInclusionProb P X i xminus =
      P.real (inclusionEvent X i ∩ auxEvent X xminus) / P.real (auxEvent X xminus) := by rfl

section InclusionBelief

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {T : Type*} [MeasurableSpace T]

/-- Intensity measure $P_{M, X}(t, I) = \int_I p_{X(\omega)}(t)\, d\mathbb{P}(\omega)$. -/
noncomputable def intensityMeasure (P : Measure Ω) (X : Ω → PopulationDataset n m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T) (I : Set Ω) :
    ℝ := ∫ ω in I, mechDensity M ν (X ω) t ∂P
/-- Unfolding formula for `intensityMeasure`. -/
theorem intensityMeasure_def (P : Measure Ω) (X : Ω → PopulationDataset n m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T) (I : Set Ω) :
    intensityMeasure P X M ν t I = ∫ ω in I, mechDensity M ν (X ω) t ∂P := by rfl
/-- Non-negativity of `intensityMeasure`. -/
theorem intensityMeasure_nonneg (P : Measure Ω) (X : Ω → PopulationDataset n m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T) (I : Set Ω) :
    0 ≤ intensityMeasure P X M ν t I := by
  exact integral_nonneg fun ω ↦ mechDensity_nonneg M ν (X ω) t

omit [MeasurableSpace Ω] in
private theorem mechDensity_comp_eq_sum_indicator (X : Ω → PopulationDataset n m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T) (ω : Ω) :
    mechDensity M ν (X ω) t =
      ∑ x : PopulationDataset n m, (X ⁻¹' {x}).indicator (fun _ ↦ mechDensity M ν x t) ω := by
  classical
  rw [Finset.sum_eq_single (X ω)]
  · simp [Set.indicator_of_mem]
  · exact fun x _ hx ↦ Set.indicator_of_notMem
      (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hx.symm) _
  · exact fun hnot ↦ absurd (Finset.mem_univ (X ω)) hnot

/-- Integrability of $\omega \mapsto p_{X(\omega)}(t)$ on any finite measure space
$(\Omega, \mathbb{P})$. -/
theorem integrable_mechDensity_comp (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T) :
    Integrable (fun ω ↦ mechDensity M ν (X ω) t) P := by
  rw [funext (mechDensity_comp_eq_sum_indicator X M ν t)]
  exact integrable_finsetSum Finset.univ fun x _ ↦
    (integrable_const (mechDensity M ν x t)).indicator (hX (measurableSet_singleton x))
/-- Integrability of $\omega \mapsto p_{X(\omega)}(t)$ on any subset $I \subseteq \Omega$ under a
finite measure $\mathbb{P}$. -/
theorem integrableOn_mechDensity_comp (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T) (I : Set Ω) :
    IntegrableOn (fun ω ↦ mechDensity M ν (X ω) t) I P := by
  exact (integrable_mechDensity_comp P hX M ν t).integrableOn

/-- Finite-sum expansion
$P_{M, X}(t, I) = \sum_{x \in 2^P|_m} p_x(t)\, \mathbb{P}(I \cap \{X = x\})$. -/
theorem intensityMeasure_eq_sum (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T) (I : Set Ω) :
    intensityMeasure P X M ν t I =
      ∑ x : PopulationDataset n m, mechDensity M ν x t * P.real (I ∩ X ⁻¹' {x}) := by
  rw [intensityMeasure_def, funext (mechDensity_comp_eq_sum_indicator X M ν t),
    integral_finsetSum Finset.univ fun x _ ↦
      (integrable_const (mechDensity M ν x t)).indicator (hX (measurableSet_singleton x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : MeasurableSet (X ⁻¹' {x}) := hX (measurableSet_singleton x)
  rw [integral_indicator hx, setIntegral_const, smul_eq_mul, mul_comm]
  congr 1; simp [Measure.real, Measure.restrict_apply hx, Set.inter_comm]

/-- Conditional density $P_{M \mid X}(t \mid I) = P_{M, X}(t, I) / \mathbb{P}(I)$. -/
noncomputable def condMechDensity (P : Measure Ω) (X : Ω → PopulationDataset n m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T) (I : Set Ω) :
    ℝ := intensityMeasure P X M ν t I / P.real I
/-- Unfolding formula for `condMechDensity`. -/
theorem condMechDensity_def (P : Measure Ω) (X : Ω → PopulationDataset n m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T) (I : Set Ω) :
    condMechDensity P X M ν t I = intensityMeasure P X M ν t I / P.real I := by rfl

/-- Posterior belief $P_{X \mid M}(I \mid t, \mathcal{A}) =
P_{M, X}(t, I \cap \mathcal{A}) / P_{M, X}(t, \mathcal{A})$. -/
noncomputable def posteriorMeasure (P : Measure Ω) (X : Ω → PopulationDataset n m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T)
    (I : Set Ω) (t : T) (A : Set Ω) : ℝ :=
  intensityMeasure P X M ν t (I ∩ A) / intensityMeasure P X M ν t A
/-- Unfolding formula for `posteriorMeasure`. -/
theorem posteriorMeasure_def (P : Measure Ω) (X : Ω → PopulationDataset n m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T)
    (I : Set Ω) (t : T) (A : Set Ω) :
    posteriorMeasure P X M ν I t A =
      intensityMeasure P X M ν t (I ∩ A) / intensityMeasure P X M ν t A := by rfl

/-- Posterior-to-prior inclusion-belief ratio
$\mathscr{R}(t) = P_{X \mid M}(I_i \mid t, \mathcal{A}) / \mathbb{P}(I_i \mid \mathcal{A})$. -/
noncomputable def posteriorToPriorRatio (P : Measure Ω) (X : Ω → PopulationDataset n m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T)
    (i : Fin n) (xminus : Finset (Fin n)) (t : T) : ℝ :=
  posteriorMeasure P X M ν (inclusionEvent X i) t (auxEvent X xminus) /
    priorInclusionProb P X i xminus
/-- Unfolding formula for `posteriorToPriorRatio`. -/
theorem posteriorToPriorRatio_def (P : Measure Ω) (X : Ω → PopulationDataset n m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T)
    (i : Fin n) (xminus : Finset (Fin n)) (t : T) :
    posteriorToPriorRatio P X M ν i xminus t =
      posteriorMeasure P X M ν (inclusionEvent X i) t (auxEvent X xminus) /
        priorInclusionProb P X i xminus := by rfl

end InclusionBelief

end Papers.arxiv_2608_30473

end
