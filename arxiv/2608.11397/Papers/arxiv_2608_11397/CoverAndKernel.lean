module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Rick Manzanares, Jay-Anne Bulauan, "A
   Probabilistic Interpretation of the Ball Mapper Graph", arXiv:2608.11397 (v1),
   https://arxiv.org/abs/2608.11397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Ball Mapper: Metric Cover Structure and Subordinate Assignments

Formalizes the metric cover structure and pointwise probabilistic assignment rules of
Probabilistic Ball Mapper from Sections 2.1 and 2.2 of Manzanares and Bulauan, *A Probabilistic
Interpretation of the Ball Mapper Graph* (`arXiv:2608.11397v1`).

## Main declarations

- **Metric cover, nerve, and Ball Mapper graph** (Section 2.1):
  `IsEpsilonNet`, `exists_isEpsilonNet`, `IsCover`, `coverBall`, `IsLandmarkFamily`,
  `exists_isLandmarkFamily`, `ballMapperNerve`, `ballMapperGraph`, `ballMapperCoverNerve`,
  `ballMapperCoverGraph`, `ballMapperGraphIso`.
- **Finite probability measures and canonical bridges** (Section 2.2):
  `FinProbMeasure`, `FinProbMeasure.ofWeights`, `FinProbMeasure.support`, `FinProbMeasure.map`,
  `FinProbMeasure.toPMF`, `FinProbMeasure.ofPMF`, `finProbMeasureEquivPMF`,
  `FinProbMeasure.toStdSimplex`, `FinProbMeasure.ofStdSimplex`, `finProbMeasureEquivStdSimplex`,
  `FinProbMeasure.toMeasure`, `instIsProbabilityMeasureToMeasure`.
- **Active index sets, subordination, and score normalization** (Section 2.2):
  `activeIndexSet`, `IsSubordinate`, `scoreNormalizer`, `scoreNormalizedKernel`,
  `isSubordinate_scoreNormalizedKernel`, `subordinateScoreKernel`.
- **Specific assignment rules** (Section 2.2):
  `uniformKernel`, `uniformKernelOfLandmark`, `isSubordinate_uniformKernel`, `prescribedKernel`,
  `isSubordinate_prescribedKernel`, `exists_prescribedKernel_of_isSubordinate`, `radialKernel`,
  `isSubordinate_radialKernel`, `gaussianProfile`, `gaussianKernel`, `gaussianBandwidthKernel`,
  `constOneProfile`, `constOneKernel`, `constOneKernel_eq_uniformKernel`, `invDistProfile`,
  `invDistKernel`, `priorRadialKernel`, `isSubordinate_priorRadialKernel`.
- **Membership vectors, matrices, and concrete witnesses** (Section 2.2):
  `membershipVec`, `membershipSimplex`, `membershipMatrix`, `orderedMembershipMatrix`,
  `ballCoverEquiv`, `toCoverBallKernel`, `SampleSpace`, `sampleLandmarks`,
  `isLandmarkFamily_sample`, `ballMapperGraph_sample_adj`, `sampleUniformMatrix_entries`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2608.11397v1`):
- Section 2.1: $\varepsilon$-nets (`IsEpsilonNet`, `exists_isEpsilonNet`), landmark families
  (`IsLandmarkFamily`, `exists_isLandmarkFamily`), covering balls $C_i = B(c_i, \varepsilon)$
  (`coverBall`, `IsCover`), Čech nerve (`ballMapperNerve`, `ballMapperCoverNerve`), and
  $1$-skeleton Ball Mapper graph (`ballMapperGraph`, `ballMapperCoverGraph`, `ballMapperGraphIso`).
- Section 2.2: finite probability measures (`FinProbMeasure`) and canonical equivalences with
  $\mathrm{PMF}$, $\Delta^{K-1}$, and `MeasureTheory.Measure`; active index sets $I_x$
  (`activeIndexSet`); subordination (`IsSubordinate`, `isSubordinate_iff_support_subset`); score
  normalization (`scoreNormalizedKernel`, `subordinateScoreKernel`); uniform (`uniformKernel`),
  prescribed (`prescribedKernel`), radial-basis (`radialKernel`, `gaussianKernel`,
  `gaussianBandwidthKernel`, `constOneKernel`, `invDistKernel`), and prior-weighted
  (`priorRadialKernel`) rules; membership vectors (`membershipVec`, `membershipSimplex`) and
  row-stochastic membership matrices (`membershipMatrix`, `orderedMembershipMatrix`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_11397

/-! ### 1. Metric Structure: Epsilon-Nets, Covers, Nerve, and Ball Mapper Graph -/

section MetricStructure

variable {X ι : Type*}

/-- A subset $N \subseteq X$ is an $\varepsilon$-net if every point of $X$ lies within distance
$< \varepsilon$ of $N$ and distinct points of $N$ are $\varepsilon$-separated. -/
def IsEpsilonNet [PseudoMetricSpace X] (ε : ℝ) (N : Set X) : Prop :=
  (∀ x : X, ∃ n ∈ N, dist x n < ε) ∧ ∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≠ n₂ → ε ≤ dist n₁ n₂
/-- Unfolding formula for `IsEpsilonNet`. -/
lemma isEpsilonNet_def [PseudoMetricSpace X] (ε : ℝ) (N : Set X) :
    IsEpsilonNet ε N =
      ((∀ x : X, ∃ n ∈ N, dist x n < ε) ∧ ∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≠ n₂ → ε ≤ dist n₁ n₂) := rfl
/-- Characterization of `IsEpsilonNet`. -/
@[simp, grind =]
lemma isEpsilonNet_iff [PseudoMetricSpace X] {ε : ℝ} {N : Set X} :
    IsEpsilonNet ε N ↔
      (∀ x : X, ∃ n ∈ N, dist x n < ε) ∧ ∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≠ n₂ → ε ≤ dist n₁ n₂ :=
  Iff.rfl

/-- Every point of $X$ lies within distance $< \varepsilon$ of an $\varepsilon$-net. -/
lemma IsEpsilonNet.exists_dist_lt [PseudoMetricSpace X] {ε : ℝ} {N : Set X}
    (hN : IsEpsilonNet ε N) (x : X) : ∃ n ∈ N, dist x n < ε := hN.1 x

/-- Distinct landmarks in an $\varepsilon$-net have distance at least $\varepsilon$. -/
lemma IsEpsilonNet.le_dist [PseudoMetricSpace X] {ε : ℝ} {N : Set X} {n₁ n₂ : X}
    (hN : IsEpsilonNet ε N) (hn₁ : n₁ ∈ N) (hn₂ : n₂ ∈ N) (hne : n₁ ≠ n₂) :
    ε ≤ dist n₁ n₂ := hN.2 n₁ hn₁ n₂ hn₂ hne

/-- An $\varepsilon$-net in a nonempty pseudometric space is nonempty. -/
lemma IsEpsilonNet.nonempty [PseudoMetricSpace X] [Nonempty X] {ε : ℝ} {N : Set X}
    (hN : IsEpsilonNet ε N) : N.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨n, hn, _⟩ := hN.exists_dist_lt x; exact ⟨n, hn⟩

/-- Every finite pseudometric space admits an $\varepsilon$-net for any $\varepsilon > 0$. -/
theorem exists_isEpsilonNet [Finite X] [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset X, IsEpsilonNet ε (N : Set X) := by
  classical
  have := Fintype.ofFinite X
  let sepFamily : Finset (Finset X) :=
    Finset.univ.filter fun S : Finset X ↦ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ε ≤ dist a b
  obtain ⟨N, hNmem, hNmax⟩ :=
    Finset.exists_max_image sepFamily Finset.card ⟨∅, by simp [sepFamily]⟩
  have hNsep : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → ε ≤ dist a b := (Finset.mem_filter.mp hNmem).2
  refine ⟨N, fun x ↦ ?_, fun n₁ hn₁ n₂ hn₂ hne ↦ hNsep n₁ hn₁ n₂ hn₂ hne⟩
  by_contra! hfar
  have hxnot : x ∉ N := fun hxN ↦ by have hle := hfar x hxN; rw [dist_self] at hle; linarith
  have hins : insert x N ∈ sepFamily := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun a ha b hb hab ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haN <;>
      rcases Finset.mem_insert.mp hb with rfl | hbN
    · exact False.elim (hab rfl)
    · exact hfar b hbN
    · rw [dist_comm]; exact hfar a haN
    · exact hNsep a haN b hbN hab
  have hcard := hNmax (insert x N) hins; rw [Finset.card_insert_of_notMem hxnot] at hcard; omega

/-- An indexed family $\{U_\alpha\}_{\alpha \in I}$ covers $X$ when
$\bigcup_{\alpha \in I} U_\alpha = X$. -/
def IsCover (U : ι → Set X) : Prop := (⋃ i, U i) = Set.univ
/-- Unfolding formula for `IsCover`. -/
lemma isCover_def (U : ι → Set X) : IsCover U = ((⋃ i, U i) = Set.univ) := rfl
/-- Characterization of `IsCover`. -/
@[simp, grind =]
lemma isCover_iff {U : ι → Set X} : IsCover U ↔ ∀ x : X, ∃ i, x ∈ U i := by
  rw [isCover_def, Set.eq_univ_iff_forall]; simp only [Set.mem_iUnion]

/-- The open metric covering ball $C_i = B(c_i, \varepsilon)$ centered at $c_i$. -/
def coverBall [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (i : ι) : Set X := Metric.ball (c i) ε
/-- Unfolding formula for `coverBall`. -/
lemma coverBall_def [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) :
    coverBall c ε = fun i ↦ Metric.ball (c i) ε := rfl
/-- Membership characterization for `coverBall`. -/
@[simp, grind =]
lemma mem_coverBall_iff [PseudoMetricSpace X] {c : ι → X} {ε : ℝ} {i : ι} {y : X} :
    y ∈ coverBall c ε i ↔ dist (c i) y < ε := by
  rw [coverBall_def, Metric.mem_ball, dist_comm]

/-- For $\varepsilon > 0$, each landmark $c_i$ lies in its own covering ball $C_i$. -/
lemma center_mem_coverBall [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε) (i : ι) :
    c i ∈ coverBall c ε i := by rw [mem_coverBall_iff, dist_self]; exact hε

/-- For $\varepsilon > 0$, every covering ball $C_i = B(c_i, \varepsilon)$ is nonempty. -/
lemma nonempty_coverBall [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε) (i : ι) :
    (coverBall c ε i).Nonempty := ⟨c i, center_mem_coverBall c ε hε i⟩

/-- If the range of $c : \iota \to X$ is an $\varepsilon$-net, $\{B(c_i, \varepsilon)\}$ covers
$X$. -/
theorem isCover_coverBall_of_isEpsilonNet [PseudoMetricSpace X] {c : ι → X} {ε : ℝ}
    (hc : IsEpsilonNet ε (Set.range c)) : IsCover (coverBall c ε) := by
  rw [isCover_iff]; intro x; obtain ⟨n, ⟨i, rfl⟩, hxi⟩ := hc.exists_dist_lt x
  exact ⟨i, mem_coverBall_iff.mpr (by simpa [dist_comm] using hxi)⟩

/-- An indexed landmark family $c : \iota \to X$ at scale $\varepsilon$ is injective with
$\varepsilon$-net range. -/
def IsLandmarkFamily [PseudoMetricSpace X] (ε : ℝ) (c : ι → X) : Prop :=
  Function.Injective c ∧ IsEpsilonNet ε (Set.range c)
/-- Unfolding formula for `IsLandmarkFamily`. -/
lemma isLandmarkFamily_def [PseudoMetricSpace X] (ε : ℝ) (c : ι → X) :
    IsLandmarkFamily ε c = (Function.Injective c ∧ IsEpsilonNet ε (Set.range c)) := rfl
/-- Characterization of `IsLandmarkFamily`. -/
@[simp, grind =]
lemma isLandmarkFamily_iff [PseudoMetricSpace X] {ε : ℝ} {c : ι → X} :
    IsLandmarkFamily ε c ↔ Function.Injective c ∧ IsEpsilonNet ε (Set.range c) := Iff.rfl

/-- The covering balls of a landmark family cover $X$. -/
lemma IsLandmarkFamily.isCover [PseudoMetricSpace X] {ε : ℝ} {c : ι → X}
    (hc : IsLandmarkFamily ε c) : IsCover (coverBall c ε) :=
  isCover_coverBall_of_isEpsilonNet hc.2

/-- Distinct landmarks in an $\varepsilon$-net determine distinct open covering balls. -/
theorem IsLandmarkFamily.coverBall_injective [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε)
    {c : ι → X} (hc : IsLandmarkFamily ε c) : Function.Injective (coverBall c ε) := by
  intro i j hij; by_contra hne
  have hdist : ε ≤ dist (c i) (c j) := hc.2.le_dist ⟨i, rfl⟩ ⟨j, rfl⟩ (hc.1.ne hne)
  have hmem : c j ∈ coverBall c ε i := hij ▸ center_mem_coverBall c ε hε j
  rw [mem_coverBall_iff] at hmem; linarith

/-- Every finite pseudometric space admits an indexed landmark family for any $\varepsilon > 0$. -/
theorem exists_isLandmarkFamily [Finite X] [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (c : Fin K → X), IsLandmarkFamily ε c := by
  obtain ⟨N, hN⟩ := exists_isEpsilonNet (X := X) hε
  refine ⟨N.card, Subtype.val ∘ N.equivFin.symm,
    Subtype.val_injective.comp N.equivFin.symm.injective, ?_⟩
  have hrange : Set.range (Subtype.val ∘ N.equivFin.symm) = (N : Set X) := by
    ext x; simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (N.equivFin.symm k).2, fun hx ↦ ⟨N.equivFin ⟨x, hx⟩, by simp⟩⟩
  rwa [hrange]

/-- The Čech nerve $\mathcal{N}(\mathcal{C}_\varepsilon(X))$ of the Ball Mapper cover. -/
def ballMapperNerve [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε) :
    AbstractSimplicialComplex ι :=
  AbstractSimplicialComplex.nerve (coverBall c ε) (nonempty_coverBall c ε hε)
/-- Unfolding formula for `ballMapperNerve`. -/
lemma ballMapperNerve_def [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε) :
    ballMapperNerve c ε hε =
      AbstractSimplicialComplex.nerve (coverBall c ε) (nonempty_coverBall c ε hε) := rfl
/-- Membership characterization for `ballMapperNerve`. -/
@[simp, grind =]
lemma mem_ballMapperNerve_iff [PseudoMetricSpace X] {c : ι → X} {ε : ℝ} {hε : 0 < ε}
    {σ : Finset ι} :
    σ ∈ ballMapperNerve c ε hε ↔ σ.Nonempty ∧ (⋂ i ∈ σ, coverBall c ε i).Nonempty := by
  rw [ballMapperNerve_def, AbstractSimplicialComplex.mem_nerve_iff]
/-- Pointwise witness characterization for `ballMapperNerve`. -/
lemma mem_ballMapperNerve_iff_exists [PseudoMetricSpace X] {c : ι → X} {ε : ℝ} {hε : 0 < ε}
    {σ : Finset ι} :
    σ ∈ ballMapperNerve c ε hε ↔ σ.Nonempty ∧ ∃ x : X, ∀ i ∈ σ, dist (c i) x < ε := by
  rw [mem_ballMapperNerve_iff]; simp [Set.Nonempty]

/-- The Ball Mapper graph associated with landmarks $c$ and radius $\varepsilon > 0$. -/
def ballMapperGraph [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε) : SimpleGraph ι :=
  (ballMapperNerve c ε hε).oneSkeleton
/-- Unfolding formula for `ballMapperGraph`. -/
lemma ballMapperGraph_def [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε) :
    ballMapperGraph c ε hε = (ballMapperNerve c ε hε).oneSkeleton := rfl
/-- Adjacency characterization for `ballMapperGraph`. -/
@[simp, grind =]
theorem ballMapperGraph_adj_iff [PseudoMetricSpace X] {c : ι → X} {ε : ℝ} {hε : 0 < ε}
    {i j : ι} :
    (ballMapperGraph c ε hε).Adj i j ↔ i ≠ j ∧ (coverBall c ε i ∩ coverBall c ε j).Nonempty := by
  classical
  rw [ballMapperGraph_def, AbstractSimplicialComplex.oneSkeleton_adj, mem_ballMapperNerve_iff]
  simp [Finset.insert_nonempty]
/-- Pointwise overlap characterization for `ballMapperGraph`. -/
theorem ballMapperGraph_adj_iff_exists [PseudoMetricSpace X] {c : ι → X} {ε : ℝ} {hε : 0 < ε}
    {i j : ι} :
    (ballMapperGraph c ε hε).Adj i j ↔ i ≠ j ∧ ∃ x : X, dist (c i) x < ε ∧ dist (c j) x < ε := by
  rw [ballMapperGraph_adj_iff]; simp [Set.Nonempty]

/-- The nerve $\mathcal{N}(\mathcal{C}_\varepsilon(X))$ on the set of covering balls. -/
def ballMapperCoverNerve [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε) :
    AbstractSimplicialComplex (Set.range (coverBall c ε)) :=
  AbstractSimplicialComplex.nerve Subtype.val fun U ↦
    let ⟨i, hi⟩ := U.2; hi ▸ nonempty_coverBall c ε hε i
/-- Unfolding formula for `ballMapperCoverNerve`. -/
lemma ballMapperCoverNerve_def [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε) :
    ballMapperCoverNerve c ε hε =
      AbstractSimplicialComplex.nerve Subtype.val
        (fun U ↦ let ⟨i, hi⟩ := U.2; hi ▸ nonempty_coverBall c ε hε i) := rfl
/-- Membership characterization for `ballMapperCoverNerve`. -/
@[simp, grind =]
lemma mem_ballMapperCoverNerve_iff [PseudoMetricSpace X] {c : ι → X} {ε : ℝ} {hε : 0 < ε}
    {σ : Finset (Set.range (coverBall c ε))} :
    σ ∈ ballMapperCoverNerve c ε hε ↔ σ.Nonempty ∧ (⋂ U ∈ σ, (U : Set X)).Nonempty := by
  rw [ballMapperCoverNerve_def, AbstractSimplicialComplex.mem_nerve_iff]

/-- The Ball Mapper graph on the set of covering balls $\mathcal{C}_\varepsilon(X)$. -/
def ballMapperCoverGraph [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε) :
    SimpleGraph (Set.range (coverBall c ε)) := (ballMapperCoverNerve c ε hε).oneSkeleton
/-- Unfolding formula for `ballMapperCoverGraph`. -/
lemma ballMapperCoverGraph_def [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε) :
    ballMapperCoverGraph c ε hε = (ballMapperCoverNerve c ε hε).oneSkeleton := rfl
/-- Adjacency characterization for `ballMapperCoverGraph`. -/
@[simp, grind =]
theorem ballMapperCoverGraph_adj_iff [PseudoMetricSpace X] {c : ι → X} {ε : ℝ} {hε : 0 < ε}
    {U V : Set.range (coverBall c ε)} :
    (ballMapperCoverGraph c ε hε).Adj U V ↔ U ≠ V ∧ ((U : Set X) ∩ V).Nonempty := by
  classical
  rw [ballMapperCoverGraph_def, AbstractSimplicialComplex.oneSkeleton_adj,
    mem_ballMapperCoverNerve_iff]
  simp [Finset.insert_nonempty]

/-- Canonical graph isomorphism between `ballMapperGraph` and `ballMapperCoverGraph`. -/
noncomputable def ballMapperGraphIso [PseudoMetricSpace X] {c : ι → X} {ε : ℝ} (hε : 0 < ε)
    (hc : IsLandmarkFamily ε c) : ballMapperGraph c ε hε ≃g ballMapperCoverGraph c ε hε where
  toEquiv := Equiv.ofInjective (coverBall c ε) (hc.coverBall_injective hε)
  map_rel_iff' := by
    intro i j; rw [ballMapperGraph_adj_iff, ballMapperCoverGraph_adj_iff]
    simp only [Equiv.ofInjective_apply, ne_eq, Subtype.ext_iff, (hc.coverBall_injective hε).eq_iff]
/-- Unfolding formula for `ballMapperGraphIso`. -/
lemma ballMapperGraphIso_def [PseudoMetricSpace X] {c : ι → X} {ε : ℝ} (hε : 0 < ε)
    (hc : IsLandmarkFamily ε c) :
    (ballMapperGraphIso hε hc).toEquiv =
      Equiv.ofInjective (coverBall c ε) (hc.coverBall_injective hε) := rfl
/-- Evaluation of `ballMapperGraphIso` on vertex index $i$. -/
@[simp, grind =]
lemma ballMapperGraphIso_apply [PseudoMetricSpace X] {c : ι → X} {ε : ℝ} (hε : 0 < ε)
    (hc : IsLandmarkFamily ε c) (i : ι) :
    ballMapperGraphIso hε hc i = ⟨coverBall c ε i, ⟨i, rfl⟩⟩ := rfl

end MetricStructure

/-! ### 2. Finite Probability Measures and Canonical Bridges -/

section FiniteProbability

/-- A probability measure on a finite type $A$ is a nonnegative, unit-normalized, finitely
additive function $\mathbb{P} : 2^A \to \mathbb{R}$. -/
@[ext]
structure FinProbMeasure (A : Type*) [Fintype A] where
  /-- Probability mass assigned to each finite subset of $A$. -/
  prob : Finset A → ℝ
  /-- Nonnegativity on every subset. -/
  nonneg' : ∀ E : Finset A, 0 ≤ prob E
  /-- Unit total mass on the whole space. -/
  univ' : prob Finset.univ = 1
  /-- Additivity on disjoint finite subsets. -/
  disjUnion' : ∀ (E F : Finset A) (h : Disjoint E F), prob (E.disjUnion F h) = prob E + prob F

/-- Function coercion from `FinProbMeasure A` to `Finset A → ℝ`. -/
instance instCoeFunFinProbMeasure (A : Type*) [Fintype A] :
    CoeFun (FinProbMeasure A) (fun _ ↦ Finset A → ℝ) := ⟨FinProbMeasure.prob⟩

namespace FinProbMeasure

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Evaluation of a constructed `FinProbMeasure` on a subset $E \subseteq A$. -/
@[simp]
lemma coe_mk (p : Finset A → ℝ) (h1 : ∀ E, 0 ≤ p E) (h2 : p Finset.univ = 1)
    (h3 : ∀ (E F : Finset A) (h : Disjoint E F), p (E.disjUnion F h) = p E + p F) (E : Finset A) :
    (⟨p, h1, h2, h3⟩ : FinProbMeasure A) E = p E := rfl
/-- Extensionality equivalence for `FinProbMeasure` via function application. -/
lemma ext_apply_iff {P₁ P₂ : FinProbMeasure A} : P₁ = P₂ ↔ ∀ E : Finset A, P₁ E = P₂ E :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ FinProbMeasure.ext (funext h)⟩
/-- Every subset has nonnegative probability under `P`. -/
lemma nonneg (P : FinProbMeasure A) (E : Finset A) : 0 ≤ P E := P.nonneg' E
/-- The full space has probability $1$ under `P`. -/
@[simp] lemma univ (P : FinProbMeasure A) : P Finset.univ = 1 := P.univ'
/-- Disjoint union additivity for `FinProbMeasure`. -/
lemma disjUnion (P : FinProbMeasure A) {E F : Finset A} (h : Disjoint E F) :
    P (E.disjUnion F h) = P E + P F := P.disjUnion' E F h
/-- The empty subset has probability $0$ under `P`. -/
@[simp] lemma empty (P : FinProbMeasure A) : P ∅ = 0 := by
  have h := P.disjUnion (E := (∅ : Finset A)) (F := ∅) (Finset.disjoint_empty_left ∅)
  rw [Finset.disjUnion_empty] at h; linarith
/-- Binary disjoint union additivity for `FinProbMeasure` using `∪`. -/
lemma union [DecidableEq A] (P : FinProbMeasure A) {E F : Finset A} (h : Disjoint E F) :
    P (E ∪ F) = P E + P F := by rw [← Finset.disjUnion_eq_union E F h, P.disjUnion h]

/-- Monotonicity of `FinProbMeasure` with respect to subset inclusion. -/
lemma mono (P : FinProbMeasure A) {E F : Finset A} (h : E ⊆ F) : P E ≤ P F := by
  classical
  have hdisj : Disjoint E (F \ E) := Finset.disjoint_sdiff
  have hunion : E.disjUnion (F \ E) hdisj = F := by
    rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset h]
  have hadd := P.disjUnion hdisj; rw [hunion] at hadd; linarith [P.nonneg (F \ E)]

/-- Every subset has probability at most $1$ under `P`. -/
lemma le_one (P : FinProbMeasure A) (E : Finset A) : P E ≤ 1 :=
  (P.mono (Finset.subset_univ E)).trans_eq P.univ
/-- Every subset probability lies in $[0, 1]$. -/
lemma mem_Icc (P : FinProbMeasure A) (E : Finset A) : P E ∈ Set.Icc 0 1 :=
  ⟨P.nonneg E, P.le_one E⟩

/-- Finite additivity over a pairwise disjoint indexed family of subsets of $A$. -/
theorem biUnion [DecidableEq A] {κ : Type*} (P : FinProbMeasure A) (s : Finset κ)
    (E : κ → Finset A) (h : Set.Pairwise (s : Set κ) (Function.onFun Disjoint E)) :
    P (s.biUnion E) = ∑ i ∈ s, P (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at h
    have hdisj : Disjoint (E a) (s.biUnion E) := by
      rw [Finset.disjoint_left]; intro x hxE hxU
      obtain ⟨i, hi, hxEi⟩ := Finset.mem_biUnion.mp hxU
      exact Finset.disjoint_left.mp (h.2 i hi (ne_of_mem_of_not_mem hi ha).symm).1 hxE hxEi
    rw [Finset.biUnion_insert, P.union hdisj, ih h.1, Finset.sum_insert ha]

/-- Every subset probability equals the sum of singleton probabilities over its elements. -/
theorem eq_sum_singleton (P : FinProbMeasure A) (E : Finset A) : P E = ∑ a ∈ E, P {a} := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint {a} s := Finset.disjoint_singleton_left.mpr ha
    rw [← Finset.singleton_union, P.union hdisj, Finset.sum_union hdisj, Finset.sum_singleton, ih]

/-- The singleton probabilities of `P` sum to $1$ over $A$. -/
@[simp] theorem sum_singleton_univ (P : FinProbMeasure A) : ∑ a : A, P {a} = 1 := by
  rw [← P.eq_sum_singleton Finset.univ, P.univ]

/-- Two finite probability measures on $A$ coincide iff they agree on all singletons. -/
theorem ext_singleton {P₁ P₂ : FinProbMeasure A} (h : ∀ a : A, P₁ {a} = P₂ {a}) : P₁ = P₂ :=
  FinProbMeasure.ext <| funext fun E ↦ by
    rw [P₁.eq_sum_singleton E, P₂.eq_sum_singleton E]
    exact Finset.sum_congr rfl fun a _ ↦ h a

/-- Construct a `FinProbMeasure A` from a nonnegative point-mass vector summing to $1$. -/
def ofWeights (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) : FinProbMeasure A where
  prob E := ∑ a ∈ E, p a
  nonneg' _ := Finset.sum_nonneg fun a _ ↦ hp0 a
  univ' := hp1
  disjUnion' _ _ h := Finset.sum_disjUnion h
/-- Unfolding formula for `FinProbMeasure.ofWeights`. -/
lemma ofWeights_def (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    (ofWeights p hp0 hp1).prob = fun E ↦ ∑ a ∈ E, p a := rfl
/-- Evaluation of `FinProbMeasure.ofWeights` on a finite subset $E \subseteq A$. -/
@[simp, grind =]
lemma ofWeights_apply (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (E : Finset A) :
    ofWeights p hp0 hp1 E = ∑ a ∈ E, p a := rfl

/-- The support $\{a \in A \mid \mathbb{P}(\{a\}) > 0\}$ of a finite probability measure. -/
noncomputable def support (P : FinProbMeasure A) : Finset A := by
  classical exact Finset.univ.filter fun a ↦ 0 < P {a}
/-- Unfolding formula for `FinProbMeasure.support`. -/
lemma support_def (P : FinProbMeasure A) :
    P.support = by classical exact Finset.univ.filter fun a ↦ 0 < P {a} := rfl
/-- Membership characterization for `FinProbMeasure.support`. -/
@[simp, grind =]
lemma mem_support_iff {P : FinProbMeasure A} {a : A} : a ∈ P.support ↔ 0 < P {a} := by
  classical simp [support]
/-- Elements outside `P.support` have zero singleton probability. -/
lemma eq_zero_of_notMem_support {P : FinProbMeasure A} {a : A} (ha : a ∉ P.support) :
    P {a} = 0 := by rw [mem_support_iff, not_lt] at ha; exact le_antisymm ha (P.nonneg {a})

/-- Pushforward of a `FinProbMeasure A` along a map $f : A \to B$. -/
noncomputable def map (f : A → B) (P : FinProbMeasure A) : FinProbMeasure B where
  prob E := by classical exact P (Finset.univ.filter fun a ↦ f a ∈ E)
  nonneg' _ := P.nonneg _
  univ' := by classical simp
  disjUnion' E F h := by
    classical
    have hdisj : Disjoint (Finset.univ.filter fun a ↦ f a ∈ E)
        (Finset.univ.filter fun a ↦ f a ∈ F) := by
      rw [Finset.disjoint_filter]; intro a _ haE haF; exact Finset.disjoint_left.mp h haE haF
    have hunion : (Finset.univ.filter fun a ↦ f a ∈ E.disjUnion F h) =
        (Finset.univ.filter fun a ↦ f a ∈ E).disjUnion
          (Finset.univ.filter fun a ↦ f a ∈ F) hdisj := by ext a; simp
    rw [hunion, P.disjUnion hdisj]
/-- Unfolding formula for `FinProbMeasure.map`. -/
lemma map_def (f : A → B) (P : FinProbMeasure A) :
    (P.map f).prob = fun E ↦ by classical exact P (Finset.univ.filter fun a ↦ f a ∈ E) := rfl
/-- Evaluation of `P.map f` on a subset $E \subseteq B$. -/
@[grind =]
lemma map_apply (f : A → B) (P : FinProbMeasure A) (E : Finset B) :
    (P.map f) E = by classical exact P (Finset.univ.filter fun a ↦ f a ∈ E) := rfl
/-- Singleton evaluation of `P.map e` along an equivalence $e : A \simeq B$. -/
lemma map_equiv_singleton (e : A ≃ B) (P : FinProbMeasure A) (b : B) :
    (P.map e) {b} = P {e.symm b} := by
  classical rw [map_apply]; congr 1; ext a; simp [e.eq_symm_apply]

/-- Convert `P : FinProbMeasure A` to a Mathlib probability mass function `PMF A`. -/
noncomputable def toPMF (P : FinProbMeasure A) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (P {a}))
    ((ENNReal.ofReal_sum_of_nonneg fun a _ ↦ P.nonneg {a}).symm.trans
      ((congrArg ENNReal.ofReal P.sum_singleton_univ).trans ENNReal.ofReal_one))
/-- Unfolding formula for `FinProbMeasure.toPMF`. -/
lemma toPMF_def (P : FinProbMeasure A) : (P.toPMF : A → ℝ≥0∞) = fun a ↦ ENNReal.ofReal (P {a}) :=
  rfl
/-- Pointwise evaluation of `P.toPMF` in $[0, \infty]$. -/
@[simp, grind =]
lemma toPMF_apply (P : FinProbMeasure A) (a : A) : P.toPMF a = ENNReal.ofReal (P {a}) := rfl

/-- Convert a probability mass function `Q : PMF A` on a finite type $A$ to `FinProbMeasure A`. -/
noncomputable def ofPMF (Q : PMF A) : FinProbMeasure A :=
  ofWeights (fun a ↦ (Q a).toReal) (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one Q)
/-- Unfolding formula for `FinProbMeasure.ofPMF`. -/
lemma ofPMF_def (Q : PMF A) :
    ofPMF Q = ofWeights (fun a ↦ (Q a).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (PMF.sum_toReal_eq_one Q) := rfl
/-- Evaluation of `FinProbMeasure.ofPMF Q` on a subset $E \subseteq A$. -/
@[simp, grind =]
lemma ofPMF_apply (Q : PMF A) (E : Finset A) : ofPMF Q E = ∑ a ∈ E, (Q a).toReal := rfl

/-- Convert `P : FinProbMeasure A` to an element of `Convexity.StdSimplex ℝ A`. -/
noncomputable def toStdSimplex (P : FinProbMeasure A) : Convexity.StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦ P {a}
  nonneg := fun a ↦ P.nonneg {a}
  total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simp
/-- Unfolding formula for `FinProbMeasure.toStdSimplex`. -/
lemma toStdSimplex_def (P : FinProbMeasure A) :
    P.toStdSimplex.weights = Finsupp.equivFunOnFinite.symm fun a ↦ P {a} := rfl
/-- Weight vector of `P.toStdSimplex`. -/
@[simp, grind =]
lemma weights_toStdSimplex (P : FinProbMeasure A) :
    P.toStdSimplex.weights = Finsupp.equivFunOnFinite.symm fun a ↦ P {a} := rfl

/-- Convert an element $s$ of `Convexity.StdSimplex ℝ A` to `FinProbMeasure A`. -/
def ofStdSimplex (s : Convexity.StdSimplex ℝ A) : FinProbMeasure A :=
  ofWeights (fun a ↦ s.weights a) s.weights_nonneg s.total_of_fintype
/-- Unfolding formula for `FinProbMeasure.ofStdSimplex`. -/
lemma ofStdSimplex_def (s : Convexity.StdSimplex ℝ A) :
    ofStdSimplex s = ofWeights (fun a ↦ s.weights a) s.weights_nonneg s.total_of_fintype := rfl
/-- Evaluation of `FinProbMeasure.ofStdSimplex s` on a subset $E \subseteq A$. -/
@[simp, grind =]
lemma ofStdSimplex_apply (s : Convexity.StdSimplex ℝ A) (E : Finset A) :
    ofStdSimplex s E = ∑ a ∈ E, s.weights a := rfl

/-- Measure-theoretic probability measure associated with `P : FinProbMeasure A`. -/
noncomputable def toMeasure [MeasurableSpace A] (P : FinProbMeasure A) :
    MeasureTheory.Measure A := P.toPMF.toMeasure
/-- Unfolding formula for `FinProbMeasure.toMeasure`. -/
lemma toMeasure_def [MeasurableSpace A] (P : FinProbMeasure A) :
    P.toMeasure = P.toPMF.toMeasure := rfl
/-- `P.toMeasure` is a `MeasureTheory.IsProbabilityMeasure`. -/
instance instIsProbabilityMeasureToMeasure [MeasurableSpace A] (P : FinProbMeasure A) :
    MeasureTheory.IsProbabilityMeasure P.toMeasure := PMF.toMeasure.isProbabilityMeasure P.toPMF
/-- Evaluation of `P.toMeasure` on a finite subset $E \subseteq A$. -/
@[simp, grind =]
theorem toMeasure_apply_finset [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : FinProbMeasure A) (E : Finset A) :
    P.toMeasure (E : Set A) = ENNReal.ofReal (P E) := by
  rw [toMeasure_def, PMF.toMeasure_apply_finset]; simp only [toPMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ P.nonneg {a}, P.eq_sum_singleton E]

end FinProbMeasure

/-- Canonical equivalence between `FinProbMeasure A` and `PMF A` on a finite type $A$. -/
noncomputable def finProbMeasureEquivPMF (A : Type*) [Fintype A] : FinProbMeasure A ≃ PMF A where
  toFun := FinProbMeasure.toPMF
  invFun := FinProbMeasure.ofPMF
  left_inv P := FinProbMeasure.ext_singleton fun a ↦ by
    rw [FinProbMeasure.ofPMF_apply, Finset.sum_singleton, FinProbMeasure.toPMF_apply,
      ENNReal.toReal_ofReal (P.nonneg {a})]
  right_inv Q := PMF.ext fun a ↦ by
    rw [FinProbMeasure.toPMF_apply, FinProbMeasure.ofPMF_apply, Finset.sum_singleton,
      ENNReal.ofReal_toReal (Q.apply_ne_top a)]
/-- Unfolding formula for `finProbMeasureEquivPMF`. -/
lemma finProbMeasureEquivPMF_def (A : Type*) [Fintype A] :
    (finProbMeasureEquivPMF A : FinProbMeasure A → PMF A) = FinProbMeasure.toPMF := rfl
/-- Forward evaluation of `finProbMeasureEquivPMF`. -/
@[simp, grind =]
lemma finProbMeasureEquivPMF_apply {A : Type*} [Fintype A] (P : FinProbMeasure A) :
    finProbMeasureEquivPMF A P = P.toPMF := rfl
/-- Inverse evaluation of `finProbMeasureEquivPMF`. -/
@[simp, grind =]
lemma finProbMeasureEquivPMF_symm_apply {A : Type*} [Fintype A] (Q : PMF A) :
    (finProbMeasureEquivPMF A).symm Q = FinProbMeasure.ofPMF Q := rfl

/-- Canonical equivalence between `FinProbMeasure A` and `Convexity.StdSimplex ℝ A`. -/
noncomputable def finProbMeasureEquivStdSimplex (A : Type*) [Fintype A] :
    FinProbMeasure A ≃ Convexity.StdSimplex ℝ A where
  toFun := FinProbMeasure.toStdSimplex
  invFun := FinProbMeasure.ofStdSimplex
  left_inv P := FinProbMeasure.ext_singleton fun a ↦ by simp
  right_inv s := Convexity.StdSimplex.ext <| Finsupp.ext fun a ↦ by simp
/-- Unfolding formula for `finProbMeasureEquivStdSimplex`. -/
lemma finProbMeasureEquivStdSimplex_def (A : Type*) [Fintype A] :
    (finProbMeasureEquivStdSimplex A : FinProbMeasure A → Convexity.StdSimplex ℝ A) =
      FinProbMeasure.toStdSimplex := rfl
/-- Forward evaluation of `finProbMeasureEquivStdSimplex`. -/
@[simp, grind =]
lemma finProbMeasureEquivStdSimplex_apply {A : Type*} [Fintype A] (P : FinProbMeasure A) :
    finProbMeasureEquivStdSimplex A P = P.toStdSimplex := rfl
/-- Inverse evaluation of `finProbMeasureEquivStdSimplex`. -/
@[simp, grind =]
lemma finProbMeasureEquivStdSimplex_symm_apply {A : Type*} [Fintype A]
    (s : Convexity.StdSimplex ℝ A) :
    (finProbMeasureEquivStdSimplex A).symm s = FinProbMeasure.ofStdSimplex s := rfl

end FiniteProbability

/-! ### 3. Active Index Sets, Subordination, and Score-Normalized Assignments -/

section SubordinationAndScores

variable {X ι : Type*}

/-- The active index set $I_x = \{i \in \iota \mid x \in C_i\}$ of covering balls containing
$x \in X$. -/
noncomputable def activeIndexSet [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (x : X) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ x ∈ coverBall c ε i
/-- Unfolding formula for `activeIndexSet`. -/
lemma activeIndexSet_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ) (x : X) :
    activeIndexSet c ε x = by classical exact Finset.univ.filter fun i ↦ x ∈ coverBall c ε i :=
  rfl
/-- Membership characterization for `activeIndexSet`: $i \in I_x \iff x \in C_i$. -/
@[simp, grind =]
lemma mem_activeIndexSet_iff [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {x : X} {i : ι} :
    i ∈ activeIndexSet c ε x ↔ x ∈ coverBall c ε i := by classical simp [activeIndexSet]
/-- Metric distance characterization for `activeIndexSet`. -/
lemma mem_activeIndexSet_iff_dist [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {x : X} {i : ι} :
    i ∈ activeIndexSet c ε x ↔ dist (c i) x < ε := by
  rw [mem_activeIndexSet_iff, mem_coverBall_iff]

/-- Whenever $\{C_i\}_{i \in \iota}$ covers $X$, $I_x$ is nonempty for every $x \in X$. -/
lemma activeIndexSet_nonempty_of_isCover [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} (hcov : IsCover (coverBall c ε)) (x : X) :
    (activeIndexSet c ε x).Nonempty := by
  obtain ⟨i, hi⟩ := isCover_iff.mp hcov x; exact ⟨i, mem_activeIndexSet_iff.mpr hi⟩
/-- Whenever the range of $c$ is an $\varepsilon$-net in $X$, $I_x$ is nonempty for every
$x \in X$. -/
lemma activeIndexSet_nonempty_of_isEpsilonNet [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} (hc : IsEpsilonNet ε (Set.range c)) (x : X) :
    (activeIndexSet c ε x).Nonempty :=
  activeIndexSet_nonempty_of_isCover (isCover_coverBall_of_isEpsilonNet hc) x
/-- Whenever $\{C_i\}_{i \in \iota}$ covers $X$, $|I_x| > 0$ for every $x \in X$. -/
lemma card_activeIndexSet_pos_of_isCover [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} (hcov : IsCover (coverBall c ε)) (x : X) :
    0 < (activeIndexSet c ε x).card :=
  Finset.card_pos.mpr (activeIndexSet_nonempty_of_isCover hcov x)

/-- A pointwise assignment $\kappa : X \to \mathrm{FinProbMeasure}\,\iota$ is subordinate to
$(c, \varepsilon)$ if $\kappa_x(\{i\}) = 0$ whenever $x \notin C_i$. -/
def IsSubordinate [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (κ : X → FinProbMeasure ι) : Prop :=
  ∀ x : X, ∀ i : ι, x ∉ coverBall c ε i → κ x {i} = 0
/-- Unfolding formula for `IsSubordinate`. -/
lemma isSubordinate_def [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (κ : X → FinProbMeasure ι) :
    IsSubordinate c ε κ = (∀ x : X, ∀ i : ι, x ∉ coverBall c ε i → κ x {i} = 0) := rfl
/-- Characterization of `IsSubordinate`. -/
@[simp, grind =]
lemma isSubordinate_iff [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} :
    IsSubordinate c ε κ ↔ ∀ x : X, ∀ i : ι, x ∉ coverBall c ε i → κ x {i} = 0 := Iff.rfl
/-- Active-index-set characterization of subordination. -/
lemma isSubordinate_iff_notMem_activeIndexSet [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} :
    IsSubordinate c ε κ ↔ ∀ x : X, ∀ i : ι, i ∉ activeIndexSet c ε x → κ x {i} = 0 := by
  simp only [isSubordinate_iff, mem_activeIndexSet_iff]

/-- Support-inclusion characterization of subordination: $\mathrm{supp}(\kappa_x) \subseteq I_x$. -/
theorem isSubordinate_iff_support_subset [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} :
    IsSubordinate c ε κ ↔ ∀ x : X, (κ x).support ⊆ activeIndexSet c ε x := by
  rw [isSubordinate_iff_notMem_activeIndexSet]
  refine ⟨fun h x i hi ↦ ?_, fun h x i hi ↦ ?_⟩
  · by_contra hnot; rw [FinProbMeasure.mem_support_iff] at hi; exact hi.ne' (h x i hnot)
  · exact (κ x).eq_zero_of_notMem_support fun hs ↦ hi (h x hs)

/-- Under a subordinate assignment, indices outside $I_x$ receive zero mass. -/
lemma IsSubordinate.eq_zero_of_notMem_activeIndexSet [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ)
    (x : X) {i : ι} (hi : i ∉ activeIndexSet c ε x) : κ x {i} = 0 :=
  isSubordinate_iff_notMem_activeIndexSet.mp hκ x i hi

/-- Under a subordinate assignment, $\kappa_x(E)$ equals
$\sum_{i \in E \cap I_x} \kappa_x(\{i\})$. -/
theorem IsSubordinate.prob_eq_sum_activeIndexSet [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ)
    (x : X) (E : Finset ι) :
    κ x E = ∑ i ∈ E ∩ activeIndexSet c ε x, κ x {i} := by
  rw [(κ x).eq_sum_singleton E]
  refine (Finset.sum_subset Finset.inter_subset_left fun i hiE hiInter ↦ ?_).symm
  exact hκ.eq_zero_of_notMem_activeIndexSet x fun hiIx ↦
    hiInter (Finset.mem_inter.mpr ⟨hiE, hiIx⟩)

/-- Under a subordinate assignment, the singleton weights over $I_x$ sum to $1$. -/
theorem IsSubordinate.sum_activeIndexSet [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ) (x : X) :
    ∑ i ∈ activeIndexSet c ε x, κ x {i} = 1 := by
  classical simpa using (hκ.prob_eq_sum_activeIndexSet x Finset.univ).symm

/-- Under a subordinate assignment, $\kappa_x(I_x) = 1$. -/
theorem IsSubordinate.prob_activeIndexSet [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ) (x : X) :
    κ x (activeIndexSet c ε x) = 1 := by rw [(κ x).eq_sum_singleton, hκ.sum_activeIndexSet x]

/-- Under a subordinate assignment, any subset disjoint from $I_x$ receives probability $0$. -/
theorem IsSubordinate.prob_eq_zero_of_disjoint [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ)
    (x : X) {E : Finset ι} (hdisj : Disjoint E (activeIndexSet c ε x)) : κ x E = 0 := by
  classical
  rw [hκ.prob_eq_sum_activeIndexSet x E, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
    Finset.sum_empty]

/-- The normalizing denominator $Z_x = \sum_{j \in \iota} a_j(x)$ of a score family. -/
def scoreNormalizer [Fintype ι] (a : X → ι → ℝ) (x : X) : ℝ := ∑ j : ι, a x j
/-- Unfolding formula for `scoreNormalizer`. -/
lemma scoreNormalizer_def [Fintype ι] (a : X → ι → ℝ) (x : X) :
    scoreNormalizer a x = ∑ j : ι, a x j := rfl
/-- Evaluation of `scoreNormalizer`. -/
@[simp, grind =]
lemma scoreNormalizer_apply [Fintype ι] (a : X → ι → ℝ) (x : X) :
    scoreNormalizer a x = ∑ j : ι, a x j := rfl

/-- If scores $a_j(x) \ge 0$ are nonnegative and at least one score is positive, then
$\sum_{j} a_j(x) > 0$. -/
lemma sum_scores_pos_of_exists_pos [Fintype ι] {a : X → ι → ℝ}
    (ha_nonneg : ∀ x i, 0 ≤ a x i) (ha_exists : ∀ x, ∃ i, 0 < a x i) (x : X) :
    0 < ∑ j : ι, a x j := by
  obtain ⟨i, hi⟩ := ha_exists x
  exact Finset.sum_pos' (fun j _ ↦ ha_nonneg x j) ⟨i, Finset.mem_univ i, hi⟩

/-- Construct a pointwise `FinProbMeasure ι` by normalizing nonnegative scores $a_i(x) \ge 0$ with
positive total score $\sum_j a_j(x) > 0$. -/
noncomputable def scoreNormalizedKernel [Fintype ι] (a : X → ι → ℝ)
    (ha_nonneg : ∀ x i, 0 ≤ a x i) (ha_pos : ∀ x, 0 < ∑ j : ι, a x j)
    (x : X) : FinProbMeasure ι where
  prob E := (∑ i ∈ E, a x i) / (∑ j : ι, a x j)
  nonneg' E := div_nonneg (Finset.sum_nonneg fun i _ ↦ ha_nonneg x i) (ha_pos x).le
  univ' := div_self (ha_pos x).ne'
  disjUnion' E F h := by rw [Finset.sum_disjUnion h, add_div]
/-- Unfolding formula for `scoreNormalizedKernel`. -/
lemma scoreNormalizedKernel_def [Fintype ι] (a : X → ι → ℝ) (ha_nonneg : ∀ x i, 0 ≤ a x i)
    (ha_pos : ∀ x, 0 < ∑ j : ι, a x j) (x : X) :
    (scoreNormalizedKernel a ha_nonneg ha_pos x).prob =
      fun E ↦ (∑ i ∈ E, a x i) / (∑ j : ι, a x j) := rfl
/-- Evaluation of `scoreNormalizedKernel` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
lemma scoreNormalizedKernel_apply [Fintype ι] (a : X → ι → ℝ) (ha_nonneg : ∀ x i, 0 ≤ a x i)
    (ha_pos : ∀ x, 0 < ∑ j : ι, a x j) (x : X) (E : Finset ι) :
    scoreNormalizedKernel a ha_nonneg ha_pos x E =
      (∑ i ∈ E, a x i) / (∑ j : ι, a x j) := rfl
/-- Singleton evaluation of `scoreNormalizedKernel`. -/
lemma scoreNormalizedKernel_singleton [Fintype ι] (a : X → ι → ℝ)
    (ha_nonneg : ∀ x i, 0 ≤ a x i) (ha_pos : ∀ x, 0 < ∑ j : ι, a x j) (x : X) (i : ι) :
    scoreNormalizedKernel a ha_nonneg ha_pos x {i} = a x i / (∑ j : ι, a x j) := by simp

/-- If scores $a_i(x)$ vanish outside $I_x$, then `scoreNormalizedKernel` is subordinate to
$(c, \varepsilon)$. -/
theorem isSubordinate_scoreNormalizedKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (a : X → ι → ℝ) (ha_nonneg : ∀ x i, 0 ≤ a x i)
    (ha_pos : ∀ x, 0 < ∑ j : ι, a x j) (ha_supp : ∀ x i, i ∉ activeIndexSet c ε x → a x i = 0) :
    IsSubordinate c ε (scoreNormalizedKernel a ha_nonneg ha_pos) := by
  rw [isSubordinate_iff_notMem_activeIndexSet]; intro x i hi
  rw [scoreNormalizedKernel_singleton, ha_supp x i hi, zero_div]

/-- Truncate a weight family $g : X \to \iota \to \mathbb{R}$ to $I_x$. -/
noncomputable def activeScores [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (g : X → ι → ℝ) (x : X) (i : ι) : ℝ := by
  classical exact if i ∈ activeIndexSet c ε x then g x i else 0
/-- Evaluation of `activeScores`. -/
lemma activeScores_apply [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ) (g : X → ι → ℝ)
    (x : X) (i : ι) [DecidablePred (· ∈ activeIndexSet c ε x)] :
    activeScores c ε g x i = if i ∈ activeIndexSet c ε x then g x i else 0 := by
  by_cases hi : i ∈ activeIndexSet c ε x <;> simp [activeScores, hi]
/-- Nonnegativity of `activeScores`. -/
lemma activeScores_nonneg [PseudoMetricSpace X] [Fintype ι] {c : ι → X} {ε : ℝ} {g : X → ι → ℝ}
    (hg_nonneg : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ g x i) (x : X) (i : ι) :
    0 ≤ activeScores c ε g x i := by
  classical rw [activeScores_apply]; split_ifs with hi <;> [exact hg_nonneg x i hi; exact le_rfl]
/-- Subset sum of `activeScores`. -/
lemma sum_activeScores_subset [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
    (c : ι → X) (ε : ℝ) (g : X → ι → ℝ) (x : X) (E : Finset ι) :
    ∑ i ∈ E, activeScores c ε g x i = ∑ i ∈ E ∩ activeIndexSet c ε x, g x i := by
  classical
  rw [Finset.sum_congr rfl fun i _ ↦ activeScores_apply c ε g x i, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter]
/-- Total sum of `activeScores` over $\iota$. -/
lemma sum_activeScores [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ) (g : X → ι → ℝ)
    (x : X) : ∑ j : ι, activeScores c ε g x j = ∑ j ∈ activeIndexSet c ε x, g x j := by
  classical simpa using sum_activeScores_subset c ε g x Finset.univ
/-- Positivity of total active score when some $j \in I_x$ has $g_j(x) > 0$. -/
lemma sum_activeScores_pos [PseudoMetricSpace X] [Fintype ι] {c : ι → X} {ε : ℝ} {g : X → ι → ℝ}
    (hg_nonneg : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ g x i)
    (hg_pos : ∀ x, ∃ j ∈ activeIndexSet c ε x, 0 < g x j) (x : X) :
    0 < ∑ j : ι, activeScores c ε g x j := by
  refine sum_scores_pos_of_exists_pos (activeScores_nonneg hg_nonneg) (fun y ↦ ?_) x
  obtain ⟨j, hj, hpos⟩ := hg_pos y; refine ⟨j, ?_⟩
  classical rwa [activeScores_apply, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hj)]

/-- Construct a subordinate score-normalized assignment from active-set weights $g_i(x)$:
$\kappa_x(\{i\}) = g_i(x) / \sum_{j \in I_x} g_j(x)$ for $i \in I_x$ and $0$ for $i \notin I_x$. -/
noncomputable def subordinateScoreKernel [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (g : X → ι → ℝ) (hg_nonneg : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ g x i)
    (hg_pos : ∀ x, ∃ j ∈ activeIndexSet c ε x, 0 < g x j) : X → FinProbMeasure ι :=
  scoreNormalizedKernel (activeScores c ε g) (activeScores_nonneg hg_nonneg)
    (sum_activeScores_pos hg_nonneg hg_pos)
/-- Unfolding formula for `subordinateScoreKernel`. -/
lemma subordinateScoreKernel_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (g : X → ι → ℝ) (hg_nonneg : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ g x i)
    (hg_pos : ∀ x, ∃ j ∈ activeIndexSet c ε x, 0 < g x j) :
    subordinateScoreKernel c ε g hg_nonneg hg_pos =
      scoreNormalizedKernel (activeScores c ε g) (activeScores_nonneg hg_nonneg)
        (sum_activeScores_pos hg_nonneg hg_pos) := rfl
/-- Evaluation of `subordinateScoreKernel` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
theorem subordinateScoreKernel_apply [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
    (c : ι → X) (ε : ℝ) (g : X → ι → ℝ) (hg0 : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ g x i)
    (hg1 : ∀ x, ∃ j ∈ activeIndexSet c ε x, 0 < g x j) (x : X) (E : Finset ι) :
    subordinateScoreKernel c ε g hg0 hg1 x E =
      (∑ i ∈ E ∩ activeIndexSet c ε x, g x i) / (∑ j ∈ activeIndexSet c ε x, g x j) := by
  rw [subordinateScoreKernel_def, scoreNormalizedKernel_apply, sum_activeScores_subset,
    sum_activeScores]
/-- Singleton evaluation of `subordinateScoreKernel`. -/
theorem subordinateScoreKernel_singleton [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (g : X → ι → ℝ) (hg0 : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ g x i)
    (hg1 : ∀ x, ∃ j ∈ activeIndexSet c ε x, 0 < g x j) (x : X) (i : ι)
    [DecidablePred (· ∈ activeIndexSet c ε x)] :
    subordinateScoreKernel c ε g hg0 hg1 x {i} =
      if i ∈ activeIndexSet c ε x then g x i / (∑ j ∈ activeIndexSet c ε x, g x j) else 0 := by
  rw [subordinateScoreKernel_def, scoreNormalizedKernel_singleton, activeScores_apply,
    sum_activeScores]
  split_ifs <;> simp

/-- Every `subordinateScoreKernel` is subordinate to the cover $(c, \varepsilon)$. -/
theorem isSubordinate_subordinateScoreKernel [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (g : X → ι → ℝ) (hg0 : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ g x i)
    (hg1 : ∀ x, ∃ j ∈ activeIndexSet c ε x, 0 < g x j) :
    IsSubordinate c ε (subordinateScoreKernel c ε g hg0 hg1) := by
  refine isSubordinate_scoreNormalizedKernel c ε (activeScores c ε g) _ _ fun x i hi ↦ ?_
  classical rw [activeScores_apply, ite_eq_right_iff]; exact fun hmem ↦ False.elim (hi hmem)

/-- Whenever $g_i(x) > 0$ for every $i \in I_x$, the support of `subordinateScoreKernel` at $x$
coincides with $I_x$. -/
theorem subordinateScoreKernel_support [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (g : X → ι → ℝ) (hg0 : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ g x i)
    (hg1 : ∀ x, ∃ j ∈ activeIndexSet c ε x, 0 < g x j)
    (hg_all_pos : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 < g x i) (x : X) :
    (subordinateScoreKernel c ε g hg0 hg1 x).support = activeIndexSet c ε x := by
  classical ext i; rw [FinProbMeasure.mem_support_iff, subordinateScoreKernel_singleton]
  split_ifs with hi
  · simp only [hi, iff_true]
    exact div_pos (hg_all_pos x i hi) (Finset.sum_pos (hg_all_pos x) ⟨i, hi⟩)
  · simp [hi]

end SubordinationAndScores

/-! ### 4. Uniform, Prescribed-Support, Radial-Basis, and Prior-Weighted Rules -/

section AssignmentRules

variable {X ι : Type*}

/-- Witness of a positive constant-$1$ active score when $\{C_i\}$ covers $X$. -/
lemma uniform_pos_mem [PseudoMetricSpace X] [Fintype ι] {c : ι → X} {ε : ℝ}
    (hcov : IsCover (coverBall c ε)) (x : X) : ∃ j ∈ activeIndexSet c ε x, (0 : ℝ) < 1 :=
  let ⟨j, hj⟩ := activeIndexSet_nonempty_of_isCover hcov x; ⟨j, hj, zero_lt_one⟩

/-- The uniform-on-support probabilistic Ball Mapper assignment: mass $1 / |I_x|$ on $I_x$ and
$0$ outside $I_x$. -/
noncomputable def uniformKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) : X → FinProbMeasure ι :=
  subordinateScoreKernel c ε (fun _ _ ↦ 1) (fun _ _ _ ↦ zero_le_one) (uniform_pos_mem hcov)
/-- Unfolding formula for `uniformKernel`. -/
lemma uniformKernel_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) :
    uniformKernel c ε hcov =
      subordinateScoreKernel c ε (fun _ _ ↦ 1) (fun _ _ _ ↦ zero_le_one)
        (uniform_pos_mem hcov) := rfl
/-- Evaluation of `uniformKernel` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
theorem uniformKernel_apply [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (x : X) (E : Finset ι) :
    uniformKernel c ε hcov x E =
      ((E ∩ activeIndexSet c ε x).card : ℝ) / ((activeIndexSet c ε x).card : ℝ) := by
  rw [uniformKernel_def, subordinateScoreKernel_apply]; simp
/-- Singleton evaluation of `uniformKernel`. -/
theorem uniformKernel_singleton [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (x : X) (i : ι)
    [DecidablePred (· ∈ activeIndexSet c ε x)] :
    uniformKernel c ε hcov x {i} =
      if i ∈ activeIndexSet c ε x then (1 : ℝ) / (activeIndexSet c ε x).card else 0 := by
  rw [uniformKernel_def, subordinateScoreKernel_singleton]; simp

/-- For $i \in I_x$, `uniformKernel` assigns singleton mass $1 / |I_x|$. -/
lemma uniformKernel_singleton_of_mem [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} (hcov : IsCover (coverBall c ε)) {x : X} {i : ι}
    (hi : i ∈ activeIndexSet c ε x) :
    uniformKernel c ε hcov x {i} = (1 : ℝ) / (activeIndexSet c ε x).card := by
  classical rw [uniformKernel_singleton, ite_eq_left_iff]; exact fun hnot ↦ False.elim (hnot hi)

/-- For $i \notin I_x$, `uniformKernel` assigns singleton mass $0$. -/
lemma uniformKernel_singleton_of_notMem [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} (hcov : IsCover (coverBall c ε)) {x : X} {i : ι}
    (hi : i ∉ activeIndexSet c ε x) : uniformKernel c ε hcov x {i} = 0 := by
  classical rw [uniformKernel_singleton, ite_eq_right_iff]; exact fun hmem ↦ False.elim (hi hmem)

/-- The uniform-on-support assignment is subordinate to the cover $(c, \varepsilon)$. -/
theorem isSubordinate_uniformKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) :
    IsSubordinate c ε (uniformKernel c ε hcov) := isSubordinate_subordinateScoreKernel c ε _ _ _

/-- The support of `uniformKernel c ε hcov x` equals $I_x$. -/
theorem uniformKernel_support [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (x : X) :
    (uniformKernel c ε hcov x).support = activeIndexSet c ε x :=
  subordinateScoreKernel_support c ε _ _ _ (fun _ _ _ ↦ zero_lt_one) x

/-- Uniform-on-support assignment induced directly by an indexed landmark family. -/
noncomputable def uniformKernelOfLandmark [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hc : IsLandmarkFamily ε c) : X → FinProbMeasure ι :=
  uniformKernel c ε hc.isCover
/-- Unfolding formula for `uniformKernelOfLandmark`. -/
lemma uniformKernelOfLandmark_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hc : IsLandmarkFamily ε c) :
    uniformKernelOfLandmark c ε hc = uniformKernel c ε hc.isCover := rfl
/-- Evaluation of `uniformKernelOfLandmark` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
lemma uniformKernelOfLandmark_apply [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
    (c : ι → X) (ε : ℝ) (hc : IsLandmarkFamily ε c) (x : X) (E : Finset ι) :
    uniformKernelOfLandmark c ε hc x E =
      ((E ∩ activeIndexSet c ε x).card : ℝ) / ((activeIndexSet c ε x).card : ℝ) :=
  uniformKernel_apply c ε hc.isCover x E

/-- Nonnegative weights on a finite set $I$ summing to $1$ have a positive coordinate. -/
lemma exists_pos_of_sum_eq_one {I : Finset ι} {q : ι → ℝ}
    (hq0 : ∀ i ∈ I, 0 ≤ q i) (hq1 : ∑ i ∈ I, q i = 1) : ∃ j ∈ I, 0 < q j := by
  by_contra! hle
  have hsum : ∑ i ∈ I, q i = 0 := Finset.sum_eq_zero fun i hi ↦ le_antisymm (hle i hi) (hq0 i hi)
  linarith

/-- Prescribed-support discrete assignment: assigns $q_i(x)$ for $i \in I_x$ and $0$ for
$i \notin I_x$. -/
noncomputable def prescribedKernel [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (q : X → ι → ℝ) (hq0 : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ q x i)
    (hq1 : ∀ x, ∑ i ∈ activeIndexSet c ε x, q x i = 1) : X → FinProbMeasure ι :=
  subordinateScoreKernel c ε q hq0 fun x ↦ exists_pos_of_sum_eq_one (hq0 x) (hq1 x)
/-- Unfolding formula for `prescribedKernel`. -/
lemma prescribedKernel_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (q : X → ι → ℝ) (hq0 : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ q x i)
    (hq1 : ∀ x, ∑ i ∈ activeIndexSet c ε x, q x i = 1) :
    prescribedKernel c ε q hq0 hq1 =
      subordinateScoreKernel c ε q hq0
        (fun x ↦ exists_pos_of_sum_eq_one (hq0 x) (hq1 x)) := rfl
/-- Evaluation of `prescribedKernel` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
theorem prescribedKernel_apply [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι] (c : ι → X)
    (ε : ℝ) (q : X → ι → ℝ) (hq0 : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ q x i)
    (hq1 : ∀ x, ∑ i ∈ activeIndexSet c ε x, q x i = 1) (x : X) (E : Finset ι) :
    prescribedKernel c ε q hq0 hq1 x E = ∑ i ∈ E ∩ activeIndexSet c ε x, q x i := by
  rw [prescribedKernel_def, subordinateScoreKernel_apply, hq1 x, div_one]
/-- Singleton evaluation of `prescribedKernel`. -/
theorem prescribedKernel_singleton [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (q : X → ι → ℝ) (hq0 : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ q x i)
    (hq1 : ∀ x, ∑ i ∈ activeIndexSet c ε x, q x i = 1) (x : X) (i : ι)
    [DecidablePred (· ∈ activeIndexSet c ε x)] :
    prescribedKernel c ε q hq0 hq1 x {i} = if i ∈ activeIndexSet c ε x then q x i else 0 := by
  rw [prescribedKernel_def, subordinateScoreKernel_singleton, hq1 x, div_one]
/-- Every `prescribedKernel` is subordinate to the cover $(c, \varepsilon)$. -/
theorem isSubordinate_prescribedKernel [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (q : X → ι → ℝ) (hq0 : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ q x i)
    (hq1 : ∀ x, ∑ i ∈ activeIndexSet c ε x, q x i = 1) :
    IsSubordinate c ε (prescribedKernel c ε q hq0 hq1) :=
  isSubordinate_subordinateScoreKernel c ε q _ _

/-- Converse characterization: every subordinate assignment $\kappa$ coincides with
`prescribedKernel` induced by $q_i(x) = \kappa_x(\{i\})$. -/
theorem exists_prescribedKernel_of_isSubordinate [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ) :
    ∃ (q : X → ι → ℝ) (hq0 : ∀ x, ∀ i ∈ activeIndexSet c ε x, 0 ≤ q x i)
      (hq1 : ∀ x, ∑ i ∈ activeIndexSet c ε x, q x i = 1), κ = prescribedKernel c ε q hq0 hq1 := by
  refine ⟨fun x i ↦ κ x {i}, fun x i _ ↦ (κ x).nonneg {i}, hκ.sum_activeIndexSet, ?_⟩
  ext x E
  classical
  rw [prescribedKernel_apply, hκ.prob_eq_sum_activeIndexSet x E]

/-- Witness of a positive radial score at $x \in X$ when $\{C_i\}$ covers $X$ and $\rho > 0$ on
$[0, \varepsilon)$. -/
lemma radial_pos_mem [PseudoMetricSpace X] [Fintype ι] {c : ι → X} {ε : ℝ}
    (hcov : IsCover (coverBall c ε)) {ρ : ℝ → ℝ} (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) (x : X) :
    ∃ j ∈ activeIndexSet c ε x, 0 < ρ (dist x (c j)) :=
  let ⟨j, hj⟩ := activeIndexSet_nonempty_of_isCover hcov x
  ⟨j, hj, hρ1 _ dist_nonneg (by rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp hj)⟩

/-- Localized radial-basis probabilistic assignment induced by $\rho : [0, \infty) \to [0, \infty)$
strictly positive on $[0, \varepsilon)$. -/
noncomputable def radialKernel [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (ρ : ℝ → ℝ) (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) : X → FinProbMeasure ι :=
  subordinateScoreKernel c ε (fun x i ↦ ρ (dist x (c i)))
    (fun _ _ _ ↦ hρ0 _ dist_nonneg) (radial_pos_mem hcov hρ1)
/-- Unfolding formula for `radialKernel`. -/
lemma radialKernel_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (ρ : ℝ → ℝ) (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) :
    radialKernel c ε hcov ρ hρ0 hρ1 =
      subordinateScoreKernel c ε (fun x i ↦ ρ (dist x (c i)))
        (fun _ _ _ ↦ hρ0 _ dist_nonneg) (radial_pos_mem hcov hρ1) := rfl
/-- Evaluation of `radialKernel` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
theorem radialKernel_apply [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (ρ : ℝ → ℝ) (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) (x : X) (E : Finset ι) :
    radialKernel c ε hcov ρ hρ0 hρ1 x E =
      (∑ i ∈ E ∩ activeIndexSet c ε x, ρ (dist x (c i))) /
        (∑ j ∈ activeIndexSet c ε x, ρ (dist x (c j))) := by
  rw [radialKernel_def, subordinateScoreKernel_apply]
/-- Singleton evaluation of `radialKernel`. -/
theorem radialKernel_singleton [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (ρ : ℝ → ℝ) (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) (x : X) (i : ι)
    [DecidablePred (· ∈ activeIndexSet c ε x)] :
    radialKernel c ε hcov ρ hρ0 hρ1 x {i} =
      if i ∈ activeIndexSet c ε x then
        ρ (dist x (c i)) / (∑ j ∈ activeIndexSet c ε x, ρ (dist x (c j)))
      else 0 := by rw [radialKernel_def, subordinateScoreKernel_singleton]
/-- Every localized radial-basis assignment is subordinate to the cover $(c, \varepsilon)$. -/
theorem isSubordinate_radialKernel [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (ρ : ℝ → ℝ) (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) :
    IsSubordinate c ε (radialKernel c ε hcov ρ hρ0 hρ1) :=
  isSubordinate_subordinateScoreKernel c ε _ _ _
/-- The support of `radialKernel c ε hcov ρ ... x` equals $I_x$. -/
theorem radialKernel_support [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (ρ : ℝ → ℝ) (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) (x : X) :
    (radialKernel c ε hcov ρ hρ0 hρ1 x).support = activeIndexSet c ε x :=
  subordinateScoreKernel_support c ε _ _ _
    (fun y j hj ↦ hρ1 _ dist_nonneg (by rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp hj)) x

/-- When $\rho$ is antitone on $[0, \varepsilon)$, nearer active landmarks receive at least as much
probability mass as farther active landmarks. -/
theorem radialKernel_singleton_le_of_antitone [PseudoMetricSpace X] [Fintype ι] {c : ι → X}
    {ε : ℝ} (hcov : IsCover (coverBall c ε)) {ρ : ℝ → ℝ} (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) (hanti : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ < ε → ρ r₂ ≤ ρ r₁)
    {x : X} {i j : ι} (hi : i ∈ activeIndexSet c ε x) (hj : j ∈ activeIndexSet c ε x)
    (hdist : dist x (c i) ≤ dist x (c j)) :
    radialKernel c ε hcov ρ hρ0 hρ1 x {j} ≤ radialKernel c ε hcov ρ hρ0 hρ1 x {i} := by
  classical
  rw [radialKernel_singleton, radialKernel_singleton,
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hi),
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hj)]
  have hden : 0 ≤ ∑ k ∈ activeIndexSet c ε x, ρ (dist x (c k)) :=
    Finset.sum_nonneg fun k _ ↦ hρ0 _ dist_nonneg
  have hjlt : dist x (c j) < ε := by rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp hj
  exact div_le_div_of_nonneg_right (hanti _ _ dist_nonneg hdist hjlt) hden

/-- The Gaussian radial profile $\rho(r) = \exp(-\gamma r^2)$. -/
noncomputable def gaussianProfile (γ r : ℝ) : ℝ := Real.exp (-γ * r ^ 2)
/-- Unfolding formula for `gaussianProfile`. -/
lemma gaussianProfile_def (γ : ℝ) : gaussianProfile γ = fun r ↦ Real.exp (-γ * r ^ 2) := rfl
/-- Evaluation of `gaussianProfile`. -/
@[simp, grind =]
lemma gaussianProfile_apply (γ r : ℝ) : gaussianProfile γ r = Real.exp (-γ * r ^ 2) := rfl
/-- Positivity of `gaussianProfile`. -/
lemma gaussianProfile_pos {ε : ℝ} (γ r : ℝ) (_ : 0 ≤ r) (_ : r < ε) : 0 < gaussianProfile γ r :=
  Real.exp_pos _
/-- Nonnegativity of `gaussianProfile`. -/
lemma gaussianProfile_nonneg (γ r : ℝ) (_ : 0 ≤ r) : 0 ≤ gaussianProfile γ r :=
  (Real.exp_pos _).le
/-- For $\gamma \ge 0$, `gaussianProfile γ` is antitone on $[0, \infty)$. -/
lemma gaussianProfile_antitone {γ : ℝ} (hγ : 0 ≤ γ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    gaussianProfile γ r₂ ≤ gaussianProfile γ r₁ := by
  rw [gaussianProfile_apply, gaussianProfile_apply, Real.exp_le_exp]
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith
  nlinarith

/-- Localized Gaussian radial-basis assignment with profile $\rho(r) = \exp(-\gamma r^2)$. -/
noncomputable def gaussianKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (γ : ℝ) : X → FinProbMeasure ι :=
  radialKernel c ε hcov (gaussianProfile γ) (gaussianProfile_nonneg γ) (gaussianProfile_pos γ)
/-- Unfolding formula for `gaussianKernel`. -/
lemma gaussianKernel_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (γ : ℝ) :
    gaussianKernel c ε hcov γ =
      radialKernel c ε hcov (gaussianProfile γ)
        (gaussianProfile_nonneg γ) (gaussianProfile_pos γ) := rfl
/-- Evaluation of `gaussianKernel` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
theorem gaussianKernel_apply [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (γ : ℝ) (x : X) (E : Finset ι) :
    gaussianKernel c ε hcov γ x E =
      (∑ i ∈ E ∩ activeIndexSet c ε x, Real.exp (-γ * dist x (c i) ^ 2)) /
        (∑ j ∈ activeIndexSet c ε x, Real.exp (-γ * dist x (c j) ^ 2)) := by
  rw [gaussianKernel_def, radialKernel_apply]; simp only [gaussianProfile_apply]
/-- The Gaussian radial-basis assignment is subordinate to the cover $(c, \varepsilon)$. -/
theorem isSubordinate_gaussianKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (γ : ℝ) :
    IsSubordinate c ε (gaussianKernel c ε hcov γ) :=
  isSubordinate_radialKernel c ε hcov (gaussianProfile γ) _ _
/-- The support of `gaussianKernel c ε hcov γ x` equals $I_x$. -/
theorem gaussianKernel_support [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (γ : ℝ) (x : X) :
    (gaussianKernel c ε hcov γ x).support = activeIndexSet c ε x :=
  radialKernel_support c ε hcov (gaussianProfile γ) _ _ x
/-- For $\gamma \ge 0$, `gaussianKernel` gives at least as much mass to nearer landmarks. -/
theorem gaussianKernel_singleton_le_of_dist_le [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} (hcov : IsCover (coverBall c ε)) {γ : ℝ} (hγ : 0 ≤ γ)
    {x : X} {i j : ι} (hi : i ∈ activeIndexSet c ε x) (hj : j ∈ activeIndexSet c ε x)
    (hdist : dist x (c i) ≤ dist x (c j)) :
    gaussianKernel c ε hcov γ x {j} ≤ gaussianKernel c ε hcov γ x {i} :=
  radialKernel_singleton_le_of_antitone hcov _ _
    (fun _ _ hr₁ h12 _ ↦ gaussianProfile_antitone hγ hr₁ h12) hi hj hdist

/-- Bandwidth-parameterized Gaussian assignment with $\gamma = 1 / (2 \sigma^2)$. -/
noncomputable def gaussianBandwidthKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (σ : ℝ) : X → FinProbMeasure ι :=
  gaussianKernel c ε hcov (1 / (2 * σ ^ 2))
/-- Unfolding formula for `gaussianBandwidthKernel`. -/
lemma gaussianBandwidthKernel_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (σ : ℝ) :
    gaussianBandwidthKernel c ε hcov σ = gaussianKernel c ε hcov (1 / (2 * σ ^ 2)) := rfl
/-- Evaluation of `gaussianBandwidthKernel` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
theorem gaussianBandwidthKernel_apply [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (σ : ℝ) (x : X) (E : Finset ι) :
    gaussianBandwidthKernel c ε hcov σ x E =
      (∑ i ∈ E ∩ activeIndexSet c ε x, Real.exp (-(1 / (2 * σ ^ 2)) * dist x (c i) ^ 2)) /
        (∑ j ∈ activeIndexSet c ε x, Real.exp (-(1 / (2 * σ ^ 2)) * dist x (c j) ^ 2)) :=
  gaussianKernel_apply c ε hcov (1 / (2 * σ ^ 2)) x E

/-- The constant-$1$ radial profile $\rho(r) = 1$. -/
def constOneProfile (_ : ℝ) : ℝ := 1
/-- Unfolding formula for `constOneProfile`. -/
lemma constOneProfile_def : constOneProfile = fun _ : ℝ ↦ (1 : ℝ) := rfl
/-- Evaluation of `constOneProfile`. -/
@[simp, grind =] lemma constOneProfile_apply (r : ℝ) : constOneProfile r = 1 := rfl
/-- Nonnegativity of `constOneProfile`. -/
lemma constOneProfile_nonneg (r : ℝ) (_ : 0 ≤ r) : 0 ≤ constOneProfile r := zero_le_one
/-- Positivity of `constOneProfile`. -/
lemma constOneProfile_pos {ε : ℝ} (r : ℝ) (_ : 0 ≤ r) (_ : r < ε) : 0 < constOneProfile r :=
  zero_lt_one

/-- Localized radial-basis assignment with constant profile $\rho(r) = 1$. -/
noncomputable def constOneKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) : X → FinProbMeasure ι :=
  radialKernel c ε hcov constOneProfile constOneProfile_nonneg constOneProfile_pos
/-- Unfolding formula for `constOneKernel`. -/
lemma constOneKernel_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) :
    constOneKernel c ε hcov =
      radialKernel c ε hcov constOneProfile constOneProfile_nonneg constOneProfile_pos := rfl
/-- Evaluation of `constOneKernel` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
theorem constOneKernel_apply [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (x : X) (E : Finset ι) :
    constOneKernel c ε hcov x E =
      ((E ∩ activeIndexSet c ε x).card : ℝ) / ((activeIndexSet c ε x).card : ℝ) := by
  rw [constOneKernel_def, radialKernel_apply]; simp
/-- The constant-$1$ radial-basis assignment recovers `uniformKernel`. -/
theorem constOneKernel_eq_uniformKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) :
    constOneKernel c ε hcov = uniformKernel c ε hcov := by
  ext x E
  classical
  rw [constOneKernel_apply, uniformKernel_apply]

/-- The inverse-distance radial profile $\rho(r) = \frac{1}{r + \alpha}$ for $\alpha > 0$. -/
noncomputable def invDistProfile (α r : ℝ) : ℝ := 1 / (r + α)
/-- Unfolding formula for `invDistProfile`. -/
lemma invDistProfile_def (α : ℝ) : invDistProfile α = fun r ↦ 1 / (r + α) := rfl
/-- Evaluation of `invDistProfile`. -/
@[simp, grind =] lemma invDistProfile_apply (α r : ℝ) : invDistProfile α r = 1 / (r + α) := rfl
/-- For $\alpha > 0$ and $r \ge 0$, `invDistProfile α r` is strictly positive. -/
lemma invDistProfile_pos {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) : 0 < invDistProfile α r := by
  rw [invDistProfile_apply]; positivity
/-- For $\alpha > 0$, `invDistProfile α` is antitone on $[0, \infty)$. -/
lemma invDistProfile_antitone {α : ℝ} (hα : 0 < α) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    invDistProfile α r₂ ≤ invDistProfile α r₁ := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans h12
  rw [invDistProfile_apply, invDistProfile_apply,
    one_div_le_one_div (by positivity) (by positivity)]
  linarith

/-- Localized inverse-distance radial-basis assignment with profile
$\rho(r) = \frac{1}{r + \alpha}$. -/
noncomputable def invDistKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (α : ℝ) (hα : 0 < α) :
    X → FinProbMeasure ι :=
  radialKernel c ε hcov (invDistProfile α)
    (fun _ hr ↦ (invDistProfile_pos hα hr).le) (fun _ hr _ ↦ invDistProfile_pos hα hr)
/-- Unfolding formula for `invDistKernel`. -/
lemma invDistKernel_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (α : ℝ) (hα : 0 < α) :
    invDistKernel c ε hcov α hα =
      radialKernel c ε hcov (invDistProfile α)
        (fun _ hr ↦ (invDistProfile_pos hα hr).le) (fun _ hr _ ↦ invDistProfile_pos hα hr) := rfl
/-- Evaluation of `invDistKernel` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
theorem invDistKernel_apply [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (α : ℝ) (hα : 0 < α)
    (x : X) (E : Finset ι) :
    invDistKernel c ε hcov α hα x E =
      (∑ i ∈ E ∩ activeIndexSet c ε x, 1 / (dist x (c i) + α)) /
        (∑ j ∈ activeIndexSet c ε x, 1 / (dist x (c j) + α)) := by
  rw [invDistKernel_def, radialKernel_apply]; simp only [invDistProfile_apply]
/-- The inverse-distance assignment is subordinate to the cover $(c, \varepsilon)$. -/
theorem isSubordinate_invDistKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (α : ℝ) (hα : 0 < α) :
    IsSubordinate c ε (invDistKernel c ε hcov α hα) :=
  isSubordinate_radialKernel c ε hcov (invDistProfile α) _ _
/-- The support of `invDistKernel c ε hcov α hα x` equals $I_x$. -/
theorem invDistKernel_support [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (α : ℝ) (hα : 0 < α) (x : X) :
    (invDistKernel c ε hcov α hα x).support = activeIndexSet c ε x :=
  radialKernel_support c ε hcov (invDistProfile α) _ _ x
/-- The inverse-distance assignment favors nearer active landmarks. -/
theorem invDistKernel_singleton_le_of_dist_le [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} (hcov : IsCover (coverBall c ε)) {α : ℝ} (hα : 0 < α)
    {x : X} {i j : ι} (hi : i ∈ activeIndexSet c ε x) (hj : j ∈ activeIndexSet c ε x)
    (hdist : dist x (c i) ≤ dist x (c j)) :
    invDistKernel c ε hcov α hα x {j} ≤ invDistKernel c ε hcov α hα x {i} :=
  radialKernel_singleton_le_of_antitone hcov _ _
    (fun _ _ hr₁ h12 _ ↦ invDistProfile_antitone hα hr₁ h12) hi hj hdist

/-- Witness of a positive prior-weighted radial score at $x \in X$. -/
lemma priorRadial_pos_mem [PseudoMetricSpace X] [Fintype ι] {c : ι → X} {ε : ℝ}
    (hcov : IsCover (coverBall c ε)) {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {ρ : ℝ → ℝ} (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) (x : X) :
    ∃ j ∈ activeIndexSet c ε x, 0 < π j * ρ (dist x (c j)) :=
  let ⟨j, hj⟩ := activeIndexSet_nonempty_of_isCover hcov x
  ⟨j, hj, mul_pos (hπ j)
    (hρ1 _ dist_nonneg (by rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp hj))⟩

/-- Prior-weighted localized radial-basis assignment combining ball priors $\pi_i > 0$ with a
radial profile $\rho > 0$ on $[0, \varepsilon)$. -/
noncomputable def priorRadialKernel [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (ρ : ℝ → ℝ)
    (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) : X → FinProbMeasure ι :=
  subordinateScoreKernel c ε (fun x i ↦ π i * ρ (dist x (c i)))
    (fun _ i _ ↦ mul_nonneg (hπ i).le (hρ0 _ dist_nonneg)) (priorRadial_pos_mem hcov hπ hρ1)
/-- Unfolding formula for `priorRadialKernel`. -/
lemma priorRadialKernel_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (ρ : ℝ → ℝ)
    (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) :
    priorRadialKernel c ε hcov π hπ ρ hρ0 hρ1 =
      subordinateScoreKernel c ε (fun x i ↦ π i * ρ (dist x (c i)))
        (fun _ i _ ↦ mul_nonneg (hπ i).le (hρ0 _ dist_nonneg))
        (priorRadial_pos_mem hcov hπ hρ1) := rfl
/-- Evaluation of `priorRadialKernel` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
theorem priorRadialKernel_apply [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι] (c : ι → X)
    (ε : ℝ) (hcov : IsCover (coverBall c ε)) (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (ρ : ℝ → ℝ)
    (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) (x : X) (E : Finset ι) :
    priorRadialKernel c ε hcov π hπ ρ hρ0 hρ1 x E =
      (∑ i ∈ E ∩ activeIndexSet c ε x, π i * ρ (dist x (c i))) /
        (∑ j ∈ activeIndexSet c ε x, π j * ρ (dist x (c j))) := by
  rw [priorRadialKernel_def, subordinateScoreKernel_apply]
/-- Every prior-weighted radial-basis assignment is subordinate to the cover $(c, \varepsilon)$. -/
theorem isSubordinate_priorRadialKernel [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (ρ : ℝ → ℝ)
    (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) :
    IsSubordinate c ε (priorRadialKernel c ε hcov π hπ ρ hρ0 hρ1) :=
  isSubordinate_subordinateScoreKernel c ε _ _ _
/-- The support of `priorRadialKernel c ε hcov π hπ ρ hρ0 hρ1 x` equals $I_x$. -/
theorem priorRadialKernel_support [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (ρ : ℝ → ℝ)
    (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) (x : X) :
    (priorRadialKernel c ε hcov π hπ ρ hρ0 hρ1 x).support = activeIndexSet c ε x :=
  subordinateScoreKernel_support c ε _ _ _
    (fun y j hj ↦ mul_pos (hπ j)
      (hρ1 _ dist_nonneg (by rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp hj))) x

/-- Uniform prior weights $\pi_i = p > 0$ recover the unprioritized `radialKernel`. -/
theorem priorRadialKernel_const_prior [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) {p : ℝ} (hp : 0 < p) (ρ : ℝ → ℝ)
    (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) :
    priorRadialKernel c ε hcov (fun _ ↦ p) (fun _ ↦ hp) ρ hρ0 hρ1 =
      radialKernel c ε hcov ρ hρ0 hρ1 := by
  ext x E
  classical
  rw [priorRadialKernel_apply, radialKernel_apply, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_div_mul_left _ _ hp.ne']

/-- Scaling all prior weights by $t > 0$ leaves `priorRadialKernel` unchanged. -/
theorem priorRadialKernel_smul_prior [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hcov : IsCover (coverBall c ε)) (π : ι → ℝ) (hπ : ∀ i, 0 < π i) {t : ℝ} (ht : 0 < t)
    (ρ : ℝ → ℝ) (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) :
    priorRadialKernel c ε hcov (fun i ↦ t * π i) (fun i ↦ mul_pos ht (hπ i)) ρ hρ0 hρ1 =
      priorRadialKernel c ε hcov π hπ ρ hρ0 hρ1 := by
  ext x E
  classical
  rw [priorRadialKernel_apply, priorRadialKernel_apply]
  have h1 : (∑ i ∈ E ∩ activeIndexSet c ε x, t * π i * ρ (dist x (c i))) =
      t * ∑ i ∈ E ∩ activeIndexSet c ε x, π i * ρ (dist x (c i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ j ∈ activeIndexSet c ε x, t * π j * ρ (dist x (c j))) =
      t * ∑ j ∈ activeIndexSet c ε x, π j * ρ (dist x (c j)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, mul_div_mul_left _ _ ht.ne']

end AssignmentRules

/-! ### 5. Membership Vectors, Membership Matrices, and Cover-Space Equivalence -/

section MembershipMatrices

variable {X ι : Type*}

/-- The membership vector $w(x) = (\kappa_x(\{i\}))_{i \in \iota}$ of $\kappa$ at $x \in X$. -/
def membershipVec [Fintype ι] (κ : X → FinProbMeasure ι) (x : X) (i : ι) : ℝ := κ x {i}
/-- Unfolding formula for `membershipVec`. -/
lemma membershipVec_def [Fintype ι] (κ : X → FinProbMeasure ι) (x : X) :
    membershipVec κ x = fun i ↦ κ x {i} := rfl
/-- Coordinate evaluation of `membershipVec`. -/
@[simp, grind =] lemma membershipVec_apply [Fintype ι] (κ : X → FinProbMeasure ι) (x : X) (i : ι) :
    membershipVec κ x i = κ x {i} := rfl
/-- Every entry of `membershipVec κ x` lies in $[0, 1]$. -/
lemma membershipVec_mem_Icc [Fintype ι] (κ : X → FinProbMeasure ι) (x : X) (i : ι) :
    membershipVec κ x i ∈ Set.Icc 0 1 := (κ x).mem_Icc {i}
/-- The coordinates of `membershipVec κ x` sum to $1$. -/
theorem sum_membershipVec [Fintype ι] (κ : X → FinProbMeasure ι) (x : X) :
    ∑ i : ι, membershipVec κ x i = 1 := (κ x).sum_singleton_univ
/-- Under a subordinate assignment, $w_i(x) = 0$ whenever $x \notin C_i$. -/
theorem membershipVec_eq_zero_of_notMem [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ)
    {x : X} {i : ι} (hx : x ∉ coverBall c ε i) : membershipVec κ x i = 0 := hκ x i hx

/-- The membership vector $w(x)$ bundled as an element of `Convexity.StdSimplex ℝ ι`. -/
noncomputable def membershipSimplex [Fintype ι] (κ : X → FinProbMeasure ι) (x : X) :
    Convexity.StdSimplex ℝ ι := (κ x).toStdSimplex
/-- Unfolding formula for `membershipSimplex`. -/
lemma membershipSimplex_def [Fintype ι] (κ : X → FinProbMeasure ι) (x : X) :
    membershipSimplex κ x = (κ x).toStdSimplex := rfl
/-- Coordinate evaluation of `membershipSimplex κ x`. -/
@[simp, grind =] lemma membershipSimplex_weights_apply [Fintype ι] (κ : X → FinProbMeasure ι)
    (x : X) (i : ι) : (membershipSimplex κ x).weights i = κ x {i} := rfl

/-- The membership matrix $W = (W_{xi})_{x \in X, i \in \iota}$ with entries $W_{xi} = w_i(x)$. -/
def membershipMatrix [Fintype ι] (κ : X → FinProbMeasure ι) : Matrix X ι ℝ :=
  Matrix.of fun x i ↦ κ x {i}
/-- Unfolding formula for `membershipMatrix`. -/
lemma membershipMatrix_def [Fintype ι] (κ : X → FinProbMeasure ι) :
    membershipMatrix κ = Matrix.of fun x i ↦ κ x {i} := rfl
/-- Entrywise evaluation of `membershipMatrix`. -/
@[simp, grind =] lemma membershipMatrix_apply [Fintype ι] (κ : X → FinProbMeasure ι)
    (x : X) (i : ι) : membershipMatrix κ x i = κ x {i} := rfl
/-- Every entry of the membership matrix is nonnegative. -/
lemma membershipMatrix_nonneg [Fintype ι] (κ : X → FinProbMeasure ι) (x : X) (i : ι) :
    0 ≤ membershipMatrix κ x i := (κ x).nonneg {i}
/-- Every row of the membership matrix sums to $1$ ($W$ is row-stochastic). -/
theorem membershipMatrix_row_sum [Fintype ι] (κ : X → FinProbMeasure ι) (x : X) :
    ∑ i : ι, membershipMatrix κ x i = 1 := (κ x).sum_singleton_univ
/-- Under a subordinate assignment, $W_{xi} = 0$ whenever $x \notin C_i$. -/
theorem membershipMatrix_eq_zero_of_notMem [PseudoMetricSpace X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ)
    {x : X} {i : ι} (hx : x ∉ coverBall c ε i) : membershipMatrix κ x i = 0 := hκ x i hx

/-- The ordered membership matrix $W \in \mathbb{R}^{|X| \times |\iota|}$ induced by explicit
enumerations of $X$ and $\iota$. -/
def orderedMembershipMatrix [Fintype X] [Fintype ι]
    (eX : Fin (Fintype.card X) ≃ X) (eι : Fin (Fintype.card ι) ≃ ι)
    (κ : X → FinProbMeasure ι) : Matrix (Fin (Fintype.card X)) (Fin (Fintype.card ι)) ℝ :=
  Matrix.of fun r k ↦ κ (eX r) {eι k}
/-- Unfolding formula for `orderedMembershipMatrix`. -/
lemma orderedMembershipMatrix_def [Fintype X] [Fintype ι]
    (eX : Fin (Fintype.card X) ≃ X) (eι : Fin (Fintype.card ι) ≃ ι) (κ : X → FinProbMeasure ι) :
    orderedMembershipMatrix eX eι κ = Matrix.of fun r k ↦ κ (eX r) {eι k} := rfl
/-- Entrywise evaluation of `orderedMembershipMatrix`. -/
@[simp, grind =]
lemma orderedMembershipMatrix_apply [Fintype X] [Fintype ι]
    (eX : Fin (Fintype.card X) ≃ X) (eι : Fin (Fintype.card ι) ≃ ι)
    (κ : X → FinProbMeasure ι) (r : Fin (Fintype.card X)) (k : Fin (Fintype.card ι)) :
    orderedMembershipMatrix eX eι κ r k = κ (eX r) {eι k} := rfl
/-- Every row of `orderedMembershipMatrix` sums to $1$. -/
theorem orderedMembershipMatrix_row_sum [Fintype X] [Fintype ι]
    (eX : Fin (Fintype.card X) ≃ X) (eι : Fin (Fintype.card ι) ≃ ι)
    (κ : X → FinProbMeasure ι) (r : Fin (Fintype.card X)) :
    ∑ k : Fin (Fintype.card ι), orderedMembershipMatrix eX eι κ r k = 1 :=
  (Equiv.sum_comp eι fun i ↦ κ (eX r) {i}).trans (κ (eX r)).sum_singleton_univ

/-- Canonical bijection between landmark indices $\iota$ and covering balls
$\mathcal{C}_\varepsilon(X)$. -/
noncomputable def ballCoverEquiv [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε)
    (hc : IsLandmarkFamily ε c) : ι ≃ Set.range (coverBall c ε) :=
  Equiv.ofInjective (coverBall c ε) (hc.coverBall_injective hε)
/-- Unfolding formula for `ballCoverEquiv`. -/
lemma ballCoverEquiv_def [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε)
    (hc : IsLandmarkFamily ε c) :
    ballCoverEquiv c ε hε hc = Equiv.ofInjective (coverBall c ε) (hc.coverBall_injective hε) :=
  rfl
/-- Evaluation of `ballCoverEquiv` on landmark index $i$. -/
@[simp, grind =] lemma ballCoverEquiv_apply [PseudoMetricSpace X] (c : ι → X) (ε : ℝ) (hε : 0 < ε)
    (hc : IsLandmarkFamily ε c) (i : ι) :
    ballCoverEquiv c ε hε hc i = ⟨coverBall c ε i, ⟨i, rfl⟩⟩ := rfl

/-- Transport an index-level assignment $\kappa$ to a probability measure on
$\mathcal{C}_\varepsilon(X)$. -/
noncomputable def toCoverBallKernel [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hε : 0 < ε) (hc : IsLandmarkFamily ε c) (κ : X → FinProbMeasure ι) (x : X) :
    FinProbMeasure (Set.range (coverBall c ε)) := (κ x).map (ballCoverEquiv c ε hε hc)
/-- Unfolding formula for `toCoverBallKernel`. -/
lemma toCoverBallKernel_def [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hε : 0 < ε) (hc : IsLandmarkFamily ε c) (κ : X → FinProbMeasure ι) (x : X) :
    toCoverBallKernel c ε hε hc κ x = (κ x).map (ballCoverEquiv c ε hε hc) := rfl
/-- Evaluation of `toCoverBallKernel` on a finite subset of covering balls. -/
@[simp, grind =] lemma toCoverBallKernel_apply [PseudoMetricSpace X] [Fintype ι] (c : ι → X)
    (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c) (κ : X → FinProbMeasure ι) (x : X)
    (E : Finset (Set.range (coverBall c ε))) :
    toCoverBallKernel c ε hε hc κ x E = (κ x).map (ballCoverEquiv c ε hε hc) E := rfl

/-- Evaluating `toCoverBallKernel` at the singleton $\{C_i\}$ recovers $\kappa_x(\{i\})$. -/
theorem toCoverBallKernel_singleton [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hε : 0 < ε) (hc : IsLandmarkFamily ε c) (κ : X → FinProbMeasure ι) (x : X) (i : ι) :
    toCoverBallKernel c ε hε hc κ x {⟨coverBall c ε i, ⟨i, rfl⟩⟩} = κ x {i} := by
  rw [toCoverBallKernel_def]
  have hmap := FinProbMeasure.map_equiv_singleton (ballCoverEquiv c ε hε hc) (κ x)
    ⟨coverBall c ε i, ⟨i, rfl⟩⟩
  rw [ballCoverEquiv_def, Equiv.ofInjective_symm_apply] at hmap
  exact hmap

/-- Under a subordinate assignment, `toCoverBallKernel` vanishes on balls not containing $x$. -/
theorem toCoverBallKernel_eq_zero_of_notMem [PseudoMetricSpace X] [Fintype ι] (c : ι → X) (ε : ℝ)
    (hε : 0 < ε) (hc : IsLandmarkFamily ε c) {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ)
    (x : X) (C : Set.range (coverBall c ε)) (hxC : x ∉ (C : Set X)) :
    toCoverBallKernel c ε hε hc κ x {C} = 0 := by
  rcases C with ⟨U, i, rfl⟩; rw [toCoverBallKernel_singleton]; exact hκ x i hxC

end MembershipMatrices

/-! ### 6. Concrete Non-Vacuity and Worked-Example Witnesses -/

section ConcreteWitnesses

/-- The three-point metric dataset $X = \{0, 1, 2\} \subseteq \mathbb{R}$. -/
abbrev SampleSpace : Type := ↥({(0 : ℝ), 1, 2} : Finset ℝ)

/-- Point $0 \in X$. -/ def sampleZero : SampleSpace := ⟨0, by simp⟩
/-- Point $1 \in X$. -/ def sampleOne : SampleSpace := ⟨1, by simp⟩
/-- Point $2 \in X$. -/ def sampleTwo : SampleSpace := ⟨2, by simp⟩

private lemma sample_dist (x y : SampleSpace) : dist x y = |(x : ℝ) - (y : ℝ)| := rfl

/-- Two-landmark family $c_0 = 0$, $c_1 = 2$ in $X = \{0, 1, 2\}$. -/
def sampleLandmarks : Fin 2 → SampleSpace | ⟨0, _⟩ => sampleZero | ⟨1, _⟩ => sampleTwo
/-- Unfolding formula for `sampleLandmarks`. -/
lemma sampleLandmarks_def :
    sampleLandmarks = fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => sampleZero | ⟨1, _⟩ => sampleTwo :=
  rfl
/-- Evaluation of `sampleLandmarks` at index $0$. -/
@[simp, grind =] lemma sampleLandmarks_zero : sampleLandmarks 0 = sampleZero := rfl
/-- Evaluation of `sampleLandmarks` at index $1$. -/
@[simp, grind =] lemma sampleLandmarks_one : sampleLandmarks 1 = sampleTwo := rfl

/-- `sampleLandmarks` is a $2$-net landmark family on $X = \{0, 1, 2\}$. -/
theorem isLandmarkFamily_sample : IsLandmarkFamily 2 sampleLandmarks := by
  refine ⟨fun i j hij ↦ ?_, fun x ↦ ?_, fun n₁ hn₁ n₂ hn₂ hne ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [sampleZero, sampleTwo]
  · rcases x with ⟨r, hr⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨sampleZero, ⟨0, rfl⟩, by rw [sample_dist]; norm_num [sampleZero]⟩
    · exact ⟨sampleZero, ⟨0, rfl⟩, by rw [sample_dist]; norm_num [sampleZero]⟩
    · exact ⟨sampleTwo, ⟨1, rfl⟩, by rw [sample_dist]; norm_num [sampleTwo]⟩
  · rcases hn₁ with ⟨i, rfl⟩; rcases hn₂ with ⟨j, rfl⟩; fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · rw [sample_dist]; norm_num [sampleZero, sampleTwo]
    · rw [sample_dist]; norm_num [sampleZero, sampleTwo]
    · exact False.elim (hne rfl)

/-- In the Ball Mapper graph of $X = \{0, 1, 2\}$ at radius $\varepsilon = 2$, landmarks $0$ and $1$
are adjacent via $1 \in B(0, 2) \cap B(2, 2)$. -/
theorem ballMapperGraph_sample_adj : (ballMapperGraph sampleLandmarks 2 zero_lt_two).Adj 0 1 := by
  rw [ballMapperGraph_adj_iff_exists]; refine ⟨by decide, sampleOne, ?_, ?_⟩
  · rw [sample_dist]; norm_num [sampleZero, sampleOne]
  · rw [sample_dist]; norm_num [sampleTwo, sampleOne]

/-- Active index sets in the three-point worked example: $I_0 = \{0\}$, $I_1 = \{0, 1\}$, and
$I_2 = \{1\}$. -/
theorem sample_activeIndexSets :
    activeIndexSet sampleLandmarks 2 sampleZero = {0} ∧
      activeIndexSet sampleLandmarks 2 sampleOne = {0, 1} ∧
      activeIndexSet sampleLandmarks 2 sampleTwo = {1} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [sample_dist, sampleZero, sampleOne, sampleTwo]; norm_num

/-- Under the uniform-on-support rule on $X = \{0, 1, 2\}$ with landmarks $\{0, 2\}$ and radius
$\varepsilon = 2$, the membership matrix rows are $(1, 0)$, $(1/2, 1/2)$, and $(0, 1)$. -/
theorem sampleUniformMatrix_entries :
    let W := membershipMatrix (uniformKernelOfLandmark sampleLandmarks 2 isLandmarkFamily_sample)
    W sampleZero 0 = 1 ∧ W sampleZero 1 = 0 ∧ W sampleOne 0 = 1 / 2 ∧
      W sampleOne 1 = 1 / 2 ∧ W sampleTwo 0 = 0 ∧ W sampleTwo 1 = 1 := by
  have hI := sample_activeIndexSets; have hcov := isLandmarkFamily_sample.isCover
  have hcard : (activeIndexSet sampleLandmarks 2 sampleOne).card = 2 := by rw [hI.2.1]; decide
  refine ⟨by simp [uniformKernelOfLandmark_def, hI.1], by simp [uniformKernelOfLandmark_def, hI.1],
    ?_, ?_, by simp [uniformKernelOfLandmark_def, hI.2.2],
    by simp [uniformKernelOfLandmark_def, hI.2.2]⟩
  · rw [membershipMatrix_apply, uniformKernelOfLandmark_def, uniformKernel_singleton_of_mem hcov
      (by rw [hI.2.1]; simp), hcard]; norm_num
  · rw [membershipMatrix_apply, uniformKernelOfLandmark_def, uniformKernel_singleton_of_mem hcov
      (by rw [hI.2.1]; simp), hcard]; norm_num

/-- Negative non-vacuity witness: $\{0, 1\} \subseteq X$ is not a $2$-net because
$d(0, 1) = 1 < 2$. -/
theorem not_isEpsilonNet_sample_zero_one :
    ¬ IsEpsilonNet 2 ({sampleZero, sampleOne} : Set SampleSpace) := by
  rintro ⟨_, hsep⟩
  have hne : sampleZero ≠ sampleOne := by
    intro h; have hv := congrArg Subtype.val h; simp [sampleZero, sampleOne] at hv
  have hle := hsep sampleZero (by simp) sampleOne (by simp) hne
  rw [sample_dist] at hle; norm_num [sampleZero, sampleOne] at hle

/-- Negative non-vacuity witness: assigning uniform mass $(1/2, 1/2)$ to every point is not
subordinate to `sampleLandmarks` at radius $2$, because $0 \notin B(2, 2)$. -/
theorem not_isSubordinate_sample_constant_half :
    ¬ IsSubordinate sampleLandmarks 2
      (fun _ : SampleSpace ↦ FinProbMeasure.ofWeights (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        (fun _ ↦ by norm_num) (by norm_num)) := by
  intro hsub
  have h0 := hsub sampleZero 1 (by
    rw [mem_coverBall_iff, sampleLandmarks_one, sample_dist]; norm_num [sampleTwo, sampleZero])
  simp at h0

end ConcreteWitnesses

end Papers.arxiv_2608_11397
