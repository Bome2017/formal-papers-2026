module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Keith-Norambuena, "An
   Information-Geometric Justification for Composite Coherence in Event-Based Narrative
   Extraction", arXiv:2606.29118 (v1), https://arxiv.org/abs/2606.29118v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.HyperplaneSeparation
public import PaperLib.Geometry.Sphere.VoronoiComparison
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.FisherInformation.FisherRao.Basic
public import PaperLib.InformationTheory.KullbackLeibler.FiniteJensenShannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2606_29118.Combinators

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Information-Theoretic Connections and Channel Primitives

Canonical angular and topic channel definitions (`angularDist`, `angularSim`, `topicSim`,
`compositeCoherence`), continuity of the base-2 Jensen–Shannon topic channel, and Section 6
information-theoretic connections from arXiv:2606.29118v1, all proved under standard Lean axioms:

- **Information hierarchy (Proposition `prop:dpi`)**: Data processing inequality along the
  deterministic measurable pipeline $e_i \mapsto \mathrm{UMAP}(e_i) \mapsto
  \mathrm{HDBSCAN}(\mathrm{UMAP}(e_i))$.
- **Scale complementarity (Remark `def:complementarity`)**: Normalized mutual information
  `normalizedMutualInfoRV`, `HasScaleSeparation`, `IsCompositeInformative`, and
  `ExhibitsScaleComplementarity`, with composite-informativeness proofs for `coherenceGM` and
  `compositeCoherence` plus a concrete joint realization.
- **Angular SimHash collision probability (Proposition `prop:simhash`)**: Exact identification of
  angular similarity with random hyperplane sign-collision probability under any orthogonally
  invariant probability law assigning zero mass to the origin (specialized to `stdGaussian` and
  `uniformSphereMeasure`).
- **Topic mutual information & topic cost (Proposition `prop:jsd-mi`, Corollary `cor:topic-cost`)**:
  Explicit construction of the $\mathrm{Bernoulli}(1/2)$ mixture joint measure
  `mixtureJointMeasure p q` on $\iota \times \mathrm{Bool}$, exact proof that
  $I(X; Z) = D_{\mathrm{JS}}(p, q)$, base-2 $[0, 1]$ bounds with equality characterizations, and
  strict monotonicity and divergence of the topic cost $-\log(1 - \sqrt{I})$ on $[0, 1)$.

## Source correspondence

In `coherence_metric_paper_arxiv.tex` (`arXiv:2606.29118v1`):
- Section 2.2: `angularDist`, `ambientAngularDist`, `angularSim`,
  `ambientAngularSim`, `topicSim`, `compositeCoherence`.
- Section 6.1: `information_hierarchy_dpi`,
  `normalizedMutualInfoRV`, `IsCompositeInformative`, `HasScaleSeparation`,
  `ExhibitsScaleComplementarity`, `coherenceGM_compositeInformative`,
  `compositeCoherence_not_function_of_channel`.
- Section 6.2:
  `simhash_collision_prob`, `simhash_collision_prob_sphere`, `simhash_collision_prob_stdGaussian`,
  `simhash_collision_prob_uniformSphere`, `mixtureJointMeasure`,
  `mutualInfo_mixtureJointMeasure_eq_ofReal_finiteJSD`, `finiteJSDBase2_eq_mutualInfoBase2`,
  `topicCostOfMI`, `neg_log_topicSim_eq_topicCostOfMI`, `strictMonoOn_topicCostOfMI`,
  `tendsto_topicCostOfMI_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Filter Finset MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_29118

/-! ### Section 1: Canonical Channel Definitions and Continuity -/

section Channels

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Geodesic angular distance on the unit sphere $\mathbb{S} \subseteq E$. -/
def angularDist (u v : Metric.sphere (0 : E) 1) : ℝ := Metric.sphericalDist u v

theorem angularDist_def (u v : Metric.sphere (0 : E) 1) :
    angularDist u v = Metric.sphericalDist u v := (rfl)

@[simp, grind =]
theorem angularDist_self (u : Metric.sphere (0 : E) 1) : angularDist u u = 0 :=
  Metric.sphericalDist_self u

theorem angularDist_comm (u v : Metric.sphere (0 : E) 1) :
    angularDist u v = angularDist v u :=
  Metric.sphericalDist_comm u v

theorem angularDist_nonneg (u v : Metric.sphere (0 : E) 1) : 0 ≤ angularDist u v :=
  Metric.sphericalDist_nonneg u v

theorem angularDist_le_pi (u v : Metric.sphere (0 : E) 1) : angularDist u v ≤ Real.pi :=
  Metric.sphericalDist_le_pi u v

@[simp]
theorem angularDist_eq_zero_iff (u v : Metric.sphere (0 : E) 1) :
    angularDist u v = 0 ↔ u = v :=
  Metric.sphericalDist_eq_zero_iff u v

theorem angularDist_triangle (u v w : Metric.sphere (0 : E) 1) :
    angularDist u w ≤ angularDist u v + angularDist v w :=
  Metric.sphericalDist_triangle u v w

/-- Ambient unoriented angular distance $\arccos(\langle u, v \rangle / (\|u\|\|v\|))$ on $E$. -/
def ambientAngularDist (u v : E) : ℝ := InnerProductGeometry.angle u v

theorem ambientAngularDist_def (u v : E) :
    ambientAngularDist u v = InnerProductGeometry.angle u v := (rfl)

theorem ambientAngularDist_comm (u v : E) :
    ambientAngularDist u v = ambientAngularDist v u :=
  InnerProductGeometry.angle_comm u v

theorem ambientAngularDist_nonneg (u v : E) : 0 ≤ ambientAngularDist u v :=
  InnerProductGeometry.angle_nonneg u v

theorem ambientAngularDist_le_pi (u v : E) : ambientAngularDist u v ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi u v

theorem ambientAngularDist_coe_sphere (u v : Metric.sphere (0 : E) 1) :
    ambientAngularDist (u : E) (v : E) = angularDist u v :=
  (Metric.sphericalDist_eq_angle u v).symm

/-- Normalized angular similarity $A(u, v) = 1 - d_{\mathrm{ang}}(u, v) / \pi$ on the unit
sphere. -/
def angularSim (u v : Metric.sphere (0 : E) 1) : ℝ := 1 - angularDist u v / Real.pi

theorem angularSim_def (u v : Metric.sphere (0 : E) 1) :
    angularSim u v = 1 - angularDist u v / Real.pi := (rfl)

/-- Ambient angular similarity $A(u, v) = 1 - \theta(u, v) / \pi$ on $E$. -/
def ambientAngularSim (u v : E) : ℝ := 1 - ambientAngularDist u v / Real.pi

theorem ambientAngularSim_def (u v : E) :
    ambientAngularSim u v = 1 - ambientAngularDist u v / Real.pi := (rfl)

theorem ambientAngularSim_coe_sphere (u v : Metric.sphere (0 : E) 1) :
    ambientAngularSim (u : E) (v : E) = angularSim u v := by
  rw [ambientAngularSim_def, angularSim_def, ambientAngularDist_coe_sphere]

theorem angularSim_comm (u v : Metric.sphere (0 : E) 1) : angularSim u v = angularSim v u := by
  rw [angularSim_def, angularDist_comm, ← angularSim_def]

theorem ambientAngularSim_comm (u v : E) :
    ambientAngularSim u v = ambientAngularSim v u := by
  rw [ambientAngularSim_def, ambientAngularDist_comm, ← ambientAngularSim_def]

@[simp, grind =]
theorem angularSim_self (u : Metric.sphere (0 : E) 1) : angularSim u u = 1 := by
  simp [angularSim_def]

theorem angularSim_neg_right (u v : Metric.sphere (0 : E) 1) :
    angularSim u (-v) = 1 - angularSim u v := by
  rw [angularSim_def, angularSim_def, angularDist_def, Metric.sphericalDist_neg_right,
    ← angularDist_def, sub_div, div_self Real.pi_ne_zero]

theorem angularSim_mem_Icc (u v : Metric.sphere (0 : E) 1) :
    angularSim u v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [angularSim_def, Set.mem_Icc]
  have h0 : 0 ≤ angularDist u v := angularDist_nonneg u v
  have hpi : angularDist u v ≤ Real.pi := angularDist_le_pi u v
  constructor
  · linarith [(div_le_one Real.pi_pos).mpr hpi]
  · linarith [div_nonneg h0 Real.pi_pos.le]

theorem ambientAngularSim_mem_Icc (u v : E) : ambientAngularSim u v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ambientAngularSim_def, Set.mem_Icc]
  have h0 : 0 ≤ ambientAngularDist u v := ambientAngularDist_nonneg u v
  have hpi : ambientAngularDist u v ≤ Real.pi := ambientAngularDist_le_pi u v
  constructor
  · linarith [(div_le_one Real.pi_pos).mpr hpi]
  · linarith [div_nonneg h0 Real.pi_pos.le]

theorem angularSim_eq_one_iff (u v : Metric.sphere (0 : E) 1) :
    angularSim u v = 1 ↔ u = v := by
  rw [angularSim_def, sub_eq_self, div_eq_zero_iff, or_iff_left Real.pi_ne_zero,
    angularDist_eq_zero_iff]

theorem angularSim_eq_zero_iff (u v : Metric.sphere (0 : E) 1) :
    angularSim u v = 0 ↔ u = -v := by
  rw [angularSim_def, sub_eq_zero, eq_comm, div_eq_one_iff_eq Real.pi_ne_zero]
  have hpi : angularDist u v = Real.pi ↔ angularDist u (-v) = 0 := by
    rw [angularDist_def, angularDist_def, Metric.sphericalDist_neg_right,
      sub_eq_zero, eq_comm]
  rw [hpi, angularDist_eq_zero_iff]

theorem continuous_angularDist :
    Continuous (fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
      angularDist p.1 p.2) := by
  simpa only [angularDist_def] using Metric.continuous_sphericalDist (E := E)

theorem continuous_angularSim :
    Continuous (fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
      angularSim p.1 p.2) := by
  simp only [angularSim_def]
  exact continuous_const.sub (continuous_angularDist.div_const Real.pi)

variable [Fintype ι]

/-- Topic similarity $T(p, q) = 1 - d_{\mathrm{JS}, 2}(p, q)$ on the probability simplex
`InformationTheory.ProbSimplex ι`. -/
def topicSim (p q : InformationTheory.ProbSimplex ι) : ℝ :=
  1 - InformationTheory.finiteJSDistBase2 p q

theorem topicSim_def (p q : InformationTheory.ProbSimplex ι) :
    topicSim p q = 1 - InformationTheory.finiteJSDistBase2 p q := (rfl)

theorem topicSim_comm (p q : InformationTheory.ProbSimplex ι) :
    topicSim p q = topicSim q p := by
  rw [topicSim_def, InformationTheory.finiteJSDistBase2_comm, ← topicSim_def]

@[simp, grind =]
theorem topicSim_self (p : InformationTheory.ProbSimplex ι) : topicSim p p = 1 := by
  simp [topicSim_def]

theorem topicSim_mem_Icc (p q : InformationTheory.ProbSimplex ι) :
    topicSim p q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [topicSim_def, Set.mem_Icc]
  exact ⟨sub_nonneg.mpr (InformationTheory.finiteJSDistBase2_le_one p q),
    sub_le_self _ (InformationTheory.finiteJSDistBase2_nonneg p q)⟩

theorem topicSim_eq_one_iff (p q : InformationTheory.ProbSimplex ι) :
    topicSim p q = 1 ↔ p = q := by
  rw [topicSim_def, sub_eq_self, InformationTheory.finiteJSDistBase2_eq_zero_iff]

theorem topicSim_eq_zero_iff (p q : InformationTheory.ProbSimplex ι) :
    topicSim p q = 0 ↔ ∀ i : ι, p.weights i * q.weights i = 0 := by
  rw [topicSim_def, sub_eq_zero, eq_comm,
    show InformationTheory.finiteJSDistBase2 p q = 1 ↔
        InformationTheory.finiteJSDBase2 p q = 1 from by
      refine ⟨fun h ↦ ?_, fun h ↦ by
        rw [InformationTheory.finiteJSDistBase2_def, h, Real.sqrt_one]⟩
      rw [← InformationTheory.sq_finiteJSDistBase2, h, one_pow],
    InformationTheory.finiteJSDBase2_eq_one_iff]

theorem continuous_finiteJSD :
    Continuous (fun pq : InformationTheory.ProbSimplex ι × InformationTheory.ProbSimplex ι ↦
      InformationTheory.finiteJSD pq.1 pq.2) := by
  simp only [InformationTheory.finiteJSD_def]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hf : Continuous (fun pq : InformationTheory.ProbSimplex ι ×
      InformationTheory.ProbSimplex ι ↦ (pq.1.weights i, pq.2.weights i)) :=
    ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).prodMk
      ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd)
  exact InformationTheory.continuousOn_finiteJSKernel.comp_continuous hf fun pq ↦
    ⟨pq.1.weights_nonneg i, pq.2.weights_nonneg i⟩

theorem continuous_finiteJSDBase2 :
    Continuous (fun pq : InformationTheory.ProbSimplex ι × InformationTheory.ProbSimplex ι ↦
      InformationTheory.finiteJSDBase2 pq.1 pq.2) := by
  simpa only [InformationTheory.finiteJSDBase2_def] using
    (continuous_finiteJSD (ι := ι)).div_const (Real.log 2)

theorem continuous_finiteJSDistBase2 :
    Continuous (fun pq : InformationTheory.ProbSimplex ι × InformationTheory.ProbSimplex ι ↦
      InformationTheory.finiteJSDistBase2 pq.1 pq.2) := by
  simpa only [InformationTheory.finiteJSDistBase2_def] using
    (continuous_finiteJSDBase2 (ι := ι)).sqrt

theorem continuous_topicSim :
    Continuous (fun pq : InformationTheory.ProbSimplex ι × InformationTheory.ProbSimplex ι ↦
      topicSim pq.1 pq.2) := by
  rw [show (fun pq : InformationTheory.ProbSimplex ι × InformationTheory.ProbSimplex ι ↦
      topicSim pq.1 pq.2) =
      fun pq ↦ 1 - InformationTheory.finiteJSDistBase2 pq.1 pq.2 from funext fun _ ↦ rfl]
  exact continuous_const.sub (continuous_finiteJSDistBase2 (ι := ι))

/-- Composite coherence $C_{\mathrm{GM}} = \sqrt{A \cdot T}$ on the product
$\mathbb{S} \times \Delta_\iota$. -/
def compositeCoherence (u₁ u₂ : Metric.sphere (0 : E) 1)
    (p₁ p₂ : InformationTheory.ProbSimplex ι) : ℝ :=
  coherenceGM (angularSim u₁ u₂) (topicSim p₁ p₂)

theorem compositeCoherence_def (u₁ u₂ : Metric.sphere (0 : E) 1)
    (p₁ p₂ : InformationTheory.ProbSimplex ι) :
    compositeCoherence u₁ u₂ p₁ p₂ = coherenceGM (angularSim u₁ u₂) (topicSim p₁ p₂) := (rfl)

theorem compositeCoherence_comm (u₁ u₂ : Metric.sphere (0 : E) 1)
    (p₁ p₂ : InformationTheory.ProbSimplex ι) :
    compositeCoherence u₁ u₂ p₁ p₂ = compositeCoherence u₂ u₁ p₂ p₁ := by
  rw [compositeCoherence_def, angularSim_comm, topicSim_comm, ← compositeCoherence_def]

@[simp, grind =]
theorem compositeCoherence_self (u : Metric.sphere (0 : E) 1)
    (p : InformationTheory.ProbSimplex ι) : compositeCoherence u u p p = 1 := by
  simp [compositeCoherence_def]

theorem compositeCoherence_mem_Icc (u₁ u₂ : Metric.sphere (0 : E) 1)
    (p₁ p₂ : InformationTheory.ProbSimplex ι) :
    compositeCoherence u₁ u₂ p₁ p₂ ∈ Set.Icc (0 : ℝ) 1 :=
  coherenceGM_mem_Icc (angularSim_mem_Icc u₁ u₂) (topicSim_mem_Icc p₁ p₂)

theorem compositeCoherence_nonneg (u₁ u₂ : Metric.sphere (0 : E) 1)
    (p₁ p₂ : InformationTheory.ProbSimplex ι) :
    0 ≤ compositeCoherence u₁ u₂ p₁ p₂ :=
  (compositeCoherence_mem_Icc u₁ u₂ p₁ p₂).1

theorem compositeCoherence_le_one (u₁ u₂ : Metric.sphere (0 : E) 1)
    (p₁ p₂ : InformationTheory.ProbSimplex ι) :
    compositeCoherence u₁ u₂ p₁ p₂ ≤ 1 :=
  (compositeCoherence_mem_Icc u₁ u₂ p₁ p₂).2

theorem compositeCoherence_eq_zero_iff (u₁ u₂ : Metric.sphere (0 : E) 1)
    (p₁ p₂ : InformationTheory.ProbSimplex ι) :
    compositeCoherence u₁ u₂ p₁ p₂ = 0 ↔ angularSim u₁ u₂ = 0 ∨ topicSim p₁ p₂ = 0 :=
  coherenceGM_eq_zero_iff (angularSim_mem_Icc u₁ u₂).1 (topicSim_mem_Icc p₁ p₂).1

end Channels

/-! ### Section 2: Information Hierarchy (Proposition `prop:dpi`) -/

section DataProcessingHierarchy

/-- **Information hierarchy (Proposition `prop:dpi`)**: along any deterministic measurable
reduction pipeline $e_i \mapsto \tilde{e}_i = \mathrm{UMAP}(e_i) \mapsto \hat{e}_i =
\mathrm{HDBSCAN}(\tilde{e}_i)$, pairwise mutual information satisfies
$I(\hat{e}_i; \hat{e}_j) \le I(\tilde{e}_i; \tilde{e}_j) \le I(e_i; e_j)$. -/
theorem information_hierarchy_dpi
    {Ω E R S : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace R] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {e₁ e₂ : Ω → E} (he₁ : AEMeasurable e₁ P) (he₂ : AEMeasurable e₂ P)
    {umap : E → R} (humap : Measurable umap)
    {hdbscan : R → S} (hhdbscan : Measurable hdbscan) :
    InformationTheory.mutualInfoRV (hdbscan ∘ umap ∘ e₁) (hdbscan ∘ umap ∘ e₂) P ≤
        InformationTheory.mutualInfoRV (umap ∘ e₁) (umap ∘ e₂) P ∧
      InformationTheory.mutualInfoRV (umap ∘ e₁) (umap ∘ e₂) P ≤
        InformationTheory.mutualInfoRV e₁ e₂ P :=
  ⟨InformationTheory.mutualInfoRV_comp_le
      (humap.aemeasurable.comp_aemeasurable he₁)
      (humap.aemeasurable.comp_aemeasurable he₂) hhdbscan hhdbscan,
    InformationTheory.mutualInfoRV_comp_le he₁ he₂ humap humap⟩

/-- End-to-end contraction $I(\hat{e}_i; \hat{e}_j) \le I(e_i; e_j)$ across the UMAP and HDBSCAN
stages. -/
theorem information_hierarchy_dpi_trans
    {Ω E R S : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace R] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {e₁ e₂ : Ω → E} (he₁ : AEMeasurable e₁ P) (he₂ : AEMeasurable e₂ P)
    {umap : E → R} (humap : Measurable umap)
    {hdbscan : R → S} (hhdbscan : Measurable hdbscan) :
    InformationTheory.mutualInfoRV (hdbscan ∘ umap ∘ e₁) (hdbscan ∘ umap ∘ e₂) P ≤
      InformationTheory.mutualInfoRV e₁ e₂ P :=
  have h := information_hierarchy_dpi he₁ he₂ humap hhdbscan
  h.1.trans h.2

end DataProcessingHierarchy

/-! ### Section 3: Scale Complementarity and Composite Informativeness
(Remark `def:complementarity`) -/

section ScaleComplementarity

/-- Normalized mutual information $\mathrm{NMI}(U, V) = \frac{2 I(U; V)}{H(U) + H(V)}$ for
discrete/binned channels $U, V$, defaulting to $0$ when both marginal entropies vanish. -/
def normalizedMutualInfoRV {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) : ℝ :=
  if InformationTheory.shannonEntropyRVReal U P +
      InformationTheory.shannonEntropyRVReal V P = 0 then 0
  else 2 * (InformationTheory.mutualInfoRV U V P).toReal /
    (InformationTheory.shannonEntropyRVReal U P +
      InformationTheory.shannonEntropyRVReal V P)

theorem normalizedMutualInfoRV_def {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) :
    normalizedMutualInfoRV U V P =
      if InformationTheory.shannonEntropyRVReal U P +
          InformationTheory.shannonEntropyRVReal V P = 0 then 0
      else 2 * (InformationTheory.mutualInfoRV U V P).toReal /
        (InformationTheory.shannonEntropyRVReal U P +
          InformationTheory.shannonEntropyRVReal V P) := (rfl)

theorem normalizedMutualInfoRV_nonneg {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) {P : Measure Ω} [IsProbabilityMeasure P] :
    0 ≤ normalizedMutualInfoRV U V P := by
  rw [normalizedMutualInfoRV_def]
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
      (add_nonneg (InformationTheory.shannonEntropyReal_nonneg _)
        (InformationTheory.shannonEntropyReal_nonneg _))

theorem normalizedMutualInfoRV_le_one {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    normalizedMutualInfoRV U V P ≤ 1 := by
  rw [normalizedMutualInfoRV_def]
  split_ifs with hsum
  · exact zero_le_one
  · have hHU : 0 ≤ InformationTheory.shannonEntropyRVReal U P :=
      InformationTheory.shannonEntropyReal_nonneg _
    have hHV : 0 ≤ InformationTheory.shannonEntropyRVReal V P :=
      InformationTheory.shannonEntropyReal_nonneg _
    have hsum_pos : 0 < InformationTheory.shannonEntropyRVReal U P +
        InformationTheory.shannonEntropyRVReal V P :=
      lt_of_le_of_ne (add_nonneg hHU hHV) (Ne.symm hsum)
    have hleU : (InformationTheory.mutualInfoRV U V P).toReal ≤
        InformationTheory.shannonEntropyRVReal U P := by
      rw [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV]
      linarith [InformationTheory.condEntropyRVReal_nonneg U V P]
    have hleV : (InformationTheory.mutualInfoRV U V P).toReal ≤
        InformationTheory.shannonEntropyRVReal V P := by
      rw [InformationTheory.mutualInfoRV_comm hU hV,
        InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV hU]
      linarith [InformationTheory.condEntropyRVReal_nonneg V U P]
    exact (div_le_one hsum_pos).mpr (by linarith)

/-- Composite informativeness (Remark `def:complementarity`, condition 3): on $[0, 1]^2$,
`F` is not a function of its first argument alone nor of its second argument alone. -/
def IsCompositeInformative (F : ℝ → ℝ → ℝ) : Prop :=
  (¬ ∃ φ : ℝ → ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t = φ a) ∧
    (¬ ∃ ψ : ℝ → ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t = ψ t)

theorem isCompositeInformative_def (F : ℝ → ℝ → ℝ) :
    IsCompositeInformative F =
      ((¬ ∃ φ : ℝ → ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t = φ a) ∧
        (¬ ∃ ψ : ℝ → ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t = ψ t)) :=
  (rfl)

@[simp]
theorem isCompositeInformative_iff (F : ℝ → ℝ → ℝ) :
    IsCompositeInformative F ↔
      (¬ ∃ φ : ℝ → ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t = φ a) ∧
        (¬ ∃ ψ : ℝ → ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t = ψ t) :=
  Iff.rfl

/-- Scale separation (Remark `def:complementarity`, condition 2): the topic channel `T` factors
through a measurable many-to-one compression `compr : E → S` from `A`'s representation space `E`,
collapsing pairs that `A` still distinguishes. -/
def HasScaleSeparation {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    (A T : E → E → ℝ) (compr : E → S) : Prop :=
  Measurable compr ∧ (∃ x y : E, compr x = compr y ∧ A x y < A x x) ∧
    ∃ T_coarse : S → S → ℝ, ∀ x y : E, T x y = T_coarse (compr x) (compr y)

theorem hasScaleSeparation_def {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    (A T : E → E → ℝ) (compr : E → S) :
    HasScaleSeparation A T compr =
      (Measurable compr ∧ (∃ x y : E, compr x = compr y ∧ A x y < A x x) ∧
        ∃ T_coarse : S → S → ℝ, ∀ x y : E, T x y = T_coarse (compr x) (compr y)) := (rfl)

theorem HasScaleSeparation.not_injective {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    {A T : E → E → ℝ} {compr : E → S} (h : HasScaleSeparation A T compr) :
    ¬ Function.Injective compr := by
  intro hinj
  obtain ⟨x, y, hcompr, hlt⟩ := h.2.1
  rw [hinj hcompr] at hlt
  exact lt_irrefl _ hlt

theorem HasScaleSeparation.mutualInfoRV_le {Ω E S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {A T : E → E → ℝ} {compr : E → S} (h : HasScaleSeparation A T compr)
    {e₁ e₂ : Ω → E} (he₁ : AEMeasurable e₁ P) (he₂ : AEMeasurable e₂ P) :
    InformationTheory.mutualInfoRV (compr ∘ e₁) (compr ∘ e₂) P ≤
      InformationTheory.mutualInfoRV e₁ e₂ P :=
  InformationTheory.mutualInfoRV_comp_le he₁ he₂ h.1 h.1

/-- Qualitative three-part scale-complementarity design principle (Remark
`def:complementarity`). -/
def ExhibitsScaleComplementarity {Ω E S α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace S]
    [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    (P : Measure Ω) (A_bin : Ω → α) (T_bin : Ω → β) (δ : ℝ)
    (A T : E → E → ℝ) (compr : E → S) (F : ℝ → ℝ → ℝ) : Prop :=
  normalizedMutualInfoRV A_bin T_bin P ≤ δ ∧
    HasScaleSeparation A T compr ∧
    IsCompositeInformative F

theorem exhibitsScaleComplementarity_def {Ω E S α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace S]
    [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    (P : Measure Ω) (A_bin : Ω → α) (T_bin : Ω → β) (δ : ℝ)
    (A T : E → E → ℝ) (compr : E → S) (F : ℝ → ℝ → ℝ) :
    ExhibitsScaleComplementarity P A_bin T_bin δ A T compr F =
      (normalizedMutualInfoRV A_bin T_bin P ≤ δ ∧
        HasScaleSeparation A T compr ∧
        IsCompositeInformative F) := (rfl)

/-- The geometric mean `coherenceGM` satisfies composite informativeness (Remark
`def:complementarity`, condition 3): pairs `(1, 1)` and `(1, 1/4)` receive distinct values, and
symmetrically `(1, 1)` and `(1/4, 1)` receive distinct values. -/
theorem coherenceGM_compositeInformative : IsCompositeInformative coherenceGM := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hq : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hv11 : coherenceGM 1 1 = 1 := coherenceGM_one_one
  have hv1q : coherenceGM 1 (1 / 4) = 1 / 2 := by
    rw [coherenceGM_def, show (1 : ℝ) * (1 / 4) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hvq1 : coherenceGM (1 / 4) 1 = 1 / 2 := by
    rw [coherenceGM_comm]; exact hv1q
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    have hA : φ 1 = 1 := by rw [← hφ 1 h1 1 h1, hv11]
    have hB : φ 1 = 1 / 2 := by rw [← hφ 1 h1 (1 / 4) hq, hv1q]
    linarith
  · rintro ⟨ψ, hψ⟩
    have hA : ψ 1 = 1 := by rw [← hψ 1 h1 1 h1, hv11]
    have hB : ψ 1 = 1 / 2 := by rw [← hψ (1 / 4) hq 1 h1, hvq1]
    linarith

/-- On any genuine domain $\mathbb{S} \times \Delta_\iota$ with `Nontrivial E` and
`2 ≤ Fintype.card ι`, `compositeCoherence` is neither a function of `angularSim` alone nor a
function of `topicSim` alone. -/
theorem compositeCoherence_not_function_of_channel
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    (¬ ∃ φ : ℝ → ℝ, ∀ u₁ u₂ : Metric.sphere (0 : E) 1,
        ∀ p₁ p₂ : InformationTheory.ProbSimplex ι,
          compositeCoherence u₁ u₂ p₁ p₂ = φ (angularSim u₁ u₂)) ∧
      (¬ ∃ ψ : ℝ → ℝ, ∀ u₁ u₂ : Metric.sphere (0 : E) 1,
        ∀ p₁ p₂ : InformationTheory.ProbSimplex ι,
          compositeCoherence u₁ u₂ p₁ p₂ = ψ (topicSim p₁ p₂)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let u : Metric.sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  obtain ⟨i₀, i₁, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard
  let p₀ : InformationTheory.ProbSimplex ι := Convexity.StdSimplex.single i₀
  let p₁ : InformationTheory.ProbSimplex ι := Convexity.StdSimplex.single i₁
  have htopic_disj : topicSim p₀ p₁ = 0 := by
    rw [topicSim_eq_zero_iff]
    intro j
    classical
    by_cases hj : j = i₀
    · subst hj; simp [p₀, p₁, hne.symm]
    · simp [p₀, hj]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    have h1 := hφ u u p₀ p₀
    have h2 := hφ u u p₀ p₁
    rw [angularSim_self, compositeCoherence_self] at h1
    rw [angularSim_self, compositeCoherence_def, angularSim_self, htopic_disj,
      coherenceGM_zero_right] at h2
    linarith
  · rintro ⟨ψ, hψ⟩
    have h1 := hψ u u p₀ p₀
    have h2 := hψ u (-u) p₀ p₀
    rw [topicSim_self, compositeCoherence_self] at h1
    have hang0 : angularSim u (-u) = 0 := (angularSim_eq_zero_iff u (-u)).mpr (neg_neg u).symm
    rw [topicSim_self, compositeCoherence_def, hang0, coherenceGM_zero_left] at h2
    linarith

/-- Non-vacuity witness showing all three conditions of `ExhibitsScaleComplementarity` hold
simultaneously on a genuine product domain `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
ProbSimplex Bool` with independent binary observables under `uniformBoolMeasure.prod
uniformBoolMeasure`. -/
theorem exists_exhibitsScaleComplementarity_coherenceGM :
    let E := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      InformationTheory.ProbSimplex Bool
    let A : E → E → ℝ := fun x y ↦ angularSim x.1 y.1
    let T : E → E → ℝ := fun x y ↦ topicSim x.2 y.2
    let compr : E → InformationTheory.ProbSimplex Bool := Prod.snd
    let P : Measure (Bool × Bool) :=
      InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure
    ExhibitsScaleComplementarity P Prod.fst Prod.snd 0 A T compr coherenceGM := by
  intro E A T compr P
  refine ⟨?_, ?_, coherenceGM_compositeInformative⟩
  · rw [normalizedMutualInfoRV_def]
    split_ifs with hsum
    · exact le_rfl
    · have hmi : InformationTheory.mutualInfoRV Prod.fst Prod.snd P = 0 := by
        rw [InformationTheory.mutualInfoRV_def,
          show P.map (fun z : Bool × Bool ↦ (z.1, z.2)) = P from Measure.map_id]
        exact InformationTheory.mutualInfo_prod _ _
      simp [hmi]
  · refine ⟨measurable_snd, ?_, fun p q ↦ topicSim p q, fun _ _ ↦ rfl⟩
    let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let p₀ : InformationTheory.ProbSimplex Bool := Convexity.StdSimplex.single false
    refine ⟨(u₀, p₀), (-u₀, p₀), rfl, ?_⟩
    change angularSim u₀ (-u₀) < angularSim u₀ u₀
    rw [angularSim_self, (angularSim_eq_zero_iff u₀ (-u₀)).mpr (neg_neg u₀).symm]
    exact zero_lt_one

end ScaleComplementarity

/-! ### Section 4: Angular Similarity as SimHash Collision Probability (Proposition `prop:simhash`)
-/

section SimHash

/-- **SimHash collision probability (Proposition `prop:simhash`)**: for any orthogonally invariant
probability measure $\mu$ on a finite-dimensional real inner product space $E$ with
$\mu(\{0\}) = 0$, and any nonzero $u, v \in E$, the hyperplane sign-collision probability
$\Pr_g[\mathrm{sign}\langle g, u\rangle = \mathrm{sign}\langle g, v\rangle]$ equals the
ambient angular similarity $A(u, v) = 1 - \theta(u, v)/\pi$. -/
theorem simhash_collision_prob
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0)
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    μ.real {g : E | Real.sign ⟪g, u⟫_ℝ = Real.sign ⟪g, v⟫_ℝ} = ambientAngularSim u v := by
  rw [ambientAngularSim_def, ambientAngularDist_def]
  exact hμ.measureReal_sign_inner_eq h0 hu hv

/-- Unit-sphere form of Proposition `prop:simhash`: for unit vectors $u, v \in \mathbb{S}$,
$\Pr_g[\mathrm{sign}\langle g, u\rangle = \mathrm{sign}\langle g, v\rangle] = A(u, v) =
1 - d_{\mathrm{ang}}(u, v) / \pi$. -/
theorem simhash_collision_prob_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0)
    (u v : Metric.sphere (0 : E) 1) :
    μ.real {g : E | Real.sign ⟪g, (u : E)⟫_ℝ = Real.sign ⟪g, (v : E)⟫_ℝ} = angularSim u v := by
  have hu : (u : E) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hv : (v : E) ≠ 0 := ne_zero_of_mem_unit_sphere v
  rw [simhash_collision_prob hμ h0 hu hv, ambientAngularSim_coe_sphere]

/-- Random-hyperplane separation probability complement for unit vectors:
$\Pr_g[\langle g, u\rangle \langle g, v\rangle < 0] = d_{\mathrm{ang}}(u, v) / \pi$. -/
theorem simhash_separation_prob_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0)
    (u v : Metric.sphere (0 : E) 1) :
    μ.real {g : E | ⟪g, (u : E)⟫_ℝ * ⟪g, (v : E)⟫_ℝ < 0} = angularDist u v / Real.pi := by
  have hu : (u : E) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hv : (v : E) ≠ 0 := ne_zero_of_mem_unit_sphere v
  rw [hμ.measureReal_inner_mul_neg h0 hu hv, ← ambientAngularDist_def,
    ambientAngularDist_coe_sphere]

/-- Standard Gaussian specialization of Proposition `prop:simhash` on `E` and on the unit
sphere. -/
theorem simhash_collision_prob_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (ProbabilityTheory.stdGaussian E).real
        {g : E | Real.sign ⟪g, u⟫_ℝ = Real.sign ⟪g, v⟫_ℝ} =
      ambientAngularSim u v := by
  rw [ambientAngularSim_def, ambientAngularDist_def]
  exact ProbabilityTheory.stdGaussian_measureReal_sign_inner_eq hu hv

theorem simhash_collision_prob_stdGaussian_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (u v : Metric.sphere (0 : E) 1) :
    (ProbabilityTheory.stdGaussian E).real
        {g : E | Real.sign ⟪g, (u : E)⟫_ℝ = Real.sign ⟪g, (v : E)⟫_ℝ} =
      angularSim u v := by
  have hu : (u : E) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hv : (v : E) ≠ 0 := ne_zero_of_mem_unit_sphere v
  rw [simhash_collision_prob_stdGaussian hu hv, ambientAngularSim_coe_sphere]

/-- Uniform unit-sphere specialization of Proposition `prop:simhash`. -/
theorem simhash_collision_prob_uniformSphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (TauCeti.Probability.uniformSphereMeasure E).real
        {w : Metric.sphere (0 : E) 1 | Real.sign ⟪(w : E), u⟫_ℝ = Real.sign ⟪(w : E), v⟫_ℝ} =
      ambientAngularSim u v := by
  rw [ambientAngularSim_def, ambientAngularDist_def]
  exact ProbabilityTheory.uniformSphereMeasure_measureReal_sign_inner_eq hu hv

theorem simhash_collision_prob_uniformSphere_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (u v : Metric.sphere (0 : E) 1) :
    (TauCeti.Probability.uniformSphereMeasure E).real
        {w : Metric.sphere (0 : E) 1 |
          Real.sign ⟪(w : E), (u : E)⟫_ℝ = Real.sign ⟪(w : E), (v : E)⟫_ℝ} =
      angularSim u v := by
  have hu : (u : E) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hv : (v : E) ≠ 0 := ne_zero_of_mem_unit_sphere v
  rw [simhash_collision_prob_uniformSphere hu hv, ambientAngularSim_coe_sphere]

/-- Angular surprisal identity: the angular cost $-\log A(u, v)$ is the Shannon surprisal of
a random-hyperplane hash collision. -/
theorem neg_log_simhash_collision_prob_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0)
    (u v : Metric.sphere (0 : E) 1) :
    -Real.log (μ.real {g : E | Real.sign ⟪g, (u : E)⟫_ℝ = Real.sign ⟪g, (v : E)⟫_ℝ}) =
      -Real.log (angularSim u v) := by
  rw [simhash_collision_prob_sphere hμ h0 u v]

end SimHash

/-! ### Section 5: Topic Dissimilarity as Mutual Information and Topic Cost
(Proposition `prop:jsd-mi` and Corollary `cor:topic-cost`) -/

section TopicMutualInformation

section MixtureMeasure

variable {ι : Type*} [MeasurableSpace ι]

/-- Probability measure on `ι` associated to a point `p : InformationTheory.ProbSimplex ι`. -/
def probSimplexMeasure (p : InformationTheory.ProbSimplex ι) : Measure ι :=
  Measure.sum fun i : ι ↦ ENNReal.ofReal (p.weights i) • Measure.dirac i

theorem probSimplexMeasure_def (p : InformationTheory.ProbSimplex ι) :
    probSimplexMeasure p =
      Measure.sum fun i : ι ↦ ENNReal.ofReal (p.weights i) • Measure.dirac i := (rfl)

/-- Canonical $\mathrm{Bernoulli}(1/2)$ joint law of $(X, Z)$ on $\iota \times \mathrm{Bool}$:
$Z \sim \mathrm{Bernoulli}(1/2)$, $X \mid (Z = \mathrm{false}) \sim p$, and
$X \mid (Z = \mathrm{true}) \sim q$. -/
def mixtureJointMeasure (p q : InformationTheory.ProbSimplex ι) : Measure (ι × Bool) :=
  (2⁻¹ : ℝ≥0) • ((probSimplexMeasure p).prod (Measure.dirac false)) +
    (2⁻¹ : ℝ≥0) • ((probSimplexMeasure q).prod (Measure.dirac true))

theorem mixtureJointMeasure_def (p q : InformationTheory.ProbSimplex ι) :
    mixtureJointMeasure p q =
      (2⁻¹ : ℝ≥0) • ((probSimplexMeasure p).prod (Measure.dirac false)) +
        (2⁻¹ : ℝ≥0) • ((probSimplexMeasure q).prod (Measure.dirac true)) := (rfl)

/-- The first marginal of `mixtureJointMeasure p q` is the uniform mixture
$\frac{1}{2} p + \frac{1}{2} q$. -/
@[simp]
theorem mixtureJointMeasure_fst (p q : InformationTheory.ProbSimplex ι) :
    (mixtureJointMeasure p q).fst =
      (2⁻¹ : ℝ≥0) • probSimplexMeasure p + (2⁻¹ : ℝ≥0) • probSimplexMeasure q := by
  rw [mixtureJointMeasure_def, Measure.fst_add, Measure.fst, Measure.fst,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable,
    ← Measure.fst, ← Measure.fst, Measure.fst_prod, Measure.fst_prod]

section FiniteMixture

variable [Finite ι]

instance instIsProbabilityMeasure_probSimplexMeasure (p : InformationTheory.ProbSimplex ι) :
    IsProbabilityMeasure (probSimplexMeasure p) where
  measure_univ := by
    let _ : Fintype ι := Fintype.ofFinite ι
    rw [probSimplexMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.weights_nonneg i),
      InformationTheory.probSimplex_sum_weights p, ENNReal.ofReal_one]

instance instIsProbabilityMeasure_mixtureJointMeasure
    (p q : InformationTheory.ProbSimplex ι) :
    IsProbabilityMeasure (mixtureJointMeasure p q) where
  measure_univ := by
    rw [mixtureJointMeasure_def, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ]
    change ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * 1 + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * 1 = 1
    rw [mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    exact ENNReal.inv_two_add_inv_two

/-- The second marginal of `mixtureJointMeasure p q` is $\mathrm{Bernoulli}(1/2)$
(`InformationTheory.uniformBoolMeasure`). -/
@[simp]
theorem mixtureJointMeasure_snd (p q : InformationTheory.ProbSimplex ι) :
    (mixtureJointMeasure p q).snd = InformationTheory.uniformBoolMeasure := by
  rw [mixtureJointMeasure_def, Measure.snd_add, Measure.snd, Measure.snd,
    Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable,
    ← Measure.snd, ← Measure.snd, Measure.snd_prod, Measure.snd_prod,
    InformationTheory.uniformBoolMeasure_def]

end FiniteMixture

section SingletonMeasure

variable [MeasurableSingletonClass ι]

@[simp, grind =]
theorem probSimplexMeasure_singleton (p : InformationTheory.ProbSimplex ι) (i : ι) :
    probSimplexMeasure p {i} = ENNReal.ofReal (p.weights i) := by
  classical
  rw [probSimplexMeasure_def, Measure.sum_apply _ (measurableSet_singleton i), tsum_eq_single i]
  · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton i),
      Set.indicator_of_mem rfl, Pi.one_apply, mul_one]
  · intro j hj
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton i),
      Set.indicator_of_notMem (fun h ↦ hj (Set.mem_singleton_iff.mp h)), mul_zero]

@[simp]
theorem probSimplexMeasure_real_singleton (p : InformationTheory.ProbSimplex ι) (i : ι) :
    (probSimplexMeasure p).real {i} = p.weights i := by
  rw [Measure.real, probSimplexMeasure_singleton, ENNReal.toReal_ofReal (p.weights_nonneg i)]

theorem mixtureJointMeasure_real_singleton_false
    (p q : InformationTheory.ProbSimplex ι) (i : ι) :
    (mixtureJointMeasure p q).real {(i, false)} = p.weights i / 2 := by
  rw [Measure.real, mixtureJointMeasure_def, add_apply, smul_apply, smul_apply,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod,
    probSimplexMeasure_singleton, probSimplexMeasure_singleton,
    Measure.dirac_apply' _ (measurableSet_singleton false),
    Measure.dirac_apply' _ (measurableSet_singleton false),
    Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (by simp : (true : Bool) ∉ ({false} : Set Bool)),
    Pi.one_apply, mul_one, mul_zero, mul_zero, add_zero,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (p.weights_nonneg i)]
  norm_num; ring

theorem mixtureJointMeasure_real_singleton_true
    (p q : InformationTheory.ProbSimplex ι) (i : ι) :
    (mixtureJointMeasure p q).real {(i, true)} = q.weights i / 2 := by
  rw [Measure.real, mixtureJointMeasure_def, add_apply, smul_apply, smul_apply,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod,
    probSimplexMeasure_singleton, probSimplexMeasure_singleton,
    Measure.dirac_apply' _ (measurableSet_singleton true),
    Measure.dirac_apply' _ (measurableSet_singleton true),
    Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (by simp : (false : Bool) ∉ ({true} : Set Bool)),
    Pi.one_apply, mul_one, mul_zero, mul_zero, zero_add,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (q.weights_nonneg i)]
  norm_num; ring

private lemma mixtureJointMeasure_prod_real_singleton [Finite ι]
    (p q : InformationTheory.ProbSimplex ι) (i : ι) (b : Bool) :
    ((mixtureJointMeasure p q).fst.prod (mixtureJointMeasure p q).snd).real {(i, b)} =
      (p.weights i + q.weights i) / 4 := by
  rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
    mixtureJointMeasure_fst, mixtureJointMeasure_snd,
    InformationTheory.uniformBoolMeasure_singleton,
    add_apply, smul_apply, smul_apply, ENNReal.smul_def,
    ENNReal.smul_def, smul_eq_mul, smul_eq_mul, probSimplexMeasure_singleton,
    probSimplexMeasure_singleton, ENNReal.toReal_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (p.weights_nonneg i), ENNReal.toReal_ofReal (q.weights_nonneg i)]
  norm_num; ring

/-- **Exact mutual information identity (Proposition `prop:jsd-mi`, natural log)**:
$I(X; Z) = D_{\mathrm{JS}}(p, q)$ in `ℝ≥0∞`. -/
theorem mutualInfo_mixtureJointMeasure_eq_ofReal_finiteJSD [Fintype ι]
    (p q : InformationTheory.ProbSimplex ι) :
    InformationTheory.mutualInfo (mixtureJointMeasure p q) =
      ENNReal.ofReal (InformationTheory.finiteJSD p q) := by
  let ρ := mixtureJointMeasure p q
  let R := ρ.fst.prod ρ.snd
  let P : Matrix ι Bool ℝ := Matrix.of fun i b ↦ Bool.rec (p.weights i / 2) (q.weights i / 2) b
  let K : Matrix ι Bool ℝ := Matrix.of fun i _ ↦ (p.weights i + q.weights i) / 4
  have hρ : ∀ i b, ρ.real {(i, b)} = P i b := fun i b ↦ by
    cases b
    · exact mixtureJointMeasure_real_singleton_false p q i
    · exact mixtureJointMeasure_real_singleton_true p q i
  have hR : ∀ i b, R.real {(i, b)} = K i b :=
    mixtureJointMeasure_prod_real_singleton p q
  have hPK : ∀ i b, K i b = 0 → P i b = 0 := fun i b hK ↦ by
    dsimp [K] at hK
    have hp0 : p.weights i = 0 := by linarith [p.weights_nonneg i, q.weights_nonneg i]
    have hq0 : q.weights i = 0 := by linarith [p.weights_nonneg i, q.weights_nonneg i]
    cases b <;> simp [P, hp0, hq0]
  have hkl := MeasureTheory.Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
    ρ R P K hρ hR hPK
  have hunivR : R.real Set.univ = 1 := by
    dsimp [R]; rw [probReal_univ]
  have hunivρ : ρ.real Set.univ = 1 := probReal_univ
  rw [InformationTheory.mutualInfo_def]
  change InformationTheory.klDiv ρ R = _
  rw [hkl, hunivR, hunivρ, add_sub_cancel_right]
  congr 1
  rw [Matrix.relEntropy_def, InformationTheory.finiteJSD_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  dsimp [P, K]
  have hxp : 0 ≤ p.weights i := p.weights_nonneg i
  have hyq : 0 ≤ q.weights i := q.weights_nonneg i
  by_cases hxy : p.weights i + q.weights i = 0
  · have hp0 : p.weights i = 0 := by linarith
    have hq0 : q.weights i = 0 := by linarith
    simp [hp0, hq0]
  · have hpos : 0 < p.weights i + q.weights i := lt_of_le_of_ne (add_nonneg hxp hyq) (Ne.symm hxy)
    rw [InformationTheory.finiteJSKernel_of_add_pos hpos]
    have hp_term : p.weights i / 2 * Real.log (p.weights i / 2) -
        p.weights i / 2 * Real.log ((p.weights i + q.weights i) / 4) =
        (1 / 2) * (p.weights i * Real.log (2 * p.weights i / (p.weights i + q.weights i))) := by
      rcases hxp.eq_or_lt with hp0 | hp_pos
      · simp [← hp0]
      · rw [← mul_sub, ← Real.log_div (half_pos hp_pos).ne' (by positivity),
          show (p.weights i / 2) / ((p.weights i + q.weights i) / 4) =
            2 * p.weights i / (p.weights i + q.weights i) by field_simp [hpos.ne']; ring]
        ring
    have hq_term : q.weights i / 2 * Real.log (q.weights i / 2) -
        q.weights i / 2 * Real.log ((p.weights i + q.weights i) / 4) =
        (1 / 2) * (q.weights i * Real.log (2 * q.weights i / (p.weights i + q.weights i))) := by
      rcases hyq.eq_or_lt with hq0 | hq_pos
      · simp [← hq0]
      · rw [← mul_sub, ← Real.log_div (half_pos hq_pos).ne' (by positivity),
          show (q.weights i / 2) / ((p.weights i + q.weights i) / 4) =
            2 * q.weights i / (p.weights i + q.weights i) by field_simp [hpos.ne']; ring]
        ring
    linarith

end SingletonMeasure

end MixtureMeasure

/-- Base-2 mutual information $I_2(\rho) = I(\rho) / \ln 2$ (in bits). -/
def mutualInfoBase2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) : ℝ :=
  (InformationTheory.mutualInfo ρ).toReal / Real.log 2

theorem mutualInfoBase2_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) :
    mutualInfoBase2 ρ = (InformationTheory.mutualInfo ρ).toReal / Real.log 2 := (rfl)

/-- Base-2 mutual information $I_2(X; Y) = I(X; Y) / \ln 2$ (in bits) of random variables
$X, Y$ under $P$. -/
def mutualInfoRVBase2 {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  (InformationTheory.mutualInfoRV X Y P).toReal / Real.log 2

theorem mutualInfoRVBase2_def {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualInfoRVBase2 X Y P = (InformationTheory.mutualInfoRV X Y P).toReal / Real.log 2 := (rfl)

section PropJsdMi

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **Base-2 JSD–MI identity (Proposition `prop:jsd-mi`)**:
$\mathrm{JSD}_2(p, q) = I_2(X; Z)$ for the $\mathrm{Bernoulli}(1/2)$ mixture law
`mixtureJointMeasure p q`. -/
theorem finiteJSDBase2_eq_mutualInfoBase2 [Fintype ι]
    (p q : InformationTheory.ProbSimplex ι) :
    InformationTheory.finiteJSDBase2 p q = mutualInfoBase2 (mixtureJointMeasure p q) := by
  rw [InformationTheory.finiteJSDBase2_def, mutualInfoBase2_def,
    mutualInfo_mixtureJointMeasure_eq_ofReal_finiteJSD,
    ENNReal.toReal_ofReal (InformationTheory.finiteJSD_nonneg p q)]

/-- Random-variable form of Proposition `prop:jsd-mi`:
$\mathrm{JSD}_2(p, q) = I_2(X; Z)$ for $X = \mathrm{fst}$ and $Z = \mathrm{snd}$ under
`mixtureJointMeasure p q`. -/
theorem finiteJSDBase2_eq_mutualInfoRVBase2 [Fintype ι]
    (p q : InformationTheory.ProbSimplex ι) :
    InformationTheory.finiteJSDBase2 p q =
      mutualInfoRVBase2 Prod.fst Prod.snd (mixtureJointMeasure p q) := by
  rw [finiteJSDBase2_eq_mutualInfoBase2, mutualInfoBase2_def, mutualInfoRVBase2_def,
    InformationTheory.mutualInfoRV_def,
    show (mixtureJointMeasure p q).map (fun z : ι × Bool ↦ (z.1, z.2)) =
      mixtureJointMeasure p q from Measure.map_id]

theorem mutualInfoBase2_mixtureJointMeasure_nonneg [Finite ι]
    (p q : InformationTheory.ProbSimplex ι) :
    0 ≤ mutualInfoBase2 (mixtureJointMeasure p q) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← finiteJSDBase2_eq_mutualInfoBase2]
  exact InformationTheory.finiteJSDBase2_nonneg p q

theorem mutualInfoBase2_mixtureJointMeasure_le_one [Finite ι]
    (p q : InformationTheory.ProbSimplex ι) :
    mutualInfoBase2 (mixtureJointMeasure p q) ≤ 1 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← finiteJSDBase2_eq_mutualInfoBase2]
  exact InformationTheory.finiteJSDBase2_le_one p q

theorem mutualInfoBase2_mixtureJointMeasure_eq_zero_iff [Finite ι]
    (p q : InformationTheory.ProbSimplex ι) :
    mutualInfoBase2 (mixtureJointMeasure p q) = 0 ↔ p = q := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← finiteJSDBase2_eq_mutualInfoBase2, InformationTheory.finiteJSDBase2_eq_zero_iff]

/-- Gibbs independence characterization under `mixtureJointMeasure p q`: $X \perp Z$ iff $p = q$.
-/
theorem indepFun_mixtureJointMeasure_iff_eq [Finite ι]
    (p q : InformationTheory.ProbSimplex ι) :
    (Prod.fst ⟂ᵢ[mixtureJointMeasure p q] Prod.snd) ↔ p = q := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      measurable_fst.aemeasurable measurable_snd.aemeasurable,
    InformationTheory.mutualInfoRV_def,
    show (mixtureJointMeasure p q).map (fun z : ι × Bool ↦ (z.1, z.2)) =
      mixtureJointMeasure p q from Measure.map_id,
    mutualInfo_mixtureJointMeasure_eq_ofReal_finiteJSD,
    ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ (InformationTheory.finiteJSD_eq_zero_iff p q).mp
      (le_antisymm h (InformationTheory.finiteJSD_nonneg p q)),
    fun h ↦ by rw [h, InformationTheory.finiteJSD_self]⟩

theorem mutualInfoBase2_mixtureJointMeasure_eq_one_iff [Finite ι]
    (p q : InformationTheory.ProbSimplex ι) :
    mutualInfoBase2 (mixtureJointMeasure p q) = 1 ↔
      ∀ i : ι, p.weights i * q.weights i = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← finiteJSDBase2_eq_mutualInfoBase2, InformationTheory.finiteJSDBase2_eq_one_iff]

end PropJsdMi

/-- Topic cost function $I \mapsto -\log(1 - \sqrt{I})$ of Corollary `cor:topic-cost`. -/
def topicCostOfMI (I : ℝ) : ℝ := -Real.log (1 - √I)

theorem topicCostOfMI_def (I : ℝ) : topicCostOfMI I = -Real.log (1 - √I) := (rfl)

/-- **Topic cost identity (Corollary `cor:topic-cost`)**:
$-\log T(p, q) = -\log(1 - \sqrt{I_2(X; Z)})$. -/
theorem neg_log_topicSim_eq_topicCostOfMI
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p q : InformationTheory.ProbSimplex ι) :
    -Real.log (topicSim p q) = topicCostOfMI (mutualInfoBase2 (mixtureJointMeasure p q)) := by
  rw [topicSim_def, InformationTheory.finiteJSDistBase2_def,
    finiteJSDBase2_eq_mutualInfoBase2, topicCostOfMI_def]

/-- **Strict monotonicity on $[0, 1)$ (Corollary `cor:topic-cost`)**:
$I \mapsto -\log(1 - \sqrt{I})$ is strictly increasing on $[0, 1)$. -/
theorem strictMonoOn_topicCostOfMI : StrictMonoOn topicCostOfMI (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [topicCostOfMI_def, topicCostOfMI_def, neg_lt_neg_iff]
  have hsqrt : √x < √y := Real.sqrt_lt_sqrt hx.1 hxy
  have hy_sqrt : √y < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using hy.2)
  have h1y_pos : 0 < 1 - √y := sub_pos.mpr hy_sqrt
  exact Real.log_lt_log h1y_pos (by linarith)

/-- **Divergence at the disjoint-support threshold (Corollary `cor:topic-cost`)**:
as $I \to 1^-$, the topic cost $-\log(1 - \sqrt{I}) \to +\infty$. -/
theorem tendsto_topicCostOfMI_atTop :
    Tendsto topicCostOfMI (𝓝[<] (1 : ℝ)) atTop := by
  have hsub_tend : Tendsto (fun I : ℝ ↦ 1 - √I) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun I : ℝ ↦ 1 - √I) 1 :=
        (continuous_const.sub Real.continuous_sqrt).continuousAt
      have ht : Tendsto (fun I : ℝ ↦ 1 - √I) (𝓝[<] (1 : ℝ)) (𝓝 (1 - √1)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Real.sqrt_one, sub_self] using ht
    · filter_upwards [self_mem_nhdsWithin] with I hI
      rw [Set.mem_Iio] at hI
      rw [Set.mem_Ioi, sub_pos, Real.sqrt_lt' zero_lt_one]
      simpa only [one_pow] using hI
  have hlog : Tendsto (fun I : ℝ ↦ Real.log (1 - √I)) (𝓝[<] (1 : ℝ)) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hsub_tend
  exact (tendsto_neg_atBot_atTop.comp hlog).congr fun _ ↦ rfl

end TopicMutualInformation

end Papers.arxiv_2606_29118
