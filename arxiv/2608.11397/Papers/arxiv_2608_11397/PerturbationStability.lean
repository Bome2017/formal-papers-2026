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

public import Papers.arxiv_2608_11397.TransportComparison
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Ball Mapper: Stability under Data Perturbations

Formalizes fixed-cover perturbation stability, $\delta$-boundary bands, regionwise Lipschitz
radial-basis assignments, binary Ball Mapper adjacency discontinuity, and recomputed-cover landmark
Hausdorff shifts from Section 3.3 and Section 4 of Manzanares and Bulauan, *A Probabilistic
Interpretation of the Ball Mapper Graph* (`arXiv:2608.11397v1`).

## Main declarations

- **Indexed $\delta$-perturbations and sampled invariants**: `IsDeltaPerturbation`,
  `sampledVertexDist`, `sampledVertexWeight`, `sampledSoftOverlap`.
- **Fixed-cover $\delta$-boundary band and support invariance**: `boundaryDist`, `boundaryBand`,
  `sampleBoundaryBand`, `boundaryMass`, `activeIndexSet_eq_of_notMem_boundaryBand`.
- **Norms and regionwise Lipschitz kernels**: `vecL1Dist`, `vecL1Dist_prob_le_two`,
  `matrixFrobeniusDist`, `matrixFrobeniusDist_eq_frobenius_norm`, `IsRegionwiseLipschitzOn`,
  `IsRegionwiseLipschitz`, `abs_radial_sub_le`, `sum_abs_normalized_sub_le`,
  `isRegionwiseLipschitzOn_radialKernel`, `isRegionwiseLipschitz_radialKernel`,
  `isRegionwiseLipschitz_uniformKernel`, `isRegionwiseLipschitz_gaussianKernel`,
  `isRegionwiseLipschitz_invDistKernel`, `truncatedLinearProfile`, `truncatedLinearKernel`,
  `isRegionwiseLipschitzOn_truncatedLinearKernel`.
- **Fixed-cover stability and witnesses**: `vecL1Dist_sample_le_of_notMem_boundaryBand`,
  `sampledVertexWeight_l1_stability_sharp`, `sampledVertexWeight_l1_stability`, `rankOneOuter`,
  `rankOneOuter_frobenius_le`, `sampledSoftOverlap_frobenius_stability_sharp`,
  `sampledSoftOverlap_frobenius_stability`, `ballMapperAdjMatrix`,
  `exists_deltaPerturbation_binaryAdj_discontinuity`, `exists_gaussian_interior_stability_witness`.
- **Recomputed covers and landmark Hausdorff shift**: `ProbBallMapperGraph.landmarkSet`,
  `landmarkHausdorffShift`, `hausdorffDist_range_eq_max_sup'_inf'`,
  `landmarkHausdorffShift_eq_max_sup_inf`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2608.11397v1`):
- Section 3.3 (`main.tex` lines 733–805): $\delta$-perturbations (`IsDeltaPerturbation`),
  $\delta$-boundary band $B_\delta$ and mass $b_\delta = \mu_X(B_\delta)$ (`boundaryDist`,
  `boundaryBand`, `sampleBoundaryBand`, `boundaryMass`), support invariance outside $B_\delta$
  (`activeIndexSet_eq_of_notMem_boundaryBand`), regionwise Lipschitz localized radial-basis rules
  (`IsRegionwiseLipschitzOn`, `IsRegionwiseLipschitz`, `abs_radial_sub_le`,
  `isRegionwiseLipschitzOn_radialKernel`, `isRegionwiseLipschitz_radialKernel`), vertex $\ell^1$
  stability $\|\nu_X - \nu_{X'}\|_1 \le L_\kappa \delta + 2 b_\delta$
  (`sampledVertexWeight_l1_stability_sharp`, `sampledVertexWeight_l1_stability`), rank-one outer
  product Frobenius bound $\|u u^\top - v v^\top\|_{\mathrm{F}} \le 2 \|u - v\|_1$
  (`rankOneOuter_frobenius_le`), soft-overlap Frobenius stability
  $\|Q_X - Q_{X'}\|_{\mathrm{F}} \le 2 L_\kappa \delta + 4 b_\delta$
  (`sampledSoftOverlap_frobenius_stability_sharp`, `sampledSoftOverlap_frobenius_stability`),
  binary adjacency jump (`exists_deltaPerturbation_binaryAdj_discontinuity`), and recomputed-cover
  landmark Hausdorff shift $r_\delta = d_{\mathrm{Haus}}(N_X, N_{X'})$ (`landmarkHausdorffShift`,
  `landmarkHausdorffShift_eq_max_sup_inf`).
- Sections 2.2 and 4 (`main.tex` lines 441, 822): compactly supported radial profile vanishing at
  $r = \varepsilon$ (`truncatedLinearProfile`, `truncatedLinearKernel`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2608_11397

/-! ### 1. Indexed $\delta$-Perturbations and Sampled Invariants -/

section DeltaPerturbations

variable {L M V : Type*}

/-- An indexed dataset $x' : L \to M$ is a $\delta$-perturbation of $x : L \to M$ when
$d(x_\ell, x'_\ell) \le \delta$ for every sample index $\ell \in L$. -/
def IsDeltaPerturbation [PseudoMetricSpace M] (δ : ℝ) (x x' : L → M) : Prop :=
  ∀ l : L, dist (x l) (x' l) ≤ δ
/-- Unfolding formula for `IsDeltaPerturbation`. -/
lemma isDeltaPerturbation_def [PseudoMetricSpace M] (δ : ℝ) (x x' : L → M) :
    IsDeltaPerturbation δ x x' = (∀ l : L, dist (x l) (x' l) ≤ δ) := by
  unfold IsDeltaPerturbation; rfl
/-- Pointwise distance characterization of `IsDeltaPerturbation`. -/
@[simp, grind =]
lemma isDeltaPerturbation_iff [PseudoMetricSpace M] {δ : ℝ} {x x' : L → M} :
    IsDeltaPerturbation δ x x' ↔ ∀ l : L, dist (x l) (x' l) ≤ δ := by
  unfold IsDeltaPerturbation; rfl
/-- Reflexivity of `IsDeltaPerturbation` for $\delta \ge 0$. -/
lemma IsDeltaPerturbation.refl [PseudoMetricSpace M] {δ : ℝ} (hδ : 0 ≤ δ) (x : L → M) :
    IsDeltaPerturbation δ x x := by rw [isDeltaPerturbation_iff]; intro l; simpa
/-- Symmetry of `IsDeltaPerturbation`. -/
lemma IsDeltaPerturbation.symm [PseudoMetricSpace M] {δ : ℝ} {x x' : L → M}
    (h : IsDeltaPerturbation δ x x') : IsDeltaPerturbation δ x' x := by
  rw [isDeltaPerturbation_iff] at h ⊢; exact fun l ↦ by rw [dist_comm]; exact h l
/-- Triangle inequality for `IsDeltaPerturbation`. -/
lemma IsDeltaPerturbation.trans [PseudoMetricSpace M] {δ₁ δ₂ : ℝ} {x y z : L → M}
    (hxy : IsDeltaPerturbation δ₁ x y) (hyz : IsDeltaPerturbation δ₂ y z) :
    IsDeltaPerturbation (δ₁ + δ₂) x z := by
  rw [isDeltaPerturbation_iff] at hxy hyz ⊢
  exact fun l ↦ (dist_triangle (x l) (y l) (z l)).trans (add_le_add (hxy l) (hyz l))

section SampledInvariants

variable [Fintype L] [Fintype V]

/-- Pushforward vertex probability distribution $\nu_X$ induced on $V$ by a finite sample
$x : L \to M$, a sample probability measure $\mu$ on $L$, and $\kappa : M \to
\mathrm{FinProbMeasure}\,V$. -/
def sampledVertexDist (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x : L → M) :
    FinProbMeasure V := vertexDistribution μ (fun l ↦ κ (x l))
/-- Unfolding formula for `sampledVertexDist`. -/
lemma sampledVertexDist_def (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x : L → M) :
    sampledVertexDist μ κ x = vertexDistribution μ (fun l ↦ κ (x l)) := by
  unfold sampledVertexDist; rfl
/-- Evaluation of `sampledVertexDist` on a subset $E \subseteq V$. -/
@[simp, grind =]
lemma sampledVertexDist_apply (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x : L → M)
    (E : Finset V) : sampledVertexDist μ κ x E = ∑ l : L, κ (x l) E * μ {l} := by
  rw [sampledVertexDist_def, vertexDistribution_apply]

/-- Vertex weight vector $\nu_X(i) = \sum_{\ell \in L} w_i(x_\ell) \mu(\{\ell\})$ induced by an
indexed finite dataset $x : L \to M$. -/
def sampledVertexWeight (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x : L → M) (i : V) :
    ℝ := vertexWeight μ (fun l ↦ κ (x l)) i
/-- Unfolding formula for `sampledVertexWeight`. -/
lemma sampledVertexWeight_def (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x : L → M) :
    sampledVertexWeight μ κ x = vertexWeight μ (fun l ↦ κ (x l)) := by
  unfold sampledVertexWeight; rfl
/-- Coordinate evaluation of `sampledVertexWeight`. -/
@[simp, grind =]
lemma sampledVertexWeight_apply (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x : L → M)
    (i : V) : sampledVertexWeight μ κ x i = ∑ l : L, κ (x l) {i} * μ {l} := by
  rw [sampledVertexWeight_def, vertexWeight_eq_sum]
/-- Expansion of `sampledVertexWeight` in terms of `membershipVec`. -/
lemma sampledVertexWeight_eq_sum_membershipVec (μ : FinProbMeasure L) (κ : M → FinProbMeasure V)
    (x : L → M) (i : V) :
    sampledVertexWeight μ κ x i = ∑ l : L, membershipVec κ (x l) i * μ {l} := by simp
/-- Pointwise difference formula $\nu_X(i) - \nu_{X'}(i) =
\sum_{\ell \in L} (w_i(x_\ell) - w_i(x'_\ell)) \mu(\{\ell\})$. -/
theorem sampledVertexWeight_sub (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x x' : L → M)
    (i : V) : sampledVertexWeight μ κ x i - sampledVertexWeight μ κ x' i =
      ∑ l : L, (membershipVec κ (x l) i - membershipVec κ (x' l) i) * μ {l} := by
  rw [sampledVertexWeight_eq_sum_membershipVec, sampledVertexWeight_eq_sum_membershipVec,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Nonnegativity of `sampledVertexWeight`. -/
lemma sampledVertexWeight_nonneg (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x : L → M)
    (i : V) : 0 ≤ sampledVertexWeight μ κ x i := by
  rw [sampledVertexWeight_def]; exact vertexWeight_nonneg μ (fun l ↦ κ (x l)) i
/-- Total mass conservation $\sum_{i \in V} \nu_X(i) = 1$ for `sampledVertexWeight`. -/
theorem sum_sampledVertexWeight_eq_one (μ : FinProbMeasure L) (κ : M → FinProbMeasure V)
    (x : L → M) : ∑ i : V, sampledVertexWeight μ κ x i = 1 := by
  rw [sampledVertexWeight_def]; exact sum_vertexWeight_eq_one μ (fun l ↦ κ (x l))

/-- Soft overlap matrix $Q_X(i, j) = \sum_{\ell \in L} w_i(x_\ell) w_j(x_\ell) \mu(\{\ell\})$
induced by an indexed finite dataset $x : L \to M$. -/
def sampledSoftOverlap (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x : L → M) :
    Matrix V V ℝ := softOverlapMatrix μ (fun l ↦ κ (x l))
/-- Unfolding formula for `sampledSoftOverlap`. -/
lemma sampledSoftOverlap_def (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x : L → M) :
    sampledSoftOverlap μ κ x = softOverlapMatrix μ (fun l ↦ κ (x l)) := by
  unfold sampledSoftOverlap; rfl
/-- Entrywise evaluation of `sampledSoftOverlap`. -/
@[simp, grind =]
lemma sampledSoftOverlap_apply (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x : L → M)
    (i j : V) : sampledSoftOverlap μ κ x i j = ∑ l : L, κ (x l) {i} * κ (x l) {j} * μ {l} := by
  rw [sampledSoftOverlap_def, softOverlapMatrix_apply]

end SampledInvariants

/-- Specialization of `sampledVertexWeight` to `x = id` on a finite space $M$. -/
lemma sampledVertexWeight_id [Fintype M] [Fintype V]
    (μ : FinProbMeasure M) (κ : M → FinProbMeasure V) :
    sampledVertexWeight μ κ id = vertexWeight μ κ := by rw [sampledVertexWeight_def]; rfl

/-- Specialization of `sampledSoftOverlap` to `x = id` on a finite space $M$. -/
lemma sampledSoftOverlap_id [Fintype M] [Fintype V]
    (μ : FinProbMeasure M) (κ : M → FinProbMeasure V) :
    sampledSoftOverlap μ κ id = softOverlapMatrix μ κ := by rw [sampledSoftOverlap_def]; rfl

end DeltaPerturbations

/-! ### 2. Fixed-Cover $\delta$-Boundary Band and Support Invariance -/

section BoundaryBand

variable {L V M : Type*} [PseudoMetricSpace M] [Fintype V] [Nonempty V]

/-- Minimum distance $\min_{i \in V} |d(p, c_i) - \varepsilon|$ from $p \in M$ to the metric
sphere boundaries of the covering balls $\{B(c_i, \varepsilon)\}_{i \in V}$. -/
noncomputable def boundaryDist (c : V → M) (ε : ℝ) (p : M) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ |dist p (c i) - ε|
/-- Unfolding formula for `boundaryDist`. -/
lemma boundaryDist_def (c : V → M) (ε : ℝ) (p : M) :
    boundaryDist c ε p = Finset.univ.inf' Finset.univ_nonempty fun i ↦ |dist p (c i) - ε| := by
  unfold boundaryDist; rfl
/-- `boundaryDist` is nonnegative everywhere. -/
lemma boundaryDist_nonneg (c : V → M) (ε : ℝ) (p : M) : 0 ≤ boundaryDist c ε p := by
  rw [boundaryDist_def, Finset.le_inf'_iff]; exact fun _ _ ↦ abs_nonneg _
/-- Upper bound `boundaryDist c ε p ≤ |dist p (c i) - ε|` for each landmark index $i \in V$. -/
lemma boundaryDist_le (c : V → M) (ε : ℝ) (p : M) (i : V) :
    boundaryDist c ε p ≤ |dist p (c i) - ε| := by
  rw [boundaryDist_def]; exact Finset.inf'_le _ (Finset.mem_univ i)
/-- Existential characterization of `boundaryDist c ε p ≤ δ`. -/
lemma boundaryDist_le_iff {c : V → M} {ε δ : ℝ} {p : M} :
    boundaryDist c ε p ≤ δ ↔ ∃ i : V, |dist p (c i) - ε| ≤ δ := by
  rw [boundaryDist_def, Finset.inf'_le_iff]; simp

/-- The ambient $\delta$-boundary band $\{p \in M \mid \min_{i \in V} |d(p, c_i) - \varepsilon|
\le \delta\}$ of points within distance $\delta$ of some ball boundary. -/
def boundaryBand (c : V → M) (ε δ : ℝ) : Set M := {p : M | boundaryDist c ε p ≤ δ}
/-- Unfolding formula for `boundaryBand`. -/
lemma boundaryBand_def (c : V → M) (ε δ : ℝ) :
    boundaryBand c ε δ = {p : M | boundaryDist c ε p ≤ δ} := by unfold boundaryBand; rfl
/-- Membership characterization for `boundaryBand`. -/
@[simp, grind =]
theorem mem_boundaryBand_iff {c : V → M} {ε δ : ℝ} {p : M} :
    p ∈ boundaryBand c ε δ ↔ ∃ i : V, |dist p (c i) - ε| ≤ δ := by
  rw [boundaryBand_def, Set.mem_ofPred_eq, boundaryDist_le_iff]
/-- Complement characterization for `boundaryBand`. -/
theorem notMem_boundaryBand_iff {c : V → M} {ε δ : ℝ} {p : M} :
    p ∉ boundaryBand c ε δ ↔ ∀ i : V, δ < |dist p (c i) - ε| := by
  rw [mem_boundaryBand_iff]; push Not; rfl
/-- Monotonicity of `boundaryBand` in $\delta$. -/
lemma boundaryBand_mono {c : V → M} {ε δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    boundaryBand c ε δ₁ ⊆ boundaryBand c ε δ₂ :=
  fun _ hp ↦ let ⟨i, hi⟩ := mem_boundaryBand_iff.mp hp; mem_boundaryBand_iff.mpr ⟨i, hi.trans hδ⟩

/-- Finite set of sample indices $B_\delta = \{\ell \in L \mid x_\ell \in \text{boundaryBand}\}$
whose data points lie within $\delta$ of a covering ball boundary. -/
noncomputable def sampleBoundaryBand [Fintype L] (c : V → M) (ε δ : ℝ) (x : L → M) : Finset L := by
  classical exact Finset.univ.filter fun l ↦ x l ∈ boundaryBand c ε δ
/-- Unfolding formula for `sampleBoundaryBand`. -/
lemma sampleBoundaryBand_def [Fintype L] (c : V → M) (ε δ : ℝ) (x : L → M) :
    sampleBoundaryBand c ε δ x =
      by classical exact Finset.univ.filter fun l ↦ x l ∈ boundaryBand c ε δ := by
  unfold sampleBoundaryBand; rfl
/-- Membership characterization for `sampleBoundaryBand` via `boundaryBand`. -/
lemma mem_sampleBoundaryBand_iff_mem_boundaryBand [Fintype L]
    {c : V → M} {ε δ : ℝ} {x : L → M} {l : L} :
    l ∈ sampleBoundaryBand c ε δ x ↔ x l ∈ boundaryBand c ε δ := by
  classical simp [sampleBoundaryBand_def]
/-- Metric characterization of `sampleBoundaryBand`. -/
@[simp, grind =]
theorem mem_sampleBoundaryBand_iff [Fintype L] {c : V → M} {ε δ : ℝ} {x : L → M} {l : L} :
    l ∈ sampleBoundaryBand c ε δ x ↔ ∃ i : V, |dist (x l) (c i) - ε| ≤ δ := by
  rw [mem_sampleBoundaryBand_iff_mem_boundaryBand, mem_boundaryBand_iff]
/-- Monotonicity of `sampleBoundaryBand` in $\delta$. -/
lemma sampleBoundaryBand_mono [Fintype L] {c : V → M} {ε δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (x : L → M) :
    sampleBoundaryBand c ε δ₁ x ⊆ sampleBoundaryBand c ε δ₂ x := fun _ hl ↦
  mem_sampleBoundaryBand_iff_mem_boundaryBand.mpr
    (boundaryBand_mono hδ (mem_sampleBoundaryBand_iff_mem_boundaryBand.mp hl))

/-- The $\delta$-boundary mass $b_\delta = \mu_X(B_\delta)$ measuring how much sample probability
mass lies within distance $\delta$ of some ball boundary. -/
noncomputable def boundaryMass [Fintype L] (c : V → M) (ε δ : ℝ)
    (μ : FinProbMeasure L) (x : L → M) : ℝ := μ (sampleBoundaryBand c ε δ x)
/-- Unfolding formula for `boundaryMass`. -/
lemma boundaryMass_def [Fintype L] (c : V → M) (ε δ : ℝ) (μ : FinProbMeasure L) (x : L → M) :
    boundaryMass c ε δ μ x = μ (sampleBoundaryBand c ε δ x) := by unfold boundaryMass; rfl
/-- Nonnegativity $0 \le b_\delta$ of the boundary mass. -/
lemma boundaryMass_nonneg [Fintype L] (c : V → M) (ε δ : ℝ) (μ : FinProbMeasure L) (x : L → M) :
    0 ≤ boundaryMass c ε δ μ x := by rw [boundaryMass_def]; exact μ.nonneg _
/-- Upper bound $b_\delta \le 1$ on the boundary mass. -/
lemma boundaryMass_le_one [Fintype L] (c : V → M) (ε δ : ℝ) (μ : FinProbMeasure L) (x : L → M) :
    boundaryMass c ε δ μ x ≤ 1 := by rw [boundaryMass_def]; exact μ.le_one _
/-- Unit-interval membership $b_\delta \in [0, 1]$. -/
lemma boundaryMass_mem_Icc [Fintype L] (c : V → M) (ε δ : ℝ) (μ : FinProbMeasure L) (x : L → M) :
    boundaryMass c ε δ μ x ∈ Set.Icc 0 1 :=
  ⟨boundaryMass_nonneg c ε δ μ x, boundaryMass_le_one c ε δ μ x⟩
/-- Monotonicity of $b_\delta$ with respect to the perturbation radius $\delta$. -/
theorem boundaryMass_mono [Fintype L] {c : V → M} {ε δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (μ : FinProbMeasure L) (x : L → M) :
    boundaryMass c ε δ₁ μ x ≤ boundaryMass c ε δ₂ μ x := by
  rw [boundaryMass_def, boundaryMass_def]; exact μ.mono (sampleBoundaryBand_mono hδ x)

/-- Active-set support invariance outside the $\delta$-boundary band: if $p \notin B_\delta$ and
$d(p, q) \le \delta$, then $p$ and $q$ belong to the exact same covering balls ($I_p = I_q$). -/
theorem activeIndexSet_eq_of_notMem_boundaryBand {c : V → M} {ε δ : ℝ} {p q : M}
    (hp : p ∉ boundaryBand c ε δ) (hpq : dist p q ≤ δ) :
    activeIndexSet c ε p = activeIndexSet c ε q := by
  rw [notMem_boundaryBand_iff] at hp
  ext i
  rw [mem_activeIndexSet_iff_dist, mem_activeIndexSet_iff_dist]
  have hgap : δ < |dist p (c i) - ε| := hp i
  constructor
  · intro hpi
    have hpi' : dist p (c i) < ε := by rwa [dist_comm]
    rw [abs_of_neg (sub_neg.mpr hpi')] at hgap
    linarith [dist_triangle (c i) p q, dist_comm (c i) p]
  · intro hqi
    by_contra! hge
    have hge' : ε ≤ dist p (c i) := by rwa [dist_comm] at hge
    rw [abs_of_nonneg (sub_nonneg.mpr hge')] at hgap
    linarith [dist_triangle p q (c i), dist_comm q (c i)]

/-- Sampled support invariance: under a $\delta$-perturbation, any sample index $\ell \notin
B_\delta$ satisfies $I_{x_\ell} = I_{x'_\ell}$. -/
theorem activeIndexSet_sample_eq_of_notMem_boundaryBand [Fintype L]
    {c : V → M} {ε δ : ℝ} {x x' : L → M} (hpert : IsDeltaPerturbation δ x x')
    {l : L} (hl : l ∉ sampleBoundaryBand c ε δ x) :
    activeIndexSet c ε (x l) = activeIndexSet c ε (x' l) :=
  activeIndexSet_eq_of_notMem_boundaryBand
    (mem_sampleBoundaryBand_iff_mem_boundaryBand.not.mp hl) (isDeltaPerturbation_iff.mp hpert l)

end BoundaryBand

/-! ### 3. Vector $\ell^1$ Distance, Frobenius Distance, and Regionwise Lipschitz Kernels -/

section NormsAndRegionwiseLipschitz

/-- Vector $\ell^1$ distance $\|u - v\|_1 = \sum_{i \in V} |u_i - v_i|$ on $\mathbb{R}^V$. -/
def vecL1Dist {V : Type*} [Fintype V] (u v : V → ℝ) : ℝ := ∑ i : V, |u i - v i|
/-- Unfolding formula for `vecL1Dist`. -/
lemma vecL1Dist_def {V : Type*} [Fintype V] :
    vecL1Dist = fun u v : V → ℝ ↦ ∑ i : V, |u i - v i| := by unfold vecL1Dist; rfl
/-- Evaluation of `vecL1Dist`. -/
@[simp, grind =]
lemma vecL1Dist_apply {V : Type*} [Fintype V] (u v : V → ℝ) :
    vecL1Dist u v = ∑ i : V, |u i - v i| := by unfold vecL1Dist; rfl
/-- Nonnegativity of `vecL1Dist`. -/
lemma vecL1Dist_nonneg {V : Type*} [Fintype V] (u v : V → ℝ) : 0 ≤ vecL1Dist u v := by
  rw [vecL1Dist_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- Zero self-distance for `vecL1Dist`. -/
lemma vecL1Dist_self {V : Type*} [Fintype V] (u : V → ℝ) : vecL1Dist u u = 0 := by simp
/-- Symmetry of `vecL1Dist`. -/
lemma vecL1Dist_comm {V : Type*} [Fintype V] (u v : V → ℝ) : vecL1Dist u v = vecL1Dist v u := by
  simp only [vecL1Dist_apply]; exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (u i) (v i)
/-- Triangle inequality for `vecL1Dist`. -/
lemma vecL1Dist_triangle {V : Type*} [Fintype V] (u v w : V → ℝ) :
    vecL1Dist u w ≤ vecL1Dist u v + vecL1Dist v w := by
  simp only [vecL1Dist_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_le (u i) (v i) (w i)

/-- Crude probability-simplex $\ell^1$ bound: for probability vectors $u, v \in \Delta^{|V|-1}$,
$\|u - v\|_1 \le 2$. -/
theorem vecL1Dist_prob_le_two {V : Type*} [Fintype V] {u v : V → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i : V, u i = 1)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i : V, v i = 1) :
    vecL1Dist u v ≤ 2 := by
  rw [vecL1Dist_apply]
  calc
    ∑ i : V, |u i - v i| ≤ ∑ i : V, (u i + v i) := Finset.sum_le_sum fun i _ ↦ by
      simpa [abs_of_nonneg (hu0 i), abs_of_nonneg (hv0 i)] using abs_sub (u i) (v i)
    _ = (∑ i : V, u i) + ∑ i : V, v i := Finset.sum_add_distrib
    _ = 2 := by linarith

/-- Every pair of membership vectors satisfies $\|w(p) - w'(q)\|_1 \le 2$. -/
theorem vecL1Dist_membershipVec_le_two {M M' V : Type*} [Fintype V]
    (κ : M → FinProbMeasure V) (κ' : M' → FinProbMeasure V) (p : M) (q : M') :
    vecL1Dist (membershipVec κ p) (membershipVec κ' q) ≤ 2 :=
  vecL1Dist_prob_le_two
    (fun i ↦ (membershipVec_mem_Icc κ p i).1) (sum_membershipVec κ p)
    (fun i ↦ (membershipVec_mem_Icc κ' q i).1) (sum_membershipVec κ' q)

/-- Matrix Frobenius distance $\|A - B\|_{\mathrm{F}} =
\sqrt{\sum_{i, j \in V} (A_{ij} - B_{ij})^2}$ on $\mathbb{R}^{V \times V}$. -/
noncomputable def matrixFrobeniusDist {V : Type*} [Fintype V] (A B : Matrix V V ℝ) : ℝ :=
  Real.sqrt (∑ i : V, ∑ j : V, (A i j - B i j) ^ 2)
/-- Unfolding formula for `matrixFrobeniusDist`. -/
lemma matrixFrobeniusDist_def {V : Type*} [Fintype V] :
    matrixFrobeniusDist =
      fun A B : Matrix V V ℝ ↦ Real.sqrt (∑ i : V, ∑ j : V, (A i j - B i j) ^ 2) := by
  unfold matrixFrobeniusDist; rfl
/-- Evaluation of `matrixFrobeniusDist`. -/
@[simp, grind =]
lemma matrixFrobeniusDist_apply {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    matrixFrobeniusDist A B = Real.sqrt (∑ i : V, ∑ j : V, (A i j - B i j) ^ 2) := by
  unfold matrixFrobeniusDist; rfl

open scoped Matrix.Norms.Frobenius in
/-- Canonical bridge identifying `matrixFrobeniusDist A B` with the Mathlib Frobenius norm
`‖A - B‖` (`Matrix.Norms.Frobenius`). -/
theorem matrixFrobeniusDist_eq_frobenius_norm {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    matrixFrobeniusDist A B = ‖A - B‖ := by
  rw [matrixFrobeniusDist_apply, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Nonnegativity of `matrixFrobeniusDist`. -/
lemma matrixFrobeniusDist_nonneg {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    0 ≤ matrixFrobeniusDist A B := by rw [matrixFrobeniusDist_apply]; exact Real.sqrt_nonneg _
/-- Zero self-distance for `matrixFrobeniusDist`. -/
lemma matrixFrobeniusDist_self {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    matrixFrobeniusDist A A = 0 := by simp
/-- Symmetry of `matrixFrobeniusDist`. -/
lemma matrixFrobeniusDist_comm {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    matrixFrobeniusDist A B = matrixFrobeniusDist B A := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobeniusDist_eq_frobenius_norm, matrixFrobeniusDist_eq_frobenius_norm, norm_sub_rev]
/-- Triangle inequality for `matrixFrobeniusDist`. -/
lemma matrixFrobeniusDist_triangle {V : Type*} [Fintype V] (A B C : Matrix V V ℝ) :
    matrixFrobeniusDist A C ≤ matrixFrobeniusDist A B + matrixFrobeniusDist B C := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobeniusDist_eq_frobenius_norm, matrixFrobeniusDist_eq_frobenius_norm,
    matrixFrobeniusDist_eq_frobenius_norm]
  simpa only [sub_add_sub_cancel] using norm_add_le (A - B) (B - C)

/-- Convexity bound for `matrixFrobeniusDist` on nonnegative weighted matrix combinations. -/
theorem matrixFrobeniusDist_sum_smul_le {L V : Type*} [Fintype L] [Fintype V]
    {w : L → ℝ} (hw : ∀ l, 0 ≤ w l) (F G : L → Matrix V V ℝ) :
    matrixFrobeniusDist (∑ l : L, w l • F l) (∑ l : L, w l • G l) ≤
      ∑ l : L, w l * matrixFrobeniusDist (F l) (G l) := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobeniusDist_eq_frobenius_norm]
  have hsub : (∑ l : L, w l • F l) - (∑ l : L, w l • G l) = ∑ l : L, w l • (F l - G l) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ (smul_sub (w l) (F l) (G l)).symm
  rw [hsub]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw l), matrixFrobeniusDist_eq_frobenius_norm]

section RegionwiseLipschitzDefs

variable {V M : Type*} [PseudoMetricSpace M] [Fintype V]

/-- Regionwise Lipschitz continuity of a membership rule $\kappa$ on a subset $A \subseteq M$:
whenever $p, q \in A$ share the same active ball set $I_p = I_q$, $\|w(p) - w(q)\|_1 \le L_\kappa
d(p, q)$. -/
def IsRegionwiseLipschitzOn (A : Set M) (c : V → M) (ε Lκ : ℝ) (κ : M → FinProbMeasure V) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, activeIndexSet c ε p = activeIndexSet c ε q →
    vecL1Dist (membershipVec κ p) (membershipVec κ q) ≤ Lκ * dist p q
/-- Unfolding formula for `IsRegionwiseLipschitzOn`. -/
lemma isRegionwiseLipschitzOn_def (A : Set M) (c : V → M) (ε Lκ : ℝ) (κ : M → FinProbMeasure V) :
    IsRegionwiseLipschitzOn A c ε Lκ κ =
      (∀ p ∈ A, ∀ q ∈ A, activeIndexSet c ε p = activeIndexSet c ε q →
        vecL1Dist (membershipVec κ p) (membershipVec κ q) ≤ Lκ * dist p q) := by
  unfold IsRegionwiseLipschitzOn; rfl
/-- Characterization of `IsRegionwiseLipschitzOn`. -/
@[simp, grind =]
lemma isRegionwiseLipschitzOn_iff {A : Set M} {c : V → M} {ε Lκ : ℝ} {κ : M → FinProbMeasure V} :
    IsRegionwiseLipschitzOn A c ε Lκ κ ↔
      ∀ p ∈ A, ∀ q ∈ A, activeIndexSet c ε p = activeIndexSet c ε q →
        vecL1Dist (membershipVec κ p) (membershipVec κ q) ≤ Lκ * dist p q := by
  unfold IsRegionwiseLipschitzOn; rfl

/-- Whole-space regionwise Lipschitz continuity of $\kappa : M \to \mathrm{FinProbMeasure}\,V$:
$\|w(p) - w(q)\|_1 \le L_\kappa d(p, q)$ whenever $I_p = I_q$. -/
def IsRegionwiseLipschitz (c : V → M) (ε Lκ : ℝ) (κ : M → FinProbMeasure V) : Prop :=
  IsRegionwiseLipschitzOn Set.univ c ε Lκ κ
/-- Unfolding formula for `IsRegionwiseLipschitz`. -/
lemma isRegionwiseLipschitz_def (c : V → M) (ε Lκ : ℝ) (κ : M → FinProbMeasure V) :
    IsRegionwiseLipschitz c ε Lκ κ = IsRegionwiseLipschitzOn Set.univ c ε Lκ κ := by
  unfold IsRegionwiseLipschitz; rfl
/-- Characterization of `IsRegionwiseLipschitz`. -/
@[simp, grind =]
lemma isRegionwiseLipschitz_iff {c : V → M} {ε Lκ : ℝ} {κ : M → FinProbMeasure V} :
    IsRegionwiseLipschitz c ε Lκ κ ↔
      ∀ p q : M, activeIndexSet c ε p = activeIndexSet c ε q →
        vecL1Dist (membershipVec κ p) (membershipVec κ q) ≤ Lκ * dist p q := by
  simp [isRegionwiseLipschitz_def]
/-- Restriction of `IsRegionwiseLipschitz` to any subset $A \subseteq M$. -/
lemma IsRegionwiseLipschitz.on_set {c : V → M} {ε Lκ : ℝ} {κ : M → FinProbMeasure V}
    (h : IsRegionwiseLipschitz c ε Lκ κ) (A : Set M) : IsRegionwiseLipschitzOn A c ε Lκ κ := by
  rw [isRegionwiseLipschitz_iff] at h; rw [isRegionwiseLipschitzOn_iff]
  exact fun p _ q _ hI ↦ h p q hI

/-- Reverse triangle inequality estimate for radial scores on active balls: if $\rho$ is
$L_\rho$-Lipschitz on $[0, \varepsilon)$ with $L_\rho \ge 0$, then for $i \in I_p \cap I_q$,
$|\rho(d(p, c_i)) - \rho(d(q, c_i))| \le L_\rho |d(p, c_i) - d(q, c_i)| \le L_\rho d(p, q)$. -/
theorem abs_radial_sub_le {c : V → M} {ε Lρ : ℝ} {ρ : ℝ → ℝ} (hLρ : 0 ≤ Lρ)
    (hLip : ∀ r₁ r₂, 0 ≤ r₁ → r₁ < ε → 0 ≤ r₂ → r₂ < ε → |ρ r₁ - ρ r₂| ≤ Lρ * |r₁ - r₂|)
    {p q : M} {i : V} (hip : i ∈ activeIndexSet c ε p) (hiq : i ∈ activeIndexSet c ε q) :
    |ρ (dist p (c i)) - ρ (dist q (c i))| ≤ Lρ * |dist p (c i) - dist q (c i)| ∧
      Lρ * |dist p (c i) - dist q (c i)| ≤ Lρ * dist p q := by
  have hp_lt : dist p (c i) < ε := by rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp hip
  have hq_lt : dist q (c i) < ε := by rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp hiq
  exact ⟨hLip _ _ dist_nonneg hp_lt dist_nonneg hq_lt,
    mul_le_mul_of_nonneg_left (abs_dist_sub_le p q (c i)) hLρ⟩

end RegionwiseLipschitzDefs

/-- Quotient $\ell^1$ stability bound for normalized nonnegative active scores: if $\sum_{j \in I}
a_j \ge m > 0$ and $\sum_{j \in I} b_j > 0$ with $b_i \ge 0$ on $I$, then
$\sum_{i \in I} |a_i / Z_a - b_i / Z_b| \le \frac{2}{m} \sum_{i \in I} |a_i - b_i|$. -/
theorem sum_abs_normalized_sub_le {V : Type*} (I : Finset V) {a b : V → ℝ} {m : ℝ}
    (hm : 0 < m) (hb0 : ∀ i ∈ I, 0 ≤ b i)
    (hZa : m ≤ ∑ j ∈ I, a j) (hZb : 0 < ∑ j ∈ I, b j) :
    ∑ i ∈ I, |a i / (∑ j ∈ I, a j) - b i / (∑ j ∈ I, b j)| ≤
      (2 / m) * ∑ i ∈ I, |a i - b i| := by
  set Za := ∑ j ∈ I, a j
  set Zb := ∑ j ∈ I, b j
  have hZa_pos : 0 < Za := hm.trans_le hZa
  have hZa_ne : Za ≠ 0 := hZa_pos.ne'
  have hZb_ne : Zb ≠ 0 := hZb.ne'
  have hpt : ∀ i ∈ I, |a i / Za - b i / Zb| ≤ |a i - b i| / Za + b i * (|Zb - Za| / (Za * Zb)) := by
    intro i hi
    have hident : a i / Za - b i / Zb = (a i - b i) / Za + b i * ((Zb - Za) / (Za * Zb)) := by
      field_simp; ring
    rw [hident]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hZa_pos, abs_mul, abs_of_nonneg (hb0 i hi), abs_div,
      abs_of_pos (mul_pos hZa_pos hZb)]
  calc
    ∑ i ∈ I, |a i / Za - b i / Zb|
      ≤ ∑ i ∈ I, (|a i - b i| / Za + b i * (|Zb - Za| / (Za * Zb))) := Finset.sum_le_sum hpt
    _ = (∑ i ∈ I, |a i - b i|) / Za + (∑ i ∈ I, b i) * (|Zb - Za| / (Za * Zb)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    _ = (∑ i ∈ I, |a i - b i|) / Za + |Zb - Za| / Za := by
      have hcancel : Zb * (|Zb - Za| / (Za * Zb)) = |Zb - Za| / Za := by field_simp
      rw [hcancel]
    _ ≤ (∑ i ∈ I, |a i - b i|) / Za + (∑ i ∈ I, |a i - b i|) / Za := by
      have hZdiff : |Zb - Za| ≤ ∑ i ∈ I, |a i - b i| := by
        rw [show Zb - Za = ∑ i ∈ I, (b i - a i) from (Finset.sum_sub_distrib b a).symm]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (b i) (a i))
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hZdiff hZa_pos.le)
    _ = (2 / Za) * ∑ i ∈ I, |a i - b i| := by ring
    _ ≤ (2 / m) * ∑ i ∈ I, |a i - b i| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hm hZa)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Localized radial-basis assignments are regionwise Lipschitz on any subset $A \subseteq M$ where
$\rho$ is $L_\rho$-Lipschitz on $[0, \varepsilon)$ and the active score normalizer $Z_p =
\sum_{j \in I_p} \rho(d(p, c_j))$ is bounded below by $m > 0$. -/
theorem isRegionwiseLipschitzOn_radialKernel {V M : Type*} [PseudoMetricSpace M] [Fintype V]
    (A : Set M) (c : V → M) (ε : ℝ) (hcov : IsCover (coverBall c ε))
    (ρ : ℝ → ℝ) (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r)
    {Lρ m : ℝ} (hLρ : 0 ≤ Lρ) (hm : 0 < m)
    (hLip : ∀ r₁ r₂, 0 ≤ r₁ → r₁ < ε → 0 ≤ r₂ → r₂ < ε → |ρ r₁ - ρ r₂| ≤ Lρ * |r₁ - r₂|)
    (hZ : ∀ p ∈ A, m ≤ ∑ j ∈ activeIndexSet c ε p, ρ (dist p (c j))) :
    IsRegionwiseLipschitzOn A c ε (2 * (Fintype.card V : ℝ) * Lρ / m)
      (radialKernel c ε hcov ρ hρ0 hρ1) := by
  classical
  rw [isRegionwiseLipschitzOn_iff]
  intro p hp q hq hI
  have hsum_univ : vecL1Dist (membershipVec (radialKernel c ε hcov ρ hρ0 hρ1) p)
      (membershipVec (radialKernel c ε hcov ρ hρ0 hρ1) q) =
      ∑ i ∈ activeIndexSet c ε p,
        |ρ (dist p (c i)) / (∑ j ∈ activeIndexSet c ε p, ρ (dist p (c j))) -
          ρ (dist q (c i)) / (∑ j ∈ activeIndexSet c ε p, ρ (dist q (c j)))| := by
    rw [vecL1Dist_apply, ← Finset.sum_subset (Finset.subset_univ (activeIndexSet c ε p))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [membershipVec_apply, membershipVec_apply, radialKernel_singleton, radialKernel_singleton]
      simp only [hi, ↓reduceIte, ← hI]
    · intro i _ hi
      have hiq : i ∉ activeIndexSet c ε q := hI ▸ hi
      rw [membershipVec_apply, membershipVec_apply, radialKernel_singleton, radialKernel_singleton]
      simp only [hi, hiq, ↓reduceIte, sub_self, abs_zero]
  rw [hsum_univ]
  have hZq_ge : m ≤ ∑ j ∈ activeIndexSet c ε p, ρ (dist q (c j)) := by
    simpa [← hI] using hZ q hq
  calc
    ∑ i ∈ activeIndexSet c ε p,
        |ρ (dist p (c i)) / (∑ j ∈ activeIndexSet c ε p, ρ (dist p (c j))) -
          ρ (dist q (c i)) / (∑ j ∈ activeIndexSet c ε p, ρ (dist q (c j)))|
      ≤ (2 / m) * ∑ i ∈ activeIndexSet c ε p, |ρ (dist p (c i)) - ρ (dist q (c i))| :=
      sum_abs_normalized_sub_le _ hm (fun _ _ ↦ hρ0 _ dist_nonneg) (hZ p hp) (hm.trans_le hZq_ge)
    _ ≤ (2 / m) * ∑ _i ∈ activeIndexSet c ε p, (Lρ * dist p q) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
      have hrad := abs_radial_sub_le hLρ hLip hi (hI ▸ hi)
      exact hrad.1.trans hrad.2
    _ = (2 * ((activeIndexSet c ε p).card : ℝ) * Lρ / m) * dist p q := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * (Fintype.card V : ℝ) * Lρ / m) * dist p q := by
      have hcard : ((activeIndexSet c ε p).card : ℝ) ≤ Fintype.card V :=
        Nat.cast_le.mpr (Finset.card_le_univ _)
      have hmul : 2 * ((activeIndexSet c ε p).card : ℝ) * Lρ ≤ 2 * (Fintype.card V : ℝ) * Lρ :=
        mul_le_mul_of_nonneg_right (by linarith) hLρ
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul hm.le) dist_nonneg

/-- Whole-space regionwise Lipschitz continuity of `radialKernel`: if $\rho$ is $L_\rho$-Lipschitz
and bounded below by $m > 0$ on $[0, \varepsilon)$, then `radialKernel` is regionwise Lipschitz with
constant $2 |V| L_\rho / m$. -/
theorem isRegionwiseLipschitz_radialKernel {V M : Type*} [PseudoMetricSpace M] [Fintype V]
    (c : V → M) (ε : ℝ) (hcov : IsCover (coverBall c ε))
    (ρ : ℝ → ℝ) (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r)
    {Lρ m : ℝ} (hLρ : 0 ≤ Lρ) (hm : 0 < m)
    (hLip : ∀ r₁ r₂, 0 ≤ r₁ → r₁ < ε → 0 ≤ r₂ → r₂ < ε → |ρ r₁ - ρ r₂| ≤ Lρ * |r₁ - r₂|)
    (hlow : ∀ r, 0 ≤ r → r < ε → m ≤ ρ r) :
    IsRegionwiseLipschitz c ε (2 * (Fintype.card V : ℝ) * Lρ / m)
      (radialKernel c ε hcov ρ hρ0 hρ1) := by
  rw [isRegionwiseLipschitz_def]
  refine isRegionwiseLipschitzOn_radialKernel Set.univ c ε hcov ρ hρ0 hρ1 hLρ hm hLip fun p _ ↦ ?_
  obtain ⟨j, hj⟩ := activeIndexSet_nonempty_of_isCover hcov p
  have hj_lt : dist p (c j) < ε := by rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp hj
  exact (hlow _ dist_nonneg hj_lt).trans
    (Finset.single_le_sum (fun k _ ↦ hρ0 _ dist_nonneg) hj)

/-- The uniform-on-support kernel is constant on each fixed active-set region, hence regionwise
Lipschitz with constant $L_\kappa = 0$. -/
theorem isRegionwiseLipschitz_uniformKernel {V M : Type*} [PseudoMetricSpace M] [Fintype V]
    (c : V → M) (ε : ℝ) (hcov : IsCover (coverBall c ε)) :
    IsRegionwiseLipschitz c ε 0 (uniformKernel c ε hcov) := by
  classical
  rw [isRegionwiseLipschitz_iff]
  intro p q hI
  have heq : membershipVec (uniformKernel c ε hcov) p =
      membershipVec (uniformKernel c ε hcov) q := by
    ext i; simp only [membershipVec_apply, uniformKernel_singleton, hI]
  rw [heq, vecL1Dist_self, zero_mul]

/-- Explicit Lipschitz estimate $|\exp(-\gamma r_1^2) - \exp(-\gamma r_2^2)| \le 2 \gamma
\varepsilon |r_1 - r_2|$ for `gaussianProfile` on $[0, \varepsilon)$ when $\gamma \ge 0$. -/
theorem abs_gaussianProfile_sub_le {γ ε : ℝ} (hγ : 0 ≤ γ)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h₁ : r₁ < ε) (hr₂ : 0 ≤ r₂) (h₂ : r₂ < ε) :
    |gaussianProfile γ r₁ - gaussianProfile γ r₂| ≤ (2 * γ * ε) * |r₁ - r₂| := by
  have aux : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < ε →
      |gaussianProfile γ a - gaussianProfile γ b| ≤ (2 * γ * ε) * |a - b| := by
    intro a b ha hab hb
    have hga : 0 ≤ γ * a ^ 2 := by positivity
    have hdiff : 0 ≤ γ * b ^ 2 - γ * a ^ 2 := by nlinarith [show a ^ 2 ≤ b ^ 2 by nlinarith]
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianProfile_antitone hγ ha hab)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    simp only [gaussianProfile_apply]
    have hfact : Real.exp (-γ * a ^ 2) - Real.exp (-γ * b ^ 2) =
        Real.exp (-γ * a ^ 2) * (1 - Real.exp (-(γ * b ^ 2 - γ * a ^ 2))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hfact]
    have hexp_le_one : Real.exp (-γ * a ^ 2) ≤ 1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]; linarith
    have hone_sub_nonneg : 0 ≤ 1 - Real.exp (-(γ * b ^ 2 - γ * a ^ 2)) := by
      have hexp : Real.exp (-(γ * b ^ 2 - γ * a ^ 2)) ≤ 1 := by
        rw [← Real.exp_zero, Real.exp_le_exp]; linarith
      linarith
    calc
      Real.exp (-γ * a ^ 2) * (1 - Real.exp (-(γ * b ^ 2 - γ * a ^ 2)))
        ≤ 1 * (1 - Real.exp (-(γ * b ^ 2 - γ * a ^ 2))) :=
        mul_le_mul_of_nonneg_right hexp_le_one hone_sub_nonneg
      _ ≤ γ * b ^ 2 - γ * a ^ 2 := by linarith [Real.add_one_le_exp (-(γ * b ^ 2 - γ * a ^ 2))]
      _ = γ * (b + a) * (b - a) := by ring
      _ ≤ (2 * γ * ε) * (b - a) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr hab)
  rcases le_total r₁ r₂ with h12 | h21
  · exact aux r₁ r₂ hr₁ h12 h₂
  · rw [abs_sub_comm, abs_sub_comm r₁ r₂]; exact aux r₂ r₁ hr₂ h21 h₁

/-- The localized Gaussian radial-basis kernel is regionwise Lipschitz for $\gamma \ge 0$ and
$\varepsilon > 0$ with explicit constant $4 |V| \gamma \varepsilon \exp(\gamma \varepsilon^2)$. -/
theorem isRegionwiseLipschitz_gaussianKernel {V M : Type*} [PseudoMetricSpace M] [Fintype V]
    (c : V → M) {ε : ℝ} (hε : 0 < ε) (hcov : IsCover (coverBall c ε))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    IsRegionwiseLipschitz c ε
      (4 * (Fintype.card V : ℝ) * γ * ε * Real.exp (γ * ε ^ 2))
      (gaussianKernel c ε hcov γ) := by
  rw [gaussianKernel_def]
  have hrad := isRegionwiseLipschitz_radialKernel c ε hcov (gaussianProfile γ)
    (gaussianProfile_nonneg γ) (gaussianProfile_pos γ)
    (Lρ := 2 * γ * ε) (m := Real.exp (-γ * ε ^ 2)) (by positivity) (Real.exp_pos _)
    (fun _ _ hr₁ h₁ hr₂ h₂ ↦ abs_gaussianProfile_sub_le hγ hr₁ h₁ hr₂ h₂)
    (fun r hr hlt ↦ by simpa [gaussianProfile_apply] using gaussianProfile_antitone hγ hr hlt.le)
  have hconst : 2 * (Fintype.card V : ℝ) * (2 * γ * ε) / Real.exp (-γ * ε ^ 2) =
      4 * (Fintype.card V : ℝ) * γ * ε * Real.exp (γ * ε ^ 2) := by
    rw [show -γ * ε ^ 2 = -(γ * ε ^ 2) by ring, Real.exp_neg, div_inv_eq_mul]; ring
  rwa [hconst] at hrad

/-- Explicit Lipschitz estimate $|1 / (r_1 + \alpha) - 1 / (r_2 + \alpha)| \le \frac{1}{\alpha^2}
|r_1 - r_2|$ for `invDistProfile` on $[0, \infty)$ when $\alpha > 0$. -/
theorem abs_invDistProfile_sub_le {α : ℝ} (hα : 0 < α) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |invDistProfile α r₁ - invDistProfile α r₂| ≤ (1 / α ^ 2) * |r₁ - r₂| := by
  have hd1 : 0 < r₁ + α := by linarith
  have hd2 : 0 < r₂ + α := by linarith
  rw [invDistProfile_apply, invDistProfile_apply,
    show 1 / (r₁ + α) - 1 / (r₂ + α) = (r₂ - r₁) / ((r₁ + α) * (r₂ + α)) by field_simp; ring,
    abs_div, abs_of_pos (mul_pos hd1 hd2), abs_sub_comm, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- The localized inverse-distance radial-basis kernel is regionwise Lipschitz for $\alpha > 0$ and
$\varepsilon > 0$ with explicit constant $2 |V| (\varepsilon + \alpha) / \alpha^2$. -/
theorem isRegionwiseLipschitz_invDistKernel {V M : Type*} [PseudoMetricSpace M] [Fintype V]
    (c : V → M) {ε : ℝ} (hε : 0 < ε) (hcov : IsCover (coverBall c ε))
    {α : ℝ} (hα : 0 < α) :
    IsRegionwiseLipschitz c ε
      (2 * (Fintype.card V : ℝ) * (ε + α) / α ^ 2)
      (invDistKernel c ε hcov α hα) := by
  rw [invDistKernel_def]
  have hrad := isRegionwiseLipschitz_radialKernel c ε hcov (invDistProfile α)
    (fun _ hr ↦ (invDistProfile_pos hα hr).le) (fun _ hr _ ↦ invDistProfile_pos hα hr)
    (Lρ := 1 / α ^ 2) (m := 1 / (ε + α)) (by positivity) (by positivity)
    (fun _ _ hr₁ _ hr₂ _ ↦ abs_invDistProfile_sub_le hα hr₁ hr₂)
    (fun _ hr hlt ↦ by simpa [invDistProfile_apply] using invDistProfile_antitone hα hr hlt.le)
  have hconst : 2 * (Fintype.card V : ℝ) * (1 / α ^ 2) / (1 / (ε + α)) =
      2 * (Fintype.card V : ℝ) * (ε + α) / α ^ 2 := by
    have : ε + α ≠ 0 := by positivity
    field_simp
  rwa [hconst] at hrad

/-- Compactly supported truncated-linear radial profile $\rho(r) = \max(0, 1 - r / \varepsilon)$
that is positive on $[0, \varepsilon)$ and vanishes continuously for $r \ge \varepsilon$. -/
noncomputable def truncatedLinearProfile (ε r : ℝ) : ℝ := max 0 (1 - r / ε)
/-- Unfolding formula for `truncatedLinearProfile`. -/
lemma truncatedLinearProfile_def (ε : ℝ) :
    truncatedLinearProfile ε = fun r ↦ max 0 (1 - r / ε) := by unfold truncatedLinearProfile; rfl
/-- Evaluation of `truncatedLinearProfile`. -/
@[simp, grind =]
lemma truncatedLinearProfile_apply (ε r : ℝ) :
    truncatedLinearProfile ε r = max 0 (1 - r / ε) := by unfold truncatedLinearProfile; rfl
/-- Nonnegativity of `truncatedLinearProfile`. -/
lemma truncatedLinearProfile_nonneg (ε r : ℝ) : 0 ≤ truncatedLinearProfile ε r := by
  rw [truncatedLinearProfile_apply]; exact le_max_left 0 _
/-- Strict positivity of `truncatedLinearProfile` on $[0, \varepsilon)$ when $\varepsilon > 0$. -/
lemma truncatedLinearProfile_pos {ε r : ℝ} (hε : 0 < ε) (_hr0 : 0 ≤ r) (hr : r < ε) :
    0 < truncatedLinearProfile ε r := by
  rw [truncatedLinearProfile_apply]
  exact (sub_pos.mpr ((div_lt_one hε).mpr hr)).trans_le (le_max_right 0 _)
/-- `truncatedLinearProfile ε` vanishes identically for $r \ge \varepsilon$ ($\varepsilon > 0$). -/
lemma truncatedLinearProfile_eq_zero_of_ge {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r) :
    truncatedLinearProfile ε r = 0 := by
  rw [truncatedLinearProfile_apply, max_eq_left_iff]; linarith [(one_le_div hε).mpr hr]

/-- Global $(1 / \varepsilon)$-Lipschitz continuity of `truncatedLinearProfile ε` on $\mathbb{R}$
for $\varepsilon > 0$. -/
theorem abs_truncatedLinearProfile_sub_le {ε : ℝ} (hε : 0 < ε) (r₁ r₂ : ℝ) :
    |truncatedLinearProfile ε r₁ - truncatedLinearProfile ε r₂| ≤ (1 / ε) * |r₁ - r₂| := by
  rw [truncatedLinearProfile_apply, truncatedLinearProfile_apply]
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ abs_le.mpr
    ⟨by
      have h1 : max 0 b ≤ max 0 a + |a - b| := max_le
        (by linarith [le_max_left 0 a, abs_nonneg (a - b)])
        (by linarith [le_max_right 0 a, neg_abs_le (a - b)])
      linarith,
     by
      have h2 : max 0 a ≤ max 0 b + |a - b| := max_le
        (by linarith [le_max_left 0 b, abs_nonneg (a - b)])
        (by linarith [le_max_right 0 b, le_abs_self (a - b)])
      linarith⟩
  calc
    |max 0 (1 - r₁ / ε) - max 0 (1 - r₂ / ε)|
      ≤ |(1 - r₁ / ε) - (1 - r₂ / ε)| := hmax _ _
    _ = |(r₂ - r₁) / ε| := by congr 1; ring
    _ = (1 / ε) * |r₁ - r₂| := by
      rw [abs_div, abs_of_pos hε, abs_sub_comm, one_div, mul_comm, div_eq_mul_inv]

/-- Localized radial-basis assignment associated with `truncatedLinearProfile`. -/
noncomputable def truncatedLinearKernel {V M : Type*} [PseudoMetricSpace M] [Fintype V]
    (c : V → M) (ε : ℝ) (hε : 0 < ε) (hcov : IsCover (coverBall c ε)) :
    M → FinProbMeasure V :=
  radialKernel c ε hcov (truncatedLinearProfile ε)
    (fun r _ ↦ truncatedLinearProfile_nonneg ε r)
    (fun _ hr0 hr ↦ truncatedLinearProfile_pos hε hr0 hr)
/-- Unfolding formula for `truncatedLinearKernel`. -/
lemma truncatedLinearKernel_def {V M : Type*} [PseudoMetricSpace M] [Fintype V]
    (c : V → M) (ε : ℝ) (hε : 0 < ε) (hcov : IsCover (coverBall c ε)) :
    truncatedLinearKernel c ε hε hcov =
      radialKernel c ε hcov (truncatedLinearProfile ε)
        (fun r _ ↦ truncatedLinearProfile_nonneg ε r)
        (fun _ hr0 hr ↦ truncatedLinearProfile_pos hε hr0 hr) := by
  unfold truncatedLinearKernel; rfl
/-- Subordination of `truncatedLinearKernel` to the cover $(c, \varepsilon)$. -/
theorem isSubordinate_truncatedLinearKernel {V M : Type*} [PseudoMetricSpace M] [Fintype V]
    (c : V → M) (ε : ℝ) (hε : 0 < ε) (hcov : IsCover (coverBall c ε)) :
    IsSubordinate c ε (truncatedLinearKernel c ε hε hcov) := by
  rw [truncatedLinearKernel_def]; exact isSubordinate_radialKernel c ε hcov _ _ _

/-- Outside the $\delta$-boundary band ($\delta > 0$), `truncatedLinearKernel` is regionwise
Lipschitz with constant $2 |V| / \delta$. -/
theorem isRegionwiseLipschitzOn_truncatedLinearKernel {V M : Type*} [PseudoMetricSpace M]
    [Fintype V] [Nonempty V] (c : V → M) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hcov : IsCover (coverBall c ε)) :
    IsRegionwiseLipschitzOn (boundaryBand c ε δ)ᶜ c ε (2 * (Fintype.card V : ℝ) / δ)
      (truncatedLinearKernel c ε hε hcov) := by
  rw [truncatedLinearKernel_def]
  have hrad := isRegionwiseLipschitzOn_radialKernel (boundaryBand c ε δ)ᶜ c ε hcov
    (truncatedLinearProfile ε)
    (fun r _ ↦ truncatedLinearProfile_nonneg ε r)
    (fun _ hr0 hr ↦ truncatedLinearProfile_pos hε hr0 hr)
    (Lρ := 1 / ε) (m := δ / ε) (by positivity) (by positivity)
    (fun r₁ r₂ _ _ _ _ ↦ abs_truncatedLinearProfile_sub_le hε r₁ r₂)
    (fun p hp ↦ by
      rw [Set.mem_compl_iff, notMem_boundaryBand_iff] at hp
      obtain ⟨j, hj⟩ := activeIndexSet_nonempty_of_isCover hcov p
      have hj_lt : dist p (c j) < ε := by rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp hj
      have hpj := hp j
      rw [abs_of_neg (sub_neg.mpr hj_lt)] at hpj
      have hterm : δ / ε ≤ truncatedLinearProfile ε (dist p (c j)) := by
        rw [truncatedLinearProfile_apply]
        refine le_trans ?_ (le_max_right 0 _)
        rw [← show (ε - dist p (c j)) / ε = 1 - dist p (c j) / ε by rw [sub_div, div_self hε.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hε.le
      exact hterm.trans
        (Finset.single_le_sum (fun k _ ↦ truncatedLinearProfile_nonneg ε (dist p (c k))) hj))
  have hconst : 2 * (Fintype.card V : ℝ) * (1 / ε) / (δ / ε) = 2 * (Fintype.card V : ℝ) / δ := by
    field_simp
  rwa [hconst] at hrad

end NormsAndRegionwiseLipschitz

/-! ### 4. Fixed-Cover Perturbation Stability and Binary Discontinuity Witness -/

section FixedCoverStability

/-- Pointwise membership $\ell^1$ bound outside the $\delta$-boundary band on a region $A$:
if $p \notin B_\delta$ and $d(p, q) \le \delta$ with $p, q \in A$, then $\|w(p) - w(q)\|_1 \le
L_\kappa \delta$. -/
theorem vecL1Dist_membershipVec_le_of_notMem_boundaryBand {V M : Type*} [PseudoMetricSpace M]
    [Fintype V] [Nonempty V] {A : Set M} {c : V → M} {ε δ Lκ : ℝ} {κ : M → FinProbMeasure V}
    (hLip : IsRegionwiseLipschitzOn A c ε Lκ κ) (hLκ : 0 ≤ Lκ)
    {p q : M} (hpA : p ∈ A) (hqA : q ∈ A) (hpB : p ∉ boundaryBand c ε δ) (hpq : dist p q ≤ δ) :
    vecL1Dist (membershipVec κ p) (membershipVec κ q) ≤ Lκ * δ :=
  ((isRegionwiseLipschitzOn_iff.mp hLip) p hpA q hqA
    (activeIndexSet_eq_of_notMem_boundaryBand hpB hpq)).trans (mul_le_mul_of_nonneg_left hpq hLκ)

/-- Convexity of vector $\ell^1$ distance for sampled vertex weight distributions:
$\|\nu_X - \nu_{X'}\|_1 \le \sum_{\ell \in L} \|w(x_\ell) - w(x'_\ell)\|_1 \mu(\{\ell\})$. -/
theorem vecL1Dist_sampledVertexWeight_le_sum {L V M : Type*} [Fintype L] [Fintype V]
    (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x x' : L → M) :
    vecL1Dist (sampledVertexWeight μ κ x) (sampledVertexWeight μ κ x') ≤
      ∑ l : L, vecL1Dist (membershipVec κ (x l)) (membershipVec κ (x' l)) * μ {l} := by
  rw [vecL1Dist_apply]
  calc
    ∑ i : V, |sampledVertexWeight μ κ x i - sampledVertexWeight μ κ x' i|
      = ∑ i : V, |∑ l : L, (membershipVec κ (x l) i - membershipVec κ (x' l) i) * μ {l}| :=
      Finset.sum_congr rfl fun i _ ↦ by rw [sampledVertexWeight_sub]
    _ ≤ ∑ i : V, ∑ l : L, |(membershipVec κ (x l) i - membershipVec κ (x' l) i) * μ {l}| :=
      Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : V, ∑ l : L, |membershipVec κ (x l) i - membershipVec κ (x' l) i| * μ {l} :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [abs_mul, abs_of_nonneg (μ.nonneg {l})]
    _ = ∑ l : L, vecL1Dist (membershipVec κ (x l)) (membershipVec κ (x' l)) * μ {l} := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [vecL1Dist_apply, Finset.sum_mul]

private lemma nonneg_delta_of_finProbMeasure {L M : Type*} [PseudoMetricSpace M] [Fintype L]
    (μ : FinProbMeasure L) {δ : ℝ} {x x' : L → M} (hpert : IsDeltaPerturbation δ x x') :
    0 ≤ δ := by
  have hne : Nonempty L := by
    by_contra! h; have hzero : ∑ l : L, μ {l} = 0 := by simp
    linarith [μ.sum_singleton_univ]
  obtain ⟨l₀⟩ := hne
  exact dist_nonneg.trans (isDeltaPerturbation_iff.mp hpert l₀)

/-- Symmetric rank-one outer product matrix $u u^\top \in \mathbb{R}^{V \times V}$ with entries
$(u u^\top)_{ij} = u_i u_j$. -/
def rankOneOuter {V : Type*} (u : V → ℝ) : Matrix V V ℝ := Matrix.of fun i j ↦ u i * u j
/-- Unfolding formula for `rankOneOuter`. -/
lemma rankOneOuter_def {V : Type*} (u : V → ℝ) :
    rankOneOuter u = Matrix.of fun i j ↦ u i * u j := by unfold rankOneOuter; rfl
/-- Entrywise evaluation of `rankOneOuter`. -/
@[simp, grind =]
lemma rankOneOuter_apply {V : Type*} (u : V → ℝ) (i j : V) :
    rankOneOuter u i j = u i * u j := by unfold rankOneOuter; rfl
/-- Symmetry $(u u^\top)^\top = u u^\top$ of `rankOneOuter`. -/
lemma rankOneOuter_transpose {V : Type*} (u : V → ℝ) : (rankOneOuter u)ᵀ = rankOneOuter u := by
  ext i j; simp [mul_comm]

/-- Decomposition of the soft overlap matrix as a $\mu$-weighted sum of rank-one outer products
$Q_X = \sum_{\ell \in L} \mu(\{\ell\}) \, w(x_\ell) w(x_\ell)^\top$. -/
theorem sampledSoftOverlap_eq_sum_rankOneOuter {L V M : Type*} [Fintype L] [Fintype V]
    (μ : FinProbMeasure L) (κ : M → FinProbMeasure V) (x : L → M) :
    sampledSoftOverlap μ κ x = ∑ l : L, μ {l} • rankOneOuter (membershipVec κ (x l)) := by
  ext i j; rw [sampledSoftOverlap_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∑ a ∈ s, (f a) ^ 2 ≤ (∑ a ∈ s, f a) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hsum : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hfs
    have hstep := ih hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; nlinarith

/-- Rank-one outer-product Frobenius bound: for any two probability vectors $u, v \in
\Delta^{|V|-1}$, $\|u u^\top - v v^\top\|_{\mathrm{F}} \le 2 \|u - v\|_1$. -/
theorem rankOneOuter_frobenius_le {V : Type*} [Fintype V] {u v : V → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i : V, u i = 1)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i : V, v i = 1) :
    matrixFrobeniusDist (rankOneOuter u) (rankOneOuter v) ≤ 2 * vecL1Dist u v := by
  rw [matrixFrobeniusDist_apply]
  refine (Real.sqrt_le_left (mul_nonneg zero_le_two (vecL1Dist_nonneg u v))).mpr ?_
  have hsq1 : (∑ i : V, ∑ j : V, (rankOneOuter u i j - rankOneOuter v i j) ^ 2) ≤
      (∑ i : V, ∑ j : V, |u i * u j - v i * v j|) ^ 2 := by
    calc
      (∑ i : V, ∑ j : V, (rankOneOuter u i j - rankOneOuter v i j) ^ 2)
        = ∑ i : V, ∑ j : V, |u i * u j - v i * v j| ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs]
      _ ≤ ∑ i : V, (∑ j : V, |u i * u j - v i * v j|) ^ 2 :=
        Finset.sum_le_sum fun _ _ ↦ sum_sq_le_sq_sum Finset.univ _ fun _ _ ↦ abs_nonneg _
      _ ≤ (∑ i : V, ∑ j : V, |u i * u j - v i * v j|) ^ 2 :=
        sum_sq_le_sq_sum Finset.univ _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hl1 : (∑ i : V, ∑ j : V, |u i * u j - v i * v j|) ≤ 2 * vecL1Dist u v := by
    calc
      (∑ i : V, ∑ j : V, |u i * u j - v i * v j|)
        ≤ ∑ i : V, ∑ j : V, (|u i - v i| * u j + v i * |u j - v j|) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [show u i * u j - v i * v j = (u i - v i) * u j + v i * (u j - v j) by ring]
          exact (abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_of_nonneg (hu0 j), abs_mul, abs_of_nonneg (hv0 i)])
      _ = (∑ i : V, |u i - v i| * ∑ j : V, u j) + (∑ i : V, v i) * ∑ j : V, |u j - v j| := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * vecL1Dist u v := by rw [hu1, hv1, vecL1Dist_apply]; simp_rw [mul_one, one_mul]; ring
  exact hsq1.trans (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hl1 2)

/-- Specialization of `rankOneOuter_frobenius_le` to membership vectors. -/
theorem rankOneOuter_membershipVec_frobenius_le {M M' V : Type*} [Fintype V]
    (κ : M → FinProbMeasure V) (κ' : M' → FinProbMeasure V) (p : M) (q : M') :
    matrixFrobeniusDist (rankOneOuter (membershipVec κ p)) (rankOneOuter (membershipVec κ' q)) ≤
      2 * vecL1Dist (membershipVec κ p) (membershipVec κ' q) :=
  rankOneOuter_frobenius_le
    (fun i ↦ (membershipVec_mem_Icc κ p i).1) (sum_membershipVec κ p)
    (fun i ↦ (membershipVec_mem_Icc κ' q i).1) (sum_membershipVec κ' q)

section SampledStabilityBounds

variable {L V M : Type*} [PseudoMetricSpace M] [Fintype L] [Fintype V] [Nonempty V]

/-- Sampled pointwise $\ell^1$ bound outside $B_\delta$: if $\ell \notin B_\delta$ and $x'$ is a
$\delta$-perturbation of $x$, then $\|w(x_\ell) - w(x'_\ell)\|_1 \le L_\kappa \delta$. -/
theorem vecL1Dist_sample_le_of_notMem_boundaryBand {c : V → M} {ε δ Lκ : ℝ}
    {κ : M → FinProbMeasure V} (hLip : IsRegionwiseLipschitz c ε Lκ κ) (hLκ : 0 ≤ Lκ)
    {x x' : L → M} (hpert : IsDeltaPerturbation δ x x')
    {l : L} (hl : l ∉ sampleBoundaryBand c ε δ x) :
    vecL1Dist (membershipVec κ (x l)) (membershipVec κ (x' l)) ≤ Lκ * δ :=
  vecL1Dist_membershipVec_le_of_notMem_boundaryBand (hLip.on_set Set.univ) hLκ trivial trivial
    (mem_sampleBoundaryBand_iff_mem_boundaryBand.not.mp hl) (isDeltaPerturbation_iff.mp hpert l)

private lemma sum_weighted_split_boundaryBand (c : V → M) (ε δ : ℝ)
    (μ : FinProbMeasure L) (x : L → M) (f : L → ℝ) {a b : ℝ}
    (hB : ∀ l ∈ sampleBoundaryBand c ε δ x, f l ≤ b)
    (hBc : ∀ l, l ∉ sampleBoundaryBand c ε δ x → f l ≤ a) :
    ∑ l : L, f l * μ {l} ≤ (1 - boundaryMass c ε δ μ x) * a + b * boundaryMass c ε δ μ x := by
  classical
  set B := sampleBoundaryBand c ε δ x
  have hsumB : ∑ l ∈ B, μ {l} = boundaryMass c ε δ μ x := by
    rw [boundaryMass_def, μ.eq_sum_singleton]
  have hsumBc : ∑ l ∈ Bᶜ, μ {l} = 1 - boundaryMass c ε δ μ x := by
    have hall : (∑ l ∈ B, μ {l}) + ∑ l ∈ Bᶜ, μ {l} = 1 := by
      rw [Finset.sum_add_sum_compl, μ.sum_singleton_univ]
    linarith
  rw [← Finset.sum_add_sum_compl B, add_comm]
  refine add_le_add ?_ ?_
  · calc
      ∑ l ∈ Bᶜ, f l * μ {l} ≤ ∑ l ∈ Bᶜ, a * μ {l} := Finset.sum_le_sum fun l hl ↦
        mul_le_mul_of_nonneg_right (hBc l (Finset.mem_compl.mp hl)) (μ.nonneg {l})
      _ = (1 - boundaryMass c ε δ μ x) * a := by rw [← Finset.mul_sum, hsumBc, mul_comm]
  · calc
      ∑ l ∈ B, f l * μ {l} ≤ ∑ l ∈ B, b * μ {l} := Finset.sum_le_sum fun l hl ↦
        mul_le_mul_of_nonneg_right (hB l hl) (μ.nonneg {l})
      _ = b * boundaryMass c ε δ μ x := by rw [← Finset.mul_sum, hsumB]

/-- Sharp region-level vertex distribution $\ell^1$ stability under a $\delta$-perturbation:
$\|\nu_X - \nu_{X'}\|_1 \le (1 - b_\delta) L_\kappa \delta + 2 b_\delta$. -/
theorem sampledVertexWeight_l1_stability_sharp_on {A : Set M} {c : V → M} {ε δ Lκ : ℝ}
    (μ : FinProbMeasure L) {κ : M → FinProbMeasure V}
    (hLip : IsRegionwiseLipschitzOn A c ε Lκ κ) (hLκ : 0 ≤ Lκ)
    {x x' : L → M} (hx : ∀ l, x l ∈ A) (hx' : ∀ l, x' l ∈ A)
    (hpert : IsDeltaPerturbation δ x x') :
    vecL1Dist (sampledVertexWeight μ κ x) (sampledVertexWeight μ κ x') ≤
      (1 - boundaryMass c ε δ μ x) * (Lκ * δ) + 2 * boundaryMass c ε δ μ x :=
  (vecL1Dist_sampledVertexWeight_le_sum μ κ x x').trans <|
    sum_weighted_split_boundaryBand c ε δ μ x _
      (fun l _ ↦ vecL1Dist_membershipVec_le_two κ κ (x l) (x' l))
      (fun l hl ↦ vecL1Dist_membershipVec_le_of_notMem_boundaryBand hLip hLκ (hx l) (hx' l)
        (mem_sampleBoundaryBand_iff_mem_boundaryBand.not.mp hl)
        (isDeltaPerturbation_iff.mp hpert l))

/-- Sharp fixed-cover vertex distribution $\ell^1$ stability:
$\|\nu_X - \nu_{X'}\|_1 \le (1 - b_\delta) L_\kappa \delta + 2 b_\delta$. -/
theorem sampledVertexWeight_l1_stability_sharp {c : V → M} {ε δ Lκ : ℝ}
    (μ : FinProbMeasure L) {κ : M → FinProbMeasure V}
    (hLip : IsRegionwiseLipschitz c ε Lκ κ) (hLκ : 0 ≤ Lκ)
    {x x' : L → M} (hpert : IsDeltaPerturbation δ x x') :
    vecL1Dist (sampledVertexWeight μ κ x) (sampledVertexWeight μ κ x') ≤
      (1 - boundaryMass c ε δ μ x) * (Lκ * δ) + 2 * boundaryMass c ε δ μ x :=
  sampledVertexWeight_l1_stability_sharp_on μ (hLip.on_set Set.univ) hLκ
    (fun _ ↦ trivial) (fun _ ↦ trivial) hpert

/-- Fixed-cover vertex distribution $\ell^1$ stability bound:
$\|\nu_X - \nu_{X'}\|_1 \le L_\kappa \delta + 2 b_\delta$. -/
theorem sampledVertexWeight_l1_stability {c : V → M} {ε δ Lκ : ℝ}
    (μ : FinProbMeasure L) {κ : M → FinProbMeasure V}
    (hLip : IsRegionwiseLipschitz c ε Lκ κ) (hLκ : 0 ≤ Lκ)
    {x x' : L → M} (hpert : IsDeltaPerturbation δ x x') :
    vecL1Dist (sampledVertexWeight μ κ x) (sampledVertexWeight μ κ x') ≤
      Lκ * δ + 2 * boundaryMass c ε δ μ x := by
  have hsharp := sampledVertexWeight_l1_stability_sharp μ hLip hLκ hpert
  have hδ : 0 ≤ δ := nonneg_delta_of_finProbMeasure μ hpert
  have hb : 0 ≤ boundaryMass c ε δ μ x := boundaryMass_nonneg c ε δ μ x
  have hprod : 0 ≤ boundaryMass c ε δ μ x * (Lκ * δ) := by positivity
  linarith

/-- Sharp region-level soft-overlap Frobenius stability under a $\delta$-perturbation:
$\|Q_X - Q_{X'}\|_{\mathrm{F}} \le 2 (1 - b_\delta) L_\kappa \delta + 4 b_\delta$. -/
theorem sampledSoftOverlap_frobenius_stability_sharp_on {A : Set M} {c : V → M} {ε δ Lκ : ℝ}
    (μ : FinProbMeasure L) {κ : M → FinProbMeasure V}
    (hLip : IsRegionwiseLipschitzOn A c ε Lκ κ) (hLκ : 0 ≤ Lκ)
    {x x' : L → M} (hx : ∀ l, x l ∈ A) (hx' : ∀ l, x' l ∈ A)
    (hpert : IsDeltaPerturbation δ x x') :
    matrixFrobeniusDist (sampledSoftOverlap μ κ x) (sampledSoftOverlap μ κ x') ≤
      2 * (1 - boundaryMass c ε δ μ x) * (Lκ * δ) + 4 * boundaryMass c ε δ μ x := by
  rw [sampledSoftOverlap_eq_sum_rankOneOuter, sampledSoftOverlap_eq_sum_rankOneOuter]
  calc
    matrixFrobeniusDist
        (∑ l : L, μ {l} • rankOneOuter (membershipVec κ (x l)))
        (∑ l : L, μ {l} • rankOneOuter (membershipVec κ (x' l)))
      ≤ ∑ l : L, μ {l} * matrixFrobeniusDist
          (rankOneOuter (membershipVec κ (x l))) (rankOneOuter (membershipVec κ (x' l))) :=
      matrixFrobeniusDist_sum_smul_le (fun l ↦ μ.nonneg {l}) _ _
    _ ≤ ∑ l : L, (2 * vecL1Dist (membershipVec κ (x l)) (membershipVec κ (x' l))) * μ {l} :=
      Finset.sum_le_sum fun l _ ↦ by
        rw [mul_comm (μ {l})]
        exact mul_le_mul_of_nonneg_right
          (rankOneOuter_membershipVec_frobenius_le κ κ (x l) (x' l)) (μ.nonneg {l})
    _ ≤ (1 - boundaryMass c ε δ μ x) * (2 * (Lκ * δ)) + 4 * boundaryMass c ε δ μ x :=
      sum_weighted_split_boundaryBand c ε δ μ x _
        (fun l _ ↦ by linarith [vecL1Dist_membershipVec_le_two κ κ (x l) (x' l)])
        (fun l hl ↦ by
          have hpt := vecL1Dist_membershipVec_le_of_notMem_boundaryBand hLip hLκ (hx l) (hx' l)
            (mem_sampleBoundaryBand_iff_mem_boundaryBand.not.mp hl)
            (isDeltaPerturbation_iff.mp hpert l)
          linarith)
    _ = 2 * (1 - boundaryMass c ε δ μ x) * (Lκ * δ) + 4 * boundaryMass c ε δ μ x := by ring

/-- Sharp fixed-cover soft-overlap Frobenius stability:
$\|Q_X - Q_{X'}\|_{\mathrm{F}} \le 2 (1 - b_\delta) L_\kappa \delta + 4 b_\delta$. -/
theorem sampledSoftOverlap_frobenius_stability_sharp {c : V → M} {ε δ Lκ : ℝ}
    (μ : FinProbMeasure L) {κ : M → FinProbMeasure V}
    (hLip : IsRegionwiseLipschitz c ε Lκ κ) (hLκ : 0 ≤ Lκ)
    {x x' : L → M} (hpert : IsDeltaPerturbation δ x x') :
    matrixFrobeniusDist (sampledSoftOverlap μ κ x) (sampledSoftOverlap μ κ x') ≤
      2 * (1 - boundaryMass c ε δ μ x) * (Lκ * δ) + 4 * boundaryMass c ε δ μ x :=
  sampledSoftOverlap_frobenius_stability_sharp_on μ (hLip.on_set Set.univ) hLκ
    (fun _ ↦ trivial) (fun _ ↦ trivial) hpert

/-- Fixed-cover soft-overlap Frobenius stability bound:
$\|Q_X - Q_{X'}\|_{\mathrm{F}} \le 2 L_\kappa \delta + 4 b_\delta$. -/
theorem sampledSoftOverlap_frobenius_stability {c : V → M} {ε δ Lκ : ℝ}
    (μ : FinProbMeasure L) {κ : M → FinProbMeasure V}
    (hLip : IsRegionwiseLipschitz c ε Lκ κ) (hLκ : 0 ≤ Lκ)
    {x x' : L → M} (hpert : IsDeltaPerturbation δ x x') :
    matrixFrobeniusDist (sampledSoftOverlap μ κ x) (sampledSoftOverlap μ κ x') ≤
      2 * Lκ * δ + 4 * boundaryMass c ε δ μ x := by
  have hsharp := sampledSoftOverlap_frobenius_stability_sharp μ hLip hLκ hpert
  have hδ : 0 ≤ δ := nonneg_delta_of_finProbMeasure μ hpert
  have hb : 0 ≤ boundaryMass c ε δ μ x := boundaryMass_nonneg c ε δ μ x
  have hprod : 0 ≤ 2 * boundaryMass c ε δ μ x * (Lκ * δ) := by positivity
  linarith

end SampledStabilityBounds

/-- The binary Ball Mapper adjacency matrix $A \in \{0, 1\}^{V \times V}$ associated with landmarks
$c : V \to X$ and radius $\varepsilon > 0$. -/
noncomputable def ballMapperAdjMatrix {X V : Type*} [PseudoMetricSpace X]
    (c : V → X) (ε : ℝ) (hε : 0 < ε) : Matrix V V ℝ := by
  classical exact (ballMapperGraph c ε hε).adjMatrix ℝ
/-- Unfolding formula for `ballMapperAdjMatrix`. -/
lemma ballMapperAdjMatrix_def {X V : Type*} [PseudoMetricSpace X]
    (c : V → X) (ε : ℝ) (hε : 0 < ε) :
    ballMapperAdjMatrix c ε hε = by classical exact (ballMapperGraph c ε hε).adjMatrix ℝ := by
  unfold ballMapperAdjMatrix; rfl
/-- Entrywise characterization of `ballMapperAdjMatrix`. -/
theorem ballMapperAdjMatrix_apply {X V : Type*} [PseudoMetricSpace X]
    (c : V → X) (ε : ℝ) (hε : 0 < ε) (i j : V)
    [Decidable ((ballMapperGraph c ε hε).Adj i j)] :
    ballMapperAdjMatrix c ε hε i j = if (ballMapperGraph c ε hε).Adj i j then 1 else 0 := by
  classical rw [ballMapperAdjMatrix_def, SimpleGraph.adjMatrix_apply]; split_ifs <;> rfl

/-- Compact metric interval $M_0 = [-1/2, 2] \subseteq \mathbb{R}$ covered by the two unit balls
centered at $0$ and $3/2$. -/
abbrev StabilityInterval : Type := Set.Icc (-1 / 2 : ℝ) 2

/-- Fixed two-landmark map $c_0 = 0$, $c_1 = 3/2$ in `StabilityInterval`. -/
noncomputable def intervalLandmarks : Fin 2 → StabilityInterval
  | ⟨0, _⟩ => ⟨0, by norm_num⟩
  | ⟨1, _⟩ => ⟨3 / 2, by norm_num⟩

/-- `intervalLandmarks` is a $1$-net landmark family on the metric interval $[-1/2, 2]$. -/
theorem isLandmarkFamily_intervalLandmarks : IsLandmarkFamily 1 intervalLandmarks := by
  refine ⟨fun i j hij ↦ ?_, fun y ↦ ?_, fun n₁ hn₁ n₂ hn₂ hne ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | rfl | (have hv := congrArg Subtype.val hij; norm_num [intervalLandmarks] at hv)
  · rcases y with ⟨r, hr0, hr1⟩
    by_cases hmid : r ≤ 3 / 4
    · exact ⟨intervalLandmarks 0, ⟨0, rfl⟩,
        by change |r - 0| < 1; rw [abs_lt]; constructor <;> linarith⟩
    · exact ⟨intervalLandmarks 1, ⟨1, rfl⟩,
        by change |r - 3 / 2| < 1; rw [abs_lt]; constructor <;> linarith⟩
  · rcases hn₁ with ⟨i, rfl⟩; rcases hn₂ with ⟨j, rfl⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · change (1 : ℝ) ≤ |(0 : ℝ) - 3 / 2|; norm_num
    · change (1 : ℝ) ≤ |(3 / 2 : ℝ) - 0|; norm_num
    · exact False.elim (hne rfl)

private lemma isLandmarkFamily_threePoint {x : Fin 3 → StabilityInterval}
    (hx0 : (x 0 : ℝ) = 0) (hx2 : (x 2 : ℝ) = 3 / 2)
    (hx1 : |(x 1 : ℝ) - 0| < 1 ∨ |(x 1 : ℝ) - 3 / 2| < 1) :
    let cX : Fin 2 → Set.range x := fun | ⟨0, _⟩ => ⟨x 0, 0, rfl⟩ | ⟨1, _⟩ => ⟨x 2, 2, rfl⟩
    IsLandmarkFamily 1 cX := by
  intro cX
  refine ⟨fun i j hij ↦ ?_, fun y ↦ ?_, fun n₁ hn₁ n₂ hn₂ hne ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl |
      (have hv := congrArg (fun z : Set.range x ↦ (z : ℝ)) hij;
       simp only [cX] at hv; linarith)
  · rcases y with ⟨_, ⟨k, rfl⟩⟩
    fin_cases k
    · exact ⟨cX 0, ⟨0, rfl⟩, by change |(x 0 : ℝ) - x 0| < 1; norm_num⟩
    · rcases hx1 with h0 | h2
      · exact ⟨cX 0, ⟨0, rfl⟩, by change |(x 1 : ℝ) - x 0| < 1; rwa [hx0]⟩
      · exact ⟨cX 1, ⟨1, rfl⟩, by change |(x 1 : ℝ) - x 2| < 1; rwa [hx2]⟩
    · exact ⟨cX 1, ⟨1, rfl⟩, by change |(x 2 : ℝ) - x 2| < 1; norm_num⟩
  · rcases hn₁ with ⟨i, rfl⟩; rcases hn₂ with ⟨j, rfl⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · change (1 : ℝ) ≤ |(x 0 : ℝ) - x 2|; rw [hx0, hx2]; norm_num
    · change (1 : ℝ) ≤ |(x 2 : ℝ) - x 0|; rw [hx0, hx2]; norm_num
    · exact False.elim (hne rfl)

/-- Binary Ball Mapper adjacency discontinuity vs. soft-overlap continuity: for every $\delta > 0$,
there exist three-point datasets $x, x' : \mathrm{Fin}\,3 \to [-1/2, 2]$ within perturbation
distance $\delta$ sharing the $1$-net landmarks $\{0, 3/2\}$ such that vertices $0$ and $1$ are
non-adjacent in the binary Ball Mapper graph on $\mathrm{range}(x)$ yet adjacent on
$\mathrm{range}(x')$ (jumping the binary adjacency matrix by $\sqrt{2}$ in Frobenius distance),
while the soft overlap matrices under `truncatedLinearKernel` satisfy
$\|Q_X - Q_{X'}\|_{\mathrm{F}} \le 2 \delta$. -/
theorem exists_deltaPerturbation_binaryAdj_discontinuity {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x x' : Fin 3 → StabilityInterval)
      (cX : Fin 2 → Set.range x) (cX' : Fin 2 → Set.range x'),
      IsDeltaPerturbation δ x x' ∧
      (∀ i : Fin 2, (cX i : StabilityInterval) = intervalLandmarks i) ∧
      (∀ i : Fin 2, (cX' i : StabilityInterval) = intervalLandmarks i) ∧
      IsLandmarkFamily 1 cX ∧
      IsLandmarkFamily 1 cX' ∧
      ¬ (ballMapperGraph cX 1 zero_lt_one).Adj 0 1 ∧
      (ballMapperGraph cX' 1 zero_lt_one).Adj 0 1 ∧
      matrixFrobeniusDist (ballMapperAdjMatrix cX 1 zero_lt_one)
        (ballMapperAdjMatrix cX' 1 zero_lt_one) = Real.sqrt 2 ∧
      matrixFrobeniusDist
        (sampledSoftOverlap (empiricalMeasure (Fin 3))
          (truncatedLinearKernel intervalLandmarks 1 zero_lt_one
            isLandmarkFamily_intervalLandmarks.isCover) x)
        (sampledSoftOverlap (empiricalMeasure (Fin 3))
          (truncatedLinearKernel intervalLandmarks 1 zero_lt_one
            isLandmarkFamily_intervalLandmarks.isCover) x') ≤ 2 * δ := by
  set η : ℝ := min (δ / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_half : η ≤ δ / 2 := min_le_left _ _
  have hη_qtr : η ≤ 1 / 4 := min_le_right _ _
  let p0 : StabilityInterval := ⟨0, by norm_num⟩
  let p1 : StabilityInterval := ⟨1, by norm_num⟩
  let p1' : StabilityInterval := ⟨1 - η, by constructor <;> linarith⟩
  let p2 : StabilityInterval := ⟨3 / 2, by norm_num⟩
  let x : Fin 3 → StabilityInterval | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2
  let x' : Fin 3 → StabilityInterval | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1' | ⟨2, _⟩ => p2
  let cX : Fin 2 → Set.range x | ⟨0, _⟩ => ⟨x 0, 0, rfl⟩ | ⟨1, _⟩ => ⟨x 2, 2, rfl⟩
  let cX' : Fin 2 → Set.range x' | ⟨0, _⟩ => ⟨x' 0, 0, rfl⟩ | ⟨1, _⟩ => ⟨x' 2, 2, rfl⟩
  have hpert : IsDeltaPerturbation δ x x' := by
    rw [isDeltaPerturbation_iff]; intro l; fin_cases l
    · change |(0 : ℝ) - 0| ≤ δ; norm_num; linarith
    · change |(1 : ℝ) - (1 - η)| ≤ δ
      rw [show (1 : ℝ) - (1 - η) = η by ring, abs_of_pos hη_pos]; linarith
    · change |(3 / 2 : ℝ) - 3 / 2| ≤ δ; norm_num; linarith
  have hcX : IsLandmarkFamily 1 cX :=
    isLandmarkFamily_threePoint rfl rfl (Or.inr (by norm_num))
  have hcX' : IsLandmarkFamily 1 cX' := isLandmarkFamily_threePoint rfl rfl
    (Or.inl (by change |(1 - η) - 0| < 1; rw [abs_lt]; constructor <;> linarith))
  have hnotAdj : ¬ (ballMapperGraph cX 1 zero_lt_one).Adj 0 1 := by
    rw [ballMapperGraph_adj_iff_exists]
    rintro ⟨_, ⟨_, ⟨k, rfl⟩⟩, hk0, hk1⟩
    fin_cases k
    · change |(3 / 2 : ℝ) - 0| < 1 at hk1; norm_num at hk1
    · change |(0 : ℝ) - 1| < 1 at hk0; norm_num at hk0
    · change |(0 : ℝ) - 3 / 2| < 1 at hk0; norm_num at hk0
  have hadj : (ballMapperGraph cX' 1 zero_lt_one).Adj 0 1 := by
    rw [ballMapperGraph_adj_iff_exists]
    exact ⟨by decide, ⟨p1', 1, rfl⟩,
      by change |(0 : ℝ) - (1 - η)| < 1; rw [abs_lt]; constructor <;> linarith,
      by change |(3 / 2 : ℝ) - (1 - η)| < 1; rw [abs_lt]; constructor <;> linarith⟩
  have hbinDist : matrixFrobeniusDist (ballMapperAdjMatrix cX 1 zero_lt_one)
      (ballMapperAdjMatrix cX' 1 zero_lt_one) = Real.sqrt 2 := by
    classical
    rw [matrixFrobeniusDist_apply, Fin.sum_univ_two]; simp only [Fin.sum_univ_two]
    have hnot10 : ¬ (ballMapperGraph cX 1 zero_lt_one).Adj 1 0 := fun h ↦ hnotAdj h.symm
    have hadj10 : (ballMapperGraph cX' 1 zero_lt_one).Adj 1 0 := hadj.symm
    have h00a : ¬ (ballMapperGraph cX 1 zero_lt_one).Adj 0 0 := SimpleGraph.irrefl _
    have h11a : ¬ (ballMapperGraph cX 1 zero_lt_one).Adj 1 1 := SimpleGraph.irrefl _
    have h00b : ¬ (ballMapperGraph cX' 1 zero_lt_one).Adj 0 0 := SimpleGraph.irrefl _
    have h11b : ¬ (ballMapperGraph cX' 1 zero_lt_one).Adj 1 1 := SimpleGraph.irrefl _
    simp only [ballMapperAdjMatrix_apply, h00a, h00b, h11a, h11b, hnotAdj, hadj, hnot10, hadj10,
      ↓reduceIte]
    norm_num
  have hsoftDist : matrixFrobeniusDist
      (sampledSoftOverlap (empiricalMeasure (Fin 3))
        (truncatedLinearKernel intervalLandmarks 1 zero_lt_one
          isLandmarkFamily_intervalLandmarks.isCover) x)
      (sampledSoftOverlap (empiricalMeasure (Fin 3))
        (truncatedLinearKernel intervalLandmarks 1 zero_lt_one
          isLandmarkFamily_intervalLandmarks.isCover) x') ≤ 2 * δ := by
    classical
    let μ := empiricalMeasure (Fin 3)
    have hcov := isLandmarkFamily_intervalLandmarks.isCover
    let κ := truncatedLinearKernel intervalLandmarks 1 zero_lt_one hcov
    have hIp1 : activeIndexSet intervalLandmarks 1 p1 = {1} := by
      ext i; fin_cases i
      · simp only [mem_activeIndexSet_iff_dist, Finset.mem_singleton, Fin.zero_eta, zero_ne_one,
          iff_false]; change ¬ |(0 : ℝ) - 1| < 1; norm_num
      · simp only [mem_activeIndexSet_iff_dist, Finset.mem_singleton, Fin.mk_one, iff_true]
        change |(3 / 2 : ℝ) - 1| < 1; norm_num
    have hIp1' : activeIndexSet intervalLandmarks 1 p1' = Finset.univ := by
      ext i; fin_cases i <;> simp only [mem_activeIndexSet_iff_dist, Finset.mem_univ, iff_true]
      · change |(0 : ℝ) - (1 - η)| < 1; rw [abs_lt]; constructor <;> linarith
      · change |(3 / 2 : ℝ) - (1 - η)| < 1; rw [abs_lt]; constructor <;> linarith
    have hw1_0 : membershipVec κ p1 0 = 0 := by
      dsimp only [κ]; rw [membershipVec_apply, truncatedLinearKernel_def, radialKernel_singleton,
        hIp1]; simp
    have hw1_1 : membershipVec κ p1 1 = 1 := by
      have hs := sum_membershipVec κ p1; rw [Fin.sum_univ_two, hw1_0, zero_add] at hs; exact hs
    have hρ0 : truncatedLinearProfile 1 (dist p1' (intervalLandmarks 0)) = η := by
      have hd0 : dist p1' (intervalLandmarks 0) = 1 - η := by
        change |(1 - η) - 0| = 1 - η; rw [sub_zero, abs_of_pos (by linarith)]
      rw [hd0, truncatedLinearProfile_apply, div_one, show 1 - (1 - η) = η by ring,
        max_eq_right hη_pos.le]
    have hρ1 : truncatedLinearProfile 1 (dist p1' (intervalLandmarks 1)) = 1 / 2 - η := by
      have hd1 : dist p1' (intervalLandmarks 1) = 1 / 2 + η := by
        change |(1 - η) - 3 / 2| = 1 / 2 + η; rw [abs_of_neg (by linarith)]; ring
      rw [hd1, truncatedLinearProfile_apply, div_one, show 1 - (1 / 2 + η) = 1 / 2 - η by ring,
        max_eq_right (by linarith)]
    have hw1'_0 : membershipVec κ p1' 0 = 2 * η := by
      dsimp only [κ]; rw [membershipVec_apply, truncatedLinearKernel_def, radialKernel_singleton,
        hIp1']
      simp only [Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, hρ0, hρ1]; ring
    have hw1'_1 : membershipVec κ p1' 1 = 1 - 2 * η := by
      have hsum := sum_membershipVec κ p1'; rw [Fin.sum_univ_two, hw1'_0] at hsum; linarith
    have hl1_mid : vecL1Dist (membershipVec κ p1) (membershipVec κ p1') = 4 * η := by
      rw [vecL1Dist_apply, Fin.sum_univ_two, hw1_0, hw1_1, hw1'_0, hw1'_1, zero_sub, abs_neg,
        abs_of_pos (by positivity), show 1 - (1 - 2 * η) = 2 * η by ring,
        abs_of_pos (by positivity)]; ring
    rw [sampledSoftOverlap_eq_sum_rankOneOuter, sampledSoftOverlap_eq_sum_rankOneOuter]
    calc
      matrixFrobeniusDist (∑ l : Fin 3, μ {l} • rankOneOuter (membershipVec κ (x l)))
          (∑ l : Fin 3, μ {l} • rankOneOuter (membershipVec κ (x' l)))
        ≤ ∑ l : Fin 3, μ {l} * matrixFrobeniusDist
            (rankOneOuter (membershipVec κ (x l))) (rankOneOuter (membershipVec κ (x' l))) :=
        matrixFrobeniusDist_sum_smul_le (fun l ↦ μ.nonneg {l}) _ _
      _ = μ {1} * matrixFrobeniusDist
            (rankOneOuter (membershipVec κ p1)) (rankOneOuter (membershipVec κ p1')) := by
        rw [Fin.sum_univ_three]
        change μ {0} * matrixFrobeniusDist _ _ + μ {1} * _ + μ {2} * matrixFrobeniusDist _ _ = _
        rw [matrixFrobeniusDist_self, matrixFrobeniusDist_self]; ring
      _ ≤ (1 / 3 : ℝ) * (2 * (4 * η)) := by
        rw [show μ {1} = 1 / 3 by rw [empiricalMeasure_singleton]; norm_num, ← hl1_mid]
        exact mul_le_mul_of_nonneg_left
          (rankOneOuter_membershipVec_frobenius_le κ κ p1 p1') (by positivity)
      _ ≤ 2 * δ := by linarith
  exact ⟨x, x', cX, cX', hpert, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl,
    hcX, hcX', hnotAdj, hadj, hbinDist, hsoftDist⟩

/-- Joint non-vacuity witness for the fixed-cover stability theorems under `gaussianKernel` on the
infinite metric interval $[-1/2, 2]$: there exist distinct three-point datasets within
$(1 / 8)$-perturbation distance with non-trivial two-ball overlap ($I_{x_1} = \{0, 1\}$) and zero
boundary mass ($b_{1/8} = 0$), yielding purely Lipschitz $\ell^1$ and Frobenius stability bounds. -/
theorem exists_gaussian_interior_stability_witness :
    ∃ (x x' : Fin 3 → StabilityInterval),
      let μ := empiricalMeasure (Fin 3)
      let κ := gaussianKernel intervalLandmarks 1 isLandmarkFamily_intervalLandmarks.isCover 1
      x ≠ x' ∧ IsDeltaPerturbation (1 / 8) x x' ∧
      activeIndexSet intervalLandmarks 1 (x 1) = Finset.univ ∧
      boundaryMass intervalLandmarks 1 (1 / 8) μ x = 0 ∧
      vecL1Dist (sampledVertexWeight μ κ x) (sampledVertexWeight μ κ x') ≤ Real.exp 1 ∧
      matrixFrobeniusDist (sampledSoftOverlap μ κ x) (sampledSoftOverlap μ κ x') ≤
        2 * Real.exp 1 := by
  let μ := empiricalMeasure (Fin 3)
  let κ := gaussianKernel intervalLandmarks 1 isLandmarkFamily_intervalLandmarks.isCover 1
  let x : Fin 3 → StabilityInterval
    | ⟨0, _⟩ => ⟨0, by norm_num⟩ | ⟨1, _⟩ => ⟨3 / 4, by norm_num⟩ | ⟨2, _⟩ => ⟨3 / 2, by norm_num⟩
  let x' : Fin 3 → StabilityInterval
    | ⟨0, _⟩ => ⟨0, by norm_num⟩ | ⟨1, _⟩ => ⟨5 / 8, by norm_num⟩ | ⟨2, _⟩ => ⟨3 / 2, by norm_num⟩
  have hne : x ≠ x' := fun h ↦ by
    have hv := congrArg (fun f ↦ (f 1 : ℝ)) h; norm_num [x, x'] at hv
  have hpert : IsDeltaPerturbation (1 / 8) x x' := by
    rw [isDeltaPerturbation_iff]; intro l; fin_cases l
    · change |(0 : ℝ) - 0| ≤ 1 / 8; norm_num
    · change |(3 / 4 : ℝ) - 5 / 8| ≤ 1 / 8; norm_num
    · change |(3 / 2 : ℝ) - 3 / 2| ≤ 1 / 8; norm_num
  have hact : activeIndexSet intervalLandmarks 1 (x 1) = Finset.univ := by
    ext i; fin_cases i <;> simp only [mem_activeIndexSet_iff_dist, Finset.mem_univ, iff_true]
    · change |(0 : ℝ) - 3 / 4| < 1; norm_num
    · change |(3 / 2 : ℝ) - 3 / 4| < 1; norm_num
  have hbm : boundaryMass intervalLandmarks 1 (1 / 8) μ x = 0 := by
    have hemp : sampleBoundaryBand intervalLandmarks 1 (1 / 8) x = ∅ := by
      ext l; simp only [mem_sampleBoundaryBand_iff, Finset.notMem_empty, iff_false]
      rintro ⟨i, hi⟩; fin_cases l <;> fin_cases i
      · change |(|(0 : ℝ) - 0| - 1)| ≤ 1 / 8 at hi; norm_num at hi
      · change |(|(0 : ℝ) - 3 / 2| - 1)| ≤ 1 / 8 at hi; norm_num at hi
      · change |(|(3 / 4 : ℝ) - 0| - 1)| ≤ 1 / 8 at hi; norm_num at hi
      · change |(|(3 / 4 : ℝ) - 3 / 2| - 1)| ≤ 1 / 8 at hi; norm_num at hi
      · change |(|(3 / 2 : ℝ) - 0| - 1)| ≤ 1 / 8 at hi; norm_num at hi
      · change |(|(3 / 2 : ℝ) - 3 / 2| - 1)| ≤ 1 / 8 at hi; norm_num at hi
    rw [boundaryMass_def, hemp, FinProbMeasure.empty]
  have hLip : IsRegionwiseLipschitz intervalLandmarks 1 (8 * Real.exp 1) κ := by
    have h := isRegionwiseLipschitz_gaussianKernel intervalLandmarks zero_lt_one
      isLandmarkFamily_intervalLandmarks.isCover zero_le_one
    have hL : 4 * (Fintype.card (Fin 2) : ℝ) * 1 * 1 * Real.exp (1 * 1 ^ 2) = 8 * Real.exp 1 := by
      norm_num
    rwa [hL] at h
  exact ⟨x, x', hne, hpert, hact, hbm,
    by linarith [sampledVertexWeight_l1_stability μ hLip (by positivity) hpert],
    by linarith [sampledSoftOverlap_frobenius_stability μ hLip (by positivity) hpert]⟩

end FixedCoverStability

/-! ### 5. Recomputed Covers and Landmark Hausdorff Shift -/

section LandmarkHausdorffShift

namespace ProbBallMapperGraph

variable {X V M : Type*} [PseudoMetricSpace X] [Fintype X] [Fintype V]

/-- The finite vertex `Finset.univ` of any `ProbBallMapperGraph` is nonempty. -/
lemma univ_nonempty (G : ProbBallMapperGraph X V) : (Finset.univ : Finset V).Nonempty := by
  have : Nonempty V := G.nonemptyVertex; exact Finset.univ_nonempty

/-- The landmark set $N_X = \{\mathrm{emb}(c_X(i)) \mid i \in V\} \subseteq M$ of a probabilistic
Ball Mapper graph mapped into an ambient metric space $M$. -/
def landmarkSet (G : ProbBallMapperGraph X V) (emb : X → M) : Set M := Set.range (emb ∘ G.landmark)
/-- Unfolding formula for `ProbBallMapperGraph.landmarkSet`. -/
lemma landmarkSet_def (G : ProbBallMapperGraph X V) (emb : X → M) :
    G.landmarkSet emb = Set.range (emb ∘ G.landmark) := by unfold landmarkSet; rfl
/-- Membership characterization for `ProbBallMapperGraph.landmarkSet`. -/
@[simp, grind =]
lemma mem_landmarkSet_iff (G : ProbBallMapperGraph X V) (emb : X → M) {p : M} :
    p ∈ G.landmarkSet emb ↔ ∃ i : V, emb (G.landmark i) = p := by rw [landmarkSet_def]; rfl
/-- `G.landmarkSet emb` is nonempty. -/
lemma landmarkSet_nonempty (G : ProbBallMapperGraph X V) (emb : X → M) :
    (G.landmarkSet emb).Nonempty := by
  have : Nonempty V := G.nonemptyVertex; rw [landmarkSet_def]; exact Set.range_nonempty _
/-- `G.landmarkSet emb` is finite. -/
lemma landmarkSet_finite (G : ProbBallMapperGraph X V) (emb : X → M) :
    (G.landmarkSet emb).Finite := by rw [landmarkSet_def]; exact Set.finite_range _
/-- `G.landmarkSet emb` is compact in any pseudometric space $M$. -/
lemma isCompact_landmarkSet [PseudoMetricSpace M] (G : ProbBallMapperGraph X V) (emb : X → M) :
    IsCompact (G.landmarkSet emb) := (G.landmarkSet_finite emb).isCompact
/-- `G.landmarkSet emb` is metrically bounded in any pseudometric space $M$. -/
lemma isBounded_landmarkSet [PseudoMetricSpace M] (G : ProbBallMapperGraph X V) (emb : X → M) :
    Bornology.IsBounded (G.landmarkSet emb) := (G.isCompact_landmarkSet emb).isBounded

end ProbBallMapperGraph

/-- Distance from a point $p \in M$ to the nonempty finite range of $g : \beta \to M$ equals
$\min_{j \in \beta} d(p, g(j))$. -/
theorem infDist_range_eq_inf' {β M : Type*} [PseudoMetricSpace M] [Fintype β] [Nonempty β]
    (p : M) (g : β → M) : Metric.infDist p (Set.range g) =
      Finset.univ.inf' Finset.univ_nonempty fun j : β ↦ dist p (g j) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j : β ↦ dist p (g j)
    rw [hj₀]; exact Metric.infDist_le_dist_of_mem ⟨j₀, rfl⟩
  · obtain ⟨_, ⟨j₁, rfl⟩, hdist⟩ :=
      (Set.finite_range g).isCompact.exists_infDist_eq_dist (Set.range_nonempty g) p
    rw [hdist]; exact Finset.inf'_le _ (Finset.mem_univ j₁)

/-- Exact finite max-sup-inf formula for the Hausdorff distance between two nonempty finite ranges
in a pseudometric space. -/
theorem hausdorffDist_range_eq_max_sup'_inf' {α β M : Type*} [PseudoMetricSpace M]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α → M) (g : β → M) :
    Metric.hausdorffDist (Set.range f) (Set.range g) =
      max
        (Finset.univ.sup' Finset.univ_nonempty fun i : α ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : β ↦ dist (f i) (g j))
        (Finset.univ.sup' Finset.univ_nonempty fun j : β ↦
          Finset.univ.inf' Finset.univ_nonempty fun i : α ↦ dist (g j) (f i)) := by
  have hfin : Metric.hausdorffEDist (Set.range f) (Set.range g) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Set.range_nonempty f) (Set.range_nonempty g)
      (Set.finite_range f).isCompact.isBounded (Set.finite_range g).isCompact.isBounded
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀⟩ := ‹Nonempty α›
    have h0_inf : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun j : β ↦ dist (f i₀) (g j) :=
      Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ dist_nonneg
    have h0_sup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : α ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : β ↦ dist (f i) (g j) :=
      h0_inf.trans (Finset.le_sup'
        (f := fun i : α ↦ Finset.univ.inf' Finset.univ_nonempty fun j : β ↦ dist (f i) (g j))
        (Finset.mem_univ i₀))
    refine Metric.hausdorffDist_le_of_infDist (h0_sup.trans (le_max_left _ _))
      (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · rcases hx with ⟨i, rfl⟩; rw [infDist_range_eq_inf']
      exact (Finset.le_sup' (f := fun i' : α ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : β ↦ dist (f i') (g j))
        (Finset.mem_univ i)).trans (le_max_left _ _)
    · rcases hy with ⟨j, rfl⟩; rw [infDist_range_eq_inf']
      exact (Finset.le_sup' (f := fun j' : β ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : α ↦ dist (g j') (f i))
        (Finset.mem_univ j)).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [Finset.sup'_le_iff]; intro i _
      rw [← infDist_range_eq_inf']; exact Metric.infDist_le_hausdorffDist_of_mem ⟨i, rfl⟩ hfin
    · rw [Finset.sup'_le_iff]; intro j _
      rw [← infDist_range_eq_inf', Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem ⟨j, rfl⟩ (by rwa [Metric.hausdorffEDist_comm])

variable {X₁ V₁ X₂ V₂ M : Type*} [PseudoMetricSpace X₁] [Fintype X₁] [Fintype V₁]
  [PseudoMetricSpace X₂] [Fintype X₂] [Fintype V₂] [PseudoMetricSpace M]

/-- Landmark Hausdorff shift $r_\delta = d_{\mathrm{Haus}}(N_X, N_{X'})$ between the landmark sets
of two independently fitted probabilistic Ball Mapper graphs in an ambient metric space $M$. -/
noncomputable def landmarkHausdorffShift (G₁ : ProbBallMapperGraph X₁ V₁) (emb₁ : X₁ → M)
    (G₂ : ProbBallMapperGraph X₂ V₂) (emb₂ : X₂ → M) : ℝ :=
  Metric.hausdorffDist (G₁.landmarkSet emb₁) (G₂.landmarkSet emb₂)
/-- Unfolding formula for `landmarkHausdorffShift`. -/
lemma landmarkHausdorffShift_def (G₁ : ProbBallMapperGraph X₁ V₁) (emb₁ : X₁ → M)
    (G₂ : ProbBallMapperGraph X₂ V₂) (emb₂ : X₂ → M) :
    landmarkHausdorffShift G₁ emb₁ G₂ emb₂ =
      Metric.hausdorffDist (G₁.landmarkSet emb₁) (G₂.landmarkSet emb₂) := by
  unfold landmarkHausdorffShift; rfl
/-- Nonnegativity $r_\delta \ge 0$ of `landmarkHausdorffShift`. -/
lemma landmarkHausdorffShift_nonneg (G₁ : ProbBallMapperGraph X₁ V₁) (emb₁ : X₁ → M)
    (G₂ : ProbBallMapperGraph X₂ V₂) (emb₂ : X₂ → M) :
    0 ≤ landmarkHausdorffShift G₁ emb₁ G₂ emb₂ := by
  rw [landmarkHausdorffShift_def]; exact Metric.hausdorffDist_nonneg
/-- Zero self-distance for `landmarkHausdorffShift`. -/
lemma landmarkHausdorffShift_self (G₁ : ProbBallMapperGraph X₁ V₁) (emb₁ : X₁ → M) :
    landmarkHausdorffShift G₁ emb₁ G₁ emb₁ = 0 := by
  rw [landmarkHausdorffShift_def]; exact Metric.hausdorffDist_self_zero
/-- Symmetry of `landmarkHausdorffShift`. -/
lemma landmarkHausdorffShift_comm (G₁ : ProbBallMapperGraph X₁ V₁) (emb₁ : X₁ → M)
    (G₂ : ProbBallMapperGraph X₂ V₂) (emb₂ : X₂ → M) :
    landmarkHausdorffShift G₁ emb₁ G₂ emb₂ = landmarkHausdorffShift G₂ emb₂ G₁ emb₁ := by
  rw [landmarkHausdorffShift_def, landmarkHausdorffShift_def, Metric.hausdorffDist_comm]
/-- Finiteness guard `Metric.hausdorffEDist (G₁.landmarkSet emb₁) (G₂.landmarkSet emb₂) ≠ ⊤`
ensuring `landmarkHausdorffShift` never hits the `⊤ ↦ 0` totalization branch. -/
theorem hausdorffEDist_landmarkSet_ne_top (G₁ : ProbBallMapperGraph X₁ V₁) (emb₁ : X₁ → M)
    (G₂ : ProbBallMapperGraph X₂ V₂) (emb₂ : X₂ → M) :
    Metric.hausdorffEDist (G₁.landmarkSet emb₁) (G₂.landmarkSet emb₂) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (G₁.landmarkSet_nonempty emb₁) (G₂.landmarkSet_nonempty emb₂)
    (G₁.isBounded_landmarkSet emb₁) (G₂.isBounded_landmarkSet emb₂)
/-- Triangle inequality for `landmarkHausdorffShift`. -/
theorem landmarkHausdorffShift_triangle {X₃ V₃ : Type*}
    [PseudoMetricSpace X₃] [Fintype X₃] [Fintype V₃]
    (G₁ : ProbBallMapperGraph X₁ V₁) (emb₁ : X₁ → M) (G₂ : ProbBallMapperGraph X₂ V₂)
    (emb₂ : X₂ → M) (G₃ : ProbBallMapperGraph X₃ V₃) (emb₃ : X₃ → M) :
    landmarkHausdorffShift G₁ emb₁ G₃ emb₃ ≤
      landmarkHausdorffShift G₁ emb₁ G₂ emb₂ + landmarkHausdorffShift G₂ emb₂ G₃ emb₃ := by
  rw [landmarkHausdorffShift_def, landmarkHausdorffShift_def, landmarkHausdorffShift_def]
  exact Metric.hausdorffDist_triangle (hausdorffEDist_landmarkSet_ne_top G₁ emb₁ G₂ emb₂)
/-- Exact finite max-sup-inf formula for `landmarkHausdorffShift`:
$r_\delta = \max\{\max_{i \in V_1} \min_{j \in V_2} d(c_1(i), c_2(j)),
\max_{j \in V_2} \min_{i \in V_1} d(c_2(j), c_1(i))\}$. -/
theorem landmarkHausdorffShift_eq_max_sup_inf (G₁ : ProbBallMapperGraph X₁ V₁) (emb₁ : X₁ → M)
    (G₂ : ProbBallMapperGraph X₂ V₂) (emb₂ : X₂ → M) :
    landmarkHausdorffShift G₁ emb₁ G₂ emb₂ =
      max
        (Finset.univ.sup' G₁.univ_nonempty fun i : V₁ ↦
          Finset.univ.inf' G₂.univ_nonempty fun j : V₂ ↦
            dist (emb₁ (G₁.landmark i)) (emb₂ (G₂.landmark j)))
        (Finset.univ.sup' G₂.univ_nonempty fun j : V₂ ↦
          Finset.univ.inf' G₁.univ_nonempty fun i : V₁ ↦
            dist (emb₂ (G₂.landmark j)) (emb₁ (G₁.landmark i))) := by
  have : Nonempty V₁ := G₁.nonemptyVertex; have : Nonempty V₂ := G₂.nonemptyVertex
  rw [landmarkHausdorffShift_def, G₁.landmarkSet_def, G₂.landmarkSet_def]
  exact hausdorffDist_range_eq_max_sup'_inf' (emb₁ ∘ G₁.landmark) (emb₂ ∘ G₂.landmark)
/-- Pointwise landmark perturbation bound: if two graphs share the same vertex index type $V_1$ and
$d(\mathrm{emb}_1(c_1(i)), \mathrm{emb}_2(c_2(i))) \le r$ for all $i \in V_1$ ($r \ge 0$), then
$r_\delta \le r$. -/
theorem landmarkHausdorffShift_le_of_pointwise (G₁ : ProbBallMapperGraph X₁ V₁) (emb₁ : X₁ → M)
    (G₂ : ProbBallMapperGraph X₂ V₁) (emb₂ : X₂ → M) {r : ℝ} (hr : 0 ≤ r)
    (hpt : ∀ i : V₁, dist (emb₁ (G₁.landmark i)) (emb₂ (G₂.landmark i)) ≤ r) :
    landmarkHausdorffShift G₁ emb₁ G₂ emb₂ ≤ r := by
  rw [landmarkHausdorffShift_def, G₁.landmarkSet_def, G₂.landmarkSet_def]
  refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
  · rintro _ ⟨i, rfl⟩; exact ⟨emb₂ (G₂.landmark i), ⟨i, rfl⟩, hpt i⟩
  · rintro _ ⟨i, rfl⟩; exact ⟨emb₁ (G₁.landmark i), ⟨i, rfl⟩, by rw [dist_comm]; exact hpt i⟩
/-- In the fixed-cover regime where two probabilistic Ball Mapper graphs have identical ambient
landmark sets, the landmark Hausdorff shift $r_\delta$ vanishes. -/
theorem landmarkHausdorffShift_eq_zero_of_same_landmarks
    (G₁ : ProbBallMapperGraph X₁ V₁) (emb₁ : X₁ → M) (G₂ : ProbBallMapperGraph X₂ V₂)
    (emb₂ : X₂ → M) (hsame : G₁.landmarkSet emb₁ = G₂.landmarkSet emb₂) :
    landmarkHausdorffShift G₁ emb₁ G₂ emb₂ = 0 := by
  rw [landmarkHausdorffShift_def, hsame, Metric.hausdorffDist_self_zero]

end LandmarkHausdorffShift

end Papers.arxiv_2608_11397
