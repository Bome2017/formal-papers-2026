module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romano Li, Jianfei Cao, "The
   Condition-Number Principle for Prototype Clustering", arXiv:2604.07744 (v1),
   https://arxiv.org/abs/2604.07744v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07744.Defs
public import Papers.arxiv_2604_07744.MainStability
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Extensions: Heterogeneous Losses, Hierarchical Benchmarks, and Dynamic Tracking

Extensions of the deterministic prototype-clustering stability framework of Li and Cao
(`arXiv:2604.07744v1`, Section 7 and Appendix C), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_07744.heteroClusteringObj`, `Papers.arxiv_2604_07744.heteroOptObj`,
  `Papers.arxiv_2604_07744.lowerEnvelopeIncrement`,
  `Papers.arxiv_2604_07744.upperEnvelopeScale`, `Papers.arxiv_2604_07744.heteroCondNumber`:
  heterogeneous clustering objective, optimal value, envelope increment/scale, and heterogeneous
  condition number $\kappa_{\mathrm{het}}$.
- `Papers.arxiv_2604_07744.heteroCondNumber_weighted`: exact weight-ratio factorization of the
  heterogeneous condition number for positively weighted losses $g_i(r) = w_i g_0(r)$.
- `Papers.arxiv_2604_07744.heterogeneous_stability`,
  `Papers.arxiv_2604_07744.heterogeneous_condNumber_stability`: stability bounds for
  heterogeneous clustering objectives with exact constant $1$.
- `Papers.arxiv_2604_07744.treeError`, `Papers.arxiv_2604_07744.hierarchical_stability`,
  `Papers.arxiv_2604_07744.condNumber_uniform_bound_of_consistent`: additive multi-resolution
  tree error, level-wise hierarchical stability, and uniform condition-number control for
  geometrically consistent hierarchies.
- `Papers.arxiv_2604_07744.hausdorffDrift`, `Papers.arxiv_2604_07744.trackingCondNumber`,
  `Papers.arxiv_2604_07744.protoDisp_le_hausdorffDrift_of_lt_half_sep`,
  `Papers.arxiv_2604_07744.tracking_stability_of_decomp`,
  `Papers.arxiv_2604_07744.tracking_stability`: Hausdorff drift control, Hausdorff-to-permutation
  matching below half-separation, and dynamic tracking stability in both additive-decomposition
  and unconditional Hausdorff-drift forms.
- `Papers.arxiv_2604_07744.exists_nondegenerate_heterogeneous_and_tracking`: concrete
  non-degenerate Euclidean witness in $\mathbb{R}^2$ ($n = 4$, $k = 2$) jointly instantiating the
  heterogeneous and dynamic tracking stability theorems with nontrivial bounds $< 1$.

## Source correspondence (`arXiv:2604.07744v1`)

- `\label{eq:hetero_obj}`, `\label{def:envelope}` (`07-generalizations.tex:7-23`):
  `heteroClusteringObj`, `heteroOptObj`, `lowerEnvelopeIncrement`, `upperEnvelopeScale`,
  `heteroCondNumber`.
- `\label{rem:weighted}` (`07-generalizations.tex:30-38`): `isAdmissibleLoss_weighted`,
  `uniformIncrement_const_mul`, `lowerEnvelopeIncrement_weighted`, `upperEnvelopeScale_weighted`,
  `heteroCondNumber_weighted`.
- `\label{cor:heterogeneous}`, `\label{eq:hetero_bound}` (`07-generalizations.tex:40-49`,
  `C.tex:5-91`): `hetero_aggregate_excess_loss`, `heterogeneous_stability`,
  `heterogeneous_condNumber_stability`.
- `\label{subsec:6.2}`, `\label{eq:tree_bound}`
  (`07-generalizations.tex:55-70`): `treeError`, `hierarchical_stability`,
  `condNumber_uniform_bound_of_consistent`, `hierarchical_stability_uniform_condNumber`.
- `\label{subsec:6.3}`,
  `\label{eq:tracking_bound}` (`07-generalizations.tex:72-100`, `C.tex:93-161`):
  `hausdorffDrift`, `trackingCondNumber`, `protoDisp_le_hausdorffDrift_of_lt_half_sep`,
  `tracking_stability_of_decomp`, `tracking_stability`.

## Formalization Notes
None in the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2604_07744

open scoped NNReal
open ProbabilityTheory

/-! ### Section 1: Heterogeneous Objectives and Envelope Condition Numbers -/

section HeterogeneousObjective

variable {ι κ X : Type*} [Fintype ι] [PseudoMetricSpace X]

/-- Heterogeneous prototype-clustering objective
$\mathcal{L}_n(\mathcal{C}, \theta) = \sum_{i} g_i(d(x_i, \theta_{c(i)}))$ with
instance-specific losses $g_i$. -/
noncomputable def heteroClusteringObj (x : ι → X) (g : ι → ℝ → ℝ) (c : ι → κ) (θ : κ → X) : ℝ :=
  ∑ i : ι, g i (dist (x i) (θ (c i)))

/-- Unfolding identity for `heteroClusteringObj`. -/
lemma heteroClusteringObj_def (x : ι → X) (g : ι → ℝ → ℝ) (c : ι → κ) (θ : κ → X) :
    heteroClusteringObj x g c θ = ∑ i : ι, g i (dist (x i) (θ (c i))) := by
  rfl

/-- Cluster-fiber form of `heteroClusteringObj`:
$\mathcal{L}_n(\mathcal{C}, \theta) = \sum_j \sum_{i \in C_j} g_i(d(x_i, \theta_j))$. -/
theorem heteroClusteringObj_eq_sum_clusterFiber [Fintype κ] [DecidableEq κ] (x : ι → X)
    (g : ι → ℝ → ℝ) (c : ι → κ) (θ : κ → X) :
    heteroClusteringObj x g c θ =
      ∑ j : κ, ∑ i ∈ clusterFiber c j, g i (dist (x i) (θ j)) := by
  rw [heteroClusteringObj_def]
  have hfiber : ∀ j : κ,
      ∑ i ∈ clusterFiber c j, g i (dist (x i) (θ j)) =
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ c i = j), g i (dist (x i) (θ (c i))) := by
    intro j
    have hset : clusterFiber c j = Finset.univ.filter (fun i : ι ↦ c i = j) := by
      ext i
      simp only [mem_clusterFiber_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hset]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hfiber]
  exact (Finset.sum_fiberwise_of_maps_to (g := c) (fun _ _ ↦ Finset.mem_univ _)
    (fun i ↦ g i (dist (x i) (θ (c i))))).symm

/-- Nonnegativity of `heteroClusteringObj` when every instance loss is admissible. -/
theorem heteroClusteringObj_nonneg (x : ι → X) {g : ι → ℝ → ℝ}
    (hg : ∀ i, IsAdmissibleLoss (g i)) (c : ι → κ) (θ : κ → X) :
    0 ≤ heteroClusteringObj x g c θ := by
  rw [heteroClusteringObj_def]
  exact Finset.sum_nonneg fun i _ ↦ (hg i).nonneg dist_nonneg

/-- When every instance uses the same loss $g_0$, `heteroClusteringObj` agrees with
`clusteringObj`. -/
theorem heteroClusteringObj_const [Fintype κ] [DecidableEq κ] (x : ι → X) (g₀ : ℝ → ℝ)
    (c : ι → κ) (θ : κ → X) :
    heteroClusteringObj x (fun _ ↦ g₀) c θ = clusteringObj x g₀ c θ := by
  rw [heteroClusteringObj_def, clusteringObj_eq_sum]

end HeterogeneousObjective

section HeterogeneousOptObj

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

/-- Optimal heterogeneous clustering objective value
$\mathsf{OPT}_n := \inf_{\mathcal{C}, \theta \in \Theta^k} \mathcal{L}_n(\mathcal{C}, \theta)$. -/
noncomputable def heteroOptObj (κ : Type*) (x : ι → X) (g : ι → ℝ → ℝ) (Θ : Set X) : ℝ :=
  sInf {v : ℝ | ∃ (c : ι → κ) (θ : κ → X), (∀ j, θ j ∈ Θ) ∧ v = heteroClusteringObj x g c θ}

/-- Unfolding identity for `heteroOptObj`. -/
lemma heteroOptObj_def (κ : Type*) (x : ι → X) (g : ι → ℝ → ℝ) (Θ : Set X) :
    heteroOptObj κ x g Θ =
      sInf {v : ℝ | ∃ (c : ι → κ) (θ : κ → X),
        (∀ j, θ j ∈ Θ) ∧ v = heteroClusteringObj x g c θ} := by
  rfl

/-- For admissible instance losses, the set of feasible heterogeneous objective values is bounded
below by $0$. -/
lemma heteroOptObj_bddBelow (κ : Type*) (x : ι → X) {g : ι → ℝ → ℝ}
    (hg : ∀ i, IsAdmissibleLoss (g i)) (Θ : Set X) :
    BddBelow
      {v : ℝ | ∃ (c : ι → κ) (θ : κ → X), (∀ j, θ j ∈ Θ) ∧ v = heteroClusteringObj x g c θ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, θ, _, rfl⟩
  exact heteroClusteringObj_nonneg x hg c θ

/-- Any feasible pair $(c, \theta)$ upper-bounds `heteroOptObj`. -/
theorem heteroOptObj_le {κ : Type*} (x : ι → X) {g : ι → ℝ → ℝ}
    (hg : ∀ i, IsAdmissibleLoss (g i)) {Θ : Set X} (c : ι → κ) {θ : κ → X}
    (hθ : ∀ j, θ j ∈ Θ) :
    heteroOptObj κ x g Θ ≤ heteroClusteringObj x g c θ := by
  rw [heteroOptObj_def]
  exact csInf_le (heteroOptObj_bddBelow κ x hg Θ) ⟨c, θ, hθ, rfl⟩

/-- Nonnegativity of `heteroOptObj` for admissible instance losses when at least one feasible
clustering exists. -/
theorem heteroOptObj_nonneg {κ : Type*} (x : ι → X) {g : ι → ℝ → ℝ}
    (hg : ∀ i, IsAdmissibleLoss (g i)) {Θ : Set X} (c : ι → κ) {θ : κ → X}
    (hθ : ∀ j, θ j ∈ Θ) :
    0 ≤ heteroOptObj κ x g Θ := by
  rw [heteroOptObj_def]
  refine le_csInf ⟨heteroClusteringObj x g c θ, ⟨c, θ, hθ, rfl⟩⟩ ?_
  rintro _ ⟨c', θ', _, rfl⟩
  exact heteroClusteringObj_nonneg x hg c' θ'

end HeterogeneousOptObj

section EnvelopeQuantities

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Uniform lower envelope increment
$\underline{\Delta}(\gamma; D) := \min_i \Delta_{g_i}(\gamma; D)$ across a finite family of
instance losses. -/
noncomputable def lowerEnvelopeIncrement (g : ι → ℝ → ℝ) (γ D : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦ uniformIncrement (g i) γ D

/-- Unfolding identity for `lowerEnvelopeIncrement`. -/
lemma lowerEnvelopeIncrement_def (g : ι → ℝ → ℝ) (γ D : ℝ) :
    lowerEnvelopeIncrement g γ D =
      Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦ uniformIncrement (g i) γ D := by
  rfl

/-- Every instance increment is bounded below by `lowerEnvelopeIncrement`. -/
theorem lowerEnvelopeIncrement_le (g : ι → ℝ → ℝ) (γ D : ℝ) (i : ι) :
    lowerEnvelopeIncrement g γ D ≤ uniformIncrement (g i) γ D := by
  rw [lowerEnvelopeIncrement_def]
  exact Finset.inf'_le (fun i' : ι ↦ uniformIncrement (g i') γ D) (Finset.mem_univ i)

/-- Nonnegativity of `lowerEnvelopeIncrement` for admissible instance losses with $\gamma \ge 0$
and $D \ge 0$. -/
theorem lowerEnvelopeIncrement_nonneg {g : ι → ℝ → ℝ} (hg : ∀ i, IsAdmissibleLoss (g i))
    {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D) : 0 ≤ lowerEnvelopeIncrement g γ D := by
  rw [lowerEnvelopeIncrement_def, Finset.le_inf'_iff]
  intro i _
  exact uniformIncrement_nonneg (hg i) hγ hD

/-- Uniform upper envelope scale $\overline{G}(D) := \max_i g_i(D)$ across a finite family of
instance losses. -/
noncomputable def upperEnvelopeScale (g : ι → ℝ → ℝ) (D : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ g i D

/-- Unfolding identity for `upperEnvelopeScale`. -/
lemma upperEnvelopeScale_def (g : ι → ℝ → ℝ) (D : ℝ) :
    upperEnvelopeScale g D = Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ g i D := by
  rfl

/-- Every instance loss value at radius $D$ is bounded above by `upperEnvelopeScale`. -/
theorem le_upperEnvelopeScale (g : ι → ℝ → ℝ) (D : ℝ) (i : ι) :
    g i D ≤ upperEnvelopeScale g D := by
  rw [upperEnvelopeScale_def]
  exact Finset.le_sup' (fun i' : ι ↦ g i' D) (Finset.mem_univ i)

/-- Nonnegativity of `upperEnvelopeScale` for admissible instance losses with $D \ge 0$. -/
theorem upperEnvelopeScale_nonneg {g : ι → ℝ → ℝ} (hg : ∀ i, IsAdmissibleLoss (g i))
    {D : ℝ} (hD : 0 ≤ D) : 0 ≤ upperEnvelopeScale g D := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ((hg i).nonneg hD).trans (le_upperEnvelopeScale g D i)

/-- Heterogeneous clustering condition number
$\kappa_{\mathrm{het}} := \overline{G}(D) / \underline{\Delta}(\gamma; D)$. -/
noncomputable def heteroCondNumber (g : ι → ℝ → ℝ) (γ D : ℝ) : ℝ :=
  upperEnvelopeScale g D / lowerEnvelopeIncrement g γ D

/-- Unfolding identity for `heteroCondNumber`. -/
lemma heteroCondNumber_def (g : ι → ℝ → ℝ) (γ D : ℝ) :
    heteroCondNumber g γ D = upperEnvelopeScale g D / lowerEnvelopeIncrement g γ D := by
  rfl

/-- Nonnegativity of `heteroCondNumber` for admissible instance losses with $\gamma \ge 0$ and
$D \ge 0$. -/
theorem heteroCondNumber_nonneg {g : ι → ℝ → ℝ} (hg : ∀ i, IsAdmissibleLoss (g i))
    {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D) : 0 ≤ heteroCondNumber g γ D :=
  div_nonneg (upperEnvelopeScale_nonneg hg hD) (lowerEnvelopeIncrement_nonneg hg hγ hD)

/-- Benchmark heterogeneous objective upper bound
$\mathcal{L}_n(\mathcal{C}^*, \theta^*) \le n \overline{G}(D_{\mathrm{eff}})$. -/
theorem heteroClusteringObj_le_card_mul_upperEnvelopeScale {κ X : Type*} [PseudoMetricSpace X]
    (x : ι → X) {g : ι → ℝ → ℝ} (hg : ∀ i, IsAdmissibleLoss (g i)) (cStar : ι → κ)
    (θStar : κ → X) :
    heteroClusteringObj x g cStar θStar ≤
      (Fintype.card ι : ℝ) * upperEnvelopeScale g (effRadius x cStar θStar) := by
  rw [heteroClusteringObj_def]
  calc
    ∑ i : ι, g i (dist (x i) (θStar (cStar i)))
        ≤ ∑ _i : ι, upperEnvelopeScale g (effRadius x cStar θStar) :=
          Finset.sum_le_sum fun i _ ↦
            ((hg i).mono dist_nonneg (dist_le_effRadius x cStar θStar i)).trans
              (le_upperEnvelopeScale g (effRadius x cStar θStar) i)
    _ = (Fintype.card ι : ℝ) * upperEnvelopeScale g (effRadius x cStar θStar) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- Average optimal heterogeneous objective upper bound
$\mathsf{OPT}_n / n \le \overline{G}(D_{\mathrm{eff}})$ with exact constant $1$ whenever
$\theta^*$ is feasible in $\Theta$. -/
theorem heteroOptObj_div_card_le_upperEnvelopeScale {κ X : Type*} [PseudoMetricSpace X]
    (x : ι → X) {g : ι → ℝ → ℝ} (hg : ∀ i, IsAdmissibleLoss (g i)) {Θ : Set X}
    (cStar : ι → κ) {θStar : κ → X} (hθ : ∀ j, θStar j ∈ Θ) :
    heteroOptObj κ x g Θ / (Fintype.card ι : ℝ) ≤
      upperEnvelopeScale g (effRadius x cStar θStar) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hn, mul_comm]
  exact (heteroOptObj_le x hg cStar hθ).trans
    (heteroClusteringObj_le_card_mul_upperEnvelopeScale x hg cStar θStar)

end EnvelopeQuantities

/-! ### Section 2: Positively Weighted Losses -/

section WeightedLosses

/-- Scaling an admissible loss by positive instance weights preserves admissibility for every
point. -/
theorem isAdmissibleLoss_weighted {ι : Type*} {w : ι → ℝ} {g₀ : ℝ → ℝ}
    (hw : ∀ i, 0 < w i) (hg₀ : IsAdmissibleLoss g₀) :
    ∀ i, IsAdmissibleLoss (fun r ↦ w i * g₀ r) := by
  intro i
  rw [isAdmissibleLoss_iff]
  refine ⟨fun r hr ↦ mul_nonneg (hw i).le (hg₀.nonneg hr), by simp [hg₀.map_zero], ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hle
    exact mul_le_mul_of_nonneg_left (hg₀.monotoneOn hr₁ hr₂ hle) (hw i).le
  · exact continuousOn_const.mul hg₀.continuousOn

/-- Positive scalar multiplication pulls out of `uniformIncrement`. -/
theorem uniformIncrement_const_mul {g₀ : ℝ → ℝ} (hg₀ : IsAdmissibleLoss g₀) {c γ D : ℝ}
    (hc : 0 < c) (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    uniformIncrement (fun r ↦ c * g₀ r) γ D = c * uniformIncrement g₀ γ D := by
  have hcg : IsAdmissibleLoss (fun r ↦ c * g₀ r) := by
    rw [isAdmissibleLoss_iff]
    refine ⟨fun r hr ↦ mul_nonneg hc.le (hg₀.nonneg hr), by simp [hg₀.map_zero], ?_, ?_⟩
    · intro r₁ hr₁ r₂ hr₂ hle
      exact mul_le_mul_of_nonneg_left (hg₀.monotoneOn hr₁ hr₂ hle) hc.le
    · exact continuousOn_const.mul hg₀.continuousOn
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hc]
    refine le_uniformIncrement hD fun r hr ↦ ?_
    rw [div_le_iff₀' hc, mul_sub]
    exact uniformIncrement_le hcg hγ hr.1 hr.2
  · refine le_uniformIncrement hD fun r hr ↦ ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (uniformIncrement_le hg₀ hγ hr.1 hr.2) hc.le

/-- Lower envelope increment of a positively weighted loss family factors as
$(\min_i w_i) \cdot \Delta_{g_0}(\gamma; D)$. -/
theorem lowerEnvelopeIncrement_weighted {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    {g₀ : ℝ → ℝ} (hw : ∀ i, 0 < w i) (hg₀ : IsAdmissibleLoss g₀) {γ D : ℝ}
    (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    lowerEnvelopeIncrement (fun i r ↦ w i * g₀ r) γ D =
      (Finset.univ.inf' Finset.univ_nonempty w) * uniformIncrement g₀ γ D := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ :
      Finset ι).Nonempty) w
    rw [hi₀, ← uniformIncrement_const_mul hg₀ (hw i₀) hγ hD]
    exact lowerEnvelopeIncrement_le (fun i r ↦ w i * g₀ r) γ D i₀
  · rw [lowerEnvelopeIncrement_def, Finset.le_inf'_iff]
    intro i _
    rw [uniformIncrement_const_mul hg₀ (hw i) hγ hD]
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le w (Finset.mem_univ i))
      (uniformIncrement_nonneg hg₀ hγ hD)

/-- Upper envelope scale of a positively weighted loss family factors as
$(\max_i w_i) \cdot g_0(D)$. -/
theorem upperEnvelopeScale_weighted {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    {g₀ : ℝ → ℝ} (hg₀ : IsAdmissibleLoss g₀) {D : ℝ} (hD : 0 ≤ D) :
    upperEnvelopeScale (fun i r ↦ w i * g₀ r) D =
      (Finset.univ.sup' Finset.univ_nonempty w) * g₀ D := by
  refine le_antisymm ?_ ?_
  · rw [upperEnvelopeScale_def, Finset.sup'_le_iff]
    intro i _
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' w (Finset.mem_univ i)) (hg₀.nonneg hD)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ :
      Finset ι).Nonempty) w
    rw [hi₀]
    exact le_upperEnvelopeScale (fun i r ↦ w i * g₀ r) D i₀

/-- For positively weighted losses $g_i(r) = w_i g_0(r)$, the heterogeneous condition number
inherits the exact weight ratio $(\max_i w_i) / (\min_i w_i)$ multiplying $\kappa(g_0, \gamma, D)$.
-/
theorem heteroCondNumber_weighted {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    {g₀ : ℝ → ℝ} (hw : ∀ i, 0 < w i) (hg₀ : IsAdmissibleLoss g₀) {γ D : ℝ}
    (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    heteroCondNumber (fun i r ↦ w i * g₀ r) γ D =
      ((Finset.univ.sup' Finset.univ_nonempty w) /
          (Finset.univ.inf' Finset.univ_nonempty w)) * condNumber g₀ γ D := by
  rw [heteroCondNumber_def, condNumber_def, upperEnvelopeScale_weighted hg₀ hD,
    lowerEnvelopeIncrement_weighted hw hg₀ hγ hD, mul_div_mul_comm]

end WeightedLosses

/-! ### Section 3: Heterogeneous Stability Bounds -/

section HeterogeneousStability

variable {ι κ X : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nontrivial κ] [DecidableEq κ]
  [PseudoMetricSpace X]

/-- Aggregate excess-loss lower bound for heterogeneous losses in terms of the lower envelope
increment $\underline{\Delta}(\gamma - \eta; D_{\mathrm{eff}})$ and uniform Lipschitz constant
$\overline{L}$. -/
theorem hetero_aggregate_excess_loss {x : ι → X} {g : ι → ℝ → ℝ} {LBar : ℝ≥0}
    {cHat cStar : ι → κ} {θHat θStar : κ → X}
    (hg : ∀ i, IsAdmissibleLoss (g i))
    (hLip : ∀ i, LipschitzOnWith LBar (g i)
      (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar) :
    (Fintype.card ι : ℝ) * hammingDist cHat cStar *
        lowerEnvelopeIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
          (effRadius x cStar θStar) -
      (Fintype.card ι : ℝ) * (LBar : ℝ) * protoDisp θHat θStar ≤
    heteroClusteringObj x g cHat θHat - heteroClusteringObj x g cStar θStar := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_protoDisp θHat θStar
  set Δ := lowerEnvelopeIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
    (effRadius x cStar θStar)
  set η := protoDisp θHat θStar
  set D := effRadius x cStar θStar
  set M := (Finset.univ : Finset ι).filter fun i ↦ cHat i ≠ (π ∘ cStar) i
  set M' := (Finset.univ : Finset ι).filter fun i ↦ ¬ cHat i ≠ (π ∘ cStar) i
  have hobj :
      heteroClusteringObj x g cHat θHat - heteroClusteringObj x g cStar θStar =
        (∑ i ∈ M, (g i (dist (x i) (θHat (cHat i))) - g i (dist (x i) (θStar (cStar i))))) +
        (∑ i ∈ M', (g i (dist (x i) (θHat (cHat i))) - g i (dist (x i) (θStar (cStar i))))) := by
    rw [heteroClusteringObj_def, heteroClusteringObj_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ cHat i ≠ (π ∘ cStar) i)]
  have hM : (M.card : ℝ) * Δ ≤
      ∑ i ∈ M, (g i (dist (x i) (θHat (cHat i))) - g i (dist (x i) (θStar (cStar i)))) := by
    calc (M.card : ℝ) * Δ = ∑ _i ∈ M, Δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦
          (lowerEnvelopeIncrement_le g (geomMargin x cStar θStar - η) D i).trans
            (pointwise_cost_misclassification (hg i) hπ hη (Finset.mem_filter.mp hi).2)
  have hM' : -((M'.card : ℝ) * ((LBar : ℝ) * η)) ≤
      ∑ i ∈ M', (g i (dist (x i) (θHat (cHat i))) - g i (dist (x i) (θStar (cStar i)))) := by
    calc -((M'.card : ℝ) * ((LBar : ℝ) * η)) = ∑ _i ∈ M', -((LBar : ℝ) * η) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have heq : cHat i = π (cStar i) := not_ne_iff.mp (Finset.mem_filter.mp hi).2
            rw [heq]
            have hD_nn : 0 ≤ D := effRadius_nonneg x cStar θStar
            have hsep_nn : 0 ≤ protoSep θStar := protoSep_nonneg θStar
            have hr1 : dist (x i) (θStar (cStar i)) ≤ D := dist_le_effRadius x cStar θStar i
            have hdisp : dist (θHat (π (cStar i))) (θStar (cStar i)) ≤ η := hπ (cStar i)
            have h1 := dist_triangle (x i) (θHat (π (cStar i))) (θStar (cStar i))
            have h2 := dist_triangle (x i) (θStar (cStar i)) (θHat (π (cStar i)))
            rw [dist_comm (θStar (cStar i)) (θHat (π (cStar i)))] at h2
            have hmem1 : dist (x i) (θStar (cStar i)) ∈ Set.Icc 0 (D + protoSep θStar) :=
              ⟨dist_nonneg, by linarith⟩
            have hmem2 : dist (x i) (θHat (π (cStar i))) ∈ Set.Icc 0 (D + protoSep θStar) :=
              ⟨dist_nonneg, by have := geomMargin_def x cStar θStar; linarith⟩
            have hdd : dist (dist (x i) (θStar (cStar i)))
                (dist (x i) (θHat (π (cStar i)))) ≤ η := by
              rw [Real.dist_eq, abs_sub_le_iff]
              constructor <;> linarith
            have hglip := (hLip i).dist_le_mul _ hmem1 _ hmem2
            rw [Real.dist_eq] at hglip
            have hsub := ((le_abs_self _).trans hglip).trans
              (mul_le_mul_of_nonneg_left hdd LBar.coe_nonneg)
            linarith
  have hM'_card : (M'.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
  have hmul : (M'.card : ℝ) * ((LBar : ℝ) * η) ≤ (Fintype.card ι : ℝ) * ((LBar : ℝ) * η) :=
    mul_le_mul_of_nonneg_right hM'_card (mul_nonneg LBar.coe_nonneg (protoDisp_nonneg θHat θStar))
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have herr : (Fintype.card ι : ℝ) * classificationErrorRate Finset.univ cHat (π ∘ cStar) =
      (M.card : ℝ) := by
    rw [classificationErrorRate_apply, Finset.card_univ, mul_div_cancel₀ _ hn.ne']
  have hΔ_nn : 0 ≤ Δ := lowerEnvelopeIncrement_nonneg hg (sub_nonneg.mpr hη.le)
    (effRadius_nonneg x cStar θStar)
  have hham : (Fintype.card ι : ℝ) * hammingDist cHat cStar * Δ ≤ (M.card : ℝ) * Δ := by
    rw [← herr]
    have hle := hammingDist_le_perm cHat cStar π
    gcongr
  rw [hobj]
  linarith

/-- Heterogeneous stability bound: for instance-specific admissible losses with lower increment
envelope $\underline{\Delta}(\gamma - \eta; D_{\mathrm{eff}}) > 0$ and uniform Lipschitz constant
$\overline{L}$, any $(1 + \delta)$-near-optimal solution satisfies the heterogeneous stability
inequality. -/
theorem heterogeneous_stability {x : ι → X} {g : ι → ℝ → ℝ} {LBar : ℝ≥0} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar : κ → X} {δ δApprox : ℝ}
    (hg : ∀ i, IsAdmissibleLoss (g i))
    (hLip : ∀ i, LipschitzOnWith LBar (g i)
      (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar)
    (hΔ : 0 < lowerEnvelopeIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
      (effRadius x cStar θStar))
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hδapprox : 0 ≤ δApprox)
    (hgap : heteroClusteringObj x g cHat θHat ≤ (1 + δ) * heteroOptObj κ x g Θ)
    (happrox : heteroClusteringObj x g cStar θStar = (1 + δApprox) * heteroOptObj κ x g Θ) :
    hammingDist cHat cStar ≤
      (heteroOptObj κ x g Θ /
          ((Fintype.card ι : ℝ) *
            lowerEnvelopeIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
              (effRadius x cStar θStar))) * (δ + δApprox) +
        ((LBar : ℝ) * protoDisp θHat θStar) /
          lowerEnvelopeIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
            (effRadius x cStar θStar) := by
  set Δ := lowerEnvelopeIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
    (effRadius x cStar θStar)
  have hagg := hetero_aggregate_excess_loss (cHat := cHat) hg hLip hη
  have hprod : 0 ≤ δApprox * heteroOptObj κ x g Θ :=
    mul_nonneg hδapprox (heteroOptObj_nonneg x hg cStar hθStar)
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : hammingDist cHat cStar ≤
      ((δ + δApprox) * heteroOptObj κ x g Θ +
          (Fintype.card ι : ℝ) * (LBar : ℝ) * protoDisp θHat θStar) /
        ((Fintype.card ι : ℝ) * Δ) := (le_div_iff₀ (mul_pos hn hΔ)).mpr (by nlinarith)
  have heq :
      ((δ + δApprox) * heteroOptObj κ x g Θ +
          (Fintype.card ι : ℝ) * (LBar : ℝ) * protoDisp θHat θStar) /
          ((Fintype.card ι : ℝ) * Δ) =
        (heteroOptObj κ x g Θ / ((Fintype.card ι : ℝ) * Δ)) * (δ + δApprox) +
          ((LBar : ℝ) * protoDisp θHat θStar) / Δ := by
    field_simp [hn.ne', hΔ.ne']
  rwa [heq] at hdiv

/-- Condition-number form of heterogeneous stability with exact constant $1$, using
$\mathsf{OPT}_n / n \le \overline{G}(D_{\mathrm{eff}})$. -/
theorem heterogeneous_condNumber_stability {x : ι → X} {g : ι → ℝ → ℝ} {LBar : ℝ≥0} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar : κ → X} {δ δApprox : ℝ}
    (hg : ∀ i, IsAdmissibleLoss (g i))
    (hLip : ∀ i, LipschitzOnWith LBar (g i)
      (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar)
    (hΔ : 0 < lowerEnvelopeIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
      (effRadius x cStar θStar))
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hδ : 0 ≤ δ) (hδapprox : 0 ≤ δApprox)
    (hgap : heteroClusteringObj x g cHat θHat ≤ (1 + δ) * heteroOptObj κ x g Θ)
    (happrox : heteroClusteringObj x g cStar θStar = (1 + δApprox) * heteroOptObj κ x g Θ) :
    hammingDist cHat cStar ≤
      heteroCondNumber g (geomMargin x cStar θStar - protoDisp θHat θStar)
          (effRadius x cStar θStar) * (δ + δApprox) +
        ((LBar : ℝ) * protoDisp θHat θStar) /
          lowerEnvelopeIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
            (effRadius x cStar θStar) := by
  set γ := geomMargin x cStar θStar
  set D := effRadius x cStar θStar
  set η := protoDisp θHat θStar
  set Δ := lowerEnvelopeIncrement g (γ - η) D
  have hmain := heterogeneous_stability (cHat := cHat) hg hLip hη hΔ hθStar hδapprox hgap happrox
  have hopt_le := heteroOptObj_div_card_le_upperEnvelopeScale x hg cStar hθStar
  have hsum_nn : 0 ≤ δ + δApprox := add_nonneg hδ hδapprox
  have hterm1 : (heteroOptObj κ x g Θ / ((Fintype.card ι : ℝ) * Δ)) * (δ + δApprox) ≤
      heteroCondNumber g (γ - η) D * (δ + δApprox) := by
    rw [← div_div, heteroCondNumber_def]
    gcongr
  exact hmain.trans (add_le_add_left hterm1 _)

end HeterogeneousStability

/-! ### Section 4: Hierarchical and Multi-Resolution Benchmarks -/

section HierarchicalStability

/-- Additive multi-level tree error $p_{\mathrm{tree}} := \sum_l p_l$ aggregating level-wise
misclassification rates across a finite family of hierarchy levels. -/
noncomputable def treeError {L : Type*} [Fintype L] (p : L → ℝ) : ℝ :=
  ∑ l : L, p l

/-- Unfolding identity for `treeError`. -/
lemma treeError_def {L : Type*} [Fintype L] (p : L → ℝ) :
    treeError p = ∑ l : L, p l := by
  rfl

/-- Nonnegativity of `treeError` when every level error is nonnegative. -/
theorem treeError_nonneg {L : Type*} [Fintype L] {p : L → ℝ} (hp : ∀ l, 0 ≤ p l) :
    0 ≤ treeError p := by
  rw [treeError_def]
  exact Finset.sum_nonneg fun l _ ↦ hp l

/-- Level-wise stability bound for a multi-resolution hierarchy: summing the condition-number
stability bound across all levels controls the additive tree error with exact constant $1$. -/
theorem hierarchical_stability {L : Type*} [Fintype L] {ι κ : L → Type*}
    [∀ l, Fintype (ι l)] [∀ l, Nonempty (ι l)]
    [∀ l, Fintype (κ l)] [∀ l, Nontrivial (κ l)] [∀ l, DecidableEq (κ l)]
    {X : Type*} [PseudoMetricSpace X]
    {g : ℝ → ℝ} {L_g : ℝ≥0}
    (x : ∀ l, ι l → X) (cHat cStar : ∀ l, ι l → κ l) (θHat θStar : ∀ l, κ l → X)
    (Θ : L → Set X) (δ δApprox : L → ℝ)
    (hg : IsAdmissibleLoss g)
    (hLip : ∀ l, LipschitzOnWith L_g g
      (Set.Icc 0 (effRadius (x l) (cStar l) (θStar l) + protoSep (θStar l))))
    (hη : ∀ l, protoDisp (θHat l) (θStar l) < geomMargin (x l) (cStar l) (θStar l))
    (hΔ : ∀ l, 0 < uniformIncrement g
      (geomMargin (x l) (cStar l) (θStar l) - protoDisp (θHat l) (θStar l))
      (effRadius (x l) (cStar l) (θStar l)))
    (hθStar : ∀ l j, θStar l j ∈ Θ l)
    (hδ : ∀ l, 0 ≤ δ l) (hδapprox : ∀ l, 0 ≤ δApprox l)
    (hgap : ∀ l, clusteringObj (x l) g (cHat l) (θHat l) ≤
      (1 + δ l) * optObj (κ l) (x l) g (Θ l))
    (happrox : ∀ l, clusteringObj (x l) g (cStar l) (θStar l) =
      (1 + δApprox l) * optObj (κ l) (x l) g (Θ l)) :
    treeError (fun l ↦ hammingDist (cHat l) (cStar l)) ≤
      ∑ l : L,
        (condNumber g
            (geomMargin (x l) (cStar l) (θStar l) - protoDisp (θHat l) (θStar l))
            (effRadius (x l) (cStar l) (θStar l)) * (δ l + δApprox l) +
          ((L_g : ℝ) * protoDisp (θHat l) (θStar l)) /
            uniformIncrement g
              (geomMargin (x l) (cStar l) (θStar l) - protoDisp (θHat l) (θStar l))
              (effRadius (x l) (cStar l) (θStar l))) := by
  rw [treeError_def]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hmain := global_stability (cHat := cHat l) hg (hLip l) (hη l) (hΔ l) (hθStar l)
    (hδapprox l) (hgap l) (happrox l)
  have hopt_le := optObj_div_card_le_effRadius (x l) hg (cStar l) (hθStar l)
  have hsum_nn : 0 ≤ δ l + δApprox l := add_nonneg (hδ l) (hδapprox l)
  have hΔl := hΔ l
  have hterm1 :
      (optObj (κ l) (x l) g (Θ l) /
          ((Fintype.card (ι l) : ℝ) *
            uniformIncrement g
              (geomMargin (x l) (cStar l) (θStar l) - protoDisp (θHat l) (θStar l))
              (effRadius (x l) (cStar l) (θStar l)))) * (δ l + δApprox l) ≤
        condNumber g
          (geomMargin (x l) (cStar l) (θStar l) - protoDisp (θHat l) (θStar l))
          (effRadius (x l) (cStar l) (θStar l)) * (δ l + δApprox l) := by
    rw [← div_div, condNumber_def]
    gcongr
  exact hmain.trans (add_le_add_left hterm1 _)

/-- Uniform condition-number bound for a geometrically consistent hierarchy under a positively
homogeneous admissible loss: whenever $\gamma_l \ge \rho D_l$ with $D_l > 0$ and $\rho > 0$,
every level satisfies $\kappa(g, \gamma_l, D_l) \le \kappa(g, \rho, 1)$. -/
theorem condNumber_uniform_bound_of_consistent {L : Type*} {g : ℝ → ℝ} {p ρ : ℝ}
    {γ D : L → ℝ} (hg : IsAdmissibleLoss g)
    (hhom : ∀ c, 0 < c → ∀ r, 0 ≤ r → g (c * r) = c ^ p * g r)
    (hρ : 0 < ρ) (hΔ : 0 < uniformIncrement g ρ 1)
    (hD : ∀ l, 0 < D l) (hcons : ∀ l, ρ * D l ≤ γ l) :
    ∀ l : L, condNumber g (γ l) (D l) ≤ condNumber g ρ 1 := by
  intro l
  have hDl := hD l
  have hscale_κ : condNumber g (ρ * D l) (D l) = condNumber g ρ 1 := by
    simpa only [mul_comm (D l) ρ, mul_one] using
      condNumber_scale_invariant hg hDl hρ.le zero_le_one (hhom (D l) hDl)
  have hscale_Δ : uniformIncrement g (ρ * D l) (D l) = (D l) ^ p * uniformIncrement g ρ 1 := by
    simpa only [mul_comm (D l) ρ, mul_one] using
      uniformIncrement_scale_homogeneous hg hDl hρ.le zero_le_one (hhom (D l) hDl)
  have hΔ_pos : 0 < uniformIncrement g (ρ * D l) (D l) := by
    rw [hscale_Δ]
    exact mul_pos (Real.rpow_pos_of_pos hDl p) hΔ
  have hmono : uniformIncrement g (ρ * D l) (D l) ≤ uniformIncrement g (γ l) (D l) :=
    uniformIncrement_mono_left hg (mul_nonneg hρ.le hDl.le) (hcons l) hDl.le
  rw [← hscale_κ, condNumber_def, condNumber_def]
  exact div_le_div_of_nonneg_left (hg.nonneg hDl.le) hΔ_pos hmono

/-- Hierarchical tree-error bound with a uniform condition-number cap $\kappa_{\max}$ across all
levels. -/
theorem hierarchical_stability_uniform_condNumber {L : Type*} [Fintype L] {ι κ : L → Type*}
    [∀ l, Fintype (ι l)] [∀ l, Nonempty (ι l)]
    [∀ l, Fintype (κ l)] [∀ l, Nontrivial (κ l)] [∀ l, DecidableEq (κ l)]
    {X : Type*} [PseudoMetricSpace X]
    {g : ℝ → ℝ} {L_g : ℝ≥0} {κMax : ℝ}
    (x : ∀ l, ι l → X) (cHat cStar : ∀ l, ι l → κ l) (θHat θStar : ∀ l, κ l → X)
    (Θ : L → Set X) (δ δApprox : L → ℝ)
    (hg : IsAdmissibleLoss g)
    (hLip : ∀ l, LipschitzOnWith L_g g
      (Set.Icc 0 (effRadius (x l) (cStar l) (θStar l) + protoSep (θStar l))))
    (hη : ∀ l, protoDisp (θHat l) (θStar l) < geomMargin (x l) (cStar l) (θStar l))
    (hΔ : ∀ l, 0 < uniformIncrement g
      (geomMargin (x l) (cStar l) (θStar l) - protoDisp (θHat l) (θStar l))
      (effRadius (x l) (cStar l) (θStar l)))
    (hθStar : ∀ l j, θStar l j ∈ Θ l)
    (hδ : ∀ l, 0 ≤ δ l) (hδapprox : ∀ l, 0 ≤ δApprox l)
    (hgap : ∀ l, clusteringObj (x l) g (cHat l) (θHat l) ≤
      (1 + δ l) * optObj (κ l) (x l) g (Θ l))
    (happrox : ∀ l, clusteringObj (x l) g (cStar l) (θStar l) =
      (1 + δApprox l) * optObj (κ l) (x l) g (Θ l))
    (hκ : ∀ l, condNumber g
      (geomMargin (x l) (cStar l) (θStar l) - protoDisp (θHat l) (θStar l))
      (effRadius (x l) (cStar l) (θStar l)) ≤ κMax) :
    treeError (fun l ↦ hammingDist (cHat l) (cStar l)) ≤
      κMax * (∑ l : L, (δ l + δApprox l)) +
        ∑ l : L, ((L_g : ℝ) * protoDisp (θHat l) (θStar l)) /
          uniformIncrement g
            (geomMargin (x l) (cStar l) (θStar l) - protoDisp (θHat l) (θStar l))
            (effRadius (x l) (cStar l) (θStar l)) := by
  have hbase := hierarchical_stability x cHat cStar θHat θStar Θ δ δApprox hg hLip hη hΔ hθStar
    hδ hδapprox hgap happrox
  refine hbase.trans ?_
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  exact add_le_add_left
    (Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_right (hκ l) (add_nonneg (hδ l) (hδapprox l))) _

end HierarchicalStability

/-! ### Section 5: Dynamic Clustering — Hausdorff Drift and Tracking Stability -/

section DynamicTracking

/-- Permutation-invariant Hausdorff drift
$\eta_t^{\mathrm{drift}} := d_{\mathrm{Hausdorff}}(\theta^*_t, \theta^*_{t-1})$
between benchmark prototype configurations, defined directly via `Metric.hausdorffDist`. -/
noncomputable def hausdorffDrift {κ X : Type*} [PseudoMetricSpace X]
    (θ_t θ_prev : κ → X) : ℝ :=
  Metric.hausdorffDist (Set.range θ_t) (Set.range θ_prev)

/-- Unfolding identity for `hausdorffDrift`. -/
lemma hausdorffDrift_def {κ X : Type*} [PseudoMetricSpace X] (θ_t θ_prev : κ → X) :
    hausdorffDrift θ_t θ_prev = Metric.hausdorffDist (Set.range θ_t) (Set.range θ_prev) := by
  rfl

/-- Nonnegativity of `hausdorffDrift`. -/
theorem hausdorffDrift_nonneg {κ X : Type*} [PseudoMetricSpace X] (θ_t θ_prev : κ → X) :
    0 ≤ hausdorffDrift θ_t θ_prev :=
  Metric.hausdorffDist_nonneg

/-- Symmetry of `hausdorffDrift`. -/
theorem hausdorffDrift_comm {κ X : Type*} [PseudoMetricSpace X] (θ_t θ_prev : κ → X) :
    hausdorffDrift θ_t θ_prev = hausdorffDrift θ_prev θ_t :=
  Metric.hausdorffDist_comm

/-- Reflexivity of `hausdorffDrift`. -/
@[simp]
theorem hausdorffDrift_self {κ X : Type*} [PseudoMetricSpace X] (θ : κ → X) :
    hausdorffDrift θ θ = 0 :=
  Metric.hausdorffDist_self_zero

/-- The Hausdorff drift between two prototype configurations never exceeds their
permutation-matched prototype displacement. -/
theorem hausdorffDrift_le_protoDisp {κ X : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    [PseudoMetricSpace X] (θ₁ θ₂ : κ → X) :
    hausdorffDrift θ₁ θ₂ ≤ protoDisp θ₁ θ₂ := by
  obtain ⟨π, hπ⟩ := exists_perm_protoDisp θ₁ θ₂
  rw [hausdorffDrift_def]
  refine Metric.hausdorffDist_le_of_mem_dist (protoDisp_nonneg θ₁ θ₂) ?_ ?_
  · rintro _ ⟨j, rfl⟩
    refine ⟨θ₂ (π.symm j), Set.mem_range_self _, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hπ (π.symm j)
  · rintro _ ⟨j, rfl⟩
    refine ⟨θ₁ (π j), Set.mem_range_self _, ?_⟩
    rw [dist_comm]
    exact hπ j

/-- Time-$t$ tracking condition number at effective margin $\gamma_t - \eta_t$:
$\kappa_t(\eta_t) := \kappa(g, \gamma_t - \eta_t, D_t) =
g(D_t) / \Delta_g(\gamma_t - \eta_t; D_t)$. -/
noncomputable def trackingCondNumber (g : ℝ → ℝ) (γ η D : ℝ) : ℝ :=
  condNumber g (γ - η) D

/-- Unfolding identity for `trackingCondNumber`. -/
lemma trackingCondNumber_def (g : ℝ → ℝ) (γ η D : ℝ) :
    trackingCondNumber g γ η D = condNumber g (γ - η) D := by
  rfl

/-- Nonnegativity of `trackingCondNumber` for an admissible loss with $\eta \le \gamma$ and
$D \ge 0$. -/
theorem trackingCondNumber_nonneg {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {γ η D : ℝ}
    (hη : η ≤ γ) (hD : 0 ≤ D) : 0 ≤ trackingCondNumber g γ η D :=
  condNumber_nonneg hg (sub_nonneg.mpr hη) hD

/-- Hausdorff-to-permutation matching lemma: whenever the Hausdorff drift between $\theta_t$ and
$\theta_{\mathrm{prev}}$ is strictly less than half the prototype separation $\Delta_0(\theta_t)/2$,
nearest-neighbor matching induces a bijection of labels and hence
$\eta(\theta_t, \theta_{\mathrm{prev}}) \le d_{\mathrm{Hausdorff}}(\theta_t,
\theta_{\mathrm{prev}})$. -/
theorem protoDisp_le_hausdorffDrift_of_lt_half_sep {κ X : Type*} [Fintype κ] [Nontrivial κ]
    [DecidableEq κ] [PseudoMetricSpace X] {θ_t θ_prev : κ → X}
    (h : hausdorffDrift θ_t θ_prev < protoSep θ_t / 2) :
    protoDisp θ_t θ_prev ≤ hausdorffDrift θ_t θ_prev := by
  have hfin : Metric.hausdorffEDist (Set.range θ_t) (Set.range θ_prev) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Set.range_nonempty θ_t) (Set.range_nonempty θ_prev)
      (Set.finite_range θ_t).isBounded (Set.finite_range θ_prev).isBounded
  have hex : ∀ j : κ, ∃ l : κ, dist (θ_t j) (θ_prev l) ≤ hausdorffDrift θ_t θ_prev := by
    intro j
    obtain ⟨y, ⟨l, rfl⟩, hdist⟩ := (Set.finite_range θ_prev).isCompact.exists_infDist_eq_dist
      (Set.range_nonempty θ_prev) (θ_t j)
    refine ⟨l, ?_⟩
    rw [← hdist, hausdorffDrift_def]
    exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self j) hfin
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    by_contra hne
    have hsep : protoSep θ_t ≤ dist (θ_t j₁) (θ_t j₂) := protoSep_le θ_t hne
    have htri : dist (θ_t j₁) (θ_t j₂) ≤
        dist (θ_t j₁) (θ_prev (f j₁)) + dist (θ_prev (f j₁)) (θ_t j₂) :=
      dist_triangle _ _ _
    have h1 : dist (θ_t j₁) (θ_prev (f j₂)) ≤ hausdorffDrift θ_t θ_prev := by
      simpa [heq] using hf j₁
    rw [heq, dist_comm (θ_prev (f j₂)) (θ_t j₂)] at htri
    linarith [hf j₂]
  let σ : Equiv.Perm κ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  exact protoDisp_le_of_perm θ_t θ_prev σ fun j ↦ hf j

/-- Below half the prototype separation, permutation-matched prototype displacement coincides
exactly with the Hausdorff drift. -/
theorem protoDisp_eq_hausdorffDrift_of_lt_half_sep {κ X : Type*} [Fintype κ] [Nontrivial κ]
    [DecidableEq κ] [PseudoMetricSpace X] {θ_t θ_prev : κ → X}
    (h : hausdorffDrift θ_t θ_prev < protoSep θ_t / 2) :
    protoDisp θ_t θ_prev = hausdorffDrift θ_t θ_prev :=
  le_antisymm (protoDisp_le_hausdorffDrift_of_lt_half_sep h)
    (hausdorffDrift_le_protoDisp θ_t θ_prev)

variable {ι κ X : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nontrivial κ] [DecidableEq κ]
  [PseudoMetricSpace X]

/-- Dynamic tracking stability under an additive displacement decomposition
$\eta(\hat{\theta}_t, \theta_t^*) \le \eta_t^{\mathrm{alg}} + \eta_t^{\mathrm{drift}}$ with
exact constant $1$. -/
theorem tracking_stability_of_decomp {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar_t : κ → X} {δ_t ηAlg ηDrift : ℝ}
    (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar_t + protoSep θStar_t)))
    (hdecomp : protoDisp θHat θStar_t ≤ ηAlg + ηDrift)
    (hη : ηAlg + ηDrift < geomMargin x cStar θStar_t)
    (hΔ : 0 < uniformIncrement g (geomMargin x cStar θStar_t - (ηAlg + ηDrift))
      (effRadius x cStar θStar_t))
    (hθStar : ∀ j : κ, θStar_t j ∈ Θ) (hδ : 0 ≤ δ_t)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ_t) * optObj κ x g Θ) :
    hammingDist cHat cStar ≤
      trackingCondNumber g (geomMargin x cStar θStar_t) (ηAlg + ηDrift)
          (effRadius x cStar θStar_t) * δ_t +
        ((L_g : ℝ) * (ηAlg + ηDrift)) /
          uniformIncrement g (geomMargin x cStar θStar_t - (ηAlg + ηDrift))
            (effRadius x cStar θStar_t) := by
  set γ := geomMargin x cStar θStar_t
  set D := effRadius x cStar θStar_t
  set η := protoDisp θHat θStar_t
  set ηTot := ηAlg + ηDrift
  set ΔTot := uniformIncrement g (γ - ηTot) D
  set Δ := uniformIncrement g (γ - η) D
  have hη_lt : η < γ := hdecomp.trans_lt hη
  have hΔ_le : ΔTot ≤ Δ :=
    uniformIncrement_mono_left hg (sub_nonneg.mpr hη.le) (by linarith)
      (effRadius_nonneg x cStar θStar_t)
  have hΔ_pos : 0 < Δ := hΔ.trans_le hΔ_le
  have hbase := global_stability_delta (cHat := cHat) hg hLip hη_lt hΔ_pos hθStar hgap
  have hopt_le := optObj_div_card_le_effRadius x hg cStar hθStar
  have hopt_nn : 0 ≤ optObj κ x g Θ / (Fintype.card ι : ℝ) :=
    div_nonneg (optObj_nonneg x hg cStar hθStar) (Nat.cast_nonneg _)
  have hterm1 : (optObj κ x g Θ / ((Fintype.card ι : ℝ) * Δ)) * δ_t ≤
      trackingCondNumber g γ ηTot D * δ_t := by
    rw [← div_div, trackingCondNumber_def, condNumber_def]
    have hdiv : (optObj κ x g Θ / (Fintype.card ι : ℝ)) / Δ ≤ g D / ΔTot :=
      (div_le_div_of_nonneg_right hopt_le hΔ_pos.le).trans
        (div_le_div_of_nonneg_left (hg.nonneg (effRadius_nonneg x cStar θStar_t)) hΔ hΔ_le)
    exact mul_le_mul_of_nonneg_right hdiv hδ
  have hterm2 : ((L_g : ℝ) * η) / Δ ≤ ((L_g : ℝ) * ηTot) / ΔTot :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdecomp L_g.coe_nonneg) hΔ_pos.le).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg L_g.coe_nonneg ((protoDisp_nonneg θHat θStar_t).trans hdecomp)) hΔ hΔ_le)
  exact hbase.trans (add_le_add hterm1 hterm2)

/-- Dynamic tracking stability in terms of algorithmic warm-start displacement relative to the
previous anchors $\theta^*_{t-1}$ and the Hausdorff drift
$d_{\mathrm{Hausdorff}}(\theta^*_t, \theta^*_{t-1})$, with exact constant $1$ and without
requiring a separate half-separation hypothesis. -/
theorem tracking_stability {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar_t θStar_prev : κ → X} {δ_t : ℝ}
    (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar_t + protoSep θStar_t)))
    (hη : protoDisp θHat θStar_prev + hausdorffDrift θStar_t θStar_prev <
      geomMargin x cStar θStar_t)
    (hΔ : 0 < uniformIncrement g
      (geomMargin x cStar θStar_t -
        (protoDisp θHat θStar_prev + hausdorffDrift θStar_t θStar_prev))
      (effRadius x cStar θStar_t))
    (hθStar : ∀ j : κ, θStar_t j ∈ Θ) (hδ : 0 ≤ δ_t)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ_t) * optObj κ x g Θ) :
    hammingDist cHat cStar ≤
      trackingCondNumber g (geomMargin x cStar θStar_t)
          (protoDisp θHat θStar_prev + hausdorffDrift θStar_t θStar_prev)
          (effRadius x cStar θStar_t) * δ_t +
        ((L_g : ℝ) * (protoDisp θHat θStar_prev + hausdorffDrift θStar_t θStar_prev)) /
          uniformIncrement g
            (geomMargin x cStar θStar_t -
              (protoDisp θHat θStar_prev + hausdorffDrift θStar_t θStar_prev))
            (effRadius x cStar θStar_t) := by
  set γ := geomMargin x cStar θStar_t
  set D := effRadius x cStar θStar_t
  set ηAlg := protoDisp θHat θStar_prev
  set ηDrift := hausdorffDrift θStar_t θStar_prev
  set ηTot := ηAlg + ηDrift
  by_cases hhalf : ηDrift < protoSep θStar_t / 2
  · have hmatch : protoDisp θStar_prev θStar_t ≤ ηDrift := by
      rw [protoDisp_comm]
      exact protoDisp_le_hausdorffDrift_of_lt_half_sep hhalf
    have hdecomp : protoDisp θHat θStar_t ≤ ηAlg + ηDrift :=
      (protoDisp_triangle θHat θStar_prev θStar_t).trans (add_le_add le_rfl hmatch)
    exact tracking_stability_of_decomp (cHat := cHat) hg hLip hdecomp hη hΔ hθStar hδ hgap
  · push Not at hhalf
    have hD_nn : 0 ≤ D := effRadius_nonneg x cStar θStar_t
    have hηAlg_nn : 0 ≤ ηAlg := protoDisp_nonneg θHat θStar_prev
    have hηDrift_nn : 0 ≤ ηDrift := hausdorffDrift_nonneg θStar_t θStar_prev
    have hγ_le_sep : γ ≤ protoSep θStar_t := by
      rw [show γ = protoSep θStar_t - 2 * D from geomMargin_def x cStar θStar_t]
      linarith
    have hsub_le_ηTot : γ - ηTot ≤ ηTot := by linarith
    have hsub_nn : 0 ≤ γ - ηTot := sub_nonneg.mpr hη.le
    have hmem : γ - ηTot ∈ Set.Icc 0 (D + protoSep θStar_t) :=
      ⟨hsub_nn, by linarith⟩
    have hmem0 : (0 : ℝ) ∈ Set.Icc 0 (D + protoSep θStar_t) :=
      ⟨le_rfl, by linarith [protoSep_nonneg θStar_t]⟩
    have hlip := hLip.dist_le_mul (γ - ηTot) hmem 0 hmem0
    rw [Real.dist_eq, Real.dist_eq, hg.map_zero, sub_zero, sub_zero,
      abs_of_nonneg hsub_nn] at hlip
    have hg_le : g (γ - ηTot) ≤ (L_g : ℝ) * (γ - ηTot) := (le_abs_self _).trans hlip
    have hΔ_le : uniformIncrement g (γ - ηTot) D ≤ (L_g : ℝ) * ηTot :=
      (uniformIncrement_le_apply hg hsub_nn hD_nn).trans
        (hg_le.trans (mul_le_mul_of_nonneg_left hsub_le_ηTot L_g.coe_nonneg))
    have hone_le : 1 ≤ ((L_g : ℝ) * ηTot) / uniformIncrement g (γ - ηTot) D :=
      (one_le_div hΔ).mpr hΔ_le
    have hκ_nn : 0 ≤ trackingCondNumber g γ ηTot D * δ_t :=
      mul_nonneg (trackingCondNumber_nonneg hg hη.le hD_nn) hδ
    exact (hammingDist_le_one cHat cStar).trans (by linarith)

end DynamicTracking

/-! ### Section 6: Non-Degenerate Intended-Domain Witness -/

section NonVacuity

private lemma dist_euclid2 (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![c, d]) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Non-degenerate intended-domain witness in $\mathbb{R}^2$ ($n = 4$, $k = 2$): four distinct
non-collinear points jointly satisfy all hypotheses of `heterogeneous_condNumber_stability` (with
strictly distinct positive weights $w_i \in \{2, 3\}$) and `tracking_stability` (with positive
Hausdorff drift and positive algorithmic warm-start displacement), achieving strictly nontrivial
stability bounds $< 1$ in both regimes. -/
theorem exists_nondegenerate_heterogeneous_and_tracking :
    ∃ (x : Fin 4 → EuclideanSpace ℝ (Fin 2)) (cStar cHat : Fin 4 → Fin 2)
      (θStar θHat θPrev : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (w : Fin 4 → ℝ) (g₀ : ℝ → ℝ) (LBar L_g : ℝ≥0)
      (Θ : Set (EuclideanSpace ℝ (Fin 2))) (δHet δApprox δTrack : ℝ),
      Function.Injective x ∧
      (∀ t : ℝ, x 2 - x 0 ≠ t • (x 1 - x 0)) ∧
      (∀ i : Fin 4, 0 < w i) ∧
      w 0 ≠ w 1 ∧
      0 < effRadius x cStar θStar ∧
      0 < geomMargin x cStar θStar ∧
      0 < protoDisp θHat θStar ∧
      protoDisp θHat θStar < geomMargin x cStar θStar ∧
      0 < hausdorffDrift θStar θPrev ∧
      0 < protoDisp θHat θPrev ∧
      protoDisp θHat θPrev + hausdorffDrift θStar θPrev < geomMargin x cStar θStar ∧
      0 < δHet ∧ 0 < δApprox ∧ 0 < δTrack ∧
      0 < hammingDist cHat cStar ∧
      IsAdmissibleLoss g₀ ∧
      (∀ i : Fin 4, IsAdmissibleLoss (fun r ↦ w i * g₀ r)) ∧
      (∀ i : Fin 4, LipschitzOnWith LBar (fun r ↦ w i * g₀ r)
        (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar))) ∧
      LipschitzOnWith L_g g₀ (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)) ∧
      0 < lowerEnvelopeIncrement (fun i r ↦ w i * g₀ r)
        (geomMargin x cStar θStar - protoDisp θHat θStar) (effRadius x cStar θStar) ∧
      0 < uniformIncrement g₀
        (geomMargin x cStar θStar - (protoDisp θHat θPrev + hausdorffDrift θStar θPrev))
        (effRadius x cStar θStar) ∧
      (∀ j : Fin 2, θStar j ∈ Θ) ∧
      heteroClusteringObj x (fun i r ↦ w i * g₀ r) cHat θHat ≤
        (1 + δHet) * heteroOptObj (Fin 2) x (fun i r ↦ w i * g₀ r) Θ ∧
      heteroClusteringObj x (fun i r ↦ w i * g₀ r) cStar θStar =
        (1 + δApprox) * heteroOptObj (Fin 2) x (fun i r ↦ w i * g₀ r) Θ ∧
      clusteringObj x g₀ cHat θHat ≤ (1 + δTrack) * optObj (Fin 2) x g₀ Θ ∧
      heteroCondNumber (fun i r ↦ w i * g₀ r)
          (geomMargin x cStar θStar - protoDisp θHat θStar) (effRadius x cStar θStar) *
          (δHet + δApprox) +
        ((LBar : ℝ) * protoDisp θHat θStar) /
          lowerEnvelopeIncrement (fun i r ↦ w i * g₀ r)
            (geomMargin x cStar θStar - protoDisp θHat θStar) (effRadius x cStar θStar) < 1 ∧
      trackingCondNumber g₀ (geomMargin x cStar θStar)
          (protoDisp θHat θPrev + hausdorffDrift θStar θPrev) (effRadius x cStar θStar) *
          δTrack +
        ((L_g : ℝ) * (protoDisp θHat θPrev + hausdorffDrift θStar θPrev)) /
          uniformIncrement g₀
            (geomMargin x cStar θStar - (protoDisp θHat θPrev + hausdorffDrift θStar θPrev))
            (effRadius x cStar θStar) < 1 := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![20, 1]
  let p3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![20, -1]
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![p0, p1, p2, p3]
  let cStar : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let cHat : Fin 4 → Fin 2 := ![1, 0, 1, 1]
  let θStar : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![20, 0]]
  let θHat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![20, 0]]
  let θPrev : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![20, 0]]
  let w : Fin 4 → ℝ := ![2, 3, 2, 3]
  let g₀ : ℝ → ℝ := id
  let g : Fin 4 → ℝ → ℝ := fun i r ↦ w i * g₀ r
  refine ⟨x, cStar, cHat, θStar, θHat, θPrev, w, g₀, 3, 1, Set.univ,
    45 / 8, 1 / 4, 21 / 4, ?_⟩
  have hg₀ : IsAdmissibleLoss g₀ :=
    (isAdmissibleLoss_iff g₀).mpr ⟨fun _ hr ↦ hr, rfl, monotoneOn_id, continuousOn_id⟩
  have hw_pos : ∀ i : Fin 4, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_ne : w 0 ≠ w 1 := by norm_num [w]
  have hg : ∀ i : Fin 4, IsAdmissibleLoss (g i) := isAdmissibleLoss_weighted hw_pos hg₀
  have hLip₀ : LipschitzOnWith 1 g₀ (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)) :=
    LipschitzWith.id.lipschitzOnWith
  have hLip : ∀ i : Fin 4,
      LipschitzOnWith 3 (g i) (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)) := by
    intro i
    have hle : w i ≤ 3 := by fin_cases i <;> norm_num [w]
    have hnn : 0 ≤ w i := (hw_pos i).le
    refine LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ ?_
    simp only [g, g₀, id_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hnn, NNReal.coe_ofNat]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hinc₀ : ∀ γ D : ℝ, 0 ≤ γ → 0 ≤ D → uniformIncrement g₀ γ D = γ := by
    intro γ D hγ hD
    refine le_antisymm ?_ (le_uniformIncrement hD fun r _ ↦ by simp [g₀])
    simpa [g₀] using uniformIncrement_le hg₀ hγ le_rfl hD
  have hinj : Function.Injective x := by
    intro i j hij
    have hsq : (x i 0 - x j 0) ^ 2 + (x i 1 - x j 1) ^ 2 = 0 := by rw [hij]; ring
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [x, p0, p1, p2, p3] at hsq
  have hnoncol : ∀ t : ℝ, x 2 - x 0 ≠ t • (x 1 - x 0) := by
    intro t ht
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht
    simp [x, p0, p1, p2] at h0
  have hd_star : ∀ i : Fin 4, dist (x i) (θStar (cStar i)) = 1 := by
    intro i
    fin_cases i <;> simp [x, cStar, θStar, p0, p1, p2, p3, dist_euclid2]
  have hDeff : effRadius x cStar θStar = 1 :=
    le_antisymm ((effRadius_le_iff _ _ _ _).mpr fun i ↦ (hd_star i).le)
      (by simpa [hd_star 0] using dist_le_effRadius x cStar θStar 0)
  have hsep : protoSep θStar = 20 := by
    refine le_antisymm ?_ ((le_protoSep_iff _ _).mpr fun j l hne ↦ ?_)
    · have hle := protoSep_le θStar (show (0 : Fin 2) ≠ 1 by decide)
      have hd : dist (θStar 0) (θStar 1) = 20 := by simp [θStar, dist_euclid2]
      linarith
    · fin_cases j <;> fin_cases l
      · exact absurd rfl hne
      · simp [θStar, dist_euclid2]
      · simp [θStar, dist_euclid2]
      · exact absurd rfl hne
  have hγ : geomMargin x cStar θStar = 18 := by rw [geomMargin_def, hsep, hDeff]; norm_num
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hη : protoDisp θHat θStar = 1 := by
    refine le_antisymm (protoDisp_le_of_perm θHat θStar 1 fun j ↦ by
      fin_cases j <;> simp [θHat, θStar, dist_euclid2]) ?_
    obtain ⟨π, hπ⟩ := exists_perm_protoDisp θHat θStar
    have hd := hπ 0
    rcases hfin2 (π 0) with h0 | h0 <;> rw [h0] at hd
    · have heq : dist (θHat 0) (θStar 0) = 1 := by simp [θHat, θStar, dist_euclid2]
      linarith
    · have hge : (20 : ℝ) ≤ dist (θHat 1) (θStar 0) := by
        simp [θHat, θStar, dist_euclid2]
      linarith
  have hηPrev : protoDisp θHat θPrev = 2 := by
    refine le_antisymm (protoDisp_le_of_perm θHat θPrev 1 fun j ↦ by
      fin_cases j <;> simp [θHat, θPrev, dist_euclid2]; norm_num) ?_
    obtain ⟨π, hπ⟩ := exists_perm_protoDisp θHat θPrev
    have hd := hπ 0
    rcases hfin2 (π 0) with h0 | h0 <;> rw [h0] at hd
    · have heq : dist (θHat 0) (θPrev 0) = 2 := by
        simp [θHat, θPrev, dist_euclid2]; norm_num
      linarith
    · have hge : (20 : ℝ) ≤ dist (θHat 1) (θPrev 0) := by
        simp only [θHat, θPrev, Matrix.cons_val_one, Matrix.cons_val_zero, dist_euclid2]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      linarith
  have hdrift : hausdorffDrift θStar θPrev = 1 := by
    have hdisp : protoDisp θStar θPrev ≤ 1 :=
      protoDisp_le_of_perm θStar θPrev 1 fun j ↦ by
        fin_cases j <;> simp [θStar, θPrev, dist_euclid2]
    refine le_antisymm ((hausdorffDrift_le_protoDisp θStar θPrev).trans hdisp) ?_
    have hfin : Metric.hausdorffEDist (Set.range θStar) (Set.range θPrev) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (Set.range_nonempty θStar) (Set.range_nonempty θPrev)
        (Set.finite_range θStar).isBounded (Set.finite_range θPrev).isBounded
    have hinf_le : Metric.infDist (θStar 0) (Set.range θPrev) ≤ hausdorffDrift θStar θPrev := by
      rw [hausdorffDrift_def]
      exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self 0) hfin
    obtain ⟨y, ⟨l, rfl⟩, hyd⟩ := (Set.finite_range θPrev).isCompact.exists_infDist_eq_dist
      (Set.range_nonempty θPrev) (θStar 0)
    have hge : 1 ≤ dist (θStar 0) (θPrev l) := by
      fin_cases l
      · simp [θStar, θPrev, dist_euclid2]
      · simp [θStar, θPrev, dist_euclid2]
    linarith
  have hsum_lower : ∀ (c : Fin 4 → Fin 2) (θ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (4 : ℝ) ≤ clusteringObj x g₀ c θ := by
    intro c θ
    rw [clusteringObj_eq_sum, Fin.sum_univ_four]
    simp only [g₀, id_eq]
    have htri : ∀ i j : Fin 4, c i = c j →
        dist (x i) (x j) ≤ dist (x i) (θ (c i)) + dist (x j) (θ (c j)) := fun i j hij ↦ by
      rw [← hij, dist_comm (x j) (θ (c i))]; exact dist_triangle _ _ _
    have hd01 : dist (x 0) (x 1) = 2 := by simp [x, p0, p1, dist_euclid2]; norm_num
    have hd23 : dist (x 2) (x 3) = 2 := by simp [x, p2, p3, dist_euclid2]; norm_num
    have hd02 : dist (x 0) (x 2) = 20 := by simp [x, p0, p2, dist_euclid2]
    have hd12 : (20 : ℝ) ≤ dist (x 1) (x 2) := by
      simp only [x, p1, p2, Matrix.cons_val_one, Matrix.cons_val, dist_euclid2]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have hd03 : (20 : ℝ) ≤ dist (x 0) (x 3) := by
      simp only [x, p0, p3, Matrix.cons_val_zero, Matrix.cons_val, dist_euclid2]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have hnn : ∀ i : Fin 4, 0 ≤ dist (x i) (θ (c i)) := fun _ ↦ dist_nonneg
    by_cases h01 : c 0 = c 1
    · by_cases h23 : c 2 = c 3
      · linarith [htri 0 1 h01, htri 2 3 h23]
      · have hor : c 0 = c 2 ∨ c 0 = c 3 := by
          rcases hfin2 (c 0) with h | h <;> rcases hfin2 (c 2) with h' | h' <;>
            rcases hfin2 (c 3) with h'' | h'' <;> simp_all
        rcases hor with heq | heq
        · linarith [htri 0 2 heq, hnn 1, hnn 3]
        · linarith [htri 0 3 heq, hnn 1, hnn 2]
    · have hor : c 0 = c 2 ∨ c 1 = c 2 := by
        rcases hfin2 (c 0) with h | h <;> rcases hfin2 (c 1) with h' | h' <;>
          rcases hfin2 (c 2) with h'' | h'' <;> simp_all
      rcases hor with heq | heq
      · linarith [htri 0 2 heq, hnn 1, hnn 3]
      · linarith [htri 1 2 heq, hnn 0, hnn 3]
  have hobj₀_star : clusteringObj x g₀ cStar θStar = 4 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_four]; simp only [g₀, id_eq, hd_star]; norm_num
  have hopt₀ : optObj (Fin 2) x g₀ Set.univ = 4 := by
    refine le_antisymm ((optObj_le x hg₀ cStar fun _ ↦ Set.mem_univ _).trans_eq hobj₀_star) ?_
    rw [optObj_def]
    refine le_csInf ⟨4, cStar, θStar, fun _ ↦ Set.mem_univ _, hobj₀_star.symm⟩ ?_
    rintro _ ⟨c, θ, _, rfl⟩
    exact hsum_lower c θ
  have hhet_star : heteroClusteringObj x g cStar θStar = 10 := by
    rw [heteroClusteringObj_def, Fin.sum_univ_four]
    simp only [g, g₀, id_eq, hd_star, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhet_opt : heteroOptObj (Fin 2) x g Set.univ = 8 := by
    let θOpt : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![20, -1]]
    have hopt_val : heteroClusteringObj x g cStar θOpt = 8 := by
      rw [heteroClusteringObj_def, Fin.sum_univ_four]
      simp only [g, g₀, id_eq, w, x, cStar, θOpt, p0, p1, p2, p3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, dist_euclid2]
      norm_num [hsqrt4]
    refine le_antisymm
      ((heteroOptObj_le x hg cStar (θ := θOpt) fun _ ↦ Set.mem_univ _).trans_eq hopt_val) ?_
    rw [heteroOptObj_def]
    refine le_csInf ⟨8, cStar, θOpt, fun _ ↦ Set.mem_univ _, hopt_val.symm⟩ ?_
    rintro _ ⟨c, θ, _, rfl⟩
    have hge2 : ∀ i : Fin 4, (2 : ℝ) ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
    have hcomp : 2 * clusteringObj x g₀ c θ ≤ heteroClusteringObj x g c θ := by
      rw [clusteringObj_eq_sum, heteroClusteringObj_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hge2 i) dist_nonneg
    linarith [hsum_lower c θ]
  have hd_hat0 : dist (x 0) (θHat 1) ≤ 21 := by
    simp only [x, p0, θHat, Matrix.cons_val_zero, Matrix.cons_val_one, dist_euclid2]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hd_hat1 : dist (x 1) (θHat 0) = 2 := by
    simp [x, p1, θHat, dist_euclid2]; norm_num [hsqrt4]
  have hd_hat2 : dist (x 2) (θHat 1) = 1 := by simp [x, p2, θHat, dist_euclid2]
  have hd_hat3 : dist (x 3) (θHat 1) = 1 := by simp [x, p3, θHat, dist_euclid2]
  have hobj₀_hat : clusteringObj x g₀ cHat θHat ≤ 25 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_four]
    simp only [g₀, id_eq, cHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hhet_hat : heteroClusteringObj x g cHat θHat ≤ 53 := by
    rw [heteroClusteringObj_def, Fin.sum_univ_four]
    simp only [g, g₀, id_eq, w, cHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hham_pos : 0 < hammingDist cHat cStar := by
    by_contra hle
    push Not at hle
    obtain ⟨π, hπ⟩ := (hammingDist_eq_zero_iff cHat cStar).mp
      (le_antisymm hle (hammingDist_nonneg cHat cStar))
    have h0eq : cHat 0 = π (cStar 0) := congrFun hπ 0
    have h1eq : cHat 1 = π (cStar 1) := congrFun hπ 1
    simp only [cHat, cStar, Matrix.cons_val_zero, Matrix.cons_val_one] at h0eq h1eq
    exact absurd (h0eq.trans h1eq.symm) (by decide)
  have hinf_w : Finset.univ.inf' Finset.univ_nonempty w = 2 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [w])
    exact (Finset.inf'_le w (Finset.mem_univ (0 : Fin 4))).trans_eq (by norm_num [w])
  have hsup_w : Finset.univ.sup' Finset.univ_nonempty w = 3 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [w]) ?_
    exact (by norm_num [w] : (3 : ℝ) = w 1).trans_le
      (Finset.le_sup' w (Finset.mem_univ (1 : Fin 4)))
  have hΔ_het : lowerEnvelopeIncrement g
      (geomMargin x cStar θStar - protoDisp θHat θStar) (effRadius x cStar θStar) = 34 := by
    rw [hγ, hη, hDeff, lowerEnvelopeIncrement_weighted hw_pos hg₀ (by norm_num) (by norm_num),
      hinf_w, hinc₀ (18 - 1) 1 (by norm_num) (by norm_num)]
    norm_num
  have hG_het : upperEnvelopeScale g (effRadius x cStar θStar) = 3 := by
    rw [hDeff, upperEnvelopeScale_weighted hg₀ (by norm_num), hsup_w]
    simp [g₀]
  have hΔ_track : uniformIncrement g₀
      (geomMargin x cStar θStar - (protoDisp θHat θPrev + hausdorffDrift θStar θPrev))
      (effRadius x cStar θStar) = 15 := by
    rw [hγ, hηPrev, hdrift, hDeff, hinc₀ (18 - (2 + 1)) 1 (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hinj, hnoncol, hw_pos, hw_ne, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by norm_num, by norm_num, by norm_num, hham_pos,
    hg₀, hg, hLip, hLip₀, by linarith, by linarith, fun _ ↦ Set.mem_univ _,
    by rw [hhet_opt]; linarith, by rw [hhet_star, hhet_opt]; norm_num,
    by rw [hopt₀]; linarith, ?_, ?_⟩
  · rw [heteroCondNumber_def, hG_het, hΔ_het, hη]
    norm_num
  · rw [trackingCondNumber_def, condNumber_def, hΔ_track, hDeff, hηPrev, hdrift]
    simp only [g₀, id_eq, NNReal.coe_one]
    norm_num

end NonVacuity

end Papers.arxiv_2604_07744
