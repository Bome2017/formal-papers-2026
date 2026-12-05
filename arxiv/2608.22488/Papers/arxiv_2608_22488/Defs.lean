module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Fast Metric Decompositions in High Dimension

Core mathematical definitions and real-RAM step-counted computation primitives for the Lean 4
formalization of *Fast Metric Decompositions in High Dimension* (`arXiv:2608.22488`) by
Robert Krauthgamer, Asaf Petruschka, and Nir Petruschka.

## Main definitions

- `Timed`: step-counted real-RAM computation pairing an output value with its operation count.
- `LInfty`, `L2`, `L1`, `HammingCube`: canonical Mathlib carriers for $\ell_\infty^d$, $\ell_2^d$,
  $\ell_1^d$, and Hamming space $\{0, 1\}^m$.
- `MetricPartition`, `IsSeparatingDecomp`, `IsPaddedDecomp`, `IsLasVegasSepDecomp`: probabilistic
  and Las Vegas metric decompositions (Section 1, `main.tex:307-324`, `511-516`).
- `IsNeighborhoodCover`, `RealInterval`, `AxisRect`, `AxisRect.boundaryDist`: sparse neighborhood
  covers, axis-aligned rectangles, and continuous boundary distances (Section 2,
  `main.tex:589-608`, `954-957`).
- `sepLeft`, `sepMid`, `sepRight`, `IsSeparator`: axis-aligned hyperplane separators
  (Section 2.2, `main.tex:693-705`).
- `DetANN`, `DetANN.IsApprox`: deterministic approximate nearest-neighbor search data structures
  (Section 3.1, `main.tex:1228-1229`).

## Main results

- `padded_implies_separating`: every $(\beta, \delta, \Delta)$-padded decomposition is a
  $(\max\{\beta, \delta^{-1}\}, \Delta)$-separating decomposition (`main.tex:329-333`).
- `AxisRect.dist_le_width`, `AxisRect.toSet_inter`, `AxisRect.toSet_ball`, `AxisRect.width_ball`:
  basic geometry of axis-aligned rectangles (`main.tex:603-608`).
- `AxisRect.boundaryDist_eq_infDist`, `AxisRect.abs_boundaryDist_sub_le`: exact boundary-distance
  identity (Equation (1), `main.tex:954-957`) and $1$-Lipschitzness (`main.tex:983`).
-/

public section

namespace Papers.arxiv_2608_22488

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Step-counted real-RAM computation -/

/-- A step-counted computation in the real-RAM model pairing an output value with the number of
elementary real-RAM operations performed. -/
@[ext]
structure Timed (α : Type*) where
  /-- The computed output value. -/
  val : α
  /-- The number of elementary real-RAM operations performed. -/
  steps : ℕ

namespace Timed

/-- Return a value with zero additional steps. -/
@[expose] def pure {α : Type*} (a : α) : Timed α := ⟨a, 0⟩

/-- Return a value charging `c` elementary operations. -/
@[expose] def tick {α : Type*} (c : ℕ) (a : α) : Timed α := ⟨a, c⟩

/-- Sequentially compose two step-counted computations, summing their step counts. -/
@[expose] def bind {α β : Type*} (x : Timed α) (f : α → Timed β) : Timed β :=
  let y := f x.val
  ⟨y.val, x.steps + y.steps⟩

/-- Map a pure post-processing function with `c` additional operations. -/
@[expose] def map {α β : Type*} (c : ℕ) (f : α → β) (x : Timed α) : Timed β :=
  ⟨f x.val, x.steps + c⟩

@[simp] theorem pure_val {α : Type*} (a : α) : (pure a).val = a := rfl
@[simp] theorem pure_steps {α : Type*} (a : α) : (pure a).steps = 0 := rfl
@[simp] theorem tick_val {α : Type*} (c : ℕ) (a : α) : (tick c a).val = a := rfl
@[simp] theorem tick_steps {α : Type*} (c : ℕ) (a : α) : (tick c a).steps = c := rfl
@[simp] theorem bind_val {α β : Type*} (x : Timed α) (f : α → Timed β) :
    (bind x f).val = (f x.val).val := rfl
@[simp] theorem bind_steps {α β : Type*} (x : Timed α) (f : α → Timed β) :
    (bind x f).steps = x.steps + (f x.val).steps := rfl
@[simp] theorem map_val {α β : Type*} (c : ℕ) (f : α → β) (x : Timed α) :
    (map c f x).val = f x.val := rfl
@[simp] theorem map_steps {α β : Type*} (c : ℕ) (f : α → β) (x : Timed α) :
    (map c f x).steps = x.steps + c := rfl

end Timed

/-! ### Canonical normed spaces and Hamming space -/

/-- The $d$-dimensional real $\ell_\infty$ space $\ell_\infty^d$. -/
abbrev LInfty (d : ℕ) : Type := PiLp ⊤ (fun _ : Fin d => ℝ)

/-- The $d$-dimensional real Euclidean space $\ell_2^d$. -/
abbrev L2 (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The $d$-dimensional real $\ell_1$ space $\ell_1^d$. -/
abbrev L1 (d : ℕ) : Type := PiLp 1 (fun _ : Fin d => ℝ)

/-- The $m$-dimensional binary Hamming space $(\{0, 1\}^m, d_{\mathcal{H}})$. -/
abbrev HammingCube (m : ℕ) : Type := Hamming (fun _ : Fin m => Bool)

/-- Coordinatewise absolute difference is bounded by the $\ell_\infty$ distance. -/
theorem abs_sub_le_dist_linfty {d : ℕ} (x y : LInfty d) (i : Fin d) :
    |x i - y i| ≤ dist x y := by
  rw [PiLp.dist_eq_iSup]
  have hbdd : BddAbove (Set.range (fun j : Fin d => dist (x j) (y j))) :=
    (Set.finite_range _).bddAbove
  simpa [Real.dist_eq] using le_ciSup hbdd i

/-- An $\ell_\infty$ distance bound is equivalent to coordinatewise bounds (for $r \ge 0$). -/
theorem dist_linfty_le_iff {d : ℕ} {x y : LInfty d} {r : ℝ} (hr : 0 ≤ r) :
    dist x y ≤ r ↔ ∀ i : Fin d, |x i - y i| ≤ r := by
  constructor
  · intro h i
    exact (abs_sub_le_dist_linfty x y i).trans h
  · intro h
    rw [PiLp.dist_eq_iSup]
    refine Real.iSup_le (fun i => ?_) hr
    simpa [Real.dist_eq] using h i

/-- For $d \ge 1$, the $\ell_\infty$ distance is attained at some coordinate. -/
theorem exists_coord_dist_linfty_eq {d : ℕ} (hd : 0 < d) (x y : LInfty d) :
    ∃ i : Fin d, |x i - y i| = dist x y := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin d => |x i - y i|)
  refine ⟨i, le_antisymm (abs_sub_le_dist_linfty x y i) ?_⟩
  rw [dist_linfty_le_iff (abs_nonneg _)]
  intro j
  rw [← hi]
  exact Finset.le_sup' (fun k : Fin d => |x k - y k|) (Finset.mem_univ j)

/-- Explicit sum formula for the $\ell_1$ distance. -/
theorem dist_l1_eq_sum {d : ℕ} (x y : L1 d) :
    dist x y = ∑ i : Fin d, |x i - y i| := by
  rw [PiLp.dist_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.dist_eq]

/-- Explicit squared-sum formula for the $\ell_2$ distance. -/
theorem dist_l2_sq_eq_sum {d : ℕ} (x y : L2 d) :
    dist x y ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  have hnn : 0 ≤ ∑ i : Fin d, dist (x i) (y i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [Real.sq_sqrt hnn]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Real.dist_eq, sq_abs]

/-- Explicit formula for the metric distance on `HammingCube m`. -/
theorem dist_hamming_eq {m : ℕ} (x y : HammingCube m) :
    dist x y = (hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) : ℝ) := rfl

/-! ### Metric partitions and probabilistic decompositions (Section 1) -/

/-- A partition of a set `X` represented canonically by its equivalence relation on `X`. -/
@[ext]
structure MetricPartition (X : Type*) where
  /-- The underlying equivalence relation whose equivalence classes are the clusters. -/
  toSetoid : Setoid X

namespace MetricPartition

/-- Two points belong to the same cluster of `P`. -/
def sameCluster {X : Type*} (P : MetricPartition X) (x y : X) : Prop :=
  P.toSetoid x y

/-- The cluster $\mathcal{P}(x)$ containing $x \in X$. -/
def cluster {X : Type*} (P : MetricPartition X) (x : X) : Set X :=
  {y | P.sameCluster x y}

/-- A partition $\mathcal{P}$ is $\Delta$-bounded if every two points in the same cluster are at
distance at most $\Delta$ (`main.tex:303-305`). -/
def IsBounded {X : Type*} [PseudoMetricSpace X] (Δ : ℝ) (P : MetricPartition X) : Prop :=
  ∀ x y : X, P.sameCluster x y → dist x y ≤ Δ

/-- The partition induced by a cluster-labeling function `f : X → ι`. -/
def ofFun {X ι : Type*} (f : X → ι) : MetricPartition X :=
  ⟨Setoid.ker f⟩

/-- Pullback of a partition along a map `f : X → Y`. -/
def comap {X Y : Type*} (f : X → Y) (P : MetricPartition Y) : MetricPartition X :=
  ⟨Setoid.comap f P.toSetoid⟩

/-- Common refinement of an indexed family of partitions. -/
def iInf {X ι : Type*} (P : ι → MetricPartition X) : MetricPartition X where
  toSetoid :=
    { r := fun x y => ∀ i, (P i).sameCluster x y
      iseqv :=
        { refl := fun x i => (P i).toSetoid.refl x
          symm := fun h i => (P i).toSetoid.symm (h i)
          trans := fun h1 h2 i => (P i).toSetoid.trans (h1 i) (h2 i) } }

theorem sameCluster_refl {X : Type*} (P : MetricPartition X) (x : X) :
    P.sameCluster x x :=
  P.toSetoid.refl x

theorem sameCluster_symm {X : Type*} (P : MetricPartition X) {x y : X}
    (h : P.sameCluster x y) : P.sameCluster y x :=
  P.toSetoid.symm h

theorem sameCluster_trans {X : Type*} (P : MetricPartition X) {x y z : X}
    (hxy : P.sameCluster x y) (hyz : P.sameCluster y z) : P.sameCluster x z :=
  P.toSetoid.trans hxy hyz

@[simp] theorem mem_cluster_iff {X : Type*} (P : MetricPartition X) {x y : X} :
    y ∈ P.cluster x ↔ P.sameCluster x y := Iff.rfl

theorem mem_cluster_self {X : Type*} (P : MetricPartition X) (x : X) :
    x ∈ P.cluster x :=
  P.sameCluster_refl x

theorem cluster_eq_iff {X : Type*} (P : MetricPartition X) {x y : X} :
    P.cluster x = P.cluster y ↔ P.sameCluster x y := by
  constructor
  · intro h
    have hx : x ∈ P.cluster y := h ▸ P.mem_cluster_self x
    exact P.sameCluster_symm hx
  · intro h
    ext z
    exact ⟨fun hxz => P.sameCluster_trans (P.sameCluster_symm h) hxz,
      fun hyz => P.sameCluster_trans h hyz⟩

theorem cluster_ne_iff {X : Type*} (P : MetricPartition X) {x y : X} :
    P.cluster x ≠ P.cluster y ↔ ¬ P.sameCluster x y :=
  (P.cluster_eq_iff).not

@[simp] theorem sameCluster_ofFun {X ι : Type*} (f : X → ι) (x y : X) :
    (ofFun f).sameCluster x y ↔ f x = f y := Iff.rfl

@[simp] theorem sameCluster_comap {X Y : Type*} (f : X → Y) (P : MetricPartition Y) (x y : X) :
    (P.comap f).sameCluster x y ↔ P.sameCluster (f x) (f y) := Iff.rfl

theorem sameCluster_iInf {X ι : Type*} (P : ι → MetricPartition X) (x y : X) :
    (iInf P).sameCluster x y ↔ ∀ i, (P i).sameCluster x y := Iff.rfl

theorem closedBall_subset_cluster_iff {X : Type*} [PseudoMetricSpace X]
    (P : MetricPartition X) (x : X) (r : ℝ) :
    Metric.closedBall x r ⊆ P.cluster x ↔ ∀ y : X, dist y x ≤ r → P.sameCluster x y :=
  Iff.rfl

theorem isBounded_iff {X : Type*} [PseudoMetricSpace X] {P : MetricPartition X} {Δ : ℝ} :
    P.IsBounded Δ ↔ ∀ x y : X, P.sameCluster x y → dist x y ≤ Δ := Iff.rfl

theorem isBounded_mono {X : Type*} [PseudoMetricSpace X] {P : MetricPartition X}
    {Δ₁ Δ₂ : ℝ} (h : P.IsBounded Δ₁) (hle : Δ₁ ≤ Δ₂) : P.IsBounded Δ₂ :=
  fun x y hxy => (h x y hxy).trans hle

end MetricPartition

/-- A distribution over $\Delta$-bounded partitions of $X$ is an $(\alpha, \Delta)$-separating
decomposition if $\Pr[\mathcal{P}(x) \neq \mathcal{P}(y)] \le \alpha \cdot d_X(x, y) / \Delta$
for all $x, y \in X$ (Definition 1.1, `main.tex:307-314`). -/
structure IsSeparatingDecomp {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    (μ : Measure Ω) (P : Ω → MetricPartition X) (α Δ : ℝ) : Prop where
  /-- The diameter bound $\Delta$ is positive. -/
  delta_pos : 0 < Δ
  /-- Every partition in the support is $\Delta$-bounded. -/
  bounded : ∀ ω, (P ω).IsBounded Δ
  /-- Each pairwise separation event is measurable. -/
  measurable_sep : ∀ x y : X, MeasurableSet {ω | (P ω).cluster x ≠ (P ω).cluster y}
  /-- The separating probability bound. -/
  sep_prob : ∀ x y : X,
    μ.real {ω | (P ω).cluster x ≠ (P ω).cluster y} ≤ α * (dist x y / Δ)

/-- A distribution over $\Delta$-bounded partitions of $X$ is a $(\beta, \delta, \Delta)$-padded
decomposition if $\Pr[B(x, \gamma \Delta) \subseteq \mathcal{P}(x)] \ge e^{-\beta \gamma}$
for all $x \in X$ and $\gamma \in [0, \delta]$ (Definition 1.2, `main.tex:316-324`). -/
structure IsPaddedDecomp {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    (μ : Measure Ω) (P : Ω → MetricPartition X) (β δ Δ : ℝ) : Prop where
  /-- The diameter bound $\Delta$ is positive. -/
  delta_pos : 0 < Δ
  /-- The padding radius threshold $\delta$ is positive. -/
  rad_pos : 0 < δ
  /-- Every partition in the support is $\Delta$-bounded. -/
  bounded : ∀ ω, (P ω).IsBounded Δ
  /-- Each ball-padding event is measurable. -/
  measurable_pad : ∀ x : X, ∀ γ ∈ Set.Icc (0 : ℝ) δ,
    MeasurableSet {ω | Metric.closedBall x (γ * Δ) ⊆ (P ω).cluster x}
  /-- The padding probability lower bound. -/
  pad_prob : ∀ x : X, ∀ γ ∈ Set.Icc (0 : ℝ) δ,
    Real.exp (-(β * γ)) ≤ μ.real {ω | Metric.closedBall x (γ * Δ) ⊆ (P ω).cluster x}

/-- Every $(\beta, \delta, \Delta)$-padded decomposition is also a
$(\max\{\beta, \delta^{-1}\}, \Delta)$-separating decomposition (`main.tex:329-333`). -/
theorem padded_implies_separating {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → MetricPartition X} {β δ Δ : ℝ}
    (hpad : IsPaddedDecomp μ P β δ Δ)
    (hmeas : ∀ x y : X, MeasurableSet {ω | (P ω).cluster x ≠ (P ω).cluster y}) :
    IsSeparatingDecomp μ P (max β δ⁻¹) Δ where
  delta_pos := hpad.delta_pos
  bounded := hpad.bounded
  measurable_sep := hmeas
  sep_prob x y := by
    have hΔ : 0 < Δ := hpad.delta_pos
    have hδ : 0 < δ := hpad.rad_pos
    by_cases hdist : δ * Δ ≤ dist x y
    · have h1 : μ.real {ω | (P ω).cluster x ≠ (P ω).cluster y} ≤ 1 := by simp
      have h2 : 1 ≤ δ⁻¹ * (dist x y / Δ) := by
        rw [inv_mul_eq_div, div_div, one_le_div (by positivity)]
        linarith
      have h3 : δ⁻¹ * (dist x y / Δ) ≤ max β δ⁻¹ * (dist x y / Δ) :=
        mul_le_mul_of_nonneg_right (le_max_right β δ⁻¹) (div_nonneg dist_nonneg hΔ.le)
      exact h1.trans (h2.trans h3)
    · push Not at hdist
      set γ := dist x y / Δ
      have hγ0 : 0 ≤ γ := div_nonneg dist_nonneg hΔ.le
      have hγδ : γ ≤ δ := (div_le_iff₀ hΔ).2 hdist.le
      have hγ_mem : γ ∈ Set.Icc (0 : ℝ) δ := ⟨hγ0, hγδ⟩
      have hsub : {ω | (P ω).cluster x ≠ (P ω).cluster y} ⊆
          {ω | Metric.closedBall x (γ * Δ) ⊆ (P ω).cluster x}ᶜ := by
        intro ω hne hball
        have hy : y ∈ Metric.closedBall x (γ * Δ) := by
          simp only [Metric.mem_closedBall, dist_comm, γ]
          rw [div_mul_cancel₀ _ hΔ.ne']
        have hsame : (P ω).sameCluster x y := hball hy
        exact hne ((P ω).cluster_eq_iff.2 hsame)
      have hprob_compl :
          μ.real {ω | Metric.closedBall x (γ * Δ) ⊆ (P ω).cluster x}ᶜ =
            1 - μ.real {ω | Metric.closedBall x (γ * Δ) ⊆ (P ω).cluster x} :=
        probReal_compl_eq_one_sub (hpad.measurable_pad x γ hγ_mem)
      have hmono : μ.real {ω | (P ω).cluster x ≠ (P ω).cluster y} ≤
          1 - μ.real {ω | Metric.closedBall x (γ * Δ) ⊆ (P ω).cluster x} := by
        rw [← hprob_compl]
        exact measureReal_mono hsub
      have hexp : 1 - Real.exp (-(β * γ)) ≤ β * γ := by
        have h := Real.add_one_le_exp (-(β * γ))
        linarith
      have hstep : μ.real {ω | (P ω).cluster x ≠ (P ω).cluster y} ≤ β * γ :=
        hmono.trans (by linarith [hpad.pad_prob x γ hγ_mem])
      exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_left β δ⁻¹) hγ0)

/-- A Las Vegas $(\alpha, \Delta)$-separating decomposition reports a $\Delta$-bounded partition
with probability at least `1 - failProb` (and `none` for "Fail" otherwise), such that conditioned
on succeeding the reported partition is an $(\alpha, \Delta)$-separating decomposition
(`main.tex:511-516`, `1051-1059`). -/
structure IsLasVegasSepDecomp {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    (μ : Measure Ω) (A : Ω → Option (MetricPartition X)) (failProb α Δ : ℝ) : Prop where
  /-- The diameter bound $\Delta$ is positive. -/
  delta_pos : 0 < Δ
  /-- The success event `{ω | (A ω).isSome}` is measurable. -/
  measurable_success : MeasurableSet {ω | (A ω).isSome}
  /-- The algorithm succeeds with probability at least `1 - failProb`. -/
  success_prob : 1 - failProb ≤ μ.real {ω | (A ω).isSome}
  /-- Every reported partition is deterministically $\Delta$-bounded. -/
  bounded : ∀ ω P, A ω = some P → P.IsBounded Δ
  /-- Each joint success-and-separation event is measurable. -/
  measurable_sep : ∀ x y : X,
    MeasurableSet {ω | ∃ P, A ω = some P ∧ P.cluster x ≠ P.cluster y}
  /-- Conditioned on success, the separation probability satisfies the $(\alpha, \Delta)$ bound. -/
  cond_sep_prob : ∀ x y : X,
    (μ[| {ω | (A ω).isSome}]).real {ω | ∃ P, A ω = some P ∧ P.cluster x ≠ P.cluster y} ≤
      α * (dist x y / Δ)

/-! ### Neighborhood covers (Definition `def:nbr-cover`, Section 2.1) -/

/-- A collection `C` of subsets of `X` is a $(\beta, s, \Delta)$-neighborhood cover if every
cluster has diameter at most $\Delta$, every closed ball $B_X(x, \Delta / \beta)$ is contained
in some cluster, and every $x \in X$ belongs to at most $s$ clusters
(Definition `def:nbr-cover`, `main.tex:589-596`). -/
structure IsNeighborhoodCover {X : Type*} [PseudoMetricSpace X]
    (C : List (Set X)) (β : ℝ) (s : ℕ) (Δ : ℝ) : Prop where
  /-- (Cluster Diameter) Every cluster has diameter at most $\Delta$. -/
  diam_le : ∀ S ∈ C, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ Δ
  /-- (Covering) Every ball $B_X(x, \Delta / \beta)$ is contained in some cluster. -/
  covering : ∀ x : X, ∃ S ∈ C, Metric.closedBall x (Δ / β) ⊆ S
  /-- (Sparsity) Every point belongs to at most $s$ clusters (counted with list multiplicity). -/
  sparsity : ∀ x : X, Nat.card {i : Fin C.length // x ∈ C[i]} ≤ s

/-! ### Axis-aligned rectangles and continuous boundary distances (Section 2) -/

/-- A bounded real interval of one of the four forms $[a,b], (a,b], [a,b), (a,b)$
(`main.tex:603-605`). -/
@[ext]
structure RealInterval where
  /-- Left endpoint. -/
  lo : ℝ
  /-- Right endpoint. -/
  hi : ℝ
  /-- Whether the left endpoint is included. -/
  loClosed : Bool
  /-- Whether the right endpoint is included. -/
  hiClosed : Bool

namespace RealInterval

/-- Lower-endpoint membership predicate (`a ≤ x` if closed, `a < x` if open). -/
def loPred (closed : Bool) (a x : ℝ) : Prop :=
  match closed with
  | true => a ≤ x
  | false => a < x

/-- Upper-endpoint membership predicate (`x ≤ b` if closed, `x < b` if open). -/
def hiPred (closed : Bool) (b x : ℝ) : Prop :=
  match closed with
  | true => x ≤ b
  | false => x < b

/-- The underlying subset of `ℝ` represented by a `RealInterval`. -/
def toSet (I : RealInterval) : Set ℝ :=
  {x : ℝ | loPred I.loClosed I.lo x ∧ hiPred I.hiClosed I.hi x}

/-- The length of a bounded interval, clamped below at `0`. -/
def length (I : RealInterval) : ℝ := max 0 (I.hi - I.lo)

/-- A closed interval `[a, b]`. -/
@[expose, simps] def closed (a b : ℝ) : RealInterval := ⟨a, b, true, true⟩

/-- A half-open interval `(a, b]`. -/
@[expose, simps] def leftOpen (a b : ℝ) : RealInterval := ⟨a, b, false, true⟩

/-- A half-open interval `[a, b)`. -/
@[expose, simps] def rightOpen (a b : ℝ) : RealInterval := ⟨a, b, true, false⟩

/-- An open interval `(a, b)`. -/
@[expose, simps] def openIvl (a b : ℝ) : RealInterval := ⟨a, b, false, false⟩

/-- Intersection of two bounded real intervals. -/
noncomputable def inter (I J : RealInterval) : RealInterval :=
  let lo := max I.lo J.lo
  let loClosed :=
    if I.lo < J.lo then J.loClosed
    else if J.lo < I.lo then I.loClosed
    else I.loClosed && J.loClosed
  let hi := min I.hi J.hi
  let hiClosed :=
    if I.hi < J.hi then I.hiClosed
    else if J.hi < I.hi then J.hiClosed
    else I.hiClosed && J.hiClosed
  ⟨lo, hi, loClosed, hiClosed⟩

/-- Restrict an interval to `{x ∈ I | x < t}`. -/
noncomputable def cutLeft (I : RealInterval) (t : ℝ) : RealInterval :=
  ⟨I.lo, min I.hi t, I.loClosed, if I.hi < t then I.hiClosed else false⟩

/-- Restrict an interval to `{x ∈ I | t < x}`. -/
noncomputable def cutRight (I : RealInterval) (t : ℝ) : RealInterval :=
  ⟨max I.lo t, I.hi, if t < I.lo then I.loClosed else false, I.hiClosed⟩

/-- Positively scale an interval by `c > 0`. -/
def scale (c : ℝ) (I : RealInterval) : RealInterval :=
  ⟨c * I.lo, c * I.hi, I.loClosed, I.hiClosed⟩

theorem length_nonneg (I : RealInterval) : 0 ≤ I.length := le_max_left _ _

theorem lo_le_of_mem {I : RealInterval} {x : ℝ} (hx : x ∈ I.toSet) : I.lo ≤ x := by
  rcases hx with ⟨hlo, _⟩
  cases h : I.loClosed <;> simp only [h, loPred] at hlo
  · exact hlo.le
  · exact hlo

theorem le_hi_of_mem {I : RealInterval} {x : ℝ} (hx : x ∈ I.toSet) : x ≤ I.hi := by
  rcases hx with ⟨_, hhi⟩
  cases h : I.hiClosed <;> simp only [h, hiPred] at hhi
  · exact hhi.le
  · exact hhi

theorem mem_of_lt_of_lt {I : RealInterval} {x : ℝ} (hlo : I.lo < x) (hhi : x < I.hi) :
    x ∈ I.toSet := by
  constructor
  · cases I.loClosed <;> simp [loPred, hlo, hlo.le]
  · cases I.hiClosed <;> simp [hiPred, hhi, hhi.le]

theorem abs_sub_le_length {I : RealInterval} {x y : ℝ}
    (hx : x ∈ I.toSet) (hy : y ∈ I.toSet) : |x - y| ≤ I.length := by
  have hxlo := lo_le_of_mem hx
  have hxhi := le_hi_of_mem hx
  have hylo := lo_le_of_mem hy
  have hyhi := le_hi_of_mem hy
  have hlen : I.hi - I.lo ≤ I.length := le_max_right (0 : ℝ) (I.hi - I.lo)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

theorem toSet_closed (a b : ℝ) : (closed a b).toSet = Set.Icc a b := by
  ext x; simp [closed, toSet, loPred, hiPred]

theorem toSet_inter (I J : RealInterval) : (I.inter J).toSet = I.toSet ∩ J.toSet := by
  ext x
  simp only [Set.mem_inter_iff, inter, toSet, Set.mem_ofPred_eq]
  have hlo : loPred
      (if I.lo < J.lo then J.loClosed else if J.lo < I.lo then I.loClosed
        else I.loClosed && J.loClosed)
      (max I.lo J.lo) x ↔ loPred I.loClosed I.lo x ∧ loPred J.loClosed J.lo x := by
    rcases lt_trichotomy I.lo J.lo with hlt | heq | hgt
    · rw [ite_eq_left_iff.2 (fun h => absurd hlt h), max_eq_right hlt.le]
      cases I.loClosed <;> cases J.loClosed <;> simp only [loPred]
      · exact ⟨fun h => ⟨hlt.trans h, h⟩, fun h => h.2⟩
      · exact ⟨fun h => ⟨lt_of_lt_of_le hlt h, h⟩, fun h => h.2⟩
      · exact ⟨fun h => ⟨(hlt.trans h).le, h⟩, fun h => h.2⟩
      · exact ⟨fun h => ⟨hlt.le.trans h, h⟩, fun h => h.2⟩
    · rw [heq, ite_eq_right_iff.2 (fun h => absurd h (lt_irrefl _)),
        ite_eq_right_iff.2 (fun h => absurd h (lt_irrefl _)), max_self]
      cases I.loClosed <;> cases J.loClosed <;> simp only [loPred, Bool.and_self,
        Bool.false_and, Bool.and_false]
      · exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h, h.le⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h.le, h⟩, fun h => h.2⟩
      · exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
    · rw [ite_eq_right_iff.2 (fun h => absurd h (not_lt.2 hgt.le)),
        ite_eq_left_iff.2 (fun h => absurd hgt h), max_eq_left hgt.le]
      cases I.loClosed <;> cases J.loClosed <;> simp only [loPred]
      · exact ⟨fun h => ⟨h, hgt.trans h⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h, (hgt.trans h).le⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h, lt_of_lt_of_le hgt h⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h, hgt.le.trans h⟩, fun h => h.1⟩
  have hhi : hiPred
      (if I.hi < J.hi then I.hiClosed else if J.hi < I.hi then J.hiClosed
        else I.hiClosed && J.hiClosed)
      (min I.hi J.hi) x ↔ hiPred I.hiClosed I.hi x ∧ hiPred J.hiClosed J.hi x := by
    rcases lt_trichotomy I.hi J.hi with hlt | heq | hgt
    · rw [ite_eq_left_iff.2 (fun h => absurd hlt h), min_eq_left hlt.le]
      cases I.hiClosed <;> cases J.hiClosed <;> simp only [hiPred]
      · exact ⟨fun h => ⟨h, h.trans hlt⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h, (h.trans hlt).le⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h, lt_of_le_of_lt h hlt⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h, h.trans hlt.le⟩, fun h => h.1⟩
    · rw [heq, ite_eq_right_iff.2 (fun h => absurd h (lt_irrefl _)),
        ite_eq_right_iff.2 (fun h => absurd h (lt_irrefl _)), min_self]
      cases I.hiClosed <;> cases J.hiClosed <;> simp only [hiPred, Bool.and_self,
        Bool.false_and, Bool.and_false]
      · exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h, h.le⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h.le, h⟩, fun h => h.2⟩
      · exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
    · rw [ite_eq_right_iff.2 (fun h => absurd h (not_lt.2 hgt.le)),
        ite_eq_left_iff.2 (fun h => absurd hgt h), min_eq_right hgt.le]
      cases I.hiClosed <;> cases J.hiClosed <;> simp only [hiPred]
      · exact ⟨fun h => ⟨h.trans hgt, h⟩, fun h => h.2⟩
      · exact ⟨fun h => ⟨lt_of_le_of_lt h hgt, h⟩, fun h => h.2⟩
      · exact ⟨fun h => ⟨(h.trans hgt).le, h⟩, fun h => h.2⟩
      · exact ⟨fun h => ⟨h.trans hgt.le, h⟩, fun h => h.2⟩
  rw [hlo, hhi]
  tauto

theorem length_inter_le_left (I J : RealInterval) : (I.inter J).length ≤ I.length := by
  simp only [inter, length, max_le_iff]
  refine ⟨le_max_left _ _, ?_⟩
  have h1 : min I.hi J.hi ≤ I.hi := min_le_left _ _
  have h2 : I.lo ≤ max I.lo J.lo := le_max_left _ _
  exact (by linarith : min I.hi J.hi - max I.lo J.lo ≤ I.hi - I.lo).trans (le_max_right _ _)

theorem length_inter_le_right (I J : RealInterval) : (I.inter J).length ≤ J.length := by
  simp only [inter, length, max_le_iff]
  refine ⟨le_max_left _ _, ?_⟩
  have h1 : min I.hi J.hi ≤ J.hi := min_le_right _ _
  have h2 : J.lo ≤ max I.lo J.lo := le_max_right _ _
  exact (by linarith : min I.hi J.hi - max I.lo J.lo ≤ J.hi - J.lo).trans (le_max_right _ _)

theorem toSet_cutLeft (I : RealInterval) (t : ℝ) :
    (I.cutLeft t).toSet = {x ∈ I.toSet | x < t} := by
  ext x
  simp only [cutLeft, toSet, Set.mem_ofPred_eq]
  have hhi : hiPred (if I.hi < t then I.hiClosed else false) (min I.hi t) x ↔
      hiPred I.hiClosed I.hi x ∧ x < t := by
    by_cases hlt : I.hi < t
    · rw [ite_eq_left_iff.2 (fun h => absurd hlt h), min_eq_left hlt.le]
      cases I.hiClosed <;> simp only [hiPred]
      · exact ⟨fun h => ⟨h, h.trans hlt⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h, lt_of_le_of_lt h hlt⟩, fun h => h.1⟩
    · rw [ite_eq_right_iff.2 (fun h => absurd h hlt), min_eq_right (not_lt.1 hlt)]
      cases I.hiClosed <;> simp only [hiPred]
      · exact ⟨fun h => ⟨lt_of_lt_of_le h (not_lt.1 hlt), h⟩, fun h => h.2⟩
      · exact ⟨fun h => ⟨(lt_of_lt_of_le h (not_lt.1 hlt)).le, h⟩, fun h => h.2⟩
  rw [hhi]
  tauto

theorem toSet_cutRight (I : RealInterval) (t : ℝ) :
    (I.cutRight t).toSet = {x ∈ I.toSet | t < x} := by
  ext x
  simp only [cutRight, toSet, Set.mem_ofPred_eq]
  have hlo : loPred (if t < I.lo then I.loClosed else false) (max I.lo t) x ↔
      loPred I.loClosed I.lo x ∧ t < x := by
    by_cases hlt : t < I.lo
    · rw [ite_eq_left_iff.2 (fun h => absurd hlt h), max_eq_left hlt.le]
      cases I.loClosed <;> simp only [loPred]
      · exact ⟨fun h => ⟨h, hlt.trans h⟩, fun h => h.1⟩
      · exact ⟨fun h => ⟨h, lt_of_lt_of_le hlt h⟩, fun h => h.1⟩
    · rw [ite_eq_right_iff.2 (fun h => absurd h hlt), max_eq_right (not_lt.1 hlt)]
      cases I.loClosed <;> simp only [loPred]
      · exact ⟨fun h => ⟨lt_of_le_of_lt (not_lt.1 hlt) h, h⟩, fun h => h.2⟩
      · exact ⟨fun h => ⟨(lt_of_le_of_lt (not_lt.1 hlt) h).le, h⟩, fun h => h.2⟩
  rw [hlo]
  tauto

theorem toSet_scale {c : ℝ} (hc : 0 < c) (I : RealInterval) :
    (I.scale c).toSet = (fun x => c * x) '' I.toSet := by
  ext y
  simp only [scale, toSet, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro ⟨hlo, hhi⟩
    refine ⟨y / c, ⟨?_, ?_⟩, mul_div_cancel₀ y hc.ne'⟩
    · cases h : I.loClosed <;> simp only [h, loPred] at hlo ⊢
      · exact (lt_div_iff₀' hc).2 hlo
      · exact (le_div_iff₀' hc).2 hlo
    · cases h : I.hiClosed <;> simp only [h, hiPred] at hhi ⊢
      · exact (div_lt_iff₀' hc).2 hhi
      · exact (div_le_iff₀' hc).2 hhi
  · rintro ⟨x, ⟨hlo, hhi⟩, rfl⟩
    constructor
    · cases h : I.loClosed <;> simp only [h, loPred] at hlo ⊢
      · exact mul_lt_mul_of_pos_left hlo hc
      · exact mul_le_mul_of_nonneg_left hlo hc.le
    · cases h : I.hiClosed <;> simp only [h, hiPred] at hhi ⊢
      · exact mul_lt_mul_of_pos_left hhi hc
      · exact mul_le_mul_of_nonneg_left hhi hc.le

theorem length_scale {c : ℝ} (hc : 0 ≤ c) (I : RealInterval) :
    (I.scale c).length = c * I.length := by
  simp only [scale, length]
  rw [← mul_sub, mul_max_of_nonneg _ _ hc, mul_zero]

end RealInterval

/-- An axis-aligned rectangle $R = I_1 \times \dots \times I_d \subseteq \mathbb{R}^d$
(Definition, `main.tex:603-608`). -/
@[ext]
structure AxisRect (d : ℕ) where
  /-- The interval along each coordinate axis. -/
  coord : Fin d → RealInterval

namespace AxisRect

/-- The underlying subset of $\ell_\infty^d$ represented by an `AxisRect d`. -/
def toSet {d : ℕ} (R : AxisRect d) : Set (LInfty d) :=
  {x | ∀ i : Fin d, x i ∈ (R.coord i).toSet}

/-- The width of $R$: the maximum length among its coordinate intervals (`main.tex:606`). -/
def width {d : ℕ} (R : AxisRect d) : ℝ :=
  Finset.univ.fold max 0 (fun i : Fin d => (R.coord i).length)

/-- Intersection of two axis-aligned rectangles. -/
noncomputable def inter {d : ℕ} (R₁ R₂ : AxisRect d) : AxisRect d :=
  ⟨fun i => (R₁.coord i).inter (R₂.coord i)⟩

/-- The closed $\ell_\infty$-ball $B_\infty(x, r)$ as an axis-aligned rectangle. -/
def ball {d : ℕ} (x : LInfty d) (r : ℝ) : AxisRect d :=
  ⟨fun i => RealInterval.closed (x i - r) (x i + r)⟩

/-- The symmetric closed hypercube $[-M, M]^d$. -/
def cube (d : ℕ) (M : ℝ) : AxisRect d :=
  ⟨fun _ => RealInterval.closed (-M) M⟩

/-- Restrict $R$ to $\{x \in R \mid x_i < t\}$. -/
noncomputable def cutLeft {d : ℕ} (R : AxisRect d) (i : Fin d) (t : ℝ) : AxisRect d :=
  ⟨Function.update R.coord i ((R.coord i).cutLeft t)⟩

/-- Restrict $R$ to $\{x \in R \mid x_i > t\}$. -/
noncomputable def cutRight {d : ℕ} (R : AxisRect d) (i : Fin d) (t : ℝ) : AxisRect d :=
  ⟨Function.update R.coord i ((R.coord i).cutRight t)⟩

/-- Positively scale an axis-aligned rectangle by `c > 0`. -/
def scale {d : ℕ} (c : ℝ) (R : AxisRect d) : AxisRect d :=
  ⟨fun i => (R.coord i).scale c⟩

/-- The $\ell_\infty$-margin of a point $x$ inside $R$: `x` has $\ell_\infty$-distance strictly
more than `m` from every coordinate boundary of $R$ (`main.tex:637`). -/
def HasBoundaryMargin {d : ℕ} (R : AxisRect d) (x : LInfty d) (m : ℝ) : Prop :=
  ∀ i : Fin d, (R.coord i).lo + m < x i ∧ x i < (R.coord i).hi - m

/-- Continuous boundary distance
$\partial_{C(R)}(x) = \max\{0, \min_i \min\{x_i - a_i, b_i - x_i\}\}$
(Equation (1), `main.tex:954-957`). -/
def boundaryDist {d : ℕ} (R : AxisRect d) (x : LInfty d) : ℝ :=
  if h : 0 < d then
    max 0 (Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, h⟩⟩)
      fun i : Fin d => min (x i - (R.coord i).lo) ((R.coord i).hi - x i))
  else 0

theorem mem_toSet_iff {d : ℕ} {R : AxisRect d} {x : LInfty d} :
    x ∈ R.toSet ↔ ∀ i : Fin d, x i ∈ (R.coord i).toSet := Iff.rfl

theorem width_nonneg {d : ℕ} (R : AxisRect d) : 0 ≤ R.width := by
  unfold width
  exact (Finset.le_fold_max (b := (0 : ℝ)) (c := (0 : ℝ))).2 (Or.inl le_rfl)

theorem length_coord_le_width {d : ℕ} (R : AxisRect d) (i : Fin d) :
    (R.coord i).length ≤ R.width := by
  unfold width
  exact (Finset.le_fold_max (b := (0 : ℝ)) (c := (R.coord i).length)).2
    (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

theorem width_le_iff {d : ℕ} {R : AxisRect d} {w : ℝ} (hw : 0 ≤ w) :
    R.width ≤ w ↔ ∀ i : Fin d, (R.coord i).length ≤ w := by
  unfold width
  simp [Finset.fold_max_le, hw]

theorem dist_le_width {d : ℕ} {R : AxisRect d} {x y : LInfty d}
    (hx : x ∈ R.toSet) (hy : y ∈ R.toSet) : dist x y ≤ R.width := by
  rw [dist_linfty_le_iff (width_nonneg R)]
  intro i
  exact (RealInterval.abs_sub_le_length (hx i) (hy i)).trans (length_coord_le_width R i)

theorem toSet_inter {d : ℕ} (R₁ R₂ : AxisRect d) :
    (R₁.inter R₂).toSet = R₁.toSet ∩ R₂.toSet := by
  ext x
  simp [inter, toSet, RealInterval.toSet_inter, forall_and]

theorem width_inter_le_left {d : ℕ} (R₁ R₂ : AxisRect d) :
    (R₁.inter R₂).width ≤ R₁.width := by
  rw [width_le_iff (width_nonneg R₁)]
  intro i
  exact (RealInterval.length_inter_le_left _ _).trans (length_coord_le_width R₁ i)

theorem width_inter_le_right {d : ℕ} (R₁ R₂ : AxisRect d) :
    (R₁.inter R₂).width ≤ R₂.width := by
  rw [width_le_iff (width_nonneg R₂)]
  intro i
  exact (RealInterval.length_inter_le_right _ _).trans (length_coord_le_width R₂ i)

theorem toSet_ball {d : ℕ} (x : LInfty d) {r : ℝ} (hr : 0 ≤ r) :
    (ball x r).toSet = Metric.closedBall x r := by
  ext y
  rw [mem_toSet_iff, Metric.mem_closedBall, dist_comm, dist_linfty_le_iff hr]
  refine forall_congr' (fun i => ?_)
  simp only [ball, RealInterval.toSet_closed, Set.mem_Icc, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem width_ball {d : ℕ} (hd : 0 < d) (x : LInfty d) {r : ℝ} (hr : 0 ≤ r) :
    (ball x r).width = 2 * r := by
  apply le_antisymm
  · rw [width_le_iff (by linarith)]
    intro i
    simp only [ball, RealInterval.closed, RealInterval.length]
    rw [show x i + r - (x i - r) = 2 * r by ring]
    exact max_le (by linarith) le_rfl
  · have h := length_coord_le_width (ball x r) ⟨0, hd⟩
    simp only [ball, RealInterval.closed, RealInterval.length] at h
    rw [show x ⟨0, hd⟩ + r - (x ⟨0, hd⟩ - r) = 2 * r by ring] at h
    exact (le_max_right _ _).trans h

theorem width_ball_le {d : ℕ} (x : LInfty d) {r : ℝ} (hr : 0 ≤ r) :
    (ball x r).width ≤ 2 * r := by
  rw [width_le_iff (by linarith)]
  intro i
  simp only [ball, RealInterval.closed, RealInterval.length]
  rw [show x i + r - (x i - r) = 2 * r by ring]
  exact max_le (by linarith) le_rfl

theorem toSet_cutLeft {d : ℕ} (R : AxisRect d) (i : Fin d) (t : ℝ) :
    (R.cutLeft i t).toSet = {x ∈ R.toSet | x i < t} := by
  ext x
  simp only [cutLeft, toSet, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        have hi := h j
        rw [Function.update_self, RealInterval.toSet_cutLeft] at hi
        exact hi.1
      · simpa [Function.update_of_ne hj] using h j
    · have hi := h i
      rw [Function.update_self, RealInterval.toSet_cutLeft] at hi
      exact hi.2
  · rintro ⟨hx, hlt⟩ j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, RealInterval.toSet_cutLeft]
      exact ⟨hx j, hlt⟩
    · rw [Function.update_of_ne hj]
      exact hx j

theorem toSet_cutRight {d : ℕ} (R : AxisRect d) (i : Fin d) (t : ℝ) :
    (R.cutRight i t).toSet = {x ∈ R.toSet | t < x i} := by
  ext x
  simp only [cutRight, toSet, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        have hi := h j
        rw [Function.update_self, RealInterval.toSet_cutRight] at hi
        exact hi.1
      · simpa [Function.update_of_ne hj] using h j
    · have hi := h i
      rw [Function.update_self, RealInterval.toSet_cutRight] at hi
      exact hi.2
  · rintro ⟨hx, hlt⟩ j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, RealInterval.toSet_cutRight]
      exact ⟨hx j, hlt⟩
    · rw [Function.update_of_ne hj]
      exact hx j

theorem disjoint_cutLeft_cutRight {d : ℕ} (R : AxisRect d) (i : Fin d) (t : ℝ) :
    Disjoint (R.cutLeft i t).toSet (R.cutRight i t).toSet := by
  rw [Set.disjoint_left]
  intro x hxL hxR
  rw [toSet_cutLeft] at hxL
  rw [toSet_cutRight] at hxR
  linarith [hxL.2, hxR.2]

theorem toSet_scale {d : ℕ} {c : ℝ} (hc : 0 < c) (R : AxisRect d) :
    (R.scale c).toSet = (fun x : LInfty d => c • x) '' R.toSet := by
  ext y
  simp only [scale, toSet, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro h
    refine ⟨c⁻¹ • y, fun i => ?_, smul_inv_smul₀ hc.ne' y⟩
    have hi := h i
    rw [RealInterval.toSet_scale hc] at hi
    rcases hi with ⟨z, hz, hcz⟩
    have : (c⁻¹ • y) i = z := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← hcz, inv_mul_cancel_left₀ hc.ne']
    rwa [this]
  · rintro ⟨x, hx, rfl⟩ i
    rw [RealInterval.toSet_scale hc]
    exact ⟨x i, hx i, rfl⟩

theorem width_scale {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (R : AxisRect d) :
    (R.scale c).width = c * R.width := by
  apply le_antisymm
  · rw [width_le_iff (mul_nonneg hc (width_nonneg R))]
    intro i
    simp only [scale]
    rw [RealInterval.length_scale hc]
    exact mul_le_mul_of_nonneg_left (length_coord_le_width R i) hc
  · by_cases hc0 : c = 0
    · subst hc0; simp [width_nonneg]
    · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← le_div_iff₀' hcp, width_le_iff (div_nonneg (width_nonneg _) hcp.le)]
      intro i
      rw [le_div_iff₀' hcp, ← RealInterval.length_scale hc]
      exact length_coord_le_width (R.scale c) i

theorem closedBall_subset_of_hasBoundaryMargin {d : ℕ} {R : AxisRect d} {x : LInfty d}
    {m : ℝ} (h : R.HasBoundaryMargin x m) :
    Metric.closedBall x m ⊆ R.toSet := by
  intro y hy i
  rw [Metric.mem_closedBall, dist_comm] at hy
  have habs : |x i - y i| ≤ m := (abs_sub_le_dist_linfty x y i).trans hy
  have h1 := (abs_le.1 habs).1
  have h2 := (abs_le.1 habs).2
  have ⟨hlo, hhi⟩ := h i
  exact RealInterval.mem_of_lt_of_lt (by linarith) (by linarith)

theorem hasBoundaryMargin_iff {d : ℕ} {R : AxisRect d} {x : LInfty d} {m : ℝ} :
    R.HasBoundaryMargin x m ↔
      ∀ i : Fin d, (R.coord i).lo + m < x i ∧ x i < (R.coord i).hi - m := Iff.rfl

theorem mem_cube_iff {d : ℕ} {M : ℝ} {x : LInfty d} :
    x ∈ (cube d M).toSet ↔ ∀ i : Fin d, -M ≤ x i ∧ x i ≤ M := by
  simp [cube, toSet, RealInterval.toSet_closed]

theorem hasBoundaryMargin_cube_iff {d : ℕ} {M m : ℝ} {x : LInfty d} :
    (cube d M).HasBoundaryMargin x m ↔ ∀ i : Fin d, -M + m < x i ∧ x i < M - m := by
  simp [HasBoundaryMargin, cube, RealInterval.closed]

theorem hasBoundaryMargin_scale {d : ℕ} {R : AxisRect d} {x : LInfty d} {s m : ℝ}
    (hs : 0 < s) (h : R.HasBoundaryMargin x m) :
    (R.scale s).HasBoundaryMargin (s • x) (s * m) := by
  intro i
  have ⟨hlo, hhi⟩ := h i
  simp only [scale, RealInterval.scale, PiLp.smul_apply, smul_eq_mul]
  have h1 : s * ((R.coord i).lo + m) < s * x i := mul_lt_mul_of_pos_left hlo hs
  have h2 : s * x i < s * ((R.coord i).hi - m) := mul_lt_mul_of_pos_left hhi hs
  constructor <;> linarith

theorem hasBoundaryMargin_cutLeft {d : ℕ} {R : AxisRect d} {x : LInfty d} {i : Fin d}
    {t m : ℝ} (hR : R.HasBoundaryMargin x m) (hx : x i < t - m) :
    (R.cutLeft i t).HasBoundaryMargin x m := by
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [cutLeft, Function.update_self, RealInterval.cutLeft]
    refine ⟨(hR j).1, ?_⟩
    rw [lt_sub_iff_add_lt, lt_min_iff]
    exact ⟨by linarith [(hR j).2], by linarith⟩
  · simp only [cutLeft, Function.update_of_ne hj]
    exact hR j

theorem hasBoundaryMargin_cutRight {d : ℕ} {R : AxisRect d} {x : LInfty d} {i : Fin d}
    {t m : ℝ} (hR : R.HasBoundaryMargin x m) (hx : t + m < x i) :
    (R.cutRight i t).HasBoundaryMargin x m := by
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [cutRight, Function.update_self, RealInterval.cutRight]
    refine ⟨?_, (hR j).2⟩
    have hmax : max (R.coord j).lo t < x j - m :=
      max_lt_iff.2 ⟨by linarith [(hR j).1], by linarith⟩
    linarith
  · simp only [cutRight, Function.update_of_ne hj]
    exact hR j

theorem boundaryDist_nonneg {d : ℕ} (R : AxisRect d) (x : LInfty d) :
    0 ≤ R.boundaryDist x := by
  unfold boundaryDist
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem boundaryDist_eq_zero_of_notMem {d : ℕ} {R : AxisRect d} {x : LInfty d}
    (hx : x ∉ R.toSet) : R.boundaryDist x = 0 := by
  unfold boundaryDist
  split_ifs with hd
  · apply max_eq_left
    rw [mem_toSet_iff] at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    refine (Finset.inf'_le (f := fun j : Fin d =>
      min (x j - (R.coord j).lo) ((R.coord j).hi - x j)) (Finset.mem_univ i)).trans ?_
    by_contra hpos
    push Not at hpos
    have h1 : (R.coord i).lo < x i := by linarith [(lt_min_iff.1 hpos).1]
    have h2 : x i < (R.coord i).hi := by linarith [(lt_min_iff.1 hpos).2]
    exact hi (RealInterval.mem_of_lt_of_lt h1 h2)
  · rfl

theorem le_boundaryDist_of_closedBall_subset {d : ℕ} (hd : 0 < d) {R : AxisRect d}
    {x : LInfty d} {r : ℝ} (hr : 0 ≤ r) (hball : Metric.closedBall x r ⊆ R.toSet) :
    r ≤ R.boundaryDist x := by
  unfold boundaryDist
  simp only [hd, ↓reduceDIte]
  refine le_max_of_le_right ?_
  refine Finset.le_inf' _ _ (fun i _ => le_min ?_ ?_)
  · let y : LInfty d := WithLp.toLp ⊤ (Function.update (WithLp.ofLp x) i (x i - r))
    have hy : y ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_comm, dist_linfty_le_iff hr]
      intro j
      by_cases hj : j = i
      · subst hj; simp [y, abs_of_nonneg hr]
      · simp [y, hj, hr]
    have hlo := RealInterval.lo_le_of_mem (hball hy i)
    simp only [y, Function.update_self] at hlo
    linarith
  · let y : LInfty d := WithLp.toLp ⊤ (Function.update (WithLp.ofLp x) i (x i + r))
    have hy : y ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_comm, dist_linfty_le_iff hr]
      intro j
      by_cases hj : j = i
      · subst hj; simp [y, abs_of_nonneg hr]
      · simp [y, hj, hr]
    have hhi := RealInterval.le_hi_of_mem (hball hy i)
    simp only [y, Function.update_self] at hhi
    linarith

/-- The continuous boundary distance $\partial_{C(R)}$ is $1$-Lipschitz in $\ell_\infty^d$
(`main.tex:983`). -/
theorem abs_boundaryDist_sub_le {d : ℕ} (R : AxisRect d) (x y : LInfty d) :
    |R.boundaryDist x - R.boundaryDist y| ≤ dist x y := by
  have hle : ∀ u v : LInfty d, R.boundaryDist u - R.boundaryDist v ≤ dist u v := by
    intro u v
    unfold boundaryDist
    split_ifs with hd
    · set mu := Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩)
        (fun i : Fin d => min (u i - (R.coord i).lo) ((R.coord i).hi - u i))
      set mv := Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩)
        (fun i : Fin d => min (v i - (R.coord i).lo) ((R.coord i).hi - v i))
      have hmu_le : mu ≤ mv + dist u v := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
          (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩)
          (fun j : Fin d => min (v j - (R.coord j).lo) ((R.coord j).hi - v j))
        have hmui : mu ≤ min (u i - (R.coord i).lo) ((R.coord i).hi - u i) :=
          Finset.inf'_le _ (Finset.mem_univ i)
        have hdiff : |u i - v i| ≤ dist u v := abs_sub_le_dist_linfty u v i
        have h1 := (abs_le.1 hdiff).1
        have h2 := (abs_le.1 hdiff).2
        have hmv : mv = min (v i - (R.coord i).lo) ((R.coord i).hi - v i) := hi
        rw [hmv]
        exact hmui.trans (min_le_iff.2 (by
          rcases le_total (v i - (R.coord i).lo) ((R.coord i).hi - v i) with h | h
          · left; rw [min_eq_left h]; linarith
          · right; rw [min_eq_right h]; linarith))
      have h0 : (0 : ℝ) ≤ max 0 mv + dist u v := add_nonneg (le_max_left _ _) dist_nonneg
      have h1 : mu ≤ max 0 mv + dist u v := hmu_le.trans (by linarith [le_max_right (0 : ℝ) mv])
      linarith [max_le h0 h1]
    · simp [dist_nonneg]
  rw [abs_le]
  exact ⟨by linarith [hle y x, dist_comm x y], hle x y⟩

/-- Equation (1) (`main.tex:954-957`): for $d \ge 1$, the closed-form formula `R.boundaryDist x`
equals $\inf \{ \|x - y\|_\infty : y \in \mathbb{R}^d \setminus R \}$. -/
theorem boundaryDist_eq_infDist {d : ℕ} (hd : 0 < d) (R : AxisRect d) (x : LInfty d) :
    R.boundaryDist x = Metric.infDist x R.toSetᶜ := by
  have hcomp_ne : R.toSetᶜ.Nonempty := by
    let y : LInfty d := WithLp.toLp ⊤ (fun i => (R.coord i).hi + 1)
    refine ⟨y, fun hy => ?_⟩
    have hhi := RealInterval.le_hi_of_mem (hy ⟨0, hd⟩)
    simp only [y] at hhi
    linarith
  apply le_antisymm
  · rw [Metric.le_infDist hcomp_ne]
    intro y hy
    by_cases h0 : R.boundaryDist x = 0
    · rw [h0]; exact dist_nonneg
    · unfold boundaryDist
      simp only [hd, ↓reduceDIte]
      have hy' : y ∉ R.toSet := hy
      rw [mem_toSet_iff] at hy'
      push Not at hy'
      obtain ⟨i, hi⟩ := hy'
      have hdist_i : min (x i - (R.coord i).lo) ((R.coord i).hi - x i) ≤ dist x y := by
        have habs := abs_sub_le_dist_linfty x y i
        have hnot : ¬ ((R.coord i).lo < y i ∧ y i < (R.coord i).hi) :=
          fun h => hi (RealInterval.mem_of_lt_of_lt h.1 h.2)
        rcases le_or_gt (y i) (R.coord i).lo with hyl | hyl
        · refine (min_le_left _ _).trans ?_
          linarith [le_abs_self (x i - y i)]
        · have hyr : (R.coord i).hi ≤ y i := by
            by_contra hlt
            push Not at hlt
            exact hnot ⟨hyl, hlt⟩
          refine (min_le_right _ _).trans ?_
          linarith [neg_le_abs (x i - y i)]
      refine max_le dist_nonneg ?_
      exact (Finset.inf'_le (f := fun j : Fin d =>
        min (x j - (R.coord j).lo) ((R.coord j).hi - x j)) (Finset.mem_univ i)).trans hdist_i
  · by_cases hx : x ∈ R.toSet
    · refine le_of_forall_pos_le_add (fun ε hε => ?_)
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩)
        (fun j : Fin d => min (x j - (R.coord j).lo) ((R.coord j).hi - x j))
      have hm_eq : R.boundaryDist x =
          max 0 (min (x i - (R.coord i).lo) ((R.coord i).hi - x i)) := by
        unfold boundaryDist
        simp only [hd, ↓reduceDIte, hi]
      have hlo := RealInterval.lo_le_of_mem (hx i)
      have hhi := RealInterval.le_hi_of_mem (hx i)
      have hmin_nn : 0 ≤ min (x i - (R.coord i).lo) ((R.coord i).hi - x i) :=
        le_min (by linarith) (by linarith)
      rw [hm_eq, max_eq_right hmin_nn]
      rcases le_total (x i - (R.coord i).lo) ((R.coord i).hi - x i) with hside | hside
      · rw [min_eq_left hside]
        let y : LInfty d := WithLp.toLp ⊤ (Function.update (WithLp.ofLp x) i ((R.coord i).lo - ε))
        have hy : y ∈ R.toSetᶜ := by
          intro hym
          have h := RealInterval.lo_le_of_mem (hym i)
          simp only [y, Function.update_self] at h
          linarith
        refine (Metric.infDist_le_dist_of_mem hy).trans ?_
        rw [dist_linfty_le_iff (by linarith)]
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [y, Function.update_self]
          rw [abs_of_nonneg (by linarith)]
          linarith
        · simp only [y, Function.update_of_ne hj, sub_self, abs_zero]
          linarith
      · rw [min_eq_right hside]
        let y : LInfty d := WithLp.toLp ⊤ (Function.update (WithLp.ofLp x) i ((R.coord i).hi + ε))
        have hy : y ∈ R.toSetᶜ := by
          intro hym
          have h := RealInterval.le_hi_of_mem (hym i)
          simp only [y, Function.update_self] at h
          linarith
        refine (Metric.infDist_le_dist_of_mem hy).trans ?_
        rw [dist_linfty_le_iff (by linarith)]
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [y, Function.update_self]
          rw [abs_of_nonpos (by linarith)]
          linarith
        · simp only [y, Function.update_of_ne hj, sub_self, abs_zero]
          linarith
    · rw [boundaryDist_eq_zero_of_notMem hx, Metric.infDist_zero_of_mem hx]

end AxisRect

/-! ### Axis-aligned hyperplane separators (Definition `def:separator`, Section 2.2) -/

/-- Left side $T_{\mathtt{L}} = \{x \in T \mid x_i < t - 1\}$ of hyperplane $H_i(t)$. -/
noncomputable def sepLeft {d : ℕ} (T : Finset (LInfty d)) (i : Fin d) (t : ℝ) :
    Finset (LInfty d) := by
  classical
  exact T.filter (fun x => x i < t - 1)

/-- Middle strip $T_{\mathtt{M}} = \{x \in T \mid t - 1 \le x_i \le t + 1\}$ of $H_i(t)$. -/
noncomputable def sepMid {d : ℕ} (T : Finset (LInfty d)) (i : Fin d) (t : ℝ) :
    Finset (LInfty d) := by
  classical
  exact T.filter (fun x => t - 1 ≤ x i ∧ x i ≤ t + 1)

/-- Right side $T_{\mathtt{R}} = \{x \in T \mid t + 1 < x_i\}$ of hyperplane $H_i(t)$. -/
noncomputable def sepRight {d : ℕ} (T : Finset (LInfty d)) (i : Fin d) (t : ℝ) :
    Finset (LInfty d) := by
  classical
  exact T.filter (fun x => t + 1 < x i)

theorem mem_sepLeft {d : ℕ} {T : Finset (LInfty d)} {i : Fin d} {t : ℝ} {x : LInfty d} :
    x ∈ sepLeft T i t ↔ x ∈ T ∧ x i < t - 1 := by
  classical simp [sepLeft]

theorem mem_sepMid {d : ℕ} {T : Finset (LInfty d)} {i : Fin d} {t : ℝ} {x : LInfty d} :
    x ∈ sepMid T i t ↔ x ∈ T ∧ t - 1 ≤ x i ∧ x i ≤ t + 1 := by
  classical simp [sepMid]

theorem mem_sepRight {d : ℕ} {T : Finset (LInfty d)} {i : Fin d} {t : ℝ} {x : LInfty d} :
    x ∈ sepRight T i t ↔ x ∈ T ∧ t + 1 < x i := by
  classical simp [sepRight]

theorem sepLeft_subset {d : ℕ} (T : Finset (LInfty d)) (i : Fin d) (t : ℝ) :
    sepLeft T i t ⊆ T := fun _ hx => (mem_sepLeft.1 hx).1

theorem sepMid_subset {d : ℕ} (T : Finset (LInfty d)) (i : Fin d) (t : ℝ) :
    sepMid T i t ⊆ T := fun _ hx => (mem_sepMid.1 hx).1

theorem sepRight_subset {d : ℕ} (T : Finset (LInfty d)) (i : Fin d) (t : ℝ) :
    sepRight T i t ⊆ T := fun _ hx => (mem_sepRight.1 hx).1

theorem disjoint_sepLeft_sepMid {d : ℕ} (T : Finset (LInfty d)) (i : Fin d) (t : ℝ) :
    Disjoint (sepLeft T i t) (sepMid T i t) := by
  rw [Finset.disjoint_left]
  intro x hL hM
  linarith [(mem_sepLeft.1 hL).2, (mem_sepMid.1 hM).2.1]

theorem disjoint_sepLeft_sepRight {d : ℕ} (T : Finset (LInfty d)) (i : Fin d) (t : ℝ) :
    Disjoint (sepLeft T i t) (sepRight T i t) := by
  rw [Finset.disjoint_left]
  intro x hL hR
  linarith [(mem_sepLeft.1 hL).2, (mem_sepRight.1 hR).2]

theorem disjoint_sepMid_sepRight {d : ℕ} (T : Finset (LInfty d)) (i : Fin d) (t : ℝ) :
    Disjoint (sepMid T i t) (sepRight T i t) := by
  rw [Finset.disjoint_left]
  intro x hM hR
  linarith [(mem_sepMid.1 hM).2.2, (mem_sepRight.1 hR).2]

theorem sepLeft_union_sepMid_union_sepRight {d : ℕ} (T : Finset (LInfty d)) (i : Fin d) (t : ℝ) :
    sepLeft T i t ∪ sepMid T i t ∪ sepRight T i t = T := by
  ext x
  simp only [Finset.mem_union, mem_sepLeft, mem_sepMid, mem_sepRight]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro hx
    rcases lt_or_ge (x i) (t - 1) with h1 | h1
    · exact Or.inl (Or.inl ⟨hx, h1⟩)
    · rcases le_or_gt (x i) (t + 1) with h2 | h2
      · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
      · exact Or.inr ⟨hx, h2⟩

theorem card_sepLeft_add_sepMid_add_sepRight {d : ℕ} (T : Finset (LInfty d)) (i : Fin d) (t : ℝ) :
    (sepLeft T i t).card + (sepMid T i t).card + (sepRight T i t).card = T.card := by
  have h1 : Disjoint (sepLeft T i t ∪ sepMid T i t) (sepRight T i t) :=
    Finset.disjoint_union_left.2 ⟨disjoint_sepLeft_sepRight T i t, disjoint_sepMid_sepRight T i t⟩
  rw [← Finset.card_union_of_disjoint (disjoint_sepLeft_sepMid T i t),
    ← Finset.card_union_of_disjoint h1, sepLeft_union_sepMid_union_sepRight]

/-- An $(\alpha, \beta, \gamma)$-separator of $T \subseteq \ell_\infty^d$ is an axis-aligned
hyperplane $H_i(t)$ partitioning $T$ into fractions $\alpha, \beta, \gamma$
(Definition `def:separator`, `main.tex:693-705`). -/
structure IsSeparator {d : ℕ} (T : Finset (LInfty d))
    (α β γ : ℝ) (i : Fin d) (t : ℝ) : Prop where
  /-- $\alpha \in [0, 1]$. -/
  alpha_mem : α ∈ Set.Icc (0 : ℝ) 1
  /-- $\beta \in [0, 1]$. -/
  beta_mem : β ∈ Set.Icc (0 : ℝ) 1
  /-- $\gamma \in [0, 1]$. -/
  gamma_mem : γ ∈ Set.Icc (0 : ℝ) 1
  /-- $\alpha + \beta + \gamma = 1$. -/
  sum_eq_one : α + β + γ = 1
  /-- $|T_{\mathtt{L}}| = \alpha |T|$. -/
  card_left : ((sepLeft T i t).card : ℝ) = α * T.card
  /-- $|T_{\mathtt{M}}| = \beta |T|$. -/
  card_mid : ((sepMid T i t).card : ℝ) = β * T.card
  /-- $|T_{\mathtt{R}}| = \gamma |T|$. -/
  card_right : ((sepRight T i t).card : ℝ) = γ * T.card

/-! ### Deterministic approximate nearest-neighbor search (Section 3.1) -/

/-- A deterministic approximate nearest-neighbor (ANN) data structure for a finite dataset `P`
in a metric space `X`, tracking exact memory usage, preprocessing operations, and query operations
(`main.tex:1228-1229`). -/
structure DetANN {X : Type*} [PseudoMetricSpace X] (P : Finset X) where
  /-- Space usage (number of stored words/entries in the constructed data structure). -/
  space : ℕ
  /-- Preprocessing time (elementary real-RAM operations to build the data structure). -/
  prepSteps : ℕ
  /-- Deterministic step-counted query procedure. -/
  query : X → Timed X
  /-- Every query returns a point from the dataset `P`. -/
  query_mem : ∀ q : X, (query q).val ∈ P

/-- A `DetANN` achieves approximation factor `c` if for every query `q` and every `p ∈ P`,
$d_X(q, \mathrm{query}(q)) \le c \cdot d_X(q, p)$ (`main.tex:1229`). -/
def DetANN.IsApprox {X : Type*} [PseudoMetricSpace X] {P : Finset X}
    (ds : DetANN P) (c : ℝ) : Prop :=
  ∀ q : X, ∀ p ∈ P, dist q (ds.query q).val ≤ c * dist q p

theorem DetANN.isApprox_iff {X : Type*} [PseudoMetricSpace X] {P : Finset X}
    {ds : DetANN P} {c : ℝ} :
    ds.IsApprox c ↔ ∀ q : X, ∀ p ∈ P, dist q (ds.query q).val ≤ c * dist q p := Iff.rfl

end Papers.arxiv_2608_22488
