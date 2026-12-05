module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.BakryEmery
public import PaperLib.Combinatorics.WeightedGraph.HardyRellich
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.MeanInequalities

/-!
# Weighted Graph Setting, Function Spaces, and Geometric Conditions

Mathematical framework for the capacitary approach to Lyapunov-type inequalities for discrete
$p$-Laplacian Dirichlet problems on connected locally finite weighted graphs (`arXiv:2607.08405`),
formalized under standard Lean axioms.

## Main declarations

- **Graph weights, measures, metric balls, and inner radius**: `IsEdgeWeight`, `measureSet`,
  `graphBall`, `distToCompl`, `innerRadius`, `weightedAvg`, `posPart`.
- **Sequence norms and Dirichlet function space**: `lpNorm`, `linftyNorm`,
  `sum_mul_le_lpNorm_mul`, `dirichletSpace`, `dirichletSpaceEquiv`,
  `instFiniteDimensionalDirichletSpace`.
- **Geometric conditions `(G1)`–`(G3)`**: `HasBoundedGeometry`, `HasPolyVolumeGrowth`,
  `HasPolyVolumeGrowth.dim_unique`, `relEdgeBoundary`, `ballEdgeEnergy`, `HasRelIsoperimetry`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- Section 2.1: `IsEdgeWeight`, `measureSet`, `graphBall`,
  `distToCompl`, `innerRadius`, `weightedAvg`, `posPart`, and Mathlib's `Real.conjExponent`.
- Section 2.2: `lpNorm`, `linftyNorm`, `sum_mul_le_lpNorm_mul`, `dirichletSpace`,
  `dirichletSpaceEquiv`, `instFiniteDimensionalDirichletSpace`.
- Section 3.2 (`(G1)`–`(G3)` and `\label{rem-assumptions}`) and Section 5.2: `HasBoundedGeometry`,
  `HasPolyVolumeGrowth`, `HasPolyVolumeGrowth.dim_unique`, `relEdgeBoundary`, `ballEdgeEnergy`,
  `HasRelIsoperimetry`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

open WeightedGraph

/-! ### Graph Setting, Measures, Balls, and Elementary Quantities -/

section GraphSetting

variable {V : Type*}

/-- An edge weight `ω : V → V → ℝ` compatible with a simple graph `G` is nonnegative, symmetric,
and strictly positive precisely on edges of `G`. -/
def IsEdgeWeight (G : SimpleGraph V) (ω : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ ω x y) ∧ (∀ x y, ω x y = ω y x) ∧ (∀ x y, G.Adj x y ↔ 0 < ω x y)

lemma isEdgeWeight_def (G : SimpleGraph V) (ω : V → V → ℝ) :
    IsEdgeWeight G ω =
      ((∀ x y, 0 ≤ ω x y) ∧ (∀ x y, ω x y = ω y x) ∧ (∀ x y, G.Adj x y ↔ 0 < ω x y)) := by rfl

@[simp, grind =]
lemma isEdgeWeight_iff (G : SimpleGraph V) (ω : V → V → ℝ) :
    IsEdgeWeight G ω ↔
      (∀ x y, 0 ≤ ω x y) ∧ (∀ x y, ω x y = ω y x) ∧ (∀ x y, G.Adj x y ↔ 0 < ω x y) := Iff.rfl

section IsEdgeWeightAPI

variable {G : SimpleGraph V} {ω : V → V → ℝ}

lemma IsEdgeWeight.nonneg (hω : IsEdgeWeight G ω) (x y : V) : 0 ≤ ω x y := hω.1 x y
lemma IsEdgeWeight.symm (hω : IsEdgeWeight G ω) (x y : V) : ω x y = ω y x := hω.2.1 x y
lemma IsEdgeWeight.adj_iff (hω : IsEdgeWeight G ω) (x y : V) : G.Adj x y ↔ 0 < ω x y := hω.2.2 x y

lemma IsEdgeWeight.diag (hω : IsEdgeWeight G ω) (x : V) : ω x x = 0 := by
  refine le_antisymm (not_lt.mp fun h ↦ ?_) (hω.nonneg x x)
  exact G.loopless.irrefl x ((hω.adj_iff x x).mpr h)

lemma IsEdgeWeight.pos_of_adj (hω : IsEdgeWeight G ω) {x y : V} (hadj : G.Adj x y) :
    0 < ω x y :=
  (hω.adj_iff x y).mp hadj

lemma IsEdgeWeight.eq_zero_of_not_adj (hω : IsEdgeWeight G ω) {x y : V} (hn : ¬G.Adj x y) :
    ω x y = 0 :=
  le_antisymm (not_lt.mp fun h ↦ hn ((hω.adj_iff x y).mpr h)) (hω.nonneg x y)

/-- Every compatible edge weight `IsEdgeWeight G ω` satisfies `SimpleGraph.IsPosEdgeWeight G ω`. -/
theorem IsEdgeWeight.isPosEdgeWeight (hω : IsEdgeWeight G ω) : G.IsPosEdgeWeight ω :=
  ⟨fun _ _ hadj ↦ hω.pos_of_adj hadj, hω.symm⟩

/-- On a locally finite simple graph `G`, any compatible edge weight `ω` satisfies
`WeightedGraph.IsGraphWeight ω`. -/
theorem IsEdgeWeight.isGraphWeight [G.LocallyFinite] (hω : IsEdgeWeight G ω) : IsGraphWeight ω :=
  ⟨hω.nonneg, hω.symm, hω.diag, fun x ↦
    summable_of_ne_finset_zero (s := G.neighborFinset x) fun y hy ↦
      hω.eq_zero_of_not_adj fun hadj ↦ hy ((G.mem_neighborFinset x y).mpr hadj)⟩

/-- On a locally finite simple graph `G`, any compatible edge weight `ω` satisfies
`WeightedGraph.IsLocallyFiniteWeight ω`. -/
theorem IsEdgeWeight.isLocallyFiniteWeight [G.LocallyFinite] (hω : IsEdgeWeight G ω) :
    IsLocallyFiniteWeight ω := fun x ↦
  (G.neighborFinset x).finite_toSet.subset fun y hy ↦ by
    rw [Finset.mem_coe, G.mem_neighborFinset]
    exact (hω.adj_iff x y).mpr (lt_of_le_of_ne (hω.nonneg x y) (Ne.symm hy))

end IsEdgeWeightAPI

/-- The measure `μ(A) = ∑ x ∈ A, μ x` of a finite vertex set `A`. -/
def measureSet (μ : V → ℝ) (A : Finset V) : ℝ := ∑ x ∈ A, μ x

lemma measureSet_def (μ : V → ℝ) (A : Finset V) : measureSet μ A = ∑ x ∈ A, μ x := by rfl
@[simp] lemma measureSet_empty (μ : V → ℝ) : measureSet μ ∅ = 0 := by simp [measureSet_def]
@[simp] lemma measureSet_singleton (μ : V → ℝ) (x : V) : measureSet μ {x} = μ x := by
  simp [measureSet_def]
lemma measureSet_nonneg {μ : V → ℝ} {A : Finset V} (hμ : ∀ x ∈ A, 0 ≤ μ x) :
    0 ≤ measureSet μ A := Finset.sum_nonneg hμ
lemma measureSet_pos_of_nonempty {μ : V → ℝ} {A : Finset V} (hA : A.Nonempty)
    (hμ : ∀ x ∈ A, 0 < μ x) : 0 < measureSet μ A := Finset.sum_pos hμ hA
lemma measureSet_mono {μ : V → ℝ} {A B : Finset V} (hAB : A ⊆ B) (hμ : ∀ x ∈ B, 0 ≤ μ x) :
    measureSet μ A ≤ measureSet μ B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun x hx _ ↦ hμ x hx
lemma measureSet_sdiff [DecidableEq V] (μ : V → ℝ) {A B : Finset V} (hAB : A ⊆ B) :
    measureSet μ (B \ A) = measureSet μ B - measureSet μ A :=
  eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hAB)
lemma measureSet_union_disjoint [DecidableEq V] (μ : V → ℝ) {A B : Finset V}
    (hAB : Disjoint A B) : measureSet μ (A ∪ B) = measureSet μ A + measureSet μ B :=
  Finset.sum_union hAB

private lemma mem_metricBall_iff_exists_walk (G : SimpleGraph V) (x y : V) (r : ℕ) :
    y ∈ G.metricBall x r ↔ ∃ p : G.Walk x y, p.length ≤ r := by
  rw [SimpleGraph.mem_metricBall_iff, G.edist_eq_sInf]
  constructor
  · intro h
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := sInf_lt_iff.mp (lt_of_le_of_lt h (ENat.natCast_lt_natCast.mpr
      (Nat.lt_succ_self r)))
    exact ⟨p, Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hp)⟩
  · rintro ⟨p, hp⟩
    exact (sInf_le (s := Set.range fun q : G.Walk x y ↦ (q.length : ℕ∞)) ⟨p, rfl⟩).trans
      (ENat.natCast_le_natCast.mpr hp)

private lemma metricBall_succ_subset (G : SimpleGraph V) (x : V) (r : ℕ) :
    G.metricBall x (r + 1) ⊆ G.metricBall x r ∪ ⋃ u ∈ G.metricBall x r, G.neighborSet u := by
  intro y hy
  obtain ⟨p, hp⟩ := (mem_metricBall_iff_exists_walk G x y (r + 1)).mp hy
  cases p with
  | nil =>
    exact Or.inl (by simp [SimpleGraph.mem_metricBall_iff])
  | @cons _ u _ hxu q =>
    let p' := SimpleGraph.Walk.cons hxu q
    have hnp : ¬p'.Nil := by simp [p']
    have hlen : p'.dropLast.length ≤ r := by
      have hdl := SimpleGraph.Walk.length_dropLast p'
      have hp' : p'.length ≤ r + 1 := hp
      omega
    refine Or.inr (Set.mem_biUnion
      ((mem_metricBall_iff_exists_walk G x _ r).mpr ⟨p'.dropLast, hlen⟩) ?_)
    exact p'.adj_penultimate hnp

private lemma finite_metricBall (G : SimpleGraph V) [G.LocallyFinite] (x : V) (r : ℕ) :
    (G.metricBall x r).Finite := by
  induction r with
  | zero =>
    have h0 : G.metricBall x 0 = {x} := by
      ext y
      simp only [SimpleGraph.mem_metricBall_iff, Nat.cast_zero, nonpos_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff, Set.mem_singleton_iff]
      exact eq_comm
    rw [h0]
    exact Set.finite_singleton x
  | succ r ih =>
    refine (ih.union (ih.biUnion fun u _ ↦ ?_)).subset (metricBall_succ_subset G x r)
    simpa [SimpleGraph.coe_neighborFinset] using (G.neighborFinset u).finite_toSet

/-- The finite closed graph ball `{y ∈ V | d(x, y) ≤ R}` of radius `R : ℝ` centered at `x` in
a locally finite simple graph `G` (empty for `R < 0`). -/
noncomputable def graphBall (G : SimpleGraph V) [G.LocallyFinite] (x : V) (R : ℝ) : Finset V := by
  classical exact if 0 ≤ R then (finite_metricBall G x (Nat.floor R)).toFinset else ∅

private lemma graphBall_def (G : SimpleGraph V) [G.LocallyFinite] (x : V) (R : ℝ) :
    graphBall G x R = by
      classical exact if 0 ≤ R then (finite_metricBall G x (Nat.floor R)).toFinset else ∅ := by
  rfl

lemma mem_graphBall_iff_edist {G : SimpleGraph V} [G.LocallyFinite] {x y : V} {R : ℝ}
    (hR : 0 ≤ R) : y ∈ graphBall G x R ↔ G.edist x y ≤ Nat.floor R := by
  classical
  rw [graphBall_def]
  split_ifs
  rw [Set.Finite.mem_toFinset, SimpleGraph.mem_metricBall_iff]

@[simp, grind =]
lemma mem_graphBall_iff {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) {x y : V}
    {R : ℝ} (hR : 0 ≤ R) : y ∈ graphBall G x R ↔ (G.dist x y : ℝ) ≤ R := by
  rw [mem_graphBall_iff_edist hR, ← (hG x y).coe_dist_eq_edist, Nat.cast_le, Nat.le_floor_iff hR]

lemma self_mem_graphBall (G : SimpleGraph V) [G.LocallyFinite] (x : V) {R : ℝ} (hR : 0 ≤ R) :
    x ∈ graphBall G x R := by
  rw [mem_graphBall_iff_edist hR]
  simp

lemma graphBall_mono (G : SimpleGraph V) [G.LocallyFinite] (x : V) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    graphBall G x R₁ ⊆ graphBall G x R₂ := by
  intro y hy
  by_cases h1 : 0 ≤ R₁
  · have h2 : 0 ≤ R₂ := h1.trans h
    rw [mem_graphBall_iff_edist h2]
    rw [mem_graphBall_iff_edist h1] at hy
    exact hy.trans (ENat.natCast_le_natCast.mpr (Nat.floor_mono h))
  · classical
    rw [graphBall_def] at hy
    split_ifs at hy
    exact (Finset.notMem_empty y hy).elim

/-- Triangle-inequality containment: if `0 ≤ ρ ≤ R` and `z ∈ graphBall G x₀ R`, then
`graphBall G z ρ ⊆ graphBall G x₀ (2 * R)`. -/
theorem graphBall_subset_two_mul {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {x₀ z : V} {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) (hz : z ∈ graphBall G x₀ R) :
    graphBall G z ρ ⊆ graphBall G x₀ (2 * R) := by
  have hR : 0 ≤ R := hρ.trans hρR
  intro y hy
  rw [mem_graphBall_iff hG (by linarith)]
  have hxz : (G.dist x₀ z : ℝ) ≤ R := (mem_graphBall_iff hG hR).mp hz
  have hzy : (G.dist z y : ℝ) ≤ ρ := (mem_graphBall_iff hG hρ).mp hy
  have htri : (G.dist x₀ y : ℝ) ≤ (G.dist x₀ z : ℝ) + (G.dist z y : ℝ) := by
    exact_mod_cast hG.dist_triangle (u := x₀) (v := z) (w := y)
  linarith

/-- The combinatorial distance from a vertex `x` to the complement `V \ Ω` of a finite set `Ω`. -/
noncomputable def distToCompl (G : SimpleGraph V) (Ω : Finset V) (x : V) : ℕ :=
  sInf {d : ℕ | ∃ y, y ∉ Ω ∧ G.dist x y = d}

lemma distToCompl_def (G : SimpleGraph V) (Ω : Finset V) (x : V) :
    distToCompl G Ω x = sInf {d : ℕ | ∃ y, y ∉ Ω ∧ G.dist x y = d} := by rfl

/-- The inner radius `r_Ω = sup_{x ∈ Ω} d(x, V \ Ω)` of a finite vertex set `Ω`. -/
noncomputable def innerRadius (G : SimpleGraph V) (Ω : Finset V) : ℕ :=
  Ω.sup (distToCompl G Ω)

lemma innerRadius_def (G : SimpleGraph V) (Ω : Finset V) :
    innerRadius G Ω = Ω.sup (distToCompl G Ω) := by rfl

/-- On an infinite graph, every vertex `x` has a vertex `y ∉ Ω` attaining `distToCompl G Ω x`. -/
theorem exists_notMem_dist_eq_distToCompl [Infinite V] (G : SimpleGraph V) (Ω : Finset V)
    (x : V) : ∃ y, y ∉ Ω ∧ G.dist x y = distToCompl G Ω x := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset Ω
  rw [distToCompl_def]
  exact Nat.sInf_mem (s := {d : ℕ | ∃ y, y ∉ Ω ∧ G.dist x y = d}) ⟨G.dist x y, y, hy, rfl⟩

/-- On an infinite connected graph, every `x ∈ Ω` satisfies `1 ≤ distToCompl G Ω x`. -/
theorem one_le_distToCompl_of_mem [Infinite V] {G : SimpleGraph V} (hG : G.Connected)
    {Ω : Finset V} {x : V} (hx : x ∈ Ω) : 1 ≤ distToCompl G Ω x := by
  obtain ⟨y, hy, hdist⟩ := exists_notMem_dist_eq_distToCompl G Ω x
  rw [← hdist]
  exact hG.pos_dist_of_ne fun h ↦ hy (h ▸ hx)

/-- On an infinite connected graph, every nonempty finite set `Ω` satisfies
`1 ≤ innerRadius G Ω`. -/
theorem one_le_innerRadius [Infinite V] {G : SimpleGraph V} (hG : G.Connected) {Ω : Finset V}
    (hΩ : Ω.Nonempty) : 1 ≤ innerRadius G Ω := by
  obtain ⟨x, hx⟩ := hΩ
  rw [innerRadius_def]
  exact (one_le_distToCompl_of_mem hG hx).trans (Finset.le_sup hx)

lemma distToCompl_le_innerRadius (G : SimpleGraph V) {Ω : Finset V} {x : V} (hx : x ∈ Ω) :
    distToCompl G Ω x ≤ innerRadius G Ω := by
  rw [innerRadius_def]
  exact Finset.le_sup hx

/-- On an infinite graph, for any `x ∈ Ω` there exists `y ∉ Ω` with
`G.dist x y ≤ innerRadius G Ω`. -/
theorem exists_notMem_dist_le_innerRadius [Infinite V] (G : SimpleGraph V) {Ω : Finset V} {x : V}
    (hx : x ∈ Ω) : ∃ y, y ∉ Ω ∧ G.dist x y ≤ innerRadius G Ω := by
  obtain ⟨y, hy, hdist⟩ := exists_notMem_dist_eq_distToCompl G Ω x
  exact ⟨y, hy, hdist ▸ distToCompl_le_innerRadius G hx⟩

/-- The `μ`-weighted average `(∑ x ∈ A, μ x * u x) / μ(A)` of `u` over a finite set `A`. -/
noncomputable def weightedAvg (μ : V → ℝ) (A : Finset V) (u : V → ℝ) : ℝ :=
  (∑ x ∈ A, μ x * u x) / measureSet μ A

lemma weightedAvg_def (μ : V → ℝ) (A : Finset V) (u : V → ℝ) :
    weightedAvg μ A u = (∑ x ∈ A, μ x * u x) / measureSet μ A := by rfl
@[simp] lemma weightedAvg_empty (μ : V → ℝ) (u : V → ℝ) : weightedAvg μ ∅ u = 0 := by
  simp [weightedAvg_def]
@[simp] lemma weightedAvg_zero (μ : V → ℝ) (A : Finset V) : weightedAvg μ A 0 = 0 := by
  simp [weightedAvg_def]
lemma weightedAvg_const (μ : V → ℝ) {A : Finset V} (hμ : measureSet μ A ≠ 0) (c : ℝ) :
    weightedAvg μ A (fun _ ↦ c) = c := by
  rw [weightedAvg_def, ← Finset.sum_mul, ← measureSet_def, mul_div_cancel_left₀ c hμ]

/-- The positive part `s₊ = max s 0` of a real number `s`. -/
def posPart (s : ℝ) : ℝ := max s 0

lemma posPart_def (s : ℝ) : posPart s = max s 0 := by rfl
@[simp] lemma posPart_zero : posPart 0 = 0 := by simp [posPart_def]
lemma posPart_nonneg (s : ℝ) : 0 ≤ posPart s := le_max_right s 0
lemma le_posPart (s : ℝ) : s ≤ posPart s := le_max_left s 0
lemma posPart_eq_self {s : ℝ} (hs : 0 ≤ s) : posPart s = s := max_eq_left hs
lemma posPart_of_nonpos {s : ℝ} (hs : s ≤ 0) : posPart s = 0 := max_eq_right hs

private lemma conjExponent_gt_one {s : ℝ} (hs : 1 < s) : 1 < s.conjExponent :=
  (Real.HolderConjugate.conjExponent hs).symm.lt

private lemma inv_add_inv_conjExponent {s : ℝ} (hs : 1 < s) : 1 / s + 1 / s.conjExponent = 1 := by
  simpa only [one_div] using (Real.HolderConjugate.conjExponent hs).inv_add_inv_eq_one

end GraphSetting

/-! ### Sequence Norms and Dirichlet Function Space -/

section FunctionSpaces

variable {V : Type*}

/-- The weighted `ℓ^q(A, μ)` norm `(∑ x ∈ A, μ x * |u x| ^ q) ^ (1 / q)`. -/
noncomputable def lpNorm (μ : V → ℝ) (A : Finset V) (q : ℝ) (u : V → ℝ) : ℝ :=
  (∑ x ∈ A, μ x * |u x| ^ q) ^ (1 / q)

lemma lpNorm_def (μ : V → ℝ) (A : Finset V) (q : ℝ) (u : V → ℝ) :
    lpNorm μ A q u = (∑ x ∈ A, μ x * |u x| ^ q) ^ (1 / q) := by rfl

lemma lpNorm_congr {μ : V → ℝ} {A : Finset V} {q : ℝ} {u₁ u₂ : V → ℝ}
    (h : ∀ x ∈ A, u₁ x = u₂ x) : lpNorm μ A q u₁ = lpNorm μ A q u₂ := by
  rw [lpNorm_def, lpNorm_def]
  exact congrArg (· ^ (1 / q)) (Finset.sum_congr rfl fun x hx ↦ by rw [h x hx])

lemma lpNorm_nonneg {μ : V → ℝ} {A : Finset V} (hμ : ∀ x ∈ A, 0 ≤ μ x) (q : ℝ) (u : V → ℝ) :
    0 ≤ lpNorm μ A q u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x hx ↦
    mul_nonneg (hμ x hx) (Real.rpow_nonneg (abs_nonneg _) _)) _

lemma lpNorm_rpow {μ : V → ℝ} {A : Finset V} {q : ℝ} (hq : 0 < q) (hμ : ∀ x ∈ A, 0 ≤ μ x)
    (u : V → ℝ) : lpNorm μ A q u ^ q = ∑ x ∈ A, μ x * |u x| ^ q := by
  rw [lpNorm_def, ← Real.rpow_mul (Finset.sum_nonneg fun x hx ↦
    mul_nonneg (hμ x hx) (Real.rpow_nonneg (abs_nonneg _) _)), one_div_mul_cancel hq.ne',
    Real.rpow_one]

lemma lpNorm_pos_of_ne_zero {μ : V → ℝ} {A : Finset V} {q : ℝ} (hq : 0 < q)
    (hμ : ∀ x ∈ A, 0 < μ x) {u : V → ℝ} (hu : ∃ x ∈ A, u x ≠ 0) : 0 < lpNorm μ A q u := by
  obtain ⟨x, hx, hux⟩ := hu
  have hterm : 0 < μ x * |u x| ^ q :=
    mul_pos (hμ x hx) (Real.rpow_pos_of_pos (abs_pos.mpr hux) q)
  have hsum : 0 < ∑ y ∈ A, μ y * |u y| ^ q :=
    lt_of_lt_of_le hterm (Finset.single_le_sum (fun y hy ↦
      mul_nonneg (hμ y hy).le (Real.rpow_nonneg (abs_nonneg _) _)) hx)
  refine lt_of_le_of_ne (lpNorm_nonneg (fun y hy ↦ (hμ y hy).le) q u) fun h0 ↦ ?_
  have hr := lpNorm_rpow hq (fun y hy ↦ (hμ y hy).le) u
  rw [← h0, Real.zero_rpow hq.ne'] at hr
  linarith

lemma lpNorm_smul {μ : V → ℝ} {A : Finset V} {q : ℝ} (hq : 0 < q) (hμ : ∀ x ∈ A, 0 ≤ μ x)
    (c : ℝ) (u : V → ℝ) : lpNorm μ A q (c • u) = |c| * lpNorm μ A q u := by
  have hsum_nn : 0 ≤ ∑ x ∈ A, μ x * |u x| ^ q :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (hμ x hx) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [lpNorm_def, lpNorm_def]
  have hsum : ∑ x ∈ A, μ x * |(c • u) x| ^ q = |c| ^ q * ∑ x ∈ A, μ x * |u x| ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    ring
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) q) hsum_nn,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hq.ne', Real.rpow_one]

/-- The supremum norm `‖u‖_{ℓ^∞(A)} = sup_{x ∈ A} |u x|` on a finite set `A`. -/
noncomputable def linftyNorm (A : Finset V) (u : V → ℝ) : ℝ :=
  sSup ((fun x ↦ |u x|) '' (A : Set V))

lemma linftyNorm_def (A : Finset V) (u : V → ℝ) :
    linftyNorm A u = sSup ((fun x ↦ |u x|) '' (A : Set V)) := by rfl
@[simp] lemma linftyNorm_empty (u : V → ℝ) : linftyNorm ∅ u = 0 := by simp [linftyNorm_def]

lemma linftyNorm_nonneg (A : Finset V) (u : V → ℝ) : 0 ≤ linftyNorm A u := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rw [linftyNorm_def]
    exact le_trans (abs_nonneg (u x)) (le_csSup (A.finite_toSet.image _).bddAbove ⟨x, hx, rfl⟩)

lemma linftyNorm_eq_sup' {A : Finset V} (hA : A.Nonempty) (u : V → ℝ) :
    linftyNorm A u = A.sup' hA (fun x ↦ |u x|) := by
  rw [linftyNorm_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ hA) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.le_sup' (fun y ↦ |u y|) hx
  · exact Finset.sup'_le hA _ fun x hx ↦ le_csSup (A.finite_toSet.image _).bddAbove ⟨x, hx, rfl⟩

lemma abs_le_linftyNorm {A : Finset V} {u : V → ℝ} {x : V} (hx : x ∈ A) :
    |u x| ≤ linftyNorm A u := by
  rw [linftyNorm_def]
  exact le_csSup (A.finite_toSet.image _).bddAbove ⟨x, hx, rfl⟩

lemma exists_abs_eq_linftyNorm {A : Finset V} (hA : A.Nonempty) (u : V → ℝ) :
    ∃ x ∈ A, |u x| = linftyNorm A u := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup' hA (fun y ↦ |u y|)
  exact ⟨x, hx, hmax.symm.trans (linftyNorm_eq_sup' hA u).symm⟩

/-- Weighted Hölder inequality on a finite set `A` with respect to nonnegative weight `μ`. -/
theorem sum_mul_le_lpNorm_mul {μ : V → ℝ} {A : Finset V} {s : ℝ} (hs : 1 < s)
    (hμ : ∀ x, 0 ≤ μ x) {f g : V → ℝ} (hf : ∀ x ∈ A, 0 ≤ f x) (hg : ∀ x ∈ A, 0 ≤ g x) :
    ∑ x ∈ A, μ x * f x * g x ≤ lpNorm μ A s f * lpNorm μ A s.conjExponent g := by
  have hst : s.HolderConjugate s.conjExponent := Real.HolderConjugate.conjExponent hs
  let F : V → ℝ := fun x ↦ μ x ^ (1 / s) * f x
  let G : V → ℝ := fun x ↦ μ x ^ (1 / s.conjExponent) * g x
  have hF : ∀ x ∈ A, 0 ≤ F x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (hμ x) _) (hf x hx)
  have hG : ∀ x ∈ A, 0 ≤ G x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (hμ x) _) (hg x hx)
  have hFG : ∑ x ∈ A, μ x * f x * g x = ∑ x ∈ A, F x * G x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hexp : 1 / s + 1 / s.conjExponent = 1 := inv_add_inv_conjExponent hs
    calc μ x * f x * g x = μ x ^ (1 / s + 1 / s.conjExponent) * f x * g x := by
          rw [hexp, Real.rpow_one]
      _ = (μ x ^ (1 / s) * μ x ^ (1 / s.conjExponent)) * f x * g x := by
          rw [Real.rpow_add' (hμ x) (by rw [hexp]; norm_num)]
      _ = F x * G x := by dsimp only [F, G]; ring
  have hLp : ∑ x ∈ A, F x ^ s = ∑ x ∈ A, μ x * |f x| ^ s := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    dsimp only [F]
    rw [Real.mul_rpow (Real.rpow_nonneg (hμ x) _) (hf x hx), ← Real.rpow_mul (hμ x),
      one_div_mul_cancel hst.ne_zero, Real.rpow_one, abs_of_nonneg (hf x hx)]
  have hLq : ∑ x ∈ A, G x ^ s.conjExponent = ∑ x ∈ A, μ x * |g x| ^ s.conjExponent := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    dsimp only [G]
    rw [Real.mul_rpow (Real.rpow_nonneg (hμ x) _) (hg x hx), ← Real.rpow_mul (hμ x),
      one_div_mul_cancel hst.symm.ne_zero, Real.rpow_one, abs_of_nonneg (hg x hx)]
  rw [hFG, lpNorm_def, lpNorm_def, ← hLp, ← hLq]
  exact Real.inner_le_Lp_mul_Lq_of_nonneg A hst hF hG

/-- The finite-dimensional Dirichlet function space `X_V(Ω) = {u : V → ℝ | ∀ x ∉ Ω, u x = 0}`. -/
@[expose] def dirichletSpace (V : Type*) (Ω : Finset V) : Submodule ℝ (V → ℝ) where
  carrier := {u : V → ℝ | ∀ x, x ∉ Ω → u x = 0}
  add_mem' hu hv x hx := by simp [hu x hx, hv x hx]
  zero_mem' _ _ := rfl
  smul_mem' c _ hu x hx := by simp [hu x hx]

@[simp, grind =]
lemma mem_dirichletSpace_iff {Ω : Finset V} {u : V → ℝ} :
    u ∈ dirichletSpace V Ω ↔ ∀ x, x ∉ Ω → u x = 0 := Iff.rfl

lemma single_mem_dirichletSpace [DecidableEq V] {Ω : Finset V} {x : V} (hx : x ∈ Ω) (c : ℝ) :
    Pi.single x c ∈ dirichletSpace V Ω := by
  intro y hy
  have hne : y ≠ x := fun h ↦ hy (h ▸ hx)
  simp [hne]

/-- Linear equivalence between `dirichletSpace V Ω` and functions `Ω → ℝ`. -/
noncomputable def dirichletSpaceEquiv (Ω : Finset V) : dirichletSpace V Ω ≃ₗ[ℝ] (Ω → ℝ) := by
  classical
  exact
    { toFun := fun u x ↦ (u : V → ℝ) x.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ ⟨fun x ↦ if hx : x ∈ Ω then v ⟨x, hx⟩ else 0, fun _ hx ↦ by simp [hx]⟩
      left_inv := fun u ↦ by
        ext x
        by_cases hx : x ∈ Ω
        · simp [hx]
        · simp [hx, (mem_dirichletSpace_iff.mp u.2) x hx]
      right_inv := fun v ↦ by ext ⟨x, hx⟩; simp [hx] }

@[simp] lemma dirichletSpaceEquiv_apply (Ω : Finset V) (u : dirichletSpace V Ω) (x : Ω) :
    dirichletSpaceEquiv Ω u x = (u : V → ℝ) x.1 := by rfl
@[simp] lemma dirichletSpaceEquiv_symm_apply_coe (Ω : Finset V) (v : Ω → ℝ) (x : Ω) :
    ((dirichletSpaceEquiv Ω).symm v : V → ℝ) x.1 = v x := by
  have h := congrFun ((dirichletSpaceEquiv Ω).right_inv v) x
  simpa [dirichletSpaceEquiv_apply] using h
lemma dirichletSpaceEquiv_symm_apply_of_mem (Ω : Finset V) (v : Ω → ℝ) {x : V} (hx : x ∈ Ω) :
    ((dirichletSpaceEquiv Ω).symm v : V → ℝ) x = v ⟨x, hx⟩ :=
  dirichletSpaceEquiv_symm_apply_coe Ω v ⟨x, hx⟩
lemma dirichletSpaceEquiv_symm_apply_of_notMem (Ω : Finset V) (v : Ω → ℝ) {x : V} (hx : x ∉ Ω) :
    ((dirichletSpaceEquiv Ω).symm v : V → ℝ) x = 0 :=
  mem_dirichletSpace_iff.mp ((dirichletSpaceEquiv Ω).symm v).2 x hx

/-- `dirichletSpace V Ω` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalDirichletSpace (V : Type*) (Ω : Finset V) :
    FiniteDimensional ℝ (dirichletSpace V Ω) := (dirichletSpaceEquiv Ω).symm.finiteDimensional

end FunctionSpaces

/-! ### Geometric Conditions `(G1)`–`(G3)` -/

section GeometricConditions

variable {V : Type*}

/-- Bounded geometry `(G1)`: `C₀ ≥ 1`, `C₀⁻¹ ≤ μ(x) ≤ C₀`, `C₀⁻¹ ≤ ω_{xy} ≤ C₀` on edges
`x ~ y`, and `deg(x) ≤ C₀`. -/
def HasBoundedGeometry (G : SimpleGraph V) [G.LocallyFinite] (ω : V → V → ℝ) (μ : V → ℝ)
    (C₀ : ℝ) : Prop :=
  1 ≤ C₀ ∧ (∀ x, C₀⁻¹ ≤ μ x ∧ μ x ≤ C₀) ∧
    (∀ x y, G.Adj x y → C₀⁻¹ ≤ ω x y ∧ ω x y ≤ C₀) ∧ (∀ x, (G.degree x : ℝ) ≤ C₀)

lemma hasBoundedGeometry_def (G : SimpleGraph V) [G.LocallyFinite] (ω : V → V → ℝ) (μ : V → ℝ)
    (C₀ : ℝ) :
    HasBoundedGeometry G ω μ C₀ =
      (1 ≤ C₀ ∧ (∀ x, C₀⁻¹ ≤ μ x ∧ μ x ≤ C₀) ∧
        (∀ x y, G.Adj x y → C₀⁻¹ ≤ ω x y ∧ ω x y ≤ C₀) ∧ (∀ x, (G.degree x : ℝ) ≤ C₀)) := by rfl

@[simp, grind =]
lemma hasBoundedGeometry_iff (G : SimpleGraph V) [G.LocallyFinite] (ω : V → V → ℝ) (μ : V → ℝ)
    (C₀ : ℝ) :
    HasBoundedGeometry G ω μ C₀ ↔
      1 ≤ C₀ ∧ (∀ x, C₀⁻¹ ≤ μ x ∧ μ x ≤ C₀) ∧
        (∀ x y, G.Adj x y → C₀⁻¹ ≤ ω x y ∧ ω x y ≤ C₀) ∧ (∀ x, (G.degree x : ℝ) ≤ C₀) := Iff.rfl

section BoundedGeometryAPI

variable {G : SimpleGraph V} [G.LocallyFinite] {ω : V → V → ℝ} {μ : V → ℝ} {C₀ : ℝ}

lemma HasBoundedGeometry.one_le (h : HasBoundedGeometry G ω μ C₀) : 1 ≤ C₀ := h.1
lemma HasBoundedGeometry.pos (h : HasBoundedGeometry G ω μ C₀) : 0 < C₀ :=
  zero_lt_one.trans_le h.one_le
lemma HasBoundedGeometry.inv_le_measure (h : HasBoundedGeometry G ω μ C₀) (x : V) :
    C₀⁻¹ ≤ μ x := (h.2.1 x).1
lemma HasBoundedGeometry.measure_le (h : HasBoundedGeometry G ω μ C₀) (x : V) : μ x ≤ C₀ :=
  (h.2.1 x).2
lemma HasBoundedGeometry.measure_pos (h : HasBoundedGeometry G ω μ C₀) (x : V) : 0 < μ x :=
  (inv_pos.mpr h.pos).trans_le (h.inv_le_measure x)
lemma HasBoundedGeometry.inv_le_weight (h : HasBoundedGeometry G ω μ C₀) {x y : V}
    (hadj : G.Adj x y) : C₀⁻¹ ≤ ω x y := (h.2.2.1 x y hadj).1
lemma HasBoundedGeometry.weight_le (h : HasBoundedGeometry G ω μ C₀) {x y : V}
    (hadj : G.Adj x y) : ω x y ≤ C₀ := (h.2.2.1 x y hadj).2
lemma HasBoundedGeometry.degree_le (h : HasBoundedGeometry G ω μ C₀) (x : V) :
    (G.degree x : ℝ) ≤ C₀ := h.2.2.2 x

end BoundedGeometryAPI

/-- Two-sided polynomial volume growth `(G2)`: `D > 1`, `C₁ ≥ 1`, and
`C₁⁻¹ R^D ≤ μ(B(x, R)) ≤ C₁ R^D` for all `x ∈ V` and `R ≥ 1`. -/
def HasPolyVolumeGrowth (G : SimpleGraph V) [G.LocallyFinite] (μ : V → ℝ) (D C₁ : ℝ) : Prop :=
  1 < D ∧ 1 ≤ C₁ ∧
    ∀ x : V, ∀ R : ℝ, 1 ≤ R →
      C₁⁻¹ * R ^ D ≤ measureSet μ (graphBall G x R) ∧
        measureSet μ (graphBall G x R) ≤ C₁ * R ^ D

lemma hasPolyVolumeGrowth_def (G : SimpleGraph V) [G.LocallyFinite] (μ : V → ℝ) (D C₁ : ℝ) :
    HasPolyVolumeGrowth G μ D C₁ =
      (1 < D ∧ 1 ≤ C₁ ∧
        ∀ x : V, ∀ R : ℝ, 1 ≤ R →
          C₁⁻¹ * R ^ D ≤ measureSet μ (graphBall G x R) ∧
            measureSet μ (graphBall G x R) ≤ C₁ * R ^ D) := by rfl

@[simp, grind =]
lemma hasPolyVolumeGrowth_iff (G : SimpleGraph V) [G.LocallyFinite] (μ : V → ℝ) (D C₁ : ℝ) :
    HasPolyVolumeGrowth G μ D C₁ ↔
      1 < D ∧ 1 ≤ C₁ ∧
        ∀ x : V, ∀ R : ℝ, 1 ≤ R →
          C₁⁻¹ * R ^ D ≤ measureSet μ (graphBall G x R) ∧
            measureSet μ (graphBall G x R) ≤ C₁ * R ^ D := Iff.rfl

section PolyVolumeGrowthAPI

variable {G : SimpleGraph V} [G.LocallyFinite] {μ : V → ℝ} {D C₁ : ℝ}

lemma HasPolyVolumeGrowth.one_lt_dim (h : HasPolyVolumeGrowth G μ D C₁) : 1 < D := h.1
lemma HasPolyVolumeGrowth.one_le (h : HasPolyVolumeGrowth G μ D C₁) : 1 ≤ C₁ := h.2.1
lemma HasPolyVolumeGrowth.inv_mul_le_measureSet (h : HasPolyVolumeGrowth G μ D C₁) (x : V)
    {R : ℝ} (hR : 1 ≤ R) : C₁⁻¹ * R ^ D ≤ measureSet μ (graphBall G x R) := (h.2.2 x R hR).1
lemma HasPolyVolumeGrowth.measureSet_le (h : HasPolyVolumeGrowth G μ D C₁) (x : V)
    {R : ℝ} (hR : 1 ≤ R) : measureSet μ (graphBall G x R) ≤ C₁ * R ^ D := (h.2.2 x R hR).2

private lemma dim_le_of_polyVolumeGrowth [Nonempty V] {D₁ C₁ D₂ C₂ : ℝ}
    (h₁ : HasPolyVolumeGrowth G μ D₁ C₁) (h₂ : HasPolyVolumeGrowth G μ D₂ C₂) : D₁ ≤ D₂ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x⟩ := ‹Nonempty V›
  have hdiff : 0 < D₁ - D₂ := sub_pos.mpr hlt
  have hC₁ : 0 < C₁ := zero_lt_one.trans_le h₁.one_le
  have hC₂ : 0 < C₂ := zero_lt_one.trans_le h₂.one_le
  let K : ℝ := C₁ * C₂ + 1
  have hK : 0 < K := by positivity
  let R : ℝ := max 1 (K ^ (1 / (D₁ - D₂)))
  have hR : 1 ≤ R := le_max_left 1 _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hle : C₁⁻¹ * R ^ D₁ ≤ C₂ * R ^ D₂ :=
    (h₁.inv_mul_le_measureSet x hR).trans (h₂.measureSet_le x hR)
  have hmul : R ^ (D₁ - D₂) ≤ C₁ * C₂ := by
    have h1 : R ^ D₁ ≤ (C₁ * C₂) * R ^ D₂ := by
      have hm := mul_le_mul_of_nonneg_left hle hC₁.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC₁.ne', one_mul, ← mul_assoc] at hm
    rw [Real.rpow_sub hR_pos]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hR_pos D₂)).mpr h1
  have hge : K ≤ R ^ (D₁ - D₂) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hK.le (1 / (D₁ - D₂)))
      (le_max_right 1 (K ^ (1 / (D₁ - D₂)))) hdiff.le
    rwa [← Real.rpow_mul hK.le, one_div_mul_cancel hdiff.ne', Real.rpow_one] at hpow
  dsimp only [K] at hge
  linarith

/-- On any nonempty vertex set, the polynomial volume-growth exponent `D` in `(G2)` is uniquely
determined. -/
theorem HasPolyVolumeGrowth.dim_unique [Nonempty V] {D₁ C₁ D₂ C₂ : ℝ}
    (h₁ : HasPolyVolumeGrowth G μ D₁ C₁) (h₂ : HasPolyVolumeGrowth G μ D₂ C₂) : D₁ = D₂ :=
  le_antisymm (dim_le_of_polyVolumeGrowth h₁ h₂) (dim_le_of_polyVolumeGrowth h₂ h₁)

end PolyVolumeGrowthAPI

/-- The relative weighted edge boundary `ω(∂_B A) = ∑_{x ∈ A, y ∈ B \ A, y ~ x} ω_{xy}` of
a subset `A` inside `B`. -/
noncomputable def relEdgeBoundary (G : SimpleGraph V) (ω : V → V → ℝ)
    (B A : Finset V) : ℝ := by
  classical exact ∑ x ∈ A, ∑ y ∈ (B \ A).filter (G.Adj x), ω x y

lemma relEdgeBoundary_def (G : SimpleGraph V) (ω : V → V → ℝ)
    (B A : Finset V) :
    relEdgeBoundary G ω B A =
      by classical exact ∑ x ∈ A, ∑ y ∈ (B \ A).filter (G.Adj x), ω x y := by rfl

lemma relEdgeBoundary_eq_sum (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (ω : V → V → ℝ) (B A : Finset V) :
    relEdgeBoundary G ω B A = ∑ x ∈ A, ∑ y ∈ (B \ A).filter (G.Adj x), ω x y := by
  classical
  rw [relEdgeBoundary_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext y; simp

lemma relEdgeBoundary_nonneg (G : SimpleGraph V) {ω : V → V → ℝ}
    (hω : ∀ x y, 0 ≤ ω x y) (B A : Finset V) : 0 ≤ relEdgeBoundary G ω B A := by
  classical
  rw [relEdgeBoundary_eq_sum]
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hω x y

/-- The local weighted `p`-energy `∑_{x ∈ B} ∑_{y ∈ B, y ~ x} ω_{xy} |u(y) - u(x)|^p` over
oriented adjacent pairs inside a finite vertex set `B`. -/
noncomputable def ballEdgeEnergy (G : SimpleGraph V) (ω : V → V → ℝ) (p : ℝ)
    (B : Finset V) (u : V → ℝ) : ℝ := by
  classical exact ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |u y - u x| ^ p

lemma ballEdgeEnergy_def (G : SimpleGraph V) (ω : V → V → ℝ) (p : ℝ)
    (B : Finset V) (u : V → ℝ) :
    ballEdgeEnergy G ω p B u =
      by classical exact ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |u y - u x| ^ p := by rfl

lemma ballEdgeEnergy_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → V → ℝ) (p : ℝ) (B : Finset V) (u : V → ℝ) :
    ballEdgeEnergy G ω p B u = ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |u y - u x| ^ p := by
  classical
  rw [ballEdgeEnergy_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext y; simp

lemma ballEdgeEnergy_nonneg (G : SimpleGraph V) {ω : V → V → ℝ} {B : Finset V}
    (hω : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → 0 ≤ ω x y) (p : ℝ) (u : V → ℝ) :
    0 ≤ ballEdgeEnergy G ω p B u := by
  classical
  rw [ballEdgeEnergy_eq_sum]
  exact Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦
    mul_nonneg (hω x hx y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
      (Real.rpow_nonneg (abs_nonneg _) p)

/-- Relative isoperimetric inequality in balls `(G3)`: `C₂ ≥ 1` and for every `x₀ ∈ V`, `R ≥ 1`,
and `A ⊆ B(x₀, R)`, `min (μ(A)) (μ(B(x₀, R) \ A)) ≤ C₂ R ω(∂_{B(x₀, R)} A)`. -/
def HasRelIsoperimetry (G : SimpleGraph V) [G.LocallyFinite] (ω : V → V → ℝ) (μ : V → ℝ)
    (C₂ : ℝ) : Prop := by
  classical
  exact 1 ≤ C₂ ∧ ∀ (x₀ : V) (R : ℝ), 1 ≤ R → ∀ A : Finset V, A ⊆ graphBall G x₀ R →
    min (measureSet μ A) (measureSet μ (graphBall G x₀ R \ A)) ≤
      C₂ * R * relEdgeBoundary G ω (graphBall G x₀ R) A

lemma hasRelIsoperimetry_def (G : SimpleGraph V) [G.LocallyFinite] (ω : V → V → ℝ) (μ : V → ℝ)
    (C₂ : ℝ) :
    HasRelIsoperimetry G ω μ C₂ =
      (by classical
        exact 1 ≤ C₂ ∧ ∀ (x₀ : V) (R : ℝ), 1 ≤ R → ∀ A : Finset V, A ⊆ graphBall G x₀ R →
          min (measureSet μ A) (measureSet μ (graphBall G x₀ R \ A)) ≤
            C₂ * R * relEdgeBoundary G ω (graphBall G x₀ R) A) := by rfl

@[simp, grind =]
lemma hasRelIsoperimetry_iff [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (ω : V → V → ℝ) (μ : V → ℝ) (C₂ : ℝ) :
    HasRelIsoperimetry G ω μ C₂ ↔
      1 ≤ C₂ ∧ ∀ (x₀ : V) (R : ℝ), 1 ≤ R → ∀ A : Finset V, A ⊆ graphBall G x₀ R →
        min (measureSet μ A) (measureSet μ (graphBall G x₀ R \ A)) ≤
          C₂ * R * relEdgeBoundary G ω (graphBall G x₀ R) A := by
  rw [hasRelIsoperimetry_def]
  refine and_congr Iff.rfl (forall_congr' fun x₀ ↦ forall_congr' fun R ↦
    forall_congr' fun _ ↦ forall_congr' fun A ↦ forall_congr' fun _ ↦ ?_)
  convert Iff.rfl

section RelIsoperimetryAPI

variable {G : SimpleGraph V} [G.LocallyFinite] {ω : V → V → ℝ} {μ : V → ℝ} {C₂ : ℝ}

lemma HasRelIsoperimetry.one_le (h : HasRelIsoperimetry G ω μ C₂) : 1 ≤ C₂ := by
  classical exact (hasRelIsoperimetry_iff G ω μ C₂).mp h |>.1
lemma HasRelIsoperimetry.min_measureSet_le [DecidableEq V] (h : HasRelIsoperimetry G ω μ C₂)
    {x₀ : V} {R : ℝ} (hR : 1 ≤ R) {A : Finset V} (hA : A ⊆ graphBall G x₀ R) :
    min (measureSet μ A) (measureSet μ (graphBall G x₀ R \ A)) ≤
      C₂ * R * relEdgeBoundary G ω (graphBall G x₀ R) A :=
  ((hasRelIsoperimetry_iff G ω μ C₂).mp h).2 x₀ R hR A hA

end RelIsoperimetryAPI

end GeometricConditions

end Papers.arxiv_2607_08405
