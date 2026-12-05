module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bon A Koo, Edward Ju,
   "Occupation-condensation transition of a sublinearly vertex-reinforced random walk on regular
   tree", arXiv:2607.16971 (v1), https://arxiv.org/abs/2607.16971v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.BiasedTreeWalk.Conductance
public import PaperLib.Probability.RandomWalk.BiasedTreeWalk.Conjectures
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Process.MarkovChain

/-!
# Sublinearly Vertex-Reinforced Random Walk on Regular Trees: Model and Observables

Formalization of the sublinearly vertex-reinforced random walk (VRRW) model and pathwise /
ensemble observables on the rooted $b$-ary tree $T_b$ ($b \ge 1$) from Bon A. Koo and Edward Ju,
*"Occupation-condensation transition of a sublinearly vertex-reinforced random walk on regular
tree"* (`arXiv:2607.16971v1`, Sections 2 and 6), under standard Lean axioms:

1. **Rooted $b$-ary tree $T_b$ ($b \ge 1$)**: `TreeVertex`, `rootedTree`, `treeRoot`,
   `vertexDepth`, root degree `treeDegree_root` ($= b$), non-root degree `treeDegree_ne_root`
   ($= b + 1$), and degree positivity `treeDegree_pos` (including $b = 1$).
2. **Sublinear reinforcement weight**: `sublinearWeight β a n = 1 + β * (n : ℝ) ^ a` for
   $\beta \ge 0$, with `sublinearWeight_zero`, `sublinearWeight_pos`, `monotone_sublinearWeight`,
   and `sublinearWeight_beta_zero`.
3. **Trajectory measure and step law**: `sublinearTreeVRRW`,
   `instIsProbabilityMeasureSublinearTreeVRRW`, `sublinearTreeVRRW_condDistrib`,
   `sublinearTreeVRRW_step_prob`, reduction to `markovChainLaw` at $\beta = 0$
   (`sublinearTreeVRRW_beta_zero_eq_markovChainLaw`), and `ae_isWalk_sublinearTreeVRRW`.
4. **Spreading, condensation, and order parameters**:
   - `treeVisitCount`, `treeVisitedFinset`, `treeRange`, `treeMaxVisitCount`,
     `treeCondensateFraction`, `visitedFinset_ancestor_closed`, and `treeMaxDepth`
     (`treeMaxDepth_le_time`, `monotone_treeMaxDepth`, `treeMaxDepth_add_one_le_treeRange`).
   - Range–condensate separation (`one_lt_treeRange_mul_treeCondensateFraction`,
     `inv_treeRange_le_treeCondensateFraction`,
     `tendsto_treeRange_atTop_of_tendsto_condensateFraction_zero`) and the explicit witness
     `exists_condensed_log_range_schedule` ($m_1(t) \to 1/2$, $R(t) / \log t \to (\log 2)^{-1}$).
   - `olsRangeExponent` (`olsRangeExponent_affine`), `logRangeOlsExponent`
     (`logRangeOlsExponent_powerLaw`), `condensateSusceptibility`, and `binderCumulant`
     (`binderCumulant_const`, `binderCumulant_bimodal`, `binderCumulant_le_two_thirds`).

## Source correspondence

- `main.tex` (`\label{sec:model}`, and `\label{sec:order}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder PaperLib ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2607_16971

/-! ### 1. Rooted `b`-ary Tree `T_b` -/

section RootedTree

/-- Vertex type of the rooted `b`-ary tree `T_b`: finite words over `Fin b`. -/
abbrev TreeVertex (b : ℕ) := SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b)

/-- The rooted `b`-ary tree `T_b` (`SimpleGraph.homogeneousTree b`). -/
def rootedTree (b : ℕ) : SimpleGraph (TreeVertex b) := SimpleGraph.homogeneousTree b
/-- Definitional expansion of `rootedTree`. -/
theorem rootedTree_def (b : ℕ) : rootedTree b = SimpleGraph.homogeneousTree b := rfl
/-- `rootedTree b` is a tree. -/
theorem isTree_rootedTree (b : ℕ) : (rootedTree b).IsTree := SimpleGraph.isTree_homogeneousTree b
/-- `rootedTree b` is locally finite. -/
noncomputable instance instLocallyFiniteRootedTree (b : ℕ) : (rootedTree b).LocallyFinite :=
  SimpleGraph.instLocallyFiniteHomogeneousTree b

/-- The distinguished root vertex `[]` of `T_b`. -/
def treeRoot (b : ℕ) : TreeVertex b := SimpleGraph.SphericallySymmetricVertex.root (fun _ : ℕ ↦ b)
/-- Definitional expansion of `treeRoot`. -/
theorem treeRoot_def (b : ℕ) :
    treeRoot b = SimpleGraph.SphericallySymmetricVertex.root (fun _ : ℕ ↦ b) := rfl

scoped instance instNonemptySphericallySymmetricVertexConst (b : ℕ) :
    Nonempty (SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b)) := ⟨treeRoot b⟩

/-- Depth (graph distance from `treeRoot b`) of a vertex `v` in `T_b`. -/
def vertexDepth {b : ℕ} (v : TreeVertex b) : ℕ := v.1.length
/-- Definitional expansion of `vertexDepth`. -/
theorem vertexDepth_def {b} (v : TreeVertex b) : vertexDepth v = v.1.length := rfl
/-- The root vertex has depth `0`. -/
@[simp, grind =] theorem vertexDepth_root (b : ℕ) : vertexDepth (treeRoot b) = 0 := rfl
/-- Appending a child index increases `vertexDepth` by `1`. -/
@[simp, grind =] theorem vertexDepth_snoc {b} (v : TreeVertex b) (k : ℕ) (hk : k < b) :
    vertexDepth (v.snoc k hk) = vertexDepth v + 1 := by simp [vertexDepth_def]
/-- `vertexDepth v` equals the graph distance `(rootedTree b).dist (treeRoot b) v`. -/
theorem vertexDepth_eq_dist {b : ℕ} (v : TreeVertex b) :
    vertexDepth v = (rootedTree b).dist (treeRoot b) v :=
  (SimpleGraph.dist_root_sphericallySymmetricTree (fun _ : ℕ ↦ b) v).symm

/-- Parent-child characterization of adjacency in `rootedTree b`. -/
theorem rootedTree_adj_iff_parent {b : ℕ} {u v : TreeVertex b} :
    (rootedTree b).Adj u v ↔
      (v ≠ treeRoot b ∧ v.parent = u) ∨ (u ≠ treeRoot b ∧ u.parent = v) := by
  rw [rootedTree_def, SimpleGraph.homogeneousTree_def, SimpleGraph.sphericallySymmetricTree_adj]
  exact or_congr (SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff (deg := fun _ : ℕ ↦ b))
    (SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff (deg := fun _ : ℕ ↦ b))

/-- Decidable adjacency relation on `rootedTree b`. -/
instance instDecidableRelRootedTreeAdj (b : ℕ) : DecidableRel (rootedTree b).Adj :=
  fun u v ↦ decidable_of_iff _ (rootedTree_adj_iff_parent (u := u) (v := v)).symm

private def treeChild {b : ℕ} (v : TreeVertex b) (k : Fin b) : TreeVertex b := v.snoc k.1 k.2

private lemma treeChild_injective {b : ℕ} (v : TreeVertex b) :
    Function.Injective (treeChild v) := fun k₁ k₂ h ↦ by
  have hval := congrArg Subtype.val h
  simp only [treeChild, SimpleGraph.SphericallySymmetricVertex.snoc_val,
    List.append_cancel_left_eq, List.cons.injEq, and_true] at hval
  exact Fin.ext hval

/-- The root of `T_b` has degree `b`. -/
@[simp, grind =] theorem treeDegree_root {b : ℕ} : (rootedTree b).degree (treeRoot b) = b := by
  have hnb : (rootedTree b).neighborFinset (treeRoot b) =
      Finset.univ.image (treeChild (treeRoot b)) := by
    ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and,
      treeChild]
    rw [rootedTree_def, SimpleGraph.homogeneousTree_def, SimpleGraph.sphericallySymmetricTree_adj]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, hroot⟩)
      · exact ⟨⟨k, hk⟩, rfl⟩
      · have hlen := congrArg (fun x : TreeVertex b ↦ x.1.length) hroot
        simp [treeRoot_def] at hlen
    · rintro ⟨k, rfl⟩; exact Or.inl ⟨k.1, k.2, rfl⟩
  rw [← (rootedTree b).card_neighborFinset_eq_degree, hnb,
    Finset.card_image_of_injective _ (treeChild_injective (treeRoot b)), Finset.card_univ,
    Fintype.card_fin]

/-- Every non-root vertex of `T_b` has degree `b + 1` (`b` children plus `1` parent). -/
theorem treeDegree_ne_root {b : ℕ} {v : TreeVertex b} (hv : v ≠ treeRoot b) :
    (rootedTree b).degree v = b + 1 := by
  have hnb : (rootedTree b).neighborFinset v =
      insert v.parent (Finset.univ.image (treeChild v)) := by
    ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, treeChild]
    rw [rootedTree_adj_iff_parent]
    constructor
    · rintro (⟨hu, hpar⟩ | ⟨_, hpar⟩)
      · obtain ⟨k, hk, hvu⟩ := (SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff
          (deg := fun _ : ℕ ↦ b)).mpr ⟨hu, hpar⟩
        exact Or.inr ⟨⟨k, hk⟩, hvu.symm⟩
      · exact Or.inl hpar.symm
    · rintro (rfl | ⟨k, rfl⟩)
      · exact Or.inr ⟨hv, rfl⟩
      · refine Or.inl ⟨fun hroot ↦ ?_, SimpleGraph.SphericallySymmetricVertex.parent_snoc v k.1 k.2⟩
        have hlen := congrArg (fun x : TreeVertex b ↦ x.1.length) hroot
        simp [treeRoot_def] at hlen
  have hnotMem : v.parent ∉ Finset.univ.image (treeChild v) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, treeChild, not_exists]
    intro k h; have hlen := congrArg (fun x : TreeVertex b ↦ x.1.length) h
    simp only [SimpleGraph.SphericallySymmetricVertex.snoc_val,
      SimpleGraph.SphericallySymmetricVertex.parent_val, List.length_append,
      List.length_singleton, List.length_dropLast] at hlen; omega
  rw [← (rootedTree b).card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hnotMem,
    Finset.card_image_of_injective _ (treeChild_injective v), Finset.card_univ, Fintype.card_fin]

/-- Every vertex of `T_b` has strictly positive degree whenever `1 ≤ b` (including `b = 1`). -/
theorem treeDegree_pos {b : ℕ} (hb : 1 ≤ b) (v : TreeVertex b) : 0 < (rootedTree b).degree v := by
  by_cases hv : v = treeRoot b
  · rw [hv, treeDegree_root]; exact hb
  · rw [treeDegree_ne_root hv]; omega

/-- Benchmark check on the binary tree `T_2`: root degree `2` and child degree `3`. -/
theorem benchmark_binaryTree_degrees :
    (rootedTree 2).degree (treeRoot 2) = 2 ∧
      (rootedTree 2).degree ((treeRoot 2).snoc 0 (by decide)) = 3 := by
  refine ⟨treeDegree_root, treeDegree_ne_root fun h ↦ ?_⟩
  have hlen := congrArg vertexDepth h; simp [treeRoot_def] at hlen

end RootedTree

/-! ### 2. Sublinear Reinforcement Weight -/

section SublinearWeight

/-- Sublinear vertex reinforcement weight `w_v(t) = 1 + β * n_v(t) ^ a`. -/
noncomputable def sublinearWeight (β a : ℝ) (n : ℕ) : ℝ := 1 + β * (n : ℝ) ^ a
/-- Definitional expansion of `sublinearWeight`. -/
theorem sublinearWeight_def (β a : ℝ) (n : ℕ) : sublinearWeight β a n = 1 + β * (n : ℝ) ^ a := rfl

/-- An unvisited vertex (`n = 0`) carries weight `1` whenever `a ≠ 0`. -/
@[simp, grind =]
theorem sublinearWeight_zero (β : ℝ) {a : ℝ} (ha : a ≠ 0) : sublinearWeight β a 0 = 1 := by
  rw [sublinearWeight_def, Nat.cast_zero, Real.zero_rpow ha, mul_zero, add_zero]

/-- For `0 ≤ β`, every reinforcement weight is at least `1`. -/
theorem one_le_sublinearWeight {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) (n : ℕ) :
    1 ≤ sublinearWeight β a n :=
  le_add_of_nonneg_right (mul_nonneg hβ (Real.rpow_nonneg (Nat.cast_nonneg n) a))

/-- For `0 ≤ β`, every reinforcement weight is strictly positive. -/
theorem sublinearWeight_pos {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) (n : ℕ) :
    0 < sublinearWeight β a n := lt_of_lt_of_le zero_lt_one (one_le_sublinearWeight hβ a n)

/-- For `0 ≤ β` and `0 ≤ a`, `sublinearWeight β a` is monotone nondecreasing in visit count. -/
theorem monotone_sublinearWeight {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    Monotone (sublinearWeight β a) := by
  intro m n hmn
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) ha) hβ)
    1

/-- At `β = 0` (unreinforced simple random walk), all weights equal `1`. -/
@[simp, grind =] theorem sublinearWeight_beta_zero (a : ℝ) (n : ℕ) : sublinearWeight 0 a n = 1 := by
  rw [sublinearWeight_def, zero_mul, add_zero]

/-- Benchmark check: at `β = 2`, `a = 1 / 2`, and `n = 4`, `sublinearWeight 2 (1 / 2) 4 = 5`. -/
theorem benchmark_sublinearWeight_half : sublinearWeight 2 (1 / 2) 4 = 5 := by
  rw [sublinearWeight_def, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

end SublinearWeight

/-! ### 3. Pathwise Visit Counts and Occupation Observables -/

section PathObservables

/-- Number of time steps `i ≤ t` at which trajectory `x` visits vertex `u`. -/
noncomputable def treeVisitCount {b : ℕ} (x : ℕ → TreeVertex b) (t : ℕ) (u : TreeVertex b) : ℕ :=
  ProbabilityTheory.walkVisitCount x t u
/-- Definitional expansion of `treeVisitCount`. -/
theorem treeVisitCount_def {b} (x : ℕ → TreeVertex b) (t : ℕ) (u : TreeVertex b) :
    treeVisitCount x t u = ProbabilityTheory.walkVisitCount x t u := rfl
/-- At time `0`, `treeVisitCount x 0 u` is `1` if `x 0 = u` and `0` otherwise. -/
@[simp, grind =] theorem treeVisitCount_zero {b} (x : ℕ → TreeVertex b) (u : TreeVertex b) :
    treeVisitCount x 0 u = if x 0 = u then 1 else 0 := ProbabilityTheory.walkVisitCount_zero x u
/-- One-step recurrence for `treeVisitCount`. -/
theorem treeVisitCount_succ {b} (x : ℕ → TreeVertex b) (t : ℕ) (u : TreeVertex b) :
    treeVisitCount x (t + 1) u = treeVisitCount x t u + if x (t + 1) = u then 1 else 0 :=
  ProbabilityTheory.walkVisitCount_succ x t u

/-- Finite set of distinct vertices visited by `x` up to time `t`. -/
noncomputable def treeVisitedFinset {b : ℕ} (x : ℕ → TreeVertex b) (t : ℕ) :
    Finset (TreeVertex b) := ProbabilityTheory.walkVisitedFinset x t
/-- Definitional expansion of `treeVisitedFinset`. -/
theorem treeVisitedFinset_def {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    treeVisitedFinset x t = ProbabilityTheory.walkVisitedFinset x t := rfl
/-- Membership characterization for `treeVisitedFinset`. -/
@[simp, grind =] theorem mem_treeVisitedFinset_iff {b} (x : ℕ → TreeVertex b) (t : ℕ)
    (u : TreeVertex b) : u ∈ treeVisitedFinset x t ↔ ∃ i ≤ t, x i = u :=
  ProbabilityTheory.mem_walkVisitedFinset_iff x t u
/-- `treeVisitedFinset x t` is always nonempty. -/
theorem treeVisitedFinset_nonempty {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    (treeVisitedFinset x t).Nonempty := ProbabilityTheory.walkVisitedFinset_nonempty x t
/-- Total visit count over `treeVisitedFinset x t` equals `t + 1`. -/
theorem sum_treeVisitCount_visitedFinset {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    ∑ u ∈ treeVisitedFinset x t, treeVisitCount x t u = t + 1 :=
  ProbabilityTheory.sum_walkVisitCount_visitedFinset x t

/-- Range `R(t)`: number of distinct vertices visited by `x` up to time `t`. -/
noncomputable def treeRange {b : ℕ} (x : ℕ → TreeVertex b) (t : ℕ) : ℕ :=
  ProbabilityTheory.walkRange x t
/-- Definitional expansion of `treeRange`. -/
theorem treeRange_def {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    treeRange x t = ProbabilityTheory.walkRange x t := rfl
/-- At least `1` vertex has been visited at every time `t`. -/
theorem one_le_treeRange {b} (x : ℕ → TreeVertex b) (t : ℕ) : 1 ≤ treeRange x t :=
  ProbabilityTheory.one_le_walkRange x t
/-- At most `t + 1` distinct vertices are visited by time `t`. -/
theorem treeRange_le_succ {b} (x : ℕ → TreeVertex b) (t : ℕ) : treeRange x t ≤ t + 1 :=
  ProbabilityTheory.walkRange_le_succ x t
/-- The visited range `treeRange x` is nondecreasing in `t`. -/
theorem monotone_treeRange {b} (x : ℕ → TreeVertex b) : Monotone (treeRange x) :=
  ProbabilityTheory.monotone_walkRange x

/-- Maximum visit count `max_v n_v(t)` among vertices visited up to time `t`. -/
noncomputable def treeMaxVisitCount {b : ℕ} (x : ℕ → TreeVertex b) (t : ℕ) : ℕ :=
  ProbabilityTheory.walkMaxVisitCount x t
/-- Definitional expansion of `treeMaxVisitCount`. -/
theorem treeMaxVisitCount_def {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    treeMaxVisitCount x t = ProbabilityTheory.walkMaxVisitCount x t := rfl
/-- Every vertex's visit count is bounded above by `treeMaxVisitCount x t`. -/
theorem le_treeMaxVisitCount {b} (x : ℕ → TreeVertex b) (t : ℕ) (u : TreeVertex b) :
    treeVisitCount x t u ≤ treeMaxVisitCount x t := ProbabilityTheory.le_walkMaxVisitCount x t u
/-- There exists a visited vertex realizing `treeMaxVisitCount x t`. -/
theorem exists_treeVisitCount_eq_treeMaxVisitCount {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    ∃ u ∈ treeVisitedFinset x t, treeVisitCount x t u = treeMaxVisitCount x t :=
  ProbabilityTheory.exists_walkVisitCount_eq_walkMaxVisitCount x t
/-- `treeMaxVisitCount x t` is strictly positive for all `t`. -/
theorem treeMaxVisitCount_pos {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    0 < treeMaxVisitCount x t := ProbabilityTheory.walkMaxVisitCount_pos x t

/-- Condensate fraction `m₁(t) = max_v n_v(t) / t`. -/
noncomputable def treeCondensateFraction {b : ℕ} (x : ℕ → TreeVertex b) (t : ℕ) : ℝ :=
  ProbabilityTheory.walkCondensateFraction x t
/-- Definitional expansion of `treeCondensateFraction`. -/
theorem treeCondensateFraction_def {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    treeCondensateFraction x t = ProbabilityTheory.walkCondensateFraction x t := rfl
/-- `treeCondensateFraction x t` is always nonnegative. -/
theorem treeCondensateFraction_nonneg {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    0 ≤ treeCondensateFraction x t := ProbabilityTheory.walkCondensateFraction_nonneg x t

end PathObservables

/-! ### 4. Sublinear VRRW Trajectory Measure and Step Law -/

section VRRWMeasure

/-- Canonical Ionescu–Tulcea path measure on `ℕ → TreeVertex b` for the sublinear VRRW started
at `treeRoot b` with weight `n ↦ 1 + β * n ^ a` (`1 ≤ b`, `0 ≤ β`). -/
noncomputable def sublinearTreeVRRW (b : ℕ) (hb : 1 ≤ b) (β a : ℝ) (hβ : 0 ≤ β) :
    Measure (ℕ → TreeVertex b) :=
  ProbabilityTheory.vrrwPathMeasure (rootedTree b) (treeDegree_pos hb)
    (sublinearWeight β a) (sublinearWeight_pos hβ a) (treeRoot b)
/-- Definitional expansion of `sublinearTreeVRRW`. -/
theorem sublinearTreeVRRW_def (b : ℕ) (hb : 1 ≤ b) (β a : ℝ) (hβ : 0 ≤ β) :
    sublinearTreeVRRW b hb β a hβ =
      ProbabilityTheory.vrrwPathMeasure (rootedTree b) (treeDegree_pos hb)
        (sublinearWeight β a) (sublinearWeight_pos hβ a) (treeRoot b) := rfl

/-- `sublinearTreeVRRW b hb β a hβ` is a probability measure on trajectory space. -/
instance instIsProbabilityMeasureSublinearTreeVRRW (b : ℕ) (hb : 1 ≤ b) (β a : ℝ)
    (hβ : 0 ≤ β) : IsProbabilityMeasure (sublinearTreeVRRW b hb β a hβ) := by
  rw [sublinearTreeVRRW_def]; infer_instance

/-- Regular conditional distribution of `X (t + 1)` given the trajectory prefix up to time `t`
under `sublinearTreeVRRW`. -/
theorem sublinearTreeVRRW_condDistrib (b : ℕ) (hb : 1 ≤ b) (β a : ℝ) (hβ : 0 ≤ β) (t : ℕ) :
    ProbabilityTheory.condDistrib (fun x : ℕ → TreeVertex b ↦ x (t + 1))
        (frestrictLe t) (sublinearTreeVRRW b hb β a hβ)
      =ᵐ[(sublinearTreeVRRW b hb β a hβ).map (frestrictLe t)]
        ProbabilityTheory.vrrwStepKernel (rootedTree b) (treeDegree_pos hb)
          (sublinearWeight β a) (sublinearWeight_pos hβ a) t :=
  ProbabilityTheory.condDistrib_vrrwPathMeasure (rootedTree b) (treeDegree_pos hb)
    (sublinearWeight β a) (sublinearWeight_pos hβ a) (treeRoot b) t

/-- Exact one-step conditional transition probability `w_u(t) / ∑_{u' ∼ v} w_{u'}(t)` along
trajectories of `sublinearTreeVRRW`. -/
theorem sublinearTreeVRRW_step_prob (b : ℕ) (hb : 1 ≤ b) (β a : ℝ) (hβ : 0 ≤ β) (t : ℕ) :
    ∀ᵐ x ∂sublinearTreeVRRW b hb β a hβ, ∀ u : TreeVertex b,
      (ProbabilityTheory.condDistrib (fun y : ℕ → TreeVertex b ↦ y (t + 1))
        (frestrictLe t) (sublinearTreeVRRW b hb β a hβ) (frestrictLe t x)) {u} =
        if (rootedTree b).Adj (x t) u
        then ENNReal.ofReal (sublinearWeight β a (treeVisitCount x t u) /
          ∑ u' ∈ (rootedTree b).neighborFinset (x t),
            sublinearWeight β a (treeVisitCount x t u'))
        else 0 := by
  filter_upwards [ae_of_ae_map (measurable_frestrictLe t).aemeasurable
    (sublinearTreeVRRW_condDistrib b hb β a hβ t)] with x hx u
  rw [hx, ProbabilityTheory.vrrwStepKernel_apply_singleton]
  have hcur : frestrictLe t x ⟨t, Finset.mem_Iic.2 le_rfl⟩ = x t := rfl
  simp_rw [hcur, treeVisitCount_def, ProbabilityTheory.walkVisitCount_eq_prefixVisitCount]; rfl

/-- Conditional transition probability along an adjacent edge `(rootedTree b).Adj (x t) u`. -/
theorem sublinearTreeVRRW_step_prob_of_adj (b : ℕ) (hb : 1 ≤ b) (β a : ℝ) (hβ : 0 ≤ β)
    (t : ℕ) :
    ∀ᵐ x ∂sublinearTreeVRRW b hb β a hβ, ∀ {u : TreeVertex b},
      (rootedTree b).Adj (x t) u →
        (ProbabilityTheory.condDistrib (fun y : ℕ → TreeVertex b ↦ y (t + 1))
          (frestrictLe t) (sublinearTreeVRRW b hb β a hβ) (frestrictLe t x)) {u} =
          ENNReal.ofReal (sublinearWeight β a (treeVisitCount x t u) /
            ∑ u' ∈ (rootedTree b).neighborFinset (x t),
              sublinearWeight β a (treeVisitCount x t u')) := by
  filter_upwards [sublinearTreeVRRW_step_prob b hb β a hβ t] with x hx u hadj
  rw [hx u, ite_eq_left hadj]

private lemma trajMeasure_map_eval_zero {V : Type*} [MeasurableSpace V] (μ₀ : Measure V)
    (κ : (n : ℕ) → Kernel (Π _i : Finset.Iic n, V) V) [∀ n, IsMarkovKernel (κ n)] :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ V) μ₀ κ).map
        (fun x : ℕ → V ↦ x 0) = μ₀ := by
  let e : (Π _i : Finset.Iic 0, V) ≃ᵐ V := MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ V
  change ((ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ V) μ₀ κ).map (e ∘ frestrictLe 0)) = _
  rw [← Measure.map_map e.measurable (measurable_frestrictLe 0),
    ProbabilityTheory.Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
    ProbabilityTheory.Kernel.traj_map_frestrictLe, ProbabilityTheory.Kernel.partialTraj_self,
    Measure.id_comp, Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm,
    Measure.map_id]

private def prefixIicEquivFin (V : Type*) [MeasurableSpace V] (n : ℕ) :
    (Π _i : Finset.Iic n, V) ≃ᵐ (Fin (n + 1) → V) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Finset.Iic n ↦ V)
    ((Finset.Iic n).orderIsoOfFin (k := n + 1) (by simp))).symm

private lemma prefixIicEquivFin_apply {V : Type*} [MeasurableSpace V] (n : ℕ)
    (u : Π _i : Finset.Iic n, V) (i : Fin (n + 1)) :
    prefixIicEquivFin V n u i = u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩ := by
  change u ((Finset.Iic n).orderIsoOfFin (k := n + 1) (by simp) i) = _
  congr 1; ext; rw [Finset.coe_orderIsoOfFin_apply]; symm
  exact congrFun (Finset.orderEmbOfFin_unique (by simp)
    (fun j ↦ Finset.mem_Iic.2 (Nat.le_of_lt_succ j.2)) Fin.val_strictMono) i

/-- At `β = 0`, `sublinearTreeVRRW` coincides with the homogeneous simple random walk
`markovChainLaw` on `rootedTree b` started at `treeRoot b`. -/
theorem sublinearTreeVRRW_beta_zero_eq_markovChainLaw (b : ℕ) (hb : 1 ≤ b) (a : ℝ) :
    sublinearTreeVRRW b hb 0 a le_rfl =
      TauCeti.Probability.markovChainLaw (Measure.dirac (treeRoot b))
        (ProbabilityTheory.weightedNeighborKernel (rootedTree b) (fun _ ↦ 1)
          (fun _ ↦ zero_lt_one) (treeDegree_pos hb)) := by
  let κ_rw := ProbabilityTheory.weightedNeighborKernel (rootedTree b) (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (treeDegree_pos hb)
  let κ_vrrw := ProbabilityTheory.vrrwStepKernel (rootedTree b) (treeDegree_pos hb)
    (sublinearWeight 0 a) (sublinearWeight_pos le_rfl a)
  let μ := ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ TreeVertex b)
    (Measure.dirac (treeRoot b)) κ_vrrw
  have h₀ : μ.map (fun x : ℕ → TreeVertex b ↦ x 0) = Measure.dirac (treeRoot b) :=
    trajMeasure_map_eval_zero (Measure.dirac (treeRoot b)) κ_vrrw
  have hstep : ∀ n : ℕ, μ.map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
      (μ.map fun x (i : Fin (n + 1)) ↦ x i.1) ⊗ₘ
        κ_rw.comap (fun w : Fin (n + 1) → TreeVertex b ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n)) := by
    intro n; let e := prefixIicEquivFin (TreeVertex b) n
    have hstep_eq : κ_vrrw n = (κ_rw.comap (fun w : Fin (n + 1) → TreeVertex b ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))).comap e e.measurable := by
      refine ProbabilityTheory.Kernel.ext fun x ↦ Measure.ext_of_singleton fun u ↦ ?_
      rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.comap_apply,
        show e x (Fin.last n) = x ⟨n, Finset.mem_Iic.2 le_rfl⟩ by
          simpa [e] using prefixIicEquivFin_apply n x (Fin.last n),
        ProbabilityTheory.vrrwStepKernel_apply_singleton,
        ProbabilityTheory.weightedNeighborKernel_apply_singleton]
      simp_rw [sublinearWeight_beta_zero, ProbabilityTheory.neighborWeightSum_def]
    have h1 : μ.map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
        (μ.map (fun x ↦ (frestrictLe n x, x (n + 1)))).map (Prod.map e id) := by
      rw [Measure.map_map (e.measurable.prodMap measurable_id) (by fun_prop)]
      congr 1; funext x; exact Prod.ext
        (funext fun i ↦ (prefixIicEquivFin_apply n (frestrictLe n x) i).symm) rfl
    have h2 : μ.map (fun x (i : Fin (n + 1)) ↦ x i.1) = (μ.map (frestrictLe n)).map e := by
      rw [Measure.map_map e.measurable (measurable_frestrictLe n)]
      congr 1; funext x i; exact (prefixIicEquivFin_apply n (frestrictLe n x) i).symm
    rw [h1, ← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      hstep_eq, Measure.map_prodMap_compProd_comap _ _ e.measurable, ← h2]
  rw [show sublinearTreeVRRW b hb 0 a le_rfl = μ by
    rw [sublinearTreeVRRW_def, ProbabilityTheory.vrrwPathMeasure_def]]
  exact MeasureTheory.Measure.eq_markovChainLaw (Measure.dirac (treeRoot b)) κ_rw h₀ hstep

/-- Almost every trajectory under `sublinearTreeVRRW` starts at `treeRoot b` and takes
nearest-neighbor steps along `rootedTree b` at all times `t`. -/
theorem ae_isWalk_sublinearTreeVRRW (b : ℕ) (hb : 1 ≤ b) (β a : ℝ) (hβ : 0 ≤ β) :
    ∀ᵐ x ∂sublinearTreeVRRW b hb β a hβ,
      x 0 = treeRoot b ∧ ∀ t : ℕ, (rootedTree b).Adj (x t) (x (t + 1)) := by
  let κ_vrrw := ProbabilityTheory.vrrwStepKernel (rootedTree b) (treeDegree_pos hb)
    (sublinearWeight β a) (sublinearWeight_pos hβ a)
  rw [sublinearTreeVRRW_def, ProbabilityTheory.vrrwPathMeasure_def]
  have hx0 : ∀ᵐ x ∂ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ TreeVertex b)
      (Measure.dirac (treeRoot b)) κ_vrrw, x 0 = treeRoot b := by
    rw [ae_iff]
    change (ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ TreeVertex b)
      (Measure.dirac (treeRoot b)) κ_vrrw) ((fun x : ℕ → TreeVertex b ↦ x 0) ⁻¹' {treeRoot b}ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton (treeRoot b)).compl,
      trajMeasure_map_eval_zero]
    simp [Measure.dirac_apply' _ (measurableSet_singleton (treeRoot b)).compl]
  have hxstep : ∀ t : ℕ,
      ∀ᵐ x ∂ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ TreeVertex b)
        (Measure.dirac (treeRoot b)) κ_vrrw, (rootedTree b).Adj (x t) (x (t + 1)) := by
    intro t; rw [ae_iff]
    let E : Set ((Π _i : Finset.Iic t, TreeVertex b) × TreeVertex b) :=
      {p | ¬ (rootedTree b).Adj (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩) p.2}
    have hE : MeasurableSet E := MeasurableSet.of_discrete
    change (ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ TreeVertex b)
      (Measure.dirac (treeRoot b)) κ_vrrw) ((fun x ↦ (frestrictLe t x, x (t + 1))) ⁻¹' E) = 0
    rw [← Measure.map_apply ((measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))) hE,
      ← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply hE]
    have hzero : ∀ p : Π _i : Finset.Iic t, TreeVertex b, κ_vrrw t p (Prod.mk p ⁻¹' E) = 0 := by
      intro p
      rw [← Set.biUnion_of_singleton (Prod.mk p ⁻¹' E),
        measure_biUnion_null_iff (Set.to_countable _)]
      intro u hu
      dsimp only [κ_vrrw]
      rw [ProbabilityTheory.vrrwStepKernel_apply_singleton]
      exact ite_eq_right hu
    simp_rw [hzero, lintegral_zero]
  exact eventually_and.mpr ⟨hx0, ae_all_iff.mpr hxstep⟩

end VRRWMeasure

/-! ### 5. Ancestor Closure, Maximum Depth, and Range–Condensate Separation -/

section TreeGeometryAndSeparation

private def walkPrefixOfSeq {V : Type*} {G : SimpleGraph V} (x : ℕ → V)
    (hxstep : ∀ s : ℕ, G.Adj (x s) (x (s + 1))) (o : V) (ho : x 0 = o) :
    (k : ℕ) → G.Walk o (x k)
  | 0 => ho ▸ .nil
  | k + 1 => (walkPrefixOfSeq x hxstep o ho k).concat (hxstep k)

private lemma mem_support_walkPrefixOfSeq {V : Type*} {G : SimpleGraph V} (x : ℕ → V)
    (hxstep : ∀ s : ℕ, G.Adj (x s) (x (s + 1))) (o : V) (ho : x 0 = o) (k : ℕ) {w : V}
    (hw : w ∈ (walkPrefixOfSeq x hxstep o ho k).support) : ∃ i ≤ k, x i = w := by
  induction k with
  | zero =>
    subst ho; simp only [walkPrefixOfSeq, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact ⟨0, le_rfl, hw.symm⟩
  | succ k ih =>
    rw [walkPrefixOfSeq, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · obtain ⟨i, hik, rfl⟩ := ih hw; exact ⟨i, Nat.le_succ_of_le hik, rfl⟩
    · exact ⟨k + 1, le_rfl, rfl⟩

/-- Along any nearest-neighbor trajectory on `T_b` starting at `treeRoot b`, the visited vertex
set `treeVisitedFinset x t` is closed under tree ancestors. -/
theorem visitedFinset_ancestor_closed {b : ℕ} {x : ℕ → TreeVertex b}
    (hx0 : x 0 = treeRoot b) (hxstep : ∀ s : ℕ, (rootedTree b).Adj (x s) (x (s + 1)))
    {t : ℕ} {u v : TreeVertex b} (hv : v ∈ treeVisitedFinset x t)
    (huv : (SimpleGraph.isTree_homogeneousTree b).IsAncestor (treeRoot b) u v) :
    u ∈ treeVisitedFinset x t := by
  obtain ⟨k, hkt, hxk⟩ := (mem_treeVisitedFinset_iff x t v).mp hv; subst hxk
  let p := walkPrefixOfSeq x hxstep (treeRoot b) hx0 k
  have hpath_eq : (p.toPath : (rootedTree b).Walk (treeRoot b) (x k)) =
      (SimpleGraph.isTree_homogeneousTree b).uniquePath (treeRoot b) (x k) :=
    (SimpleGraph.isTree_homogeneousTree b).uniquePath_eq_of_isPath p.toPath.2
  have hu_p : u ∈ p.support := by
    apply SimpleGraph.Walk.support_toPath_subset_support p; rw [hpath_eq]; exact huv
  obtain ⟨i, hik, rfl⟩ := mem_support_walkPrefixOfSeq x hxstep (treeRoot b) hx0 k hu_p
  exact (mem_treeVisitedFinset_iff x t (x i)).mpr ⟨i, hik.trans hkt, rfl⟩

/-- Maximum depth `D(t) = max { depth(v) : n_v(t) > 0 }` of vertices visited up to time `t`. -/
noncomputable def treeMaxDepth {b : ℕ} (x : ℕ → TreeVertex b) (t : ℕ) : ℕ :=
  (treeVisitedFinset x t).sup vertexDepth
/-- Definitional expansion of `treeMaxDepth`. -/
theorem treeMaxDepth_def {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    treeMaxDepth x t = (treeVisitedFinset x t).sup vertexDepth := rfl
/-- Equivalent characterization of `treeMaxDepth` as a supremum over time indices `i ≤ t`. -/
theorem treeMaxDepth_eq_sup_Iic {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    treeMaxDepth x t = (Finset.Iic t).sup (fun i ↦ vertexDepth (x i)) := by
  rw [treeMaxDepth_def, treeVisitedFinset_def, ProbabilityTheory.walkVisitedFinset_def,
    Finset.sup_image]; rfl
/-- Every visited vertex up to time `t` has depth at most `treeMaxDepth x t`. -/
theorem vertexDepth_le_treeMaxDepth {b : ℕ} {x : ℕ → TreeVertex b} {t : ℕ} {v : TreeVertex b}
    (hv : v ∈ treeVisitedFinset x t) : vertexDepth v ≤ treeMaxDepth x t :=
  Finset.le_sup (f := vertexDepth) hv
/-- There exists a visited vertex at time `t` realizing `treeMaxDepth x t`. -/
theorem exists_mem_treeVisitedFinset_depth_eq {b} (x : ℕ → TreeVertex b) (t : ℕ) :
    ∃ v ∈ treeVisitedFinset x t, vertexDepth v = treeMaxDepth x t := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup (treeVisitedFinset x t)
    (treeVisitedFinset_nonempty x t) vertexDepth
  exact ⟨v, hv, hmax.symm⟩
/-- `treeMaxDepth x` is monotone nondecreasing in time `t`. -/
theorem monotone_treeMaxDepth {b} (x : ℕ → TreeVertex b) : Monotone (treeMaxDepth x) := by
  intro s t hst; refine Finset.sup_mono fun v hv ↦ ?_
  obtain ⟨i, his, rfl⟩ := (mem_treeVisitedFinset_iff x s v).mp hv
  exact (mem_treeVisitedFinset_iff x t (x i)).mpr ⟨i, his.trans hst, rfl⟩

private lemma vertexDepth_parent_step {b : ℕ} {u v : TreeVertex b}
    (hne : v ≠ treeRoot b) (hpar : v.parent = u) : vertexDepth v = vertexDepth u + 1 := by
  rw [← hpar, vertexDepth_def, vertexDepth_def,
    SimpleGraph.SphericallySymmetricVertex.parent_val, List.length_dropLast]
  have hpos : 0 < v.1.length := List.length_pos_of_ne_nil fun hnil ↦ hne (Subtype.ext hnil)
  omega

/-- Along any nearest-neighbor trajectory starting at `treeRoot b`, `treeMaxDepth x t ≤ t`. -/
theorem treeMaxDepth_le_time {b : ℕ} {x : ℕ → TreeVertex b}
    (hx0 : x 0 = treeRoot b) (hxstep : ∀ s : ℕ, (rootedTree b).Adj (x s) (x (s + 1))) (t : ℕ) :
    treeMaxDepth x t ≤ t := by
  rw [treeMaxDepth_eq_sup_Iic]; refine Finset.sup_le fun i hi ↦ ?_
  have hdepth_le : ∀ s : ℕ, vertexDepth (x s) ≤ s := by
    intro s; induction s with
    | zero => rw [hx0, vertexDepth_root]
    | succ s ih =>
      rcases (rootedTree_adj_iff_parent.mp (hxstep s)) with ⟨hne, hpar⟩ | ⟨hne, hpar⟩
      · have := vertexDepth_parent_step hne hpar; omega
      · have := vertexDepth_parent_step hne hpar; omega
  exact (hdepth_le i).trans (Finset.mem_Iic.mp hi)

/-- Along any nearest-neighbor trajectory starting at `treeRoot b`, at least one vertex at every
depth `0, 1, ..., D(t)` has been visited, so `treeMaxDepth x t + 1 ≤ treeRange x t`. -/
theorem treeMaxDepth_add_one_le_treeRange {b : ℕ} {x : ℕ → TreeVertex b}
    (hx0 : x 0 = treeRoot b) (hxstep : ∀ s : ℕ, (rootedTree b).Adj (x s) (x (s + 1))) (t : ℕ) :
    treeMaxDepth x t + 1 ≤ treeRange x t := by
  obtain ⟨v, hv, hdepth⟩ := exists_mem_treeVisitedFinset_depth_eq x t
  let hT := SimpleGraph.isTree_homogeneousTree b; let p := hT.uniquePath (treeRoot b) v
  have hcard : p.support.toFinset.card = treeMaxDepth x t + 1 := by
    rw [List.toFinset_card_of_nodup (hT.uniquePath_isPath (treeRoot b) v).support_nodup,
      SimpleGraph.Walk.length_support, hT.uniquePath_length_eq_dist,
      ← rootedTree_def, ← vertexDepth_eq_dist, hdepth]
  rw [← hcard, treeRange_def, ProbabilityTheory.walkRange_def, ← treeVisitedFinset_def]
  exact Finset.card_le_card fun u hu ↦
    visitedFinset_ancestor_closed hx0 hxstep hv (List.mem_toFinset.mp hu)

/-- Pigeonhole separation: for all `t ≥ 1`, `1 < treeRange x t * treeCondensateFraction x t`. -/
theorem one_lt_treeRange_mul_treeCondensateFraction {b} (x : ℕ → TreeVertex b)
    {t : ℕ} (ht : 1 ≤ t) : 1 < (treeRange x t : ℝ) * treeCondensateFraction x t :=
  ProbabilityTheory.one_lt_walkRange_mul_walkCondensateFraction x ht
/-- Reciprocal range bound: for all `t ≥ 1`, `(treeRange x t : ℝ)⁻¹ ≤ treeCondensateFraction x t`.
-/
theorem inv_treeRange_le_treeCondensateFraction {b} (x : ℕ → TreeVertex b)
    {t : ℕ} (ht : 1 ≤ t) : (treeRange x t : ℝ)⁻¹ ≤ treeCondensateFraction x t :=
  ProbabilityTheory.inv_walkRange_le_walkCondensateFraction x ht

/-- Vanishing condensate fraction `m₁(t) → 0` implies unbounded range `R(t) → ∞`. -/
theorem tendsto_treeRange_atTop_of_tendsto_condensateFraction_zero {b : ℕ}
    {x : ℕ → TreeVertex b}
    (h : Filter.Tendsto (fun t ↦ treeCondensateFraction x t) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ treeRange x t) Filter.atTop Filter.atTop := by
  have hinv := ProbabilityTheory.tendsto_inv_walkRange_zero_of_tendsto_condensateFraction h
  rw [Filter.tendsto_atTop_atTop]; intro M
  let N : ℕ := max M 1; have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hinv (N : ℝ)⁻¹ (inv_pos.mpr hN_pos)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hr_pos : (0 : ℝ) < (treeRange x t : ℝ) := by exact_mod_cast one_le_treeRange x t
  have hdist := hT t ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hN_lt : N < treeRange x t := by exact_mod_cast (inv_lt_inv₀ hr_pos hN_pos).mp hdist
  exact le_trans (le_max_left M 1) hN_lt.le

/-! #### Explicit Condensed Nearest-Neighbor Walk with Logarithmic Range Growth -/

private def spineRay (b : ℕ) (hb : 1 ≤ b) : ℕ → TreeVertex b
  | 0 => treeRoot b | k + 1 => (spineRay b hb k).snoc 0 hb

private lemma spineRay_depth (b : ℕ) (hb : 1 ≤ b) (k : ℕ) : vertexDepth (spineRay b hb k) = k := by
  induction k with | zero => rfl | succ k ih => simp [spineRay, ih]

private lemma spineRay_injective (b : ℕ) (hb : 1 ≤ b) : Function.Injective (spineRay b hb) :=
  fun _ _ h ↦ by have hd := congrArg vertexDepth h; rwa [spineRay_depth, spineRay_depth] at hd

private lemma spineRay_adj (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    (rootedTree b).Adj (spineRay b hb k) (spineRay b hb (k + 1)) := by
  rw [rootedTree_def, SimpleGraph.homogeneousTree_def, SimpleGraph.sphericallySymmetricTree_adj]
  exact Or.inl ⟨0, hb, rfl⟩

private def epochOf (t : ℕ) : ℕ := Nat.log 2 (t + 32)
private def epochStart (m : ℕ) : ℕ := 2 ^ m - 32
private def phaseALen (m : ℕ) : ℕ := 2 ^ m - 2 * (m + 1)

private lemma five_le_epochOf (t : ℕ) : 5 ≤ epochOf t :=
  Nat.le_log_of_pow_le (by norm_num) (by omega)
private lemma pow_ge_32 {m : ℕ} (hm : 5 ≤ m) : 32 ≤ 2 ^ m :=
  (by norm_num : 32 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) hm)
private lemma epochStart_succ {m : ℕ} (hm : 5 ≤ m) : epochStart (m + 1) = epochStart m + 2 ^ m := by
  have h32 := pow_ge_32 hm; have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  dsimp only [epochStart]; omega
private lemma two_mul_succ_le_two_pow_pred {m : ℕ} (hm : 5 ≤ m) : 2 * (m + 1) ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Nat.add_sub_cancel, show 2 ^ m = 2 * 2 ^ (m - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
private lemma phaseALen_add {m : ℕ} (hm : 5 ≤ m) : phaseALen m + 2 * (m + 1) = 2 ^ m := by
  have h1 := two_mul_succ_le_two_pow_pred hm
  have h2 : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  dsimp only [phaseALen]; omega
private lemma epochStart_le_self (t : ℕ) : epochStart (epochOf t) ≤ t := by
  have h := Nat.pow_log_le_self 2 (by omega : t + 32 ≠ 0); dsimp only [epochStart, epochOf]; omega
private lemma lt_epochStart_succ (t : ℕ) : t < epochStart (epochOf t + 1) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (t + 32)
  dsimp only [epochStart, epochOf]; omega
private lemma epochOf_eq {t m : ℕ} (hm : 5 ≤ m) (h1 : epochStart m ≤ t)
    (h2 : t < epochStart (m + 1)) : epochOf t = m := by
  have h32 := pow_ge_32 hm; have h32' := pow_ge_32 (by omega : 5 ≤ m + 1)
  dsimp only [epochStart] at h1 h2; exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

private def epochWalk (b : ℕ) (hb : 1 ≤ b) (m s : ℕ) : TreeVertex b :=
  if s < phaseALen m then if s % 2 = 0 then spineRay b hb 0 else spineRay b hb 1 else
    let j := s - phaseALen m
    if j ≤ m + 1 then spineRay b hb j else spineRay b hb (2 * (m + 1) - j)

private lemma epochWalk_zero (b : ℕ) (hb : 1 ≤ b) {m : ℕ} (hm : 5 ≤ m) :
    epochWalk b hb m 0 = spineRay b hb 0 := by
  have h1 := two_mul_succ_le_two_pow_pred hm; have h2 := phaseALen_add hm
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpos_pow : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  simp [epochWalk, show 0 < phaseALen m by omega]

private lemma adj_epochWalk_succ (b : ℕ) (hb : 1 ≤ b) {m : ℕ} (hm : 5 ≤ m) (s : ℕ)
    (hs : s < 2 ^ m) : (rootedTree b).Adj (epochWalk b hb m s) (epochWalk b hb m (s + 1)) := by
  have hadd := phaseALen_add hm
  by_cases h1 : s + 1 < phaseALen m
  · simp only [epochWalk, show s < phaseALen m by omega, ↓reduceIte, h1]
    rcases Nat.mod_two_eq_zero_or_one s with hs2 | hs2
    · simp [hs2, show (s + 1) % 2 = 1 by omega, spineRay_adj b hb 0]
    · simp [hs2, show (s + 1) % 2 = 0 by omega, (spineRay_adj b hb 0).symm]
  · by_cases h2 : s < phaseALen m
    · have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      simp only [epochWalk, h2, ↓reduceIte, show s % 2 = 1 by omega, one_ne_zero, h1,
        show s + 1 - phaseALen m = 0 by omega, Nat.zero_le, (spineRay_adj b hb 0).symm]
    · simp only [epochWalk, h2, ↓reduceIte, h1]
      obtain ⟨j, hj_def⟩ : ∃ j, s - phaseALen m = j := ⟨_, rfl⟩
      rw [hj_def, show s + 1 - phaseALen m = j + 1 by omega]
      by_cases hj : j + 1 ≤ m + 1
      · simp only [show j ≤ m + 1 by omega, ↓reduceIte, hj, spineRay_adj b hb j]
      · by_cases hj0 : j ≤ m + 1
        · obtain rfl : j = m + 1 := by omega
          simp only [le_refl, ↓reduceIte, hj, show 2 * (m + 1) - (m + 1 + 1) = m by omega,
            (spineRay_adj b hb m).symm]
        · simp only [hj0, ↓reduceIte, hj,
            show 2 * (m + 1) - j = (2 * (m + 1) - (j + 1)) + 1 by omega,
            (spineRay_adj b hb (2 * (m + 1) - (j + 1))).symm]

private def condensedLogWalk (b : ℕ) (hb : 1 ≤ b) (t : ℕ) : TreeVertex b :=
  epochWalk b hb (epochOf t) (t - epochStart (epochOf t))

private lemma condensedLogWalk_zero (b : ℕ) (hb : 1 ≤ b) :
    condensedLogWalk b hb 0 = treeRoot b := by
  have hm0 : epochOf 0 = 5 := epochOf_eq (by omega) (by norm_num [epochStart])
    (by norm_num [epochStart])
  rw [condensedLogWalk, hm0, show epochStart 5 = 0 by norm_num [epochStart],
    Nat.sub_zero, epochWalk_zero b hb (by omega)]; rfl

private lemma adj_condensedLogWalk_succ (b : ℕ) (hb : 1 ≤ b) (t : ℕ) :
    (rootedTree b).Adj (condensedLogWalk b hb t) (condensedLogWalk b hb (t + 1)) := by
  obtain ⟨m, hm_def⟩ : ∃ m, epochOf t = m := ⟨_, rfl⟩
  have hm5 : 5 ≤ m := hm_def ▸ five_le_epochOf t
  have hm_le : epochStart m ≤ t := hm_def ▸ epochStart_le_self t
  have ht_lt : t < epochStart (m + 1) := hm_def ▸ lt_epochStart_succ t
  have hadj := adj_epochWalk_succ b hb hm5 (t - epochStart m)
    (by rw [epochStart_succ hm5] at ht_lt; omega)
  rw [← show condensedLogWalk b hb t = epochWalk b hb m (t - epochStart m) by
    rw [condensedLogWalk, hm_def]] at hadj
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt ht_lt) with hlt | heq
  · have hm1 : epochOf (t + 1) = m := epochOf_eq hm5 (hm_le.trans (Nat.le_succ t)) hlt
    rwa [show condensedLogWalk b hb (t + 1) = epochWalk b hb m (t - epochStart m + 1) by
      rw [condensedLogWalk, hm1, show t + 1 - epochStart m = t - epochStart m + 1 by omega]]
  · have heq' : t + 1 = epochStart (m + 1) := heq
    have hlt2 : t + 1 < epochStart (m + 2) := by
      rw [epochStart_succ (by omega), heq']
      exact Nat.lt_add_of_pos_right (by positivity : 0 < 2 ^ (m + 1))
    have hm1 : epochOf (t + 1) = m + 1 := epochOf_eq (by omega) heq'.symm.le hlt2
    have hadd := phaseALen_add hm5
    have hend : epochWalk b hb m (2 ^ m) = spineRay b hb 0 := by
      simp [epochWalk, show ¬ (2 ^ m < phaseALen m) by omega,
        show 2 ^ m - phaseALen m = 2 * (m + 1) by omega, show ¬ (2 * (m + 1) ≤ m + 1) by omega]
    rw [show t - epochStart m + 1 = 2 ^ m by rw [epochStart_succ hm5] at heq'; omega, hend] at hadj
    rwa [show condensedLogWalk b hb (t + 1) = spineRay b hb 0 by
      rw [condensedLogWalk, hm1, ← heq', Nat.sub_self, epochWalk_zero b hb (by omega)]]

private lemma treeRange_condensedLogWalk_bounds (b : ℕ) (hb : 1 ≤ b) (t : ℕ) :
    epochOf t - 4 ≤ treeRange (condensedLogWalk b hb) t ∧
      treeRange (condensedLogWalk b hb) t ≤ epochOf t + 2 := by
  obtain ⟨m, hm_def⟩ : ∃ m, epochOf t = m := ⟨_, rfl⟩
  have hm5 : 5 ≤ m := hm_def ▸ five_le_epochOf t; rw [hm_def]
  have hsub : treeVisitedFinset (condensedLogWalk b hb) t ⊆
      (Finset.Iic (m + 1)).image (spineRay b hb) := by
    intro v hv
    obtain ⟨i, hit, rfl⟩ := (mem_treeVisitedFinset_iff (condensedLogWalk b hb) t v).mp hv
    obtain ⟨k, hk_def⟩ : ∃ k, epochOf i = k := ⟨_, rfl⟩
    have hk5 : 5 ≤ k := hk_def ▸ five_le_epochOf i
    have hk_le : k ≤ m := hm_def ▸ hk_def ▸ Nat.log_mono_right (by omega)
    have hk_le_i : epochStart k ≤ i := hk_def ▸ epochStart_le_self i
    have hs_le : i - epochStart k ≤ 2 ^ k := by
      have h1 := hk_def ▸ lt_epochStart_succ i; rw [epochStart_succ hk5] at h1; omega
    rw [show condensedLogWalk b hb i = epochWalk b hb k (i - epochStart k) by
      rw [condensedLogWalk, hk_def]]
    dsimp only [epochWalk]; split_ifs
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _), rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_Iic.mpr (by omega), rfl⟩
    · exact Finset.mem_image.mpr
        ⟨i - epochStart k - phaseALen k, Finset.mem_Iic.mpr (by omega), rfl⟩
    · exact Finset.mem_image.mpr
        ⟨2 * (k + 1) - (i - epochStart k - phaseALen k), Finset.mem_Iic.mpr (by omega), rfl⟩
  have hsup : (Finset.Iic (m - 5)).image (spineRay b hb) ⊆
      treeVisitedFinset (condensedLogWalk b hb) t := by
    intro v hv; obtain ⟨j, hjm, rfl⟩ := Finset.mem_image.mp hv; rw [Finset.mem_Iic] at hjm
    by_cases hm5_eq : m = 5
    · obtain rfl : j = 0 := by omega
      exact (mem_treeVisitedFinset_iff (condensedLogWalk b hb) t _).mpr
        ⟨0, Nat.zero_le t, by rw [condensedLogWalk_zero]; rfl⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hm'5 : 5 ≤ m' := by omega
      let s := phaseALen m' + j; let i := epochStart m' + s; have hadd := phaseALen_add hm'5
      have hi_lt : i < epochStart (m' + 1) := by rw [epochStart_succ hm'5]; omega
      have hi_le : i ≤ t := hi_lt.le.trans (hm_def ▸ epochStart_le_self t)
      have hidx : epochOf i = m' := epochOf_eq hm'5 (Nat.le_add_right _ _) hi_lt
      refine (mem_treeVisitedFinset_iff (condensedLogWalk b hb) t _).mpr ⟨i, hi_le, ?_⟩
      rw [condensedLogWalk, hidx, Nat.add_sub_cancel_left]; dsimp only [epochWalk]
      rw [ite_eq_right (show ¬ (s < phaseALen m') by omega), Nat.add_sub_cancel_left,
        ite_eq_left (show j ≤ m' + 1 by omega)]
  have hcard1 : ((Finset.Iic (m - 5)).image (spineRay b hb)).card = m - 4 := by
    rw [Finset.card_image_of_injective _ (spineRay_injective b hb), Nat.card_Iic]; omega
  have hcard2 : ((Finset.Iic (m + 1)).image (spineRay b hb)).card = m + 2 := by
    rw [Finset.card_image_of_injective _ (spineRay_injective b hb), Nat.card_Iic]
  rw [treeRange_def, ProbabilityTheory.walkRange_def, ← treeVisitedFinset_def]
  exact ⟨hcard1 ▸ Finset.card_le_card hsup, (Finset.card_le_card hsub).trans_eq hcard2⟩

private def isPhaseAStep (i : ℕ) : Prop := i - epochStart (epochOf i) < phaseALen (epochOf i)
private instance : DecidablePred isPhaseAStep :=
  fun i ↦ inferInstanceAs (Decidable (i - epochStart (epochOf i) < phaseALen (epochOf i)))

private lemma parity_count_range (N : ℕ) :
    #{s ∈ Finset.range N | ¬ s % 2 = 0} ≤ #{s ∈ Finset.range N | s % 2 = 0} ∧
      #{s ∈ Finset.range N | s % 2 = 0} ≤ #{s ∈ Finset.range N | ¬ s % 2 = 0} + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.range N) (p := fun s ↦ s % 2 = 0)
    rw [Finset.card_range] at hpart
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    by_cases h : N % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (not_not.mpr h),
        Finset.card_insert_of_notMem (fun hm ↦ by simp at hm)]; omega
    · rw [ite_eq_right h, ite_eq_left h,
        Finset.card_insert_of_notMem (fun hm ↦ by simp at hm)]; omega

private lemma condensedLogWalk_phaseA_hit (b : ℕ) (hb : 1 ≤ b) {i : ℕ} (hi : isPhaseAStep i) :
    condensedLogWalk b hb i =
      if i % 2 = 0 then spineRay b hb 0 else spineRay b hb 1 := by
  have hm := five_le_epochOf i; have h32 := pow_ge_32 hm
  have hpow : 2 ^ epochOf i = 2 * 2 ^ (epochOf i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hev : epochStart (epochOf i) % 2 = 0 := by dsimp only [epochStart]; omega
  have hm_le : epochStart (epochOf i) ≤ i := epochStart_le_self i
  have hmod : (i - epochStart (epochOf i)) % 2 = i % 2 := by omega
  have hlt : i - epochStart (epochOf i) < phaseALen (epochOf i) := hi
  dsimp only [condensedLogWalk, epochWalk]; rw [ite_eq_left hlt, hmod]

private lemma phaseB_card_le (t : ℕ) :
    #{i ∈ Finset.Iic t | ¬ isPhaseAStep i} ≤ (epochOf t + 1) * (epochOf t + 2) := by
  obtain ⟨m, hm_def⟩ : ∃ m, epochOf t = m := ⟨_, rfl⟩; rw [hm_def]
  have hsub : (Finset.Iic t).filter (fun i ↦ ¬ isPhaseAStep i) ⊆
      (Finset.range (m + 1)).biUnion fun k ↦
        (Finset.range (2 * (k + 1))).image fun r ↦ epochStart k + phaseALen k + r := by
    intro i hi; rw [Finset.mem_filter, Finset.mem_Iic, isPhaseAStep, not_lt] at hi
    obtain ⟨k, hk_def⟩ : ∃ k, epochOf i = k := ⟨_, rfl⟩
    have hk5 : 5 ≤ k := hk_def ▸ five_le_epochOf i
    have hk_le : k ≤ m := hm_def ▸ hk_def ▸ Nat.log_mono_right (by omega)
    have hi_lt : i < epochStart (k + 1) := hk_def ▸ lt_epochStart_succ i
    rw [epochStart_succ hk5, ← phaseALen_add hk5] at hi_lt
    have hk_le_i := hk_def ▸ epochStart_le_self i; rw [hk_def] at hi
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr
      ⟨i - epochStart k - phaseALen k, Finset.mem_range.mpr (by omega), by omega⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine (Finset.sum_le_sum fun k _ ↦
    Finset.card_image_le.trans_eq (Finset.card_range (2 * (k + 1)))).trans ?_
  clear hsub hm_def
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; exact (Nat.add_le_add_right ih _).trans_eq (by ring)

private lemma phaseA_filter_card_le {b : ℕ} (hb : 1 ≤ b) (t : ℕ) (p : ℕ → Prop)
    [DecidablePred p] (v : TreeVertex b)
    (hp : ∀ i, isPhaseAStep i → p i → condensedLogWalk b hb i = v) :
    #{i ∈ Finset.range (t + 1) | p i} ≤
      treeVisitCount (condensedLogWalk b hb) t v + #{i ∈ Finset.Iic t | ¬ isPhaseAStep i} := by
  have hIic : Finset.Iic t = Finset.range (t + 1) := by ext i; simp
  rw [treeVisitCount_def, ProbabilityTheory.walkVisitCount_def, hIic]
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  rw [Finset.mem_filter, Finset.mem_range] at hi
  by_cases hiA : isPhaseAStep i
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hp i hiA hi.2⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hiA⟩)

private lemma two_treeVisitCount_le {b : ℕ} (x : ℕ → TreeVertex b) (t : ℕ)
    {u w : TreeVertex b} (huw : u ≠ w) : treeVisitCount x t u + treeVisitCount x t w ≤ t + 1 := by
  rw [treeVisitCount_def, ProbabilityTheory.walkVisitCount_def,
    treeVisitCount_def, ProbabilityTheory.walkVisitCount_def]
  have hdisj : Disjoint ((Finset.Iic t).filter fun i ↦ x i = u)
      ((Finset.Iic t).filter fun i ↦ x i = w) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ huw (h1.symm.trans h2)
  have hsub := Finset.union_subset (Finset.filter_subset (fun i ↦ x i = u) (Finset.Iic t))
    (Finset.filter_subset (fun i ↦ x i = w) (Finset.Iic t))
  simpa [Nat.card_Iic] using
    (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)

private lemma cube_add_one_le_two_pow_pred (m : ℕ) (hm : 14 ≤ m) : (m + 1) ^ 3 ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm2 : 196 ≤ m * m := Nat.mul_le_mul hm hm
    have hm3 : 196 * m ≤ m * m * m := Nat.mul_le_mul_right m hm2
    have hcubic : (m + 2) ^ 3 ≤ 2 * (m + 1) ^ 3 := by
      have h1 : (m + 2) ^ 3 = m * m * m + 6 * (m * m) + 12 * m + 8 := by ring
      have h2 : 2 * (m + 1) ^ 3 = 2 * (m * m * m) + 6 * (m * m) + 6 * m + 2 := by ring
      omega
    rw [Nat.add_sub_cancel, show 2 ^ m = 2 * 2 ^ (m - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
    exact hcubic.trans (Nat.mul_le_mul_left 2 ih)

private lemma two_pow_pred_le_epochStart {m : ℕ} (hm : 6 ≤ m) : 2 ^ (m - 1) ≤ epochStart m := by
  have h32 := pow_ge_32 (by omega : 5 ≤ m - 1)
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  dsimp only [epochStart]; omega

private lemma two_pow_pred_le_self {t : ℕ} (hm : 6 ≤ epochOf t) : 2 ^ (epochOf t - 1) ≤ t :=
  (two_pow_pred_le_epochStart hm).trans (epochStart_le_self t)

private lemma condensedLogWalk_maxVisitCount_bounds (b : ℕ) (hb : 1 ≤ b) {t : ℕ}
    (hm14 : 14 ≤ epochOf t) :
    #{i ∈ Finset.Iic t | ¬ isPhaseAStep i} ≤ (epochOf t + 1) * (epochOf t + 2) ∧
      2 * #{i ∈ Finset.Iic t | ¬ isPhaseAStep i} ≤ t ∧
      t - 2 * #{i ∈ Finset.Iic t | ¬ isPhaseAStep i} ≤
        2 * treeMaxVisitCount (condensedLogWalk b hb) t ∧
      2 * treeMaxVisitCount (condensedLogWalk b hb) t ≤
        t + 4 * ((epochOf t + 1) * (epochOf t + 2) + 1) := by
  set m := epochOf t; set B := #{i ∈ Finset.Iic t | ¬ isPhaseAStep i}
  set x := condensedLogWalk b hb
  have h2m_le_t : 2 ^ (m - 1) ≤ t := two_pow_pred_le_self (by omega)
  have hB_le : B ≤ (m + 1) * (m + 2) := phaseB_card_le t
  have h01 : spineRay b hb 0 ≠ spineRay b hb 1 :=
    fun h ↦ absurd (spineRay_injective b hb h) (by decide)
  have hc0 := phaseA_filter_card_le hb t (fun i ↦ i % 2 = 0) (spineRay b hb 0)
    fun i hiA hi2 ↦ by rw [condensedLogWalk_phaseA_hit b hb hiA, ite_eq_left hi2]
  have hc1 := phaseA_filter_card_le hb t (fun i ↦ ¬ i % 2 = 0) (spineRay b hb 1)
    fun i hiA hi2 ↦ by rw [condensedLogWalk_phaseA_hit b hb hiA, ite_eq_right hi2]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.range (t + 1)) (p := fun i ↦ i % 2 = 0)
  rw [Finset.card_range] at hpart
  obtain ⟨hod_ev, hev_od⟩ := parity_count_range (t + 1)
  have hv0_ge : t ≤ 2 * treeVisitCount x t (spineRay b hb 0) + 2 * B := by dsimp only [x]; omega
  have hv1_ge : t ≤ 2 * treeVisitCount x t (spineRay b hb 1) + 2 * B := by dsimp only [x]; omega
  have h4B : 4 * B ≤ t := by
    have hm2 : 15 * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
    have hmul : 4 * (m + 2) ≤ (m + 1) * (m + 1) := by omega
    have h1 : 4 * ((m + 1) * (m + 2)) ≤ (m + 1) ^ 3 := by
      calc 4 * ((m + 1) * (m + 2)) = (m + 1) * (4 * (m + 2)) := by ring
        _ ≤ (m + 1) * ((m + 1) * (m + 1)) := Nat.mul_le_mul_left (m + 1) hmul
        _ = (m + 1) ^ 3 := by ring
    exact (Nat.mul_le_mul_left 4 hB_le).trans
      (h1.trans ((cube_add_one_le_two_pow_pred m hm14).trans h2m_le_t))
  have hvisit_le : ∀ v : TreeVertex b, 2 * treeVisitCount x t v ≤ t + 4 * B + 2 := by
    intro v; by_cases hv0 : v = spineRay b hb 0
    · subst hv0; have hsum := two_treeVisitCount_le x t h01; omega
    · have hsum := two_treeVisitCount_le x t hv0; omega
  have hmax_ge : t - 2 * B ≤ 2 * treeMaxVisitCount x t := by
    have hle := le_treeMaxVisitCount x t (spineRay b hb 0); omega
  have hmax_le : 2 * treeMaxVisitCount x t ≤ t + 4 * B + 2 := by
    obtain ⟨v, _, hvmax⟩ := exists_treeVisitCount_eq_treeMaxVisitCount x t
    exact hvmax ▸ hvisit_le v
  refine ⟨hB_le, by omega, hmax_ge, by omega⟩

private lemma tendsto_linear_div_log2 (p q : ℤ) :
    Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + p) / (((m : ℝ) + q) * Real.log 2))
      Filter.atTop (nhds (Real.log 2)⁻¹) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hev : ∀ᶠ m : ℕ in Filter.atTop, ((m : ℝ) + p) / (((m : ℝ) + q) * Real.log 2) =
        (1 + ((p : ℝ) - q) / ((m : ℝ) + q)) * (Real.log 2)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (q.natAbs + 1)] with m hm
    have hmq : (m : ℝ) + q ≠ 0 := by
      have h1 : (q.natAbs : ℝ) + 1 ≤ m := by exact_mod_cast hm
      have h2 : -(q : ℝ) ≤ (q.natAbs : ℝ) := by cases q <;> simp
      linarith
    field_simp; ring
  rw [Filter.tendsto_congr' hev]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const (Real.log 2)⁻¹

/-- Explicit nearest-neighbor trajectory on `T_b` (`1 ≤ b`) exhibiting occupation condensation
(`m₁(t) → 1 / 2 ∈ (0, 1)`) together with logarithmic range growth
(`R(t) / log t → (log 2)⁻¹ > 0`). -/
theorem exists_condensed_log_range_schedule (b : ℕ) (hb : 1 ≤ b) : ∃ x : ℕ → TreeVertex b,
      x 0 = treeRoot b ∧ (∀ t : ℕ, (rootedTree b).Adj (x t) (x (t + 1))) ∧
      (∃ c : ℝ, 0 < c ∧ c < 1 ∧
        Filter.Tendsto (fun t ↦ treeCondensateFraction x t) Filter.atTop (nhds c)) ∧
      (∃ B : ℝ, 0 < B ∧ Filter.Tendsto (fun t ↦ (treeRange x t : ℝ) / Real.log (t : ℝ))
          Filter.atTop (nhds B)) := by
  let x := condensedLogWalk b hb
  have hepoch_tend : Filter.Tendsto epochOf Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦
      ⟨2 ^ M, fun t ht ↦ Nat.le_log_of_pow_le (by norm_num) (by omega)⟩
  refine ⟨x, condensedLogWalk_zero b hb, adj_condensedLogWalk_succ b hb,
    ⟨1 / 2, by norm_num, by norm_num, ?_⟩,
    ⟨(Real.log 2)⁻¹, inv_pos.mpr (Real.log_pos (by norm_num)), ?_⟩⟩
  · have herr_tendsto : Filter.Tendsto
        (fun t : ℕ ↦ (((epochOf t + 1) * (epochOf t + 2) + 1 : ℕ) : ℝ) / (t : ℝ))
        Filter.atTop (nhds 0) := by
      have hbound : ∀ᶠ t : ℕ in Filter.atTop,
          0 ≤ (((epochOf t + 1) * (epochOf t + 2) + 1 : ℕ) : ℝ) / (t : ℝ) ∧
          (((epochOf t + 1) * (epochOf t + 2) + 1 : ℕ) : ℝ) / (t : ℝ) ≤
            3 / ((epochOf t + 1 : ℕ) : ℝ) := by
        filter_upwards [(Filter.tendsto_atTop.mp hepoch_tend) 14] with t hm14
        set m := epochOf t
        have h1 : (((m + 1) * (m + 2) + 1 : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast (by nlinarith : (m + 1) * (m + 2) + 1 ≤ 3 * (m + 1) ^ 2)
        have h2 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (t : ℝ) := by
          exact_mod_cast (cube_add_one_le_two_pow_pred m hm14).trans
            (two_pow_pred_le_self (by omega))
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        refine ⟨by positivity, (div_le_div₀ (by positivity) h1 (pow_pos hm_pos 3) h2).trans_eq ?_⟩
        field_simp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_div_atTop_nhds_zero_nat 3).comp
          (Filter.tendsto_add_atTop_nat 1 |>.comp hepoch_tend))
        (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
    have hbounds : ∀ᶠ t : ℕ in Filter.atTop,
        1 / 2 - (2 * (((epochOf t + 1) * (epochOf t + 2) + 1 : ℕ) : ℝ)) / (t : ℝ) ≤
          treeCondensateFraction x t ∧ treeCondensateFraction x t ≤
          1 / 2 + (2 * (((epochOf t + 1) * (epochOf t + 2) + 1 : ℕ) : ℝ)) / (t : ℝ) := by
      filter_upwards [(Filter.tendsto_atTop.mp hepoch_tend) 14] with t hm14
      obtain ⟨hB_le, h2B_le_t, hmax_ge, hmax_le⟩ := condensedLogWalk_maxVisitCount_bounds b hb hm14
      set m := epochOf t; set B := #{i ∈ Finset.Iic t | ¬ isPhaseAStep i}
      have ht_real : (0 : ℝ) < (t : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by positivity) (two_pow_pred_le_self (by omega))
      rw [treeCondensateFraction_def, ProbabilityTheory.walkCondensateFraction_def,
        ← treeMaxVisitCount_def]
      have hB_real : (B : ℝ) ≤ (((m + 1) * (m + 2) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (hB_le.trans (Nat.le_succ _))
      have hge_real : (t : ℝ) - 2 * (B : ℝ) ≤ 2 * (treeMaxVisitCount x t : ℝ) := by
        rw [← show ((t - 2 * B : ℕ) : ℝ) = (t : ℝ) - 2 * (B : ℝ) by
          rw [Nat.cast_sub h2B_le_t]; push_cast; rfl]
        exact_mod_cast hmax_ge
      have hle_real : 2 * (treeMaxVisitCount x t : ℝ) ≤
          (t : ℝ) + 4 * (((m + 1) * (m + 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hmax_le
      refine ⟨by rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ht_real]; linarith,
        by rw [div_le_iff₀ ht_real, add_mul, div_mul_cancel₀ _ ht_real.ne']; linarith⟩
    have h2err : Filter.Tendsto
        (fun t : ℕ ↦ (2 * (((epochOf t + 1) * (epochOf t + 2) + 1 : ℕ) : ℝ)) / (t : ℝ))
        Filter.atTop (nhds 0) := by simpa [mul_div_assoc] using herr_tendsto.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h2err)
      (by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h2err)
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbounds : ∀ᶠ t : ℕ in Filter.atTop,
        ((epochOf t : ℝ) + (-4 : ℤ)) / (((epochOf t : ℝ) + (1 : ℤ)) * Real.log 2) ≤
          (treeRange x t : ℝ) / Real.log (t : ℝ) ∧ (treeRange x t : ℝ) / Real.log (t : ℝ) ≤
          ((epochOf t : ℝ) + (2 : ℤ)) / (((epochOf t : ℝ) + (-1 : ℤ)) * Real.log 2) := by
      filter_upwards [(Filter.tendsto_atTop.mp hepoch_tend) 6] with t hm6
      set m := epochOf t; have h2m_le_t : 2 ^ (m - 1) ≤ t := two_pow_pred_le_self hm6
      have ht_lt_2m1 : t < 2 ^ (m + 1) := by
        have h1 : t < epochStart (m + 1) := lt_epochStart_succ t
        dsimp only [epochStart] at h1; omega
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) h2m_le_t
      have hlog_low : ((m - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (t : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m - 1))
          (by exact_mod_cast h2m_le_t : (2 : ℝ) ^ (m - 1) ≤ (t : ℝ))
      have hlog_high : Real.log (t : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
        simpa [Real.log_pow] using Real.log_le_log ht_pos
          (by exact_mod_cast ht_lt_2m1.le : (t : ℝ) ≤ (2 : ℝ) ^ (m + 1))
      have hm_log_pos : 0 < ((m - 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_pos (by exact_mod_cast (by omega : 0 < m - 1)) hlog2_pos
      have hlog_pos : 0 < Real.log (t : ℝ) := lt_of_lt_of_le hm_log_pos hlog_low
      obtain ⟨hr_low, hr_high⟩ := treeRange_condensedLogWalk_bounds b hb t
      rw [← show ((m - 4 : ℕ) : ℝ) = (m : ℝ) + (-4 : ℤ) by
          rw [Nat.cast_sub (by omega)]; norm_num; ring,
        ← show (((m + 1 : ℕ) : ℝ) * Real.log 2) = ((m : ℝ) + (1 : ℤ)) * Real.log 2 by norm_num,
        ← show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + (2 : ℤ) by norm_num,
        ← show (((m - 1 : ℕ) : ℝ) * Real.log 2) = ((m : ℝ) + (-1 : ℤ)) * Real.log 2 by
          rw [Nat.cast_sub (by omega)]; norm_num; ring]
      exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hr_low) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_high),
        (div_le_div_of_nonneg_left (by positivity) hm_log_pos hlog_low).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hr_high) (by positivity))⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_linear_div_log2 (-4) 1).comp hepoch_tend)
      ((tendsto_linear_div_log2 2 (-1)).comp hepoch_tend)
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

end TreeGeometryAndSeparation

/-! ### 6. Empirical Range Exponent, Susceptibility, and Binder Cumulant -/

section StatisticalObservables

/-- Ordinary least-squares (OLS) slope estimator
`∑ i, (x i - x̄) * (y i - ȳ) / ∑ i, (x i - x̄)^2` used to extract the range exponent `ν_R`. -/
noncomputable def olsRangeExponent {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  let xbar := (∑ i : Fin m, x i) / (m : ℝ); let ybar := (∑ i : Fin m, y i) / (m : ℝ)
  (∑ i : Fin m, (x i - xbar) * (y i - ybar)) / (∑ i : Fin m, (x i - xbar) ^ 2)
/-- Definitional expansion of `olsRangeExponent`. -/
theorem olsRangeExponent_def {m : ℕ} (x y : Fin m → ℝ) : olsRangeExponent x y =
      (∑ i : Fin m, (x i - (∑ j : Fin m, x j) / (m : ℝ)) * (y i - (∑ j : Fin m, y j) / (m : ℝ))) /
      (∑ i : Fin m, (x i - (∑ j : Fin m, x j) / (m : ℝ)) ^ 2) := rfl

/-- Exact affine recovery: if `y i = c₀ + ν * x i` for all `i` and `x` takes at least two
distinct values, then `olsRangeExponent x y = ν`. -/
theorem olsRangeExponent_affine {m : ℕ} {x y : Fin m → ℝ} {c₀ ν : ℝ}
    (haff : ∀ i : Fin m, y i = c₀ + ν * x i) (hne : ∃ i j : Fin m, x i ≠ x j) :
    olsRangeExponent x y = ν := by
  obtain ⟨i₀, j₀, hij⟩ := hne
  have hm_pos : 0 < m := Fin.pos i₀; have hm_ne : (m : ℝ) ≠ 0 := by positivity
  let xbar := (∑ i : Fin m, x i) / (m : ℝ); let ybar := (∑ i : Fin m, y i) / (m : ℝ)
  have hybar : ybar = c₀ + ν * xbar := by
    dsimp only [ybar, xbar]
    simp_rw [haff, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; field_simp
  have hdev : ∀ i : Fin m, y i - ybar = ν * (x i - xbar) := fun i ↦ by rw [haff i, hybar]; ring
  have hSxx_pos : 0 < ∑ i : Fin m, (x i - xbar) ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k : Fin m, x k - xbar ≠ 0 := by
      by_cases hi : x i₀ - xbar = 0
      · exact ⟨j₀, fun hj ↦ hij (by linarith)⟩
      · exact ⟨i₀, hi⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hk)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i - xbar)) (Finset.mem_univ k))
  rw [olsRangeExponent_def]
  change (∑ i : Fin m, (x i - xbar) * (y i - ybar)) / (∑ i : Fin m, (x i - xbar) ^ 2) = ν
  simp_rw [hdev, show ∀ i : Fin m, (x i - xbar) * (ν * (x i - xbar)) = ν * (x i - xbar) ^ 2
    from fun i ↦ by ring, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ ν hSxx_pos.ne'

/-- Log-log OLS range exponent estimator from positive times `t` and positive range estimates `R`.
-/
noncomputable def logRangeOlsExponent {m : ℕ} (t : Fin m → ℕ) (R : Fin m → ℝ) : ℝ :=
  olsRangeExponent (fun i ↦ Real.log (t i : ℝ)) (fun i ↦ Real.log (R i))

/-- Power-law recovery: if `R i = A * (t i : ℝ) ^ ν` with `0 < A`, `1 ≤ t i`, and `t` takes at
least two distinct values, then `logRangeOlsExponent t R = ν`. -/
theorem logRangeOlsExponent_powerLaw {m : ℕ} {t : Fin m → ℕ} {R : Fin m → ℝ} {A ν : ℝ}
    (hA : 0 < A) (ht : ∀ i : Fin m, 1 ≤ t i)
    (hpow : ∀ i : Fin m, R i = A * (t i : ℝ) ^ ν) (hne : ∃ i j : Fin m, t i ≠ t j) :
    logRangeOlsExponent t R = ν := by
  refine olsRangeExponent_affine (c₀ := Real.log A) (ν := ν) (fun i ↦ ?_) ?_
  · have hti_pos : (0 : ℝ) < (t i : ℝ) := by exact_mod_cast ht i
    rw [hpow i, Real.log_mul hA.ne' (Real.rpow_pos_of_pos hti_pos ν).ne', Real.log_rpow hti_pos]
  · obtain ⟨i, j, hij⟩ := hne
    have hti : (0 : ℝ) < (t i : ℝ) := by exact_mod_cast ht i
    have htj : (0 : ℝ) < (t j : ℝ) := by exact_mod_cast ht j
    exact ⟨i, j, fun hlog ↦ hij (by exact_mod_cast Real.log_injOn_pos hti htj hlog)⟩

/-- Condensate susceptibility `χ(t) = t * Var(m₁(t))` under trajectory measure `P`. -/
noncomputable def condensateSusceptibility {b : ℕ} (P : Measure (ℕ → TreeVertex b))
    (t : ℕ) : ℝ := (t : ℝ) * ProbabilityTheory.variance (fun x ↦ treeCondensateFraction x t) P
/-- Definitional expansion of `condensateSusceptibility`. -/
theorem condensateSusceptibility_def {b} (P : Measure (ℕ → TreeVertex b)) (t : ℕ) :
    condensateSusceptibility P t =
      (t : ℝ) * ProbabilityTheory.variance (fun x ↦ treeCondensateFraction x t) P := rfl
/-- Condensate susceptibility is always nonnegative. -/
theorem condensateSusceptibility_nonneg {b} (P : Measure (ℕ → TreeVertex b)) (t : ℕ) :
    0 ≤ condensateSusceptibility P t :=
  mul_nonneg (Nat.cast_nonneg t) (ProbabilityTheory.variance_nonneg _ P)
/-- At `t = 0`, `condensateSusceptibility P 0 = 0`. -/
@[simp, grind =] theorem condensateSusceptibility_zero {b} (P : Measure (ℕ → TreeVertex b)) :
    condensateSusceptibility P 0 = 0 := by
  rw [condensateSusceptibility_def, Nat.cast_zero, zero_mul]

/-- Fourth-order Binder cumulant `U = 1 - E[X^4] / (3 * E[X^2]^2)`. -/
noncomputable def binderCumulant {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) : ℝ :=
  1 - (∫ ω, X ω ^ 4 ∂P) / (3 * (∫ ω, X ω ^ 2 ∂P) ^ 2)
/-- Definitional expansion of `binderCumulant`. -/
theorem binderCumulant_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    binderCumulant X P = 1 - (∫ ω, X ω ^ 4 ∂P) / (3 * (∫ ω, X ω ^ 2 ∂P) ^ 2) := rfl

/-- In a pure deterministic condensate (`X = c ≠ 0` almost surely under a probability measure),
the Binder cumulant equals `2 / 3`. -/
theorem binderCumulant_const {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} (hc : c ≠ 0) (hX : X =ᵐ[P] fun _ ↦ c) :
    binderCumulant X P = 2 / 3 := by
  have h4 : (fun ω ↦ X ω ^ 4) =ᵐ[P] fun _ ↦ c ^ 4 := by filter_upwards [hX] with ω hω; rw [hω]
  have h2 : (fun ω ↦ X ω ^ 2) =ᵐ[P] fun _ ↦ c ^ 2 := by filter_upwards [hX] with ω hω; rw [hω]
  rw [binderCumulant_def, integral_congr_ae h4, integral_congr_ae h2, integral_const,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, one_smul]
  field_simp; ring

private lemma integral_bimodal_pow {p c : ℝ} (hp0 : 0 ≤ p) (k : ℕ) (hk : 0 < k) :
    ∫ x : ℝ, x ^ k ∂(ENNReal.ofReal p • Measure.dirac c +
      ENNReal.ofReal (1 - p) • Measure.dirac 0) = p * c ^ k := by
  let μ₁ : Measure ℝ := ENNReal.ofReal p • Measure.dirac c
  let μ₂ : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac 0
  change ∫ x : ℝ, x ^ k ∂(μ₁ + μ₂) = p * c ^ k
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp0, zero_pow hk.ne']
  simp

/-- For a two-mode coexistence distribution `p • δ_c + (1 - p) • δ_0` (`0 < p ≤ 1`, `c ≠ 0`),
the mixture is a probability measure and its Binder cumulant equals `1 - 1 / (3 * p)` (becoming
negative whenever `p < 1 / 3`). -/
theorem binderCumulant_bimodal {p c : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hc : c ≠ 0) :
    IsProbabilityMeasure
        (ENNReal.ofReal p • Measure.dirac c + ENNReal.ofReal (1 - p) • Measure.dirac 0) ∧
      binderCumulant id
          (ENNReal.ofReal p • Measure.dirac c + ENNReal.ofReal (1 - p) • Measure.dirac 0) =
        1 - 1 / (3 * p) := by
  refine ⟨⟨?_⟩, ?_⟩
  · change (ENNReal.ofReal p • Measure.dirac c) Set.univ +
      (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) Set.univ = 1
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp0.le (sub_nonneg.mpr hp1)]
    norm_num
  · rw [binderCumulant_def]; simp_rw [id_eq]
    rw [integral_bimodal_pow hp0.le 4 (by omega), integral_bimodal_pow hp0.le 2 (by omega)]
    field_simp

/-- Universal upper bound `U ≤ 2 / 3` for any square- and fourth-power-integrable observable
with nonvanishing second moment under a probability measure. -/
theorem binderCumulant_le_two_thirds {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX4 : Integrable (fun ω ↦ X ω ^ 4) P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hne : ∫ ω, X ω ^ 2 ∂P ≠ 0) : binderCumulant X P ≤ 2 / 3 := by
  let m := ∫ ω, X ω ^ 2 ∂P
  have hint1 : Integrable (fun ω ↦ X ω ^ 4 - 2 * m * X ω ^ 2) P := hX4.sub (hX2.const_mul (2 * m))
  have hnonneg : 0 ≤ ∫ ω, (X ω ^ 2 - m) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have heq : ∫ ω, (X ω ^ 2 - m) ^ 2 ∂P = (∫ ω, X ω ^ 4 ∂P) - m ^ 2 := by
    have hfun : (fun ω ↦ (X ω ^ 2 - m) ^ 2) =
        fun ω ↦ (X ω ^ 4 - 2 * m * X ω ^ 2) + m ^ 2 := by ext ω; ring
    rw [hfun, integral_add hint1 (integrable_const (m ^ 2)),
      integral_sub hX4 (hX2.const_mul (2 * m)), integral_const_mul, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    change (∫ ω, X ω ^ 4 ∂P) - 2 * m * m + m ^ 2 = (∫ ω, X ω ^ 4 ∂P) - m ^ 2; ring
  have hsq_le : m ^ 2 ≤ ∫ ω, X ω ^ 4 ∂P := by linarith
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hne
  rw [binderCumulant_def]
  change 1 - (∫ ω, X ω ^ 4 ∂P) / (3 * m ^ 2) ≤ 2 / 3
  have hdiv : 1 / 3 ≤ (∫ ω, X ω ^ 4 ∂P) / (3 * m ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- Benchmark check: a two-mode coexistence distribution with condensate probability `p = 1 / 4`
gives negative Binder cumulant `U = -1 / 3`. -/
theorem benchmark_binderCumulant_bimodal :
    binderCumulant id
        (ENNReal.ofReal (1 / 4) • Measure.dirac 2 +
          ENNReal.ofReal (1 - 1 / 4) • Measure.dirac 0) =
      -1 / 3 := by
  rw [(binderCumulant_bimodal (by norm_num) (by norm_num) (by norm_num)).2]; norm_num

end StatisticalObservables

end Papers.arxiv_2607_16971
