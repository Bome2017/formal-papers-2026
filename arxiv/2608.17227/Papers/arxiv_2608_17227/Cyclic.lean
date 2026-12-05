module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Pournader, "Completing the Boundary
   Case of the Mahmoodian-Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions
   of Complete Tripartite Graphs", arXiv:2608.17227 (arXiv:2608.17227v1),
   https://arxiv.org/abs/2608.17227v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2608_17227.Defs
public import Papers.arxiv_2608_17227.Param

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic 5-Cycle Decomposition of $K_{ga, gb, ab}$

Explicit cyclic $5$-cycle decomposition of the primitive boundary graph $K_{ga, gb, ab}$
for odd positive integers $g, a, b$ satisfying $a + b = 4 g$ and $g \le a \le b$, together with
edge-difference partition verification, cycle type counts, and the concrete $K_{35, 65, 91}$
example.

## Main declarations

* `Papers.arxiv_2608_17227.cyclicVertexA`,
  `Papers.arxiv_2608_17227.cyclicVertexB`,
  `Papers.arxiv_2608_17227.cyclicVertexC`: vertex constructors for the three partite sets
  `ZMod g × ZMod a`, `ZMod g × ZMod b`, and `ZMod a × ZMod b`.
* `Papers.arxiv_2608_17227.zmod_g_partition`,
  `Papers.arxiv_2608_17227.zmod_a_partition`,
  `Papers.arxiv_2608_17227.zmod_b_partition`: block partitions of `ZMod g`, `ZMod a`, and
  `ZMod b`.
* `Papers.arxiv_2608_17227.familyICycle`, `Papers.arxiv_2608_17227.familyIICycle`,
  `Papers.arxiv_2608_17227.familyICycle_isCycle`,
  `Papers.arxiv_2608_17227.familyIICycle_isCycle`: the two explicit $5$-cycle families and
  proofs that each walk is a $5$-cycle.
* `Papers.arxiv_2608_17227.deltaAB`, `Papers.arxiv_2608_17227.deltaAC`,
  `Papers.arxiv_2608_17227.deltaBC`: cyclic edge-difference maps between the parts.
* `Papers.arxiv_2608_17227.familyICycle_edge_diffs`,
  `Papers.arxiv_2608_17227.familyIICycle_edge_diffs`,
  `Papers.arxiv_2608_17227.cyclicGraph_edge_existsUnique`: verification of the
  edge-difference table and unique edge membership across both families.
* `Papers.arxiv_2608_17227.cyclic_hasFiveCycleDecomposition`: every primitive odd boundary
  graph $K_{ga, gb, ab}$ admits a $5$-cycle decomposition.
* `Papers.arxiv_2608_17227.cyclic_decomp_counts`: explicit cycle decomposition witness with
  exact $B$-singleton, $A$-singleton, $C$-singleton, total cycle, and edge counts, agreeing with
  the forced singleton formulas.
* `Papers.arxiv_2608_17227.example_K35_65_91`,
  `Papers.arxiv_2608_17227.example_K35_65_91_counts`: the worked example $K_{35, 65, 91}$.

## Source correspondence

Anchored to `tripartite_5_cycle.tex` (arXiv:2608.17227v1):

* Section 3, lines 272–305 (`(15)`–`(17)`): `cyclicVertexA`, `cyclicVertexB`, `cyclicVertexC`,
  `zmod_g_partition`, `zmod_a_partition`, `zmod_b_partition`.
* Section 3, lines 306–347 (`(18)`–`(19)`): `familyICycle`, `familyIICycle`,
  `familyICycle_isCycle`, `familyIICycle_isCycle`.
* Section 3, lines 350–402 (`\label{lem:cyclic}`, `(20)`): `deltaAB`, `deltaAC`, `deltaBC`,
  `familyICycle_edge_diffs`, `familyIICycle_edge_diffs`, `cyclicGraph_edge_existsUnique`,
  `cyclic_hasFiveCycleDecomposition`.
* Section 3, lines 404–420: `cyclic_decomp_counts`.
* Section 4, lines 463–495: `example_K35_65_91`, `example_K35_65_91_counts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17227

open SimpleGraph Finset

section Vertices

/-- Vertex `A_{x, i}` in the first partite set `ZMod g × ZMod a` of the cyclic graph
`completeMultipartiteGraph ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b]`. -/
def cyclicVertexA {g a b : ℕ} (x : ZMod g) (i : ZMod a) :
    Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t :=
  ⟨0, (x, i)⟩

/-- Definitional expansion of `cyclicVertexA`. -/
theorem cyclicVertexA_def {g a b : ℕ} (x : ZMod g) (i : ZMod a) :
    cyclicVertexA (b := b) x i = ⟨0, (x, i)⟩ := by
  rfl

/-- Vertex `B_{y, j}` in the second partite set `ZMod g × ZMod b` of the cyclic graph
`completeMultipartiteGraph ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b]`. -/
def cyclicVertexB {g a b : ℕ} (y : ZMod g) (j : ZMod b) :
    Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t :=
  ⟨1, (y, j)⟩

/-- Definitional expansion of `cyclicVertexB`. -/
theorem cyclicVertexB_def {g a b : ℕ} (y : ZMod g) (j : ZMod b) :
    cyclicVertexB (a := a) y j = ⟨1, (y, j)⟩ := by
  rfl

/-- Vertex `C_{z, k}` in the third partite set `ZMod a × ZMod b` of the cyclic graph
`completeMultipartiteGraph ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b]`. -/
def cyclicVertexC {g a b : ℕ} (z : ZMod a) (k : ZMod b) :
    Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t :=
  ⟨2, (z, k)⟩

/-- Definitional expansion of `cyclicVertexC`. -/
theorem cyclicVertexC_def {g a b : ℕ} (z : ZMod a) (k : ZMod b) :
    cyclicVertexC (g := g) z k = ⟨2, (z, k)⟩ := by
  rfl

@[simp, grind =]
theorem cyclicVertexA_fst {g a b : ℕ} (x : ZMod g) (i : ZMod a) :
    (cyclicVertexA (b := b) x i).1 = 0 := by
  rfl

@[simp, grind =]
theorem cyclicVertexB_fst {g a b : ℕ} (y : ZMod g) (j : ZMod b) :
    (cyclicVertexB (a := a) y j).1 = 1 := by
  rfl

@[simp, grind =]
theorem cyclicVertexC_fst {g a b : ℕ} (z : ZMod a) (k : ZMod b) :
    (cyclicVertexC (g := g) z k).1 = 2 := by
  rfl

@[simp, grind =]
theorem cyclicVertexA_inj {g a b : ℕ} (x x' : ZMod g) (i i' : ZMod a) :
    cyclicVertexA (b := b) x i = cyclicVertexA (b := b) x' i' ↔ x = x' ∧ i = i' :=
  ⟨fun h ↦ Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp h).2), by rintro ⟨rfl, rfl⟩; rfl⟩

@[simp, grind =]
theorem cyclicVertexB_inj {g a b : ℕ} (y y' : ZMod g) (j j' : ZMod b) :
    cyclicVertexB (a := a) y j = cyclicVertexB (a := a) y' j' ↔ y = y' ∧ j = j' :=
  ⟨fun h ↦ Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp h).2), by rintro ⟨rfl, rfl⟩; rfl⟩

@[simp, grind =]
theorem cyclicVertexC_inj {g a b : ℕ} (z z' : ZMod a) (k k' : ZMod b) :
    cyclicVertexC (g := g) z k = cyclicVertexC (g := g) z' k' ↔ z = z' ∧ k = k' :=
  ⟨fun h ↦ Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp h).2), by rintro ⟨rfl, rfl⟩; rfl⟩

@[simp]
theorem cyclicVertexA_ne_cyclicVertexB {g a b : ℕ} (x : ZMod g) (i : ZMod a)
    (y : ZMod g) (j : ZMod b) :
    cyclicVertexA (b := b) x i ≠ cyclicVertexB (a := a) y j := by
  intro h
  have := congrArg Sigma.fst h
  simp at this

@[simp]
theorem cyclicVertexB_ne_cyclicVertexA {g a b : ℕ} (y : ZMod g) (j : ZMod b)
    (x : ZMod g) (i : ZMod a) :
    cyclicVertexB (a := a) y j ≠ cyclicVertexA (b := b) x i :=
  (cyclicVertexA_ne_cyclicVertexB x i y j).symm

@[simp]
theorem cyclicVertexA_ne_cyclicVertexC {g a b : ℕ} (x : ZMod g) (i : ZMod a)
    (z : ZMod a) (k : ZMod b) :
    cyclicVertexA (b := b) x i ≠ cyclicVertexC (g := g) z k := by
  intro h
  have := congrArg Sigma.fst h
  simp at this

@[simp]
theorem cyclicVertexC_ne_cyclicVertexA {g a b : ℕ} (z : ZMod a) (k : ZMod b)
    (x : ZMod g) (i : ZMod a) :
    cyclicVertexC (g := g) z k ≠ cyclicVertexA (b := b) x i :=
  (cyclicVertexA_ne_cyclicVertexC x i z k).symm

@[simp]
theorem cyclicVertexB_ne_cyclicVertexC {g a b : ℕ} (y : ZMod g) (j : ZMod b)
    (z : ZMod a) (k : ZMod b) :
    cyclicVertexB (a := a) y j ≠ cyclicVertexC (g := g) z k := by
  intro h
  have := congrArg Sigma.fst h
  simp at this

@[simp]
theorem cyclicVertexC_ne_cyclicVertexB {g a b : ℕ} (z : ZMod a) (k : ZMod b)
    (y : ZMod g) (j : ZMod b) :
    cyclicVertexC (g := g) z k ≠ cyclicVertexB (a := a) y j :=
  (cyclicVertexB_ne_cyclicVertexC y j z k).symm

end Vertices

section BlockPartitions

private lemma zmod_partition_Ico {n m : ℕ} [NeZero n] (hm : m ≤ n) :
    let S₁ := (Finset.range m).image (Nat.cast : ℕ → ZMod n)
    let S₂ := (Finset.Ico m n).image (Nat.cast : ℕ → ZMod n)
    S₁.card = m ∧ S₂.card = n - m ∧ Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.univ := by
  intro S₁ S₂
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod n) {k | k < n} := by
    intro x hx y hy hxy
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hval
  have hcard1 : S₁.card = m := by
    rw [Finset.card_image_of_injOn (hinj.mono (fun k hk ↦ ?_)), Finset.card_range]
    rw [Finset.mem_coe, Finset.mem_range] at hk
    exact lt_of_lt_of_le hk hm
  have hcard2 : S₂.card = n - m := by
    rw [Finset.card_image_of_injOn (hinj.mono (fun k hk ↦ ?_)), Nat.card_Ico]
    rw [Finset.mem_coe, Finset.mem_Ico] at hk
    exact hk.2
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_image] at hd1 hd2
    rcases hd1 with ⟨k₁, hk₁, rfl⟩
    rcases hd2 with ⟨k₂, hk₂, hkeq⟩
    rw [Finset.mem_range] at hk₁
    rw [Finset.mem_Ico] at hk₂
    have hval := congrArg ZMod.val hkeq
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hk₁ hm), ZMod.val_natCast_of_lt hk₂.2] at hval
    omega
  have huniv : S₁ ∪ S₂ = Finset.univ := by
    ext d
    dsimp only [S₁, S₂]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico,
      Finset.mem_univ, iff_true]
    have hdlt : d.val < n := ZMod.val_lt d
    by_cases hdm : d.val < m
    · left
      exact ⟨d.val, hdm, ZMod.natCast_zmod_val d⟩
    · right
      exact ⟨d.val, ⟨le_of_not_gt hdm, hdlt⟩, ZMod.natCast_zmod_val d⟩
  exact ⟨hcard1, hcard2, hdisj, huniv⟩

/-- Block decomposition of `ZMod g` into `{0, ..., u - 1}` and `{u, ..., g - 1}`
when `u + v = g`. -/
theorem zmod_g_partition {g u v : ℕ} [NeZero g] (huv : u + v = g) :
    let U := (Finset.range u).image (Nat.cast : ℕ → ZMod g)
    let V := (Finset.Ico u g).image (Nat.cast : ℕ → ZMod g)
    U.card = u ∧ V.card = v ∧ Disjoint U V ∧ U ∪ V = Finset.univ := by
  have hu : u ≤ g := by omega
  have hp := zmod_partition_Ico hu
  simpa [show g - u = v by omega] using hp

/-- Block decomposition of `ZMod a` into `{0, ..., 3u - 1}` and `{3u, ..., 3u + v - 1}`
when `3 * u + v = a`. -/
theorem zmod_a_partition {a u v : ℕ} [NeZero a] (hau : 3 * u + v = a) :
    let A₁ := (Finset.range (3 * u)).image (Nat.cast : ℕ → ZMod a)
    let A₂ := (Finset.Ico (3 * u) a).image (Nat.cast : ℕ → ZMod a)
    A₁.card = 3 * u ∧ A₂.card = v ∧ Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = Finset.univ := by
  have hu : 3 * u ≤ a := by omega
  have hp := zmod_partition_Ico hu
  simpa [show a - 3 * u = v by omega] using hp

/-- Block decomposition of `ZMod b` into `{0, ..., u - 1}` and `{u, ..., u + 3v - 1}`
when `u + 3 * v = b`. -/
theorem zmod_b_partition {b u v : ℕ} [NeZero b] (hbv : u + 3 * v = b) :
    let B₁ := (Finset.range u).image (Nat.cast : ℕ → ZMod b)
    let B₂ := (Finset.Ico u b).image (Nat.cast : ℕ → ZMod b)
    B₁.card = u ∧ B₂.card = 3 * v ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = Finset.univ := by
  have hu : u ≤ b := by omega
  have hp := zmod_partition_Ico hu
  simpa [show b - u = 3 * v by omega] using hp

end BlockPartitions

section CycleFamilies

private lemma five_step_isCycle {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h₀ : G.Adj v₀ v₁) (h₁ : G.Adj v₁ v₂) (h₂ : G.Adj v₂ v₃) (h₃ : G.Adj v₃ v₄)
    (h₄ : G.Adj v₄ v₀)
    (hnodup : [v₁, v₂, v₃, v₄, v₀].Nodup)
    (hedges : s(v₀, v₁) ∉ [s(v₁, v₂), s(v₂, v₃), s(v₃, v₄), s(v₄, v₀)]) :
    (Walk.cons h₀
      (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ (Walk.cons h₄ Walk.nil))))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    simpa [Walk.support_cons, Walk.support_nil] using hnodup
  · simpa [Walk.edges, Walk.darts] using hedges

/-- Explicit $5$-cycle of Family I indexed by `q : Fin u` and
`(x, i, j) : ZMod g × ZMod a × ZMod b`:
`B_{x + q, j} → A_{x, i} → C_{i + 3q, j} → A_{x, i - 1} → C_{i + 3q + 1, j + q} → B_{x + q, j}`. -/
def familyICycle {g a b u : ℕ} (q : Fin u) (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (completeMultipartiteGraph ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b]).Walk
      (cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j)
      (cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j) :=
  let v₀ := cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j
  let v₁ := cyclicVertexA (b := b) x i
  let v₂ := cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a)) j
  let v₃ := cyclicVertexA (b := b) x (i - 1)
  let v₄ := cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a) + 1) (j + (q.1 : ZMod b))
  Walk.cons' v₀ v₁ v₀ (by simp [v₀, v₁])
    (Walk.cons' v₁ v₂ v₀ (by simp [v₁, v₂])
      (Walk.cons' v₂ v₃ v₀ (by simp [v₂, v₃])
        (Walk.cons' v₃ v₄ v₀ (by simp [v₃, v₄])
          (Walk.cons' v₄ v₀ v₀ (by simp [v₄, v₀]) Walk.nil))))

/-- Definitional expansion of `familyICycle`. -/
theorem familyICycle_def {g a b u : ℕ} (q : Fin u) (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    familyICycle q x i j =
      (let v₀ := cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j
       let v₁ := cyclicVertexA (b := b) x i
       let v₂ := cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a)) j
       let v₃ := cyclicVertexA (b := b) x (i - 1)
       let v₄ := cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a) + 1) (j + (q.1 : ZMod b))
       Walk.cons' v₀ v₁ v₀ (by simp [v₀, v₁])
         (Walk.cons' v₁ v₂ v₀ (by simp [v₁, v₂])
           (Walk.cons' v₂ v₃ v₀ (by simp [v₂, v₃])
             (Walk.cons' v₃ v₄ v₀ (by simp [v₃, v₄])
               (Walk.cons' v₄ v₀ v₀ (by simp [v₄, v₀]) Walk.nil))))) := by
  rfl

/-- Every Family I walk has length `5`. -/
@[simp]
theorem familyICycle_length {g a b u : ℕ} (q : Fin u) (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (familyICycle q x i j).length = 5 := by
  rfl

/-- Support tail of `familyICycle q x i j`. -/
theorem familyICycle_support_tail {g a b u : ℕ} (q : Fin u)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (familyICycle q x i j).support.tail =
      [cyclicVertexA (b := b) x i,
       cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a)) j,
       cyclicVertexA (b := b) x (i - 1),
       cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a) + 1) (j + (q.1 : ZMod b)),
       cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j] := by
  rfl

/-- Edge list of `familyICycle q x i j`. -/
theorem familyICycle_edges {g a b u : ℕ} (q : Fin u) (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (familyICycle q x i j).edges =
      [s(cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j, cyclicVertexA (b := b) x i),
       s(cyclicVertexA (b := b) x i, cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a)) j),
       s(cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a)) j, cyclicVertexA (b := b) x (i - 1)),
       s(cyclicVertexA (b := b) x (i - 1),
         cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a) + 1) (j + (q.1 : ZMod b))),
       s(cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a) + 1) (j + (q.1 : ZMod b)),
         cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j)] := by
  rfl

/-- Explicit $5$-cycle of Family II indexed by `p : Fin v` and
`(x, i, j) : ZMod g × ZMod a × ZMod b` (with shift parameter `u : ℕ`):
`A_{x, i} → B_{x + u + p, j} → C_{i, j + u + 3p} → B_{x + u + p, j - 1} →
C_{i + 3u + p, j + u + 3p + 1} → A_{x, i}`. -/
def familyIICycle {g a b : ℕ} (u : ℕ) {v : ℕ} (p : Fin v)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (completeMultipartiteGraph ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b]).Walk
      (cyclicVertexA (b := b) x i)
      (cyclicVertexA (b := b) x i) :=
  let v₀ := cyclicVertexA (b := b) x i
  let v₁ := cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) j
  let v₂ := cyclicVertexC (g := g) i (j + (u : ZMod b) + 3 * (p.1 : ZMod b))
  let v₃ := cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) (j - 1)
  let v₄ := cyclicVertexC (g := g) (i + 3 * (u : ZMod a) + (p.1 : ZMod a))
    (j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1)
  Walk.cons' v₀ v₁ v₀ (by simp [v₀, v₁])
    (Walk.cons' v₁ v₂ v₀ (by simp [v₁, v₂])
      (Walk.cons' v₂ v₃ v₀ (by simp [v₂, v₃])
        (Walk.cons' v₃ v₄ v₀ (by simp [v₃, v₄])
          (Walk.cons' v₄ v₀ v₀ (by simp [v₄, v₀]) Walk.nil))))

/-- Definitional expansion of `familyIICycle`. -/
theorem familyIICycle_def {g a b : ℕ} (u : ℕ) {v : ℕ} (p : Fin v)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    familyIICycle u p x i j =
      (let v₀ := cyclicVertexA (b := b) x i
       let v₁ := cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) j
       let v₂ := cyclicVertexC (g := g) i (j + (u : ZMod b) + 3 * (p.1 : ZMod b))
       let v₃ := cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) (j - 1)
       let v₄ := cyclicVertexC (g := g) (i + 3 * (u : ZMod a) + (p.1 : ZMod a))
         (j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1)
       Walk.cons' v₀ v₁ v₀ (by simp [v₀, v₁])
         (Walk.cons' v₁ v₂ v₀ (by simp [v₁, v₂])
           (Walk.cons' v₂ v₃ v₀ (by simp [v₂, v₃])
             (Walk.cons' v₃ v₄ v₀ (by simp [v₃, v₄])
               (Walk.cons' v₄ v₀ v₀ (by simp [v₄, v₀]) Walk.nil))))) := by
  rfl

/-- Every Family II walk has length `5`. -/
@[simp]
theorem familyIICycle_length {g a b : ℕ} (u : ℕ) {v : ℕ} (p : Fin v)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (familyIICycle u p x i j).length = 5 := by
  rfl

/-- Support tail of `familyIICycle u p x i j`. -/
theorem familyIICycle_support_tail {g a b : ℕ} (u : ℕ) {v : ℕ} (p : Fin v)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (familyIICycle u p x i j).support.tail =
      [cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) j,
       cyclicVertexC (g := g) i (j + (u : ZMod b) + 3 * (p.1 : ZMod b)),
       cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) (j - 1),
       cyclicVertexC (g := g) (i + 3 * (u : ZMod a) + (p.1 : ZMod a))
         (j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1),
       cyclicVertexA (b := b) x i] := by
  rfl

/-- Edge list of `familyIICycle u p x i j`. -/
theorem familyIICycle_edges {g a b : ℕ} (u : ℕ) {v : ℕ} (p : Fin v)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (familyIICycle u p x i j).edges =
      [s(cyclicVertexA (b := b) x i,
         cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) j),
       s(cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) j,
         cyclicVertexC (g := g) i (j + (u : ZMod b) + 3 * (p.1 : ZMod b))),
       s(cyclicVertexC (g := g) i (j + (u : ZMod b) + 3 * (p.1 : ZMod b)),
         cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) (j - 1)),
       s(cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) (j - 1),
         cyclicVertexC (g := g) (i + 3 * (u : ZMod a) + (p.1 : ZMod a))
           (j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1)),
       s(cyclicVertexC (g := g) (i + 3 * (u : ZMod a) + (p.1 : ZMod a))
           (j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1),
         cyclicVertexA (b := b) x i)] := by
  rfl

private lemma one_ne_zero_zmod_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have hle := Nat.le_of_dvd (by decide) h1
  omega

private lemma zmod_ne_sub_one {n : ℕ} (hn : 2 ≤ n) (z : ZMod n) : z ≠ z - 1 := by
  intro h
  apply one_ne_zero_zmod_of_two_le hn
  calc
    (1 : ZMod n) = z - (z - 1) := by ring
    _ = 0 := by rw [← h, sub_self]

private lemma zmod_ne_add_one {n : ℕ} (hn : 2 ≤ n) (z : ZMod n) : z ≠ z + 1 := by
  intro h
  apply one_ne_zero_zmod_of_two_le hn
  calc
    (1 : ZMod n) = (z + 1) - z := by ring
    _ = 0 := by rw [← h, sub_self]

/-- Every Family I walk is a simple cycle when `3 ≤ a`. -/
theorem familyICycle_isCycle {g a b u : ℕ} (ha : 3 ≤ a) (q : Fin u)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (familyICycle q x i j).IsCycle := by
  apply five_step_isCycle
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨by simp, ?_, by simp, by simp⟩,
      ⟨by simp, ?_, by simp⟩, ⟨by simp, by simp⟩, by simp⟩
    · intro h
      have hi : i = i - 1 := (cyclicVertexA_inj x x i (i - 1)).mp h |>.2
      exact zmod_ne_sub_one (by omega) i hi
    · intro h
      have h1 : i + 3 * (q.1 : ZMod a) = i + 3 * (q.1 : ZMod a) + 1 :=
        (cyclicVertexC_inj _ _ _ _).mp h |>.1
      exact zmod_ne_add_one (by omega) (i + 3 * (q.1 : ZMod a)) h1
  · simp

/-- Every Family II walk is a simple cycle when `3 ≤ b`. -/
theorem familyIICycle_isCycle {g a b : ℕ} (hb : 3 ≤ b) (u : ℕ) {v : ℕ} (p : Fin v)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (familyIICycle u p x i j).IsCycle := by
  apply five_step_isCycle
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨by simp, ?_, by simp, by simp⟩,
      ⟨by simp, ?_, by simp⟩, ⟨by simp, by simp⟩, by simp⟩
    · intro h
      have hj : j = j - 1 := (cyclicVertexB_inj _ _ j (j - 1)).mp h |>.2
      exact zmod_ne_sub_one (by omega) j hj
    · intro h
      have h1 : j + (u : ZMod b) + 3 * (p.1 : ZMod b) =
          j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1 :=
        (cyclicVertexC_inj _ _ _ _).mp h |>.2
      exact zmod_ne_add_one (by omega) (j + (u : ZMod b) + 3 * (p.1 : ZMod b)) h1
  · simp

end CycleFamilies

section EdgePartition

/-- Cyclic difference on `A–B` edges: `Δ_{AB}(A_{x, i}, B_{y, j}) = y - x ∈ ZMod g`. -/
def deltaAB {g a b : ℕ} (xi : ZMod g × ZMod a) (yj : ZMod g × ZMod b) : ZMod g :=
  yj.1 - xi.1

/-- Definitional expansion of `deltaAB`. -/
theorem deltaAB_def {g a b : ℕ} (xi : ZMod g × ZMod a) (yj : ZMod g × ZMod b) :
    deltaAB xi yj = yj.1 - xi.1 := by
  rfl

@[simp, grind =]
theorem deltaAB_apply {g a b : ℕ} (x : ZMod g) (i : ZMod a) (y : ZMod g) (j : ZMod b) :
    deltaAB (x, i) (y, j) = y - x := by
  rfl

/-- Cyclic difference on `A–C` edges: `Δ_{AC}(A_{x, i}, C_{z, k}) = z - i ∈ ZMod a`. -/
def deltaAC {g a b : ℕ} (xi : ZMod g × ZMod a) (zk : ZMod a × ZMod b) : ZMod a :=
  zk.1 - xi.2

/-- Definitional expansion of `deltaAC`. -/
theorem deltaAC_def {g a b : ℕ} (xi : ZMod g × ZMod a) (zk : ZMod a × ZMod b) :
    deltaAC xi zk = zk.1 - xi.2 := by
  rfl

@[simp, grind =]
theorem deltaAC_apply {g a b : ℕ} (x : ZMod g) (i : ZMod a) (z : ZMod a) (k : ZMod b) :
    deltaAC (x, i) (z, k) = z - i := by
  rfl

/-- Cyclic difference on `B–C` edges: `Δ_{BC}(B_{y, j}, C_{z, k}) = k - j ∈ ZMod b`. -/
def deltaBC {g a b : ℕ} (yj : ZMod g × ZMod b) (zk : ZMod a × ZMod b) : ZMod b :=
  zk.2 - yj.2

/-- Definitional expansion of `deltaBC`. -/
theorem deltaBC_def {g a b : ℕ} (yj : ZMod g × ZMod b) (zk : ZMod a × ZMod b) :
    deltaBC yj zk = zk.2 - yj.2 := by
  rfl

@[simp, grind =]
theorem deltaBC_apply {g a b : ℕ} (y : ZMod g) (j : ZMod b) (z : ZMod a) (k : ZMod b) :
    deltaBC (y, j) (z, k) = k - j := by
  rfl

/-- Edge-difference partition values for Family I: the `A–B` difference is `q`, the
three `A–C` differences are `3q`, `3q + 1`, `3q + 2`, and the `B–C` difference is `q`. -/
theorem familyICycle_edge_diffs {g a b u : ℕ} (q : Fin u)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    deltaAB (x, i) (x + (q.1 : ZMod g), j) = (q.1 : ZMod g) ∧
    deltaAC (x, i) (i + 3 * (q.1 : ZMod a), j) = 3 * (q.1 : ZMod a) ∧
    deltaAC (x, i - 1) (i + 3 * (q.1 : ZMod a), j) = 3 * (q.1 : ZMod a) + 1 ∧
    deltaAC (x, i - 1) (i + 3 * (q.1 : ZMod a) + 1, j + (q.1 : ZMod b)) =
      3 * (q.1 : ZMod a) + 2 ∧
    deltaBC (x + (q.1 : ZMod g), j) (i + 3 * (q.1 : ZMod a) + 1, j + (q.1 : ZMod b)) =
      (q.1 : ZMod b) := by
  simp only [deltaAB_apply, deltaAC_apply, deltaBC_apply]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Edge-difference partition values for Family II: the `A–B` difference is `u + p`,
the `A–C` difference is `3u + p`, and the three `B–C` differences are `u + 3p`, `u + 3p + 1`,
and `u + 3p + 2`. -/
theorem familyIICycle_edge_diffs {g a b : ℕ} (u : ℕ) {v : ℕ} (p : Fin v)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    deltaAB (x, i) (x + (u : ZMod g) + (p.1 : ZMod g), j) = (u : ZMod g) + (p.1 : ZMod g) ∧
    deltaAC (x, i) (i + 3 * (u : ZMod a) + (p.1 : ZMod a),
      j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1) = 3 * (u : ZMod a) + (p.1 : ZMod a) ∧
    deltaBC (x + (u : ZMod g) + (p.1 : ZMod g), j)
      (i, j + (u : ZMod b) + 3 * (p.1 : ZMod b)) = (u : ZMod b) + 3 * (p.1 : ZMod b) ∧
    deltaBC (x + (u : ZMod g) + (p.1 : ZMod g), j - 1)
      (i, j + (u : ZMod b) + 3 * (p.1 : ZMod b)) = (u : ZMod b) + 3 * (p.1 : ZMod b) + 1 ∧
    deltaBC (x + (u : ZMod g) + (p.1 : ZMod g), j - 1)
      (i + 3 * (u : ZMod a) + (p.1 : ZMod a), j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1) =
      (u : ZMod b) + 3 * (p.1 : ZMod b) + 2 := by
  simp only [deltaAB_apply, deltaAC_apply, deltaBC_apply]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Base vertex for the combined Family I / Family II cycle indexed by
`(Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)`. -/
@[expose] def cyclicBase {g a b : ℕ} {u v : ℕ}
    (idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) :
    Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t :=
  match idx with
  | (Sum.inl q, x, _, j) => cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j
  | (Sum.inr _, x, i, _) => cyclicVertexA (b := b) x i

/-- Definitional expansion of `cyclicBase`. -/
theorem cyclicBase_def {g a b u v : ℕ}
    (idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) :
    cyclicBase idx =
      match idx with
      | (Sum.inl q, x, _, j) => cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j
      | (Sum.inr _, x, i, _) => cyclicVertexA (b := b) x i := by
  rfl

@[simp, grind =]
theorem cyclicBase_inl {g a b u v : ℕ} (q : Fin u) (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    cyclicBase (v := v) (Sum.inl q, (x, i, j)) =
      cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j := by
  rfl

@[simp, grind =]
theorem cyclicBase_inr {g a b u v : ℕ} (p : Fin v) (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    cyclicBase (u := u) (Sum.inr p, (x, i, j)) = cyclicVertexA (b := b) x i := by
  rfl

/-- Combined Family I and Family II $5$-cycle family indexed by
`(Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)`. -/
def cyclicCycle {g a b : ℕ} (u : ℕ) {v : ℕ}
    (idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) :
    (completeMultipartiteGraph ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b]).Walk
      (cyclicBase idx) (cyclicBase idx) :=
  match idx with
  | (Sum.inl q, x, i, j) => familyICycle q x i j
  | (Sum.inr p, x, i, j) => familyIICycle u p x i j

/-- Definitional expansion of `cyclicCycle`. -/
theorem cyclicCycle_def {g a b : ℕ} (u : ℕ) {v : ℕ}
    (idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) :
    cyclicCycle u idx =
      match idx with
      | (Sum.inl q, x, i, j) => familyICycle q x i j
      | (Sum.inr p, x, i, j) => familyIICycle u p x i j := by
  rfl

@[simp, grind =]
theorem cyclicCycle_inl {g a b u v : ℕ} (q : Fin u) (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    cyclicCycle (v := v) u (Sum.inl q, (x, i, j)) = familyICycle q x i j := by
  rfl

@[simp, grind =]
theorem cyclicCycle_inr {g a b u v : ℕ} (p : Fin v) (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    cyclicCycle u (Sum.inr p, (x, i, j)) = familyIICycle u p x i j := by
  rfl

private def cycleEdge {g a b : ℕ} (u : ℕ) {v : ℕ}
    (idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) (s : Fin 5) :
    Sym2 (Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t) :=
  match idx, s with
  | (Sum.inl q, x, i, j), 0 =>
    s(cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j, cyclicVertexA (b := b) x i)
  | (Sum.inl q, x, i, j), 1 =>
    s(cyclicVertexA (b := b) x i, cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a)) j)
  | (Sum.inl q, x, i, j), 2 =>
    s(cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a)) j, cyclicVertexA (b := b) x (i - 1))
  | (Sum.inl q, x, i, j), 3 =>
    s(cyclicVertexA (b := b) x (i - 1),
      cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a) + 1) (j + (q.1 : ZMod b)))
  | (Sum.inl q, x, i, j), 4 =>
    s(cyclicVertexC (g := g) (i + 3 * (q.1 : ZMod a) + 1) (j + (q.1 : ZMod b)),
      cyclicVertexB (a := a) (x + (q.1 : ZMod g)) j)
  | (Sum.inr p, x, i, j), 0 =>
    s(cyclicVertexA (b := b) x i,
      cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) j)
  | (Sum.inr p, x, i, j), 1 =>
    s(cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) j,
      cyclicVertexC (g := g) i (j + (u : ZMod b) + 3 * (p.1 : ZMod b)))
  | (Sum.inr p, x, i, j), 2 =>
    s(cyclicVertexC (g := g) i (j + (u : ZMod b) + 3 * (p.1 : ZMod b)),
      cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) (j - 1))
  | (Sum.inr p, x, i, j), 3 =>
    s(cyclicVertexB (a := a) (x + (u : ZMod g) + (p.1 : ZMod g)) (j - 1),
      cyclicVertexC (g := g) (i + 3 * (u : ZMod a) + (p.1 : ZMod a))
        (j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1))
  | (Sum.inr p, x, i, j), 4 =>
    s(cyclicVertexC (g := g) (i + 3 * (u : ZMod a) + (p.1 : ZMod a))
        (j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1),
      cyclicVertexA (b := b) x i)

private lemma mem_edgeSet_familyICycle_iff {g a b u : ℕ} (v : ℕ) (q : Fin u)
    (x : ZMod g) (i : ZMod a) (j : ZMod b)
    (e : Sym2 (Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t)) :
    e ∈ (familyICycle q x i j).edgeSet ↔
      ∃ s : Fin 5, e = cycleEdge u (v := v) (Sum.inl q, (x, i, j)) s := by
  rw [Walk.mem_edgeSet, familyICycle_edges]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (he | he | he | he | he)
    · exact ⟨0, he⟩
    · exact ⟨1, he⟩
    · exact ⟨2, he⟩
    · exact ⟨3, he⟩
    · exact ⟨4, he⟩
  · rintro ⟨s, rfl⟩
    fin_cases s <;> simp [cycleEdge]

private lemma mem_edgeSet_familyIICycle_iff {g a b : ℕ} (u : ℕ) {v : ℕ} (p : Fin v)
    (x : ZMod g) (i : ZMod a) (j : ZMod b)
    (e : Sym2 (Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t)) :
    e ∈ (familyIICycle u p x i j).edgeSet ↔
      ∃ s : Fin 5, e = cycleEdge u (Sum.inr p, (x, i, j)) s := by
  rw [Walk.mem_edgeSet, familyIICycle_edges]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (he | he | he | he | he)
    · exact ⟨0, he⟩
    · exact ⟨1, he⟩
    · exact ⟨2, he⟩
    · exact ⟨3, he⟩
    · exact ⟨4, he⟩
  · rintro ⟨s, rfl⟩
    fin_cases s <;> simp [cycleEdge]

private lemma mem_edgeSet_cyclicCycle_iff {g a b : ℕ} (u : ℕ) {v : ℕ}
    (idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b))
    (e : Sym2 (Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t)) :
    e ∈ (cyclicCycle u idx).edgeSet ↔ ∃ s : Fin 5, e = cycleEdge u idx s := by
  rcases idx with ⟨q | p, x, i, j⟩
  · exact mem_edgeSet_familyICycle_iff v q x i j e
  · exact mem_edgeSet_familyIICycle_iff u p x i j e

private def classifyAB {g a b u v : ℕ} (hg0 : 0 < g) (huv : u + v = g)
    (xi : ZMod g × ZMod a) (yj : ZMod g × ZMod b) :
    ((Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) × Fin 5 :=
  have : NeZero g := ⟨hg0.ne'⟩
  let d := deltaAB xi yj
  if hd : d.val < u then
    ((Sum.inl ⟨d.val, hd⟩, (xi.1, xi.2, yj.2)), 0)
  else
    have hp : d.val - u < v := by have := ZMod.val_lt d; omega
    ((Sum.inr ⟨d.val - u, hp⟩, (xi.1, xi.2, yj.2)), 0)

private def classifyAC {g a b u v : ℕ} (ha0 : 0 < a) (hau : 3 * u + v = a)
    (xi : ZMod g × ZMod a) (zk : ZMod a × ZMod b) :
    ((Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) × Fin 5 :=
  have : NeZero a := ⟨ha0.ne'⟩
  let d := deltaAC xi zk
  if hd : d.val < 3 * u then
    let q : Fin u := ⟨d.val / 3, by omega⟩
    if d.val % 3 = 0 then
      ((Sum.inl q, (xi.1, xi.2, zk.2)), 1)
    else if d.val % 3 = 1 then
      ((Sum.inl q, (xi.1, xi.2 + 1, zk.2)), 2)
    else
      ((Sum.inl q, (xi.1, xi.2 + 1, zk.2 - (q.1 : ZMod b))), 3)
  else
    have hp : d.val - 3 * u < v := by have := ZMod.val_lt d; omega
    let p : Fin v := ⟨d.val - 3 * u, hp⟩
    ((Sum.inr p, (xi.1, xi.2, zk.2 - (u : ZMod b) - 3 * (p.1 : ZMod b) - 1)), 4)

private def classifyBC {g a b u v : ℕ} (hb0 : 0 < b) (hbv : u + 3 * v = b)
    (yj : ZMod g × ZMod b) (zk : ZMod a × ZMod b) :
    ((Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) × Fin 5 :=
  have : NeZero b := ⟨hb0.ne'⟩
  let d := deltaBC yj zk
  if hd : d.val < u then
    let q : Fin u := ⟨d.val, hd⟩
    ((Sum.inl q, (yj.1 - (q.1 : ZMod g), zk.1 - 3 * (q.1 : ZMod a) - 1, yj.2)), 4)
  else
    have hlt : d.val < b := ZMod.val_lt d
    let p : Fin v := ⟨(d.val - u) / 3, by omega⟩
    if (d.val - u) % 3 = 0 then
      ((Sum.inr p, (yj.1 - (u : ZMod g) - (p.1 : ZMod g), zk.1, yj.2)), 1)
    else if (d.val - u) % 3 = 1 then
      ((Sum.inr p, (yj.1 - (u : ZMod g) - (p.1 : ZMod g), zk.1, yj.2 + 1)), 2)
    else
      ((Sum.inr p,
        (yj.1 - (u : ZMod g) - (p.1 : ZMod g),
          zk.1 - 3 * (u : ZMod a) - (p.1 : ZMod a), yj.2 + 1)), 3)

private def classifyPair {g a b u v : ℕ}
    (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    (w₁ w₂ : Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t) :
    Option (((Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) × Fin 5) :=
  match w₁, w₂ with
  | ⟨0, xi⟩, ⟨1, yj⟩ => some (classifyAB hg0 huv xi yj)
  | ⟨1, yj⟩, ⟨0, xi⟩ => some (classifyAB hg0 huv xi yj)
  | ⟨0, xi⟩, ⟨2, zk⟩ => some (classifyAC ha0 hau xi zk)
  | ⟨2, zk⟩, ⟨0, xi⟩ => some (classifyAC ha0 hau xi zk)
  | ⟨1, yj⟩, ⟨2, zk⟩ => some (classifyBC hb0 hbv yj zk)
  | ⟨2, zk⟩, ⟨1, yj⟩ => some (classifyBC hb0 hbv yj zk)
  | _, _ => none

private lemma classifyPair_AB {g a b u v : ℕ} (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    (x : ZMod g) (i : ZMod a) (y : ZMod g) (j : ZMod b) :
    classifyPair hg0 ha0 hb0 huv hau hbv (cyclicVertexA (b := b) x i)
      (cyclicVertexB (a := a) y j) = some (classifyAB hg0 huv (x, i) (y, j)) := rfl

private lemma classifyPair_BA {g a b u v : ℕ} (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    (y : ZMod g) (j : ZMod b) (x : ZMod g) (i : ZMod a) :
    classifyPair hg0 ha0 hb0 huv hau hbv (cyclicVertexB (a := a) y j)
      (cyclicVertexA (b := b) x i) = some (classifyAB hg0 huv (x, i) (y, j)) := rfl

private lemma classifyPair_AC {g a b u v : ℕ} (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    (x : ZMod g) (i : ZMod a) (z : ZMod a) (k : ZMod b) :
    classifyPair hg0 ha0 hb0 huv hau hbv (cyclicVertexA (b := b) x i)
      (cyclicVertexC (g := g) z k) = some (classifyAC ha0 hau (x, i) (z, k)) := rfl

private lemma classifyPair_BC {g a b u v : ℕ} (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    (y : ZMod g) (j : ZMod b) (z : ZMod a) (k : ZMod b) :
    classifyPair hg0 ha0 hb0 huv hau hbv (cyclicVertexB (a := a) y j)
      (cyclicVertexC (g := g) z k) = some (classifyBC hb0 hbv (y, j) (z, k)) := rfl

private lemma classifyPair_CB {g a b u v : ℕ} (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    (z : ZMod a) (k : ZMod b) (y : ZMod g) (j : ZMod b) :
    classifyPair hg0 ha0 hb0 huv hau hbv (cyclicVertexC (g := g) z k)
      (cyclicVertexB (a := a) y j) = some (classifyBC hb0 hbv (y, j) (z, k)) := rfl

private lemma classifyPair_CA {g a b u v : ℕ} (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    (z : ZMod a) (k : ZMod b) (x : ZMod g) (i : ZMod a) :
    classifyPair hg0 ha0 hb0 huv hau hbv (cyclicVertexC (g := g) z k)
      (cyclicVertexA (b := b) x i) = some (classifyAC ha0 hau (x, i) (z, k)) := rfl

private def classifyEdge {g a b u v : ℕ}
    (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    (e : Sym2 (Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t)) :
    Option (((Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) × Fin 5) :=
  Sym2.lift ⟨classifyPair hg0 ha0 hb0 huv hau hbv, fun w₁ w₂ ↦ by
    rcases w₁ with ⟨t₁, x₁⟩
    rcases w₂ with ⟨t₂, x₂⟩
    fin_cases t₁ <;> fin_cases t₂ <;> rfl⟩ e

private lemma zmod_natCast_val_eq {n : ℕ} [NeZero n] (d : ZMod n) {m : ℕ} (hm : m = d.val) :
    (m : ZMod n) = d := by
  rw [hm, ZMod.natCast_zmod_val]

private lemma classifyAB_of_lt {g a b u v : ℕ} (hg0 : 0 < g) (huv : u + v = g)
    (xi : ZMod g × ZMod a) (yj : ZMod g × ZMod b) (q : Fin u)
    (hm : (deltaAB xi yj).val = q.1) :
    classifyAB hg0 huv xi yj = ((Sum.inl q, (xi.1, xi.2, yj.2)), 0) := by
  dsimp only [classifyAB]
  split_ifs <;> first | (exfalso; omega) | simp [hm]

private lemma classifyAB_of_ge {g a b u v : ℕ} (hg0 : 0 < g) (huv : u + v = g)
    (xi : ZMod g × ZMod a) (yj : ZMod g × ZMod b) (p : Fin v)
    (hm : (deltaAB xi yj).val = u + p.1) :
    classifyAB hg0 huv xi yj = ((Sum.inr p, (xi.1, xi.2, yj.2)), 0) := by
  dsimp only [classifyAB]
  split_ifs <;> first | (exfalso; omega) |
    simp [show (deltaAB xi yj).val - u = p.1 by omega]

private lemma classifyAC_of_lt0 {g a b u v : ℕ} (ha0 : 0 < a) (hau : 3 * u + v = a)
    (xi : ZMod g × ZMod a) (zk : ZMod a × ZMod b) (q : Fin u)
    (hm : (deltaAC xi zk).val = 3 * q.1) :
    classifyAC ha0 hau xi zk = ((Sum.inl q, (xi.1, xi.2, zk.2)), 1) := by
  dsimp only [classifyAC]
  split_ifs <;> first | (exfalso; omega) |
    simp [show (deltaAC xi zk).val / 3 = q.1 by omega]

private lemma classifyAC_of_lt1 {g a b u v : ℕ} (ha0 : 0 < a) (hau : 3 * u + v = a)
    (xi : ZMod g × ZMod a) (zk : ZMod a × ZMod b) (q : Fin u)
    (hm : (deltaAC xi zk).val = 3 * q.1 + 1) :
    classifyAC ha0 hau xi zk = ((Sum.inl q, (xi.1, xi.2 + 1, zk.2)), 2) := by
  dsimp only [classifyAC]
  split_ifs <;> first | (exfalso; omega) |
    simp [show (deltaAC xi zk).val / 3 = q.1 by omega]

private lemma classifyAC_of_lt2 {g a b u v : ℕ} (ha0 : 0 < a) (hau : 3 * u + v = a)
    (xi : ZMod g × ZMod a) (zk : ZMod a × ZMod b) (q : Fin u)
    (hm : (deltaAC xi zk).val = 3 * q.1 + 2) :
    classifyAC ha0 hau xi zk =
      ((Sum.inl q, (xi.1, xi.2 + 1, zk.2 - (q.1 : ZMod b))), 3) := by
  dsimp only [classifyAC]
  split_ifs <;> first | (exfalso; omega) |
    simp [show (deltaAC xi zk).val / 3 = q.1 by omega]

private lemma classifyAC_of_ge {g a b u v : ℕ} (ha0 : 0 < a) (hau : 3 * u + v = a)
    (xi : ZMod g × ZMod a) (zk : ZMod a × ZMod b) (p : Fin v)
    (hm : (deltaAC xi zk).val = 3 * u + p.1) :
    classifyAC ha0 hau xi zk =
      ((Sum.inr p, (xi.1, xi.2, zk.2 - (u : ZMod b) - 3 * (p.1 : ZMod b) - 1)), 4) := by
  dsimp only [classifyAC]
  split_ifs <;> first | (exfalso; omega) |
    simp [show (deltaAC xi zk).val - 3 * u = p.1 by omega]

private lemma classifyBC_of_lt {g a b u v : ℕ} (hb0 : 0 < b) (hbv : u + 3 * v = b)
    (yj : ZMod g × ZMod b) (zk : ZMod a × ZMod b) (q : Fin u)
    (hm : (deltaBC yj zk).val = q.1) :
    classifyBC hb0 hbv yj zk =
      ((Sum.inl q, (yj.1 - (q.1 : ZMod g), zk.1 - 3 * (q.1 : ZMod a) - 1, yj.2)), 4) := by
  dsimp only [classifyBC]
  split_ifs <;> first | (exfalso; omega) | simp [hm]

private lemma classifyBC_of_ge0 {g a b u v : ℕ} (hb0 : 0 < b) (hbv : u + 3 * v = b)
    (yj : ZMod g × ZMod b) (zk : ZMod a × ZMod b) (p : Fin v)
    (hm : (deltaBC yj zk).val = u + 3 * p.1) :
    classifyBC hb0 hbv yj zk =
      ((Sum.inr p, (yj.1 - (u : ZMod g) - (p.1 : ZMod g), zk.1, yj.2)), 1) := by
  dsimp only [classifyBC]
  split_ifs <;> first | (exfalso; omega) |
    simp [show ((deltaBC yj zk).val - u) / 3 = p.1 by omega]

private lemma classifyBC_of_ge1 {g a b u v : ℕ} (hb0 : 0 < b) (hbv : u + 3 * v = b)
    (yj : ZMod g × ZMod b) (zk : ZMod a × ZMod b) (p : Fin v)
    (hm : (deltaBC yj zk).val = u + 3 * p.1 + 1) :
    classifyBC hb0 hbv yj zk =
      ((Sum.inr p, (yj.1 - (u : ZMod g) - (p.1 : ZMod g), zk.1, yj.2 + 1)), 2) := by
  dsimp only [classifyBC]
  split_ifs <;> first | (exfalso; omega) |
    simp [show ((deltaBC yj zk).val - u) / 3 = p.1 by omega]

private lemma classifyBC_of_ge2 {g a b u v : ℕ} (hb0 : 0 < b) (hbv : u + 3 * v = b)
    (yj : ZMod g × ZMod b) (zk : ZMod a × ZMod b) (p : Fin v)
    (hm : (deltaBC yj zk).val = u + 3 * p.1 + 2) :
    classifyBC hb0 hbv yj zk =
      ((Sum.inr p,
        (yj.1 - (u : ZMod g) - (p.1 : ZMod g),
          zk.1 - 3 * (u : ZMod a) - (p.1 : ZMod a), yj.2 + 1)), 3) := by
  dsimp only [classifyBC]
  split_ifs <;> first | (exfalso; omega) |
    simp [show ((deltaBC yj zk).val - u) / 3 = p.1 by omega]

private lemma cycleEdge_classifyAB {g a b u v : ℕ} (hg0 : 0 < g) (huv : u + v = g)
    (x : ZMod g) (i : ZMod a) (y : ZMod g) (j : ZMod b) :
    let res := classifyAB hg0 huv (x, i) (y, j)
    cycleEdge u res.1 res.2 =
      s(cyclicVertexA (b := b) x i, cyclicVertexB (a := a) y j) := by
  have hnz : NeZero g := ⟨hg0.ne'⟩
  by_cases hd : (y - x).val < u
  · rw [classifyAB_of_lt hg0 huv _ _ ⟨(y - x).val, hd⟩ rfl]
    dsimp only [cycleEdge]
    have hxy : x + ((y - x).val : ZMod g) = y := by
      rw [ZMod.natCast_zmod_val]; ring
    rw [hxy, Sym2.eq_swap]
  · have hp : (y - x).val - u < v := by have := ZMod.val_lt (y - x); omega
    rw [classifyAB_of_ge hg0 huv _ _ ⟨(y - x).val - u, hp⟩
      (by rw [deltaAB_apply, Fin.val_mk]; omega)]
    dsimp only [cycleEdge]
    have hcast :=
      zmod_natCast_val_eq (y - x) (by omega : u + ((y - x).val - u) = (y - x).val)
    push_cast at hcast
    rw [show x + (u : ZMod g) + (((y - x).val - u : ℕ) : ZMod g) = y by
      rw [add_assoc, hcast]; ring]

private lemma cycleEdge_classifyAC {g a b u v : ℕ} (ha0 : 0 < a) (hau : 3 * u + v = a)
    (x : ZMod g) (i : ZMod a) (z : ZMod a) (k : ZMod b) :
    let res := classifyAC ha0 hau (x, i) (z, k)
    cycleEdge u res.1 res.2 =
      s(cyclicVertexA (b := b) x i, cyclicVertexC (g := g) z k) := by
  have hnz : NeZero a := ⟨ha0.ne'⟩
  by_cases hd : (z - i).val < 3 * u
  · let q : Fin u := ⟨(z - i).val / 3, by omega⟩
    have hqv : q.1 = (z - i).val / 3 := rfl
    by_cases h0 : (z - i).val % 3 = 0
    · rw [classifyAC_of_lt0 ha0 hau _ _ q (by rw [deltaAC_apply, hqv]; omega)]
      dsimp only [cycleEdge]
      have hcast :=
        zmod_natCast_val_eq (z - i) (by rw [hqv]; omega : 3 * q.1 = (z - i).val)
      push_cast at hcast
      rw [show i + 3 * (q.1 : ZMod a) = z by rw [hcast]; ring]
    · by_cases h1 : (z - i).val % 3 = 1
      · rw [classifyAC_of_lt1 ha0 hau _ _ q (by rw [deltaAC_apply, hqv]; omega)]
        dsimp only [cycleEdge]
        have hcast :=
          zmod_natCast_val_eq (z - i) (by rw [hqv]; omega : 3 * q.1 + 1 = (z - i).val)
        push_cast at hcast
        have hiz : (i + 1) + 3 * (q.1 : ZMod a) = z := by
          calc (i + 1) + 3 * (q.1 : ZMod a) = i + (3 * (q.1 : ZMod a) + 1) := by ring
            _ = i + (z - i) := by rw [hcast]
            _ = z := by ring
        rw [hiz, show (i + 1) - 1 = i by ring, Sym2.eq_swap]
      · rw [classifyAC_of_lt2 ha0 hau _ _ q (by rw [deltaAC_apply, hqv]; omega)]
        dsimp only [cycleEdge]
        have hcast :=
          zmod_natCast_val_eq (z - i) (by rw [hqv]; omega : 3 * q.1 + 2 = (z - i).val)
        push_cast at hcast
        have hiz : (i + 1) + 3 * (q.1 : ZMod a) + 1 = z := by
          calc (i + 1) + 3 * (q.1 : ZMod a) + 1 = i + (3 * (q.1 : ZMod a) + 2) := by ring
            _ = i + (z - i) := by rw [hcast]
            _ = z := by ring
        rw [show (i + 1) - 1 = i by ring, hiz,
          show k - (q.1 : ZMod b) + (q.1 : ZMod b) = k by ring]
  · have hp : (z - i).val - 3 * u < v := by have := ZMod.val_lt (z - i); omega
    let p : Fin v := ⟨(z - i).val - 3 * u, hp⟩
    have hpv : p.1 = (z - i).val - 3 * u := rfl
    rw [classifyAC_of_ge ha0 hau _ _ p (by rw [deltaAC_apply, hpv]; omega)]
    dsimp only [cycleEdge]
    have hcast :=
      zmod_natCast_val_eq (z - i) (by rw [hpv]; omega : 3 * u + p.1 = (z - i).val)
    push_cast at hcast
    rw [show i + 3 * (u : ZMod a) + (p.1 : ZMod a) = z by rw [add_assoc, hcast]; ring,
      show k - (u : ZMod b) - 3 * (p.1 : ZMod b) - 1 + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1 =
        k by ring, Sym2.eq_swap]

private lemma cycleEdge_classifyBC {g a b u v : ℕ} (hb0 : 0 < b) (hbv : u + 3 * v = b)
    (y : ZMod g) (j : ZMod b) (z : ZMod a) (k : ZMod b) :
    let res := classifyBC hb0 hbv (y, j) (z, k)
    cycleEdge u res.1 res.2 =
      s(cyclicVertexB (a := a) y j, cyclicVertexC (g := g) z k) := by
  have hnz : NeZero b := ⟨hb0.ne'⟩
  by_cases hd : (k - j).val < u
  · rw [classifyBC_of_lt hb0 hbv _ _ ⟨(k - j).val, hd⟩ rfl]
    dsimp only [cycleEdge]
    have hjk : j + ((k - j).val : ZMod b) = k := by rw [ZMod.natCast_zmod_val]; ring
    rw [show z - 3 * ((k - j).val : ZMod a) - 1 + 3 * ((k - j).val : ZMod a) + 1 = z by ring,
      hjk, show y - ((k - j).val : ZMod g) + ((k - j).val : ZMod g) = y by ring, Sym2.eq_swap]
  · have hlt : (k - j).val < b := ZMod.val_lt (k - j)
    let p : Fin v := ⟨((k - j).val - u) / 3, by omega⟩
    have hpv : p.1 = ((k - j).val - u) / 3 := rfl
    by_cases h0 : ((k - j).val - u) % 3 = 0
    · rw [classifyBC_of_ge0 hb0 hbv _ _ p (by rw [deltaBC_apply, hpv]; omega)]
      dsimp only [cycleEdge]
      have hcast :=
        zmod_natCast_val_eq (k - j) (by rw [hpv]; omega : u + 3 * p.1 = (k - j).val)
      push_cast at hcast
      rw [show y - (u : ZMod g) - (p.1 : ZMod g) + (u : ZMod g) + (p.1 : ZMod g) = y by ring,
        show j + (u : ZMod b) + 3 * (p.1 : ZMod b) = k by rw [add_assoc, hcast]; ring]
    · by_cases h1 : ((k - j).val - u) % 3 = 1
      · rw [classifyBC_of_ge1 hb0 hbv _ _ p (by rw [deltaBC_apply, hpv]; omega)]
        dsimp only [cycleEdge]
        have hcast :=
          zmod_natCast_val_eq (k - j) (by rw [hpv]; omega : u + 3 * p.1 + 1 = (k - j).val)
        push_cast at hcast
        have hjk : (j + 1) + (u : ZMod b) + 3 * (p.1 : ZMod b) = k := by
          calc (j + 1) + (u : ZMod b) + 3 * (p.1 : ZMod b)
              = j + ((u : ZMod b) + 3 * (p.1 : ZMod b) + 1) := by ring
            _ = j + (k - j) := by rw [hcast]
            _ = k := by ring
        rw [hjk,
          show y - (u : ZMod g) - (p.1 : ZMod g) + (u : ZMod g) + (p.1 : ZMod g) = y by ring,
          show (j + 1) - 1 = j by ring, Sym2.eq_swap]
      · rw [classifyBC_of_ge2 hb0 hbv _ _ p (by rw [deltaBC_apply, hpv]; omega)]
        dsimp only [cycleEdge]
        have hcast :=
          zmod_natCast_val_eq (k - j) (by rw [hpv]; omega : u + 3 * p.1 + 2 = (k - j).val)
        push_cast at hcast
        have hjk : (j + 1) + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1 = k := by
          calc (j + 1) + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1
              = j + ((u : ZMod b) + 3 * (p.1 : ZMod b) + 2) := by ring
            _ = j + (k - j) := by rw [hcast]
            _ = k := by ring
        rw [show y - (u : ZMod g) - (p.1 : ZMod g) + (u : ZMod g) + (p.1 : ZMod g) = y by ring,
          show (j + 1) - 1 = j by ring,
          show z - 3 * (u : ZMod a) - (p.1 : ZMod a) + 3 * (u : ZMod a) + (p.1 : ZMod a) =
            z by ring, hjk]

private lemma classifyEdge_cycleEdge {g a b u v : ℕ}
    (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    (idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) (s : Fin 5) :
    classifyEdge hg0 ha0 hb0 huv hau hbv (cycleEdge u idx s) = some (idx, s) := by
  have hg_nz : NeZero g := ⟨hg0.ne'⟩
  have ha_nz : NeZero a := ⟨ha0.ne'⟩
  have hb_nz : NeZero b := ⟨hb0.ne'⟩
  rcases idx with ⟨q | p, x, i, j⟩
  · fin_cases s
    · dsimp only [cycleEdge, classifyEdge]
      rw [Sym2.lift_mk]; dsimp only; rw [classifyPair_BA]
      rw [classifyAB_of_lt hg0 huv _ _ q (by
        rw [deltaAB_apply, show x + (q.1 : ZMod g) - x = (q.1 : ZMod g) by ring,
          ZMod.val_natCast_of_lt (by omega : q.1 < g)])]
      rfl
    · dsimp only [cycleEdge, classifyEdge]
      rw [Sym2.lift_mk]; dsimp only; rw [classifyPair_AC]
      rw [classifyAC_of_lt0 ha0 hau _ _ q (by
        rw [deltaAC_apply, show i + 3 * (q.1 : ZMod a) - i = ((3 * q.1 : ℕ) : ZMod a) by
          push_cast; ring, ZMod.val_natCast_of_lt (by omega : 3 * q.1 < a)])]
      rfl
    · dsimp only [cycleEdge, classifyEdge]
      rw [Sym2.lift_mk]; dsimp only; rw [classifyPair_CA]
      rw [classifyAC_of_lt1 ha0 hau _ _ q (by
        rw [deltaAC_apply, show i + 3 * (q.1 : ZMod a) - (i - 1) =
            ((3 * q.1 + 1 : ℕ) : ZMod a) by push_cast; ring,
          ZMod.val_natCast_of_lt (by omega : 3 * q.1 + 1 < a)])]
      simp
    · dsimp only [cycleEdge, classifyEdge]
      rw [Sym2.lift_mk]; dsimp only; rw [classifyPair_AC]
      rw [classifyAC_of_lt2 ha0 hau _ _ q (by
        rw [deltaAC_apply, show i + 3 * (q.1 : ZMod a) + 1 - (i - 1) =
            ((3 * q.1 + 2 : ℕ) : ZMod a) by push_cast; ring,
          ZMod.val_natCast_of_lt (by omega : 3 * q.1 + 2 < a)])]
      simp
    · dsimp only [cycleEdge, classifyEdge]
      rw [Sym2.lift_mk]; dsimp only; rw [classifyPair_CB]
      rw [classifyBC_of_lt hb0 hbv _ _ q (by
        rw [deltaBC_apply, show j + (q.1 : ZMod b) - j = (q.1 : ZMod b) by ring,
          ZMod.val_natCast_of_lt (by omega : q.1 < b)])]
      simp [show x + (q.1 : ZMod g) - (q.1 : ZMod g) = x by ring,
        show i + 3 * (q.1 : ZMod a) + 1 - 3 * (q.1 : ZMod a) - 1 = i by ring]
  · fin_cases s
    · dsimp only [cycleEdge, classifyEdge]
      rw [Sym2.lift_mk]; dsimp only; rw [classifyPair_AB]
      rw [classifyAB_of_ge hg0 huv _ _ p (by
        rw [deltaAB_apply, show x + (u : ZMod g) + (p.1 : ZMod g) - x =
            ((u + p.1 : ℕ) : ZMod g) by push_cast; ring,
          ZMod.val_natCast_of_lt (by omega : u + p.1 < g)])]
      rfl
    · dsimp only [cycleEdge, classifyEdge]
      rw [Sym2.lift_mk]; dsimp only; rw [classifyPair_BC]
      rw [classifyBC_of_ge0 hb0 hbv _ _ p (by
        rw [deltaBC_apply, show j + (u : ZMod b) + 3 * (p.1 : ZMod b) - j =
            ((u + 3 * p.1 : ℕ) : ZMod b) by push_cast; ring,
          ZMod.val_natCast_of_lt (by omega : u + 3 * p.1 < b)])]
      simp [show x + (u : ZMod g) + (p.1 : ZMod g) - (u : ZMod g) - (p.1 : ZMod g) = x by ring]
    · dsimp only [cycleEdge, classifyEdge]
      rw [Sym2.lift_mk]; dsimp only; rw [classifyPair_CB]
      rw [classifyBC_of_ge1 hb0 hbv _ _ p (by
        rw [deltaBC_apply, show j + (u : ZMod b) + 3 * (p.1 : ZMod b) - (j - 1) =
            ((u + 3 * p.1 + 1 : ℕ) : ZMod b) by push_cast; ring,
          ZMod.val_natCast_of_lt (by omega : u + 3 * p.1 + 1 < b)])]
      simp [show x + (u : ZMod g) + (p.1 : ZMod g) - (u : ZMod g) - (p.1 : ZMod g) = x by ring]
    · dsimp only [cycleEdge, classifyEdge]
      rw [Sym2.lift_mk]; dsimp only; rw [classifyPair_BC]
      rw [classifyBC_of_ge2 hb0 hbv _ _ p (by
        rw [deltaBC_apply, show j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1 - (j - 1) =
            ((u + 3 * p.1 + 2 : ℕ) : ZMod b) by push_cast; ring,
          ZMod.val_natCast_of_lt (by omega : u + 3 * p.1 + 2 < b)])]
      simp [show x + (u : ZMod g) + (p.1 : ZMod g) - (u : ZMod g) - (p.1 : ZMod g) = x by ring,
        show i + 3 * (u : ZMod a) + (p.1 : ZMod a) - 3 * (u : ZMod a) - (p.1 : ZMod a) =
          i by ring]
    · dsimp only [cycleEdge, classifyEdge]
      rw [Sym2.lift_mk]; dsimp only; rw [classifyPair_CA]
      rw [classifyAC_of_ge ha0 hau _ _ p (by
        rw [deltaAC_apply, show i + 3 * (u : ZMod a) + (p.1 : ZMod a) - i =
            ((3 * u + p.1 : ℕ) : ZMod a) by push_cast; ring,
          ZMod.val_natCast_of_lt (by omega : 3 * u + p.1 < a)])]
      simp [show j + (u : ZMod b) + 3 * (p.1 : ZMod b) + 1 - (u : ZMod b) -
        3 * (p.1 : ZMod b) - 1 = j by ring]

private lemma exists_cycleEdge_of_mem_edgeSet {g a b u v : ℕ}
    (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    {e : Sym2 (Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t)}
    (he : e ∈ (completeMultipartiteGraph
      ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b]).edgeSet) :
    ∃ (idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) (s : Fin 5),
      e = cycleEdge u idx s := by
  induction e using Sym2.ind with
  | _ w₁ w₂ =>
    rcases w₁ with ⟨t₁, x₁⟩
    rcases w₂ with ⟨t₂, x₂⟩
    have hne : t₁ ≠ t₂ := he
    fin_cases t₁ <;> fin_cases t₂
    · exact (hne rfl).elim
    · rcases x₁ with ⟨x, i⟩
      rcases x₂ with ⟨y, j⟩
      let res := classifyAB hg0 huv (x, i) (y, j)
      exact ⟨res.1, res.2, (cycleEdge_classifyAB hg0 huv x i y j).symm⟩
    · rcases x₁ with ⟨x, i⟩
      rcases x₂ with ⟨z, k⟩
      let res := classifyAC ha0 hau (x, i) (z, k)
      exact ⟨res.1, res.2, (cycleEdge_classifyAC ha0 hau x i z k).symm⟩
    · rcases x₁ with ⟨y, j⟩
      rcases x₂ with ⟨x, i⟩
      let res := classifyAB hg0 huv (x, i) (y, j)
      refine ⟨res.1, res.2, ?_⟩
      rw [cycleEdge_classifyAB hg0 huv x i y j, Sym2.eq_swap]
      rfl
    · exact (hne rfl).elim
    · rcases x₁ with ⟨y, j⟩
      rcases x₂ with ⟨z, k⟩
      let res := classifyBC hb0 hbv (y, j) (z, k)
      exact ⟨res.1, res.2, (cycleEdge_classifyBC hb0 hbv y j z k).symm⟩
    · rcases x₁ with ⟨z, k⟩
      rcases x₂ with ⟨x, i⟩
      let res := classifyAC ha0 hau (x, i) (z, k)
      refine ⟨res.1, res.2, ?_⟩
      rw [cycleEdge_classifyAC ha0 hau x i z k, Sym2.eq_swap]
      rfl
    · rcases x₁ with ⟨z, k⟩
      rcases x₂ with ⟨y, j⟩
      let res := classifyBC hb0 hbv (y, j) (z, k)
      refine ⟨res.1, res.2, ?_⟩
      rw [cycleEdge_classifyBC hb0 hbv y j z k, Sym2.eq_swap]
      rfl
    · exact (hne rfl).elim

/-- Every edge of `completeMultipartiteGraph ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b]`
belongs to `(cyclicCycle u idx).edgeSet` for a unique index
`idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)`. -/
theorem cyclicGraph_edge_existsUnique {g a b u v : ℕ}
    (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    {e : Sym2 (Σ t : Fin 3, ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b] t)}
    (he : e ∈ (completeMultipartiteGraph
      ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b]).edgeSet) :
    ∃! idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b),
      e ∈ (cyclicCycle u idx).edgeSet := by
  obtain ⟨idx, s, rfl⟩ := exists_cycleEdge_of_mem_edgeSet hg0 ha0 hb0 huv hau hbv he
  refine ⟨idx, (mem_edgeSet_cyclicCycle_iff u idx (cycleEdge u idx s)).mpr ⟨s, rfl⟩, ?_⟩
  intro idx' hmem
  obtain ⟨s', hs'⟩ := (mem_edgeSet_cyclicCycle_iff u idx' (cycleEdge u idx s)).mp hmem
  have hcls := congrArg (classifyEdge hg0 ha0 hb0 huv hau hbv) hs'
  rw [classifyEdge_cycleEdge, classifyEdge_cycleEdge] at hcls
  have hp := Option.some.inj hcls
  exact (Prod.ext_iff.mp hp).1.symm

end EdgePartition

section Decomposition

private lemma cyclic_uv_iso_card {g a b u v : ℕ} [NeZero g] [NeZero a] [NeZero b]
    (huv : u + v = g) :
    Fintype.card ((Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) = g * g * a * b := by
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, huv,
    Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
  ring

private lemma iso_symm_fst.{u} {r s t : ℕ} {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    (hA : Fintype.card A = r) (hB : Fintype.card B = s) (hC : Fintype.card C = t)
    (w : Σ i : Fin 3, ![A, B, C] i) :
    ((completeTripartiteGraphIsoOfCardEq hA hB hC).symm w).1 = w.1 := by
  rcases w with ⟨⟨_ | _ | _ | _, hi⟩, x⟩
  · exact congrArg Sigma.fst (completeTripartiteGraphIsoOfCardEq_symm_zero hA hB hC x)
  · exact congrArg Sigma.fst (completeTripartiteGraphIsoOfCardEq_symm_one hA hB hC x)
  · exact congrArg Sigma.fst (completeTripartiteGraphIsoOfCardEq_symm_two hA hB hC x)
  · omega

private lemma countP_support_tail_map_iso.{u} {r s t : ℕ} {A B C : Type u}
    [Fintype A] [Fintype B] [Fintype C]
    (hA : Fintype.card A = r) (hB : Fintype.card B = s) (hC : Fintype.card C = t)
    {u : Σ i : Fin 3, ![A, B, C] i}
    (w : (completeMultipartiteGraph ![A, B, C]).Walk u u) (k : Fin 3) :
    (w.map (completeTripartiteGraphIsoOfCardEq hA hB hC).symm.toHom).support.tail.countP
        (fun v ↦ v.1 == k) =
      w.support.tail.countP (fun v ↦ v.1 == k) := by
  rw [Walk.support_map, ← List.map_tail, List.countP_map]
  refine List.countP_congr ?_
  intro v _
  have hv : ((completeTripartiteGraphIsoOfCardEq hA hB hC).symm.toHom v).1 = v.1 :=
    iso_symm_fst hA hB hC v
  simp only [Function.comp_apply, hv]

private lemma countP_familyI_parts {g a b u : ℕ} (q : Fin u)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (familyICycle q x i j).support.tail.countP (fun v ↦ v.1 == 1) = 1 ∧
    (familyICycle q x i j).support.tail.countP (fun v ↦ v.1 == 0) = 2 ∧
    (familyICycle q x i j).support.tail.countP (fun v ↦ v.1 == 2) = 2 := by
  rw [familyICycle_support_tail]
  simp

private lemma countP_familyII_parts {g a b : ℕ} (u : ℕ) {v : ℕ} (p : Fin v)
    (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    (familyIICycle u p x i j).support.tail.countP (fun w ↦ w.1 == 1) = 2 ∧
    (familyIICycle u p x i j).support.tail.countP (fun w ↦ w.1 == 0) = 1 ∧
    (familyIICycle u p x i j).support.tail.countP (fun w ↦ w.1 == 2) = 2 := by
  rw [familyIICycle_support_tail]
  simp

private lemma cyclic_forcedSingleton_eq {g a b : ℕ} (hab : a + b = 4 * g)
    (hga : g ≤ a) (hgb : g ≤ b) :
    let u := (a - g) / 2
    let v := (b - g) / 2
    2 * u = a - g → 2 * v = b - g →
    forcedSingletonB (g * a) (g * b) (a * b) = ↑(g * a * b * u) ∧
    forcedSingletonA (g * a) (g * b) (a * b) = ↑(g * a * b * v) ∧
    forcedSingletonC (g * a) (g * b) (a * b) = 0 := by
  intro u v h2u h2v
  have hab_z : (a : ℤ) + b = 4 * g := by exact_mod_cast hab
  have hu_z : 2 * (u : ℤ) = (a : ℤ) - g := by
    have h : (2 * u : ℤ) = ((a - g : ℕ) : ℤ) := by exact_mod_cast h2u
    rw [Int.ofNat_sub hga] at h
    simpa using h
  have hv_z : 2 * (v : ℤ) = (b : ℤ) - g := by
    have h : (2 * v : ℤ) = ((b - g : ℕ) : ℤ) := by exact_mod_cast h2v
    rw [Int.ofNat_sub hgb] at h
    simpa using h
  refine ⟨?_, ?_, ?_⟩
  · rw [forcedSingletonB_def]
    have hnum : 4 * (↑(g * a) : ℤ) * ↑(a * b) - ↑(g * a) * ↑(g * b) - ↑(g * b) * ↑(a * b) =
        10 * ↑(g * a * b * u) := by
      push_cast
      have h5 : 4 * (a : ℤ) - g - b = 10 * u := by linarith
      calc
        4 * ((g : ℤ) * a) * (a * b) - (g * a) * (g * b) - (g * b) * (a * b)
            = g * a * b * (4 * a - g - b) := by ring
        _ = g * a * b * (10 * u) := by rw [h5]
        _ = 10 * (g * a * b * u) := by ring
    rw [hnum, mul_comm (10 : ℤ), Int.mul_ediv_cancel _ (by decide)]
  · rw [forcedSingletonA_def]
    have hnum : 4 * (↑(g * b) : ℤ) * ↑(a * b) - ↑(g * a) * ↑(g * b) - ↑(g * a) * ↑(a * b) =
        10 * ↑(g * a * b * v) := by
      push_cast
      have h5 : 4 * (b : ℤ) - g - a = 10 * v := by linarith
      calc
        4 * ((g : ℤ) * b) * (a * b) - (g * a) * (g * b) - (g * a) * (a * b)
            = g * a * b * (4 * b - g - a) := by ring
        _ = g * a * b * (10 * v) := by rw [h5]
        _ = 10 * (g * a * b * v) := by ring
    rw [hnum, mul_comm (10 : ℤ), Int.mul_ediv_cancel _ (by decide)]
  · rw [forcedSingletonC_def]
    have hnum : 4 * (↑(g * a) : ℤ) * ↑(g * b) - ↑(g * a) * ↑(a * b) - ↑(g * b) * ↑(a * b) = 0 := by
      push_cast
      calc
        4 * ((g : ℤ) * a) * (g * b) - (g * a) * (a * b) - (g * b) * (a * b)
            = g * a * b * (4 * g - (a + b)) := by ring
        _ = g * a * b * (4 * g - 4 * g) := by rw [hab_z]
        _ = 0 := by ring
    rw [hnum]
    rfl

private lemma cyclicGraph_isFiveCycleDecomp {g a b u v : ℕ}
    (hg0 : 0 < g) (ha0 : 0 < a) (hb0 : 0 < b)
    (huv : u + v = g) (hau : 3 * u + v = a) (hbv : u + 3 * v = b)
    (ha3 : 0 < u → 3 ≤ a) (hb3 : 3 ≤ b)
    (eIdx : Fin (g * g * a * b) ≃ (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b)) :
    IsFiveCycleDecomp
      (completeMultipartiteGraph ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b])
      (cyclicBase ∘ eIdx) (fun k ↦ cyclicCycle u (eIdx k)) := by
  let Gc := completeMultipartiteGraph ![ZMod g × ZMod a, ZMod g × ZMod b, ZMod a × ZMod b]
  have hcyc : ∀ idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b),
      (cyclicCycle u idx).IsCycle ∧ (cyclicCycle u idx).length = 5 := by
    rintro ⟨q | p, x, i, j⟩
    · exact ⟨familyICycle_isCycle (ha3 (Nat.zero_lt_of_lt q.isLt)) q x i j,
        familyICycle_length q x i j⟩
    · exact ⟨familyIICycle_isCycle hb3 u p x i j, familyIICycle_length u p x i j⟩
  refine ⟨fun k ↦ hcyc (eIdx k), ?_, ?_⟩
  · intro k₁ k₂ hk
    rw [Set.disjoint_left]
    intro e he₁ he₂
    have hsub : e ∈ Gc.edgeSet := (cyclicCycle u (eIdx k₁)).edges_subset_edgeSet he₁
    obtain ⟨idx, _, huniq⟩ := cyclicGraph_edge_existsUnique hg0 ha0 hb0 huv hau hbv hsub
    have heq1 : eIdx k₁ = idx := huniq (eIdx k₁) he₁
    have heq2 : eIdx k₂ = idx := huniq (eIdx k₂) he₂
    exact hk (eIdx.injective (heq1.trans heq2.symm))
  · ext e
    constructor
    · intro he
      rw [Set.mem_iUnion] at he
      rcases he with ⟨k, hk⟩
      exact (cyclicCycle u (eIdx k)).edges_subset_edgeSet hk
    · intro he
      obtain ⟨idx, hmem, _⟩ := cyclicGraph_edge_existsUnique hg0 ha0 hb0 huv hau hbv he
      rw [Set.mem_iUnion]
      refine ⟨eIdx.symm idx, ?_⟩
      suffices h : ∀ idx', idx' = idx → e ∈ (cyclicCycle u idx').edgeSet from
        h _ (eIdx.apply_symm_apply idx)
      rintro _ rfl
      exact hmem

/-- Explicit $5$-cycle decomposition witness and cycle type counts (lines 404–420) for
`completeTripartiteGraph (g * a) (g * b) (a * b)`: there are `g * a * b * u` cycles with
singleton vertex in `B`, `g * a * b * v` cycles with singleton vertex in `A`, `0` cycles with
singleton vertex in `C`, `g * g * a * b` cycles in total, and `5 * (g * g * a * b)` edges,
matching the forced singleton counts. -/
theorem cyclic_decomp_counts {g a b : ℕ} (hg : Odd g) (ha : Odd a)
    (hb : Odd b) (hg0 : 0 < g) (hab : a + b = 4 * g) (hga : g ≤ a) (hle : a ≤ b) :
    let u := (a - g) / 2
    let v := (b - g) / 2
    ∃ (base : Fin (g * g * a * b) → Σ i : Fin 3, TripartitePart (g * a) (g * b) (a * b) i)
      (cyc : ∀ idx, (completeTripartiteGraph (g * a) (g * b) (a * b)).Walk (base idx) (base idx)),
      IsFiveCycleDecomp (completeTripartiteGraph (g * a) (g * b) (a * b)) base cyc ∧
      #{idx : Fin (g * g * a * b) | (cyc idx).support.tail.countP (fun w ↦ w.1 == 1) = 1} =
        g * a * b * u ∧
      #{idx : Fin (g * g * a * b) | (cyc idx).support.tail.countP (fun w ↦ w.1 == 0) = 1} =
        g * a * b * v ∧
      #{idx : Fin (g * g * a * b) | (cyc idx).support.tail.countP (fun w ↦ w.1 == 2) = 1} = 0 ∧
      g * a * b * u + g * a * b * v = g * g * a * b ∧
      #(completeTripartiteGraph (g * a) (g * b) (a * b)).edgeFinset = 5 * (g * g * a * b) ∧
      forcedSingletonB (g * a) (g * b) (a * b) = ↑(g * a * b * u) ∧
      forcedSingletonA (g * a) (g * b) (a * b) = ↑(g * a * b * v) ∧
      forcedSingletonC (g * a) (g * b) (a * b) = 0 := by
  intro u v
  obtain ⟨h2u, h2v, huv, hau, hbv, ha3, _, hb3, _⟩ :=
    oddBoundary_uv_identities hg ha hb hg0 hab hga hle
  have ha0 : 0 < a := lt_of_lt_of_le hg0 hga
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hle
  have hgb : g ≤ b := hga.trans hle
  have hg_nz : NeZero g := ⟨hg0.ne'⟩
  have ha_nz : NeZero a := ⟨ha0.ne'⟩
  have hb_nz : NeZero b := ⟨hb0.ne'⟩
  let eIdx : Fin (g * g * a * b) ≃ (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b) :=
    (Fintype.equivFinOfCardEq (cyclic_uv_iso_card huv)).symm
  have hDecompGc :=
    cyclicGraph_isFiveCycleDecomp hg0 ha0 hb0 huv hau hbv ha3 hb3 eIdx
  have hA : Fintype.card (ZMod g × ZMod a) = g * a := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  have hB : Fintype.card (ZMod g × ZMod b) = g * b := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  have hC : Fintype.card (ZMod a × ZMod b) = a * b := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  let iso := completeTripartiteGraphIsoOfCardEq hA hB hC
  let base := iso.symm ∘ (cyclicBase ∘ eIdx)
  let cyc : ∀ k, (completeTripartiteGraph (g * a) (g * b) (a * b)).Walk (base k) (base k) :=
    fun k ↦ (cyclicCycle u (eIdx k)).map iso.symm.toHom
  have hDecomp : IsFiveCycleDecomp (completeTripartiteGraph (g * a) (g * b) (a * b)) base cyc :=
    IsFiveCycleDecomp.map_iso iso.symm hDecompGc
  have hcount_idx : ∀ idx : (Fin u ⊕ Fin v) × (ZMod g × ZMod a × ZMod b),
      ((cyclicCycle u idx).support.tail.countP (fun w ↦ w.1 == 1) = 1 ↔ idx.1.isLeft = true) ∧
      ((cyclicCycle u idx).support.tail.countP (fun w ↦ w.1 == 0) = 1 ↔ idx.1.isRight = true) ∧
      (cyclicCycle u idx).support.tail.countP (fun w ↦ w.1 == 2) = 2 := by
    rintro ⟨q | p, x, i, j⟩
    · obtain ⟨h1, h0, h2⟩ := countP_familyI_parts q x i j
      change ((familyICycle q x i j).support.tail.countP (fun w ↦ w.1 == 1) = 1 ↔ true = true) ∧
        ((familyICycle q x i j).support.tail.countP (fun w ↦ w.1 == 0) = 1 ↔ false = true) ∧
        (familyICycle q x i j).support.tail.countP (fun w ↦ w.1 == 2) = 2
      rw [h1, h0, h2]
      decide
    · obtain ⟨h1, h0, h2⟩ := countP_familyII_parts u p x i j
      change
        ((familyIICycle u p x i j).support.tail.countP (fun w ↦ w.1 == 1) = 1 ↔ false = true) ∧
        ((familyIICycle u p x i j).support.tail.countP (fun w ↦ w.1 == 0) = 1 ↔ true = true) ∧
        (familyIICycle u p x i j).support.tail.countP (fun w ↦ w.1 == 2) = 2
      rw [h1, h0, h2]
      decide
  have hmemB : ∀ k : Fin (g * g * a * b),
      (cyc k).support.tail.countP (fun w ↦ w.1 == 1) = 1 ↔ (eIdx k).1.isLeft = true := by
    intro k
    rw [show cyc k = (cyclicCycle u (eIdx k)).map iso.symm.toHom from rfl,
      countP_support_tail_map_iso hA hB hC]
    exact (hcount_idx (eIdx k)).1
  have hmemA : ∀ k : Fin (g * g * a * b),
      (cyc k).support.tail.countP (fun w ↦ w.1 == 0) = 1 ↔ (eIdx k).1.isRight = true := by
    intro k
    rw [show cyc k = (cyclicCycle u (eIdx k)).map iso.symm.toHom from rfl,
      countP_support_tail_map_iso hA hB hC]
    exact (hcount_idx (eIdx k)).2.1
  have hB_count :
      #{k : Fin (g * g * a * b) | (cyc k).support.tail.countP (fun w ↦ w.1 == 1) = 1} =
        g * a * b * u := by
    symm
    have hcard : #(Finset.univ : Finset (Fin u × (ZMod g × ZMod a × ZMod b))) = g * a * b * u := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_prod,
        Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
      ring
    rw [← hcard]
    refine Finset.card_bij (fun qx _ ↦ eIdx.symm (Sum.inl qx.1, qx.2)) ?_ ?_ ?_
    · intro qx _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmemB _).mpr (by simp)⟩
    · intro qx₁ _ qx₂ _ heq
      have h1 := Prod.ext_iff.mp (eIdx.symm.injective heq)
      exact Prod.ext (Sum.inl.inj h1.1) h1.2
    · intro k hk
      have hleft : (eIdx k).1.isLeft = true := (hmemB k).mp (Finset.mem_filter.mp hk).2
      rcases hkp : eIdx k with ⟨q | p, xij⟩
      · refine ⟨(q, xij), Finset.mem_univ _, ?_⟩
        rw [← hkp, eIdx.symm_apply_apply]
      · simp [hkp] at hleft
  have hA_count :
      #{k : Fin (g * g * a * b) | (cyc k).support.tail.countP (fun w ↦ w.1 == 0) = 1} =
        g * a * b * v := by
    symm
    have hcard : #(Finset.univ : Finset (Fin v × (ZMod g × ZMod a × ZMod b))) = g * a * b * v := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_prod,
        Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
      ring
    rw [← hcard]
    refine Finset.card_bij (fun px _ ↦ eIdx.symm (Sum.inr px.1, px.2)) ?_ ?_ ?_
    · intro px _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmemA _).mpr (by simp)⟩
    · intro px₁ _ px₂ _ heq
      have h1 := Prod.ext_iff.mp (eIdx.symm.injective heq)
      exact Prod.ext (Sum.inr.inj h1.1) h1.2
    · intro k hk
      have hright : (eIdx k).1.isRight = true := (hmemA k).mp (Finset.mem_filter.mp hk).2
      rcases hkp : eIdx k with ⟨q | p, xij⟩
      · simp [hkp] at hright
      · refine ⟨(p, xij), Finset.mem_univ _, ?_⟩
        rw [← hkp, eIdx.symm_apply_apply]
  have hC_count :
      #{k : Fin (g * g * a * b) | (cyc k).support.tail.countP (fun w ↦ w.1 == 2) = 1} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    rw [show cyc k = (cyclicCycle u (eIdx k)).map iso.symm.toHom from rfl,
      countP_support_tail_map_iso hA hB hC]
    have h2 := (hcount_idx (eIdx k)).2.2
    omega
  have hsum : g * a * b * u + g * a * b * v = g * g * a * b := by
    calc
      g * a * b * u + g * a * b * v = g * a * b * (u + v) := by ring
      _ = g * a * b * g := by rw [huv]
      _ = g * g * a * b := by ring
  have hEdge := hDecomp.card_edgeFinset_eq
  obtain ⟨hFB, hFA, hFC⟩ := cyclic_forcedSingleton_eq hab hga hgb h2u h2v
  exact ⟨base, cyc, hDecomp, hB_count, hA_count, hC_count, hsum, hEdge, hFB, hFA, hFC⟩

/-- For odd positive integers `g, a, b` with `a + b = 4 * g` and `g ≤ a ≤ b`, the complete
tripartite graph `K_{ga, gb, ab}` admits a $5$-cycle decomposition. -/
theorem cyclic_hasFiveCycleDecomposition {g a b : ℕ} (hg : Odd g) (ha : Odd a)
    (hb : Odd b) (hg0 : 0 < g) (hab : a + b = 4 * g) (hga : g ≤ a) (hle : a ≤ b) :
    HasFiveCycleDecomposition (completeTripartiteGraph (g * a) (g * b) (a * b)) := by
  obtain ⟨base, cyc, hdecomp, _⟩ := cyclic_decomp_counts hg ha hb hg0 hab hga hle
  exact ⟨g * g * a * b, base, cyc, hdecomp⟩

/-- Explicit witness counts for the worked example `K_{35, 65, 91}` (`g = 5, a = 7, b = 13`):
`455` `B`-singleton cycles, `1820` `A`-singleton cycles, `0` `C`-singleton cycles, `2275` total
$5$-cycles, and `11375` edges. -/
theorem example_K35_65_91_counts :
    ∃ (base : Fin 2275 → Σ i : Fin 3, TripartitePart 35 65 91 i)
      (cyc : ∀ idx, (completeTripartiteGraph 35 65 91).Walk (base idx) (base idx)),
      IsFiveCycleDecomp (completeTripartiteGraph 35 65 91) base cyc ∧
      #{idx : Fin 2275 | (cyc idx).support.tail.countP (fun w ↦ w.1 == 1) = 1} = 455 ∧
      #{idx : Fin 2275 | (cyc idx).support.tail.countP (fun w ↦ w.1 == 0) = 1} = 1820 ∧
      #{idx : Fin 2275 | (cyc idx).support.tail.countP (fun w ↦ w.1 == 2) = 1} = 0 ∧
      #(completeTripartiteGraph 35 65 91).edgeFinset = 11375 := by
  obtain ⟨base, cyc, hdecomp, hB, hA, hC, _, hE, _⟩ :=
    cyclic_decomp_counts (g := 5) (a := 7) (b := 13) ⟨2, rfl⟩ ⟨3, rfl⟩ ⟨6, rfl⟩
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨base, cyc, hdecomp, hB, hA, hC, hE⟩

/-- Concrete boundary example: `K_{35, 65, 91}` admits a $5$-cycle decomposition. -/
theorem example_K35_65_91 :
    HasFiveCycleDecomposition (completeTripartiteGraph 35 65 91) := by
  obtain ⟨base, cyc, hdecomp, _⟩ := example_K35_65_91_counts
  exact ⟨2275, base, cyc, hdecomp⟩

end Decomposition

end Papers.arxiv_2608_17227
