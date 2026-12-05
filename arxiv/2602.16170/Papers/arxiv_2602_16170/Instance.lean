module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Salazar, Abraham Duarte, Mauricio G.
   C. Resende, J. Manuel Colmenar, "Metaheuristic algorithms for the induced P-median problem
   with upgrades", arXiv:2602.16170v1, https://arxiv.org/abs/2602.16170v1, DOI:
   https://doi.org/10.1016/j.knosys.2026.115579. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sigma
public import PaperLib.Optimization.Combinatorial.ShortestPath

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Quiver.BoundedPaths
import TauCeti.Combinatorics.Quiver.PathWeight

/-!
# Induced *p*-Median Problem with Upgrades: Bi-Weighted Digraph Instance and MINLP Formulation

This module formalizes Section 3 (`\label{sec:problem}`, Eqs. (1)–(1.9)) of Sergio Salazar,
Abraham Duarte, Mauricio G. C. Resende, and J. Manuel Colmenar, *Metaheuristic algorithms for
the induced $p$-median problem with upgrades* (`IpMU.tex`,
arXiv:2602.16170v1):

1. **Bi-weighted digraph carriers**: directed arcs `Arc V`, arc weights `arcWeight`, walk arc
   lists `pathArcList` and arc finsets `pathArcFinset`, duplicate-free arc lists on vertex-simple
   walks, additive-weight identities, and strong connectivity `IsStronglyConnected`.
2. **Fastest $c^1$-time paths and induced metrics**: shortest traversal time `timeDist`,
   deterministic choice `fastestPath` minimizing secondary transport cost $c^2$ among
   $c^1$-optimal simple walks from median $j$ to client $i$, together with `fastestTime`
   ($C^1_{i,j}$), `fastestCost` ($C^2_{i,j}$), and `fastestArcs` ($\mathit{FP}(i,j)$).
3. **MINLP formulation and combinatorial equivalence**: objective `ipmuObjective`, literal
   formulation `IsIpMULiteralFeasible` (Eqs. (1.1)–(1.9)), repaired formulation
   `IsIpMUMilpFeasible` enforcing `x i j ≤ y j` for all `i, j`, structural lemmas on feasible
   assignments, combinatorial feasibility `IsIpMUSolFeasible` and objective `ipmuSolObjective`,
   and exact feasibility and objective equivalence between `IsIpMUMilpFeasible` and
   `IsIpMUSolFeasible`.
4. **Discrepancy witness for literal Eq. (1.1)**:
   `exists_fin2_literalMinlp_selfAssign_counterexample` exhibits a strongly connected 2-vertex
   instance satisfying every standing positivity and parameter hypothesis where literal Eq. (1.1)
   permits non-median self-assignment (`x 1 1 = 1`, `y 1 = 0`) at objective `0 < 5`, while every
   repaired solution has objective at least `5`.

## Main declarations

- `Papers.arxiv_2602_16170.Arc`, `Papers.arxiv_2602_16170.arcWeight`,
  `Papers.arxiv_2602_16170.pathArcList`, `Papers.arxiv_2602_16170.pathArcFinset`,
  `Papers.arxiv_2602_16170.length_pathArcList`,
  `Papers.arxiv_2602_16170.nodup_pathArcList_of_nodup_vertices`,
  `Papers.arxiv_2602_16170.sum_pathArcList_eq_addWeight`,
  `Papers.arxiv_2602_16170.sum_pathArcFinset_eq_addWeight_of_nodup`,
  `Papers.arxiv_2602_16170.IsStronglyConnected`.
- `Papers.arxiv_2602_16170.timeDist`, `Papers.arxiv_2602_16170.fastestPath`,
  `Papers.arxiv_2602_16170.fastestPath_nodup`,
  `Papers.arxiv_2602_16170.fastestPath_time_eq_dist`,
  `Papers.arxiv_2602_16170.fastestPath_time_le`,
  `Papers.arxiv_2602_16170.fastestPath_cost_le`, `Papers.arxiv_2602_16170.fastestTime`,
  `Papers.arxiv_2602_16170.fastestCost`, `Papers.arxiv_2602_16170.fastestArcs`.
- `Papers.arxiv_2602_16170.ipmuObjective`,
  `Papers.arxiv_2602_16170.IsIpMULiteralFeasible`,
  `Papers.arxiv_2602_16170.IsIpMUMilpFeasible`,
  `Papers.arxiv_2602_16170.existsUnique_assigned_of_isIpMUMilpFeasible`,
  `Papers.arxiv_2602_16170.fastest_of_isIpMUMilpFeasible`,
  `Papers.arxiv_2602_16170.card_filter_eq_of_isIpMUMilpFeasible`,
  `Papers.arxiv_2602_16170.IsIpMUSolFeasible`, `Papers.arxiv_2602_16170.ipmuSolObjective`,
  `Papers.arxiv_2602_16170.IsIpMUMilpFeasible.toSol`,
  `Papers.arxiv_2602_16170.IsIpMUSolFeasible.toMilp`,
  `Papers.arxiv_2602_16170.isIpMUMilpFeasible_iff_sol`.
- `Papers.arxiv_2602_16170.exists_fin2_literalMinlp_selfAssign_counterexample`.

## Source correspondence

- `IpMU.tex` (`\label{sec:problem}`, lines 284–349):
  - Bi-weighted directed graph `(V, A)` with `c^1, c^2 ≥ 0` (line 287): `Arc`, `arcWeight`,
    `IsStronglyConnected`.
  - Fastest paths `\mathit{FP}(i, j)`, times `C^1_{i,j}`, and costs `C^2_{i,j}` (line 291):
    `timeDist`, `fastestPath`, `fastestTime`, `fastestCost`, `fastestArcs`.
  - Objective Eq. (1) and constraints Eqs. (1.1)–(1.9) (lines 317–329): `ipmuObjective`,
    `IsIpMULiteralFeasible`, `IsIpMUMilpFeasible`, `IsIpMUSolFeasible`, `ipmuSolObjective`,
    `isIpMUMilpFeasible_iff_sol`.

## Formalization notes

- **Eq. (1.1) (`IpMU.tex:320`)**: The literal formulation writes `x_{ij} ≤ y_j` only for
  `i ≠ j`. Omitting the diagonal `i = j` allows a non-median client `j` (`y_j = 0`) to
  self-assign (`x_{jj} = 1`) without violating Eq. (1.4), strictly undercutting the true minimum
  (`exists_fin2_literalMinlp_selfAssign_counterexample`). The repaired predicate
  `Papers.arxiv_2602_16170.IsIpMUMilpFeasible` enforces `x i j ≤ y j` for all `i, j : V`.
- **Index ordering (`IpMU.tex:291`)**: Prose at line 291 writes `C^1_{s^\star, i}` and
  `C^2_{s^\star, i}` (median first), whereas Eq. (1), Eq. (1.4), and Algorithm 2 consistently
  write `\mathit{FP}(i, j)`, `C^1_{i,j}`, and `C^2_{i,j}` (client `i` first, median `j` second)
  for the fastest `c^1`-path from `j` to `i`. We use client-first indexing throughout.
- **Eq. (1.9) (`IpMU.tex:328`)**: The quantifier `\forall i,j \in V` on `y_j \in \{0,1\}` has an
  unused index `i` and is logically equivalent to `\forall j \in V`.
-/

@[expose] public section

namespace Papers.arxiv_2602_16170

/-! ### Genuine bi-weighted digraph carriers and path arc decomposition -/

section BiWeightedDigraph

/-- A directed arc `(a, b, e)` in a quiver `V`. -/
abbrev Arc (V : Type*) [Quiver V] := Σ a b : V, (a ⟶ b)

/-- Evaluate an arc-indexed weight function `w : Arc V → ℝ` on an arrow `e : a ⟶ b`. -/
def arcWeight {V : Type*} [Quiver V] (w : Arc V → ℝ) {a b : V} (e : a ⟶ b) : ℝ :=
  w ⟨a, b, e⟩

/-- Definitional unfolding of `Papers.arxiv_2602_16170.arcWeight`. -/
lemma arcWeight_def {V : Type*} [Quiver V] (w : Arc V → ℝ) :
    (arcWeight w : ∀ {a b : V}, (a ⟶ b) → ℝ) = fun {a b} e ↦ w ⟨a, b, e⟩ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_16170.arcWeight`. -/
@[simp, grind =] lemma arcWeight_apply {V : Type*} [Quiver V] (w : Arc V → ℝ) {a b : V}
    (e : a ⟶ b) : arcWeight w e = w ⟨a, b, e⟩ := rfl

section PathArcs

variable {V : Type*} [Quiver V]

/-- The list of directed arcs traversed along a walk `p : Quiver.Path a b` in traversal order. -/
def pathArcList {a : V} : ∀ {b : V}, Quiver.Path a b → List (Arc V)
  | _, .nil => []
  | _, .cons p e => pathArcList p ++ [⟨_, _, e⟩]

/-- The arc list of the empty walk `Quiver.Path.nil` is empty. -/
@[simp, grind =] lemma pathArcList_nil (a : V) :
    pathArcList (Quiver.Path.nil : Quiver.Path a a) = [] := rfl

/-- Appending an arrow `e` to `p` appends `⟨b, c, e⟩` to the end of `pathArcList p`. -/
@[simp, grind =] lemma pathArcList_cons {a b c : V} (p : Quiver.Path a b)
    (e : b ⟶ c) : pathArcList (p.cons e) = pathArcList p ++ [⟨b, c, e⟩] := rfl

/-- The arc list of a concatenated walk `p.comp q` is `pathArcList p ++ pathArcList q`. -/
@[simp] theorem pathArcList_comp {a b c : V} (p : Quiver.Path a b)
    (q : Quiver.Path b c) : pathArcList (p.comp q) = pathArcList p ++ pathArcList q := by
  induction q with
  | nil => simp
  | cons q' e ih => simp [Quiver.Path.comp_cons, ih, List.append_assoc]

/-- The length of `pathArcList p` equals the walk length `p.length`. -/
@[simp] theorem length_pathArcList {a b : V} (p : Quiver.Path a b) :
    (pathArcList p).length = p.length := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

private lemma snd_mem_vertices_of_mem_pathArcList {a b : V} {p : Quiver.Path a b} {x : Arc V}
    (hx : x ∈ pathArcList p) : x.2.1 ∈ p.vertices := by
  induction p with
  | nil => simp at hx
  | cons p' e ih =>
    rw [pathArcList_cons, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact (Quiver.Path.mem_vertices_cons p' e).mpr (.inl (ih hx))
    · exact Quiver.Path.end_mem_vertices _

/-- Every vertex-simple walk `p` traverses each directed arc at most once
(`(pathArcList p).Nodup`). -/
theorem nodup_pathArcList_of_nodup_vertices {a b : V} {p : Quiver.Path a b}
    (hnd : p.vertices.Nodup) : (pathArcList p).Nodup := by
  induction p with
  | nil => simp
  | @cons _ c p' e ih =>
    have hnd_cons : (p'.vertices ++ [c]).Nodup := by
      simpa [Quiver.Path.vertices_cons, List.concat_eq_append] using hnd
    have hc_not : c ∉ p'.vertices := fun hc ↦
      (List.nodup_append.mp hnd_cons).2.2 c hc c (List.mem_singleton_self c) rfl
    refine List.nodup_append.mpr ⟨ih (List.nodup_append.mp hnd_cons).1, List.nodup_singleton _,
      fun x hx y hy hxy ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst hxy
    exact hc_not (snd_mem_vertices_of_mem_pathArcList hx)

/-- Summing `f` along `pathArcList p` equals `p.addWeight` on arrow restrictions of `f`. -/
theorem sum_pathArcList_eq_addWeight {M : Type*} [AddMonoid M] {a b : V}
    (p : Quiver.Path a b) (f : Arc V → M) :
    ((pathArcList p).map f).sum = p.addWeight (fun {u v} e ↦ f ⟨u, v, e⟩) := by
  induction p with | nil => simp | cons _ _ ih => simp [pathArcList_cons, ih]

/-- The finite set of directed arcs traversed by a walk `p : Quiver.Path a b`. -/
noncomputable def pathArcFinset {a b : V} (p : Quiver.Path a b) :
    Finset (Arc V) := by
  classical exact (pathArcList p).toFinset

/-- Definitional unfolding of `Papers.arxiv_2602_16170.pathArcFinset`. -/
lemma pathArcFinset_def {a b : V} (p : Quiver.Path a b) :
    pathArcFinset p = (by classical exact (pathArcList p).toFinset) := rfl

/-- Membership in `pathArcFinset p` is equivalent to membership in `pathArcList p`. -/
@[simp, grind =] theorem mem_pathArcFinset_iff {a b : V} {p : Quiver.Path a b}
    {x : Arc V} : x ∈ pathArcFinset p ↔ x ∈ pathArcList p := by
  classical rw [pathArcFinset_def, List.mem_toFinset]

/-- The arc finset of `Quiver.Path.nil` is empty. -/
@[simp, grind =] theorem pathArcFinset_nil (a : V) :
    pathArcFinset (Quiver.Path.nil : Quiver.Path a a) = ∅ := by ext x; simp

/-- Along a vertex-simple walk `p`, summing `f` over `pathArcFinset p` equals `p.addWeight`. -/
theorem sum_pathArcFinset_eq_addWeight_of_nodup {M : Type*} [AddCommMonoid M]
    {a b : V} {p : Quiver.Path a b} (hnd : p.vertices.Nodup) (f : Arc V → M) :
    ∑ x ∈ pathArcFinset p, f x = p.addWeight (fun {u v} e ↦ f ⟨u, v, e⟩) := by
  classical
  rw [pathArcFinset_def, List.sum_toFinset f (nodup_pathArcList_of_nodup_vertices hnd)]
  exact sum_pathArcList_eq_addWeight p f

private lemma eq_nil_of_nodup_vertices_self {u : V} {p : Quiver.Path u u}
    (hp : p.vertices.Nodup) : p = Quiver.Path.nil := by
  cases p with
  | nil => rfl
  | cons p' e =>
    have hcons : (p'.vertices ++ [u]).Nodup := by
      simpa [Quiver.Path.vertices_cons, List.concat_eq_append] using hp
    exact absurd (Quiver.Path.start_mem_vertices p') fun hmem ↦
      (List.nodup_append.mp hcons).2.2 u hmem u (List.mem_singleton_self u) rfl

end PathArcs

/-- Strong connectivity of a quiver `V`: every vertex `j` has a directed walk to every vertex `i`,
aliased to Mathlib's canonical `Quiver.IsStronglyConnected V`. -/
abbrev IsStronglyConnected (V : Type*) [Quiver V] := Quiver.IsStronglyConnected V

/-- Definitional unfolding of `Papers.arxiv_2602_16170.IsStronglyConnected`. -/
lemma isStronglyConnected_def (V : Type*) [Quiver V] :
    IsStronglyConnected V = ∀ j i : V, Nonempty (Quiver.Path j i) := rfl

/-- Characterization of `Papers.arxiv_2602_16170.IsStronglyConnected` via reachability of all
pairs. -/
theorem isStronglyConnected_iff {V : Type*} [Quiver V] :
    IsStronglyConnected V ↔ ∀ j i : V, Nonempty (Quiver.Path j i) := Iff.rfl

/-- Bridge between `Papers.arxiv_2602_16170.IsStronglyConnected` and
`Quiver.IsStronglyConnected`. -/
theorem isStronglyConnected_iff_quiver (V : Type*) [Quiver V] :
    IsStronglyConnected V ↔ Quiver.IsStronglyConnected V := Iff.rfl

end BiWeightedDigraph

/-! ### Shortest traversal-time paths, times, and costs -/

section FastestPaths

section TimeDist

variable {V : Type*} [Quiver V]

/-- Shortest traversal-time distance in `WithTop ℝ` from median `j` to client `i` under arc
times `c1`, matching the paper's client-first indexing `(i, j)`. -/
noncomputable def timeDist (c1 : Arc V → ℝ) (i j : V) : WithTop ℝ :=
  Quiver.shortestPathDist (arcWeight c1) j i

/-- Definitional unfolding of `Papers.arxiv_2602_16170.timeDist`. -/
lemma timeDist_def (c1 : Arc V → ℝ) (i j : V) :
    timeDist c1 i j = Quiver.shortestPathDist (arcWeight c1) j i := rfl

/-- Under nonnegative arc times `c1`, the shortest traversal time from `i` to itself is `0`. -/
@[simp, grind =] theorem timeDist_self {c1 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a) (i : V) :
    timeDist c1 i i = 0 :=
  (Quiver.isConservativeWeight_of_nonneg fun _ _ e ↦ hc1 ⟨_, _, e⟩).shortestPathDist_self i

end TimeDist

section FastestPathChoice

variable {V : Type*} [Finite V] [Quiver V] [∀ a b : V, Finite (a ⟶ b)]

/-- Existence of a vertex-simple `c1`-optimal walk `j → i` minimizing secondary cost `c2`. -/
theorem exists_fastestPath (c1 c2 : Arc V → ℝ) (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i j : V) :
    ∃ p : Quiver.Path j i,
      p.vertices.Nodup ∧
      ((p.addWeight (arcWeight c1) : ℝ) : WithTop ℝ) = timeDist c1 i j ∧
      (∀ q : Quiver.Path j i, q.vertices.Nodup →
        ((q.addWeight (arcWeight c1) : ℝ) : WithTop ℝ) = timeDist c1 i j →
        p.addWeight (arcWeight c2) ≤ q.addWeight (arcWeight c2)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  have _ : Finite (Quiver.Path.BoundedPaths j i (Fintype.card V)) :=
    TauCeti.Quiver.finite_boundedPaths (Fintype.card V) j i
  let _ : Fintype (Quiver.Path.BoundedPaths j i (Fintype.card V)) := Fintype.ofFinite _
  have hc1_cons : Quiver.IsConservativeWeight (arcWeight c1) :=
    Quiver.isConservativeWeight_of_nonneg fun _ _ e ↦ hc1 ⟨_, _, e⟩
  let S : Finset (Quiver.Path.BoundedPaths j i (Fintype.card V)) :=
    Finset.univ.filter fun q ↦
      q.1.vertices.Nodup ∧ ((q.1.addWeight (arcWeight c1) : ℝ) : WithTop ℝ) = timeDist c1 i j
  have hSne : S.Nonempty := by
    obtain ⟨p₀, hp₀_nd, hp₀_lt, hp₀_eq⟩ :=
      hc1_cons.exists_lt_card_addWeight_eq_shortestPathDist (hsc j i)
    exact ⟨⟨p₀, hp₀_lt.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_nd, hp₀_eq⟩⟩
  obtain ⟨p_bdd, hp_mem, hp_min⟩ :=
    Finset.exists_min_image S (fun q ↦ q.1.addWeight (arcWeight c2)) hSne
  obtain ⟨hp_nd, hp_dist⟩ := (Finset.mem_filter.mp hp_mem).2
  refine ⟨p_bdd.1, hp_nd, hp_dist, fun q hq_nd hq_dist ↦ ?_⟩
  exact hp_min ⟨q, (Quiver.Path.length_lt_card_of_nodup_vertices hq_nd).le⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_nd, hq_dist⟩)

/-- A deterministic vertex-simple shortest `c1`-time walk `j → i` minimizing secondary cost `c2`
among all `c1`-optimal simple walks from `j` to `i`. -/
noncomputable def fastestPath (c1 c2 : Arc V → ℝ) (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i j : V) : Quiver.Path j i :=
  Classical.choose (exists_fastestPath c1 c2 hc1 hsc i j)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.fastestPath`. -/
lemma fastestPath_def (c1 c2 : Arc V → ℝ) (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected V)
    (i j : V) :
    fastestPath c1 c2 hc1 hsc i j = Classical.choose (exists_fastestPath c1 c2 hc1 hsc i j) := rfl

/-- Every chosen `fastestPath` has duplicate-free vertices. -/
theorem fastestPath_nodup {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected V)
    (i j : V) : (fastestPath c1 c2 hc1 hsc i j).vertices.Nodup :=
  (Classical.choose_spec (exists_fastestPath c1 c2 hc1 hsc i j)).1

/-- The `c1`-traversal time along `fastestPath` attains `timeDist c1 i j`. -/
theorem fastestPath_time_eq_dist {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i j : V) :
    (((fastestPath c1 c2 hc1 hsc i j).addWeight (arcWeight c1) : ℝ) : WithTop ℝ) =
      timeDist c1 i j :=
  (Classical.choose_spec (exists_fastestPath c1 c2 hc1 hsc i j)).2.1

/-- `fastestPath` minimizes `c1`-traversal time over all walks `q : Quiver.Path j i`. -/
theorem fastestPath_time_le {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) {i j : V} (q : Quiver.Path j i) :
    (fastestPath c1 c2 hc1 hsc i j).addWeight (arcWeight c1) ≤ q.addWeight (arcWeight c1) := by
  have hc1_cons : Quiver.IsConservativeWeight (arcWeight c1) :=
    Quiver.isConservativeWeight_of_nonneg fun _ _ e ↦ hc1 ⟨_, _, e⟩
  exact WithTop.coe_le_coe.mp
    ((fastestPath_time_eq_dist hc1 hsc i j).le.trans (hc1_cons.shortestPathDist_le_addWeight q))

/-- `fastestPath` minimizes `c2`-cost among all `c1`-optimal simple walks attaining
`timeDist c1 i j`. -/
theorem fastestPath_cost_le_of_eq_timeDist {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) {i j : V} {q : Quiver.Path j i} (hq_nd : q.vertices.Nodup)
    (hq_dist : ((q.addWeight (arcWeight c1) : ℝ) : WithTop ℝ) = timeDist c1 i j) :
    (fastestPath c1 c2 hc1 hsc i j).addWeight (arcWeight c2) ≤ q.addWeight (arcWeight c2) :=
  (Classical.choose_spec (exists_fastestPath c1 c2 hc1 hsc i j)).2.2 q hq_nd hq_dist

/-- `fastestPath` minimizes `c2`-cost among all `c1`-optimal simple walks `q : Quiver.Path j i`. -/
theorem fastestPath_cost_le {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) {i j : V} {q : Quiver.Path j i} (hq_nd : q.vertices.Nodup)
    (hq_opt : ∀ r : Quiver.Path j i, q.addWeight (arcWeight c1) ≤ r.addWeight (arcWeight c1)) :
    (fastestPath c1 c2 hc1 hsc i j).addWeight (arcWeight c2) ≤ q.addWeight (arcWeight c2) := by
  have hc1_cons : Quiver.IsConservativeWeight (arcWeight c1) :=
    Quiver.isConservativeWeight_of_nonneg fun _ _ e ↦ hc1 ⟨_, _, e⟩
  exact fastestPath_cost_le_of_eq_timeDist hc1 hsc hq_nd
    ((hc1_cons.coe_addWeight_eq_shortestPathDist_iff q).mpr hq_opt)

/-- From any vertex `i` to itself, `fastestPath` is the empty walk `Quiver.Path.nil`. -/
@[simp] theorem fastestPath_self {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i : V) :
    fastestPath c1 c2 hc1 hsc i i = Quiver.Path.nil :=
  eq_nil_of_nodup_vertices_self (fastestPath_nodup hc1 hsc i i)

/-- The shortest traversal time `C^1_{i,j}` along `fastestPath c1 c2 hc1 hsc i j`. -/
noncomputable def fastestTime (c1 c2 : Arc V → ℝ) (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i j : V) : ℝ :=
  (fastestPath c1 c2 hc1 hsc i j).addWeight (arcWeight c1)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.fastestTime`. -/
lemma fastestTime_def (c1 c2 : Arc V → ℝ) (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected V)
    (i j : V) :
    fastestTime c1 c2 hc1 hsc i j =
      (fastestPath c1 c2 hc1 hsc i j).addWeight (arcWeight c1) := rfl

/-- The primary traversal cost `C^2_{i,j}` along `fastestPath c1 c2 hc1 hsc i j`. -/
noncomputable def fastestCost (c1 c2 : Arc V → ℝ) (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i j : V) : ℝ :=
  (fastestPath c1 c2 hc1 hsc i j).addWeight (arcWeight c2)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.fastestCost`. -/
lemma fastestCost_def (c1 c2 : Arc V → ℝ) (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected V)
    (i j : V) :
    fastestCost c1 c2 hc1 hsc i j =
      (fastestPath c1 c2 hc1 hsc i j).addWeight (arcWeight c2) := rfl

/-- The arc set `\mathit{FP}(i, j)` of `fastestPath c1 c2 hc1 hsc i j`. -/
noncomputable def fastestArcs (c1 c2 : Arc V → ℝ) (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i j : V) : Finset (Arc V) :=
  pathArcFinset (fastestPath c1 c2 hc1 hsc i j)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.fastestArcs`. -/
lemma fastestArcs_def (c1 c2 : Arc V → ℝ) (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected V)
    (i j : V) : fastestArcs c1 c2 hc1 hsc i j = pathArcFinset (fastestPath c1 c2 hc1 hsc i j) := rfl

/-- The self-service shortest time `C^1_{i,i}` is `0`. -/
@[simp] theorem fastestTime_self {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i : V) : fastestTime c1 c2 hc1 hsc i i = 0 := by
  simp [fastestTime_def]

/-- The self-service transport cost `C^2_{i,i}` is `0`. -/
@[simp] theorem fastestCost_self {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i : V) : fastestCost c1 c2 hc1 hsc i i = 0 := by
  simp [fastestCost_def]

/-- The self-service arc set `\mathit{FP}(i, i)` is empty. -/
@[simp] theorem fastestArcs_self {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i : V) : fastestArcs c1 c2 hc1 hsc i i = ∅ := by
  simp [fastestArcs_def]

/-- Shortest traversal times `C^1_{i,j}` are nonnegative whenever `c1 ≥ 0`. -/
theorem fastestTime_nonneg {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i j : V) : 0 ≤ fastestTime c1 c2 hc1 hsc i j :=
  (fastestPath c1 c2 hc1 hsc i j).addWeight_nonneg fun _ _ e ↦ hc1 ⟨_, _, e⟩

/-- Transport costs `C^2_{i,j}` are nonnegative whenever `c2 ≥ 0`. -/
theorem fastestCost_nonneg {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (hc2 : ∀ a, 0 ≤ c2 a) (i j : V) :
    0 ≤ fastestCost c1 c2 hc1 hsc i j :=
  (fastestPath c1 c2 hc1 hsc i j).addWeight_nonneg fun _ _ e ↦ hc2 ⟨_, _, e⟩

/-- Casting `fastestTime c1 c2 hc1 hsc i j` to `WithTop ℝ` recovers `timeDist c1 i j`. -/
theorem fastestTime_coe_eq_timeDist {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i j : V) :
    (fastestTime c1 c2 hc1 hsc i j : WithTop ℝ) = timeDist c1 i j :=
  fastestPath_time_eq_dist hc1 hsc i j

/-- `fastestTime` does not depend on the choice of secondary cost function `c2`. -/
theorem fastestTime_congr_cost {c1 c2 c2' : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i j : V) :
    fastestTime c1 c2 hc1 hsc i j = fastestTime c1 c2' hc1 hsc i j :=
  WithTop.coe_inj.mp
    ((fastestTime_coe_eq_timeDist hc1 hsc i j).trans
      (fastestTime_coe_eq_timeDist hc1 hsc i j).symm)

/-- `C^1_{i,j}` equals the sum of `c1` over `fastestArcs c1 c2 hc1 hsc i j`. -/
theorem fastestTime_eq_sum_fastestArcs {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i j : V) :
    fastestTime c1 c2 hc1 hsc i j = ∑ a ∈ fastestArcs c1 c2 hc1 hsc i j, c1 a := by
  rw [fastestTime_def, fastestArcs_def]
  exact (sum_pathArcFinset_eq_addWeight_of_nodup (fastestPath_nodup hc1 hsc i j) c1).symm

/-- `C^2_{i,j}` equals the sum of `c2` over `fastestArcs c1 c2 hc1 hsc i j`. -/
theorem fastestCost_eq_sum_fastestArcs {c1 c2 : Arc V → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected V) (i j : V) :
    fastestCost c1 c2 hc1 hsc i j = ∑ a ∈ fastestArcs c1 c2 hc1 hsc i j, c2 a := by
  rw [fastestCost_def, fastestArcs_def]
  exact (sum_pathArcFinset_eq_addWeight_of_nodup (fastestPath_nodup hc1 hsc i j) c2).symm

end FastestPathChoice

end FastestPaths

/-! ### MINLP formulation and exact combinatorial equivalence -/

section Formulation

section Objective

variable {V : Type*} [Fintype V] [Quiver V]

/-- The IpMU objective function (Eq. (1)): total demand-weighted transport cost after applying
arc cost reductions `b` along the assigned fastest paths `FP i j`. -/
def ipmuObjective (ω : V → ℝ) (C2 : V → V → ℝ) (FP : V → V → Finset (Arc V))
    (x : V → V → ℝ) (b : Arc V → ℝ) : ℝ :=
  ∑ i : V, ω i * ∑ j : V, (C2 i j - ∑ a ∈ FP i j, b a) * x i j

/-- Definitional unfolding of `Papers.arxiv_2602_16170.ipmuObjective`. -/
lemma ipmuObjective_def (ω : V → ℝ) (C2 : V → V → ℝ) (FP : V → V → Finset (Arc V))
    (x : V → V → ℝ) (b : Arc V → ℝ) : ipmuObjective ω C2 FP x b =
      ∑ i : V, ω i * ∑ j : V, (C2 i j - ∑ a ∈ FP i j, b a) * x i j := rfl

/-- Combinatorial IpMU objective at assignment `assign : V → V` and upgrade vector `b`. -/
def ipmuSolObjective (ω : V → ℝ) (C2 : V → V → ℝ) (FP : V → V → Finset (Arc V))
    (assign : V → V) (b : Arc V → ℝ) : ℝ :=
  ∑ i : V, ω i * (C2 i (assign i) - ∑ a ∈ FP i (assign i), b a)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.ipmuSolObjective`. -/
lemma ipmuSolObjective_def (ω : V → ℝ) (C2 : V → V → ℝ) (FP : V → V → Finset (Arc V))
    (assign : V → V) (b : Arc V → ℝ) : ipmuSolObjective ω C2 FP assign b =
      ∑ i : V, ω i * (C2 i (assign i) - ∑ a ∈ FP i (assign i), b a) := rfl

end Objective

section Feasibility

variable {V : Type*} [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)]

/-- Literal feasibility predicate matching Eqs. (1.1)–(1.9) of the source formulation, where
Eq. (1.1) is restricted to off-diagonal pairs `i ≠ j`. -/
def IsIpMULiteralFeasible (p : ℕ) (B : ℝ) (u : Arc V → ℝ) (C1 : V → V → ℝ)
    (y : V → ℝ) (x : V → V → ℝ) (b : Arc V → ℝ) : Prop :=
  (∀ i j, i ≠ j → x i j ≤ y j) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∑ j, y j = (p : ℝ)) ∧
  (∀ i j, y j + ∑ s ∈ Finset.univ.filter (fun s ↦ C1 i j < C1 i s), x i s ≤ 1) ∧
  (∑ a, b a ≤ B) ∧ (∀ a, b a ≤ u a) ∧ (∀ a, 0 ≤ b a) ∧
  (∀ i j, x i j = 0 ∨ x i j = 1) ∧ (∀ j, y j = 0 ∨ y j = 1)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.IsIpMULiteralFeasible`. -/
lemma isIpMULiteralFeasible_def (p : ℕ) (B : ℝ) (u : Arc V → ℝ) (C1 : V → V → ℝ)
    (y : V → ℝ) (x : V → V → ℝ) (b : Arc V → ℝ) :
    IsIpMULiteralFeasible p B u C1 y x b =
      ((∀ i j, i ≠ j → x i j ≤ y j) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∑ j, y j = (p : ℝ)) ∧
       (∀ i j, y j + ∑ s ∈ Finset.univ.filter (fun s ↦ C1 i j < C1 i s), x i s ≤ 1) ∧
       (∑ a, b a ≤ B) ∧ (∀ a, b a ≤ u a) ∧ (∀ a, 0 ≤ b a) ∧
       (∀ i j, x i j = 0 ∨ x i j = 1) ∧ (∀ j, y j = 0 ∨ y j = 1)) := rfl

/-- Characterization of literal MINLP feasibility (Eqs. (1.1)–(1.9)). -/
@[simp, grind =] theorem isIpMULiteralFeasible_iff {p : ℕ} {B : ℝ} {u : Arc V → ℝ}
    {C1 : V → V → ℝ} {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ} :
    IsIpMULiteralFeasible p B u C1 y x b ↔
      (∀ i j, i ≠ j → x i j ≤ y j) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∑ j, y j = (p : ℝ)) ∧
      (∀ i j, y j + ∑ s ∈ Finset.univ.filter (fun s ↦ C1 i j < C1 i s), x i s ≤ 1) ∧
      (∑ a, b a ≤ B) ∧ (∀ a, b a ≤ u a) ∧ (∀ a, 0 ≤ b a) ∧
      (∀ i j, x i j = 0 ∨ x i j = 1) ∧ (∀ j, y j = 0 ∨ y j = 1) := Iff.rfl

/-- Repaired MILP feasibility predicate replacing Eq. (1.1) with `∀ i j, x i j ≤ y j` so every
client must be assigned to an open median (including self-assignment when `i = j`). -/
def IsIpMUMilpFeasible (p : ℕ) (B : ℝ) (u : Arc V → ℝ) (C1 : V → V → ℝ)
    (y : V → ℝ) (x : V → V → ℝ) (b : Arc V → ℝ) : Prop :=
  (∀ i j, x i j ≤ y j) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∑ j, y j = (p : ℝ)) ∧
  (∀ i j, y j + ∑ s ∈ Finset.univ.filter (fun s ↦ C1 i j < C1 i s), x i s ≤ 1) ∧
  (∑ a, b a ≤ B) ∧ (∀ a, b a ≤ u a) ∧ (∀ a, 0 ≤ b a) ∧
  (∀ i j, x i j = 0 ∨ x i j = 1) ∧ (∀ j, y j = 0 ∨ y j = 1)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.IsIpMUMilpFeasible`. -/
lemma isIpMUMilpFeasible_def (p : ℕ) (B : ℝ) (u : Arc V → ℝ) (C1 : V → V → ℝ)
    (y : V → ℝ) (x : V → V → ℝ) (b : Arc V → ℝ) :
    IsIpMUMilpFeasible p B u C1 y x b =
      ((∀ i j, x i j ≤ y j) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∑ j, y j = (p : ℝ)) ∧
       (∀ i j, y j + ∑ s ∈ Finset.univ.filter (fun s ↦ C1 i j < C1 i s), x i s ≤ 1) ∧
       (∑ a, b a ≤ B) ∧ (∀ a, b a ≤ u a) ∧ (∀ a, 0 ≤ b a) ∧
       (∀ i j, x i j = 0 ∨ x i j = 1) ∧ (∀ j, y j = 0 ∨ y j = 1)) := rfl

/-- Characterization of repaired MILP feasibility. -/
@[simp, grind =] theorem isIpMUMilpFeasible_iff {p : ℕ} {B : ℝ} {u : Arc V → ℝ}
    {C1 : V → V → ℝ} {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ} :
    IsIpMUMilpFeasible p B u C1 y x b ↔
      (∀ i j, x i j ≤ y j) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∑ j, y j = (p : ℝ)) ∧
      (∀ i j, y j + ∑ s ∈ Finset.univ.filter (fun s ↦ C1 i j < C1 i s), x i s ≤ 1) ∧
      (∑ a, b a ≤ B) ∧ (∀ a, b a ≤ u a) ∧ (∀ a, 0 ≤ b a) ∧
      (∀ i j, x i j = 0 ∨ x i j = 1) ∧ (∀ j, y j = 0 ∨ y j = 1) := Iff.rfl

/-- Every repaired MILP feasible solution is also feasible for the literal formulation. -/
theorem IsIpMUMilpFeasible.toLiteral {p : ℕ} {B : ℝ} {u : Arc V → ℝ} {C1 : V → V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ} (h : IsIpMUMilpFeasible p B u C1 y x b) :
    IsIpMULiteralFeasible p B u C1 y x b :=
  ⟨fun i j _ ↦ h.1 i j, h.2⟩

private lemma nonneg_of_zero_or_one {r : ℝ} (hr : r = 0 ∨ r = 1) : 0 ≤ r := by
  rcases hr with rfl | rfl <;> norm_num

/-- In any repaired MILP feasible solution, each client `i` is assigned to a unique open median
`j` satisfying `x i j = 1` and `y j = 1`. -/
theorem existsUnique_assigned_of_isIpMUMilpFeasible {p : ℕ} {B : ℝ} {u : Arc V → ℝ}
    {C1 : V → V → ℝ} {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ}
    (h : IsIpMUMilpFeasible p B u C1 y x b) (i : V) : ∃! j : V, x i j = 1 ∧ y j = 1 := by
  classical
  rcases h with ⟨hxy, hsum_x, _, _, _, _, _, hx01, hy01⟩
  have hex : ∃ j : V, x i j = 1 := by
    by_contra hnone; push Not at hnone
    have h01 : (0 : ℝ) = 1 := by
      simpa [fun j ↦ (hx01 i j).resolve_right (hnone j)] using hsum_x i
    norm_num at h01
  obtain ⟨j, hjx⟩ := hex
  have hjy : y j = 1 := by
    rcases hy01 j with hy0 | hy1
    · have hle := hxy i j; rw [hjx, hy0] at hle; norm_num at hle
    · exact hy1
  refine ⟨j, ⟨hjx, hjy⟩, fun j' ⟨hj'x, _⟩ ↦ ?_⟩
  by_contra hne
  have hge : x i j' + x i j ≤ ∑ s : V, x i s := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j', j} : Finset V))
      fun s _ _ ↦ nonneg_of_zero_or_one (hx01 i s)
    simpa [Finset.sum_pair hne] using hsum
  rw [hj'x, hjx, hsum_x i] at hge; norm_num at hge

/-- In any repaired MILP feasible solution, the assigned median `j` for client `i` minimizes
`C1 i s` over all open medians `s` (`y s = 1`). -/
theorem fastest_of_isIpMUMilpFeasible {p : ℕ} {B : ℝ} {u : Arc V → ℝ} {C1 : V → V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ}
    (h : IsIpMUMilpFeasible p B u C1 y x b) {i j s : V} (hx : x i j = 1) (hy : y s = 1) :
    C1 i j ≤ C1 i s := by
  rcases h with ⟨_, _, _, hfast, _, _, _, hx01, _⟩
  by_contra hnot
  have hlt : C1 i s < C1 i j := lt_of_not_ge hnot
  have hle := hfast i s; rw [hy] at hle
  have hx_mem : x i j ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ C1 i s < C1 i k), x i k :=
    Finset.single_le_sum (fun k _ ↦ nonneg_of_zero_or_one (hx01 i k))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
  linarith

/-- The set of open medians `Finset.univ.filter (fun j ↦ y j = 1)` of a repaired MILP feasible
solution has cardinality `p`. -/
theorem card_filter_eq_of_isIpMUMilpFeasible {p : ℕ} {B : ℝ} {u : Arc V → ℝ} {C1 : V → V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ} (h : IsIpMUMilpFeasible p B u C1 y x b) :
    (Finset.univ.filter (fun j ↦ y j = 1)).card = p := by
  rcases h with ⟨_, _, hsum_y, _, _, _, _, _, hy01⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (fun j ↦ y j = 1) y
  have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ y j = 1), y j =
      ((Finset.univ.filter (fun j ↦ y j = 1)).card : ℝ) :=
    (Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2).trans (by simp)
  have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ y j = 1), y j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ (hy01 j).resolve_right (Finset.mem_filter.mp hj).2
  rw [h1, h0, add_zero, hsum_y] at hsplit
  exact Nat.cast_injective hsplit

/-- Combinatorial feasibility predicate for an IpMU solution `(S, assign, b)` consisting of a
`p`-element median set `S`, a fastest-time assignment `assign : V → V`, and upgrade vector `b`. -/
def IsIpMUSolFeasible (p : ℕ) (B : ℝ) (u : Arc V → ℝ) (C1 : V → V → ℝ)
    (S : Finset V) (assign : V → V) (b : Arc V → ℝ) : Prop :=
  S.card = p ∧ (∀ i, assign i ∈ S) ∧ (∀ i, ∀ s ∈ S, C1 i (assign i) ≤ C1 i s) ∧
  (∀ a, 0 ≤ b a ∧ b a ≤ u a) ∧ ∑ a, b a ≤ B

/-- Definitional unfolding of `Papers.arxiv_2602_16170.IsIpMUSolFeasible`. -/
lemma isIpMUSolFeasible_def (p : ℕ) (B : ℝ) (u : Arc V → ℝ) (C1 : V → V → ℝ)
    (S : Finset V) (assign : V → V) (b : Arc V → ℝ) :
    IsIpMUSolFeasible p B u C1 S assign b =
      (S.card = p ∧ (∀ i, assign i ∈ S) ∧ (∀ i, ∀ s ∈ S, C1 i (assign i) ≤ C1 i s) ∧
       (∀ a, 0 ≤ b a ∧ b a ≤ u a) ∧ ∑ a, b a ≤ B) := rfl

/-- Characterization of combinatorial IpMU solution feasibility. -/
@[simp, grind =] theorem isIpMUSolFeasible_iff {p : ℕ} {B : ℝ} {u : Arc V → ℝ}
    {C1 : V → V → ℝ} {S : Finset V} {assign : V → V} {b : Arc V → ℝ} :
    IsIpMUSolFeasible p B u C1 S assign b ↔
      S.card = p ∧ (∀ i, assign i ∈ S) ∧ (∀ i, ∀ s ∈ S, C1 i (assign i) ≤ C1 i s) ∧
      (∀ a, 0 ≤ b a ∧ b a ≤ u a) ∧ ∑ a, b a ≤ B := Iff.rfl

end Feasibility

section Equivalence

/-- The set of open medians extracted from a median indicator vector `y : V → ℝ`. -/
noncomputable def milpMedians {V : Type*} [Fintype V] (y : V → ℝ) : Finset V :=
  Finset.univ.filter (fun j ↦ y j = 1)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.milpMedians`. -/
lemma milpMedians_def {V : Type*} [Fintype V] (y : V → ℝ) :
    milpMedians y = Finset.univ.filter (fun j ↦ y j = 1) := rfl

/-- Membership in `milpMedians y` holds iff `y j = 1`. -/
@[simp, grind =] theorem mem_milpMedians_iff {V : Type*} [Fintype V] {y : V → ℝ} {j : V} :
    j ∈ milpMedians y ↔ y j = 1 := by simp [milpMedians_def]

/-- The `0`-`1` median indicator vector associated to a median finset `S : Finset V`. -/
noncomputable def solMedianVec {V : Type*} (S : Finset V) (j : V) : ℝ := by
  classical exact if j ∈ S then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2602_16170.solMedianVec`. -/
lemma solMedianVec_def {V : Type*} (S : Finset V) (j : V) :
    solMedianVec S j = (by classical exact if j ∈ S then 1 else 0) := rfl

/-- `solMedianVec S j` equals `1` when `j ∈ S` and `0` otherwise. -/
@[simp, grind =] theorem solMedianVec_eq_one_iff {V : Type*} {S : Finset V} {j : V} :
    solMedianVec S j = 1 ↔ j ∈ S := by
  classical rw [solMedianVec_def]; split_ifs with hj <;> simp [hj]

/-- The `0`-`1` assignment matrix associated to an assignment function `assign : V → V`. -/
noncomputable def solAssignMat {V : Type*} (assign : V → V) (i j : V) : ℝ := by
  classical exact if j = assign i then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2602_16170.solAssignMat`. -/
lemma solAssignMat_def {V : Type*} (assign : V → V) (i j : V) :
    solAssignMat assign i j = (by classical exact if j = assign i then 1 else 0) := rfl

/-- `solAssignMat assign i j` equals `1` iff `j = assign i`. -/
@[simp, grind =] theorem solAssignMat_eq_one_iff {V : Type*} {assign : V → V} {i j : V} :
    solAssignMat assign i j = 1 ↔ j = assign i := by
  classical rw [solAssignMat_def]; split_ifs with hj <;> simp [hj]

variable {V : Type*} [Fintype V] [Quiver V]

/-- Evaluating `ipmuObjective` at `solAssignMat assign` equals `ipmuSolObjective`. -/
theorem ipmuObjective_solAssignMat (ω : V → ℝ) (C2 : V → V → ℝ) (FP : V → V → Finset (Arc V))
    (assign : V → V) (b : Arc V → ℝ) :
    ipmuObjective ω C2 FP (solAssignMat assign) b = ipmuSolObjective ω C2 FP assign b := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; simp [solAssignMat_def]

variable [∀ a b : V, Fintype (a ⟶ b)]

/-- The unique assigned median for client `i` extracted from a repaired MILP feasible solution. -/
noncomputable def IsIpMUMilpFeasible.solAssign {p : ℕ} {B : ℝ} {u : Arc V → ℝ} {C1 : V → V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ}
    (h : IsIpMUMilpFeasible p B u C1 y x b) (i : V) : V :=
  (existsUnique_assigned_of_isIpMUMilpFeasible h i).choose

/-- Characterization of `IsIpMUMilpFeasible.solAssign`: `x i (h.solAssign i) = 1` and
`y (h.solAssign i) = 1`. -/
theorem IsIpMUMilpFeasible.solAssign_spec {p : ℕ} {B : ℝ} {u : Arc V → ℝ} {C1 : V → V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ}
    (h : IsIpMUMilpFeasible p B u C1 y x b) (i : V) :
    x i (h.solAssign i) = 1 ∧ y (h.solAssign i) = 1 :=
  (existsUnique_assigned_of_isIpMUMilpFeasible h i).choose_spec.1

/-- Uniqueness characterization for `IsIpMUMilpFeasible.solAssign`: `j = h.solAssign i` iff
`x i j = 1`. -/
theorem IsIpMUMilpFeasible.eq_solAssign_iff {p : ℕ} {B : ℝ} {u : Arc V → ℝ} {C1 : V → V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ}
    (h : IsIpMUMilpFeasible p B u C1 y x b) {i j : V} : j = h.solAssign i ↔ x i j = 1 := by
  refine ⟨fun hj ↦ hj ▸ (h.solAssign_spec i).1, fun hxj ↦ ?_⟩
  have hyj : y j = 1 := by
    rcases h.2.2.2.2.2.2.2.2 j with hy0 | hy1
    · have hle := h.1 i j; rw [hxj, hy0] at hle; norm_num at hle
    · exact hy1
  exact (existsUnique_assigned_of_isIpMUMilpFeasible h i).choose_spec.2 j ⟨hxj, hyj⟩

private lemma solAssignMat_eq_of_milp {p : ℕ} {B : ℝ} {u : Arc V → ℝ} {C1 : V → V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ} (h : IsIpMUMilpFeasible p B u C1 y x b) :
    x = solAssignMat h.solAssign := by
  ext i j; classical rw [solAssignMat_def]; split_ifs with hj
  · exact h.eq_solAssign_iff.mp hj
  · exact (h.2.2.2.2.2.2.2.1 i j).resolve_right (mt h.eq_solAssign_iff.mpr hj)

private lemma solMedianVec_eq_of_milp {p : ℕ} {B : ℝ} {u : Arc V → ℝ} {C1 : V → V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ} (h : IsIpMUMilpFeasible p B u C1 y x b) :
    y = solMedianVec (milpMedians y) := by
  ext j; classical rw [solMedianVec_def]; split_ifs with hj
  · exact mem_milpMedians_iff.mp hj
  · exact (h.2.2.2.2.2.2.2.2 j).resolve_right (mt mem_milpMedians_iff.mpr hj)

/-- Every repaired MILP feasible solution `(y, x, b)` yields a combinatorially feasible solution
`(milpMedians y, h.solAssign, b)`. -/
theorem IsIpMUMilpFeasible.toSol {p : ℕ} {B : ℝ} {u : Arc V → ℝ} {C1 : V → V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ} (h : IsIpMUMilpFeasible p B u C1 y x b) :
    IsIpMUSolFeasible p B u C1 (milpMedians y) h.solAssign b :=
  ⟨card_filter_eq_of_isIpMUMilpFeasible h,
   fun i ↦ mem_milpMedians_iff.mpr (h.solAssign_spec i).2,
   fun i _ hs ↦ fastest_of_isIpMUMilpFeasible h (h.solAssign_spec i).1 (mem_milpMedians_iff.mp hs),
   fun a ↦ ⟨h.2.2.2.2.2.2.1 a, h.2.2.2.2.2.1 a⟩, h.2.2.2.2.1⟩

/-- The MILP objective of `(y, x, b)` equals `ipmuSolObjective` at `h.solAssign`. -/
theorem IsIpMUMilpFeasible.ipmuObjective_eq_solObjective {p : ℕ} {B : ℝ} {u : Arc V → ℝ}
    {C1 : V → V → ℝ} {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ}
    (h : IsIpMUMilpFeasible p B u C1 y x b) (ω : V → ℝ) (C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) :
    ipmuObjective ω C2 FP x b = ipmuSolObjective ω C2 FP h.solAssign b := by
  conv_lhs => rw [solAssignMat_eq_of_milp h]
  exact ipmuObjective_solAssignMat ω C2 FP h.solAssign b

/-- Every combinatorially feasible solution `(S, assign, b)` lifts to a repaired MILP feasible
solution `(solMedianVec S, solAssignMat assign, b)`. -/
theorem IsIpMUSolFeasible.toMilp {p : ℕ} {B : ℝ} {u : Arc V → ℝ} {C1 : V → V → ℝ}
    {S : Finset V} {assign : V → V} {b : Arc V → ℝ} (h : IsIpMUSolFeasible p B u C1 S assign b) :
    IsIpMUMilpFeasible p B u C1 (solMedianVec S) (solAssignMat assign) b := by
  classical
  rcases h with ⟨hcard, hmem, hfast, hb, hB⟩
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_, fun i j ↦ ?_, hB, fun a ↦ (hb a).2, fun a ↦ (hb a).1,
    fun i j ↦ ?_, fun j ↦ ?_⟩
  · simp only [solAssignMat_def, solMedianVec_def]
    split_ifs with hj1 hj2
    exacts [le_rfl, absurd (hj1 ▸ hmem i) hj2, zero_le_one, le_rfl]
  · simp [solAssignMat_def]
  · simp [solMedianVec_def, hcard]
  · by_cases hjS : j ∈ S
    · have hsum0 : ∑ s ∈ Finset.univ.filter (fun s ↦ C1 i j < C1 i s),
          solAssignMat assign i s = 0 := Finset.sum_eq_zero fun s hs ↦ by
        have hne : s ≠ assign i := fun hse ↦
          not_lt_of_ge (hse ▸ hfast i j hjS) (Finset.mem_filter.mp hs).2
        simp [solAssignMat_def, hne]
      rw [solMedianVec_eq_one_iff.mpr hjS, hsum0, add_zero]
    · have hy0 : solMedianVec S j = 0 := by simp [solMedianVec_def, hjS]
      have hsum_le : ∑ s ∈ Finset.univ.filter (fun s ↦ C1 i j < C1 i s),
          solAssignMat assign i s ≤ 1 := by
        calc ∑ s ∈ Finset.univ.filter (fun s ↦ C1 i j < C1 i s), solAssignMat assign i s
            ≤ ∑ s : V, solAssignMat assign i s :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ ↦ by
                simp only [solAssignMat_def]; split_ifs <;> norm_num
          _ = 1 := by simp [solAssignMat_def]
      linarith
  · simp only [solAssignMat_def]; split_ifs <;> simp
  · simp only [solMedianVec_def]; split_ifs <;> simp

/-- A combinatorial tuple `(S, assign, b)` is feasible iff
`(solMedianVec S, solAssignMat assign, b)` is repaired MILP feasible. -/
theorem isIpMUMilpFeasible_solMedianVec_solAssignMat_iff {p : ℕ} {B : ℝ} {u : Arc V → ℝ}
    {C1 : V → V → ℝ} {S : Finset V} {assign : V → V} {b : Arc V → ℝ} :
    IsIpMUMilpFeasible p B u C1 (solMedianVec S) (solAssignMat assign) b ↔
      IsIpMUSolFeasible p B u C1 S assign b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.toMilp⟩
  have hsol := h.toSol
  have hS : milpMedians (solMedianVec S) = S := by ext j; simp
  have hass : h.solAssign = assign := by ext i; symm; exact h.eq_solAssign_iff.mpr (by simp)
  rwa [hS, hass] at hsol

/-- **Exact MINLP-to-combinatorial equivalence**: `(y, x, b)` is repaired MILP feasible iff it is
the indicator encoding `(solMedianVec S, solAssignMat assign, b)` of a combinatorially feasible
solution `(S, assign, b)`. -/
theorem isIpMUMilpFeasible_iff_sol {p : ℕ} {B : ℝ} {u : Arc V → ℝ} {C1 : V → V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ} :
    IsIpMUMilpFeasible p B u C1 y x b ↔
      ∃ (S : Finset V) (assign : V → V),
        y = solMedianVec S ∧ x = solAssignMat assign ∧ IsIpMUSolFeasible p B u C1 S assign b :=
  ⟨fun h ↦ ⟨milpMedians y, h.solAssign, solMedianVec_eq_of_milp h, solAssignMat_eq_of_milp h,
      h.toSol⟩,
   by rintro ⟨S, assign, rfl, rfl, hsol⟩; exact hsol.toMilp⟩

/-- Exact existential and objective-value equivalence between repaired MILP feasibility and
combinatorial feasibility. -/
theorem exists_isIpMUMilpFeasible_obj_iff_exists_isIpMUSolFeasible_obj {p : ℕ} {B : ℝ}
    {u : Arc V → ℝ} {C1 C2 : V → V → ℝ} {FP : V → V → Finset (Arc V)} {ω : V → ℝ}
    {b : Arc V → ℝ} {val : ℝ} :
    (∃ y x, IsIpMUMilpFeasible p B u C1 y x b ∧ ipmuObjective ω C2 FP x b = val) ↔
      (∃ S assign, IsIpMUSolFeasible p B u C1 S assign b ∧
        ipmuSolObjective ω C2 FP assign b = val) :=
  ⟨fun ⟨y, _, h, hval⟩ ↦ ⟨milpMedians y, h.solAssign, h.toSol,
      (h.ipmuObjective_eq_solObjective ω C2 FP).symm.trans hval⟩,
   fun ⟨S, assign, h, hval⟩ ↦ ⟨solMedianVec S, solAssignMat assign, h.toMilp,
      (ipmuObjective_solAssignMat ω C2 FP assign b).trans hval⟩⟩

end Equivalence

end Formulation

/-! ### Literal Eq. (1.1) self-assignment counterexample (Note 1) -/

section Counterexample

attribute [local instance] Quiver.finTwoCycleQuiver

/-- Finite arrow-type instance for `Quiver.finTwoCycleQuiver` on `Fin 2`. -/
local instance instFintypeFinTwoCycleHom (a b : Fin 2) : Fintype (a ⟶ b) :=
  if h : a ≠ b then ⟨{⟨h⟩}, fun ⟨_⟩ ↦ by simp⟩ else ⟨∅, fun x ↦ absurd x.down h⟩

private theorem finTwoCycleStronglyConnected : IsStronglyConnected (Fin 2) := fun j i ↦ by
  fin_cases j <;> fin_cases i
  · exact ⟨Quiver.Path.nil⟩
  · exact ⟨Quiver.Hom.toPath (⟨by decide⟩ : (0 : Fin 2) ⟶ 1)⟩
  · exact ⟨Quiver.Hom.toPath (⟨by decide⟩ : (1 : Fin 2) ⟶ 0)⟩
  · exact ⟨Quiver.Path.nil⟩

private lemma finTwoCycle_fastestPath_ne {c1 c2 : Arc (Fin 2) → ℝ} (hc1 : ∀ a, 0 ≤ c1 a)
    (hsc : IsStronglyConnected (Fin 2)) {i j : Fin 2} (hne : j ≠ i) :
    fastestPath c1 c2 hc1 hsc i j = Quiver.Hom.toPath (⟨hne⟩ : j ⟶ i) := by
  have hnd := fastestPath_nodup (c1 := c1) (c2 := c2) hc1 hsc i j
  have hlt : (fastestPath c1 c2 hc1 hsc i j).length < 2 := by
    simpa using Quiver.Path.length_lt_card_of_nodup_vertices hnd
  rcases Nat.eq_zero_or_pos (fastestPath c1 c2 hc1 hsc i j).length with hp0 | hpos
  · exact absurd (Quiver.Path.eq_of_length_zero _ hp0) hne
  · have hp1 : (fastestPath c1 c2 hc1 hsc i j).length = 1 := by omega
    obtain ⟨c, f, q, hq0, hp_eq⟩ :=
      Quiver.Path.eq_toPath_comp_of_length_eq_succ (fastestPath c1 c2 hc1 hsc i j) hp1
    obtain rfl : c = i := Quiver.Path.eq_of_length_zero q hq0
    obtain rfl : q = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero q hq0
    obtain rfl : f = ⟨hne⟩ := by cases f; rfl
    simpa [Quiver.Path.comp_nil] using hp_eq

/-- **Literal Eq. (1.1) counterexample on `Fin 2`**: on the strongly connected 2-cycle quiver with
`c1 = 1`, `c2 = 5`, `u = c2`, `ω = 1`, `p = 1`, and `B = 0`, every repaired MILP feasible solution
has objective at least `5`, whereas literal `IsIpMULiteralFeasible` (requiring `x i j ≤ y j` only
for `i ≠ j`) admits `y = ![1, 0]`, `x = fun i j ↦ if i = j then 1 else 0`, `b = 0` with objective
`0 < 5`. -/
theorem exists_fin2_literalMinlp_selfAssign_counterexample :
    ∃ (c1 c2 u : Arc (Fin 2) → ℝ) (ω : Fin 2 → ℝ)
      (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 2)),
      let C1 := fastestTime c1 c2 hc1 hsc
      let C2 := fastestCost c1 c2 hc1 hsc
      let FP := fastestArcs c1 c2 hc1 hsc
      (∀ a, 0 < c1 a) ∧ (∀ a, 0 < c2 a) ∧
      (∀ a, c1 a = 1) ∧ (∀ a, c2 a = 5) ∧ (∀ a, u a = c2 a) ∧ (∀ i, ω i = 1) ∧
      (∀ y x b, IsIpMUMilpFeasible 1 0 u C1 y x b → 5 ≤ ipmuObjective ω C2 FP x b) ∧
      (∃ y x b, IsIpMULiteralFeasible 1 0 u C1 y x b ∧
        ipmuObjective ω C2 FP x b = 0 ∧ ipmuObjective ω C2 FP x b < 5) := by
  let c1 : Arc (Fin 2) → ℝ := fun _ ↦ 1
  let c2 : Arc (Fin 2) → ℝ := fun _ ↦ 5
  let u : Arc (Fin 2) → ℝ := c2
  let ω : Fin 2 → ℝ := fun _ ↦ 1
  have hc1 : ∀ a, 0 ≤ c1 a := fun _ ↦ zero_le_one
  let hsc : IsStronglyConnected (Fin 2) := finTwoCycleStronglyConnected
  have hC1_ne : ∀ {i j : Fin 2}, i ≠ j → fastestTime c1 c2 hc1 hsc i j = 1 := fun hij ↦ by
    rw [fastestTime_def, finTwoCycle_fastestPath_ne hc1 hsc hij.symm]
    simp [Quiver.Hom.toPath, c1]
  have hC2_ne : ∀ {i j : Fin 2}, i ≠ j → fastestCost c1 c2 hc1 hsc i j = 5 := fun hij ↦ by
    rw [fastestCost_def, finTwoCycle_fastestPath_ne hc1 hsc hij.symm]
    simp [Quiver.Hom.toPath, c2]
  refine ⟨c1, c2, u, ω, hc1, hsc, fun _ ↦ zero_lt_one, fun _ ↦ by norm_num,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · intro y x b hfeas
    have hb0 : ∀ a : Arc (Fin 2), b a = 0 := by
      have hsum0 := le_antisymm hfeas.2.2.2.2.1
        (Finset.sum_nonneg fun a _ ↦ hfeas.2.2.2.2.2.2.1 a)
      exact fun a ↦ (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hfeas.2.2.2.2.2.2.1 x).mp
        hsum0 a (Finset.mem_univ a)
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp (card_filter_eq_of_isIpMUMilpFeasible hfeas)
    let k : Fin 2 := if m = 0 then 1 else 0
    have hkm : k ≠ m := by fin_cases m <;> decide
    have hyk0 : y k = 0 := (hfeas.2.2.2.2.2.2.2.2 k).resolve_right
      (mt mem_milpMedians_iff.mpr (by rw [milpMedians_def, hm, Finset.mem_singleton]; exact hkm))
    obtain ⟨j, hjx, hjy⟩ := (existsUnique_assigned_of_isIpMUMilpFeasible hfeas k).exists
    have hjk : j ≠ k := fun hjk_eq ↦ by rw [hjk_eq, hyk0] at hjy; norm_num at hjy
    have hobj_ge : ∀ i s : Fin 2, 0 ≤ (fastestCost c1 c2 hc1 hsc i s -
        ∑ a ∈ fastestArcs c1 c2 hc1 hsc i s, b a) * x i s := fun i s ↦ by
      rw [Finset.sum_eq_zero fun a _ ↦ hb0 a, sub_zero]
      exact mul_nonneg (fastestCost_nonneg hc1 hsc (fun _ ↦ by norm_num) i s)
        (nonneg_of_zero_or_one (hfeas.2.2.2.2.2.2.2.1 i s))
    have hk_term : (5 : ℝ) ≤ (fastestCost c1 c2 hc1 hsc k j -
        ∑ a ∈ fastestArcs c1 c2 hc1 hsc k j, b a) * x k j := by
      rw [Finset.sum_eq_zero fun a _ ↦ hb0 a, sub_zero, hC2_ne hjk.symm, hjx, mul_one]
    have hsum_k : (5 : ℝ) ≤ ω k * ∑ s : Fin 2, (fastestCost c1 c2 hc1 hsc k s -
        ∑ a ∈ fastestArcs c1 c2 hc1 hsc k s, b a) * x k s := by
      simpa [ω] using
        hk_term.trans (Finset.single_le_sum (fun s _ ↦ hobj_ge k s) (Finset.mem_univ j))
    rw [ipmuObjective_def]
    exact hsum_k.trans (Finset.single_le_sum (fun i _ ↦ mul_nonneg zero_le_one
      (Finset.sum_nonneg fun s _ ↦ hobj_ge i s)) (Finset.mem_univ k))
  · let y : Fin 2 → ℝ := ![1, 0]
    let x : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    let b : Arc (Fin 2) → ℝ := fun _ ↦ 0
    refine ⟨y, x, b, ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_, fun i j ↦ ?_, ?_, fun a ↦ ?_,
        fun _ ↦ le_rfl, fun i j ↦ ?_, fun j ↦ ?_⟩, ?_, ?_⟩
    · simp only [x, hij, ↓reduceIte]; fin_cases j <;> norm_num [y]
    · fin_cases i <;> simp [x]
    · simp [y]
    · have h01 := hC1_ne (by decide : (0 : Fin 2) ≠ 1)
      have h10 := hC1_ne (by decide : (1 : Fin 2) ≠ 0)
      fin_cases i <;> fin_cases j <;> simp [h01, h10, y, x] <;> norm_num
    · simp [b]
    · simp [b, u, c2]
    · simp only [x]; split_ifs <;> simp
    · fin_cases j <;> simp [y]
    · simp [ipmuObjective_def, ω, x, b]
    · simp [ipmuObjective_def, ω, x, b]

end Counterexample

end Papers.arxiv_2602_16170
