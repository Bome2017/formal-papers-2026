module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Graph Primitives, Community Counters, Mixture Parameters, and Exchangeability

This module provides deterministic graph primitives, community-affiliation counters, component and
cut-connectivity predicates, mixture probability parameters, and vertex-exchangeability identities
for finite unions of random simple graphs on `Fin n`.

## Main declarations

* **Union graph and vertex degrees**: `unionGraph`, `vertDeg`, `minDeg`, `nonIsolatedVerts`,
  `nonIsolatedCount`, `degVerts`, `degCount`, with `_def`, `_comap`, and degree-sum APIs.
* **Community counters and blossoms**: `activeCommCount`, `commonActiveCommCount`,
  `minDegActiveCommCount`, `NCount`, `NPrimeCount`, `NStarCount`, `HasCommonPairGeThree`,
  `IsBlossom`, `blossom_of_NPrimeCount_eq_zero`, `vertDeg_unionGraph_eq_of_isBlossom`.
* **Components and vertex cuts**: `IsComponentSet`, `compCountOfSize`, `HasMidComponent`,
  `NoCutIsolated`, `HasCutMidComponent`, `not_connected_iff_hasMidComponent_one`,
  `hasMidComponent_one_iff`, `not_isVertexConnected_iff_of_noCutIsolated`,
  `noCutIsolated_of_le_minDeg`, `le_minDeg_unionGraph_of_connected`.
* **Mixture parameters and measurability**: `measurable_of_simpleGraph`, `mixtureMeasure`,
  `alphaVal`, `kappaVal`, `kappaDegVal`, `lambdaVal`, `kappaVal_ge_two_mul_alphaVal`,
  `kappaDegVal_le_kappaVal`.
* **Exchangeability symmetry identities**: `probReal_vertDeg_eq_integral_degCount`,
  `probReal_vertDeg_pos_eq_integral_nonIsolatedCount`, `probReal_vertDeg_eq_zero`,
  `probReal_subset_nonIsolatedVerts_eq`, `probReal_two_vertDeg_eq_zero`,
  `probReal_two_vertDeg_eq`, `probReal_vertDeg_eq_and_zero`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Finset

namespace Papers.arxiv_2602_02166

/-! ### 1. Deterministic SimpleGraph and Union Graph Primitives -/

section UnionAndDegrees

/-- The union graph `G_{[n, m]} = \bigsqcup_{i=1}^m G_i` on `Fin n`. -/
def unionGraph {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  ⨆ i, G i

/-- Definitional unfolding of `unionGraph`. -/
theorem unionGraph_def {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    unionGraph G = ⨆ i, G i := (rfl)

/-- Adjacency characterization for `unionGraph`. -/
@[simp]
theorem unionGraph_adj {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (u v : Fin n) :
    (unionGraph G).Adj u v ↔ ∃ i, (G i).Adj u v := by
  rw [unionGraph_def, SimpleGraph.iSup_adj]

/-- Each contributing graph is a subgraph of `unionGraph G`. -/
theorem le_unionGraph {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (i : Fin m) :
    G i ≤ unionGraph G := by
  rw [unionGraph_def]; exact le_iSup G i

/-- Reindexing along an embedding `f : Fin m' ↪ Fin m` yields a subgraph of `unionGraph G`. -/
theorem unionGraph_comp_emb_le {n m m' : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (f : Fin m' ↪ Fin m) :
    unionGraph (G ∘ f) ≤ unionGraph G := by
  rw [unionGraph_def]; exact iSup_le fun i ↦ le_unionGraph G (f i)

/-- The degree of vertex `v` in `H`, defined without `[DecidableRel H.Adj]` via `Set.ncard`. -/
noncomputable def vertDeg {V : Type*} (H : SimpleGraph V) (v : V) : ℕ :=
  (H.neighborSet v).ncard

/-- Definitional unfolding of `vertDeg`. -/
theorem vertDeg_def {V : Type*} (H : SimpleGraph V) (v : V) :
    vertDeg H v = (H.neighborSet v).ncard := (rfl)

/-- When adjacency is decidable, `vertDeg H v` equals `H.degree v`. -/
theorem vertDeg_eq_degree {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) : vertDeg H v = H.degree v := by
  rw [vertDeg_def, SimpleGraph.ncard_neighborSet]

/-- A vertex has positive `vertDeg` iff it has a neighbor. -/
theorem vertDeg_pos_iff {V : Type*} [Finite V] {H : SimpleGraph V} {v : V} :
    0 < vertDeg H v ↔ ∃ w, H.Adj v w := by
  rw [vertDeg_def, Set.ncard_pos (Set.toFinite _)]; rfl

/-- A vertex has `vertDeg` zero iff it is isolated. -/
theorem vertDeg_eq_zero_iff {V : Type*} [Finite V] {H : SimpleGraph V} {v : V} :
    vertDeg H v = 0 ↔ ∀ w, ¬ H.Adj v w := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, vertDeg_pos_iff]; push Not; rfl

/-- On a finite vertex type, `vertDeg H v < Fintype.card V`. -/
theorem vertDeg_lt_card {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V) :
    vertDeg H v < Fintype.card V := by
  classical
  rw [vertDeg_eq_degree]
  exact H.degree_lt_card_verts v

/-- On a finite vertex type, `vertDeg H v ≤ Fintype.card V - 1`. -/
theorem vertDeg_le_card_sub_one {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V) :
    vertDeg H v ≤ Fintype.card V - 1 :=
  Nat.le_sub_one_of_lt (vertDeg_lt_card H v)

/-- Relabeling by a permutation shifts `vertDeg` accordingly. -/
@[simp]
theorem vertDeg_comap {V : Type*} (H : SimpleGraph V) (π : Equiv.Perm V) (v : V) :
    vertDeg (H.comap π) v = vertDeg H (π v) := by
  rw [vertDeg_def, vertDeg_def]
  have himg : (π : V → V) '' (H.comap π).neighborSet v = H.neighborSet (π v) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj]
    exact ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ hu, fun hw ↦ ⟨π.symm w, by simpa using hw, by simp⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ π.injective]

/-- Vertex degree is monotone with respect to subgraph inclusion. -/
theorem vertDeg_mono {V : Type*} [Finite V] {H K : SimpleGraph V} (hHK : H ≤ K) (v : V) :
    vertDeg H v ≤ vertDeg K v := by
  rw [vertDeg_def, vertDeg_def]; exact Set.ncard_le_ncard (fun _ hw ↦ hHK hw) (Set.toFinite _)

/-- Minimum degree of `H` over `V` (and `0` if `V` is empty), without `[DecidableRel H.Adj]`. -/
noncomputable def minDeg {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  WithTop.untopD 0 (Finset.univ.image fun v ↦ vertDeg H v).min

/-- Definitional unfolding of `minDeg`. -/
theorem minDeg_def {V : Type*} [Fintype V] (H : SimpleGraph V) :
    minDeg H = WithTop.untopD 0 (Finset.univ.image fun v ↦ vertDeg H v).min := (rfl)

/-- When adjacency is decidable, `minDeg H = H.minDegree`. -/
theorem minDeg_eq_minDegree {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    minDeg H = H.minDegree := by
  simp only [minDeg_def, SimpleGraph.minDegree, vertDeg_eq_degree]

/-- `minDeg H` is at most the degree of every vertex. -/
theorem minDeg_le_vertDeg {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V) :
    minDeg H ≤ vertDeg H v := by
  classical
  rw [minDeg_eq_minDegree, vertDeg_eq_degree]
  exact H.minDegree_le_degree v

/-- On a nonempty finite graph, `k ≤ minDeg H ↔ ∀ v, k ≤ vertDeg H v`. -/
theorem le_minDeg_iff {V : Type*} [Fintype V] [Nonempty V] {H : SimpleGraph V} {k : ℕ} :
    k ≤ minDeg H ↔ ∀ v, k ≤ vertDeg H v := by
  classical
  rw [minDeg_eq_minDegree]
  simp_rw [vertDeg_eq_degree]
  exact ⟨fun hk v ↦ hk.trans (H.minDegree_le_degree v), H.le_minDegree_of_forall_le_degree k⟩

/-- On a nonempty finite graph, there exists a vertex attaining `minDeg H`. -/
theorem exists_vertDeg_eq_minDeg {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V) :
    ∃ v, vertDeg H v = minDeg H := by
  classical
  obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
  exact ⟨v, by rw [vertDeg_eq_degree, minDeg_eq_minDegree, hv]⟩

/-- Relabeling by a permutation preserves `minDeg`. -/
@[simp]
theorem minDeg_comap {V : Type*} [Fintype V] (H : SimpleGraph V) (π : Equiv.Perm V) :
    minDeg (H.comap π) = minDeg H := by
  rcases isEmpty_or_nonempty V with hV | hV
  · classical
    rw [minDeg_eq_minDegree, minDeg_eq_minDegree]
    simp
  · refine le_antisymm ?_ ?_
    · rw [le_minDeg_iff]; intro v
      simpa [vertDeg_comap] using minDeg_le_vertDeg (H.comap π) (π.symm v)
    · rw [le_minDeg_iff]; intro v
      rw [vertDeg_comap]; exact minDeg_le_vertDeg H (π v)

/-- Minimum degree is monotone with respect to subgraph inclusion. -/
theorem minDeg_mono {V : Type*} [Fintype V] {H K : SimpleGraph V} (hHK : H ≤ K) :
    minDeg H ≤ minDeg K := by
  classical
  rw [minDeg_eq_minDegree, minDeg_eq_minDegree]
  exact SimpleGraph.minDegree_le_minDegree hHK

/-- The finset of non-isolated vertices of `H`. -/
noncomputable def nonIsolatedVerts {V : Type*} [Fintype V] (H : SimpleGraph V) : Finset V :=
  Finset.univ.filter fun v ↦ 0 < vertDeg H v

/-- Definitional unfolding of `nonIsolatedVerts`. -/
theorem nonIsolatedVerts_def {V : Type*} [Fintype V] (H : SimpleGraph V) :
    nonIsolatedVerts H = Finset.univ.filter fun v ↦ 0 < vertDeg H v := (rfl)

/-- Membership characterization for `nonIsolatedVerts`. -/
@[simp]
theorem mem_nonIsolatedVerts {V : Type*} [Fintype V] {H : SimpleGraph V} {v : V} :
    v ∈ nonIsolatedVerts H ↔ 0 < vertDeg H v := by
  simp [nonIsolatedVerts_def]

/-- Relabeling by a permutation maps `nonIsolatedVerts H` via `π.symm`. -/
theorem nonIsolatedVerts_comap {V : Type*} [Fintype V] (H : SimpleGraph V) (π : Equiv.Perm V) :
    nonIsolatedVerts (H.comap π) = (nonIsolatedVerts H).map π.symm.toEmbedding := by
  ext v
  simp only [mem_nonIsolatedVerts, vertDeg_comap, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hv ↦ ⟨π v, hv, π.symm_apply_apply v⟩,
    fun ⟨w, hw, hvw⟩ ↦ by subst hvw; simpa using hw⟩

/-- The number `X(H)` of non-isolated vertices of `H`. -/
noncomputable def nonIsolatedCount {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  (nonIsolatedVerts H).card

/-- Definitional unfolding of `nonIsolatedCount`. -/
theorem nonIsolatedCount_def {V : Type*} [Fintype V] (H : SimpleGraph V) :
    nonIsolatedCount H = (nonIsolatedVerts H).card := (rfl)

/-- Relabeling by a permutation preserves `nonIsolatedCount`. -/
@[simp]
theorem nonIsolatedCount_comap {V : Type*} [Fintype V] (H : SimpleGraph V) (π : Equiv.Perm V) :
    nonIsolatedCount (H.comap π) = nonIsolatedCount H := by
  rw [nonIsolatedCount_def, nonIsolatedVerts_comap, Finset.card_map, ← nonIsolatedCount_def]

/-- `nonIsolatedCount H ≤ Fintype.card V`. -/
theorem nonIsolatedCount_le_card {V : Type*} [Fintype V] (H : SimpleGraph V) :
    nonIsolatedCount H ≤ Fintype.card V := by
  rw [nonIsolatedCount_def]; exact (nonIsolatedVerts H).card_le_univ

/-- No simple graph has exactly one non-isolated vertex. -/
theorem nonIsolatedCount_ne_one {V : Type*} [Fintype V] (H : SimpleGraph V) :
    nonIsolatedCount H ≠ 1 := by
  intro h1; rw [nonIsolatedCount_def] at h1
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
  have hv_mem : v ∈ nonIsolatedVerts H := by rw [hv]; exact Finset.mem_singleton_self v
  obtain ⟨w, hvw⟩ := vertDeg_pos_iff.mp (mem_nonIsolatedVerts.mp hv_mem)
  have hw_mem : w ∈ nonIsolatedVerts H :=
    mem_nonIsolatedVerts.mpr (vertDeg_pos_iff.mpr ⟨v, hvw.symm⟩)
  rw [hv, Finset.mem_singleton] at hw_mem
  exact H.ne_of_adj hvw hw_mem.symm

/-- Every graph with at least one non-isolated vertex has at least two non-isolated vertices. -/
theorem two_le_nonIsolatedCount_of_pos {V : Type*} [Fintype V] {H : SimpleGraph V}
    (h : 0 < nonIsolatedCount H) : 2 ≤ nonIsolatedCount H := by
  have := nonIsolatedCount_ne_one H; omega

/-- `nonIsolatedCount H` is positive iff `H` has an edge. -/
theorem nonIsolatedCount_pos_iff {V : Type*} [Fintype V] {H : SimpleGraph V} :
    0 < nonIsolatedCount H ↔ ∃ u v, H.Adj u v := by
  simp only [nonIsolatedCount_def, Finset.card_pos, Finset.Nonempty, mem_nonIsolatedVerts,
    vertDeg_pos_iff]

/-- The finset of vertices of `H` having degree `t`. -/
noncomputable def degVerts {V : Type*} [Fintype V] (H : SimpleGraph V) (t : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ vertDeg H v = t

/-- Definitional unfolding of `degVerts`. -/
theorem degVerts_def {V : Type*} [Fintype V] (H : SimpleGraph V) (t : ℕ) :
    degVerts H t = Finset.univ.filter fun v ↦ vertDeg H v = t := (rfl)

/-- Membership characterization for `degVerts`. -/
@[simp]
theorem mem_degVerts {V : Type*} [Fintype V] {H : SimpleGraph V} {t : ℕ} {v : V} :
    v ∈ degVerts H t ↔ vertDeg H v = t := by
  simp [degVerts_def]

/-- Relabeling by a permutation maps `degVerts H t` via `π.symm`. -/
theorem degVerts_comap {V : Type*} [Fintype V] (H : SimpleGraph V) (π : Equiv.Perm V) (t : ℕ) :
    degVerts (H.comap π) t = (degVerts H t).map π.symm.toEmbedding := by
  ext v
  simp only [mem_degVerts, vertDeg_comap, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hv ↦ ⟨π v, hv, π.symm_apply_apply v⟩,
    fun ⟨w, hw, hvw⟩ ↦ by subst hvw; simpa using hw⟩

/-- The number `X(t)` of vertices of `H` having degree `t`. -/
noncomputable def degCount {V : Type*} [Fintype V] (H : SimpleGraph V) (t : ℕ) : ℕ :=
  (degVerts H t).card

/-- Definitional unfolding of `degCount`. -/
theorem degCount_def {V : Type*} [Fintype V] (H : SimpleGraph V) (t : ℕ) :
    degCount H t = (degVerts H t).card := (rfl)

/-- Relabeling by a permutation preserves `degCount`. -/
@[simp]
theorem degCount_comap {V : Type*} [Fintype V] (H : SimpleGraph V) (π : Equiv.Perm V) (t : ℕ) :
    degCount (H.comap π) t = degCount H t := by
  rw [degCount_def, degVerts_comap, Finset.card_map, ← degCount_def]

/-- For `1 ≤ t`, `degCount H t ≤ nonIsolatedCount H`. -/
theorem degCount_le_nonIsolatedCount {V : Type*} [Fintype V] {H : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) : degCount H t ≤ nonIsolatedCount H := by
  rw [degCount_def, nonIsolatedCount_def]
  refine Finset.card_le_card fun v hv ↦ ?_
  rw [mem_degVerts] at hv; rw [mem_nonIsolatedVerts]; omega

/-- The number of isolated vertices equals `Fintype.card V - nonIsolatedCount H`. -/
theorem degCount_zero_eq_card_sub_nonIsolatedCount {V : Type*} [Fintype V] (H : SimpleGraph V) :
    degCount H 0 = Fintype.card V - nonIsolatedCount H := by
  classical
  have hcomp : degVerts H 0 = Finset.univ \ nonIsolatedVerts H := by
    ext v; simp only [mem_degVerts, Finset.mem_sdiff, Finset.mem_univ, mem_nonIsolatedVerts,
      true_and]; omega
  rw [degCount_def, hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    nonIsolatedCount_def]

/-- Partitioning non-isolated vertices by degree gives
`∑ t ∈ Icc 1 (Fintype.card V), degCount H t = nonIsolatedCount H`. -/
theorem sum_degCount_eq_nonIsolatedCount {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∑ t ∈ Finset.Icc 1 (Fintype.card V), degCount H t = nonIsolatedCount H := by
  classical
  have hmaps : ∀ v ∈ nonIsolatedVerts H, vertDeg H v ∈ Finset.Icc 1 (Fintype.card V) :=
    fun v hv ↦ Finset.mem_Icc.mpr ⟨mem_nonIsolatedVerts.mp hv, (vertDeg_lt_card H v).le⟩
  rw [nonIsolatedCount_def, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [degCount_def]; congr 1; ext v
  simp only [Finset.mem_filter, mem_nonIsolatedVerts, mem_degVerts]
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  exact ⟨fun hvt ↦ ⟨by omega, hvt⟩, And.right⟩

end UnionAndDegrees

/-! ### 2. Community-Affiliation Counters and Blossom Structure -/

section CommunityCounters

/-- The number `d'(v)` of communities `i : Fin m` in which `v` is non-isolated. -/
noncomputable def activeCommCount {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i) v).card

/-- Definitional unfolding of `activeCommCount`. -/
theorem activeCommCount_def {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (v : Fin n) :
    activeCommCount G v = (Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i) v).card := (rfl)

/-- The number `d'(u, v)` of communities `i : Fin m` in which both `u` and `v` are
non-isolated. -/
noncomputable def commonActiveCommCount {n m : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i) u ∧ 0 < vertDeg (G i) v).card

/-- Definitional unfolding of `commonActiveCommCount`. -/
theorem commonActiveCommCount_def {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (u v : Fin n) :
    commonActiveCommCount G u v =
      (Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i) u ∧ 0 < vertDeg (G i) v).card :=
  (rfl)

/-- Symmetry of `commonActiveCommCount`. -/
theorem commonActiveCommCount_comm {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (u v : Fin n) :
    commonActiveCommCount G u v = commonActiveCommCount G v u := by
  simp only [commonActiveCommCount_def, and_comm]

/-- The number `d'_*(v)` of communities `i : Fin m` in which `v` has degree `a`. -/
noncomputable def minDegActiveCommCount {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (a : ℕ)
    (v : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ vertDeg (G i) v = a).card

/-- Definitional unfolding of `minDegActiveCommCount`. -/
theorem minDegActiveCommCount_def {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (a : ℕ)
    (v : Fin n) :
    minDegActiveCommCount G a v =
      (Finset.univ.filter fun i : Fin m ↦ vertDeg (G i) v = a).card := (rfl)

/-- The count `N_k` of vertices active in `k` communities. -/
noncomputable def NCount {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ activeCommCount G v = k).card

/-- Definitional unfolding of `NCount`. -/
theorem NCount_def {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (k : ℕ) :
    NCount G k = (Finset.univ.filter fun v : Fin n ↦ activeCommCount G v = k).card := (rfl)

/-- The overlap counter `N'_k = ∑_v ∑_{u ≠ v} 1_{d'(v)=k} 1_{d'(u,v) ≥ 2}`. -/
noncomputable def NPrimeCount {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v,
    if activeCommCount G v = k ∧ 2 ≤ commonActiveCommCount G u v then 1 else 0

/-- Definitional unfolding of `NPrimeCount`. -/
theorem NPrimeCount_def {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (k : ℕ) :
    NPrimeCount G k =
      ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v,
        if activeCommCount G v = k ∧ 2 ≤ commonActiveCommCount G u v then 1 else 0 := (rfl)

/-- Characterization of `NPrimeCount G k = 0`. -/
theorem NPrimeCount_eq_zero_iff {n m : ℕ} {G : Fin m → SimpleGraph (Fin n)} {k : ℕ} :
    NPrimeCount G k = 0 ↔
      ∀ v, activeCommCount G v = k → ∀ u, u ≠ v → commonActiveCommCount G u v ≤ 1 := by
  rw [NPrimeCount_def, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, Finset.sum_eq_zero_iff, Finset.mem_erase, ne_eq,
    and_true, ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_le]
  exact ⟨fun h v hv u huv ↦ Nat.lt_succ_iff.mp (h v u huv hv),
    fun h v u huv hv ↦ Nat.lt_succ_iff.mpr (h v hv u huv)⟩

/-- The count `N_{*k}` of vertices with `d'_*(v) = d'(v) = k`. -/
noncomputable def NStarCount {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (a k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦
    minDegActiveCommCount G a v = k ∧ activeCommCount G v = k).card

/-- Definitional unfolding of `NStarCount`. -/
theorem NStarCount_def {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (a k : ℕ) :
    NStarCount G a k =
      (Finset.univ.filter fun v : Fin n ↦
        minDegActiveCommCount G a v = k ∧ activeCommCount G v = k).card := (rfl)

/-- The event `\mathcal{A}` that two distinct vertices share at least `3` active communities. -/
def HasCommonPairGeThree {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ 3 ≤ commonActiveCommCount G u v

/-- Definitional unfolding of `HasCommonPairGeThree`. -/
theorem hasCommonPairGeThree_def {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    HasCommonPairGeThree G = ∃ u v : Fin n, u ≠ v ∧ 3 ≤ commonActiveCommCount G u v := (rfl)

/-- Characterization of `HasCommonPairGeThree`. -/
theorem hasCommonPairGeThree_iff {n m : ℕ} {G : Fin m → SimpleGraph (Fin n)} :
    HasCommonPairGeThree G ↔ ∃ u v : Fin n, u ≠ v ∧ 3 ≤ commonActiveCommCount G u v :=
  (Iff.rfl)

/-- A family of communities `I` forms a blossom centered at `w` when `w` is non-isolated in each
petal and distinct petals intersect only at `{w}`. -/
def IsBlossom {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (w : Fin n)
    (I : Finset (Fin m)) : Prop :=
  (∀ i ∈ I, w ∈ nonIsolatedVerts (G i)) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → nonIsolatedVerts (G i) ∩ nonIsolatedVerts (G j) = {w})

/-- Definitional unfolding of `IsBlossom`. -/
theorem isBlossom_def {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (w : Fin n)
    (I : Finset (Fin m)) :
    IsBlossom G w I =
      ((∀ i ∈ I, w ∈ nonIsolatedVerts (G i)) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          nonIsolatedVerts (G i) ∩ nonIsolatedVerts (G j) = {w})) := (rfl)

/-- Characterization of `IsBlossom`. -/
theorem isBlossom_iff {n m : ℕ} {G : Fin m → SimpleGraph (Fin n)} {w : Fin n}
    {I : Finset (Fin m)} :
    IsBlossom G w I ↔
      (∀ i ∈ I, w ∈ nonIsolatedVerts (G i)) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          nonIsolatedVerts (G i) ∩ nonIsolatedVerts (G j) = {w}) := (Iff.rfl)

/-- For `1 ≤ a`, `minDegActiveCommCount G a v ≤ activeCommCount G v`. -/
theorem minDegActiveCommCount_le_activeCommCount {n m : ℕ} (G : Fin m → SimpleGraph (Fin n))
    {a : ℕ} (ha : 1 ≤ a) (v : Fin n) :
    minDegActiveCommCount G a v ≤ activeCommCount G v := by
  rw [minDegActiveCommCount_def, activeCommCount_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

/-- Always `N_{*k} ≤ N_k`. -/
theorem NStarCount_le_NCount {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) (a k : ℕ) :
    NStarCount G a k ≤ NCount G k := by
  rw [NStarCount_def, NCount_def]
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.2

/-- For `1 ≤ a`, `N_{*0} = N_0`. -/
theorem NStarCount_zero_eq_NCount {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) {a : ℕ}
    (ha : 1 ≤ a) : NStarCount G a 0 = NCount G 0 := by
  rw [NStarCount_def, NCount_def]; congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hv; have := minDegActiveCommCount_le_activeCommCount G ha v; omega

private lemma isBlossom_activeComms_of_NPrimeCount_eq_zero {n m : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} {k : ℕ} (hNp : NPrimeCount G k = 0) {w : Fin n}
    (hw : activeCommCount G w = k) :
    IsBlossom G w (Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i) w) := by
  rw [isBlossom_iff]
  refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact mem_nonIsolatedVerts.mpr hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    ext u; simp only [Finset.mem_inter, mem_nonIsolatedVerts, Finset.mem_singleton]
    refine ⟨fun ⟨hui, huj⟩ ↦ ?_, fun hu ↦ hu ▸ ⟨hi, hj⟩⟩
    by_contra huw
    have hle := NPrimeCount_eq_zero_iff.mp hNp w hw u huw
    have hsub : ({i, j} : Finset (Fin m)) ⊆
        Finset.univ.filter fun r ↦ 0 < vertDeg (G r) u ∧ 0 < vertDeg (G r) w := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hr with rfl | rfl <;> [exact ⟨hui, hi⟩; exact ⟨huj, hj⟩]
    have htwo : 2 ≤ commonActiveCommCount G u w := by
      rw [commonActiveCommCount_def, ← Finset.card_pair hij]; exact Finset.card_le_card hsub
    omega

/-- When `N'_k = 0`, every vertex `w` with `d'(w) = k` is the center of a `k`-blossom. -/
theorem blossom_of_NPrimeCount_eq_zero {n m : ℕ} {G : Fin m → SimpleGraph (Fin n)} {k : ℕ}
    (hNp : NPrimeCount G k = 0) {w : Fin n} (hw : activeCommCount G w = k) :
    ∃ I : Finset (Fin m), I.card = k ∧ IsBlossom G w I :=
  ⟨_, by simpa [activeCommCount_def] using hw, isBlossom_activeComms_of_NPrimeCount_eq_zero hNp hw⟩

private lemma pairwiseDisjoint_neighborFinset_of_isBlossom {n m : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} {w : Fin n} {I : Finset (Fin m)}
    (hB : IsBlossom G w I) [∀ i, DecidableRel (G i).Adj] :
    (I : Set (Fin m)).PairwiseDisjoint fun i ↦ (G i).neighborFinset w := by
  intro i hi j hj hij
  dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro u hui huj
  rw [SimpleGraph.mem_neighborFinset] at hui huj
  have huw : u ≠ w := (G i).ne_of_adj hui.symm
  have hmem : u ∈ nonIsolatedVerts (G i) ∩ nonIsolatedVerts (G j) := Finset.mem_inter.mpr
    ⟨mem_nonIsolatedVerts.mpr (vertDeg_pos_iff.mpr ⟨w, hui.symm⟩),
      mem_nonIsolatedVerts.mpr (vertDeg_pos_iff.mpr ⟨w, huj.symm⟩)⟩
  rw [(isBlossom_iff.mp hB).2 i hi j hj hij, Finset.mem_singleton] at hmem
  exact huw hmem

/-- In a blossom centered at `w`, `∑ i ∈ I, vertDeg (G i) w ≤ vertDeg (unionGraph G) w`. -/
theorem sum_vertDeg_le_vertDeg_unionGraph_of_isBlossom {n m : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} {w : Fin n} {I : Finset (Fin m)} (hB : IsBlossom G w I) :
    ∑ i ∈ I, vertDeg (G i) w ≤ vertDeg (unionGraph G) w := by
  classical
  have hsub : I.biUnion (fun i ↦ (G i).neighborFinset w) ⊆ (unionGraph G).neighborFinset w := by
    intro u hu; rw [Finset.mem_biUnion] at hu; obtain ⟨i, -, hui⟩ := hu
    rw [SimpleGraph.mem_neighborFinset] at hui ⊢; exact le_unionGraph G i hui
  calc ∑ i ∈ I, vertDeg (G i) w
      = ∑ i ∈ I, ((G i).neighborFinset w).card :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [vertDeg_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    _ = (I.biUnion fun i ↦ (G i).neighborFinset w).card :=
          (Finset.card_biUnion (pairwiseDisjoint_neighborFinset_of_isBlossom hB)).symm
    _ ≤ ((unionGraph G).neighborFinset w).card := Finset.card_le_card hsub
    _ = vertDeg (unionGraph G) w := by
          rw [vertDeg_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]

/-- If `I` is a blossom centered at `w` covering active communities at `w`, then
`vertDeg (unionGraph G) w = ∑ i ∈ I, vertDeg (G i) w`. -/
theorem vertDeg_unionGraph_eq_sum_of_isBlossom {n m : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    {w : Fin n} {I : Finset (Fin m)} (hB : IsBlossom G w I)
    (hcov : ∀ i, 0 < vertDeg (G i) w → i ∈ I) :
    vertDeg (unionGraph G) w = ∑ i ∈ I, vertDeg (G i) w := by
  classical
  have hsub : (unionGraph G).neighborFinset w ⊆ I.biUnion (fun i ↦ (G i).neighborFinset w) := by
    intro u hu; rw [SimpleGraph.mem_neighborFinset, unionGraph_adj] at hu; obtain ⟨i, hi⟩ := hu
    exact Finset.mem_biUnion.mpr ⟨i, hcov i (vertDeg_pos_iff.mpr ⟨u, hi⟩),
      (SimpleGraph.mem_neighborFinset (G i) w u).mpr hi⟩
  have hle : vertDeg (unionGraph G) w ≤ ∑ i ∈ I, vertDeg (G i) w := by
    calc vertDeg (unionGraph G) w
        = ((unionGraph G).neighborFinset w).card := by
            rw [vertDeg_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ (I.biUnion fun i ↦ (G i).neighborFinset w).card := Finset.card_le_card hsub
      _ = ∑ i ∈ I, ((G i).neighborFinset w).card :=
            Finset.card_biUnion (pairwiseDisjoint_neighborFinset_of_isBlossom hB)
      _ = ∑ i ∈ I, vertDeg (G i) w :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [vertDeg_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
  exact le_antisymm hle (sum_vertDeg_le_vertDeg_unionGraph_of_isBlossom hB)

/-- If `1 ≤ a`, `activeCommCount G v = k`, `minDegActiveCommCount G a v = k`, and
`NPrimeCount G k = 0`, then `vertDeg (unionGraph G) v = k * a`. -/
theorem vertDeg_unionGraph_eq_of_isBlossom {n m a k : ℕ} (ha : 1 ≤ a)
    {G : Fin m → SimpleGraph (Fin n)} {v : Fin n} (hact : activeCommCount G v = k)
    (hmin : minDegActiveCommCount G a v = k) (hNp : NPrimeCount G k = 0) :
    vertDeg (unionGraph G) v = k * a := by
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < vertDeg (G i) v
  let Ia : Finset (Fin m) := Finset.univ.filter fun i ↦ vertDeg (G i) v = a
  have hsub : Ia ⊆ I := fun i hi ↦ by
    simp only [Ia, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have heq : Ia = I := Finset.eq_of_subset_of_card_le hsub (by
    change activeCommCount G v ≤ minDegActiveCommCount G a v; omega)
  rw [vertDeg_unionGraph_eq_sum_of_isBlossom
    (isBlossom_activeComms_of_NPrimeCount_eq_zero hNp hact) (fun i hi ↦ by simp [hi])]
  have hsum : ∑ i ∈ I, vertDeg (G i) v = ∑ _ ∈ I, a :=
    Finset.sum_congr rfl fun i hi ↦ by rw [← heq] at hi; simpa [Ia] using hi
  rw [hsum, Finset.sum_const, smul_eq_mul, show I.card = k from by
    simpa [activeCommCount_def] using hact]

end CommunityCounters

/-! ### 3. Connected Component Counting and Cut Conditions -/

section ComponentAndCutPredicates

/-- `U : Finset V` is a connected component of `H` when `U` is nonempty, `H.induce U` is
connected, and no edge of `H` leaves `U`. -/
def IsComponentSet {V : Type*} (H : SimpleGraph V) (U : Finset V) : Prop :=
  U.Nonempty ∧ (H.induce (U : Set V)).Connected ∧ ∀ u ∈ U, ∀ v, H.Adj u v → v ∈ U

/-- Definitional unfolding of `IsComponentSet`. -/
theorem isComponentSet_def {V : Type*} (H : SimpleGraph V) (U : Finset V) :
    IsComponentSet H U =
      (U.Nonempty ∧ (H.induce (U : Set V)).Connected ∧ ∀ u ∈ U, ∀ v, H.Adj u v → v ∈ U) := (rfl)

/-- Characterization of `IsComponentSet`. -/
theorem isComponentSet_iff {V : Type*} {H : SimpleGraph V} {U : Finset V} :
    IsComponentSet H U ↔
      U.Nonempty ∧ (H.induce (U : Set V)).Connected ∧ ∀ u ∈ U, ∀ v, H.Adj u v → v ∈ U :=
  (Iff.rfl)

private lemma walk_mem_of_closed {V : Type*} {H : SimpleGraph V} {U : Finset V}
    (hclosed : ∀ u ∈ U, ∀ v, H.Adj u v → v ∈ U) {u v : V} (p : H.Walk u v) (hu : u ∈ U) :
    v ∈ U := by
  induction p with
  | nil => exact hu
  | @cons a b c hab _ ih => exact ih (hclosed a hu b hab)

/-- `IsComponentSet H U` iff `(U : Set V)` is the support of a connected component of `H`. -/
theorem isComponentSet_iff_exists_connectedComponent {V : Type*} {H : SimpleGraph V}
    {U : Finset V} :
    IsComponentSet H U ↔ ∃ C : H.ConnectedComponent, (U : Set V) = C.supp := by
  rw [isComponentSet_iff]
  constructor
  · rintro ⟨⟨u₀, hu₀⟩, hconn, hclosed⟩
    refine ⟨H.connectedComponentMk u₀, ?_⟩
    ext v
    simp only [Finset.mem_coe, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hv
      exact (SimpleGraph.Reachable.map (SimpleGraph.Embedding.induce (U : Set V)).toHom
        (hconn.preconnected ⟨u₀, hu₀⟩ ⟨v, hv⟩)).symm
    · rintro ⟨p⟩; exact walk_mem_of_closed hclosed p.reverse hu₀
  · rintro ⟨C, hCU⟩
    have hconn : (H.induce (U : Set V)).Connected := by
      have hC : (H.induce C.supp).Connected := C.connected_toSimpleGraph; rwa [← hCU] at hC
    refine ⟨?_, hconn, fun u hu v huv ↦ ?_⟩
    · obtain ⟨u, hu⟩ := C.nonempty_supp; rw [← hCU] at hu; exact ⟨u, hu⟩
    · have hu' : u ∈ C.supp := by rw [← hCU]; exact hu
      have hv' := C.mem_supp_of_adj_mem_supp hu' huv; rwa [← hCU] at hv'

/-- The number `\eta_k(H)` of connected components of `H` having `k` vertices. -/
noncomputable def compCountOfSize {V : Type*} (H : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {U : Finset V // U.card = k ∧ IsComponentSet H U}

/-- Definitional unfolding of `compCountOfSize`. -/
theorem compCountOfSize_def {V : Type*} (H : SimpleGraph V) (k : ℕ) :
    compCountOfSize H k =
      Nat.card {U : Finset V // U.card = k ∧ IsComponentSet H U} := (rfl)

/-- `compCountOfSize H k` expressed as a sum over `Finset.univ.powersetCard k`. -/
theorem compCountOfSize_eq_sum_powersetCard {V : Type*} [Fintype V] (H : SimpleGraph V)
    (k : ℕ) [DecidablePred (IsComponentSet H)] :
    compCountOfSize H k =
      ∑ U ∈ (Finset.univ : Finset V).powersetCard k, if IsComponentSet H U then 1 else 0 := by
  rw [compCountOfSize_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun U : Finset V ↦ U.card = k ∧ IsComponentSet H U) =
      ((Finset.univ : Finset V).powersetCard k).filter (IsComponentSet H) := by
    ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
  rw [hfilt, Finset.card_filter]

/-- Real-valued `compCountOfSize H k` as a sum of indicators over `powersetCard k`. -/
theorem compCountOfSize_cast_eq_sum_powersetCard {V : Type*} [Fintype V] (H : SimpleGraph V)
    (k : ℕ) :
    (compCountOfSize H k : ℝ) =
      ∑ U ∈ (Finset.univ : Finset V).powersetCard k,
        ({K : SimpleGraph V | IsComponentSet K U}).indicator (1 : SimpleGraph V → ℝ) H := by
  classical
  rw [compCountOfSize_eq_sum_powersetCard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases hU : IsComponentSet H U <;> simp [hU]

/-- The event `\mathcal{A}_i` that `H` has a component of size `k` with
`i ≤ k ≤ Fintype.card V / 2`. -/
def HasMidComponent {V : Type*} [Fintype V] (H : SimpleGraph V) (i : ℕ) : Prop :=
  ∃ k, i ≤ k ∧ 2 * k ≤ Fintype.card V ∧ 0 < compCountOfSize H k

/-- Definitional unfolding of `HasMidComponent`. -/
theorem hasMidComponent_def {V : Type*} [Fintype V] (H : SimpleGraph V) (i : ℕ) :
    HasMidComponent H i =
      (∃ k, i ≤ k ∧ 2 * k ≤ Fintype.card V ∧ 0 < compCountOfSize H k) := (rfl)

/-- Characterization of `HasMidComponent`. -/
theorem hasMidComponent_iff {V : Type*} [Fintype V] {H : SimpleGraph V} {i : ℕ} :
    HasMidComponent H i ↔ ∃ k, i ≤ k ∧ 2 * k ≤ Fintype.card V ∧ 0 < compCountOfSize H k :=
  (Iff.rfl)

/-- Property `\mathcal{P}_k`: deleting at most `k` vertices leaves no isolated vertex. -/
def NoCutIsolated {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k →
    ∀ v : {x // x ∉ S}, ∃ u : {x // x ∉ S}, (H.induce {x | x ∉ S}).Adj v u

/-- Definitional unfolding of `NoCutIsolated`. -/
theorem noCutIsolated_def {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ) :
    NoCutIsolated H k =
      (∀ S : Finset (Fin n), S.card ≤ k →
        ∀ v : {x // x ∉ S}, ∃ u : {x // x ∉ S}, (H.induce {x | x ∉ S}).Adj v u) := (rfl)

/-- Characterization of `NoCutIsolated`. -/
theorem noCutIsolated_iff {n : ℕ} {H : SimpleGraph (Fin n)} {k : ℕ} :
    NoCutIsolated H k ↔
      ∀ S : Finset (Fin n), S.card ≤ k →
        ∀ v : {x // x ∉ S}, ∃ u : {x // x ∉ S}, (H.induce {x | x ∉ S}).Adj v u := (Iff.rfl)

/-- Property `\mathcal{B}_k`: some cut `S` of size `≤ k` leaves a component of size
`2 ≤ r ≤ (n - |S|) / 2`. -/
def HasCutMidComponent {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧
    ∃ r, 2 ≤ r ∧ 2 * r ≤ n - S.card ∧ 0 < compCountOfSize (H.induce {x | x ∉ S}) r

/-- Definitional unfolding of `HasCutMidComponent`. -/
theorem hasCutMidComponent_def {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ) :
    HasCutMidComponent H k =
      (∃ S : Finset (Fin n), S.card ≤ k ∧
        ∃ r, 2 ≤ r ∧ 2 * r ≤ n - S.card ∧ 0 < compCountOfSize (H.induce {x | x ∉ S}) r) := (rfl)

/-- Characterization of `HasCutMidComponent`. -/
theorem hasCutMidComponent_iff {n : ℕ} {H : SimpleGraph (Fin n)} {k : ℕ} :
    HasCutMidComponent H k ↔
      ∃ S : Finset (Fin n), S.card ≤ k ∧
        ∃ r, 2 ≤ r ∧ 2 * r ≤ n - S.card ∧ 0 < compCountOfSize (H.induce {x | x ∉ S}) r :=
  (Iff.rfl)

private lemma compCountOfSize_pos_iff {V : Type*} [Finite V] {H : SimpleGraph V} {k : ℕ} :
    0 < compCountOfSize H k ↔ ∃ U : Finset V, U.card = k ∧ IsComponentSet H U := by
  rw [compCountOfSize_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨U, hU⟩, _⟩ ↦ ⟨U, hU⟩, fun ⟨U, hU⟩ ↦ ⟨⟨U, hU⟩, inferInstance⟩⟩

/-- On at least two vertices, `¬ H.Connected ↔ HasMidComponent H 1`. -/
theorem not_connected_iff_hasMidComponent_one {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) : ¬ H.Connected ↔ HasMidComponent H 1 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [hasMidComponent_iff]
  constructor
  · intro hdisc
    have hnotpre : ¬ H.Preconnected := fun hpre ↦ hdisc { preconnected := hpre, nonempty := hne }
    simp only [SimpleGraph.Preconnected, not_forall] at hnotpre
    obtain ⟨u, v, huv⟩ := hnotpre
    let C₁ := H.connectedComponentMk u
    let C₂ := H.connectedComponentMk v
    have hCne : C₁ ≠ C₂ := fun heq ↦ huv (SimpleGraph.ConnectedComponent.eq.mp heq)
    let U₁ := C₁.supp.toFinset
    let U₂ := C₂.supp.toFinset
    have hdisj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hCne
      (SimpleGraph.ConnectedComponent.eq_of_common_vertex
        (Set.mem_toFinset.mp hx₁) (Set.mem_toFinset.mp hx₂))
    have hsum : U₁.card + U₂.card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact (U₁ ∪ U₂).card_le_univ
    have hC₁ : IsComponentSet H U₁ :=
      isComponentSet_iff_exists_connectedComponent.mpr ⟨C₁, by simp [U₁]⟩
    have hC₂ : IsComponentSet H U₂ :=
      isComponentSet_iff_exists_connectedComponent.mpr ⟨C₂, by simp [U₂]⟩
    rcases le_total U₁.card U₂.card with hle | hle
    · exact ⟨U₁.card, Nat.succ_le_of_lt (isComponentSet_iff.mp hC₁).1.card_pos, by omega,
        compCountOfSize_pos_iff.mpr ⟨U₁, rfl, hC₁⟩⟩
    · exact ⟨U₂.card, Nat.succ_le_of_lt (isComponentSet_iff.mp hC₂).1.card_pos, by omega,
        compCountOfSize_pos_iff.mpr ⟨U₂, rfl, hC₂⟩⟩
  · rintro ⟨k, hk1, hk2, hkpos⟩ hconn
    obtain ⟨U, hUk, hUcomp⟩ := compCountOfSize_pos_iff.mp hkpos
    obtain ⟨v, -, hvU⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := U) (t := Finset.univ) (by simpa using (by omega : U.card < Fintype.card V))
    obtain ⟨u, huU⟩ := (isComponentSet_iff.mp hUcomp).1
    obtain ⟨p⟩ := hconn.preconnected u v
    exact hvU (walk_mem_of_closed (isComponentSet_iff.mp hUcomp).2.2 p huU)

/-- On at least two vertices,
`HasMidComponent H 1 ↔ HasMidComponent H 2 ∨ 0 < compCountOfSize H 1`. -/
theorem hasMidComponent_one_iff {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) :
    HasMidComponent H 1 ↔ HasMidComponent H 2 ∨ 0 < compCountOfSize H 1 := by
  simp only [hasMidComponent_iff]
  constructor
  · rintro ⟨k, hk1, hk2, hkpos⟩
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hkgt
    · exact Or.inr hkpos
    · exact Or.inl ⟨k, hkgt, hk2, hkpos⟩
  · rintro (⟨k, hk2, hkcard, hkpos⟩ | h1)
    · exact ⟨k, by omega, hkcard, hkpos⟩
    · exact ⟨1, le_rfl, hcard, h1⟩

/-- `NoCutIsolated H k` iff no deletion of size `≤ k` yields a singleton component. -/
theorem noCutIsolated_iff_compCountOfSize_one_eq_zero {n : ℕ} {H : SimpleGraph (Fin n)}
    {k : ℕ} :
    NoCutIsolated H k ↔
      ∀ S : Finset (Fin n), S.card ≤ k → compCountOfSize (H.induce {x | x ∉ S}) 1 = 0 := by
  rw [noCutIsolated_iff]
  constructor
  · intro hno S hS; by_contra hpos
    obtain ⟨U, hU1, hUcomp⟩ := compCountOfSize_pos_iff.mp (Nat.pos_of_ne_zero hpos)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hU1
    obtain ⟨u, hu⟩ := hno S hS v
    have huU : u ∈ U := (isComponentSet_iff.mp hUcomp).2.2 v
      (by rw [hv]; exact Finset.mem_singleton_self v) u hu
    rw [hv, Finset.mem_singleton] at huU
    exact (H.induce {x | x ∉ S}).ne_of_adj hu huU.symm
  · intro hzero S hS v; by_contra! hiso
    have hcomp : IsComponentSet (H.induce {x | x ∉ S}) ({v} : Finset {x // x ∉ S}) := by
      rw [isComponentSet_iff]
      refine ⟨Finset.singleton_nonempty v,
        { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, nonempty := ⟨⟨v, by simp⟩⟩ }, ?_⟩
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy; subst hx hy
        exact SimpleGraph.Reachable.refl _
      · intro u hu w huw; simp only [Finset.mem_singleton] at hu; subst hu
        exact (hiso w huw).elim
    have hpos : 0 < compCountOfSize (H.induce {x | x ∉ S}) 1 :=
      compCountOfSize_pos_iff.mpr ⟨{v}, Finset.card_singleton v, hcomp⟩
    exact (Nat.ne_of_gt hpos) (hzero S hS)

/-- Under `NoCutIsolated H k` and `k + 2 ≤ n`,
`¬ H.IsVertexConnected (k + 1) ↔ HasCutMidComponent H k`. -/
theorem not_isVertexConnected_iff_of_noCutIsolated {n k : ℕ} {H : SimpleGraph (Fin n)}
    (hno : NoCutIsolated H k) (hn : k + 2 ≤ n) :
    ¬ H.IsVertexConnected (k + 1) ↔ HasCutMidComponent H k := by
  classical
  have hcard : ((k : ℕ∞) + 1) + 1 ≤ ENat.card (Fin n) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; exact_mod_cast hn
  have hconn_iff : H.IsVertexConnected (k + 1) ↔
      ∀ S : Finset (Fin n), S.card ≤ k → (H.induce {x | x ∉ S}).Connected := by
    rw [SimpleGraph.isVertexConnected_iff, and_iff_right hcard]
    constructor
    · intro h S hS
      have hSc : (S : Set (Fin n)).encard < (k : ℕ∞) + 1 := by
        rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast Nat.lt_succ_of_le hS
      have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact { preconnected := h hSc, nonempty := ⟨⟨x₀, hx₀⟩⟩ }
    · intro h s hs
      let S : Finset (Fin n) := (Set.toFinite s).toFinset
      have hScard : S.card ≤ k := by
        have hSc : (S : Set (Fin n)).encard = s.encard := by simp [S]
        rw [← hSc, Set.encard_coe_eq_coe_finsetCard] at hs
        exact Nat.lt_succ_iff.mp (by exact_mod_cast hs)
      have heq : (sᶜ : Set (Fin n)) = {x : Fin n | x ∉ S} := by ext x; simp [S]
      rw [heq]; exact (h S hScard).preconnected
  rw [hconn_iff, not_forall]; refine exists_congr fun S ↦ ?_
  rw [not_imp]; refine and_congr_right fun hS ↦ ?_
  have hc : 2 ≤ Fintype.card {x : Fin n // x ∉ S} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]; omega
  rw [not_connected_iff_hasMidComponent_one hc, hasMidComponent_one_iff hc]
  have hzero := noCutIsolated_iff_compCountOfSize_one_eq_zero.mp hno S hS
  simp only [hzero, lt_self_iff_false, or_false, hasMidComponent_iff, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe]

/-- When `H.Connected` and `HasCutMidComponent H k`, any witness cut set `S` is nonempty. -/
theorem exists_nonempty_cut_of_hasCutMidComponent {n k : ℕ} {H : SimpleGraph (Fin n)}
    (hconn : H.Connected) (hB : HasCutMidComponent H k) :
    ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ k ∧
      ∃ r, 2 ≤ r ∧ 2 * r ≤ n - S.card ∧ 0 < compCountOfSize (H.induce {x | x ∉ S}) r := by
  obtain ⟨S, hSk, r, hr2, hrn, hrpos⟩ := hasCutMidComponent_iff.mp hB
  refine ⟨S, ?_, hSk, r, hr2, hrn, hrpos⟩
  by_contra h0; have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega); subst hSe
  have hcard : 2 ≤ Fintype.card {x : Fin n // x ∉ (∅ : Finset (Fin n))} := by
    simp only [Finset.notMem_empty, not_false_eq_true, Fintype.card_subtype_true, Fintype.card_fin]
    simp only [Finset.card_empty, Nat.sub_zero] at hrn; omega
  have hind_conn : (H.induce {x : Fin n | x ∉ (∅ : Finset (Fin n))}).Connected := by
    let e : H.induce {x : Fin n | x ∉ (∅ : Finset (Fin n))} ≃g H :=
      { toFun := Subtype.val, invFun := fun x ↦ ⟨x, by simp⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact e.symm.connected_iff.mp hconn
  exact (not_connected_iff_hasMidComponent_one hcard).mpr
    (hasMidComponent_iff.mpr ⟨r, by omega, by simpa using hrn, hrpos⟩) hind_conn

/-- If `k + 1 ≤ minDeg H`, then `NoCutIsolated H k`. -/
theorem noCutIsolated_of_le_minDeg {n k : ℕ} {H : SimpleGraph (Fin n)} (h : k + 1 ≤ minDeg H) :
    NoCutIsolated H k := by
  rw [noCutIsolated_iff]; intro S hS v
  have hv_deg : S.card + 1 ≤ (H.neighborSet v.1).ncard :=
    (Nat.add_le_add_right hS 1).trans (h.trans (minDeg_le_vertDeg H v.1))
  have hnot_sub : ¬ H.neighborSet v.1 ⊆ (S : Set (Fin n)) := fun hsub ↦ by
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hle; omega
  obtain ⟨u, huN, huS⟩ := Set.not_subset.mp hnot_sub
  exact ⟨⟨u, huS⟩, huN⟩

/-- If `2 ≤ n`, `unionGraph G` is connected, and every non-isolated vertex in every community has
degree `≥ a`, then `a ≤ minDeg (unionGraph G)`. -/
theorem le_minDeg_unionGraph_of_connected {n m a : ℕ} (hn : 2 ≤ n)
    {G : Fin m → SimpleGraph (Fin n)} (hconn : (unionGraph G).Connected)
    (hmin : ∀ i v, 0 < vertDeg (G i) v → a ≤ vertDeg (G i) v) :
    a ≤ minDeg (unionGraph G) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [le_minDeg_iff]; intro v
  obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card
    (by simp only [Fintype.card_fin]; omega : 1 < Fintype.card (Fin n)) v
  obtain ⟨p⟩ := hconn.preconnected v w
  have hadj : ∃ u, (unionGraph G).Adj v u := by
    cases p with
    | nil => exact (hvw rfl).elim
    | @cons _ u _ hvu _ => exact ⟨u, hvu⟩
  obtain ⟨u, hvu⟩ := hadj
  obtain ⟨i, hi⟩ := (unionGraph_adj G v u).mp hvu
  exact (hmin i v (vertDeg_pos_iff.mpr ⟨u, hi⟩)).trans (vertDeg_mono (le_unionGraph G i) v)

end ComponentAndCutPredicates

/-! ### 4. Probabilistic Setup, Mixture Parameters, and Measurability -/

section MixtureParameters

/-- On `SimpleGraph (Fin n)`, every function `f : SimpleGraph (Fin n) → α` is measurable. -/
theorem measurable_of_simpleGraph {n : ℕ} {α : Type*} [MeasurableSpace α]
    (f : SimpleGraph (Fin n) → α) : Measurable f :=
  (measurable_from_top : @Measurable (SimpleGraph (Fin n)) α ⊤ _ f).mono
    (SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)).ge le_rfl

/-- Composition with a measurable `G : Ω → SimpleGraph (Fin n)` is measurable. -/
theorem measurable_comp_simpleGraph {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {G : Ω → SimpleGraph (Fin n)} (hG : Measurable G) (f : SimpleGraph (Fin n) → α) :
    Measurable fun ω ↦ f (G ω) :=
  (measurable_of_simpleGraph f).comp hG

/-- The union graph of a family of measurable random graphs is measurable. -/
theorem measurable_unionGraph {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, Measurable (G i)) :
    Measurable fun ω ↦ unionGraph fun i ↦ G i ω := by
  rw [SimpleGraph.measurable_iff_adj]; intro u v; simp only [unionGraph_adj]
  exact Measurable.exists fun i ↦ SimpleGraph.measurable_iff_adj.mp (hG i) u v

/-- Any real-valued functional of an a.e.-measurable finite random graph on a finite measure
space is integrable. -/
theorem integrable_of_aemeasurable_simpleGraph {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Ω → SimpleGraph (Fin n)} (hG : AEMeasurable G P)
    (f : SimpleGraph (Fin n) → ℝ) : Integrable (fun ω ↦ f (G ω)) P := by
  classical
  have hsm : AEStronglyMeasurable (fun ω ↦ f (G ω)) P :=
    ((measurable_of_simpleGraph f).aemeasurable.comp_aemeasurable hG).aestronglyMeasurable
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun H : SimpleGraph (Fin n) ↦ ‖f H‖
  exact Integrable.of_bound hsm C (Filter.Eventually.of_forall fun ω ↦
    Finset.le_sup' (fun H : SimpleGraph (Fin n) ↦ ‖f H‖) (Finset.mem_univ (G ω)))

/-- Any real-valued functional of a measurable finite random graph on a finite measure space is
integrable. -/
theorem integrable_of_simpleGraph {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : Ω → SimpleGraph (Fin n)} (hG : Measurable G)
    (f : SimpleGraph (Fin n) → ℝ) : Integrable (fun ω ↦ f (G ω)) P :=
  integrable_of_aemeasurable_simpleGraph hG.aemeasurable f

/-- The product measure `(Measure.uniformOfFinset Finset.univ).prod P` on `Fin m × Ω`. -/
noncomputable def mixtureMeasure (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    Measure (Fin m × Ω) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod P

/-- Definitional unfolding of `mixtureMeasure`. -/
theorem mixtureMeasure_def (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    mixtureMeasure m P = (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod P := (rfl)

private lemma uniformOfFinset_univ_measure_univ (m : ℕ) [NeZero m] :
    Measure.uniformOfFinset (Finset.univ : Finset (Fin m)) Set.univ = 1 := by
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)

private instance instIsFiniteMeasureUniformFin (m : ℕ) :
    IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨by rw [Measure.uniformOfFinset_apply]; simp⟩
  · let _ : NeZero m := ⟨hm.ne'⟩
    exact ⟨by rw [uniformOfFinset_univ_measure_univ]; exact ENNReal.one_lt_top⟩

/-- When `m ≠ 0` and `P` is a probability measure, `mixtureMeasure m P` is a probability
measure. -/
instance instIsProbabilityMeasureMixtureMeasure (m : ℕ) [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (mixtureMeasure m P) := by
  let _ : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))) :=
    ⟨uniformOfFinset_univ_measure_univ m⟩
  rw [mixtureMeasure_def]; infer_instance

/-- For all `m : ℕ` and finite `P`, `mixtureMeasure m P` is a finite measure. -/
instance instIsFiniteMeasureMixtureMeasure (m : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] :
    IsFiniteMeasure (mixtureMeasure m P) := by
  rw [mixtureMeasure_def]; infer_instance

private lemma integral_uniformOfFinset_fin (m : ℕ) (g : Fin m → ℝ) :
    ∫ i : Fin m, g i ∂Measure.uniformOfFinset (Finset.univ : Finset (Fin m)) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, g i := by
  rw [Measure.uniformOfFinset, integral_finsetSum_measure (fun i _ ↦ ?_)]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.mul_sum]
  · exact (integrable_dirac eNorm_lt_top).smul_measure
      (ENNReal.inv_ne_top.mpr (by simp [i.pos.ne']))

private lemma aemeasurable_prod_of_fin {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P] {f : Fin m → Ω → α}
    (hf : ∀ i, AEMeasurable (f i) P) :
    AEMeasurable (fun p : Fin m × Ω ↦ f p.1 p.2) (mixtureMeasure m P) := by
  let g : Fin m → Ω → α := fun i ↦ (hf i).mk (f i)
  have hg_meas : Measurable (fun p : Fin m × Ω ↦ g p.1 p.2) := by
    intro s hs
    have hpre : (fun p : Fin m × Ω ↦ g p.1 p.2) ⁻¹' s =
        ⋃ i : Fin m, ({i} : Set (Fin m)) ×ˢ (g i ⁻¹' s) := by ext ⟨i, ω⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦
      (MeasurableSet.singleton i).prod ((hf i).measurable_mk hs)
  refine ⟨fun p ↦ g p.1 p.2, hg_meas, ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {p : Fin m × Ω | ¬ f p.1 p.2 = g p.1 p.2} ⊆
      ⋃ i : Fin m, ({i} : Set (Fin m)) ×ˢ {ω | ¬ f i ω = g i ω} := fun ⟨i, ω⟩ hne ↦
    Set.mem_iUnion.mpr ⟨i, Set.mem_singleton i, hne⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [mixtureMeasure_def, Measure.prod_prod]
  have hi_null : P {ω | ¬ f i ω = g i ω} = 0 := ae_iff.mp (hf i).ae_eq_mk
  simp [hi_null]

/-- Expectation under `mixtureMeasure m P` equals the average of expectations over `Fin m`. -/
theorem integral_mixtureMeasure_eq_average {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Fin m → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) P) :
    ∫ p : Fin m × Ω, f p.1 p.2 ∂mixtureMeasure m P =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, f i ω ∂P := by
  have hint_prod : Integrable (fun p : Fin m × Ω ↦ f p.1 p.2) (mixtureMeasure m P) := by
    rw [mixtureMeasure_def, integrable_prod_iff]
    · exact ⟨Filter.Eventually.of_forall fun i ↦ hf i, Integrable.of_finite⟩
    · exact (aemeasurable_prod_of_fin fun i ↦ (hf i).aemeasurable).aestronglyMeasurable
  rw [mixtureMeasure_def, integral_prod _ hint_prod, integral_uniformOfFinset_fin]

/-- Event probability under `mixtureMeasure m P` equals the average of component probabilities. -/
theorem measureReal_mixtureMeasure_eq_average {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Set (Fin m × Ω)}
    (hA : ∀ i : Fin m, NullMeasurableSet {ω | (i, ω) ∈ A} P) :
    (mixtureMeasure m P).real A = (m : ℝ)⁻¹ * ∑ i : Fin m, P.real {ω | (i, ω) ∈ A} := by
  let f : Fin m → Ω → ℝ := fun i ↦ {ω | (i, ω) ∈ A}.indicator (fun _ ↦ 1)
  have hint : ∀ i, Integrable (f i) P := fun i ↦ (integrable_const (1 : ℝ)).indicator₀ (hA i)
  have hLHS : (mixtureMeasure m P).real A = ∫ p : Fin m × Ω, f p.1 p.2 ∂mixtureMeasure m P := by
    have hA_null : NullMeasurableSet A (mixtureMeasure m P) := by
      have hAe : A = ⋃ i : Fin m, ({i} : Set (Fin m)) ×ˢ {ω | (i, ω) ∈ A} := by
        ext ⟨i, ω⟩; simp
      rw [hAe]
      exact NullMeasurableSet.iUnion fun i ↦
        (MeasurableSet.singleton i).nullMeasurableSet.prod (hA i)
    have hind : (fun p : Fin m × Ω ↦ f p.1 p.2) = A.indicator (fun _ ↦ 1) := by
      ext ⟨i, ω⟩; by_cases hp : (i, ω) ∈ A <;> simp [f, hp]
    rw [hind, integral_indicator₀ hA_null, setIntegral_const, smul_eq_mul, mul_one]
  rw [hLHS, integral_mixtureMeasure_eq_average hint]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator₀ (hA i), setIntegral_const, smul_eq_mul, mul_one]

/-- The mixture edge-presence probability
`\alpha = \frac{1}{m} \sum_{i=1}^m \mathbf{P}\{X_i > 0\}`. -/
noncomputable def alphaVal (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, P.real {ω | 0 < nonIsolatedCount (G i ω)}

/-- Definitional unfolding of `alphaVal`. -/
theorem alphaVal_def (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) :
    alphaVal n m P G = (m : ℝ)⁻¹ * ∑ i : Fin m, P.real {ω | 0 < nonIsolatedCount (G i ω)} :=
  (rfl)

/-- `alphaVal` is nonnegative. -/
theorem alphaVal_nonneg (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) : 0 ≤ alphaVal n m P G := by
  rw [alphaVal_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

/-- On a probability space, `alphaVal ≤ 1`. -/
theorem alphaVal_le_one (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : Fin m → Ω → SimpleGraph (Fin n)) :
    alphaVal n m P G ≤ 1 := by
  rw [alphaVal_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hle : ∑ i : Fin m, P.real {ω | 0 < nonIsolatedCount (G i ω)} ≤ m := by
      calc ∑ i : Fin m, P.real {ω | 0 < nonIsolatedCount (G i ω)}
          ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
        _ = m := by simp
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    calc (m : ℝ)⁻¹ * ∑ i : Fin m, P.real {ω | 0 < nonIsolatedCount (G i ω)}
        ≤ (m : ℝ)⁻¹ * m := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hm_pos.le)
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'

/-- `alphaVal` equals the `mixtureMeasure m P` probability that `0 < nonIsolatedCount (G p.1 p.2)`.
-/
theorem alphaVal_eq_probReal_mixtureMeasure {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    alphaVal n m P G =
      (mixtureMeasure m P).real {p : Fin m × Ω | 0 < nonIsolatedCount (G p.1 p.2)} := by
  rw [alphaVal_def, measureReal_mixtureMeasure_eq_average]
  · rfl
  · intro i
    exact (hG i).nullMeasurableSet_preimage
      (Set.toFinite {H : SimpleGraph (Fin n) | 0 < nonIsolatedCount H}).measurableSet

/-- The mixture expected non-isolated vertex count
`\kappa = \frac{1}{m} \sum_{i=1}^m \mathbf{E}[X_i]`. -/
noncomputable def kappaVal (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P

/-- Definitional unfolding of `kappaVal`. -/
theorem kappaVal_def (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) :
    kappaVal n m P G = (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P :=
  (rfl)

/-- `kappaVal` is nonnegative. -/
theorem kappaVal_nonneg (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) : 0 ≤ kappaVal n m P G := by
  rw [kappaVal_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)

/-- `kappaVal` equals the expectation of `nonIsolatedCount (G p.1 p.2)` under `mixtureMeasure`. -/
theorem kappaVal_eq_integral_mixtureMeasure {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    kappaVal n m P G =
      ∫ p : Fin m × Ω, (nonIsolatedCount (G p.1 p.2) : ℝ) ∂mixtureMeasure m P := by
  rw [kappaVal_def, ← integral_mixtureMeasure_eq_average]
  exact fun i ↦ integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ)

/-- The mixture expected degree-`t` vertex count
`\kappa(t) = \frac{1}{m} \sum_{i=1}^m \mathbf{E}[X_i(t)]`. -/
noncomputable def kappaDegVal (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) (t : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (degCount (G i ω) t : ℝ) ∂P

/-- Definitional unfolding of `kappaDegVal`. -/
theorem kappaDegVal_def (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) (t : ℕ) :
    kappaDegVal n m P G t = (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (degCount (G i ω) t : ℝ) ∂P := (rfl)

/-- `kappaDegVal` is nonnegative. -/
theorem kappaDegVal_nonneg (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) (t : ℕ) : 0 ≤ kappaDegVal n m P G t := by
  rw [kappaDegVal_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)

/-- `kappaDegVal` equals the expectation of `degCount (G p.1 p.2) t` under `mixtureMeasure`. -/
theorem kappaDegVal_eq_integral_mixtureMeasure {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) (t : ℕ) :
    kappaDegVal n m P G t =
      ∫ p : Fin m × Ω, (degCount (G p.1 p.2) t : ℝ) ∂mixtureMeasure m P := by
  rw [kappaDegVal_def, ← integral_mixtureMeasure_eq_average]
  exact fun i ↦ integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (degCount H t : ℝ)

/-- The threshold parameter `\lambda(k) = \ln n + k \ln(m/n) - (m/n) \kappa`. -/
noncomputable def lambdaVal (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  Real.log n + (k : ℝ) * Real.log ((m : ℝ) / n) - ((m : ℝ) / n) * kappaVal n m P G

/-- Definitional unfolding of `lambdaVal`. -/
theorem lambdaVal_def (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) (k : ℕ) :
    lambdaVal n m P G k =
      Real.log n + (k : ℝ) * Real.log ((m : ℝ) / n) - ((m : ℝ) / n) * kappaVal n m P G :=
  (rfl)

/-- Since every graph with an active vertex has `≥ 2` active vertices, `2 * α ≤ κ`. -/
theorem kappaVal_ge_two_mul_alphaVal {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    2 * alphaVal n m P G ≤ kappaVal n m P G := by
  rw [alphaVal_def, kappaVal_def, ← mul_assoc, mul_comm (2 : ℝ) (m : ℝ)⁻¹, mul_assoc,
    Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg m))
  let s : Set Ω := G i ⁻¹' {H : SimpleGraph (Fin n) | 0 < nonIsolatedCount H}
  have hs : NullMeasurableSet s P :=
    (hG i).nullMeasurableSet_preimage
      (Set.toFinite {H : SimpleGraph (Fin n) | 0 < nonIsolatedCount H}).measurableSet
  have hint1 : Integrable (fun ω ↦ 2 * s.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    ((integrable_const (1 : ℝ)).indicator₀ hs).const_mul 2
  have hint2 : Integrable (fun ω ↦ (nonIsolatedCount (G i ω) : ℝ)) P :=
    integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ)
  have hLHS : 2 * P.real {ω | 0 < nonIsolatedCount (G i ω)} =
      ∫ ω, 2 * s.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [integral_const_mul, integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one]; rfl
  rw [hLHS]
  refine integral_mono hint1 hint2 fun ω ↦ ?_
  by_cases hω : ω ∈ s
  · have h2 : (2 : ℝ) ≤ (nonIsolatedCount (G i ω) : ℝ) := by
      exact_mod_cast two_le_nonIsolatedCount_of_pos hω
    simpa [Set.indicator_of_mem hω] using h2
  · simp [Set.indicator_of_notMem hω, Nat.cast_nonneg]

/-- For `1 ≤ t`, `kappaDegVal n m P G t ≤ kappaVal n m P G`. -/
theorem kappaDegVal_le_kappaVal {n m t : ℕ} (ht : 1 ≤ t) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    kappaDegVal n m P G t ≤ kappaVal n m P G := by
  rw [kappaDegVal_def, kappaVal_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg m))
  exact integral_mono
    (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (degCount H t : ℝ))
    (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ))
    fun ω ↦ by exact_mod_cast degCount_le_nonIsolatedCount ht

end MixtureParameters

/-! ### 5. Exchangeability and Permutation-Invariance Identities -/

section Exchangeability

private lemma measureReal_preimage_comap_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    (π : Equiv.Perm (Fin n)) (A : Set (SimpleGraph (Fin n))) :
    P.real {ω | (G ω).comap π ∈ A} = P.real {ω | G ω ∈ A} := by
  rw [measureReal_def, measureReal_def]; congr 1
  exact (hSymm π).measure_mem_eq (Set.toFinite A).measurableSet

private lemma integral_indicator_one_simpleGraph {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → SimpleGraph (Fin n)} (hG : AEMeasurable G P)
    (A : Set (SimpleGraph (Fin n))) :
    ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (G ω) ∂P = P.real (G ⁻¹' A) := by
  have hs : NullMeasurableSet (G ⁻¹' A) P :=
    hG.nullMeasurableSet_preimage (Set.toFinite A).measurableSet
  have hind : (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (G ω)) =
      (G ⁻¹' A).indicator (fun _ ↦ 1) := by
    ext ω; by_cases hω : G ω ∈ A <;> simp [hω]
  rw [hind, integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one]

private lemma sum_probReal_simpleGraph_eq_integral {n : ℕ} {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Ω → SimpleGraph (Fin n)} (hG : AEMeasurable G P)
    (s : Finset ι) (R : SimpleGraph (Fin n) → ι → Prop) [∀ H, DecidablePred (R H)] :
    (∑ x ∈ s, P.real {ω | R (G ω) x}) =
      ∫ ω, ((s.filter fun x ↦ R (G ω) x).card : ℝ) ∂P := by
  have h1 : (∑ x ∈ s, P.real {ω | R (G ω) x}) =
      ∑ x ∈ s, ∫ ω, ({H : SimpleGraph (Fin n) | R H x}).indicator
        (fun _ ↦ (1 : ℝ)) (G ω) ∂P :=
    Finset.sum_congr rfl fun x _ ↦
      (integral_indicator_one_simpleGraph hG {H : SimpleGraph (Fin n) | R H x}).symm
  rw [h1, ← integral_finsetSum _ fun x _ ↦ integrable_of_aemeasurable_simpleGraph hG _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : R (G ω) x <;> simp [hx]

private lemma probReal_vert_equiv_eq_integral_filter {n : ℕ} (hn : 1 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    (Q : SimpleGraph (Fin n) → Fin n → Prop) [∀ H, DecidablePred (Q H)]
    (hQ : ∀ (π : Equiv.Perm (Fin n)) v H, Q (H.comap π) v ↔ Q H (π v)) (v : Fin n) :
    P.real {ω | Q (G ω) v} =
      (∫ ω, ((Finset.univ.filter fun u ↦ Q (G ω) u).card : ℝ) ∂P) / n := by
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  have heq : ∀ u : Fin n, P.real {ω | Q (G ω) u} = P.real {ω | Q (G ω) v} := fun u ↦ by
    have hπ := measureReal_preimage_comap_eq hSymm (Equiv.swap v u) {H | Q H v}
    simpa [hQ] using hπ
  have hsum : (n : ℝ) * P.real {ω | Q (G ω) v} =
      ∫ ω, ((Finset.univ.filter fun u ↦ Q (G ω) u).card : ℝ) ∂P := by
    rw [← sum_probReal_simpleGraph_eq_integral hG Finset.univ Q]
    simp_rw [heq]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (by omega)) (mul_comm _ _ |>.trans hsum)

/-- Under vertex-exchangeable law, `P.real {ω | vertDeg (G ω) v = t} = E[degCount (G ω) t] / n`. -/
theorem probReal_vertDeg_eq_integral_degCount {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    (v : Fin n) (t : ℕ) :
    P.real {ω | vertDeg (G ω) v = t} = (∫ ω, (degCount (G ω) t : ℝ) ∂P) / n := by
  have h := probReal_vert_equiv_eq_integral_filter hn hSymm (fun H u ↦ vertDeg H u = t)
    (fun π u H ↦ by rw [vertDeg_comap]) v
  simpa only [degCount_def, degVerts_def] using h

/-- Under vertex-exchangeable law, `P.real {ω | 0 < vertDeg (G ω) v} = E[X] / n`. -/
theorem probReal_vertDeg_pos_eq_integral_nonIsolatedCount {n : ℕ} (hn : 1 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    (v : Fin n) :
    P.real {ω | 0 < vertDeg (G ω) v} = (∫ ω, (nonIsolatedCount (G ω) : ℝ) ∂P) / n := by
  have h := probReal_vert_equiv_eq_integral_filter hn hSymm (fun H u ↦ 0 < vertDeg H u)
    (fun π u H ↦ by rw [vertDeg_comap]) v
  simpa only [nonIsolatedCount_def, nonIsolatedVerts_def] using h

/-- Under vertex-exchangeable law, `P.real {ω | vertDeg (G ω) v = 0} = 1 - E[X] / n`. -/
theorem probReal_vertDeg_eq_zero {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    (v : Fin n) :
    P.real {ω | vertDeg (G ω) v = 0} = 1 - (∫ ω, (nonIsolatedCount (G ω) : ℝ) ∂P) / n := by
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  have hs : NullMeasurableSet {ω | 0 < vertDeg (G ω) v} P :=
    hG.nullMeasurableSet_preimage
      (Set.toFinite {H : SimpleGraph (Fin n) | 0 < vertDeg H v}).measurableSet
  have hcomp : {ω | vertDeg (G ω) v = 0} = {ω | 0 < vertDeg (G ω) v}ᶜ := by
    ext ω; simp [Nat.pos_iff_ne_zero]
  rw [hcomp, measureReal_compl₀ hs, probReal_univ,
    probReal_vertDeg_pos_eq_integral_nonIsolatedCount hn hSymm v]

private lemma exists_perm_map_finset {n : ℕ} (S T : Finset (Fin n)) (hST : S.card = T.card) :
    ∃ π : Equiv.Perm (Fin n), ∀ v, v ∈ S ↔ π v ∈ T := by
  let e1 : S ≃ T := Fintype.equivOfCardEq (by simpa using hST)
  let e2 : {x : Fin n // x ∉ S} ≃ {x : Fin n // x ∉ T} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hST])
  let eS := (Equiv.sumCompl (fun x ↦ x ∈ S)).symm
  let eT := (Equiv.sumCompl (fun x ↦ x ∈ T)).symm
  let π : Equiv.Perm (Fin n) := eS.trans ((Equiv.sumCongr e1 e2).trans eT.symm)
  refine ⟨π, fun v ↦ ?_⟩
  by_cases hv : v ∈ S
  · have hπv : π v = (e1 ⟨v, hv⟩).1 := by simp [π, eS, eT, Equiv.sumCompl_apply_inl, hv]
    rw [hπv]; exact ⟨fun _ ↦ (e1 ⟨v, hv⟩).2, fun _ ↦ hv⟩
  · have hπv : π v = (e2 ⟨v, hv⟩).1 := by simp [π, eS, eT, Equiv.sumCompl_apply_inr, hv]
    rw [hπv]; exact ⟨fun h ↦ (hv h).elim, fun h ↦ ((e2 ⟨v, hv⟩).2 h).elim⟩

/-- Under vertex-exchangeable law,
`P.real {ω | S ⊆ nonIsolatedVerts (G ω)} = E[(X)_{|S|}] / (n)_{|S|}`. -/
theorem probReal_subset_nonIsolatedVerts_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    (S : Finset (Fin n)) :
    P.real {ω | S ⊆ nonIsolatedVerts (G ω)} =
      (∫ ω, (Nat.descFactorial (nonIsolatedCount (G ω)) S.card : ℝ) ∂P) /
        (Nat.descFactorial n S.card : ℝ) := by
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  have heq : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard S.card,
      P.real {ω | T ⊆ nonIsolatedVerts (G ω)} = P.real {ω | S ⊆ nonIsolatedVerts (G ω)} := by
    intro T hT
    obtain ⟨π, hπ⟩ := exists_perm_map_finset S T (Finset.mem_powersetCard.mp hT).2.symm
    have hpre : {ω | S ⊆ nonIsolatedVerts ((G ω).comap π)} =
        {ω | T ⊆ nonIsolatedVerts (G ω)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.subset_iff, nonIsolatedVerts_comap,
        Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun h u huT ↦ ?_, fun h v hvS ↦ ⟨π v, h ((hπ v).mp hvS), π.symm_apply_apply v⟩⟩
      obtain ⟨w, hw, hvw⟩ := h ((hπ (π.symm u)).mpr (by simpa using huT))
      exact (by simpa using congrArg π hvw : w = u) ▸ hw
    have hcom := measureReal_preimage_comap_eq hSymm π
      {H : SimpleGraph (Fin n) | S ⊆ nonIsolatedVerts H}
    change P.real {ω | S ⊆ nonIsolatedVerts ((G ω).comap π)} =
      P.real {ω | S ⊆ nonIsolatedVerts (G ω)} at hcom
    rwa [hpre] at hcom
  have hsum_prob : (n.choose S.card : ℝ) * P.real {ω | S ⊆ nonIsolatedVerts (G ω)} =
      ∫ ω, ((nonIsolatedCount (G ω)).choose S.card : ℝ) ∂P := by
    have h1 : (n.choose S.card : ℝ) * P.real {ω | S ⊆ nonIsolatedVerts (G ω)} =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard S.card,
          P.real {ω | T ⊆ nonIsolatedVerts (G ω)} := by
      have hsc := Finset.sum_congr rfl heq
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsc; exact hsc.symm
    rw [h1, sum_probReal_simpleGraph_eq_integral hG _ fun H T ↦ T ⊆ nonIsolatedVerts H]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard S.card).filter
        (fun T ↦ T ⊆ nonIsolatedVerts (G ω)) = (nonIsolatedVerts (G ω)).powersetCard S.card := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
    rw [hfilt, Finset.card_powersetCard, nonIsolatedCount_def]
  have hfact_mul := congrArg (fun x : ℝ ↦ (S.card.factorial : ℝ) * x) hsum_prob
  rw [← mul_assoc, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← integral_const_mul] at hfact_mul
  have hdesc_int : (∫ ω, (S.card.factorial : ℝ) * ((nonIsolatedCount (G ω)).choose S.card : ℝ) ∂P) =
      ∫ ω, (Nat.descFactorial (nonIsolatedCount (G ω)) S.card : ℝ) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose])
  rw [hdesc_int] at hfact_mul
  have hne : (n.descFactorial S.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by simpa using S.card_le_univ)).ne'
  exact eq_div_of_mul_eq hne (mul_comm _ _ |>.trans hfact_mul)

/-- Under vertex-exchangeable law, for `u ≠ v` and `2 ≤ n`,
`P.real {ω | vertDeg (G ω) u = 0 ∧ vertDeg (G ω) v = 0} = 1 - 2 E[X]/n + E[(X)_2]/(n(n-1))`. -/
theorem probReal_two_vertDeg_eq_zero {n : ℕ} (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    {u v : Fin n} (huv : u ≠ v) :
    P.real {ω | vertDeg (G ω) u = 0 ∧ vertDeg (G ω) v = 0} =
      1 - 2 * (∫ ω, (nonIsolatedCount (G ω) : ℝ) ∂P) / n +
        (∫ ω, (Nat.descFactorial (nonIsolatedCount (G ω)) 2 : ℝ) ∂P) /
          ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  let Au : Set Ω := {ω | 0 < vertDeg (G ω) u}
  let Av : Set Ω := {ω | 0 < vertDeg (G ω) v}
  have hAu : NullMeasurableSet Au P :=
    hG.nullMeasurableSet_preimage
      (Set.toFinite {H : SimpleGraph (Fin n) | 0 < vertDeg H u}).measurableSet
  have hAv : NullMeasurableSet Av P :=
    hG.nullMeasurableSet_preimage
      (Set.toFinite {H : SimpleGraph (Fin n) | 0 < vertDeg H v}).measurableSet
  have hcomp : {ω | vertDeg (G ω) u = 0 ∧ vertDeg (G ω) v = 0} = (Au ∪ Av)ᶜ := by
    ext ω; simp [Au, Av, Nat.pos_iff_ne_zero]
  have hinter : Au ∩ Av = {ω | ({u, v} : Finset (Fin n)) ⊆ nonIsolatedVerts (G ω)} := by
    ext ω; simp [Au, Av, Finset.insert_subset_iff]
  have hcompl := measureReal_compl₀ (hAu.union hAv)
  rw [probReal_univ] at hcompl
  have hunion := measureReal_union_add_inter₀ hAv (measure_ne_top P Au) (measure_ne_top P Av)
  have hu_eq : P.real Au = (∫ ω, (nonIsolatedCount (G ω) : ℝ) ∂P) / n :=
    probReal_vertDeg_pos_eq_integral_nonIsolatedCount (by omega) hSymm u
  have hv_eq : P.real Av = (∫ ω, (nonIsolatedCount (G ω) : ℝ) ∂P) / n :=
    probReal_vertDeg_pos_eq_integral_nonIsolatedCount (by omega) hSymm v
  have hsub_eq := probReal_subset_nonIsolatedVerts_eq hSymm ({u, v} : Finset (Fin n))
  rw [Finset.card_pair huv] at hsub_eq
  have hdesc2 : (Nat.descFactorial n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_one]; ring
  rw [hdesc2, ← hinter] at hsub_eq
  rw [hcomp, hcompl, show P.real (Au ∪ Av) = P.real Au + P.real Av - P.real (Au ∩ Av) by linarith,
    hu_eq, hv_eq, hsub_eq]
  ring

private lemma probReal_two_vertDeg_pair_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    {u v x y : Fin n} (huv : u ≠ v) (hxy : x ≠ y) (a b : ℕ) :
    P.real {ω | vertDeg (G ω) x = a ∧ vertDeg (G ω) y = b} =
      P.real {ω | vertDeg (G ω) u = a ∧ vertDeg (G ω) v = b} := by
  let π₁ : Equiv.Perm (Fin n) := Equiv.swap u x
  let π₂ : Equiv.Perm (Fin n) := Equiv.swap (π₁ v) y
  let π : Equiv.Perm (Fin n) := π₂ * π₁
  have hπu : π u = x := by
    have h1 : x ≠ π₁ v := by
      have hneq : π₁ u ≠ π₁ v := π₁.injective.ne huv
      simpa [π₁, Equiv.swap_apply_left] using hneq
    change π₂ (π₁ u) = x
    rw [show π₁ u = x from Equiv.swap_apply_left u x]
    exact Equiv.swap_apply_of_ne_of_ne h1 hxy
  have hπv : π v = y := by
    change π₂ (π₁ v) = y; exact Equiv.swap_apply_left (π₁ v) y
  have hπ := measureReal_preimage_comap_eq hSymm π
    {H : SimpleGraph (Fin n) | vertDeg H u = a ∧ vertDeg H v = b}
  simpa [vertDeg_comap, hπu, hπv] using hπ

private lemma sum_offDiag_filter_eq {n : ℕ} (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    {u v : Fin n} (huv : u ≠ v) (a b : ℕ) :
    P.real {ω | vertDeg (G ω) u = a ∧ vertDeg (G ω) v = b} =
      (∫ ω, (((Finset.univ : Finset (Fin n)).offDiag.filter
        fun p ↦ vertDeg (G ω) p.1 = a ∧ vertDeg (G ω) p.2 = b).card : ℝ) ∂P) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  have hcard_off : ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      show n * n - n = n * (n - 1) by rw [Nat.mul_sub_left_distrib, Nat.mul_one],
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have heq : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      P.real {ω | vertDeg (G ω) p.1 = a ∧ vertDeg (G ω) p.2 = b} =
        P.real {ω | vertDeg (G ω) u = a ∧ vertDeg (G ω) v = b} :=
    fun p hp ↦ probReal_two_vertDeg_pair_eq hSymm huv (Finset.mem_offDiag.mp hp).2.2 a b
  have hsum : ((n : ℝ) * ((n : ℝ) - 1)) * P.real {ω | vertDeg (G ω) u = a ∧ vertDeg (G ω) v = b} =
      ∫ ω, (((Finset.univ : Finset (Fin n)).offDiag.filter
        fun p ↦ vertDeg (G ω) p.1 = a ∧ vertDeg (G ω) p.2 = b).card : ℝ) ∂P := by
    let R : SimpleGraph (Fin n) → Fin n × Fin n → Prop :=
      fun H p ↦ vertDeg H p.1 = a ∧ vertDeg H p.2 = b
    rw [← sum_probReal_simpleGraph_eq_integral hG (Finset.univ : Finset (Fin n)).offDiag R]
    have hsc := Finset.sum_congr rfl heq
    rw [Finset.sum_const, nsmul_eq_mul, hcard_off] at hsc; exact hsc.symm
  have hne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact eq_div_of_mul_eq hne (mul_comm _ _ |>.trans hsum)

/-- Under vertex-exchangeable law, for `u ≠ v` and `2 ≤ n`,
`P.real {ω | vertDeg (G ω) u = a ∧ vertDeg (G ω) v = a} = E[(X(a))_2] / (n(n-1))`. -/
theorem probReal_two_vertDeg_eq {n : ℕ} (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    {u v : Fin n} (huv : u ≠ v) (a : ℕ) :
    P.real {ω | vertDeg (G ω) u = a ∧ vertDeg (G ω) v = a} =
      (∫ ω, (Nat.descFactorial (degCount (G ω) a) 2 : ℝ) ∂P) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [sum_offDiag_filter_eq hn hSymm huv a a]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hfilt : ((Finset.univ : Finset (Fin n)).offDiag.filter
      fun p ↦ vertDeg (G ω) p.1 = a ∧ vertDeg (G ω) p.2 = a) = (degVerts (G ω) a).offDiag := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      mem_degVerts]; tauto
  rw [hfilt, Finset.offDiag_card, ← degCount_def]
  rcases Nat.eq_zero_or_pos (degCount (G ω) a) with h0 | hpos
  · simp [h0]
  · rw [Nat.descFactorial_succ, Nat.descFactorial_one,
      show degCount (G ω) a * degCount (G ω) a - degCount (G ω) a =
        (degCount (G ω) a - 1) * degCount (G ω) a by rw [Nat.sub_mul, Nat.one_mul]]

/-- Under vertex-exchangeable law, for `u ≠ v`, `2 ≤ n`, and `1 ≤ a`,
`P.real {ω | vertDeg (G ω) u = a ∧ vertDeg (G ω) v = 0} = E[X(a)(n - X)] / (n(n-1))`. -/
theorem probReal_vertDeg_eq_and_zero {n : ℕ} (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    {u v : Fin n} (huv : u ≠ v) {a : ℕ} (ha : 1 ≤ a) :
    P.real {ω | vertDeg (G ω) u = a ∧ vertDeg (G ω) v = 0} =
      (∫ ω, (degCount (G ω) a : ℝ) * ((n : ℝ) - (nonIsolatedCount (G ω) : ℝ)) ∂P) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [sum_offDiag_filter_eq hn hSymm huv a 0]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hfilt : ((Finset.univ : Finset (Fin n)).offDiag.filter
      fun p ↦ vertDeg (G ω) p.1 = a ∧ vertDeg (G ω) p.2 = 0) =
      (degVerts (G ω) a) ×ˢ (degVerts (G ω) 0) := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_product, mem_degVerts]
    exact ⟨fun ⟨_, hxa, hy0⟩ ↦ ⟨hxa, hy0⟩,
      fun ⟨hxa, hy0⟩ ↦ ⟨fun heq ↦ by subst heq; omega, hxa, hy0⟩⟩
  rw [hfilt, Finset.card_product, ← degCount_def, ← degCount_def,
    degCount_zero_eq_card_sub_nonIsolatedCount, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_sub (by simpa using nonIsolatedCount_le_card (G ω))]

end Exchangeability

end Papers.arxiv_2602_02166

end
