module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Lele Liu, and Bo Ning, "The spectral Erdős book theorem: sharp bounds and stability",
arXiv:2609.20225, https://arxiv.org/abs/2609.20225. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A and Bollobás–Nikiforov Book Stability (`arXiv:2609.20225`)

Formalization of the Bollobás–Nikiforov triangle-book inequality (Appendix A) and the
Bollobás–Nikiforov edge-density book stability theorem from Yongtao Li, Lele Liu, and Bo Ning,
*The spectral Erdős book theorem: sharp bounds and stability* (`arXiv:2609.20225`):

1. **Same-side neighborhood finsets & Edwards-style pigeonhole**: `sameSideFinset`,
   `card_sameSideFinset_eq`, `exists_mem_sameSideFinset_of_triangle`, and
   `card_le_sum_sameSideFinset_triangle`.
2. **Bollobás–Nikiforov inequality**: `bookSize_mul_sum_sq_degree_sub_le_int` and its
   real-valued counterpart `bookSize_mul_sum_sq_degree_sub_le`.
3. **Bollobás–Nikiforov book stability**: `bollobas_nikiforov_book_stability`, showing that for
   `0 < α < 10⁻⁵`, every `n`-vertex graph with at least `(1 / 4 - α) * n^2` edges either has
   `bk(G) > (1 / 6 - 2 * α^(1/3)) * n`, or contains an induced bipartite subgraph `H` of order at
   least `(1 - α^(1/3)) * n` with minimum degree at least `(1 / 2 - 4 * α^(1/3)) * n`.

## Main declarations

- `SimpleGraph.SpectralBook.sameSideFinset`
- `SimpleGraph.SpectralBook.sameSideFinset_def`
- `SimpleGraph.SpectralBook.mem_sameSideFinset`
- `SimpleGraph.SpectralBook.card_sameSideFinset_eq`
- `SimpleGraph.SpectralBook.exists_mem_sameSideFinset_of_triangle`
- `SimpleGraph.SpectralBook.card_le_sum_sameSideFinset_triangle`
- `SimpleGraph.SpectralBook.bookSize_mul_sum_sq_degree_sub_le_int`
- `SimpleGraph.SpectralBook.bookSize_mul_sum_sq_degree_sub_le`
- `SimpleGraph.SpectralBook.bollobas_nikiforov_book_stability`

## Source correspondence

Corresponds to `Sharp_spectral_booksize-9-16.tex`:
- `\label{eq:edw-Suv}`: `sameSideFinset`, `card_sameSideFinset_eq`.
- `\label{lem:edw-pigeonhole}`, `\label{eq:edw-local}`:
  `exists_mem_sameSideFinset_of_triangle`, `card_le_sum_sameSideFinset_triangle`.
- `\label{thm:edw-master-ineq}`: `bookSize_mul_sum_sq_degree_sub_le_int`,
  `bookSize_mul_sum_sq_degree_sub_le`.
- `\label{thm:BN-stability}`: `bollobas_nikiforov_book_stability`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace SimpleGraph.SpectralBook

/-! ### 1. Same-Side Neighborhoods and Triangle Pigeonhole Bound -/

section AppendixA

/-- The finset of vertices that are either adjacent to both `u` and `v` or adjacent to neither
`u` nor `v` in `G`. -/
def sameSideFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Finset V :=
  (G.neighborFinset u ∩ G.neighborFinset v) ∪
    ((Finset.univ \ G.neighborFinset u) ∩ (Finset.univ \ G.neighborFinset v))

/-- Definitional unfolding of `sameSideFinset`. -/
theorem sameSideFinset_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    sameSideFinset G u v =
      (G.neighborFinset u ∩ G.neighborFinset v) ∪
        ((Finset.univ \ G.neighborFinset u) ∩ (Finset.univ \ G.neighborFinset v)) :=
  rfl

/-- A vertex `w` lies in `sameSideFinset G u v` if and only if `w` is adjacent to both `u` and
`v` or to neither of them. -/
@[simp, grind =]
theorem mem_sameSideFinset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w : V} :
    w ∈ sameSideFinset G u v ↔ (G.Adj u w ∧ G.Adj v w) ∨ (¬ G.Adj u w ∧ ¬ G.Adj v w) := by
  simp [sameSideFinset_def, SimpleGraph.mem_neighborFinset]

/-- Cardinality identity for `sameSideFinset`:
`|S_{uv}| = |V| - deg(u) - deg(v) + 2 |N(u) ∩ N(v)|`. -/
theorem card_sameSideFinset_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    (#(sameSideFinset G u v) : ℤ) =
      (Fintype.card V : ℤ) - (G.degree u : ℤ) - (G.degree v : ℤ) +
        2 * (#(G.neighborFinset u ∩ G.neighborFinset v) : ℤ) := by
  let nu := G.neighborFinset u
  let nv := G.neighborFinset v
  have hdisj : Disjoint (nu ∩ nv) ((Finset.univ \ nu) ∩ (Finset.univ \ nv)) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw2).1).2 (Finset.mem_inter.mp hw1).1
  have hcompl : (Finset.univ \ nu) ∩ (Finset.univ \ nv) = Finset.univ \ (nu ∪ nv) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and,
      not_or]
  have hcard_union : #(sameSideFinset G u v) = #(nu ∩ nv) + #(Finset.univ \ (nu ∪ nv)) := by
    rw [sameSideFinset_def, Finset.card_union_of_disjoint hdisj, hcompl]
  have hcard_sdiff : #(Finset.univ \ (nu ∪ nv)) + #(nu ∪ nv) = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hie : #(nu ∪ nv) + #(nu ∩ nv) = G.degree u + G.degree v := by
    rw [Finset.card_union_add_card_inter, G.card_neighborFinset_eq_degree u,
      G.card_neighborFinset_eq_degree v]
  dsimp only [nu, nv] at hcard_union hcard_sdiff hie
  omega

/-- Local pigeonhole lemma on a triangle `{x, y, z}`: every vertex `w` lies in `sameSideFinset`
for at least one of the three pairs `(x, y)`, `(y, z)`, `(x, z)`. -/
theorem exists_mem_sameSideFinset_of_triangle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) (w : V) :
    w ∈ sameSideFinset G x y ∨ w ∈ sameSideFinset G y z ∨ w ∈ sameSideFinset G x z := by
  by_cases hwx : w = x
  · subst hwx
    exact Or.inr (Or.inl (mem_sameSideFinset.mpr (Or.inl ⟨hxy.symm, hxz.symm⟩)))
  · by_cases hwy : w = y
    · subst hwy
      exact Or.inr (Or.inr (mem_sameSideFinset.mpr (Or.inl ⟨hxy, hyz.symm⟩)))
    · by_cases hwz : w = z
      · subst hwz
        exact Or.inl (mem_sameSideFinset.mpr (Or.inl ⟨hxz, hyz⟩))
      · by_cases hx : G.Adj x w <;> by_cases hy : G.Adj y w <;> by_cases hz : G.Adj z w <;>
          simp [hx, hy, hz]

/-- Local cardinality lower bound on a triangle `{x, y, z}`:
`|V| ≤ |S_{xy}| + |S_{yz}| + |S_{xz}|`. -/
theorem card_le_sum_sameSideFinset_triangle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    Fintype.card V ≤
      #(sameSideFinset G x y) + #(sameSideFinset G y z) + #(sameSideFinset G x z) := by
  have hcov :
      Finset.univ ⊆ sameSideFinset G x y ∪ (sameSideFinset G y z ∪ sameSideFinset G x z) := by
    intro w _
    simpa [Finset.mem_union] using exists_mem_sameSideFinset_of_triangle hxy hyz hxz w
  have hle := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_univ] at hle
  omega

private lemma mem_cliqueFinset_three_iff_exists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    T ∈ G.cliqueFinset 3 ↔
      ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ T = {x, y, z} := by
  rw [G.mem_cliqueFinset_iff, G.isNClique_iff, Finset.card_eq_three]
  constructor
  · rintro ⟨hcl, x, y, z, hxy, hxz, hyz, rfl⟩
    exact ⟨x, y, z, hcl (by simp) (by simp) hxy, hcl (by simp) (by simp) hyz,
      hcl (by simp) (by simp) hxz, rfl⟩
  · rintro ⟨x, y, z, hxy, hyz, hxz, rfl⟩
    refine ⟨?_, x, y, z, hxy.ne, hxz.ne, hyz.ne, rfl⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact (hab rfl).elim | exact hxy | exact hxy.symm
      | exact hyz | exact hyz.symm | exact hxz | exact hxz.symm

private lemma sum_ordered_pairs_sameSideFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ∑ _v ∈ G.neighborFinset u, (#(sameSideFinset G u _v) : ℤ) =
      2 * (#G.edgeFinset : ℤ) * (Fintype.card V : ℤ) -
        2 * (∑ v : V, (G.degree v : ℤ) ^ 2) + 12 * (#(G.cliqueFinset 3) : ℤ) := by
  have hpt : ∀ u v : V, (#(sameSideFinset G u v) : ℤ) =
      (Fintype.card V : ℤ) - (G.degree u : ℤ) - (G.degree v : ℤ) +
        2 * (#(G.neighborFinset u ∩ G.neighborFinset v) : ℤ) :=
    card_sameSideFinset_eq G
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdeg_sum : (∑ u : V, (G.degree u : ℤ)) = 2 * (#G.edgeFinset : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h1 : (∑ u : V, ∑ _v ∈ G.neighborFinset u, (Fintype.card V : ℤ)) =
      2 * (#G.edgeFinset : ℤ) * (Fintype.card V : ℤ) := by
    simp_rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [← Finset.sum_mul, hdeg_sum]
  have h2 : (∑ u : V, ∑ _v ∈ G.neighborFinset u, (G.degree u : ℤ)) =
      ∑ u : V, (G.degree u : ℤ) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]
  have h3 : (∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree v : ℤ)) =
      ∑ v : V, (G.degree v : ℤ) ^ 2 := by
    trans ∑ u : V, ∑ v : V, if G.Adj u v then (G.degree v : ℤ) else 0
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp [SimpleGraph.mem_neighborFinset]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter]
      have hnb : Finset.univ.filter (fun u ↦ G.Adj u v) = G.neighborFinset v := by
        ext u
        simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [hnb, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]
  have h4 : (∑ u : V, ∑ v ∈ G.neighborFinset u,
      (#(G.neighborFinset u ∩ G.neighborFinset v) : ℤ)) =
      6 * (#(G.cliqueFinset 3) : ℤ) := by
    exact_mod_cast SimpleGraph.sum_card_inter_neighborFinset_eq_six_mul_card_cliqueFinset_three G
  rw [h1, h2, h3, h4]
  ring

private lemma card_pair_clique_three_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    #((G.cliqueFinset 3).filter fun T ↦ u ∈ T ∧ v ∈ T) =
      #(G.neighborFinset u ∩ G.neighborFinset v) := by
  refine (Finset.card_nbij (fun w ↦ ({u, v, w} : Finset V)) ?_ ?_ ?_).symm
  · intro w hw
    obtain ⟨huw, hvw⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hw)
    rw [SimpleGraph.mem_neighborFinset] at huw hvw
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, by simp, by simp⟩)
    exact (mem_cliqueFinset_three_iff_exists G _).mpr ⟨u, v, w, huv, hvw, huw, rfl⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨huw₁, hvw₁⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hw₁)
    obtain ⟨huw₂, hvw₂⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hw₂)
    rw [SimpleGraph.mem_neighborFinset] at huw₁ hvw₁ huw₂ hvw₂
    dsimp only at heq
    have hw₁_mem : w₁ ∈ ({u, v, w₂} : Finset V) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_mem
    rcases hw₁_mem with rfl | rfl | rfl
    · exact (huw₁.ne rfl).elim
    · exact (hvw₁.ne rfl).elim
    · rfl
  · intro T hT
    obtain ⟨hT3, huT, hvT⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hT)
    obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := (mem_cliqueFinset_three_iff_exists G T).mp hT3
    simp only [Finset.mem_insert, Finset.mem_singleton] at huT hvT
    rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
    all_goals try exact (huv.ne rfl).elim
    · exact ⟨c, by simp [hac, hbc], rfl⟩
    · exact ⟨b, by simp [hab, hbc.symm], by ext; simp; tauto⟩
    · exact ⟨c, by simp [hbc, hac], by ext; simp; tauto⟩
    · exact ⟨a, by simp [hab.symm, hac.symm], by ext; simp; tauto⟩
    · exact ⟨b, by simp [hbc.symm, hab], by ext; simp; tauto⟩
    · exact ⟨a, by simp [hac.symm, hab.symm], by ext; simp; tauto⟩

/-- **Bollobás–Nikiforov inequality (integer form)**: for every finite simple graph `G` on `n`
vertices with `m` edges and `t` triangles,
`bk(G) * (∑ v, deg(v)^2 - m * n) ≤ (6 * bk(G) - n) * t`. -/
theorem bookSize_mul_sum_sq_degree_sub_le_int {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.bookSize : ℤ) *
        ((∑ v : V, (G.degree v : ℤ) ^ 2) - (#G.edgeFinset : ℤ) * (Fintype.card V : ℤ)) ≤
      (6 * (G.bookSize : ℤ) - (Fintype.card V : ℤ)) * (#(G.cliqueFinset 3) : ℤ) := by
  have htri_lb :
      2 * (Fintype.card V : ℤ) * (#(G.cliqueFinset 3) : ℤ) ≤
        ∑ T ∈ G.cliqueFinset 3,
          ∑ u ∈ T, ∑ v ∈ T.erase u, (#(sameSideFinset G u v) : ℤ) := by
    calc 2 * (Fintype.card V : ℤ) * (#(G.cliqueFinset 3) : ℤ)
        = ∑ _T ∈ G.cliqueFinset 3, 2 * (Fintype.card V : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ T ∈ G.cliqueFinset 3,
            ∑ u ∈ T, ∑ v ∈ T.erase u, (#(sameSideFinset G u v) : ℤ) := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          obtain ⟨x, y, z, hxy, hyz, hxz, rfl⟩ := (mem_cliqueFinset_three_iff_exists G T).mp hT
          have hne_xy : x ≠ y := hxy.ne
          have hne_yz : y ≠ z := hyz.ne
          have hne_xz : x ≠ z := hxz.ne
          have hcomm : ∀ a b : V, sameSideFinset G a b = sameSideFinset G b a := by
            intro a b; ext w; simp [and_comm]
          have hlocal : (Fintype.card V : ℤ) ≤
              (#(sameSideFinset G x y) : ℤ) + (#(sameSideFinset G y z) : ℤ) +
                (#(sameSideFinset G x z) : ℤ) := by
            exact_mod_cast card_le_sum_sameSideFinset_triangle hxy hyz hxz
          have hexp : ∑ u ∈ ({x, y, z} : Finset V),
              ∑ v ∈ ({x, y, z} : Finset V).erase u, (#(sameSideFinset G u v) : ℤ) =
              2 * ((#(sameSideFinset G x y) : ℤ) + (#(sameSideFinset G y z) : ℤ) +
                (#(sameSideFinset G x z) : ℤ)) := by
            rw [Finset.sum_insert (by simp [hne_xy, hne_xz]), Finset.sum_pair hne_yz]
            have hx_er : ({x, y, z} : Finset V).erase x = {y, z} :=
              Finset.erase_insert (by simp [hne_xy, hne_xz])
            have hy_er : ({x, y, z} : Finset V).erase y = {x, z} := by
              rw [Finset.insert_comm x y {z}]
              exact Finset.erase_insert (by simp [hne_xy.symm, hne_yz])
            have hz_er : ({x, y, z} : Finset V).erase z = {x, y} := by
              have hswap_z : ({x, y, z} : Finset V) = {z, x, y} := by ext; simp; tauto
              rw [hswap_z]
              exact Finset.erase_insert (by simp [hne_xz.symm, hne_yz.symm])
            rw [hx_er, hy_er, hz_er, Finset.sum_pair hne_yz, Finset.sum_pair hne_xz,
              Finset.sum_pair hne_xy, hcomm y x, hcomm z x, hcomm z y]
            ring
          linarith
  have hswap :
      (∑ T ∈ G.cliqueFinset 3,
          ∑ u ∈ T, ∑ v ∈ T.erase u, (#(sameSideFinset G u v) : ℤ)) =
        ∑ u : V, ∑ v ∈ G.neighborFinset u,
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℤ) * (#(sameSideFinset G u v) : ℤ) := by
    have hrewrite : ∀ T ∈ G.cliqueFinset 3,
        (∑ u ∈ T, ∑ v ∈ T.erase u, (#(sameSideFinset G u v) : ℤ)) =
          ∑ u : V, ∑ v : V, if u ∈ T ∧ v ∈ T ∧ u ≠ v then (#(sameSideFinset G u v) : ℤ) else 0 := by
      intro T _
      trans ∑ u : V, if u ∈ T then ∑ v ∈ T.erase u, (#(sameSideFinset G u v) : ℤ) else 0
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : u ∈ T
        · simp only [hu, true_and, ↓reduceIte]
          trans ∑ v : V, if v ∈ T ∧ u ≠ v then (#(sameSideFinset G u v) : ℤ) else 0
          · rw [← Finset.sum_filter]
            congr 1
            ext v
            simp [Finset.mem_erase, ne_comm, and_comm]
          · rfl
        · simp [hu]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hstep2 :
        (∑ u : V, ∑ T ∈ G.cliqueFinset 3, ∑ v : V,
            if u ∈ T ∧ v ∈ T ∧ u ≠ v then (#(sameSideFinset G u v) : ℤ) else 0) =
          ∑ u : V, ∑ v : V, ∑ T ∈ G.cliqueFinset 3,
            if u ∈ T ∧ v ∈ T ∧ u ≠ v then (#(sameSideFinset G u v) : ℤ) else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hstep2]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    trans ∑ v : V, if G.Adj u v then
        (#(G.neighborFinset u ∩ G.neighborFinset v) : ℤ) * (#(sameSideFinset G u v) : ℤ) else 0
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceIte]
        have heq : ∑ T ∈ G.cliqueFinset 3,
            (if u ∈ T ∧ v ∈ T ∧ u ≠ v then (#(sameSideFinset G u v) : ℤ) else 0) =
            ∑ _T ∈ (G.cliqueFinset 3).filter (fun T ↦ u ∈ T ∧ v ∈ T),
              (#(sameSideFinset G u v) : ℤ) := by
          rw [← Finset.sum_filter]
          congr 1
          ext T
          simp [huv.ne]
        rw [heq, Finset.sum_const, nsmul_eq_mul, card_pair_clique_three_eq G huv]
      · simp only [huv, ↓reduceIte]
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        split_ifs with hcond
        · exfalso
          exact huv ((G.mem_cliqueFinset_iff.mp hT).isClique hcond.1 hcond.2.1 hcond.2.2)
        · rfl
    · rw [← Finset.sum_filter]
      congr 1
      ext v
      simp [SimpleGraph.mem_neighborFinset]
  have hub :
      (∑ u : V, ∑ v ∈ G.neighborFinset u,
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℤ) * (#(sameSideFinset G u v) : ℤ)) ≤
        (G.bookSize : ℤ) *
          ∑ u : V, ∑ v ∈ G.neighborFinset u, (#(sameSideFinset G u v) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    have hbk : (#(G.neighborFinset u ∩ G.neighborFinset v) : ℤ) ≤ (G.bookSize : ℤ) := by
      exact_mod_cast SimpleGraph.card_inter_neighborFinset_le_bookSize hadj
    exact mul_le_mul_of_nonneg_right hbk (Int.natCast_nonneg _)
  have hcomb :
      2 * (Fintype.card V : ℤ) * (#(G.cliqueFinset 3) : ℤ) ≤
        (G.bookSize : ℤ) *
          (2 * (#G.edgeFinset : ℤ) * (Fintype.card V : ℤ) -
            2 * (∑ v : V, (G.degree v : ℤ) ^ 2) + 12 * (#(G.cliqueFinset 3) : ℤ)) := by
    rw [← sum_ordered_pairs_sameSideFinset_eq G]
    exact (htri_lb.trans_eq hswap).trans hub
  linarith

/-- **Bollobás–Nikiforov inequality (real-valued form)**: for every finite simple graph `G` on `n`
vertices with `m` edges and `t` triangles,
`bk(G) * (∑ v, deg(v)^2 - m * n) ≤ (6 * bk(G) - n) * t`. -/
theorem bookSize_mul_sum_sq_degree_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.bookSize : ℝ) *
        ((∑ v : V, (G.degree v : ℝ) ^ 2) - (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ)) ≤
      (6 * (G.bookSize : ℝ) - (Fintype.card V : ℝ)) * (#(G.cliqueFinset 3) : ℝ) := by
  exact_mod_cast bookSize_mul_sum_sq_degree_sub_le_int G

end AppendixA

/-! ### 2. Bollobás–Nikiforov Edge-Density Book Stability Theorem -/

section BollobasNikiforovStability

private lemma four_mul_sq_card_edgeFinset_le_card_mul_sum_sq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * (#G.edgeFinset : ℝ) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 := by
  have hdeg : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsq : (0 : ℝ) ≤ ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 =
      2 * (Fintype.card V : ℝ) * (∑ u : V, (G.degree u : ℝ) ^ 2) -
        2 * (∑ u : V, (G.degree u : ℝ)) ^ 2 := by
    have hpt : ∀ u v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 =
        (G.degree u : ℝ) ^ 2 - 2 * ((G.degree u : ℝ) * (G.degree v : ℝ)) +
          (G.degree v : ℝ) ^ 2 := fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hexpand, hdeg] at hsq
  linarith

private lemma card_cliqueFinset_three_le_of_bookSize_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α c : ℝ}
    (hn : 0 < Fintype.card V) (hc_pos : 0 < c) (hc3 : c ^ 3 = α)
    (hm : (#G.edgeFinset : ℝ) ≥ (1 / 4 - α) * (Fintype.card V : ℝ) ^ 2)
    (hbk : (G.bookSize : ℝ) ≤ (1 / 6 - 2 * c) * (Fintype.card V : ℝ)) :
    4 * #G.edgeFinset ≤ Fintype.card V ^ 2 ∧
      (#(G.cliqueFinset 3) : ℝ) ≤ (1 / 72) * c ^ 2 * (Fintype.card V : ℝ) ^ 3 := by
  set n := Fintype.card V
  set m := #G.edgeFinset
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h4m : 4 * m ≤ n ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hbook := SimpleGraph.card_lt_six_mul_bookSize_of_sq_lt_four_mul_card_edgeFinset G hlt
    have hbookR : (n : ℝ) < 6 * (G.bookSize : ℝ) := by exact_mod_cast hbook
    have hcn : 0 < c * (n : ℝ) := mul_pos hc_pos hn_pos
    linarith
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    have h4mR : 4 * (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h4m
    linarith
  have hcs := four_mul_sq_card_edgeFinset_le_card_mul_sum_sq_degree G
  set Q : ℝ := ∑ v : V, (G.degree v : ℝ) ^ 2
  have hmnQ_mul : (n : ℝ) * ((m : ℝ) * (n : ℝ) - Q) ≤
      (m : ℝ) * ((n : ℝ) ^ 2 - 4 * (m : ℝ)) := by nlinarith only [hcs]
  have hdiff_le : (n : ℝ) ^ 2 - 4 * (m : ℝ) ≤ 4 * α * (n : ℝ) ^ 2 := by linarith
  have hdiff_nonneg : 0 ≤ (n : ℝ) ^ 2 - 4 * (m : ℝ) := by linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm_diff_le : (m : ℝ) * ((n : ℝ) ^ 2 - 4 * (m : ℝ)) ≤ α * (n : ℝ) ^ 4 := calc
    (m : ℝ) * ((n : ℝ) ^ 2 - 4 * (m : ℝ))
        ≤ ((n : ℝ) ^ 2 / 4) * ((n : ℝ) ^ 2 - 4 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hm_le hdiff_nonneg
    _ ≤ ((n : ℝ) ^ 2 / 4) * (4 * α * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ = α * (n : ℝ) ^ 4 := by ring
  have hmnQ_le : (m : ℝ) * (n : ℝ) - Q ≤ c ^ 3 * (n : ℝ) ^ 3 := by
    have h1 : (n : ℝ) * ((m : ℝ) * (n : ℝ) - Q) ≤ (n : ℝ) * (c ^ 3 * (n : ℝ) ^ 3) := by
      rw [hc3]
      calc (n : ℝ) * ((m : ℝ) * (n : ℝ) - Q)
          ≤ α * (n : ℝ) ^ 4 := hmnQ_mul.trans hm_diff_le
        _ = (n : ℝ) * (α * (n : ℝ) ^ 3) := by ring
    exact le_of_mul_le_mul_left h1 hn_pos
  have hbn := bookSize_mul_sum_sq_degree_sub_le G
  have hbn' : ((n : ℝ) - 6 * (G.bookSize : ℝ)) * (#(G.cliqueFinset 3) : ℝ) ≤
      (G.bookSize : ℝ) * ((m : ℝ) * (n : ℝ) - Q) := by linarith
  have hbk_nonneg : (0 : ℝ) ≤ (G.bookSize : ℝ) := Nat.cast_nonneg _
  have hbk_le_sixth : (G.bookSize : ℝ) ≤ (n : ℝ) / 6 := by
    have hcn : 0 < c * (n : ℝ) := mul_pos hc_pos hn_pos
    linarith
  have hc3_nonneg : 0 ≤ c ^ 3 * (n : ℝ) ^ 3 := by positivity
  have hrhs_le : (G.bookSize : ℝ) * ((m : ℝ) * (n : ℝ) - Q) ≤ (1 / 6) * c ^ 3 * (n : ℝ) ^ 4 := calc
    (G.bookSize : ℝ) * ((m : ℝ) * (n : ℝ) - Q)
        ≤ (G.bookSize : ℝ) * (c ^ 3 * (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hmnQ_le hbk_nonneg
    _ ≤ ((n : ℝ) / 6) * (c ^ 3 * (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hbk_le_sixth hc3_nonneg
    _ = (1 / 6) * c ^ 3 * (n : ℝ) ^ 4 := by ring
  have hgap : 12 * c * (n : ℝ) ≤ (n : ℝ) - 6 * (G.bookSize : ℝ) := by linarith
  have ht_nonneg : (0 : ℝ) ≤ (#(G.cliqueFinset 3) : ℝ) := Nat.cast_nonneg _
  have hlhs_ge : (12 * c * (n : ℝ)) * (#(G.cliqueFinset 3) : ℝ) ≤
      ((n : ℝ) - 6 * (G.bookSize : ℝ)) * (#(G.cliqueFinset 3) : ℝ) :=
    mul_le_mul_of_nonneg_right hgap ht_nonneg
  have htri_mul : (12 * c * (n : ℝ)) * (#(G.cliqueFinset 3) : ℝ) ≤
      (12 * c * (n : ℝ)) * ((1 / 72) * c ^ 2 * (n : ℝ) ^ 3) := by
    calc (12 * c * (n : ℝ)) * (#(G.cliqueFinset 3) : ℝ)
        ≤ (1 / 6) * c ^ 3 * (n : ℝ) ^ 4 := (hlhs_ge.trans hbn').trans hrhs_le
      _ = (12 * c * (n : ℝ)) * ((1 / 72) * c ^ 2 * (n : ℝ) ^ 3) := by ring
  have h12cn_pos : 0 < 12 * c * (n : ℝ) := by positivity
  exact ⟨h4m, le_of_mul_le_mul_left htri_mul h12cn_pos⟩

private lemma exists_bipartition_cross_edges_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : Finset (Sym2 V)}
    (hs_sub : s ⊆ G.edgeFinset) (hcol : (G.deleteEdges s).IsBipartite) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧
      (∑ a ∈ A, #(G.neighborFinset a ∩ B) = ∑ b ∈ B, #(G.neighborFinset b ∩ A)) ∧
      ∑ a ∈ A, #(G.neighborFinset a ∩ B) ≤ A.card * B.card ∧
      (#G.edgeFinset : ℝ) - (s.card : ℝ) ≤
        ((∑ a ∈ A, #(G.neighborFinset a ∩ B) : ℕ) : ℝ) := by
  classical
  obtain ⟨col⟩ := hcol
  let A : Finset V := Finset.univ.filter fun v ↦ col v = 0
  let B : Finset V := Finset.univ.filter fun v ↦ col v = 1
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
    omega
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  let E_AB : Finset (V × V) := (A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2
  have hE_A : #E_AB = ∑ a ∈ A, #(G.neighborFinset a ∩ B) := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext b
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hE_B : #E_AB = ∑ b ∈ B, #(G.neighborFinset b ∩ A) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext a
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  have hE_le : #E_AB ≤ A.card * B.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product A B)
  have hsub_im : G.edgeFinset \ s ⊆ E_AB.image fun p : V × V ↦ s(p.1, p.2) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨heG, hnes⟩ := Finset.mem_sdiff.mp he
    have hadj : (G.deleteEdges s).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨G.mem_edgeFinset.mp heG, hnes⟩
    have hne_col : col u ≠ col v := col.valid hadj
    have hadjG : G.Adj u v := G.mem_edgeFinset.mp heG
    rcases (by omega : col u = 0 ∨ col u = 1) with hu | hu <;>
      rcases (by omega : col v = 0 ∨ col v = 1) with hv | hv
    · exact (hne_col (hu.trans hv.symm)).elim
    · refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩, hadjG⟩, rfl⟩
    · refine Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩, hadjG.symm⟩, Sym2.eq_swap⟩
    · exact (hne_col (hu.trans hv.symm)).elim
  have hs_le : s.card ≤ #G.edgeFinset := Finset.card_le_card hs_sub
  have hdiff_le : #G.edgeFinset - s.card ≤ #E_AB := by
    rw [← Finset.card_sdiff_of_subset hs_sub]
    exact (Finset.card_le_card hsub_im).trans Finset.card_image_le
  have hdiff_real : (#G.edgeFinset : ℝ) - (s.card : ℝ) ≤ (#E_AB : ℝ) := by
    have h1 : ((#G.edgeFinset - s.card : ℕ) : ℝ) ≤ (#E_AB : ℝ) := by exact_mod_cast hdiff_le
    rwa [Nat.cast_sub hs_le] at h1
  refine ⟨A, B, hdisj, hunion, hE_A.symm.trans hE_B, hE_A ▸ hE_le, ?_⟩
  simpa [hE_A] using hdiff_real

private lemma card_part_abs_sub_half_le {a b n c e : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hab : a + b = n) (he_le : e ≤ a * b)
    (he_ge : (1 / 4 - (13 / 100) * c ^ 2) * n ^ 2 ≤ e) :
    |a - n / 2| ≤ (37 / 100) * c * n ∧ |b - n / 2| ≤ (37 / 100) * c * n ∧
      a * b - e ≤ (13 / 100) * c ^ 2 * n ^ 2 := by
  have hid : (a - n / 2) ^ 2 = n ^ 2 / 4 - a * b := by
    rw [← hab]
    ring
  have hsq : (a - n / 2) ^ 2 ≤ ((37 / 100) * c * n) ^ 2 := by
    have h1 : (a - n / 2) ^ 2 ≤ (13 / 100) * c ^ 2 * n ^ 2 := by linarith
    have h2 : (13 / 100) * c ^ 2 * n ^ 2 ≤ ((37 / 100) * c * n) ^ 2 := by
      have hc2n2 : 0 ≤ c ^ 2 * n ^ 2 := by positivity
      nlinarith
    exact h1.trans h2
  have hbound : 0 ≤ (37 / 100) * c * n := by positivity
  have habs_a : |a - n / 2| ≤ (37 / 100) * c * n := abs_le.mpr (abs_le_of_sq_le_sq' hsq hbound)
  have habs_b : |b - n / 2| ≤ (37 / 100) * c * n := by
    have hb_eq : b - n / 2 = -(a - n / 2) := by linarith
    rw [hb_eq, abs_neg]
    exact habs_a
  have hprod_le : a * b ≤ n ^ 2 / 4 := by
    have h0 : 0 ≤ (a - n / 2) ^ 2 := sq_nonneg _
    linarith
  exact ⟨habs_a, habs_b, by linarith⟩

private lemma card_low_cross_deg_filter_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V) {c n : ℝ}
    (hc : 0 < c) (hn : 0 < n)
    (he : (P.card : ℝ) * (Q.card : ℝ) -
        ((∑ p ∈ P, #(G.neighborFinset p ∩ Q) : ℕ) : ℝ) ≤
      (13 / 100) * c ^ 2 * n ^ 2) :
    ((Finset.filter (fun p ↦ (#(G.neighborFinset p ∩ Q) : ℝ) < (Q.card : ℝ) - 2 * c * n)
        P).card : ℝ) ≤
      (13 / 200) * c * n := by
  classical
  let Z := P.filter fun p ↦ (#(G.neighborFinset p ∩ Q) : ℝ) < (Q.card : ℝ) - 2 * c * n
  have hterm_nonneg : ∀ p ∈ P,
      0 ≤ (Q.card : ℝ) - (#(G.neighborFinset p ∩ Q) : ℝ) := fun p _ ↦ by
    have hle : #(G.neighborFinset p ∩ Q) ≤ Q.card := Finset.card_le_card Finset.inter_subset_right
    have hleR : (#(G.neighborFinset p ∩ Q) : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hle
    linarith
  have hsum_Z : (Z.card : ℝ) * (2 * c * n) ≤
      ∑ p ∈ P, ((Q.card : ℝ) - (#(G.neighborFinset p ∩ Q) : ℝ)) := by
    calc (Z.card : ℝ) * (2 * c * n)
        = ∑ _p ∈ Z, (2 * c * n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Z, ((Q.card : ℝ) - (#(G.neighborFinset p ∩ Q) : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp' := (Finset.mem_filter.mp hp).2
          linarith
      _ ≤ ∑ p ∈ P, ((Q.card : ℝ) - (#(G.neighborFinset p ∩ Q) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦
            hterm_nonneg p hp
  have hsum_P : (∑ p ∈ P, ((Q.card : ℝ) - (#(G.neighborFinset p ∩ Q) : ℝ))) =
      (P.card : ℝ) * (Q.card : ℝ) - ((∑ p ∈ P, #(G.neighborFinset p ∩ Q) : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
  have hmul : (Z.card : ℝ) * (2 * c * n) ≤ ((13 / 200) * c * n) * (2 * c * n) := by
    calc (Z.card : ℝ) * (2 * c * n)
        ≤ (13 / 100) * c ^ 2 * n ^ 2 := by linarith
      _ = ((13 / 200) * c * n) * (2 * c * n) := by ring
  have hpos : 0 < 2 * c * n := by positivity
  exact le_of_mul_le_mul_right hmul hpos

private lemma indep_of_forall_high_cross_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V) {c : ℝ}
    (hc_lt : c < 1 / 46)
    (hbk : (G.bookSize : ℝ) ≤ (1 / 6 - 2 * c) * (Fintype.card V : ℝ))
    (hQ : (Fintype.card V : ℝ) / 2 - (37 / 100) * c * (Fintype.card V : ℝ) ≤ (Q.card : ℝ))
    (hP : ∀ p ∈ P, (Q.card : ℝ) - 2 * c * (Fintype.card V : ℝ) ≤
      (#(G.neighborFinset p ∩ Q) : ℝ)) :
    ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v := by
  intro u hu v hv huv
  set n := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u⟩)
  have hcomb :
      #((G.neighborFinset u ∩ Q) ∪ (G.neighborFinset v ∩ Q)) +
        #((G.neighborFinset u ∩ Q) ∩ (G.neighborFinset v ∩ Q)) =
      #(G.neighborFinset u ∩ Q) + #(G.neighborFinset v ∩ Q) :=
    Finset.card_union_add_card_inter _ _
  have hunion_le : #((G.neighborFinset u ∩ Q) ∪ (G.neighborFinset v ∩ Q)) ≤ Q.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hinter_sub : (G.neighborFinset u ∩ Q) ∩ (G.neighborFinset v ∩ Q) ⊆
      G.neighborFinset u ∩ G.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_inter] at hw ⊢
    exact ⟨hw.1.1, hw.2.1⟩
  have hinter_le : #((G.neighborFinset u ∩ Q) ∩ (G.neighborFinset v ∩ Q)) ≤ G.bookSize :=
    (Finset.card_le_card hinter_sub).trans (SimpleGraph.card_inter_neighborFinset_le_bookSize huv)
  have hbk_ge : (Q.card : ℝ) - 4 * c * n ≤ (G.bookSize : ℝ) := by
    have hnat : #(G.neighborFinset u ∩ Q) + #(G.neighborFinset v ∩ Q) ≤ Q.card + G.bookSize := by
      omega
    have hreal : (#(G.neighborFinset u ∩ Q) : ℝ) + (#(G.neighborFinset v ∩ Q) : ℝ) ≤
        (Q.card : ℝ) + (G.bookSize : ℝ) := by exact_mod_cast hnat
    have hu_deg := hP u hu
    have hv_deg := hP v hv
    linarith
  have hbad : (1 / 3 - (237 / 100) * c) * n ≤ 0 := by linarith
  have hmul_c : (237 / 100 : ℝ) * c < (237 / 100) * (1 / 46) :=
    mul_lt_mul_of_pos_left hc_lt (by norm_num)
  have hpos_coeff : 0 < 1 / 3 - (237 / 100) * c := by linarith [hmul_c]
  have hmul_pos : 0 < (1 / 3 - (237 / 100) * c) * n := mul_pos hpos_coeff hn_pos
  linarith

private lemma le_minDegree_induce_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hSne : S.Nonempty) (r : ℝ)
    (hr : ∀ v ∈ S, r ≤ (#(G.neighborFinset v ∩ S) : ℝ)) :
    r ≤ ((G.induce (S : Set V)).minDegree : ℝ) := by
  obtain ⟨x, hx⟩ := hSne
  have hne : Nonempty (S : Set V) := ⟨⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := (G.induce (S : Set V)).exists_minimal_degree_vertex
  rw [hv, SimpleGraph.degree_induce_eq G S v]
  exact hr v.1 v.2

private lemma induced_bipartite_of_low_cross_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) {c : ℝ}
    (hn_pos : 0 < Fintype.card V) (hc_pos : 0 < c) (hc_lt : c < 1 / 46)
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hbk : (G.bookSize : ℝ) ≤ (1 / 6 - 2 * c) * (Fintype.card V : ℝ))
    (he_symm : (∑ a ∈ A, #(G.neighborFinset a ∩ B)) = ∑ b ∈ B, #(G.neighborFinset b ∩ A))
    (hmiss : (A.card : ℝ) * (B.card : ℝ) -
      ((∑ a ∈ A, #(G.neighborFinset a ∩ B) : ℕ) : ℝ) ≤
      (13 / 100) * c ^ 2 * (Fintype.card V : ℝ) ^ 2)
    (hA_ge : (Fintype.card V : ℝ) / 2 - (37 / 100) * c * (Fintype.card V : ℝ) ≤ (A.card : ℝ))
    (hB_ge : (Fintype.card V : ℝ) / 2 - (37 / 100) * c * (Fintype.card V : ℝ) ≤ (B.card : ℝ)) :
    ∃ S : Finset V,
      (G.induce (S : Set V)).IsBipartite ∧
      (S.card : ℝ) ≥ (1 - c) * (Fintype.card V : ℝ) ∧
      ((G.induce (S : Set V)).minDegree : ℝ) ≥ (1 / 2 - 4 * c) * (Fintype.card V : ℝ) := by
  classical
  set nNat : ℕ := Fintype.card V
  set n : ℝ := (nNat : ℝ)
  have hnR_pos : 0 < n := Nat.cast_pos.mpr hn_pos
  have hab_sum : (A.card : ℝ) + (B.card : ℝ) = n := by
    have hab_nat : A.card + B.card = nNat := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    dsimp only [n]; exact_mod_cast hab_nat
  let X : Finset V :=
    A.filter fun a ↦ (#(G.neighborFinset a ∩ B) : ℝ) < (B.card : ℝ) - 2 * c * n
  let Y : Finset V :=
    B.filter fun b ↦ (#(G.neighborFinset b ∩ A) : ℝ) < (A.card : ℝ) - 2 * c * n
  have hX_le : (X.card : ℝ) ≤ (13 / 200) * c * n :=
    card_low_cross_deg_filter_le G A B hc_pos hnR_pos hmiss
  have hmiss_B : (B.card : ℝ) * (A.card : ℝ) -
      ((∑ b ∈ B, #(G.neighborFinset b ∩ A) : ℕ) : ℝ) ≤ (13 / 100) * c ^ 2 * n ^ 2 := by
    rw [← he_symm, mul_comm (B.card : ℝ) (A.card : ℝ)]; exact hmiss
  have hY_le : (Y.card : ℝ) ≤ (13 / 200) * c * n :=
    card_low_cross_deg_filter_le G B A hc_pos hnR_pos hmiss_B
  let A' : Finset V := A \ X
  let B' : Finset V := B \ Y
  let S : Finset V := A' ∪ B'
  have hA'_indep : ∀ u ∈ A', ∀ v ∈ A', ¬ G.Adj u v :=
    indep_of_forall_high_cross_deg G A' B hc_lt hbk hB_ge fun a ha ↦ by
      have ha_mem := Finset.mem_sdiff.mp ha
      exact le_of_not_gt fun hlt ↦ ha_mem.2 (Finset.mem_filter.mpr ⟨ha_mem.1, hlt⟩)
  have hB'_indep : ∀ u ∈ B', ∀ v ∈ B', ¬ G.Adj u v :=
    indep_of_forall_high_cross_deg G B' A hc_lt hbk hA_ge fun b hb ↦ by
      have hb_mem := Finset.mem_sdiff.mp hb
      exact le_of_not_gt fun hlt ↦ hb_mem.2 (Finset.mem_filter.mpr ⟨hb_mem.1, hlt⟩)
  have hdisj' : Disjoint A' B' := hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
  have hS_bip : (G.induce (S : Set V)).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun v : (S : Set V) ↦ if v.1 ∈ A' then 0 else 1) ?_⟩
    intro u v hadj hceq
    change G.Adj u.1 v.1 at hadj
    rcases Finset.mem_union.mp u.2 with huA | huB <;>
      rcases Finset.mem_union.mp v.2 with hvA | hvB
    · exact hA'_indep u.1 huA v.1 hvA hadj
    · have hnot : v.1 ∉ A' := Finset.disjoint_right.mp hdisj' hvB
      simp [huA, hnot] at hceq
    · have hnot : u.1 ∉ A' := Finset.disjoint_right.mp hdisj' huB
      simp [hvA, hnot] at hceq
    · exact hB'_indep u.1 huB v.1 hvB hadj
  have hcn_nonneg : 0 ≤ c * n := by positivity
  have hS_card : (1 - c) * n ≤ (S.card : ℝ) := by
    have hX_sub : X ⊆ A := Finset.filter_subset _ _
    have hY_sub : Y ⊆ B := Finset.filter_subset _ _
    have hcard_nat : S.card = (A.card - X.card) + (B.card - Y.card) := by
      rw [Finset.card_union_of_disjoint hdisj', Finset.card_sdiff_of_subset hX_sub,
        Finset.card_sdiff_of_subset hY_sub]
    have hX_nat : X.card ≤ A.card := Finset.card_le_card hX_sub
    have hY_nat : Y.card ≤ B.card := Finset.card_le_card hY_sub
    have hcard_real :
        (S.card : ℝ) = ((A.card : ℝ) - (X.card : ℝ)) + ((B.card : ℝ) - (Y.card : ℝ)) := by
      rw [hcard_nat]; push_cast [hX_nat, hY_nat]; ring
    linarith [hX_le, hY_le, hab_sum, hcard_real, hcn_nonneg]
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos]
    have h1c_pos : 0 < (1 - c) * n := mul_pos (by linarith) hnR_pos
    exact_mod_cast (by linarith : (0 : ℝ) < (S.card : ℝ))
  have hdeg_ge : ∀ v ∈ S, (1 / 2 - 4 * c) * n ≤ (#(G.neighborFinset v ∩ S) : ℝ) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvA' | hvB'
    · have hvA_mem := Finset.mem_sdiff.mp hvA'
      have hdegB : (B.card : ℝ) - 2 * c * n ≤ (#(G.neighborFinset v ∩ B) : ℝ) := by
        by_contra hlt; push Not at hlt
        exact hvA_mem.2 (Finset.mem_filter.mpr ⟨hvA_mem.1, hlt⟩)
      have hsub : (G.neighborFinset v ∩ B) \ Y ⊆ G.neighborFinset v ∩ S := by
        intro w hw; obtain ⟨hwNB, hwY⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨hwN, hwB⟩ := Finset.mem_inter.mp hwNB
        exact Finset.mem_inter.mpr ⟨hwN, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwB, hwY⟩)⟩
      have h1 : (#(G.neighborFinset v ∩ B) : ℝ) ≤
          (#((G.neighborFinset v ∩ B) \ Y) : ℝ) + (Y.card : ℝ) := by
        exact_mod_cast Finset.card_le_card_sdiff_add_card
      have h2 : (#((G.neighborFinset v ∩ B) \ Y) : ℝ) ≤
          (#(G.neighborFinset v ∩ S) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      linarith [hB_ge, hdegB, hY_le, hcn_nonneg]
    · have hvB_mem := Finset.mem_sdiff.mp hvB'
      have hdegA : (A.card : ℝ) - 2 * c * n ≤ (#(G.neighborFinset v ∩ A) : ℝ) := by
        by_contra hlt; push Not at hlt
        exact hvB_mem.2 (Finset.mem_filter.mpr ⟨hvB_mem.1, hlt⟩)
      have hsub : (G.neighborFinset v ∩ A) \ X ⊆ G.neighborFinset v ∩ S := by
        intro w hw; obtain ⟨hwNA, hwX⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨hwN, hwA⟩ := Finset.mem_inter.mp hwNA
        exact Finset.mem_inter.mpr ⟨hwN, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwA, hwX⟩)⟩
      have h1 : (#(G.neighborFinset v ∩ A) : ℝ) ≤
          (#((G.neighborFinset v ∩ A) \ X) : ℝ) + (X.card : ℝ) := by
        exact_mod_cast Finset.card_le_card_sdiff_add_card
      have h2 : (#((G.neighborFinset v ∩ A) \ X) : ℝ) ≤
          (#(G.neighborFinset v ∩ S) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      linarith [hA_ge, hdegA, hX_le, hcn_nonneg]
  exact ⟨S, hS_bip, hS_card, le_minDegree_induce_real G S hS_ne ((1 / 2 - 4 * c) * n) hdeg_ge⟩

/-- **Bollobás–Nikiforov stability theorem**: for `0 < α < 10⁻⁵`, every `n`-vertex graph `G`
with at least `(1 / 4 - α) * n^2` edges either has book size strictly larger than
`(1 / 6 - 2 * α^(1/3)) * n`, or contains an induced bipartite subgraph `H` on at least
`(1 - α^(1/3)) * n` vertices with minimum degree at least `(1 / 2 - 4 * α^(1/3)) * n`. -/
theorem bollobas_nikiforov_book_stability {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < (10 : ℝ) ^ (-5 : ℤ))
    (hm : (#G.edgeFinset : ℝ) ≥ (1 / 4 - α) * (Fintype.card V : ℝ) ^ 2) :
    (G.bookSize : ℝ) > (1 / 6 - 2 * α ^ ((1 : ℝ) / 3)) * (Fintype.card V : ℝ) ∨
      ∃ S : Finset V,
        (G.induce (S : Set V)).IsBipartite ∧
        (S.card : ℝ) ≥ (1 - α ^ ((1 : ℝ) / 3)) * (Fintype.card V : ℝ) ∧
        ((G.induce (S : Set V)).minDegree : ℝ) ≥
          (1 / 2 - 4 * α ^ ((1 : ℝ) / 3)) * (Fintype.card V : ℝ) := by
  set c : ℝ := α ^ ((1 : ℝ) / 3)
  by_cases hn0 : Fintype.card V = 0
  · refine Or.inr ⟨∅, ?_, ?_, ?_⟩
    · have hempty : IsEmpty ((∅ : Finset V) : Set V) := ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
      exact ⟨⟨isEmptyElim, fun {u} ↦ isEmptyElim u⟩⟩
    · simp [hn0]
    · simp [hn0]
  have hn_pos : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  have hnR_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hα0 _
  have hc3 : c ^ 3 = α := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le]; norm_num
  have hα_lt : α < 1 / 100000 := by
    have hpow : (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 := by norm_num
    rw [hpow] at hα1; exact hα1
  have hc_lt : c < 1 / 46 := by
    by_contra hc_ge; push Not at hc_ge
    have hpow3 : (1 / 46 : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) hc_ge 3
    rw [hc3] at hpow3; linarith
  by_cases hbk : (1 / 6 - 2 * c) * (Fintype.card V : ℝ) < (G.bookSize : ℝ)
  · exact Or.inl hbk
  push Not at hbk; right
  obtain ⟨_, htri⟩ := card_cliqueFinset_three_le_of_bookSize_le G hn_pos hc_pos hc3 hm hbk
  set nNat : ℕ := Fintype.card V
  set n : ℝ := (nNat : ℝ)
  let k : ℤ := ((nNat ^ 2 / 4 : ℕ) : ℤ) - (#G.edgeFinset : ℤ)
  have he_k : (#G.edgeFinset : ℤ) = ((nNat ^ 2 / 4 : ℕ) : ℤ) - k := by ring
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  obtain ⟨s, hs_sub, hs_bip, hs_card⟩ :=
    SimpleGraph.exists_deleteEdges_isBipartite_of_triangles G k he_k
  have hn2_div4 : ((nNat ^ 2 / 4 : ℕ) : ℝ) ≤ n ^ 2 / 4 := by
    have hreal : ((4 * (nNat ^ 2 / 4) : ℕ) : ℝ) ≤ (nNat : ℝ) ^ 2 := by
      exact_mod_cast Nat.mul_div_le (nNat ^ 2) 4
    push_cast at hreal; dsimp only [n]; linarith
  have hk_le : (k : ℝ) ≤ c ^ 3 * n ^ 2 := by
    have hk_eq : (k : ℝ) = ((nNat ^ 2 / 4 : ℕ) : ℝ) - (#G.edgeFinset : ℝ) := by
      dsimp only [k]; push_cast; rfl
    rw [hk_eq]; rw [← hc3] at hm; linarith
  have hs_le : (s.card : ℝ) ≤ c ^ 3 * n ^ 2 + (1 / 12) * c ^ 2 * n ^ 2 := by
    have hdiv_le : 6 * (#(G.cliqueFinset 3) : ℝ) / n ≤ (1 / 12) * c ^ 2 * n ^ 2 := by
      rw [div_le_iff₀ hnR_pos]
      have hid : 6 * ((1 / 72) * c ^ 2 * n ^ 3) = (1 / 12) * c ^ 2 * n ^ 2 * n := by ring
      linarith [htri]
    linarith
  obtain ⟨A, B, hdisj, hunion, he_symm, he_prod, he_ge⟩ :=
    exists_bipartition_cross_edges_ge G hs_sub hs_bip
  let eAB : ℕ := ∑ a ∈ A, #(G.neighborFinset a ∩ B)
  have he_ge' : (1 / 4 - (13 / 100) * c ^ 2) * n ^ 2 ≤ (eAB : ℝ) := by
    have hc2_nonneg : 0 ≤ c ^ 2 := sq_nonneg c
    have hn2_nonneg : 0 ≤ n ^ 2 := sq_nonneg n
    have hcoeff : 2 * c ^ 3 + (1 / 12) * c ^ 2 ≤ (13 / 100) * c ^ 2 := by
      nlinarith only [hc_lt, hc2_nonneg]
    have hmul := mul_le_mul_of_nonneg_right hcoeff hn2_nonneg
    rw [← hc3] at hm; linarith
  have hab_sum : (A.card : ℝ) + (B.card : ℝ) = n := by
    have hab_nat : A.card + B.card = nNat := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    dsimp only [n]; exact_mod_cast hab_nat
  have he_le_prod : (eAB : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast he_prod
  obtain ⟨habs_A, habs_B, hmiss⟩ :=
    card_part_abs_sub_half_le hc_pos.le hnR_pos.le hab_sum he_le_prod he_ge'
  have hA_ge : n / 2 - (37 / 100) * c * n ≤ (A.card : ℝ) := by
    linarith [(abs_sub_le_iff.mp habs_A).2]
  have hB_ge : n / 2 - (37 / 100) * c * n ≤ (B.card : ℝ) := by
    linarith [(abs_sub_le_iff.mp habs_B).2]
  exact induced_bipartite_of_low_cross_edges G A B hn_pos hc_pos hc_lt hdisj hunion hbk
    he_symm hmiss hA_ge hB_ge

end BollobasNikiforovStability

end SimpleGraph.SpectralBook
