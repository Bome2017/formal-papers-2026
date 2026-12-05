module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_22828.AppendixHamilton

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disjoint Edge Pairs and Six-Vertex $P_6$-Free Graph Bounds

This module formalizes, in Lean with standard axioms, the vertex-disjoint edge-pair counting
identity, the six-vertex $P_6$-free inequality `2 * disjointEdgePairs G ≤ 3 * #G.edgeFinset`,
and the six-vertex structural dichotomy for minimum-degree-`2` $P_6$-free graphs used in the proof
of the $C_6^{4-}$ upper bound.

## Main declarations

- `Papers.arxiv_2606_22828.disjointEdgePairs`,
  `Papers.arxiv_2606_22828.two_mul_disjointEdgePairs_eq`,
  `Papers.arxiv_2606_22828.two_mul_disjointEdgePairs_le_three_mul_card_edgeFinset`:
  count of unordered pairs of vertex-disjoint edges, exact degree-square identity, and six-vertex
  `P_6`-free inequality `2M ≤ 3m`.

## Source correspondence

- `\label{LEM:appendix-P6-disjoint-pairs}`: `disjointEdgePairs`, `two_mul_disjointEdgePairs_eq`,
  and `two_mul_disjointEdgePairs_le_three_mul_card_edgeFinset`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2606_22828

/-! ### Disjoint edge pairs and double-counting identity -/

/-- Number of unordered pairs of vertex-disjoint edges of a finite simple graph `G`. -/
def disjointEdgePairs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  #((G.edgeFinset.powersetCard 2).filter fun P =>
    ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset)

/-- Definitional unfolding of `disjointEdgePairs G`. -/
lemma disjointEdgePairs_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    disjointEdgePairs G =
      #((G.edgeFinset.powersetCard 2).filter fun P =>
        ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) := rfl

/-- The empty graph has zero pairs of vertex-disjoint edges. -/
@[simp, grind =] lemma disjointEdgePairs_bot {V : Type*} [Fintype V] [DecidableEq V] :
    disjointEdgePairs (⊥ : SimpleGraph V) = 0 := by
  rw [disjointEdgePairs_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P hP
  rcases Finset.mem_powersetCard.mp hP with ⟨hPsub, hPcard⟩
  rcases Finset.card_eq_two.mp hPcard with ⟨e, _, _, rfl⟩
  have he := hPsub (Finset.mem_insert_self e _)
  simp at he

/-- Exact double-counting identity for vertex-disjoint edge pairs:
`2 * disjointEdgePairs G = m * (m + 1) - ∑ v, d(v)^2`, where `m = #G.edgeFinset`. -/
theorem two_mul_disjointEdgePairs_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (disjointEdgePairs G : ℤ) =
      (#G.edgeFinset : ℤ) * ((#G.edgeFinset : ℤ) + 1) - ∑ v : V, (G.degree v : ℤ) ^ 2 := by
  let U := (G.edgeFinset.powersetCard 2).filter fun P =>
    ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset
  let O := (G.edgeFinset ×ˢ G.edgeFinset).filter fun p => Disjoint p.1.toFinset p.2.toFinset
  -- `O` maps 2-to-1 onto `U` via `(e₁, e₂) ↦ {e₁, e₂}`.
  have h2U : #O = 2 * #U := by
    have hpart : #O = ∑ P ∈ U, #{p ∈ O | ({p.1, p.2} : Finset (Sym2 V)) = P} := by
      refine Finset.card_eq_sum_card_fiberwise fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_disj⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
      have hne : p.1 ≠ p.2 := by
        intro heq
        rw [heq, disjoint_self] at hp_disj
        exact Sym2.toFinset_ne_empty p.2 hp_disj
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he2
        · exact hp1
        · exact (Finset.mem_singleton.mp he2) ▸ hp2
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hp_disj
        · exact hp_disj.symm
        · exact absurd rfl hab
    rw [hpart]
    have hfib : ∀ P ∈ U, #{p ∈ O | ({p.1, p.2} : Finset (Sym2 V)) = P} = 2 := by
      intro P hP
      rcases Finset.mem_filter.mp hP with ⟨hP2, hPdisj⟩
      rcases Finset.mem_powersetCard.mp hP2 with ⟨hPsub, hPcard⟩
      rcases Finset.card_eq_two.mp hPcard with ⟨a, b, hab, rfl⟩
      have ha : a ∈ G.edgeFinset := hPsub (by simp)
      have hb : b ∈ G.edgeFinset := hPsub (by simp)
      have hdisj_ab : Disjoint a.toFinset b.toFinset := hPdisj a (by simp) b (by simp) hab
      have heq_set : {p ∈ O | ({p.1, p.2} : Finset (Sym2 V)) = {a, b}} = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [O, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hpair⟩
          have hx : x ∈ ({a, b} : Finset (Sym2 V)) := by rw [← hpair]; simp
          have hy : y ∈ ({a, b} : Finset (Sym2 V)) := by rw [← hpair]; simp
          have hxy : x ≠ y := by
            intro rfl
            have hcards := congrArg Finset.card hpair
            simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton,
              Finset.card_pair hab] at hcards
            omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
          · exact absurd rfl hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨ha, hb⟩, hdisj_ab⟩, rfl⟩
          · exact ⟨⟨⟨hb, ha⟩, hdisj_ab.symm⟩, Finset.pair_comm _ _⟩
      rw [heq_set, Finset.card_pair]
      intro h; injection h with h1 _; exact hab h1
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Count `O` by fibers over the first edge `e₁ ∈ G.edgeFinset`.
  have hO_sum : (#O : ℤ) = ∑ e₁ ∈ G.edgeFinset,
      ((#G.edgeFinset : ℤ) + 1 - ∑ w ∈ e₁.toFinset, (G.degree w : ℤ)) := by
    have hO_nat : #O = ∑ e₁ ∈ G.edgeFinset,
        #{e₂ ∈ G.edgeFinset | Disjoint e₁.toFinset e₂.toFinset} := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [hO_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e₁ he₁ => ?_
    induction e₁ using Sym2.ind with
    | h u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he₁
      have huv : u ≠ v := hadj.ne
      rw [Sym2.toFinset_mk_eq, Finset.sum_pair huv]
      -- Edges NOT disjoint from `{u, v}` are precisely `G.incidenceFinset u ∪ G.incidenceFinset v`.
      let incUV := G.incidenceFinset u ∪ G.incidenceFinset v
      have hinc_sub : incUV ⊆ G.edgeFinset :=
        Finset.union_subset (G.incidenceFinset_subset u) (G.incidenceFinset_subset v)
      have hpart_edge : {e₂ ∈ G.edgeFinset | Disjoint ({u, v} : Finset V) e₂.toFinset} =
          G.edgeFinset \ incUV := by
        ext e₂
        simp only [incUV, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
          G.incidenceFinset_eq_filter]
        refine ⟨fun ⟨he₂, hdisj⟩ => ⟨he₂, ?_⟩, fun ⟨he₂, hnot⟩ => ⟨he₂, ?_⟩⟩
        · rintro (⟨_, hu⟩ | ⟨_, hv⟩)
          · exact Finset.disjoint_left.mp hdisj (by simp) (Sym2.mem_toFinset.mpr hu)
          · exact Finset.disjoint_left.mp hdisj (by simp) (Sym2.mem_toFinset.mpr hv)
        · rw [Finset.disjoint_left]
          intro z hz he₂z
          rw [Sym2.mem_toFinset] at he₂z
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hnot (Or.inl ⟨he₂, he₂z⟩)
          · exact hnot (Or.inr ⟨he₂, he₂z⟩)
      have hinter : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
        ext e₂
        simp only [Finset.mem_inter, G.incidenceFinset_eq_filter, Finset.mem_filter,
          Finset.mem_singleton]
        refine ⟨fun ⟨⟨_, hu⟩, ⟨_, hv⟩⟩ => ?_, fun h => ?_⟩
        · induction e₂ using Sym2.ind with
          | h a b =>
            simp only [Sym2.mem_iff] at hu hv
            rw [Sym2.eq_iff]
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact absurd rfl huv
            · left; exact ⟨rfl, rfl⟩
            · right; exact ⟨rfl, rfl⟩
            · exact absurd rfl huv
        · subst h
          exact ⟨⟨he₁, Sym2.mem_mk_left u v⟩, ⟨he₁, Sym2.mem_mk_right u v⟩⟩
      have hcard_inc : #incUV + 1 = G.degree u + G.degree v := by
        have h := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
        rw [hinter, Finset.card_singleton, G.card_incidenceFinset_eq_degree,
          G.card_incidenceFinset_eq_degree] at h
        exact h
      have hcard_le : #incUV ≤ #G.edgeFinset := Finset.card_le_card hinc_sub
      rw [hpart_edge, Finset.card_sdiff_of_subset hinc_sub, Nat.cast_sub hcard_le]
      omega
  -- Swap the double sum `∑ e₁ ∈ G.edgeFinset, ∑ w ∈ e₁.toFinset, d(w) = ∑ w, d(w)^2`.
  have hdouble : (∑ e₁ ∈ G.edgeFinset, ∑ w ∈ e₁.toFinset, (G.degree w : ℤ)) =
      ∑ w : V, (G.degree w : ℤ) ^ 2 := by
    have h1 : ∀ e₁ ∈ G.edgeFinset,
        (∑ w ∈ e₁.toFinset, (G.degree w : ℤ)) =
          ∑ w : V, if w ∈ e₁ then (G.degree w : ℤ) else 0 := by
      intro e₁ _
      rw [← Finset.sum_filter]
      congr 1
      ext w
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_filter, ← G.incidenceFinset_eq_filter, Finset.sum_const,
      G.card_incidenceFinset_eq_degree, nsmul_eq_mul, sq]
  have hcast : 2 * (disjointEdgePairs G : ℤ) = (#O : ℤ) := by
    rw [disjointEdgePairs_def]
    exact_mod_cast h2U.symm
  rw [hcast, hO_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hdouble]

/-! ### Six-vertex `P_6`-free degree-square bound -/

/-- Explicit vertex enumeration sorting the degrees of `G` in nondecreasing order on `6` vertices.
-/
lemma exists_degreeSortEquiv6 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6) :
    ∃ π6 : Fin 6 ≃ V,
      Monotone (fun i => G.degree (π6 i)) ∧
        sortedDegrees G = List.ofFn (fun i => G.degree (π6 i)) := by
  let e₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f : Fin (Fintype.card V) → ℕ := fun i => G.degree (e₀ i)
  let π : Fin (Fintype.card V) ≃ V := (Tuple.sort f).trans e₀
  have hmono : Monotone (fun i => G.degree (π i)) := Tuple.monotone_sort f
  have hsort : sortedDegrees G = List.ofFn (fun i => G.degree (π i)) := by
    have hperm : (sortedDegrees G).Perm (List.ofFn (fun i => G.degree (π i))) := by
      rw [← Multiset.coe_eq_coe, sortedDegrees_def, Multiset.sort_eq]
      have h1 : (↑(List.ofFn (fun i => G.degree (π i))) : Multiset ℕ) =
          (Finset.univ : Finset (Fin (Fintype.card V))).val.map (fun i => G.degree (π i)) := by
        have hfin : (Finset.univ : Finset (Fin (Fintype.card V))).val =
            ↑(List.finRange (Fintype.card V)) := rfl
        rw [hfin, Multiset.map_coe, List.ofFn_eq_map]
      rw [h1]
      have hmap : (Finset.univ : Finset (Fin (Fintype.card V))).map π.toEmbedding =
          Finset.univ := by
        ext x; simp
      rw [← hmap, Finset.map_val, Multiset.map_map]
      rfl
    exact hperm.eq_of_pairwise' (sorted_sortedDegrees G) hmono.sortedLE_ofFn.pairwise
  let π6 : Fin 6 ≃ V := (finCongr hV.symm).trans π
  refine ⟨π6, fun i j hij => hmono (by simpa [π6] using hij), ?_⟩
  rw [hsort]
  apply List.ext_getElem
  · simp [hV]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn]
    congr 1

/-- Explicit 6-vertex path builder: if `f : Fin 6 → V` is an injection onto a 6-element type `V`
with consecutive adjacencies, then `G` admits a canonical Mathlib Hamiltonian walk. -/
lemma hasHamiltonPath_of_six_verts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hV : Fintype.card V = 6) (f : Fin 6 → V) (hfinj : Function.Injective f)
    (h01 : G.Adj (f 0) (f 1)) (h12 : G.Adj (f 1) (f 2)) (h23 : G.Adj (f 2) (f 3))
    (h34 : G.Adj (f 3) (f 4)) (h45 : G.Adj (f 4) (f 5)) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  rw [exists_isHamiltonian_walk_iff_equiv_fin (by omega)]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hV]⟩
  let φ : Fin (Fintype.card V) ≃ V := (finCongr hV).trans (Equiv.ofBijective f hbij)
  refine ⟨φ, fun i hi => ?_⟩
  rw [hV] at hi
  change G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)
  match i with
  | 0 => exact h01
  | 1 => exact h12
  | 2 => exact h23
  | 3 => exact h34
  | 4 => exact h45
  | n + 5 => omega

/-- **Six-vertex minimum-degree-2 structure lemma**: if `G` is a simple graph on `6` vertices with
no Hamiltonian path and minimum degree `≥ 2`, then either `G` is a vertex-disjoint union of two
triangles (`#A = 3`) or `G` contains a vertex of degree at least `4`. -/
lemma exists_two_triangles_or_degree_ge_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6)
    (hnoP6 : ¬ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian) (hmin : ∀ v : V, 2 ≤ G.degree v) :
    (∃ A : Finset V, #A = 3 ∧ ∀ x y : V, G.Adj x y ↔ x ≠ y ∧ (x ∈ A ↔ y ∈ A)) ∨
      ∃ u : V, 4 ≤ G.degree u := by
  classical
  -- Case 1: there is a nonempty proper `Adj`-closed subset `A ⊂ univ` (disconnected case).
  by_cases hconn : ∃ A : Finset V, A.Nonempty ∧ A ≠ Finset.univ ∧
      ∀ x ∈ A, ∀ y, y ∉ A → ¬ G.Adj x y
  · left
    rcases hconn with ⟨A, ⟨a₀, ha₀⟩, hAne, hAclosed⟩
    have hBne : (Finset.univ \ A).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hAne (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
    rcases hBne with ⟨b₀, hb₀⟩
    have hb₀_not : b₀ ∉ A := (Finset.mem_sdiff.mp hb₀).2
    have hsub_A : ∀ x ∈ A, G.neighborFinset x ⊆ A \ {x} := by
      intro x hx z hz
      have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hz
      refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr hxz.ne.symm⟩
      by_contra hzA
      exact hAclosed x hx z hzA hxz
    have hsub_B : ∀ y, y ∉ A → G.neighborFinset y ⊆ (Finset.univ \ A) \ {y} := by
      intro y hy z hz
      have hyz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).mp hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.notMem_singleton.mpr hyz.ne.symm⟩
      intro hzA
      exact hAclosed z hzA y hy hyz.symm
    have hcardA_ge : 3 ≤ #A := by
      have h1 := Finset.card_le_card (hsub_A a₀ ha₀)
      have h2 := hmin a₀
      rw [G.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset (by simp [ha₀]),
        Finset.card_singleton] at h1
      omega
    have hcardB_ge : 3 ≤ #(Finset.univ \ A) := by
      have h1 := Finset.card_le_card (hsub_B b₀ hb₀_not)
      have h2 := hmin b₀
      have hb₀_mem : ({b₀} : Finset V) ⊆ Finset.univ \ A := by simp [hb₀_not]
      rw [G.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset hb₀_mem,
        Finset.card_singleton] at h1
      omega
    have hsum_AB : #A + #(Finset.univ \ A) = 6 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV]
      have hle : #A ≤ 6 := hV ▸ Finset.card_le_univ A
      omega
    have hcardA : #A = 3 := by omega
    have hcardB : #(Finset.univ \ A) = 3 := by omega
    refine ⟨A, hcardA, fun x y => ?_⟩
    by_cases hx : x ∈ A
    · have hN_eq : G.neighborFinset x = A \ {x} := by
        apply Finset.eq_of_subset_of_card_le (hsub_A x hx)
        rw [Finset.card_sdiff_of_subset (by simp [hx]), Finset.card_singleton, hcardA,
          G.card_neighborFinset_eq_degree]
        exact hmin x
      rw [← SimpleGraph.mem_neighborFinset, hN_eq, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun ⟨hy, hyx⟩ => ⟨Ne.symm hyx, by simp [hx, hy]⟩,
        fun ⟨hxy, hiff⟩ => ⟨hiff.mp hx, Ne.symm hxy⟩⟩
    · have hN_eq : G.neighborFinset x = (Finset.univ \ A) \ {x} := by
        apply Finset.eq_of_subset_of_card_le (hsub_B x hx)
        have hx_mem : ({x} : Finset V) ⊆ Finset.univ \ A := by simp [hx]
        rw [Finset.card_sdiff_of_subset hx_mem, Finset.card_singleton, hcardB,
          G.card_neighborFinset_eq_degree]
        exact hmin x
      rw [← SimpleGraph.mem_neighborFinset, hN_eq, Finset.mem_sdiff, Finset.mem_sdiff,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, hy⟩, hyx⟩ => ⟨Ne.symm hyx, by simp [hx, hy]⟩,
        fun ⟨hxy, hiff⟩ => ⟨⟨Finset.mem_univ y, fun hyA => hx (hiff.mpr hyA)⟩, Ne.symm hxy⟩⟩
  · -- Case 2: `G` is connected; take a longest path `w : Fin t → V` (`1 ≤ t ≤ 5`).
    right
    push Not at hconn
    let hasPath (t : ℕ) : Prop :=
      ∃ w : Fin t → V, Function.Injective w ∧
        ∀ j : ℕ, (hj : j + 1 < t) → G.Adj (w ⟨j, by omega⟩) (w ⟨j + 1, hj⟩)
    have hno6 : ¬ hasPath 6 := by
      rintro ⟨w, hwinj, hwadj⟩
      have hbij : Function.Bijective w :=
        (Fintype.bijective_iff_injective_and_card w).mpr ⟨hwinj, by rw [Fintype.card_fin, hV]⟩
      exact hnoP6 <| (exists_isHamiltonian_walk_iff_equiv_fin (by omega)).mpr
        ⟨(finCongr hV).trans (Equiv.ofBijective w hbij), fun i hi => by
          rw [hV] at hi; exact hwadj i hi⟩
    have h1 : hasPath 1 := by
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      exact ⟨fun _ => Classical.arbitrary V, Function.injective_of_subsingleton _,
        fun j hj => by omega⟩
    let lengths : Finset ℕ := (Finset.Icc 1 5).filter hasPath
    have hlen_ne : lengths.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨by simp, h1⟩⟩
    obtain ⟨t, ht_mem, ht_max⟩ := Finset.exists_max_image lengths id hlen_ne
    rcases Finset.mem_filter.mp ht_mem with ⟨ht_icc, w, hwinj, hwadj⟩
    rcases Finset.mem_Icc.mp ht_icc with ⟨ht1, ht5⟩
    have hnot_succ : ¬ hasPath (t + 1) := by
      intro hsucc
      by_cases ht_eq5 : t = 5
      · subst ht_eq5; exact hno6 hsucc
      · have hmem : t + 1 ∈ lengths :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsucc⟩
        have := ht_max (t + 1) hmem
        dsimp at this
        omega
    let P : Finset V := Finset.univ.image w
    have hP_card : #P = t := by
      rw [Finset.card_image_of_injective _ hwinj, Finset.card_fin]
    -- Extending a `t`-path `f` at the front by a fresh vertex `z ∉ P` adjacent to `f 0`.
    have hcons_no : ∀ (f : Fin t → V), Function.Injective f →
        (∀ j : ℕ, (hj : j + 1 < t) → G.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩)) →
        (Finset.univ.image f = P) → ∀ z, z ∉ P → ¬ G.Adj z (f ⟨0, by omega⟩) := by
      intro f hfinj hfadj hfimg z hzP hzf
      apply hnot_succ
      let w' : Fin (t + 1) → V := fun k => Fin.cases z f k
      have hw'inj : Function.Injective w' := by
        intro a b hab
        induction a using Fin.cases with
        | zero =>
          induction b using Fin.cases with
          | zero => rfl
          | succ b' =>
            exfalso
            have hmem : f b' ∈ P := hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ b')
            have heq : z = f b' := by simpa [w'] using hab
            exact hzP (heq ▸ hmem)
        | succ a' =>
          induction b using Fin.cases with
          | zero =>
            exfalso
            have hmem : f a' ∈ P := hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ a')
            have heq : f a' = z := by simpa [w'] using hab
            exact hzP (heq.symm ▸ hmem)
          | succ b' =>
            have heq : f a' = f b' := by simpa [w'] using hab
            exact congrArg Fin.succ (hfinj heq)
      refine ⟨w', hw'inj, fun j hj => ?_⟩
      cases j with
      | zero =>
        change G.Adj (w' 0) (w' (Fin.succ ⟨0, by omega⟩))
        simpa [w'] using hzf
      | succ j' =>
        have hj' : j' + 1 < t := by omega
        change G.Adj (w' (Fin.succ ⟨j', by omega⟩)) (w' (Fin.succ ⟨j' + 1, hj'⟩))
        simpa [w'] using hfadj j' hj'
    -- All neighbors of `w 0` and `w (t - 1)` belong to `P`.
    have hN0_sub : G.neighborFinset (w ⟨0, by omega⟩) ⊆ P := by
      intro z hz
      by_contra hzP
      have hzw : G.Adj z (w ⟨0, by omega⟩) := ((SimpleGraph.mem_neighborFinset G _ _).mp hz).symm
      exact hcons_no w hwinj hwadj rfl z hzP hzw
    have hNt_sub : G.neighborFinset (w ⟨t - 1, by omega⟩) ⊆ P := by
      intro z hz
      by_contra hzP
      have hzw : G.Adj (w ⟨t - 1, by omega⟩) z := (SimpleGraph.mem_neighborFinset G _ _).mp hz
      let wRev : Fin t → V := fun k => w ⟨t - 1 - k.1, by omega⟩
      have hwRev_inj : Function.Injective wRev := by
        intro a b hab
        have h' := hwinj hab
        rw [Fin.ext_iff] at h'
        dsimp at h'
        have ha := a.2; have hb := b.2
        ext; omega
      have hwRev_adj : ∀ j : ℕ, (hj : j + 1 < t) →
          G.Adj (wRev ⟨j, by omega⟩) (wRev ⟨j + 1, hj⟩) := by
        intro j hj
        have hstep := hwadj (t - 1 - (j + 1)) (by omega)
        have heq2 : (⟨t - 1 - (j + 1) + 1, by omega⟩ : Fin t) = ⟨t - 1 - j, by omega⟩ := by
          ext; dsimp; omega
        change G.Adj (w ⟨t - 1 - j, by omega⟩) (w ⟨t - 1 - (j + 1), by omega⟩)
        rw [← heq2]
        exact hstep.symm
      have hwRev_img : Finset.univ.image wRev = P := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
          exact Finset.mem_image_of_mem w (Finset.mem_univ _)
        · rw [Finset.card_image_of_injective _ hwRev_inj, Finset.card_fin, hP_card]
      have hzw' : G.Adj z (wRev ⟨0, by omega⟩) := by
        change G.Adj z (w ⟨t - 1 - 0, by omega⟩)
        simpa [Nat.sub_zero] using hzw.symm
      exact hcons_no wRev hwRev_inj hwRev_adj hwRev_img z hzP hzw'
    have ht3 : 3 ≤ t := by
      have h1 : G.neighborFinset (w ⟨0, by omega⟩) ⊆ P \ {w ⟨0, by omega⟩} := by
        intro z hz
        exact Finset.mem_sdiff.mpr ⟨hN0_sub hz,
          Finset.notMem_singleton.mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hz).ne.symm⟩
      have h2 := Finset.card_le_card h1
      have h0P : ({w ⟨0, by omega⟩} : Finset V) ⊆ P := by
        simp [P, Finset.mem_image_of_mem w (Finset.mem_univ _)]
      rw [G.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset h0P,
        Finset.card_singleton, hP_card] at h2
      have := hmin (w ⟨0, by omega⟩)
      omega
    -- Crossing chords on `w` produce a `t`-cycle on `P`, contradicting maximality via `hconn`.
    let A : Finset (Fin (t - 1)) :=
      Finset.univ.filter fun i => G.Adj (w ⟨0, by omega⟩) (w ⟨i.1 + 1, by omega⟩)
    let B : Finset (Fin (t - 1)) :=
      Finset.univ.filter fun i => G.Adj (w ⟨t - 1, by omega⟩) (w ⟨i.1, by omega⟩)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
      have hi_lt : i.1 < t - 1 := i.2
      let τ : Fin t → Fin t := fun k =>
        if h : k.1 ≤ i.1 then k else ⟨t + i.1 - k.1, by have := k.2; omega⟩
      have hτ_inv : Function.Involutive τ := by
        intro k
        have hk_lt : k.1 < t := k.2
        dsimp [τ]
        by_cases h1 : k.1 ≤ i.1
        · rw [dite_eq_left h1, dite_eq_left h1]
        · rw [dite_eq_right h1]
          have hgt : ¬ (⟨t + i.1 - k.1, by omega⟩ : Fin t).1 ≤ i.1 := by dsimp; omega
          rw [dite_eq_right hgt]
          ext; dsimp; omega
      let c : Fin t → V := w ∘ τ
      have hcinj : Function.Injective c := hwinj.comp hτ_inv.injective
      have hcadj : ∀ k : Fin t, G.Adj (c k) (c ⟨(k.1 + 1) % t, Nat.mod_lt _ (by omega)⟩) := by
        intro k
        have hk_lt : k.1 < t := k.2
        let k' : Fin t := ⟨(k.1 + 1) % t, Nat.mod_lt _ (by omega)⟩
        dsimp [c, Function.comp]
        by_cases hk1 : k.1 < i.1
        · have hk' : k'.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hτ1 : τ k = ⟨k.1, k.2⟩ := by dsimp [τ]; exact dite_eq_left (by omega)
          have hτ2 : τ k' = ⟨k.1 + 1, by omega⟩ := by
            dsimp [τ]
            rw [dite_eq_left (by rw [hk']; omega)]
            ext; exact hk'
          rw [hτ1, hτ2]
          exact hwadj k.1 (by omega)
        · by_cases hk2 : k.1 = i.1
          · have hk' : k'.1 = i.1 + 1 := by
              dsimp [k']; rw [hk2]; exact Nat.mod_eq_of_lt (by omega)
            have hτ1 : τ k = ⟨i.1, by omega⟩ := by
              dsimp [τ]; rw [dite_eq_left (by omega)]; ext; exact hk2
            have hτ2 : τ k' = ⟨t - 1, by omega⟩ := by
              dsimp [τ]
              rw [dite_eq_right (by rw [hk']; omega)]
              ext; dsimp; rw [hk']; omega
            rw [hτ1, hτ2]
            exact hiB.symm
          · by_cases hk3 : k.1 + 1 < t
            · have hk' : k'.1 = k.1 + 1 := Nat.mod_eq_of_lt hk3
              have hτ1 : τ k = ⟨t + i.1 - k.1, by omega⟩ := by
                dsimp [τ]; exact dite_eq_right (by omega)
              have hτ2 : τ k' = ⟨t + i.1 - (k.1 + 1), by omega⟩ := by
                dsimp [τ]
                rw [dite_eq_right (by rw [hk']; omega)]
                ext; dsimp; rw [hk']
              rw [hτ1, hτ2]
              have hstep := hwadj (t + i.1 - (k.1 + 1)) (by omega)
              have heq1 : (⟨t + i.1 - (k.1 + 1) + 1, by omega⟩ : Fin t) =
                  ⟨t + i.1 - k.1, by omega⟩ := by ext; dsimp; omega
              rw [heq1] at hstep
              exact hstep.symm
            · have hk_top : k.1 = t - 1 := by omega
              have hk' : k' = ⟨0, by omega⟩ := by
                ext; dsimp [k']; rw [show k.1 + 1 = t by omega, Nat.mod_self]
              have hτ1 : τ k = ⟨i.1 + 1, by omega⟩ := by
                dsimp [τ]
                rw [dite_eq_right (by omega)]
                ext; dsimp; omega
              have hτ2 : τ k' = ⟨0, by omega⟩ := by
                rw [hk']; exact dite_eq_left (Nat.zero_le i.1)
              rw [hτ1, hτ2]
              exact hiA.symm
      have hP_ne_univ : P ≠ Finset.univ := by
        intro heq
        have := congrArg Finset.card heq
        rw [hP_card, Finset.card_univ, hV] at this
        omega
      have hP_nonempty : P.Nonempty := ⟨w ⟨0, by omega⟩, Finset.mem_image_of_mem _ (by simp)⟩
      obtain ⟨p, hpP, z, hzP, hpz⟩ := hconn P hP_nonempty hP_ne_univ
      have hc_img : Finset.univ.image c = P := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
          exact Finset.mem_image_of_mem w (Finset.mem_univ (τ k))
        · rw [Finset.card_image_of_injective _ hcinj, Finset.card_fin, hP_card]
      rw [← hc_img, Finset.mem_image] at hpP
      rcases hpP with ⟨k₀, _, rfl⟩
      let cRot : Fin t → V := fun j => c ⟨(k₀.1 + j.1) % t, Nat.mod_lt _ (by omega)⟩
      have hcRot_inj : Function.Injective cRot := by
        intro j₁ j₂ h
        have h' := hcinj h
        rw [Fin.ext_iff] at h'
        dsimp at h'
        have hj₁ := j₁.2; have hj₂ := j₂.2; have hk₀ := k₀.2
        have hmod_eq : ∀ a : ℕ, a < 2 * t → a % t = if a < t then a else a - t := by
          intro a ha
          split_ifs with hl
          · exact Nat.mod_eq_of_lt hl
          · have h1 : a = (a - t) + t := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_eq _ (by omega), hmod_eq _ (by omega)] at h'
        split_ifs at h' <;> ext <;> omega
      have hcRot_adj : ∀ j : ℕ, (hj : j + 1 < t) →
          G.Adj (cRot ⟨j, by omega⟩) (cRot ⟨j + 1, hj⟩) := by
        intro j hj
        change G.Adj (c ⟨(k₀.1 + j) % t, _⟩) (c ⟨(k₀.1 + (j + 1)) % t, _⟩)
        have hc_step := hcadj ⟨(k₀.1 + j) % t, Nat.mod_lt _ (by omega)⟩
        have hmod : ((k₀.1 + j) % t + 1) % t = (k₀.1 + (j + 1)) % t := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        convert hc_step using 2
        ext; exact hmod.symm
      have hcRot_img : Finset.univ.image cRot = P := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          rw [← hc_img]
          exact Finset.mem_image_of_mem c (Finset.mem_univ _)
        · rw [Finset.card_image_of_injective _ hcRot_inj, Finset.card_fin, hP_card]
      have hzp : G.Adj z (cRot ⟨0, by omega⟩) := by
        change G.Adj z (c ⟨(k₀.1 + 0) % t, _⟩)
        have hk : (⟨(k₀.1 + 0) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = k₀ := by
          ext; simp [Nat.mod_eq_of_lt k₀.2]
        rw [hk]
        exact hpz.symm
      exact hcons_no cRot hcRot_inj hcRot_adj hcRot_img z hzP hzp
    have hcardA : #A = G.degree (w ⟨0, by omega⟩) := by
      refine Finset.card_bij (fun i _ => w ⟨i.1 + 1, by omega⟩) (fun i hi => ?_)
        (fun i₁ _ i₂ _ h => ?_) (fun z hz => ?_)
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr hi
      · have := hwinj h; ext; simp only [Fin.ext_iff] at this; omega
      · rcases Finset.mem_image.mp (hN0_sub hz) with ⟨k, _, rfl⟩
        have hadj : G.Adj (w ⟨0, by omega⟩) (w k) := (SimpleGraph.mem_neighborFinset G _ _).mp hz
        have hk0 : k.1 ≠ 0 := by
          intro h0
          have hk_eq : k = ⟨0, by omega⟩ := Fin.ext h0
          exact G.loopless.irrefl _ (hk_eq ▸ hadj)
        have hk_lt : k.1 < t := k.2
        have hk1_lt : k.1 - 1 < t - 1 := by omega
        have hk_add : k.1 - 1 + 1 = k.1 := by omega
        refine ⟨⟨k.1 - 1, hk1_lt⟩, ?_, ?_⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨(⟨k.1 - 1, hk1_lt⟩ : Fin (t - 1)).1 + 1, by omega⟩ : Fin t) = k := by
            ext; exact hk_add
          change G.Adj (w ⟨0, by omega⟩) (w ⟨(⟨k.1 - 1, hk1_lt⟩ : Fin (t - 1)).1 + 1, by omega⟩)
          rw [heq]
          exact hadj
        · congr 1; ext; exact hk_add
    have hcardB : #B = G.degree (w ⟨t - 1, by omega⟩) := by
      refine Finset.card_bij (fun i _ => w ⟨i.1, by omega⟩) (fun i hi => ?_)
        (fun i₁ _ i₂ _ h => ?_) (fun z hz => ?_)
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr hi
      · have := hwinj h; ext; simp only [Fin.ext_iff] at this; exact this
      · rcases Finset.mem_image.mp (hNt_sub hz) with ⟨k, _, rfl⟩
        have hadj : G.Adj (w ⟨t - 1, by omega⟩) (w k) :=
          (SimpleGraph.mem_neighborFinset G _ _).mp hz
        have hk_lt : k.1 < t - 1 := by
          by_contra! hge
          have hk_lt' : k.1 < t := k.2
          have hk_eq : k = ⟨t - 1, by omega⟩ := by ext; dsimp; omega
          exact G.loopless.irrefl _ (hk_eq ▸ hadj)
        exact ⟨⟨k.1, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    have ht_eq5 : t = 5 := by
      have h1 := hmin (w ⟨0, by omega⟩)
      have h2 := hmin (w ⟨t - 1, by omega⟩)
      have hsum : #A + #B ≤ t - 1 := by
        calc #A + #B = #(A ∪ B) := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ #(Finset.univ : Finset (Fin (t - 1))) := Finset.card_le_card (Finset.subset_univ _)
          _ = t - 1 := by simp
      rw [hcardA, hcardB] at hsum
      omega
    subst ht_eq5
    -- Now `w : Fin 5 → V` is a 5-vertex path `w 0 - w 1 - w 2 - w 3 - w 4` and `#(univ \ P) = 1`.
    have hcard_rem : #(Finset.univ \ P) = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hP_card]
    rcases Finset.card_eq_one.mp hcard_rem with ⟨x, hx_rem⟩
    have hx_notP : x ∉ P := by
      have : x ∈ Finset.univ \ P := by rw [hx_rem]; simp
      exact (Finset.mem_sdiff.mp this).2
    have hx_ne : ∀ i : Fin 5, x ≠ w i := fun i h =>
      hx_notP (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ i))
    have huniv_mem : ∀ z : V, z = x ∨ ∃ i : Fin 5, z = w i := by
      intro z
      by_cases hzP : z ∈ P
      · right; rcases Finset.mem_image.mp hzP with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
      · left; have : z ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzP⟩
        rwa [hx_rem, Finset.mem_singleton] at this
    -- Helper to verify injectivity of 6-tuples formed by a permutation of `x, w 0 .. w 4`.
    have mk_inj : ∀ (g : Fin 6 → Option (Fin 5)), Function.Injective g →
        Function.Injective (fun k : Fin 6 => match g k with | none => x | some i => w i) := by
      intro g hginj a b hab
      dsimp at hab
      cases ha : g a with
      | none =>
        cases hb : g b with
        | none => exact hginj (ha.trans hb.symm)
        | some j => rw [ha, hb] at hab; exact absurd hab (hx_ne j)
      | some i =>
        cases hb : g b with
        | none => rw [ha, hb] at hab; exact absurd hab.symm (hx_ne i)
        | some j =>
          rw [ha, hb] at hab
          exact hginj (ha.trans ((congrArg some (hwinj hab)).trans hb.symm))
    have hw01 : G.Adj (w 0) (w 1) := hwadj 0 (by omega)
    have hw12 : G.Adj (w 1) (w 2) := hwadj 1 (by omega)
    have hw23 : G.Adj (w 2) (w 3) := hwadj 2 (by omega)
    have hw34 : G.Adj (w 3) (w 4) := hwadj 3 (by omega)
    have hnot_x0 : ¬ G.Adj x (w 0) := fun h => hnoP6 <|
      hasHamiltonPath_of_six_verts hV
        (fun k => match ![none, some 0, some 1, some 2, some 3, some 4] k with
          | none => x | some i => w i)
        (mk_inj _ (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢))
        h hw01 hw12 hw23 hw34
    have hnot_x4 : ¬ G.Adj x (w 4) := fun h => hnoP6 <|
      hasHamiltonPath_of_six_verts hV
        (fun k => match ![some 0, some 1, some 2, some 3, some 4, none] k with
          | none => x | some i => w i)
        (mk_inj _ (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢))
        hw01 hw12 hw23 hw34 h.symm
    have hnot_x12 : ¬ (G.Adj x (w 1) ∧ G.Adj x (w 2)) := fun ⟨h1, h2⟩ => hnoP6 <|
      hasHamiltonPath_of_six_verts hV
        (fun k => match ![some 0, some 1, none, some 2, some 3, some 4] k with
          | none => x | some i => w i)
        (mk_inj _ (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢))
        hw01 h1.symm h2 hw23 hw34
    have hnot_x23 : ¬ (G.Adj x (w 2) ∧ G.Adj x (w 3)) := fun ⟨h2, h3⟩ => hnoP6 <|
      hasHamiltonPath_of_six_verts hV
        (fun k => match ![some 0, some 1, some 2, none, some 3, some 4] k with
          | none => x | some i => w i)
        (mk_inj _ (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢))
        hw01 hw12 h2.symm h3 hw34
    have hnot_x2 : ¬ G.Adj x (w 2) := by
      intro hx2
      have hsub : G.neighborFinset x ⊆ {w 2} := by
        intro z hz
        have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hz
        rcases huniv_mem z with rfl | ⟨i, rfl⟩
        · exact absurd hxz (G.loopless.irrefl _)
        · fin_cases i
          · exact absurd hxz hnot_x0
          · exact absurd ⟨hxz, hx2⟩ hnot_x12
          · simp
          · exact absurd ⟨hx2, hxz⟩ hnot_x23
          · exact absurd hxz hnot_x4
      have h1 := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, Finset.card_singleton] at h1
      have h2 := hmin x
      omega
    have hx_sub : G.neighborFinset x ⊆ {w 1, w 3} := by
      intro z hz
      have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hz
      rcases huniv_mem z with rfl | ⟨i, rfl⟩
      · exact absurd hxz (G.loopless.irrefl _)
      · fin_cases i
        · exact absurd hxz hnot_x0
        · simp
        · exact absurd hxz hnot_x2
        · simp
        · exact absurd hxz hnot_x4
    have hx_eq : G.neighborFinset x = {w 1, w 3} := by
      apply Finset.eq_of_subset_of_card_le hx_sub
      rw [Finset.card_pair (fun h => by have := hwinj h; simp at this),
        G.card_neighborFinset_eq_degree]
      exact hmin x
    have hx1 : G.Adj x (w 1) := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hx_eq]; simp)
    have hx3 : G.Adj x (w 3) := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hx_eq]; simp)
    -- Forbidden chords on `{w 0, w 2, w 4}` from `N(x) = {w 1, w 3}`.
    have hnot_04 : ¬ G.Adj (w 0) (w 4) := fun h => hnoP6 <|
      hasHamiltonPath_of_six_verts hV
        (fun k => match ![none, some 1, some 0, some 4, some 3, some 2] k with
          | none => x | some i => w i)
        (mk_inj _ (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢))
        hx1 hw01.symm h hw34.symm hw23.symm
    have hnot_24 : ¬ G.Adj (w 2) (w 4) := fun h => hnoP6 <|
      hasHamiltonPath_of_six_verts hV
        (fun k => match ![some 0, some 1, none, some 3, some 4, some 2] k with
          | none => x | some i => w i)
        (mk_inj _ (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢))
        hw01 hx1.symm hx3 hw34 h.symm
    -- Hence `G.neighborFinset (w 4) ⊆ {w 1, w 3}`, forcing chord `G.Adj (w 4) (w 1)`.
    have hw4_sub : G.neighborFinset (w 4) ⊆ {w 1, w 3} := by
      intro z hz
      have h4z : G.Adj (w 4) z := (SimpleGraph.mem_neighborFinset G (w 4) z).mp hz
      rcases huniv_mem z with rfl | ⟨i, rfl⟩
      · exact absurd h4z.symm hnot_x4
      · fin_cases i
        · exact absurd h4z.symm hnot_04
        · simp
        · exact absurd h4z.symm hnot_24
        · simp
        · exact absurd h4z (G.loopless.irrefl _)
    have hw4_eq : G.neighborFinset (w 4) = {w 1, w 3} := by
      apply Finset.eq_of_subset_of_card_le hw4_sub
      rw [Finset.card_pair (fun h => by have := hwinj h; simp at this),
        G.card_neighborFinset_eq_degree]
      exact hmin (w 4)
    have hw41 : G.Adj (w 4) (w 1) :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hw4_eq]; simp)
    -- Therefore `w 1` has at least 4 distinct neighbors `{w 0, w 2, w 4, x}`.
    refine ⟨w 1, ?_⟩
    let S : Finset V := {w 0, w 2, w 4, x}
    have hS_sub : S ⊆ G.neighborFinset (w 1) := by
      intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl | rfl
      · exact hw01.symm
      · exact hw12
      · exact hw41.symm
      · exact hx1.symm
    have hS_card : #S = 4 := by
      have h02 : w 0 ≠ w 2 := fun h => by have := hwinj h; simp at this
      have h04 : w 0 ≠ w 4 := fun h => by have := hwinj h; simp at this
      have h24 : w 2 ≠ w 4 := fun h => by have := hwinj h; simp at this
      rw [Finset.card_insert_of_notMem (by simp [h02, h04, (hx_ne 0).symm]),
        Finset.card_insert_of_notMem (by simp [h24, (hx_ne 2).symm]),
        Finset.card_pair (hx_ne 4).symm]
    calc 4 = #S := hS_card.symm
      _ ≤ #(G.neighborFinset (w 1)) := Finset.card_le_card hS_sub
      _ = G.degree (w 1) := G.card_neighborFinset_eq_degree _

/-- Arithmetic dichotomy for any `P_6`-free six-vertex graph: extracting failure of
`hasHamiltonPath_of_chvatal_six` at `k ∈ {1, 2, 3}` for the sorted integer degrees `d`. -/
lemma chvatal_failure_six {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6)
    (hnoP6 : ¬ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian) {π6 : Fin 6 ≃ V}
    (hsort : sortedDegrees G = List.ofFn (fun i => G.degree (π6 i))) :
    let d : Fin 6 → ℤ := fun i => (G.degree (π6 i) : ℤ)
    (d 0 = 0 ∧ d 5 ≤ 4) ∨ (d 1 ≤ 1 ∧ d 4 ≤ 3) ∨ (d 2 ≤ 2 ∧ d 3 ≤ 2) := by
  intro d
  by_contra! hall
  apply hnoP6
  refine hasHamiltonPath_of_chvatal_six G hV fun k hk1 hk3 => ?_
  have hget : ∀ idx : Fin 6,
      (sortedDegrees G)[idx.1]'(by rw [length_sortedDegrees]; omega) = G.degree (π6 idx) := by
    intro idx
    have heq : (sortedDegrees G)[idx.1]'(by rw [length_sortedDegrees]; omega) =
        (List.ofFn (fun i => G.degree (π6 i)))[idx.1]'(by simp) := by
      congr 1
    rw [heq, List.getElem_ofFn]
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · by_cases hleft : 1 ≤ G.degree (π6 0)
    · left; simpa using (hget 0).symm ▸ hleft
    · right
      have h5ge : 5 ≤ G.degree (π6 5) := by
        have hd0_zero : d 0 = 0 := by change (G.degree (π6 0) : ℤ) = 0; omega
        have := hall.1 hd0_zero
        change _ < (G.degree (π6 5) : ℤ) at this
        omega
      change _ ≥ 5
      simpa using (hget 5).symm ▸ h5ge
  · by_cases hleft : 2 ≤ G.degree (π6 1)
    · left; simpa using (hget 1).symm ▸ hleft
    · right
      have h4ge : 4 ≤ G.degree (π6 4) := by
        have hd1_le : d 1 ≤ 1 := by change (G.degree (π6 1) : ℤ) ≤ 1; omega
        have := hall.2.1 hd1_le
        change _ < (G.degree (π6 4) : ℤ) at this
        omega
      change _ ≥ 4
      simpa using (hget 4).symm ▸ h4ge
  · by_cases hleft : 3 ≤ G.degree (π6 2)
    · left; simpa using (hget 2).symm ▸ hleft
    · right
      have h3ge : 3 ≤ G.degree (π6 3) := by
        have hd2_le : d 2 ≤ 2 := by change (G.degree (π6 2) : ℤ) ≤ 2; omega
        have := hall.2.2 hd2_le
        change _ < (G.degree (π6 3) : ℤ) at this
        omega
      change _ ≥ 3
      simpa using (hget 3).symm ▸ h3ge

/-- Core degree-square lower bound `∑ v, d(v)^2 ≥ m * (m - 2)` for six-vertex graphs with no
Hamilton path. -/
private lemma card_edgeFinset_mul_sub_two_le_sum_degree_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6)
    (hnoP6 : ¬ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian) :
    (#G.edgeFinset : ℤ) * ((#G.edgeFinset : ℤ) - 2) ≤ ∑ v : V, (G.degree v : ℤ) ^ 2 := by
  classical
  obtain ⟨π6, hmono, hsort⟩ := exists_degreeSortEquiv6 G hV
  let d : Fin 6 → ℤ := fun i => (G.degree (π6 i) : ℤ)
  have hd_nonneg : ∀ i : Fin 6, 0 ≤ d i := fun i => Nat.cast_nonneg _
  have hd_le5 : ∀ i : Fin 6, d i ≤ 5 := by
    intro i
    have hlt : G.degree (π6 i) < 6 := by
      calc G.degree (π6 i) < Fintype.card V := G.degree_lt_card_verts (π6 i)
        _ = 6 := hV
    change (G.degree (π6 i) : ℤ) ≤ 5
    omega
  have hd_mono : ∀ i j : Fin 6, i ≤ j → d i ≤ d j := fun i j hij =>
    Int.ofNat_le.mpr (hmono hij)
  have hd01 := hd_mono 0 1 (by decide)
  have hd12 := hd_mono 1 2 (by decide)
  have hd23 := hd_mono 2 3 (by decide)
  have hd34 := hd_mono 3 4 (by decide)
  have hd45 := hd_mono 4 5 (by decide)
  let m : ℤ := (#G.edgeFinset : ℤ)
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  have hsum_d : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 2 * m := by
    have h1 : ∑ i : Fin 6, G.degree (π6 i) = ∑ v : V, G.degree v :=
      Equiv.sum_comp π6 (fun v => G.degree v)
    rw [G.sum_degrees_eq_twice_card_edges, Fin.sum_univ_six] at h1
    change (G.degree (π6 0) : ℤ) + (G.degree (π6 1) : ℤ) + (G.degree (π6 2) : ℤ) +
      (G.degree (π6 3) : ℤ) + (G.degree (π6 4) : ℤ) + (G.degree (π6 5) : ℤ) =
      2 * (#G.edgeFinset : ℤ)
    omega
  have hsum_sq : ∑ v : V, (G.degree v : ℤ) ^ 2 =
      d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2 := by
    rw [← Equiv.sum_comp π6 (fun v => (G.degree v : ℤ) ^ 2), Fin.sum_univ_six]
  rw [hsum_sq]
  have hfail := chvatal_failure_six G hV hnoP6 hsort
  change (d 0 = 0 ∧ d 5 ≤ 4) ∨ (d 1 ≤ 1 ∧ d 4 ≤ 3) ∨ (d 2 ≤ 2 ∧ d 3 ≤ 2) at hfail
  have hd0 := hd_nonneg 0; have hd5 := hd_le5 5
  rcases hfail with ⟨hA0, hA5⟩ | ⟨hB1, hB4⟩ | ⟨hC2, hC3⟩
  · -- Case (A): `d 0 = 0` and `d 5 ≤ 4`, so `m ≤ 10` and `5 * ∑ dᵢ^2 ≥ 4m^2 ≥ 5m(m - 2)`.
    have hm10 : m ≤ 10 := by linarith
    have hs1 : d 1 + d 2 + d 3 + d 4 + d 5 = 2 * m := by linarith
    have hcs5 : 4 * m ^ 2 ≤ 5 * (d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) := by
      have hsq : 0 ≤ (5 * d 1 - 2 * m) ^ 2 + (5 * d 2 - 2 * m) ^ 2 +
          (5 * d 3 - 2 * m) ^ 2 + (5 * d 4 - 2 * m) ^ 2 + (5 * d 5 - 2 * m) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
      have hid : (5 * d 1 - 2 * m) ^ 2 + (5 * d 2 - 2 * m) ^ 2 +
          (5 * d 3 - 2 * m) ^ 2 + (5 * d 4 - 2 * m) ^ 2 + (5 * d 5 - 2 * m) ^ 2 =
          25 * (d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 20 * m ^ 2 := by
        calc (5 * d 1 - 2 * m) ^ 2 + (5 * d 2 - 2 * m) ^ 2 + (5 * d 3 - 2 * m) ^ 2 +
              (5 * d 4 - 2 * m) ^ 2 + (5 * d 5 - 2 * m) ^ 2
            = 25 * (d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) -
                20 * m * (d 1 + d 2 + d 3 + d 4 + d 5) + 20 * m ^ 2 := by ring
          _ = 25 * (d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 20 * m ^ 2 := by
              rw [hs1]; ring
      linarith
    have h45 : 5 * (m * (m - 2)) ≤ 4 * m ^ 2 := by
      have : 4 * m ^ 2 - 5 * (m * (m - 2)) = m * (10 - m) := by ring
      have := mul_nonneg hm_nonneg (show 0 ≤ 10 - m by linarith)
      linarith
    have h0sq : d 0 ^ 2 = 0 := by rw [hA0]; norm_num
    change m * (m - 2) ≤ _
    linarith
  · -- Case (B): `d 1 ≤ 1` and `d 4 ≤ 3`, so `m ≤ 8`.
    have hm8 : m ≤ 8 := by linarith
    by_cases hm6 : m ≤ 6
    · have hcs6 : 4 * m ^ 2 ≤ 6 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) := by
        have hsq : 0 ≤ (3 * d 0 - m) ^ 2 + (3 * d 1 - m) ^ 2 + (3 * d 2 - m) ^ 2 +
            (3 * d 3 - m) ^ 2 + (3 * d 4 - m) ^ 2 + (3 * d 5 - m) ^ 2 :=
          add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
        have hid : (3 * d 0 - m) ^ 2 + (3 * d 1 - m) ^ 2 + (3 * d 2 - m) ^ 2 +
            (3 * d 3 - m) ^ 2 + (3 * d 4 - m) ^ 2 + (3 * d 5 - m) ^ 2 =
            9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 6 * m ^ 2 := by
          calc (3 * d 0 - m) ^ 2 + (3 * d 1 - m) ^ 2 + (3 * d 2 - m) ^ 2 +
                (3 * d 3 - m) ^ 2 + (3 * d 4 - m) ^ 2 + (3 * d 5 - m) ^ 2
              = 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) -
                  6 * m * (d 0 + d 1 + d 2 + d 3 + d 4 + d 5) + 6 * m ^ 2 := by ring
            _ = 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 6 * m ^ 2 := by
                rw [hsum_d]; ring
        linarith
      have h6m : 6 * (m * (m - 2)) ≤ 4 * m ^ 2 := by
        have : 4 * m ^ 2 - 6 * (m * (m - 2)) = 2 * m * (6 - m) := by ring
        have := mul_nonneg (show 0 ≤ 2 * m by linarith) (show 0 ≤ 6 - m by linarith)
        linarith
      change m * (m - 2) ≤ _
      linarith
    · have hm78 : m = 7 ∨ m = 8 := by omega
      rcases hm78 with hm7 | hm8_eq
      · change m * (m - 2) ≤ _
        rw [hm7] at hsum_d ⊢
        let s := d 0 + d 1
        have hs0 : 0 ≤ s := by linarith
        have hs2 : s ≤ 2 := by linarith
        have hcs2 : s ^ 2 ≤ 2 * (d 0 ^ 2 + d 1 ^ 2) := by
          have : 2 * (d 0 ^ 2 + d 1 ^ 2) - s ^ 2 = (d 0 - d 1) ^ 2 := by ring
          linarith [sq_nonneg (d 0 - d 1)]
        have hcs4 : (14 - s) ^ 2 ≤ 4 * (d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) := by
          have hs25 : d 2 + d 3 + d 4 + d 5 = 14 - s := by linarith
          have hsq : 0 ≤ (4 * d 2 - (14 - s)) ^ 2 + (4 * d 3 - (14 - s)) ^ 2 +
              (4 * d 4 - (14 - s)) ^ 2 + (4 * d 5 - (14 - s)) ^ 2 :=
            add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
              (sq_nonneg _)) (sq_nonneg _)
          have hid : (4 * d 2 - (14 - s)) ^ 2 + (4 * d 3 - (14 - s)) ^ 2 +
              (4 * d 4 - (14 - s)) ^ 2 + (4 * d 5 - (14 - s)) ^ 2 =
              16 * (d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 4 * (14 - s) ^ 2 := by
            calc (4 * d 2 - (14 - s)) ^ 2 + (4 * d 3 - (14 - s)) ^ 2 +
                  (4 * d 4 - (14 - s)) ^ 2 + (4 * d 5 - (14 - s)) ^ 2
                = 16 * (d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) -
                    8 * (14 - s) * (d 2 + d 3 + d 4 + d 5) + 4 * (14 - s) ^ 2 := by ring
              _ = 16 * (d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 4 * (14 - s) ^ 2 := by
                  rw [hs25]; ring
          linarith
        have hmul : 0 ≤ (2 - s) * (22 - 3 * s) := mul_nonneg (by linarith) (by linarith)
        have hcomb : 4 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2 - 35) ≥
            (2 - s) * (22 - 3 * s) := by
          have : 2 * s ^ 2 + (14 - s) ^ 2 - 140 = (2 - s) * (22 - 3 * s) + 12 := by ring
          linarith
        linarith
      · change m * (m - 2) ≤ _
        rw [hm8_eq] at hsum_d ⊢
        have : d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 3 ∧ d 3 = 3 ∧ d 4 = 3 ∧ d 5 = 5 := by omega
        rcases this with ⟨h0, h1, h2, h3, h4, h5⟩
        rw [h0, h1, h2, h3, h4, h5]; norm_num
  · -- Case (C): `d 2 ≤ 2` and `d 3 ≤ 2`, so `m ≤ 9`.
    have hm9 : m ≤ 9 := by linarith
    by_cases hm6 : m ≤ 6
    · have hcs6 : 4 * m ^ 2 ≤ 6 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) := by
        have hsq : 0 ≤ (3 * d 0 - m) ^ 2 + (3 * d 1 - m) ^ 2 + (3 * d 2 - m) ^ 2 +
            (3 * d 3 - m) ^ 2 + (3 * d 4 - m) ^ 2 + (3 * d 5 - m) ^ 2 :=
          add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
        have hid : (3 * d 0 - m) ^ 2 + (3 * d 1 - m) ^ 2 + (3 * d 2 - m) ^ 2 +
            (3 * d 3 - m) ^ 2 + (3 * d 4 - m) ^ 2 + (3 * d 5 - m) ^ 2 =
            9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 6 * m ^ 2 := by
          calc (3 * d 0 - m) ^ 2 + (3 * d 1 - m) ^ 2 + (3 * d 2 - m) ^ 2 +
                (3 * d 3 - m) ^ 2 + (3 * d 4 - m) ^ 2 + (3 * d 5 - m) ^ 2
              = 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) -
                  6 * m * (d 0 + d 1 + d 2 + d 3 + d 4 + d 5) + 6 * m ^ 2 := by ring
            _ = 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 6 * m ^ 2 := by
                rw [hsum_d]; ring
        linarith
      have h6m : 6 * (m * (m - 2)) ≤ 4 * m ^ 2 := by
        have : 4 * m ^ 2 - 6 * (m * (m - 2)) = 2 * m * (6 - m) := by ring
        have := mul_nonneg (show 0 ≤ 2 * m by linarith) (show 0 ≤ 6 - m by linarith)
        linarith
      change m * (m - 2) ≤ _
      linarith
    · let s := d 0 + d 1 + d 2 + d 3
      have hs0 : 0 ≤ s := by linarith
      have hs8 : s ≤ 8 := by linarith
      have hcs4 : s ^ 2 ≤ 4 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) := by
        have hsq : 0 ≤ (4 * d 0 - s) ^ 2 + (4 * d 1 - s) ^ 2 +
            (4 * d 2 - s) ^ 2 + (4 * d 3 - s) ^ 2 :=
          add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (sq_nonneg _)) (sq_nonneg _)
        have hid : (4 * d 0 - s) ^ 2 + (4 * d 1 - s) ^ 2 +
            (4 * d 2 - s) ^ 2 + (4 * d 3 - s) ^ 2 =
            16 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) - 4 * s ^ 2 := by
          have hs_eq : d 0 + d 1 + d 2 + d 3 = s := rfl
          calc (4 * d 0 - s) ^ 2 + (4 * d 1 - s) ^ 2 + (4 * d 2 - s) ^ 2 + (4 * d 3 - s) ^ 2
              = 16 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) -
                  8 * s * (d 0 + d 1 + d 2 + d 3) + 4 * s ^ 2 := by ring
            _ = 16 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) - 4 * s ^ 2 := by
                rw [hs_eq]; ring
        linarith
      have hcs2 : (2 * m - s) ^ 2 ≤ 2 * (d 4 ^ 2 + d 5 ^ 2) := by
        have hsum45 : d 4 + d 5 = 2 * m - s := by linarith
        have hid : 2 * (d 4 ^ 2 + d 5 ^ 2) - (2 * m - s) ^ 2 = (d 4 - d 5) ^ 2 := by
          calc 2 * (d 4 ^ 2 + d 5 ^ 2) - (2 * m - s) ^ 2
              = 2 * (d 4 ^ 2 + d 5 ^ 2) - (d 4 + d 5) ^ 2 := by rw [hsum45]
            _ = (d 4 - d 5) ^ 2 := by ring
        linarith [sq_nonneg (d 4 - d 5)]
      have hm789 : m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm789 with hm7 | hm8 | hm9'
      · -- `m = 7`: `∑ dᵢ^2` is even and `≥ 34`, with `34` occurring only at `(2, 2, 2, 2, 3, 3)`.
        change m * (m - 2) ≤ _
        rw [hm7] at hsum_d hcs2 ⊢
        have hge34 : 34 ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2 := by
          have hmul : 0 ≤ (8 - s) * (32 - 3 * s) := mul_nonneg (by linarith) (by linarith)
          have hid : 4 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2 - 34) ≥
              (8 - s) * (32 - 3 * s) := by
            have h1 : 4 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) ≥ s ^ 2 := hcs4
            have h2 : 4 * (d 4 ^ 2 + d 5 ^ 2) ≥ 2 * (2 * 7 - s) ^ 2 := by linarith
            linarith
          linarith
        have hpar : ∀ x : ℤ, 2 ∣ x ^ 2 - x := fun x => by
          rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨2 * k ^ 2 - k, by ring⟩
          · exact ⟨2 * k ^ 2 + k, by ring⟩
        have heven : 2 ∣ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2 := by
          have hdiff : (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) -
              (d 0 + d 1 + d 2 + d 3 + d 4 + d 5) =
              (d 0 ^ 2 - d 0) + (d 1 ^ 2 - d 1) + (d 2 ^ 2 - d 2) +
                (d 3 ^ 2 - d 3) + (d 4 ^ 2 - d 4) + (d 5 ^ 2 - d 5) := by ring
          have h14 : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 14 := by linarith
          have hdvd_diff :
              2 ∣ (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 14 := by
            rw [← h14, hdiff]
            exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (hpar _) (hpar _))
              (hpar _)) (hpar _)) (hpar _)) (hpar _)
          rcases hdvd_diff with ⟨k, hk⟩
          exact ⟨k + 7, by omega⟩
        by_cases heq34 : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2 = 34
        · exfalso
          have hs_eq8 : s = 8 := by
            have hle0 : (8 - s) * (32 - 3 * s) ≤ 0 := by linarith
            by_contra hne8
            have hpos : 0 < (8 - s) * (32 - 3 * s) := mul_pos (by omega) (by omega)
            omega
          have hd03 : d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 2 ∧ d 3 = 2 := by omega
          have hd45_eq : d 4 = 3 ∧ d 5 = 3 := by
            have hsum45 : d 4 + d 5 = 6 := by omega
            have hsq45 : d 4 ^ 2 + d 5 ^ 2 = 18 := by
              rw [hd03.1, hd03.2.1, hd03.2.2.1, hd03.2.2.2] at heq34; linarith
            have hsq0 : (d 4 - d 5) ^ 2 = 0 := by
              have hid : (d 4 - d 5) ^ 2 = 2 * (d 4 ^ 2 + d 5 ^ 2) - (d 4 + d 5) ^ 2 := by ring
              rw [hid, hsq45, hsum45]; norm_num
            have hdiff0 : d 4 - d 5 = 0 := sq_eq_zero_iff.mp hsq0
            omega
          have h0_nat : G.degree (π6 0) = 2 :=
            Int.ofNat.inj (show (G.degree (π6 0) : ℤ) = 2 from hd03.1)
          have h5_nat : G.degree (π6 5) = 3 :=
            Int.ofNat.inj (show (G.degree (π6 5) : ℤ) = 3 from hd45_eq.2)
          have hmin2 : ∀ v : V, 2 ≤ G.degree v := by
            intro v
            have hv : G.degree (π6 0) ≤ G.degree (π6 (π6.symm v)) :=
              hmono (Fin.zero_le (π6.symm v))
            rw [π6.apply_symm_apply v] at hv
            omega
          have hmax3 : ∀ v : V, G.degree v ≤ 3 := by
            intro v
            have hv : G.degree (π6 (π6.symm v)) ≤ G.degree (π6 5) :=
              hmono (Fin.le_last (π6.symm v))
            rw [π6.apply_symm_apply v] at hv
            omega
          rcases exists_two_triangles_or_degree_ge_four G hV hnoP6 hmin2 with
            ⟨A, hA3, hAtri⟩ | ⟨u, hu4⟩
          · -- Two triangles are 2-regular, contradicting `d 5 = 3`.
            let v5 := π6 5
            have hdeg5 : G.degree v5 = 2 := by
              by_cases hv5A : v5 ∈ A
              · have heq : G.neighborFinset v5 = A \ {v5} := by
                  ext z; simp [SimpleGraph.mem_neighborFinset, hAtri, hv5A, eq_comm, and_comm]
                rw [← G.card_neighborFinset_eq_degree, heq,
                  Finset.card_sdiff_of_subset (by simp [hv5A]), hA3, Finset.card_singleton]
              · have heq : G.neighborFinset v5 = (Finset.univ \ A) \ {v5} := by
                  ext z; simp [SimpleGraph.mem_neighborFinset, hAtri, hv5A, eq_comm, and_comm]
                have hv5_sub : ({v5} : Finset V) ⊆ Finset.univ \ A := by simp [hv5A]
                rw [← G.card_neighborFinset_eq_degree, heq,
                  Finset.card_sdiff_of_subset hv5_sub,
                  Finset.card_sdiff_of_subset (Finset.subset_univ _),
                  Finset.card_univ, hV, hA3, Finset.card_singleton]
            change G.degree (π6 5) = 2 at hdeg5
            omega
          · have := hmax3 u; omega
        · rcases heven with ⟨k, hk⟩
          omega
      · -- `m = 8`: `(8 - s) * (40 - 3 * s) ≥ 0` gives `∑ dᵢ^2 ≥ 48`.
        change m * (m - 2) ≤ _
        rw [hm8] at hsum_d hcs2 ⊢
        have hmul : 0 ≤ (8 - s) * (40 - 3 * s) := mul_nonneg (by linarith) (by linarith)
        linarith
      · -- `m = 9`: `s = 8` gives `∑ dᵢ^2 ≥ 66 ≥ 63`.
        change m * (m - 2) ≤ _
        rw [hm9'] at hsum_d hcs2 ⊢
        have hs_eq8 : s = 8 := by linarith
        rw [hs_eq8] at hcs4 hcs2
        linarith

/-- For any six-vertex simple graph `G` without a Hamilton path, twice the number of unordered
pairs of vertex-disjoint edges is at most three times the number of edges:
`2 * disjointEdgePairs G ≤ 3 * #G.edgeFinset`. -/
theorem two_mul_disjointEdgePairs_le_three_mul_card_edgeFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6)
    (hnoP6 : ¬ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian) :
    2 * disjointEdgePairs G ≤ 3 * #G.edgeFinset := by
  have hid := two_mul_disjointEdgePairs_eq G
  have hsq := card_edgeFinset_mul_sub_two_le_sum_degree_sq G hV hnoP6
  have hle_int : (2 * disjointEdgePairs G : ℤ) ≤ (3 * #G.edgeFinset : ℤ) := by
    linarith
  exact_mod_cast hle_int

end Papers.arxiv_2606_22828
