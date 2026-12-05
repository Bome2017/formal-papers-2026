module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.DiamondStructure
public import Papers.arxiv_2610_09565.ExceptionalGraphs

import Mathlib.Data.Fin.VecNotation

/-!
# Local Block Classification for Connected Claw-Free Cubic Graphs

This module classifies connected components of `triGraph G` (the subgraph of edges lying in at
least one triangle) for any finite connected claw-free `3`-regular graph `G` not isomorphic to
`K₄`: every component is either an induced triangle with three disjoint external neighbors or an
induced diamond `K₄ - e` with two distinct external neighbors at its degree-`2` vertices.

## Main declarations

- `Papers.arxiv_2610_09565.triGraph`: subgraph of edges lying in at least one triangle.
- `Papers.arxiv_2610_09565.BlockClassification`: triangle vs. diamond block dichotomy.
- `Papers.arxiv_2610_09565.triGraph_component_classification`: classification theorem for every
  connected component of `triGraph G`.

## Source correspondence

Corresponds to the local block analysis inside `sections/cubic.tex`
(lines 145--156).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph

/-! ### 1. Local Structure of Claw-Free Cubic Graphs and Triangle-Block Graph -/

section LocalClawFreeCubic

/-- Auxiliary simple graph on `V` whose edges are the edges of `G` that lie in at least one
triangle. Its connected components partition `V` into triangle blocks (size `3`) and diamond
blocks (size `4`) whenever `G` is connected, claw-free, `3`-regular, and not isomorphic to `K₄`. -/
def triGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj v w
  symm := ⟨fun _ _ ⟨h, w, hw1, hw2⟩ ↦ ⟨h.symm, w, hw2, hw1⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

private lemma neighborSet_eq_triple {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {u a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hua : G.Adj u a) (hub : G.Adj u b) (huc : G.Adj u c) :
    G.neighborSet u = {a, b, c} := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have hcardN : (G.neighborFinset u).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hreg u]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  ext w
  rw [G.mem_neighborSet, ← G.mem_neighborFinset, ← heq]
  simp

private lemma exists_other_neighbor_of_deg3 {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {u a b : V} (hab : a ≠ b) (hua : G.Adj u a) (hub : G.Adj u b) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.Adj u c ∧ G.neighborSet u = {a, b, c} := by
  classical
  have hcard : (G.neighborFinset u).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hreg u]
  obtain ⟨x, y, z, hxy, hxz, hyz, hN⟩ := Finset.card_eq_three.mp hcard
  have ha : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hua
  have hb : b ∈ G.neighborFinset u := (G.mem_neighborFinset u b).mpr hub
  rw [hN] at ha hb
  have hx : G.Adj u x := (G.mem_neighborFinset u x).mp (hN ▸ by simp)
  have hy : G.Adj u y := (G.mem_neighborFinset u y).mp (hN ▸ by simp)
  have hz : G.Adj u z := (G.mem_neighborFinset u z).mp (hN ▸ by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ⟨z, hxz.symm, hyz.symm, hz,
      neighborSet_eq_triple hreg hab hxz hyz hua hub hz⟩
  · exact ⟨y, hxy.symm, hyz, hy,
      neighborSet_eq_triple hreg hab hxy hyz.symm hua hub hy⟩
  · exact ⟨z, hyz.symm, hxz.symm, hz,
      neighborSet_eq_triple hreg hab hyz hxz hua hub hz⟩
  · exact absurd rfl hab
  · exact ⟨x, hxy, hxz, hx, neighborSet_eq_triple hreg hab hxy.symm hxz.symm hua hub hx⟩
  · exact ⟨y, hyz, hxy.symm, hy,
      neighborSet_eq_triple hreg hab hyz.symm hxy hua hub hy⟩
  · exact ⟨x, hxz, hxy, hx, neighborSet_eq_triple hreg hab hxz.symm hxy.symm hua hub hx⟩
  · exact absurd rfl hab

private lemma exists_common_neighbor_of_clawFree_deg3 {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) (v : V) :
    ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
  classical
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hreg v]
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := Finset.card_eq_three.mp hcard
  have ha : G.Adj v a := (G.mem_neighborFinset v a).mp (hN ▸ by simp)
  have hb : G.Adj v b := (G.mem_neighborFinset v b).mp (hN ▸ by simp)
  have hc : G.Adj v c := (G.mem_neighborFinset v c).mp (hN ▸ by simp)
  by_cases hab' : G.Adj a b
  · exact ⟨a, b, hab, ha, hb, hab'⟩
  by_cases hac' : G.Adj a c
  · exact ⟨a, c, hac, ha, hc, hac'⟩
  by_cases hbc' : G.Adj b c
  · exact ⟨b, c, hbc, hb, hc, hbc'⟩
  exfalso
  let t : Finset V := {a, b, c}
  have ht_sub : (t : Set V) ⊆ G.neighborSet v := by
    intro x hx
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have ht_nindep : G.IsNIndepSet 3 t := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy hadj
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hxy rfl
      · exact hab' hadj
      · exact hac' hadj
      · exact hab' hadj.symm
      · exact hxy rfl
      · exact hbc' hadj
      · exact hac' hadj.symm
      · exact hbc' hadj.symm
      · exact hxy rfl
    · dsimp only [t]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
  exact hcf v ht_sub ht_nindep

private lemma not_indepSet_three_of_clawFree {V : Type*} {G : SimpleGraph V}
    (hcf : G.IsClawFree) {v a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c) :
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
  classical
  by_contra hno
  push Not at hno
  let t : Finset V := {a, b, c}
  have ht_sub : (t : Set V) ⊆ G.neighborSet v := by
    intro x hx
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have ht_nindep : G.IsNIndepSet 3 t := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy hadj
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hxy rfl
      · exact hno.1 hadj
      · exact hno.2.1 hadj
      · exact hno.1 hadj.symm
      · exact hxy rfl
      · exact hno.2.2 hadj
      · exact hno.2.1 hadj.symm
      · exact hno.2.2 hadj.symm
      · exact hxy rfl
    · dsimp only [t]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
  exact hcf v ht_sub ht_nindep

private lemma nonempty_iso_complete_fin4_of_four_adj {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h_ab : G.Adj a b) (h_ac : G.Adj a c) (h_ad : G.Adj a d)
    (h_bc : G.Adj b c) (h_bd : G.Adj b d) (h_cd : G.Adj c d) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
  classical
  have hsub : ∀ x ∈ ({a, b, c, d} : Set V), G.neighborSet x ⊆ {a, b, c, d} := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [neighborSet_eq_triple hreg hbc hbd hcd h_ab h_ac h_ad]
      intro w hw; rcases hw with rfl | rfl | rfl <;> simp
    · rw [neighborSet_eq_triple hreg hac had hcd h_ab.symm h_bc h_bd]
      intro w hw; rcases hw with rfl | rfl | rfl <;> simp
    · rw [neighborSet_eq_triple hreg hab had hbd h_ac.symm h_bc.symm h_cd]
      intro w hw; rcases hw with rfl | rfl | rfl <;> simp
    · rw [neighborSet_eq_triple hreg hab hac hbc h_ad.symm h_bd.symm h_cd.symm]
      intro w hw; rcases hw with rfl | rfl | rfl <;> simp
  have hall : ∀ v : V, v ∈ ({a, b, c, d} : Set V) := fun v ↦ by
    obtain ⟨p⟩ := hconn a v
    suffices ∀ {u w : V} (q : G.Walk u w), u ∈ ({a, b, c, d} : Set V) →
        w ∈ ({a, b, c, d} : Set V) from this p (by simp)
    intro u w q hu
    induction q with
    | nil => exact hu
    | cons hadj q ih => exact ih (hsub _ hu hadj)
  let f : Fin 4 → V := ![a, b, c, d]
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun v ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [f]
    · rcases hall v with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  let e := (Equiv.ofBijective f hf_bij).symm
  refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
  obtain ⟨i, rfl⟩ : ∃ i, x = f i := ⟨e x, ((Equiv.ofBijective f hf_bij).apply_symm_apply x).symm⟩
  obtain ⟨j, rfl⟩ : ∃ j, y = f j := ⟨e y, ((Equiv.ofBijective f hf_bij).apply_symm_apply y).symm⟩
  have h1 : e (f i) = i := (Equiv.ofBijective f hf_bij).symm_apply_apply i
  have h2 : e (f j) = j := (Equiv.ofBijective f hf_bij).symm_apply_apply j
  rw [h1, h2, top_adj]
  fin_cases i <;> fin_cases j <;>
    simp [f, h_ab, h_ab.symm, h_ac, h_ac.symm, h_ad, h_ad.symm,
      h_bc, h_bc.symm, h_bd, h_bd.symm, h_cd, h_cd.symm]

private lemma not_adj_of_two_edges_in_nbr {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hnotK4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    {v a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab' : G.Adj a b) (hbc' : G.Adj b c) : ¬ G.Adj a c := fun hac' ↦
  hnotK4 (nonempty_iso_complete_fin4_of_four_adj hconn hreg
    hva.ne hvb.ne hvc.ne hab hac hbc hva hvb hvc hab' hac' hbc')

private lemma diamond_block_structure {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hnotK4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    {d₀ d₁ d₂ d₃ : V}
    (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h03 : d₀ ≠ d₃)
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (a01 : G.Adj d₀ d₁) (a02 : G.Adj d₀ d₂) (a12 : G.Adj d₁ d₂)
    (a13 : G.Adj d₁ d₃) (a23 : G.Adj d₂ d₃) :
    ¬ G.Adj d₀ d₃ ∧
      G.neighborSet d₁ = {d₀, d₂, d₃} ∧
      G.neighborSet d₂ = {d₀, d₁, d₃} ∧
      (∃ u₀, u₀ ∉ ({d₀, d₁, d₂, d₃} : Set V) ∧ G.neighborSet d₀ = {d₁, d₂, u₀} ∧
        ¬ G.Adj d₁ u₀ ∧ ¬ G.Adj d₂ u₀) ∧
      (∃ u₃, u₃ ∉ ({d₀, d₁, d₂, d₃} : Set V) ∧ G.neighborSet d₃ = {d₁, d₂, u₃} ∧
        ¬ G.Adj d₁ u₃ ∧ ¬ G.Adj d₂ u₃) ∧
      (∀ u₀ u₃, G.neighborSet d₀ = {d₁, d₂, u₀} → G.neighborSet d₃ = {d₁, d₂, u₃} →
        u₀ ∉ ({d₀, d₁, d₂, d₃} : Set V) → u₃ ∉ ({d₀, d₁, d₂, d₃} : Set V) → u₀ ≠ u₃) ∧
      ((triGraph G).connectedComponentMk d₁).supp = {d₀, d₁, d₂, d₃} := by
  have na03 : ¬ G.Adj d₀ d₃ :=
    not_adj_of_two_edges_in_nbr hconn hreg hnotK4 h02 h03 h23 a01.symm a12 a13 a02 a23
  have hNd1 : G.neighborSet d₁ = {d₀, d₂, d₃} :=
    neighborSet_eq_triple hreg h02 h03 h23 a01.symm a12 a13
  have hNd2 : G.neighborSet d₂ = {d₀, d₁, d₃} :=
    neighborSet_eq_triple hreg h01 h03 h13 a02.symm a12.symm a23
  obtain ⟨u₀, hu01, hu02, hadj0, hNd0⟩ := exists_other_neighbor_of_deg3 hreg h12 a01 a02
  have hu0_ne0 : u₀ ≠ d₀ := hadj0.ne.symm
  have hu0_nadj1 : ¬ G.Adj d₁ u₀ := fun h ↦ by
    have hm : u₀ ∈ G.neighborSet d₁ := h
    rw [hNd1] at hm
    rcases hm with rfl | rfl | rfl
    · exact hu0_ne0 rfl
    · exact hu02 rfl
    · exact na03 hadj0
  have hu0_nadj2 : ¬ G.Adj d₂ u₀ := fun h ↦ by
    have hm : u₀ ∈ G.neighborSet d₂ := h
    rw [hNd2] at hm
    rcases hm with rfl | rfl | rfl
    · exact hu0_ne0 rfl
    · exact hu01 rfl
    · exact na03 hadj0
  have hu0_not : u₀ ∉ ({d₀, d₁, d₂, d₃} : Set V) := by
    rintro (rfl | rfl | rfl | rfl)
    · exact hu0_ne0 rfl
    · exact hu01 rfl
    · exact hu02 rfl
    · exact na03 hadj0
  obtain ⟨u₃, hu31, hu32, hadj3, hNd3⟩ := exists_other_neighbor_of_deg3 hreg h12 a13.symm a23.symm
  have hu3_ne3 : u₃ ≠ d₃ := hadj3.ne.symm
  have hu3_nadj1 : ¬ G.Adj d₁ u₃ := fun h ↦ by
    have hm : u₃ ∈ G.neighborSet d₁ := h
    rw [hNd1] at hm
    rcases hm with rfl | rfl | rfl
    · exact na03 hadj3.symm
    · exact hu32 rfl
    · exact hu3_ne3 rfl
  have hu3_nadj2 : ¬ G.Adj d₂ u₃ := fun h ↦ by
    have hm : u₃ ∈ G.neighborSet d₂ := h
    rw [hNd2] at hm
    rcases hm with rfl | rfl | rfl
    · exact na03 hadj3.symm
    · exact hu31 rfl
    · exact hu3_ne3 rfl
  have hu3_not : u₃ ∉ ({d₀, d₁, d₂, d₃} : Set V) := by
    rintro (rfl | rfl | rfl | rfl)
    · exact na03 hadj3.symm
    · exact hu31 rfl
    · exact hu32 rfl
    · exact hu3_ne3 rfl
  have hdistinct : ∀ x₀ x₃, G.neighborSet d₀ = {d₁, d₂, x₀} → G.neighborSet d₃ = {d₁, d₂, x₃} →
      x₀ ∉ ({d₀, d₁, d₂, d₃} : Set V) → x₃ ∉ ({d₀, d₁, d₂, d₃} : Set V) → x₀ ≠ x₃ := by
    rintro x₀ x₃ hNx0 hNx3 hx0_not hx3_not rfl
    have hx0_d0 : G.Adj x₀ d₀ := by
      have hm : x₀ ∈ G.neighborSet d₀ := by rw [hNx0]; simp
      exact hm.symm
    have hx0_d3 : G.Adj x₀ d₃ := by
      have hm : x₀ ∈ G.neighborSet d₃ := by rw [hNx3]; simp
      exact hm.symm
    obtain ⟨z, hz0, hz3, hadjz, _⟩ := exists_other_neighbor_of_deg3 hreg h03 hx0_d0 hx0_d3
    have hcl := not_indepSet_three_of_clawFree hcf h03 hz0.symm hz3.symm hx0_d0 hx0_d3 hadjz
    rcases hcl with h03' | hz0' | hz3'
    · exact na03 h03'
    · have hm : z ∈ G.neighborSet d₀ := hz0'
      rw [hNx0] at hm
      rcases hm with h_eq | h_eq | h_eq
      · have h1 : G.Adj x₀ d₁ := h_eq ▸ hadjz
        have hm1 : x₀ ∈ G.neighborSet d₁ := h1.symm
        rw [hNd1] at hm1
        rcases hm1 with h | h | h <;> exact hx0_not (by simp [h])
      · have h2 : G.Adj x₀ d₂ := h_eq ▸ hadjz
        have hm2 : x₀ ∈ G.neighborSet d₂ := h2.symm
        rw [hNd2] at hm2
        rcases hm2 with h | h | h <;> exact hx0_not (by simp [h])
      · exact hadjz.ne h_eq.symm
    · have hm : z ∈ G.neighborSet d₃ := hz3'
      rw [hNx3] at hm
      rcases hm with h_eq | h_eq | h_eq
      · have h1 : G.Adj x₀ d₁ := h_eq ▸ hadjz
        have hm1 : x₀ ∈ G.neighborSet d₁ := h1.symm
        rw [hNd1] at hm1
        rcases hm1 with h | h | h <;> exact hx0_not (by simp [h])
      · have h2 : G.Adj x₀ d₂ := h_eq ▸ hadjz
        have hm2 : x₀ ∈ G.neighborSet d₂ := h2.symm
        rw [hNd2] at hm2
        rcases hm2 with h | h | h <;> exact hx0_not (by simp [h])
      · exact hadjz.ne h_eq.symm
  have hcomp : ((triGraph G).connectedComponentMk d₁).supp = {d₀, d₁, d₂, d₃} := by
    let S : Set V := {d₀, d₁, d₂, d₃}
    have hclosed : ∀ x ∈ S, ∀ y, (triGraph G).Adj x y → y ∈ S := by
      intro x hx y hxy
      rcases hxy with ⟨hxyG, w, hxw, hyw⟩
      dsimp only [S] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have hm : y ∈ G.neighborSet x := hxyG
        rw [hNd0] at hm
        rcases hm with rfl | rfl | rfl
        · simp [S]
        · simp [S]
        · exfalso
          have hwm : w ∈ G.neighborSet x := hxw
          rw [hNd0] at hwm
          rcases hwm with rfl | rfl | rfl
          · exact hu0_nadj1 hyw.symm
          · exact hu0_nadj2 hyw.symm
          · exact hyw.ne rfl
      · have hm : y ∈ G.neighborSet x := hxyG
        rw [hNd1] at hm
        rcases hm with rfl | rfl | rfl <;> simp [S]
      · have hm : y ∈ G.neighborSet x := hxyG
        rw [hNd2] at hm
        rcases hm with rfl | rfl | rfl <;> simp [S]
      · have hm : y ∈ G.neighborSet x := hxyG
        rw [hNd3] at hm
        rcases hm with rfl | rfl | rfl
        · simp [S]
        · simp [S]
        · exfalso
          have hwm : w ∈ G.neighborSet x := hxw
          rw [hNd3] at hwm
          rcases hwm with rfl | rfl | rfl
          · exact hu3_nadj1 hyw.symm
          · exact hu3_nadj2 hyw.symm
          · exact hyw.ne rfl
    ext y
    rw [ConnectedComponent.mem_supp_iff]
    constructor
    · intro h
      have hr : (triGraph G).Reachable d₁ y := ConnectedComponent.exact h.symm
      obtain ⟨p⟩ := hr
      suffices ∀ {u v : V} (q : (triGraph G).Walk u v), u ∈ S → v ∈ S from this p (by simp [S])
      intro u v q hu
      induction q with
      | nil => exact hu
      | cons hadj q ih => exact ih (hclosed _ hu _ hadj)
    · intro hy
      have hd0 : (triGraph G).Adj d₁ d₀ := ⟨a01.symm, d₂, a12, a02⟩
      have hd2 : (triGraph G).Adj d₁ d₂ := ⟨a12, d₀, a01.symm, a02.symm⟩
      have hd3 : (triGraph G).Adj d₁ d₃ := ⟨a13, d₂, a12, a23.symm⟩
      rcases hy with rfl | rfl | rfl | rfl
      · exact ConnectedComponent.sound hd0.symm.reachable
      · rfl
      · exact ConnectedComponent.sound hd2.symm.reachable
      · exact ConnectedComponent.sound hd3.symm.reachable
  exact ⟨na03, hNd1, hNd2, ⟨u₀, hu0_not, hNd0, hu0_nadj1, hu0_nadj2⟩,
    ⟨u₃, hu3_not, hNd3, hu3_nadj1, hu3_nadj2⟩, hdistinct, hcomp⟩

/-- Every connected component of `triGraph G` (for connected claw-free cubic `G ≇ K₄`) is
either an induced triangle with three external edges to pairwise non-adjacent neighbors, or an
induced diamond with two distinct external edges at its degree-2 vertices. -/
inductive BlockClassification {V : Type*} (G : SimpleGraph V)
    (C : (triGraph G).ConnectedComponent) : Prop
  | triangle (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hsupp : C.supp = {a, b, c})
      (habG : G.Adj a b) (hacG : G.Adj a c) (hbcG : G.Adj b c)
      (ha_ext : ∃ w, w ∉ C.supp ∧ G.neighborSet a = {b, c, w} ∧ ¬ G.Adj b w ∧ ¬ G.Adj c w)
      (hb_ext : ∃ w, w ∉ C.supp ∧ G.neighborSet b = {a, c, w} ∧ ¬ G.Adj a w ∧ ¬ G.Adj c w)
      (hc_ext : ∃ w, w ∉ C.supp ∧ G.neighborSet c = {a, b, w} ∧ ¬ G.Adj a w ∧ ¬ G.Adj b w)
  | diamond (d₀ d₁ d₂ d₃ : V) (hnod : [d₀, d₁, d₂, d₃].Nodup)
      (hsupp : C.supp = {d₀, d₁, d₂, d₃})
      (a01 : G.Adj d₀ d₁) (a02 : G.Adj d₀ d₂) (a12 : G.Adj d₁ d₂)
      (a13 : G.Adj d₁ d₃) (a23 : G.Adj d₂ d₃) (na03 : ¬ G.Adj d₀ d₃)
      (hNd1 : G.neighborSet d₁ = {d₀, d₂, d₃})
      (hNd2 : G.neighborSet d₂ = {d₀, d₁, d₃})
      (hd0_ext : ∃ u₀, u₀ ∉ C.supp ∧ G.neighborSet d₀ = {d₁, d₂, u₀} ∧
        ¬ G.Adj d₁ u₀ ∧ ¬ G.Adj d₂ u₀)
      (hd3_ext : ∃ u₃, u₃ ∉ C.supp ∧ G.neighborSet d₃ = {d₁, d₂, u₃} ∧
        ¬ G.Adj d₁ u₃ ∧ ¬ G.Adj d₂ u₃)
      (hdistinct : ∀ u₀ u₃, G.neighborSet d₀ = {d₁, d₂, u₀} →
        G.neighborSet d₃ = {d₁, d₂, u₃} → u₀ ∉ C.supp → u₃ ∉ C.supp → u₀ ≠ u₃)

/-- Every `triGraph G` component in a finite connected claw-free `3`-regular graph not isomorphic
to `K₄` satisfies `BlockClassification G C`. -/
lemma triGraph_component_classification {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hnotK4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (C : (triGraph G).ConnectedComponent) : BlockClassification G C := by
  obtain ⟨v, hvC⟩ := C.nonempty_supp
  have hC_eq : C = (triGraph G).connectedComponentMk v := by
    rw [ConnectedComponent.mem_supp_iff] at hvC; exact hvC.symm
  subst hC_eq
  obtain ⟨a, b, hab, hva, hvb, habG⟩ := exists_common_neighbor_of_clawFree_deg3 hcf hreg v
  obtain ⟨c, hca, hcb, hvc, hNv⟩ := exists_other_neighbor_of_deg3 hreg hab hva hvb
  have hac : a ≠ c := hca.symm
  have hbc : b ≠ c := hcb.symm
  have diamond_from : ∀ (d₀ d₁ d₂ d₃ : V),
      d₀ ≠ d₁ → d₀ ≠ d₂ → d₀ ≠ d₃ → d₁ ≠ d₂ → d₁ ≠ d₃ → d₂ ≠ d₃ →
      G.Adj d₀ d₁ → G.Adj d₀ d₂ → G.Adj d₁ d₂ → G.Adj d₁ d₃ → G.Adj d₂ d₃ →
      v ∈ ({d₀, d₁, d₂, d₃} : Set V) →
      BlockClassification G ((triGraph G).connectedComponentMk v) := by
    intro d₀ d₁ d₂ d₃ h01 h02 h03 h12 h13 h23 a01 a02 a12 a13 a23 hv_mem
    obtain ⟨na03, hNd1, hNd2, hd0, hd3, hdist, hcomp⟩ :=
      diamond_block_structure hconn hcf hreg hnotK4 h01 h02 h03 h12 h13 h23 a01 a02 a12 a13 a23
    have hCv : (triGraph G).connectedComponentMk v = (triGraph G).connectedComponentMk d₁ := by
      rw [← ConnectedComponent.mem_supp_iff, hcomp]; exact hv_mem
    rw [hCv]
    refine BlockClassification.diamond d₀ d₁ d₂ d₃ ?_ hcomp a01 a02 a12 a13 a23 na03
      hNd1 hNd2 ?_ ?_ ?_
    · simp [List.nodup_cons, h01, h02, h03, h12, h13, h23]
    · simpa [hcomp] using hd0
    · simpa [hcomp] using hd3
    · simpa [hcomp] using hdist
  by_cases hacG : G.Adj a c
  · exact diamond_from b v a c hvb.ne.symm hab.symm hcb.symm hva.ne hvc.ne hca.symm
      hvb.symm habG.symm hva hvc hacG (by simp)
  by_cases hbcG : G.Adj b c
  · exact diamond_from a v b c hva.ne.symm hab hac hvb.ne hvc.ne hcb.symm
      hva.symm habG hvb hvc hbcG (by simp)
  obtain ⟨a', ha'v, ha'b, haa', hNa⟩ :=
    exists_other_neighbor_of_deg3 hreg hvb.ne hva.symm habG
  have ha'c : a' ≠ c := fun h ↦ hacG (h ▸ haa')
  by_cases ha'bG : G.Adj a' b
  · exact diamond_from v a b a' hva.ne hvb.ne ha'v.symm hab haa'.ne ha'b.symm
      hva hvb habG haa' ha'bG.symm (by simp)
  obtain ⟨b', hb'v, hb'a, hbb', hNb⟩ :=
    exists_other_neighbor_of_deg3 hreg hva.ne hvb.symm habG.symm
  have hb'c : b' ≠ c := fun h ↦ hbcG (h ▸ hbb')
  by_cases hb'aG : G.Adj b' a
  · exact diamond_from v a b b' hva.ne hvb.ne hb'v.symm hab hb'a.symm hbb'.ne
      hva hvb habG hb'aG.symm hbb' (by simp)
  have hv_nadj_ac : ¬ G.Adj a c := hacG
  have hv_nadj_bc : ¬ G.Adj b c := hbcG
  have ha_nadj_ba' : ¬ G.Adj b a' := fun h ↦ ha'bG h.symm
  have hb_nadj_ab' : ¬ G.Adj a b' := fun h ↦ hb'aG h.symm
  have hcomp : ((triGraph G).connectedComponentMk v).supp = {v, a, b} := by
    let S : Set V := {v, a, b}
    have hclosed : ∀ x ∈ S, ∀ y, (triGraph G).Adj x y → y ∈ S := by
      intro x hx y ⟨hxy, w, hxw, hyw⟩
      dsimp only [S] at hx
      rcases hx with rfl | rfl | rfl
      · have hm : y ∈ G.neighborSet x := hxy
        rw [hNv] at hm
        rcases hm with rfl | rfl | rfl
        · simp [S]
        · simp [S]
        · exfalso
          have hwm : w ∈ G.neighborSet x := hxw
          rw [hNv] at hwm
          rcases hwm with rfl | rfl | rfl
          · exact hv_nadj_ac hyw.symm
          · exact hv_nadj_bc hyw.symm
          · exact hyw.ne rfl
      · have hm : y ∈ G.neighborSet x := hxy
        rw [hNa] at hm
        rcases hm with rfl | rfl | rfl
        · simp [S]
        · simp [S]
        · exfalso
          have hwm : w ∈ G.neighborSet x := hxw
          rw [hNa] at hwm
          rcases hwm with h_w | h_w | h_w
          · have hm' : y ∈ G.neighborSet v := h_w ▸ hyw.symm
            rw [hNv] at hm'
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm'
            rcases hm' with h_eq | h_eq | h_eq
            · exact hxy.ne h_eq.symm
            · exact ha'b h_eq
            · exact ha'c h_eq
          · exact ha_nadj_ba' (h_w ▸ hyw.symm)
          · exact hyw.ne (Set.mem_singleton_iff.mp h_w).symm
      · have hm : y ∈ G.neighborSet x := hxy
        rw [hNb] at hm
        rcases hm with rfl | rfl | rfl
        · simp [S]
        · simp [S]
        · exfalso
          have hwm : w ∈ G.neighborSet x := hxw
          rw [hNb] at hwm
          rcases hwm with h_w | h_w | h_w
          · have hm' : y ∈ G.neighborSet v := h_w ▸ hyw.symm
            rw [hNv] at hm'
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm'
            rcases hm' with h_eq | h_eq | h_eq
            · exact hb'a h_eq
            · exact hxy.ne h_eq.symm
            · exact hb'c h_eq
          · exact hb_nadj_ab' (h_w ▸ hyw.symm)
          · exact hyw.ne (Set.mem_singleton_iff.mp h_w).symm
    ext y
    rw [ConnectedComponent.mem_supp_iff]
    constructor
    · intro h
      obtain ⟨p⟩ := ConnectedComponent.exact h.symm
      suffices ∀ {u z : V} (q : (triGraph G).Walk u z), u ∈ S → z ∈ S from this p (by simp [S])
      intro u z q hu
      induction q with
      | nil => exact hu
      | cons hadj q ih => exact ih (hclosed _ hu _ hadj)
    · intro hy
      have hvaT : (triGraph G).Adj v a := ⟨hva, b, hvb, habG⟩
      have hvbT : (triGraph G).Adj v b := ⟨hvb, a, hva, habG.symm⟩
      rcases hy with rfl | rfl | rfl
      · rfl
      · exact ConnectedComponent.sound hvaT.symm.reachable
      · exact ConnectedComponent.sound hvbT.symm.reachable
  refine BlockClassification.triangle v a b hva.ne hvb.ne hab hcomp hva hvb habG ?_ ?_ ?_
  · refine ⟨c, ?_, hNv, hacG, hbcG⟩
    rw [hcomp]; rintro (rfl | rfl | rfl); exacts [hvc.ne rfl, hca rfl, hcb rfl]
  · refine ⟨a', ?_, ?_, ?_, ha_nadj_ba'⟩
    · rw [hcomp]; rintro (rfl | rfl | rfl); exacts [ha'v rfl, haa'.ne.symm rfl, ha'b rfl]
    · rw [hNa]
    · intro h
      have hm : a' ∈ G.neighborSet v := h
      rw [hNv] at hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h_eq | h_eq | h_eq
      · exact haa'.ne.symm h_eq
      · exact ha'b h_eq
      · exact ha'c h_eq
  · refine ⟨b', ?_, ?_, ?_, hb_nadj_ab'⟩
    · rw [hcomp]; rintro (rfl | rfl | rfl); exacts [hb'v rfl, hb'a rfl, hbb'.ne.symm rfl]
    · rw [hNb]
    · intro h
      have hm : b' ∈ G.neighborSet v := h
      rw [hNv] at hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h_eq | h_eq | h_eq
      · exact hb'a h_eq
      · exact hbb'.ne.symm h_eq
      · exact hb'c h_eq

end LocalClawFreeCubic

end Papers.arxiv_2610_09565
