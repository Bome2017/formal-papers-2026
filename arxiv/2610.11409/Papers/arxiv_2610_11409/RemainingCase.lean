module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianying Xie, "A linear upper bound for
   Berge saturation numbers", arXiv:2610.11409, https://arxiv.org/abs/2610.11409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Berge
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2610_11409.Construction

import PaperLib.Combinatorics.Hypergraph.BergeSaturation
import Mathlib.Combinatorics.Hall.Basic
import Papers.arxiv_2610_11409.DistinctSubsets

/-!
# Remaining Range: Two Adjacent Vertices and Induced Star Constructions

This module formalizes Section 3.2 of Tianying Xie's *A linear upper bound for Berge saturation
numbers* (`arXiv:2610.11409`): under the remaining conditions (`\label{eq:remaining}`, namely
`3 ≤ k`, `F ≠ ⊥`, `F.vertexCoverNum ≤ k`, and every connected component of `F` contains a cycle),
either deleting two adjacent vertices (Case 1, `ℓ ≤ 1`) or deleting an induced star (Case 2,
`2 ≤ ℓ`, split into Case 2.1 `#S ≤ k` via Hall's theorem and Case 2.2 `k < #S` via a minimum
vertex cover and independent edge-colorings) produces an `InitialConstruction F k`, yielding
`sat_k(n, Berge-F) = O(n)`.

## Main declarations

- `Papers.arxiv_2610_11409.exists_initialConstruction_of_remaining`: constructs an
  `InitialConstruction F k` under the remaining-range hypotheses.
- `Papers.arxiv_2610_11409.bergeSaturationNumber_isBigO_of_remaining`: deduces
  `sat_k(n, Berge-F) = O(n)` in the remaining range under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

## Source correspondence

- `A_linear_upper_bound_for_Berge_saturation_numbers.tex`
  (`arXiv:2610.11409`, Sections 2 and 3.2):
  - `\label{eq:remaining}` (Section 2) and Section 3.2 (Cases 1, 2.1, 2.2):
    `Papers.arxiv_2610_11409.exists_initialConstruction_of_remaining`,
    `Papers.arxiv_2610_11409.bergeSaturationNumber_isBigO_of_remaining`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2610_11409

section ThresholdAndDegreePartition

private def edgeMaxDeg {W : Type*} [Fintype W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (e : Sym2 W) : ℕ :=
  Sym2.lift
    ⟨fun x y ↦ max (F.degree x) (F.degree y), fun x y ↦ max_comm (F.degree x) (F.degree y)⟩ e

private lemma edgeMaxDeg_mk {W : Type*} [Fintype W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (x y : W) :
    edgeMaxDeg F s(x, y) = max (F.degree x) (F.degree y) :=
  rfl

private lemma exists_edge_min_maxDeg {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (hF : F ≠ ⊥) :
    ∃ x₀ y₀ : W, F.Adj x₀ y₀ ∧
      ∀ x y : W, F.Adj x y → max (F.degree x₀) (F.degree y₀) ≤ max (F.degree x) (F.degree y) := by
  classical
  have he_ne : F.edgeFinset.Nonempty := by
    by_contra! hemp
    apply hF
    ext x y
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    have hmem : s(x, y) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    rw [hemp] at hmem
    exact notMem_empty _ hmem
  obtain ⟨e₀, he₀_mem, he₀_min⟩ := F.edgeFinset.exists_min_image (edgeMaxDeg F) he_ne
  have he₀_set : e₀ ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.mp he₀_mem
  rcases e₀ with ⟨x₀, y₀⟩
  have hadj₀ : F.Adj x₀ y₀ := F.mem_edgeSet.mp he₀_set
  refine ⟨x₀, y₀, hadj₀, fun x y hadj ↦ ?_⟩
  have he_mem : s(x, y) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
  simpa [edgeMaxDeg_mk] using he₀_min s(x, y) he_mem

private lemma walk_mem_pair_of_deg_one {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {x₀ y₀ : W} (hadj₀ : F.Adj x₀ y₀)
    (hx₀ : F.degree x₀ = 1) (hy₀ : F.degree y₀ = 1) :
    ∀ {a b : W}, F.Walk a b → (a = x₀ ∨ a = y₀) → (b = x₀ ∨ b = y₀) := by
  intro a b p
  induction p with
  | nil => exact id
  | @cons a c b hac _ ih =>
    intro ha
    apply ih
    rcases ha with rfl | rfl
    · right
      have hcard : #(F.neighborFinset a) ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hx₀]
      exact Finset.card_le_one.mp hcard c ((F.mem_neighborFinset _ _).mpr hac)
        y₀ ((F.mem_neighborFinset _ _).mpr hadj₀)
    · left
      have hcard : #(F.neighborFinset a) ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hy₀]
      exact Finset.card_le_one.mp hcard c ((F.mem_neighborFinset _ _).mpr hac)
        x₀ ((F.mem_neighborFinset _ _).mpr hadj₀.symm)

private lemma two_le_threshold {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj]
    (hcyc : ∀ C : F.ConnectedComponent, ¬ C.toSimpleGraph.IsAcyclic)
    {x₀ y₀ : W} (hadj₀ : F.Adj x₀ y₀) :
    2 ≤ max (F.degree x₀) (F.degree y₀) := by
  classical
  have hx₀_pos : 1 ≤ F.degree x₀ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨y₀, (F.mem_neighborFinset _ _).mpr hadj₀⟩)
  have hy₀_pos : 1 ≤ F.degree y₀ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨x₀, (F.mem_neighborFinset _ _).mpr hadj₀.symm⟩)
  by_contra! hlt
  have hx₀_eq : F.degree x₀ = 1 := by omega
  have hy₀_eq : F.degree y₀ = 1 := by omega
  let C : F.ConnectedComponent := F.connectedComponentMk x₀
  have hC_sub : ∀ z : C, z.1 = x₀ ∨ z.1 = y₀ := by
    intro ⟨z, hz⟩
    have hreach : F.Reachable x₀ z :=
      SimpleGraph.ConnectedComponent.exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C z).mp hz).symm
    obtain ⟨p⟩ := hreach
    exact walk_mem_pair_of_deg_one hadj₀ hx₀_eq hy₀_eq p (Or.inl rfl)
  let f : C → Bool := fun z ↦ decide (z.1 = x₀)
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rcases hC_sub a with ha | ha <;> rcases hC_sub b with hb | hb
    · exact ha.trans hb.symm
    · simp only [f, ha, hb, decide_true, hadj₀.ne.symm, decide_false, Bool.true_eq_false] at hab
    · simp only [f, ha, hb, hadj₀.ne.symm, decide_false, decide_true, Bool.false_eq_true] at hab
    · exact ha.trans hb.symm
  have hcard : ENat.card C ≤ 2 := by
    have hle := ENat.card_le_card_of_injective hf_inj
    simpa using hle
  exact hcyc C (SimpleGraph.IsAcyclic.of_card_le_two hcard)

private lemma lowDeg_indep {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {d : ℕ}
    (hd_le : ∀ x y : W, F.Adj x y → d ≤ max (F.degree x) (F.degree y))
    {x y : W} (hx : F.degree x < d) (hy : F.degree y < d) : ¬ F.Adj x y := by
  intro hadj
  have h := hd_le x y hadj
  omega

private lemma two_le_card_highDeg {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (hF : F ≠ ⊥)
    (hcyc : ∀ C : F.ConnectedComponent, ¬ C.toSimpleGraph.IsAcyclic) {d : ℕ}
    (hd_le : ∀ x y : W, F.Adj x y → d ≤ max (F.degree x) (F.degree y)) :
    2 ≤ #(Finset.univ.filter (fun v : W ↦ d ≤ F.degree v)) := by
  classical
  let A : Finset W := Finset.univ.filter (fun v ↦ d ≤ F.degree v)
  change 2 ≤ #A
  by_contra! hlt
  have hA_eq : #A = 0 ∨ #A = 1 := by omega
  rcases hA_eq with hzero | hone
  · have hA_empty : A = ∅ := Finset.card_eq_zero.mp hzero
    apply hF
    ext x y
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    have hmax := hd_le x y hadj
    have hor : x ∈ A ∨ y ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hA_empty] at hor
    rcases hor with h | h <;> exact notMem_empty _ h
  · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hone
    have hF_acyc : F.IsAcyclic := by
      refine SimpleGraph.isAcyclic_of_forall_adj_eq_left (x₀ := x₀) fun u v hadj ↦ ?_
      have hmax := hd_le u v hadj
      have hor : u ∈ A ∨ v ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hx₀] at hor
      rcases hor with hu | hv
      · exact Or.inl (Finset.mem_singleton.mp hu)
      · exact Or.inr (Finset.mem_singleton.mp hv)
    let C : F.ConnectedComponent := F.connectedComponentMk x₀
    exact hcyc C (hF_acyc.isTree_connectedComponent C).isAcyclic

end ThresholdAndDegreePartition

section CaseOneTwoAdjacent

private lemma case1_pair_exists {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {d : ℕ}
    (hd_le : ∀ x y : W, F.Adj x y → d ≤ max (F.degree x) (F.degree y))
    {x₀ y₀ : W} (hadj₀ : F.Adj x₀ y₀) (hd_eq : max (F.degree x₀) (F.degree y₀) = d)
    {u : W} (hu_deg : F.degree u = d)
    (hℓ : #(F.neighborFinset u ∩ Finset.univ.filter (fun v ↦ F.degree v < d)) ≤ 1)
    (hmax_ℓ : ∀ w : W, F.degree w = d →
      #(F.neighborFinset w ∩ Finset.univ.filter (fun v ↦ F.degree v < d)) ≤
        #(F.neighborFinset u ∩ Finset.univ.filter (fun v ↦ F.degree v < d))) :
    ∃ u₁ v₁ : W, F.Adj u₁ v₁ ∧ F.degree u₁ = d ∧ F.degree v₁ ≤ d ∧
      (∀ z ∈ F.neighborFinset u₁, z ≠ v₁ → d ≤ F.degree z) ∧
      (∀ z ∈ F.neighborFinset v₁, z ≠ u₁ → d ≤ F.degree z) := by
  let L : Finset W := Finset.univ.filter (fun v ↦ F.degree v < d)
  change #(F.neighborFinset u ∩ L) ≤ 1 at hℓ
  change ∀ w : W, F.degree w = d →
    #(F.neighborFinset w ∩ L) ≤ #(F.neighborFinset u ∩ L) at hmax_ℓ
  by_cases hℓ0 : #(F.neighborFinset u ∩ L) = 0
  · have hnoL : ∀ w : W, F.degree w = d → F.neighborFinset w ∩ L = ∅ := by
      intro w hw
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hℓ0 ▸ hmax_ℓ w hw))
    have hcase : ∃ u₁ v₁ : W, F.Adj u₁ v₁ ∧ F.degree u₁ = d ∧ F.degree v₁ ≤ d := by
      rcases max_cases (F.degree x₀) (F.degree y₀) with ⟨hmax, hle⟩ | ⟨hmax, hlt⟩
      · exact ⟨x₀, y₀, hadj₀, hmax.symm.trans hd_eq, hle.trans_eq (hmax.symm.trans hd_eq)⟩
      · exact ⟨y₀, x₀, hadj₀.symm, hmax.symm.trans hd_eq, hlt.le.trans_eq (hmax.symm.trans hd_eq)⟩
    obtain ⟨u₁, v₁, hadj₁, hu₁_deg, hv₁_le⟩ := hcase
    have hu₁_empty : F.neighborFinset u₁ ∩ L = ∅ := hnoL u₁ hu₁_deg
    have hv₁_notL : v₁ ∉ L := by
      intro hvL
      have hmem : v₁ ∈ F.neighborFinset u₁ ∩ L :=
        Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr hadj₁, hvL⟩
      rw [hu₁_empty] at hmem
      exact notMem_empty _ hmem
    have hv₁_deg : F.degree v₁ = d := by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv₁_notL
      omega
    have hv₁_empty : F.neighborFinset v₁ ∩ L = ∅ := hnoL v₁ hv₁_deg
    refine ⟨u₁, v₁, hadj₁, hu₁_deg, hv₁_le, ?_, ?_⟩
    · intro z hz _
      by_contra! hlt
      have hmem : z ∈ F.neighborFinset u₁ ∩ L :=
        Finset.mem_inter.mpr ⟨hz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      rw [hu₁_empty] at hmem
      exact notMem_empty _ hmem
    · intro z hz _
      by_contra! hlt
      have hmem : z ∈ F.neighborFinset v₁ ∩ L :=
        Finset.mem_inter.mpr ⟨hz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      rw [hv₁_empty] at hmem
      exact notMem_empty _ hmem
  · have hℓ1 : #(F.neighborFinset u ∩ L) = 1 := by omega
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hℓ1
    have hv_mem : v ∈ F.neighborFinset u ∩ L := hv_eq ▸ Finset.mem_singleton_self v
    have hadj_uv : F.Adj u v := (F.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hv_mem).1
    have hv_L : F.degree v < d := (Finset.mem_filter.mp (Finset.mem_inter.mp hv_mem).2).2
    refine ⟨u, v, hadj_uv, hu_deg, hv_L.le, ?_, ?_⟩
    · intro z hz hzv
      by_contra! hlt
      have hmem : z ∈ F.neighborFinset u ∩ L :=
        Finset.mem_inter.mpr ⟨hz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      rw [hv_eq, Finset.mem_singleton] at hmem
      exact hzv hmem
    · intro z hz _
      by_contra! hlt
      exact lowDeg_indep hd_le hv_L hlt ((F.mem_neighborFinset _ _).mp hz)

private lemma case1_initialConstruction {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (hk : 3 ≤ k) {d : ℕ} (hd : 2 ≤ d)
    (hd_le : ∀ x y : W, F.Adj x y → d ≤ max (F.degree x) (F.degree y))
    {x₀ y₀ : W} (hadj₀ : F.Adj x₀ y₀) (hd_eq : max (F.degree x₀) (F.degree y₀) = d)
    {u : W} (hu_deg : F.degree u = d)
    (hℓ : #(F.neighborFinset u ∩ Finset.univ.filter (fun v ↦ F.degree v < d)) ≤ 1)
    (hmax_ℓ : ∀ w : W, F.degree w = d →
      #(F.neighborFinset w ∩ Finset.univ.filter (fun v ↦ F.degree v < d)) ≤
        #(F.neighborFinset u ∩ Finset.univ.filter (fun v ↦ F.degree v < d))) :
    Nonempty (InitialConstruction F k) := by
  classical
  obtain ⟨u₁, v₁, hadj₁, hu₁_deg, hv₁_le, hu₁_nbr, hv₁_nbr⟩ :=
    case1_pair_exists hd_le hadj₀ hd_eq hu_deg hℓ hmax_ℓ
  let r : ℕ := d - 1
  have hr_pos : 1 ≤ r := by dsimp only [r]; omega
  let R : Finset W := {u₁, v₁}
  let A : Finset W := Finset.univ.filter (fun w ↦ d ≤ F.degree w)
  let S : Finset W := A \ R
  let U : Finset W := (F.neighborFinset u₁).erase v₁
  let V' : Finset W := (F.neighborFinset v₁).erase u₁
  have hQu_eq : (F.neighborFinset u₁) \ R = U := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, R, U, Finset.mem_erase]
    constructor
    · rintro ⟨hz, hnot⟩
      refine ⟨fun hzv ↦ hnot (Or.inr hzv), hz⟩
    · rintro ⟨hzv, hz⟩
      refine ⟨hz, ?_⟩
      rintro (rfl | rfl)
      · exact ((F.mem_neighborFinset _ _).mp hz).ne rfl
      · exact hzv rfl
  have hQv_eq : (F.neighborFinset v₁) \ R = V' := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, R, V', Finset.mem_erase]
    constructor
    · rintro ⟨hz, hnot⟩
      refine ⟨fun hzu ↦ hnot (Or.inl hzu), hz⟩
    · rintro ⟨hzu, hz⟩
      refine ⟨hz, ?_⟩
      rintro (rfl | rfl)
      · exact hzu rfl
      · exact ((F.mem_neighborFinset _ _).mp hz).ne rfl
  have hU_sub : U ⊆ S := by
    intro z hz
    obtain ⟨hzv, hzN⟩ := Finset.mem_erase.mp hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁_nbr z hzN hzv⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, R]
    rintro (rfl | rfl)
    · exact ((F.mem_neighborFinset _ _).mp hzN).ne rfl
    · exact hzv rfl
  have hV'_sub : V' ⊆ S := by
    intro z hz
    obtain ⟨hzu, hzN⟩ := Finset.mem_erase.mp hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁_nbr z hzN hzu⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, R]
    rintro (rfl | rfl)
    · exact hzu rfl
    · exact ((F.mem_neighborFinset _ _).mp hzN).ne rfl
  have hU_card : #U = r := by
    rw [Finset.card_erase_of_mem ((F.mem_neighborFinset _ _).mpr hadj₁),
      SimpleGraph.card_neighborFinset_eq_degree, hu₁_deg]
  have hV'_card : #V' ≤ r := by
    rw [Finset.card_erase_of_mem ((F.mem_neighborFinset _ _).mpr hadj₁.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    dsimp only [r]
    omega
  have hR_acyc : (F.induce (R : Set W)).IsAcyclic := by
    refine SimpleGraph.IsAcyclic.of_card_le_two ?_
    have hle : #(R : Finset W) ≤ 2 := by
      simpa [R] using Finset.card_insert_le u₁ ({v₁} : Finset W)
    simpa [ENat.card_eq_coe_fintype_card] using hle
  have hR_adj_S : ∀ v ∈ R, ∀ w : W, w ∉ R → F.Adj v w → d ≤ F.degree w := by
    intro v hv w hw hadj
    simp only [Finset.mem_insert, Finset.mem_singleton, R] at hv hw
    rcases hv with rfl | rfl
    · exact hu₁_nbr w ((F.mem_neighborFinset _ _).mpr hadj) (fun h ↦ hw (Or.inr h))
    · exact hv₁_nbr w ((F.mem_neighborFinset _ _).mpr hadj) (fun h ↦ hw (Or.inl h))
  let eU : Fin r ≃ U := (Fintype.equivFinOfCardEq (by simpa using hU_card)).symm
  by_cases hVU : V' ⊆ U
  · let P : Fin r → Finset W := fun j ↦ {(eU j).1}
    refine ⟨{
      hk := by omega
      d := d
      hd := hd
      R := R
      hR_nonempty_inter := ⟨u₁, Finset.mem_insert_self u₁ _, hu₁_deg.ge⟩
      hR_acyclic := hR_acyc
      hR_adj_S := hR_adj_S
      q := r
      t := 1
      hq_pos := hr_pos
      hq_le := le_rfl
      ht_lt := by omega
      P := P
      hP_inj := fun i j hEq ↦
        eU.injective (Subtype.ext (Finset.singleton_injective hEq))
      hP_sub := fun j ↦ Finset.singleton_subset_iff.mpr (hU_sub (eU j).2)
      hP_card := fun _ ↦ Finset.card_singleton _
      hmatch := fun ⟨v, hv⟩ ↦ by
        have hmatch_U : HasSubsetMatching P U := by
          refine (hasSubsetMatching_iff P U).mpr ⟨⟨fun z ↦ eU.symm ⟨z.1, z.2⟩, fun a b h ↦ ?_⟩,
            fun z ↦ ?_⟩
          · exact Subtype.ext (congrArg Subtype.val (eU.symm.injective h))
          · simp [P]
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · rwa [hQu_eq]
        · have hvv : v = v₁ := Finset.mem_singleton.mp hv'
          subst hvv
          rw [hQv_eq]
          exact hmatch_U.mono_subset hVU }⟩
  · obtain ⟨z₀, hz₀_V', hz₀_notU⟩ := Finset.not_subset.mp hVU
    have hrS : r + 1 ≤ #S := by
      have hsub : insert z₀ U ⊆ S := Finset.insert_subset_iff.mpr ⟨hV'_sub hz₀_V', hU_sub⟩
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem hz₀_notU, hU_card] at hcard
    have ht_le : 2 ≤ #S := by omega
    have hr_choose : r ≤ (#S).choose 2 := by
      have h2r : 2 * r ≤ (r + 1) * r := Nat.mul_le_mul_right r (by omega : 2 ≤ r + 1)
      have hch1 : r ≤ (r + 1).choose 2 := by
        rw [Nat.choose_two_right]
        simp only [Nat.add_sub_cancel]
        omega
      exact hch1.trans (Nat.choose_le_choose 2 hrS)
    have hV'_emb_ne : Nonempty (V' ↪ Fin r) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      simpa [Fintype.card_coe, Fintype.card_fin] using hV'_card
    obtain ⟨g⟩ := hV'_emb_ne
    let P₀ : Fin r → Finset W := fun i ↦
      insert (eU i).1 ((V'.attach.filter (fun y ↦ g y = i)).image Subtype.val)
    have hP₀_sub : ∀ i, P₀ i ⊆ S := by
      intro i
      refine Finset.insert_subset_iff.mpr ⟨hU_sub (eU i).2, ?_⟩
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact hV'_sub y.2
    have hP₀_card : ∀ i, #(P₀ i) ≤ 2 := by
      intro i
      have hfilt : #(V'.attach.filter (fun y ↦ g y = i)) ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        have ha' : g a = i := (Finset.mem_filter.mp ha).2
        have hb' : g b = i := (Finset.mem_filter.mp hb).2
        exact g.injective (ha'.trans hb'.symm)
      have himg : #((V'.attach.filter (fun y ↦ g y = i)).image Subtype.val) ≤ 1 :=
        Finset.card_image_le.trans hfilt
      exact (Finset.card_insert_le _ _).trans (by omega)
    obtain ⟨P, hP_inj, hP_sub_card, hP_match⟩ :=
      exists_distinct_subsets_preserving_matching P₀ hP₀_sub hP₀_card ht_le hr_choose
    have hmatch_U : HasSubsetMatching P₀ U := by
      refine (hasSubsetMatching_iff P₀ U).mpr ⟨⟨fun z ↦ eU.symm ⟨z.1, z.2⟩, fun a b h ↦ ?_⟩,
        fun z ↦ ?_⟩
      · exact Subtype.ext (congrArg Subtype.val (eU.symm.injective h))
      · simp [P₀]
    have hmatch_V' : HasSubsetMatching P₀ V' := by
      refine (hasSubsetMatching_iff P₀ V').mpr ⟨g, fun z ↦ Finset.mem_insert_of_mem ?_⟩
      refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
    refine ⟨{
      hk := by omega
      d := d
      hd := hd
      R := R
      hR_nonempty_inter := ⟨u₁, Finset.mem_insert_self u₁ _, hu₁_deg.ge⟩
      hR_acyclic := hR_acyc
      hR_adj_S := hR_adj_S
      q := r
      t := 2
      hq_pos := hr_pos
      hq_le := le_rfl
      ht_lt := by omega
      P := P
      hP_inj := hP_inj
      hP_sub := fun j ↦ (hP_sub_card j).1
      hP_card := fun j ↦ (hP_sub_card j).2
      hmatch := fun ⟨v, hv⟩ ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · rw [hQu_eq]; exact hP_match U hmatch_U
        · have hvv : v = v₁ := Finset.mem_singleton.mp hv'
          subst hvv
          rw [hQv_eq]; exact hP_match V' hmatch_V' }⟩

end CaseOneTwoAdjacent

section CaseTwoStarSetup

private lemma walk_mem_triple_of_deg_two {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {u x y : W}
    (hux : F.Adj u x) (huy : F.Adj u y) (hxy : x ≠ y)
    (hu_deg : F.degree u = 2) (hx_deg : F.degree x = 1) (hy_deg : F.degree y = 1) :
    ∀ {a b : W}, F.Walk a b → (a = u ∨ a = x ∨ a = y) → (b = u ∨ b = x ∨ b = y) := by
  classical
  have hu_nbr : ∀ z, F.Adj u z → z = x ∨ z = y := by
    intro z hzu
    by_contra! hne
    have hsub : ({z, x, y} : Finset W) ⊆ F.neighborFinset u := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact (F.mem_neighborFinset _ _).mpr (by assumption)
    have hcard3 : #({z, x, y} : Finset W) = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
      simp [hne.1, hne.2]
    have hle := Finset.card_le_card hsub
    rw [hcard3, SimpleGraph.card_neighborFinset_eq_degree, hu_deg] at hle
    omega
  intro a b p
  induction p with
  | nil => exact id
  | @cons a c b hac _ ih =>
    intro ha
    apply ih
    rcases ha with rfl | rfl | rfl
    · rcases hu_nbr c hac with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · left
      have hcard : #(F.neighborFinset a) ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hx_deg]
      exact Finset.card_le_one.mp hcard c ((F.mem_neighborFinset _ _).mpr hac)
        u ((F.mem_neighborFinset _ _).mpr hux.symm)
    · left
      have hcard : #(F.neighborFinset a) ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hy_deg]
      exact Finset.card_le_one.mp hcard c ((F.mem_neighborFinset _ _).mpr hac)
        u ((F.mem_neighborFinset _ _).mpr huy.symm)

private lemma case2_threshold_ge_three {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj]
    (hcyc : ∀ C : F.ConnectedComponent, ¬ C.toSimpleGraph.IsAcyclic) {d : ℕ} (hd : 2 ≤ d)
    {u : W} (hu_deg : F.degree u = d)
    (hℓ : 2 ≤ #(F.neighborFinset u ∩ Finset.univ.filter (fun v ↦ F.degree v < d))) :
    3 ≤ d := by
  by_contra! hlt
  have hd2 : d = 2 := by omega
  subst hd2
  let L : Finset W := Finset.univ.filter (fun v ↦ F.degree v < 2)
  change 2 ≤ #(F.neighborFinset u ∩ L) at hℓ
  have h1lt : 1 < #(F.neighborFinset u ∩ L) := by omega
  obtain ⟨x, hx_mem, y, hy_mem, hxy⟩ := Finset.one_lt_card.mp h1lt
  have hux : F.Adj u x := (F.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx_mem).1
  have huy : F.Adj u y := (F.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy_mem).1
  have hx_lt : F.degree x < 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx_mem).2).2
  have hy_lt : F.degree y < 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy_mem).2).2
  have hx_pos : 1 ≤ F.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨u, (F.mem_neighborFinset _ _).mpr hux.symm⟩)
  have hy_pos : 1 ≤ F.degree y := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨u, (F.mem_neighborFinset _ _).mpr huy.symm⟩)
  have hx_deg : F.degree x = 1 := by omega
  have hy_deg : F.degree y = 1 := by omega
  let C : F.ConnectedComponent := F.connectedComponentMk u
  have huC : u ∈ C := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hC_sub : ∀ z : C, z.1 = u ∨ z.1 = x ∨ z.1 = y := by
    intro ⟨z, hz⟩
    have hreach : F.Reachable u z :=
      SimpleGraph.ConnectedComponent.exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C z).mp hz).symm
    obtain ⟨p⟩ := hreach
    exact walk_mem_triple_of_deg_two hux huy hxy hu_deg hx_deg hy_deg p (Or.inl rfl)
  have hC_acyc : C.toSimpleGraph.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_eq_left (x₀ := ⟨u, huC⟩) fun a b hadj ↦ ?_
    have hadjF : F.Adj a.1 b.1 := (C.toSimpleGraph_adj a.2 b.2).mp hadj
    rcases hC_sub a with ha | ha | ha
    · exact Or.inl (Subtype.ext ha)
    · right
      apply Subtype.ext
      have hcard : #(F.neighborFinset a.1) ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, ha, hx_deg]
      exact Finset.card_le_one.mp hcard b.1 ((F.mem_neighborFinset _ _).mpr hadjF)
        u ((F.mem_neighborFinset _ _).mpr (ha ▸ hux.symm))
    · right
      apply Subtype.ext
      have hcard : #(F.neighborFinset a.1) ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, ha, hy_deg]
      exact Finset.card_le_one.mp hcard b.1 ((F.mem_neighborFinset _ _).mpr hadjF)
        u ((F.mem_neighborFinset _ _).mpr (ha ▸ huy.symm))
  exact hcyc C hC_acyc

private lemma star_induce_acyclic {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {d : ℕ}
    (hd_le : ∀ x y : W, F.Adj x y → d ≤ max (F.degree x) (F.degree y)) (u : W) :
    (F.induce ((insert u (F.neighborFinset u ∩
      Finset.univ.filter (fun v ↦ F.degree v < d)) : Finset W) : Set W)).IsAcyclic := by
  let R : Finset W := insert u (F.neighborFinset u ∩ Finset.univ.filter (fun v ↦ F.degree v < d))
  have huR : u ∈ (R : Set W) := Finset.mem_coe.mpr (Finset.mem_insert_self u _)
  refine SimpleGraph.isAcyclic_of_forall_adj_eq_left (x₀ := ⟨u, huR⟩) fun a b hadj ↦ ?_
  by_contra! hne
  have ha_not : a.1 ≠ u := fun h ↦ hne.1 (Subtype.ext h)
  have hb_not : b.1 ≠ u := fun h ↦ hne.2 (Subtype.ext h)
  have ha_mem : a.1 ∈ F.neighborFinset u ∩ Finset.univ.filter (fun v ↦ F.degree v < d) :=
    (Finset.mem_insert.mp (Finset.mem_coe.mp a.2)).resolve_left ha_not
  have hb_mem : b.1 ∈ F.neighborFinset u ∩ Finset.univ.filter (fun v ↦ F.degree v < d) :=
    (Finset.mem_insert.mp (Finset.mem_coe.mp b.2)).resolve_left hb_not
  have ha_lt : F.degree a.1 < d := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_mem).2).2
  have hb_lt : F.degree b.1 < d := (Finset.mem_filter.mp (Finset.mem_inter.mp hb_mem).2).2
  exact lowDeg_indep hd_le ha_lt hb_lt hadj

private lemma star_adj_S {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {d : ℕ}
    (hd_le : ∀ x y : W, F.Adj x y → d ≤ max (F.degree x) (F.degree y)) (u : W) :
    ∀ v ∈ insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d)),
      ∀ w : W, w ∉ insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d)) →
        F.Adj v w → d ≤ F.degree w := by
  intro v hv w hw hadj
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · by_contra! hlt
    apply hw
    exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
      ⟨(F.mem_neighborFinset _ _).mpr hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
  · have hv_lt : F.degree v < d := (Finset.mem_filter.mp (Finset.mem_inter.mp hv').2).2
    by_contra! hlt
    exact lowDeg_indep hd_le hv_lt hlt hadj

private lemma star_Q_sub_S {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {d : ℕ}
    (hd_le : ∀ x y : W, F.Adj x y → d ≤ max (F.degree x) (F.degree y)) (u : W) :
    let R := insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d))
    let S := Finset.univ.filter (fun z : W ↦ d ≤ F.degree z) \ R
    ∀ v ∈ R, (F.neighborFinset v) \ R ⊆ S := by
  intro R S v hv w hw
  obtain ⟨hwN, hwR⟩ := Finset.mem_sdiff.mp hw
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    star_adj_S hd_le u v hv w hwR ((F.mem_neighborFinset _ _).mp hwN)⟩, hwR⟩

private lemma star_Q_card_le {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {d : ℕ} (u : W) (hu_deg : F.degree u = d)
    (hℓ : 2 ≤ #(F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d))) :
    let R := insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d))
    ∀ v ∈ R, #((F.neighborFinset v) \ R) ≤ d - 2 := by
  intro R v hv
  let L : Finset W := Finset.univ.filter (fun z ↦ F.degree z < d)
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · have hsub : (F.neighborFinset v) \ R ⊆
        (F.neighborFinset v) \ (F.neighborFinset v ∩ L) := by
      intro z hz
      obtain ⟨hzN, hzR⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨hzN, fun hmem ↦ hzR (Finset.mem_insert_of_mem hmem)⟩
    have hcard : #((F.neighborFinset v) \ (F.neighborFinset v ∩ L)) =
        #(F.neighborFinset v) - #(F.neighborFinset v ∩ L) :=
      Finset.card_sdiff_of_subset Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, hu_deg] at hle
    change 2 ≤ #(F.neighborFinset v ∩ L) at hℓ
    omega
  · have huv : F.Adj u v := (F.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hv').1
    have hv_lt : F.degree v < d := (Finset.mem_filter.mp (Finset.mem_inter.mp hv').2).2
    have hsub : (F.neighborFinset v) \ R ⊆ (F.neighborFinset v).erase u := by
      intro z hz
      obtain ⟨hzN, hzR⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_erase.mpr ⟨fun hzu ↦ hzR (hzu ▸ Finset.mem_insert_self u _), hzN⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((F.mem_neighborFinset _ _).mpr huv.symm),
      SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega

private lemma star_S_nonempty {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {d : ℕ} (u : W)
    (hA2 : 2 ≤ #(Finset.univ.filter (fun z : W ↦ d ≤ F.degree z))) :
    let R := insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d))
    let S := Finset.univ.filter (fun z : W ↦ d ≤ F.degree z) \ R
    1 ≤ #S := by
  intro R S
  let A : Finset W := Finset.univ.filter (fun z ↦ d ≤ F.degree z)
  change 2 ≤ #A at hA2
  have h1lt : 1 < #A := by omega
  obtain ⟨a, haA, b, hbA, hab⟩ := Finset.one_lt_card.mp h1lt
  have hchoice : ∃ s ∈ A, s ≠ u := by
    by_cases hau : a = u
    · exact ⟨b, hbA, fun hbu ↦ hab (hau.trans hbu.symm)⟩
    · exact ⟨a, haA, hau⟩
  obtain ⟨s, hsA, hsu⟩ := hchoice
  have hsR : s ∉ R := by
    intro hs_mem
    rcases Finset.mem_insert.mp hs_mem with rfl | hs'
    · exact hsu rfl
    · have hs_lt : F.degree s < d := (Finset.mem_filter.mp (Finset.mem_inter.mp hs').2).2
      have hs_ge : d ≤ F.degree s := (Finset.mem_filter.mp hsA).2
      omega
  exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨s, Finset.mem_sdiff.mpr ⟨hsA, hsR⟩⟩)

end CaseTwoStarSetup

section CaseTwoSmallS

private lemma case2_smallS_initialConstruction {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (hk : 3 ≤ k) {d : ℕ} (hd : 3 ≤ d)
    (hd_le : ∀ x y : W, F.Adj x y → d ≤ max (F.degree x) (F.degree y))
    {u : W} (hu_deg : F.degree u = d)
    (hℓ : 2 ≤ #(F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d)))
    (hA2 : 2 ≤ #(Finset.univ.filter (fun z : W ↦ d ≤ F.degree z)))
    (hc_le : #(Finset.univ.filter (fun z : W ↦ d ≤ F.degree z) \
      insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d))) ≤ k) :
    Nonempty (InitialConstruction F k) := by
  classical
  let R : Finset W := insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d))
  let A : Finset W := Finset.univ.filter (fun z ↦ d ≤ F.degree z)
  let S : Finset W := A \ R
  change #S ≤ k at hc_le
  let r : ℕ := d - 1
  let c : ℕ := #S
  have hr_def : r = d - 1 := rfl
  have hc_def : c = #S := rfl
  have hc_pos : 1 ≤ c := star_S_nonempty u hA2
  have hR_acyc : (F.induce (R : Set W)).IsAcyclic := star_induce_acyclic hd_le u
  have hR_adj_S := star_adj_S hd_le u
  have hQ_sub := star_Q_sub_S hd_le u
  have hQ_card := star_Q_card_le u hu_deg hℓ
  by_cases hc1 : c = 1
  · refine ⟨{
      hk := by omega
      d := d
      hd := by omega
      R := R
      hR_nonempty_inter := ⟨u, Finset.mem_insert_self u _, hu_deg.ge⟩
      hR_acyclic := hR_acyc
      hR_adj_S := hR_adj_S
      q := 1
      t := 1
      hq_pos := le_rfl
      hq_le := by omega
      ht_lt := by omega
      P := fun _ ↦ S
      hP_inj := fun i j _ ↦ Fin.ext (by omega)
      hP_sub := fun _ ↦ le_rfl
      hP_card := fun _ ↦ hc1
      hmatch := fun ⟨v, hv⟩ ↦ by
        let Q := (F.neighborFinset v) \ R
        have hQ_le1 : #Q ≤ 1 := by
          have hle : #Q ≤ #S := Finset.card_le_card (hQ_sub v hv)
          omega
        have hemb : Nonempty (Q ↪ Fin 1) := by
          refine Function.Embedding.nonempty_of_card_le ?_
          simpa [Fintype.card_coe, Fintype.card_fin] using hQ_le1
        obtain ⟨ρ⟩ := hemb
        exact (hasSubsetMatching_iff _ Q).mpr ⟨ρ, fun z ↦ hQ_sub v hv z.2⟩ }⟩
  · have hc2 : 2 ≤ c := by omega
    let q : ℕ := min r c
    have hq_def : q = min r c := rfl
    have hq_ge2 : 2 ≤ q := le_min (by omega) hc2
    have hq_le_c : q ≤ c := min_le_right r c
    have hq_le_r : q ≤ r := min_le_left r c
    have hs_emb : Nonempty (Fin q ↪ S) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      simpa [Fintype.card_coe, Fintype.card_fin] using hq_le_c
    obtain ⟨s⟩ := hs_emb
    let P : Fin q → Finset W := fun j ↦ S.erase (s j).1
    have hP_inj : Function.Injective P := by
      intro i j hEq
      by_contra hne
      have hne_val : (s j).1 ≠ (s i).1 := fun h ↦ hne (s.injective (Subtype.ext h)).symm
      have hmem_Pi : (s j).1 ∈ P i := Finset.mem_erase.mpr ⟨hne_val, (s j).2⟩
      rw [hEq] at hmem_Pi
      exact (Finset.mem_erase.mp hmem_Pi).1 rfl
    have hP_sub : ∀ j, P j ⊆ S := fun j ↦ Finset.erase_subset _ S
    have hP_card : ∀ j, #(P j) = c - 1 := fun j ↦ Finset.card_erase_of_mem (s j).2
    refine ⟨{
      hk := by omega
      d := d
      hd := by omega
      R := R
      hR_nonempty_inter := ⟨u, Finset.mem_insert_self u _, hu_deg.ge⟩
      hR_acyclic := hR_acyc
      hR_adj_S := hR_adj_S
      q := q
      t := c - 1
      hq_pos := by omega
      hq_le := hq_le_r
      ht_lt := by omega
      P := P
      hP_inj := hP_inj
      hP_sub := hP_sub
      hP_card := hP_card
      hmatch := fun ⟨v, hv⟩ ↦ by
        let Q : Finset W := (F.neighborFinset v) \ R
        let tHall : Q → Finset (Fin q) := fun z ↦ Finset.univ.filter (fun j ↦ z.1 ∈ P j)
        have hhall : ∀ T : Finset Q, #T ≤ #(T.biUnion tHall) := by
          intro T
          rcases Nat.lt_trichotomy #T 1 with hT0 | hT1 | hT2
          · have : #T = 0 := by omega
            omega
          · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hT1
            have hbi : T.biUnion tHall = tHall z := by rw [hz, Finset.singleton_biUnion]
            rw [hbi, hT1]
            have hsub_compl : Finset.univ \ tHall z ⊆
                Finset.univ.filter (fun j : Fin q ↦ (s j).1 = z.1) := by
              intro j hj
              have hj_not : j ∉ tHall z := (Finset.mem_sdiff.mp hj).2
              simp only [tHall, Finset.mem_filter, Finset.mem_univ, true_and, P,
                Finset.mem_erase, not_and] at hj_not
              have hnot_eq : (s j).1 = z.1 := by
                by_contra hne
                exact hj_not (fun h ↦ hne h.symm) (hQ_sub v hv z.2)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_eq⟩
            have hle1 : #(Finset.univ \ tHall z) ≤ 1 := by
              refine (Finset.card_le_card hsub_compl).trans (Finset.card_le_one.mpr ?_)
              intro i hi j hj
              have hi' : (s i).1 = z.1 := (Finset.mem_filter.mp hi).2
              have hj' : (s j).1 = z.1 := (Finset.mem_filter.mp hj).2
              exact s.injective (Subtype.ext (hi'.trans hj'.symm))
            have hsd := Finset.card_sdiff_of_subset (Finset.subset_univ (tHall z))
            rw [Finset.card_univ, Fintype.card_fin] at hsd
            omega
          · have h2le : 2 ≤ #T := by omega
            have h1lt : 1 < #T := by omega
            obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp h1lt
            have hall_univ : T.biUnion tHall = Finset.univ := by
              refine Finset.eq_univ_iff_forall.mpr fun j ↦ Finset.mem_biUnion.mpr ?_
              by_cases h1 : (s j).1 = z₁.1
              · refine ⟨z₂, hz₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                refine Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext (h.trans h1).symm), ?_⟩
                exact hQ_sub v hv z₂.2
              · refine ⟨z₁, hz₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                exact Finset.mem_erase.mpr ⟨fun h ↦ h1 h.symm, hQ_sub v hv z₁.2⟩
            rw [hall_univ, Finset.card_univ, Fintype.card_fin]
            have hT_le_Q : #T ≤ #Q := by
              have hle := Finset.card_le_univ T
              simpa [Fintype.card_coe] using hle
            have hQ_le_r : #Q ≤ r := (hQ_card v hv).trans (by omega : d - 2 ≤ r)
            have hQ_le_c : #Q ≤ c := Finset.card_le_card (hQ_sub v hv)
            exact hT_le_Q.trans (le_min hQ_le_r hQ_le_c)
        obtain ⟨ρ, hρ_inj, hρ_mem⟩ :=
          (Finset.all_card_le_biUnion_card_iff_exists_injective tHall).mp hhall
        exact (hasSubsetMatching_iff P Q).mpr
          ⟨⟨ρ, hρ_inj⟩, fun z ↦ (Finset.mem_filter.mp (hρ_mem z)).2⟩ }⟩

end CaseTwoSmallS

section CaseTwoLargeS

private lemma case2_largeS_B_nonempty {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {d : ℕ} (hd : 3 ≤ d)
    {u : W} (hu_deg : F.degree u = d) {K : Finset W} (hK_cov : F.IsVertexCover (K : Set W))
    (hK_lt_S : #K < #(Finset.univ.filter (fun z : W ↦ d ≤ F.degree z) \
      insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d)))) :
    (K ∩ (Finset.univ.filter (fun z : W ↦ d ≤ F.degree z) \
      insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d)))).Nonempty := by
  classical
  let R : Finset W := insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d))
  let A : Finset W := Finset.univ.filter (fun z ↦ d ≤ F.degree z)
  let S : Finset W := A \ R
  change #K < #S at hK_lt_S
  change (K ∩ S).Nonempty
  by_contra hB
  rw [Finset.not_nonempty_iff_eq_empty] at hB
  have hK_deg : ∀ x ∈ K, F.degree x ≤ d := by
    intro x hxK
    have hx_notS : x ∉ S := fun hxS ↦ notMem_empty x (hB ▸ Finset.mem_inter.mpr ⟨hxK, hxS⟩)
    by_cases hxA : x ∈ A
    · have hxR : x ∈ R := by
        by_contra hnot
        exact hx_notS (Finset.mem_sdiff.mpr ⟨hxA, hnot⟩)
      rcases Finset.mem_insert.mp hxR with rfl | hx'
      · exact hu_deg.le
      · have hx_lt : F.degree x < d := (Finset.mem_filter.mp (Finset.mem_inter.mp hx').2).2
        have hx_ge : d ≤ F.degree x := (Finset.mem_filter.mp hxA).2
        omega
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxA
      exact hxA.le
  have hS_sum : d * #S ≤ ∑ s ∈ S, ∑ x ∈ K, if F.Adj s x then 1 else 0 := by
    calc d * #S = ∑ _s ∈ S, d := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ s ∈ S, F.degree s := Finset.sum_le_sum fun s hs ↦
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2
      _ = ∑ s ∈ S, ∑ x ∈ K, if F.Adj s x then 1 else 0 := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hs_notK : s ∉ K := fun hsK ↦ notMem_empty s (hB ▸ Finset.mem_inter.mpr ⟨hsK, hs⟩)
          have hsub : F.neighborFinset s ⊆ K := by
            intro x hx
            rcases hK_cov ((F.mem_neighborFinset _ _).mp hx) with hsK | hxK
            · exact absurd hsK hs_notK
            · exact hxK
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole]
          have hfilt : K.filter (F.Adj s) = F.neighborFinset s := by
            ext x
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
            exact fun hadj ↦ hsub ((F.mem_neighborFinset _ _).mpr hadj)
          rw [hfilt, Nat.cast_id]
  have hK_sum : ∑ x ∈ K, ∑ s ∈ S, (if F.Adj s x then 1 else 0) ≤ d * #K := by
    calc ∑ x ∈ K, ∑ s ∈ S, (if F.Adj s x then 1 else 0)
        ≤ ∑ x ∈ K, F.degree x := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_le_card fun s hs ↦ ?_
          exact (F.mem_neighborFinset _ _).mpr ((Finset.mem_filter.mp hs).2.symm)
      _ ≤ ∑ _x ∈ K, d := Finset.sum_le_sum fun x hx ↦ hK_deg x hx
      _ = d * #K := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [Finset.sum_comm] at hS_sum
  have hle : d * #S ≤ d * #K := hS_sum.trans hK_sum
  have hlt : d * #K < d * #S := Nat.mul_lt_mul_of_pos_left hK_lt_S (by omega)
  omega

private lemma exists_avoiding_zero_emb {α : Type*} [Fintype α] {r : ℕ} (hr : 2 ≤ r)
    (hcard : Fintype.card α ≤ r - 1) :
    ∃ c : α ↪ Fin r, ∀ y : α, c y ≠ ⟨0, by omega⟩ := by
  have hemb : Nonempty (α ↪ Fin (r - 1)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simpa [Fintype.card_fin] using hcard
  obtain ⟨e⟩ := hemb
  let shift : Fin (r - 1) ↪ Fin r :=
    ⟨fun i ↦ Fin.cast (by omega : r - 1 + 1 = r) i.succ,
      fun i j h ↦ Fin.succ_injective _ (Fin.cast_injective _ h)⟩
  refine ⟨e.trans shift, fun y h0 ↦ ?_⟩
  have hv : (Fin.cast (by omega : r - 1 + 1 = r) (e y).succ).1 = 0 := congrArg Fin.val h0
  simp only [Fin.val_cast, Fin.val_succ] at hv
  omega

private lemma le_choose_of_lt {m c : ℕ} (hmc : m < c) : m + 1 ≤ c.choose m := by
  have h1 : (m + 1).choose m = m + 1 := by
    rw [← Nat.choose_symm (by omega : m ≤ m + 1), Nat.add_sub_cancel_left, Nat.choose_one_right]
  exact h1 ▸ Nat.choose_le_choose m (by omega : m + 1 ≤ c)

private def starEdgeTarget {W : Type*} [DecidableEq W] {r : ℕ} (Qout : Finset W)
    (c : ↥Qout ↪ Fin r) (j : Fin r) : Finset W :=
  (Qout.attach.filter (fun y ↦ c y = j)).image Subtype.val

private lemma starEdgeTarget_subset {W : Type*} [DecidableEq W] {r : ℕ} (Qout : Finset W)
    (c : ↥Qout ↪ Fin r) (j : Fin r) : starEdgeTarget Qout c j ⊆ Qout := by
  intro z hz
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
  exact y.2

private lemma card_starEdgeTarget_le_one {W : Type*} [DecidableEq W] {r : ℕ} (Qout : Finset W)
    (c : ↥Qout ↪ Fin r) (j : Fin r) : #(starEdgeTarget Qout c j) ≤ 1 := by
  refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun a ha b hb ↦ ?_)
  exact c.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

private lemma mem_starEdgeTarget_of {W : Type*} [DecidableEq W] {r : ℕ} (Qout : Finset W)
    (c : ↥Qout ↪ Fin r) {y : W} (hy : y ∈ Qout) :
    y ∈ starEdgeTarget Qout c (c ⟨y, hy⟩) :=
  Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩

private lemma starEdgeTarget_eq_empty_of_avoid {W : Type*} [DecidableEq W] {r : ℕ}
    (Qout : Finset W) (c : ↥Qout ↪ Fin r) {j : Fin r} (h0 : ∀ y, c y ≠ j) :
    starEdgeTarget Qout c j = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hz
  exact h0 y (Finset.mem_filter.mp hy).2

private lemma largeS_P0_card_le {W : Type*} [DecidableEq W] {r k β : ℕ} [NeZero r]
    {B X : Finset W} {b₀ : W} (hb₀ : b₀ ∈ B) (hX_pos : 1 ≤ #X) (hXB : #X + #B ≤ β)
    (hβ : β ≤ k) (E : Fin r → Finset W) (hdisj : ∀ j, Disjoint B (E j))
    (hE_le : ∀ j, #(E j) ≤ #X) (hE0_le : #(E 0) ≤ #X - 1) (j : Fin r) :
    #(if j = 0 then B ∪ E 0 else B.erase b₀ ∪ E j) ≤ k - 1 := by
  split_ifs with hj
  · rw [Finset.card_union_of_disjoint (hdisj 0)]
    have h0 := hE0_le
    omega
  · have hdisj' : Disjoint (B.erase b₀) (E j) := (hdisj j).mono_left (Finset.erase_subset _ _)
    rw [Finset.card_union_of_disjoint hdisj', Finset.card_erase_of_mem hb₀]
    have hB_pos : 1 ≤ #B := Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨b₀, hb₀⟩)
    have hj_le := hE_le j
    omega

private lemma largeS_match_X {W : Type*} [DecidableEq W] {r : ℕ} [NeZero r]
    {B K : Finset W} {b₀ : W} (hb₀ : b₀ ∈ B) (hBK : B ⊆ K)
    (Q : Finset W) (hQK_sub : ∀ z ∈ Q, z ∈ K → z ∈ B) (hQ_card : #Q ≤ r - 1)
    (c : ↥(Q \ K) ↪ Fin r) (hc0 : b₀ ∈ Q → ∀ y, c y ≠ 0)
    (E : Fin r → Finset W) (hE_mem : ∀ y : ↥(Q \ K), y.1 ∈ E (c y)) :
    HasSubsetMatching (fun j : Fin r ↦ if j = 0 then B ∪ E 0 else B.erase b₀ ∪ E j) Q := by
  classical
  let P₀ : Fin r → Finset W := fun j ↦ if j = 0 then B ∪ E 0 else B.erase b₀ ∪ E j
  let Qout : Finset W := Q \ K
  let used : Finset (Fin r) := Finset.univ.image c ∪ if b₀ ∈ Q then {0} else ∅
  let RB : Finset W := (Q ∩ B).erase b₀
  have hdisj_Q : Disjoint Qout (Q ∩ B) := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    exact (Finset.mem_sdiff.mp hz1).2 (hBK (Finset.mem_inter.mp hz2).2)
  have hunion_Q : Q = Qout ∪ (Q ∩ B) := by
    ext z
    simp only [Finset.mem_union, Qout, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · intro hz
      by_cases hzK : z ∈ K
      · exact Or.inr ⟨hz, hQK_sub z hz hzK⟩
      · exact Or.inl ⟨hz, hzK⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hQ_card_split : #Q = #Qout + (if b₀ ∈ Q then 1 else 0) + #RB := by
    nth_rw 1 [hunion_Q]
    rw [Finset.card_union_of_disjoint hdisj_Q]
    by_cases hb : b₀ ∈ Q
    · have hbQB : b₀ ∈ Q ∩ B := Finset.mem_inter.mpr ⟨hb, hb₀⟩
      have hcard_B : #(Q ∩ B) = 1 + #RB := by
        have := Finset.card_erase_add_one hbQB
        dsimp [RB]; omega
      simp [hb, hcard_B, Nat.add_assoc]
    · have hbQB : b₀ ∉ Q ∩ B := fun h ↦ hb (Finset.mem_inter.mp h).1
      have hRB_eq : RB = Q ∩ B := Finset.erase_eq_of_notMem hbQB
      simp [hb, hRB_eq]
  have hused_le : #used ≤ #Qout + (if b₀ ∈ Q then 1 else 0) := by
    have h1 : #(Finset.univ.image c) ≤ #Qout := by
      simpa [Fintype.card_coe] using
        Finset.card_image_le (s := (Finset.univ : Finset ↥Qout)) (f := c)
    have h2 : #(if b₀ ∈ Q then ({0} : Finset (Fin r)) else ∅) ≤ if b₀ ∈ Q then 1 else 0 := by
      split_ifs <;> simp
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hRB_le : #RB ≤ #(Finset.univ \ used) := by
    have hsd := Finset.card_sdiff_of_subset (Finset.subset_univ used)
    rw [Finset.card_univ, Fintype.card_fin] at hsd
    omega
  have hcard_le : Fintype.card ↥RB ≤ Fintype.card ↥(Finset.univ \ used) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hRB_le
  obtain ⟨fB⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  have hfB_not : ∀ a : ↥RB, (fB a).1 ∉ used := fun a ↦ (Finset.mem_sdiff.mp (fB a).2).2
  let ρFun : ↥Q → Fin r := fun z ↦
    if hzout : z.1 ∈ Qout then c ⟨z.1, hzout⟩
    else if hzb : z.1 = b₀ then 0
    else (fB ⟨z.1, Finset.mem_erase.mpr ⟨hzb, Finset.mem_inter.mpr
      ⟨z.2, hQK_sub z.1 z.2 (by_contra fun hzK ↦ hzout (Finset.mem_sdiff.mpr ⟨z.2, hzK⟩))⟩⟩⟩).1
  have hρ_inj : Function.Injective ρFun := by
    intro z₁ z₂ hEq
    by_cases h1 : z₁.1 ∈ Qout <;> by_cases h2 : z₂.1 ∈ Qout
    · simp only [ρFun, h1, h2, ↓reduceDIte] at hEq
      exact Subtype.ext (Subtype.mk.inj (c.injective hEq))
    · simp only [ρFun, h1, h2, ↓reduceDIte] at hEq
      split_ifs at hEq with h2b
      · exact absurd hEq (hc0 (h2b ▸ z₂.2) ⟨z₁.1, h1⟩)
      · have hmem : c ⟨z₁.1, h1⟩ ∈ used :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        exact absurd (hEq ▸ hmem) (hfB_not _)
    · simp only [ρFun, h1, h2, ↓reduceDIte] at hEq
      split_ifs at hEq with h1b
      · exact absurd hEq.symm (hc0 (h1b ▸ z₁.2) ⟨z₂.1, h2⟩)
      · have hmem : c ⟨z₂.1, h2⟩ ∈ used :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        exact absurd (hEq.symm ▸ hmem) (hfB_not _)
    · simp only [ρFun, h1, h2, ↓reduceDIte] at hEq
      by_cases h1b : z₁.1 = b₀ <;> by_cases h2b : z₂.1 = b₀
      · exact Subtype.ext (h1b.trans h2b.symm)
      · simp only [h1b, h2b, ↓reduceDIte] at hEq
        have h0_mem : (0 : Fin r) ∈ used := Finset.mem_union_right _ (by simp [h1b ▸ z₁.2])
        exact absurd (hEq ▸ h0_mem) (hfB_not _)
      · simp only [h1b, h2b, ↓reduceDIte] at hEq
        have h0_mem : (0 : Fin r) ∈ used := Finset.mem_union_right _ (by simp [h2b ▸ z₂.2])
        exact absurd (hEq.symm ▸ h0_mem) (hfB_not _)
      · simp only [h1b, h2b, ↓reduceDIte] at hEq
        exact Subtype.ext (Subtype.mk.inj (fB.injective (Subtype.ext hEq)))
  refine (hasSubsetMatching_iff P₀ Q).mpr ⟨⟨ρFun, hρ_inj⟩, fun z ↦ ?_⟩
  dsimp only [Function.Embedding.coeFn_mk]
  by_cases hzout : z.1 ∈ Qout
  · have hρ_eq : ρFun z = c ⟨z.1, hzout⟩ := by
      dsimp only [ρFun]
      split_ifs
      rfl
    rw [hρ_eq]
    dsimp [P₀]
    split_ifs with h0
    · rw [← h0]
      exact Finset.mem_union_right _ (hE_mem ⟨z.1, hzout⟩)
    · exact Finset.mem_union_right _ (hE_mem ⟨z.1, hzout⟩)
  · have hzK : z.1 ∈ K := by
      by_contra hnot
      exact hzout (Finset.mem_sdiff.mpr ⟨z.2, hnot⟩)
    have hzB : z.1 ∈ B := hQK_sub z.1 z.2 hzK
    by_cases hzb : z.1 = b₀
    · have hρ_eq : ρFun z = 0 := by
        dsimp only [ρFun]
        split_ifs
        rfl
      rw [hρ_eq]
      simp only [P₀, ↓reduceIte]
      exact Finset.mem_union_left _ (hzb ▸ hb₀)
    · have hρ_eq :
          ρFun z = (fB ⟨z.1, Finset.mem_erase.mpr ⟨hzb, Finset.mem_inter.mpr ⟨z.2, hzB⟩⟩⟩).1 := by
        dsimp only [ρFun]
        split_ifs
        rfl
      rw [hρ_eq]
      dsimp [P₀]
      split_ifs
      · exact Finset.mem_union_left _ hzB
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzb, hzB⟩)

private lemma largeS_match_notK {W : Type*} [DecidableEq W] {r : ℕ} [NeZero r]
    {B : Finset W} {b₀ : W} (hb₀ : b₀ ∈ B) (Q : Finset W) (hQB : Q ⊆ B)
    (hQ_card : #Q ≤ r - 1) (E : Fin r → Finset W) :
    HasSubsetMatching (fun j : Fin r ↦ if j = 0 then B ∪ E 0 else B.erase b₀ ∪ E j) Q := by
  classical
  let P₀ : Fin r → Finset W := fun j ↦ if j = 0 then B ∪ E 0 else B.erase b₀ ∪ E j
  let used : Finset (Fin r) := if b₀ ∈ Q then {0} else ∅
  let RB : Finset W := Q.erase b₀
  have hRB_le : #RB ≤ #(Finset.univ \ used) := by
    have hsd := Finset.card_sdiff_of_subset (Finset.subset_univ used)
    rw [Finset.card_univ, Fintype.card_fin] at hsd
    by_cases hb : b₀ ∈ Q
    · have hcard : #RB = #Q - 1 := Finset.card_erase_of_mem hb
      have hused : #used = 1 := by simp [used, hb]
      omega
    · have hcard : #RB = #Q := by simp [RB, Finset.erase_eq_of_notMem hb]
      have hused : #used = 0 := by simp [used, hb]
      omega
  have hcard_le : Fintype.card ↥RB ≤ Fintype.card ↥(Finset.univ \ used) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hRB_le
  obtain ⟨fB⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  have hfB_not : ∀ a : ↥RB, (fB a).1 ∉ used := fun a ↦ (Finset.mem_sdiff.mp (fB a).2).2
  let ρFun : ↥Q → Fin r := fun z ↦
    if hzb : z.1 = b₀ then 0 else (fB ⟨z.1, Finset.mem_erase.mpr ⟨hzb, z.2⟩⟩).1
  have hρ_inj : Function.Injective ρFun := by
    intro z₁ z₂ hEq
    by_cases h1 : z₁.1 = b₀ <;> by_cases h2 : z₂.1 = b₀
    · exact Subtype.ext (h1.trans h2.symm)
    · simp only [ρFun, h1, h2, ↓reduceDIte] at hEq
      have h0_mem : (0 : Fin r) ∈ used := by simp [used, h1 ▸ z₁.2]
      exact absurd (hEq ▸ h0_mem) (hfB_not _)
    · simp only [ρFun, h1, h2, ↓reduceDIte] at hEq
      have h0_mem : (0 : Fin r) ∈ used := by simp [used, h2 ▸ z₂.2]
      exact absurd (hEq.symm ▸ h0_mem) (hfB_not _)
    · simp only [ρFun, h1, h2, ↓reduceDIte] at hEq
      exact Subtype.ext (Subtype.mk.inj (fB.injective (Subtype.ext hEq)))
  refine (hasSubsetMatching_iff P₀ Q).mpr ⟨⟨ρFun, hρ_inj⟩, fun z ↦ ?_⟩
  dsimp only [Function.Embedding.coeFn_mk]
  by_cases hzb : z.1 = b₀
  · have hρ_eq : ρFun z = 0 := by
      dsimp only [ρFun]
      split_ifs
      rfl
    rw [hρ_eq]
    simp only [P₀, ↓reduceIte]
    exact Finset.mem_union_left _ (hzb ▸ hb₀)
  · have hρ_eq : ρFun z = (fB ⟨z.1, Finset.mem_erase.mpr ⟨hzb, z.2⟩⟩).1 := by
      dsimp only [ρFun]
      split_ifs
      rfl
    rw [hρ_eq]
    dsimp [P₀]
    split_ifs
    · exact Finset.mem_union_left _ (hQB z.2)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzb, hQB z.2⟩)

private lemma largeS_E_card_le {W : Type*} [DecidableEq W] {r : ℕ}
    (X : Finset W) (Qout : W → Finset W) (c : ∀ x : X, ↥(Qout x.1) ↪ Fin r) (j : Fin r) :
    #((Finset.univ : Finset X).biUnion (fun x ↦ starEdgeTarget (Qout x.1) (c x) j)) ≤ #X := by
  calc #((Finset.univ : Finset X).biUnion (fun x ↦ starEdgeTarget (Qout x.1) (c x) j))
      ≤ ∑ x : X, #(starEdgeTarget (Qout x.1) (c x) j) := Finset.card_biUnion_le
    _ ≤ ∑ _x : X, 1 := Finset.sum_le_sum fun x _ ↦ card_starEdgeTarget_le_one (Qout x.1) (c x) j
    _ = #X := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe, mul_one]

private lemma largeS_E0_card_le {W : Type*} [DecidableEq W] {r : ℕ} [NeZero r]
    (X : Finset W) {x₀ : W} (hx₀ : x₀ ∈ X) (Qout : W → Finset W)
    (c : ∀ x : X, ↥(Qout x.1) ↪ Fin r) (hc0 : ∀ y, c ⟨x₀, hx₀⟩ y ≠ 0) :
    #((Finset.univ : Finset X).biUnion (fun x ↦ starEdgeTarget (Qout x.1) (c x) 0)) ≤ #X - 1 := by
  have hx₀_empty : starEdgeTarget (Qout x₀) (c ⟨x₀, hx₀⟩) 0 = ∅ :=
    starEdgeTarget_eq_empty_of_avoid (Qout x₀) (c ⟨x₀, hx₀⟩) hc0
  have hE0_eq :
      (Finset.univ : Finset X).biUnion (fun x ↦ starEdgeTarget (Qout x.1) (c x) 0) =
      (Finset.univ.erase (⟨x₀, hx₀⟩ : X)).biUnion
        (fun x ↦ starEdgeTarget (Qout x.1) (c x) 0) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨x, hx⟩
      by_cases hxx₀ : x = ⟨x₀, hx₀⟩
      · rw [hxx₀, hx₀_empty] at hx
        exact absurd hx (notMem_empty _)
      · exact ⟨x, hxx₀, hx⟩
    · rintro ⟨x, _, hx⟩
      exact ⟨x, hx⟩
  rw [hE0_eq]
  calc #((Finset.univ.erase (⟨x₀, hx₀⟩ : X)).biUnion
          (fun x ↦ starEdgeTarget (Qout x.1) (c x) 0))
      ≤ ∑ x ∈ Finset.univ.erase (⟨x₀, hx₀⟩ : X),
          #(starEdgeTarget (Qout x.1) (c x) 0) := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ Finset.univ.erase (⟨x₀, hx₀⟩ : X), 1 :=
        Finset.sum_le_sum fun x _ ↦ card_starEdgeTarget_le_one (Qout x.1) (c x) 0
    _ = #(Finset.univ.erase (⟨x₀, hx₀⟩ : X)) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ = #X - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]

private lemma case2_largeS_initialConstruction {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (hk : 3 ≤ k) {d : ℕ} (hd : 3 ≤ d)
    (hd_le : ∀ x y : W, F.Adj x y → d ≤ max (F.degree x) (F.degree y))
    (hβ : F.vertexCoverNum ≤ (k : ℕ∞)) {u : W} (hu_deg : F.degree u = d)
    (hℓ : 2 ≤ #(F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d)))
    (hc_gt : k < #(Finset.univ.filter (fun z : W ↦ d ≤ F.degree z) \
      insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d)))) :
    Nonempty (InitialConstruction F k) := by
  classical
  let R : Finset W := insert u (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d))
  let A : Finset W := Finset.univ.filter (fun z ↦ d ≤ F.degree z)
  let S : Finset W := A \ R
  change k < #S at hc_gt
  let r : ℕ := d - 1
  have hr_def : r = d - 1 := rfl
  have hr2 : 2 ≤ r := by omega
  have : NeZero r := ⟨by omega⟩
  have hR_acyc : (F.induce (R : Set W)).IsAcyclic := star_induce_acyclic hd_le u
  have hR_adj_S := star_adj_S hd_le u
  have hQ_sub := star_Q_sub_S hd_le u
  have hQ_card := star_Q_card_le u hu_deg hℓ
  obtain ⟨K_set, hK_card, hK_cov⟩ := F.vertexCoverNum_exists
  let K : Finset W := K_set.toFinset
  have hK_coe : (K : Set W) = K_set := Set.coe_toFinset K_set
  have hK_cov' : F.IsVertexCover (K : Set W) := hK_coe.symm ▸ hK_cov
  let β : ℕ := #K
  have hβ_def : β = #K := rfl
  have hβ_eq : (β : ℕ∞) = F.vertexCoverNum := by
    rw [← hK_card, ← hK_coe, Set.encard_coe_eq_coe_finsetCard]
  have hβ_le_k : β ≤ k := by
    have h1 : (β : ℕ∞) ≤ (k : ℕ∞) := hβ_eq.symm ▸ hβ
    exact_mod_cast h1
  have hSK_ne : (S \ K).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.card_sdiff_add_card_inter S K
    have hinter : #(S ∩ K) ≤ #K := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨w₀, hw₀_mem⟩ := hSK_ne
  obtain ⟨hw₀_S, hw₀_notK⟩ := Finset.mem_sdiff.mp hw₀_mem
  have hd_le_β : d ≤ β := by
    have hsub : F.neighborFinset w₀ ⊆ K := by
      intro z hz
      rcases hK_cov' ((F.mem_neighborFinset _ _).mp hz) with hwK | hzK
      · exact absurd hwK hw₀_notK
      · exact hzK
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hw₀_deg : d ≤ F.degree w₀ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₀_S).1).2
    exact hw₀_deg.trans hle
  have hr_le_km1 : r ≤ k - 1 := by omega
  let X : Finset W := K ∩ R
  let B : Finset W := K ∩ S
  have hXB_disj : Disjoint X B := by
    refine Finset.disjoint_left.mpr fun x hxX hxB ↦ ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxB).2).2 (Finset.mem_inter.mp hxX).2
  have hXB_card : #X + #B ≤ β := by
    rw [← Finset.card_union_of_disjoint hXB_disj]
    exact Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hX_ne : X.Nonempty := by
    have h1 : (F.neighborFinset u ∩ Finset.univ.filter (fun z ↦ F.degree z < d)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := h1
    have huy : F.Adj u y := (F.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
    rcases hK_cov' huy with huK | hyK
    · exact ⟨u, Finset.mem_inter.mpr ⟨huK, Finset.mem_insert_self u _⟩⟩
    · exact ⟨y, Finset.mem_inter.mpr ⟨hyK, Finset.mem_insert_of_mem hy⟩⟩
  have hB_ne : B.Nonempty :=
    case2_largeS_B_nonempty hd hu_deg hK_cov' (by change #K < #S; omega)
  obtain ⟨b₀, hb₀⟩ := hB_ne
  obtain ⟨x₀, hx₀⟩ := hX_ne
  let Q : W → Finset W := fun v ↦ (F.neighborFinset v) \ R
  let Qout : W → Finset W := fun x ↦ Q x \ K
  have hc_exists : ∀ x : X, ∃ c : ↥(Qout x.1) ↪ Fin r,
      (x.1 = x₀ ∨ b₀ ∈ Q x.1) → ∀ y, c y ≠ 0 := by
    intro x
    have hcard : Fintype.card ↥(Qout x.1) ≤ r - 1 := by
      have hsub : Qout x.1 ⊆ Q x.1 := Finset.sdiff_subset
      have hxR : x.1 ∈ R := (Finset.mem_inter.mp x.2).2
      have hle := (Finset.card_le_card hsub).trans (hQ_card x.1 hxR)
      have hr_sub : d - 2 ≤ r - 1 := by omega
      simpa [Fintype.card_coe] using hle.trans hr_sub
    obtain ⟨c, hc0⟩ := exists_avoiding_zero_emb hr2 hcard
    exact ⟨c, fun _ y h0 ↦ hc0 y (by simpa using h0)⟩
  choose c hc_avoid using hc_exists
  let E : Fin r → Finset W := fun j ↦
    (Finset.univ : Finset X).biUnion (fun x ↦ starEdgeTarget (Qout x.1) (c x) j)
  have hE_sub : ∀ j, E j ⊆ S \ K := by
    intro j z hz
    obtain ⟨x, _, hzT⟩ := Finset.mem_biUnion.mp hz
    have hzQ := starEdgeTarget_subset (Qout x.1) (c x) j hzT
    obtain ⟨hzQ', hzK⟩ := Finset.mem_sdiff.mp hzQ
    exact Finset.mem_sdiff.mpr ⟨hQ_sub x.1 (Finset.mem_inter.mp x.2).2 hzQ', hzK⟩
  let P₀ : Fin r → Finset W := fun j ↦ if j = 0 then B ∪ E 0 else B.erase b₀ ∪ E j
  have hP₀_sub : ∀ j, P₀ j ⊆ S := by
    intro j
    have hBS : B ⊆ S := Finset.inter_subset_right
    by_cases hj : j = 0
    · simp only [P₀, hj, ↓reduceIte]
      exact Finset.union_subset hBS ((hE_sub 0).trans Finset.sdiff_subset)
    · simp only [P₀, hj, ↓reduceIte]
      exact Finset.union_subset ((Finset.erase_subset _ _).trans hBS)
        ((hE_sub j).trans Finset.sdiff_subset)
  have hdisj : ∀ j, Disjoint B (E j) := by
    intro j
    refine Finset.disjoint_left.mpr fun z hzB hzE ↦ ?_
    exact (Finset.mem_sdiff.mp (hE_sub j hzE)).2 (Finset.mem_inter.mp hzB).1
  have hE_le : ∀ j, #(E j) ≤ #X := fun j ↦ largeS_E_card_le X Qout c j
  have hE0_le : #(E 0) ≤ #X - 1 :=
    largeS_E0_card_le X hx₀ Qout c (hc_avoid ⟨x₀, hx₀⟩ (Or.inl rfl))
  have hX_pos : 1 ≤ #X := Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨x₀, hx₀⟩)
  have hP₀_card : ∀ j, #(P₀ j) ≤ k - 1 :=
    largeS_P0_card_le hb₀ hX_pos hXB_card hβ_le_k E hdisj hE_le hE0_le
  have hP₀_match_X : ∀ x : X, HasSubsetMatching P₀ (Q x.1) := by
    intro x
    have hxR : x.1 ∈ R := (Finset.mem_inter.mp x.2).2
    refine largeS_match_X hb₀ Finset.inter_subset_left (Q x.1)
      (fun z hzQ hzK ↦ Finset.mem_inter.mpr ⟨hzK, hQ_sub x.1 hxR hzQ⟩)
      (by have := hQ_card x.1 hxR; omega) (c x) (fun hbQ ↦ hc_avoid x (Or.inr hbQ)) E ?_
    intro y
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
      mem_starEdgeTarget_of (Qout x.1) (c x) y.2⟩
  have hP₀_match_notK : ∀ v ∈ R, v ∉ K → HasSubsetMatching P₀ (Q v) := by
    intro v hvR hv_notK
    have hQv_sub_B : Q v ⊆ B := by
      intro z hz
      have hadj : F.Adj v z := (F.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz).1
      rcases hK_cov' hadj with hvK | hzK
      · exact absurd hvK hv_notK
      · exact Finset.mem_inter.mpr ⟨hzK, hQ_sub v hvR hz⟩
    exact largeS_match_notK hb₀ (Q v) hQv_sub_B (by have := hQ_card v hvR; omega) E
  have ht_le_S : k - 1 ≤ #S := by omega
  have hr_choose : r ≤ (#S).choose (k - 1) :=
    hr_le_km1.trans (by omega : k - 1 ≤ (k - 1) + 1) |>.trans
      (le_choose_of_lt (by omega : k - 1 < #S))
  obtain ⟨P, hP_inj, hP_sub_card, hP_match⟩ :=
    exists_distinct_subsets_preserving_matching P₀ hP₀_sub hP₀_card ht_le_S hr_choose
  refine ⟨{
    hk := by omega
    d := d
    hd := by omega
    R := R
    hR_nonempty_inter := ⟨u, Finset.mem_insert_self u _, hu_deg.ge⟩
    hR_acyclic := hR_acyc
    hR_adj_S := hR_adj_S
    q := r
    t := k - 1
    hq_pos := by omega
    hq_le := le_rfl
    ht_lt := by omega
    P := P
    hP_inj := hP_inj
    hP_sub := fun j ↦ (hP_sub_card j).1
    hP_card := fun j ↦ (hP_sub_card j).2
    hmatch := fun ⟨v, hv⟩ ↦ by
      by_cases hvK : v ∈ K
      · exact hP_match (Q v) (hP₀_match_X ⟨v, Finset.mem_inter.mpr ⟨hvK, hv⟩⟩)
      · exact hP_match (Q v) (hP₀_match_notK v hv hvK) }⟩

end CaseTwoLargeS

section MainRemainingTheorem

/-- Under the remaining-range hypotheses (`3 ≤ k`, `F ≠ ⊥`, `F.vertexCoverNum ≤ k`, and every
connected component of `F` contains a cycle), there exists an `InitialConstruction F k`. -/
theorem exists_initialConstruction_of_remaining {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (hk : 3 ≤ k) (hF : F ≠ ⊥)
    (hβ : F.vertexCoverNum ≤ (k : ℕ∞))
    (hcyc : ∀ C : F.ConnectedComponent, ¬ C.toSimpleGraph.IsAcyclic) :
    Nonempty (InitialConstruction F k) := by
  classical
  obtain ⟨x₀, y₀, hadj₀, hd_min⟩ := exists_edge_min_maxDeg hF
  let d : ℕ := max (F.degree x₀) (F.degree y₀)
  have hd_le : ∀ x y : W, F.Adj x y → d ≤ max (F.degree x) (F.degree y) := hd_min
  have hd2 : 2 ≤ d := two_le_threshold hcyc hadj₀
  let L : Finset W := Finset.univ.filter (fun v ↦ F.degree v < d)
  let A : Finset W := Finset.univ.filter (fun v ↦ d ≤ F.degree v)
  have hA2 : 2 ≤ #A := two_le_card_highDeg hF hcyc hd_le
  let D : Finset W := Finset.univ.filter (fun v ↦ F.degree v = d)
  have hD_ne : D.Nonempty := by
    rcases max_cases (F.degree x₀) (F.degree y₀) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax.symm⟩⟩
    · exact ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax.symm⟩⟩
  obtain ⟨u, huD, hu_max⟩ := D.exists_max_image (fun w ↦ #(F.neighborFinset w ∩ L)) hD_ne
  have hu_deg : F.degree u = d := (Finset.mem_filter.mp huD).2
  have hmax_ℓ : ∀ w : W, F.degree w = d →
      #(F.neighborFinset w ∩ L) ≤ #(F.neighborFinset u ∩ L) := by
    intro w hw
    exact hu_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
  by_cases hℓ : #(F.neighborFinset u ∩ L) ≤ 1
  · exact case1_initialConstruction hk hd2 hd_le hadj₀ rfl hu_deg hℓ hmax_ℓ
  · have hℓ2 : 2 ≤ #(F.neighborFinset u ∩ L) := by omega
    have hd3 : 3 ≤ d := case2_threshold_ge_three hcyc hd2 hu_deg hℓ2
    let R : Finset W := insert u (F.neighborFinset u ∩ L)
    by_cases hc : #(A \ R) ≤ k
    · exact case2_smallS_initialConstruction hk hd3 hd_le hu_deg hℓ2 hA2 hc
    · have hc_gt : k < #(A \ R) := by omega
      exact case2_largeS_initialConstruction hk hd3 hd_le hβ hu_deg hℓ2 hc_gt

/-- Under the remaining-range hypotheses (`3 ≤ k`, `F ≠ ⊥`, `F.vertexCoverNum ≤ k`, and every
connected component of `F` contains a cycle), `sat_k(n, Berge-F) = O(n)` as `n → ∞`. -/
theorem bergeSaturationNumber_isBigO_of_remaining {k : ℕ} {W : Type*} [Finite W]
    (hk : 3 ≤ k) (F : SimpleGraph W) (hF : F ≠ ⊥)
    (hβ : F.vertexCoverNum ≤ (k : ℕ∞))
    (hcyc : ∀ C : F.ConnectedComponent, ¬ C.toSimpleGraph.IsAcyclic) :
    (fun n ↦ (bergeSaturationNumber k n F : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨C⟩ := exists_initialConstruction_of_remaining hk hF hβ hcyc
  exact C.bergeSaturationNumber_isBigO_of_initialConstruction

end MainRemainingTheorem

end Papers.arxiv_2610_11409
