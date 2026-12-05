module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Heejae Jung,
"A 15/31 Counterexample Family to the Albertson-Berman Conjecture",
arXiv:2608.17350 (v1), https://arxiv.org/abs/2608.17350v1.
Original paper copyright (c) 2026 Heejae Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2608_17350/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2608_17350.Gadget

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Icosahedral Edge Bounds and Terminal Forest-Capacity Profile

Proves the symbolic icosahedral induced-edge lower bounds on `5`- and `6`-vertex subsets and
establishes the exact internal induced-forest capacity profile $p(\varnothing) = p(\{g\}) =
p(\{h\}) = 6$ and $p(\{g, h\}) = 5$ (`abGadgetCap`) for the `14`-vertex gadget $X$
(`abGadget`).

## Main declarations

* `Papers.arxiv_2608_17350.three_le_ncard_edgeSet_induce_abIcosahedralGraph_of_card_five`,
  `Papers.arxiv_2608_17350.five_le_ncard_edgeSet_induce_abIcosahedralGraph_of_card_six`,
  `Papers.arxiv_2608_17350.six_le_ncard_edgeSet_induce_abIcosahedralGraph_of_face_subset`:
  symbolic icosahedral edge bounds on `5`- and `6`-vertex subsets.
* `Papers.arxiv_2608_17350.abGadgetCap`,
  `Papers.arxiv_2608_17350.card_filter_abInternalEmbed_le_of_isAcyclic`,
  `Papers.arxiv_2608_17350.abGadgetWitness`, `Papers.arxiv_2608_17350.card_abGadgetWitness`,
  `Papers.arxiv_2608_17350.isAcyclic_induce_abGadgetWitness`,
  `Papers.arxiv_2608_17350.abGadgetCap_eq_of_subset`:
  symbolic proof of the terminal forest-capacity profile of $X$.

## Source correspondence

Corresponds to Lemmas 2.1 and 2.2 of Heejae Jung, *A 15/31 Counterexample Family to the
Albertson--Berman Conjecture*, `arXiv:2608.17350v1`:
* Lemma 2.1 —
  `three_le_ncard_edgeSet_induce_abIcosahedralGraph_of_card_five`,
  `five_le_ncard_edgeSet_induce_abIcosahedralGraph_of_card_six`,
  `six_le_ncard_edgeSet_induce_abIcosahedralGraph_of_face_subset`.
* Lemma 2.2 — `abGadgetCap`,
  `card_filter_abInternalEmbed_le_of_isAcyclic`, `abGadgetWitness`, `card_abGadgetWitness`,
  `isAcyclic_induce_abGadgetWitness`, `abGadgetCap_eq_of_subset`, `abGadgetCap_empty`,
  `abGadgetCap_singleton_abTermG`, `abGadgetCap_singleton_abTermH`, `abGadgetCap_pair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17350

open SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 3. Symbolic Icosahedral Edge Bounds -/

section IcosahedralEdgeBounds

private lemma two_mul_ncard_edgeSet_induce {V : Type*} [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
  cases nonempty_fintype V
  classical
  let H := G.induce (S : Set V)
  have hncard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ x : (S : Set V), H.degree x = (S.filter (G.Adj x.1)).card := fun x ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    let f : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : (H.neighborFinset x).map f = S.filter (G.Adj x.1) := by
      ext v; simp only [Finset.mem_map, mem_neighborFinset, Finset.mem_filter, f,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨Finset.mem_coe.mp w.2, hw⟩
      · rintro ⟨hvS, hadj⟩; exact ⟨⟨v, hvS⟩, hadj, rfl⟩
    rw [← hmap, Finset.card_map]
  rw [hncard, ← hsum, Finset.sum_congr rfl fun x _ ↦ hdeg x]
  exact Finset.sum_coe_sort S (fun u ↦ (S.filter (G.Adj u)).card)

private lemma sum_card_filter_adj_comm {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ u ∈ A, (B.filter (G.Adj u)).card = ∑ v ∈ B, (A.filter (G.Adj v)).card := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm
    simp [h, h']

private lemma ncard_edgeSet_induce_disjoint_union {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hd : Disjoint A B) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (A : Set V)).edgeSet.ncard +
        (∑ v ∈ B, (A.filter (G.Adj v)).card) +
        (G.induce (B : Set V)).edgeSet.ncard := by
  have hAB := two_mul_ncard_edgeSet_induce G (A ∪ B)
  have hA := two_mul_ncard_edgeSet_induce G A
  have hB := two_mul_ncard_edgeSet_induce G B
  have hsplit : ∀ u : V, ((A ∪ B).filter (G.Adj u)).card =
      (A.filter (G.Adj u)).card + (B.filter (G.Adj u)).card := fun u ↦ by
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hsplit] at hAB
  rw [Finset.sum_union hd, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_card_filter_adj_comm G A B] at hAB
  omega

private lemma ncard_edgeSet_induce_le_zero_of_card_le_one {V : Type*} [Finite V]
    (G : SimpleGraph V) {S : Finset V} (hS : S.card ≤ 1) :
    (G.induce (S : Set V)).edgeSet.ncard = 0 := by
  classical
  have h2 := two_mul_ncard_edgeSet_induce G S
  have hsum0 : ∑ u ∈ S, (S.filter (G.Adj u)).card = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.card_eq_zero.mpr <| Finset.ext fun v ↦ by
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      exact fun ⟨hv, hadj⟩ ↦ G.loopless.irrefl u (Finset.card_le_one.mp hS u hu v hv ▸ hadj)
  omega

private lemma ncard_edgeSet_induce_insert {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} {S : Finset V} (hx : x ∉ S) :
    (G.induce ((insert x S : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard + (S.filter (G.Adj x)).card := by
  have hunion : insert x S = S ∪ {x} := by ext y; simp
  have hd : Disjoint S {x} := Finset.disjoint_singleton_right.mpr hx
  have h0 := ncard_edgeSet_induce_le_zero_of_card_le_one G (Finset.card_singleton x).le
  rw [hunion, ncard_edgeSet_induce_disjoint_union G hd, Finset.sum_singleton, h0, add_zero]

private lemma ncard_edgeSet_induce_compl_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (S : Finset V) :
    G.edgeSet.ncard + (G.induce (((Finset.univ \ S : Finset V) : Set V))).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard + d * (Finset.univ \ S).card := by
  set R := Finset.univ \ S
  have hd : Disjoint S R := disjoint_sdiff_self_right
  have hunion : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have hall := ncard_edgeSet_induce_disjoint_union G hd
  have hdeg_eq : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = G.degree u := fun u ↦ by
    rw [← G.card_neighborFinset_eq_degree]; congr 1; ext v; simp [mem_neighborFinset]
  have huniv : (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
    have h2u := two_mul_ncard_edgeSet_induce G Finset.univ
    have h2G := G.sum_degrees_eq_twice_card_edges
    have hG_nc : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    simp_rw [hdeg_eq] at h2u; omega
  rw [hunion, huniv] at hall
  have hR_deg : ∀ v ∈ R, (S.filter (G.Adj v)).card + (R.filter (G.Adj v)).card = d := fun v _ ↦ by
    rw [← Finset.card_union_of_disjoint
        (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ← Finset.filter_union, hunion, hdeg_eq, hreg v]
  have hsum_R : (∑ v ∈ R, (S.filter (G.Adj v)).card) +
      (∑ v ∈ R, (R.filter (G.Adj v)).card) = d * R.card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hR_deg, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have h2R := two_mul_ncard_edgeSet_induce G R
  omega

private lemma ncard_edgeSet_induce_image_iso {V W : Type*} [Finite V] [Finite W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (S : Finset V) :
    (H.induce (((S.image φ : Finset W) : Set W))).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  have h1 := two_mul_ncard_edgeSet_induce H (S.image φ)
  have h2 := two_mul_ncard_edgeSet_induce G S
  rw [Finset.sum_image (fun x _ y _ hxy ↦ φ.injective hxy)] at h1
  have hfilt : ∀ u ∈ S, ((S.image φ).filter (H.Adj (φ u))).card = (S.filter (G.Adj u)).card := by
    intro u _
    have himg : (S.image φ).filter (H.Adj (φ u)) = (S.filter (G.Adj u)).image φ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hadj⟩; exact ⟨v, ⟨hv, φ.map_rel_iff.mp hadj⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hadj⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, φ.map_rel_iff.mpr hadj⟩
    rw [himg, Finset.card_image_of_injective _ φ.injective]
  rw [Finset.sum_congr rfl hfilt] at h1
  omega

private lemma filter_inter_pos_of_sdiff_card_one {α : Type*}
    {X Y : Finset α} {P : α → Prop} [DecidablePred P]
    (hYX : Y ⊆ X) (hP : (X.filter P).card = 2) (hXY : X.card = Y.card + 1) :
    1 ≤ (Y.filter P).card := by
  classical
  have hdiff : (X \ Y).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hYX; omega
  have hsub : X.filter P ⊆ Y.filter P ∪ (X \ Y) := fun v hv ↦ by
    obtain ⟨hvX, hpv⟩ := Finset.mem_filter.mp hv
    by_cases hvY : v ∈ Y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvY, hpv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvX, hvY⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private def abIcoRotIso : abIcosahedralGraph ≃g abIcosahedralGraph where
  toFun
    | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 1
    | 6 => 7 | 7 => 8 | 8 => 9 | 9 => 10 | 10 => 6 | 11 => 11
  invFun
    | 0 => 0 | 1 => 5 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4
    | 6 => 10 | 7 => 6 | 8 => 7 | 9 => 8 | 10 => 9 | 11 => 11
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' := @fun x y ↦ by revert x y; decide

private def abIcoToZeroIso : Fin 12 → (abIcosahedralGraph ≃g abIcosahedralGraph)
  | 0 => Iso.refl
  | 1 => abIcoRotIso.trans (abIcosahedralSwapIso.trans (abIcoRotIso.trans abIcosahedralSwapIso))
  | 2 => abIcosahedralSwapIso.trans (abIcoRotIso.trans abIcosahedralSwapIso)
  | 3 => abIcoRotIso.trans
      (abIcosahedralSwapIso.trans (abIcoRotIso.symm.trans abIcosahedralSwapIso))
  | 4 => abIcosahedralSwapIso.trans (abIcoRotIso.symm.trans abIcosahedralSwapIso)
  | 5 => abIcoRotIso.symm.trans
      (abIcosahedralSwapIso.trans (abIcoRotIso.symm.trans abIcosahedralSwapIso))
  | 6 => abIcosahedralSwapIso
  | 7 => abIcoRotIso.symm.trans abIcosahedralSwapIso
  | 8 => abIcoRotIso.symm.trans (abIcoRotIso.symm.trans abIcosahedralSwapIso)
  | 9 => abIcoRotIso.trans (abIcoRotIso.trans abIcosahedralSwapIso)
  | 10 => abIcoRotIso.trans abIcosahedralSwapIso
  | 11 => abIcosahedralSwapIso.trans
      (abIcoRotIso.trans (abIcosahedralSwapIso.trans (abIcoRotIso.symm.trans abIcosahedralSwapIso)))

private lemma abIcoToZeroIso_self (x : Fin 12) : abIcoToZeroIso x x = 0 := by
  fin_cases x <;> rfl

private lemma abIcoToZeroIso_image_spec {R : Finset (Fin 12)} {x : Fin 12} (hx : x ∈ R) :
    (R.image (abIcoToZeroIso x)).card = R.card ∧
      (abIcosahedralGraph.induce (((R.image (abIcoToZeroIso x)) : Finset (Fin 12)) :
          Set (Fin 12))).edgeSet.ncard =
        (abIcosahedralGraph.induce (R : Set (Fin 12))).edgeSet.ncard ∧
      (0 : Fin 12) ∈ R.image (abIcoToZeroIso x) ∧
      ((R.image (abIcoToZeroIso x)).filter (abIcosahedralGraph.Adj 0)).card =
        (R.filter (abIcosahedralGraph.Adj x)).card := by
  let φ := abIcoToZeroIso x
  refine ⟨Finset.card_image_of_injective _ φ.injective, ncard_edgeSet_induce_image_iso φ R,
    abIcoToZeroIso_self x ▸ Finset.mem_image_of_mem φ hx, ?_⟩
  have himg : (R.image φ).filter (abIcosahedralGraph.Adj 0) =
      (R.filter (abIcosahedralGraph.Adj x)).image φ := by
    ext w; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hadj⟩
      rw [← abIcoToZeroIso_self x] at hadj
      exact ⟨v, ⟨hv, φ.map_rel_iff.mp hadj⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hadj⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, abIcoToZeroIso_self x ▸ φ.map_rel_iff.mpr hadj⟩
  rw [himg, Finset.card_image_of_injective _ φ.injective]

private def abRim0 : Finset (Fin 12) := {6, 7, 8, 9, 10}

private def abWheel0 : Finset (Fin 12) := {6, 7, 8, 9, 10, 11}

private lemma mem_abWheel0_iff {v : Fin 12} :
    v ∈ abWheel0 ↔ v ≠ 0 ∧ ¬ abIcosahedralGraph.Adj 0 v := by
  revert v; decide

private lemma mem_abRim0_iff_of_mem_abWheel0 {v : Fin 12} (hv : v ∈ abWheel0) :
    v ∈ abRim0 ↔ v ≠ 11 := by
  revert v hv; decide

private lemma hub_adj_of_mem_abRim0 {v : Fin 12} (hv : v ∈ abRim0) :
    abIcosahedralGraph.Adj 11 v := by
  revert v hv; decide

private lemma card_abRim0 : abRim0.card = 5 := by decide

private lemma rim0_deg_eq_two :
    ∀ v ∈ abRim0, (abRim0.filter (abIcosahedralGraph.Adj v)).card = 2 := by decide

private lemma ncard_edgeSet_induce_abRim0 :
    (abIcosahedralGraph.induce (abRim0 : Set (Fin 12))).edgeSet.ncard = 5 := by
  have h2 := two_mul_ncard_edgeSet_induce abIcosahedralGraph abRim0
  rw [Finset.sum_congr rfl rim0_deg_eq_two, Finset.sum_const, card_abRim0, smul_eq_mul] at h2
  omega

private lemma rim0_compl_eq {W : Finset (Fin 12)} (hW : W ⊆ abRim0) :
    5 + (abIcosahedralGraph.induce
        (((abRim0 \ W : Finset (Fin 12)) : Set (Fin 12)))).edgeSet.ncard =
      (abIcosahedralGraph.induce (W : Set (Fin 12))).edgeSet.ncard + 2 * (abRim0 \ W).card := by
  set T := abRim0 \ W
  have hd : Disjoint W T := disjoint_sdiff_self_right
  have hunion : W ∪ T = abRim0 := Finset.union_sdiff_of_subset hW
  have hall := ncard_edgeSet_induce_disjoint_union abIcosahedralGraph hd
  rw [hunion, ncard_edgeSet_induce_abRim0] at hall
  have hT_deg : ∀ v ∈ T, (W.filter (abIcosahedralGraph.Adj v)).card +
      (T.filter (abIcosahedralGraph.Adj v)).card = 2 := fun v hv ↦ by
    rw [← Finset.card_union_of_disjoint
        (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ← Finset.filter_union, hunion, rim0_deg_eq_two v (Finset.sdiff_subset hv)]
  have hsum_T : (∑ v ∈ T, (W.filter (abIcosahedralGraph.Adj v)).card) +
      (∑ v ∈ T, (T.filter (abIcosahedralGraph.Adj v)).card) = 2 * T.card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hT_deg, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have h2T := two_mul_ncard_edgeSet_induce abIcosahedralGraph T
  omega

private lemma wheel0_hub_peel {W : Finset (Fin 12)} (hW : W ⊆ abWheel0) (h11 : (11 : Fin 12) ∈ W) :
    (W.erase 11) ⊆ abRim0 ∧
      (abIcosahedralGraph.induce (W : Set (Fin 12))).edgeSet.ncard =
        (abIcosahedralGraph.induce (((W.erase 11) : Finset (Fin 12)) : Set (Fin 12))).edgeSet.ncard
          + (W.erase 11).card := by
  let S := W.erase 11
  have hSRim : S ⊆ abRim0 := fun v hv ↦
    (mem_abRim0_iff_of_mem_abWheel0 (hW (Finset.erase_subset 11 W hv))).mpr
      (Finset.ne_of_mem_erase hv)
  have hhub : S.filter (abIcosahedralGraph.Adj 11) = S :=
    Finset.filter_eq_self.mpr fun v hv ↦ hub_adj_of_mem_abRim0 (hSRim hv)
  have heW := ncard_edgeSet_induce_insert abIcosahedralGraph (Finset.notMem_erase 11 W)
  rw [Finset.insert_erase h11, hhub] at heW
  exact ⟨hSRim, heW⟩

private lemma wheel0_four_set_bound {W : Finset (Fin 12)} (hW : W ⊆ abWheel0) (hc : W.card = 4) :
    3 ≤ (abIcosahedralGraph.induce (W : Set (Fin 12))).edgeSet.ncard ∧
      ((abIcosahedralGraph.induce (W : Set (Fin 12))).edgeSet.ncard = 3 → W ⊆ abRim0) := by
  by_cases h11 : (11 : Fin 12) ∈ W
  · obtain ⟨hSRim, heW⟩ := wheel0_hub_peel hW h11
    have hScard : (W.erase 11).card = 3 := by rw [Finset.card_erase_of_mem h11, hc]
    have hTcard : (abRim0 \ W.erase 11).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hSRim
      rw [card_abRim0, hScard] at this; omega
    have hrc := rim0_compl_eq hSRim
    rw [hTcard] at hrc
    exact ⟨by omega, fun h3 ↦ absurd h3 (by omega)⟩
  · have hWRim : W ⊆ abRim0 := fun v hv ↦
      (mem_abRim0_iff_of_mem_abWheel0 (hW hv)).mpr fun hv11 ↦ h11 (hv11 ▸ hv)
    have hTcard : (abRim0 \ W).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hWRim
      rw [card_abRim0, hc] at this; omega
    have hTe0 := ncard_edgeSet_induce_le_zero_of_card_le_one abIcosahedralGraph (le_of_eq hTcard)
    have hrc := rim0_compl_eq hWRim
    rw [hTcard, hTe0] at hrc
    exact ⟨by omega, fun _ ↦ hWRim⟩

private lemma wheel0_five_set_bound {W : Finset (Fin 12)} (hW : W ⊆ abWheel0) (hc : W.card = 5) :
    5 ≤ (abIcosahedralGraph.induce (W : Set (Fin 12))).edgeSet.ncard := by
  by_cases h11 : (11 : Fin 12) ∈ W
  · obtain ⟨hSRim, heW⟩ := wheel0_hub_peel hW h11
    have hScard : (W.erase 11).card = 4 := by rw [Finset.card_erase_of_mem h11, hc]
    have hS3 := (wheel0_four_set_bound (hSRim.trans (by decide : abRim0 ⊆ abWheel0)) hScard).1
    omega
  · have hWRim : W ⊆ abRim0 := fun v hv ↦
      (mem_abRim0_iff_of_mem_abWheel0 (hW hv)).mpr fun hv11 ↦ h11 (hv11 ▸ hv)
    have hWeq : W = abRim0 := Finset.eq_of_subset_of_card_le hWRim (by rw [card_abRim0, hc])
    rw [hWeq, ncard_edgeSet_induce_abRim0]

private lemma erase_zero_subset_wheel0_of_deg_zero {R' : Finset (Fin 12)} (h0 : (0 : Fin 12) ∈ R')
    (hdeg : (R'.filter (abIcosahedralGraph.Adj 0)).card = 0) :
    R'.erase 0 ⊆ abWheel0 ∧
      (abIcosahedralGraph.induce (R' : Set (Fin 12))).edgeSet.ncard =
        (abIcosahedralGraph.induce (((R'.erase 0) : Finset (Fin 12)) : Set (Fin 12))).edgeSet.ncard
          := by
  have hWwheel : R'.erase 0 ⊆ abWheel0 := fun v hv ↦ mem_abWheel0_iff.mpr
    ⟨Finset.ne_of_mem_erase hv, fun hadj ↦ absurd (Finset.card_pos.mpr
      ⟨v, Finset.mem_filter.mpr ⟨Finset.erase_subset 0 R' hv, hadj⟩⟩) (by omega)⟩
  have hWdeg0 : ((R'.erase 0).filter (abIcosahedralGraph.Adj 0)).card = 0 := by
    have := Finset.card_le_card
      (Finset.filter_subset_filter (abIcosahedralGraph.Adj 0) (Finset.erase_subset 0 R'))
    omega
  have heR' := ncard_edgeSet_induce_insert abIcosahedralGraph (Finset.notMem_erase 0 R')
  rw [Finset.insert_erase h0, hWdeg0, add_zero] at heR'
  exact ⟨hWwheel, heR'⟩

private lemma neighbor0_rim0_deg_eq_two {y : Fin 12} (hy : abIcosahedralGraph.Adj 0 y) :
    (abRim0.filter (abIcosahedralGraph.Adj y)).card = 2 := by
  revert y hy; decide

/-- Every `5`-element subset of vertices of the icosahedral graph `abIcosahedralGraph` spans at
least `3` edges. -/
theorem three_le_ncard_edgeSet_induce_abIcosahedralGraph_of_card_five {R : Finset (Fin 12)}
    (hR : R.card = 5) :
    3 ≤ (abIcosahedralGraph.induce (R : Set (Fin 12))).edgeSet.ncard := by
  by_contra hlt
  have h2 := two_mul_ncard_edgeSet_induce abIcosahedralGraph R
  have hsum_lt : ∑ u ∈ R, (R.filter (abIcosahedralGraph.Adj u)).card < ∑ _u ∈ R, 1 := by
    rw [Finset.sum_const, hR, smul_eq_mul]; omega
  obtain ⟨x, hxR, hxdeg⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  obtain ⟨hR'card, he_eq, h0R', h0deg⟩ := abIcoToZeroIso_image_spec hxR
  obtain ⟨hWwheel, heR'⟩ := erase_zero_subset_wheel0_of_deg_zero h0R' (by omega)
  have hWcard : ((R.image (abIcoToZeroIso x)).erase 0).card = 4 := by
    rw [Finset.card_erase_of_mem h0R', hR'card, hR]
  have hW3 := (wheel0_four_set_bound hWwheel hWcard).1
  omega

/-- Every `6`-element subset of vertices of the icosahedral graph `abIcosahedralGraph` spans at
least `5` edges. -/
theorem five_le_ncard_edgeSet_induce_abIcosahedralGraph_of_card_six {R : Finset (Fin 12)}
    (hR : R.card = 6) :
    5 ≤ (abIcosahedralGraph.induce (R : Set (Fin 12))).edgeSet.ncard := by
  by_contra hlt
  have h2 := two_mul_ncard_edgeSet_induce abIcosahedralGraph R
  have hsum_lt : ∑ u ∈ R, (R.filter (abIcosahedralGraph.Adj u)).card < ∑ _u ∈ R, 2 := by
    rw [Finset.sum_const, hR, smul_eq_mul]; omega
  obtain ⟨x, hxR, hxdeg⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  obtain ⟨hR'card, he_eq, h0R', h0deg_eq⟩ := abIcoToZeroIso_image_spec hxR
  let R' := R.image (abIcoToZeroIso x)
  change R'.card = R.card at hR'card
  change (abIcosahedralGraph.induce (R' : Set (Fin 12))).edgeSet.ncard = _ at he_eq
  change (0 : Fin 12) ∈ R' at h0R'
  change (R'.filter (abIcosahedralGraph.Adj 0)).card = _ at h0deg_eq
  rcases Nat.eq_zero_or_pos (R'.filter (abIcosahedralGraph.Adj 0)).card with hd0 | hdpos
  · obtain ⟨hWwheel, heR'⟩ := erase_zero_subset_wheel0_of_deg_zero h0R' hd0
    have hWcard : (R'.erase 0).card = 5 := by rw [Finset.card_erase_of_mem h0R', hR'card, hR]
    have hW5 := wheel0_five_set_bound hWwheel hWcard
    omega
  · obtain ⟨y, hy_singleton⟩ := Finset.card_eq_one.mp (by omega :
      (R'.filter (abIcosahedralGraph.Adj 0)).card = 1)
    obtain ⟨hyR', hadj0y⟩ := Finset.mem_filter.mp (hy_singleton ▸ Finset.mem_singleton_self y)
    have hy_ne0 : y ≠ 0 := hadj0y.ne.symm
    let R₁ := R'.erase 0
    have hyR₁ : y ∈ R₁ := Finset.mem_erase.mpr ⟨hy_ne0, hyR'⟩
    have hR₁_filt : R₁.filter (abIcosahedralGraph.Adj 0) = {y} := by
      ext v; simp only [Finset.mem_filter, R₁, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hvR'⟩, hadj⟩ ↦ ?_, fun hvy ↦ ?_⟩
      · have hv_mem : v ∈ R'.filter (abIcosahedralGraph.Adj 0) := Finset.mem_filter.mpr ⟨hvR', hadj⟩
        rwa [hy_singleton] at hv_mem
      · rw [Finset.mem_singleton.mp hvy]; exact ⟨⟨hy_ne0, hyR'⟩, hadj0y⟩
    let W := R₁.erase y
    have hWcard : W.card = 4 := by
      rw [Finset.card_erase_of_mem hyR₁, Finset.card_erase_of_mem h0R', hR'card, hR]
    have hWwheel : W ⊆ abWheel0 := fun v hv ↦ by
      obtain ⟨hvy, hvR₁⟩ := Finset.mem_erase.mp hv
      obtain ⟨hv0, hvR'⟩ := Finset.mem_erase.mp hvR₁
      refine mem_abWheel0_iff.mpr ⟨hv0, fun hadj ↦ hvy ?_⟩
      have hv_mem : v ∈ R'.filter (abIcosahedralGraph.Adj 0) := Finset.mem_filter.mpr ⟨hvR', hadj⟩
      exact Finset.mem_singleton.mp (hy_singleton ▸ hv_mem)
    have he0 := ncard_edgeSet_induce_insert abIcosahedralGraph (Finset.notMem_erase 0 R')
    rw [Finset.insert_erase h0R'] at he0
    change _ = (abIcosahedralGraph.induce (R₁ : Set (Fin 12))).edgeSet.ncard +
      (R₁.filter (abIcosahedralGraph.Adj 0)).card at he0
    rw [hR₁_filt, Finset.card_singleton] at he0
    have hey := ncard_edgeSet_induce_insert abIcosahedralGraph (Finset.notMem_erase y R₁)
    rw [Finset.insert_erase hyR₁] at hey
    change _ = (abIcosahedralGraph.induce (W : Set (Fin 12))).edgeSet.ncard +
      (W.filter (abIcosahedralGraph.Adj y)).card at hey
    obtain ⟨hW3, hW3_rim⟩ := wheel0_four_set_bound hWwheel hWcard
    have hWRim : W ⊆ abRim0 := hW3_rim (by omega)
    have hy_pos := filter_inter_pos_of_sdiff_card_one hWRim (neighbor0_rim0_deg_eq_two hadj0y)
      (by rw [card_abRim0, hWcard])
    omega

private lemma six_le_ncard_edgeSet_induce_of_abf_subset {R : Finset (Fin 12)}
    (hR : R.card = 6) (hF : ({0, 1, 5} : Finset (Fin 12)) ⊆ R) :
    6 ≤ (abIcosahedralGraph.induce (R : Set (Fin 12))).edgeSet.ncard := by
  let F : Finset (Fin 12) := {0, 1, 5}
  let A : Finset (Fin 12) := {2, 4, 6}
  let B : Finset (Fin 12) := {3, 7, 10}
  let C : Finset (Fin 12) := {8, 9, 11}
  have hFcard : F.card = 3 := by decide
  have hUcard : (R \ F).card = 3 := by
    have hsd := Finset.card_sdiff_add_card_eq_card hF
    change (R \ F).card + F.card = R.card at hsd
    rw [hFcard, hR] at hsd; omega
  have heF : (abIcosahedralGraph.induce (F : Set (Fin 12))).edgeSet.ncard = 3 := by
    have h2 := two_mul_ncard_edgeSet_induce abIcosahedralGraph F
    have hs : ∑ u ∈ F, (F.filter (abIcosahedralGraph.Adj u)).card = 6 := by decide
    omega
  have heR := ncard_edgeSet_induce_disjoint_union abIcosahedralGraph
    (disjoint_sdiff_self_right : Disjoint F (R \ F))
  rw [Finset.union_sdiff_of_subset hF, heF] at heR
  set U := R \ F
  have hpart : ∀ v : Fin 12, v ∉ F → v ∈ A ∨ v ∈ B ∨ v ∈ C := by decide
  have hdAB : Disjoint A B := by decide
  have hdAC : Disjoint A C := by decide
  have hdBC : Disjoint B C := by decide
  have hdegA : ∀ v ∈ A, (F.filter (abIcosahedralGraph.Adj v)).card = 2 := by decide
  have hdegB : ∀ v ∈ B, (F.filter (abIcosahedralGraph.Adj v)).card = 1 := by decide
  have hdegC : ∀ v ∈ C, (F.filter (abIcosahedralGraph.Adj v)).card = 0 := by decide
  set UA := U ∩ A; set UB := U ∩ B; set UC := U ∩ C
  have hdU_AB : Disjoint UA UB := hdAB.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdU_AC : Disjoint UA UC := hdAC.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdU_BC : Disjoint UB UC := hdBC.mono Finset.inter_subset_right Finset.inter_subset_right
  have hU_eq : U = UA ∪ UB ∪ UC := by
    ext v; simp only [UA, UB, UC, U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    refine ⟨fun ⟨hvR, hvF⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hpart v hvF with hA | hB | hC
      · exact Or.inl (Or.inl ⟨⟨hvR, hvF⟩, hA⟩)
      · exact Or.inl (Or.inr ⟨⟨hvR, hvF⟩, hB⟩)
      · exact Or.inr ⟨⟨hvR, hvF⟩, hC⟩
    · rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
  have hdU_ABC : Disjoint (UA ∪ UB) UC := Finset.disjoint_union_left.mpr ⟨hdU_AC, hdU_BC⟩
  have hcards : UA.card + UB.card + UC.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdU_AB, ← Finset.card_union_of_disjoint hdU_ABC,
      ← hU_eq, hUcard]
  have hattach : ∑ v ∈ U, (F.filter (abIcosahedralGraph.Adj v)).card = 2 * UA.card + UB.card := by
    rw [hU_eq, Finset.sum_union hdU_ABC, Finset.sum_union hdU_AB,
      Finset.sum_congr rfl fun v hv ↦ hdegA v (Finset.inter_subset_right hv),
      Finset.sum_congr rfl fun v hv ↦ hdegB v (Finset.inter_subset_right hv),
      Finset.sum_eq_zero fun v hv ↦ hdegC v (Finset.inter_subset_right hv),
      Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_const, smul_eq_mul, mul_one, add_zero]
  rw [hattach] at heR
  have hC_clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → abIcosahedralGraph.Adj u v := by decide
  have hB_to_C : ∀ b ∈ B, (C.filter (abIcosahedralGraph.Adj b)).card = 2 := by decide
  have hC_to_B : ∀ c ∈ C, (B.filter (abIcosahedralGraph.Adj c)).card = 2 := by decide
  have hCcard : C.card = 3 := by decide
  have hBcard : B.card = 3 := by decide
  have h2U := two_mul_ncard_edgeSet_induce abIcosahedralGraph U
  rcases (by omega : UC.card = 0 ∨ UC.card = 1 ∨ UC.card = 2 ∨ UC.card = 3) with
    ht0 | ht1 | ht2 | ht3
  · omega
  · by_cases hUA0 : UA.card = 0
    · obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp ht1
      have hcUC : c ∈ UC := hc_eq ▸ Finset.mem_singleton_self c
      have hposB := filter_inter_pos_of_sdiff_card_one (Y := UB) Finset.inter_subset_right
        (hC_to_B c (Finset.inter_subset_right hcUC)) (by rw [hBcard]; omega)
      have hleU : (UB.filter (abIcosahedralGraph.Adj c)).card ≤
          (U.filter (abIcosahedralGraph.Adj c)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
      have hsum_ge := Finset.single_le_sum (f := fun u ↦ (U.filter (abIcosahedralGraph.Adj u)).card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.inter_subset_left hcUC)
      omega
    · omega
  · obtain ⟨c₁, c₂, hc12, hUC_pair⟩ := Finset.card_eq_two.mp ht2
    have hc₁UC : c₁ ∈ UC := hUC_pair ▸ Finset.mem_insert_self c₁ {c₂}
    have hc₂UC : c₂ ∈ UC := hUC_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
    have hadj_c12 : abIcosahedralGraph.Adj c₁ c₂ :=
      hC_clique c₁ (Finset.inter_subset_right hc₁UC) c₂ (Finset.inter_subset_right hc₂UC) hc12
    by_cases hUA1 : 1 ≤ UA.card
    · have hpos1 : 1 ≤ (U.filter (abIcosahedralGraph.Adj c₁)).card := Finset.card_pos.mpr
        ⟨c₂, Finset.mem_filter.mpr ⟨Finset.inter_subset_left hc₂UC, hadj_c12⟩⟩
      have hsum_ge := Finset.single_le_sum (f := fun u ↦ (U.filter (abIcosahedralGraph.Adj u)).card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.inter_subset_left hc₁UC)
      omega
    · obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp (by omega : UB.card = 1)
      have hbUB : b ∈ UB := hb_eq ▸ Finset.mem_singleton_self b
      have hposC := filter_inter_pos_of_sdiff_card_one (Y := UC) Finset.inter_subset_right
        (hB_to_C b (Finset.inter_subset_right hbUB)) (by rw [hCcard, ht2])
      have hUA_empty : UA = ∅ := Finset.card_eq_zero.mp (by omega)
      have hU_bUC : U = insert b UC := by
        rw [hU_eq, hUA_empty, Finset.empty_union, hb_eq, Finset.singleton_union]
      have heU := ncard_edgeSet_induce_insert abIcosahedralGraph
        (Finset.disjoint_left.mp hdU_BC hbUB)
      rw [← hU_bUC] at heU
      have heUC : 1 ≤ (abIcosahedralGraph.induce (UC : Set (Fin 12))).edgeSet.ncard := by
        have h2UC := two_mul_ncard_edgeSet_induce abIcosahedralGraph UC
        have hpos : 1 ≤ (UC.filter (abIcosahedralGraph.Adj c₁)).card :=
          Finset.card_pos.mpr ⟨c₂, Finset.mem_filter.mpr ⟨hc₂UC, hadj_c12⟩⟩
        have hle_sum := Finset.single_le_sum
          (f := fun u ↦ (UC.filter (abIcosahedralGraph.Adj u)).card)
          (fun _ _ ↦ Nat.zero_le _) hc₁UC
        omega
      omega
  · have hUC_eq : UC = C := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [hCcard, ht3])
    have hCU : C ⊆ U := hUC_eq ▸ (Finset.inter_subset_left : UC ⊆ U)
    have hU_eq_C : U = C := (Finset.eq_of_subset_of_card_le hCU (by rw [hCcard, hUcard])).symm
    have heC : (abIcosahedralGraph.induce (C : Set (Fin 12))).edgeSet.ncard = 3 := by
      have h2C := two_mul_ncard_edgeSet_induce abIcosahedralGraph C
      have hs : ∑ u ∈ C, (C.filter (abIcosahedralGraph.Adj u)).card = 6 := by decide
      omega
    rw [hU_eq_C, heC] at heR
    omega

/-- Every `6`-element subset of vertices of `abIcosahedralGraph` containing the face $abf$
(`{0, 1, 5}`) or the face $bfi$ (`{1, 5, 6}`) spans at least `6` edges. -/
theorem six_le_ncard_edgeSet_induce_abIcosahedralGraph_of_face_subset {R : Finset (Fin 12)}
    (hR : R.card = 6)
    (hface : ({0, 1, 5} : Finset (Fin 12)) ⊆ R ∨ ({1, 5, 6} : Finset (Fin 12)) ⊆ R) :
    6 ≤ (abIcosahedralGraph.induce (R : Set (Fin 12))).edgeSet.ncard := by
  rcases hface with habf | hbfi
  · exact six_le_ncard_edgeSet_induce_of_abf_subset hR habf
  · set R' := R.image abIcosahedralSwapIso
    have hR'card : R'.card = 6 := by
      rw [Finset.card_image_of_injective _ abIcosahedralSwapIso.injective, hR]
    have habf' : ({0, 1, 5} : Finset (Fin 12)) ⊆ R' := by
      rw [← image_abIcosahedralSwapIso_bfi]; exact Finset.image_subset_image hbfi
    rw [← ncard_edgeSet_induce_image_iso abIcosahedralSwapIso R]
    exact six_le_ncard_edgeSet_induce_of_abf_subset hR'card habf'

end IcosahedralEdgeBounds

/-! ### 4. Symbolic Terminal Forest-Capacity Profile -/

/-- Internal induced-forest capacity $p(A)$ of the gadget `abGadget` for a terminal set
`A : Finset (Fin 14)`: the supremum of `Y.card` over internal vertex subsets `Y : Finset (Fin 12)`
such that `abGadget.induce (A ∪ abInternalEmbed '' Y)` is acyclic. -/
@[expose]
noncomputable def abGadgetCap (A : Finset (Fin 14)) : ℕ :=
  sSup {n : ℕ | ∃ Y : Finset (Fin 12),
    (abGadget.induce ((A : Set (Fin 14)) ∪ abInternalEmbed '' (Y : Set (Fin 12)))).IsAcyclic ∧
      Y.card = n}

/-- Definitional expansion of `Papers.arxiv_2608_17350.abGadgetCap`. -/
theorem abGadgetCap_def (A : Finset (Fin 14)) :
    abGadgetCap A =
      sSup {n : ℕ | ∃ Y : Finset (Fin 12),
        (abGadget.induce ((A : Set (Fin 14)) ∪ abInternalEmbed '' (Y : Set (Fin 12)))).IsAcyclic ∧
          Y.card = n} := rfl

section TerminalProfile

private lemma ncard_edgeSet_induce_abIcosahedral_le_succ (Y : Finset (Fin 12)) :
    (abIcosahedralGraph.induce (Y : Set (Fin 12))).edgeSet.ncard ≤
      (abInternalGraph.induce (Y : Set (Fin 12))).edgeSet.ncard + 1 := by
  have h2I := two_mul_ncard_edgeSet_induce abIcosahedralGraph Y
  have h2J := two_mul_ncard_edgeSet_induce abInternalGraph Y
  let e15 : Fin 12 → Finset (Fin 12) := fun u ↦
    Finset.univ.filter fun v ↦ (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1)
  have hpt : ∀ u ∈ Y, (Y.filter (abIcosahedralGraph.Adj u)).card ≤
      (Y.filter (abInternalGraph.Adj u)).card + (e15 u).card := fun u _ ↦ by
    refine (Finset.card_le_card fun v hv ↦ ?_).trans (Finset.card_union_le _ _)
    obtain ⟨hvY, hadj⟩ := Finset.mem_filter.mp hv
    rcases abIcosahedralGraph_adj.mp hadj with hJ | h15
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvY, hJ⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h15⟩)
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hsum_le
  have h15_le : ∑ u ∈ Y, (e15 u).card ≤ ∑ u : Fin 12, (e15 u).card :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have h15_eq : ∑ u : Fin 12, (e15 u).card = 2 := by decide
  omega

private lemma induce_abIcosahedral_eq_abInternal_of_one_notMem {Y : Finset (Fin 12)}
    (h1 : (1 : Fin 12) ∉ Y) :
    abIcosahedralGraph.induce (Y : Set (Fin 12)) = abInternalGraph.induce (Y : Set (Fin 12)) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  change abIcosahedralGraph.Adj u v ↔ abInternalGraph.Adj u v
  rw [abIcosahedralGraph_adj]
  have hu1 : u ≠ 1 := fun h ↦ h1 (h ▸ hu)
  have hv1 : v ≠ 1 := fun h ↦ h1 (h ▸ hv)
  tauto

private lemma isAcyclic_induce_abInternal_of_subset {S : Set (Fin 14)}
    (hS : (abGadget.induce S).IsAcyclic) {Y : Finset (Fin 12)}
    (hY : ∀ x ∈ Y, abInternalEmbed x ∈ S) :
    (abInternalGraph.induce (Y : Set (Fin 12))).IsAcyclic :=
  hS.embedding
    { toFun := fun x ↦ ⟨abInternalEmbed x.1, hY x.1 x.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (abInternalEmbed.injective (congrArg Subtype.val h))
      map_rel_iff' := Iff.rfl }

private lemma not_mem_of_triangle_in_induce {S : Set (Fin 14)}
    (hS : (abGadget.induce S).IsAcyclic) {u v w : Fin 14}
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (huv : abGadget.Adj u v) (hvw : abGadget.Adj v w) (hwu : abGadget.Adj w u) : False := by
  classical
  let u' : S := ⟨u, hu⟩; let v' : S := ⟨v, hv⟩; let w' : S := ⟨w, hw⟩
  have hne_uv : u' ≠ v' := fun h ↦ huv.ne (congrArg Subtype.val h)
  have hne_vw : v' ≠ w' := fun h ↦ hvw.ne (congrArg Subtype.val h)
  have hne_wu : w' ≠ u' := fun h ↦ hwu.ne (congrArg Subtype.val h)
  refine hS.cliqueFree_three {u', v', w'} ⟨fun a ha b hb hab ↦ ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact huv
    · exact hwu.symm
    · exact huv.symm
    · exact (hab rfl).elim
    · exact hvw
    · exact hwu
    · exact hvw.symm
    · exact (hab rfl).elim
  · rw [Finset.card_insert_of_notMem (by simp [hne_uv, hne_wu.symm]),
      Finset.card_insert_of_notMem (by simp [hne_vw]), Finset.card_singleton]

/-- Symbolic upper bound on selected internal vertices in any induced forest of `abGadget`:
if `abGadget.induce S` is acyclic, then `S` contains at most `6` internal vertices, and at most `5`
when both terminals `abTermG` and `abTermH` belong to `S`. -/
theorem card_filter_abInternalEmbed_le_of_isAcyclic {S : Set (Fin 14)} [DecidablePred (· ∈ S)]
    (hS : (abGadget.induce S).IsAcyclic) :
    (Finset.univ.filter fun x : Fin 12 ↦ abInternalEmbed x ∈ S).card ≤
      6 - if abTermG ∈ S ∧ abTermH ∈ S then 1 else 0 := by
  let Yall := Finset.univ.filter fun x : Fin 12 ↦ abInternalEmbed x ∈ S
  have hYall_mem : ∀ x ∈ Yall, abInternalEmbed x ∈ S := fun x hx ↦ (Finset.mem_filter.mp hx).2
  by_cases hgh : abTermG ∈ S ∧ abTermH ∈ S
  · simp only [hgh]
    change Yall.card ≤ 5
    by_contra hlt
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq (s := Yall) (n := 6) (by omega)
    have hY_mem : ∀ x ∈ Y, abInternalEmbed x ∈ S := fun x hx ↦ hYall_mem x (hYsub hx)
    have hYJ_acyc := isAcyclic_induce_abInternal_of_subset hS hY_mem
    have h1_notMem : (1 : Fin 12) ∉ Y := fun h1Y ↦
      not_mem_of_triangle_in_induce hS hgh.1 hgh.2 (hY_mem 1 h1Y)
        abGadget_adj_term (by decide) (by decide)
    have h5_notMem : (5 : Fin 12) ∉ Y := fun h5Y ↦
      not_mem_of_triangle_in_induce hS hgh.1 hgh.2 (hY_mem 5 h5Y)
        abGadget_adj_term (by decide) (by decide)
    have hIJ_eq := induce_abIcosahedral_eq_abInternal_of_one_notMem h1_notMem
    have hYI_acyc : (abIcosahedralGraph.induce (Y : Set (Fin 12))).IsAcyclic := by rwa [hIJ_eq]
    have hne : Nonempty (Y : Set (Fin 12)) :=
      let ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Y.card); ⟨⟨x, hx⟩⟩
    have heY_le : (abIcosahedralGraph.induce (Y : Set (Fin 12))).edgeSet.ncard ≤ 5 := by
      have hle := hYI_acyc.ncard_edgeSet_add_one_le_card
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hYcard] at hle; omega
    have heY_ge := five_le_ncard_edgeSet_induce_abIcosahedralGraph_of_card_six hYcard
    have heY_eq : (abIcosahedralGraph.induce (Y : Set (Fin 12))).edgeSet.ncard = 5 := by omega
    have hRcard : (Finset.univ \ Y).card = 6 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y)
      rw [Finset.card_univ, Fintype.card_fin, hYcard] at this; omega
    have hcompl := ncard_edgeSet_induce_compl_regular isRegularOfDegree_abIcosahedralGraph Y
    rw [ncard_edgeSet_abIcosahedralGraph, hRcard, heY_eq] at hcompl
    have h0_mem : (0 : Fin 12) ∈ Y := by
      by_contra h0Y
      have habf : ({0, 1, 5} : Finset (Fin 12)) ⊆ Finset.univ \ Y := fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
        rcases hv with rfl | rfl | rfl <;> assumption
      have h6 := six_le_ncard_edgeSet_induce_abIcosahedralGraph_of_face_subset hRcard (Or.inl habf)
      omega
    have h6_mem : (6 : Fin 12) ∈ Y := by
      by_contra h6Y
      have hbfi : ({1, 5, 6} : Finset (Fin 12)) ⊆ Finset.univ \ Y := fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
        rcases hv with rfl | rfl | rfl <;> assumption
      have h6 := six_le_ncard_edgeSet_induce_abIcosahedralGraph_of_face_subset hRcard (Or.inr hbfi)
      omega
    have htree : (abInternalGraph.induce (Y : Set (Fin 12))).IsTree := by
      rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card, Nat.card_coe_set_eq,
        Set.ncard_coe_finset, hYcard, ← hIJ_eq, heY_eq]
      exact ⟨hYI_acyc, rfl⟩
    obtain ⟨p, hp⟩ := htree.connected.exists_isPath ⟨0, h0_mem⟩ ⟨6, h6_mem⟩
    let emb : abInternalGraph.induce (Y : Set (Fin 12)) ↪g abGadget.induce S :=
      { toFun := fun x ↦ ⟨abInternalEmbed x.1, hY_mem x.1 x.2⟩
        inj' := fun _ _ h ↦ Subtype.ext (abInternalEmbed.injective (congrArg Subtype.val h))
        map_rel_iff' := Iff.rfl }
    let q := p.map emb.toHom
    have hq : q.IsPath := hp.map emb.injective
    let g' : S := ⟨abTermG, hgh.1⟩; let h' : S := ⟨abTermH, hgh.2⟩
    have hg_not_supp : g' ∉ q.support := by
      rw [Walk.support_map, List.mem_map]
      exact fun ⟨x, _, hxg⟩ ↦ abInternalEmbed_ne_abTermG x.1 (congrArg Subtype.val hxg)
    have hh_not_supp : h' ∉ q.support := by
      rw [Walk.support_map, List.mem_map]
      exact fun ⟨x, _, hxh⟩ ↦ abInternalEmbed_ne_abTermH x.1 (congrArg Subtype.val hxh)
    have hadj_ag : (abGadget.induce S).Adj (emb ⟨0, h0_mem⟩) g' := by
      change abGadget.Adj (abInternalEmbed 0) abTermG; decide
    have hadj_ih : (abGadget.induce S).Adj (emb ⟨6, h6_mem⟩) h' := by
      change abGadget.Adj (abInternalEmbed 6) abTermH; decide
    exact hS.not_adj_of_adj_start_of_adj_end hq hadj_ag hg_not_supp hadj_ih hh_not_supp
      abGadget_adj_term
  · simp only [hgh, ↓reduceIte, Nat.sub_zero]
    change Yall.card ≤ 6
    by_contra hlt
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq (s := Yall) (n := 7) (by omega)
    have hYJ_acyc := isAcyclic_induce_abInternal_of_subset hS fun x hx ↦ hYall_mem x (hYsub hx)
    have hne : Nonempty (Y : Set (Fin 12)) :=
      let ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Y.card); ⟨⟨x, hx⟩⟩
    have heYJ_le : (abInternalGraph.induce (Y : Set (Fin 12))).edgeSet.ncard ≤ 6 := by
      have hle := hYJ_acyc.ncard_edgeSet_add_one_le_card
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hYcard] at hle; omega
    have hRcard : (Finset.univ \ Y).card = 5 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y)
      rw [Finset.card_univ, Fintype.card_fin, hYcard] at this; omega
    have hcompl := ncard_edgeSet_induce_compl_regular isRegularOfDegree_abIcosahedralGraph Y
    rw [ncard_edgeSet_abIcosahedralGraph, hRcard] at hcompl
    have heR_ge := three_le_ncard_edgeSet_induce_abIcosahedralGraph_of_card_five hRcard
    have heYI_le := ncard_edgeSet_induce_abIcosahedral_le_succ Y
    omega

/-- Explicit optimal internal induced-forest witnesses for each terminal selection state
`(gIn, hIn) : Bool × Bool`:
* `(false, false)` ($\varnothing$): `{1, 2, 4, 5, 6, 8}` ($b, c, e, f, i, k$);
* `(true, false)` ($\{g\}$): `{0, 2, 4, 6, 7, 9}` ($a, c, e, i, j, l$);
* `(false, true)` ($\{h\}$): `{0, 2, 4, 6, 7, 9}` ($a, c, e, i, j, l$);
* `(true, true)` ($\{g, h\}$): `{2, 3, 4, 6, 7}` ($c, d, e, i, j$). -/
@[expose]
def abGadgetWitness (gIn hIn : Bool) : Finset (Fin 12) :=
  match gIn, hIn with
  | false, false => {1, 2, 4, 5, 6, 8}
  | true, false => {0, 2, 4, 6, 7, 9}
  | false, true => {0, 2, 4, 6, 7, 9}
  | true, true => {2, 3, 4, 6, 7}

/-- Definitional expansion of `Papers.arxiv_2608_17350.abGadgetWitness`. -/
theorem abGadgetWitness_def (gIn hIn : Bool) :
    abGadgetWitness gIn hIn =
      match gIn, hIn with
      | false, false => {1, 2, 4, 5, 6, 8}
      | true, false => {0, 2, 4, 6, 7, 9}
      | false, true => {0, 2, 4, 6, 7, 9}
      | true, true => {2, 3, 4, 6, 7} := rfl

/-- Cardinality of `Papers.arxiv_2608_17350.abGadgetWitness`: `6` unless both terminals are
selected, in which case `5`. -/
@[simp, grind =]
theorem card_abGadgetWitness (gIn hIn : Bool) :
    (abGadgetWitness gIn hIn).card = 6 - if gIn && hIn then 1 else 0 := by
  cases gIn <;> cases hIn <;> decide

private lemma isAcyclic_induce_of_height_parent (W : Finset (Fin 14))
    (height : Fin 14 → ℕ) (parent : Fin 14 → Fin 14)
    (hp : ∀ v ∈ W, ∀ u ∈ W, abGadget.Adj v u → height u ≤ height v → u = parent v)
    {S : Set (Fin 14)} (hS : S ⊆ (W : Set (Fin 14))) :
    (abGadget.induce S).IsAcyclic :=
  isAcyclic_of_forall_adj_le_eq (fun x : S ↦ height x.1) fun v u w hvu hvw hu hw ↦
    Subtype.ext ((hp v.1 (hS v.2) u.1 (hS u.2) hvu hu).trans
      (hp v.1 (hS v.2) w.1 (hS w.2) hvw hw).symm)

private def abWitnessHeight : Bool → Bool → Fin 14 → ℕ
  | false, false => fun | 4 => 0 | 5 => 1 | 8 => 2 | 1 => 3 | 2 => 4 | 10 => 5 | _ => 0
  | true, false => fun | 0 => 0 | 6 => 1 | 2 => 1 | 9 => 2 | 8 => 3 | 4 => 1 | 11 => 2 | _ => 0
  | false, true => fun | 7 => 0 | 8 => 1 | 9 => 2 | 2 => 3 | 0 => 4 | 4 => 5 | 11 => 6 | _ => 0
  | true, true => fun | 6 => 0 | 7 => 1 | 8 => 2 | 9 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | _ => 0

private def abWitnessParent : Bool → Bool → Fin 14 → Fin 14
  | false, false => fun | 5 => 4 | 8 => 5 | 1 => 8 | 2 => 1 | 10 => 2 | v => v
  | true, false => fun | 6 => 0 | 2 => 0 | 9 => 2 | 8 => 9 | 4 => 0 | 11 => 4 | v => v
  | false, true => fun | 8 => 7 | 9 => 8 | 2 => 9 | 0 => 2 | 4 => 0 | 11 => 4 | v => v
  | true, true => fun | 7 => 6 | 8 => 7 | 9 => 8 | 2 => 9 | 3 => 2 | 4 => 3 | v => v

/-- For every terminal state `(gIn, hIn)`, the selected terminals together with the internal
witness `abGadgetWitness gIn hIn` induce an acyclic subgraph (in fact a tree) of `abGadget`. -/
theorem isAcyclic_induce_abGadgetWitness (gIn hIn : Bool) :
    (abGadget.induce
      ({v : Fin 14 | (v = abTermG ∧ gIn = true) ∨ (v = abTermH ∧ hIn = true)} ∪
        abInternalEmbed '' (abGadgetWitness gIn hIn : Set (Fin 12)))).IsAcyclic := by
  cases gIn <;> cases hIn
  · refine isAcyclic_induce_of_height_parent {1, 2, 4, 5, 8, 10} (abWitnessHeight false false)
      (abWitnessParent false false) (by decide) ?_
    rintro v (⟨⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨x, hx, rfl⟩)
    · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true
    · rw [Finset.mem_coe] at hx ⊢; revert x hx; decide
  · refine isAcyclic_induce_of_height_parent {0, 2, 4, 7, 8, 9, 11} (abWitnessHeight false true)
      (abWitnessParent false true) (by decide) ?_
    rintro v (⟨⟨_, h⟩ | ⟨rfl, _⟩⟩ | ⟨x, hx, rfl⟩)
    · exact absurd h Bool.false_ne_true
    · decide
    · rw [Finset.mem_coe] at hx ⊢; revert x hx; decide
  · refine isAcyclic_induce_of_height_parent {0, 2, 4, 6, 8, 9, 11} (abWitnessHeight true false)
      (abWitnessParent true false) (by decide) ?_
    rintro v (⟨⟨rfl, _⟩ | ⟨_, h⟩⟩ | ⟨x, hx, rfl⟩)
    · decide
    · exact absurd h Bool.false_ne_true
    · rw [Finset.mem_coe] at hx ⊢; revert x hx; decide
  · refine isAcyclic_induce_of_height_parent {2, 3, 4, 6, 7, 8, 9} (abWitnessHeight true true)
      (abWitnessParent true true) (by decide) ?_
    rintro v (⟨⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨x, hx, rfl⟩)
    · decide
    · decide
    · rw [Finset.mem_coe] at hx ⊢; revert x hx; decide

/-- Exact terminal forest-capacity formula for every `A ⊆ {abTermG, abTermH}`:
`abGadgetCap A = 6 - if {abTermG, abTermH} ⊆ A then 1 else 0`. -/
theorem abGadgetCap_eq_of_subset {A : Finset (Fin 14)} (hA : A ⊆ {abTermG, abTermH}) :
    abGadgetCap A = 6 - if {abTermG, abTermH} ⊆ A then 1 else 0 := by
  classical
  let gIn : Bool := decide (abTermG ∈ A)
  let hIn : Bool := decide (abTermH ∈ A)
  have hA_set : {v : Fin 14 | (v = abTermG ∧ gIn = true) ∨ (v = abTermH ∧ hIn = true)} =
      (A : Set (Fin 14)) := by
    ext v
    change ((v = abTermG ∧ gIn = true) ∨ (v = abTermH ∧ hIn = true)) ↔ v ∈ A
    simp only [gIn, hIn, decide_eq_true_eq]
    refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
    · rcases h with ⟨rfl, hg⟩ | ⟨rfl, hh⟩ <;> assumption
    · rcases Finset.mem_insert.mp (hA hv) with rfl | hh
      · exact Or.inl ⟨rfl, hv⟩
      · obtain rfl := Finset.mem_singleton.mp hh; exact Or.inr ⟨rfl, hv⟩
  have hcond : (gIn && hIn) = true ↔ ({abTermG, abTermH} : Finset (Fin 14)) ⊆ A := by
    simp only [gIn, hIn, Bool.and_eq_true, decide_eq_true_eq, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
  let S_cap : Set ℕ := {n : ℕ | ∃ Y : Finset (Fin 12),
    (abGadget.induce ((A : Set (Fin 14)) ∪ abInternalEmbed '' (Y : Set (Fin 12)))).IsAcyclic ∧
      Y.card = n}
  have hbdd : BddAbove S_cap := ⟨12, fun n ⟨Y, _, hYn⟩ ↦ by
    rw [← hYn]; exact (Finset.card_le_univ Y).trans (by simp)⟩
  have hwit_acyc : (abGadget.induce ((A : Set (Fin 14)) ∪
      abInternalEmbed '' (abGadgetWitness gIn hIn : Set (Fin 12)))).IsAcyclic := by
    rw [← hA_set]; exact isAcyclic_induce_abGadgetWitness gIn hIn
  have hwit_card : (abGadgetWitness gIn hIn).card =
      6 - if ({abTermG, abTermH} : Finset (Fin 14)) ⊆ A then 1 else 0 := by
    rw [card_abGadgetWitness]
    by_cases hsub : ({abTermG, abTermH} : Finset (Fin 14)) ⊆ A
    · have hb := hcond.mpr hsub; rw [hb]; simp only [hsub, ↓reduceIte]
    · have hb : (gIn && hIn) = false := Bool.eq_false_iff.mpr (mt hcond.mp hsub)
      rw [hb]; simp [hsub]
  have hwit_mem : (6 - if ({abTermG, abTermH} : Finset (Fin 14)) ⊆ A then 1 else 0) ∈ S_cap :=
    ⟨abGadgetWitness gIn hIn, hwit_acyc, hwit_card⟩
  rw [abGadgetCap_def]
  refine le_antisymm (csSup_le ⟨_, hwit_mem⟩ ?_) (le_csSup hbdd hwit_mem)
  rintro n ⟨Y, hYacyc, rfl⟩
  let S := (A : Set (Fin 14)) ∪ abInternalEmbed '' (Y : Set (Fin 12))
  have hub := card_filter_abInternalEmbed_le_of_isAcyclic (S := S) hYacyc
  have hY_le_filt : Y.card ≤ (Finset.univ.filter fun x : Fin 12 ↦ abInternalEmbed x ∈ S).card :=
    Finset.card_le_card fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, Or.inr ⟨x, Finset.mem_coe.mpr hx, rfl⟩⟩
  by_cases hsub : ({abTermG, abTermH} : Finset (Fin 14)) ⊆ A
  · have hgh : abTermG ∈ S ∧ abTermH ∈ S :=
      ⟨Or.inl (hsub (Finset.mem_insert_self _ _)),
        Or.inl (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    simp only [hgh] at hub
    simp only [hsub, ↓reduceIte]
    exact hY_le_filt.trans hub
  · simp only [hsub, ↓reduceIte, Nat.sub_zero]
    omega

/-- Internal forest capacity of `abGadget` with no terminals selected: `p(∅) = 6`. -/
@[simp, grind =]
theorem abGadgetCap_empty : abGadgetCap ∅ = 6 := by
  have hnot : ¬ ({abTermG, abTermH} : Finset (Fin 14)) ⊆ ∅ := by simp
  rw [abGadgetCap_eq_of_subset (Finset.empty_subset _)]; simp [hnot]

/-- Internal forest capacity of `abGadget` with terminal `abTermG` selected: `p({g}) = 6`. -/
@[simp, grind =]
theorem abGadgetCap_singleton_abTermG : abGadgetCap {abTermG} = 6 := by
  have hnot : ¬ ({abTermG, abTermH} : Finset (Fin 14)) ⊆ {abTermG} := fun h ↦
    abTermG_ne_abTermH
      (Finset.mem_singleton.mp (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).symm
  rw [abGadgetCap_eq_of_subset (by simp)]; simp [hnot]

/-- Internal forest capacity of `abGadget` with terminal `abTermH` selected: `p({h}) = 6`. -/
@[simp, grind =]
theorem abGadgetCap_singleton_abTermH : abGadgetCap {abTermH} = 6 := by
  have hnot : ¬ ({abTermG, abTermH} : Finset (Fin 14)) ⊆ {abTermH} := fun h ↦
    abTermG_ne_abTermH (Finset.mem_singleton.mp (h (Finset.mem_insert_self _ _)))
  rw [abGadgetCap_eq_of_subset (by simp)]; simp [hnot]

/-- Internal forest capacity of `abGadget` with both terminals selected: `p({g, h}) = 5`. -/
@[simp, grind =]
theorem abGadgetCap_pair : abGadgetCap {abTermG, abTermH} = 5 := by
  rw [abGadgetCap_eq_of_subset Finset.Subset.rfl]; simp

end TerminalProfile


end Papers.arxiv_2608_17350
