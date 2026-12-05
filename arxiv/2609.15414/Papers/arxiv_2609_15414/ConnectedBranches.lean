module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengli Li, Leyou Xu, Bo Zhou, "Large
   Complete Minors from a Cheeger Condition", arXiv:2609.15414,
   https://arxiv.org/abs/2609.15414. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15414.Preliminaries

/-!
# Connected Branches with Large External Neighborhoods

Formalization of Section 3.1 of:
Chengli Li, Leyou Xu, and Bo Zhou, *"Large Complete Minors from a Cheeger Condition"*,
`arXiv:2609.15414v1` (`large-complete-minors.tex`).

## Main declarations

- `Papers.arxiv_2609_15414.remainder_subgraph`: extracting a large
  induced subgraph with edge-isoperimetric constant at least `ε * d / 4` after removing a small
  vertex subset, together with a nested extension property under further small deletions.
- `connected_subset_large_vertexBoundaryFinset`: finding a nonempty connected vertex subset of
  size at most
  `ℓ` whose external neighborhood has size at least `σ * d * ℓ / 2`.
- `Papers.arxiv_2609_15414.exists_stable_connected_branches`:
  constructing a family of pairwise disjoint small connected sets whose external neighborhoods
  are disjoint from their union and remain large outside any sufficiently small vertex set.

## Source correspondence

- `\label{lem:remainder}`: `Papers.arxiv_2609_15414.remainder_subgraph`
- `\label{lem:large-neighbourhood}`:
  `Papers.arxiv_2609_15414.connected_subset_large_vertexBoundaryFinset`
- `\label{lem:stable-branches}`: `Papers.arxiv_2609_15414.exists_stable_connected_branches`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_15414

open Finset

/-! ### 1. Remainder Subgraph Lemma -/

private lemma cutEdgeCount_induce_compl {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (S₀ : Finset (U : Set V)) :
    (G.induce (U : Set V)).cutEdgeCount S₀ S₀ᶜ =
      G.cutEdgeCount (S₀.map (Function.Embedding.subtype _))
        (U \ S₀.map (Function.Embedding.subtype _)) := by
  let S : Finset V := S₀.map (Function.Embedding.subtype _)
  rw [(G.induce (U : Set V)).cutEdgeCount_def, G.cutEdgeCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
    fun q hq ↦ ?_
  · obtain ⟨hp1, hp2, hadj⟩ := (G.induce (U : Set V)).mem_interedges_iff.mp hp
    have hp1' : p.1.1 ∈ S := Finset.mem_map.mpr ⟨p.1, hp1, rfl⟩
    have hp2' : p.2.1 ∈ U \ S := by
      refine Finset.mem_sdiff.mpr ⟨p.2.2, fun hmem ↦ ?_⟩
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_map.mp hmem
      exact (Finset.mem_compl.mp hp2) (Subtype.ext hy_eq ▸ hy)
    exact G.mk_mem_interedges_iff.mpr ⟨hp1', hp2', hadj⟩
  · obtain ⟨hq1, hq2, hadj⟩ := G.mem_interedges_iff.mp hq
    obtain ⟨x, hx, hxq⟩ := Finset.mem_map.mp hq1
    obtain ⟨hq2U, hq2S⟩ := Finset.mem_sdiff.mp hq2
    let y : (U : Set V) := ⟨q.2, hq2U⟩
    have hy : y ∉ S₀ := fun hymem ↦ hq2S (Finset.mem_map.mpr ⟨y, hymem, rfl⟩)
    exact ⟨(x, y), (G.induce (U : Set V)).mk_mem_interedges_iff.mpr
      ⟨hx, Finset.mem_compl.mpr hy, by simpa [y, hxq] using hadj⟩, Prod.ext hxq rfl⟩

private lemma remainder_subgraph_first {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε d : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 < d)
    (hmax : (G.maxDegree : ℝ) ≤ d) (hcheeg : ε * d ≤ G.edgeIsoperimetric)
    {Y D₀ : Finset V} (hYD₀ : Disjoint Y D₀)
    (hY : (Y.card : ℝ) ≤ ε ^ 2 * (Fintype.card V : ℝ) / 16)
    (hD₀_card : (D₀.card : ℝ) ≤ (Fintype.card V : ℝ) / 2)
    (hD₀_cut : (G.cutEdgeCount D₀ (Finset.univ \ (Y ∪ D₀)) : ℝ) ≤
      (ε * d / 4) * (D₀.card : ℝ)) :
    ∃ D U : Finset V,
      Disjoint Y D ∧ Disjoint Y U ∧ Disjoint D U ∧ Y ∪ D ∪ U = Finset.univ ∧
      D₀ ⊆ D ∧
      (G.cutEdgeCount D U : ℝ) ≤ (ε * d / 4) * (D.card : ℝ) ∧
      (D.card : ℝ) ≤ 4 * (Y.card : ℝ) / (3 * ε) ∧
      (Fintype.card V : ℝ) / 2 ≤ (U.card : ℝ) ∧
      ε * d / 4 ≤ (G.induce (U : Set V)).edgeIsoperimetric := by
  let ℱ : Finset (Finset V) := Finset.univ.filter fun R : Finset V ↦
    Disjoint Y R ∧ D₀ ⊆ R ∧ (R.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 ∧
      (G.cutEdgeCount R (Finset.univ \ (Y ∪ R)) : ℝ) ≤ (ε * d / 4) * (R.card : ℝ)
  have hD₀ℱ : D₀ ∈ ℱ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ D₀, hYD₀, Subset.rfl, hD₀_card, hD₀_cut⟩
  obtain ⟨D, hDℱ, hDmax⟩ := ℱ.exists_max_image Finset.card ⟨D₀, hD₀ℱ⟩
  obtain ⟨_, hYD, hD₀D, hD_card, hD_cut⟩ := Finset.mem_filter.mp hDℱ
  let U : Finset V := Finset.univ \ (Y ∪ D)
  have hYU : Disjoint Y U := Finset.disjoint_right.mpr fun _ hv hmem ↦
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left D hmem)
  have hDU : Disjoint D U := Finset.disjoint_right.mpr fun _ hv hmem ↦
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right Y hmem)
  have hpart : Y ∪ D ∪ U = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hD_cut' : (G.cutEdgeCount D U : ℝ) ≤ (ε * d / 4) * (D.card : ℝ) := hD_cut
  have hD_Y : (D.card : ℝ) ≤ 4 * (Y.card : ℝ) / (3 * ε) := by
    rcases Nat.eq_zero_or_pos D.card with hD0 | hDpos
    · rw [hD0, Nat.cast_zero]
      positivity
    · have hDhalf : 2 * D.card ≤ Fintype.card V := by
        have h1 : (D.card : ℝ) * 2 ≤ (Fintype.card V : ℝ) := (le_div_iff₀ (by norm_num)).mp hD_card
        have h2 : D.card * 2 ≤ Fintype.card V := by exact_mod_cast h1
        omega
      have hcutD : ε * d * (D.card : ℝ) ≤ (G.cutEdgeCount D Dᶜ : ℝ) := by
        calc
          ε * d * (D.card : ℝ) ≤ G.edgeIsoperimetric * (D.card : ℝ) := by gcongr
          _ ≤ (G.cutEdgeCount D Dᶜ : ℝ) :=
            G.edgeIsoperimetric_mul_card_le_cutEdgeCount_compl hDpos hDhalf
      have hDc : Dᶜ = U ∪ Y := by
        ext v
        simp only [Finset.mem_compl, Finset.mem_union, U, Finset.mem_sdiff, Finset.mem_univ,
          true_and, not_or]
        by_cases hvY : v ∈ Y
        · simp [hvY, Finset.disjoint_left.mp hYD hvY]
        · simp [hvY]
      have hcut_add :
          G.cutEdgeCount D Dᶜ = G.cutEdgeCount D U + G.cutEdgeCount D Y := by
        rw [hDc]
        exact G.cutEdgeCount_union_right D hYU.symm
      have hcutY : (G.cutEdgeCount D Y : ℝ) ≤ (Y.card : ℝ) * d := by
        have h1 : (G.cutEdgeCount D Y : ℝ) ≤ (Y.card : ℝ) * (G.maxDegree : ℝ) := by
          exact_mod_cast G.cutEdgeCount_le_card_mul_maxDegree_right D Y
        exact h1.trans (by gcongr)
      have hmul_d : (3 * ε * (D.card : ℝ) / 4) * d ≤ (Y.card : ℝ) * d := by
        have hcast : (G.cutEdgeCount D Dᶜ : ℝ) =
            (G.cutEdgeCount D U : ℝ) + (G.cutEdgeCount D Y : ℝ) := by
          exact_mod_cast hcut_add
        linarith
      have hdiv_d : 3 * ε * (D.card : ℝ) / 4 ≤ (Y.card : ℝ) :=
        le_of_mul_le_mul_right hmul_d hd
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hD_n : (D.card : ℝ) ≤ ε * (Fintype.card V : ℝ) / 12 := by
    refine hD_Y.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 4 * (Y.card : ℝ) * 12 ≤ 4 * (ε ^ 2 * (Fintype.card V : ℝ) / 16) * 12 := by gcongr
    have h2 : 4 * (ε ^ 2 * (Fintype.card V : ℝ) / 16) * 12 =
        ε * (Fintype.card V : ℝ) * (3 * ε) := by
      ring
    linarith
  have hU_card : (Fintype.card V : ℝ) / 2 ≤ (U.card : ℝ) := by
    have hYDU : Disjoint (Y ∪ D) U := Finset.disjoint_union_left.mpr ⟨hYU, hDU⟩
    have hcard_sum : Fintype.card V = Y.card + D.card + U.card := by
      rw [← Finset.card_univ, ← hpart,
        Finset.card_union_of_disjoint hYDU,
        Finset.card_union_of_disjoint hYD]
    have hcard_real : (Fintype.card V : ℝ) = (Y.card : ℝ) + (D.card : ℝ) + (U.card : ℝ) := by
      exact_mod_cast hcard_sum
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have hYn : (Y.card : ℝ) ≤ (Fintype.card V : ℝ) / 16 := by
      calc
        (Y.card : ℝ) ≤ ε ^ 2 * (Fintype.card V : ℝ) / 16 := hY
        _ ≤ 1 * (Fintype.card V : ℝ) / 16 := by gcongr
        _ = (Fintype.card V : ℝ) / 16 := by ring
    have hDn : (D.card : ℝ) ≤ (Fintype.card V : ℝ) / 12 := by
      calc
        (D.card : ℝ) ≤ ε * (Fintype.card V : ℝ) / 12 := hD_n
        _ ≤ 1 * (Fintype.card V : ℝ) / 12 := by gcongr
        _ = (Fintype.card V : ℝ) / 12 := by ring
    linarith
  have hU_cheeg : ε * d / 4 ≤ (G.induce (U : Set V)).edgeIsoperimetric := by
    by_cases hY0 : Y = ∅
    · have hD0 : D = ∅ := by
        have hDle : (D.card : ℝ) ≤ 0 := by
          simpa [hY0] using hD_Y
        have hDc : D.card = 0 := by
          exact_mod_cast le_antisymm hDle (Nat.cast_nonneg _)
        exact Finset.card_eq_zero.mp hDc
      have hUuniv : U = Finset.univ := by
        simp [U, hY0, hD0]
      let e : (U : Set V) ≃ V :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, by simp [hUuniv]⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let φ : G.induce (U : Set V) ≃g G :=
        { toEquiv := e
          map_rel_iff' := Iff.rfl }
      have hiso : G.edgeIsoperimetric = (G.induce (U : Set V)).edgeIsoperimetric :=
        φ.edgeIsoperimetric_eq
      have hεd_pos : 0 < ε * d := mul_pos hε0 hd
      linarith
    · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hY0
      have hYpos : (1 : ℝ) ≤ (Y.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨y₀, hy₀⟩
      have hεsq : ε ^ 2 ≤ 1 := by nlinarith
      have hV16 : (16 : ℝ) ≤ (Fintype.card V : ℝ) := by
        have h1 : (1 : ℝ) ≤ 1 * (Fintype.card V : ℝ) / 16 := by
          calc
            (1 : ℝ) ≤ (Y.card : ℝ) := hYpos
            _ ≤ ε ^ 2 * (Fintype.card V : ℝ) / 16 := hY
            _ ≤ 1 * (Fintype.card V : ℝ) / 16 := by gcongr
        linarith
      have hU_ft : Fintype.card (U : Set V) = U.card := by simp
      have hU2 : 2 ≤ Fintype.card (U : Set V) := by
        rw [hU_ft]
        exact_mod_cast (by linarith : (2 : ℝ) ≤ (U.card : ℝ))
      by_contra! hlt
      obtain ⟨S₀, hS₀pos, hS₀half, hS₀eq⟩ :=
        (G.induce (U : Set V)).exists_finset_edgeIsoperimetric_eq hU2
      let S : Finset V := S₀.map (Function.Embedding.subtype _)
      have hSU : S ⊆ U := fun v hv ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
        exact x.2
      have hScard : S.card = S₀.card := Finset.card_map _
      have hSpos : 0 < S.card := hScard ▸ hS₀pos
      have hScut_lt : (G.cutEdgeCount S (U \ S) : ℝ) < (ε * d / 4) * (S.card : ℝ) := by
        rw [← cutEdgeCount_induce_compl,
          (G.induce (U : Set V)).cutEdgeCount_compl_eq_outCutArcCount_toDigraph, hScard]
        have hSreal : (0 : ℝ) < (S₀.card : ℝ) := Nat.cast_pos.mpr hS₀pos
        rw [← div_lt_iff₀ hSreal, ← hS₀eq]
        exact hlt
      have hShalfV : 2 * S.card ≤ Fintype.card V := by
        have hUle : U.card ≤ Fintype.card V := by
          rw [← Finset.card_univ]
          exact Finset.card_le_card (Finset.subset_univ U)
        rw [hU_ft] at hS₀half
        omega
      have hScut_ge : ε * d * (S.card : ℝ) ≤ (G.cutEdgeCount S Sᶜ : ℝ) := by
        calc
          ε * d * (S.card : ℝ) ≤ G.edgeIsoperimetric * (S.card : ℝ) := by gcongr
          _ ≤ (G.cutEdgeCount S Sᶜ : ℝ) :=
            G.edgeIsoperimetric_mul_card_le_cutEdgeCount_compl hSpos hShalfV
      have hSc : Sᶜ = (U \ S) ∪ D ∪ Y := by
        ext v
        simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, U, Finset.mem_univ,
          true_and, not_or]
        constructor
        · intro hvS
          by_cases hvY : v ∈ Y
          · exact Or.inr hvY
          · by_cases hvD : v ∈ D
            · exact Or.inl (Or.inr hvD)
            · exact Or.inl (Or.inl ⟨⟨hvY, hvD⟩, hvS⟩)
        · rintro ((⟨_, hvS⟩ | hvD) | hvY) hvS'
          · exact hvS hvS'
          · exact Finset.disjoint_left.mp hDU hvD (hSU hvS')
          · exact Finset.disjoint_left.mp hYU hvY (hSU hvS')
      have hSD : Disjoint S D := hDU.symm.mono_left hSU
      have hSY : Disjoint S Y := hYU.symm.mono_left hSU
      have hUS_D : Disjoint (U \ S) D := hDU.symm.mono_left Finset.sdiff_subset
      have hUS_Y : Disjoint (U \ S) Y := hYU.symm.mono_left Finset.sdiff_subset
      have hUSD_Y : Disjoint ((U \ S) ∪ D) Y :=
        Finset.disjoint_union_left.mpr ⟨hUS_Y, hYD.symm⟩
      have hScut_split :
          G.cutEdgeCount S Sᶜ =
            G.cutEdgeCount S (U \ S) + G.cutEdgeCount S D + G.cutEdgeCount S Y := by
        rw [hSc, G.cutEdgeCount_union_right S hUSD_Y, G.cutEdgeCount_union_right S hUS_D]
      have hSD_cut : (G.cutEdgeCount S D : ℝ) ≤ (D.card : ℝ) * d := by
        have h1 : (G.cutEdgeCount S D : ℝ) ≤ (D.card : ℝ) * (G.maxDegree : ℝ) := by
          exact_mod_cast G.cutEdgeCount_le_card_mul_maxDegree_right S D
        exact h1.trans (by gcongr)
      have hSY_cut : (G.cutEdgeCount S Y : ℝ) ≤ (Y.card : ℝ) * d := by
        have h1 : (G.cutEdgeCount S Y : ℝ) ≤ (Y.card : ℝ) * (G.maxDegree : ℝ) := by
          exact_mod_cast G.cutEdgeCount_le_card_mul_maxDegree_right S Y
        exact h1.trans (by gcongr)
      have hmul_d : (3 * ε * (S.card : ℝ) / 4) * d < ((D.card : ℝ) + (Y.card : ℝ)) * d := by
        have hcast : (G.cutEdgeCount S Sᶜ : ℝ) =
            (G.cutEdgeCount S (U \ S) : ℝ) + (G.cutEdgeCount S D : ℝ) +
              (G.cutEdgeCount S Y : ℝ) := by
          exact_mod_cast hScut_split
        linarith
      have hdiv_d : 3 * ε * (S.card : ℝ) / 4 < (D.card : ℝ) + (Y.card : ℝ) :=
        lt_of_mul_lt_mul_right hmul_d hd.le
      have hS_lt : (S.card : ℝ) < 4 * ((D.card : ℝ) + (Y.card : ℝ)) / (3 * ε) :=
        (lt_div_iff₀ (by positivity)).mpr (by linarith)
      have hDS_card : ((D ∪ S).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
        rw [Finset.card_union_of_disjoint hSD.symm, Nat.cast_add]
        have hDY_sum : (D.card : ℝ) + (Y.card : ℝ) ≤
            ε * (Fintype.card V : ℝ) / 12 + ε ^ 2 * (Fintype.card V : ℝ) / 16 := by
          linarith
        have hS_n : (S.card : ℝ) <
            (Fintype.card V : ℝ) / 9 + ε * (Fintype.card V : ℝ) / 12 := by
          refine hS_lt.trans_le ?_
          rw [div_le_iff₀ (by positivity)]
          have h1 : 4 * ((D.card : ℝ) + (Y.card : ℝ)) ≤
              4 * (ε * (Fintype.card V : ℝ) / 12 + ε ^ 2 * (Fintype.card V : ℝ) / 16) := by
            gcongr
          have h2 : 4 * (ε * (Fintype.card V : ℝ) / 12 + ε ^ 2 * (Fintype.card V : ℝ) / 16) =
              ((Fintype.card V : ℝ) / 9 + ε * (Fintype.card V : ℝ) / 12) * (3 * ε) := by
            ring
          linarith
        have hε_n : ε * (Fintype.card V : ℝ) ≤ 1 * (Fintype.card V : ℝ) := by gcongr
        linarith
      have hU_sdiff : Finset.univ \ (Y ∪ (D ∪ S)) = U \ S := by
        ext v
        simp [U, and_assoc]
      have hDS_cut : (G.cutEdgeCount (D ∪ S) (Finset.univ \ (Y ∪ (D ∪ S))) : ℝ) ≤
          (ε * d / 4) * ((D ∪ S).card : ℝ) := by
        rw [hU_sdiff, G.cutEdgeCount_comm,
          G.cutEdgeCount_union_right (U \ S) hSD.symm,
          G.cutEdgeCount_comm (U \ S) D, G.cutEdgeCount_comm (U \ S) S]
        have hD_mono : (G.cutEdgeCount D (U \ S) : ℝ) ≤ (G.cutEdgeCount D U : ℝ) := by
          exact_mod_cast G.cutEdgeCount_mono_right Finset.sdiff_subset
        rw [Finset.card_union_of_disjoint hSD.symm]
        push_cast
        linarith
      have hYDS : Disjoint Y (D ∪ S) := Finset.disjoint_union_right.mpr ⟨hYD, hSY.symm⟩
      have hDSℱ : D ∪ S ∈ ℱ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hYDS, hD₀D.trans Finset.subset_union_left, hDS_card, hDS_cut⟩
      have hDS_le : (D ∪ S).card ≤ D.card := hDmax (D ∪ S) hDSℱ
      rw [Finset.card_union_of_disjoint hSD.symm] at hDS_le
      omega
  exact ⟨D, U, hYD, hYU, hDU, hpart, hD₀D, hD_cut', hD_Y, hU_card, hU_cheeg⟩

/-- After removing a small vertex set `Y` from an expander `G` and starting from an initial
partition `Y ∪ D₀ ∪ U₀ = V(G)` with small cut `e_G(D₀, U₀) ≤ (ε * d / 4) * |D₀|`, one can enlarge
`D₀` to `D` with `|D| ≤ 4 * |Y| / (3 * ε)` and `|U| ≥ |V(G)| / 2` so that `G[U]` has
edge-isoperimetric constant at least `ε * d / 4`, and further small deletions `Z ⊆ U` extend
this partition monotonically. -/
theorem remainder_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε d : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 < d)
    (hmax : (G.maxDegree : ℝ) ≤ d) (hcheeg : ε * d ≤ G.edgeIsoperimetric)
    {Y D₀ U₀ : Finset V}
    (hYD₀ : Disjoint Y D₀) (hYU₀ : Disjoint Y U₀) (hD₀U₀ : Disjoint D₀ U₀)
    (hpart₀ : Y ∪ D₀ ∪ U₀ = Finset.univ)
    (hY : (Y.card : ℝ) ≤ ε ^ 2 * (Fintype.card V : ℝ) / 16)
    (hD₀_card : (D₀.card : ℝ) ≤ (Fintype.card V : ℝ) / 2)
    (hD₀_cut : (G.cutEdgeCount D₀ U₀ : ℝ) ≤ (ε * d / 4) * (D₀.card : ℝ)) :
    ∃ D U : Finset V,
      Disjoint Y D ∧ Disjoint Y U ∧ Disjoint D U ∧ Y ∪ D ∪ U = Finset.univ ∧
      D₀ ⊆ D ∧
      (G.cutEdgeCount D U : ℝ) ≤ (ε * d / 4) * (D.card : ℝ) ∧
      (D.card : ℝ) ≤ 4 * (Y.card : ℝ) / (3 * ε) ∧
      (Fintype.card V : ℝ) / 2 ≤ (U.card : ℝ) ∧
      ε * d / 4 ≤ (G.induce (U : Set V)).edgeIsoperimetric ∧
      ∀ Z : Finset V, Z ⊆ U →
        ((Y ∪ Z).card : ℝ) ≤ ε ^ 2 * (Fintype.card V : ℝ) / 16 →
        ∃ D' U' : Finset V,
          Disjoint (Y ∪ Z) D' ∧ Disjoint (Y ∪ Z) U' ∧ Disjoint D' U' ∧
          (Y ∪ Z) ∪ D' ∪ U' = Finset.univ ∧
          D ⊆ D' ∧ U' ⊆ U \ Z ∧
          (G.cutEdgeCount D' U' : ℝ) ≤ (ε * d / 4) * (D'.card : ℝ) ∧
          (D'.card : ℝ) ≤ 4 * ((Y ∪ Z).card : ℝ) / (3 * ε) ∧
          (Fintype.card V : ℝ) / 2 ≤ (U'.card : ℝ) ∧
          ε * d / 4 ≤ (G.induce (U' : Set V)).edgeIsoperimetric := by
  have hU₀_eq : U₀ = Finset.univ \ (Y ∪ D₀) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
    constructor
    · intro hv
      exact ⟨Finset.disjoint_right.mp hYU₀ hv, Finset.disjoint_right.mp hD₀U₀ hv⟩
    · rintro ⟨hvY, hvD₀⟩
      have hv_univ : v ∈ Y ∪ D₀ ∪ U₀ := hpart₀ ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv_univ with hvYD | hvU₀
      · rcases Finset.mem_union.mp hvYD with hvY' | hvD₀'
        · exact absurd hvY' hvY
        · exact absurd hvD₀' hvD₀
      · exact hvU₀
  obtain ⟨D, U, hYD, hYU, hDU, hpart, hD₀D, hD_cut, hD_Y, hU_card, hU_cheeg⟩ :=
    remainder_subgraph_first G hε0 hε1 hd hmax hcheeg hYD₀ hY hD₀_card (hU₀_eq ▸ hD₀_cut)
  refine ⟨D, U, hYD, hYU, hDU, hpart, hD₀D, hD_cut, hD_Y, hU_card, hU_cheeg, fun Z hZU hYZ ↦ ?_⟩
  have hZD : Disjoint Z D := Finset.disjoint_of_subset_left hZU hDU.symm
  have hYZ_D : Disjoint (Y ∪ Z) D := Finset.disjoint_union_left.mpr ⟨hYD, hZD⟩
  have hD_half : (D.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
    have hD_n : (D.card : ℝ) ≤ ε * (Fintype.card V : ℝ) / 12 := by
      refine hD_Y.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 4 * (Y.card : ℝ) * 12 ≤ 4 * (ε ^ 2 * (Fintype.card V : ℝ) / 16) * 12 := by gcongr
      have h2 : 4 * (ε ^ 2 * (Fintype.card V : ℝ) / 16) * 12 =
          ε * (Fintype.card V : ℝ) * (3 * ε) := by
        ring
      linarith
    have hε_n : ε * (Fintype.card V : ℝ) ≤ 1 * (Fintype.card V : ℝ) := by gcongr
    linarith
  have hUZ_eq : Finset.univ \ ((Y ∪ Z) ∪ D) = U \ Z := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
    constructor
    · rintro ⟨⟨hvY, hvZ⟩, hvD⟩
      have hv_univ : v ∈ Y ∪ D ∪ U := hpart ▸ Finset.mem_univ v
      refine ⟨?_, hvZ⟩
      rcases Finset.mem_union.mp hv_univ with hvYD | hvU
      · rcases Finset.mem_union.mp hvYD with hvY' | hvD'
        · exact absurd hvY' hvY
        · exact absurd hvD' hvD
      · exact hvU
    · rintro ⟨hvU, hvZ⟩
      exact ⟨⟨Finset.disjoint_right.mp hYU hvU, hvZ⟩, Finset.disjoint_right.mp hDU hvU⟩
  have hD_cut_Z : (G.cutEdgeCount D (Finset.univ \ ((Y ∪ Z) ∪ D)) : ℝ) ≤
      (ε * d / 4) * (D.card : ℝ) := by
    rw [hUZ_eq]
    have hmono : (G.cutEdgeCount D (U \ Z) : ℝ) ≤ (G.cutEdgeCount D U : ℝ) := by
      exact_mod_cast G.cutEdgeCount_mono_right Finset.sdiff_subset
    exact hmono.trans hD_cut
  obtain ⟨D', U', hYZD', hYZU', hD'U', hpart', hDD', hD'_cut, hD'_Y, hU'_card, hU'_cheeg⟩ :=
    remainder_subgraph_first G hε0 hε1 hd hmax hcheeg hYZ_D hYZ hD_half hD_cut_Z
  have hU'sub : U' ⊆ U \ Z := fun v hv ↦ by
    have hvYZ : v ∉ Y ∪ Z := Finset.disjoint_right.mp hYZU' hv
    have hvD' : v ∉ D' := Finset.disjoint_right.mp hD'U' hv
    have hv_univ : v ∈ Y ∪ D ∪ U := hpart ▸ Finset.mem_univ v
    refine Finset.mem_sdiff.mpr ⟨?_, fun hvZ ↦ hvYZ (Finset.mem_union_right Y hvZ)⟩
    rcases Finset.mem_union.mp hv_univ with hvYD | hvU
    · rcases Finset.mem_union.mp hvYD with hvY | hvD
      · exact absurd (Finset.mem_union_left Z hvY) hvYZ
      · exact absurd (hDD' hvD) hvD'
    · exact hvU
  exact ⟨D', U', hYZD', hYZU', hD'U', hpart', hDD', hU'sub, hD'_cut, hD'_Y, hU'_card, hU'_cheeg⟩

/-! ### 2. Connected Sets with Large External Neighborhoods -/

private lemma cutEdgeCount_le_sum_filter_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B C : Finset V) :
    G.cutEdgeCount B C ≤ ∑ x ∈ B, #(G.neighborFinset x ∩ C) := by
  rw [G.cutEdgeCount_eq_sum_degreeIn_left]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [G.degreeIn_def, G.neighborFinsetIn_eq_inter]

private lemma connected_induce_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Connected := by
  refine { preconnected := fun x y ↦ ⟨?_⟩, nonempty := ⟨⟨v, Finset.mem_singleton_self v⟩⟩ }
  have hx : x.1 = v := Finset.mem_singleton.mp x.2
  have hy : y.1 = v := Finset.mem_singleton.mp y.2
  have hxy : x = y := Subtype.ext (hx.trans hy.symm)
  subst hxy
  exact SimpleGraph.Walk.nil

/-- In any `N`-vertex graph with maximum degree at most `d ≥ 4` and edge-isoperimetric constant
at least `σ * d ≥ 2`, every integer `1 ≤ ℓ ≤ N / d` admits a nonempty connected vertex subset `A`
of cardinality at most `ℓ` whose external neighborhood has cardinality at least `σ * d * ℓ / 2`. -/
theorem connected_subset_large_vertexBoundaryFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {σ d : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hd4 : 4 ≤ d) (hσd : 2 ≤ σ * d)
    (hmax : (G.maxDegree : ℝ) ≤ d) (hcheeg : σ * d ≤ G.edgeIsoperimetric)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓN : (ℓ : ℝ) ≤ (Fintype.card V : ℝ) / d) :
    ∃ A : Finset V,
      A.Nonempty ∧ (G.induce (A : Set V)).Connected ∧ A.card ≤ ℓ ∧
      σ * d * (ℓ : ℝ) / 2 ≤ ((G.vertexBoundaryFinset A).card : ℝ) := by
  classical
  have hiso_pos : 0 < G.edgeIsoperimetric := by linarith
  have hGconn : G.Connected := G.connected_of_edgeIsoperimetric_pos hiso_pos
  have hV2 : 2 ≤ Fintype.card V := G.two_le_card_of_edgeIsoperimetric_pos hiso_pos
  have hℓd_le_N : (ℓ : ℝ) * d ≤ (Fintype.card V : ℝ) := (le_div_iff₀ (by linarith)).mp hℓN
  have h4ℓ_le_N : 4 * ℓ ≤ Fintype.card V := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
    have h1 : (4 : ℝ) * (ℓ : ℝ) ≤ (ℓ : ℝ) * d := by nlinarith
    have h2 : ((4 * ℓ : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
      push_cast
      exact h1.trans hℓd_le_N
    exact_mod_cast h2
  let T : ℝ := σ * d * (ℓ : ℝ) / 2
  have hT_upper : T ≤ (Fintype.card V : ℝ) / 2 - (ℓ : ℝ) + 1 := by
    by_cases hℓ_eq : ℓ = 1
    · have hσd_le : σ * d ≤ d := by nlinarith
      have hℓ_real : (ℓ : ℝ) = 1 := by exact_mod_cast hℓ_eq
      have hd_le_N : d ≤ (Fintype.card V : ℝ) := by
        rw [hℓ_real, one_mul] at hℓd_le_N
        exact hℓd_le_N
      dsimp [T]
      rw [hℓ_real]
      linarith
    · obtain ⟨R, hRcard, hRconn⟩ :=
        G.exists_connected_subset_card_eq hGconn hℓ1 (by omega : ℓ ≤ Fintype.card V)
      have hRedges : ℓ - 1 ≤ #(G.induce (R : Set V)).edgeFinset :=
        hRcard ▸ G.card_sub_one_le_card_edgeFinset_of_connected hRconn
      have hdeg_sum := G.sum_degree_eq_two_mul_induce_add_cutEdgeCount_compl R
      have hdeg_le : ∑ v ∈ R, G.degree v ≤ ℓ * G.maxDegree := by
        calc
          ∑ v ∈ R, G.degree v ≤ ∑ _v ∈ R, G.maxDegree :=
            Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
          _ = R.card * G.maxDegree := by rw [Finset.sum_const, smul_eq_mul]
          _ = ℓ * G.maxDegree := by rw [hRcard]
      have hnat : 2 * (ℓ - 1) + G.cutEdgeCount R Rᶜ ≤ ℓ * G.maxDegree := by omega
      have hreal : 2 * ((ℓ : ℝ) - 1) + (G.cutEdgeCount R Rᶜ : ℝ) ≤ (ℓ : ℝ) * d := by
        have hcast : (2 * ((ℓ - 1 : ℕ) : ℝ)) + (G.cutEdgeCount R Rᶜ : ℝ) ≤
            (ℓ : ℝ) * (G.maxDegree : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hℓ1, Nat.cast_one] at hcast
        have hmax' : (ℓ : ℝ) * (G.maxDegree : ℝ) ≤ (ℓ : ℝ) * d := by gcongr
        exact hcast.trans hmax'
      have hcut_ge : σ * d * (ℓ : ℝ) ≤ (G.cutEdgeCount R Rᶜ : ℝ) := by
        have h1 := G.edgeIsoperimetric_mul_card_le_cutEdgeCount_compl
          (by omega : 0 < R.card) (by omega : 2 * R.card ≤ Fintype.card V)
        rw [hRcard] at h1
        exact h1.trans' (by gcongr)
      dsimp [T]
      linarith
  have hclaim : ∀ k : ℕ, 1 ≤ k → k ≤ ℓ →
      ∃ A : Finset V,
        A.Nonempty ∧ (G.induce (A : Set V)).Connected ∧ A.card ≤ k ∧
        min T (σ * d + ((k : ℝ) - 1) * (σ * d / 2)) ≤ ((G.vertexBoundaryFinset A).card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro hk1 _
      omega
    | succ k ih =>
      intro _ hkℓ
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
        refine ⟨{v₀}, Finset.singleton_nonempty v₀, connected_induce_singleton G v₀,
          by simp only [Finset.card_singleton, le_refl], ?_⟩
        rw [G.card_vertexBoundaryFinset_singleton v₀]
        have hdeg : σ * d ≤ (G.degree v₀ : ℝ) :=
          hcheeg.trans (G.edgeIsoperimetric_le_degree hV2 v₀)
        exact ((min_le_right _ _).trans_eq (by ring)).trans hdeg
      · obtain ⟨A, hAne, hAconn, hAcard, hAbnd⟩ := ih hkpos (Nat.le_of_succ_le hkℓ)
        by_cases hT : T ≤ ((G.vertexBoundaryFinset A).card : ℝ)
        · exact ⟨A, hAne, hAconn, Nat.le_succ_of_le hAcard, (min_le_left _ _).trans hT⟩
        · push Not at hT
          have hB_ge : σ * d + ((k : ℝ) - 1) * (σ * d / 2) ≤
              ((G.vertexBoundaryFinset A).card : ℝ) := by
            rcases min_le_iff.mp hAbnd with h1 | h2
            · exact absurd h1 (not_le_of_gt hT)
            · exact h2
          let B : Finset V := G.vertexBoundaryFinset A
          let S : Finset V := A ∪ B
          have hAB : Disjoint A B := G.disjoint_vertexBoundaryFinset A
          have hScard_eq : S.card = A.card + B.card := Finset.card_union_of_disjoint hAB
          have hSpos : 0 < S.card := by
            obtain ⟨a, ha⟩ := hAne
            exact Finset.card_pos.mpr ⟨a, Finset.mem_union_left B ha⟩
          have hShalf : 2 * S.card ≤ Fintype.card V := by
            by_contra! hgt
            have hSreal : (Fintype.card V : ℝ) / 2 < (S.card : ℝ) := by
              rw [div_lt_iff₀ (by norm_num)]
              exact_mod_cast (by omega : Fintype.card V < S.card * 2)
            have hAreal : (A.card : ℝ) ≤ (ℓ : ℝ) - 1 := by
              have h1 : ((A.card : ℕ) : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : A.card ≤ ℓ - 1)
              rwa [Nat.cast_sub hℓ1, Nat.cast_one] at h1
            have hScast : (S.card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
              exact_mod_cast hScard_eq
            linarith
          have hA_no_edge : G.cutEdgeCount A Sᶜ = 0 := by
            rw [G.cutEdgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            rintro ⟨u, v⟩ huv
            obtain ⟨hu, hv, hadj⟩ := G.mem_interedges_iff.mp huv
            have hvS : v ∈ S := by
              by_cases hvA : v ∈ A
              · exact Finset.mem_union_left B hvA
              · exact Finset.mem_union_right A
                  (G.mem_vertexBoundaryFinset_iff.mpr ⟨hvA, u, hu, hadj⟩)
            exact (Finset.mem_compl.mp hv) hvS
          have hScut_le : G.cutEdgeCount S Sᶜ ≤ ∑ x ∈ B, #(G.neighborFinset x ∩ Sᶜ) := by
            rw [G.cutEdgeCount_comm, G.cutEdgeCount_union_right Sᶜ hAB,
              G.cutEdgeCount_comm Sᶜ A, G.cutEdgeCount_comm Sᶜ B, hA_no_edge, zero_add]
            exact cutEdgeCount_le_sum_filter_neighbor G B Sᶜ
          have hScut_ge : σ * d * (S.card : ℝ) ≤ (G.cutEdgeCount S Sᶜ : ℝ) :=
            (G.edgeIsoperimetric_mul_card_le_cutEdgeCount_compl hSpos hShalf).trans' (by gcongr)
          have hBne : B.Nonempty := by
            by_contra hBemp
            rw [Finset.not_nonempty_iff_eq_empty] at hBemp
            rw [hBemp, Finset.sum_empty, Nat.le_zero] at hScut_le
            rw [hScut_le, Nat.cast_zero] at hScut_ge
            have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
            nlinarith
          have hBS : (B.card : ℝ) ≤ (S.card : ℝ) := by
            exact_mod_cast (by omega : B.card ≤ S.card)
          have hsum_ge : σ * d * (B.card : ℝ) ≤
              ∑ x ∈ B, (#(G.neighborFinset x ∩ Sᶜ) : ℝ) := by
            calc
              σ * d * (B.card : ℝ) ≤ σ * d * (S.card : ℝ) := by gcongr
              _ ≤ (G.cutEdgeCount S Sᶜ : ℝ) := hScut_ge
              _ ≤ ∑ x ∈ B, (#(G.neighborFinset x ∩ Sᶜ) : ℝ) := by exact_mod_cast hScut_le
          have hx_ex : ∃ x ∈ B, σ * d ≤ (#(G.neighborFinset x ∩ Sᶜ) : ℝ) := by
            by_contra! hlt
            have hsum_lt : ∑ x ∈ B, (#(G.neighborFinset x ∩ Sᶜ) : ℝ) < ∑ _x ∈ B, (σ * d) :=
              Finset.sum_lt_sum_of_nonempty hBne hlt
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum_lt
            linarith
          obtain ⟨x, hxB, hx_deg⟩ := hx_ex
          let A' : Finset V := insert x A
          obtain ⟨hxA, u, huA, hux⟩ := G.mem_vertexBoundaryFinset_iff.mp hxB
          have hsing : (G.induce (({x} : Finset V) : Set V)).Connected :=
            connected_induce_singleton G x
          have hA'conn : (G.induce (A' : Set V)).Connected := by
            dsimp [A']
            rw [← Finset.union_singleton]
            exact G.connected_union_of_edge hAconn hsing
              ⟨u, huA, x, Finset.mem_singleton_self x, hux⟩
          have hA'card : A'.card ≤ k + 1 :=
            (Finset.card_insert_le x A).trans (Nat.succ_le_succ hAcard)
          have hdisj_new : Disjoint (B \ {x}) (G.neighborFinset x ∩ Sᶜ) :=
            Finset.disjoint_left.mpr fun y hy1 hy2 ↦
              (Finset.mem_compl.mp (Finset.mem_inter.mp hy2).2)
                (Finset.mem_union_right A (Finset.mem_sdiff.mp hy1).1)
          have hsub_new : (B \ {x}) ∪ (G.neighborFinset x ∩ Sᶜ) ⊆ G.vertexBoundaryFinset A' := by
            intro y hy
            rcases Finset.mem_union.mp hy with hy1 | hy2
            · obtain ⟨hyB, hyx⟩ := Finset.mem_sdiff.mp hy1
              obtain ⟨hyA, w, hwA, hwy⟩ := G.mem_vertexBoundaryFinset_iff.mp hyB
              exact G.mem_vertexBoundaryFinset_iff.mpr
                ⟨fun hyA' ↦ (Finset.mem_insert.mp hyA').elim
                  (Finset.notMem_singleton.mp hyx) hyA,
                  w, Finset.mem_insert_of_mem hwA, hwy⟩
            · obtain ⟨hyN, hySc⟩ := Finset.mem_inter.mp hy2
              have hyS : y ∉ S := Finset.mem_compl.mp hySc
              have hyA : y ∉ A := fun h ↦ hyS (Finset.mem_union_left B h)
              have hyx : y ≠ x := fun h ↦ hyS (Finset.mem_union_right A (h ▸ hxB))
              exact G.mem_vertexBoundaryFinset_iff.mpr
                ⟨fun hyA' ↦ (Finset.mem_insert.mp hyA').elim hyx hyA,
                  x, Finset.mem_insert_self x A, (G.mem_neighborFinset x y).mp hyN⟩
          have hB'_real : (B.card : ℝ) - 1 ≤ ((B \ {x}).card : ℝ) := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hxB,
              Nat.cast_sub (Finset.card_pos.mpr ⟨x, hxB⟩), Nat.cast_one]
          have hA'ext : σ * d + (((k + 1 : ℕ) : ℝ) - 1) * (σ * d / 2) ≤
              ((G.vertexBoundaryFinset A').card : ℝ) := by
            have hcard_le : (B \ {x}).card + (G.neighborFinset x ∩ Sᶜ).card ≤
                (G.vertexBoundaryFinset A').card := by
              rw [← Finset.card_union_of_disjoint hdisj_new]
              exact Finset.card_le_card hsub_new
            have hcard_real : ((B \ {x}).card : ℝ) + (#(G.neighborFinset x ∩ Sᶜ) : ℝ) ≤
                ((G.vertexBoundaryFinset A').card : ℝ) := by
              exact_mod_cast hcard_le
            have hstep : σ * d / 2 ≤ σ * d - 1 := by linarith
            push_cast
            linarith
          exact ⟨A', Finset.insert_nonempty x A, hA'conn, hA'card,
            (min_le_right _ _).trans hA'ext⟩
  obtain ⟨A, hAne, hAconn, hAcard, hAbnd⟩ := hclaim ℓ hℓ1 le_rfl
  have hT_le : T ≤ σ * d + ((ℓ : ℝ) - 1) * (σ * d / 2) := by
    have hdiff : σ * d + ((ℓ : ℝ) - 1) * (σ * d / 2) - T = σ * d / 2 := by
      dsimp [T]
      ring
    linarith
  rw [min_eq_left hT_le] at hAbnd
  exact ⟨A, hAne, hAconn, hAcard, hAbnd⟩

/-! ### 3. Stable Connected Branches Lemma -/

private lemma double_count_filter_card {ι V : Type*} [DecidableEq V]
    (I : Finset ι) (R : ι → Finset V) (X : Finset V) :
    ∑ i ∈ I, (R i ∩ X).card = ∑ v ∈ X, (I.filter fun i ↦ v ∈ R i).card := by
  have h1 : ∀ i, (R i ∩ X).card = ∑ v ∈ X, if v ∈ R i then 1 else 0 := fun i ↦ by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  simp_rw [h1, Finset.card_filter]
  exact Finset.sum_comm

private lemma exists_disjoint_connected_family {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε d : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hd4 : 4 ≤ d) (hεd : 2 ≤ ε * d / 4)
    (hmax : (G.maxDegree : ℝ) ≤ d) (hcheeg : ε * d ≤ G.edgeIsoperimetric)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓN : (ℓ : ℝ) ≤ (Fintype.card V : ℝ) / (2 * d))
    {M s : ℕ} (hM_le : (M : ℝ) ≤ ε ^ 2 * (Fintype.card V : ℝ) / (32 * (ℓ : ℝ)))
    (hs_le : (s : ℝ) ≤ ε * d * (ℓ : ℝ) / 8) :
    ∃ A W : Fin M → Finset V,
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (∀ i, (A i).Nonempty ∧ (G.induce (A i : Set V)).Connected ∧ (A i).card ≤ ℓ ∧
        W i ⊆ G.vertexBoundaryFinset (A i) ∧ (W i).card = s) := by
  classical
  have hd_pos : 0 < d := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
  have hMℓ : (M : ℝ) * (ℓ : ℝ) ≤ ε ^ 2 * (Fintype.card V : ℝ) / 32 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 32 * (ℓ : ℝ))).mp hM_le
    linarith
  have hclaim : ∀ k : ℕ, k ≤ M →
      ∃ A W : Fin k → Finset V,
        Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        (∀ i, (A i).Nonempty ∧ (G.induce (A i : Set V)).Connected ∧ (A i).card ≤ ℓ ∧
          W i ⊆ G.vertexBoundaryFinset (A i) ∧ (W i).card = s) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro hkM
      obtain ⟨A, W, hApair, hAprop⟩ := ih (Nat.le_of_succ_le hkM)
      let Y : Finset V := Finset.univ.biUnion A
      have hY_card : (Y.card : ℝ) ≤ ε ^ 2 * (Fintype.card V : ℝ) / 16 := by
        have hY_nat : Y.card ≤ k * ℓ := by
          calc
            Y.card ≤ ∑ i : Fin k, (A i).card := Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin k, ℓ := Finset.sum_le_sum fun i _ ↦ (hAprop i).2.2.1
            _ = k * ℓ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hk_le_M : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : k ≤ M)
        have hV_nonneg : 0 ≤ ε ^ 2 * (Fintype.card V : ℝ) := by positivity
        calc
          (Y.card : ℝ) ≤ (k : ℝ) * (ℓ : ℝ) := by exact_mod_cast hY_nat
          _ ≤ (M : ℝ) * (ℓ : ℝ) := by gcongr
          _ ≤ ε ^ 2 * (Fintype.card V : ℝ) / 32 := hMℓ
          _ ≤ ε ^ 2 * (Fintype.card V : ℝ) / 16 := by linarith
      let U₀ : Finset V := Finset.univ \ Y
      have hYU₀ : Disjoint Y U₀ := disjoint_sdiff_self_right
      have hD₀U₀ : Disjoint ∅ U₀ := disjoint_empty_left U₀
      have hpart₀ : Y ∪ ∅ ∪ U₀ = Finset.univ := by simp [U₀]
      have hD₀_card : ((∅ : Finset V).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
      have hD₀_cut : (G.cutEdgeCount ∅ U₀ : ℝ) ≤ (ε * d / 4) * ((∅ : Finset V).card : ℝ) := by
        simp [SimpleGraph.cutEdgeCount_eq_sum_degreeIn_left]
      obtain ⟨D, U, _, hYU, _, _, _, _, _, hU_card, hU_cheeg, _⟩ :=
        remainder_subgraph G hε0 hε1 hd_pos hmax hcheeg
          (disjoint_empty_right Y) hYU₀ hD₀U₀ hpart₀ hY_card hD₀_card hD₀_cut
      let H : SimpleGraph (U : Set V) := G.induce (U : Set V)
      have hHmax : (H.maxDegree : ℝ) ≤ d := by
        have hHle : H.maxDegree ≤ G.maxDegree := by
          refine H.maxDegree_le_of_forall_degree_le _ fun u ↦ ?_
          rw [← H.card_neighborFinset_eq_degree u]
          calc
            #(H.neighborFinset u) ≤ #(G.neighborFinset u.1) :=
              Finset.card_le_card_of_injOn Subtype.val
                (fun w hw ↦ (G.mem_neighborFinset u.1 w.1).mpr
                  ((H.mem_neighborFinset u w).mp hw))
                (fun _ _ _ _ h ↦ Subtype.ext h)
            _ = G.degree u.1 := G.card_neighborFinset_eq_degree u.1
            _ ≤ G.maxDegree := G.degree_le_maxDegree u.1
        exact (by exact_mod_cast hHle : (H.maxDegree : ℝ) ≤ (G.maxDegree : ℝ)).trans hmax
      have hU_ft : Fintype.card (U : Set V) = U.card := by simp
      have hℓU : (ℓ : ℝ) ≤ (Fintype.card (U : Set V) : ℝ) / d := by
        rw [hU_ft]
        calc
          (ℓ : ℝ) ≤ (Fintype.card V : ℝ) / (2 * d) := hℓN
          _ = ((Fintype.card V : ℝ) / 2) / d := by ring
          _ ≤ (U.card : ℝ) / d := by gcongr
      obtain ⟨A₀, hA₀ne, hA₀conn, hA₀card, hA₀ext⟩ :=
        connected_subset_large_vertexBoundaryFinset H (σ := ε / 4) (by positivity)
          (by linarith) hd4 (by linarith [hεd]) hHmax (by linarith [hU_cheeg]) hℓ1 hℓU
      let A_new : Finset V := A₀.map (Function.Embedding.subtype _)
      let W_cand : Finset V := (H.vertexBoundaryFinset A₀).map (Function.Embedding.subtype _)
      have hA_sub : A_new ⊆ U := fun v hv ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
        exact u.2
      have hYA_new : Disjoint Y A_new := hYU.mono_right hA_sub
      have hA_new_ne : A_new.Nonempty := hA₀ne.map
      have hA_new_conn : (G.induce (A_new : Set V)).Connected := by
        let e : (A₀ : Set (U : Set V)) ≃ (A_new : Set V) :=
          { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
            invFun := fun v ↦ ⟨⟨v.1, hA_sub v.2⟩, by
              obtain ⟨u, hu, huv⟩ := Finset.mem_map.mp v.2
              have : u = ⟨v.1, hA_sub v.2⟩ := Subtype.ext huv
              exact this ▸ hu⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        let φ : H.induce (A₀ : Set (U : Set V)) ≃g G.induce (A_new : Set V) :=
          { toEquiv := e
            map_rel_iff' := Iff.rfl }
        exact φ.connected_iff.mp hA₀conn
      have hA_new_card : A_new.card ≤ ℓ := (Finset.card_map _).trans_le hA₀card
      have hW_cand_sub : W_cand ⊆ G.vertexBoundaryFinset A_new :=
        G.vertexBoundaryFinset_induce_subset U A₀
      have hsW : s ≤ W_cand.card := by
        rw [Finset.card_map]
        have h1 : (s : ℝ) ≤ ((H.vertexBoundaryFinset A₀).card : ℝ) := by
          calc
            (s : ℝ) ≤ ε * d * (ℓ : ℝ) / 8 := hs_le
            _ = (ε / 4) * d * (ℓ : ℝ) / 2 := by ring
            _ ≤ ((H.vertexBoundaryFinset A₀).card : ℝ) := hA₀ext
        exact_mod_cast h1
      obtain ⟨W_new, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hsW
      refine ⟨Fin.snoc A A_new, Fin.snoc W W_new, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => exact absurd rfl hij
          | cast j' =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact (hYA_new.mono_left (Finset.subset_biUnion_of_mem A (Finset.mem_univ j'))).symm
        | cast i' =>
          induction j using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact hYA_new.mono_left (Finset.subset_biUnion_of_mem A (Finset.mem_univ i'))
          | cast j' =>
            simp only [Fin.snoc_castSucc]
            exact hApair (fun h ↦ hij (congrArg Fin.castSucc h))
      · induction i using Fin.lastCases with
        | last =>
          generalize hA_eq : (Fin.snoc A A_new : Fin (k + 1) → Finset V) (Fin.last k) = A_tmp
          rw [Fin.snoc_last] at hA_eq
          subst hA_eq
          simp only [Fin.snoc_last]
          exact ⟨hA_new_ne, hA_new_conn, hA_new_card, hW_sub.trans hW_cand_sub, hW_card⟩
        | cast i' =>
          generalize hA_eq : (Fin.snoc A A_new : Fin (k + 1) → Finset V) i'.castSucc = A_tmp
          rw [Fin.snoc_castSucc] at hA_eq
          subst hA_eq
          simp only [Fin.snoc_castSucc]
          exact hAprop i'
  exact hclaim M le_rfl

private lemma card_filter_mem_le_maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℕ}
    (A W : Fin M → Finset V) (hApair : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hWsub : ∀ i, W i ⊆ G.vertexBoundaryFinset (A i)) (v : V) :
    (Finset.univ.filter fun i ↦ v ∈ W i).card ≤ G.maxDegree := by
  let I_v : Finset (Fin M) := Finset.univ.filter fun i ↦ v ∈ W i
  let S : Fin M → Finset V := fun i ↦ A i ∩ G.neighborFinset v
  have hSdisj : (I_v : Set (Fin M)).PairwiseDisjoint S := fun i _ j _ hij ↦
    (hApair hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hSne : ∀ i ∈ I_v, 1 ≤ (S i).card := fun i hi ↦ by
    have hvW : v ∈ W i := (Finset.mem_filter.mp hi).2
    obtain ⟨_, u, huA, huv⟩ := G.mem_vertexBoundaryFinset_iff.mp (hWsub i hvW)
    exact Finset.card_pos.mpr
      ⟨u, Finset.mem_inter.mpr ⟨huA, (G.mem_neighborFinset v u).mpr huv.symm⟩⟩
  calc
    I_v.card = ∑ _i ∈ I_v, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ I_v, (S i).card := Finset.sum_le_sum hSne
    _ = (I_v.biUnion S).card := (Finset.card_biUnion hSdisj).symm
    _ ≤ (G.neighborFinset v).card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
    _ = G.degree v := G.card_neighborFinset_eq_degree v
    _ ≤ G.maxDegree := G.degree_le_maxDegree v

private lemma exists_trimmed_subfamily {V : Type*} [DecidableEq V]
    {M s Λ m₀ : ℕ} {p d : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 4) (hd0 : 0 < d)
    (hs0 : 0 < s) (hm₀_le : (m₀ : ℝ) ≤ p * (M : ℝ) / 3)
    (hΛ_ge : 35 * p * d / 12 ≤ (Λ : ℝ))
    (W : Fin M → Finset V) (hWcard : ∀ i, (W i).card = s)
    (hWdeg : ∀ v : V, ((Finset.univ.filter fun i ↦ v ∈ W i).card : ℝ) ≤ d) :
    ∀ j : ℕ, j ≤ m₀ →
      ∃ (I : Finset (Fin M)) (R : Fin M → Finset V),
        I.card = j ∧
        (∀ i ∈ I, R i ⊆ W i ∧ 7 * (s : ℝ) / 8 < ((R i).card : ℝ)) ∧
        (∀ v : V, (I.filter fun i ↦ v ∈ R i).card ≤ Λ) := by
  have hΛpos : 0 < Λ := by
    have h1 : (0 : ℝ) < 35 * p * d / 12 := by positivity
    exact Nat.cast_pos.mp (h1.trans_le hΛ_ge)
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨∅, fun _ ↦ ∅, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨I, R, hIcard, hIR, hIdeg⟩ := ih (Nat.le_of_succ_le hj)
    let degj : V → ℕ := fun v ↦ (I.filter fun i ↦ v ∈ R i).card
    let U_W : Finset V := I.biUnion W
    let S_j : Finset V := U_W.filter fun v ↦ degj v = Λ
    have hsum_eq : ∑ v ∈ U_W, degj v = ∑ i ∈ I, (R i).card := by
      have h := double_count_filter_card I R U_W
      have hinter : ∀ i ∈ I, R i ∩ U_W = R i := fun i hi ↦
        Finset.inter_eq_left.mpr ((hIR i hi).1.trans (Finset.subset_biUnion_of_mem W hi))
      rw [← h, Finset.sum_congr rfl fun i hi ↦ congrArg Finset.card (hinter i hi)]
    have hΛS : Λ * S_j.card ≤ j * s := by
      have h1 : Λ * S_j.card ≤ ∑ v ∈ U_W, degj v := by
        calc
          Λ * S_j.card = ∑ _v ∈ S_j, Λ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ v ∈ S_j, degj v :=
            Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2.symm
          _ ≤ ∑ v ∈ U_W, degj v :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ U_W)
      have h2 : ∑ i ∈ I, (R i).card ≤ j * s := by
        calc
          ∑ i ∈ I, (R i).card ≤ ∑ _i ∈ I, s :=
            Finset.sum_le_sum fun i hi ↦ (Finset.card_le_card (hIR i hi).1).trans_eq (hWcard i)
          _ = j * s := by rw [Finset.sum_const, hIcard, smul_eq_mul]
      omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have hm₀_pos : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ m₀)
      have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hpM_le : p * (M : ℝ) ≤ (1 / 4) * (M : ℝ) := by gcongr
      linarith
    have hpM_le : p * (M : ℝ) ≤ (1 / 4) * (M : ℝ) := by gcongr
    have hrem_card : 11 * (M : ℝ) / 12 < ((Finset.univ \ I).card : ℝ) := by
      have hcard_sdiff : (Finset.univ \ I).card = M - j := by
        have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin M)) I
        rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hIcard] at h
        omega
      have hj_lt : (j : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : j < m₀)
      have hj_le_M : j ≤ M := by
        have h1 : (j : ℝ) ≤ (M : ℝ) := by linarith
        exact_mod_cast h1
      rw [hcard_sdiff, Nat.cast_sub hj_le_M]
      linarith
    have hsum_WS : ∑ i ∈ Finset.univ \ I, ((W i ∩ S_j).card : ℝ) <
        ∑ _i ∈ Finset.univ \ I, ((s : ℝ) / 8) := by
      have hcount_WS : ∑ i ∈ Finset.univ \ I, (W i ∩ S_j).card =
          ∑ v ∈ S_j, ((Finset.univ \ I).filter fun i ↦ v ∈ W i).card :=
        double_count_filter_card (Finset.univ \ I) W S_j
      have hWS_le_d : ∑ i ∈ Finset.univ \ I, ((W i ∩ S_j).card : ℝ) ≤
          (S_j.card : ℝ) * d := by
        have hcast : ∑ i ∈ Finset.univ \ I, ((W i ∩ S_j).card : ℝ) =
            ∑ v ∈ S_j, (((Finset.univ \ I).filter fun i ↦ v ∈ W i).card : ℝ) := by
          exact_mod_cast hcount_WS
        rw [hcast]
        calc
          ∑ v ∈ S_j, (((Finset.univ \ I).filter fun i ↦ v ∈ W i).card : ℝ)
              ≤ ∑ v ∈ S_j, ((Finset.univ.filter fun i ↦ v ∈ W i).card : ℝ) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            exact_mod_cast Finset.card_le_card
              (Finset.filter_subset_filter _ (Finset.subset_univ _))
          _ ≤ ∑ _v ∈ S_j, d := Finset.sum_le_sum fun v _ ↦ hWdeg v
          _ = (S_j.card : ℝ) * d := by rw [Finset.sum_const, nsmul_eq_mul]
      have hS_le : (S_j.card : ℝ) * (Λ : ℝ) ≤ (j : ℝ) * (s : ℝ) := by
        rw [mul_comm]
        exact_mod_cast hΛS
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs0
      have hj_le : (j : ℝ) ≤ p * (M : ℝ) / 3 := by
        have hj_lt : (j : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : j ≤ m₀)
        exact hj_lt.trans hm₀_le
      have hΛpos' : (0 : ℝ) < (Λ : ℝ) := Nat.cast_pos.mpr hΛpos
      have hdiv : (S_j.card : ℝ) * d < ((Finset.univ \ I).card : ℝ) * ((s : ℝ) / 8) := by
        have hS_div : (S_j.card : ℝ) ≤ (j : ℝ) * (s : ℝ) / (Λ : ℝ) :=
          (le_div_iff₀ hΛpos').mpr hS_le
        have hinv_Λ : (1 : ℝ) / (Λ : ℝ) ≤ 1 / (35 * p * d / 12) :=
          one_div_le_one_div_of_le (by positivity) hΛ_ge
        have hleft : (S_j.card : ℝ) * d ≤ (4 / 35) * (M : ℝ) * (s : ℝ) := by
          calc
            (S_j.card : ℝ) * d ≤ ((j : ℝ) * (s : ℝ) / (Λ : ℝ)) * d := by gcongr
            _ = (j : ℝ) * (s : ℝ) * d * (1 / (Λ : ℝ)) := by ring
            _ ≤ (p * (M : ℝ) / 3) * (s : ℝ) * d * (1 / (35 * p * d / 12)) := by gcongr
            _ = (4 / 35) * (M : ℝ) * (s : ℝ) := by
              field_simp [hp0.ne', hd0.ne']
              ring
        have hright : (11 / 96) * (M : ℝ) * (s : ℝ) <
            ((Finset.univ \ I).card : ℝ) * ((s : ℝ) / 8) := by
          have h1 : (11 * (M : ℝ) / 12) * ((s : ℝ) / 8) <
              ((Finset.univ \ I).card : ℝ) * ((s : ℝ) / 8) := by
            gcongr
          have h2 : (11 * (M : ℝ) / 12) * ((s : ℝ) / 8) =
              (11 / 96) * (M : ℝ) * (s : ℝ) := by
            ring
          linarith
        have hMs_pos : 0 < (M : ℝ) * (s : ℝ) := mul_pos hM_pos hs_pos
        linarith
      rw [Finset.sum_const, nsmul_eq_mul]
      exact hWS_le_d.trans_lt hdiv
    have hi_ex : ∃ i ∈ Finset.univ \ I, ((W i ∩ S_j).card : ℝ) < (s : ℝ) / 8 := by
      by_contra! hge
      have hsum_ge : ∑ _i ∈ Finset.univ \ I, ((s : ℝ) / 8) ≤
          ∑ i ∈ Finset.univ \ I, ((W i ∩ S_j).card : ℝ) :=
        Finset.sum_le_sum hge
      linarith
    obtain ⟨i_new, hi_new, hi_lt⟩ := hi_ex
    have hi_not_I : i_new ∉ I := (Finset.mem_sdiff.mp hi_new).2
    refine ⟨insert i_new I, Function.update R i_new (W i_new \ S_j),
      Finset.card_insert_of_notMem hi_not_I ▸ hIcard ▸ rfl, fun i hi ↦ ?_, fun v ↦ ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hiI
      · refine ⟨by simp [Finset.sdiff_subset], ?_⟩
        rw [Function.update_self]
        have hcard_eq : (W i \ S_j).card + (W i ∩ S_j).card = s := by
          rw [Finset.card_sdiff_add_card_inter, hWcard i]
        have hcard_real : ((W i \ S_j).card : ℝ) + ((W i ∩ S_j).card : ℝ) = (s : ℝ) := by
          exact_mod_cast hcard_eq
        linarith
      · have hne : i ≠ i_new := fun h ↦ hi_not_I (h ▸ hiI)
        rw [Function.update_of_ne hne]
        exact hIR i hiI
    · let R' := Function.update R i_new (W i_new \ S_j)
      have hfilt_sub : (insert i_new I).filter (fun i ↦ v ∈ R' i) ⊆
          insert i_new (I.filter fun i ↦ v ∈ R i) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rcases Finset.mem_insert.mp hi.1 with rfl | hiI
        · exact Finset.mem_insert_self i _
        · have hne : i ≠ i_new := fun h ↦ hi_not_I (h ▸ hiI)
          dsimp [R'] at hi
          rw [Function.update_of_ne hne] at hi
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hiI, hi.2⟩)
      by_cases hvS : v ∈ S_j
      · have hv_not : v ∉ R' i_new := by
          dsimp [R']
          rw [Function.update_self]
          exact fun h ↦ (Finset.mem_sdiff.mp h).2 hvS
        have hfilt_eq : (insert i_new I).filter (fun i ↦ v ∈ R' i) =
            I.filter (fun i ↦ v ∈ R i) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hiI, hvi⟩
            · exact absurd hvi hv_not
            · have hne : i ≠ i_new := fun h ↦ hi_not_I (h ▸ hiI)
              dsimp [R'] at hvi
              rw [Function.update_of_ne hne] at hvi
              exact ⟨hiI, hvi⟩
          · rintro ⟨hiI, hvi⟩
            have hne : i ≠ i_new := fun h ↦ hi_not_I (h ▸ hiI)
            exact ⟨Or.inr hiI, by dsimp [R']; rw [Function.update_of_ne hne]; exact hvi⟩
        rw [hfilt_eq]
        exact hIdeg v
      · have hdeg_lt : degj v < Λ := by
          by_cases hvU : v ∈ U_W
          · have hle : degj v ≤ Λ := hIdeg v
            have hne : degj v ≠ Λ := fun h ↦ hvS (Finset.mem_filter.mpr ⟨hvU, h⟩)
            omega
          · have hdeg0 : degj v = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i hi hvi
              exact hvU (Finset.mem_biUnion.mpr ⟨i, hi, (hIR i hi).1 hvi⟩)
            omega
        calc
          ((insert i_new I).filter fun i ↦ v ∈ R' i).card
              ≤ (insert i_new (I.filter fun i ↦ v ∈ R i)).card := Finset.card_le_card hfilt_sub
          _ ≤ (I.filter fun i ↦ v ∈ R i).card + 1 := Finset.card_insert_le _ _
          _ = degj v + 1 := rfl
          _ ≤ Λ := by omega

/-- For every `ε ∈ (0, 1]`, there exist constants `c, ξ, ζ > 0` with `c ≤ 1 / 32`,
`ξ ≤ 1 / 2048`, `ζ ≤ ε`, and an integer `d₂ ≥ 4` such that every graph `G` with maximum degree at
most `d ≥ d₂` and `h(G) ≥ ε * d` contains, for every integer `2 ≤ ℓ ≤ |V(G)| / (2 * d)`, a family
of `m` (`ξ * |V(G)| / ℓ ≤ m ≤ 4 * ξ * |V(G)| / ℓ`) pairwise disjoint nonempty connected sets
`A₁, ..., A_m` of size at most `ℓ` whose union `X` satisfies `|X| ≤ ε * ζ * |V(G)| / 32`,
together with subsets `Q_i ⊆ N_G(A_i) \ X` of size at least `c * d * ℓ` such that deleting any set
`Z` of at most `ζ * |V(G)|` vertices reduces fewer than `m / 16` of the sets `Q_i` below size
`c * d * ℓ`. -/
theorem exists_stable_connected_branches {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c ξ ζ : ℝ, 0 < c ∧ 0 < ξ ∧ 0 < ζ ∧ c ≤ 1 / 32 ∧ ξ ≤ 1 / 2048 ∧ ζ ≤ ε ∧
      ∃ d₂ : ℕ, 4 ≤ d₂ ∧
        ∀ {V : Type*} [Fintype V] [DecidableEq V]
          (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℝ},
          (G.maxDegree : ℝ) ≤ d → ε * d ≤ G.edgeIsoperimetric → (d₂ : ℝ) ≤ d →
          ∀ {ℓ : ℕ}, 2 ≤ ℓ → (ℓ : ℝ) ≤ (Fintype.card V : ℝ) / (2 * d) →
            ∃ m : ℕ, 1 ≤ m ∧ ∃ A Q : Fin m → Finset V,
              Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
              (∀ i, (A i).Nonempty ∧ (G.induce (A i : Set V)).Connected) ∧
              (let X : Finset V := Finset.univ.biUnion A
              ξ * (Fintype.card V : ℝ) / (ℓ : ℝ) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ 4 * ξ * (Fintype.card V : ℝ) / (ℓ : ℝ) ∧
              (X.card : ℝ) ≤ ε * ζ * (Fintype.card V : ℝ) / 32 ∧
              (∀ i, (A i).card ≤ ℓ ∧ Q i ⊆ G.vertexBoundaryFinset (A i) \ X ∧
                c * d * (ℓ : ℝ) ≤ ((Q i).card : ℝ)) ∧
              (∀ Z : Finset V, (Z.card : ℝ) ≤ ζ * (Fintype.card V : ℝ) →
                (((Finset.univ : Finset (Fin m)).filter fun i ↦
                  (((Q i \ Z).card : ℝ) < c * d * (ℓ : ℝ))).card : ℝ) < (m : ℝ) / 16)) := by
  let ζ : ℝ := ε ^ 3 / 2 ^ 22
  let p : ℝ := min (1 / 4) (min (ε / 6400) (4 * ζ / ε))
  let c : ℝ := ε / 32
  let ξ : ℝ := p * ε ^ 2 / 512
  have hζ_pos : 0 < ζ := by positivity
  have hp_pos : 0 < p := by positivity
  have hp1 : p ≤ 1 / 4 := min_le_left _ _
  have hp2 : p ≤ ε / 6400 := (min_le_right _ _).trans (min_le_left _ _)
  have hp3 : p ≤ 4 * ζ / ε := (min_le_right _ _).trans (min_le_right _ _)
  have hc_pos : 0 < c := by positivity
  have hξ_pos : 0 < ξ := by positivity
  have hc_le : c ≤ 1 / 32 := by dsimp [c]; linarith
  have hξ_le : ξ ≤ 1 / 2048 := by
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have h1 : p * ε ^ 2 ≤ (1 / 4) * 1 := mul_le_mul hp1 hεsq (by positivity) (by norm_num)
    dsimp [ξ]
    linarith
  have hζ_le : ζ ≤ ε := by
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have h1 : ε ^ 3 ≤ 1 * ε := by
      calc
        ε ^ 3 = ε ^ 2 * ε := by ring
        _ ≤ 1 * ε := by gcongr
    dsimp [ζ]
    linarith
  let B : ℝ := max 4 (max (32 / ε ^ 2) (max (16 * (24 / p + 1) / ε ^ 2) (max (8 / ε) (12 / p))))
  obtain ⟨d₂, hd₂_ge⟩ := exists_nat_ge B
  have hd₂4 : 4 ≤ d₂ := by
    have h1 : (4 : ℝ) ≤ (d₂ : ℝ) := (le_max_left _ _).trans hd₂_ge
    exact_mod_cast h1
  refine ⟨c, ξ, ζ, hc_pos, hξ_pos, hζ_pos, hc_le, hξ_le, hζ_le, d₂, hd₂4, ?_⟩
  intro V _ _ G _ d hmax hcheeg hd₂_le ℓ hℓ2 hℓN
  have hd4 : 4 ≤ d := ((le_max_left _ _).trans hd₂_ge).trans hd₂_le
  have hd_pos : 0 < d := by linarith
  have h32_d : 32 / ε ^ 2 ≤ d :=
    ((le_max_right _ _).trans' (le_max_left _ _)).trans (hd₂_ge.trans hd₂_le)
  have hx_d : 24 / p + 1 ≤ ε ^ 2 * d / 16 := by
    have h1 : 16 * (24 / p + 1) / ε ^ 2 ≤ d :=
      ((le_max_right _ _).trans' ((le_max_right _ _).trans' (le_max_left _ _))).trans
        (hd₂_ge.trans hd₂_le)
    rw [div_le_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hy_d : 2 ≤ ε * d / 4 := by
    have h1 : 8 / ε ≤ d :=
      ((le_max_right _ _).trans' ((le_max_right _ _).trans'
        ((le_max_right _ _).trans' (le_max_left _ _)))).trans (hd₂_ge.trans hd₂_le)
    rw [div_le_iff₀ hε0] at h1
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hpd_12 : 12 ≤ p * d := by
    have h1 : 12 / p ≤ d :=
      ((le_max_right _ _).trans' ((le_max_right _ _).trans'
        ((le_max_right _ _).trans' (le_max_right _ _)))).trans (hd₂_ge.trans hd₂_le)
    rw [div_le_iff₀ hp_pos] at h1
    linarith
  let n : ℕ := Fintype.card V
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (ℓ : ℝ) * (2 * d) ≤ (n : ℝ) := (le_div_iff₀ (by positivity)).mp hℓN
    nlinarith
  let x : ℝ := ε ^ 2 * (n : ℝ) / (32 * (ℓ : ℝ))
  let y : ℝ := ε * d * (ℓ : ℝ) / 8
  let M : ℕ := Nat.floor x
  let s : ℕ := Nat.floor y
  have hx_ge : 24 / p + 1 ≤ x := by
    have h1 : 2 * d ≤ (n : ℝ) / (ℓ : ℝ) := by
      rw [le_div_iff₀ hℓ_pos]
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * d)).mp hℓN
      linarith
    have h2 : ε ^ 2 * d / 16 ≤ x := by
      have h3 : ε ^ 2 * (2 * d) ≤ ε ^ 2 * ((n : ℝ) / (ℓ : ℝ)) := by gcongr
      have h4 : ε ^ 2 * (2 * d) / 32 = ε ^ 2 * d / 16 := by ring
      have h5 : ε ^ 2 * ((n : ℝ) / (ℓ : ℝ)) / 32 = x := by
        dsimp [x]
        ring
      linarith
    exact hx_d.trans h2
  have hy_ge : 2 ≤ y := by
    have hℓ_real : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    have h1 : ε * d / 4 ≤ y := by
      have h2 : ε * d * 2 ≤ ε * d * (ℓ : ℝ) := by gcongr
      dsimp [y]
      linarith
    exact hy_d.trans h1
  have hM_le : (M : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hs_le : (s : ℝ) ≤ y := Nat.floor_le (by positivity)
  have hMp : 24 / p ≤ (M : ℝ) := by
    have h1 : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have hpM_24 : 24 ≤ p * (M : ℝ) := by
    rw [div_le_iff₀ hp_pos] at hMp
    linarith
  have hMx : ε ^ 2 * (n : ℝ) / (64 * (ℓ : ℝ)) ≤ (M : ℝ) := by
    have h1 : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (2 : ℝ) ≤ x := by
      have h3 : (1 : ℝ) ≤ 24 / p := (one_le_div hp_pos).mpr (by linarith)
      linarith
    have h3 : x / 2 ≤ (M : ℝ) := by linarith
    have h4 : x / 2 = ε ^ 2 * (n : ℝ) / (64 * (ℓ : ℝ)) := by
      dsimp [x]
      ring
    linarith
  have hsy : ε * d * (ℓ : ℝ) / 16 ≤ (s : ℝ) := by
    have h1 : y < (s : ℝ) + 1 := Nat.lt_floor_add_one y
    have h2 : y / 2 ≤ (s : ℝ) := by linarith
    have h3 : y / 2 = ε * d * (ℓ : ℝ) / 16 := by
      dsimp [y]
      ring
    linarith
  have hs_pos : 0 < s := by
    have hℓ_real : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    have hmul : (2 : ℝ) * 2 ≤ (ε * d / 4) * (ℓ : ℝ) := by gcongr
    have h1 : (1 : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast h1
  obtain ⟨A, W, hApair, hAprop⟩ :=
    exists_disjoint_connected_family G hε0 hε1 hd4 hy_d hmax hcheeg hℓ1 hℓN hM_le hs_le
  have hWdeg : ∀ v : V, ((Finset.univ.filter fun i ↦ v ∈ W i).card : ℝ) ≤ d := fun v ↦
    (by exact_mod_cast card_filter_mem_le_maxDegree G A W hApair (fun i ↦ (hAprop i).2.2.2.1) v :
      ((Finset.univ.filter fun i ↦ v ∈ W i).card : ℝ) ≤ (G.maxDegree : ℝ)).trans hmax
  let Λ : ℕ := Nat.floor (3 * p * d)
  let m₀ : ℕ := Nat.floor (p * (M : ℝ) / 3)
  have hΛ_le : (Λ : ℝ) ≤ 3 * p * d := Nat.floor_le (by positivity)
  have hΛ_ge : 35 * p * d / 12 ≤ (Λ : ℝ) := by
    have h1 : 3 * p * d < (Λ : ℝ) + 1 := Nat.lt_floor_add_one (3 * p * d)
    linarith
  have hm₀_le : (m₀ : ℝ) ≤ p * (M : ℝ) / 3 := Nat.floor_le (by positivity)
  have hm₀_ge : 7 * p * (M : ℝ) / 24 ≤ (m₀ : ℝ) := by
    have h1 : p * (M : ℝ) / 3 < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one (p * (M : ℝ) / 3)
    linarith
  obtain ⟨I, R, hIcard, hIR, hIdeg⟩ :=
    exists_trimmed_subfamily hp_pos hp1 hd_pos hs_pos hm₀_le hΛ_ge W
      (fun i ↦ (hAprop i).2.2.2.2) hWdeg m₀ le_rfl
  let X₀ : Finset V := I.biUnion A
  let B : Finset (Fin M) := I.filter fun i ↦ (s : ℝ) / 8 < ((R i ∩ X₀).card : ℝ)
  have hB_le : (B.card : ℝ) ≤ p * (M : ℝ) / 50 := by
    have hB_sum : (B.card : ℝ) * ((s : ℝ) / 8) ≤ ∑ i ∈ I, ((R i ∩ X₀).card : ℝ) := by
      calc
        (B.card : ℝ) * ((s : ℝ) / 8) = ∑ _i ∈ B, ((s : ℝ) / 8) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ B, ((R i ∩ X₀).card : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.le
        _ ≤ ∑ i ∈ I, ((R i ∩ X₀).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I)
            fun _ _ _ ↦ Nat.cast_nonneg _
    have hcount_X₀ : ∑ i ∈ I, (R i ∩ X₀).card = ∑ v ∈ X₀, (I.filter fun i ↦ v ∈ R i).card :=
      double_count_filter_card I R X₀
    have hX₀_card : (X₀.card : ℝ) ≤ (m₀ : ℝ) * (ℓ : ℝ) := by
      have h1 : X₀.card ≤ m₀ * ℓ := by
        calc
          X₀.card ≤ ∑ i ∈ I, (A i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ I, ℓ := Finset.sum_le_sum fun i _ ↦ (hAprop i).2.2.1
          _ = m₀ * ℓ := by rw [Finset.sum_const, hIcard, smul_eq_mul]
      exact_mod_cast h1
    have hsum_X₀ : ∑ i ∈ I, ((R i ∩ X₀).card : ℝ) ≤ p ^ 2 * d * (M : ℝ) * (ℓ : ℝ) := by
      have hcast : ∑ i ∈ I, ((R i ∩ X₀).card : ℝ) =
          ∑ v ∈ X₀, ((I.filter fun i ↦ v ∈ R i).card : ℝ) := by
        exact_mod_cast hcount_X₀
      rw [hcast]
      calc
        ∑ v ∈ X₀, ((I.filter fun i ↦ v ∈ R i).card : ℝ)
            ≤ ∑ _v ∈ X₀, (Λ : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hIdeg v
        _ = (X₀.card : ℝ) * (Λ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m₀ : ℝ) * (ℓ : ℝ)) * (3 * p * d) := by gcongr
        _ ≤ ((p * (M : ℝ) / 3) * (ℓ : ℝ)) * (3 * p * d) := by gcongr
        _ = p ^ 2 * d * (M : ℝ) * (ℓ : ℝ) := by ring
    have hs8_pos : (0 : ℝ) < (s : ℝ) / 8 := by positivity
    have hmul_s : (B.card : ℝ) * ((s : ℝ) / 8) ≤ (p * (M : ℝ) / 50) * ((s : ℝ) / 8) := by
      have h1 : p ^ 2 * d * (M : ℝ) * (ℓ : ℝ) ≤ p * (ε / 6400) * d * (M : ℝ) * (ℓ : ℝ) := by
        have h1' : p * p * (d * (M : ℝ) * (ℓ : ℝ)) ≤
            p * (ε / 6400) * (d * (M : ℝ) * (ℓ : ℝ)) := by
          gcongr
        linarith
      have h2 : p * (ε / 6400) * d * (M : ℝ) * (ℓ : ℝ) =
          (p * (M : ℝ) / 50) * (ε * d * (ℓ : ℝ) / 128) := by
        ring
      have h3 : (p * (M : ℝ) / 50) * (ε * d * (ℓ : ℝ) / 128) ≤
          (p * (M : ℝ) / 50) * ((s : ℝ) / 8) := by
        have h3' : ε * d * (ℓ : ℝ) / 128 ≤ (s : ℝ) / 8 := by linarith
        gcongr
      linarith
    exact le_of_mul_le_mul_right hmul_s hs8_pos
  let m : ℕ := Nat.floor (p * (M : ℝ) / 4)
  have hm_le : (m : ℝ) ≤ p * (M : ℝ) / 4 := Nat.floor_le (by positivity)
  have hm_ge : p * (M : ℝ) / 8 ≤ (m : ℝ) := by
    have h1 : p * (M : ℝ) / 4 < (m : ℝ) + 1 := Nat.lt_floor_add_one (p * (M : ℝ) / 4)
    linarith
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h1
  have hm_IB : m ≤ (I \ B).card := by
    have hB_sub : B ⊆ I := Finset.filter_subset _ I
    have hIB_eq : (I \ B).card + B.card = m₀ := by
      rw [← hIcard]
      exact Finset.card_sdiff_add_card_eq_card hB_sub
    have hIB_real : ((I \ B).card : ℝ) = (m₀ : ℝ) - (B.card : ℝ) := by
      have hcast : ((I \ B).card : ℝ) + (B.card : ℝ) = (m₀ : ℝ) := by exact_mod_cast hIB_eq
      linarith
    have h1 : (m : ℝ) ≤ ((I \ B).card : ℝ) := by linarith
    exact_mod_cast h1
  obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hm_IB
  let e : Fin m ≃ I' := (Fintype.equivFinOfCardEq (by simp [hI'card])).symm
  let idx : Fin m → Fin M := fun i ↦ (e i).1
  have hidx_inj : Function.Injective idx := fun i j h ↦ e.injective (Subtype.ext h)
  have hidx_mem : ∀ i, idx i ∈ I \ B := fun i ↦ hI'sub (e i).2
  let A' : Fin m → Finset V := fun i ↦ A (idx i)
  let Q : Fin m → Finset V := fun i ↦ R (idx i) \ X₀
  refine ⟨m, hm1, A', Q, fun i j hij ↦ hApair (hidx_inj.ne hij),
    fun i ↦ ⟨(hAprop (idx i)).1, (hAprop (idx i)).2.1⟩, ?_⟩
  dsimp only
  let X : Finset V := Finset.univ.biUnion A'
  have hm_lower : ξ * (n : ℝ) / (ℓ : ℝ) ≤ (m : ℝ) := by
    calc
      ξ * (n : ℝ) / (ℓ : ℝ) = p * (ε ^ 2 * (n : ℝ) / (64 * (ℓ : ℝ))) / 8 := by
        dsimp [ξ]
        ring
      _ ≤ p * (M : ℝ) / 8 := by gcongr
      _ ≤ (m : ℝ) := hm_ge
  have hm_upper : (m : ℝ) ≤ 4 * ξ * (n : ℝ) / (ℓ : ℝ) := by
    calc
      (m : ℝ) ≤ p * (M : ℝ) / 4 := hm_le
      _ ≤ p * (ε ^ 2 * (n : ℝ) / (32 * (ℓ : ℝ))) / 4 := by gcongr
      _ = 4 * ξ * (n : ℝ) / (ℓ : ℝ) := by
        dsimp [ξ]
        ring
  have hX_upper : (X.card : ℝ) ≤ ε * ζ * (n : ℝ) / 32 := by
    have hX_nat : X.card ≤ m * ℓ := by
      calc
        X.card ≤ ∑ i : Fin m, (A' i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin m, ℓ := Finset.sum_le_sum fun i _ ↦ (hAprop (idx i)).2.2.1
        _ = m * ℓ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc
      (X.card : ℝ) ≤ (m : ℝ) * (ℓ : ℝ) := by exact_mod_cast hX_nat
      _ ≤ (p * (M : ℝ) / 4) * (ℓ : ℝ) := by gcongr
      _ ≤ (p * (ε ^ 2 * (n : ℝ) / (32 * (ℓ : ℝ))) / 4) * (ℓ : ℝ) := by gcongr
      _ = (p * ε) * ε * (n : ℝ) / 128 := by
        have hℓne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
        field_simp [hℓne]
        ring
      _ ≤ (4 * ζ) * ε * (n : ℝ) / 128 := by
        have hpε : p * ε ≤ 4 * ζ := (le_div_iff₀ hε0).mp hp3
        gcongr
      _ = ε * ζ * (n : ℝ) / 32 := by ring
  have hQ_3s : ∀ i : Fin m, 3 * (s : ℝ) / 4 ≤ ((Q i).card : ℝ) := by
    intro i
    obtain ⟨hiI, hiB⟩ := Finset.mem_sdiff.mp (hidx_mem i)
    have hR_gt : 7 * (s : ℝ) / 8 < ((R (idx i)).card : ℝ) := (hIR (idx i) hiI).2
    have hRX_le : ((R (idx i) ∩ X₀).card : ℝ) ≤ (s : ℝ) / 8 := by
      by_contra! hgt
      exact hiB (Finset.mem_filter.mpr ⟨hiI, hgt⟩)
    have hQ_eq : (Q i).card + (R (idx i) ∩ X₀).card = (R (idx i)).card :=
      Finset.card_sdiff_add_card_inter (R (idx i)) X₀
    have hQ_real : ((Q i).card : ℝ) = ((R (idx i)).card : ℝ) - ((R (idx i) ∩ X₀).card : ℝ) := by
      have hcast : ((Q i).card : ℝ) + ((R (idx i) ∩ X₀).card : ℝ) = ((R (idx i)).card : ℝ) := by
        exact_mod_cast hQ_eq
      linarith
    linarith
  have hQ_prop : ∀ i : Fin m, (A' i).card ≤ ℓ ∧ Q i ⊆ G.vertexBoundaryFinset (A' i) \ X ∧
      c * d * (ℓ : ℝ) ≤ ((Q i).card : ℝ) := by
    intro i
    obtain ⟨hiI, _⟩ := Finset.mem_sdiff.mp (hidx_mem i)
    refine ⟨(hAprop (idx i)).2.2.1, ?_, ?_⟩
    · have hXX₀ : X ⊆ X₀ := Finset.biUnion_subset.mpr fun j _ ↦
        Finset.subset_biUnion_of_mem A (Finset.mem_sdiff.mp (hidx_mem j)).1
      have hRW : R (idx i) ⊆ G.vertexBoundaryFinset (A' i) :=
        (hIR (idx i) hiI).1.trans (hAprop (idx i)).2.2.2.1
      exact Finset.sdiff_subset_sdiff hRW hXX₀
    · have h3s := hQ_3s i
      dsimp [c]
      linarith
  refine ⟨hm_lower, hm_upper, hX_upper, hQ_prop, fun Z hZ ↦ ?_⟩
  let B_Z : Finset (Fin m) := Finset.univ.filter fun i ↦ ((Q i \ Z).card : ℝ) < c * d * (ℓ : ℝ)
  have hBZ_sum : (B_Z.card : ℝ) * ((s : ℝ) / 4) ≤ ∑ i ∈ B_Z, ((Q i ∩ Z).card : ℝ) := by
    have hterm : ∀ i ∈ B_Z, (s : ℝ) / 4 ≤ ((Q i ∩ Z).card : ℝ) := fun i hi ↦ by
      have hQZ_lt : ((Q i \ Z).card : ℝ) < c * d * (ℓ : ℝ) := (Finset.mem_filter.mp hi).2
      have hQZ_s : ((Q i \ Z).card : ℝ) < (s : ℝ) / 2 := by
        dsimp [c] at hQZ_lt
        linarith
      have h3s := hQ_3s i
      have hQ_eq : (Q i \ Z).card + (Q i ∩ Z).card = (Q i).card :=
        Finset.card_sdiff_add_card_inter (Q i) Z
      have hQ_real : ((Q i \ Z).card : ℝ) + ((Q i ∩ Z).card : ℝ) = ((Q i).card : ℝ) := by
        exact_mod_cast hQ_eq
      linarith
    calc
      (B_Z.card : ℝ) * ((s : ℝ) / 4) = ∑ _i ∈ B_Z, ((s : ℝ) / 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ B_Z, ((Q i ∩ Z).card : ℝ) := Finset.sum_le_sum hterm
  have hsum_Z : ∑ i ∈ B_Z, ((Q i ∩ Z).card : ℝ) ≤ 3 * p * d * ζ * (n : ℝ) := by
    have hcount_Z : ∑ i ∈ B_Z, (Q i ∩ Z).card = ∑ v ∈ Z, (B_Z.filter fun i ↦ v ∈ Q i).card :=
      double_count_filter_card B_Z Q Z
    have hv_deg : ∀ v : V, (B_Z.filter fun i ↦ v ∈ Q i).card ≤ Λ := fun v ↦ by
      refine (Finset.card_le_card_of_injOn idx (fun i hi ↦ ?_)
        (fun i _ j _ h ↦ hidx_inj h)).trans (hIdeg v)
      obtain ⟨_, hvQ⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp (hidx_mem i)).1, (Finset.mem_sdiff.mp hvQ).1⟩
    have hcast : ∑ i ∈ B_Z, ((Q i ∩ Z).card : ℝ) =
        ∑ v ∈ Z, ((B_Z.filter fun i ↦ v ∈ Q i).card : ℝ) := by
      exact_mod_cast hcount_Z
    rw [hcast]
    calc
      ∑ v ∈ Z, ((B_Z.filter fun i ↦ v ∈ Q i).card : ℝ)
          ≤ ∑ _v ∈ Z, (Λ : ℝ) := Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hv_deg v
      _ = (Z.card : ℝ) * (Λ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ζ * (n : ℝ)) * (3 * p * d) := by gcongr
      _ = 3 * p * d * ζ * (n : ℝ) := by ring
  have hs4_pos : (0 : ℝ) < (s : ℝ) / 4 := by positivity
  have hmul_lt : 16 * (B_Z.card : ℝ) * ((s : ℝ) / 4) < (m : ℝ) * ((s : ℝ) / 4) := by
    have hleft : 16 * (B_Z.card : ℝ) * ((s : ℝ) / 4) ≤
        (3 / 262144) * (p * ε ^ 3 * d * (n : ℝ)) := by
      have h1 : 16 * (B_Z.card : ℝ) * ((s : ℝ) / 4) ≤ 16 * (3 * p * d * ζ * (n : ℝ)) := by
        linarith
      have h2 : 16 * (3 * p * d * ζ * (n : ℝ)) = (3 / 262144) * (p * ε ^ 3 * d * (n : ℝ)) := by
        dsimp [ζ]
        ring
      linarith
    have hright : (1 / 32768) * (p * ε ^ 3 * d * (n : ℝ)) ≤ (m : ℝ) * ((s : ℝ) / 4) := by
      have hm_p : p * ε ^ 2 * (n : ℝ) / (512 * (ℓ : ℝ)) ≤ (m : ℝ) := by
        have h1 : ξ * (n : ℝ) / (ℓ : ℝ) = p * ε ^ 2 * (n : ℝ) / (512 * (ℓ : ℝ)) := by
          dsimp [ξ]
          ring
        linarith
      have hs_p : ε * d * (ℓ : ℝ) / 64 ≤ (s : ℝ) / 4 := by linarith
      have hprod : (p * ε ^ 2 * (n : ℝ) / (512 * (ℓ : ℝ))) * (ε * d * (ℓ : ℝ) / 64) ≤
          (m : ℝ) * ((s : ℝ) / 4) := by
        gcongr
      have heq : (p * ε ^ 2 * (n : ℝ) / (512 * (ℓ : ℝ))) * (ε * d * (ℓ : ℝ) / 64) =
          (1 / 32768) * (p * ε ^ 3 * d * (n : ℝ)) := by
        have hℓne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
        field_simp [hℓne]
        ring
      linarith
    have hpos_prod : 0 < p * ε ^ 3 * d * (n : ℝ) := by positivity
    linarith
  have h16_lt : 16 * (B_Z.card : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right hmul_lt hs4_pos.le
  linarith

end Papers.arxiv_2609_15414
