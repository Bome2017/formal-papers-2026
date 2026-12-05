module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.Defs

import Papers.arxiv_2610_21036.CompleteGraphEqualMatch
import Mathlib.Tactic.FinCases

/-!
# Construction III (Three Equal Even Leaf Sets) for `arXiv:2610.21036`

Formalizes Construction III (`\label{c-equal-leaves}`, Section 3.3) of Jiangxu Kong,
"Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`), under standard Lean
axioms: for every even integer `k ≥ 2`, `K_{3k+4}` admits a rich-neighbor `(6k + 5)`-edge
coloring realizing the three-star complementary palettes of `\label{c-three-palettes}`, and hence
`rn(K_{3k+4}) ≤ 6k + 5`.
-/

public section

namespace Papers.arxiv_2610_21036

open Set
open SimpleGraph (completeGraph)

section EqualLeaves

private def equalPal (h : ℕ) (q : Fin 3) : Finset (EqualColor h) :=
  (Finset.univ.image (EqualColor.p q)) ∪
    (Finset.univ.image (EqualColor.p (q + 2))) ∪
    (Finset.univ.image (EqualColor.s q))

private lemma mem_equalPal {h : ℕ} {q : Fin 3} {γ : EqualColor h} :
    γ ∈ equalPal h q ↔
      (∃ t, γ = .p q t) ∨ (∃ t, γ = .p (q + 2) t) ∨ (∃ t, γ = .s q t) := by
  simp only [equalPal, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, eq_comm,
    or_assoc]

private lemma card_equalPal (h : ℕ) (q : Fin 3) : (equalPal h q).card = 6 * h + 2 := by
  have hq2 : q ≠ q + 2 := by fin_cases q <;> decide
  have hd12 : Disjoint (Finset.univ.image (EqualColor.p (h := h) q))
      (Finset.univ.image (EqualColor.p (q + 2))) := Finset.disjoint_left.mpr fun γ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
    exact hq2 (EqualColor.p.inj heq).1.symm
  have hd12s : Disjoint
      (Finset.univ.image (EqualColor.p (h := h) q) ∪
        Finset.univ.image (EqualColor.p (q + 2)))
      (Finset.univ.image (EqualColor.s q)) := Finset.disjoint_left.mpr fun γ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1
    rcases h1 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  rw [equalPal, Finset.card_union_of_disjoint hd12s, Finset.card_union_of_disjoint hd12,
    Finset.card_image_of_injective _ (fun _ _ h' ↦ (EqualColor.p.inj h').2),
    Finset.card_image_of_injective _ (fun _ _ h' ↦ (EqualColor.p.inj h').2),
    Finset.card_image_of_injective _ (fun _ _ h' ↦ (EqualColor.s.inj h').2)]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

private lemma exists_equalLeaves_equalVert {h : ℕ} (hh : 1 ≤ h) :
    ∃ φ : (completeGraph (EqualVert h)).EdgeLabeling (EqualColor h),
      (completeGraph (EqualVert h)).IsRichNeighborEdgeColoring φ ∧
      (∀ i : Fin (2 * h), ∀ ha : EqualVert.ctr 0 ≠ EqualVert.leaf 0 i,
        (completeGraph (EqualVert h)).IsRichEdge φ ⟨s(.ctr 0, .leaf 0 i), ha⟩) ∧
      (∀ i : Fin (2 * h), ∀ hb : EqualVert.ctr 1 ≠ EqualVert.leaf 1 i,
        (completeGraph (EqualVert h)).IsRichEdge φ ⟨s(.ctr 1, .leaf 1 i), hb⟩) ∧
      (∀ i : Fin (2 * h), ∀ hc : EqualVert.ctr 2 ≠ EqualVert.leaf 2 i,
        (completeGraph (EqualVert h)).IsRichEdge φ ⟨s(.ctr 2, .leaf 2 i), hc⟩) := by
  have ctx := mkEqualCtx h hh
  let φ := coloringOfPartition (equalM ctx) (equalM_disj ctx) (equalM_cov ctx)
  have hφ_prop : (completeGraph (EqualVert h)).IsProperEdgeColoring φ :=
    coloringOfPartition_isProper (equalM ctx) (equalM_match ctx) (equalM_disj ctx) (equalM_cov ctx)
  have hmiss : ∀ q : Fin 3, ∀ γ ∈ equalPal h q, γ ∉ φ.incidentColorSet (.ctr q) := by
    intro q γ hγ hinc
    obtain ⟨w, hadj⟩ :=
      (coloringOfPartition_mem_incidentColorSet_iff
        (equalM ctx) (equalM_disj ctx) (equalM_cov ctx) (.ctr q) γ).mp hinc
    rcases mem_equalPal.mp hγ with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact equalM_p_not_adj_ctr ctx (Or.inl rfl) t w hadj
    · exact equalM_p_not_adj_ctr ctx (Or.inr rfl) t w hadj
    · exact equalM_s_not_adj_ctr_self ctx q t w hadj
  have hhit : ∀ q : Fin 3, ∀ i : Fin (2 * h), ∀ γ ∈ equalPal h q,
      γ ∈ φ.incidentColorSet (.leaf q i) := by
    intro q i γ hγ
    rw [coloringOfPartition_mem_incidentColorSet_iff
      (equalM ctx) (equalM_disj ctx) (equalM_cov ctx)]
    rcases mem_equalPal.mp hγ with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact equalM_p_exists_adj_leaf_left ctx q t i
    · have hq : (q + 2) + 1 = q := by fin_cases q <;> rfl
      have h' := equalM_p_exists_adj_leaf_right ctx (q + 2) t i
      rwa [hq] at h'
    · exact equalM_s_exists_adj_leaf ctx q t i
  have hC : Fintype.card (EqualColor h) = 2 * Fintype.card (EqualVert h) - 3 := by
    rw [card_equalColor, card_equalVert]; omega
  have hV : 2 ≤ Fintype.card (EqualVert h) := by rw [card_equalVert]; omega
  have hpal_diff : ∀ q : Fin 3, ∀ i : Fin (2 * h),
      ∀ hq : EqualVert.ctr q ≠ EqualVert.leaf q i,
      φ.incidentColorSet (.leaf q i) \ {φ.get (.ctr q) (.leaf q i) hq} =
        Set.univ \ φ.incidentColorSet (.ctr q) := fun q i hq ↦
    palette_diff_eq_of_card hφ_prop hq (equalPal h q) hC hV
      (by rw [card_equalPal, card_equalVert]; omega) (hmiss q) (hhit q i)
  have hdisj_ctr : ∀ q : Fin 3,
      Disjoint ({EqualVert.ctr 0, .ctr 1, .ctr 2, .x} : Finset (EqualVert h))
        (leafFinset h q) := by
    intro q
    rw [Finset.disjoint_left]
    intro v hv hL
    obtain ⟨i, rfl⟩ := mem_leafFinset.mp hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h' | h' | h' | h' <;> cases h'
  have hcov : ({EqualVert.ctr 0, .ctr 1, .ctr 2, .x} : Finset (EqualVert h)) ∪
      leafFinset h 0 ∪ leafFinset h 1 ∪ leafFinset h 2 = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_leafFinset,
      Finset.mem_univ, iff_true]
    cases p with
    | ctr q =>
      fin_cases q
      · exact Or.inl <| Or.inl <| Or.inl <| Or.inl rfl
      · exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inl rfl)
      · exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inl rfl))
    | x => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inr rfl))
    | leaf q i =>
      fin_cases q
      · exact Or.inl <| Or.inl <| Or.inr ⟨i, rfl⟩
      · exact Or.inl <| Or.inr ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  obtain ⟨hrA, hrB, hrC, hrich⟩ := @isRichNeighbor_threeStars_of_palettes
    (EqualVert h) (EqualColor h) inferInstance inferInstance
    (.ctr 0) (.ctr 1) (.ctr 2) .x (leafFinset h 0) (leafFinset h 1) (leafFinset h 2)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (hdisj_ctr 0) (hdisj_ctr 1) (hdisj_ctr 2)
    (disjoint_leafFinset (by decide)) (disjoint_leafFinset (by decide))
    (disjoint_leafFinset (by decide)) hcov
    (by rw [card_leafFinset]; omega) (by rw [card_leafFinset]; omega)
    (by rw [card_leafFinset]; omega) φ hφ_prop
    (fun t ht ha ↦ by obtain ⟨i, rfl⟩ := mem_leafFinset.mp ht; exact hpal_diff 0 i ha)
    (fun t ht hb ↦ by obtain ⟨i, rfl⟩ := mem_leafFinset.mp ht; exact hpal_diff 1 i hb)
    (fun t ht hc ↦ by obtain ⟨i, rfl⟩ := mem_leafFinset.mp ht; exact hpal_diff 2 i hc)
  exact ⟨φ, hrich,
    fun i ha ↦ hrA _ (mem_leafFinset.mpr ⟨i, rfl⟩) ha,
    fun i hb ↦ hrB _ (mem_leafFinset.mpr ⟨i, rfl⟩) hb,
    fun i hc ↦ hrC _ (mem_leafFinset.mpr ⟨i, rfl⟩) hc⟩

/-- **Construction III (`\label{c-equal-leaves}`, `c-three-palettes`)**: for every even integer
`k ≥ 2`, `K_{3k+4}` admits a rich-neighbor `(6k + 5)`-edge coloring together with a vertex
partition `{a}, {b}, {c}, {x}, A, B, C_set` (`|A| = |B| = |C_set| = k`) such that every edge in
`E(a, A) ∪ E(b, B) ∪ E(c, C_set)` is rich. -/
theorem exists_richNeighbor_threeStars_equalLeaves {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    ∃ (a b c x : Fin (3 * k + 4)) (A B C_set : Finset (Fin (3 * k + 4)))
      (φ : (completeGraph (Fin (3 * k + 4))).EdgeLabeling (Fin (6 * k + 5))),
      a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x ∧
      Disjoint ({a, b, c, x} : Finset (Fin (3 * k + 4))) A ∧
      Disjoint ({a, b, c, x} : Finset (Fin (3 * k + 4))) B ∧
      Disjoint ({a, b, c, x} : Finset (Fin (3 * k + 4))) C_set ∧
      Disjoint A B ∧ Disjoint A C_set ∧ Disjoint B C_set ∧
      ({a, b, c, x} : Finset (Fin (3 * k + 4))) ∪ A ∪ B ∪ C_set = Finset.univ ∧
      A.card = k ∧ B.card = k ∧ C_set.card = k ∧
      (completeGraph (Fin (3 * k + 4))).IsRichNeighborEdgeColoring φ ∧
      (∀ t ∈ A, ∀ ha : a ≠ t,
        (completeGraph (Fin (3 * k + 4))).IsRichEdge φ ⟨s(a, t), ha⟩) ∧
      (∀ t ∈ B, ∀ hb : b ≠ t,
        (completeGraph (Fin (3 * k + 4))).IsRichEdge φ ⟨s(b, t), hb⟩) ∧
      (∀ t ∈ C_set, ∀ hc : c ≠ t,
        (completeGraph (Fin (3 * k + 4))).IsRichEdge φ ⟨s(c, t), hc⟩) := by
  obtain ⟨h, rfl⟩ := heven
  have hh : 1 ≤ h := by omega
  obtain ⟨φ₀, hφ₀, hrichA, hrichB, hrichC⟩ := exists_equalLeaves_equalVert hh
  have hcardV : Fintype.card (Fin (3 * (h + h) + 4)) = Fintype.card (EqualVert h) := by
    rw [Fintype.card_fin, card_equalVert]; omega
  have hcardC : Fintype.card (EqualColor h) = 6 * (h + h) + 5 := by
    rw [card_equalColor]; omega
  let eV : completeGraph (Fin (3 * (h + h) + 4)) ≃g completeGraph (EqualVert h) :=
    SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq hcardV)
  let eC : EqualColor h ≃ Fin (6 * (h + h) + 5) := Fintype.equivFinOfCardEq hcardC
  let φ : (completeGraph (Fin (3 * (h + h) + 4))).EdgeLabeling (Fin (6 * (h + h) + 5)) :=
    (φ₀.compRight eC).pullback eV.toHom
  let a := eV.symm (.ctr 0)
  let b := eV.symm (.ctr 1)
  let c := eV.symm (.ctr 2)
  let x := eV.symm .x
  let A : Finset (Fin (3 * (h + h) + 4)) :=
    Finset.univ.image fun i : Fin (2 * h) ↦ eV.symm (.leaf 0 i)
  let B : Finset (Fin (3 * (h + h) + 4)) :=
    Finset.univ.image fun i : Fin (2 * h) ↦ eV.symm (.leaf 1 i)
  let C_set : Finset (Fin (3 * (h + h) + 4)) :=
    Finset.univ.image fun i : Fin (2 * h) ↦ eV.symm (.leaf 2 i)
  have hdisj4A : Disjoint ({a, b, c, x} : Finset _) A := Finset.disjoint_left.mpr fun v hv hvA ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hvA
    simp only [Finset.mem_insert, Finset.mem_singleton, a, b, c, x] at hv
    rcases hv with h' | h' | h' | h' <;> cases eV.symm.injective h'
  have hdisj4B : Disjoint ({a, b, c, x} : Finset _) B := Finset.disjoint_left.mpr fun v hv hvB ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hvB
    simp only [Finset.mem_insert, Finset.mem_singleton, a, b, c, x] at hv
    rcases hv with h' | h' | h' | h' <;> cases eV.symm.injective h'
  have hdisj4C : Disjoint ({a, b, c, x} : Finset _) C_set :=
    Finset.disjoint_left.mpr fun v hv hvC ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hvC
      simp only [Finset.mem_insert, Finset.mem_singleton, a, b, c, x] at hv
      rcases hv with h' | h' | h' | h' <;> cases eV.symm.injective h'
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun _ hA hB ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hB
    exact absurd (eV.symm.injective h') (by simp)
  have hAC : Disjoint A C_set := Finset.disjoint_left.mpr fun _ hA hC ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hC
    exact absurd (eV.symm.injective h') (by simp)
  have hBC : Disjoint B C_set := Finset.disjoint_left.mpr fun _ hB hC ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hC
    exact absurd (eV.symm.injective h') (by simp)
  have huniv : ({a, b, c, x} : Finset _) ∪ A ∪ B ∪ C_set = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      iff_true]
    obtain ⟨y, rfl⟩ : ∃ y : EqualVert h, eV.symm y = v := ⟨eV v, by simp⟩
    cases y with
    | ctr q =>
      fin_cases q
      · exact Or.inl <| Or.inl <| Or.inl <| Or.inl rfl
      · exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inl rfl)
      · exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inl rfl))
    | x => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inr rfl))
    | leaf q i =>
      fin_cases q
      · exact Or.inl <| Or.inl <| Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact Or.inl <| Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hAcard : A.card = h + h := by
    rw [Finset.card_image_of_injective _ fun _ _ h' ↦
        (EqualVert.leaf.inj (eV.symm.injective h')).2,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hBcard : B.card = h + h := by
    rw [Finset.card_image_of_injective _ fun _ _ h' ↦
        (EqualVert.leaf.inj (eV.symm.injective h')).2,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hCcard : C_set.card = h + h := by
    rw [Finset.card_image_of_injective _ fun _ _ h' ↦
        (EqualVert.leaf.inj (eV.symm.injective h')).2,
      Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨a, b, c, x, A, B, C_set, φ,
    (fun h' ↦ absurd (eV.symm.injective h') (by simp)),
    (fun h' ↦ absurd (eV.symm.injective h') (by simp)),
    (fun h' ↦ absurd (eV.symm.injective h') (by simp)),
    (fun h' ↦ absurd (eV.symm.injective h') (by simp)),
    (fun h' ↦ absurd (eV.symm.injective h') (by simp)),
    (fun h' ↦ absurd (eV.symm.injective h') (by simp)),
    hdisj4A, hdisj4B, hdisj4C, hAB, hAC, hBC, huniv, hAcard, hBcard, hCcard, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Iso.isRichNeighborEdgeColoring_iff]
    exact hφ₀.comp_of_injective eC.injective
  · intro t ht ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    have hne : EqualVert.ctr 0 ≠ EqualVert.leaf 0 i := by simp
    have he : eV.lineGraph ⟨s(a, eV.symm (.leaf 0 i)), ha⟩ = ⟨s(.ctr 0, .leaf 0 i), hne⟩ :=
      Subtype.ext (by
        simp [SimpleGraph.Iso.lineGraph, SimpleGraph.Copy.lineGraph,
          SimpleGraph.Copy.toLineGraphEmbedding, a])
    exact (SimpleGraph.Iso.isRichEdge_iff eV _ _).mpr
      (he ▸ (hrichA i hne).comp_of_injective eC.injective)
  · intro t ht hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    have hne : EqualVert.ctr 1 ≠ EqualVert.leaf 1 i := by simp
    have he : eV.lineGraph ⟨s(b, eV.symm (.leaf 1 i)), hb⟩ = ⟨s(.ctr 1, .leaf 1 i), hne⟩ :=
      Subtype.ext (by
        simp [SimpleGraph.Iso.lineGraph, SimpleGraph.Copy.lineGraph,
          SimpleGraph.Copy.toLineGraphEmbedding, b])
    exact (SimpleGraph.Iso.isRichEdge_iff eV _ _).mpr
      (he ▸ (hrichB i hne).comp_of_injective eC.injective)
  · intro t ht hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    have hne : EqualVert.ctr 2 ≠ EqualVert.leaf 2 i := by simp
    have he : eV.lineGraph ⟨s(c, eV.symm (.leaf 2 i)), hc⟩ = ⟨s(.ctr 2, .leaf 2 i), hne⟩ :=
      Subtype.ext (by
        simp [SimpleGraph.Iso.lineGraph, SimpleGraph.Copy.lineGraph,
          SimpleGraph.Copy.toLineGraphEmbedding, c])
    exact (SimpleGraph.Iso.isRichEdge_iff eV _ _).mpr
      (he ▸ (hrichC i hne).comp_of_injective eC.injective)

/-- **Lemma `c-equal-leaves`** (`\label{c-equal-leaves}`): for every even integer `k ≥ 2`,
`rn(K_{3k+4}) ≤ 6k + 5`. -/
theorem richNeighborChromaticIndex_completeGraph_equalLeaves {k : ℕ} (hk : 2 ≤ k)
    (heven : Even k) :
    (completeGraph (Fin (3 * k + 4))).richNeighborChromaticIndex ≤ ((6 * k + 5 : ℕ) : ℕ∞) := by
  rcases exists_richNeighbor_threeStars_equalLeaves hk heven with
    ⟨_, _, _, _, _, _, _, φ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hφ, -⟩
  exact SimpleGraph.richNeighborChromaticIndex_le_of_exists ⟨φ, hφ⟩

end EqualLeaves

end Papers.arxiv_2610_21036
