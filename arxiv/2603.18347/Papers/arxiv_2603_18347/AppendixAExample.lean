module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanne Clelland, Kristopher Tapp, "Bonsai:
   A class of effective methods for independent sampling of graph partitions", arXiv:2603.18347,
   https://arxiv.org/abs/2603.18347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18347.SplittingOrder

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A Four-District Worked Example

This module formalizes the worked four-district example at the end of Appendix A (lines 741–770)
of Clelland and Tapp (`arXiv:2603.18347`):

1. `fourDistrictChain`: the splitting order
   `{D₁, D₂, D₃, D₄} → {{D₁, D₂, D₃}, {D₄}} → {{D₁, D₂}, {D₃}, {D₄}} → {{D₁}, {D₂}, {D₃}, {D₄}}`.
2. `appendixA_fourDistrict_stepProbs`: validity of `fourDistrictChain` and the exact telescoping
   product `P₁ * P₂ * P₃` matching lines 750–762.
3. `appendixA_fourDistrict_edgeFactorization`: the inter-district edge-count factorization
   `C({1,2,3}|{4}) * C({1,2}|{3}) * C({1}|{2}) = (e₁₄ + e₂₄ + e₃₄)(e₁₃ + e₂₃)e₁₂` (lines 765–769).

## Main definitions

* `Papers.arxiv_2603_18347.fourDistrictChain`

## Main results

* `Papers.arxiv_2603_18347.appendixA_fourDistrict_stepProbs`
* `Papers.arxiv_2603_18347.appendixA_fourDistrict_edgeFactorization`
-/

public section

namespace Papers.arxiv_2603_18347

section FourDistrictExample

variable {V : Type*}

/-- The specific 4-district chain splitting order of Appendix A (lines 743–746):
`{D₁, D₂, D₃, D₄} → {{D₁, D₂, D₃}, {D₄}} → {{D₁, D₂}, {D₃}, {D₄}} → {{D₁}, {D₂}, {D₃}, {D₄}}`. -/
def fourDistrictChain [DecidableEq V] (D₁ D₂ D₃ D₄ : Finset V) :
    Finset (Finset (Finset V)) :=
  {{D₁, D₂, D₃, D₄}, {D₁, D₂, D₃}, {D₁, D₂}, {D₁}, {D₂}, {D₃}, {D₄}}

private lemma splitQuotientCount_eq_of_image_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset (Finset (Finset V))) (Q : Finset (Finset V))
    (himg : (A.image fun C ↦ C.biUnion id) = Q)
    (hdisjQ : (Q : Set (Finset V)).PairwiseDisjoint id) :
    splitQuotientCount G A = quotientSpanningTreeCount G Q hdisjQ := by
  have hdisjA : ((A.image fun C ↦ C.biUnion id : Finset (Finset V)) :
      Set (Finset V)).PairwiseDisjoint id := by
    rw [himg]; exact hdisjQ
  rw [splitQuotientCount_eq G A hdisjA]
  cases himg
  rfl

/-- **Appendix A Example (lines 741–762)**: for any 4-district exact plan `P = {D₁, D₂, D₃, D₄}`
where `{D₁, D₂, D₃}` and `{D₁, D₂}` induce connected subgraphs, `fourDistrictChain D₁ D₂ D₃ D₄`
is a valid splitting order whose step-probability product `P₁ * P₂ * P₃` equals the single-order
term `(∏ ST(Dᵢ) / ST_+(G)) * C({1,2,3}|{4}) C({1,2}|{3}) C({1}|{2}) * Ω({1,2,3}) Ω({1,2})`. -/
theorem appendixA_fourDistrict_stepProbs [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {pop : V → ℝ} (hpop : ∀ v, 0 < pop v)
    {D₁ D₂ D₃ D₄ : Finset V}
    (hP : IsExactPlan G pop 4 {D₁, D₂, D₃, D₄})
    (h123 : (G.induce
      ((({D₁, D₂, D₃} : Finset (Finset V)).biUnion id : Finset V) : Set V)).Connected)
    (h12 : (G.induce
      ((({D₁, D₂} : Finset (Finset V)).biUnion id : Finset V) : Set V)).Connected) :
    let I := idealPop pop 4
    let U1234 : Finset V := Finset.univ
    let U123 : Finset V := ({D₁, D₂, D₃} : Finset (Finset V)).biUnion id
    let U12 : Finset V := ({D₁, D₂} : Finset (Finset V)).biUnion id
    let P₁ := bonsaiStepProb G pop I U1234 {U123, D₄}
    let P₂ := bonsaiStepProb G pop I U123 {U12, D₃}
    let P₃ := bonsaiStepProb G pop I U12 {D₁, D₂}
    fourDistrictChain D₁ D₂ D₃ D₄ ∈ splittingOrders G {D₁, D₂, D₃, D₄} ∧
      P₁ * P₂ * P₃ =
        (((inducedSpanningTreeCount G D₁ : ℝ) * (inducedSpanningTreeCount G D₂ : ℝ) *
            (inducedSpanningTreeCount G D₃ : ℝ) * (inducedSpanningTreeCount G D₄ : ℝ)) /
          (splittableSpanningTreeCount G pop I U1234 : ℝ)) *
          ((splitQuotientCount G {{D₁, D₂, D₃}, {D₄}} : ℝ) *
            (splitQuotientCount G {{D₁, D₂}, {D₃}} : ℝ) *
            (splitQuotientCount G {{D₁}, {D₂}} : ℝ)) *
          (unsplittableOdds G pop I U123 * unsplittableOdds G pop I U12) := by
  intro I U1234 U123 U12 P₁ P₂ P₃
  have : Nonempty V := hG.nonempty
  have hI : 0 < I := idealPop_pos hpop (by omega)
  have hcard4 : ({D₁, D₂, D₃, D₄} : Finset (Finset V)).card = 4 := hP.card_eq
  -- Extract pairwise distinctness of `D₁, D₂, D₃, D₄` from `card = 4`.
  have hne12 : D₁ ≠ D₂ := by
    intro h; subst h
    have : ({D₁, D₁, D₃, D₄} : Finset (Finset V)).card ≤ 3 := by
      rw [Finset.insert_idem]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hne13 : D₁ ≠ D₃ := by
    intro h; subst h
    have hsub : ({D₁, D₂, D₁, D₄} : Finset (Finset V)) ⊆ {D₁, D₂, D₄} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have := (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
    omega
  have hne14 : D₁ ≠ D₄ := by
    intro h; subst h
    have hsub : ({D₁, D₂, D₃, D₁} : Finset (Finset V)) ⊆ {D₁, D₂, D₃} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have := (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
    omega
  have hne23 : D₂ ≠ D₃ := by
    intro h; subst h
    have hsub : ({D₁, D₂, D₂, D₄} : Finset (Finset V)) ⊆ {D₁, D₂, D₄} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have := (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
    omega
  have hne24 : D₂ ≠ D₄ := by
    intro h; subst h
    have hsub : ({D₁, D₂, D₃, D₂} : Finset (Finset V)) ⊆ {D₁, D₂, D₃} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have := (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
    omega
  have hne34 : D₃ ≠ D₄ := by
    intro h; subst h
    have hsub : ({D₁, D₂, D₃, D₃} : Finset (Finset V)) ⊆ {D₁, D₂, D₃} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have := (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
    omega
  have hD₁P : D₁ ∈ ({D₁, D₂, D₃, D₄} : Finset (Finset V)) := by simp
  have hD₂P : D₂ ∈ ({D₁, D₂, D₃, D₄} : Finset (Finset V)) := by simp
  have hD₃P : D₃ ∈ ({D₁, D₂, D₃, D₄} : Finset (Finset V)) := by simp
  have hD₄P : D₄ ∈ ({D₁, D₂, D₃, D₄} : Finset (Finset V)) := by simp
  have hdisj12 : Disjoint D₁ D₂ := hP.pairwiseDisjoint hD₁P hD₂P hne12
  have hdisj13 : Disjoint D₁ D₃ := hP.pairwiseDisjoint hD₁P hD₃P hne13
  have hdisj14 : Disjoint D₁ D₄ := hP.pairwiseDisjoint hD₁P hD₄P hne14
  have hdisj23 : Disjoint D₂ D₃ := hP.pairwiseDisjoint hD₂P hD₃P hne23
  have hdisj24 : Disjoint D₂ D₄ := hP.pairwiseDisjoint hD₂P hD₄P hne24
  have hdisj34 : Disjoint D₃ D₄ := hP.pairwiseDisjoint hD₃P hD₄P hne34
  have hU1234_conn : (G.induce (U1234 : Set V)).Connected := by
    change (G.induce ((Finset.univ : Finset V) : Set V)).Connected
    rw [← liftToUniv_eq_induce]
    exact (liftToUnivIso G).connected_iff.mp hG
  have h12_sub_123 : ({D₁, D₂} : Finset (Finset V)) ⊆ {D₁, D₂, D₃} := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have h123_sub_1234 : ({D₁, D₂, D₃} : Finset (Finset V)) ⊆ {D₁, D₂, D₃, D₄} := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  have h12_sub_1234 : ({D₁, D₂} : Finset (Finset V)) ⊆ {D₁, D₂, D₃, D₄} :=
    h12_sub_123.trans h123_sub_1234
  -- Prove `fourDistrictChain` is a valid splitting order.
  have hSO : fourDistrictChain D₁ D₂ D₃ D₄ ∈ splittingOrders G {D₁, D₂, D₃, D₄} := by
    rw [mem_splittingOrders]
    refine ⟨by simp [fourDistrictChain], ?_, ?_, ?_, ?_, ?_⟩
    · intro S hS
      simp only [fourDistrictChain, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.Subset.refl _
      · exact h123_sub_1234
      · exact h12_sub_1234
      · exact Finset.singleton_subset_iff.mpr hD₁P
      · exact Finset.singleton_subset_iff.mpr hD₂P
      · exact Finset.singleton_subset_iff.mpr hD₃P
      · exact Finset.singleton_subset_iff.mpr hD₄P
    · intro S hS
      simp only [fourDistrictChain, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [fourDistrictChain]
    · intro S hS
      simp only [fourDistrictChain, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hP.biUnion_eq]; exact hU1234_conn
      · exact h123
      · exact h12
      · rw [Finset.singleton_biUnion, id_eq]; exact hP.connected D₁ hD₁P
      · rw [Finset.singleton_biUnion, id_eq]; exact hP.connected D₂ hD₂P
      · rw [Finset.singleton_biUnion, id_eq]; exact hP.connected D₃ hD₃P
      · rw [Finset.singleton_biUnion, id_eq]; exact hP.connected D₄ hD₄P
    · intro S₁ h₁ S₂ h₂
      have hsing : ∀ (x : Finset V) (S : Finset (Finset V)),
          {x} ⊆ S ∨ S ⊆ {x} ∨ Disjoint ({x} : Finset (Finset V)) S := fun x S ↦ by
        by_cases hx : x ∈ S
        · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
        · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr hx))
      have hsingR : ∀ (S : Finset (Finset V)) (x : Finset V),
          S ⊆ {x} ∨ {x} ⊆ S ∨ Disjoint S ({x} : Finset (Finset V)) := fun S x ↦ by
        by_cases hx : x ∈ S
        · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hx))
        · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr hx))
      simp only [fourDistrictChain, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; left
        rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.Subset.refl _
        · exact h123_sub_1234
        · exact h12_sub_1234
        · exact Finset.singleton_subset_iff.mpr hD₁P
        · exact Finset.singleton_subset_iff.mpr hD₂P
        · exact Finset.singleton_subset_iff.mpr hD₃P
        · exact Finset.singleton_subset_iff.mpr hD₄P
      · rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl h123_sub_1234
        · exact Or.inl (Finset.Subset.refl _)
        · exact Or.inr (Or.inl h12_sub_123)
        · exact hsingR _ D₁
        · exact hsingR _ D₂
        · exact hsingR _ D₃
        · exact hsingR _ D₄
      · rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl h12_sub_1234
        · exact Or.inl h12_sub_123
        · exact Or.inl (Finset.Subset.refl _)
        · exact hsingR _ D₁
        · exact hsingR _ D₂
        · exact hsingR _ D₃
        · exact hsingR _ D₄
      · exact hsing D₁ S₂
      · exact hsing D₂ S₂
      · exact hsing D₃ S₂
      · exact hsing D₄ S₂
  -- Evaluate `P₁`, `P₂`, `P₃` via `bonsaiStepProb_eq_formula`.
  have hdisjU123_D4 : Disjoint U123 D₄ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv4
    obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp hdisj14 hvD hv4
    · exact Finset.disjoint_left.mp hdisj24 hvD hv4
    · exact Finset.disjoint_left.mp hdisj34 hvD hv4
  have hdisjU12_D3 : Disjoint U12 D₃ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv3
    obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact Finset.disjoint_left.mp hdisj13 hvD hv3
    · exact Finset.disjoint_left.mp hdisj23 hvD hv3
  have hU123_ne : U123.Nonempty := by
    obtain ⟨v, hv⟩ := hP.nonempty D₁ hD₁P
    exact ⟨v, Finset.mem_biUnion.mpr ⟨D₁, by simp, hv⟩⟩
  have hU12_ne : U12.Nonempty := by
    obtain ⟨v, hv⟩ := hP.nonempty D₁ hD₁P
    exact ⟨v, Finset.mem_biUnion.mpr ⟨D₁, by simp, hv⟩⟩
  have hne_U123_D4 : U123 ≠ D₄ := fun h ↦ by
    obtain ⟨v, hv⟩ := hU123_ne; exact Finset.disjoint_left.mp hdisjU123_D4 hv (h ▸ hv)
  have hne_U12_D3 : U12 ≠ D₃ := fun h ↦ by
    obtain ⟨v, hv⟩ := hU12_ne; exact Finset.disjoint_left.mp hdisjU12_D3 hv (h ▸ hv)
  have hU123_pop : regionPop pop U123 = (3 : ℕ) * I := by
    have hpd : (({D₁, D₂, D₃} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id :=
      hP.pairwiseDisjoint.subset (Finset.coe_subset.mpr h123_sub_1234)
    rw [regionPop_biUnion pop _ id hpd,
      Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
    simp only [id_eq, hP.exact_pop D₁ hD₁P, hP.exact_pop D₂ hD₂P, hP.exact_pop D₃ hD₃P]
    norm_num; ring
  have hU12_pop : regionPop pop U12 = (2 : ℕ) * I := by
    have hpd : (({D₁, D₂} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id :=
      hP.pairwiseDisjoint.subset (Finset.coe_subset.mpr h12_sub_1234)
    rw [regionPop_biUnion pop _ id hpd, Finset.sum_pair hne12]
    simp only [id_eq, hP.exact_pop D₁ hD₁P, hP.exact_pop D₂ hD₂P]
    norm_num; ring
  have hQ1 : IsConnectedPartition G U1234 {U123, D₄} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro D hD; rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hU123_ne
      · rw [Finset.mem_singleton.mp hD]; exact hP.nonempty D₄ hD₄P
    · intro A hA B hB hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact False.elim (hne rfl)
      · exact hdisjU123_D4
      · exact hdisjU123_D4.symm
      · exact False.elim (hne rfl)
    · dsimp only [U1234]; rw [← hP.biUnion_eq]; ext v
      simp only [U123, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq]
      constructor
      · rintro ⟨X, rfl | rfl, hvX⟩
        · obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hvX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hD
          rcases hD with rfl | rfl | rfl <;> exact ⟨D, by simp, hvD⟩
        · exact ⟨X, by simp, hvX⟩
      · rintro ⟨D, rfl | rfl | rfl | rfl, hvD⟩
        · exact ⟨U123, Or.inl rfl, Finset.mem_biUnion.mpr ⟨D, by simp, hvD⟩⟩
        · exact ⟨U123, Or.inl rfl, Finset.mem_biUnion.mpr ⟨D, by simp, hvD⟩⟩
        · exact ⟨U123, Or.inl rfl, Finset.mem_biUnion.mpr ⟨D, by simp, hvD⟩⟩
        · exact ⟨D, Or.inr rfl, hvD⟩
    · intro D hD; rcases Finset.mem_insert.mp hD with rfl | hD
      · exact h123
      · rw [Finset.mem_singleton.mp hD]; exact hP.connected D₄ hD₄P
  have hQ2 : IsConnectedPartition G U123 {U12, D₃} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro D hD; rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hU12_ne
      · rw [Finset.mem_singleton.mp hD]; exact hP.nonempty D₃ hD₃P
    · intro A hA B hB hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact False.elim (hne rfl)
      · exact hdisjU12_D3
      · exact hdisjU12_D3.symm
      · exact False.elim (hne rfl)
    · ext v
      simp only [U123, U12, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq]
      constructor
      · rintro ⟨X, rfl | rfl, hvX⟩
        · obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hvX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hD
          rcases hD with rfl | rfl <;> exact ⟨D, by simp, hvD⟩
        · exact ⟨X, by simp, hvX⟩
      · rintro ⟨D, rfl | rfl | rfl, hvD⟩
        · exact ⟨U12, Or.inl rfl, Finset.mem_biUnion.mpr ⟨D, by simp, hvD⟩⟩
        · exact ⟨U12, Or.inl rfl, Finset.mem_biUnion.mpr ⟨D, by simp, hvD⟩⟩
        · exact ⟨D, Or.inr rfl, hvD⟩
    · intro D hD; rcases Finset.mem_insert.mp hD with rfl | hD
      · exact h12
      · rw [Finset.mem_singleton.mp hD]; exact hP.connected D₃ hD₃P
  have hQ3 : IsConnectedPartition G U12 {D₁, D₂} := by
    refine ⟨?_, ?_, rfl, ?_⟩
    · intro D hD; rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hP.nonempty D hD₁P
      · rw [Finset.mem_singleton.mp hD]; exact hP.nonempty D₂ hD₂P
    · intro A hA B hB hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact False.elim (hne rfl)
      · exact hdisj12
      · exact hdisj12.symm
      · exact False.elim (hne rfl)
    · intro D hD; rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hP.connected D hD₁P
      · rw [Finset.mem_singleton.mp hD]; exact hP.connected D₂ hD₂P
  have hP1 : P₁ =
      ((quotientSpanningTreeCount G {U123, D₄} hQ1.pairwiseDisjoint : ℝ) *
        ((unsplittableSpanningTreeCount G pop I U123 : ℝ) *
          (inducedSpanningTreeCount G D₄ : ℝ))) /
        (splittableSpanningTreeCount G pop I U1234 : ℝ) := by
    rw [show P₁ = bonsaiStepProb G pop I U1234 {U123, D₄} from rfl,
      bonsaiStepProb_eq_formula hpop hI hU1234_conn hQ1 (by rw [Finset.card_pair hne_U123_D4])
        (fun H hH ↦ by
          rcases Finset.mem_insert.mp hH with rfl | hH
          · exact ⟨3, by omega, hU123_pop⟩
          · rw [Finset.mem_singleton.mp hH]
            exact ⟨1, le_rfl, by rw [Nat.cast_one, one_mul]; exact hP.exact_pop D₄ hD₄P⟩),
      Finset.prod_pair hne_U123_D4,
      unsplittableSpanningTreeCount_eq_of_regionPop_eq hpop hI (hP.exact_pop D₄ hD₄P)]
  have hP2 : P₂ =
      ((quotientSpanningTreeCount G {U12, D₃} hQ2.pairwiseDisjoint : ℝ) *
        ((unsplittableSpanningTreeCount G pop I U12 : ℝ) *
          (inducedSpanningTreeCount G D₃ : ℝ))) /
        (splittableSpanningTreeCount G pop I U123 : ℝ) := by
    rw [show P₂ = bonsaiStepProb G pop I U123 {U12, D₃} from rfl,
      bonsaiStepProb_eq_formula hpop hI h123 hQ2 (by rw [Finset.card_pair hne_U12_D3])
        (fun H hH ↦ by
          rcases Finset.mem_insert.mp hH with rfl | hH
          · exact ⟨2, by omega, hU12_pop⟩
          · rw [Finset.mem_singleton.mp hH]
            exact ⟨1, le_rfl, by rw [Nat.cast_one, one_mul]; exact hP.exact_pop D₃ hD₃P⟩),
      Finset.prod_pair hne_U12_D3,
      unsplittableSpanningTreeCount_eq_of_regionPop_eq hpop hI (hP.exact_pop D₃ hD₃P)]
  have hP3 : P₃ =
      ((quotientSpanningTreeCount G {D₁, D₂} hQ3.pairwiseDisjoint : ℝ) *
        ((inducedSpanningTreeCount G D₁ : ℝ) *
          (inducedSpanningTreeCount G D₂ : ℝ))) /
        (splittableSpanningTreeCount G pop I U12 : ℝ) := by
    rw [show P₃ = bonsaiStepProb G pop I U12 {D₁, D₂} from rfl,
      bonsaiStepProb_eq_formula hpop hI h12 hQ3 (by rw [Finset.card_pair hne12])
        (fun H hH ↦ by
          rcases Finset.mem_insert.mp hH with rfl | hH
          · exact ⟨1, le_rfl, by rw [Nat.cast_one, one_mul]; exact hP.exact_pop H hD₁P⟩
          · rw [Finset.mem_singleton.mp hH]
            exact ⟨1, le_rfl, by rw [Nat.cast_one, one_mul]; exact hP.exact_pop D₂ hD₂P⟩),
      Finset.prod_pair hne12,
      unsplittableSpanningTreeCount_eq_of_regionPop_eq hpop hI (hP.exact_pop D₁ hD₁P),
      unsplittableSpanningTreeCount_eq_of_regionPop_eq hpop hI (hP.exact_pop D₂ hD₂P)]
  have hC1 : splitQuotientCount G {{D₁, D₂, D₃}, {D₄}} =
      quotientSpanningTreeCount G {U123, D₄} hQ1.pairwiseDisjoint :=
    splitQuotientCount_eq_of_image_eq G _ _ (by simp [U123]) hQ1.pairwiseDisjoint
  have hC2 : splitQuotientCount G {{D₁, D₂}, {D₃}} =
      quotientSpanningTreeCount G {U12, D₃} hQ2.pairwiseDisjoint :=
    splitQuotientCount_eq_of_image_eq G _ _ (by simp [U12]) hQ2.pairwiseDisjoint
  have hC3 : splitQuotientCount G {{D₁}, {D₂}} =
      quotientSpanningTreeCount G {D₁, D₂} hQ3.pairwiseDisjoint :=
    splitQuotientCount_eq_of_image_eq G _ _ (by simp) hQ3.pairwiseDisjoint
  refine ⟨hSO, ?_⟩
  rw [hP1, hP2, hP3, hC1, hC2, hC3, unsplittableOdds_eq, unsplittableOdds_eq]
  ring

/-- **Appendix A Edge-Count Factorization (lines 765–769)**:
`C({1,2,3}|{4}) * C({1,2}|{3}) * C({1}|{2}) = (e₁₄ + e₂₄ + e₃₄)(e₁₃ + e₂₃)e₁₂`. -/
theorem appendixA_fourDistrict_edgeFactorization [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D₁ D₂ D₃ D₄ : Finset V}
    (h1 : D₁.Nonempty) (h2 : D₂.Nonempty) (h3 : D₃.Nonempty) (h4 : D₄.Nonempty)
    (h12 : Disjoint D₁ D₂) (h13 : Disjoint D₁ D₃) (h14 : Disjoint D₁ D₄)
    (h23 : Disjoint D₂ D₃) (h24 : Disjoint D₂ D₄) (h34 : Disjoint D₃ D₄) :
    splitQuotientCount G {{D₁, D₂, D₃}, {D₄}} *
      splitQuotientCount G {{D₁, D₂}, {D₃}} *
      splitQuotientCount G {{D₁}, {D₂}} =
      (interEdgeCount G D₁ D₄ + interEdgeCount G D₂ D₄ + interEdgeCount G D₃ D₄) *
        (interEdgeCount G D₁ D₃ + interEdgeCount G D₂ D₃) *
        interEdgeCount G D₁ D₂ := by
  have hne12 : D₁ ≠ D₂ := fun h ↦ by
    obtain ⟨v, hv⟩ := h1; exact Finset.disjoint_left.mp h12 hv (h ▸ hv)
  have hne13 : D₁ ≠ D₃ := fun h ↦ by
    obtain ⟨v, hv⟩ := h1; exact Finset.disjoint_left.mp h13 hv (h ▸ hv)
  have hne23 : D₂ ≠ D₃ := fun h ↦ by
    obtain ⟨v, hv⟩ := h2; exact Finset.disjoint_left.mp h23 hv (h ▸ hv)
  set U123 : Finset V := ({D₁, D₂, D₃} : Finset (Finset V)).biUnion id
  set U12 : Finset V := ({D₁, D₂} : Finset (Finset V)).biUnion id
  have hpd123 : (({D₁, D₂, D₃} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact h12
    · exact h13
    · exact h12.symm
    · exact False.elim (hne rfl)
    · exact h23
    · exact h13.symm
    · exact h23.symm
    · exact False.elim (hne rfl)
  have hpd12 : (({D₁, D₂} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact False.elim (hne rfl)
    · exact h12
    · exact h12.symm
    · exact False.elim (hne rfl)
  have hdisjU123_4 : Disjoint U123 D₄ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv4
    obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp h14 hvD hv4
    · exact Finset.disjoint_left.mp h24 hvD hv4
    · exact Finset.disjoint_left.mp h34 hvD hv4
  have hdisjU12_3 : Disjoint U12 D₃ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv3
    obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact Finset.disjoint_left.mp h13 hvD hv3
    · exact Finset.disjoint_left.mp h23 hvD hv3
  have hpairDisj : ∀ {A B : Finset V}, Disjoint A B →
      (({A, B} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    intro A B hAB X hX Y hY hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact False.elim (hne rfl)
    · exact hAB
    · exact hAB.symm
    · exact False.elim (hne rfl)
  have hU123_ne : U123.Nonempty := by
    obtain ⟨v, hv⟩ := h1; exact ⟨v, Finset.mem_biUnion.mpr ⟨D₁, by simp, hv⟩⟩
  have hU12_ne : U12.Nonempty := by
    obtain ⟨v, hv⟩ := h1; exact ⟨v, Finset.mem_biUnion.mpr ⟨D₁, by simp, hv⟩⟩
  have h1Eq : splitQuotientCount G {{D₁, D₂, D₃}, {D₄}} =
      interEdgeCount G D₁ D₄ + interEdgeCount G D₂ D₄ + interEdgeCount G D₃ D₄ := by
    rw [splitQuotientCount_eq_of_image_eq G _ {U123, D₄} (by simp [U123]) (hpairDisj hdisjU123_4),
      quotientSpanningTreeCount_pair hdisjU123_4 hU123_ne h4]
    have hbi := interEdgeCount_biUnion (G := G) hpd123
      (by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton D₄ id)
      (by simpa [U123] using hdisjU123_4)
    simp only [Finset.singleton_biUnion, id_eq, Finset.sum_singleton] at hbi
    rw [hbi, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
    omega
  have h2Eq : splitQuotientCount G {{D₁, D₂}, {D₃}} =
      interEdgeCount G D₁ D₃ + interEdgeCount G D₂ D₃ := by
    rw [splitQuotientCount_eq_of_image_eq G _ {U12, D₃} (by simp [U12]) (hpairDisj hdisjU12_3),
      quotientSpanningTreeCount_pair hdisjU12_3 hU12_ne h3]
    have hbi := interEdgeCount_biUnion (G := G) hpd12
      (by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton D₃ id)
      (by simpa [U12] using hdisjU12_3)
    simp only [Finset.singleton_biUnion, id_eq, Finset.sum_singleton] at hbi
    rw [hbi, Finset.sum_pair hne12]
  have h3Eq : splitQuotientCount G {{D₁}, {D₂}} = interEdgeCount G D₁ D₂ := by
    rw [splitQuotientCount_eq_of_image_eq G _ {D₁, D₂} (by simp) (hpairDisj h12),
      quotientSpanningTreeCount_pair h12 h1 h2]
  rw [h1Eq, h2Eq, h3Eq]

end FourDistrictExample

end Papers.arxiv_2603_18347
