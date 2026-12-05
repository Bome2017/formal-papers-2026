module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.Basic
public import Papers.arxiv_2601_19775.GridGadgets
public import Papers.arxiv_2601_19775.RealizabilityParams

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizability of Arbitrary Sets of Useful Sizes (Section 2.3)

Formalizes the main realizability bounds and Theorem 2.7 from Section 2.3 of Bjorkman–English–Koch
(`Cost-Benefit Analysis for PMU Placement in Power Grids`): every finite subset `R ⊆ {0, 1, ..., s}`
containing `0` and `s` is realized as the exact set of useful sizes of a finite graph `G` with
`γ_P(G) = s`.

- **Power domination number**: `realizabilityGraph_powerDomNumber` (`γ_P(G(s, R)) = s`).
- **Max-observance upper and lower bounds**: `powerDomMaxObs_realizabilityGraph_le` and
  `le_powerDomMaxObs_realizabilityGraph`.
- **Main theorem**: `realizabilityGraph_isUsefulSize_iff`, `theorem_2_7_fin` (`Fin n`), and
  `theorem_2_7.{u}` (`Type u`), handling `s = 0` (`Fin 0`), `s = 1`, and `s ≥ 2` via
  `lemma_2_6_iff_forall`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

/-! ### 1. Power Domination Number and Max-Observance Bounds for `realizabilityGraph` -/

section RealizabilityBounds

private abbrev rBase (s : ℕ) : Type := Fin s ⊕ (Fin s × Fin (s + 1))

private abbrev rAffix (s : ℕ) (R : Finset ℕ) : RealizabilityIdx R → Finset (rBase s) :=
  fun k ↦ affixPrefix s k.1

private abbrev rEll (s : ℕ) (R : Finset ℕ) : RealizabilityIdx R → ℕ := fun _ ↦ 4 * s + 1

private abbrev rHalf (s : ℕ) (R : Finset ℕ) : RealizabilityIdx R → ℕ :=
  fun k ↦ halfParam s R k.1

private lemma gadgetBlock_subset_obs_of_affix {s i : ℕ} (hs : 1 ≤ s)
    {R : Finset ℕ} (hR : ∀ k ∈ R, k ≤ s) {k : RealizabilityIdx R} (hki : k.1 ≤ i) :
    gadgetBlock (rAffix s R) (rEll s R) (rHalf s R) k ⊆
      (realizabilityGraph s R).powerDomClosure
        (((affixPrefix s i).image Sum.inl : Finset (RealizabilityVertex s R)) : Set _) := by
  have hk_le : k.1 ≤ s := hR k.1 (Finset.mem_of_mem_erase k.2)
  have hk_pos : 1 ≤ k.1 := Nat.pos_of_ne_zero (Finset.mem_erase.mp k.2).1
  have hm : 1 ≤ rHalf s R k :=
    le_trans (by omega : 1 ≤ 4 * s + 1) (four_mul_add_one_le_halfParam hs hk_le k.2)
  have hsub : (Sum.inl '' (rAffix s R k : Set (rBase s)) : Set (RealizabilityVertex s R)) ⊆
      (((affixPrefix s i).image Sum.inl : Finset (RealizabilityVertex s R)) : Set _) := by
    rintro _ ⟨a, ha, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, affixPrefix_mono s hki ha, rfl⟩)
  rw [realizabilityGraph_def]
  exact gadgetBlock_subset_powerDomClosure_of_subset
    (G₀ := baseStarClique s) (A := rAffix s R) (e := realizabilityAffixEquiv s R)
    (ℓ := rEll s R) (m := rHalf s R) (affixPrefix_nonempty hk_pos hk_le) hm hsub

/-- The power domination number of `realizabilityGraph s R` is `s` when `1 ≤ s`, `R ⊆ [0..s]`,
and `s ∈ R`. -/
theorem realizabilityGraph_powerDomNumber {s : ℕ} (hs : 1 ≤ s) {R : Finset ℕ}
    (hR : ∀ k ∈ R, k ≤ s) (hsR : s ∈ R) :
    (realizabilityGraph s R).powerDomNumber = s := by
  rw [realizabilityGraph_def]
  let G : SimpleGraph (RealizabilityVertex s R) :=
    multiAffixGrid (baseStarClique s) (rAffix s R) (realizabilityAffixEquiv s R)
      (rEll s R) (rHalf s R)
  change G.powerDomNumber = s
  let S : Finset (RealizabilityVertex s R) := (affixPrefix s s).image Sum.inl
  have hScard : S.card = s := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective]
    exact card_affixPrefix le_rfl
  have hmem_obs_unique : ∀ {u v : RealizabilityVertex s R},
      u ∈ G.powerDomClosure (S : Set _) → G.Adj u v →
      (∀ w, G.Adj u w → w ≠ v → w ∈ G.powerDomClosure (S : Set _)) →
      v ∈ G.powerDomClosure (S : Set _) := fun {u v} hu huv huniq ↦ by
    by_cases hv : v ∈ G.powerDomClosure (S : Set _)
    · exact hv
    · rw [← G.zeroForcingStep_powerDomClosure (S : Set _), mem_zeroForcingStep]
      exact Or.inr ⟨u, (zeroForces_iff G _ u v).mpr ⟨hu, hv, huv, fun w haw hw ↦ by
        by_contra hne; exact hw (huniq w haw hne)⟩⟩
  have hSpds : G.IsPowerDominatingSet (S : Set (RealizabilityVertex s R)) := by
    rw [isPowerDominatingSet_iff, Set.eq_univ_iff_forall]
    intro v
    rcases v with (u | ⟨u, j⟩) | ⟨k, b⟩
    · have hu : Sum.inl (Sum.inl u) ∈ S :=
        Finset.mem_image.mpr ⟨.inl u, (mem_affixPrefix s s _).mpr ⟨u, u.isLt, rfl⟩, rfl⟩
      exact G.subset_powerDomClosure (S : Set _) hu
    · have hu : (Sum.inl (Sum.inl u) : RealizabilityVertex s R) ∈ (S : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨.inl u, (mem_affixPrefix s s _).mpr ⟨u, u.isLt, rfl⟩, rfl⟩)
      have hadj : G.Adj (.inl (.inl u)) (.inl (.inr (u, j))) :=
        (multiAffixGrid_adj_inl_inl (G₀ := baseStarClique s) (A := rAffix s R)
          (e := realizabilityAffixEquiv s R) (ℓ := rEll s R) (m := rHalf s R)
          (Sum.inl u) (Sum.inr (u, j))).mpr ((baseStarClique_adj_inl_inr s u u j).mpr rfl)
      have hcn : (Sum.inl (Sum.inr (u, j)) : RealizabilityVertex s R) ∈
          G.setClosedNeighborSet (S : Set (RealizabilityVertex s R)) :=
        (G.mem_setClosedNeighborSet (S : Set _) _).mpr (Or.inr ⟨_, hu, hadj⟩)
      exact G.setClosedNeighborSet_subset_powerDomClosure _ hcn
    · have hk_le : k.1 ≤ s := hR k.1 (Finset.mem_of_mem_erase k.2)
      have hk_pos : 1 ≤ k.1 := Nat.pos_of_ne_zero (Finset.mem_erase.mp k.2).1
      have hA_ne : (rAffix s R k).Nonempty := affixPrefix_nonempty hk_pos hk_le
      have hsub : (Sum.inl '' (rAffix s R k : Set (rBase s)) :
          Set (RealizabilityVertex s R)) ⊆ (S : Set _) := by
        rintro _ ⟨a, ha, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, affixPrefix_mono s hk_le ha, rfl⟩)
      have hl3 : ∀ (i : Fin (rAffix s R k).card) (t : Fin (rEll s R k)) (c : Fin 2),
          (Sum.inr ⟨k, .l3 i t c⟩ : RealizabilityVertex s R) ∈
            G.powerDomClosure (S : Set _) := fun i t c ↦
        G.setClosedNeighborSet_subset_powerDomClosure _ <|
          (G.mem_setClosedNeighborSet (S : Set _) _).mpr
            (Or.inr ⟨.inl (realizabilityAffixEquiv s R k i).1,
              hsub ⟨(realizabilityAffixEquiv s R k i).1, (realizabilityAffixEquiv s R k i).2, rfl⟩,
              (multiAffixGrid_adj_inl_inr_l3 (realizabilityAffixEquiv s R k i).1 k i t c).mpr
                rfl⟩)
      have hl2 : ∀ (t : Fin (rEll s R k)) (c : Fin 2),
          (Sum.inr ⟨k, .l2 t c⟩ : RealizabilityVertex s R) ∈
            G.powerDomClosure (S : Set _) := fun t c ↦ by
        obtain ⟨a₀, ha₀⟩ := hA_ne
        let i₀ : Fin (rAffix s R k).card := (realizabilityAffixEquiv s R k).symm ⟨a₀, ha₀⟩
        refine hmem_obs_unique (hl3 i₀ t c)
          ((multiAffixGrid_adj_inr_inr_same k (.l3 i₀ t c) (.l2 t c)).mpr
            ((gadgetBodyGraph_adj_l3_l2 _ _ _ i₀ t t c c).mpr ⟨rfl, rfl⟩))
          fun w haw hne ↦ ?_
        rcases w with x | ⟨k', b'⟩
        · have hx : x = (realizabilityAffixEquiv s R k i₀).1 :=
            (multiAffixGrid_adj_inr_l3_inl k i₀ t c x).mp haw
          exact G.subset_powerDomClosure _
            (hsub ⟨(realizabilityAffixEquiv s R k i₀).1,
              (realizabilityAffixEquiv s R k i₀).2, by rw [hx]⟩)
        · rcases eq_or_ne k k' with rfl | hkne
          · have hadj := (multiAffixGrid_adj_inr_inr_same (G₀ := baseStarClique s)
              (A := rAffix s R) (e := realizabilityAffixEquiv s R)
              (ℓ := rEll s R) (m := rHalf s R) k (.l3 i₀ t c) b').mp haw
            rcases b' with q | ⟨t', c'⟩ | ⟨t', c'⟩ | ⟨i', t', c'⟩
            · simp at hadj
            · simp at hadj
            · rw [gadgetBodyGraph_adj_l3_l2] at hadj
              obtain ⟨rfl, rfl⟩ := hadj; exact absurd rfl hne
            · simp at hadj
          · exact absurd haw (multiAffixGrid_adj_inr_inr_ne hkne _ _)
      have hl1 : ∀ (t : Fin (rEll s R k)) (c : Fin 2),
          (Sum.inr ⟨k, .l1 t c⟩ : RealizabilityVertex s R) ∈
            G.powerDomClosure (S : Set _) := fun t c ↦ by
        refine hmem_obs_unique (hl2 t c)
          ((multiAffixGrid_adj_inr_inr_same k (.l2 t c) (.l1 t c)).mpr
            ((gadgetBodyGraph_adj_l2_l1 _ _ _ t t c c).mpr ⟨rfl, rfl⟩))
          fun w haw hne ↦ ?_
        rcases w with x | ⟨k', b'⟩
        · exact absurd haw (multiAffixGrid_adj_inr_l2_inl k t c x)
        · rcases eq_or_ne k k' with rfl | hkne
          · have hadj := (multiAffixGrid_adj_inr_inr_same (G₀ := baseStarClique s)
              (A := rAffix s R) (e := realizabilityAffixEquiv s R)
              (ℓ := rEll s R) (m := rHalf s R) k (.l2 t c) b').mp haw
            rcases b' with q | ⟨t', c'⟩ | ⟨t', c'⟩ | ⟨i', t', c'⟩
            · simp at hadj
            · rw [gadgetBodyGraph_adj_l2_l1] at hadj
              obtain ⟨rfl, rfl⟩ := hadj; exact absurd rfl hne
            · simp at hadj
            · rw [gadgetBodyGraph_adj_l2_l3] at hadj
              obtain ⟨rfl, rfl⟩ := hadj; exact hl3 i' t c
          · exact absurd haw (multiAffixGrid_adj_inr_inr_ne hkne _ _)
      rcases b with p | ⟨t, c⟩ | ⟨t, c⟩ | ⟨i, t, c⟩
      · have hp_mem := ((gridBlockIso (baseStarClique s) (rAffix s R)
          (realizabilityAffixEquiv s R) (rEll s R) (rHalf s R) k).symm p).2
        rw [gridBlockIso_symm_apply] at hp_mem
        have hobs := gadgetBlock_subset_obs_of_affix hs hR hk_le
          (gridBlock_subset_gadgetBlock (rAffix s R) (rEll s R) (rHalf s R) k hp_mem)
        rwa [realizabilityGraph_def] at hobs
      · exact hl1 t c
      · exact hl2 t c
      · exact hl3 i t c
  refine le_antisymm
    ((G.powerDomNumber_le_card_of_isPowerDominatingSet hSpds).trans_eq hScard) ?_
  obtain ⟨T, hTpds, hTcard⟩ := G.exists_isPowerDominatingSet_finset_card_eq
  by_contra hlt
  have hT_le : T.card ≤ s := by omega
  let ks : RealizabilityIdx R := ⟨s, Finset.mem_erase.mpr ⟨by omega, hsR⟩⟩
  have hnot :
      ¬ (Sum.inl '' (affixPrefix s ks.1 : Set (rBase s)) : Set (RealizabilityVertex s R)) ⊆
        (T : Set _) := by
    intro hsub
    have hcard_img :
        (Sum.inl '' (affixPrefix s ks.1 : Set (rBase s)) : Set (RealizabilityVertex s R)).ncard =
          s := by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset,
        card_affixPrefix le_rfl]
    have hle : s ≤ T.card := by
      calc s = (Sum.inl '' (affixPrefix s ks.1 : Set (rBase s)) :
            Set (RealizabilityVertex s R)).ncard := hcard_img.symm
        _ ≤ (T : Set (RealizabilityVertex s R)).ncard := Set.ncard_le_ncard hsub
        _ = T.card := Set.ncard_coe_finset T
    omega
  have hleaves := baseStarClique_external_leaves (s := s) (rAffix s R)
    (fun k' a ha ↦ let ⟨u, _, hu⟩ := (mem_affixPrefix s k'.1 a).mp ha; ⟨u, hu⟩) ks
  have hnot_obs := not_gadgetBlock_subset_powerDomClosure_of_not_subset
    (G₀ := baseStarClique s) (A := rAffix s R) (e := realizabilityAffixEquiv s R)
    (ℓ := rEll s R) (m := rHalf s R) hleaves (by change 4 * s < 4 * s + 1; omega)
    (four_mul_add_one_le_halfParam hs le_rfl ks.2) hT_le hnot
  have hobs_univ : G.powerDomClosure (T : Set (RealizabilityVertex s R)) = Set.univ :=
    (G.isPowerDominatingSet_iff _).mp hTpds
  exact hnot_obs (hobs_univ ▸ Set.subset_univ _)

private lemma ncard_biUnion_le_sum {α β : Type*} (U : Finset α) (f : α → Set β) :
    (⋃ k ∈ (U : Set α), f k).ncard ≤ ∑ k ∈ U, (f k).ncard := by
  classical
  induction U using Finset.induction with
  | empty => simp
  | @insert a U' ha ih =>
    have hunion : (⋃ k ∈ ((insert a U' : Finset α) : Set α), f k) =
        f a ∪ ⋃ k ∈ (U' : Set α), f k := by
      ext x; simp
    rw [hunion, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma ncard_biUnion_eq_sum_of_pairwiseDisjoint {α β : Type*} (U : Finset α)
    (f : α → Set β) (hfin : ∀ k ∈ U, (f k).Finite)
    (hdisj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (f k₁) (f k₂)) :
    (⋃ k ∈ (U : Set α), f k).ncard = ∑ k ∈ U, (f k).ncard := by
  classical
  induction U using Finset.induction with
  | empty => simp
  | @insert a U' ha ih =>
    have hunion : (⋃ k ∈ ((insert a U' : Finset α) : Set α), f k) =
        f a ∪ ⋃ k ∈ (U' : Set α), f k := by
      ext x; simp
    have hdisj_a : Disjoint (f a) (⋃ k ∈ (U' : Set α), f k) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun k hk ↦ hdisj a k (fun h ↦ ha (h ▸ hk))
    have hfin_U' : (⋃ k ∈ (U' : Set α), f k).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet U') fun k hk ↦
        hfin k (Finset.mem_insert_of_mem hk)
    rw [hunion, Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a U')) hfin_U',
      Finset.sum_insert ha, ih fun k hk ↦ hfin k (Finset.mem_insert_of_mem hk)]

private lemma gridBlock_eq_range {V₀ ι : Type*} [Finite V₀] [Finite ι] (G₀ : SimpleGraph V₀)
    (A : ι → Finset V₀) (e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V₀)) (ℓ m : ι → ℕ)
    (k₀ : ι) :
    gridBlock A ℓ m k₀ =
      Set.range (fun p : Fin (ℓ k₀) × Fin (2 * m k₀) ↦
        (Sum.inr ⟨k₀, .grid p⟩ : V₀ ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) := by
  let f : Fin (ℓ k₀) × Fin (2 * m k₀) →
      V₀ ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k) := fun p ↦ .inr ⟨k₀, .grid p⟩
  have hinj : Function.Injective f := fun p₁ p₂ h ↦ by
    injection h with hs
    have h2 : GadgetBody.grid p₁ = GadgetBody.grid p₂ := eq_of_heq (Sigma.ext_iff.mp hs).2
    injection h2
  have hsub : Set.range f ⊆ gridBlock A ℓ m k₀ := by
    rintro _ ⟨p, rfl⟩
    have hv := ((gridBlockIso G₀ A e ℓ m k₀).symm p).2
    rwa [gridBlockIso_symm_apply] at hv
  have hcard : (gridBlock A ℓ m k₀).ncard ≤ (Set.range f).ncard := by
    rw [ncard_gridBlock, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.mul_comm _ _).le
  exact (Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)).symm

private lemma degree_pathGraph_le_two (n : ℕ) (r : Fin n) : (pathGraph n).degree r ≤ 2 := by
  classical
  have hsub : (pathGraph n).neighborFinset r ⊆
      ({⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩,
        ⟨min (r.val + 1) (n - 1), by omega⟩} : Finset (Fin n)) := fun x hx ↦ by
    rw [mem_neighborFinset, pathGraph_adj] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hx with hx | hx
    · right; ext; simp only; omega
    · left; ext; simp only; omega
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma closedNeighborSet_cylinder_ncard_le {n m : ℕ} (hm : 2 ≤ m)
    (q₀ : Fin n × Fin (2 * m)) :
    ((pathGraph n □ cycleGraph (2 * m)).closedNeighborSet q₀ ∩ cylinderEvenPart n m).ncard ≤ 4 ∧
      ((pathGraph n □ cycleGraph (2 * m)).closedNeighborSet q₀ ∩ cylinderOddPart n m).ncard ≤ 4 ∧
      ((pathGraph n □ cycleGraph (2 * m)).closedNeighborSet q₀).ncard ≤ 5 := by
  let H := pathGraph n □ cycleGraph (2 * m)
  let U₁ := cylinderEvenPart n m
  let U₂ := cylinderOddPart n m
  have hbip := isBipartiteWith_boxProd_pathGraph_cycleGraph n m
  have hdeg : H.degree q₀ ≤ 4 := by
    rw [degree_boxProd]
    have hpath := degree_pathGraph_le_two n q₀.1
    have hcyc : (cycleGraph (2 * m)).degree q₀.2 = 2 := by
      have hcyc_aux : ∀ N : ℕ, 3 ≤ N → ∀ x : Fin N, (cycleGraph N).degree x = 2 := by
        intro N hN x
        obtain ⟨k', rfl⟩ : ∃ k', N = k' + 3 := ⟨N - 3, by omega⟩
        exact cycleGraph_degree_three_le
      exact hcyc_aux (2 * m) (by omega) q₀.2
    omega
  have hsub_deg : (H.neighborSet q₀).ncard ≤ 4 := by
    rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
    exact hdeg
  have hclosed_le : (H.closedNeighborSet q₀).ncard ≤ 5 := by
    rw [closedNeighborSet_def]
    exact (Set.ncard_insert_le q₀ (H.neighborSet q₀)).trans (Nat.succ_le_succ hsub_deg)
  by_cases hq₁ : q₀ ∈ U₁
  · have h1 : H.closedNeighborSet q₀ ∩ U₁ ⊆ {q₀} := by
      rintro x ⟨hx, hxU₁⟩
      rcases (H.mem_closedNeighborSet q₀ x).mp hx with rfl | hadj
      · exact Set.mem_singleton _
      · exact absurd (hbip.mem_of_mem_adj hq₁ hadj) (Set.disjoint_left.mp hbip.disjoint hxU₁)
    have h2 : H.closedNeighborSet q₀ ∩ U₂ ⊆ H.neighborSet q₀ := by
      rintro x ⟨hx, hxU₂⟩
      rcases (H.mem_closedNeighborSet q₀ x).mp hx with rfl | hadj
      · exact absurd hq₁ (Set.disjoint_left.mp hbip.disjoint.symm hxU₂)
      · exact hadj
    exact ⟨(Set.ncard_le_ncard h1).trans (by simp),
      (Set.ncard_le_ncard h2).trans hsub_deg, hclosed_le⟩
  · have h1 : H.closedNeighborSet q₀ ∩ U₁ ⊆ H.neighborSet q₀ := by
      rintro x ⟨hx, hxU₁⟩
      rcases (H.mem_closedNeighborSet q₀ x).mp hx with rfl | hadj
      · exact absurd hxU₁ hq₁
      · exact hadj
    have h2 : H.closedNeighborSet q₀ ∩ U₂ ⊆ {q₀} := by
      rintro x ⟨hx, hxU₂⟩
      rcases (H.mem_closedNeighborSet q₀ x).mp hx with rfl | hadj
      · exact Set.mem_singleton _
      · exact absurd (hbip.mem_of_mem_adj' hxU₂ hadj) hq₁
    exact ⟨(Set.ncard_le_ncard h1).trans hsub_deg,
      (Set.ncard_le_ncard h2).trans (by simp), hclosed_le⟩

private def l123CoordLocal {a ℓ m : ℕ} : GadgetBody a ℓ m → Option (Fin ℓ × Fin (2 * m))
  | .grid _ => none
  | .l1 t c | .l2 t c | .l3 _ t c => if hc : c.val < 2 * m then some (t, ⟨c.val, hc⟩) else none

private lemma ncard_biUnion_finset_le {α β : Type*} (S : Finset α) (f : α → Set β) (B : ℕ)
    (hf : ∀ u ∈ S, (f u).ncard ≤ B) : (⋃ u ∈ (S : Set α), f u).ncard ≤ B * S.card :=
  (ncard_biUnion_le_sum S f).trans ((Finset.sum_le_sum hf).trans (by simp [mul_comm]))

private lemma gridBlock_inter_powerDomClosure_ncard_le {V₀ ι : Type*}
    [Finite V₀] [Finite ι] {G₀ : SimpleGraph V₀} {A : ι → Finset V₀}
    {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V₀)} {ℓ m : ι → ℕ} {k₀ : ι} {s : ℕ}
    (hleaves : ∀ a ∈ A k₀, ∃ L : Finset V₀, s + 1 ≤ L.card ∧
      ∀ w ∈ L, G₀.Adj a w ∧ (∀ u : V₀, G₀.Adj w u → u = a) ∧ ∀ k : ι, w ∉ A k)
    (hℓ : 4 * s < ℓ k₀) (hm : ℓ k₀ ≤ m k₀)
    {S : Finset (V₀ ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))} (hS : S.card ≤ s)
    (hnot : ¬ (Sum.inl '' (A k₀ : Set V₀) :
      Set (V₀ ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) ⊆ (S : Set _)) :
    ((multiAffixGrid G₀ A e ℓ m).powerDomClosure (S : Set _) ∩
      gridBlock A ℓ m k₀).ncard ≤ 6 * s * ℓ k₀ := by
  classical
  let G := multiAffixGrid G₀ A e ℓ m
  let Obs := G.powerDomClosure (S : Set _)
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSempty; simp
  have hℓ2 : 2 ≤ ℓ k₀ := by omega
  have hm2 : 2 ≤ m k₀ := by omega
  let F := G.setClosedNeighborSet (S : Set _)
  let X := gridBlock A ℓ m k₀
  have hXeq := gridBlock_eq_range G₀ A e ℓ m k₀
  obtain ⟨L, hL, _, _, hcov⟩ := exists_isForcingSeq_zeroForcingClosure G F
  let Y : Set (V₀ ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) :=
    {v | ∃ (t : Fin (ℓ k₀)) (c : Fin 2) (hc : c.val < 2 * m k₀),
      v = .inr ⟨k₀, .grid (t, ⟨c.val, hc⟩)⟩ ∧
        ∃ u ∈ (S : Set _), u ∈ G.closedNeighborSet (.inr ⟨k₀, .l2 t c⟩)}
  have hcross : ∀ p ∈ L, p.1 ∉ X → p.2 ∈ X → p.2 ∈ Y := by
    rintro ⟨u, v⟩ hp huX hvX
    dsimp [X] at hvX; rw [hXeq] at hvX
    obtain ⟨q, rfl⟩ := hvX
    obtain ⟨idx, hidx, hLp⟩ := List.getElem_of_mem hp
    have hzf := (isForcingSeq_iff G F L).mp hL ⟨idx, hidx⟩
    change G.ZeroForces (forcingPrefix F L idx) L[idx].1 L[idx].2 at hzf
    rw [hLp, zeroForces_iff] at hzf
    have hadj : G.Adj (.inr ⟨k₀, .grid q⟩) u := hzf.2.2.1.symm
    rcases u with x | ⟨k', b'⟩
    · exact absurd hadj (multiAffixGrid_adj_inr_grid_inl k₀ q x)
    · rcases eq_or_ne k₀ k' with rfl | hkne
      · have hgb := (multiAffixGrid_adj_inr_inr_same (G₀ := G₀) (A := A) (e := e)
          (ℓ := ℓ) (m := m) k₀ (.grid q) b').mp hadj
        rcases b' with q' | ⟨t, c⟩ | ⟨t, c⟩ | ⟨i, t, c⟩
        · exact absurd (by dsimp [X]; rw [hXeq]; exact ⟨q', rfl⟩) huX
        · obtain ⟨hqt, hqc⟩ := (gadgetBodyGraph_adj_grid_l1 _ _ _ q t c).mp hgb
          have hc : c.val < 2 * m k₀ := hqc ▸ q.2.isLt
          have hqeq : q = (t, ⟨c.val, hc⟩) := by ext <;> simp [hqt, hqc]
          rw [hqeq] at hp ⊢
          exact ⟨t, c, hc, rfl,
            claim_2_5_multiAffixGrid hleaves hS hnot hL t c hc (Or.inr hp)⟩
        · exact absurd hgb (gadgetBodyGraph_adj_grid_l2 _ _ _ q t c)
        · exact absurd hgb (gadgetBodyGraph_adj_grid_l3 _ _ _ q i t c)
      · exact absurd hadj (multiAffixGrid_adj_inr_inr_ne hkne _ _)
  have hind := lemma_2_2_zeroForcingClosure_induce hL hcov.superset hcross
  let H := pathGraph (ℓ k₀) □ cycleGraph (2 * m k₀)
  let eG := gridBlockIso G₀ A e ℓ m k₀
  let T : Set (Fin (ℓ k₀) × Fin (2 * m k₀)) := eG '' (Subtype.val ⁻¹' ((F ∩ X) ∪ Y))
  have hObsX_le : (Obs ∩ X).ncard ≤ (H.zeroForcingClosure T).ncard := by
    have himg : Obs ∩ X ⊆ Subtype.val '' (eG.symm '' H.zeroForcingClosure T) := by
      rw [show Obs = G.zeroForcingClosure F from G.powerDomClosure_def (S : Set _)]
      refine hind.trans ?_
      rintro v ⟨v', hv', rfl⟩
      refine ⟨v', ?_, rfl⟩
      have hTimg : eG.symm '' T = Subtype.val ⁻¹' ((F ∩ X) ∪ Y) := by
        ext w; constructor
        · rintro ⟨_, ⟨v₀, hv₀, rfl⟩, rfl⟩; rw [eG.symm_apply_apply v₀]; exact hv₀
        · intro hw; exact ⟨eG w, ⟨w, hw, rfl⟩, eG.symm_apply_apply w⟩
      rw [eG.symm.image_zeroForcingClosure T, hTimg]
      exact hv'
    refine (Set.ncard_le_ncard himg).trans ?_
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ eG.symm.injective]
  let U₁ := cylinderEvenPart (ℓ k₀) (m k₀)
  let U₂ := cylinderOddPart (ℓ k₀) (m k₀)
  have hzf_sub : H.zeroForcingClosure T ⊆ H.starClosure (T ∩ U₁) ∪ H.starClosure (T ∩ U₂) :=
    lemma_2_1_zeroForcingClosure_bipartite
      (isBipartiteWith_boxProd_pathGraph_cycleGraph (ℓ k₀) (m k₀))
      (two_le_degree_boxProd_pathGraph_cycleGraph hℓ2 hm2) T
  let contrib : (V₀ ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) →
      Set (Fin (ℓ k₀) × Fin (2 * m k₀)) := fun u ↦ match u with
    | .inr ⟨k, .grid p⟩ => if hk : k = k₀ then H.closedNeighborSet (hk ▸ p) else ∅
    | .inr ⟨k, b⟩ => if hk : k = k₀ then {p | l123CoordLocal (hk ▸ b) = some p} else ∅
    | .inl _ => ∅
  have hT_sub : T ⊆ ⋃ u ∈ (S : Set _), contrib u := by
    rintro p ⟨v', hv', rfl⟩
    have hveq : Sum.inr ⟨k₀, .grid (eG v')⟩ = v'.1 :=
      (gridBlockIso_symm_apply G₀ A e ℓ m k₀ (eG v')).symm.trans
        (congrArg Subtype.val (eG.symm_apply_apply v'))
    rcases hv' with ⟨hvF, _⟩ | ⟨t, c, hc, hvY, u, huS, huN⟩
    · rcases (G.mem_setClosedNeighborSet (S : Set _) v'.1).mp hvF with hvS | ⟨u, huS, huv⟩
      · refine Set.mem_iUnion₂.mpr ⟨v'.1, hvS, ?_⟩
        rw [← hveq]; simp [contrib, H.self_mem_closedNeighborSet]
      · have huv' : G.Adj (.inr ⟨k₀, .grid (eG v')⟩) u := (hveq ▸ huv).symm
        rcases u with x | ⟨k', b'⟩
        · exact absurd huv' (multiAffixGrid_adj_inr_grid_inl k₀ (eG v') x)
        · rcases eq_or_ne k₀ k' with rfl | hkne
          · refine Set.mem_iUnion₂.mpr ⟨.inr ⟨k₀, b'⟩, huS, ?_⟩
            have hgb := (multiAffixGrid_adj_inr_inr_same (G₀ := G₀) (A := A) (e := e)
              (ℓ := ℓ) (m := m) k₀ (.grid (eG v')) b').mp huv'
            rcases b' with q' | ⟨t', c'⟩ | ⟨t', c'⟩ | ⟨i', t', c'⟩
            · rw [gadgetBodyGraph_adj_grid_grid] at hgb
              simpa [contrib] using (H.mem_closedNeighborSet q' (eG v')).mpr (Or.inr hgb.symm)
            · obtain ⟨hvt, hvc⟩ := (gadgetBodyGraph_adj_grid_l1 _ _ _ (eG v') t' c').mp hgb
              have hc : c'.val < 2 * m k₀ := hvc ▸ (eG v').2.isLt
              have heq : eG v' = (t', ⟨c'.val, hc⟩) := by ext <;> simp [hvt, hvc]
              rw [heq]; simp [contrib, l123CoordLocal, hc]
            · exact absurd hgb (gadgetBodyGraph_adj_grid_l2 _ _ _ _ _ _)
            · exact absurd hgb (gadgetBodyGraph_adj_grid_l3 _ _ _ _ _ _ _)
          · exact absurd huv' (multiAffixGrid_adj_inr_inr_ne hkne _ _)
    · have hp_eq : eG v' = (t, ⟨c.val, hc⟩) := by
        have h1 : Sum.inr ⟨k₀, .grid (eG v')⟩ =
            (Sum.inr ⟨k₀, .grid (t, ⟨c.val, hc⟩)⟩ :
              V₀ ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) := hveq.trans hvY
        injection h1 with hs
        have hg : GadgetBody.grid (eG v') = GadgetBody.grid (t, ⟨c.val, hc⟩) :=
          eq_of_heq (Sigma.ext_iff.mp hs).2
        injection hg
      rw [hp_eq]
      refine Set.mem_iUnion₂.mpr ⟨u, huS, ?_⟩
      rcases (G.mem_closedNeighborSet _ u).mp huN with rfl | hzu
      · simp [contrib, l123CoordLocal, hc]
      · rcases u with x | ⟨k', b'⟩
        · exact absurd hzu (multiAffixGrid_adj_inr_l2_inl k₀ t c x)
        · rcases eq_or_ne k₀ k' with rfl | hkne
          · have hgb := (multiAffixGrid_adj_inr_inr_same (G₀ := G₀) (A := A) (e := e)
              (ℓ := ℓ) (m := m) k₀ (.l2 t c) b').mp hzu
            rcases b' with q' | ⟨t', c'⟩ | ⟨t', c'⟩ | ⟨i', t', c'⟩
            · simp at hgb
            · rw [gadgetBodyGraph_adj_l2_l1] at hgb
              obtain ⟨rfl, rfl⟩ := hgb; simp [contrib, l123CoordLocal, hc]
            · simp at hgb
            · rw [gadgetBodyGraph_adj_l2_l3] at hgb
              obtain ⟨rfl, rfl⟩ := hgb; simp [contrib, l123CoordLocal, hc]
          · exact absurd hzu (multiAffixGrid_adj_inr_inr_ne hkne _ _)
  have hsing : ∀ p : Fin (ℓ k₀) × Fin (2 * m k₀),
      ({p} ∩ U₁).ncard ≤ 4 ∧ ({p} ∩ U₂).ncard ≤ 4 ∧ ({p} : Set _).ncard ≤ 5 := fun p ↦
    ⟨(Set.ncard_le_ncard Set.inter_subset_left).trans (by simp),
     (Set.ncard_le_ncard Set.inter_subset_left).trans (by simp), by simp⟩
  have hcontrib_bnd : ∀ u, (contrib u ∩ U₁).ncard ≤ 4 ∧
      (contrib u ∩ U₂).ncard ≤ 4 ∧ (contrib u).ncard ≤ 5 := by
    intro u
    rcases u with x | ⟨k, b⟩
    · simp [contrib]
    · rcases eq_or_ne k k₀ with rfl | hk
      · cases b with
        | grid p => simpa [contrib] using closedNeighborSet_cylinder_ncard_le hm2 p
        | l1 t c | l2 t c | l3 _ t c =>
          by_cases hc : c.val < 2 * m k
          · simpa [contrib, l123CoordLocal, hc, eq_comm] using hsing (t, ⟨c.val, hc⟩)
          · simp [contrib, l123CoordLocal, hc]
      · cases b <;> simp [contrib, hk]
  have hTU_le : ∀ W : Set (Fin (ℓ k₀) × Fin (2 * m k₀)),
      (∀ u, (contrib u ∩ W).ncard ≤ 4) → (T ∩ W).ncard ≤ 4 * s := fun W hW ↦ by
    have hsub : T ∩ W ⊆ ⋃ u ∈ (S : Set _), (contrib u ∩ W) := fun x ⟨hxT, hxW⟩ ↦ by
      obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.mp (hT_sub hxT)
      exact Set.mem_iUnion₂.mpr ⟨u, huS, hxu, hxW⟩
    exact (Set.ncard_le_ncard hsub).trans
      ((ncard_biUnion_finset_le S _ 4 fun u _ ↦ hW u).trans (Nat.mul_le_mul_left 4 hS))
  have hTU₁_le : (T ∩ U₁).ncard ≤ 4 * s := hTU_le U₁ fun u ↦ (hcontrib_bnd u).1
  have hTU₂_le : (T ∩ U₂).ncard ≤ 4 * s := hTU_le U₂ fun u ↦ (hcontrib_bnd u).2.1
  have hstar₁ := lemma_2_3_starClosure_cylinder_bound hℓ2 hm (Or.inl Set.inter_subset_right)
    (hTU₁_le.trans_lt hℓ)
  have hstar₂ := lemma_2_3_starClosure_cylinder_bound hℓ2 hm (Or.inr Set.inter_subset_right)
    (hTU₂_le.trans_lt hℓ)
  have hT_le : T.ncard ≤ 5 * s :=
    (Set.ncard_le_ncard hT_sub).trans
      ((ncard_biUnion_finset_le S contrib 5 fun u _ ↦ (hcontrib_bnd u).2.2).trans
        (Nat.mul_le_mul_left 5 hS))
  have hpart_sum : (T ∩ U₁).ncard + (T ∩ U₂).ncard = T.ncard := by
    have hdisj : Disjoint (T ∩ U₁) (T ∩ U₂) :=
      (disjoint_cylinderEvenPart_cylinderOddPart (ℓ k₀) (m k₀)).mono
        Set.inter_subset_right Set.inter_subset_right
    have hunion : (T ∩ U₁) ∪ (T ∩ U₂) = T := by
      rw [← Set.inter_union_distrib_left, cylinderEvenPart_union_cylinderOddPart, Set.inter_univ]
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
  calc (Obs ∩ X).ncard
      ≤ (H.zeroForcingClosure T).ncard := hObsX_le
    _ ≤ (H.starClosure (T ∩ U₁) ∪ H.starClosure (T ∩ U₂)).ncard := Set.ncard_le_ncard hzf_sub
    _ ≤ (H.starClosure (T ∩ U₁)).ncard + (H.starClosure (T ∩ U₂)).ncard := Set.ncard_union_le _ _
    _ ≤ ℓ k₀ * (T ∩ U₁).ncard + ℓ k₀ * (T ∩ U₂).ncard := Nat.add_le_add hstar₁ hstar₂
    _ = ℓ k₀ * T.ncard := by rw [← Nat.mul_add, hpart_sum]
    _ ≤ ℓ k₀ * (5 * s) := Nat.mul_le_mul_left _ hT_le
    _ ≤ 6 * s * ℓ k₀ := by nlinarith

/-- Upper bound on `maxObs(G; i)` for `i ≤ s`, `1 ≤ s`:
`maxObs(G; i) ≤ 63 * s^3 + (4 * s + 1) * ∑_{t ∈ Icc 1 i} x_t`. -/
theorem powerDomMaxObs_realizabilityGraph_le {s i : ℕ} (hs : 1 ≤ s) (hi : i ≤ s)
    {R : Finset ℕ} (hR : ∀ k ∈ R, k ≤ s) :
    (realizabilityGraph s R).powerDomMaxObs i ≤
      63 * s ^ 3 + (4 * s + 1) * ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t := by
  have hi_card : i ≤ Nat.card (RealizabilityVertex s R) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, card_baseStarClique_vertex]
    nlinarith
  obtain ⟨S, hScard, hSobs⟩ :=
    (realizabilityGraph s R).exists_finset_card_eq_powerDomMaxObs hi_card
  let Obs : Set (RealizabilityVertex s R) :=
    (realizabilityGraph s R).powerDomClosure (S : Set _)
  let fullBlock : RealizabilityIdx R → Set (RealizabilityVertex s R) := fun k ↦
    Set.range (fun b : GadgetBody (rAffix s R k).card (rEll s R k) (rHalf s R k) ↦ Sum.inr ⟨k, b⟩)
  let nonGridSet : RealizabilityIdx R → Set (RealizabilityVertex s R) := fun k ↦
    fullBlock k \ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k
  have hgrid_sub_full : ∀ k : RealizabilityIdx R,
      gridBlock (rAffix s R) (rEll s R) (rHalf s R) k ⊆ fullBlock k := fun k v hv ↦ by
    rw [gridBlock_eq_range (baseStarClique s) (rAffix s R) (realizabilityAffixEquiv s R)
      (rEll s R) (rHalf s R) k] at hv
    obtain ⟨p, rfl⟩ := hv
    exact ⟨.grid p, rfl⟩
  have hcover : Obs ⊆ (Obs ∩ Set.range Sum.inl) ∪
      ((⋃ k ∈ (Finset.univ : Finset (RealizabilityIdx R)), (Obs ∩ nonGridSet k)) ∪
        ⋃ k ∈ (Finset.univ : Finset (RealizabilityIdx R)),
          (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k)) := by
    intro v hv
    rcases v with x | ⟨k, b⟩
    · exact Or.inl ⟨hv, x, rfl⟩
    · by_cases hvg : Sum.inr ⟨k, b⟩ ∈ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k
      · exact Or.inr (Or.inr (Set.mem_biUnion (Finset.mem_univ k) ⟨hv, hvg⟩))
      · exact Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_univ k) ⟨hv, ⟨⟨b, rfl⟩, hvg⟩⟩))
  have hsplit : Obs.ncard ≤ (Obs ∩ Set.range Sum.inl).ncard +
      (∑ k : RealizabilityIdx R, (Obs ∩ nonGridSet k).ncard +
        ∑ k : RealizabilityIdx R,
          (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard) := by
    calc Obs.ncard
        ≤ ((Obs ∩ Set.range Sum.inl) ∪
            ((⋃ k ∈ (Finset.univ : Finset (RealizabilityIdx R)), (Obs ∩ nonGridSet k)) ∪
              ⋃ k ∈ (Finset.univ : Finset (RealizabilityIdx R)),
                (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k))).ncard :=
          Set.ncard_le_ncard hcover
      _ ≤ (Obs ∩ Set.range Sum.inl).ncard +
            ((⋃ k ∈ (Finset.univ : Finset (RealizabilityIdx R)), (Obs ∩ nonGridSet k)) ∪
              ⋃ k ∈ (Finset.univ : Finset (RealizabilityIdx R)),
                (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k)).ncard :=
          Set.ncard_union_le _ _
      _ ≤ (Obs ∩ Set.range Sum.inl).ncard +
            ((⋃ k ∈ (Finset.univ : Finset (RealizabilityIdx R)), (Obs ∩ nonGridSet k)).ncard +
              (⋃ k ∈ (Finset.univ : Finset (RealizabilityIdx R)),
                (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k)).ncard) :=
          Nat.add_le_add_left (Set.ncard_union_le _ _) _
      _ ≤ (Obs ∩ Set.range Sum.inl).ncard +
            (∑ k : RealizabilityIdx R, (Obs ∩ nonGridSet k).ncard +
              ∑ k : RealizabilityIdx R,
                (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard) :=
          Nat.add_le_add_left (Nat.add_le_add (ncard_biUnion_le_sum Finset.univ _)
            (ncard_biUnion_le_sum Finset.univ _)) _
  have hbase_le : (Obs ∩ Set.range Sum.inl).ncard ≤ s ^ 2 + 2 * s := by
    calc (Obs ∩ Set.range Sum.inl).ncard
        ≤ (Set.range (Sum.inl : rBase s → RealizabilityVertex s R)).ncard :=
          Set.ncard_le_ncard Set.inter_subset_right
      _ = Nat.card (rBase s) := Set.ncard_range_of_injective Sum.inl_injective
      _ = s ^ 2 + 2 * s := by rw [Nat.card_eq_fintype_card, card_baseStarClique_vertex]
  have hnonGrid_le : ∀ k : RealizabilityIdx R,
      (Obs ∩ nonGridSet k).ncard ≤ 2 * (4 * s + 1) * (k.1 + 2) := by
    intro k
    have hk_le : k.1 ≤ s := hR k.1 (Finset.mem_of_mem_erase k.2)
    have hinj : Function.Injective
        (fun b : GadgetBody (rAffix s R k).card (rEll s R k) (rHalf s R k) ↦
          (Sum.inr ⟨k, b⟩ : RealizabilityVertex s R)) := fun _ _ h ↦ by
      injection h with hs
      exact eq_of_heq (Sigma.ext_iff.mp hs).2
    have hfull_card : (fullBlock k).ncard =
        2 * rEll s R k * ((rAffix s R k).card + 2) + 2 * rHalf s R k * rEll s R k := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, card_gadgetBody]
    have hdiff := Set.ncard_sdiff (hgrid_sub_full k) (Set.toFinite _)
    rw [hfull_card, ncard_gridBlock] at hdiff
    have hng_eq : (nonGridSet k).ncard = 2 * (4 * s + 1) * (k.1 + 2) := by
      change (fullBlock k \ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard = _
      rw [hdiff, card_affixPrefix hk_le]
      change 2 * (4 * s + 1) * (k.1 + 2) + 2 * halfParam s R k.1 * (4 * s + 1) -
        2 * halfParam s R k.1 * (4 * s + 1) = _
      omega
    exact hng_eq ▸ Set.ncard_le_ncard Set.inter_subset_right
  have hblock_le : ∀ k : RealizabilityIdx R,
      (Obs ∩ nonGridSet k).ncard +
          (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard ≤
        60 * s ^ 2 + if k.1 ≤ i then (4 * s + 1) * realizabilityParam s R k.1 else 0 := by
    intro k
    have hk_le : k.1 ≤ s := hR k.1 (Finset.mem_of_mem_erase k.2)
    have hng := hnonGrid_le k
    by_cases hsub : (Sum.inl '' (rAffix s R k : Set (rBase s)) :
        Set (RealizabilityVertex s R)) ⊆ (S : Set _)
    · have hk_i : k.1 ≤ i := by
        have hle : (Sum.inl '' (rAffix s R k : Set (rBase s)) :
            Set (RealizabilityVertex s R)).ncard ≤ S.card :=
          (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_coe_finset S)
        rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset,
          hScard] at hle
        simpa [card_affixPrefix hk_le] using hle
      have hgrid : (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard ≤
          (4 * s + 1) * realizabilityParam s R k.1 := by
        have h1 : (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard ≤
            2 * rHalf s R k * rEll s R k :=
          (Set.ncard_le_ncard Set.inter_subset_right).trans_eq (ncard_gridBlock _ _ _ k)
        change _ ≤ 2 * halfParam s R k.1 * (4 * s + 1) at h1
        rw [← two_mul_halfParam s R k.1]
        nlinarith
      have h30 : 2 * (4 * s + 1) * (k.1 + 2) ≤ 60 * s ^ 2 := by
        have hs2 : s ≤ s ^ 2 := by nlinarith
        have h1 : (4 * s + 1) * (k.1 + 2) ≤ (4 * s + 1) * (s + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_i h]
      omega
    · have hleaves := baseStarClique_external_leaves (s := s) (rAffix s R)
        (fun k' a ha ↦ let ⟨u, _, hu⟩ := (mem_affixPrefix s k'.1 a).mp ha; ⟨u, hu⟩) k
      have hleaves_i : ∀ a ∈ rAffix s R k, ∃ L : Finset (rBase s), i + 1 ≤ L.card ∧
          ∀ w ∈ L, (baseStarClique s).Adj a w ∧
            (∀ u, (baseStarClique s).Adj w u → u = a) ∧
            ∀ k' : RealizabilityIdx R, w ∉ rAffix s R k' := fun a ha ↦
        let ⟨L, hLcard, hL⟩ := hleaves a ha
        ⟨L, by omega, hL⟩
      have hgrid : (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard ≤
          6 * i * rEll s R k := by
        dsimp [Obs]
        rw [realizabilityGraph_def]
        exact gridBlock_inter_powerDomClosure_ncard_le (G₀ := baseStarClique s)
          (A := rAffix s R) (e := realizabilityAffixEquiv s R) (ℓ := rEll s R)
          (m := rHalf s R) (k₀ := k) (s := i) hleaves_i (by change 4 * i < 4 * s + 1; omega)
          (four_mul_add_one_le_halfParam hs hk_le k.2) hScard.le hsub
      have h60 : 2 * (4 * s + 1) * (k.1 + 2) + 6 * i * rEll s R k ≤ 60 * s ^ 2 := by
        change 2 * (4 * s + 1) * (k.1 + 2) + 6 * i * (4 * s + 1) ≤ 60 * s ^ 2
        have hs2 : s ≤ s ^ 2 := by nlinarith
        have h1 : (4 * s + 1) * (k.1 + 3 * i + 2) ≤ (4 * s + 1) * (4 * s + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
      exact (Nat.add_le_add hng hgrid).trans (h60.trans (Nat.le_add_right _ _))
  have hsum_blocks :
      ∑ k : RealizabilityIdx R, (Obs ∩ nonGridSet k).ncard +
          ∑ k : RealizabilityIdx R,
            (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard ≤
        60 * s ^ 3 + (4 * s + 1) * ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t := by
    calc ∑ k : RealizabilityIdx R, (Obs ∩ nonGridSet k).ncard +
          ∑ k : RealizabilityIdx R,
            (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard
        = ∑ k : RealizabilityIdx R, ((Obs ∩ nonGridSet k).ncard +
            (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ k : RealizabilityIdx R, (60 * s ^ 2 +
            if k.1 ≤ i then (4 * s + 1) * realizabilityParam s R k.1 else 0) :=
          Finset.sum_le_sum fun k _ ↦ hblock_le k
      _ = Fintype.card (RealizabilityIdx R) * (60 * s ^ 2) +
            ∑ k : RealizabilityIdx R,
              if k.1 ≤ i then (4 * s + 1) * realizabilityParam s R k.1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ 60 * s ^ 3 + (4 * s + 1) * ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t := by
          refine Nat.add_le_add ?_ ?_
          · have hcard_ι : Fintype.card (RealizabilityIdx R) ≤ s := by
              rw [Fintype.card_coe]; exact card_erase_zero_le hR
            nlinarith
          · rw [sum_realizabilityIdx_eq fun t ↦
                if t ≤ i then (4 * s + 1) * realizabilityParam s R t else 0,
              ← Finset.sum_filter, ← Finset.mul_sum, sum_erase_zero_filter_le_eq_sum_Icc]
  have h63 : s ^ 2 + 2 * s + 60 * s ^ 3 ≤ 63 * s ^ 3 := by
    have hs2 : s ≤ s ^ 2 := by nlinarith
    have hs3 : s ^ 2 ≤ s ^ 3 := by nlinarith
    nlinarith
  calc (realizabilityGraph s R).powerDomMaxObs i
      = Obs.ncard := hSobs.symm
    _ ≤ (Obs ∩ Set.range Sum.inl).ncard +
          (∑ k : RealizabilityIdx R, (Obs ∩ nonGridSet k).ncard +
            ∑ k : RealizabilityIdx R,
              (Obs ∩ gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard) := hsplit
    _ ≤ 63 * s ^ 3 + (4 * s + 1) * ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t := by omega

/-- Lower bound on `maxObs(G; i)` for `i ≤ s`, `1 ≤ s`:
`(4 * s + 1) * ∑_{t ∈ Icc 1 i} x_t ≤ maxObs(G; i)`. -/
theorem le_powerDomMaxObs_realizabilityGraph {s i : ℕ} (hs : 1 ≤ s) (hi : i ≤ s)
    {R : Finset ℕ} (hR : ∀ k ∈ R, k ≤ s) :
    (4 * s + 1) * ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t ≤
      (realizabilityGraph s R).powerDomMaxObs i := by
  let S : Finset (RealizabilityVertex s R) := (affixPrefix s i).image Sum.inl
  have hScard : S.card = i := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, card_affixPrefix hi]
  let U : Finset (RealizabilityIdx R) := Finset.univ.filter fun k : RealizabilityIdx R ↦ k.1 ≤ i
  have hsub_union :
      (⋃ k ∈ (U : Set (RealizabilityIdx R)), gridBlock (rAffix s R) (rEll s R) (rHalf s R) k) ⊆
        (realizabilityGraph s R).powerDomClosure (S : Set _) := by
    intro v hv
    obtain ⟨k, hkU, hvk⟩ := Set.mem_iUnion₂.mp hv
    have hk_le_i : k.1 ≤ i := (Finset.mem_filter.mp (Finset.mem_coe.mp hkU)).2
    exact gadgetBlock_subset_obs_of_affix hs hR hk_le_i
      (gridBlock_subset_gadgetBlock (rAffix s R) (rEll s R) (rHalf s R) k hvk)
  have hcard_union :
      (⋃ k ∈ (U : Set (RealizabilityIdx R)),
          gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard =
        ∑ k ∈ U, (gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard := by
    refine ncard_biUnion_eq_sum_of_pairwiseDisjoint U _ (fun k _ ↦ Set.toFinite _) ?_
    intro k₁ k₂ hne
    exact (disjoint_gadgetBlock (rAffix s R) (rEll s R) (rHalf s R) hne).mono
      (gridBlock_subset_gadgetBlock _ _ _ k₁) (gridBlock_subset_gadgetBlock _ _ _ k₂)
  have hsum_eq :
      ∑ k ∈ U, (gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard =
        (4 * s + 1) * ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t := by
    have hterm : ∀ k : RealizabilityIdx R,
        (gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard =
          (4 * s + 1) * realizabilityParam s R k.1 := fun k ↦ by
      rw [ncard_gridBlock]
      change 2 * halfParam s R k.1 * (4 * s + 1) = (4 * s + 1) * realizabilityParam s R k.1
      rw [← two_mul_halfParam s R k.1]
      ring
    simp_rw [hterm]
    dsimp [U]
    rw [Finset.sum_filter]
    change (∑ k : RealizabilityIdx R,
        if k.1 ≤ i then (4 * s + 1) * realizabilityParam s R k.1 else 0) = _
    rw [sum_realizabilityIdx_eq fun t ↦
        if t ≤ i then (4 * s + 1) * realizabilityParam s R t else 0,
      ← Finset.sum_filter, ← Finset.mul_sum, sum_erase_zero_filter_le_eq_sum_Icc]
  calc (4 * s + 1) * ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t
      = (⋃ k ∈ (U : Set (RealizabilityIdx R)),
          gridBlock (rAffix s R) (rEll s R) (rHalf s R) k).ncard :=
        (hcard_union.trans hsum_eq).symm
    _ ≤ ((realizabilityGraph s R).powerDomClosure (S : Set _)).ncard :=
        Set.ncard_le_ncard hsub_union
    _ ≤ (realizabilityGraph s R).powerDomMaxObs i :=
        hScard ▸ (realizabilityGraph s R).ncard_powerDomClosure_le_powerDomMaxObs S

end RealizabilityBounds

/-! ### 5. Main Realizability Theorem (`theorem_2_7_fin` and `theorem_2_7`) -/

section MainTheorem

private lemma slope_le_div_of_nat {a b x y D s : ℕ} (hab : a < b) (hba : b - a ≤ s)
    (hxy : x < y) (hDpos : 0 < D) (hD : D ≤ y - x) :
    ((b : ℝ) - (a : ℝ)) / ((y : ℝ) - (x : ℝ)) ≤ (s : ℝ) / (D : ℝ) := by
  have hden1 : (0 : ℝ) < (y : ℝ) - (x : ℝ) := sub_pos.mpr (by exact_mod_cast hxy)
  have hden2 : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  rw [div_le_div_iff₀ hden1 hden2]
  have h1 : (b : ℝ) - (a : ℝ) ≤ (s : ℝ) := by
    have h : ((b - a : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hba
    rwa [Nat.cast_sub hab.le] at h
  have h2 : (D : ℝ) ≤ (y : ℝ) - (x : ℝ) := by
    have h : (D : ℝ) ≤ ((y - x : ℕ) : ℝ) := by exact_mod_cast hD
    rwa [Nat.cast_sub hxy.le] at h
  exact mul_le_mul h1 h2 hden2.le (by positivity)

private lemma one_div_le_slope_of_nat {a b x y D : ℕ} (hab : a < b) (hxy : x < y)
    (hDpos : 0 < D) (hD : y - x ≤ D) :
    1 / (D : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / ((y : ℝ) - (x : ℝ)) := by
  have hden1 : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hden2 : (0 : ℝ) < (y : ℝ) - (x : ℝ) := sub_pos.mpr (by exact_mod_cast hxy)
  rw [div_le_div_iff₀ hden1 hden2]
  have h1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have h : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - a)
    rwa [Nat.cast_sub hab.le] at h
  have h2 : (y : ℝ) - (x : ℝ) ≤ (D : ℝ) := by
    have h : ((y - x : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    rwa [Nat.cast_sub hxy.le] at h
  calc 1 * ((y : ℝ) - (x : ℝ))
      ≤ 1 * (D : ℝ) := mul_le_mul_of_nonneg_left h2 zero_le_one
    _ ≤ ((b : ℝ) - (a : ℝ)) * (D : ℝ) := mul_le_mul_of_nonneg_right h1 hden1.le

private lemma realizabilityGraph_isUsefulSize_of_mem {s i : ℕ} (hs : 1 ≤ s)
    {R : Finset ℕ} (hR : ∀ k ∈ R, k ≤ s) (hsR : s ∈ R)
    (hi₁ : 1 ≤ i) (hi₂ : i < s) (hiR : i ∈ R) :
    IsUsefulSize (realizabilityGraph s R) i := by
  let G := realizabilityGraph s R
  have hγ : G.powerDomNumber = s := realizabilityGraph_powerDomNumber hs hR hsR
  rw [lemma_2_6_iff_forall G hi₁ (hγ.symm ▸ hi₂)]
  intro j hji k hik hkγ
  have hk_le : k ≤ s := hkγ.trans_eq hγ
  have hiR' : i ∈ R.erase 0 := Finset.mem_erase.mpr ⟨by omega, hiR⟩
  have hi_le : i ≤ s := hi₂.le
  let U : ℕ := ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t
  let Dmid : ℕ := (4 * s + 1) * realizabilityParam s R i - 63 * s ^ 3
  have h_eq5 := lt_mul_realizabilityParam_eq5 hs hi_le hiR'
  have hDmid_pos : 0 < Dmid := by
    have hs4 : 0 < 63 * s ^ 4 := Nat.mul_pos (by decide) (Nat.pow_pos hs)
    dsimp [Dmid]; omega
  have hUden_pos : 0 < 33 * s ^ 3 + (4 * s + 1) * U := by
    have hs3 : 0 < s ^ 3 := Nat.pow_pos hs
    omega
  have hleft_diff : Dmid ≤ G.powerDomMaxObs i - G.powerDomMaxObs j := by
    have hmi := le_powerDomMaxObs_realizabilityGraph hs hi_le hR (R := R)
    have hmj := powerDomMaxObs_realizabilityGraph_le hs (hji.le.trans hi_le) hR (R := R)
    have hsum_i :
        ∑ t ∈ Finset.Icc 1 (i - 1), realizabilityParam s R t + realizabilityParam s R i =
          ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t := by
      have hsucc := Finset.sum_Icc_succ_top (a := 1) (b := i - 1) (by omega)
        (f := realizabilityParam s R)
      rw [show i - 1 + 1 = i by omega] at hsucc
      exact hsucc.symm
    have hsum_j := sum_Icc_realizabilityParam_mono s R (by omega : j ≤ i - 1)
    have hmul_j :
        (4 * s + 1) * ∑ t ∈ Finset.Icc 1 j, realizabilityParam s R t ≤
          (4 * s + 1) * ∑ t ∈ Finset.Icc 1 (i - 1), realizabilityParam s R t :=
      Nat.mul_le_mul_left _ hsum_j
    have hmul_i :
        (4 * s + 1) * ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t =
          (4 * s + 1) * ∑ t ∈ Finset.Icc 1 (i - 1), realizabilityParam s R t +
            (4 * s + 1) * realizabilityParam s R i := by
      rw [← hsum_i, Nat.mul_add]
    dsimp [G, Dmid] at hmi hmj ⊢
    omega
  have hright_diff :
      G.powerDomMaxObs k - G.powerDomMaxObs i ≤ 33 * s ^ 3 + (4 * s + 1) * U := by
    have hmk_le : (realizabilityGraph s R).powerDomMaxObs k ≤
        33 * s ^ 3 + (4 * s + 1) * ∑ t ∈ Finset.Icc 1 s, realizabilityParam s R t :=
      ((realizabilityGraph s R).powerDomMaxObs_le_natCard k).trans
        (Nat.card_eq_fintype_card.trans_le (card_realizabilityGraph_le hs hR))
    have hmi_ge := le_powerDomMaxObs_realizabilityGraph hs hi_le hR (R := R)
    have hsum_split := sum_Icc_realizabilityParam_add_sum_Ioc s R hi_le
    have hmul_split :
        (4 * s + 1) * ∑ t ∈ Finset.Icc 1 s, realizabilityParam s R t =
          (4 * s + 1) * ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t + (4 * s + 1) * U := by
      rw [← hsum_split, Nat.mul_add]
    dsimp [G, U] at hmk_le hmi_ge hmul_split ⊢
    omega
  have hslope_left := slope_le_div_of_nat hji (by omega : i - j ≤ s)
    (G.powerDomMaxObs_strictMono hji (hi_le.trans_eq hγ.symm)) hDmid_pos hleft_diff
  have hslope_right := one_div_le_slope_of_nat hik
    (G.powerDomMaxObs_strictMono hik hkγ) hUden_pos hright_diff
  have hmid_lt :
      (s : ℝ) / (Dmid : ℝ) < 1 / ((33 * s ^ 3 + (4 * s + 1) * U : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ (by exact_mod_cast hDmid_pos) (by exact_mod_cast hUden_pos)]
    have h_eq4 := lt_mul_realizabilityParam_eq4 hs hi_le hiR'
    have hnat_lt : s * (33 * s ^ 3 + (4 * s + 1) * U) < Dmid := by
      have hs34 : s ^ 3 ≤ s ^ 4 := by
        rw [show s ^ 4 = s ^ 3 * s by ring]
        exact Nat.le_mul_of_pos_right _ hs
      have hmul34 : 63 * s ^ 3 ≤ 63 * s ^ 4 := Nat.mul_le_mul_left 63 hs34
      have hexp : s * (33 * s ^ 3 + (4 * s + 1) * U) =
          33 * s ^ 4 + s * (4 * s + 1) * U := by ring
      dsimp [U, Dmid] at h_eq4 hexp ⊢
      omega
    have hreal : ((s * (33 * s ^ 3 + (4 * s + 1) * U) : ℕ) : ℝ) < ((1 * Dmid : ℕ) : ℝ) := by
      exact_mod_cast (by simpa using hnat_lt)
    push_cast at hreal ⊢
    linarith
  exact lt_of_le_of_lt hslope_left (lt_of_lt_of_le hmid_lt hslope_right)

private lemma realizabilityGraph_not_isUsefulSize_of_notMem {s i : ℕ} (hs : 1 ≤ s)
    {R : Finset ℕ} (hR : ∀ k ∈ R, k ≤ s) (h0 : 0 ∈ R) (hsR : s ∈ R)
    (hi₁ : 1 ≤ i) (hi₂ : i < s) (hiR : i ∉ R) :
    ¬ IsUsefulSize (realizabilityGraph s R) i := by
  let G := realizabilityGraph s R
  have hγ : G.powerDomNumber = s := realizabilityGraph_powerDomNumber hs hR hsR
  rw [lemma_2_6_iff_forall G hi₁ (hγ.symm ▸ hi₂)]
  push Not
  let Slo := R.filter (· < i)
  let Shi := R.filter (i < ·)
  let jLo : ℕ := Slo.max' ⟨0, Finset.mem_filter.mpr ⟨h0, hi₁⟩⟩
  let jHi : ℕ := Shi.min' ⟨s, Finset.mem_filter.mpr ⟨hsR, hi₂⟩⟩
  have hjLo_lt : jLo < i := (Finset.mem_filter.mp (Finset.max'_mem Slo _)).2
  have hjHi_R : jHi ∈ R := (Finset.mem_filter.mp (Finset.min'_mem Shi _)).1
  have hjHi_gt : i < jHi := (Finset.mem_filter.mp (Finset.min'_mem Shi _)).2
  have hjHi_le : jHi ≤ s := hR jHi hjHi_R
  have hjHi_R' : jHi ∈ R.erase 0 := Finset.mem_erase.mpr ⟨by omega, hjHi_R⟩
  refine ⟨jLo, hjLo_lt, jHi, hjHi_gt, hjHi_le.trans_eq hγ.symm, ?_⟩
  have hsum_lo :
      ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t =
        ∑ t ∈ Finset.Icc 1 jLo, realizabilityParam s R t := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hjLo_lt.le) ?_).symm
    intro t htI htLo
    rw [Finset.mem_Icc] at htI htLo
    refine realizabilityParam_eq_zero_of_not_mem s fun hmem ↦ ?_
    have htR : t ∈ R := Finset.mem_of_mem_erase hmem
    have ht_lt : t < i := lt_of_le_of_ne htI.2 fun heq ↦ hiR (heq ▸ htR)
    have hle := Finset.le_max' Slo t (Finset.mem_filter.mpr ⟨htR, ht_lt⟩)
    omega
  have hsum_hi :
      ∑ t ∈ Finset.Icc 1 jHi, realizabilityParam s R t =
        realizabilityParam s R jHi + ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t := by
    have hnot : jHi ∉ Finset.Icc 1 i := by rw [Finset.mem_Icc]; omega
    have hsub : insert jHi (Finset.Icc 1 i) ⊆ Finset.Icc 1 jHi := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_Icc] at ht
      rw [Finset.mem_Icc]
      rcases ht with rfl | ⟨ht1, hti⟩
      · exact ⟨by omega, le_rfl⟩
      · exact ⟨ht1, hti.trans hjHi_gt.le⟩
    rw [← Finset.sum_insert hnot]
    refine (Finset.sum_subset hsub fun t htI htS ↦ ?_).symm
    rw [Finset.mem_Icc] at htI
    rw [Finset.mem_insert, Finset.mem_Icc, not_or] at htS
    have hlt_hi : t < jHi := lt_of_le_of_ne htI.2 htS.1
    refine realizabilityParam_eq_zero_of_not_mem s fun hmem ↦ ?_
    have htR : t ∈ R := Finset.mem_of_mem_erase hmem
    have hle := Finset.min'_le Shi t (Finset.mem_filter.mpr ⟨htR, by omega⟩)
    omega
  let Dmid : ℕ := (4 * s + 1) * realizabilityParam s R jHi - 63 * s ^ 3
  have h_eq5 := lt_mul_realizabilityParam_eq5 hs hjHi_le hjHi_R'
  have hDmid_pos : 0 < Dmid := by
    have hs4 : 0 < 63 * s ^ 4 := Nat.mul_pos (by decide) (Nat.pow_pos hs)
    dsimp [Dmid]; omega
  have h63_pos : 0 < 63 * s ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos hs)
  have hleft_diff :
      G.powerDomMaxObs i - G.powerDomMaxObs jLo ≤ 63 * s ^ 3 := by
    have hmi := powerDomMaxObs_realizabilityGraph_le hs hi₂.le hR (R := R)
    have hmj := le_powerDomMaxObs_realizabilityGraph hs (hjLo_lt.le.trans hi₂.le) hR
      (R := R)
    rw [hsum_lo] at hmi
    dsimp [G]
    omega
  have hright_diff :
      Dmid ≤ G.powerDomMaxObs jHi - G.powerDomMaxObs i := by
    have hmj := le_powerDomMaxObs_realizabilityGraph hs hjHi_le hR (R := R)
    have hmi := powerDomMaxObs_realizabilityGraph_le hs hi₂.le hR (R := R)
    rw [hsum_hi, Nat.mul_add] at hmj
    dsimp [G, Dmid]
    omega
  have hslope_right := slope_le_div_of_nat hjHi_gt (by omega : jHi - i ≤ s)
    (G.powerDomMaxObs_strictMono hjHi_gt (hjHi_le.trans_eq hγ.symm))
    hDmid_pos hright_diff
  have hslope_left := one_div_le_slope_of_nat hjLo_lt
    (G.powerDomMaxObs_strictMono hjLo_lt (hi₂.le.trans_eq hγ.symm))
    h63_pos hleft_diff
  have hmid_lt : (s : ℝ) / (Dmid : ℝ) < 1 / ((63 * s ^ 3 : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ (by exact_mod_cast hDmid_pos) (by exact_mod_cast h63_pos)]
    have hnat_lt : s * (63 * s ^ 3) < Dmid := by
      have hpow : s * (63 * s ^ 3) = 63 * s ^ 4 := by ring
      dsimp [Dmid]; omega
    have hreal : ((s * (63 * s ^ 3) : ℕ) : ℝ) < ((1 * Dmid : ℕ) : ℝ) := by
      exact_mod_cast (by simpa using hnat_lt)
    push_cast at hreal ⊢
    linarith
  exact (lt_of_le_of_lt hslope_right (lt_of_lt_of_le hmid_lt hslope_left)).le

/-- Exact characterization of all useful sizes of `realizabilityGraph s R` for `1 ≤ s`. -/
theorem realizabilityGraph_isUsefulSize_iff {s : ℕ} (hs : 1 ≤ s) {R : Finset ℕ}
    (hR : ∀ k ∈ R, k ≤ s) (h0 : 0 ∈ R) (hsR : s ∈ R) (k : ℕ) :
    IsUsefulSize (realizabilityGraph s R) k ↔ k ∈ R := by
  let G := realizabilityGraph s R
  have hγ : G.powerDomNumber = s := realizabilityGraph_powerDomNumber hs hR hsR
  rcases eq_or_ne k 0 with rfl | hk0
  · exact iff_of_true (isUsefulSize_zero G) h0
  rcases lt_trichotomy k s with hks | rfl | hsk
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hkR : k ∈ R
    · exact iff_of_true (realizabilityGraph_isUsefulSize_of_mem hs hR hsR hk1 hks hkR) hkR
    · exact iff_of_false (realizabilityGraph_not_isUsefulSize_of_notMem hs hR h0 hsR hk1 hks hkR)
        hkR
  · exact iff_of_true ((congrArg (IsUsefulSize G) hγ).mp (isUsefulSize_powerDomNumber G))
      hsR
  · refine iff_of_false (fun huse ↦ ?_) (fun hkR ↦ ?_)
    · have := ((isUsefulSize_iff G k).mp huse).1
      omega
    · have := hR k hkR
      omega

/-- **Theorem 2.7 (`Fin n` form)**: for every `s : ℕ` and every `R ⊆ {0, 1, ..., s}` containing
`0` and `s`, there exists a finite graph `G` on `Fin n` with `γ_P(G) = s` whose set of useful
sizes is exactly `R`. -/
theorem theorem_2_7_fin {s : ℕ} {R : Finset ℕ} (hR : ∀ k ∈ R, k ≤ s) (h0 : 0 ∈ R)
    (hs : s ∈ R) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.powerDomNumber = s ∧ ∀ k : ℕ, IsUsefulSize G k ↔ k ∈ R := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · refine ⟨0, ⊥, (powerDomNumber_eq_zero_iff (⊥ : SimpleGraph (Fin 0))).mpr inferInstance,
      fun k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact iff_of_true (isUsefulSize_zero (⊥ : SimpleGraph (Fin 0))) h0
    · refine iff_of_false (fun huse ↦ ?_) (fun hkR ↦ ?_)
      · have hle := ((isUsefulSize_iff _ k).mp huse).1
        rw [(powerDomNumber_eq_zero_iff (⊥ : SimpleGraph (Fin 0))).mpr inferInstance]
          at hle
        omega
      · have := hR k hkR
        omega
  · let G := realizabilityGraph s R
    let e := Fintype.equivFin (RealizabilityVertex s R)
    let G' : SimpleGraph (Fin (Fintype.card (RealizabilityVertex s R))) := G.comap e.symm
    let iso : G' ≃g G := ⟨e.symm, Iff.rfl⟩
    refine ⟨_, G', ?_, fun k ↦ ?_⟩
    · rw [iso.powerDomNumber_eq]
      exact realizabilityGraph_powerDomNumber hs_pos hR hs
    · rw [(Iso.isUsefulSize_iff iso k).symm,
        realizabilityGraph_isUsefulSize_iff hs_pos hR h0 hs k]

/-- **Theorem 2.7 (universe-polymorphic form)**: for every universe `u`, every `s : ℕ`, and every
`R ⊆ {0, 1, ..., s}` containing `0` and `s`, there exists a finite graph `G` on a vertex type
`V : Type u` with `γ_P(G) = s` whose set of useful sizes is exactly `R`. -/
theorem theorem_2_7.{u} {s : ℕ} {R : Finset ℕ} (hR : ∀ k ∈ R, k ≤ s) (h0 : 0 ∈ R)
    (hs : s ∈ R) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
      G.powerDomNumber = s ∧ ∀ k : ℕ, IsUsefulSize G k ↔ k ∈ R := by
  obtain ⟨n, G, hγ, huse⟩ := theorem_2_7_fin hR h0 hs
  let iso : G.comap Equiv.ulift.{u} ≃g G := ⟨Equiv.ulift.{u}, Iff.rfl⟩
  refine ⟨ULift.{u} (Fin n), inferInstance, G.comap Equiv.ulift.{u}, ?_, fun k ↦ ?_⟩
  · rw [iso.powerDomNumber_eq, hγ]
  · rw [(Iso.isUsefulSize_iff iso k).symm, huse k]

end MainTheorem

end Papers.arxiv_2601_19775
