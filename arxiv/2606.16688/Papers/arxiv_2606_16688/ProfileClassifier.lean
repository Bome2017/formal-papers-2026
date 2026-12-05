module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "A Lean-Certified Proof of
   $K_8(4, 2) = 23$", arXiv:2606.16688 (v1), https://arxiv.org/abs/2606.16688v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2606_16688.CanonicalProfile
public import Papers.arxiv_2606_16688.FibersAndGraphs

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

/-!
# 22-Word Profile Classifier

Formalization of the coordinatewise alphabet relabeling infrastructure and the 22-word profile
classifier for octonary radius-`2` covering codes of length `4`, under standard Lean axioms.
Given a `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8`, the module constructs a coordinatewise
permutation mapping the six excess-`1` symbols to `{0, 1, 2, 3, 4, 5}` and the two excess-`0`
symbols to `{6, 7}`, shows that the resulting relabeled missing-pair graph is a canonical balanced
lower profile, aligns `E 0 1` via Certificate A (`canonicalBalancedLowerProfile_e01_crossBlock`),
and applies Certificate B (`canonicalBalancedLowerProfile_e01_fixed_aligned`) to obtain both the
relabeled and direct un-relabeled common `3+3+2` block systems.

## Main declarations
* `relabelProfile`, `relabelProfile_def`, `mem_relabelProfile`, `relabelProfile_relabelProfile`.
* `profileRowMissing_relabelProfile`, `profileRowMissing_relabelProfile_card`,
  `profileColMissing_relabelProfile`, `profileColMissing_relabelProfile_card`,
  `hasNoFourPartiteClique_relabelProfile_iff`, `isThreeThreeTwoBlockPartition_image`,
  `isThreeThreeTwoBlockPartition_preimage`, `isCrossBlockEdge_relabel_iff`,
  `hasCommonThreeThreeTwoBlocks_of_relabel`, `isCanonicalBalancedLowerProfile_relabel_of_lt_six`.
* `profileRowMissing_missingPairGraph`, `profileColMissing_missingPairGraph`,
  `hasNoFourPartiteClique_missingPairGraph`.
* `exists_relabel_isCanonicalBalancedLowerProfile_of_cover_card_eq_twenty_two`,
  `exists_relabel_canonical_e01_crossBlock_of_cover_card_eq_twenty_two`,
  `exists_relabel_canonical_e01_aligned_of_cover_card_eq_twenty_two`,
  `exists_relabel_commonThreeThreeTwoBlocks_of_cover_card_eq_twenty_two`,
  `exists_commonThreeThreeTwoBlocks_of_cover_card_eq_twenty_two`.

## Source correspondence
* `K8_4_2_exact23_draft.tex` (`arXiv:2606.16688v1`),
  `\label{subsec:profile-classifier}` and `\label{prop:profile-classifier}`:
  * Canonical relabeling to balanced lower profile:
    `exists_relabel_isCanonicalBalancedLowerProfile_of_cover_card_eq_twenty_two`.
  * Certificate A alignment and Certificate B global block promotion:
    `exists_relabel_canonical_e01_crossBlock_of_cover_card_eq_twenty_two` and
    `exists_relabel_canonical_e01_aligned_of_cover_card_eq_twenty_two`.
  * Relabeled and direct un-relabeled `22`-word profile classifier:
    `exists_relabel_commonThreeThreeTwoBlocks_of_cover_card_eq_twenty_two` and
    `exists_commonThreeThreeTwoBlocks_of_cover_card_eq_twenty_two`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_16688

section ProfileRelabeling

/-- Coordinatewise alphabet relabeling of a missing-pair profile `E` by coordinate permutations
`τ : Fin 4 → Equiv.Perm (Fin 8)`. -/
def relabelProfile (τ : Fin 4 → Equiv.Perm (Fin 8))
    (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4) : Finset (Fin 8 × Fin 8) :=
  (E i j).image fun p ↦ (τ i p.1, τ j p.2)

/-- Definitional unfolding lemma for `relabelProfile`. -/
theorem relabelProfile_def (τ : Fin 4 → Equiv.Perm (Fin 8))
    (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4) :
    relabelProfile τ E i j = (E i j).image fun p ↦ (τ i p.1, τ j p.2) := by
  rfl

/-- Membership characterization for `relabelProfile`. -/
@[simp, grind =]
theorem mem_relabelProfile {τ : Fin 4 → Equiv.Perm (Fin 8)}
    {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)} {i j : Fin 4} {p : Fin 8 × Fin 8} :
    p ∈ relabelProfile τ E i j ↔ ((τ i).symm p.1, (τ j).symm p.2) ∈ E i j := by
  rw [relabelProfile_def, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨((τ i).symm p.1, (τ j).symm p.2), hp, by simp⟩

/-- Composition of two coordinatewise profile relabelings. -/
theorem relabelProfile_relabelProfile (τ₁ τ₂ : Fin 4 → Equiv.Perm (Fin 8))
    (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) :
    relabelProfile τ₂ (relabelProfile τ₁ E) =
      relabelProfile (fun i ↦ (τ₁ i).trans (τ₂ i)) E := by
  ext i j p
  simp [Equiv.trans_apply]

/-- Row missing-pair fiber of a relabeled profile expressed as the image of the corresponding
fiber under `τ j`. -/
theorem profileRowMissing_relabelProfile (τ : Fin 4 → Equiv.Perm (Fin 8))
    (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4) (u : Fin 8) :
    profileRowMissing (relabelProfile τ E) i j u =
      (profileRowMissing E i j ((τ i).symm u)).image (τ j) := by
  ext v
  simp only [mem_profileRowMissing_iff, mem_relabelProfile, Finset.mem_image]
  constructor
  · intro h
    exact ⟨(τ j).symm v, h, (τ j).apply_symm_apply v⟩
  · rintro ⟨w, hw, rfl⟩
    simpa using hw

/-- Cardinality invariance of row missing-pair fibers under coordinatewise relabeling. -/
theorem profileRowMissing_relabelProfile_card (τ : Fin 4 → Equiv.Perm (Fin 8))
    (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4) (u : Fin 8) :
    (profileRowMissing (relabelProfile τ E) i j u).card =
      (profileRowMissing E i j ((τ i).symm u)).card := by
  rw [profileRowMissing_relabelProfile, Finset.card_image_of_injective _ (τ j).injective]

/-- Column missing-pair fiber of a relabeled profile expressed as the image of the corresponding
fiber under `τ i`. -/
theorem profileColMissing_relabelProfile (τ : Fin 4 → Equiv.Perm (Fin 8))
    (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4) (v : Fin 8) :
    profileColMissing (relabelProfile τ E) i j v =
      (profileColMissing E i j ((τ j).symm v)).image (τ i) := by
  ext u
  simp only [mem_profileColMissing_iff, mem_relabelProfile, Finset.mem_image]
  constructor
  · intro h
    exact ⟨(τ i).symm u, h, (τ i).apply_symm_apply u⟩
  · rintro ⟨w, hw, rfl⟩
    simpa using hw

/-- Cardinality invariance of column missing-pair fibers under coordinatewise relabeling. -/
theorem profileColMissing_relabelProfile_card (τ : Fin 4 → Equiv.Perm (Fin 8))
    (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4) (v : Fin 8) :
    (profileColMissing (relabelProfile τ E) i j v).card =
      (profileColMissing E i j ((τ j).symm v)).card := by
  rw [profileColMissing_relabelProfile, Finset.card_image_of_injective _ (τ i).injective]

/-- Absence of a four-partite missing-pair clique is invariant under coordinatewise alphabet
relabeling. -/
theorem hasNoFourPartiteClique_relabelProfile_iff (τ : Fin 4 → Equiv.Perm (Fin 8))
    (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) :
    HasNoFourPartiteClique (relabelProfile τ E) ↔ HasNoFourPartiteClique E := by
  rw [hasNoFourPartiteClique_iff, hasNoFourPartiteClique_iff]
  constructor
  · intro h a b c d hclique
    apply h (τ 0 a) (τ 1 b) (τ 2 c) (τ 3 d)
    simpa using hclique
  · intro h a b c d hclique
    apply h ((τ 0).symm a) ((τ 1).symm b) ((τ 2).symm c) ((τ 3).symm d)
    simpa using hclique

/-- Permuting a `3+3+2` block partition by `e : Equiv.Perm (Fin 8)` produces a `3+3+2` block
partition. -/
theorem isThreeThreeTwoBlockPartition_image {B : Fin 3 → Finset (Fin 8)}
    (e : Equiv.Perm (Fin 8)) (hB : IsThreeThreeTwoBlockPartition B) :
    IsThreeThreeTwoBlockPartition (fun r ↦ (B r).image e) := by
  rw [isThreeThreeTwoBlockPartition_iff] at hB ⊢
  rcases hB with ⟨hdisj, hunion, hc0, hc1, hc2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r _ s _ hrs
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hax hbx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hax
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hbx
    have heq : a = b := e.injective hab.symm
    exact Finset.disjoint_left.mp (hdisj (Set.mem_univ r) (Set.mem_univ s) hrs) ha (heq ▸ hb)
  · ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, iff_true]
    have hu : e.symm u ∈ Finset.univ.biUnion B := by
      rw [hunion]
      exact Finset.mem_univ (e.symm u)
    rw [Finset.mem_biUnion] at hu
    obtain ⟨r, _, hr⟩ := hu
    exact ⟨r, e.symm u, hr, e.apply_symm_apply u⟩
  · simpa [Finset.card_image_of_injective _ e.injective] using hc0
  · simpa [Finset.card_image_of_injective _ e.injective] using hc1
  · simpa [Finset.card_image_of_injective _ e.injective] using hc2

private lemma preimage_perm_eq_image_symm (S : Finset (Fin 8)) (e : Equiv.Perm (Fin 8)) :
    S.preimage e e.injective.injOn = S.image e.symm := by
  ext u
  simp only [Finset.mem_preimage, Finset.mem_image]
  constructor
  · intro hu
    exact ⟨e u, hu, e.symm_apply_apply u⟩
  · rintro ⟨v, hv, rfl⟩
    simpa using hv

/-- Pulling back a `3+3+2` block partition along `e : Equiv.Perm (Fin 8)` via `Finset.preimage`
produces a `3+3+2` block partition. -/
theorem isThreeThreeTwoBlockPartition_preimage {B : Fin 3 → Finset (Fin 8)}
    (e : Equiv.Perm (Fin 8)) (hB : IsThreeThreeTwoBlockPartition B) :
    IsThreeThreeTwoBlockPartition (fun r ↦ (B r).preimage e e.injective.injOn) := by
  have hfun : (fun r ↦ (B r).preimage e e.injective.injOn) = (fun r ↦ (B r).image e.symm) := by
    funext r
    exact preimage_perm_eq_image_symm (B r) e
  rw [hfun]
  exact isThreeThreeTwoBlockPartition_image e.symm hB

/-- Cross-block edge characterization for a relabeled profile graph: `relabelProfile τ E i j`
is the cross-block product of `A` and `B` if and only if `E i j` is the cross-block product of
the pulled-back partitions `fun r ↦ (A r).image (τ i).symm` and
`fun s ↦ (B s).image (τ j).symm`. -/
theorem isCrossBlockEdge_relabel_iff (τ : Fin 4 → Equiv.Perm (Fin 8))
    (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (A B : Fin 3 → Finset (Fin 8))
    (i j : Fin 4) :
    IsCrossBlockEdge A B (relabelProfile τ E i j) ↔
      IsCrossBlockEdge (fun r ↦ (A r).image (τ i).symm)
        (fun s ↦ (B s).image (τ j).symm) (E i j) := by
  rw [isCrossBlockEdge_iff, isCrossBlockEdge_iff]
  constructor
  · intro h u v
    have huv := h (τ i u) (τ j v)
    simp only [mem_relabelProfile, Equiv.symm_apply_apply] at huv
    rw [huv]
    constructor
    · rintro ⟨r, s, hrs, hu, hv⟩
      exact ⟨r, s, hrs, Finset.mem_image.mpr ⟨τ i u, hu, (τ i).symm_apply_apply u⟩,
        Finset.mem_image.mpr ⟨τ j v, hv, (τ j).symm_apply_apply v⟩⟩
    · rintro ⟨r, s, hrs, hu, hv⟩
      obtain ⟨u', hu', hu_eq⟩ := Finset.mem_image.mp hu
      obtain ⟨v', hv', hv_eq⟩ := Finset.mem_image.mp hv
      have hu_eq' : u' = τ i u := ((τ i).symm_apply_eq).mp hu_eq
      have hv_eq' : v' = τ j v := ((τ j).symm_apply_eq).mp hv_eq
      exact ⟨r, s, hrs, hu_eq' ▸ hu', hv_eq' ▸ hv'⟩
  · intro h u v
    have huv := h ((τ i).symm u) ((τ j).symm v)
    rw [mem_relabelProfile, huv]
    constructor
    · rintro ⟨r, s, hrs, hu, hv⟩
      obtain ⟨u', hu', hu_eq⟩ := Finset.mem_image.mp hu
      obtain ⟨v', hv', hv_eq⟩ := Finset.mem_image.mp hv
      have hu_eq' : u = u' := (τ i).symm.injective hu_eq.symm
      have hv_eq' : v = v' := (τ j).symm.injective hv_eq.symm
      exact ⟨r, s, hrs, hu_eq' ▸ hu', hv_eq' ▸ hv'⟩
    · rintro ⟨r, s, hrs, hu, hv⟩
      exact ⟨r, s, hrs, Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hv⟩

/-- Pulling back a common `3+3+2` block system from `relabelProfile τ E` to `E`. -/
theorem hasCommonThreeThreeTwoBlocks_of_relabel {τ : Fin 4 → Equiv.Perm (Fin 8)}
    {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)} {B : Fin 4 → Fin 3 → Finset (Fin 8)}
    (hB : HasCommonThreeThreeTwoBlocks (relabelProfile τ E) B) :
    HasCommonThreeThreeTwoBlocks E (fun i r ↦ (B i r).image (τ i).symm) := by
  rw [hasCommonThreeThreeTwoBlocks_iff] at hB ⊢
  refine ⟨fun i ↦ isThreeThreeTwoBlockPartition_image (τ i).symm (hB.1 i), ?_⟩
  intro i j hij
  exact (isCrossBlockEdge_relabel_iff τ E (B i) (B j) i j).mp (hB.2 i j hij)

/-- Relabeling a canonical balanced lower profile by coordinate permutations preserving the
threshold `u.val < 6` yields a canonical balanced lower profile. -/
theorem isCanonicalBalancedLowerProfile_relabel_of_lt_six
    {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) (σ : Fin 4 → Equiv.Perm (Fin 8))
    (hpres : ∀ i : Fin 4, ∀ u : Fin 8, (σ i u).val < 6 ↔ u.val < 6) :
    IsCanonicalBalancedLowerProfile (relabelProfile σ E) := by
  rw [isCanonicalBalancedLowerProfile_iff] at hE ⊢
  refine ⟨(hasNoFourPartiteClique_relabelProfile_iff σ E).mpr hE.1, ?_⟩
  intro i j hij u
  have hi : ((σ i).symm u).val < 6 ↔ u.val < 6 := by
    simpa using (hpres i ((σ i).symm u)).symm
  have hj : ((σ j).symm u).val < 6 ↔ u.val < 6 := by
    simpa using (hpres j ((σ j).symm u)).symm
  rw [profileRowMissing_relabelProfile_card, profileColMissing_relabelProfile_card]
  refine ⟨fun hu ↦ ⟨((hE.2 i j hij ((σ i).symm u)).1 (hi.mpr hu)).1,
      ((hE.2 i j hij ((σ j).symm u)).1 (hj.mpr hu)).2⟩, ?_⟩
  intro hu
  have hi6 : 6 ≤ ((σ i).symm u).val := by
    have hnot : ¬ ((σ i).symm u).val < 6 := fun h ↦ absurd (hi.mp h) (by omega)
    omega
  have hj6 : 6 ≤ ((σ j).symm u).val := by
    have hnot : ¬ ((σ j).symm u).val < 6 := fun h ↦ absurd (hj.mp h) (by omega)
    omega
  exact ⟨((hE.2 i j hij ((σ i).symm u)).2 hi6).1,
    ((hE.2 i j hij ((σ j).symm u)).2 hj6).2⟩

end ProfileRelabeling

section MissingPairProfileBridge

/-- The row missing-pair fiber of `missingPairGraph C` equals `missingRightNeighbors C`. -/
theorem profileRowMissing_missingPairGraph (C : Finset (Fin 4 → Fin 8)) (i j : Fin 4)
    (a : Fin 8) :
    profileRowMissing (missingPairGraph C) i j a = missingRightNeighbors C i j a := by
  ext v
  simp only [mem_profileRowMissing_iff, mem_missingRightNeighbors]

/-- The column missing-pair fiber of `missingPairGraph C` equals `missingLeftNeighbors C`. -/
theorem profileColMissing_missingPairGraph (C : Finset (Fin 4 → Fin 8)) (i j : Fin 4)
    (b : Fin 8) :
    profileColMissing (missingPairGraph C) i j b = missingLeftNeighbors C i j b := by
  ext u
  simp only [mem_profileColMissing_iff, mem_missingLeftNeighbors]

/-- The missing-pair graph profile of any radius-`2` cover `C ⊆ Fin 4 → Fin 8` has no
four-partite clique. -/
theorem hasNoFourPartiteClique_missingPairGraph {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) :
    HasNoFourPartiteClique (missingPairGraph C) := by
  rw [hasNoFourPartiteClique_iff]
  exact no_missingPair_four_clique_of_cover hcov

end MissingPairProfileBridge

section TwentyTwoWordClassifier

private lemma card_subtype_lt_six :
    Fintype.card { u : Fin 8 // u.val < 6 } = 6 := by
  decide

private lemma card_subtype_not_lt_six :
    Fintype.card { u : Fin 8 // ¬ u.val < 6 } = 2 := by
  decide

private lemma subtypeCongr_prop_iff {α : Type*} {p q : α → Prop}
    [DecidablePred p] [DecidablePred q]
    (e : { x // p x } ≃ { x // q x }) (f : { x // ¬ p x } ≃ { x // ¬ q x }) (x : α) :
    q (Equiv.subtypeCongr e f x) ↔ p x := by
  by_cases hx : p x
  · simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact ⟨fun _ ↦ hx, fun _ ↦ (e ⟨x, hx⟩).2⟩
  · simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact ⟨fun hq ↦ absurd hq (f ⟨x, hx⟩).2, fun hpx ↦ absurd hpx hx⟩

private noncomputable def excessRelabelPerm {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card = 22)
    (i : Fin 4) : Equiv.Perm (Fin 8) :=
  let p : Fin 8 → Prop := fun a ↦ fiberExcess C i a = 1
  let q : Fin 8 → Prop := fun u ↦ u.val < 6
  have hp1 : Fintype.card { a : Fin 8 // p a } = 6 := by
    rw [Fintype.card_subtype]
    exact card_filter_fiberExcess_eq_one_of_cover_card_eq_twenty_two hcov hcard i
  have hp0 : Fintype.card { a : Fin 8 // ¬ p a } = 2 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun a : Fin 8 ↦ ¬ p a) =
        Finset.univ.filter fun a : Fin 8 ↦ fiberExcess C i a = 0 := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
      rcases fiberExcess_eq_zero_or_one_of_cover_card_eq_twenty_two hcov hcard i a with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hfilt]
    exact card_filter_fiberExcess_eq_zero_of_cover_card_eq_twenty_two hcov hcard i
  let e : { a : Fin 8 // p a } ≃ { u : Fin 8 // q u } :=
    Fintype.equivOfCardEq (hp1.trans card_subtype_lt_six.symm)
  let f : { a : Fin 8 // ¬ p a } ≃ { u : Fin 8 // ¬ q u } :=
    Fintype.equivOfCardEq (hp0.trans card_subtype_not_lt_six.symm)
  Equiv.subtypeCongr e f

private lemma excessRelabelPerm_lt_six_iff {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card = 22)
    (i : Fin 4) (a : Fin 8) :
    (excessRelabelPerm hcov hcard i a).val < 6 ↔ fiberExcess C i a = 1 := by
  dsimp only [excessRelabelPerm]
  exact subtypeCongr_prop_iff (p := fun b : Fin 8 ↦ fiberExcess C i b = 1)
    (q := fun u : Fin 8 ↦ u.val < 6) _ _ a

private lemma symm_excessRelabelPerm_eq_zero_of_six_le {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card = 22)
    (i : Fin 4) {u : Fin 8} (hu : 6 ≤ u.val) :
    fiberExcess C i ((excessRelabelPerm hcov hcard i).symm u) = 0 := by
  have hnot1 : fiberExcess C i ((excessRelabelPerm hcov hcard i).symm u) ≠ 1 := by
    intro h1
    have hlt := (excessRelabelPerm_lt_six_iff hcov hcard i
      ((excessRelabelPerm hcov hcard i).symm u)).mpr h1
    rw [Equiv.apply_symm_apply] at hlt
    omega
  rcases fiberExcess_eq_zero_or_one_of_cover_card_eq_twenty_two hcov hcard i
      ((excessRelabelPerm hcov hcard i).symm u) with h0 | h1
  · exact h0
  · exact absurd h1 hnot1

/-- Canonical balanced lower-profile relabeling for any `22`-word radius-`2` cover `C ⊆ Fin 4 →
Fin 8`: permuting the six excess-`1` symbols to `{0, 1, 2, 3, 4, 5}` and the two excess-`0`
symbols to `{6, 7}` in each coordinate puts `missingPairGraph C` into
`IsCanonicalBalancedLowerProfile` form. -/
theorem exists_relabel_isCanonicalBalancedLowerProfile_of_cover_card_eq_twenty_two
    {C : Finset (Fin 4 → Fin 8)} (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2)
    (hcard : C.card = 22) :
    ∃ τ : Fin 4 → Equiv.Perm (Fin 8),
      IsCanonicalBalancedLowerProfile (relabelProfile τ (missingPairGraph C)) := by
  let τ : Fin 4 → Equiv.Perm (Fin 8) := fun i ↦ excessRelabelPerm hcov hcard i
  refine ⟨τ, ?_⟩
  rw [isCanonicalBalancedLowerProfile_iff]
  refine ⟨(hasNoFourPartiteClique_relabelProfile_iff τ (missingPairGraph C)).mpr
      (hasNoFourPartiteClique_missingPairGraph hcov), ?_⟩
  intro i j _hij u
  rw [profileRowMissing_relabelProfile_card, profileColMissing_relabelProfile_card,
    profileRowMissing_missingPairGraph, profileColMissing_missingPairGraph]
  refine ⟨fun _ ↦ ⟨five_le_card_missingRightNeighbors_of_cover_card_eq_twenty_two
        hcov hcard i j ((τ i).symm u),
      five_le_card_missingLeftNeighbors_of_cover_card_eq_twenty_two
        hcov hcard i j ((τ j).symm u)⟩, ?_⟩
  intro hu
  have hi0 : fiberExcess C i ((τ i).symm u) = 0 :=
    symm_excessRelabelPerm_eq_zero_of_six_le hcov hcard i hu
  have hj0 : fiberExcess C j ((τ j).symm u) = 0 :=
    symm_excessRelabelPerm_eq_zero_of_six_le hcov hcard j hu
  exact ⟨six_le_card_missingRightNeighbors_of_fiberExcess_eq_zero hcov hcard hi0 j,
    six_le_card_missingLeftNeighbors_of_fiberExcess_eq_zero hcov hcard hj0 i⟩

private lemma lt_six_of_not_mem_six_seven (u : Fin 8)
    (hu : u ∉ ({6, 7} : Finset (Fin 8))) : u.val < 6 := by
  revert u hu
  decide

private lemma mem_three_four_five_of_lt_six_not_mem (u : Fin 8) (h6 : u.val < 6)
    (hu : u ∉ ({0, 1, 2} : Finset (Fin 8))) : u ∈ ({3, 4, 5} : Finset (Fin 8)) := by
  revert u h6 hu
  decide

private lemma not_lt_six_mem_six_seven (u : Fin 8)
    (hu : u ∈ ({6, 7} : Finset (Fin 8))) : ¬ u.val < 6 := by
  revert u hu
  decide

private noncomputable def alignHighSubPerm {B : Fin 3 → Finset (Fin 8)}
    (hB : IsThreeThreeTwoBlockPartition B) (hBL : B 2 = {6, 7}) :
    Equiv.Perm { u : Fin 8 // u.val < 6 } :=
  let H := { u : Fin 8 // u.val < 6 }
  let p : H → Prop := fun x ↦ x.1 ∈ B 0
  let q : H → Prop := fun x ↦ x.1 ∈ ({0, 1, 2} : Finset (Fin 8))
  have hB_unfold := isThreeThreeTwoBlockPartition_iff.mp hB
  have h0_lt : ∀ {u : Fin 8}, u ∈ B 0 → u.val < 6 := by
    intro u hu
    have hdisj : Disjoint (B 0) (B 2) :=
      hB_unfold.1 (Set.mem_univ 0) (Set.mem_univ 2) (by decide)
    have hnot2 : u ∉ ({6, 7} : Finset (Fin 8)) := by
      rw [← hBL]
      exact Finset.disjoint_left.mp hdisj hu
    exact lt_six_of_not_mem_six_seven u hnot2
  have hp_card : Fintype.card { x : H // p x } = 3 := by
    have e0 : { x : H // p x } ≃ { u : Fin 8 // u ∈ B 0 } :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun u ↦ ⟨⟨u.1, h0_lt u.2⟩, u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e0, Fintype.card_coe]
    exact hB_unfold.2.2.1
  have hp_compl_card : Fintype.card { x : H // ¬ p x } = 3 := by
    have hsum := Fintype.card_subtype_compl p
    rw [hp_card, card_subtype_lt_six] at hsum
    exact hsum
  have hq_card : Fintype.card { x : H // q x } = 3 := by decide
  have hq_compl_card : Fintype.card { x : H // ¬ q x } = 3 := by decide
  let e : { x : H // p x } ≃ { x : H // q x } :=
    Fintype.equivOfCardEq (hp_card.trans hq_card.symm)
  let f : { x : H // ¬ p x } ≃ { x : H // ¬ q x } :=
    Fintype.equivOfCardEq (hp_compl_card.trans hq_compl_card.symm)
  Equiv.subtypeCongr e f

private noncomputable def alignThreeThreeTwoPerm {B : Fin 3 → Finset (Fin 8)}
    (hB : IsThreeThreeTwoBlockPartition B) (hBL : B 2 = {6, 7}) : Equiv.Perm (Fin 8) :=
  Equiv.Perm.subtypeCongr (alignHighSubPerm hB hBL)
    (Equiv.refl { u : Fin 8 // ¬ u.val < 6 })

private lemma alignThreeThreeTwoPerm_lt_six_iff {B : Fin 3 → Finset (Fin 8)}
    (hB : IsThreeThreeTwoBlockPartition B) (hBL : B 2 = {6, 7}) (u : Fin 8) :
    (alignThreeThreeTwoPerm hB hBL u).val < 6 ↔ u.val < 6 := by
  by_cases hu : u.val < 6
  · simp only [hu, iff_true]
    rw [alignThreeThreeTwoPerm, Equiv.Perm.subtypeCongr.left_apply (a := u) _ _ hu]
    exact (alignHighSubPerm hB hBL ⟨u, hu⟩).2
  · simp only [hu, iff_false]
    rw [alignThreeThreeTwoPerm, Equiv.Perm.subtypeCongr.right_apply (a := u) _ _ hu]
    exact hu

private lemma image_alignThreeThreeTwoPerm {B : Fin 3 → Finset (Fin 8)}
    (hB : IsThreeThreeTwoBlockPartition B) (hBL : B 2 = {6, 7}) (r : Fin 3) :
    (B r).image (alignThreeThreeTwoPerm hB hBL) = canonicalThreeThreeTwoBlocks r := by
  have hB_unfold := isThreeThreeTwoBlockPartition_iff.mp hB
  fin_cases r <;> dsimp
  · rw [canonicalThreeThreeTwoBlocks_def]
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have hdisj : Disjoint (B 0) (B 2) :=
        hB_unfold.1 (Set.mem_univ 0) (Set.mem_univ 2) (by decide)
      have hu6 : u.val < 6 := lt_six_of_not_mem_six_seven u
        (hBL ▸ Finset.disjoint_left.mp hdisj hu)
      rw [alignThreeThreeTwoPerm, Equiv.Perm.subtypeCongr.left_apply (a := u) _ _ hu6]
      dsimp only [alignHighSubPerm]
      exact (subtypeCongr_prop_iff
        (p := fun x : { w : Fin 8 // w.val < 6 } ↦ x.1 ∈ B 0)
        (q := fun x : { w : Fin 8 // w.val < 6 } ↦ x.1 ∈ ({0, 1, 2} : Finset (Fin 8)))
        _ _ ⟨u, hu6⟩).mpr hu
    · rw [Finset.card_image_of_injective _ (alignThreeThreeTwoPerm hB hBL).injective,
        hB_unfold.2.2.1]
      decide
  · rw [canonicalThreeThreeTwoBlocks_def]
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have hdisj12 : Disjoint (B 1) (B 2) :=
        hB_unfold.1 (Set.mem_univ 1) (Set.mem_univ 2) (by decide)
      have hdisj01 : Disjoint (B 0) (B 1) :=
        hB_unfold.1 (Set.mem_univ 0) (Set.mem_univ 1) (by decide)
      have hu6 : u.val < 6 := lt_six_of_not_mem_six_seven u
        (hBL ▸ Finset.disjoint_left.mp hdisj12 hu)
      have hu_not0 : u ∉ B 0 := Finset.disjoint_left.mp hdisj01.symm hu
      have hnot012 : alignThreeThreeTwoPerm hB hBL u ∉ ({0, 1, 2} : Finset (Fin 8)) := by
        rw [alignThreeThreeTwoPerm, Equiv.Perm.subtypeCongr.left_apply (a := u) _ _ hu6]
        intro hmem
        dsimp only [alignHighSubPerm] at hmem
        exact hu_not0 ((subtypeCongr_prop_iff
          (p := fun x : { w : Fin 8 // w.val < 6 } ↦ x.1 ∈ B 0)
          (q := fun x : { w : Fin 8 // w.val < 6 } ↦ x.1 ∈ ({0, 1, 2} : Finset (Fin 8)))
          _ _ ⟨u, hu6⟩).mp hmem)
      have hv6 : (alignThreeThreeTwoPerm hB hBL u).val < 6 :=
        (alignThreeThreeTwoPerm_lt_six_iff hB hBL u).mpr hu6
      exact mem_three_four_five_of_lt_six_not_mem _ hv6 hnot012
    · rw [Finset.card_image_of_injective _ (alignThreeThreeTwoPerm hB hBL).injective,
        hB_unfold.2.2.2.1]
      decide
  · rw [canonicalThreeThreeTwoBlocks_def, hBL]
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [alignThreeThreeTwoPerm,
        Equiv.Perm.subtypeCongr.right_apply (a := u) _ _ (not_lt_six_mem_six_seven u hu)]
      exact hu
    · intro hv
      refine ⟨v, hv, ?_⟩
      rw [alignThreeThreeTwoPerm,
        Equiv.Perm.subtypeCongr.right_apply (a := v) _ _ (not_lt_six_mem_six_seven v hv)]
      rfl

private lemma image_symm_canonicalThreeThreeTwoBlocks {B : Fin 3 → Finset (Fin 8)}
    (hB : IsThreeThreeTwoBlockPartition B) (hBL : B 2 = {6, 7}) (r : Fin 3) :
    (canonicalThreeThreeTwoBlocks r).image (alignThreeThreeTwoPerm hB hBL).symm = B r := by
  rw [← image_alignThreeThreeTwoPerm hB hBL r, Finset.image_image]
  ext u
  simp

/-- Certificate A alignment for a `22`-word cover: there is a coordinatewise alphabet relabeling
`τ` putting `missingPairGraph C` into canonical balanced lower-profile form such that coordinate
pair `(0, 1)` equals the cross-block graph of `canonicalThreeThreeTwoBlocks`. -/
theorem exists_relabel_canonical_e01_crossBlock_of_cover_card_eq_twenty_two
    {C : Finset (Fin 4 → Fin 8)} (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2)
    (hcard : C.card = 22) :
    ∃ τ : Fin 4 → Equiv.Perm (Fin 8),
      IsCanonicalBalancedLowerProfile (relabelProfile τ (missingPairGraph C)) ∧
      IsCrossBlockEdge canonicalThreeThreeTwoBlocks canonicalThreeThreeTwoBlocks
        (relabelProfile τ (missingPairGraph C) 0 1) := by
  obtain ⟨τ₁, hE₁⟩ :=
    exists_relabel_isCanonicalBalancedLowerProfile_of_cover_card_eq_twenty_two hcov hcard
  obtain ⟨B₀, B₁, hB₀, hB₁, hB₀L, hB₁L, hE01⟩ :=
    canonicalBalancedLowerProfile_e01_crossBlock hE₁
  let σ : Fin 4 → Equiv.Perm (Fin 8) := fun i ↦
    match i with
    | 0 => alignThreeThreeTwoPerm hB₀ hB₀L
    | 1 => alignThreeThreeTwoPerm hB₁ hB₁L
    | _ => Equiv.refl (Fin 8)
  let τ : Fin 4 → Equiv.Perm (Fin 8) := fun i ↦ (τ₁ i).trans (σ i)
  have hrel : relabelProfile τ (missingPairGraph C) =
      relabelProfile σ (relabelProfile τ₁ (missingPairGraph C)) :=
    (relabelProfile_relabelProfile τ₁ σ (missingPairGraph C)).symm
  have hpres : ∀ i : Fin 4, ∀ u : Fin 8, (σ i u).val < 6 ↔ u.val < 6 := by
    intro i u
    fin_cases i
    · exact alignThreeThreeTwoPerm_lt_six_iff hB₀ hB₀L u
    · exact alignThreeThreeTwoPerm_lt_six_iff hB₁ hB₁L u
    · simp [σ]
    · simp [σ]
  refine ⟨τ, ?_, ?_⟩
  · rw [hrel]
    exact isCanonicalBalancedLowerProfile_relabel_of_lt_six hE₁ σ hpres
  · rw [hrel, isCrossBlockEdge_relabel_iff]
    have hfun0 : (fun r ↦ (canonicalThreeThreeTwoBlocks r).image (σ 0).symm) = B₀ := by
      funext r
      exact image_symm_canonicalThreeThreeTwoBlocks hB₀ hB₀L r
    have hfun1 : (fun s ↦ (canonicalThreeThreeTwoBlocks s).image (σ 1).symm) = B₁ := by
      funext s
      exact image_symm_canonicalThreeThreeTwoBlocks hB₁ hB₁L s
    rw [hfun0, hfun1]
    exact hE01

/-- Certificate A + coordinatewise alignment + Certificate B for a `22`-word cover: after a
coordinatewise alphabet relabeling `τ`, `relabelProfile τ (missingPairGraph C)` is a canonical
balanced lower profile admitting a common `3+3+2` block system `B` aligned with
`canonicalThreeThreeTwoBlocks` on coordinates `0` and `1` and with low block `{6, 7}`. -/
theorem exists_relabel_canonical_e01_aligned_of_cover_card_eq_twenty_two
    {C : Finset (Fin 4 → Fin 8)} (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2)
    (hcard : C.card = 22) :
    ∃ (τ : Fin 4 → Equiv.Perm (Fin 8)) (B : Fin 4 → Fin 3 → Finset (Fin 8)),
      IsCanonicalBalancedLowerProfile (relabelProfile τ (missingPairGraph C)) ∧
      HasCommonThreeThreeTwoBlocks (relabelProfile τ (missingPairGraph C)) B ∧
      B 0 = canonicalThreeThreeTwoBlocks ∧
      B 1 = canonicalThreeThreeTwoBlocks ∧
      HasLowBlockTwo B := by
  obtain ⟨τ, hcan, h01⟩ :=
    exists_relabel_canonical_e01_crossBlock_of_cover_card_eq_twenty_two hcov hcard
  obtain ⟨B, hB, hB0, hB1, hL⟩ := canonicalBalancedLowerProfile_e01_fixed_aligned hcan h01
  exact ⟨τ, B, hcan, hB, hB0, hB1, hL⟩

/-- Relabeled `22`-word profile classifier: every `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8`
admits a coordinatewise alphabet relabeling `τ` turning `missingPairGraph C` into a canonical
balanced lower profile with a common `3+3+2` block system `B` having low block `{6, 7}`. -/
theorem exists_relabel_commonThreeThreeTwoBlocks_of_cover_card_eq_twenty_two
    {C : Finset (Fin 4 → Fin 8)} (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2)
    (hcard : C.card = 22) :
    ∃ (τ : Fin 4 → Equiv.Perm (Fin 8)) (B : Fin 4 → Fin 3 → Finset (Fin 8)),
      IsCanonicalBalancedLowerProfile (relabelProfile τ (missingPairGraph C)) ∧
      HasCommonThreeThreeTwoBlocks (relabelProfile τ (missingPairGraph C)) B ∧
      HasLowBlockTwo B := by
  obtain ⟨τ, B, hcan, hB, _, _, hL⟩ :=
    exists_relabel_canonical_e01_aligned_of_cover_card_eq_twenty_two hcov hcard
  exact ⟨τ, B, hcan, hB, hL⟩

/-- Direct un-relabeled `22`-word profile classifier: the missing-pair profile
`missingPairGraph C` of any `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8` admits a common
`3+3+2` block system `A`. -/
theorem exists_commonThreeThreeTwoBlocks_of_cover_card_eq_twenty_two
    {C : Finset (Fin 4 → Fin 8)} (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2)
    (hcard : C.card = 22) :
    ∃ A : Fin 4 → Fin 3 → Finset (Fin 8),
      HasCommonThreeThreeTwoBlocks (missingPairGraph C) A := by
  obtain ⟨τ, B, _, hB, _⟩ :=
    exists_relabel_commonThreeThreeTwoBlocks_of_cover_card_eq_twenty_two hcov hcard
  exact ⟨fun i r ↦ (B i r).image (τ i).symm, hasCommonThreeThreeTwoBlocks_of_relabel hB⟩

end TwentyTwoWordClassifier

end Papers.arxiv_2606_16688
