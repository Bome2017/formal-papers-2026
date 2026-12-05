module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago ${ }^{\text {® }}$, "Optimal
   Lower Bounds for Symmetric Modular Circuits", lipics-icalp-2026-187, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.187. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_187.BinomialPeriod
public import Papers.lipics_icalp_2026_187.CircuitSupports
import Mathlib.Data.Fintype.BigOperators

/-!
# Symmetric Periodicity Arguments and Lower Bounds (Section 3)

Formalizes the combinatorial orbit-sum periodicity lemmas, Lemma 12 (`lemma_12_sym_periodic`),
Corollary 13 (`corollary_13_output_periodic`), Theorem 10 (`theorem_10_sym_support_lower_bound`),
and Corollary 11 (`corollary_11_sym_size_lower_bound`).
-/

namespace Papers.lipics_icalp_2026_187

open scoped BigOperators

public section

section CombinatorialHelpers

theorem exists_perm_fixing_compl_mapping_pair {β : Type*} [Fintype β] [DecidableEq β]
    {W A B A₁ B₁ : Finset β} (hAW : A ⊆ W) (hBW : B ⊆ W) (hA₁ : A₁ ⊆ A) (hB₁ : B₁ ⊆ B)
    (hcard : A.card = B.card) (hcard₁ : A₁.card = B₁.card) :
    ∃ π : Equiv.Perm β, π ∈ pointwiseStab Wᶜ ∧ A.image π = B ∧ A₁.image π = B₁ := by
  have hc₁ : Fintype.card ↥A₁ = Fintype.card ↥B₁ := by simp [hcard₁]
  have hc₂ : Fintype.card ↥(A \ A₁) = Fintype.card ↥(B \ B₁) := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset hA₁, Finset.card_sdiff_of_subset hB₁,
      hcard, hcard₁]
  have hc₃ : Fintype.card ↥(W \ A) = Fintype.card ↥(W \ B) := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset hAW, Finset.card_sdiff_of_subset hBW,
      hcard]
  let e₁ : ↥A₁ ≃ ↥B₁ := Fintype.equivOfCardEq hc₁
  let e₂ : ↥(A \ A₁) ≃ ↥(B \ B₁) := Fintype.equivOfCardEq hc₂
  let e₃ : ↥(W \ A) ≃ ↥(W \ B) := Fintype.equivOfCardEq hc₃
  let toF : β → β := fun x =>
    if hx₁ : x ∈ A₁ then (e₁ ⟨x, hx₁⟩).1
    else if hx₂ : x ∈ A \ A₁ then (e₂ ⟨x, hx₂⟩).1
    else if hx₃ : x ∈ W \ A then (e₃ ⟨x, hx₃⟩).1
    else x
  let invF : β → β := fun y =>
    if hy₁ : y ∈ B₁ then (e₁.symm ⟨y, hy₁⟩).1
    else if hy₂ : y ∈ B \ B₁ then (e₂.symm ⟨y, hy₂⟩).1
    else if hy₃ : y ∈ W \ B then (e₃.symm ⟨y, hy₃⟩).1
    else y
  have hmem_toF_1 : ∀ x (hx₁ : x ∈ A₁), toF x ∈ B₁ := fun x hx₁ => by
    dsimp only [toF]; simp only [hx₁, ↓reduceDIte]; exact (e₁ ⟨x, hx₁⟩).2
  have hmem_toF_2 : ∀ x (hx₁ : x ∉ A₁) (hx₂ : x ∈ A \ A₁), toF x ∈ B \ B₁ := fun x hx₁ hx₂ => by
    dsimp only [toF]; simp only [hx₁, hx₂, ↓reduceDIte]; exact (e₂ ⟨x, hx₂⟩).2
  have hmem_toF_3 : ∀ x (hx₁ : x ∉ A₁) (hx₂ : x ∉ A \ A₁) (hx₃ : x ∈ W \ A), toF x ∈ W \ B :=
    fun x hx₁ hx₂ hx₃ => by
      dsimp only [toF]; simp only [hx₁, hx₂, hx₃, ↓reduceDIte]; exact (e₃ ⟨x, hx₃⟩).2
  have hleft : ∀ x, invF (toF x) = x := by
    intro x
    by_cases hx₁ : x ∈ A₁
    · have hy := hmem_toF_1 x hx₁
      have h1 : toF x = (e₁ ⟨x, hx₁⟩).1 := by dsimp only [toF]; simp [hx₁]
      dsimp only [invF]; simp only [hy, ↓reduceDIte]
      simp [h1]
    · by_cases hx₂ : x ∈ A \ A₁
      · have hy := hmem_toF_2 x hx₁ hx₂
        have hy₁ : toF x ∉ B₁ := (Finset.mem_sdiff.1 hy).2
        have h1 : toF x = (e₂ ⟨x, hx₂⟩).1 := by dsimp only [toF]; simp [hx₁, hx₂]
        dsimp only [invF]
        simp only [hy₁, hy, ↓reduceDIte]
        simp [h1]
      · by_cases hx₃ : x ∈ W \ A
        · have hy := hmem_toF_3 x hx₁ hx₂ hx₃
          have hyA : toF x ∉ B := (Finset.mem_sdiff.1 hy).2
          have hy₁ : toF x ∉ B₁ := fun h => hyA (hB₁ h)
          have hy₂ : toF x ∉ B \ B₁ := fun h => hyA (Finset.mem_sdiff.1 h).1
          have h1 : toF x = (e₃ ⟨x, hx₃⟩).1 := by dsimp only [toF]; simp [hx₁, hx₂, hx₃]
          dsimp only [invF]
          simp only [hy₁, hy₂, hy, ↓reduceDIte]
          simp [h1]
        · have hxW : x ∉ W := fun h => by
            by_cases hxa : x ∈ A
            · exact hx₂ (Finset.mem_sdiff.2 ⟨hxa, hx₁⟩)
            · exact hx₃ (Finset.mem_sdiff.2 ⟨h, hxa⟩)
          have hfx : toF x = x := by dsimp only [toF]; simp [hx₁, hx₂, hx₃]
          have hxB : x ∉ B := fun h => hxW (hBW h)
          have hy₁ : x ∉ B₁ := fun h => hxB (hB₁ h)
          have hy₂ : x ∉ B \ B₁ := fun h => hxB (Finset.mem_sdiff.1 h).1
          have hy₃ : x ∉ W \ B := fun h => hxW (Finset.mem_sdiff.1 h).1
          rw [hfx]; dsimp only [invF]; simp [hy₁, hy₂, hy₃]
  have hmem_invF_1 : ∀ y (hy₁ : y ∈ B₁), invF y ∈ A₁ := fun y hy₁ => by
    dsimp only [invF]; simp only [hy₁, ↓reduceDIte]; exact (e₁.symm ⟨y, hy₁⟩).2
  have hmem_invF_2 : ∀ y (hy₁ : y ∉ B₁) (hy₂ : y ∈ B \ B₁), invF y ∈ A \ A₁ := fun y hy₁ hy₂ => by
    dsimp only [invF]; simp only [hy₁, hy₂, ↓reduceDIte]; exact (e₂.symm ⟨y, hy₂⟩).2
  have hmem_invF_3 : ∀ y (hy₁ : y ∉ B₁) (hy₂ : y ∉ B \ B₁) (hy₃ : y ∈ W \ B), invF y ∈ W \ A :=
    fun y hy₁ hy₂ hy₃ => by
      dsimp only [invF]; simp only [hy₁, hy₂, hy₃, ↓reduceDIte]
      exact (e₃.symm ⟨y, hy₃⟩).2
  have hright : ∀ y, toF (invF y) = y := by
    intro y
    by_cases hy₁ : y ∈ B₁
    · have hx := hmem_invF_1 y hy₁
      have h1 : invF y = (e₁.symm ⟨y, hy₁⟩).1 := by dsimp only [invF]; simp [hy₁]
      dsimp only [toF]; simp only [hx, ↓reduceDIte]
      simp [h1]
    · by_cases hy₂ : y ∈ B \ B₁
      · have hx := hmem_invF_2 y hy₁ hy₂
        have hx₁ : invF y ∉ A₁ := (Finset.mem_sdiff.1 hx).2
        have h1 : invF y = (e₂.symm ⟨y, hy₂⟩).1 := by dsimp only [invF]; simp [hy₁, hy₂]
        dsimp only [toF]; simp only [hx₁, hx, ↓reduceDIte]
        simp [h1]
      · by_cases hy₃ : y ∈ W \ B
        · have hx := hmem_invF_3 y hy₁ hy₂ hy₃
          have hxA : invF y ∉ A := (Finset.mem_sdiff.1 hx).2
          have hx₁ : invF y ∉ A₁ := fun h => hxA (hA₁ h)
          have hx₂ : invF y ∉ A \ A₁ := fun h => hxA (Finset.mem_sdiff.1 h).1
          have h1 : invF y = (e₃.symm ⟨y, hy₃⟩).1 := by dsimp only [invF]; simp [hy₁, hy₂, hy₃]
          dsimp only [toF]; simp only [hx₁, hx₂, hx, ↓reduceDIte]
          simp [h1]
        · have hyW : y ∉ W := fun h => by
            by_cases hyb : y ∈ B
            · exact hy₂ (Finset.mem_sdiff.2 ⟨hyb, hy₁⟩)
            · exact hy₃ (Finset.mem_sdiff.2 ⟨h, hyb⟩)
          have hiy : invF y = y := by dsimp only [invF]; simp [hy₁, hy₂, hy₃]
          have hyA : y ∉ A := fun h => hyW (hAW h)
          have hx₁ : y ∉ A₁ := fun h => hyA (hA₁ h)
          have hx₂ : y ∉ A \ A₁ := fun h => hyA (Finset.mem_sdiff.1 h).1
          have hx₃ : y ∉ W \ A := fun h => hyW (Finset.mem_sdiff.1 h).1
          rw [hiy]; dsimp only [toF]; simp [hx₁, hx₂, hx₃]
  let π : Equiv.Perm β := ⟨toF, invF, hleft, hright⟩
  refine ⟨π, ?_, ?_, ?_⟩
  · rw [mem_pointwiseStab]
    intro x hx
    have hxW : x ∉ W := Finset.mem_compl.1 hx
    have hxA : x ∉ A := fun h => hxW (hAW h)
    have hx₁ : x ∉ A₁ := fun h => hxA (hA₁ h)
    have hx₂ : x ∉ A \ A₁ := fun h => hxA (Finset.mem_sdiff.1 h).1
    have hx₃ : x ∉ W \ A := fun h => hxW (Finset.mem_sdiff.1 h).1
    change toF x = x
    dsimp only [toF]; simp [hx₁, hx₂, hx₃]
  · ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      by_cases hx₁ : x ∈ A₁
      · exact hB₁ (hmem_toF_1 x hx₁)
      · exact (Finset.mem_sdiff.1 (hmem_toF_2 x hx₁ (Finset.mem_sdiff.2 ⟨hxA, hx₁⟩))).1
    · intro hyB
      refine ⟨π⁻¹ y, ?_, π.apply_symm_apply y⟩
      change invF y ∈ A
      by_cases hy₁ : y ∈ B₁
      · exact hA₁ (hmem_invF_1 y hy₁)
      · exact (Finset.mem_sdiff.1 (hmem_invF_2 y hy₁ (Finset.mem_sdiff.2 ⟨hyB, hy₁⟩))).1
  · ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx₁, rfl⟩
      exact hmem_toF_1 x hx₁
    · intro hy₁
      exact ⟨π⁻¹ y, hmem_invF_1 y hy₁, π.apply_symm_apply y⟩

private lemma card_powersetCard_filter_inter_card {β : Type*} [DecidableEq β]
    {W W₁ : Finset β} (hW₁ : W₁ ⊆ W) {t j : ℕ} (hjt : j ≤ t) :
    ((W.powersetCard t).filter fun T => (T ∩ W₁).card = j).card =
      W₁.card.choose j * (W.card - W₁.card).choose (t - j) := by
  let L := (W.powersetCard t).filter fun T => (T ∩ W₁).card = j
  let R := ↥(W₁.powersetCard j) × ↥((W \ W₁).powersetCard (t - j))
  let φ : ↥L → R := fun ⟨T, hT⟩ =>
    have h1 := Finset.mem_filter.1 hT
    have hTW : T ⊆ W := (Finset.mem_powersetCard.1 h1.1).1
    have hTcard : T.card = t := (Finset.mem_powersetCard.1 h1.1).2
    have hdisj : Disjoint (T ∩ W₁) (T \ W₁) := disjoint_inf_sdiff
    have hunion : (T ∩ W₁) ∪ (T \ W₁) = T := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdiff_card : (T \ W₁).card = t - j := by
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, hTcard, h1.2] at hsum
      omega
    (⟨T ∩ W₁, Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, h1.2⟩⟩,
      ⟨T \ W₁, Finset.mem_powersetCard.2
        ⟨Finset.sdiff_subset_sdiff hTW (Finset.Subset.refl _), hdiff_card⟩⟩)
  let ψ : R → ↥L := fun ⟨⟨S₁, hS₁⟩, ⟨S₀, hS₀⟩⟩ =>
    have h1 := Finset.mem_powersetCard.1 hS₁
    have h0 := Finset.mem_powersetCard.1 hS₀
    have hdisj : Disjoint S₁ S₀ :=
      Finset.disjoint_left.2 fun x hx₁ hx₀ => (Finset.mem_sdiff.1 (h0.1 hx₀)).2 (h1.1 hx₁)
    have hsubW : S₁ ∪ S₀ ⊆ W :=
      Finset.union_subset (h1.1.trans hW₁) (h0.1.trans Finset.sdiff_subset)
    have hcard : (S₁ ∪ S₀).card = t := by
      rw [Finset.card_union_of_disjoint hdisj, h1.2, h0.2]
      omega
    have hinter : (S₁ ∪ S₀) ∩ W₁ = S₁ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxW₁⟩
        · exact hx
        · exact absurd hxW₁ (Finset.mem_sdiff.1 (h0.1 hx)).2
      · intro hx
        exact ⟨Or.inl hx, h1.1 hx⟩
    ⟨S₁ ∪ S₀, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hsubW, hcard⟩, by
      rw [hinter, h1.2]⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ heq
      have h1 := congrArg (fun p : R => p.1.1) heq
      have h2 := congrArg (fun p : R => p.2.1) heq
      apply Subtype.ext
      dsimp only [φ] at h1 h2
      have hunion1 : (T₁ ∩ W₁) ∪ (T₁ \ W₁) = T₁ := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hunion2 : (T₂ ∩ W₁) ∪ (T₂ \ W₁) = T₂ := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      dsimp only
      rw [← hunion1, ← hunion2, h1, h2]
    · intro r
      refine ⟨ψ r, ?_⟩
      rcases r with ⟨⟨S₁, hS₁⟩, ⟨S₀, hS₀⟩⟩
      ext : 1
      · refine Subtype.ext ?_
        dsimp only [φ, ψ]
        ext x
        have h0 := (Finset.mem_powersetCard.1 hS₀).1
        have h1 := (Finset.mem_powersetCard.1 hS₁).1
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxW₁⟩
          · exact hx
          · exact absurd hxW₁ (Finset.mem_sdiff.1 (h0 hx)).2
        · intro hx
          exact ⟨Or.inl hx, h1 hx⟩
      · refine Subtype.ext ?_
        dsimp only [φ, ψ]
        ext x
        have h0 := (Finset.mem_powersetCard.1 hS₀).1
        have h1 := (Finset.mem_powersetCard.1 hS₁).1
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxnot⟩
          · exact absurd (h1 hx) hxnot
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, (Finset.mem_sdiff.1 (h0 hx)).2⟩
  have hcard_eq := Fintype.card_congr (Equiv.ofBijective φ hbij)
  dsimp only [L, R] at hcard_eq
  simp only [Fintype.card_coe, Fintype.card_prod, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset hW₁] at hcard_eq
  exact hcard_eq

theorem periodic_orbit_sum_modEq {β : Type*} [DecidableEq β]
    {m s t : ℕ} (hts : t ≤ s) {W W₁ W'₁ : Finset β}
    (hW₁ : W₁ ⊆ W) (hW'₁ : W'₁ ⊆ W) (hw' : W'₁.card = W₁.card + choosePeriod m s)
    {f g : Finset β → ℕ}
    (hf_const : ∀ T₁ ∈ W.powersetCard t, ∀ T₂ ∈ W.powersetCard t,
      (T₁ ∩ W₁).card = (T₂ ∩ W₁).card → f T₁ = f T₂)
    (hg_const : ∀ T'₁ ∈ W.powersetCard t, ∀ T'₂ ∈ W.powersetCard t,
      (T'₁ ∩ W'₁).card = (T'₂ ∩ W'₁).card → g T'₁ = g T'₂)
    (hfg_eq : ∀ T ∈ W.powersetCard t, ∀ T' ∈ W.powersetCard t,
      (T ∩ W₁).card = (T' ∩ W'₁).card → f T = g T') :
    (∑ T ∈ W.powersetCard t, f T) ≡ (∑ T' ∈ W.powersetCard t, g T') [MOD m] := by
  have hfib1 : ∑ T ∈ W.powersetCard t, f T =
      ∑ j ∈ Finset.range (t + 1),
        ∑ T ∈ (W.powersetCard t).filter (fun T => (T ∩ W₁).card = j), f T := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (s := W.powersetCard t) (t := Finset.range (t + 1))
      (g := fun T => (T ∩ W₁).card) (fun T hT => ?_) f
    rw [Finset.mem_range]
    have hcard : (T ∩ W₁).card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
    have ht : T.card = t := (Finset.mem_powersetCard.1 hT).2
    omega
  have hfib2 : ∑ T' ∈ W.powersetCard t, g T' =
      ∑ j ∈ Finset.range (t + 1),
        ∑ T' ∈ (W.powersetCard t).filter (fun T' => (T' ∩ W'₁).card = j), g T' := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (s := W.powersetCard t) (t := Finset.range (t + 1))
      (g := fun T' => (T' ∩ W'₁).card) (fun T' hT' => ?_) g
    rw [Finset.mem_range]
    have hcard : (T' ∩ W'₁).card ≤ T'.card := Finset.card_le_card Finset.inter_subset_left
    have ht : T'.card = t := (Finset.mem_powersetCard.1 hT').2
    omega
  rw [hfib1, hfib2, ← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ZMod.natCast_eq_natCast_iff]
  have hjt : j ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hj_s : j ≤ s := hjt.trans hts
  have htj_s : t - j ≤ s := (Nat.sub_le t j).trans hts
  have hW'_le : W'₁.card ≤ W.card := Finset.card_le_card hW'₁
  have hdiff_eq : W.card - W₁.card = (W.card - W'₁.card) + choosePeriod m s := by omega
  have hmod_count : W'₁.card.choose j * (W.card - W'₁.card).choose (t - j) ≡
      W₁.card.choose j * (W.card - W₁.card).choose (t - j) [MOD m] := by
    have h1 := choose_add_choosePeriod_modEq (m := m) (s := s) hj_s W₁.card
    rw [← hw'] at h1
    have h2 := choose_add_choosePeriod_modEq (m := m) (s := s) htj_s (W.card - W'₁.card)
    rw [← hdiff_eq] at h2
    exact h1.mul h2.symm
  let F₁ := (W.powersetCard t).filter fun T => (T ∩ W₁).card = j
  let F'₁ := (W.powersetCard t).filter fun T' => (T' ∩ W'₁).card = j
  have hF₁_card : F₁.card = W₁.card.choose j * (W.card - W₁.card).choose (t - j) :=
    card_powersetCard_filter_inter_card hW₁ hjt
  have hF'₁_card : F'₁.card = W'₁.card.choose j * (W.card - W'₁.card).choose (t - j) :=
    card_powersetCard_filter_inter_card hW'₁ hjt
  by_cases hne₁ : F₁.Nonempty
  · rcases hne₁ with ⟨T₀, hT₀⟩
    have hT₀_mem := (Finset.mem_filter.1 hT₀).1
    have hT₀_j := (Finset.mem_filter.1 hT₀).2
    have hL : ∑ T ∈ F₁, f T = F₁.card * f T₀ := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun T hT => ?_
      have h1 := Finset.mem_filter.1 hT
      exact hf_const T h1.1 T₀ hT₀_mem (h1.2.trans hT₀_j.symm)
    by_cases hne₂ : F'₁.Nonempty
    · rcases hne₂ with ⟨T'₀, hT'₀⟩
      have hT'₀_mem := (Finset.mem_filter.1 hT'₀).1
      have hT'₀_j := (Finset.mem_filter.1 hT'₀).2
      have hR : ∑ T' ∈ F'₁, g T' = F'₁.card * f T₀ := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun T' hT' => ?_
        have h1 := Finset.mem_filter.1 hT'
        have hgt := hg_const T' h1.1 T'₀ hT'₀_mem (h1.2.trans hT'₀_j.symm)
        exact hgt.trans (hfg_eq T₀ hT₀_mem T'₀ hT'₀_mem (hT₀_j.trans hT'₀_j.symm)).symm
      rw [hL, hR, hF₁_card, hF'₁_card]
      exact hmod_count.symm.mul_right (f T₀)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne₂
      have hR0 : ∑ T' ∈ F'₁, g T' = 0 := by simp [hne₂]
      have hcard'0 : F'₁.card = 0 := by simp [hne₂]
      rw [hF'₁_card] at hcard'0
      rw [hcard'0] at hmod_count
      rw [hL, hR0, hF₁_card]
      simpa using hmod_count.symm.mul_right (f T₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne₁
    have hL0 : ∑ T ∈ F₁, f T = 0 := by simp [hne₁]
    have hcard0 : F₁.card = 0 := by simp [hne₁]
    rw [hF₁_card] at hcard0
    rw [hcard0] at hmod_count
    by_cases hne₂ : F'₁.Nonempty
    · rcases hne₂ with ⟨T'₀, hT'₀⟩
      have hT'₀_mem := (Finset.mem_filter.1 hT'₀).1
      have hT'₀_j := (Finset.mem_filter.1 hT'₀).2
      have hR : ∑ T' ∈ F'₁, g T' = F'₁.card * g T'₀ := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun T' hT' => ?_
        have h1 := Finset.mem_filter.1 hT'
        exact hg_const T' h1.1 T'₀ hT'₀_mem (h1.2.trans hT'₀_j.symm)
      rw [hL0, hR, hF'₁_card]
      simpa using hmod_count.symm.mul_right (g T'₀)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne₂
      change (∑ T ∈ F₁, f T) ≡ (∑ T' ∈ F'₁, g T') [MOD m]
      simp [hne₁, hne₂, Nat.ModEq.rfl]

end CombinatorialHelpers

section SymPeriodicity

/-- Periodicity of a gate on assignments fixing `S` and varying weight on `ι \ S`. -/
@[expose] def gateStabBulletPeriodic {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ModCircuit m ι) (S : Finset ι) (g : Fin C.numGates) (ℓ : ℕ) : Prop :=
  ∀ x y : ι → Bool, (∀ i ∈ S, x i = y i) →
    ((Finset.univ \ S).filter fun i => y i = true).card =
      ((Finset.univ \ S).filter fun i => x i = true).card + ℓ →
    C.evalGate x g = C.evalGate y g

private lemma evalGate_eq_of_eqOn_support {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ModCircuit m ι) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (u : Fin C.numGates) {S_u : Finset ι}
    (hsupp : IsSupport (C.fullGateStab hsym hrig u) S_u)
    {x₁ x₂ : ι → Bool} (heq : ∀ i ∈ S_u, x₁ i = x₂ i)
    (hcard : ((Finset.univ \ S_u).filter fun i => x₁ i = true).card =
      ((Finset.univ \ S_u).filter fun i => x₂ i = true).card) :
    C.evalGate x₁ u = C.evalGate x₂ u := by
  let W := Finset.univ \ S_u
  let A := W.filter fun i => x₁ i = true
  let B := W.filter fun i => x₂ i = true
  obtain ⟨τ, hτ_stab, hτAB, _⟩ := exists_perm_fixing_compl_mapping_pair
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.Subset.refl A) (Finset.Subset.refl B) hcard hcard
  have hτ_pt : τ ∈ pointwiseStab S_u := by
    rw [mem_pointwiseStab]
    intro s hs
    have hs' : s ∈ Wᶜ := by simpa [W] using hs
    exact (mem_pointwiseStab.1 hτ_stab) s hs'
  have hτ_gate : τ ∈ C.fullGateStab hsym hrig u := hsupp hτ_pt
  let fullAut : Equiv.Perm ι →* C.Aut :=
    (C.symAutHom hsym hrig).comp Subgroup.topEquiv.symm.toMonoidHom
  have hfix : (fullAut τ).1 u = u := by
    change τ ∈ (C.gateStab hsym hrig u).map Subgroup.topEquiv.toMonoidHom at hτ_gate
    rw [Subgroup.mem_map_equiv] at hτ_gate
    exact hτ_gate
  have hcomp : (fun i => x₂ (C.actionHom (fullAut τ) i)) = x₁ := by
    have hact : C.actionHom (fullAut τ) = τ := by
      change C.actionHom (C.symAutHom hsym hrig (Subgroup.topEquiv.symm τ)) = τ
      rw [C.actionHom_symAutHom]
      rfl
    rw [hact]
    funext i
    by_cases hi : i ∈ S_u
    · have hτi : τ i = i := (mem_pointwiseStab.1 hτ_pt) i hi
      rw [hτi, heq i hi]
    · have hiW : i ∈ W := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩
      have hτiW : τ i ∈ W := by
        by_contra hnot
        have hmem : τ i ∈ S_u := by simpa [W] using hnot
        have hfix_τ := (mem_pointwiseStab.1 hτ_pt) (τ i) hmem
        exact hi ((τ.injective hfix_τ.symm) ▸ hmem)
      have hmem_iff : i ∈ A ↔ τ i ∈ B := by
        dsimp only [A, B]
        rw [← hτAB, Finset.mem_image]
        exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨j, hj, hj_eq⟩ => (τ.injective hj_eq) ▸ hj⟩
      simp only [A, B, Finset.mem_filter, hiW, hτiW, true_and] at hmem_iff
      exact Bool.eq_iff_iff.2 hmem_iff.symm
  calc C.evalGate x₁ u = C.evalGate (fun i => x₂ (C.actionHom (fullAut τ) i)) u := by rw [hcomp]
    _ = C.evalGate x₂ ((fullAut τ).1 u) := (evalGate_aut_apply C (fullAut τ) x₂ u).symm
    _ = C.evalGate x₂ u := by rw [hfix]

private lemma input_mem_gateSupport {m : ℕ} {ι : Type*} [Fintype ι] (hn2 : 2 ≤ Fintype.card ι)
    (C : ModCircuit m ι) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) (i : ι)
    (hsmall : HasSmallSupport (C.fullGateStab hsym hrig (C.inputGate i))) :
    i ∈ C.gateSupport hsym hrig (C.inputGate i) := by
  classical
  let S := C.gateSupport hsym hrig (C.inputGate i)
  have hsupp : IsSupport (C.fullGateStab hsym hrig (C.inputGate i)) S :=
    minSupport_isSupport hsmall
  have h2S : 2 * S.card < Fintype.card ι := minSupport_card_lt hsmall
  by_contra hi_not
  have hne_exists : ∃ j : ι, j ≠ i ∧ j ∉ S := by
    have hcard : (insert i S).card < Fintype.card ι := by
      rw [Finset.card_insert_of_notMem hi_not]
      change S.card + 1 < Fintype.card ι
      omega
    have hne : (Finset.univ \ insert i S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have huniv : Finset.univ ⊆ insert i S := Finset.sdiff_eq_empty_iff_subset.1 hempty
      have hle := Finset.card_le_card huniv
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨j, hj⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, not_or, true_and] at hj
    exact ⟨j, hj.1, hj.2⟩
  obtain ⟨j, hji, hjS⟩ := hne_exists
  have hswap_pt : Equiv.swap i j ∈ pointwiseStab S := by
    rw [mem_pointwiseStab]
    intro s hs
    have hsi : s ≠ i := fun h => hi_not (by subst h; exact hs)
    have hsj : s ≠ j := fun h => hjS (by subst h; exact hs)
    exact Equiv.swap_apply_of_ne_of_ne hsi hsj
  have hswap_gate := hsupp hswap_pt
  change Equiv.swap i j ∈ (C.gateStab hsym hrig (C.inputGate i)).map Subgroup.topEquiv.toMonoidHom
    at hswap_gate
  rw [Subgroup.mem_map_equiv] at hswap_gate
  let fullAut : Equiv.Perm ι →* C.Aut :=
    (C.symAutHom hsym hrig).comp Subgroup.topEquiv.symm.toMonoidHom
  have hfix : (fullAut (Equiv.swap i j)).1 (C.inputGate i) = C.inputGate i := hswap_gate
  have hact := C.actionHom_inputGate (fullAut (Equiv.swap i j)) i
  have hact_eq : C.actionHom (fullAut (Equiv.swap i j)) = Equiv.swap i j := by
    change C.actionHom (C.symAutHom hsym hrig (Subgroup.topEquiv.symm (Equiv.swap i j))) = _
    rw [C.actionHom_symAutHom]
    rfl
  rw [hact_eq, Equiv.swap_apply_left, hfix] at hact
  exact hji (C.inputGate_injective hact.symm)

theorem filter_true_card_add_of_agree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₁ : Finset ι) {ℓ : ℕ} {x₁ x₂ : ι → Bool} (heq : ∀ i ∈ S₁, x₁ i = x₂ i)
    (htot : (Finset.univ.filter fun i => x₂ i = true).card =
      (Finset.univ.filter fun i => x₁ i = true).card + ℓ) :
    ((Finset.univ \ S₁).filter fun i => x₂ i = true).card =
      ((Finset.univ \ S₁).filter fun i => x₁ i = true).card + ℓ := by
  have hsplit : ∀ (x : ι → Bool),
      (Finset.univ.filter fun i => x i = true).card =
        (S₁.filter fun i => x i = true).card +
          ((Finset.univ \ S₁).filter fun i => x i = true).card := by
    intro x
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, true_and]
      constructor
      · intro hx; by_cases hi : i ∈ S₁ <;> simp [hi, hx]
      · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
    · exact Finset.disjoint_left.2 fun i h1 h2 =>
        (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 h1).1
  have hS_eq : (S₁.filter fun i => x₂ i = true).card = (S₁.filter fun i => x₁ i = true).card := by
    congr 1
    refine Finset.filter_congr fun i hi => ?_
    rw [heq i hi]
  have h1 := hsplit x₁
  have h2 := hsplit x₂
  omega

@[instance_reducible]
private def homMulAction {G α : Type*} [Group G] (φ : G →* Equiv.Perm α) : MulAction G α where
  smul g a := (φ g) a
  one_smul a := by change (φ 1) a = a; simp
  mul_smul g h a := by change (φ (g * h)) a = (φ g) ((φ h) a); simp

/-- **Lemma 12**: In a `Sym_n`-symmetric rigid `MOD_m`-circuit (`n ≥ 2`) where all gate supports
exist and have size `≤ s`, every gate `g` is `Stab•(sup(g))`-periodic with period
`choosePeriod m s`. -/
theorem lemma_12_sym_periodic {m s : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn2 : 2 ≤ Fintype.card ι) (C : ModCircuit m ι) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (hsmall : ∀ v, HasSmallSupport (C.fullGateStab hsym hrig v))
    (hsup : ∀ v, (C.gateSupport hsym hrig v).card ≤ s) (g : Fin C.numGates) :
    gateStabBulletPeriodic C (C.gateSupport hsym hrig g) g (choosePeriod m s) := by
  classical
  let P := choosePeriod m s
  let fullAut : Equiv.Perm ι →* C.Aut :=
    (C.symAutHom hsym hrig).comp Subgroup.topEquiv.symm.toMonoidHom
  have hfull_act : ∀ π : Equiv.Perm ι, C.actionHom (fullAut π) = π := fun π => by
    change C.actionHom (C.symAutHom hsym hrig (Subgroup.topEquiv.symm π)) = π
    rw [C.actionHom_symAutHom]
    rfl
  suffices h : ∀ (r : ℕ) (g : Fin C.numGates), C.rank g ≤ r →
      gateStabBulletPeriodic C (C.gateSupport hsym hrig g) g P from
    h (C.rank g) g le_rfl
  intro r
  induction r with
  | zero =>
    intro g hrank x y heq hcard
    cases hlab : C.label g with
    | input i =>
      have hg_eq : g = C.inputGate i := C.eq_inputGate_of_label hlab
      have hi_mem : i ∈ C.gateSupport hsym hrig g := by
        rw [hg_eq]
        exact input_mem_gateSupport hn2 C hsym hrig i (hsmall (C.inputGate i))
      rw [C.evalGate_input x hlab, C.evalGate_input y hlab, heq i hi_mem]
    | mod R =>
      have hzero : ∀ u, C.wireMult u g = 0 := fun u => by
        by_contra hne
        have hlt := C.rank_lt_of_wire u g (Nat.pos_of_ne_zero hne)
        omega
      rw [C.evalGate_mod x hlab, C.evalGate_mod y hlab]
      simp [hzero]
  | succ r ih =>
    intro g hrank x y heq hcard
    cases hlab : C.label g with
    | input i =>
      have hg_eq : g = C.inputGate i := C.eq_inputGate_of_label hlab
      have hi_mem : i ∈ C.gateSupport hsym hrig g := by
        rw [hg_eq]
        exact input_mem_gateSupport hn2 C hsym hrig i (hsmall (C.inputGate i))
      rw [C.evalGate_input x hlab, C.evalGate_input y hlab, heq i hi_mem]
    | mod R =>
      rw [C.evalGate_mod x hlab, C.evalGate_mod y hlab]
      congr 1; congr 1
      rw [ZMod.natCast_eq_natCast_iff]
      let S_g := C.gateSupport hsym hrig g
      let H := pointwiseStab S_g
      let rel : Setoid (Fin C.numGates) :=
        @MulAction.orbitRel _ _ _
          (homMulAction ((Subgroup.subtype C.Aut).comp (fullAut.comp H.subtype)))
      let Q := Quotient rel
      let : Fintype Q := Fintype.ofFinite Q
      rw [← Finset.sum_fiberwise (f := fun u => C.wireMult u g * if C.evalGate x u then 1 else 0)
        Finset.univ (Quotient.mk rel),
        ← Finset.sum_fiberwise (f := fun u => C.wireMult u g * if C.evalGate y u then 1 else 0)
        Finset.univ (Quotient.mk rel)]
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [ZMod.natCast_eq_natCast_iff]
      let O := Finset.univ.filter fun u : Fin C.numGates => Quotient.mk rel u = q
      let u₀ := Quotient.out q
      have hH_fix_g : ∀ π : H, (fullAut π.1).1 g = g := fun π => by
        have h1 : π.1 ∈ C.fullGateStab hsym hrig g := (minSupport_isSupport (hsmall g)) π.2
        change π.1 ∈ (C.gateStab hsym hrig g).map Subgroup.topEquiv.toMonoidHom at h1
        rw [Subgroup.mem_map_equiv] at h1
        exact h1
      have hO_const_wire : ∀ u ∈ O, C.wireMult u g = C.wireMult u₀ g := fun u hu => by
        have hqu : Quotient.mk rel u = q := (Finset.mem_filter.1 hu).2
        have heq_q : Quotient.mk rel u = Quotient.mk rel u₀ := hqu.trans (Quotient.out_eq q).symm
        obtain ⟨π, hπ⟩ := Quotient.exact heq_q
        change (fullAut π.1).1 u₀ = u at hπ
        conv_lhs => rw [← hπ, ← hH_fix_g π]
        exact (C.mem_Aut.1 (fullAut π.1).2).2.1 u₀ g
      have hsumO : ∀ z : ι → Bool,
          (∑ u ∈ O, C.wireMult u g * if C.evalGate z u then 1 else 0) =
          C.wireMult u₀ g * ∑ u ∈ O, (if C.evalGate z u then 1 else 0) := fun z => by
        calc ∑ u ∈ O, C.wireMult u g * (if C.evalGate z u then 1 else 0)
            = ∑ u ∈ O, C.wireMult u₀ g * (if C.evalGate z u then 1 else 0) :=
              Finset.sum_congr rfl fun u hu => by rw [hO_const_wire u hu]
          _ = C.wireMult u₀ g * ∑ u ∈ O, (if C.evalGate z u then 1 else 0) :=
              (Finset.mul_sum O _ _).symm
      rw [hsumO x, hsumO y]
      by_cases hw0 : C.wireMult u₀ g = 0
      · rw [hw0, zero_mul, zero_mul]
      refine Nat.ModEq.mul_left (C.wireMult u₀ g) ?_
      have hO_rank : ∀ u ∈ O, C.rank u < C.rank g := fun u hu =>
        C.rank_lt_of_wire u g (by rw [hO_const_wire u hu]; exact Nat.pos_of_ne_zero hw0)
      have hO_ih : ∀ u ∈ O, gateStabBulletPeriodic C (C.gateSupport hsym hrig u) u P :=
        fun u hu => ih u (by have := hO_rank u hu; omega)
      let W := Finset.univ \ S_g
      let W₁ := W.filter fun i => x i = true
      let W'₁ := W.filter fun i => y i = true
      have hW₁_sub : W₁ ⊆ W := Finset.filter_subset _ _
      have hW'₁_sub : W'₁ ⊆ W := Finset.filter_subset _ _
      let T₀ := C.gateSupport hsym hrig u₀ \ S_g
      let t := T₀.card
      have hts : t ≤ s := (Finset.card_le_card Finset.sdiff_subset).trans (hsup u₀)
      have hO_card_T : ∀ u ∈ O, (C.gateSupport hsym hrig u \ S_g).card = t := fun u hu => by
        have hqu : Quotient.mk rel u = q := (Finset.mem_filter.1 hu).2
        have heq_q : Quotient.mk rel u = Quotient.mk rel u₀ := hqu.trans (Quotient.out_eq q).symm
        obtain ⟨π, hπ⟩ := Quotient.exact heq_q
        have hu_eq : u = (fullAut π.1).1 u₀ := hπ.symm
        have hsupp_act : C.gateSupport hsym hrig u = (C.gateSupport hsym hrig u₀).image π.1 := by
          rw [hu_eq]
          exact lemma_7_gateSupport_act C hsym hrig π.1 u₀ (hsmall u₀)
        have hdiff_act : C.gateSupport hsym hrig u \ S_g = T₀.image π.1 := by
          rw [hsupp_act]
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_image, T₀]
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, hvS⟩
            refine ⟨w, ⟨hw, ?_⟩, rfl⟩
            intro hwS
            have hpw : π.1 w = w := (mem_pointwiseStab.1 π.2) w hwS
            exact hvS (by rw [hpw]; exact hwS)
          · rintro ⟨w, ⟨hw, hwS⟩, rfl⟩
            refine ⟨⟨w, hw, rfl⟩, ?_⟩
            intro hpwS
            have hinv_mem : π.1⁻¹ ∈ H := H.inv_mem π.2
            have hfix_inv : π.1⁻¹ (π.1 w) = π.1 w := (mem_pointwiseStab.1 hinv_mem) (π.1 w) hpwS
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hfix_inv
            exact hwS (by rw [hfix_inv]; exact hpwS)
        rw [hdiff_act, Finset.card_image_of_injective _ π.1.injective]
      let f_orb : Finset ι → ℕ := fun T =>
        ∑ u ∈ O.filter (fun u => C.gateSupport hsym hrig u \ S_g = T),
          if C.evalGate x u then 1 else 0
      let g_orb : Finset ι → ℕ := fun T =>
        ∑ u ∈ O.filter (fun u => C.gateSupport hsym hrig u \ S_g = T),
          if C.evalGate y u then 1 else 0
      have hfib_orb : ∀ (z : ι → Bool) (F : Finset ι → ℕ),
          (∀ T, F T = ∑ u ∈ O.filter (fun u => C.gateSupport hsym hrig u \ S_g = T),
            if C.evalGate z u then 1 else 0) →
          (∑ u ∈ O, if C.evalGate z u then 1 else 0) =
            ∑ T ∈ W.powersetCard t, F T := fun z F hF => by
        simp_rw [hF]
        symm
        refine Finset.sum_fiberwise_of_maps_to (s := O) (t := W.powersetCard t)
          (g := fun u => C.gateSupport hsym hrig u \ S_g) (fun u hu => ?_)
          (fun u => if C.evalGate z u then 1 else 0)
        exact Finset.mem_powersetCard.2 ⟨fun v hv => by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, W] at hv ⊢
          exact hv.2, hO_card_T u hu⟩
      rw [hfib_orb x f_orb (fun _ => rfl), hfib_orb y g_orb (fun _ => rfl)]
      have hlift_bij : ∀ (z₁ z₂ : ι → Bool) (T₁ T₂ : Finset ι) (π : Equiv.Perm ι),
          π ∈ H → T₁.image π = T₂ →
          (∀ u ∈ O, C.gateSupport hsym hrig u \ S_g = T₁ →
            C.evalGate z₁ u = C.evalGate z₂ ((fullAut π).1 u)) →
          (∑ u ∈ O.filter (fun u => C.gateSupport hsym hrig u \ S_g = T₁),
            if C.evalGate z₁ u then 1 else 0) =
          (∑ v ∈ O.filter (fun v => C.gateSupport hsym hrig v \ S_g = T₂),
            if C.evalGate z₂ v then 1 else 0) := by
        intro z₁ z₂ T₁ T₂ π hπH hπT hev
        refine Finset.sum_bij (fun u _ => (fullAut π).1 u) ?_ ?_ ?_ ?_
        · intro u hu
          have h1 := Finset.mem_filter.1 hu
          have huO : u ∈ O := h1.1
          have hqu : Quotient.mk rel u = q := (Finset.mem_filter.1 huO).2
          have hmemO : (fullAut π).1 u ∈ O := by
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rw [← hqu]
            exact @Quotient.sound _ rel _ _ ⟨⟨π, hπH⟩, rfl⟩
          refine Finset.mem_filter.2 ⟨hmemO, ?_⟩
          have hdiff : C.gateSupport hsym hrig ((fullAut π).1 u) \ S_g =
              (C.gateSupport hsym hrig u \ S_g).image π := by
            change C.gateSupport hsym hrig ((C.symAutHom hsym hrig (Subgroup.topEquiv.symm π)).1 u)
              \ S_g = _
            rw [lemma_7_gateSupport_act C hsym hrig π u (hsmall u)]
            ext w
            simp only [Finset.mem_sdiff, Finset.mem_image]
            constructor
            · rintro ⟨⟨v, hv, rfl⟩, hwS⟩
              refine ⟨v, ⟨hv, fun hvS => hwS (by rw [(mem_pointwiseStab.1 hπH) v hvS]; exact hvS)⟩,
                rfl⟩
            · rintro ⟨v, ⟨hv, hvS⟩, rfl⟩
              refine ⟨⟨v, hv, rfl⟩, fun hpvS => ?_⟩
              have hinv_mem : π⁻¹ ∈ H := H.inv_mem hπH
              have hfix_inv := (mem_pointwiseStab.1 hinv_mem) (π v) hpvS
              rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hfix_inv
              exact hvS (by rw [hfix_inv]; exact hpvS)
          rw [hdiff, h1.2, hπT]
        · intro u₁ _ u₂ _ h
          exact (fullAut π).1.injective h
        · intro v hv
          have h1 := Finset.mem_filter.1 hv
          have hvO : v ∈ O := h1.1
          have hqv : Quotient.mk rel v = q := (Finset.mem_filter.1 hvO).2
          let u := (fullAut π⁻¹).1 v
          have huO : u ∈ O := by
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rw [← hqv]
            exact @Quotient.sound _ rel _ _ ⟨⟨π⁻¹, H.inv_mem hπH⟩, rfl⟩
          have hvu : (fullAut π).1 u = v := by
            dsimp only [u]
            rw [← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, ← map_mul, mul_inv_cancel, map_one]
            rfl
          have hdiff : C.gateSupport hsym hrig u \ S_g =
              (C.gateSupport hsym hrig v \ S_g).image (⇑π⁻¹) := by
            dsimp only [u]
            change C.gateSupport hsym hrig
              ((C.symAutHom hsym hrig (Subgroup.topEquiv.symm π⁻¹)).1 v) \ S_g = _
            rw [lemma_7_gateSupport_act C hsym hrig π⁻¹ v (hsmall v)]
            ext w
            simp only [Finset.mem_sdiff, Finset.mem_image]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hwS⟩
              refine ⟨a, ⟨ha, fun haS => hwS (by
                rw [(mem_pointwiseStab.1 (H.inv_mem hπH)) a haS]; exact haS)⟩, rfl⟩
            · rintro ⟨a, ⟨ha, haS⟩, rfl⟩
              refine ⟨⟨a, ha, rfl⟩, fun hpaS => ?_⟩
              have hfix_p := (mem_pointwiseStab.1 hπH) (π⁻¹ a) hpaS
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at hfix_p
              exact haS (by rw [hfix_p]; exact hpaS)
          refine ⟨u, Finset.mem_filter.2 ⟨huO, ?_⟩, hvu⟩
          rw [hdiff, h1.2, ← hπT]
          ext w
          simp only [Finset.mem_image]
          exact ⟨fun ⟨a, ⟨b, hb, hba⟩, haw⟩ => by
              rw [← haw, ← hba, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
              exact hb,
            fun hw => ⟨π w, ⟨w, hw, rfl⟩, by
              rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]⟩⟩
        · intro u hu
          have h1 := Finset.mem_filter.1 hu
          have hev_u := hev u h1.1 h1.2
          simp [hev_u]
      have hagree : ∀ (z₁ z₂ : ι → Bool) (Z₁ Z₂ T₁ T₂ : Finset ι) (π : Equiv.Perm ι),
          (∀ i ∈ S_g, z₁ i = z₂ i) → π ∈ H → T₁ ⊆ W → T₂ ⊆ W →
          Z₁ = (W.filter fun i => z₁ i = true) → Z₂ = (W.filter fun i => z₂ i = true) →
          T₁.image π = T₂ → (T₁ ∩ Z₁).image π = T₂ ∩ Z₂ →
          ∀ (u : Fin C.numGates), C.gateSupport hsym hrig u \ S_g = T₁ →
            ∀ i ∈ C.gateSupport hsym hrig u, z₁ i = z₂ (π i) := by
        intro z₁ z₂ Z₁ Z₂ T₁ T₂ π heqz hπH hT₁W hT₂W hZ₁ hZ₂ hπT hπT₁ u huT i hi
        by_cases hiS : i ∈ S_g
        · rw [(mem_pointwiseStab.1 hπH) i hiS, heqz i hiS]
        · have hiT : i ∈ T₁ := by rw [← huT]; exact Finset.mem_sdiff.2 ⟨hi, hiS⟩
          have hiW : i ∈ W := hT₁W hiT
          have hπiT : π i ∈ T₂ := hπT ▸ Finset.mem_image_of_mem π hiT
          have hπiW : π i ∈ W := hT₂W hπiT
          have hmem_iff : i ∈ T₁ ∩ Z₁ ↔ π i ∈ T₂ ∩ Z₂ := by
            rw [← hπT₁, Finset.mem_image]
            exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨j, hj, hj_eq⟩ => (π.injective hj_eq) ▸ hj⟩
          rw [hZ₁, hZ₂] at hmem_iff
          simp only [Finset.mem_inter, Finset.mem_filter, hiT, hiW, hπiT, hπiW,
            true_and] at hmem_iff
          exact Bool.eq_iff_iff.2 hmem_iff
      refine periodic_orbit_sum_modEq hts hW₁_sub hW'₁_sub hcard ?_ ?_ ?_
      · intro T₁ hT₁ T₂ hT₂ hcard₁₂
        have hT₁W : T₁ ⊆ W := (Finset.mem_powersetCard.1 hT₁).1
        have hT₂W : T₂ ⊆ W := (Finset.mem_powersetCard.1 hT₂).1
        have hT_card : T₁.card = T₂.card :=
          (Finset.mem_powersetCard.1 hT₁).2.trans (Finset.mem_powersetCard.1 hT₂).2.symm
        obtain ⟨π, hπW, hπT, hπT₁⟩ := exists_perm_fixing_compl_mapping_pair hT₁W hT₂W
          Finset.inter_subset_left Finset.inter_subset_left hT_card hcard₁₂
        have hπH : π ∈ H := by
          rw [mem_pointwiseStab]
          intro s hs
          exact (mem_pointwiseStab.1 hπW) s (by simpa [W] using hs)
        refine hlift_bij x x T₁ T₂ π hπH hπT fun u hu huT => ?_
        rw [evalGate_aut_apply, hfull_act]
        have harg := hagree x x W₁ W₁ T₁ T₂ π (fun _ _ => rfl) hπH hT₁W hT₂W rfl rfl hπT hπT₁ u
          huT
        have hsupp_u : IsSupport (C.fullGateStab hsym hrig u) (C.gateSupport hsym hrig u) :=
          minSupport_isSupport (hsmall u)
        refine evalGate_eq_of_eqOn_support C hsym hrig u hsupp_u harg ?_
        have htot : (Finset.univ.filter fun i => x (π i) = true).card =
            (Finset.univ.filter fun i => x i = true).card + 0 := by
          have hbij : (Finset.univ.filter fun i => x (π i) = true).card =
              (Finset.univ.filter fun i => x i = true).card := by
            refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
            · intro i hi; simpa using hi
            · intro i₁ _ i₂ _ h; exact π.injective h
            · intro j hj; exact ⟨π⁻¹ j, by simpa using hj, π.apply_symm_apply j⟩
          omega
        have hres := filter_true_card_add_of_agree (C.gateSupport hsym hrig u)
          (x₁ := x) (x₂ := fun i => x (π i)) harg htot
        omega
      · intro T'₁ hT'₁ T'₂ hT'₂ hcard₁₂
        have hT₁W : T'₁ ⊆ W := (Finset.mem_powersetCard.1 hT'₁).1
        have hT₂W : T'₂ ⊆ W := (Finset.mem_powersetCard.1 hT'₂).1
        have hT_card : T'₁.card = T'₂.card :=
          (Finset.mem_powersetCard.1 hT'₁).2.trans (Finset.mem_powersetCard.1 hT'₂).2.symm
        obtain ⟨π, hπW, hπT, hπT₁⟩ := exists_perm_fixing_compl_mapping_pair hT₁W hT₂W
          Finset.inter_subset_left Finset.inter_subset_left hT_card hcard₁₂
        have hπH : π ∈ H := by
          rw [mem_pointwiseStab]
          intro s hs
          exact (mem_pointwiseStab.1 hπW) s (by simpa [W] using hs)
        refine hlift_bij y y T'₁ T'₂ π hπH hπT fun u hu huT => ?_
        rw [evalGate_aut_apply, hfull_act]
        have harg := hagree y y W'₁ W'₁ T'₁ T'₂ π (fun _ _ => rfl) hπH hT₁W hT₂W rfl rfl hπT
          hπT₁ u huT
        have hsupp_u : IsSupport (C.fullGateStab hsym hrig u) (C.gateSupport hsym hrig u) :=
          minSupport_isSupport (hsmall u)
        refine evalGate_eq_of_eqOn_support C hsym hrig u hsupp_u harg ?_
        have htot : (Finset.univ.filter fun i => y (π i) = true).card =
            (Finset.univ.filter fun i => y i = true).card + 0 := by
          have hbij : (Finset.univ.filter fun i => y (π i) = true).card =
              (Finset.univ.filter fun i => y i = true).card := by
            refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
            · intro i hi; simpa using hi
            · intro i₁ _ i₂ _ h; exact π.injective h
            · intro j hj; exact ⟨π⁻¹ j, by simpa using hj, π.apply_symm_apply j⟩
          omega
        have hres := filter_true_card_add_of_agree (C.gateSupport hsym hrig u)
          (x₁ := y) (x₂ := fun i => y (π i)) harg htot
        omega
      · intro T hT T' hT' hcard_tt'
        have hTW : T ⊆ W := (Finset.mem_powersetCard.1 hT).1
        have hT'W : T' ⊆ W := (Finset.mem_powersetCard.1 hT').1
        have hT_card : T.card = T'.card :=
          (Finset.mem_powersetCard.1 hT).2.trans (Finset.mem_powersetCard.1 hT').2.symm
        obtain ⟨π, hπW, hπT, hπT₁⟩ := exists_perm_fixing_compl_mapping_pair hTW hT'W
          Finset.inter_subset_left Finset.inter_subset_left hT_card hcard_tt'
        have hπH : π ∈ H := by
          rw [mem_pointwiseStab]
          intro s hs
          exact (mem_pointwiseStab.1 hπW) s (by simpa [W] using hs)
        refine hlift_bij x y T T' π hπH hπT fun u hu huT => ?_
        rw [evalGate_aut_apply, hfull_act]
        have harg := hagree x y W₁ W'₁ T T' π heq hπH hTW hT'W rfl rfl hπT hπT₁ u huT
        refine hO_ih u hu x (fun i => y (π i)) harg ?_
        have htot_y : (Finset.univ.filter fun i => y (π i) = true).card =
            (Finset.univ.filter fun i => y i = true).card := by
          refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
          · intro i hi; simpa using hi
          · intro i₁ _ i₂ _ h; exact π.injective h
          · intro j hj; exact ⟨π⁻¹ j, by simpa using hj, π.apply_symm_apply j⟩
        have htot_xy : (Finset.univ.filter fun i => y i = true).card =
            (Finset.univ.filter fun i => x i = true).card + P := by
          have hsplit : ∀ (z : ι → Bool),
              (Finset.univ.filter fun i => z i = true).card =
                (S_g.filter fun i => z i = true).card +
                  ((Finset.univ \ S_g).filter fun i => z i = true).card := by
            intro z
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext i
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff,
                true_and]
              constructor
              · intro hzi; by_cases hi : i ∈ S_g <;> simp [hi, hzi]
              · rintro (⟨_, hzi⟩ | ⟨_, hzi⟩) <;> exact hzi
            · exact Finset.disjoint_left.2 fun i h1 h2 =>
                (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 h1).1
          have hSg : (S_g.filter fun i => y i = true).card =
              (S_g.filter fun i => x i = true).card :=
            congrArg Finset.card (Finset.filter_congr fun i hi => by rw [heq i hi])
          rw [hsplit y, hsplit x, hSg]
          have hc' : ((Finset.univ \ S_g).filter fun i => y i = true).card =
              ((Finset.univ \ S_g).filter fun i => x i = true).card + P := hcard
          omega
        exact filter_true_card_add_of_agree (C.gateSupport hsym hrig u) harg
          (htot_y.trans htot_xy)

/-- Helper: in any `Sym_n`-symmetric rigid circuit, evaluating the output gate depends only on
the Hamming weight of the assignment, and under Lemma 12 is periodic on `{0, ..., n}` with
period `choosePeriod m s` (at most `m * s ^ r`). -/
theorem corollary_13_output_periodic {m s : ℕ} {ι : Type*} [Fintype ι] (hn2 : 2 ≤ Fintype.card ι)
    (C : ModCircuit m ι) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (hsmall : ∀ v, HasSmallSupport (C.fullGateStab hsym hrig v))
    (hsup : ∀ v, (C.gateSupport hsym hrig v).card ≤ s) :
    ∀ x y : ι → Bool, hammingWeight y = hammingWeight x + choosePeriod m s →
      C.eval x = C.eval y := by
  classical
  have hout_supp : C.gateSupport hsym hrig C.outputGate = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have hfull : C.fullGateStab hsym hrig C.outputGate = ⊤ := by
      rw [eq_top_iff]
      intro π _
      change π ∈ (C.gateStab hsym hrig C.outputGate).map Subgroup.topEquiv.toMonoidHom
      rw [Subgroup.mem_map_equiv]
      let fullAut : Equiv.Perm ι →* C.Aut :=
        (C.symAutHom hsym hrig).comp Subgroup.topEquiv.symm.toMonoidHom
      exact (C.mem_Aut.1 (fullAut π).2).1
    have hpt : IsSupport (C.fullGateStab hsym hrig C.outputGate) (∅ : Finset ι) := by
      rw [hfull]
      exact fun _ _ => Subgroup.mem_top _
    have hsub := minSupport_subset hpt (by simp only [Finset.card_empty]; omega)
    exact Finset.notMem_empty i (hsub hi)
  have hper := lemma_12_sym_periodic hn2 C hsym hrig hsmall hsup C.outputGate
  intro x y hw
  refine hper x y (fun i hi => by rw [hout_supp] at hi; exact absurd hi (Finset.notMem_empty i)) ?_
  rw [hout_supp, Finset.sdiff_empty]
  exact hw

/-- **Theorem 10**: Let `m > 0`, `r := m.primeFactors.card`, and `n ≥ 2`. Any `Sym_n`-symmetric
rigid `MOD_m`-circuit whose supports are all bounded by `s` with `choosePeriod m s < n` (in
particular, `s ≥ 1` and `m * s ^ r < n`, i.e., `s < (n / m) ^ (1 / r)`) cannot compute `AND_n`. -/
theorem theorem_10_sym_support_lower_bound {m s : ℕ} {ι : Type*} [Fintype ι]
    (hm : 0 < m) (hn2 : 2 ≤ Fintype.card ι)
    (C : ModCircuit m ι) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (hsmall : ∀ v, HasSmallSupport (C.fullGateStab hsym hrig v))
    (hsup : ∀ v, (C.gateSupport hsym hrig v).card ≤ s)
    (hlt : choosePeriod m s < Fintype.card ι) :
    ¬ C.Computes (andFn : (ι → Bool) → Bool) := by
  classical
  intro hcomp
  let P := choosePeriod m s
  have hPpos : 0 < P := choosePeriod_pos hm s
  have hPle : P ≤ Fintype.card ι := hlt.le
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let x : ι → Bool := fun i => decide (P ≤ (e i).val)
  let y : ι → Bool := fun _ => true
  have hx_w : hammingWeight x = n - P := by
    rw [hammingWeight_eq_card]
    have himg : (Finset.univ.filter fun i => x i = true).card =
        (Finset.univ.filter fun k : Fin n => P ≤ k.val).card := by
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x,
          decide_eq_true_eq] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact e.injective h
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨e.symm k, by simp [x, hk], e.apply_symm_apply k⟩
    rw [himg]
    have hbij : (Finset.univ.filter fun k : Fin n => P ≤ k.val).card = (Finset.Ico P n).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Ico.2 ⟨hk, k.isLt⟩
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro v hv; obtain ⟨hv1, hv2⟩ := Finset.mem_Ico.1 hv
        exact ⟨⟨v, hv2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hy_w : hammingWeight y = n := by
    rw [hammingWeight_eq_card]
    simp [y, n]
  have hwy : hammingWeight y = hammingWeight x + P := by rw [hy_w, hx_w]; omega
  have heval := corollary_13_output_periodic hn2 C hsym hrig hsmall hsup x y hwy
  rw [hcomp x, hcomp y] at heval
  have hand_y : andFn y = true := by simp [andFn, y]
  have hand_x : andFn x = false := by
    rw [andFn, decide_eq_false_iff_not]
    intro hall
    have h0 := hall (e.symm ⟨0, by omega⟩)
    simp only [x, Equiv.apply_symm_apply, decide_eq_true_eq] at h0
    omega
  rw [hand_x, hand_y] at heval
  exact Bool.noConfusion heval

/-- Numeric version of Theorem 10 matching `maxSup(C) < (n / m) ^ (1 / r)`: if `1 ≤ s` and
`m * s ^ m.primeFactors.card < Fintype.card ι`, then `C` cannot compute `AND_n`. -/
theorem theorem_10_sym_pow_lower_bound {m s : ℕ} {ι : Type*} [Fintype ι]
    (hm : 0 < m) (hs1 : 1 ≤ s) (hn2 : 2 ≤ Fintype.card ι)
    (C : ModCircuit m ι) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (hsmall : ∀ v, HasSmallSupport (C.fullGateStab hsym hrig v))
    (hsup : ∀ v, (C.gateSupport hsym hrig v).card ≤ s)
    (hlt : m * s ^ m.primeFactors.card < Fintype.card ι) :
    ¬ C.Computes (andFn : (ι → Bool) → Bool) :=
  theorem_10_sym_support_lower_bound hm hn2 C hsym hrig hsmall hsup
    ((choosePeriod_le_mul_pow hs1).trans_lt hlt)

/-- **Corollary 11**: For `n > 8`, `m > 3`, `1 ≤ k ≤ n / 4`, and `m * (k - 1) ^ r < n`
(in particular `k = ⌊(n / m) ^ (1 / r)⌋`), any `Sym_n`-symmetric rigid `MOD_m`-circuit computing
`AND_n` satisfies `|V(C)| ≥ n.choose k`. -/
theorem corollary_11_sym_size_lower_bound {m k : ℕ} {ι : Type*} [Fintype ι]
    (hm : 0 < m) (hn8 : 8 < Fintype.card ι) (hk1 : 1 ≤ k) (hk4 : 4 * k ≤ Fintype.card ι)
    (hperiod : choosePeriod m (k - 1) < Fintype.card ι)
    (C : ModCircuit m ι) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (hcomp : C.Computes (andFn : (ι → Bool) → Bool)) :
    (Fintype.card ι).choose k ≤ C.numGates := by
  by_contra hlt
  push Not at hlt
  have horb : C.maxOrb hsym hrig < (Fintype.card ι).choose k :=
    (C.maxOrb_le_numGates hsym hrig).trans_lt hlt
  have hsup_all := fun v => lemma_6_part_1 hn8 hk1 hk4 C hsym hrig horb v
  have hsmall : ∀ v, HasSmallSupport (C.fullGateStab hsym hrig v) := fun v => (hsup_all v).2.2
  have hsup : ∀ v, (C.gateSupport hsym hrig v).card ≤ k - 1 := fun v => by
    have hv := (hsup_all v).1
    omega
  exact theorem_10_sym_support_lower_bound hm (by omega) C hsym hrig hsmall hsup hperiod hcomp

end SymPeriodicity

end

end Papers.lipics_icalp_2026_187
