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

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Permutation Group Supports and Nested Symmetric Trees

This module formalizes Section 2.1 of Benedikt Pago's *Optimal Lower Bounds for Symmetric Modular
Circuits* (ICALP 2026):
- Setwise and pointwise stabilisers in `Equiv.Perm α`, and supports of subgroups of `Equiv.Perm α`.
- The Blass–Gurevich–Shelah unique minimal support theorem ([4, Lemma 26]): every subgroup
  `Γ ≤ Equiv.Perm α` admitting a support of size `< |α| / 2` has a unique minimal support
  `minSupport Γ`, which is equivariant under conjugation.
- Nested symmetric trees `TreeLeaves k` / `TreeNode k ℓ`, their automorphism group `treeAut k`,
  sibling blocks `TreeBlock k`, block stabilisers `blockStab B`, the restriction homomorphism
  `blockRestrictHom B`, its canonical section `blockLiftHom B`, and blockwise supports
  `IsBlockSupport` / `minBlockSupport`.
-/

namespace Papers.lipics_icalp_2026_187

public section

section PermSupports

variable {α : Type*}

/-- The setwise stabiliser of `S : Finset α` in `Equiv.Perm α`. -/
@[expose] def setwiseStab (S : Finset α) : Subgroup (Equiv.Perm α) where
  carrier := { π | ∀ a, π a ∈ S ↔ a ∈ S }
  mul_mem' {π₁ π₂} h₁ h₂ a := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact (h₁ (π₂ a)).trans (h₂ a)
  one_mem' _ := Iff.rfl
  inv_mem' {π} h a := by
    have := h (π⁻¹ a)
    simpa using this.symm

/-- The pointwise stabiliser of `S : Finset α` in `Equiv.Perm α`. -/
@[expose] def pointwiseStab (S : Finset α) : Subgroup (Equiv.Perm α) where
  carrier := { π | ∀ a ∈ S, π a = a }
  mul_mem' {π₁ π₂} h₁ h₂ a ha := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, h₂ a ha, h₁ a ha]
  one_mem' _ _ := rfl
  inv_mem' {π} h a ha := by
    have := h a ha
    exact (Equiv.symm_apply_eq π).2 this.symm

theorem mem_setwiseStab {S : Finset α} {π : Equiv.Perm α} :
    π ∈ setwiseStab S ↔ ∀ a, π a ∈ S ↔ a ∈ S := Iff.rfl

theorem mem_pointwiseStab {S : Finset α} {π : Equiv.Perm α} :
    π ∈ pointwiseStab S ↔ ∀ a ∈ S, π a = a := Iff.rfl

theorem pointwiseStab_le_setwiseStab (S : Finset α) :
    pointwiseStab S ≤ setwiseStab S := by
  intro π hπ a
  by_cases ha : a ∈ S
  · rw [hπ a ha]
  · refine ⟨fun hmem => ?_, fun hmem => absurd hmem ha⟩
    have hfix : π (π a) = π a := hπ (π a) hmem
    have heq : π a = a := π.injective hfix
    rwa [heq] at hmem

theorem swap_mem_pointwiseStab [DecidableEq α] {S : Finset α} {a b : α}
    (ha : a ∉ S) (hb : b ∉ S) :
    Equiv.swap a b ∈ pointwiseStab S := by
  intro c hc
  have hca : c ≠ a := fun h => ha (h ▸ hc)
  have hcb : c ≠ b := fun h => hb (h ▸ hc)
  exact Equiv.swap_apply_of_ne_of_ne hca hcb

theorem pointwiseStab_le_of_swap_mem [Finite α] [DecidableEq α]
    {Γ : Subgroup (Equiv.Perm α)} {S : Finset α}
    (hswap : ∀ a b : α, a ∉ S → b ∉ S → Equiv.swap a b ∈ Γ) :
    pointwiseStab S ≤ Γ := by
  have : Fintype α := Fintype.ofFinite α
  intro π hπ
  suffices ∀ n : ℕ, ∀ σ : Equiv.Perm α, σ ∈ pointwiseStab S → σ.support.card ≤ n → σ ∈ Γ from
    this π.support.card π hπ le_rfl
  intro n
  induction n with
  | zero =>
    intro σ _ hcard
    have hsupp : σ.support = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    have h1 : σ = 1 := Equiv.Perm.support_eq_empty_iff.1 hsupp
    rw [h1]
    exact Γ.one_mem
  | succ n ih =>
    intro σ hσ hcard
    by_cases h1 : σ = 1
    · rw [h1]; exact Γ.one_mem
    · have hne : σ.support.Nonempty := by
        rwa [Finset.nonempty_iff_ne_empty, ne_eq, Equiv.Perm.support_eq_empty_iff]
      obtain ⟨a, ha⟩ := hne
      have hσa_ne : σ a ≠ a := Equiv.Perm.mem_support.1 ha
      have ha_notS : a ∉ S := fun hS => hσa_ne (hσ a hS)
      have hσa_notS : σ a ∉ S := fun hS => by
        have hfix := hσ (σ a) hS
        exact hσa_ne (σ.injective hfix)
      let τ : Equiv.Perm α := Equiv.swap a (σ a)
      let σ' : Equiv.Perm α := τ * σ
      have hτ_mem : τ ∈ Γ := hswap a (σ a) ha_notS hσa_notS
      have hσ'_stab : σ' ∈ pointwiseStab S :=
        (pointwiseStab S).mul_mem (swap_mem_pointwiseStab ha_notS hσa_notS) hσ
      have hsub : σ'.support ⊂ σ.support := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨a, ha, ?_⟩
          rw [Equiv.Perm.mem_support, not_not]
          simp [σ', τ]
        · intro x hx
          rw [Equiv.Perm.mem_support] at hx ⊢
          intro hfix
          apply hx
          simp only [σ', Equiv.Perm.coe_mul, Function.comp_apply, hfix]
          have hxa : x ≠ a := fun h => hσa_ne (h ▸ hfix)
          have hxσa : x ≠ σ a := fun h => hσa_ne (σ.injective (by rw [← h, hfix]))
          exact Equiv.swap_apply_of_ne_of_ne hxa hxσa
      have hcard' : σ'.support.card ≤ n := by
        have := Finset.card_lt_card hsub
        omega
      have hσ'_mem : σ' ∈ Γ := ih σ' hσ'_stab hcard'
      have hσ_eq : σ = τ * σ' := by
        simp [σ', τ, ← mul_assoc]
      rw [hσ_eq]
      exact Γ.mul_mem hτ_mem hσ'_mem

/-- `S` is a support of `Γ ≤ Equiv.Perm α` if `pointwiseStab S ≤ Γ`. -/
@[expose] def IsSupport (Γ : Subgroup (Equiv.Perm α)) (S : Finset α) : Prop :=
  pointwiseStab S ≤ Γ

theorem isSupport_mono {Γ : Subgroup (Equiv.Perm α)} {S T : Finset α}
    (hS : IsSupport Γ S) (hST : S ⊆ T) : IsSupport Γ T := by
  intro π hπ
  exact hS (fun a ha => hπ a (hST ha))

theorem isSupport_univ [Fintype α] (Γ : Subgroup (Equiv.Perm α)) : IsSupport Γ Finset.univ := by
  intro π hπ
  have h1 : π = 1 := by
    ext a
    exact hπ a (Finset.mem_univ a)
  rw [h1]
  exact Γ.one_mem

/-- **Support Intersection Lemma** (Blass–Gurevich–Shelah [4, Lemma 26]):
If `S₁` and `S₂` are supports of `Γ` and `|S₁ ∪ S₂| < |α|`, then `S₁ ∩ S₂` is a support of `Γ`. -/
theorem isSupport_inter_of_card_union_lt [Fintype α] [DecidableEq α]
    {Γ : Subgroup (Equiv.Perm α)} {S₁ S₂ : Finset α}
    (h₁ : IsSupport Γ S₁) (h₂ : IsSupport Γ S₂)
    (hlt : (S₁ ∪ S₂).card < Fintype.card α) :
    IsSupport Γ (S₁ ∩ S₂) := by
  refine pointwiseStab_le_of_swap_mem fun a b ha hb => ?_
  by_cases ha1 : a ∈ S₁
  · have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_inter.2 ⟨ha1, h⟩)
    by_cases hb2 : b ∈ S₂
    · have hb1 : b ∉ S₁ := fun h => hb (Finset.mem_inter.2 ⟨h, hb2⟩)
      have hne : (S₁ ∪ S₂)ᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have huniv : S₁ ∪ S₂ = Finset.univ := by
          rw [← Finset.compl_eq_empty_iff]
          exact hemp
        rw [huniv, Finset.card_univ] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨c, hc⟩ := hne
      simp only [Finset.mem_compl, Finset.mem_union, not_or] at hc
      have hbc : Equiv.swap b c ∈ Γ := h₁ (swap_mem_pointwiseStab hb1 hc.1)
      have hac : Equiv.swap a c ∈ Γ := h₂ (swap_mem_pointwiseStab ha2 hc.2)
      have hab_ne : a ≠ b := fun h => hb1 (h ▸ ha1)
      have hac_ne : a ≠ c := fun h => hc.1 (h ▸ ha1)
      have hbc_ne : b ≠ c := fun h => hc.2 (h ▸ hb2)
      have heq : Equiv.swap a b = Equiv.swap a c * Equiv.swap b c * Equiv.swap a c := by
        ext x
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
        split_ifs <;> simp_all
      rw [heq]
      exact Γ.mul_mem (Γ.mul_mem hac hbc) hac
    · exact h₂ (swap_mem_pointwiseStab ha2 hb2)
  · by_cases hb1 : b ∈ S₁
    · have hb2 : b ∉ S₂ := fun h => hb (Finset.mem_inter.2 ⟨hb1, h⟩)
      by_cases ha2 : a ∈ S₂
      · have hne : (S₁ ∪ S₂)ᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have huniv : S₁ ∪ S₂ = Finset.univ := by
            rw [← Finset.compl_eq_empty_iff]
            exact hemp
          rw [huniv, Finset.card_univ] at hlt
          exact lt_irrefl _ hlt
        obtain ⟨c, hc⟩ := hne
        simp only [Finset.mem_compl, Finset.mem_union, not_or] at hc
        have hac : Equiv.swap a c ∈ Γ := h₁ (swap_mem_pointwiseStab ha1 hc.1)
        have hbc : Equiv.swap b c ∈ Γ := h₂ (swap_mem_pointwiseStab hb2 hc.2)
        have hab_ne : a ≠ b := fun h => ha1 (h ▸ hb1)
        have hac_ne : a ≠ c := fun h => hc.2 (h ▸ ha2)
        have hbc_ne : b ≠ c := fun h => hc.1 (h ▸ hb1)
        have heq : Equiv.swap a b = Equiv.swap b c * Equiv.swap a c * Equiv.swap b c := by
          ext x
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
          split_ifs <;> simp_all
        rw [heq]
        exact Γ.mul_mem (Γ.mul_mem hbc hac) hbc
      · exact h₂ (swap_mem_pointwiseStab ha2 hb2)
    · exact h₁ (swap_mem_pointwiseStab ha1 hb1)

/-- A subgroup `Γ ≤ Equiv.Perm α` has a small support if it admits a support of size `< |α| / 2`. -/
@[expose] def HasSmallSupport [Fintype α] (Γ : Subgroup (Equiv.Perm α)) : Prop :=
  ∃ S : Finset α, IsSupport Γ S ∧ 2 * S.card < Fintype.card α

/-- The canonical minimal support of `Γ`, defined as the intersection of all supports of size
strictly less than `|α| / 2` (or `Finset.univ` if none exists). -/
noncomputable def minSupport [Fintype α] (Γ : Subgroup (Equiv.Perm α)) : Finset α := by
  classical
  exact (Finset.univ.powerset.filter fun S => IsSupport Γ S ∧ 2 * S.card < Fintype.card α).inf id

private lemma isSupport_finset_inf [Fintype α] [DecidableEq α]
    {Γ : Subgroup (Equiv.Perm α)} {F : Finset (Finset α)}
    (hF : F.Nonempty) (hmem : ∀ S ∈ F, IsSupport Γ S ∧ 2 * S.card < Fintype.card α) :
    IsSupport Γ (F.inf id) ∧ 2 * (F.inf id).card < Fintype.card α := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton S =>
    simpa using hmem S (Finset.mem_singleton_self S)
  | cons S F hSF hFne ih =>
    have hS := hmem S (Finset.mem_cons_self S F)
    have hrest := ih (fun T hT => hmem T (Finset.mem_cons_of_mem hT))
    rw [Finset.inf_cons]
    dsimp only [id_eq]
    have hunion : (S ∪ F.inf id).card < Fintype.card α := by
      have h1 := Finset.card_union_le S (F.inf id)
      omega
    refine ⟨isSupport_inter_of_card_union_lt hS.1 hrest.1 hunion, ?_⟩
    have hinter : (S ∩ F.inf id).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    omega

theorem minSupport_isSupport [Fintype α] {Γ : Subgroup (Equiv.Perm α)} (h : HasSmallSupport Γ) :
    IsSupport Γ (minSupport Γ) := by
  classical
  obtain ⟨S, hS, hcard⟩ := h
  unfold minSupport
  have hne : (Finset.univ.powerset.filter fun T : Finset α =>
      IsSupport Γ T ∧ 2 * T.card < Fintype.card α).Nonempty :=
    ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ S), hS, hcard⟩⟩
  exact (isSupport_finset_inf hne (fun T hT => (Finset.mem_filter.1 hT).2)).1

theorem minSupport_card_lt [Fintype α] {Γ : Subgroup (Equiv.Perm α)} (h : HasSmallSupport Γ) :
    2 * (minSupport Γ).card < Fintype.card α := by
  classical
  obtain ⟨S, hS, hcard⟩ := h
  unfold minSupport
  have hne : (Finset.univ.powerset.filter fun T : Finset α =>
      IsSupport Γ T ∧ 2 * T.card < Fintype.card α).Nonempty :=
    ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ S), hS, hcard⟩⟩
  exact (isSupport_finset_inf hne (fun T hT => (Finset.mem_filter.1 hT).2)).2

theorem minSupport_subset [Fintype α] {Γ : Subgroup (Equiv.Perm α)} {S : Finset α}
    (hS : IsSupport Γ S) (hcard : 2 * S.card < Fintype.card α) :
    minSupport Γ ⊆ S := by
  classical
  unfold minSupport
  exact Finset.inf_le (f := id)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ S), hS, hcard⟩)

theorem minSupport_unique [Fintype α] {Γ : Subgroup (Equiv.Perm α)} (h : HasSmallSupport Γ)
    {S : Finset α} (hS : IsSupport Γ S) (hcard : 2 * S.card < Fintype.card α)
    (hmin : ∀ T : Finset α, IsSupport Γ T → T ⊆ S → T = S) :
    S = minSupport Γ :=
  (hmin (minSupport Γ) (minSupport_isSupport h) (minSupport_subset hS hcard)).symm

theorem isSupport_map_conj_iff [DecidableEq α] {Γ : Subgroup (Equiv.Perm α)}
    (π : Equiv.Perm α) (S : Finset α) :
    IsSupport (Γ.map (MulAut.conj π).toMonoidHom) (S.image π) ↔ IsSupport Γ S := by
  constructor
  · intro h σ hσ
    have hconj : π * σ * π⁻¹ ∈ pointwiseStab (S.image π) := by
      intro b hb
      rcases Finset.mem_image.1 hb with ⟨a, ha, rfl⟩
      simp [hσ a ha]
    have hmem := h hconj
    rcases hmem with ⟨τ, hτ, heq⟩
    change π * τ * π⁻¹ = π * σ * π⁻¹ at heq
    have hστ : τ = σ := mul_left_cancel (mul_right_cancel heq)
    rwa [← hστ]
  · intro h σ hσ
    have hconj : π⁻¹ * σ * π ∈ pointwiseStab S := by
      intro a ha
      have hfix := hσ (π a) (Finset.mem_image_of_mem π ha)
      simp [hfix]
    refine ⟨π⁻¹ * σ * π, h hconj, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

theorem hasSmallSupport_map_conj_iff [Fintype α] {Γ : Subgroup (Equiv.Perm α)} (π : Equiv.Perm α) :
    HasSmallSupport (Γ.map (MulAut.conj π).toMonoidHom) ↔ HasSmallSupport Γ := by
  classical
  constructor
  · rintro ⟨S, hS, hcard⟩
    refine ⟨S.image (π⁻¹ : Equiv.Perm α), ?_, ?_⟩
    · have himg : (S.image (π⁻¹ : Equiv.Perm α)).image π = S := by
        ext x
        simp
      rwa [← isSupport_map_conj_iff π, himg]
    · rwa [Finset.card_image_of_injective _ (π⁻¹ : Equiv.Perm α).injective]
  · rintro ⟨S, hS, hcard⟩
    refine ⟨S.image π, (isSupport_map_conj_iff π S).2 hS, ?_⟩
    rwa [Finset.card_image_of_injective _ π.injective]

/-- Conjugation moves the unique minimal support equivariantly. -/
theorem minSupport_map_conj [Fintype α] [DecidableEq α] {Γ : Subgroup (Equiv.Perm α)}
    (h : HasSmallSupport Γ) (π : Equiv.Perm α) :
    minSupport (Γ.map (MulAut.conj π).toMonoidHom) = (minSupport Γ).image π := by
  have h' : HasSmallSupport (Γ.map (MulAut.conj π).toMonoidHom) :=
    (hasSmallSupport_map_conj_iff π).2 h
  apply Finset.Subset.antisymm
  · refine minSupport_subset ((isSupport_map_conj_iff π _).2 (minSupport_isSupport h)) ?_
    rw [Finset.card_image_of_injective _ π.injective]
    exact minSupport_card_lt h
  · have hsub : minSupport Γ ⊆
        (minSupport (Γ.map (MulAut.conj π).toMonoidHom)).image (π⁻¹ : Equiv.Perm α) := by
      refine minSupport_subset ?_ ?_
      · rw [← isSupport_map_conj_iff π]
        have himg :
            ((minSupport (Γ.map (MulAut.conj π).toMonoidHom)).image (π⁻¹ : Equiv.Perm α)).image π =
              minSupport (Γ.map (MulAut.conj π).toMonoidHom) := by
          ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
            simpa using hc
          · intro hx
            exact ⟨π⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩
        rw [himg]
        exact minSupport_isSupport h'
      · rw [Finset.card_image_of_injective _ (π⁻¹ : Equiv.Perm α).injective]
        exact minSupport_card_lt h'
    intro b hb
    rcases Finset.mem_image.1 hb with ⟨a, ha, rfl⟩
    have ha' := hsub ha
    rcases Finset.mem_image.1 ha' with ⟨c, hc, hca⟩
    have hbc : π a = c := by rw [← hca]; simp
    rwa [hbc]

/-- If `Γ` has a small support `minSupport Γ`, then `Γ` stabilises `minSupport Γ` setwise. -/
theorem le_setwiseStab_minSupport [Fintype α] {Γ : Subgroup (Equiv.Perm α)}
    (h : HasSmallSupport Γ) :
    Γ ≤ setwiseStab (minSupport Γ) := by
  classical
  intro π hπ
  have hmap : Γ.map (MulAut.conj π).toMonoidHom = Γ := by
    ext σ
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact Γ.mul_mem (Γ.mul_mem hπ hτ) (Γ.inv_mem hπ)
    · intro hσ
      exact ⟨π⁻¹ * σ * π, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hπ) hσ) hπ, by group⟩
  have heq : (minSupport Γ).image π = minSupport Γ := by
    rw [← minSupport_map_conj h π, hmap]
  intro a
  constructor
  · intro hmem
    rw [← heq] at hmem
    rcases Finset.mem_image.1 hmem with ⟨b, hb, hba⟩
    have : b = a := π.injective hba
    rwa [← this]
  · intro ha
    rw [← heq]
    exact Finset.mem_image_of_mem π ha

end PermSupports

section NestedTree

/-- The leaf set of the depth-`h` symmetric tree `T_n^k` with branching factors `k : Fin h → ℕ`. -/
abbrev TreeLeaves {h : ℕ} (k : Fin h → ℕ) : Type :=
  (i : Fin h) → Fin (k i)

theorem card_treeLeaves {h : ℕ} (k : Fin h → ℕ) :
    Fintype.card (TreeLeaves k) = ∏ i : Fin h, k i := by
  rw [Fintype.card_pi]
  simp

/-- The nodes on level `ℓ` (`0 ≤ ℓ ≤ h`) of the symmetric tree `T_n^k`. -/
abbrev TreeNode {h : ℕ} (k : Fin h → ℕ) (ℓ : Fin (h + 1)) : Type :=
  (i : { j : Fin h // ℓ.val ≤ j.val }) → Fin (k i.1)

/-- The ancestor of a leaf `x` on level `ℓ`. -/
@[expose] def ancestor {h : ℕ} (k : Fin h → ℕ) (ℓ : Fin (h + 1)) (x : TreeLeaves k) :
    TreeNode k ℓ :=
  fun i => x i.1

theorem ancestor_apply {h : ℕ} (k : Fin h → ℕ) (ℓ : Fin (h + 1)) (x : TreeLeaves k)
    (i : { j : Fin h // ℓ.val ≤ j.val }) :
    ancestor k ℓ x i = x i.1 := rfl

/-- The automorphism group `Aut(T_n^k)` viewed as a subgroup of `Equiv.Perm (TreeLeaves k)`. -/
@[expose] def treeAut {h : ℕ} (k : Fin h → ℕ) : Subgroup (Equiv.Perm (TreeLeaves k)) where
  carrier := { π | ∀ (ℓ : Fin (h + 1)) (x y : TreeLeaves k),
      ancestor k ℓ x = ancestor k ℓ y ↔ ancestor k ℓ (π x) = ancestor k ℓ (π y) }
  mul_mem' {π₁ π₂} h₁ h₂ ℓ x y := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact (h₂ ℓ x y).trans (h₁ ℓ (π₂ x) (π₂ y))
  one_mem' _ _ _ := Iff.rfl
  inv_mem' {π} h ℓ x y := by
    have := h ℓ (π⁻¹ x) (π⁻¹ y)
    simpa using this.symm

/-- A sibling block `B ∈ B(T_n^k)` on level `level : Fin h`, determined by its parent node
on level `level + 1`, with `|B| = k level`. -/
structure TreeBlock {h : ℕ} (k : Fin h → ℕ) where
  /-- The level of the nodes in the block (`0` = leaves, `h - 1` = children of the root). -/
  level : Fin h
  /-- The common parent node on level `level + 1`. -/
  parent : TreeNode k ⟨level.val + 1, by omega⟩

/-- The set of leaves `L_0(B)` beneath the block `B`. -/
@[expose] def blockLeaves {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) :
    Finset (TreeLeaves k) :=
  Finset.univ.filter fun x => ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent

theorem mem_blockLeaves {h : ℕ} {k : Fin h → ℕ} {B : TreeBlock k} {x : TreeLeaves k} :
    x ∈ blockLeaves B ↔ ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent := by
  simp [blockLeaves]

/-- The set of leaves `L_0(v)` beneath element `v : Fin (k B.level)` of block `B`. -/
@[expose] def elemLeaves {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) (v : Fin (k B.level)) :
    Finset (TreeLeaves k) :=
  Finset.univ.filter fun x =>
    ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent ∧ x B.level = v

/-- Maps a leaf `x` to `some v` if `x ∈ L_0(v)` for `v ∈ B`, and `none` if `x ∉ L_0(B)`. -/
@[expose] def leafToBlockElem {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) (x : TreeLeaves k) :
    Option (Fin (k B.level)) :=
  if ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent then some (x B.level) else none

theorem leafToBlockElem_eq_some_iff {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (x : TreeLeaves k) (v : Fin (k B.level)) :
    leafToBlockElem B x = some v ↔ x ∈ elemLeaves B v := by
  unfold leafToBlockElem elemLeaves
  split_ifs with hpar
  · simp [hpar]
  · simp [hpar]

theorem leafToBlockElem_eq_none_iff {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (x : TreeLeaves k) :
    leafToBlockElem B x = none ↔ x ∉ blockLeaves B := by
  unfold leafToBlockElem blockLeaves
  split_ifs with hpar
  · simp [hpar]
  · simp [hpar]

/-- Construct a concrete leaf beneath element `v` of block `B`, assuming all `k i > 0`. -/
@[expose] def sampleLeaf {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (v : Fin (k B.level)) : TreeLeaves k :=
  fun i =>
    if hlt : B.level.val + 1 ≤ i.val then B.parent ⟨i, hlt⟩
    else if heq : i = B.level then heq ▸ v
    else ⟨0, hk i⟩

theorem sampleLeaf_ancestor {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (v : Fin (k B.level)) :
    ancestor k ⟨B.level.val + 1, by omega⟩ (sampleLeaf hk B v) = B.parent := by
  funext ⟨i, hi⟩
  simp [ancestor, sampleLeaf, hi]

theorem sampleLeaf_level {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (v : Fin (k B.level)) :
    sampleLeaf hk B v B.level = v := by
  simp [sampleLeaf]

theorem sampleLeaf_mem_elemLeaves {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (v : Fin (k B.level)) :
    sampleLeaf hk B v ∈ elemLeaves B v := by
  simp [elemLeaves, sampleLeaf_ancestor, sampleLeaf_level]

/-- The setwise stabiliser `Stab_{Aut(T_n^k)}(B)` of a block `B` in `treeAut k`. -/
@[expose] def blockStab {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) : Subgroup (treeAut k) where
  carrier := { π | ∀ x : TreeLeaves k,
      ancestor k ⟨B.level.val + 1, by omega⟩ (π.1 x) = B.parent ↔
        ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent }
  mul_mem' {π₁ π₂} h₁ h₂ x := (h₁ (π₂.1 x)).trans (h₂ x)
  one_mem' _ := Iff.rfl
  inv_mem' {π} h x := by
    have := h (π.1⁻¹ x)
    simpa using this.symm

/-- Given `π ∈ blockStab B`, its induced permutation on `Fin (k B.level)`. -/
def blockRestrictPerm {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (π : blockStab B) : Equiv.Perm (Fin (k B.level)) where
  toFun v := (π.1.1 (sampleLeaf hk B v)) B.level
  invFun v := (π.1.1⁻¹ (sampleLeaf hk B v)) B.level
  left_inv v := by
    have hanc1 : ancestor k ⟨B.level.val, by omega⟩ (π.1.1 (sampleLeaf hk B v)) =
        ancestor k ⟨B.level.val, by omega⟩
          (sampleLeaf hk B ((π.1.1 (sampleLeaf hk B v)) B.level)) := by
      funext ⟨i, hi⟩
      by_cases hgt : B.level.val + 1 ≤ i.val
      · have hp1 := (π.2 (sampleLeaf hk B v)).2 (sampleLeaf_ancestor hk B v)
        have h1 : (π.1.1 (sampleLeaf hk B v)) i = B.parent ⟨i, hgt⟩ :=
          congrFun hp1 ⟨i, hgt⟩
        have h2 : sampleLeaf hk B ((π.1.1 (sampleLeaf hk B v)) B.level) i = B.parent ⟨i, hgt⟩ :=
          congrFun (sampleLeaf_ancestor hk B _) ⟨i, hgt⟩
        exact h1.trans h2.symm
      · have hi' : B.level.val ≤ i.val := hi
        have heq : i = B.level := Fin.ext (by omega)
        subst heq
        simp [ancestor, sampleLeaf_level]
    have hanc2 := (π.1.2 ⟨B.level.val, by omega⟩ (sampleLeaf hk B v)
      (π.1.1⁻¹ (sampleLeaf hk B ((π.1.1 (sampleLeaf hk B v)) B.level)))).2 (by
        simpa using hanc1)
    have hval := congrFun hanc2 ⟨B.level, le_rfl⟩
    simpa [ancestor, sampleLeaf_level] using hval.symm
  right_inv v := by
    have hanc1 : ancestor k ⟨B.level.val, by omega⟩ (π.1.1⁻¹ (sampleLeaf hk B v)) =
        ancestor k ⟨B.level.val, by omega⟩
          (sampleLeaf hk B ((π.1.1⁻¹ (sampleLeaf hk B v)) B.level)) := by
      funext ⟨i, hi⟩
      by_cases hgt : B.level.val + 1 ≤ i.val
      · have hp1 : ancestor k ⟨B.level.val + 1, by omega⟩ (π.1.1⁻¹ (sampleLeaf hk B v)) =
            B.parent := by
          have := (π.2 (π.1.1⁻¹ (sampleLeaf hk B v))).1 (by simpa using sampleLeaf_ancestor hk B v)
          exact this
        have h1 : (π.1.1⁻¹ (sampleLeaf hk B v)) i = B.parent ⟨i, hgt⟩ :=
          congrFun hp1 ⟨i, hgt⟩
        have h2 : sampleLeaf hk B ((π.1.1⁻¹ (sampleLeaf hk B v)) B.level) i = B.parent ⟨i, hgt⟩ :=
          congrFun (sampleLeaf_ancestor hk B _) ⟨i, hgt⟩
        exact h1.trans h2.symm
      · have hi' : B.level.val ≤ i.val := hi
        have heq : i = B.level := Fin.ext (by omega)
        subst heq
        simp [ancestor, sampleLeaf_level]
    have hanc2 := (π.1.2 ⟨B.level.val, by omega⟩ (π.1.1⁻¹ (sampleLeaf hk B v))
      (sampleLeaf hk B ((π.1.1⁻¹ (sampleLeaf hk B v)) B.level))).1 hanc1
    have hval := congrFun hanc2 ⟨B.level, le_rfl⟩
    simpa [ancestor, sampleLeaf_level] using hval.symm

theorem blockRestrictPerm_apply_of_mem {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (π : blockStab B) {x : TreeLeaves k}
    (hx : ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent) :
    (π.1.1 x) B.level = blockRestrictPerm hk B π (x B.level) := by
  have hanc : ancestor k ⟨B.level.val, by omega⟩ x =
      ancestor k ⟨B.level.val, by omega⟩ (sampleLeaf hk B (x B.level)) := by
    funext ⟨i, hi⟩
    by_cases hgt : B.level.val + 1 ≤ i.val
    · have h1 : x i = B.parent ⟨i, hgt⟩ := congrFun hx ⟨i, hgt⟩
      have h2 : sampleLeaf hk B (x B.level) i = B.parent ⟨i, hgt⟩ :=
        congrFun (sampleLeaf_ancestor hk B _) ⟨i, hgt⟩
      exact h1.trans h2.symm
    · have hi' : B.level.val ≤ i.val := hi
      have heq : i = B.level := Fin.ext (by omega)
      subst heq
      simp [ancestor, sampleLeaf_level]
  have hanc' := (π.1.2 ⟨B.level.val, by omega⟩ x (sampleLeaf hk B (x B.level))).1 hanc
  exact congrFun hanc' ⟨B.level, le_rfl⟩

/-- The restriction homomorphism `blockStab B →* Equiv.Perm (Fin (k B.level))`. -/
def blockRestrictHom {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) : blockStab B →* Equiv.Perm (Fin (k B.level)) where
  toFun := blockRestrictPerm hk B
  map_one' := by
    apply Equiv.ext; intro v
    simp [blockRestrictPerm, sampleLeaf_level]
  map_mul' π₁ π₂ := by
    apply Equiv.ext; intro v
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    change (π₁.1.1 (π₂.1.1 (sampleLeaf hk B v))) B.level =
      blockRestrictPerm hk B π₁ ((π₂.1.1 (sampleLeaf hk B v)) B.level)
    have hx : ancestor k ⟨B.level.val + 1, by omega⟩ (π₂.1.1 (sampleLeaf hk B v)) = B.parent :=
      (π₂.2 (sampleLeaf hk B v)).2 (sampleLeaf_ancestor hk B v)
    exact blockRestrictPerm_apply_of_mem hk B π₁ hx

theorem blockRestrictHom_apply {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (π : blockStab B) (v : Fin (k B.level)) :
    blockRestrictHom hk B π v = (π.1.1 (sampleLeaf hk B v)) B.level := by rfl

theorem leafToBlockElem_blockStab {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (π : blockStab B) (x : TreeLeaves k) :
    leafToBlockElem B (π.1.1 x) = (leafToBlockElem B x).map (blockRestrictHom hk B π) := by
  unfold leafToBlockElem
  by_cases hx : ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent
  · have hx' : ancestor k ⟨B.level.val + 1, by omega⟩ (π.1.1 x) = B.parent := (π.2 x).2 hx
    simp only [hx', hx, ↓reduceIte, Option.map_some]
    congr 1
    exact blockRestrictPerm_apply_of_mem hk B π hx
  · have hx' : ancestor k ⟨B.level.val + 1, by omega⟩ (π.1.1 x) ≠ B.parent := fun h' =>
      hx ((π.2 x).1 h')
    simp only [hx', hx, ↓reduceIte, Option.map_none]

private lemma ancestor_update_eq {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (x : TreeLeaves k) (v : Fin (k B.level)) :
    ancestor k ⟨B.level.val + 1, by omega⟩ (Function.update x B.level v) =
      ancestor k ⟨B.level.val + 1, by omega⟩ x := by
  funext ⟨i, hi⟩
  have hi' : B.level.val + 1 ≤ i.val := hi
  have hne : i ≠ B.level := fun heq => by subst heq; omega
  simp [ancestor, Function.update_of_ne hne]

/-- Lift a permutation `σ ∈ Equiv.Perm (Fin (k B.level))` to `Equiv.Perm (TreeLeaves k)` acting
only on coordinate `B.level` of leaves beneath `B`. -/
def blockLiftPerm {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (σ : Equiv.Perm (Fin (k B.level))) : Equiv.Perm (TreeLeaves k) where
  toFun x :=
    if ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent then
      Function.update x B.level (σ (x B.level))
    else x
  invFun x :=
    if ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent then
      Function.update x B.level (σ⁻¹ (x B.level))
    else x
  left_inv x := by
    dsimp only
    by_cases hx : ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent
    · have hx' : ancestor k ⟨B.level.val + 1, by omega⟩
          (Function.update x B.level (σ (x B.level))) = B.parent :=
        (ancestor_update_eq B x _).trans hx
      simp only [hx, hx', ↓reduceIte]
      funext i
      by_cases hi : i = B.level
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    · simp only [hx, ↓reduceIte]
  right_inv x := by
    dsimp only
    by_cases hx : ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent
    · have hx' : ancestor k ⟨B.level.val + 1, by omega⟩
          (Function.update x B.level (σ⁻¹ (x B.level))) = B.parent :=
        (ancestor_update_eq B x _).trans hx
      simp only [hx, hx', ↓reduceIte]
      funext i
      by_cases hi : i = B.level
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    · simp only [hx, ↓reduceIte]

private lemma ancestor_blockLiftPerm {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (σ : Equiv.Perm (Fin (k B.level))) (z : TreeLeaves k) :
    ancestor k ⟨B.level.val + 1, by omega⟩ (blockLiftPerm B σ z) =
      ancestor k ⟨B.level.val + 1, by omega⟩ z := by
  change ancestor k ⟨B.level.val + 1, by omega⟩
    (if ancestor k ⟨B.level.val + 1, by omega⟩ z = B.parent then
      Function.update z B.level (σ (z B.level)) else z) = _
  split_ifs
  · exact ancestor_update_eq B z _
  · rfl

private lemma blockLiftPerm_mem_treeAut {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (σ : Equiv.Perm (Fin (k B.level))) :
    blockLiftPerm B σ ∈ treeAut k := by
  intro ℓ x y
  by_cases hℓ : B.level.val + 1 ≤ ℓ.val
  · have hfix : ∀ z, ancestor k ℓ (blockLiftPerm B σ z) = ancestor k ℓ z := by
      intro z
      funext ⟨i, hi⟩
      have hne : i ≠ B.level := fun heq => by subst heq; omega
      change (if ancestor k ⟨B.level.val + 1, by omega⟩ z = B.parent then
        Function.update z B.level (σ (z B.level)) else z) i = z i
      split_ifs <;> simp [Function.update_of_ne hne]
    rw [hfix x, hfix y]
  · have hℓle : ℓ.val ≤ B.level.val := by omega
    constructor
    · intro hxy
      have hpar_xy : ancestor k ⟨B.level.val + 1, by omega⟩ x =
          ancestor k ⟨B.level.val + 1, by omega⟩ y := by
        funext ⟨i, hi⟩
        have hi' : B.level.val + 1 ≤ i.val := hi
        exact congrFun hxy ⟨i, by omega⟩
      funext ⟨i, hi⟩
      change (if ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent then
        Function.update x B.level (σ (x B.level)) else x) i =
        (if ancestor k ⟨B.level.val + 1, by omega⟩ y = B.parent then
          Function.update y B.level (σ (y B.level)) else y) i
      by_cases hx : ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent
      · have hy : ancestor k ⟨B.level.val + 1, by omega⟩ y = B.parent := hpar_xy.symm.trans hx
        simp only [hx, hy, ↓reduceIte]
        by_cases hiB : i = B.level
        · subst hiB
          have hxB : x B.level = y B.level := congrFun hxy ⟨B.level, hℓle⟩
          simp [hxB]
        · rw [Function.update_of_ne hiB, Function.update_of_ne hiB]
          exact congrFun hxy ⟨i, hi⟩
      · have hy : ancestor k ⟨B.level.val + 1, by omega⟩ y ≠ B.parent := fun h =>
          hx (hpar_xy.trans h)
        simp only [hx, hy, ↓reduceIte]
        exact congrFun hxy ⟨i, hi⟩
    · intro hxy
      have hpar_xy : ancestor k ⟨B.level.val + 1, by omega⟩ x =
          ancestor k ⟨B.level.val + 1, by omega⟩ y := by
        rw [← ancestor_blockLiftPerm B σ x, ← ancestor_blockLiftPerm B σ y]
        funext ⟨i, hi⟩
        have hi' : B.level.val + 1 ≤ i.val := hi
        exact congrFun hxy ⟨i, by omega⟩
      funext ⟨i, hi⟩
      have hxy_i : (blockLiftPerm B σ x) i = (blockLiftPerm B σ y) i := congrFun hxy ⟨i, hi⟩
      change (if ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent then
        Function.update x B.level (σ (x B.level)) else x) i =
        (if ancestor k ⟨B.level.val + 1, by omega⟩ y = B.parent then
          Function.update y B.level (σ (y B.level)) else y) i at hxy_i
      by_cases hx : ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent
      · have hy : ancestor k ⟨B.level.val + 1, by omega⟩ y = B.parent := hpar_xy.symm.trans hx
        simp only [hx, hy, ↓reduceIte] at hxy_i
        by_cases hiB : i = B.level
        · subst hiB
          simp only [Function.update_self] at hxy_i
          exact σ.injective hxy_i
        · rw [Function.update_of_ne hiB, Function.update_of_ne hiB] at hxy_i
          exact hxy_i
      · have hy : ancestor k ⟨B.level.val + 1, by omega⟩ y ≠ B.parent := fun h =>
          hx (hpar_xy.trans h)
        simp only [hx, hy, ↓reduceIte] at hxy_i
        exact hxy_i

/-- The canonical section `blockLiftHom B : Equiv.Perm (Fin (k B.level)) →* blockStab B`. -/
def blockLiftHom {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) :
    Equiv.Perm (Fin (k B.level)) →* blockStab B where
  toFun σ :=
    ⟨⟨blockLiftPerm B σ, blockLiftPerm_mem_treeAut B σ⟩, fun x => by
      rw [ancestor_blockLiftPerm]⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; funext i
    change (if ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent then
      Function.update x B.level (x B.level) else x) i = x i
    split_ifs <;> simp
  map_mul' σ₁ σ₂ := by
    apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; funext i
    change (if ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent then
      Function.update x B.level ((σ₁ * σ₂) (x B.level)) else x) i =
      (if ancestor k ⟨B.level.val + 1, by omega⟩ (blockLiftPerm B σ₂ x) = B.parent then
        Function.update (blockLiftPerm B σ₂ x) B.level (σ₁ ((blockLiftPerm B σ₂ x) B.level))
      else blockLiftPerm B σ₂ x) i
    rw [ancestor_blockLiftPerm]
    by_cases hx : ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent
    · simp only [hx, ↓reduceIte]
      have h2 : blockLiftPerm B σ₂ x = Function.update x B.level (σ₂ (x B.level)) := by
        change (if ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent then
          Function.update x B.level (σ₂ (x B.level)) else x) = _
        simp [hx]
      rw [h2]
      by_cases hi : i = B.level
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    · simp only [hx, ↓reduceIte]
      change x i = (if ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent then
        Function.update x B.level (σ₂ (x B.level)) else x) i
      simp [hx]

theorem blockLiftHom_apply {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (σ : Equiv.Perm (Fin (k B.level))) (x : TreeLeaves k) :
    (blockLiftHom B σ).1.1 x =
      if ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent then
        Function.update x B.level (σ (x B.level))
      else x := by rfl

theorem blockRestrictHom_blockLiftHom {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (σ : Equiv.Perm (Fin (k B.level))) :
    blockRestrictHom hk B (blockLiftHom B σ) = σ := by
  ext v
  rw [blockRestrictHom_apply, blockLiftHom_apply]
  simp [sampleLeaf_ancestor, sampleLeaf_level]

theorem blockLiftHom_apply_of_not_mem {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (σ : Equiv.Perm (Fin (k B.level))) {x : TreeLeaves k}
    (hx : x ∉ blockLeaves B) :
    (blockLiftHom B σ).1.1 x = x := by
  have hne : ancestor k ⟨B.level.val + 1, by omega⟩ x ≠ B.parent := by
    simpa [blockLeaves] using hx
  rw [blockLiftHom_apply]
  simp [hne]

/-- For `Γ ≤ treeAut k` and a block `B`, the restricted permutation group `Γ|_B ≤ Sym(B)`. -/
@[expose] def blockRestrictSubgroup {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (Γ : Subgroup (treeAut k)) :
    Subgroup (Equiv.Perm (Fin (k B.level))) :=
  (Γ.comap (blockStab B).subtype).map (blockRestrictHom hk B)

theorem mem_blockRestrictSubgroup {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (Γ : Subgroup (treeAut k)) (σ : Equiv.Perm (Fin (k B.level))) :
    σ ∈ blockRestrictSubgroup hk B Γ ↔
      ∃ π : blockStab B, π.1 ∈ Γ ∧ blockRestrictHom hk B π = σ := by
  constructor
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨π, hπ, rfl⟩
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨π, hπ, rfl⟩

/-- `S ⊆ B` is a `B`-support of `Γ ≤ treeAut k` if `Stab•_{Sym(B)}(S) ≤ Γ|_B`. -/
@[expose] def IsBlockSupport {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (Γ : Subgroup (treeAut k)) (S : Finset (Fin (k B.level))) : Prop :=
  IsSupport (blockRestrictSubgroup hk B Γ) S

/-- The unique minimal `B`-support of `Γ ≤ treeAut k`. -/
@[expose] noncomputable def minBlockSupport {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (Γ : Subgroup (treeAut k)) : Finset (Fin (k B.level)) :=
  minSupport (blockRestrictSubgroup hk B Γ)

theorem minBlockSupport_eq {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (Γ : Subgroup (treeAut k)) :
    minBlockSupport hk B Γ = minSupport (blockRestrictSubgroup hk B Γ) :=
  rfl

/-- Action of `π ∈ treeAut k` on a `TreeBlock k` (sending `B` to `π(B)` at the same level). -/
@[expose] def actBlock {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (π : treeAut k) (B : TreeBlock k) : TreeBlock k where
  level := B.level
  parent := ancestor k ⟨B.level.val + 1, by omega⟩ (π.1 (sampleLeaf hk B ⟨0, hk B.level⟩))

theorem actBlock_level {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (π : treeAut k) (B : TreeBlock k) : (actBlock hk π B).level = B.level := rfl

theorem actBlock_parent {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (π : treeAut k) (B : TreeBlock k) :
    (actBlock hk π B).parent =
      ancestor k ⟨B.level.val + 1, by omega⟩ (π.1 (sampleLeaf hk B ⟨0, hk B.level⟩)) := rfl

theorem actBlock_parent_eq {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (π : treeAut k) (B : TreeBlock k) {x : TreeLeaves k}
    (hx : ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent) :
    ancestor k ⟨B.level.val + 1, by omega⟩ (π.1 x) = (actBlock hk π B).parent := by
  have heq : ancestor k ⟨B.level.val + 1, by omega⟩ x =
      ancestor k ⟨B.level.val + 1, by omega⟩ (sampleLeaf hk B ⟨0, hk B.level⟩) :=
    hx.trans (sampleLeaf_ancestor hk B ⟨0, hk B.level⟩).symm
  exact (π.2 ⟨B.level.val + 1, by omega⟩ x _).1 heq

/-- The bijection `B ≃ π(B)` induced by `π ∈ treeAut k` (both indexed by `Fin (k B.level)`). -/
def actBlockElem {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (π : treeAut k) (B : TreeBlock k) : Equiv.Perm (Fin (k B.level)) where
  toFun v := (π.1 (sampleLeaf hk B v)) B.level
  invFun v := (π.1⁻¹ (sampleLeaf hk (actBlock hk π B) v)) B.level
  left_inv v := by
    have hanc : ancestor k ⟨B.level.val, by omega⟩ (π.1 (sampleLeaf hk B v)) =
        ancestor k ⟨B.level.val, by omega⟩
          (sampleLeaf hk (actBlock hk π B) ((π.1 (sampleLeaf hk B v)) B.level)) := by
      funext ⟨i, hi⟩
      by_cases hgt : B.level.val + 1 ≤ i.val
      · have h1 := actBlock_parent_eq hk π B (sampleLeaf_ancestor hk B v)
        have h2 := sampleLeaf_ancestor hk (actBlock hk π B) ((π.1 (sampleLeaf hk B v)) B.level)
        exact (congrFun h1 ⟨i, hgt⟩).trans (congrFun h2 ⟨i, hgt⟩).symm
      · have hi' : B.level.val ≤ i.val := hi
        have heq : i = B.level := Fin.ext (by omega)
        subst heq
        simp [ancestor, sampleLeaf_level, actBlock]
    have hanc' := (π.2 ⟨B.level.val, by omega⟩ (sampleLeaf hk B v)
      (π.1⁻¹ (sampleLeaf hk (actBlock hk π B) ((π.1 (sampleLeaf hk B v)) B.level)))).2
      (by simpa using hanc)
    simpa [ancestor, sampleLeaf_level] using (congrFun hanc' ⟨B.level, le_rfl⟩).symm
  right_inv v := by
    have hpar_inv : ancestor k ⟨B.level.val + 1, by omega⟩
        (π.1⁻¹ (sampleLeaf hk (actBlock hk π B) v)) = B.parent := by
      have h1 : ancestor k ⟨B.level.val + 1, by omega⟩ (sampleLeaf hk (actBlock hk π B) v) =
          (actBlock hk π B).parent := sampleLeaf_ancestor hk (actBlock hk π B) v
      have h2 := (π.2 ⟨B.level.val + 1, by omega⟩
        (π.1⁻¹ (sampleLeaf hk (actBlock hk π B) v)) (sampleLeaf hk B ⟨0, hk B.level⟩)).2
        (by simpa [actBlock] using h1)
      exact h2.trans (sampleLeaf_ancestor hk B ⟨0, hk B.level⟩)
    have hanc : ancestor k ⟨B.level.val, by omega⟩
        (π.1⁻¹ (sampleLeaf hk (actBlock hk π B) v)) =
        ancestor k ⟨B.level.val, by omega⟩
          (sampleLeaf hk B ((π.1⁻¹ (sampleLeaf hk (actBlock hk π B) v)) B.level)) := by
      funext ⟨i, hi⟩
      by_cases hgt : B.level.val + 1 ≤ i.val
      · have h2 := sampleLeaf_ancestor hk B ((π.1⁻¹ (sampleLeaf hk (actBlock hk π B) v)) B.level)
        exact (congrFun hpar_inv ⟨i, hgt⟩).trans (congrFun h2 ⟨i, hgt⟩).symm
      · have hi' : B.level.val ≤ i.val := hi
        have heq : i = B.level := Fin.ext (by omega)
        subst heq
        simp [ancestor, sampleLeaf_level]
    have hanc' := (π.2 ⟨B.level.val, by omega⟩
      (π.1⁻¹ (sampleLeaf hk (actBlock hk π B) v))
      (sampleLeaf hk B ((π.1⁻¹ (sampleLeaf hk (actBlock hk π B) v)) B.level))).1 hanc
    simpa [ancestor, sampleLeaf_level, actBlock] using (congrFun hanc' ⟨B.level, le_rfl⟩).symm

theorem actBlockElem_apply_of_mem {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (π : treeAut k) (B : TreeBlock k) {x : TreeLeaves k}
    (hx : ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent) :
    (π.1 x) B.level = actBlockElem hk π B (x B.level) := by
  have hanc : ancestor k ⟨B.level.val, by omega⟩ x =
      ancestor k ⟨B.level.val, by omega⟩ (sampleLeaf hk B (x B.level)) := by
    funext ⟨i, hi⟩
    by_cases hgt : B.level.val + 1 ≤ i.val
    · exact (congrFun hx ⟨i, hgt⟩).trans (congrFun (sampleLeaf_ancestor hk B _) ⟨i, hgt⟩).symm
    · have hi' : B.level.val ≤ i.val := hi
      have heq : i = B.level := Fin.ext (by omega)
      subst heq
      simp [ancestor, sampleLeaf_level]
  exact congrFun ((π.2 ⟨B.level.val, by omega⟩ x _).1 hanc) ⟨B.level, le_rfl⟩

theorem blockRestrictSubgroup_conj {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (Γ : Subgroup (treeAut k)) (π : treeAut k) :
    blockRestrictSubgroup hk (actBlock hk π B) (Γ.map (MulAut.conj π).toMonoidHom) =
      (blockRestrictSubgroup hk B Γ).map (MulAut.conj (actBlockElem hk π B)).toMonoidHom := by
  ext σ
  simp only [mem_blockRestrictSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · rintro ⟨τ, ⟨γ, hγ, hγτ⟩, hres⟩
    have hγ_stab : γ ∈ blockStab B := by
      intro x
      constructor
      · intro hγx
        have h1 : ancestor k ⟨B.level.val + 1, by omega⟩ (τ.1.1 (π.1 x)) =
            (actBlock hk π B).parent := by
          have : τ.1.1 (π.1 x) = π.1 (γ.1 x) := by
            have hval := congrArg Subtype.val hγτ
            change (π.1 * γ.1 * π.1⁻¹) = τ.1.1 at hval
            rw [← hval]
            simp [Equiv.Perm.mul_apply]
          rw [this]
          exact actBlock_parent_eq hk π B hγx
        have h2 := (τ.2 (π.1 x)).1 h1
        have h3 := (π.2 ⟨B.level.val + 1, by omega⟩ x (sampleLeaf hk B ⟨0, hk B.level⟩)).2
          (by simpa [actBlock] using h2)
        exact h3.trans (sampleLeaf_ancestor hk B ⟨0, hk B.level⟩)
      · intro hx
        have h1 : ancestor k ⟨B.level.val + 1, by omega⟩ (π.1 x) = (actBlock hk π B).parent :=
          actBlock_parent_eq hk π B hx
        have h2 := (τ.2 (π.1 x)).2 h1
        have h3 : τ.1.1 (π.1 x) = π.1 (γ.1 x) := by
          have hval := congrArg Subtype.val hγτ
          change (π.1 * γ.1 * π.1⁻¹) = τ.1.1 at hval
          rw [← hval]
          simp [Equiv.Perm.mul_apply]
        rw [h3] at h2
        have h4 := (π.2 ⟨B.level.val + 1, by omega⟩ (γ.1 x) (sampleLeaf hk B ⟨0, hk B.level⟩)).2
          (by simpa [actBlock] using h2)
        exact h4.trans (sampleLeaf_ancestor hk B ⟨0, hk B.level⟩)
    refine ⟨blockRestrictHom hk B ⟨γ, hγ_stab⟩, ⟨⟨γ, hγ_stab⟩, hγ, rfl⟩, ?_⟩
    rw [← hres]
    apply Equiv.ext; intro v
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Equiv.Perm.coe_mul, Function.comp_apply]
    set w := (actBlockElem hk π B)⁻¹ v
    have hw : actBlockElem hk π B w = v := (actBlockElem hk π B).apply_symm_apply v
    have hx_mem : ancestor k ⟨B.level.val + 1, by omega⟩ (sampleLeaf hk B w) = B.parent :=
      sampleLeaf_ancestor hk B w
    have hπx_mem : ancestor k ⟨B.level.val + 1, by omega⟩ (π.1 (sampleLeaf hk B w)) =
        (actBlock hk π B).parent := actBlock_parent_eq hk π B hx_mem
    have hπx_lvl : (π.1 (sampleLeaf hk B w)) B.level = v := by
      rw [actBlockElem_apply_of_mem hk π B hx_mem, sampleLeaf_level, hw]
    have hτ_eq : (τ.1.1 (π.1 (sampleLeaf hk B w))) B.level =
        blockRestrictHom hk (actBlock hk π B) τ v := by
      have h := blockRestrictPerm_apply_of_mem hk (actBlock hk π B) τ hπx_mem
      change (τ.1.1 (π.1 (sampleLeaf hk B w))) B.level =
        blockRestrictHom hk (actBlock hk π B) τ ((π.1 (sampleLeaf hk B w)) B.level) at h
      rwa [hπx_lvl] at h
    have hτπ : τ.1.1 (π.1 (sampleLeaf hk B w)) = π.1 (γ.1 (sampleLeaf hk B w)) := by
      have hval := congrArg Subtype.val hγτ
      change (π.1 * γ.1 * π.1⁻¹) = τ.1.1 at hval
      rw [← hval]
      simp [Equiv.Perm.mul_apply]
    have hγx_mem : ancestor k ⟨B.level.val + 1, by omega⟩ (γ.1 (sampleLeaf hk B w)) = B.parent :=
      (hγ_stab (sampleLeaf hk B w)).2 hx_mem
    refine Eq.trans ?_ hτ_eq
    rw [hτπ, actBlockElem_apply_of_mem hk π B hγx_mem, blockRestrictHom_apply]
  · rintro ⟨ρ, ⟨γ, hγ, rfl⟩, rfl⟩
    let τ_aut : treeAut k := π * γ.1 * π⁻¹
    have hτ_stab : τ_aut ∈ blockStab (actBlock hk π B) := by
      intro x
      have hπinv : ancestor k ⟨B.level.val + 1, by omega⟩ (π.1⁻¹ x) = B.parent ↔
          ancestor k ⟨B.level.val + 1, by omega⟩ x = (actBlock hk π B).parent := by
        constructor
        · intro h1
          have := actBlock_parent_eq hk π B h1
          simpa using this
        · intro h1
          have := (π.2 ⟨B.level.val + 1, by omega⟩ (π.1⁻¹ x) (sampleLeaf hk B ⟨0, hk B.level⟩)).2
            (by simpa [actBlock] using h1)
          exact this.trans (sampleLeaf_ancestor hk B ⟨0, hk B.level⟩)
      have hmain : ancestor k ⟨B.level.val + 1, by omega⟩ (π.1 (γ.1.1 (π.1⁻¹ x))) =
          (actBlock hk π B).parent ↔
          ancestor k ⟨B.level.val + 1, by omega⟩ (γ.1.1 (π.1⁻¹ x)) = B.parent := by
        constructor
        · intro h1
          have := (π.2 ⟨B.level.val + 1, by omega⟩ (γ.1.1 (π.1⁻¹ x))
            (sampleLeaf hk B ⟨0, hk B.level⟩)).2 (by simpa [actBlock] using h1)
          exact this.trans (sampleLeaf_ancestor hk B ⟨0, hk B.level⟩)
        · exact actBlock_parent_eq hk π B
      exact hmain.trans ((γ.2 (π.1⁻¹ x)).trans hπinv)
    refine ⟨⟨τ_aut, hτ_stab⟩, ⟨γ.1, hγ, rfl⟩, ?_⟩
    apply Equiv.ext; intro v
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    set w := (actBlockElem hk π B)⁻¹ v
    have hw : actBlockElem hk π B w = v := (actBlockElem hk π B).apply_symm_apply v
    have hx_mem : ancestor k ⟨B.level.val + 1, by omega⟩ (sampleLeaf hk B w) = B.parent :=
      sampleLeaf_ancestor hk B w
    have hπx_mem : ancestor k ⟨B.level.val + 1, by omega⟩ (π.1 (sampleLeaf hk B w)) =
        (actBlock hk π B).parent := actBlock_parent_eq hk π B hx_mem
    have hπx_lvl : (π.1 (sampleLeaf hk B w)) B.level = v := by
      rw [actBlockElem_apply_of_mem hk π B hx_mem, sampleLeaf_level, hw]
    have hτ_eq : (τ_aut.1 (π.1 (sampleLeaf hk B w))) B.level =
        blockRestrictHom hk (actBlock hk π B) ⟨τ_aut, hτ_stab⟩ v := by
      have h := blockRestrictPerm_apply_of_mem hk (actBlock hk π B) ⟨τ_aut, hτ_stab⟩ hπx_mem
      change (τ_aut.1 (π.1 (sampleLeaf hk B w))) B.level =
        blockRestrictHom hk (actBlock hk π B) ⟨τ_aut, hτ_stab⟩
          ((π.1 (sampleLeaf hk B w)) B.level) at h
      rwa [hπx_lvl] at h
    have hτπ : τ_aut.1 (π.1 (sampleLeaf hk B w)) = π.1 (γ.1.1 (sampleLeaf hk B w)) := by
      change (π.1 * γ.1.1 * π.1⁻¹) (π.1 (sampleLeaf hk B w)) = _
      simp [Equiv.Perm.mul_apply]
    have hγx_mem : ancestor k ⟨B.level.val + 1, by omega⟩ (γ.1.1 (sampleLeaf hk B w)) = B.parent :=
      (γ.2 (sampleLeaf hk B w)).2 hx_mem
    refine hτ_eq.symm.trans ?_
    rw [hτπ, actBlockElem_apply_of_mem hk π B hγx_mem]
    rfl

end NestedTree

end

end Papers.lipics_icalp_2026_187
