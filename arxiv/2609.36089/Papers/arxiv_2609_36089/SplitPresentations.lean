module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chencheng Zhang, "A note on inverse limits
   of injective modules", arXiv:2609.36089, https://arxiv.org/abs/2609.36089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_36089/README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_2609_36089.Defs

import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Split Presentations of Modules over Arbitrary Rings (Theorems A and B, Remark 2.2)

Following Section 2 of Chencheng Zhang, *A note on inverse limits of
injective modules* (`arXiv:2609.36089`), this module proves:

1. **Theorem A** (`theorem_a` / `exists_omega1_splitEpi_injective_system`): for every associative
   unital ring `R` and left `R`-module `M`, there is an `ω₁`-indexed inverse system
   `(I_α, p_{αβ})_{α ≤ β < ω₁}` of injective left `R`-modules whose connecting maps are split
   epimorphisms and whose inverse limit is `R`-linearly (and categorically) isomorphic to `M`.
2. **Remark 2.2** (`\label{rem:countable-split}`,
   `injective_limit_of_countable_splitEpi_system`,
   `hasInjectiveDimensionLE_one_limit_of_countable_epi_system`): for every countable linear order
   (in particular every countable ordinal `λ < ω₁`), any `λ`-indexed inverse limit of injective
   left `R`-modules with split epimorphic connecting maps is again injective, while any
   `λ`-indexed inverse limit of injective left `R`-modules with epimorphic connecting maps has
   injective dimension at most `1`.
3. **Theorem B** (`theorem_b` / `exists_stationary_splitMono_injective_tower`): for every
   associative unital ring `R` and left `R`-module `M`, there exist an injective left `R`-module
   `I` and a split monomorphism `σ : I →ₗ[R] I` such that
   `M ≃ₗ[R] lim (I ←^σ I ←^σ ⋯) ≃ₗ[R] ⨅ n : ℕ, LinearMap.range (σ ^ n)`.

## Main declarations

- `Papers.arxiv_2609_36089.OmegaOneIndex`
- `Papers.arxiv_2609_36089.omega1LimitSubmodule`
- `Papers.arxiv_2609_36089.exists_omega1_splitEpi_injective_system`
- `Papers.arxiv_2609_36089.theorem_a`
- `Papers.arxiv_2609_36089.injective_limit_of_countable_splitEpi_system`
- `Papers.arxiv_2609_36089.hasInjectiveDimensionLE_one_limit_of_countable_epi_system`
- `Papers.arxiv_2609_36089.exists_stationary_splitMono_injective_tower`
- `Papers.arxiv_2609_36089.theorem_b`
-/

public section

namespace Papers.arxiv_2609_36089

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

/-! ### 1. Ordinal `ω₁` index combinatorics and empty inverse limit of co-infinite injections -/

/-- Canonical `Type u` carrier `(Ordinal.omega 1 : Ordinal.{u}).ToType` of ordinals `< ω₁`. -/
abbrev OmegaOneIndex : Type u :=
  (Ordinal.omega 1 : Ordinal.{u}).ToType

/-- Compatible-thread submodule `{x : ∀ α, I α | ∀ α ≤ β, p h (x β) = x α}` of an
`OmegaOneIndex.{u}`-indexed inverse system of `R`-modules. -/
@[expose]
def omega1LimitSubmodule {R : Type u} [Ring R] {I : OmegaOneIndex.{u} → Type u}
    [∀ α, AddCommGroup (I α)] [∀ α, Module R (I α)]
    (p : ∀ ⦃α β : OmegaOneIndex.{u}⦄, α ≤ β → I β →ₗ[R] I α) :
    Submodule R (∀ α, I α) where
  carrier := { x | ∀ ⦃α β : OmegaOneIndex.{u}⦄ (h : α ≤ β), p h (x β) = x α }
  add_mem' hx hy _ _ h := by simp [hx h, hy h]
  zero_mem' _ _ _ := by simp
  smul_mem' r x hx _ _ h := by simp [hx h]

/-- Membership characterization for `omega1LimitSubmodule`. -/
@[simp]
theorem mem_omega1LimitSubmodule_iff {R : Type u} [Ring R] {I : OmegaOneIndex.{u} → Type u}
    [∀ α, AddCommGroup (I α)] [∀ α, Module R (I α)]
    (p : ∀ ⦃α β : OmegaOneIndex.{u}⦄, α ≤ β → I β →ₗ[R] I α) (x : ∀ α, I α) :
    x ∈ omega1LimitSubmodule p ↔
      ∀ ⦃α β : OmegaOneIndex.{u}⦄ (h : α ≤ β), p h (x β) = x α := by
  rfl

section OmegaOneCombinatorics

private theorem not_countable_omegaOneIndex : ¬ Countable OmegaOneIndex.{u} := by
  intro hc
  have hle : #(OmegaOneIndex.{u}) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [Cardinal.mk_toType, Ordinal.card_omega] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

private theorem countable_Iio_omegaOneIndex (α : OmegaOneIndex.{u}) :
    Countable (Set.Iio α) := by
  let o : Ordinal.{u} := (Ordinal.ToType.toOrd α).1
  have ho : o < Ordinal.omega 1 := (Ordinal.ToType.toOrd α).2
  have hc : Countable (Set.Iio o) :=
    Set.countable_coe_iff.mpr (Cardinal.countable_Iio_of_lt_omega_one ho)
  let emb : Set.Iio α → Set.Iio o := fun β ↦
    ⟨(Ordinal.ToType.toOrd β.1).1, by
      change (Ordinal.ToType.toOrd β.1 : Set.Iio _) < Ordinal.ToType.toOrd α
      exact (Ordinal.ToType.mk.symm.lt_iff_lt).mpr β.2⟩
  have hemb : Function.Injective emb := fun β₁ β₂ h ↦ by
    apply Subtype.ext
    apply Ordinal.ToType.mk.symm.injective
    exact Subtype.ext (congrArg Subtype.val h : (emb β₁).1 = (emb β₂).1)
  exact hemb.countable

private theorem nonempty_omegaOneIndex : Nonempty OmegaOneIndex.{u} := by
  by_contra h
  rw [not_nonempty_iff] at h
  let f : OmegaOneIndex.{u} → ℕ := fun x ↦ isEmptyElim x
  have hf : Function.Injective f := fun x ↦ isEmptyElim x
  exact not_countable_omegaOneIndex hf.countable

private theorem exists_gt_omegaOneIndex (α : OmegaOneIndex.{u}) :
    ∃ β : OmegaOneIndex.{u}, α < β := by
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set OmegaOneIndex.{u}) = insert α (Set.Iio α) := by
    ext β
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_Iio, true_iff]
    exact eq_or_lt_of_le (h β)
  have hcnt_iio : (Set.Iio α).Countable := Set.countable_coe_iff.mp (countable_Iio_omegaOneIndex α)
  have hcnt_univ : (Set.univ : Set OmegaOneIndex.{u}).Countable :=
    huniv ▸ hcnt_iio.insert α
  exact not_countable_omegaOneIndex (Set.countable_univ_iff.mp hcnt_univ)

private theorem exists_upperBound_nat_omegaOneIndex (f : ℕ → OmegaOneIndex.{u}) :
    ∃ β : OmegaOneIndex.{u}, ∀ n : ℕ, f n ≤ β := by
  let S : Set OmegaOneIndex.{u} := ⋃ n : ℕ, insert (f n) (Set.Iio (f n))
  have hS : S.Countable := Set.countable_iUnion fun n ↦
    (Set.countable_coe_iff.mp (countable_Iio_omegaOneIndex (f n))).insert (f n)
  have hne : S ≠ Set.univ := fun heq ↦
    not_countable_omegaOneIndex (Set.countable_univ_iff.mp (heq ▸ hS))
  obtain ⟨β, hβ⟩ : ∃ β, β ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_of_forall hall)
  refine ⟨β, fun n ↦ ?_⟩
  have hn : β ∉ insert (f n) (Set.Iio (f n)) := fun hm ↦ hβ (Set.mem_iUnion.mpr ⟨n, hm⟩)
  have hnotle : ¬ β ≤ f n := fun hle ↦
    hn ((eq_or_lt_of_le hle).imp_right fun hlt ↦ hlt)
  exact le_of_not_ge hnotle

/-- For `α < ω₁`, `coinfiniteInj α` is the carrier `X_α` (`inverse_limits_note.tex:L132`) of
injective maps `Set.Iio α → ℕ` whose range has infinite complement in `ℕ`. -/
private def coinfiniteInj (α : OmegaOneIndex.{u}) : Type u :=
  { x : Set.Iio α → ℕ // Function.Injective x ∧ (Set.range x)ᶜ.Infinite }

private theorem nonempty_coinfiniteInj (α : OmegaOneIndex.{u}) :
    Nonempty (coinfiniteInj α) := by
  have _ : Countable (Set.Iio α) := countable_Iio_omegaOneIndex α
  obtain ⟨g, hg⟩ := exists_injective_nat (Set.Iio α)
  refine ⟨⟨fun γ ↦ 2 * g γ, fun γ₁ γ₂ h ↦ hg ?_, ?_⟩⟩
  · change 2 * g γ₁ = 2 * g γ₂ at h
    omega
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
      (fun k₁ k₂ h ↦ by change 2 * k₁ + 1 = 2 * k₂ + 1 at h; omega) fun k ↦ ?_
    rintro ⟨γ, hγ⟩
    change 2 * g γ = 2 * k + 1 at hγ
    omega

/-- Restriction map `ρ_{αβ} : X_β → X_α` (`inverse_limits_note.tex:L134`) for `α ≤ β < ω₁`. -/
private def coinfiniteInjRestrict {α β : OmegaOneIndex.{u}} (h : α ≤ β)
    (x : coinfiniteInj β) : coinfiniteInj α :=
  ⟨fun γ ↦ x.1 ⟨γ.1, lt_of_lt_of_le γ.2 h⟩,
    fun γ₁ γ₂ hγ ↦ by
      have heq := x.2.1 hγ
      exact Subtype.ext (congrArg (Subtype.val : Set.Iio β → _) heq),
    x.2.2.mono (Set.compl_subset_compl.mpr fun n hn ↦ by
      rcases hn with ⟨γ, rfl⟩
      exact ⟨⟨γ.1, lt_of_lt_of_le γ.2 h⟩, rfl⟩)⟩

private theorem coinfiniteInjRestrict_refl (α : OmegaOneIndex.{u}) (x : coinfiniteInj α) :
    coinfiniteInjRestrict le_rfl x = x :=
  Subtype.ext rfl

private theorem coinfiniteInjRestrict_comp {α β γ : OmegaOneIndex.{u}}
    (h₁ : α ≤ β) (h₂ : β ≤ γ) (x : coinfiniteInj γ) :
    coinfiniteInjRestrict h₁ (coinfiniteInjRestrict h₂ x) =
      coinfiniteInjRestrict (h₁.trans h₂) x :=
  Subtype.ext rfl

private theorem surjective_coinfiniteInjRestrict {α β : OmegaOneIndex.{u}} (h : α ≤ β) :
    Function.Surjective (coinfiniteInjRestrict h) := by
  classical
  intro x
  have _ : Infinite ↥(Set.range x.1)ᶜ := x.2.2.to_subtype
  let embC : ℕ ↪ ↥(Set.range x.1)ᶜ := Infinite.natEmbedding ↥(Set.range x.1)ᶜ
  have _ : Countable (Set.Iio β) := countable_Iio_omegaOneIndex β
  obtain ⟨g, hg⟩ := exists_injective_nat (Set.Iio β)
  let yFun : Set.Iio β → ℕ := fun γ ↦
    if hγ : γ.1 < α then x.1 ⟨γ.1, hγ⟩ else (embC (2 * g γ)).1
  have hy_inj : Function.Injective yFun := by
    intro γ₁ γ₂ heq
    dsimp only [yFun] at heq
    by_cases h₁ : γ₁.1 < α <;> by_cases h₂ : γ₂.1 < α
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      have hx_eq := x.2.1 heq
      exact Subtype.ext (congrArg (Subtype.val : Set.Iio α → _) hx_eq)
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      exact False.elim ((embC (2 * g γ₂)).2 ⟨⟨γ₁.1, h₁⟩, heq⟩)
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      exact False.elim ((embC (2 * g γ₁)).2 ⟨⟨γ₂.1, h₂⟩, heq.symm⟩)
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      have hemb : 2 * g γ₁ = 2 * g γ₂ := embC.injective (Subtype.ext heq)
      exact hg (by omega)
  have hy_inf : (Set.range yFun)ᶜ.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (embC (2 * k + 1)).1)
      (fun k₁ k₂ hk ↦ by
        have := embC.injective (Subtype.ext hk)
        omega)
      fun k ↦ ?_
    rintro ⟨γ, hγ⟩
    dsimp only [yFun] at hγ
    by_cases hlt : γ.1 < α
    · simp only [hlt, ↓reduceDIte] at hγ
      exact (embC (2 * k + 1)).2 ⟨⟨γ.1, hlt⟩, hγ⟩
    · simp only [hlt, ↓reduceDIte] at hγ
      have := embC.injective (Subtype.ext hγ)
      omega
  refine ⟨⟨yFun, hy_inj, hy_inf⟩, Subtype.ext (funext fun γ ↦ ?_)⟩
  have hlt : γ.1 < α := γ.2
  change (if hγ : γ.1 < α then x.1 ⟨γ.1, hγ⟩ else _) = x.1 γ
  simp only [hlt, ↓reduceDIte]

private theorem not_exists_compatible_coinfiniteInj :
    ¬ ∃ x : ∀ α : OmegaOneIndex.{u}, coinfiniteInj α,
        ∀ ⦃α β : OmegaOneIndex.{u}⦄ (h : α ≤ β), coinfiniteInjRestrict h (x β) = x α := by
  rintro ⟨x, hx⟩
  choose nxt hnxt using exists_gt_omegaOneIndex
  let F : OmegaOneIndex.{u} → ℕ := fun α ↦ (x (nxt α)).1 ⟨α, hnxt α⟩
  have hF : Function.Injective F := by
    intro α₁ α₂ heq
    by_contra hne
    let β : OmegaOneIndex.{u} := max (nxt α₁) (nxt α₂)
    have h₁ : nxt α₁ ≤ β := le_max_left _ _
    have h₂ : nxt α₂ ≤ β := le_max_right _ _
    have hc₁ : (x (nxt α₁)).1 ⟨α₁, hnxt α₁⟩ = (x β).1 ⟨α₁, lt_of_lt_of_le (hnxt α₁) h₁⟩ :=
      (congrFun (congrArg Subtype.val (hx h₁)) ⟨α₁, hnxt α₁⟩).symm
    have hc₂ : (x (nxt α₂)).1 ⟨α₂, hnxt α₂⟩ = (x β).1 ⟨α₂, lt_of_lt_of_le (hnxt α₂) h₂⟩ :=
      (congrFun (congrArg Subtype.val (hx h₂)) ⟨α₂, hnxt α₂⟩).symm
    have hβeq : (x β).1 ⟨α₁, lt_of_lt_of_le (hnxt α₁) h₁⟩ =
        (x β).1 ⟨α₂, lt_of_lt_of_le (hnxt α₂) h₂⟩ := hc₁.symm.trans (heq.trans hc₂)
    exact hne (congrArg Subtype.val ((x β).2.1 hβeq))
  exact not_countable_omegaOneIndex hF.countable

private theorem support_mapDomain_subset_image {A B D : Type u} [AddCommGroup D] [DecidableEq B]
    (g : A → B) (w : A →₀ D) :
    (Finsupp.mapDomain g w).support ⊆ w.support.image g := by
  intro b hb
  have hne : Finsupp.mapDomain g w b ≠ 0 := Finsupp.mem_support_iff.mp hb
  rw [Finsupp.mapDomain, Finsupp.sum_apply] at hne
  obtain ⟨a, ha, hsingle⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hga : g a = b := by
    by_contra hne_b
    exact hsingle (Finsupp.single_eq_of_ne' hne_b)
  exact Finset.mem_image.mpr ⟨a, ha, hga⟩

private theorem eq_zero_of_compatible_finsupp_coinfiniteInj {D : Type u} [AddCommGroup D]
    (v : ∀ α : OmegaOneIndex.{u}, coinfiniteInj α →₀ D)
    (hv : ∀ ⦃α β : OmegaOneIndex.{u}⦄ (h : α ≤ β),
      Finsupp.mapDomain (coinfiniteInjRestrict h) (v β) = v α) :
    ∀ α : OmegaOneIndex.{u}, v α = 0 := by
  classical
  have hsupp_sub : ∀ ⦃α β : OmegaOneIndex.{u}⦄ (h : α ≤ β),
      (v α).support ⊆ (v β).support.image (coinfiniteInjRestrict h) := by
    intro α β h x hx
    rw [← hv h] at hx
    exact support_mapDomain_subset_image (coinfiniteInjRestrict h) (v β) hx
  have hcard_mono : ∀ ⦃α β : OmegaOneIndex.{u}⦄ (h : α ≤ β),
      (v α).support.card ≤ (v β).support.card :=
    fun α β h ↦ (Finset.card_le_card (hsupp_sub h)).trans Finset.card_image_le
  have hbdd : BddAbove (Set.range fun α : OmegaOneIndex.{u} ↦ (v α).support.card) := by
    by_contra hnb
    rw [not_bddAbove_iff] at hnb
    have hex : ∀ n : ℕ, ∃ α : OmegaOneIndex.{u}, n < (v α).support.card := fun n ↦ by
      obtain ⟨_, ⟨α, rfl⟩, hlt⟩ := hnb n
      exact ⟨α, hlt⟩
    choose seq hseq using hex
    obtain ⟨β, hβ⟩ := exists_upperBound_nat_omegaOneIndex seq
    exact Nat.lt_irrefl _ (lt_of_lt_of_le (hseq (v β).support.card) (hcard_mono (hβ _)))
  have _ : Nonempty OmegaOneIndex.{u} := nonempty_omegaOneIndex
  let M : ℕ := sSup (Set.range fun α : OmegaOneIndex.{u} ↦ (v α).support.card)
  have hM_mem : M ∈ Set.range (fun α : OmegaOneIndex.{u} ↦ (v α).support.card) :=
    Nat.sSup_mem (Set.range_nonempty _) hbdd
  obtain ⟨α₀, hα₀⟩ := hM_mem
  have hcard_eq : ∀ {β : OmegaOneIndex.{u}}, α₀ ≤ β → (v β).support.card = M := fun {β} hβ ↦
    le_antisymm (le_csSup hbdd ⟨β, rfl⟩) (hα₀ ▸ hcard_mono hβ)
  have himg_eq : ∀ {α β : OmegaOneIndex.{u}}, α₀ ≤ α → (h : α ≤ β) →
      (v β).support.image (coinfiniteInjRestrict h) = (v α).support := by
    intro α β h₀ h
    refine (Finset.eq_of_subset_of_card_le (hsupp_sub h) ?_).symm
    rw [hcard_eq h₀]
    exact Finset.card_image_le.trans (hcard_eq (h₀.trans h)).le
  have hinj_on : ∀ {α β : OmegaOneIndex.{u}}, α₀ ≤ α → (h : α ≤ β) →
      Set.InjOn (coinfiniteInjRestrict h) ↑(v β).support := by
    intro α β h₀ h
    rw [← Finset.card_image_iff, himg_eq h₀ h, hcard_eq h₀, hcard_eq (h₀.trans h)]
  by_cases hM0 : M = 0
  · intro α
    obtain ⟨β, hβ⟩ : ∃ β, α ≤ β ∧ α₀ ≤ β := ⟨max α α₀, le_max_left _ _, le_max_right _ _⟩
    have hc0 : (v α).support.card = 0 :=
      Nat.eq_zero_of_le_zero ((hcard_mono hβ.1).trans (hcard_eq hβ.2).le |>.trans hM0.le)
    exact Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hc0)
  · exfalso
    have hne0 : (v α₀).support.Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero (hα₀.trans_ne hM0))
    obtain ⟨x₀, hx₀⟩ := hne0
    have hex_pre : ∀ {β : OmegaOneIndex.{u}} (h : α₀ ≤ β),
        ∃ y ∈ (v β).support, coinfiniteInjRestrict h y = x₀ := by
      intro β h
      have hx_img : x₀ ∈ (v β).support.image (coinfiniteInjRestrict h) := by
        rwa [himg_eq le_rfl h]
      exact Finset.mem_image.mp hx_img
    let thread : ∀ β : OmegaOneIndex.{u}, coinfiniteInj β := fun β ↦
      if h : α₀ ≤ β then (hex_pre h).choose
      else coinfiniteInjRestrict (le_of_not_ge h) x₀
    refine not_exists_compatible_coinfiniteInj ⟨thread, fun α β h ↦ ?_⟩
    dsimp only [thread]
    by_cases hα : α₀ ≤ α
    · have hβ : α₀ ≤ β := hα.trans h
      simp only [hβ, hα, ↓reduceDIte]
      have hyβ_mem : (hex_pre hβ).choose ∈ (v β).support := (hex_pre hβ).choose_spec.1
      have hyβ_eq : coinfiniteInjRestrict hβ (hex_pre hβ).choose = x₀ :=
        (hex_pre hβ).choose_spec.2
      have hyα_mem : (hex_pre hα).choose ∈ (v α).support := (hex_pre hα).choose_spec.1
      have hyα_eq : coinfiniteInjRestrict hα (hex_pre hα).choose = x₀ :=
        (hex_pre hα).choose_spec.2
      have himg_mem : coinfiniteInjRestrict h (hex_pre hβ).choose ∈ (v α).support := by
        rw [← himg_eq hα h]
        exact Finset.mem_image_of_mem _ hyβ_mem
      refine hinj_on le_rfl hα himg_mem hyα_mem ?_
      rw [coinfiniteInjRestrict_comp hα h, hyβ_eq, hyα_eq]
    · by_cases hβ : α₀ ≤ β
      · simp only [hβ, hα, ↓reduceDIte]
        have hyβ_eq : coinfiniteInjRestrict hβ (hex_pre hβ).choose = x₀ :=
          (hex_pre hβ).choose_spec.2
        have hle : α ≤ α₀ := le_of_not_ge hα
        calc
          coinfiniteInjRestrict h (hex_pre hβ).choose
              = coinfiniteInjRestrict hle (coinfiniteInjRestrict hβ (hex_pre hβ).choose) :=
                (coinfiniteInjRestrict_comp hle hβ _).symm
          _ = coinfiniteInjRestrict hle x₀ := congrArg (coinfiniteInjRestrict hle) hyβ_eq
      · simp only [hβ, hα, ↓reduceDIte, coinfiniteInjRestrict_comp h (le_of_not_ge hβ)]

end OmegaOneCombinatorics

/-! ### 2. Proof of Theorem A (`\label{sec:presentations}`, `inverse_limits_note.tex:L63-66`) -/

section TheoremA

@[instance_reducible]
private noncomputable def divisibleByIntFinsupp (ι : Type*) (D : Type u)
    [AddCommGroup D] [DivisibleBy D ℤ] : DivisibleBy (ι →₀ D) ℤ :=
  divisibleByOfSMulRightSurj (ι →₀ D) ℤ fun {n} hn v ↦ by
    classical
    let divFn : D → D := fun d ↦ if d = 0 then 0 else DivisibleBy.div d n
    have hdiv0 : divFn 0 = 0 := by simp [divFn]
    refine ⟨v.mapRange divFn hdiv0, ?_⟩
    ext i
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, divFn]
    by_cases h0 : v i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact DivisibleBy.div_cancel (v i) hn

private theorem module_injective_of_retract {R A B : Type u} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module.Injective R B]
    (i : A →ₗ[R] B) (r : B →ₗ[R] A) (hri : r.comp i = LinearMap.id) :
    Module.Injective R A where
  out X Y _ _ _ _ f hf g := by
    obtain ⟨h, hh⟩ := Module.Injective.out f hf (i.comp g)
    refine ⟨r.comp h, fun x ↦ ?_⟩
    calc
      (r.comp h) (f x) = r (h (f x)) := rfl
      _ = r (i (g x)) := congrArg r (hh x)
      _ = g x := LinearMap.congr_fun hri (g x)

/-- **Theorem A** (`inverse_limits_note.tex:L63-66`, explicit inverse-system form): for every
associative ring `R` and left `R`-module `M`, there is an `ω₁`-indexed inverse system
`(I α, p hαβ)` (`α ≤ β` in `OmegaOneIndex.{u}`) of injective left `R`-modules whose connecting
maps `p hαβ : I β →ₗ[R] I α` are split epimorphisms (`∃ s, (p hαβ).comp s = LinearMap.id`) and
whose compatible-thread submodule `omega1LimitSubmodule p` is `R`-linearly isomorphic to `M`. -/
theorem exists_omega1_splitEpi_injective_system (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ (I : OmegaOneIndex.{u} → Type u)
      (_ : ∀ α, AddCommGroup (I α)) (_ : ∀ α, Module R (I α))
      (_ : ∀ α, Module.Injective R (I α))
      (p : ∀ ⦃α β : OmegaOneIndex.{u}⦄, α ≤ β → I β →ₗ[R] I α),
      (∀ α, p (le_refl α) = LinearMap.id) ∧
      (∀ ⦃α β γ : OmegaOneIndex.{u}⦄ (h₁ : α ≤ β) (h₂ : β ≤ γ),
        (p h₁).comp (p h₂) = p (h₁.trans h₂)) ∧
      (∀ ⦃α β : OmegaOneIndex.{u}⦄ (h : α ≤ β),
        ∃ s : I α →ₗ[R] I β, (p h).comp s = LinearMap.id) ∧
      Nonempty (M ≃ₗ[R] omega1LimitSubmodule p) := by
  classical
  obtain ⟨E, instAGE, instModE, instInjE, D, instAGD, instDivD, ι, j, f, _, _, _, _, ⟨eM⟩⟩ :=
    exists_injective_copresentation R M
  let C := ModuleCat.coextendScalars.{0, u, u} (Int.castRingHom R)
  let V : OmegaOneIndex.{u} → Type u := fun α ↦ coinfiniteInj α →₀ D
  have hDivV : ∀ α, DivisibleBy (V α) ℤ := fun α ↦ divisibleByIntFinsupp (coinfiniteInj α) D
  let ε : ∀ α, V α →ₗ[ℤ] D := fun α ↦ Finsupp.lsum ℤ fun _ ↦ LinearMap.id
  let uMap : ∀ ⦃α β : OmegaOneIndex.{u}⦄, α ≤ β → V β →ₗ[ℤ] V α :=
    fun _ _ h ↦ Finsupp.lmapDomain D ℤ (coinfiniteInjRestrict h)
  have hu_id : ∀ α, uMap (le_refl α) = LinearMap.id := fun α ↦ by
    apply Finsupp.lhom_ext
    intro x y
    change Finsupp.mapDomain (coinfiniteInjRestrict le_rfl) (Finsupp.single x y) =
      Finsupp.single x y
    rw [Finsupp.mapDomain_single, coinfiniteInjRestrict_refl]
  have hu_comp : ∀ ⦃α β γ : OmegaOneIndex.{u}⦄ (h₁ : α ≤ β) (h₂ : β ≤ γ),
      (uMap h₁).comp (uMap h₂) = uMap (h₁.trans h₂) := fun α β γ h₁ h₂ ↦ by
    apply Finsupp.lhom_ext
    intro x y
    change Finsupp.mapDomain (coinfiniteInjRestrict h₁)
        (Finsupp.mapDomain (coinfiniteInjRestrict h₂) (Finsupp.single x y)) =
      Finsupp.mapDomain (coinfiniteInjRestrict (h₁.trans h₂)) (Finsupp.single x y)
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      coinfiniteInjRestrict_comp]
  have hε_u : ∀ ⦃α β : OmegaOneIndex.{u}⦄ (h : α ≤ β), (ε α).comp (uMap h) = ε β := by
    intro α β h
    apply Finsupp.lhom_ext
    intro x d
    change ε α (Finsupp.mapDomain (coinfiniteInjRestrict h) (Finsupp.single x d)) =
      ε β (Finsupp.single x d)
    rw [Finsupp.mapDomain_single]
    dsimp only [ε]
    rw [Finsupp.lsum_apply, Finsupp.lsum_apply]
    simp
  let H : OmegaOneIndex.{u} → Type u := fun α ↦ C.obj (ModuleCat.of ℤ (V α))
  let CD : Type u := C.obj (ModuleCat.of ℤ D)
  have hInjH : ∀ α, Module.Injective R (H α) := fun α ↦
    @module_injective_coextendScalars_int_of_divisible R (V α) _ _ (hDivV α)
  let q : ∀ α, H α →ₗ[R] CD := fun α ↦ (C.map (ModuleCat.ofHom (ε α))).hom
  let cu : ∀ ⦃α β : OmegaOneIndex.{u}⦄, α ≤ β → H β →ₗ[R] H α :=
    fun _ _ h ↦ (C.map (ModuleCat.ofHom (uMap h))).hom
  have hcu_id : ∀ α, cu (le_refl α) = LinearMap.id := fun α ↦ by
    have : ModuleCat.ofHom (uMap (le_refl α)) = 𝟙 (ModuleCat.of ℤ (V α)) :=
      ModuleCat.hom_ext (hu_id α)
    change (C.map (ModuleCat.ofHom (uMap (le_refl α)))).hom = LinearMap.id
    rw [this, C.map_id]
    rfl
  have hcu_comp : ∀ ⦃α β γ : OmegaOneIndex.{u}⦄ (h₁ : α ≤ β) (h₂ : β ≤ γ),
      (cu h₁).comp (cu h₂) = cu (h₁.trans h₂) := fun α β γ h₁ h₂ ↦ by
    have : ModuleCat.ofHom (uMap h₂) ≫ ModuleCat.ofHom (uMap h₁) =
        ModuleCat.ofHom (uMap (h₁.trans h₂)) := ModuleCat.hom_ext (hu_comp h₁ h₂)
    change (C.map (ModuleCat.ofHom (uMap h₂)) ≫ C.map (ModuleCat.ofHom (uMap h₁))).hom = _
    rw [← C.map_comp, this]
  have hq_cu : ∀ ⦃α β : OmegaOneIndex.{u}⦄ (h : α ≤ β), (q α).comp (cu h) = q β := by
    intro α β h
    have : ModuleCat.ofHom (uMap h) ≫ ModuleCat.ofHom (ε α) = ModuleCat.ofHom (ε β) :=
      ModuleCat.hom_ext (hε_u h)
    change (C.map (ModuleCat.ofHom (uMap h)) ≫ C.map (ModuleCat.ofHom (ε α))).hom = _
    rw [← C.map_comp, this]
  let Isub : ∀ α, Submodule R (E × H α) := fun α ↦
    LinearMap.ker (f.comp (LinearMap.fst R E (H α)) - (q α).comp (LinearMap.snd R E (H α)))
  let I : OmegaOneIndex.{u} → Type u := fun α ↦ Isub α
  have hmemI : ∀ {α} (eh : E × H α), eh ∈ Isub α ↔ f eh.1 = q α eh.2 := fun eh ↦ by
    simp [Isub, LinearMap.mem_ker, sub_eq_zero]
  have hInjI : ∀ α, Module.Injective R (I α) := fun α ↦ by
    let x₀ : coinfiniteInj α := (nonempty_coinfiniteInj α).some
    let σZ : D →ₗ[ℤ] V α := Finsupp.lsingle x₀
    have hεσ : (ε α).comp σZ = LinearMap.id := by
      ext d
      change ε α (Finsupp.single x₀ d) = d
      dsimp only [ε]
      rw [Finsupp.lsum_apply]
      simp
    let σR : CD →ₗ[R] H α := (C.map (ModuleCat.ofHom σZ)).hom
    have hqσ : (q α).comp σR = LinearMap.id := by
      have : ModuleCat.ofHom σZ ≫ ModuleCat.ofHom (ε α) = 𝟙 (ModuleCat.of ℤ D) :=
        ModuleCat.hom_ext hεσ
      change (C.map (ModuleCat.ofHom σZ) ≫ C.map (ModuleCat.ofHom (ε α))).hom = LinearMap.id
      rw [← C.map_comp, this, C.map_id]
      rfl
    have hInjKer : Module.Injective R (LinearMap.ker (q α)) := by
      let projKer : H α →ₗ[R] LinearMap.ker (q α) :=
        (LinearMap.id - σR.comp (q α)).codRestrict (LinearMap.ker (q α)) fun h ↦ by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
          have hqσh : q α (σR (q α h)) = q α h := LinearMap.congr_fun hqσ (q α h)
          change q α h - q α (σR (q α h)) = 0
          rw [hqσh, sub_self]
      refine @module_injective_of_retract R (LinearMap.ker (q α)) (H α) _ _ _ _ _ (hInjH α)
        (LinearMap.ker (q α)).subtype projKer ?_
      apply LinearMap.ext
      rintro ⟨h, hh⟩
      apply Subtype.ext
      have hqh : q α h = 0 := LinearMap.mem_ker.mp hh
      change h - σR (q α h) = h
      rw [hqh, map_zero, sub_zero]
    have hInjProd : Module.Injective R (E × LinearMap.ker (q α)) :=
      @module_injective_prod R _ E (LinearMap.ker (q α)) _ _ _ _ instInjE hInjKer
    let toProd : I α →ₗ[R] E × LinearMap.ker (q α) :=
      ((LinearMap.fst R E (H α)).comp (Isub α).subtype).prod
        (((LinearMap.snd R E (H α)).comp (Isub α).subtype -
          (σR.comp f).comp ((LinearMap.fst R E (H α)).comp (Isub α).subtype)).codRestrict
          (LinearMap.ker (q α)) fun z ↦ by
            have hz : f z.1.1 = q α z.1.2 := (hmemI z.1).mp z.2
            have hqσf : q α (σR (f z.1.1)) = f z.1.1 := LinearMap.congr_fun hqσ (f z.1.1)
            rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
            change q α z.1.2 - q α (σR (f z.1.1)) = 0
            rw [hqσf, hz, sub_self])
    let fromProd : (E × LinearMap.ker (q α)) →ₗ[R] I α :=
      ((LinearMap.fst R E (LinearMap.ker (q α))).prod
        ((LinearMap.ker (q α)).subtype.comp (LinearMap.snd R E (LinearMap.ker (q α))) +
          (σR.comp f).comp (LinearMap.fst R E (LinearMap.ker (q α))))).codRestrict (Isub α)
        fun ek ↦ by
          rw [hmemI]
          change f ek.1 = q α (ek.2.1 + σR (f ek.1))
          have hk0 : q α ek.2.1 = 0 := ek.2.2
          have hqσf : q α (σR (f ek.1)) = f ek.1 := LinearMap.congr_fun hqσ (f ek.1)
          rw [map_add, hk0, hqσf, zero_add]
    refine @module_injective_of_retract R (I α) (E × LinearMap.ker (q α)) _ _ _ _ _ hInjProd
      toProd fromProd ?_
    apply LinearMap.ext
    rintro ⟨⟨e, h⟩, heh⟩
    apply Subtype.ext
    exact Prod.ext rfl (sub_add_cancel h (σR (f e)))
  let p : ∀ ⦃α β : OmegaOneIndex.{u}⦄, α ≤ β → I β →ₗ[R] I α := fun α β h ↦
    (((LinearMap.fst R E (H β)).comp (Isub β).subtype).prod
      ((cu h).comp ((LinearMap.snd R E (H β)).comp (Isub β).subtype))).codRestrict (Isub α)
      fun z ↦ by
        rw [hmemI]
        change f z.1.1 = q α (cu h z.1.2)
        have hqc : q α (cu h z.1.2) = q β z.1.2 := LinearMap.congr_fun (hq_cu h) z.1.2
        rw [hqc]
        exact (hmemI z.1).mp z.2
  have hp_id : ∀ α, p (le_refl α) = LinearMap.id := fun α ↦ by
    apply LinearMap.ext
    rintro ⟨⟨e, h⟩, heh⟩
    apply Subtype.ext
    exact Prod.ext rfl (LinearMap.congr_fun (hcu_id α) h)
  have hp_comp : ∀ ⦃α β γ : OmegaOneIndex.{u}⦄ (h₁ : α ≤ β) (h₂ : β ≤ γ),
      (p h₁).comp (p h₂) = p (h₁.trans h₂) := fun α β γ h₁ h₂ ↦ by
    apply LinearMap.ext
    rintro ⟨⟨e, h⟩, heh⟩
    apply Subtype.ext
    exact Prod.ext rfl (LinearMap.congr_fun (hcu_comp h₁ h₂) h)
  have hp_split : ∀ ⦃α β : OmegaOneIndex.{u}⦄ (h : α ≤ β),
      ∃ s : I α →ₗ[R] I β, (p h).comp s = LinearMap.id := fun α β h ↦ by
    choose sec hsec using surjective_coinfiniteInjRestrict h
    let tMap : V α →ₗ[ℤ] V β := Finsupp.lmapDomain D ℤ sec
    have hut : (uMap h).comp tMap = LinearMap.id := by
      apply Finsupp.lhom_ext
      intro x d
      change Finsupp.mapDomain (coinfiniteInjRestrict h) (Finsupp.mapDomain sec
        (Finsupp.single x d)) = Finsupp.single x d
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, hsec x]
    have hεt : (ε β).comp tMap = ε α := by
      apply Finsupp.lhom_ext
      intro x d
      change ε β (Finsupp.mapDomain sec (Finsupp.single x d)) = ε α (Finsupp.single x d)
      rw [Finsupp.mapDomain_single]
      dsimp only [ε]
      rw [Finsupp.lsum_apply, Finsupp.lsum_apply]
      simp
    let ct : H α →ₗ[R] H β := (C.map (ModuleCat.ofHom tMap)).hom
    have hcut : (cu h).comp ct = LinearMap.id := by
      have : ModuleCat.ofHom tMap ≫ ModuleCat.ofHom (uMap h) = 𝟙 (ModuleCat.of ℤ (V α)) :=
        ModuleCat.hom_ext hut
      change (C.map (ModuleCat.ofHom tMap) ≫ C.map (ModuleCat.ofHom (uMap h))).hom = LinearMap.id
      rw [← C.map_comp, this, C.map_id]
      rfl
    have hqct : (q β).comp ct = q α := by
      have : ModuleCat.ofHom tMap ≫ ModuleCat.ofHom (ε β) = ModuleCat.ofHom (ε α) :=
        ModuleCat.hom_ext hεt
      change (C.map (ModuleCat.ofHom tMap) ≫ C.map (ModuleCat.ofHom (ε β))).hom = _
      rw [← C.map_comp, this]
    let s : I α →ₗ[R] I β :=
      (((LinearMap.fst R E (H α)).comp (Isub α).subtype).prod
        (ct.comp ((LinearMap.snd R E (H α)).comp (Isub α).subtype))).codRestrict (Isub β)
        fun z ↦ by
          rw [hmemI]
          have hqctz : q β (ct z.1.2) = q α z.1.2 := LinearMap.congr_fun hqct z.1.2
          change f z.1.1 = q β (ct z.1.2)
          rw [hqctz]
          exact (hmemI z.1).mp z.2
    refine ⟨s, ?_⟩
    apply LinearMap.ext
    rintro ⟨⟨e, h₀⟩, heh⟩
    apply Subtype.ext
    exact Prod.ext rfl (LinearMap.congr_fun hcut h₀)
  let α₀ : OmegaOneIndex.{u} := nonempty_omegaOneIndex.some
  have hzeroH : ∀ (x : omega1LimitSubmodule p) (α : OmegaOneIndex.{u}),
      (x.1 α).1.2 = 0 := by
    intro x α
    apply ModuleCat.CoextendScalars.ext
    apply LinearMap.ext
    intro (r : R)
    change (x.1 α).1.2 r = 0
    refine eq_zero_of_compatible_finsupp_coinfiniteInj (fun β ↦ (x.1 β).1.2 r) (fun γ δ h ↦ ?_) α
    have hcompat : cu h (x.1 δ).1.2 = (x.1 γ).1.2 :=
      congrArg (fun z : I γ ↦ z.1.2) (x.2 h)
    exact congrArg (fun w : H γ ↦ w r) hcompat
  have he_const : ∀ (x : omega1LimitSubmodule p) (α : OmegaOneIndex.{u}),
      (x.1 α).1.1 = (x.1 α₀).1.1 := by
    intro x α
    rcases le_total α α₀ with h | h
    · exact (congrArg (fun z : I α ↦ z.1.1) (x.2 h)).symm
    · exact congrArg (fun z : I α₀ ↦ z.1.1) (x.2 h)
  let toLim : LinearMap.ker f →ₗ[R] omega1LimitSubmodule p :=
    { toFun := fun e ↦
        ⟨fun α ↦ ⟨(e.1, 0), by
          rw [hmemI, show f e.1 = 0 from e.2, map_zero]⟩,
         fun α β h ↦ Subtype.ext (Prod.ext rfl (map_zero (cu h)))⟩
      map_add' := fun e₁ e₂ ↦ Subtype.ext <| funext fun _ ↦
        Subtype.ext <| Prod.ext rfl (zero_add (0 : H _)).symm
      map_smul' := fun r e ↦ Subtype.ext <| funext fun _ ↦
        Subtype.ext <| Prod.ext rfl (smul_zero r).symm }
  let fromLim : omega1LimitSubmodule p →ₗ[R] LinearMap.ker f :=
    { toFun := fun x ↦ ⟨(x.1 α₀).1.1, by
        rw [LinearMap.mem_ker]
        have hz : f (x.1 α₀).1.1 = q α₀ (x.1 α₀).1.2 := (hmemI (x.1 α₀).1).mp (x.1 α₀).2
        rw [hz, hzeroH x α₀, map_zero]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have eqvLim : LinearMap.ker f ≃ₗ[R] omega1LimitSubmodule p :=
    LinearEquiv.ofLinearMap toLim fromLim
      (LinearMap.ext fun x ↦ Subtype.ext <| funext fun α ↦ Subtype.ext <| Prod.ext
        (he_const x α).symm (hzeroH x α).symm)
      (LinearMap.ext fun _ ↦ rfl)
  exact ⟨I, inferInstance, inferInstance, hInjI, p, hp_id, hp_comp, hp_split,
    ⟨eM.trans eqvLim⟩⟩

/-- **Theorem A** (`inverse_limits_note.tex:L63-66`, categorical inverse-limit form): for every
associative ring `R` and left `R`-module `M`, there is an `ω₁`-indexed diagram
`F : (OmegaOneIndex.{u})ᵒᵖ ⥤ ModuleCat.{u} R` of injective objects whose transition morphisms are
split epimorphisms and whose limit in `ModuleCat.{u} R` is isomorphic to `ModuleCat.of R M`. -/
theorem theorem_a (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ F : (OmegaOneIndex.{u})ᵒᵖ ⥤ ModuleCat.{u} R,
      (∀ α : OmegaOneIndex.{u}, CategoryTheory.Injective (F.obj (op α))) ∧
      (∀ ⦃α β : OmegaOneIndex.{u}⦄ (h : α ≤ β),
        CategoryTheory.IsSplitEpi (F.map (homOfLE h).op)) ∧
      Nonempty (ModuleCat.of R M ≅ limit F) := by
  obtain ⟨I, _, _, hInj, p, hp_id, hp_comp, hp_split, ⟨eM⟩⟩ :=
    exists_omega1_splitEpi_injective_system R M
  let F : (OmegaOneIndex.{u})ᵒᵖ ⥤ ModuleCat.{u} R :=
    { obj := fun α ↦ ModuleCat.of R (I α.unop)
      map := fun {α β} f ↦ ModuleCat.ofHom (p (leOfHom f.unop))
      map_id := fun α ↦ ModuleCat.hom_ext (hp_id α.unop)
      map_comp := fun {α β γ} f g ↦
        ModuleCat.hom_ext (hp_comp (leOfHom g.unop) (leOfHom f.unop)).symm }
  let c : Cone F :=
    { pt := ModuleCat.of R (omega1LimitSubmodule p)
      π :=
        { app := fun α ↦ ModuleCat.ofHom ((LinearMap.proj α.unop).comp
            (omega1LimitSubmodule p).subtype)
          naturality := fun {α β} f ↦ by
            ext x
            exact (x.2 (leOfHom f.unop)).symm } }
  let hc : IsLimit c :=
    { lift := fun s ↦ ModuleCat.ofHom <|
        (LinearMap.pi fun α ↦ (s.π.app (op α)).hom).codRestrict (omega1LimitSubmodule p)
          fun y α β h ↦ by
            have hw := s.w (homOfLE h).op
            exact congr(($hw).hom y)
      fac := fun _ _ ↦ by ext; rfl
      uniq := fun s m hm ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        refine Subtype.ext (funext fun α ↦ ?_)
        exact congr(($(hm (op α))).hom y) }
  refine ⟨F, fun α ↦ @Module.injective_object_of_injective_module R (I α) _ _ _ (hInj α),
    fun α β h ↦ ?_, ⟨eM.toModuleIso ≪≫ (limit.isoLimitCone ⟨c, hc⟩).symm⟩⟩
  obtain ⟨s, hs⟩ := hp_split h
  exact ⟨⟨{ section_ := ModuleCat.ofHom s, id := ModuleCat.hom_ext hs }⟩⟩

end TheoremA

/-! ### 3. Remark 2.2 (`\label{rem:countable-split}`, `inverse_limits_note.tex:L206-215`) -/

section RemarkCountableSplit

private theorem module_injective_pi {R : Type u} [Ring R] {K : ℕ → Type u}
    [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)]
    (hK : ∀ n, Module.Injective R (K n)) :
    Module.Injective R (∀ n, K n) where
  out X Y _ _ _ _ f hf g := by
    choose h hh using fun n ↦
      (hK n).out f hf ((LinearMap.proj (R := R) n).comp g)
    exact ⟨LinearMap.pi h, fun x ↦ funext fun n ↦ hh n x⟩

private theorem module_injective_towerLimitSubmodule_of_split
    {R : Type u} [Ring R] {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (hInj : ∀ n, Module.Injective R (I n))
    (p : ∀ n, I (n + 1) →ₗ[R] I n)
    (hsplit : ∀ n, ∃ s : I n →ₗ[R] I (n + 1), (p n).comp s = LinearMap.id) :
    Module.Injective R (towerLimitSubmodule p) := by
  choose s hs using hsplit
  have hInjKer : ∀ n, Module.Injective R (LinearMap.ker (p n)) := fun n ↦ by
    let projKer : I (n + 1) →ₗ[R] LinearMap.ker (p n) :=
      (LinearMap.id - (s n).comp (p n)).codRestrict (LinearMap.ker (p n)) fun x ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
        have hpsx : p n (s n (p n x)) = p n x := LinearMap.congr_fun (hs n) (p n x)
        change p n x - p n (s n (p n x)) = 0
        rw [hpsx, sub_self]
    refine @module_injective_of_retract R (LinearMap.ker (p n)) (I (n + 1)) _ _ _ _ _
      (hInj (n + 1)) (LinearMap.ker (p n)).subtype projKer ?_
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    have hpx : p n x = 0 := LinearMap.mem_ker.mp hx
    change x - s n (p n x) = x
    rw [hpx, map_zero, sub_zero]
  have hInjPi : Module.Injective R (∀ n : ℕ, LinearMap.ker (p n)) :=
    module_injective_pi hInjKer
  have hInjProd : Module.Injective R (I 0 × (∀ n, LinearMap.ker (p n))) :=
    @module_injective_prod R _ (I 0) (∀ n, LinearMap.ker (p n)) _ _ _ _ (hInj 0) hInjPi
  let buildSeq : (I 0 × (∀ n, LinearMap.ker (p n))) → ∀ n, I n :=
    fun y ↦ Nat.rec y.1 (fun n xn ↦ s n xn + (y.2 n).1)
  have hbuild_compat : ∀ (y : I 0 × (∀ n, LinearMap.ker (p n))) (n : ℕ),
      p n (buildSeq y (n + 1)) = buildSeq y n := fun y n ↦ by
    change p n (s n (buildSeq y n) + (y.2 n).1) = buildSeq y n
    have hps : p n (s n (buildSeq y n)) = buildSeq y n :=
      LinearMap.congr_fun (hs n) (buildSeq y n)
    have hpk : p n (y.2 n).1 = 0 := (y.2 n).2
    rw [map_add, hps, hpk, add_zero]
  have hbuild_add : ∀ y₁ y₂ n, buildSeq (y₁ + y₂) n = buildSeq y₁ n + buildSeq y₂ n := by
    intro y₁ y₂ n
    induction n with
    | zero => rfl
    | succ n ih =>
      change s n (buildSeq (y₁ + y₂) n) + (y₁.2 n + y₂.2 n).1 =
        (s n (buildSeq y₁ n) + (y₁.2 n).1) + (s n (buildSeq y₂ n) + (y₂.2 n).1)
      rw [ih, map_add, Submodule.coe_add]
      abel
  have hbuild_smul : ∀ (r : R) y n, buildSeq (r • y) n = r • buildSeq y n := by
    intro r y n
    induction n with
    | zero => rfl
    | succ n ih =>
      change s n (buildSeq (r • y) n) + (r • y.2 n).1 =
        r • (s n (buildSeq y n) + (y.2 n).1)
      rw [ih, map_smul, Submodule.coe_smul, smul_add]
  let fromProd : (I 0 × (∀ n, LinearMap.ker (p n))) →ₗ[R] towerLimitSubmodule p :=
    { toFun := fun y ↦ ⟨buildSeq y, hbuild_compat y⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (funext (hbuild_add y₁ y₂))
      map_smul' := fun r y ↦ Subtype.ext (funext (hbuild_smul r y)) }
  let toProd : towerLimitSubmodule p →ₗ[R] (I 0 × (∀ n, LinearMap.ker (p n))) :=
    (towerLimitProj p 0).prod <| LinearMap.pi fun n ↦
      (towerLimitProj p (n + 1) - (s n).comp (towerLimitProj p n)).codRestrict
        (LinearMap.ker (p n)) fun x ↦ by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
          have hpsx : p n (s n (x.1 n)) = x.1 n := LinearMap.congr_fun (hs n) (x.1 n)
          change p n (x.1 (n + 1)) - p n (s n (x.1 n)) = 0
          rw [x.2 n, hpsx, sub_self]
  refine @module_injective_of_retract R (towerLimitSubmodule p)
    (I 0 × (∀ n, LinearMap.ker (p n))) _ _ _ _ _ hInjProd toProd fromProd ?_
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  have htp1 : (toProd x).1 = x.1 0 := rfl
  have htp2 : ∀ k, ((toProd x).2 k).1 = x.1 (k + 1) - s k (x.1 k) := fun _ ↦ rfl
  change buildSeq (toProd x) n = x.1 n
  induction n with
  | zero => exact htp1
  | succ n ih =>
    change s n (buildSeq (toProd x) n) + ((toProd x).2 n).1 = x.1 (n + 1)
    rw [ih, htp2 n, add_sub_cancel]

private noncomputable def cofinalSeqOfCountableLinearOrder (Λ : Type u)
    [LinearOrder Λ] [Countable Λ] [Nonempty Λ] : ℕ → Λ :=
  let e : ℕ → Λ := (exists_surjective_nat Λ).choose
  Nat.rec (e 0) (fun n cur ↦ max cur (e (n + 1)))

private theorem cofinalSeq_monotone (Λ : Type u) [LinearOrder Λ] [Countable Λ] [Nonempty Λ] :
    Monotone (cofinalSeqOfCountableLinearOrder Λ) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private theorem cofinalSeq_cofinal (Λ : Type u) [LinearOrder Λ] [Countable Λ] [Nonempty Λ]
    (α : Λ) : ∃ n : ℕ, α ≤ cofinalSeqOfCountableLinearOrder Λ n := by
  let e : ℕ → Λ := (exists_surjective_nat Λ).choose
  have he : Function.Surjective e := (exists_surjective_nat Λ).choose_spec
  obtain ⟨n, rfl⟩ := he α
  refine ⟨n, ?_⟩
  cases n with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

private noncomputable def limitIsoCountableCofinal {R : Type u} [Ring R] {Λ : Type u}
    [LinearOrder Λ] [Countable Λ] [Nonempty Λ] (J : Λᵒᵖ ⥤ ModuleCat.{u} R) :
    limit J ≅ ModuleCat.of R
      (towerLimitSubmodule (R := R)
        (I := fun n ↦ (J.obj (op (cofinalSeqOfCountableLinearOrder Λ n)) : Type u))
        (fun n ↦ (J.map (homOfLE (cofinalSeq_monotone Λ (Nat.le_succ n))).op).hom)) := by
  let c := cofinalSeqOfCountableLinearOrder Λ
  let hcMono := cofinalSeq_monotone Λ
  let I : ℕ → Type u := fun n ↦ J.obj (op (c n))
  let p : ∀ n, I (n + 1) →ₗ[R] I n :=
    fun n ↦ (J.map (homOfLE (hcMono (Nat.le_succ n))).op).hom
  have hp_iter : ∀ {m n : ℕ} (h : m ≤ n) (x : towerLimitSubmodule (R := R) (I := I) p),
      (J.map (homOfLE (hcMono h)).op).hom (x.1 n) = x.1 m := by
    intro m n h x
    induction n with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero h
      simp
    | succ n ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · simp
      · have hmn : m ≤ n := Nat.le_of_lt_succ hlt
        have hcomp : (homOfLE (hcMono h)).op =
            (homOfLE (hcMono (Nat.le_succ n))).op ≫ (homOfLE (hcMono hmn)).op := rfl
        rw [hcomp, J.map_comp]
        change (J.map (homOfLE (hcMono hmn)).op).hom (p n (x.1 (n + 1))) = x.1 m
        rw [x.2 n, ih hmn]
  choose idx hidx using cofinalSeq_cofinal Λ
  let appHom : ∀ α : Λ, towerLimitSubmodule (R := R) (I := I) p →ₗ[R]
      (J.obj (op α) : Type u) :=
    fun α ↦ (J.map (homOfLE (hidx α)).op).hom.comp (towerLimitProj (I := I) p (idx α))
  have happ_indep : ∀ (α : Λ) (k : ℕ) (hk : α ≤ c k)
      (x : towerLimitSubmodule (R := R) (I := I) p),
      appHom α x = (J.map (homOfLE hk).op).hom (x.1 k) := by
    intro α k hk x
    let m := max (idx α) k
    have h₁ : idx α ≤ m := le_max_left _ _
    have h₂ : k ≤ m := le_max_right _ _
    dsimp only [appHom]
    rw [LinearMap.comp_apply, towerLimitProj_apply]
    rw [← hp_iter h₁ x, ← hp_iter h₂ x]
    have h₁' : (homOfLE (hcMono h₁)).op ≫ (homOfLE (hidx α)).op =
        (homOfLE ((hidx α).trans (hcMono h₁))).op := rfl
    have h₂' : (homOfLE (hcMono h₂)).op ≫ (homOfLE hk).op =
        (homOfLE (hk.trans (hcMono h₂))).op := rfl
    change ((J.map (homOfLE (hcMono h₁)).op ≫ J.map (homOfLE (hidx α)).op).hom (x.1 m)) =
      ((J.map (homOfLE (hcMono h₂)).op ≫ J.map (homOfLE hk).op).hom (x.1 m))
    rw [← J.map_comp, ← J.map_comp, h₁', h₂']
  let coneJ : Cone J :=
    { pt := ModuleCat.of R (towerLimitSubmodule (R := R) (I := I) p)
      π :=
        { app := fun α ↦ ModuleCat.ofHom (appHom α.unop)
          naturality := fun {α β} f ↦ by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            let k := idx α.unop
            have hkα : α.unop ≤ c k := hidx α.unop
            have hkβ : β.unop ≤ c k := (leOfHom f.unop).trans hkα
            change appHom β.unop x = (J.map f).hom (appHom α.unop x)
            rw [happ_indep α.unop k hkα x, happ_indep β.unop k hkβ x]
            change (J.map (homOfLE hkβ).op).hom (x.1 k) =
              (J.map (homOfLE hkα).op ≫ J.map f).hom (x.1 k)
            rw [← J.map_comp]
            rfl } }
  let isLimJ : IsLimit coneJ :=
    { lift := fun s ↦ ModuleCat.ofHom <|
        (LinearMap.pi fun n ↦ (s.π.app (op (c n))).hom).codRestrict
          (towerLimitSubmodule (I := I) p)
          fun y n ↦ by
            have hw := s.w (homOfLE (hcMono (Nat.le_succ n))).op
            exact congr(($hw).hom y)
      fac := fun s α ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        change (J.map (homOfLE (hidx α.unop)).op).hom ((s.π.app (op (c (idx α.unop)))).hom y) =
          (s.π.app α).hom y
        have hw := s.w (homOfLE (hidx α.unop)).op
        exact congr(($hw).hom y)
      uniq := fun s m hm ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        refine Subtype.ext (funext fun n ↦ ?_)
        have hc_eq : appHom (c n) (m.hom y) = (m.hom y).1 n := by
          simpa using happ_indep (c n) n le_rfl (m.hom y)
        have hmy := congr(($(hm (op (c n)))).hom y)
        change (m.hom y).1 n = _
        exact hc_eq.symm.trans hmy }
  exact limit.isoLimitCone ⟨coneJ, isLimJ⟩

private theorem isZero_limit_of_isEmpty_index {R : Type u} [Ring R] {Λ : Type u}
    [LinearOrder Λ] [IsEmpty Λ] (J : Λᵒᵖ ⥤ ModuleCat.{u} R) :
    IsZero (limit J) := by
  have hZ : IsZero (ModuleCat.of R PUnit) :=
    ⟨fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero, map_zero])⟩⟩,
     fun Y ↦ ⟨⟨⟨0⟩, fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩⟩⟩
  let c : Cone J :=
    { pt := ModuleCat.of R PUnit
      π :=
        { app := fun α ↦ isEmptyElim α.unop
          naturality := fun {α _} _ ↦ isEmptyElim α.unop } }
  let hc : IsLimit c :=
    { lift := fun _ ↦ 0
      fac := fun _ α ↦ isEmptyElim α.unop
      uniq := fun _ m _ ↦ hZ.eq_of_tgt m 0 }
  exact hZ.of_iso (limit.isoLimitCone ⟨c, hc⟩)

/-- **Remark 2.2, first bullet** (`\label{rem:countable-split}`,
`inverse_limits_note.tex:L210-211`): for any countable linear order `Λ` (in particular any
countable ordinal `λ < ω₁`) and any `Λ`-indexed inverse system `J : Λᵒᵖ ⥤ ModuleCat.{u} R` of
injective objects with split epimorphic connecting maps, `limit J` is an injective object in
`ModuleCat.{u} R`. -/
theorem injective_limit_of_countable_splitEpi_system {R : Type u} [Ring R]
    {Λ : Type u} [LinearOrder Λ] [Countable Λ] (J : Λᵒᵖ ⥤ ModuleCat.{u} R)
    (hInj : ∀ α : Λ, CategoryTheory.Injective (J.obj (op α)))
    (hSplit : ∀ ⦃α β : Λ⦄ (h : α ≤ β), CategoryTheory.IsSplitEpi (J.map (homOfLE h).op)) :
    CategoryTheory.Injective (limit J) := by
  by_cases hne : Nonempty Λ
  · have _ : Nonempty Λ := hne
    let iso := limitIsoCountableCofinal J
    let c := cofinalSeqOfCountableLinearOrder Λ
    let hcMono := cofinalSeq_monotone Λ
    let I : ℕ → Type u := fun n ↦ J.obj (op (c n))
    let p : ∀ n, I (n + 1) →ₗ[R] I n :=
      fun n ↦ (J.map (homOfLE (hcMono (Nat.le_succ n))).op).hom
    have hInjMod : ∀ n, Module.Injective R (I n) := fun n ↦
      @Module.injective_module_of_injective_object R (I n) _ _ _ (hInj (c n))
    have hpSplit : ∀ n, ∃ s : I n →ₗ[R] I (n + 1),
        (p n).comp s = LinearMap.id := fun n ↦ by
      have _ := hSplit (hcMono (Nat.le_succ n))
      exact ⟨(section_ (J.map (homOfLE (hcMono (Nat.le_succ n))).op)).hom,
        congrArg ModuleCat.Hom.hom (IsSplitEpi.id (J.map (homOfLE (hcMono (Nat.le_succ n))).op))⟩
    have hInjLimMod : Module.Injective R (towerLimitSubmodule (I := I) p) :=
      module_injective_towerLimitSubmodule_of_split hInjMod p hpSplit
    have hInjObj : CategoryTheory.Injective (ModuleCat.of R (towerLimitSubmodule (I := I) p)) :=
      @Module.injective_object_of_injective_module R (towerLimitSubmodule (I := I) p) _ _ _
        hInjLimMod
    exact Injective.of_iso iso.symm hInjObj
  · rw [not_nonempty_iff] at hne
    have hZero : IsZero (limit J) := isZero_limit_of_isEmpty_index J
    let L : ModuleCat.{u} R := limit J
    have hSub : Subsingleton (L : Type u) := ModuleCat.subsingleton_of_isZero hZero
    have hInjZeroMod : Module.Injective R L :=
      { out := fun _ _ _ _ _ _ _ _ _ ↦ ⟨0, fun _ ↦ hSub.elim _ _⟩ }
    exact @Module.injective_object_of_injective_module R L _ _ _ hInjZeroMod

private theorem injective_pi_moduleCat {R : Type u} [Ring R] {ι : Type*} [Small.{u} ι]
    (Z : ι → ModuleCat.{u} R) (hZ : ∀ i, CategoryTheory.Injective (Z i)) :
    CategoryTheory.Injective (∏ᶜ Z) where
  factors g f hf := by
    choose h hh using fun i ↦ @Injective.factors _ _ (Z i) (hZ i) _ _ (g ≫ Pi.π Z i) f hf
    refine ⟨Pi.lift h, Limits.Pi.hom_ext _ _ fun i ↦ ?_⟩
    simp [hh i]

/-- **Remark 2.2, second bullet** (`\label{rem:countable-split}`,
`inverse_limits_note.tex:L212-214`): for any countable linear order `Λ` (in particular any
countable ordinal `λ < ω₁`) and any `Λ`-indexed inverse system `J : Λᵒᵖ ⥤ ModuleCat.{u} R` of
injective objects with epimorphic connecting maps, `limit J` has injective dimension at most `1`
(`HasInjectiveDimensionLE (limit J) 1` and `injectiveDimension (limit J) ≤ 1`). -/
theorem hasInjectiveDimensionLE_one_limit_of_countable_epi_system {R : Type u} [Ring R]
    {Λ : Type u} [LinearOrder Λ] [Countable Λ] (J : Λᵒᵖ ⥤ ModuleCat.{u} R)
    (hInj : ∀ α : Λ, CategoryTheory.Injective (J.obj (op α)))
    (hEpi : ∀ ⦃α β : Λ⦄ (h : α ≤ β), CategoryTheory.Epi (J.map (homOfLE h).op)) :
    HasInjectiveDimensionLE (limit J) 1 ∧ injectiveDimension (limit J) ≤ 1 := by
  suffices hLE : HasInjectiveDimensionLE (limit J) 1 from
    ⟨hLE, (injectiveDimension_le_iff (limit J) 1).mpr hLE⟩
  by_cases hne : Nonempty Λ
  · have _ : Nonempty Λ := hne
    let iso := limitIsoCountableCofinal J
    let c := cofinalSeqOfCountableLinearOrder Λ
    let hcMono := cofinalSeq_monotone Λ
    let I : ℕ → Type u := fun n ↦ J.obj (op (c n))
    let p : ∀ n, I (n + 1) →ₗ[R] I n :=
      fun n ↦ (J.map (homOfLE (hcMono (Nat.le_succ n))).op).hom
    let F : ℕᵒᵖ ⥤ ModuleCat.{u} R :=
      Functor.ofOpSequence (X := fun n ↦ ModuleCat.of R (I n))
        (fun n ↦ ModuleCat.ofHom (p n))
    have hFEpi : ∀ n : ℕ, Epi (F.map (homOfLE (Nat.le_succ n)).op) := fun n ↦ by
      change Epi (F.map (homOfLE (Nat.le_add_right n 1)).op)
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      exact hEpi (hcMono (Nat.le_succ n))
    have hS := shortExact_towerDifference_of_epi F hFEpi
    have hInjF : ∀ n : ℕ, CategoryTheory.Injective (F.obj (op n)) := fun n ↦ by
      change CategoryTheory.Injective (ModuleCat.of R (I n))
      exact hInj (c n)
    have hInjPi : CategoryTheory.Injective (∏ᶜ fun n : ℕ ↦ F.obj (op n)) :=
      injective_pi_moduleCat (fun n ↦ F.obj (op n)) hInjF
    have hDimF : HasInjectiveDimensionLE (limit F) 1 := by
      let S := ShortComplex.mk (Pi.lift fun n : ℕ ↦ limit.π F (op n)) F.towerDifference
        (F.lift_π_app_towerDifference (limit.cone F))
      have _ : CategoryTheory.Injective S.X₃ := hInjPi
      exact (hS.hasInjectiveDimensionLT_X₃_iff 0 hInjPi).mp inferInstance
    let isoLimF : limit F ≅ ModuleCat.of R (towerLimitSubmodule (I := I) p) :=
      limit.isoLimitCone ⟨towerLimitCone (I := I) p, towerLimitConeIsLimit (I := I) p⟩
    have _ : HasInjectiveDimensionLE (limit F) 1 := hDimF
    exact @CategoryTheory.hasInjectiveDimensionLT_of_iso _ _ _ _ _
      (isoLimF ≪≫ iso.symm) 2 hDimF
  · rw [not_nonempty_iff] at hne
    have hZero : IsZero (limit J) := isZero_limit_of_isEmpty_index J
    have h0 : HasInjectiveDimensionLT (limit J) 0 := hZero.hasInjectiveDimensionLT_zero
    exact @CategoryTheory.hasInjectiveDimensionLT_of_ge _ _ _ (limit J) 0 2 (by omega) h0

end RemarkCountableSplit

/-! ### 4. Proof of Theorem B (`\label{sec:presentations}`, `inverse_limits_note.tex:L68-71`) -/

section TheoremB

private noncomputable def finsuppShiftRight (D : Type u) [AddCommGroup D] :
    (ℕ →₀ D) →ₗ[ℤ] (ℕ →₀ D) :=
  Finsupp.lmapDomain D ℤ Nat.succ

private noncomputable def finsuppTail (D : Type u) [AddCommGroup D] :
    (ℕ →₀ D) →ₗ[ℤ] (ℕ →₀ D) :=
  Finsupp.lsum ℤ fun k : ℕ ↦
    match k with
    | 0 => 0
    | m + 1 => Finsupp.lsingle m

private theorem finsuppTail_comp_lsingle_zero (D : Type u) [AddCommGroup D] :
    (finsuppTail D).comp (Finsupp.lsingle 0) = 0 := by
  ext d k
  simp [finsuppTail]

private theorem finsuppTail_comp_shiftRight (D : Type u) [AddCommGroup D] :
    (finsuppTail D).comp (finsuppShiftRight D) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro n d
  ext k
  change finsuppTail D (Finsupp.mapDomain Nat.succ (Finsupp.single n d)) k =
    Finsupp.single n d k
  rw [Finsupp.mapDomain_single]
  simp [finsuppTail]

private theorem mapDomain_succ_zero {D : Type u} [AddCommGroup D] (v : ℕ →₀ D) :
    (Finsupp.mapDomain Nat.succ v : ℕ →₀ D) 0 = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, Finsupp.add_apply, ha, hb, add_zero]
  | single n d =>
    rw [Finsupp.mapDomain_single, Finsupp.single_eq_of_ne' (Nat.succ_ne_zero n)]

private theorem mapDomain_succ_succ {D : Type u} [AddCommGroup D] (v : ℕ →₀ D) (m : ℕ) :
    (Finsupp.mapDomain Nat.succ v : ℕ →₀ D) (m + 1) = v m := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb]
  | single n d =>
    rw [Finsupp.mapDomain_single]
    by_cases h : n = m
    · subst h; simp
    · have hsucc : n + 1 ≠ m + 1 := by omega
      rw [Finsupp.single_eq_of_ne' hsucc, Finsupp.single_eq_of_ne' h]

private theorem finsupp_single_zero_add_shiftRight_apply {D : Type u} [AddCommGroup D]
    (d : D) (v : ℕ →₀ D) (k : ℕ) :
    ((Finsupp.single (0 : ℕ) d + Finsupp.mapDomain Nat.succ v : ℕ →₀ D) k) =
      match k with
      | 0 => d
      | m + 1 => v m := by
  cases k with
  | zero => rw [Finsupp.add_apply, Finsupp.single_eq_same, mapDomain_succ_zero, add_zero]
  | succ m =>
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' (Nat.zero_ne_add_one m),
      mapDomain_succ_succ, zero_add]

/-- **Theorem B** (`inverse_limits_note.tex:L68-71`,
`inverse_limits_note.tex:L219-235`, module-theoretic form): for every associative ring `R` and
left `R`-module `M`, there exist an injective left `R`-module `I` and an `R`-linear endomorphism
`σ : I →ₗ[R] I` admitting a left inverse `τ : I →ₗ[R] I` (`τ.comp σ = LinearMap.id`) such that `M`
is `R`-linearly isomorphic both to the stationary tower limit
`towerLimitSubmodule (I := fun _ : ℕ ↦ I) (fun _ ↦ σ)` and to the countable intersection
`⨅ n : ℕ, LinearMap.range (σ ^ n)`. -/
theorem exists_stationary_splitMono_injective_tower (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ (I : Type u) (_ : AddCommGroup I) (_ : Module R I) (_ : Module.Injective R I)
      (σ τ : I →ₗ[R] I),
      τ.comp σ = LinearMap.id ∧
      Nonempty (M ≃ₗ[R] towerLimitSubmodule (I := fun _ : ℕ ↦ I) (fun _ ↦ σ)) ∧
      Nonempty (M ≃ₗ[R] ↥(⨅ n : ℕ, LinearMap.range (σ ^ n))) := by
  obtain ⟨E, instAGE, instModE, instInjE, D, instAGD, instDivD, ι, j, f, _, _, _, _, ⟨eM⟩⟩ :=
    exists_injective_copresentation R M
  let C := ModuleCat.coextendScalars.{0, u, u} (Int.castRingHom R)
  have hDivNatD : DivisibleBy (ℕ →₀ D) ℤ := divisibleByIntFinsupp ℕ D
  let U : Type u := C.obj (ModuleCat.of ℤ (ℕ →₀ D))
  have hInjU : Module.Injective R U :=
    @module_injective_coextendScalars_int_of_divisible R (ℕ →₀ D) _ _ hDivNatD
  let I : Type u := E × U
  have hInjI : Module.Injective R I :=
    @module_injective_prod R _ E U _ _ _ _ instInjE hInjU
  let cSingle0 : C.obj (ModuleCat.of ℤ D) →ₗ[R] U :=
    (C.map (ModuleCat.ofHom (Finsupp.lsingle (0 : ℕ) : D →ₗ[ℤ] (ℕ →₀ D)))).hom
  let cShift : U →ₗ[R] U := (C.map (ModuleCat.ofHom (finsuppShiftRight D))).hom
  let cTail : U →ₗ[R] U := (C.map (ModuleCat.ofHom (finsuppTail D))).hom
  have hcTail_single0 : cTail.comp cSingle0 = 0 := by
    have : ModuleCat.ofHom (Finsupp.lsingle (0 : ℕ) : D →ₗ[ℤ] (ℕ →₀ D)) ≫
        ModuleCat.ofHom (finsuppTail D) = 0 :=
      ModuleCat.hom_ext (finsuppTail_comp_lsingle_zero D)
    change (C.map (ModuleCat.ofHom (Finsupp.lsingle 0)) ≫
      C.map (ModuleCat.ofHom (finsuppTail D))).hom = 0
    rw [← C.map_comp, this, C.map_zero]
    rfl
  have hcTail_shift : cTail.comp cShift = LinearMap.id := by
    have : ModuleCat.ofHom (finsuppShiftRight D) ≫ ModuleCat.ofHom (finsuppTail D) =
        𝟙 (ModuleCat.of ℤ (ℕ →₀ D)) :=
      ModuleCat.hom_ext (finsuppTail_comp_shiftRight D)
    change (C.map (ModuleCat.ofHom (finsuppShiftRight D)) ≫
      C.map (ModuleCat.ofHom (finsuppTail D))).hom = LinearMap.id
    rw [← C.map_comp, this, C.map_id]
    rfl
  let σ : I →ₗ[R] I :=
    (LinearMap.fst R E U).prod
      ((cSingle0.comp f).comp (LinearMap.fst R E U) + cShift.comp (LinearMap.snd R E U))
  let τ : I →ₗ[R] I :=
    (LinearMap.fst R E U).prod (cTail.comp (LinearMap.snd R E U))
  have hτσ : τ.comp σ = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨e, u⟩
    refine Prod.ext rfl ?_
    change cTail (cSingle0 (f e) + cShift u) = u
    rw [map_add]
    have h0 : cTail (cSingle0 (f e)) = 0 := LinearMap.congr_fun hcTail_single0 (f e)
    have h1 : cTail (cShift u) = u := LinearMap.congr_fun hcTail_shift u
    rw [h0, h1, zero_add]
  have hσ_eval : ∀ (e : E) (u : U) (r : R) (k : ℕ),
      ((σ (e, u)).2 r) k = match k with | 0 => f e r | m + 1 => (u r) m := by
    intro e u r k
    have hadd : (cSingle0 (f e) + cShift u) r = cSingle0 (f e) r + cShift u r := rfl
    change ((cSingle0 (f e) + cShift u) r) k = _
    rw [hadd]
    change ((Finsupp.single (0 : ℕ) (f e r) + Finsupp.mapDomain Nat.succ (u r) : ℕ →₀ D) k) = _
    exact finsupp_single_zero_add_shiftRight_apply (f e r) (u r) k
  have hσ_pow_fst : ∀ (n : ℕ) (x : I), ((σ ^ n) x).1 = x.1 := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact ih
  have hσ_pow_prefix : ∀ (n : ℕ) (x : I) (r : R) (k : ℕ), k < n →
      (((σ ^ n) x).2 r) k = f x.1 r := by
    intro n
    induction n with
    | zero => intro _ _ _ hk; omega
    | succ n ih =>
      intro x r k hk
      rw [pow_succ', mul_apply_eq_comp,
        hσ_eval ((σ ^ n) x).1 ((σ ^ n) x).2 r k, hσ_pow_fst n x]
      cases k with
      | zero => rfl
      | succ m => exact ih x r m (by omega)
  have hσ_ker_fix : ∀ e : LinearMap.ker f, σ (e.1, 0) = (e.1, 0) := by
    intro e
    refine Prod.ext rfl ?_
    change cSingle0 (f e.1) + cShift 0 = 0
    rw [show f e.1 = 0 from e.2, map_zero, map_zero, add_zero]
  have hσ_pow_ker_fix : ∀ (n : ℕ) (e : LinearMap.ker f), (σ ^ n) (e.1, 0) = (e.1, 0) := by
    intro n e
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hσ_ker_fix e]
  have hmem_infi : ∀ x : I,
      x ∈ (⨅ n : ℕ, LinearMap.range (σ ^ n)) ↔ x.1 ∈ LinearMap.ker f ∧ x.2 = 0 := by
    intro x
    rw [Submodule.mem_iInf]
    constructor
    · intro hx
      have hfer : ∀ r : R, f x.1 r = 0 ∧ x.2 r = 0 := by
        intro r
        have hconst : ∀ k : ℕ, (x.2 r) k = f x.1 r := by
          intro k
          obtain ⟨y, hy⟩ := hx (k + 1)
          have hy1 : y.1 = x.1 := by
            have := congrArg Prod.fst hy
            rwa [hσ_pow_fst (k + 1) y] at this
          have hy2 : (((σ ^ (k + 1)) y).2 r) k = (x.2 r) k := by
            rw [hy]
          rw [← hy2, hσ_pow_prefix (k + 1) y r k (Nat.lt_succ_self k), hy1]
        obtain ⟨k₀, hk₀⟩ := Infinite.exists_notMem_finset (x.2 r).support
        have hx0 : (x.2 r) k₀ = 0 := Finsupp.notMem_support_iff.mp hk₀
        have hfr0 : f x.1 r = 0 := (hconst k₀).symm.trans hx0
        refine ⟨hfr0, ?_⟩
        ext k
        rw [hconst k, hfr0, Finsupp.coe_zero, Pi.zero_apply]
      refine ⟨?_, ?_⟩
      · rw [LinearMap.mem_ker]
        apply ModuleCat.CoextendScalars.ext
        apply LinearMap.ext
        intro (r : R)
        exact (hfer r).1
      · apply ModuleCat.CoextendScalars.ext
        apply LinearMap.ext
        intro (r : R)
        exact (hfer r).2
    · rintro ⟨he, hu⟩ n
      exact ⟨(x.1, 0), (hσ_pow_ker_fix n ⟨x.1, he⟩).trans (Prod.ext rfl hu.symm)⟩
  let eqvInfi : LinearMap.ker f ≃ₗ[R] ↥(⨅ n : ℕ, LinearMap.range (σ ^ n)) :=
    { toFun := fun e ↦ ⟨(e.1, 0), (hmem_infi (e.1, 0)).mpr ⟨e.2, rfl⟩⟩
      invFun := fun x ↦ ⟨x.1.1, ((hmem_infi x.1).mp x.2).1⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (zero_add (0 : U)).symm)
      map_smul' := fun r _ ↦ Subtype.ext (Prod.ext rfl (smul_zero r).symm)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Prod.ext rfl ((hmem_infi x.1).mp x.2).2.symm) }
  have hthread_mem_infi : ∀ z : towerLimitSubmodule (I := fun _ : ℕ ↦ I) (fun _ ↦ σ),
      z.1 0 ∈ ⨅ n : ℕ, LinearMap.range (σ ^ n) := by
    intro z
    rw [Submodule.mem_iInf]
    intro n
    refine ⟨z.1 n, ?_⟩
    have hgen : ∀ (k m : ℕ), (σ ^ k) (z.1 (m + k)) = z.1 m := by
      intro k
      induction k with
      | zero => intro m; rfl
      | succ k ih =>
        intro m
        rw [pow_succ, mul_apply_eq_comp,
          show m + (k + 1) = (m + k) + 1 by omega, z.2 (m + k), ih m]
    simpa using hgen n 0
  let eqvTower : LinearMap.ker f ≃ₗ[R] towerLimitSubmodule (I := fun _ : ℕ ↦ I) (fun _ ↦ σ) :=
    { toFun := fun e ↦ ⟨fun _ ↦ (e.1, 0), fun _ ↦ hσ_ker_fix e⟩
      invFun := fun z ↦ ⟨(z.1 0).1, ((hmem_infi (z.1 0)).mp (hthread_mem_infi z)).1⟩
      map_add' := fun _ _ ↦
        Subtype.ext (funext fun _ ↦ Prod.ext rfl (zero_add (0 : U)).symm)
      map_smul' := fun r _ ↦
        Subtype.ext (funext fun _ ↦ Prod.ext rfl (smul_zero r).symm)
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by
        apply Subtype.ext
        funext n
        have h0mem := (hmem_infi (z.1 0)).mp (hthread_mem_infi z)
        have h0 : z.1 0 = ((z.1 0).1, 0) := Prod.ext rfl h0mem.2
        have hσ_inj : Function.Injective σ :=
          Function.LeftInverse.injective (g := τ) fun w ↦ by
            change (τ.comp σ) w = w
            exact LinearMap.congr_fun hτσ w
        induction n with
        | zero => exact h0.symm
        | succ n ih =>
          apply hσ_inj
          rw [z.2 n, ← ih, hσ_ker_fix ⟨(z.1 0).1, h0mem.1⟩] }
  exact ⟨I, inferInstance, inferInstance, hInjI, σ, τ, hτσ,
    ⟨eM.trans eqvTower⟩, ⟨eM.trans eqvInfi⟩⟩

/-- **Theorem B** (`inverse_limits_note.tex:L68-71`, categorical stationary-tower form): for every
associative ring `R` and left `R`-module `M`, there exist an injective object `I : ModuleCat.{u} R`
and a split monomorphism `σ : I ⟶ I` such that `ModuleCat.of R M` is isomorphic both to the inverse
limit `limit (Functor.ofOpSequence (X := fun _ : ℕ ↦ I) (fun _ ↦ σ))` and to
`ModuleCat.of R ↥(⨅ n : ℕ, LinearMap.range (σ.hom ^ n))`. -/
theorem theorem_b (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ (I : ModuleCat.{u} R) (σ : I ⟶ I),
      CategoryTheory.Injective I ∧
      CategoryTheory.IsSplitMono σ ∧
      Nonempty (ModuleCat.of R M ≅
        limit (Functor.ofOpSequence (X := fun _ : ℕ ↦ I) (fun _ ↦ σ))) ∧
      Nonempty (ModuleCat.of R M ≅ ModuleCat.of R ↥(⨅ n : ℕ, LinearMap.range (σ.hom ^ n))) := by
  obtain ⟨I, _, _, hInj, σ, τ, hτσ, ⟨eTow⟩, ⟨eInf⟩⟩ :=
    exists_stationary_splitMono_injective_tower R M
  let Iobj : ModuleCat.{u} R := ModuleCat.of R I
  let σHom : Iobj ⟶ Iobj := ModuleCat.ofHom σ
  have hInjObj : CategoryTheory.Injective Iobj :=
    @Module.injective_object_of_injective_module R I _ _ _ hInj
  have hSplit : CategoryTheory.IsSplitMono σHom :=
    ⟨⟨{ retraction := ModuleCat.ofHom τ, id := ModuleCat.hom_ext hτσ }⟩⟩
  let isoLim : ModuleCat.of R (towerLimitSubmodule (I := fun _ : ℕ ↦ I) (fun _ ↦ σ)) ≅
      limit (Functor.ofOpSequence (X := fun _ : ℕ ↦ Iobj) (fun _ ↦ σHom)) :=
    (limit.isoLimitCone
      ⟨towerLimitCone (I := fun _ : ℕ ↦ I) (fun _ ↦ σ),
       towerLimitConeIsLimit (I := fun _ : ℕ ↦ I) (fun _ ↦ σ)⟩).symm
  exact ⟨Iobj, σHom, hInjObj, hSplit, ⟨eTow.toModuleIso ≪≫ isoLim⟩, ⟨eInf.toModuleIso⟩⟩

end TheoremB

end Papers.arxiv_2609_36089
