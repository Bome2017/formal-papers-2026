module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirin Alimirzaei, Dave Witte Morris,
   "Isomorphisms of abelian Cayley graphs with their natural edge-colouring", arXiv:2609.09563v1,
   https://arxiv.org/abs/2609.09563v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2609_09563.Defs

import PaperLib.GroupTheory.Torsion.Homocyclic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Papers.arxiv_2609_09563.Characterization
import TauCeti.Algebra.Module.ZMod.Extend

/-!
# Structure of Abelian Groups Admitting Non-CCA Cayley Graphs

This module classifies all abelian groups (general and finitely generated) that admit a connected
symmetric Cayley graph failing Colour-preserving Automorphism (CCA) rigidity or strong CCA
rigidity:

* **General abelian direct-sum characterization**:
  `SimpleGraph.tfae_exists_not_isCCA_directSum`, together with its companion equivalences
  `SimpleGraph.exists_not_isCCA_iff_directSum_four` and
  `SimpleGraph.exists_not_isCCA_iff_directSum_eight`, proves that an abelian group $G$ admits a
  connected symmetric non-CCA (equivalently, non-strongly-CCA) Cayley graph if and only if $G$
  has a subgroup $H$ such that either $G \simeq_+ H \times \mathbb{Z}_4 \times \mathbb{Z}_2$, or
  $G \simeq_+ H \times \mathbb{Z}_2 \times \mathbb{Z}_2$ with $H$ containing an element of order
  $4$ (equivalently, of order $8$).
* **Finitely generated abelian characterization**:
  `SimpleGraph.exists_not_isCCA_iff_of_fg` and `SimpleGraph.exists_not_isStronglyCCA_iff_of_fg`
  specialize the classification to finitely generated abelian groups $G$: $G$ admits a connected
  symmetric non-CCA (equivalently, non-strongly-CCA) Cayley graph if and only if $G$ has a direct
  summand isomorphic to $\mathbb{Z}_4 \times \mathbb{Z}_2$ or
  $\mathbb{Z}_{2^n} \times \mathbb{Z}_2 \times \mathbb{Z}_2$ for some $n \ge 3$.

## Main declarations

* `SimpleGraph.tfae_exists_not_isCCA_directSum`
* `SimpleGraph.exists_not_isCCA_iff_directSum_four`
* `SimpleGraph.exists_not_isCCA_iff_directSum_eight`
* `SimpleGraph.exists_not_isCCA_iff_of_fg`
* `SimpleGraph.exists_not_isStronglyCCA_iff_of_fg`

## Source correspondence

Corresponds to Section 1 (Corollary 1.10 `\label{CCAiffFG}`) and Section 3 (Corollary 3.3
`\label{CCAIffOplus}` and the proofs of `\label{CCAIffOplus}` and `\label{CCAiffFG}`) of
Shirin Alimirzaei and Dave Witte Morris,
*Isomorphisms of abelian Cayley graphs with their natural edge-colouring* (`arXiv:2609.09563`).
-/

@[expose] public section

open scoped DirectSum Pointwise

namespace Papers.arxiv_2609_09563

open SimpleGraph

section AbelianStructure

private lemma two_nsmul_ne_zero_of_addOrderOf_eq_four {G : Type*} [AddGroup G] {x : G}
    (hx : addOrderOf x = 4) : 2 • x ≠ 0 := by
  intro h
  have hdvd : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [hx] at hdvd
  revert hdvd
  decide

private lemma addOrderOf_eq_four_of_nsmul {G : Type*} [AddGroup G] {x : G}
    (h4 : 4 • x = 0) (h2 : 2 • x ≠ 0) : addOrderOf x = 4 := by
  have hdvd4 : addOrderOf x ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4
  have hndvd2 : ¬ addOrderOf x ∣ 2 := fun h ↦ h2 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have hpos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos hdvd4 (by decide)
  have hle : addOrderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have hcases : addOrderOf x = 1 ∨ addOrderOf x = 2 ∨ addOrderOf x = 3 ∨ addOrderOf x = 4 := by
    omega
  rcases hcases with h | h | h | h
  · rw [h] at hndvd2; exact absurd (one_dvd 2) hndvd2
  · rw [h] at hndvd2; exact absurd dvd_rfl hndvd2
  · exfalso; rw [h] at hdvd4; revert hdvd4; decide
  · exact h

private lemma addOrderOf_eq_eight_of_nsmul {G : Type*} [AddGroup G] {x : G}
    (h8 : 8 • x = 0) (h4 : 4 • x ≠ 0) : addOrderOf x = 8 := by
  have hdvd8 : addOrderOf x ∣ 2 ^ 3 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h8
  have hndvd4 : ¬ addOrderOf x ∣ 4 := fun h ↦ h4 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd8
  have hk3 : k = 3 := by
    by_contra hk_ne
    have hk2 : k ≤ 2 := by omega
    apply hndvd4
    rw [hk_eq]
    exact Nat.pow_dvd_pow 2 hk2
  rw [hk_eq, hk3]
  decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma exists_addSubgroup_of_addEquiv_prod {G A B : Type*}
    [AddCommGroup G] [AddCommGroup A] [AddCommGroup B] (τ : G ≃+ A × B) :
    ∃ H : AddSubgroup G, Nonempty (A ≃+ H) ∧ Nonempty (G ≃+ H × B) := by
  let ι : A →+ G := τ.symm.toAddMonoidHom.comp (AddMonoidHom.inl A B)
  have hι_inj : Function.Injective ι := fun a₁ a₂ h ↦ by
    have h1 := τ.symm.injective h
    exact congrArg Prod.fst h1
  let H : AddSubgroup G := ι.range
  let eH : A ≃+ H := AddEquiv.ofBijective ι.rangeRestrict
    ⟨fun _ _ h ↦ hι_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  exact ⟨H, ⟨eH⟩, ⟨τ.trans (eH.prodCongr (AddEquiv.refl B))⟩⟩

private def retractionSplitAddEquiv {F A : Type*} [AddCommGroup F] [AddCommGroup A]
    (Φ : F →+ A) (π : A →+ F) (hπΦ : ∀ x : F, π (Φ x) = x) : A ≃+ π.ker × F where
  toFun a := (⟨a - Φ (π a), by rw [AddMonoidHom.mem_ker, map_sub, hπΦ, sub_self]⟩, π a)
  invFun p := p.1.1 + Φ p.2
  left_inv a := by dsimp only; exact sub_add_cancel a (Φ (π a))
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · dsimp only; rw [map_add, hπΦ, p.1.2, zero_add, add_sub_cancel_right]
    · dsimp only; rw [map_add, hπΦ, p.1.2, zero_add]
  map_add' a b := Prod.ext (Subtype.ext (by simp [map_add]; abel)) (map_add π a b)

private lemma enatCard_quotient_le_two_of_mem_pair {G : Type*} [AddCommGroup G]
    {S : Set G} (hgen : AddSubgroup.closure S = ⊤)
    {K : AddSubgroup G} (h2K : ∀ g : G, 2 • g ∈ K)
    {x : G ⧸ K} (hx_mem : ∀ t ∈ S, (t : G ⧸ K) = 0 ∨ (t : G ⧸ K) = x) :
    ENat.card (G ⧸ K) ≤ 2 := by
  have hx2 : x + x = 0 := by
    induction x using QuotientAddGroup.induction_on with
    | H g =>
      rw [← QuotientAddGroup.mk_add, ← two_nsmul]
      exact (QuotientAddGroup.eq_zero_iff (2 • g)).mpr (h2K g)
  have hneg_x : -x = x := neg_eq_iff_add_eq_zero.mpr hx2
  have hq_all : ∀ g : G, (g : G ⧸ K) = 0 ∨ (g : G ⧸ K) = x := by
    intro g
    have hg : g ∈ AddSubgroup.closure S := hgen ▸ AddSubgroup.mem_top g
    induction hg using AddSubgroup.closure_induction with
    | mem t ht => exact hx_mem t ht
    | zero => exact Or.inl (QuotientAddGroup.mk_zero K)
    | add a b _ _ iha ihb =>
      rw [QuotientAddGroup.mk_add]
      rcases iha with ha | ha <;> rcases ihb with hb | hb
      · exact Or.inl (by rw [ha, hb, add_zero])
      · exact Or.inr (by rw [ha, hb, zero_add])
      · exact Or.inr (by rw [ha, hb, add_zero])
      · exact Or.inl (by rw [ha, hb, hx2])
    | neg a _ iha =>
      rw [QuotientAddGroup.mk_neg]
      rcases iha with ha | ha
      · exact Or.inl (by rw [ha, neg_zero])
      · exact Or.inr (by rw [ha, hneg_x])
  let f : Bool → G ⧸ K := fun b ↦ if b then x else 0
  have hf : Function.Surjective f := fun q ↦ by
    induction q using QuotientAddGroup.induction_on with
    | H g =>
      rcases hq_all g with hg | hg
      · exact ⟨false, hg.symm⟩
      · exact ⟨true, hg.symm⟩
  let _ : Finite (G ⧸ K) := Finite.of_surjective f hf
  rw [ENat.card_eq_coe_natCard]
  have hle : Nat.card (G ⧸ K) ≤ 2 := by
    have h := Nat.card_le_card_of_surjective f hf
    simpa using h
  exact_mod_cast hle

private lemma exists_two_ne_quotient_of_two_lt {G : Type*} [AddCommGroup G]
    {S : Set G} (hgen : AddSubgroup.closure S = ⊤)
    {K : AddSubgroup G} (h2K : ∀ g : G, 2 • g ∈ K) (hgt : ¬ ENat.card (G ⧸ K) ≤ 2) :
    ∃ t₁ ∈ S, ∃ t₂ ∈ S, (t₁ : G ⧸ K) ≠ 0 ∧ (t₂ : G ⧸ K) ≠ 0 ∧ (t₁ : G ⧸ K) ≠ (t₂ : G ⧸ K) := by
  by_contra hnot
  push Not at hnot
  apply hgt
  by_cases h0 : ∃ t₀ ∈ S, (t₀ : G ⧸ K) ≠ 0
  · obtain ⟨t₀, ht₀, hqt₀⟩ := h0
    refine enatCard_quotient_le_two_of_mem_pair hgen h2K (x := (t₀ : G ⧸ K)) fun t ht ↦ ?_
    by_cases hqt : (t : G ⧸ K) = 0
    · exact Or.inl hqt
    · exact Or.inr (hnot t₀ ht₀ t ht hqt₀ hqt).symm
  · push Not at h0
    exact enatCard_quotient_le_two_of_mem_pair hgen h2K (x := (0 : G ⧸ K)) fun t ht ↦
      Or.inl (h0 t ht)

private lemma directSum_zmod2_zmod2_of_exists_two_nsmul_eq.{u} {G : Type u} [AddCommGroup G]
    {H : AddSubgroup G} {c t₁ t₂ : G} (hc_ne : c ≠ 0) (h2c : 2 • c = 0)
    (h2t₁ : 2 • t₁ = c) (h2t₂ : 2 • t₂ = c)
    (ht₁H : t₁ ∉ H) (ht₂H : t₂ ∉ H) (ht₁₂H : t₁ + t₂ ∉ H)
    (hdecomp : ∀ g : G, ∃ h ∈ H, ∃ k₁ k₂ : ℤ, g = h + k₁ • t₁ + k₂ • t₂)
    {h : G} (hh : h ∈ H) (h2h : 2 • h = c) :
    ∃ H₀ : AddSubgroup G,
      Nonempty (G ≃+ H₀ × ZMod 4 × ZMod 2) ∨
      (Nonempty (G ≃+ H₀ × ZMod 2 × ZMod 2) ∧ ∃ a : H₀, addOrderOf a = 4) := by
  let u₁ : G := t₁ - h
  let u₂ : G := t₂ - h
  have h2u₁ : (zmultiplesHom G u₁) (2 : ℕ) = 0 := by
    change ((2 : ℕ) : ℤ) • (t₁ - h) = 0
    rw [natCast_zsmul, smul_sub, h2t₁, h2h, sub_self]
  have h2u₂ : (zmultiplesHom G u₂) (2 : ℕ) = 0 := by
    change ((2 : ℕ) : ℤ) • (t₂ - h) = 0
    rw [natCast_zsmul, smul_sub, h2t₂, h2h, sub_self]
  let f₁ : ZMod 2 →+ G := ZMod.lift 2 ⟨zmultiplesHom G u₁, h2u₁⟩
  let f₂ : ZMod 2 →+ G := ZMod.lift 2 ⟨zmultiplesHom G u₂, h2u₂⟩
  have hf₁1 : f₁ 1 = u₁ := by
    have h1 := ZMod.lift_coe 2 ⟨zmultiplesHom G u₁, h2u₁⟩ 1
    simpa [f₁] using h1
  have hf₂1 : f₂ 1 = u₂ := by
    have h1 := ZMod.lift_coe 2 ⟨zmultiplesHom G u₂, h2u₂⟩ 1
    simpa [f₂] using h1
  let φ : H × ZMod 2 × ZMod 2 →+ G := H.subtype.coprod (f₁.coprod f₂)
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨x, hx, k₁, k₂, rfl⟩ := hdecomp g
    let x' : G := x + (k₁ + k₂) • h
    have hx' : x' ∈ H := H.add_mem hx (H.zsmul_mem hh (k₁ + k₂))
    refine ⟨(⟨x', hx'⟩, (k₁ : ZMod 2), (k₂ : ZMod 2)), ?_⟩
    change x' + (f₁ (k₁ : ZMod 2) + f₂ (k₂ : ZMod 2)) = x + k₁ • t₁ + k₂ • t₂
    have hk₁ : f₁ (k₁ : ZMod 2) = k₁ • u₁ := by
      dsimp only [f₁]
      rw [ZMod.lift_coe, zmultiplesHom_apply]
    have hk₂ : f₂ (k₂ : ZMod 2) = k₂ • u₂ := by
      dsimp only [f₂]
      rw [ZMod.lift_coe, zmultiplesHom_apply]
    rw [hk₁, hk₂]
    dsimp only [x', u₁, u₂]
    simp only [smul_sub, add_zsmul]
    abel
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x, hx⟩, a, b⟩ hp
    change x + (f₁ a + f₂ b) = 0 at hp
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl
    · rw [map_zero, map_zero, zero_add, add_zero] at hp
      subst hp
      rfl
    · rw [map_zero, zero_add, hf₂1] at hp
      exfalso
      apply ht₂H
      have ht₂_eq : t₂ = h - x := by
        rw [← sub_eq_zero]
        dsimp only [u₂] at hp
        rw [← hp]
        abel
      rw [ht₂_eq]
      exact H.sub_mem hh hx
    · rw [map_zero, add_zero, hf₁1] at hp
      exfalso
      apply ht₁H
      have ht₁_eq : t₁ = h - x := by
        rw [← sub_eq_zero]
        dsimp only [u₁] at hp
        rw [← hp]
        abel
      rw [ht₁_eq]
      exact H.sub_mem hh hx
    · rw [hf₁1, hf₂1] at hp
      exfalso
      apply ht₁₂H
      have ht₁₂_eq : t₁ + t₂ = 2 • h - x := by
        rw [← sub_eq_zero]
        dsimp only [u₁, u₂] at hp
        rw [← hp, two_nsmul]
        abel
      rw [ht₁₂_eq]
      exact H.sub_mem (H.nsmul_mem hh 2) hx
  have h4h : 4 • (⟨h, hh⟩ : H) = 0 := Subtype.ext <| by
    change 4 • h = 0
    have h22 : 2 * 2 = 4 := rfl
    rw [← h22, mul_nsmul, h2h]
    exact h2c
  have h2h_ne : 2 • (⟨h, hh⟩ : H) ≠ 0 := fun h0 ↦ hc_ne <| by
    have h0' : 2 • h = 0 := congrArg Subtype.val h0
    exact h2h.symm.trans h0'
  exact ⟨H, Or.inr ⟨⟨(AddEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩, ⟨h, hh⟩,
    addOrderOf_eq_four_of_nsmul h4h h2h_ne⟩⟩

private lemma directSum_zmod4_zmod2_of_not_exists_two_nsmul_eq.{u} {G : Type u} [AddCommGroup G]
    {H : AddSubgroup G} {c t₁ t₂ : G} (hcH : c ∈ H) (h2c : 2 • c = 0)
    (h2t₁ : 2 • t₁ = c) (h2t₂ : 2 • t₂ = c)
    (ht₁H : t₁ ∉ H) (ht₂H : t₂ ∉ H) (ht₁₂H : t₁ + t₂ ∉ H)
    (hdecomp : ∀ g : G, ∃ h ∈ H, ∃ k₁ k₂ : ℤ, g = h + k₁ • t₁ + k₂ • t₂)
    (hno : ¬ ∃ h ∈ H, 2 • h = c) :
    ∃ H₀ : AddSubgroup G,
      Nonempty (G ≃+ H₀ × ZMod 4 × ZMod 2) ∨
      (Nonempty (G ≃+ H₀ × ZMod 2 × ZMod 2) ∧ ∃ a : H₀, addOrderOf a = 4) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H₂ : AddSubgroup H := (nsmulAddMonoidHom 2 : H →+ H).range
  let qH : H →+ H ⧸ H₂ := QuotientAddGroup.mk' H₂
  let _ : Module (ZMod 2) (H ⧸ H₂) := QuotientAddGroup.zmodModule fun x : H ↦ ⟨x, rfl⟩
  let cH : H := ⟨c, hcH⟩
  have hcH_ne : qH cH ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff cH).mp h0
    exact hno ⟨y.1, y.2, congrArg Subtype.val hy⟩
  let VH : Submodule (ZMod 2) (H ⧸ H₂) := Submodule.span (ZMod 2) {qH cH}
  obtain ⟨WH, hVWH⟩ := Submodule.exists_isCompl VH
  let H₀_sub : AddSubgroup H := WH.toAddSubgroup.comap qH
  let H₀ : AddSubgroup G := H₀_sub.map H.subtype
  have hcH_notMem : cH ∉ H₀_sub := by
    intro hc0
    have hbot : qH cH ∈ VH ⊓ WH := ⟨Submodule.subset_span (Set.mem_singleton _), hc0⟩
    rw [hVWH.inf_eq_bot, Submodule.mem_bot] at hbot
    exact hcH_ne hbot
  have hH_decomp : ∀ x : H, ∃ x₀ ∈ H₀_sub, x = x₀ ∨ x = x₀ + cH := by
    intro x
    have htop : qH x ∈ VH ⊔ WH := by rw [hVWH.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp htop
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · rw [zero_smul] at ha
      rw [← ha, zero_add] at hvw
      refine ⟨x, ?_, Or.inl rfl⟩
      change qH x ∈ WH
      rwa [← hvw]
    · rw [one_smul] at ha
      refine ⟨x - cH, ?_, Or.inr (sub_add_cancel x cH).symm⟩
      change qH (x - cH) ∈ WH
      rw [map_sub, ← hvw, ← ha, add_sub_cancel_left]
      exact hw
  have h4t₁ : (zmultiplesHom G t₁) (4 : ℕ) = 0 := by
    change ((4 : ℕ) : ℤ) • t₁ = 0
    have h22 : 2 * 2 = 4 := rfl
    rw [natCast_zsmul, ← h22, mul_nsmul, h2t₁]
    exact h2c
  have h2t₁₂ : (zmultiplesHom G (t₂ - t₁)) (2 : ℕ) = 0 := by
    change ((2 : ℕ) : ℤ) • (t₂ - t₁) = 0
    rw [natCast_zsmul, smul_sub, h2t₂, h2t₁, sub_self]
  let f₁ : ZMod 4 →+ G := ZMod.lift 4 ⟨zmultiplesHom G t₁, h4t₁⟩
  let f₂ : ZMod 2 →+ G := ZMod.lift 2 ⟨zmultiplesHom G (t₂ - t₁), h2t₁₂⟩
  let φ : H₀ × ZMod 4 × ZMod 2 →+ G := H₀.subtype.coprod (f₁.coprod f₂)
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨x, hx, k₁, k₂, rfl⟩ := hdecomp g
    obtain ⟨x₀, hx₀, hxx₀⟩ := hH_decomp ⟨x, hx⟩
    have hx₀_mem : (x₀ : G) ∈ H₀ := ⟨x₀, hx₀, rfl⟩
    have hmk : ∀ (m₁ m₂ : ℤ),
        φ (⟨(x₀ : G), hx₀_mem⟩, (m₁ : ZMod 4), (m₂ : ZMod 2)) =
          (x₀ : G) + m₁ • t₁ + m₂ • (t₂ - t₁) := by
      intro m₁ m₂
      change (x₀ : G) + (f₁ (m₁ : ZMod 4) + f₂ (m₂ : ZMod 2)) =
        (x₀ : G) + m₁ • t₁ + m₂ • (t₂ - t₁)
      have hm₁ : f₁ (m₁ : ZMod 4) = m₁ • t₁ := by
        dsimp only [f₁]; rw [ZMod.lift_coe, zmultiplesHom_apply]
      have hm₂ : f₂ (m₂ : ZMod 2) = m₂ • (t₂ - t₁) := by
        dsimp only [f₂]; rw [ZMod.lift_coe, zmultiplesHom_apply]
      rw [hm₁, hm₂, add_assoc]
    rcases hxx₀ with h0 | h1
    · refine ⟨(⟨(x₀ : G), hx₀_mem⟩, ((k₁ + k₂ : ℤ) : ZMod 4), (k₂ : ZMod 2)), ?_⟩
      rw [hmk]
      have hx_eq : x = (x₀ : G) := congrArg Subtype.val h0
      rw [hx_eq, add_zsmul, zsmul_sub]
      abel
    · refine ⟨(⟨(x₀ : G), hx₀_mem⟩, ((k₁ + k₂ + 2 : ℤ) : ZMod 4), (k₂ : ZMod 2)), ?_⟩
      rw [hmk]
      have hx_eq : x = (x₀ : G) + c := congrArg Subtype.val h1
      have hc_eq : c = (2 : ℤ) • t₁ := by rw [← h2t₁, two_nsmul, two_zsmul]
      rw [hx_eq, hc_eq, add_zsmul, add_zsmul, zsmul_sub]
      abel
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x, x₀, hx₀, rfl⟩, a, b⟩ hp
    change (x₀ : G) + (f₁ a + f₂ b) = 0 at hp
    have ha_val : f₁ a = a.val • t₁ := by
      have hcast : ((a.val : ℤ) : ZMod 4) = a := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      nth_rw 1 [← hcast]
      dsimp only [f₁]
      rw [ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul]
    have hb_val : f₂ b = b.val • (t₂ - t₁) := by
      have hcast : ((b.val : ℤ) : ZMod 2) = b := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      nth_rw 1 [← hcast]
      dsimp only [f₂]
      rw [ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul]
    rw [ha_val, hb_val] at hp
    have hcomb_H : a.val • t₁ + b.val • (t₂ - t₁) ∈ H := by
      have heq : a.val • t₁ + b.val • (t₂ - t₁) = -(x₀ : G) := eq_neg_of_add_eq_zero_right hp
      rw [heq]
      exact H.neg_mem x₀.2
    have h4a_fin : a.val < 4 := ZMod.val_lt a
    have h2b_fin : b.val < 2 := ZMod.val_lt b
    have hb0_val : b.val = 0 := by
      by_contra hb1
      have hb_eq : b.val = 1 := by omega
      rw [hb_eq, one_nsmul] at hcomb_H
      have ha_cases : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
      rcases ha_cases with ha0 | ha1 | ha2 | ha3
      · rw [ha0, zero_nsmul, zero_add] at hcomb_H
        have heq : t₁ + t₂ = (t₂ - t₁) + c := by rw [← h2t₁, two_nsmul]; abel
        exact ht₁₂H (heq ▸ H.add_mem hcomb_H hcH)
      · rw [ha1, one_nsmul] at hcomb_H
        have heq : t₂ = t₁ + (t₂ - t₁) := by abel
        exact ht₂H (heq ▸ hcomb_H)
      · rw [ha2] at hcomb_H
        have heq : t₁ + t₂ = (2 • t₁ + (t₂ - t₁)) := by abel
        exact ht₁₂H (heq ▸ hcomb_H)
      · rw [ha3] at hcomb_H
        have heq : t₂ = (3 • t₁ + (t₂ - t₁)) - c := by
          rw [← h2t₁, show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]; abel
        exact ht₂H (heq ▸ H.sub_mem hcomb_H hcH)
    have hb0 : b = 0 := by rw [← ZMod.natCast_zmod_val b, hb0_val, Nat.cast_zero]
    rw [hb0_val, zero_nsmul, add_zero] at hcomb_H hp
    have ha_cases : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
    rcases ha_cases with ha0 | ha1 | ha2 | ha3
    · have ha0' : a = 0 := by rw [← ZMod.natCast_zmod_val a, ha0, Nat.cast_zero]
      rw [ha0, zero_nsmul, add_zero] at hp
      rw [hb0, ha0']
      ext <;> simp [hp]
    · exfalso; apply ht₁H; rwa [ha1, one_nsmul] at hcomb_H
    · exfalso
      apply hcH_notMem
      rw [ha2, h2t₁] at hp
      have hx₀_eq : -x₀ = cH := Subtype.ext (eq_neg_of_add_eq_zero_right hp).symm
      rw [← hx₀_eq]
      exact H₀_sub.neg_mem hx₀
    · exfalso; apply ht₁H
      have heq : t₁ = 3 • t₁ - c := by
        rw [← h2t₁, show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]; abel
      exact heq ▸ H.sub_mem (ha3 ▸ hcomb_H) hcH
  exact ⟨H₀, Or.inl ⟨(AddEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩⟩

private lemma exists_directSum_four_of_not_isStronglyCCA.{u} {G : Type u} [AddCommGroup G]
    {S : Set G} (hS : -S = S) (hc : (addCayley S).Connected) (hnot : ¬ IsStronglyCCA S) :
    ∃ H : AddSubgroup G,
      Nonempty (G ≃+ H × ZMod 4 × ZMod 2) ∨
      (Nonempty (G ≃+ H × ZMod 2 × ZMod 2) ∧ ∃ a : H, addOrderOf a = 4) := by
  rw [isStronglyCCA_iff_forall_index_abelianCayleyTSet_le_two hS hc] at hnot
  push Not at hnot
  obtain ⟨s, hsS, hs4, hgt⟩ := hnot
  let c : G := 2 • s
  let K : AddSubgroup G := AddSubgroup.closure (abelianCayleyTSet S c)
  let q : G →+ G ⧸ K := QuotientAddGroup.mk' K
  have hgen : AddSubgroup.closure S = ⊤ := addCayley_connected_iff.mp hc
  have h2K : ∀ g : G, 2 • g ∈ K :=
    two_nsmul_mem_closure_abelianCayleyTSet_of_closure_eq_top hgen c
  have hcK : c ∈ K := AddSubgroup.subset_closure (mem_abelianCayleyTSet_iff.mpr (Or.inr rfl))
  have h4s : 4 • s = 0 := by rw [← hs4]; exact addOrderOf_nsmul_eq_zero s
  have hc_ne : c ≠ 0 := two_nsmul_ne_zero_of_addOrderOf_eq_four hs4
  have h2c : 2 • c = 0 := by dsimp only [c]; rw [← mul_nsmul]; exact h4s
  obtain ⟨t₁, ht₁S, t₂, ht₂S, hqt₁, hqt₂, hqt₁₂⟩ :=
    exists_two_ne_quotient_of_two_lt hgen h2K (not_le_of_gt hgt)
  have h2t₁ : 2 • t₁ = c := by
    by_contra hne
    exact hqt₁ ((QuotientAddGroup.eq_zero_iff t₁).mpr
      (AddSubgroup.subset_closure (mem_abelianCayleyTSet_iff.mpr (Or.inl ⟨ht₁S, hne⟩))))
  have h2t₂ : 2 • t₂ = c := by
    by_contra hne
    exact hqt₂ ((QuotientAddGroup.eq_zero_iff t₂).mpr
      (AddSubgroup.subset_closure (mem_abelianCayleyTSet_iff.mpr (Or.inl ⟨ht₂S, hne⟩))))
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Module (ZMod 2) (G ⧸ K) := QuotientAddGroup.zmodModule h2K
  have h2Q : ∀ y : G ⧸ K, 2 • y = 0 := fun y ↦ by
    induction y using QuotientAddGroup.induction_on with
    | H g =>
      rw [← QuotientAddGroup.mk_nsmul]
      exact (QuotientAddGroup.eq_zero_iff (2 • g)).mpr (h2K g)
  let V : Submodule (ZMod 2) (G ⧸ K) := Submodule.span (ZMod 2) {q t₁, q t₂}
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let H : AddSubgroup G := W.toAddSubgroup.comap q
  have hcH : c ∈ H := by
    change q c ∈ W
    have hqc : q c = 0 := (QuotientAddGroup.eq_zero_iff c).mpr hcK
    rw [hqc]
    exact W.zero_mem
  have ht₁V : q t₁ ∈ V := Submodule.subset_span (by simp)
  have ht₂V : q t₂ ∈ V := Submodule.subset_span (by simp)
  have ht₁H : t₁ ∉ H := fun hW ↦ hqt₁ <| by
    have hbot : q t₁ ∈ V ⊓ W := ⟨ht₁V, hW⟩
    rwa [hVW.inf_eq_bot, Submodule.mem_bot] at hbot
  have ht₂H : t₂ ∉ H := fun hW ↦ hqt₂ <| by
    have hbot : q t₂ ∈ V ⊓ W := ⟨ht₂V, hW⟩
    rwa [hVW.inf_eq_bot, Submodule.mem_bot] at hbot
  have ht₁₂H : t₁ + t₂ ∉ H := fun hW ↦ hqt₁₂ <| by
    have hW' : q t₁ + q t₂ ∈ W := by
      change q (t₁ + t₂) ∈ W at hW
      rwa [map_add] at hW
    have hbot : q t₁ + q t₂ ∈ V ⊓ W := ⟨V.add_mem ht₁V ht₂V, hW'⟩
    rw [hVW.inf_eq_bot, Submodule.mem_bot] at hbot
    have hneg : -q t₂ = q t₂ := neg_eq_iff_add_eq_zero.mpr (by rw [← two_nsmul]; exact h2Q (q t₂))
    have heq := eq_neg_of_add_eq_zero_left hbot
    rwa [hneg] at heq
  have hdecomp : ∀ g : G, ∃ h ∈ H, ∃ k₁ k₂ : ℤ, g = h + k₁ • t₁ + k₂ • t₂ := by
    intro g
    have htop : q g ∈ V ⊔ W := by rw [hVW.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp htop
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hv
    have hva : (a.val : ℤ) • q t₁ + (b.val : ℤ) • q t₂ = v := by
      rw [← hab, ← Int.cast_smul_eq_zsmul (ZMod 2) (a.val : ℤ),
        ← Int.cast_smul_eq_zsmul (ZMod 2) (b.val : ℤ), Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hdiff : g - ((a.val : ℤ) • t₁ + (b.val : ℤ) • t₂) ∈ H := by
      change q (g - ((a.val : ℤ) • t₁ + (b.val : ℤ) • t₂)) ∈ W
      rw [map_sub, map_add, map_zsmul, map_zsmul, hva, ← hvw, add_sub_cancel_left]
      exact hw
    refine ⟨g - ((a.val : ℤ) • t₁ + (b.val : ℤ) • t₂), hdiff, (a.val : ℤ), (b.val : ℤ), ?_⟩
    abel
  by_cases hcase : ∃ h ∈ H, 2 • h = c
  · obtain ⟨h, hh, h2h⟩ := hcase
    exact directSum_zmod2_zmod2_of_exists_two_nsmul_eq
      hc_ne h2c h2t₁ h2t₂ ht₁H ht₂H ht₁₂H hdecomp hh h2h
  · exact directSum_zmod4_zmod2_of_not_exists_two_nsmul_eq
      hcH h2c h2t₁ h2t₂ ht₁H ht₂H ht₁₂H hdecomp hcase

private lemma exists_not_isStronglyCCA_of_addEquiv {G G₀ : Type*}
    [AddCommGroup G] [AddCommGroup G₀] (e : G ≃+ G₀)
    (S₀ : Set G₀) (hS₀ : -S₀ = S₀) (hgen₀ : AddSubgroup.closure S₀ = ⊤)
    {s₀ : G₀} (hs₀ : s₀ ∈ S₀) (hs₀4 : addOrderOf s₀ = 4)
    (π : G₀ →+ ZMod 2 × ZMod 2)
    (hker : abelianCayleyTSet S₀ (2 • s₀) ⊆ π.ker)
    (hsurj : Function.Surjective π) :
    ∃ S : Set G, -S = S ∧ (addCayley S).Connected ∧ ¬ IsStronglyCCA S := by
  let S : Set G := e.symm '' S₀
  have hS : -S = S := by
    ext x
    simp only [S, Set.mem_neg, Set.mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      refine ⟨-y, (neg_eq_self_iff_forall_neg_mem.mp hS₀) y hy, ?_⟩
      rw [map_neg, hyx, neg_neg]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, (neg_eq_self_iff_forall_neg_mem.mp hS₀) y hy, map_neg e.symm y⟩
  have hc : (addCayley S).Connected := by
    rw [addCayley_connected_iff, eq_top_iff]
    intro g _
    have hsub : ∀ z ∈ AddSubgroup.closure S₀, e.symm z ∈ AddSubgroup.closure S := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem w hw => exact AddSubgroup.subset_closure ⟨w, hw, rfl⟩
      | zero => simp
      | add a b _ _ iha ihb =>
        rw [map_add]
        exact (AddSubgroup.closure S).add_mem iha ihb
      | neg a _ iha =>
        rw [map_neg]
        exact (AddSubgroup.closure S).neg_mem iha
    simpa using hsub (e g) (hgen₀ ▸ AddSubgroup.mem_top (e g))
  refine ⟨S, hS, hc, ?_⟩
  rw [isStronglyCCA_iff_forall_index_abelianCayleyTSet_le_two hS hc]
  push Not
  let s : G := e.symm s₀
  have hs : s ∈ S := ⟨s₀, hs₀, rfl⟩
  have hs4 : addOrderOf s = 4 := (e.symm.addOrderOf_eq s₀).trans hs₀4
  let K : AddSubgroup G := AddSubgroup.closure (abelianCayleyTSet S (2 • s))
  let πG : G →+ ZMod 2 × ZMod 2 := π.comp e.toAddMonoidHom
  have hK_le : K ≤ πG.ker := by
    rw [AddSubgroup.closure_le]
    intro t ht
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    change π (e t) = 0
    rw [mem_abelianCayleyTSet_iff] at ht
    rcases ht with ⟨⟨x, hx, rfl⟩, hne⟩ | rfl
    · have hne₀ : 2 • x ≠ 2 • s₀ := fun h2 ↦ hne <| by
        calc
          2 • e.symm x = e.symm (2 • x) := (map_nsmul e.symm 2 x).symm
          _ = e.symm (2 • s₀) := by rw [h2]
          _ = 2 • s := map_nsmul e.symm 2 s₀
      have hx_mem : x ∈ abelianCayleyTSet S₀ (2 • s₀) :=
        mem_abelianCayleyTSet_iff.mpr (Or.inl ⟨hx, hne₀⟩)
      simpa using hker hx_mem
    · have h2s_mem : 2 • s₀ ∈ abelianCayleyTSet S₀ (2 • s₀) :=
        mem_abelianCayleyTSet_iff.mpr (Or.inr rfl)
      have h2s_eq : e (2 • s) = 2 • s₀ := by
        rw [map_nsmul]
        simp [s]
      rw [h2s_eq]
      exact hker h2s_mem
  let lift : G ⧸ K →+ ZMod 2 × ZMod 2 :=
    QuotientAddGroup.lift K πG fun x hx ↦ hK_le hx
  have hlift_surj : Function.Surjective lift := by
    intro y
    obtain ⟨x₀, rfl⟩ := hsurj y
    refine ⟨(e.symm x₀ : G ⧸ K), ?_⟩
    change π (e (e.symm x₀)) = π x₀
    rw [e.apply_symm_apply]
  obtain ⟨r, hr⟩ := Function.surjective_iff_hasRightInverse.mp hlift_surj
  have h4_le : (4 : ℕ∞) ≤ ENat.card (G ⧸ K) := by
    have hcard := ENat.card_le_card_of_injective hr.injective
    have h4 : ENat.card (ZMod 2 × ZMod 2) = 4 := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_prod, ZMod.card]
      rfl
    rwa [h4] at hcard
  have hgt : 2 < ENat.card (G ⧸ K) := lt_of_lt_of_le (by decide : (2 : ℕ∞) < 4) h4_le
  exact ⟨s, hs, hs4, hgt⟩

private lemma exists_not_isStronglyCCA_of_prod_zmod4_zmod2.{u} {G : Type u} [AddCommGroup G]
    {H : Type u} [AddCommGroup H] (e : G ≃+ H × ZMod 4 × ZMod 2) :
    ∃ S : Set G, -S = S ∧ (addCayley S).Connected ∧ ¬ IsStronglyCCA S := by
  let S₀ : Set (H × ZMod 4 × ZMod 2) :=
    {x | (x.1 ≠ 0 ∧ x.2 = 0) ∨
      x = (0, 1, 0) ∨ x = (0, -1, 0) ∨ x = (0, 1, 1) ∨ x = (0, -1, 1)}
  have hS₀ : -S₀ = S₀ := by
    rw [neg_eq_self_iff_forall_neg_mem]
    rintro ⟨h, a, b⟩ (⟨hh, hab⟩ | h1 | h2 | h3 | h4)
    · have hab0 : (a, b) = (0, 0) := hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab0
      exact Or.inl ⟨neg_ne_zero.mpr hh, by simp⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h1
      exact Or.inr (Or.inr (Or.inl (by ext <;> simp)))
    · obtain ⟨rfl, rfl, rfl⟩ := h2
      exact Or.inr (Or.inl (by ext <;> simp))
    · obtain ⟨rfl, rfl, rfl⟩ := h3
      exact Or.inr (Or.inr (Or.inr (Or.inr (by ext <;> simp))))
    · obtain ⟨rfl, rfl, rfl⟩ := h4
      exact Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> simp))))
  have hgen₀ : AddSubgroup.closure S₀ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨h, a, b⟩ _
    have hh_mem : (h, (0 : ZMod 4), (0 : ZMod 2)) ∈ AddSubgroup.closure S₀ := by
      by_cases hh : h = 0
      · subst hh; exact (AddSubgroup.closure S₀).zero_mem
      · exact AddSubgroup.subset_closure (Or.inl ⟨hh, rfl⟩)
    have h010 : ((0 : H), (1 : ZMod 4), (0 : ZMod 2)) ∈ AddSubgroup.closure S₀ :=
      AddSubgroup.subset_closure (Or.inr (Or.inl rfl))
    have h0n10 : ((0 : H), (-1 : ZMod 4), (0 : ZMod 2)) ∈ AddSubgroup.closure S₀ :=
      AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
    have h011 : ((0 : H), (1 : ZMod 4), (1 : ZMod 2)) ∈ AddSubgroup.closure S₀ :=
      AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have h001 : ((0 : H), (0 : ZMod 4), (1 : ZMod 2)) ∈ AddSubgroup.closure S₀ := by
      have heq : ((0 : H), (0 : ZMod 4), (1 : ZMod 2)) =
          ((0 : H), (-1 : ZMod 4), (0 : ZMod 2)) + ((0 : H), (1 : ZMod 4), (1 : ZMod 2)) := by
        ext <;> simp
      rw [heq]
      exact (AddSubgroup.closure S₀).add_mem h0n10 h011
    have ha_mem : ((0 : H), a, (0 : ZMod 2)) ∈ AddSubgroup.closure S₀ := by
      have heq : ((0 : H), a, (0 : ZMod 2)) =
          a.val • ((0 : H), (1 : ZMod 4), (0 : ZMod 2)) := by
        ext <;> simp
      rw [heq]
      exact (AddSubgroup.closure S₀).nsmul_mem h010 a.val
    have hb_mem : ((0 : H), (0 : ZMod 4), b) ∈ AddSubgroup.closure S₀ := by
      have heq : ((0 : H), (0 : ZMod 4), b) =
          b.val • ((0 : H), (0 : ZMod 4), (1 : ZMod 2)) := by
        ext <;> simp
      rw [heq]
      exact (AddSubgroup.closure S₀).nsmul_mem h001 b.val
    have hsum : (h, a, b) = (h, (0 : ZMod 4), (0 : ZMod 2)) +
        ((0 : H), a, (0 : ZMod 2)) + ((0 : H), (0 : ZMod 4), b) := by
      ext <;> simp
    rw [hsum]
    exact (AddSubgroup.closure S₀).add_mem
      ((AddSubgroup.closure S₀).add_mem hh_mem ha_mem) hb_mem
  let s₀ : H × ZMod 4 × ZMod 2 := (0, 1, 0)
  have hs₀ : s₀ ∈ S₀ := Or.inr (Or.inl rfl)
  have hs₀4 : addOrderOf s₀ = 4 := by
    refine addOrderOf_eq_four_of_nsmul ?_ ?_
    · exact Prod.ext (nsmul_zero 4) (show 4 • ((1 : ZMod 4), (0 : ZMod 2)) = (0, 0) by decide)
    · intro h0
      have h0' : (2 : ZMod 4) = 0 := congrArg (fun p : H × ZMod 4 × ZMod 2 ↦ p.2.1) h0
      revert h0'
      decide
  let q₄ : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  let π : H × ZMod 4 × ZMod 2 →+ ZMod 2 × ZMod 2 :=
    (q₄.comp (AddMonoidHom.fst (ZMod 4) (ZMod 2))).prod
      (AddMonoidHom.snd (ZMod 4) (ZMod 2)) |>.comp (AddMonoidHom.snd H (ZMod 4 × ZMod 2))
  have hker : abelianCayleyTSet S₀ (2 • s₀) ⊆ π.ker := by
    intro x hx
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    rw [mem_abelianCayleyTSet_iff] at hx
    rcases hx with ⟨hxS₀, hne⟩ | rfl
    · rcases hxS₀ with ⟨_, hab⟩ | rfl | rfl | rfl | rfl
      · change (q₄ x.2.1, x.2.2) = (0, 0)
        rw [hab]
        simp [q₄]
      · exact absurd rfl hne
      · exact absurd
          (Prod.ext rfl (show 2 • ((-1 : ZMod 4), (0 : ZMod 2)) = 2 • (1, 0) by decide)) hne
      · exact absurd
          (Prod.ext rfl (show 2 • ((1 : ZMod 4), (1 : ZMod 2)) = 2 • (1, 0) by decide)) hne
      · exact absurd
          (Prod.ext rfl (show 2 • ((-1 : ZMod 4), (1 : ZMod 2)) = 2 • (1, 0) by decide)) hne
    · refine Prod.ext ?_ rfl
      change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0
      rw [map_ofNat]
      decide
  have hsurj : Function.Surjective π := by
    rintro ⟨x, y⟩
    refine ⟨(0, (x.val : ZMod 4), y), ?_⟩
    change (q₄ (x.val : ZMod 4), y) = (x, y)
    simp [q₄]
  exact exists_not_isStronglyCCA_of_addEquiv e S₀ hS₀ hgen₀ hs₀ hs₀4 π hker hsurj

private lemma exists_not_isStronglyCCA_of_prod_zmod2_zmod2.{u} {G : Type u} [AddCommGroup G]
    {H : Type u} [AddCommGroup H] (e : G ≃+ H × ZMod 2 × ZMod 2)
    {a : H} (ha4 : addOrderOf a = 4) :
    ∃ S : Set G, -S = S ∧ (addCayley S).Connected ∧ ¬ IsStronglyCCA S := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    rw [h0, addOrderOf_zero] at ha4
    revert ha4
    decide
  have h2a_ne : 2 • a ≠ 0 := two_nsmul_ne_zero_of_addOrderOf_eq_four ha4
  have h4a : 4 • a = 0 := by rw [← ha4]; exact addOrderOf_nsmul_eq_zero a
  have h2na : 2 • (-a) = 2 • a := by
    rw [two_nsmul, ← neg_add_rev, ← two_nsmul]
    apply neg_eq_iff_add_eq_zero.mpr
    have h22 : 2 * 2 = 4 := rfl
    rw [← two_nsmul, ← mul_nsmul, h22]
    exact h4a
  let S₀ : Set (H × ZMod 2 × ZMod 2) :=
    {x | (x.1 ≠ 0 ∧ x.2 = 0) ∨
      x = (a, 1, 0) ∨ x = (-a, 1, 0) ∨ x = (a, 0, 1) ∨ x = (-a, 0, 1)}
  have hS₀ : -S₀ = S₀ := by
    rw [neg_eq_self_iff_forall_neg_mem]
    rintro ⟨h, u, v⟩ (⟨hh, huv⟩ | h1 | h2 | h3 | h4)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv
      exact Or.inl ⟨neg_ne_zero.mpr hh, by simp⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h1
      exact Or.inr (Or.inr (Or.inl (by ext <;> simp)))
    · obtain ⟨rfl, rfl, rfl⟩ := h2
      exact Or.inr (Or.inl (by ext <;> simp))
    · obtain ⟨rfl, rfl, rfl⟩ := h3
      exact Or.inr (Or.inr (Or.inr (Or.inr (by ext <;> simp))))
    · obtain ⟨rfl, rfl, rfl⟩ := h4
      exact Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> simp))))
  have hgen₀ : AddSubgroup.closure S₀ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨h, u, v⟩ _
    have hh_mem : ∀ k : H, (k, (0 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S₀ := by
      intro k
      by_cases hk : k = 0
      · subst hk; exact (AddSubgroup.closure S₀).zero_mem
      · exact AddSubgroup.subset_closure (Or.inl ⟨hk, rfl⟩)
    have hna00 : (-a, (0 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S₀ := hh_mem (-a)
    have ha10 : (a, (1 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S₀ :=
      AddSubgroup.subset_closure (Or.inr (Or.inl rfl))
    have ha01 : (a, (0 : ZMod 2), (1 : ZMod 2)) ∈ AddSubgroup.closure S₀ :=
      AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have h010 : ((0 : H), (1 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S₀ := by
      have heq : ((0 : H), (1 : ZMod 2), (0 : ZMod 2)) =
          (-a, (0 : ZMod 2), (0 : ZMod 2)) + (a, (1 : ZMod 2), (0 : ZMod 2)) := by
        ext <;> simp
      rw [heq]
      exact (AddSubgroup.closure S₀).add_mem hna00 ha10
    have h001 : ((0 : H), (0 : ZMod 2), (1 : ZMod 2)) ∈ AddSubgroup.closure S₀ := by
      have heq : ((0 : H), (0 : ZMod 2), (1 : ZMod 2)) =
          (-a, (0 : ZMod 2), (0 : ZMod 2)) + (a, (0 : ZMod 2), (1 : ZMod 2)) := by
        ext <;> simp
      rw [heq]
      exact (AddSubgroup.closure S₀).add_mem hna00 ha01
    have hu_mem : ((0 : H), u, (0 : ZMod 2)) ∈ AddSubgroup.closure S₀ := by
      rcases zmod2_eq_zero_or_one u with rfl | rfl
      · exact (AddSubgroup.closure S₀).zero_mem
      · exact h010
    have hv_mem : ((0 : H), (0 : ZMod 2), v) ∈ AddSubgroup.closure S₀ := by
      rcases zmod2_eq_zero_or_one v with rfl | rfl
      · exact (AddSubgroup.closure S₀).zero_mem
      · exact h001
    have hsum : (h, u, v) = (h, (0 : ZMod 2), (0 : ZMod 2)) +
        ((0 : H), u, (0 : ZMod 2)) + ((0 : H), (0 : ZMod 2), v) := by
      ext <;> simp
    rw [hsum]
    exact (AddSubgroup.closure S₀).add_mem
      ((AddSubgroup.closure S₀).add_mem (hh_mem h) hu_mem) hv_mem
  let s₀ : H × ZMod 2 × ZMod 2 := (a, 1, 0)
  have hs₀ : s₀ ∈ S₀ := Or.inr (Or.inl rfl)
  have hs₀4 : addOrderOf s₀ = 4 := by
    refine addOrderOf_eq_four_of_nsmul ?_ ?_
    · ext
      · exact h4a
      · change (4 • (1 : ZMod 2)) = 0; decide
      · change (4 • (0 : ZMod 2)) = 0; decide
    · intro h0
      exact h2a_ne (congrArg Prod.fst h0)
  let π : H × ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2 :=
    AddMonoidHom.snd H (ZMod 2 × ZMod 2)
  have hker : abelianCayleyTSet S₀ (2 • s₀) ⊆ π.ker := by
    intro x hx
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    rw [mem_abelianCayleyTSet_iff] at hx
    rcases hx with ⟨hxS₀, hne⟩ | rfl
    · rcases hxS₀ with ⟨_, huv⟩ | rfl | rfl | rfl | rfl
      · exact huv
      · exact absurd rfl hne
      · exact absurd
          (Prod.ext h2na (show 2 • ((1 : ZMod 2), (0 : ZMod 2)) = 2 • (1, 0) by decide)) hne
      · exact absurd
          (Prod.ext rfl (show 2 • ((0 : ZMod 2), (1 : ZMod 2)) = 2 • (1, 0) by decide)) hne
      · exact absurd
          (Prod.ext h2na (show 2 • ((0 : ZMod 2), (1 : ZMod 2)) = 2 • (1, 0) by decide)) hne
    · change (2 • (1 : ZMod 2), 2 • (0 : ZMod 2)) = (0, 0)
      decide
  have hsurj : Function.Surjective π := fun ⟨u, v⟩ ↦ ⟨(0, u, v), rfl⟩
  exact exists_not_isStronglyCCA_of_addEquiv e S₀ hS₀ hgen₀ hs₀ hs₀4 π hker hsurj

private lemma exists_directSum_eight_of_directSum_four.{u} {G : Type u} [AddCommGroup G]
    (h4 : ∃ H : AddSubgroup G,
      Nonempty (G ≃+ H × ZMod 4 × ZMod 2) ∨
      (Nonempty (G ≃+ H × ZMod 2 × ZMod 2) ∧ ∃ a : H, addOrderOf a = 4)) :
    ∃ H : AddSubgroup G,
      Nonempty (G ≃+ H × ZMod 4 × ZMod 2) ∨
      (Nonempty (G ≃+ H × ZMod 2 × ZMod 2) ∧ ∃ a : H, addOrderOf a = 8) := by
  rcases h4 with ⟨H, hH⟩
  rcases hH with he | ⟨⟨e⟩, a, ha4⟩
  · exact ⟨H, Or.inl he⟩
  · by_cases h8 : ∃ y : H, addOrderOf y = 8
    · exact ⟨H, Or.inr ⟨⟨e⟩, h8⟩⟩
    · push Not at h8
      let K₄ : AddSubgroup H := (nsmulAddMonoidHom 4 : H →+ H).range
      let Q := H ⧸ K₄
      let q : H →+ Q := QuotientAddGroup.mk' K₄
      have hQ4 : ∀ x : Q, 4 • x = 0 := fun x ↦ by
        induction x using QuotientAddGroup.induction_on with
        | H y =>
          rw [← QuotientAddGroup.mk_nsmul]
          exact (QuotientAddGroup.eq_zero_iff (4 • y)).mpr ⟨y, rfl⟩
      have h4a : 4 • a = 0 := by rw [← ha4]; exact addOrderOf_nsmul_eq_zero a
      have h2a_ne : 2 • a ≠ 0 := two_nsmul_ne_zero_of_addOrderOf_eq_four ha4
      have h2a_notMem : 2 • a ∉ K₄ := by
        rintro ⟨y, hy⟩
        have hy4 : 4 • y = 2 • a := hy
        have hy8 : 8 • y = 0 := by
          calc
            8 • y = (4 + 4) • y := rfl
            _ = 4 • y + 4 • y := add_nsmul y 4 4
            _ = 2 • a + 2 • a := by rw [hy4]
            _ = (2 + 2) • a := (add_nsmul a 2 2).symm
            _ = 0 := h4a
        have hy4_ne : 4 • y ≠ 0 := by rw [hy4]; exact h2a_ne
        exact h8 y (addOrderOf_eq_eight_of_nsmul hy8 hy4_ne)
      have hqa4 : addOrderOf (q a) = 4 := by
        refine addOrderOf_eq_four_of_nsmul (hQ4 (q a)) ?_
        rw [← map_nsmul]
        intro h0
        exact h2a_notMem ((QuotientAddGroup.eq_zero_iff (2 • a)).mp h0)
      let ι : ZMod 4 →+ Q := AddCommGroup.zmodEvalHom hQ4 (q a)
      have hι_inj : Function.Injective ι := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        rw [AddCommGroup.zmodEvalHom_eq_val_nsmul] at hx
        have hdvd : addOrderOf (q a) ∣ x.val := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
        rw [hqa4] at hdvd
        have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x)
        rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
      obtain ⟨ψ, hψ⟩ := AddMonoidHom.exists_comp_eq_of_injective_of_baer
        (Module.Baer.directSum_zmod Unit 4) hQ4 hι_inj
        (DirectSum.of (fun _ : Unit ↦ ZMod 4) ())
      let proj : (⨁ _ : Unit, ZMod 4) →+ ZMod 4 :=
        DirectSum.toAddMonoid fun _ ↦ AddMonoidHom.id (ZMod 4)
      let π : H →+ ZMod 4 := (proj.comp ψ).comp q
      have hπa : π a = 1 := by
        change proj (ψ (q a)) = 1
        have hι1 : ι 1 = q a := AddCommGroup.zmodEvalHom_one hQ4 (q a)
        rw [← hι1, ← AddMonoidHom.comp_apply ψ ι 1, hψ, DirectSum.toAddMonoid_of]
        rfl
      have h4a_z : (zmultiplesHom H a) (4 : ℕ) = 0 := by
        change ((4 : ℕ) : ℤ) • a = 0
        rw [natCast_zsmul]
        exact h4a
      let f_a : ZMod 4 →+ H := ZMod.lift 4 ⟨zmultiplesHom H a, h4a_z⟩
      have hπf : ∀ x : ZMod 4, π (f_a x) = x := by
        intro x
        have hcast : ((x.val : ℤ) : ZMod 4) = x := by
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        nth_rw 1 [← hcast]
        dsimp only [f_a]
        rw [ZMod.lift_coe, zmultiplesHom_apply, map_zsmul, hπa, zsmul_one, hcast]
      let eH : H ≃+ π.ker × ZMod 4 := retractionSplitAddEquiv f_a π hπf
      let τ₁ : G ≃+ (π.ker × ZMod 4) × ZMod 2 × ZMod 2 :=
        e.trans (eH.prodCongr (AddEquiv.refl (ZMod 2 × ZMod 2)))
      let τ₂ : (π.ker × ZMod 4) × ZMod 2 × ZMod 2 ≃+ (π.ker × ZMod 2) × ZMod 4 × ZMod 2 :=
        { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
          invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      obtain ⟨H₁, _, ⟨e₁⟩⟩ := exists_addSubgroup_of_addEquiv_prod (τ₁.trans τ₂)
      exact ⟨H₁, Or.inl ⟨e₁⟩⟩

/-- An abelian group $G$ admits a connected symmetric non-CCA Cayley graph if and only if it
admits a connected symmetric non-strongly-CCA Cayley graph, if and only if $G$ has a subgroup
$H$ with $G \simeq_+ H \times \mathbb{Z}_4 \times \mathbb{Z}_2$ or with
$G \simeq_+ H \times \mathbb{Z}_2 \times \mathbb{Z}_2$ where $H$ has an element of order $4$
(equivalently, of order $8$). -/
theorem tfae_exists_not_isCCA_directSum.{u} {G : Type u} [AddCommGroup G] :
    List.TFAE [
      ∃ S : Set G, -S = S ∧ (addCayley S).Connected ∧ ¬ IsCCA S,
      ∃ S : Set G, -S = S ∧ (addCayley S).Connected ∧ ¬ IsStronglyCCA S,
      ∃ H : AddSubgroup G,
        Nonempty (G ≃+ H × ZMod 4 × ZMod 2) ∨
        (Nonempty (G ≃+ H × ZMod 2 × ZMod 2) ∧ ∃ a : H, addOrderOf a = 4),
      ∃ H : AddSubgroup G,
        Nonempty (G ≃+ H × ZMod 4 × ZMod 2) ∨
        (Nonempty (G ≃+ H × ZMod 2 × ZMod 2) ∧ ∃ a : H, addOrderOf a = 8)] := by
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro ⟨S, hS, hc, hnot⟩
      exact ⟨S, hS, hc, fun hstr ↦ hnot ((isCCA_iff_isStronglyCCA hS hc).mpr hstr)⟩
    · rintro ⟨S, hS, hc, hnot⟩
      exact ⟨S, hS, hc, fun hcca ↦ hnot ((isCCA_iff_isStronglyCCA hS hc).mp hcca)⟩
  tfae_have 2 → 3 := by
    rintro ⟨S, hS, hc, hnot⟩
    exact exists_directSum_four_of_not_isStronglyCCA hS hc hnot
  tfae_have 3 → 2 := by
    rintro ⟨H, hH⟩
    rcases hH with he | ⟨⟨e⟩, a, ha4⟩
    · obtain ⟨e⟩ := he
      exact exists_not_isStronglyCCA_of_prod_zmod4_zmod2 e
    · exact exists_not_isStronglyCCA_of_prod_zmod2_zmod2 e ha4
  tfae_have 3 → 4 := exists_directSum_eight_of_directSum_four
  tfae_have 4 → 3 := by
    rintro ⟨H, hH⟩
    rcases hH with he | ⟨⟨e⟩, y, hy8⟩
    · exact ⟨H, Or.inl he⟩
    · have h8y : 8 • y = 0 := by rw [← hy8]; exact addOrderOf_nsmul_eq_zero y
      have h4y : 4 • y ≠ 0 := fun h0 ↦ by
        have hdvd : addOrderOf y ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
        rw [hy8] at hdvd
        revert hdvd
        decide
      have h4_2y : 4 • (2 • y) = 0 := by rw [← mul_nsmul]; exact h8y
      have h2_2y : 2 • (2 • y) ≠ 0 := by rw [← mul_nsmul]; exact h4y
      exact ⟨H, Or.inr ⟨⟨e⟩, 2 • y, addOrderOf_eq_four_of_nsmul h4_2y h2_2y⟩⟩
  tfae_finish

/-- An abelian group $G$ admits a connected symmetric non-CCA Cayley graph if and only if $G$ has
a subgroup $H$ such that $G \simeq_+ H \times \mathbb{Z}_4 \times \mathbb{Z}_2$, or
$G \simeq_+ H \times \mathbb{Z}_2 \times \mathbb{Z}_2$ with $H$ containing an element of additive
order $4$. -/
theorem exists_not_isCCA_iff_directSum_four.{u} {G : Type u} [AddCommGroup G] :
    (∃ S : Set G, -S = S ∧ (addCayley S).Connected ∧ ¬ IsCCA S) ↔
      ∃ H : AddSubgroup G,
        Nonempty (G ≃+ H × ZMod 4 × ZMod 2) ∨
        (Nonempty (G ≃+ H × ZMod 2 × ZMod 2) ∧ ∃ a : H, addOrderOf a = 4) :=
  tfae_exists_not_isCCA_directSum.out 1 3

/-- An abelian group $G$ admits a connected symmetric non-CCA Cayley graph if and only if $G$ has
a subgroup $H$ such that $G \simeq_+ H \times \mathbb{Z}_4 \times \mathbb{Z}_2$, or
$G \simeq_+ H \times \mathbb{Z}_2 \times \mathbb{Z}_2$ with $H$ containing an element of additive
order $8$. -/
theorem exists_not_isCCA_iff_directSum_eight.{u} {G : Type u} [AddCommGroup G] :
    (∃ S : Set G, -S = S ∧ (addCayley S).Connected ∧ ¬ IsCCA S) ↔
      ∃ H : AddSubgroup G,
        Nonempty (G ≃+ H × ZMod 4 × ZMod 2) ∨
        (Nonempty (G ≃+ H × ZMod 2 × ZMod 2) ∧ ∃ a : H, addOrderOf a = 8) :=
  tfae_exists_not_isCCA_directSum.out 1 4

private noncomputable def directSumSplitAt {ι : Type*} [DecidableEq ι]
    (β : ι → Type*) [∀ i, AddCommGroup (β i)] (i₀ : ι) :
    (⨁ i : ι, β i) ≃+ (⨁ j : {i : ι // i ≠ i₀}, β j.1) × β i₀ := by
  classical
  let ι' := {i : ι // i ≠ i₀}
  let fwd_left : (⨁ i : ι, β i) →+ (⨁ j : ι', β j.1) :=
    DirectSum.toAddMonoid fun i ↦
      if h : i = i₀ then 0 else DirectSum.of (fun j : ι' ↦ β j.1) ⟨i, h⟩
  let fwd_right : (⨁ i : ι, β i) →+ β i₀ :=
    { toFun := fun x ↦ x i₀
      map_zero' := DFinsupp.zero_apply i₀
      map_add' := fun x y ↦ DFinsupp.add_apply x y i₀ }
  let fwd : (⨁ i : ι, β i) →+ (⨁ j : ι', β j.1) × β i₀ := fwd_left.prod fwd_right
  let inv : (⨁ j : ι', β j.1) × β i₀ →+ (⨁ i : ι, β i) :=
    (DirectSum.toAddMonoid fun j : ι' ↦ DirectSum.of β j.1).coprod (DirectSum.of β i₀)
  have hleft : inv.comp fwd = AddMonoidHom.id _ := by
    refine DirectSum.addHom_ext fun i y ↦ ?_
    change inv (fwd_left (DirectSum.of β i y), fwd_right (DirectSum.of β i y)) =
      DirectSum.of β i y
    by_cases h : i = i₀
    · subst h
      have hl : fwd_left (DirectSum.of β i y) = 0 := by
        dsimp only [fwd_left]
        rw [DirectSum.toAddMonoid_of]
        simp
      have hr : fwd_right (DirectSum.of β i y) = y := DirectSum.of_eq_same i y
      rw [hl, hr]
      simp [inv]
    · have hl : fwd_left (DirectSum.of β i y) = DirectSum.of (fun j : ι' ↦ β j.1) ⟨i, h⟩ y := by
        dsimp only [fwd_left]
        rw [DirectSum.toAddMonoid_of]
        simp [h]
      have hr : fwd_right (DirectSum.of β i y) = 0 := DirectSum.of_eq_of_ne i i₀ y (Ne.symm h)
      rw [hl, hr]
      simp [inv]
  have hright_inl : (fwd.comp inv).comp (AddMonoidHom.inl _ _) = AddMonoidHom.inl _ _ := by
    refine DirectSum.addHom_ext fun j y ↦ ?_
    change fwd (inv (DirectSum.of (fun j : ι' ↦ β j.1) j y, 0)) =
      (DirectSum.of (fun j : ι' ↦ β j.1) j y, 0)
    have hinv : inv (DirectSum.of (fun j : ι' ↦ β j.1) j y, 0) = DirectSum.of β j.1 y := by
      simp [inv]
    rw [hinv]
    refine Prod.ext ?_ ?_
    · change fwd_left (DirectSum.of β j.1 y) = DirectSum.of (fun j : ι' ↦ β j.1) j y
      dsimp only [fwd_left]
      rw [DirectSum.toAddMonoid_of]
      simp [j.2]
      rfl
    · change fwd_right (DirectSum.of β j.1 y) = 0
      exact DirectSum.of_eq_of_ne j.1 i₀ y (Ne.symm j.2)
  have hright_inr : (fwd.comp inv).comp (AddMonoidHom.inr _ _) = AddMonoidHom.inr _ _ := by
    refine AddMonoidHom.ext fun z ↦ ?_
    change fwd (inv (0, z)) = (0, z)
    have hinv : inv (0, z) = DirectSum.of β i₀ z := by simp [inv]
    rw [hinv]
    refine Prod.ext ?_ ?_
    · change fwd_left (DirectSum.of β i₀ z) = 0
      dsimp only [fwd_left]
      rw [DirectSum.toAddMonoid_of]
      simp
    · change fwd_right (DirectSum.of β i₀ z) = z
      exact DirectSum.of_eq_same i₀ z
  have hright : fwd.comp inv = AddMonoidHom.id _ := by
    refine AddMonoidHom.ext fun p ↦ ?_
    rcases p with ⟨u, v⟩
    have hsplit : (u, v) = AddMonoidHom.inl _ _ u + AddMonoidHom.inr _ _ v :=
      Prod.ext (add_zero u).symm (zero_add v).symm
    calc
      (fwd.comp inv) (u, v) =
          (fwd.comp inv) (AddMonoidHom.inl _ _ u + AddMonoidHom.inr _ _ v) := by rw [← hsplit]
      _ = ((fwd.comp inv).comp (AddMonoidHom.inl _ _)) u +
            ((fwd.comp inv).comp (AddMonoidHom.inr _ _)) v := map_add (fwd.comp inv) _ _
      _ = (u, v) := by rw [hright_inl, hright_inr, ← hsplit]
  exact
    { toFun := fwd
      invFun := inv
      left_inv := DFunLike.congr_fun hleft
      right_inv := DFunLike.congr_fun hright
      map_add' := fwd.map_add }

private def zmodAddEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  h ▸ AddEquiv.refl (ZMod a)

/-- A finitely generated abelian group $G$ admits a connected symmetric non-CCA Cayley graph if
and only if $G$ has a subgroup $H$ such that $G \simeq_+ H \times \mathbb{Z}_4 \times \mathbb{Z}_2$
or $G \simeq_+ H \times \mathbb{Z}_{2^n} \times \mathbb{Z}_2 \times \mathbb{Z}_2$ for some
$n \ge 3$. -/
theorem exists_not_isCCA_iff_of_fg.{u} {G : Type u} [AddCommGroup G] [AddGroup.FG G] :
    (∃ S : Set G, -S = S ∧ (addCayley S).Connected ∧ ¬ IsCCA S) ↔
      ∃ H : AddSubgroup G,
        Nonempty (G ≃+ H × ZMod 4 × ZMod 2) ∨
        ∃ n ≥ 3, Nonempty (G ≃+ H × ZMod (2 ^ n) × ZMod 2 × ZMod 2) := by
  classical
  rw [exists_not_isCCA_iff_directSum_eight]
  constructor
  · rintro ⟨H, hH⟩
    rcases hH with he | ⟨⟨e⟩, a, ha8⟩
    · exact ⟨H, Or.inl he⟩
    · have hf_surj :
          Function.Surjective ((AddMonoidHom.fst H (ZMod 2 × ZMod 2)).comp e.toAddMonoidHom) :=
        fun h ↦ ⟨e.symm (h, 0, 0), by simp⟩
      have _ : AddGroup.FG H := AddGroup.fg_of_surjective hf_surj
      obtain ⟨m, ι, fι, p, hp, k, ⟨eH⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod H
      let z := (eH a).1
      let b := (eH a).2
      have ha_ord : addOrderOf (eH a) = 8 := (eH.addOrderOf_eq a).trans ha8
      have h8a : 8 • (eH a) = 0 := by rw [← ha_ord]; exact addOrderOf_nsmul_eq_zero (eH a)
      have h4a : 4 • (eH a) ≠ 0 := fun h0 ↦ by
        have hdvd : addOrderOf (eH a) ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
        rw [ha_ord] at hdvd
        revert hdvd
        decide
      have hz0 : z = 0 := by
        have h8z : 8 • z = 0 := congrArg Prod.fst h8a
        ext j
        have hj : (8 : ℤ) * z j = 0 := by
          have := congrArg (fun f : Fin m →₀ ℤ ↦ f j) h8z
          simpa [nsmul_eq_mul] using this
        rw [Finsupp.zero_apply]
        omega
      have h8b : 8 • b = 0 := congrArg Prod.snd h8a
      have h4b : 4 • b ≠ 0 := fun h0 ↦ h4a <|
        Prod.ext (by change 4 • z = 0; rw [hz0, nsmul_zero]) h0
      have hi₀ : ∃ i₀ : ι, 4 • (b i₀) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply h4b
        exact DFinsupp.ext fun i ↦ by rw [DFinsupp.nsmul_apply, hall i, DFinsupp.zero_apply]
      obtain ⟨i₀, hi₀_ne⟩ := hi₀
      have hi₀8 : 8 • (b i₀) = 0 := by
        rw [← DFinsupp.nsmul_apply, h8b, DFinsupp.zero_apply]
      have hord_bi₀ : addOrderOf (b i₀) = 8 := addOrderOf_eq_eight_of_nsmul hi₀8 hi₀_ne
      have hpow_nsmul : (p i₀ ^ k i₀) • (b i₀) = 0 := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod (p i₀ ^ k i₀)), ZMod.natCast_self, zero_smul]
      have hdvd_pow : 8 ∣ p i₀ ^ k i₀ := by
        rw [← hord_bi₀]
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpow_nsmul
      have hp2_dvd : 2 ∣ p i₀ :=
        Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 8) hdvd_pow)
      have hp2 : p i₀ = 2 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp i₀)).mp hp2_dvd).symm
      have h23_dvd : 2 ^ 3 ∣ 2 ^ k i₀ := by
        have h8eq : (8 : ℕ) = 2 ^ 3 := rfl
        rw [← h8eq, ← hp2]
        exact hdvd_pow
      have hk3 : 3 ≤ k i₀ := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h23_dvd
      let eSplit := directSumSplitAt (fun i : ι ↦ ZMod (p i ^ k i)) i₀
      let eZ : ZMod (p i₀ ^ k i₀) ≃+ ZMod (2 ^ k i₀) :=
        zmodAddEquivOfEq (by rw [hp2])
      let eH₁ : H ≃+
          ((Fin m →₀ ℤ) × (⨁ j : {i : ι // i ≠ i₀}, ZMod (p j.1 ^ k j.1))) ×
            ZMod (2 ^ k i₀) :=
        (eH.trans ((AddEquiv.refl (Fin m →₀ ℤ)).prodCongr (eSplit.trans
          ((AddEquiv.refl _).prodCongr eZ)))).trans AddEquiv.prodAssoc.symm
      let τ : G ≃+
          ((Fin m →₀ ℤ) × (⨁ j : {i : ι // i ≠ i₀}, ZMod (p j.1 ^ k j.1))) ×
            (ZMod (2 ^ k i₀) × ZMod 2 × ZMod 2) :=
        (e.trans (eH₁.prodCongr (AddEquiv.refl (ZMod 2 × ZMod 2)))).trans AddEquiv.prodAssoc
      obtain ⟨H₀, _, ⟨eG₀⟩⟩ := exists_addSubgroup_of_addEquiv_prod τ
      exact ⟨H₀, Or.inr ⟨k i₀, hk3, ⟨eG₀⟩⟩⟩
  · rintro ⟨H, hH⟩
    rcases hH with he | ⟨n, hn3, ⟨e⟩⟩
    · exact ⟨H, Or.inl he⟩
    · let τ : G ≃+ (H × ZMod (2 ^ n)) × ZMod 2 × ZMod 2 :=
        e.trans AddEquiv.prodAssoc.symm
      obtain ⟨H', ⟨eH'⟩, ⟨e'⟩⟩ := exists_addSubgroup_of_addEquiv_prod τ
      let y₀ : ZMod (2 ^ n) := ((2 ^ (n - 3) : ℕ) : ZMod (2 ^ n))
      have hy₀8 : addOrderOf y₀ = 8 := by
        have h := ZMod.addOrderOf_prime_pow_sub Nat.prime_two hn3
        simpa [y₀] using h
      let x₀ : H × ZMod (2 ^ n) := (0, y₀)
      have hx₀8 : addOrderOf x₀ = 8 := by
        refine addOrderOf_eq_eight_of_nsmul ?_ ?_
        · ext
          · simp [x₀]
          · change 8 • y₀ = 0
            rw [← hy₀8]
            exact addOrderOf_nsmul_eq_zero y₀
        · intro h0
          have hy4 : 4 • y₀ = 0 := congrArg Prod.snd h0
          have hdvd : addOrderOf y₀ ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hy4
          rw [hy₀8] at hdvd
          revert hdvd
          decide
      exact ⟨H', Or.inr ⟨⟨e'⟩, eH' x₀, (eH'.addOrderOf_eq x₀).trans hx₀8⟩⟩

/-- A finitely generated abelian group $G$ admits a connected symmetric non-strongly-CCA Cayley
graph if and only if $G$ has a subgroup $H$ such that
$G \simeq_+ H \times \mathbb{Z}_4 \times \mathbb{Z}_2$ or
$G \simeq_+ H \times \mathbb{Z}_{2^n} \times \mathbb{Z}_2 \times \mathbb{Z}_2$ for some
$n \ge 3$. -/
theorem exists_not_isStronglyCCA_iff_of_fg.{u} {G : Type u} [AddCommGroup G] [AddGroup.FG G] :
    (∃ S : Set G, -S = S ∧ (addCayley S).Connected ∧ ¬ IsStronglyCCA S) ↔
      ∃ H : AddSubgroup G,
        Nonempty (G ≃+ H × ZMod 4 × ZMod 2) ∨
        ∃ n ≥ 3, Nonempty (G ≃+ H × ZMod (2 ^ n) × ZMod 2 × ZMod 2) := by
  have h12 : (∃ S : Set G, -S = S ∧ (addCayley S).Connected ∧ ¬ IsStronglyCCA S) ↔
      (∃ S : Set G, -S = S ∧ (addCayley S).Connected ∧ ¬ IsCCA S) :=
    (tfae_exists_not_isCCA_directSum.out 1 2).symm
  exact h12.trans exists_not_isCCA_iff_of_fg

end AbelianStructure

end Papers.arxiv_2609_09563
