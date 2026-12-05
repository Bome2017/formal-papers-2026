module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Leonetti, "A characterization of
   Sophie Germain primes - II", arXiv:2609.20208, https://arxiv.org/abs/2609.20208. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20208/README.md.
-/

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Count
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement

/-!
# Two-Copies Quotient Multiset Property for Finite Abelian Groups

This module formalizes Claim 1 (, `\eqref{eq:multiset}`) from Paolo
Leonetti's *A characterization of Sophie Germain primes - II* (`arXiv:2609.20208`): for every
finite abelian group `G`, there exist permutations `α, β : Equiv.Perm G` such that the multiset
`{α(x) * x⁻¹ : x ∈ G} ∪ {β(x) * x⁻¹ : x ∈ G}` contains every element of `G` with multiplicity `2`.

## Main declarations

* `Papers.arxiv_2609_20208.exists_subgroup_index_two_of_even_card`: every finite abelian group of
  even order admits a subgroup of index `2`.
* `Papers.arxiv_2609_20208.exists_perm_quotient_multiset_eq_two_copies`: existence of
  permutations `α, β` of a finite abelian group `G` whose quotient multiset equals two copies of
  `Finset.univ.val`.
* `Papers.arxiv_2609_20208.exists_perm_quotient_count_eq_two`: multiplicity formulation asserting
  that every `g : G` has count `2` in that multiset.

## Source correspondence

* `main.tex` (Section 2, Claim 1  and
  `\eqref{eq:multiset}`, lines 159--222, `arXiv:2609.20208`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20208

/-- Every finite abelian group of even order contains a subgroup of index `2`. -/
theorem exists_subgroup_index_two_of_even_card (G : Type*) [CommGroup G] [Fintype G]
    (heven : Even (Fintype.card G)) : ∃ H : Subgroup G, H.index = 2 := by
  have hdvd : 2 ∣ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact even_iff_two_dvd.mp heven
  obtain ⟨H, hidx, _⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
  exact ⟨H, hidx⟩

private lemma multiset_map_univ_sum_equiv {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (e : α ⊕ β ≃ γ) (f : γ → δ) :
    (Finset.univ : Finset γ).val.map f =
      (Finset.univ : Finset α).val.map (fun a ↦ f (e (Sum.inl a))) +
        (Finset.univ : Finset β).val.map (fun b ↦ f (e (Sum.inr b))) := by
  have huniv : (Finset.univ : Finset γ) = Finset.univ.map e.toEmbedding :=
    (Finset.map_univ_equiv e).symm
  rw [huniv, Finset.map_val, Multiset.map_map]
  change ((Finset.univ.disjSum Finset.univ : Finset (α ⊕ β)).val).map (f ∘ e) = _
  rw [Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  rfl

private lemma exists_perm_quotient_multiset_odd (G : Type*) [CommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) :
    ∃ α β : Equiv.Perm G,
      Finset.univ.val.map (fun x : G ↦ α x * x⁻¹) +
        Finset.univ.val.map (fun x : G ↦ β x * x⁻¹) =
      Finset.univ.val + Finset.univ.val := by
  let f : G → G := fun x ↦ x ^ 2
  have hinj : Function.Injective f := by
    intro x y hxy
    have hz2 : (x * y⁻¹) ^ 2 = 1 := by
      rw [mul_pow, inv_pow]
      change f x * (f y)⁻¹ = 1
      rw [hxy, mul_inv_cancel]
    rcases hodd with ⟨k, hk⟩
    have hzc : (x * y⁻¹) ^ Fintype.card G = 1 := pow_card_eq_one
    rw [hk, pow_add, pow_mul, pow_one, hz2, one_pow, one_mul] at hzc
    exact mul_inv_eq_one.mp hzc
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
  let α : Equiv.Perm G := Equiv.ofBijective f hbij
  refine ⟨α, α, ?_⟩
  have hmap : Finset.univ.val.map (fun x : G ↦ α x * x⁻¹) = Finset.univ.val := by
    have hfun : (fun x : G ↦ α x * x⁻¹) = id := by
      ext x
      change f x * x⁻¹ = x
      simp [f, sq]
    rw [hfun, Multiset.map_id]
  rw [hmap]

private lemma exists_perm_quotient_multiset_aux :
    ∀ (n : ℕ) (G : Type*) [CommGroup G] [Fintype G], Fintype.card G = n →
      ∃ α β : Equiv.Perm G,
        Finset.univ.val.map (fun x : G ↦ α x * x⁻¹) +
          Finset.univ.val.map (fun x : G ↦ β x * x⁻¹) =
        Finset.univ.val + Finset.univ.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hn
    classical
    by_cases heven : Even (Fintype.card G)
    · obtain ⟨H, hidx⟩ := exists_subgroup_index_two_of_even_card G heven
      obtain ⟨t, ht_not, ht_cov⟩ :=
        Subgroup.index_eq_two_iff_exists_notMem_and'.mp hidx
      have ht_sq : t ^ 2 ∈ H := Subgroup.sq_mem_of_index_two hidx t
      have hmem_inv_mul : ∀ {x : G}, x ∉ H → t⁻¹ * x ∈ H := by
        intro x hx
        rcases ht_cov (t⁻¹ * x) with h | h
        · rw [mul_inv_cancel_left] at h
          exact absurd h hx
        · exact h
      have hnot_mul : ∀ {h : H}, t * (h : G) ∉ H := by
        intro h hmem
        exact ht_not ((H.mul_mem_cancel_right h.2).mp hmem)
      let eCoset : H ⊕ H ≃ G :=
        { toFun := Sum.elim (fun h ↦ (h : G)) (fun h ↦ t * (h : G))
          invFun := fun x ↦
            if hx : x ∈ H then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨t⁻¹ * x, hmem_inv_mul hx⟩
          left_inv := by
            rintro (h | h)
            · dsimp
              split_ifs with hx
              · rfl
              · exact absurd h.2 hx
            · dsimp
              split_ifs with hx
              · exact absurd hx hnot_mul
              · congr 1
                ext
                simp
          right_inv := by
            intro x
            dsimp
            split_ifs
            · rfl
            · simp }
      have hcard_mul : Fintype.card H * 2 = Fintype.card G := by
        have h := Subgroup.card_mul_index H
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hidx] at h
      have hcard_lt : Fintype.card H < n := by
        have hpos : 0 < Fintype.card G := Fintype.card_pos
        omega
      obtain ⟨α₀, β₀, hIH⟩ := ih (Fintype.card H) hcard_lt H rfl
      let αFun : G → G := fun x ↦
        if hx : x ∈ H then (α₀ ⟨x, hx⟩ : G) else t * (β₀ ⟨t⁻¹ * x, hmem_inv_mul hx⟩ : G)
      let βFun : G → G := fun x ↦
        if hx : x ∈ H then t * (α₀ ⟨x, hx⟩ : G) else
          t ^ 2 * (β₀ ⟨t⁻¹ * x, hmem_inv_mul hx⟩ : G)
      have hα_inj : Function.Injective αFun := by
        intro x y hxy
        dsimp only [αFun] at hxy
        split_ifs at hxy with hx hy hy
        · have hsub : α₀ ⟨x, hx⟩ = α₀ ⟨y, hy⟩ := Subtype.ext hxy
          exact congrArg Subtype.val (α₀.injective hsub)
        · exact absurd (hxy ▸ (α₀ ⟨x, hx⟩).2) hnot_mul
        · exact absurd (hxy.symm ▸ (α₀ ⟨y, hy⟩).2) hnot_mul
        · have hsub : β₀ ⟨t⁻¹ * x, hmem_inv_mul hx⟩ = β₀ ⟨t⁻¹ * y, hmem_inv_mul hy⟩ :=
            Subtype.ext (mul_left_cancel hxy)
          have heq := congrArg Subtype.val (β₀.injective hsub)
          exact mul_left_cancel heq
      have hβ_inj : Function.Injective βFun := by
        intro x y hxy
        dsimp only [βFun] at hxy
        split_ifs at hxy with hx hy hy
        · have hsub : α₀ ⟨x, hx⟩ = α₀ ⟨y, hy⟩ := Subtype.ext (mul_left_cancel hxy)
          exact congrArg Subtype.val (α₀.injective hsub)
        · have hmem : t * (α₀ ⟨x, hx⟩ : G) ∈ H := by
            rw [hxy]
            exact H.mul_mem ht_sq (β₀ ⟨t⁻¹ * y, hmem_inv_mul hy⟩).2
          exact absurd hmem hnot_mul
        · have hmem : t * (α₀ ⟨y, hy⟩ : G) ∈ H := by
            rw [← hxy]
            exact H.mul_mem ht_sq (β₀ ⟨t⁻¹ * x, hmem_inv_mul hx⟩).2
          exact absurd hmem hnot_mul
        · have hsub : β₀ ⟨t⁻¹ * x, hmem_inv_mul hx⟩ = β₀ ⟨t⁻¹ * y, hmem_inv_mul hy⟩ :=
            Subtype.ext (mul_left_cancel hxy)
          have heq := congrArg Subtype.val (β₀.injective hsub)
          exact mul_left_cancel heq
      let α : Equiv.Perm G :=
        Equiv.ofBijective αFun ((Fintype.bijective_iff_injective_and_card αFun).mpr ⟨hα_inj, rfl⟩)
      let β : Equiv.Perm G :=
        Equiv.ofBijective βFun ((Fintype.bijective_iff_injective_and_card βFun).mpr ⟨hβ_inj, rfl⟩)
      refine ⟨α, β, ?_⟩
      have hα_inl : ∀ h : H, α (eCoset (Sum.inl h)) * (eCoset (Sum.inl h))⁻¹ =
          ((α₀ h * h⁻¹ : H) : G) := by
        intro h
        change αFun (h : G) * (h : G)⁻¹ = (α₀ h : G) * (h : G)⁻¹
        dsimp only [αFun]
        split_ifs with hx
        · rfl
        · exact absurd h.2 hx
      have hα_inr : ∀ h : H, α (eCoset (Sum.inr h)) * (eCoset (Sum.inr h))⁻¹ =
          ((β₀ h * h⁻¹ : H) : G) := by
        intro h
        change αFun (t * (h : G)) * (t * (h : G))⁻¹ = (β₀ h : G) * (h : G)⁻¹
        dsimp only [αFun]
        split_ifs with hx
        · exact absurd hx hnot_mul
        · have hβh : β₀ ⟨t⁻¹ * (t * (h : G)), hmem_inv_mul hx⟩ = β₀ h := by
            congr 1
            ext
            simp
          rw [hβh]
          calc
            (t * (β₀ h : G)) * (t * (h : G))⁻¹
                = (t * t⁻¹) * ((β₀ h : G) * (h : G)⁻¹) := by rw [mul_inv]; ac_rfl
            _ = (β₀ h : G) * (h : G)⁻¹ := by rw [mul_inv_cancel, one_mul]
      have hβ_inl : ∀ h : H, β (eCoset (Sum.inl h)) * (eCoset (Sum.inl h))⁻¹ =
          t * ((α₀ h * h⁻¹ : H) : G) := by
        intro h
        change βFun (h : G) * (h : G)⁻¹ = t * ((α₀ h : G) * (h : G)⁻¹)
        dsimp only [βFun]
        split_ifs with hx
        · rw [mul_assoc]
        · exact absurd h.2 hx
      have hβ_inr : ∀ h : H, β (eCoset (Sum.inr h)) * (eCoset (Sum.inr h))⁻¹ =
          t * ((β₀ h * h⁻¹ : H) : G) := by
        intro h
        change βFun (t * (h : G)) * (t * (h : G))⁻¹ = t * ((β₀ h : G) * (h : G)⁻¹)
        dsimp only [βFun]
        split_ifs with hx
        · exact absurd hx hnot_mul
        · have hβh : β₀ ⟨t⁻¹ * (t * (h : G)), hmem_inv_mul hx⟩ = β₀ h := by
            congr 1
            ext
            simp
          rw [hβh]
          calc
            (t ^ 2 * (β₀ h : G)) * (t * (h : G))⁻¹
                = (t * (t * t⁻¹)) * ((β₀ h : G) * (h : G)⁻¹) := by
                  rw [sq, mul_inv]
                  ac_rfl
            _ = t * ((β₀ h : G) * (h : G)⁻¹) := by rw [mul_inv_cancel, mul_one]
      have hα_mult :
          Finset.univ.val.map (fun x : G ↦ α x * x⁻¹) =
            Finset.univ.val.map (Subtype.val : H → G) +
              Finset.univ.val.map (Subtype.val : H → G) := by
        rw [multiset_map_univ_sum_equiv eCoset (fun x : G ↦ α x * x⁻¹)]
        simp_rw [hα_inl, hα_inr]
        have hsub := congrArg (Multiset.map (Subtype.val : H → G)) hIH
        simpa only [Multiset.map_add, Multiset.map_map, Function.comp_def] using hsub
      have hβ_mult :
          Finset.univ.val.map (fun x : G ↦ β x * x⁻¹) =
            Finset.univ.val.map (fun h : H ↦ t * (h : G)) +
              Finset.univ.val.map (fun h : H ↦ t * (h : G)) := by
        rw [multiset_map_univ_sum_equiv eCoset (fun x : G ↦ β x * x⁻¹)]
        simp_rw [hβ_inl, hβ_inr]
        have hsub := congrArg (Multiset.map (fun h : H ↦ t * (h : G))) hIH
        simpa only [Multiset.map_add, Multiset.map_map, Function.comp_def] using hsub
      have huniv_G :
          Finset.univ.val =
            Finset.univ.val.map (Subtype.val : H → G) +
              Finset.univ.val.map (fun h : H ↦ t * (h : G)) := by
        simpa [eCoset] using multiset_map_univ_sum_equiv eCoset id
      rw [hα_mult, hβ_mult]
      conv_rhs => rw [huniv_G]
      ac_rfl
    · exact exists_perm_quotient_multiset_odd G (Nat.not_even_iff_odd.mp heven)

/-- For every finite abelian group `G`, there exist permutations `α, β : Equiv.Perm G` such that
the multiset `{α(x) * x⁻¹ : x ∈ G} ∪ {β(x) * x⁻¹ : x ∈ G}` equals two copies of `G`. -/
theorem exists_perm_quotient_multiset_eq_two_copies (G : Type*) [CommGroup G] [Fintype G] :
    ∃ α β : Equiv.Perm G,
      Finset.univ.val.map (fun x : G ↦ α x * x⁻¹) +
        Finset.univ.val.map (fun x : G ↦ β x * x⁻¹) =
      Finset.univ.val + Finset.univ.val :=
  exists_perm_quotient_multiset_aux (Fintype.card G) G rfl

/-- For every finite abelian group `G`, there exist permutations `α, β : Equiv.Perm G` such that
every `g : G` occurs with multiplicity `2` in `{α(x) * x⁻¹ : x ∈ G} ∪ {β(x) * x⁻¹ : x ∈ G}`. -/
theorem exists_perm_quotient_count_eq_two (G : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] :
    ∃ α β : Equiv.Perm G, ∀ g : G,
      (Finset.univ.val.map (fun x : G ↦ α x * x⁻¹) +
        Finset.univ.val.map (fun x : G ↦ β x * x⁻¹)).count g = 2 := by
  obtain ⟨α, β, hmult⟩ := exists_perm_quotient_multiset_eq_two_copies G
  refine ⟨α, β, fun g ↦ ?_⟩
  rw [hmult, Multiset.count_add,
    Multiset.count_eq_one_of_mem (Finset.univ.nodup) (Finset.mem_univ g)]

end Papers.arxiv_2609_20208
