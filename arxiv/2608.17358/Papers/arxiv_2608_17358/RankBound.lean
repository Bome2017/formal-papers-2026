module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indraveni Chebolu, Arnab Mallick, Ch A S
   Murty, Seema Pangal, B S Rajpurohit, Harmesh Rana, "Adaptive Black-Box Exactness Barriers for
   Nearest-Source Girth Estimation in CONGEST", arXiv:2608.17358,
   https://arxiv.org/abs/2608.17358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2608_17358.Estimator

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform-Subset Rank Bound and Exchangeable Sampling Identities

This module formalizes Lemma 4 (`lem:rank`, Equation (8)) and the exchangeability / Bernoulli
conditioning facts from Sections 2.2 and 3.3 of arXiv:2608.17358.

## Main definitions

- `uniformSubsetPMF`: uniform distribution on the `Q`-element subsets of a finite vertex set `V`,
  via `Cslib.Probability.PMF.uniformOfFinset`.
- `bernoulliSubsetPMF`: independent Bernoulli(`p`) vertex sampling distribution on `Finset V`.

## Main results

- `card_powersetCard_inter_lt_bound`: exact integer bounds for the number of `Q`-subsets `S`
  containing `z` with `|S ∩ A| < k`, proved via the permutation-rank double-counting argument.
- `uniform_subset_rank_bound_pmf` (**Lemma 4 (`lem:rank`)**): for a uniformly random `Q`-subset
  `S ⊆ V`, if `A` is a set of `N` vertices strictly closer than `z` to `x`, then
  `Pr[z ∈ S ∧ z ∈ U(S, k, x)] ≤ min (Q / n) (k / (N + 1))`.
- `bernoulliSubsetPMF_cond_card`: conditioning an independent Bernoulli(`p`) sample on its
  realized cardinality `q` yields the exact uniform distribution on `q`-subsets.
- `perm_invariant_eq_uniform_on_card`: every permutation-invariant distribution on `Finset V`
  assigns equal mass to all `q`-subsets.
-/

public section

namespace Papers.arxiv_2608_17358

open SimpleGraph
open scoped BigOperators ENNReal NNReal

section PermutationRank

lemma powersetCard_univ_nonempty {V : Type*} [Fintype V] {Q : ℕ} (hQ : Q ≤ Fintype.card V) :
    (Finset.univ.powersetCard Q : Finset (Finset V)).Nonempty := by
  rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
  exact Nat.choose_pos hQ

/-- Uniform distribution on the `Q`-element subsets of `V` (`Q ≤ |V|`). -/
noncomputable def uniformSubsetPMF (V : Type*) [Fintype V]
    (Q : ℕ) (hQ : Q ≤ Fintype.card V) : PMF (Finset V) :=
  Cslib.Probability.PMF.uniformOfFinset (Finset.univ.powersetCard Q)
    (powersetCard_univ_nonempty hQ)

/-- Permutation transitivity on equal-cardinality subsets of a finite type `V`. -/
lemma exists_perm_map_eq {V : Type*} [Finite V] {S₁ S₂ : Finset V} (hcard : S₁.card = S₂.card) :
    ∃ τ : Equiv.Perm V, ∀ v : V, τ v ∈ S₂ ↔ v ∈ S₁ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcomp : S₁ᶜ.card = S₂ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  have e₁ : {v // v ∈ S₁} ≃ {v // v ∈ S₂} :=
    Fintype.equivOfCardEq (by simp [hcard])
  have e₂ : {v // v ∈ S₁ᶜ} ≃ {v // v ∈ S₂ᶜ} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcomp)
  let hsplit₁ : V ≃ {v // v ∈ S₁} ⊕ {v // v ∈ S₁ᶜ} :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun v ↦ by simp))
  let hsplit₂ : V ≃ {v // v ∈ S₂} ⊕ {v // v ∈ S₂ᶜ} :=
    (Equiv.sumCompl (· ∈ S₂)).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun v ↦ by simp))
  let τ : Equiv.Perm V := (hsplit₁.trans (Equiv.sumCongr e₁ e₂)).trans hsplit₂.symm
  refine ⟨τ, fun v ↦ ?_⟩
  by_cases hv : v ∈ S₁
  · have h1 : hsplit₁ v = Sum.inl ⟨v, hv⟩ := by
      simp [hsplit₁, Equiv.sumCompl_symm_apply_of_pos hv]
    have h2 : τ v = (e₁ ⟨v, hv⟩).val := by
      simp [τ, h1, hsplit₂]
    rw [h2]
    exact ⟨fun _ ↦ hv, fun _ ↦ (e₁ ⟨v, hv⟩).property⟩
  · have hvc : v ∈ S₁ᶜ := Finset.mem_compl.mpr hv
    have h1 : hsplit₁ v = Sum.inr ⟨v, hvc⟩ := by
      simp [hsplit₁, Equiv.sumCompl_symm_apply_of_neg hv]
      rfl
    have h2 : τ v = (e₂ ⟨v, hvc⟩).val := by
      simp [τ, h1, hsplit₂]
    rw [h2]
    have hnot : (e₂ ⟨v, hvc⟩).val ∉ S₂ := Finset.mem_compl.mp (e₂ ⟨v, hvc⟩).property
    exact ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h hv⟩

private lemma card_filter_rank_lt_le {V : Type*} {B : Finset V} {f : V → ℕ}
    (hf : Set.InjOn f (B : Set V)) (k : ℕ) :
    (B.filter fun b ↦ (B.filter fun b' ↦ f b' < f b).card < k).card ≤ k := by
  classical
  let r : V → ℕ := fun b ↦ (B.filter fun b' ↦ f b' < f b).card
  have hr_inj : Set.InjOn r (B : Set V) := by
    intro a ha b hb hEq
    rcases lt_trichotomy (f a) (f b) with hlt | heq | hgt
    · exfalso
      have hss : (B.filter fun b' ↦ f b' < f a) ⊂ (B.filter fun b' ↦ f b' < f b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun hEq' ↦ ?_⟩
        · rcases Finset.mem_filter.mp hx with ⟨hxB, hxa⟩
          exact Finset.mem_filter.mpr ⟨hxB, lt_trans hxa hlt⟩
        · have ha_in : a ∈ B.filter fun b' ↦ f b' < f b := Finset.mem_filter.mpr ⟨ha, hlt⟩
          have ha_self : a ∈ B.filter fun b' ↦ f b' < f a := by rwa [hEq']
          exact lt_irrefl _ (Finset.mem_filter.mp ha_self).2
      have := Finset.card_lt_card hss
      exact ne_of_lt this hEq
    · exact hf ha hb heq
    · exfalso
      have hss : (B.filter fun b' ↦ f b' < f b) ⊂ (B.filter fun b' ↦ f b' < f a) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun hEq' ↦ ?_⟩
        · rcases Finset.mem_filter.mp hx with ⟨hxB, hxb⟩
          exact Finset.mem_filter.mpr ⟨hxB, lt_trans hxb hgt⟩
        · have hb_in : b ∈ B.filter fun b' ↦ f b' < f a := Finset.mem_filter.mpr ⟨hb, hgt⟩
          have hb_self : b ∈ B.filter fun b' ↦ f b' < f b := by rwa [hEq']
          exact lt_irrefl _ (Finset.mem_filter.mp hb_self).2
      have := Finset.card_lt_card hss
      exact ne_of_lt this hEq.symm
  let S := B.filter fun b ↦ r b < k
  have hS_inj : Set.InjOn r (S : Set V) := hr_inj.mono (by exact_mod_cast Finset.filter_subset _ B)
  have hS_img : S.image r ⊆ Finset.range k := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨b, hb, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
  calc
    S.card = (S.image r).card := (Finset.card_image_of_injOn hS_inj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hS_img
    _ = k := Finset.card_range k

/-- Core combinatorial inequalities underlying **Lemma 4 (`lem:rank`)**:
for any distinguished vertex `z : V`, disjoint subset `A : Finset V` (`z ∉ A`),
`Q ≤ |V|`, and `k : ℕ`, letting `M` be the number of `Q`-subsets `S ⊆ V` with `z ∈ S`
and `|S ∩ A| < k`:
1. `|V| * M ≤ C(|V|, Q) * Q`, and
2. `(|A| + 1) * M ≤ C(|V|, Q) * k`. -/
theorem card_powersetCard_inter_lt_bound {V : Type*} [Fintype V] [DecidableEq V]
    (z : V) (A : Finset V) (hzA : z ∉ A)
    {Q : ℕ} (hQ : Q ≤ Fintype.card V) (k : ℕ) :
    let M := ((Finset.univ.powersetCard Q : Finset (Finset V)).filter
      fun S ↦ z ∈ S ∧ (S ∩ A).card < k).card
    Fintype.card V * M ≤ (Fintype.card V).choose Q * Q ∧
    (A.card + 1) * M ≤ (Fintype.card V).choose Q * k := by
  intro M
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let pos : Equiv.Perm V → V → ℕ := fun σ v ↦ (idx (σ v)).val
  let firstQ : Equiv.Perm V → Finset V := fun σ ↦ Finset.univ.filter fun v ↦ pos σ v < Q
  have hfirstQ_card : ∀ σ : Equiv.Perm V, (firstQ σ).card = Q := by
    intro σ
    have hbij : (firstQ σ).card =
        ((Finset.univ : Finset (Fin (Fintype.card V))).filter fun i ↦ i.val < Q).card := by
      refine Finset.card_bij (fun v _ ↦ idx (σ v)) ?_ ?_ ?_
      · intro v hv
        simp only [firstQ, pos, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv
      · intro a _ b _ hEq
        exact σ.injective (idx.injective hEq)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨σ.symm (idx.symm i), ?_, by simp⟩
        simp [firstQ, pos, hi]
    rw [hbij]
    have hfin : ((Finset.univ : Finset (Fin (Fintype.card V))).filter fun i ↦ i.val < Q).card =
        (Finset.range Q).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro a _ b _ hEq
        exact Fin.ext hEq
      · intro m hm
        have hmQ : m < Q := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hmQ hQ⟩, by simp [hmQ], rfl⟩
    rw [hfin, Finset.card_range]
  have hfirstQ_mem : ∀ σ : Equiv.Perm V, firstQ σ ∈ Finset.univ.powersetCard Q := fun σ ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hfirstQ_card σ⟩
  -- Every `Q`-subset has the exact same fiber size `c` under `firstQ`.
  let S₀ : Finset V := firstQ 1
  let fiber : Finset V → Finset (Equiv.Perm V) := fun S ↦ Finset.univ.filter fun σ ↦ firstQ σ = S
  have hfiber_eq : ∀ S ∈ Finset.univ.powersetCard Q, (fiber S).card = (fiber S₀).card := by
    intro S hS
    have hSc : S.card = S₀.card := by
      rw [(Finset.mem_powersetCard.mp hS).2, hfirstQ_card 1]
    obtain ⟨τ, hτ⟩ := exists_perm_map_eq hSc
    refine Finset.card_bij (fun σ _ ↦ σ * τ.symm) ?_ ?_ ?_
    · intro σ hσ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      ext v
      have h0 : v ∈ firstQ (σ * τ.symm) ↔ τ.symm v ∈ firstQ σ := by
        dsimp only [firstQ]
        rw [Finset.mem_filter, Finset.mem_filter]
        simp [pos]
      have h1 : τ.symm v ∈ firstQ σ ↔ τ.symm v ∈ S := by rw [hσ]
      have h2 : τ.symm v ∈ S ↔ v ∈ S₀ := by
        simpa using (hτ (τ.symm v)).symm
      exact h0.trans (h1.trans h2)
    · intro a _ b _ hEq
      exact mul_right_cancel hEq
    · intro σ hσ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨σ * τ, ?_, by ext x; simp⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      ext v
      have h0 : v ∈ firstQ (σ * τ) ↔ τ v ∈ firstQ σ := by
        dsimp only [firstQ]
        rw [Finset.mem_filter, Finset.mem_filter]
        simp [pos]
      have h1 : τ v ∈ firstQ σ ↔ τ v ∈ S₀ := by rw [hσ]
      exact h0.trans (h1.trans (hτ v))
  set c := (fiber S₀).card
  have hperm_total : Fintype.card (Equiv.Perm V) = (Fintype.card V).choose Q * c := by
    have hpart : (Finset.univ : Finset (Equiv.Perm V)).card =
        ∑ S ∈ Finset.univ.powersetCard Q, (fiber S).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_univ, Finset.mem_biUnion, fiber, Finset.mem_filter, true_and,
          true_iff]
        exact ⟨firstQ σ, hfirstQ_mem σ, rfl⟩
      · intro S₁ _ S₂ _ hne
        exact Finset.disjoint_filter.mpr fun σ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← Finset.card_univ, hpart, Finset.sum_congr rfl hfiber_eq, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
  have hc_pos : 0 < c := by
    have hpos : 0 < Fintype.card (Equiv.Perm V) := Fintype.card_pos
    rw [hperm_total] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hlift : ∀ (P : Finset V → Prop) [DecidablePred P],
      ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ P (firstQ σ)).card =
      ((Finset.univ.powersetCard Q).filter P).card * c := by
    intro P _
    have hbi : ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ P (firstQ σ)) =
        ((Finset.univ.powersetCard Q).filter P).biUnion fiber := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
      constructor
      · intro hP
        exact ⟨firstQ σ, ⟨hfirstQ_mem σ, hP⟩, rfl⟩
      · rintro ⟨S, ⟨_, hPS⟩, rfl⟩
        exact hPS
    rw [hbi, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun S hS ↦ hfiber_eq S (Finset.mem_filter.mp hS).1),
        Finset.sum_const, smul_eq_mul]
    · intro S₁ _ S₂ _ hne
      exact Finset.disjoint_filter.mpr fun σ _ h1 h2 ↦ hne (h1.symm.trans h2)
  -- Part 1: `|V| * M ≤ C(|V|, Q) * Q` via double counting `(σ, v)` with `v ∈ firstQ σ`.
  have hpart1 : Fintype.card V * M ≤ (Fintype.card V).choose Q * Q := by
    have hM_le : M * c ≤
        ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ z ∈ firstQ σ).card := by
      rw [← hlift (fun S ↦ z ∈ S ∧ (S ∩ A).card < k)]
      refine Finset.card_le_card fun σ hσ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hσ.1
    have hswap_z : ∀ v : V,
        ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ v ∈ firstQ σ).card =
        ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ z ∈ firstQ σ).card := by
      intro v
      refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap z v) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, firstQ, pos,
          Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at hσ ⊢
        exact hσ
      · intro a _ b _ hEq
        exact mul_right_cancel hEq
      · intro σ hσ
        refine ⟨σ * Equiv.swap z v, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, firstQ, pos,
          Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right] at hσ ⊢
        exact hσ
    have hdouble : Fintype.card V *
        ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ z ∈ firstQ σ).card =
        Fintype.card (Equiv.Perm V) * Q := by
      calc
        Fintype.card V *
            ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ z ∈ firstQ σ).card
            = ∑ v : V,
                ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ v ∈ firstQ σ).card := by
              rw [Finset.sum_congr rfl (fun v _ ↦ hswap_z v), Finset.sum_const,
                Finset.card_univ, smul_eq_mul]
        _ = ∑ v : V, ∑ σ : Equiv.Perm V, if v ∈ firstQ σ then 1 else 0 := by
              simp_rw [Finset.card_filter]
        _ = ∑ σ : Equiv.Perm V, ∑ v : V, if v ∈ firstQ σ then 1 else 0 := Finset.sum_comm
        _ = ∑ σ : Equiv.Perm V, (firstQ σ).card := by
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ _σ : Equiv.Perm V, Q := Finset.sum_congr rfl (fun σ _ ↦ hfirstQ_card σ)
        _ = Fintype.card (Equiv.Perm V) * Q := by simp
    have hmul : (Fintype.card V * M) * c ≤ ((Fintype.card V).choose Q * Q) * c := by
      calc
        (Fintype.card V * M) * c = Fintype.card V * (M * c) := by ring
        _ ≤ Fintype.card V *
              ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ z ∈ firstQ σ).card :=
              Nat.mul_le_mul_left _ hM_le
        _ = Fintype.card (Equiv.Perm V) * Q := hdouble
        _ = ((Fintype.card V).choose Q * Q) * c := by rw [hperm_total]; ring
    exact Nat.le_of_mul_le_mul_right hmul hc_pos
  -- Part 2: `(|A| + 1) * M ≤ C(|V|, Q) * k` via relative rank inside `B = insert z A`.
  have hpart2 : (A.card + 1) * M ≤ (Fintype.card V).choose Q * k := by
    let B : Finset V := insert z A
    have hB_card : B.card = A.card + 1 := Finset.card_insert_of_notMem hzA
    let rankB : Equiv.Perm V → V → ℕ := fun σ b ↦ (B.filter fun b' ↦ pos σ b' < pos σ b).card
    have hM_le : M * c ≤
        ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ rankB σ z < k).card := by
      rw [← hlift (fun S ↦ z ∈ S ∧ (S ∩ A).card < k)]
      refine Finset.card_le_card fun σ hσ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rcases hσ with ⟨hzS, hinter⟩
      have hz_pos : pos σ z < Q := (Finset.mem_filter.mp hzS).2
      refine lt_of_le_of_lt ?_ hinter
      refine Finset.card_le_card fun b' hb' ↦ ?_
      rcases Finset.mem_filter.mp hb' with ⟨hb'B, hlt⟩
      have hb'ne : b' ≠ z := fun h ↦ lt_irrefl _ (h ▸ hlt)
      have hb'A : b' ∈ A := (Finset.mem_insert.mp hb'B).resolve_left hb'ne
      have hb'Q : b' ∈ firstQ σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hlt hz_pos⟩
      exact Finset.mem_inter.mpr ⟨hb'Q, hb'A⟩
    have hswap_b : ∀ b ∈ B,
        ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ rankB σ b < k).card =
        ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ rankB σ z < k).card := by
      intro b hbB
      have hrank_swap : ∀ σ : Equiv.Perm V, rankB (σ * Equiv.swap z b) z = rankB σ b := by
        intro σ
        refine Finset.card_bij (fun x _ ↦ Equiv.swap z b x) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxB, hlt⟩
          have hx_img : Equiv.swap z b x ∈ B := by
            by_cases hxz : x = z
            · subst hxz; simpa using hbB
            · by_cases hxb : x = b
              · subst hxb; simp [B]
              · rw [Equiv.swap_apply_of_ne_of_ne hxz hxb]; exact hxB
          refine Finset.mem_filter.mpr ⟨hx_img, ?_⟩
          simpa [pos] using hlt
        · intro x₁ _ x₂ _ hEq
          exact (Equiv.swap z b).injective hEq
        · intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hyB, hlt⟩
          have hy_pre : Equiv.swap z b y ∈ B := by
            by_cases hyz : y = z
            · subst hyz; simpa using hbB
            · by_cases hyb : y = b
              · subst hyb; simp [B]
              · rw [Equiv.swap_apply_of_ne_of_ne hyz hyb]; exact hyB
          refine ⟨Equiv.swap z b y, Finset.mem_filter.mpr ⟨hy_pre, ?_⟩, by simp⟩
          simpa [pos] using hlt
      refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap z b) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rwa [hrank_swap σ]
      · intro a _ b' _ hEq
        exact mul_right_cancel hEq
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨σ * Equiv.swap z b, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : rankB (σ * Equiv.swap z b * Equiv.swap z b) z =
            rankB (σ * Equiv.swap z b) b := hrank_swap (σ * Equiv.swap z b)
        have hmul_id : σ * Equiv.swap z b * Equiv.swap z b = σ := by simp
        rw [hmul_id] at h1
        exact h1 ▸ hσ
    have hdouble : B.card *
        ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ rankB σ z < k).card ≤
        Fintype.card (Equiv.Perm V) * k := by
      calc
        B.card * ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ rankB σ z < k).card
            = ∑ b ∈ B,
                ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ rankB σ b < k).card := by
              rw [Finset.sum_congr rfl hswap_b, Finset.sum_const, smul_eq_mul]
        _ = ∑ b ∈ B, ∑ σ : Equiv.Perm V, if rankB σ b < k then 1 else 0 := by
              simp_rw [Finset.card_filter]
        _ = ∑ σ : Equiv.Perm V, ∑ b ∈ B, if rankB σ b < k then 1 else 0 := Finset.sum_comm
        _ = ∑ σ : Equiv.Perm V, (B.filter fun b ↦ rankB σ b < k).card := by
              simp_rw [Finset.card_filter]
        _ ≤ ∑ _σ : Equiv.Perm V, k := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              refine card_filter_rank_lt_le (B := B) (f := pos σ) ?_ k
              intro a _ b _ hEq
              exact σ.injective (idx.injective (Fin.ext hEq))
        _ = Fintype.card (Equiv.Perm V) * k := by simp
    have hmul : ((A.card + 1) * M) * c ≤ ((Fintype.card V).choose Q * k) * c := by
      calc
        ((A.card + 1) * M) * c = B.card * (M * c) := by rw [hB_card]; ring
        _ ≤ B.card *
              ((Finset.univ : Finset (Equiv.Perm V)).filter fun σ ↦ rankB σ z < k).card :=
              Nat.mul_le_mul_left _ hM_le
        _ ≤ Fintype.card (Equiv.Perm V) * k := hdouble
        _ = ((Fintype.card V).choose Q * k) * c := by rw [hperm_total]; ring
    exact Nat.le_of_mul_le_mul_right hmul hc_pos
  exact ⟨hpart1, hpart2⟩

/-- Real-valued form of **Lemma 4 (`lem:rank`)** for the combinatorial event
`z ∈ S ∧ |S ∩ A| < k`. -/
theorem uniform_subset_inter_lt_bound_real {V : Type*} [Fintype V] [DecidableEq V]
    (z : V) (A : Finset V) (hzA : z ∉ A)
    {Q : ℕ} (hQ : Q ≤ Fintype.card V) (k : ℕ) :
    (((Finset.univ.powersetCard Q : Finset (Finset V)).filter
      fun S ↦ z ∈ S ∧ (S ∩ A).card < k).card : ℝ) / ((Fintype.card V).choose Q : ℝ) ≤
      min ((Q : ℝ) / (Fintype.card V : ℝ)) ((k : ℝ) / ((A.card : ℝ) + 1)) := by
  have ⟨h1, h2⟩ := card_powersetCard_inter_lt_bound z A hzA hQ k
  have hch_pos : (0 : ℝ) < ((Fintype.card V).choose Q : ℝ) := by
    exact_mod_cast Nat.choose_pos hQ
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨z⟩
  have hN_pos : (0 : ℝ) < (A.card : ℝ) + 1 := by positivity
  refine le_min ?_ ?_
  · rw [div_le_div_iff₀ hch_pos hn_pos]
    have h1' : (Fintype.card V : ℝ) *
        (((Finset.univ.powersetCard Q : Finset (Finset V)).filter
          fun S ↦ z ∈ S ∧ (S ∩ A).card < k).card : ℝ) ≤
        ((Fintype.card V).choose Q : ℝ) * (Q : ℝ) := by exact_mod_cast h1
    linarith
  · rw [div_le_div_iff₀ hch_pos hN_pos]
    have h2' : ((A.card : ℝ) + 1) *
        (((Finset.univ.powersetCard Q : Finset (Finset V)).filter
          fun S ↦ z ∈ S ∧ (S ∩ A).card < k).card : ℝ) ≤
        ((Fintype.card V).choose Q : ℝ) * (k : ℝ) := by exact_mod_cast h2
    linarith

/-- **Lemma 4 (`lem:rank`, Equation (8))**: Let `z` be a distinguished vertex and `A` a set of `N`
other vertices strictly closer than `z` to `x` in `G`. For a uniformly random `Q`-subset `S ⊆ V`
and any capacity `k`,
`Pr[z ∈ S ∧ z ∈ U(S, k, x)] ≤ min (Q / |V|) (k / (|A| + 1))`. -/
theorem uniform_subset_rank_bound_pmf {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (x z : V)
    (A : Finset V) (hA : ∀ a ∈ A, G.edist a x < G.edist z x)
    {Q : ℕ} (hQ : Q ≤ Fintype.card V) (k : ℕ) :
    ((uniformSubsetPMF V Q hQ).toOuterMeasure
      {S : Finset V | z ∈ S ∧ z ∈ nearestSources G S k x}).toReal ≤
      min ((Q : ℝ) / (Fintype.card V : ℝ)) ((k : ℝ) / ((A.card : ℝ) + 1)) := by
  classical
  have hzA : z ∉ A := fun hz ↦ lt_irrefl _ (hA z hz)
  rw [uniformSubsetPMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  have hsub : ((Finset.univ.powersetCard Q).filter
      fun S ↦ S ∈ {S : Finset V | z ∈ S ∧ z ∈ nearestSources G S k x}) ⊆
      ((Finset.univ.powersetCard Q).filter fun S ↦ z ∈ S ∧ (S ∩ A).card < k) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSQ, hzS, hzRet⟩
    exact Finset.mem_filter.mpr ⟨hSQ, hzS, card_inter_lt_of_mem_nearestSources hzRet hA⟩
  have hcard_le : (((Finset.univ.powersetCard Q).filter
      fun S ↦ S ∈ {S : Finset V | z ∈ S ∧ z ∈ nearestSources G S k x}).card : ℝ) ≤
      (((Finset.univ.powersetCard Q).filter fun S ↦ z ∈ S ∧ (S ∩ A).card < k).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcard_pow : ((Finset.univ.powersetCard Q : Finset (Finset V)).card : ℝ) =
      ((Fintype.card V).choose Q : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  rw [hcard_pow]
  have hch_nn : (0 : ℝ) ≤ ((Fintype.card V).choose Q : ℝ) := by positivity
  exact le_trans (div_le_div_of_nonneg_right hcard_le hch_nn)
    (uniform_subset_inter_lt_bound_real z A hzA hQ k)

end PermutationRank

section ExchangeableAndBernoulli

/-- Independent Bernoulli(`p`) vertex sampling weight `p^|S| (1 - p)^(|V| - |S|)` in `ℝ≥0∞`. -/
noncomputable def bernoulliSubsetWeight (V : Type*) [Fintype V]
    (p : Set.Icc (0 : ℝ) 1) (S : Finset V) : ℝ≥0∞ :=
  ENNReal.ofReal ((p.1 : ℝ) ^ S.card * (1 - (p.1 : ℝ)) ^ (Fintype.card V - S.card))

lemma bernoulliSubsetWeight_eq_of_card_eq {V : Type*} [Fintype V]
    (p : Set.Icc (0 : ℝ) 1) {S₁ S₂ : Finset V} (h : S₁.card = S₂.card) :
    bernoulliSubsetWeight V p S₁ = bernoulliSubsetWeight V p S₂ := by
  simp [bernoulliSubsetWeight, h]

lemma tsum_bernoulliSubsetWeight (V : Type*) [Fintype V] (p : Set.Icc (0 : ℝ) 1) :
    ∑' S : Finset V, bernoulliSubsetWeight V p S = 1 := by
  classical
  rw [tsum_fintype]
  have hnn : ∀ S : Finset V,
      0 ≤ (p.1 : ℝ) ^ S.card * (1 - (p.1 : ℝ)) ^ (Fintype.card V - S.card) := by
    intro S
    have hp0 : 0 ≤ (p.1 : ℝ) := p.2.1
    have hp1 : 0 ≤ 1 - (p.1 : ℝ) := by linarith [p.2.2]
    positivity
  simp_rw [bernoulliSubsetWeight]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ hnn S)]
  have hsum : ∑ S : Finset V,
      (p.1 : ℝ) ^ S.card * (1 - (p.1 : ℝ)) ^ (Fintype.card V - S.card) = 1 := by
    have hpart : (Finset.univ : Finset (Finset V)) =
        (Finset.range (Fintype.card V + 1)).biUnion
          (fun q ↦ (Finset.univ : Finset V).powersetCard q) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S), rfl⟩
    rw [hpart, Finset.sum_biUnion]
    · have hinner : ∀ q ∈ Finset.range (Fintype.card V + 1),
          ∑ S ∈ (Finset.univ : Finset V).powersetCard q,
            (p.1 : ℝ) ^ S.card * (1 - (p.1 : ℝ)) ^ (Fintype.card V - S.card) =
          (p.1 : ℝ) ^ q * (1 - (p.1 : ℝ)) ^ (Fintype.card V - q) *
            ((Fintype.card V).choose q : ℝ) := by
        intro q _
        have hconst : ∀ S ∈ (Finset.univ : Finset V).powersetCard q,
            (p.1 : ℝ) ^ S.card * (1 - (p.1 : ℝ)) ^ (Fintype.card V - S.card) =
            (p.1 : ℝ) ^ q * (1 - (p.1 : ℝ)) ^ (Fintype.card V - q) := by
          intro S hS
          rw [(Finset.mem_powersetCard.mp hS).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hinner, ← add_pow (p.1 : ℝ) (1 - (p.1 : ℝ)) (Fintype.card V)]
      simp
    · intro q₁ _ q₂ _ hne
      exact Finset.disjoint_left.mpr fun S h1 h2 ↦
        hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hsum, ENNReal.ofReal_one]

/-- Independent Bernoulli(`p`) vertex sampling distribution on `Finset V`. -/
noncomputable def bernoulliSubsetPMF (V : Type*) [Fintype V]
    (p : Set.Icc (0 : ℝ) 1) : PMF (Finset V) :=
  ⟨bernoulliSubsetWeight V p,
    (tsum_bernoulliSubsetWeight V p) ▸ CompleteLattice.summable.hasSum⟩

/-- Any permutation-invariant `PMF` on `Finset V` assigns equal mass to every `q`-subset, hence
conditioning on cardinality `q` yields the uniform distribution on `q`-subsets. -/
theorem perm_invariant_eq_uniform_on_card {V : Type*} [Fintype V] (d : PMF (Finset V))
    (hinv : ∀ (τ : Equiv.Perm V) (S : Finset V), d (S.map τ.toEmbedding) = d S)
    {q : ℕ} (hq : q ≤ Fintype.card V) {S : Finset V} (hS : S.card = q) :
    d S = (((Fintype.card V).choose q : ℝ≥0∞)⁻¹) *
      d.toOuterMeasure {T : Finset V | T.card = q} := by
  classical
  have heq : ∀ T ∈ (Finset.univ : Finset V).powersetCard q, d T = d S := by
    intro T hT
    have hTc : T.card = S.card := (Finset.mem_powersetCard.mp hT).2.trans hS.symm
    obtain ⟨τ, hτ⟩ := exists_perm_map_eq hTc
    have hmap : T.map τ.toEmbedding = S := by
      ext v
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨u, huT, rfl⟩
        exact (hτ u).mpr huT
      · intro hvS
        refine ⟨τ.symm v, ?_, by simp⟩
        exact (hτ (τ.symm v)).mp (by simpa using hvS)
    rw [← hmap, hinv τ T]
  have hmeas : d.toOuterMeasure {T : Finset V | T.card = q} =
      ((Fintype.card V).choose q : ℝ≥0∞) * d S := by
    rw [PMF.toOuterMeasure_apply]
    have htsum : (∑' T : Finset V, {T : Finset V | T.card = q}.indicator d T) =
        ∑ T ∈ (Finset.univ : Finset V).powersetCard q, d T := by
      rw [tsum_fintype]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp [Finset.mem_powersetCard]
    rw [htsum, Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, nsmul_eq_mul]
  rw [hmeas, ← mul_assoc]
  have hpos : ((Fintype.card V).choose q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hq).ne'
  have htop : ((Fintype.card V).choose q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.inv_mul_cancel hpos htop, one_mul]

/-- Conditioning an independent Bernoulli(`p`) sample on its realized cardinality `q` gives the
exact uniform distribution on `q`-subsets (used in Definition 1 and Proposition 1). -/
theorem bernoulliSubsetPMF_cond_card {V : Type*} [Fintype V] (p : Set.Icc (0 : ℝ) 1) {q : ℕ}
    (hq : q ≤ Fintype.card V) {S : Finset V} (hS : S.card = q) :
    bernoulliSubsetPMF V p S = (((Fintype.card V).choose q : ℝ≥0∞)⁻¹) *
      (bernoulliSubsetPMF V p).toOuterMeasure {T : Finset V | T.card = q} := by
  refine perm_invariant_eq_uniform_on_card (bernoulliSubsetPMF V p) ?_ hq hS
  intro τ T
  exact bernoulliSubsetWeight_eq_of_card_eq p (Finset.card_map _)

/-- Conditioning a fixed-cardinality uniform `q₀`-subset sample on its realized cardinality `q`
satisfies the exact conditional uniformity identity (used in Proposition 1). -/
theorem uniformSubsetPMF_cond_card {V : Type*} [Fintype V] {q₀ : ℕ}
    (hq₀ : q₀ ≤ Fintype.card V) {q : ℕ} (hq : q ≤ Fintype.card V)
    {S : Finset V} (hS : S.card = q) :
    uniformSubsetPMF V q₀ hq₀ S = (((Fintype.card V).choose q : ℝ≥0∞)⁻¹) *
      (uniformSubsetPMF V q₀ hq₀).toOuterMeasure {T : Finset V | T.card = q} := by
  refine perm_invariant_eq_uniform_on_card (uniformSubsetPMF V q₀ hq₀) ?_ hq hS
  intro τ T
  unfold uniformSubsetPMF
  rw [Cslib.Probability.PMF.uniformOfFinset_apply, Cslib.Probability.PMF.uniformOfFinset_apply]
  have hiff : T.map τ.toEmbedding ∈ (Finset.univ : Finset V).powersetCard q₀ ↔
      T ∈ (Finset.univ : Finset V).powersetCard q₀ := by
    simp [Finset.mem_powersetCard]
  by_cases hT : T ∈ (Finset.univ : Finset V).powersetCard q₀
  · simp [hT, hiff.mpr hT]
  · simp [hT, mt hiff.mp hT]

/-- Exact formula for `(uniformSubsetPMF V q hq).toOuterMeasure E` in `ℝ≥0∞`. -/
lemma uniformSubsetPMF_toOuterMeasure {V : Type*} [Fintype V] {q : ℕ}
    (hq : q ≤ Fintype.card V) (E : Set (Finset V)) [DecidablePred (· ∈ E)] :
    (uniformSubsetPMF V q hq).toOuterMeasure E =
      ((((Finset.univ : Finset V).powersetCard q).filter (· ∈ E)).card : ℝ≥0∞) /
        ((Fintype.card V).choose q : ℝ≥0∞) := by
  unfold uniformSubsetPMF
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset, Finset.card_powersetCard,
    Finset.card_univ, div_eq_mul_inv]

/-- Exact real-valued formula for `((uniformSubsetPMF V q hq).toOuterMeasure E).toReal`. -/
lemma uniformSubsetPMF_toOuterMeasure_toReal {V : Type*} [Fintype V] {q : ℕ}
    (hq : q ≤ Fintype.card V) (E : Set (Finset V)) [DecidablePred (· ∈ E)] :
    ((uniformSubsetPMF V q hq).toOuterMeasure E).toReal =
      ((((Finset.univ : Finset V).powersetCard q).filter (· ∈ E)).card : ℝ) /
        ((Fintype.card V).choose q : ℝ) := by
  rw [uniformSubsetPMF_toOuterMeasure hq E, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

end ExchangeableAndBernoulli

end Papers.arxiv_2608_17358

end
