module

/- Source paper attribution (adapted work):
   Creators: Bill Jackson, Shin-ichi Tanigawa
   Title: Symmetric Powers of Matroids
   Source: arXiv:2607.06228 (https://arxiv.org/abs/2607.06228), arXiv math.CO (2026)
   Copyright: Copyright © 2026 Bill Jackson, Shin-ichi Tanigawa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Distributed without warranties of any kind (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import Papers.arxiv_2607_06228.Properties
public import Papers.arxiv_2607_06228.WordPartitions

import Mathlib.Tactic.FinCases

/-!
# Canonical Subsets, Construction Trees, and 0-Extensions

This module formalizes canonical subsets of $\mathrm{Sym}_k(X)$ with respect to a matroid `M`,
the Weak and Strong Canonical Base Properties (`WCBP` and `CBP`), construction trees encoding
recursive decompositions of canonical subsets, and the $0$-extension reachability lemmas used to
derive `WCBP` and `CBP` from `ZeroExtP`.

## Main declarations

- Canonical subsets and `WCBP`: `IsCanonicalSubset`, `IsCanonicalSubset.pos_k`,
  `IsCanonicalSubset.subset_symOn`, `IsCanonicalSubset.step_union`,
  `IsCanonicalSubset.exists`, `isCanonicalSubset_unif_three_five_example`,
  `IsCanonicalSubset.ncard_eq`, `WCBP`, `wcbp_def`,
  `isCanonicalSubset_mul_base`, `symSetLexLt_mul_base_of_isCanonicalSubset`.
- Construction trees and `CBP`: `ConstructionTree`, `ConstructionTree.toSet`,
  `ConstructionTree.toSet_isCanonicalSubset`,
  `IsCanonicalSubset.exists_constructionTree`, `ConstructionTree.Leaf`,
  `ConstructionTree.leafDeg`, `ConstructionTree.leafTau`,
  `ConstructionTree.leafDomain`, `ConstructionTree.leafBaseSet`,
  `ConstructionTree.leafSupport`, `ConstructionTree.leafWords`,
  `ConstructionTree.prefixDomain`, `ConstructionTree.prefixWords`,
  `ConstructionTree.rightmostLeaf`,
  `ConstructionTree.biUnion_leafSupport_eq`,
  `ConstructionTree.pairwise_disjoint_leafSupport`,
  `ConstructionTree.biUnion_leafWords_eq`,
  `ConstructionTree.pairwise_disjoint_leafWords`,
  `ConstructionTree.not_isSubword_leafTau_of_lt`,
  `CBP`, `cbp_def`, `CBP.wcbp`, `WCBP.cbp_two`.
- 0-extensions and canonical construction: `ZeroExtStep`, `zeroExtStep_def`,
  `ZeroExtReachable`, `ZeroExtReachable.refl`,
  `ZeroExtReachable.single`, `ZeroExtReachable.trans`,
  `ZeroExtReachable.indep`, `ZeroExtReachable.prepend`,
  `zeroExtReachable_symOn_of_indep`,
  `IsCanonicalSubset.zeroExtReachable`,
  `ConstructionTree.zeroExtReachable_prefix`.

## Source correspondence

In Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`,
Sections 5.1–5.3):

- Section 5.1: `IsCanonicalSubset`, `isCanonicalSubset_unif_three_five_example`,
  `\label{lem:canonical_size}` (`IsCanonicalSubset.ncard_eq`), `WCBP`,
  `\label{lem:lex_min}` (`isCanonicalSubset_mul_base`,
  `symSetLexLt_mul_base_of_isCanonicalSubset`).
- Section 5.2: `ConstructionTree`, `\eqref{eq:leaf}`
  (`ConstructionTree.biUnion_leafSupport_eq`,
  `ConstructionTree.pairwise_disjoint_leafSupport`,
  `ConstructionTree.biUnion_leafWords_eq`,
  `ConstructionTree.pairwise_disjoint_leafWords`), `\eqref{eq:leaf1.5}`
  (`ConstructionTree.not_isSubword_leafTau_of_lt`), `\eqref{eq:leaf2}`
  (`ConstructionTree.prefixDomain`, `ConstructionTree.prefixWords`),
  `CBP`, `\label{lem:weakstrongCBP}` (`CBP.wcbp`, `WCBP.cbp_two`).
- Section 5.3: `ZeroExtStep`, `ZeroExtReachable`,
  `\label{lem:canonical_construction_independent}` (`zeroExtReachable_symOn_of_indep`),
  `\label{lem:canonical_construction}` (`IsCanonicalSubset.zeroExtReachable`),
  `\label{lem:canonical_construction_finer}` (`ConstructionTree.zeroExtReachable_prefix`).

## Formalization Notes

None.
-/

@[expose] public section

open Set Function Matroid

namespace Papers.arxiv_2607_06228

section SymHelpers

variable {V : Type*} {M : Matroid V}

private lemma symMul_nil_left {k : ℕ} (h : 0 + k = k) (A : Set (Sym V k)) :
    symMul h {Sym.nil} A = A := by
  ext s; simp only [mem_symMul, mem_singleton_iff]
  refine ⟨fun ⟨_, hα, β, hβ, heq⟩ ↦ ?_, fun hs ↦ ⟨Sym.nil, rfl, s, hs, by simp⟩⟩
  subst hα; simp only [symConcat_zero_left] at heq; exact heq ▸ hβ

private lemma symMul_singleton_disjoint_symOn {k : ℕ} (hk : 1 ≤ k) (v : V)
    (A : Set (Sym V (k - 1))) (Y : Set V) (hvY : v ∉ Y) :
    Disjoint (symOn Y k) (symMul (Nat.add_sub_cancel' hk) (symOne {v}) A) := by
  rw [Set.disjoint_left]
  rintro s hs ⟨_, ⟨u, rfl, rfl⟩, _, -, rfl⟩
  exact hvY (hs u (mem_symConcat.mpr (Or.inl (by simp))))

private lemma symMul_singleton_inter_symOn_diff {k : ℕ} (hk : 1 ≤ k) (v : V)
    {X : Set V} {S' : Set (Sym V k)} {S'' : Set (Sym V (k - 1))}
    (hS' : S' ⊆ symOn (X \ {v}) k) :
    (S' ∪ symMul (Nat.add_sub_cancel' hk) (symOne {v}) S'') ∩
        symOn (X \ {v}) k = S' := by
  have hdisj := symMul_singleton_disjoint_symOn hk v S'' (X \ {v}) (fun h ↦ h.2 rfl)
  rw [union_inter_distrib_right, inter_eq_self_of_subset_left hS', hdisj.symm.inter_eq, union_empty]

private lemma symLink_singleton_union {k : ℕ} (hk : 1 ≤ k) (v : V)
    {X : Set V} {S' : Set (Sym V k)} {S'' : Set (Sym V (k - 1))}
    (hS' : S' ⊆ symOn (X \ {v}) k) :
    symLink hk (symSingleton v)
        (S' ∪ symMul (Nat.add_sub_cancel' hk) (symOne {v}) S'') = S'' := by
  ext β
  simp only [mem_symLink, mem_union, mem_symMul, mem_symOne, mem_singleton_iff]
  constructor
  · rintro (h | ⟨_, ⟨u, rfl, rfl⟩, γ, hγ, heq⟩)
    · exact ((hS' h v (mem_symConcat.mpr (Or.inl (by simp)))).2 rfl).elim
    · have hcast : symConcat (Nat.add_sub_cancel' hk) (symSingleton u) γ =
          symConcat (Nat.add_sub_of_le hk) (symSingleton u) γ := rfl
      rw [hcast] at heq
      rwa [← (symConcat_inj_right (Nat.add_sub_of_le hk) (symSingleton u)).mp heq]
  · exact fun hβ ↦ Or.inr ⟨symSingleton v, ⟨v, rfl, rfl⟩, β, hβ, rfl⟩

private lemma symOn_split_sdiff_singleton {k : ℕ} (hk : 1 ≤ k) (v : V) {X : Set V}
    (hv : v ∈ X) :
    symOn X k =
      symOn (X \ {v}) k ∪
        symMul (Nat.add_sub_cancel' hk) (symOne {v}) (symOn X (k - 1)) := by
  have h1 := symOn_insert_eq_union hk v (X \ {v})
  rwa [Set.insert_sdiff_self_of_mem hv] at h1

private lemma subset_symOn_split {k : ℕ} (hk : 1 ≤ k) (v : V) {X : Set V}
    {S : Set (Sym V k)} (hSX : S ⊆ symOn X k) :
    (S ∩ symOn (X \ {v}) k) ∪
      symMul (Nat.add_sub_cancel' hk) (symOne {v})
        (symLink hk (symSingleton v) S) = S := by
  classical
  ext s
  simp only [mem_union, mem_inter_iff, mem_symMul, mem_symOne, mem_singleton_iff,
    mem_symLink]
  constructor
  · rintro (⟨hs, _⟩ | ⟨_, ⟨_, rfl, rfl⟩, _, hβ, rfl⟩)
    · exact hs
    · exact hβ
  · intro hs
    by_cases hvs : v ∈ s
    · right
      have hv' : v ∈ (s : Multiset V) := Sym.mem_coe.mpr hvs
      have hcard : Multiset.card ((s : Multiset V).erase v) = k - 1 := by
        rw [Multiset.card_erase_of_mem hv', Sym.card_coe, Nat.pred_eq_sub_one]
      let β : Sym V (k - 1) := ⟨(s : Multiset V).erase v, hcard⟩
      have heq : symConcat (Nat.add_sub_of_le hk) (symSingleton v) β = s := Sym.ext <| by
        rw [coe_symConcat, coe_symSingleton, Sym.coe_mk, Multiset.singleton_add]
        exact Multiset.cons_erase hv'
      exact ⟨symSingleton v, ⟨v, rfl, rfl⟩, β, by rwa [heq], heq⟩
    · exact Or.inl ⟨hs, fun u hu ↦ ⟨hSX hs u hu, fun h ↦ hvs (h ▸ hu)⟩⟩

private lemma symMul_singleton_ncard {k : ℕ} (hk : 1 ≤ k) (v : V) (A : Set (Sym V (k - 1))) :
    (symMul (Nat.add_sub_cancel' hk) (symOne {v}) A).ncard = A.ncard := by
  rw [symLift_singleton_eq_symMul hk v A, Set.ncard_image_of_injective]
  intro a b h
  exact Sym.ext (by simpa only [← Sym.coe_inj, coe_symPrepend, Multiset.cons_inj_right] using h)

private lemma not_isColoop_exists_of_dep {X : Set V} (hX : M.Dep X) :
    ∃ v ∈ X, ¬ (M ↾ X).IsColoop v := by
  by_contra hall; push Not at hall
  have hcol : (M ↾ X).E ⊆ (M ↾ X).coloops := fun v hv ↦ hall v hv
  have hind : (M ↾ X).Indep (∅ ∪ X) :=
    (union_indep_iff_indep_of_subset_coloops hcol).mpr (M ↾ X).empty_indep
  rw [empty_union] at hind
  exact hX.not_indep (restrict_indep_iff.mp hind).1

private lemma restrict_isColoop_sdiff_rk {X : Set V}
    {v : V} (hcol : ¬ (M ↾ X).IsColoop v) : M.rk (X \ {v}) = M.rk X := by
  have hr1 : (M ↾ X).rank = M.rk X := by
    rw [← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl]
  have hset : (X \ {v}) \ {v} ∩ X = X \ {v} := by ext x; simp_all
  have hr2 : ((M ↾ X) ＼ {v}).rank = M.rk (X \ {v}) := by
    rw [← rk_ground, delete_ground, restrict_ground_eq, delete_rk_eq, restrict_rk_eq', hset]
  rw [← hr2, ← hr1]
  exact deleteElem_rank_eq_of_not_isColoop hcol

private lemma symMul_one_symOn_zero {A : Set (Sym V 1)} :
    symMul (Nat.add_sub_cancel' (le_refl 1)) A (symOn (∅ : Set V) 0) = A := by
  ext s; simp only [mem_symMul, symOn_zero, mem_univ, true_and]
  refine ⟨fun ⟨α, hα, β, heq⟩ ↦ ?_, fun hs ↦ ⟨s, hs, Sym.nil, by simp⟩⟩
  have h0 := Sym.eq_nil_of_card_zero β; subst h0; subst heq; simpa using hα

private lemma symMul_symOne_symOn_eq_symOn {k : ℕ} (hk : 1 ≤ k) (X : Set V) :
    symMul (Nat.add_sub_cancel' hk) (symOne X) (symOn X (k - 1)) = symOn X k := by
  classical
  ext s; simp only [mem_symMul, mem_symOne, mem_symOn]
  constructor
  · rintro ⟨_, ⟨v, hvX, rfl⟩, β, hβ, rfl⟩ u hu
    exact (mem_symConcat.mp hu).elim (fun h ↦ (mem_symSingleton.mp h) ▸ hvX) (hβ u)
  · intro hs
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); subst hm
    obtain ⟨v, hv⟩ := Sym.exists_mem s
    have hv' : v ∈ (s : Multiset V) := Sym.mem_coe.mpr hv
    have hcard : Multiset.card ((s : Multiset V).erase v) = m := by
      rw [Multiset.card_erase_of_mem hv', Sym.card_coe, Nat.pred_succ]
    let β : Sym V (m + 1 - 1) := ⟨(s : Multiset V).erase v, hcard⟩
    refine ⟨symSingleton v, ⟨v, hs v hv, rfl⟩, β, fun u hu ↦ hs u ?_, Sym.ext ?_⟩
    · exact Multiset.mem_of_le (Multiset.erase_le v (s : Multiset V)) hu
    · rw [coe_symConcat, coe_symSingleton, Sym.coe_mk, Multiset.singleton_add]
      exact Multiset.cons_erase hv'

private lemma symMul_symConcat_singleton {k₁ k₂ k : ℕ} (h1 : 1 + k₁ = k - k₂)
    (h2 : (k - k₂) + k₂ = k) (h3 : k₁ + k₂ = k - 1) (h4 : 1 + (k - 1) = k)
    (v : V) (τ : Sym V k₁) (A : Set (Sym V k₂)) :
    symMul h2 {symConcat h1 (symSingleton v) τ} A =
      symMul h4 (symOne {v}) (symMul h3 {τ} A) := by
  ext e; simp only [mem_symMul, mem_singleton_iff, mem_symOne]
  constructor
  · rintro ⟨_, hα, γ, hγ, heq⟩; subst hα; subst heq
    exact ⟨symSingleton v, ⟨v, rfl, rfl⟩, symConcat h3 τ γ,
      ⟨τ, rfl, γ, hγ, rfl⟩, (symConcat_assoc h1 h2 h3 h4 (symSingleton v) τ γ).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨τ', hτ', γ, hγ, rfl⟩, heq⟩
    have hu' : u = v := hu; have hτ'' : τ' = τ := hτ'; subst hu'; subst hτ''
    exact ⟨symConcat h1 (symSingleton u) τ', rfl, γ, hγ,
      heq ▸ symConcat_assoc h1 h2 h3 h4 (symSingleton u) τ' γ⟩

private lemma symMul_singleton_disjoint {k : ℕ} (hk : 1 ≤ k) (v : V)
    {A B : Set (Sym V (k - 1))} (hAB : Disjoint A B) :
    Disjoint (symMul (Nat.add_sub_cancel' hk) (symOne {v}) A)
      (symMul (Nat.add_sub_cancel' hk) (symOne {v}) B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨u₁, hu₁, rfl⟩, β₁, hβ₁, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, β₂, hβ₂, heq⟩
  have h1 : u₁ = v := hu₁
  have h2 : u₂ = v := hu₂
  rw [h1, h2] at heq
  have hβ : β₁ = β₂ := (symConcat_inj_right (Nat.add_sub_cancel' hk) (symSingleton v)).mp
    heq.symm
  exact hAB.notMem_of_mem_left hβ₁ (hβ ▸ hβ₂)

private lemma symMul_symOne_split {k : ℕ} (hk : 2 ≤ k) {X B : Set V} {v : V} (hvX : v ∈ X) :
    symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne B) (symOn X (k - 1)) =
      symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne B)
          (symOn (X \ {v}) (k - 1)) ∪
        symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v})
          (symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k - 1))
            (symOne B) (symOn X (k - 1 - 1))) := by
  classical
  ext s; simp only [mem_symMul, mem_symOne, mem_union, mem_singleton_iff, mem_symOn]
  constructor
  · rintro ⟨_, ⟨b, hbB, rfl⟩, β, hβ, rfl⟩
    by_cases hvβ : v ∈ β
    · right
      have hv' : v ∈ (β : Multiset V) := Sym.mem_coe.mpr hvβ
      have hcard : Multiset.card ((β : Multiset V).erase v) = k - 1 - 1 := by
        rw [Multiset.card_erase_of_mem hv', Sym.card_coe, Nat.pred_eq_sub_one]
      let δ : Sym V (k - 1 - 1) := ⟨(β : Multiset V).erase v, hcard⟩
      have hβ_eq : β = symConcat (Nat.add_sub_cancel' (by omega : 1 ≤ k - 1))
          (symSingleton v) δ := Sym.ext <| by
        rw [coe_symConcat, coe_symSingleton, Sym.coe_mk, Multiset.singleton_add]
        exact (Multiset.cons_erase hv').symm
      refine ⟨symSingleton v, ⟨v, rfl, rfl⟩,
        symConcat (Nat.add_sub_cancel' (by omega : 1 ≤ k - 1)) (symSingleton b) δ,
        ⟨symSingleton b, ⟨b, hbB, rfl⟩, δ, fun u hu ↦ hβ u ?_, rfl⟩, Sym.ext ?_⟩
      · exact Multiset.mem_of_le (Multiset.erase_le v (β : Multiset V)) hu
      · rw [coe_symConcat, coe_symConcat, coe_symSingleton, hβ_eq,
          coe_symConcat, coe_symSingleton]
        exact add_left_comm ({v} : Multiset V) {b} (δ : Multiset V)
    · exact Or.inl ⟨symSingleton b, ⟨b, hbB, rfl⟩, β,
        fun u hu ↦ ⟨hβ u hu, fun h ↦ hvβ (h ▸ hu)⟩, rfl⟩
  · rintro (⟨_, ⟨b, hbB, rfl⟩, β, hβ, rfl⟩ |
        ⟨_, ⟨u, hu, rfl⟩, _, ⟨_, ⟨b, hbB, rfl⟩, δ, hδ, rfl⟩, rfl⟩)
    · exact ⟨symSingleton b, ⟨b, hbB, rfl⟩, β, fun u hu ↦ (hβ u hu).1, rfl⟩
    · obtain rfl : u = v := hu
      refine ⟨symSingleton b, ⟨b, hbB, rfl⟩,
        symConcat (Nat.add_sub_cancel' (by omega : 1 ≤ k - 1)) (symSingleton u) δ,
        fun w hw ↦ ?_, Sym.ext ?_⟩
      · exact (mem_symConcat.mp hw).elim (fun h ↦ (mem_symSingleton.mp h) ▸ hvX) (hδ w)
      · simp only [coe_symConcat, coe_symSingleton]
        exact add_left_comm ({b} : Multiset V) {u} _

end SymHelpers

section CanonicalSubsets

variable {V : Type*} {M : Matroid V}

/-- Recursive predicate defining a canonical subset `S ⊆ Sym_k(X)` with respect to `M`
(Section 5.1 of *Symmetric Powers of Matroids*). -/
inductive IsCanonicalSubset {V : Type*} (M : Matroid V) :
    (k : ℕ) → Set V → Set (Sym V k) → Prop
  | base_one {X B : Set V} (hB : (M ↾ X).IsBase B) :
      IsCanonicalSubset M 1 X (symOne B)
  | indep {k : ℕ} (hk : 1 ≤ k) {X : Set V} (hX : M.Indep X) :
      IsCanonicalSubset M k X (symOn X k)
  | step {k : ℕ} (hk : 2 ≤ k) {X : Set V} (hX : M.Dep X) (v : V) (hv : v ∈ X)
      (hcol : ¬ (M ↾ X).IsColoop v) {S : Set (Sym V k)} (hSX : S ⊆ symOn X k)
      (hleft : IsCanonicalSubset M k (X \ {v}) (S ∩ symOn (X \ {v}) k))
      (hright : IsCanonicalSubset M (k - 1) X
        (symLink (by omega : 1 ≤ k) (symSingleton v) S)) :
      IsCanonicalSubset M k X S

/-- Every canonical subset has positive word degree `1 ≤ k`. -/
lemma IsCanonicalSubset.pos_k {k : ℕ} {X : Set V} {S : Set (Sym V k)}
    (hS : IsCanonicalSubset M k X S) : 1 ≤ k := by
  cases hS with
  | base_one _ => exact le_rfl
  | indep hk _ => exact hk
  | step hk _ _ _ _ _ _ _ => omega

/-- Every canonical subset of `Sym_k(X)` is contained in `symOn X k`. -/
lemma IsCanonicalSubset.subset_symOn {k : ℕ} {X : Set V} {S : Set (Sym V k)}
    (hS : IsCanonicalSubset M k X S) : S ⊆ symOn X k := by
  cases hS with
  | base_one hB =>
    rw [symOn_one_eq]; rintro _ ⟨v, hvB, rfl⟩; exact ⟨v, hB.subset_ground hvB, rfl⟩
  | indep _ _ => exact Subset.rfl
  | step _ _ _ _ _ hSX _ _ => exact hSX

/-- Gluing lemma for canonical subsets: if `v ∈ X` is not a coloop of `M ↾ X`, `S'` is canonical
in `Sym_k(X \ {v})`, and `S''` is canonical in `Sym_{k-1}(X)`, then `S' ∪ v ⋅ S''` is canonical
in `Sym_k(X)`. -/
lemma IsCanonicalSubset.step_union {k : ℕ} (hk : 2 ≤ k) {X : Set V} (hX : M.Dep X)
    {v : V} (hv : v ∈ X) (hcol : ¬ (M ↾ X).IsColoop v)
    {S' : Set (Sym V k)} {S'' : Set (Sym V (k - 1))}
    (hS' : IsCanonicalSubset M k (X \ {v}) S')
    (hS'' : IsCanonicalSubset M (k - 1) X S'') :
    IsCanonicalSubset M k X
      (S' ∪ symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v}) S'') := by
  have hS'_sub : S' ⊆ symOn (X \ {v}) k := hS'.subset_symOn
  have hSX : S' ∪ symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v}) S'' ⊆
      symOn X k := by
    rw [symOn_split_sdiff_singleton (by omega : 1 ≤ k) v hv]
    exact union_subset_union hS'_sub (symMul_mono Subset.rfl hS''.subset_symOn)
  refine IsCanonicalSubset.step hk hX v hv hcol hSX ?_ ?_
  · rwa [symMul_singleton_inter_symOn_diff (by omega : 1 ≤ k) v hS'_sub]
  · rwa [symLink_singleton_union (by omega : 1 ≤ k) v hS'_sub]

/-- Every finite subset `X ⊆ M.E` and degree `1 ≤ k` admits a canonical subset of `Sym_k(X)`. -/
theorem IsCanonicalSubset.exists {k : ℕ} (hk : 1 ≤ k) {X : Set V}
    (hX : X.Finite) (hXE : X ⊆ M.E) :
    ∃ S : Set (Sym V k), IsCanonicalSubset M k X S := by
  suffices h : ∀ n k, 1 ≤ k → ∀ X : Set V, X.Finite → X ⊆ M.E → X.ncard + k = n →
      ∃ S : Set (Sym V k), IsCanonicalSubset M k X S from h (X.ncard + k) k hk X hX hXE rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk X hX hXE hsum
    rcases eq_or_lt_of_le hk with rfl | hk2
    · obtain ⟨B, hB⟩ := (M ↾ X).exists_isBase; exact ⟨symOne B, IsCanonicalSubset.base_one hB⟩
    · by_cases hXind : M.Indep X
      · exact ⟨symOn X k, IsCanonicalSubset.indep hk hXind⟩
      · have hXdep : M.Dep X := ⟨hXind, hXE⟩
        obtain ⟨v, hv, hcol⟩ := not_isColoop_exists_of_dep hXdep
        have hpos : 0 < X.ncard := (Set.ncard_pos hX).mpr ⟨v, hv⟩
        have hdiff : (X \ {v}).ncard = X.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hv
        obtain ⟨S', hS'⟩ := ih ((X \ {v}).ncard + k) (by omega) k hk (X \ {v})
          hX.sdiff (sdiff_subset.trans hXE) rfl
        obtain ⟨S'', hS''⟩ := ih (X.ncard + (k - 1)) (by omega) (k - 1) (by omega) X hX hXE rfl
        exact ⟨_, IsCanonicalSubset.step_union hk2 hXdep hv hcol hS' hS''⟩

private lemma unif_three_five_indep {B : Set (Fin 5)} (hB : B.ncard ≤ 3) :
    (unif 3 5).Indep B := by
  rw [unif_indep_iff, ← (Set.toFinite B).cast_ncard_eq]
  exact Nat.cast_le.mpr hB

private lemma unif_three_five_isBase {X B : Set (Fin 5)} (hBX : B ⊆ X) (hB3 : B.ncard = 3) :
    ((unif 3 5) ↾ X).IsBase B := by
  rw [isBase_iff_maximal_indep, maximal_subset_iff]
  simp only [restrict_indep_iff]
  refine ⟨⟨unif_three_five_indep hB3.le, hBX⟩, fun I ⟨hI, _⟩ hsub ↦ ?_⟩
  rw [unif_indep_iff] at hI
  have hle : I.ncard ≤ 3 := Nat.cast_le.mp ((Set.toFinite I).cast_ncard_eq.symm ▸ hI)
  exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)

/-- Concrete Section 5.1 example: for `M = unif 3 5`, `X = {0, 1, 2, 3}`, and `k = 3`,
`symOn {0, 1, 2} 3 ∪ (3 ⋅ {00, 01, 02, 03, 12, 13, 22, 23, 33})` is a canonical subset of
`Sym_3(X)` with pivot vertex `3` (and secondary pivot vertex `1`). -/
theorem isCanonicalSubset_unif_three_five_example :
    let X : Set (Fin 5) := {0, 1, 2, 3}
    let L : Set (Sym (Fin 5) 2) :=
      { symPair 0 0, symPair 0 1, symPair 0 2, symPair 0 3,
        symPair 1 2, symPair 1 3, symPair 2 2, symPair 2 3,
        symPair 3 3 }
    IsCanonicalSubset (unif 3 5) 3 X
      (symOn {0, 1, 2} 3 ∪ symMul (by decide : 1 + 2 = 3) (symOne {3}) L) := by
  intro X L
  have hXind_not : ¬ (unif 3 5).Indep X := by
    rw [unif_indep_iff, ← (Set.toFinite X).cast_ncard_eq]
    have hXcard : X.ncard = 4 := by simp [X, ncard_insert_of_notMem]
    rw [hXcard, Nat.cast_le]; omega
  have hXdep : (unif 3 5).Dep X := ⟨hXind_not, subset_univ _⟩
  have hB012 : ((unif 3 5) ↾ X).IsBase ({0, 1, 2} : Set (Fin 5)) :=
    unif_three_five_isBase (fun _ h ↦ by rcases h with rfl | rfl | rfl <;> decide)
      (by simp [ncard_insert_of_notMem])
  have hcol3 : ¬ ((unif 3 5) ↾ X).IsColoop (3 : Fin 5) := fun hcol ↦
    absurd (hcol.mem_of_isBase hB012) (by decide)
  have hXdiff3 : X \ {3} = ({0, 1, 2} : Set (Fin 5)) := by ext x; fin_cases x <;> decide
  have hind012 : (unif 3 5).Indep ({0, 1, 2} : Set (Fin 5)) :=
    unif_three_five_indep (by simp [ncard_insert_of_notMem])
  have hB023 : ((unif 3 5) ↾ X).IsBase ({0, 2, 3} : Set (Fin 5)) :=
    unif_three_five_isBase (fun _ h ↦ by rcases h with rfl | rfl | rfl <;> decide)
      (by simp [ncard_insert_of_notMem])
  have hcol1 : ¬ ((unif 3 5) ↾ X).IsColoop (1 : Fin 5) := fun hcol ↦
    absurd (hcol.mem_of_isBase hB023) (by decide)
  have hXdiff1 : X \ {1} = ({0, 2, 3} : Set (Fin 5)) := by ext x; fin_cases x <;> decide
  have hind023 : (unif 3 5).Indep ({0, 2, 3} : Set (Fin 5)) :=
    unif_three_five_indep (by simp [ncard_insert_of_notMem])
  have hL_eq : L = symOn (X \ {1}) 2 ∪
      symMul (by decide : 1 + 1 = 2) (symOne {1}) (symOne {0, 2, 3}) := by
    ext e
    obtain ⟨u, r, rfl⟩ := Sym.exists_eq_cons_of_succ e
    obtain ⟨w, z, rfl⟩ := Sym.exists_eq_cons_of_succ r
    rw [Sym.eq_nil_of_card_zero z]
    simp only [L, mem_symOn, mem_symMul, mem_symOne, mem_singleton_iff,
      mem_union, mem_insert_iff]
    fin_cases u <;> fin_cases w <;> decide
  have hright3 : IsCanonicalSubset (unif 3 5) 2 X L := by
    rw [hL_eq]
    exact IsCanonicalSubset.step_union (by decide) hXdep (by decide : (1 : Fin 5) ∈ X) hcol1
      (IsCanonicalSubset.indep (by decide) (hXdiff1 ▸ hind023)) (IsCanonicalSubset.base_one hB023)
  rw [← hXdiff3]
  exact IsCanonicalSubset.step_union (by decide) hXdep (by decide : (3 : Fin 5) ∈ X) hcol3
    (IsCanonicalSubset.indep (by decide) (hXdiff3 ▸ hind012)) hright3

/-- Every canonical subset of `Sym_k(X)` has cardinality
`\binom{|X|+k-1}{k} - \binom{|X|-r_M(X)+k-1}{k}`. -/
theorem IsCanonicalSubset.ncard_eq {k : ℕ} {X : Set V} (hX : X.Finite)
    {S : Set (Sym V k)} (hS : IsCanonicalSubset M k X S) :
    S.ncard = binomDiff X.ncard k (M.rk X) := by
  induction hS with
  | @base_one X B hB =>
    have hB_nc : B.ncard = M.rk X := by
      rw [hB.ncard_eq_rank, ← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl]
    have hS_nc : (symOne B).ncard = B.ncard := by
      rw [← symOn_one_eq, ncard_symOn, add_tsub_cancel_right, Nat.choose_one_right]
    rw [hS_nc, hB_nc, binomDiff_one_mid (rk_le_ncard hX)]
  | @indep k hk X hX_ind =>
    rw [ncard_symOn, hX_ind.rk_eq_ncard, binomDiff_self _ hk]
  | @step k hk X hX_dep v hv hcol S hSX hleft hright ih_left ih_right =>
    have hk1 : 1 ≤ k := by omega
    have hleft_nc := ih_left hX.sdiff
    have hright_nc := ih_right hX
    have hdisj : Disjoint (S ∩ symOn (X \ {v}) k)
        (symMul (Nat.add_sub_cancel' hk1) (symOne {v})
          (symLink hk1 (symSingleton v) S)) :=
      (symMul_singleton_disjoint_symOn hk1 v _ (X \ {v}) (fun h ↦ h.2 rfl)).mono_left
        inter_subset_right
    have hsym_fin : (symOn X k).Finite := by
      rw [← Set.finite_coe_iff]
      have : Finite X := hX.to_subtype
      exact Finite.of_equiv (Sym X k) (symOnEquiv X k)
    have hfin1 : (S ∩ symOn (X \ {v}) k).Finite := hsym_fin.subset (inter_subset_left.trans hSX)
    have hfin2 : (symMul (Nat.add_sub_cancel' hk1) (symOne {v})
        (symLink hk1 (symSingleton v) S)).Finite := by
      refine hsym_fin.subset ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, β, hβ, rfl⟩
      have hu' : u = v := hu; subst hu'
      exact hSX hβ
    have hnc : S.ncard = (S ∩ symOn (X \ {v}) k).ncard +
        (symLink hk1 (symSingleton v) S).ncard := by
      conv_lhs => rw [← subset_symOn_split hk1 v hSX]
      rw [Set.ncard_union_eq hdisj hfin1 hfin2, symMul_singleton_ncard hk1 v]
    have hdiff_nc : (X \ {v}).ncard = X.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hv
    have hrk_eq : M.rk (X \ {v}) = M.rk X := restrict_isColoop_sdiff_rk hcol
    have hn1 : 1 ≤ X.ncard := (Set.ncard_pos hX).mpr ⟨v, hv⟩
    have hr_le : M.rk X ≤ X.ncard - 1 := by
      rw [← hrk_eq, ← hdiff_nc]; exact rk_le_ncard hX.sdiff
    rw [hnc, hleft_nc, hright_nc, hdiff_nc, hrk_eq]
    exact binomDiff_pascal hn1 hk hr_le

/-- **Weak Canonical Base Property (WCBP)**: for every `X ⊆ V`, every canonical subset of
`Sym_k(X)` is a base of `N ↾ Sym_k(X)`. -/
def WCBP {V : Type*} {k : ℕ} (N : Matroid (Sym V k)) (M : Matroid V) : Prop :=
  ∀ X : Set V, ∀ S : Set (Sym V k), IsCanonicalSubset M k X S → (N ↾ symOn X k).IsBase S

/-- Unfolding characterization of `WCBP`. -/
lemma wcbp_def {V : Type*} {k : ℕ} (N : Matroid (Sym V k)) (M : Matroid V) :
    WCBP N M ↔ ∀ X : Set V, ∀ S : Set (Sym V k),
      IsCanonicalSubset M k X S → (N ↾ symOn X k).IsBase S := Iff.rfl

/-- For any base `B` of `M ↾ X` (`X` finite, `X ⊆ M.E`, `1 ≤ k`), the product `B ⋅ Sym_{k-1}(X)`
is a canonical subset of `Sym_k(X)` (`\label{lem:lex_min}`, canonicality part). -/
theorem isCanonicalSubset_mul_base {k : ℕ} (hk : 1 ≤ k) {X B : Set V}
    (hX : X.Finite) (hXE : X ⊆ M.E) (hB : (M ↾ X).IsBase B) :
    IsCanonicalSubset M k X
      (symMul (Nat.add_sub_cancel' hk) (symOne B) (symOn X (k - 1))) := by
  suffices h : ∀ n k, (hk : 1 ≤ k) → ∀ X B : Set V,
      X.Finite → X ⊆ M.E → (M ↾ X).IsBase B → k + X.ncard = n →
      IsCanonicalSubset M k X
        (symMul (Nat.add_sub_cancel' hk) (symOne B) (symOn X (k - 1))) from
    h (k + X.ncard) k hk X B hX hXE hB rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk X B hX hXE hB hsum
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hzero : symMul (Nat.add_sub_cancel' hk) (symOne B) (symOn X (1 - 1)) =
          symOne B := by
        simpa [show 1 - 1 = 0 by rfl] using symMul_one_symOn_zero (A := symOne B)
      rw [hzero]; exact IsCanonicalSubset.base_one hB
    · by_cases hBX : B = X
      · subst hBX
        rw [symMul_symOne_symOn_eq_symOn hk B]
        exact IsCanonicalSubset.indep hk (restrict_indep_iff.mp hB.indep).1
      · have hBsub : B ⊆ X := hB.subset_ground
        obtain ⟨v, hvX, hvB⟩ := Set.not_subset.mp fun hsub ↦ hBX (Subset.antisymm hBsub hsub)
        have hXdep : M.Dep X := ⟨fun hXind ↦
          hvB (hB.eq_of_subset_indep (restrict_indep_iff.mpr ⟨hXind, Subset.rfl⟩) hBsub ▸ hvX), hXE⟩
        have hcol : ¬ (M ↾ X).IsColoop v := fun h ↦ hvB (h.mem_of_isBase hB)
        have hB_diff : (M ↾ (X \ {v})).IsBase B := by
          rw [isBase_iff_maximal_indep, maximal_subset_iff]; simp only [restrict_indep_iff]
          refine ⟨⟨(restrict_indep_iff.mp hB.indep).1, fun b hb ↦ ⟨hBsub hb, fun h ↦ hvB (h ▸ hb)⟩⟩,
            fun I ⟨hI, hIX⟩ hBI ↦ hB.eq_of_subset_indep
              (restrict_indep_iff.mpr ⟨hI, hIX.trans sdiff_subset⟩) hBI⟩
        have hpos : 0 < X.ncard := (Set.ncard_pos hX).mpr ⟨v, hvX⟩
        have hdiff_card : (X \ {v}).ncard = X.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hvX
        have hleft := ih (k + (X \ {v}).ncard) (by omega) k hk (X \ {v}) B hX.sdiff
          (sdiff_subset.trans hXE) hB_diff rfl
        have hright := ih ((k - 1) + X.ncard) (by omega) (k - 1) (by omega) X B hX hXE hB rfl
        rw [symMul_symOne_split hk2 hvX]
        exact IsCanonicalSubset.step_union hk2 hXdep hvX hcol hleft hright

/-- Under a `B`-first linear order on a finite ground type `V`, `B ⋅ Sym_{k-1}(X)` is the
lexicographically smallest canonical subset of `Sym_k(X)`. -/
theorem symSetLexLt_mul_base_of_isCanonicalSubset [Finite V] [LinearOrder V]
    {k : ℕ} (hk : 1 ≤ k) {X B : Set V} (hB_first : IsFirstSubset B)
    (hB : (M ↾ X).IsBase B) (hXE : X ⊆ M.E)
    {S' : Set (Sym V k)} (hS' : IsCanonicalSubset M k X S')
    (hne : S' ≠ symMul (Nat.add_sub_cancel' hk) (symOne B) (symOn X (k - 1))) :
    symSetLexLt
      (symMul (Nat.add_sub_cancel' hk) (symOne B) (symOn X (k - 1)))
      S' (Set.toFinite _) (Set.toFinite _) := by
  classical
  let S := symMul (Nat.add_sub_cancel' hk) (symOne B) (symOn X (k - 1))
  have hS : IsCanonicalSubset M k X S := isCanonicalSubset_mul_base hk (Set.toFinite X) hXE hB
  have hcard : S.ncard = S'.ncard := by
    rw [hS.ncard_eq (Set.toFinite X), hS'.ncard_eq (Set.toFinite X)]
  refine symSetLexLt_of_ncard_eq_of_forall_lt (Set.toFinite S) (Set.toFinite S') hcard
    hne.symm fun e he f hf ↦ ?_
  have he_B : ∃ b ∈ e, b ∈ B := by
    obtain ⟨_, ⟨b, hbB, rfl⟩, _, -, rfl⟩ := he.1
    exact ⟨b, mem_symConcat.mpr (Or.inl (by simp)), hbB⟩
  have hf_notB : ∀ y ∈ f, y ∉ B := by
    intro y hyf hyB; apply hf.2
    have hfX : f ∈ symOn X k := hS'.subset_symOn hf.1
    have hy' : y ∈ (f : Multiset V) := Sym.mem_coe.mpr hyf
    have hcard_f : Multiset.card ((f : Multiset V).erase y) = k - 1 := by
      rw [Multiset.card_erase_of_mem hy', Sym.card_coe, Nat.pred_eq_sub_one]
    let γ : Sym V (k - 1) := ⟨(f : Multiset V).erase y, hcard_f⟩
    refine ⟨symSingleton y, ⟨y, hyB, rfl⟩, γ,
      fun u hu ↦ hfX u (Multiset.mem_of_le (Multiset.erase_le y _) hu), Sym.ext ?_⟩
    rw [coe_symConcat, coe_symSingleton, Sym.coe_mk, Multiset.singleton_add]
    exact Multiset.cons_erase hy'
  exact symLexLt_of_isFirstSubset hk hB_first he_B hf_notB

end CanonicalSubsets

section ConstructionTrees

variable {V : Type*} {M : Matroid V}

/-- A rooted binary construction tree encoding the recursive construction of a canonical subset
of `Sym_k(X)` with respect to `M` (Section 5.2 of *Symmetric Powers of Matroids*). -/
inductive ConstructionTree {V : Type*} (M : Matroid V) : (k : ℕ) → Set V → Type _
  | leafOne {X B : Set V} (hB : (M ↾ X).IsBase B) : ConstructionTree M 1 X
  | leafIndep {k : ℕ} (hk : 1 ≤ k) {X : Set V} (hX : M.Indep X) : ConstructionTree M k X
  | node {k : ℕ} (hk : 2 ≤ k) {X : Set V} (hX : M.Dep X) (v : V) (hv : v ∈ X)
      (hcol : ¬ (M ↾ X).IsColoop v)
      (left : ConstructionTree M k (X \ {v}))
      (right : ConstructionTree M (k - 1) X) : ConstructionTree M k X

namespace ConstructionTree

/-- The canonical subset `S ⊆ Sym_k(X)` encoded by a construction tree `T`. -/
def toSet : ∀ {k : ℕ} {X : Set V}, ConstructionTree M k X → Set (Sym V k)
  | _, _, .leafOne (B := B) _ => symOne B
  | k, X, .leafIndep _ _ => symOn X k
  | k, _, .node hk _ v _ _ left right =>
      left.toSet ∪
        symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v}) right.toSet

lemma toSet_leafOne {X B : Set V} (hB : (M ↾ X).IsBase B) :
    (ConstructionTree.leafOne hB).toSet = symOne B := rfl

lemma toSet_leafIndep {k : ℕ} (hk : 1 ≤ k) {X : Set V} (hX : M.Indep X) :
    (ConstructionTree.leafIndep hk hX).toSet = symOn X k := rfl

lemma toSet_node {k : ℕ} (hk : 2 ≤ k) {X : Set V} (hX : M.Dep X) (v : V) (hv : v ∈ X)
    (hcol : ¬ (M ↾ X).IsColoop v) (left : ConstructionTree M k (X \ {v}))
    (right : ConstructionTree M (k - 1) X) :
    (ConstructionTree.node hk hX v hv hcol left right).toSet =
      left.toSet ∪
        symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v}) right.toSet := rfl

/-- Every construction tree encodes a canonical subset. -/
lemma toSet_isCanonicalSubset : ∀ {k : ℕ} {X : Set V} (T : ConstructionTree M k X),
    IsCanonicalSubset M k X T.toSet
  | _, _, .leafOne hB => IsCanonicalSubset.base_one hB
  | _, _, .leafIndep hk hX => IsCanonicalSubset.indep hk hX
  | _, _, .node hk hX _ hv hcol left right =>
      IsCanonicalSubset.step_union hk hX hv hcol left.toSet_isCanonicalSubset
        right.toSet_isCanonicalSubset

end ConstructionTree

/-- Every canonical subset of `Sym_k(X)` is encoded by at least one construction tree. -/
lemma IsCanonicalSubset.exists_constructionTree
    {k : ℕ} {X : Set V} {S : Set (Sym V k)} (hS : IsCanonicalSubset M k X S) :
    ∃ T : ConstructionTree M k X, T.toSet = S := by
  induction hS with
  | base_one hB => exact ⟨.leafOne hB, rfl⟩
  | indep hk hX => exact ⟨.leafIndep hk hX, rfl⟩
  | @step k hk X hX v hv hcol S hSX hleft hright ih_left ih_right =>
    obtain ⟨Tl, hTl⟩ := ih_left; obtain ⟨Tr, hTr⟩ := ih_right
    refine ⟨.node hk hX v hv hcol Tl Tr, ?_⟩
    rw [ConstructionTree.toSet_node, hTl, hTr]
    exact subset_symOn_split (by omega : 1 ≤ k) v hSX

namespace ConstructionTree

/-- Leaf nodes of a construction tree `T`. -/
inductive Leaf : ∀ {k : ℕ} {X : Set V}, ConstructionTree M k X → Type _
  | leafOne {X B : Set V} (hB : (M ↾ X).IsBase B) : Leaf (.leafOne hB)
  | leafIndep {k : ℕ} (hk : 1 ≤ k) {X : Set V} (hX : M.Indep X) : Leaf (.leafIndep hk hX)
  | left {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
      {hcol : ¬ (M ↾ X).IsColoop v}
      {l : ConstructionTree M k (X \ {v})} {r : ConstructionTree M (k - 1) X}
      (lf : Leaf l) : Leaf (.node hk hX v hv hcol l r)
  | right {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
      {hcol : ¬ (M ↾ X).IsColoop v}
      {l : ConstructionTree M k (X \ {v})} {r : ConstructionTree M (k - 1) X}
      (lf : Leaf r) : Leaf (.node hk hX v hv hcol l r)

/-- Binary path encoding of a leaf for the left-to-right linear order `<_T`. -/
def Leaf.toPath : ∀ {k : ℕ} {X : Set V} {T : ConstructionTree M k X}, T.Leaf → List Bool
  | _, _, .leafOne _, .leafOne _ => []
  | _, _, .leafIndep _ _, .leafIndep _ _ => []
  | _, _, .node _ _ _ _ _ _ _, .left l => false :: l.toPath
  | _, _, .node _ _ _ _ _ _ _, .right r => true :: r.toPath

/-- Binary path encoding of construction-tree leaves is injective. -/
lemma leaf_toPath_injective :
    ∀ {k : ℕ} {X : Set V} {T : ConstructionTree M k X}, Injective (Leaf.toPath (T := T))
  | _, _, .leafOne _, .leafOne _, .leafOne _, _ => rfl
  | _, _, .leafIndep _ _, .leafIndep _ _, .leafIndep _ _, _ => rfl
  | _, _, .node _ _ _ _ _ _ _, .left l₁, .left l₂, h =>
      congrArg Leaf.left (leaf_toPath_injective (List.cons.inj h).2)
  | _, _, .node _ _ _ _ _ _ _, .left _, .right _, h => by simp [Leaf.toPath] at h
  | _, _, .node _ _ _ _ _ _ _, .right _, .left _, h => by simp [Leaf.toPath] at h
  | _, _, .node _ _ _ _ _ _ _, .right r₁, .right r₂, h =>
      congrArg Leaf.right (leaf_toPath_injective (List.cons.inj h).2)

/-- Left-to-right total order `<_T` on the leaves of a construction tree `T`. -/
@[instance_reducible]
instance instLinearOrderLeaf {k : ℕ} {X : Set V} (T : ConstructionTree M k X) :
    LinearOrder T.Leaf :=
  LinearOrder.lift' Leaf.toPath leaf_toPath_injective

/-- Finiteness of the leaf set of a construction tree `T`. -/
@[instance_reducible]
instance instFintypeLeaf : ∀ {k : ℕ} {X : Set V} (T : ConstructionTree M k X), Fintype T.Leaf
  | _, _, .leafOne hB =>
      Fintype.ofEquiv Unit
        ⟨fun _ ↦ .leafOne hB, fun _ ↦ (), fun _ ↦ rfl, fun lf ↦ by cases lf; rfl⟩
  | _, _, .leafIndep hk hX =>
      Fintype.ofEquiv Unit
        ⟨fun _ ↦ .leafIndep hk hX, fun _ ↦ (), fun _ ↦ rfl, fun lf ↦ by cases lf; rfl⟩
  | _, _, .node _ _ _ _ _ l r =>
      let _ := instFintypeLeaf l
      let _ := instFintypeLeaf r
      Fintype.ofEquiv (l.Leaf ⊕ r.Leaf)
        ⟨fun s ↦ match s with | .inl a => .left a | .inr b => .right b,
         fun lf ↦ match lf with | .left a => .inl a | .right b => .inr b,
         fun s ↦ by cases s <;> rfl, fun lf ↦ by cases lf <;> rfl⟩

section LeafOrderLemmas
variable {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
  {hcol : ¬ (M ↾ X).IsColoop v}
  {l : ConstructionTree M k (X \ {v})} {r : ConstructionTree M (k - 1) X}

@[simp] lemma leaf_lt_left_left (l₁ l₂ : l.Leaf) :
    (Leaf.left l₁ : Leaf (.node hk hX v hv hcol l r)) < Leaf.left l₂ ↔ l₁ < l₂ := by
  change List.Lex (· < ·) (false :: l₁.toPath) (false :: l₂.toPath) ↔
    List.Lex (· < ·) l₁.toPath l₂.toPath
  exact ⟨fun h ↦ by cases h with | rel hlt => cases hlt | cons h => exact h, List.Lex.cons⟩

@[simp] lemma leaf_lt_left_right (l₁ : l.Leaf) (r₁ : r.Leaf) :
    (Leaf.left l₁ : Leaf (.node hk hX v hv hcol l r)) < Leaf.right r₁ := by
  change List.Lex (· < ·) (false :: l₁.toPath) (true :: r₁.toPath)
  exact List.Lex.rel (by decide)

@[simp] lemma leaf_not_le_right_left (r₁ : r.Leaf) (l₁ : l.Leaf) :
    ¬ ((Leaf.right r₁ : Leaf (.node hk hX v hv hcol l r)) ≤ Leaf.left l₁) :=
  not_le_of_gt (leaf_lt_left_right l₁ r₁)

@[simp] lemma leaf_lt_right_right (r₁ r₂ : r.Leaf) :
    (Leaf.right r₁ : Leaf (.node hk hX v hv hcol l r)) < Leaf.right r₂ ↔ r₁ < r₂ := by
  change List.Lex (· < ·) (true :: r₁.toPath) (true :: r₂.toPath) ↔
    List.Lex (· < ·) r₁.toPath r₂.toPath
  exact ⟨fun h ↦ by cases h with | rel hlt => cases hlt | cons h => exact h, List.Lex.cons⟩

@[simp] lemma leaf_le_left_left (l₁ l₂ : l.Leaf) :
    (Leaf.left l₁ : Leaf (.node hk hX v hv hcol l r)) ≤ Leaf.left l₂ ↔ l₁ ≤ l₂ := by
  rw [← not_lt, ← not_lt, leaf_lt_left_left]

@[simp] lemma leaf_le_right_right (r₁ r₂ : r.Leaf) :
    (Leaf.right r₁ : Leaf (.node hk hX v hv hcol l r)) ≤ Leaf.right r₂ ↔ r₁ ≤ r₂ := by
  rw [← not_lt, ← not_lt, leaf_lt_right_right]

end LeafOrderLemmas

/-- Leaf degree `k_λ` at leaf `λ` of `T`. -/
def leafDeg : ∀ {k : ℕ} {X : Set V} {T : ConstructionTree M k X}, T.Leaf → ℕ
  | _, _, .leafOne _, .leafOne _ => 1
  | k, _, .leafIndep _ _, .leafIndep _ _ => k
  | _, _, .node _ _ _ _ _ _ _, .left l => leafDeg l
  | _, _, .node _ _ _ _ _ _ _, .right r => leafDeg r

lemma leafDeg_leafOne {X B : Set V} (hB : (M ↾ X).IsBase B) :
    (ConstructionTree.leafOne hB).leafDeg (.leafOne hB) = 1 := rfl

lemma leafDeg_leafIndep {k : ℕ} (hk : 1 ≤ k) {X : Set V} (hX : M.Indep X) :
    (ConstructionTree.leafIndep hk hX).leafDeg (.leafIndep hk hX) = k := rfl

lemma leafDeg_left {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
    {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (lf : l.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafDeg (.left lf) = l.leafDeg lf := rfl

lemma leafDeg_right {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
    {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (lf : r.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafDeg (.right lf) = r.leafDeg lf := rfl

lemma one_le_leafDeg : ∀ {k : ℕ} {X : Set V} {T : ConstructionTree M k X} (lf : T.Leaf),
    1 ≤ leafDeg lf
  | _, _, .leafOne _, .leafOne _ => le_rfl
  | _, _, .leafIndep hk _, .leafIndep _ _ => hk
  | _, _, .node _ _ _ _ _ _ _, .left l => one_le_leafDeg l
  | _, _, .node _ _ _ _ _ _ _, .right r => one_le_leafDeg r

lemma leafDeg_le : ∀ {k : ℕ} {X : Set V} {T : ConstructionTree M k X} (lf : T.Leaf),
    leafDeg lf ≤ k
  | _, _, .leafOne _, .leafOne _ => le_rfl
  | _, _, .leafIndep _ _, .leafIndep _ _ => le_rfl
  | _, _, .node _ _ _ _ _ _ _, .left l => leafDeg_le l
  | k, _, .node _ _ _ _ _ _ _, .right r => (leafDeg_le r).trans (Nat.sub_le k 1)

/-- Prefix word `τ_λ ∈ Sym_{k - k_λ}(V)` accumulated along the path from the root to `λ`. -/
def leafTau : ∀ {k : ℕ} {X : Set V} {T : ConstructionTree M k X} (lf : T.Leaf),
    Sym V (k - leafDeg lf)
  | _, _, .leafOne _, .leafOne _ => Sym.nil
  | k, _, .leafIndep _ _, .leafIndep _ _ => Sym.cast (Nat.sub_self k).symm Sym.nil
  | _, _, .node _ _ _ _ _ _ _, .left l => leafTau l
  | k, _, .node _ _ v _ _ _ _, .right r =>
      have hle : leafDeg r ≤ k - 1 := leafDeg_le r
      symConcat (by omega : 1 + ((k - 1) - leafDeg r) = k - leafDeg r)
        (symSingleton v) (leafTau r)

lemma leafTau_leafOne {X B : Set V} (hB : (M ↾ X).IsBase B) :
    (ConstructionTree.leafOne hB).leafTau (.leafOne hB) = Sym.nil := rfl

lemma leafTau_leafIndep {k : ℕ} (hk : 1 ≤ k) {X : Set V} (hX : M.Indep X) :
    (ConstructionTree.leafIndep hk hX).leafTau (.leafIndep hk hX) =
      Sym.cast (Nat.sub_self k).symm Sym.nil := rfl

lemma leafTau_left {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
    {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (lf : l.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafTau (.left lf) = l.leafTau lf := rfl

lemma leafTau_right {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
    {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (lf : r.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafTau (.right lf) =
      symConcat
        (by have := r.leafDeg_le lf; omega : 1 + ((k - 1) - r.leafDeg lf) = k - r.leafDeg lf)
        (symSingleton v) (r.leafTau lf) := rfl

lemma coe_leafTau_right {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
    {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (lf : r.Leaf) :
    (((ConstructionTree.node hk hX v hv hcol l r).leafTau (.right lf) : Sym V _) : Multiset V) =
      {v} + (r.leafTau lf : Multiset V) := rfl

/-- Vertex domain `X_λ ⊆ V` at leaf `λ`. -/
def leafDomain : ∀ {k : ℕ} {X : Set V} {T : ConstructionTree M k X}, T.Leaf → Set V
  | _, X, .leafOne _, .leafOne _ => X
  | _, X, .leafIndep _ _, .leafIndep _ _ => X
  | _, _, .node _ _ _ _ _ _ _, .left l => leafDomain l
  | _, _, .node _ _ _ _ _ _ _, .right r => leafDomain r

lemma leafDomain_leafOne {X B : Set V} (hB : (M ↾ X).IsBase B) :
    (ConstructionTree.leafOne hB).leafDomain (.leafOne hB) = X := rfl

lemma leafDomain_leafIndep {k : ℕ} (hk : 1 ≤ k) {X : Set V} (hX : M.Indep X) :
    (ConstructionTree.leafIndep hk hX).leafDomain (.leafIndep hk hX) = X := rfl

lemma leafDomain_left {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
    {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (lf : l.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafDomain (.left lf) = l.leafDomain lf := rfl

lemma leafDomain_right {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
    {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (lf : r.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafDomain (.right lf) = r.leafDomain lf := rfl

lemma leafDomain_subset : ∀ {k : ℕ} {X : Set V} {T : ConstructionTree M k X} (lf : T.Leaf),
    T.leafDomain lf ⊆ X
  | _, _, .leafOne _, .leafOne _ => Subset.rfl
  | _, _, .leafIndep _ _, .leafIndep _ _ => Subset.rfl
  | _, _, .node _ _ _ _ _ _ _, .left l => (leafDomain_subset l).trans sdiff_subset
  | _, _, .node _ _ _ _ _ _ _, .right r => leafDomain_subset r

/-- Leaf base/symmetric set `Y_λ ⊆ Sym_{k_λ}(X_λ)` at leaf `λ`. -/
def leafBaseSet : ∀ {k : ℕ} {X : Set V} {T : ConstructionTree M k X} (lf : T.Leaf),
    Set (Sym V (leafDeg lf))
  | _, _, .leafOne (B := B) _, .leafOne _ => symOne B
  | k, X, .leafIndep _ _, .leafIndep _ _ => symOn X k
  | _, _, .node _ _ _ _ _ _ _, .left l => leafBaseSet l
  | _, _, .node _ _ _ _ _ _ _, .right r => leafBaseSet r

lemma leafBaseSet_leafOne {X B : Set V} (hB : (M ↾ X).IsBase B) :
    (ConstructionTree.leafOne hB).leafBaseSet (.leafOne hB) = symOne B := rfl

lemma leafBaseSet_leafIndep {k : ℕ} (hk : 1 ≤ k) {X : Set V} (hX : M.Indep X) :
    (ConstructionTree.leafIndep hk hX).leafBaseSet (.leafIndep hk hX) = symOn X k := rfl

lemma leafBaseSet_left {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
    {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (lf : l.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafBaseSet (.left lf) = l.leafBaseSet lf := rfl

lemma leafBaseSet_right {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V} {hv : v ∈ X}
    {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (lf : r.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafBaseSet (.right lf) = r.leafBaseSet lf := rfl

lemma leafBaseSet_subset : ∀ {k : ℕ} {X : Set V} {T : ConstructionTree M k X} (lf : T.Leaf),
    T.leafBaseSet lf ⊆ symOn (T.leafDomain lf) (T.leafDeg lf)
  | _, _, .leafOne hB, .leafOne _ => by
    change symOne _ ⊆ symOn _ 1; rw [symOn_one_eq]
    exact Set.image_mono hB.subset_ground
  | _, _, .leafIndep _ _, .leafIndep _ _ => Subset.rfl
  | _, _, .node _ _ _ _ _ _ _, .left l => leafBaseSet_subset l
  | _, _, .node _ _ _ _ _ _ _, .right r => leafBaseSet_subset r

/-- Leaf support `E_λ = τ_λ ⋅ Sym_{k_λ}(X_λ) ⊆ Sym_k(X)`. -/
def leafSupport {k : ℕ} {X : Set V} (T : ConstructionTree M k X) (lf : T.Leaf) : Set (Sym V k) :=
  symMul (Nat.sub_add_cancel (T.leafDeg_le lf)) {T.leafTau lf}
    (symOn (T.leafDomain lf) (T.leafDeg lf))

lemma leafSupport_def {k : ℕ} {X : Set V} (T : ConstructionTree M k X) (lf : T.Leaf) :
    T.leafSupport lf =
      symMul (Nat.sub_add_cancel (T.leafDeg_le lf)) {T.leafTau lf}
        (symOn (T.leafDomain lf) (T.leafDeg lf)) := rfl

/-- Leaf words `S_λ = τ_λ ⋅ Y_λ ⊆ Sym_k(X)`. -/
def leafWords {k : ℕ} {X : Set V} (T : ConstructionTree M k X) (lf : T.Leaf) : Set (Sym V k) :=
  symMul (Nat.sub_add_cancel (T.leafDeg_le lf)) {T.leafTau lf} (T.leafBaseSet lf)

lemma leafWords_def {k : ℕ} {X : Set V} (T : ConstructionTree M k X) (lf : T.Leaf) :
    T.leafWords lf =
      symMul (Nat.sub_add_cancel (T.leafDeg_le lf)) {T.leafTau lf} (T.leafBaseSet lf) := rfl

lemma leafWords_subset_leafSupport {k : ℕ} {X : Set V} (T : ConstructionTree M k X) (lf : T.Leaf) :
    T.leafWords lf ⊆ T.leafSupport lf :=
  symMul_mono Subset.rfl (T.leafBaseSet_subset lf)

private lemma leafSupport_leafIndep {k : ℕ} (hk : 1 ≤ k) {X : Set V} (hX : M.Indep X) :
    (ConstructionTree.leafIndep hk hX).leafSupport (.leafIndep hk hX) = symOn X k := by
  change symMul (Nat.sub_add_cancel (le_refl k))
    {Sym.cast (Nat.sub_self k).symm Sym.nil} (symOn X k) = symOn X k
  ext e; simp only [mem_symMul, mem_singleton_iff]
  constructor
  · rintro ⟨_, hα, β, hβ, heq⟩; obtain rfl := hα
    have h1 : symConcat (Nat.sub_add_cancel (le_refl k))
        (Sym.cast (Nat.sub_self k).symm (Sym.nil : Sym V 0)) β = β :=
      Sym.ext (by simp [coe_symConcat])
    rw [h1] at heq; exact heq ▸ hβ
  · exact fun he ↦ ⟨_, rfl, e, he, Sym.ext (by simp [coe_symConcat])⟩

lemma leafSupport_left {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X}
    {v : V} {hv : v ∈ X} {hcol : ¬ (M ↾ X).IsColoop v}
    {l : ConstructionTree M k (X \ {v})} {r : ConstructionTree M (k - 1) X} (l' : l.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafSupport (.left l') = l.leafSupport l' := rfl

lemma leafSupport_right {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X}
    {v : V} {hv : v ∈ X} {hcol : ¬ (M ↾ X).IsColoop v}
    {l : ConstructionTree M k (X \ {v})} {r : ConstructionTree M (k - 1) X} (r' : r.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafSupport (.right r') =
      symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v})
        (r.leafSupport r') := by
  have hle := r.leafDeg_le r'
  exact symMul_symConcat_singleton (by omega) (Nat.sub_add_cancel (hle.trans (Nat.sub_le k 1)))
    (Nat.sub_add_cancel hle) (Nat.add_sub_cancel' (by omega : 1 ≤ k)) v (r.leafTau r')
    (symOn (r.leafDomain r') (r.leafDeg r'))

lemma leafWords_left {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X}
    {v : V} {hv : v ∈ X} {hcol : ¬ (M ↾ X).IsColoop v}
    {l : ConstructionTree M k (X \ {v})} {r : ConstructionTree M (k - 1) X} (l' : l.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafWords (.left l') = l.leafWords l' := rfl

lemma leafWords_right {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X}
    {v : V} {hv : v ∈ X} {hcol : ¬ (M ↾ X).IsColoop v}
    {l : ConstructionTree M k (X \ {v})} {r : ConstructionTree M (k - 1) X} (r' : r.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).leafWords (.right r') =
      symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v})
        (r.leafWords r') := by
  have hle := r.leafDeg_le r'
  exact symMul_symConcat_singleton (by omega) (Nat.sub_add_cancel (hle.trans (Nat.sub_le k 1)))
    (Nat.sub_add_cancel hle) (Nat.add_sub_cancel' (by omega : 1 ≤ k)) v (r.leafTau r')
    (r.leafBaseSet r')

/-- Prefix support `E_{≤ λ} = ⋃_{λ' ≤ λ} E_{λ'}`. -/
def prefixDomain {k : ℕ} {X : Set V} (T : ConstructionTree M k X) (lf : T.Leaf) : Set (Sym V k) :=
  ⋃ lf' ≤ lf, T.leafSupport lf'

lemma prefixDomain_def {k : ℕ} {X : Set V} (T : ConstructionTree M k X) (lf : T.Leaf) :
    T.prefixDomain lf = ⋃ lf' ≤ lf, T.leafSupport lf' := rfl

/-- Prefix canonical words `S_{≤ λ} = ⋃_{λ' ≤ λ} S_{λ'}`. -/
def prefixWords {k : ℕ} {X : Set V} (T : ConstructionTree M k X) (lf : T.Leaf) : Set (Sym V k) :=
  ⋃ lf' ≤ lf, T.leafWords lf'

lemma prefixWords_def {k : ℕ} {X : Set V} (T : ConstructionTree M k X) (lf : T.Leaf) :
    T.prefixWords lf = ⋃ lf' ≤ lf, T.leafWords lf' := rfl

lemma prefixDomain_mono {k : ℕ} {X : Set V} (T : ConstructionTree M k X) {lf₁ lf₂ : T.Leaf}
    (h : lf₁ ≤ lf₂) : T.prefixDomain lf₁ ⊆ T.prefixDomain lf₂ := by
  rintro e ⟨_, ⟨lf', rfl⟩, ⟨_, ⟨hlf', rfl⟩, he⟩⟩; exact mem_iUnion₂.mpr ⟨lf', hlf'.trans h, he⟩

lemma prefixWords_subset_prefixDomain {k : ℕ} {X : Set V} (T : ConstructionTree M k X)
    (lf : T.Leaf) : T.prefixWords lf ⊆ T.prefixDomain lf := by
  rintro e ⟨_, ⟨lf', rfl⟩, ⟨_, ⟨hlf', rfl⟩, he⟩⟩
  exact mem_iUnion₂.mpr ⟨lf', hlf', T.leafWords_subset_leafSupport lf' he⟩

/-- Rightmost leaf `λ*` of a construction tree `T`. -/
def rightmostLeaf : ∀ {k : ℕ} {X : Set V} (T : ConstructionTree M k X), T.Leaf
  | _, _, .leafOne hB => .leafOne hB
  | _, _, .leafIndep hk hX => .leafIndep hk hX
  | _, _, .node _ _ _ _ _ _ r => .right r.rightmostLeaf

lemma rightmostLeaf_leafOne {X B : Set V} (hB : (M ↾ X).IsBase B) :
    (ConstructionTree.leafOne hB).rightmostLeaf = .leafOne hB := rfl

lemma rightmostLeaf_leafIndep {k : ℕ} (hk : 1 ≤ k) {X : Set V} (hX : M.Indep X) :
    (ConstructionTree.leafIndep hk hX).rightmostLeaf = .leafIndep hk hX := rfl

lemma rightmostLeaf_node {k : ℕ} (hk : 2 ≤ k) {X : Set V} (hX : M.Dep X) (v : V) (hv : v ∈ X)
    (hcol : ¬ (M ↾ X).IsColoop v) (l : ConstructionTree M k (X \ {v}))
    (r : ConstructionTree M (k - 1) X) :
    (ConstructionTree.node hk hX v hv hcol l r).rightmostLeaf = .right r.rightmostLeaf := rfl

lemma le_rightmostLeaf : ∀ {k : ℕ} {X : Set V} (T : ConstructionTree M k X) (lf : T.Leaf),
    lf ≤ T.rightmostLeaf
  | _, _, .leafOne _, .leafOne _ => le_rfl
  | _, _, .leafIndep _ _, .leafIndep _ _ => le_rfl
  | _, _, .node _ _ _ _ _ _ _, .left l' => (leaf_lt_left_right l' _).le
  | _, _, .node _ _ _ _ _ _ r, .right r' => (leaf_le_right_right _ _).mpr (le_rightmostLeaf r r')

private lemma biUnion_leaf_node_aux {k : ℕ} (hk : 2 ≤ k) {X : Set V} {hX : M.Dep X} {v : V}
    {hv : v ∈ X} {hcol : ¬ (M ↾ X).IsColoop v}
    {l : ConstructionTree M k (X \ {v})} {r : ConstructionTree M (k - 1) X}
    (F : ∀ {k' X'} (T : ConstructionTree M k' X'), T.Leaf → Set (Sym V k'))
    (hL : ∀ l' : l.Leaf, F (.node hk hX v hv hcol l r) (.left l') = F l l')
    (hR : ∀ r' : r.Leaf, F (.node hk hX v hv hcol l r) (.right r') =
      symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v}) (F r r')) :
    (⋃ lf : (ConstructionTree.node hk hX v hv hcol l r).Leaf,
        F (.node hk hX v hv hcol l r) lf) =
      (⋃ l' : l.Leaf, F l l') ∪
        symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v})
          (⋃ r' : r.Leaf, F r r') := by
  ext e
  simp only [mem_iUnion, mem_union, mem_symMul, mem_symOne, mem_singleton_iff]
  constructor
  · rintro ⟨lf, hlf⟩
    cases lf with
    | left l' => exact Or.inl ⟨l', by rwa [← hL]⟩
    | right r' =>
      rw [hR] at hlf; obtain ⟨_, ⟨u, rfl, rfl⟩, β, hβ, rfl⟩ := hlf
      exact Or.inr ⟨symSingleton u, ⟨u, rfl, rfl⟩, β, ⟨r', hβ⟩, rfl⟩
  · rintro (⟨l', hl'⟩ | ⟨_, ⟨u, rfl, rfl⟩, β, ⟨r', hr'⟩, rfl⟩)
    · exact ⟨.left l', by rwa [hL]⟩
    · exact ⟨.right r', by rw [hR]; exact ⟨symSingleton u, ⟨u, rfl, rfl⟩, β, hr', rfl⟩⟩

/-- Leaf support partition (`\eqref{eq:leaf}`, support union): `Sym_k(X) = ⋃_{λ} E_λ`. -/
theorem biUnion_leafSupport_eq : ∀ {k : ℕ} {X : Set V} (T : ConstructionTree M k X),
    (⋃ lf : T.Leaf, T.leafSupport lf) = symOn X k
  | _, X, .leafOne hB => by
    have h1 : (ConstructionTree.leafOne hB).leafSupport (.leafOne hB) = symOn X 1 :=
      symMul_nil_left (Nat.sub_add_cancel (le_refl 1)) (symOn X 1)
    ext e; simp only [mem_iUnion]
    exact ⟨fun ⟨lf, h⟩ ↦ by cases lf; exact h1 ▸ h, fun h ↦ ⟨.leafOne hB, h1.symm ▸ h⟩⟩
  | _, _, .leafIndep hk hX => by
    ext e; simp only [mem_iUnion]
    exact ⟨fun ⟨lf, h⟩ ↦ by cases lf; rwa [leafSupport_leafIndep hk hX] at h,
      fun h ↦ ⟨.leafIndep hk hX, by rwa [leafSupport_leafIndep hk hX]⟩⟩
  | k, X, .node hk _ v hv _ l r => by
    rw [biUnion_leaf_node_aux hk (fun T lf ↦ T.leafSupport lf)
      (fun _ ↦ rfl) leafSupport_right, biUnion_leafSupport_eq l, biUnion_leafSupport_eq r,
      symOn_split_sdiff_singleton (by omega : 1 ≤ k) v hv]

/-- Leaf supports `E_λ` are pairwise disjoint (`\eqref{eq:leaf}`, support disjointness). -/
theorem pairwise_disjoint_leafSupport : ∀ {k : ℕ} {X : Set V} (T : ConstructionTree M k X),
    Pairwise fun lf₁ lf₂ ↦ Disjoint (T.leafSupport lf₁) (T.leafSupport lf₂)
  | _, _, .leafOne _ => fun a b hab ↦ by cases a; cases b; exact (hab rfl).elim
  | _, _, .leafIndep _ _ => fun a b hab ↦ by cases a; cases b; exact (hab rfl).elim
  | k, X, .node hk hX v hv hcol l r => by
    have hk1 : 1 ≤ k := by omega
    intro a b hab
    cases a with
    | left la => cases b with
      | left lb => exact pairwise_disjoint_leafSupport l (fun h ↦ hab (congrArg Leaf.left h))
      | right rb =>
        change Disjoint (l.leafSupport la) _
        rw [leafSupport_right]
        exact (symMul_singleton_disjoint_symOn hk1 v (symOn X (k - 1)) (X \ {v})
          (fun h ↦ h.2 rfl)).mono ((biUnion_leafSupport_eq l) ▸ subset_iUnion _ la)
          (symMul_mono Subset.rfl ((biUnion_leafSupport_eq r) ▸ subset_iUnion _ rb))
    | right ra => cases b with
      | left lb =>
        change Disjoint _ (l.leafSupport lb)
        rw [leafSupport_right]
        exact ((symMul_singleton_disjoint_symOn hk1 v (symOn X (k - 1)) (X \ {v})
          (fun h ↦ h.2 rfl)).mono ((biUnion_leafSupport_eq l) ▸ subset_iUnion _ lb)
          (symMul_mono Subset.rfl ((biUnion_leafSupport_eq r) ▸ subset_iUnion _ ra))).symm
      | right rb =>
        rw [leafSupport_right, leafSupport_right]
        exact symMul_singleton_disjoint hk1 v
          (pairwise_disjoint_leafSupport r (fun h ↦ hab (congrArg Leaf.right h)))

/-- Leaf word partition (`\eqref{eq:leaf}`, canonical set union): `T.toSet = ⋃_{λ} S_λ`. -/
theorem biUnion_leafWords_eq : ∀ {k : ℕ} {X : Set V} (T : ConstructionTree M k X),
    (⋃ lf : T.Leaf, T.leafWords lf) = T.toSet
  | _, _, .leafOne (B := B) hB => by
    have h1 : (ConstructionTree.leafOne hB).leafWords (.leafOne hB) = symOne B :=
      symMul_nil_left (Nat.sub_add_cancel (le_refl 1)) (symOne B)
    ext e; simp only [mem_iUnion, toSet]
    exact ⟨fun ⟨lf, h⟩ ↦ by cases lf; exact h1 ▸ h, fun h ↦ ⟨.leafOne hB, h1.symm ▸ h⟩⟩
  | _, _, .leafIndep hk hX => by
    have h1 : (ConstructionTree.leafIndep hk hX).leafWords (.leafIndep hk hX) = symOn _ _ :=
      leafSupport_leafIndep hk hX
    ext e; simp only [mem_iUnion, toSet]
    exact ⟨fun ⟨lf, h⟩ ↦ by cases lf; exact h1 ▸ h, fun h ↦ ⟨.leafIndep hk hX, h1.symm ▸ h⟩⟩
  | _, _, .node hk _ _ _ _ l r => by
    rw [biUnion_leaf_node_aux hk (fun T lf ↦ T.leafWords lf)
      (fun _ ↦ rfl) leafWords_right, biUnion_leafWords_eq l, biUnion_leafWords_eq r]; rfl

/-- Leaf words `S_λ` are pairwise disjoint (`\eqref{eq:leaf}`, word disjointness). -/
theorem pairwise_disjoint_leafWords {k : ℕ} {X : Set V} (T : ConstructionTree M k X) :
    Pairwise fun lf₁ lf₂ ↦ Disjoint (T.leafWords lf₁) (T.leafWords lf₂) :=
  fun lf₁ lf₂ hne ↦ (T.pairwise_disjoint_leafSupport hne).mono
    (T.leafWords_subset_leafSupport lf₁) (T.leafWords_subset_leafSupport lf₂)

lemma prefixDomain_rightmostLeaf {k : ℕ} {X : Set V} (T : ConstructionTree M k X) :
    T.prefixDomain T.rightmostLeaf = symOn X k := by
  rw [← biUnion_leafSupport_eq T]; ext e; simp only [prefixDomain, mem_iUnion, exists_prop]
  exact ⟨fun ⟨lf, _, he⟩ ↦ ⟨lf, he⟩, fun ⟨lf, he⟩ ↦ ⟨lf, T.le_rightmostLeaf lf, he⟩⟩

lemma prefixWords_rightmostLeaf {k : ℕ} {X : Set V} (T : ConstructionTree M k X) :
    T.prefixWords T.rightmostLeaf = T.toSet := by
  rw [← biUnion_leafWords_eq T]; ext e; simp only [prefixWords, mem_iUnion, exists_prop]
  exact ⟨fun ⟨lf, _, he⟩ ↦ ⟨lf, he⟩, fun ⟨lf, he⟩ ↦ ⟨lf, T.le_rightmostLeaf lf, he⟩⟩

/-- Key prefix-exclusion property (`\eqref{eq:leaf1.5}`): if `λ' <_T λ`, then no word in `E_{λ'}`
contains `τ_λ` as a subword. -/
theorem not_isSubword_leafTau_of_lt : ∀ {k : ℕ} {X : Set V} (T : ConstructionTree M k X)
    {lf' lf : T.Leaf}, lf' < lf → ∀ e ∈ T.leafSupport lf', ¬ IsSubword (T.leafTau lf) e
  | _, _, .leafOne _, .leafOne _, .leafOne _, hlt, _, _ => (lt_irrefl _ hlt).elim
  | _, _, .leafIndep _ _, .leafIndep _ _, .leafIndep _ _, hlt, _, _ => (lt_irrefl _ hlt).elim
  | _, _, .node hk hX v hv hcol l r, .left l₁, .left l₂, hlt, e, he =>
      not_isSubword_leafTau_of_lt l ((leaf_lt_left_left l₁ l₂).mp hlt) e he
  | k, X, .node hk hX v hv hcol l r, .left l₁, .right r₁, _, e, he => by
      intro hsub
      have hl_sub : l.leafSupport l₁ ⊆ symOn (X \ {v}) k :=
        (biUnion_leafSupport_eq l) ▸ subset_iUnion _ l₁
      have hv_not : v ∉ e := fun hve ↦ (hl_sub he v hve).2 rfl
      have hv_tau : v ∈ (ConstructionTree.node hk hX v hv hcol l r).leafTau (.right r₁) := by
        change v ∈ ((ConstructionTree.node hk hX v hv hcol l r).leafTau (.right r₁) : Multiset V)
        change v ∈ ({v} + (r.leafTau r₁ : Multiset V))
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self v))
      exact hv_not (hsub.mem hv_tau)
  | _, _, .node hk hX v hv hcol l r, .right r₁, .left l₁, hlt, _, _ =>
      (leaf_not_le_right_left r₁ l₁ hlt.le).elim
  | _, _, .node hk hX v hv hcol l r, .right r₁, .right r₂, hlt, e, he => by
      intro hsub
      rw [leafSupport_right] at he
      obtain ⟨_, ⟨u, rfl, rfl⟩, e', he', rfl⟩ := he
      have hsub' : IsSubword (r.leafTau r₂) e' := by
        rw [isSubword_def] at hsub ⊢
        change ({u} + (r.leafTau r₂ : Multiset V) ≤ _) at hsub
        rw [coe_symConcat, coe_symSingleton] at hsub
        exact le_of_add_le_add_left hsub
      exact not_isSubword_leafTau_of_lt r ((leaf_lt_right_right r₁ r₂).mp hlt) e' he' hsub'

private lemma leaf_cases : ∀ {k : ℕ} (hk : 1 ≤ k) {X : Set V} {T : ConstructionTree M k X}
    (lf : T.Leaf),
    (∃ (B : Set V) (τ : Sym V (k - 1)), M.Indep B ∧
        (τ : Multiset V) = ((T.leafTau lf : Sym V (k - T.leafDeg lf)) : Multiset V) ∧
        T.leafWords lf = symSlice hk τ B) ∨
      (M.Indep (T.leafDomain lf) ∧
        T.leafBaseSet lf = symOn (T.leafDomain lf) (T.leafDeg lf))
  | _, hk, _, .leafOne (B := B) hB, .leafOne _ => Or.inl
      ⟨B, Sym.nil, (restrict_indep_iff.mp hB.indep).1, rfl, by
        change symMul (Nat.sub_add_cancel (le_refl 1)) {Sym.nil} (symOne B) = _
        rw [symSlice_eq_symMul hk, symMul_nil_left]⟩
  | _, _, _, .leafIndep _ hX, .leafIndep _ _ => Or.inr ⟨hX, rfl⟩
  | _, hk, _, .node _ _ _ _ _ l _, .left l' => leaf_cases hk l'
  | k, hk, _, .node hk2 _ v _ _ _ r, .right r' => by
      rcases leaf_cases (by omega : 1 ≤ k - 1) r' with ⟨B, τ, hB, hτ, hw⟩ | h
      · refine Or.inl ⟨B, symConcat (by omega : 1 + (k - 1 - 1) = k - 1)
          (symSingleton v) τ, hB, ?_, ?_⟩
        · change ({v} + (τ : Multiset V)) = ({v} + ((r.leafTau r' : Sym V _) : Multiset V))
          rw [hτ]
        · rw [leafWords_right, hw, symSlice_eq_symMul hk, symSlice_eq_symMul (by omega)]
          exact (symMul_symConcat_singleton (by omega) (Nat.sub_add_cancel hk)
            (Nat.sub_add_cancel (by omega : 1 ≤ k - 1)) (Nat.add_sub_cancel' hk) v τ
            (symOne B)).symm
      · exact Or.inr h

end ConstructionTree

/-- **Canonical Base Property (CBP)**: for every `X ⊆ V`, every construction tree `T` for a
canonical subset of `Sym_k(X)`, and every leaf `λ` of `T`, `S_{≤ λ}` is a base of `N ↾ E_{≤ λ}`. -/
def CBP {V : Type*} {k : ℕ} (N : Matroid (Sym V k)) (M : Matroid V) : Prop :=
  ∀ (X : Set V) (T : ConstructionTree M k X) (lf : T.Leaf),
    (N ↾ T.prefixDomain lf).IsBase (T.prefixWords lf)

/-- Unfolding characterization of `CBP`. -/
lemma cbp_def {V : Type*} {k : ℕ} (N : Matroid (Sym V k)) (M : Matroid V) :
    CBP N M ↔ ∀ (X : Set V) (T : ConstructionTree M k X) (lf : T.Leaf),
      (N ↾ T.prefixDomain lf).IsBase (T.prefixWords lf) := Iff.rfl

/-- `CBP` implies `WCBP` (`\label{lem:weakstrongCBP}` (a)). -/
theorem CBP.wcbp {k : ℕ} {N : Matroid (Sym V k)} {M : Matroid V} (hC : CBP N M) :
    WCBP N M := by
  intro X S hS
  obtain ⟨T, hT⟩ := hS.exists_constructionTree
  have hB := hC X T T.rightmostLeaf
  rwa [T.prefixDomain_rightmostLeaf, T.prefixWords_rightmostLeaf, hT] at hB

private lemma subsingleton_leaf_of_deg_one : ∀ {X : Set V} (T : ConstructionTree M 1 X),
    Subsingleton T.Leaf
  | _, .leafOne _ => ⟨fun a b ↦ by cases a; cases b; rfl⟩
  | _, .leafIndep _ _ => ⟨fun a b ↦ by cases a; cases b; rfl⟩
  | _, .node hk _ _ _ _ _ _ => (by omega : ¬ (2 ≤ 1)) hk |>.elim

private lemma cbp_two_left_eq {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V}
    {hv : v ∈ X} {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (l' : l.Leaf)
    (f : ∀ {k' X'} (T : ConstructionTree M k' X'), T.Leaf → Set (Sym V k'))
    (hf : ∀ x : l.Leaf, f (.node hk hX v hv hcol l r) (.left x) = f l x) :
    (⋃ lf' ≤ (ConstructionTree.Leaf.left l' :
        (ConstructionTree.node hk hX v hv hcol l r).Leaf),
        f (.node hk hX v hv hcol l r) lf') = ⋃ l'' ≤ l', f l l'' := by
  ext e; simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨lf', hlf', he⟩
    cases lf' with
    | left l'' => exact ⟨l'', (ConstructionTree.leaf_le_left_left _ _).mp hlf', by rwa [← hf]⟩
    | right r'' => exact ((ConstructionTree.leaf_not_le_right_left r'' l') hlf').elim
  · exact fun ⟨l'', hl'', he⟩ ↦ ⟨.left l'', (ConstructionTree.leaf_le_left_left _ _).mpr hl'',
      by rwa [hf]⟩

private lemma prefixDomain_left {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V}
    {hv : v ∈ X} {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (l' : l.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).prefixDomain (.left l') = l.prefixDomain l' :=
  cbp_two_left_eq l' (fun T lf ↦ T.leafSupport lf) (fun _ ↦ rfl)

private lemma prefixWords_left {k : ℕ} {hk : 2 ≤ k} {X : Set V} {hX : M.Dep X} {v : V}
    {hv : v ∈ X} {hcol : ¬ (M ↾ X).IsColoop v} {l : ConstructionTree M k (X \ {v})}
    {r : ConstructionTree M (k - 1) X} (l' : l.Leaf) :
    (ConstructionTree.node hk hX v hv hcol l r).prefixWords (.left l') = l.prefixWords l' :=
  cbp_two_left_eq l' (fun T lf ↦ T.leafWords lf) (fun _ ↦ rfl)

private lemma cbp_two_aux : ∀ {X : Set V} (T : ConstructionTree M 2 X) (lf : T.Leaf)
    {N : Matroid (Sym V 2)}, WCBP N M → (N ↾ T.prefixDomain lf).IsBase (T.prefixWords lf)
  | X, .leafIndep hk hX, lf, N, hW => by
    have hlf : lf = (ConstructionTree.leafIndep hk hX).rightmostLeaf := by cases lf; rfl
    rw [hlf, ConstructionTree.prefixDomain_rightmostLeaf,
      ConstructionTree.prefixWords_rightmostLeaf]
    exact hW X _ (ConstructionTree.toSet_isCanonicalSubset _)
  | _, .node _ _ _ _ _ l _, .left l', _, hW => by
    rw [prefixDomain_left, prefixWords_left]
    exact cbp_two_aux l l' hW
  | X, .node hk hX v hv hcol l r, .right r', N, hW => by
    have hr' : r' = r.rightmostLeaf :=
      @Subsingleton.elim _ (subsingleton_leaf_of_deg_one r) r' r.rightmostLeaf
    have hlf : (ConstructionTree.Leaf.right r' :
        (ConstructionTree.node hk hX v hv hcol l r).Leaf) =
        (ConstructionTree.node hk hX v hv hcol l r).rightmostLeaf :=
      congrArg ConstructionTree.Leaf.right hr'
    rw [hlf, ConstructionTree.prefixDomain_rightmostLeaf,
      ConstructionTree.prefixWords_rightmostLeaf]
    exact hW X _ (ConstructionTree.toSet_isCanonicalSubset _)

/-- For `k = 2`, `WCBP` implies `CBP` (`\label{lem:weakstrongCBP}` (b)). -/
theorem WCBP.cbp_two {N : Matroid (Sym V 2)} {M : Matroid V} (hW : WCBP N M) :
    CBP N M :=
  fun _ T lf ↦ cbp_two_aux T lf hW

end ConstructionTrees

section ZeroExtensions

variable {V : Type*} {M : Matroid V}

/-- One $M$-valid, $0$-extension step from `I` to `J = I ∪ τ ⋅ X`, where `X` is `M`-independent
and `lk(τ, I) = ∅`. -/
def ZeroExtStep (M : Matroid V) {k : ℕ} (hk : 1 ≤ k) (I J : Set (Sym V k)) : Prop :=
  ∃ (X : Set V) (τ : Sym V (k - 1)),
    M.Indep X ∧ symLinkOne hk τ I = ∅ ∧ J = I ∪ symSlice hk τ X

/-- Unfolding characterization of `ZeroExtStep`. -/
lemma zeroExtStep_def (M : Matroid V) {k : ℕ} (hk : 1 ≤ k) (I J : Set (Sym V k)) :
    ZeroExtStep M hk I J ↔ ∃ (X : Set V) (τ : Sym V (k - 1)),
      M.Indep X ∧ symLinkOne hk τ I = ∅ ∧ J = I ∪ symSlice hk τ X := Iff.rfl

/-- Reachability by a finite sequence of $M$-valid, $0$-extension operations. -/
def ZeroExtReachable (M : Matroid V) {k : ℕ} (hk : 1 ≤ k) :
    Set (Sym V k) → Set (Sym V k) → Prop :=
  Relation.ReflTransGen (ZeroExtStep M hk)

/-- Reflexivity of `ZeroExtReachable`. -/
lemma ZeroExtReachable.refl {k : ℕ} (hk : 1 ≤ k) (I : Set (Sym V k)) :
    ZeroExtReachable M hk I I := Relation.ReflTransGen.refl

/-- Single-step inclusion into `ZeroExtReachable`. -/
lemma ZeroExtReachable.single {k : ℕ} {hk : 1 ≤ k} {I J : Set (Sym V k)}
    (h : ZeroExtStep M hk I J) : ZeroExtReachable M hk I J := Relation.ReflTransGen.single h

/-- Transitivity of `ZeroExtReachable`. -/
lemma ZeroExtReachable.trans {k : ℕ} {hk : 1 ≤ k} {I J K : Set (Sym V k)}
    (hIJ : ZeroExtReachable M hk I J) (hJK : ZeroExtReachable M hk J K) :
    ZeroExtReachable M hk I K := Relation.ReflTransGen.trans hIJ hJK

/-- Under `ZeroExtP`, `ZeroExtReachable` preserves `N`-independence. -/
theorem ZeroExtReachable.indep {k : ℕ} {hk : 1 ≤ k} {N : Matroid (Sym V k)}
    (hZ : ZeroExtP N M hk) {I J : Set (Sym V k)}
    (hIJ : ZeroExtReachable M hk I J) (hI : N.Indep I) : N.Indep J := by
  induction hIJ with
  | refl => exact hI
  | tail _ hstep ih => obtain ⟨X, τ, hX, hlink, rfl⟩ := hstep; exact hZ X _ τ hX ih hlink

private lemma zeroExtStep_prepend {j m k : ℕ} (hjm : j + m = k) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (α : Sym V j) {F : Set (Sym V k)} (hF : ∀ e ∈ F, ¬ IsSubword α e)
    {I₁ I₂ : Set (Sym V m)} (hstep : ZeroExtStep M hm I₁ I₂) :
    ZeroExtStep M hk (F ∪ symMul hjm {α} I₁) (F ∪ symMul hjm {α} I₂) := by
  obtain ⟨X, τ, hX, hlink, rfl⟩ := hstep
  have h1 : j + (m - 1) = k - 1 := by omega
  let τ' : Sym V (k - 1) := symConcat h1 α τ
  have hassoc : ∀ v : V,
      symPrepend hk τ' v = symConcat hjm α (symPrepend hm τ v) := fun v ↦
    Sym.ext (by simp [τ', coe_symPrepend, coe_symConcat])
  refine ⟨X, τ', hX, ?_, ?_⟩
  · rw [symLinkOne_eq_empty_iff_not_isSubword hk]
    rintro e (heF | ⟨α', hα', β, hβ, rfl⟩) hsub
    · exact hF e heF ((isSubword_symConcat_left h1 α τ).trans hsub)
    · have hαeq : α' = α := hα'; subst hαeq
      obtain ⟨v, hv⟩ := (isSubword_iff_exists_symPrepend hk).mp hsub
      have hβ_eq : symPrepend hm τ v = β :=
        (symConcat_inj_right hjm α').mp ((hassoc v).symm.trans hv)
      have hv_link : v ∈ symLinkOne hm τ I₁ := by rwa [mem_symLinkOne, hβ_eq]
      rw [hlink] at hv_link; exact hv_link
  · have hunion : symMul hjm {α} (I₁ ∪ symSlice hm τ X) =
        symMul hjm {α} I₁ ∪ symSlice hk τ' X := by
      ext e; simp only [mem_symMul, mem_singleton_iff, mem_union, mem_symSlice]
      constructor
      · rintro ⟨α', hα', β, hβ | ⟨v, hvX, rfl⟩, rfl⟩
        · exact Or.inl ⟨α', hα', β, hβ, rfl⟩
        · have hαeq : α' = α := hα'; subst hαeq; exact Or.inr ⟨v, hvX, hassoc v⟩
      · rintro (⟨α', hα', β, hβ, rfl⟩ | ⟨v, hvX, rfl⟩)
        · exact ⟨α', hα', β, Or.inl hβ, rfl⟩
        · exact ⟨α, rfl, symPrepend hm τ v, Or.inr ⟨v, hvX, rfl⟩, (hassoc v).symm⟩
    rw [hunion, union_assoc]

/-- Lifting a $0$-extension sequence along a prefix `α : Sym V j` when no word in `F` contains
`α` as a subword. -/
lemma ZeroExtReachable.prepend {j m k : ℕ} (hjm : j + m = k) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (α : Sym V j) {F : Set (Sym V k)} (hF : ∀ e ∈ F, ¬ IsSubword α e)
    {I J : Set (Sym V m)} (hIJ : ZeroExtReachable M hm I J) :
    ZeroExtReachable M hk (F ∪ symMul hjm {α} I) (F ∪ symMul hjm {α} J) := by
  induction hIJ with
  | refl => exact ZeroExtReachable.refl hk _
  | tail _ hstep ih =>
    exact ih.trans (ZeroExtReachable.single (zeroExtStep_prepend hjm hm hk α hF hstep))

/-- Every `Sym_k(X)` with `X` finite and `M`-independent is $0$-extension reachable from `∅`. -/
theorem zeroExtReachable_symOn_of_indep {k : ℕ} (hk : 1 ≤ k) {X : Set V}
    (hX : X.Finite) (hXind : M.Indep X) :
    ZeroExtReachable M hk ∅ (symOn X k) := by
  suffices h : ∀ n k, (hk : 1 ≤ k) → ∀ X : Set V, X.Finite → M.Indep X → X.ncard + k = n →
      ZeroExtReachable M hk ∅ (symOn X k) from h (X.ncard + k) k hk X hX hXind rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk X hX hXind hsum
    rcases X.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · rw [symOn_empty (by omega : 0 < k)]; exact ZeroExtReachable.refl hk ∅
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · refine ZeroExtReachable.single ⟨X, Sym.cast rfl Sym.nil, hXind, by simp, ?_⟩
        rw [empty_union, symOn_one_eq]
        ext e; simp only [mem_symSlice, mem_symOne]
        refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
        constructor <;> intro h <;> apply Sym.ext <;>
          simpa [coe_symPrepend, coe_symSingleton] using congrArg Sym.toMultiset h
      · have hpos : 0 < X.ncard := (Set.ncard_pos hX).mpr ⟨v, hv⟩
        have hdiff_card : (X \ {v}).ncard = X.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hv
        have h1 : ZeroExtReachable M hk ∅ (symOn (X \ {v}) k) :=
          ih ((X \ {v}).ncard + k) (by omega) k hk (X \ {v}) hX.sdiff
            (hXind.subset sdiff_subset) rfl
        have h2 : ZeroExtReachable M (by omega : 1 ≤ k - 1) ∅ (symOn X (k - 1)) :=
          ih (X.ncard + (k - 1)) (by omega) (k - 1) (by omega) X hX hXind rfl
        have hno : ∀ e ∈ symOn (X \ {v}) k, ¬ IsSubword (symSingleton v) e :=
          fun e he hsub ↦ (he v (hsub.mem (by simp))).2 rfl
        have h3 := ZeroExtReachable.prepend (Nat.add_sub_cancel' (by omega : 1 ≤ k))
          (by omega : 1 ≤ k - 1) hk (symSingleton v) hno h2
        have hmul_empty : symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k))
            {symSingleton v} (∅ : Set (Sym V (k - 1))) = ∅ := by ext; simp
        have hmul_eq : symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k))
            {symSingleton v} (symOn X (k - 1)) =
            symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k))
              (symOne {v}) (symOn X (k - 1)) := by ext; simp
        rw [hmul_empty, union_empty, hmul_eq,
          ← symOn_split_sdiff_singleton (by omega : 1 ≤ k) v hv] at h3
        exact h1.trans h3

private lemma isCanonicalSubset_zeroExtReachable_aux {k : ℕ} {X : Set V}
    (hX : X.Finite) {S : Set (Sym V k)} (hS : IsCanonicalSubset M k X S) :
    ZeroExtReachable M hS.pos_k ∅ S := by
  induction hS with
  | @base_one X B hB =>
    refine ZeroExtReachable.single ⟨B, Sym.nil, (restrict_indep_iff.mp hB.indep).1, by simp, ?_⟩
    rw [empty_union]; ext e; simp only [mem_symSlice, mem_symOne]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    constructor <;> intro h <;> apply Sym.ext <;>
      simpa [coe_symPrepend, coe_symSingleton] using congrArg Sym.toMultiset h
  | @indep k hk X hXind => exact zeroExtReachable_symOn_of_indep hk hX hXind
  | @step k hk X hX_dep v hv hcol S hSX hleft hright ih_left ih_right =>
    have hk1 : 1 ≤ k := by omega
    have h1 : ZeroExtReachable M hk1 ∅ (S ∩ symOn (X \ {v}) k) := ih_left hX.sdiff
    have h2 : ZeroExtReachable M (by omega : 1 ≤ k - 1) ∅
        (symLink hk1 (symSingleton v) S) := ih_right hX
    have hno : ∀ e ∈ S ∩ symOn (X \ {v}) k, ¬ IsSubword (symSingleton v) e :=
      fun e he hsub ↦ (he.2 v (hsub.mem (by simp))).2 rfl
    have h3 := ZeroExtReachable.prepend (Nat.add_sub_cancel' hk1) (by omega : 1 ≤ k - 1)
      hk1 (symSingleton v) hno h2
    have hmul_empty : symMul (Nat.add_sub_cancel' hk1)
        {symSingleton v} (∅ : Set (Sym V (k - 1))) = ∅ := by ext; simp
    have hmul_eq : symMul (Nat.add_sub_cancel' hk1) {symSingleton v}
        (symLink hk1 (symSingleton v) S) =
        symMul (Nat.add_sub_cancel' hk1) (symOne {v})
          (symLink hk1 (symSingleton v) S) := by ext; simp
    rw [hmul_empty, union_empty, hmul_eq, subset_symOn_split hk1 v hSX] at h3
    exact h1.trans h3

/-- Every canonical subset of `Sym_k(X)` (`X` finite) is $0$-extension reachable from `∅`. -/
theorem IsCanonicalSubset.zeroExtReachable {k : ℕ} (hk : 1 ≤ k) {X : Set V}
    (hX : X.Finite) {S : Set (Sym V k)} (hS : IsCanonicalSubset M k X S) :
    ZeroExtReachable M hk ∅ S :=
  isCanonicalSubset_zeroExtReachable_aux hX hS

/-- Finer construction-tree $0$-extension lemma:
for `λ₁ ≤ λ₂` and `F ⊆ E_{≤ λ₁}`, `F ∪ ⋃_{λ₁ < λ ≤ λ₂} S_λ` is $0$-extension reachable from
`F`. -/
theorem ConstructionTree.zeroExtReachable_prefix {k : ℕ} (hk : 1 ≤ k) {X : Set V}
    (hX : X.Finite) (T : ConstructionTree M k X) {lf₁ lf₂ : T.Leaf}
    (hlf : lf₁ ≤ lf₂) {F : Set (Sym V k)} (hF : F ⊆ T.prefixDomain lf₁) :
    ZeroExtReachable M hk F
      (F ∪ ⋃ lf ∈ { lf : T.Leaf | lf₁ < lf ∧ lf ≤ lf₂ }, T.leafWords lf) := by
  suffices h : ∀ n : ℕ, ∀ lf₂ : T.Leaf, lf₁ ≤ lf₂ →
      (Finset.univ.filter (fun lf : T.Leaf ↦ lf₁ < lf ∧ lf ≤ lf₂)).card = n →
      ZeroExtReachable M hk F
        (F ∪ ⋃ lf ∈ { lf : T.Leaf | lf₁ < lf ∧ lf ≤ lf₂ }, T.leafWords lf) from
    h (Finset.univ.filter (fun lf : T.Leaf ↦ lf₁ < lf ∧ lf ≤ lf₂)).card lf₂ hlf rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lf₂ hlf hcard
    rcases eq_or_lt_of_le hlf with rfl | hlt
    · have hempty : { lf : T.Leaf | lf₁ < lf ∧ lf ≤ lf₁ } = ∅ := by
        ext lf; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        exact id
      rw [hempty, biUnion_empty, union_empty]; exact ZeroExtReachable.refl hk F
    · let s_lt : Finset T.Leaf := Finset.univ.filter (fun lf : T.Leaf ↦ lf < lf₂)
      have hs_ne : s_lt.Nonempty := ⟨lf₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      let lf' : T.Leaf := s_lt.max' hs_ne
      have hlf'_lt : lf' < lf₂ := (Finset.mem_filter.mp (s_lt.max'_mem hs_ne)).2
      have hlf₁_le : lf₁ ≤ lf' :=
        s_lt.le_max' lf₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hsub_fin : Finset.univ.filter (fun lf : T.Leaf ↦ lf₁ < lf ∧ lf ≤ lf') ⊂
          Finset.univ.filter (fun lf : T.Leaf ↦ lf₁ < lf ∧ lf ≤ lf₂) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨lf₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, le_rfl⟩, ?_⟩
          simp [not_le_of_gt hlf'_lt]
        · intro lf hlfm; rw [Finset.mem_filter] at hlfm ⊢
          exact ⟨Finset.mem_univ _, hlfm.2.1, hlfm.2.2.trans hlf'_lt.le⟩
      have hJ' := ih _ (hcard ▸ Finset.card_lt_card hsub_fin) lf' hlf₁_le rfl
      let J' := F ∪ ⋃ lf ∈ { lf : T.Leaf | lf₁ < lf ∧ lf ≤ lf' }, T.leafWords lf
      have hJ'_sub : J' ⊆ T.prefixDomain lf' := by
        refine union_subset (hF.trans (T.prefixDomain_mono hlf₁_le)) ?_
        rintro e ⟨_, ⟨lf, rfl⟩, ⟨_, ⟨⟨_, hle⟩, rfl⟩, he⟩⟩
        exact mem_iUnion₂.mpr ⟨lf, hle, T.leafWords_subset_leafSupport lf he⟩
      have hno : ∀ e ∈ J', ¬ IsSubword (T.leafTau lf₂) e := by
        intro e heJ'
        obtain ⟨_, ⟨μ, rfl⟩, ⟨_, ⟨hμ, rfl⟩, heμ⟩⟩ := hJ'_sub heJ'
        exact T.not_isSubword_leafTau_of_lt (lt_of_le_of_lt hμ hlf'_lt) e heμ
      have hstep_last : ZeroExtReachable M hk J' (J' ∪ T.leafWords lf₂) := by
        rcases T.leaf_cases hk lf₂ with ⟨B, τ, hB, hτ_coe, hwords_eq⟩ | ⟨hdom_ind, hbase⟩
        · have hlink : symLinkOne hk τ J' = ∅ := by
            rw [symLinkOne_eq_empty_iff_not_isSubword hk]
            intro e heJ' hsub; apply hno e heJ'
            rw [isSubword_def] at hsub ⊢; rwa [← hτ_coe]
          rw [hwords_eq]; exact ZeroExtReachable.single ⟨B, τ, hB, hlink, rfl⟩
        · have hdom_fin : (T.leafDomain lf₂).Finite := hX.subset (T.leafDomain_subset lf₂)
          have hdeg_pos : 1 ≤ T.leafDeg lf₂ := T.one_le_leafDeg lf₂
          have hdeg_le : T.leafDeg lf₂ ≤ k := T.leafDeg_le lf₂
          have hpre := ZeroExtReachable.prepend (Nat.sub_add_cancel hdeg_le) hdeg_pos hk
            (T.leafTau lf₂) hno (zeroExtReachable_symOn_of_indep hdeg_pos hdom_fin hdom_ind)
          have hmul_empty : symMul (Nat.sub_add_cancel hdeg_le)
              {T.leafTau lf₂} (∅ : Set (Sym V (T.leafDeg lf₂))) = ∅ := by ext; simp
          have hmul_words : symMul (Nat.sub_add_cancel hdeg_le)
              {T.leafTau lf₂} (symOn (T.leafDomain lf₂) (T.leafDeg lf₂)) =
              T.leafWords lf₂ := by rw [ConstructionTree.leafWords, hbase]
          rw [hmul_empty, union_empty, hmul_words] at hpre; exact hpre
      have hunion_eq : J' ∪ T.leafWords lf₂ =
          F ∪ ⋃ lf ∈ { lf : T.Leaf | lf₁ < lf ∧ lf ≤ lf₂ }, T.leafWords lf := by
        have hset : { lf : T.Leaf | lf₁ < lf ∧ lf ≤ lf₂ } =
            insert lf₂ { lf : T.Leaf | lf₁ < lf ∧ lf ≤ lf' } := by
          ext lf; simp only [mem_ofPred_eq, mem_insert_iff]
          constructor
          · rintro ⟨h1, h2⟩
            rcases eq_or_lt_of_le h2 with rfl | h2lt
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, s_lt.le_max' lf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2lt⟩)⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hlt, le_rfl⟩
            · exact ⟨h1, h2.trans hlf'_lt.le⟩
        rw [hset, biUnion_insert, union_comm (T.leafWords lf₂), ← union_assoc]
      rw [← hunion_eq]; exact hJ'.trans hstep_last

end ZeroExtensions

end Papers.arxiv_2607_06228
