module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Sofia Zotova, "Large
   sum-free sets in finite vector spaces II", arXiv:2604.02894,
   https://arxiv.org/abs/2604.02894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02894.Basic
public import Papers.arxiv_2604_02894.PlanarSumFree
public import Papers.arxiv_2604_02894.KneserLemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Codimension-Two and Three-Hyperplane Normality Criteria

This module formalizes the codimension-two coset covering normality criterion and the
three-parallel-hyperplane normality criterion from Section 5 of Christian Reiher and Sofia Zotova,
*"Large sum-free sets in finite vector spaces II"* (`arXiv:2604.02894`), in Lean with standard
axioms:

1. **Six translates of a codimension-two subspace**: If `A ⊆ (ZMod 5)^n` (`2 ≤ n`) is sum-free of
   cardinality strictly greater than `5^(n - 1)` and admits a surjective linear map
   `φ : (ZMod 5)^n → (ZMod 5)^2` with `|φ(A)| ≤ 6`, then `A` is normal (`lem_62`).
2. **Three parallel hyperplanes**: If `A ⊆ (ZMod 5)^n` (`2 ≤ n`) is sum-free of cardinality at
   least `28 · 5^(n - 3)` and is contained in the union of three parallel hyperplanes
   `v₁ + H`, `v₂ + H`, and `v₃ + H`, then `A` is normal (`lem_3planes_int` and `lem_3planes`).

## Main declarations

- `lem_62`: Normality of sum-free subsets of `(ZMod 5)^n` (`2 ≤ n`) of size `> 5^(n - 1)` whose
  image under a linear epimorphism onto `(ZMod 5)^2` has size at most `6`.
- `lem_3planes_int`, `lem_3planes`: Normality of sum-free subsets of `(ZMod 5)^n` (`2 ≤ n`) of
  size `≥ 28 · 5^(n - 3)` covered by three parallel hyperplanes.

## Source correspondence

- `VL-configurations.tex` (Section `\label{sec:kneser}`):
  - `\label{lem:62}`: `lem_62`
  - `\label{lem:3planes}` and Claim `\label{clm:1204}`: `lem_3planes_int`, `lem_3planes`

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2604_02894

/-! ### 1. Codimension-Two Fiber Helpers and Sumset Covering -/

section CodimTwoHelpers

private def fiberOf {V W : Type*} (A : Set V) (φ : V → W) (P : W) : Set V :=
  A ∩ (φ ⁻¹' {P})

private lemma fiberOf_subset_left {V W : Type*} (A : Set V) (φ : V → W) (P : W) :
    fiberOf A φ P ⊆ A :=
  Set.inter_subset_left

private lemma fiberOf_subset_preimage {V W : Type*} (A : Set V) (φ : V → W) (P : W) :
    fiberOf A φ P ⊆ φ ⁻¹' {P} :=
  Set.inter_subset_right

private lemma fiberOf_mono {V W : Type*} {A B : Set V} (hAB : A ⊆ B) (φ : V → W) (P : W) :
    fiberOf A φ P ⊆ fiberOf B φ P :=
  Set.inter_subset_inter_left _ hAB

private lemma ncard_fiberOf_le_of_subset {V W : Type*} [Finite V] {A B : Set V} (hAB : A ⊆ B)
    (φ : V → W) (P : W) :
    (fiberOf A φ P).ncard ≤ (fiberOf B φ P).ncard :=
  Set.ncard_le_ncard (fiberOf_mono hAB φ P) (Set.toFinite _)

private lemma finrank_ker_codim2 {n : ℕ}
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (hφ : Function.Surjective φ) :
    Module.finrank (ZMod 5) (LinearMap.ker φ) = n - 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hrk
  omega

private lemma natCard_ker_codim2 {n : ℕ}
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (hφ : Function.Surjective φ) :
    Nat.card (LinearMap.ker φ) = 5 ^ (n - 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod 5), Nat.card_zmod, finrank_ker_codim2 φ hφ]

private lemma ncard_preimage_codim2 {n : ℕ}
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (hφ : Function.Surjective φ)
    (P : Fin 2 → ZMod 5) :
    (φ ⁻¹' {P}).ncard = 5 ^ (n - 2) := by
  obtain ⟨u, rfl⟩ := hφ P
  let f : LinearMap.ker φ → Fin n → ZMod 5 := fun k ↦ u + (k : Fin n → ZMod 5)
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
    Subtype.ext (add_right_injective u h)
  have himg : f '' (Set.univ : Set (LinearMap.ker φ)) = φ ⁻¹' {φ u} := by
    ext x
    simp only [f, Set.mem_image, Set.mem_univ, true_and, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      rw [map_add, LinearMap.mem_ker.mp k.2, add_zero]
    · intro h
      refine ⟨⟨x - u, ?_⟩, add_sub_cancel u x⟩
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
  rw [← himg, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
    natCard_ker_codim2 φ hφ]

private lemma ncard_fiberOf_le_codim2 {n : ℕ}
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (hφ : Function.Surjective φ)
    (A : Set (Fin n → ZMod 5)) (P : Fin 2 → ZMod 5) :
    (fiberOf A φ P).ncard ≤ 5 ^ (n - 2) := by
  calc (fiberOf A φ P).ncard
      ≤ (φ ⁻¹' {P}).ncard := Set.ncard_le_ncard (fiberOf_subset_preimage A φ P) (Set.toFinite _)
    _ = 5 ^ (n - 2) := ncard_preimage_codim2 φ hφ P

private lemma ncard_eq_sum_ncard_fiberOf {V W : Type*} [Finite V]
    (A : Set V) (φ : V → W) (If : Finset W) (hIf : (If : Set W) = φ '' A) :
    A.ncard = ∑ P ∈ If, (fiberOf A φ P).ncard := by
  classical
  let Af : Finset V := (Set.toFinite A).toFinset
  have hAf_coe : (Af : Set V) = A := (Set.toFinite A).coe_toFinset
  have hIf_eq : If = Af.image φ := by
    rw [← Finset.coe_inj, Finset.coe_image, hIf, hAf_coe]
  have hbi : Af = If.biUnion fun P ↦ Af.filter fun x ↦ φ x = P := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, hIf_eq, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨φ x, ⟨x, hx, rfl⟩, hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have hdisj : (If : Set W).PairwiseDisjoint fun P ↦ Af.filter fun x ↦ φ x = P := by
    intro P _ Q _ hPQ
    change Disjoint (Af.filter fun x ↦ φ x = P) (Af.filter fun x ↦ φ x = Q)
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    simp only [Finset.mem_filter] at hxP hxQ
    exact hPQ (hxP.2.symm.trans hxQ.2)
  have hcard : Af.card = ∑ P ∈ If, (Af.filter fun x ↦ φ x = P).card := by
    conv_lhs => rw [hbi]
    exact Finset.card_biUnion hdisj
  have hterm : ∀ P ∈ If, (Af.filter fun x ↦ φ x = P).card = (fiberOf A φ P).ncard := by
    intro P _
    have hcoe : ((Af.filter fun x ↦ φ x = P : Finset V) : Set V) = fiberOf A φ P := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_filter, fiberOf, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff]
      rw [← Finset.mem_coe, hAf_coe]
    rw [← Set.ncard_coe_finset, hcoe]
  calc A.ncard
      = Af.card := by rw [← hAf_coe, Set.ncard_coe_finset]
    _ = ∑ P ∈ If, (Af.filter fun x ↦ φ x = P).card := hcard
    _ = ∑ P ∈ If, (fiberOf A φ P).ncard := Finset.sum_congr rfl hterm

private lemma ncard_le_natCard_ker_of_subset_preimage {V W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Finite V]
    (φ : V →+ W) {P : W} {S : Set V} (hS : S ⊆ φ ⁻¹' {P}) :
    S.ncard ≤ Nat.card φ.ker := by
  by_cases hne : S.Nonempty
  · obtain ⟨u, hu⟩ := hne
    have hφu : φ u = P := hS hu
    let f : S → φ.ker := fun x ↦ ⟨x.1 - u, by
      rw [AddMonoidHom.mem_ker, map_sub, hS x.2, hφu, sub_self]⟩
    have hf_inj : Function.Injective f := fun x y h ↦
      Subtype.ext (sub_left_injective (Subtype.ext_iff.mp h))
    have hle := Nat.card_le_card_of_injective f hf_inj
    rwa [Nat.card_coe_set_eq] at hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le _

private lemma preimage_add_subset_add {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Finite V]
    (φ : V →+ W) {P Q : W} {S₁ S₂ : Set V}
    (hS₁ : S₁ ⊆ φ ⁻¹' {P}) (hS₂ : S₂ ⊆ φ ⁻¹' {Q})
    (hcard : Nat.card φ.ker < S₁.ncard + S₂.ncard) :
    φ ⁻¹' {P + Q} ⊆ S₁ + S₂ := by
  have hS₁_ne : S₁.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.ncard_empty, zero_add] at hcard
    have hle := ncard_le_natCard_ker_of_subset_preimage φ hS₂
    omega
  have hS₂_ne : S₂.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.ncard_empty, add_zero] at hcard
    have hle := ncard_le_natCard_ker_of_subset_preimage φ hS₁
    omega
  obtain ⟨u, hu⟩ := hS₁_ne
  obtain ⟨v, hv⟩ := hS₂_ne
  have hφu : φ u = P := hS₁ hu
  have hφv : φ v = Q := hS₂ hv
  let T₁ : Set φ.ker := {k | u + (k : V) ∈ S₁}
  let T₂ : Set φ.ker := {k | v + (k : V) ∈ S₂}
  let f₁ : T₁ → S₁ := fun k ↦ ⟨u + (k.1 : V), k.2⟩
  have hf₁_bij : Function.Bijective f₁ := by
    refine ⟨fun k₁ k₂ h ↦ Subtype.ext (Subtype.ext (add_right_injective u (Subtype.ext_iff.mp h))),
      fun x ↦ ?_⟩
    have hk : x.1 - u ∈ φ.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hS₁ x.2, hφu, sub_self]
    refine ⟨⟨⟨x.1 - u, hk⟩, ?_⟩, Subtype.ext (add_sub_cancel u x.1)⟩
    change u + (x.1 - u) ∈ S₁
    rw [add_sub_cancel]
    exact x.2
  let f₂ : T₂ → S₂ := fun k ↦ ⟨v + (k.1 : V), k.2⟩
  have hf₂_bij : Function.Bijective f₂ := by
    refine ⟨fun k₁ k₂ h ↦ Subtype.ext (Subtype.ext (add_right_injective v (Subtype.ext_iff.mp h))),
      fun x ↦ ?_⟩
    have hk : x.1 - v ∈ φ.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hS₂ x.2, hφv, sub_self]
    refine ⟨⟨⟨x.1 - v, hk⟩, ?_⟩, Subtype.ext (add_sub_cancel v x.1)⟩
    change v + (x.1 - v) ∈ S₂
    rw [add_sub_cancel]
    exact x.2
  have hT₁_card : T₁.ncard = S₁.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f₁ hf₁_bij),
      Nat.card_coe_set_eq]
  have hT₂_card : T₂.ncard = S₂.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f₂ hf₂_bij),
      Nat.card_coe_set_eq]
  have huniv : T₁ + T₂ = Set.univ :=
    add_eq_univ_of_ncard_add_ncard_gt (hT₁_card ▸ hT₂_card ▸ hcard)
  intro z hz
  have hzk : z - (u + v) ∈ φ.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, map_add, hS₁ hu, hS₂ hv,
      Set.mem_preimage.mp hz, sub_self]
  have hk_mem : (⟨z - (u + v), hzk⟩ : φ.ker) ∈ T₁ + T₂ := by
    rw [huniv]
    exact Set.mem_univ _
  obtain ⟨k₁, hk₁, k₂, hk₂, hk_eq⟩ := hk_mem
  refine ⟨u + (k₁ : V), hk₁, v + (k₂ : V), hk₂, ?_⟩
  have hk_val : (k₁ : V) + (k₂ : V) = z - (u + v) := congrArg Subtype.val hk_eq
  calc (u + (k₁ : V)) + (v + (k₂ : V))
      = (u + v) + ((k₁ : V) + (k₂ : V)) := by abel
    _ = (u + v) + (z - (u + v)) := by rw [hk_val]
    _ = z := add_sub_cancel (u + v) z

private lemma add_notMem_image_of_ncard_fiber_add {n : ℕ}
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (hφ : Function.Surjective φ)
    {P Q : Fin 2 → ZMod 5}
    (hcard : 5 ^ (n - 2) < (fiberOf A φ P).ncard + (fiberOf A φ Q).ncard) :
    P + Q ∉ φ '' A := by
  rintro ⟨z, hzA, hzPQ⟩
  have hker_eq : (φ.toAddMonoidHom).ker = (LinearMap.ker φ).toAddSubgroup := rfl
  have hcard' : Nat.card (φ.toAddMonoidHom).ker <
      (fiberOf A φ P).ncard + (fiberOf A φ Q).ncard := by
    rw [hker_eq]
    change Nat.card (LinearMap.ker φ) < _
    rwa [natCard_ker_codim2 φ hφ]
  have hsub := preimage_add_subset_add φ.toAddMonoidHom
    (fiberOf_subset_preimage A φ P) (fiberOf_subset_preimage A φ Q) hcard'
  obtain ⟨x, hx, y, hy, rfl⟩ := hsub hzPQ
  exact hA (fiberOf_subset_left A φ P hx) (fiberOf_subset_left A φ Q hy) hzA

private lemma sub_notMem_image_of_ncard_fiber_add {n : ℕ}
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (hφ : Function.Surjective φ)
    {P Q : Fin 2 → ZMod 5}
    (hcard : 5 ^ (n - 2) < (fiberOf A φ P).ncard + (fiberOf A φ Q).ncard) :
    P - Q ∉ φ '' A := by
  rintro ⟨z, hzA, hzPQ⟩
  have hker_eq : (φ.toAddMonoidHom).ker = (LinearMap.ker φ).toAddSubgroup := rfl
  have hneg_pre : -(fiberOf A φ Q) ⊆ φ ⁻¹' {-Q} := by
    intro y hy
    have hny : -y ∈ fiberOf A φ Q := Set.mem_neg.mp hy
    change φ y = -Q
    rw [← neg_neg y, map_neg, (fiberOf_subset_preimage A φ Q hny : φ (-y) = Q)]
  have hneg_card : (-(fiberOf A φ Q)).ncard = (fiberOf A φ Q).ncard := by
    have himg : -(fiberOf A φ Q) = (fun y : Fin n → ZMod 5 ↦ -y) '' fiberOf A φ Q := by
      ext y
      exact ⟨fun hy ↦ ⟨-y, hy, neg_neg y⟩, fun ⟨w, hw, hwy⟩ ↦ hwy ▸ by simpa using hw⟩
    rw [himg]
    exact Set.ncard_image_of_injective _ neg_injective
  have hcard' : Nat.card (φ.toAddMonoidHom).ker <
      (fiberOf A φ P).ncard + (-(fiberOf A φ Q)).ncard := by
    rw [hker_eq, hneg_card]
    change Nat.card (LinearMap.ker φ) < _
    rwa [natCard_ker_codim2 φ hφ]
  have hsub := preimage_add_subset_add φ.toAddMonoidHom
    (fiberOf_subset_preimage A φ P) hneg_pre hcard'
  have hzPQ' : z ∈ φ ⁻¹' {P + (-Q)} := by
    simpa [sub_eq_add_neg] using hzPQ
  obtain ⟨x, hx, y', hy', hxy'⟩ := hsub hzPQ'
  have hxy : x + y' = z := hxy'
  have hy : -y' ∈ fiberOf A φ Q := Set.mem_neg.mp hy'
  have hsum : -y' + z = x := by
    rw [← hxy]
    abel
  exact hA (fiberOf_subset_left A φ Q hy) hzA (hsum ▸ fiberOf_subset_left A φ P hx)

private lemma zero_notMem_image_of_subset {n : ℕ}
    {A S : Set (Fin n → ZMod 5)} (hA : A.IsSumFree) (hSA : S ⊆ A)
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (hφ : Function.Surjective φ)
    {k : ℕ} (himg : (φ '' S).ncard ≤ k) (hcard : k * 5 ^ (n - 2) < 2 * S.ncard) :
    (0 : Fin 2 → ZMod 5) ∉ φ '' A := by
  classical
  let If : Finset (Fin 2 → ZMod 5) := (Set.toFinite (φ '' S)).toFinset
  have hIf_coe : (If : Set (Fin 2 → ZMod 5)) = φ '' S := Set.Finite.coe_toFinset _
  have hIf_card : If.card ≤ k := by
    rwa [← Set.ncard_coe_finset, hIf_coe]
  have hsum : S.ncard = ∑ P ∈ If, (fiberOf S φ P).ncard :=
    ncard_eq_sum_ncard_fiberOf S φ If hIf_coe
  have hex : ∃ P ∈ If, 5 ^ (n - 2) < 2 * (fiberOf S φ P).ncard := by
    by_contra hall
    push Not at hall
    have hle : 2 * S.ncard ≤ ∑ _P ∈ If, 5 ^ (n - 2) := by
      rw [hsum, Finset.mul_sum]
      exact Finset.sum_le_sum fun P hP ↦ hall P hP
    rw [Finset.sum_const, smul_eq_mul] at hle
    have hmul : If.card * 5 ^ (n - 2) ≤ k * 5 ^ (n - 2) :=
      Nat.mul_le_mul_right _ hIf_card
    omega
  obtain ⟨P, _, hP⟩ := hex
  have hP_add : 5 ^ (n - 2) < (fiberOf A φ P).ncard + (fiberOf A φ P).ncard := by
    have hle := ncard_fiberOf_le_of_subset hSA φ P
    omega
  have hnot := sub_notMem_image_of_ncard_fiber_add hA φ hφ hP_add
  simpa [sub_self] using hnot

private lemma add_sub_notMem_image_of_subset {n : ℕ}
    {A S : Set (Fin n → ZMod 5)} (hA : A.IsSumFree) (hSA : S ⊆ A)
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (hφ : Function.Surjective φ)
    {k : ℕ} (hk : 2 ≤ k) (himg : (φ '' S).ncard ≤ k)
    (hcard : (k - 1) * 5 ^ (n - 2) < S.ncard)
    {P Q : Fin 2 → ZMod 5} (hP : P ∈ φ '' S) (hQ : Q ∈ φ '' S) (hPQ : P ≠ Q) :
    P + Q ∉ φ '' A ∧ P - Q ∉ φ '' A := by
  classical
  let If : Finset (Fin 2 → ZMod 5) := (Set.toFinite (φ '' S)).toFinset
  have hIf_coe : (If : Set (Fin 2 → ZMod 5)) = φ '' S := Set.Finite.coe_toFinset _
  have hIf_card : If.card ≤ k := by
    rwa [← Set.ncard_coe_finset, hIf_coe]
  have hP_If : P ∈ If := (Set.Finite.mem_toFinset _).mpr hP
  have hQ_If : Q ∈ If := (Set.Finite.mem_toFinset _).mpr hQ
  let If' : Finset (Fin 2 → ZMod 5) := (If.erase Q).erase P
  have hQ_in : Q ∈ If := hQ_If
  have hP_in' : P ∈ If.erase Q := Finset.mem_erase.mpr ⟨hPQ, hP_If⟩
  have hIf'_card : If'.card ≤ k - 2 := by
    have h1 : (If.erase Q).card = If.card - 1 := Finset.card_erase_of_mem hQ_in
    have h2 : If'.card = (If.erase Q).card - 1 := Finset.card_erase_of_mem hP_in'
    omega
  have hsum_split : S.ncard =
      (fiberOf S φ P).ncard + (fiberOf S φ Q).ncard + ∑ R ∈ If', (fiberOf S φ R).ncard := by
    rw [ncard_eq_sum_ncard_fiberOf S φ If hIf_coe]
    have h1 : ∑ R ∈ If, (fiberOf S φ R).ncard =
        (fiberOf S φ Q).ncard + ∑ R ∈ If.erase Q, (fiberOf S φ R).ncard :=
      (Finset.add_sum_erase If (fun R ↦ (fiberOf S φ R).ncard) hQ_in).symm
    have h2 : ∑ R ∈ If.erase Q, (fiberOf S φ R).ncard =
        (fiberOf S φ P).ncard + ∑ R ∈ If', (fiberOf S φ R).ncard :=
      (Finset.add_sum_erase (If.erase Q) (fun R ↦ (fiberOf S φ R).ncard) hP_in').symm
    omega
  have hrest_le : ∑ R ∈ If', (fiberOf S φ R).ncard ≤ (k - 2) * 5 ^ (n - 2) := by
    calc ∑ R ∈ If', (fiberOf S φ R).ncard
        ≤ ∑ _R ∈ If', 5 ^ (n - 2) :=
          Finset.sum_le_sum fun R _ ↦ ncard_fiberOf_le_codim2 φ hφ S R
      _ = If'.card * 5 ^ (n - 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (k - 2) * 5 ^ (n - 2) := Nat.mul_le_mul_right _ hIf'_card
  have hpow_split : (k - 1) * 5 ^ (n - 2) = 5 ^ (n - 2) + (k - 2) * 5 ^ (n - 2) := by
    have hk1 : k - 1 = 1 + (k - 2) := by omega
    rw [hk1, add_mul, one_mul]
  have hPQ_add : 5 ^ (n - 2) < (fiberOf A φ P).ncard + (fiberOf A φ Q).ncard := by
    have hleP := ncard_fiberOf_le_of_subset hSA φ P
    have hleQ := ncard_fiberOf_le_of_subset hSA φ Q
    omega
  exact ⟨add_notMem_image_of_ncard_fiber_add hA φ hφ hPQ_add,
    sub_notMem_image_of_ncard_fiber_add hA φ hφ hPQ_add⟩

private lemma ncard_le_ncard_image_mul_codim2 {n : ℕ}
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (hφ : Function.Surjective φ)
    (S : Set (Fin n → ZMod 5)) :
    S.ncard ≤ (φ '' S).ncard * 5 ^ (n - 2) := by
  classical
  let If : Finset (Fin 2 → ZMod 5) := (Set.toFinite (φ '' S)).toFinset
  have hIf_coe : (If : Set (Fin 2 → ZMod 5)) = φ '' S := Set.Finite.coe_toFinset _
  have hIf_eq : If.card = (φ '' S).ncard := by
    rw [← Set.ncard_coe_finset, hIf_coe]
  calc S.ncard
      = ∑ P ∈ If, (fiberOf S φ P).ncard := ncard_eq_sum_ncard_fiberOf S φ If hIf_coe
    _ ≤ ∑ _P ∈ If, 5 ^ (n - 2) :=
      Finset.sum_le_sum fun P _ ↦ ncard_fiberOf_le_codim2 φ hφ S P
    _ = If.card * 5 ^ (n - 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (φ '' S).ncard * 5 ^ (n - 2) := by rw [hIf_eq]

end CodimTwoHelpers

/-! ### 2. Six Translates of a Codimension-Two Subspace -/

section SixTranslates

/-- **Codimension-two covering normality criterion**: if a sum-free subset `A` of
`Fin n → ZMod 5` (`2 ≤ n`) has cardinality strictly greater than `5 ^ (n - 1)` and there exists a
surjective `ZMod 5`-linear map `φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)` with
`(φ '' A).ncard ≤ 6`, then `A` is normal (`IsNormalSumFree A`). -/
theorem lem_62 {n : ℕ} (hn : 2 ≤ n) {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (hcard : 5 ^ (n - 1) < A.ncard)
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5))
    (hφ : Function.Surjective φ) (himg : (φ '' A).ncard ≤ 6) :
    IsNormalSumFree A := by
  have hpow : 5 ^ (n - 1) = 5 * 5 ^ (n - 2) := by
    have hexp : n - 1 = (n - 2) + 1 := by omega
    rw [hexp, pow_succ']
  have hcard5 : 5 * 5 ^ (n - 2) < A.ncard := hpow ▸ hcard
  have hcard6 : 6 * 5 ^ (n - 2) < 2 * A.ncard := by
    have hpos : 0 < 5 ^ (n - 2) := by positivity
    omega
  have h0 : (0 : Fin 2 → ZMod 5) ∉ φ '' A :=
    zero_notMem_image_of_subset hA Set.Subset.rfl φ hφ himg hcard6
  have himg_sf : (φ '' A).IsSumFree := by
    intro P hP Q hQ hPQ
    by_cases hne : P = Q
    · subst hne
      have hP0 : P ≠ 0 := fun h ↦ h0 (h ▸ hP)
      have hPP_ne : P + P ≠ P := fun h ↦ hP0 (add_eq_left.mp h)
      have hsub_not := (add_sub_notMem_image_of_subset hA Set.Subset.rfl φ hφ (by decide) himg
        hcard5 hPQ hP hPP_ne).2
      have heq : P + P - P = P := add_sub_cancel_right P P
      rw [← heq] at hP
      exact hsub_not hP
    · exact (add_sub_notMem_image_of_subset hA Set.Subset.rfl φ hφ (by decide) himg
        hcard5 hP hQ hne).1 hPQ
  have himg_ge6 : 6 ≤ (φ '' A).ncard := by
    have hle := ncard_le_ncard_image_mul_codim2 φ hφ A
    have hlt : 5 * 5 ^ (n - 2) < (φ '' A).ncard * 5 ^ (n - 2) := lt_of_lt_of_le hcard5 hle
    have h5lt : 5 < (φ '' A).ncard := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have himg_norm : IsNormalSumFree (φ '' A) :=
    isNormalSumFree_of_isSumFree_card_ge_six himg_sf himg_ge6
  obtain ⟨ψ, hψ_surj, hψ_vals⟩ := isNormalSumFree_iff_exists_linearMap.mp himg_norm
  refine isNormalSumFree_iff_exists_linearMap.mpr ⟨ψ.comp φ, hψ_surj.comp hφ, ?_⟩
  intro x hxA
  exact hψ_vals (φ x) ⟨x, hxA, rfl⟩

end SixTranslates

/-! ### 3. Hyperplane Splitting Helpers for Three Parallel Hyperplanes -/

section ThreePlanesHelpers

private lemma zmod5_three_distinct_scale :
    ∀ c₁ c₂ c₃ : ZMod 5, c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      ∃ α : ZMod 5, α ≠ 0 ∧
        (({α * c₁, α * c₂, α * c₃} : Finset (ZMod 5)) = {1, 2, 3} ∨
         ({α * c₁, α * c₂, α * c₃} : Finset (ZMod 5)) = {0, 1, 4} ∨
         ({α * c₁, α * c₂, α * c₃} : Finset (ZMod 5)) = {0, 1, 2}) := by
  decide

private lemma zmod5_card_four_diff_eq_univ :
    ∀ T : Finset (ZMod 5), T.card = 4 →
      ∀ y : ZMod 5, y = 0 ∨ ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ a - b = y := by
  decide

private lemma zmod5_card_three_zero_diff :
    ∀ y₁ y₂ : ZMod 5, y₁ ≠ y₂ →
      ({0, y₁ - y₂, y₂ - y₁} : Finset (ZMod 5)).card = 3 := by
  decide

private lemma zmod5_one_add_two : (1 : ZMod 5) + 2 = 3 := by decide

private lemma zmod5_one_add_four : (1 : ZMod 5) + 4 = 0 := by decide

private lemma pow_pred_lt_of_twenty_eight_le {n m : ℕ} (hn : 2 ≤ n)
    (hcard : 28 * 5 ^ (n - 2) ≤ 5 * m) : 5 ^ (n - 1) < m := by
  have hpos : 0 < 5 ^ (n - 2) := by positivity
  have hpow : 5 ^ (n - 1) = 5 * 5 ^ (n - 2) := by
    have hexp : n - 1 = (n - 2) + 1 := by omega
    rw [hexp, pow_succ']
  omega

private lemma exists_surjective_functional_ker_eq {n : ℕ}
    (H : Submodule (ZMod 5) (Fin n → ZMod 5)) (hH : Module.finrank (ZMod 5) H + 1 = n) :
    ∃ π : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5,
      Function.Surjective π ∧ LinearMap.ker π = H := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let V := Fin n → ZMod 5
  have hq_dim : Module.finrank (ZMod 5) (V ⧸ H) = 1 := by
    have h : Module.finrank (ZMod 5) (V ⧸ H) + Module.finrank (ZMod 5) H = n :=
      (Submodule.finrank_quotient_add_finrank H).trans
        (Module.finrank_fin_fun (ZMod 5) : Module.finrank (ZMod 5) V = n)
    omega
  have hq_dim' : Module.finrank (ZMod 5) (V ⧸ H) = Module.finrank (ZMod 5) (ZMod 5) :=
    hq_dim.trans (Module.finrank_self (ZMod 5)).symm
  let e : (V ⧸ H) ≃ₗ[ZMod 5] ZMod 5 := LinearEquiv.ofFinrankEq (V ⧸ H) (ZMod 5) hq_dim'
  let π : V →ₗ[ZMod 5] ZMod 5 := e.toLinearMap.comp H.mkQ
  refine ⟨π, e.surjective.comp (Submodule.mkQ_surjective H), ?_⟩
  ext v
  simp only [π, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    EmbeddingLike.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero H

private lemma mem_vadd_ker_iff_map_eq {n : ℕ}
    (π : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5) (u x : Fin n → ZMod 5) :
    x ∈ u +ᵥ (LinearMap.ker π : Set (Fin n → ZMod 5)) ↔ π x = π u := by
  simp only [Set.mem_vadd_set, SetLike.mem_coe, LinearMap.mem_ker, vadd_eq_add]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [map_add, hw, add_zero]
  · intro h
    exact ⟨x - u, by rw [map_sub, h, sub_self], add_sub_cancel u x⟩

private lemma vadd_submodule_eq_of_map_eq {n : ℕ}
    {H : Submodule (ZMod 5) (Fin n → ZMod 5)}
    (π : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5) (hker : LinearMap.ker π = H)
    {u w : Fin n → ZMod 5} (huw : π u = π w) :
    u +ᵥ (H : Set (Fin n → ZMod 5)) = w +ᵥ (H : Set (Fin n → ZMod 5)) := by
  rw [← hker]
  ext x
  rw [mem_vadd_ker_iff_map_eq, mem_vadd_ker_iff_map_eq, huw]

private lemma ncard_subset_submodule_le_of_isSumFree {n : ℕ} (hn : 2 ≤ n)
    {H : Submodule (ZMod 5) (Fin n → ZMod 5)} (hH : Module.finrank (ZMod 5) H + 1 = n)
    {S : Set (Fin n → ZMod 5)} (hS_sf : S.IsSumFree) (hSH : S ⊆ (H : Set (Fin n → ZMod 5))) :
    S.ncard ≤ 2 * 5 ^ (n - 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ℓ := n - 1
  have hℓ : 1 ≤ ℓ := by omega
  have hdim : Module.finrank (ZMod 5) H = Module.finrank (ZMod 5) (Fin ℓ → ZMod 5) := by
    rw [Module.finrank_fin_fun]
    omega
  let eH : H ≃ₗ[ZMod 5] (Fin ℓ → ZMod 5) := LinearEquiv.ofFinrankEq H (Fin ℓ → ZMod 5) hdim
  let T : Set (Fin ℓ → ZMod 5) := eH '' {h : H | (h : Fin n → ZMod 5) ∈ S}
  have hT_sf : T.IsSumFree := by
    refine eH.toAddEquiv.isSumFree_image_iff.mpr ?_
    intro h₁ hh₁ h₂ hh₂ hh12
    exact hS_sf hh₁ hh₂ hh12
  have hT_mem : T ∈ SFSet (Fin ℓ → ZMod 5) 0 := hT_sf
  have hT_le : T.ncard ≤ 2 * 5 ^ (n - 2) := by
    have hsf := le_sfNumber hT_mem
    rw [sfNumber_zero hℓ] at hsf
    have hexp : ℓ - 1 = n - 2 := by omega
    rwa [hexp] at hsf
  have hS_eq : S.ncard = T.ncard := by
    rw [Set.ncard_image_of_injective _ eH.injective]
    let f : {h : H | (h : Fin n → ZMod 5) ∈ S} → S := fun h ↦ ⟨h.1.1, h.2⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, fun x ↦ ⟨⟨⟨x.1, hSH x.2⟩, x.2⟩, rfl⟩⟩
      rintro ⟨⟨x₁, hx₁⟩, hS₁⟩ ⟨⟨x₂, hx₂⟩, hS₂⟩ h
      simp only [f, Subtype.mk.injEq] at h
      subst h
      rfl
    rw [← Nat.card_coe_set_eq S,
      ← Nat.card_coe_set_eq {h : H | (h : Fin n → ZMod 5) ∈ S},
      Nat.card_congr (Equiv.ofBijective f hf_bij)]
  omega

private structure PlaneBasis (n : ℕ) (H : Submodule (ZMod 5) (Fin n → ZMod 5)) where
  π : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5
  hπ_surj : Function.Surjective π
  hπ_ker : LinearMap.ker π = H
  v : Fin n → ZMod 5
  hv : π v = 1
  eH : H ≃ₗ[ZMod 5] (Fin (n - 1) → ZMod 5)
  projH : (Fin n → ZMod 5) →ₗ[ZMod 5] H
  hprojH : ∀ x, (projH x : Fin n → ZMod 5) = x - π x • v

private noncomputable def mkPlaneBasis {n : ℕ} (hn : 2 ≤ n)
    (H : Submodule (ZMod 5) (Fin n → ZMod 5)) (hH : Module.finrank (ZMod 5) H + 1 = n)
    (π : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5)
    (hπ_surj : Function.Surjective π) (hπ_ker : LinearMap.ker π = H) :
    PlaneBasis n H := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨v, hv⟩ := Classical.indefiniteDescription _ (hπ_surj 1)
  have hdim : Module.finrank (ZMod 5) H = Module.finrank (ZMod 5) (Fin (n - 1) → ZMod 5) := by
    rw [Module.finrank_fin_fun]
    omega
  let eH : H ≃ₗ[ZMod 5] (Fin (n - 1) → ZMod 5) :=
    LinearEquiv.ofFinrankEq H (Fin (n - 1) → ZMod 5) hdim
  let projH : (Fin n → ZMod 5) →ₗ[ZMod 5] H :=
    { toFun := fun x ↦ ⟨x - π x • v, hπ_ker ▸ LinearMap.mem_ker.mpr (by
        rw [map_sub, map_smul, smul_eq_mul, hv, mul_one, sub_self])⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change (x + y) - π (x + y) • v = (x - π x • v) + (y - π y • v)
        rw [map_add, add_smul]
        abel)
      map_smul' := fun r x ↦ Subtype.ext (by
        change r • x - π (r • x) • v = r • (x - π x • v)
        rw [map_smul, smul_eq_mul, mul_smul, smul_sub]) }
  exact ⟨π, hπ_surj, hπ_ker, v, hv, eH, projH, fun _ ↦ rfl⟩

private def PlaneBasis.ψ {n : ℕ} {H : Submodule (ZMod 5) (Fin n → ZMod 5)}
    (B : PlaneBasis n H) : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin (n - 1) → ZMod 5) :=
  B.eH.toLinearMap.comp B.projH

private lemma PlaneBasis.map_eq_of_mem_coset {n : ℕ} {H : Submodule (ZMod 5) (Fin n → ZMod 5)}
    (B : PlaneBasis n H) {c : ZMod 5} {x : Fin n → ZMod 5}
    (hx : x ∈ (c • B.v) +ᵥ (H : Set (Fin n → ZMod 5))) : B.π x = c := by
  have h1 := (mem_vadd_ker_iff_map_eq B.π (c • B.v) x).mp (B.hπ_ker.symm ▸ hx)
  rw [map_smul, smul_eq_mul, B.hv, mul_one] at h1
  exact h1

private lemma PlaneBasis.ncard_image_ψ_of_subset_coset {n : ℕ}
    {H : Submodule (ZMod 5) (Fin n → ZMod 5)} (B : PlaneBasis n H)
    {c : ZMod 5} {S : Set (Fin n → ZMod 5)}
    (hS : S ⊆ (c • B.v) +ᵥ (H : Set (Fin n → ZMod 5))) :
    (B.ψ '' S).ncard = S.ncard := by
  let f : S → (B.ψ '' S) := fun x ↦ ⟨B.ψ x.1, x.1, x.2, rfl⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x y h ↦ Subtype.ext ?_, fun ⟨y, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
    have hproj : B.projH x.1 = B.projH y.1 := B.eH.injective (Subtype.ext_iff.mp h)
    have hval := congrArg Subtype.val hproj
    rw [B.hprojH x.1, B.hprojH y.1, B.map_eq_of_mem_coset (hS x.2),
      B.map_eq_of_mem_coset (hS y.2)] at hval
    exact sub_left_injective hval
  rw [← Nat.card_coe_set_eq (B.ψ '' S), ← Nat.card_coe_set_eq S,
    Nat.card_congr (Equiv.ofBijective f hf_bij)]

private lemma PlaneBasis.disjoint_add_image_ψ {n : ℕ}
    {H : Submodule (ZMod 5) (Fin n → ZMod 5)} (B : PlaneBasis n H)
    {A S₁ S₂ S₃ : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (h₁A : S₁ ⊆ A) (h₂A : S₂ ⊆ A) (h₃A : S₃ ⊆ A)
    {μ ν lam : ZMod 5} (hsum : μ + ν = lam)
    (h₁ : S₁ ⊆ (μ • B.v) +ᵥ (H : Set (Fin n → ZMod 5)))
    (h₂ : S₂ ⊆ (ν • B.v) +ᵥ (H : Set (Fin n → ZMod 5)))
    (h₃ : S₃ ⊆ (lam • B.v) +ᵥ (H : Set (Fin n → ZMod 5))) :
    Disjoint (B.ψ '' S₁ + B.ψ '' S₂) (B.ψ '' S₃) := by
  rw [Set.disjoint_left]
  rintro w ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩ ⟨x₃, hx₃, hx₃_eq⟩
  have hψ_eq : B.ψ (x₁ + x₂) = B.ψ x₃ := by
    rw [map_add]
    exact hx₃_eq.symm
  have hproj_eq : B.projH (x₁ + x₂) = B.projH x₃ := B.eH.injective hψ_eq
  have hval := congrArg Subtype.val hproj_eq
  rw [B.hprojH (x₁ + x₂), B.hprojH x₃, map_add, B.map_eq_of_mem_coset (h₁ hx₁),
    B.map_eq_of_mem_coset (h₂ hx₂), B.map_eq_of_mem_coset (h₃ hx₃), hsum] at hval
  exact hA (h₁A hx₁) (h₂A hx₂) ((sub_left_injective hval) ▸ h₃A hx₃)

private def PlaneBasis.lift {n : ℕ} {H : Submodule (ZMod 5) (Fin n → ZMod 5)}
    (B : PlaneBasis n H) (φ : (Fin (n - 1) → ZMod 5) →ₗ[ZMod 5] ZMod 5) :
    (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5) where
  toFun x := vec2 (φ (B.ψ x)) (B.π x)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [map_add]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [map_smul]

private lemma PlaneBasis.lift_surjective {n : ℕ} {H : Submodule (ZMod 5) (Fin n → ZMod 5)}
    (B : PlaneBasis n H) {φ : (Fin (n - 1) → ZMod 5) →ₗ[ZMod 5] ZMod 5}
    (hφ : Function.Surjective φ) :
    Function.Surjective (B.lift φ) := by
  intro P
  obtain ⟨u, hu⟩ := hφ (P 0)
  let x : Fin n → ZMod 5 := (B.eH.symm u : Fin n → ZMod 5) + (P 1) • B.v
  have hmemH : (B.eH.symm u : Fin n → ZMod 5) ∈ LinearMap.ker B.π :=
    B.hπ_ker.symm ▸ (B.eH.symm u).2
  have hπx : B.π x = P 1 := by
    simp [x, map_add, map_smul, LinearMap.mem_ker.mp hmemH, B.hv]
  have hprojx : B.projH x = B.eH.symm u := by
    apply Subtype.ext
    rw [B.hprojH x, hπx]
    simp [x]
  have hψx : B.ψ x = u := by
    simp [PlaneBasis.ψ, hprojx]
  refine ⟨x, ?_⟩
  ext i
  fin_cases i
  · simp [PlaneBasis.lift, hψx, hu]
  · simp [PlaneBasis.lift, hπx]

private lemma PlaneBasis.ncard_lift_image_of_subset_coset {n : ℕ}
    {H : Submodule (ZMod 5) (Fin n → ZMod 5)} (B : PlaneBasis n H)
    (φ : (Fin (n - 1) → ZMod 5) →ₗ[ZMod 5] ZMod 5)
    {c : ZMod 5} {S : Set (Fin n → ZMod 5)}
    (hS : S ⊆ (c • B.v) +ᵥ (H : Set (Fin n → ZMod 5))) :
    (B.lift φ '' S).ncard = (φ '' (B.ψ '' S)).ncard := by
  let g : ZMod 5 → Fin 2 → ZMod 5 := fun t ↦ vec2 t c
  have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ congr_fun h 0
  have himg : g '' (φ '' (B.ψ '' S)) = B.lift φ '' S := by
    ext P
    simp only [g, Set.mem_image]
    constructor
    · rintro ⟨t, ⟨u, ⟨x, hxS, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hxS, ?_⟩
      simp [PlaneBasis.lift, B.map_eq_of_mem_coset (hS hxS)]
    · rintro ⟨x, hxS, rfl⟩
      refine ⟨φ (B.ψ x), ⟨B.ψ x, ⟨x, hxS, rfl⟩, rfl⟩, ?_⟩
      simp [PlaneBasis.lift, B.map_eq_of_mem_coset (hS hxS)]
  rw [← himg, Set.ncard_image_of_injective _ hg_inj]

end ThreePlanesHelpers

/-! ### 4. Three Parallel Hyperplanes and Claim `clm:1204` -/

section ThreePlanes

private lemma isNormalSumFree_of_add_cosets {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (hcard : 28 * 5 ^ (n - 2) ≤ 5 * A.ncard)
    {H : Submodule (ZMod 5) (Fin n → ZMod 5)} (hH : Module.finrank (ZMod 5) H + 1 = n)
    (B : PlaneBasis n H) {μ ν lam : ZMod 5} (hsum : μ + ν = lam)
    (hsub : A ⊆ ((μ • B.v) +ᵥ (H : Set _)) ∪ ((ν • B.v) +ᵥ (H : Set _)) ∪
      ((lam • B.v) +ᵥ (H : Set _))) :
    IsNormalSumFree A := by
  have hcard_gt : 5 ^ (n - 1) < A.ncard := pow_pred_lt_of_twenty_eight_le hn hcard
  let S₁ : Set (Fin n → ZMod 5) := A ∩ ((μ • B.v) +ᵥ (H : Set _))
  let S₂ : Set (Fin n → ZMod 5) := A ∩ ((ν • B.v) +ᵥ (H : Set _))
  let S₃ : Set (Fin n → ZMod 5) := A ∩ ((lam • B.v) +ᵥ (H : Set _))
  by_cases hS₁ : ¬ S₁.Nonempty
  · rw [Set.not_nonempty_iff_eq_empty] at hS₁
    have hsub2 : A ⊆ ((ν • B.v) +ᵥ (H : Set _)) ∪ ((lam • B.v) +ᵥ (H : Set _)) := by
      intro x hx
      rcases hsub hx with (hx1 | hx2) | hx3
      · have hxS₁ : x ∈ S₁ := ⟨hx, hx1⟩
        rw [hS₁] at hxS₁
        exact False.elim hxS₁
      · exact Or.inl hx2
      · exact Or.inr hx3
    exact lem_2planes hn hA hcard_gt H hH (ν • B.v) (lam • B.v) hsub2
  · by_cases hS₂ : ¬ S₂.Nonempty
    · rw [Set.not_nonempty_iff_eq_empty] at hS₂
      have hsub2 : A ⊆ ((μ • B.v) +ᵥ (H : Set _)) ∪ ((lam • B.v) +ᵥ (H : Set _)) := by
        intro x hx
        rcases hsub hx with (hx1 | hx2) | hx3
        · exact Or.inl hx1
        · have hxS₂ : x ∈ S₂ := ⟨hx, hx2⟩
          rw [hS₂] at hxS₂
          exact False.elim hxS₂
        · exact Or.inr hx3
      exact lem_2planes hn hA hcard_gt H hH (μ • B.v) (lam • B.v) hsub2
    · by_cases hS₃ : ¬ S₃.Nonempty
      · rw [Set.not_nonempty_iff_eq_empty] at hS₃
        have hsub2 : A ⊆ ((μ • B.v) +ᵥ (H : Set _)) ∪ ((ν • B.v) +ᵥ (H : Set _)) := by
          intro x hx
          rcases hsub hx with (hx1 | hx2) | hx3
          · exact Or.inl hx1
          · exact Or.inr hx2
          · have hxS₃ : x ∈ S₃ := ⟨hx, hx3⟩
            rw [hS₃] at hxS₃
            exact False.elim hxS₃
        exact lem_2planes hn hA hcard_gt H hH (μ • B.v) (ν • B.v) hsub2
      · push Not at hS₁ hS₂ hS₃
        have hA_le : A.ncard ≤ S₁.ncard + S₂.ncard + S₃.ncard := by
          have hsubS : A ⊆ S₁ ∪ S₂ ∪ S₃ := fun x hx ↦ by
            rcases hsub hx with (hx1 | hx2) | hx3
            · exact Or.inl (Or.inl ⟨hx, hx1⟩)
            · exact Or.inl (Or.inr ⟨hx, hx2⟩)
            · exact Or.inr ⟨hx, hx3⟩
          calc A.ncard
              ≤ (S₁ ∪ S₂ ∪ S₃).ncard := Set.ncard_le_ncard hsubS (Set.toFinite _)
            _ ≤ (S₁ ∪ S₂).ncard + S₃.ncard := Set.ncard_union_le (S₁ ∪ S₂) S₃
            _ ≤ (S₁.ncard + S₂.ncard) + S₃.ncard :=
              Nat.add_le_add_right (Set.ncard_union_le S₁ S₂) _
        have hℓ : 1 ≤ n - 1 := by omega
        have hexp : (n - 1) - 1 = n - 2 := by omega
        have hdisj : Disjoint (B.ψ '' S₁ + B.ψ '' S₂) (B.ψ '' S₃) :=
          B.disjoint_add_image_ψ hA Set.inter_subset_left Set.inter_subset_left
            Set.inter_subset_left hsum Set.inter_subset_right Set.inter_subset_right
            Set.inter_subset_right
        have hc1 : (B.ψ '' S₁).ncard = S₁.ncard :=
          B.ncard_image_ψ_of_subset_coset Set.inter_subset_right
        have hc2 : (B.ψ '' S₂).ncard = S₂.ncard :=
          B.ncard_image_ψ_of_subset_coset Set.inter_subset_right
        have hc3 : (B.ψ '' S₃).ncard = S₃.ncard :=
          B.ncard_image_ψ_of_subset_coset Set.inter_subset_right
        have hsum_gt : 26 * 5 ^ ((n - 1) - 1) <
            5 * ((B.ψ '' S₁).ncard + (B.ψ '' S₂).ncard + (B.ψ '' S₃).ncard) := by
          have hpos : 0 < 5 ^ (n - 2) := by positivity
          rw [hexp, hc1, hc2, hc3]
          omega
        obtain ⟨φ, hφ_surj, hφ_eq⟩ := cor_1135_int hℓ (hS₁.image B.ψ) (hS₂.image B.ψ)
          (hS₃.image B.ψ) hdisj hsum_gt
        let Φ := B.lift φ
        have hΦ_surj : Function.Surjective Φ := B.lift_surjective hφ_surj
        have hΦA_le : (Φ '' A).ncard ≤ 6 := by
          have himg_sub : Φ '' A ⊆ (Φ '' S₁) ∪ (Φ '' S₂) ∪ (Φ '' S₃) := by
            rintro _ ⟨x, hx, rfl⟩
            rcases hsub hx with (hx1 | hx2) | hx3
            · exact Or.inl (Or.inl ⟨x, ⟨hx, hx1⟩, rfl⟩)
            · exact Or.inl (Or.inr ⟨x, ⟨hx, hx2⟩, rfl⟩)
            · exact Or.inr ⟨x, ⟨hx, hx3⟩, rfl⟩
          have hl1 : (Φ '' S₁).ncard = (φ '' (B.ψ '' S₁)).ncard :=
            B.ncard_lift_image_of_subset_coset φ Set.inter_subset_right
          have hl2 : (Φ '' S₂).ncard = (φ '' (B.ψ '' S₂)).ncard :=
            B.ncard_lift_image_of_subset_coset φ Set.inter_subset_right
          have hl3 : (Φ '' S₃).ncard = (φ '' (B.ψ '' S₃)).ncard :=
            B.ncard_lift_image_of_subset_coset φ Set.inter_subset_right
          calc (Φ '' A).ncard
              ≤ ((Φ '' S₁) ∪ (Φ '' S₂) ∪ (Φ '' S₃)).ncard :=
                Set.ncard_le_ncard himg_sub (Set.toFinite _)
            _ ≤ ((Φ '' S₁) ∪ (Φ '' S₂)).ncard + (Φ '' S₃).ncard :=
              Set.ncard_union_le _ _
            _ ≤ (Φ '' S₁).ncard + (Φ '' S₂).ncard + (Φ '' S₃).ncard :=
              Nat.add_le_add_right (Set.ncard_union_le _ _) _
            _ = (φ '' (B.ψ '' S₁)).ncard + (φ '' (B.ψ '' S₂)).ncard +
                (φ '' (B.ψ '' S₃)).ncard := by rw [hl1, hl2, hl3]
            _ = 6 := hφ_eq
        exact lem_62 hn hA hcard_gt Φ hΦ_surj hΦA_le

private lemma clm_1204 {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree) (hcardA : 5 ^ (n - 1) < A.ncard)
    {H : Submodule (ZMod 5) (Fin n → ZMod 5)} (B : PlaneBasis n H)
    (hsub : A ⊆ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _)) ∪
      (((1 : ZMod 5) • B.v) +ᵥ (H : Set _)) ∪ (((2 : ZMod 5) • B.v) +ᵥ (H : Set _)))
    (hA₀ : (A ∩ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _))).Nonempty)
    (hA₁ : (A ∩ (((1 : ZMod 5) • B.v) +ᵥ (H : Set _))).Nonempty)
    (hA₂ : (A ∩ (((2 : ZMod 5) • B.v) +ᵥ (H : Set _))).Nonempty)
    (h12 : 26 * 5 ^ (n - 2) <
      5 * (2 * (A ∩ (((1 : ZMod 5) • B.v) +ᵥ (H : Set _))).ncard +
        (A ∩ (((2 : ZMod 5) • B.v) +ᵥ (H : Set _))).ncard)) :
    IsNormalSumFree A := by
  let A₀ : Set (Fin n → ZMod 5) := A ∩ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _))
  let A₁ : Set (Fin n → ZMod 5) := A ∩ (((1 : ZMod 5) • B.v) +ᵥ (H : Set _))
  let A₂ : Set (Fin n → ZMod 5) := A ∩ (((2 : ZMod 5) • B.v) +ᵥ (H : Set _))
  have h12' : 26 * 5 ^ (n - 2) < 5 * (2 * A₁.ncard + A₂.ncard) := h12
  have hℓ : 1 ≤ n - 1 := by omega
  have hexp : (n - 1) - 1 = n - 2 := by omega
  have hsum112 : (1 : ZMod 5) + 1 = 2 := by decide
  have hdisj : Disjoint (B.ψ '' A₁ + B.ψ '' A₁) (B.ψ '' A₂) :=
    B.disjoint_add_image_ψ hA Set.inter_subset_left Set.inter_subset_left
      Set.inter_subset_left hsum112 Set.inter_subset_right Set.inter_subset_right
      Set.inter_subset_right
  have hc1 : (B.ψ '' A₁).ncard = A₁.ncard :=
    B.ncard_image_ψ_of_subset_coset Set.inter_subset_right
  have hc2 : (B.ψ '' A₂).ncard = A₂.ncard :=
    B.ncard_image_ψ_of_subset_coset Set.inter_subset_right
  have hsum_gt : 26 * 5 ^ ((n - 1) - 1) <
      5 * ((B.ψ '' A₁).ncard + (B.ψ '' A₁).ncard + (B.ψ '' A₂).ncard) := by
    rw [hexp, hc1, hc2, ← two_mul]
    exact h12'
  obtain ⟨φ, hφ_surj, hφ_eq⟩ := cor_1135_int hℓ (hA₁.image B.ψ) (hA₁.image B.ψ)
    (hA₂.image B.ψ) hdisj hsum_gt
  let Φ := B.lift φ
  have hΦ_surj : Function.Surjective Φ := B.lift_surjective hφ_surj
  have ha₁_pos : 0 < (Φ '' A₁).ncard := (hA₁.image Φ).ncard_pos (Set.toFinite _)
  have ha₂_pos : 0 < (Φ '' A₂).ncard := (hA₂.image Φ).ncard_pos (Set.toFinite _)
  have ha_sum : 2 * (Φ '' A₁).ncard + (Φ '' A₂).ncard = 6 := by
    have h1 : (Φ '' A₁).ncard = (φ '' (B.ψ '' A₁)).ncard :=
      B.ncard_lift_image_of_subset_coset φ Set.inter_subset_right
    have h2 : (Φ '' A₂).ncard = (φ '' (B.ψ '' A₂)).ncard :=
      B.ncard_lift_image_of_subset_coset φ Set.inter_subset_right
    have hφ_eq' : (φ '' (B.ψ '' A₁)).ncard + (φ '' (B.ψ '' A₁)).ncard +
        (φ '' (B.ψ '' A₂)).ncard = 6 := hφ_eq
    rw [← h1, ← h2] at hφ_eq'
    omega
  have hA₁_le : A₁.ncard ≤ (Φ '' A₁).ncard * 5 ^ (n - 2) :=
    ncard_le_ncard_image_mul_codim2 Φ hΦ_surj A₁
  have hA₂_le : A₂.ncard ≤ (Φ '' A₂).ncard * 5 ^ (n - 2) :=
    ncard_le_ncard_image_mul_codim2 Φ hΦ_surj A₂
  have hcases : ((Φ '' A₁).ncard = 2 ∧ (Φ '' A₂).ncard = 2) ∨
      ((Φ '' A₁).ncard = 1 ∧ (Φ '' A₂).ncard = 4) := by omega
  rcases hcases with ⟨ha₁_2, ha₂_2⟩ | ⟨ha₁_1, ha₂_4⟩
  · have hA₁_le2 : A₁.ncard ≤ 2 * 5 ^ (n - 2) := by simpa [ha₁_2] using hA₁_le
    let S : Set (Fin n → ZMod 5) := A₁ ∪ A₂
    have hSA : S ⊆ A := Set.union_subset Set.inter_subset_left Set.inter_subset_left
    have hdisj12 : Disjoint A₁ A₂ := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have h1 : B.π x = 1 := B.map_eq_of_mem_coset hx₁.2
      have h2 : B.π x = 2 := B.map_eq_of_mem_coset hx₂.2
      have h12_eq : (1 : ZMod 5) = 2 := h1.symm.trans h2
      revert h12_eq
      decide
    have hS_card : S.ncard = A₁.ncard + A₂.ncard :=
      Set.ncard_union_eq hdisj12 (Set.toFinite _) (Set.toFinite _)
    have hS_gt3 : 3 * 5 ^ (n - 2) < S.ncard := by omega
    have hS_gt4 : 4 * 5 ^ (n - 2) < 2 * S.ncard := by
      have hpos : 0 < 5 ^ (n - 2) := by positivity
      omega
    have hΦS_le4 : (Φ '' S).ncard ≤ 4 := by
      rw [Set.image_union]
      exact (Set.ncard_union_le _ _).trans (by omega)
    have h0_not : (0 : Fin 2 → ZMod 5) ∉ Φ '' A :=
      zero_notMem_image_of_subset hA hSA Φ hΦ_surj hΦS_le4 hS_gt4
    classical
    let If₁ : Finset (Fin 2 → ZMod 5) := (Set.toFinite (Φ '' A₁)).toFinset
    have hIf₁_coe : (If₁ : Set (Fin 2 → ZMod 5)) = Φ '' A₁ := Set.Finite.coe_toFinset _
    have hIf₁_card : If₁.card = 2 := by
      rw [← Set.ncard_coe_finset, hIf₁_coe]
      exact ha₁_2
    obtain ⟨P₁, P₂, hP₁₂, hIf₁_eq⟩ := Finset.card_eq_two.mp hIf₁_card
    have hP₁_in : P₁ ∈ Φ '' A₁ := by
      rw [← hIf₁_coe, hIf₁_eq]
      simp
    have hP₂_in : P₂ ∈ Φ '' A₁ := by
      rw [← hIf₁_coe, hIf₁_eq]
      simp
    have hP₁_1 : P₁ 1 = 1 := by
      obtain ⟨x, hx, rfl⟩ := hP₁_in
      exact B.map_eq_of_mem_coset hx.2
    have hP₂_1 : P₂ 1 = 1 := by
      obtain ⟨x, hx, rfl⟩ := hP₂_in
      exact B.map_eq_of_mem_coset hx.2
    have h0_ne : P₁ 0 ≠ P₂ 0 := fun h ↦ hP₁₂ (by
      ext i
      fin_cases i
      · exact h
      · exact hP₁_1.trans hP₂_1.symm)
    have hdiff12 : P₁ - P₂ ∉ Φ '' A :=
      (add_sub_notMem_image_of_subset hA hSA Φ hΦ_surj (by decide) hΦS_le4 hS_gt3
        (Set.image_mono Set.subset_union_left hP₁_in)
        (Set.image_mono Set.subset_union_left hP₂_in) hP₁₂).2
    have hdiff21 : P₂ - P₁ ∉ Φ '' A :=
      (add_sub_notMem_image_of_subset hA hSA Φ hΦ_surj (by decide) hΦS_le4 hS_gt3
        (Set.image_mono Set.subset_union_left hP₂_in)
        (Set.image_mono Set.subset_union_left hP₁_in) hP₁₂.symm).2
    let If₀ : Finset (Fin 2 → ZMod 5) := (Set.toFinite (Φ '' A₀)).toFinset
    have hIf₀_coe : (If₀ : Set (Fin 2 → ZMod 5)) = Φ '' A₀ := Set.Finite.coe_toFinset _
    let T₀ : Finset (ZMod 5) := If₀.image fun P ↦ P 0
    have hinj₀ : Set.InjOn (fun P : Fin 2 → ZMod 5 ↦ P 0) (If₀ : Set (Fin 2 → ZMod 5)) := by
      intro Q₁ hQ₁ Q₂ hQ₂ h0
      rw [hIf₀_coe] at hQ₁ hQ₂
      obtain ⟨x₁, hx₁, rfl⟩ := hQ₁
      obtain ⟨x₂, hx₂, rfl⟩ := hQ₂
      ext i
      fin_cases i
      · exact h0
      · exact (B.map_eq_of_mem_coset hx₁.2).trans (B.map_eq_of_mem_coset hx₂.2).symm
    have hT₀_card : T₀.card = (Φ '' A₀).ncard := by
      rw [Finset.card_image_of_injOn hinj₀, ← Set.ncard_coe_finset, hIf₀_coe]
    let forb : Finset (ZMod 5) := {0, P₁ 0 - P₂ 0, P₂ 0 - P₁ 0}
    have hforb_card : forb.card = 3 := zmod5_card_three_zero_diff (P₁ 0) (P₂ 0) h0_ne
    have hdisj_forb : Disjoint T₀ forb := by
      rw [Finset.disjoint_left]
      intro y hyT hyF
      rw [Finset.mem_image] at hyT
      obtain ⟨Q, hQ_If, rfl⟩ := hyT
      have hQ_mem : Q ∈ Φ '' A₀ := hIf₀_coe ▸ Finset.mem_coe.mpr hQ_If
      obtain ⟨x, hx₀, rfl⟩ := hQ_mem
      have hQx_1 : (Φ x) 1 = 0 := B.map_eq_of_mem_coset hx₀.2
      have hQx_in : Φ x ∈ Φ '' A := ⟨x, hx₀.1, rfl⟩
      simp only [forb, Finset.mem_insert, Finset.mem_singleton] at hyF
      rcases hyF with h0 | h12_eq | h21_eq
      · have hzero : Φ x = 0 := by
          ext i
          fin_cases i
          · exact h0
          · exact hQx_1
        exact h0_not (hzero ▸ hQx_in)
      · have heq : Φ x = P₁ - P₂ := by
          ext i
          fin_cases i
          · exact h12_eq
          · simp [hQx_1, hP₁_1, hP₂_1]
        exact hdiff12 (heq ▸ hQx_in)
      · have heq : Φ x = P₂ - P₁ := by
          ext i
          fin_cases i
          · exact h21_eq
          · simp [hQx_1, hP₁_1, hP₂_1]
        exact hdiff21 (heq ▸ hQx_in)
    have hunion_le : (T₀ ∪ forb).card ≤ 5 := by
      calc (T₀ ∪ forb).card
          ≤ (Finset.univ : Finset (ZMod 5)).card := Finset.card_le_univ _
        _ = 5 := ZMod.card 5
    rw [Finset.card_union_of_disjoint hdisj_forb, hT₀_card, hforb_card] at hunion_le
    have hΦA₀_le : (Φ '' A₀).ncard ≤ 2 := by omega
    have hΦA_le : (Φ '' A).ncard ≤ 6 := by
      have himg_sub : Φ '' A ⊆ (Φ '' A₀) ∪ (Φ '' A₁) ∪ (Φ '' A₂) := by
        rintro _ ⟨x, hx, rfl⟩
        rcases hsub hx with (hx0 | hx1) | hx2
        · exact Or.inl (Or.inl ⟨x, ⟨hx, hx0⟩, rfl⟩)
        · exact Or.inl (Or.inr ⟨x, ⟨hx, hx1⟩, rfl⟩)
        · exact Or.inr ⟨x, ⟨hx, hx2⟩, rfl⟩
      calc (Φ '' A).ncard
          ≤ ((Φ '' A₀) ∪ (Φ '' A₁) ∪ (Φ '' A₂)).ncard :=
            Set.ncard_le_ncard himg_sub (Set.toFinite _)
        _ ≤ ((Φ '' A₀) ∪ (Φ '' A₁)).ncard + (Φ '' A₂).ncard :=
          Set.ncard_union_le _ _
        _ ≤ (Φ '' A₀).ncard + (Φ '' A₁).ncard + (Φ '' A₂).ncard :=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
        _ ≤ 6 := by omega
    exact lem_62 hn hA hcardA Φ hΦ_surj hΦA_le
  · have hA₁_le1 : A₁.ncard ≤ 5 ^ (n - 2) := by simpa [ha₁_1] using hA₁_le
    have hA₂_gt3 : 3 * 5 ^ (n - 2) < A₂.ncard := by omega
    have hA₂_gt4 : 4 * 5 ^ (n - 2) < 2 * A₂.ncard := by
      have hpos : 0 < 5 ^ (n - 2) := by positivity
      omega
    have hΦA₂_le4 : (Φ '' A₂).ncard ≤ 4 := le_of_eq ha₂_4
    have h0_not : (0 : Fin 2 → ZMod 5) ∉ Φ '' A :=
      zero_notMem_image_of_subset hA Set.inter_subset_left Φ hΦ_surj hΦA₂_le4 hA₂_gt4
    classical
    let If₂ : Finset (Fin 2 → ZMod 5) := (Set.toFinite (Φ '' A₂)).toFinset
    have hIf₂_coe : (If₂ : Set (Fin 2 → ZMod 5)) = Φ '' A₂ := Set.Finite.coe_toFinset _
    let T₂ : Finset (ZMod 5) := If₂.image fun P ↦ P 0
    have hinj₂ : Set.InjOn (fun P : Fin 2 → ZMod 5 ↦ P 0) (If₂ : Set (Fin 2 → ZMod 5)) := by
      intro Q₁ hQ₁ Q₂ hQ₂ h0
      rw [hIf₂_coe] at hQ₁ hQ₂
      obtain ⟨x₁, hx₁, rfl⟩ := hQ₁
      obtain ⟨x₂, hx₂, rfl⟩ := hQ₂
      ext i
      fin_cases i
      · exact h0
      · exact (B.map_eq_of_mem_coset hx₁.2).trans (B.map_eq_of_mem_coset hx₂.2).symm
    have hT₂_card : T₂.card = 4 := by
      rw [Finset.card_image_of_injOn hinj₂, ← Set.ncard_coe_finset, hIf₂_coe]
      exact ha₂_4
    obtain ⟨x₀, hx₀⟩ := hA₀
    have hx₀_1 : (Φ x₀) 1 = 0 := B.map_eq_of_mem_coset hx₀.2
    have hx₀_in : Φ x₀ ∈ Φ '' A := ⟨x₀, hx₀.1, rfl⟩
    exfalso
    rcases zmod5_card_four_diff_eq_univ T₂ hT₂_card ((Φ x₀) 0) with
      h0 | ⟨a, ha, b, hb, hab, hsub_ab⟩
    · have hzero : Φ x₀ = 0 := by
        ext i
        fin_cases i
        · exact h0
        · exact hx₀_1
      exact h0_not (hzero ▸ hx₀_in)
    · rw [Finset.mem_image] at ha hb
      obtain ⟨Q₁, hQ₁_If, rfl⟩ := ha
      obtain ⟨Q₂, hQ₂_If, rfl⟩ := hb
      have hQ₁_mem : Q₁ ∈ Φ '' A₂ := hIf₂_coe ▸ Finset.mem_coe.mpr hQ₁_If
      have hQ₂_mem : Q₂ ∈ Φ '' A₂ := hIf₂_coe ▸ Finset.mem_coe.mpr hQ₂_If
      have hQ₁₂ : Q₁ ≠ Q₂ := fun h ↦ hab (congrArg (fun Q : Fin 2 → ZMod 5 ↦ Q 0) h)
      have hdiff := (add_sub_notMem_image_of_subset hA Set.inter_subset_left Φ hΦ_surj
        (by decide) hΦA₂_le4 hA₂_gt3 hQ₁_mem hQ₂_mem hQ₁₂).2
      obtain ⟨y₁, hy₁, rfl⟩ := hQ₁_mem
      obtain ⟨y₂, hy₂, rfl⟩ := hQ₂_mem
      have heq : Φ x₀ = Φ y₁ - Φ y₂ := by
        ext i
        fin_cases i
        · exact hsub_ab.symm
        · have hy₁_1 : (Φ y₁) 1 = 2 := B.map_eq_of_mem_coset hy₁.2
          have hy₂_1 : (Φ y₂) 1 = 2 := B.map_eq_of_mem_coset hy₂.2
          change (Φ x₀) 1 = (Φ y₁) 1 - (Φ y₂) 1
          rw [hx₀_1, hy₁_1, hy₂_1, sub_self]
      exact hdiff (heq ▸ hx₀_in)

private lemma isNormalSumFree_of_full_A0_case {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree) (hcardA : 5 ^ (n - 1) < A.ncard)
    {H : Submodule (ZMod 5) (Fin n → ZMod 5)} (B : PlaneBasis n H)
    (hsub : A ⊆ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _)) ∪
      (((1 : ZMod 5) • B.v) +ᵥ (H : Set _)) ∪ (((2 : ZMod 5) • B.v) +ᵥ (H : Set _)))
    (hA₀_eq : (A ∩ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _))).ncard = 2 * 5 ^ (n - 2))
    (Φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (hΦ_surj : Function.Surjective Φ)
    (hΦ_1 : ∀ x, (Φ x) 1 = B.π x)
    (hΦA₀ : (Φ '' (A ∩ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _)))).ncard = 2)
    (hΦA₂ : (Φ '' (A ∩ (((2 : ZMod 5) • B.v) +ᵥ (H : Set _)))).ncard = 2) :
    IsNormalSumFree A := by
  let A₀ : Set (Fin n → ZMod 5) := A ∩ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _))
  let A₁ : Set (Fin n → ZMod 5) := A ∩ (((1 : ZMod 5) • B.v) +ᵥ (H : Set _))
  let A₂ : Set (Fin n → ZMod 5) := A ∩ (((2 : ZMod 5) • B.v) +ᵥ (H : Set _))
  have hpos : 0 < 5 ^ (n - 2) := by positivity
  have hA₀_ne : A₀.Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    change (A ∩ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _))).ncard ≠ 0
    rw [hA₀_eq]
    omega
  obtain ⟨R₀, hR₀_in⟩ := hA₀_ne.image Φ
  have hpre_sub : Φ ⁻¹' {R₀} ⊆ A := by
    classical
    let If₀ : Finset (Fin 2 → ZMod 5) := (Set.toFinite (Φ '' A₀)).toFinset
    have hIf₀_coe : (If₀ : Set (Fin 2 → ZMod 5)) = Φ '' A₀ := Set.Finite.coe_toFinset _
    have hIf₀_card : If₀.card = 2 := by
      rw [← Set.ncard_coe_finset, hIf₀_coe]
      exact hΦA₀
    have hR₀_If : R₀ ∈ If₀ := (Set.Finite.mem_toFinset _).mpr hR₀_in
    have hsum : A₀.ncard = (fiberOf A₀ Φ R₀).ncard +
        ∑ R ∈ If₀.erase R₀, (fiberOf A₀ Φ R).ncard := by
      rw [ncard_eq_sum_ncard_fiberOf A₀ Φ If₀ hIf₀_coe]
      exact (Finset.add_sum_erase If₀ (fun R ↦ (fiberOf A₀ Φ R).ncard) hR₀_If).symm
    have herase_card : (If₀.erase R₀).card = 1 := by
      rw [Finset.card_erase_of_mem hR₀_If, hIf₀_card]
    have herase_le : ∑ R ∈ If₀.erase R₀, (fiberOf A₀ Φ R).ncard ≤ 5 ^ (n - 2) := by
      calc ∑ R ∈ If₀.erase R₀, (fiberOf A₀ Φ R).ncard
          ≤ ∑ _R ∈ If₀.erase R₀, 5 ^ (n - 2) :=
            Finset.sum_le_sum fun R _ ↦ ncard_fiberOf_le_codim2 Φ hΦ_surj A₀ R
        _ = (If₀.erase R₀).card * 5 ^ (n - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 5 ^ (n - 2) := by rw [herase_card, one_mul]
    have hA₀_eq' : A₀.ncard = 2 * 5 ^ (n - 2) := hA₀_eq
    have hfib_ge : 5 ^ (n - 2) ≤ (fiberOf A₀ Φ R₀).ncard := by omega
    have hpre_eq : fiberOf A₀ Φ R₀ = Φ ⁻¹' {R₀} := by
      refine Set.eq_of_subset_of_ncard_le (fiberOf_subset_preimage A₀ Φ R₀) ?_ (Set.toFinite _)
      rw [ncard_preimage_codim2 Φ hΦ_surj R₀]
      exact hfib_ge
    rw [← hpre_eq]
    exact (fiberOf_subset_left A₀ Φ R₀).trans Set.inter_subset_left
  classical
  let If₁ : Finset (Fin 2 → ZMod 5) := (Set.toFinite (Φ '' A₁)).toFinset
  have hIf₁_coe : (If₁ : Set (Fin 2 → ZMod 5)) = Φ '' A₁ := Set.Finite.coe_toFinset _
  let T₁ : Finset (ZMod 5) := If₁.image fun P ↦ P 0
  have hinj₁ : Set.InjOn (fun P : Fin 2 → ZMod 5 ↦ P 0) (If₁ : Set (Fin 2 → ZMod 5)) := by
    intro Q₁ hQ₁ Q₂ hQ₂ h0
    rw [hIf₁_coe] at hQ₁ hQ₂
    obtain ⟨x₁, hx₁, rfl⟩ := hQ₁
    obtain ⟨x₂, hx₂, rfl⟩ := hQ₂
    ext i
    fin_cases i
    · exact h0
    · change (Φ x₁) 1 = (Φ x₂) 1
      rw [hΦ_1 x₁, hΦ_1 x₂, B.map_eq_of_mem_coset hx₁.2, B.map_eq_of_mem_coset hx₂.2]
  have hT₁_card : T₁.card = (Φ '' A₁).ncard := by
    rw [Finset.card_image_of_injOn hinj₁, ← Set.ncard_coe_finset, hIf₁_coe]
  have hR₀_1 : R₀ 1 = 0 := by
    obtain ⟨x₀, hx₀, rfl⟩ := hR₀_in
    rw [hΦ_1 x₀, B.map_eq_of_mem_coset hx₀.2]
  have hdisj_shift : Disjoint T₁ (T₁.image (· + R₀ 0)) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [Finset.mem_image] at hy₁ hy₂
    obtain ⟨Q₁, hQ₁_If, rfl⟩ := hy₁
    obtain ⟨z, hzT, hz_eq⟩ := hy₂
    rw [Finset.mem_image] at hzT
    obtain ⟨Q₂, hQ₂_If, rfl⟩ := hzT
    have hQ₁_mem : Q₁ ∈ Φ '' A₁ := hIf₁_coe ▸ Finset.mem_coe.mpr hQ₁_If
    have hQ₂_mem : Q₂ ∈ Φ '' A₁ := hIf₁_coe ▸ Finset.mem_coe.mpr hQ₂_If
    obtain ⟨x₁, hx₁, rfl⟩ := hQ₁_mem
    obtain ⟨x₂, hx₂, rfl⟩ := hQ₂_mem
    have hsumQ : Φ x₁ = Φ x₂ + R₀ := by
      ext i
      fin_cases i
      · exact hz_eq.symm
      · change (Φ x₁) 1 = (Φ x₂ + R₀) 1
        rw [Pi.add_apply, hΦ_1 x₁, hΦ_1 x₂, hR₀_1, add_zero,
          B.map_eq_of_mem_coset hx₁.2, B.map_eq_of_mem_coset hx₂.2]
    have hdiff_mem : x₁ - x₂ ∈ Φ ⁻¹' {R₀} := by
      change Φ (x₁ - x₂) = R₀
      rw [map_sub, hsumQ, add_sub_cancel_left]
    have hadd : (x₁ - x₂) + x₂ = x₁ := sub_add_cancel x₁ x₂
    have h1 : x₁ - x₂ ∈ A := hpre_sub hdiff_mem
    have h2 : (x₁ - x₂) + x₂ ∈ A := by rw [hadd]; exact hx₁.1
    exact hA h1 hx₂.1 h2
  have hshift_card : (T₁.image (· + R₀ 0)).card = T₁.card :=
    Finset.card_image_of_injective T₁ (add_left_injective (R₀ 0))
  have hunion_le : (T₁ ∪ T₁.image (· + R₀ 0)).card ≤ 5 := by
    calc (T₁ ∪ T₁.image (· + R₀ 0)).card
        ≤ (Finset.univ : Finset (ZMod 5)).card := Finset.card_le_univ _
      _ = 5 := ZMod.card 5
  rw [Finset.card_union_of_disjoint hdisj_shift, hshift_card, hT₁_card] at hunion_le
  have hΦA₁_le : (Φ '' A₁).ncard ≤ 2 := by omega
  have hΦA_le : (Φ '' A).ncard ≤ 6 := by
    have himg_sub : Φ '' A ⊆ (Φ '' A₀) ∪ (Φ '' A₁) ∪ (Φ '' A₂) := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hsub hx with (hx0 | hx1) | hx2
      · exact Or.inl (Or.inl ⟨x, ⟨hx, hx0⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨x, ⟨hx, hx1⟩, rfl⟩)
      · exact Or.inr ⟨x, ⟨hx, hx2⟩, rfl⟩
    have h0' : (Φ '' A₀).ncard = 2 := hΦA₀
    have h2' : (Φ '' A₂).ncard = 2 := hΦA₂
    calc (Φ '' A).ncard
        ≤ ((Φ '' A₀) ∪ (Φ '' A₁) ∪ (Φ '' A₂)).ncard :=
          Set.ncard_le_ncard himg_sub (Set.toFinite _)
      _ ≤ ((Φ '' A₀) ∪ (Φ '' A₁)).ncard + (Φ '' A₂).ncard :=
        Set.ncard_union_le _ _
      _ ≤ (Φ '' A₀).ncard + (Φ '' A₁).ncard + (Φ '' A₂).ncard :=
        Nat.add_le_add_right (Set.ncard_union_le _ _) _
      _ ≤ 6 := by omega
  exact lem_62 hn hA hcardA Φ hΦ_surj hΦA_le

private lemma isNormalSumFree_of_zero_one_two {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (hcard : 28 * 5 ^ (n - 2) ≤ 5 * A.ncard)
    {H : Submodule (ZMod 5) (Fin n → ZMod 5)} (hH : Module.finrank (ZMod 5) H + 1 = n)
    (B : PlaneBasis n H)
    (hsub : A ⊆ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _)) ∪
      (((1 : ZMod 5) • B.v) +ᵥ (H : Set _)) ∪ (((2 : ZMod 5) • B.v) +ᵥ (H : Set _))) :
    IsNormalSumFree A := by
  have hpos : 0 < 5 ^ (n - 2) := by positivity
  have hcard_gt : 5 ^ (n - 1) < A.ncard := pow_pred_lt_of_twenty_eight_le hn hcard
  let A₀ : Set (Fin n → ZMod 5) := A ∩ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _))
  let A₁ : Set (Fin n → ZMod 5) := A ∩ (((1 : ZMod 5) • B.v) +ᵥ (H : Set _))
  let A₂ : Set (Fin n → ZMod 5) := A ∩ (((2 : ZMod 5) • B.v) +ᵥ (H : Set _))
  by_cases hA₀ : ¬ A₀.Nonempty
  · rw [Set.not_nonempty_iff_eq_empty] at hA₀
    have hsub2 : A ⊆ (((1 : ZMod 5) • B.v) +ᵥ (H : Set _)) ∪
        (((2 : ZMod 5) • B.v) +ᵥ (H : Set _)) := by
      intro x hx
      rcases hsub hx with (hx0 | hx1) | hx2
      · have hxA₀ : x ∈ A₀ := ⟨hx, hx0⟩
        rw [hA₀] at hxA₀
        exact False.elim hxA₀
      · exact Or.inl hx1
      · exact Or.inr hx2
    exact lem_2planes hn hA hcard_gt H hH ((1 : ZMod 5) • B.v) ((2 : ZMod 5) • B.v) hsub2
  · by_cases hA₁ : ¬ A₁.Nonempty
    · rw [Set.not_nonempty_iff_eq_empty] at hA₁
      have hsub2 : A ⊆ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _)) ∪
          (((2 : ZMod 5) • B.v) +ᵥ (H : Set _)) := by
        intro x hx
        rcases hsub hx with (hx0 | hx1) | hx2
        · exact Or.inl hx0
        · have hxA₁ : x ∈ A₁ := ⟨hx, hx1⟩
          rw [hA₁] at hxA₁
          exact False.elim hxA₁
        · exact Or.inr hx2
      exact lem_2planes hn hA hcard_gt H hH ((0 : ZMod 5) • B.v) ((2 : ZMod 5) • B.v) hsub2
    · by_cases hA₂ : ¬ A₂.Nonempty
      · rw [Set.not_nonempty_iff_eq_empty] at hA₂
        have hsub2 : A ⊆ (((0 : ZMod 5) • B.v) +ᵥ (H : Set _)) ∪
            (((1 : ZMod 5) • B.v) +ᵥ (H : Set _)) := by
          intro x hx
          rcases hsub hx with (hx0 | hx1) | hx2
          · exact Or.inl hx0
          · exact Or.inr hx1
          · have hxA₂ : x ∈ A₂ := ⟨hx, hx2⟩
            rw [hA₂] at hxA₂
            exact False.elim hxA₂
        exact lem_2planes hn hA hcard_gt H hH ((0 : ZMod 5) • B.v) ((1 : ZMod 5) • B.v) hsub2
      · push Not at hA₀ hA₁ hA₂
        have hA₀_sf : A₀.IsSumFree := fun x hx y hy hxy ↦ hA hx.1 hy.1 hxy.1
        have hA₀_H : A₀ ⊆ (H : Set (Fin n → ZMod 5)) := fun x hx ↦ by
          simpa using hx.2
        have hA₀_le : A₀.ncard ≤ 2 * 5 ^ (n - 2) :=
          ncard_subset_submodule_le_of_isSumFree hn hH hA₀_sf hA₀_H
        have hA_le : A.ncard ≤ A₀.ncard + A₁.ncard + A₂.ncard := by
          have hsubA : A ⊆ A₀ ∪ A₁ ∪ A₂ := fun x hx ↦ by
            rcases hsub hx with (hx0 | hx1) | hx2
            · exact Or.inl (Or.inl ⟨hx, hx0⟩)
            · exact Or.inl (Or.inr ⟨hx, hx1⟩)
            · exact Or.inr ⟨hx, hx2⟩
          calc A.ncard
              ≤ (A₀ ∪ A₁ ∪ A₂).ncard := Set.ncard_le_ncard hsubA (Set.toFinite _)
            _ ≤ (A₀ ∪ A₁).ncard + A₂.ncard := Set.ncard_union_le _ _
            _ ≤ A₀.ncard + A₁.ncard + A₂.ncard :=
              Nat.add_le_add_right (Set.ncard_union_le _ _) _
        have hsplit : 26 * 5 ^ (n - 2) < 5 * (2 * A₁.ncard + A₂.ncard) ∨
            26 * 5 ^ (n - 2) < 5 * (A₀.ncard + 2 * A₂.ncard) := by
          omega
        rcases hsplit with h12 | h02
        · exact clm_1204 hn hA hcard_gt B hsub hA₀ hA₁ hA₂ h12
        · have hℓ : 1 ≤ n - 1 := by omega
          have hexp : (n - 1) - 1 = n - 2 := by omega
          have hsum022 : (0 : ZMod 5) + 2 = 2 := by decide
          have hdisj : Disjoint (B.ψ '' A₀ + B.ψ '' A₂) (B.ψ '' A₂) :=
            B.disjoint_add_image_ψ hA Set.inter_subset_left Set.inter_subset_left
              Set.inter_subset_left hsum022 Set.inter_subset_right Set.inter_subset_right
              Set.inter_subset_right
          have hc0 : (B.ψ '' A₀).ncard = A₀.ncard :=
            B.ncard_image_ψ_of_subset_coset Set.inter_subset_right
          have hc2 : (B.ψ '' A₂).ncard = A₂.ncard :=
            B.ncard_image_ψ_of_subset_coset Set.inter_subset_right
          have hsum_gt : 26 * 5 ^ ((n - 1) - 1) <
              5 * ((B.ψ '' A₀).ncard + (B.ψ '' A₂).ncard + (B.ψ '' A₂).ncard) := by
            rw [hexp, hc0, hc2]
            omega
          obtain ⟨φ, hφ_surj, hφ_eq⟩ := cor_1135_int hℓ (hA₀.image B.ψ) (hA₂.image B.ψ)
            (hA₂.image B.ψ) hdisj hsum_gt
          let Φ := B.lift φ
          have hΦ_surj : Function.Surjective Φ := B.lift_surjective hφ_surj
          have ha₀_pos : 0 < (Φ '' A₀).ncard := (hA₀.image Φ).ncard_pos (Set.toFinite _)
          have ha₂_pos : 0 < (Φ '' A₂).ncard := (hA₂.image Φ).ncard_pos (Set.toFinite _)
          have ha_sum : (Φ '' A₀).ncard + 2 * (Φ '' A₂).ncard = 6 := by
            have h0 : (Φ '' A₀).ncard = (φ '' (B.ψ '' A₀)).ncard :=
              B.ncard_lift_image_of_subset_coset φ Set.inter_subset_right
            have h2 : (Φ '' A₂).ncard = (φ '' (B.ψ '' A₂)).ncard :=
              B.ncard_lift_image_of_subset_coset φ Set.inter_subset_right
            have hφ_eq' : (φ '' (B.ψ '' A₀)).ncard + (φ '' (B.ψ '' A₂)).ncard +
                (φ '' (B.ψ '' A₂)).ncard = 6 := hφ_eq
            rw [← h0, ← h2] at hφ_eq'
            omega
          have hA₂_le : A₂.ncard ≤ (Φ '' A₂).ncard * 5 ^ (n - 2) :=
            ncard_le_ncard_image_mul_codim2 Φ hΦ_surj A₂
          have hcases : ((Φ '' A₀).ncard = 2 ∧ (Φ '' A₂).ncard = 2) ∨
              ((Φ '' A₀).ncard = 4 ∧ (Φ '' A₂).ncard = 1) := by omega
          rcases hcases with ⟨ha₀_2, ha₂_2⟩ | ⟨_, ha₂_1⟩
          · have hA₂_le2 : A₂.ncard ≤ 2 * 5 ^ (n - 2) := by simpa [ha₂_2] using hA₂_le
            by_cases h12 : 26 * 5 ^ (n - 2) < 5 * (2 * A₁.ncard + A₂.ncard)
            · exact clm_1204 hn hA hcard_gt B hsub hA₀ hA₁ hA₂ h12
            · have hA₀_eq : A₀.ncard = 2 * 5 ^ (n - 2) := by omega
              exact isNormalSumFree_of_full_A0_case hn hA hcard_gt B hsub hA₀_eq Φ hΦ_surj
                (fun _ ↦ rfl) ha₀_2 ha₂_2
          · have hA₂_le1 : A₂.ncard ≤ 5 ^ (n - 2) := by simpa [ha₂_1] using hA₂_le
            omega

/-- **Three parallel hyperplanes (integer-scaled form)**: if a sum-free subset `A` of
`Fin n → ZMod 5` (`2 ≤ n`) satisfies `28 * 5 ^ (n - 2) ≤ 5 * A.ncard` and is contained in the
union of three parallel hyperplanes `v₁ +ᵥ H`, `v₂ +ᵥ H`, and `v₃ +ᵥ H`, then `A` is normal
(`IsNormalSumFree A`). -/
theorem lem_3planes_int {n : ℕ} (hn : 2 ≤ n) {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (hcard : 28 * 5 ^ (n - 2) ≤ 5 * A.ncard)
    (H : Submodule (ZMod 5) (Fin n → ZMod 5))
    (hH : Module.finrank (ZMod 5) H + 1 = n)
    (v₁ v₂ v₃ : Fin n → ZMod 5)
    (hsub : A ⊆ (v₁ +ᵥ (H : Set _)) ∪ (v₂ +ᵥ (H : Set _)) ∪ (v₃ +ᵥ (H : Set _))) :
    IsNormalSumFree A := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard_gt : 5 ^ (n - 1) < A.ncard := pow_pred_lt_of_twenty_eight_le hn hcard
  obtain ⟨π₀, hπ₀_surj, hπ₀_ker⟩ := exists_surjective_functional_ker_eq H hH
  by_cases h12 : π₀ v₁ = π₀ v₂
  · have hv12 := vadd_submodule_eq_of_map_eq π₀ hπ₀_ker h12
    have hsub2 : A ⊆ (v₂ +ᵥ (H : Set _)) ∪ (v₃ +ᵥ (H : Set _)) := by
      simpa [hv12, Set.union_assoc] using hsub
    exact lem_2planes hn hA hcard_gt H hH v₂ v₃ hsub2
  · by_cases h13 : π₀ v₁ = π₀ v₃
    · have hv13 := vadd_submodule_eq_of_map_eq π₀ hπ₀_ker h13
      have hsub2 : A ⊆ (v₂ +ᵥ (H : Set _)) ∪ (v₃ +ᵥ (H : Set _)) := by
        intro x hx
        rcases hsub hx with (hx1 | hx2) | hx3
        · exact Or.inr (hv13 ▸ hx1)
        · exact Or.inl hx2
        · exact Or.inr hx3
      exact lem_2planes hn hA hcard_gt H hH v₂ v₃ hsub2
    · by_cases h23 : π₀ v₂ = π₀ v₃
      · have hv23 := vadd_submodule_eq_of_map_eq π₀ hπ₀_ker h23
        have hsub2 : A ⊆ (v₁ +ᵥ (H : Set _)) ∪ (v₃ +ᵥ (H : Set _)) := by
          simpa [hv23, Set.union_assoc] using hsub
        exact lem_2planes hn hA hcard_gt H hH v₁ v₃ hsub2
      · obtain ⟨α, hα, hset⟩ :=
          zmod5_three_distinct_scale (π₀ v₁) (π₀ v₂) (π₀ v₃) h12 h13 h23
        let π : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5 := α • π₀
        have hπ_surj : Function.Surjective π := fun y ↦ by
          obtain ⟨x, hx⟩ := hπ₀_surj (α⁻¹ * y)
          exact ⟨x, by simp [π, hx, mul_inv_cancel_left₀ hα]⟩
        have hπ_ker : LinearMap.ker π = H := by
          rw [← hπ₀_ker]
          ext x
          simp [π, hα]
        let B := mkPlaneBasis hn H hH π hπ_surj hπ_ker
        have hsub_finset : ∀ c₁ c₂ c₃ : ZMod 5,
            ({π v₁, π v₂, π v₃} : Finset (ZMod 5)) = {c₁, c₂, c₃} →
            A ⊆ ((c₁ • B.v) +ᵥ (H : Set _)) ∪ ((c₂ • B.v) +ᵥ (H : Set _)) ∪
              ((c₃ • B.v) +ᵥ (H : Set _)) := by
          intro c₁ c₂ c₃ hfin x hx
          have hmem_fin : π x ∈ ({c₁, c₂, c₃} : Finset (ZMod 5)) := by
            rw [← hfin]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hsub hx with (hx1 | hx2) | hx3
            · exact Or.inl ((mem_vadd_ker_iff_map_eq π v₁ x).mp (hπ_ker.symm ▸ hx1))
            · exact Or.inr (Or.inl ((mem_vadd_ker_iff_map_eq π v₂ x).mp (hπ_ker.symm ▸ hx2)))
            · exact Or.inr (Or.inr ((mem_vadd_ker_iff_map_eq π v₃ x).mp (hπ_ker.symm ▸ hx3)))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_fin
          have hker_eq : ∀ c : ZMod 5,
              (x ∈ (c • B.v) +ᵥ (H : Set (Fin n → ZMod 5))) ↔ π x = c := fun c ↦ by
            have hH_set : (H : Set (Fin n → ZMod 5)) =
                (LinearMap.ker π : Set (Fin n → ZMod 5)) := by rw [hπ_ker]
            have hBv : π B.v = 1 := B.hv
            rw [hH_set, mem_vadd_ker_iff_map_eq, map_smul, smul_eq_mul, hBv, mul_one]
          rcases hmem_fin with rfl | rfl | rfl
          · exact Or.inl (Or.inl ((hker_eq _).mpr rfl))
          · exact Or.inl (Or.inr ((hker_eq _).mpr rfl))
          · exact Or.inr ((hker_eq _).mpr rfl)
        have hπ_vals : ({π v₁, π v₂, π v₃} : Finset (ZMod 5)) =
            {α * π₀ v₁, α * π₀ v₂, α * π₀ v₃} := rfl
        rw [← hπ_vals] at hset
        rcases hset with h123 | h014 | h012
        · exact isNormalSumFree_of_add_cosets hn hA hcard hH B zmod5_one_add_two
            (hsub_finset 1 2 3 h123)
        · have h140 : ({π v₁, π v₂, π v₃} : Finset (ZMod 5)) = {1, 4, 0} := by
            rw [h014]
            ext c
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
          exact isNormalSumFree_of_add_cosets hn hA hcard hH B zmod5_one_add_four
            (hsub_finset 1 4 0 h140)
        · exact isNormalSumFree_of_zero_one_two hn hA hcard hH B (hsub_finset 0 1 2 h012)

/-- **Three parallel hyperplanes**: if a sum-free subset `A` of `Fin n → ZMod 5` (`2 ≤ n`) has
cardinality at least `28 * (5 : ℝ) ^ ((n : ℤ) - 3)` and is contained in the union of three
parallel hyperplanes `v₁ +ᵥ H`, `v₂ +ᵥ H`, and `v₃ +ᵥ H`, then `A` is normal
(`IsNormalSumFree A`). -/
theorem lem_3planes {n : ℕ} (hn : 2 ≤ n) {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (hcard : 28 * (5 : ℝ) ^ ((n : ℤ) - 3) ≤ (A.ncard : ℝ))
    (H : Submodule (ZMod 5) (Fin n → ZMod 5))
    (hH : Module.finrank (ZMod 5) H + 1 = n)
    (v₁ v₂ v₃ : Fin n → ZMod 5)
    (hsub : A ⊆ (v₁ +ᵥ (H : Set _)) ∪ (v₂ +ᵥ (H : Set _)) ∪ (v₃ +ᵥ (H : Set _))) :
    IsNormalSumFree A := by
  have hmul : (28 * (5 : ℝ) ^ ((n : ℤ) - 3)) * 5 ≤ (A.ncard : ℝ) * 5 :=
    mul_le_mul_of_nonneg_right hcard (by norm_num)
  have h5 : (5 : ℝ) ≠ 0 := by norm_num
  have hlhs : (28 * (5 : ℝ) ^ ((n : ℤ) - 3)) * 5 = ((28 * 5 ^ (n - 2) : ℕ) : ℝ) := by
    calc (28 * (5 : ℝ) ^ ((n : ℤ) - 3)) * 5
        = 28 * ((5 : ℝ) ^ ((n : ℤ) - 3) * (5 : ℝ) ^ (1 : ℤ)) := by ring
      _ = 28 * (5 : ℝ) ^ (((n : ℤ) - 3) + 1) := by rw [← zpow_add₀ h5]
      _ = 28 * (5 : ℝ) ^ ((n - 2 : ℕ) : ℤ) := by
        congr 2
        omega
      _ = ((28 * 5 ^ (n - 2) : ℕ) : ℝ) := by
        push_cast
        rfl
  have hrhs : (A.ncard : ℝ) * 5 = ((5 * A.ncard : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hlhs, hrhs] at hmul
  have hcard_int : 28 * 5 ^ (n - 2) ≤ 5 * A.ncard := by exact_mod_cast hmul
  exact lem_3planes_int hn hA hcard_int H hH v₁ v₂ v₃ hsub

end ThreePlanes

end Papers.arxiv_2604_02894
