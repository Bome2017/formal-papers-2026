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
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Rat.Floor
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Kneser Coset Confinement and Two-Hyperplane Lemmas

This module formalizes the two-hyperplane normality criterion and the Kneser coset-covering
results from Section 5 of Christian Reiher and Sofia Zotova, *"Large sum-free sets in finite
vector spaces II"* (`arXiv:2604.02894`), under standard Lean axioms:

1. **Two parallel hyperplanes**: If a sum-free subset `A ⊆ (ZMod 5)^n` (`2 ≤ n`) has cardinality
   strictly greater than `5^(n - 1)` and is contained in the union of two parallel hyperplanes
   `v₁ + H` and `v₂ + H`, then `A` is normal (`lem_2planes`).
2. **Kneser coset covering**: If nonempty subsets `X, Y, Z ⊆ (ZMod 5)^ℓ` (`1 ≤ ℓ`) satisfy
   `Disjoint (X + Y) Z`, `|X| + |Y| > (25 - t) · 5^(ℓ - 2)`, and `|Z| > t · 5^(ℓ - 2)` for an
   integer `t`, then `¬ (5 ∣ t)` and there exists a linear hyperplane `K ≤ (ZMod 5)^ℓ` together
   with positive integers `a, b` satisfying `a + b + ⌈t / 5⌉ = 6` such that `X`, `Y`, `Z` are
   covered by `a`, `b`, `⌈t / 5⌉` translates of `K`, respectively (`lem_1419`, together with its
   integer-arithmetic form `lem_1419_int` and quotient-functional forms `lem_1419_linearMap` and
   `lem_1419_linearMap_int`).
3. **Linear functional covering**: If nonempty subsets `X, Y, Z ⊆ (ZMod 5)^ℓ` (`1 ≤ ℓ`) satisfy
   `Disjoint (X + Y) Z` and `|X| + |Y| + |Z| > 26 · 5^(ℓ - 2)`, then there exists a surjective
   linear functional `φ : (ZMod 5)^ℓ → ZMod 5` with `|φ(X)| + |φ(Y)| + |φ(Z)| = 6` (`cor_1135`
   and `cor_1135_int`).

## Main declarations

- `lem_2planes`: Normality of sum-free subsets of `(ZMod 5)^n` (`2 ≤ n`) of size `> 5^(n - 1)`
  covered by two parallel hyperplanes.
- `lem_1419_int`, `lem_1419`: Kneser coset-covering lemma for disjoint `(X + Y)` and `Z` in
  `(ZMod 5)^ℓ` (`1 ≤ ℓ`), in integer-scaled and real-power formulations.
- `lem_1419_linearMap_int`, `lem_1419_linearMap`: Quotient-functional variants yielding a
  surjective linear map `φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5` with image-cardinality bounds.
- `cor_1135_int`, `cor_1135`: Existence of a surjective linear functional
  `φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5` with
  `(φ '' X).ncard + (φ '' Y).ncard + (φ '' Z).ncard = 6` whenever `Disjoint (X + Y) Z` and
  `|X| + |Y| + |Z| > 26 · 5^(ℓ - 2)`.

## Source correspondence

- `VL-configurations.tex` (Section `\label{sec:kneser}`):
  - `\label{lem:2planes}`: `lem_2planes`
  - `\label{lem:1419}`: `lem_1419`, `lem_1419_int`, `lem_1419_linearMap`, `lem_1419_linearMap_int`
  - `\label{cor:1135}`: `cor_1135`, `cor_1135_int`

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2604_02894

/-! ### 1. Hyperplane and Coset Helpers -/

section HyperplaneHelpers

private lemma ncard_submodule_zmod5 {n : ℕ} (W : Submodule (ZMod 5) (Fin n → ZMod 5)) :
    (W : Set (Fin n → ZMod 5)).ncard = 5 ^ Module.finrank (ZMod 5) W := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← Nat.card_coe_set_eq]
  change Nat.card W = 5 ^ Module.finrank (ZMod 5) W
  rw [Module.natCard_eq_pow_finrank (K := ZMod 5), Nat.card_zmod]

private lemma ncard_vadd_submodule_zmod5 {n : ℕ}
    (W : Submodule (ZMod 5) (Fin n → ZMod 5)) (v : Fin n → ZMod 5) :
    (v +ᵥ (W : Set (Fin n → ZMod 5))).ncard = 5 ^ Module.finrank (ZMod 5) W := by
  change ((fun x ↦ v + x) '' (W : Set (Fin n → ZMod 5))).ncard = 5 ^ Module.finrank (ZMod 5) W
  rw [Set.ncard_image_of_injective _ (add_right_injective v), ncard_submodule_zmod5 W]

private lemma exists_surjective_linearMap_ker_eq {n : ℕ}
    (W : Submodule (ZMod 5) (Fin n → ZMod 5)) (hW : Module.finrank (ZMod 5) W + 1 = n) :
    ∃ φ : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5,
      Function.Surjective φ ∧ LinearMap.ker φ = W := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let V := Fin n → ZMod 5
  have hq_dim : Module.finrank (ZMod 5) (V ⧸ W) = 1 := by
    have h : Module.finrank (ZMod 5) (V ⧸ W) + Module.finrank (ZMod 5) W = n :=
      (Submodule.finrank_quotient_add_finrank W).trans
        (Module.finrank_fin_fun (ZMod 5) : Module.finrank (ZMod 5) V = n)
    omega
  have hq_dim' : Module.finrank (ZMod 5) (V ⧸ W) = Module.finrank (ZMod 5) (ZMod 5) :=
    hq_dim.trans (Module.finrank_self (ZMod 5)).symm
  let e : (V ⧸ W) ≃ₗ[ZMod 5] ZMod 5 := LinearEquiv.ofFinrankEq (V ⧸ W) (ZMod 5) hq_dim'
  let φ : V →ₗ[ZMod 5] ZMod 5 := e.toLinearMap.comp W.mkQ
  refine ⟨φ, e.surjective.comp (Submodule.mkQ_surjective W), ?_⟩
  ext v
  simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    EmbeddingLike.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero W

private lemma mem_vadd_ker_iff {n : ℕ} (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5)
    (v x : Fin n → ZMod 5) :
    x ∈ v +ᵥ (LinearMap.ker φ : Set (Fin n → ZMod 5)) ↔ φ x = φ v := by
  simp only [Set.mem_vadd_set, SetLike.mem_coe, LinearMap.mem_ker, vadd_eq_add]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [map_add, hw, add_zero]
  · intro h
    exact ⟨x - v, by rw [map_sub, h, sub_self], add_sub_cancel v x⟩

private lemma ncard_fiber_eq {n : ℕ} (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5)
    (hφ : Function.Surjective φ) (hker : Module.finrank (ZMod 5) (LinearMap.ker φ) + 1 = n)
    (c : ZMod 5) :
    {x : Fin n → ZMod 5 | φ x = c}.ncard = 5 ^ (n - 1) := by
  obtain ⟨u, rfl⟩ := hφ c
  have hset : {x : Fin n → ZMod 5 | φ x = φ u} =
      u +ᵥ (LinearMap.ker φ : Set (Fin n → ZMod 5)) := by
    ext x
    exact (mem_vadd_ker_iff φ u x).symm
  rw [hset, ncard_vadd_submodule_zmod5]
  congr 1
  omega

private lemma ncard_image_le_of_subset_biUnion_vadd {ℓ : ℕ}
    (φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5) (S : Set (Fin ℓ → ZMod 5))
    (T : Finset (Fin ℓ → ZMod 5))
    (hcov : S ⊆ ⋃ v ∈ T, v +ᵥ (LinearMap.ker φ : Set (Fin ℓ → ZMod 5))) :
    (φ '' S).ncard ≤ T.card := by
  have himg_sub : φ '' S ⊆ φ '' (T : Set (Fin ℓ → ZMod 5)) := by
    rintro y ⟨x, hxS, rfl⟩
    have hx_cov := hcov hxS
    simp only [Set.mem_iUnion, exists_prop] at hx_cov
    obtain ⟨v, hvT, hxv⟩ := hx_cov
    rw [mem_vadd_ker_iff] at hxv
    exact ⟨v, hvT, hxv.symm⟩
  exact (Set.ncard_le_ncard himg_sub (Set.toFinite _)).trans
    ((Set.ncard_image_le (Set.toFinite (T : Set (Fin ℓ → ZMod 5)))).trans_eq
      (Set.ncard_coe_finset T))

private lemma ncard_le_ncard_image_mul {ℓ : ℕ}
    (φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5) (hφ : Function.Surjective φ)
    (hker : Module.finrank (ZMod 5) (LinearMap.ker φ) + 1 = ℓ)
    (S : Set (Fin ℓ → ZMod 5)) :
    S.ncard ≤ (φ '' S).ncard * 5 ^ (ℓ - 1) := by
  classical
  let Sf : Finset (Fin ℓ → ZMod 5) := (Set.toFinite S).toFinset
  let If : Finset (ZMod 5) := Sf.image φ
  have hSf_coe : (Sf : Set (Fin ℓ → ZMod 5)) = S := (Set.toFinite S).coe_toFinset
  have hIf_coe : (If : Set (ZMod 5)) = φ '' S := by
    rw [Finset.coe_image, hSf_coe]
  have hsub : Sf ⊆ If.biUnion fun c ↦ Finset.univ.filter fun x ↦ φ x = c := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨φ x, Finset.mem_image_of_mem φ hx,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  have hcard_le : Sf.card ≤ ∑ c ∈ If, (Finset.univ.filter fun x ↦ φ x = c).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ c ∈ If, (Finset.univ.filter fun x ↦ φ x = c).card = 5 ^ (ℓ - 1) := by
    intro c _
    have hcoe : ((Finset.univ.filter fun x : Fin ℓ → ZMod 5 ↦ φ x = c : Finset _) :
        Set (Fin ℓ → ZMod 5)) = {x | φ x = c} := by
      ext x
      simp
    rw [← Set.ncard_coe_finset, hcoe]
    exact ncard_fiber_eq φ hφ hker c
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hcard_le
  have h1 : S.ncard = Sf.card := by rw [← hSf_coe, Set.ncard_coe_finset]
  have h2 : (φ '' S).ncard = If.card := by rw [← hIf_coe, Set.ncard_coe_finset]
  rw [h1, h2]
  exact hcard_le

end HyperplaneHelpers

/-! ### 2. Two Parallel Hyperplanes -/

section TwoPlanes

private lemma lem_2planes_contradiction_aux {n : ℕ} {A P Q R : Set (Fin n → ZMod 5)}
    (hA : A.IsSumFree) (hcard : 5 ^ (n - 1) < A.ncard)
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5) (hφ : Function.Surjective φ)
    (hker : Module.finrank (ZMod 5) (LinearMap.ker φ) + 1 = n)
    (hPA : P ⊆ A) (hQA : Q ⊆ A) (hRA : R ⊆ A)
    (hAQR : A ⊆ Q ∪ R) (hdisjQR : Disjoint Q R) (hPne : P.Nonempty)
    (c : ZMod 5) (hPQc : P + Q ⊆ {x | φ x = c}) (hRc : R ⊆ {x | φ x = c}) :
    False := by
  obtain ⟨p₀, hp₀⟩ := hPne
  have hQ_le : Q.ncard ≤ (P + Q).ncard := by
    have himg : (fun q ↦ p₀ + q) '' Q ⊆ P + Q := by
      rintro _ ⟨q, hq, rfl⟩
      exact Set.add_mem_add hp₀ hq
    rw [← Set.ncard_image_of_injective Q (add_right_injective p₀)]
    exact Set.ncard_le_ncard himg (Set.toFinite _)
  have hdisjPQR : Disjoint (P + Q) R := by
    rw [Set.disjoint_left]
    rintro z ⟨p, hp, q, hq, rfl⟩ hzR
    exact hA (hPA hp) (hQA hq) (hRA hzR)
  have hA_le : A.ncard ≤ Q.ncard + R.ncard := by
    have h1 := Set.ncard_le_ncard hAQR (Set.toFinite (Q ∪ R))
    rwa [Set.ncard_union_eq hdisjQR (Set.toFinite Q) (Set.toFinite R)] at h1
  have hPQR_le : (P + Q).ncard + R.ncard ≤ 5 ^ (n - 1) := by
    rw [← Set.ncard_union_eq hdisjPQR (Set.toFinite (P + Q)) (Set.toFinite R)]
    have h1 := Set.ncard_le_ncard (Set.union_subset hPQc hRc)
      (Set.toFinite {x : Fin n → ZMod 5 | φ x = c})
    rwa [ncard_fiber_eq φ hφ hker c] at h1
  omega

private lemma lem_2planes_normalized {n : ℕ} {A : Set (Fin n → ZMod 5)}
    (hA : A.IsSumFree) (hcard : 5 ^ (n - 1) < A.ncard)
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5) (hφ : Function.Surjective φ)
    (hker : Module.finrank (ZMod 5) (LinearMap.ker φ) + 1 = n)
    (μ : ZMod 5) (hμ : μ ≠ 1) (hmem : ∀ x ∈ A, φ x = 1 ∨ φ x = μ) :
    IsNormalSumFree A := by
  let B₁ : Set (Fin n → ZMod 5) := A ∩ {x | φ x = 1}
  let B₂ : Set (Fin n → ZMod 5) := A ∩ {x | φ x = μ}
  have hB₁A : B₁ ⊆ A := Set.inter_subset_left
  have hB₂A : B₂ ⊆ A := Set.inter_subset_left
  have hAB₁₂ : A ⊆ B₁ ∪ B₂ := fun x hx ↦
    (hmem x hx).elim (fun h1 ↦ Or.inl ⟨hx, h1⟩) (fun h2 ↦ Or.inr ⟨hx, h2⟩)
  have hdisj12 : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    exact hμ (h2.symm.trans h1)
  have hdisj21 : Disjoint B₂ B₁ := hdisj12.symm
  have hB₁_ne : B₁.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hA_sub : A ⊆ {x | φ x = μ} := fun x hx ↦ by
      rcases hAB₁₂ hx with hx1 | hx2
      · rw [h_empty] at hx1
        exact False.elim hx1
      · exact hx2.2
    have hle := Set.ncard_le_ncard hA_sub (Set.toFinite {x : Fin n → ZMod 5 | φ x = μ})
    rw [ncard_fiber_eq φ hφ hker μ] at hle
    omega
  have hB₂_ne : B₂.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hA_sub : A ⊆ {x | φ x = 1} := fun x hx ↦ by
      rcases hAB₁₂ hx with hx1 | hx2
      · exact hx1.2
      · rw [h_empty] at hx2
        exact False.elim hx2
    have hle := Set.ncard_le_ncard hA_sub (Set.toFinite {x : Fin n → ZMod 5 | φ x = 1})
    rw [ncard_fiber_eq φ hφ hker 1] at hle
    omega
  fin_cases μ
  · exfalso
    refine lem_2planes_contradiction_aux hA hcard φ hφ hker hB₁A hB₂A hB₁A
      (Set.union_comm B₁ B₂ ▸ hAB₁₂) hdisj21 hB₁_ne 1 ?_ Set.inter_subset_right
    rintro _ ⟨x, ⟨_, hx⟩, y, ⟨_, hy⟩, rfl⟩
    change φ (x + y) = 1
    rw [map_add, hx, hy]
    decide
  · exact (hμ rfl).elim
  · exfalso
    refine lem_2planes_contradiction_aux hA hcard φ hφ hker hB₁A hB₁A hB₂A
      hAB₁₂ hdisj12 hB₁_ne 2 ?_ Set.inter_subset_right
    rintro _ ⟨x, ⟨_, hx⟩, y, ⟨_, hy⟩, rfl⟩
    change φ (x + y) = 2
    rw [map_add, hx, hy]
    decide
  · exfalso
    refine lem_2planes_contradiction_aux hA hcard φ hφ hker hB₂A hB₂A hB₁A
      (Set.union_comm B₁ B₂ ▸ hAB₁₂) hdisj21 hB₂_ne 1 ?_ Set.inter_subset_right
    rintro _ ⟨x, ⟨_, hx⟩, y, ⟨_, hy⟩, rfl⟩
    change φ (x + y) = 1
    rw [map_add, hx, hy]
    decide
  · refine isNormalSumFree_iff_exists_linearMap.mpr ⟨φ, hφ, fun x hx ↦ ?_⟩
    rcases hmem x hx with h1 | h4
    · exact Or.inl h1
    · right
      rw [h4]
      rfl

/-- A sum-free subset `A` of `Fin n → ZMod 5` (`2 ≤ n`) of cardinality strictly greater than
`5 ^ (n - 1)` that is contained in the union of two parallel hyperplanes `v₁ +ᵥ H` and
`v₂ +ᵥ H` is normal (`IsNormalSumFree A`). -/
theorem lem_2planes {n : ℕ} (hn : 2 ≤ n) {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (hcard : 5 ^ (n - 1) < A.ncard) (H : Submodule (ZMod 5) (Fin n → ZMod 5))
    (hH : Module.finrank (ZMod 5) H + 1 = n) (v₁ v₂ : Fin n → ZMod 5)
    (hsub : A ⊆ (v₁ +ᵥ (H : Set _)) ∪ (v₂ +ᵥ (H : Set _))) : IsNormalSumFree A := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨π, hπ_surj, hπ_ker⟩ := exists_surjective_linearMap_ker_eq H hH
  have hpi_ne : π v₁ ≠ π v₂ := by
    intro hpi_eq
    have hA_sub : A ⊆ v₁ +ᵥ (H : Set (Fin n → ZMod 5)) := by
      intro x hx
      have h1 : x ∈ v₁ +ᵥ (LinearMap.ker π : Set (Fin n → ZMod 5)) := by
        rcases hsub hx with hx1 | hx2
        · exact hπ_ker.symm ▸ hx1
        · rw [mem_vadd_ker_iff, hpi_eq, ← mem_vadd_ker_iff]
          exact hπ_ker.symm ▸ hx2
      exact hπ_ker ▸ h1
    have hle := Set.ncard_le_ncard hA_sub (Set.toFinite _)
    rw [ncard_vadd_submodule_zmod5, show Module.finrank (ZMod 5) H = n - 1 by omega] at hle
    omega
  have hmem_pi : ∀ x ∈ A, π x = π v₁ ∨ π x = π v₂ := by
    intro x hx
    rcases hsub hx with hx1 | hx2
    · exact Or.inl ((mem_vadd_ker_iff π v₁ x).mp (hπ_ker.symm ▸ hx1))
    · exact Or.inr ((mem_vadd_ker_iff π v₂ x).mp (hπ_ker.symm ▸ hx2))
  have hscale : ∀ c : ZMod 5, c ≠ 0 →
      Function.Surjective (c • π) ∧
        Module.finrank (ZMod 5) (LinearMap.ker (c • π)) + 1 = n := by
    intro c hc
    refine ⟨fun y ↦ ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hπ_surj (c⁻¹ * y)
      exact ⟨x, by simp [hx, mul_inv_cancel_left₀ hc]⟩
    · have hker_eq : LinearMap.ker (c • π) = H := by
        rw [← hπ_ker]
        ext x
        simp [hc]
      rw [hker_eq]
      exact hH
  by_cases hv₁ : π v₁ = 0
  · have hv₂ : π v₂ ≠ 0 := fun h0 ↦ hpi_ne (hv₁.trans h0.symm)
    obtain ⟨hφ_surj, hφ_ker⟩ := hscale (π v₂)⁻¹ (inv_ne_zero hv₂)
    refine lem_2planes_normalized hA hcard ((π v₂)⁻¹ • π) hφ_surj hφ_ker 0
      (by norm_num) fun x hx ↦ ?_
    rcases hmem_pi x hx with h1 | h2
    · right
      rw [LinearMap.smul_apply, smul_eq_mul, h1, hv₁, mul_zero]
    · left
      rw [LinearMap.smul_apply, smul_eq_mul, h2, inv_mul_cancel₀ hv₂]
  · obtain ⟨hφ_surj, hφ_ker⟩ := hscale (π v₁)⁻¹ (inv_ne_zero hv₁)
    refine lem_2planes_normalized hA hcard ((π v₁)⁻¹ • π) hφ_surj hφ_ker ((π v₁)⁻¹ * π v₂)
      (fun h1 ↦ hpi_ne (by calc π v₁ = π v₁ * 1 := (mul_one _).symm
        _ = π v₁ * ((π v₁)⁻¹ * π v₂) := by rw [h1]
        _ = π v₂ := mul_inv_cancel_left₀ hv₁ _)) fun x hx ↦ ?_
    rcases hmem_pi x hx with h1 | h2
    · left
      rw [LinearMap.smul_apply, smul_eq_mul, h1, inv_mul_cancel₀ hv₁]
    · right
      rw [LinearMap.smul_apply, smul_eq_mul, h2]

end TwoPlanes

/-! ### 3. Kneser Coset Covering and Linear Functional Covering -/

section KneserCosetCovering

private lemma exists_finset_cover_vadd {V : Type*} [AddCommGroup V]
    (H : AddSubgroup V) [DecidableEq (V ⧸ H)] (S : Finset V) :
    ∃ T : Finset V, T.card = (S.image (QuotientAddGroup.mk' H)).card ∧
      (S : Set V) ⊆ ⋃ v ∈ T, v +ᵥ (H : Set V) := by
  classical
  let π := QuotientAddGroup.mk' H
  let s : V ⧸ H → V := Function.surjInv (QuotientAddGroup.mk'_surjective H)
  have hs : ∀ q, π (s q) = q := Function.surjInv_eq (QuotientAddGroup.mk'_surjective H)
  have hs_inj : Function.Injective s := Function.LeftInverse.injective hs
  refine ⟨(S.image π).image s, Finset.card_image_of_injective _ hs_inj, ?_⟩
  intro x hx
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨s (π x),
    Finset.mem_coe.mpr (Finset.mem_image_of_mem s (Finset.mem_image_of_mem π hx)), ?_⟩
  rw [Set.mem_vadd_set]
  refine ⟨x - s (π x), ?_, add_sub_cancel (s (π x)) x⟩
  rw [SetLike.mem_coe, ← QuotientAddGroup.eq_zero_iff]
  change π (x - s (π x)) = 0
  rw [map_sub, hs, sub_self]

private lemma real_zpow_five_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (5 : ℝ) ^ ((ℓ : ℤ) - 2) * 5 = ((5 ^ (ℓ - 1) : ℕ) : ℝ) := by
  have h5 : (5 : ℝ) ≠ 0 := by norm_num
  calc (5 : ℝ) ^ ((ℓ : ℤ) - 2) * 5
      = (5 : ℝ) ^ ((ℓ : ℤ) - 2) * (5 : ℝ) ^ (1 : ℤ) := by simp
    _ = (5 : ℝ) ^ (((ℓ : ℤ) - 2) + 1) := (zpow_add₀ h5 _ _).symm
    _ = (5 : ℝ) ^ ((ℓ - 1 : ℕ) : ℤ) := by
      congr 1
      omega
    _ = ((5 ^ (ℓ - 1) : ℕ) : ℝ) := by simp

private lemma int_lt_of_real_zpow_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : ℤ) (N : ℕ)
    (h : (c : ℝ) * (5 : ℝ) ^ ((ℓ : ℤ) - 2) < (N : ℝ)) :
    c * (5 ^ (ℓ - 1) : ℤ) < 5 * (N : ℤ) := by
  have hmul : ((c : ℝ) * (5 : ℝ) ^ ((ℓ : ℤ) - 2)) * 5 < (N : ℝ) * 5 :=
    mul_lt_mul_of_pos_right h (by norm_num)
  have hlhs : ((c : ℝ) * (5 : ℝ) ^ ((ℓ : ℤ) - 2)) * 5 =
      ((c * (5 ^ (ℓ - 1) : ℤ) : ℤ) : ℝ) := by
    rw [mul_assoc, real_zpow_five_mul hℓ]
    push_cast
    rfl
  have hrhs : (N : ℝ) * 5 = ((5 * (N : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hlhs, hrhs] at hmul
  exact_mod_cast hmul

/-- Integer-arithmetic form of Kneser's coset-covering lemma: if nonempty subsets
`X, Y, Z ⊆ Fin ℓ → ZMod 5` (`1 ≤ ℓ`) satisfy `Disjoint (X + Y) Z`,
`(25 - t) * 5 ^ (ℓ - 1) < 5 * (X.ncard + Y.ncard)`, and `t * 5 ^ (ℓ - 1) < 5 * Z.ncard` for an
integer `t`, then `¬ (5 ∣ t)` and there exists a hyperplane `K` together with positive integers
`a, b` satisfying `a + b + ⌈t / 5⌉ = 6` such that `X, Y, Z` are covered by `a`, `b`, `⌈t / 5⌉`
translates of `K`, respectively. -/
theorem lem_1419_int {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X Y Z : Set (Fin ℓ → ZMod 5)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hdisj : Disjoint (X + Y) Z) (t : ℤ)
    (hXY : ((25 - t : ℤ) * (5 ^ (ℓ - 1) : ℤ)) < 5 * ((X.ncard + Y.ncard : ℕ) : ℤ))
    (hZ_card : t * (5 ^ (ℓ - 1) : ℤ) < 5 * ((Z.ncard : ℕ) : ℤ)) :
    ¬ (5 ∣ t) ∧
      ∃ (K : Submodule (ZMod 5) (Fin ℓ → ZMod 5)) (a b : ℕ),
        Module.finrank (ZMod 5) K + 1 = ℓ ∧ 0 < a ∧ 0 < b ∧
        (a : ℤ) + (b : ℤ) + Int.ceil ((t : ℚ) / 5) = 6 ∧
        (∃ SX : Finset (Fin ℓ → ZMod 5),
          SX.card = a ∧ X ⊆ ⋃ v ∈ SX, v +ᵥ (K : Set _)) ∧
        (∃ SY : Finset (Fin ℓ → ZMod 5),
          SY.card = b ∧ Y ⊆ ⋃ v ∈ SY, v +ᵥ (K : Set _)) ∧
        (∃ SZ : Finset (Fin ℓ → ZMod 5),
          (SZ.card : ℤ) = Int.ceil ((t : ℚ) / 5) ∧ Z ⊆ ⋃ v ∈ SZ, v +ᵥ (K : Set _)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  classical
  let V := Fin ℓ → ZMod 5
  let Xf : Finset V := (Set.toFinite X).toFinset
  let Yf : Finset V := (Set.toFinite Y).toFinset
  let Zf : Finset V := (Set.toFinite Z).toFinset
  have hXf_coe : (Xf : Set V) = X := (Set.toFinite X).coe_toFinset
  have hYf_coe : (Yf : Set V) = Y := (Set.toFinite Y).coe_toFinset
  have hZf_coe : (Zf : Set V) = Z := (Set.toFinite Z).coe_toFinset
  have hXf_ne : Xf.Nonempty := (Set.toFinite X).toFinset_nonempty.mpr hX
  have hYf_ne : Yf.Nonempty := (Set.toFinite Y).toFinset_nonempty.mpr hY
  have hZf_ne : Zf.Nonempty := (Set.toFinite Z).toFinset_nonempty.mpr hZ
  have hXYf_ne : (Xf + Yf).Nonempty := hXf_ne.add hYf_ne
  let Kf : Finset V := (Xf + Yf).addStabilizer
  let K_sub : AddSubgroup V := AddAction.stabilizer V (Xf + Yf)
  let K : Submodule (ZMod 5) V := AddSubgroup.toZModSubmodule 5 K_sub
  have hK_mem : ∀ g : V, g ∈ Kf ↔ g ∈ K_sub :=
    fun _ ↦ Finset.mem_addStabilizer_iff_mem_stabilizer hXYf_ne
  have hK_coe : (Kf : Set V) = (K : Set V) := by
    ext g
    exact hK_mem g
  have hKf_pos : 0 < Kf.card := Finset.card_addStabilizer_pos hXYf_ne
  have hKf_card : Kf.card = 5 ^ Module.finrank (ZMod 5) K := by
    rw [← Set.ncard_coe_finset, hK_coe, ncard_submodule_zmod5]
  have hdisj_f : Disjoint (Xf + Yf) Zf := by
    rw [← Finset.disjoint_coe, Finset.coe_add, hXf_coe, hYf_coe, hZf_coe]
    exact hdisj
  have hdisj_ZK : Disjoint (Xf + Yf) (Zf + Kf) := by
    rw [Finset.disjoint_left]
    intro w hwXY hwZK
    obtain ⟨z, hz, k, hk, rfl⟩ := Finset.mem_add.mp hwZK
    have hnk : -k ∈ Kf := Finset.neg_mem_addStabilizer hXYf_ne hk
    have hz_in : z ∈ (Xf + Yf) + Kf :=
      Finset.mem_add.mpr ⟨z + k, hwXY, -k, hnk, add_neg_cancel_right z k⟩
    rw [Finset.add_addStabilizer_eq_self hXYf_ne] at hz_in
    exact Finset.disjoint_left.mp hdisj_f hz_in hz
  have hsum_disj : (Xf + Yf).card + (Zf + Kf).card ≤ 5 ^ ℓ := by
    rw [← Finset.card_union_of_disjoint hdisj_ZK]
    have hle : ((Xf + Yf) ∪ (Zf + Kf)).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
    exact hle
  have hkneser : (Xf + Kf).card + (Yf + Kf).card ≤ (Xf + Yf).card + Kf.card :=
    Finset.card_add_stabilizer_add_le hXf_ne hYf_ne
  have htotal_le : (Xf + Kf).card + (Yf + Kf).card + (Zf + Kf).card ≤ 5 ^ ℓ + Kf.card := by
    omega
  let π : V →+ V ⧸ K_sub := QuotientAddGroup.mk' K_sub
  let a : ℕ := (Xf.image π).card
  let b : ℕ := (Yf.image π).card
  let c : ℕ := (Zf.image π).card
  have ha_pos : 0 < a := (hXf_ne.image π).card_pos
  have hb_pos : 0 < b := (hYf_ne.image π).card_pos
  have hXK_card : (Xf + Kf).card = a * Kf.card :=
    Finset.card_add_addSubgroup_eq_card_image_add_card K_sub hK_mem Xf
  have hYK_card : (Yf + Kf).card = b * Kf.card :=
    Finset.card_add_addSubgroup_eq_card_image_add_card K_sub hK_mem Yf
  have hZK_card : (Zf + Kf).card = c * Kf.card :=
    Finset.card_add_addSubgroup_eq_card_image_add_card K_sub hK_mem Zf
  have h0K : (0 : V) ∈ Kf := Finset.zero_mem_addStabilizer hXYf_ne
  have hX_le_aK : X.ncard ≤ a * Kf.card := by
    rw [← hXf_coe, Set.ncard_coe_finset, ← hXK_card]
    exact Finset.card_le_card fun x hx ↦ Finset.mem_add.mpr ⟨x, hx, 0, h0K, add_zero x⟩
  have hY_le_bK : Y.ncard ≤ b * Kf.card := by
    rw [← hYf_coe, Set.ncard_coe_finset, ← hYK_card]
    exact Finset.card_le_card fun y hy ↦ Finset.mem_add.mpr ⟨y, hy, 0, h0K, add_zero y⟩
  have hZ_le_cK : Z.ncard ≤ c * Kf.card := by
    rw [← hZf_coe, Set.ncard_coe_finset, ← hZK_card]
    exact Finset.card_le_card fun z hz ↦ Finset.mem_add.mpr ⟨z, hz, 0, h0K, add_zero z⟩
  let d : ℕ := Module.finrank (ZMod 5) K
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx⟩ := hXf_ne
    obtain ⟨y, hy⟩ := hYf_ne
    obtain ⟨z, hz⟩ := hZf_ne
    have hdiff_in : z - (x + y) ∈ (⊤ : Submodule (ZMod 5) V) := Submodule.mem_top
    rw [← htop] at hdiff_in
    have hdiff_Kf : z - (x + y) ∈ Kf := (hK_mem _).mpr hdiff_in
    have hz_in : z ∈ (Xf + Yf) + Kf :=
      Finset.mem_add.mpr ⟨x + y, Finset.add_mem_add hx hy, z - (x + y), hdiff_Kf,
        add_sub_cancel (x + y) z⟩
    rw [Finset.add_addStabilizer_eq_self hXYf_ne] at hz_in
    exact Finset.disjoint_left.mp hdisj_f hz_in hz
  have hd_le : d ≤ ℓ - 1 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hK_ne_top)
    have htop_dim : Module.finrank (ZMod 5) (⊤ : Submodule (ZMod 5) V) = ℓ := by
      rw [finrank_top]
      exact Module.finrank_fin_fun (ZMod 5)
    omega
  have hd_eq : d + 1 = ℓ := by
    by_contra hd_ne
    have hd_le2 : d ≤ ℓ - 2 := by omega
    let m : ℕ := 5 ^ (ℓ - 2 - d)
    have hpow1 : 5 ^ (ℓ - 1) = 5 * m * Kf.card := by
      rw [hKf_card]
      have hexp : ℓ - 1 = 1 + (ℓ - 2 - d) + d := by omega
      rw [hexp, pow_add, pow_add, pow_one]
    have hpow0 : 5 ^ ℓ = 25 * m * Kf.card := by
      have hexp : ℓ = (ℓ - 1) + 1 := by omega
      rw [hexp, pow_succ, hpow1]
      ring
    have habc_le : a + b + c ≤ 25 * m + 1 := by
      have h1 : (a + b + c) * Kf.card ≤ (25 * m + 1) * Kf.card := by
        calc (a + b + c) * Kf.card
            = a * Kf.card + b * Kf.card + c * Kf.card := by ring
          _ = (Xf + Kf).card + (Yf + Kf).card + (Zf + Kf).card := by
            rw [hXK_card, hYK_card, hZK_card]
          _ ≤ 5 ^ ℓ + Kf.card := htotal_le
          _ = (25 * m + 1) * Kf.card := by rw [hpow0]; ring
      exact Nat.le_of_mul_le_mul_right h1 hKf_pos
    have htm_lt_c : t * (m : ℤ) < (c : ℤ) := by
      have h1 : (5 * (Kf.card : ℤ)) * (t * (m : ℤ)) < (5 * (Kf.card : ℤ)) * (c : ℤ) := by
        calc (5 * (Kf.card : ℤ)) * (t * (m : ℤ))
            = t * ((5 * m * Kf.card : ℕ) : ℤ) := by push_cast; ring
          _ = t * (5 ^ (ℓ - 1) : ℤ) := by
            rw [← hpow1]
            push_cast
            rfl
          _ < 5 * ((Z.ncard : ℕ) : ℤ) := hZ_card
          _ ≤ 5 * ((c * Kf.card : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 5 hZ_le_cK
          _ = (5 * (Kf.card : ℤ)) * (c : ℤ) := by push_cast; ring
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    have hab_le_int : (a : ℤ) + (b : ℤ) ≤ (25 - t) * (m : ℤ) := by
      have habc_int : (a : ℤ) + (b : ℤ) + (c : ℤ) ≤ 25 * (m : ℤ) + 1 := by
        exact_mod_cast habc_le
      linarith
    have hXY_contra : 5 * ((X.ncard + Y.ncard : ℕ) : ℤ) ≤ (25 - t) * (5 ^ (ℓ - 1) : ℤ) := by
      calc 5 * ((X.ncard + Y.ncard : ℕ) : ℤ)
          ≤ 5 * ((a * Kf.card + b * Kf.card : ℕ) : ℤ) := by
            exact_mod_cast Nat.mul_le_mul_left 5 (Nat.add_le_add hX_le_aK hY_le_bK)
        _ = ((a : ℤ) + (b : ℤ)) * (5 * (Kf.card : ℤ)) := by push_cast; ring
        _ ≤ ((25 - t) * (m : ℤ)) * (5 * (Kf.card : ℤ)) :=
            mul_le_mul_of_nonneg_right hab_le_int (by positivity)
        _ = (25 - t) * ((5 * m * Kf.card : ℕ) : ℤ) := by push_cast; ring
        _ = (25 - t) * (5 ^ (ℓ - 1) : ℤ) := by
            rw [← hpow1]
            push_cast
            rfl
    omega
  have hd_sub : Module.finrank (ZMod 5) K = ℓ - 1 := by omega
  have hKf_pow : Kf.card = 5 ^ (ℓ - 1) := by
    rw [hKf_card, hd_sub]
  have hpow_succ : 5 ^ ℓ = 5 * Kf.card := by
    rw [hKf_pow]
    conv_lhs => rw [← Nat.sub_add_cancel hℓ, Nat.pow_succ']
  have habc_le6 : a + b + c ≤ 6 := by
    have h1 : (a + b + c) * Kf.card ≤ 6 * Kf.card := by
      calc (a + b + c) * Kf.card
          = a * Kf.card + b * Kf.card + c * Kf.card := by ring
        _ = (Xf + Kf).card + (Yf + Kf).card + (Zf + Kf).card := by
          rw [hXK_card, hYK_card, hZK_card]
        _ ≤ 5 ^ ℓ + Kf.card := htotal_le
        _ = 6 * Kf.card := by rw [hpow_succ]; ring
    exact Nat.le_of_mul_le_mul_right h1 hKf_pos
  have ht_lt_5c : t < 5 * (c : ℤ) := by
    have h1 : t * (Kf.card : ℤ) < (5 * (c : ℤ)) * (Kf.card : ℤ) := by
      calc t * (Kf.card : ℤ)
          = t * (5 ^ (ℓ - 1) : ℤ) := by rw [hKf_pow]; push_cast; rfl
        _ < 5 * ((Z.ncard : ℕ) : ℤ) := hZ_card
        _ ≤ 5 * ((c * Kf.card : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 5 hZ_le_cK
        _ = (5 * (c : ℤ)) * (Kf.card : ℤ) := by push_cast; ring
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have h25t_lt_5ab : 25 - t < 5 * ((a : ℤ) + (b : ℤ)) := by
    have h1 : (25 - t) * (Kf.card : ℤ) < (5 * ((a : ℤ) + (b : ℤ))) * (Kf.card : ℤ) := by
      calc (25 - t) * (Kf.card : ℤ)
          = (25 - t) * (5 ^ (ℓ - 1) : ℤ) := by rw [hKf_pow]; push_cast; rfl
        _ < 5 * ((X.ncard + Y.ncard : ℕ) : ℤ) := hXY
        _ ≤ 5 * ((a * Kf.card + b * Kf.card : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_le_mul_left 5 (Nat.add_le_add hX_le_aK hY_le_bK)
        _ = (5 * ((a : ℤ) + (b : ℤ))) * (Kf.card : ℤ) := by push_cast; ring
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have habc_eq6 : a + b + c = 6 := by omega
  have hnot_dvd : ¬ (5 ∣ t) := by
    rintro ⟨k, rfl⟩
    omega
  have hceil : Int.ceil ((t : ℚ) / 5) = (c : ℤ) := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · have hlt : ((5 * (c : ℤ) - 5 : ℤ) : ℚ) < (t : ℚ) := by
        exact_mod_cast (by omega : 5 * (c : ℤ) - 5 < t)
      push_cast at hlt
      linarith
    · have hle : (t : ℚ) ≤ ((5 * (c : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast (by omega : t ≤ 5 * (c : ℤ))
      push_cast at hle
      linarith
  obtain ⟨SX, hSX_card, hSX_cov⟩ := exists_finset_cover_vadd K_sub Xf
  obtain ⟨SY, hSY_card, hSY_cov⟩ := exists_finset_cover_vadd K_sub Yf
  obtain ⟨SZ, hSZ_card, hSZ_cov⟩ := exists_finset_cover_vadd K_sub Zf
  have hSZ_int : (SZ.card : ℤ) = Int.ceil ((t : ℚ) / 5) := by
    have hSZ_eq : SZ.card = c := hSZ_card
    rw [hSZ_eq, hceil]
  have hK_set : (K_sub : Set V) = (K : Set V) := rfl
  rw [hXf_coe, hK_set] at hSX_cov
  rw [hYf_coe, hK_set] at hSY_cov
  rw [hZf_coe, hK_set] at hSZ_cov
  refine ⟨hnot_dvd, K, a, b, hd_eq, ha_pos, hb_pos, by omega,
    ⟨SX, hSX_card, hSX_cov⟩, ⟨SY, hSY_card, hSY_cov⟩, ⟨SZ, hSZ_int, hSZ_cov⟩⟩

/-- Kneser's coset-covering lemma: if nonempty subsets `X, Y, Z ⊆ Fin ℓ → ZMod 5` (`1 ≤ ℓ`)
satisfy `Disjoint (X + Y) Z`, `(25 - t) · 5^(ℓ - 2) < |X| + |Y|`, and `t · 5^(ℓ - 2) < |Z|` for
an integer `t`, then `¬ (5 ∣ t)` and there exists a hyperplane `K` together with positive
integers `a, b` satisfying `a + b + ⌈t / 5⌉ = 6` such that `X, Y, Z` can be covered by `a`, `b`,
`⌈t / 5⌉` translates of `K`, respectively. -/
theorem lem_1419 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X Y Z : Set (Fin ℓ → ZMod 5)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hdisj : Disjoint (X + Y) Z) (t : ℤ)
    (hXY : ((25 - t : ℤ) : ℝ) * (5 : ℝ) ^ ((ℓ : ℤ) - 2) < (X.ncard + Y.ncard : ℝ))
    (hZ_card : (t : ℝ) * (5 : ℝ) ^ ((ℓ : ℤ) - 2) < (Z.ncard : ℝ)) :
    ¬ (5 ∣ t) ∧
      ∃ (K : Submodule (ZMod 5) (Fin ℓ → ZMod 5)) (a b : ℕ),
        Module.finrank (ZMod 5) K + 1 = ℓ ∧ 0 < a ∧ 0 < b ∧
        (a : ℤ) + (b : ℤ) + Int.ceil ((t : ℚ) / 5) = 6 ∧
        (∃ SX : Finset (Fin ℓ → ZMod 5),
          SX.card = a ∧ X ⊆ ⋃ v ∈ SX, v +ᵥ (K : Set _)) ∧
        (∃ SY : Finset (Fin ℓ → ZMod 5),
          SY.card = b ∧ Y ⊆ ⋃ v ∈ SY, v +ᵥ (K : Set _)) ∧
        (∃ SZ : Finset (Fin ℓ → ZMod 5),
          (SZ.card : ℤ) = Int.ceil ((t : ℚ) / 5) ∧ Z ⊆ ⋃ v ∈ SZ, v +ᵥ (K : Set _)) :=
  lem_1419_int hℓ hX hY hZ hdisj t
    (int_lt_of_real_zpow_lt hℓ (25 - t) (X.ncard + Y.ncard) (by rw [Nat.cast_add]; exact hXY))
    (int_lt_of_real_zpow_lt hℓ t Z.ncard hZ_card)

/-- Quotient-functional version of `lem_1419_int`, producing a surjective linear functional
`φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5` with `(φ '' X).ncard ≤ a`, `(φ '' Y).ncard ≤ b`, and
`(φ '' Z).ncard ≤ Int.natAbs (Int.ceil ((t : ℚ) / 5))`. -/
theorem lem_1419_linearMap_int {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X Y Z : Set (Fin ℓ → ZMod 5)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hdisj : Disjoint (X + Y) Z) (t : ℤ)
    (hXY : ((25 - t : ℤ) * (5 ^ (ℓ - 1) : ℤ)) < 5 * ((X.ncard + Y.ncard : ℕ) : ℤ))
    (hZ_card : t * (5 ^ (ℓ - 1) : ℤ) < 5 * ((Z.ncard : ℕ) : ℤ)) :
    ¬ (5 ∣ t) ∧
      ∃ (φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5) (a b : ℕ),
        Function.Surjective φ ∧ 0 < a ∧ 0 < b ∧
        (a : ℤ) + (b : ℤ) + Int.ceil ((t : ℚ) / 5) = 6 ∧
        (φ '' X).ncard ≤ a ∧ (φ '' Y).ncard ≤ b ∧
        (φ '' Z).ncard ≤ Int.natAbs (Int.ceil ((t : ℚ) / 5)) := by
  obtain ⟨hndvd, K, a, b, hK, ha, hb, hsum, ⟨SX, hSX_card, hSX_cov⟩,
    ⟨SY, hSY_card, hSY_cov⟩, ⟨SZ, hSZ_card, hSZ_cov⟩⟩ :=
    lem_1419_int hℓ hX hY hZ hdisj t hXY hZ_card
  obtain ⟨φ, hφ_surj, hφ_ker⟩ := exists_surjective_linearMap_ker_eq K hK
  refine ⟨hndvd, φ, a, b, hφ_surj, ha, hb, hsum, ?_, ?_, ?_⟩
  · rw [← hSX_card]
    exact ncard_image_le_of_subset_biUnion_vadd φ X SX (hφ_ker.symm ▸ hSX_cov)
  · rw [← hSY_card]
    exact ncard_image_le_of_subset_biUnion_vadd φ Y SY (hφ_ker.symm ▸ hSY_cov)
  · have hSZ_nat : SZ.card = Int.natAbs (Int.ceil ((t : ℚ) / 5)) := by
      rw [← hSZ_card, Int.natAbs_natCast]
    rw [← hSZ_nat]
    exact ncard_image_le_of_subset_biUnion_vadd φ Z SZ (hφ_ker.symm ▸ hSZ_cov)

/-- Quotient-functional version of `lem_1419`, producing a surjective linear functional
`φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5` with `(φ '' X).ncard ≤ a`, `(φ '' Y).ncard ≤ b`, and
`(φ '' Z).ncard ≤ Int.natAbs (Int.ceil ((t : ℚ) / 5))`. -/
theorem lem_1419_linearMap {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X Y Z : Set (Fin ℓ → ZMod 5)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hdisj : Disjoint (X + Y) Z) (t : ℤ)
    (hXY : ((25 - t : ℤ) : ℝ) * (5 : ℝ) ^ ((ℓ : ℤ) - 2) < (X.ncard + Y.ncard : ℝ))
    (hZ_card : (t : ℝ) * (5 : ℝ) ^ ((ℓ : ℤ) - 2) < (Z.ncard : ℝ)) :
    ¬ (5 ∣ t) ∧
      ∃ (φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5) (a b : ℕ),
        Function.Surjective φ ∧ 0 < a ∧ 0 < b ∧
        (a : ℤ) + (b : ℤ) + Int.ceil ((t : ℚ) / 5) = 6 ∧
        (φ '' X).ncard ≤ a ∧ (φ '' Y).ncard ≤ b ∧
        (φ '' Z).ncard ≤ Int.natAbs (Int.ceil ((t : ℚ) / 5)) :=
  lem_1419_linearMap_int hℓ hX hY hZ hdisj t
    (int_lt_of_real_zpow_lt hℓ (25 - t) (X.ncard + Y.ncard) (by rw [Nat.cast_add]; exact hXY))
    (int_lt_of_real_zpow_lt hℓ t Z.ncard hZ_card)

/-- Integer-arithmetic form of the linear functional covering corollary: if nonempty subsets
`X, Y, Z ⊆ Fin ℓ → ZMod 5` (`1 ≤ ℓ`) satisfy `Disjoint (X + Y) Z` and
`26 * 5 ^ (ℓ - 1) < 5 * (X.ncard + Y.ncard + Z.ncard)`, then there exists a surjective linear
functional `φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5` with
`(φ '' X).ncard + (φ '' Y).ncard + (φ '' Z).ncard = 6`. -/
theorem cor_1135_int {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X Y Z : Set (Fin ℓ → ZMod 5)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hdisj : Disjoint (X + Y) Z)
    (hcard : 26 * 5 ^ (ℓ - 1) < 5 * (X.ncard + Y.ncard + Z.ncard)) :
    ∃ φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5,
      Function.Surjective φ ∧ (φ '' X).ncard + (φ '' Y).ncard + (φ '' Z).ncard = 6 := by
  let P : ℕ := 5 ^ (ℓ - 1)
  have hP_pos : 0 < P := by positivity
  have hZ_pos : 0 < Z.ncard := hZ.ncard_pos (Set.toFinite Z)
  let q : ℕ := (5 * Z.ncard - 1) / P
  have hq_lower : q * P < 5 * Z.ncard := by
    have hdm : P * q + (5 * Z.ncard - 1) % P = 5 * Z.ncard - 1 :=
      Nat.div_add_mod (5 * Z.ncard - 1) P
    rw [mul_comm P q] at hdm
    omega
  have hq_upper : 5 * Z.ncard ≤ (q + 1) * P := by
    have hdm : P * q + (5 * Z.ncard - 1) % P = 5 * Z.ncard - 1 :=
      Nat.div_add_mod (5 * Z.ncard - 1) P
    have hmod : (5 * Z.ncard - 1) % P < P := Nat.mod_lt _ hP_pos
    have hmul : (q + 1) * P = P * q + P := by ring
    omega
  let t : ℤ := (q : ℤ)
  have hZ_int : t * (5 ^ (ℓ - 1) : ℤ) < 5 * ((Z.ncard : ℕ) : ℤ) := by
    have h1 : ((q * P : ℕ) : ℤ) < ((5 * Z.ncard : ℕ) : ℤ) := Nat.cast_lt.mpr hq_lower
    push_cast [P] at h1
    exact h1
  have hXY_int :
      ((25 - t : ℤ) * (5 ^ (ℓ - 1) : ℤ)) < 5 * ((X.ncard + Y.ncard : ℕ) : ℤ) := by
    have hcard_int : (26 : ℤ) * (P : ℤ) <
        5 * ((X.ncard + Y.ncard : ℕ) : ℤ) + 5 * ((Z.ncard : ℕ) : ℤ) := by
      exact_mod_cast (by simpa [P, mul_add] using hcard)
    have hqu_int : 5 * ((Z.ncard : ℕ) : ℤ) ≤ (t + 1) * (P : ℤ) := by
      have h1 : ((5 * Z.ncard : ℕ) : ℤ) ≤ (((q + 1) * P : ℕ) : ℤ) := Nat.cast_le.mpr hq_upper
      push_cast at h1
      exact h1
    change (25 - t) * (P : ℤ) < 5 * ((X.ncard + Y.ncard : ℕ) : ℤ)
    linarith
  obtain ⟨_, K, a, b, hK, _, _, hsum, ⟨SX, hSX_card, hSX_cov⟩,
    ⟨SY, hSY_card, hSY_cov⟩, ⟨SZ, hSZ_card, hSZ_cov⟩⟩ :=
    lem_1419_int hℓ hX hY hZ hdisj t hXY_int hZ_int
  obtain ⟨φ, hφ_surj, hφ_ker⟩ := exists_surjective_linearMap_ker_eq K hK
  have hker_dim : Module.finrank (ZMod 5) (LinearMap.ker φ) + 1 = ℓ := by
    rw [hφ_ker]
    exact hK
  have hX_img_le : (φ '' X).ncard ≤ a := by
    rw [← hSX_card]
    exact ncard_image_le_of_subset_biUnion_vadd φ X SX (hφ_ker.symm ▸ hSX_cov)
  have hY_img_le : (φ '' Y).ncard ≤ b := by
    rw [← hSY_card]
    exact ncard_image_le_of_subset_biUnion_vadd φ Y SY (hφ_ker.symm ▸ hSY_cov)
  have hZ_img_le : (φ '' Z).ncard ≤ SZ.card :=
    ncard_image_le_of_subset_biUnion_vadd φ Z SZ (hφ_ker.symm ▸ hSZ_cov)
  have habc_nat : a + b + SZ.card = 6 := by omega
  have hupper : (φ '' X).ncard + (φ '' Y).ncard + (φ '' Z).ncard ≤ 6 := by omega
  have hX_le : X.ncard ≤ (φ '' X).ncard * P :=
    ncard_le_ncard_image_mul φ hφ_surj hker_dim X
  have hY_le : Y.ncard ≤ (φ '' Y).ncard * P :=
    ncard_le_ncard_image_mul φ hφ_surj hker_dim Y
  have hZ_le : Z.ncard ≤ (φ '' Z).ncard * P :=
    ncard_le_ncard_image_mul φ hφ_surj hker_dim Z
  have hmul_lt : 26 * P < 5 * ((φ '' X).ncard + (φ '' Y).ncard + (φ '' Z).ncard) * P := by
    calc 26 * P < 5 * (X.ncard + Y.ncard + Z.ncard) := hcard
      _ ≤ 5 * ((φ '' X).ncard * P + (φ '' Y).ncard * P + (φ '' Z).ncard * P) := by
        exact Nat.mul_le_mul_left 5 (Nat.add_le_add (Nat.add_le_add hX_le hY_le) hZ_le)
      _ = 5 * ((φ '' X).ncard + (φ '' Y).ncard + (φ '' Z).ncard) * P := by ring
  have h26_lt : 26 < 5 * ((φ '' X).ncard + (φ '' Y).ncard + (φ '' Z).ncard) :=
    Nat.lt_of_mul_lt_mul_right hmul_lt
  exact ⟨φ, hφ_surj, by omega⟩

/-- If nonempty subsets `X, Y, Z ⊆ Fin ℓ → ZMod 5` (`1 ≤ ℓ`) satisfy `Disjoint (X + Y) Z` and
`26 · 5^(ℓ - 2) < |X| + |Y| + |Z|`, then there exists a surjective linear functional
`φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5` such that
`(φ '' X).ncard + (φ '' Y).ncard + (φ '' Z).ncard = 6`. -/
theorem cor_1135 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X Y Z : Set (Fin ℓ → ZMod 5)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hdisj : Disjoint (X + Y) Z)
    (hcard : 26 * (5 : ℝ) ^ ((ℓ : ℤ) - 2) < (X.ncard + Y.ncard + Z.ncard : ℝ)) :
    ∃ φ : (Fin ℓ → ZMod 5) →ₗ[ZMod 5] ZMod 5,
      Function.Surjective φ ∧ (φ '' X).ncard + (φ '' Y).ncard + (φ '' Z).ncard = 6 := by
  have hcard_int : (26 : ℤ) * (5 ^ (ℓ - 1) : ℤ) < 5 * ((X.ncard + Y.ncard + Z.ncard : ℕ) : ℤ) :=
    int_lt_of_real_zpow_lt hℓ 26 (X.ncard + Y.ncard + Z.ncard) (by exact_mod_cast hcard)
  exact cor_1135_int hℓ hX hY hZ hdisj (by exact_mod_cast hcard_int)

end KneserCosetCovering

end Papers.arxiv_2604_02894
