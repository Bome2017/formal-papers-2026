module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import PaperLib.Analysis.PolyhedralBanach.FacePoly

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Full-Dimensionality, Affine Isomorphism, and Subgame Embeddings

Formalizes full-dimensionality of $P_G$, affine isomorphism of convex sets, subgames $\tilde{G}$,
and zero-extension subgame embeddings from Section 2 of Jan Draisma, Linda Hoyer, and Irem
Portakal, *"On the dimensions of correlated equilibrium polytopes of generic games"*
(`arXiv:2608.04924`, CC BY 4.0).

## Main declarations

- `Papers.arxiv_2608_04924.IsFullDimCorrelatedPolytope`,
  `Papers.arxiv_2608_04924.affineDim_correlatedPolytope_le`,
  `Papers.arxiv_2608_04924.isFullDim_of_strict_interior`:
  full-dimensionality $\dim P_G = D - 1$ and strict-interior criterion.
- `Papers.arxiv_2608_04924.AreAffinelyIsomorphic`,
  `Papers.arxiv_2608_04924.areAffinelyIsomorphic_of_injective_affineMap`,
  `Papers.arxiv_2608_04924.areAffinelyIsomorphic_of_singletons`,
  `Papers.arxiv_2608_04924.subsingleton_iff_affineDim_eq_zero`:
  affine isomorphism of polytopes and zero-dimensionality equivalence.
- `Papers.arxiv_2608_04924.subgamePayoff`, `Papers.arxiv_2608_04924.IsProperSubgame`,
  `Papers.arxiv_2608_04924.extendSubgameWeights`,
  `Papers.arxiv_2608_04924.correlatedPolytope_subset_extendSubgameWeights`:
  subgame payoff restriction, proper subgame predicate, and zero-extension embedding.

## Source correspondence

In `arXiv_version.tex`:
- Section 2 (Subgame definition, lines 122–130): `subgamePayoff`, `IsProperSubgame`,
  `extendSubgameWeights`.
- Section 2 (`\label{MainTheorem}` and Section 3 strict-interior full-dimensionality):
  `IsFullDimCorrelatedPolytope`, `isFullDim_of_strict_interior`, `AreAffinelyIsomorphic`.

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators

section FullDimAndSubgames

/-- A correlated equilibrium polytope $P_G \subseteq \Delta_{D-1}$ is **full-dimensional** if its
affine dimension equals $D - 1 = |\prod_j S_j| - 1$. -/
def IsFullDimCorrelatedPolytope {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) : Prop :=
  Convex.affineDim (correlatedPolytope X) = Fintype.card (∀ j, S j) - 1

theorem isFullDimCorrelatedPolytope_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) :
    IsFullDimCorrelatedPolytope X =
      (Convex.affineDim (correlatedPolytope X) = Fintype.card (∀ j, S j) - 1) := by
  rfl

/-- Ambient dimension upper bound `Convex.affineDim (correlatedPolytope X) ≤ D - 1`. -/
theorem affineDim_correlatedPolytope_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) :
    Convex.affineDim (correlatedPolytope X) ≤ Fintype.card (∀ j, S j) - 1 := by
  classical
  let L : ((∀ j, S j) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ∑ a, p a
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  let H : Submodule ℝ ((∀ j, S j) → ℝ) := LinearMap.ker L
  rcases isEmpty_or_nonempty (∀ j, S j) with hempty | hne
  · have : IsEmpty (∀ j, S j) := hempty
    have h0 : correlatedPolytope X = ∅ := by
      ext p
      simp [mem_correlatedPolytope_iff]
    rw [h0, Convex.affineDim_empty]
    exact Nat.zero_le _
  · have hsub : vectorSpan ℝ (correlatedPolytope X) ≤ H := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨p, hp, q, hq, rfl⟩
      dsimp only
      rw [vsub_eq_sub]
      change p - q ∈ L.ker
      rw [LinearMap.mem_ker]
      have hp1 := (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp).1).2
      have hq1 := (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hq).1).2
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
        Finset.sum_sub_distrib, hp1, hq1, sub_self]
    have hle := Submodule.finrank_mono hsub
    rw [Convex.affineDim_def]
    have hH : Module.finrank ℝ H + 1 = Fintype.card (∀ j, S j) := by
      have hsurj : LinearMap.range L = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro r
        obtain ⟨a₀⟩ := hne
        refine ⟨Pi.single a₀ r, ?_⟩
        simp [L]
      have hrk := L.finrank_range_add_finrank_ker
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi] at hrk
      change 1 + Module.finrank ℝ H = Fintype.card (∀ j, S j) at hrk
      omega
    omega

/-- Any point of `P_G` with all coordinates strictly positive and all `k ≠ l` incentive forms
strictly positive witnesses full-dimensionality `affineDim P_G = D - 1`. -/
theorem isFullDim_of_strict_interior {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ} {p : (∀ j, S j) → ℝ}
    (hp : p ∈ correlatedPolytope X) (hp_pos : ∀ a, 0 < p a)
    (hic_pos : ∀ i (k l : S i), k ≠ l → 0 < incentiveForm X i k l (tensorSlice p i k)) :
    IsFullDimCorrelatedPolytope X := by
  classical
  have hp' := mem_correlatedPolytope_iff.mp hp
  have hp_sum : ∑ a, p a = 1 := (mem_simplexWeights_iff.mp hp'.1).2
  have hne : Nonempty (∀ j, S j) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp_sum
  rw [isFullDimCorrelatedPolytope_def]
  apply le_antisymm (affineDim_correlatedPolytope_le X)
  let L : ((∀ j, S j) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ∑ a, q a
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  let H : Submodule ℝ ((∀ j, S j) → ℝ) := LinearMap.ker L
  have hH_dim : Module.finrank ℝ H = Fintype.card (∀ j, S j) - 1 := by
    have hsurj : LinearMap.range L = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r
      obtain ⟨a₀⟩ := hne
      refine ⟨Pi.single a₀ r, ?_⟩
      simp [L]
    have hrk := L.finrank_range_add_finrank_ker
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi] at hrk
    change 1 + Module.finrank ℝ H = Fintype.card (∀ j, S j) at hrk
    omega
  rw [← hH_dim, Convex.affineDim_def]
  refine Submodule.finrank_mono fun v hv ↦ ?_
  have hv_sum : ∑ a, v a = 0 := by
    simpa [H, L, LinearMap.mem_ker] using hv
  let S₁ : ℝ := ∑ a, |v a| / p a
  let S₂ : ℝ := ∑ i, ∑ k : S i, ∑ l : S i,
    if hkl : k = l then 0 else |incentiveForm X i k l (tensorSlice v i k)| /
      incentiveForm X i k l (tensorSlice p i k)
  let δ : ℝ := 1 + S₁ + S₂
  have hS₂_nn : 0 ≤ S₂ := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
    split_ifs with hkl
    · exact le_rfl
    · exact div_nonneg (abs_nonneg _) (hic_pos i k l hkl).le
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun b _ ↦ div_nonneg (abs_nonneg _) (hp_pos b).le
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith
  let q : (∀ j, S j) → ℝ := p + δ⁻¹ • v
  have hq_mem : q ∈ correlatedPolytope X := by
    rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff]
    refine ⟨⟨fun a ↦ ?_, ?_⟩, fun i k l ↦ ?_⟩
    · have hle : |v a| / p a ≤ δ := by
        have ha : |v a| / p a ≤ S₁ := Finset.single_le_sum
          (fun b _ ↦ div_nonneg (abs_nonneg _) (hp_pos b).le) (Finset.mem_univ a)
        dsimp [δ]
        linarith
      have hmul : δ⁻¹ * |v a| ≤ p a := by
        rw [inv_mul_le_iff₀ hδ_pos]
        rw [div_le_iff₀ (hp_pos a)] at hle
        linarith
      simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := neg_abs_le (v a)
      have hinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ_pos.le
      nlinarith
    · simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hv_sum, mul_zero, add_zero, hp_sum]
    · by_cases hkl : k = l
      · rw [hkl]
        simp
      · have hle : |incentiveForm X i k l (tensorSlice v i k)| /
            incentiveForm X i k l (tensorSlice p i k) ≤ δ := by
          have hterm : |incentiveForm X i k l (tensorSlice v i k)| /
              incentiveForm X i k l (tensorSlice p i k) ≤ S₂ := by
            have h1 : ∀ i' : ι, 0 ≤ ∑ k' : S i', ∑ l' : S i',
                if h' : k' = l' then (0 : ℝ) else
                  |incentiveForm X i' k' l' (tensorSlice v i' k')| /
                    incentiveForm X i' k' l' (tensorSlice p i' k') := fun i' ↦
              Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun l' _ ↦ by
                split_ifs with h'
                · exact le_rfl
                · exact div_nonneg (abs_nonneg _) (hic_pos i' k' l' h').le
            have h2 : ∀ k' : S i, 0 ≤ ∑ l' : S i,
                if h' : k' = l' then (0 : ℝ) else
                  |incentiveForm X i k' l' (tensorSlice v i k')| /
                    incentiveForm X i k' l' (tensorSlice p i k') := fun k' ↦
              Finset.sum_nonneg fun l' _ ↦ by
                split_ifs with h'
                · exact le_rfl
                · exact div_nonneg (abs_nonneg _) (hic_pos i k' l' h').le
            have h3 : |incentiveForm X i k l (tensorSlice v i k)| /
                incentiveForm X i k l (tensorSlice p i k) ≤
                ∑ l' : S i, if h' : k = l' then (0 : ℝ) else
                  |incentiveForm X i k l' (tensorSlice v i k)| /
                    incentiveForm X i k l' (tensorSlice p i k) := by
              have hs := Finset.single_le_sum (f := fun l' : S i ↦
                if h' : k = l' then (0 : ℝ) else
                  |incentiveForm X i k l' (tensorSlice v i k)| /
                    incentiveForm X i k l' (tensorSlice p i k))
                (fun l' _ ↦ by
                  split_ifs with h'
                  · exact le_rfl
                  · exact div_nonneg (abs_nonneg _) (hic_pos i k l' h').le)
                (Finset.mem_univ l)
              simpa [hkl] using hs
            exact h3.trans ((Finset.single_le_sum (fun k' _ ↦ h2 k') (Finset.mem_univ k)).trans
              (Finset.single_le_sum (fun i' _ ↦ h1 i') (Finset.mem_univ i)))
          dsimp [δ]
          linarith
        have hmul : δ⁻¹ * |incentiveForm X i k l (tensorSlice v i k)| ≤
            incentiveForm X i k l (tensorSlice p i k) := by
          rw [inv_mul_le_iff₀ hδ_pos]
          rw [div_le_iff₀ (hic_pos i k l hkl)] at hle
          linarith
        have hslice : tensorSlice q i k = tensorSlice p i k + δ⁻¹ • tensorSlice v i k := by
          ext a
          simp [q]
        rw [hslice, map_add, map_smul, smul_eq_mul]
        have := neg_abs_le (incentiveForm X i k l (tensorSlice v i k))
        have hinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ_pos.le
        nlinarith
  have hv_span : q -ᵥ p ∈ vectorSpan ℝ (correlatedPolytope X) :=
    vsub_mem_vectorSpan ℝ hq_mem hp
  have heq : q -ᵥ p = δ⁻¹ • v := by simp [q]
  rw [heq] at hv_span
  have hsm := (vectorSpan ℝ (correlatedPolytope X)).smul_mem δ hv_span
  rwa [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul] at hsm

/-- Two sets $P_1 \subseteq E_1$ and $P_2 \subseteq E_2$ are **affinely isomorphic** if both are
empty or there is an affine equivalence between their affine spans mapping $P_1$ onto $P_2$. -/
def AreAffinelyIsomorphic {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (P₁ : Set E₁) (P₂ : Set E₂) : Prop :=
  (P₁ = ∅ ∧ P₂ = ∅) ∨
    ∃ (_ : Nonempty (affineSpan ℝ P₁)) (_ : Nonempty (affineSpan ℝ P₂))
      (e : affineSpan ℝ P₁ ≃ᵃ[ℝ] affineSpan ℝ P₂),
      e '' ((Subtype.val : affineSpan ℝ P₁ → E₁) ⁻¹' P₁) =
        ((Subtype.val : affineSpan ℝ P₂ → E₂) ⁻¹' P₂)

theorem AreAffinelyIsomorphic.refl {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) :
    AreAffinelyIsomorphic P P := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have hne : Nonempty (affineSpan ℝ P) := ⟨⟨x, subset_affineSpan ℝ P hx⟩⟩
    exact Or.inr ⟨hne, hne, AffineEquiv.refl ℝ _, Set.image_id _⟩

theorem AreAffinelyIsomorphic.symm {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {P₁ : Set E₁} {P₂ : Set E₂}
    (h : AreAffinelyIsomorphic P₁ P₂) : AreAffinelyIsomorphic P₂ P₁ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, e, he⟩
  · exact Or.inl ⟨h2, h1⟩
  · refine Or.inr ⟨h2, h1, e.symm, ?_⟩
    rw [← he, Set.image_image]
    simp

theorem AreAffinelyIsomorphic.trans {E₁ E₂ E₃ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [AddCommGroup E₃] [Module ℝ E₃]
    {P₁ : Set E₁} {P₂ : Set E₂} {P₃ : Set E₃}
    (h₁ : AreAffinelyIsomorphic P₁ P₂) (h₂ : AreAffinelyIsomorphic P₂ P₃) :
    AreAffinelyIsomorphic P₁ P₃ := by
  rcases h₁ with ⟨h1e, h2e⟩ | ⟨h1ne, h2ne, e₁, he₁⟩
  · rcases h₂ with ⟨_, h3e⟩ | ⟨h2ne', _, _, _⟩
    · exact Or.inl ⟨h1e, h3e⟩
    · obtain ⟨y⟩ := h2ne'
      have hne : P₂.Nonempty := (affineSpan_nonempty (k := ℝ) (s := P₂)).mp ⟨y.1, y.2⟩
      exact absurd h2e hne.ne_empty
  · rcases h₂ with ⟨h2e, _⟩ | ⟨_, h3ne, e₂, he₂⟩
    · obtain ⟨y⟩ := h2ne
      have hne : P₂.Nonempty := (affineSpan_nonempty (k := ℝ) (s := P₂)).mp ⟨y.1, y.2⟩
      exact absurd h2e hne.ne_empty
    · refine Or.inr ⟨h1ne, h3ne, e₁.trans e₂, ?_⟩
      rw [AffineEquiv.coe_trans, Set.image_comp, he₁, he₂]

theorem AreAffinelyIsomorphic.affineDim_eq {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {P₁ : Set E₁} {P₂ : Set E₂}
    (h : AreAffinelyIsomorphic P₁ P₂) : Convex.affineDim P₁ = Convex.affineDim P₂ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, e, _⟩
  · rw [Convex.affineDim_empty, Convex.affineDim_empty]
  · rw [Convex.affineDim_eq_finrank_direction_affineSpan,
      Convex.affineDim_eq_finrank_direction_affineSpan]
    exact e.linear.finrank_eq

theorem areAffinelyIsomorphic_of_injective_affineMap {E₁ E₂ : Type*} [AddCommGroup E₁]
    [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] {P₁ : Set E₁} {P₂ : Set E₂}
    (f : E₁ →ᵃ[ℝ] E₂) (hinj : Function.Injective f) (him : f '' P₁ = P₂) :
    AreAffinelyIsomorphic P₁ P₂ := by
  rcases P₁.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact Or.inl ⟨rfl, (him.symm.trans (Set.image_empty f))⟩
  · have hmap : ∀ x ∈ affineSpan ℝ P₁, f x ∈ affineSpan ℝ P₂ := by
      have hsub : (affineSpan ℝ P₁).map f = affineSpan ℝ P₂ := by
        rw [← him, AffineSubspace.map_span]
      intro x hx
      exact hsub ▸ ⟨x, hx, rfl⟩
    have hdir : ∀ v ∈ (affineSpan ℝ P₁).direction, f.linear v ∈ (affineSpan ℝ P₂).direction := by
      intro v hv
      have hmem : v +ᵥ x₁ ∈ affineSpan ℝ P₁ :=
        AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ P₁ hx₁)
      have hfm := hmap (v +ᵥ x₁) hmem
      have hfx : f x₁ ∈ affineSpan ℝ P₂ := subset_affineSpan ℝ P₂ (him ▸ ⟨x₁, hx₁, rfl⟩)
      rw [AffineMap.map_vadd] at hfm
      exact (AffineSubspace.vadd_mem_iff_mem_direction _ hfx).mp hfm
    have hne1 : Nonempty (affineSpan ℝ P₁) := ⟨⟨x₁, subset_affineSpan ℝ P₁ hx₁⟩⟩
    have hne2 : Nonempty (affineSpan ℝ P₂) :=
      ⟨⟨f x₁, subset_affineSpan ℝ P₂ (him ▸ ⟨x₁, hx₁, rfl⟩)⟩⟩
    let φ : affineSpan ℝ P₁ →ᵃ[ℝ] affineSpan ℝ P₂ :=
      { toFun := fun x ↦ ⟨f x.1, hmap x.1 x.2⟩
        linear :=
          { toFun := fun v ↦ ⟨f.linear v.1, hdir v.1 v.2⟩
            map_add' := fun u v ↦ Subtype.ext (f.linear.map_add u.1 v.1)
            map_smul' := fun c v ↦ Subtype.ext (f.linear.map_smul c v.1) }
        map_vadd' := fun p v ↦ Subtype.ext (f.map_vadd p.1 v.1) }
    have hbij : Function.Bijective φ := by
      refine ⟨fun x y hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy)), fun y ↦ ?_⟩
      have hspan : (affineSpan ℝ P₁).map f = affineSpan ℝ P₂ := by
        rw [← him, AffineSubspace.map_span]
      have hy' : y.1 ∈ (affineSpan ℝ P₁).map f := by
        rw [hspan]
        exact y.2
      obtain ⟨x, hx, hfx⟩ := hy'
      exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
    refine Or.inr ⟨hne1, hne2, AffineEquiv.ofBijective hbij, ?_⟩
    ext ⟨y, hy⟩
    simp only [Set.mem_image, Set.mem_preimage, AffineEquiv.ofBijective, Equiv.ofBijective,
      AffineEquiv.coe_mk, φ, AffineMap.coe_mk]
    constructor
    · rintro ⟨x, hxP₁, hfx⟩
      have hyeq : f x.1 = y := congrArg Subtype.val hfx
      exact hyeq ▸ him ▸ ⟨x.1, hxP₁, rfl⟩
    · intro hyP₂
      obtain ⟨x, hxP₁, rfl⟩ := him.symm ▸ hyP₂
      exact ⟨⟨x, subset_affineSpan ℝ P₁ hxP₁⟩, hxP₁, rfl⟩

theorem areAffinelyIsomorphic_of_singletons {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {P₁ : Set E₁} {P₂ : Set E₂}
    {x₁ : E₁} {x₂ : E₂} (h₁ : P₁ = {x₁}) (h₂ : P₂ = {x₂}) :
    AreAffinelyIsomorphic P₁ P₂ := by
  rw [h₁, h₂]
  have hne1 : Nonempty (affineSpan ℝ ({x₁} : Set E₁)) :=
    ⟨⟨x₁, subset_affineSpan ℝ _ (Set.mem_singleton x₁)⟩⟩
  have hne2 : Nonempty (affineSpan ℝ ({x₂} : Set E₂)) :=
    ⟨⟨x₂, subset_affineSpan ℝ _ (Set.mem_singleton x₂)⟩⟩
  have huniq1 : Unique (affineSpan ℝ ({x₁} : Set E₁)) :=
    ⟨⟨⟨x₁, subset_affineSpan ℝ _ (Set.mem_singleton x₁)⟩⟩, fun y ↦ by
      apply Subtype.ext
      have hy := y.2
      rwa [AffineSubspace.mem_affineSpan_singleton] at hy⟩
  have huniq2 : Unique (affineSpan ℝ ({x₂} : Set E₂)) :=
    ⟨⟨⟨x₂, subset_affineSpan ℝ _ (Set.mem_singleton x₂)⟩⟩, fun y ↦ by
      apply Subtype.ext
      have hy := y.2
      rwa [AffineSubspace.mem_affineSpan_singleton] at hy⟩
  have hdir1 : (affineSpan ℝ ({x₁} : Set E₁)).direction = ⊥ := by
    rw [direction_affineSpan, vectorSpan_singleton]
  have hdir2 : (affineSpan ℝ ({x₂} : Set E₂)).direction = ⊥ := by
    rw [direction_affineSpan, vectorSpan_singleton]
  let lin : (affineSpan ℝ ({x₁} : Set E₁)).direction ≃ₗ[ℝ]
      (affineSpan ℝ ({x₂} : Set E₂)).direction :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun v ↦ by
        have hv : v.1 ∈ (⊥ : Submodule ℝ E₁) := hdir1 ▸ v.2
        rw [Submodule.mem_bot] at hv
        exact Subtype.ext hv.symm
      right_inv := fun v ↦ by
        have hv : v.1 ∈ (⊥ : Submodule ℝ E₂) := hdir2 ▸ v.2
        rw [Submodule.mem_bot] at hv
        exact Subtype.ext hv.symm
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_smul' := fun _ _ ↦ (smul_zero _).symm }
  refine Or.inr ⟨hne1, hne2,
    { toFun := fun _ ↦ default
      invFun := fun _ ↦ default
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      linear := lin
      map_vadd' := fun _ _ ↦ Subsingleton.elim _ _ }, ?_⟩
  ext y
  have hy2 : y.1 = x₂ := by
    have hy := y.2
    rwa [AffineSubspace.mem_affineSpan_singleton] at hy
  have hdef1 : (default : affineSpan ℝ ({x₁} : Set E₁)).1 = x₁ := by
    have hd := (default : affineSpan ℝ ({x₁} : Set E₁)).2
    rwa [AffineSubspace.mem_affineSpan_singleton] at hd
  simp only [Set.mem_image, Set.mem_preimage, AffineEquiv.coe_mk, Equiv.coe_fn_mk,
    Set.mem_singleton_iff, hy2, iff_true]
  exact ⟨default, hdef1, Subsingleton.elim _ _⟩

theorem subsingleton_iff_affineDim_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (P : Set E) :
    P.Subsingleton ↔ Convex.affineDim P = 0 :=
  (Convex.affineDim_eq_zero_iff_subsingleton).symm

/-- Subgame payoff tensor obtained by restricting each player's pure strategies to `T i`. -/
def subgamePayoff {ι : Type*} {S : ι → Type*} (T : ∀ i, Finset (S i))
    (X : ι → (∀ j, S j) → ℝ) : ι → (∀ j, ↥(T j)) → ℝ :=
  fun i a ↦ X i (fun j ↦ (a j).1)

theorem subgamePayoff_def {ι : Type*} {S : ι → Type*} (T : ∀ i, Finset (S i))
    (X : ι → (∀ j, S j) → ℝ) :
    subgamePayoff T X = fun i a ↦ X i (fun j ↦ (a j).1) := by
  rfl

@[simp]
theorem subgamePayoff_apply {ι : Type*} {S : ι → Type*} (T : ∀ i, Finset (S i))
    (X : ι → (∀ j, S j) → ℝ) (i : ι) (a : ∀ j, ↥(T j)) :
    subgamePayoff T X i a = X i (fun j ↦ (a j).1) := by
  rfl

/-- A subgame restricted to `T` is **proper** if some player has strictly fewer strategies. -/
def IsProperSubgame {ι : Type*} {S : ι → Type*} [∀ i, Fintype (S i)]
    (T : ∀ i, Finset (S i)) : Prop :=
  ∃ i, T i ≠ Finset.univ

theorem isProperSubgame_def {ι : Type*} {S : ι → Type*} [∀ i, Fintype (S i)]
    (T : ∀ i, Finset (S i)) : IsProperSubgame T = (∃ i, T i ≠ Finset.univ) := by
  rfl

/-- Zero-extension linear embedding of subgame distributions into `((∀ j, S j) → ℝ)`. -/
def extendSubgameWeights {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, DecidableEq (S i)]
    (T : ∀ i, Finset (S i)) : ((∀ j, ↥(T j)) → ℝ) →ₗ[ℝ] ((∀ j, S j) → ℝ) where
  toFun q a := if h : ∀ j, a j ∈ T j then q (fun j ↦ ⟨a j, h j⟩) else 0
  map_add' q₁ q₂ := by
    ext a
    by_cases ha : ∀ j, a j ∈ T j <;> simp [ha]
  map_smul' c q := by
    ext a
    by_cases ha : ∀ j, a j ∈ T j <;> simp [ha]

@[simp]
theorem extendSubgameWeights_apply_mem {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, DecidableEq (S i)] (T : ∀ i, Finset (S i)) (q : (∀ j, ↥(T j)) → ℝ)
    {a : ∀ j, S j} (ha : ∀ j, a j ∈ T j) :
    extendSubgameWeights T q a = q (fun j ↦ ⟨a j, ha j⟩) := by
  simp [extendSubgameWeights, ha]

@[simp]
theorem extendSubgameWeights_apply_not_mem {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, DecidableEq (S i)] (T : ∀ i, Finset (S i)) (q : (∀ j, ↥(T j)) → ℝ)
    {a : ∀ j, S j} (ha : ¬ ∀ j, a j ∈ T j) :
    extendSubgameWeights T q a = 0 := by
  simp [extendSubgameWeights, ha]

theorem extendSubgameWeights_injective {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, DecidableEq (S i)] (T : ∀ i, Finset (S i)) :
    Function.Injective (extendSubgameWeights T) := by
  intro q₁ q₂ h
  ext a
  have ha := congr_fun h (fun j ↦ (a j).1)
  have hmem : ∀ j, (a j).1 ∈ T j := fun j ↦ (a j).2
  simpa [extendSubgameWeights_apply_mem T _ hmem] using ha

theorem extendSubgameWeights_mem_simplexWeights_iff {ι : Type*} [Fintype ι]
    {S : ι → Type*} [∀ i, Finite (S i)] [∀ i, DecidableEq (S i)]
    (T : ∀ i, Finset (S i)) {q : (∀ j, ↥(T j)) → ℝ} :
    extendSubgameWeights T q ∈ simplexWeights (∀ j, S j) ↔
      q ∈ simplexWeights (∀ j, ↥(T j)) := by
  classical
  have : ∀ i, Fintype (S i) := fun i ↦ Fintype.ofFinite (S i)
  rw [mem_simplexWeights_iff, mem_simplexWeights_iff]
  have hsum : (∑ a : ∀ j, S j, extendSubgameWeights T q a) = ∑ a : ∀ j, ↥(T j), q a := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a : ∀ j, S j ↦
      ∀ j, a j ∈ T j))]
    · refine (Finset.sum_nbij (fun a : ∀ j, ↥(T j) ↦ fun j ↦ (a j).1) ?_ ?_ ?_ ?_).symm
      · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (a j).2⟩
      · intro a₁ _ a₂ _ h; ext j; exact congr_fun h j
      · intro a ha
        have hmem := (Finset.mem_filter.mp ha).2
        exact ⟨fun j ↦ ⟨a j, hmem j⟩, Finset.mem_univ _, rfl⟩
      · intro a _; exact (extendSubgameWeights_apply_mem T q fun j ↦ (a j).2).symm
    · intro a _ ha
      have hnot : ¬ ∀ j, a j ∈ T j := fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact extendSubgameWeights_apply_not_mem T q hnot
  rw [hsum]
  constructor
  · rintro ⟨hnn, hs⟩
    refine ⟨fun a ↦ ?_, hs⟩
    simpa [extendSubgameWeights_apply_mem T q (fun j ↦ (a j).2)] using hnn (fun j ↦ (a j).1)
  · rintro ⟨hnn, hs⟩
    refine ⟨fun a ↦ ?_, hs⟩
    by_cases ha : ∀ j, a j ∈ T j
    · simp [extendSubgameWeights_apply_mem T q ha, hnn]
    · simp [extendSubgameWeights_apply_not_mem T q ha]

/-- Embedding of `OtherStrategies` from a subgame to the ambient game. -/
private def liftOther {ι : Type*} {S : ι → Type*} (T : ∀ i, Finset (S i)) (i : ι)
    (b : OtherStrategies (fun j ↦ ↥(T j)) i) : OtherStrategies S i :=
  fun j ↦ (b j).1

theorem incentiveForm_extendSubgameWeights_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (T : ∀ i, Finset (S i))
    (X : ι → (∀ j, S j) → ℝ) (q : (∀ j, ↥(T j)) → ℝ) {i : ι} {k l : ↥(T i)} :
    incentiveForm X i k.1 l.1 (tensorSlice (extendSubgameWeights T q) i k.1) =
      incentiveForm (subgamePayoff T X) i k l (tensorSlice q i k) := by
  rw [incentiveForm_apply, incentiveForm_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
    fun a : OtherStrategies S i ↦ ∀ j, a j ∈ T j.1))]
  · refine (Finset.sum_nbij (liftOther T i) ?_ ?_ ?_ ?_).symm
    · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (b j).2⟩
    · intro b₁ _ b₂ _ h; ext j; exact congr_fun h j
    · intro a ha
      have hmem := (Finset.mem_filter.mp ha).2
      exact ⟨fun j ↦ ⟨a j, hmem j⟩, Finset.mem_univ _, rfl⟩
    · intro b _
      have hcomb (r : ↥(T i)) : ∀ j, combineAction i r.1 (liftOther T i b) j ∈ T j := by
        intro j
        by_cases hji : j = i
        · rcases hji with rfl; simp [r.2]
        · simp [combineAction_ne, liftOther, hji, (b ⟨j, hji⟩).2]
      have heq1 : combineAction i k.1 (liftOther T i b) =
          fun j ↦ (combineAction i k b j).1 := by
        ext j
        by_cases hji : j = i
        · rcases hji with rfl; simp
        · simp [combineAction_ne, liftOther, hji]
      have heq2 : combineAction i l.1 (liftOther T i b) =
          fun j ↦ (combineAction i l b j).1 := by
        ext j
        by_cases hji : j = i
        · rcases hji with rfl; simp
        · simp [combineAction_ne, liftOther, hji]
      rw [tensorSlice_apply, tensorSlice_apply, extendSubgameWeights_apply_mem T q (hcomb k)]
      congr 1
      · rw [subgamePayoff_apply, subgamePayoff_apply, heq1, heq2]
      · exact congrArg q (funext fun j ↦ Subtype.ext (congr_fun heq1 j).symm)
  · intro a _ ha
    have hnot : ¬ ∀ j, a j ∈ T j.1 := fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hnot' : ¬ ∀ j, combineAction i k.1 a j ∈ T j := by
      intro hall
      apply hnot
      intro j
      have := hall j.1
      rwa [combineAction_ne i k.1 a j.2] at this
    simp [tensorSlice_apply, extendSubgameWeights_apply_not_mem T q hnot']

theorem incentiveForm_extendSubgameWeights_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (T : ∀ i, Finset (S i))
    (X : ι → (∀ j, S j) → ℝ) (q : (∀ j, ↥(T j)) → ℝ) {i : ι} {k : S i} (hk : k ∉ T i)
    (l : S i) :
    incentiveForm X i k l (tensorSlice (extendSubgameWeights T q) i k) = 0 := by
  have hzero : tensorSlice (extendSubgameWeights T q) i k = 0 := by
    ext a
    rw [tensorSlice_apply, Pi.zero_apply, extendSubgameWeights_apply_not_mem]
    intro hall
    exact hk (by simpa using hall i)
  rw [hzero, map_zero]

theorem correlatedPolytope_subset_extendSubgameWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ)
    (T : ∀ i, Finset (S i))
    (hsupp : ∀ p ∈ correlatedPolytope X, ∀ i (k : S i), k ∉ T i → tensorSlice p i k = 0) :
    correlatedPolytope X ⊆
      extendSubgameWeights T '' correlatedPolytope (subgamePayoff T X) := by
  intro p hp
  have hp' := mem_correlatedPolytope_iff.mp hp
  have hp_zero : ∀ a : ∀ j, S j, (¬ ∀ j, a j ∈ T j) → p a = 0 := by
    intro a hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hslice := hsupp p hp i (a i) hi
    have hca : combineAction i (a i) (fun j ↦ a j.1) = a := by
      ext j
      by_cases hji : j = i
      · rcases hji with rfl; simp
      · simp [hji]
    simpa [tensorSlice_apply, hca] using congr_fun hslice (fun j ↦ a j.1)
  let q : (∀ j, ↥(T j)) → ℝ := fun a ↦ p (fun j ↦ (a j).1)
  have hqp : extendSubgameWeights T q = p := by
    ext a
    by_cases ha : ∀ j, a j ∈ T j
    · simp [q, extendSubgameWeights_apply_mem T q ha]
    · simp [extendSubgameWeights_apply_not_mem T q ha, hp_zero a ha]
  refine ⟨q, ?_, hqp⟩
  rw [mem_correlatedPolytope_iff]
  refine ⟨(extendSubgameWeights_mem_simplexWeights_iff T).mp (hqp ▸ hp'.1), fun i k l ↦ ?_⟩
  rw [← incentiveForm_extendSubgameWeights_mem T X q, hqp]
  exact hp'.2 i k.1 l.1

end FullDimAndSubgames

end Papers.arxiv_2608_04924

end
