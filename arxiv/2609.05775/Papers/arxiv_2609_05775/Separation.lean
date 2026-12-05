module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew S. Scott, "Convexity from order: a
   theory of faces and generalized separation", arXiv:2609.05775,
   https://arxiv.org/abs/2609.05775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2609_05775.Dehomogenization
public import Papers.arxiv_2609_05775.Preorders

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE

/-!
# Generalized Separation, Separating Subspaces, and Separating Flats

This module formalizes the order-theoretic theory of separation for convex cones and convex sets
via oriented linear and affine maps, following Section 4 of Matthew S. Scott's *Convexity from
order: a theory of faces and generalized separation* (`arXiv:2609.05775`). All results are proved
under standard Lean axioms.

## Main declarations

- **Cone difference and hull helpers**: `mem_sup_neg_iff`, `coe_sup_neg`, `sup_neg_le_iff`,
  `mem_pointedCone_hull_of_convex`.
- **Separating subspaces and cone face decomposition**: `IsSeparatingSubspace`,
  `characterization_of_separating_subspaces`,
  `decomposition_of_faces_of_difference_of_convex_cones`.
- **Separating affine maps and separating flats**: `SeparatesAffine`, `IsSeparatingFlat`,
  `oriented_separation_of_convex_sets_homog`, `oriented_separation_of_convex_sets`,
  `isSeparatingFlat_iff_exists_separatingSubspace`,
  `characterization_of_the_separating_flats`.
- **Non-vacuity witnesses on `Fin 2 → ℝ`**: `posQuadrantCone`, `lowerQuadrantCone`,
  `xAxisSubspace`, `posTriangle`, `negTriangle`, and `xAxisFlat`, witnessing non-degenerate
  conic and affine separation along a shared boundary ray/edge.

## Source correspondence

- `\label{loc:body.separation}` (`\label{loc:characterization_of_separating_subspaces.statement}`):
  `IsSeparatingSubspace`, `characterization_of_separating_subspaces`.
- `\label{loc:decomposition_of_faces_of_difference_of_convex_cones.statement}`:
  `decomposition_of_faces_of_difference_of_convex_cones`.
- `\label{loc:body.separation.separating_flats}` (`\label{loc:separating_affine_maps.statement}`):
  `SeparatesAffine`, `IsSeparatingFlat`.
- `\label{loc:oriented_separation_of_convex_sets.statement}`:
  `oriented_separation_of_convex_sets_homog`, `oriented_separation_of_convex_sets`.
- `\label{loc:characterization_of_the_separating_flats.statement}`:
  `isSeparatingFlat_iff_exists_separatingSubspace`, `characterization_of_the_separating_flats`.

## Formalization notes

- In Theorem 4.5 (`\label{loc:characterization_of_the_separating_flats.statement}`) item 3, the
  hypothesis `(L : Set X).Nonempty` is required for equivalence with items 1, 2, and 4 when
  `(C ∩ D).Nonempty`, because the empty affine flat `⊥` is supporting for every convex set and
  satisfies `c - d ∈ (∅ : Set X) - ∅ → c ∈ ∅ ∧ d ∈ ∅` vacuously (`Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2609_05775

open scoped Pointwise

universe u

section ConeDifferenceHelpers

variable {W : Type u} [AddCommGroup W] [Module ℝ W]

/-- Membership in `K ⊔ (-G)` characterizes elements of the Minkowski difference `K - G`. -/
theorem mem_sup_neg_iff {K G : PointedCone ℝ W} {x : W} :
    x ∈ (K ⊔ (-G) : PointedCone ℝ W) ↔ ∃ k ∈ K, ∃ g ∈ G, k - g = x := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨k, hk, y, hy, rfl⟩
    rw [Submodule.mem_neg] at hy
    exact ⟨k, hk, -y, hy, sub_neg_eq_add k y⟩
  · rintro ⟨k, hk, g, hg, rfl⟩
    refine ⟨k, hk, -g, ?_, (sub_eq_add_neg k g).symm⟩
    simpa [Submodule.mem_neg] using hg

/-- The underlying set of `K ⊔ (-G)` is the pointwise difference `(K : Set W) - (G : Set W)`. -/
theorem coe_sup_neg (K G : PointedCone ℝ W) :
    ((K ⊔ (-G) : PointedCone ℝ W) : Set W) = (K : Set W) - (G : Set W) := by
  ext x
  rw [SetLike.mem_coe, mem_sup_neg_iff, Set.mem_sub]
  rfl

/-- Every difference `k - g` with `k ∈ K` and `g ∈ G` lies in `K ⊔ (-G)`. -/
theorem sub_mem_sup_neg {K G : PointedCone ℝ W} {k g : W} (hk : k ∈ K) (hg : g ∈ G) :
    k - g ∈ (K ⊔ (-G) : PointedCone ℝ W) :=
  mem_sup_neg_iff.2 ⟨k, hk, g, hg, rfl⟩

/-- `K ≤ K ⊔ (-G)`. -/
theorem le_sup_neg (K G : PointedCone ℝ W) : K ≤ K ⊔ (-G) := le_sup_left

/-- `-G ≤ K ⊔ (-G)`. -/
theorem neg_le_sup_neg (K G : PointedCone ℝ W) : -G ≤ K ⊔ (-G) := le_sup_right

/-- A preorder cone `P` satisfies `K ⊔ (-G) ≤ P` iff `∀ g ∈ G, ∀ k ∈ K, k - g ∈ P`
(i.e. `G ≤_P K`). -/
theorem sup_neg_le_iff {K G P : PointedCone ℝ W} :
    K ⊔ (-G) ≤ P ↔ ∀ g ∈ G, ∀ k ∈ K, k - g ∈ P := by
  constructor
  · intro hle g hg k hk
    exact hle (sub_mem_sup_neg hk hg)
  · intro h x hx
    obtain ⟨k, hk, g, hg, rfl⟩ := mem_sup_neg_iff.1 hx
    exact h g hg k hk

/-- For any convex set `S`, the cone hull `PointedCone.hull ℝ S` consists precisely of `0`
together with positive scalar multiples of elements of `S`. -/
theorem mem_pointedCone_hull_of_convex {S : Set W} (hS : Convex ℝ S) {z : W} :
    z ∈ PointedCone.hull ℝ S ↔ z = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ s ∈ S, z = r • s := by
  let K : PointedCone ℝ W :=
    { carrier := {w | w = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ s ∈ S, w = r • s}
      zero_mem' := Or.inl rfl
      smul_mem' := fun ⟨a, ha⟩ w hw => by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · exact Or.inl (zero_smul ℝ w)
        · rcases hw with rfl | ⟨r, hr, s, hs, rfl⟩
          · exact Or.inl (smul_zero a)
          · exact Or.inr ⟨a * r, mul_pos ha_pos hr, s, hs, (mul_smul a r s).symm⟩
      add_mem' := fun {w₁ w₂} hw₁ hw₂ => by
        rcases hw₁ with rfl | ⟨r₁, hr₁, s₁, hs₁, rfl⟩
        · simpa using hw₂
        · rcases hw₂ with rfl | ⟨r₂, hr₂, s₂, hs₂, rfl⟩
          · simpa using Or.inr ⟨r₁, hr₁, s₁, hs₁, rfl⟩
          · let s : ℝ := r₁ + r₂
            have hs : 0 < s := add_pos hr₁ hr₂
            refine Or.inr ⟨s, hs, (r₁ / s) • s₁ + (r₂ / s) • s₂, hS hs₁ hs₂
              (div_nonneg hr₁.le hs.le) (div_nonneg hr₂.le hs.le) ?_, ?_⟩
            · dsimp [s]
              rw [← add_div, div_self hs.ne']
            · rw [smul_add, smul_smul, smul_smul]
              dsimp [s]
              rw [mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne'] }
  have hle : PointedCone.hull ℝ S ≤ K := by
    rw [PointedCone.hull, Submodule.span_le]
    intro s hs
    exact Or.inr ⟨1, zero_lt_one, s, hs, (one_smul ℝ s).symm⟩
  constructor
  · intro hz
    exact hle hz
  · rintro (rfl | ⟨r, hr, s, hs, rfl⟩)
    · exact (PointedCone.hull ℝ S).zero_mem
    · exact (PointedCone.hull ℝ S).smul_mem hr.le (PointedCone.subset_hull hs)

/-- Nonnegative scalar multiple of `s ∈ S` lies in `PointedCone.hull ℝ S`. -/
theorem smul_mem_pointedCone_hull {S : Set W} {r : ℝ} (hr : 0 ≤ r) {s : W} (hs : s ∈ S) :
    r • s ∈ PointedCone.hull ℝ S :=
  (PointedCone.hull ℝ S).smul_mem hr (PointedCone.subset_hull hs)

end ConeDifferenceHelpers

section SeparatingSubspaces

variable {W : Type u} [AddCommGroup W] [Module ℝ W]

/-- A subspace `U` separates pointed cones `K` and `G` if `U = ker ψ` for some oriented linear
map `ψ : W →ₗ[ℝ] Y` satisfying `ψ(G) ≤ ψ(K)`. -/
def IsSeparatingSubspace (K G : PointedCone ℝ W) (U : Submodule ℝ W) : Prop :=
  ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
    (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (ψ : W →ₗ[ℝ] Y),
    (∀ g ∈ G, ∀ k ∈ K, ψ g ≤ ψ k) ∧ U = LinearMap.ker ψ

/-- Definitional unfolding of `IsSeparatingSubspace`. -/
theorem isSeparatingSubspace_def (K G : PointedCone ℝ W) (U : Submodule ℝ W) :
    IsSeparatingSubspace K G U =
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (ψ : W →ₗ[ℝ] Y),
        (∀ g ∈ G, ∀ k ∈ K, ψ g ≤ ψ k) ∧ U = LinearMap.ker ψ := rfl

/-- Characterization of `IsSeparatingSubspace`. -/
theorem isSeparatingSubspace_iff {K G : PointedCone ℝ W} {U : Submodule ℝ W} :
    IsSeparatingSubspace K G U ↔
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (ψ : W →ₗ[ℝ] Y),
        (∀ g ∈ G, ∀ k ∈ K, ψ g ≤ ψ k) ∧ U = LinearMap.ker ψ := Iff.rfl

/-- An oriented linear map `ψ` satisfies `ψ(G) ≤ ψ(K)` iff `ψ(G) ≤ 0 ≤ ψ(K)`. -/
theorem linear_sep_iff_nonpos_nonneg {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [PartialOrder Y] {K G : PointedCone ℝ W} (ψ : W →ₗ[ℝ] Y) :
    (∀ g ∈ G, ∀ k ∈ K, ψ g ≤ ψ k) ↔
      ((∀ g ∈ G, ψ g ≤ 0) ∧ (∀ k ∈ K, 0 ≤ ψ k)) := by
  constructor
  · intro h
    refine ⟨fun g hg => ?_, fun k hk => ?_⟩
    · simpa using h g hg 0 K.zero_mem
    · simpa using h 0 G.zero_mem k hk
  · rintro ⟨hG, hK⟩ g hg k hk
    exact (hG g hg).trans (hK k hk)

/-- Equivalence between `ψ(G) ≤ ψ(K)` and positivity of `ψ` on `K ⊔ (-G)`. -/
theorem linear_sep_iff_nonneg_sup_neg {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [PartialOrder Y] [IsOrderedAddMonoid Y]
    {K G : PointedCone ℝ W} (ψ : W →ₗ[ℝ] Y) :
    (∀ g ∈ G, ∀ k ∈ K, ψ g ≤ ψ k) ↔ ∀ z ∈ (K ⊔ (-G) : PointedCone ℝ W), 0 ≤ ψ z := by
  rw [linear_sep_iff_nonpos_nonneg]
  constructor
  · rintro ⟨hG, hK⟩ z hz
    obtain ⟨k, hk, g, hg, rfl⟩ := mem_sup_neg_iff.1 hz
    rw [map_sub, sub_nonneg]
    exact (hG g hg).trans (hK k hk)
  · intro h
    refine ⟨fun g hg => ?_, fun k hk => ?_⟩
    · have h0 : 0 ≤ ψ (-g) := h (-g) (neg_le_sup_neg K G (by simpa using hg))
      simpa [map_neg, neg_nonneg] using h0
    · exact h k (le_sup_neg K G hk)

/-- Fourfold characterization of separating subspaces of two pointed convex cones `K` and `G`
(`TFAE` of 4 statements). -/
theorem characterization_of_separating_subspaces
    (K G : PointedCone ℝ W) (U : Submodule ℝ W) :
    List.TFAE
      [ IsSupportingSubspace (K ⊔ (-G)) U,
        IsSeparatingSubspace K G U,
        ∃ P : PointedCone ℝ W, (∀ g ∈ G, ∀ k ∈ K, k - g ∈ P) ∧ U = P.lineal,
        IsSupportingSubspace K U ∧ IsSupportingSubspace G U ∧
          ∀ k ∈ K, ∀ g ∈ G, k - g ∈ U → k ∈ U ∧ g ∈ U ] := by
  tfae_have 1 → 2 := by
    rintro ⟨Y, _, _, _, _, _, ψ, hψ, hU⟩
    refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      ψ, (linear_sep_iff_nonneg_sup_neg ψ).2 hψ, hU⟩
  tfae_have 2 → 3 := by
    rintro ⟨Y, _, _, _, _, _, ψ, hψ, hU⟩
    refine ⟨(PointedCone.positive ℝ Y).comap ψ, fun g hg k hk => ?_, ?_⟩
    · rw [PointedCone.mem_comap, PointedCone.mem_positive, map_sub, sub_nonneg]
      exact hψ g hg k hk
    · ext x
      rw [hU, LinearMap.mem_ker, PointedCone.mem_lineal, PointedCone.mem_comap,
        PointedCone.mem_comap, PointedCone.mem_positive, PointedCone.mem_positive, map_neg,
        neg_nonneg]
      exact ⟨fun hx => ⟨hx.ge, hx.le⟩, fun ⟨h1, h2⟩ => le_antisymm h2 h1⟩
  tfae_have 3 → 4 := by
    rintro ⟨P, hP, rfl⟩
    have hKP : K ≤ P := fun k hk => by simpa using hP 0 G.zero_mem k hk
    have hnGP : -G ≤ P := fun x hx => by
      rw [Submodule.mem_neg] at hx
      simpa using hP (-x) (by simpa using hx) 0 K.zero_mem
    have hsupK : IsSupportingSubspace K P.lineal :=
      (isSupportingSubspace_iff_exists_lineal K P.lineal).2 ⟨P, hKP, rfl⟩
    have hsupG : IsSupportingSubspace (-G) P.lineal :=
      (isSupportingSubspace_iff_exists_lineal (-G) P.lineal).2 ⟨P, hnGP, rfl⟩
    have hsupG' : IsSupportingSubspace G P.lineal := by
      rw [isSupportingSubspace_iff_orderIdeal] at hsupG ⊢
      intro y z hz hyG hzyG
      have hny : -y ∈ (-G : PointedCone ℝ W) := by simpa using hyG
      have hnzny : -z - (-y) ∈ (-G : PointedCone ℝ W) := by
        simpa [sub_eq_add_neg, neg_add, add_comm] using hzyG
      exact (P.lineal.neg_mem_iff).1 (hsupG (-y) (-z) (P.lineal.neg_mem hz) hny hnzny)
    refine ⟨hsupK, hsupG', fun k hk g hg hkg => ?_⟩
    change k - g ∈ P.lineal at hkg
    rw [PointedCone.mem_lineal, neg_sub] at hkg
    have hk_mem : k ∈ P.lineal := by
      rw [PointedCone.mem_lineal]
      refine ⟨hKP hk, ?_⟩
      have heq : -k = (g - k) + (-g) := by abel
      rw [heq]
      exact P.add_mem hkg.2 (hnGP (by simpa using hg))
    have hg_mem : g ∈ P.lineal := by
      have heq : g = k - (k - g) := by abel
      rw [heq]
      exact P.lineal.sub_mem hk_mem (by
        rw [PointedCone.mem_lineal, neg_sub]
        exact hkg)
    exact ⟨hk_mem, hg_mem⟩
  tfae_have 4 → 1 := by
    rintro ⟨hsupK, hsupG, habsorb⟩
    rw [isSupportingSubspace_iff_orderIdeal] at hsupK hsupG ⊢
    intro x y hyU hx hsub
    obtain ⟨k₁, hk₁K, g₁, hg₁G, h1⟩ := mem_sup_neg_iff.1 hx
    obtain ⟨k₂, hk₂K, g₂, hg₂G, h2⟩ := mem_sup_neg_iff.1 hsub
    have hyeq : (k₁ + k₂) - (g₁ + g₂) = y := by
      calc
        (k₁ + k₂) - (g₁ + g₂) = (k₁ - g₁) + (k₂ - g₂) := by abel
        _ = x + (y - x) := by rw [h1, h2]
        _ = y := by abel
    have hyKG : (k₁ + k₂) - (g₁ + g₂) ∈ U := hyeq.symm ▸ hyU
    obtain ⟨hk12U, hg12U⟩ := habsorb (k₁ + k₂) (K.add_mem hk₁K hk₂K) (g₁ + g₂)
      (G.add_mem hg₁G hg₂G) hyKG
    have hk1U : k₁ ∈ U := by
      have hdiff : (k₁ + k₂) - k₁ = k₂ := by abel
      exact hsupK k₁ (k₁ + k₂) hk12U hk₁K (hdiff.symm ▸ hk₂K)
    have hg1U : g₁ ∈ U := by
      have hdiff : (g₁ + g₂) - g₁ = g₂ := by abel
      exact hsupG g₁ (g₁ + g₂) hg12U hg₁G (hdiff.symm ▸ hg₂G)
    rw [← h1]
    exact U.sub_mem hk1U hg1U
  tfae_finish

/-- Convenience equivalence: `U` separates `K` and `G` iff `U` supports `K ⊔ (-G)`. -/
theorem isSeparatingSubspace_iff_isSupportingSubspace (K G : PointedCone ℝ W)
    (U : Submodule ℝ W) :
    IsSeparatingSubspace K G U ↔ IsSupportingSubspace (K ⊔ (-G)) U :=
  (characterization_of_separating_subspaces K G U).out 2 1

/-- Convenience equivalence: `U` separates `K` and `G` iff `U = P.lineal` for a preorder cone `P`
with `G ≤_P K`. -/
theorem isSeparatingSubspace_iff_exists_lineal (K G : PointedCone ℝ W) (U : Submodule ℝ W) :
    IsSeparatingSubspace K G U ↔
      ∃ P : PointedCone ℝ W, (∀ g ∈ G, ∀ k ∈ K, k - g ∈ P) ∧ U = P.lineal :=
  (characterization_of_separating_subspaces K G U).out 2 3

/-- Convenience equivalence: `U` separates `K` and `G` iff `U` supports both `K` and `G` and
absorbs differences `k - g ∈ U`. -/
theorem isSeparatingSubspace_iff_absorb (K G : PointedCone ℝ W) (U : Submodule ℝ W) :
    IsSeparatingSubspace K G U ↔
      IsSupportingSubspace K U ∧ IsSupportingSubspace G U ∧
        ∀ k ∈ K, ∀ g ∈ G, k - g ∈ U → k ∈ U ∧ g ∈ U :=
  (characterization_of_separating_subspaces K G U).out 2 4

/-- Any face `F` of `K ⊔ (-G)` decomposes as `F = (F ⊓ K) ⊔ (-((-F) ⊓ G))` where `F ⊓ K` is
a face of `K` and `(-F) ⊓ G` is a face of `G`, and any supporting subspace `U` cutting out `F`
also cuts out `F ⊓ K` and `(-F) ⊓ G`. -/
theorem decomposition_of_faces_of_difference_of_convex_cones
    {K G F : PointedCone ℝ W} (hF : F.IsFaceOf (K ⊔ (-G))) :
    (F ⊓ K).IsFaceOf K ∧
      ((-F) ⊓ G).IsFaceOf G ∧
      F = (F ⊓ K) ⊔ (-((-F) ⊓ G)) ∧
      (∀ U : Submodule ℝ W, IsSupportingSubspace (K ⊔ (-G)) U →
        F = (K ⊔ (-G)) ⊓ PointedCone.ofSubmodule U →
        F ⊓ K = K ⊓ PointedCone.ofSubmodule U ∧ (-F) ⊓ G = G ⊓ PointedCone.ofSubmodule U) := by
  have hpart : ∀ U : Submodule ℝ W, IsSupportingSubspace (K ⊔ (-G)) U →
      F = (K ⊔ (-G)) ⊓ PointedCone.ofSubmodule U →
      F ⊓ K = K ⊓ PointedCone.ofSubmodule U ∧ (-F) ⊓ G = G ⊓ PointedCone.ofSubmodule U := by
    intro U _ hFU
    have hFK : F ⊓ K = K ⊓ PointedCone.ofSubmodule U := by
      apply le_antisymm
      · refine le_inf inf_le_right ?_
        calc
          F ⊓ K ≤ F := inf_le_left
          _ = (K ⊔ (-G)) ⊓ PointedCone.ofSubmodule U := hFU
          _ ≤ PointedCone.ofSubmodule U := inf_le_right
      · refine le_inf ?_ inf_le_left
        rw [hFU]
        exact inf_le_inf_right (PointedCone.ofSubmodule U) (le_sup_neg K G)
    have hFG : (-F) ⊓ G = G ⊓ PointedCone.ofSubmodule U := by
      apply le_antisymm
      · refine le_inf inf_le_right ?_
        intro g hg
        have hng : -g ∈ F := by simpa [Submodule.mem_neg] using hg.1
        rw [hFU, Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff] at hng
        simpa [PointedCone.mem_ofSubmodule_iff] using U.neg_mem hng.2
      · refine le_inf ?_ inf_le_left
        intro g hg
        rw [Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff] at hg
        rw [Submodule.mem_neg, hFU, Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff]
        exact ⟨neg_le_sup_neg K G (by simpa [Submodule.mem_neg] using hg.1), U.neg_mem hg.2⟩
    exact ⟨hFK, hFG⟩
  obtain ⟨Y, _, _, _, _, _, ψ, hψ, hFker⟩ :=
    (isFaceOf_iff_isConeFaceByKernel hF.le).1 hF
  let U : Submodule ℝ W := LinearMap.ker ψ
  have hsupU : IsSupportingSubspace (K ⊔ (-G)) U :=
    ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ψ, hψ, rfl⟩
  have hsepU : IsSeparatingSubspace K G U :=
    (isSeparatingSubspace_iff_isSupportingSubspace K G U).2 hsupU
  obtain ⟨hsupK, hsupG, habsorb⟩ := (isSeparatingSubspace_iff_absorb K G U).1 hsepU
  obtain ⟨hFK, hFG⟩ := hpart U hsupU hFker
  refine ⟨?_, ?_, ?_, hpart⟩
  · rw [hFK]
    exact (isSupportingSubspace_iff_inf_isFaceOf K U).1 hsupK
  · rw [hFG]
    exact (isSupportingSubspace_iff_inf_isFaceOf G U).1 hsupG
  · rw [hFK, hFG, hFker]
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff] at hx
      obtain ⟨k, hk, g, hg, rfl⟩ := mem_sup_neg_iff.1 hx.1
      obtain ⟨hkU, hgU⟩ := habsorb k hk g hg hx.2
      exact sub_mem_sup_neg ⟨hk, hkU⟩ ⟨hg, hgU⟩
    · refine sup_le (inf_le_inf_right _ (le_sup_neg K G)) ?_
      intro x hx
      rw [Submodule.mem_neg, Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff] at hx
      have hxU : x ∈ U := by simpa using U.neg_mem hx.2
      exact ⟨neg_le_sup_neg K G (by simpa [Submodule.mem_neg] using hx.1), hxU⟩

end SeparatingSubspaces

section SeparatingFlats

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- An affine map `f : X →ᵃ[ℝ] Y` into a partially ordered vector space separates convex sets
`C` and `D` (from `D` to `C`) when `f(D) ≤ 0 ≤ f(C)`. -/
def SeparatesAffine {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [PartialOrder Y]
    (C D : Set X) (f : X →ᵃ[ℝ] Y) : Prop :=
  (∀ d ∈ D, f d ≤ 0) ∧ (∀ c ∈ C, 0 ≤ f c)

/-- Definitional unfolding of `SeparatesAffine`. -/
theorem separatesAffine_def {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [PartialOrder Y]
    (C D : Set X) (f : X →ᵃ[ℝ] Y) :
    SeparatesAffine C D f = ((∀ d ∈ D, f d ≤ 0) ∧ (∀ c ∈ C, 0 ≤ f c)) := rfl

/-- Characterization of `SeparatesAffine`. -/
@[simp]
theorem separatesAffine_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [PartialOrder Y]
    {C D : Set X} {f : X →ᵃ[ℝ] Y} :
    SeparatesAffine C D f ↔ (∀ d ∈ D, f d ≤ 0) ∧ (∀ c ∈ C, 0 ≤ f c) := Iff.rfl

private theorem affineMap_neg_apply {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (f : X →ᵃ[ℝ] Y) (x : X) : (-f) x = -f x := by
  simp

/-- Negating `f` reverses the roles of `C` and `D` in `SeparatesAffine`. -/
theorem separatesAffine_neg_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] {C D : Set X} {f : X →ᵃ[ℝ] Y} :
    SeparatesAffine D C f ↔ SeparatesAffine C D (-f) := by
  simp only [separatesAffine_iff, affineMap_neg_apply, neg_nonpos, neg_nonneg, and_comm]

/-- An affine subspace `L` is a separating flat of `C` and `D` if `L = f ⁻¹' {0}` for some
oriented affine map `f : X →ᵃ[ℝ] Y` satisfying `f(D) ≤ 0 ≤ f(C)`. -/
def IsSeparatingFlat (C D : Set X) (L : AffineSubspace ℝ X) : Prop :=
  ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
    (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (f : X →ᵃ[ℝ] Y),
    SeparatesAffine C D f ∧ (L : Set X) = f ⁻¹' {0}

/-- Definitional unfolding of `IsSeparatingFlat`. -/
theorem isSeparatingFlat_def (C D : Set X) (L : AffineSubspace ℝ X) :
    IsSeparatingFlat C D L =
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (f : X →ᵃ[ℝ] Y),
        SeparatesAffine C D f ∧ (L : Set X) = f ⁻¹' {0} := rfl

/-- Characterization of `IsSeparatingFlat`. -/
theorem isSeparatingFlat_iff {C D : Set X} {L : AffineSubspace ℝ X} :
    IsSeparatingFlat C D L ↔
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (f : X →ᵃ[ℝ] Y),
        SeparatesAffine C D f ∧ (L : Set X) = f ⁻¹' {0} := Iff.rfl

/-- An affine map `f` separates `C` and `D` iff its homogenization `homogLinearMapEquiv f`
separates `homogPointedCone C` and `homogPointedCone D`. -/
theorem oriented_separation_of_convex_sets_homog {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [PartialOrder Y] [IsOrderedAddMonoid Y] [IsOrderedModule ℝ Y]
    {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) (f : X →ᵃ[ℝ] Y) :
    SeparatesAffine C D f ↔
      ∀ g ∈ homogPointedCone D, ∀ k ∈ homogPointedCone C,
        homogLinearMapEquiv f g ≤ homogLinearMapEquiv f k := by
  let ψ := homogLinearMapEquiv f
  rw [linear_sep_iff_nonpos_nonneg ψ]
  have hCiff : (∀ k ∈ homogPointedCone C, 0 ≤ ψ k) ↔ ∀ c ∈ C, 0 ≤ f c :=
    preservation_of_orientation_in_dehomogenization_affine hC f
  have hDiff : (∀ g ∈ homogPointedCone D, ψ g ≤ 0) ↔ ∀ d ∈ D, f d ≤ 0 := by
    have hneg := preservation_of_orientation_in_dehomogenization_affine hD (-f)
    have hlin : homogLinearMapEquiv (-f) = -ψ := by
      apply LinearMap.ext
      intro z
      simp only [ψ, homogLinearMapEquiv_apply, affineMap_neg_apply, LinearMap.neg_apply, smul_neg]
      abel
    rw [hlin] at hneg
    simpa [LinearMap.neg_apply, affineMap_neg_apply, neg_nonneg] using hneg
  exact (and_congr hDiff hCiff).symm

/-- Fourfold characterization of when an oriented affine map `f` separates intersecting convex
sets `C` and `D` (`TFAE` of 4 statements when `(C ∩ D).Nonempty`). -/
theorem oriented_separation_of_convex_sets {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [PartialOrder Y] [IsOrderedAddMonoid Y] [IsOrderedModule ℝ Y]
    {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty)
    (f : X →ᵃ[ℝ] Y) :
    List.TFAE
      [ SeparatesAffine C D f,
        ∀ g ∈ homogPointedCone D, ∀ k ∈ homogPointedCone C,
          homogLinearMapEquiv f g ≤ homogLinearMapEquiv f k,
        (∀ z ∈ C - D, 0 ≤ f.linear z) ∧
          (∀ x₀ ∈ C ∩ D, ∀ x : X, f x = f.linear (x - x₀)),
        ∀ x₀ ∈ C ∩ D,
          (∀ g ∈ PointedCone.hull ℝ ((· - x₀) '' D),
            ∀ k ∈ PointedCone.hull ℝ ((· - x₀) '' C), f.linear g ≤ f.linear k) ∧
            (∀ x : X, f x = f.linear (x - x₀)) ] := by
  tfae_have 1 → 2 := (oriented_separation_of_convex_sets_homog hC hD f).1
  tfae_have 2 → 1 := (oriented_separation_of_convex_sets_homog hC hD f).2
  tfae_have 1 → 3 := by
    rintro ⟨hDle, hCle⟩
    refine ⟨?_, ?_⟩
    · rintro z ⟨c, hc, d, hd, rfl⟩
      change 0 ≤ f.linear (c - d)
      rw [← vsub_eq_sub, f.linear_apply_vsub, vsub_eq_sub, sub_nonneg]
      exact (hDle d hd).trans (hCle c hc)
    · intro x₀ hx₀ x
      have hfx₀ : f x₀ = 0 := le_antisymm (hDle x₀ hx₀.2) (hCle x₀ hx₀.1)
      exact affineMap_eq_linear_sub_of_mem_ker hfx₀ x
  tfae_have 3 → 1 := by
    rintro ⟨hCDpos, hform⟩
    obtain ⟨x₀, hx₀⟩ := hCD
    refine ⟨fun d hd => ?_, fun c hc => ?_⟩
    · rw [hform x₀ hx₀ d, ← neg_sub x₀ d, map_neg, neg_nonpos]
      exact hCDpos (x₀ - d) ⟨x₀, hx₀.1, d, hd, rfl⟩
    · rw [hform x₀ hx₀ c]
      exact hCDpos (c - x₀) ⟨c, hc, x₀, hx₀.2, rfl⟩
  tfae_have 1 → 4 := by
    rintro ⟨hDle, hCle⟩ x₀ hx₀
    have hfx₀ : f x₀ = 0 := le_antisymm (hDle x₀ hx₀.2) (hCle x₀ hx₀.1)
    have hform : ∀ x : X, f x = f.linear (x - x₀) := affineMap_eq_linear_sub_of_mem_ker hfx₀
    refine ⟨(linear_sep_iff_nonpos_nonneg f.linear).2 ⟨fun g hg => ?_, fun k hk => ?_⟩, hform⟩
    · have hDconv : Convex ℝ ((· - x₀) '' D) := by
        convert hD.translate (-x₀) using 1
        ext y
        simp [sub_eq_add_neg, add_comm]
      rw [mem_pointedCone_hull_of_convex hDconv] at hg
      rcases hg with rfl | ⟨r, hr, y, ⟨d, hd, rfl⟩, rfl⟩
      · simp
      · rw [map_smul, ← hform d]
        exact smul_nonpos_of_nonneg_of_nonpos hr.le (hDle d hd)
    · have hCconv : Convex ℝ ((· - x₀) '' C) := by
        convert hC.translate (-x₀) using 1
        ext y
        simp [sub_eq_add_neg, add_comm]
      rw [mem_pointedCone_hull_of_convex hCconv] at hk
      rcases hk with rfl | ⟨r, hr, y, ⟨c, hc, rfl⟩, rfl⟩
      · simp
      · rw [map_smul, ← hform c]
        exact smul_nonneg hr.le (hCle c hc)
  tfae_have 4 → 1 := by
    intro h4
    obtain ⟨x₀, hx₀⟩ := hCD
    obtain ⟨hsep, hform⟩ := h4 x₀ hx₀
    obtain ⟨hDle, hCle⟩ := (linear_sep_iff_nonpos_nonneg f.linear).1 hsep
    refine ⟨fun d hd => ?_, fun c hc => ?_⟩
    · rw [hform d]
      exact hDle (d - x₀) (PointedCone.subset_hull ⟨d, hd, rfl⟩)
    · rw [hform c]
      exact hCle (c - x₀) (PointedCone.subset_hull ⟨c, hc, rfl⟩)
  tfae_finish

/-- A flat `L` separates convex sets `C` and `D` iff `L` is the `γ₁`-dehomogenization of a
separating subspace of `homogPointedCone C` and `homogPointedCone D`. -/
theorem isSeparatingFlat_iff_exists_separatingSubspace
    {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) (L : AffineSubspace ℝ X) :
    IsSeparatingFlat C D L ↔
      ∃ U : Submodule ℝ (X × ℝ),
        IsSeparatingSubspace (homogPointedCone C) (homogPointedCone D) U ∧
          (L : Set X) = gamma1 X ⁻¹' (U : Set (X × ℝ)) := by
  constructor
  · rintro ⟨Y, _, _, _, _, _, f, hf, hL⟩
    refine ⟨LinearMap.ker (homogLinearMapEquiv f),
      ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        homogLinearMapEquiv f,
        (oriented_separation_of_convex_sets_homog hC hD f).1 hf, rfl⟩, ?_⟩
    rw [hL, dehomogenization_of_kernels f]
  · rintro ⟨U, ⟨Y, _, _, _, _, _, ψ, hψ, hU⟩, hL⟩
    refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      homogLinearMapEquiv.symm ψ, ?_, ?_⟩
    · rw [oriented_separation_of_convex_sets_homog hC hD]
      simpa using hψ
    · rw [hL, hU, dehomogenization_of_kernels_linear ψ]

private theorem affineSubspace_coe_sub_coe {L : AffineSubspace ℝ X} (hL : (L : Set X).Nonempty) :
    (L : Set X) - (L : Set X) = (L.direction : Set X) := by
  obtain ⟨x₀, hx₀⟩ := hL
  ext v
  simp only [Set.mem_sub, SetLike.mem_coe]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact AffineSubspace.vsub_mem_direction ha hb
  · intro hv
    refine ⟨v + x₀, ?_, x₀, hx₀, add_sub_cancel_right v x₀⟩
    exact (AffineSubspace.vadd_mem_iff_mem_direction v hx₀).2 hv

/-- Fourfold characterization of separating flats of intersecting convex sets `C` and `D` (`TFAE`
when `(C ∩ D).Nonempty`, with the required nonemptiness guard on `L` in item 3). -/
theorem characterization_of_the_separating_flats
    {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty)
    (L : AffineSubspace ℝ X) :
    List.TFAE
      [ ∃ U : Submodule ℝ (X × ℝ),
          IsSeparatingSubspace (homogPointedCone C) (homogPointedCone D) U ∧
            (L : Set X) = gamma1 X ⁻¹' (U : Set (X × ℝ)),
        IsSeparatingFlat C D L,
        (L : Set X).Nonempty ∧ IsSupportingFlat C L ∧ IsSupportingFlat D L ∧
          ∀ c ∈ C, ∀ d ∈ D, c - d ∈ (L : Set X) - (L : Set X) → c ∈ L ∧ d ∈ L,
        ∃ Ltilde : Submodule ℝ X,
          IsSupportingSubspace (PointedCone.hull ℝ (C - D)) Ltilde ∧
            (L : Set X) = (Ltilde : Set X) + (C ∩ D) ] := by
  tfae_have 1 → 2 := (isSeparatingFlat_iff_exists_separatingSubspace hC hD L).2
  tfae_have 2 → 1 := (isSeparatingFlat_iff_exists_separatingSubspace hC hD L).1
  tfae_have 2 → 3 := by
    rintro ⟨Y, _, _, _, _, _, f, ⟨hDle, hCle⟩, hL⟩
    obtain ⟨x₀, hx₀C, hx₀D⟩ := hCD
    have hfx₀ : f x₀ = 0 := le_antisymm (hDle x₀ hx₀D) (hCle x₀ hx₀C)
    have hLne : (L : Set X).Nonempty := ⟨x₀, by rw [hL]; exact hfx₀⟩
    have hsupC : IsSupportingFlat C L :=
      ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        f, hCle, hL⟩
    have hsupD : IsSupportingFlat D L :=
      ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        -f, fun d hd => by rw [affineMap_neg_apply, neg_nonneg]; exact hDle d hd,
        by ext x; simp [hL]⟩
    refine ⟨hLne, hsupC, hsupD, fun c hc d hd hsub => ?_⟩
    obtain ⟨l₁, hl₁, l₂, hl₂, hcd⟩ := hsub
    change l₁ ∈ (L : Set X) at hl₁
    change l₂ ∈ (L : Set X) at hl₂
    rw [hL, Set.mem_preimage, Set.mem_singleton_iff] at hl₁ hl₂
    have hlin0 : f.linear (c - d) = 0 := by
      change l₁ - l₂ = c - d at hcd
      rw [← hcd, ← vsub_eq_sub, f.linear_apply_vsub, vsub_eq_sub, hl₁, hl₂, sub_zero]
    have hfc_eq_d : f c = f d := by
      have hv := f.linear_apply_vsub c d
      rw [vsub_eq_sub, vsub_eq_sub, hlin0] at hv
      exact sub_eq_zero.mp hv.symm
    have hfc0 : f c = 0 := le_antisymm (hfc_eq_d ▸ hDle d hd) (hCle c hc)
    have hfd0 : f d = 0 := hfc_eq_d ▸ hfc0
    change c ∈ (L : Set X) ∧ d ∈ (L : Set X)
    rw [hL]
    exact ⟨hfc0, hfd0⟩
  tfae_have 3 → 2 := by
    rintro ⟨hLne, hsupC, hsupD, habsorb⟩
    obtain ⟨x₀, hx₀CD⟩ := hCD
    have hx₀L : x₀ ∈ L := (habsorb x₀ hx₀CD.1 x₀ hx₀CD.2 (by
      obtain ⟨y, hy⟩ := hLne
      exact ⟨y, hy, y, hy, (sub_self y).trans (sub_self x₀).symm⟩)).1
    let Ltilde : Submodule ℝ X := L.direction
    have hC' : Convex ℝ ((· - x₀) '' C) := by
      convert hC.translate (-x₀) using 1
      ext y
      simp [sub_eq_add_neg, add_comm]
    have hD' : Convex ℝ ((· - x₀) '' D) := by
      convert hD.translate (-x₀) using 1
      ext y
      simp [sub_eq_add_neg, add_comm]
    let K' : PointedCone ℝ X := PointedCone.hull ℝ ((· - x₀) '' C)
    let G' : PointedCone ℝ X := PointedCone.hull ℝ ((· - x₀) '' D)
    have hmemL_iff : ∀ z : X, z + x₀ ∈ L ↔ z ∈ Ltilde := fun z => by
      simpa [Ltilde] using AffineSubspace.vadd_mem_iff_mem_direction z hx₀L
    have hsupK' : IsSupportingSubspace K' Ltilde := by
      rw [isSupportingSubspace_iff_orderIdeal]
      intro y z hz hyK' hzyK'
      change y ∈ PointedCone.hull ℝ ((· - x₀) '' C) at hyK'
      change z - y ∈ PointedCone.hull ℝ ((· - x₀) '' C) at hzyK'
      rw [mem_pointedCone_hull_of_convex hC'] at hyK' hzyK'
      rcases hyK' with rfl | ⟨r₁, hr₁, _, ⟨c₁, hc₁, rfl⟩, rfl⟩
      · exact Ltilde.zero_mem
      rcases hzyK' with h0 | ⟨r₂, hr₂, _, ⟨c₂, hc₂, rfl⟩, hzy⟩
      · have hyz : r₁ • (c₁ - x₀) = z := (sub_eq_zero.mp h0).symm
        rw [hyz]
        exact hz
      · have hz_eq : z = r₁ • (c₁ - x₀) + r₂ • (c₂ - x₀) := by
          rw [← hzy]
          abel
        let s : ℝ := r₁ + r₂
        have hs : 0 < s := add_pos hr₁ hr₂
        let cmid : X := (r₁ / s) • c₁ + (r₂ / s) • c₂
        have hcmidC : cmid ∈ C :=
          hC hc₁ hc₂ (div_nonneg hr₁.le hs.le) (div_nonneg hr₂.le hs.le) (by
            dsimp [s]
            rw [← add_div, div_self hs.ne'])
        have hcmid_eq : s • (cmid - x₀) = z := by
          rw [hz_eq]
          dsimp [cmid]
          rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne',
            mul_div_cancel₀ _ hs.ne']
          have hsx : s • x₀ = r₁ • x₀ + r₂ • x₀ := add_smul r₁ r₂ x₀
          rw [hsx, smul_sub, smul_sub]
          abel
        have hcmid_sub : cmid - x₀ ∈ Ltilde := by
          have hz' : cmid - x₀ = s⁻¹ • z := by
            rw [← hcmid_eq, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
          rw [hz']
          exact Ltilde.smul_mem s⁻¹ hz
        have hcmidL : cmid ∈ L := by
          have h1 : (cmid - x₀) + x₀ = cmid := sub_add_cancel cmid x₀
          exact h1 ▸ (hmemL_iff (cmid - x₀)).2 hcmid_sub
        have hCdiff : Convex ℝ (C \ (L : Set X)) :=
          (isSupportingFlat_iff_convex_sdiff hC L).1 hsupC
        by_contra hc₁not
        have hc₁sdiff : c₁ ∈ C \ (L : Set X) :=
          ⟨hc₁, fun hc₁L => hc₁not ((hmemL_iff (c₁ - x₀)).1 (by
            simpa [sub_add_cancel] using hc₁L) |> fun h => Ltilde.smul_mem r₁ h)⟩
        have hc₂L : c₂ ∉ (L : Set X) := fun hc₂L => by
          have hc₂sub : c₂ - x₀ ∈ Ltilde := (hmemL_iff (c₂ - x₀)).1 (by simpa using hc₂L)
          have hyz2 : r₁ • (c₁ - x₀) = z - r₂ • (c₂ - x₀) := eq_sub_of_add_eq hz_eq.symm
          exact hc₁not (hyz2 ▸ Ltilde.sub_mem hz (Ltilde.smul_mem r₂ hc₂sub))
        have hbad := hCdiff hc₁sdiff ⟨hc₂, hc₂L⟩
          (div_nonneg hr₁.le hs.le) (div_nonneg hr₂.le hs.le) (by
            dsimp [s]
            rw [← add_div, div_self hs.ne'])
        exact hbad.2 hcmidL
    have hsupG' : IsSupportingSubspace G' Ltilde := by
      rw [isSupportingSubspace_iff_orderIdeal]
      intro y z hz hyG' hzyG'
      change y ∈ PointedCone.hull ℝ ((· - x₀) '' D) at hyG'
      change z - y ∈ PointedCone.hull ℝ ((· - x₀) '' D) at hzyG'
      rw [mem_pointedCone_hull_of_convex hD'] at hyG' hzyG'
      rcases hyG' with rfl | ⟨r₁, hr₁, _, ⟨d₁, hd₁, rfl⟩, rfl⟩
      · exact Ltilde.zero_mem
      rcases hzyG' with h0 | ⟨r₂, hr₂, _, ⟨d₂, hd₂, rfl⟩, hzy⟩
      · have hyz : r₁ • (d₁ - x₀) = z := (sub_eq_zero.mp h0).symm
        rw [hyz]
        exact hz
      · have hz_eq : z = r₁ • (d₁ - x₀) + r₂ • (d₂ - x₀) := by
          rw [← hzy]
          abel
        let s : ℝ := r₁ + r₂
        have hs : 0 < s := add_pos hr₁ hr₂
        let dmid : X := (r₁ / s) • d₁ + (r₂ / s) • d₂
        have hdmidD : dmid ∈ D :=
          hD hd₁ hd₂ (div_nonneg hr₁.le hs.le) (div_nonneg hr₂.le hs.le) (by
            dsimp [s]
            rw [← add_div, div_self hs.ne'])
        have hdmid_eq : s • (dmid - x₀) = z := by
          rw [hz_eq]
          dsimp [dmid]
          rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne',
            mul_div_cancel₀ _ hs.ne']
          have hsx : s • x₀ = r₁ • x₀ + r₂ • x₀ := add_smul r₁ r₂ x₀
          rw [hsx, smul_sub, smul_sub]
          abel
        have hdmid_sub : dmid - x₀ ∈ Ltilde := by
          have hz' : dmid - x₀ = s⁻¹ • z := by
            rw [← hdmid_eq, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
          rw [hz']
          exact Ltilde.smul_mem s⁻¹ hz
        have hdmidL : dmid ∈ L := by
          have h1 : (dmid - x₀) + x₀ = dmid := sub_add_cancel dmid x₀
          exact h1 ▸ (hmemL_iff (dmid - x₀)).2 hdmid_sub
        have hDdiff : Convex ℝ (D \ (L : Set X)) :=
          (isSupportingFlat_iff_convex_sdiff hD L).1 hsupD
        by_contra hd₁not
        have hd₁sdiff : d₁ ∈ D \ (L : Set X) :=
          ⟨hd₁, fun hd₁L => hd₁not ((hmemL_iff (d₁ - x₀)).1 (by
            simpa [sub_add_cancel] using hd₁L) |> fun h => Ltilde.smul_mem r₁ h)⟩
        have hd₂L : d₂ ∉ (L : Set X) := fun hd₂L => by
          have hd₂sub : d₂ - x₀ ∈ Ltilde := (hmemL_iff (d₂ - x₀)).1 (by simpa using hd₂L)
          have hyz2 : r₁ • (d₁ - x₀) = z - r₂ • (d₂ - x₀) := eq_sub_of_add_eq hz_eq.symm
          exact hd₁not (hyz2 ▸ Ltilde.sub_mem hz (Ltilde.smul_mem r₂ hd₂sub))
        have hbad := hDdiff hd₁sdiff ⟨hd₂, hd₂L⟩
          (div_nonneg hr₁.le hs.le) (div_nonneg hr₂.le hs.le) (by
            dsimp [s]
            rw [← add_div, div_self hs.ne'])
        exact hbad.2 hdmidL
    have habsorb' : ∀ k ∈ K', ∀ g ∈ G', k - g ∈ Ltilde → k ∈ Ltilde ∧ g ∈ Ltilde := by
      intro k hk g hg hkg
      change k ∈ PointedCone.hull ℝ ((· - x₀) '' C) at hk
      change g ∈ PointedCone.hull ℝ ((· - x₀) '' D) at hg
      rw [mem_pointedCone_hull_of_convex hC'] at hk
      rw [mem_pointedCone_hull_of_convex hD'] at hg
      rcases hk with rfl | ⟨r₁, hr₁, _, ⟨c, hc, rfl⟩, rfl⟩
      · have hgL : g ∈ Ltilde := by simpa using Ltilde.neg_mem hkg
        exact ⟨Ltilde.zero_mem, hgL⟩
      rcases hg with rfl | ⟨r₂, hr₂, _, ⟨d, hd, rfl⟩, rfl⟩
      · simp only [sub_zero] at hkg
        exact ⟨hkg, Ltilde.zero_mem⟩
      let s : ℝ := r₁ + r₂
      have hs : 0 < s := add_pos hr₁ hr₂
      let c' : X := (r₁ / s) • c + (r₂ / s) • x₀
      let d' : X := (r₂ / s) • d + (r₁ / s) • x₀
      have hc'C : c' ∈ C := hC hc hx₀CD.1 (div_nonneg hr₁.le hs.le) (div_nonneg hr₂.le hs.le) (by
        dsimp [s]; rw [← add_div, div_self hs.ne'])
      have hd'D : d' ∈ D := hD hd hx₀CD.2 (div_nonneg hr₂.le hs.le) (div_nonneg hr₁.le hs.le) (by
        dsimp [s]; rw [← add_div, add_comm r₂ r₁, div_self hs.ne'])
      have hcd'_eq : s • (c' - d') = r₁ • (c - x₀) - r₂ • (d - x₀) := by
        dsimp [c', d']
        rw [smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne', smul_sub r₁ c x₀, smul_sub r₂ d x₀]
        abel
      have hcd'L : c' - d' ∈ (L : Set X) - (L : Set X) := by
        rw [affineSubspace_coe_sub_coe hLne, SetLike.mem_coe]
        have heq : c' - d' = s⁻¹ • (r₁ • (c - x₀) - r₂ • (d - x₀)) := by
          rw [← hcd'_eq, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
        exact heq ▸ Ltilde.smul_mem s⁻¹ hkg
      obtain ⟨hc'L, hd'L⟩ := habsorb c' hc'C d' hd'D hcd'L
      have hc'sub : c' - x₀ ∈ Ltilde := by
        have h1 : (c' - x₀) + x₀ = c' := sub_add_cancel c' x₀
        exact (hmemL_iff (c' - x₀)).1 (h1.symm ▸ hc'L)
      have hd'sub : d' - x₀ ∈ Ltilde := by
        have h1 : (d' - x₀) + x₀ = d' := sub_add_cancel d' x₀
        exact (hmemL_iff (d' - x₀)).1 (h1.symm ▸ hd'L)
      have hsc : r₁ • (c - x₀) = s • (c' - x₀) := by
        dsimp [c']
        rw [smul_sub r₁ c x₀, smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne',
          mul_div_cancel₀ _ hs.ne', show s • x₀ = r₁ • x₀ + r₂ • x₀ from add_smul r₁ r₂ x₀]
        abel
      have hsd : r₂ • (d - x₀) = s • (d' - x₀) := by
        dsimp [d']
        rw [smul_sub r₂ d x₀, smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne',
          mul_div_cancel₀ _ hs.ne', show s • x₀ = r₁ • x₀ + r₂ • x₀ from add_smul r₁ r₂ x₀]
        abel
      exact ⟨hsc ▸ Ltilde.smul_mem s hc'sub, hsd ▸ Ltilde.smul_mem s hd'sub⟩
    have hsep : IsSeparatingSubspace K' G' Ltilde :=
      (isSeparatingSubspace_iff_absorb K' G' Ltilde).2 ⟨hsupK', hsupG', habsorb'⟩
    obtain ⟨Y, _, _, _, _, _, A, hAsep, hAL⟩ := hsep
    obtain ⟨hAD, hAC⟩ := (linear_sep_iff_nonpos_nonneg A).1 hAsep
    let f : X →ᵃ[ℝ] Y :=
      { toFun := fun x => A (x - x₀)
        linear := A
        map_vadd' := fun p v => by
          rw [vadd_eq_add, vadd_eq_add, add_sub_assoc, map_add, add_comm (A v)] }
    refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      f, ⟨fun d hd => ?_, fun c hc => ?_⟩, ?_⟩
    · exact hAD (d - x₀) (PointedCone.subset_hull ⟨d, hd, rfl⟩)
    · exact hAC (c - x₀) (PointedCone.subset_hull ⟨c, hc, rfl⟩)
    · ext x
      simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff, f, AffineMap.coe_mk]
      have hx_iff : x - x₀ ∈ Ltilde ↔ x ∈ L := by
        simpa [sub_add_cancel] using (hmemL_iff (x - x₀)).symm
      rw [← hx_iff, hAL, LinearMap.mem_ker]
  tfae_have 2 → 4 := by
    rintro ⟨Y, _, _, _, _, _, f, hf, hL⟩
    obtain ⟨hCDpos, hform⟩ := (oriented_separation_of_convex_sets hC hD hCD f).out 1 3 |>.1 hf
    have hhull : ∀ z ∈ PointedCone.hull ℝ (C - D), 0 ≤ f.linear z := by
      intro z hz
      rw [mem_pointedCone_hull_of_convex (hC.sub hD)] at hz
      rcases hz with rfl | ⟨r, hr, w, hw, rfl⟩
      · simp
      · rw [map_smul]
        exact smul_nonneg hr.le (hCDpos w hw)
    refine ⟨LinearMap.ker f.linear,
      ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        f.linear, hhull, rfl⟩, ?_⟩
    rcases id hCD with ⟨x₀, hx₀⟩
    ext x
    rw [hL, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_add]
    constructor
    · intro hfx
      refine ⟨x - x₀, ?_, x₀, hx₀, sub_add_cancel x x₀⟩
      change f.linear (x - x₀) = 0
      rwa [← hform x₀ hx₀ x]
    · rintro ⟨v, hv, y, hy, rfl⟩
      change f.linear v = 0 at hv
      rw [hform y hy (v + y), add_sub_cancel_right]
      exact hv
  tfae_have 4 → 2 := by
    rintro ⟨Ltilde, ⟨Y, _, _, _, _, _, A, hA, hALtilde⟩, hL⟩
    rcases id hCD with ⟨x₀, hx₀⟩
    let f : X →ᵃ[ℝ] Y :=
      { toFun := fun x => A (x - x₀)
        linear := A
        map_vadd' := fun p v => by
          rw [vadd_eq_add, vadd_eq_add, add_sub_assoc, map_add, add_comm (A v)] }
    have hsep_lin : (∀ z ∈ C - D, 0 ≤ f.linear z) ∧
        (∀ y ∈ C ∩ D, ∀ x : X, f x = f.linear (x - y)) := by
      refine ⟨fun z hz => hA z (PointedCone.subset_hull hz), fun y hy x => ?_⟩
      change A (x - x₀) = A (x - y)
      have hyL : y ∈ (L : Set X) := by
        rw [hL]
        exact ⟨0, Ltilde.zero_mem, y, hy, zero_add y⟩
      have hy_sub : y - x₀ ∈ Ltilde := by
        rw [hL] at hyL
        obtain ⟨v, hv, y', hy', hv_eq⟩ := hyL
        have hy'x : y' - x₀ ∈ Ltilde := by
          have hy'_mem : y' ∈ C ∩ D := hy'
          have h1 : y' - x₀ ∈ PointedCone.hull ℝ (C - D) :=
            PointedCone.subset_hull ⟨y', hy'_mem.1, x₀, hx₀.2, rfl⟩
          have h2 : -(y' - x₀) ∈ PointedCone.hull ℝ (C - D) := by
            rw [neg_sub]
            exact PointedCone.subset_hull ⟨x₀, hx₀.1, y', hy'_mem.2, rfl⟩
          have hker : y' - x₀ ∈ LinearMap.ker A :=
            le_antisymm (by simpa [map_neg, neg_nonneg] using hA _ h2) (hA _ h1)
          rwa [← hALtilde] at hker
        have heq : y - x₀ = v + (y' - x₀) := by
          simp only [sub_eq_add_neg]
          rw [← hv_eq, add_assoc]
        exact heq ▸ Ltilde.add_mem hv hy'x
      rw [hALtilde, LinearMap.mem_ker] at hy_sub
      have hsub : x - x₀ = (x - y) + (y - x₀) := by abel
      rw [hsub, map_add, hy_sub, add_zero]
    have hsep : SeparatesAffine C D f :=
      (oriented_separation_of_convex_sets hC hD hCD f).out 3 1 |>.1 hsep_lin
    refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      f, hsep, ?_⟩
    ext x
    rw [hL, Set.mem_add, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, y, hy, rfl⟩
      change f (v + y) = 0
      rw [hsep_lin.2 y hy (v + y)]
      change A ((v + y) - y) = 0
      rw [add_sub_cancel_right, ← LinearMap.mem_ker, ← hALtilde]
      exact hv
    · intro hfx
      refine ⟨x - x₀, ?_, x₀, hx₀, sub_add_cancel x x₀⟩
      rw [hALtilde, SetLike.mem_coe, LinearMap.mem_ker]
      exact hfx
  tfae_finish

/-- Equivalence between `IsSeparatingFlat C D L` and the repaired item 3 of
`characterization_of_the_separating_flats` when `(C ∩ D).Nonempty`. -/
theorem isSeparatingFlat_iff_absorb
    {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty)
    (L : AffineSubspace ℝ X) :
    IsSeparatingFlat C D L ↔
      (L : Set X).Nonempty ∧ IsSupportingFlat C L ∧ IsSupportingFlat D L ∧
        ∀ c ∈ C, ∀ d ∈ D, c - d ∈ (L : Set X) - (L : Set X) → c ∈ L ∧ d ∈ L :=
  (characterization_of_the_separating_flats hC hD hCD L).out 2 3

/-- Equivalence between `IsSeparatingFlat C D L` and the shifted supporting subspace
representation `L = Ltilde + (C ∩ D)` when `(C ∩ D).Nonempty`. -/
theorem isSeparatingFlat_iff_exists_supportingSubspace_add
    {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty)
    (L : AffineSubspace ℝ X) :
    IsSeparatingFlat C D L ↔
      ∃ Ltilde : Submodule ℝ X,
        IsSupportingSubspace (PointedCone.hull ℝ (C - D)) Ltilde ∧
          (L : Set X) = (Ltilde : Set X) + (C ∩ D) :=
  (characterization_of_the_separating_flats hC hD hCD L).out 2 4

end SeparatingFlats

section NonVacuityWitness

/-- First quadrant `{x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}` in `ℝ²`. -/
def posQuadrantCone : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.positive ℝ (Fin 2 → ℝ)

/-- Fourth quadrant `{x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 ≤ 0}` in `ℝ²`, meeting
`posQuadrantCone` along the nonnegative `x`-axis ray. -/
def lowerQuadrantCone : PointedCone ℝ (Fin 2 → ℝ) where
  carrier := {x | 0 ≤ x 0 ∧ x 1 ≤ 0}
  zero_mem' := ⟨le_rfl, le_rfl⟩
  add_mem' := fun hx hy => ⟨add_nonneg hx.1 hy.1, add_nonpos hx.2 hy.2⟩
  smul_mem' := fun r _ hx => ⟨mul_nonneg r.2 hx.1, mul_nonpos_of_nonneg_of_nonpos r.2 hx.2⟩

/-- The `x`-axis subspace `ker (proj 1)` in `ℝ²`, separating `posQuadrantCone` and
`lowerQuadrantCone`. -/
def xAxisSubspace : Submodule ℝ (Fin 2 → ℝ) :=
  LinearMap.ker (LinearMap.proj (1 : Fin 2))

/-- The upper triangle in `ℝ²` with vertices `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
def posTriangle : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

/-- The lower triangle in `ℝ²` with vertices `(0, 0)`, `(1, 0)`, `(0, -1)`. -/
def negTriangle : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 1 ≤ 0 ∧ x 0 - x 1 ≤ 1}

/-- The `x`-axis affine line in `ℝ²`. -/
def xAxisFlat : AffineSubspace ℝ (Fin 2 → ℝ) :=
  xAxisSubspace.toAffineSubspace

/-- `posTriangle` is convex. -/
theorem posTriangle_convex : Convex ℝ posTriangle := by
  rw [convex_iff_add_mem]
  rintro x ⟨hx0, hx1, hxsum⟩ y ⟨hy0, hy1, hysum⟩ a b ha hb hab
  simp only [posTriangle, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- `negTriangle` is convex. -/
theorem negTriangle_convex : Convex ℝ negTriangle := by
  rw [convex_iff_add_mem]
  rintro x ⟨hx0, hx1, hxsum⟩ y ⟨hy0, hy1, hysum⟩ a b ha hb hab
  simp only [negTriangle, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Joint satisfiability witness for separating subspaces, cone difference face decomposition,
and separating flats on intersecting cones/triangles sharing a 1-dimensional boundary in `ℝ²`. -/
theorem separation_witness :
    IsSeparatingSubspace posQuadrantCone lowerQuadrantCone xAxisSubspace ∧
      IsSeparatingFlat posTriangle negTriangle xAxisFlat ∧
      (posTriangle ∩ negTriangle).Nonempty ∧
      ((posQuadrantCone ⊔ (-lowerQuadrantCone)) ⊓
        PointedCone.ofSubmodule xAxisSubspace).IsFaceOf (posQuadrantCone ⊔ (-lowerQuadrantCone)) ∧
      (Pi.single (0 : Fin 2) (1 : ℝ) ∈ posTriangle ∩ negTriangle) ∧
      (Pi.single (1 : Fin 2) (1 : ℝ) ∈ posTriangle \ (xAxisFlat : Set (Fin 2 → ℝ))) ∧
      (-(Pi.single (1 : Fin 2) (1 : ℝ)) ∈ negTriangle \ (xAxisFlat : Set (Fin 2 → ℝ))) := by
  let proj1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1 : Fin 2)
  have hsep_cone : IsSeparatingSubspace posQuadrantCone lowerQuadrantCone xAxisSubspace :=
    ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, proj1,
      fun g hg k hk => hg.2.trans (((PointedCone.mem_positive ℝ (Fin 2 → ℝ)).mp hk) 1), rfl⟩
  have hsep_flat : IsSeparatingFlat posTriangle negTriangle xAxisFlat :=
    ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      proj1.toAffineMap, ⟨fun d hd => hd.2.1, fun c hc => hc.2.1⟩, rfl⟩
  have hCDne : (posTriangle ∩ negTriangle).Nonempty :=
    ⟨0, ⟨le_rfl, le_rfl, by norm_num⟩, ⟨le_rfl, le_rfl, by norm_num⟩⟩
  have hface : ((posQuadrantCone ⊔ (-lowerQuadrantCone)) ⊓
      PointedCone.ofSubmodule xAxisSubspace).IsFaceOf
      (posQuadrantCone ⊔ (-lowerQuadrantCone)) :=
    (isSupportingSubspace_iff_inf_isFaceOf _ _).1
      ((isSeparatingSubspace_iff_isSupportingSubspace _ _ _).1 hsep_cone)
  refine ⟨hsep_cone, hsep_flat, hCDne, hface, ?_, ?_, ?_⟩
  · simp [posTriangle, negTriangle]
  · refine ⟨⟨by simp, by simp, by simp⟩, fun h => ?_⟩
    have h1 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := h
    simp at h1
  · refine ⟨⟨by simp, by simp, by simp⟩, fun h => ?_⟩
    have h1 : (-(Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)) 1 = 0 := h
    simp at h1

end NonVacuityWitness

end Papers.arxiv_2609_05775
