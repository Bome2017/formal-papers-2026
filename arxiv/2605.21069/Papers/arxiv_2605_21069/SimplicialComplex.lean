module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Weighted Simplicial Complexes, Boundary, and Coboundary Operators

This module formalizes the combinatorial and formal operator setting of Section 2.1 of Bartmann
and Keller, *The complex property of the boundary operator on simplicial complexes*
(`arXiv:2605.21069`):

- Weighted simplicial complexes `WeightedSimplicialComplex K` built on Mathlib's
  `PreAbstractSimplicialComplex X`, with full simplex family `\hat\Sigma = insert ∅ K.faces`,
  active simplex family `\Sigma` (including `∅` iff vertex weights are summable), face relation
  `τ ≺ σ`, and local summability of coface weights.
- Coboundary operators `CoboundaryOperator W` on `C(\Sigma) = Simplex → ℂ` with incidence signs
  `θ(τ, σ) ∈ {-1, 0, 1}`, together with the canonical alternating coboundary operator on any
  linearly ordered vertex set.
- Boundary operator `∂` on its formal domain `D(∂)`, iterated boundary domain `D(∂∂)`, and
  Stokes' theorem pairing `∂` and `δ` against finitely supported cochains.

## Main declarations

- `Papers.arxiv_2605_21069.WeightedSimplicialComplex`,
  `Papers.arxiv_2605_21069.WeightedSimplicialComplex.Simplex`,
  `Papers.arxiv_2605_21069.IsFace`, `Papers.arxiv_2605_21069.simplexDim`.
- `Papers.arxiv_2605_21069.CoboundaryOperator`,
  `Papers.arxiv_2605_21069.alternatingCoboundary`,
  `Papers.arxiv_2605_21069.boundaryDom`, `Papers.arxiv_2605_21069.boundary`,
  `Papers.arxiv_2605_21069.doubleBoundaryDom`, `Papers.arxiv_2605_21069.stokes_theorem`.

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 2.1 (lines 95–115).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2605_21069

/-! ### 1. Simplicial complexes, faces, and locally summable weights -/

section Simplices

variable {X : Type*}

/-- Full simplex collection `\hat\Sigma = K.faces ∪ {∅}` of an abstract pre-simplicial complex `K`,
adjoining the empty `(-1)`-simplex to the nonempty faces of `K`. -/
def fullSimplices (K : PreAbstractSimplicialComplex X) : Set (Finset X) :=
  insert ∅ K.faces

/-- Definitional equation for `fullSimplices`. -/
theorem fullSimplices_def (K : PreAbstractSimplicialComplex X) :
    fullSimplices K = insert ∅ K.faces := rfl

/-- Membership characterization for `fullSimplices`. -/
@[simp, grind =]
theorem mem_fullSimplices_iff {K : PreAbstractSimplicialComplex X} {τ : Finset X} :
    τ ∈ fullSimplices K ↔ τ = ∅ ∨ τ ∈ K := Iff.rfl

/-- Dimension `dim(τ) = |τ| - 1 ∈ ℤ` of a finite simplex `τ`. -/
def simplexDim (τ : Finset X) : ℤ :=
  (τ.card : ℤ) - 1

/-- Definitional equation for `simplexDim`. -/
theorem simplexDim_def (τ : Finset X) : simplexDim τ = (τ.card : ℤ) - 1 := rfl

/-- The empty simplex has dimension `-1`. -/
@[simp]
theorem simplexDim_empty : simplexDim (∅ : Finset X) = -1 := by
  simp [simplexDim]

/-- Codimension-one face relation `τ ≺ σ` (`σ succ τ`): `τ ⊆ σ` and `|σ| = |τ| + 1`. -/
def IsFace (τ σ : Finset X) : Prop :=
  τ ⊆ σ ∧ σ.card = τ.card + 1

/-- Definitional equation for `IsFace`. -/
theorem isFace_def (τ σ : Finset X) : IsFace τ σ ↔ τ ⊆ σ ∧ σ.card = τ.card + 1 := Iff.rfl

/-- Equivalence between `IsFace τ σ` and `τ ⊆ σ ∧ (σ \ τ).card = 1`. -/
theorem isFace_iff_sdiff_card_eq_one [DecidableEq X] {τ σ : Finset X} :
    IsFace τ σ ↔ τ ⊆ σ ∧ (σ \ τ).card = 1 := by
  refine ⟨fun ⟨hsub, hcard⟩ ↦ ⟨hsub, ?_⟩, fun ⟨hsub, hcard⟩ ↦ ⟨hsub, ?_⟩⟩
  · rw [Finset.card_sdiff_of_subset hsub]
    omega
  · have hle : τ.card ≤ σ.card := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub] at hcard
    omega

/-- Characterization of `IsFace τ σ` as `σ = insert v τ` for a unique `v ∉ τ`. -/
theorem isFace_iff_exists_insert [DecidableEq X] {τ σ : Finset X} :
    IsFace τ σ ↔ ∃ v, v ∉ τ ∧ σ = insert v τ := by
  rw [isFace_iff_sdiff_card_eq_one]
  constructor
  · rintro ⟨hsub, hcard⟩
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
    have hvmem : v ∈ σ \ τ := by rw [hv]; exact Finset.mem_singleton_self v
    rw [Finset.mem_sdiff] at hvmem
    refine ⟨v, hvmem.2, ?_⟩
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hx
      by_cases hxt : x ∈ τ
      · exact Or.inr hxt
      · have : x ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hx, hxt⟩
        rw [hv, Finset.mem_singleton] at this
        exact Or.inl this
    · rintro (rfl | hx)
      · exact hvmem.1
      · exact hsub hx
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Finset.subset_insert v τ, ?_⟩
    rw [Finset.insert_sdiff_of_notMem _ hv]
    simp

/-- A coface `σ ≻ τ` has cardinality `|τ| + 1`. -/
theorem IsFace.card_eq {τ σ : Finset X} (h : IsFace τ σ) : σ.card = τ.card + 1 :=
  h.2

/-- A coface `σ ≻ τ` has dimension `dim(τ) + 1`. -/
theorem IsFace.dim_eq {τ σ : Finset X} (h : IsFace τ σ) : simplexDim σ = simplexDim τ + 1 := by
  simp only [simplexDim, h.card_eq, Nat.cast_add, Nat.cast_one]
  ring

/-- Every `τ ∈ fullSimplices K` is downward closed in `fullSimplices K`. -/
theorem subset_mem_fullSimplices {K : PreAbstractSimplicialComplex X} {τ σ : Finset X}
    (hσ : σ ∈ fullSimplices K) (hτσ : τ ⊆ σ) : τ ∈ fullSimplices K := by
  rcases hσ with rfl | hσK
  · exact Or.inl (Finset.subset_empty.mp hτσ)
  · by_cases hτ : τ.Nonempty
    · exact Or.inr ((K.isRelLowerSet_faces hσK).2 hτσ hτ)
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hτ)

/-- Summability of vertex weights `∑_{x : {x} ∈ K} m({x}) < ∞`. -/
def isFiniteVertexMass (K : PreAbstractSimplicialComplex X) (m : Finset X → ℝ) : Prop :=
  Summable (fun v : {x : X // ({x} : Finset X) ∈ K} ↦ m {v.1})

/-- Definitional equation for `isFiniteVertexMass`. -/
theorem isFiniteVertexMass_def (K : PreAbstractSimplicialComplex X) (m : Finset X → ℝ) :
    isFiniteVertexMass K m ↔
      Summable (fun v : {x : X // ({x} : Finset X) ∈ K} ↦ m {v.1}) := Iff.rfl

/-- Active simplex collection `\Sigma` of `(K, m)`: equal to `\hat\Sigma` when vertex weights are
summable, and `\hat\Sigma \setminus {∅}` otherwise. -/
def activeSimplices (K : PreAbstractSimplicialComplex X) (m : Finset X → ℝ) : Set (Finset X) :=
  by classical exact if isFiniteVertexMass K m then fullSimplices K else K.faces

/-- Definitional equation for `activeSimplices`. -/
theorem activeSimplices_def (K : PreAbstractSimplicialComplex X) (m : Finset X → ℝ) :
    activeSimplices K m =
      by classical exact if isFiniteVertexMass K m then fullSimplices K else K.faces := rfl

/-- Every active simplex belongs to `fullSimplices K`. -/
theorem activeSimplices_subset_fullSimplices (K : PreAbstractSimplicialComplex X)
    (m : Finset X → ℝ) : activeSimplices K m ⊆ fullSimplices K := by
  classical
  intro τ hτ
  unfold activeSimplices at hτ
  split_ifs at hτ
  · exact hτ
  · exact Or.inr hτ

/-- Every nonempty subset of an active simplex is an active simplex. -/
theorem nonempty_subset_mem_activeSimplices {K : PreAbstractSimplicialComplex X} {m : Finset X → ℝ}
    {τ σ : Finset X} (hσ : σ ∈ activeSimplices K m) (hτσ : τ ⊆ σ) (hτ : τ.Nonempty) :
    τ ∈ activeSimplices K m := by
  classical
  have hσ_full : σ ∈ fullSimplices K := activeSimplices_subset_fullSimplices K m hσ
  have hτK : τ ∈ K.faces := by
    rcases hσ_full with rfl | hσK
    · exact absurd (Finset.subset_empty.mp hτσ) hτ.ne_empty
    · exact (K.isRelLowerSet_faces hσK).2 hτσ hτ
  unfold activeSimplices
  split_ifs
  · exact Or.inr hτK
  · exact hτK

/-- A locally summable weighted simplicial complex `(K, m)` in the sense of Bartmann–Keller
(Section 2.1). -/
@[ext]
structure WeightedSimplicialComplex {X : Type*} (K : PreAbstractSimplicialComplex X) where
  /-- Positive weight function `m : \hat\Sigma → (0, ∞)` (extended to `Finset X → ℝ`). -/
  weight : Finset X → ℝ
  /-- Positivity of `weight` on every simplex in `\hat\Sigma`. -/
  weight_pos : ∀ τ ∈ fullSimplices K, 0 < weight τ
  /-- Local summability: for every `τ ∈ \Sigma`, `∑_{σ ≻ τ} m(σ) < ∞`. -/
  locally_summable : ∀ τ : {τ : Finset X // τ ∈ activeSimplices K weight},
    by classical exact Summable (fun σ : {σ : Finset X // σ ∈ activeSimplices K weight} ↦
      if IsFace τ.1 σ.1 then weight σ.1 else 0)

namespace WeightedSimplicialComplex

variable {K : PreAbstractSimplicialComplex X} (W : WeightedSimplicialComplex K)

/-- Type of active simplices `\Sigma` of `W`. -/
abbrev Simplex : Type _ :=
  {τ : Finset X // τ ∈ activeSimplices K W.weight}

/-- Every active simplex has strictly positive weight `0 < W.weight τ.1`. -/
theorem weight_pos_simplex (τ : W.Simplex) : 0 < W.weight τ.1 :=
  W.weight_pos τ.1 (activeSimplices_subset_fullSimplices K W.weight τ.2)

/-- Every active simplex has nonzero weight `W.weight τ.1 ≠ 0`. -/
theorem weight_ne_zero (τ : W.Simplex) : W.weight τ.1 ≠ 0 :=
  (W.weight_pos_simplex τ).ne'

/-- Coface weight summability for any active simplex `τ : W.Simplex`. -/
theorem summable_cofaces (τ : W.Simplex) :
    by classical exact Summable (fun σ : W.Simplex ↦ if IsFace τ.1 σ.1 then W.weight σ.1 else 0) :=
  W.locally_summable τ

end WeightedSimplicialComplex

end Simplices

/-! ### 2. Coboundary operator `δ`, boundary operator `∂`, and Stokes' theorem -/

section Operators

variable {X : Type*} {K : PreAbstractSimplicialComplex X}

/-- A coboundary operator `δ : C(\Sigma) → C(\Sigma)` on a weighted simplicial complex `W` with
incidence signs `θ(τ, σ) ∈ {-1, 0, 1}` satisfying `δ 1_τ(σ) ≠ 0 ↔ τ ≺ σ` and `δ ∘ δ = 0`. -/
structure CoboundaryOperator (W : WeightedSimplicialComplex K) where
  /-- Underlying `ℂ`-linear map `δ : C(\Sigma) →ₗ[ℂ] C(\Sigma)`. -/
  toLinearMap : (W.Simplex → ℂ) →ₗ[ℂ] (W.Simplex → ℂ)
  /-- Incidence sign function `θ(τ, σ) ∈ {-1, 0, 1}`. -/
  sign : W.Simplex → W.Simplex → ℝ
  /-- `θ(τ, σ)` takes values in `{-1, 0, 1}`. -/
  sign_mem : ∀ τ σ, sign τ σ ∈ ({-1, 0, 1} : Set ℝ)
  /-- `θ(τ, σ) ≠ 0` if and only if `τ ≺ σ`. -/
  sign_ne_zero_iff : ∀ τ σ, sign τ σ ≠ 0 ↔ IsFace τ.1 σ.1
  /-- Pointwise formula `δ ω(σ) = ∑'_{τ ∈ \Sigma} θ(τ, σ) ω(τ)` (a finite sum over faces of `σ`). -/
  apply_eq_tsum : ∀ (ω : W.Simplex → ℂ) (σ : W.Simplex),
    toLinearMap ω σ = ∑' τ : W.Simplex, (sign τ σ : ℂ) * ω τ
  /-- The complex property `δ ∘ δ = 0`. -/
  comp_eq_zero : ∀ ω : W.Simplex → ℂ, toLinearMap (toLinearMap ω) = 0

namespace CoboundaryOperator

variable {W : WeightedSimplicialComplex K} (δ : CoboundaryOperator W)

/-- When `¬ IsFace τ.1 σ.1`, the incidence sign vanishes. -/
theorem sign_eq_zero_of_not_isFace {τ σ : W.Simplex} (h : ¬ IsFace τ.1 σ.1) :
    δ.sign τ σ = 0 :=
  not_not.mp ((δ.sign_ne_zero_iff τ σ).not.mpr h)

/-- When `τ ≺ σ`, the incidence sign satisfies `θ(τ, σ) ^ 2 = 1`. -/
theorem sign_sq_of_isFace {τ σ : W.Simplex} (h : IsFace τ.1 σ.1) : δ.sign τ σ ^ 2 = 1 := by
  have hne : δ.sign τ σ ≠ 0 := (δ.sign_ne_zero_iff τ σ).mpr h
  rcases δ.sign_mem τ σ with h1 | h0 | h2
  · rw [h1]; norm_num
  · exact absurd h0 hne
  · rw [h2]; norm_num

/-- Evaluating `δ` on the indicator `Pi.single τ 1` recovers `(δ.sign τ σ : ℂ)`. -/
@[simp]
theorem apply_single [DecidableEq W.Simplex] (τ σ : W.Simplex) :
    δ.toLinearMap (Pi.single τ 1) σ = (δ.sign τ σ : ℂ) := by
  rw [δ.apply_eq_tsum, tsum_eq_single τ]
  · simp
  · intro b hb
    simp [Pi.single_eq_of_ne hb]

/-- Finite-sum form of `δ ω(σ)` over `σ.1.powerset`. -/
theorem apply_eq_sum_powerset (ω : W.Simplex → ℂ) (σ : W.Simplex) :
    δ.toLinearMap ω σ =
      ∑ τ ∈ (by classical exact σ.1.powerset.subtype (fun s ↦ s ∈ activeSimplices K W.weight)),
        (δ.sign τ σ : ℂ) * ω τ := by
  classical
  rw [δ.apply_eq_tsum, tsum_eq_sum]
  intro τ hτ
  have hnot : ¬ IsFace τ.1 σ.1 := by
    intro hf
    apply hτ
    rw [Finset.mem_subtype]
    exact Finset.mem_powerset.mpr hf.1
  simp [δ.sign_eq_zero_of_not_isFace hnot]

/-- Diamond sign cancellation: if `ρ ⊆ σ` with `|σ \ ρ| = 2` and `v ≠ v'` are the two vertices in
`σ \ ρ`, then `θ(ρ, vρ) θ(vρ, σ) + θ(ρ, v'ρ) θ(v'ρ, σ) = 0`. -/
theorem diamond_sign_mul_add_eq_zero [DecidableEq X] {ρ σ : W.Simplex}
    (hsub : ρ.1 ⊆ σ.1) (hcard : (σ.1 \ ρ.1).card = 2) {v v' : X}
    (hv : v ∈ σ.1 \ ρ.1) (hv' : v' ∈ σ.1 \ ρ.1) (hvv' : v ≠ v')
    (hvρ : insert v ρ.1 ∈ activeSimplices K W.weight)
    (hv'ρ : insert v' ρ.1 ∈ activeSimplices K W.weight) :
    δ.sign ρ ⟨insert v ρ.1, hvρ⟩ * δ.sign ⟨insert v ρ.1, hvρ⟩ σ +
      δ.sign ρ ⟨insert v' ρ.1, hv'ρ⟩ * δ.sign ⟨insert v' ρ.1, hv'ρ⟩ σ = 0 := by
  classical
  have hdd : δ.toLinearMap (δ.toLinearMap (Pi.single ρ 1)) σ = 0 :=
    congrFun (δ.comp_eq_zero (Pi.single ρ 1)) σ
  rw [δ.apply_eq_sum_powerset] at hdd
  simp only [apply_single] at hdd
  have hsd : σ.1 \ ρ.1 = {v, v'} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv
      · rw [Finset.mem_singleton.mp hx']; exact hv'
    · rw [Finset.card_pair hvv', hcard]
  have hv_not : v ∉ ρ.1 := (Finset.mem_sdiff.mp hv).2
  have hv'_not : v' ∉ ρ.1 := (Finset.mem_sdiff.mp hv').2
  have hc1 : IsFace (insert v ρ.1) σ.1 := by
    refine isFace_iff_exists_insert.mpr ⟨v', ?_, ?_⟩
    · simp [hv'_not, hvv'.symm]
    · ext x
      simp only [Finset.mem_insert]
      constructor
      · intro hx
        by_cases hxr : x ∈ ρ.1
        · exact Or.inr (Or.inr hxr)
        · have : x ∈ ({v, v'} : Finset X) := hsd ▸ Finset.mem_sdiff.mpr ⟨hx, hxr⟩
          rcases Finset.mem_insert.mp this with rfl | hx''
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Finset.mem_singleton.mp hx'')
      · rintro (rfl | rfl | hx)
        · exact (Finset.mem_sdiff.mp hv').1
        · exact (Finset.mem_sdiff.mp hv).1
        · exact hsub hx
  have hc2 : IsFace (insert v' ρ.1) σ.1 := by
    refine isFace_iff_exists_insert.mpr ⟨v, ?_, ?_⟩
    · simp [hv_not, hvv']
    · ext x
      simp only [Finset.mem_insert]
      constructor
      · intro hx
        by_cases hxr : x ∈ ρ.1
        · exact Or.inr (Or.inr hxr)
        · have : x ∈ ({v, v'} : Finset X) := hsd ▸ Finset.mem_sdiff.mpr ⟨hx, hxr⟩
          rcases Finset.mem_insert.mp this with rfl | hx''
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp hx''))
      · rintro (rfl | rfl | hx)
        · exact (Finset.mem_sdiff.mp hv).1
        · exact (Finset.mem_sdiff.mp hv').1
        · exact hsub hx
  let S := σ.1.powerset.subtype (fun s ↦ s ∈ activeSimplices K W.weight)
  let t1 : W.Simplex := ⟨insert v ρ.1, hvρ⟩
  let t2 : W.Simplex := ⟨insert v' ρ.1, hv'ρ⟩
  have ht1 : t1 ∈ S := Finset.mem_subtype.mpr (Finset.mem_powerset.mpr hc1.1)
  have ht2 : t2 ∈ S := Finset.mem_subtype.mpr (Finset.mem_powerset.mpr hc2.1)
  have ht12 : t1 ≠ t2 := by
    intro heq
    have hset : insert v ρ.1 = insert v' ρ.1 := congrArg Subtype.val heq
    have : v ∈ insert v' ρ.1 := by rw [← hset]; exact Finset.mem_insert_self v ρ.1
    rcases Finset.mem_insert.mp this with h1 | h2
    · exact hvv' h1
    · exact hv_not h2
  rw [← Finset.add_sum_erase S _ ht1,
    ← Finset.add_sum_erase (S.erase t1) _ (Finset.mem_erase.mpr ⟨ht12.symm, ht2⟩)] at hdd
  have hrest :
      (∑ x ∈ (S.erase t1).erase t2, (δ.sign x σ : ℂ) * (δ.sign ρ x : ℂ)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_subtype, Finset.mem_powerset] at hx
    have hnotface : ¬ IsFace ρ.1 x.1 := by
      intro hfx
      obtain ⟨u, hu_not, hxu⟩ := isFace_iff_exists_insert.mp hfx
      have hu_mem_σ : u ∈ σ.1 := hx.2.2 (hxu ▸ Finset.mem_insert_self u ρ.1)
      have hu_sd : u ∈ ({v, v'} : Finset X) := hsd ▸ Finset.mem_sdiff.mpr ⟨hu_mem_σ, hu_not⟩
      rcases Finset.mem_insert.mp hu_sd with rfl | hu'
      · exact hx.2.1 (Subtype.ext hxu)
      · rw [Finset.mem_singleton.mp hu'] at hxu
        exact hx.1 (Subtype.ext hxu)
    simp [δ.sign_eq_zero_of_not_isFace hnotface]
  rw [hrest, add_zero] at hdd
  have hreal : (δ.sign t1 σ * δ.sign ρ t1 + δ.sign t2 σ * δ.sign ρ t2 : ℝ) = 0 := by
    exact_mod_cast hdd
  linarith [mul_comm (δ.sign ρ t1) (δ.sign t1 σ), mul_comm (δ.sign ρ t2) (δ.sign t2 σ)]

end CoboundaryOperator

section AlternatingSign

variable [LinearOrder X]

/-- Standard alternating incidence sign `(-1)^{#{u ∈ τ | u < v}}` when `σ = insert v τ` with
`v ∉ τ`, and `0` otherwise. -/
def alternatingSign (τ σ : Finset X) : ℝ :=
  by classical exact if h : ∃ v, v ∉ τ ∧ σ = insert v τ then
    let v := Classical.choose h
    (-1 : ℝ) ^ (τ.filter (fun u ↦ u < v)).card
  else 0

/-- `alternatingSign τ σ` lies in `{-1, 0, 1}`. -/
theorem alternatingSign_mem (τ σ : Finset X) : alternatingSign τ σ ∈ ({-1, 0, 1} : Set ℝ) := by
  classical
  unfold alternatingSign
  split_ifs with h
  · rcases neg_one_pow_eq_or ℝ (τ.filter (fun u ↦ u < Classical.choose h)).card with h1 | h2
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h2
  · exact Or.inr (Or.inl rfl)

/-- `alternatingSign τ σ ≠ 0` if and only if `IsFace τ σ`. -/
theorem alternatingSign_ne_zero_iff (τ σ : Finset X) :
    alternatingSign τ σ ≠ 0 ↔ IsFace τ σ := by
  classical
  rw [isFace_iff_exists_insert]
  unfold alternatingSign
  split_ifs with h
  · exact iff_of_true (pow_ne_zero _ (by norm_num)) h
  · exact iff_of_false (not_not.mpr rfl) h

/-- Evaluation of `alternatingSign τ (insert v τ)` for `v ∉ τ`. -/
theorem alternatingSign_insert {τ : Finset X} {v : X} (hv : v ∉ τ) :
    alternatingSign τ (insert v τ) = (-1 : ℝ) ^ (τ.filter (fun u ↦ u < v)).card := by
  classical
  have hex : ∃ w, w ∉ τ ∧ insert v τ = insert w τ := ⟨v, hv, rfl⟩
  unfold alternatingSign
  simp only [hex, ↓reduceDIte]
  obtain ⟨hw_not, hinsert⟩ := Classical.choose_spec hex
  have hveq : Classical.choose hex = v := by
    have hmem : Classical.choose hex ∈ insert (Classical.choose hex) τ :=
      Finset.mem_insert_self _ _
    rw [← hinsert] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact h1
    · exact absurd h2 hw_not
  rw [hveq]

/-- Alternating incidence signs satisfy the codimension-two diamond cancellation identity. -/
theorem alternatingSign_diamond {ρ : Finset X} {v v' : X}
    (hv : v ∉ ρ) (hv' : v' ∉ ρ) (hvv' : v ≠ v') :
    alternatingSign ρ (insert v ρ) * alternatingSign (insert v ρ) (insert v' (insert v ρ)) +
      alternatingSign ρ (insert v' ρ) * alternatingSign (insert v' ρ) (insert v (insert v' ρ)) =
        0 := by
  have hv'_ins : v' ∉ insert v ρ := by simp [hv', hvv'.symm]
  have hv_ins : v ∉ insert v' ρ := by simp [hv, hvv']
  rw [alternatingSign_insert hv, alternatingSign_insert hv'_ins,
    alternatingSign_insert hv', alternatingSign_insert hv_ins]
  rcases lt_trichotomy v v' with hlt | rfl | hgt
  · have hf1 : (insert v ρ).filter (fun u ↦ u < v') =
        insert v (ρ.filter (fun u ↦ u < v')) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hu, hlt'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hu, hlt'⟩
      · rintro (rfl | ⟨hu, hlt'⟩)
        · exact ⟨Or.inl rfl, hlt⟩
        · exact ⟨Or.inr hu, hlt'⟩
    have hf2 : (insert v' ρ).filter (fun u ↦ u < v) = ρ.filter (fun u ↦ u < v) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hu, hlt'⟩
        · exact absurd (hlt.trans hlt') (lt_irrefl v)
        · exact ⟨hu, hlt'⟩
      · rintro ⟨hu, hlt'⟩
        exact ⟨Or.inr hu, hlt'⟩
    have hv_not_f : v ∉ ρ.filter (fun u ↦ u < v') := by simp [hv]
    rw [hf1, Finset.card_insert_of_notMem hv_not_f, hf2, pow_add, pow_one]
    ring
  · exact absurd rfl hvv'
  · have hf1 : (insert v ρ).filter (fun u ↦ u < v') = ρ.filter (fun u ↦ u < v') := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hu, hlt'⟩
        · exact absurd (hgt.trans hlt') (lt_irrefl v')
        · exact ⟨hu, hlt'⟩
      · rintro ⟨hu, hlt'⟩
        exact ⟨Or.inr hu, hlt'⟩
    have hf2 : (insert v' ρ).filter (fun u ↦ u < v) =
        insert v' (ρ.filter (fun u ↦ u < v)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hu, hlt'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hu, hlt'⟩
      · rintro (rfl | ⟨hu, hlt'⟩)
        · exact ⟨Or.inl rfl, hgt⟩
        · exact ⟨Or.inr hu, hlt'⟩
    have hv'_not_f : v' ∉ ρ.filter (fun u ↦ u < v) := by simp [hv']
    rw [hf1, hf2, Finset.card_insert_of_notMem hv'_not_f, pow_add, pow_one]
    ring

/-- Canonical alternating coboundary operator on any weighted simplicial complex `W` over a
linearly ordered vertex set `X`. -/
def alternatingCoboundary (W : WeightedSimplicialComplex K) : CoboundaryOperator W where
  toLinearMap :=
    { toFun := fun ω σ ↦
        ∑ τ ∈ (by classical exact σ.1.powerset.subtype (fun s ↦ s ∈ activeSimplices K W.weight)),
          (alternatingSign τ.1 σ.1 : ℂ) * ω τ
      map_add' := fun ω₁ ω₂ ↦ by
        ext σ; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ω ↦ by
        ext σ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ by ring }
  sign := fun τ σ ↦ alternatingSign τ.1 σ.1
  sign_mem := fun τ σ ↦ alternatingSign_mem τ.1 σ.1
  sign_ne_zero_iff := fun τ σ ↦ alternatingSign_ne_zero_iff τ.1 σ.1
  apply_eq_tsum := fun ω σ ↦ by
    classical
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    symm
    rw [tsum_eq_sum]
    intro τ hτ
    have hnot : ¬ IsFace τ.1 σ.1 := fun hf ↦
      hτ (Finset.mem_subtype.mpr (Finset.mem_powerset.mpr hf.1))
    have hz : alternatingSign τ.1 σ.1 = 0 :=
      not_not.mp ((alternatingSign_ne_zero_iff τ.1 σ.1).not.mpr hnot)
    simp [hz]
  comp_eq_zero := fun ω ↦ by
    classical
    ext σ
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    let P := σ.1.powerset.subtype (fun s ↦ s ∈ activeSimplices K W.weight)
    have hsub_P : ∀ τ ∈ P, τ.1.powerset.subtype (fun s ↦ s ∈ activeSimplices K W.weight) ⊆ P := by
      intro τ hτ ρ hρ
      rw [Finset.mem_subtype, Finset.mem_powerset] at hτ hρ ⊢
      exact hρ.trans hτ
    have hrewrite :
        (∑ τ ∈ P, (alternatingSign τ.1 σ.1 : ℂ) *
          ∑ ρ ∈ τ.1.powerset.subtype (fun s ↦ s ∈ activeSimplices K W.weight),
            (alternatingSign ρ.1 τ.1 : ℂ) * ω ρ) =
        ∑ ρ ∈ P, (∑ τ ∈ P, (alternatingSign τ.1 σ.1 : ℂ) * (alternatingSign ρ.1 τ.1 : ℂ)) *
          ω ρ := by
      calc
        _ = ∑ τ ∈ P, ∑ ρ ∈ P,
              (if ρ.1 ⊆ τ.1 then
                (alternatingSign τ.1 σ.1 : ℂ) * (alternatingSign ρ.1 τ.1 : ℂ) * ω ρ
              else 0) := by
          refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_subset (hsub_P τ hτ)]
          · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
            have hsub : ρ.1 ⊆ τ.1 := Finset.mem_powerset.mp (Finset.mem_subtype.mp hρ)
            simp [hsub]; ring
          · intro ρ hρ hnot
            have hnsub : ¬ ρ.1 ⊆ τ.1 := fun hs ↦
              hnot (Finset.mem_subtype.mpr (Finset.mem_powerset.mpr hs))
            simp [hnsub]
        _ = ∑ ρ ∈ P, ∑ τ ∈ P,
              (if ρ.1 ⊆ τ.1 then
                (alternatingSign τ.1 σ.1 : ℂ) * (alternatingSign ρ.1 τ.1 : ℂ) * ω ρ
              else 0) := Finset.sum_comm
        _ = ∑ ρ ∈ P, (∑ τ ∈ P, (alternatingSign τ.1 σ.1 : ℂ) * (alternatingSign ρ.1 τ.1 : ℂ)) *
              ω ρ := by
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          split_ifs with hs
          · rfl
          · have hnot : ¬ IsFace ρ.1 τ.1 := fun hf ↦ hs hf.1
            have hz : alternatingSign ρ.1 τ.1 = 0 :=
              not_not.mp ((alternatingSign_ne_zero_iff ρ.1 τ.1).not.mpr hnot)
            simp [hz]
    rw [hrewrite]
    apply Finset.sum_eq_zero
    intro ρ hρ
    suffices hinner :
        (∑ τ ∈ P, (alternatingSign τ.1 σ.1 : ℂ) * (alternatingSign ρ.1 τ.1 : ℂ)) = 0 by
      rw [hinner, zero_mul]
    have hρ_sub : ρ.1 ⊆ σ.1 := Finset.mem_powerset.mp (Finset.mem_subtype.mp hρ)
    by_cases hcard : (σ.1 \ ρ.1).card = 2
    · obtain ⟨v, v', hvv', hsd⟩ := Finset.card_eq_two.mp hcard
      have hv_sd : v ∈ σ.1 \ ρ.1 := by simp [hsd]
      have hv'_sd : v' ∈ σ.1 \ ρ.1 := by simp [hsd]
      have hv_not : v ∉ ρ.1 := (Finset.mem_sdiff.mp hv_sd).2
      have hv'_not : v' ∉ ρ.1 := (Finset.mem_sdiff.mp hv'_sd).2
      have hvρ_mem : insert v ρ.1 ∈ activeSimplices K W.weight := by
        refine nonempty_subset_mem_activeSimplices σ.2 ?_ (Finset.insert_nonempty v _)
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (Finset.mem_sdiff.mp hv_sd).1
        · exact hρ_sub hx'
      have hv'ρ_mem : insert v' ρ.1 ∈ activeSimplices K W.weight := by
        refine nonempty_subset_mem_activeSimplices σ.2 ?_ (Finset.insert_nonempty v' _)
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (Finset.mem_sdiff.mp hv'_sd).1
        · exact hρ_sub hx'
      let t1 : W.Simplex := ⟨insert v ρ.1, hvρ_mem⟩
      let t2 : W.Simplex := ⟨insert v' ρ.1, hv'ρ_mem⟩
      have ht1 : t1 ∈ P := by
        refine Finset.mem_subtype.mpr (Finset.mem_powerset.mpr ?_)
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (Finset.mem_sdiff.mp hv_sd).1
        · exact hρ_sub hx'
      have ht2 : t2 ∈ P := by
        refine Finset.mem_subtype.mpr (Finset.mem_powerset.mpr ?_)
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (Finset.mem_sdiff.mp hv'_sd).1
        · exact hρ_sub hx'
      have ht12 : t1 ≠ t2 := by
        intro heq
        have hval : insert v ρ.1 = insert v' ρ.1 := congrArg Subtype.val heq
        have : v ∈ insert v' ρ.1 := by rw [← hval]; exact Finset.mem_insert_self v ρ.1
        rcases Finset.mem_insert.mp this with h1 | h2
        · exact hvv' h1
        · exact hv_not h2
      rw [← Finset.add_sum_erase P _ ht1,
        ← Finset.add_sum_erase (P.erase t1) _ (Finset.mem_erase.mpr ⟨ht12.symm, ht2⟩)]
      have hrest :
          (∑ x ∈ (P.erase t1).erase t2,
            (alternatingSign x.1 σ.1 : ℂ) * (alternatingSign ρ.1 x.1 : ℂ)) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_subtype, Finset.mem_powerset] at hx
        have hnotface : ¬ IsFace ρ.1 x.1 := by
          intro hfx
          obtain ⟨u, hu_not, hxu⟩ := isFace_iff_exists_insert.mp hfx
          have hu_mem : u ∈ σ.1 := hx.2.2 (hxu ▸ Finset.mem_insert_self u ρ.1)
          have hu_sd : u ∈ ({v, v'} : Finset X) := hsd ▸ Finset.mem_sdiff.mpr ⟨hu_mem, hu_not⟩
          rcases Finset.mem_insert.mp hu_sd with rfl | hu'
          · exact hx.2.1 (Subtype.ext hxu)
          · rw [Finset.mem_singleton.mp hu'] at hxu
            exact hx.1 (Subtype.ext hxu)
        have hz : alternatingSign ρ.1 x.1 = 0 :=
          not_not.mp ((alternatingSign_ne_zero_iff ρ.1 x.1).not.mpr hnotface)
        simp [hz]
      rw [hrest, add_zero]
      have hσ_eq : σ.1 = insert v' (insert v ρ.1) := by
        ext x
        simp only [Finset.mem_insert]
        constructor
        · intro hx
          by_cases hxr : x ∈ ρ.1
          · exact Or.inr (Or.inr hxr)
          · have : x ∈ ({v, v'} : Finset X) := hsd ▸ Finset.mem_sdiff.mpr ⟨hx, hxr⟩
            rcases Finset.mem_insert.mp this with rfl | hx''
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Finset.mem_singleton.mp hx'')
        · rintro (rfl | rfl | hx)
          · exact (Finset.mem_sdiff.mp hv'_sd).1
          · exact (Finset.mem_sdiff.mp hv_sd).1
          · exact hρ_sub hx
      have hd := alternatingSign_diamond hv_not hv'_not hvv'
      have hσ_eq' : σ.1 = insert v (insert v' ρ.1) := by
        rw [hσ_eq, Finset.insert_comm]
      rw [← hσ_eq, ← hσ_eq'] at hd
      have hdc : (alternatingSign ρ.1 t1 : ℂ) * (alternatingSign t1 σ.1 : ℂ) +
          (alternatingSign ρ.1 t2 : ℂ) * (alternatingSign t2 σ.1 : ℂ) = 0 := by
        exact_mod_cast hd
      linear_combination hdc
    · apply Finset.sum_eq_zero
      intro τ _
      by_cases h1 : IsFace ρ.1 τ.1
      · have h2 : ¬ IsFace τ.1 σ.1 := by
          intro h2
          apply hcard
          have h1c := h1.card_eq
          have h2c := h2.card_eq
          rw [Finset.card_sdiff_of_subset hρ_sub]
          omega
        have hz : alternatingSign τ.1 σ.1 = 0 :=
          not_not.mp ((alternatingSign_ne_zero_iff τ.1 σ.1).not.mpr h2)
        simp [hz]
      · have hz : alternatingSign ρ.1 τ.1 = 0 :=
          not_not.mp ((alternatingSign_ne_zero_iff ρ.1 τ.1).not.mpr h1)
        simp [hz]

end AlternatingSign

section Boundary

variable (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W)

/-- Formal domain `D(∂)` of the boundary operator: functions `ω : W.Simplex → ℂ` such that
`∑_{τ ≻ ρ} m(τ) ‖ω(τ)‖ < ∞` for every `ρ : W.Simplex`. -/
def boundaryDom : Submodule ℂ (W.Simplex → ℂ) where
  carrier := {ω | ∀ ρ : W.Simplex,
    by classical exact Summable (fun τ : W.Simplex ↦
      if IsFace ρ.1 τ.1 then W.weight τ.1 * ‖ω τ‖ else 0)}
  zero_mem' := fun _ ↦ by classical simp
  add_mem' {ω₁ ω₂} h₁ h₂ ρ := by
    classical
    refine Summable.of_nonneg_of_le (fun τ ↦ ?_) (fun τ ↦ ?_) ((h₁ ρ).add (h₂ ρ))
    · split_ifs
      · exact mul_nonneg (W.weight_pos_simplex τ).le (norm_nonneg _)
      · exact (le_rfl : (0 : ℝ) ≤ 0)
    · split_ifs with hf
      · calc
          W.weight τ.1 * ‖(ω₁ + ω₂) τ‖ ≤ W.weight τ.1 * (‖ω₁ τ‖ + ‖ω₂ τ‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (W.weight_pos_simplex τ).le
          _ = W.weight τ.1 * ‖ω₁ τ‖ + W.weight τ.1 * ‖ω₂ τ‖ := mul_add _ _ _
      · simp
  smul_mem' c {ω} h ρ := by
    classical
    have hsmul : (fun τ : W.Simplex ↦ if IsFace ρ.1 τ.1 then W.weight τ.1 * ‖(c • ω) τ‖ else 0) =
        fun τ : W.Simplex ↦ ‖c‖ * (if IsFace ρ.1 τ.1 then W.weight τ.1 * ‖ω τ‖ else 0) := by
      ext τ; split_ifs <;> simp [mul_left_comm]
    rw [hsmul]
    exact (h ρ).const_smul ‖c‖

/-- Membership characterization for `boundaryDom W`. -/
@[simp]
theorem mem_boundaryDom_iff {ω : W.Simplex → ℂ} :
    ω ∈ boundaryDom W ↔ ∀ ρ : W.Simplex,
      by classical exact Summable (fun τ : W.Simplex ↦
        if IsFace ρ.1 τ.1 then W.weight τ.1 * ‖ω τ‖ else 0) :=
  Iff.rfl

/-- Formal boundary operator `∂ ω(ρ) = m(ρ)⁻¹ ∑'_{τ ∈ \Sigma} m(τ) θ(ρ, τ) ω(τ)`. -/
def boundary (ω : W.Simplex → ℂ) (ρ : W.Simplex) : ℂ :=
  ((W.weight ρ.1 : ℂ))⁻¹ *
    ∑' τ : W.Simplex, (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * ω τ

/-- Definitional equation for `boundary`. -/
theorem boundary_def (ω : W.Simplex → ℂ) (ρ : W.Simplex) :
    boundary W δ ω ρ = ((W.weight ρ.1 : ℂ))⁻¹ *
      ∑' τ : W.Simplex, (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * ω τ := rfl

/-- Multiplying `boundary W δ ω ρ` by `m(ρ)` clears the denominator. -/
theorem weight_mul_boundary (ω : W.Simplex → ℂ) (ρ : W.Simplex) :
    (W.weight ρ.1 : ℂ) * boundary W δ ω ρ =
      ∑' τ : W.Simplex, (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * ω τ := by
  have hne : (W.weight ρ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (W.weight_ne_zero ρ)
  rw [boundary_def, mul_inv_cancel_left₀ hne]

/-- Summability of the complex series defining `boundary W δ ω ρ` for `ω ∈ boundaryDom W`. -/
theorem summable_boundary_term {ω : W.Simplex → ℂ} (hω : ω ∈ boundaryDom W) (ρ : W.Simplex) :
    Summable (fun τ : W.Simplex ↦ (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * ω τ) := by
  classical
  refine Summable.of_norm_bounded (hω ρ) fun τ ↦ ?_
  by_cases hf : IsFace ρ.1 τ.1
  · simp only [hf, ↓reduceIte]
    have hsign : |δ.sign ρ τ| ≤ 1 := by
      rcases δ.sign_mem ρ τ with h1 | h0 | h2
      · rw [h1]; norm_num
      · rw [h0]; norm_num
      · rw [h2]; norm_num
    calc
      ‖(W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * ω τ‖
        = W.weight τ.1 * |δ.sign ρ τ| * ‖ω τ‖ := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (W.weight_pos_simplex τ)]
      _ ≤ W.weight τ.1 * 1 * ‖ω τ‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsign (W.weight_pos_simplex τ).le) (norm_nonneg _)
      _ = W.weight τ.1 * ‖ω τ‖ := by ring
  · simp [δ.sign_eq_zero_of_not_isFace hf, hf]

/-- The boundary operator restricted to `boundaryDom W` as a `ℂ`-linear map. -/
def boundaryLinearMap : boundaryDom W →ₗ[ℂ] (W.Simplex → ℂ) where
  toFun ω := boundary W δ ω.1
  map_add' ω₁ ω₂ := by
    ext ρ
    simp only [Submodule.coe_add, Pi.add_apply, boundary_def]
    have hsplit : ∀ τ : W.Simplex,
        (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * (ω₁.1 τ + ω₂.1 τ) =
        (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * ω₁.1 τ +
          (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * ω₂.1 τ := fun τ ↦ by ring
    simp_rw [hsplit]
    rw [(summable_boundary_term W δ ω₁.2 ρ).tsum_add (summable_boundary_term W δ ω₂.2 ρ),
      mul_add]
  map_smul' c ω := by
    ext ρ
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, boundary_def, RingHom.id_apply]
    have hsmul : ∀ τ : W.Simplex,
        (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * (c * ω.1 τ) =
        c * ((W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * ω.1 τ) := fun τ ↦ by ring
    simp_rw [hsmul, tsum_mul_left]
    ring

/-- Domain `D(∂∂) = {ω ∈ D(∂) | ∂ω ∈ D(∂)}` of the iterated boundary operator. -/
def doubleBoundaryDom : Submodule ℂ (W.Simplex → ℂ) where
  carrier := {ω | ω ∈ boundaryDom W ∧ boundary W δ ω ∈ boundaryDom W}
  zero_mem' := ⟨zero_mem _, by
    have h0 : boundary W δ 0 = 0 := by ext ρ; simp [boundary_def]
    rw [h0]; exact zero_mem _⟩
  add_mem' {ω₁ ω₂} h₁ h₂ := by
    refine ⟨add_mem h₁.1 h₂.1, ?_⟩
    have hlin : boundary W δ (ω₁ + ω₂) = boundary W δ ω₁ + boundary W δ ω₂ :=
      (boundaryLinearMap W δ).map_add ⟨ω₁, h₁.1⟩ ⟨ω₂, h₂.1⟩
    rw [hlin]
    exact add_mem h₁.2 h₂.2
  smul_mem' c {ω} h := by
    refine ⟨Submodule.smul_mem _ c h.1, ?_⟩
    have hlin : boundary W δ (c • ω) = c • boundary W δ ω :=
      (boundaryLinearMap W δ).map_smul c ⟨ω, h.1⟩
    rw [hlin]
    exact Submodule.smul_mem _ c h.2

/-- Membership characterization for `doubleBoundaryDom W δ`. -/
@[simp]
theorem mem_doubleBoundaryDom_iff {ω : W.Simplex → ℂ} :
    ω ∈ doubleBoundaryDom W δ ↔ ω ∈ boundaryDom W ∧ boundary W δ ω ∈ boundaryDom W :=
  Iff.rfl

/-- Every finitely supported function `φ : W.Simplex →₀ ℂ` lies in `boundaryDom W`. -/
theorem finsupp_mem_boundaryDom (φ : W.Simplex →₀ ℂ) : (φ : W.Simplex → ℂ) ∈ boundaryDom W := by
  classical
  intro ρ
  refine summable_of_ne_finset_zero (s := φ.support) fun τ hτ ↦ ?_
  simp [Finsupp.notMem_support_iff.mp hτ]

/-- Stokes' theorem (`[BK, Theorem 2.9]`): for `ω ∈ D(∂)` and finitely supported
`φ : W.Simplex →₀ ℂ`,
`∑_{τ ∈ \Sigma} m(τ) (∂ω)(τ) φ(τ) = ∑_{σ ∈ \Sigma} m(σ) ω(σ) (δφ)(σ)`. -/
theorem stokes_theorem {ω : W.Simplex → ℂ} (hω : ω ∈ boundaryDom W) (φ : W.Simplex →₀ ℂ) :
    (∑' τ : W.Simplex, (W.weight τ.1 : ℂ) * boundary W δ ω τ * φ τ) =
      ∑' σ : W.Simplex, (W.weight σ.1 : ℂ) * ω σ * δ.toLinearMap φ σ := by
  have hlhs :
      (∑' τ : W.Simplex, (W.weight τ.1 : ℂ) * boundary W δ ω τ * φ τ) =
      ∑ τ ∈ φ.support, ∑' σ : W.Simplex,
        (W.weight σ.1 : ℂ) * (δ.sign τ σ : ℂ) * ω σ * φ τ := by
    rw [tsum_eq_sum (s := φ.support) fun τ hτ ↦ by simp [Finsupp.notMem_support_iff.mp hτ]]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [weight_mul_boundary W δ ω τ, ← tsum_mul_right]
  rw [hlhs, ← Summable.tsum_finsetSum
    (f := fun τ σ ↦ (W.weight σ.1 : ℂ) * (δ.sign τ σ : ℂ) * ω σ * φ τ)
    (fun τ _ ↦ (summable_boundary_term W δ hω τ).mul_right (φ τ))]
  refine tsum_congr fun σ ↦ ?_
  rw [δ.apply_eq_tsum]
  have hsum_φ :
      (∑' τ : W.Simplex, (δ.sign τ σ : ℂ) * φ τ) =
      ∑ τ ∈ φ.support, (δ.sign τ σ : ℂ) * φ τ :=
    tsum_eq_sum (s := φ.support) fun τ hτ ↦ by simp [Finsupp.notMem_support_iff.mp hτ]
  rw [hsum_φ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ by ring

end Boundary

end Operators

end Papers.arxiv_2605_21069
