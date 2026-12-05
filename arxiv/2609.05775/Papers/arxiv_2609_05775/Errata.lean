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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_05775.Dehomogenization
public import Papers.arxiv_2609_05775.FacialReduction
public import Papers.arxiv_2609_05775.JointSupportingSubspace
public import Papers.arxiv_2609_05775.Separation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Unguarded and Off-by-One Edge Cases

This module formalizes concrete counterexamples on genuine carriers satisfying all standing
assumptions of Matthew S. Scott's *Convexity from order: a theory of faces and generalized
separation* (`arXiv:2609.05775`) for two unguarded or off-by-one statements in the compiled
source (`Separation_from_order_and_oriented_maps_output.tex`, lines 1–1929). All results are
proved under standard Lean axioms.

## Formalized counterexamples

1. **Theorem 4.5 item 3 (`\label{loc:characterization_of_the_separating_flats.statement}`,
   lines 1004–1010)**: When `(C ∩ D).Nonempty`, item 3 asks only that `L` be a supporting flat
   for both `C` and `D` and satisfy `∀ c ∈ C, ∀ d ∈ D, c - d ∈ L - L → c ∈ L ∧ d ∈ L`, omitting
   the nonemptiness guard `(L : Set X).Nonempty`. For the empty flat `L = ⊥`, `L` supports every
   convex set and `L - L = ∅` renders the absorption implication vacuous, whereas any separating
   flat contains `C ∩ D` (`¬ IsSeparatingFlat C D ⊥`). The sharp repaired equivalence with
   `(L : Set X).Nonempty` is proved in `characterization_of_the_separating_flats`
   (`Separation.lean`).
   - `erratum_thm_4_5_empty_flat_counterexample` (`X = ℝ`, `C = {0}`, `D = {0}`, `L = ⊥`),
   - `erratum_thm_4_5_unitTriangle_empty_flat` (`X = Fin 2 → ℝ`, `unitTriangle`,
     `shiftedLowerTriangle`, `L = ⊥`),
   - `erratum_thm_4_5_bot_fails_remaining_items` (general empty-flat gap across items 1, 2, 4).

2. **Theorem 6.8 (`\label{loc:bilateral_facial_reduction_with_lexicographic_products.statement}`,
   lines 1746–1754)**: The 1-indexed loop `m ∈ {1, 2, ...}` tests `φ_{m-1}` against Lemma 6.7
   items 1–2 starting from `φ₀ : X → ({0}, {0})` at `m = 1` and updates `φ_m := φ_{m-1} ⋊ ψ_m`
   otherwise, but states termination at `m ≤ dim(X)`. Since adding `k ≤ dim(X)` functionals
   terminates at 1-indexed step `m = k + 1`, the sharp loop bound is `m ≤ dim(X) + 1`:
   - `erratum_thm_6_8_zero_dim_counterexample` (`X = Fin 0 → ℝ`, `dim(X) = 0`, `C = {0}`,
     `D = {0}`): `φ₀` already satisfies item 2 at `m = 1 > 0 = dim(X)`.
   - `erratum_thm_6_8_one_dim_counterexample` (`X = ℝ`, `dim(X) = 1`, `C = {0}`, `D = {1}`): at
     the sole iteration `m = 1 ≤ dim(X)`, `φ₀` fails both items 1 and 2, so the loop cannot
     return for `m ≤ 1`, whereas adding `k = 1` functional `ψ₁(x) = 1/2 - x` strictly separates
     `D` and `C` at `m = 2 ≤ dim(X) + 1`.
   The sharp repaired bound (`k ≤ Module.finrank ℝ X`, `m = k + 1 ≤ Module.finrank ℝ X + 1`) is
   proved in `bilateral_facial_reduction_with_lexicographic_products` (`FacialReduction.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2609_05775

open scoped Pointwise

universe u

section EmptyFlatCounterexamples

/-- The empty affine flat `⊥` is a supporting flat of every convex set `C`. -/
theorem isSupportingFlat_bot_of_convex {X : Type u} [AddCommGroup X] [Module ℝ X]
    {C : Set X} (hC : Convex ℝ C) :
    IsSupportingFlat C (⊥ : AffineSubspace ℝ X) := by
  rw [isSupportingFlat_iff_convex_sdiff hC ⊥, AffineSubspace.bot_coe, Set.sdiff_empty]
  exact hC

/-- For the empty affine flat `⊥`, `(⊥ : Set X) - (⊥ : Set X)` is empty, so the literal
absorption condition in the characterization of separating flats holds vacuously. -/
theorem absorption_bot_vacuous {X : Type u} [AddCommGroup X] [Module ℝ X] (C D : Set X) :
    ∀ c ∈ C, ∀ d ∈ D,
      c - d ∈ ((⊥ : AffineSubspace ℝ X) : Set X) - ((⊥ : AffineSubspace ℝ X) : Set X) →
        c ∈ (⊥ : AffineSubspace ℝ X) ∧ d ∈ (⊥ : AffineSubspace ℝ X) := by
  intro c _ d _ hsub
  rcases hsub with ⟨l₁, hl₁, _⟩
  rw [AffineSubspace.bot_coe] at hl₁
  exact False.elim hl₁

/-- Whenever `(C ∩ D).Nonempty`, the empty affine flat `⊥` cannot be a separating flat of `C`
and `D`. -/
theorem not_isSeparatingFlat_bot_of_nonempty {X : Type u} [AddCommGroup X] [Module ℝ X]
    {C D : Set X} (hCD : (C ∩ D).Nonempty) :
    ¬ IsSeparatingFlat C D (⊥ : AffineSubspace ℝ X) := by
  rintro ⟨Y, _, _, _, _, _, f, ⟨hDle, hCle⟩, hL⟩
  obtain ⟨x₀, hx₀C, hx₀D⟩ := hCD
  have hfx₀ : f x₀ = 0 := le_antisymm (hDle x₀ hx₀D) (hCle x₀ hx₀C)
  have hx₀L : x₀ ∈ ((⊥ : AffineSubspace ℝ X) : Set X) := by
    rw [hL]
    exact hfx₀
  rw [AffineSubspace.bot_coe] at hx₀L
  exact hx₀L

/-- In full generality for convex sets `C, D` with `(C ∩ D).Nonempty`, the empty flat `L = ⊥`
satisfies the unguarded supporting-and-absorption condition while all three remaining equivalent
characterizations of separating flats fail. -/
theorem erratum_thm_4_5_bot_fails_remaining_items {X : Type u} [AddCommGroup X] [Module ℝ X]
    {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty) :
    let L : AffineSubspace ℝ X := ⊥
    IsSupportingFlat C L ∧
      IsSupportingFlat D L ∧
      (∀ c ∈ C, ∀ d ∈ D, c - d ∈ (L : Set X) - (L : Set X) → c ∈ L ∧ d ∈ L) ∧
      ¬ IsSeparatingFlat C D L ∧
      ¬ (∃ U : Submodule ℝ (X × ℝ),
          IsSeparatingSubspace (homogPointedCone C) (homogPointedCone D) U ∧
            (L : Set X) = gamma1 X ⁻¹' (U : Set (X × ℝ))) ∧
      ¬ (∃ Ltilde : Submodule ℝ X,
          IsSupportingSubspace (PointedCone.hull ℝ (C - D)) Ltilde ∧
            (L : Set X) = (Ltilde : Set X) + (C ∩ D)) := by
  intro L
  have hnot2 : ¬ IsSeparatingFlat C D L := not_isSeparatingFlat_bot_of_nonempty hCD
  have htfae := characterization_of_the_separating_flats hC hD hCD L
  have hnot1 : ¬ ∃ U : Submodule ℝ (X × ℝ),
      IsSeparatingSubspace (homogPointedCone C) (homogPointedCone D) U ∧
        (L : Set X) = gamma1 X ⁻¹' (U : Set (X × ℝ)) :=
    fun h1 => hnot2 ((htfae.out 1 2).1 h1)
  have hnot4 : ¬ ∃ Ltilde : Submodule ℝ X,
      IsSupportingSubspace (PointedCone.hull ℝ (C - D)) Ltilde ∧
        (L : Set X) = (Ltilde : Set X) + (C ∩ D) :=
    fun h4 => hnot2 ((htfae.out 4 2).1 h4)
  exact ⟨isSupportingFlat_bot_of_convex hC, isSupportingFlat_bot_of_convex hD,
    absorption_bot_vacuous C D, hnot2, hnot1, hnot4⟩

/-- Concrete one-dimensional counterexample to the unguarded absorption condition in the
characterization of separating flats: on `X = ℝ` with `C = {0}`, `D = {0}`, and `L = ⊥`, all
standing assumptions and literal supporting-plus-absorption conditions hold, yet
`¬ IsSeparatingFlat C D ⊥`. -/
theorem erratum_thm_4_5_empty_flat_counterexample :
    let C : Set ℝ := {0}
    let D : Set ℝ := {0}
    let L : AffineSubspace ℝ ℝ := ⊥
    Convex ℝ C ∧
      Convex ℝ D ∧
      (C ∩ D).Nonempty ∧
      IsSupportingFlat C L ∧
      IsSupportingFlat D L ∧
      (∀ c ∈ C, ∀ d ∈ D, c - d ∈ (L : Set ℝ) - (L : Set ℝ) → c ∈ L ∧ d ∈ L) ∧
      ¬ IsSeparatingFlat C D L := by
  have hC : Convex ℝ ({0} : Set ℝ) := convex_singleton 0
  have hD : Convex ℝ ({0} : Set ℝ) := convex_singleton 0
  have hCD : (({0} : Set ℝ) ∩ {0}).Nonempty := ⟨0, rfl, rfl⟩
  exact ⟨hC, hD, hCD, isSupportingFlat_bot_of_convex hC, isSupportingFlat_bot_of_convex hD,
    absorption_bot_vacuous {0} {0}, not_isSeparatingFlat_bot_of_nonempty hCD⟩

/-- Non-singleton two-dimensional counterexample to the unguarded absorption condition in the
characterization of separating flats: on `Fin 2 → ℝ` with `unitTriangle` and `shiftedLowerTriangle`
(two intersecting triangles) and `L = ⊥`, all standing assumptions and literal
supporting-plus-absorption conditions hold, yet
`¬ IsSeparatingFlat unitTriangle shiftedLowerTriangle ⊥`. -/
theorem erratum_thm_4_5_unitTriangle_empty_flat :
    let C : Set (Fin 2 → ℝ) := unitTriangle
    let D : Set (Fin 2 → ℝ) := shiftedLowerTriangle
    let L : AffineSubspace ℝ (Fin 2 → ℝ) := ⊥
    Convex ℝ C ∧
      Convex ℝ D ∧
      (C ∩ D).Nonempty ∧
      IsSupportingFlat C L ∧
      IsSupportingFlat D L ∧
      (∀ c ∈ C, ∀ d ∈ D,
        c - d ∈ (L : Set (Fin 2 → ℝ)) - (L : Set (Fin 2 → ℝ)) → c ∈ L ∧ d ∈ L) ∧
      ¬ IsSeparatingFlat C D L := by
  have hCD : (unitTriangle ∩ shiftedLowerTriangle).Nonempty := by
    refine ⟨Pi.single (0 : Fin 2) (1 : ℝ), ?_, ?_⟩
    · rw [mem_unitTriangle_iff]
      simp
    · rw [mem_shiftedLowerTriangle_iff]
      norm_num
  exact ⟨unitTriangle_convex, shiftedLowerTriangle_convex, hCD,
    isSupportingFlat_bot_of_convex unitTriangle_convex,
    isSupportingFlat_bot_of_convex shiftedLowerTriangle_convex,
    absorption_bot_vacuous unitTriangle shiftedLowerTriangle,
    not_isSeparatingFlat_bot_of_nonempty hCD⟩

end EmptyFlatCounterexamples

section FacialReductionLoopBoundCounterexamples

private lemma toLex_fin1_lt_iff (u v : Fin 1 → ℝ) :
    toLex u < toLex v ↔ u 0 < v 0 := by
  constructor
  · rintro ⟨i, _, hi⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    exact hi
  · intro h
    exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩

/-- For any trivial target `Y₀` (`[Subsingleton Y₀]`), the unique map `f₀ : ℝ →ᵃ[ℝ] Y₀`
separates `{0}` and `{1}` while failing both strict separation and equality of its kernel flat
with `jointSupportingSubspace {0} {1} = ⊥`. -/
theorem subsingleton_initial_map_fails_alternatives {Y₀ : Type*} [Subsingleton Y₀]
    [AddCommGroup Y₀] [Module ℝ Y₀] [PartialOrder Y₀] (f₀ : ℝ →ᵃ[ℝ] Y₀) :
    SeparatesAffine ({0} : Set ℝ) ({1} : Set ℝ) f₀ ∧
      ¬ (∀ d ∈ ({1} : Set ℝ), ∀ c ∈ ({0} : Set ℝ), f₀ d < f₀ c) ∧
      AffineSubspace.comap f₀ ({0} : AffineSubspace ℝ Y₀) ≠
        jointSupportingSubspace ({0} : Set ℝ) ({1} : Set ℝ) := by
  have hsep : SeparatesAffine ({0} : Set ℝ) ({1} : Set ℝ) f₀ := by
    rw [separatesAffine_iff]
    exact ⟨fun d _ => le_of_eq (Subsingleton.elim (f₀ d) 0),
      fun c _ => le_of_eq (Subsingleton.elim 0 (f₀ c))⟩
  have hnot1 : ¬ (∀ d ∈ ({1} : Set ℝ), ∀ c ∈ ({0} : Set ℝ), f₀ d < f₀ c) := by
    intro h
    have hlt := h 1 rfl 0 rfl
    rw [Subsingleton.elim (f₀ 1) (f₀ 0)] at hlt
    exact lt_irrefl _ hlt
  have hdisj : ({0} : Set ℝ) ∩ {1} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro h0 h1
    linarith
  have hJ : jointSupportingSubspace ({0} : Set ℝ) ({1} : Set ℝ) = ⊥ :=
    jointSupportingSubspace_eq_bot_of_disjoint (convex_singleton 0) (convex_singleton 1) hdisj
  have hcomap : AffineSubspace.comap f₀ ({0} : AffineSubspace ℝ Y₀) = ⊤ := by
    apply SetLike.coe_injective
    ext x
    simp [Subsingleton.elim (f₀ x) 0]
  refine ⟨hsep, hnot1, ?_⟩
  rw [hcomap, hJ]
  intro htop_bot
  have hmem : (0 : ℝ) ∈ (⊥ : AffineSubspace ℝ ℝ) := by
    rw [← htop_bot]
    exact AffineSubspace.mem_top ℝ ℝ 0
  exact hmem

/-- Zero-dimensional counterexample to the 1-indexed termination bound `m ≤ dim(X)` in
bilateral facial reduction: on `X = Fin 0 → ℝ` (`Module.finrank ℝ X = 0`) with `C = {0}` and
`D = {0}`, `φ₀ := lexPiAffine Fin.elim0` separates `C` and `D` and satisfies
`AffineSubspace.comap φ₀ {0} = jointSupportingSubspace C D`, so the 1-indexed loop returns on
iteration `m = 1 > 0 = Module.finrank ℝ X` (with `k = 0 ≤ finrank` functionals and
`m = k + 1 ≤ finrank + 1`). -/
theorem erratum_thm_6_8_zero_dim_counterexample :
    let C : Set (Fin 0 → ℝ) := {0}
    let D : Set (Fin 0 → ℝ) := {0}
    let φ₀ : (Fin 0 → ℝ) →ᵃ[ℝ] Lex (Fin 0 → ℝ) := lexPiAffine Fin.elim0
    FiniteDimensional ℝ (Fin 0 → ℝ) ∧
      Module.finrank ℝ (Fin 0 → ℝ) = 0 ∧
      Convex ℝ C ∧
      Convex ℝ D ∧
      SeparatesAffine C D φ₀ ∧
      ¬ (∀ d ∈ D, ∀ c ∈ C, φ₀ d < φ₀ c) ∧
      AffineSubspace.comap φ₀ ({0} : AffineSubspace ℝ (Lex (Fin 0 → ℝ))) =
        jointSupportingSubspace C D ∧
      ¬ (1 ≤ Module.finrank ℝ (Fin 0 → ℝ)) ∧
      (∀ m : ℕ, 1 ≤ m → ¬ (m ≤ Module.finrank ℝ (Fin 0 → ℝ))) ∧
      0 ≤ Module.finrank ℝ (Fin 0 → ℝ) ∧
      0 + 1 ≤ Module.finrank ℝ (Fin 0 → ℝ) + 1 := by
  intro C D φ₀
  have hfin : Module.finrank ℝ (Fin 0 → ℝ) = 0 := by simp
  have hsep : SeparatesAffine C D φ₀ := by
    rw [separatesAffine_iff]
    exact ⟨fun d _ => by rw [lexPiAffine_finZero_apply],
      fun c _ => by rw [lexPiAffine_finZero_apply]⟩
  have hnot1 : ¬ (∀ d ∈ D, ∀ c ∈ C, φ₀ d < φ₀ c) := fun h => (h 0 rfl 0 rfl).false
  have hcomap_top :
      AffineSubspace.comap φ₀ ({0} : AffineSubspace ℝ (Lex (Fin 0 → ℝ))) = ⊤ := by
    apply SetLike.coe_injective
    ext x
    simp only [AffineSubspace.coe_comap, AffineSubspace.coe_singleton, Set.mem_preimage,
      Set.mem_singleton_iff, AffineSubspace.top_coe, Set.mem_univ, iff_true]
    exact lexPiAffine_finZero_apply Fin.elim0 x
  have hJ_top : jointSupportingSubspace C D = ⊤ := by
    apply SetLike.coe_injective
    ext x
    simp only [AffineSubspace.top_coe, Set.mem_univ, iff_true]
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]
    exact inter_subset_jointSupportingSubspace C D ⟨rfl, rfl⟩
  exact ⟨inferInstance, hfin, convex_singleton 0, convex_singleton 0, hsep, hnot1,
    hcomap_top.trans hJ_top.symm, by omega, fun m hm hle => by omega, by omega, by omega⟩

/-- One-dimensional counterexample to the 1-indexed termination bound `m ≤ dim(X)` in bilateral
facial reduction: on `X = ℝ` (`Module.finrank ℝ ℝ = 1`) with `C = {0}` and `D = {1}`, at the
sole iteration `m = 1 ≤ dim(X)` the initial map `φ₀ = lexPiAffine Fin.elim0` fails both
stopping alternatives, so no `m ≤ 1` can return, while appending `k = 1` affine functional
`ψ₁(x) = -x + 1/2` gives `φ₁ = lexPiAffine ![ψ₁]` (matching `lexProdAffine φ₀ ψ₁`), strictly
separating `D` and `C` at iteration `m = 2 ≤ dim(X) + 1`. -/
theorem erratum_thm_6_8_one_dim_counterexample :
    let C : Set ℝ := {0}
    let D : Set ℝ := {1}
    let φ₀ : ℝ →ᵃ[ℝ] Lex (Fin 0 → ℝ) := lexPiAffine Fin.elim0
    let ψ₁ : ℝ →ᵃ[ℝ] ℝ :=
      (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap + AffineMap.const ℝ ℝ (1 / 2)
    let φ₁ : ℝ →ᵃ[ℝ] Lex (Fin 1 → ℝ) := lexPiAffine ![ψ₁]
    FiniteDimensional ℝ ℝ ∧
      Module.finrank ℝ ℝ = 1 ∧
      Convex ℝ C ∧
      Convex ℝ D ∧
      C ∩ D = ∅ ∧
      SeparatesAffine C D φ₀ ∧
      ¬ (∀ d ∈ D, ∀ c ∈ C, φ₀ d < φ₀ c) ∧
      AffineSubspace.comap φ₀ ({0} : AffineSubspace ℝ (Lex (Fin 0 → ℝ))) ≠
        jointSupportingSubspace C D ∧
      (∃ x ∈ φ₀ ⁻¹' {0}, ∃ y ∈ φ₀ ⁻¹' {0}, ψ₁ x ≠ ψ₁ y) ∧
      SeparatesAffine C D (lexProdAffine φ₀ ψ₁) ∧
      SeparatesAffine C D φ₁ ∧
      (∀ d ∈ D, ∀ c ∈ C, lexProdAffine φ₀ ψ₁ d < lexProdAffine φ₀ ψ₁ c) ∧
      (∀ d ∈ D, ∀ c ∈ C, φ₁ d < φ₁ c) ∧
      1 ≤ Module.finrank ℝ ℝ ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ Module.finrank ℝ ℝ → m = 1) ∧
      ¬ (2 ≤ Module.finrank ℝ ℝ) ∧
      1 + 1 ≤ Module.finrank ℝ ℝ + 1 := by
  intro C D φ₀ ψ₁ φ₁
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hdisj : C ∩ D = ∅ := by
    ext x
    simp only [C, D, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h0 h1
    linarith
  obtain ⟨hsep0, hnot1, hnot2⟩ := subsingleton_initial_map_fails_alternatives φ₀
  have hψ0 : ψ₁ 0 = 1 / 2 := by simp [ψ₁]
  have hψ1 : ψ₁ 1 = -1 / 2 := by simp [ψ₁]; norm_num
  have hnonconst : ∃ x ∈ φ₀ ⁻¹' {0}, ∃ y ∈ φ₀ ⁻¹' {0}, ψ₁ x ≠ ψ₁ y := by
    refine ⟨0, ?_, 1, ?_, ?_⟩
    · rw [Set.mem_preimage, Set.mem_singleton_iff]
      exact lexPiAffine_finZero_apply Fin.elim0 0
    · rw [Set.mem_preimage, Set.mem_singleton_iff]
      exact lexPiAffine_finZero_apply Fin.elim0 1
    · rw [hψ0, hψ1]
      norm_num
  have hsnoc_eq : Fin.snoc (α := fun _ => (ℝ →ᵃ[ℝ] ℝ)) Fin.elim0 ψ₁ = ![ψ₁] := by
    ext i x
    fin_cases i
    change Fin.snoc (α := fun _ => (ℝ →ᵃ[ℝ] ℝ)) Fin.elim0 ψ₁ (Fin.last 0) x = ψ₁ x
    rw [Fin.snoc_last]
  have hsep_prod : SeparatesAffine C D (lexProdAffine φ₀ ψ₁) := by
    rw [separatesAffine_iff]
    refine ⟨fun d hd => ?_, fun c hc => ?_⟩
    · rw [Set.mem_singleton_iff] at hd
      rw [hd, lexProdAffine_apply, lexPiAffine_finZero_apply]
      exact le_of_lt (Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, by rw [hψ1]; norm_num⟩))
    · rw [Set.mem_singleton_iff] at hc
      rw [hc, lexProdAffine_apply, lexPiAffine_finZero_apply]
      exact le_of_lt (Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, by rw [hψ0]; norm_num⟩))
  have hsep1 : SeparatesAffine C D φ₁ := by
    have h := (separatesAffine_lexPiAffine_snoc_iff (C := C) (D := D) Fin.elim0 ψ₁).2 hsep_prod
    simpa [φ₁, hsnoc_eq] using h
  have hstrict_prod : ∀ d ∈ D, ∀ c ∈ C, lexProdAffine φ₀ ψ₁ d < lexProdAffine φ₀ ψ₁ c := by
    intro d hd c hc
    rw [Set.mem_singleton_iff] at hd hc
    rw [hd, hc, lexProdAffine_apply, lexProdAffine_apply, lexPiAffine_finZero_apply,
      lexPiAffine_finZero_apply]
    exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, by rw [hψ1, hψ0]; norm_num⟩)
  have hstrict1 : ∀ d ∈ D, ∀ c ∈ C, φ₁ d < φ₁ c := by
    intro d hd c hc
    rw [Set.mem_singleton_iff] at hd hc
    rw [hd, hc]
    dsimp only [φ₁]
    rw [lexPiAffine_apply, lexPiAffine_apply, toLex_fin1_lt_iff]
    simp [hψ1, hψ0]
    norm_num
  exact ⟨inferInstance, hfin, convex_singleton 0, convex_singleton 1, hdisj, hsep0, hnot1,
    hnot2, hnonconst, hsep_prod, hsep1, hstrict_prod, hstrict1,
    by omega, fun m hm hle => by omega, by omega, by omega⟩

end FacialReductionLoopBoundCounterexamples

end Papers.arxiv_2609_05775
