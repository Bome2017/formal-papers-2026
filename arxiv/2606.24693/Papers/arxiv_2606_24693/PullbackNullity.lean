module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2606_24693.StripedTiles

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Pullback Nullity Equivalence and Planar Lattice Matrix Rank

This module establishes the abstract linear-algebraic pullback nullity criterion and the rank-2
non-collinearity characterization for $2 \times 4$ integer matrices encoding planar quadrilaterals,
together with row-indexed boundary-incidence matrices for Wang tile enumerations.

## Main declarations

* `pullbackDiff`, `pullbackSubmodule`, `range_pullbackDiff`, `map_comp_fst_pullbackSubmodule`,
  `map_comp_snd_pullbackSubmodule`, `pullback_nullity_tfae`:
  pullback difference map $F = f_2 \circ \pi_2 - f_1 \circ \pi_1$, pullback submodule, range and
  intersection identities, and the four-way equivalence of nullity difference, rank difference,
  range-intersection dimension, and $d$-dimensional pullback lift when $f_1$ is injective.
* `quadStripeMatrix`, `quadFin4Matrix`, `pairIntMatrix`,
  `rank_map_intCast_eq_two_iff_not_areCollinearSet`,
  `rank_quadStripeMatrix_map_intCast_eq_two_iff`:
  $2 \times 4$ and $2 \times \alpha$ integer matrix encodings of planar lattice points and
  equivalence of real matrix rank $2$ with non-collinearity with the origin.
* `indexedIncidenceIntMatrix`: row-indexed signed boundary-incidence integer matrix for an indexed
  family of Wang tiles.

## Source correspondence

* `main.tex`:
  - , ,
    :
    `pullbackDiff`, `pullbackSubmodule`, `range_pullbackDiff`, `map_comp_fst_pullbackSubmodule`,
    `map_comp_snd_pullbackSubmodule`, `pullback_nullity_sub_iff_rank_sub`,
    `pullback_rank_sub_iff_le_finrank_inf`, `pullback_le_finrank_inf_iff_exists_submodule`,
    `pullback_nullity_sub_iff_le_finrank_inf`, `pullback_nullity_sub_iff_exists_submodule`,
    `pullback_rank_sub_iff_exists_submodule`, `pullback_nullity_tfae`.
  -  ($2 \times 4$ quadrilateral matrix rank and boundary matrix):
    `quadStripeMatrix`, `quadFin4Matrix`, `pairIntMatrix`,
    `rank_map_intCast_eq_two_iff_not_areCollinearSet`,
    `rank_quadStripeMatrix_map_intCast_eq_two_iff`, `indexedIncidenceIntMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_24693

open Dynamics

/-! ### Pullback of two linear transformations -/

section PullbackRing

variable {K U₁ U₂ V : Type*} [Ring K]
  [AddCommGroup U₁] [Module K U₁] [AddCommGroup U₂] [Module K U₂] [AddCommGroup V] [Module K V]

/-- For two linear maps `f₁ : U₁ →ₗ[K] V` and `f₂ : U₂ →ₗ[K] V`, the pullback difference map
`F = f₂ ∘ π₂ - f₁ ∘ π₁ : U₁ × U₂ →ₗ[K] V` sending `(u₁, u₂)` to `f₂ u₂ - f₁ u₁`. -/
def pullbackDiff (f₁ : U₁ →ₗ[K] V) (f₂ : U₂ →ₗ[K] V) : U₁ × U₂ →ₗ[K] V :=
  f₂.comp (LinearMap.snd K U₁ U₂) - f₁.comp (LinearMap.fst K U₁ U₂)
theorem pullbackDiff_def (f₁ : U₁ →ₗ[K] V) (f₂ : U₂ →ₗ[K] V) :
    pullbackDiff f₁ f₂ = f₂.comp (LinearMap.snd K U₁ U₂) - f₁.comp (LinearMap.fst K U₁ U₂) := rfl
@[simp, grind =] theorem pullbackDiff_apply (f₁ : U₁ →ₗ[K] V) (f₂ : U₂ →ₗ[K] V) (x : U₁ × U₂) :
    pullbackDiff f₁ f₂ x = f₂ x.2 - f₁ x.1 := rfl

/-- The pullback submodule `X = ker(f₂ ∘ π₂ - f₁ ∘ π₁) = {(u₁, u₂) | f₁ u₁ = f₂ u₂}` of two
linear maps `f₁ : U₁ →ₗ[K] V` and `f₂ : U₂ →ₗ[K] V`. -/
def pullbackSubmodule (f₁ : U₁ →ₗ[K] V) (f₂ : U₂ →ₗ[K] V) : Submodule K (U₁ × U₂) :=
  LinearMap.ker (pullbackDiff f₁ f₂)
theorem pullbackSubmodule_def (f₁ : U₁ →ₗ[K] V) (f₂ : U₂ →ₗ[K] V) :
    pullbackSubmodule f₁ f₂ = LinearMap.ker (pullbackDiff f₁ f₂) := rfl
@[simp, grind =] theorem mem_pullbackSubmodule_iff {f₁ : U₁ →ₗ[K] V} {f₂ : U₂ →ₗ[K] V}
    {x : U₁ × U₂} : x ∈ pullbackSubmodule f₁ f₂ ↔ f₁ x.1 = f₂ x.2 := by
  rw [pullbackSubmodule_def, LinearMap.mem_ker, pullbackDiff_apply, sub_eq_zero, eq_comm]

/-- The image of `pullbackDiff f₁ f₂` equals `range f₁ ⊔ range f₂`. -/
theorem range_pullbackDiff (f₁ : U₁ →ₗ[K] V) (f₂ : U₂ →ₗ[K] V) :
    LinearMap.range (pullbackDiff f₁ f₂) = LinearMap.range f₁ ⊔ LinearMap.range f₂ :=
  le_antisymm (by rintro _ ⟨⟨u₁, u₂⟩, rfl⟩; rw [pullbackDiff_apply, sub_eq_neg_add, ← map_neg]
                  exact Submodule.add_mem_sup ⟨-u₁, rfl⟩ ⟨u₂, rfl⟩)
    (sup_le (by rintro _ ⟨u₁, rfl⟩; exact ⟨(-u₁, 0), by simp⟩)
      (by rintro _ ⟨u₂, rfl⟩; exact ⟨(0, u₂), by simp⟩))

/-- Pushing `pullbackSubmodule f₁ f₂` forward along `f₁ ∘ π₁` recovers `range f₁ ⊓ range f₂`. -/
theorem map_comp_fst_pullbackSubmodule (f₁ : U₁ →ₗ[K] V) (f₂ : U₂ →ₗ[K] V) :
    (pullbackSubmodule f₁ f₂).map (f₁.comp (LinearMap.fst K U₁ U₂)) =
      LinearMap.range f₁ ⊓ LinearMap.range f₂ := by
  ext v; simp only [Submodule.mem_map, mem_pullbackSubmodule_iff, LinearMap.comp_apply,
    LinearMap.fst_apply, Submodule.mem_inf, LinearMap.mem_range, Prod.exists]
  exact ⟨fun ⟨u₁, u₂, h12, hv⟩ ↦ ⟨⟨u₁, hv⟩, ⟨u₂, h12.symm.trans hv⟩⟩,
    fun ⟨⟨u₁, hv⟩, ⟨u₂, hu₂⟩⟩ ↦ ⟨u₁, u₂, hv.trans hu₂.symm, hv⟩⟩

/-- Pushing `pullbackSubmodule f₁ f₂` forward along `f₂ ∘ π₂` recovers `range f₁ ⊓ range f₂`. -/
theorem map_comp_snd_pullbackSubmodule (f₁ : U₁ →ₗ[K] V) (f₂ : U₂ →ₗ[K] V) :
    (pullbackSubmodule f₁ f₂).map (f₂.comp (LinearMap.snd K U₁ U₂)) =
      LinearMap.range f₁ ⊓ LinearMap.range f₂ := by
  ext v; simp only [Submodule.mem_map, mem_pullbackSubmodule_iff, LinearMap.comp_apply,
    LinearMap.snd_apply, Submodule.mem_inf, LinearMap.mem_range, Prod.exists]
  exact ⟨fun ⟨u₁, u₂, h12, hv⟩ ↦ ⟨⟨u₁, h12.trans hv⟩, ⟨u₂, hv⟩⟩,
    fun ⟨⟨u₁, hv⟩, ⟨u₂, hu₂⟩⟩ ↦ ⟨u₁, u₂, hv.trans hu₂.symm, hu₂⟩⟩

end PullbackRing

section PullbackField

variable {K U₁ U₂ V : Type*} [Field K]
  [AddCommGroup U₁] [Module K U₁] [AddCommGroup U₂] [Module K U₂] [AddCommGroup V] [Module K V]
  [FiniteDimensional K U₁] [FiniteDimensional K U₂]

/-- By rank-nullity on `U₁ × U₂` and `U₂`, `nullity(F) - nullity(f₂) ≥ d` is equivalent to
`rank(F) - rank(f₂) ≤ dim(U₁) - d`. -/
theorem pullback_nullity_sub_iff_rank_sub (f₁ : U₁ →ₗ[K] V) (f₂ : U₂ →ₗ[K] V) (d : ℕ) :
    (d : ℤ) ≤ (Module.finrank K (LinearMap.ker (pullbackDiff f₁ f₂)) : ℤ) -
        (Module.finrank K (LinearMap.ker f₂) : ℤ) ↔
      (Module.finrank K (LinearMap.range (pullbackDiff f₁ f₂)) : ℤ) -
          (Module.finrank K (LinearMap.range f₂) : ℤ) ≤
        (Module.finrank K U₁ : ℤ) - (d : ℤ) := by
  have hF := (pullbackDiff f₁ f₂).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hF
  have h2 := f₂.finrank_range_add_finrank_ker
  omega

/-- When `f₁` is injective, `rank(F) - rank(f₂) ≤ dim(U₁) - d` is equivalent to
`d ≤ dim(Im(f₁) ∩ Im(f₂))`. -/
theorem pullback_rank_sub_iff_le_finrank_inf {f₁ : U₁ →ₗ[K] V} (hf₁ : Function.Injective f₁)
    (f₂ : U₂ →ₗ[K] V) (d : ℕ) :
    (Module.finrank K (LinearMap.range (pullbackDiff f₁ f₂)) : ℤ) -
        (Module.finrank K (LinearMap.range f₂) : ℤ) ≤
      (Module.finrank K U₁ : ℤ) - (d : ℤ) ↔
      d ≤ Module.finrank K ↥(LinearMap.range f₁ ⊓ LinearMap.range f₂) := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f₁) (LinearMap.range f₂)
  rw [← range_pullbackDiff f₁ f₂, LinearMap.finrank_range_of_inj hf₁] at hsup
  omega

/-- When `f₁` is injective, `d ≤ dim(Im(f₁) ∩ Im(f₂))` is equivalent to the existence of a
`d`-dimensional subspace `X' ≤ pullbackSubmodule f₁ f₂` whose first projection has dimension `d`. -/
theorem pullback_le_finrank_inf_iff_exists_submodule {f₁ : U₁ →ₗ[K] V}
    (hf₁ : Function.Injective f₁) (f₂ : U₂ →ₗ[K] V) (d : ℕ) :
    d ≤ Module.finrank K ↥(LinearMap.range f₁ ⊓ LinearMap.range f₂) ↔
      ∃ X' : Submodule K (U₁ × U₂), X' ≤ pullbackSubmodule f₁ f₂ ∧
        Module.finrank K X' = d ∧ Module.finrank K ↥(X'.map (LinearMap.fst K U₁ U₂)) = d := by
  let X := pullbackSubmodule f₁ f₂
  let π₁ := LinearMap.fst K U₁ U₂
  constructor
  · intro hd
    have hX_eq : Module.finrank K ↥(X.map π₁) =
        Module.finrank K ↥(LinearMap.range f₁ ⊓ LinearMap.range f₂) := by
      rw [← map_comp_fst_pullbackSubmodule f₁ f₂, Submodule.map_comp]
      exact (Submodule.equivMapOfInjective f₁ hf₁ (X.map π₁)).finrank_eq
    have hd' : d ≤ Module.finrank K ↥(X.map π₁) := hX_eq ▸ hd
    let b := Module.finBasis K ↥(X.map π₁)
    choose x hx_mem hx_fst using fun i : Fin d ↦ Submodule.mem_map.mp (b (Fin.castLE hd' i)).2
    have hli_fst : LinearIndependent K (π₁ ∘ x) := by
      have hsub : LinearIndependent K (fun j ↦ (b j).1) :=
        b.linearIndependent.map' (X.map π₁).subtype (Submodule.ker_subtype _)
      rw [show π₁ ∘ x = (fun j ↦ (b j).1) ∘ Fin.castLE hd' from funext hx_fst]
      exact hsub.comp (Fin.castLE hd') (Fin.castLE_injective hd')
    have hli_x : LinearIndependent K x := LinearIndependent.of_comp π₁ hli_fst
    refine ⟨Submodule.span K (Set.range x), Submodule.span_le.mpr ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hx_mem i
    · rw [finrank_span_eq_card hli_x, Fintype.card_fin]
    · rw [LinearMap.map_span, ← Set.range_comp, finrank_span_eq_card hli_fst, Fintype.card_fin]
  · rintro ⟨X', hX'le, _, hX'fst⟩
    have hsub : (X'.map π₁).map f₁ ≤ LinearMap.range f₁ ⊓ LinearMap.range f₂ := by
      rw [← Submodule.map_comp, ← map_comp_fst_pullbackSubmodule f₁ f₂]
      exact Submodule.map_mono hX'le
    have heq : Module.finrank K ↥((X'.map π₁).map f₁) = d := by
      rw [← (Submodule.equivMapOfInjective f₁ hf₁ (X'.map π₁)).finrank_eq, hX'fst]
    exact heq ▸ Submodule.finrank_mono hsub

/-- When `f₁` is injective, `nullity(F) - nullity(f₂) ≥ d` is equivalent to
`d ≤ dim(Im(f₁) ∩ Im(f₂))`. -/
theorem pullback_nullity_sub_iff_le_finrank_inf {f₁ : U₁ →ₗ[K] V} (hf₁ : Function.Injective f₁)
    (f₂ : U₂ →ₗ[K] V) (d : ℕ) :
    (d : ℤ) ≤ (Module.finrank K (LinearMap.ker (pullbackDiff f₁ f₂)) : ℤ) -
        (Module.finrank K (LinearMap.ker f₂) : ℤ) ↔
      d ≤ Module.finrank K ↥(LinearMap.range f₁ ⊓ LinearMap.range f₂) :=
  (pullback_nullity_sub_iff_rank_sub f₁ f₂ d).trans (pullback_rank_sub_iff_le_finrank_inf hf₁ f₂ d)

/-- When `f₁` is injective, `nullity(F) - nullity(f₂) ≥ d` is equivalent to the existence of a
`d`-dimensional subspace `X' ≤ pullbackSubmodule f₁ f₂` with `dim(π₁(X')) = d`. -/
theorem pullback_nullity_sub_iff_exists_submodule {f₁ : U₁ →ₗ[K] V} (hf₁ : Function.Injective f₁)
    (f₂ : U₂ →ₗ[K] V) (d : ℕ) :
    (d : ℤ) ≤ (Module.finrank K (LinearMap.ker (pullbackDiff f₁ f₂)) : ℤ) -
        (Module.finrank K (LinearMap.ker f₂) : ℤ) ↔
      ∃ X' : Submodule K (U₁ × U₂), X' ≤ pullbackSubmodule f₁ f₂ ∧
        Module.finrank K X' = d ∧ Module.finrank K ↥(X'.map (LinearMap.fst K U₁ U₂)) = d :=
  (pullback_nullity_sub_iff_le_finrank_inf hf₁ f₂ d).trans
    (pullback_le_finrank_inf_iff_exists_submodule hf₁ f₂ d)

/-- When `f₁` is injective, `rank(F) - rank(f₂) ≤ dim(U₁) - d` is equivalent to the existence of a
`d`-dimensional subspace `X' ≤ pullbackSubmodule f₁ f₂` with `dim(π₁(X')) = d`. -/
theorem pullback_rank_sub_iff_exists_submodule {f₁ : U₁ →ₗ[K] V} (hf₁ : Function.Injective f₁)
    (f₂ : U₂ →ₗ[K] V) (d : ℕ) :
    (Module.finrank K (LinearMap.range (pullbackDiff f₁ f₂)) : ℤ) -
        (Module.finrank K (LinearMap.range f₂) : ℤ) ≤
      (Module.finrank K U₁ : ℤ) - (d : ℤ) ↔
      ∃ X' : Submodule K (U₁ × U₂), X' ≤ pullbackSubmodule f₁ f₂ ∧
        Module.finrank K X' = d ∧ Module.finrank K ↥(X'.map (LinearMap.fst K U₁ U₂)) = d :=
  (pullback_rank_sub_iff_le_finrank_inf hf₁ f₂ d).trans
    (pullback_le_finrank_inf_iff_exists_submodule hf₁ f₂ d)

/-- Four-way `List.TFAE` equivalence for the pullback difference map `F = pullbackDiff f₁ f₂` when
`f₁ : U₁ →ₗ[K] V` is injective and `U₁, U₂` are finite-dimensional over `K`. -/
theorem pullback_nullity_tfae {f₁ : U₁ →ₗ[K] V} (hf₁ : Function.Injective f₁)
    (f₂ : U₂ →ₗ[K] V) (d : ℕ) :
    [ (d : ℤ) ≤ (Module.finrank K (LinearMap.ker (pullbackDiff f₁ f₂)) : ℤ) -
        (Module.finrank K (LinearMap.ker f₂) : ℤ),
      (Module.finrank K (LinearMap.range (pullbackDiff f₁ f₂)) : ℤ) -
        (Module.finrank K (LinearMap.range f₂) : ℤ) ≤ (Module.finrank K U₁ : ℤ) - (d : ℤ),
      d ≤ Module.finrank K ↥(LinearMap.range f₁ ⊓ LinearMap.range f₂),
      ∃ X' : Submodule K (U₁ × U₂), X' ≤ pullbackSubmodule f₁ f₂ ∧
        Module.finrank K X' = d ∧
        Module.finrank K ↥(X'.map (LinearMap.fst K U₁ U₂)) = d ].TFAE := by
  refine List.tfae_of_forall (b := d ≤ Module.finrank K ↥(LinearMap.range f₁ ⊓ LinearMap.range f₂))
    fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact pullback_nullity_sub_iff_le_finrank_inf hf₁ f₂ d
  · exact pullback_rank_sub_iff_le_finrank_inf hf₁ f₂ d
  · exact Iff.rfl
  · exact (pullback_le_finrank_inf_iff_exists_submodule hf₁ f₂ d).symm

end PullbackField

/-! ### Integer matrix encodings of planar points and rank-2 non-collinearity -/

/-- Encodes four integer lattice points `A, B, C, D : ℤ × ℤ` as the `2 × StripeType` integer matrix
whose columns in order `(square, boxminus, boxbar, boxplus)` are `A, B, C, D`. -/
def quadStripeMatrix (A B C D : ℤ × ℤ) : Matrix (Fin 2) StripeType ℤ :=
  Matrix.of (Fin.cases (fun s ↦ (quadVertex A B C D s).1) (fun _ s ↦ (quadVertex A B C D s).2))

theorem quadStripeMatrix_def (A B C D : ℤ × ℤ) :
    quadStripeMatrix A B C D = Matrix.of (Fin.cases (fun s ↦ (quadVertex A B C D s).1)
      (fun _ s ↦ (quadVertex A B C D s).2)) := rfl
@[simp, grind =] theorem quadStripeMatrix_zero (A B C D : ℤ × ℤ) (s : StripeType) :
    quadStripeMatrix A B C D 0 s = (quadVertex A B C D s).1 := rfl
@[simp, grind =] theorem quadStripeMatrix_one (A B C D : ℤ × ℤ) (s : StripeType) :
    quadStripeMatrix A B C D 1 s = (quadVertex A B C D s).2 := rfl

/-- Encodes four integer lattice points `A, B, C, D : ℤ × ℤ` as the `2 × 4` integer matrix
`((A₁, B₁, C₁, D₁), (A₂, B₂, C₂, D₂))`. -/
def quadFin4Matrix (A B C D : ℤ × ℤ) : Matrix (Fin 2) (Fin 4) ℤ :=
  Matrix.of (Fin.cases ![A.1, B.1, C.1, D.1] (fun _ ↦ ![A.2, B.2, C.2, D.2]))
theorem quadFin4Matrix_def (A B C D : ℤ × ℤ) :
    quadFin4Matrix A B C D =
      Matrix.of (Fin.cases ![A.1, B.1, C.1, D.1] (fun _ ↦ ![A.2, B.2, C.2, D.2])) := rfl
@[simp, grind =] theorem quadFin4Matrix_zero (A B C D : ℤ × ℤ) (c : Fin 4) :
    quadFin4Matrix A B C D 0 c = ![A.1, B.1, C.1, D.1] c := rfl
@[simp, grind =] theorem quadFin4Matrix_one (A B C D : ℤ × ℤ) (c : Fin 4) :
    quadFin4Matrix A B C D 1 c = ![A.2, B.2, C.2, D.2] c := rfl

/-- Encodes an integer-lattice map `f : α → ℤ × ℤ` as the `2 × α` integer matrix whose column `a`
is `((f a).1, (f a).2)`. -/
def pairIntMatrix {α : Type*} (f : α → ℤ × ℤ) : Matrix (Fin 2) α ℤ :=
  Matrix.of (Fin.cases (fun a ↦ (f a).1) (fun _ a ↦ (f a).2))
theorem pairIntMatrix_def {α : Type*} (f : α → ℤ × ℤ) :
    pairIntMatrix f = Matrix.of (Fin.cases (fun a ↦ (f a).1) (fun _ a ↦ (f a).2)) := rfl
@[simp, grind =] theorem pairIntMatrix_zero {α : Type*} (f : α → ℤ × ℤ) (a : α) :
    pairIntMatrix f 0 a = (f a).1 := rfl
@[simp, grind =] theorem pairIntMatrix_one {α : Type*} (f : α → ℤ × ℤ) (a : α) :
    pairIntMatrix f 1 a = (f a).2 := rfl

private lemma fin2_emb_det_eq_or_neg {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R)
    (r : Fin 2 ↪ Fin 2) :
    (B.submatrix r id).det = B 0 0 * B 1 1 - B 1 0 * B 0 1 ∨
      (B.submatrix r id).det = -(B 0 0 * B 1 1 - B 1 0 * B 0 1) := by
  have h0 : r 0 = 0 ∨ r 0 = 1 := by rcases Fin.exists_fin_two.mp ⟨r 0, rfl⟩ with h | h <;> simp [h]
  have h1 : r 1 = 0 ∨ r 1 = 1 := by rcases Fin.exists_fin_two.mp ⟨r 1, rfl⟩ with h | h <;> simp [h]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact (Fin.zero_ne_one (r.injective (h0.trans h1.symm))).elim
  · left; rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, id_eq, h0, h1]; ring
  · right; rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, id_eq, h0, h1]; ring
  · exact (Fin.zero_ne_one (r.injective (h0.trans h1.symm))).elim

/-- A `2 × StripeType` integer matrix `M` has real rank `2` if and only if the origin `(0, 0)` and
the four column points of `M` in `ℝ × ℝ` are non-collinear. -/
theorem rank_map_intCast_eq_two_iff_not_areCollinearSet (M : Matrix (Fin 2) StripeType ℤ) :
    (M.map (Int.cast : ℤ → ℝ)).rank = 2 ↔
      ¬ AreCollinearSet ({(0, 0),
          intPoint (M 0 .square, M 1 .square), intPoint (M 0 .boxminus, M 1 .boxminus),
          intPoint (M 0 .boxbar, M 1 .boxbar), intPoint (M 0 .boxplus, M 1 .boxplus)} :
          Set (ℝ × ℝ)) := by
  let MR := M.map (Int.cast : ℤ → ℝ)
  let P : StripeType → ℝ × ℝ := fun s ↦ intPoint (M 0 s, M 1 s)
  have hcol_set : ({P .square, P .boxminus, P .boxbar, P .boxplus} : Set (ℝ × ℝ)) =
      Set.range P := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨by rintro (rfl | rfl | rfl | rfl)
              · exact ⟨.square, rfl⟩
              · exact ⟨.boxminus, rfl⟩
              · exact ⟨.boxbar, rfl⟩
              · exact ⟨.boxplus, rfl⟩,
      by rintro ⟨s, rfl⟩; cases s <;> tauto⟩
  have hle : MR.rank ≤ 2 := by simpa using MR.rank_le_card_height
  have heq_iff : MR.rank = 2 ↔ 2 ≤ MR.rank := ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hle h⟩
  rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, areCollinearSet_origin_four_iff, hcol_set, heq_iff,
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, not_forall]
  constructor
  · rintro ⟨r, c, hdet⟩
    refine ⟨c 0, c 1, fun hd0 ↦ hdet ?_⟩
    change ((MR.submatrix id c).submatrix r id).det = 0
    have hbase : (MR.submatrix id c) 0 0 * (MR.submatrix id c) 1 1 -
        (MR.submatrix id c) 1 0 * (MR.submatrix id c) 0 1 = det2 (P (c 0)) (P (c 1)) := by
      simp [MR, P, det2_def]
    rcases fin2_emb_det_eq_or_neg (MR.submatrix id c) r with h | h <;> rw [h, hbase, hd0]
    exact neg_zero
  · rintro ⟨s₁, s₂, hd⟩
    have hs_ne : s₁ ≠ s₂ := fun h ↦ hd (h ▸ det2_self (P s₁))
    have hinj : Function.Injective ![s₁, s₂] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [hs_ne.symm]
    refine ⟨Function.Embedding.refl (Fin 2), ⟨![s₁, s₂], hinj⟩, fun h0 ↦ hd ?_⟩
    rw [Matrix.det_fin_two] at h0
    simp only [MR, P, det2_def, Matrix.submatrix_apply, Function.Embedding.refl_apply,
      Function.Embedding.coeFn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.map_apply,
      intPoint_fst, intPoint_snd] at h0 ⊢
    linarith

/-- `quadStripeMatrix A B C D` has real rank `2` iff `{(0, 0), A, B, C, D}` is non-collinear in
`ℝ × ℝ`. -/
theorem rank_quadStripeMatrix_map_intCast_eq_two_iff (A B C D : ℤ × ℤ) :
    ((quadStripeMatrix A B C D).map (Int.cast : ℤ → ℝ)).rank = 2 ↔
      ¬ AreCollinearSet ({(0, 0), intPoint A, intPoint B, intPoint C, intPoint D} : Set (ℝ × ℝ)) :=
  rank_map_intCast_eq_two_iff_not_areCollinearSet (quadStripeMatrix A B C D)

/-- `quadFin4Matrix A B C D` has real rank `2` iff `{(0, 0), A, B, C, D}` is non-collinear in
`ℝ × ℝ`. -/
theorem rank_quadFin4Matrix_map_intCast_eq_two_iff (A B C D : ℤ × ℤ) :
    ((quadFin4Matrix A B C D).map (Int.cast : ℤ → ℝ)).rank = 2 ↔
      ¬ AreCollinearSet
          ({(0, 0), intPoint A, intPoint B, intPoint C, intPoint D} : Set (ℝ × ℝ)) := by
  have hsub : ((quadFin4Matrix A B C D).map (Int.cast : ℤ → ℝ)).submatrix
      (Equiv.refl (Fin 2)) StripeType.equivFin4 =
      (quadStripeMatrix A B C D).map (Int.cast : ℤ → ℝ) := by
    ext r s; fin_cases r <;> cases s <;> rfl
  rw [← Matrix.rank_submatrix _ (Equiv.refl (Fin 2)) StripeType.equivFin4, hsub,
    rank_quadStripeMatrix_map_intCast_eq_two_iff]

/-- Row-indexed `{-1, 0, 1}` edge-incidence matrix `ℳ_τ : Matrix ι (I ⊕ J) ℤ` associated to a
tile family `τ : ι → WangTile I J`. -/
noncomputable def indexedIncidenceIntMatrix {I J ι : Type*} (τ : ι → WangTile I J) :
    Matrix ι (I ⊕ J) ℤ := by
  classical
  exact Matrix.of fun k e ↦ match e with
    | Sum.inl i => (if (τ k).east = i then 1 else 0) - (if (τ k).west = i then 1 else 0)
    | Sum.inr j => (if (τ k).north = j then 1 else 0) - (if (τ k).south = j then 1 else 0)

/-- Computable matrix formula for `indexedIncidenceIntMatrix τ` when `I` and `J` have decidable
equality. -/
theorem indexedIncidenceIntMatrix_eq {I J ι : Type*} (τ : ι → WangTile I J)
    [DecidableEq I] [DecidableEq J] :
    indexedIncidenceIntMatrix τ = Matrix.of fun k e ↦ match e with
      | Sum.inl i => (if (τ k).east = i then 1 else 0) - (if (τ k).west = i then 1 else 0)
      | Sum.inr j => (if (τ k).north = j then 1 else 0) - (if (τ k).south = j then 1 else 0) := by
  ext k (i | j) <;>
    { dsimp only [indexedIncidenceIntMatrix, Matrix.of_apply]
      congr 1 <;> exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl) }

@[simp, grind =] theorem indexedIncidenceIntMatrix_inl {I J ι : Type*} [DecidableEq I]
    (τ : ι → WangTile I J) (k : ι) (i : I) :
    indexedIncidenceIntMatrix τ k (Sum.inl i) =
      (if (τ k).east = i then 1 else 0) - (if (τ k).west = i then 1 else 0) := by
  dsimp only [indexedIncidenceIntMatrix, Matrix.of_apply]
  congr 1 <;> exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =] theorem indexedIncidenceIntMatrix_inr {I J ι : Type*} [DecidableEq J]
    (τ : ι → WangTile I J) (k : ι) (j : J) :
    indexedIncidenceIntMatrix τ k (Sum.inr j) =
      (if (τ k).north = j then 1 else 0) - (if (τ k).south = j then 1 else 0) := by
  dsimp only [indexedIncidenceIntMatrix, Matrix.of_apply]
  congr 1 <;> exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)


end Papers.arxiv_2606_24693
