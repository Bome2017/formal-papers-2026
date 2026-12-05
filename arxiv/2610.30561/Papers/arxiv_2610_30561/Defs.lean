module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "Classification of binary,
   ternary and quaternary Hermitian LCD codes", arXiv:2610.30561 (v1),
   https://arxiv.org/abs/2610.30561. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.InformationTheory.Coding.LCD
public import TauCeti.FieldTheory.Finite.Four
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.InformationTheory.Coding.DirectSum
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.GaloisDual.Frobenius
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Preliminaries for Hermitian and Euclidean LCD Codes

This file develops the unified Euclidean/Hermitian coding-theory preliminaries of Section 2.1 of
Ishizuka (arXiv:2610.30561v1). An involutive field automorphism `σ : F ≃+* F` simultaneously
captures the Euclidean inner product (`σ = RingEquiv.refl F`) and the Hermitian inner product over
`𝔽_{p^2}` (`σ = frobeniusEquiv F p`), using `TauCeti`'s canonical `RingEquiv.galoisDual` and
`RingHom.sesquilinearForm`.

## Main definitions

* `Papers.«arxiv-2610.30561».galoisHull`, `Papers.«arxiv-2610.30561».galoisHullDim`: the
  `σ`-hull `C ⊓ σ.galoisDual C` and its dimension.
* `Papers.«arxiv-2610.30561».IsGaloisLCD`: the `σ`-LCD predicate `Disjoint C (σ.galoisDual C)`.
* `Papers.«arxiv-2610.30561».gramMatrix`: the conjugate Gram matrix `G * (G.map σ)ᵀ`.
* `Papers.«arxiv-2610.30561».IsUnitaryMonomial`: condition `∀ a : Fˣ, (a : F) * σ a = 1`, which
  characterizes the three cases (`𝔽_2`, `𝔽_3` Euclidean and `𝔽_4` Hermitian) where monomial
  transformations preserve the inner product.
* `Papers.«arxiv-2610.30561».codeEquivGroup`, `Papers.«arxiv-2610.30561».codeAut`,
  `Papers.«arxiv-2610.30561».AreCodeEquivalent`: the symmetry group `𝒢_n`, automorphism group
  `Aut(C)`, and equivalence relation on codes.
* `Papers.«arxiv-2610.30561».numAllLCD`, `Papers.«arxiv-2610.30561».numEquivLCD`: the total count
  `L_q[n, k]` and equivalence-class count `N^{(q)}_{n, k}` of LCD `[n, k]` codes.

## Main results

* `Papers.«arxiv-2610.30561».rank_gramMatrix_add_galoisHullDim` and
  `Papers.«arxiv-2610.30561».galoisHullDim_eq_sub_rank_gramMatrix`: Equation (1) (`eq:hullrank`),
  `dim Hull(C) = k - rank(G * Ḡᵀ)`.
* `Papers.«arxiv-2610.30561».isGaloisLCD_iff_isUnit_gramMatrix` and
  `Papers.«arxiv-2610.30561».isGaloisLCD_iff_det_gramMatrix_ne_zero`: Massey's Gram-matrix
  criterion for general involutive `σ`.
* `Papers.«arxiv-2610.30561».galoisDual_punctureAt` and
  `Papers.«arxiv-2610.30561».galoisDual_shortenAt`: duality between puncturing and shortening for
  `σ.galoisDual`.
* `Papers.«arxiv-2610.30561».numEquivLCD_sub`: duality symmetry `N^{(q)}_{n, k} = N^{(q)}_{n, n-k}`.
-/

public section

noncomputable section

open Matrix Module TauCeti

namespace Papers.arxiv_2610_30561

/-! ### 1. Unified Galois/Hermitian hull and LCD predicate -/

section GaloisLCD

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The `σ`-hull `C ⊓ σ.galoisDual C` of a linear code `C`. -/
def galoisHull (σ : F ≃+* F) (C : LinearCode F ι) : LinearCode F ι :=
  C ⊓ σ.galoisDual C

/-- The dimension `dim_F Hull_σ(C)` of the `σ`-hull of a linear code `C`. -/
def galoisHullDim (σ : F ≃+* F) (C : LinearCode F ι) : ℕ :=
  Module.finrank F (galoisHull σ C)

/-- A linear code `C` is `σ`-LCD if `C ⊓ σ.galoisDual C = ⊥` (equivalently `Disjoint`). -/
def IsGaloisLCD (σ : F ≃+* F) (C : LinearCode F ι) : Prop :=
  Disjoint C (σ.galoisDual C)

theorem galoisHull_def (σ : F ≃+* F) (C : LinearCode F ι) :
    galoisHull σ C = C ⊓ σ.galoisDual C := by rfl

theorem galoisHullDim_def (σ : F ≃+* F) (C : LinearCode F ι) :
    galoisHullDim σ C = Module.finrank F (galoisHull σ C) := by rfl

theorem isGaloisLCD_def (σ : F ≃+* F) (C : LinearCode F ι) :
    IsGaloisLCD σ C ↔ Disjoint C (σ.galoisDual C) := Iff.rfl

@[simp]
theorem mem_galoisHull {σ : F ≃+* F} {C : LinearCode F ι} {x : ι → F} :
    x ∈ galoisHull σ C ↔ x ∈ C ∧ x ∈ σ.galoisDual C := Iff.rfl

theorem isGaloisLCD_iff_galoisHull_eq_bot {σ : F ≃+* F} {C : LinearCode F ι} :
    IsGaloisLCD σ C ↔ galoisHull σ C = ⊥ :=
  disjoint_iff

theorem isGaloisLCD_iff_galoisHullDim_eq_zero {σ : F ≃+* F} {C : LinearCode F ι} :
    IsGaloisLCD σ C ↔ galoisHullDim σ C = 0 := by
  rw [isGaloisLCD_iff_galoisHull_eq_bot, galoisHullDim_def, Submodule.finrank_eq_zero]

@[simp]
theorem galoisHull_bot (σ : F ≃+* F) :
    galoisHull σ (⊥ : LinearCode F ι) = ⊥ := by
  simp [galoisHull_def]

@[simp]
theorem galoisHull_top (σ : F ≃+* F) :
    galoisHull σ (⊤ : LinearCode F ι) = ⊥ := by
  simp [galoisHull_def]

@[simp]
theorem isGaloisLCD_bot (σ : F ≃+* F) :
    IsGaloisLCD σ (⊥ : LinearCode F ι) :=
  disjoint_bot_left

@[simp]
theorem isGaloisLCD_top (σ : F ≃+* F) :
    IsGaloisLCD σ (⊤ : LinearCode F ι) := by
  rw [isGaloisLCD_def, RingEquiv.galoisDual_top]
  exact disjoint_bot_right

/-- For `σ = RingEquiv.refl F`, `σ.galoisDual C` agrees with `Submodule.euclideanDual C`. -/
@[simp]
theorem galoisDual_refl_eq_euclideanDual (C : LinearCode F ι) :
    (RingEquiv.refl F).galoisDual C = C.euclideanDual := by
  ext y
  simp [RingEquiv.mem_galoisDual, Submodule.mem_euclideanDual, dotProduct]

/-- For `σ = RingEquiv.refl F`, `galoisHull` agrees with `Submodule.euclideanHull`. -/
@[simp]
theorem galoisHull_refl_eq_euclideanHull (C : LinearCode F ι) :
    galoisHull (RingEquiv.refl F) C = C.euclideanHull := by
  rw [galoisHull_def, Submodule.euclideanHull_def, galoisDual_refl_eq_euclideanDual]

/-- For `σ = RingEquiv.refl F`, `IsGaloisLCD` agrees with `Submodule.IsLCD`. -/
@[simp]
theorem isGaloisLCD_refl_iff_isLCD (C : LinearCode F ι) :
    IsGaloisLCD (RingEquiv.refl F) C ↔ C.IsLCD := by
  rw [isGaloisLCD_def, Submodule.isLCD_def, galoisDual_refl_eq_euclideanDual]

/-- For an involutive automorphism `σ`, `Hull_σ(C^⊥) = Hull_σ(C)`. -/
@[simp]
theorem galoisHull_galoisDual {σ : F ≃+* F} (hσ : Function.Involutive σ) (C : LinearCode F ι) :
    galoisHull σ (σ.galoisDual C) = galoisHull σ C := by
  rw [galoisHull_def, galoisHull_def, RingEquiv.galoisDual_galoisDual σ hσ, inf_comm]

/-- For an involutive automorphism `σ`, `C^⊥` is `σ`-LCD if and only if `C` is `σ`-LCD. -/
@[simp]
theorem isGaloisLCD_galoisDual_iff {σ : F ≃+* F} (hσ : Function.Involutive σ)
    (C : LinearCode F ι) :
    IsGaloisLCD σ (σ.galoisDual C) ↔ IsGaloisLCD σ C := by
  rw [isGaloisLCD_iff_galoisHull_eq_bot, isGaloisLCD_iff_galoisHull_eq_bot,
    galoisHull_galoisDual hσ]

/-- A code is `σ`-LCD if and only if `C` and `σ.galoisDual C` span the ambient space. -/
theorem isGaloisLCD_iff_sup_eq_top {σ : F ≃+* F} {C : LinearCode F ι} :
    IsGaloisLCD σ C ↔ C ⊔ σ.galoisDual C = ⊤ := by
  have hsum :
      Module.finrank F ↥(C ⊔ σ.galoisDual C) + Module.finrank F ↥(C ⊓ σ.galoisDual C) =
        Fintype.card ι :=
    (Submodule.finrank_sup_add_finrank_inf_eq C (σ.galoisDual C)).trans
      (RingEquiv.finrank_add_finrank_galoisDual σ C)
  rw [isGaloisLCD_iff_galoisHull_eq_bot, galoisHull_def]
  constructor
  · intro hinf
    rw [hinf, finrank_bot, add_zero] at hsum
    exact Submodule.eq_top_of_finrank_eq (hsum.trans (Module.finrank_fintype_fun_eq_card F).symm)
  · intro hsup
    rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card] at hsum
    exact Submodule.finrank_eq_zero.mp (by omega)

/-- A code is `σ`-LCD if and only if `C` and `σ.galoisDual C` are lattice complements. -/
theorem isGaloisLCD_iff_isCompl {σ : F ≃+* F} {C : LinearCode F ι} :
    IsGaloisLCD σ C ↔ IsCompl C (σ.galoisDual C) := by
  rw [isCompl_iff, codisjoint_iff, ← isGaloisLCD_def, ← isGaloisLCD_iff_sup_eq_top, and_self]

/-- The `σ`-dual of a direct sum is the direct sum of the `σ`-duals. -/
@[simp]
theorem galoisDual_directSum {κ : Type*} [Fintype κ] (σ : F ≃+* F)
    (C : LinearCode F ι) (D : LinearCode F κ) :
    σ.galoisDual (C.directSum D) = (σ.galoisDual C).directSum (σ.galoisDual D) := by
  ext y
  rw [RingEquiv.mem_galoisDual, Submodule.mem_directSum_iff,
    RingEquiv.mem_galoisDual, RingEquiv.mem_galoisDual]
  constructor
  · intro hy
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h := hy (Sum.elim x 0) (Submodule.sumElim_zero_right_mem_directSum D hx)
      simpa [Fintype.sum_sum_type] using h
    · have h := hy (Sum.elim 0 x) (Submodule.sumElim_zero_left_mem_directSum C hx)
      simpa [Fintype.sum_sum_type] using h
  · rintro ⟨hC, hD⟩ x hx
    obtain ⟨hxC, hxD⟩ := Submodule.mem_directSum_iff.mp hx
    rw [Fintype.sum_sum_type, hC _ hxC, hD _ hxD, add_zero]

/-- A direct sum is `σ`-LCD if and only if both summands are `σ`-LCD. -/
@[simp]
theorem isGaloisLCD_directSum_iff {κ : Type*} [Fintype κ] (σ : F ≃+* F)
    (C : LinearCode F ι) (D : LinearCode F κ) :
    IsGaloisLCD σ (C.directSum D) ↔ IsGaloisLCD σ C ∧ IsGaloisLCD σ D := by
  simp only [isGaloisLCD_iff_galoisHull_eq_bot, galoisHull_def, galoisDual_directSum]
  have hinf :
      (C.directSum D) ⊓ ((σ.galoisDual C).directSum (σ.galoisDual D)) =
        (C ⊓ σ.galoisDual C).directSum (D ⊓ σ.galoisDual D) := by
    ext x
    simp [Submodule.mem_directSum_iff]
    tauto
  rw [hinf]
  have hbot : (⊥ : LinearCode F (ι ⊕ κ)) = (⊥ : LinearCode F ι).directSum (⊥ : LinearCode F κ) := by
    ext x
    simp [Submodule.mem_directSum_iff, funext_iff, Sum.forall]
  rw [hbot, Submodule.directSum_inj]

end GaloisLCD

/-! ### 2. Gram matrix, Equation (1), and Massey's criterion for involutive `σ` -/

section GramMatrix

variable {F ι κ : Type*} [Field F] [Fintype ι]

/-- The conjugate Gram matrix `G * (G.map σ)ᵀ` of a generator matrix `G`. -/
def gramMatrix (σ : F ≃+* F) (G : Matrix κ ι F) : Matrix κ κ F :=
  G * (G.map σ)ᵀ

theorem gramMatrix_def (σ : F ≃+* F) (G : Matrix κ ι F) :
    gramMatrix σ G = G * (G.map σ)ᵀ := by rfl

@[simp]
theorem gramMatrix_apply (σ : F ≃+* F) (G : Matrix κ ι F) (r s : κ) :
    gramMatrix σ G r s = ∑ i, G r i * σ (G s i) := by
  simp [gramMatrix_def, Matrix.mul_apply]

variable [Fintype κ]

/-- For an involutive automorphism `σ`, `a ᵥ* G ∈ σ.galoisDual G.generatedBy` if and only if
`a ᵥ* gramMatrix σ G = 0`. -/
theorem vecMul_mem_galoisDual_generatedBy_iff {σ : F ≃+* F} (hσ : Function.Involutive σ)
    (G : Matrix κ ι F) (a : κ → F) :
    a ᵥ* G ∈ σ.galoisDual G.generatedBy ↔ a ᵥ* gramMatrix σ G = 0 := by
  have hmem : a ᵥ* G ∈ σ.galoisDual G.generatedBy ↔
      ∀ s : κ, ∑ i, (a ᵥ* G) i * σ (G s i) = 0 := by
    rw [RingEquiv.mem_galoisDual]
    constructor
    · intro h s
      have hs : ∑ i, G s i * σ ((a ᵥ* G) i) = 0 := h (G.row s) (Matrix.row_mem_generatedBy G s)
      have hswap : ∑ i, (a ᵥ* G) i * σ (G s i) = σ (∑ i, G s i * σ ((a ᵥ* G) i)) := by
        simp [map_sum, map_mul, hσ _, mul_comm]
      rw [hswap, hs, map_zero]
    · intro h x hx
      obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
      have hswap : σ (∑ i, (b ᵥ* G) i * σ ((a ᵥ* G) i)) =
          ∑ i, (a ᵥ* G) i * σ ((b ᵥ* G) i) := by
        simp [map_sum, map_mul, hσ _, mul_comm]
      rw [← σ.map_eq_zero_iff, hswap]
      have hlin : ∑ i, (a ᵥ* G) i * σ ((b ᵥ* G) i) =
          ∑ s, σ (b s) * ∑ i, (a ᵥ* G) i * σ (G s i) := by
        simp only [vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      rw [hlin]
      exact Finset.sum_eq_zero fun s _ ↦ by rw [h s, mul_zero]
  rw [hmem, funext_iff]
  refine forall_congr' fun s ↦ ?_
  simp only [Pi.zero_apply, vecMul, dotProduct, gramMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.congr_left (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- **Equation (1) (`eq:hullrank`)**: for a full-row-rank generator matrix `G` of `C` and an
involutive automorphism `σ`, `rank(G * Ḡᵀ) + dim Hull_σ(C) = finrank C`. -/
theorem rank_gramMatrix_add_galoisHullDim {σ : F ≃+* F} (hσ : Function.Involutive σ)
    {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    (gramMatrix σ G).rank + galoisHullDim σ C = Module.finrank F C := by
  have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
  have hinj : Function.Injective G.vecMulLinear := Matrix.vecMul_injective_iff.mpr hli
  have hmap : (LinearMap.ker (gramMatrix σ G).vecMulLinear).map G.vecMulLinear =
      galoisHull σ C := by
    ext x
    rw [Submodule.mem_map, mem_galoisHull, ← hgen, Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at ha
      exact ⟨⟨a, rfl⟩, (vecMul_mem_galoisDual_generatedBy_iff hσ G a).mpr ha⟩
    · rintro ⟨⟨a, rfl⟩, hdual⟩
      exact ⟨a, (vecMul_mem_galoisDual_generatedBy_iff hσ G a).mp hdual, rfl⟩
  have hker : galoisHullDim σ C =
      Module.finrank F (LinearMap.ker (gramMatrix σ G).vecMulLinear) := by
    rw [galoisHullDim_def, ← hmap, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (hinj.comp Subtype.val_injective)
  have hrn : Module.finrank F (LinearMap.range (gramMatrix σ G).vecMulLinear) +
      Module.finrank F (LinearMap.ker (gramMatrix σ G).vecMulLinear) = Fintype.card κ := by
    simpa [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker (gramMatrix σ G).vecMulLinear
  have hrank : Module.finrank F (LinearMap.range (gramMatrix σ G).vecMulLinear) =
      (gramMatrix σ G).rank := by
    rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_def]
  have hdimC : Module.finrank F C = Fintype.card κ := by
    rw [← hgen, Matrix.generatedBy_def]
    simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_range_of_inj hinj
  omega

/-- Subtraction form of **Equation (1) (`eq:hullrank`)**: `dim Hull_σ(C) = k - rank(G * Ḡᵀ)`. -/
theorem galoisHullDim_eq_sub_rank_gramMatrix {σ : F ≃+* F} (hσ : Function.Involutive σ)
    {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    galoisHullDim σ C = Module.finrank F C - (gramMatrix σ G).rank := by
  have h := rank_gramMatrix_add_galoisHullDim hσ hG hli
  omega

/-- **Massey's criterion (unit form)** for any involutive automorphism `σ`: `C` is `σ`-LCD if and
only if `G * Ḡᵀ` is a unit. -/
theorem isGaloisLCD_iff_isUnit_gramMatrix [DecidableEq κ] {σ : F ≃+* F}
    (hσ : Function.Involutive σ) {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    IsGaloisLCD σ C ↔ IsUnit (gramMatrix σ G) := by
  rw [isGaloisLCD_iff_galoisHullDim_eq_zero]
  have hsum := rank_gramMatrix_add_galoisHullDim hσ hG hli
  have hinj : Function.Injective G.vecMulLinear := Matrix.vecMul_injective_iff.mpr hli
  have hdimC : Module.finrank F C = Fintype.card κ := by
    rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.generatedBy_def]
    simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_range_of_inj hinj
  rw [hdimC] at hsum
  have hunit : IsUnit (gramMatrix σ G) ↔ (gramMatrix σ G).rank = Fintype.card κ := by
    rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, LinearMap.ker_eq_bot.symm]
    have hrn := LinearMap.finrank_range_add_finrank_ker (gramMatrix σ G).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hrn
    have hrank : Module.finrank F (LinearMap.range (gramMatrix σ G).mulVecLin) =
        (gramMatrix σ G).rank := rfl
    rw [hrank] at hrn
    rw [← Submodule.finrank_eq_zero]
    omega
  rw [hunit]
  omega

/-- **Massey's criterion (determinant form)** for any involutive automorphism `σ`: `C` is `σ`-LCD
if and only if `det (G * Ḡᵀ) ≠ 0`. -/
theorem isGaloisLCD_iff_det_gramMatrix_ne_zero [DecidableEq κ] {σ : F ≃+* F}
    (hσ : Function.Involutive σ) {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    IsGaloisLCD σ C ↔ (gramMatrix σ G).det ≠ 0 := by
  rw [isGaloisLCD_iff_isUnit_gramMatrix hσ hG hli, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Combined Massey criterion without assuming row linear independence beforehand:
`det (G * Ḡᵀ) ≠ 0` if and only if the rows of `G` are linearly independent and `G.generatedBy`
is `σ`-LCD. -/
theorem det_gramMatrix_ne_zero_iff_linearIndependent_and_isGaloisLCD [DecidableEq κ]
    {σ : F ≃+* F} (hσ : Function.Involutive σ) (G : Matrix κ ι F) :
    (gramMatrix σ G).det ≠ 0 ↔ LinearIndependent F G.row ∧ IsGaloisLCD σ G.generatedBy := by
  have hgen : G.generatedBy.IsGeneratorMatrix G :=
    (LinearCode.isGeneratorMatrix_def G.generatedBy G).mpr rfl
  constructor
  · intro hdet
    have hli : LinearIndependent F G.row := by
      rw [← Matrix.vecMul_injective_iff, ← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero]
      intro a ha
      have hga : a ᵥ* gramMatrix σ G = 0 := by
        rw [gramMatrix_def, ← Matrix.vecMul_vecMul, Matrix.vecMulLinear_apply] at *
        rw [ha, Matrix.zero_vecMul]
      have hvinj : Function.Injective (gramMatrix σ G).vecMul := by
        rw [← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero]
        intro v hv
        have := congrArg (fun w ↦ w ᵥ* (gramMatrix σ G)⁻¹) hv
        rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.vecMul_one,
          Matrix.zero_vecMul] at this
        exact this
      exact hvinj (hga.trans (Matrix.zero_vecMul _).symm)
    exact ⟨hli, (isGaloisLCD_iff_det_gramMatrix_ne_zero hσ hgen hli).mpr hdet⟩
  · rintro ⟨hli, hLCD⟩
    exact (isGaloisLCD_iff_det_gramMatrix_ne_zero hσ hgen hli).mp hLCD

end GramMatrix

/-! ### 3. Puncturing and shortening duality for `σ.galoisDual` -/

section PunctureDuality

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The `σ`-dual of a punctured code is the shortened `σ`-dual on the retained coordinates. -/
@[simp]
theorem galoisDual_puncture (σ : F ≃+* F) (s : Set ι) [Fintype s] (C : LinearCode F ι) :
    σ.galoisDual (puncture C s) = shorten (σ.galoisDual C) s := by
  classical
  ext y
  rw [mem_shorten_iff_extend_mem, RingEquiv.mem_galoisDual, RingEquiv.mem_galoisDual]
  constructor
  · intro h x hx
    have hsum : ∑ i : ι, x i * σ (Subtype.val.extend y 0 i) =
        ∑ j : s, x j * σ (y j) := by
      rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset s).image Subtype.val))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.val_injective h)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Subtype.val_injective.extend_apply]
      · intro i _ hi
        have his : i ∉ s := fun h' ↦ hi (Finset.mem_image.mpr ⟨⟨i, h'⟩, Finset.mem_univ _, rfl⟩)
        rw [Function.extend_val_apply' his, Pi.zero_apply, map_zero, mul_zero]
    rw [hsum]
    exact h (fun j : s ↦ x j) (mem_puncture.mpr ⟨x, hx, fun _ ↦ rfl⟩)
  · intro h z hz
    obtain ⟨x, hx, hxz⟩ := mem_puncture.mp hz
    have hsum : ∑ i : ι, x i * σ (Subtype.val.extend y 0 i) = ∑ j : s, z j * σ (y j) := by
      rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset s).image Subtype.val))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.val_injective h)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Subtype.val_injective.extend_apply, hxz j]
      · intro i _ hi
        have his : i ∉ s := fun h' ↦ hi (Finset.mem_image.mpr ⟨⟨i, h'⟩, Finset.mem_univ _, rfl⟩)
        rw [Function.extend_val_apply' his, Pi.zero_apply, map_zero, mul_zero]
    rw [← hsum]
    exact h x hx

/-- For an involutive automorphism `σ`, the `σ`-dual of a shortened code is the punctured
`σ`-dual on the retained coordinates. -/
@[simp]
theorem galoisDual_shorten {σ : F ≃+* F} (hσ : Function.Involutive σ) (s : Set ι) [Fintype s]
    (C : LinearCode F ι) :
    σ.galoisDual (shorten C s) = puncture (σ.galoisDual C) s := by
  rw [← RingEquiv.galoisDual_galoisDual σ hσ (puncture (σ.galoisDual C) s),
    galoisDual_puncture, RingEquiv.galoisDual_galoisDual σ hσ]

/-- The `σ`-dual of `C` punctured at `i` is `σ.galoisDual C` shortened at `i`. -/
@[simp]
theorem galoisDual_punctureAt [DecidableEq ι] (σ : F ≃+* F) (C : LinearCode F ι) (i : ι) :
    σ.galoisDual (punctureAt C i) = shortenAt (σ.galoisDual C) i := by
  rw [punctureAt_def, shortenAt_def, galoisDual_puncture]

/-- For an involutive automorphism `σ`, the `σ`-dual of `C` shortened at `i` is
`σ.galoisDual C` punctured at `i`. -/
@[simp]
theorem galoisDual_shortenAt [DecidableEq ι] {σ : F ≃+* F} (hσ : Function.Involutive σ)
    (C : LinearCode F ι) (i : ι) :
    σ.galoisDual (shortenAt C i) = punctureAt (σ.galoisDual C) i := by
  rw [shortenAt_def, punctureAt_def, galoisDual_shorten hσ]

end PunctureDuality

/-! ### 4. Unitary monomial condition, equivalence group `𝒢_n`, and duality symmetry -/

section SymmetryGroup

variable {F ι κ : Type*} [Field F]

/-- Every unit `a ∈ Fˣ` satisfies `a * σ(a) = 1`. Over finite fields, this holds precisely for
`𝔽_2` and `𝔽_3` with `σ = id` (Euclidean) and for `𝔽_4` with `σ = x ↦ x^2` (Hermitian). -/
def IsUnitaryMonomial (σ : F ≃+* F) : Prop :=
  ∀ a : Fˣ, (a : F) * σ (a : F) = 1

theorem isUnitaryMonomial_def (σ : F ≃+* F) :
    IsUnitaryMonomial σ ↔ ∀ a : Fˣ, (a : F) * σ (a : F) = 1 := Iff.rfl

/-- Binary Euclidean (`𝔽_2`, `σ = id`) satisfies `IsUnitaryMonomial`. -/
theorem isUnitaryMonomial_zmod_two :
    IsUnitaryMonomial (RingEquiv.refl (ZMod 2)) := by
  intro a
  fin_cases a; decide

/-- Ternary Euclidean (`𝔽_3`, `σ = id`) satisfies `IsUnitaryMonomial`. -/
theorem isUnitaryMonomial_zmod_three :
    IsUnitaryMonomial (RingEquiv.refl (ZMod 3)) := by
  intro a
  have h : ∀ x : ZMod 3, x ≠ 0 → x * x = 1 := by decide
  exact h a a.ne_zero

/-- Quaternary Hermitian (`|F| = 4`, `σ = frobeniusEquiv F 2`) satisfies `IsUnitaryMonomial`. -/
theorem isUnitaryMonomial_quaternary [Finite F] [CharP F 2] (hF : Nat.card F = 4) :
    IsUnitaryMonomial (frobeniusEquiv F 2) := by
  let _ := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by simpa only [Nat.card_eq_fintype_card] using hF
  intro a
  change (a : F) * (a : F) ^ 2 = 1
  have hpow : (a : F) ^ 3 = 1 := by
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one (a : F) a.ne_zero
  simpa [pow_succ, mul_comm] using hpow

/-- Conversely, for Euclidean inner product on a finite field `F`, `IsUnitaryMonomial id` holds if
and only if `|F| = 2 ∨ |F| = 3`. -/
theorem isUnitaryMonomial_refl_iff_card [Fintype F] :
    IsUnitaryMonomial (RingEquiv.refl F) ↔ Fintype.card F = 2 ∨ Fintype.card F = 3 := by
  classical
  constructor
  · intro h
    have hle : Fintype.card Fˣ ≤ 2 := by
      have hroot : ∀ x : Fˣ, x = 1 ∨ x = -1 := fun x ↦ by
        have hx : (x : F) ^ 2 = 1 := by simpa [sq] using h x
        rcases sq_eq_one_iff.mp hx with h1 | h1
        · exact Or.inl (Units.ext h1)
        · exact Or.inr (Units.ext h1)
      have hsub2 : (Finset.univ : Finset Fˣ) ⊆ ({1, -1} : Finset Fˣ) := by
        intro x _
        rcases hroot x with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub2).trans Finset.card_le_two
    have hcard : Fintype.card Fˣ + 1 = Fintype.card F := by
      rw [Fintype.card_units]
      have := Fintype.one_lt_card (α := F)
      omega
    have hgt : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  · rintro (h2 | h3) a
    · have hu : Fintype.card Fˣ = 1 := by rw [Fintype.card_units, h2]
      have : Subsingleton Fˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      simp [Subsingleton.elim a 1]
    · have hu : Fintype.card Fˣ = 2 := by rw [Fintype.card_units, h3]
      have hpow : a ^ 2 = 1 := by simpa [hu] using pow_card_eq_one (x := a)
      simpa [sq] using congrArg Units.val hpow

/-- For Hermitian inner product on a finite field `F` of cardinality `p^2` (`p` prime),
`IsUnitaryMonomial (frobeniusEquiv F p)` holds if and only if `p = 2`. -/
theorem isUnitaryMonomial_frobenius_iff_eq_two [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hF : Fintype.card F = p ^ 2) :
    IsUnitaryMonomial (frobeniusEquiv F p) ↔ p = 2 := by
  classical
  constructor
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = p ^ 2 - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hF]
    have hgp : g ^ (p + 1) = 1 := by
      apply Units.ext
      have hg' : (g : F) * (g : F) ^ p = 1 := h g
      simpa [pow_succ, mul_comm] using hg'
    have hdvd : p ^ 2 - 1 ∣ p + 1 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hgp
    have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    have hle : p ^ 2 - 1 ≤ p + 1 := Nat.le_of_dvd (by omega) hdvd
    have hle' : p ^ 2 ≤ p + 2 := by omega
    nlinarith
  · rintro rfl
    exact isUnitaryMonomial_quaternary (by simpa [Nat.card_eq_fintype_card] using hF)

/-- The symmetry group `𝒢_n` of Section 2.1: the monomial group when `IsUnitaryMonomial σ` holds
(i.e. `𝔽_2`, `𝔽_3` Euclidean and `𝔽_4` Hermitian), and the permutation group otherwise. -/
def codeEquivGroup (σ : F ≃+* F) (ι : Type*) : Subgroup ((ι → F) ≃ₗ[F] (ι → F)) :=
  let _ := Classical.dec (IsUnitaryMonomial σ)
  if IsUnitaryMonomial σ then monomialGroup F ι else permutationGroup F ι

theorem codeEquivGroup_of_isUnitaryMonomial {σ : F ≃+* F} (h : IsUnitaryMonomial σ) (ι : Type*) :
    codeEquivGroup σ ι = monomialGroup F ι := by
  simp [codeEquivGroup, h]

theorem codeEquivGroup_of_not_isUnitaryMonomial {σ : F ≃+* F} (h : ¬ IsUnitaryMonomial σ)
    (ι : Type*) :
    codeEquivGroup σ ι = permutationGroup F ι := by
  simp [codeEquivGroup, h]

theorem permutationGroup_le_codeEquivGroup (σ : F ≃+* F) (ι : Type*) :
    permutationGroup F ι ≤ codeEquivGroup σ ι := by
  by_cases h : IsUnitaryMonomial σ
  · rw [codeEquivGroup_of_isUnitaryMonomial h]
    exact permutationGroup_le_monomialGroup
  · rw [codeEquivGroup_of_not_isUnitaryMonomial h]

theorem codeEquivGroup_le_monomialGroup (σ : F ≃+* F) (ι : Type*) :
    codeEquivGroup σ ι ≤ monomialGroup F ι := by
  by_cases h : IsUnitaryMonomial σ
  · rw [codeEquivGroup_of_isUnitaryMonomial h]
  · rw [codeEquivGroup_of_not_isUnitaryMonomial h]
    exact permutationGroup_le_monomialGroup

/-- Every element of `codeEquivGroup σ ι` preserves the `σ`-sesquilinear inner product. -/
theorem sesquilinearForm_apply_of_mem_codeEquivGroup [Fintype ι] {σ : F ≃+* F}
    {g : (ι → F) ≃ₗ[F] (ι → F)} (hg : g ∈ codeEquivGroup σ ι) (x y : ι → F) :
    (σ : F →+* F).sesquilinearForm (g x) (g y) = (σ : F →+* F).sesquilinearForm x y := by
  by_cases hU : IsUnitaryMonomial σ
  · rw [codeEquivGroup_of_isUnitaryMonomial hU, mem_monomialGroup] at hg
    obtain ⟨u, e, rfl⟩ := hg
    simp only [RingHom.sesquilinearForm_apply, monomialEquiv_apply, map_mul]
    refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
    calc
      (u (e.symm j) : F) * x (e.symm j) * (σ (u (e.symm j) : F) * σ (y (e.symm j)))
          = ((u (e.symm j) : F) * σ (u (e.symm j) : F)) * (x (e.symm j) * σ (y (e.symm j))) := by
        ring
      _ = x (e.symm j) * σ (y (e.symm j)) := by rw [hU (u (e.symm j)), one_mul]
  · rw [codeEquivGroup_of_not_isUnitaryMonomial hU, mem_permutationGroup] at hg
    obtain ⟨e, rfl⟩ := hg
    simp only [RingHom.sesquilinearForm_apply, LinearEquiv.funCongrLeft_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Every element `g ∈ codeEquivGroup σ ι` commutes with taking `σ.galoisDual`. -/
theorem galoisDual_map_of_mem_codeEquivGroup [Fintype ι] {σ : F ≃+* F}
    {g : (ι → F) ≃ₗ[F] (ι → F)} (hg : g ∈ codeEquivGroup σ ι) (C : LinearCode F ι) :
    σ.galoisDual (C.map (g : (ι → F) →ₗ[F] (ι → F))) =
      (σ.galoisDual C).map (g : (ι → F) →ₗ[F] (ι → F)) := by
  ext y
  obtain ⟨z, rfl⟩ := g.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    RingEquiv.mem_galoisDual, RingEquiv.mem_galoisDual]
  constructor
  · intro h x hx
    have h1 : ∑ i, g x i * σ (g z i) = 0 := h (g x) (Submodule.mem_map_of_mem hx)
    have h2 := sesquilinearForm_apply_of_mem_codeEquivGroup hg x z
    simp only [RingHom.sesquilinearForm_apply] at h2
    exact h2.symm.trans h1
  · rintro h _ ⟨x, hx, rfl⟩
    have h1 : ∑ i, x i * σ (z i) = 0 := h x hx
    have h2 := sesquilinearForm_apply_of_mem_codeEquivGroup hg x z
    simp only [RingHom.sesquilinearForm_apply] at h2
    exact h2.trans h1

/-- Every element `g ∈ codeEquivGroup σ ι` commutes with taking `galoisHull σ`. -/
theorem galoisHull_map_of_mem_codeEquivGroup [Fintype ι] {σ : F ≃+* F}
    {g : (ι → F) ≃ₗ[F] (ι → F)} (hg : g ∈ codeEquivGroup σ ι) (C : LinearCode F ι) :
    galoisHull σ (C.map (g : (ι → F) →ₗ[F] (ι → F))) =
      (galoisHull σ C).map (g : (ι → F) →ₗ[F] (ι → F)) := by
  rw [galoisHull_def, galoisHull_def, galoisDual_map_of_mem_codeEquivGroup hg,
    Submodule.map_inf _ g.injective]

/-- Every element `g ∈ codeEquivGroup σ ι` preserves the `σ`-LCD property. -/
theorem isGaloisLCD_map_iff_of_mem_codeEquivGroup [Fintype ι] {σ : F ≃+* F}
    {g : (ι → F) ≃ₗ[F] (ι → F)} (hg : g ∈ codeEquivGroup σ ι) (C : LinearCode F ι) :
    IsGaloisLCD σ (C.map (g : (ι → F) →ₗ[F] (ι → F))) ↔ IsGaloisLCD σ C := by
  rw [isGaloisLCD_iff_galoisHull_eq_bot, isGaloisLCD_iff_galoisHull_eq_bot,
    galoisHull_map_of_mem_codeEquivGroup hg, Submodule.map_eq_bot_iff]

/-- The automorphism group `Aut(C)` of a code `C` inside `codeEquivGroup σ ι`. -/
def codeAut (σ : F ≃+* F) (C : LinearCode F ι) : Subgroup ((ι → F) ≃ₗ[F] (ι → F)) where
  carrier := {g | g ∈ codeEquivGroup σ ι ∧ C.map (g : (ι → F) →ₗ[F] (ι → F)) = C}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨mul_mem hf hg, ?_⟩
    rw [LinearEquiv.mul_eq_trans, LinearEquiv.coe_trans, Submodule.map_comp, hg', hf']
  inv_mem' := by
    rintro f ⟨hf, hf'⟩
    have hinv : (f : (ι → F) ≃ₗ[F] (ι → F))⁻¹ = f.symm := rfl
    exact ⟨inv_mem hf, by rw [hinv]; exact (Submodule.map_symm_eq_iff _).2 hf'⟩

@[simp]
theorem mem_codeAut {σ : F ≃+* F} {C : LinearCode F ι} {g : (ι → F) ≃ₗ[F] (ι → F)} :
    g ∈ codeAut σ C ↔ g ∈ codeEquivGroup σ ι ∧ C.map (g : (ι → F) →ₗ[F] (ι → F)) = C :=
  Iff.rfl

theorem codeAut_of_isUnitaryMonomial {σ : F ≃+* F} (h : IsUnitaryMonomial σ)
    (C : LinearCode F ι) :
    codeAut σ C = monomialAut C := by
  ext g
  rw [mem_codeAut, mem_monomialAut, codeEquivGroup_of_isUnitaryMonomial h]

theorem codeAut_of_not_isUnitaryMonomial {σ : F ≃+* F} (h : ¬ IsUnitaryMonomial σ)
    (C : LinearCode F ι) :
    codeAut σ C = permutationAut C := by
  ext g
  rw [mem_codeAut, mem_permutationAut, codeEquivGroup_of_not_isUnitaryMonomial h]

/-- Two linear codes on `ι` are equivalent under `𝒢_n = codeEquivGroup σ ι`. -/
def AreCodeEquivalent (σ : F ≃+* F) (C D : LinearCode F ι) : Prop :=
  ∃ g ∈ codeEquivGroup σ ι, C.map (g : (ι → F) →ₗ[F] (ι → F)) = D

theorem areCodeEquivalent_def (σ : F ≃+* F) (C D : LinearCode F ι) :
    AreCodeEquivalent σ C D ↔
      ∃ g ∈ codeEquivGroup σ ι, C.map (g : (ι → F) →ₗ[F] (ι → F)) = D :=
  Iff.rfl

theorem areCodeEquivalent_of_isUnitaryMonomial {σ : F ≃+* F} (h : IsUnitaryMonomial σ)
    (C D : LinearCode F ι) :
    AreCodeEquivalent σ C D ↔ IsMonomialEquivalent C D := by
  simp only [AreCodeEquivalent, codeEquivGroup_of_isUnitaryMonomial h, mem_monomialGroup,
    isMonomialEquivalent_iff]
  constructor
  · rintro ⟨_, ⟨u, e, rfl⟩, hmap⟩
    exact ⟨u, e, hmap⟩
  · rintro ⟨u, e, hmap⟩
    exact ⟨monomialEquiv u e, ⟨u, e, rfl⟩, hmap⟩

theorem areCodeEquivalent_of_not_isUnitaryMonomial {σ : F ≃+* F} (h : ¬ IsUnitaryMonomial σ)
    (C D : LinearCode F ι) :
    AreCodeEquivalent σ C D ↔ IsPermutationEquivalent C D := by
  simp only [AreCodeEquivalent, codeEquivGroup_of_not_isUnitaryMonomial h, mem_permutationGroup,
    isPermutationEquivalent_iff]
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, hmap⟩
    exact ⟨e, hmap⟩
  · rintro ⟨e, hmap⟩
    exact ⟨LinearEquiv.funCongrLeft F F e.symm, ⟨e, rfl⟩, hmap⟩

theorem AreCodeEquivalent.refl (σ : F ≃+* F) (C : LinearCode F ι) :
    AreCodeEquivalent σ C C :=
  ⟨1, one_mem _, by simp⟩

theorem AreCodeEquivalent.symm {σ : F ≃+* F} {C D : LinearCode F ι}
    (h : AreCodeEquivalent σ C D) : AreCodeEquivalent σ D C := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g⁻¹, inv_mem hg, ?_⟩
  have hinv : (g⁻¹ : (ι → F) ≃ₗ[F] (ι → F)) = g.symm := rfl
  rw [hinv]
  exact (Submodule.map_symm_eq_iff _).mpr rfl

theorem AreCodeEquivalent.trans {σ : F ≃+* F} {C D E : LinearCode F ι}
    (h1 : AreCodeEquivalent σ C D) (h2 : AreCodeEquivalent σ D E) :
    AreCodeEquivalent σ C E := by
  obtain ⟨g₁, hg₁, rfl⟩ := h1
  obtain ⟨g₂, hg₂, rfl⟩ := h2
  refine ⟨g₂ * g₁, mul_mem hg₂ hg₁, ?_⟩
  rw [LinearEquiv.mul_eq_trans, LinearEquiv.coe_trans, Submodule.map_comp]

theorem AreCodeEquivalent.finrank_eq {σ : F ≃+* F} {C D : LinearCode F ι}
    (h : AreCodeEquivalent σ C D) :
    Module.finrank F C = Module.finrank F D := by
  obtain ⟨g, _, rfl⟩ := h
  exact (LinearEquiv.finrank_map_eq g C).symm

theorem AreCodeEquivalent.isGaloisLCD_iff [Fintype ι] {σ : F ≃+* F} {C D : LinearCode F ι}
    (h : AreCodeEquivalent σ C D) :
    IsGaloisLCD σ C ↔ IsGaloisLCD σ D := by
  obtain ⟨g, hg, rfl⟩ := h
  exact (isGaloisLCD_map_iff_of_mem_codeEquivGroup hg C).symm

theorem AreCodeEquivalent.galoisDual [Fintype ι] {σ : F ≃+* F} {C D : LinearCode F ι}
    (h : AreCodeEquivalent σ C D) :
    AreCodeEquivalent σ (σ.galoisDual C) (σ.galoisDual D) := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, hg, (galoisDual_map_of_mem_codeEquivGroup hg C).symm⟩

/-- `AreCodeEquivalent σ` as a `Setoid` on `LinearCode F ι`. -/
def codeEquivSetoid (σ : F ≃+* F) (ι : Type*) : Setoid (LinearCode F ι) where
  r := AreCodeEquivalent σ
  iseqv := ⟨AreCodeEquivalent.refl σ, AreCodeEquivalent.symm, AreCodeEquivalent.trans⟩

/-- The subtype of `σ`-LCD `[n, k]` codes of length `n` and dimension `k`. -/
abbrev LCDCode (σ : F ≃+* F) (n k : ℕ) : Type _ :=
  {C : LinearCode F (Fin n) // IsGaloisLCD σ C ∧ Module.finrank F C = k}

/-- `AreCodeEquivalent σ` restricted to `LCDCode σ n k`. -/
def lcdCodeSetoid (σ : F ≃+* F) (n k : ℕ) : Setoid (LCDCode σ n k) where
  r C D := AreCodeEquivalent σ C.1 D.1
  iseqv :=
    ⟨fun C ↦ AreCodeEquivalent.refl σ C.1,
     fun h ↦ AreCodeEquivalent.symm h,
     fun h1 h2 ↦ AreCodeEquivalent.trans h1 h2⟩

/-- The total number `L_q[n, k]` of all `σ`-LCD `[n, k]` codes over `F`. -/
def numAllLCD (σ : F ≃+* F) (n k : ℕ) : ℕ :=
  Nat.card (LCDCode σ n k)

/-- The number `N^{(q)}_{n, k}` of equivalence classes of `σ`-LCD `[n, k]` codes over `F`. -/
def numEquivLCD (σ : F ≃+* F) (n k : ℕ) : ℕ :=
  Nat.card (Quotient (lcdCodeSetoid σ n k))

/-- Duality induces a bijection between equivalence classes of `σ`-LCD `[n, k]` codes and
`σ`-LCD `[n, n - k]` codes, so `N^{(q)}_{n, k} = N^{(q)}_{n, n - k}` (Section 2.1). -/
theorem numEquivLCD_sub {σ : F ≃+* F} (hσ : Function.Involutive σ) {n k : ℕ} (hk : k ≤ n) :
    numEquivLCD σ n k = numEquivLCD σ n (n - k) := by
  have hdim : ∀ C : LinearCode F (Fin n), Module.finrank F C = k →
      Module.finrank F (σ.galoisDual C) = n - k := fun C hC ↦ by
    have hsum := RingEquiv.finrank_add_finrank_galoisDual σ C
    rw [Fintype.card_fin, hC] at hsum
    omega
  have hdim' : ∀ C : LinearCode F (Fin n), Module.finrank F C = n - k →
      Module.finrank F (σ.galoisDual C) = k := fun C hC ↦ by
    have hsum := RingEquiv.finrank_add_finrank_galoisDual σ C
    rw [Fintype.card_fin, hC] at hsum
    omega
  let toFun : Quotient (lcdCodeSetoid σ n k) → Quotient (lcdCodeSetoid σ n (n - k)) :=
    Quotient.lift
      (fun C ↦ Quotient.mk (lcdCodeSetoid σ n (n - k))
        ⟨σ.galoisDual C.1, (isGaloisLCD_galoisDual_iff hσ C.1).mpr C.2.1, hdim C.1 C.2.2⟩)
      (fun _ _ h ↦ Quotient.sound (AreCodeEquivalent.galoisDual h))
  let invFun : Quotient (lcdCodeSetoid σ n (n - k)) → Quotient (lcdCodeSetoid σ n k) :=
    Quotient.lift
      (fun C ↦ Quotient.mk (lcdCodeSetoid σ n k)
        ⟨σ.galoisDual C.1, (isGaloisLCD_galoisDual_iff hσ C.1).mpr C.2.1, hdim' C.1 C.2.2⟩)
      (fun _ _ h ↦ Quotient.sound (AreCodeEquivalent.galoisDual h))
  refine Nat.card_congr ⟨toFun, invFun, ?_, ?_⟩
  · intro q
    refine Quotient.inductionOn q fun C ↦ ?_
    apply Quotient.sound
    change AreCodeEquivalent σ (σ.galoisDual (σ.galoisDual C.1)) C.1
    rw [RingEquiv.galoisDual_galoisDual σ hσ]
    exact AreCodeEquivalent.refl σ C.1
  · intro q
    refine Quotient.inductionOn q fun C ↦ ?_
    apply Quotient.sound
    change AreCodeEquivalent σ (σ.galoisDual (σ.galoisDual C.1)) C.1
    rw [RingEquiv.galoisDual_galoisDual σ hσ]
    exact AreCodeEquivalent.refl σ C.1

/-- Duality also preserves the total number of `σ`-LCD codes: `L_q[n, k] = L_q[n, n - k]`. -/
theorem numAllLCD_sub {σ : F ≃+* F} (hσ : Function.Involutive σ) {n k : ℕ} (hk : k ≤ n) :
    numAllLCD σ n k = numAllLCD σ n (n - k) := by
  have hdim : ∀ C : LinearCode F (Fin n), Module.finrank F C = k →
      Module.finrank F (σ.galoisDual C) = n - k := fun C hC ↦ by
    have hsum := RingEquiv.finrank_add_finrank_galoisDual σ C
    rw [Fintype.card_fin, hC] at hsum
    omega
  have hdim' : ∀ C : LinearCode F (Fin n), Module.finrank F C = n - k →
      Module.finrank F (σ.galoisDual C) = k := fun C hC ↦ by
    have hsum := RingEquiv.finrank_add_finrank_galoisDual σ C
    rw [Fintype.card_fin, hC] at hsum
    omega
  refine Nat.card_congr
    ⟨fun C ↦ ⟨σ.galoisDual C.1, (isGaloisLCD_galoisDual_iff hσ C.1).mpr C.2.1, hdim C.1 C.2.2⟩,
     fun C ↦ ⟨σ.galoisDual C.1, (isGaloisLCD_galoisDual_iff hσ C.1).mpr C.2.1, hdim' C.1 C.2.2⟩,
     fun C ↦ Subtype.ext (RingEquiv.galoisDual_galoisDual σ hσ C.1),
     fun C ↦ Subtype.ext (RingEquiv.galoisDual_galoisDual σ hσ C.1)⟩

end SymmetryGroup

end Papers.arxiv_2610_30561
