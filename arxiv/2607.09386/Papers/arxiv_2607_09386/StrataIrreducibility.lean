/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Terpai, "A note on numerical symmetry
   of the product-zero variety", arXiv:2607.09386 (v1), https://arxiv.org/abs/2607.09386.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.KrullDimension
public import Papers.arxiv_2607_09386.QuiverVariety

import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Coordinate Matrix Representatives and Irreducibility of Rank Strata (`arXiv:2607.09386`, Sec. 2)

This module establishes the coordinate-matrix interface for `QuiverRep V` and proves Zariski
irreducibility of every nonempty rank stratum `rankStratum V r` (`H_{\vec d}(\vec r)`) from
Section 2 (`\label{sec:trunk}`) of Tamás Terpai's *A note on numerical symmetry of the
product-zero variety* (`symm.tex`, `arXiv:2607.09386v1`):

1. **Coordinate-matrix representatives and Zariski transfer**:
   - Matrix representatives `matEdge` and `prefixMat` of edges and iterated prefix compositions in
     coordinates `QuiverCoordIdx d → ℂ`, with `prefixMat_zero`, `prefixMat_succ`,
     `toMatrix_quiverCoordEquiv_eq`, `toMatrix_prefixComp_eq`, and `image_rankStratum_coord_eq`,
   - Shared transfer lemmas `isIrreducible_zariski_of_coord_image`,
     `topologicalKrullDim_zariski_subtype_eq_coord`, and
     `topologicalKrullDim_zariski_closure_subtype_eq_coord` along `Module.zariskiHomeomorph`.
2. **Irreducibility (`symm.tex` lines 48–54)**: for every admissible rank sequence
   `IsAdmissibleRankSeq d r`, `rankStratum V r` and its Zariski closure are Zariski irreducible
   (`isIrreducible_zariski_rankStratum`, `isIrreducible_zariski_closure_rankStratum`), proved by
   constructing a surjective regular rational parametrization from a nonempty Zariski-open subset of
   adapted frame/factorization parameters (`isIrreducible_affineZariski_image_rat`).

## Source correspondence

- Irreducibility of every `H_{\vec d}(\vec r)` and its closure (`symm.tex` lines 48–56):
  `isIrreducible_zariski_rankStratum`, `isIrreducible_zariski_closure_rankStratum`.

-/

@[expose] public section

namespace Papers.arxiv_2607_09386

open scoped BigOperators
open AlgebraicGeometry

/-! ### Coordinate matrix helpers and Zariski coordinate transfers -/

section MatrixCoordHelpers

/-- Matrix representing edge `j` of a quiver coordinate vector `x : QuiverCoordIdx d → ℂ`. -/
def matEdge {n : ℕ} {d : Fin (n + 1) → ℕ} (x : QuiverCoordIdx d → ℂ) (j : Fin n) :
    Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℂ :=
  Matrix.of fun row col ↦ x ⟨j, (row, col)⟩

/-- Unfolding lemma for `matEdge`. -/
theorem matEdge_def {n : ℕ} {d : Fin (n + 1) → ℕ} (x : QuiverCoordIdx d → ℂ) (j : Fin n) :
    matEdge x j = Matrix.of fun row col ↦ x ⟨j, (row, col)⟩ :=
  rfl

@[simp]
theorem matEdge_apply {n : ℕ} {d : Fin (n + 1) → ℕ} (x : QuiverCoordIdx d → ℂ) (j : Fin n)
    (row : Fin (d j.succ)) (col : Fin (d j.castSucc)) :
    matEdge x j row col = x ⟨j, (row, col)⟩ :=
  rfl

/-- Matrix representing the iterated prefix composition `A_k ⋯ A_1` in coordinates
`QuiverCoordIdx d → ℂ`. -/
noncomputable def prefixMat {n : ℕ} (d : Fin (n + 1) → ℕ) (x : QuiverCoordIdx d → ℂ) :
    ∀ k : Fin (n + 1), Matrix (Fin (d k)) (Fin (d 0)) ℂ :=
  fun k ↦ Matrix.of fun i₁ i₀ ↦ MvPolynomial.aeval x (prefixEntryPoly d k i₁ i₀)

/-- Unfolding lemma for `prefixMat`. -/
theorem prefixMat_def {n : ℕ} (d : Fin (n + 1) → ℕ) (x : QuiverCoordIdx d → ℂ)
    (k : Fin (n + 1)) :
    prefixMat d x k = Matrix.of fun i₁ i₀ ↦ MvPolynomial.aeval x (prefixEntryPoly d k i₁ i₀) :=
  rfl

@[simp]
theorem prefixMat_apply {n : ℕ} (d : Fin (n + 1) → ℕ) (x : QuiverCoordIdx d → ℂ)
    (k : Fin (n + 1)) (i₁ : Fin (d k)) (i₀ : Fin (d 0)) :
    prefixMat d x k i₁ i₀ = MvPolynomial.aeval x (prefixEntryPoly d k i₁ i₀) :=
  rfl

@[simp]
theorem prefixMat_zero {n : ℕ} (d : Fin (n + 1) → ℕ) (x : QuiverCoordIdx d → ℂ) :
    prefixMat d x 0 = 1 := by
  ext i₁ i₀
  simp only [prefixMat_apply, prefixEntryPoly_zero, Matrix.one_apply]
  by_cases h : i₁ = i₀
  · subst h; simp
  · have hv : (i₁ : ℕ) ≠ (i₀ : ℕ) := fun heq ↦ h (Fin.ext heq)
    simp [h, hv]

@[simp]
theorem prefixMat_succ {n : ℕ} (d : Fin (n + 1) → ℕ) (x : QuiverCoordIdx d → ℂ)
    (j : Fin n) :
    prefixMat d x j.succ = matEdge x j * prefixMat d x j.castSucc := by
  ext i₁ i₀
  simp only [prefixMat_apply, prefixEntryPoly_succ, map_sum, map_mul,
    MvPolynomial.aeval_X, Matrix.mul_apply, matEdge_apply]

/-- Matrix of `A j` in bases `b` matches `matEdge (quiverCoordEquiv b A) j`. -/
theorem toMatrix_quiverCoordEquiv_eq {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j))
    (A : QuiverRep V) (j : Fin n) :
    LinearMap.toMatrix (b j.castSucc) (b j.succ) (A j) = matEdge (quiverCoordEquiv b A) j := by
  ext row col
  simp

/-- Matrix of `prefixComp A k` in bases `b` matches `prefixMat d (quiverCoordEquiv b A) k`. -/
theorem toMatrix_prefixComp_eq {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j))
    (A : QuiverRep V) (k : Fin (n + 1)) :
    LinearMap.toMatrix (b 0) (b k) (prefixComp A k) =
      prefixMat d (quiverCoordEquiv b A) k := by
  ext i₁ i₀
  simp [aeval_prefixEntryPoly]

/-- Characterization of `A ∈ rankStratum V r` via matrix ranks of `prefixMat`. -/
theorem mem_rankStratum_iff_prefixMat_rank {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j))
    (r : Fin (n + 1) → ℕ) (A : QuiverRep V) :
    A ∈ rankStratum V r ↔ ∀ k, (prefixMat d (quiverCoordEquiv b A) k).rank = r k := by
  rw [mem_rankStratum_iff]
  refine forall_congr' fun k ↦ ?_
  rw [← LinearMap.rank_toMatrix (prefixComp A k) (b 0) (b k), toMatrix_prefixComp_eq]

/-- Image of `rankStratum V r` in `QuiverCoordIdx d → ℂ` under `quiverCoordEquiv b`. -/
theorem image_rankStratum_coord_eq {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j))
    (r : Fin (n + 1) → ℕ) :
    quiverCoordEquiv b '' rankStratum V r =
      {y : QuiverCoordIdx d → ℂ | ∀ k, (prefixMat d y k).rank = r k} := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact (mem_rankStratum_iff_prefixMat_rank b r A).1 hA
  · intro hy
    refine ⟨(quiverCoordEquiv b).symm y, (mem_rankStratum_iff_prefixMat_rank b r _).2 ?_,
      (quiverCoordEquiv b).apply_symm_apply y⟩
    simpa using hy

/-- Transfers Zariski irreducibility of `quiverCoordEquiv b '' S` back to `S ⊆ QuiverRep V`. -/
theorem isIrreducible_zariski_of_coord_image {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j))
    {S : Set (QuiverRep V)}
    (hIrr : @IsIrreducible (QuiverCoordIdx d → ℂ) (affineZariskiTopology ℂ (QuiverCoordIdx d))
      (quiverCoordEquiv b '' S)) :
    @IsIrreducible (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) S := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  let _ : TopologicalSpace (QuiverCoordIdx d → ℂ) := affineZariskiTopology ℂ (QuiverCoordIdx d)
  let hHomeo := Module.zariskiHomeomorph (quiverCoordEquiv b)
  have himg := hIrr.image hHomeo.symm hHomeo.symm.continuous.continuousOn
  have heq : hHomeo.symm '' (quiverCoordEquiv b '' S) = S := by
    ext A
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      simpa [hHomeo] using hB
    · intro hA
      exact ⟨quiverCoordEquiv b A, ⟨A, hA, rfl⟩, by simp [hHomeo]⟩
  rwa [heq] at himg

/-- Transfers subspace topological Krull dimension of `S ⊆ QuiverRep V` to its coordinate image
`quiverCoordEquiv b '' S`. -/
theorem topologicalKrullDim_zariski_subtype_eq_coord {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j))
    (S : Set (QuiverRep V)) :
    @topologicalKrullDim {A : QuiverRep V // A ∈ S}
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) =
      @topologicalKrullDim {y : QuiverCoordIdx d → ℂ // y ∈ quiverCoordEquiv b '' S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (QuiverCoordIdx d))) := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  let _ : TopologicalSpace (QuiverCoordIdx d → ℂ) := affineZariskiTopology ℂ (QuiverCoordIdx d)
  let hHomeo := Module.zariskiHomeomorph (quiverCoordEquiv b)
  let hSub : {A : QuiverRep V // A ∈ S} ≃ₜ
      {y : QuiverCoordIdx d → ℂ // y ∈ quiverCoordEquiv b '' S} :=
    { toFun := fun ⟨A, hA⟩ ↦ ⟨hHomeo A, A, hA, rfl⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨hHomeo.symm y, by
        obtain ⟨A, hA, hAy⟩ := hy
        have hsym : hHomeo.symm y = A := by rw [← hAy]; exact hHomeo.symm_apply_apply A
        rwa [hsym]⟩
      left_inv := fun ⟨A, _⟩ ↦ Subtype.ext (hHomeo.symm_apply_apply A)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (hHomeo.apply_symm_apply y)
      continuous_toFun := (hHomeo.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hHomeo.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact hSub.isHomeomorph.topologicalKrullDim_eq

/-- Transfers subspace topological Krull dimension of the Zariski closure of `S ⊆ QuiverRep V` to
the closure of its coordinate image `quiverCoordEquiv b '' S`. -/
theorem topologicalKrullDim_zariski_closure_subtype_eq_coord {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j))
    (S : Set (QuiverRep V)) :
    @topologicalKrullDim
        {A : QuiverRep V // A ∈ @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) S}
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (QuiverRep V))) =
      @topologicalKrullDim
        {y : QuiverCoordIdx d → ℂ //
          y ∈ @closure (QuiverCoordIdx d → ℂ) (affineZariskiTopology ℂ (QuiverCoordIdx d))
            (quiverCoordEquiv b '' S)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (QuiverCoordIdx d))) := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  let _ : TopologicalSpace (QuiverCoordIdx d → ℂ) := affineZariskiTopology ℂ (QuiverCoordIdx d)
  let hHomeo := Module.zariskiHomeomorph (quiverCoordEquiv b)
  have hcl : quiverCoordEquiv b '' closure S = closure (quiverCoordEquiv b '' S) :=
    hHomeo.image_closure S
  rw [topologicalKrullDim_zariski_subtype_eq_coord b (closure S)]
  exact ((Homeomorph.setCongr hcl).isHomeomorph).topologicalKrullDim_eq

private lemma rank_mul_eq_left_of_rank_eq_card {m r o : ℕ}
    (A : Matrix (Fin m) (Fin r) ℂ) (B : Matrix (Fin r) (Fin o) ℂ) (hB : B.rank = r) :
    (A * B).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left A B) ?_
  have h := Matrix.rank_mul_ge A B
  rw [hB, Fintype.card_fin] at h
  omega

private lemma rank_eq_card_of_det_submatrix_cols_ne_zero {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (e : Fin k ↪ Fin m) (hdet : (A.submatrix e id).det ≠ 0) :
    A.rank = k := by
  refine le_antisymm (by simpa using A.rank_le_card_width) ?_
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2 ⟨e, Function.Embedding.refl _, hdet⟩

private lemma rank_eq_card_of_det_submatrix_rows_ne_zero {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (c : Fin m ↪ Fin k) (hdet : (A.submatrix id c).det ≠ 0) :
    A.rank = m := by
  refine le_antisymm (by simpa using A.rank_le_card_height) ?_
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2 ⟨Function.Embedding.refl _, c, hdet⟩

private lemma rank_eq_iff_exists_det_submatrix_cols {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) :
    A.rank = k ↔ ∃ e : Fin k ↪ Fin m, (A.submatrix e id).det ≠ 0 := by
  constructor
  · intro hA
    have hle : k ≤ A.rank := hA.ge
    obtain ⟨e, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 hle
    have hc : Function.Bijective c := Finite.injective_iff_bijective.1 c.injective
    let π : Equiv.Perm (Fin k) := Equiv.ofBijective c hc
    have hsub : (A.submatrix e id).submatrix id π = A.submatrix e c := by ext a b; rfl
    refine ⟨e, fun h0 ↦ hdet ?_⟩
    rw [← hsub, Matrix.det_permute', h0, mul_zero]
  · rintro ⟨e, hdet⟩
    exact rank_eq_card_of_det_submatrix_cols_ne_zero A e hdet

private lemma rank_eq_iff_exists_det_submatrix_rows {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) :
    A.rank = m ↔ ∃ c : Fin m ↪ Fin k, (A.submatrix id c).det ≠ 0 := by
  constructor
  · intro hA
    have hle : m ≤ A.rank := hA.ge
    obtain ⟨e, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 hle
    have he : Function.Bijective e := Finite.injective_iff_bijective.1 e.injective
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective e he
    have hsub : (A.submatrix id c).submatrix π id = A.submatrix e c := by ext a b; rfl
    refine ⟨c, fun h0 ↦ hdet ?_⟩
    rw [← hsub, Matrix.det_permute, h0, mul_zero]
  · rintro ⟨c, hdet⟩
    exact rank_eq_card_of_det_submatrix_rows_ne_zero A c hdet

end MatrixCoordHelpers

/-! ### Irreducibility of rank strata (`symm.tex` lines 48–54) -/

section Irreducibility

private abbrev RatParam {n : ℕ} (d r : Fin (n + 1) → ℕ) : Type :=
  Σ j : Fin n,
    (Fin (d j.succ) × Fin (r j.succ)) ⊕
    (Fin (r j.succ) × Fin (r j.castSucc)) ⊕
    (Fin (d j.castSucc) × Fin (d j.castSucc - r j.castSucc)) ⊕
    (Fin (d j.succ) × Fin (d j.castSucc - r j.castSucc))

private noncomputable def ratX {n : ℕ} {d r : Fin (n + 1) → ℕ} (w : RatParam d r) :
    MvPolynomial (RatParam d r) ℂ :=
  MvPolynomial.X w

private def splitFinEquiv {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (k : Fin (n + 1)) : Fin (r k) ⊕ Fin (d k - r k) ≃ Fin (d k) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (hr.2.2 k)))

private def ratL {n : ℕ} {d r : Fin (n + 1) → ℕ} {R : Type*} (x : RatParam d r → R)
    (j : Fin n) : Matrix (Fin (d j.succ)) (Fin (r j.succ)) R :=
  Matrix.of fun a t ↦ x ⟨j, Sum.inl (a, t)⟩

private def ratR {n : ℕ} {d r : Fin (n + 1) → ℕ} {R : Type*} (x : RatParam d r → R)
    (j : Fin n) : Matrix (Fin (r j.succ)) (Fin (r j.castSucc)) R :=
  Matrix.of fun t i ↦ x ⟨j, Sum.inr (Sum.inl (t, i))⟩

private def ratQ {n : ℕ} {d r : Fin (n + 1) → ℕ} {R : Type*} (x : RatParam d r → R)
    (j : Fin n) : Matrix (Fin (d j.castSucc)) (Fin (d j.castSucc - r j.castSucc)) R :=
  Matrix.of fun a s ↦ x ⟨j, Sum.inr (Sum.inr (Sum.inl (a, s)))⟩

private def ratW {n : ℕ} {d r : Fin (n + 1) → ℕ} {R : Type*} (x : RatParam d r → R)
    (j : Fin n) : Matrix (Fin (d j.succ)) (Fin (d j.castSucc - r j.castSucc)) R :=
  Matrix.of fun a s ↦ x ⟨j, Sum.inr (Sum.inr (Sum.inr (a, s)))⟩

private def ratLvertex {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    {R : Type*} [CommRing R] (x : RatParam d r → R) (k : Fin (n + 1)) :
    Matrix (Fin (d k)) (Fin (r k)) R :=
  Fin.cases (motive := fun k ↦ Matrix (Fin (d k)) (Fin (r k)) R)
    ((1 : Matrix (Fin (d 0)) (Fin (d 0)) R).submatrix id (finCongr hr.1))
    (fun m ↦ ratL x m) k

private lemma ratLvertex_zero {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    {R : Type*} [CommRing R] (x : RatParam d r → R) :
    ratLvertex hr x 0 =
      (1 : Matrix (Fin (d 0)) (Fin (d 0)) R).submatrix id (finCongr hr.1) :=
  rfl

private lemma ratLvertex_succ {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    {R : Type*} [CommRing R] (x : RatParam d r → R) (m : Fin n) :
    ratLvertex hr x m.succ = ratL x m :=
  Fin.cases_succ m

private def ratP {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    {R : Type*} [CommRing R] (x : RatParam d r → R) (j : Fin n) :
    Matrix (Fin (d j.castSucc)) (Fin (d j.castSucc)) R :=
  Matrix.of fun a b ↦ match (splitFinEquiv hr j.castSucc).symm b with
    | Sum.inl t => ratLvertex hr x j.castSucc a t
    | Sum.inr s => ratQ x j a s

private def ratB {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    {R : Type*} [CommRing R] (x : RatParam d r → R) (j : Fin n) :
    Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) R :=
  Matrix.of fun a c ↦ match (splitFinEquiv hr j.castSucc).symm c with
    | Sum.inl t => (ratL x j * ratR x j) a t
    | Sum.inr s => ratW x j a s

private lemma ratLvertex_map {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (x : RatParam d r → ℂ) (k : Fin (n + 1)) :
    (ratLvertex hr ratX k).map (MvPolynomial.aeval x).toRingHom =
      ratLvertex hr x k := by
  induction k using Fin.cases with
  | zero =>
    rw [ratLvertex_zero, ratLvertex_zero]
    ext a t
    simp [Matrix.one_apply]
  | succ m =>
    rw [ratLvertex_succ, ratLvertex_succ]
    ext a t
    simp [ratL, ratX]

private lemma ratP_map {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (x : RatParam d r → ℂ) (j : Fin n) :
    (ratP hr ratX j).map (MvPolynomial.aeval x).toRingHom = ratP hr x j := by
  ext a b
  simp only [Matrix.map_apply, ratP, Matrix.of_apply]
  rcases h : (splitFinEquiv hr j.castSucc).symm b with t | s
  · have h' := congrFun (congrFun (ratLvertex_map hr x j.castSucc) a) t
    simpa using h'
  · simp [ratQ, ratX]

private lemma ratB_map {n : ℕ} {d r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq d r)
    (x : RatParam d r → ℂ) (j : Fin n) :
    (ratB hr ratX j).map (MvPolynomial.aeval x).toRingHom = ratB hr x j := by
  ext a c
  simp only [Matrix.map_apply, ratB, Matrix.of_apply]
  rcases h : (splitFinEquiv hr j.castSucc).symm c with t | s
  · simp [Matrix.mul_apply, ratL, ratR, ratX]
  · simp [ratW, ratX]

private lemma ratB_mul_ratP_inv_mul_ratLvertex {n : ℕ} {d r : Fin (n + 1) → ℕ}
    (hr : IsAdmissibleRankSeq d r) (x : RatParam d r → ℂ) (j : Fin n)
    (hdet : (ratP hr x j).det ≠ 0) :
    (ratB hr x j * (ratP hr x j)⁻¹) * ratLvertex hr x j.castSucc = ratL x j * ratR x j := by
  have hinv : (ratP hr x j)⁻¹ * ratP hr x j = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
  have hPL : (ratP hr x j)⁻¹ * ratLvertex hr x j.castSucc =
      Matrix.of fun b t ↦
        (1 : Matrix (Fin (d j.castSucc)) (Fin (d j.castSucc)) ℂ)
          b (splitFinEquiv hr j.castSucc (Sum.inl t)) := by
    ext b t
    calc ((ratP hr x j)⁻¹ * ratLvertex hr x j.castSucc) b t
        = ∑ c, (ratP hr x j)⁻¹ b c * ratLvertex hr x j.castSucc c t := by rw [Matrix.mul_apply]
      _ = ∑ c, (ratP hr x j)⁻¹ b c * ratP hr x j c (splitFinEquiv hr j.castSucc (Sum.inl t)) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp [ratP]
      _ = ((ratP hr x j)⁻¹ * ratP hr x j) b (splitFinEquiv hr j.castSucc (Sum.inl t)) := rfl
      _ = (1 : Matrix (Fin (d j.castSucc)) (Fin (d j.castSucc)) ℂ)
            b (splitFinEquiv hr j.castSucc (Sum.inl t)) := by rw [hinv]
  rw [Matrix.mul_assoc, hPL]
  ext a t
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (splitFinEquiv hr j.castSucc (Sum.inl t))]
  · simp [ratB]
  · intro b _ hb
    simp [hb]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Every nonempty rank stratum `H_{\vec d}(\vec r)` is Zariski irreducible in `QuiverRep V`
(`symm.tex` lines 48–54). -/
theorem isIrreducible_zariski_rankStratum {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)) r) :
    @IsIrreducible (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r) := by
  classical
  let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
  let b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j) :=
    fun j ↦ Module.finBasis ℂ (V j)
  let _ : TopologicalSpace (RatParam d r → ℂ) := affineZariskiTopology ℂ (RatParam d r)
  let detL (j : Fin n) (e : Fin (r j.succ) ↪ Fin (d j.succ)) : MvPolynomial (RatParam d r) ℂ :=
    ((ratL ratX j).submatrix e id).det
  let detR (j : Fin n) (c : Fin (r j.succ) ↪ Fin (r j.castSucc)) :
      MvPolynomial (RatParam d r) ℂ :=
    ((ratR ratX j).submatrix id c).det
  let detP (j : Fin n) : MvPolynomial (RatParam d r) ℂ :=
    (ratP hr ratX j).det
  let numPoly : QuiverCoordIdx d → MvPolynomial (RatParam d r) ℂ := fun ⟨j, row, col⟩ ↦
    (ratB hr ratX j * (ratP hr ratX j).adjugate) row col
  let denPoly : QuiverCoordIdx d → MvPolynomial (RatParam d r) ℂ := fun ⟨j, _, _⟩ ↦ detP j
  let U : Set (RatParam d r → ℂ) :=
    {x | (∀ j : Fin n, ∃ e : Fin (r j.succ) ↪ Fin (d j.succ), MvPolynomial.aeval x (detL j e) ≠ 0)
      ∧ (∀ j : Fin n, ∃ c : Fin (r j.succ) ↪ Fin (r j.castSucc),
          MvPolynomial.aeval x (detR j c) ≠ 0)
      ∧ (∀ j : Fin n, MvPolynomial.aeval x (detP j) ≠ 0)}
  have hU_open : @IsOpen (RatParam d r → ℂ) (affineZariskiTopology ℂ (RatParam d r)) U := by
    let _ : TopologicalSpace (RatParam d r → ℂ) := affineZariskiTopology ℂ (RatParam d r)
    have h1 : IsOpen (⋂ j : Fin n, ⋃ e : Fin (r j.succ) ↪ Fin (d j.succ),
        {x : RatParam d r → ℂ | MvPolynomial.aeval x (detL j e) ≠ 0}) :=
      isOpen_iInter_of_finite fun j ↦ isOpen_iUnion fun e ↦
        isOpen_affineZariski_basicOpen (detL j e)
    have h2 : IsOpen (⋂ j : Fin n, ⋃ c : Fin (r j.succ) ↪ Fin (r j.castSucc),
        {x : RatParam d r → ℂ | MvPolynomial.aeval x (detR j c) ≠ 0}) :=
      isOpen_iInter_of_finite fun j ↦ isOpen_iUnion fun c ↦
        isOpen_affineZariski_basicOpen (detR j c)
    have h3 : IsOpen (⋂ j : Fin n, {x : RatParam d r → ℂ | MvPolynomial.aeval x (detP j) ≠ 0}) :=
      isOpen_iInter_of_finite fun j ↦ isOpen_affineZariski_basicOpen (detP j)
    convert (h1.inter h2).inter h3 using 1
    ext x
    simp [U, and_assoc]
  have hU_ne : U.Nonempty := by
    let x₀ : RatParam d r → ℂ := fun w ↦ match w with
      | ⟨_, Sum.inl (a, t)⟩ => if (a : ℕ) = (t : ℕ) then 1 else 0
      | ⟨_, Sum.inr (Sum.inl (t, i))⟩ => if (t : ℕ) = (i : ℕ) then 1 else 0
      | ⟨j, Sum.inr (Sum.inr (Sum.inl (a, s)))⟩ =>
          if (a : ℕ) = (splitFinEquiv hr j.castSucc (Sum.inr s) : ℕ) then 1 else 0
      | ⟨_, Sum.inr (Sum.inr (Sum.inr _))⟩ => 0
    have hL₀ (j : Fin n) :
        ratL x₀ j =
          Matrix.of fun (a : Fin (d j.succ)) (t : Fin (r j.succ)) ↦
            if (a : ℕ) = (t : ℕ) then (1 : ℂ) else 0 := rfl
    have hLvert₀ (k : Fin (n + 1)) (a : Fin (d k)) (t : Fin (r k)) :
        ratLvertex hr x₀ k a t = if (a : ℕ) = (t : ℕ) then 1 else 0 := by
      induction k using Fin.cases with
      | zero => simp [ratLvertex_zero, Matrix.one_apply, Fin.ext_iff]
      | succ m => simp [ratLvertex_succ, hL₀]
    have hP₀ (j : Fin n) : ratP hr x₀ j = 1 := by
      ext a b
      simp only [ratP, Matrix.of_apply, Matrix.one_apply]
      rcases hsym : (splitFinEquiv hr j.castSucc).symm b with t | s
      · have hb : b = splitFinEquiv hr j.castSucc (Sum.inl t) :=
          (Equiv.symm_apply_eq _).1 hsym
        dsimp only
        rw [hLvert₀, hb]
        simp [splitFinEquiv, Fin.ext_iff]
      · have hb : b = splitFinEquiv hr j.castSucc (Sum.inr s) :=
          (Equiv.symm_apply_eq _).1 hsym
        dsimp only
        rw [hb]
        simp [ratQ, x₀, Fin.ext_iff]
    refine ⟨x₀, ?_, ?_, ?_⟩
    · intro j
      refine ⟨Fin.castLEEmb (hr.2.2 j.succ), ?_⟩
      change (MvPolynomial.aeval x₀).toRingHom (detL j (Fin.castLEEmb (hr.2.2 j.succ))) ≠ 0
      dsimp only [detL]
      rw [RingHom.map_det]
      have hm : (((ratL ratX j).submatrix (Fin.castLEEmb (hr.2.2 j.succ)) id).map
          (MvPolynomial.aeval x₀).toRingHom) = 1 := by
        ext a t; simp [ratL, ratX, x₀, Matrix.one_apply, Fin.ext_iff]
      rw [RingHom.mapMatrix_apply, hm, Matrix.det_one]
      exact one_ne_zero
    · intro j
      refine ⟨Fin.castLEEmb (hr.2.1 (Fin.castSucc_le_succ j)), ?_⟩
      change (MvPolynomial.aeval x₀).toRingHom
        (detR j (Fin.castLEEmb (hr.2.1 (Fin.castSucc_le_succ j)))) ≠ 0
      dsimp only [detR]
      rw [RingHom.map_det]
      have hm : (((ratR ratX j).submatrix id
          (Fin.castLEEmb (hr.2.1 (Fin.castSucc_le_succ j)))).map
          (MvPolynomial.aeval x₀).toRingHom) = 1 := by
        ext t i; simp [ratR, ratX, x₀, Matrix.one_apply, Fin.ext_iff]
      rw [RingHom.mapMatrix_apply, hm, Matrix.det_one]
      exact one_ne_zero
    · intro j
      change (MvPolynomial.aeval x₀).toRingHom (detP j) ≠ 0
      dsimp only [detP]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ratP_map, hP₀ j, Matrix.det_one]
      exact one_ne_zero
  have hU_irr : @IsIrreducible (RatParam d r → ℂ) (affineZariskiTopology ℂ (RatParam d r)) U :=
    isIrreducible_affineZariski_open_nonempty hU_open hU_ne
  have hQ_ne (x : RatParam d r → ℂ) (hx : x ∈ U) (idx : QuiverCoordIdx d) :
      MvPolynomial.aeval x (denPoly idx) ≠ 0 :=
    hx.2.2 idx.1
  have himg_irr := isIrreducible_affineZariski_image_rat numPoly denPoly hU_irr hQ_ne
  have hdetL_iff (x : RatParam d r → ℂ) (j : Fin n) :
      (∃ e : Fin (r j.succ) ↪ Fin (d j.succ), MvPolynomial.aeval x (detL j e) ≠ 0) ↔
        (ratL x j).rank = r j.succ := by
    rw [rank_eq_iff_exists_det_submatrix_cols]
    refine exists_congr fun e ↦ ?_
    have hdet : MvPolynomial.aeval x (detL j e) = ((ratL x j).submatrix e id).det := by
      change (MvPolynomial.aeval x).toRingHom (detL j e) = _
      dsimp only [detL]
      rw [RingHom.map_det]
      congr 1; ext a c; simp [ratL, ratX]
    rw [hdet]
  have hdetR_iff (x : RatParam d r → ℂ) (j : Fin n) :
      (∃ c : Fin (r j.succ) ↪ Fin (r j.castSucc), MvPolynomial.aeval x (detR j c) ≠ 0) ↔
        (ratR x j).rank = r j.succ := by
    rw [rank_eq_iff_exists_det_submatrix_rows]
    refine exists_congr fun c ↦ ?_
    have hdet : MvPolynomial.aeval x (detR j c) = ((ratR x j).submatrix id c).det := by
      change (MvPolynomial.aeval x).toRingHom (detR j c) = _
      dsimp only [detR]
      rw [RingHom.map_det]
      congr 1; ext a c'; simp [ratR, ratX]
    rw [hdet]
  have hdetP_eq (x : RatParam d r → ℂ) (j : Fin n) :
      MvPolynomial.aeval x (detP j) = (ratP hr x j).det := by
    change (MvPolynomial.aeval x).toRingHom (detP j) = _
    dsimp only [detP]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ratP_map]
  have hΦ_edge (x : RatParam d r → ℂ) (hx : x ∈ U) (j : Fin n) :
      matEdge (fun idx ↦ MvPolynomial.aeval x (numPoly idx) /
          MvPolynomial.aeval x (denPoly idx)) j =
        ratB hr x j * (ratP hr x j)⁻¹ := by
    ext row col
    simp only [matEdge_apply]
    have hnum : MvPolynomial.aeval x (numPoly ⟨j, (row, col)⟩) =
        (ratB hr x j * (ratP hr x j).adjugate) row col := by
      change (MvPolynomial.aeval x).toRingHom
        ((ratB hr ratX j * (ratP hr ratX j).adjugate) row col) = _
      have hm : (ratB hr ratX j * (ratP hr ratX j).adjugate).map
          (MvPolynomial.aeval x).toRingHom =
          ratB hr x j * (ratP hr x j).adjugate := by
        rw [Matrix.map_mul, ratB_map, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
          RingHom.mapMatrix_apply, ratP_map]
      rw [← hm]
      rfl
    have hden : MvPolynomial.aeval x (denPoly ⟨j, (row, col)⟩) = (ratP hr x j).det :=
      hdetP_eq x j
    rw [hnum, hden]
    have hunit : IsUnit (ratP hr x j).det := isUnit_iff_ne_zero.2 (by
      rw [← hdetP_eq]; exact hx.2.2 j)
    have hinv_eq : (ratP hr x j)⁻¹ = ((ratP hr x j).det)⁻¹ • (ratP hr x j).adjugate := by
      rw [Matrix.nonsing_inv_apply (ratP hr x j) hunit]
      simp [Units.val_inv_eq_inv_val]
    rw [hinv_eq, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have himg_eq :
      ((fun x idx ↦ MvPolynomial.aeval x (numPoly idx) / MvPolynomial.aeval x (denPoly idx)) '' U) =
        quiverCoordEquiv b '' rankStratum V r := by
    rw [image_rankStratum_coord_eq b r]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let Φ : QuiverCoordIdx d → ℂ :=
        fun idx ↦ MvPolynomial.aeval x (numPoly idx) / MvPolynomial.aeval x (denPoly idx)
      change ∀ k, (prefixMat d Φ k).rank = r k
      have hfactor (k : Fin (n + 1)) :
          ∃ Rprod : Matrix (Fin (r k)) (Fin (d 0)) ℂ,
            Rprod.rank = r k ∧ prefixMat d Φ k = ratLvertex hr x k * Rprod := by
        induction k using Fin.induction with
        | zero =>
          refine ⟨(1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix (finCongr hr.1) id, ?_, ?_⟩
          · refine rank_eq_card_of_det_submatrix_rows_ne_zero _ (finCongr hr.1).toEmbedding ?_
            have hperm :
                (((1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix (finCongr hr.1) id).submatrix
                  id (finCongr hr.1)) = 1 := by
              ext a c; simp [Matrix.one_apply]
            change (((1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix (finCongr hr.1)
              id).submatrix id (finCongr hr.1)).det ≠ 0
            rw [hperm, Matrix.det_one]
            exact one_ne_zero
          · rw [prefixMat_zero, ratLvertex_zero]
            ext a c
            simp only [Matrix.one_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
            rw [Finset.sum_eq_single ((finCongr hr.1).symm a)]
            · simp [Fin.ext_iff]
            · intro t _ ht
              by_cases h1 : (a : ℕ) = (t : ℕ)
              · exact absurd (Fin.ext (by simpa using h1.symm)) ht
              · simp [Fin.ext_iff, h1]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
        | succ j ih =>
          obtain ⟨Rprev, hRprev_rk, hRprev_eq⟩ := ih
          refine ⟨ratR x j * Rprev, ?_, ?_⟩
          · rw [rank_mul_eq_left_of_rank_eq_card _ _ hRprev_rk]
            exact (hdetR_iff x j).1 (hx.2.1 j)
          · rw [prefixMat_succ, hΦ_edge x hx j, hRprev_eq, ← Matrix.mul_assoc,
              ratB_mul_ratP_inv_mul_ratLvertex hr x j (by rw [← hdetP_eq]; exact hx.2.2 j),
              Matrix.mul_assoc, ratLvertex_succ]
      intro k
      obtain ⟨Rprod, hRprod_rk, hpref⟩ := hfactor k
      rw [hpref]
      have hL_rk : (ratLvertex hr x k).rank = r k := by
        induction k using Fin.cases with
        | zero =>
          rw [ratLvertex_zero]
          refine rank_eq_card_of_det_submatrix_cols_ne_zero _ (finCongr hr.1).toEmbedding ?_
          have hm : ((1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix id (finCongr hr.1)).submatrix
              (finCongr hr.1) id = 1 := by
            ext a c; simp [Matrix.one_apply]
          change (((1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix id (finCongr hr.1)).submatrix
            (finCongr hr.1) id).det ≠ 0
          rw [hm, Matrix.det_one]
          exact one_ne_zero
        | succ m =>
          rw [ratLvertex_succ]
          exact (hdetL_iff x m).1 (hx.1 m)
      exact (Matrix.rank_mul_eq_right_of_rank_eq_card _ _ (by simpa using hL_rk)).trans hRprod_rk
    · intro hy
      change ∀ k, (prefixMat d y k).rank = r k at hy
      have hLchoice (j : Fin n) :
          ∃ L : Matrix (Fin (d j.succ)) (Fin (r j.succ)) ℂ,
            L.rank = r j.succ ∧
              LinearMap.range L.mulVecLin = LinearMap.range (prefixMat d y j.succ).mulVecLin := by
        obtain ⟨L₀, R₀, hLR₀⟩ := (prefixMat d y j.succ).exists_eq_mul_fin_rank
        have hrk : (prefixMat d y j.succ).rank = r j.succ := hy j.succ
        let L : Matrix (Fin (d j.succ)) (Fin (r j.succ)) ℂ := L₀.submatrix id (finCongr hrk.symm)
        let R : Matrix (Fin (r j.succ)) (Fin (d 0)) ℂ := R₀.submatrix (finCongr hrk.symm) id
        have hLR : prefixMat d y j.succ = L * R := by
          ext a c
          rw [hLR₀, Matrix.mul_apply, Matrix.mul_apply]
          exact (Fintype.sum_equiv (finCongr hrk.symm) _ _ fun _ ↦ rfl).symm
        exact ⟨L, by simpa using Matrix.rank_left_factor_eq (by simpa using hrk) hLR,
          Matrix.range_left_factor_eq (by simpa using hrk) hLR⟩
      let Lsel (j : Fin n) := Classical.choose (hLchoice j)
      have hLsel_rk (j : Fin n) : (Lsel j).rank = r j.succ := (Classical.choose_spec (hLchoice j)).1
      have hLsel_rng (j : Fin n) :
          LinearMap.range (Lsel j).mulVecLin =
            LinearMap.range (prefixMat d y j.succ).mulVecLin :=
        (Classical.choose_spec (hLchoice j)).2
      let Lvert (k : Fin (n + 1)) : Matrix (Fin (d k)) (Fin (r k)) ℂ :=
        Fin.cases (motive := fun k ↦ Matrix (Fin (d k)) (Fin (r k)) ℂ)
          ((1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix id (finCongr hr.1)) Lsel k
      have hLvert_rng (k : Fin (n + 1)) :
          LinearMap.range (Lvert k).mulVecLin = LinearMap.range (prefixMat d y k).mulVecLin := by
        induction k using Fin.cases with
        | zero =>
          change LinearMap.range
            ((1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ).submatrix id (finCongr hr.1)).mulVecLin = _
          rw [prefixMat_zero, Matrix.mulVecLin_one, LinearMap.range_id]
          refine eq_top_iff.2 fun v _ ↦ ⟨fun t ↦ v (finCongr hr.1 t), funext fun a ↦ ?_⟩
          change ∑ t : Fin (r 0), (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) a (finCongr hr.1 t) *
              v (finCongr hr.1 t) = v a
          rw [Fintype.sum_equiv (finCongr hr.1) _
            (fun b ↦ (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) a b * v b) fun _ ↦ rfl]
          simp [Matrix.one_apply]
        | succ m => exact hLsel_rng m
      have hLvert_rk (k : Fin (n + 1)) : (Lvert k).rank = r k := by
        rw [Matrix.rank, hLvert_rng k, ← Matrix.rank]
        exact hy k
      have hRchoice (j : Fin n) :
          ∃ R : Matrix (Fin (r j.succ)) (Fin (r j.castSucc)) ℂ,
            matEdge y j * Lvert j.castSucc = Lsel j * R := by
        have hcol (t : Fin (r j.castSucc)) :
            ∃ c : Fin (r j.succ) → ℂ,
              (Lsel j).mulVec c = (matEdge y j * Lvert j.castSucc).col t := by
          have hmem : (matEdge y j * Lvert j.castSucc).col t ∈
              LinearMap.range (Lsel j).mulVecLin := by
            rw [hLsel_rng j, prefixMat_succ, Matrix.mulVecLin_mul, LinearMap.range_comp,
              ← hLvert_rng j.castSucc, ← LinearMap.range_comp, ← Matrix.mulVecLin_mul]
            exact ⟨Pi.single t 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single]; simp⟩
          exact hmem
        refine ⟨Matrix.of fun s t ↦ Classical.choose (hcol t) s, ?_⟩
        ext a t
        have hc := congrFun (Classical.choose_spec (hcol t)) a
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hc.symm
      let Rsel (j : Fin n) := Classical.choose (hRchoice j)
      have hRsel_eq (j : Fin n) : matEdge y j * Lvert j.castSucc = Lsel j * Rsel j :=
        Classical.choose_spec (hRchoice j)
      have hRsel_rk (j : Fin n) : (Rsel j).rank = r j.succ := by
        have hprod_rk : (matEdge y j * Lvert j.castSucc).rank = r j.succ := by
          rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp, hLvert_rng j.castSucc,
            ← LinearMap.range_comp, ← Matrix.mulVecLin_mul, ← prefixMat_succ, ← Matrix.rank]
          exact hy j.succ
        rw [hRsel_eq j] at hprod_rk
        refine le_antisymm (by simpa using (Rsel j).rank_le_card_height) ?_
        have hle := Matrix.rank_mul_le_right (Lsel j) (Rsel j)
        omega
      have hQchoice (j : Fin n) :
          ∃ Q : Matrix (Fin (d j.castSucc)) (Fin (d j.castSucc - r j.castSucc)) ℂ,
            (Matrix.of fun a b ↦ match (splitFinEquiv hr j.castSucc).symm b with
              | Sum.inl t => Lvert j.castSucc a t
              | Sum.inr s => Q a s).det ≠ 0 := by
        let Uj := LinearMap.range (Lvert j.castSucc).mulVecLin
        have hUj_dim : Module.finrank ℂ Uj = r j.castSucc := by
          rw [← Matrix.rank]; exact hLvert_rk j.castSucc
        obtain ⟨W, hUW⟩ := Submodule.exists_isCompl Uj
        have hW_dim : Module.finrank ℂ W = d j.castSucc - r j.castSucc := by
          have hadd := Submodule.finrank_add_eq_of_isCompl hUW
          rw [hUj_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hadd
          omega
        let bW := Module.finBasisOfFinrankEq ℂ W hW_dim
        let Q : Matrix (Fin (d j.castSucc)) (Fin (d j.castSucc - r j.castSucc)) ℂ :=
          Matrix.of fun a s ↦ (bW s : Fin (d j.castSucc) → ℂ) a
        let P : Matrix (Fin (d j.castSucc)) (Fin (d j.castSucc)) ℂ :=
          Matrix.of fun a b ↦ match (splitFinEquiv hr j.castSucc).symm b with
            | Sum.inl t => Lvert j.castSucc a t
            | Sum.inr s => Q a s
        refine ⟨Q, ?_⟩
        rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
        let eSplit := splitFinEquiv hr j.castSucc
        have hL_inj : Function.Injective (Lvert j.castSucc).mulVec :=
          (Matrix.rank_eq_card_iff_mulVec_injective (Lvert j.castSucc)).1
            (by simpa using hLvert_rk j.castSucc)
        let eL : (Fin (r j.castSucc) → ℂ) ≃ₗ[ℂ] Uj :=
          LinearEquiv.ofBijective ((Lvert j.castSucc).mulVecLin.rangeRestrict)
            ⟨fun v₁ v₂ hv ↦ hL_inj (congrArg Subtype.val hv),
             fun ⟨w, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩⟩
        have hP_surj : Function.Surjective P.mulVec := by
          intro v
          let q := (Uj.prodEquivOfIsCompl W hUW).symm v
          let p₁ : Fin (r j.castSucc) → ℂ := eL.symm q.1
          let p₂ : Fin (d j.castSucc - r j.castSucc) → ℂ := bW.equivFun q.2
          let u : Fin (d j.castSucc) → ℂ := fun b ↦ match eSplit.symm b with
            | Sum.inl t => p₁ t
            | Sum.inr s => p₂ s
          refine ⟨u, funext fun a ↦ ?_⟩
          have hq : (q.1 : Fin (d j.castSucc) → ℂ) a + (q.2 : Fin (d j.castSucc) → ℂ) a = v a :=
            congrFun ((Uj.prodEquivOfIsCompl W hUW).apply_symm_apply v) a
          have hq1 : ((Lvert j.castSucc).mulVec p₁) a = (q.1 : Fin (d j.castSucc) → ℂ) a := by
            have := congrArg Subtype.val (eL.apply_symm_apply q.1)
            exact congrFun this a
          have hq2 : (Q.mulVec p₂) a = (q.2 : Fin (d j.castSucc) → ℂ) a := by
            have hbW : (bW.equivFun.symm p₂ : Fin (d j.castSucc) → ℂ) =
                (q.2 : Fin (d j.castSucc) → ℂ) :=
              congrArg Subtype.val (bW.equivFun.symm_apply_apply q.2)
            have hsum : ∑ s, Q a s * p₂ s = (bW.equivFun.symm p₂ : Fin (d j.castSucc) → ℂ) a := by
              rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
              rfl
            rw [Matrix.mulVec, dotProduct]
            exact hsum.trans (congrFun hbW a)
          calc (P.mulVec u) a
              = ∑ b, P a b * u b := rfl
            _ = ∑ x : Fin (r j.castSucc) ⊕ Fin (d j.castSucc - r j.castSucc),
                  P a (eSplit x) * u (eSplit x) :=
                (Fintype.sum_equiv eSplit _ _ fun _ ↦ rfl).symm
            _ = (∑ t, Lvert j.castSucc a t * p₁ t) + ∑ s, Q a s * p₂ s := by
                rw [Fintype.sum_sum_type]
                congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by simp [P, u, eSplit]
            _ = ((Lvert j.castSucc).mulVec p₁) a + (Q.mulVec p₂) a := rfl
            _ = v a := by rw [hq1, hq2, hq]
        exact Matrix.mulVec_surjective_iff_isUnit.1 hP_surj
      let Qsel (j : Fin n) := Classical.choose (hQchoice j)
      have hQsel_det (j : Fin n) :
          (Matrix.of fun a b ↦ match (splitFinEquiv hr j.castSucc).symm b with
            | Sum.inl t => Lvert j.castSucc a t
            | Sum.inr s => Qsel j a s).det ≠ 0 :=
        Classical.choose_spec (hQchoice j)
      let Wsel (j : Fin n) : Matrix (Fin (d j.succ)) (Fin (d j.castSucc - r j.castSucc)) ℂ :=
        matEdge y j * Qsel j
      let x : RatParam d r → ℂ := fun w ↦ match w with
        | ⟨j, Sum.inl (a, t)⟩ => Lsel j a t
        | ⟨j, Sum.inr (Sum.inl (t, i))⟩ => Rsel j t i
        | ⟨j, Sum.inr (Sum.inr (Sum.inl (a, s)))⟩ => Qsel j a s
        | ⟨j, Sum.inr (Sum.inr (Sum.inr (a, s)))⟩ => Wsel j a s
      have hxL (j : Fin n) : ratL x j = Lsel j := rfl
      have hxR (j : Fin n) : ratR x j = Rsel j := rfl
      have hxQ (j : Fin n) : ratQ x j = Qsel j := rfl
      have hxW (j : Fin n) : ratW x j = Wsel j := rfl
      have hxLvert (k : Fin (n + 1)) : ratLvertex hr x k = Lvert k := by
        induction k using Fin.cases with
        | zero => rfl
        | succ m => rw [ratLvertex_succ, hxL]; rfl
      have hxP (j : Fin n) : ratP hr x j =
          Matrix.of fun a b ↦ match (splitFinEquiv hr j.castSucc).symm b with
            | Sum.inl t => Lvert j.castSucc a t
            | Sum.inr s => Qsel j a s := by
        ext a b
        simp only [ratP, Matrix.of_apply]
        rcases (splitFinEquiv hr j.castSucc).symm b with t | s
        · exact congrFun (congrFun (hxLvert j.castSucc) a) t
        · rfl
      have hxU : x ∈ U := by
        refine ⟨fun j ↦ (hdetL_iff x j).2 (hxL j ▸ hLsel_rk j),
          fun j ↦ (hdetR_iff x j).2 (hxR j ▸ hRsel_rk j),
          fun j ↦ by rw [hdetP_eq, hxP]; exact hQsel_det j⟩
      refine ⟨x, hxU, funext fun ⟨j, row, col⟩ ↦ ?_⟩
      change (matEdge (fun idx ↦ MvPolynomial.aeval x (numPoly idx) /
          MvPolynomial.aeval x (denPoly idx)) j) row col = matEdge y j row col
      rw [hΦ_edge x hxU j]
      have hB_eq : ratB hr x j = matEdge y j * ratP hr x j := by
        ext a c
        rw [Matrix.mul_apply]
        simp only [ratB, Matrix.of_apply]
        rcases hc : (splitFinEquiv hr j.castSucc).symm c with t | s
        · have hc_eq : c = splitFinEquiv hr j.castSucc (Sum.inl t) :=
            (Equiv.symm_apply_eq _).1 hc
          subst hc_eq
          dsimp only
          have hmul : (matEdge y j * Lvert j.castSucc) a t = (Lsel j * Rsel j) a t :=
            congrFun (congrFun (hRsel_eq j) a) t
          rw [hxL, hxR, ← hmul, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [ratP, hxLvert]
        · have hc_eq : c = splitFinEquiv hr j.castSucc (Sum.inr s) :=
            (Equiv.symm_apply_eq _).1 hc
          subst hc_eq
          dsimp only
          rw [hxW]
          change (matEdge y j * Qsel j) a s = _
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [ratP, hxQ]
      have hdetP_ne : (ratP hr x j).det ≠ 0 := by rw [hxP]; exact hQsel_det j
      rw [hB_eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetP_ne),
        Matrix.mul_one]
  exact isIrreducible_zariski_of_coord_image b (himg_eq ▸ himg_irr)

/-- The Zariski closure of every nonempty rank stratum `H_{\vec d}(\vec r)` is Zariski
irreducible (`symm.tex` lines 48–56). -/
theorem isIrreducible_zariski_closure_rankStratum {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r : Fin (n + 1) → ℕ} (hr : IsAdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)) r) :
    @IsIrreducible (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V))
      (@closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r)) :=
  @IsIrreducible.closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) _
    (isIrreducible_zariski_rankStratum V hr)

end Irreducibility

end Papers.arxiv_2607_09386
