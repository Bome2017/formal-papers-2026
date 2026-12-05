/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Jia-Yin Peng, Bing-Zhao Li,
   "Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory",
   arXiv:2605.26180 (v1), https://arxiv.org/abs/2605.26180v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26180.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Limiting Projectors, Bandlimited Spaces, and Localization Operators

Vertex and fractional spectral limiting projectors, submatrix extraction, graph fractional
bandlimited signal classes, graph fractional shift operators, and classical/fractional localization
operators from Section 2.3–2.4, Section 3.1, Section 3.2 (Definition), and Section 3.3 of *Graph
Fractional Fourier Transform: A Unified and Efficient Sampling Theory* (`arXiv:2605.26180v1`) under
standard Lean axioms.

## Main declarations

* `inclMatrix`, `submatrixSlice`, `vertexLimiting`, `vertexLimitingCompl`, `spectralLimiting`,
  `spectralLimitingCompl`.
* `norm_toEuclideanLin_le_of_isHermitian_idempotent`,
  `l2_opNorm_le_one_of_isHermitian_idempotent`,
  `norm_toEuclideanLin_eq_iff_of_isHermitian_idempotent`.
* `IsVertexLimited`, `IsFracBandlimited`, `IsBandwidthLimited`,
  `card_spectrum_support_le_of_isFracBandlimited`, `isBandwidthLimited_succ_of_isFracBandlimited`.
* `gftSpectralFilter`, `gftLocalizationMatrix`, `fracShiftMatrix`, `fracLocalizationMatrix`,
  `fracLocalizationSqrt`.

## Source correspondence

* `elsarticle-template.tex`: Section 2.3–2.4 (`\eqref{DS}`, `\eqref{sampledsignal}`,
  `\eqref{x=y}`, `\eqref{Thi}`, `\eqref{T}`), Section 3.1, Section 3.2
  Definition 1 (lines 309–315), and Section 3.3 (`\eqref{Salpha}`, `\eqref{Talpha}`).

## Formalization Notes

* Definition 1 (`elsarticle-template.tex:314`) requires strictly `< |F| < N` nonzero spectral
  entries versus `≤ |F|` from line 309, and Section 3.3 prose (lines 376–378) indexes `F^α`
  columns while Eq. (16) `\eqref{Talpha}` (line 380) uses `F^{-α} h(Δ^α) F^α`. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2605_26180

/-! ### 1. Subset Inclusions, Limiting Projectors, and Submatrix Slices -/

section Projectors

/-- Canonical coordinate inclusion `inclMatrix S : Matrix V S ℂ` extending `S`-vectors by zero to
`V`. -/
def inclMatrix {V : Type*} [DecidableEq V] (S : Finset V) : Matrix V S ℂ :=
  Matrix.of fun v s ↦ if v = s.1 then 1 else 0

/-- Definitional expansion of `inclMatrix`. -/
theorem inclMatrix_def {V : Type*} [DecidableEq V] (S : Finset V) :
    inclMatrix S = Matrix.of fun v s ↦ if v = s.1 then (1 : ℂ) else 0 := by
  rw [inclMatrix]

/-- Entrywise evaluation of `inclMatrix`. -/
@[simp]
theorem inclMatrix_apply {V : Type*} [DecidableEq V] (S : Finset V) (v : V) (s : S) :
    inclMatrix S v s = if v = s.1 then 1 else 0 := by
  rw [inclMatrix]; rfl

/-- Isometric column orthogonality `(inclMatrix S)ᴴ * inclMatrix S = 1`. -/
@[simp]
theorem inclMatrix_conjTranspose_mul_self {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (inclMatrix S)ᴴ * inclMatrix S = 1 := by
  ext s t
  simp only [Matrix.mul_apply, conjTranspose_apply, inclMatrix_apply]
  by_cases hst : s = t
  · subst hst
    rw [Matrix.one_apply_eq, Finset.sum_eq_single s.1]
    · simp
    · intro v _ hvs; simp [hvs]
    · intro hs; exact (hs (Finset.mem_univ _)).elim
  · have hne : s.1 ≠ t.1 := fun h ↦ hst (Subtype.ext h)
    rw [Matrix.one_apply_ne hst]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hvs : v = s.1
    · subst hvs; simp [hne]
    · simp [hvs]

/-- Submatrix block `A_{R C} = A.submatrix Subtype.val Subtype.val` indexed by subsets
`R C : Finset V`. -/
def submatrixSlice {V : Type*} (A : Matrix V V ℂ) (R C : Finset V) : Matrix R C ℂ :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `submatrixSlice`. -/
theorem submatrixSlice_def {V : Type*} (A : Matrix V V ℂ) (R C : Finset V) :
    submatrixSlice A R C = A.submatrix Subtype.val Subtype.val := by
  rw [submatrixSlice]

/-- Entrywise evaluation of `submatrixSlice`. -/
@[simp]
theorem submatrixSlice_apply {V : Type*} (A : Matrix V V ℂ) (R C : Finset V) (r : R) (c : C) :
    submatrixSlice A R C r c = A r.1 c.1 := by
  rw [submatrixSlice]; rfl

/-- Left and right multiplication by `inclMatrix` extracts `submatrixSlice`:
`(inclMatrix R)ᴴ * A * inclMatrix C = submatrixSlice A R C`. -/
@[simp]
theorem inclMatrix_conjTranspose_mul_mul_inclMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (R C : Finset V) :
    (inclMatrix R)ᴴ * A * inclMatrix C = submatrixSlice A R C := by
  ext r c
  simp only [Matrix.mul_apply, conjTranspose_apply, inclMatrix_apply, submatrixSlice_apply]
  rw [Finset.sum_eq_single c.1]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single r.1]
    · simp
    · intro x _ hxr; simp [hxr]
    · intro hr; exact (hr (Finset.mem_univ _)).elim
  · intro x _ hxc; simp [hxc]
  · intro hc; exact (hc (Finset.mem_univ _)).elim

/-- Conjugate transpose of a submatrix slice swaps row and column index sets. -/
@[simp]
theorem submatrixSlice_conjTranspose {V : Type*} (A : Matrix V V ℂ) (R C : Finset V) :
    (submatrixSlice A R C)ᴴ = submatrixSlice Aᴴ C R := by
  ext c r
  simp

/-- Principal submatrix slices of a Hermitian matrix are Hermitian. -/
theorem IsHermitian.submatrixSlice {V : Type*} {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (S : Finset V) : (submatrixSlice A S S).IsHermitian := by
  rw [Matrix.IsHermitian, submatrixSlice_conjTranspose, hA.eq]

/-- Principal submatrix slices of a positive-semidefinite matrix are positive semidefinite. -/
theorem PosSemidef.submatrixSlice {V : Type*} {A : Matrix V V ℂ} (hA : A.PosSemidef)
    (S : Finset V) : (submatrixSlice A S S).PosSemidef :=
  hA.submatrix Subtype.val

/-- Principal submatrix slices of a positive-definite matrix are positive definite. -/
theorem PosDef.submatrixSlice {V : Type*} {A : Matrix V V ℂ} (hA : A.PosDef)
    (S : Finset V) : (submatrixSlice A S S).PosDef :=
  hA.submatrix Subtype.val_injective

/-- Vertex-limiting orthogonal projector `D_S = diag(1_S)`. -/
def vertexLimiting {V : Type*} [DecidableEq V] (S : Finset V) : Matrix V V ℂ :=
  diagonal (fun v ↦ if v ∈ S then 1 else 0)

/-- Definitional expansion of `vertexLimiting`. -/
theorem vertexLimiting_def {V : Type*} [DecidableEq V] (S : Finset V) :
    vertexLimiting S = diagonal (fun v ↦ if v ∈ S then (1 : ℂ) else 0) := by
  rw [vertexLimiting]

/-- Entrywise evaluation of `vertexLimiting`. -/
@[simp]
theorem vertexLimiting_apply {V : Type*} [DecidableEq V] (S : Finset V) (u v : V) :
    vertexLimiting S u v = if u = v then (if u ∈ S then 1 else 0) else 0 := by
  simp [vertexLimiting, diagonal_apply]

/-- Factorization `vertexLimiting S = inclMatrix S * (inclMatrix S)ᴴ`. -/
theorem vertexLimiting_eq_inclMatrix_mul_conjTranspose {V : Type*} [DecidableEq V] (S : Finset V) :
    vertexLimiting S = inclMatrix S * (inclMatrix S)ᴴ := by
  ext u v
  simp only [vertexLimiting_apply, Matrix.mul_apply, conjTranspose_apply, inclMatrix_apply]
  by_cases huv : u = v
  · subst huv
    by_cases hu : u ∈ S
    · simp only [↓reduceIte, hu]
      rw [Finset.sum_eq_single ⟨u, hu⟩]
      · simp
      · intro s _ hs
        have hne : u ≠ s.1 := fun h ↦ hs (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [↓reduceIte, hu]
      symm
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hne : u ≠ s.1 := fun h ↦ hu (h ▸ s.2)
      simp [hne]
  · simp only [huv, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hus : u = s.1
    · subst hus; simp [Ne.symm huv]
    · simp [hus]

/-- Complementary vertex-limiting projector `D̄_S = I - D_S`. -/
def vertexLimitingCompl {V : Type*} [DecidableEq V] (S : Finset V) : Matrix V V ℂ :=
  1 - vertexLimiting S

/-- Definitional expansion of `vertexLimitingCompl`. -/
theorem vertexLimitingCompl_def {V : Type*} [DecidableEq V] (S : Finset V) :
    vertexLimitingCompl S = 1 - vertexLimiting S := by
  rw [vertexLimitingCompl]

/-- `vertexLimitingCompl S` equals `vertexLimiting (Finset.univ \ S)`. -/
theorem vertexLimitingCompl_eq_vertexLimiting_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : vertexLimitingCompl S = vertexLimiting (Finset.univ \ S) := by
  ext u v
  rw [vertexLimitingCompl_def]
  by_cases huv : u = v
  · subst huv
    by_cases hu : u ∈ S <;> simp [hu, Finset.mem_sdiff]
  · simp [huv, one_apply_ne huv]

/-- Fractional spectral limiting projector `B_F^α = F^{-α} Σ_F F^α` for unitary `Fα`. -/
def spectralLimiting {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (F : Finset V) : Matrix V V ℂ :=
  (Fα : Matrix V V ℂ)ᴴ * vertexLimiting F * (Fα : Matrix V V ℂ)

/-- Definitional expansion of `spectralLimiting`. -/
theorem spectralLimiting_def {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (F : Finset V) :
    spectralLimiting Fα F = (Fα : Matrix V V ℂ)ᴴ * vertexLimiting F * (Fα : Matrix V V ℂ) := by
  rw [spectralLimiting]

/-- Complementary fractional spectral limiting projector `B̄_F^α = I - B_F^α`. -/
def spectralLimitingCompl {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (F : Finset V) : Matrix V V ℂ :=
  1 - spectralLimiting Fα F

/-- Definitional expansion of `spectralLimitingCompl`. -/
theorem spectralLimitingCompl_def {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) :
    spectralLimitingCompl Fα F = 1 - spectralLimiting Fα F := by
  rw [spectralLimitingCompl]

/-- `spectralLimitingCompl Fα F` equals `F^{-α} (I - Σ_F) F^α`. -/
theorem spectralLimitingCompl_eq {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (F : Finset V) :
    spectralLimitingCompl Fα F =
      (Fα : Matrix V V ℂ)ᴴ * (1 - vertexLimiting F) * (Fα : Matrix V V ℂ) := by
  have hFhF : (Fα : Matrix V V ℂ)ᴴ * (Fα : Matrix V V ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Fα.2
  rw [spectralLimitingCompl_def, spectralLimiting_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hFhF]

/-- `vertexLimiting S` is Hermitian. -/
theorem isHermitian_vertexLimiting {V : Type*} [DecidableEq V] (S : Finset V) :
    (vertexLimiting S).IsHermitian := by
  rw [vertexLimiting_def, isHermitian_diagonal_iff]
  intro i
  by_cases hi : i ∈ S <;> simp [hi]

/-- `vertexLimiting S` is idempotent. -/
@[simp]
theorem vertexLimiting_mul_self {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    vertexLimiting S * vertexLimiting S = vertexLimiting S := by
  rw [vertexLimiting_def, diagonal_mul_diagonal]
  congr 1
  ext v
  by_cases hv : v ∈ S <;> simp [hv]

/-- `vertexLimitingCompl S` is Hermitian. -/
theorem isHermitian_vertexLimitingCompl {V : Type*} [DecidableEq V] (S : Finset V) :
    (vertexLimitingCompl S).IsHermitian := by
  rw [vertexLimitingCompl_def]
  exact isHermitian_one.sub (isHermitian_vertexLimiting S)

/-- `vertexLimitingCompl S` is idempotent. -/
@[simp]
theorem vertexLimitingCompl_mul_self {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    vertexLimitingCompl S * vertexLimitingCompl S = vertexLimitingCompl S := by
  rw [vertexLimitingCompl_eq_vertexLimiting_sdiff, vertexLimiting_mul_self]

/-- `spectralLimiting Fα F` is Hermitian. -/
theorem isHermitian_spectralLimiting {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) :
    (spectralLimiting Fα F).IsHermitian := by
  rw [Matrix.IsHermitian, spectralLimiting_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, (isHermitian_vertexLimiting F).eq, Matrix.mul_assoc]

/-- `spectralLimiting Fα F` is idempotent. -/
@[simp]
theorem spectralLimiting_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) :
    spectralLimiting Fα F * spectralLimiting Fα F = spectralLimiting Fα F := by
  have hFFh : (Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Fα.2
  calc
    spectralLimiting Fα F * spectralLimiting Fα F
        = (Fα : Matrix V V ℂ)ᴴ * vertexLimiting F *
            ((Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ) *
            vertexLimiting F * (Fα : Matrix V V ℂ) := by
          simp only [spectralLimiting_def, Matrix.mul_assoc]
    _ = (Fα : Matrix V V ℂ)ᴴ * (vertexLimiting F * vertexLimiting F) *
          (Fα : Matrix V V ℂ) := by
          rw [hFFh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = spectralLimiting Fα F := by rw [vertexLimiting_mul_self, spectralLimiting_def]

/-- `spectralLimitingCompl Fα F` is Hermitian. -/
theorem isHermitian_spectralLimitingCompl {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) :
    (spectralLimitingCompl Fα F).IsHermitian := by
  rw [spectralLimitingCompl_def]
  exact isHermitian_one.sub (isHermitian_spectralLimiting Fα F)

/-- `spectralLimitingCompl Fα F` is idempotent. -/
@[simp]
theorem spectralLimitingCompl_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) :
    spectralLimitingCompl Fα F * spectralLimitingCompl Fα F = spectralLimitingCompl Fα F := by
  simp only [spectralLimitingCompl_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, spectralLimiting_mul_self]
  abel

/-- Any Hermitian idempotent matrix `P` is a contraction on `EuclideanSpace ℂ V`:
`‖P.toEuclideanLin x‖ ≤ ‖x‖`. -/
theorem norm_toEuclideanLin_le_of_isHermitian_idempotent {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℂ} (hH : P.IsHermitian) (hidem : P * P = P) (x : EuclideanSpace ℂ V) :
    ‖P.toEuclideanLin x‖ ≤ ‖x‖ := by
  have hsq : ‖P.toEuclideanLin x‖ ^ 2 = RCLike.re ⟪x, P.toEuclideanLin x⟫_ℂ := by
    have hinner : ⟪P.toEuclideanLin x, P.toEuclideanLin x⟫_ℂ = ⟪x, P.toEuclideanLin x⟫_ℂ := by
      calc
        ⟪P.toEuclideanLin x, P.toEuclideanLin x⟫_ℂ
            = ⟪P.toEuclideanLin x, (1 : Matrix V V ℂ).toEuclideanLin (P.toEuclideanLin x)⟫_ℂ := by
              rw [Matrix.toLpLin_one]; rfl
        _ = ⟪x, (Pᴴ * 1 * P).toEuclideanLin x⟫_ℂ :=
              Matrix.inner_toEuclideanLin_toEuclideanLin P (1 : Matrix V V ℂ) x
        _ = ⟪x, P.toEuclideanLin x⟫_ℂ := by
              rw [Matrix.mul_one, hH.eq, hidem]
    simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re hinner
  have hnorm_sq : ‖P.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ * ‖P.toEuclideanLin x‖ := by
    rw [hsq]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hPx : ‖P.toEuclideanLin x‖ = 0
  · rw [hPx]; exact norm_nonneg x
  · have hpos : 0 < ‖P.toEuclideanLin x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hPx)
    nlinarith

/-- Any Hermitian idempotent matrix `P` has `L²` operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_isHermitian_idempotent {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℂ} (hH : P.IsHermitian) (hidem : P * P = P) : ‖P‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa only [one_mul, Matrix.toEuclideanCLM_apply] using
    norm_toEuclideanLin_le_of_isHermitian_idempotent hH hidem x

/-- For a Hermitian idempotent matrix `P`, `‖P.toEuclideanLin x‖ = ‖x‖ ↔ P.toEuclideanLin x = x`.
-/
theorem norm_toEuclideanLin_eq_iff_of_isHermitian_idempotent {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℂ} (hH : P.IsHermitian) (hidem : P * P = P) (x : EuclideanSpace ℂ V) :
    ‖P.toEuclideanLin x‖ = ‖x‖ ↔ P.toEuclideanLin x = x := by
  refine ⟨fun hnorm ↦ ?_, fun hfix ↦ by rw [hfix]⟩
  have hinner : ⟪P.toEuclideanLin x, x⟫_ℂ = ⟪P.toEuclideanLin x, P.toEuclideanLin x⟫_ℂ := by
    calc
      ⟪P.toEuclideanLin x, x⟫_ℂ
          = ⟪x, P.toEuclideanLin x⟫_ℂ := by
            have hadj := (ContinuousLinearMap.adjoint_inner_right
              (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) P) x x).symm
            rw [Matrix.adjoint_toEuclideanCLM, hH.eq, Matrix.toEuclideanCLM_apply] at hadj
            exact hadj
      _ = ⟪x, (Pᴴ * 1 * P).toEuclideanLin x⟫_ℂ := by
            rw [Matrix.mul_one, hH.eq, hidem]
      _ = ⟪P.toEuclideanLin x, (1 : Matrix V V ℂ).toEuclideanLin (P.toEuclideanLin x)⟫_ℂ :=
            (Matrix.inner_toEuclideanLin_toEuclideanLin P (1 : Matrix V V ℂ) x).symm
      _ = ⟪P.toEuclideanLin x, P.toEuclideanLin x⟫_ℂ := by
            rw [Matrix.toLpLin_one]; rfl
  have hdiff : ‖P.toEuclideanLin x - x‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hinner, inner_self_eq_norm_sq, hnorm]
    ring
  have hzero : P.toEuclideanLin x - x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  exact sub_eq_zero.mp hzero

/-- `vertexLimiting S` has `L²` operator norm at most `1`. -/
theorem l2_opNorm_vertexLimiting_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : ‖vertexLimiting S‖ ≤ 1 :=
  l2_opNorm_le_one_of_isHermitian_idempotent (isHermitian_vertexLimiting S)
    (vertexLimiting_mul_self S)

/-- `vertexLimitingCompl S` has `L²` operator norm at most `1`. -/
theorem l2_opNorm_vertexLimitingCompl_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : ‖vertexLimitingCompl S‖ ≤ 1 :=
  l2_opNorm_le_one_of_isHermitian_idempotent (isHermitian_vertexLimitingCompl S)
    (vertexLimitingCompl_mul_self S)

/-- `spectralLimiting Fα F` has `L²` operator norm at most `1`. -/
theorem l2_opNorm_spectralLimiting_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) : ‖spectralLimiting Fα F‖ ≤ 1 :=
  l2_opNorm_le_one_of_isHermitian_idempotent (isHermitian_spectralLimiting Fα F)
    (spectralLimiting_mul_self Fα F)

/-- `spectralLimitingCompl Fα F` has `L²` operator norm at most `1`. -/
theorem l2_opNorm_spectralLimitingCompl_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) : ‖spectralLimitingCompl Fα F‖ ≤ 1 :=
  l2_opNorm_le_one_of_isHermitian_idempotent (isHermitian_spectralLimitingCompl Fα F)
    (spectralLimitingCompl_mul_self Fα F)

/-- Complementary decomposition `D_S + D̄_S = 1`. -/
@[simp]
theorem vertexLimiting_add_vertexLimitingCompl {V : Type*} [DecidableEq V] (S : Finset V) :
    vertexLimiting S + vertexLimitingCompl S = 1 := by
  rw [vertexLimitingCompl_def, add_sub_cancel]

/-- Orthogonality `D_S * D̄_S = 0`. -/
@[simp]
theorem vertexLimiting_mul_vertexLimitingCompl {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : vertexLimiting S * vertexLimitingCompl S = 0 := by
  rw [vertexLimitingCompl_def, Matrix.mul_sub, Matrix.mul_one, vertexLimiting_mul_self, sub_self]

/-- Orthogonality `D̄_S * D_S = 0`. -/
@[simp]
theorem vertexLimitingCompl_mul_vertexLimiting {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : vertexLimitingCompl S * vertexLimiting S = 0 := by
  rw [vertexLimitingCompl_def, Matrix.sub_mul, Matrix.one_mul, vertexLimiting_mul_self, sub_self]

/-- Complementary decomposition `B_F^α + B̄_F^α = 1`. -/
@[simp]
theorem spectralLimiting_add_spectralLimitingCompl {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) :
    spectralLimiting Fα F + spectralLimitingCompl Fα F = 1 := by
  rw [spectralLimitingCompl_def, add_sub_cancel]

/-- Orthogonality `B_F^α * B̄_F^α = 0`. -/
@[simp]
theorem spectralLimiting_mul_spectralLimitingCompl {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) :
    spectralLimiting Fα F * spectralLimitingCompl Fα F = 0 := by
  rw [spectralLimitingCompl_def, Matrix.mul_sub, Matrix.mul_one, spectralLimiting_mul_self,
    sub_self]

/-- Orthogonality `B̄_F^α * B_F^α = 0`. -/
@[simp]
theorem spectralLimitingCompl_mul_spectralLimiting {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) :
    spectralLimitingCompl Fα F * spectralLimiting Fα F = 0 := by
  rw [spectralLimitingCompl_def, Matrix.sub_mul, Matrix.one_mul, spectralLimiting_mul_self,
    sub_self]

/-- Sampled graph signal formula `D_S *ᵥ (U *ᵥ s) = (D_S * U) *ᵥ s` for a spectral coefficient
vector `s`. -/
theorem sampled_signal_eq_mulVec {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (U : unitaryGroup V ℂ) (s : V → ℂ) :
    vertexLimiting S *ᵥ ((U : Matrix V V ℂ) *ᵥ s) =
      (vertexLimiting S * (U : Matrix V V ℂ)) *ᵥ s := by
  rw [Matrix.mulVec_mulVec]

end Projectors

/-! ### 2. Bandlimited Signals, Fractional Shift, and Localization Operators -/

section SignalsAndLocalization

private lemma toEuclideanLin_ofLp_eq {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℂ)
    (x : EuclideanSpace ℂ V) : (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := rfl

/-- A graph signal `x` is vertex-limited on `S` if `(vertexLimiting S).toEuclideanLin x = x`. -/
def IsVertexLimited {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (x : EuclideanSpace ℂ V) : Prop :=
  (vertexLimiting S).toEuclideanLin x = x

/-- Characterization of `IsVertexLimited`. -/
@[simp]
theorem isVertexLimited_iff {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (x : EuclideanSpace ℂ V) :
    IsVertexLimited S x ↔ (vertexLimiting S).toEuclideanLin x = x := by
  rw [IsVertexLimited]

/-- `IsVertexLimited S x` holds if and only if `x` vanishes outside `S`. -/
theorem isVertexLimited_iff_support {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (x : EuclideanSpace ℂ V) :
    IsVertexLimited S x ↔ ∀ v : V, v ∉ S → x v = 0 := by
  rw [isVertexLimited_iff, PiLp.ext_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v ↦ ?_⟩
  · have hv' := h v
    change ((vertexLimiting S).toEuclideanLin x).ofLp v = x.ofLp v at hv'
    rw [toEuclideanLin_ofLp_eq, vertexLimiting_def] at hv'
    simp only [mulVec_diagonal, hv, ↓reduceIte, zero_mul] at hv'
    exact hv'.symm
  · change ((vertexLimiting S).toEuclideanLin x).ofLp v = x.ofLp v
    rw [toEuclideanLin_ofLp_eq, vertexLimiting_def]
    simp only [mulVec_diagonal]
    by_cases hv : v ∈ S
    · simp [hv]
    · simp [hv, h v hv]

/-- A graph signal `x` is fractional bandlimited on `F` if
`(spectralLimiting Fα F).toEuclideanLin x = x`. -/
def IsFracBandlimited {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (F : Finset V) (x : EuclideanSpace ℂ V) : Prop :=
  (spectralLimiting Fα F).toEuclideanLin x = x

/-- Characterization of `IsFracBandlimited`. -/
@[simp]
theorem isFracBandlimited_iff {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (F : Finset V) (x : EuclideanSpace ℂ V) :
    IsFracBandlimited Fα F x ↔ (spectralLimiting Fα F).toEuclideanLin x = x := by
  rw [IsFracBandlimited]

/-- `IsFracBandlimited Fα F x` holds if and only if the GFRFT spectrum `Fα *ᵥ x` vanishes outside
`F`. -/
theorem isFracBandlimited_iff_spectrum_support {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) (x : EuclideanSpace ℂ V) :
    IsFracBandlimited Fα F x ↔ ∀ k : V, k ∉ F → ((Fα : Matrix V V ℂ) *ᵥ x.ofLp) k = 0 := by
  rw [isFracBandlimited_iff, spectralLimiting_def]
  have hFFh : (Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Fα.2
  have hFhF : (Fα : Matrix V V ℂ)ᴴ * (Fα : Matrix V V ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Fα.2
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ?_⟩
  · have hmul : vertexLimiting F *ᵥ ((Fα : Matrix V V ℂ) *ᵥ x.ofLp) =
        (Fα : Matrix V V ℂ) *ᵥ x.ofLp := by
      have hx := congrArg (fun y : EuclideanSpace ℂ V ↦ (Fα : Matrix V V ℂ) *ᵥ y.ofLp) h
      change (Fα : Matrix V V ℂ) *ᵥ
          (((Fα : Matrix V V ℂ)ᴴ * vertexLimiting F * (Fα : Matrix V V ℂ)) *ᵥ x.ofLp) =
          (Fα : Matrix V V ℂ) *ᵥ x.ofLp at hx
      simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hFFh, Matrix.one_mul] using hx
    have hvk := congrFun hmul k
    rw [vertexLimiting_def, mulVec_diagonal] at hvk
    simp only [hk, ↓reduceIte, zero_mul] at hvk
    exact hvk.symm
  · have hdiag : vertexLimiting F *ᵥ ((Fα : Matrix V V ℂ) *ᵥ x.ofLp) =
        (Fα : Matrix V V ℂ) *ᵥ x.ofLp := by
      ext k
      rw [vertexLimiting_def, mulVec_diagonal]
      by_cases hk : k ∈ F
      · simp [hk]
      · simp [hk, h k hk]
    apply PiLp.ext
    intro k
    change (((Fα : Matrix V V ℂ)ᴴ * vertexLimiting F * (Fα : Matrix V V ℂ)) *ᵥ x.ofLp) k =
      x.ofLp k
    have hfull :
        ((Fα : Matrix V V ℂ)ᴴ * vertexLimiting F * (Fα : Matrix V V ℂ)) *ᵥ x.ofLp = x.ofLp := by
      calc
        ((Fα : Matrix V V ℂ)ᴴ * vertexLimiting F * (Fα : Matrix V V ℂ)) *ᵥ x.ofLp
            = (Fα : Matrix V V ℂ)ᴴ *ᵥ (vertexLimiting F *ᵥ ((Fα : Matrix V V ℂ) *ᵥ x.ofLp)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (Fα : Matrix V V ℂ)ᴴ *ᵥ ((Fα : Matrix V V ℂ) *ᵥ x.ofLp) := by rw [hdiag]
        _ = ((Fα : Matrix V V ℂ)ᴴ * (Fα : Matrix V V ℂ)) *ᵥ x.ofLp := by
              rw [Matrix.mulVec_mulVec]
        _ = x.ofLp := by rw [hFhF, Matrix.one_mulVec]
    exact congrFun hfull k

/-- A graph signal `x` is bandwidth-limited with bound `k < Fintype.card V` if its GFRFT spectrum
`Fα *ᵥ x` has strictly fewer than `k` nonzero entries (Definition 1). -/
def IsBandwidthLimited {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ) (k : ℕ)
    (x : EuclideanSpace ℂ V) : Prop :=
  k < Fintype.card V ∧ Nat.card {i : V // ((Fα : Matrix V V ℂ) *ᵥ x.ofLp) i ≠ 0} < k

/-- Characterization of `IsBandwidthLimited`. -/
@[simp]
theorem isBandwidthLimited_iff {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (k : ℕ) (x : EuclideanSpace ℂ V) :
    IsBandwidthLimited Fα k x ↔
      k < Fintype.card V ∧ Nat.card {i : V // ((Fα : Matrix V V ℂ) *ᵥ x.ofLp) i ≠ 0} < k := by
  rw [IsBandwidthLimited]

/-- Every signal satisfying `IsFracBandlimited Fα F x` has at most `F.card` nonzero entries in its
GFRFT spectrum. -/
theorem card_spectrum_support_le_of_isFracBandlimited {V : Type*} [Fintype V] [DecidableEq V]
    {Fα : unitaryGroup V ℂ} {F : Finset V} {x : EuclideanSpace ℂ V}
    (hx : IsFracBandlimited Fα F x) :
    Nat.card {i : V // ((Fα : Matrix V V ℂ) *ᵥ x.ofLp) i ≠ 0} ≤ F.card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe F]
  refine Fintype.card_le_of_injective
    (fun i ↦ ⟨i.1, by
      by_contra hnot
      exact i.2 ((isFracBandlimited_iff_spectrum_support Fα F x).mp hx i.1 hnot)⟩)
    (fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : F → V) hab))

/-- Any `IsFracBandlimited Fα F x` signal satisfies `IsBandwidthLimited Fα (F.card + 1) x`
whenever `F.card + 1 < Fintype.card V`. -/
theorem isBandwidthLimited_succ_of_isFracBandlimited {V : Type*} [Fintype V] [DecidableEq V]
    {Fα : unitaryGroup V ℂ} {F : Finset V} {x : EuclideanSpace ℂ V}
    (hcard : F.card + 1 < Fintype.card V) (hx : IsFracBandlimited Fα F x) :
    IsBandwidthLimited Fα (F.card + 1) x :=
  ⟨hcard, Nat.lt_succ_of_le (card_spectrum_support_le_of_isFracBandlimited hx)⟩

/-- Spectral filtering action `x = (U * diag(w) * Uᴴ) *ᵥ y` in the GFT domain. -/
def gftSpectralFilter {V : Type*} [Fintype V] [DecidableEq V] (U : unitaryGroup V ℂ)
    (w : V → ℝ) (y : EuclideanSpace ℂ V) : EuclideanSpace ℂ V :=
  ((U : Matrix V V ℂ) * diagonal (fun i ↦ (w i : ℂ)) * (U : Matrix V V ℂ)ᴴ).toEuclideanLin y

/-- Pointwise evaluation of `gftSpectralFilter`. -/
@[simp]
theorem gftSpectralFilter_ofLp {V : Type*} [Fintype V] [DecidableEq V] (U : unitaryGroup V ℂ)
    (w : V → ℝ) (y : EuclideanSpace ℂ V) :
    (gftSpectralFilter U w y).ofLp =
      ((U : Matrix V V ℂ) * diagonal (fun i ↦ (w i : ℂ)) * (U : Matrix V V ℂ)ᴴ) *ᵥ y.ofLp := by
  rw [gftSpectralFilter]; rfl

/-- Graph fractional shift operator `S^α = F^{-α} * diag(δ^α) * F^α` for eigenvalues `δ : V → ℝ`
and fractional order `α : ℝ`. -/
def fracShiftMatrix {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (δ : V → ℝ) (α : ℝ) : Matrix V V ℂ :=
  (Fα : Matrix V V ℂ)ᴴ * diagonal (fun i ↦ ((δ i ^ α : ℝ) : ℂ)) * (Fα : Matrix V V ℂ)

/-- Definitional expansion of `fracShiftMatrix`. -/
theorem fracShiftMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (δ : V → ℝ) (α : ℝ) :
    fracShiftMatrix Fα δ α =
      (Fα : Matrix V V ℂ)ᴴ * diagonal (fun i ↦ ((δ i ^ α : ℝ) : ℂ)) * (Fα : Matrix V V ℂ) := by
  rw [fracShiftMatrix]

/-- Graph fractional localization operator `T^α = F^{-α} * diag(w) * F^α` with real spectral kernel
weights `w : V → ℝ`. -/
def fracLocalizationMatrix {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (w : V → ℝ) : Matrix V V ℂ :=
  (Fα : Matrix V V ℂ)ᴴ * diagonal (fun i ↦ (w i : ℂ)) * (Fα : Matrix V V ℂ)

/-- Definitional expansion of `fracLocalizationMatrix`. -/
theorem fracLocalizationMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) :
    fracLocalizationMatrix Fα w =
      (Fα : Matrix V V ℂ)ᴴ * diagonal (fun i ↦ (w i : ℂ)) * (Fα : Matrix V V ℂ) := by
  rw [fracLocalizationMatrix]

/-- Classical GFT localization operator `T = √N • (U * diag(w) * Uᴴ)`. -/
def gftLocalizationMatrix {V : Type*} [Fintype V] [DecidableEq V] (U : unitaryGroup V ℂ)
    (w : V → ℝ) : Matrix V V ℂ :=
  (Real.sqrt (Fintype.card V : ℝ) : ℂ) •
    ((U : Matrix V V ℂ) * diagonal (fun i ↦ (w i : ℂ)) * (U : Matrix V V ℂ)ᴴ)

/-- Definitional expansion of `gftLocalizationMatrix`. -/
theorem gftLocalizationMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (U : unitaryGroup V ℂ)
    (w : V → ℝ) :
    gftLocalizationMatrix U w =
      (Real.sqrt (Fintype.card V : ℝ) : ℂ) •
        ((U : Matrix V V ℂ) * diagonal (fun i ↦ (w i : ℂ)) * (U : Matrix V V ℂ)ᴴ) := by
  rw [gftLocalizationMatrix]

/-- Entrywise expansion of `gftLocalizationMatrix`:
`T(n, i) = √N * ∑ l, w l * star (U i l) * U n l`. -/
theorem gftLocalizationMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] (U : unitaryGroup V ℂ)
    (w : V → ℝ) (n i : V) :
    gftLocalizationMatrix U w n i =
      (Real.sqrt (Fintype.card V : ℝ) : ℂ) *
        ∑ l : V, (w l : ℂ) * star ((U : Matrix V V ℂ) i l) * (U : Matrix V V ℂ) n l := by
  rw [gftLocalizationMatrix_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply, diagonal_apply,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single l]
  · simp only [↓reduceIte]; ring
  · intro m _ hml; simp [Ne.symm hml]
  · intro hl; exact (hl (Finset.mem_univ _)).elim

/-- `gftLocalizationMatrix U w` is Hermitian for any real spectral weights `w : V → ℝ`. -/
theorem isHermitian_gftLocalizationMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (U : unitaryGroup V ℂ) (w : V → ℝ) :
    (gftLocalizationMatrix U w).IsHermitian := by
  have hdiag : (diagonal (fun i : V ↦ (w i : ℂ))).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  rw [Matrix.IsHermitian, gftLocalizationMatrix_def, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, hdiag.eq, Matrix.mul_assoc]
  simp only [RCLike.star_def, Complex.conj_ofReal]

/-- Entrywise expansion of `fracLocalizationMatrix`:
`T^α(n, i) = ∑ l, w l * star (Fα l n) * Fα l i`. -/
theorem fracLocalizationMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) (n i : V) :
    fracLocalizationMatrix Fα w n i =
      ∑ l : V, (w l : ℂ) * star ((Fα : Matrix V V ℂ) l n) * (Fα : Matrix V V ℂ) l i := by
  rw [fracLocalizationMatrix_def]
  simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single l]
  · simp only [↓reduceIte]; ring
  · intro m _ hml; simp [Ne.symm hml]
  · intro hl; exact (hl (Finset.mem_univ _)).elim

/-- `fracLocalizationMatrix Fα w` is Hermitian for any real spectral weights `w : V → ℝ`. -/
theorem isHermitian_fracLocalizationMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) :
    (fracLocalizationMatrix Fα w).IsHermitian := by
  have hdiag : (diagonal (fun i : V ↦ (w i : ℂ))).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  rw [Matrix.IsHermitian, fracLocalizationMatrix_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hdiag.eq, Matrix.mul_assoc]

/-- `fracShiftMatrix Fα δ α` is Hermitian for any real `δ` and `α`. -/
theorem isHermitian_fracShiftMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) :
    (fracShiftMatrix Fα δ α).IsHermitian := by
  rw [fracShiftMatrix_def]
  exact isHermitian_fracLocalizationMatrix Fα (fun i ↦ δ i ^ α)

/-- `fracLocalizationMatrix Fα w` is positive semidefinite when `∀ i, 0 ≤ w i`. -/
theorem posSemidef_fracLocalizationMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) {w : V → ℝ} (hw : ∀ i : V, 0 ≤ w i) :
    (fracLocalizationMatrix Fα w).PosSemidef := by
  rw [fracLocalizationMatrix_def]
  have hd : (diagonal (fun i : V ↦ (w i : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hw i
  simpa only [conjTranspose_conjTranspose] using hd.conjTranspose_mul_mul_same (Fα : Matrix V V ℂ)

/-- Multiplication law `T^α(w₁) * T^α(w₂) = T^α(w₁ * w₂)`. -/
theorem fracLocalizationMatrix_mul {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w₁ w₂ : V → ℝ) :
    fracLocalizationMatrix Fα w₁ * fracLocalizationMatrix Fα w₂ =
      fracLocalizationMatrix Fα (fun i ↦ w₁ i * w₂ i) := by
  have hFFh : (Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Fα.2
  calc
    fracLocalizationMatrix Fα w₁ * fracLocalizationMatrix Fα w₂
        = (Fα : Matrix V V ℂ)ᴴ * diagonal (fun i ↦ (w₁ i : ℂ)) *
            ((Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ) *
            diagonal (fun i ↦ (w₂ i : ℂ)) * (Fα : Matrix V V ℂ) := by
          simp only [fracLocalizationMatrix_def, Matrix.mul_assoc]
    _ = (Fα : Matrix V V ℂ)ᴴ *
          (diagonal (fun i ↦ (w₁ i : ℂ)) * diagonal (fun i ↦ (w₂ i : ℂ))) *
          (Fα : Matrix V V ℂ) := by
          rw [hFFh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = fracLocalizationMatrix Fα (fun i ↦ w₁ i * w₂ i) := by
          rw [diagonal_mul_diagonal, fracLocalizationMatrix_def]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [diagonal_apply_ne _ hij]

/-- Spectral square root `(T^α)^{1/2} = F^{-α} * diag(√w) * F^α` of a fractional localization
operator. -/
def fracLocalizationSqrt {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (w : V → ℝ) : Matrix V V ℂ :=
  fracLocalizationMatrix Fα (fun i ↦ Real.sqrt (w i))

/-- Definitional expansion of `fracLocalizationSqrt`. -/
theorem fracLocalizationSqrt_def {V : Type*} [Fintype V] [DecidableEq V] (Fα : unitaryGroup V ℂ)
    (w : V → ℝ) :
    fracLocalizationSqrt Fα w = fracLocalizationMatrix Fα (fun i ↦ Real.sqrt (w i)) := by
  rw [fracLocalizationSqrt]

/-- `fracLocalizationSqrt Fα w` is Hermitian. -/
theorem isHermitian_fracLocalizationSqrt {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) :
    (fracLocalizationSqrt Fα w).IsHermitian := by
  rw [fracLocalizationSqrt_def]
  exact isHermitian_fracLocalizationMatrix Fα _

/-- `fracLocalizationSqrt Fα w` is positive semidefinite. -/
theorem posSemidef_fracLocalizationSqrt {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) :
    (fracLocalizationSqrt Fα w).PosSemidef := by
  rw [fracLocalizationSqrt_def]
  exact posSemidef_fracLocalizationMatrix Fα (fun i ↦ Real.sqrt_nonneg (w i))

/-- Square-root identity `(T^α)^{1/2} * (T^α)^{1/2} = T^α` when `∀ i, 0 ≤ w i`. -/
theorem fracLocalizationSqrt_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) {w : V → ℝ} (hw : ∀ i : V, 0 ≤ w i) :
    fracLocalizationSqrt Fα w * fracLocalizationSqrt Fα w = fracLocalizationMatrix Fα w := by
  rw [fracLocalizationSqrt_def, fracLocalizationMatrix_mul]
  congr 1
  ext i
  exact Real.mul_self_sqrt (hw i)

/-- Indicator weights `w = 1_F` turn `fracLocalizationMatrix Fα w` into `spectralLimiting Fα F`. -/
theorem fracLocalizationMatrix_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) :
    fracLocalizationMatrix Fα (fun i ↦ if i ∈ F then 1 else 0) = spectralLimiting Fα F := by
  rw [fracLocalizationMatrix_def, spectralLimiting_def, vertexLimiting_def]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ F <;> simp [hi]
  · simp [diagonal_apply_ne _ hij]

/-- Indicator weights `w = 1_F` turn `fracLocalizationSqrt Fα w` into `spectralLimiting Fα F`. -/
theorem fracLocalizationSqrt_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (F : Finset V) :
    fracLocalizationSqrt Fα (fun i ↦ if i ∈ F then 1 else 0) = spectralLimiting Fα F := by
  rw [fracLocalizationSqrt_def, ← fracLocalizationMatrix_indicator]
  congr 1
  ext i
  by_cases hi : i ∈ F <;> simp [hi]

/-- Power weights `fun i ↦ δ i ^ α` turn `fracLocalizationMatrix` into `fracShiftMatrix`. -/
theorem fracLocalizationMatrix_rpow {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) :
    fracLocalizationMatrix Fα (fun i ↦ δ i ^ α) = fracShiftMatrix Fα δ α := by
  rw [fracLocalizationMatrix_def, fracShiftMatrix_def]

end SignalsAndLocalization

end Papers.arxiv_2605_26180
