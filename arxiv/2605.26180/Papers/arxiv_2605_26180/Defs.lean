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

public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Matrix.Normal

/-!
# Graph Shift Operators and Graph Fractional Fourier Transform

Foundational definitions and properties from Section 2.1–2.2 of *Graph Fractional Fourier
Transform: A Unified and Efficient Sampling Theory* (`arXiv:2605.26180v1`) under standard Lean
axioms:

1. **Weighted graphs, Laplacians, and Hermitian shift operators**: Using the canonical
   `SimpleGraph.WeightedGraph` carrier, `weightedDegree` and `weightedDegreeMatrix` express the
   unnormalized Laplacian as `L = D^{deg} - W` (`weightedLaplacian_eq_sub`), complexification
   preserves Hermitian positive semidefiniteness (`isHermitian_laplacian_map`,
   `posSemidef_laplacian_map`), and `shiftGftUnitary` realizes the unitary Graph Fourier Transform
   `F = Uᴴ = U⁻¹` (`shift_eq_conj_shiftGftUnitary`, `gftSignal`, `igftSignal`).
2. **Graph Fractional Fourier Transform (GFRFT)**: Unitary spectral diagonalization
   `exists_unitary_spectralDecomp` (`F = Q * diag(λ) * Qᴴ` with `‖λ i‖ = 1`), fractional powers
   `gfrftMatrix`, `gfrftUnitary`, and `canonicalGfrft`, unitarity, conjugate-transpose inversion,
   index additivity (`gfrftUnitary_add`, `canonicalGfrft_add`), identity at `α = 0`, and recovery
   of the GFT at `α = 1`, together with `gfrftSignal` and `igfrftSignal`.

## Main declarations

* `weightedDegree`, `weightedDegreeMatrix`, `weightedLaplacian_eq_sub`,
  `isHermitian_laplacian_map`, `posSemidef_laplacian_map`.
* `shiftGftUnitary`, `shift_eq_conj_shiftGftUnitary`, `shiftGftUnitary_eq_inv`,
  `gftSignal`, `igftSignal`, `igftSignal_gftSignal`.
* `exists_unitary_spectralDecomp`, `gfrftMatrix`, `gfrftUnitary`, `canonicalGfrft`,
  `gfrftUnitary_zero`, `coe_gfrftUnitary_one`, `gfrftUnitary_add`, `gfrftUnitary_neg`,
  `canonicalGfrft_zero`, `canonicalGfrft_one`, `canonicalGfrft_add`, `canonicalGfrft_neg`,
  `gfrftSignal`, `igfrftSignal`, `igfrftSignal_gfrftSignal`.

## Source correspondence

* `elsarticle-template.tex`: Section 2.1–2.2, Equations `\eqref{shift}`,
  `\eqref{GFT}`, `\eqref{GFRFT}`, `\eqref{IGFRFT}`, and Remark (lines 174–176).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Matrix SimpleGraph PaperLib.SimpleGraph
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2605_26180

/-! ### 1. Weighted Graphs, Graph Laplacians, and Hermitian Shift Operators -/

section WeightedGraphs

/-- Weighted vertex degree `k_n = ∑ m, W_{m,n}` of a weighted undirected graph `X`. -/
def weightedDegree {V : Type*} [Fintype V] (X : WeightedGraph V) (n : V) : ℝ :=
  ∑ m : V, X.weight m n

/-- Definitional expansion of `weightedDegree`. -/
theorem weightedDegree_def {V : Type*} [Fintype V] (X : WeightedGraph V) :
    weightedDegree X = fun n ↦ ∑ m : V, X.weight m n := by
  ext n
  rw [weightedDegree]

/-- Pointwise evaluation of `weightedDegree`. -/
@[simp]
theorem weightedDegree_apply {V : Type*} [Fintype V] (X : WeightedGraph V) (n : V) :
    weightedDegree X n = ∑ m : V, X.weight m n := by
  rw [weightedDegree]

/-- Diagonal weighted degree matrix `D^{deg} = diag(k_0, ..., k_{N-1})` of `X`. -/
def weightedDegreeMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (X : WeightedGraph V) : Matrix V V ℝ :=
  diagonal (weightedDegree X)

/-- Definitional expansion of `weightedDegreeMatrix`. -/
theorem weightedDegreeMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (X : WeightedGraph V) : weightedDegreeMatrix X = diagonal (weightedDegree X) := by
  rw [weightedDegreeMatrix]

/-- Entrywise evaluation of `weightedDegreeMatrix`. -/
@[simp]
theorem weightedDegreeMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (X : WeightedGraph V) (u v : V) :
    weightedDegreeMatrix X u v = if u = v then weightedDegree X u else 0 := by
  simp [weightedDegreeMatrix, diagonal_apply]

/-- Decomposition `L = D^{deg} - W` for the canonical weighted graph Laplacian `X.laplacian`. -/
theorem weightedLaplacian_eq_sub {V : Type*} [Fintype V] [DecidableEq V]
    (X : WeightedGraph V) :
    X.laplacian = weightedDegreeMatrix X - X.weightMatrix := by
  rw [X.laplacian_def, Matrix.outLaplacian_def, weightedDegreeMatrix_def]
  congr 1
  ext n m
  by_cases hnm : n = m
  · subst hnm
    simp only [diagonal_apply_eq, Matrix.outWeight_def, WeightedGraph.weightMatrix_apply,
      weightedDegree_apply]
    refine Finset.sum_congr rfl fun u _ ↦ X.weight_symm n u
  · simp [diagonal_apply_ne _ hnm]

/-- Complexified Laplacian `(X.laplacian).map Complex.ofReal` of a weighted graph is Hermitian. -/
theorem isHermitian_laplacian_map {V : Type*} [Fintype V] (X : WeightedGraph V) :
    (X.laplacian.map Complex.ofReal).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, map_apply, RCLike.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (X.isSymm_laplacian.apply u v)

/-- Complexified Laplacian `(X.laplacian).map Complex.ofReal` of a weighted graph is positive
semidefinite. -/
theorem posSemidef_laplacian_map {V : Type*} [Fintype V]
    (X : WeightedGraph V) : (X.laplacian.map Complex.ofReal).PosSemidef := by
  classical
  have hfac : X.laplacian.map Complex.ofReal =
      (X.incidenceMatrix.map Complex.ofReal) * (X.incidenceMatrix.map Complex.ofReal)ᴴ := by
    rw [← X.incidenceMatrix_mul_transpose]
    ext u v
    simp only [Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply, transpose_apply,
      RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hfac]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Unitary Graph Fourier Transform matrix `F = Uᴴ` associated to a Hermitian shift operator `S`. -/
def shiftGftUnitary {V : Type*} [Fintype V] [DecidableEq V] {S : Matrix V V ℂ}
    (hS : S.IsHermitian) : unitaryGroup V ℂ :=
  star hS.eigenvectorUnitary

/-- Definitional expansion of `shiftGftUnitary`. -/
theorem shiftGftUnitary_def {V : Type*} [Fintype V] [DecidableEq V] {S : Matrix V V ℂ}
    (hS : S.IsHermitian) : shiftGftUnitary hS = star hS.eigenvectorUnitary := by
  rw [shiftGftUnitary]

/-- For a Hermitian shift operator `S`, the unitary GFT satisfies `F = U⁻¹ = Uᴴ`. -/
theorem shiftGftUnitary_eq_inv {V : Type*} [Fintype V] [DecidableEq V] {S : Matrix V V ℂ}
    (hS : S.IsHermitian) : shiftGftUnitary hS = (hS.eigenvectorUnitary)⁻¹ := by
  rw [shiftGftUnitary_def]
  exact eq_inv_of_mul_eq_one_left (Unitary.star_mul_self _)

/-- Spectral factorization `S = Fᴴ * diag(δ) * F = U * diag(δ) * Uᴴ` of a Hermitian shift operator.
-/
theorem shift_eq_conj_shiftGftUnitary {V : Type*} [Fintype V] [DecidableEq V] {S : Matrix V V ℂ}
    (hS : S.IsHermitian) :
    S = (shiftGftUnitary hS : Matrix V V ℂ)ᴴ * diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) *
      (shiftGftUnitary hS : Matrix V V ℂ) := by
  have hspec := hS.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [shiftGftUnitary_def]
  simpa [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Function.comp_def] using hspec

/-- Graph Fourier Transform `x̂ = F *ᵥ x` of a graph signal `x : EuclideanSpace ℂ V` with respect to
a unitary GFT matrix `F`. -/
def gftSignal {V : Type*} [Fintype V] [DecidableEq V] (F : unitaryGroup V ℂ)
    (x : EuclideanSpace ℂ V) : EuclideanSpace ℂ V :=
  (F : Matrix V V ℂ).toEuclideanLin x

/-- Pointwise evaluation of `gftSignal`. -/
@[simp]
theorem gftSignal_ofLp {V : Type*} [Fintype V] [DecidableEq V] (F : unitaryGroup V ℂ)
    (x : EuclideanSpace ℂ V) :
    (gftSignal F x).ofLp = (F : Matrix V V ℂ) *ᵥ x.ofLp := by
  rw [gftSignal]; rfl

/-- Inverse Graph Fourier Transform `x = Fᴴ *ᵥ x̂ = U *ᵥ x̂` of spectral coefficients `x̂`. -/
def igftSignal {V : Type*} [Fintype V] [DecidableEq V] (F : unitaryGroup V ℂ)
    (xHat : EuclideanSpace ℂ V) : EuclideanSpace ℂ V :=
  (F : Matrix V V ℂ)ᴴ.toEuclideanLin xHat

/-- Pointwise evaluation of `igftSignal`. -/
@[simp]
theorem igftSignal_ofLp {V : Type*} [Fintype V] [DecidableEq V] (F : unitaryGroup V ℂ)
    (xHat : EuclideanSpace ℂ V) :
    (igftSignal F xHat).ofLp = (F : Matrix V V ℂ)ᴴ *ᵥ xHat.ofLp := by
  rw [igftSignal]; rfl

/-- Exact inversion `igftSignal F (gftSignal F x) = x` for any unitary GFT matrix `F`. -/
@[simp]
theorem igftSignal_gftSignal {V : Type*} [Fintype V] [DecidableEq V] (F : unitaryGroup V ℂ)
    (x : EuclideanSpace ℂ V) : igftSignal F (gftSignal F x) = x := by
  have hFhF : (F : Matrix V V ℂ)ᴴ * (F : Matrix V V ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp F.2
  apply PiLp.ext
  intro v
  change ((F : Matrix V V ℂ)ᴴ *ᵥ ((F : Matrix V V ℂ) *ᵥ x.ofLp)) v = x.ofLp v
  rw [Matrix.mulVec_mulVec, hFhF, Matrix.one_mulVec]

/-- Exact inversion `gftSignal F (igftSignal F xHat) = xHat` for any unitary GFT matrix `F`. -/
@[simp]
theorem gftSignal_igftSignal {V : Type*} [Fintype V] [DecidableEq V] (F : unitaryGroup V ℂ)
    (xHat : EuclideanSpace ℂ V) : gftSignal F (igftSignal F xHat) = xHat := by
  have hFFh : (F : Matrix V V ℂ) * (F : Matrix V V ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp F.2
  apply PiLp.ext
  intro v
  change ((F : Matrix V V ℂ) *ᵥ ((F : Matrix V V ℂ)ᴴ *ᵥ xHat.ofLp)) v = xHat.ofLp v
  rw [Matrix.mulVec_mulVec, hFFh, Matrix.one_mulVec]

end WeightedGraphs

/-! ### 2. Graph Fractional Fourier Transform (GFRFT) -/

section GFRFT

private lemma unitary_isStarNormal {V : Type*} [Fintype V] [DecidableEq V]
    (F : unitaryGroup V ℂ) : IsStarNormal (F : Matrix V V ℂ) :=
  ⟨(Matrix.mem_unitaryGroup_iff'.mp F.2).trans (Matrix.mem_unitaryGroup_iff.mp F.2).symm⟩

/-- Unitary spectral diagonalization of any unitary matrix `F ∈ U(V)`: there exist `Q ∈ U(V)` and
unit-modulus eigenvalues `lam : V → ℂ` (`∀ i, ‖lam i‖ = 1`) such that `F = Q * diag(lam) * Qᴴ`. -/
theorem exists_unitary_spectralDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (F : unitaryGroup V ℂ) :
    ∃ (Q : unitaryGroup V ℂ) (lam : V → ℂ),
      (∀ i : V, ‖lam i‖ = 1) ∧
        (F : Matrix V V ℂ) = (Q : Matrix V V ℂ) * diagonal lam * (Q : Matrix V V ℂ)ᴴ := by
  have : IsStarNormal (F : Matrix V V ℂ) := unitary_isStarNormal F
  obtain ⟨Q, hQmem, lam, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (F : Matrix V V ℂ)
  let Qu : unitaryGroup V ℂ := ⟨Q, hQmem⟩
  have hQmul : (Qu : Matrix V V ℂ) * (Qu : Matrix V V ℂ)ᴴ = 1 := by
    simpa [Qu, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQmem
  have hmulQ : (Qu : Matrix V V ℂ)ᴴ * (Qu : Matrix V V ℂ) = 1 := by
    simpa [Qu, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQmem
  have hF_unit : (F : Matrix V V ℂ)ᴴ * (F : Matrix V V ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp F.2
  have hdiag' : (Qu : Matrix V V ℂ)ᴴ * (F : Matrix V V ℂ) * (Qu : Matrix V V ℂ) =
      diagonal lam := by
    simpa [Qu, Matrix.star_eq_conjTranspose] using hdiag
  have hF_eq : (F : Matrix V V ℂ) =
      (Qu : Matrix V V ℂ) * diagonal lam * (Qu : Matrix V V ℂ)ᴴ := by
    calc
      (F : Matrix V V ℂ)
          = ((Qu : Matrix V V ℂ) * (Qu : Matrix V V ℂ)ᴴ) * (F : Matrix V V ℂ) *
              ((Qu : Matrix V V ℂ) * (Qu : Matrix V V ℂ)ᴴ) := by
            rw [hQmul, Matrix.one_mul, Matrix.mul_one]
      _ = (Qu : Matrix V V ℂ) *
            ((Qu : Matrix V V ℂ)ᴴ * (F : Matrix V V ℂ) * (Qu : Matrix V V ℂ)) *
            (Qu : Matrix V V ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (Qu : Matrix V V ℂ) * diagonal lam * (Qu : Matrix V V ℂ)ᴴ := by rw [hdiag']
  have hdiag_unit : (diagonal lam)ᴴ * diagonal lam = 1 := by
    calc
      (diagonal lam)ᴴ * diagonal lam
          = ((Qu : Matrix V V ℂ)ᴴ * (F : Matrix V V ℂ) * (Qu : Matrix V V ℂ))ᴴ *
              ((Qu : Matrix V V ℂ)ᴴ * (F : Matrix V V ℂ) * (Qu : Matrix V V ℂ)) := by
            rw [hdiag']
      _ = (Qu : Matrix V V ℂ)ᴴ * (F : Matrix V V ℂ)ᴴ *
            ((Qu : Matrix V V ℂ) * (Qu : Matrix V V ℂ)ᴴ) *
            (F : Matrix V V ℂ) * (Qu : Matrix V V ℂ) := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Qu : Matrix V V ℂ)ᴴ * ((F : Matrix V V ℂ)ᴴ * (F : Matrix V V ℂ)) *
            (Qu : Matrix V V ℂ) := by
            rw [hQmul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hF_unit, Matrix.mul_one, hmulQ]
  refine ⟨Qu, lam, fun i ↦ ?_, hF_eq⟩
  have hii := congrArg (fun M : Matrix V V ℂ ↦ M i i) hdiag_unit
  simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, one_apply_eq] at hii
  rw [Finset.sum_eq_single i] at hii
  · simp only [↓reduceIte] at hii
    have hn : ‖star (lam i) * lam i‖ = ‖(1 : ℂ)‖ := congrArg norm hii
    rw [norm_mul, norm_star, norm_one] at hn
    nlinarith [norm_nonneg (lam i)]
  · intro j _ hji
    simp [hji]
  · intro hi; exact (hi (Finset.mem_univ _)).elim

/-- Fractional Graph Fourier Transform matrix `F^α = Q * diag(lam_0^α, ..., lam_{N-1}^α) * Qᴴ` of
real fractional order `α`. -/
def gfrftMatrix {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    (lam : V → ℂ) (α : ℝ) : Matrix V V ℂ :=
  (Q : Matrix V V ℂ) * diagonal (fun i ↦ lam i ^ (α : ℂ)) * (Q : Matrix V V ℂ)ᴴ

/-- Definitional expansion of `gfrftMatrix`. -/
theorem gfrftMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    (lam : V → ℂ) (α : ℝ) :
    gfrftMatrix Q lam α =
      (Q : Matrix V V ℂ) * diagonal (fun i ↦ lam i ^ (α : ℂ)) * (Q : Matrix V V ℂ)ᴴ := by
  rw [gfrftMatrix]

private lemma unit_circle_cpow_mul {z : ℂ} (hz : ‖z‖ = 1) (α β : ℝ) :
    z ^ (α : ℂ) * z ^ (β : ℂ) = z ^ ((α + β : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  rw [← Complex.cpow_add _ _ hz0, Complex.ofReal_add]

private lemma star_unit_circle_cpow {z : ℂ} (hz : ‖z‖ = 1) (α : ℝ) :
    star (z ^ (α : ℂ)) = z ^ ((-α : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hlog : Complex.log z = (Complex.arg z : ℂ) * Complex.I := by
    rw [Complex.log, hz, Real.log_one, Complex.ofReal_zero, zero_add]
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.cpow_def_of_ne_zero hz0, hlog,
    Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma conjTranspose_diagonal_eq {V : Type*} [DecidableEq V] (d : V → ℂ) :
    (diagonal d)ᴴ = diagonal (fun i ↦ star (d i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]

/-- Conjugate transpose of `gfrftMatrix Q lam α` equals `gfrftMatrix Q lam (-α)` when
`∀ i, ‖lam i‖ = 1`. -/
theorem gfrftMatrix_conjTranspose {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α : ℝ) :
    (gfrftMatrix Q lam α)ᴴ = gfrftMatrix Q lam (-α) := by
  rw [gfrftMatrix_def, gfrftMatrix_def]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_diagonal_eq,
    Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa only [diagonal_apply_eq] using star_unit_circle_cpow (hlam i) α
  · simp [diagonal_apply_ne _ hij]

/-- Index additivity `F^α * F^β = F^(α + β)` for `gfrftMatrix` on unit-modulus eigenvalues. -/
theorem gfrftMatrix_mul {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α β : ℝ) :
    gfrftMatrix Q lam α * gfrftMatrix Q lam β = gfrftMatrix Q lam (α + β) := by
  have hQhQ : (Q : Matrix V V ℂ)ᴴ * (Q : Matrix V V ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
  calc
    gfrftMatrix Q lam α * gfrftMatrix Q lam β
        = (Q : Matrix V V ℂ) * diagonal (fun i ↦ lam i ^ (α : ℂ)) *
            ((Q : Matrix V V ℂ)ᴴ * (Q : Matrix V V ℂ)) *
            diagonal (fun i ↦ lam i ^ (β : ℂ)) * (Q : Matrix V V ℂ)ᴴ := by
          simp only [gfrftMatrix_def, Matrix.mul_assoc]
    _ = (Q : Matrix V V ℂ) *
          (diagonal (fun i ↦ lam i ^ (α : ℂ)) * diagonal (fun i ↦ lam i ^ (β : ℂ))) *
          (Q : Matrix V V ℂ)ᴴ := by
          rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = gfrftMatrix Q lam (α + β) := by
          rw [diagonal_mul_diagonal, gfrftMatrix_def]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simpa only [diagonal_apply_eq] using unit_circle_cpow_mul (hlam i) α β
          · simp [diagonal_apply_ne _ hij]

/-- At order `α = 0`, `gfrftMatrix Q lam 0 = 1`. -/
@[simp]
theorem gfrftMatrix_zero {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    (lam : V → ℂ) : gfrftMatrix Q lam 0 = 1 := by
  have hQQh : (Q : Matrix V V ℂ) * (Q : Matrix V V ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q.2
  simp [gfrftMatrix_def, hQQh]

/-- At order `α = 1`, `gfrftMatrix Q lam 1` recovers `Q * diag(lam) * Qᴴ`. -/
@[simp]
theorem gfrftMatrix_one {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    (lam : V → ℂ) :
    gfrftMatrix Q lam 1 = (Q : Matrix V V ℂ) * diagonal lam * (Q : Matrix V V ℂ)ᴴ := by
  simp [gfrftMatrix_def]

/-- Unitarity of `gfrftMatrix Q lam α` when `∀ i, ‖lam i‖ = 1`. -/
theorem gfrftMatrix_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V]
    (Q : unitaryGroup V ℂ) {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α : ℝ) :
    gfrftMatrix Q lam α ∈ unitaryGroup V ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  rw [gfrftMatrix_conjTranspose Q hlam α, gfrftMatrix_mul Q hlam α (-α), add_neg_cancel,
    gfrftMatrix_zero]

/-- Bundled unitary `gfrftUnitary Q hlam α ∈ U(V)` for the `α`-th order GFRFT. -/
def gfrftUnitary {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α : ℝ) : unitaryGroup V ℂ :=
  ⟨gfrftMatrix Q lam α, gfrftMatrix_mem_unitaryGroup Q hlam α⟩

/-- Coercion of `gfrftUnitary` to `Matrix V V ℂ` equals `gfrftMatrix`. -/
@[simp]
theorem coe_gfrftUnitary {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α : ℝ) :
    (gfrftUnitary Q hlam α : Matrix V V ℂ) = gfrftMatrix Q lam α := by
  rw [gfrftUnitary]

/-- `gfrftUnitary Q hlam 0 = 1`. -/
@[simp]
theorem gfrftUnitary_zero {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) :
    gfrftUnitary Q hlam 0 = 1 := by
  ext i j
  simp [gfrftUnitary]

/-- `gfrftUnitary Q hlam 1` recovers `Q * diag(lam) * Qᴴ`. -/
theorem coe_gfrftUnitary_one {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) :
    (gfrftUnitary Q hlam 1 : Matrix V V ℂ) =
      (Q : Matrix V V ℂ) * diagonal lam * (Q : Matrix V V ℂ)ᴴ := by
  simp [gfrftUnitary]

/-- Index additivity `gfrftUnitary Q hlam α * gfrftUnitary Q hlam β = gfrftUnitary Q hlam (α + β)`.
-/
theorem gfrftUnitary_add {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α β : ℝ) :
    gfrftUnitary Q hlam α * gfrftUnitary Q hlam β = gfrftUnitary Q hlam (α + β) := by
  ext i j
  exact congrArg (fun M : Matrix V V ℂ ↦ M i j) (gfrftMatrix_mul Q hlam α β)

/-- Inverse GFRFT `(gfrftUnitary Q hlam α)⁻¹ = gfrftUnitary Q hlam (-α)`. -/
@[simp]
theorem gfrftUnitary_neg {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α : ℝ) :
    gfrftUnitary Q hlam (-α) = (gfrftUnitary Q hlam α)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [gfrftUnitary_add, neg_add_cancel, gfrftUnitary_zero]

/-- Canonical `α`-th order GFRFT associated to any unitary GFT matrix `F : unitaryGroup V ℂ`. -/
def canonicalGfrft {V : Type*} [Fintype V] [DecidableEq V] (F : unitaryGroup V ℂ)
    (α : ℝ) : unitaryGroup V ℂ :=
  let Q := (exists_unitary_spectralDecomp F).choose
  let hlam := (exists_unitary_spectralDecomp F).choose_spec.choose_spec.1
  gfrftUnitary Q hlam α

/-- `canonicalGfrft F 0 = 1`. -/
@[simp]
theorem canonicalGfrft_zero {V : Type*} [Fintype V] [DecidableEq V] (F : unitaryGroup V ℂ) :
    canonicalGfrft F 0 = 1 := by
  rw [canonicalGfrft]; exact gfrftUnitary_zero _ _

/-- `canonicalGfrft F 1 = F`. -/
@[simp]
theorem canonicalGfrft_one {V : Type*} [Fintype V] [DecidableEq V] (F : unitaryGroup V ℂ) :
    canonicalGfrft F 1 = F := by
  ext i j
  have hspec := (exists_unitary_spectralDecomp F).choose_spec.choose_spec.2
  rw [canonicalGfrft]
  simpa using congrArg (fun M : Matrix V V ℂ ↦ M i j) hspec.symm

/-- Index additivity `canonicalGfrft F α * canonicalGfrft F β = canonicalGfrft F (α + β)`. -/
theorem canonicalGfrft_add {V : Type*} [Fintype V] [DecidableEq V] (F : unitaryGroup V ℂ)
    (α β : ℝ) : canonicalGfrft F α * canonicalGfrft F β = canonicalGfrft F (α + β) := by
  rw [canonicalGfrft, canonicalGfrft, canonicalGfrft]; exact gfrftUnitary_add _ _ α β

/-- Inverse law `canonicalGfrft F (-α) = (canonicalGfrft F α)⁻¹`. -/
@[simp]
theorem canonicalGfrft_neg {V : Type*} [Fintype V] [DecidableEq V] (F : unitaryGroup V ℂ)
    (α : ℝ) : canonicalGfrft F (-α) = (canonicalGfrft F α)⁻¹ := by
  rw [canonicalGfrft, canonicalGfrft]; exact gfrftUnitary_neg _ _ α

/-- Forward GFRFT action `x̂ = F^α *ᵥ x` on `EuclideanSpace ℂ V`. -/
def gfrftSignal {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α : ℝ) (x : EuclideanSpace ℂ V) :
    EuclideanSpace ℂ V :=
  gftSignal (gfrftUnitary Q hlam α) x

/-- Inverse GFRFT action `x = F^{-α} *ᵥ x̂` on `EuclideanSpace ℂ V`. -/
def igfrftSignal {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α : ℝ) (xHat : EuclideanSpace ℂ V) :
    EuclideanSpace ℂ V :=
  gftSignal (gfrftUnitary Q hlam (-α)) xHat

/-- Pointwise evaluation of `gfrftSignal`. -/
@[simp]
theorem gfrftSignal_ofLp {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α : ℝ) (x : EuclideanSpace ℂ V) :
    (gfrftSignal Q hlam α x).ofLp = gfrftMatrix Q lam α *ᵥ x.ofLp := by
  rw [gfrftSignal, gftSignal_ofLp, coe_gfrftUnitary]

/-- Pointwise evaluation of `igfrftSignal`. -/
@[simp]
theorem igfrftSignal_ofLp {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α : ℝ) (xHat : EuclideanSpace ℂ V) :
    (igfrftSignal Q hlam α xHat).ofLp = gfrftMatrix Q lam (-α) *ᵥ xHat.ofLp := by
  rw [igfrftSignal, gftSignal_ofLp, coe_gfrftUnitary]

/-- Exact inversion `igfrftSignal Q hlam α (gfrftSignal Q hlam α x) = x`. -/
@[simp]
theorem igfrftSignal_gfrftSignal {V : Type*} [Fintype V] [DecidableEq V] (Q : unitaryGroup V ℂ)
    {lam : V → ℂ} (hlam : ∀ i : V, ‖lam i‖ = 1) (α : ℝ) (x : EuclideanSpace ℂ V) :
    igfrftSignal Q hlam α (gfrftSignal Q hlam α x) = x := by
  apply PiLp.ext
  intro v
  change (gfrftMatrix Q lam (-α) *ᵥ (gfrftMatrix Q lam α *ᵥ x.ofLp)) v = x.ofLp v
  rw [Matrix.mulVec_mulVec, gfrftMatrix_mul Q hlam (-α) α, neg_add_cancel, gfrftMatrix_zero,
    Matrix.one_mulVec]

end GFRFT

end Papers.arxiv_2605_26180
