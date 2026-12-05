module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural Characterizations and Algebraic Realizations of a Family of Regular
   Integral Graphs", arXiv:2609.25957, https://arxiv.org/abs/2609.25957. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Spectral Preliminaries: Rayleigh Quotients, Laplacians, and Regular Complements

This module formalizes the spectral graph theory preliminaries of Section 2 of `arXiv:2609.25957`
on canonical `Mathlib` and `PaperLib` carriers:

1. **Rayleigh quotient extrema and eigenvector characterization**: bridges `Matrix.rayleighQuotient`
   from `PaperLib.Analysis.Matrix.Interlacing` to `Matrix.IsSymm.minEigenvalue` and
   `Matrix.IsSymm.maxEigenvalue`, proving attained extrema (`IsGreatest`, `IsLeast`, `sSup`,
   `sInf`), the `eigenvalues₀` last-entry identity, and equality-iff eigenvector theorems.
2. **Laplacian connectedness and regular complement spectrum**: characterizes graph connectedness
   by nullspace dimension `1` and zero-root multiplicity `1` of `G.lapMatrix ℝ`, relates the
   number of connected components of a `k`-regular graph to `G.eigenvalueMultiplicity k`, and
   derives the characteristic polynomial, spectrum multiset, and spectral radius of `Gᶜ` and `G`.
3. **Adjacency integrality and spectral trace identities**: defines `IsIntegralGraph` and derives
   the degree-sum / spectral trace formulas used in spectral determination arguments.

## Main declarations

- `Papers.arxiv_2609_25957.minEigenvalue_le_rayleighQuotient`,
  `Papers.arxiv_2609_25957.rayleighQuotient_le_maxEigenvalue`,
  `Papers.arxiv_2609_25957.isGreatest_rayleighQuotient`,
  `Papers.arxiv_2609_25957.isLeast_rayleighQuotient`,
  `Papers.arxiv_2609_25957.sSup_rayleighQuotient_eq_maxEigenvalue`,
  `Papers.arxiv_2609_25957.sInf_rayleighQuotient_eq_minEigenvalue`,
  `Papers.arxiv_2609_25957.maxEigenvalue_neg`,
  `Papers.arxiv_2609_25957.minEigenvalue_eq_eigenvalues₀_last`,
  `Papers.arxiv_2609_25957.rayleighQuotient_eq_maxEigenvalue_iff`,
  `Papers.arxiv_2609_25957.rayleighQuotient_eq_minEigenvalue_iff`.
- `Papers.arxiv_2609_25957.connected_iff_finrank_ker_lapMatrix_eq_one`,
  `Papers.arxiv_2609_25957.connected_iff_count_roots_lapMatrix_zero_eq_one`,
  `Papers.arxiv_2609_25957.card_connectedComponent_eq_eigenvalueMultiplicity`.
- `Papers.arxiv_2609_25957.isRegularOfDegree_le_card_sub_one`,
  `Papers.arxiv_2609_25957.mem_spectrumMultiset_of_isRegularOfDegree`,
  `Papers.arxiv_2609_25957.charpoly_adjMatrix_compl_of_isRegularOfDegree`,
  `Papers.arxiv_2609_25957.spectrumMultiset_compl_of_isRegularOfDegree`,
  `Papers.arxiv_2609_25957.spectrumMultiset_compl_eq_erase_map`,
  `Papers.arxiv_2609_25957.spectrumMultiset_compl_of_cons`,
  `Papers.arxiv_2609_25957.adjSpectralRadius_eq_of_isRegularOfDegree`.
- `Papers.arxiv_2609_25957.IsIntegralGraph`,
  `Papers.arxiv_2609_25957.isIntegralGraph_def`,
  `Papers.arxiv_2609_25957.isIntegralGraph_iff`,
  `Papers.arxiv_2609_25957.iso_isIntegralGraph_iff`,
  `Papers.arxiv_2609_25957.sum_spectrumMultiset_eq_zero`,
  `Papers.arxiv_2609_25957.sum_sq_spectrumMultiset_eq_two_mul_card_edges`.

## Source correspondence

`Integral_graph.tex`, Section 2 (Preliminaries):
- `\label{Rayleigh_quotient}` (lines 149–156): `minEigenvalue_le_rayleighQuotient`,
  `rayleighQuotient_le_maxEigenvalue`, `isGreatest_rayleighQuotient`,
  `isLeast_rayleighQuotient`, `sSup_rayleighQuotient_eq_maxEigenvalue`,
  `sInf_rayleighQuotient_eq_minEigenvalue`, `minEigenvalue_eq_eigenvalues₀_last`,
  `rayleighQuotient_eq_maxEigenvalue_iff`, `rayleighQuotient_eq_minEigenvalue_iff`.
- `\label{lem:laplacian-connectedness}` (lines 158–160):
  `connected_iff_finrank_ker_lapMatrix_eq_one`, `connected_iff_count_roots_lapMatrix_zero_eq_one`.
- `\label{lem:complement-spectrum}` (lines 162–167):
  `charpoly_adjMatrix_compl_of_isRegularOfDegree`,
  `spectrumMultiset_compl_of_isRegularOfDegree`, `spectrumMultiset_compl_eq_erase_map`,
  `spectrumMultiset_compl_of_cons`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25957

open Matrix SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Rayleigh Quotient Extrema and Eigenvector Characterization -/

section RayleighQuotient

variable {n : Type*} [Fintype n]

private lemma dotProduct_self_pos_of_ne_zero {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).mpr hx

/-- Lower Rayleigh bound: `λ_min(A) ≤ A.rayleighQuotient x` for every real symmetric matrix `A`
and nonzero vector `x`. -/
theorem minEigenvalue_le_rayleighQuotient {A : Matrix n n ℝ} (hA : A.IsSymm) {x : n → ℝ}
    (hx : x ≠ 0) :
    hA.minEigenvalue ≤ A.rayleighQuotient x := by
  rw [Matrix.rayleighQuotient_def, le_div_iff₀ (dotProduct_self_pos_of_ne_zero hx)]
  exact hA.minEigenvalue_mul_dotProduct_le x

/-- Upper Rayleigh bound: `A.rayleighQuotient x ≤ λ_max(A)` for every real symmetric matrix `A`
and nonzero vector `x`. -/
theorem rayleighQuotient_le_maxEigenvalue {A : Matrix n n ℝ} (hA : A.IsSymm) {x : n → ℝ}
    (hx : x ≠ 0) :
    A.rayleighQuotient x ≤ hA.maxEigenvalue := by
  rw [Matrix.rayleighQuotient_def, div_le_iff₀ (dotProduct_self_pos_of_ne_zero hx)]
  exact hA.dotProduct_mulVec_le_maxEigenvalue_mul x

/-- Attained maximum of the Rayleigh quotient on nonzero vectors (`IsGreatest`). -/
theorem isGreatest_rayleighQuotient [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    IsGreatest {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ A.rayleighQuotient x = r} hA.maxEigenvalue := by
  refine ⟨?_, fun r ⟨x, hx, hxr⟩ ↦ hxr ▸ rayleighQuotient_le_maxEigenvalue hA hx⟩
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
  refine ⟨v, fun h0 ↦ by simp [h0] at hv1, ?_⟩
  rw [Matrix.rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, div_one]

/-- Attained minimum of the Rayleigh quotient on nonzero vectors (`IsLeast`). -/
theorem isLeast_rayleighQuotient [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    IsLeast {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ A.rayleighQuotient x = r} hA.minEigenvalue := by
  refine ⟨?_, fun r ⟨x, hx, hxr⟩ ↦ hxr ▸ minEigenvalue_le_rayleighQuotient hA hx⟩
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
  refine ⟨v, fun h0 ↦ by simp [h0] at hv1, ?_⟩
  rw [Matrix.rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, div_one]

/-- Variational characterization of the largest eigenvalue of a real symmetric matrix on a
nonempty finite index type: `sSup {r | ∃ x ≠ 0, A.rayleighQuotient x = r} = λ_max(A)`. -/
theorem sSup_rayleighQuotient_eq_maxEigenvalue [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) :
    sSup {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ A.rayleighQuotient x = r} = hA.maxEigenvalue :=
  (isGreatest_rayleighQuotient hA).csSup_eq

/-- Variational characterization of the smallest eigenvalue of a real symmetric matrix on a
nonempty finite index type: `sInf {r | ∃ x ≠ 0, A.rayleighQuotient x = r} = λ_min(A)`. -/
theorem sInf_rayleighQuotient_eq_minEigenvalue [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) :
    sInf {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ A.rayleighQuotient x = r} = hA.minEigenvalue :=
  (isLeast_rayleighQuotient hA).csInf_eq

/-- Equality holds in the upper Rayleigh bound for a nonzero vector `x` if and only if `x` is an
eigenvector for `λ_max(A)`. -/
theorem rayleighQuotient_eq_maxEigenvalue_iff {A : Matrix n n ℝ} (hA : A.IsSymm)
    {x : n → ℝ} (hx : x ≠ 0) :
    A.rayleighQuotient x = hA.maxEigenvalue ↔ A *ᵥ x = hA.maxEigenvalue • x := by
  have hxpos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
  constructor
  · intro heq
    rw [Matrix.rayleighQuotient_def, div_eq_iff hxpos.ne'] at heq
    exact hA.mulVec_eq_maxEigenvalue_smul_of_dotProduct heq
  · intro heig
    rw [Matrix.rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ hxpos.ne']

/-- The largest eigenvalue of `-A` equals `-λ_min(A)` on a nonempty finite index type. -/
theorem maxEigenvalue_neg [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    hA.neg.maxEigenvalue = -hA.minEigenvalue := by
  refine le_antisymm ?_ ?_
  · refine hA.neg.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [neg_mulVec, dotProduct_neg, neg_mul]
    exact neg_le_neg (hA.minEigenvalue_mul_dotProduct_le c)
  · rw [neg_le]
    refine hA.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    have h := hA.neg.dotProduct_mulVec_le_maxEigenvalue_mul c
    rw [neg_mulVec, dotProduct_neg] at h
    linarith

/-- On a nonempty finite index type, `hA.minEigenvalue` equals the final entry
`eigenvalues₀ (|n| - 1)` of the antitone real eigenvalue list. -/
theorem minEigenvalue_eq_eigenvalues₀_last [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    hA.minEigenvalue =
      (isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by
  let hH := isHermitian_iff_isSymm.mpr hA
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hcongr : @IsHermitian.eigenvalues _ _ _ _ A (Classical.decEq n) hH = hH.eigenvalues := by
    have hd : Classical.decEq n = ‹DecidableEq n› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
    subst hd; rfl
  rw [Matrix.IsSymm.minEigenvalue_def, hcongr]
  refine IsLeast.csInf_eq ⟨⟨e ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩, ?_⟩,
    ?_⟩
  · simp [IsHermitian.eigenvalues, e]
  · rintro _ ⟨j, rfl⟩
    refine hH.eigenvalues₀_antitone (Fin.le_def.mpr ?_)
    have hj := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm j).isLt
    simpa [e] using Nat.le_sub_one_of_lt hj

/-- Equality holds in the lower Rayleigh bound for a nonzero vector `x` if and only if `x` is an
eigenvector for `λ_min(A)`. -/
theorem rayleighQuotient_eq_minEigenvalue_iff {A : Matrix n n ℝ} (hA : A.IsSymm)
    {x : n → ℝ} (hx : x ≠ 0) :
    A.rayleighQuotient x = hA.minEigenvalue ↔ A *ᵥ x = hA.minEigenvalue • x := by
  have hne : Nonempty n := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hx
    exact ⟨i⟩
  have hmax := rayleighQuotient_eq_maxEigenvalue_iff hA.neg hx
  rw [Matrix.rayleighQuotient_neg_matrix, maxEigenvalue_neg hA, neg_mulVec, neg_smul, neg_inj,
    neg_inj] at hmax
  exact hmax

end RayleighQuotient

/-! ### 2. Laplacian Connectedness and Regular Complement Spectrum -/

section LaplacianAndComplement

variable {V : Type*} [Fintype V]

/-- For a `k`-regular finite simple graph on a nonempty vertex set, `k ≤ Fintype.card V - 1`. -/
theorem isRegularOfDegree_le_card_sub_one [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    k ≤ Fintype.card V - 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  rw [hreg v] at hlt
  omega

/-- For any `k`-regular finite simple graph on a nonempty vertex set, `G.adjSpectralRadius = k`.
-/
theorem adjSpectralRadius_eq_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjSpectralRadius = (k : ℝ) := by
  rw [SimpleGraph.adjSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (fun i j ↦ by by_cases hadj : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hadj])
    (v := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ?_
  ext v
  have h1 := G.adjMatrix_mulVec_const_apply_of_regular hreg (α := ℝ) (a := (1 : ℝ)) (v := v)
  simpa [Function.const] using h1

variable [DecidableEq V]

private noncomputable def kerToLinEquivZeroEigenspace (A : Matrix V V ℝ) :
    LinearMap.ker A.toLin' ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toEuclideanLin A) (0 : ℝ) where
  toFun u := ⟨WithLp.toLp 2 u.1, by
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    have hu : A *ᵥ u.1 = 0 := u.2
    exact WithLp.ofLp_injective 2 (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hu)⟩
  invFun w := ⟨w.1.ofLp, by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    have hw := congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp w.2)
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hw⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- A finite simple graph `G` is connected if and only if the nullspace of its real combinatorial
Laplacian `G.lapMatrix ℝ` has dimension `1`. -/
theorem connected_iff_finrank_ker_lapMatrix_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.Connected ↔ Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).toLin') = 1 := by
  rw [← SimpleGraph.card_connectedComponent_eq_one_iff, Nat.card_eq_fintype_card,
    SimpleGraph.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]

/-- A finite simple graph `G` is connected if and only if `0` has algebraic multiplicity `1` as a
root of `(G.lapMatrix ℝ).charpoly`. -/
theorem connected_iff_count_roots_lapMatrix_zero_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.Connected ↔ ((G.lapMatrix ℝ).charpoly.roots.count (0 : ℝ)) = 1 := by
  rw [connected_iff_finrank_ker_lapMatrix_eq_one]
  have hL : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) 0
  have hcount : ((G.lapMatrix ℝ).charpoly.roots.count (0 : ℝ)) =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hL.eigenvalues₀ i = 0).card := by
    rw [hL.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Finset.card_def, Finset.filter_val]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  rw [(kerToLinEquivZeroEigenspace (G.lapMatrix ℝ)).finrank_eq, ← hcard, hcount]
  rfl

/-- In any `k`-regular finite simple graph, the number of connected components equals the
multiplicity of `(k : ℝ)` in `G.spectrumMultiset`. -/
theorem card_connectedComponent_eq_eigenvalueMultiplicity {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    Fintype.card G.ConnectedComponent = G.eigenvalueMultiplicity (k : ℝ) := by
  have hker : LinearMap.ker (G.lapMatrix ℝ).toLin' = G.eigenspace (k : ℝ) := by
    ext v
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, SimpleGraph.mem_eigenspace_iff]
    have hdeg : G.degMatrix ℝ *ᵥ v = (k : ℝ) • v := by
      ext i
      simp [SimpleGraph.degMatrix, Matrix.mulVec_diagonal, hreg i]
    have hlap : G.lapMatrix ℝ *ᵥ v = (k : ℝ) • v - G.adjMatrix ℝ *ᵥ v := by
      rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, hdeg]
    rw [hlap, sub_eq_zero, eq_comm]
  rw [SimpleGraph.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix, hker,
    SimpleGraph.finrank_eigenspace_eq_eigenvalueMultiplicity]

/-- For a `k`-regular finite simple graph on a nonempty vertex set, `(k : ℝ)` belongs to
`G.spectrumMultiset`. -/
theorem mem_spectrumMultiset_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (k : ℝ) ∈ G.spectrumMultiset := by
  rw [SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector]
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨v, by simp⟩
  · rw [SimpleGraph.mem_eigenspace_iff]
    ext v
    have h1 := G.adjMatrix_mulVec_const_apply_of_regular hreg (α := ℝ) (a := (1 : ℝ)) (v := v)
    simpa [Function.const] using h1

/-- Characteristic polynomial identity for the complement of a `k`-regular finite simple graph on a
nonempty vertex set:
`χ_{Gᶜ}(X) * (X - (-1 - k)) = (-1)^|V| * χ_G(-X - 1) * (X - (|V| - 1 - k))`. -/
theorem charpoly_adjMatrix_compl_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (Gᶜ.adjMatrix ℝ).charpoly * (Polynomial.X - Polynomial.C (-1 - (k : ℝ))) =
      (-1 : ℝ[X]) ^ Fintype.card V * ((G.adjMatrix ℝ).charpoly).comp (-Polynomial.X - 1) *
        (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1 - (k : ℝ))) := by
  let d : ℝ := (Fintype.card V : ℝ) - 1 - (k : ℝ)
  have hk_le : k ≤ Fintype.card V - 1 := isRegularOfDegree_le_card_sub_one hreg
  have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hd_cast : ((Fintype.card V - 1 - k : ℕ) : ℝ) = d := by
    rw [Nat.cast_sub hk_le, Nat.cast_sub hcard1, Nat.cast_one]
  have hcreg : Gᶜ.IsRegularOfDegree (Fintype.card V - 1 - k) := hreg.compl
  let M : Matrix V V ℝ[X] := (Gᶜ.adjMatrix ℝ).charmatrix
  let ones : V → ℝ[X] := fun _ ↦ 1
  have hM_ones : M *ᵥ ones = (Polynomial.X - Polynomial.C d) • ones := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hrow : ∑ j : V, M i j * ones j =
        Polynomial.X - Polynomial.C (∑ j : V, Gᶜ.adjMatrix ℝ i j) := by
      simp only [ones, mul_one, M, Matrix.charmatrix_apply, Matrix.diagonal_apply,
        Finset.sum_sub_distrib, map_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdeg : ∑ j : V, Gᶜ.adjMatrix ℝ i j = d := by
      have hsum : ∑ j : V, Gᶜ.adjMatrix ℝ i j = (Gᶜ.degree i : ℝ) := by
        simpa [Matrix.mulVec, dotProduct, Function.const_apply, mul_one] using
          Gᶜ.adjMatrix_mulVec_const_apply (α := ℝ) (a := (1 : ℝ)) (v := i)
      rw [hsum, hcreg i, hd_cast]
    rw [hrow, hdeg]
    simp [ones]
  have hadj_mul : (Polynomial.X - Polynomial.C d) • (M.adjugate *ᵥ ones) =
      (Gᶜ.adjMatrix ℝ).charpoly • ones := by
    calc
      (Polynomial.X - Polynomial.C d) • (M.adjugate *ᵥ ones)
          = M.adjugate *ᵥ ((Polynomial.X - Polynomial.C d) • ones) := by
              rw [Matrix.mulVec_smul]
      _ = M.adjugate *ᵥ (M *ᵥ ones) := by rw [hM_ones]
      _ = (M.adjugate * M) *ᵥ ones := by rw [Matrix.mulVec_mulVec]
      _ = (M.det • (1 : Matrix V V ℝ[X])) *ᵥ ones := by rw [Matrix.adjugate_mul]
      _ = (Gᶜ.adjMatrix ℝ).charpoly • ones := by
              rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.charpoly]
  have hdot : (Polynomial.X - Polynomial.C d) * (ones ⬝ᵥ (M.adjugate *ᵥ ones)) =
      (Gᶜ.adjMatrix ℝ).charpoly * (Fintype.card V : ℝ[X]) := by
    have h1 := congrArg (dotProduct ones) hadj_mul
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have hones_dot : ones ⬝ᵥ ones = (Fintype.card V : ℝ[X]) := by
      simp [ones, dotProduct]
    rwa [hones_dot] at h1
  have hcomp := Gᶜ.charpoly_adjMatrix_compl_comp_neg_X_sub_one ℝ
  have hcc : (Gᶜᶜ.adjMatrix ℝ).charpoly = (G.adjMatrix ℝ).charpoly := by
    congr 1
    ext i j
    simp [SimpleGraph.adjMatrix_apply]
  rw [hcc] at hcomp
  have hmul := congrArg (fun p : ℝ[X] ↦ (Polynomial.X - Polynomial.C d) * p) hcomp
  rw [mul_add, hdot] at hmul
  have hlin : (Polynomial.X - Polynomial.C d) * (Gᶜ.adjMatrix ℝ).charpoly +
      (Gᶜ.adjMatrix ℝ).charpoly * (Fintype.card V : ℝ[X]) =
      (Gᶜ.adjMatrix ℝ).charpoly * (Polynomial.X - Polynomial.C (-1 - (k : ℝ))) := by
    have hC : Polynomial.C d = (Fintype.card V : ℝ[X]) - 1 - Polynomial.C (k : ℝ) := by
      simp [d, map_sub, map_natCast, map_one]
    have hCk : Polynomial.C (-1 - (k : ℝ)) = -1 - Polynomial.C (k : ℝ) := by
      simp [map_sub, map_neg, map_one]
    rw [hC, hCk]
    ring
  rw [hlin] at hmul
  rw [← hmul]
  ring

/-- Spectrum multiset relation for the complement of a `k`-regular finite simple graph on a nonempty
vertex set:
`Gᶜ.spectrumMultiset + {-1 - (k : ℝ)} = G.spectrumMultiset.map (fun μ ↦ -1 - μ) + {|V| - 1 - k}`. -/
theorem spectrumMultiset_compl_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    Gᶜ.spectrumMultiset + {-1 - (k : ℝ)} =
      G.spectrumMultiset.map (fun μ ↦ -1 - μ) + {((Fintype.card V : ℝ) - 1 - (k : ℝ))} := by
  have hcharG : (G.adjMatrix ℝ).charpoly =
      (G.spectrumMultiset.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map,
      G.charpoly_adjMatrix_real_eq_prod]
    rfl
  have hcharGc : (Gᶜ.adjMatrix ℝ).charpoly =
      (Gᶜ.spectrumMultiset.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
    rw [Gᶜ.spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map,
      Gᶜ.charpoly_adjMatrix_real_eq_prod]
    rfl
  have hcompG :
      (-1 : ℝ[X]) ^ Fintype.card V * ((G.adjMatrix ℝ).charpoly).comp (-Polynomial.X - 1) =
        ((G.spectrumMultiset.map fun μ ↦ -1 - μ).map
          fun ν ↦ Polynomial.X - Polynomial.C ν).prod := by
    rw [hcharG, Polynomial.multiset_prod_comp, ← G.card_spectrumMultiset,
      ← Multiset.card_map (fun μ : ℝ ↦ Polynomial.X - Polynomial.C μ) G.spectrumMultiset,
      ← Multiset.card_map (fun p : ℝ[X] ↦ p.comp (-Polynomial.X - 1)),
      ← Multiset.prod_map_neg]
    congr 1
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun μ _ ↦ ?_
    simp [map_sub, map_neg, map_one]
    ring
  have hpoly := charpoly_adjMatrix_compl_of_isRegularOfDegree hreg
  rw [hcharGc, hcompG] at hpoly
  have hlhs :
      (Gᶜ.spectrumMultiset.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod *
          (Polynomial.X - Polynomial.C (-1 - (k : ℝ))) =
        ((Gᶜ.spectrumMultiset + {-1 - (k : ℝ)}).map
          fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
    rw [Multiset.map_add, Multiset.prod_add]
    simp
  have hrhs :
      ((G.spectrumMultiset.map fun μ ↦ -1 - μ).map
          fun ν ↦ Polynomial.X - Polynomial.C ν).prod *
          (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1 - (k : ℝ))) =
        ((G.spectrumMultiset.map (fun μ ↦ -1 - μ) +
          {((Fintype.card V : ℝ) - 1 - (k : ℝ))}).map
          fun ν ↦ Polynomial.X - Polynomial.C ν).prod := by
    rw [Multiset.map_add, Multiset.prod_add]
    simp
  rw [hlhs, hrhs] at hpoly
  have hroots := congrArg Polynomial.roots hpoly
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using hroots

/-- Explicit erase-and-map form of `spectrumMultiset_compl_of_isRegularOfDegree`. -/
theorem spectrumMultiset_compl_eq_erase_map [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    Gᶜ.spectrumMultiset =
      (G.spectrumMultiset.erase (k : ℝ)).map (fun μ ↦ -1 - μ) +
        {((Fintype.card V : ℝ) - 1 - (k : ℝ))} := by
  have hspec := spectrumMultiset_compl_of_isRegularOfDegree hreg
  have hk : (k : ℝ) ∈ G.spectrumMultiset := mem_spectrumMultiset_of_isRegularOfDegree hreg
  have hcons : G.spectrumMultiset = (k : ℝ) ::ₘ G.spectrumMultiset.erase (k : ℝ) :=
    (Multiset.cons_erase hk).symm
  conv_rhs at hspec => rw [hcons, Multiset.map_cons, ← Multiset.singleton_add]
  have hspec' : Gᶜ.spectrumMultiset + {-1 - (k : ℝ)} =
      ((G.spectrumMultiset.erase (k : ℝ)).map (fun μ ↦ -1 - μ) +
        {((Fintype.card V : ℝ) - 1 - (k : ℝ))}) + {-1 - (k : ℝ)} := by
    rw [hspec]
    ac_rfl
  exact add_right_cancel hspec'

/-- Cons-list form of the complement spectrum of a `k`-regular graph: if
`G.spectrumMultiset = (k : ℝ) ::ₘ L`, then `Gᶜ.spectrumMultiset` consists of
`(Fintype.card V - k - 1 : ℕ)` together with `L.map (fun μ ↦ -1 - μ)`. -/
theorem spectrumMultiset_compl_of_cons {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) {L : Multiset ℝ}
    (hspec : G.spectrumMultiset = (k : ℝ) ::ₘ L) :
    Gᶜ.spectrumMultiset =
      ((Fintype.card V - k - 1 : ℕ) : ℝ) ::ₘ L.map (fun μ ↦ -1 - μ) := by
  have hpos : 0 < Fintype.card V := by
    have hcard := G.card_spectrumMultiset
    rw [hspec, Multiset.card_cons] at hcard
    omega
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  have hk_le : k ≤ Fintype.card V - 1 := isRegularOfDegree_le_card_sub_one hreg
  have hcast : ((Fintype.card V - k - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 - (k : ℝ) := by
    rw [Nat.sub_right_comm, Nat.cast_sub hk_le, Nat.cast_sub hpos, Nat.cast_one]
  rw [spectrumMultiset_compl_eq_erase_map hreg, hspec, Multiset.erase_cons_head, hcast,
    add_comm, Multiset.singleton_add]

end LaplacianAndComplement

/-! ### 3. Integral Graphs and Spectral Trace Identities -/

section IntegralAndTrace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` is **integral** if every eigenvalue in `G.spectrumMultiset` is an
integer. -/
def IsIntegralGraph (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ μ ∈ G.spectrumMultiset, ∃ z : ℤ, μ = (z : ℝ)

/-- Definitional expansion of `IsIntegralGraph`. -/
theorem isIntegralGraph_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsIntegralGraph G = ∀ μ ∈ G.spectrumMultiset, ∃ z : ℤ, μ = (z : ℝ) :=
  rfl

/-- Unfolding equivalence for `IsIntegralGraph`. -/
@[simp, grind =]
theorem isIntegralGraph_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsIntegralGraph G ↔ ∀ μ ∈ G.spectrumMultiset, ∃ z : ℤ, μ = (z : ℝ) :=
  Iff.rfl

/-- Graph isomorphisms preserve `IsIntegralGraph`. -/
theorem iso_isIntegralGraph_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsIntegralGraph G ↔ IsIntegralGraph H := by
  simp only [isIntegralGraph_def, e.spectrumMultiset_eq]

/-- The sum of all real adjacency eigenvalues (counted with multiplicity) of any finite simple
graph is `0`. -/
theorem sum_spectrumMultiset_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.spectrumMultiset.sum = 0 := by
  rw [G.spectrumMultiset_eq_map_adjEigenvalues]
  change ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0
  exact G.sum_adjEigenvalues_eq_zero

/-- The sum of squares of all real adjacency eigenvalues of a finite simple graph equals
`2 * G.edgeFinset.card`. -/
theorem sum_sq_spectrumMultiset_eq_two_mul_card_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.spectrumMultiset.map (fun μ ↦ μ ^ 2)).sum = 2 * (G.edgeFinset.card : ℝ) := by
  have hsum : (G.spectrumMultiset.map (fun μ ↦ μ ^ 2)).sum =
      ∑ μ ∈ G.spectrumMultiset.toFinset, μ ^ 2 * (G.eigenvalueMultiplicity μ : ℝ) := by
    rw [Finset.sum_multiset_map_count]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [nsmul_eq_mul, mul_comm, G.count_spectrumMultiset_eq_eigenvalueMultiplicity]
  rw [hsum, ← G.trace_adjMatrix_pow_eq_sum_eigenvalueMultiplicity 2]
  have hcast : ((G.adjMatrix ℝ) ^ 2).trace = (((G.adjMatrix ℕ) ^ 2).trace : ℝ) := by
    have hmap : ((G.adjMatrix ℕ).map (Nat.castRingHom ℝ)) = G.adjMatrix ℝ := by
      ext i j; by_cases hadj : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hadj]
    have hpow : (((G.adjMatrix ℕ) ^ 2).map (Nat.castRingHom ℝ)) = (G.adjMatrix ℝ) ^ 2 := by
      rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hmap]
    rw [← hpow, Matrix.trace, Matrix.trace]
    simp
  rw [hcast, G.trace_adjMatrix_sq_nat]
  push_cast
  rfl

end IntegralAndTrace

end Papers.arxiv_2609_25957
