module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Perera-Lago, Alvaro Torras-Casas,
   Rocio Gonzalez-Diaz, "L-fuzzy simplicial homology", arXiv:2604.08166 (v1),
   https://arxiv.org/abs/2604.08166v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08166.ChromaticComplex
public import Papers.arxiv_2604_08166.FuzzyComputation

import Mathlib.Tactic.FinCases

/-!
# Simplicial Reduction Bridge and Free Homology Bases on the Bi-Chromatic Complex

This module formalizes under standard Lean axioms the identification between the abstract
lexicographic simplex enumeration `simplexEnum bichromaticComplex` and the explicit matrix chain
complex `bichromaticMatrixComplex`, together with the transported downward Smith reduction and
explicit free homology bases of Section 8 Part 1 in Javier Perera-Lago, Alvaro Torras-Casas, and
Rocio Gonzalez-Diaz, *L-fuzzy simplicial homology* (`arXiv:2604.08166v1`, lines 1579–1717):

1. **Simplicial basis and boundary-matrix identification**
   (`simplexCard_bichromaticComplex_zero`, `simplexCard_bichromaticComplex_one`,
   `simplexCard_bichromaticComplex_two`, `simplexEnum_bichromaticComplex_eq`,
   `simplicialBoundaryMatrix_bichromaticComplex_reindex`): identification of
   `simplexEnum bichromaticComplex` with the ordered simplex bases $E^\Delta_0, E^\Delta_1,
   E^\Delta_2$ and exact agreement of boundary matrices and ranks across all integer degrees.
2. **Transported Smith reduction and `(U | T | R | F)` blocks**
   (`bichromaticSimplicialReduction`, `bichromaticSimplicialReduction_M_DH_reindex`,
   `bichromaticSimplicialReduction_UBlock_zero`, `bichromaticSimplicialReduction_FBlock_zero`,
   `bichromaticSimplicialReduction_UBlock_one`, `bichromaticSimplicialReduction_RBlock_one`,
   `bichromaticSimplicialReduction_FBlock_one`): transport of `bichromaticReduction` to
   `simplicialMatrixChainComplex bichromaticComplex ℤ` preserving all change-of-basis and block
   matrices.
3. **Free cycle generators and crisp homology isomorphisms**
   (`f0_1`, `class_f0_1`, `f0_2`, `class_f0_2`, `f1_1`, `class_f1_1`,
   `bichromaticFreeHomology0Equiv`, `bichromaticFreeHomology1Equiv`): explicit free cycle
   representatives $f^0_1 = [v_3]$, $f^0_2 = [v_4]$, and
   $f^1_1 = [v_0, v_1] - [v_0, v_3] + [v_1, v_3]$, and $\mathbb{Z}$-linear isomorphisms
   $\mathbb{Z}^2 \simeq H_0$ and $\mathbb{Z} \simeq H_1$.

## Main declarations

- `Papers.arxiv_2604_08166.simplexCard_bichromaticComplex_zero`,
  `Papers.arxiv_2604_08166.simplexCard_bichromaticComplex_one`,
  `Papers.arxiv_2604_08166.simplexCard_bichromaticComplex_two`,
  `Papers.arxiv_2604_08166.simplexEnum_bichromaticComplex_eq`,
  `Papers.arxiv_2604_08166.simplicialBoundaryMatrix_bichromaticComplex_reindex`.
- `Papers.arxiv_2604_08166.bichromaticSimplicialReduction`,
  `Papers.arxiv_2604_08166.bichromaticSimplicialReduction_UBlock_zero`,
  `Papers.arxiv_2604_08166.bichromaticSimplicialReduction_FBlock_zero`,
  `Papers.arxiv_2604_08166.bichromaticSimplicialReduction_UBlock_one`,
  `Papers.arxiv_2604_08166.bichromaticSimplicialReduction_RBlock_one`,
  `Papers.arxiv_2604_08166.bichromaticSimplicialReduction_FBlock_one`.
- `Papers.arxiv_2604_08166.f0_1`, `Papers.arxiv_2604_08166.class_f0_1`,
  `Papers.arxiv_2604_08166.f0_2`, `Papers.arxiv_2604_08166.class_f0_2`,
  `Papers.arxiv_2604_08166.f1_1`, `Papers.arxiv_2604_08166.class_f1_1`,
  `Papers.arxiv_2604_08166.bichromaticFreeHomology0Equiv`,
  `Papers.arxiv_2604_08166.bichromaticFreeHomology1Equiv`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.08166v1`):
- `\label{sec:example}` Part 1 bridge & free homology generators (lines 1579–1717):
  `simplexCard_bichromaticComplex_zero`, `simplexCard_bichromaticComplex_one`,
  `simplexCard_bichromaticComplex_two`, `simplexEnum_bichromaticComplex_zero`,
  `simplexEnum_bichromaticComplex_one`, `simplexEnum_bichromaticComplex_two`,
  `bichromaticSimplicialReduction`, `f0_1`, `class_f0_1`, `f0_2`, `class_f0_2`, `f1_1`,
  `class_f1_1`, `bichromaticFreeHomology0Equiv`, `bichromaticFreeHomology1Equiv`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_08166

/-! ### Identification with `simplicialMatrixChainComplex` and Free Homology Generators -/

section SimplicialReductionAndHomologyBasis

private lemma simplexVertexTuple_singleton {v : Fin 5} (s : Simplex bichromaticComplex 0)
    (hs : s.1 = {v}) : simplexVertexTuple s 0 = v := by
  have hmem : simplexVertexTuple s 0 ∈ s.1 := by
    rw [simplexVertexTuple_apply]; exact Finset.orderEmbOfFin_mem s.1 _ 0
  exact Finset.mem_singleton.mp (hs ▸ hmem)

private lemma simplexVertexTuple_pair {a b : Fin 5} (hab : a < b)
    (s : Simplex bichromaticComplex 1) (hs : s.1 = {a, b}) :
    simplexVertexTuple s 0 = a ∧ simplexVertexTuple s 1 = b := by
  have h0 : simplexVertexTuple s 0 ∈ ({a, b} : Finset (Fin 5)) := by
    rw [← hs, simplexVertexTuple_apply]; exact Finset.orderEmbOfFin_mem s.1 _ 0
  have h1 : simplexVertexTuple s 1 ∈ ({a, b} : Finset (Fin 5)) := by
    rw [← hs, simplexVertexTuple_apply]; exact Finset.orderEmbOfFin_mem s.1 _ 1
  have hlt : simplexVertexTuple s 0 < simplexVertexTuple s 1 :=
    strictMono_simplexVertexTuple s (by decide : (0 : Fin 2) < 1)
  rcases Finset.mem_insert.mp h0 with h0a | h0b
  · rcases Finset.mem_insert.mp h1 with h1a | h1b
    · omega
    · exact ⟨h0a, Finset.mem_singleton.mp h1b⟩
  · have h0b' := Finset.mem_singleton.mp h0b
    rcases Finset.mem_insert.mp h1 with h1a | h1b
    · omega
    · have h1b' := Finset.mem_singleton.mp h1b; omega

private lemma strictMono_bichromaticSimplex0Equiv :
    StrictMono (fun i : Fin 5 ↦ toLex (simplexVertexTuple (bichromaticSimplex0Equiv i))) := by
  have hval : ∀ i : Fin 5, simplexVertexTuple (bichromaticSimplex0Equiv i) 0 = i := by
    intro i; fin_cases i <;> exact simplexVertexTuple_singleton _ rfl
  intro i j hij
  change ∃ k : Fin (Int.toNat 0 + 1),
    (∀ l < k, simplexVertexTuple (bichromaticSimplex0Equiv i) l =
      simplexVertexTuple (bichromaticSimplex0Equiv j) l) ∧
    simplexVertexTuple (bichromaticSimplex0Equiv i) k <
      simplexVertexTuple (bichromaticSimplex0Equiv j) k
  exact ⟨0, fun k hk ↦ (Nat.not_lt_zero _ hk).elim, by simpa only [hval] using hij⟩

private lemma strictMono_bichromaticSimplex1Equiv :
    StrictMono (fun i : Fin 5 ↦ toLex (simplexVertexTuple (bichromaticSimplex1Equiv i))) := by
  have h0 := simplexVertexTuple_pair (by decide : (0 : Fin 5) < 1)
    (bichromaticSimplex1Equiv ⟨0, by decide⟩) rfl
  have h1 := simplexVertexTuple_pair (by decide : (0 : Fin 5) < 3)
    (bichromaticSimplex1Equiv ⟨1, by decide⟩) rfl
  have h2 := simplexVertexTuple_pair (by decide : (1 : Fin 5) < 2)
    (bichromaticSimplex1Equiv ⟨2, by decide⟩) rfl
  have h3 := simplexVertexTuple_pair (by decide : (1 : Fin 5) < 3)
    (bichromaticSimplex1Equiv ⟨3, by decide⟩) rfl
  have h4 := simplexVertexTuple_pair (by decide : (2 : Fin 5) < 3)
    (bichromaticSimplex1Equiv ⟨4, by decide⟩) rfl
  intro i j hij
  change ∃ k : Fin (Int.toNat 1 + 1),
    (∀ l < k, simplexVertexTuple (bichromaticSimplex1Equiv i) l =
      simplexVertexTuple (bichromaticSimplex1Equiv j) l) ∧
    simplexVertexTuple (bichromaticSimplex1Equiv i) k <
      simplexVertexTuple (bichromaticSimplex1Equiv j) k
  fin_cases i <;> fin_cases j <;> dsimp only <;> (try exact (not_lt_of_ge (by decide) hij).elim)
  · refine ⟨1, fun k hk ↦ ?_, by rw [h0.2, h1.2]; decide⟩
    have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp hk); subst hk0; rw [h0.1, h1.1]
  · exact ⟨0, fun k hk ↦ (Nat.not_lt_zero _ hk).elim, by rw [h0.1, h2.1]; decide⟩
  · exact ⟨0, fun k hk ↦ (Nat.not_lt_zero _ hk).elim, by rw [h0.1, h3.1]; decide⟩
  · exact ⟨0, fun k hk ↦ (Nat.not_lt_zero _ hk).elim, by rw [h0.1, h4.1]; decide⟩
  · exact ⟨0, fun k hk ↦ (Nat.not_lt_zero _ hk).elim, by rw [h1.1, h2.1]; decide⟩
  · exact ⟨0, fun k hk ↦ (Nat.not_lt_zero _ hk).elim, by rw [h1.1, h3.1]; decide⟩
  · exact ⟨0, fun k hk ↦ (Nat.not_lt_zero _ hk).elim, by rw [h1.1, h4.1]; decide⟩
  · refine ⟨1, fun k hk ↦ ?_, by rw [h2.2, h3.2]; decide⟩
    have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp hk); subst hk0; rw [h2.1, h3.1]
  · exact ⟨0, fun k hk ↦ (Nat.not_lt_zero _ hk).elim, by rw [h2.1, h4.1]; decide⟩
  · exact ⟨0, fun k hk ↦ (Nat.not_lt_zero _ hk).elim, by rw [h3.1, h4.1]; decide⟩

private lemma strictMono_bichromaticSimplex2Equiv :
    StrictMono (fun i : Fin 1 ↦ toLex (simplexVertexTuple (bichromaticSimplex2Equiv i))) :=
  fun i j hij ↦ (lt_irrefl _ (Subsingleton.elim i j ▸ hij)).elim

/-- `bichromaticComplex` has exactly `5` simplices in dimension `0`. -/
@[simp] theorem simplexCard_bichromaticComplex_zero : simplexCard bichromaticComplex 0 = 5 :=
  (simplexCard_eq_and_simplexEnum_eq_of_strictMono bichromaticSimplex0Equiv
    strictMono_bichromaticSimplex0Equiv).1

/-- `bichromaticComplex` has exactly `5` simplices in dimension `1`. -/
@[simp] theorem simplexCard_bichromaticComplex_one : simplexCard bichromaticComplex 1 = 5 :=
  (simplexCard_eq_and_simplexEnum_eq_of_strictMono bichromaticSimplex1Equiv
    strictMono_bichromaticSimplex1Equiv).1

/-- `bichromaticComplex` has exactly `1` simplex in dimension `2`. -/
@[simp] theorem simplexCard_bichromaticComplex_two : simplexCard bichromaticComplex 2 = 1 :=
  (simplexCard_eq_and_simplexEnum_eq_of_strictMono bichromaticSimplex2Equiv
    strictMono_bichromaticSimplex2Equiv).1

/-- Outside degrees `0`, `1`, and `2`, `bichromaticComplex` has `0` simplices. -/
theorem simplexCard_bichromaticComplex_of_other {d : ℤ} (h0 : d ≠ 0) (h1 : d ≠ 1) (h2 : d ≠ 2) :
    simplexCard bichromaticComplex d = 0 := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · exact simplexCard_eq_zero_of_neg bichromaticComplex hneg
  · refine simplexCard_eq_zero_of_gt_complexDim bichromaticComplex_faces_nonempty ?_
    rw [complexDim_bichromaticComplex]; omega

/-- Uniform dimension identity `simplexCard bichromaticComplex d = bichromaticMatrixComplex.dim d`
for every integer degree `d : ℤ`. -/
theorem simplexCard_bichromaticComplex_eq_dim (d : ℤ) :
    simplexCard bichromaticComplex d = bichromaticMatrixComplex.dim d := by
  by_cases h0 : d = 0
  · subst h0; exact simplexCard_bichromaticComplex_zero
  · by_cases h1 : d = 1
    · subst h1; exact simplexCard_bichromaticComplex_one
    · by_cases h2 : d = 2
      · subst h2; exact simplexCard_bichromaticComplex_two
      · rw [simplexCard_bichromaticComplex_of_other h0 h1 h2, bichromaticMatrixComplex_dim]
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · exact (bichromaticDim_of_neg hneg).symm
        · exact (bichromaticDim_of_gt_two (by omega)).symm

/-- `simplexEnum bichromaticComplex 0` agrees with `bichromaticSimplex0Equiv` (`E^Δ_0`). -/
theorem simplexEnum_bichromaticComplex_zero (i : Fin 5) :
    simplexEnum bichromaticComplex 0
      (Fin.cast simplexCard_bichromaticComplex_zero.symm i) = bichromaticSimplex0Equiv i :=
  (simplexCard_eq_and_simplexEnum_eq_of_strictMono bichromaticSimplex0Equiv
    strictMono_bichromaticSimplex0Equiv).2 i

/-- `simplexEnum bichromaticComplex 1` agrees with `bichromaticSimplex1Equiv` (`E^Δ_1`). -/
theorem simplexEnum_bichromaticComplex_one (i : Fin 5) :
    simplexEnum bichromaticComplex 1
      (Fin.cast simplexCard_bichromaticComplex_one.symm i) = bichromaticSimplex1Equiv i :=
  (simplexCard_eq_and_simplexEnum_eq_of_strictMono bichromaticSimplex1Equiv
    strictMono_bichromaticSimplex1Equiv).2 i

/-- `simplexEnum bichromaticComplex 2` agrees with `bichromaticSimplex2Equiv` (`E^Δ_2`). -/
theorem simplexEnum_bichromaticComplex_two (i : Fin 1) :
    simplexEnum bichromaticComplex 2
      (Fin.cast simplexCard_bichromaticComplex_two.symm i) = bichromaticSimplex2Equiv i :=
  (simplexCard_eq_and_simplexEnum_eq_of_strictMono bichromaticSimplex2Equiv
    strictMono_bichromaticSimplex2Equiv).2 i

/-- Uniform basis identification between `simplexEnum bichromaticComplex d` and
`bichromaticSimplexEquiv d` across all `d : ℤ`. -/
theorem simplexEnum_bichromaticComplex_eq (d : ℤ) (i : Fin (bichromaticMatrixComplex.dim d)) :
    simplexEnum bichromaticComplex d
      (Fin.cast (simplexCard_bichromaticComplex_eq_dim d).symm i) =
      bichromaticSimplexEquiv d i := by
  by_cases h0 : d = 0
  · subst h0; exact simplexEnum_bichromaticComplex_zero i
  · by_cases h1 : d = 1
    · subst h1; exact simplexEnum_bichromaticComplex_one i
    · by_cases h2 : d = 2
      · subst h2; exact simplexEnum_bichromaticComplex_two i
      · have hdim : bichromaticMatrixComplex.dim d = 0 := by
          rw [← simplexCard_bichromaticComplex_eq_dim]
          exact simplexCard_bichromaticComplex_of_other h0 h1 h2
        exact (Fin.cast hdim i).elim0

/-- Coordinate compatibility between `chainCoordEquiv bichromaticComplex ℤ d` and
`bichromaticChainEquiv d`. -/
theorem chainCoordEquiv_bichromaticComplex_eq (d : ℤ) (c : ChainModule bichromaticComplex ℤ d)
    (i : Fin (bichromaticMatrixComplex.dim d)) :
    chainCoordEquiv bichromaticComplex ℤ d c
      (Fin.cast (simplexCard_bichromaticComplex_eq_dim d).symm i) =
      bichromaticChainEquiv d c i := by
  rw [chainCoordEquiv_apply, simplexEnum_bichromaticComplex_eq, bichromaticChainEquiv_apply]

/-- Degree-`0` coordinate compatibility between `chainCoordEquiv bichromaticComplex ℤ 0` and
`bichromaticChainEquiv 0`. -/
theorem chainCoordEquiv_bichromaticComplex_zero (c : ChainModule bichromaticComplex ℤ 0)
    (i : Fin 5) :
    chainCoordEquiv bichromaticComplex ℤ 0 c
      (Fin.cast simplexCard_bichromaticComplex_zero.symm i) =
      bichromaticChainEquiv 0 c i :=
  chainCoordEquiv_bichromaticComplex_eq 0 c i

/-- Degree-`1` coordinate compatibility between `chainCoordEquiv bichromaticComplex ℤ 1` and
`bichromaticChainEquiv 1`. -/
theorem chainCoordEquiv_bichromaticComplex_one (c : ChainModule bichromaticComplex ℤ 1)
    (i : Fin 5) :
    chainCoordEquiv bichromaticComplex ℤ 1 c
      (Fin.cast simplexCard_bichromaticComplex_one.symm i) =
      bichromaticChainEquiv 1 c i :=
  chainCoordEquiv_bichromaticComplex_eq 1 c i

/-- Reindexing `simplicialBoundaryMatrix bichromaticComplex ℤ d` along
`simplexCard_bichromaticComplex_eq_dim` recovers `bichromaticMatrixComplex.boundary d`. -/
theorem simplicialBoundaryMatrix_bichromaticComplex_reindex (d : ℤ) :
    (simplicialBoundaryMatrix bichromaticComplex ℤ d).reindex
      (finCongr (simplexCard_bichromaticComplex_eq_dim (d - 1)))
      (finCongr (simplexCard_bichromaticComplex_eq_dim d)) =
      bichromaticMatrixComplex.boundary d := by
  ext i j
  change simplicialBoundaryMatrix bichromaticComplex ℤ d
    (Fin.cast (simplexCard_bichromaticComplex_eq_dim (d - 1)).symm i)
    (Fin.cast (simplexCard_bichromaticComplex_eq_dim d).symm j) =
    bichromaticMatrixComplex.boundary d i j
  rw [simplicialBoundaryMatrix_apply, simplexEnum_bichromaticComplex_eq,
    simplexEnum_bichromaticComplex_eq, ← bichromaticChainEquiv_apply,
    bichromaticChainEquiv_boundaryMap]
  have hsingle : bichromaticChainEquiv d (Finsupp.single (bichromaticSimplexEquiv d j) 1) =
      Pi.single j 1 := by
    rw [← bichromaticChainEquiv_symm_single, LinearEquiv.apply_symm_apply]
  rw [hsingle, Matrix.mulVec_single_one]; rfl

/-- Rank compatibility `(simplicialMatrixChainComplex bichromaticComplex ℤ).rk d =
bichromaticMatrixComplex.rk d` for every degree `d : ℤ`. -/
theorem rk_simplicialMatrixChainComplex_bichromaticComplex (d : ℤ) :
    (simplicialMatrixChainComplex bichromaticComplex ℤ).rk d = bichromaticMatrixComplex.rk d := by
  rw [MatrixChainComplex.rk_def, MatrixChainComplex.rk_def, simplicialMatrixChainComplex_boundary,
    ← simplicialBoundaryMatrix_bichromaticComplex_reindex d, Matrix.rank_reindex]

private lemma reindex_reduced_eq {m₁ m₂ n₁ n₂ p₁ p₂ r₁ r₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hp : p₁ = p₂) (hr : r₁ = r₂)
    (P : Matrix (Fin m₂) (Fin m₂) ℤ) (B₁ : Matrix (Fin m₁) (Fin n₁) ℤ)
    (B₂ : Matrix (Fin m₂) (Fin n₂) ℤ) (Q : Matrix (Fin n₂) (Fin n₂) ℤ)
    (f : Fin r₂ → ℤ) (hp₁ : p₁ ≤ n₁) (hp₂ : p₂ ≤ n₂)
    (hB : B₁.reindex (finCongr hm) (finCongr hn) = B₂)
    (hred : P * B₂ * Q = zeroPadLeft hp₂ (Matrix.rectDiagonal m₂ (n₂ - p₂) f)) :
    P.submatrix (finCongr hm) (finCongr hm) * B₁ *
      Q.submatrix (finCongr hn) (finCongr hn) =
      zeroPadLeft hp₁ (Matrix.rectDiagonal m₁ (n₁ - p₁) (fun i ↦ f (finCongr hr i))) := by
  subst hm; subst hn; subst hp; subst hr
  have hB' : B₁ = B₂ := by simpa using hB
  subst hB'; simpa using hred

private lemma submatrix_mul_inv_eq_one {n m : ℕ} (hn : n = m) (U : GL (Fin m) ℤ) :
    U.1.submatrix (finCongr hn) (finCongr hn) *
      (U⁻¹).1.submatrix (finCongr hn) (finCongr hn) = 1 := by
  rw [Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_one_equiv]

private lemma submatrix_inv_mul_eq_one {n m : ℕ} (hn : n = m) (U : GL (Fin m) ℤ) :
    (U⁻¹).1.submatrix (finCongr hn) (finCongr hn) *
      U.1.submatrix (finCongr hn) (finCongr hn) = 1 := by
  rw [Matrix.submatrix_mul_equiv, Units.inv_mul, Matrix.submatrix_one_equiv]

private noncomputable def bichromaticSimplicialMHD (d : ℤ) :
    GL (Fin ((simplicialMatrixChainComplex bichromaticComplex ℤ).dim d)) ℤ where
  val := (bichromaticReduction.M_HD d).1.submatrix
    (finCongr (simplexCard_bichromaticComplex_eq_dim d))
    (finCongr (simplexCard_bichromaticComplex_eq_dim d))
  inv := ((bichromaticReduction.M_HD d)⁻¹).1.submatrix
    (finCongr (simplexCard_bichromaticComplex_eq_dim d))
    (finCongr (simplexCard_bichromaticComplex_eq_dim d))
  val_inv := submatrix_mul_inv_eq_one (simplexCard_bichromaticComplex_eq_dim d)
    (bichromaticReduction.M_HD d)
  inv_val := submatrix_inv_mul_eq_one (simplexCard_bichromaticComplex_eq_dim d)
    (bichromaticReduction.M_HD d)

private lemma bichromaticSimplicial_rk_succ_add_rk_le (d : ℤ) :
    (simplicialMatrixChainComplex bichromaticComplex ℤ).rk (d + 1) +
      (simplicialMatrixChainComplex bichromaticComplex ℤ).rk d ≤
      (simplicialMatrixChainComplex bichromaticComplex ℤ).dim d := by
  rw [rk_simplicialMatrixChainComplex_bichromaticComplex,
    rk_simplicialMatrixChainComplex_bichromaticComplex, simplicialMatrixChainComplex_dim,
    simplexCard_bichromaticComplex_eq_dim]
  exact bichromaticReduction.rk_succ_add_rk_le d

private lemma bichromaticSimplicial_reduced_eq (d : ℤ) :
    (bichromaticSimplicialMHD (d - 1)).1 *
      (simplicialMatrixChainComplex bichromaticComplex ℤ).boundary d *
      ((bichromaticSimplicialMHD d)⁻¹).1 =
      zeroPadLeft (Nat.le_of_add_right_le (bichromaticSimplicial_rk_succ_add_rk_le d))
        (Matrix.rectDiagonal _ _ (fun i ↦ bichromaticReduction.invFactors d
          (finCongr (rk_simplicialMatrixChainComplex_bichromaticComplex d) i))) :=
  reindex_reduced_eq
    (simplexCard_bichromaticComplex_eq_dim (d - 1))
    (simplexCard_bichromaticComplex_eq_dim d)
    (rk_simplicialMatrixChainComplex_bichromaticComplex (d + 1))
    (rk_simplicialMatrixChainComplex_bichromaticComplex d)
    (bichromaticReduction.M_HD (d - 1)).1
    ((simplicialMatrixChainComplex bichromaticComplex ℤ).boundary d)
    (bichromaticMatrixComplex.boundary d)
    ((bichromaticReduction.M_HD d)⁻¹).1
    (bichromaticReduction.invFactors d) _ _
    (simplicialBoundaryMatrix_bichromaticComplex_reindex d)
    (bichromaticReduction.reduced_eq d)

/-- Explicit `ChainReductionData` on `simplicialMatrixChainComplex bichromaticComplex ℤ`
transported from `bichromaticReduction`, preserving all change-of-basis matrices `M_HD`, `M_DH`
and all `(U | T | R | F)` blocks. -/
noncomputable def bichromaticSimplicialReduction :
    ChainReductionData (simplicialMatrixChainComplex bichromaticComplex ℤ) where
  M_HD := bichromaticSimplicialMHD
  rk_succ_add_rk_le := bichromaticSimplicial_rk_succ_add_rk_le
  invFactors d i :=
    bichromaticReduction.invFactors d
      (finCongr (rk_simplicialMatrixChainComplex_bichromaticComplex d) i)
  invFactors_ne_zero d _ := bichromaticReduction.invFactors_ne_zero d _
  invFactors_dvd d _ _ hij := bichromaticReduction.invFactors_dvd d _ _ hij
  reduced_eq := bichromaticSimplicial_reduced_eq

lemma bichromaticSimplicialReduction_M_HD_reindex (d : ℤ) :
    (bichromaticSimplicialReduction.M_HD d).1.reindex
      (finCongr (simplexCard_bichromaticComplex_eq_dim d))
      (finCongr (simplexCard_bichromaticComplex_eq_dim d)) =
      (bichromaticReduction.M_HD d).1 := by
  ext i j; simp [bichromaticSimplicialReduction, bichromaticSimplicialMHD]

/-- Reindexing `bichromaticSimplicialReduction.M_DH d` recovers `bichromaticReduction.M_DH d`
(`bichromaticMDH0`, `bichromaticMDH1`, `bichromaticMDH2`). -/
theorem bichromaticSimplicialReduction_M_DH_reindex (d : ℤ) :
    (bichromaticSimplicialReduction.M_DH d).1.reindex
      (finCongr (simplexCard_bichromaticComplex_eq_dim d))
      (finCongr (simplexCard_bichromaticComplex_eq_dim d)) =
      (bichromaticReduction.M_DH d).1 := by
  ext i j
  change ((bichromaticReduction.M_HD d)⁻¹).1
    (finCongr _ ((finCongr _).symm i)) (finCongr _ ((finCongr _).symm j)) = _
  simp [ChainReductionData.M_DH_def]

/-- Every degree of `bichromaticSimplicialReduction` has `nT = 0` (torsion-free homology). -/
@[simp] theorem bichromaticSimplicialReduction_nT_eq_zero (d : ℤ) :
    bichromaticSimplicialReduction.nT d = 0 := by
  rcases Nat.eq_zero_or_pos (bichromaticSimplicialReduction.nT d) with h0 | hpos
  · exact h0
  · exact (bichromaticSimplicialReduction.torsionFactors_not_isUnit d ⟨0, hpos⟩ isUnit_one).elim

theorem bichromaticSimplicialReduction_nU_zero : bichromaticSimplicialReduction.nU 0 = 3 := by
  have h := bichromaticSimplicialReduction.nU_add_nT 0
  rw [bichromaticSimplicialReduction_nT_eq_zero, add_zero, show (0 : ℤ) + 1 = 1 from rfl,
    rk_simplicialMatrixChainComplex_bichromaticComplex, rk_bichromaticMatrixComplex_one] at h
  exact h

theorem bichromaticSimplicialReduction_nT_zero : bichromaticSimplicialReduction.nT 0 = 0 :=
  bichromaticSimplicialReduction_nT_eq_zero 0

theorem bichromaticSimplicialReduction_nR_zero : bichromaticSimplicialReduction.nR 0 = 0 := by
  rw [bichromaticSimplicialReduction.nR_def, rk_simplicialMatrixChainComplex_bichromaticComplex,
    rk_bichromaticMatrixComplex_zero]

theorem bichromaticSimplicialReduction_nF_zero : bichromaticSimplicialReduction.nF 0 = 2 := by
  rw [bichromaticSimplicialReduction.nF_def, simplicialMatrixChainComplex_dim,
    simplexCard_bichromaticComplex_zero, show (0 : ℤ) + 1 = 1 from rfl,
    rk_simplicialMatrixChainComplex_bichromaticComplex,
    rk_simplicialMatrixChainComplex_bichromaticComplex,
    rk_bichromaticMatrixComplex_one, rk_bichromaticMatrixComplex_zero]

theorem bichromaticSimplicialReduction_nU_one : bichromaticSimplicialReduction.nU 1 = 1 := by
  have h := bichromaticSimplicialReduction.nU_add_nT 1
  rw [bichromaticSimplicialReduction_nT_eq_zero, add_zero, show (1 : ℤ) + 1 = 2 from rfl,
    rk_simplicialMatrixChainComplex_bichromaticComplex, rk_bichromaticMatrixComplex_two] at h
  exact h

theorem bichromaticSimplicialReduction_nT_one : bichromaticSimplicialReduction.nT 1 = 0 :=
  bichromaticSimplicialReduction_nT_eq_zero 1

theorem bichromaticSimplicialReduction_nR_one : bichromaticSimplicialReduction.nR 1 = 3 := by
  rw [bichromaticSimplicialReduction.nR_def, rk_simplicialMatrixChainComplex_bichromaticComplex,
    rk_bichromaticMatrixComplex_one]

theorem bichromaticSimplicialReduction_nF_one : bichromaticSimplicialReduction.nF 1 = 1 := by
  rw [bichromaticSimplicialReduction.nF_def, simplicialMatrixChainComplex_dim,
    simplexCard_bichromaticComplex_one, show (1 : ℤ) + 1 = 2 from rfl,
    rk_simplicialMatrixChainComplex_bichromaticComplex,
    rk_simplicialMatrixChainComplex_bichromaticComplex,
    rk_bichromaticMatrixComplex_two, rk_bichromaticMatrixComplex_one]

private lemma M_DH_zero_entry (i j : Fin (simplexCard bichromaticComplex 0)) :
    (bichromaticSimplicialReduction.M_DH 0).1 i j =
      (bichromaticMDH0 : Matrix (Fin 5) (Fin 5) ℤ)
        (Fin.cast simplexCard_bichromaticComplex_zero i)
        (Fin.cast simplexCard_bichromaticComplex_zero j) := by
  change bichromaticMDH0.1
    (Fin.cast (simplexCard_bichromaticComplex_eq_dim 0) i)
    (Fin.cast (simplexCard_bichromaticComplex_eq_dim 0) j) = _
  rfl

private lemma M_DH_one_entry (i j : Fin (simplexCard bichromaticComplex 1)) :
    (bichromaticSimplicialReduction.M_DH 1).1 i j =
      (bichromaticMDH1 : Matrix (Fin 5) (Fin 5) ℤ)
        (Fin.cast simplexCard_bichromaticComplex_one i)
        (Fin.cast simplexCard_bichromaticComplex_one j) := by
  change bichromaticMDH1.1
    (Fin.cast (simplexCard_bichromaticComplex_eq_dim 1) i)
    (Fin.cast (simplexCard_bichromaticComplex_eq_dim 1) j) = _
  rfl

/-- `bichromaticSimplicialReduction.UBlock 0` matches `bichromaticU0`. -/
theorem bichromaticSimplicialReduction_UBlock_zero :
    (bichromaticSimplicialReduction.UBlock 0).reindex
      (finCongr simplexCard_bichromaticComplex_zero)
      (finCongr bichromaticSimplicialReduction_nU_zero) = bichromaticU0 := by
  have hb : ∀ j : Fin 3, (j : ℕ) < simplexCard bichromaticComplex 0 := by
    intro j; rw [simplexCard_bichromaticComplex_zero]; omega
  ext i j
  change (bichromaticSimplicialReduction.M_DH 0).1
    (Fin.cast simplexCard_bichromaticComplex_zero.symm i)
    ⟨(Fin.cast bichromaticSimplicialReduction_nU_zero.symm j : ℕ), hb j⟩ = bichromaticU0 i j
  rw [M_DH_zero_entry]
  have hi : Fin.cast simplexCard_bichromaticComplex_zero
      (Fin.cast simplexCard_bichromaticComplex_zero.symm i) = i := Fin.ext rfl
  have hj : Fin.cast simplexCard_bichromaticComplex_zero
      ⟨(Fin.cast bichromaticSimplicialReduction_nU_zero.symm j : ℕ), hb j⟩ =
      ⟨j.1, by omega⟩ := Fin.ext rfl
  rw [hi, hj]; fin_cases i <;> fin_cases j <;> decide

/-- `bichromaticSimplicialReduction.FBlock 0` matches `bichromaticF0`. -/
theorem bichromaticSimplicialReduction_FBlock_zero :
    (bichromaticSimplicialReduction.FBlock 0).reindex
      (finCongr simplexCard_bichromaticComplex_zero)
      (finCongr bichromaticSimplicialReduction_nF_zero) = bichromaticF0 := by
  have hoff : bichromaticSimplicialReduction.nU 0 + bichromaticSimplicialReduction.nT 0 +
      bichromaticSimplicialReduction.nR 0 = 3 := by
    rw [bichromaticSimplicialReduction_nU_zero, bichromaticSimplicialReduction_nT_zero,
      bichromaticSimplicialReduction_nR_zero]
  have hb : ∀ j : Fin 2, (bichromaticSimplicialReduction.nU 0 +
      bichromaticSimplicialReduction.nT 0 + bichromaticSimplicialReduction.nR 0) +
      (Fin.cast bichromaticSimplicialReduction_nF_zero.symm j : ℕ) <
      simplexCard bichromaticComplex 0 := by
    intro j; rw [hoff, simplexCard_bichromaticComplex_zero]; dsimp; omega
  ext i j
  change (bichromaticSimplicialReduction.M_DH 0).1
    (Fin.cast simplexCard_bichromaticComplex_zero.symm i) ⟨_, hb j⟩ = bichromaticF0 i j
  rw [M_DH_zero_entry]
  have hi : Fin.cast simplexCard_bichromaticComplex_zero
      (Fin.cast simplexCard_bichromaticComplex_zero.symm i) = i := Fin.ext rfl
  have hj : Fin.cast simplexCard_bichromaticComplex_zero ⟨_, hb j⟩ =
      ⟨3 + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hi, hj]; fin_cases i <;> fin_cases j <;> decide

/-- `bichromaticSimplicialReduction.UBlock 1` matches `bichromaticU1`. -/
theorem bichromaticSimplicialReduction_UBlock_one :
    (bichromaticSimplicialReduction.UBlock 1).reindex
      (finCongr simplexCard_bichromaticComplex_one)
      (finCongr bichromaticSimplicialReduction_nU_one) = bichromaticU1 := by
  have hb : ∀ j : Fin 1, (j : ℕ) < simplexCard bichromaticComplex 1 := by
    intro j; rw [simplexCard_bichromaticComplex_one]; omega
  ext i j
  change (bichromaticSimplicialReduction.M_DH 1).1
    (Fin.cast simplexCard_bichromaticComplex_one.symm i)
    ⟨(Fin.cast bichromaticSimplicialReduction_nU_one.symm j : ℕ), hb j⟩ = bichromaticU1 i j
  rw [M_DH_one_entry]
  have hi : Fin.cast simplexCard_bichromaticComplex_one
      (Fin.cast simplexCard_bichromaticComplex_one.symm i) = i := Fin.ext rfl
  have hj : Fin.cast simplexCard_bichromaticComplex_one
      ⟨(Fin.cast bichromaticSimplicialReduction_nU_one.symm j : ℕ), hb j⟩ =
      ⟨j.1, by omega⟩ := Fin.ext rfl
  rw [hi, hj]; fin_cases i <;> fin_cases j <;> decide

/-- `bichromaticSimplicialReduction.RBlock 1` matches `bichromaticR1`. -/
theorem bichromaticSimplicialReduction_RBlock_one :
    (bichromaticSimplicialReduction.RBlock 1).reindex
      (finCongr simplexCard_bichromaticComplex_one)
      (finCongr bichromaticSimplicialReduction_nR_one) = bichromaticR1 := by
  have hoff : bichromaticSimplicialReduction.nU 1 + bichromaticSimplicialReduction.nT 1 = 1 := by
    rw [bichromaticSimplicialReduction_nU_one, bichromaticSimplicialReduction_nT_one]
  have hb : ∀ j : Fin 3, (bichromaticSimplicialReduction.nU 1 +
      bichromaticSimplicialReduction.nT 1) +
      (Fin.cast bichromaticSimplicialReduction_nR_one.symm j : ℕ) <
      simplexCard bichromaticComplex 1 := by
    intro j; rw [hoff, simplexCard_bichromaticComplex_one]; dsimp; omega
  ext i j
  change (bichromaticSimplicialReduction.M_DH 1).1
    (Fin.cast simplexCard_bichromaticComplex_one.symm i) ⟨_, hb j⟩ = bichromaticR1 i j
  rw [M_DH_one_entry]
  have hi : Fin.cast simplexCard_bichromaticComplex_one
      (Fin.cast simplexCard_bichromaticComplex_one.symm i) = i := Fin.ext rfl
  have hj : Fin.cast simplexCard_bichromaticComplex_one ⟨_, hb j⟩ =
      ⟨1 + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hi, hj]; fin_cases i <;> fin_cases j <;> decide

/-- `bichromaticSimplicialReduction.FBlock 1` matches `bichromaticF1`. -/
theorem bichromaticSimplicialReduction_FBlock_one :
    (bichromaticSimplicialReduction.FBlock 1).reindex
      (finCongr simplexCard_bichromaticComplex_one)
      (finCongr bichromaticSimplicialReduction_nF_one) = bichromaticF1 := by
  have hoff : bichromaticSimplicialReduction.nU 1 + bichromaticSimplicialReduction.nT 1 +
      bichromaticSimplicialReduction.nR 1 = 4 := by
    rw [bichromaticSimplicialReduction_nU_one, bichromaticSimplicialReduction_nT_one,
      bichromaticSimplicialReduction_nR_one]
  have hb : ∀ j : Fin 1, (bichromaticSimplicialReduction.nU 1 +
      bichromaticSimplicialReduction.nT 1 + bichromaticSimplicialReduction.nR 1) +
      (Fin.cast bichromaticSimplicialReduction_nF_one.symm j : ℕ) <
      simplexCard bichromaticComplex 1 := by
    intro j; rw [hoff, simplexCard_bichromaticComplex_one]; dsimp; omega
  ext i j
  change (bichromaticSimplicialReduction.M_DH 1).1
    (Fin.cast simplexCard_bichromaticComplex_one.symm i) ⟨_, hb j⟩ = bichromaticF1 i j
  rw [M_DH_one_entry]
  have hi : Fin.cast simplexCard_bichromaticComplex_one
      (Fin.cast simplexCard_bichromaticComplex_one.symm i) = i := Fin.ext rfl
  have hj : Fin.cast simplexCard_bichromaticComplex_one ⟨_, hb j⟩ =
      ⟨4 + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hi, hj]; fin_cases i <;> fin_cases j <;> decide

private lemma mulVec_reindex_eval {m₁ m₂ k₁ k₂ : ℕ} (hm : m₁ = m₂) (hk : k₁ = k₂)
    (M₁ : Matrix (Fin m₁) (Fin k₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin k₂) ℤ)
    (hM : M₁.reindex (finCongr hm) (finCongr hk) = M₂) (v : Fin k₁ → ℤ) (i : Fin m₂) :
    (M₁ *ᵥ v) (Fin.cast hm.symm i) = (M₂ *ᵥ (v ∘ (finCongr hk).symm)) i := by
  subst hm; subst hk; exact congrFun (congrArg (· *ᵥ v) hM) i

/-- Free $0$-cycle generator `f^0_1 = σ^0_4 = [v_3]` in `cycleSubmodule bichromaticComplex ℤ 0`. -/
noncomputable def f0_1 : cycleSubmodule bichromaticComplex ℤ 0 :=
  ⟨chainBasis bichromaticComplex ℤ 0 (bichromaticSimplex0Equiv 3), by
    rw [mem_cycleSubmodule_iff]
    apply (bichromaticChainEquiv (0 - 1)).injective
    rw [LinearEquiv.map_zero, bichromaticChainEquiv_boundaryMap]; ext i; exact i.elim0⟩

lemma f0_1_val : f0_1.1 = chainBasis bichromaticComplex ℤ 0 (bichromaticSimplex0Equiv 3) := by rfl

/-- Homology class `[f^0_1] = [[v_3]]` in `HomologyModule bichromaticComplex ℤ 0`. -/
noncomputable def class_f0_1 : HomologyModule bichromaticComplex ℤ 0 :=
  homologyMk bichromaticComplex ℤ 0 f0_1

lemma class_f0_1_def : class_f0_1 = homologyMk bichromaticComplex ℤ 0 f0_1 := by rfl

/-- Free $0$-cycle generator `f^0_2 = σ^0_5 = [v_4]` in `cycleSubmodule bichromaticComplex ℤ 0`. -/
noncomputable def f0_2 : cycleSubmodule bichromaticComplex ℤ 0 :=
  ⟨chainBasis bichromaticComplex ℤ 0 (bichromaticSimplex0Equiv 4), by
    rw [mem_cycleSubmodule_iff]
    apply (bichromaticChainEquiv (0 - 1)).injective
    rw [LinearEquiv.map_zero, bichromaticChainEquiv_boundaryMap]; ext i; exact i.elim0⟩

lemma f0_2_val : f0_2.1 = chainBasis bichromaticComplex ℤ 0 (bichromaticSimplex0Equiv 4) := by rfl

/-- Homology class `[f^0_2] = [[v_4]]` in `HomologyModule bichromaticComplex ℤ 0`. -/
noncomputable def class_f0_2 : HomologyModule bichromaticComplex ℤ 0 :=
  homologyMk bichromaticComplex ℤ 0 f0_2

lemma class_f0_2_def : class_f0_2 = homologyMk bichromaticComplex ℤ 0 f0_2 := by rfl

private lemma f1_1_chain_coords :
    bichromaticChainEquiv 1
      (chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 0) -
        chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 1) +
        chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 3)) =
      ![1, -1, 0, 1, 0] := by
  ext j
  rw [map_add, map_sub, Pi.add_apply, Pi.sub_apply]
  simp only [bichromaticChainEquiv_apply, chainBasis_apply, Finsupp.single_apply]
  revert j
  change ∀ j5 : Fin 5,
    (if bichromaticSimplex1Equiv 0 = bichromaticSimplex1Equiv j5 then (1 : ℤ) else 0) -
      (if bichromaticSimplex1Equiv 1 = bichromaticSimplex1Equiv j5 then 1 else 0) +
      (if bichromaticSimplex1Equiv 3 = bichromaticSimplex1Equiv j5 then 1 else 0) =
      ![1, -1, 0, 1, 0] j5
  intro j5
  simp only [bichromaticSimplex1Equiv.injective.eq_iff]
  fin_cases j5 <;> decide

private lemma f1_1_chain_mem_cycles :
    chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 0) -
      chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 1) +
      chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 3) ∈
      cycleSubmodule bichromaticComplex ℤ 1 := by
  rw [mem_cycleSubmodule_iff]
  apply (bichromaticChainEquiv (1 - 1)).injective
  rw [LinearEquiv.map_zero (bichromaticChainEquiv (1 - 1)),
    bichromaticChainEquiv_boundaryMap, f1_1_chain_coords]
  ext i
  revert i
  change ∀ i5 : Fin 5, (bichromaticM1 *ᵥ ![1, -1, 0, 1, 0]) i5 = 0
  intro i5
  fin_cases i5 <;> decide

/-- Free $1$-cycle generator `f^1_1 = σ^1_1 - σ^1_2 + σ^1_4 = [v_0, v_1] - [v_0, v_3] + [v_1, v_3]`
in `cycleSubmodule bichromaticComplex ℤ 1`. -/
noncomputable def f1_1 : cycleSubmodule bichromaticComplex ℤ 1 :=
  ⟨chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 0) -
      chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 1) +
      chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 3),
    f1_1_chain_mem_cycles⟩

lemma f1_1_val :
    f1_1.1 = chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 0) -
      chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 1) +
      chainBasis bichromaticComplex ℤ 1 (bichromaticSimplex1Equiv 3) := by rfl

/-- Homology class `[f^1_1] = [[v_0, v_1] - [v_0, v_3] + [v_1, v_3]]` generating
`HomologyModule bichromaticComplex ℤ 1`. -/
noncomputable def class_f1_1 : HomologyModule bichromaticComplex ℤ 1 :=
  homologyMk bichromaticComplex ℤ 1 f1_1

lemma class_f1_1_def : class_f1_1 = homologyMk bichromaticComplex ℤ 1 f1_1 := by rfl

/-- Coordinate vector of `f0_1` with respect to `E^Δ_0`. -/
@[simp] theorem bichromaticChainEquiv_f0_1 :
    bichromaticChainEquiv 0 f0_1.1 = ![0, 0, 0, 1, 0] := by
  ext j
  rw [bichromaticChainEquiv_apply, f0_1_val, chainBasis_apply, Finsupp.single_apply]
  revert j
  change ∀ j5 : Fin 5,
    (if bichromaticSimplex0Equiv 3 = bichromaticSimplex0Equiv j5 then (1 : ℤ) else 0) =
      ![0, 0, 0, 1, 0] j5
  intro j5
  simp only [bichromaticSimplex0Equiv.injective.eq_iff]
  fin_cases j5 <;> decide

/-- Coordinate vector of `f0_2` with respect to `E^Δ_0`. -/
@[simp] theorem bichromaticChainEquiv_f0_2 :
    bichromaticChainEquiv 0 f0_2.1 = ![0, 0, 0, 0, 1] := by
  ext j
  rw [bichromaticChainEquiv_apply, f0_2_val, chainBasis_apply, Finsupp.single_apply]
  revert j
  change ∀ j5 : Fin 5,
    (if bichromaticSimplex0Equiv 4 = bichromaticSimplex0Equiv j5 then (1 : ℤ) else 0) =
      ![0, 0, 0, 0, 1] j5
  intro j5
  simp only [bichromaticSimplex0Equiv.injective.eq_iff]
  fin_cases j5 <;> decide

/-- Coordinate vector of `f1_1` with respect to `E^Δ_1`. -/
@[simp] theorem bichromaticChainEquiv_f1_1 :
    bichromaticChainEquiv 1 f1_1.1 = ![1, -1, 0, 1, 0] := f1_1_chain_coords

private lemma f0_1_eq_FBlock_mulVec :
    chainCoordEquiv bichromaticComplex ℤ 0 f0_1.1 =
      bichromaticSimplicialReduction.UBlock 0 *ᵥ 0 +
      bichromaticSimplicialReduction.TBlock 0 *ᵥ 0 +
      bichromaticSimplicialReduction.FBlock 0 *ᵥ
        (![1, 0] ∘ finCongr bichromaticSimplicialReduction_nF_zero) := by
  ext k
  obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_zero).symm.surjective k
  simp only [finCongr_symm_apply, Matrix.mulVec_zero, add_zero, zero_add]
  rw [chainCoordEquiv_bichromaticComplex_zero f0_1.1 i, bichromaticChainEquiv_f0_1,
    mulVec_reindex_eval simplexCard_bichromaticComplex_zero bichromaticSimplicialReduction_nF_zero
      _ _ bichromaticSimplicialReduction_FBlock_zero]
  have hcomp : ((![1, 0] : Fin 2 → ℤ) ∘ finCongr bichromaticSimplicialReduction_nF_zero) ∘
      (finCongr bichromaticSimplicialReduction_nF_zero).symm = ![1, 0] := by ext j; simp
  rw [hcomp]; fin_cases i <;> decide

private lemma f0_2_eq_FBlock_mulVec :
    chainCoordEquiv bichromaticComplex ℤ 0 f0_2.1 =
      bichromaticSimplicialReduction.UBlock 0 *ᵥ 0 +
      bichromaticSimplicialReduction.TBlock 0 *ᵥ 0 +
      bichromaticSimplicialReduction.FBlock 0 *ᵥ
        (![0, 1] ∘ finCongr bichromaticSimplicialReduction_nF_zero) := by
  ext k
  obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_zero).symm.surjective k
  simp only [finCongr_symm_apply, Matrix.mulVec_zero, add_zero, zero_add]
  rw [chainCoordEquiv_bichromaticComplex_zero f0_2.1 i, bichromaticChainEquiv_f0_2,
    mulVec_reindex_eval simplexCard_bichromaticComplex_zero bichromaticSimplicialReduction_nF_zero
      _ _ bichromaticSimplicialReduction_FBlock_zero]
  have hcomp : ((![0, 1] : Fin 2 → ℤ) ∘ finCongr bichromaticSimplicialReduction_nF_zero) ∘
      (finCongr bichromaticSimplicialReduction_nF_zero).symm = ![0, 1] := by ext j; simp
  rw [hcomp]; fin_cases i <;> decide

private lemma f1_1_eq_FBlock_mulVec :
    chainCoordEquiv bichromaticComplex ℤ 1 f1_1.1 =
      bichromaticSimplicialReduction.UBlock 1 *ᵥ 0 +
      bichromaticSimplicialReduction.TBlock 1 *ᵥ 0 +
      bichromaticSimplicialReduction.FBlock 1 *ᵥ
        (![1] ∘ finCongr bichromaticSimplicialReduction_nF_one) := by
  ext k
  obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_one).symm.surjective k
  simp only [finCongr_symm_apply, Matrix.mulVec_zero, add_zero, zero_add]
  rw [chainCoordEquiv_bichromaticComplex_one f1_1.1 i, bichromaticChainEquiv_f1_1,
    mulVec_reindex_eval simplexCard_bichromaticComplex_one bichromaticSimplicialReduction_nF_one
      _ _ bichromaticSimplicialReduction_FBlock_one]
  have hcomp : ((![1] : Fin 1 → ℤ) ∘ finCongr bichromaticSimplicialReduction_nF_one) ∘
      (finCongr bichromaticSimplicialReduction_nF_one).symm = ![1] := by ext j; simp
  rw [hcomp]; fin_cases i <;> decide

private noncomputable def homology0CoordToProd :
    ((∀ i : Fin (bichromaticSimplicialReduction.nT 0),
        ℤ ⧸ Ideal.span {bichromaticSimplicialReduction.torsionFactors 0 i}) ×
      (Fin (bichromaticSimplicialReduction.nF 0) → ℤ)) ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun p :=
    (p.2 (Fin.cast bichromaticSimplicialReduction_nF_zero.symm 0),
     p.2 (Fin.cast bichromaticSimplicialReduction_nF_zero.symm 1))
  invFun q :=
    (fun i ↦ (Fin.cast bichromaticSimplicialReduction_nT_zero i).elim0,
     ![q.1, q.2] ∘ finCongr bichromaticSimplicialReduction_nF_zero)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    refine Prod.ext (funext fun i ↦ (Fin.cast bichromaticSimplicialReduction_nT_zero i).elim0) ?_
    ext j
    obtain ⟨k, rfl⟩ := (finCongr bichromaticSimplicialReduction_nF_zero).symm.surjective j
    fin_cases k <;> simp
  right_inv q := by simp

private noncomputable def homology1CoordToInt :
    ((∀ i : Fin (bichromaticSimplicialReduction.nT 1),
        ℤ ⧸ Ideal.span {bichromaticSimplicialReduction.torsionFactors 1 i}) ×
      (Fin (bichromaticSimplicialReduction.nF 1) → ℤ)) ≃ₗ[ℤ] ℤ where
  toFun p := p.2 (Fin.cast bichromaticSimplicialReduction_nF_one.symm 0)
  invFun φ :=
    (fun i ↦ (Fin.cast bichromaticSimplicialReduction_nT_one i).elim0,
     ![φ] ∘ finCongr bichromaticSimplicialReduction_nF_one)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    refine Prod.ext (funext fun i ↦ (Fin.cast bichromaticSimplicialReduction_nT_one i).elim0) ?_
    ext j
    obtain ⟨k, rfl⟩ := (finCongr bichromaticSimplicialReduction_nF_one).symm.surjective j
    fin_cases k; simp
  right_inv φ := by simp

/-- Explicit `ℤ`-linear isomorphism `(ℤ × ℤ) ≃ₗ[ℤ] HomologyModule bichromaticComplex ℤ 0`
sending `(φ₁, φ₂)` to `φ₁ • class_f0_1 + φ₂ • class_f0_2`. -/
noncomputable def bichromaticFreeHomology0Equiv :
    (ℤ × ℤ) ≃ₗ[ℤ] HomologyModule bichromaticComplex ℤ 0 where
  toFun p := p.1 • class_f0_1 + p.2 • class_f0_2
  invFun q :=
    let r := (simplicialHomologyEquiv bichromaticSimplicialReduction 0 q).2
    (r (Fin.cast bichromaticSimplicialReduction_nF_zero.symm 0),
     r (Fin.cast bichromaticSimplicialReduction_nF_zero.symm 1))
  map_add' p q := by dsimp; rw [add_smul, add_smul]; abel
  map_smul' c p := by dsimp; rw [smul_add, mul_smul, mul_smul]
  left_inv := by
    rintro ⟨φ₁, φ₂⟩
    let e := (simplicialHomologyEquiv bichromaticSimplicialReduction 0).trans homology0CoordToProd
    change e (φ₁ • class_f0_1 + φ₂ • class_f0_2) = (φ₁, φ₂)
    have he1 : e class_f0_1 = (1, 0) := by
      change homology0CoordToProd (simplicialHomologyEquiv bichromaticSimplicialReduction 0
        (homologyMk bichromaticComplex ℤ 0 f0_1)) = (1, 0)
      rw [simplicialHomologyEquiv_mk_of_blocks bichromaticSimplicialReduction 0 f0_1 0 0 _
        f0_1_eq_FBlock_mulVec]
      simp [homology0CoordToProd]
    have he2 : e class_f0_2 = (0, 1) := by
      change homology0CoordToProd (simplicialHomologyEquiv bichromaticSimplicialReduction 0
        (homologyMk bichromaticComplex ℤ 0 f0_2)) = (0, 1)
      rw [simplicialHomologyEquiv_mk_of_blocks bichromaticSimplicialReduction 0 f0_2 0 0 _
        f0_2_eq_FBlock_mulVec]
      simp [homology0CoordToProd]
    rw [map_add, map_smul, map_smul, he1, he2]; ext <;> simp
  right_inv := by
    intro q
    let e := (simplicialHomologyEquiv bichromaticSimplicialReduction 0).trans homology0CoordToProd
    apply e.injective
    have he1 : e class_f0_1 = (1, 0) := by
      change homology0CoordToProd (simplicialHomologyEquiv bichromaticSimplicialReduction 0
        (homologyMk bichromaticComplex ℤ 0 f0_1)) = (1, 0)
      rw [simplicialHomologyEquiv_mk_of_blocks bichromaticSimplicialReduction 0 f0_1 0 0 _
        f0_1_eq_FBlock_mulVec]
      simp [homology0CoordToProd]
    have he2 : e class_f0_2 = (0, 1) := by
      change homology0CoordToProd (simplicialHomologyEquiv bichromaticSimplicialReduction 0
        (homologyMk bichromaticComplex ℤ 0 f0_2)) = (0, 1)
      rw [simplicialHomologyEquiv_mk_of_blocks bichromaticSimplicialReduction 0 f0_2 0 0 _
        f0_2_eq_FBlock_mulVec]
      simp [homology0CoordToProd]
    change e ((e q).1 • class_f0_1 + (e q).2 • class_f0_2) = e q
    rw [map_add, map_smul, map_smul, he1, he2]; ext <;> simp

@[simp, grind =] lemma bichromaticFreeHomology0Equiv_apply (p : ℤ × ℤ) :
    bichromaticFreeHomology0Equiv p = p.1 • class_f0_1 + p.2 • class_f0_2 := by rfl

@[simp] theorem bichromaticFreeHomology0Equiv_symm_class_f0_1 :
    bichromaticFreeHomology0Equiv.symm class_f0_1 = (1, 0) :=
  bichromaticFreeHomology0Equiv.injective (by simp)

@[simp] theorem bichromaticFreeHomology0Equiv_symm_class_f0_2 :
    bichromaticFreeHomology0Equiv.symm class_f0_2 = (0, 1) :=
  bichromaticFreeHomology0Equiv.injective (by simp)

/-- Evaluation of `simplicialHomologyEquiv bichromaticSimplicialReduction 0` on any linear
combination `φ₁ • class_f0_1 + φ₂ • class_f0_2`. -/
theorem simplicialHomologyEquiv_bichromatic_zero_apply (φ₁ φ₂ : ℤ) :
    simplicialHomologyEquiv bichromaticSimplicialReduction 0
      (φ₁ • class_f0_1 + φ₂ • class_f0_2) =
      (fun i ↦ (Fin.cast bichromaticSimplicialReduction_nT_zero i).elim0,
       ![φ₁, φ₂] ∘ finCongr bichromaticSimplicialReduction_nF_zero) := by
  apply homology0CoordToProd.injective
  have hlhs : homology0CoordToProd (simplicialHomologyEquiv bichromaticSimplicialReduction 0
      (φ₁ • class_f0_1 + φ₂ • class_f0_2)) =
      bichromaticFreeHomology0Equiv.symm (bichromaticFreeHomology0Equiv (φ₁, φ₂)) := rfl
  rw [hlhs, LinearEquiv.symm_apply_apply]; simp [homology0CoordToProd]

/-- Explicit `ℤ`-linear isomorphism `ℤ ≃ₗ[ℤ] HomologyModule bichromaticComplex ℤ 1` sending `φ`
to `φ • class_f1_1`. -/
noncomputable def bichromaticFreeHomology1Equiv :
    ℤ ≃ₗ[ℤ] HomologyModule bichromaticComplex ℤ 1 where
  toFun φ := φ • class_f1_1
  invFun q :=
    (simplicialHomologyEquiv bichromaticSimplicialReduction 1 q).2
      (Fin.cast bichromaticSimplicialReduction_nF_one.symm 0)
  map_add' a b := by exact add_smul a b class_f1_1
  map_smul' a b := by exact mul_smul a b class_f1_1
  left_inv := by
    intro φ
    let e := (simplicialHomologyEquiv bichromaticSimplicialReduction 1).trans homology1CoordToInt
    change e (φ • class_f1_1) = φ
    have he1 : e class_f1_1 = 1 := by
      change homology1CoordToInt (simplicialHomologyEquiv bichromaticSimplicialReduction 1
        (homologyMk bichromaticComplex ℤ 1 f1_1)) = 1
      rw [simplicialHomologyEquiv_mk_of_blocks bichromaticSimplicialReduction 1 f1_1 0 0 _
        f1_1_eq_FBlock_mulVec]
      simp [homology1CoordToInt]
    rw [map_smul, he1, smul_eq_mul, mul_one]
  right_inv := by
    intro q
    let e := (simplicialHomologyEquiv bichromaticSimplicialReduction 1).trans homology1CoordToInt
    apply e.injective
    have he1 : e class_f1_1 = 1 := by
      change homology1CoordToInt (simplicialHomologyEquiv bichromaticSimplicialReduction 1
        (homologyMk bichromaticComplex ℤ 1 f1_1)) = 1
      rw [simplicialHomologyEquiv_mk_of_blocks bichromaticSimplicialReduction 1 f1_1 0 0 _
        f1_1_eq_FBlock_mulVec]
      simp [homology1CoordToInt]
    change e (e q • class_f1_1) = e q
    rw [map_smul, he1, smul_eq_mul, mul_one]

@[simp, grind =] lemma bichromaticFreeHomology1Equiv_apply (φ : ℤ) :
    bichromaticFreeHomology1Equiv φ = φ • class_f1_1 := by rfl

@[simp] theorem bichromaticFreeHomology1Equiv_symm_class_f1_1 :
    bichromaticFreeHomology1Equiv.symm class_f1_1 = 1 :=
  bichromaticFreeHomology1Equiv.injective (by simp)

@[simp] theorem smul_class_f0_1_add_smul_class_f0_2_eq_zero_iff {φ₁ φ₂ : ℤ} :
    φ₁ • class_f0_1 + φ₂ • class_f0_2 = 0 ↔ φ₁ = 0 ∧ φ₂ = 0 := by
  rw [← bichromaticFreeHomology0Equiv_apply (φ₁, φ₂), LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]

theorem class_f0_1_ne_zero : class_f0_1 ≠ 0 := by
  intro h
  have h1 : (1 : ℤ) • class_f0_1 + (0 : ℤ) • class_f0_2 = 0 := by simp [h]
  exact one_ne_zero (smul_class_f0_1_add_smul_class_f0_2_eq_zero_iff.mp h1).1

theorem class_f0_2_ne_zero : class_f0_2 ≠ 0 := by
  intro h
  have h1 : (0 : ℤ) • class_f0_1 + (1 : ℤ) • class_f0_2 = 0 := by simp [h]
  exact one_ne_zero (smul_class_f0_1_add_smul_class_f0_2_eq_zero_iff.mp h1).2

@[simp] theorem smul_class_f1_1_eq_zero_iff {φ : ℤ} :
    φ • class_f1_1 = 0 ↔ φ = 0 := by
  rw [← bichromaticFreeHomology1Equiv_apply φ, LinearEquiv.map_eq_zero_iff]

theorem class_f1_1_ne_zero : class_f1_1 ≠ 0 := by
  intro h; exact one_ne_zero (smul_class_f1_1_eq_zero_iff.mp (by simpa using h))

end SimplicialReductionAndHomologyBasis

end Papers.arxiv_2604_08166
