module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02248.CirculantMoments
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Tactic.FinCases

/-!
# Applications: Sparse $\mathbb{Z}_{64}$ DFT, Feasibility Constraints, and 2D Phase Retrieval

Formalizes Sections 5.1 and 5.4 of Matthew A. Herman and Stephen Doro, *Statistics of a
multi-factor function from its Fourier transform* (`arXiv:2605.02248`), under standard Lean
axioms:

1. **One-dimensional $\mathbb{Z}_{64}$ canonical DFT example (Section 5.1)**: symbolic formulas
   for the mean, variance, third central moment, and fourth central moment of any function on
   $\mathbb{Z}_{64}$ whose `forwardDFT` is supported on `{3, 4, 6, 10, 54, 58, 60, 61}`; exact
   rational instantiation of Table 3 (`z64Table3Spec`, `z64Table3Fn`), conjugate symmetry and
   real-valuedness, exact moments (`variance = 5586 / 625`, `centralMoment 3 = -16909434 / 10^6`,
   `centralMoment 4 = 24823530348 / 10^8`), agreement with the rounded values in Figure
   `Fig:DFT_Z64_example` and Section 5.1 (`8.94`, `-16.91`, `248.24`, `-0.63`, `3.11`), and the
   single-cosine statistics lemma (`mean = 0`, `skewness = 0`, `kurtosis = 3 / 2`) applied to the
   four modes `{3, 4, 6, 10} ⊂ ZMod 64`.
2. **Moment feasibility constraints and 2D X-ray phase retrieval (Section 5.4)**: exact
   equivalence between target third/fourth central or standardized moments and non-DC annihilating
   Fourier sums, Remark 7 normal-distribution constraints (`skewness = 0 ∧ kurtosis = 3`),
   Kronecker factorization $\boldsymbol{U}_{\mathbb{Z}_{N_1} \times \mathbb{Z}_{N_2}} =
   \boldsymbol{U}_{\mathbb{Z}_{N_1}} \otimes \boldsymbol{U}_{\mathbb{Z}_{N_2}}$, and magnitude-
   preserving candidate spectra $\hat{g}_j = |\hat{f}_j| e^{\mathfrak{i}\phi_j}$ satisfying the
   third and general $m$-th order phase-sum constraints.

## Main declarations

* `Papers.arxiv_2605_02248.z64Group`, `Papers.arxiv_2605_02248.z64SparseSupport`:
  the 1D domain $\mathbb{Z}_{64}$ and its 8-mode sparse frequency support.
* `Papers.arxiv_2605_02248.z64Table3Spec`, `Papers.arxiv_2605_02248.z64Table3Fn`:
  the exact Table 3 Fourier spectrum and its real-valued inverse DFT.
* `Papers.arxiv_2605_02248.zmod_singleCosine_stats`:
  zero mean, zero skewness, and kurtosis `3 / 2` for a single conjugate-symmetric cosine mode.
* `Papers.arxiv_2605_02248.normal_constraint_iff_annihilating`:
  Remark 7 feasibility characterization of zero skewness and normal kurtosis `3`.
* `Papers.arxiv_2605_02248.ImageGroup`, `Papers.arxiv_2605_02248.phaseSpectrum`,
  `Papers.arxiv_2605_02248.phaseCandidate`: 2D image domain, magnitude-phase spectrum, and
  Kronecker / phase-sum constraints for X-ray crystallography.

## Source correspondence (`Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`)

* Section 5.1 (`\label{Sec:1D_DFT_example}`, lines 746–802), Table 3, and Figure
  `Fig:DFT_Z64_example`:
  `z64Group`, `z64SparseSupport`, `mean_eq_zero_of_z64SparseSupport`,
  `variance_eq_sum_z64SparseSupport`, `centralMoment_three_eq_of_z64SparseSupport`,
  `centralMoment_four_eq_of_z64SparseSupport`, `z64Table3Spec`, `z64Table3Fn`,
  `variance_z64Table3Fn`, `centralMoment_three_z64Table3Fn`, `centralMoment_four_z64Table3Fn`,
  `skewness_z64Table3Fn_approx`, `kurtosis_z64Table3Fn_approx`, `zmod_singleCosine_stats`.
* Section 5.4 (`\label{Sec:FeasibilityConstraint_DFT_example}`, lines 960–995) and Remark 7:
  `centralMoment_three_eq_iff_annihilating`,
  `centralMoment_four_eq_iff_annihilating`, `normal_constraint_iff_annihilating`,
  `dftMatrix_imageGroup_eq_kronecker`, `norm_forwardDFT_phaseCandidate`,
  `centralMoment_three_phaseCandidate`, `centralMoment_phaseCandidate`.

## Formalization Notes

None in these sections.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2605_02248

/-! ### Section 5.1: One-Dimensional $\mathbb{Z}_{64}$ Canonical DFT Example -/

section Z64Domain

/-- The one-dimensional cyclic group $\mathbb{Z}_{64}$ realized as a single-factor
`MultiFactorGroup`. -/
abbrev z64Group : Type := MultiFactorGroup (fun _ : Fin 1 ↦ 64)

/-- Additive equivalence identifying `z64Group` with `ZMod 64` via the unique coordinate. -/
def z64AddEquiv : z64Group ≃+ ZMod 64 where
  toFun j := j 0
  invFun k _ := k
  left_inv j := by ext ℓ; fin_cases ℓ; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem z64AddEquiv_def : (z64AddEquiv : z64Group → ZMod 64) = fun j ↦ j 0 := by rfl

@[simp, grind =]
theorem z64AddEquiv_apply (j : z64Group) : z64AddEquiv j = j 0 := by rfl

@[simp, grind =]
theorem z64AddEquiv_symm_apply (k : ZMod 64) (ℓ : Fin 1) :
    z64AddEquiv.symm k ℓ = k := by rfl

/-- Cardinality $|\mathbb{Z}_{64}| = 64$. -/
theorem card_z64Group : Fintype.card z64Group = 64 := by
  rw [card_multiFactorGroup, Fin.prod_univ_one]

/-- Mixed-radix bijection `z64Group ≃ Fin 64`. -/
def z64FinEquiv : z64Group ≃ Fin 64 :=
  (mixedRadixEquiv (fun _ : Fin 1 ↦ 64)).trans (finCongr (Fin.prod_univ_one _))

theorem z64FinEquiv_val (j : z64Group) : (z64FinEquiv j : ℕ) = ZMod.val (j 0) := by
  change ((mixedRadixEquiv (fun _ : Fin 1 ↦ 64) j : Fin (∏ _ : Fin 1, 64)) : ℕ) = _
  rw [mixedRadixEquiv_const_val, Fin.sum_univ_one]
  simp

end Z64Domain

section Z64SparseFormulas

private def zmod64PosSupp : Finset (ZMod 64) := {3, 4, 6, 10}

private def zmod64Supp : Finset (ZMod 64) := {3, 4, 6, 10, 54, 58, 60, 61}

private def zmod64PosPairSupp : Finset (ZMod 64) :=
  {1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 16, 20}

private def zmod64PairSupp : Finset (ZMod 64) :=
  insert 0 (zmod64PosPairSupp ∪ zmod64PosPairSupp.image (-·))

private lemma neg_mem_zmod64Supp_iff (k : ZMod 64) : -k ∈ zmod64Supp ↔ k ∈ zmod64Supp := by
  revert k; decide

private lemma zmod64Supp_card : zmod64Supp.card = 8 := by decide

private lemma zero_notMem_zmod64Supp : (0 : ZMod 64) ∉ zmod64Supp := by decide

private lemma mem_zmod64Supp_decomp {x : ZMod 64} (hx : x ∈ zmod64Supp) :
    x ∈ zmod64PosSupp ∨ -x ∈ zmod64PosSupp := by
  simp only [zmod64Supp, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)

private lemma add_mem_posPair_of_pos {a b : ZMod 64}
    (ha : a ∈ zmod64PosSupp) (hb : b ∈ zmod64PosSupp) : a + b ∈ zmod64PosPairSupp := by
  simp only [zmod64PosSupp, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide

private lemma sub_mem_pair_of_pos {a b : ZMod 64}
    (ha : a ∈ zmod64PosSupp) (hb : b ∈ zmod64PosSupp) : a - b ∈ zmod64PairSupp := by
  have hmem : a - b = 0 ∨ a - b ∈ zmod64PosPairSupp ∨ b - a ∈ zmod64PosPairSupp := by
    simp only [zmod64PosSupp, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  rcases hmem with h0 | hp | hn
  · rw [h0]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
  · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.mpr ⟨b - a, hn, by abel⟩

private lemma zmod64_add_mem_pairSupp {x y : ZMod 64}
    (hx : x ∈ zmod64Supp) (hy : y ∈ zmod64Supp) : x + y ∈ zmod64PairSupp := by
  rcases mem_zmod64Supp_decomp hx with hx' | hx' <;>
    rcases mem_zmod64Supp_decomp hy with hy' | hy'
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (add_mem_posPair_of_pos hx' hy'))
  · rw [show x + y = x - (-y) by abel]
    exact sub_mem_pair_of_pos hx' hy'
  · rw [show x + y = y - (-x) by abel]
    exact sub_mem_pair_of_pos hy' hx'
  · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.mpr ⟨-x + -y, add_mem_posPair_of_pos hx' hy', by abel⟩

private lemma zmod64PosPairSupp_neg_notMem {y : ZMod 64} (hy : y ∈ zmod64PosPairSupp) :
    -y ∉ zmod64PosPairSupp ∧ -y ≠ 0 := by
  simp only [zmod64PosPairSupp, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> decide

private lemma zmod64_conv_zero_outside {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0)
    {i : ZMod 64} (hi : i ∉ zmod64PairSupp) : circularConv h h i = 0 := by
  rw [circularConv_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x ∈ zmod64Supp
  · have hix : i - x ∉ zmod64Supp := by
      intro hm
      apply hi
      have heq : i = (i - x) + x := by abel
      rw [heq]
      exact zmod64_add_mem_pairSupp hm hx
    rw [hh (i - x) hix, zero_mul]
  · rw [hh x hx, mul_zero]

private lemma zmod64_conv_eq_sum_supp (h : ZMod 64 → ℂ) (hh : ∀ k ∉ zmod64Supp, h k = 0)
    (i : ZMod 64) :
    circularConv h h i = ∑ x ∈ zmod64Supp, h (i - x) * h x := by
  rw [circularConv_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  rw [hh x hx, mul_zero]

private lemma zmod64Supp_sum_expand (F : ZMod 64 → ℂ) :
    ∑ x ∈ zmod64Supp, F x =
      F 3 + F 4 + F 6 + F 10 + F 54 + F 58 + F 60 + F 61 := by
  rw [zmod64Supp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma conv_at_0 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 0 = 2 * (h 3 * h 61 + h 4 * h 60 + h 6 * h 58 + h 10 * h 54) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [show (0 - 3 : ZMod 64) = 61 by decide, show (0 - 4 : ZMod 64) = 60 by decide,
    show (0 - 6 : ZMod 64) = 58 by decide, show (0 - 10 : ZMod 64) = 54 by decide,
    show (0 - 54 : ZMod 64) = 10 by decide, show (0 - 58 : ZMod 64) = 6 by decide,
    show (0 - 60 : ZMod 64) = 4 by decide, show (0 - 61 : ZMod 64) = 3 by decide]
  ring

private lemma conv_at_1 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 1 = 2 * (h 4 * h 61) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (1 - 3) (by decide), hh (1 - 6) (by decide), hh (1 - 10) (by decide),
    hh (1 - 54) (by decide), hh (1 - 58) (by decide), hh (1 - 60) (by decide)]
  rw [show (1 - 4 : ZMod 64) = 61 by decide, show (1 - 61 : ZMod 64) = 4 by decide]
  ring

private lemma conv_at_2 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 2 = 2 * (h 6 * h 60) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (2 - 3) (by decide), hh (2 - 4) (by decide), hh (2 - 10) (by decide),
    hh (2 - 54) (by decide), hh (2 - 58) (by decide), hh (2 - 61) (by decide)]
  rw [show (2 - 6 : ZMod 64) = 60 by decide, show (2 - 60 : ZMod 64) = 6 by decide]
  ring

private lemma conv_at_3 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 3 = 2 * (h 6 * h 61) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (3 - 3) (by decide), hh (3 - 4) (by decide), hh (3 - 10) (by decide),
    hh (3 - 54) (by decide), hh (3 - 58) (by decide), hh (3 - 60) (by decide)]
  rw [show (3 - 6 : ZMod 64) = 61 by decide, show (3 - 61 : ZMod 64) = 6 by decide]
  ring

private lemma conv_at_4 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 4 = 2 * (h 10 * h 58) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (4 - 3) (by decide), hh (4 - 4) (by decide), hh (4 - 6) (by decide),
    hh (4 - 54) (by decide), hh (4 - 60) (by decide), hh (4 - 61) (by decide)]
  rw [show (4 - 10 : ZMod 64) = 58 by decide, show (4 - 58 : ZMod 64) = 10 by decide]
  ring

private lemma conv_at_6 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 6 = h 3 ^ 2 + 2 * (h 10 * h 60) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (6 - 4) (by decide), hh (6 - 6) (by decide), hh (6 - 54) (by decide),
    hh (6 - 58) (by decide), hh (6 - 61) (by decide)]
  rw [show (6 - 3 : ZMod 64) = 3 by decide, show (6 - 10 : ZMod 64) = 60 by decide,
    show (6 - 60 : ZMod 64) = 10 by decide]
  ring

private lemma conv_at_7 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 7 = 2 * (h 3 * h 4 + h 10 * h 61) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (7 - 6) (by decide), hh (7 - 54) (by decide), hh (7 - 58) (by decide),
    hh (7 - 60) (by decide)]
  rw [show (7 - 3 : ZMod 64) = 4 by decide, show (7 - 4 : ZMod 64) = 3 by decide,
    show (7 - 10 : ZMod 64) = 61 by decide, show (7 - 61 : ZMod 64) = 10 by decide]
  ring

private lemma conv_at_8 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 8 = h 4 ^ 2 := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (8 - 3) (by decide), hh (8 - 6) (by decide), hh (8 - 10) (by decide),
    hh (8 - 54) (by decide), hh (8 - 58) (by decide), hh (8 - 60) (by decide),
    hh (8 - 61) (by decide)]
  rw [show (8 - 4 : ZMod 64) = 4 by decide]
  ring

private lemma conv_at_9 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 9 = 2 * (h 3 * h 6) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (9 - 4) (by decide), hh (9 - 10) (by decide), hh (9 - 54) (by decide),
    hh (9 - 58) (by decide), hh (9 - 60) (by decide), hh (9 - 61) (by decide)]
  rw [show (9 - 3 : ZMod 64) = 6 by decide, show (9 - 6 : ZMod 64) = 3 by decide]
  ring

private lemma conv_at_10 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 10 = 2 * (h 4 * h 6) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (10 - 3) (by decide), hh (10 - 10) (by decide), hh (10 - 54) (by decide),
    hh (10 - 58) (by decide), hh (10 - 60) (by decide), hh (10 - 61) (by decide)]
  rw [show (10 - 4 : ZMod 64) = 6 by decide, show (10 - 6 : ZMod 64) = 4 by decide]
  ring

private lemma conv_at_12 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 12 = h 6 ^ 2 := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (12 - 3) (by decide), hh (12 - 4) (by decide), hh (12 - 10) (by decide),
    hh (12 - 54) (by decide), hh (12 - 58) (by decide), hh (12 - 60) (by decide),
    hh (12 - 61) (by decide)]
  rw [show (12 - 6 : ZMod 64) = 6 by decide]
  ring

private lemma conv_at_13 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 13 = 2 * (h 3 * h 10) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (13 - 4) (by decide), hh (13 - 6) (by decide), hh (13 - 54) (by decide),
    hh (13 - 58) (by decide), hh (13 - 60) (by decide), hh (13 - 61) (by decide)]
  rw [show (13 - 3 : ZMod 64) = 10 by decide, show (13 - 10 : ZMod 64) = 3 by decide]
  ring

private lemma conv_at_14 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 14 = 2 * (h 4 * h 10) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (14 - 3) (by decide), hh (14 - 6) (by decide), hh (14 - 54) (by decide),
    hh (14 - 58) (by decide), hh (14 - 60) (by decide), hh (14 - 61) (by decide)]
  rw [show (14 - 4 : ZMod 64) = 10 by decide, show (14 - 10 : ZMod 64) = 4 by decide]
  ring

private lemma conv_at_16 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 16 = 2 * (h 6 * h 10) := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (16 - 3) (by decide), hh (16 - 4) (by decide), hh (16 - 54) (by decide),
    hh (16 - 58) (by decide), hh (16 - 60) (by decide), hh (16 - 61) (by decide)]
  rw [show (16 - 6 : ZMod 64) = 10 by decide, show (16 - 10 : ZMod 64) = 6 by decide]
  ring

private lemma conv_at_20 {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    circularConv h h 20 = h 10 ^ 2 := by
  rw [zmod64_conv_eq_sum_supp h hh, zmod64Supp_sum_expand]
  rw [hh (20 - 3) (by decide), hh (20 - 4) (by decide), hh (20 - 6) (by decide),
    hh (20 - 54) (by decide), hh (20 - 58) (by decide), hh (20 - 60) (by decide),
    hh (20 - 61) (by decide)]
  rw [show (20 - 10 : ZMod 64) = 10 by decide]
  ring

private lemma negOrder_zmod64_supp {h : ZMod 64 → ℂ} (hh : ∀ k ∉ zmod64Supp, h k = 0) :
    ∀ k ∉ zmod64Supp, negOrder h k = 0 := by
  intro k hk
  rw [negOrder_apply]
  exact hh (-k) (fun hm ↦ hk ((neg_mem_zmod64Supp_iff k).mp hm))

/-- The 8-mode sparse Fourier support `{3, 4, 6, 10, 54, 58, 60, 61} ⊂ \mathbb{Z}_{64}` of
Section 5.1. -/
def z64SparseSupport : Finset z64Group :=
  ({3, 4, 6, 10, 54, 58, 60, 61} : Finset (ZMod 64)).map z64AddEquiv.symm.toEquiv.toEmbedding

theorem z64SparseSupport_def :
    z64SparseSupport =
      ({3, 4, 6, 10, 54, 58, 60, 61} : Finset (ZMod 64)).map
        z64AddEquiv.symm.toEquiv.toEmbedding := by
  rfl

@[simp, grind =]
theorem mem_z64SparseSupport_iff (j : z64Group) :
    j ∈ z64SparseSupport ↔
      z64AddEquiv j ∈ ({3, 4, 6, 10, 54, 58, 60, 61} : Finset (ZMod 64)) := by
  rw [z64SparseSupport_def, Finset.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩; simpa using hk
  · intro hj
    refine ⟨z64AddEquiv j, hj, ?_⟩
    ext ℓ; fin_cases ℓ; rfl

theorem card_z64SparseSupport : z64SparseSupport.card = 8 := by
  rw [z64SparseSupport_def, Finset.card_map]; decide

theorem zero_notMem_z64SparseSupport : (0 : z64Group) ∉ z64SparseSupport := by
  rw [mem_z64SparseSupport_iff, map_zero]; decide

theorem neg_mem_z64SparseSupport_iff (j : z64Group) :
    -j ∈ z64SparseSupport ↔ j ∈ z64SparseSupport := by
  rw [mem_z64SparseSupport_iff, mem_z64SparseSupport_iff, map_neg]
  exact neg_mem_zmod64Supp_iff (z64AddEquiv j)

/-- Any function on $\mathbb{Z}_{64}$ whose `forwardDFT` vanishes outside `z64SparseSupport`
has zero mean: $\mu(\boldsymbol{f}) = 0$. -/
theorem mean_eq_zero_of_z64SparseSupport {f : z64Group → ℂ}
    (hsupp : ∀ j ∉ z64SparseSupport, forwardDFT f j = 0) : mean f = 0 := by
  rw [← forwardDFT_zero_eq_mean]
  exact hsupp 0 zero_notMem_z64SparseSupport

/-- Variance of any function on $\mathbb{Z}_{64}$ supported in frequency on `z64SparseSupport`
(Section 5.1, line 776). -/
theorem variance_eq_sum_z64SparseSupport {f : z64Group → ℂ}
    (hsupp : ∀ j ∉ z64SparseSupport, forwardDFT f j = 0) :
    variance f = ∑ j ∈ z64SparseSupport, ‖forwardDFT f j‖ ^ 2 := by
  rw [variance_eq_groupNorm_sq_diminished_forwardDFT, groupNorm_sq]
  calc
    (∑ j : z64Group, ‖diminishedTransform (mean f) (forwardDFT f) j‖ ^ 2) =
        ∑ j ∈ z64SparseSupport, ‖diminishedTransform (mean f) (forwardDFT f) j‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ z64SparseSupport) fun j _ hj ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0
        rw [diminishedTransform_mean_forwardDFT_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      · rw [diminishedTransform_ne_zero_apply _ _ hj0, hsupp j hj, norm_zero,
          zero_pow (by decide : 2 ≠ 0)]
    _ = ∑ j ∈ z64SparseSupport, ‖forwardDFT f j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := fun h ↦ zero_notMem_z64SparseSupport (by rwa [← h])
      rw [diminishedTransform_ne_zero_apply _ _ hj0]

/-- Expanded 8-term variance formula for any function supported on `z64SparseSupport`. -/
theorem variance_eq_expanded_z64SparseSupport {f : z64Group → ℂ}
    (hsupp : ∀ j ∉ z64SparseSupport, forwardDFT f j = 0) :
    let fHat : ZMod 64 → ℂ := fun k ↦ forwardDFT f (z64AddEquiv.symm k)
    variance f =
      ‖fHat 3‖ ^ 2 + ‖fHat 4‖ ^ 2 + ‖fHat 6‖ ^ 2 + ‖fHat 10‖ ^ 2 +
        ‖fHat 54‖ ^ 2 + ‖fHat 58‖ ^ 2 + ‖fHat 60‖ ^ 2 + ‖fHat 61‖ ^ 2 := by
  intro fHat
  rw [variance_eq_sum_z64SparseSupport hsupp, z64SparseSupport_def, Finset.sum_map]
  change ∑ k ∈ zmod64Supp, ‖fHat k‖ ^ 2 = _
  rw [zmod64Supp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma circularConv_z64_eq_zmod64 (g : z64Group → ℂ) (k : ZMod 64) :
    circularConv g g (z64AddEquiv.symm k) =
      circularConv (fun x : ZMod 64 ↦ g (z64AddEquiv.symm x))
        (fun x : ZMod 64 ↦ g (z64AddEquiv.symm x)) k := by
  rw [circularConv_apply, circularConv_apply]
  refine (Fintype.sum_equiv z64AddEquiv.symm.toEquiv _ _ fun x ↦ ?_).symm
  simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [← map_sub]

/-- Symbolic third central moment formula (Section 5.1, line 780) for any function on
$\mathbb{Z}_{64}$ whose `forwardDFT` vanishes outside `z64SparseSupport`. -/
theorem centralMoment_three_eq_of_z64SparseSupport {f : z64Group → ℂ}
    (hsupp : ∀ j ∉ z64SparseSupport, forwardDFT f j = 0) :
    let fHat : ZMod 64 → ℂ := fun k ↦ forwardDFT f (z64AddEquiv.symm k)
    centralMoment 3 f =
      3 * (fHat 3 ^ 2 * fHat 58 + fHat 6 * fHat 61 ^ 2) +
        6 * (fHat 4 * fHat 6 * fHat 54 + fHat 10 * fHat 58 * fHat 60) := by
  intro fHat
  have hmean : mean f = 0 := mean_eq_zero_of_z64SparseSupport hsupp
  have hcm : centralMoment 3 f =
      ∑ j : z64Group, circularConv (forwardDFT f) (forwardDFT f) j * forwardDFT f (-j) := by
    rw [centralMoment_eq_generalMoment_mean,
      generalMoment_eq_dotProduct_iterConv_forwardDFT 3 1 (by decide) (mean f) f, hmean,
      diminishedTransform_zero_param, iterConv_succ, iterConv_one, iterConv_one, dotProduct]
    simp [negOrder_apply]
  have hsupp' : ∀ k ∉ zmod64Supp, fHat k = 0 := by
    intro k hk
    apply hsupp (z64AddEquiv.symm k)
    rw [mem_z64SparseSupport_iff, AddEquiv.apply_symm_apply]
    exact hk
  have hzmod : centralMoment 3 f =
      ∑ k ∈ zmod64Supp, circularConv fHat fHat k * fHat (-k) := by
    rw [hcm]
    have heq :
        (∑ j : z64Group, circularConv (forwardDFT f) (forwardDFT f) j * forwardDFT f (-j)) =
          ∑ k : ZMod 64, circularConv fHat fHat k * fHat (-k) := by
      refine (Fintype.sum_equiv z64AddEquiv.symm.toEquiv _ _ fun k ↦ ?_).symm
      simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, circularConv_z64_eq_zmod64,
        ← map_neg]
      rfl
    rw [heq]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [hsupp' (-k) (fun hm ↦ hk ((neg_mem_zmod64Supp_iff k).mp hm)), mul_zero]
  rw [hzmod, zmod64Supp_sum_expand]
  have hnsupp := negOrder_zmod64_supp hsupp'
  have hconv_neg : ∀ a : ZMod 64,
      circularConv fHat fHat (-a) = circularConv (negOrder fHat) (negOrder fHat) a := fun a ↦ by
    rw [← negOrder_circularConv, negOrder_apply]
  have hc54 :
      circularConv fHat fHat 54 = circularConv (negOrder fHat) (negOrder fHat) 10 := by
    rw [show (54 : ZMod 64) = -10 by decide, hconv_neg]
  have hc58 :
      circularConv fHat fHat 58 = circularConv (negOrder fHat) (negOrder fHat) 6 := by
    rw [show (58 : ZMod 64) = -6 by decide, hconv_neg]
  have hc60 :
      circularConv fHat fHat 60 = circularConv (negOrder fHat) (negOrder fHat) 4 := by
    rw [show (60 : ZMod 64) = -4 by decide, hconv_neg]
  have hc61 :
      circularConv fHat fHat 61 = circularConv (negOrder fHat) (negOrder fHat) 3 := by
    rw [show (61 : ZMod 64) = -3 by decide, hconv_neg]
  rw [conv_at_3 hsupp', conv_at_4 hsupp', conv_at_6 hsupp', conv_at_10 hsupp',
    hc54, hc58, hc60, hc61, conv_at_3 hnsupp, conv_at_4 hnsupp, conv_at_6 hnsupp,
    conv_at_10 hnsupp]
  simp only [negOrder_apply,
    show (-3 : ZMod 64) = 61 by decide, show (-4 : ZMod 64) = 60 by decide,
    show (-6 : ZMod 64) = 58 by decide, show (-10 : ZMod 64) = 54 by decide,
    show (-54 : ZMod 64) = 10 by decide, show (-58 : ZMod 64) = 6 by decide,
    show (-60 : ZMod 64) = 4 by decide, show (-61 : ZMod 64) = 3 by decide]
  ring

/-- Symbolic fourth central moment formula (Section 5.1, lines 784–789) for any function on
$\mathbb{Z}_{64}$ whose `forwardDFT` vanishes outside `z64SparseSupport`. -/
theorem centralMoment_four_eq_of_z64SparseSupport {f : z64Group → ℂ}
    (hsupp : ∀ j ∉ z64SparseSupport, forwardDFT f j = 0) :
    let fHat : ZMod 64 → ℂ := fun k ↦ forwardDFT f (z64AddEquiv.symm k)
    centralMoment 4 f =
      6 * (fHat 3 ^ 2 * fHat 61 ^ 2 + fHat 4 ^ 2 * fHat 60 ^ 2 +
          fHat 6 ^ 2 * fHat 58 ^ 2 + fHat 10 ^ 2 * fHat 54 ^ 2) +
        12 * (fHat 3 ^ 2 * fHat 4 * fHat 54 + fHat 10 * fHat 60 * fHat 61 ^ 2) +
        24 * (fHat 3 * fHat 4 * fHat 60 * fHat 61 + fHat 3 * fHat 6 * fHat 58 * fHat 61 +
          fHat 3 * fHat 10 * fHat 54 * fHat 61 + fHat 4 * fHat 6 * fHat 58 * fHat 60 +
          fHat 4 * fHat 10 * fHat 54 * fHat 60 + fHat 6 * fHat 10 * fHat 54 * fHat 58) := by
  intro fHat
  have hmean : mean f = 0 := mean_eq_zero_of_z64SparseSupport hsupp
  have hcm : centralMoment 4 f =
      ∑ j : z64Group,
        circularConv (forwardDFT f) (forwardDFT f) j *
          circularConv (forwardDFT f) (forwardDFT f) (-j) := by
    rw [centralMoment_eq_generalMoment_mean,
      generalMoment_eq_dotProduct_iterConv_forwardDFT 4 2 (by decide) (mean f) f, hmean,
      diminishedTransform_zero_param, show 4 - 2 = 2 by rfl, ← negOrder_iterConv,
      iterConv_succ, iterConv_one, dotProduct]
    simp [negOrder_apply]
  have hsupp' : ∀ k ∉ zmod64Supp, fHat k = 0 := by
    intro k hk
    apply hsupp (z64AddEquiv.symm k)
    rw [mem_z64SparseSupport_iff, AddEquiv.apply_symm_apply]
    exact hk
  have hsum_zmod : centralMoment 4 f =
      ∑ k : ZMod 64, circularConv fHat fHat k * circularConv fHat fHat (-k) := by
    rw [hcm]
    refine (Fintype.sum_equiv z64AddEquiv.symm.toEquiv _ _ fun k ↦ ?_).symm
    simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_neg, circularConv_z64_eq_zmod64]
    rfl
  have hsub : centralMoment 4 f =
      ∑ k ∈ zmod64PairSupp, circularConv fHat fHat k * circularConv fHat fHat (-k) := by
    rw [hsum_zmod]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [zmod64_conv_zero_outside hsupp' hk, zero_mul]
  have hpair_eq : zmod64PairSupp =
      insert 0 (zmod64PosPairSupp ∪ zmod64PosPairSupp.image (-·)) := rfl
  have hdisj : Disjoint zmod64PosPairSupp (zmod64PosPairSupp.image (-·)) := by
    refine Finset.disjoint_left.mpr fun x hx hneg ↦ ?_
    rcases Finset.mem_image.mp hneg with ⟨y, hy, rfl⟩
    exact (zmod64PosPairSupp_neg_notMem hy).1 hx
  have h0not : (0 : ZMod 64) ∉ zmod64PosPairSupp ∪ zmod64PosPairSupp.image (-·) := by
    rw [Finset.mem_union, not_or]
    refine ⟨by decide, fun hneg ↦ ?_⟩
    rcases Finset.mem_image.mp hneg with ⟨y, hy, heq⟩
    exact (zmod64PosPairSupp_neg_notMem hy).2 heq
  have hsplit : centralMoment 4 f =
      circularConv fHat fHat 0 * circularConv fHat fHat 0 +
        2 * ∑ k ∈ zmod64PosPairSupp,
          circularConv fHat fHat k * circularConv (negOrder fHat) (negOrder fHat) k := by
    rw [hsub, hpair_eq, Finset.sum_insert h0not, Finset.sum_union hdisj, neg_zero]
    have himg : (∑ k ∈ zmod64PosPairSupp.image (-·),
        circularConv fHat fHat k * circularConv fHat fHat (-k)) =
        ∑ k ∈ zmod64PosPairSupp, circularConv fHat fHat k * circularConv fHat fHat (-k) := by
      rw [Finset.sum_image (fun x _ y _ h ↦ neg_inj.mp h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_neg, mul_comm]
    rw [himg, ← two_mul]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← negOrder_circularConv, negOrder_apply]
  rw [hsplit]
  have hnsupp := negOrder_zmod64_supp hsupp'
  have hpos_expand : ∀ F : ZMod 64 → ℂ,
      ∑ k ∈ zmod64PosPairSupp, F k =
        F 1 + F 2 + F 3 + F 4 + F 6 + F 7 + F 8 + F 9 + F 10 + F 12 + F 13 + F 14 +
          F 16 + F 20 := by
    intro F
    rw [zmod64PosPairSupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hpos_expand]
  rw [conv_at_0 hsupp', conv_at_1 hsupp', conv_at_2 hsupp', conv_at_3 hsupp',
    conv_at_4 hsupp', conv_at_6 hsupp', conv_at_7 hsupp', conv_at_8 hsupp',
    conv_at_9 hsupp', conv_at_10 hsupp', conv_at_12 hsupp', conv_at_13 hsupp',
    conv_at_14 hsupp', conv_at_16 hsupp', conv_at_20 hsupp']
  rw [conv_at_1 hnsupp, conv_at_2 hnsupp, conv_at_3 hnsupp, conv_at_4 hnsupp,
    conv_at_6 hnsupp, conv_at_7 hnsupp, conv_at_8 hnsupp, conv_at_9 hnsupp,
    conv_at_10 hnsupp, conv_at_12 hnsupp, conv_at_13 hnsupp, conv_at_14 hnsupp,
    conv_at_16 hnsupp, conv_at_20 hnsupp]
  simp only [negOrder_apply,
    show (-3 : ZMod 64) = 61 by decide, show (-4 : ZMod 64) = 60 by decide,
    show (-6 : ZMod 64) = 58 by decide, show (-10 : ZMod 64) = 54 by decide,
    show (-58 : ZMod 64) = 6 by decide, show (-60 : ZMod 64) = 4 by decide,
    show (-61 : ZMod 64) = 3 by decide]
  ring

end Z64SparseFormulas

section Z64Table3

/-- Exact rational Fourier spectrum from Table 3 (`Tab:DFT_Z64_example_8Fourier_coef`,
lines 751–763) on $\mathbb{Z}_{64}$. -/
noncomputable def z64Table3Spec (j : z64Group) : ℂ :=
  let k : ZMod 64 := j 0
  if k = 3 then 122 / 100 + (19 / 100) * Complex.I
  else if k = 4 then -39 / 100 - (115 / 100) * Complex.I
  else if k = 6 then -69 / 100 - (24 / 100) * Complex.I
  else if k = 10 then 12 / 100 - (96 / 100) * Complex.I
  else if k = 54 then 12 / 100 + (96 / 100) * Complex.I
  else if k = 58 then -69 / 100 + (24 / 100) * Complex.I
  else if k = 60 then -39 / 100 + (115 / 100) * Complex.I
  else if k = 61 then 122 / 100 - (19 / 100) * Complex.I
  else 0

theorem z64Table3Spec_def :
    z64Table3Spec = fun j : z64Group ↦
      let k : ZMod 64 := j 0
      if k = 3 then 122 / 100 + (19 / 100) * Complex.I
      else if k = 4 then -39 / 100 - (115 / 100) * Complex.I
      else if k = 6 then -69 / 100 - (24 / 100) * Complex.I
      else if k = 10 then 12 / 100 - (96 / 100) * Complex.I
      else if k = 54 then 12 / 100 + (96 / 100) * Complex.I
      else if k = 58 then -69 / 100 + (24 / 100) * Complex.I
      else if k = 60 then -39 / 100 + (115 / 100) * Complex.I
      else if k = 61 then 122 / 100 - (19 / 100) * Complex.I
      else 0 := by rfl

private lemma z64Table3Spec_eval (k : ZMod 64) :
    z64Table3Spec (z64AddEquiv.symm k) =
      if k = 3 then 122 / 100 + (19 / 100) * Complex.I
      else if k = 4 then -39 / 100 - (115 / 100) * Complex.I
      else if k = 6 then -69 / 100 - (24 / 100) * Complex.I
      else if k = 10 then 12 / 100 - (96 / 100) * Complex.I
      else if k = 54 then 12 / 100 + (96 / 100) * Complex.I
      else if k = 58 then -69 / 100 + (24 / 100) * Complex.I
      else if k = 60 then -39 / 100 + (115 / 100) * Complex.I
      else if k = 61 then 122 / 100 - (19 / 100) * Complex.I
      else 0 := by
  rw [z64Table3Spec_def]; rfl

@[simp] theorem z64Table3Spec_3 :
    z64Table3Spec (z64AddEquiv.symm 3) = 122 / 100 + (19 / 100) * Complex.I := by
  rw [z64Table3Spec_eval]; simp

@[simp] theorem z64Table3Spec_4 :
    z64Table3Spec (z64AddEquiv.symm 4) = -39 / 100 - (115 / 100) * Complex.I := by
  rw [z64Table3Spec_eval]; simp [show (4 : ZMod 64) ≠ 3 by decide]

@[simp] theorem z64Table3Spec_6 :
    z64Table3Spec (z64AddEquiv.symm 6) = -69 / 100 - (24 / 100) * Complex.I := by
  rw [z64Table3Spec_eval]
  simp [show (6 : ZMod 64) ≠ 3 by decide, show (6 : ZMod 64) ≠ 4 by decide]

@[simp] theorem z64Table3Spec_10 :
    z64Table3Spec (z64AddEquiv.symm 10) = 12 / 100 - (96 / 100) * Complex.I := by
  rw [z64Table3Spec_eval]
  simp [show (10 : ZMod 64) ≠ 3 by decide, show (10 : ZMod 64) ≠ 4 by decide,
    show (10 : ZMod 64) ≠ 6 by decide]

@[simp] theorem z64Table3Spec_54 :
    z64Table3Spec (z64AddEquiv.symm 54) = 12 / 100 + (96 / 100) * Complex.I := by
  rw [z64Table3Spec_eval]
  simp [show (54 : ZMod 64) ≠ 3 by decide, show (54 : ZMod 64) ≠ 4 by decide,
    show (54 : ZMod 64) ≠ 6 by decide, show (54 : ZMod 64) ≠ 10 by decide]

@[simp] theorem z64Table3Spec_58 :
    z64Table3Spec (z64AddEquiv.symm 58) = -69 / 100 + (24 / 100) * Complex.I := by
  rw [z64Table3Spec_eval]
  simp [show (58 : ZMod 64) ≠ 3 by decide, show (58 : ZMod 64) ≠ 4 by decide,
    show (58 : ZMod 64) ≠ 6 by decide, show (58 : ZMod 64) ≠ 10 by decide,
    show (58 : ZMod 64) ≠ 54 by decide]

@[simp] theorem z64Table3Spec_60 :
    z64Table3Spec (z64AddEquiv.symm 60) = -39 / 100 + (115 / 100) * Complex.I := by
  rw [z64Table3Spec_eval]
  simp [show (60 : ZMod 64) ≠ 3 by decide, show (60 : ZMod 64) ≠ 4 by decide,
    show (60 : ZMod 64) ≠ 6 by decide, show (60 : ZMod 64) ≠ 10 by decide,
    show (60 : ZMod 64) ≠ 54 by decide, show (60 : ZMod 64) ≠ 58 by decide]

@[simp] theorem z64Table3Spec_61 :
    z64Table3Spec (z64AddEquiv.symm 61) = 122 / 100 - (19 / 100) * Complex.I := by
  rw [z64Table3Spec_eval]
  simp [show (61 : ZMod 64) ≠ 3 by decide, show (61 : ZMod 64) ≠ 4 by decide,
    show (61 : ZMod 64) ≠ 6 by decide, show (61 : ZMod 64) ≠ 10 by decide,
    show (61 : ZMod 64) ≠ 54 by decide, show (61 : ZMod 64) ≠ 58 by decide,
    show (61 : ZMod 64) ≠ 60 by decide]

theorem z64Table3Spec_eq_zero_of_notMem {j : z64Group} (hj : j ∉ z64SparseSupport) :
    z64Table3Spec j = 0 := by
  rw [mem_z64SparseSupport_iff, z64AddEquiv_apply] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rcases hj with ⟨h3, h4, h6, h10, h54, h58, h60, h61⟩
  rw [z64Table3Spec_def]
  simp [h3, h4, h6, h10, h54, h58, h60, h61]

/-- The 1D test function $\boldsymbol{f} = \mathcal{F}^{-1}(\hat{\boldsymbol{f}})$ on
$\mathbb{Z}_{64}$ synthesized from Table 3 (`z64Table3Spec`). -/
noncomputable def z64Table3Fn : z64Group → ℂ := inverseDFT z64Table3Spec

theorem z64Table3Fn_def : z64Table3Fn = inverseDFT z64Table3Spec := by rfl

theorem forwardDFT_z64Table3Fn : forwardDFT z64Table3Fn = z64Table3Spec :=
  forwardDFT_inverseDFT z64Table3Spec

theorem isFourierPair_z64Table3 : IsFourierPair z64Table3Fn z64Table3Spec :=
  (isFourierPair_iff z64Table3Fn z64Table3Spec).mpr forwardDFT_z64Table3Fn.symm

theorem forwardDFT_z64Table3Fn_notMem {j : z64Group} (hj : j ∉ z64SparseSupport) :
    forwardDFT z64Table3Fn j = 0 := by
  rw [forwardDFT_z64Table3Fn]
  exact z64Table3Spec_eq_zero_of_notMem hj

/-- Conjugate symmetry of Table 3: $\hat{\boldsymbol{f}}_\ominus =
\overline{\hat{\boldsymbol{f}}}$. -/
theorem negOrder_z64Table3Spec : negOrder z64Table3Spec = star z64Table3Spec := by
  ext j
  rw [negOrder_apply, Pi.star_apply, RCLike.star_def]
  by_cases hj : j ∈ z64SparseSupport
  · rw [mem_z64SparseSupport_iff, z64AddEquiv_apply] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    have hj_eq : j = z64AddEquiv.symm (j 0) := by ext ℓ; fin_cases ℓ; rfl
    rcases hj with h | h | h | h | h | h | h | h
    · rw [hj_eq, h, ← map_neg, show (-3 : ZMod 64) = 61 by decide, z64Table3Spec_61,
        z64Table3Spec_3]
      simp [map_ofNat, Complex.conj_I]; ring
    · rw [hj_eq, h, ← map_neg, show (-4 : ZMod 64) = 60 by decide, z64Table3Spec_60,
        z64Table3Spec_4]
      simp [map_ofNat, Complex.conj_I]
    · rw [hj_eq, h, ← map_neg, show (-6 : ZMod 64) = 58 by decide, z64Table3Spec_58,
        z64Table3Spec_6]
      simp [map_ofNat, Complex.conj_I]
    · rw [hj_eq, h, ← map_neg, show (-10 : ZMod 64) = 54 by decide, z64Table3Spec_54,
        z64Table3Spec_10]
      simp [map_ofNat, Complex.conj_I]
    · rw [hj_eq, h, ← map_neg, show (-54 : ZMod 64) = 10 by decide, z64Table3Spec_10,
        z64Table3Spec_54]
      simp [map_ofNat, Complex.conj_I]; ring
    · rw [hj_eq, h, ← map_neg, show (-58 : ZMod 64) = 6 by decide, z64Table3Spec_6,
        z64Table3Spec_58]
      simp [map_ofNat, Complex.conj_I]; ring
    · rw [hj_eq, h, ← map_neg, show (-60 : ZMod 64) = 4 by decide, z64Table3Spec_4,
        z64Table3Spec_60]
      simp [map_ofNat, Complex.conj_I]; ring
    · rw [hj_eq, h, ← map_neg, show (-61 : ZMod 64) = 3 by decide, z64Table3Spec_3,
        z64Table3Spec_61]
      simp [map_ofNat, Complex.conj_I]
  · have hnj : -j ∉ z64SparseSupport := fun hm ↦ hj ((neg_mem_z64SparseSupport_iff j).mp hm)
    rw [z64Table3Spec_eq_zero_of_notMem hnj, z64Table3Spec_eq_zero_of_notMem hj, map_zero]

/-- `z64Table3Fn` is real-valued: $\overline{\boldsymbol{f}} = \boldsymbol{f}$. -/
theorem star_z64Table3Fn : star z64Table3Fn = z64Table3Fn := by
  have hf : forwardDFT (star z64Table3Fn) = forwardDFT z64Table3Fn := by
    rw [forwardDFT_star, forwardDFT_z64Table3Fn, ← negOrder_z64Table3Spec, negOrder_negOrder]
  calc star z64Table3Fn
      = inverseDFT (forwardDFT (star z64Table3Fn)) := (inverseDFT_forwardDFT _).symm
    _ = inverseDFT (forwardDFT z64Table3Fn) := by rw [hf]
    _ = z64Table3Fn := inverseDFT_forwardDFT _

theorem z64Table3Fn_im_eq_zero (i : z64Group) : (z64Table3Fn i).im = 0 := by
  have h := congr_fun star_z64Table3Fn i
  rwa [Pi.star_apply, RCLike.star_def, Complex.conj_eq_iff_im] at h

/-- Exact mean of `z64Table3Fn`: $\mu = 0$. -/
theorem mean_z64Table3Fn : mean z64Table3Fn = 0 :=
  mean_eq_zero_of_z64SparseSupport fun _ ↦ forwardDFT_z64Table3Fn_notMem

private lemma norm_sq_complex_add_mul_I (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma norm_sq_complex_sub_mul_I (a b : ℝ) :
    ‖(a : ℂ) - (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  simpa [sub_eq_add_neg, neg_mul] using norm_sq_complex_add_mul_I a (-b)

/-- Exact rational variance of `z64Table3Fn`: $\sigma^2 = 5586 / 625 = 8.9376$. -/
theorem variance_z64Table3Fn : variance z64Table3Fn = 5586 / 625 := by
  have hvar := variance_eq_expanded_z64SparseSupport fun _ ↦ forwardDFT_z64Table3Fn_notMem
  dsimp only at hvar
  simp_rw [forwardDFT_z64Table3Fn] at hvar
  rw [hvar, z64Table3Spec_3, z64Table3Spec_4, z64Table3Spec_6, z64Table3Spec_10,
    z64Table3Spec_54, z64Table3Spec_58, z64Table3Spec_60, z64Table3Spec_61]
  have hn1 : ‖(122 / 100 : ℂ) + 19 / 100 * Complex.I‖ ^ 2 =
      (122 / 100 : ℝ) ^ 2 + (19 / 100) ^ 2 := by
    simpa using norm_sq_complex_add_mul_I (122 / 100) (19 / 100)
  have hn2 : ‖(-39 / 100 : ℂ) - 115 / 100 * Complex.I‖ ^ 2 =
      (-39 / 100 : ℝ) ^ 2 + (115 / 100) ^ 2 := by
    simpa using norm_sq_complex_sub_mul_I (-39 / 100) (115 / 100)
  have hn3 : ‖(-69 / 100 : ℂ) - 24 / 100 * Complex.I‖ ^ 2 =
      (-69 / 100 : ℝ) ^ 2 + (24 / 100) ^ 2 := by
    simpa using norm_sq_complex_sub_mul_I (-69 / 100) (24 / 100)
  have hn4 : ‖(12 / 100 : ℂ) - 96 / 100 * Complex.I‖ ^ 2 =
      (12 / 100 : ℝ) ^ 2 + (96 / 100) ^ 2 := by
    simpa using norm_sq_complex_sub_mul_I (12 / 100) (96 / 100)
  have hn5 : ‖(12 / 100 : ℂ) + 96 / 100 * Complex.I‖ ^ 2 =
      (12 / 100 : ℝ) ^ 2 + (96 / 100) ^ 2 := by
    simpa using norm_sq_complex_add_mul_I (12 / 100) (96 / 100)
  have hn6 : ‖(-69 / 100 : ℂ) + 24 / 100 * Complex.I‖ ^ 2 =
      (-69 / 100 : ℝ) ^ 2 + (24 / 100) ^ 2 := by
    simpa using norm_sq_complex_add_mul_I (-69 / 100) (24 / 100)
  have hn7 : ‖(-39 / 100 : ℂ) + 115 / 100 * Complex.I‖ ^ 2 =
      (-39 / 100 : ℝ) ^ 2 + (115 / 100) ^ 2 := by
    simpa using norm_sq_complex_add_mul_I (-39 / 100) (115 / 100)
  have hn8 : ‖(122 / 100 : ℂ) - 19 / 100 * Complex.I‖ ^ 2 =
      (122 / 100 : ℝ) ^ 2 + (19 / 100) ^ 2 := by
    simpa using norm_sq_complex_sub_mul_I (122 / 100) (19 / 100)
  rw [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]
  norm_num

/-- Second central moment of `z64Table3Fn`: $\mu_2 = \sigma^2 = 5586 / 625$. -/
theorem centralMoment_two_z64Table3Fn : centralMoment 2 z64Table3Fn = (5586 / 625 : ℂ) := by
  have hreal : z64Table3Fn = fun i ↦ ((z64Table3Fn i).re : ℂ) := by
    ext i
    exact Complex.ext rfl (z64Table3Fn_im_eq_zero i)
  rw [hreal, centralMoment_two_ofReal, ← hreal, variance_z64Table3Fn]
  push_cast
  rfl

/-- Exact rational third central moment of `z64Table3Fn`:
$\mu_3 = -16909434 / 10^6 = -16.909434$. -/
theorem centralMoment_three_z64Table3Fn :
    centralMoment 3 z64Table3Fn = (-16909434 / 1000000 : ℂ) := by
  have hcm := centralMoment_three_eq_of_z64SparseSupport fun _ ↦ forwardDFT_z64Table3Fn_notMem
  dsimp only at hcm
  simp_rw [forwardDFT_z64Table3Fn] at hcm
  rw [hcm, z64Table3Spec_3, z64Table3Spec_4, z64Table3Spec_6, z64Table3Spec_10,
    z64Table3Spec_54, z64Table3Spec_58, z64Table3Spec_60, z64Table3Spec_61]
  apply Complex.ext <;> simp [sq] <;> norm_num

/-- Exact rational fourth central moment of `z64Table3Fn`:
$\mu_4 = 24823530348 / 10^8 = 248.23530348$. -/
theorem centralMoment_four_z64Table3Fn :
    centralMoment 4 z64Table3Fn = (24823530348 / 100000000 : ℂ) := by
  have hcm := centralMoment_four_eq_of_z64SparseSupport fun _ ↦ forwardDFT_z64Table3Fn_notMem
  dsimp only at hcm
  simp_rw [forwardDFT_z64Table3Fn] at hcm
  rw [hcm, z64Table3Spec_3, z64Table3Spec_4, z64Table3Spec_6, z64Table3Spec_10,
    z64Table3Spec_54, z64Table3Spec_58, z64Table3Spec_60, z64Table3Spec_61]
  apply Complex.ext <;> simp [sq] <;> norm_num

/-- Rounded variance agreement (`8.94`, Figure `Fig:DFT_Z64_example` and line 792). -/
theorem variance_z64Table3Fn_approx :
    894 / 100 - 1 / 200 < variance z64Table3Fn ∧
      variance z64Table3Fn < 894 / 100 + 1 / 200 := by
  rw [variance_z64Table3Fn]
  constructor <;> norm_num

/-- Rounded third central moment agreement (`-16.91`, Figure `Fig:DFT_Z64_example` and
line 792). -/
theorem centralMoment_three_z64Table3Fn_approx :
    (centralMoment 3 z64Table3Fn).im = 0 ∧
      |(centralMoment 3 z64Table3Fn).re - (-1691 / 100)| < 1 / 200 := by
  rw [centralMoment_three_z64Table3Fn]
  constructor <;> norm_num

/-- Rounded fourth central moment agreement (`248.24`, Figure `Fig:DFT_Z64_example` and
line 792). -/
theorem centralMoment_four_z64Table3Fn_approx :
    (centralMoment 4 z64Table3Fn).im = 0 ∧
      |(centralMoment 4 z64Table3Fn).re - 24824 / 100| < 1 / 200 := by
  rw [centralMoment_four_z64Table3Fn]
  constructor <;> norm_num

/-- Rounded skewness agreement (`-0.63`, line 798). -/
theorem skewness_z64Table3Fn_approx :
    (skewness z64Table3Fn).im = 0 ∧ |(skewness z64Table3Fn).re - (-63 / 100)| < 1 / 200 := by
  have hsd : stdDev z64Table3Fn = Real.sqrt (5586 / 625) := by
    rw [stdDev_def, variance_z64Table3Fn]
  have hlo : (747 / 250 : ℝ) < stdDev z64Table3Fn := by
    rw [hsd, Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : stdDev z64Table3Fn < 748 / 250 := by
    rw [hsd, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hskew : skewness z64Table3Fn =
      (((-16909434 / 1000000 : ℝ) / stdDev z64Table3Fn ^ 3 : ℝ) : ℂ) := by
    rw [skewness_def, centralMoment_three_z64Table3Fn]
    push_cast
    rfl
  rw [hskew]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re, abs_lt]
  have hpow_lo : (747 / 250 : ℝ) ^ 3 < stdDev z64Table3Fn ^ 3 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by decide)
  have hpow_hi : stdDev z64Table3Fn ^ 3 < (748 / 250 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hhi (stdDev_nonneg _) (by decide)
  have hpow_pos : 0 < stdDev z64Table3Fn ^ 3 := by
    linarith [show (0 : ℝ) < (747 / 250 : ℝ) ^ 3 by norm_num]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpow_pos]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpow_pos]
    linarith

/-- Rounded Pearson kurtosis agreement (`3.11`, line 799). -/
theorem kurtosis_z64Table3Fn_approx :
    (kurtosis z64Table3Fn).im = 0 ∧ |(kurtosis z64Table3Fn).re - 311 / 100| < 1 / 200 := by
  have hpow4 : (stdDev z64Table3Fn : ℂ) ^ 4 = ((5586 / 625 : ℝ) ^ 2 : ℂ) := by
    have h4 : stdDev z64Table3Fn ^ 4 = (stdDev z64Table3Fn ^ 2) ^ 2 := by ring
    rw [← Complex.ofReal_pow, h4, stdDev_sq, variance_z64Table3Fn]
    push_cast
    rfl
  have hkurt : kurtosis z64Table3Fn =
      (((24823530348 / 100000000 : ℝ) / (5586 / 625 : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [kurtosis_def, centralMoment_four_z64Table3Fn, hpow4]
    push_cast
    rfl
  rw [hkurt]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  norm_num

end Z64Table3

section SingleCosine

private lemma nsmul_two_eq_add_self {G : Type*} [AddCommMonoid G] (k : G) : 2 • k = k + k := by
  rw [two_nsmul]

private lemma nsmul_three_eq_add {G : Type*} [AddCommMonoid G] (k : G) :
    3 • k = k + k + k := by
  rw [succ_nsmul, two_nsmul]

private lemma nsmul_four_eq_add {G : Type*} [AddCommMonoid G] (k : G) :
    4 • k = k + k + k + k := by
  rw [succ_nsmul, succ_nsmul, two_nsmul]

private lemma ne_neg_of_two_nsmul_ne_zero {G : Type*} [AddCommGroup G] {k : G}
    (hk2 : 2 • k ≠ 0) : k ≠ -k := by
  intro h
  apply hk2
  rw [nsmul_two_eq_add_self]
  conv_lhs => rhs; rw [h]
  exact add_neg_cancel k

private lemma sum_fin_four_two_set {G : Type*} [Fintype G] [DecidableEq G] (a b : G)
    (F : (Fin 4 → G) → ℂ) (hzero : ∀ j : Fin 4 → G, (∃ q, j q ≠ a ∧ j q ≠ b) → F j = 0) :
    ∑ j : Fin 4 → G, F j =
      ∑ x₀ ∈ ({a, b} : Finset G), ∑ x₁ ∈ ({a, b} : Finset G),
        ∑ x₂ ∈ ({a, b} : Finset G), ∑ x₃ ∈ ({a, b} : Finset G), F ![x₀, x₁, x₂, x₃] := by
  let e : (Fin 4 → G) ≃ G × G × G × G :=
    { toFun := fun j ↦ (j 0, j 1, j 2, j 3)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      left_inv := fun j ↦ by ext q; fin_cases q <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  have h1 : ∑ j : Fin 4 → G, F j =
      ∑ x₀ : G, ∑ x₁ : G, ∑ x₂ : G, ∑ x₃ : G, F ![x₀, x₁, x₂, x₃] := by
    refine (Fintype.sum_equiv e F (fun p ↦ F ![p.1, p.2.1, p.2.2.1, p.2.2.2])
      fun j ↦ ?_).trans ?_
    · congr 1; ext q; fin_cases q <;> rfl
    · simp only [Fintype.sum_prod_type]
  rw [h1]
  let S : Finset G := {a, b}
  have hr3 : ∀ x₀ x₁ x₂ : G,
      (∑ x₃ : G, F ![x₀, x₁, x₂, x₃]) = ∑ x₃ ∈ S, F ![x₀, x₁, x₂, x₃] := by
    intro x₀ x₁ x₂
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x₃ _ hx₃ ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx₃
    exact hzero ![x₀, x₁, x₂, x₃] ⟨3, hx₃.1, hx₃.2⟩
  have hr2 : ∀ x₀ x₁ : G,
      (∑ x₂ : G, ∑ x₃ ∈ S, F ![x₀, x₁, x₂, x₃]) =
        ∑ x₂ ∈ S, ∑ x₃ ∈ S, F ![x₀, x₁, x₂, x₃] := by
    intro x₀ x₁
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x₂ _ hx₂ ↦
      Finset.sum_eq_zero fun x₃ _ ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂
    exact hzero ![x₀, x₁, x₂, x₃] ⟨2, hx₂.1, hx₂.2⟩
  have hr1 : ∀ x₀ : G,
      (∑ x₁ : G, ∑ x₂ ∈ S, ∑ x₃ ∈ S, F ![x₀, x₁, x₂, x₃]) =
        ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, F ![x₀, x₁, x₂, x₃] := by
    intro x₀
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x₁ _ hx₁ ↦
      Finset.sum_eq_zero fun x₂ _ ↦ Finset.sum_eq_zero fun x₃ _ ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁
    exact hzero ![x₀, x₁, x₂, x₃] ⟨1, hx₁.1, hx₁.2⟩
  simp_rw [hr3, hr2, hr1]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun x₀ _ hx₀ ↦
    Finset.sum_eq_zero fun x₁ _ ↦ Finset.sum_eq_zero fun x₂ _ ↦
      Finset.sum_eq_zero fun x₃ _ ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₀
  exact hzero ![x₀, x₁, x₂, x₃] ⟨0, hx₀.1, hx₀.2⟩

/-- Single-cosine remark (Section 5.1, line 801) on any `MultiFactorGroup`: a conjugate-symmetric
single-frequency cosine mode at $k$ with $k, 2k, 3k, 4k \ne 0$ and $c \ne 0$ has mean $0$,
skewness $0$, and kurtosis $3 / 2$. -/
theorem multiFactor_singleCosine_stats {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]
    (k : MultiFactorGroup N) (hk1 : k ≠ 0) (hk2 : 2 • k ≠ 0) (hk3 : 3 • k ≠ 0) (hk4 : 4 • k ≠ 0)
    {c : ℂ} (hc : c ≠ 0) :
    let f := inverseDFT (c • stdBasis k + star c • stdBasis (-k))
    mean f = 0 ∧ variance f = 2 * ‖c‖ ^ 2 ∧ skewness f = 0 ∧ kurtosis f = 3 / 2 := by
  classical
  intro f
  let fHat : MultiFactorGroup N → ℂ := c • stdBasis k + star c • stdBasis (-k)
  have hf_pair : IsFourierPair f fHat :=
    (isFourierPair_iff f fHat).mpr (forwardDFT_inverseDFT fHat).symm
  have hkne : k ≠ -k := ne_neg_of_two_nsmul_ne_zero hk2
  have hneg_ne : -k ≠ 0 := neg_ne_zero.mpr hk1
  have hf_val_k : fHat k = c := by simp [fHat, stdBasis_of_ne hkne]
  have hf_val_neg : fHat (-k) = star c := by simp [fHat, stdBasis_of_ne hkne.symm]
  have hf_val_other : ∀ j, j ≠ k → j ≠ -k → fHat j = 0 := by
    intro j hj1 hj2
    simp [fHat, stdBasis_of_ne hj1, stdBasis_of_ne hj2]
  have hmean : mean f = 0 := by
    rw [← forwardDFT_zero_eq_mean, ← (isFourierPair_iff f fHat).mp hf_pair]
    exact hf_val_other 0 hk1.symm hneg_ne.symm
  have hvar : variance f = 2 * ‖c‖ ^ 2 := by
    rw [variance_eq_sum_erase_zero_of_pair hf_pair]
    have hsub : ({k, -k} : Finset (MultiFactorGroup N)) ⊆ Finset.univ.erase 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨hneg_ne, Finset.mem_univ _⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hkne, hf_val_k, hf_val_neg, norm_star]
      ring
    · intro j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj2
      rw [hf_val_other j hj2.1 hj2.2, norm_zero, sq, mul_zero]
  have hcm3 : centralMoment 3 f = 0 := by
    rw [centralMoment_eq_sum_annihilating_of_pair (by decide : 1 ≤ 3) hf_pair]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases hmem : ∀ q : Fin 3, j q = k ∨ j q = -k
    · exfalso
      have hsum : j 0 + j 1 + j 2 = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hj.2
      rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;> rcases hmem 2 with h2 | h2 <;>
        rw [h0, h1, h2] at hsum
      · apply hk3; rw [nsmul_three_eq_add]; exact hsum
      · apply hk1; calc k = k + k + (-k) := by abel
          _ = 0 := hsum
      · apply hk1; calc k = k + (-k) + k := by abel
          _ = 0 := hsum
      · apply hneg_ne; calc -k = k + (-k) + (-k) := by abel
          _ = 0 := hsum
      · apply hk1; calc k = (-k) + k + k := by abel
          _ = 0 := hsum
      · apply hneg_ne; calc -k = (-k) + k + (-k) := by abel
          _ = 0 := hsum
      · apply hneg_ne; calc -k = (-k) + (-k) + k := by abel
          _ = 0 := hsum
      · apply hk3; rw [nsmul_three_eq_add]
        calc k + k + k = -((-k) + (-k) + (-k)) := by abel
          _ = -0 := by rw [hsum]
          _ = 0 := neg_zero
    · push Not at hmem
      rcases hmem with ⟨q, hq1, hq2⟩
      exact Finset.prod_eq_zero (Finset.mem_univ q) (hf_val_other (j q) hq1 hq2)
  have hskew : skewness f = 0 := by
    rw [skewness_def, hcm3, zero_div]
  have hcm4 : centralMoment 4 f = 6 * ((‖c‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    rw [centralMoment_eq_sum_annihilating_of_pair (by decide : 1 ≤ 4) hf_pair, Finset.sum_filter]
    rw [sum_fin_four_two_set k (-k) _ fun j ⟨q, hq1, hq2⟩ ↦ by
      split_ifs with hcond
      · exact Finset.prod_eq_zero (Finset.mem_univ q) (hf_val_other (j q) hq1 hq2)
      · rfl]
    have hterm : ∀ x₀ ∈ ({k, -k} : Finset (MultiFactorGroup N)),
        ∀ x₁ ∈ ({k, -k} : Finset (MultiFactorGroup N)),
        ∀ x₂ ∈ ({k, -k} : Finset (MultiFactorGroup N)),
        ∀ x₃ ∈ ({k, -k} : Finset (MultiFactorGroup N)),
        (if (∀ q : Fin 4, ![x₀, x₁, x₂, x₃] q ≠ 0) ∧ ∑ q : Fin 4, ![x₀, x₁, x₂, x₃] q = 0 then
          ∏ q : Fin 4, fHat (![x₀, x₁, x₂, x₃] q) else 0) =
          if x₀ + x₁ + x₂ + x₃ = 0 then fHat x₀ * fHat x₁ * fHat x₂ * fHat x₃ else 0 := by
      intro x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃
      have hnz : ∀ q : Fin 4, ![x₀, x₁, x₂, x₃] q ≠ 0 := by
        intro q
        fin_cases q <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀ hx₁ hx₂ hx₃
        · rcases hx₀ with rfl | rfl <;> assumption
        · rcases hx₁ with rfl | rfl <;> assumption
        · rcases hx₂ with rfl | rfl <;> assumption
        · rcases hx₃ with rfl | rfl <;> assumption
      have hsum : ∑ q : Fin 4, ![x₀, x₁, x₂, x₃] q = x₀ + x₁ + x₂ + x₃ := by
        rw [Fin.sum_univ_four]; rfl
      have hprod : ∏ q : Fin 4, fHat (![x₀, x₁, x₂, x₃] q) =
          fHat x₀ * fHat x₁ * fHat x₂ * fHat x₃ := by
        rw [Fin.prod_univ_four]; rfl
      rw [hsum, hprod]
      by_cases hsum4 : x₀ + x₁ + x₂ + x₃ = 0 <;> simp [hsum4, hnz]
    rw [Finset.sum_congr rfl fun x₀ hx₀ ↦ Finset.sum_congr rfl fun x₁ hx₁ ↦
      Finset.sum_congr rfl fun x₂ hx₂ ↦ Finset.sum_congr rfl fun x₃ hx₃ ↦
        hterm x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃]
    simp only [Finset.sum_pair hkne]
    have hkill : ∀ {P : Prop} [Decidable P] {a : ℂ}, ¬P → (if P then a else 0) = 0 :=
      fun h ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp h
    have hkeep : ∀ {P : Prop} [Decidable P] {a : ℂ}, P → (if P then a else 0) = a :=
      fun h ↦ ite_eq_left_iff.mpr fun hp ↦ absurd h hp
    have h4p : k + k + k + k ≠ 0 := by rw [← nsmul_four_eq_add]; exact hk4
    have h4n : -k + -k + -k + -k ≠ 0 := fun h ↦ hk4 <| by
      rw [nsmul_four_eq_add]
      calc k + k + k + k = -(-k + -k + -k + -k) := by abel
        _ = 0 := by rw [h, neg_zero]
    have h2p1 : k + k + k + -k ≠ 0 := fun h ↦ hk2 <| by
      rw [nsmul_two_eq_add_self]
      calc k + k = k + k + k + -k := by abel
        _ = 0 := h
    have h2p2 : k + k + -k + k ≠ 0 := fun h ↦ hk2 <| by
      rw [nsmul_two_eq_add_self]
      calc k + k = k + k + -k + k := by abel
        _ = 0 := h
    have h2p3 : k + -k + k + k ≠ 0 := fun h ↦ hk2 <| by
      rw [nsmul_two_eq_add_self]
      calc k + k = k + -k + k + k := by abel
        _ = 0 := h
    have h2p4 : -k + k + k + k ≠ 0 := fun h ↦ hk2 <| by
      rw [nsmul_two_eq_add_self]
      calc k + k = -k + k + k + k := by abel
        _ = 0 := h
    have h2n1 : k + -k + -k + -k ≠ 0 := fun h ↦ hk2 <| by
      rw [nsmul_two_eq_add_self]
      calc k + k = -(k + -k + -k + -k) := by abel
        _ = 0 := by rw [h, neg_zero]
    have h2n2 : -k + k + -k + -k ≠ 0 := fun h ↦ hk2 <| by
      rw [nsmul_two_eq_add_self]
      calc k + k = -(-k + k + -k + -k) := by abel
        _ = 0 := by rw [h, neg_zero]
    have h2n3 : -k + -k + k + -k ≠ 0 := fun h ↦ hk2 <| by
      rw [nsmul_two_eq_add_self]
      calc k + k = -(-k + -k + k + -k) := by abel
        _ = 0 := by rw [h, neg_zero]
    have h2n4 : -k + -k + -k + k ≠ 0 := fun h ↦ hk2 <| by
      rw [nsmul_two_eq_add_self]
      calc k + k = -(-k + -k + -k + k) := by abel
        _ = 0 := by rw [h, neg_zero]
    rw [hkill h4p, hkill h4n, hkill h2p1, hkill h2p2, hkill h2p3, hkill h2p4,
      hkill h2n1, hkill h2n2, hkill h2n3, hkill h2n4]
    rw [hkeep (by abel : k + k + -k + -k = 0), hkeep (by abel : k + -k + k + -k = 0),
      hkeep (by abel : k + -k + -k + k = 0), hkeep (by abel : -k + k + k + -k = 0),
      hkeep (by abel : -k + k + -k + k = 0), hkeep (by abel : -k + -k + k + k = 0)]
    rw [hf_val_k, hf_val_neg]
    have hmul_star : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    trans 6 * (c * star c) ^ 2
    · ring
    · rw [hmul_star]
  have hkurt : kurtosis f = 3 / 2 := by
    have hnorm_ne : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
    have hsd4 : (stdDev f : ℂ) ^ 4 = 4 * ((‖c‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
      have h4 : stdDev f ^ 4 = (stdDev f ^ 2) ^ 2 := by ring
      rw [← Complex.ofReal_pow, h4, stdDev_sq, hvar]
      push_cast
      ring
    rw [kurtosis_def, hcm4, hsd4]
    field_simp [hnorm_ne]
    norm_num
  exact ⟨hmean, hvar, hskew, hkurt⟩

/-- Single-cosine remark (Section 5.1, line 801) on the 1D cyclic group $\mathbb{Z}_N$. -/
theorem zmod_singleCosine_stats (N : ℕ) [NeZero N] (k : ZMod N)
    (hk1 : k ≠ 0) (hk2 : 2 • k ≠ 0) (hk3 : 3 • k ≠ 0) (hk4 : 4 • k ≠ 0)
    {c : ℂ} (hc : c ≠ 0) :
    let k' : MultiFactorGroup (fun _ : Fin 1 ↦ N) := fun _ ↦ k
    let f := inverseDFT (c • stdBasis k' + star c • stdBasis (-k'))
    mean f = 0 ∧ variance f = 2 * ‖c‖ ^ 2 ∧ skewness f = 0 ∧ kurtosis f = 3 / 2 := by
  intro k' f
  refine multiFactor_singleCosine_stats k' ?_ ?_ ?_ ?_ hc
  · exact fun h ↦ hk1 (congr_fun h 0)
  · exact fun h ↦ hk2 (congr_fun h 0)
  · exact fun h ↦ hk3 (congr_fun h 0)
  · exact fun h ↦ hk4 (congr_fun h 0)

/-- The four positive frequencies `{3, 4, 6, 10} ⊂ ZMod 64` from Table 3 each satisfy the
single-cosine order conditions ($k, 2k, 3k, 4k \ne 0$). -/
private lemma z64_table3_modes_order_conds :
    ∀ k ∈ ({3, 4, 6, 10} : Finset (ZMod 64)),
      k ≠ 0 ∧ 2 • k ≠ 0 ∧ 3 • k ≠ 0 ∧ 4 • k ≠ 0 := by decide

/-- Each of the four isolated cosine pairs in Table 3 has zero skewness and kurtosis `3 / 2`,
contrasting with the linear combination `z64Table3Fn` (Section 5.1, line 801). -/
theorem z64_single_cosine_mode_stats {k : ZMod 64} (hk : k ∈ ({3, 4, 6, 10} : Finset (ZMod 64)))
    {c : ℂ} (hc : c ≠ 0) :
    let k' : z64Group := z64AddEquiv.symm k
    let f := inverseDFT (c • stdBasis k' + star c • stdBasis (-k'))
    mean f = 0 ∧ variance f = 2 * ‖c‖ ^ 2 ∧ skewness f = 0 ∧ kurtosis f = 3 / 2 := by
  have hord := z64_table3_modes_order_conds k hk
  exact zmod_singleCosine_stats 64 k hord.1 hord.2.1 hord.2.2.1 hord.2.2.2 hc

end SingleCosine

/-! ### Section 5.4: Feasibility Constraints and 2D X-Ray Phase Retrieval -/

section FeasibilityConstraints

variable {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]

/-- Feasibility constraint on the third central moment (Section 5.4, line 963): $\mu_3 =
\sum_{k + l + m = 0,\, k,l,m \ne 0} \hat{f}_k \hat{f}_l \hat{f}_m$. -/
theorem centralMoment_three_eq_iff_annihilating {f fHat : MultiFactorGroup N → ℂ}
    (hpair : IsFourierPair f fHat) (μ₃ : ℂ) :
    centralMoment 3 f = μ₃ ↔
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin 3 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        fHat (j 0) * fHat (j 1) * fHat (j 2) = μ₃ := by
  rw [centralMoment_eq_sum_annihilating_of_pair (by decide : 1 ≤ 3) hpair]
  have hsum : (∑ j ∈ Finset.univ.filter
      (fun j : Fin 3 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
      ∏ q, fHat (j q)) =
      ∑ j ∈ Finset.univ.filter
        (fun j : Fin 3 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
      fHat (j 0) * fHat (j 1) * fHat (j 2) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Fin.prod_univ_three, mul_assoc]
  rw [hsum]

/-- Feasibility constraint on the fourth central moment (Section 5.4, line 966): $\mu_4 =
\sum_{k + l + m + p = 0,\, k,l,m,p \ne 0} \hat{f}_k \hat{f}_l \hat{f}_m \hat{f}_p$. -/
theorem centralMoment_four_eq_iff_annihilating {f fHat : MultiFactorGroup N → ℂ}
    (hpair : IsFourierPair f fHat) (μ₄ : ℂ) :
    centralMoment 4 f = μ₄ ↔
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin 4 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        fHat (j 0) * fHat (j 1) * fHat (j 2) * fHat (j 3) = μ₄ := by
  rw [centralMoment_eq_sum_annihilating_of_pair (by decide : 1 ≤ 4) hpair]
  have hsum : (∑ j ∈ Finset.univ.filter
      (fun j : Fin 4 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
      ∏ q, fHat (j q)) =
      ∑ j ∈ Finset.univ.filter
        (fun j : Fin 4 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
      fHat (j 0) * fHat (j 1) * fHat (j 2) * fHat (j 3) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Fin.prod_univ_four, mul_assoc, mul_assoc]
  rw [hsum]

/-- Combined third and fourth central-moment feasibility constraints (Section 5.4,
lines 962–968). -/
theorem feasibility_moments_iff {f fHat : MultiFactorGroup N → ℂ}
    (hpair : IsFourierPair f fHat) (μ₃ μ₄ : ℂ) :
    (centralMoment 3 f = μ₃ ∧ centralMoment 4 f = μ₄) ↔
      (∑ j ∈ Finset.univ.filter
          (fun j : Fin 3 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        fHat (j 0) * fHat (j 1) * fHat (j 2) = μ₃) ∧
      (∑ j ∈ Finset.univ.filter
          (fun j : Fin 4 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        fHat (j 0) * fHat (j 1) * fHat (j 2) * fHat (j 3) = μ₄) :=
  and_congr (centralMoment_three_eq_iff_annihilating hpair μ₃)
    (centralMoment_four_eq_iff_annihilating hpair μ₄)

/-- Standardized-moment feasibility constraints in terms of $(\gamma, \kappa)$ when
$\sigma(\boldsymbol{f}) \ne 0$ (Section 5.4, line 961). -/
theorem feasibility_standardized_iff {f fHat : MultiFactorGroup N → ℂ}
    (hpair : IsFourierPair f fHat) (hσ : stdDev f ≠ 0) (γ κ : ℂ) :
    (skewness f = γ ∧ kurtosis f = κ) ↔
      (∑ j ∈ Finset.univ.filter
          (fun j : Fin 3 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        fHat (j 0) * fHat (j 1) * fHat (j 2) = γ * (stdDev f : ℂ) ^ 3) ∧
      (∑ j ∈ Finset.univ.filter
          (fun j : Fin 4 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        fHat (j 0) * fHat (j 1) * fHat (j 2) * fHat (j 3) = κ * (stdDev f : ℂ) ^ 4) := by
  have hsd : (stdDev f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hs3 : (stdDev f : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 hsd
  have hs4 : (stdDev f : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hsd
  rw [skewness_def, kurtosis_def, div_eq_iff hs3, div_eq_iff hs4]
  exact feasibility_moments_iff hpair (γ * (stdDev f : ℂ) ^ 3) (κ * (stdDev f : ℂ) ^ 4)

/-- Remark 7 (`Rem:Normal_constraint`, lines 976–978): for $\sigma(\boldsymbol{f}) \ne 0$,
a normal distribution constraint $\gamma = 0 \wedge \kappa = 3$ holds iff the non-DC
annihilating triple sum vanishes and the quadruple sum equals $3\sigma^4$. -/
theorem normal_constraint_iff_annihilating {f fHat : MultiFactorGroup N → ℂ}
    (hpair : IsFourierPair f fHat) (hσ : stdDev f ≠ 0) :
    (skewness f = 0 ∧ kurtosis f = 3) ↔
      (∑ j ∈ Finset.univ.filter
          (fun j : Fin 3 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        fHat (j 0) * fHat (j 1) * fHat (j 2) = 0) ∧
      (∑ j ∈ Finset.univ.filter
          (fun j : Fin 4 → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        fHat (j 0) * fHat (j 1) * fHat (j 2) * fHat (j 3) = 3 * (variance f : ℂ) ^ 2) := by
  have hfe := feasibility_standardized_iff hpair hσ 0 3
  have hsd4 : (stdDev f : ℂ) ^ 4 = (variance f : ℂ) ^ 2 := by
    have h4 : stdDev f ^ 4 = (stdDev f ^ 2) ^ 2 := by ring
    rw [← Complex.ofReal_pow, h4, stdDev_sq, Complex.ofReal_pow]
  simpa [zero_mul, hsd4] using hfe

end FeasibilityConstraints

section XRayPhaseRetrieval

/-- Two-dimensional $N_1 \times N_2$ pixel domain $\mathbb{Z}_{N_1} \times \mathbb{Z}_{N_2}$
(Section 5.4.1, line 982). -/
abbrev ImageGroup (N₁ N₂ : ℕ) : Type := MultiFactorGroup ![N₁, N₂]

local instance instNeZeroImageDims (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (ℓ : Fin 2) :
    NeZero (![N₁, N₂] ℓ) := by
  fin_cases ℓ <;> assumption

private def mkImageIdx {N₁ N₂ : ℕ} (p : ZMod N₁ × ZMod N₂) : ImageGroup N₁ N₂
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2

/-- Additive equivalence between `ImageGroup N₁ N₂` and $\mathbb{Z}_{N_1} \times
\mathbb{Z}_{N_2}$. -/
def imageProdEquiv (N₁ N₂ : ℕ) : ImageGroup N₁ N₂ ≃+ ZMod N₁ × ZMod N₂ where
  toFun j := (j 0, j 1)
  invFun p := mkImageIdx p
  left_inv j := by
    ext ℓ
    fin_cases ℓ <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem imageProdEquiv_apply (N₁ N₂ : ℕ) (j : ImageGroup N₁ N₂) :
    imageProdEquiv N₁ N₂ j = (j 0, j 1) := by rfl

@[simp, grind =]
theorem imageProdEquiv_symm_apply_zero (N₁ N₂ : ℕ) (p : ZMod N₁ × ZMod N₂) :
    (imageProdEquiv N₁ N₂).symm p 0 = p.1 := by rfl

@[simp, grind =]
theorem imageProdEquiv_symm_apply_one (N₁ N₂ : ℕ) (p : ZMod N₁ × ZMod N₂) :
    (imageProdEquiv N₁ N₂).symm p 1 = p.2 := by rfl

/-- Cardinality of the 2D image domain: $|\mathbb{Z}_{N_1} \times \mathbb{Z}_{N_2}| = N_1 N_2$. -/
theorem card_imageGroup (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    Fintype.card (ImageGroup N₁ N₂) = N₁ * N₂ := by
  rw [card_multiFactorGroup, Fin.prod_univ_two]
  rfl

/-- Kronecker product factorization of the 2D DFT matrix (line 982):
$\boldsymbol{U}_{\mathbb{Z}_{N_1} \times \mathbb{Z}_{N_2}} =
\boldsymbol{U}_{\mathbb{Z}_{N_1}} \otimes \boldsymbol{U}_{\mathbb{Z}_{N_2}}$. -/
theorem dftMatrix_imageGroup_eq_kronecker (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    Matrix.reindex (imageProdEquiv N₁ N₂).toEquiv (imageProdEquiv N₁ N₂).toEquiv
        (dftMatrix ![N₁, N₂]) =
      zmodDFTMatrix N₁ ⊗ₖ zmodDFTMatrix N₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, AddEquiv.toEquiv_eq_coe,
    dftMatrix_apply, Fin.prod_univ_two, Matrix.kronecker_apply, zmodDFTMatrix_apply]
  change ZMod.stdAddChar (-((imageProdEquiv N₁ N₂).symm (i₁, i₂) 0 *
      (imageProdEquiv N₁ N₂).symm (j₁, j₂) 0)) *
    ZMod.stdAddChar (-((imageProdEquiv N₁ N₂).symm (i₁, i₂) 1 *
      (imageProdEquiv N₁ N₂).symm (j₁, j₂) 1)) = _
  rw [imageProdEquiv_symm_apply_zero, imageProdEquiv_symm_apply_zero,
    imageProdEquiv_symm_apply_one, imageProdEquiv_symm_apply_one]
  rfl

/-- Candidate Fourier spectrum $\hat{g}_j = \mathrm{mag}_j \, e^{\mathfrak{i}\phi_j}$ constructed
from known Fourier magnitudes and phase angles (line 984). -/
noncomputable def phaseSpectrum {G : Type*} (mag φ : G → ℝ) (j : G) : ℂ :=
  (mag j : ℂ) * Complex.exp (Complex.I * φ j)

theorem phaseSpectrum_def {G : Type*} (mag φ : G → ℝ) :
    phaseSpectrum mag φ = fun j ↦ (mag j : ℂ) * Complex.exp (Complex.I * φ j) := by rfl

@[simp, grind =]
theorem phaseSpectrum_apply {G : Type*} (mag φ : G → ℝ) (j : G) :
    phaseSpectrum mag φ j = (mag j : ℂ) * Complex.exp (Complex.I * φ j) := by rfl

/-- Candidate reconstructed image $\boldsymbol{g} = \mathcal{F}^{-1}(\hat{\boldsymbol{g}})$ for
2D X-ray phase retrieval (line 984). -/
noncomputable def phaseCandidate {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]
    (mag φ : MultiFactorGroup N → ℝ) : MultiFactorGroup N → ℂ :=
  inverseDFT (phaseSpectrum mag φ)

theorem phaseCandidate_def {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]
    (mag φ : MultiFactorGroup N → ℝ) :
    phaseCandidate mag φ = inverseDFT (phaseSpectrum mag φ) := by rfl

/-- The candidate image and candidate spectrum form a Fourier pair
$\boldsymbol{g} \stackrel{\mathcal{F}}{\rightleftharpoons} \hat{\boldsymbol{g}}$. -/
theorem isFourierPair_phaseCandidate {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (mag φ : ImageGroup N₁ N₂ → ℝ) :
    IsFourierPair (phaseCandidate mag φ) (phaseSpectrum mag φ) := by
  rw [isFourierPair_iff, phaseCandidate_def, forwardDFT_inverseDFT]

/-- The candidate image preserves all prescribed Fourier magnitudes: $|\hat{g}_j| = |\hat{f}_j|$
for all $j \in \mathbb{Z}_{N_1} \times \mathbb{Z}_{N_2}$ (line 984). -/
theorem norm_forwardDFT_phaseCandidate {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {mag : ImageGroup N₁ N₂ → ℝ} (hmag : ∀ j, 0 ≤ mag j) (φ : ImageGroup N₁ N₂ → ℝ)
    (j : ImageGroup N₁ N₂) :
    ‖forwardDFT (phaseCandidate mag φ) j‖ = mag j := by
  rw [phaseCandidate_def, forwardDFT_inverseDFT, phaseSpectrum_apply, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmag j),
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- General $m$-th central moment phase-sum constraint ($m \ge 1$) for X-ray phase retrieval
(Section 5.4.1, line 995). -/
theorem centralMoment_phaseCandidate {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {m : ℕ} (hm : 1 ≤ m) (mag φ : ImageGroup N₁ N₂ → ℝ) :
    centralMoment m (phaseCandidate mag φ) =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin m → ImageGroup N₁ N₂ ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        ((∏ q : Fin m, mag (j q) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((∑ q : Fin m, φ (j q) : ℝ) : ℂ)) := by
  rw [centralMoment_eq_sum_annihilating_of_pair hm (isFourierPair_phaseCandidate mag φ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [phaseSpectrum_apply, Finset.prod_mul_distrib, Complex.ofReal_prod,
    ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]

/-- Third central moment phase-sum constraint (Section 5.4.1, lines 988–992):
$\mu_3(\boldsymbol{g}) = \sum_{k+l+m=0,\, k,l,m \ne 0}
|\hat{f}_k||\hat{f}_l||\hat{f}_m| e^{\mathfrak{i}(\phi_k + \phi_l + \phi_m)}$. -/
theorem centralMoment_three_phaseCandidate {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (mag φ : ImageGroup N₁ N₂ → ℝ) :
    centralMoment 3 (phaseCandidate mag φ) =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin 3 → ImageGroup N₁ N₂ ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        ((mag (j 0) * mag (j 1) * mag (j 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((φ (j 0) + φ (j 1) + φ (j 2) : ℝ) : ℂ)) := by
  rw [centralMoment_phaseCandidate (by decide : 1 ≤ 3) mag φ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_three, Fin.sum_univ_three, mul_assoc, add_assoc]

/-- Direct feasibility equivalence for the third central moment constraint in 2D X-ray phase
retrieval (lines 988–992). -/
theorem centralMoment_three_phaseCandidate_eq_iff {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (mag φ : ImageGroup N₁ N₂ → ℝ) (μ₃ : ℂ) :
    centralMoment 3 (phaseCandidate mag φ) = μ₃ ↔
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin 3 → ImageGroup N₁ N₂ ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        ((mag (j 0) * mag (j 1) * mag (j 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((φ (j 0) + φ (j 1) + φ (j 2) : ℝ) : ℂ)) = μ₃ := by
  rw [centralMoment_three_phaseCandidate]

end XRayPhaseRetrieval

end Papers.arxiv_2605_02248
