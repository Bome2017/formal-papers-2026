module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Ivanitskiy, John Jasper, Emily
   J. King, Dustin G. Mixon, "Towards a mathematical theory of superposition", arXiv:2608.27540
   (v1), https://arxiv.org/abs/2608.27540v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27540.Defs

import Mathlib.Tactic.FinCases

/-!
# Worst-Case Support Model and Diagonal-Dominance Comparison

Characterizations of the worst-case support-recovery sparsity threshold `k(W)` and the
principal-submatrix strict diagonal-dominance threshold `k'(W)` for `arXiv:2608.27540v1`
("Towards a mathematical theory of superposition"), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_27540.worstCaseBias`, `worstCaseBias_nonpos`,
  `worstCaseBias_recovers_support`: nonpositive optimal bias vector achieving worst-case support
  recovery.
- `Papers.arxiv_2608_27540.le_kSuperpos_iff_topKSum`: exact `topKSum` characterization of
  `k ≤ kSuperpos W`.
- `Papers.arxiv_2608_27540.le_kDiagDom_iff_topKSum`,
  `kDiagDom_lt_iff_exists_topKSum_ge`, `le_kDiagDom_iff_babelFun_lt_one`: `topKSum` and Tropp
  Babel-function characterizations of `kDiagDom W`.
- `Papers.arxiv_2608_27540.kDiagDom_div_two_le_kSuperpos_and_le`: unconditional factor-of-two
  comparison `kDiagDom W / 2 ≤ kSuperpos W ≤ kDiagDom W`.
- `Papers.arxiv_2608_27540.kSuperpos_eq_kDiagDom_of_inner_nonpos`: upper-bound saturation
  `kSuperpos W = kDiagDom W` whenever all off-diagonal column inner products are nonpositive.
- `Papers.arxiv_2608_27540.colorETF`, `isETF_colorETF`, `isCentered_colorETF`,
  `colorETF_nonunique_general`, `colorETF_injective_two_sparse`, `kDiagDom_colorETF`,
  `kSuperpos_colorETF`: concrete `(2, 3)` color simplex ETF illustration and saturation witness.

## Source correspondence

From `superposition.tex` (`arXiv:2608.27540v1`):
- Section 1.1 & Figure 1 (lines 129–172): two-dimensional RGB color simplex ETF illustration,
  dark red vs. medium salmon collision, and uniqueness for nonnegative `2`-sparse combinations.
- Section 4 (lines 485–660): Lemma 4, nonpositive worst-case bias vector,
  `topKSum` and Babel-function characterizations of `k'(W)`, Proposition 6,
  and Lemma 7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27540

open Matrix Real
open scoped InnerProductSpace

/-! ### Worst-Case Bias Vector and Subset `topKSum` Helpers -/

section WorstCaseBias

/-- Worst-case support-recovery bias vector
`b_i = -Σ^(k) (ReLU ⟨w_i, w_j⟩)_{j ≠ i}` for a dictionary `W : Matrix (Fin d) (Fin n) ℝ`. -/
noncomputable def worstCaseBias {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) : Fin n → ℝ :=
  fun i ↦ -topKSum k (fun j : {j : Fin n // j ≠ i} ↦
    Real.relu ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ)

/-- Definitional unfolding of `worstCaseBias`. -/
theorem worstCaseBias_def {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    worstCaseBias W k = fun i ↦ -topKSum k (fun j : {j : Fin n // j ≠ i} ↦
      Real.relu ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ) := by rfl

/-- Coordinate evaluation of `worstCaseBias`. -/
@[simp]
theorem worstCaseBias_apply {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) (i : Fin n) :
    worstCaseBias W k i = -topKSum k (fun j : {j : Fin n // j ≠ i} ↦
      Real.relu ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ) := by rfl

/-- Every coordinate of `worstCaseBias W k` is nonpositive. -/
theorem worstCaseBias_nonpos {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) (i : Fin n) :
    worstCaseBias W k i ≤ 0 := by
  rw [worstCaseBias_apply]
  exact neg_nonpos.mpr (topKSum_nonneg_of_nonneg k fun _ ↦ Real.relu_nonneg _)

/-- Any subset sum over at most `k` coordinates is bounded above by the top-`k` sum of
positive parts. -/
private lemma sum_le_topKSum_relu_of_card_le {ι : Type*} [Fintype ι] {k : ℕ} (v : ι → ℝ)
    {S : Finset ι} (hS : S.card ≤ k) :
    ∑ j ∈ S, v j ≤ topKSum k (fun j ↦ Real.relu (v j)) :=
  (Finset.sum_le_sum fun j _ ↦ Real.le_relu (v j)).trans
    (sum_le_topKSum_of_card_le (fun j ↦ Real.relu_nonneg (v j)) hS)

/-- Some subset of size at most `k` attains the top-`k` sum of positive parts. -/
private lemma exists_finset_card_le_sum_eq_topKSum_relu {ι : Type*} [Fintype ι] (k : ℕ)
    (v : ι → ℝ) :
    ∃ S : Finset ι, S.card ≤ k ∧ ∑ j ∈ S, v j = topKSum k (fun j ↦ Real.relu (v j)) := by
  classical
  obtain ⟨S₀, hS₀c, hS₀eq⟩ := exists_finset_card_eq_topKSum k (fun j ↦ Real.relu (v j))
  refine ⟨S₀.filter fun j ↦ 0 < v j,
    (Finset.card_filter_le _ _).trans (hS₀c ▸ Nat.min_le_left _ _), ?_⟩
  rw [← hS₀eq, ← Finset.sum_filter_add_sum_filter_not S₀ (fun j ↦ 0 < v j)]
  have hzero : ∑ j ∈ S₀.filter (fun j ↦ ¬ 0 < v j), Real.relu (v j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Real.relu_of_nonpos (not_lt.mp (Finset.mem_filter.mp hj).2)
  have hpos : ∑ j ∈ S₀.filter (fun j ↦ 0 < v j), Real.relu (v j) =
      ∑ j ∈ S₀.filter (fun j ↦ 0 < v j), v j :=
    Finset.sum_congr rfl fun j hj ↦ Real.relu_of_nonneg (Finset.mem_filter.mp hj).2.le
  rw [hzero, add_zero, hpos]

/-- Any subset sum over at most `m` coordinates is bounded below by minus the top-`m` sum of
negative parts. -/
private lemma neg_topKSum_relu_neg_le_sum_of_card_le {ι : Type*} [Fintype ι] {m : ℕ} (v : ι → ℝ)
    {T : Finset ι} (hT : T.card ≤ m) :
    -topKSum m (fun j ↦ Real.relu (-v j)) ≤ ∑ j ∈ T, v j := by
  have h := sum_le_topKSum_relu_of_card_le (fun j ↦ -v j) hT
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- Some subset of size at most `m` attains minus the top-`m` sum of negative parts. -/
private lemma exists_finset_card_le_sum_eq_neg_topKSum_relu_neg {ι : Type*} [Fintype ι] (m : ℕ)
    (v : ι → ℝ) :
    ∃ T : Finset ι, T.card ≤ m ∧ ∑ j ∈ T, v j = -topKSum m (fun j ↦ Real.relu (-v j)) := by
  obtain ⟨T, hTc, hTeq⟩ := exists_finset_card_le_sum_eq_topKSum_relu m (fun j ↦ -v j)
  rw [Finset.sum_neg_distrib] at hTeq
  exact ⟨T, hTc, by linarith⟩

/-- Gram matrix entry `(Wᵀ * W) i j` equals the column inner product `⟨w_i, w_j⟩`. -/
private lemma gram_entry_eq_inner {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    (Wᵀ * W) i j = ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ := by
  have h := Matrix.inner_frameCol_eq_conjTranspose_mul W i j
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.symm

/-- Action of the Gram matrix `Wᵀ * W` on the binary indicator vector of `S`. -/
private lemma gram_mulVec_indicatorVec {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ)
    (S : Finset (Fin n)) (i : Fin n) :
    ((Wᵀ * W) *ᵥ indicatorVec S) i =
      ∑ j ∈ S, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, indicatorVec_apply, gram_entry_eq_inner, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

/-- Lift a subset `S ⊆ Fin n` avoiding `i` to a finset of `{j : Fin n // j ≠ i}` preserving
cardinality and sums. -/
private lemma exists_subtype_finset_of_notMem {n : ℕ} {i : Fin n} {S : Finset (Fin n)}
    (hi : i ∉ S) :
    ∃ T : Finset {j : Fin n // j ≠ i},
      T.card = S.card ∧ ∀ f : Fin n → ℝ, ∑ j ∈ T, f j.1 = ∑ j ∈ S, f j := by
  classical
  let T : Finset {j : Fin n // j ≠ i} := Finset.univ.filter fun j ↦ j.1 ∈ S
  have hmap : T.map (Function.Embedding.subtype _) = S := by
    ext x
    simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨a, _, haS, hax⟩ ↦ hax ▸ haS,
      fun hxS ↦ ⟨x, fun hxi ↦ hi (hxi ▸ hxS), hxS, rfl⟩⟩
  refine ⟨T, ?_, fun f ↦ ?_⟩
  · rw [← hmap, Finset.card_map]
  · rw [← hmap, Finset.sum_map]
    rfl

/-- Mapping a finset of `{j : Fin n // j ≠ i}` into `Fin n` avoids `i`. -/
private lemma notMem_map_subtype_ne {n : ℕ} {i : Fin n} (S : Finset {j : Fin n // j ≠ i}) :
    i ∉ S.map (Function.Embedding.subtype _) := by
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
  exact fun j _ hji ↦ j.2 hji

/-- Cardinality of `{j : Fin n // j ≠ i}` equals `n - 1`. -/
private lemma card_subtype_ne_fin {n : ℕ} (i : Fin n) :
    Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
  rw [Fintype.card_subtype_compl (fun j : Fin n ↦ j = i), Fintype.card_subtype_eq,
    Fintype.card_fin]

end WorstCaseBias

/-! ### Characterization of Worst-Case Support-Recovery Threshold `k(W)` -/

section WorstCaseChar

/-- Under the top-`k` inner-product dominance condition, `worstCaseBias W k` recovers the exact
support of every binary `k`-sparse vector `x`. -/
theorem worstCaseBias_recovers_support {d n k : ℕ} {W : Matrix (Fin d) (Fin n) ℝ}
    (h : ∀ i : Fin n,
      topKSum k (fun j : {j : Fin n // j ≠ i} ↦
        Real.relu ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ) +
      topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
        Real.relu (-⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ)) <
      ‖Matrix.frameCol W i‖ ^ 2)
    {x : Fin n → ℝ} (hx01 : ∀ i, x i = 0 ∨ x i = 1) (hsp : sparsity x ≤ k) :
    Function.support (reluVec ((Wᵀ * W) *ᵥ x + worstCaseBias W k)) = Function.support x := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ x j ≠ 0
  have hxS : x = indicatorVec S := by
    ext j
    simp only [S, indicatorVec_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx01 j with h0 | h0 <;> simp [h0]
  have hSc : S.card ≤ k := by simpa [S, sparsity_def] using hsp
  rw [hxS, support_reluVec, support_indicatorVec]
  ext i
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Pi.add_apply, gram_mulVec_indicatorVec,
    worstCaseBias_apply]
  constructor
  · intro hpos
    by_contra hiS
    obtain ⟨T, hTc, hTsum⟩ := exists_subtype_finset_of_notMem hiS
    have hle := sum_le_topKSum_relu_of_card_le
      (fun j : {j : Fin n // j ≠ i} ↦ ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ)
      (hTc.trans_le hSc)
    rw [hTsum (fun j ↦ ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ)] at hle
    linarith
  · intro hiS
    have hsplit : ∑ j ∈ S, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ =
        ‖Matrix.frameCol W i‖ ^ 2 +
          ∑ j ∈ S.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ := by
      rw [← Finset.add_sum_erase S _ hiS, real_inner_self_eq_norm_sq]
    obtain ⟨T, hTc, hTsum⟩ := exists_subtype_finset_of_notMem (Finset.notMem_erase i S)
    have hTle : T.card ≤ k - 1 := by
      rw [hTc, Finset.card_erase_of_mem hiS]
      exact Nat.sub_le_sub_right hSc 1
    have hge := neg_topKSum_relu_neg_le_sum_of_card_le
      (fun j : {j : Fin n // j ≠ i} ↦ ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ) hTle
    rw [hTsum (fun j ↦ ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ)] at hge
    linarith [h i]

/-- Characterization of `k ≤ kSuperpos W` (for `1 ≤ k ≤ n`) via top-`k` sums of positive parts
and top-`(k - 1)` sums of negative parts of off-diagonal column inner products. -/
theorem le_kSuperpos_iff_topKSum {d n k : ℕ} {W : Matrix (Fin d) (Fin n) ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k ≤ kSuperpos W ↔
      ∀ i : Fin n,
        topKSum k (fun j : {j : Fin n // j ≠ i} ↦
          Real.relu ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ) +
        topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
          Real.relu (-⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ)) <
        ‖Matrix.frameCol W i‖ ^ 2 := by
  constructor
  · intro hk i
    obtain ⟨_, b, hb⟩ := le_kSuperpos_iff.mp hk
    obtain ⟨S₀, hS₀c, hS₀eq⟩ := exists_finset_card_le_sum_eq_topKSum_relu k
      (fun j : {j : Fin n // j ≠ i} ↦ ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ)
    let S : Finset (Fin n) := S₀.map (Function.Embedding.subtype _)
    have hiS : i ∉ S := notMem_map_subtype_ne S₀
    have hSsp : sparsity (indicatorVec S) ≤ k := by
      simpa [S, sparsity_indicatorVec, Finset.card_map] using hS₀c
    have hSrec := hb (indicatorVec S) (indicatorVec_mem_zero_one S) hSsp
    rw [support_reluVec, support_indicatorVec] at hSrec
    have hSle : ((Wᵀ * W) *ᵥ indicatorVec S + b) i ≤ 0 := by
      by_contra hlt
      have hmem : i ∈ ({m : Fin n | 0 < ((Wᵀ * W) *ᵥ indicatorVec S + b) m}) := not_le.mp hlt
      rw [hSrec] at hmem
      exact hiS hmem
    have hSsum : ((Wᵀ * W) *ᵥ indicatorVec S) i =
        topKSum k (fun j : {j : Fin n // j ≠ i} ↦
          Real.relu ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ) := by
      rw [gram_mulVec_indicatorVec, ← hS₀eq]
      simp [S, Finset.sum_map]
    obtain ⟨T₀, hT₀c, hT₀eq⟩ := exists_finset_card_le_sum_eq_neg_topKSum_relu_neg (k - 1)
      (fun j : {j : Fin n // j ≠ i} ↦ ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ)
    let T' : Finset (Fin n) := T₀.map (Function.Embedding.subtype _)
    have hiT' : i ∉ T' := notMem_map_subtype_ne T₀
    let T : Finset (Fin n) := insert i T'
    have hTsp : sparsity (indicatorVec T) ≤ k := by
      rw [sparsity_indicatorVec, Finset.card_insert_of_notMem hiT', Finset.card_map]
      omega
    have hTrec := hb (indicatorVec T) (indicatorVec_mem_zero_one T) hTsp
    rw [support_reluVec, support_indicatorVec] at hTrec
    have hTpos : 0 < ((Wᵀ * W) *ᵥ indicatorVec T + b) i := by
      have hmem : i ∈ (T : Set (Fin n)) := Finset.mem_insert_self i T'
      rw [← hTrec] at hmem
      exact hmem
    have hTsum : ((Wᵀ * W) *ᵥ indicatorVec T) i =
        ‖Matrix.frameCol W i‖ ^ 2 -
          topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
            Real.relu (-⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ)) := by
      rw [gram_mulVec_indicatorVec, Finset.sum_insert hiT', real_inner_self_eq_norm_sq]
      have hT'sum : ∑ j ∈ T', ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ =
          -topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
            Real.relu (-⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ)) := by
        simpa [T', Finset.sum_map] using hT₀eq
      linarith
    simp only [Pi.add_apply] at hSle hTpos
    linarith
  · intro h
    exact le_kSuperpos_iff.mpr
      ⟨hkn, worstCaseBias W k, fun _ hx01 hsp ↦ worstCaseBias_recovers_support h hx01 hsp⟩

end WorstCaseChar

/-! ### Top-`k` and Babel-Function Characterizations of `k'(W)` -/

section DiagDomChar

/-- Rewrites the off-diagonal row sum of a principal submatrix of `Wᵀ * W` as an off-diagonal
inner-product sum over `S.erase i`. -/
private lemma offDiagRowSum_gram_submatrix {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ)
    (S : Finset (Fin n)) (i : S) :
    ((Wᵀ * W).submatrix (fun a : S ↦ a.1) (fun a : S ↦ a.1)).offDiagRowSum i =
      ∑ j ∈ S.erase i.1, |⟪Matrix.frameCol W i.1, Matrix.frameCol W j⟫_ℝ| := by
  rw [Matrix.offDiagRowSum_def]
  simp only [Matrix.submatrix_apply, gram_entry_eq_inner, Real.norm_eq_abs]
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_erase.mp ha).2⟩,
      Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp ha).1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
      rfl⟩)
    (fun _ _ ↦ rfl)

/-- Equivalent top-`(k - 1)` inner-product magnitude characterization of `k ≤ kDiagDom W` for
`1 ≤ k ≤ n`. -/
theorem le_kDiagDom_iff_topKSum {d n k : ℕ} {W : Matrix (Fin d) (Fin n) ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k ≤ kDiagDom W ↔
      ∀ i : Fin n,
        topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
          |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|) <
        ‖Matrix.frameCol W i‖ ^ 2 := by
  rw [le_kDiagDom_iff]
  constructor
  · intro ⟨_, hdom⟩ i
    obtain ⟨T₀, hT₀c, hT₀eq⟩ := exists_finset_card_eq_topKSum (k - 1)
      (fun j : {j : Fin n // j ≠ i} ↦ |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|)
    have hT₀card : T₀.card = k - 1 := by
      rw [hT₀c, card_subtype_ne_fin, min_eq_left (Nat.sub_le_sub_right hkn 1)]
    let T' : Finset (Fin n) := T₀.map (Function.Embedding.subtype _)
    have hiT' : i ∉ T' := notMem_map_subtype_ne T₀
    let S : Finset (Fin n) := insert i T'
    have hSc : S.card = k := by
      rw [Finset.card_insert_of_notMem hiT', Finset.card_map, hT₀card]
      omega
    have hrow := (Matrix.isStrictlyRowDiagDominant_iff.mp (hdom S hSc))
      ⟨i, Finset.mem_insert_self i T'⟩
    rw [offDiagRowSum_gram_submatrix, Matrix.submatrix_apply, gram_entry_eq_inner,
      real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _),
      Finset.erase_insert hiT'] at hrow
    have hsum : ∑ j ∈ T', |⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ| =
        topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
          |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|) := by
      simpa [T', Finset.sum_map] using hT₀eq
    rwa [hsum] at hrow
  · intro h
    refine ⟨hkn, fun S hSc ↦ Matrix.isStrictlyRowDiagDominant_iff.mpr fun i ↦ ?_⟩
    rw [offDiagRowSum_gram_submatrix, Matrix.submatrix_apply, gram_entry_eq_inner,
      real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
    obtain ⟨T, hTc, hTsum⟩ := exists_subtype_finset_of_notMem (Finset.notMem_erase i.1 S)
    have hTle : T.card ≤ k - 1 := by
      rw [hTc, Finset.card_erase_of_mem i.2, hSc]
    have hle := sum_le_topKSum_of_card_le (fun j : {j : Fin n // j ≠ i.1} ↦
      abs_nonneg ⟪Matrix.frameCol W i.1, Matrix.frameCol W j.1⟫_ℝ) hTle
    rw [hTsum (fun j ↦ |⟪Matrix.frameCol W i.1, Matrix.frameCol W j⟫_ℝ|)] at hle
    exact lt_of_le_of_lt hle (h i.1)

/-- Negated `topKSum` characterization of `kDiagDom W < k` for `1 ≤ k ≤ n`. -/
theorem kDiagDom_lt_iff_exists_topKSum_ge {d n k : ℕ} {W : Matrix (Fin d) (Fin n) ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    kDiagDom W < k ↔
      ∃ i : Fin n,
        ‖Matrix.frameCol W i‖ ^ 2 ≤
          topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
            |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|) := by
  rw [lt_iff_not_le_kDiagDom, le_kDiagDom_iff_topKSum hk1 hkn]
  push Not
  rfl

/-- For unit-norm dictionaries (`0 < n`, `1 ≤ k ≤ n`), `k ≤ kDiagDom W` is equivalent to
Tropp's Babel function satisfying `babelFun W (k - 1) < 1`. -/
theorem le_kDiagDom_iff_babelFun_lt_one {d n k : ℕ} {W : Matrix (Fin d) (Fin n) ℝ}
    (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hunit : ∀ i : Fin n, ‖Matrix.frameCol W i‖ = 1) :
    k ≤ kDiagDom W ↔ babelFun W (k - 1) < 1 := by
  rw [le_kDiagDom_iff_topKSum hk1 hkn, babelFun_lt_one_iff hn]
  simp only [hunit, one_pow]

end DiagDomChar

/-! ### Factor-of-Two Comparison and Nonpositive Inner-Product Saturation -/

section ComparisonAndTightness

/-- Top-`(k - 1)` sum of magnitudes is bounded above by the top-`k` sum of positive parts plus
the top-`(k - 1)` sum of negative parts. -/
private lemma topKSum_abs_le_posPart_add_negPart {ι : Type*} [Fintype ι] (k : ℕ) (v : ι → ℝ) :
    topKSum (k - 1) (fun j ↦ |v j|) ≤
      topKSum k (fun j ↦ Real.relu (v j)) + topKSum (k - 1) (fun j ↦ Real.relu (-v j)) := by
  obtain ⟨S, hSc, hSeq⟩ := exists_finset_card_eq_topKSum (k - 1) (fun j ↦ |v j|)
  rw [← hSeq]
  have habs : ∑ j ∈ S, |v j| =
      ∑ j ∈ S, Real.relu (v j) + ∑ j ∈ S, Real.relu (-v j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (Real.relu_add_relu_neg (v j)).symm
  rw [habs]
  have hSle1 : S.card ≤ k - 1 := hSc ▸ Nat.min_le_left _ _
  exact add_le_add
    (sum_le_topKSum_of_card_le (fun j ↦ Real.relu_nonneg (v j)) (hSle1.trans (Nat.sub_le k 1)))
    (sum_le_topKSum_of_card_le (fun j ↦ Real.relu_nonneg (-v j)) hSle1)

/-- The worst-case support-recovery threshold `k(W)` and the diagonal-dominance threshold `k'(W)`
are unconditionally within a factor of two: `⌊k'(W) / 2⌋ ≤ k(W) ≤ k'(W)`. -/
theorem kDiagDom_div_two_le_kSuperpos_and_le {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) :
    kDiagDom W / 2 ≤ kSuperpos W ∧ kSuperpos W ≤ kDiagDom W := by
  constructor
  · by_cases hm0 : kDiagDom W / 2 = 0
    · rw [hm0]
      exact Nat.zero_le _
    · set m := kDiagDom W / 2
      set k' := kDiagDom W
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hk'n : k' ≤ n := kDiagDom_le W
      have hk'1 : 1 ≤ k' := by omega
      have hmn : m ≤ n := by omega
      have hk'top := (le_kDiagDom_iff_topKSum hk'1 hk'n).mp le_rfl
      refine (le_kSuperpos_iff_topKSum hm1 hmn).mpr fun i ↦ ?_
      calc topKSum m (fun j : {j : Fin n // j ≠ i} ↦
              Real.relu ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ) +
            topKSum (m - 1) (fun j : {j : Fin n // j ≠ i} ↦
              Real.relu (-⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ))
          ≤ topKSum (2 * m - 1) (fun j : {j : Fin n // j ≠ i} ↦
              |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|) :=
            topKSum_posPart_add_negPart_le hm1 _
        _ ≤ topKSum (k' - 1) (fun j : {j : Fin n // j ≠ i} ↦
              |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|) :=
            topKSum_mono_right (fun _ ↦ abs_nonneg _) (by omega)
        _ < ‖Matrix.frameCol W i‖ ^ 2 := hk'top i
  · by_cases hk0 : kSuperpos W = 0
    · rw [hk0]
      exact Nat.zero_le _
    · set k := kSuperpos W
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hkn : k ≤ n := kSuperpos_le W
      have hktop := (le_kSuperpos_iff_topKSum hk1 hkn).mp le_rfl
      refine (le_kDiagDom_iff_topKSum hk1 hkn).mpr fun i ↦ ?_
      exact lt_of_le_of_lt
        (topKSum_abs_le_posPart_add_negPart k fun j : {j : Fin n // j ≠ i} ↦
          ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ)
        (hktop i)

/-- Whenever all off-diagonal column inner products of `W` are nonpositive, the upper bound
`k(W) ≤ k'(W)` is saturated: `k(W) = k'(W)`. -/
theorem kSuperpos_eq_kDiagDom_of_inner_nonpos {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ}
    (hneg : ∀ i j : Fin n, i ≠ j → ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ≤ 0) :
    kSuperpos W = kDiagDom W := by
  refine le_antisymm (kDiagDom_div_two_le_kSuperpos_and_le W).2 ?_
  by_cases hk0 : kDiagDom W = 0
  · rw [hk0]
    exact Nat.zero_le _
  · set k := kDiagDom W
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hkn : k ≤ n := kDiagDom_le W
    have hktop := (le_kDiagDom_iff_topKSum hk1 hkn).mp le_rfl
    refine (le_kSuperpos_iff_topKSum hk1 hkn).mpr fun i ↦ ?_
    have hpos_zero : topKSum k (fun j : {j : Fin n // j ≠ i} ↦
        Real.relu ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ) = 0 := by
      obtain ⟨S, _, hSeq⟩ := exists_finset_card_eq_topKSum k
        (fun j : {j : Fin n // j ≠ i} ↦ Real.relu ⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ)
      rw [← hSeq]
      exact Finset.sum_eq_zero fun j _ ↦ Real.relu_of_nonpos (hneg i j.1 j.2.symm)
    have hneg_abs : (fun j : {j : Fin n // j ≠ i} ↦
        Real.relu (-⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ)) =
        (fun j : {j : Fin n // j ≠ i} ↦
          |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|) := by
      ext j
      have hle := hneg i j.1 j.2.symm
      rw [Real.relu_of_nonneg (neg_nonneg.mpr hle), abs_of_nonpos hle]
    rw [hpos_zero, zero_add, hneg_abs]
    exact hktop i

end ComparisonAndTightness

/-! ### Concrete `(2, 3)` Color Simplex ETF Illustration and Saturation Witness -/

section ColorSimplexETF

/-- The `(2, 3)` color simplex ETF with columns `(1, 0)`, `(-1/2, √3/2)`, `(-1/2, -√3/2)`
representing red, green, and blue in `ℝ²`. -/
noncomputable def colorETF : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, -(1 / 2 : ℝ), -(1 / 2 : ℝ);
     0, √3 / 2, -(√3 / 2)]

/-- Definitional unfolding of `colorETF`. -/
theorem colorETF_def :
    colorETF = !![1, -(1 / 2 : ℝ), -(1 / 2 : ℝ); 0, √3 / 2, -(√3 / 2)] := by rfl

/-- Every column of `colorETF` has unit norm (`‖w_j‖² = 1`). -/
private lemma colorETF_norm_sq (j : Fin 3) : ‖Matrix.frameCol colorETF j‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  have hsq : (|√3| / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  fin_cases j <;> simp [colorETF_def, Matrix.frameCol_apply] <;> linarith

/-- Distinct columns of `colorETF` have inner product `-1/2`. -/
private lemma colorETF_inner_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪Matrix.frameCol colorETF i, Matrix.frameCol colorETF j⟫_ℝ = -(1 / 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  have hmul : √3 / 2 * (√3 / 2) = 3 / 4 := by
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  fin_cases i <;> fin_cases j <;>
    simp_all [colorETF_def, Matrix.frameCol_apply] <;>
    linarith

/-- `colorETF` is an equiangular tight frame with frame bound `3/2`, squared column norm `1`,
and coherence `1/2`. -/
theorem isETF_colorETF : Matrix.IsETF colorETF (3 / 2) 1 (1 / 2) := by
  rw [Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
  refine ⟨⟨by norm_num, ?_⟩, by norm_num, by norm_num, colorETF_norm_sq, fun i j hij ↦ ?_⟩
  · ext r s
    have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Fin.sum_univ_three,
        colorETF_def] <;>
      nlinarith
  · rw [colorETF_inner_of_ne hij, Real.norm_eq_abs]
    norm_num

/-- The columns of `colorETF` are centered (sum to zero). -/
theorem isCentered_colorETF : IsCentered colorETF := by
  rw [isCentered_iff]
  ext r
  fin_cases r <;> simp [Fin.sum_univ_three, colorETF_def]
  ring

/-- Non-uniqueness without sparsity: dark red `(1/3, 0, 0)` and medium salmon `(1, 2/3, 2/3)`
map to the same vector in `ℝ²` under `colorETF`. -/
theorem colorETF_nonunique_general :
    colorETF *ᵥ ![1 / 3, 0, 0] = colorETF *ᵥ ![1, 2 / 3, 2 / 3] := by
  ext r
  fin_cases r
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, colorETF_def]
    norm_num
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, colorETF_def]

/-- Uniqueness under `2`-sparsity: nonnegative vectors of sparsity at most `2` are uniquely
determined by their image under `colorETF`. -/
theorem colorETF_injective_two_sparse {x y : Fin 3 → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    (hxsp : sparsity x ≤ 2) (hysp : sparsity y ≤ 2)
    (heq : colorETF *ᵥ x = colorETF *ᵥ y) : x = y := by
  have hrow0 := congrFun heq 0
  have hrow1 := congrFun heq 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, colorETF_def] at hrow0 hrow1
  have hsqrt : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hdiff12 : x 1 - y 1 = x 2 - y 2 := by nlinarith
  have hdiff01 : x 0 - y 0 = x 1 - y 1 := by linarith
  have hdiff : ∀ i : Fin 3, x i - y i = x 0 - y 0 := fun i ↦ by fin_cases i <;> dsimp <;> linarith
  have exists_zero (z : Fin 3 → ℝ) (hz : sparsity z ≤ 2) : ∃ i : Fin 3, z i = 0 := by
    have hlt : (Finset.univ.filter fun i : Fin 3 ↦ z i ≠ 0).card <
        (Finset.univ : Finset (Fin 3)).card := by
      rw [← sparsity_def]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨i, by simpa [Finset.mem_filter] using hi⟩
  obtain ⟨i, hxi⟩ := exists_zero x hxsp
  obtain ⟨j, hyj⟩ := exists_zero y hysp
  have hc_le : x 0 - y 0 ≤ 0 := by linarith [hdiff i, hy0 i]
  have hc_ge : 0 ≤ x 0 - y 0 := by linarith [hdiff j, hx0 j]
  ext k
  linarith [hdiff k]

/-- The diagonal-dominance threshold of `colorETF` is `2`. -/
theorem kDiagDom_colorETF : kDiagDom colorETF = 2 := by
  have hconst (i : Fin 3) :
      (fun j : {j : Fin 3 // j ≠ i} ↦
        |⟪Matrix.frameCol colorETF i, Matrix.frameCol colorETF j.1⟫_ℝ|) =
      fun _ ↦ (1 / 2 : ℝ) := by
    ext j
    rw [colorETF_inner_of_ne j.2.symm]
    norm_num
  have hge : 2 ≤ kDiagDom colorETF := by
    refine (le_kDiagDom_iff_topKSum (by omega) (by omega)).mpr fun i ↦ ?_
    have hcard : 1 ≤ Fintype.card {j : Fin 3 // j ≠ i} := by rw [card_subtype_ne_fin]; omega
    rw [hconst i, colorETF_norm_sq, topKSum_const_of_le hcard]
    norm_num
  have hlt : kDiagDom colorETF < 3 := by
    refine (kDiagDom_lt_iff_exists_topKSum_ge (by omega) (by omega)).mpr ⟨0, ?_⟩
    have hcard : 2 ≤ Fintype.card {j : Fin 3 // j ≠ (0 : Fin 3)} := by rw [card_subtype_ne_fin]
    rw [hconst 0, colorETF_norm_sq, topKSum_const_of_le hcard]
    norm_num
  omega

/-- The worst-case support-recovery threshold of `colorETF` is `2`, saturating
`kSuperpos W = kDiagDom W`. -/
theorem kSuperpos_colorETF : kSuperpos colorETF = 2 := by
  rw [kSuperpos_eq_kDiagDom_of_inner_nonpos, kDiagDom_colorETF]
  intro i j hij
  rw [colorETF_inner_of_ne hij]
  norm_num

end ColorSimplexETF

end Papers.arxiv_2608_27540
