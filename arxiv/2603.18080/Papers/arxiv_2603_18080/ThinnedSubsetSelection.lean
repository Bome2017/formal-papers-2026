module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.SubsetSelectionOpt

/-!
# Thinned Subset Selection and Comparison with Optimal GRR Mixtures

Formalizes Remark 12.2 from Section 12 of Alex Shvets,
*"Growing Alphabets in Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and
Low-Budget Equivariant Design"* (`arXiv:2603.18080v2`) under standard Lean axioms:

1. Thinned subset-selection channel `thinnedSubsetSelChannel` on `Option (SubsetAlphabet d s)`, with
   Markov kernel, full-support, $\varepsilon_0$-LDP, and exact pairwise $\chi^2$ formula
   $p\,C_{d,s}(\lambda)$ (`pairwiseChiSq_thinnedSubsetSelChannel`).
2. Signal coefficient `ssKappa`, affine-projected unbiased inverse estimator
   `thinnedSubsetSelEstimator`, and exact fixed-composition risk formula
   (`thinnedSubsetSelEstimator_properties`).
3. Low-budget slope bound `ssRatio_le_low_slope` and `rem_ss_thinned`, showing that for
   $p\,C_{d,s}(\lambda) \le C_\ast(d)$ thinned subset selection never beats `optimalMixRisk`, with
   equality if and only if $s = 1$ and $\lambda = \sqrt{d - 1}$.

## Main declarations

- `Papers.arxiv_2603_18080.thinnedSubsetSelChannel`,
  `Papers.arxiv_2603_18080.pairwiseChiSq_thinnedSubsetSelChannel`
- `Papers.arxiv_2603_18080.ssKappa`,
  `Papers.arxiv_2603_18080.thinnedSSInclusionCount`,
  `Papers.arxiv_2603_18080.thinnedSSNonNullCount`,
  `Papers.arxiv_2603_18080.thinnedSubsetSelEstimator`,
  `Papers.arxiv_2603_18080.thinnedSubsetSelEstimator_properties`
- `Papers.arxiv_2603_18080.ssKappa_div_ssBudget`,
  `Papers.arxiv_2603_18080.ssRatio_le_low_slope`,
  `Papers.arxiv_2603_18080.rem_ss_thinned`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`),
  `\label{rem:ss-thinned}`.
-/

public section

open ProbabilityTheory InformationTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2603_18080

/-! ### Remark 12.2: Thinned Subset Selection -/

section ThinnedSubsetSelection

/-- Thinned subset-selection channel. -/
noncomputable def thinnedSubsetSelChannel (d s : ℕ) (p lam : ℝ) (x : Fin d) :
    Option (SubsetAlphabet d s) → ℝ
  | some S => p * subsetSelChannel d s lam x S
  | none => 1 - p

/-- Unapplied unfolding formula for `thinnedSubsetSelChannel`. -/
lemma thinnedSubsetSelChannel_def (d s : ℕ) (p lam : ℝ) (x : Fin d) :
    thinnedSubsetSelChannel d s p lam x = fun o ↦ match o with
      | some S => p * subsetSelChannel d s lam x S
      | none => 1 - p := by rfl

/-- Evaluation of `thinnedSubsetSelChannel` on non-null subset outputs. -/
@[simp, grind =]
lemma thinnedSubsetSelChannel_some (d s : ℕ) (p lam : ℝ) (x : Fin d) (S : SubsetAlphabet d s) :
    thinnedSubsetSelChannel d s p lam x (some S) = p * subsetSelChannel d s lam x S := by rfl

/-- Evaluation of `thinnedSubsetSelChannel` on the null output `none`. -/
@[simp, grind =]
lemma thinnedSubsetSelChannel_none (d s : ℕ) (p lam : ℝ) (x : Fin d) :
    thinnedSubsetSelChannel d s p lam x none = 1 - p := by rfl

/-- `thinnedSubsetSelChannel d s p lam` is a discrete Markov kernel for $1 \le s \le d - 1$,
$0 \le p \le 1$, and $\lambda \ge 0$. -/
theorem isDiscreteMarkovKernel_thinnedSubsetSelChannel {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 0 ≤ lam) :
    IsDiscreteMarkovKernel (thinnedSubsetSelChannel d s p lam) := by
  have hK := isDiscreteMarkovKernel_subsetSelChannel hs hsd hlam
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]; refine ⟨fun x o ↦ ?_, fun x ↦ ?_⟩
  · cases o with
    | none => simp only [thinnedSubsetSelChannel_none]; linarith
    | some S => exact mul_nonneg hp0 (hK.nonneg x S)
  · rw [Fintype.sum_option, thinnedSubsetSelChannel_none]
    simp_rw [thinnedSubsetSelChannel_some, ← Finset.mul_sum, hK.sum_eq_one x]; ring

/-- `thinnedSubsetSelChannel d s p lam` has full support for $1 \le s \le d - 1$, $0 < p < 1$,
and $\lambda > 0$. -/
theorem hasFullSupport_thinnedSubsetSelChannel {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam : 0 < lam) :
    HasFullSupport (thinnedSubsetSelChannel d s p lam) := by
  have hpos := hasFullSupport_subsetSelChannel hs hsd hlam
  refine hasFullSupport_iff.mpr fun x o ↦ ?_
  cases o with
  | none => simp only [thinnedSubsetSelChannel_none]; linarith
  | some S => exact mul_pos hp0 (hpos x S)

/-- `thinnedSubsetSelChannel d s p (Real.exp ε₀)` is $\varepsilon_0$-LDP for $1 \le s \le d - 1$,
$0 \le p \le 1$, and $\varepsilon_0 \ge 0$. -/
theorem isLDP_thinnedSubsetSelChannel {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {p ε₀ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε₀ : 0 ≤ ε₀) :
    IsLDP (thinnedSubsetSelChannel d s p (Real.exp ε₀)) ε₀ := by
  have hL := isLDP_subsetSelChannel hs hsd hε₀
  refine ⟨isDiscreteMarkovKernel_thinnedSubsetSelChannel hs hsd hp0 hp1 (Real.exp_pos ε₀).le,
    fun x x' o ↦ ?_⟩
  cases o with
  | none => simp only [thinnedSubsetSelChannel_none]
            exact le_mul_of_one_le_left (sub_nonneg.mpr hp1) (Real.one_le_exp hε₀)
  | some S => simp only [thinnedSubsetSelChannel_some]; rw [mul_left_comm (Real.exp ε₀)]
              exact mul_le_mul_of_nonneg_left (hL.le_exp_mul x x' S) hp0

/-- Exact canonical pairwise $\chi^2$ divergence of `thinnedSubsetSelChannel` is
$p\,C_{d,s}(\lambda)$. -/
theorem pairwiseChiSq_thinnedSubsetSelChannel {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {p lam : ℝ} (hp0 : 0 ≤ p) (hlam : 0 < lam) {a b : Fin d} (hab : a ≠ b) :
    pairwiseChiSq (thinnedSubsetSelChannel d s p lam) a b = p * ssBudget d (s : ℝ) lam := by
  rw [pairwiseChiSq_def, Fintype.sum_option]
  simp only [thinnedSubsetSelChannel_none, sub_self, zero_pow two_ne_zero, zero_div, zero_add]
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [thinnedSubsetSelChannel_some]
  · have hpos := hasFullSupport_subsetSelChannel hs hsd hlam
    have hterm : ∀ S : SubsetAlphabet d s,
        (thinnedSubsetSelChannel d s p lam b (some S) -
          thinnedSubsetSelChannel d s p lam a (some S)) ^ 2 /
          thinnedSubsetSelChannel d s p lam a (some S) =
          p * ((subsetSelChannel d s lam b S - subsetSelChannel d s lam a S) ^ 2 /
            subsetSelChannel d s lam a S) := fun S ↦ by
      simp only [thinnedSubsetSelChannel_some]
      field_simp [hp_pos.ne', (hpos a S).ne']
    simp_rw [hterm, ← Finset.mul_sum, ← pairwiseChiSq_def,
      pairwiseChiSq_subsetSelChannel hs hsd hlam hab]

/-- Signal coefficient $\kappa_{d,s}(\lambda)$. -/
noncomputable def ssKappa (d : ℕ) (s lam : ℝ) : ℝ :=
  s * ((d : ℝ) - s) * (lam - 1) ^ 2 / (((d : ℝ) - 1) * ((d : ℝ) + s * (lam - 1)) ^ 2)

/-- Unfolding formula for `ssKappa`. -/
lemma ssKappa_def (d : ℕ) (s lam : ℝ) :
    ssKappa d s lam =
      s * ((d : ℝ) - s) * (lam - 1) ^ 2 / (((d : ℝ) - 1) * ((d : ℝ) + s * (lam - 1)) ^ 2) :=
  by rfl

/-- Coordinate-inclusion counts for non-null subset responses of `thinnedSubsetSelChannel`. -/
def thinnedSSInclusionCount (d s : ℕ) {n : ℕ}
    (N : ValidHist (Y := Option (SubsetAlphabet d s)) n) (j : Fin d) : ℕ :=
  ∑ S : SubsetAlphabet d s, if j ∈ S.1 then N.1 (some S) else 0

/-- Unapplied unfolding formula for `thinnedSSInclusionCount`. -/
lemma thinnedSSInclusionCount_def (d s : ℕ) {n : ℕ}
    (N : ValidHist (Y := Option (SubsetAlphabet d s)) n) :
    thinnedSSInclusionCount d s N = fun j ↦
      ∑ S : SubsetAlphabet d s, if j ∈ S.1 then N.1 (some S) else 0 := by rfl

/-- Pointwise evaluation of `thinnedSSInclusionCount`. -/
@[simp, grind =]
lemma thinnedSSInclusionCount_apply (d s : ℕ) {n : ℕ}
    (N : ValidHist (Y := Option (SubsetAlphabet d s)) n) (j : Fin d) :
    thinnedSSInclusionCount d s N j =
      ∑ S : SubsetAlphabet d s, if j ∈ S.1 then N.1 (some S) else 0 := by rfl

/-- Total count of non-null subset responses in a histogram `N`. -/
def thinnedSSNonNullCount (d s : ℕ) {n : ℕ}
    (N : ValidHist (Y := Option (SubsetAlphabet d s)) n) : ℕ :=
  ∑ S : SubsetAlphabet d s, N.1 (some S)

/-- Unfolding formula for `thinnedSSNonNullCount`. -/
lemma thinnedSSNonNullCount_def (d s : ℕ) {n : ℕ}
    (N : ValidHist (Y := Option (SubsetAlphabet d s)) n) :
    thinnedSSNonNullCount d s N = ∑ S : SubsetAlphabet d s, N.1 (some S) := by rfl

private lemma sum_thinnedSSInclusionCount (d s : ℕ) {n : ℕ}
    (N : ValidHist (Y := Option (SubsetAlphabet d s)) n) :
    ∑ j : Fin d, thinnedSSInclusionCount d s N j = s * thinnedSSNonNullCount d s N := by
  simp_rw [thinnedSSInclusionCount_apply, thinnedSSNonNullCount_def]; rw [Finset.sum_comm]
  have hS : ∀ S : SubsetAlphabet d s,
      (∑ j : Fin d, if j ∈ S.1 then N.1 (some S) else 0) = s * N.1 (some S) := fun S ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      show Finset.univ.filter (fun j : Fin d ↦ j ∈ S.1) = S.1 by ext; simp, S.2]
  simp_rw [hS, ← Finset.mul_sum]

/-- Affine-projected unbiased inverse estimator for `thinnedSubsetSelChannel`. -/
noncomputable def thinnedSubsetSelEstimator (d s : ℕ) (p lam : ℝ) {n : ℕ}
    (N : ValidHist (Y := Option (SubsetAlphabet d s)) n) (j : Fin d) : ℝ :=
  1 / (d : ℝ) + (1 / (p * (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam))) *
    ((thinnedSSInclusionCount d s N j : ℝ) / (n : ℝ) -
      ((s : ℝ) / (d : ℝ)) * ((thinnedSSNonNullCount d s N : ℝ) / (n : ℝ)))

/-- Unapplied unfolding formula for `thinnedSubsetSelEstimator`. -/
lemma thinnedSubsetSelEstimator_def (d s : ℕ) (p lam : ℝ) {n : ℕ}
    (N : ValidHist (Y := Option (SubsetAlphabet d s)) n) :
    thinnedSubsetSelEstimator d s p lam N = fun j ↦
      1 / (d : ℝ) + (1 / (p * (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam))) *
        ((thinnedSSInclusionCount d s N j : ℝ) / (n : ℝ) -
          ((s : ℝ) / (d : ℝ)) * ((thinnedSSNonNullCount d s N : ℝ) / (n : ℝ))) := by rfl

/-- Pointwise evaluation of `thinnedSubsetSelEstimator`. -/
@[simp, grind =]
lemma thinnedSubsetSelEstimator_apply (d s : ℕ) (p lam : ℝ) {n : ℕ}
    (N : ValidHist (Y := Option (SubsetAlphabet d s)) n) (j : Fin d) :
    thinnedSubsetSelEstimator d s p lam N j =
      1 / (d : ℝ) + (1 / (p * (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam))) *
        ((thinnedSSInclusionCount d s N j : ℝ) / (n : ℝ) -
          ((s : ℝ) / (d : ℝ)) * ((thinnedSSNonNullCount d s N : ℝ) / (n : ℝ))) := by rfl

private noncomputable def thinnedSSUserScore (d s : ℕ) (p lam : ℝ) :
    Option (SubsetAlphabet d s) → Fin d → ℝ
  | some S, j => 1 / (d : ℝ) + ((if j ∈ S.1 then (1 : ℝ) else 0) - (s : ℝ) / (d : ℝ)) /
      (p * (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam))
  | none, _ => 1 / (d : ℝ)

private lemma thinnedSubsetSelEstimator_tupleToHist (d s : ℕ) (p lam : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (y : Fin n → Option (SubsetAlphabet d s)) (j : Fin d) :
    thinnedSubsetSelEstimator d s p lam (tupleToHist y) j =
      (1 / (n : ℝ)) * ∑ i : Fin n, thinnedSSUserScore d s p lam (y i) j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℝ := p * (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam)
  let c : Option (SubsetAlphabet d s) → ℝ := fun o ↦ match o with
    | some S => ((if j ∈ S.1 then (1 : ℝ) else 0) - (s : ℝ) / (d : ℝ)) / g
    | none => 0
  have hscore : ∀ i : Fin n, thinnedSSUserScore d s p lam (y i) j = 1 / (d : ℝ) + c (y i) :=
    fun i ↦ by cases y i <;> simp [thinnedSSUserScore, c, g]
  simp_rw [hscore, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, ← mul_assoc, one_div_mul_cancel hn0, one_mul,
    sum_tuple_eq_sum_tupleToHist y c, Fintype.sum_option]
  have hnone : ((tupleToHist y).1 none : ℝ) * c none = 0 := by simp [c]
  rw [hnone, zero_add, thinnedSubsetSelEstimator_apply]; congr 1
  have hsum_some : ∑ S : SubsetAlphabet d s, ((tupleToHist y).1 (some S) : ℝ) * c (some S) =
      ((thinnedSSInclusionCount d s (tupleToHist y) j : ℝ) -
        ((s : ℝ) / (d : ℝ)) * (thinnedSSNonNullCount d s (tupleToHist y) : ℝ)) / g := by
    have hterm : ∀ S : SubsetAlphabet d s, ((tupleToHist y).1 (some S) : ℝ) * c (some S) =
        ((if j ∈ S.1 then ((tupleToHist y).1 (some S) : ℝ) else 0) -
          ((s : ℝ) / (d : ℝ)) * ((tupleToHist y).1 (some S) : ℝ)) / g := fun S ↦ by
      dsimp [c]; split_ifs <;> ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 1
    rw [thinnedSSInclusionCount_apply, thinnedSSNonNullCount_def, Nat.cast_sum, Nat.cast_sum]
    congr 1; exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  rw [hsum_some]; dsimp [g]; ring

private lemma thinnedSSUserScore_unbiased {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {p lam : ℝ} (hp0 : 0 < p) (hlam0 : 0 ≤ lam) (hlam1 : lam ≠ 1) (u j : Fin d) :
    ∑ o : Option (SubsetAlphabet d s),
      thinnedSubsetSelChannel d s p lam u o * thinnedSSUserScore d s p lam o j =
        if u = j then 1 else 0 := by
  have hd : 2 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden' := ssDenom_add_ne_zero hs hsd hlam0
  have hgap_ne := ssHitProb_sub_ssMissProb_ne_zero hs hsd hlam0 hlam1
  have hK := isDiscreteMarkovKernel_subsetSelChannel hs hsd hlam0
  rw [Fintype.sum_option, thinnedSubsetSelChannel_none, thinnedSSUserScore]
  have hsome : ∑ S : SubsetAlphabet d s,
      thinnedSubsetSelChannel d s p lam u (some S) * thinnedSSUserScore d s p lam (some S) j =
      p * (1 / (d : ℝ)) + ((∑ S : SubsetAlphabet d s,
        if j ∈ S.1 then subsetSelChannel d s lam u S else 0) - (s : ℝ) / (d : ℝ)) /
          (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam) := by
    have hterm : ∀ S : SubsetAlphabet d s,
        thinnedSubsetSelChannel d s p lam u (some S) * thinnedSSUserScore d s p lam (some S) j =
          p * (1 / (d : ℝ)) * subsetSelChannel d s lam u S +
            ((if j ∈ S.1 then subsetSelChannel d s lam u S else 0) -
              ((s : ℝ) / (d : ℝ)) * subsetSelChannel d s lam u S) /
              (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam) := fun S ↦ by
      simp only [thinnedSubsetSelChannel_some, thinnedSSUserScore]
      split_ifs <;> field_simp [hp0.ne', hd0, hgap_ne]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hK.sum_eq_one u, mul_one]
  rw [hsome]; have hid := ssHitProb_add_mul_ssMissProb hd (s : ℝ) lam hden'
  split_ifs with h
  · subst h; rw [sum_subsetSelChannel_mem_self hs hsd hlam0 u]; field_simp [hd0, hgap_ne]; linarith
  · rw [sum_subsetSelChannel_mem_ne hs hsd hlam0 (Ne.symm h)]; field_simp [hd0, hgap_ne]; linarith

private lemma thinnedSSUserScore_sq_sum {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {p lam : ℝ} (hp0 : 0 < p) (hlam0 : 0 ≤ lam) (hlam1 : lam ≠ 1) (u : Fin d) :
    ∑ o : Option (SubsetAlphabet d s),
      thinnedSubsetSelChannel d s p lam u o * ∑ j : Fin d, thinnedSSUserScore d s p lam o j ^ 2 =
        1 / (d : ℝ) + ((d : ℝ) - 1) / ((d : ℝ) * (p * ssKappa d (s : ℝ) lam)) := by
  have hd : 2 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden' := ssDenom_add_ne_zero hs hsd hlam0
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hds_pos := ssSub_pos hs hsd
  have hd1_pos := ssDim_sub_one_pos hd
  have hl1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hK := isDiscreteMarkovKernel_subsetSelChannel hs hsd hlam0
  let c : ℝ := 1 / (p * (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam))
  have hS_sq : ∀ S : SubsetAlphabet d s,
      ∑ j : Fin d, thinnedSSUserScore d s p lam (some S) j ^ 2 =
        1 / (d : ℝ) + c ^ 2 * ((s : ℝ) * ((d : ℝ) - (s : ℝ)) / (d : ℝ)) := fun S ↦ by
    have hterm : ∀ j : Fin d, thinnedSSUserScore d s p lam (some S) j ^ 2 =
        (1 / (d : ℝ)) ^ 2 + 2 * (1 / (d : ℝ)) * c *
          ((if j ∈ S.1 then (1 : ℝ) else 0) - (s : ℝ) / (d : ℝ)) +
          c ^ 2 * ((if j ∈ S.1 then (1 : ℝ) else 0) - (s : ℝ) / (d : ℝ)) ^ 2 := fun j ↦ by
      simp only [thinnedSSUserScore, c]; ring
    have hind : ∑ j : Fin d, (if j ∈ S.1 then (1 : ℝ) else 0) = (s : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const,
        show Finset.univ.filter (fun j : Fin d ↦ j ∈ S.1) = S.1 by ext; simp,
        S.2, nsmul_eq_mul, mul_one]
    have h1 : ∑ j : Fin d, ((if j ∈ S.1 then (1 : ℝ) else 0) - (s : ℝ) / (d : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hind, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hd0]; ring
    have h2 : ∑ j : Fin d, ((if j ∈ S.1 then (1 : ℝ) else 0) - (s : ℝ) / (d : ℝ)) ^ 2 =
        (s : ℝ) * ((d : ℝ) - (s : ℝ)) / (d : ℝ) := by
      have hsq : ∀ j : Fin d, ((if j ∈ S.1 then (1 : ℝ) else 0) - (s : ℝ) / (d : ℝ)) ^ 2 =
          (if j ∈ S.1 then (1 : ℝ) else 0) -
            2 * ((s : ℝ) / (d : ℝ)) * (if j ∈ S.1 then (1 : ℝ) else 0) +
            ((s : ℝ) / (d : ℝ)) ^ 2 := fun j ↦ by split_ifs <;> ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hind,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd0]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, h1, h2, mul_zero, add_zero]; field_simp [hd0]
  rw [Fintype.sum_option, thinnedSubsetSelChannel_none,
    show ∑ j : Fin d, thinnedSSUserScore d s p lam none j ^ 2 = 1 / (d : ℝ) by
      simp only [thinnedSSUserScore, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hd0]]
  simp_rw [thinnedSubsetSelChannel_some, hS_sq, ← Finset.sum_mul, ← Finset.mul_sum,
    hK.sum_eq_one u, mul_one]
  have hkap_eq : p * c ^ 2 * ((s : ℝ) * ((d : ℝ) - (s : ℝ)) / (d : ℝ)) =
      ((d : ℝ) - 1) / ((d : ℝ) * (p * ssKappa d (s : ℝ) lam)) := by
    dsimp [c]; rw [ssHitProb_sub_ssMissProb hd _ _ hden', ssKappa_def]
    field_simp [hp0.ne', hd0, hd1_pos.ne', hs_pos.ne', hds_pos.ne', hl1, hden']
  linarith

/-- Properties of `thinnedSubsetSelEstimator`. -/
theorem thinnedSubsetSelEstimator_properties {d s n : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    (hn : 1 ≤ n) {p lam : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≠ 1)
    (x : Fin n → Fin d) :
    (∀ N : ValidHist (Y := Option (SubsetAlphabet d s)) n,
      (∑ j : Fin d, thinnedSubsetSelEstimator d s p lam N j = 1) ∧
        (thinnedSubsetSelEstimator d s p lam N - empiricalComp x ∈ SimplexTangent d)) ∧
    (∀ j : Fin d,
      fixedCompMean (thinnedSubsetSelChannel d s p lam) x
        (thinnedSubsetSelEstimator d s p lam) j = empiricalComp x j) ∧
    fixedCompSqRisk (thinnedSubsetSelChannel d s p lam) x
        (thinnedSubsetSelEstimator d s p lam) =
      (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (1 / (p * ssKappa d (s : ℝ) lam) - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK := isDiscreteMarkovKernel_thinnedSubsetSelChannel hs hsd hp0.le hp1 hlam0
  have hsum_one : ∀ N : ValidHist (Y := Option (SubsetAlphabet d s)) n,
      ∑ j : Fin d, thinnedSubsetSelEstimator d s p lam N j = 1 := fun N ↦ by
    simp_rw [thinnedSubsetSelEstimator_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hd0, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hcnt : ∑ j : Fin d, (thinnedSSInclusionCount d s N j : ℝ) =
        (s : ℝ) * (thinnedSSNonNullCount d s N : ℝ) := by
      exact_mod_cast sum_thinnedSSInclusionCount d s N
    rw [hcnt, show (s : ℝ) * (thinnedSSNonNullCount d s N : ℝ) / (n : ℝ) -
      (d : ℝ) * ((s : ℝ) / (d : ℝ) * ((thinnedSSNonNullCount d s N : ℝ) / (n : ℝ))) = 0 by
      field_simp [hd0, hn0]; ring, mul_zero, add_zero]
  refine ⟨fun N ↦ ⟨hsum_one N, ?_⟩, fun j ↦ ?_, ?_⟩
  · rw [mem_simplexTangent_iff]; simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum_one N,
      (empiricalComp_mem_simplexSet hn x).2, sub_self]
  · exact fixedCompMean_additive hK x (thinnedSubsetSelEstimator d s p lam)
      (thinnedSSUserScore d s p lam) (thinnedSubsetSelEstimator_tupleToHist d s p lam hn)
      (thinnedSSUserScore_unbiased hs hsd hp0 hlam0 hlam1) j
  · rw [fixedCompSqRisk_additive hK x (thinnedSubsetSelEstimator d s p lam)
        (thinnedSSUserScore d s p lam) (thinnedSubsetSelEstimator_tupleToHist d s p lam hn)
        (thinnedSSUserScore_unbiased hs hsd hp0 hlam0 hlam1)]
    simp_rw [thinnedSSUserScore_sq_sum hs hsd hp0 hlam0 hlam1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0, hn0]; ring

/-- Exact ratio $\kappa_{d,s}(\lambda) / C_{d,s}(\lambda)$. -/
theorem ssKappa_div_ssBudget {d : ℕ} (hd : 2 ≤ d) {s lam : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) (hlam : 1 < lam) :
    ssKappa d s lam / ssBudget d s lam = lam / ((lam + 1) * ((d : ℝ) + s * (lam - 1))) := by
  have hd1 := (ssDim_sub_one_pos hd).ne'
  have hden' : (d : ℝ) + s * (lam - 1) ≠ 0 := by
    rw [show (d : ℝ) + s * (lam - 1) = lam * s + (d : ℝ) - s by ring]
    exact (ssBudget_den_pos_of_mem hd hs0.le hlam.le).ne'
  rw [ssKappa_def, ssBudget_def, show lam * s + (d : ℝ) - s = (d : ℝ) + s * (lam - 1) by ring]
  field_simp [hd1, hs0.ne', (sub_pos.mpr hsd).ne', (by linarith : lam ≠ 0),
    (by linarith : lam - 1 ≠ 0), (by linarith : lam + 1 ≠ 0), hden']

/-- **Remark 12.2 ratio bound**. -/
theorem ssRatio_le_low_slope {d : ℕ} (hd : 3 ≤ d) {s lam : ℝ} (hs : 1 ≤ s) (hlam : 1 < lam) :
    lam / ((lam + 1) * ((d : ℝ) + s * (lam - 1))) ≤ 1 / ((d : ℝ) + 2 * lambdaThreshold d) ∧
    (lam / ((lam + 1) * ((d : ℝ) + s * (lam - 1))) = 1 / ((d : ℝ) + 2 * lambdaThreshold d) ↔
      s = 1 ∧ lam = lambdaThreshold d) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hls := one_lt_lambdaThreshold hd; have hsq := sq_lambdaThreshold (by omega : 1 ≤ d)
  have hden1 : 0 < (lam + 1) * ((d : ℝ) + s * (lam - 1)) := mul_pos (by linarith) (by nlinarith)
  have hden2 : 0 < (d : ℝ) + 2 * lambdaThreshold d := by linarith
  have hid : (lam + 1) * ((d : ℝ) + s * (lam - 1)) - lam * ((d : ℝ) + 2 * lambdaThreshold d) =
      (lam + 1) * (s - 1) * (lam - 1) + (lam - lambdaThreshold d) ^ 2 := by nlinarith [hsq]
  have ha : 0 ≤ (lam + 1) * (s - 1) * (lam - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hs)) (by linarith)
  have hle : lam / ((lam + 1) * ((d : ℝ) + s * (lam - 1))) ≤
      1 / ((d : ℝ) + 2 * lambdaThreshold d) := by
    rw [div_le_div_iff₀ hden1 hden2, one_mul]; linarith [sq_nonneg (lam - lambdaThreshold d)]
  refine ⟨hle, ?_⟩
  rw [div_eq_div_iff hden1.ne' hden2.ne', one_mul]; constructor
  · intro heq
    have hb : 0 ≤ (lam - lambdaThreshold d) ^ 2 := sq_nonneg _
    have ha0 : (lam + 1) * (s - 1) * (lam - 1) = 0 := by linarith
    have hb0 : (lam - lambdaThreshold d) ^ 2 = 0 := by linarith
    have hs1 : s - 1 = 0 := by
      rcases mul_eq_zero.mp ha0 with h1 | h1
      · exact (mul_eq_zero.mp h1).resolve_left (by linarith)
      · linarith
    exact ⟨by linarith, by linarith [sq_eq_zero_iff.mp hb0]⟩
  · rintro ⟨rfl, rfl⟩; linarith

/-- **Remark 12.2**: for $d \ge 3$, $n \ge 1$, $1 \le s \le d - 1$,
$0 < p \le 1$, $\lambda > 1$, with budget $C = p\,C_{d,s}(\lambda) \le C_\ast(d)$, thinned
subset selection never beats `optimalMixRisk d n C`, with equality iff $s = 1$ and
$\lambda = \sqrt{d - 1}$. -/
theorem rem_ss_thinned {d s n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hlam : 1 < lam)
    (hCle : p * ssBudget d (s : ℝ) lam ≤ criticalBudget d) (x : Fin n → Fin d) :
    let C := p * ssBudget d (s : ℝ) lam
    (∀ a b : Fin d, a ≠ b → pairwiseChiSq (thinnedSubsetSelChannel d s p lam) a b = C) ∧
    ssKappa d (s : ℝ) lam / ssBudget d (s : ℝ) lam ≤ 1 / ((d : ℝ) + 2 * lambdaThreshold d) ∧
    optimalMixRisk d n C ≤
      fixedCompSqRisk (thinnedSubsetSelChannel d s p lam) x
        (thinnedSubsetSelEstimator d s p lam) ∧
    (fixedCompSqRisk (thinnedSubsetSelChannel d s p lam) x
        (thinnedSubsetSelEstimator d s p lam) = optimalMixRisk d n C ↔
      s = 1 ∧ lam = lambdaThreshold d) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hds_pos := ssSub_pos hs hsd
  have hsd' : (s : ℝ) < (d : ℝ) := by linarith
  have hB_pos : 0 < ssBudget d (s : ℝ) lam := by
    rw [ssBudget_def]
    exact div_pos (mul_pos (mul_pos (mul_pos hs0 hds_pos) (sq_pos_of_pos (by linarith)))
      (by linarith)) (mul_pos (mul_pos (by linarith) (by linarith))
      (ssBudget_den_pos_of_mem (by omega) hs0.le hlam.le))
  have hC_pos : 0 < p * ssBudget d (s : ℝ) lam := mul_pos hp0 hB_pos
  have hkap_pos : 0 < ssKappa d (s : ℝ) lam := by
    rw [ssKappa_def]
    exact div_pos (mul_pos (mul_pos hs0 hds_pos) (sq_pos_of_pos (by linarith)))
      (mul_pos (by linarith) (sq_pos_of_pos (by nlinarith)))
  have hrat_eq := ssKappa_div_ssBudget (by omega : 2 ≤ d) hs0 hsd' hlam
  have hrat_le := ssRatio_le_low_slope hd hs1 hlam
  have hopt_eq : optimalMixRisk d n (p * ssBudget d (s : ℝ) lam) =
      (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) *
        (((d : ℝ) + 2 * lambdaThreshold d) / (p * ssBudget d (s : ℝ) lam) - 1) := by
    rw [optimalMixRisk_def, optimalSignalFrontier_def]; simp only [hCle, ↓reduceIte, one_div_div]
  have hrisk_eq := (thinnedSubsetSelEstimator_properties hs hsd hn hp0 hp1 (by linarith)
    hlam.ne' x).2.2
  have hfac_pos : 0 < ((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ)) :=
    div_pos (by linarith) (mul_pos (Nat.cast_pos.mpr hn) (by linarith))
  have hbound : ((d : ℝ) + 2 * lambdaThreshold d) / (p * ssBudget d (s : ℝ) lam) ≤
      1 / (p * ssKappa d (s : ℝ) lam) := by
    rw [← one_div_div (p * ssBudget d (s : ℝ) lam) ((d : ℝ) + 2 * lambdaThreshold d)]
    refine one_div_le_one_div_of_le (mul_pos hp0 hkap_pos) ?_
    have hm := mul_le_mul_of_nonneg_left (hrat_eq ▸ hrat_le.1) hC_pos.le
    rw [show p * ssBudget d (s : ℝ) lam * (ssKappa d (s : ℝ) lam / ssBudget d (s : ℝ) lam) =
      p * ssKappa d (s : ℝ) lam by field_simp [hB_pos.ne'], mul_one_div] at hm
    exact hm
  refine ⟨fun a b hab ↦ pairwiseChiSq_thinnedSubsetSelChannel hs hsd hp0.le (by linarith) hab,
    hrat_eq ▸ hrat_le.1, ?_, ?_⟩
  · rw [hopt_eq, hrisk_eq]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right hbound 1) hfac_pos.le
  · rw [hrisk_eq, hopt_eq]
    have hdt : (d : ℝ) + 2 * lambdaThreshold d ≠ 0 := by have := one_lt_lambdaThreshold hd; linarith
    have heq_iff : (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (1 / (p * ssKappa d (s : ℝ) lam) - 1) =
        (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) *
          (((d : ℝ) + 2 * lambdaThreshold d) / (p * ssBudget d (s : ℝ) lam) - 1) ↔
        ssKappa d (s : ℝ) lam / ssBudget d (s : ℝ) lam =
          1 / ((d : ℝ) + 2 * lambdaThreshold d) := by
      rw [mul_right_inj' hfac_pos.ne', sub_left_inj,
        div_eq_div_iff (mul_pos hp0 hkap_pos).ne' hC_pos.ne',
        div_eq_div_iff hB_pos.ne' hdt, one_mul, one_mul]
      exact ⟨fun h ↦ mul_left_cancel₀ hp0.ne' (by linarith), fun h ↦ by nlinarith⟩
    rw [heq_iff, hrat_eq, hrat_le.2]
    exact ⟨fun ⟨hs_r, hl⟩ ↦ ⟨by exact_mod_cast hs_r, hl⟩,
      fun ⟨hs1_nat, hl⟩ ↦ ⟨by simp [hs1_nat], hl⟩⟩

end ThinnedSubsetSelection

end Papers.arxiv_2603_18080
