module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter DelMastro, Daniel Appelö, Yingda
   Cheng, "Completely Positive and Trace Preserving Schemes with Tensor Train Compression for
   the Lindblad Equation", arXiv:2605.01494 (v1), https://arxiv.org/abs/2605.01494v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01494.RankTruncation
public import Papers.arxiv_2605_01494.TensorTrainMPO

/-!
# Column-Norm Screening, Shared Sketching, and Adaptive TT-SVD Rounding

This module formalizes column-norm screening, residual error-budget partitioning, shared-sketching
tensor-train contraction linearity for randomized rounding, sequential perturbed partial sums,
exact and squared-budget quadratic perturbation thresholds, sum- and column-level adaptive TT-SVD
tolerances, and the end-to-end `TT-Compress` density-matrix compression guarantee from
`arXiv:2605.01494v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_01494.screenedCols`, `Papers.arxiv_2605_01494.normScreenRank`,
  `Papers.arxiv_2605_01494.sum_trailing_colNorm2_sq_le_of_antitone`,
  `Papers.arxiv_2605_01494.frobenius_norm_total_budget_of_screening`: column-norm screening slice
  $X_{R_0} = X(:, :R_0)$, outer-product tail identity and Frobenius bound, optimality of discarding
  trailing columns under decreasing column norms, minimal screening rank selector, and three-way
  error-budget partitioning $\tau \ge \tau_{\mathrm{screen}} + \tau_{\mathrm{SVD}} +
  \tau_{\mathrm{TT}}$.
* `Papers.arxiv_2605_01494.TTFactorMatrix.toFinFactorMatrix`,
  `Papers.arxiv_2605_01494.sketchPartialRL`, `Papers.arxiv_2605_01494.sketchOverlap`,
  `Papers.arxiv_2605_01494.sum_sketchOverlap_eq_inner_exactSVDFactor`: flattened tensor-train
  factor matrix, right-to-left partial contractions $P_{j,k}$ against a single shared sketching
  tensor train $\omega$, full sketch overlaps, and multi-column linearity showing that $R_0$
  shared-$\omega$ contractions determine the exact sketched overlaps of all $r$ target SVD columns.
* `Papers.arxiv_2605_01494.perturbedPartialSum`, `Papers.arxiv_2605_01494.quadTolExact`,
  `Papers.arxiv_2605_01494.quadTolPaperSq`, `Papers.arxiv_2605_01494.quadCoreTol`,
  `Papers.arxiv_2605_01494.constSumStepTolExact`,
  `Papers.arxiv_2605_01494.constSumStepTolPaperSq`,
  `Papers.arxiv_2605_01494.adaptiveSumTol`, `Papers.arxiv_2605_01494.adaptiveColBudget`,
  `Papers.arxiv_2605_01494.adaptiveColTol`: sequential inexact binary additions, sharp quadratic
  root equivalence vs. small-tolerance squared-budget sufficiency, per-core randomized sweep and
  constant per-sum step tolerances, and sum- and column-level adaptive TT-SVD error control.
* `Papers.arxiv_2605_01494.screenResidualBudget`,
  `Papers.arxiv_2605_01494.svdResidualBudget`,
  `Papers.arxiv_2605_01494.ttCompress_end_to_end_guarantee`,
  `Papers.arxiv_2605_01494.ttCompress_randomized_sweep_guarantee`,
  `Papers.arxiv_2605_01494.ttCompress_witness_fin_two_three`: residual budgets, end-to-end
  positivity, complete positivity, Kraus exactness on the screened factor, and Frobenius error
  $\le \tau$ for `TT-Compress` (covering adaptive, small-tolerance `quadCoreTol`, and universal
  `quadCoreTolExact` rounding thresholds), instantiated on a concrete $2 \times 3$ unit-trace
  density matrix with nontrivial norm screening ($R_0 = 2 < 3$) and SVD truncation ($r = 1 < 2$).

## Source correspondence

Corresponds to `arXiv:2605.01494v1`:
* `main.tex` Section 5.1–5.2 (`\label{sec:accelerating-rounding}`, Eqs. (5.1)–(5.2)):
  column-norm screening and residual budget $\tau_0 = \tau -
  \sum_{j > R_0} \|x_j\|_F^2 = \tau_{\mathrm{SVD}} + \tau_{\mathrm{TT}}$.
* `main.tex` Section 5.3–5.4 (`\label{sec:linear-combos-randomized}`, Eq. (5.3), and Algorithm 5.1
  `\label{alg:density-matrix-truncation}`): shared sketching tensor train $\omega$, right-to-left
  partial contractions `Partial-Contraction-RL`, per-core sweep tolerance, and `TT-Compress`.
* `supplement.tex` Appendix A (`\label{SM-sec:linear-combos-via-TT-SVD}`, Eqs. (A.1)–(A.10), and
  Algorithm A.1 `\label{SM-alg:iterative-TT-SVD}`): sequential $R_0 - 1$ perturbed TT sums, constant
  and adaptive step/column tolerances, and `Linear-Combinations-via-TT-SVD`.

## Formalization Notes

One discrepancy in `arXiv:2605.01494v1` (`main.tex` Section 5.3 Eq. (5.3) at line 683 and
Algorithm 5.1 procedure line 19 at `main.tex` line 737; `supplement.tex` Appendix A Eqs. (A.6),
(A.7), and (A.10) at lines 34–58 vs. Algorithm A.1 procedure line 5 at `supplement.tex` line 82) is
documented with standing-assumption unit-trace density-matrix counterexamples and sharp theorems:
* Enforcing $\|e_i\|_2^2 + 2 \sigma_i \|e_i\|_2 \le \beta_i$ for $\sigma_i, \beta_i, \|e_i\|_2
  \ge 0$ is equivalent to $\|e_i\|_2 \le -\sigma_i + \sqrt{\sigma_i^2 + \beta_i}$ (`quadTolExact`,
  matching Algorithm A.1 procedure line 5), with linear $\beta_i$ rather than $\beta_i^2$ inside the
  radical. Writing $(\tau_{\mathrm{TT}}/r)^2$ inside the square root (`quadTolPaperSq` in Eq. (5.3),
  Algorithm 5.1 procedure line 19, and Eqs. (A.6)–(A.7)) yields a conservative sufficient bound when
  $0 \le \tau_{\mathrm{TT}}/r \le 1$ (`quad_le_div_of_le_quadTolPaperSq`) that is strictly stronger
  than necessary (`quadTolPaperSq_small_tol_not_iff`), whereas for $\tau_{\mathrm{TT}}/r > 1$ it
  exceeds `quadTolExact` and can violate the stated density-matrix error bound on a unit-trace pure
  state (`quadTolPaperSq_large_tol_counterexample_fin_two`).
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
open TensorTrain (TTDecomposition)

namespace Papers.arxiv_2605_01494

/-! ### 1. Column-Norm Screening and Residual Error-Budget Partitioning -/

section ScreenedSlice
/-- Screened factor matrix $X_{R_0} = X(:, :R_0)$ retaining the first $R_0 \le R$ columns of $X$. -/
def screenedCols {ι : Type*} {R R₀ : ℕ} (X : Matrix ι (Fin R) ℂ) (hR₀ : R₀ ≤ R) :
    Matrix ι (Fin R₀) ℂ :=
  X.submatrix id (Fin.castLE hR₀)
/-- Definitional expansion of `screenedCols`. -/
theorem screenedCols_def {ι : Type*} {R R₀ : ℕ} (X : Matrix ι (Fin R) ℂ) (hR₀ : R₀ ≤ R) :
    screenedCols X hR₀ = X.submatrix id (Fin.castLE hR₀) := rfl
/-- Entrywise evaluation of `screenedCols`. -/
@[simp, grind =] theorem screenedCols_apply {ι : Type*} {R R₀ : ℕ} (X : Matrix ι (Fin R) ℂ)
    (hR₀ : R₀ ≤ R) (i : ι) (j : Fin R₀) :
    screenedCols X hR₀ i j = X i (Fin.castLE hR₀ j) := rfl
/-- Exact outer-product tail identity $X X^\dagger - X_{R_0} X_{R_0}^\dagger =
\sum_{j \ge R_0} x_j x_j^\dagger$ for column-norm screening. -/
theorem mul_conjTranspose_sub_screenedCols {ι : Type*} {R R₀ : ℕ} (X : Matrix ι (Fin R) ℂ)
    (hR₀ : R₀ ≤ R) :
    X * Xᴴ - screenedCols X hR₀ * (screenedCols X hR₀)ᴴ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ R₀ ≤ j.1),
        Matrix.vecMulVec (fun i ↦ X i j) (star fun i ↦ X i j) := by
  rw [mul_conjTranspose_eq_sum_vecMulVec X, mul_conjTranspose_eq_sum_vecMulVec (screenedCols X hR₀)]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin R ↦ R₀ ≤ j.1)
    (f := fun j : Fin R ↦ Matrix.vecMulVec (fun i ↦ X i j) (star fun i ↦ X i j))).symm
  have hlead :
      (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ ¬ R₀ ≤ j.1),
        Matrix.vecMulVec (fun i ↦ X i j) (star fun i ↦ X i j)) =
      ∑ k : Fin R₀,
        Matrix.vecMulVec (fun i ↦ screenedCols X hR₀ i k)
          (star fun i ↦ screenedCols X hR₀ i k) := by
    have hset : Finset.univ.filter (fun j : Fin R ↦ ¬ R₀ ≤ j.1) =
        Finset.univ.image (Fin.castLE hR₀) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [hset, Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hR₀ hab]; rfl
  rw [hsplit, hlead, add_sub_cancel_right]
end ScreenedSlice

section NormScreeningBounds
variable {ι : Type*} [Fintype ι]
/-- Column-norm screening Frobenius bound: discarding columns $j \ge R_0$ perturbs $\rho =
X X^\dagger$ by at most $\sum_{j \ge R_0} \|x_j\|_2^2$. -/
theorem frobenius_norm_sub_screenedCols_le {R R₀ : ℕ} (X : Matrix ι (Fin R) ℂ) (hR₀ : R₀ ≤ R) :
    ‖X * Xᴴ - screenedCols X hR₀ * (screenedCols X hR₀)ᴴ‖ ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ R₀ ≤ j.1), colNorm2 X j ^ 2 := by
  rw [mul_conjTranspose_sub_screenedCols X hR₀]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [frobenius_norm_vecMulVec_self, colNorm2_def]
/-- Optimality of discarding the trailing $R - R_0$ columns when columns are ordered in
nonincreasing norm (`Antitone (colNorm2 X)`): the trailing squared-norm sum minimizes
$\sum_{j \in S} \|x_j\|_2^2$ over all subsets $S \subseteq \mathrm{Fin}\,R$ of size $R - R_0$. -/
theorem sum_trailing_colNorm2_sq_le_of_antitone {R R₀ : ℕ} (X : Matrix ι (Fin R) ℂ)
    (hR₀ : R₀ ≤ R) (hanti : Antitone (colNorm2 X))
    {S : Finset (Fin R)} (hS : S.card = R - R₀) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ R₀ ≤ j.1), colNorm2 X j ^ 2) ≤
      ∑ j ∈ S, colNorm2 X j ^ 2 := by
  let T : Finset (Fin R) := Finset.univ.filter (fun j : Fin R ↦ R₀ ≤ j.1)
  let w : Fin R → ℝ := fun j ↦ colNorm2 X j ^ 2
  have hw_anti : Antitone w := fun a b hab ↦ pow_le_pow_left₀ (colNorm2_nonneg X b) (hanti hab) 2
  have hT_card : T.card = R - R₀ := by
    have himg : T = Finset.univ.image
        (fun k : Fin (R - R₀) ↦ (⟨R₀ + k.1, by omega⟩ : Fin R)) := by
      ext j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hj ↦ ⟨⟨j.1 - R₀, by omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
      rintro ⟨k, rfl⟩; dsimp; omega
    rw [himg, Finset.card_image_of_injective _ fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; dsimp at this; omega), Finset.card_fin]
  rcases eq_or_lt_of_le hR₀ with rfl | hlt
  · have hT0 : T = ∅ := Finset.card_eq_zero.mp (by simpa using hT_card)
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    simp [T, hT0, hS0]
  · let pivot : Fin R := ⟨R₀, hlt⟩
    have hT_union : (T \ S) ∪ (T ∩ S) = T := Finset.sdiff_union_inter T S
    have hS_union : (S \ T) ∪ (S ∩ T) = S := Finset.sdiff_union_inter S T
    have hdiff_card : (T \ S).card = (S \ T).card := by
      have h1 : (T \ S).card + (T ∩ S).card = T.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter T S), hT_union]
      have h2 : (S \ T).card + (S ∩ T).card = S.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter S T), hS_union]
      rw [Finset.inter_comm] at h2; omega
    have hTS_le : ∑ j ∈ T \ S, w j ≤ ((T \ S).card : ℝ) * w pivot := by
      calc ∑ j ∈ T \ S, w j ≤ ∑ _j ∈ T \ S, w pivot :=
            Finset.sum_le_sum fun j hj ↦
              hw_anti (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
        _ = ((T \ S).card : ℝ) * w pivot := by rw [Finset.sum_const, nsmul_eq_mul]
    have hST_ge : ((S \ T).card : ℝ) * w pivot ≤ ∑ j ∈ S \ T, w j := by
      calc ((S \ T).card : ℝ) * w pivot = ∑ _j ∈ S \ T, w pivot := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S \ T, w j := Finset.sum_le_sum fun j hj ↦ hw_anti <| by
            have hnot : ¬ R₀ ≤ j.1 := by simpa [T] using (Finset.mem_sdiff.mp hj).2
            exact le_of_lt (Nat.lt_of_not_ge hnot)
    have hdiff_le : ∑ j ∈ T \ S, w j ≤ ∑ j ∈ S \ T, w j := by
      calc ∑ j ∈ T \ S, w j ≤ ((T \ S).card : ℝ) * w pivot := hTS_le
        _ = ((S \ T).card : ℝ) * w pivot := by rw [hdiff_card]
        _ ≤ ∑ j ∈ S \ T, w j := hST_ge
    have hT_decomp : ∑ j ∈ T, w j = (∑ j ∈ T \ S, w j) + ∑ j ∈ T ∩ S, w j := by
      conv_lhs => rw [← hT_union]
      exact Finset.sum_union (Finset.disjoint_sdiff_inter T S)
    have hS_decomp : ∑ j ∈ S, w j = (∑ j ∈ S \ T, w j) + ∑ j ∈ T ∩ S, w j := by
      conv_lhs => rw [← hS_union]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.inter_comm]
    change ∑ j ∈ T, w j ≤ ∑ j ∈ S, w j; linarith
/-- Minimal column-norm screening rank $r_{\mathrm{screen}} \le R$ satisfying
$\sum_{j \ge r_{\mathrm{screen}}} \|x_j\|_2^2 \le \tau_{\mathrm{screen}}$. -/
def normScreenRank {R : ℕ} (X : Matrix ι (Fin R) ℂ) (τ_screen : ℝ) : ℕ :=
  sInf {k : ℕ | k ≤ R ∧
    (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ k ≤ j.1), colNorm2 X j ^ 2) ≤ τ_screen}
/-- Definitional expansion of `normScreenRank`. -/
theorem normScreenRank_def {R : ℕ} (X : Matrix ι (Fin R) ℂ) (τ_screen : ℝ) :
    normScreenRank X τ_screen =
      sInf {k : ℕ | k ≤ R ∧
        (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ k ≤ j.1), colNorm2 X j ^ 2) ≤ τ_screen} := rfl
/-- For $\tau_{\mathrm{screen}} \ge 0$, `normScreenRank X τ_screen` is at most $R$ and satisfies
the screening error budget. -/
theorem normScreenRank_le_and_tail_le {R : ℕ} (X : Matrix ι (Fin R) ℂ) {τ_screen : ℝ}
    (hτ : 0 ≤ τ_screen) :
    normScreenRank X τ_screen ≤ R ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ normScreenRank X τ_screen ≤ j.1),
        colNorm2 X j ^ 2) ≤ τ_screen := by
  let S : Set ℕ := {k : ℕ | k ≤ R ∧
    (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ k ≤ j.1), colNorm2 X j ^ 2) ≤ τ_screen}
  have hR : R ∈ S := by
    refine ⟨le_rfl, ?_⟩
    have hempty : Finset.univ.filter (fun j : Fin R ↦ R ≤ j.1) = ∅ := by
      ext j; simp [Nat.not_le_of_gt j.2]
    rw [hempty, Finset.sum_empty]; exact hτ
  exact Nat.sInf_mem ⟨R, hR⟩
/-- Minimality of `normScreenRank`: any index $k \le R$ whose trailing squared column-norm sum is
at most $\tau_{\mathrm{screen}}$ satisfies `normScreenRank X τ_screen ≤ k`. -/
theorem normScreenRank_le_of_tail_le {R : ℕ} (X : Matrix ι (Fin R) ℂ) {τ_screen : ℝ} {k : ℕ}
    (hk : k ≤ R)
    (htail : (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ k ≤ j.1), colNorm2 X j ^ 2) ≤ τ_screen) :
    normScreenRank X τ_screen ≤ k :=
  Nat.sInf_le ⟨hk, htail⟩
/-- Every column retained by `normScreenRank` under nonincreasing column norms and
$\tau_{\mathrm{screen}} \ge 0$ has strictly positive Euclidean norm. -/
theorem colNorm2_pos_of_lt_normScreenRank {R : ℕ} {X : Matrix ι (Fin R) ℂ}
    (hanti : Antitone (colNorm2 X)) {τ_screen : ℝ} (hτ : 0 ≤ τ_screen)
    (j : Fin (normScreenRank X τ_screen)) :
    0 < colNorm2 X ⟨j.1, Nat.lt_of_lt_of_le j.2 (normScreenRank_le_and_tail_le X hτ).1⟩ := by
  have hle : normScreenRank X τ_screen ≤ R := (normScreenRank_le_and_tail_le X hτ).1
  let idx : Fin R := ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩
  rcases eq_or_lt_of_le (colNorm2_nonneg X idx) with hzero | hpos
  · exfalso
    have htail0 : (∑ l ∈ Finset.univ.filter (fun l : Fin R ↦ j.1 ≤ l.1), colNorm2 X l ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have h0 : colNorm2 X l = 0 :=
        le_antisymm (hzero ▸ hanti (Finset.mem_filter.mp hl).2) (colNorm2_nonneg X l)
      simp [h0]
    exact Nat.not_lt_of_ge (normScreenRank_le_of_tail_le X (le_of_lt idx.2) (htail0.symm ▸ hτ)) j.2
  · exact hpos

/-- Residual error budget $\tau_0 = \tau - \sum_{j \ge R_0} \|x_j\|_2^2$ remaining after column-norm
screening to $R_0 = \mathrm{normScreenRank}(X, \tau_{\mathrm{screen}})$ columns. -/
def screenResidualBudget {R : ℕ} (X : Matrix ι (Fin R) ℂ) (τ τ_screen : ℝ) : ℝ :=
  τ - ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ normScreenRank X τ_screen ≤ j.1), colNorm2 X j ^ 2

/-- Definitional expansion of `screenResidualBudget`. -/
theorem screenResidualBudget_def {R : ℕ} (X : Matrix ι (Fin R) ℂ) (τ τ_screen : ℝ) :
    screenResidualBudget X τ τ_screen =
      τ - ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ normScreenRank X τ_screen ≤ j.1),
        colNorm2 X j ^ 2 := rfl

/-- Nonnegativity of `screenResidualBudget` whenever `0 ≤ τ_screen ≤ τ`. -/
theorem screenResidualBudget_nonneg {R : ℕ} (X : Matrix ι (Fin R) ℂ) {τ τ_screen : ℝ}
    (h0 : 0 ≤ τ_screen) (hle : τ_screen ≤ τ) :
    0 ≤ screenResidualBudget X τ τ_screen :=
  sub_nonneg.mpr ((normScreenRank_le_and_tail_le X h0).2.trans hle)

/-- Residual error-budget partitioning theorem: if after discarding columns $j \ge R_0$ the
remaining budget $\tau_0 = \tau - \sum_{j \ge R_0} \|x_j\|_2^2$ is split as $\tau_0 \ge
\tau_{\mathrm{SVD}} + \tau_{\mathrm{TT}}$, with SVD truncation error bounded by
$\tau_{\mathrm{SVD}}$ and tensor-train arithmetic error bounded by $\tau_{\mathrm{TT}}$, then the
total density-matrix error satisfies $\|X X^\dagger - \tilde{X}\tilde{X}^\dagger\|_F \le \tau$. -/
theorem frobenius_norm_total_budget_of_screening {R R₀ r r' : ℕ}
    (X : Matrix ι (Fin R) ℂ) (hR₀ : R₀ ≤ R)
    (X_ex : Matrix ι (Fin r) ℂ) (X_tilde : Matrix ι (Fin r') ℂ) {τ τ_svd τ_tt : ℝ}
    (hrem : τ_svd + τ_tt ≤
      τ - ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ R₀ ≤ j.1), colNorm2 X j ^ 2)
    (hsvd : ‖screenedCols X hR₀ * (screenedCols X hR₀)ᴴ - X_ex * X_exᴴ‖ ≤ τ_svd)
    (htt : ‖X_tilde * X_tildeᴴ - X_ex * X_exᴴ‖ ≤ τ_tt) :
    ‖X * Xᴴ - X_tilde * X_tildeᴴ‖ ≤ τ := by
  let X₀ := screenedCols X hR₀
  have hsplit : X * Xᴴ - X_tilde * X_tildeᴴ =
      (X * Xᴴ - X₀ * X₀ᴴ) + (X₀ * X₀ᴴ - X_ex * X_exᴴ) -
        (X_tilde * X_tildeᴴ - X_ex * X_exᴴ) := by abel
  have hscr := frobenius_norm_sub_screenedCols_le X hR₀
  calc ‖X * Xᴴ - X_tilde * X_tildeᴴ‖
      = ‖(X * Xᴴ - X₀ * X₀ᴴ) + (X₀ * X₀ᴴ - X_ex * X_exᴴ) -
          (X_tilde * X_tildeᴴ - X_ex * X_exᴴ)‖ := by rw [hsplit]
    _ ≤ ‖(X * Xᴴ - X₀ * X₀ᴴ) + (X₀ * X₀ᴴ - X_ex * X_exᴴ)‖ +
          ‖X_tilde * X_tildeᴴ - X_ex * X_exᴴ‖ := norm_sub_le _ _
    _ ≤ ‖X * Xᴴ - X₀ * X₀ᴴ‖ + ‖X₀ * X₀ᴴ - X_ex * X_exᴴ‖ +
          ‖X_tilde * X_tildeᴴ - X_ex * X_exᴴ‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ R₀ ≤ j.1), colNorm2 X j ^ 2) +
          τ_svd + τ_tt := by linarith
    _ ≤ τ := by linarith
end NormScreeningBounds

/-! ### 2. Shared-Sketching Contraction Linearity for Randomized Rounding -/

namespace TTFactorMatrix
/-- Leading-$R_0$ screened `TTFactorMatrix` retaining the first $R_0 \le R$ tensor-train columns
without modifying their cores. -/
def screenCols {d : ℕ} {n : Fin d → ℕ} {R R₀ : ℕ} {b : Fin R → Fin (d + 1) → ℕ}
    (F : TTFactorMatrix d n R b) (hR₀ : R₀ ≤ R) :
    TTFactorMatrix d n R₀ (fun j ↦ b (Fin.castLE hR₀ j)) where
  cols j := F.cols (Fin.castLE hR₀ j)
/-- Definitional expansion of `TTFactorMatrix.screenCols`. -/
theorem screenCols_def {d : ℕ} {n : Fin d → ℕ} {R R₀ : ℕ} {b : Fin R → Fin (d + 1) → ℕ}
    (F : TTFactorMatrix d n R b) (hR₀ : R₀ ≤ R) :
    F.screenCols hR₀ = ⟨fun j ↦ F.cols (Fin.castLE hR₀ j)⟩ := rfl
/-- Evaluating `F.screenCols hR₀` produces `screenedCols F.toFactorMatrix hR₀`. -/
@[simp, grind =] theorem toFactorMatrix_screenCols {d : ℕ} {n : Fin d → ℕ} {R R₀ : ℕ}
    {b : Fin R → Fin (d + 1) → ℕ} [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
    (F : TTFactorMatrix d n R b) (hR₀ : R₀ ≤ R) :
    (F.screenCols hR₀).toFactorMatrix = screenedCols F.toFactorMatrix hR₀ := by
  ext i j; simp [screenCols_def]
/-- Flattened tall-skinny factor matrix in $\mathbb{C}^{N \times r}$ ($N = \prod_k n_k$) obtained
from `F.toFactorMatrix` via `multiIndexEquivFin n`. -/
def toFinFactorMatrix {d : ℕ} {n : Fin d → ℕ} {r : ℕ} {b : Fin r → Fin (d + 1) → ℕ}
    [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
    (F : TTFactorMatrix d n r b) : Matrix (Fin (∏ k : Fin d, n k)) (Fin r) ℂ :=
  F.toFactorMatrix.submatrix (multiIndexEquivFin n).symm id
/-- Definitional expansion of `TTFactorMatrix.toFinFactorMatrix`. -/
theorem toFinFactorMatrix_def {d : ℕ} {n : Fin d → ℕ} {r : ℕ} {b : Fin r → Fin (d + 1) → ℕ}
    [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))] (F : TTFactorMatrix d n r b) :
    F.toFinFactorMatrix = F.toFactorMatrix.submatrix (multiIndexEquivFin n).symm id := rfl
/-- Entrywise evaluation of `TTFactorMatrix.toFinFactorMatrix`. -/
@[simp, grind =] theorem toFinFactorMatrix_apply {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    {b : Fin r → Fin (d + 1) → ℕ} [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
    (F : TTFactorMatrix d n r b) (m : Fin (∏ k : Fin d, n k)) (j : Fin r) :
    F.toFinFactorMatrix m j = (F.cols j).eval ((multiIndexEquivFin n).symm m) := by
  rw [toFinFactorMatrix_def, Matrix.submatrix_apply, toFactorMatrix_apply, id_eq]
end TTFactorMatrix

section SharedSketching
variable {d : ℕ} {n : Fin d → ℕ} {R₀ : ℕ} {b : Fin R₀ → Fin (d + 1) → ℕ} {bω : Fin (d + 1) → ℕ}
/-- Right-to-left partial contraction matrix $P_{j,k}$ across sites $k, \dots, d - 1$ between the
$j$-th tensor-train column of `F` and a shared sketching tensor train $\omega$. -/
def sketchPartialRL (F : TTFactorMatrix d n R₀ b) (ω : TTDecomposition d n bω ℂ)
    (j : Fin R₀) (k : ℕ) (hk : k ≤ d) :
    Matrix (Fin (b j ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (bω ⟨k, Nat.lt_succ_of_le hk⟩)) ℂ :=
  ttInnerSuffix (F.cols j) ω k hk
/-- Definitional expansion of `sketchPartialRL`. -/
theorem sketchPartialRL_def (F : TTFactorMatrix d n R₀ b) (ω : TTDecomposition d n bω ℂ)
    (j : Fin R₀) (k : ℕ) (hk : k ≤ d) :
    sketchPartialRL F ω j k hk = ttInnerSuffix (F.cols j) ω k hk := rfl
/-- Right boundary base value $k = d$ of `sketchPartialRL`. -/
@[simp, grind =] theorem sketchPartialRL_last (F : TTFactorMatrix d n R₀ b)
    (ω : TTDecomposition d n bω ℂ) (j : Fin R₀) :
    sketchPartialRL F ω j d le_rfl =
      Matrix.of fun α β ↦ if α.1 = 0 ∧ β.1 = 0 then 1 else 0 :=
  ttInnerSuffix_last (F.cols j) ω
/-- Right-to-left recurrence expressing `sketchPartialRL F ω j k` in terms of
`sketchPartialRL F ω j (k + 1)` for $k < d$. -/
theorem sketchPartialRL_eq_sum (F : TTFactorMatrix d n R₀ b) (ω : TTDecomposition d n bω ℂ)
    (j : Fin R₀) (k : ℕ) (hk : k < d) :
    sketchPartialRL F ω j k hk.le =
      ∑ s : Fin (n ⟨k, hk⟩),
        (F.cols j).slice ⟨k, hk⟩ s * sketchPartialRL F ω j (k + 1) hk * (ω.slice ⟨k, hk⟩ s)ᴴ :=
  ttInnerSuffix_eq_sum (F.cols j) ω k hk
/-- Full sketched overlap $\langle \omega, x_j \rangle = \sum_x \overline{\omega(x)}\, x_j(x)$
between column $j$ of `F` and the shared sketching tensor train $\omega$. -/
def sketchOverlap [∀ j, NeZero (b j (Fin.last d))] [NeZero (bω (Fin.last d))]
    (F : TTFactorMatrix d n R₀ b) (ω : TTDecomposition d n bω ℂ) (j : Fin R₀) : ℂ :=
  ttInnerSeq (F.cols j) ω
/-- Definitional expansion of `sketchOverlap`. -/
theorem sketchOverlap_def [∀ j, NeZero (b j (Fin.last d))] [NeZero (bω (Fin.last d))]
    (F : TTFactorMatrix d n R₀ b) (ω : TTDecomposition d n bω ℂ) (j : Fin R₀) :
    sketchOverlap F ω j = ttInnerSeq (F.cols j) ω := rfl
/-- Under unit boundary bond dimensions, the full sketched overlap `sketchOverlap F ω j` equals the
$(0, 0)$ entry of the complete right-to-left sweep matrix `sketchPartialRL F ω j 0`. -/
theorem sketchOverlap_eq_sketchPartialRL_zero
    [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
    [NeZero (bω 0)] [NeZero (bω (Fin.last d))]
    (F : TTFactorMatrix d n R₀ b) (ω : TTDecomposition d n bω ℂ)
    (hb0 : ∀ j, b j 0 = 1) (hbd : ∀ j, b j (Fin.last d) = 1)
    (hω0 : bω 0 = 1) (hωd : bω (Fin.last d) = 1) (j : Fin R₀) :
    sketchOverlap F ω j =
      sketchPartialRL F ω j 0 (Nat.zero_le d) ⟨0, NeZero.pos (b j 0)⟩ ⟨0, NeZero.pos (bω 0)⟩ := by
  rw [sketchOverlap_def,
    ttInnerSeq_eq_trace_prefix_mul_suffix (F.cols j) ω (hbd j) hωd 0 (Nat.zero_le d)]
  have hb0' : b j ⟨0, Nat.zero_lt_succ d⟩ = 1 := hb0 j
  have hω0' : bω ⟨0, Nat.zero_lt_succ d⟩ = 1 := hω0
  let x0 : Fin (b j ⟨0, Nat.zero_lt_succ d⟩) := ⟨0, NeZero.pos (b j 0)⟩
  let y0 : Fin (bω ⟨0, Nat.zero_lt_succ d⟩) := ⟨0, NeZero.pos (bω 0)⟩
  rw [Matrix.trace, Finset.sum_eq_single y0
      (fun α _ hne ↦ False.elim (hne (Fin.ext (by have := α.2; omega))))
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single x0
      (fun β _ hne ↦ False.elim (hne (Fin.ext (by have := β.2; omega))))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  have hpref : ttInnerPrefix (F.cols j) ω 0 (Nat.zero_le d) y0 x0 = 1 := by
    rw [ttInnerPrefix_zero, Matrix.of_apply]; simp [y0, x0]
  rw [hpref, one_mul, sketchPartialRL_def]
/-- Shared-sketching multi-column linearity on `MultiIndex n`: precomputing the $R_0$ overlaps
`sketchOverlap F ω j` against a single shared sketching tensor train $\omega$ determines the exact
sketched overlaps of all $r$ target linear-combination columns $(F V_r)_{:, i}$ simultaneously. -/
theorem sum_sketchOverlap_eq_inner_mul_leadingCols {r : ℕ}
    [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
    [NeZero (bω 0)] [NeZero (bω (Fin.last d))]
    (F : TTFactorMatrix d n R₀ b) (ω : TTDecomposition d n bω ℂ)
    (hb0 : ∀ j, b j 0 = 1) (hω0 : bω 0 = 1)
    (V : Matrix (Fin R₀) (Fin R₀) ℂ) (hr : r ≤ R₀) (i : Fin r) :
    ∑ j : Fin R₀, V j (Fin.castLE hr i) * sketchOverlap F ω j =
      ∑ x : MultiIndex n, star (ω.eval x) * (F.toFactorMatrix * leadingCols V hr) x i := by
  calc ∑ j : Fin R₀, V j (Fin.castLE hr i) * sketchOverlap F ω j
      = ∑ j : Fin R₀, V j (Fin.castLE hr i) *
          ∑ x : MultiIndex n, star (ω.eval x) * (F.cols j).eval x :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [sketchOverlap_def, ttInnerSeq_eq_sum_conj_mul (F.cols j) ω (hb0 j) hω0]
    _ = ∑ j : Fin R₀, ∑ x : MultiIndex n,
          star (ω.eval x) * ((F.cols j).eval x * V j (Fin.castLE hr i)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ x : MultiIndex n, star (ω.eval x) * (F.toFactorMatrix * leadingCols V hr) x i := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum, Matrix.mul_apply]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by simp
/-- Shared-sketching contraction linearity for `exactSVDFactor`: for any coefficient matrix
$V \in \mathbb{C}^{R_0 \times R_0}$, truncation rank $r \le R_0$, and column $i < r$, weighting the
$R_0$ precomputed shared-$\omega$ overlaps `sketchOverlap F ω j` by $V(j, i)$ recovers the exact
inner product of $\omega$ against the $i$-th column of `exactSVDFactor F.toFinFactorMatrix V hr`. -/
theorem sum_sketchOverlap_eq_inner_exactSVDFactor {r : ℕ}
    [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
    [NeZero (bω 0)] [NeZero (bω (Fin.last d))]
    (F : TTFactorMatrix d n R₀ b) (ω : TTDecomposition d n bω ℂ)
    (hb0 : ∀ j, b j 0 = 1) (hω0 : bω 0 = 1)
    (V : Matrix (Fin R₀) (Fin R₀) ℂ) (hr : r ≤ R₀) (i : Fin r) :
    ∑ j : Fin R₀, V j (Fin.castLE hr i) * sketchOverlap F ω j =
      ∑ x : MultiIndex n,
        star (ω.eval x) * exactSVDFactor F.toFinFactorMatrix V hr (multiIndexEquivFin n x) i := by
  rw [sum_sketchOverlap_eq_inner_mul_leadingCols F ω hb0 hω0 V hr i]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1; rw [exactSVDFactor_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TTFactorMatrix.toFinFactorMatrix_apply, Equiv.symm_apply_apply,
    TTFactorMatrix.toFactorMatrix_apply, leadingCols_apply]
end SharedSketching

/-! ### 3. Sequential Perturbed Partial Sums, Quadratic Roots, and Adaptive TT-SVD Budgets -/

section AdaptiveTTSVD
/-- Sequential perturbed partial sums $x^{(0)} = t_0$, $x^{(s+1)} = x^{(s)} + t_{s+1} +
e_{\mathrm{step}}(s)$ modeling $m$ binary tensor-train additions with rounding perturbations. -/
def perturbedPartialSum {E : Type*} [AddCommGroup E] :
    {m : ℕ} → (Fin (m + 1) → E) → (Fin m → E) → E
  | 0, t, _ => t 0
  | m + 1, t, e_step =>
      perturbedPartialSum (fun j : Fin (m + 1) ↦ t j.castSucc)
        (fun s : Fin m ↦ e_step s.castSucc) +
        t (Fin.last (m + 1)) + e_step (Fin.last m)
/-- Base equation $m = 0$ of `perturbedPartialSum`. -/
@[simp, grind =] theorem perturbedPartialSum_zero {E : Type*} [AddCommGroup E] (t : Fin 1 → E)
    (e_step : Fin 0 → E) : perturbedPartialSum t e_step = t 0 := rfl
/-- Step equation $m + 1$ of `perturbedPartialSum`. -/
@[simp, grind =] theorem perturbedPartialSum_succ {E : Type*} [AddCommGroup E] {m : ℕ}
    (t : Fin (m + 2) → E) (e_step : Fin (m + 1) → E) :
    perturbedPartialSum t e_step =
      perturbedPartialSum (fun j : Fin (m + 1) ↦ t j.castSucc)
        (fun s : Fin m ↦ e_step s.castSucc) +
        t (Fin.last (m + 1)) + e_step (Fin.last m) := rfl
/-- Total perturbation identity $x^{(m)} - \sum_{j=0}^m t_j = \sum_{s=0}^{m-1} e_{\mathrm{step}}(s)$
for $m$ sequential inexact additions. -/
theorem perturbedPartialSum_sub_sum {E : Type*} [AddCommGroup E] {m : ℕ}
    (t : Fin (m + 1) → E) (e_step : Fin m → E) :
    perturbedPartialSum t e_step - ∑ j : Fin (m + 1), t j = ∑ s : Fin m, e_step s := by
  induction m with
  | zero => rw [perturbedPartialSum_zero, Fin.sum_univ_one, Fin.sum_univ_zero, sub_self]
  | succ m ih =>
    have hsub := ih (fun j ↦ t j.castSucc) (fun s ↦ e_step s.castSucc)
    rw [perturbedPartialSum_succ, Fin.sum_univ_castSucc (f := t),
      Fin.sum_univ_castSucc (f := e_step), ← hsub]; abel
/-- Norm error bound $\|x^{(m)} - \sum_{j=0}^m t_j\| \le \sum_{s=0}^{m-1} \|e_{\mathrm{step}}(s)\|$
for sequential perturbed partial sums in any seminormed additive commutative group. -/
theorem norm_perturbedPartialSum_sub_sum_le {E : Type*} [SeminormedAddCommGroup E] {m : ℕ}
    (t : Fin (m + 1) → E) (e_step : Fin m → E) :
    ‖perturbedPartialSum t e_step - ∑ j : Fin (m + 1), t j‖ ≤ ∑ s : Fin m, ‖e_step s‖ := by
  rw [perturbedPartialSum_sub_sum]; exact norm_sum_le Finset.univ e_step
private lemma vecNorm2_sum_le {ι α : Type*} [Fintype ι] (s : Finset α) (f : α → ι → ℂ) :
    vecNorm2 (∑ a ∈ s, f a) ≤ ∑ a ∈ s, vecNorm2 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (vecNorm2_add_le (f a) (∑ b ∈ t, f b)).trans (by gcongr)
/-- Euclidean $\ell^2$-norm error bound for `perturbedPartialSum` on complex coordinate vectors. -/
theorem vecNorm2_perturbedPartialSum_sub_sum_le {ι : Type*} [Fintype ι] {m : ℕ}
    (t : Fin (m + 1) → ι → ℂ) (e_step : Fin m → ι → ℂ) :
    vecNorm2 (perturbedPartialSum t e_step - ∑ j : Fin (m + 1), t j) ≤
      ∑ s : Fin m, vecNorm2 (e_step s) := by
  rw [perturbedPartialSum_sub_sum]; exact vecNorm2_sum_le Finset.univ e_step
/-- Exact nonnegative root $\tau_{\mathrm{quad}}(\sigma, \beta) = -\sigma + \sqrt{\sigma^2 + \beta}$
solving $\delta^2 + 2 \sigma \delta \le \beta$ for $\delta, \sigma, \beta \ge 0$. -/
def quadTolExact (σ β : ℝ) : ℝ := -σ + Real.sqrt (σ ^ 2 + β)
/-- Definitional expansion of `quadTolExact`. -/
theorem quadTolExact_def (σ β : ℝ) : quadTolExact σ β = -σ + Real.sqrt (σ ^ 2 + β) := rfl
/-- Nonnegativity of `quadTolExact σ β` for $\sigma \ge 0$ and $\beta \ge 0$. -/
theorem quadTolExact_nonneg {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) : 0 ≤ quadTolExact σ β := by
  rw [quadTolExact_def]
  linarith [(Real.le_sqrt hσ (by positivity)).mpr (show σ ^ 2 ≤ σ ^ 2 + β by linarith)]
/-- Sharp quadratic tolerance equivalence: for $\sigma \ge 0$, $\beta \ge 0$, and $\delta \ge 0$,
$\delta^2 + 2 \sigma \delta \le \beta$ holds if and only if $\delta \le -\sigma +
\sqrt{\sigma^2 + \beta}$. -/
theorem quad_le_iff_le_quadTolExact {σ β δ : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    δ ^ 2 + 2 * σ * δ ≤ β ↔ δ ≤ quadTolExact σ β := by
  rw [quadTolExact_def]
  have hrad : 0 ≤ σ ^ 2 + β := by positivity
  have hsum : 0 ≤ δ + σ := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linarith [(Real.le_sqrt hsum hrad).mpr (show (δ + σ) ^ 2 ≤ σ ^ 2 + β by nlinarith)]
  · have hsq : (δ + σ) ^ 2 ≤ σ ^ 2 + β := (Real.le_sqrt hsum hrad).mp (by linarith)
    nlinarith
/-- Squared-budget quadratic threshold $-\sigma + \sqrt{\sigma^2 + (\tau_{\mathrm{TT}}/r)^2}$. -/
def quadTolPaperSq (σ τ_tt : ℝ) (r : ℕ) : ℝ := -σ + Real.sqrt (σ ^ 2 + (τ_tt / (r : ℝ)) ^ 2)
/-- Definitional expansion of `quadTolPaperSq`. -/
theorem quadTolPaperSq_def (σ τ_tt : ℝ) (r : ℕ) :
    quadTolPaperSq σ τ_tt r = -σ + Real.sqrt (σ ^ 2 + (τ_tt / (r : ℝ)) ^ 2) := rfl
/-- Connection between `quadTolPaperSq` and `quadTolExact`: `quadTolPaperSq σ τ_tt r =
quadTolExact σ ((τ_tt / r) ^ 2)`. -/
theorem quadTolPaperSq_eq_quadTolExact_sq (σ τ_tt : ℝ) (r : ℕ) :
    quadTolPaperSq σ τ_tt r = quadTolExact σ ((τ_tt / (r : ℝ)) ^ 2) := rfl
/-- Nonnegativity of `quadTolPaperSq` whenever $\sigma \ge 0$. -/
theorem quadTolPaperSq_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (τ_tt : ℝ) (r : ℕ) :
    0 ≤ quadTolPaperSq σ τ_tt r := quadTolExact_nonneg hσ (sq_nonneg _)
/-- In the small-tolerance regime $0 \le \tau_{\mathrm{TT}}/r \le 1$, `quadTolPaperSq` is
bounded above by the exact root `quadTolExact σ (τ_tt / r)`. -/
theorem quadTolPaperSq_le_quadTolExact_of_div_le_one {σ τ_tt : ℝ} {r : ℕ}
    (hdiv0 : 0 ≤ τ_tt / (r : ℝ)) (hdiv1 : τ_tt / (r : ℝ) ≤ 1) :
    quadTolPaperSq σ τ_tt r ≤ quadTolExact σ (τ_tt / (r : ℝ)) := by
  rw [quadTolPaperSq_def, quadTolExact_def]
  have hsq : (τ_tt / (r : ℝ)) ^ 2 ≤ τ_tt / (r : ℝ) := by nlinarith
  linarith [Real.sqrt_le_sqrt (add_le_add_right hsq (σ ^ 2))]
/-- Small-tolerance sufficiency: when $\sigma \ge 0$, $0 \le \delta \le
\mathrm{quadTolPaperSq}(\sigma, \tau_{\mathrm{TT}}, r)$, and $0 \le \tau_{\mathrm{TT}}/r \le 1$,
the per-column quadratic budget $\delta^2 + 2 \sigma \delta \le \tau_{\mathrm{TT}}/r$ holds. -/
theorem quad_le_div_of_le_quadTolPaperSq {σ τ_tt δ : ℝ} {r : ℕ}
    (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hdiv0 : 0 ≤ τ_tt / (r : ℝ)) (hdiv1 : τ_tt / (r : ℝ) ≤ 1)
    (hle : δ ≤ quadTolPaperSq σ τ_tt r) : δ ^ 2 + 2 * σ * δ ≤ τ_tt / (r : ℝ) :=
  (quad_le_iff_le_quadTolExact hσ hdiv0 hδ).mpr
    (hle.trans (quadTolPaperSq_le_quadTolExact_of_div_le_one hdiv0 hdiv1))
/-- Per-core SVD sweep tolerance $\tau_{\mathrm{SVD}}^{(i)} = \frac{1}{\sqrt{d - 1}}
\bigl(-\sigma_i + \sqrt{\sigma_i^2 + (\tau_{\mathrm{TT}}/r)^2}\bigr)$ for an order-$d$ tensor
train ($d \ge 2$). -/
def quadCoreTol (d : ℕ) (σ τ_tt : ℝ) (r : ℕ) : ℝ :=
  quadTolPaperSq σ τ_tt r / Real.sqrt ((d : ℝ) - 1)
/-- Definitional expansion of `quadCoreTol`. -/
theorem quadCoreTol_def (d : ℕ) (σ τ_tt : ℝ) (r : ℕ) :
    quadCoreTol d σ τ_tt r = quadTolPaperSq σ τ_tt r / Real.sqrt ((d : ℝ) - 1) := rfl
private lemma frobenius_norm_tt_le_of_col_quad {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 0 < r) {τ_tt : ℝ} (X_ex E : Matrix ι (Fin r) ℂ)
    (hcol_quad : ∀ i : Fin r,
      colNorm2 E i ^ 2 + 2 * colNorm2 E i * colNorm2 X_ex i ≤ τ_tt / (r : ℝ)) :
    ‖(X_ex + E) * (X_ex + E)ᴴ - X_ex * X_exᴴ‖ ≤ τ_tt :=
  calc ‖(X_ex + E) * (X_ex + E)ᴴ - X_ex * X_exᴴ‖
      ≤ ∑ i : Fin r, (colNorm2 E i ^ 2 + 2 * colNorm2 E i * colNorm2 X_ex i) :=
        frobenius_norm_tt_perturbation_le X_ex E
    _ ≤ ∑ _i : Fin r, (τ_tt / (r : ℝ)) := Finset.sum_le_sum fun i _ ↦ hcol_quad i
    _ = τ_tt := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')]

/-- Per-core sweep sufficiency in the small-tolerance regime $0 \le \tau_{\mathrm{TT}}/r \le 1$:
for $d \ge 2$ and $r > 0$, if each column perturbation satisfies $\|e_i\|_2 \le \sqrt{d - 1}\,
\tau_{\mathrm{SVD}}^{(i)}$ with $\sigma_i = \|\tilde{x}_i^{\mathrm{exact}}\|_2$, then each column
outer-product error is at most $\tau_{\mathrm{TT}}/r$ and the multi-column density-matrix
perturbation $\|\tilde{X}\tilde{X}^\dagger -
\tilde{X}_{\mathrm{ex}}\tilde{X}_{\mathrm{ex}}^\dagger\|_F$ is at most $\tau_{\mathrm{TT}}$. -/
theorem frobenius_norm_tt_le_of_quadCoreTol {ι : Type*} [Fintype ι] {d r : ℕ}
    (hd : 2 ≤ d) (hr : 0 < r) {τ_tt : ℝ}
    (hdiv0 : 0 ≤ τ_tt / (r : ℝ)) (hdiv1 : τ_tt / (r : ℝ) ≤ 1) (X_ex E : Matrix ι (Fin r) ℂ)
    (herr : ∀ i : Fin r,
      colNorm2 E i ≤ Real.sqrt ((d : ℝ) - 1) * quadCoreTol d (colNorm2 X_ex i) τ_tt r) :
    (∀ i : Fin r,
      ‖Matrix.vecMulVec (fun m ↦ (X_ex + E) m i) (star fun m ↦ (X_ex + E) m i) -
          Matrix.vecMulVec (fun m ↦ X_ex m i) (star fun m ↦ X_ex m i)‖ ≤ τ_tt / (r : ℝ)) ∧
      ‖(X_ex + E) * (X_ex + E)ᴴ - X_ex * X_exᴴ‖ ≤ τ_tt := by
  have hd_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hsqrt_ne : Real.sqrt ((d : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hcol_quad : ∀ i : Fin r,
      colNorm2 E i ^ 2 + 2 * colNorm2 E i * colNorm2 X_ex i ≤ τ_tt / (r : ℝ) := fun i ↦ by
    have hle : colNorm2 E i ≤ quadTolPaperSq (colNorm2 X_ex i) τ_tt r := by
      have hi := herr i; rwa [quadCoreTol_def, mul_div_cancel₀ _ hsqrt_ne] at hi
    linarith [quad_le_div_of_le_quadTolPaperSq (colNorm2_nonneg X_ex i) (colNorm2_nonneg E i)
      hdiv0 hdiv1 hle]
  exact ⟨fun i ↦ (frobenius_norm_add_vecMulVec_sub_le (fun m ↦ X_ex m i) (fun m ↦ E m i)).trans
    (hcol_quad i), frobenius_norm_tt_le_of_col_quad hr X_ex E hcol_quad⟩
/-- Exact per-core SVD sweep tolerance
$\frac{1}{\sqrt{d - 1}}\bigl(-\sigma_i + \sqrt{\sigma_i^2 + \tau_{\mathrm{TT}}/r}\bigr)$
using the exact quadratic root `quadTolExact` without requiring $\tau_{\mathrm{TT}}/r \le 1$. -/
def quadCoreTolExact (d : ℕ) (σ τ_tt : ℝ) (r : ℕ) : ℝ :=
  quadTolExact σ (τ_tt / (r : ℝ)) / Real.sqrt ((d : ℝ) - 1)
/-- Definitional expansion of `quadCoreTolExact`. -/
theorem quadCoreTolExact_def (d : ℕ) (σ τ_tt : ℝ) (r : ℕ) :
    quadCoreTolExact d σ τ_tt r = quadTolExact σ (τ_tt / (r : ℝ)) / Real.sqrt ((d : ℝ) - 1) := rfl
/-- Exact per-core sweep guarantee for arbitrary $\tau_{\mathrm{TT}} \ge 0$, $d \ge 2$, $r > 0$. -/
theorem frobenius_norm_tt_le_of_quadCoreTolExact {ι : Type*} [Fintype ι] {d r : ℕ}
    (hd : 2 ≤ d) (hr : 0 < r) {τ_tt : ℝ} (hτ : 0 ≤ τ_tt) (X_ex E : Matrix ι (Fin r) ℂ)
    (herr : ∀ i : Fin r,
      colNorm2 E i ≤ Real.sqrt ((d : ℝ) - 1) * quadCoreTolExact d (colNorm2 X_ex i) τ_tt r) :
    (∀ i : Fin r,
      ‖Matrix.vecMulVec (fun m ↦ (X_ex + E) m i) (star fun m ↦ (X_ex + E) m i) -
          Matrix.vecMulVec (fun m ↦ X_ex m i) (star fun m ↦ X_ex m i)‖ ≤ τ_tt / (r : ℝ)) ∧
      ‖(X_ex + E) * (X_ex + E)ᴴ - X_ex * X_exᴴ‖ ≤ τ_tt := by
  have hd_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hsqrt_ne : Real.sqrt ((d : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hdiv0 : 0 ≤ τ_tt / (r : ℝ) := div_nonneg hτ (Nat.cast_nonneg r)
  have hcol_quad : ∀ i : Fin r,
      colNorm2 E i ^ 2 + 2 * colNorm2 E i * colNorm2 X_ex i ≤ τ_tt / (r : ℝ) := fun i ↦ by
    have hle : colNorm2 E i ≤ quadTolExact (colNorm2 X_ex i) (τ_tt / (r : ℝ)) := by
      have hi := herr i; rwa [quadCoreTolExact_def, mul_div_cancel₀ _ hsqrt_ne] at hi
    linarith [(quad_le_iff_le_quadTolExact (colNorm2_nonneg X_ex i) hdiv0
      (colNorm2_nonneg E i)).mpr hle]
  exact ⟨fun i ↦ (frobenius_norm_add_vecMulVec_sub_le (fun m ↦ X_ex m i) (fun m ↦ E m i)).trans
    (hcol_quad i), frobenius_norm_tt_le_of_col_quad hr X_ex E hcol_quad⟩
/-- Constant per-addition step tolerance $\frac{1}{R_0 - 1}\bigl(-\sigma +
\sqrt{\sigma^2 + \tau_{\mathrm{TT}}/r}\bigr)$ distributing the exact quadratic root uniformly
across $R_0 - 1$ sequential binary tensor-train sums ($R_0 \ge 2$). -/
def constSumStepTolExact (R₀ : ℕ) (σ τ_tt : ℝ) (r : ℕ) : ℝ :=
  quadTolExact σ (τ_tt / (r : ℝ)) / ((R₀ : ℝ) - 1)
/-- Definitional expansion of `constSumStepTolExact`. -/
theorem constSumStepTolExact_def (R₀ : ℕ) (σ τ_tt : ℝ) (r : ℕ) :
    constSumStepTolExact R₀ σ τ_tt r = quadTolExact σ (τ_tt / (r : ℝ)) / ((R₀ : ℝ) - 1) := rfl
/-- Constant per-addition step tolerance $\frac{1}{R_0 - 1}\bigl(-\sigma +
\sqrt{\sigma^2 + (\tau_{\mathrm{TT}}/r)^2}\bigr)$ distributing the squared-budget threshold
uniformly across $R_0 - 1$ sequential binary tensor-train sums ($R_0 \ge 2$). -/
def constSumStepTolPaperSq (R₀ : ℕ) (σ τ_tt : ℝ) (r : ℕ) : ℝ :=
  quadTolPaperSq σ τ_tt r / ((R₀ : ℝ) - 1)
/-- Definitional expansion of `constSumStepTolPaperSq`. -/
theorem constSumStepTolPaperSq_def (R₀ : ℕ) (σ τ_tt : ℝ) (r : ℕ) :
    constSumStepTolPaperSq R₀ σ τ_tt r = quadTolPaperSq σ τ_tt r / ((R₀ : ℝ) - 1) := rfl
/-- Exact constant step-tolerance guarantee: for $R_0 \ge 2$, $r > 0$, and $\tau_{\mathrm{TT}} \ge
0$, if each of the $R_0 - 1$ binary addition perturbations $e_{i, s}$ satisfies
$\|e_{i, s}\|_2 \le \mathrm{constSumStepTolExact}(R_0, \|\tilde{x}_i^{\mathrm{exact}}\|_2,
\tau_{\mathrm{TT}}, r)$, then $\tilde{X} = \tilde{X}_{\mathrm{ex}} + \sum_{s < R_0 - 1}
e_{\cdot, s}$ satisfies $\|\tilde{X}\tilde{X}^\dagger -
\tilde{X}_{\mathrm{ex}}\tilde{X}_{\mathrm{ex}}^\dagger\|_F \le \tau_{\mathrm{TT}}$. -/
theorem frobenius_norm_tt_le_of_constSumStepTolExact {ι : Type*} [Fintype ι] {R₀ r : ℕ}
    (hR₀ : 2 ≤ R₀) (hr : 0 < r) {τ_tt : ℝ} (hτ : 0 ≤ τ_tt)
    (X_ex : Matrix ι (Fin r) ℂ) (e_step : Fin r → Fin (R₀ - 1) → ι → ℂ)
    (herr : ∀ (i : Fin r) (s : Fin (R₀ - 1)),
      vecNorm2 (e_step i s) ≤ constSumStepTolExact R₀ (colNorm2 X_ex i) τ_tt r) :
    let E : Matrix ι (Fin r) ℂ := Matrix.of fun m i ↦ ∑ s : Fin (R₀ - 1), e_step i s m
    ‖(X_ex + E) * (X_ex + E)ᴴ - X_ex * X_exᴴ‖ ≤ τ_tt := by
  intro E
  have hR₀_sub : ((R₀ - 1 : ℕ) : ℝ) = (R₀ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hR₀_ne : (R₀ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (R₀ : ℝ) := Nat.ofNat_le_cast.mpr hR₀; linarith
  have hdiv0 : 0 ≤ τ_tt / (r : ℝ) := div_nonneg hτ (Nat.cast_nonneg r)
  have hcol_quad : ∀ i : Fin r,
      colNorm2 E i ^ 2 + 2 * colNorm2 E i * colNorm2 X_ex i ≤ τ_tt / (r : ℝ) := fun i ↦ by
    have hE_col : (fun m ↦ E m i) = ∑ s : Fin (R₀ - 1), e_step i s := by
      ext m; simp [E, Finset.sum_apply]
    have hE_le : colNorm2 E i ≤ quadTolExact (colNorm2 X_ex i) (τ_tt / (r : ℝ)) := by
      calc colNorm2 E i
          = vecNorm2 (∑ s : Fin (R₀ - 1), e_step i s) := by rw [colNorm2_def, hE_col]
        _ ≤ ∑ s : Fin (R₀ - 1), vecNorm2 (e_step i s) := vecNorm2_sum_le Finset.univ (e_step i)
        _ ≤ ∑ _s : Fin (R₀ - 1), constSumStepTolExact R₀ (colNorm2 X_ex i) τ_tt r :=
            Finset.sum_le_sum fun s _ ↦ herr i s
        _ = quadTolExact (colNorm2 X_ex i) (τ_tt / (r : ℝ)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hR₀_sub,
              constSumStepTolExact_def, mul_div_cancel₀ _ hR₀_ne]
    linarith [(quad_le_iff_le_quadTolExact (colNorm2_nonneg X_ex i) hdiv0
      (colNorm2_nonneg E i)).mpr hE_le]
  exact frobenius_norm_tt_le_of_col_quad hr X_ex E hcol_quad
/-- Squared-budget constant step-tolerance guarantee in the small-tolerance regime
$0 \le \tau_{\mathrm{TT}}/r \le 1$: for $R_0 \ge 2$ and $r > 0$, step errors bounded by
`constSumStepTolPaperSq` guarantee $\|\tilde{X}\tilde{X}^\dagger -
\tilde{X}_{\mathrm{ex}}\tilde{X}_{\mathrm{ex}}^\dagger\|_F \le \tau_{\mathrm{TT}}$. -/
theorem frobenius_norm_tt_le_of_constSumStepTolPaperSq {ι : Type*} [Fintype ι] {R₀ r : ℕ}
    (hR₀ : 2 ≤ R₀) (hr : 0 < r) {τ_tt : ℝ}
    (hdiv0 : 0 ≤ τ_tt / (r : ℝ)) (hdiv1 : τ_tt / (r : ℝ) ≤ 1)
    (X_ex : Matrix ι (Fin r) ℂ) (e_step : Fin r → Fin (R₀ - 1) → ι → ℂ)
    (herr : ∀ (i : Fin r) (s : Fin (R₀ - 1)),
      vecNorm2 (e_step i s) ≤ constSumStepTolPaperSq R₀ (colNorm2 X_ex i) τ_tt r) :
    let E : Matrix ι (Fin r) ℂ := Matrix.of fun m i ↦ ∑ s : Fin (R₀ - 1), e_step i s m
    ‖(X_ex + E) * (X_ex + E)ᴴ - X_ex * X_exᴴ‖ ≤ τ_tt := by
  have hτ : 0 ≤ τ_tt := by
    have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    exact (div_nonneg_iff.mp hdiv0).resolve_right (fun h ↦ by linarith) |>.1
  have hR₀_pos : 0 ≤ (R₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R₀ : ℝ) := Nat.ofNat_le_cast.mpr hR₀; linarith
  refine frobenius_norm_tt_le_of_constSumStepTolExact hR₀ hr hτ X_ex e_step fun i s ↦
    (herr i s).trans ?_
  rw [constSumStepTolPaperSq_def, constSumStepTolExact_def]
  exact div_le_div_of_nonneg_right
    (quadTolPaperSq_le_quadTolExact_of_div_le_one hdiv0 hdiv1) hR₀_pos

/-- Standing-assumption large-tolerance counterexample ($\tau_{\mathrm{TT}}/r > 1$): for the
pure unit-trace $2 \times 2$ density matrix $\rho = X X^\dagger = \mathrm{diag}(1, 0)$ with
$X = [1, 0]^\top \in \mathbb{C}^{2 \times 1}$ ($\sigma_1 = 1$, $r = 1$, $d = 2$) and
$\tau_{\mathrm{TT}} = 2$, the perturbation $E = [\sqrt{5} - 1, 0]^\top$ achieves equality
$\|e_1\|_2 = \mathrm{quadTolPaperSq}(1, 2, 1) = \sqrt{d - 1}\,\tau_{\mathrm{SVD}}^{(1)}$, yet
$\|(X + E)(X + E)^\dagger - X X^\dagger\|_F = 4 > 2 = \tau_{\mathrm{TT}}/r$. -/
theorem quadTolPaperSq_large_tol_counterexample_fin_two :
    let X : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    let δ : ℝ := Real.sqrt 5 - 1
    let E : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(δ : ℂ)], ![0]]
    (X * Xᴴ).PosSemidef ∧ (X * Xᴴ).IsHermitian ∧ (X * Xᴴ).trace = 1 ∧ colNorm2 X 0 = 1 ∧
      colNorm2 E 0 = quadTolPaperSq 1 2 1 ∧
      colNorm2 E 0 = Real.sqrt ((2 : ℝ) - 1) * quadCoreTol 2 1 2 1 ∧
      ‖(X + E) * (X + E)ᴴ - X * Xᴴ‖ = 4 ∧ (2 : ℝ) / (1 : ℕ) < ‖(X + E) * (X + E)ᴴ - X * Xᴴ‖ := by
  intro X δ E
  have hδ_nonneg : 0 ≤ δ :=
    sub_nonneg.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  have htr : (X * Xᴴ).trace = 1 := by
    have hXX : X * Xᴴ = Matrix.diagonal ![(1 : ℂ), 0] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_one]; fin_cases i <;> fin_cases j <;> simp [X]
    rw [hXX, Matrix.trace_diagonal, Fin.sum_univ_two]; simp
  have hcolX : colNorm2 X 0 = 1 := by rw [colNorm2_eq_sqrt_sum, Fin.sum_univ_two]; simp [X]
  have hcolE : colNorm2 E 0 = δ := by
    rw [colNorm2_eq_sqrt_sum, Fin.sum_univ_two]
    simp only [E, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.norm_real, Real.norm_of_nonneg hδ_nonneg, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq hδ_nonneg
  have hquad : quadTolPaperSq 1 2 1 = δ := by rw [quadTolPaperSq_def]; dsimp [δ]; norm_num; ring
  have hcore : Real.sqrt ((2 : ℝ) - 1) * quadCoreTol 2 1 2 1 = δ := by
    rw [quadCoreTol_def, hquad]; norm_num
  have hdiff : (X + E) * (X + E)ᴴ - X * Xᴴ = Matrix.diagonal ![(4 : ℂ), 0] := by
    have h1δ : (1 : ℝ) + δ = Real.sqrt 5 := by dsimp [δ]; ring
    have hsq5 : ((1 + δ : ℝ) : ℂ) * ((1 + δ : ℝ) : ℂ) - 1 = 4 := by
      rw [h1δ, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]; norm_num
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.add_apply, Matrix.conjTranspose_apply,
        star_add, RCLike.star_def, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.diagonal_apply_eq,
        Matrix.cons_val_zero]
      change ((1 : ℂ) + δ) * ((starRingEnd ℂ) 1 + (starRingEnd ℂ) (δ : ℂ)) -
        1 * (starRingEnd ℂ) 1 = 4
      simp only [map_one, Complex.conj_ofReal, mul_one]; exact_mod_cast hsq5
    · simp [X, E]
    · simp [X, E]
    · simp [X, E]
  have hnorm : ‖(X + E) * (X + E)ᴴ - X * Xᴴ‖ = 4 := by
    rw [hdiff]
    have hsq : ‖(Matrix.diagonal ![(4 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 = 4 ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose X,
    Matrix.isHermitian_mul_conjTranspose_self X, htr, hcolX, hcolE.trans hquad.symm,
    hcolE.trans hcore.symm, hnorm, ?_⟩
  rw [hnorm]; norm_num
/-- Small-tolerance non-equivalence ($0 < \tau_{\mathrm{TT}}/r < 1$): for $\sigma = 1$, $r = 1$,
$\tau_{\mathrm{TT}} = 1/2$, and $\delta = \sqrt{3/2} - 1 \ge 0$, the quadratic error satisfies
$\delta^2 + 2 \sigma \delta = 1/2 \le \tau_{\mathrm{TT}}/r$, while $\delta \le
\mathrm{quadTolPaperSq}(1, 1/2, 1)$ is false. -/
theorem quadTolPaperSq_small_tol_not_iff :
    let δ : ℝ := Real.sqrt (3 / 2) - 1
    0 ≤ δ ∧ δ ^ 2 + 2 * (1 : ℝ) * δ ≤ (1 / 2 : ℝ) / (1 : ℕ) ∧
      ¬ (δ ≤ quadTolPaperSq 1 (1 / 2) 1) := by
  intro δ
  have hδ0 : 0 ≤ δ :=
    sub_nonneg.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  have hquad : δ ^ 2 + 2 * (1 : ℝ) * δ = 1 / 2 := by
    have hsq : (δ + 1) ^ 2 = 3 / 2 := by
      have : δ + 1 = Real.sqrt (3 / 2) := by dsimp [δ]; ring
      rw [this, Real.sq_sqrt (by positivity)]
    nlinarith
  refine ⟨hδ0, by rw [hquad]; norm_num, fun hle ↦ ?_⟩
  rw [quadTolPaperSq_def] at hle
  linarith [Real.sqrt_lt_sqrt (by positivity)
    (show 1 ^ 2 + ((1 / 2 : ℝ) / (1 : ℕ)) ^ 2 < 3 / 2 by norm_num)]
/-- Sum-level adaptive rounding tolerance $\tau_s = (s + 1)\tau_0 - \sum_{k < s} \mathrm{err}_k$
for sequential tensor-train additions. -/
def adaptiveSumTol {m : ℕ} (τ₀ : ℝ) (err : Fin m → ℝ) (s : Fin m) : ℝ :=
  ((s.1 + 1 : ℕ) : ℝ) * τ₀ - ∑ k ∈ Finset.univ.filter (· < s), err k
/-- Definitional expansion of `adaptiveSumTol`. -/
theorem adaptiveSumTol_def {m : ℕ} (τ₀ : ℝ) (err : Fin m → ℝ) (s : Fin m) :
    adaptiveSumTol τ₀ err s =
      ((s.1 + 1 : ℕ) : ℝ) * τ₀ - ∑ k ∈ Finset.univ.filter (· < s), err k := rfl
/-- Sum-level adaptive tolerance invariants: if every step error satisfies
$\mathrm{err}_s \le \mathrm{adaptiveSumTol}(\tau_0, \mathrm{err}, s)$, then every adaptive
threshold is at least $\tau_0$ (hence nonnegative when $\tau_0 \ge 0$) and the cumulative error
satisfies $\sum_{s=0}^{m-1} \mathrm{err}_s \le m \tau_0$. -/
theorem le_adaptiveSumTol_and_sum_le {m : ℕ} {τ₀ : ℝ} {err : Fin m → ℝ}
    (herr : ∀ s : Fin m, err s ≤ adaptiveSumTol τ₀ err s) :
    (∀ s : Fin m, τ₀ ≤ adaptiveSumTol τ₀ err s) ∧ (∑ s : Fin m, err s) ≤ (m : ℝ) * τ₀ := by
  have hpart : ∀ s : Fin m,
      (∑ k ∈ Finset.univ.filter (· ≤ s), err k) ≤ ((s.1 + 1 : ℕ) : ℝ) * τ₀ := fun s ↦ by
    have hset : Finset.univ.filter (· ≤ s) = insert s (Finset.univ.filter (· < s)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        le_iff_eq_or_lt]
    rw [hset, Finset.sum_insert (by simp)]
    have hs := herr s; rw [adaptiveSumTol_def] at hs; linarith
  refine ⟨fun s ↦ ?_, ?_⟩
  · cases hs0 : s.1 with
    | zero =>
      have hempty : Finset.univ.filter (· < s) = ∅ := by ext k; simp [Fin.lt_def, hs0]
      rw [adaptiveSumTol_def, hs0, hempty, Finset.sum_empty]; simp
    | succ p =>
      let prev : Fin m := ⟨p, by omega⟩
      have hfilt : Finset.univ.filter (· < s) = Finset.univ.filter (· ≤ prev) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
          hs0, prev]
        omega
      have hp := hpart prev; rw [adaptiveSumTol_def, hfilt, hs0]
      dsimp [prev] at hp; push_cast at hp ⊢; linarith
  · cases m with
    | zero => simp
    | succ m' =>
      let last : Fin (m' + 1) := Fin.last m'
      have huniv : Finset.univ.filter (· ≤ last) = Finset.univ := by ext k; simp [last, Fin.le_last]
      have hl := hpart last; rw [huniv] at hl; simpa [last] using hl
/-- Combining sequential perturbed partial sums with sum-level adaptive tolerances bounds the
total vector error by $m \tau_0$. -/
theorem norm_perturbedPartialSum_sub_sum_le_of_adaptiveSumTol {E : Type*}
    [SeminormedAddCommGroup E] {m : ℕ} (t : Fin (m + 1) → E) (e_step : Fin m → E)
    {τ₀ : ℝ} (herr : ∀ s : Fin m, ‖e_step s‖ ≤ adaptiveSumTol τ₀ (fun k ↦ ‖e_step k‖) s) :
    ‖perturbedPartialSum t e_step - ∑ j : Fin (m + 1), t j‖ ≤ (m : ℝ) * τ₀ :=
  (norm_perturbedPartialSum_sub_sum_le t e_step).trans (le_adaptiveSumTol_and_sum_le herr).2
/-- Column-level adaptive density-matrix error budget
$\beta_i = (i + 1)\frac{\tau_{\mathrm{TT}}}{r} - \sum_{\ell < i} (\varepsilon_\ell^2 +
2 \sigma_\ell \varepsilon_\ell)$. -/
def adaptiveColBudget {r : ℕ} (τ_tt : ℝ) (σ ε : Fin r → ℝ) (i : Fin r) : ℝ :=
  ((i.1 + 1 : ℕ) : ℝ) * (τ_tt / (r : ℝ)) -
    ∑ l ∈ Finset.univ.filter (· < i), (ε l ^ 2 + 2 * σ l * ε l)
/-- Definitional expansion of `adaptiveColBudget`. -/
theorem adaptiveColBudget_def {r : ℕ} (τ_tt : ℝ) (σ ε : Fin r → ℝ) (i : Fin r) :
    adaptiveColBudget τ_tt σ ε i =
      ((i.1 + 1 : ℕ) : ℝ) * (τ_tt / (r : ℝ)) -
        ∑ l ∈ Finset.univ.filter (· < i), (ε l ^ 2 + 2 * σ l * ε l) := rfl
/-- Column-level adaptive Euclidean perturbation threshold
$\tau_{\mathrm{TT}}^{(i)} = -\sigma_i + \sqrt{\sigma_i^2 + \beta_i}$ used in the adaptive
TT-SVD linear-combination routine. -/
def adaptiveColTol {r : ℕ} (τ_tt : ℝ) (σ ε : Fin r → ℝ) (i : Fin r) : ℝ :=
  quadTolExact (σ i) (adaptiveColBudget τ_tt σ ε i)
/-- Definitional expansion of `adaptiveColTol`. -/
theorem adaptiveColTol_def {r : ℕ} (τ_tt : ℝ) (σ ε : Fin r → ℝ) (i : Fin r) :
    adaptiveColTol τ_tt σ ε i = quadTolExact (σ i) (adaptiveColBudget τ_tt σ ε i) := rfl
/-- Column-level adaptive tolerance invariants: if $\sigma_i \ge 0$, $\varepsilon_i \ge 0$,
$\tau_{\mathrm{TT}} \ge 0$, $r > 0$, and
$\varepsilon_i \le \mathrm{adaptiveColTol}(\tau_{\mathrm{TT}}, \sigma, \varepsilon, i)$ for every
$i$, then every column budget satisfies $\tau_{\mathrm{TT}}/r \le \beta_i$ (so $\beta_i \ge 0$ and
$\tau_{\mathrm{TT}}^{(i)} \ge 0$) and the cumulative quadratic error satisfies
$\sum_{i=0}^{r-1} (\varepsilon_i^2 + 2 \sigma_i \varepsilon_i) \le \tau_{\mathrm{TT}}$. -/
theorem le_adaptiveColBudget_and_sum_le {r : ℕ} (hr : 0 < r) {τ_tt : ℝ} (hτ : 0 ≤ τ_tt)
    {σ ε : Fin r → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hε : ∀ i, 0 ≤ ε i)
    (herr : ∀ i : Fin r, ε i ≤ adaptiveColTol τ_tt σ ε i) :
    (∀ i : Fin r, τ_tt / (r : ℝ) ≤ adaptiveColBudget τ_tt σ ε i) ∧
      (∀ i : Fin r, 0 ≤ adaptiveColTol τ_tt σ ε i) ∧
      (∑ i : Fin r, (ε i ^ 2 + 2 * σ i * ε i)) ≤ τ_tt := by
  let q : Fin r → ℝ := fun l ↦ ε l ^ 2 + 2 * σ l * ε l
  have hdiv_nonneg : 0 ≤ τ_tt / (r : ℝ) := div_nonneg hτ (Nat.cast_nonneg r)
  have hmain : ∀ n : ℕ, (hn : n < r) →
      τ_tt / (r : ℝ) ≤ adaptiveColBudget τ_tt σ ε ⟨n, hn⟩ ∧
        (∑ l ∈ Finset.univ.filter (· ≤ (⟨n, hn⟩ : Fin r)), q l) ≤
          ((n + 1 : ℕ) : ℝ) * (τ_tt / (r : ℝ)) := by
    intro n; induction n with
    | zero =>
      intro hn; let i0 : Fin r := ⟨0, hn⟩
      have hempty : Finset.univ.filter (· < i0) = ∅ := by ext l; simp [i0, Fin.lt_def]
      have hbud0 : adaptiveColBudget τ_tt σ ε i0 = τ_tt / (r : ℝ) := by
        rw [adaptiveColBudget_def, hempty, Finset.sum_empty]; simp [i0]
      have hq0 : q i0 ≤ τ_tt / (r : ℝ) := by
        have hi0 := herr i0; rw [adaptiveColTol_def, hbud0] at hi0
        exact (quad_le_iff_le_quadTolExact (hσ i0) hdiv_nonneg (hε i0)).mpr hi0
      have hle0 : Finset.univ.filter (· ≤ i0) = {i0} := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, i0]
        exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ by subst h; exact le_rfl⟩
      refine ⟨hbud0.ge, ?_⟩; rw [hle0, Finset.sum_singleton]; simpa using hq0
    | succ p ih =>
      intro hn; have hp_lt : p < r := Nat.lt_of_succ_lt hn
      obtain ⟨_, hsum_p⟩ := ih hp_lt
      let ip : Fin r := ⟨p, hp_lt⟩
      let isucc : Fin r := ⟨p + 1, hn⟩
      have hfilt : Finset.univ.filter (· < isucc) = Finset.univ.filter (· ≤ ip) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
          isucc, ip]
        omega
      have hbud : τ_tt / (r : ℝ) ≤ adaptiveColBudget τ_tt σ ε isucc := by
        rw [adaptiveColBudget_def, hfilt]
        change τ_tt / (r : ℝ) ≤ ((p + 1 + 1 : ℕ) : ℝ) * (τ_tt / (r : ℝ)) -
          ∑ l ∈ Finset.univ.filter (· ≤ ip), q l
        push_cast at hsum_p ⊢; linarith
      have hq_succ : q isucc ≤ adaptiveColBudget τ_tt σ ε isucc :=
        (quad_le_iff_le_quadTolExact (hσ isucc) (hdiv_nonneg.trans hbud) (hε isucc)).mpr
          (herr isucc)
      have hset : Finset.univ.filter (· ≤ isucc) =
          insert isucc (Finset.univ.filter (· < isucc)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          le_iff_eq_or_lt]
      refine ⟨hbud, ?_⟩; rw [hset, Finset.sum_insert (by simp)]
      rw [adaptiveColBudget_def] at hq_succ
      change q isucc + ∑ l ∈ Finset.univ.filter (· < isucc), q l ≤ _; linarith
  have hbud_all : ∀ i : Fin r, τ_tt / (r : ℝ) ≤ adaptiveColBudget τ_tt σ ε i :=
    fun i ↦ (hmain i.1 i.2).1
  refine ⟨hbud_all, fun i ↦ quadTolExact_nonneg (hσ i) (hdiv_nonneg.trans (hbud_all i)), ?_⟩
  cases r with
  | zero => exact absurd hr (lt_irrefl 0)
  | succ r' =>
    have hlast := (hmain r' (Nat.lt_succ_self r')).2
    have huniv : Finset.univ.filter (· ≤ (⟨r', Nat.lt_succ_self r'⟩ : Fin (r' + 1))) =
        Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      exact iff_true_intro (Nat.le_of_lt_succ l.2)
    rw [huniv, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r'))] at hlast
    exact hlast
/-- Matrix-level density-matrix error guarantee for adaptive column tolerances: when each column
error $\|e_i\|_2$ satisfies the adaptive quadratic threshold `adaptiveColTol` with $\sigma_i =
\|\tilde{x}_i^{\mathrm{exact}}\|_2$, the perturbed factor $\tilde{X} = \tilde{X}_{\mathrm{ex}} + E$
satisfies $\|\tilde{X}\tilde{X}^\dagger - \tilde{X}_{\mathrm{ex}}\tilde{X}_{\mathrm{ex}}^\dagger\|_F
\le \tau_{\mathrm{TT}}$. -/
theorem frobenius_norm_tt_le_of_adaptiveColTol {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 0 < r) {τ_tt : ℝ} (hτ : 0 ≤ τ_tt) (X_ex E : Matrix ι (Fin r) ℂ)
    (herr : ∀ i : Fin r, colNorm2 E i ≤ adaptiveColTol τ_tt (colNorm2 X_ex) (colNorm2 E) i) :
    ‖(X_ex + E) * (X_ex + E)ᴴ - X_ex * X_exᴴ‖ ≤ τ_tt := by
  have hsum := (le_adaptiveColBudget_and_sum_le hr hτ (colNorm2_nonneg X_ex)
    (colNorm2_nonneg E) herr).2.2
  calc ‖(X_ex + E) * (X_ex + E)ᴴ - X_ex * X_exᴴ‖
      ≤ ∑ i : Fin r, (colNorm2 E i ^ 2 + 2 * colNorm2 E i * colNorm2 X_ex i) :=
        frobenius_norm_tt_perturbation_le X_ex E
    _ = ∑ i : Fin r, (colNorm2 E i ^ 2 + 2 * colNorm2 X_ex i * colNorm2 E i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ τ_tt := hsum
/-- Combined two-level (column-level and sum-level) adaptive TT-SVD tolerance guarantee: for
$R_0 \ge 2$ and $r > 0$, if each binary addition step $s < R_0 - 1$ of column $i < r$ obeys
`adaptiveSumTol` with base step budget `adaptiveColTol(...) / (R₀ - 1)`, then the resulting
perturbed factor $\tilde{X} = \tilde{X}_{\mathrm{ex}} + E$ satisfies
$\|\tilde{X}\tilde{X}^\dagger - \tilde{X}_{\mathrm{ex}}\tilde{X}_{\mathrm{ex}}^\dagger\|_F \le
\tau_{\mathrm{TT}}$. -/
theorem frobenius_norm_tt_le_of_two_level_adaptiveTol {ι : Type*} [Fintype ι] {R₀ r : ℕ}
    (hR₀ : 2 ≤ R₀) (hr : 0 < r) {τ_tt : ℝ} (hτ : 0 ≤ τ_tt)
    (X_ex : Matrix ι (Fin r) ℂ) (e_step : Fin r → Fin (R₀ - 1) → ι → ℂ) :
    let E : Matrix ι (Fin r) ℂ := Matrix.of fun m i ↦ ∑ s : Fin (R₀ - 1), e_step i s m
    (∀ (i : Fin r) (s : Fin (R₀ - 1)),
      vecNorm2 (e_step i s) ≤
        adaptiveSumTol (adaptiveColTol τ_tt (colNorm2 X_ex) (colNorm2 E) i / ((R₀ : ℝ) - 1))
          (fun k ↦ vecNorm2 (e_step i k)) s) →
      ‖(X_ex + E) * (X_ex + E)ᴴ - X_ex * X_exᴴ‖ ≤ τ_tt := by
  intro E herr
  have hR₀_sub : ((R₀ - 1 : ℕ) : ℝ) = (R₀ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hR₀_ne : (R₀ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (R₀ : ℝ) := Nat.ofNat_le_cast.mpr hR₀; linarith
  refine frobenius_norm_tt_le_of_adaptiveColTol hr hτ X_ex E fun i ↦ ?_
  have hE_col : (fun m ↦ E m i) = ∑ s : Fin (R₀ - 1), e_step i s := by
    ext m; simp [E, Finset.sum_apply]
  calc colNorm2 E i
      = vecNorm2 (∑ s : Fin (R₀ - 1), e_step i s) := by rw [colNorm2_def, hE_col]
    _ ≤ ∑ s : Fin (R₀ - 1), vecNorm2 (e_step i s) := vecNorm2_sum_le Finset.univ (e_step i)
    _ ≤ ((R₀ - 1 : ℕ) : ℝ) *
          (adaptiveColTol τ_tt (colNorm2 X_ex) (colNorm2 E) i / ((R₀ : ℝ) - 1)) :=
        (le_adaptiveSumTol_and_sum_le (herr i)).2
    _ = adaptiveColTol τ_tt (colNorm2 X_ex) (colNorm2 E) i := by
        rw [hR₀_sub, mul_div_cancel₀ _ hR₀_ne]
end AdaptiveTTSVD

/-- Residual tensor-train error budget $\tau_{\mathrm{TT}} = \tau_0 - \sum_{i \ge r} \sigma_i^2$
remaining after truncating singular values $\sigma$ at threshold $\tau_{\mathrm{svd}}$. -/
def svdResidualBudget {M : ℕ} (σ : Fin M → ℝ) (τ₀ τ_svd : ℝ) : ℝ :=
  τ₀ - ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ svdTruncRank σ τ_svd ≤ i.1), σ i ^ 2

/-- Definitional expansion of `svdResidualBudget`. -/
theorem svdResidualBudget_def {M : ℕ} (σ : Fin M → ℝ) (τ₀ τ_svd : ℝ) :
    svdResidualBudget σ τ₀ τ_svd =
      τ₀ - ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ svdTruncRank σ τ_svd ≤ i.1), σ i ^ 2 :=
  rfl

/-- Nonnegativity of `svdResidualBudget` whenever `0 ≤ τ_svd ≤ τ₀`. -/
theorem svdResidualBudget_nonneg {M : ℕ} (σ : Fin M → ℝ) {τ₀ τ_svd : ℝ}
    (h0 : 0 ≤ τ_svd) (hle : τ_svd ≤ τ₀) :
    0 ≤ svdResidualBudget σ τ₀ τ_svd :=
  sub_nonneg.mpr ((svdTruncRank_le_and_tail_le σ h0).2.trans hle)

/-! ### 4. End-to-End `TT-Compress` Guarantee and Concrete Density-Matrix Witness -/

section EndToEndTTCompress
private lemma frobenius_norm_ttCompress_of_tt_error {N R : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    {τ α_screen α_svd : ℝ} (hαs0 : 0 ≤ α_screen) (hτ : 0 ≤ τ)
    (hαv0 : 0 ≤ α_svd) (hαs1 : α_screen ≤ 1)
    {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N (normScreenRank X (α_screen * τ))) → ℝ}
    {V : Matrix.unitaryGroup (Fin (normScreenRank X (α_screen * τ))) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD
      (screenedCols X (normScreenRank_le_and_tail_le X (mul_nonneg hαs0 hτ)).1) U σ V)
    (E : Matrix (Fin N)
      (Fin (svdTruncRank σ (α_svd * screenResidualBudget X τ (α_screen * τ)))) ℂ) :
    let hR₀ := (normScreenRank_le_and_tail_le X (mul_nonneg hαs0 hτ)).1
    let τ₀ := screenResidualBudget X τ (α_screen * τ)
    let hτ₀ := screenResidualBudget_nonneg X (mul_nonneg hαs0 hτ) (mul_le_of_le_one_left hτ hαs1)
    let hr := (svdTruncRank_le_and_tail_le σ (mul_nonneg hαv0 hτ₀)).1
    let X_ex := exactSVDFactor (screenedCols X hR₀) (V : Matrix _ _ ℂ)
      (hr.trans (Nat.min_le_right N _))
    let τ_tt := svdResidualBudget σ τ₀ (α_svd * τ₀)
    ‖(X_ex + E) * (X_ex + E)ᴴ - X_ex * X_exᴴ‖ ≤ τ_tt →
    ‖X * Xᴴ - (X_ex + E) * (X_ex + E)ᴴ‖ ≤ τ := by
  intro hR₀ τ₀ hτ₀ hr X_ex τ_tt htt
  refine frobenius_norm_total_budget_of_screening X hR₀ X_ex (X_ex + E)
    (τ_svd := ∑ i ∈ Finset.univ.filter
      (fun i : Fin (min N (normScreenRank X (α_screen * τ))) ↦
        svdTruncRank σ (α_svd * τ₀) ≤ i.1), σ i ^ 2)
    (τ_tt := τ_tt) ?_ (frobenius_norm_sub_exactSVDFactor_le_sum_sq hSVD hr) htt
  dsimp only [τ_tt]; rw [svdResidualBudget_def, add_sub_cancel]; exact le_rfl

/-- End-to-end guarantee for the density-matrix compression procedure `TT-Compress`: given any
factor $X \in \mathbb{C}^{N \times R}$, total tolerance $\tau \ge 0$, and budget fractions
$\alpha_{\mathrm{screen}}, \alpha_{\mathrm{svd}} \in [0, 1]$, screening to $R_0 =
\mathrm{normScreenRank}(X, \alpha_{\mathrm{screen}} \tau)$ columns leaves a nonnegative residual
budget $\tau_0$, truncating any unitary SVD of $X_0 = X(:, :R_0)$ to $r =
\mathrm{svdTruncRank}(\sigma, \alpha_{\mathrm{svd}} \tau_0)$ leaves a nonnegative tensor-train
budget $\tau_{\mathrm{TT}}$, the compressed density matrix $\tilde{X}\tilde{X}^\dagger$ is positive
semidefinite and obtained from $X_0 X_0^\dagger$ via the completely positive superoperator
`singleKrausMap (svdTruncKrausOp X₀ X_tilde V)`, and adaptive column error control guarantees
$\|X X^\dagger - \tilde{X}\tilde{X}^\dagger\|_F \le \tau$. -/
theorem ttCompress_end_to_end_guarantee {N R : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    {τ α_screen α_svd : ℝ} (hτ : 0 ≤ τ)
    (hαs0 : 0 ≤ α_screen) (hαs1 : α_screen ≤ 1)
    (hαv0 : 0 ≤ α_svd) (hαv1 : α_svd ≤ 1) :
    let R₀ : ℕ := normScreenRank X (α_screen * τ)
    let hR₀ : R₀ ≤ R := (normScreenRank_le_and_tail_le X (mul_nonneg hαs0 hτ)).1
    let X₀ : Matrix (Fin N) (Fin R₀) ℂ := screenedCols X hR₀
    let τ₀ : ℝ := screenResidualBudget X τ (α_screen * τ)
    ∀ {U : Matrix.unitaryGroup (Fin N) ℂ} {σ : Fin (min N R₀) → ℝ}
      {V : Matrix.unitaryGroup (Fin R₀) ℂ},
      Matrix.IsUnitaryFullSVD X₀ U σ V →
      let hτ₀ : 0 ≤ τ₀ := screenResidualBudget_nonneg X (mul_nonneg hαs0 hτ)
        (mul_le_of_le_one_left hτ hαs1)
      let r : ℕ := svdTruncRank σ (α_svd * τ₀)
      let hr : r ≤ min N R₀ := (svdTruncRank_le_and_tail_le σ (mul_nonneg hαv0 hτ₀)).1
      let τ_tt : ℝ := svdResidualBudget σ τ₀ (α_svd * τ₀)
      let X_ex : Matrix (Fin N) (Fin r) ℂ :=
        exactSVDFactor X₀ (V : Matrix (Fin R₀) (Fin R₀) ℂ) (hr.trans (Nat.min_le_right N R₀))
      ∀ (E : Matrix (Fin N) (Fin r) ℂ),
        let X_tilde : Matrix (Fin N) (Fin r) ℂ := X_ex + E
        0 ≤ τ₀ ∧ 0 ≤ τ_tt ∧ (X_tilde * X_tildeᴴ).PosSemidef ∧
          Matrix.IsCompletelyPositive
            (singleKrausMap (svdTruncKrausOp X₀ X_tilde (V : Matrix (Fin R₀) (Fin R₀) ℂ))) ∧
          singleKrausMap (svdTruncKrausOp X₀ X_tilde (V : Matrix (Fin R₀) (Fin R₀) ℂ))
              (X₀ * X₀ᴴ) = X_tilde * X_tildeᴴ ∧
          (((r = 0 ∧ E = 0) ∨
              (0 < r ∧ ∀ i : Fin r,
                colNorm2 E i ≤ adaptiveColTol τ_tt (colNorm2 X_ex) (colNorm2 E) i)) →
            ‖X * Xᴴ - X_tilde * X_tildeᴴ‖ ≤ τ) := by
  intro R₀ hR₀ X₀ τ₀ U σ V hSVD hτ₀ r hr τ_tt X_ex E X_tilde
  have hτ_tt : 0 ≤ τ_tt :=
    svdResidualBudget_nonneg σ (mul_nonneg hαv0 hτ₀) (mul_le_of_le_one_left hτ₀ hαv1)
  obtain ⟨hcp, hkraus⟩ :=
    singleKrausMap_svdTruncKrausOp_at_svdTruncRank hSVD (mul_nonneg hαv0 hτ₀) X_tilde
  refine ⟨hτ₀, hτ_tt, Matrix.posSemidef_self_mul_conjTranspose X_tilde, hcp, hkraus,
    fun herr_disj ↦ ?_⟩
  apply frobenius_norm_ttCompress_of_tt_error X hαs0 hτ hαv0 hαs1 hSVD E
  rcases herr_disj with ⟨_, hE0⟩ | ⟨hr_pos, herr⟩
  · rw [hE0, add_zero, sub_self, norm_zero]; exact hτ_tt
  · exact frobenius_norm_tt_le_of_adaptiveColTol hr_pos hτ_tt X_ex E herr

/-- Randomized-sweep variant of `ttCompress_end_to_end_guarantee` on an order-$d$ tensor train
($d \ge 2$): both the squared-budget threshold `quadCoreTol` in the small-tolerance regime
$\tau_{\mathrm{TT}}/r \le 1$ and the exact threshold `quadCoreTolExact` for arbitrary $\tau \ge 0$
guarantee $\|X X^\dagger - \tilde{X}\tilde{X}^\dagger\|_F \le \tau$. -/
theorem ttCompress_randomized_sweep_guarantee {N R d : ℕ} (hd : 2 ≤ d)
    (X : Matrix (Fin N) (Fin R) ℂ) {τ α_screen α_svd : ℝ} (hτ : 0 ≤ τ)
    (hαs0 : 0 ≤ α_screen) (hαs1 : α_screen ≤ 1)
    (hαv0 : 0 ≤ α_svd) (hαv1 : α_svd ≤ 1)
    {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N (normScreenRank X (α_screen * τ))) → ℝ}
    {V : Matrix.unitaryGroup (Fin (normScreenRank X (α_screen * τ))) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD
      (screenedCols X (normScreenRank_le_and_tail_le X (mul_nonneg hαs0 hτ)).1) U σ V)
    (E : Matrix (Fin N)
      (Fin (svdTruncRank σ (α_svd * screenResidualBudget X τ (α_screen * τ)))) ℂ) :
    let hR₀ := (normScreenRank_le_and_tail_le X (mul_nonneg hαs0 hτ)).1
    let τ₀ := screenResidualBudget X τ (α_screen * τ)
    let hτ₀ := screenResidualBudget_nonneg X (mul_nonneg hαs0 hτ) (mul_le_of_le_one_left hτ hαs1)
    let r := svdTruncRank σ (α_svd * τ₀)
    let hr := (svdTruncRank_le_and_tail_le σ (mul_nonneg hαv0 hτ₀)).1
    let X_ex := exactSVDFactor (screenedCols X hR₀) (V : Matrix _ _ ℂ)
      (hr.trans (Nat.min_le_right N _))
    let τ_tt := svdResidualBudget σ τ₀ (α_svd * τ₀)
    (0 < r → τ_tt / (r : ℝ) ≤ 1 →
      (∀ i : Fin r, colNorm2 E i ≤
        Real.sqrt ((d : ℝ) - 1) * quadCoreTol d (colNorm2 X_ex i) τ_tt r) →
      ‖X * Xᴴ - (X_ex + E) * (X_ex + E)ᴴ‖ ≤ τ) ∧
    (0 < r →
      (∀ i : Fin r, colNorm2 E i ≤
        Real.sqrt ((d : ℝ) - 1) * quadCoreTolExact d (colNorm2 X_ex i) τ_tt r) →
      ‖X * Xᴴ - (X_ex + E) * (X_ex + E)ᴴ‖ ≤ τ) := by
  intro hR₀ τ₀ hτ₀ r hr X_ex τ_tt
  have hτ_tt : 0 ≤ τ_tt :=
    svdResidualBudget_nonneg σ (mul_nonneg hαv0 hτ₀) (mul_le_of_le_one_left hτ₀ hαv1)
  refine ⟨fun hr_pos hdiv1 herr ↦ ?_, fun hr_pos herr ↦ ?_⟩
  · exact frobenius_norm_ttCompress_of_tt_error X hαs0 hτ hαv0 hαs1 hSVD E
      (frobenius_norm_tt_le_of_quadCoreTol hd hr_pos (div_nonneg hτ_tt (Nat.cast_nonneg r))
        hdiv1 X_ex E herr).2
  · exact frobenius_norm_ttCompress_of_tt_error X hαs0 hτ hαv0 hαs1 hSVD E
      (frobenius_norm_tt_le_of_quadCoreTolExact hd hr_pos hτ_tt X_ex E herr).2
/-- Non-degenerate $N = 2, R = 3$ unit-trace positive-semidefinite density-matrix witness
$X = \begin{bmatrix} 6/7 & 0 & 2/7 \\ 0 & 3/7 & 0 \end{bmatrix}$ ($\mathrm{Tr}(X X^\dagger) = 1$,
strictly decreasing column norms $6/7 > 3/7 > 2/7$) jointly instantiating
`ttCompress_end_to_end_guarantee` with nontrivial norm screening ($R_0 = 2 < 3 = R$), nontrivial
SVD rank truncation ($r = 1 < 2 = R_0$), and a nonzero tensor-train rounding perturbation $E \ne 0$
satisfying `adaptiveColTol` and achieving $\|X X^\dagger - \tilde{X}\tilde{X}^\dagger\|_F \le
\tau$. -/
theorem ttCompress_witness_fin_two_three :
    let X : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of ![![6 / 7, 0, 2 / 7], ![0, 3 / 7, 0]]
    let τ : ℝ := 26 / 49
    let α_screen : ℝ := 2 / 13
    let α_svd : ℝ := 9 / 22
    let R₀ : ℕ := normScreenRank X (α_screen * τ)
    let hR₀ : R₀ ≤ 3 :=
      (normScreenRank_le_and_tail_le X (by norm_num : (0 : ℝ) ≤ α_screen * τ)).1
    let X₀ : Matrix (Fin 2) (Fin R₀) ℂ := screenedCols X hR₀
    let τ₀ : ℝ := τ - ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ R₀ ≤ j.1), colNorm2 X j ^ 2
    let U : Matrix.unitaryGroup (Fin 2) ℂ := 1
    let σ : Fin (min 2 R₀) → ℝ := fun k ↦ if k.1 = 0 then 6 / 7 else 3 / 7
    let V : Matrix.unitaryGroup (Fin R₀) ℂ := 1
    let hτ₀ : 0 ≤ τ₀ :=
      sub_nonneg.mpr
        ((normScreenRank_le_and_tail_le X (by norm_num : (0 : ℝ) ≤ α_screen * τ)).2.trans
          (mul_le_of_le_one_left (by norm_num : (0 : ℝ) ≤ τ) (by norm_num : α_screen ≤ 1)))
    let r : ℕ := svdTruncRank σ (α_svd * τ₀)
    let hr : r ≤ min 2 R₀ :=
      (svdTruncRank_le_and_tail_le σ (mul_nonneg (by norm_num : (0 : ℝ) ≤ α_svd) hτ₀)).1
    let τ_tt : ℝ := τ₀ - ∑ i ∈ Finset.univ.filter (fun i : Fin (min 2 R₀) ↦ r ≤ i.1), σ i ^ 2
    let X_ex : Matrix (Fin 2) (Fin r) ℂ :=
      exactSVDFactor X₀ (V : Matrix (Fin R₀) (Fin R₀) ℂ) (hr.trans (Nat.min_le_right 2 R₀))
    let E : Matrix (Fin 2) (Fin r) ℂ := Matrix.of fun m _ ↦ if m = 0 then (1 / 7 : ℂ) else 0
    let X_tilde : Matrix (Fin 2) (Fin r) ℂ := X_ex + E
    (X * Xᴴ).PosSemidef ∧ (X * Xᴴ).IsHermitian ∧ (X * Xᴴ).trace = 1 ∧ Antitone (colNorm2 X) ∧
      R₀ = 2 ∧ R₀ < 3 ∧ Matrix.IsUnitaryFullSVD X₀ U σ V ∧
      r = 1 ∧ r < R₀ ∧ τ_tt = 13 / 49 ∧ E ≠ 0 ∧
      (∀ i : Fin r, colNorm2 E i ≤ adaptiveColTol τ_tt (colNorm2 X_ex) (colNorm2 E) i) ∧
      (X_tilde * X_tildeᴴ).PosSemidef ∧
      Matrix.IsCompletelyPositive
        (singleKrausMap (svdTruncKrausOp X₀ X_tilde (V : Matrix (Fin R₀) (Fin R₀) ℂ))) ∧
      singleKrausMap (svdTruncKrausOp X₀ X_tilde (V : Matrix (Fin R₀) (Fin R₀) ℂ))
        (X₀ * X₀ᴴ) = X_tilde * X_tildeᴴ ∧
      ‖X * Xᴴ - X_tilde * X_tildeᴴ‖ ≤ τ := by
  intro X τ α_screen α_svd R₀ hR₀ X₀ τ₀ U σ V hτ₀ r hr τ_tt X_ex E X_tilde
  have hcol0_sq : colNorm2 X 0 ^ 2 = 36 / 49 := by
    rw [colNorm2_sq, Fin.sum_univ_two]; simp [X]; norm_num
  have hcol1_sq : colNorm2 X 1 ^ 2 = 9 / 49 := by
    rw [colNorm2_sq, Fin.sum_univ_two]; simp [X]; norm_num
  have hcol2_sq : colNorm2 X 2 ^ 2 = 4 / 49 := by
    rw [colNorm2_sq, Fin.sum_univ_two]; simp [X]; norm_num
  have hcol0 : colNorm2 X 0 = 6 / 7 :=
    (sq_eq_sq₀ (colNorm2_nonneg X 0) (by positivity)).mp (by rw [hcol0_sq]; norm_num)
  have hcol1 : colNorm2 X 1 = 3 / 7 :=
    (sq_eq_sq₀ (colNorm2_nonneg X 1) (by positivity)).mp (by rw [hcol1_sq]; norm_num)
  have hcol2 : colNorm2 X 2 = 2 / 7 :=
    (sq_eq_sq₀ (colNorm2_nonneg X 2) (by positivity)).mp (by rw [hcol2_sq]; norm_num)
  have htr : (X * Xᴴ).trace = 1 := by
    rw [trace_mul_conjTranspose_eq_frobenius_norm_sq, frobenius_norm_sq_eq_sum_colNorm2_sq,
      Fin.sum_univ_three, hcol0_sq, hcol1_sq, hcol2_sq]; norm_num
  have hcol_val : ∀ j : Fin 3, colNorm2 X j = ![(6 / 7 : ℝ), 3 / 7, 2 / 7] j := fun j ↦ by
    fin_cases j
    · exact hcol0
    · exact hcol1
    · exact hcol2
  have hanti : Antitone (colNorm2 X) := fun a b hab ↦ by
    rw [hcol_val a, hcol_val b]; fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num
  have hR₀_eq : R₀ = 2 := by
    have hle2 : R₀ ≤ 2 := by
      refine normScreenRank_le_of_tail_le X (by omega) ?_
      have hfilt2 : Finset.univ.filter (fun j : Fin 3 ↦ 2 ≤ j.1) = {2} := by
        ext j; fin_cases j <;> simp
      rw [hfilt2, Finset.sum_singleton, hcol2_sq]; dsimp [α_screen, τ]; norm_num
    have hge2 : 2 ≤ R₀ := by
      by_contra hlt
      have htail := (normScreenRank_le_and_tail_le X (by norm_num : (0 : ℝ) ≤ α_screen * τ)).2
      have h12 : ({1, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun j : Fin 3 ↦ R₀ ≤ j.1) := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl <;> (simp only [Fin.val_one, Fin.val_two]; omega)
      have hle_bud : ∑ j ∈ ({1, 2} : Finset (Fin 3)), colNorm2 X j ^ 2 ≤ α_screen * τ :=
        (Finset.sum_le_sum_of_subset_of_nonneg h12 fun j _ _ ↦ sq_nonneg (colNorm2 X j)).trans htail
      rw [Finset.sum_pair (by decide), hcol1_sq, hcol2_sq] at hle_bud
      dsimp [α_screen, τ] at hle_bud; linarith
    omega
  have hτ₀_val : τ₀ = 22 / 49 := by
    have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ R₀ ≤ j.1) = {2} := by
      ext j; rw [hR₀_eq]; fin_cases j <;> simp
    dsimp [τ₀]; rw [hfilt, Finset.sum_singleton, hcol2_sq]; dsimp [τ]; norm_num
  have hSVD : Matrix.IsUnitaryFullSVD X₀ U σ V := by
    refine (Matrix.isUnitaryFullSVD_def X₀ U σ V).mpr
      ⟨fun _ ↦ by dsimp [σ]; split_ifs <;> positivity, fun a b hab ↦ ?_, ?_⟩
    · dsimp [σ]; by_cases ha : a.1 = 0
      · split_ifs <;> norm_num
      · have hb : b.1 ≠ 0 := by have : a.1 ≤ b.1 := hab; omega
        simp [ha, hb]
    · ext i j
      simp only [U, V, OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one,
        Matrix.mul_one, Matrix.rectDiagMatrix_apply]
      have hj_lt : j.1 < 2 := hR₀_eq ▸ j.2
      fin_cases i <;> by_cases hj0 : j.1 = 0
      · have hc : Fin.castLE hR₀ j = 0 := Fin.ext hj0
        simp [X₀, X, σ, hj0, hc]
      · have hj1 : j.1 = 1 := by omega
        have hc : Fin.castLE hR₀ j = 1 := Fin.ext hj1
        simp [X₀, X, hj1, hc]
      · have hc : Fin.castLE hR₀ j = 0 := Fin.ext hj0
        simp [X₀, X, hj0, hc]
      · have hj1 : j.1 = 1 := by omega
        have hc : Fin.castLE hR₀ j = 1 := Fin.ext hj1
        simp [X₀, X, σ, hj1, hc]
  have hmin_eq : min 2 R₀ = 2 := by rw [hR₀_eq]; rfl
  have hr_eq : r = 1 := by
    have hle1 : r ≤ 1 := by
      refine svdTruncRank_le_of_tail_le σ (by omega) ?_
      let idx1 : Fin (min 2 R₀) := ⟨1, by omega⟩
      have hfilt1 : Finset.univ.filter (fun i : Fin (min 2 R₀) ↦ 1 ≤ i.1) = {idx1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hi ↦ Fin.ext (by have := i.2; dsimp [idx1]; omega),
          fun hi ↦ by subst hi; exact le_rfl⟩
      rw [hfilt1, Finset.sum_singleton, hτ₀_val]; dsimp [σ, idx1, α_svd]; norm_num
    have hge1 : 1 ≤ r := by
      by_contra hlt; have hr0 : r = 0 := by omega
      have htail :=
        (svdTruncRank_le_and_tail_le σ (mul_nonneg (by norm_num : (0 : ℝ) ≤ α_svd) hτ₀)).2
      let idx0 : Fin (min 2 R₀) := ⟨0, by omega⟩
      let idx1 : Fin (min 2 R₀) := ⟨1, by omega⟩
      have hsub01 : ({idx0, idx1} : Finset (Fin (min 2 R₀))) ⊆
          Finset.univ.filter (fun i : Fin (min 2 R₀) ↦ r ≤ i.1) := fun _ _ ↦ by simp [hr0]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hsub01 fun i _ _ ↦ sq_nonneg (σ i)
      have hne01 : idx0 ≠ idx1 := fun h ↦ by have := congrArg Fin.val h; norm_num at this
      have hsum01 : ∑ i ∈ ({idx0, idx1} : Finset (Fin (min 2 R₀))), σ i ^ 2 = 45 / 49 := by
        rw [Finset.sum_pair hne01]; dsimp [σ, idx0, idx1]; norm_num
      change (∑ i ∈ Finset.univ.filter (fun i : Fin (min 2 R₀) ↦ r ≤ i.1), σ i ^ 2) ≤
        α_svd * τ₀ at htail
      rw [hτ₀_val] at htail; dsimp [α_svd] at htail; linarith
    omega
  have hτ_tt_val : τ_tt = 13 / 49 := by
    let idx1 : Fin (min 2 R₀) := ⟨1, by omega⟩
    have hfilt1 : Finset.univ.filter (fun i : Fin (min 2 R₀) ↦ r ≤ i.1) = {idx1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hr_eq]
      exact ⟨fun hi ↦ Fin.ext (by have := i.2; dsimp [idx1]; omega),
        fun hi ↦ by subst hi; exact le_rfl⟩
    dsimp [τ_tt]; rw [hfilt1, Finset.sum_singleton, hτ₀_val]; dsimp [σ, idx1]; norm_num
  have hr_pos : 0 < r := by rw [hr_eq]; norm_num
  have hR₀_lt : R₀ < 3 := by rw [hR₀_eq]; norm_num
  have hr_lt : r < R₀ := by rw [hr_eq, hR₀_eq]; norm_num
  have hE_ne : E ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 0) ⟨0, hr_pos⟩; simp [E] at hval
  have herr_adapt : ∀ i : Fin r,
      colNorm2 E i ≤ adaptiveColTol τ_tt (colNorm2 X_ex) (colNorm2 E) i := fun i ↦ by
    have hi0 : i.1 = 0 := by have hi_lt : i.1 < 1 := hr_eq ▸ i.2; omega
    have hcolE : colNorm2 E i = 1 / 7 := by
      have hsq : colNorm2 E i ^ 2 = (1 / 7 : ℝ) ^ 2 := by
        rw [colNorm2_sq, Fin.sum_univ_two]; simp [E]
      exact (sq_eq_sq₀ (colNorm2_nonneg E i) (by positivity)).mp hsq
    have hcolXex : colNorm2 X_ex i = 6 / 7 := by
      have hc := colNorm2_exactSVDFactor hSVD hr i
      change colNorm2 X_ex i = σ (Fin.castLE hr i) at hc; rw [hc]; dsimp [σ]; simp [hi0]
    have hempty : Finset.univ.filter (· < i) = ∅ := by ext l; simp [Fin.lt_def, hi0]
    have hbud : adaptiveColBudget τ_tt (colNorm2 X_ex) (colNorm2 E) i = 13 / 49 := by
      rw [adaptiveColBudget_def, hempty, Finset.sum_empty, hi0, hτ_tt_val, hr_eq]; norm_num
    rw [hcolE, adaptiveColTol_def, hcolXex, hbud, quadTolExact_def]
    have hsqrt1 : Real.sqrt ((6 / 7 : ℝ) ^ 2 + 13 / 49) = 1 := by
      rw [show (6 / 7 : ℝ) ^ 2 + 13 / 49 = 1 by norm_num, Real.sqrt_one]
    rw [hsqrt1]; norm_num
  obtain ⟨_, _, hpsd_tilde, hcp, hkraus, hbound_imp⟩ := ttCompress_end_to_end_guarantee X
    (by norm_num : (0 : ℝ) ≤ τ) (by norm_num : (0 : ℝ) ≤ α_screen) (by norm_num : α_screen ≤ 1)
    (by norm_num : (0 : ℝ) ≤ α_svd) (by norm_num : α_svd ≤ 1) hSVD E
  exact ⟨Matrix.posSemidef_self_mul_conjTranspose X,
    Matrix.isHermitian_mul_conjTranspose_self X, htr, hanti,
    hR₀_eq, hR₀_lt, hSVD, hr_eq, hr_lt, hτ_tt_val, hE_ne, herr_adapt,
    hpsd_tilde, hcp, hkraus, hbound_imp (Or.inr ⟨hr_pos, herr_adapt⟩)⟩
end EndToEndTTCompress

end Papers.arxiv_2605_01494

end
