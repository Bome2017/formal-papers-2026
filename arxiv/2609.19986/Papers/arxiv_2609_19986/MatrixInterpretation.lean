module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makito Oku, "Revisiting the Brunner-Munzel
   test from the viewpoint of local linear approximation", arXiv:2609.19986 (2026),
   https://arxiv.org/abs/2609.19986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19986.BrunnerMunzelTest

/-!
# Dominance-Matrix and Local Linear Approximation Interpretation of the Brunner–Munzel Test

Formalizes Section 5 ("Alternative interpretation of the Brunner-Munzel test", `main.tex`,
lines 276–329) of Makito Oku, *Revisiting the Brunner-Munzel test from the viewpoint of local
linear approximation* (`arXiv:2609.19986`):

1. **Dominance comparison matrix `bmMatrix`** (`Papers.arxiv_2609_19986.bmMatrix`):
   $n \times m$ matrix $A_{ij} = H(y_j - x_i) \in \{0, 1/2, 1\}$, matrix-mean expression
   $\hat{\theta} = (nm)^{-1} \sum_{i,j} A_{ij}$, total positivity of
   order 2, and non-independence of entries ($A_{11} = 1, A_{21} = 0, A_{22} = 1 \implies
   A_{12} = 1 \ne 0$).
2. **Row sums $r_i$, column sums $c_j$, and rank-difference identities**:
   `bmRowSum`, `bmColSum`, `bmRowMean`, `bmColMean`, identifications $r_i = m - (R_i^x - r_i^x)$,
   $c_j = R_j^y - r_j^y$, $\bar{r} = m\hat{\theta}$, $\bar{c} = n\hat{\theta}$, and the concrete
   $6 \times 7$ Figure 9 witness (`fig9X`, `fig9Y`, `fig9_rowSums_colSums`).
3. **Single-observation resampling and exact two-sample LLA variance of $\hat{\theta}$**:
   `bmSingleRowSum`, `bmSingleColSum`, exact single-coordinate update identities
   $\hat{\theta}(x[i \mapsto x'], y) - \hat{\theta}(x, y) = (r(x', y) - r_i(x, y)) / (nm)$ and
   $\hat{\theta}(x, y[j \mapsto y']) - \hat{\theta}(x, y) = (c(x, y') - c_j(x, y)) / (nm)$, and the
   exact LLA variance formula
   $\mathrm{localLinearVar}_2((F_x), (F_y), \hat{\theta}, x, y) =
   (n\,\mathrm{Var}_{X' \sim F_x}(r(X', y)) + m\,\mathrm{Var}_{Y' \sim F_y}(c(x, Y'))) / (n^2 m^2)$.
4. **Equivalence of rank-free matrix estimators with the Brunner–Munzel test**:
   `bmMatrixVarX`, `bmMatrixVarY`, `bmMatrixVar`, `bmMatrixStat`, and exact equalities
   $s_{x,\mathrm{mat}}^2 = s_x^2$, $s_{y,\mathrm{mat}}^2 = s_y^2$, $s_{\mathrm{mat}}^2 = s^2$,
   and $W_{\mathrm{mat}} = W$.

## Main declarations

- `Papers.arxiv_2609_19986.bmMatrix`, `Papers.arxiv_2609_19986.bmMatrix_tp2`,
  `Papers.arxiv_2609_19986.bmMatrix_one_of_chain`,
  `Papers.arxiv_2609_19986.sampleStochasticSuperiority_eq_bmMatrix_mean`.
- `Papers.arxiv_2609_19986.bmRowSum`, `Papers.arxiv_2609_19986.bmColSum`,
  `Papers.arxiv_2609_19986.bmRowMean`, `Papers.arxiv_2609_19986.bmColMean`,
  `Papers.arxiv_2609_19986.bmRowSum_eq_card_sub_pooledRankLeft_sub_midrank`,
  `Papers.arxiv_2609_19986.bmColSum_eq_pooledRankRight_sub_midrank`,
  `Papers.arxiv_2609_19986.bmRowMean_eq_card_mul`,
  `Papers.arxiv_2609_19986.bmColMean_eq_card_mul`,
  `Papers.arxiv_2609_19986.fig9X`, `Papers.arxiv_2609_19986.fig9Y`,
  `Papers.arxiv_2609_19986.fig9_rowSums_colSums`.
- `Papers.arxiv_2609_19986.bmSingleRowSum`, `Papers.arxiv_2609_19986.bmSingleColSum`,
  `Papers.arxiv_2609_19986.sampleStochasticSuperiority_update_left`,
  `Papers.arxiv_2609_19986.sampleStochasticSuperiority_update_right`,
  `Papers.arxiv_2609_19986.localLinearVar₂_sampleStochasticSuperiority_eq`.
- `Papers.arxiv_2609_19986.bmMatrixVarX`, `Papers.arxiv_2609_19986.bmMatrixVarY`,
  `Papers.arxiv_2609_19986.bmMatrixVar`, `Papers.arxiv_2609_19986.bmMatrixStat`,
  `Papers.arxiv_2609_19986.bmMatrixVarX_eq_bmVarX`,
  `Papers.arxiv_2609_19986.bmMatrixVarY_eq_bmVarY`,
  `Papers.arxiv_2609_19986.bmMatrixVar_eq_bmVar`,
  `Papers.arxiv_2609_19986.bmMatrixStat_eq_bmStat`.

## Source correspondence

Anchored to `arXiv:2609.19986`, Section 5 (`main.tex`, lines 276–329):
- Lines 278–289, : `bmMatrix`, `bmMatrix_values`, `bmMatrix_tp2`,
  `bmMatrix_one_of_chain`, `sampleStochasticSuperiority_eq_bmMatrix_mean`.
- Lines 290–295, 322: `bmRowSum`, `bmColSum`, `bmRowMean`, `bmColMean`,
  `bmRowSum_eq_card_sub_pooledRankLeft_sub_midrank`, `bmColSum_eq_pooledRankRight_sub_midrank`,
  `bmRowMean_eq_card_mul`, `bmColMean_eq_card_mul`.
- Lines 296–313, , : `fig9X`, `fig9Y`, `fig9_rowSums_colSums`,
  `bmSingleRowSum`, `bmSingleColSum`, `sampleStochasticSuperiority_update_left`,
  `sampleStochasticSuperiority_update_right`.
- Lines 314–328, , , :
  `localLinearVar₂_sampleStochasticSuperiority_eq`, `bmMatrixVarX`, `bmMatrixVarY`,
  `bmMatrixVar`, `bmMatrixStat`, `bmMatrixVarX_eq_bmVarX`, `bmMatrixVarY_eq_bmVarY`,
  `bmMatrixVar_eq_bmVar`, `bmMatrixStat_eq_bmStat`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Finset Set ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2609_19986

/-! ### 1. Dominance comparison matrix $A_{ij} = H(y_j - x_i)$ (`main.tex`, lines 278–289) -/

section DominanceMatrix

variable {ι₁ ι₂ : Type*}

/-- Pairwise dominance comparison matrix $A_{ij} = H(y_j - x_i) \in \{0, 1/2, 1\}$
(`main.tex`, line 280). -/
noncomputable def bmMatrix (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) (j : ι₂) : ℝ :=
  heaviside (y j - x i)

/-- Unfolding formula for `bmMatrix`. -/
theorem bmMatrix_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) (j : ι₂) :
    bmMatrix x y i j = heaviside (y j - x i) := rfl

/-- Every entry of `bmMatrix x y` is nonnegative. -/
theorem bmMatrix_nonneg (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) (j : ι₂) :
    0 ≤ bmMatrix x y i j :=
  heaviside_nonneg _

/-- Every entry of `bmMatrix x y` is at most `1`. -/
theorem bmMatrix_le_one (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) (j : ι₂) :
    bmMatrix x y i j ≤ 1 :=
  heaviside_le_one _

/-- Every entry of `bmMatrix x y` lies in `{0, 1/2, 1}`. -/
theorem bmMatrix_values (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) (j : ι₂) :
    bmMatrix x y i j = 1 ∨ bmMatrix x y i j = 1 / 2 ∨ bmMatrix x y i j = 0 := by
  rcases lt_trichotomy (x i) (y j) with h | h | h
  · left; exact heaviside_of_pos (sub_pos.mpr h)
  · right; left; rw [bmMatrix_def, h, sub_self, heaviside_zero]
  · right; right; exact heaviside_of_neg (sub_neg.mpr h)

/-- **Total positivity of order 2** of the comparison matrix $A_{ij} = H(y_j - x_i)$: whenever
$x_{i_1} \le x_{i_2}$ and $y_{j_1} \le y_{j_2}$, $A_{i_1 j_2} A_{i_2 j_1} \le
A_{i_1 j_1} A_{i_2 j_2}$. -/
theorem bmMatrix_tp2 {x : ι₁ → ℝ} {y : ι₂ → ℝ} {i₁ i₂ : ι₁} {j₁ j₂ : ι₂}
    (hx : x i₁ ≤ x i₂) (hy : y j₁ ≤ y j₂) :
    bmMatrix x y i₁ j₂ * bmMatrix x y i₂ j₁ ≤ bmMatrix x y i₁ j₁ * bmMatrix x y i₂ j₂ := by
  simp only [bmMatrix_def]
  rcases lt_trichotomy (x i₂) (y j₁) with h21 | h21 | h21
  · have h11 : x i₁ < y j₁ := lt_of_le_of_lt hx h21
    have h22 : x i₂ < y j₂ := lt_of_lt_of_le h21 hy
    have h12 : x i₁ < y j₂ := lt_of_le_of_lt hx h22
    rw [heaviside_of_pos (sub_pos.mpr h12), heaviside_of_pos (sub_pos.mpr h21),
      heaviside_of_pos (sub_pos.mpr h11), heaviside_of_pos (sub_pos.mpr h22)]
  · rw [h21, sub_self, heaviside_zero]
    rcases eq_or_lt_of_le hx with hx_eq | hx_lt
    · rcases eq_or_lt_of_le hy with hy_eq | hy_lt
      · rw [hx_eq, hy_eq, h21, sub_self, heaviside_zero]
      · rw [hx_eq, h21, sub_self, heaviside_zero, heaviside_of_pos (sub_pos.mpr hy_lt)]
        norm_num
    · have h11 : x i₁ < y j₁ := by linarith
      have h12 : x i₁ < y j₂ := by linarith
      rw [heaviside_of_pos (sub_pos.mpr h12), heaviside_of_pos (sub_pos.mpr h11), one_mul, one_mul]
      have h22_ge : (1 / 2 : ℝ) ≤ heaviside (y j₂ - y j₁) := by
        rw [← heaviside_zero]
        exact heaviside_monotone (by linarith)
      linarith
  · rw [heaviside_of_neg (sub_neg.mpr h21), mul_zero]
    exact mul_nonneg (heaviside_nonneg _) (heaviside_nonneg _)

/-- **Non-independence of entries of $A$** (`main.tex`, line 283): if $A_{i_1 j_1} = 1$,
$A_{i_2 j_1} = 0$, and $A_{i_2 j_2} = 1$, then $x_{i_1} < y_{j_1} < x_{i_2} < y_{j_2}$ and
consequently $A_{i_1 j_2} = 1$ (so $A_{i_1 j_2} \ne 0$). -/
theorem bmMatrix_one_of_chain {x : ι₁ → ℝ} {y : ι₂ → ℝ} {i₁ i₂ : ι₁} {j₁ j₂ : ι₂}
    (h11 : bmMatrix x y i₁ j₁ = 1) (h21 : bmMatrix x y i₂ j₁ = 0)
    (h22 : bmMatrix x y i₂ j₂ = 1) :
    x i₁ < y j₁ ∧ y j₁ < x i₂ ∧ x i₂ < y j₂ ∧
      bmMatrix x y i₁ j₂ = 1 ∧ bmMatrix x y i₁ j₂ ≠ 0 := by
  have hx1y1 : x i₁ < y j₁ := by
    by_contra hle; push Not at hle
    have h0 : bmMatrix x y i₁ j₁ ≤ 1 / 2 := by
      rcases eq_or_lt_of_le hle with heq | hgt
      · rw [bmMatrix_def, heq, sub_self, heaviside_zero]
      · rw [bmMatrix_def, heaviside_of_neg (sub_neg.mpr hgt)]; norm_num
    linarith
  have hy1x2 : y j₁ < x i₂ := by
    by_contra hle; push Not at hle
    have hpos : 1 / 2 ≤ bmMatrix x y i₂ j₁ := by
      rw [bmMatrix_def, ← heaviside_zero]
      exact heaviside_monotone (sub_nonneg.mpr hle)
    linarith
  have hx2y2 : x i₂ < y j₂ := by
    by_contra hle; push Not at hle
    have h0 : bmMatrix x y i₂ j₂ ≤ 1 / 2 := by
      rcases eq_or_lt_of_le hle with heq | hgt
      · rw [bmMatrix_def, heq, sub_self, heaviside_zero]
      · rw [bmMatrix_def, heaviside_of_neg (sub_neg.mpr hgt)]; norm_num
    linarith
  have h12 : bmMatrix x y i₁ j₂ = 1 :=
    heaviside_of_pos (sub_pos.mpr (lt_trans hx1y1 (lt_trans hy1x2 hx2y2)))
  exact ⟨hx1y1, hy1x2, hx2y2, h12, by rw [h12]; norm_num⟩

/-- **Matrix-mean expression for $\hat{\theta}$** (, line 287):
$\hat{\theta} = (nm)^{-1} \sum_{i,j} A_{ij}$. -/
theorem sampleStochasticSuperiority_eq_bmMatrix_mean [Fintype ι₁] [Fintype ι₂]
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleStochasticSuperiority x y =
      (∑ i : ι₁, ∑ j : ι₂, bmMatrix x y i j) /
        ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) := rfl

end DominanceMatrix

/-! ### 2. Row sums $r_i$, column sums $c_j$, means, and Figure 9 witness -/

section RowColSums

variable {ι₁ ι₂ : Type*}

/-- Row sum $r_i = \sum_j A_{ij}$ of the dominance matrix (`main.tex`, line 292). -/
noncomputable def bmRowSum [Fintype ι₂] (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) : ℝ :=
  ∑ j : ι₂, bmMatrix x y i j

/-- Unfolding formula for `bmRowSum`. -/
theorem bmRowSum_def [Fintype ι₂] (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) :
    bmRowSum x y i = ∑ j : ι₂, bmMatrix x y i j := rfl

/-- Column sum $c_j = \sum_i A_{ij}$ of the dominance matrix (`main.tex`, line 293). -/
noncomputable def bmColSum [Fintype ι₁] (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) : ℝ :=
  ∑ i : ι₁, bmMatrix x y i j

/-- Unfolding formula for `bmColSum`. -/
theorem bmColSum_def [Fintype ι₁] (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) :
    bmColSum x y j = ∑ i : ι₁, bmMatrix x y i j := rfl

/-- `bmRowSum` satisfies $0 \le r_i \le m$. -/
theorem bmRowSum_mem_Icc [Fintype ι₂] (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) :
    bmRowSum x y i ∈ Set.Icc 0 (Fintype.card ι₂ : ℝ) := by
  refine ⟨Finset.sum_nonneg fun j _ ↦ bmMatrix_nonneg x y i j, ?_⟩
  calc bmRowSum x y i ≤ ∑ _j : ι₂, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ bmMatrix_le_one x y i j
    _ = (Fintype.card ι₂ : ℝ) := by simp

/-- `bmColSum` satisfies $0 \le c_j \le n$. -/
theorem bmColSum_mem_Icc [Fintype ι₁] (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) :
    bmColSum x y j ∈ Set.Icc 0 (Fintype.card ι₁ : ℝ) := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ bmMatrix_nonneg x y i j, ?_⟩
  calc bmColSum x y j ≤ ∑ _i : ι₁, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ bmMatrix_le_one x y i j
    _ = (Fintype.card ι₁ : ℝ) := by simp

variable [Fintype ι₁] [Fintype ι₂]

/-- Rank-difference representation of row sums: $r_i = m - (R_i^x - r_i^x)$. -/
theorem bmRowSum_eq_card_sub_pooledRankLeft_sub_midrank (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) :
    bmRowSum x y i = (Fintype.card ι₂ : ℝ) - (pooledRankLeft x y i - midrank x i) :=
  (sum_heaviside_sub_eq_midrank_sub_pooledRankLeft x y i).2

/-- Rank-difference representation of column sums: $c_j = R_j^y - r_j^y$. -/
theorem bmColSum_eq_pooledRankRight_sub_midrank (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) :
    bmColSum x y j = pooledRankRight x y j - midrank y j :=
  sum_heaviside_sub_eq_pooledRankRight_sub_midrank x y j

/-- Row-sum mean $\bar{r} = n^{-1} \sum_i r_i$ (`main.tex`, line 322). -/
noncomputable def bmRowMean (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (∑ i : ι₁, bmRowSum x y i) / (Fintype.card ι₁ : ℝ)

/-- Unfolding formula for `bmRowMean`. -/
theorem bmRowMean_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmRowMean x y = (∑ i : ι₁, bmRowSum x y i) / (Fintype.card ι₁ : ℝ) := rfl

/-- Column-sum mean $\bar{c} = m^{-1} \sum_j c_j$ (`main.tex`, line 322). -/
noncomputable def bmColMean (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (∑ j : ι₂, bmColSum x y j) / (Fintype.card ι₂ : ℝ)

/-- Unfolding formula for `bmColMean`. -/
theorem bmColMean_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmColMean x y = (∑ j : ι₂, bmColSum x y j) / (Fintype.card ι₂ : ℝ) := rfl

/-- Total sum of row sums equals $nm\hat{\theta}$, and for $n \ge 1$, $\bar{r} = m\hat{\theta}$
(`main.tex`, line 322). -/
theorem bmRowMean_eq_card_mul [Nonempty ι₁] (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmRowMean x y = (Fintype.card ι₂ : ℝ) * sampleStochasticSuperiority x y := by
  have hn : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ i : ι₁, bmRowSum x y i =
      (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * sampleStochasticSuperiority x y := by
    have h := (mannWhitneyU_eq_pooledRankSumRight_sub x y).1
    simpa [mannWhitneyU_def, bmRowSum_def, bmMatrix_def] using h
  rw [bmRowMean_def, hsum]
  field_simp [hn]

/-- Total sum of column sums equals $nm\hat{\theta}$, and for $m \ge 1$, $\bar{c} = n\hat{\theta}$
(`main.tex`, line 322). -/
theorem bmColMean_eq_card_mul [Nonempty ι₂] (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmColMean x y = (Fintype.card ι₁ : ℝ) * sampleStochasticSuperiority x y := by
  have hm : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ j : ι₂, bmColSum x y j =
      (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * sampleStochasticSuperiority x y := by
    have h := (mannWhitneyU_eq_pooledRankSumRight_sub x y).1
    rw [mannWhitneyU_def, Finset.sum_comm] at h
    simpa [bmColSum_def, bmMatrix_def] using h
  rw [bmColMean_def, hsum]
  field_simp [hm]

end RowColSums

section Fig9Witness

/-- Six-observation first sample $x = (1, 4, 6, 8, 9, 11)$ realizing the Figure 9 configuration
(`main.tex`, line 305). -/
def fig9X : Fin 6 → ℝ := ![1, 4, 6, 8, 9, 11]

/-- Seven-observation second sample $y = (2, 3, 5, 7, 10, 12, 13)$ realizing Figure 9
(`main.tex`, line 305). -/
def fig9Y : Fin 7 → ℝ := ![2, 3, 5, 7, 10, 12, 13]

/-- Exact verification of the Figure 9 row sums $r = (7, 5, 4, 3, 3, 2)$, column sums
$c = (1, 1, 2, 3, 5, 6, 6)$, and sample stochastic superiority $\hat{\theta} = 24 / 42 = 4 / 7$
(`main.tex`, line 305). -/
theorem fig9_rowSums_colSums :
    (∀ i : Fin 6, bmRowSum fig9X fig9Y i = (![7, 5, 4, 3, 3, 2] : Fin 6 → ℝ) i) ∧
    (∀ j : Fin 7, bmColSum fig9X fig9Y j = (![1, 1, 2, 3, 5, 6, 6] : Fin 7 → ℝ) j) ∧
    sampleStochasticSuperiority fig9X fig9Y = 4 / 7 := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases i <;>
      · simp only [bmRowSum_def, bmMatrix_def, Fin.sum_univ_seven, fig9X, fig9Y]
        norm_num [heaviside_def]
  · fin_cases j <;>
      · simp only [bmColSum_def, bmMatrix_def, Fin.sum_univ_six, fig9X, fig9Y]
        norm_num [heaviside_def]
  · simp only [sampleStochasticSuperiority_def, Fin.sum_univ_six, Fin.sum_univ_seven,
      Fintype.card_fin, fig9X, fig9Y]
    norm_num [heaviside_def]

end Fig9Witness

/-! ### 3. Single-observation resampling and two-sample LLA variance of $\hat{\theta}$ -/

section SingleResamplingLLA

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Row sum $r'(x', y) = \sum_j H(y_j - x')$ when a new observation $x'$ is evaluated against
fixed $y$ (`main.tex`, lines 296, 305). -/
noncomputable def bmSingleRowSum (x' : ℝ) (y : ι₂ → ℝ) : ℝ :=
  ∑ j : ι₂, heaviside (y j - x')

/-- Unfolding formula for `bmSingleRowSum`. -/
theorem bmSingleRowSum_def (x' : ℝ) (y : ι₂ → ℝ) :
    bmSingleRowSum x' y = ∑ j : ι₂, heaviside (y j - x') := rfl

/-- `bmSingleRowSum` is Borel measurable in `x'`. -/
@[fun_prop]
theorem measurable_bmSingleRowSum (y : ι₂ → ℝ) : Measurable (fun x' : ℝ ↦ bmSingleRowSum x' y) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦
    measurable_heaviside.comp (measurable_const.sub measurable_id)

/-- `bmSingleRowSum x' y` lies in `[0, card ι₂]`. -/
theorem bmSingleRowSum_mem_Icc (x' : ℝ) (y : ι₂ → ℝ) :
    bmSingleRowSum x' y ∈ Set.Icc 0 (Fintype.card ι₂ : ℝ) := by
  refine ⟨Finset.sum_nonneg fun j _ ↦ heaviside_nonneg _, ?_⟩
  calc bmSingleRowSum x' y ≤ ∑ _j : ι₂, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ heaviside_le_one _
    _ = (Fintype.card ι₂ : ℝ) := by simp

/-- Column sum $c'(x, y') = \sum_i H(y' - x_i)$ when a new observation $y'$ is evaluated against
fixed $x$ (`main.tex`, lines 296, 305). -/
noncomputable def bmSingleColSum (x : ι₁ → ℝ) (y' : ℝ) : ℝ :=
  ∑ i : ι₁, heaviside (y' - x i)

/-- Unfolding formula for `bmSingleColSum`. -/
theorem bmSingleColSum_def (x : ι₁ → ℝ) (y' : ℝ) :
    bmSingleColSum x y' = ∑ i : ι₁, heaviside (y' - x i) := rfl

/-- `bmSingleColSum` is Borel measurable in `y'`. -/
@[fun_prop]
theorem measurable_bmSingleColSum (x : ι₁ → ℝ) : Measurable (fun y' : ℝ ↦ bmSingleColSum x y') :=
  Finset.measurable_sum Finset.univ fun _ _ ↦
    measurable_heaviside.comp (measurable_id.sub measurable_const)

/-- `bmSingleColSum x y'` lies in `[0, card ι₁]`. -/
theorem bmSingleColSum_mem_Icc (x : ι₁ → ℝ) (y' : ℝ) :
    bmSingleColSum x y' ∈ Set.Icc 0 (Fintype.card ι₁ : ℝ) := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ heaviside_nonneg _, ?_⟩
  calc bmSingleColSum x y' ≤ ∑ _i : ι₁, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ heaviside_le_one _
    _ = (Fintype.card ι₁ : ℝ) := by simp

/-- Updating $x_i \mapsto x'$ changes only row $i$ of `bmMatrix x y` (`main.tex`, line 296), so
$\hat{\theta}(x[i \mapsto x'], y) = \hat{\theta}(x, y) + (r'(x', y) - r_i(x, y)) / (nm)$. -/
theorem sampleStochasticSuperiority_update_left [DecidableEq ι₁] [Nonempty ι₁] [Nonempty ι₂]
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) (x' : ℝ) :
    sampleStochasticSuperiority (Function.update x i x') y =
      sampleStochasticSuperiority x y +
        (bmSingleRowSum x' y - bmRowSum x y i) /
          ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) := by
  have hn : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_upd :
      (∑ k : ι₁, ∑ j : ι₂, heaviside (y j - Function.update x i x' k)) =
        (∑ k : ι₁, ∑ j : ι₂, heaviside (y j - x k)) +
          (bmSingleRowSum x' y - bmRowSum x y i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ ∑ j : ι₂, heaviside (y j - x k))
        (Finset.mem_univ i)]
    have herase :
        (∑ k ∈ Finset.univ.erase i, ∑ j : ι₂, heaviside (y j - Function.update x i x' k)) =
          ∑ k ∈ Finset.univ.erase i, ∑ j : ι₂, heaviside (y j - x k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [Function.update_self, herase, ← bmSingleRowSum_def, bmRowSum_def]
    simp_rw [bmMatrix_def]
    ring
  rw [sampleStochasticSuperiority_def, sampleStochasticSuperiority_def, hsum_upd, add_div]

/-- Updating $y_j \mapsto y'$ changes only column $j$ of `bmMatrix x y` (`main.tex`, line 296), so
$\hat{\theta}(x, y[j \mapsto y']) = \hat{\theta}(x, y) + (c'(x, y') - c_j(x, y)) / (nm)$. -/
theorem sampleStochasticSuperiority_update_right [DecidableEq ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) (y' : ℝ) :
    sampleStochasticSuperiority x (Function.update y j y') =
      sampleStochasticSuperiority x y +
        (bmSingleColSum x y' - bmColSum x y j) /
          ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) := by
  have hn : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_upd :
      (∑ i : ι₁, ∑ k : ι₂, heaviside (Function.update y j y' k - x i)) =
        (∑ i : ι₁, ∑ k : ι₂, heaviside (y k - x i)) +
          (bmSingleColSum x y' - bmColSum x y j) := by
    rw [Finset.sum_comm,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      Finset.sum_comm (s := Finset.univ (α := ι₁)),
      ← Finset.add_sum_erase Finset.univ (fun k : ι₂ ↦ ∑ i : ι₁, heaviside (y k - x i))
        (Finset.mem_univ j)]
    have herase :
        (∑ k ∈ Finset.univ.erase j, ∑ i : ι₁, heaviside (Function.update y j y' k - x i)) =
          ∑ k ∈ Finset.univ.erase j, ∑ i : ι₁, heaviside (y k - x i) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [Function.update_self, herase, ← bmSingleColSum_def, bmColSum_def]
    simp_rw [bmMatrix_def]
    ring
  rw [sampleStochasticSuperiority_def, sampleStochasticSuperiority_def, hsum_upd, add_div]

/-- **Exact Two-Sample Local Linear Approximation Variance of $\hat{\theta}$**
(`main.tex`, lines 314–317): for nonempty samples $x, y$ of sizes $n, m \ge 1$ and arbitrary
Borel probability laws $F_x, F_y$ on $\mathbb{R}$,
$\mathrm{localLinearVar}_2((F_x), (F_y), \hat{\theta}, x, y) =
(n\,\mathrm{Var}_{X' \sim F_x}(r'(X', y)) + m\,\mathrm{Var}_{Y' \sim F_y}(c'(x, Y'))) / (n^2 m^2)$.
-/
theorem localLinearVar₂_sampleStochasticSuperiority_eq [Nonempty ι₁] [Nonempty ι₂]
    (Fx Fy : Measure ℝ) [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy]
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    localLinearVar₂ (fun _ : ι₁ ↦ Fx) (fun _ : ι₂ ↦ Fy)
        (fun (x' : ι₁ → ℝ) (y' : ι₂ → ℝ) ↦ sampleStochasticSuperiority x' y') x y =
      ((Fintype.card ι₁ : ℝ) * Var[fun x' : ℝ ↦ bmSingleRowSum x' y; Fx] +
          (Fintype.card ι₂ : ℝ) * Var[fun y' : ℝ ↦ bmSingleColSum x y'; Fy]) /
        (((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) ^ 2) := by
  classical
  set n : ℝ := (Fintype.card ι₁ : ℝ)
  set m : ℝ := (Fintype.card ι₂ : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow_meas : AEStronglyMeasurable (fun x' : ℝ ↦ bmSingleRowSum x' y) Fx :=
    (measurable_bmSingleRowSum y).aestronglyMeasurable
  have hcol_meas : AEStronglyMeasurable (fun y' : ℝ ↦ bmSingleColSum x y') Fy :=
    (measurable_bmSingleColSum x).aestronglyMeasurable
  have hleft : ∀ i : ι₁,
      Var[fun x' : ℝ ↦ sampleStochasticSuperiority (Function.update x i x') y; Fx] =
        Var[fun x' : ℝ ↦ bmSingleRowSum x' y; Fx] / (n * m) ^ 2 := fun i ↦ by
    have hfn : (fun x' : ℝ ↦ sampleStochasticSuperiority (Function.update x i x') y) =
        fun x' : ℝ ↦ (n * m)⁻¹ * bmSingleRowSum x' y +
          (sampleStochasticSuperiority x y - bmRowSum x y i / (n * m)) := by
      ext x'
      rw [sampleStochasticSuperiority_update_left]
      change sampleStochasticSuperiority x y + (bmSingleRowSum x' y - bmRowSum x y i) / (n * m) = _
      ring
    rw [hfn, variance_add_const (hrow_meas.const_mul _), variance_const_mul, inv_pow,
      inv_mul_eq_div]
  have hright : ∀ j : ι₂,
      Var[fun y' : ℝ ↦ sampleStochasticSuperiority x (Function.update y j y'); Fy] =
        Var[fun y' : ℝ ↦ bmSingleColSum x y'; Fy] / (n * m) ^ 2 := fun j ↦ by
    have hfn : (fun y' : ℝ ↦ sampleStochasticSuperiority x (Function.update y j y')) =
        fun y' : ℝ ↦ (n * m)⁻¹ * bmSingleColSum x y' +
          (sampleStochasticSuperiority x y - bmColSum x y j / (n * m)) := by
      ext y'
      rw [sampleStochasticSuperiority_update_right]
      change sampleStochasticSuperiority x y + (bmSingleColSum x y' - bmColSum x y j) / (n * m) = _
      ring
    rw [hfn, variance_add_const (hcol_meas.const_mul _), variance_const_mul, inv_pow,
      inv_mul_eq_div]
  rw [localLinearVar₂_def]
  simp_rw [hleft, hright, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change n * (Var[fun x' : ℝ ↦ bmSingleRowSum x' y; Fx] / (n * m) ^ 2) +
      m * (Var[fun y' : ℝ ↦ bmSingleColSum x y'; Fy] / (n * m) ^ 2) = _
  ring

end SingleResamplingLLA

/-! ### 4. Equivalence of rank-free matrix estimators with the Brunner–Munzel test -/

section MatrixBrunnerMunzelEquivalence

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Matrix-based first-group row-sum sample variance $s_x^2 = (n - 1)^{-1} \sum_i (r_i - \bar{r})^2$
(, line 319). -/
noncomputable def bmMatrixVarX (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (((Fintype.card ι₁ : ℝ) - 1)⁻¹) * ∑ i : ι₁, (bmRowSum x y i - bmRowMean x y) ^ 2

/-- Unfolding formula for `bmMatrixVarX`. -/
theorem bmMatrixVarX_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmMatrixVarX x y =
      (((Fintype.card ι₁ : ℝ) - 1)⁻¹) * ∑ i : ι₁, (bmRowSum x y i - bmRowMean x y) ^ 2 := rfl

/-- Matrix-based second-group column-sum sample variance
$s_y^2 = (m - 1)^{-1} \sum_j (c_j - \bar{c})^2$ (, line 320). -/
noncomputable def bmMatrixVarY (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (((Fintype.card ι₂ : ℝ) - 1)⁻¹) * ∑ j : ι₂, (bmColSum x y j - bmColMean x y) ^ 2

/-- Unfolding formula for `bmMatrixVarY`. -/
theorem bmMatrixVarY_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmMatrixVarY x y =
      (((Fintype.card ι₂ : ℝ) - 1)⁻¹) * ∑ j : ι₂, (bmColSum x y j - bmColMean x y) ^ 2 := rfl

/-- Rank-free matrix-based Brunner–Munzel variance estimator
$s^2 = (n s_x^2 + m s_y^2) / (n^2 m^2)$ (, line 318). -/
noncomputable def bmMatrixVar (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  ((Fintype.card ι₁ : ℝ) * bmMatrixVarX x y + (Fintype.card ι₂ : ℝ) * bmMatrixVarY x y) /
    (((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) ^ 2)

/-- Unfolding formula for `bmMatrixVar`. -/
theorem bmMatrixVar_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmMatrixVar x y =
      ((Fintype.card ι₁ : ℝ) * bmMatrixVarX x y + (Fintype.card ι₂ : ℝ) * bmMatrixVarY x y) /
        (((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) ^ 2) := rfl

/-- Rank-free matrix-based Brunner–Munzel test statistic $W = (\hat{\theta} - 1/2) / \sqrt{s^2}$
(`main.tex`, line 326). -/
noncomputable def bmMatrixStat (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (sampleStochasticSuperiority x y - 1 / 2) / √(bmMatrixVar x y)

/-- Unfolding formula for `bmMatrixStat`. -/
theorem bmMatrixStat_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmMatrixStat x y = (sampleStochasticSuperiority x y - 1 / 2) / √(bmMatrixVar x y) := rfl

/-- **Exact equivalence of `bmMatrixVarX` and rank-based `bmVarX`** (`main.tex`, line 322). -/
theorem bmMatrixVarX_eq_bmVarX (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmMatrixVarX x y = bmVarX x y := by
  rcases isEmpty_or_nonempty ι₁ with h1 | h1
  · simp [bmMatrixVarX_def, bmVarX_def]
  · rw [bmMatrixVarX_def, bmRowMean_def]
    simp_rw [div_eq_inv_mul]
    rw [← besselSampleVar_def, bmVarX_eq_besselSampleVar,
      besselSampleVar_def, besselSampleVar_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : bmRowSum x y i =
        (Fintype.card ι₂ : ℝ) - (pooledRankLeft x y i - midrank x i) :=
      bmRowSum_eq_card_sub_pooledRankLeft_sub_midrank x y i
    have hmean :
        ((Fintype.card ι₁ : ℝ)⁻¹) * ∑ k : ι₁, bmRowSum x y k =
          (Fintype.card ι₂ : ℝ) -
            ((Fintype.card ι₁ : ℝ)⁻¹) * ∑ k : ι₁, (pooledRankLeft x y k - midrank x k) := by
      have hn : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp_rw [bmRowSum_eq_card_sub_pooledRankLeft_sub_midrank]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    rw [hrow, hmean]
    ring

/-- **Exact equivalence of `bmMatrixVarY` and rank-based `bmVarY`** (`main.tex`, line 322). -/
theorem bmMatrixVarY_eq_bmVarY (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmMatrixVarY x y = bmVarY x y := by
  rw [bmMatrixVarY_def, bmColMean_def]
  simp_rw [div_eq_inv_mul]
  rw [← besselSampleVar_def, bmVarY_eq_besselSampleVar]
  congr 1; ext j
  exact bmColSum_eq_pooledRankRight_sub_midrank x y j

/-- **Exact equivalence of rank-free `bmMatrixVar` and rank-based `bmVar`** (`main.tex`, line
322). -/
theorem bmMatrixVar_eq_bmVar (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmMatrixVar x y = bmVar x y := by
  rcases isEmpty_or_nonempty ι₁ with h1 | h1
  · simp [bmMatrixVar_def, bmVar_def]
  · rcases isEmpty_or_nonempty ι₂ with h2 | h2
    · simp [bmMatrixVar_def, bmVar_def]
    · have hn : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hm : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [bmMatrixVar_def, bmMatrixVarX_eq_bmVarX, bmMatrixVarY_eq_bmVarY, bmVar_def]
      field_simp [hn, hm]

/-- **Exact equivalence of rank-free `bmMatrixStat` (`main.tex`, line 326) and rank-based
`bmStat`** (`main.tex`, line 328). -/
theorem bmMatrixStat_eq_bmStat (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmMatrixStat x y = bmStat x y := by
  rw [bmMatrixStat_def, bmMatrixVar_eq_bmVar, bmStat_def]

end MatrixBrunnerMunzelEquivalence

end Papers.arxiv_2609_19986
