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

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_19986.StochasticSuperiority
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Midranks, Pooled Ranks, and Mann–Whitney Variance Calibration

Formalizes the rank-based foundations and Mann–Whitney $U$-test variance analysis in Section 2
("The Brunner-Munzel test", `main.tex`, lines 102–150) of Makito Oku, *Revisiting the
Brunner-Munzel test from the viewpoint of local linear approximation* (`arXiv:2609.19986`):

1. **General 1-based midranks and pooled ranks** (`Papers.arxiv_2609_19986.midrank`,
   `Papers.arxiv_2609_19986.pooledSample`, `Papers.arxiv_2609_19986.pooledRankLeft`,
   `Papers.arxiv_2609_19986.pooledRankRight`): tie-adjusted 1-based midranks via `heaviside`,
   exact in-group and pooled rank-sum identities $n(n+1)/2$, $m(m+1)/2$, and $N(N+1)/2$,
   pooled-minus-in-group rank-difference identities $\sum_i H(y_j - x_i) = R_j^y - r_j^y$ (holding
   unconditionally with ties), concrete 8-observation witness (`fig6X`, `fig6Y`), and the rank-mean
   identity $\hat{\theta} = (\bar{R}_y - \bar{R}_x)/N + 1/2$.
2. **Mann–Whitney $U$-statistic, without-replacement null variance, and unequal-shape breakdown**:
   exact finite-population sampling-without-replacement variance $\mathrm{Var}(R_y) = nm(N+1)/12$
   under `uniformOn (Finset.univ.powersetCard m)` on `Fin N`, together with the concrete
   unequal-scale uniform counterexample $X \sim \mathrm{Unif}(-1, 1)$ versus
   $Y \sim \mathrm{Unif}(-100, 100)$ ($\mathbb{P}(R_1^x = 2) = 29999 / 60000 > 1/3$ for $n = 1,
   m = 2$, and exact $\mathrm{Var}(\hat{\theta}) = (1/4 + (m-1)/120000 + 149(n-1)/600)/(nm)$
   disagreeing with $(n+m+1)/(12nm)$ in opposite directions at $(10, 10)$ and $(10, 100)$).

## Main declarations

- `Papers.arxiv_2609_19986.midrank`, `Papers.arxiv_2609_19986.sum_midrank`,
  `Papers.arxiv_2609_19986.pooledSample`, `Papers.arxiv_2609_19986.pooledRankLeft`,
  `Papers.arxiv_2609_19986.pooledRankRight`,
  `Papers.arxiv_2609_19986.sum_pooledRankLeft_add_pooledRankRight`,
  `Papers.arxiv_2609_19986.sum_heaviside_sub_eq_pooledRankRight_sub_midrank`,
  `Papers.arxiv_2609_19986.sum_heaviside_sub_eq_midrank_sub_pooledRankLeft`.
- `Papers.arxiv_2609_19986.pooledRankSumLeft`,
  `Papers.arxiv_2609_19986.pooledRankSumRight`,
  `Papers.arxiv_2609_19986.pooledRankMeanLeft`,
  `Papers.arxiv_2609_19986.pooledRankMeanRight`,
  `Papers.arxiv_2609_19986.sampleStochasticSuperiority_eq_pooledRankMean_sub_div_add_half`.
- `Papers.arxiv_2609_19986.mannWhitneyU`,
  `Papers.arxiv_2609_19986.mannWhitneyU_eq_pooledRankSumRight_sub`,
  `Papers.arxiv_2609_19986.variance_sum_OneBasedRank_powersetCard`,
  `Papers.arxiv_2609_19986.measureReal_pooledRankLeft_uniform_one_hundred`,
  `Papers.arxiv_2609_19986.variance_sampleStochasticSuperiority_uniform_one_hundred`,
  `Papers.arxiv_2609_19986.variance_uniform_one_hundred_gt_mannWhitney_ten_ten`,
  `Papers.arxiv_2609_19986.variance_uniform_one_hundred_lt_mannWhitney_ten_hundred`.

## Source correspondence

Anchored to `arXiv:2609.19986`, Section 2 (`main.tex`, lines 102–150):
- Lines 102–111: `midrank`, `sum_midrank`, `pooledSample`, `pooledRankLeft`, `pooledRankRight`,
  `sum_pooledRankLeft_add_pooledRankRight`, `pooledRankSumLeft`, `pooledRankSumRight`,
  `pooledRankMeanLeft`, `pooledRankMeanRight`.
- Lines 113–131, , , :
  `sum_heaviside_sub_eq_pooledRankRight_sub_midrank`, `fig6X`, `fig6Y`, `fig6_rank_differences`,
  `sampleStochasticSuperiority_eq_pooledRankMean_sub_div_add_half`.
- Lines 133–136: `mannWhitneyU`, `mannWhitneyU_eq_pooledRankSumRight_sub`,
  `variance_sum_OneBasedRank_powersetCard`, `measureReal_pooledRankLeft_uniform_one_hundred`,
  `variance_sampleStochasticSuperiority_uniform_one_hundred`,
  `variance_uniform_one_hundred_gt_mannWhitney_ten_ten`,
  `variance_uniform_one_hundred_lt_mannWhitney_ten_hundred`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Finset Set TauCeti ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_19986

/-! ### 1. General 1-based midranks, pooled ranks, and rank-difference identities -/

section PooledSampleDefs

variable {ι₁ ι₂ : Type*}

/-- Pooled two-sample observation vector `Sum.elim x y : ι₁ ⊕ ι₂ → ℝ`. -/
def pooledSample (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ι₁ ⊕ ι₂ → ℝ := Sum.elim x y

/-- Unfolding formula for `pooledSample`. -/
theorem pooledSample_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) : pooledSample x y = Sum.elim x y := rfl

@[simp, grind =]
theorem pooledSample_inl (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) :
    pooledSample x y (Sum.inl i) = x i := rfl

@[simp, grind =]
theorem pooledSample_inr (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) :
    pooledSample x y (Sum.inr j) = y j := rfl

end PooledSampleDefs

section SingleSampleMidranks

variable {ι : Type*} [Fintype ι]

/-- The 1-based tie-adjusted midrank of coordinate `i` within a finite sample `z : ι → ℝ`, defined
as `1 / 2 + ∑ k : ι, heaviside (z i - z k)`. -/
noncomputable def midrank (z : ι → ℝ) (i : ι) : ℝ :=
  1 / 2 + ∑ k : ι, heaviside (z i - z k)

/-- Unfolding formula for `midrank`. -/
theorem midrank_def (z : ι → ℝ) (i : ι) :
    midrank z i = 1 / 2 + ∑ k : ι, heaviside (z i - z k) := rfl

/-- Explicit strict-less-than plus half-tie-count representation of `midrank`. -/
theorem midrank_eq_one_add_card_lt_add_half_tie [DecidableEq ι] (z : ι → ℝ) (i : ι) :
    midrank z i =
      1 + ((Finset.univ.filter fun k : ι ↦ z k < z i).card : ℝ) +
        (1 / 2 : ℝ) * ((Finset.univ.filter fun k : ι ↦ k ≠ i ∧ z k = z i).card : ℝ) := by
  have hsplit : ∑ k : ι, heaviside (z i - z k) =
      heaviside (z i - z i) + ∑ k ∈ Finset.univ.erase i, heaviside (z i - z k) :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ heaviside (z i - z k)) (Finset.mem_univ i)).symm
  rw [midrank_def, hsplit, sub_self, heaviside_zero]
  have herase : ∑ k ∈ Finset.univ.erase i, heaviside (z i - z k) =
      ((Finset.univ.filter fun k : ι ↦ z k < z i).card : ℝ) +
        (1 / 2 : ℝ) * ((Finset.univ.filter fun k : ι ↦ k ≠ i ∧ z k = z i).card : ℝ) := by
    have hlt : Finset.univ.filter (fun k : ι ↦ z k < z i) =
        (Finset.univ.erase i).filter (fun k : ι ↦ z k < z i) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h ↦ ⟨fun hki ↦ ne_of_lt h (congrArg z hki), h⟩, fun h ↦ h.2⟩
    have htie : Finset.univ.filter (fun k : ι ↦ k ≠ i ∧ z k = z i) =
        (Finset.univ.erase i).filter (fun k : ι ↦ z k = z i) := by
      ext k; simp [Finset.mem_erase]
    rw [hlt, htie, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy (z k) (z i) with h | h | h
    · rw [heaviside_of_pos (sub_pos.mpr h), ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (ne_of_lt h)]; norm_num
    · rw [h, sub_self, heaviside_zero, ite_eq_right_iff.mpr fun hc ↦ absurd hc (lt_irrefl _),
        ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]; norm_num
    · rw [heaviside_of_neg (sub_neg.mpr h),
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt.mpr h.le),
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (ne_of_gt h)]; norm_num
  linarith

/-- Every midrank is at least `1` (since term `k = i` contributes `1 / 2` to `1 / 2 + ∑_k`). -/
theorem one_le_midrank (z : ι → ℝ) (i : ι) : 1 ≤ midrank z i := by
  classical
  rw [midrank_eq_one_add_card_lt_add_half_tie]
  have h1 : (0 : ℝ) ≤ (Finset.univ.filter fun k : ι ↦ z k < z i).card := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (Finset.univ.filter fun k : ι ↦ k ≠ i ∧ z k = z i).card := Nat.cast_nonneg _
  linarith

/-- Every midrank is bounded above by `Fintype.card ι`. -/
theorem midrank_le_card (z : ι → ℝ) (i : ι) : midrank z i ≤ Fintype.card ι := by
  classical
  have hsplit : ∑ k : ι, heaviside (z i - z k) =
      heaviside (z i - z i) + ∑ k ∈ Finset.univ.erase i, heaviside (z i - z k) :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ heaviside (z i - z k)) (Finset.mem_univ i)).symm
  have hbound : ∑ k ∈ Finset.univ.erase i, heaviside (z i - z k) ≤
      ((Finset.univ.erase i).card : ℝ) := by
    calc ∑ k ∈ Finset.univ.erase i, heaviside (z i - z k)
        ≤ ∑ _ ∈ Finset.univ.erase i, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ heaviside_le_one _
      _ = ((Finset.univ.erase i).card : ℝ) := by simp
  have hcard : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_sub hpos,
      Nat.cast_one]
  rw [midrank_def, hsplit, sub_self, heaviside_zero]
  linarith

/-- Strictly increasing transformations leave `midrank` unchanged. -/
theorem midrank_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (z : ι → ℝ) (i : ι) :
    midrank (f ∘ z) i = midrank z i := by
  simp only [midrank_def, Function.comp_apply, heaviside_sub_eq_rocIndicator,
    rocIndicator_comp_strictMono hf]

/-- **Midrank Sum Identity**: the sum of all midranks of `z : ι → ℝ` equals `n (n + 1) / 2` where
`n = Fintype.card ι`, regardless of ties. -/
theorem sum_midrank (z : ι → ℝ) :
    ∑ i : ι, midrank z i = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 := by
  have hpair : ∑ i : ι, ∑ k : ι, heaviside (z i - z k) =
      (Fintype.card ι : ℝ) ^ 2 / 2 := by
    have hswap : ∑ i : ι, ∑ k : ι, heaviside (z i - z k) =
        ∑ i : ι, ∑ k : ι, heaviside (z k - z i) := Finset.sum_comm
    have hadd : (∑ i : ι, ∑ k : ι, heaviside (z i - z k)) +
        (∑ i : ι, ∑ k : ι, heaviside (z k - z i)) = (Fintype.card ι : ℝ) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ i : ι, (∑ k : ι, heaviside (z i - z k)) + (∑ k : ι, heaviside (z k - z i)) =
          Fintype.card ι := fun i ↦ by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ k : ι, heaviside (z i - z k) + heaviside (z k - z i) = 1 := fun k ↦ by
          simpa [neg_sub] using heaviside_add_neg (z i - z k)
        simp_rw [h1]
        simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    linarith
  simp only [midrank_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hpair]
  ring

/-- The average midrank of a nonempty finite sample `z : ι → ℝ` equals `(n + 1) / 2`. -/
theorem mean_midrank [Nonempty ι] (z : ι → ℝ) :
    (∑ i : ι, midrank z i) / (Fintype.card ι : ℝ) = ((Fintype.card ι : ℝ) + 1) / 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_midrank]
  field_simp [hn]

end SingleSampleMidranks

section TwoSamplePooledRanks

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Pooled midrank $R_i^x$ of observation $x_i$ within the combined sample $(x, y)$. -/
noncomputable def pooledRankLeft (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) : ℝ :=
  midrank (pooledSample x y) (Sum.inl i)

/-- Unfolding formula for `pooledRankLeft`. -/
theorem pooledRankLeft_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) :
    pooledRankLeft x y i = midrank (pooledSample x y) (Sum.inl i) := rfl

/-- Pooled midrank $R_j^y$ of observation $y_j$ within the combined sample $(x, y)$. -/
noncomputable def pooledRankRight (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) : ℝ :=
  midrank (pooledSample x y) (Sum.inr j)

/-- Unfolding formula for `pooledRankRight`. -/
theorem pooledRankRight_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) :
    pooledRankRight x y j = midrank (pooledSample x y) (Sum.inr j) := rfl

/-- **Pooled Rank Sum Identity**: $\sum_i R_i^x + \sum_j R_j^y = N(N + 1)/2$ with $N = n + m$. -/
theorem sum_pooledRankLeft_add_pooledRankRight (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    (∑ i : ι₁, pooledRankLeft x y i) + (∑ j : ι₂, pooledRankRight x y j) =
      ((Fintype.card ι₁ : ℝ) + (Fintype.card ι₂ : ℝ)) *
        (((Fintype.card ι₁ : ℝ) + (Fintype.card ι₂ : ℝ)) + 1) / 2 := by
  simp only [pooledRankLeft_def, pooledRankRight_def]
  rw [← Fintype.sum_sum_type, sum_midrank, Fintype.card_sum, Nat.cast_add]

/-- **Right Rank-Difference Identity**: for every $j$, including in the
presence of arbitrary within-group and cross-group ties,
$\sum_{i} H(y_j - x_i) = R_j^y - r_j^y$. -/
theorem sum_heaviside_sub_eq_pooledRankRight_sub_midrank (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) :
    ∑ i : ι₁, heaviside (y j - x i) = pooledRankRight x y j - midrank y j := by
  rw [pooledRankRight_def, midrank_def, midrank_def, Fintype.sum_sum_type]
  simp only [pooledSample_inr, pooledSample_inl]
  ring

/-- **Left Rank-Difference Identity**: symmetrically, for every $i$,
$\sum_{j} H(x_i - y_j) = R_i^x - r_i^x$, and equivalently
$\sum_{j} H(y_j - x_i) = m - (R_i^x - r_i^x)$. -/
theorem sum_heaviside_sub_eq_midrank_sub_pooledRankLeft (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) :
    (∑ j : ι₂, heaviside (x i - y j) = pooledRankLeft x y i - midrank x i) ∧
    (∑ j : ι₂, heaviside (y j - x i) =
      (Fintype.card ι₂ : ℝ) - (pooledRankLeft x y i - midrank x i)) := by
  have h1 : ∑ j : ι₂, heaviside (x i - y j) = pooledRankLeft x y i - midrank x i := by
    rw [pooledRankLeft_def, midrank_def, midrank_def, Fintype.sum_sum_type]
    simp only [pooledSample_inl, pooledSample_inr]
    ring
  refine ⟨h1, ?_⟩
  have hsum : (∑ j : ι₂, heaviside (y j - x i)) + (∑ j : ι₂, heaviside (x i - y j)) =
      Fintype.card ι₂ := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j : ι₂, heaviside (y j - x i) + heaviside (x i - y j) = 1 := fun j ↦ by
      simpa [neg_sub] using heaviside_add_neg (y j - x i)
    simp_rw [hterm]
    simp
  linarith

/-- Sum of pooled ranks $R_x = \sum_i R_i^x$ for the first sample. -/
noncomputable def pooledRankSumLeft (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  ∑ i : ι₁, pooledRankLeft x y i

/-- Unfolding formula for `pooledRankSumLeft`. -/
theorem pooledRankSumLeft_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    pooledRankSumLeft x y = ∑ i : ι₁, pooledRankLeft x y i := rfl

/-- Sum of pooled ranks $R_y = \sum_j R_j^y$ for the second sample. -/
noncomputable def pooledRankSumRight (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  ∑ j : ι₂, pooledRankRight x y j

/-- Unfolding formula for `pooledRankSumRight`. -/
theorem pooledRankSumRight_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    pooledRankSumRight x y = ∑ j : ι₂, pooledRankRight x y j := rfl

/-- Mean pooled rank $\bar{R}_x = R_x / n$ of the first sample. -/
noncomputable def pooledRankMeanLeft (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  pooledRankSumLeft x y / (Fintype.card ι₁ : ℝ)

/-- Unfolding formula for `pooledRankMeanLeft`. -/
theorem pooledRankMeanLeft_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    pooledRankMeanLeft x y = pooledRankSumLeft x y / (Fintype.card ι₁ : ℝ) := rfl

/-- Mean pooled rank $\bar{R}_y = R_y / m$ of the second sample. -/
noncomputable def pooledRankMeanRight (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  pooledRankSumRight x y / (Fintype.card ι₂ : ℝ)

/-- Unfolding formula for `pooledRankMeanRight`. -/
theorem pooledRankMeanRight_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    pooledRankMeanRight x y = pooledRankSumRight x y / (Fintype.card ι₂ : ℝ) := rfl

/-- **Rank-Sum Formula for $\hat{\theta}$**:
$\hat{\theta} = (R_y - m(m + 1)/2) / (nm)$. -/
theorem sampleStochasticSuperiority_eq_pooledRankSumRight_sub
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleStochasticSuperiority x y =
      (pooledRankSumRight x y - (Fintype.card ι₂ : ℝ) * ((Fintype.card ι₂ : ℝ) + 1) / 2) /
        ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) := by
  rw [sampleStochasticSuperiority_def, Finset.sum_comm]
  simp_rw [sum_heaviside_sub_eq_pooledRankRight_sub_midrank, Finset.sum_sub_distrib,
    ← pooledRankSumRight_def, sum_midrank]

/-- **Brunner–Munzel Pooled Rank-Mean Formula for $\hat{\theta}$** (,
algebraic chain in lines 138–149): for nonempty finite samples $x$ and $y$ of sizes $n, m \ge 1$
with $N = n + m$,
$\hat{\theta} = (\bar{R}_y - \bar{R}_x) / N + 1 / 2$. -/
theorem sampleStochasticSuperiority_eq_pooledRankMean_sub_div_add_half [Nonempty ι₁] [Nonempty ι₂]
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleStochasticSuperiority x y =
      (pooledRankMeanRight x y - pooledRankMeanLeft x y) /
          ((Fintype.card ι₁ : ℝ) + (Fintype.card ι₂ : ℝ)) +
        1 / 2 := by
  set n : ℝ := (Fintype.card ι₁ : ℝ)
  set m : ℝ := (Fintype.card ι₂ : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN : n + m ≠ 0 := by
    have hn0 : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hm0 : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have htot : pooledRankSumLeft x y + pooledRankSumRight x y = (n + m) * (n + m + 1) / 2 := by
    simpa only [pooledRankSumLeft_def, pooledRankSumRight_def, n, m] using
      sum_pooledRankLeft_add_pooledRankRight x y
  rw [sampleStochasticSuperiority_eq_pooledRankSumRight_sub, pooledRankMeanRight_def,
    pooledRankMeanLeft_def]
  change (pooledRankSumRight x y - m * (m + 1) / 2) / (n * m) =
    (pooledRankSumRight x y / m - pooledRankSumLeft x y / n) / (n + m) + 1 / 2
  field_simp [hn, hm, hN]
  linear_combination 2 * m * htot

end TwoSamplePooledRanks

/-! ### Concrete 8-observation rank-difference witness (Section 2, Figure 6) -/

section Fig6Example

/-- Five-observation first sample $x = (1, 2, 4, 5, 7)$ realizing the sorted pooled configuration
$x_1 < x_2 < y_1 < x_3 < x_4 < y_2 < x_5 < y_3$ of Figure 6 (`main.tex`, line 124). -/
def fig6X : Fin 5 → ℝ := ![1, 2, 4, 5, 7]

/-- Three-observation second sample $y = (3, 6, 8)$ realizing Figure 6 (`main.tex`, line 124). -/
def fig6Y : Fin 3 → ℝ := ![3, 6, 8]

/-- Exact verification of all pooled ranks, in-group ranks, and rank differences on `fig6X`,
`fig6Y`: $R^y = (3, 6, 8)$, $r^y = (1, 2, 3)$, $R^y - r^y = (2, 4, 5)$, and $\hat{\theta} =
11 / 15$. -/
theorem fig6_rank_differences :
    pooledRankRight fig6X fig6Y 0 = 3 ∧
    midrank fig6Y 0 = 1 ∧
    pooledRankRight fig6X fig6Y 0 - midrank fig6Y 0 = 2 ∧
    pooledRankRight fig6X fig6Y 1 = 6 ∧
    midrank fig6Y 1 = 2 ∧
    pooledRankRight fig6X fig6Y 1 - midrank fig6Y 1 = 4 ∧
    pooledRankRight fig6X fig6Y 2 = 8 ∧
    midrank fig6Y 2 = 3 ∧
    pooledRankRight fig6X fig6Y 2 - midrank fig6Y 2 = 5 ∧
    sampleStochasticSuperiority fig6X fig6Y = 11 / 15 := by
  simp only [pooledRankRight_def, midrank_def, sampleStochasticSuperiority_def,
    Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_three, pooledSample_inr,
    pooledSample_inl, fig6X, fig6Y, Fintype.card_fin]
  norm_num [heaviside_def]

end Fig6Example

/-! ### 2. Mann–Whitney $U$-statistic, null rank-sum variance, and unequal-shape breakdown -/

section MannWhitneyCalibration

/-- Mann–Whitney $U$-statistic $U = nm\hat{\theta} = \sum_i \sum_j H(y_j - x_i)$. -/
noncomputable def mannWhitneyU {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  ∑ i : ι₁, ∑ j : ι₂, heaviside (y j - x i)

/-- Unfolding formula for `mannWhitneyU`. -/
theorem mannWhitneyU_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    mannWhitneyU x y = ∑ i : ι₁, ∑ j : ι₂, heaviside (y j - x i) := rfl

/-- Relationship $U = nm\hat{\theta}$ and rank-sum representation $U = R_y - m(m + 1)/2$
(`main.tex`, line 133). -/
theorem mannWhitneyU_eq_pooledRankSumRight_sub {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    mannWhitneyU x y =
        (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * sampleStochasticSuperiority x y ∧
      mannWhitneyU x y =
        pooledRankSumRight x y - (Fintype.card ι₂ : ℝ) * ((Fintype.card ι₂ : ℝ) + 1) / 2 := by
  refine ⟨?_, ?_⟩
  · by_cases h : Fintype.card ι₁ = 0 ∨ Fintype.card ι₂ = 0
    · rcases h with h1 | h2
      · have : IsEmpty ι₁ := Fintype.card_eq_zero_iff.mp h1
        simp [mannWhitneyU_def]
      · have : IsEmpty ι₂ := Fintype.card_eq_zero_iff.mp h2
        simp [mannWhitneyU_def]
    · push Not at h
      have hne : ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr h.1) (Nat.cast_ne_zero.mpr h.2)
      rw [mannWhitneyU_def, sampleStochasticSuperiority_def, mul_div_cancel₀ _ hne]
  · rw [mannWhitneyU_def, Finset.sum_comm]
    simp_rw [sum_heaviside_sub_eq_pooledRankRight_sub_midrank, Finset.sum_sub_distrib,
      ← pooledRankSumRight_def, sum_midrank]

private lemma sum_fin_oneBased {N : ℕ} :
    (∑ i : Fin N, ((i : ℕ) + 1 : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private lemma sum_fin_oneBased_sq {N : ℕ} :
    (∑ i : Fin N, ((i : ℕ) + 1 : ℝ) ^ 2) =
      (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private lemma card_powersetCard_mem {N m : ℕ} (hm1 : 1 ≤ m) (i : Fin N) :
    ((Finset.univ : Finset (Fin N)).powersetCard m |>.filter (fun s ↦ i ∈ s)).card =
      (N - 1).choose (m - 1) := by
  have herase : ((Finset.univ.erase i : Finset (Fin N)).card) = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [← herase, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i hs.1.1,
      by rw [Finset.card_erase_of_mem hs.2, hs.1.2]⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_filter] at hs₁ hs₂
    rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, heq]
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    have hi_not : i ∉ t := fun hmem ↦ (Finset.mem_erase.mp (ht.1 hmem)).1 rfl
    refine ⟨insert i t, ?_, Finset.erase_insert hi_not⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hi_not, ht.2]; omega⟩,
      Finset.mem_insert_self i t⟩

private lemma card_powersetCard_mem_pair {N m : ℕ} (hm2 : 2 ≤ m)
    {i j : Fin N} (hij : i ≠ j) :
    ((Finset.univ : Finset (Fin N)).powersetCard m |>.filter (fun s ↦ i ∈ s ∧ j ∈ s)).card =
      (N - 2).choose (m - 2) := by
  have hj_mem : j ∈ (Finset.univ.erase i : Finset (Fin N)) :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have herase : (((Finset.univ.erase i).erase j : Finset (Fin N)).card) = N - 2 := by
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [← herase, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun s _ ↦ (s.erase i).erase j) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    have hj_s : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hs.2.2⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro k hk
      rw [Finset.mem_erase] at hk ⊢
      exact ⟨hk.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk.2).1, Finset.mem_univ k⟩⟩
    · rw [Finset.card_erase_of_mem hj_s, Finset.card_erase_of_mem hs.2.1, hs.1.2]
      omega
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_filter] at hs₁ hs₂
    have hj₁ : j ∈ s₁.erase i := Finset.mem_erase.mpr ⟨hij.symm, hs₁.2.2⟩
    have hj₂ : j ∈ s₂.erase i := Finset.mem_erase.mpr ⟨hij.symm, hs₂.2.2⟩
    have h1 : s₁.erase i = s₂.erase i := by
      rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, heq]
    rw [← Finset.insert_erase hs₁.2.1, ← Finset.insert_erase hs₂.2.1, h1]
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    have hj_not : j ∉ t := fun hmem ↦ (Finset.mem_erase.mp (ht.1 hmem)).1 rfl
    have hi_not : i ∉ t := fun hmem ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (ht.1 hmem)).2).1 rfl
    have hi_not_ins : i ∉ insert j t := by simp [hij, hi_not]
    refine ⟨insert i (insert j t), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self j t)⟩
      rw [Finset.card_insert_of_notMem hi_not_ins, Finset.card_insert_of_notMem hj_not, ht.2]
      omega
    · rw [Finset.erase_insert hi_not_ins, Finset.erase_insert hj_not]

/-- **Mann–Whitney Null Rank-Sum Variance under Sampling Without Replacement** (`main.tex`,
line 133): when an $m$-subset $S \subseteq \{1, \dots, N\}$ ($N = n + m$) is drawn uniformly
without replacement (`uniformOn ((Finset.univ : Finset (Fin (n + m))).powersetCard m)`), the
1-based rank sum $R_y(S) = \sum_{k \in S} (k + 1)$ has mean $m(N + 1)/2$ and variance
$nm(N + 1)/12$ (giving Mann–Whitney variance $(n + m + 1)/(12nm)$ for $\hat{\theta}$). -/
theorem variance_sum_OneBasedRank_powersetCard (n m : ℕ) :
    let Ω := Finset (Fin (n + m))
    let Sset : Finset Ω := (Finset.univ : Finset (Fin (n + m))).powersetCard m
    let P : Measure Ω := uniformOn (Sset : Set Ω)
    let Ry : Ω → ℝ := fun s ↦ ∑ k ∈ s, ((k : ℕ) + 1 : ℝ)
    ∫ s, Ry s ∂P = (m : ℝ) * ((n + m : ℝ) + 1) / 2 ∧
    Var[Ry; P] = (n : ℝ) * (m : ℝ) * ((n + m : ℝ) + 1) / 12 := by
  intro Ω Sset P Ry
  have hS_card : Sset.card = (n + m).choose m := by
    dsimp [Sset]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hch_pos : 0 < (n + m).choose m := Nat.choose_pos (Nat.le_add_left m n)
  have hS_pos : 0 < Sset.card := hS_card ▸ hch_pos
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn Sset.finite_toSet (Finset.coe_nonempty.mpr
      (Finset.card_pos.mp hS_pos))
  have hC_ne : ((n + m).choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hch_pos.ne'
  have hmean : ∫ s, Ry s ∂P = (m : ℝ) * (((n + m : ℕ) : ℝ) + 1) / 2 := by
    rw [Finset.integral_uniformOn_finset, hS_card, smul_eq_mul]
    by_cases hm0 : m = 0
    · subst hm0
      have hS0 : Sset = {∅} := Finset.powersetCard_zero _
      rw [hS0, Finset.sum_singleton]
      dsimp [Ry]
      rw [Finset.sum_empty]
      norm_num
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hswap : ∑ s ∈ Sset, Ry s =
          ∑ i : Fin (n + m), ((i : ℕ) + 1 : ℝ) * ((Sset.filter fun s ↦ i ∈ s).card : ℝ) := by
        simp only [Ry]
        have h1 : ∀ s ∈ Sset, (∑ k ∈ s, ((k : ℕ) + 1 : ℝ)) =
            ∑ k : Fin (n + m), if k ∈ s then ((k : ℕ) + 1 : ℝ) else 0 := fun s _ ↦ by
          rw [← Finset.sum_filter]
          congr 1; ext k; simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hswap]
      have hcard_i : ∀ i : Fin (n + m),
          ((Sset.filter fun s ↦ i ∈ s).card : ℝ) = ((n + m - 1).choose (m - 1) : ℝ) :=
        fun i ↦ by exact_mod_cast card_powersetCard_mem hm1 i
      simp_rw [hcard_i, ← Finset.sum_mul, sum_fin_oneBased]
      have hch : ((n + m : ℕ) : ℝ) * ((n + m - 1).choose (m - 1) : ℝ) =
          (m : ℝ) * ((n + m).choose m : ℝ) := by
        obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        obtain ⟨r, hr⟩ : ∃ r, n + m = r + 1 := ⟨n + m - 1, by omega⟩
        have hnat : (r + 1) * r.choose k = (k + 1) * (r + 1).choose (k + 1) := by
          simpa [mul_comm] using Nat.add_one_mul_choose_eq r k
        have h1 : n + m - 1 = r := by omega
        have h2 : m - 1 = k := by omega
        rw [h1, h2, hr, hk]
        exact_mod_cast hnat
      rw [show (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1) / 2) *
            ((n + m - 1).choose (m - 1) : ℝ) =
          (((n + m : ℕ) : ℝ) * ((n + m - 1).choose (m - 1) : ℝ)) *
            (((n + m : ℕ) : ℝ) + 1) / 2 by ring, hch]
      field_simp [hC_ne]
  refine ⟨by simpa [Nat.cast_add] using hmean, ?_⟩
  have hmeas : AEMeasurable Ry P := Finset.aemeasurable_uniformOn_finset Sset Ry
  have hLp : MemLp Ry 2 P := by
    refine MemLp.of_bound hmeas.aestronglyMeasurable (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1))
      (Eventually.of_forall fun s ↦ ?_)
    have hnn : 0 ≤ Ry s := Finset.sum_nonneg fun k _ ↦ by positivity
    rw [Real.norm_of_nonneg hnn]
    have hN_nn : (0 : ℝ) ≤ ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1) := by positivity
    calc Ry s ≤ ∑ k : Fin (n + m), ((k : ℕ) + 1 : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity
      _ = ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1) / 2 := sum_fin_oneBased
      _ ≤ ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1) := by linarith
  rw [variance_eq_sub hLp, Finset.integral_uniformOn_finset, hmean]
  simp only [Pi.pow_apply, hS_card, smul_eq_mul]
  rcases eq_or_ne m 0 with hm0 | hm0
  · subst hm0
    have hS0 : Sset = {∅} := Finset.powersetCard_zero _
    rw [hS0, Finset.sum_singleton]
    dsimp [Ry]
    rw [Finset.sum_empty]
    norm_num
  · rcases eq_or_ne m 1 with hm1_eq | hm1_ne
    · subst hm1_eq
      have hS1 : ∑ s ∈ Sset, Ry s ^ 2 = ∑ i : Fin (n + 1), ((i : ℕ) + 1 : ℝ) ^ 2 := by
        have hmap_eq : Sset = Finset.univ.map ⟨fun i : Fin (n + 1) ↦ ({i} : Finset (Fin (n + 1))),
            Finset.singleton_injective⟩ := by
          ext s
          change s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard 1 ↔ _
          rw [Finset.mem_powersetCard_univ, Finset.card_eq_one, Finset.mem_map]
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ i, rfl⟩
          · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
        rw [hmap_eq, Finset.sum_map]
        simp [Ry]
      rw [hS1, sum_fin_oneBased_sq]
      have hC1 : ((n + 1).choose 1 : ℝ) = (n : ℝ) + 1 := by simp [Nat.cast_add]
      have hN_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show ((n + 1).choose 1 : ℝ) = (n : ℝ) + 1 from hC1]
      field_simp [hN_ne]
      ring
    · have hm2 : 2 ≤ m := by omega
      have hm1 : 1 ≤ m := by omega
      have hmN : m ≤ n + m := Nat.le_add_left m n
      have hN2 : 2 ≤ n + m := le_trans hm2 hmN
      have hexpand : ∑ s ∈ Sset, Ry s ^ 2 =
          ((n + m - 1).choose (m - 1) : ℝ) * (∑ i : Fin (n + m), ((i : ℕ) + 1 : ℝ) ^ 2) +
            ((n + m - 2).choose (m - 2) : ℝ) *
              ((∑ i : Fin (n + m), ((i : ℕ) + 1 : ℝ)) *
                  (∑ i : Fin (n + m), ((i : ℕ) + 1 : ℝ)) -
                ∑ i : Fin (n + m), ((i : ℕ) + 1 : ℝ) ^ 2) := by
        have hsq : ∀ s ∈ Sset, Ry s ^ 2 =
            ∑ i : Fin (n + m), ∑ j : Fin (n + m),
              if i ∈ s ∧ j ∈ s then ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) else 0 := fun s _ ↦ by
          have h1 : Ry s = ∑ i : Fin (n + m), if i ∈ s then ((i : ℕ) + 1 : ℝ) else 0 := by
            simp only [Ry, ← Finset.sum_filter]
            congr 1; ext i; simp
          rw [h1, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj]
        rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Sset)]
        have hinner : ∀ i j : Fin (n + m),
            (∑ s ∈ Sset, if i ∈ s ∧ j ∈ s then ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) else 0) =
              ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) *
                ((Sset.filter fun s ↦ i ∈ s ∧ j ∈ s).card : ℝ) := fun i j ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        simp_rw [hinner]
        have hrow : ∀ i : Fin (n + m),
            (∑ j : Fin (n + m), ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) *
                ((Sset.filter fun s ↦ i ∈ s ∧ j ∈ s).card : ℝ)) =
              ((n + m - 1).choose (m - 1) : ℝ) * ((i : ℕ) + 1 : ℝ) ^ 2 +
                ((n + m - 2).choose (m - 2) : ℝ) *
                  (((i : ℕ) + 1 : ℝ) * (∑ j : Fin (n + m), ((j : ℕ) + 1 : ℝ)) -
                    ((i : ℕ) + 1 : ℝ) ^ 2) := fun i ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hdiag : (Sset.filter fun s ↦ i ∈ s ∧ i ∈ s).card =
              (n + m - 1).choose (m - 1) := by
            simpa using card_powersetCard_mem hm1 i
          have herase_sum : ∑ j ∈ Finset.univ.erase i,
              ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) *
                ((Sset.filter fun s ↦ i ∈ s ∧ j ∈ s).card : ℝ) =
              ((n + m - 2).choose (m - 2) : ℝ) *
                ∑ j ∈ Finset.univ.erase i, ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hpair_card : ((Sset.filter fun s ↦ i ∈ s ∧ j ∈ s).card : ℝ) =
                ((n + m - 2).choose (m - 2) : ℝ) := by
              exact_mod_cast card_powersetCard_mem_pair hm2 (Finset.ne_of_mem_erase hj).symm
            rw [hpair_card]
            ring
          have hsum_erase : ∑ j ∈ Finset.univ.erase i, ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) =
              ((i : ℕ) + 1 : ℝ) * (∑ j : Fin (n + m), ((j : ℕ) + 1 : ℝ)) -
                ((i : ℕ) + 1 : ℝ) ^ 2 := by
            have hadd := Finset.add_sum_erase Finset.univ
              (fun j : Fin (n + m) ↦ ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ)) (Finset.mem_univ i)
            have hmul : ∑ x : Fin (n + m), ((i : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) =
                ((i : ℕ) + 1 : ℝ) * ∑ j : Fin (n + m), ((j : ℕ) + 1 : ℝ) :=
              (Finset.mul_sum _ _ _).symm
            linarith [show ((i : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) = ((i : ℕ) + 1 : ℝ) ^ 2 by ring]
          rw [hdiag, herase_sum, hsum_erase]
          ring
        simp_rw [hrow]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← Finset.sum_mul]
      have hch1 : ((n + m : ℕ) : ℝ) * ((n + m - 1).choose (m - 1) : ℝ) =
          (m : ℝ) * ((n + m).choose m : ℝ) := by
        obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        obtain ⟨r, hr⟩ : ∃ r, n + m = r + 1 := ⟨n + m - 1, by omega⟩
        have hnat : (r + 1) * r.choose k = (k + 1) * (r + 1).choose (k + 1) := by
          simpa [mul_comm] using Nat.add_one_mul_choose_eq r k
        have h1 : n + m - 1 = r := by omega
        have h2 : m - 1 = k := by omega
        rw [h1, h2, hr, hk]
        exact_mod_cast hnat
      have hch2 : (((n + m : ℕ) : ℝ) - 1) * ((n + m - 2).choose (m - 2) : ℝ) =
          ((m : ℝ) - 1) * ((n + m - 1).choose (m - 1) : ℝ) := by
        obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        obtain ⟨r, hr⟩ : ∃ r, n + m = r + 2 := ⟨n + m - 2, by omega⟩
        have hnat : (r + 1) * r.choose k = (k + 1) * (r + 1).choose (k + 1) := by
          simpa [mul_comm] using Nat.add_one_mul_choose_eq r k
        have hcast : ((r + 1 : ℕ) : ℝ) * (r.choose k : ℝ) =
            ((k + 1 : ℕ) : ℝ) * ((r + 1).choose (k + 1) : ℝ) := by exact_mod_cast hnat
        have h1 : n + m - 1 = r + 1 := by omega
        have h2 : n + m - 2 = r := by omega
        have h3 : m - 1 = k + 1 := by omega
        have h4 : m - 2 = k := by omega
        rw [h1, h2, h3, h4]
        have hsub1 : ((n + m : ℕ) : ℝ) - 1 = ((r + 1 : ℕ) : ℝ) := by
          rw [hr]; push_cast; ring
        have hsub2 : (m : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by
          rw [hk]; push_cast; ring
        rw [hsub1, hsub2]
        exact hcast
      set N : ℝ := ((n + m : ℕ) : ℝ)
      have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN1_ne : N - 1 ≠ 0 := by
        have h2N : (2 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast hN2
        change ((n + m : ℕ) : ℝ) - 1 ≠ 0
        linarith
      have hc1 : ((n + m - 1).choose (m - 1) : ℝ) =
          (m : ℝ) * ((n + m).choose m : ℝ) / N := by
        field_simp [hN_ne]; linarith
      have hc2 : ((n + m - 2).choose (m - 2) : ℝ) =
          (m : ℝ) * ((m : ℝ) - 1) * ((n + m).choose m : ℝ) / (N * (N - 1)) := by
        have hprod : N * (N - 1) * ((n + m - 2).choose (m - 2) : ℝ) =
            (m : ℝ) * ((m : ℝ) - 1) * ((n + m).choose m : ℝ) := by
          calc N * (N - 1) * ((n + m - 2).choose (m - 2) : ℝ)
              = N * ((N - 1) * ((n + m - 2).choose (m - 2) : ℝ)) := by ring
            _ = N * (((m : ℝ) - 1) * ((n + m - 1).choose (m - 1) : ℝ)) := by rw [hch2]
            _ = ((m : ℝ) - 1) * (N * ((n + m - 1).choose (m - 1) : ℝ)) := by ring
            _ = ((m : ℝ) - 1) * ((m : ℝ) * ((n + m).choose m : ℝ)) := by rw [hch1]
            _ = (m : ℝ) * ((m : ℝ) - 1) * ((n + m).choose m : ℝ) := by ring
        field_simp [hN_ne, hN1_ne]; linarith
      rw [hexpand, sum_fin_oneBased_sq, sum_fin_oneBased, hc1, hc2]
      have hN_def : N = (n : ℝ) + (m : ℝ) := by simp [N, Nat.cast_add]
      rw [hN_def] at hN_ne hN1_ne ⊢
      field_simp [hC_ne, hN_ne, hN1_ne]
      rw [Nat.cast_add]
      ring

/-! ### Unequal-scale uniform counterexample: `Unif(-1, 1)` vs `Unif(-100, 100)` (line 135) -/

private lemma uniformMeasure_singleton_eq_zero (a b x : ℝ) :
    TauCeti.Probability.uniformMeasure a b {x} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub : ({x} : Set ℝ) ∩ Set.Ioc a b ⊆ {x} := Set.inter_subset_left
  have h0 : volume (({x} : Set ℝ) ∩ Set.Ioc a b) = 0 :=
    measure_mono_null hsub (measure_singleton x)
  rw [h0, mul_zero]

private lemma nullSingletonClass_uniformMeasure (a b : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) :=
  ⟨fun x ↦ uniformMeasure_singleton_eq_zero a b x⟩

/-- Under $X_1 \sim \mathrm{Unif}(-1, 1)$ and $Y_1, Y_2 \stackrel{\mathrm{i.i.d.}}{\sim}
\mathrm{Unif}(-100, 100)$ ($n = 1, m = 2$), the pooled rank $R_1^x$ concentrates strictly at the
center rank $2$: $\mathbb{P}(R_1^x = 2) = 29999 / 60000 > 1 / 3$ (`main.tex`, line 135). -/
theorem measureReal_pooledRankLeft_uniform_one_hundred :
    let Fx : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let Fy : Measure ℝ := TauCeti.Probability.uniformMeasure (-100) 100
    let P := (Measure.pi fun _ : Fin 1 ↦ Fx).prod (Measure.pi fun _ : Fin 2 ↦ Fy)
    P.real {p | pooledRankLeft p.1 p.2 0 = 2} = 29999 / 60000 ∧
    1 / 3 < P.real {p | pooledRankLeft p.1 p.2 0 = 2} := by
  intro Fx Fy P
  have hFx_prob : IsProbabilityMeasure Fx :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hFy_prob : IsProbabilityMeasure Fy :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hFy_atoms : NullSingletonClass Fy := nullSingletonClass_uniformMeasure (-100) 100
  have hchar : ∀ᵐ p ∂P, (pooledRankLeft p.1 p.2 0 = 2 ↔
      (p.2 0 < p.1 0 ∧ p.1 0 < p.2 1) ∨ (p.2 1 < p.1 0 ∧ p.1 0 < p.2 0)) := by
    have hneq : ∀ j : Fin 2, ∀ᵐ p ∂P, p.1 0 ≠ p.2 j := fun j ↦ by
      have hm : MeasurableSet {p : (Fin 1 → ℝ) × (Fin 2 → ℝ) | p.1 0 = p.2 j} :=
        measurableSet_eq_fun ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst)
          ((measurable_pi_apply j).comp measurable_snd)
      rw [ae_iff]
      have hset : {p : (Fin 1 → ℝ) × (Fin 2 → ℝ) | ¬ p.1 0 ≠ p.2 j} =
          {p | p.1 0 = p.2 j} := by ext p; simp
      rw [hset, Measure.prod_apply hm]
      have hj : ∀ x : Fin 1 → ℝ, (Measure.pi fun _ : Fin 2 ↦ Fy) {y | x 0 = y j} = 0 := fun x ↦ by
        have mp := measurePreserving_eval (fun _ : Fin 2 ↦ Fy) j
        have hpre : {y : Fin 2 → ℝ | x 0 = y j} = (fun y : Fin 2 → ℝ ↦ y j) ⁻¹' {x 0} := by
          ext y; simp [eq_comm]
        rw [hpre, mp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
        exact uniformMeasure_singleton_eq_zero (-100) 100 (x 0)
      simp [hj]
    filter_upwards [hneq 0, hneq 1] with p hp0 hp1
    simp only [pooledRankLeft_def, midrank_def, Fintype.sum_sum_type, Fin.sum_univ_one,
      Fin.sum_univ_two, pooledSample_inl, pooledSample_inr, sub_self, heaviside_zero]
    rcases lt_or_gt_of_ne hp0 with h0 | h0 <;> rcases lt_or_gt_of_ne hp1 with h1 | h1
    · rw [heaviside_of_neg (sub_neg.mpr h0), heaviside_of_neg (sub_neg.mpr h1)]
      exact ⟨by norm_num, fun h ↦ by rcases h with ⟨ha, _⟩ | ⟨_, hb⟩ <;> linarith⟩
    · rw [heaviside_of_neg (sub_neg.mpr h0), heaviside_of_pos (sub_pos.mpr h1)]
      exact ⟨fun _ ↦ Or.inr ⟨h1, h0⟩, fun _ ↦ by norm_num⟩
    · rw [heaviside_of_pos (sub_pos.mpr h0), heaviside_of_neg (sub_neg.mpr h1)]
      exact ⟨fun _ ↦ Or.inl ⟨h0, h1⟩, fun _ ↦ by norm_num⟩
    · rw [heaviside_of_pos (sub_pos.mpr h0), heaviside_of_pos (sub_pos.mpr h1)]
      exact ⟨by norm_num, fun h ↦ by rcases h with ⟨_, ha⟩ | ⟨hb, _⟩ <;> linarith⟩
  let E : Set ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
    {p | (p.2 0 < p.1 0 ∧ p.1 0 < p.2 1) ∨ (p.2 1 < p.1 0 ∧ p.1 0 < p.2 0)}
  have hX0 : Continuous (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) :=
    (continuous_apply (0 : Fin 1)).comp continuous_fst
  have hY0 : Continuous (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.2 0) :=
    (continuous_apply (0 : Fin 2)).comp continuous_snd
  have hY1 : Continuous (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1) :=
    (continuous_apply (1 : Fin 2)).comp continuous_snd
  have hE_meas : MeasurableSet E :=
    (((isOpen_lt hY0 hX0).inter (isOpen_lt hX0 hY1)).union
      ((isOpen_lt hY1 hX0).inter (isOpen_lt hX0 hY0))).measurableSet
  have hae_set : ({p | pooledRankLeft p.1 p.2 0 = 2} : Set _) =ᵐ[P] E :=
    eventuallyEqSet_iff.mpr hchar
  have hval : P.real {p | pooledRankLeft p.1 p.2 0 = 2} = 29999 / 60000 := by
    rw [measureReal_congr hae_set, measureReal_def, Measure.prod_apply hE_meas]
    have hslice : ∀ x : Fin 1 → ℝ, x 0 ∈ Set.Ioc (-1) 1 →
        ((Measure.pi fun _ : Fin 2 ↦ Fy) (Prod.mk x ⁻¹' E)).toReal =
          2 * ((x 0 + 100) / 200) * ((100 - x 0) / 200) := fun x hx ↦ by
      let A : Set (Fin 2 → ℝ) := {y | y 0 < x 0 ∧ x 0 < y 1}
      let B : Set (Fin 2 → ℝ) := {y | y 1 < x 0 ∧ x 0 < y 0}
      have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun y ha hb ↦
        lt_irrefl (x 0) (lt_trans ha.2 hb.1)
      have hB_meas : MeasurableSet B :=
        ((isOpen_lt (continuous_apply (1 : Fin 2)) continuous_const).inter
          (isOpen_lt continuous_const (continuous_apply (0 : Fin 2)))).measurableSet
      have hpre : Prod.mk x ⁻¹' E = A ∪ B := rfl
      have hA_eq : (Measure.pi fun _ : Fin 2 ↦ Fy) A =
          Fy (Set.Iio (x 0)) * Fy (Set.Ioi (x 0)) := by
        have hA_pi : A = Set.pi Set.univ ![Set.Iio (x 0), Set.Ioi (x 0)] := by
          ext y; simp [A, Fin.forall_fin_two]
        rw [hA_pi, Measure.pi_pi, Fin.prod_univ_two]; rfl
      have hB_eq : (Measure.pi fun _ : Fin 2 ↦ Fy) B =
          Fy (Set.Ioi (x 0)) * Fy (Set.Iio (x 0)) := by
        have hB_pi : B = Set.pi Set.univ ![Set.Ioi (x 0), Set.Iio (x 0)] := by
          ext y; simp [B, Fin.forall_fin_two, and_comm]
        rw [hB_pi, Measure.pi_pi, Fin.prod_univ_two]; rfl
      have hIoi : Fy (Set.Ioi (x 0)) = Fy (Set.Ici (x 0)) :=
        measure_congr Ioi_ae_eq_Ici
      rw [hpre, measure_union hAB_disj hB_meas, hA_eq, hB_eq, hIoi,
        TauCeti.Probability.uniformMeasure_Iio (by norm_num) (by linarith [hx.2]),
        TauCeti.Probability.uniformMeasure_Ici (by norm_num) (by linarith [hx.1])]
      have hnn1 : 0 ≤ (x 0 - -100) / (100 - -100) := by linarith [hx.1]
      have hnn2 : 0 ≤ (100 - x 0) / (100 - -100) := by linarith [hx.2]
      rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn2,
        ← ENNReal.ofReal_add (mul_nonneg hnn1 hnn2) (mul_nonneg hnn2 hnn1),
        ENNReal.toReal_ofReal (by positivity)]
      ring
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ Fx) 0
    let φ : ℝ → ℝ := fun u ↦ 2 * ((u + 100) / 200) * ((100 - u) / 200)
    have hφ_cont : Continuous φ := by fun_prop
    have hint_Fx : Integrable φ Fx :=
      TauCeti.Probability.integrable_uniformMeasure
        (hφ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    have hnn_Fx : ∀ᵐ u ∂Fx, 0 ≤ φ u :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun u hu ↦ by
        dsimp [φ]; nlinarith [hu.1, hu.2]
    have hae_x : ∀ᵐ x ∂(Measure.pi fun _ : Fin 1 ↦ Fx), x 0 ∈ Set.Ioc (-1) 1 := by
      rw [ae_iff]
      have hpre : {x : Fin 1 → ℝ | x 0 ∉ Set.Ioc (-1) 1} =
          (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' (Set.Ioc (-1) 1)ᶜ := rfl
      rw [hpre, hmp.measure_preimage measurableSet_Ioc.compl.nullMeasurableSet]
      exact ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hl1 : ∫⁻ x : Fin 1 → ℝ, (Measure.pi fun _ : Fin 2 ↦ Fy) (Prod.mk x ⁻¹' E)
        ∂(Measure.pi fun _ : Fin 1 ↦ Fx) =
        ∫⁻ x : Fin 1 → ℝ, ENNReal.ofReal (φ (x 0)) ∂(Measure.pi fun _ : Fin 1 ↦ Fx) := by
      refine lintegral_congr_ae (hae_x.mono fun x hx ↦ ?_)
      dsimp [φ]
      rw [← hslice x hx, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hl2 : ∫⁻ x : Fin 1 → ℝ, ENNReal.ofReal (φ (x 0)) ∂(Measure.pi fun _ : Fin 1 ↦ Fx) =
        ENNReal.ofReal (∫ u : ℝ, φ u ∂Fx) := by
      have hmap_l := lintegral_map (μ := Measure.pi fun _ : Fin 1 ↦ Fx)
        (f := fun u : ℝ ↦ ENNReal.ofReal (φ u)) (g := fun x : Fin 1 → ℝ ↦ x 0)
        hφ_cont.measurable.ennreal_ofReal (measurable_pi_apply 0)
      rw [hmp.map_eq] at hmap_l
      rw [← hmap_l, ofReal_integral_eq_lintegral_ofReal hint_Fx hnn_Fx]
    rw [hl1, hl2, TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpoly : (∫ u in (-1 : ℝ)..1, φ u) = 29999 / 30000 := by
      have heq : φ = fun u : ℝ ↦ (1 / 2 : ℝ) - (1 / 20000 : ℝ) * u ^ 2 := by ext u; dsimp [φ]; ring
      rw [heq, intervalIntegral.integral_sub intervalIntegrable_const
        (((continuous_pow 2).intervalIntegrable (-1) 1).const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    rw [hpoly, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Exact Variance of $\hat{\theta}$ for $\mathrm{Unif}(-1, 1)$ vs $\mathrm{Unif}(-100, 100)$**:
for any $n, m \ge 1$, the true variance under independent i.i.d. samples from
$F_x = \mathrm{Unif}(-1, 1)$ and $F_y = \mathrm{Unif}(-100, 100)$ equals
$(1 / 4 + (m - 1) / 120000 + 149 (n - 1) / 600) / (nm)$ (rather than Mann–Whitney's equal-shape
formula $(n + m + 1) / (12nm)$). -/
theorem variance_sampleStochasticSuperiority_uniform_one_hundred {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) :
    let Fx : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let Fy : Measure ℝ := TauCeti.Probability.uniformMeasure (-100) 100
    let P := (Measure.pi fun _ : Fin n ↦ Fx).prod (Measure.pi fun _ : Fin m ↦ Fy)
    Var[fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ sampleStochasticSuperiority p.1 p.2; P] =
      (1 / 4 + ((m : ℝ) - 1) / 120000 + 149 * ((n : ℝ) - 1) / 600) / ((n : ℝ) * (m : ℝ)) := by
  intro Fx Fy P
  have hFx_prob : IsProbabilityMeasure Fx :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hFy_prob : IsProbabilityMeasure Fy :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpair_meas : ∀ (i : Fin n) (j : Fin m),
      Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ heaviside (p.2 j - p.1 i)) :=
    fun i j ↦ measurable_heaviside.comp (((measurable_pi_apply j).comp measurable_snd).sub
      ((measurable_pi_apply i).comp measurable_fst))
  have hpair_Lp : ∀ (i : Fin n) (j : Fin m),
      MemLp (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ heaviside (p.2 j - p.1 i)) 2 P :=
    fun i j ↦ MemLp.of_bound (hpair_meas i j).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (heaviside_nonneg _)]; exact heaviside_le_one _)
  have hmean_pair : ∀ (i : Fin n) (j : Fin m),
      ∫ p, heaviside (p.2 j - p.1 i) ∂P = 1 / 2 := fun i j ↦ by
    have hmpX : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 i) P Fx :=
      (measurePreserving_eval (fun _ : Fin n ↦ Fx) i).comp measurePreserving_fst
    have hmpY : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 j) P Fy :=
      (measurePreserving_eval (fun _ : Fin m ↦ Fy) j).comp measurePreserving_snd
    have hind : IndepFun (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 i)
        (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 j) P :=
      indepFun_prod (μ := Measure.pi fun _ : Fin n ↦ Fx) (ν := Measure.pi fun _ : Fin m ↦ Fy)
        (measurable_pi_apply i) (measurable_pi_apply j)
    have hprod : HasLaw (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (p.1 i, p.2 j)) (Fx.prod Fy) P :=
      hind.hasLaw_prod hmpX.hasLaw hmpY.hasLaw
    have hint := hprod.integral_comp (f := fun q : ℝ × ℝ ↦ rocIndicator q.2 q.1)
      (measurable_rocIndicator.comp measurable_swap).aestronglyMeasurable
    simp only [Function.comp_def] at hint
    simp_rw [heaviside_sub_eq_rocIndicator]
    rw [hint, ← stochasticSuperiority_def, stochasticSuperiority_eq_integral_midrankCdf]
    have hFy_sym : ∀ y ∈ Set.Ioc (-100 : ℝ) 100, midrankCdf Fx y + midrankCdf Fx (-y) = 1 :=
        fun y _ ↦ by
      rw [midrankCdf_eq_cdf_of_singleton_eq_zero Fx (uniformMeasure_singleton_eq_zero (-1) 1 y),
        midrankCdf_eq_cdf_of_singleton_eq_zero Fx (uniformMeasure_singleton_eq_zero (-1) 1 (-y)),
        TauCeti.Probability.cdf_uniformMeasure (by norm_num),
        TauCeti.Probability.cdf_uniformMeasure (by norm_num)]
      split_ifs <;> linarith
    rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (-100 : ℝ) ≤ 100)]
    have hneg : (∫ y in (-100 : ℝ)..100, midrankCdf Fx y) =
        ∫ y in (-100 : ℝ)..100, midrankCdf Fx (-y) := by
      have h := (intervalIntegral.integral_comp_neg (f := midrankCdf Fx) (a := -100)
        (b := 100)).symm
      simpa only [neg_neg] using h
    have hmint : IntervalIntegrable (midrankCdf Fx) volume (-100) 100 :=
      (midrankCdf_monotone Fx).intervalIntegrable
    have h2int : (∫ y in (-100 : ℝ)..100, midrankCdf Fx y) +
        (∫ y in (-100 : ℝ)..100, midrankCdf Fx (-y)) = 200 := by
      have hmn : IntervalIntegrable (fun y ↦ midrankCdf Fx (-y)) volume (-100) 100 :=
        ((midrankCdf_monotone Fx).comp_antitone fun _ _ hab ↦ neg_le_neg hab).intervalIntegrable
      rw [← intervalIntegral.integral_add hmint hmn]
      have hcongr : EqOn (fun y ↦ midrankCdf Fx y + midrankCdf Fx (-y)) (fun _ ↦ 1)
          (Set.uIoc (-100) 100) := by
        rw [Set.uIoc_of_le (by norm_num)]
        exact fun y hy ↦ hFy_sym y hy
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ hcongr hy),
        intervalIntegral.integral_const]
      norm_num
    rw [smul_eq_mul]; linarith
  let Z : Fin n → Fin m → (Fin n → ℝ) × (Fin m → ℝ) → ℝ :=
    fun i j p ↦ heaviside (p.2 j - p.1 i) - 1 / 2
  have hZ_Lp : ∀ i j, MemLp (Z i j) 2 P :=
    fun i j ↦ (hpair_Lp i j).sub (memLp_const (1 / 2))
  have hZ_mul_int : ∀ i₁ j₁ i₂ j₂, Integrable (fun p ↦ Z i₁ j₁ p * Z i₂ j₂ p) P :=
    fun i₁ j₁ i₂ j₂ ↦ (hZ_Lp i₁ j₁).integrable_mul (hZ_Lp i₂ j₂)
  have hZ_mean : ∀ i j, ∫ p, Z i j p ∂P = 0 := fun i j ↦ by
    simp only [Z]
    rw [integral_sub ((hpair_Lp i j).integrable one_le_two) (integrable_const _),
      hmean_pair i j, integral_const, probReal_univ, one_smul, sub_self]
  have hcov_diag : ∀ (i : Fin n) (j : Fin m), ∫ p, Z i j p * Z i j p ∂P = 1 / 4 := fun i j ↦ by
    have hmpX : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 i) P Fx :=
      (measurePreserving_eval (fun _ : Fin n ↦ Fx) i).comp measurePreserving_fst
    have hmpY : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 j) P Fy :=
      (measurePreserving_eval (fun _ : Fin m ↦ Fy) j).comp measurePreserving_snd
    have hind : IndepFun (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 i)
        (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 j) P :=
      indepFun_prod (measurable_pi_apply i) (measurable_pi_apply j)
    have hprod : HasLaw (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (p.1 i, p.2 j)) (Fx.prod Fy) P :=
      hind.hasLaw_prod hmpX.hasLaw hmpY.hasLaw
    have hdiag0 : (Fx.prod Fy) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
      rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
      have hsing : ∀ x : ℝ, Fy (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := fun x ↦ by
        have hpre : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
        rw [hpre]; exact uniformMeasure_singleton_eq_zero (-100) 100 x
      simp_rw [hsing, lintegral_zero]
    have hae_neq : ∀ᵐ p ∂P, p.1 i ≠ p.2 j := by
      rw [ae_iff]
      have hm : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      have hpre : {p : (Fin n → ℝ) × (Fin m → ℝ) | ¬ p.1 i ≠ p.2 j} =
          (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (p.1 i, p.2 j)) ⁻¹' {q | q.1 = q.2} := by
        ext p; simp
      have hpair_m : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (p.1 i, p.2 j)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)
      rw [hpre, ← Measure.map_apply hpair_m hm, hprod.map_eq]
      exact hdiag0
    have hae_sq : ∀ᵐ p ∂P, Z i j p * Z i j p = 1 / 4 :=
      hae_neq.mono fun p hp ↦ by
        simp only [Z]
        rcases lt_or_gt_of_ne hp with hlt | hgt
        · rw [heaviside_of_pos (sub_pos.mpr hlt)]; norm_num
        · rw [heaviside_of_neg (sub_neg.mpr hgt)]; norm_num
    rw [integral_congr_ae hae_sq, integral_const, probReal_univ, one_smul]
  have hcov_same_i : ∀ (i : Fin n) {j₁ j₂ : Fin m}, j₁ ≠ j₂ →
      ∫ p, Z i j₁ p * Z i j₂ p ∂P = 1 / 120000 := fun i {j₁ j₂} hj ↦ by
    have hprod_eq : ∫ p, Z i j₁ p * Z i j₂ p ∂P =
        ∫ x : Fin n → ℝ, (∫ y : Fin m → ℝ, Z i j₁ (x, y) * Z i j₂ (x, y)
          ∂Measure.pi fun _ : Fin m ↦ Fy) ∂Measure.pi fun _ : Fin n ↦ Fx :=
      integral_prod _ (hZ_mul_int i j₁ i j₂)
    rw [hprod_eq]
    have hinner : ∀ x : Fin n → ℝ, x i ∈ Set.Ioc (-1) 1 →
        (∫ y : Fin m → ℝ, Z i j₁ (x, y) * Z i j₂ (x, y) ∂Measure.pi fun _ : Fin m ↦ Fy) =
          (-(x i) / 200) ^ 2 := fun x hx ↦ by
      have hind_coord : IndepFun (fun y : Fin m → ℝ ↦ y j₁) (fun y : Fin m → ℝ ↦ y j₂)
          (Measure.pi fun _ : Fin m ↦ Fy) :=
        (iIndepFun_pi (μ := fun _ : Fin m ↦ Fy) (X := fun _ (u : ℝ) ↦ u)
          fun _ ↦ aemeasurable_id).indepFun hj
      have hφ_meas : Measurable (fun u : ℝ ↦ heaviside (u - x i) - 1 / 2) :=
        (measurable_heaviside.comp (measurable_id.sub measurable_const)).sub measurable_const
      have hind_y : IndepFun (fun y : Fin m → ℝ ↦ heaviside (y j₁ - x i) - 1 / 2)
          (fun y : Fin m → ℝ ↦ heaviside (y j₂ - x i) - 1 / 2)
          (Measure.pi fun _ : Fin m ↦ Fy) :=
        hind_coord.comp hφ_meas hφ_meas
      have hfac := IndepFun.integral_fun_mul_eq_mul_integral hind_y
        (hφ_meas.comp (measurable_pi_apply j₁)).aestronglyMeasurable
        (hφ_meas.comp (measurable_pi_apply j₂)).aestronglyMeasurable
      have heval : ∀ k : Fin m,
          (∫ y : Fin m → ℝ, (heaviside (y k - x i) - 1 / 2) ∂Measure.pi fun _ : Fin m ↦ Fy) =
            -(x i) / 200 := fun k ↦ by
        have mp := measurePreserving_eval (fun _ : Fin m ↦ Fy) k
        have hmap := mp.hasLaw.integral_comp (f := fun u : ℝ ↦ heaviside (u - x i) - 1 / 2)
          hφ_meas.aestronglyMeasurable
        simp only [Function.comp_def] at hmap
        rw [hmap, TauCeti.Probability.integral_uniformMeasure (by norm_num : (-100 : ℝ) ≤ 100)]
        have hmono_int : ∀ a b : ℝ,
            IntervalIntegrable (fun u : ℝ ↦ heaviside (u - x i) - 1 / 2) volume a b :=
          fun a b ↦ (heaviside_monotone_sub_left (x i)).intervalIntegrable.sub
            intervalIntegrable_const
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hmono_int (-100) (x i)) (hmono_int (x i) 100)
        have hleft : (∫ u in (-100 : ℝ)..(x i), (heaviside (u - x i) - 1 / 2)) =
            -(1 / 2) * (x i - -100) := by
          rw [intervalIntegral.integral_of_le (by linarith [hx.1]),
            ← setIntegral_congr_set Ioo_ae_eq_Ioc]
          have hae1 : EqOn (fun u : ℝ ↦ heaviside (u - x i) - 1 / 2) (fun _ ↦ -(1 / 2 : ℝ))
              (Set.Ioo (-100) (x i)) := fun u hu ↦ by
            dsimp only; rw [heaviside_of_neg (by linarith [hu.2])]; norm_num
          rw [setIntegral_congr_fun measurableSet_Ioo hae1, setIntegral_const,
            Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hx.1]), smul_eq_mul]
          ring
        have hright : (∫ u in (x i)..100, (heaviside (u - x i) - 1 / 2)) =
            (1 / 2) * (100 - x i) := by
          rw [intervalIntegral.integral_of_le (by linarith [hx.2]),
            ← setIntegral_congr_set Ioo_ae_eq_Ioc]
          have hae2 : EqOn (fun u : ℝ ↦ heaviside (u - x i) - 1 / 2) (fun _ ↦ (1 / 2 : ℝ))
              (Set.Ioo (x i) 100) := fun u hu ↦ by
            dsimp only; rw [heaviside_of_pos (by linarith [hu.1])]; norm_num
          rw [setIntegral_congr_fun measurableSet_Ioo hae2, setIntegral_const,
            Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hx.2]), smul_eq_mul]
          ring
        rw [← hsplit, hleft, hright, smul_eq_mul]
        ring
      simpa only [Z, sq] using hfac.trans (by rw [heval j₁, heval j₂])
    have mpx := measurePreserving_eval (fun _ : Fin n ↦ Fx) i
    have hae_x : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ Fx), x i ∈ Set.Ioc (-1) 1 := by
      rw [ae_iff]
      have hpre : {x : Fin n → ℝ | x i ∉ Set.Ioc (-1) 1} =
          (fun x : Fin n → ℝ ↦ x i) ⁻¹' (Set.Ioc (-1) 1)ᶜ := rfl
      rw [hpre, mpx.measure_preimage measurableSet_Ioc.compl.nullMeasurableSet]
      exact ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    rw [integral_congr_ae (hae_x.mono fun x hx ↦ hinner x hx)]
    have hmap := mpx.hasLaw.integral_comp (f := fun u : ℝ ↦ (-u / 200) ^ 2)
      (by fun_prop : Continuous fun u : ℝ ↦ (-u / 200) ^ 2).aestronglyMeasurable
    simp only [Function.comp_def] at hmap
    rw [hmap, TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1)]
    have hsq : (fun u : ℝ ↦ (-u / 200) ^ 2) = fun u : ℝ ↦ (1 / 40000 : ℝ) * u ^ 2 := by
      ext u; ring
    rw [hsq, intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
    norm_num
  have hcov_same_j : ∀ {i₁ i₂ : Fin n} (j : Fin m), i₁ ≠ i₂ →
      ∫ p, Z i₁ j p * Z i₂ j p ∂P = 149 / 600 := fun {i₁ i₂} j hi ↦ by
    have hprod_eq : ∫ p, Z i₁ j p * Z i₂ j p ∂P =
        ∫ y : Fin m → ℝ, (∫ x : Fin n → ℝ, Z i₁ j (x, y) * Z i₂ j (x, y)
          ∂Measure.pi fun _ : Fin n ↦ Fx) ∂Measure.pi fun _ : Fin m ↦ Fy :=
      integral_prod_symm _ (hZ_mul_int i₁ j i₂ j)
    rw [hprod_eq]
    let gY : ℝ → ℝ := fun v ↦
      if v ≤ -1 then -(1 / 2) else if 1 ≤ v then 1 / 2 else v / 2
    have hgY_eq : gY = fun v : ℝ ↦ max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) (v / 2)) := by
      ext v
      simp only [gY]
      split_ifs with h1 h2
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      · push Not at h1 h2
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have hgY_cont : Continuous gY := by
      rw [hgY_eq]
      exact continuous_const.max (continuous_const.min (continuous_id.div_const 2))
    have hinner : ∀ y : Fin m → ℝ,
        (∫ x : Fin n → ℝ, Z i₁ j (x, y) * Z i₂ j (x, y) ∂Measure.pi fun _ : Fin n ↦ Fx) =
          (gY (y j)) ^ 2 := fun y ↦ by
      have hind_coord : IndepFun (fun x : Fin n → ℝ ↦ x i₁) (fun x : Fin n → ℝ ↦ x i₂)
          (Measure.pi fun _ : Fin n ↦ Fx) :=
        (iIndepFun_pi (μ := fun _ : Fin n ↦ Fx) (X := fun _ (u : ℝ) ↦ u)
          fun _ ↦ aemeasurable_id).indepFun hi
      have hψ_meas : Measurable (fun u : ℝ ↦ heaviside (y j - u) - 1 / 2) :=
        (measurable_heaviside.comp (measurable_const.sub measurable_id)).sub measurable_const
      have hind_x : IndepFun (fun x : Fin n → ℝ ↦ heaviside (y j - x i₁) - 1 / 2)
          (fun x : Fin n → ℝ ↦ heaviside (y j - x i₂) - 1 / 2)
          (Measure.pi fun _ : Fin n ↦ Fx) :=
        hind_coord.comp hψ_meas hψ_meas
      have hfac := IndepFun.integral_fun_mul_eq_mul_integral hind_x
        (hψ_meas.comp (measurable_pi_apply i₁)).aestronglyMeasurable
        (hψ_meas.comp (measurable_pi_apply i₂)).aestronglyMeasurable
      have heval : ∀ k : Fin n,
          (∫ x : Fin n → ℝ, (heaviside (y j - x k) - 1 / 2) ∂Measure.pi fun _ : Fin n ↦ Fx) =
            gY (y j) := fun k ↦ by
        have mp := measurePreserving_eval (fun _ : Fin n ↦ Fx) k
        have hmap := mp.hasLaw.integral_comp (f := fun u : ℝ ↦ heaviside (y j - u) - 1 / 2)
          hψ_meas.aestronglyMeasurable
        simp only [Function.comp_def] at hmap
        have hf_int : Integrable (fun u : ℝ ↦ heaviside (y j - u)) Fx :=
          Integrable.of_bound
            (measurable_heaviside.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1
            (Eventually.of_forall fun u ↦ by
              rw [Real.norm_of_nonneg (heaviside_nonneg _)]; exact heaviside_le_one _)
        rw [hmap, integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul]
        simp_rw [heaviside_sub_eq_rocIndicator, ← midrankCdf_eq_integral_rocIndicator]
        rw [midrankCdf_eq_cdf_of_singleton_eq_zero Fx (uniformMeasure_singleton_eq_zero (-1) 1 _),
          TauCeti.Probability.cdf_uniformMeasure (by norm_num)]
        simp only [gY]
        split_ifs <;> ring
      simpa only [Z, sq] using hfac.trans (by rw [heval i₁, heval i₂])
    simp_rw [hinner]
    have mpy := measurePreserving_eval (fun _ : Fin m ↦ Fy) j
    have hmap := mpy.hasLaw.integral_comp (f := fun v : ℝ ↦ (gY v) ^ 2)
      (hgY_cont.pow 2).aestronglyMeasurable
    simp only [Function.comp_def] at hmap
    rw [hmap, TauCeti.Probability.integral_uniformMeasure (by norm_num : (-100 : ℝ) ≤ 100)]
    have hgY_int : ∀ a b : ℝ, IntervalIntegrable (fun v ↦ (gY v) ^ 2) volume a b :=
      fun a b ↦ (hgY_cont.pow 2).intervalIntegrable a b
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hgY_int (-100) (-1)) (hgY_int (-1) 100)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hgY_int (-1) 1) (hgY_int 1 100)
    have hi1 : (∫ v in (-100 : ℝ)..(-1), (gY v) ^ 2) = 99 / 4 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have hcongr : EqOn (fun v ↦ (gY v) ^ 2) (fun _ ↦ (1 / 4 : ℝ)) (Set.Ioc (-100) (-1)) :=
        fun v hv ↦ by simp only [gY, hv.2, ↓reduceIte]; norm_num
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, Measure.real,
        Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      norm_num
    have hi2 : (∫ v in (-1 : ℝ)..1, (gY v) ^ 2) = 1 / 6 := by
      have hcongr : EqOn (fun v ↦ (gY v) ^ 2) (fun v ↦ (1 / 4 : ℝ) * v ^ 2)
          (Set.uIoc (-1) 1) := by
        rw [Set.uIoc_of_le (by norm_num)]
        intro v hv
        rcases eq_or_lt_of_le hv.2 with rfl | hlt
        · simp [gY]; norm_num
        · have hn1 : ¬ v ≤ -1 := not_le.mpr hv.1
          have hn2 : ¬ 1 ≤ v := not_le.mpr hlt
          simp only [gY, hn1, hn2, ↓reduceIte]; ring
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv ↦ hcongr hv),
        intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    have hi3 : (∫ v in (1 : ℝ)..100, (gY v) ^ 2) = 99 / 4 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have hcongr : EqOn (fun v ↦ (gY v) ^ 2) (fun _ ↦ (1 / 4 : ℝ)) (Set.Ioc 1 100) :=
        fun v hv ↦ by
          have hn1 : ¬ v ≤ -1 := by linarith [hv.1]
          have hp2 : 1 ≤ v := by linarith [hv.1]
          simp only [gY, hn1, hp2, ↓reduceIte]
          norm_num
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, Measure.real,
        Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      norm_num
    rw [← hs1, ← hs2, hi1, hi2, hi3, smul_eq_mul]
    norm_num
  have hcov_disj : ∀ {i₁ i₂ : Fin n} {j₁ j₂ : Fin m}, i₁ ≠ i₂ → j₁ ≠ j₂ →
      ∫ p, Z i₁ j₁ p * Z i₂ j₂ p ∂P = 0 := fun {i₁ i₂} {j₁ j₂} hi hj ↦ by
    have hprod_eq : ∫ p, Z i₁ j₁ p * Z i₂ j₂ p ∂P =
        ∫ x : Fin n → ℝ, (∫ y : Fin m → ℝ, Z i₁ j₁ (x, y) * Z i₂ j₂ (x, y)
          ∂Measure.pi fun _ : Fin m ↦ Fy) ∂Measure.pi fun _ : Fin n ↦ Fx :=
      integral_prod _ (hZ_mul_int i₁ j₁ i₂ j₂)
    have hinner_y : ∀ x : Fin n → ℝ,
        (∫ y : Fin m → ℝ, Z i₁ j₁ (x, y) * Z i₂ j₂ (x, y) ∂Measure.pi fun _ : Fin m ↦ Fy) =
          (∫ y : Fin m → ℝ, Z i₁ j₁ (x, y) ∂Measure.pi fun _ : Fin m ↦ Fy) *
            (∫ y : Fin m → ℝ, Z i₂ j₂ (x, y) ∂Measure.pi fun _ : Fin m ↦ Fy) := fun x ↦ by
      have hind_coord : IndepFun (fun y : Fin m → ℝ ↦ y j₁) (fun y : Fin m → ℝ ↦ y j₂)
          (Measure.pi fun _ : Fin m ↦ Fy) :=
        (iIndepFun_pi (μ := fun _ : Fin m ↦ Fy) (X := fun _ (u : ℝ) ↦ u)
          fun _ ↦ aemeasurable_id).indepFun hj
      have hφ₁ : Measurable (fun u : ℝ ↦ heaviside (u - x i₁) - 1 / 2) :=
        (measurable_heaviside.comp (measurable_id.sub measurable_const)).sub measurable_const
      have hφ₂ : Measurable (fun u : ℝ ↦ heaviside (u - x i₂) - 1 / 2) :=
        (measurable_heaviside.comp (measurable_id.sub measurable_const)).sub measurable_const
      have hind_y : IndepFun (fun y : Fin m → ℝ ↦ Z i₁ j₁ (x, y))
          (fun y : Fin m → ℝ ↦ Z i₂ j₂ (x, y)) (Measure.pi fun _ : Fin m ↦ Fy) :=
        hind_coord.comp hφ₁ hφ₂
      exact IndepFun.integral_fun_mul_eq_mul_integral hind_y
        (hφ₁.comp (measurable_pi_apply j₁)).aestronglyMeasurable
        (hφ₂.comp (measurable_pi_apply j₂)).aestronglyMeasurable
    let g₁ : ℝ → ℝ := fun u ↦ ∫ y : Fin m → ℝ, (heaviside (y j₁ - u) - 1 / 2)
      ∂Measure.pi fun _ : Fin m ↦ Fy
    let g₂ : ℝ → ℝ := fun u ↦ ∫ y : Fin m → ℝ, (heaviside (y j₂ - u) - 1 / 2)
      ∂Measure.pi fun _ : Fin m ↦ Fy
    have hk_meas : ∀ k : Fin m,
        Measurable (fun q : ℝ × (Fin m → ℝ) ↦ heaviside (q.2 k - q.1) - 1 / 2) := fun k ↦ by
      have hsub : Measurable (fun q : ℝ × (Fin m → ℝ) ↦ q.2 k - q.1) :=
        ((measurable_pi_apply k).comp measurable_snd).sub measurable_fst
      exact (measurable_heaviside.comp hsub).sub measurable_const
    have hg₁_meas : Measurable g₁ := (hk_meas j₁).stronglyMeasurable.integral_prod_right'.measurable
    have hg₂_meas : Measurable g₂ := (hk_meas j₂).stronglyMeasurable.integral_prod_right'.measurable
    have hind_coord_x : IndepFun (fun x : Fin n → ℝ ↦ x i₁) (fun x : Fin n → ℝ ↦ x i₂)
        (Measure.pi fun _ : Fin n ↦ Fx) :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ Fx) (X := fun _ (u : ℝ) ↦ u)
        fun _ ↦ aemeasurable_id).indepFun hi
    have hind_x : IndepFun (fun x : Fin n → ℝ ↦ g₁ (x i₁)) (fun x : Fin n → ℝ ↦ g₂ (x i₂))
        (Measure.pi fun _ : Fin n ↦ Fx) :=
      hind_coord_x.comp hg₁_meas hg₂_meas
    have hfac_x := IndepFun.integral_fun_mul_eq_mul_integral hind_x
      (hg₁_meas.comp (measurable_pi_apply i₁)).aestronglyMeasurable
      (hg₂_meas.comp (measurable_pi_apply i₂)).aestronglyMeasurable
    have hg₁_zero : ∫ x : Fin n → ℝ, g₁ (x i₁) ∂Measure.pi (fun _ : Fin n ↦ Fx) = 0 := by
      have := (integral_prod _ ((hZ_Lp i₁ j₁).integrable one_le_two)).symm
      simpa [g₁, Z] using this.trans (hZ_mean i₁ j₁)
    rw [hprod_eq]
    simp_rw [hinner_y]
    change (∫ x : Fin n → ℝ, g₁ (x i₁) * g₂ (x i₂) ∂Measure.pi (fun _ : Fin n ↦ Fx)) = 0
    rw [hfac_x, hg₁_zero, zero_mul]
  let S : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦ ∑ i : Fin n, ∑ j : Fin m, Z i j p
  have hS_Lp : MemLp S 2 P := by
    have hsum : MemLp (∑ ij : Fin n × Fin m, fun p ↦ Z ij.1 ij.2 p) 2 P :=
      memLp_finsetSum' Finset.univ fun ij _ ↦ hZ_Lp ij.1 ij.2
    have heq : S = ∑ ij : Fin n × Fin m, fun p ↦ Z ij.1 ij.2 p := by
      ext p; simp [S, Fintype.sum_prod_type]
    exact heq ▸ hsum
  have hS_mean : ∫ p, S p ∂P = 0 := by
    have heq : S = fun p ↦ ∑ ij : Fin n × Fin m, Z ij.1 ij.2 p := by
      ext p; simp [S, Fintype.sum_prod_type]
    rw [heq, integral_finsetSum Finset.univ fun ij _ ↦ (hZ_Lp ij.1 ij.2).integrable one_le_two]
    simp [hZ_mean]
  have hS_var : Var[S; P] =
      (n : ℝ) * (m : ℝ) * (1 / 4 + ((m : ℝ) - 1) / 120000 + 149 * ((n : ℝ) - 1) / 600) := by
    rw [variance_eq_sub hS_Lp, hS_mean]
    simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    have hsq : (fun p ↦ S p ^ 2) = fun p ↦
        ∑ ij₁ : Fin n × Fin m, ∑ ij₂ : Fin n × Fin m, Z ij₁.1 ij₁.2 p * Z ij₂.1 ij₂.2 p := by
      ext p
      have h1 : S p = ∑ ij : Fin n × Fin m, Z ij.1 ij.2 p :=
        (Fintype.sum_prod_type fun ij : Fin n × Fin m ↦ Z ij.1 ij.2 p).symm
      rw [h1, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hsq, integral_finsetSum Finset.univ fun ij₁ _ ↦
      integrable_finsetSum Finset.univ fun ij₂ _ ↦ hZ_mul_int ij₁.1 ij₁.2 ij₂.1 ij₂.2]
    have hinner_sum : ∀ ij₁ : Fin n × Fin m,
        (∫ p, (∑ ij₂ : Fin n × Fin m, Z ij₁.1 ij₁.2 p * Z ij₂.1 ij₂.2 p) ∂P) =
          1 / 4 + ((m : ℝ) - 1) / 120000 + 149 * ((n : ℝ) - 1) / 600 := fun ⟨i₁, j₁⟩ ↦ by
      rw [integral_finsetSum Finset.univ fun ij₂ _ ↦ hZ_mul_int i₁ j₁ ij₂.1 ij₂.2,
        Fintype.sum_prod_type]
      have hrow_i : ∀ i₂ : Fin n,
          (∑ j₂ : Fin m, ∫ p, Z i₁ j₁ p * Z i₂ j₂ p ∂P) =
            if i₂ = i₁ then 1 / 4 + ((m : ℝ) - 1) / 120000 else 149 / 600 := fun i₂ ↦ by
        by_cases hi : i₂ = i₁
        · subst hi
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁), hcov_diag i₂ j₁]
          have herase_m : ∀ j₂ ∈ Finset.univ.erase j₁,
              ∫ p, Z i₂ j₁ p * Z i₂ j₂ p ∂P = 1 / 120000 :=
            fun j₂ hj₂ ↦ hcov_same_i i₂ (Finset.ne_of_mem_erase hj₂).symm
          rw [Finset.sum_congr rfl herase_m, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
          ring
        · simp only [hi, ↓reduceIte]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
            hcov_same_j j₁ (Ne.symm hi)]
          have herase_0 : ∀ j₂ ∈ Finset.univ.erase j₁,
              ∫ p, Z i₁ j₁ p * Z i₂ j₂ p ∂P = 0 :=
            fun j₂ hj₂ ↦ hcov_disj (Ne.symm hi) (Finset.ne_of_mem_erase hj₂).symm
          rw [Finset.sum_congr rfl herase_0, Finset.sum_const_zero, add_zero]
      simp_rw [hrow_i]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
      simp only [↓reduceIte]
      have herase_n : ∀ i₂ ∈ Finset.univ.erase i₁,
          (if i₂ = i₁ then (1 / 4 : ℝ) + ((m : ℝ) - 1) / 120000 else 149 / 600) = 149 / 600 :=
        fun i₂ hi₂ ↦ by simp [Finset.ne_of_mem_erase hi₂]
      rw [Finset.sum_congr rfl herase_n, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
      ring
    simp_rw [hinner_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
  have htheta_eq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ sampleStochasticSuperiority p.1 p.2) =
      fun p ↦ ((n : ℝ) * (m : ℝ))⁻¹ * S p + 1 / 2 := by
    ext p
    simp only [sampleStochasticSuperiority_def, Fintype.card_fin, S, Z, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn_ne, hm_ne]
    ring
  rw [htheta_eq, variance_add_const (hS_Lp.const_mul _).aestronglyMeasurable,
    variance_const_mul, hS_var]
  field_simp [hn_ne, hm_ne]

/-- At balanced sample sizes $(n, m) = (10, 10)$, the true variance of $\hat{\theta}$ under
$\mathrm{Unif}(-1, 1)$ vs $\mathrm{Unif}(-100, 100)$ ($29821 / 1200000 \approx 0.02485$) strictly
exceeds the Mann–Whitney equal-shape variance $(10 + 10 + 1) / (12 \cdot 100) = 7 / 400 = 0.0175$
(making the $U$-test anticonservative / liberal). -/
theorem variance_uniform_one_hundred_gt_mannWhitney_ten_ten :
    let Fx : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let Fy : Measure ℝ := TauCeti.Probability.uniformMeasure (-100) 100
    let P := (Measure.pi fun _ : Fin 10 ↦ Fx).prod (Measure.pi fun _ : Fin 10 ↦ Fy)
    ((10 : ℝ) + 10 + 1) / (12 * 10 * 10) <
      Var[fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦ sampleStochasticSuperiority p.1 p.2; P] := by
  dsimp only
  rw [variance_sampleStochasticSuperiority_uniform_one_hundred (by norm_num) (by norm_num)]
  norm_num

/-- At unbalanced sample sizes $(n, m) = (10, 100)$, the true variance of $\hat{\theta}$ under
$\mathrm{Unif}(-1, 1)$ vs $\mathrm{Unif}(-100, 100)$ ($9943 / 4000000 \approx 0.002486$) is
strictly smaller than the Mann–Whitney equal-shape variance $(10 + 100 + 1) / (12 \cdot 1000) =
37 / 4000 = 0.00925$ (making the $U$-test overly conservative). -/
theorem variance_uniform_one_hundred_lt_mannWhitney_ten_hundred :
    let Fx : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let Fy : Measure ℝ := TauCeti.Probability.uniformMeasure (-100) 100
    let P := (Measure.pi fun _ : Fin 10 ↦ Fx).prod (Measure.pi fun _ : Fin 100 ↦ Fy)
    Var[fun p : (Fin 10 → ℝ) × (Fin 100 → ℝ) ↦ sampleStochasticSuperiority p.1 p.2; P] <
      ((10 : ℝ) + 100 + 1) / (12 * 10 * 100) := by
  dsimp only
  rw [variance_sampleStochasticSuperiority_uniform_one_hundred (by norm_num) (by norm_num)]
  norm_num

end MannWhitneyCalibration

end Papers.arxiv_2609_19986
