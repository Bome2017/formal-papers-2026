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

public import Papers.arxiv_2609_19986.MatrixInterpretation
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Relation of Local Linear Approximation to One-Sample and Two-Sample Jackknife Resampling

Formalizes Section 6 ("Relation to jackknife resampling", `main.tex`, lines 330–400) of Makito Oku,
*Revisiting the Brunner-Munzel test from the viewpoint of local linear approximation*
(`arXiv:2609.19986`):

1. **One-sample Quenouille–Tukey jackknife identities** (`main.tex`, Subsection 6.1,
   lines 336–367): pseudo-values $t_i = (n + 1)\hat{\theta} - n\hat{\theta}_i$, sample-mean
   recovery $t_i = x_i$, jackknife bias-corrected estimate $\hat{\theta}' = (n + 1)\hat{\theta} -
   n\bar{\theta}$, first-order bias formula $\hat{\theta} - \hat{\theta}' = n(\bar{\theta} -
   \hat{\theta})$, and equivalence between the pseudo-value Bessel variance
   $((n + 1)n)^{-1} \sum_i (t_i - \bar{t})^2$ and $(n / (n + 1)) \sum_i (\hat{\theta}_i -
   \bar{\theta})^2$ (–).
2. **Two-sample Arvesen leave-one-out jackknife on $\hat{\theta}$** (`main.tex`, Subsection 6.2,
   lines 370–387): leave-one-out replicates $\hat{\theta}_i^x, \hat{\theta}_j^y$, Arvesen
   pseudo-values $t_i^x = r_i / m$ and $t_j^y = c_j / n$, and exact jackknife invariance
   $\hat{\theta}' = \frac{1}{n + m}(\sum_i t_i^x + \sum_j t_j^y) = \hat{\theta}$ (showing that
   $\hat{\theta}$ has zero leave-one-out jackknife bias).
3. **Arvesen independent-pseudo-value variance formula vs conditional
   Brunner–Munzel LLA variance** (`main.tex`, lines 388–399): exact identity
   $N^{-2}(\sum_i \mathrm{Var}(t_i^x) + \sum_j \mathrm{Var}(t_j^y)) =
   N^{-2}(n\,\mathrm{Var}(r_1)/m^2 + m\,\mathrm{Var}(c_1)/n^2)$, law-of-total-variance
   decomposition $\mathrm{Var}(r_1) = \mathbb{E}[\mathrm{Var}(r_1 \mid Y)] +
   \mathrm{Var}(\mathbb{E}[r_1 \mid Y]) \ge \mathbb{E}[\mathrm{Var}(r_1 \mid Y)]$, and concrete
   $\mathrm{Unif}(0, 1)$ separation witness showing why unconditional $\mathrm{Var}(r_1)$
   strictly exceeds the conditional LLA variance at $y = (0, 0)$ and why `arvesenJackknifeVar`
   differs from `bmVar`.

## Main declarations

- `Papers.arxiv_2609_19986.pseudoValue_besselVar_eq_jackknifeVariance`: equivalence of Tukey's
  pseudo-value sample variance and the replicate variance.
- `Papers.arxiv_2609_19986.bmJackknifeReplicateLeft`,
  `Papers.arxiv_2609_19986.bmJackknifeReplicateRight`,
  `Papers.arxiv_2609_19986.bmJackknifeReplicateLeft_eq_sum`,
  `Papers.arxiv_2609_19986.bmJackknifeReplicateRight_eq_sum`.
- `Papers.arxiv_2609_19986.bmJackknifePseudoValueLeft`,
  `Papers.arxiv_2609_19986.bmJackknifePseudoValueRight`,
  `Papers.arxiv_2609_19986.bmJackknifePseudoValueLeft_eq_bmRowSum_div`,
  `Papers.arxiv_2609_19986.bmJackknifePseudoValueRight_eq_bmColSum_div`.
- `Papers.arxiv_2609_19986.bmJackknifeEstimate`,
  `Papers.arxiv_2609_19986.bmJackknifeEstimate_eq_sampleStochasticSuperiority`.
- `Papers.arxiv_2609_19986.arvesenJackknifeVar`,
  `Papers.arxiv_2609_19986.arvesenJackknifeVar_eq_sum_variance_pseudoValues`,
  `Papers.arxiv_2609_19986.variance_bmSingleRowSum_eq_integral_add`,
  `Papers.arxiv_2609_19986.exists_unconditional_rowVar_gt_conditional`.

## Source correspondence

Anchored to `arXiv:2609.19986`, Section 6 (`main.tex`, lines 330–400):
- Lines 338–366, –:
  `pseudoValue_besselVar_eq_jackknifeVariance` (building on `jackknifePseudoValue_sampleMean`,
  `avg_jackknifePseudoValue_eq_jackknifeBiasCorrected`, `jackknifeBiasCorrected_plugInVariance`).
- Lines 370–387: `bmJackknifeReplicateLeft`, `bmJackknifeReplicateRight`,
  `bmJackknifeReplicateLeft_eq_sum`, `bmJackknifeReplicateRight_eq_sum`,
  `bmJackknifePseudoValueLeft`, `bmJackknifePseudoValueRight`,
  `bmJackknifePseudoValueLeft_eq_bmRowSum_div`, `bmJackknifePseudoValueRight_eq_bmColSum_div`,
  `bmJackknifeEstimate`, `bmJackknifeEstimate_eq_sampleStochasticSuperiority`.
- Lines 388–399, : `arvesenJackknifeVar`,
  `arvesenJackknifeVar_eq_sum_variance_pseudoValues`, `variance_bmSingleRowSum_eq_integral_add`,
  `exists_unconditional_rowVar_gt_conditional`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Finset Set ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2609_19986

/-! ### 1. One-sample jackknife pseudo-value variance identity (`main.tex`, lines 361–362) -/

section OneSampleJackknife

/-- Equivalence between the Bessel sample variance of Tukey pseudo-values
$((n + 1)n)^{-1} \sum_i (t_i - \bar{t})^2$ and the replicate variance
$(n / (n + 1)) \sum_i (\hat{\theta}_i - \bar{\theta})^2$ for $n \ge 1$
(sample size $n + 1 \ge 2$). -/
theorem pseudoValue_besselVar_eq_jackknifeVariance {n : ℕ} {α : Type*} (hn : 0 < n)
    (S : (Fin (n + 1) → α) → ℝ) (T : (Fin n → α) → ℝ) (x : Fin (n + 1) → α) :
    (((n + 1 : ℕ) : ℝ) * (n : ℝ))⁻¹ *
        ∑ i : Fin (n + 1),
          (jackknifePseudoValue S T x i -
            ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1), jackknifePseudoValue S T x k) ^ 2 =
      ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        ∑ i : Fin (n + 1), (jackknifeReplicate T x i - jackknifeMean T x) ^ 2 := by
  have htbar :
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1), jackknifePseudoValue S T x k =
        jackknifeBiasCorrected S T x := by
    simpa [smul_eq_mul] using avg_jackknifePseudoValue_eq_jackknifeBiasCorrected S T x
  rw [htbar, mul_comm ((n + 1 : ℕ) : ℝ) (n : ℝ), pseudoValue_variance_eq_jackknifeVariance hn S T x,
    jackknifeVariance_def]

end OneSampleJackknife

/-! ### 2. Two-sample Arvesen leave-one-out jackknife on $\hat{\theta}$ (`main.tex`,
lines 370–387) -/

section TwoSampleJackknife

/-- Leave-one-out jackknife replicate $\hat{\theta}_i^x$ omitting observation $x_i$ from
$(x_0, \dots, x_n)$ (`main.tex`, line 372). -/
noncomputable def bmJackknifeReplicateLeft {n m : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin m → ℝ)
    (i : Fin (n + 1)) : ℝ :=
  sampleStochasticSuperiority (i.removeNth x) y

/-- Unfolding formula for `bmJackknifeReplicateLeft`. -/
theorem bmJackknifeReplicateLeft_def {n m : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin m → ℝ)
    (i : Fin (n + 1)) :
    bmJackknifeReplicateLeft x y i = sampleStochasticSuperiority (i.removeNth x) y := rfl

/-- Leave-one-out jackknife replicate $\hat{\theta}_j^y$ omitting observation $y_j$ from
$(y_0, \dots, y_m)$ (`main.tex`, line 373). -/
noncomputable def bmJackknifeReplicateRight {n m : ℕ} (x : Fin n → ℝ) (y : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) : ℝ :=
  sampleStochasticSuperiority x (j.removeNth y)

/-- Unfolding formula for `bmJackknifeReplicateRight`. -/
theorem bmJackknifeReplicateRight_def {n m : ℕ} (x : Fin n → ℝ) (y : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    bmJackknifeReplicateRight x y j = sampleStochasticSuperiority x (j.removeNth y) := rfl

/-- Explicit double-sum expansion of $\hat{\theta}_i^x$ (`main.tex`, line 372):
$\hat{\theta}_i^x = \frac{1}{nm} \sum_{k \ne i} \sum_j A_{kj}$ (for sample size $n + 1$). -/
theorem bmJackknifeReplicateLeft_eq_sum {n m : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin m → ℝ)
    (i : Fin (n + 1)) :
    bmJackknifeReplicateLeft x y i =
      (∑ k ∈ Finset.univ.erase i, ∑ j : Fin m, bmMatrix x y k j) /
        ((n : ℝ) * (m : ℝ)) := by
  rw [bmJackknifeReplicateLeft_def, sampleStochasticSuperiority_def, Fintype.card_fin,
    Fintype.card_fin]
  congr 1
  have hsum := Fin.sum_univ_succAbove (fun k : Fin (n + 1) ↦ ∑ j : Fin m, bmMatrix x y k j) i
  have herase := Finset.add_sum_erase Finset.univ
    (fun k : Fin (n + 1) ↦ ∑ j : Fin m, bmMatrix x y k j) (Finset.mem_univ i)
  have hrem : (∑ k : Fin n, ∑ j : Fin m, heaviside (y j - i.removeNth x k)) =
      ∑ k : Fin n, ∑ j : Fin m, bmMatrix x y (i.succAbove k) j := rfl
  linarith

/-- Explicit double-sum expansion of $\hat{\theta}_j^y$ (`main.tex`, line 373):
$\hat{\theta}_j^y = \frac{1}{nm} \sum_i \sum_{k \ne j} A_{ik}$ (for sample size $m + 1$). -/
theorem bmJackknifeReplicateRight_eq_sum {n m : ℕ} (x : Fin n → ℝ) (y : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    bmJackknifeReplicateRight x y j =
      (∑ i : Fin n, ∑ k ∈ Finset.univ.erase j, bmMatrix x y i k) /
        ((n : ℝ) * (m : ℝ)) := by
  rw [bmJackknifeReplicateRight_def, sampleStochasticSuperiority_def, Fintype.card_fin,
    Fintype.card_fin, Finset.sum_comm]
  congr 1
  have hsum : ∑ k : Fin (m + 1), ∑ i : Fin n, bmMatrix x y i k =
      (∑ i : Fin n, bmMatrix x y i j) +
        ∑ k : Fin m, ∑ i : Fin n, bmMatrix x y i (j.succAbove k) :=
    Fin.sum_univ_succAbove (fun k : Fin (m + 1) ↦ ∑ i : Fin n, bmMatrix x y i k) j
  have herase : (∑ i : Fin n, bmMatrix x y i j) +
      ∑ k ∈ Finset.univ.erase j, ∑ i : Fin n, bmMatrix x y i k =
      ∑ k : Fin (m + 1), ∑ i : Fin n, bmMatrix x y i k :=
    Finset.add_sum_erase Finset.univ
      (fun k : Fin (m + 1) ↦ ∑ i : Fin n, bmMatrix x y i k) (Finset.mem_univ j)
  have hrem : (∑ k : Fin m, ∑ i : Fin n, heaviside (j.removeNth y k - x i)) =
      ∑ k : Fin m, ∑ i : Fin n, bmMatrix x y i (j.succAbove k) := rfl
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n))]
  linarith

/-- First-sample Arvesen jackknife pseudo-value $t_i^x = (n + 1)\hat{\theta} - n\hat{\theta}_i^x$
(`main.tex`, line 378, for sample size $n + 1$). -/
noncomputable def bmJackknifePseudoValueLeft {n m : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin m → ℝ)
    (i : Fin (n + 1)) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * sampleStochasticSuperiority x y - (n : ℝ) * bmJackknifeReplicateLeft x y i

/-- Unfolding formula for `bmJackknifePseudoValueLeft`. -/
theorem bmJackknifePseudoValueLeft_def {n m : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin m → ℝ)
    (i : Fin (n + 1)) :
    bmJackknifePseudoValueLeft x y i =
      ((n + 1 : ℕ) : ℝ) * sampleStochasticSuperiority x y -
        (n : ℝ) * bmJackknifeReplicateLeft x y i := rfl

/-- Second-sample Arvesen jackknife pseudo-value $t_j^y = (m + 1)\hat{\theta} - m\hat{\theta}_j^y$
(`main.tex`, line 379, for sample size $m + 1$). -/
noncomputable def bmJackknifePseudoValueRight {n m : ℕ} (x : Fin n → ℝ) (y : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * sampleStochasticSuperiority x y - (m : ℝ) * bmJackknifeReplicateRight x y j

/-- Unfolding formula for `bmJackknifePseudoValueRight`. -/
theorem bmJackknifePseudoValueRight_def {n m : ℕ} (x : Fin n → ℝ) (y : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    bmJackknifePseudoValueRight x y j =
      ((m + 1 : ℕ) : ℝ) * sampleStochasticSuperiority x y -
        (m : ℝ) * bmJackknifeReplicateRight x y j := rfl

/-- **Exact row-sum formula for first-sample Arvesen pseudo-values** (`main.tex`, line 378):
for $n, m \ge 1$, $t_i^x = r_i / m$. -/
theorem bmJackknifePseudoValueLeft_eq_bmRowSum_div {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin (n + 1) → ℝ) (y : Fin m → ℝ) (i : Fin (n + 1)) :
    bmJackknifePseudoValueLeft x y i = bmRowSum x y i / (m : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [bmJackknifePseudoValueLeft_def, sampleStochasticSuperiority_def,
    bmJackknifeReplicateLeft_eq_sum, Fintype.card_fin, Fintype.card_fin]
  have herase :
      (∑ k : Fin (n + 1), ∑ j : Fin m, heaviside (y j - x k)) -
        (∑ k ∈ Finset.univ.erase i, ∑ j : Fin m, bmMatrix x y k j) = bmRowSum x y i := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin (n + 1) ↦ ∑ j : Fin m, bmMatrix x y k j) (Finset.mem_univ i)
    rw [← bmRowSum_def] at hsplit
    change (∑ k : Fin (n + 1), ∑ j : Fin m, bmMatrix x y k j) - _ = _
    linarith
  field_simp [hn0, hm0, hn1]
  linarith

/-- **Exact column-sum formula for second-sample Arvesen pseudo-values** (`main.tex`, line 379):
for $n, m \ge 1$, $t_j^y = c_j / n$. -/
theorem bmJackknifePseudoValueRight_eq_bmColSum_div {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → ℝ) (y : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    bmJackknifePseudoValueRight x y j = bmColSum x y j / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [bmJackknifePseudoValueRight_def, sampleStochasticSuperiority_def,
    bmJackknifeReplicateRight_eq_sum, Fintype.card_fin, Fintype.card_fin]
  have herase :
      (∑ i : Fin n, ∑ k : Fin (m + 1), heaviside (y k - x i)) -
        (∑ i : Fin n, ∑ k ∈ Finset.univ.erase j, bmMatrix x y i k) = bmColSum x y j := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin n))]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin (m + 1) ↦ ∑ i : Fin n, bmMatrix x y i k) (Finset.mem_univ j)
    rw [← bmColSum_def] at hsplit
    change (∑ k : Fin (m + 1), ∑ i : Fin n, bmMatrix x y i k) - _ = _
    linarith
  field_simp [hn0, hm0, hm1]
  linarith

/-- Two-sample Arvesen jackknife estimate
$\hat{\theta}' = \frac{1}{(n + 1) + (m + 1)} (\sum_i t_i^x + \sum_j t_j^y)$
(`main.tex`, line 384). -/
noncomputable def bmJackknifeEstimate {n m : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin (m + 1) → ℝ) : ℝ :=
  ((((n + 1) + (m + 1) : ℕ) : ℝ))⁻¹ *
    ((∑ i : Fin (n + 1), bmJackknifePseudoValueLeft x y i) +
      ∑ j : Fin (m + 1), bmJackknifePseudoValueRight x y j)

/-- Unfolding formula for `bmJackknifeEstimate`. -/
theorem bmJackknifeEstimate_def {n m : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin (m + 1) → ℝ) :
    bmJackknifeEstimate x y =
      ((((n + 1) + (m + 1) : ℕ) : ℝ))⁻¹ *
        ((∑ i : Fin (n + 1), bmJackknifePseudoValueLeft x y i) +
          ∑ j : Fin (m + 1), bmJackknifePseudoValueRight x y j) := rfl

/-- **Exact leave-one-out jackknife unbiasedness of $\hat{\theta}$** (`main.tex`, line 386):
$\hat{\theta}' = \hat{\theta}$, so $\hat{\theta}$ incurs zero leave-one-out jackknife bias. -/
theorem bmJackknifeEstimate_eq_sampleStochasticSuperiority {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin (n + 1) → ℝ) (y : Fin (m + 1) → ℝ) :
    bmJackknifeEstimate x y = sampleStochasticSuperiority x y := by
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hN : (((n + 1) + (m + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_r : ∑ i : Fin (n + 1), bmRowSum x y i =
      ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * sampleStochasticSuperiority x y := by
    have h := (mannWhitneyU_eq_pooledRankSumRight_sub x y).1
    simpa [mannWhitneyU_def, bmRowSum_def, bmMatrix_def] using h
  have hsum_c : ∑ j : Fin (m + 1), bmColSum x y j =
      ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * sampleStochasticSuperiority x y := by
    have h := (mannWhitneyU_eq_pooledRankSumRight_sub x y).1
    rw [mannWhitneyU_def, Finset.sum_comm] at h
    simpa [bmColSum_def, bmMatrix_def] using h
  rw [bmJackknifeEstimate_def]
  simp_rw [bmJackknifePseudoValueLeft_eq_bmRowSum_div hn (Nat.succ_pos m),
    bmJackknifePseudoValueRight_eq_bmColSum_div (Nat.succ_pos n) hm, ← Finset.sum_div,
    hsum_r, hsum_c]
  have h1 : ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * sampleStochasticSuperiority x y /
      ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * sampleStochasticSuperiority x y := by
    field_simp [hm1]
  have h2 : ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * sampleStochasticSuperiority x y /
      ((n + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * sampleStochasticSuperiority x y := by
    field_simp [hn1]
  rw [h1, h2]
  field_simp [hN]
  push_cast; ring

end TwoSampleJackknife

/-! ### 3. Arvesen independent-pseudo-value variance vs conditional LLA variance -/

section ArvesenComparison

/-- Arvesen independent-pseudo-value variance expression (, line 394) for
i.i.d. samples of sizes $n + 1$ and $m + 1$ from $F_x$ and $F_y$:
$\frac{1}{N^2}\left(\frac{(n+1)\mathrm{Var}(r_0)}{(m+1)^2} +
\frac{(m+1)\mathrm{Var}(c_0)}{n+1)^2}\right)$ where $N = (n + 1) + (m + 1)$. -/
noncomputable def arvesenJackknifeVar (n m : ℕ) (Fx Fy : Measure ℝ) : ℝ :=
  let P := (Measure.pi fun _ : Fin (n + 1) ↦ Fx).prod (Measure.pi fun _ : Fin (m + 1) ↦ Fy)
  let N : ℝ := ((n + 1) + (m + 1) : ℕ)
  (N ^ 2)⁻¹ *
    (((n + 1 : ℕ) : ℝ) * Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
        bmRowSum p.1 p.2 0; P] / (((m + 1 : ℕ) : ℝ) ^ 2) +
      ((m + 1 : ℕ) : ℝ) * Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
        bmColSum p.1 p.2 0; P] / (((n + 1 : ℕ) : ℝ) ^ 2))

/-- Unfolding formula for `arvesenJackknifeVar`. -/
theorem arvesenJackknifeVar_def (n m : ℕ) (Fx Fy : Measure ℝ) :
    arvesenJackknifeVar n m Fx Fy =
      let P := (Measure.pi fun _ : Fin (n + 1) ↦ Fx).prod (Measure.pi fun _ : Fin (m + 1) ↦ Fy)
      let N : ℝ := ((n + 1) + (m + 1) : ℕ)
      (N ^ 2)⁻¹ *
        (((n + 1 : ℕ) : ℝ) * Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
            bmRowSum p.1 p.2 0; P] / (((m + 1 : ℕ) : ℝ) ^ 2) +
          ((m + 1 : ℕ) : ℝ) * Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
            bmColSum p.1 p.2 0; P] / (((n + 1 : ℕ) : ℝ) ^ 2)) := rfl

private lemma bmRowSum_meas {n m : ℕ} (i : Fin (n + 1)) :
    Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmRowSum p.1 p.2 i) :=
  Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_heaviside.comp (((measurable_pi_apply j).comp measurable_snd).sub
      ((measurable_pi_apply i).comp measurable_fst))

private lemma bmColSum_meas {n m : ℕ} (j : Fin (m + 1)) :
    Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmColSum p.1 p.2 j) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_heaviside.comp (((measurable_pi_apply j).comp measurable_snd).sub
      ((measurable_pi_apply i).comp measurable_fst))

private lemma variance_bmRowSum_eq_zero {n m : ℕ} (Fx Fy : Measure ℝ)
    [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy] (i : Fin (n + 1)) :
    let P := (Measure.pi fun _ : Fin (n + 1) ↦ Fx).prod (Measure.pi fun _ : Fin (m + 1) ↦ Fy)
    Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmRowSum p.1 p.2 i; P] =
      Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmRowSum p.1 p.2 0; P] := by
  intro P
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
  let Φ : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ≃ᵐ
      (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (π := fun _ : Fin (n + 1) ↦ ℝ) σ).prodCongr
      (MeasurableEquiv.refl _)
  have hmp : MeasurePreserving Φ P P :=
    (measurePreserving_piCongrLeft (μ := fun _ : Fin (n + 1) ↦ Fx) σ).prod
      (MeasurePreserving.id _)
  have hcomp : (fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmRowSum p.1 p.2 i) =
      (fun q : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmRowSum q.1 q.2 0) ∘ Φ := by
    ext p
    have h1 : (Φ p).1 0 = p.1 i := by
      change (MeasurableEquiv.piCongrLeft (π := fun _ : Fin (n + 1) ↦ ℝ) σ) p.1 0 = p.1 i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq, σ]
    have h2 : (Φ p).2 = p.2 := rfl
    simp only [Function.comp_apply, bmRowSum_def, bmMatrix_def, h1, h2]
  rw [hcomp, ← variance_map (by rw [hmp.map_eq]; exact (bmRowSum_meas 0).aemeasurable)
    hmp.measurable.aemeasurable, hmp.map_eq]

private lemma variance_bmColSum_eq_zero {n m : ℕ} (Fx Fy : Measure ℝ)
    [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy] (j : Fin (m + 1)) :
    let P := (Measure.pi fun _ : Fin (n + 1) ↦ Fx).prod (Measure.pi fun _ : Fin (m + 1) ↦ Fy)
    Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmColSum p.1 p.2 j; P] =
      Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmColSum p.1 p.2 0; P] := by
  intro P
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
  let Φ : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ≃ᵐ
      (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.piCongrLeft (π := fun _ : Fin (m + 1) ↦ ℝ) σ)
  have hmp : MeasurePreserving Φ P P :=
    (MeasurePreserving.id _).prod
      (measurePreserving_piCongrLeft (μ := fun _ : Fin (m + 1) ↦ Fy) σ)
  have hcomp : (fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmColSum p.1 p.2 j) =
      (fun q : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmColSum q.1 q.2 0) ∘ Φ := by
    ext p
    have h1 : (Φ p).1 = p.1 := rfl
    have h2 : (Φ p).2 0 = p.2 j := by
      change (MeasurableEquiv.piCongrLeft (π := fun _ : Fin (m + 1) ↦ ℝ) σ) p.2 0 = p.2 j
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq, σ]
    simp only [Function.comp_apply, bmColSum_def, bmMatrix_def, h1, h2]
  rw [hcomp, ← variance_map (by rw [hmp.map_eq]; exact (bmColSum_meas 0).aemeasurable)
    hmp.measurable.aemeasurable, hmp.map_eq]

/-- **Derivation of  from independent pseudo-values** (`main.tex`,
lines 391–394): under i.i.d. draws from probability measures $F_x, F_y$ with $n, m \ge 1$,
$N^{-2}(\sum_i \mathrm{Var}(t_i^x) + \sum_j \mathrm{Var}(t_j^y)) = \mathrm{arvesenJackknifeVar}$. -/
theorem arvesenJackknifeVar_eq_sum_variance_pseudoValues {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (Fx Fy : Measure ℝ) [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy] :
    let P := (Measure.pi fun _ : Fin (n + 1) ↦ Fx).prod (Measure.pi fun _ : Fin (m + 1) ↦ Fy)
    let N : ℝ := ((n + 1) + (m + 1) : ℕ)
    (N ^ 2)⁻¹ *
      ((∑ i : Fin (n + 1), Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
          bmJackknifePseudoValueLeft p.1 p.2 i; P]) +
        ∑ j : Fin (m + 1), Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
          bmJackknifePseudoValueRight p.1 p.2 j; P]) =
      arvesenJackknifeVar n m Fx Fy := by
  intro P N
  have hpi : ∀ i : Fin (n + 1),
      Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmJackknifePseudoValueLeft p.1 p.2 i; P] =
        Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmRowSum p.1 p.2 0; P] /
          (((m + 1 : ℕ) : ℝ) ^ 2) := fun i ↦ by
    have hfn :
        (fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmJackknifePseudoValueLeft p.1 p.2 i) =
          fun p ↦ (((m + 1 : ℕ) : ℝ))⁻¹ * bmRowSum p.1 p.2 i := by
      ext p
      rw [bmJackknifePseudoValueLeft_eq_bmRowSum_div hn (Nat.succ_pos m), div_eq_inv_mul]
    rw [hfn, variance_const_mul, inv_pow, inv_mul_eq_div, variance_bmRowSum_eq_zero Fx Fy i]
  have hpj : ∀ j : Fin (m + 1),
      Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
          bmJackknifePseudoValueRight p.1 p.2 j; P] =
        Var[fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmColSum p.1 p.2 0; P] /
          (((n + 1 : ℕ) : ℝ) ^ 2) := fun j ↦ by
    have hfn :
        (fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ bmJackknifePseudoValueRight p.1 p.2 j) =
          fun p ↦ (((n + 1 : ℕ) : ℝ))⁻¹ * bmColSum p.1 p.2 j := by
      ext p
      rw [bmJackknifePseudoValueRight_eq_bmColSum_div (Nat.succ_pos n) hm, div_eq_inv_mul]
    rw [hfn, variance_const_mul, inv_pow, inv_mul_eq_div, variance_bmColSum_eq_zero Fx Fy j]
  simp_rw [hpi, hpj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_assoc', arvesenJackknifeVar_def]
  dsimp only [P, N]

/-- **Law of Total Variance Decomposition of Unconditional Row-Sum Variance** (`main.tex`,
line 397): $\mathrm{Var}_{(X_1, Y)}(r_1(X_1, Y)) = \mathbb{E}_Y[\mathrm{Var}_{X_1}(r_1(X_1, Y))] +
\mathrm{Var}_Y(\mathbb{E}_{X_1}[r_1(X_1, Y)]) \ge \mathbb{E}_Y[\mathrm{Var}_{X_1}(r_1(X_1, Y))]$.
Thus unconditional $\mathrm{Var}(r_1)$ strictly exceeds the average conditional LLA variance
whenever $\mathbb{E}_{X_1}[r_1(X_1, Y)]$ is non-constant in $Y$. -/
theorem variance_bmSingleRowSum_eq_integral_add {m : ℕ} (Fx Fy : Measure ℝ)
    [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy] :
    let PY := Measure.pi fun _ : Fin m ↦ Fy
    let μY : (Fin m → ℝ) → ℝ := fun y ↦ ∫ u : ℝ, bmSingleRowSum u y ∂Fx
    Var[fun p : ℝ × (Fin m → ℝ) ↦ bmSingleRowSum p.1 p.2; Fx.prod PY] =
      (∫ y : Fin m → ℝ, Var[fun u : ℝ ↦ bmSingleRowSum u y; Fx] ∂PY) +
        Var[μY; PY] := by
  intro PY μY
  have hmeas : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ bmSingleRowSum p.1 p.2) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_heaviside.comp (((measurable_pi_apply j).comp measurable_snd).sub measurable_fst)
  have hLp : MemLp (fun p : ℝ × (Fin m → ℝ) ↦ bmSingleRowSum p.1 p.2) 2 (Fx.prod PY) :=
    MemLp.of_bound hmeas.aestronglyMeasurable (m : ℝ)
      (Filter.Eventually.of_forall fun p ↦ by
        have hmem := bmSingleRowSum_mem_Icc p.1 p.2
        rw [Real.norm_of_nonneg hmem.1]
        simpa [Fintype.card_fin] using hmem.2)
  have hslice_Lp : ∀ y : Fin m → ℝ, MemLp (fun u : ℝ ↦ bmSingleRowSum u y) 2 Fx := fun y ↦
    MemLp.of_bound (measurable_bmSingleRowSum y).aestronglyMeasurable (m : ℝ)
      (Filter.Eventually.of_forall fun u ↦ by
        have hmem := bmSingleRowSum_mem_Icc u y
        rw [Real.norm_of_nonneg hmem.1]
        simpa [Fintype.card_fin] using hmem.2)
  have hμY_meas : Measurable μY :=
    (hmeas.stronglyMeasurable.integral_prod_left').measurable
  have hμY_Lp : MemLp μY 2 PY :=
    MemLp.of_bound hμY_meas.aestronglyMeasurable (m : ℝ)
      (Filter.Eventually.of_forall fun y ↦ by
        have hnn : 0 ≤ μY y := integral_nonneg fun u ↦ (bmSingleRowSum_mem_Icc u y).1
        rw [Real.norm_of_nonneg hnn]
        calc μY y ≤ ∫ _u : ℝ, (m : ℝ) ∂Fx :=
              integral_mono ((hslice_Lp y).integrable one_le_two) (integrable_const _)
                fun u ↦ by simpa [Fintype.card_fin] using (bmSingleRowSum_mem_Icc u y).2
          _ = (m : ℝ) := by simp)
  have hmean_eq : (∫ p, bmSingleRowSum p.1 p.2 ∂(Fx.prod PY)) = ∫ y, μY y ∂PY :=
    integral_prod_symm _ (hLp.integrable one_le_two)
  have hsq_eq : (∫ p, (bmSingleRowSum p.1 p.2) ^ 2 ∂(Fx.prod PY)) =
      ∫ y, (∫ u, (bmSingleRowSum u y) ^ 2 ∂Fx) ∂PY :=
    integral_prod_symm _ hLp.integrable_sq
  have hslice_sq : ∀ y : Fin m → ℝ,
      (∫ u, (bmSingleRowSum u y) ^ 2 ∂Fx) =
        Var[fun u : ℝ ↦ bmSingleRowSum u y; Fx] + (μY y) ^ 2 := fun y ↦ by
    rw [variance_eq_sub (hslice_Lp y)]
    simp only [Pi.pow_apply]
    ring
  have hint_sq_slice :
      Integrable (fun y : Fin m → ℝ ↦ ∫ u : ℝ, (bmSingleRowSum u y) ^ 2 ∂Fx) PY := by
    simpa only [Pi.pow_apply] using hLp.integrable_sq.integral_prod_right
  have hint_var : Integrable (fun y : Fin m → ℝ ↦ Var[fun u : ℝ ↦ bmSingleRowSum u y; Fx]) PY := by
    have heq : (fun y : Fin m → ℝ ↦ Var[fun u : ℝ ↦ bmSingleRowSum u y; Fx]) =
        fun y ↦ (∫ u, (bmSingleRowSum u y) ^ 2 ∂Fx) - (μY y) ^ 2 := by
      ext y
      rw [variance_eq_sub (hslice_Lp y)]
      simp only [Pi.pow_apply]
      rfl
    rw [heq]
    exact hint_sq_slice.sub hμY_Lp.integrable_sq
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply]
  rw [hsq_eq, hmean_eq]
  simp_rw [hslice_sq]
  rw [integral_add hint_var hμY_Lp.integrable_sq, variance_eq_sub hμY_Lp]
  simp only [Pi.pow_apply]
  ring

private lemma rowVar_two_of_uniform (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF_singleton : ∀ x : ℝ, F {x} = 0)
    (hae_Ioc : ∀ᵐ u ∂F, u ∈ Set.Ioc (0 : ℝ) 1)
    (hF_Iio : ∀ u : ℝ, u ≤ 1 → F (Set.Iio u) = ENNReal.ofReal ((u - 0) / (1 - 0)))
    (hint_F : ∀ f : ℝ → ℝ, ∫ u : ℝ, f u ∂F = ∫ u in (0 : ℝ)..1, f u) :
    let PY := Measure.pi fun _ : Fin 2 ↦ F
    Var[fun p : ℝ × (Fin 2 → ℝ) ↦ bmSingleRowSum p.1 p.2; F.prod PY] = 2 / 3 := by
  intro PY
  have hdecomp : (fun p : ℝ × (Fin 2 → ℝ) ↦ bmSingleRowSum p.1 p.2) =
      (fun p : ℝ × (Fin 2 → ℝ) ↦ heaviside (p.2 0 - p.1)) +
        (fun p : ℝ × (Fin 2 → ℝ) ↦ heaviside (p.2 1 - p.1)) := by
    ext p; simp [bmSingleRowSum_def, Fin.sum_univ_two]
  have h0Lp : MemLp (fun p : ℝ × (Fin 2 → ℝ) ↦ heaviside (p.2 0 - p.1)) 2 (F.prod PY) :=
    MemLp.of_bound
      (measurable_heaviside.comp
        ((((measurable_pi_apply 0).comp measurable_snd).sub measurable_fst :
          Measurable fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0 - p.1))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (heaviside_nonneg _)]; exact heaviside_le_one _)
  have h1Lp : MemLp (fun p : ℝ × (Fin 2 → ℝ) ↦ heaviside (p.2 1 - p.1)) 2 (F.prod PY) :=
    MemLp.of_bound
      (measurable_heaviside.comp
        ((((measurable_pi_apply 1).comp measurable_snd).sub measurable_fst :
          Measurable fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1 - p.1))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (heaviside_nonneg _)]; exact heaviside_le_one _)
  have hterm_var : ∀ j : Fin 2,
      Var[fun p : ℝ × (Fin 2 → ℝ) ↦ heaviside (p.2 j - p.1); F.prod PY] = 1 / 4 := fun j ↦ by
    have hmp : MeasurePreserving (fun p : ℝ × (Fin 2 → ℝ) ↦ (p.1, p.2 j))
        (F.prod PY) (F.prod F) :=
      (MeasurePreserving.id F).prod (measurePreserving_eval (fun _ : Fin 2 ↦ F) j)
    have hcomp : (fun p : ℝ × (Fin 2 → ℝ) ↦ heaviside (p.2 j - p.1)) =
        (fun q : ℝ × ℝ ↦ heaviside (q.2 - q.1)) ∘ (fun p ↦ (p.1, p.2 j)) := rfl
    have hqLp : MemLp (fun q : ℝ × ℝ ↦ heaviside (q.2 - q.1)) 2 (F.prod F) :=
      MemLp.of_bound
        (measurable_heaviside.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun q ↦ by
          rw [Real.norm_of_nonneg (heaviside_nonneg _)]; exact heaviside_le_one _)
    have hvar_eq :
        Var[fun p : ℝ × (Fin 2 → ℝ) ↦ heaviside (p.2 j - p.1); F.prod PY] =
          Var[fun q : ℝ × ℝ ↦ heaviside (q.2 - q.1); F.prod F] := by
      rw [hcomp, ← variance_map (by rw [hmp.map_eq]; exact hqLp.aemeasurable)
        hmp.measurable.aemeasurable, hmp.map_eq]
    rw [hvar_eq, variance_eq_sub hqLp]
    have hmean_q : ∫ q : ℝ × ℝ, heaviside (q.2 - q.1) ∂(F.prod F) = 1 / 2 := by
      simp_rw [heaviside_sub_eq_rocIndicator]
      exact stochasticSuperiority_self F
    have hsq_q : (fun q : ℝ × ℝ ↦ heaviside (q.2 - q.1) ^ 2) =ᵐ[F.prod F]
        fun q : ℝ × ℝ ↦ heaviside (q.2 - q.1) := by
      have hdiag0 : (F.prod F) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
        rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
        have hsing : ∀ x : ℝ, F (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := fun x ↦ by
          have hpre : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
          rw [hpre]
          exact hF_singleton x
        simp_rw [hsing, lintegral_zero]
      have hae : ∀ᵐ q ∂F.prod F, q.1 ≠ q.2 := by
        rw [ae_iff]
        have hset : {q : ℝ × ℝ | ¬ q.1 ≠ q.2} = {q : ℝ × ℝ | q.1 = q.2} := by ext q; simp
        rwa [hset]
      exact hae.mono fun q hq ↦ by
        dsimp only
        rcases lt_or_gt_of_ne hq with hlt | hgt
        · rw [heaviside_of_pos (sub_pos.mpr hlt)]; norm_num
        · rw [heaviside_of_neg (sub_neg.mpr hgt)]; norm_num
    simp only [Pi.pow_apply]
    rw [integral_congr_ae hsq_q, hmean_q]
    norm_num
  have hcov : covariance (fun p : ℝ × (Fin 2 → ℝ) ↦ heaviside (p.2 0 - p.1))
      (fun p : ℝ × (Fin 2 → ℝ) ↦ heaviside (p.2 1 - p.1)) (F.prod PY) = 1 / 12 := by
    have hmean : ∀ j : Fin 2,
        ∫ p : ℝ × (Fin 2 → ℝ), heaviside (p.2 j - p.1) ∂(F.prod PY) = 1 / 2 := fun j ↦ by
      have hmp : MeasurePreserving (fun p : ℝ × (Fin 2 → ℝ) ↦ (p.1, p.2 j))
          (F.prod PY) (F.prod F) :=
        (MeasurePreserving.id F).prod (measurePreserving_eval (fun _ : Fin 2 ↦ F) j)
      have hcomp : (fun p : ℝ × (Fin 2 → ℝ) ↦ heaviside (p.2 j - p.1)) =
          fun p : ℝ × (Fin 2 → ℝ) ↦
            (fun q : ℝ × ℝ ↦ heaviside (q.2 - q.1)) ((p.1, p.2 j)) := rfl
      have hq_meas : Measurable (fun q : ℝ × ℝ ↦ heaviside (q.2 - q.1)) :=
        measurable_heaviside.comp (measurable_snd.sub measurable_fst)
      rw [hcomp, ← integral_map hmp.measurable.aemeasurable hq_meas.aestronglyMeasurable,
        hmp.map_eq]
      simp_rw [heaviside_sub_eq_rocIndicator]
      exact stochasticSuperiority_self F
    have hprod_int :
        Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦
          heaviside (p.2 0 - p.1) * heaviside (p.2 1 - p.1)) (F.prod PY) :=
      Integrable.of_bound
        (((measurable_heaviside.comp
          ((((measurable_pi_apply 0).comp measurable_snd).sub measurable_fst :
            Measurable fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0 - p.1))).mul
            (measurable_heaviside.comp
              ((((measurable_pi_apply 1).comp measurable_snd).sub measurable_fst :
                Measurable fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1 - p.1)))).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (heaviside_nonneg _) (heaviside_nonneg _))]
          nlinarith [heaviside_nonneg (p.2 0 - p.1), heaviside_le_one (p.2 0 - p.1),
            heaviside_nonneg (p.2 1 - p.1), heaviside_le_one (p.2 1 - p.1)])
    rw [covariance_eq_sub h0Lp h1Lp]
    simp only [Pi.mul_apply]
    rw [hmean 0, hmean 1, integral_prod _ hprod_int]
    have hinner : ∀ u : ℝ, u ∈ Set.Ioc 0 1 →
        (∫ y : Fin 2 → ℝ, heaviside (y 0 - u) * heaviside (y 1 - u) ∂PY) = (1 - u) ^ 2 :=
      fun u hu ↦ by
        have hfac :
            (∫ y : Fin 2 → ℝ, heaviside (y 0 - u) * heaviside (y 1 - u) ∂PY) =
              (∫ v : ℝ, heaviside (v - u) ∂F) * (∫ v : ℝ, heaviside (v - u) ∂F) := by
          have hprod :
              (∫ y : Fin 2 → ℝ, ∏ j : Fin 2, heaviside (y j - u) ∂PY) =
                ∏ j : Fin 2, ∫ v : ℝ, heaviside (v - u) ∂F :=
            integral_fintype_prod_eq_prod (fun (_ : Fin 2) (v : ℝ) ↦ heaviside (v - u))
          simpa only [Fin.prod_univ_two] using hprod
        have heval : (∫ v : ℝ, heaviside (v - u) ∂F) = 1 - u := by
          have hae_ind : (fun v : ℝ ↦ heaviside (v - u)) =ᵐ[F]
              (Set.Ioi u).indicator (fun _ ↦ (1 : ℝ)) := by
            have hne : ∀ᵐ v ∂F, v ≠ u := by
              rw [ae_iff]
              have hs : {v : ℝ | ¬ v ≠ u} = {u} := by ext v; simp
              rw [hs]
              exact hF_singleton u
            exact hne.mono fun v hv ↦ by
              simp only [Set.indicator_apply, Set.mem_Ioi]
              rcases lt_or_gt_of_ne hv with hlt | hgt
              · rw [heaviside_of_neg (sub_neg.mpr hlt),
                  ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hlt.le h).elim)]
              · rw [heaviside_of_pos (sub_pos.mpr hgt),
                  ite_eq_left_iff.mpr (fun h ↦ (h hgt).elim)]
          rw [integral_congr_ae hae_ind, integral_indicator measurableSet_Ioi,
            setIntegral_const, Measure.real,
            show Set.Ioi u = (Set.Iic u)ᶜ from Set.compl_Iic.symm,
            measure_compl measurableSet_Iic (measure_ne_top F _), measure_univ]
          have hIic : F (Set.Iic u) = F (Set.Iio u) := by
            rw [← Set.Iio_union_right]
            exact le_antisymm ((measure_union_le _ _).trans_eq (by simp [hF_singleton u]))
              (measure_mono Set.subset_union_left)
          rw [hIic, hF_Iio u hu.2]
          simp only [sub_zero, div_one, ENNReal.toReal_sub_of_le
            (ENNReal.ofReal_le_one.mpr hu.2) ENNReal.one_ne_top, ENNReal.toReal_one,
            ENNReal.toReal_ofReal hu.1.le, smul_eq_mul, mul_one]
        rw [hfac, heval, sq]
    rw [integral_congr_ae (hae_Ioc.mono fun u hu ↦ hinner u hu), hint_F]
    have hsub : (fun u : ℝ ↦ (1 - u) ^ 2) = fun u : ℝ ↦ 1 - 2 * u + u ^ 2 := by ext u; ring
    have hint_lin : IntervalIntegrable (fun u : ℝ ↦ 2 * u) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [hsub, intervalIntegral.integral_add
      (intervalIntegrable_const.sub hint_lin)
      ((continuous_pow 2).intervalIntegrable 0 1),
      intervalIntegral.integral_sub intervalIntegrable_const hint_lin,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
  rw [hdecomp, variance_add h0Lp h1Lp, hterm_var 0, hterm_var 1, hcov]
  norm_num

/-- **Concrete separation witness between unconditional and conditional row-sum variance**
(`main.tex`, line 397): for $F_x = F_y = \mathrm{Unif}(0, 1)$ and $m = 2$,
- at $y = (0, 0)$, the conditional LLA variance $\mathrm{Var}_{X' \sim F_x}(r'(X', y))$ equals $0$;
- at $y = (1/2, 1/2)$, the conditional LLA variance $\mathrm{Var}_{X' \sim F_x}(r'(X', y))$ equals
  $1$, whereas the unconditional variance $\mathrm{Var}_{(X_1, Y)}(r_1(X_1, Y))$ equals $2 / 3$
  (strictly exceeding the conditional variance at $y = (0, 0)$ and strictly below the conditional
  variance at $y = (1/2, 1/2)$). -/
theorem exists_unconditional_rowVar_gt_conditional :
    let F : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let PY := Measure.pi fun _ : Fin 2 ↦ F
    Var[fun u : ℝ ↦ bmSingleRowSum u (![0, 0] : Fin 2 → ℝ); F] = 0 ∧
    Var[fun u : ℝ ↦ bmSingleRowSum u (![1 / 2, 1 / 2] : Fin 2 → ℝ); F] = 1 ∧
    Var[fun p : ℝ × (Fin 2 → ℝ) ↦ bmSingleRowSum p.1 p.2; F.prod PY] = 2 / 3 := by
  intro F PY
  have hF_prob : IsProbabilityMeasure F :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hF_singleton : ∀ x : ℝ, F {x} = 0 := fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply]
    exact mul_eq_zero.mpr (Or.inr (measure_mono_null Set.inter_subset_left (measure_singleton x)))
  have h0 : (fun u : ℝ ↦ bmSingleRowSum u (![0, 0] : Fin 2 → ℝ)) =ᵐ[F] fun _ ↦ (0 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with u hu
    simp only [bmSingleRowSum_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [heaviside_of_neg (by linarith [hu.1]), add_zero]
  have hv0 : Var[fun u : ℝ ↦ bmSingleRowSum u (![0, 0] : Fin 2 → ℝ); F] = 0 := by
    rw [variance_congr h0]; exact variance_zero F
  let indHalf : ℝ → ℝ := (Set.Iio (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have hhalf : (fun u : ℝ ↦ bmSingleRowSum u (![1 / 2, 1 / 2] : Fin 2 → ℝ)) =ᵐ[F]
      fun u ↦ 2 * indHalf u := by
    have hne : ∀ᵐ u ∂F, u ≠ (1 / 2 : ℝ) := by
      rw [ae_iff]
      have hs : {u : ℝ | ¬ u ≠ (1 / 2 : ℝ)} = {1 / 2} := by ext u; simp
      rw [hs]
      exact hF_singleton (1 / 2)
    filter_upwards [hne] with u hu
    simp only [bmSingleRowSum_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      indHalf, Set.indicator_apply, Set.mem_Iio]
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · rw [heaviside_of_pos (sub_pos.mpr hlt), ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]; ring
    · rw [heaviside_of_neg (sub_neg.mpr hgt),
        ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hgt.le h).elim)]; ring
  have hindHalf_Lp : MemLp indHalf 2 F :=
    MemLp.of_bound
      ((measurable_const.indicator measurableSet_Iio).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun u ↦ by
        simp only [indHalf, Set.indicator_apply]
        split_ifs <;> norm_num)
  have hindHalf_mean : ∫ u : ℝ, indHalf u ∂F = 1 / 2 := by
    simp only [indHalf]
    rw [integral_indicator measurableSet_Iio, setIntegral_const, Measure.real,
      TauCeti.Probability.uniformMeasure_Iio zero_lt_one (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    norm_num [ENNReal.toReal_ofReal]
  have hindHalf_var : Var[indHalf; F] = 1 / 4 := by
    have hsq : indHalf ^ 2 = indHalf := by
      ext u; simp only [Pi.pow_apply, indHalf, Set.indicator_apply]; split_ifs <;> norm_num
    rw [variance_eq_sub hindHalf_Lp, hsq, hindHalf_mean]
    norm_num
  have hvhalf : Var[fun u : ℝ ↦ bmSingleRowSum u (![1 / 2, 1 / 2] : Fin 2 → ℝ); F] = 1 := by
    rw [variance_congr hhalf, variance_const_mul, hindHalf_var]
    norm_num
  have huncond : Var[fun p : ℝ × (Fin 2 → ℝ) ↦ bmSingleRowSum p.1 p.2; F.prod PY] = 2 / 3 :=
    rowVar_two_of_uniform F hF_singleton TauCeti.Probability.ae_mem_Ioc_uniformMeasure
      (fun u hu ↦ TauCeti.Probability.uniformMeasure_Iio zero_lt_one hu)
      (fun f ↦ by simpa using TauCeti.Probability.integral_uniformMeasure zero_le_one f)
  exact ⟨hv0, hvhalf, huncond⟩

end ArvesenComparison

end Papers.arxiv_2609_19986
