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
# Rank-Based Unbiased Variance Estimation for the Schüürhuis–Konietschke–Brunner $C^2$ Test

Formalizes the cross-group tie count and Brunner–Konietschke unbiased variance estimator
$\tilde{s}^2$ in Section 3 ("The $C^2$ test", `main.tex`, lines 198–217) of Makito Oku,
*Revisiting the Brunner-Munzel test from the viewpoint of local linear approximation*
(`arXiv:2609.19986`), covering:

1. **Cross-group tie count and unbiased variance estimator**
   (`Papers.arxiv_2609_19986.crossTieCount`, `Papers.arxiv_2609_19986.cSquaredVar`): both
   equivalent algebraic forms of $\tilde{s}^2$, exact finite-sample
   unbiasedness $\mathbb{E}[\tilde{s}^2] = \mathrm{Var}(\hat{\theta})$ under arbitrary independent
   i.i.d. Borel probability laws $F_x, F_y$ (discrete, continuous, or mixed) for $n, m \ge 2$.
2. **Sharp deterministic range** (`Papers.arxiv_2609_19986.cSquaredVar_nonneg`,
   `Papers.arxiv_2609_19986.cSquaredVar_le`, `Papers.arxiv_2609_19986.cSquaredVar_mem_Icc`,
   `Papers.arxiv_2609_19986.exists_cSquaredVar_eq_upper_bound`): $0 \le \tilde{s}^2 \le
   \hat{\theta}(1 - \hat{\theta}) / (\min(n, m) - 1)$ and concrete boundary attainment.

## Main declarations

- `Papers.arxiv_2609_19986.crossTieCount`, `Papers.arxiv_2609_19986.cSquaredVar`,
  `Papers.arxiv_2609_19986.cSquaredVar_eq_alt`: tie count $t_{xy}$ and both forms of
  $\tilde{s}^2$.
- `Papers.arxiv_2609_19986.integral_cSquaredVar_eq_variance`: exact finite-sample unbiasedness
  $\mathbb{E}[\tilde{s}^2] = \mathrm{Var}(\hat{\theta})$ for $n, m \ge 2$.
- `Papers.arxiv_2609_19986.cSquaredVar_comp_equiv`, `Papers.arxiv_2609_19986.cSquaredVar_swap`,
  `Papers.arxiv_2609_19986.cSquaredVar_nonneg`, `Papers.arxiv_2609_19986.cSquaredVar_le`,
  `Papers.arxiv_2609_19986.cSquaredVar_mem_Icc`,
  `Papers.arxiv_2609_19986.exists_cSquaredVar_eq_upper_bound`: symmetry, deterministic bounds
  $0 \le \tilde{s}^2 \le \hat{\theta}(1 - \hat{\theta}) / (\min(n, m) - 1)$, and sharpness.

## Source correspondence

Anchored to `arXiv:2609.19986`, Section 3 (`main.tex`, lines 198–217):
- Lines 202–213, : `crossTieCount`, `cSquaredVar`, `cSquaredVar_eq_alt`.
- Lines 214–217: `integral_cSquaredVar_eq_variance`, `cSquaredVar_nonneg`, `cSquaredVar_le`,
  `cSquaredVar_mem_Icc`, `exists_cSquaredVar_eq_upper_bound`.

## Formalization notes

None (see `CSquaredInference.lean` and `README.md` (`## Formalization Notes`) for the confidence
interval / $p$-value discrepancy on line 240).
-/

@[expose] public section

open MeasureTheory Finset Set TauCeti ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_19986

/-! ### 1. Cross-group tie count and the unbiased variance estimator $\tilde{s}^2$ -/

section UnbiasedVarianceEstimator

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Number of cross-sample ties $t_{xy} = \sum_i \sum_j I(x_i = y_j)$ (`main.tex`, line 209). -/
noncomputable def crossTieCount (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  ∑ i : ι₁, ∑ j : ι₂, if x i = y j then 1 else 0

/-- Unfolding formula for `crossTieCount`. -/
theorem crossTieCount_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    crossTieCount x y = ∑ i : ι₁, ∑ j : ι₂, if x i = y j then 1 else 0 := rfl

/-- `crossTieCount` is nonnegative. -/
@[simp]
theorem crossTieCount_nonneg (x : ι₁ → ℝ) (y : ι₂ → ℝ) : 0 ≤ crossTieCount x y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- Pointwise quadratic identity `heaviside v ^ 2 = heaviside v - (1 / 4) * I(v = 0)`. -/
theorem heaviside_sq_eq (v : ℝ) :
    heaviside v ^ 2 = heaviside v - (1 / 4 : ℝ) * (if v = 0 then 1 else 0) := by
  rcases lt_trichotomy v 0 with h | rfl | h
  · simp [heaviside_of_neg h, h.ne]
  · simp [heaviside_zero]; norm_num
  · simp [heaviside_of_pos h, h.ne']

/-- Sum of squared pairwise Heaviside comparisons in terms of $\hat{\theta}$ and $t_{xy}$:
$\sum_i \sum_j H(y_j - x_i)^2 = nm \hat{\theta} - t_{xy} / 4$. -/
theorem sum_heaviside_sq_eq (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    ∑ i : ι₁, ∑ j : ι₂, heaviside (y j - x i) ^ 2 =
      (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * sampleStochasticSuperiority x y -
        crossTieCount x y / 4 := by
  have hterm : ∀ (i : ι₁) (j : ι₂),
      heaviside (y j - x i) ^ 2 =
        heaviside (y j - x i) - (1 / 4 : ℝ) * (if x i = y j then 1 else 0) := fun i j ↦ by
    rw [heaviside_sq_eq]
    congr 3
    exact propext ⟨fun h : y j - x i = 0 ↦ (sub_eq_zero.mp h).symm,
      fun h : x i = y j ↦ sub_eq_zero.mpr h.symm⟩
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← crossTieCount_def]
  have h1 := (mannWhitneyU_eq_pooledRankSumRight_sub x y).1
  rw [mannWhitneyU_def] at h1
  linarith

/-- Brunner–Konietschke (2025) unbiased variance estimator $\tilde{s}^2$ (`main.tex`, line 204):
$\tilde{s}^2 = \frac{(n - 1) s_x^2 + (m - 1) s_y^2 - nm \hat{\theta}(1 - \hat{\theta}) +
t_{xy} / 4}{n(n - 1)m(m - 1)}$. -/
noncomputable def cSquaredVar (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  let n : ℝ := Fintype.card ι₁
  let m : ℝ := Fintype.card ι₂
  let θ := sampleStochasticSuperiority x y
  ((n - 1) * bmVarX x y + (m - 1) * bmVarY x y - n * m * θ * (1 - θ) + crossTieCount x y / 4) /
    (n * (n - 1) * m * (m - 1))

/-- Unfolding formula for `cSquaredVar`. -/
theorem cSquaredVar_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredVar x y =
      (((Fintype.card ι₁ : ℝ) - 1) * bmVarX x y +
          ((Fintype.card ι₂ : ℝ) - 1) * bmVarY x y -
          (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) *
            sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y) +
          crossTieCount x y / 4) /
        ((Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) - 1) *
          (Fintype.card ι₂ : ℝ) * ((Fintype.card ι₂ : ℝ) - 1)) := rfl

/-- Equivalent four-term decomposition of $\tilde{s}^2$ (, line 205) for
$n, m \ge 2$. -/
theorem cSquaredVar_eq_alt (hn : 2 ≤ Fintype.card ι₁) (hm : 2 ≤ Fintype.card ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredVar x y =
      bmVarX x y / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * ((Fintype.card ι₂ : ℝ) - 1)) +
        bmVarY x y /
          ((Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) - 1) * (Fintype.card ι₂ : ℝ)) -
        sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y) /
          (((Fintype.card ι₁ : ℝ) - 1) * ((Fintype.card ι₂ : ℝ) - 1)) +
        crossTieCount x y /
          (4 * (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) - 1) *
            (Fintype.card ι₂ : ℝ) * ((Fintype.card ι₂ : ℝ) - 1)) := by
  set n : ℝ := (Fintype.card ι₁ : ℝ)
  set m : ℝ := (Fintype.card ι₂ : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hm2 : (2 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm
  have hn0 : n ≠ 0 := by linarith
  have hm0 : m ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have hm1 : m - 1 ≠ 0 := by linarith
  rw [cSquaredVar_def]
  change ((n - 1) * bmVarX x y + (m - 1) * bmVarY x y -
      n * m * sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y) +
      crossTieCount x y / 4) / (n * (n - 1) * m * (m - 1)) = _
  field_simp [hn0, hm0, hn1, hm1]

/-- Expresses the numerator of $\tilde{s}^2$ for $n, m \ge 2$ in terms of centered row sums
$r_i - m\hat{\theta}$, centered column sums $c_j - n\hat{\theta}$, and centered entries
$A_{ij} - \hat{\theta}$. -/
theorem numerator_cSquaredVar_eq_interaction {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hn : 2 ≤ Fintype.card ι₁) (hm : 2 ≤ Fintype.card ι₂) :
    let n : ℝ := Fintype.card ι₁
    let m : ℝ := Fintype.card ι₂
    let θ := sampleStochasticSuperiority x y
    let A : ι₁ → ι₂ → ℝ := fun i j ↦ heaviside (y j - x i)
    let r : ι₁ → ℝ := fun i ↦ ∑ j : ι₂, A i j
    let c : ι₂ → ℝ := fun j ↦ ∑ i : ι₁, A i j
    ((n - 1) * bmVarX x y + (m - 1) * bmVarY x y - n * m * θ * (1 - θ) +
        crossTieCount x y / 4) =
      (∑ i : ι₁, (r i - m * θ) ^ 2) + (∑ j : ι₂, (c j - n * θ) ^ 2) -
        ∑ i : ι₁, ∑ j : ι₂, (A i j - θ) ^ 2 := by
  intro n m θ A r c
  have hn2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hm2 : (2 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have hm1 : m - 1 ≠ 0 := by linarith
  have hsumA : ∑ i : ι₁, ∑ j : ι₂, A i j = n * m * θ := by
    have h := (mannWhitneyU_eq_pooledRankSumRight_sub x y).1
    simpa [mannWhitneyU_def, A, n, m, θ] using h
  have hsum_r : ∑ i : ι₁, r i = n * m * θ := hsumA
  have hsum_c : ∑ j : ι₂, c j = n * m * θ := by rw [← hsumA, Finset.sum_comm]
  have hsx_eq : (n - 1) * bmVarX x y = ∑ i : ι₁, (r i - m * θ) ^ 2 := by
    rw [bmVarX_eq_besselSampleVar, besselSampleVar_def]
    change (n - 1) * ((n - 1)⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hn1, one_mul]
    have hdiff : ∀ i : ι₁, pooledRankLeft x y i - midrank x i = m - r i := fun i ↦ by
      have h2 := (sum_heaviside_sub_eq_midrank_sub_pooledRankLeft x y i).2
      change r i = m - (pooledRankLeft x y i - midrank x i) at h2
      linarith
    simp_rw [hdiff]
    have hmean : n⁻¹ * (∑ k : ι₁, (m - r k)) = m - m * θ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_r]
      change n⁻¹ * (n * m - n * m * θ) = m - m * θ
      field_simp [hn_pos.ne']
    rw [hmean]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsy_eq : (m - 1) * bmVarY x y = ∑ j : ι₂, (c j - n * θ) ^ 2 := by
    rw [bmVarY_eq_besselSampleVar, besselSampleVar_def]
    change (m - 1) * ((m - 1)⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hm1, one_mul]
    have hdiff : ∀ j : ι₂, pooledRankRight x y j - midrank y j = c j :=
      fun j ↦ (sum_heaviside_sub_eq_pooledRankRight_sub_midrank x y j).symm
    simp_rw [hdiff]
    have hmean : m⁻¹ * (∑ k : ι₂, c k) = n * θ := by
      rw [hsum_c]; field_simp [hm_pos.ne']
    rw [hmean]
  have hAsq : ∑ i : ι₁, ∑ j : ι₂, (A i j - θ) ^ 2 =
      n * m * θ * (1 - θ) - crossTieCount x y / 4 := by
    have hexp : ∀ (i : ι₁) (j : ι₂), (A i j - θ) ^ 2 = A i j ^ 2 - 2 * θ * A i j + θ ^ 2 :=
      fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hconst : ∑ _i : ι₁, ∑ _j : ι₂, θ ^ 2 = n * m * θ ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n, m]; ring
    rw [sum_heaviside_sq_eq, hsumA, hconst]
    ring
  rw [hsx_eq, hsy_eq, hAsq]
  ring

/-- Exact $U$-statistic cross-product expansion of $\tilde{s}^2$: for $n, m \ge 2$,
$\tilde{s}^2 = \hat{\theta}^2 - \frac{1}{n(n - 1)m(m - 1)}
\sum_{i_1 \ne i_2} \sum_{j_1 \ne j_2} A_{i_1 j_1} A_{i_2 j_2}$. -/
theorem cSquaredVar_eq_sq_sub_disjoint_avg [DecidableEq ι₁] [DecidableEq ι₂]
    (hn : 2 ≤ Fintype.card ι₁) (hm : 2 ≤ Fintype.card ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredVar x y =
      sampleStochasticSuperiority x y ^ 2 -
        (∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
            heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂)) /
          ((Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) - 1) *
            (Fintype.card ι₂ : ℝ) * ((Fintype.card ι₂ : ℝ) - 1)) := by
  set n : ℝ := (Fintype.card ι₁ : ℝ)
  set m : ℝ := (Fintype.card ι₂ : ℝ)
  set θ := sampleStochasticSuperiority x y
  let A : ι₁ → ι₂ → ℝ := fun i j ↦ heaviside (y j - x i)
  let r : ι₁ → ℝ := fun i ↦ ∑ j : ι₂, A i j
  let c : ι₂ → ℝ := fun j ↦ ∑ i : ι₁, A i j
  have hn2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hm2 : (2 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hm1_pos : (0 : ℝ) < m - 1 := by linarith
  have hden : n * (n - 1) * m * (m - 1) ≠ 0 := by positivity
  have hsumA : ∑ i : ι₁, ∑ j : ι₂, A i j = n * m * θ := by
    have h := (mannWhitneyU_eq_pooledRankSumRight_sub x y).1
    simpa [mannWhitneyU_def, A, n, m, θ] using h
  have hr_expand : ∑ i : ι₁, (r i - m * θ) ^ 2 = (∑ i : ι₁, r i ^ 2) - n * m ^ 2 * θ ^ 2 := by
    have h1 : ∀ i : ι₁, (r i - m * θ) ^ 2 = r i ^ 2 - 2 * m * θ * r i + m ^ 2 * θ ^ 2 :=
      fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ]
    simp only [nsmul_eq_mul]
    change (∑ i : ι₁, r i ^ 2) - 2 * m * θ * (∑ i : ι₁, r i) + m ^ 2 * (n * θ ^ 2) = _
    rw [hsumA]; ring
  have hc_expand : ∑ j : ι₂, (c j - n * θ) ^ 2 = (∑ j : ι₂, c j ^ 2) - m * n ^ 2 * θ ^ 2 := by
    have hsum_c : ∑ j : ι₂, c j = n * m * θ := by rw [← hsumA, Finset.sum_comm]
    have h1 : ∀ j : ι₂, (c j - n * θ) ^ 2 = c j ^ 2 - 2 * n * θ * c j + n ^ 2 * θ ^ 2 :=
      fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_c,
      Finset.sum_const, Finset.card_univ]
    simp only [nsmul_eq_mul]
    change (∑ j : ι₂, c j ^ 2) - 2 * n * θ * (n * m * θ) + n ^ 2 * (m * θ ^ 2) = _
    ring
  have hA_expand : ∑ i : ι₁, ∑ j : ι₂, (A i j - θ) ^ 2 =
      (∑ i : ι₁, ∑ j : ι₂, A i j ^ 2) - n * m * θ ^ 2 := by
    have h1 : ∀ (i : ι₁) (j : ι₂), (A i j - θ) ^ 2 = A i j ^ 2 - 2 * θ * A i j + θ ^ 2 :=
      fun _ _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumA,
      Finset.sum_const, Finset.card_univ]
    simp only [nsmul_eq_mul]
    change (∑ i : ι₁, ∑ j : ι₂, A i j ^ 2) - 2 * θ * (n * m * θ) + n * (m * θ ^ 2) = _
    ring
  have hdisj : ∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁,
      ∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂ =
      (n * m * θ) ^ 2 - (∑ i : ι₁, r i ^ 2) - (∑ j : ι₂, c j ^ 2) +
        ∑ i : ι₁, ∑ j : ι₂, A i j ^ 2 := by
    have hinner_j : ∀ (i₁ i₂ : ι₁),
        (∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂) =
          r i₁ * r i₂ - ∑ j : ι₂, A i₁ j * A i₂ j := fun i₁ i₂ ↦ by
      have hj1 : ∀ j₁ : ι₂, (∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂) =
          A i₁ j₁ * r i₂ - A i₁ j₁ * A i₂ j₁ := fun j₁ ↦ by
        have := Finset.add_sum_erase Finset.univ (fun j₂ ↦ A i₁ j₁ * A i₂ j₂) (Finset.mem_univ j₁)
        have hrhs : (∑ j₂ : ι₂, A i₁ j₁ * A i₂ j₂) = A i₁ j₁ * r i₂ := by
          rw [← Finset.mul_sum]
        linarith
      simp_rw [hj1, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    simp_rw [hinner_j, Finset.sum_sub_distrib]
    have h1 : (∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁, r i₁ * r i₂) =
        (n * m * θ) ^ 2 - ∑ i : ι₁, r i ^ 2 := by
      have hi1 : ∀ i₁ : ι₁, (∑ i₂ ∈ Finset.univ.erase i₁, r i₁ * r i₂) =
          r i₁ * (n * m * θ) - r i₁ ^ 2 := fun i₁ ↦ by
        have := Finset.add_sum_erase Finset.univ (fun i₂ ↦ r i₁ * r i₂) (Finset.mem_univ i₁)
        have hrhs : (∑ i₂ : ι₁, r i₁ * r i₂) = r i₁ * (n * m * θ) := by
          rw [← Finset.mul_sum, hsumA]
        linarith [show r i₁ * r i₁ = r i₁ ^ 2 by ring]
      simp_rw [hi1, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change (∑ i : ι₁, r i) * (n * m * θ) - ∑ i : ι₁, r i ^ 2 = _
      rw [hsumA]; ring
    have h2 : (∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j : ι₂, A i₁ j * A i₂ j) =
        (∑ j : ι₂, c j ^ 2) - ∑ i : ι₁, ∑ j : ι₂, A i j ^ 2 := by
      simp_rw [Finset.sum_comm (s := Finset.univ.erase _)]
      rw [Finset.sum_comm]
      have hj : ∀ j : ι₂, (∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j * A i₂ j) =
          c j ^ 2 - ∑ i : ι₁, A i j ^ 2 := fun j ↦ by
        have hi : ∀ i₁ : ι₁, (∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j * A i₂ j) =
            A i₁ j * c j - A i₁ j ^ 2 := fun i₁ ↦ by
          have := Finset.add_sum_erase Finset.univ (fun i₂ ↦ A i₁ j * A i₂ j) (Finset.mem_univ i₁)
          have hrhs : (∑ i₂ : ι₁, A i₁ j * A i₂ j) = A i₁ j * c j := by
            rw [← Finset.mul_sum]
          linarith [show A i₁ j * A i₁ j = A i₁ j ^ 2 by ring]
        simp_rw [hi, Finset.sum_sub_distrib, ← Finset.sum_mul]
        change c j * c j - _ = _; ring
      simp_rw [hj, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
    rw [h1, h2]; ring
  rw [cSquaredVar_def]
  have hnum := numerator_cSquaredVar_eq_interaction (x := x) (y := y) hn hm
  dsimp only at hnum
  change (((n - 1) * bmVarX x y + (m - 1) * bmVarY x y - n * m * θ * (1 - θ) +
    crossTieCount x y / 4) / (n * (n - 1) * m * (m - 1))) = _
  rw [hnum, hr_expand, hc_expand, hA_expand, hdisj, div_eq_iff hden]
  field_simp [hn_pos.ne', hm_pos.ne', hn1_pos.ne', hm1_pos.ne']
  ring

/-- **Exact Finite-Sample Unbiasedness of $\tilde{s}^2$** (Brunner and Konietschke, 2025;
`main.tex`, line 214): for any $n \ge 2$, $m \ge 2$, and arbitrary Borel probability distributions
$F_x, F_y$ on $\mathbb{R}$ (allowing discrete, continuous, or mixed distributions with ties),
$\mathbb{E}[\tilde{s}^2(X, Y)] = \mathrm{Var}(\hat{\theta}(X, Y))$ under independent i.i.d. samples
$X_1, \dots, X_n \sim F_x$ and $Y_1, \dots, Y_m \sim F_y$. -/
theorem integral_cSquaredVar_eq_variance {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (Fx Fy : Measure ℝ) [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy] :
    let P := (Measure.pi fun _ : Fin n ↦ Fx).prod (Measure.pi fun _ : Fin m ↦ Fy)
    Integrable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ cSquaredVar p.1 p.2) P ∧
    ∫ p, cSquaredVar p.1 p.2 ∂P =
      Var[fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ sampleStochasticSuperiority p.1 p.2; P] := by
  classical
  intro P
  have hn_card : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hm_card : 2 ≤ Fintype.card (Fin m) := by simpa using hm
  have hpair_meas : ∀ (i : Fin n) (j : Fin m),
      Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ heaviside (p.2 j - p.1 i)) :=
    fun i j ↦ measurable_heaviside.comp (((measurable_pi_apply j).comp measurable_snd).sub
      ((measurable_pi_apply i).comp measurable_fst))
  have hpair_Lp : ∀ (i : Fin n) (j : Fin m),
      MemLp (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ heaviside (p.2 j - p.1 i)) 2 P :=
    fun i j ↦ MemLp.of_bound (hpair_meas i j).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (heaviside_nonneg _)]; exact heaviside_le_one _)
  have htheta_Lp : MemLp (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
      sampleStochasticSuperiority p.1 p.2) 2 P := by
    have hsum : MemLp (∑ ij : Fin n × Fin m,
        fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ heaviside (p.2 ij.2 - p.1 ij.1)) 2 P :=
      memLp_finsetSum' Finset.univ fun ij _ ↦ hpair_Lp ij.1 ij.2
    have heq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ sampleStochasticSuperiority p.1 p.2) =
        fun p ↦ ((n : ℝ) * (m : ℝ))⁻¹ *
          (∑ ij : Fin n × Fin m,
            fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ heaviside (q.2 ij.2 - q.1 ij.1)) p := by
      ext p; simp [sampleStochasticSuperiority_def, Fintype.sum_prod_type, div_eq_inv_mul]
    exact heq ▸ hsum.const_mul _
  have hmean_pair : ∀ (i : Fin n) (j : Fin m),
      ∫ p, heaviside (p.2 j - p.1 i) ∂P = stochasticSuperiority Fx Fy := fun i j ↦ by
    have hmpX : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 i) P Fx :=
      (measurePreserving_eval (fun _ : Fin n ↦ Fx) i).comp measurePreserving_fst
    have hmpY : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 j) P Fy :=
      (measurePreserving_eval (fun _ : Fin m ↦ Fy) j).comp measurePreserving_snd
    have hind : IndepFun (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 i)
        (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 j) P :=
      indepFun_prod (measurable_pi_apply i) (measurable_pi_apply j)
    have hprod : HasLaw (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (p.1 i, p.2 j)) (Fx.prod Fy) P :=
      hind.hasLaw_prod hmpX.hasLaw hmpY.hasLaw
    have hint := hprod.integral_comp (f := fun q : ℝ × ℝ ↦ rocIndicator q.2 q.1)
      (measurable_rocIndicator.comp measurable_swap).aestronglyMeasurable
    simpa [Function.comp_def, ← heaviside_sub_eq_rocIndicator, stochasticSuperiority_def] using hint
  have htheta_mean : ∫ p, sampleStochasticSuperiority p.1 p.2 ∂P = stochasticSuperiority Fx Fy := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [sampleStochasticSuperiority_def, Fintype.card_fin]
    rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hpair_Lp i j).integrable one_le_two]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ (hpair_Lp _ j).integrable one_le_two,
      hmean_pair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne, hm_ne]
  have hdisj_mean : ∀ {i₁ i₂ : Fin n} {j₁ j₂ : Fin m}, i₁ ≠ i₂ → j₁ ≠ j₂ →
      ∫ p, heaviside (p.2 j₁ - p.1 i₁) * heaviside (p.2 j₂ - p.1 i₂) ∂P =
        stochasticSuperiority Fx Fy ^ 2 := fun {i₁ i₂} {j₁ j₂} hi hj ↦ by
    have hprod_eq : ∫ p, heaviside (p.2 j₁ - p.1 i₁) * heaviside (p.2 j₂ - p.1 i₂) ∂P =
        ∫ x : Fin n → ℝ, (∫ y : Fin m → ℝ, heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂)
          ∂Measure.pi fun _ : Fin m ↦ Fy) ∂Measure.pi fun _ : Fin n ↦ Fx :=
      integral_prod _ ((hpair_Lp i₁ j₁).integrable_mul (hpair_Lp i₂ j₂))
    have hlaw_y : HasLaw (fun y : Fin m → ℝ ↦ (y j₁, y j₂)) (Fy.prod Fy)
        (Measure.pi fun _ : Fin m ↦ Fy) :=
      ((iIndepFun_pi fun _ : Fin m ↦ measurable_id.aemeasurable).indepFun hj).hasLaw_prod
        (measurePreserving_eval (fun _ : Fin m ↦ Fy) j₁).hasLaw
        (measurePreserving_eval (fun _ : Fin m ↦ Fy) j₂).hasLaw
    have hinner_y : ∀ x : Fin n → ℝ,
        (∫ y : Fin m → ℝ, heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂)
          ∂Measure.pi fun _ : Fin m ↦ Fy) =
          (∫ y₁ : ℝ, heaviside (y₁ - x i₁) ∂Fy) *
            (∫ y₂ : ℝ, heaviside (y₂ - x i₂) ∂Fy) := fun x ↦ by
      have hm_pair : AEStronglyMeasurable
          (fun q : ℝ × ℝ ↦ heaviside (q.1 - x i₁) * heaviside (q.2 - x i₂)) (Fy.prod Fy) :=
        ((measurable_heaviside.comp (measurable_fst.sub measurable_const)).mul
          (measurable_heaviside.comp (measurable_snd.sub measurable_const))).aestronglyMeasurable
      have hint_pair : Integrable
          (fun q : ℝ × ℝ ↦ heaviside (q.1 - x i₁) * heaviside (q.2 - x i₂)) (Fy.prod Fy) :=
        Integrable.of_bound hm_pair 1 (Eventually.of_forall fun q ↦ by
          have h10 := heaviside_nonneg (q.1 - x i₁)
          have h11 := heaviside_le_one (q.1 - x i₁)
          have h20 := heaviside_nonneg (q.2 - x i₂)
          have h21 := heaviside_le_one (q.2 - x i₂)
          rw [Real.norm_of_nonneg (mul_nonneg h10 h20)]
          nlinarith)
      have h1 := hlaw_y.integral_comp hm_pair
      dsimp only [Function.comp_def] at h1
      rw [h1, integral_prod _ hint_pair]
      simp_rw [integral_const_mul, integral_mul_const]
    let g₁ : ℝ → ℝ := fun u ↦ ∫ y₁ : ℝ, heaviside (y₁ - u) ∂Fy
    let g₂ : ℝ → ℝ := fun u ↦ ∫ y₂ : ℝ, heaviside (y₂ - u) ∂Fy
    have hg_meas : Measurable (fun u : ℝ ↦ ∫ y : ℝ, heaviside (y - u) ∂Fy) := by
      have hm : Measurable (Function.uncurry fun (u : ℝ) (y : ℝ) ↦ heaviside (y - u)) :=
        measurable_heaviside.comp (measurable_snd.sub measurable_fst)
      exact hm.stronglyMeasurable.integral_prod_right.measurable
    have hg₁_meas : Measurable g₁ := hg_meas
    have hg₂_meas : Measurable g₂ := hg_meas
    have hlaw_x : HasLaw (fun x : Fin n → ℝ ↦ (x i₁, x i₂)) (Fx.prod Fx)
        (Measure.pi fun _ : Fin n ↦ Fx) :=
      ((iIndepFun_pi fun _ : Fin n ↦ measurable_id.aemeasurable).indepFun hi).hasLaw_prod
        (measurePreserving_eval (fun _ : Fin n ↦ Fx) i₁).hasLaw
        (measurePreserving_eval (fun _ : Fin n ↦ Fx) i₂).hasLaw
    have hfac_x : (∫ x : Fin n → ℝ, g₁ (x i₁) * g₂ (x i₂) ∂Measure.pi fun _ : Fin n ↦ Fx) =
        (∫ x₁ : ℝ, g₁ x₁ ∂Fx) * (∫ x₂ : ℝ, g₂ x₂ ∂Fx) := by
      have hm_pair : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2) (Fx.prod Fx) :=
        ((hg₁_meas.comp measurable_fst).mul (hg₂_meas.comp measurable_snd)).aestronglyMeasurable
      have hint_pair : Integrable (fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2) (Fx.prod Fx) := by
        refine Integrable.of_bound hm_pair 1 (Eventually.of_forall fun q ↦ ?_)
        have hb : ∀ u : ℝ, 0 ≤ ∫ y : ℝ, heaviside (y - u) ∂Fy ∧
            (∫ y : ℝ, heaviside (y - u) ∂Fy) ≤ 1 := fun u ↦ by
          refine ⟨integral_nonneg fun _ ↦ heaviside_nonneg _, ?_⟩
          have hle1 : (∫ y : ℝ, heaviside (y - u) ∂Fy) ≤ ∫ _ : ℝ, (1 : ℝ) ∂Fy :=
            integral_mono (Integrable.of_bound
              (measurable_heaviside.comp
                (measurable_id.sub measurable_const)).aestronglyMeasurable 1
              (Eventually.of_forall fun y ↦ by
                rw [Real.norm_of_nonneg (heaviside_nonneg _)]; exact heaviside_le_one _))
              (integrable_const 1) (fun _ ↦ heaviside_le_one _)
          simpa using hle1
        have h10 := (hb q.1).1
        have h11 := (hb q.1).2
        have h20 := (hb q.2).1
        have h21 := (hb q.2).2
        rw [Real.norm_of_nonneg (mul_nonneg h10 h20)]
        nlinarith
      have h1 := hlaw_x.integral_comp hm_pair
      dsimp only [Function.comp_def] at h1
      rw [h1, integral_prod _ hint_pair]
      simp_rw [integral_const_mul, integral_mul_const]
    have hg_eq : ∀ u : ℝ, (∫ y : ℝ, heaviside (y - u) ∂Fy) =
        ∫ y : Fin m → ℝ, heaviside (y j₁ - u) ∂Measure.pi fun _ : Fin m ↦ Fy := fun u ↦ by
      have hmp : MeasurePreserving (fun y : Fin m → ℝ ↦ y j₁)
          (Measure.pi fun _ : Fin m ↦ Fy) Fy := measurePreserving_eval _ j₁
      have h1 := hmp.hasLaw.integral_comp (f := fun z : ℝ ↦ heaviside (z - u))
        (measurable_heaviside.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
      dsimp only [Function.comp_def] at h1
      exact h1.symm
    have hg₁_int : (∫ x₁ : ℝ, g₁ x₁ ∂Fx) = stochasticSuperiority Fx Fy := by
      have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x i₁)
          (Measure.pi fun _ : Fin n ↦ Fx) Fx := measurePreserving_eval _ i₁
      have h1 := (hmp.hasLaw.integral_comp hg₁_meas.aestronglyMeasurable).symm
      dsimp only [Function.comp_def] at h1
      simp_rw [g₁, hg_eq] at h1 ⊢
      rw [h1, ← integral_prod _ ((hpair_Lp i₁ j₁).integrable one_le_two)]
      exact hmean_pair i₁ j₁
    rw [hprod_eq]
    simp_rw [hinner_y]
    change (∫ x : Fin n → ℝ, g₁ (x i₁) * g₂ (x i₂) ∂Measure.pi (fun _ : Fin n ↦ Fx)) = _
    rw [hfac_x, hg₁_int, sq]
  have hfn_eq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ cSquaredVar p.1 p.2) =
      fun p ↦ sampleStochasticSuperiority p.1 p.2 ^ 2 -
        (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁,
            heaviside (p.2 j₁ - p.1 i₁) * heaviside (p.2 j₂ - p.1 i₂)) /
          ((n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) * ((m : ℝ) - 1)) := by
    ext p
    simpa [Fintype.card_fin] using cSquaredVar_eq_sq_sub_disjoint_avg hn_card hm_card p.1 p.2
  have hprod_int : ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin m),
      Integrable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        heaviside (p.2 j₁ - p.1 i₁) * heaviside (p.2 j₂ - p.1 i₂)) P :=
    fun i₁ i₂ j₁ j₂ ↦ (hpair_Lp i₁ j₁).integrable_mul (hpair_Lp i₂ j₂)
  have hsum_int : Integrable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
      ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁,
          heaviside (p.2 j₁ - p.1 i₁) * heaviside (p.2 j₂ - p.1 i₂)) P :=
    integrable_finsetSum Finset.univ fun i₁ _ ↦
      integrable_finsetSum _ fun i₂ _ ↦
        integrable_finsetSum Finset.univ fun j₁ _ ↦
          integrable_finsetSum _ fun j₂ _ ↦ hprod_int i₁ i₂ j₁ j₂
  have hc_int : Integrable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ cSquaredVar p.1 p.2) P := by
    rw [hfn_eq]
    exact htheta_Lp.integrable_sq.sub (hsum_int.div_const _)
  refine ⟨hc_int, ?_⟩
  rw [hfn_eq, integral_sub htheta_Lp.integrable_sq (hsum_int.div_const _), integral_div,
    integral_finsetSum Finset.univ fun i₁ _ ↦
      integrable_finsetSum _ fun i₂ _ ↦
        integrable_finsetSum Finset.univ fun j₁ _ ↦
          integrable_finsetSum _ fun j₂ _ ↦ hprod_int i₁ i₂ j₁ j₂]
  have heval_sum : (∑ i₁ : Fin n, ∫ p, (∑ i₂ ∈ Finset.univ.erase i₁,
      ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁,
        heaviside (p.2 j₁ - p.1 i₁) * heaviside (p.2 j₂ - p.1 i₂)) ∂P) =
      ((n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) * ((m : ℝ) - 1)) * stochasticSuperiority Fx Fy ^ 2 := by
    have hi1 : ∀ i₁ : Fin n,
        (∫ p, (∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁,
            heaviside (p.2 j₁ - p.1 i₁) * heaviside (p.2 j₂ - p.1 i₂)) ∂P) =
          ((n : ℝ) - 1) * (m : ℝ) * ((m : ℝ) - 1) * stochasticSuperiority Fx Fy ^ 2 := fun i₁ ↦ by
      rw [integral_finsetSum _ fun i₂ _ ↦
        integrable_finsetSum Finset.univ fun j₁ _ ↦
          integrable_finsetSum _ fun j₂ _ ↦ hprod_int i₁ i₂ j₁ j₂]
      have hi2 : ∀ i₂ ∈ Finset.univ.erase i₁,
          (∫ p, (∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁,
            heaviside (p.2 j₁ - p.1 i₁) * heaviside (p.2 j₂ - p.1 i₂)) ∂P) =
            (m : ℝ) * ((m : ℝ) - 1) * stochasticSuperiority Fx Fy ^ 2 := fun i₂ hi₂ ↦ by
        rw [integral_finsetSum Finset.univ fun j₁ _ ↦
          integrable_finsetSum _ fun j₂ _ ↦ hprod_int i₁ i₂ j₁ j₂]
        have hj1 : ∀ j₁ : Fin m,
            (∫ p, (∑ j₂ ∈ Finset.univ.erase j₁,
              heaviside (p.2 j₁ - p.1 i₁) * heaviside (p.2 j₂ - p.1 i₂)) ∂P) =
              ((m : ℝ) - 1) * stochasticSuperiority Fx Fy ^ 2 := fun j₁ ↦ by
          rw [integral_finsetSum _ fun j₂ _ ↦ hprod_int i₁ i₂ j₁ j₂]
          have hj2 : ∀ j₂ ∈ Finset.univ.erase j₁,
              ∫ p, heaviside (p.2 j₁ - p.1 i₁) * heaviside (p.2 j₂ - p.1 i₂) ∂P =
                stochasticSuperiority Fx Fy ^ 2 :=
            fun j₂ hj₂ ↦ hdisj_mean (Finset.ne_of_mem_erase hi₂).symm
              (Finset.ne_of_mem_erase hj₂).symm
          rw [Finset.sum_congr rfl hj2, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        simp_rw [hj1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [Finset.sum_congr rfl hi2, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    simp_rw [hi1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hden_ne : (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) * ((m : ℝ) - 1) ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    positivity
  rw [heval_sum, mul_div_cancel_left₀ _ hden_ne]
  symm
  rw [variance_eq_sub htheta_Lp, htheta_mean]
  simp only [Pi.pow_apply]

/-! ### Sharp range `0 ≤ cSquaredVar x y ≤ θ̂(1 - θ̂) / (min(n, m) - 1)` (`main.tex`, line 216) -/

/-- Reindexing both samples by bijections leaves `cSquaredVar` invariant. -/
theorem cSquaredVar_comp_equiv {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (e₁ : α₁ ≃ ι₁) (e₂ : α₂ ≃ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredVar (x ∘ e₁) (y ∘ e₂) = cSquaredVar x y := by
  classical
  have hc₁ : Fintype.card α₁ = Fintype.card ι₁ := Fintype.card_congr e₁
  have hc₂ : Fintype.card α₂ = Fintype.card ι₂ := Fintype.card_congr e₂
  by_cases hnm : 2 ≤ Fintype.card ι₁ ∧ 2 ≤ Fintype.card ι₂
  · rw [cSquaredVar_eq_sq_sub_disjoint_avg (hc₁ ▸ hnm.1) (hc₂ ▸ hnm.2),
      cSquaredVar_eq_sq_sub_disjoint_avg hnm.1 hnm.2]
    have htheta : sampleStochasticSuperiority (x ∘ e₁) (y ∘ e₂) =
        sampleStochasticSuperiority x y := by
      simp only [sampleStochasticSuperiority_def, hc₁, hc₂, Function.comp_apply]
      congr 1
      rw [e₁.sum_comp (fun i ↦ ∑ j : α₂, heaviside (y (e₂ j) - x i))]
      exact Finset.sum_congr rfl fun i _ ↦ e₂.sum_comp (fun j ↦ heaviside (y j - x i))
    have hsum : (∑ i₁ : α₁, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ j₁ : α₂, ∑ j₂ ∈ Finset.univ.erase j₁,
          heaviside ((y ∘ e₂) j₁ - (x ∘ e₁) i₁) * heaviside ((y ∘ e₂) j₂ - (x ∘ e₁) i₂)) =
        ∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
            heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂) := by
      refine Finset.sum_bij (fun i₁ _ ↦ e₁ i₁)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ e₁.injective h)
        (fun b _ ↦ ⟨e₁.symm b, Finset.mem_univ _, e₁.apply_symm_apply b⟩)
        (fun i₁ _ ↦ ?_)
      refine Finset.sum_bij (fun i₂ _ ↦ e₁ i₂)
        (fun i₂ hi₂ ↦ Finset.mem_erase.mpr
          ⟨e₁.injective.ne (Finset.ne_of_mem_erase hi₂), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ e₁.injective h)
        (fun b hb ↦ ⟨e₁.symm b, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.ne_of_mem_erase hb) (by simpa using congrArg e₁ h), Finset.mem_univ _⟩,
          e₁.apply_symm_apply b⟩)
        (fun i₂ _ ↦ ?_)
      refine Finset.sum_bij (fun j₁ _ ↦ e₂ j₁)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ e₂.injective h)
        (fun b _ ↦ ⟨e₂.symm b, Finset.mem_univ _, e₂.apply_symm_apply b⟩)
        (fun j₁ _ ↦ ?_)
      exact Finset.sum_bij (fun j₂ _ ↦ e₂ j₂)
        (fun j₂ hj₂ ↦ Finset.mem_erase.mpr
          ⟨e₂.injective.ne (Finset.ne_of_mem_erase hj₂), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ e₂.injective h)
        (fun b hb ↦ ⟨e₂.symm b, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.ne_of_mem_erase hb) (by simpa using congrArg e₂ h), Finset.mem_univ _⟩,
          e₂.apply_symm_apply b⟩)
        (fun j₂ _ ↦ by simp [Function.comp_apply])
    rw [htheta, hsum, hc₁, hc₂]
  · rw [cSquaredVar_def, cSquaredVar_def, hc₁, hc₂]
    by_cases h1 : 2 ≤ Fintype.card ι₁
    · have h2 : Fintype.card ι₂ ≤ 1 := by omega
      interval_cases Fintype.card ι₂ <;> simp
    · have h1' : Fintype.card ι₁ ≤ 1 := by omega
      interval_cases Fintype.card ι₁ <;> simp

/-- Swapping the two samples preserves `cSquaredVar`. -/
theorem cSquaredVar_swap (x : ι₁ → ℝ) (y : ι₂ → ℝ) : cSquaredVar y x = cSquaredVar x y := by
  classical
  by_cases hnm : 2 ≤ Fintype.card ι₁ ∧ 2 ≤ Fintype.card ι₂
  · rw [cSquaredVar_eq_sq_sub_disjoint_avg hnm.2 hnm.1,
      cSquaredVar_eq_sq_sub_disjoint_avg hnm.1 hnm.2]
    have : Nonempty ι₁ := Fintype.card_pos_iff.mp (by omega)
    have : Nonempty ι₂ := Fintype.card_pos_iff.mp (by omega)
    set n : ℝ := (Fintype.card ι₁ : ℝ)
    set m : ℝ := (Fintype.card ι₂ : ℝ)
    set θ := sampleStochasticSuperiority x y
    have hθ_swap : sampleStochasticSuperiority y x = 1 - θ := by
      linarith [sampleStochasticSuperiority_add_swap x y]
    have hn_pos : (0 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hnm.1
      linarith
    have hm_pos : (0 : ℝ) < m := by
      have : (2 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hnm.2
      linarith
    have hn1_pos : (0 : ℝ) < n - 1 := by
      have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hnm.1
      linarith
    have hm1_pos : (0 : ℝ) < m - 1 := by
      have : (2 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hnm.2
      linarith
    have hden_ne : n * (n - 1) * m * (m - 1) ≠ 0 := by positivity
    have hsum_yx : (∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
        ∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁,
          heaviside (x i₁ - y j₁) * heaviside (x i₂ - y j₂)) =
        m * (m - 1) * n * (n - 1) * (1 - 2 * θ) +
          ∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁,
            ∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
              heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂) := by
      have hterm : ∀ (j₁ : ι₂) (j₂ : ι₂) (i₁ : ι₁) (i₂ : ι₁),
          heaviside (x i₁ - y j₁) * heaviside (x i₂ - y j₂) =
            1 - heaviside (y j₁ - x i₁) - heaviside (y j₂ - x i₂) +
              heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂) := fun j₁ j₂ i₁ i₂ ↦ by
        have h1 : heaviside (x i₁ - y j₁) = 1 - heaviside (y j₁ - x i₁) := by
          have := heaviside_add_neg (y j₁ - x i₁); rw [neg_sub] at this; linarith
        have h2 : heaviside (x i₂ - y j₂) = 1 - heaviside (y j₂ - x i₂) := by
          have := heaviside_add_neg (y j₂ - x i₂); rw [neg_sub] at this; linarith
        rw [h1, h2]; ring
      simp_rw [hterm]
      have hS1 : (∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
          ∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁, (1 : ℝ)) =
          m * (m - 1) * n * (n - 1) := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι₁),
          Nat.cast_sub (by omega : 1 ≤ Fintype.card ι₂), Nat.cast_one, n, m]
        ring
      have hrow : ∀ (i₁ : ι₁) (j₁ : ι₂), ∑ j₂ ∈ Finset.univ.erase j₁,
          ∑ i₂ ∈ Finset.univ.erase i₁, heaviside (y j₁ - x i₁) =
          (m - 1) * (n - 1) * heaviside (y j₁ - x i₁) := fun i₁ j₁ ↦ by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι₁),
          Nat.cast_sub (by omega : 1 ≤ Fintype.card ι₂), Nat.cast_one, n, m]
        ring
      have hS2 : (∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
          ∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁, heaviside (y j₁ - x i₁)) =
          m * (m - 1) * n * (n - 1) * θ := by
        calc
          _ = ∑ i₁ : ι₁, ∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
                ∑ i₂ ∈ Finset.univ.erase i₁, heaviside (y j₁ - x i₁) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
            rw [Finset.sum_comm]
          _ = ∑ i₁ : ι₁, ∑ j₁ : ι₂, (m - 1) * (n - 1) * heaviside (y j₁ - x i₁) := by
            simp_rw [hrow]
          _ = (m - 1) * (n - 1) * (n * m * θ) := by
            simp_rw [← Finset.mul_sum]
            have h := (mannWhitneyU_eq_pooledRankSumRight_sub x y).1
            rw [mannWhitneyU_def] at h
            rw [h]
          _ = m * (m - 1) * n * (n - 1) * θ := by ring
      have hS3 : (∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
          ∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁, heaviside (y j₂ - x i₂)) =
          m * (m - 1) * n * (n - 1) * θ := by
        calc
          _ = ∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
                ∑ i₂ : ι₁, ∑ i₁ ∈ Finset.univ.erase i₂, heaviside (y j₂ - x i₂) := by
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
            exact Finset.sum_comm' (fun _ _ ↦ by simp [and_comm, ne_comm])
          _ = ∑ j₂ : ι₂, ∑ j₁ ∈ Finset.univ.erase j₂,
                ∑ i₂ : ι₁, ∑ i₁ ∈ Finset.univ.erase i₂, heaviside (y j₂ - x i₂) := by
            exact Finset.sum_comm' (fun _ _ ↦ by simp [and_comm, ne_comm])
          _ = m * (m - 1) * n * (n - 1) * θ := hS2
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hS1, hS2, hS3]
      have hcomm4 : (∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
          ∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁,
            heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂)) =
          ∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁,
            ∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
              heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂) := by
        calc
          _ = ∑ j₁ : ι₂, ∑ i₁ : ι₁, ∑ j₂ ∈ Finset.univ.erase j₁,
                ∑ i₂ ∈ Finset.univ.erase i₁,
                  heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i₁ : ι₁, ∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
                ∑ i₂ ∈ Finset.univ.erase i₁,
                  heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂) :=
            Finset.sum_comm
          _ = ∑ i₁ : ι₁, ∑ j₁ : ι₂, ∑ i₂ ∈ Finset.univ.erase i₁,
                ∑ j₂ ∈ Finset.univ.erase j₁,
                  heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hcomm4]; ring
    rw [hθ_swap, hsum_yx]
    change (1 - θ) ^ 2 - (m * (m - 1) * n * (n - 1) * (1 - 2 * θ) +
        ∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
            heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂)) /
        (m * (m - 1) * n * (n - 1)) =
      θ ^ 2 - (∑ i₁ : ι₁, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : ι₂, ∑ j₂ ∈ Finset.univ.erase j₁,
            heaviside (y j₁ - x i₁) * heaviside (y j₂ - x i₂)) /
        (n * (n - 1) * m * (m - 1))
    field_simp [hden_ne]
    ring
  · rw [cSquaredVar_def, cSquaredVar_def]
    by_cases h1 : 2 ≤ Fintype.card ι₁
    · have h2 : Fintype.card ι₂ ≤ 1 := by omega
      interval_cases Fintype.card ι₂ <;> simp
    · have h1' : Fintype.card ι₁ ≤ 1 := by omega
      interval_cases Fintype.card ι₁ <;> simp

/-- Every finite real-valued sample admits a reindexing bijection into `Fin (Fintype.card ι)` that
is monotonically nondecreasing. -/
private lemma exists_equiv_monotone {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, Monotone (x ∘ e) := by
  classical
  let f : ι → ℝ ×ₗ Fin (Fintype.card ι) := fun i ↦ toLex (x i, Fintype.equivFin ι i)
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    (Fintype.equivFin ι).injective (congrArg (fun p ↦ (ofLex p).2) h)
  let S : Finset (ℝ ×ₗ Fin (Fintype.card ι)) := Finset.univ.image f
  have hS_card : S.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  have hS_range : (S : Set (ℝ ×ₗ Fin (Fintype.card ι))) = Set.range f := by
    simp [S, Finset.coe_image]
  let iso : Fin (Fintype.card ι) ≃o S := S.orderIsoOfFin hS_card
  let e_set : (Set.range f) ≃ S :=
    { toFun := fun x ↦ ⟨x.1, (congrArg (x.1 ∈ ·) hS_range).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, (congrArg (x.1 ∈ ·) hS_range).mp x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let e_to : ι ≃ S := (Equiv.ofInjective f hf_inj).trans e_set
  refine ⟨iso.toEquiv.trans e_to.symm, fun a b hab ↦ ?_⟩
  have hle : iso a ≤ iso b := iso.monotone hab
  have hval_a : f (e_to.symm (iso a)) = (iso a).1 :=
    congrArg Subtype.val (e_to.apply_symm_apply (iso a))
  have hval_b : f (e_to.symm (iso b)) = (iso b).1 :=
    congrArg Subtype.val (e_to.apply_symm_apply (iso b))
  have hlex : f (e_to.symm (iso a)) ≤ f (e_to.symm (iso b)) := by
    rw [hval_a, hval_b]; exact hle
  rcases Prod.lex_def.mp hlex with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact le_of_eq heq

/-- Chebyshev's sum inequality for two monotone functions on `Fin k`. -/
private lemma chebyshev_sum_monotone {k : ℕ} {f g : Fin k → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    (∑ a : Fin k, f a) * (∑ a : Fin k, g a) ≤ (k : ℝ) * ∑ a : Fin k, f a * g a := by
  have hnn : 0 ≤ ∑ a : Fin k, ∑ b : Fin k, (f a - f b) * (g a - g b) := by
    refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf hab)) (sub_nonpos.mpr (hg hab))
    · exact mul_nonneg (sub_nonneg.mpr (hf hba)) (sub_nonneg.mpr (hg hba))
  have hexp : ∀ a b : Fin k,
      (f a - f b) * (g a - g b) = f a * g a - f a * g b - f b * g a + f b * g b :=
    fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum] at hnn
  linarith

/-- Chebyshev's sum inequality for two antitone functions on `Fin k`. -/
private lemma chebyshev_sum_antitone {k : ℕ} {f g : Fin k → ℝ}
    (hf : Antitone f) (hg : Antitone g) :
    (∑ a : Fin k, f a) * (∑ a : Fin k, g a) ≤ (k : ℝ) * ∑ a : Fin k, f a * g a := by
  have h := chebyshev_sum_monotone hf.neg hg.neg
  simpa [Finset.sum_neg_distrib] using h

/-- Nonnegativity of $\tilde{s}^2$ (`main.tex`, lines 202 and 216): for $n, m \ge 2$,
$0 \le \tilde{s}^2$. -/
theorem cSquaredVar_nonneg (hn : 2 ≤ Fintype.card ι₁) (hm : 2 ≤ Fintype.card ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) : 0 ≤ cSquaredVar x y := by
  classical
  obtain ⟨e₁, hx_mono⟩ := exists_equiv_monotone x
  obtain ⟨e₂, hy_mono⟩ := exists_equiv_monotone y
  rw [← cSquaredVar_comp_equiv e₁ e₂ x y]
  let n := Fintype.card ι₁
  let m := Fintype.card ι₂
  let x' : Fin n → ℝ := x ∘ e₁
  let y' : Fin m → ℝ := y ∘ e₂
  have hn_card : 2 ≤ Fintype.card (Fin n) := by simpa [n] using hn
  have hm_card : 2 ≤ Fintype.card (Fin m) := by simpa [m] using hm
  rw [cSquaredVar_eq_sq_sub_disjoint_avg hn_card hm_card]
  simp only [Fintype.card_fin]
  let A : Fin n → Fin m → ℝ := fun i j ↦ heaviside (y' j - x' i)
  have hanti_i : ∀ j : Fin m, Antitone (fun i : Fin n ↦ A i j) := fun j i₁ i₂ h ↦
    heaviside_monotone (sub_le_sub_left (hx_mono h) (y' j))
  have hmono_j : ∀ i : Fin n, Monotone (fun j : Fin m ↦ A i j) := fun i j₁ j₂ h ↦
    heaviside_monotone (sub_le_sub_right (hy_mono h) (x' i))
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  let D : ℝ := ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
    ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂
  let S_row : ℝ := ∑ i : Fin n, ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, A i j₁ * A i j₂
  let S_col : ℝ := ∑ j : Fin m, ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j * A i₂ j
  let S_diag : ℝ := ∑ i : Fin n, ∑ j : Fin m, A i j ^ 2
  let S_tot : ℝ := ∑ i : Fin n, ∑ j : Fin m, A i j
  have hD_le_row : D ≤ ((n : ℝ) - 1) * S_row := by
    have hcomm : D = ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁,
        ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j₁ * A i₂ j₂ := by
      dsimp only [D]
      calc
        _ = ∑ i₁ : Fin n, ∑ j₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁,
              ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j₁ : Fin m, ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
              ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂ :=
          Finset.sum_comm
        _ = ∑ j₁ : Fin m, ∑ i₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁,
              ∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j₁ * A i₂ j₂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hS_row_comm : S_row = ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁,
        ∑ i : Fin n, A i j₁ * A i j₂ := by
      dsimp only [S_row]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
    rw [hcomm, hS_row_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j₂ _ ↦ ?_
    have hcheb := chebyshev_sum_antitone (hanti_i j₁) (hanti_i j₂)
    have hsplit : (∑ i : Fin n, A i j₁) * (∑ i : Fin n, A i j₂) =
        (∑ i : Fin n, A i j₁ * A i j₂) +
          ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j₁ * A i₂ j₂ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
    linarith
  have hD_le_col : D ≤ ((m : ℝ) - 1) * S_col := by
    have hS_col_comm : S_col = ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ j : Fin m, A i₁ j * A i₂ j := by
      dsimp only [S_col]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm
    dsimp only [D]
    rw [hS_col_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i₂ _ ↦ ?_
    have hcheb := chebyshev_sum_monotone (hmono_j i₁) (hmono_j i₂)
    have hsplit : (∑ j : Fin m, A i₁ j) * (∑ j : Fin m, A i₂ j) =
        (∑ j : Fin m, A i₁ j * A i₂ j) +
          ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
    linarith
  have hcol_le_diag : S_col ≤ ((n : ℝ) - 1) * S_diag := by
    have hS_diag_comm : S_diag = ∑ j : Fin m, ∑ i : Fin n, A i j ^ 2 := Finset.sum_comm
    dsimp only [S_col]
    rw [hS_diag_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcs : (∑ i : Fin n, A i j) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, A i j ^ 2 := by
      simpa [Fintype.card_fin] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ A i j)
    have hsplit : (∑ i : Fin n, A i j) ^ 2 =
        (∑ i : Fin n, A i j ^ 2) +
          ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j * A i₂ j := by
      rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), sq]
    linarith
  have hS_tot_sq : S_tot ^ 2 = S_diag + S_row + S_col + D := by
    dsimp only [S_tot, S_diag, S_row, S_col, D]
    have hcol_swap : (∑ j : Fin m, ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j * A i₂ j) =
        ∑ i₁ : Fin n, ∑ j : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j * A i₂ j :=
      Finset.sum_comm
    rw [hcol_swap, sq, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_mul]
    have h4_swap : (∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂) =
        ∑ j₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂ :=
      Finset.sum_comm
    rw [h4_swap]
    have hrow_in : (∑ j₁ : Fin m, A i₁ j₁ ^ 2) +
        (∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₁ j₂) +
        (∑ j₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j₁ * A i₂ j₁) +
        (∑ j₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂) =
        ∑ j₁ : Fin m, (A i₁ j₁ ^ 2 +
          (∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₁ j₂) +
          (∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j₁ * A i₂ j₁) +
          (∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂)) := by
      symm
      rw [Finset.sum_add_distrib (M := ℝ), Finset.sum_add_distrib (M := ℝ),
        Finset.sum_add_distrib (M := ℝ)]
    rw [hrow_in]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), mul_add,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁), sq]
    have hsplit2 : (∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j₁ * ∑ j₂ : Fin m, A i₂ j₂) =
        (∑ i₂ ∈ Finset.univ.erase i₁, A i₁ j₁ * A i₂ j₁) +
          ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ ∈ Finset.univ.erase j₁, A i₁ j₁ * A i₂ j₂ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁), mul_add, Finset.mul_sum]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, hsplit2]
    ring
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (heaviside_nonneg _) (heaviside_nonneg _)
  have hkey : (n : ℝ) * (m : ℝ) * D ≤ ((n : ℝ) - 1) * ((m : ℝ) - 1) * S_tot ^ 2 := by
    have ha : ((n : ℝ) - 1) * D ≤ ((n : ℝ) - 1) * ((m : ℝ) - 1) * S_col := by nlinarith
    have hb : ((m : ℝ) - 1) * D ≤ ((n : ℝ) - 1) * ((m : ℝ) - 1) * S_row := by nlinarith
    have hc : D ≤ ((n : ℝ) - 1) * ((m : ℝ) - 1) * S_diag := by nlinarith
    have hexp1 : ((n : ℝ) - 1) * ((m : ℝ) - 1) * S_tot ^ 2 =
        ((n : ℝ) - 1) * ((m : ℝ) - 1) * S_diag +
        ((n : ℝ) - 1) * ((m : ℝ) - 1) * S_row +
        ((n : ℝ) - 1) * ((m : ℝ) - 1) * S_col +
        ((n : ℝ) - 1) * ((m : ℝ) - 1) * D := by
      rw [hS_tot_sq]; ring
    have hexp2 : (n : ℝ) * (m : ℝ) * D =
        ((n : ℝ) - 1) * D + ((m : ℝ) - 1) * D + D +
        ((n : ℝ) - 1) * ((m : ℝ) - 1) * D := by ring
    linarith
  have htheta_eq : sampleStochasticSuperiority x' y' = S_tot / ((n : ℝ) * (m : ℝ)) := by
    simp [sampleStochasticSuperiority_def, S_tot, A, x', y', n, m]
  change 0 ≤ sampleStochasticSuperiority x' y' ^ 2 -
    D / ((n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) * ((m : ℝ) - 1))
  rw [htheta_eq, sub_nonneg, div_pow, div_le_div_iff₀
    (by positivity : 0 < (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) * ((m : ℝ) - 1))
    (by positivity : 0 < ((n : ℝ) * (m : ℝ)) ^ 2)]
  have hnm_nn : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hkey hnm_nn
  linarith [show D * ((n : ℝ) * (m : ℝ)) ^ 2 =
      (n : ℝ) * (m : ℝ) * ((n : ℝ) * (m : ℝ) * D) by ring,
    show S_tot ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) * ((m : ℝ) - 1)) =
      (n : ℝ) * (m : ℝ) * (((n : ℝ) - 1) * ((m : ℝ) - 1) * S_tot ^ 2) by ring]

/-- When $2 \le n \le m$, $\tilde{s}^2 \le \hat{\theta}(1 - \hat{\theta}) / (n - 1)$. -/
private lemma cSquaredVar_le_left_sub_one (hn : 2 ≤ Fintype.card ι₁)
    (hnm : Fintype.card ι₁ ≤ Fintype.card ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredVar x y ≤
      sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y) /
        ((Fintype.card ι₁ : ℝ) - 1) := by
  have hm : 2 ≤ Fintype.card ι₂ := le_trans hn hnm
  set n : ℝ := (Fintype.card ι₁ : ℝ)
  set m : ℝ := (Fintype.card ι₂ : ℝ)
  set θ := sampleStochasticSuperiority x y
  set A : ι₁ → ι₂ → ℝ := fun i j ↦ heaviside (y j - x i)
  set r : ι₁ → ℝ := fun i ↦ ∑ j : ι₂, A i j
  set c : ι₂ → ℝ := fun j ↦ ∑ i : ι₁, A i j
  have hn2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hm2 : (2 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm
  have hnmR : n ≤ m := by dsimp only [n, m]; exact_mod_cast hnm
  have hsumA : ∑ i : ι₁, ∑ j : ι₂, A i j = n * m * θ := by
    have h := (mannWhitneyU_eq_pooledRankSumRight_sub x y).1
    simpa [mannWhitneyU_def, A, n, m, θ] using h
  have hsum_r : ∑ i : ι₁, r i = n * m * θ := hsumA
  have hsum_c : ∑ j : ι₂, c j = n * m * θ := by rw [← hsumA, Finset.sum_comm]
  have hcs : ∀ j₁ j₂ : ι₂, (c j₁ - c j₂) ^ 2 ≤
      n * ∑ i : ι₁, (A i j₁ * (1 - A i j₂) + A i j₂ * (1 - A i j₁)) := fun j₁ j₂ ↦ by
    have hsq : (c j₁ - c j₂) ^ 2 = (∑ i : ι₁, (A i j₁ - A i j₂)) ^ 2 := by
      simp only [c, Finset.sum_sub_distrib]
    calc
      (c j₁ - c j₂) ^ 2 ≤ (Fintype.card ι₁ : ℝ) * ∑ i : ι₁, (A i j₁ - A i j₂) ^ 2 := by
        rw [hsq]
        simpa using Finset.sum_mul_sq_le_sq_mul_sq
          Finset.univ (fun _ : ι₁ ↦ (1 : ℝ)) (fun i ↦ A i j₁ - A i j₂)
      _ ≤ n * ∑ i : ι₁, (A i j₁ * (1 - A i j₂) + A i j₂ * (1 - A i j₁)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by linarith)
        have h10 := heaviside_nonneg (y j₁ - x i)
        have h11 := heaviside_le_one (y j₁ - x i)
        have h20 := heaviside_nonneg (y j₂ - x i)
        have h21 := heaviside_le_one (y j₂ - x i)
        nlinarith
  have hsum_cs : 2 * m * (∑ j : ι₂, (c j - n * θ) ^ 2) ≤
      2 * n * ∑ i : ι₁, (r i * (m - r i) - ∑ j : ι₂, A i j * (1 - A i j)) := by
    have hL : (∑ j₁ : ι₂, ∑ j₂ : ι₂, (c j₁ - c j₂) ^ 2) = 2 * m * ∑ j : ι₂, (c j - n * θ) ^ 2 := by
      have hexp : ∀ j₁ j₂ : ι₂, (c j₁ - c j₂) ^ 2 =
          (c j₁ - n * θ) ^ 2 - 2 * (c j₁ - n * θ) * (c j₂ - n * θ) + (c j₂ - n * θ) ^ 2 :=
        fun j₁ j₂ ↦ by ring
      have hcent : ∑ j : ι₂, (c j - n * θ) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change n * m * θ - m * (n * θ) = 0
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hcent]
      change m * (∑ j₁ : ι₂, (c j₁ - n * θ) ^ 2) - (∑ j₁ : ι₂, 2 * (c j₁ - n * θ)) * 0 +
        m * (∑ j₂ : ι₂, (c j₂ - n * θ) ^ 2) = _
      ring
    have hR : (∑ j₁ : ι₂, ∑ j₂ : ι₂, ∑ i : ι₁,
        (A i j₁ * (1 - A i j₂) + A i j₂ * (1 - A i j₁))) =
        2 * ∑ i : ι₁, r i * (m - r i) := by
      have hcomm : (∑ j₁ : ι₂, ∑ j₂ : ι₂, ∑ i : ι₁,
          (A i j₁ * (1 - A i j₂) + A i j₂ * (1 - A i j₁))) =
          ∑ i : ι₁, ∑ j₁ : ι₂, ∑ j₂ : ι₂, (A i j₁ * (1 - A i j₂) + A i j₂ * (1 - A i j₁)) := by
        calc
          _ = ∑ j₁ : ι₂, ∑ i : ι₁, ∑ j₂ : ι₂,
                (A i j₁ * (1 - A i j₂) + A i j₂ * (1 - A i j₁)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1m : ∑ j : ι₂, (1 - A i j) = m - r i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change m * 1 - r i = m - r i
        ring
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, h1m]
      ring
    have hnR : (∑ j₁ : ι₂, ∑ j₂ : ι₂,
        n * ∑ i : ι₁, (A i j₁ * (1 - A i j₂) + A i j₂ * (1 - A i j₁))) =
        2 * n * ∑ i : ι₁, r i * (m - r i) := by
      simp_rw [← Finset.mul_sum, hR]; ring
    have hdiag : ∑ j : ι₂, (n * ∑ i : ι₁, (A i j * (1 - A i j) + A i j * (1 - A i j))) =
        2 * n * ∑ i : ι₁, ∑ j : ι₂, A i j * (1 - A i j) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∀ (i : ι₁) (j : ι₂), A i j * (1 - A i j) + A i j * (1 - A i j) =
          2 * (A i j * (1 - A i j)) := fun _ _ ↦ by ring
      simp_rw [h2, ← Finset.mul_sum]
      ring
    have hsplit : (∑ j₁ : ι₂, ∑ j₂ : ι₂,
        n * ∑ i : ι₁, (A i j₁ * (1 - A i j₂) + A i j₂ * (1 - A i j₁))) =
        (∑ j₁ : ι₂, ∑ j₂ : ι₂, (c j₁ - c j₂) ^ 2) +
          ∑ j₁ : ι₂, ∑ j₂ : ι₂,
            (n * ∑ i : ι₁, (A i j₁ * (1 - A i j₂) + A i j₂ * (1 - A i j₁)) -
              (c j₁ - c j₂) ^ 2) := by
      simp_rw [← Finset.sum_add_distrib, add_sub_cancel]
    have hrem : ∑ j : ι₂,
        (n * ∑ i : ι₁, (A i j * (1 - A i j) + A i j * (1 - A i j)) - (c j - c j) ^ 2) ≤
        ∑ j₁ : ι₂, ∑ j₂ : ι₂,
          (n * ∑ i : ι₁, (A i j₁ * (1 - A i j₂) + A i j₂ * (1 - A i j₁)) - (c j₁ - c j₂) ^ 2) :=
      Finset.sum_le_sum fun j₁ _ ↦ Finset.single_le_sum
        (fun j₂ _ ↦ sub_nonneg.mpr (hcs j₁ j₂)) (Finset.mem_univ j₁)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hrem
    rw [← hL, Finset.sum_sub_distrib, mul_sub]
    linarith [hsplit, hnR, hdiag, hrem]
  have hr_nonneg : 0 ≤ ∑ i : ι₁, (r i * (m - r i) - ∑ j : ι₂, A i j * (1 - A i j)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have h1m : ∑ j₂ : ι₂, (1 - A i j₂) = m - r i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change m * 1 - r i = m - r i
      ring
    have h2 : ∑ j : ι₂, A i j * (1 - A i j) ≤ r i * (m - r i) := by
      have : r i * (m - r i) = (∑ j₁ : ι₂, A i j₁) * (∑ j₂ : ι₂, (1 - A i j₂)) := by
        rw [h1m]
      rw [this, Finset.sum_mul]
      refine Finset.sum_le_sum fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.single_le_sum (f := fun j₂ ↦ A i j₁ * (1 - A i j₂))
        (fun j₂ _ ↦ mul_nonneg (heaviside_nonneg _) (sub_nonneg.mpr (heaviside_le_one _)))
        (Finset.mem_univ j₁)
    linarith
  have hc_bound : ∑ j : ι₂, (c j - n * θ) ^ 2 ≤
      ∑ i : ι₁, (r i * (m - r i) - ∑ j : ι₂, A i j * (1 - A i j)) := by
    have hdiv_m : ∑ j : ι₂, (c j - n * θ) ^ 2 ≤
        (n / m) * ∑ i : ι₁, (r i * (m - r i) - ∑ j : ι₂, A i j * (1 - A i j)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < m)]
      linarith
    have hnm_div : n / m ≤ 1 := (div_le_one (by linarith)).mpr hnmR
    nlinarith
  have hid_r : ∑ i : ι₁, r i * (m - r i) =
      n * m ^ 2 * θ * (1 - θ) - ∑ i : ι₁, (r i - m * θ) ^ 2 := by
    have hexp : ∑ i : ι₁, (r i - m * θ) ^ 2 = (∑ i : ι₁, r i ^ 2) - n * m ^ 2 * θ ^ 2 := by
      have h : ∀ i : ι₁, (r i - m * θ) ^ 2 = r i ^ 2 - 2 * m * θ * r i + m ^ 2 * θ ^ 2 :=
        fun i ↦ by ring
      simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsum_r]
      change (∑ i : ι₁, r i ^ 2) - 2 * m * θ * (n * m * θ) + n * (m ^ 2 * θ ^ 2) = _
      ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_r, ← sq]
    linarith
  have hid_A : ∑ i : ι₁, ∑ j : ι₂, A i j * (1 - A i j) =
      n * m * θ * (1 - θ) - ∑ i : ι₁, ∑ j : ι₂, (A i j - θ) ^ 2 := by
    have hexp : ∑ i : ι₁, ∑ j : ι₂, (A i j - θ) ^ 2 =
        (∑ i : ι₁, ∑ j : ι₂, A i j ^ 2) - n * m * θ ^ 2 := by
      have h : ∀ (i : ι₁) (j : ι₂), (A i j - θ) ^ 2 = A i j ^ 2 - 2 * θ * A i j + θ ^ 2 :=
        fun i j ↦ by ring
      simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      change (∑ i : ι₁, ∑ j : ι₂, A i j ^ 2) - 2 * θ * (∑ i : ι₁, ∑ j : ι₂, A i j) +
        n * (m * θ ^ 2) = _
      rw [hsumA]; ring
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← sq]
    linarith
  have hnum := numerator_cSquaredVar_eq_interaction hn hm (x := x) (y := y)
  have hnum_le : ((n - 1) * bmVarX x y + (m - 1) * bmVarY x y -
      n * m * θ * (1 - θ) + crossTieCount x y / 4) ≤ n * m * (m - 1) * θ * (1 - θ) := by
    simp_rw [Finset.sum_sub_distrib] at hc_bound
    linarith
  rw [cSquaredVar_def]
  change ((n - 1) * bmVarX x y + (m - 1) * bmVarY x y -
      n * m * θ * (1 - θ) + crossTieCount x y / 4) / (n * (n - 1) * m * (m - 1)) ≤
    θ * (1 - θ) / (n - 1)
  have hn1_pos : 0 < n - 1 := by linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hden_pos : 0 < n * (n - 1) * m * (m - 1) := by positivity
  rw [div_le_div_iff₀ hden_pos hn1_pos]
  nlinarith

/-- Upper bound on $\tilde{s}^2$ (`main.tex`, line 216): for $n, m \ge 2$,
$\tilde{s}^2 \le \frac{\hat{\theta}(1 - \hat{\theta})}{\min(n, m) - 1}$. -/
theorem cSquaredVar_le (hn : 2 ≤ Fintype.card ι₁) (hm : 2 ≤ Fintype.card ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredVar x y ≤
      sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y) /
        ((min (Fintype.card ι₁) (Fintype.card ι₂) : ℝ) - 1) := by
  have : Nonempty ι₁ := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty ι₂ := Fintype.card_pos_iff.mp (by omega)
  rcases le_total (Fintype.card ι₁) (Fintype.card ι₂) with hnm | hmn
  · have hmin : min (Fintype.card ι₁ : ℝ) (Fintype.card ι₂ : ℝ) = Fintype.card ι₁ :=
      min_eq_left (Nat.cast_le.mpr hnm)
    rw [hmin]
    exact cSquaredVar_le_left_sub_one hn hnm x y
  · have hmin : min (Fintype.card ι₁ : ℝ) (Fintype.card ι₂ : ℝ) = Fintype.card ι₂ :=
      min_eq_right (Nat.cast_le.mpr hmn)
    rw [hmin, ← cSquaredVar_swap]
    have hswap := cSquaredVar_le_left_sub_one hm hmn y x
    have hθ : sampleStochasticSuperiority y x = 1 - sampleStochasticSuperiority x y := by
      linarith [sampleStochasticSuperiority_add_swap x y]
    rw [hθ] at hswap
    convert hswap using 2
    ring

/-- Combined deterministic range $0 \le \tilde{s}^2 \le \hat{\theta}(1 - \hat{\theta}) /
(\min(n, m) - 1)$ (`main.tex`, line 216) for $n, m \ge 2$. -/
theorem cSquaredVar_mem_Icc (hn : 2 ≤ Fintype.card ι₁) (hm : 2 ≤ Fintype.card ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredVar x y ∈ Set.Icc 0
      (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y) /
        ((min (Fintype.card ι₁) (Fintype.card ι₂) : ℝ) - 1)) :=
  ⟨cSquaredVar_nonneg hn hm x y, cSquaredVar_le hn hm x y⟩

/-- Sharpness of the upper bound in  (`main.tex`, line 216): for every
$n, m \ge 2$, there exist finite samples $x : \mathrm{Fin}\ n \to \mathbb{R}$ and
$y : \mathrm{Fin}\ m \to \mathbb{R}$ with $0 < \hat{\theta} < 1$ attaining equality
$\tilde{s}^2 = \hat{\theta}(1 - \hat{\theta}) / (\min(n, m) - 1)$. -/
theorem exists_cSquaredVar_eq_upper_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ (x : Fin n → ℝ) (y : Fin m → ℝ),
      0 < sampleStochasticSuperiority x y ∧
      sampleStochasticSuperiority x y < 1 ∧
      cSquaredVar x y =
        sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y) /
          ((min n m : ℝ) - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  suffices hleft : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b →
      ∃ (x : Fin a → ℝ) (y : Fin b → ℝ),
        0 < sampleStochasticSuperiority x y ∧
        sampleStochasticSuperiority x y < 1 ∧
        cSquaredVar x y =
          sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y) / ((a : ℝ) - 1) by
    rcases le_total n m with hnm | hmn
    · obtain ⟨x, y, h0, h1, heq⟩ := hleft hn hnm
      have hmin : min (n : ℝ) (m : ℝ) = n := min_eq_left (Nat.cast_le.mpr hnm)
      rw [hmin]
      exact ⟨x, y, h0, h1, heq⟩
    · obtain ⟨y, x, h0, h1, heq⟩ := hleft hm hmn
      have hmin : min (n : ℝ) (m : ℝ) = m := min_eq_right (Nat.cast_le.mpr hmn)
      have hθ : sampleStochasticSuperiority x y = 1 - sampleStochasticSuperiority y x := by
        linarith [sampleStochasticSuperiority_add_swap x y]
      refine ⟨x, y, by linarith, by linarith, ?_⟩
      rw [hmin, ← cSquaredVar_swap, heq, hθ]; ring
  intro a b ha hab
  have hb : 2 ≤ b := le_trans ha hab
  let x : Fin a → ℝ := fun i ↦ if i.val = 0 then -1 else 1
  let y : Fin b → ℝ := fun _ ↦ 0
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have ha1 : (a : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hb1 : (b : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hrow : ∀ i : Fin a, (∑ j : Fin b, heaviside (y j - x i)) =
      if i.val = 0 then (b : ℝ) else 0 := fun i ↦ by
    by_cases hi : i.val = 0
    · simp [x, y, hi]
    · simp [x, y, hi]
  have htheta : sampleStochasticSuperiority x y = 1 / (a : ℝ) := by
    rw [sampleStochasticSuperiority_def]
    simp_rw [hrow, Fintype.card_fin]
    have hsum : (∑ i : Fin a, if i.val = 0 then (b : ℝ) else 0) = (b : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin a))]
      have hzero : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin a),
          (if i.val = 0 then (b : ℝ) else 0) = 0 := fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) (Finset.ne_of_mem_erase hi)
      rw [Finset.sum_congr rfl hzero]
      simp
    rw [hsum]
    field_simp [ha_pos.ne', hb_pos.ne']
  have hcol : ∀ j : Fin b, (∑ i : Fin a, heaviside (y j - x i)) = 1 := fun j ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin a))]
    have hzero : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin a),
        heaviside (y j - x i) = 0 := fun i hi ↦ by
      have hne : i.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
      simp [x, y, hne]
    rw [Finset.sum_congr rfl hzero]
    simp [x, y]
  have hnum := numerator_cSquaredVar_eq_interaction
    (by simpa using ha : 2 ≤ Fintype.card (Fin a))
    (by simpa using hb : 2 ≤ Fintype.card (Fin b)) (x := x) (y := y)
  simp only [Fintype.card_fin] at hnum
  have hsum_r_sq : (∑ i : Fin a, ((∑ j : Fin b, heaviside (y j - x i)) -
      (b : ℝ) * sampleStochasticSuperiority x y) ^ 2) =
      (b : ℝ) ^ 2 * ((a : ℝ) - 1) / (a : ℝ) := by
    simp_rw [hrow, htheta]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin a))]
    have hrest : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin a),
        ((if i.val = 0 then (b : ℝ) else 0) - (b : ℝ) * (1 / (a : ℝ))) ^ 2 =
          ((b : ℝ) / (a : ℝ)) ^ 2 := fun i hi ↦ by
      have hne : i.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
      simp only [hne, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    simp only [↓reduceIte]
    field_simp [ha_pos.ne']
    ring
  have hsum_c_sq : (∑ j : Fin b, ((∑ i : Fin a, heaviside (y j - x i)) -
      (a : ℝ) * sampleStochasticSuperiority x y) ^ 2) = 0 := by
    simp_rw [hcol, htheta]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : 1 - (a : ℝ) * (1 / (a : ℝ)) = 0 := by field_simp [ha_pos.ne']; ring
    rw [this, sq, mul_zero]
  have hsum_A_sq : (∑ i : Fin a, ∑ j : Fin b,
      (heaviside (y j - x i) - sampleStochasticSuperiority x y) ^ 2) =
      (b : ℝ) * ((a : ℝ) - 1) / (a : ℝ) := by
    have hrow_sq : ∀ i : Fin a, (∑ j : Fin b,
        (heaviside (y j - x i) - sampleStochasticSuperiority x y) ^ 2) =
        if i.val = 0 then (b : ℝ) * (1 - 1 / (a : ℝ)) ^ 2 else (b : ℝ) * (1 / (a : ℝ)) ^ 2 :=
      fun i ↦ by
        rw [htheta]
        by_cases hi : i.val = 0
        · simp [x, y, hi]
        · simp [x, y, hi]
    simp_rw [hrow_sq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin a))]
    have hrest : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin a),
        (if i.val = 0 then (b : ℝ) * (1 - 1 / (a : ℝ)) ^ 2 else (b : ℝ) * (1 / (a : ℝ)) ^ 2) =
          (b : ℝ) * (1 / (a : ℝ)) ^ 2 := fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) (Finset.ne_of_mem_erase hi)
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    simp only [↓reduceIte]
    field_simp [ha_pos.ne']
    ring
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [htheta]; positivity
  · rw [htheta, div_lt_one ha_pos]; exact_mod_cast (by omega : 1 < a)
  · rw [cSquaredVar_def]
    simp only [Fintype.card_fin]
    rw [hnum, hsum_r_sq, hsum_c_sq, hsum_A_sq, htheta]
    field_simp [ha_pos.ne', hb_pos.ne', ha1, hb1]
    ring

end UnbiasedVarianceEstimator

end Papers.arxiv_2609_19986
