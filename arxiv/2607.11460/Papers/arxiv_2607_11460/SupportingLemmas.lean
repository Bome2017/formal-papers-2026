module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2607_11460.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Supporting Technical Lemmas for Smooth WDRO

Supporting probability, combinatorial, and Gaussian moment lemmas from Villuendas, Besançon, and
Malick (`arXiv:2607.11460v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_11460.miniBatchMeasure`: uniform probability measure on `b`-element
  subsets of `Fin N`.
* `Papers.arxiv_2607_11460.integral_miniBatchAvg_eq`,
  `Papers.arxiv_2607_11460.integral_miniBatchAvg_card_eq`: mini-batch unbiasedness
  (Lemma 4).
* `Papers.arxiv_2607_11460.integral_norm_sq_miniBatchAvg_sub_eq`,
  `Papers.arxiv_2607_11460.integral_norm_sq_miniBatchAvg_sub_le`,
  `Papers.arxiv_2607_11460.integral_norm_sq_miniBatchAvg_sub_self`: finite-population variance
  formula for uniform sampling without replacement.
* `Papers.arxiv_2607_11460.log_integral_exp_le_integral_tilted`,
  `Papers.arxiv_2607_11460.log_integral_exp_le_integral_tilted_of_bounded`: Gibbs / log-sum-exp
  lower bound by expectation under the exponentially tilted measure (Lemma 5).
* `Papers.arxiv_2607_11460.integral_norm_sq_stdGaussian`,
  `Papers.arxiv_2607_11460.integral_sq_norm_sub_gaussianCenterMeasure`,
  `Papers.arxiv_2607_11460.integral_norm_pow_four_stdGaussian`,
  `Papers.arxiv_2607_11460.integral_pow_four_norm_sub_gaussianCenterMeasure`,
  `Papers.arxiv_2607_11460.integral_exp_neg_mul_norm_sq_stdGaussian`,
  `Papers.arxiv_2607_11460.integral_exp_neg_mul_norm_sq_gaussianCenterMeasure`: second, fourth,
  and negative quadratic exponential moments of `stdGaussian` and `gaussianCenterMeasure`.

## Source correspondence

* `wdro.tex:1433-1440` (`Lemma: mini-batch unbiasedness`): `miniBatchMeasure`,
  `integral_miniBatchAvg_eq`, `integral_miniBatchAvg_card_eq`.
* `wdro.tex:883-902` (finite-population variance formula):
  `integral_norm_sq_miniBatchAvg_sub_eq`, `integral_norm_sq_miniBatchAvg_sub_le`.
* `wdro.tex:1442-1454` (`lemma: log-sum-exp lowers the function`):
  `log_integral_exp_le_integral_tilted_of_bounded`, `log_integral_exp_le_integral_tilted`.
* `wdro.tex:680`, `wdro.tex:837-858` (Gaussian moment and exponential-moment bounds):
  `integral_sq_norm_sub_gaussianCenterMeasure`,
  `integral_exp_neg_mul_norm_sq_gaussianCenterMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_11460

/-! ### 1. Mini-batch uniform measure, unbiasedness, and finite-population variance -/

section MiniBatch

/-- Uniform measure on the `b`-element subsets of `Fin N` (mini-batch sampling without
replacement). -/
def miniBatchMeasure (N b : ℕ) : Measure (Finset (Fin N)) :=
  Measure.uniformOfFinset (Finset.powersetCard b (Finset.univ : Finset (Fin N)))

/-- Definitional unfolding of `miniBatchMeasure`. -/
theorem miniBatchMeasure_def (N b : ℕ) :
    miniBatchMeasure N b =
      Measure.uniformOfFinset (Finset.powersetCard b (Finset.univ : Finset (Fin N))) := by
  exact rfl

/-- `miniBatchMeasure N b` is a probability measure whenever `b ≤ N`. -/
theorem isProbabilityMeasure_miniBatchMeasure {N b : ℕ} (hbN : b ≤ N) :
    IsProbabilityMeasure (miniBatchMeasure N b) := by
  refine ⟨?_⟩
  rw [miniBatchMeasure_def, Measure.uniformOfFinset, sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hbN).ne')
    (ENNReal.natCast_ne_top _)

/-- Every mini-batch sampled from `miniBatchMeasure N b` belongs a.e. to `powersetCard b univ`. -/
theorem ae_mem_powersetCard_miniBatchMeasure (N b : ℕ) :
    ∀ᵐ J ∂miniBatchMeasure N b, J ∈ Finset.powersetCard b (Finset.univ : Finset (Fin N)) := by
  rw [ae_iff, miniBatchMeasure_def, Measure.uniformOfFinset_apply]
  convert ENNReal.zero_div
  simp

/-- Almost every mini-batch drawn from `miniBatchMeasure N b` has cardinality `b`. -/
theorem ae_card_miniBatchMeasure (N b : ℕ) :
    ∀ᵐ J ∂miniBatchMeasure N b, J.card = b :=
  (ae_mem_powersetCard_miniBatchMeasure N b).mono fun _ hJ ↦ (Finset.mem_powersetCard.mp hJ).2

/-- Integration against `miniBatchMeasure N b` reduces to the finite average over
`Finset.powersetCard b Finset.univ`. -/
theorem integral_miniBatchMeasure {N b : ℕ} (hbN : b ≤ N) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : Finset (Fin N) → F) :
    ∫ J, g J ∂miniBatchMeasure N b =
      ((N.choose b : ℝ))⁻¹ •
        ∑ J ∈ Finset.powersetCard b (Finset.univ : Finset (Fin N)), g J := by
  have hpos : 0 < N.choose b := Nat.choose_pos hbN
  have htop : (((Finset.powersetCard b (Finset.univ : Finset (Fin N))).card : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos.ne')
  rw [miniBatchMeasure_def, Measure.uniformOfFinset, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.smul_sum]
  · intro J _
    exact (integrable_dirac (by simp : ‖g J‖ₑ < ⊤)).smul_measure htop

private lemma choose_pred_mul_eq {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) :
    N * (N - 1).choose (b - 1) = N.choose b * b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (hb.trans hbN)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  simpa [Nat.add_sub_cancel] using Nat.add_one_mul_choose_eq n k

private lemma card_filter_mem_powersetCard (N b : ℕ) (hb : 1 ≤ b) (k : Fin N) :
    ((Finset.powersetCard b (Finset.univ : Finset (Fin N))).filter (fun J ↦ k ∈ J)).card =
      (N - 1).choose (b - 1) := by
  have heq : (Finset.powersetCard b (Finset.univ : Finset (Fin N))).filter (fun J ↦ k ∈ J) =
      (Finset.powersetCard b (Finset.univ : Finset (Fin N))).filter
        (fun J ↦ ({k} : Finset (Fin N)) ⊆ J) := by
    ext J
    simp [Finset.singleton_subset_iff]
  rw [heq, Finset.card_filter_powersetCard_subset {k} Finset.univ b
    (Finset.subset_univ _) (by simpa using hb)]
  simp

private lemma card_filter_mem_pair_powersetCard (N b : ℕ) (hb2 : 2 ≤ b) {k l : Fin N}
    (hkl : k ≠ l) :
    ((Finset.powersetCard b (Finset.univ : Finset (Fin N))).filter
        (fun J ↦ k ∈ J ∧ l ∈ J)).card =
      (N - 2).choose (b - 2) := by
  have heq : (Finset.powersetCard b (Finset.univ : Finset (Fin N))).filter
      (fun J ↦ k ∈ J ∧ l ∈ J) =
      (Finset.powersetCard b (Finset.univ : Finset (Fin N))).filter
        (fun J ↦ ({k, l} : Finset (Fin N)) ⊆ J) := by
    ext J
    simp [Finset.insert_subset_iff]
  have hcard2 : ({k, l} : Finset (Fin N)).card = 2 := Finset.card_pair hkl
  rw [heq, Finset.card_filter_powersetCard_subset {k, l} Finset.univ b
    (Finset.subset_univ _) (hcard2 ▸ hb2)]
  simp [hcard2]

/-- **Lemma 4 (`Lemma: mini-batch unbiasedness`)**: the empirical average over a uniform
`b`-element mini-batch is an unbiased estimator of the full-sample average. -/
theorem integral_miniBatchAvg_eq {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : Fin N → E) :
    ∫ J, (b : ℝ)⁻¹ • ∑ k ∈ J, x k ∂miniBatchMeasure N b =
      (N : ℝ)⁻¹ • ∑ k : Fin N, x k := by
  rw [integral_miniBatchMeasure hbN]
  have hsum : ∑ J ∈ Finset.powersetCard b (Finset.univ : Finset (Fin N)),
      (b : ℝ)⁻¹ • ∑ k ∈ J, x k =
      (b : ℝ)⁻¹ • ∑ k : Fin N, ((N - 1).choose (b - 1) : ℝ) • x k := by
    rw [← Finset.smul_sum]
    congr 1
    calc
      ∑ J ∈ Finset.powersetCard b (Finset.univ : Finset (Fin N)), ∑ k ∈ J, x k
        = ∑ J ∈ Finset.powersetCard b (Finset.univ : Finset (Fin N)),
            ∑ k : Fin N, (if k ∈ J then x k else 0) := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ k : Fin N, ∑ J ∈ Finset.powersetCard b (Finset.univ : Finset (Fin N)),
            (if k ∈ J then x k else 0) := Finset.sum_comm
      _ = ∑ k : Fin N, ((N - 1).choose (b - 1) : ℝ) • x k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, card_filter_mem_powersetCard N b hb k,
            ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hsum, ← Finset.smul_sum, smul_smul, smul_smul]
  congr 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hb.trans hbN)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hch_pos : (0 : ℝ) < N.choose b := Nat.cast_pos.mpr (Nat.choose_pos hbN)
  have hrel : (N : ℝ) * ((N - 1).choose (b - 1) : ℝ) = (N.choose b : ℝ) * (b : ℝ) := by
    exact_mod_cast choose_pred_mul_eq hb hbN
  field_simp
  linarith

/-- **Lemma 4 (`Lemma: mini-batch unbiasedness`, `|J|`-denominator form)**: using `J.card⁻¹` in
the mini-batch estimator yields the exact same expectation. -/
theorem integral_miniBatchAvg_card_eq {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : Fin N → E) :
    ∫ J, (J.card : ℝ)⁻¹ • ∑ k ∈ J, x k ∂miniBatchMeasure N b =
      (N : ℝ)⁻¹ • ∑ k : Fin N, x k := by
  have hcongr : ∫ J, (J.card : ℝ)⁻¹ • ∑ k ∈ J, x k ∂miniBatchMeasure N b =
      ∫ J, (b : ℝ)⁻¹ • ∑ k ∈ J, x k ∂miniBatchMeasure N b := by
    refine integral_congr_ae ?_
    filter_upwards [ae_card_miniBatchMeasure N b] with J hJ
    rw [hJ]
  exact hcongr.trans (integral_miniBatchAvg_eq hb hbN x)

private lemma sum_sub_mean_eq_zero {N : ℕ} (hN : 0 < N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : Fin N → E) :
    ∑ k : Fin N, (m k - (N : ℝ)⁻¹ • ∑ i : Fin N, m i) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN0, one_smul, sub_self]

/-- **Finite-population variance formula** for uniform sampling without replacement (`b`
denominator). -/
theorem integral_norm_sq_miniBatchAvg_sub_eq {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) (hN : 2 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : Fin N → E) :
    ∫ J, ‖(b : ℝ)⁻¹ • ∑ k ∈ J, m k - (N : ℝ)⁻¹ • ∑ k : Fin N, m k‖ ^ 2 ∂miniBatchMeasure N b =
      ((N - b : ℝ) / (b * (N - 1))) *
        ((N : ℝ)⁻¹ * ∑ k : Fin N, ‖m k - (N : ℝ)⁻¹ • ∑ i : Fin N, m i‖ ^ 2) := by
  let mBar : E := (N : ℝ)⁻¹ • ∑ k : Fin N, m k
  let y : Fin N → E := fun k ↦ m k - mBar
  have hy_sum : ∑ k : Fin N, y k = 0 := sum_sub_mean_eq_zero (by omega) m
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_0 : (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hch_pos : (0 : ℝ) < N.choose b := Nat.cast_pos.mpr (Nat.choose_pos hbN)
  have hint_J : ∀ J ∈ Finset.powersetCard b (Finset.univ : Finset (Fin N)),
      ‖(b : ℝ)⁻¹ • ∑ k ∈ J, m k - mBar‖ ^ 2 =
        (b : ℝ)⁻¹ ^ 2 * ∑ k ∈ J, ∑ l ∈ J, ⟪y k, y l⟫ := by
    intro J hJ
    have hcard : J.card = b := (Finset.mem_powersetCard.mp hJ).2
    have hmBar : mBar = (b : ℝ)⁻¹ • ∑ _k ∈ J, mBar := by
      rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb0,
        one_smul]
    have hdiff : (b : ℝ)⁻¹ • ∑ k ∈ J, m k - mBar = (b : ℝ)⁻¹ • ∑ k ∈ J, y k := by
      calc
        (b : ℝ)⁻¹ • ∑ k ∈ J, m k - mBar
          = (b : ℝ)⁻¹ • ∑ k ∈ J, m k - (b : ℝ)⁻¹ • ∑ _k ∈ J, mBar := by
            conv_lhs => rw [hmBar]
        _ = (b : ℝ)⁻¹ • (∑ k ∈ J, m k - ∑ _k ∈ J, mBar) := by rw [smul_sub]
        _ = (b : ℝ)⁻¹ • ∑ k ∈ J, y k := by rw [← Finset.sum_sub_distrib]
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq,
      sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
  rw [integral_miniBatchMeasure hbN]
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl hint_J, ← Finset.mul_sum]
  let S := Finset.powersetCard b (Finset.univ : Finset (Fin N))
  let B : ℕ := if 2 ≤ b then (N - 2).choose (b - 2) else 0
  have hpair_count : ∀ k l : Fin N,
      (S.filter (fun J ↦ k ∈ J ∧ l ∈ J)).card =
        if k = l then (N - 1).choose (b - 1) else B := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, and_self]
      exact card_filter_mem_powersetCard N b hb k
    · simp only [hkl, ↓reduceIte, B]
      split_ifs with hb2
      · exact card_filter_mem_pair_powersetCard N b hb2 hkl
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro J hJ ⟨hkJ, hlJ⟩
        have hsub : ({k, l} : Finset (Fin N)) ⊆ J := Finset.insert_subset_iff.mpr ⟨hkJ, by simpa⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hkl, (Finset.mem_powersetCard.mp hJ).2] at hle
        omega
  have hdouble : ∑ J ∈ S, ∑ k ∈ J, ∑ l ∈ J, ⟪y k, y l⟫ =
      (((N - 1).choose (b - 1) : ℝ) - (B : ℝ)) * ∑ k : Fin N, ‖y k‖ ^ 2 := by
    calc
      ∑ J ∈ S, ∑ k ∈ J, ∑ l ∈ J, ⟪y k, y l⟫
        = ∑ J ∈ S, ∑ k : Fin N, ∑ l : Fin N, (if k ∈ J ∧ l ∈ J then ⟪y k, y l⟫ else 0) := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          have h1 : ∀ k ∈ J, ∑ l ∈ J, ⟪y k, y l⟫ =
              ∑ l : Fin N, (if k ∈ J ∧ l ∈ J then ⟪y k, y l⟫ else 0) := by
            intro k hk
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun l _ ↦ l) ?_ ?_ ?_ ?_
            · intro l hl; simp [hk, hl]
            · intro _ _ _ _ h; exact h
            · intro l hl; exact ⟨l, (Finset.mem_filter.mp hl).2.2, rfl⟩
            · intro l _; rfl
          have h2 : ∑ k : Fin N, (if k ∈ J then ∑ l : Fin N,
                (if k ∈ J ∧ l ∈ J then ⟪y k, y l⟫ else 0) else 0) =
              ∑ k : Fin N, ∑ l : Fin N, (if k ∈ J ∧ l ∈ J then ⟪y k, y l⟫ else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs with hk
            · rfl
            · simp [hk]
          calc
            ∑ k ∈ J, ∑ l ∈ J, ⟪y k, y l⟫
              = ∑ k ∈ J, ∑ l : Fin N, (if k ∈ J ∧ l ∈ J then ⟪y k, y l⟫ else 0) :=
                Finset.sum_congr rfl h1
            _ = ∑ k : Fin N, (if k ∈ J then ∑ l : Fin N,
                  (if k ∈ J ∧ l ∈ J then ⟪y k, y l⟫ else 0) else 0) := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            _ = _ := h2
      _ = ∑ k : Fin N, ∑ l : Fin N, ∑ J ∈ S, (if k ∈ J ∧ l ∈ J then ⟪y k, y l⟫ else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ k : Fin N, ∑ l : Fin N,
            ((S.filter (fun J ↦ k ∈ J ∧ l ∈ J)).card : ℝ) * ⟪y k, y l⟫ := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
      _ = ∑ k : Fin N, ∑ l : Fin N,
            ((if k = l then ((N - 1).choose (b - 1) : ℝ) - (B : ℝ) else 0) * ⟪y k, y l⟫ +
              (B : ℝ) * ⟪y k, y l⟫) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hpair_count k l]
          split_ifs <;> ring
      _ = (∑ k : Fin N, ∑ l : Fin N,
              (if k = l then (((N - 1).choose (b - 1) : ℝ) - (B : ℝ)) * ⟪y k, y l⟫ else 0)) +
            (B : ℝ) * ∑ k : Fin N, ∑ l : Fin N, ⟪y k, y l⟫ := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            split_ifs <;> ring
          · simp_rw [Finset.mul_sum]
      _ = (((N - 1).choose (b - 1) : ℝ) - (B : ℝ)) * ∑ k : Fin N, ‖y k‖ ^ 2 := by
          have hcross : ∑ k : Fin N, ∑ l : Fin N, ⟪y k, y l⟫ = 0 := by
            simp_rw [← inner_sum, hy_sum, inner_zero_right, Finset.sum_const_zero]
          have hdiag : ∑ k : Fin N, ∑ l : Fin N,
              (if k = l then (((N - 1).choose (b - 1) : ℝ) - (B : ℝ)) * ⟪y k, y l⟫ else 0) =
              (((N - 1).choose (b - 1) : ℝ) - (B : ℝ)) * ∑ k : Fin N, ‖y k‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp
          rw [hcross, mul_zero, add_zero, hdiag]
  rw [hdouble]
  have hcoeff : ((N.choose b : ℝ))⁻¹ * ((b : ℝ)⁻¹ ^ 2 *
      (((N - 1).choose (b - 1) : ℝ) - (B : ℝ))) =
      ((N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) * (N : ℝ)⁻¹ := by
    have hrel1 : (N : ℝ) * ((N - 1).choose (b - 1) : ℝ) = (N.choose b : ℝ) * (b : ℝ) := by
      exact_mod_cast choose_pred_mul_eq hb hbN
    by_cases hb2 : 2 ≤ b
    · have hB : (B : ℝ) = ((N - 2).choose (b - 2) : ℝ) := by simp [B, hb2]
      have hrel2 : ((N : ℝ) - 1) * ((N - 2).choose (b - 2) : ℝ) =
          ((N - 1).choose (b - 1) : ℝ) * ((b : ℝ) - 1) := by
        have hnat : (N - 1) * ((N - 1) - 1).choose ((b - 1) - 1) =
            (N - 1).choose (b - 1) * (b - 1) :=
          choose_pred_mul_eq (by omega) (by omega)
        have hnat' : (N - 1) * (N - 2).choose (b - 2) = (N - 1).choose (b - 1) * (b - 1) := by
          simpa [Nat.sub_sub] using hnat
        have hcast : ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (b - 2) : ℝ) =
            ((N - 1).choose (b - 1) : ℝ) * ((b - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat'
        rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hb, Nat.cast_one] at hcast
      rw [hB]
      field_simp
      nlinarith
    · have hb1 : b = 1 := by omega
      subst hb1
      have hB : (B : ℝ) = 0 := by simp [B]
      simp only [Nat.cast_one, inv_one, one_pow, one_mul, Nat.choose_one_right, Nat.sub_self,
        Nat.choose_zero_right, hB, sub_zero, mul_one]
      field_simp
  calc
    (N.choose b : ℝ)⁻¹ * ((b : ℝ)⁻¹ ^ 2 *
        ((((N - 1).choose (b - 1) : ℝ) - (B : ℝ)) * ∑ k : Fin N, ‖y k‖ ^ 2))
      = ((N.choose b : ℝ)⁻¹ * ((b : ℝ)⁻¹ ^ 2 *
          (((N - 1).choose (b - 1) : ℝ) - (B : ℝ)))) * ∑ k : Fin N, ‖y k‖ ^ 2 := by ring
    _ = ((N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) * (N : ℝ)⁻¹ * ∑ k : Fin N, ‖y k‖ ^ 2 := by
        rw [hcoeff]
    _ = ((N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) *
          ((N : ℝ)⁻¹ * ∑ k : Fin N, ‖y k‖ ^ 2) := by ring

/-- **Finite-population variance formula** with `J.card⁻¹` denominator. -/
theorem integral_norm_sq_miniBatchAvg_card_sub_eq {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N)
    (hN : 2 ≤ N) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : Fin N → E) :
    ∫ J, ‖(J.card : ℝ)⁻¹ • ∑ k ∈ J, m k - (N : ℝ)⁻¹ • ∑ k : Fin N, m k‖ ^ 2
        ∂miniBatchMeasure N b =
      ((N - b : ℝ) / (b * (N - 1))) *
        ((N : ℝ)⁻¹ * ∑ k : Fin N, ‖m k - (N : ℝ)⁻¹ • ∑ i : Fin N, m i‖ ^ 2) := by
  have hcongr :
      ∫ J, ‖(J.card : ℝ)⁻¹ • ∑ k ∈ J, m k - (N : ℝ)⁻¹ • ∑ k : Fin N, m k‖ ^ 2
          ∂miniBatchMeasure N b =
        ∫ J, ‖(b : ℝ)⁻¹ • ∑ k ∈ J, m k - (N : ℝ)⁻¹ • ∑ k : Fin N, m k‖ ^ 2
          ∂miniBatchMeasure N b := by
    refine integral_congr_ae ?_
    filter_upwards [ae_card_miniBatchMeasure N b] with J hJ
    rw [hJ]
  exact hcongr.trans (integral_norm_sq_miniBatchAvg_sub_eq hb hbN hN m)

private lemma sum_norm_sub_mean_sq_le {N : ℕ} (hN : 0 < N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → E) {C : ℝ} (hm : ∀ k, ‖m k‖ ≤ C) :
    (N : ℝ)⁻¹ * ∑ k : Fin N, ‖m k - (N : ℝ)⁻¹ • ∑ i : Fin N, m i‖ ^ 2 ≤ C ^ 2 := by
  let mBar : E := (N : ℝ)⁻¹ • ∑ i : Fin N, m i
  have hy_sum : ∑ k : Fin N, (m k - mBar) = 0 := sum_sub_mean_eq_zero hN m
  have hexpand : ∑ k : Fin N, ‖m k‖ ^ 2 =
      ∑ k : Fin N, ‖m k - mBar‖ ^ 2 + (N : ℝ) * ‖mBar‖ ^ 2 := by
    have hpt : ∀ k : Fin N, ‖m k‖ ^ 2 =
        ‖m k - mBar‖ ^ 2 + 2 * ⟪m k - mBar, mBar⟫ + ‖mBar‖ ^ 2 := by
      intro k
      have hmk : m k = (m k - mBar) + mBar := (sub_add_cancel (m k) mBar).symm
      conv_lhs => rw [hmk]
      exact norm_add_sq_real (m k - mBar) mBar
    rw [Finset.sum_congr rfl fun k _ ↦ hpt k, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hcross : ∑ k : Fin N, 2 * ⟪m k - mBar, mBar⟫ = 0 := by
      rw [← Finset.mul_sum, ← sum_inner, hy_sum, inner_zero_left, mul_zero]
    rw [hcross, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle_sum : ∑ k : Fin N, ‖m k - mBar‖ ^ 2 ≤ ∑ k : Fin N, ‖m k‖ ^ 2 := by
    have hnonneg : 0 ≤ (N : ℝ) * ‖mBar‖ ^ 2 := by positivity
    linarith
  have hk0 : Fin N := ⟨0, hN⟩
  have hC0 : 0 ≤ C := (norm_nonneg (m hk0)).trans (hm hk0)
  have hsum_C : ∑ k : Fin N, ‖m k‖ ^ 2 ≤ (N : ℝ) * C ^ 2 := by
    calc
      ∑ k : Fin N, ‖m k‖ ^ 2 ≤ ∑ _k : Fin N, C ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ sq_le_sq' (by linarith [norm_nonneg (m k), hm k]) (hm k)
      _ = (N : ℝ) * C ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc
    (N : ℝ)⁻¹ * ∑ k : Fin N, ‖m k - mBar‖ ^ 2
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * C ^ 2) := by
        gcongr
        exact hle_sum.trans hsum_C
    _ = C ^ 2 := by field_simp

/-- **Uniform finite-population variance bound** when `‖m k‖ ≤ C` for all `k`. -/
theorem integral_norm_sq_miniBatchAvg_sub_le {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) (hN : 2 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → E) {C : ℝ} (hm : ∀ k, ‖m k‖ ≤ C) :
    ∫ J, ‖(b : ℝ)⁻¹ • ∑ k ∈ J, m k - (N : ℝ)⁻¹ • ∑ k : Fin N, m k‖ ^ 2 ∂miniBatchMeasure N b ≤
      ((N - b : ℝ) / (b * (N - 1))) * C ^ 2 := by
  rw [integral_norm_sq_miniBatchAvg_sub_eq hb hbN hN m]
  have hfactor : 0 ≤ (N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1)) := by
    have hNb : (b : ℝ) ≤ N := Nat.cast_le.mpr hbN
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      linarith
    exact div_nonneg (sub_nonneg.mpr hNb) (mul_pos hb_pos hN1).le
  exact mul_le_mul_of_nonneg_left (sum_norm_sub_mean_sq_le (by omega) m hm) hfactor

/-- **Uniform finite-population variance bound** with `J.card⁻¹` denominator. -/
theorem integral_norm_sq_miniBatchAvg_card_sub_le {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N)
    (hN : 2 ≤ N) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → E) {C : ℝ} (hm : ∀ k, ‖m k‖ ≤ C) :
    ∫ J, ‖(J.card : ℝ)⁻¹ • ∑ k ∈ J, m k - (N : ℝ)⁻¹ • ∑ k : Fin N, m k‖ ^ 2
        ∂miniBatchMeasure N b ≤
      ((N - b : ℝ) / (b * (N - 1))) * C ^ 2 := by
  rw [integral_norm_sq_miniBatchAvg_card_sub_eq hb hbN hN m]
  have hfactor : 0 ≤ (N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1)) := by
    have hNb : (b : ℝ) ≤ N := Nat.cast_le.mpr hbN
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      linarith
    exact div_nonneg (sub_nonneg.mpr hNb) (mul_pos hb_pos hN1).le
  exact mul_le_mul_of_nonneg_left (sum_norm_sub_mean_sq_le (by omega) m hm) hfactor

/-- When `b = N`, the mini-batch variance vanishes (including `N = 1`). -/
theorem integral_norm_sq_miniBatchAvg_sub_self (N : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : Fin N → E) :
    ∫ J, ‖(N : ℝ)⁻¹ • ∑ k ∈ J, m k - (N : ℝ)⁻¹ • ∑ k : Fin N, m k‖ ^ 2
        ∂miniBatchMeasure N N = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_mem_powersetCard_miniBatchMeasure N N] with J hJ
  have huniv : J = Finset.univ :=
    Finset.eq_univ_of_card J (by simpa using (Finset.mem_powersetCard.mp hJ).2)
  simp [huniv]

/-- When `b = N`, the mini-batch variance with `J.card⁻¹` denominator vanishes
(`N = 1` included). -/
theorem integral_norm_sq_miniBatchAvg_card_sub_self (N : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : Fin N → E) :
    ∫ J, ‖(J.card : ℝ)⁻¹ • ∑ k ∈ J, m k - (N : ℝ)⁻¹ • ∑ k : Fin N, m k‖ ^ 2
        ∂miniBatchMeasure N N = 0 := by
  have hcongr :
      ∫ J, ‖(J.card : ℝ)⁻¹ • ∑ k ∈ J, m k - (N : ℝ)⁻¹ • ∑ k : Fin N, m k‖ ^ 2
          ∂miniBatchMeasure N N =
        ∫ J, ‖(N : ℝ)⁻¹ • ∑ k ∈ J, m k - (N : ℝ)⁻¹ • ∑ k : Fin N, m k‖ ^ 2
          ∂miniBatchMeasure N N := by
    refine integral_congr_ae ?_
    filter_upwards [ae_card_miniBatchMeasure N N] with J hJ
    rw [hJ]
  exact hcongr.trans (integral_norm_sq_miniBatchAvg_sub_self N m)

end MiniBatch

/-! ### 2. Log-sum-exp lower bound by Gibbs-tilted expectation (Lemma 5) -/

section LogSumExpTilted

/-- **Lemma 5 (`lemma: log-sum-exp lowers the function`)**, general integrable form: for any
probability measure `P` and measurable `g` such that `exp ∘ g` and `g * exp ∘ g` are
`P`-integrable, `log (∫ exp g dP) ≤ ∫ g d(P.tilted g)`. -/
theorem log_integral_exp_le_integral_tilted {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hexp : Integrable (fun ω ↦ Real.exp (g ω)) P)
    (hmul : Integrable (fun ω ↦ g ω * Real.exp (g ω)) P) :
    Real.log (∫ ω, Real.exp (g ω) ∂P) ≤ ∫ ω, g ω ∂(P.tilted g) := by
  let Z : ℝ := ∫ ω, Real.exp (g ω) ∂P
  have hZ : 0 < Z := integral_exp_pos hexp
  let u : Ω → ℝ := fun ω ↦ Real.exp (g ω) / Z
  have hu_pos : ∀ ω, 0 < u ω := fun ω ↦ div_pos (Real.exp_pos (g ω)) hZ
  have hu_int : Integrable u P := hexp.div_const Z
  have hu_integral : ∫ ω, u ω ∂P = 1 := by
    simp only [u, integral_div]
    exact div_self hZ.ne'
  have hu_log_eq : ∀ ω, u ω * Real.log (u ω) =
      Z⁻¹ * (g ω * Real.exp (g ω)) - Real.log Z * u ω := by
    intro ω
    simp only [u, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  have hulog_int : Integrable (fun ω ↦ u ω * Real.log (u ω)) P := by
    simp_rw [hu_log_eq]
    exact (hmul.const_mul Z⁻¹).sub (hu_int.const_mul (Real.log Z))
  have hgibbs : ∀ ω, u ω - 1 ≤ u ω * Real.log (u ω) := by
    intro ω
    have hlog_inv : Real.log ((u ω)⁻¹) ≤ (u ω)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr (hu_pos ω))
    have hmul_le := mul_le_mul_of_nonneg_left hlog_inv (hu_pos ω).le
    rw [Real.log_inv, mul_neg, mul_sub, mul_one, mul_inv_cancel₀ (hu_pos ω).ne'] at hmul_le
    linarith
  have hmono : ∫ ω, (u ω - 1) ∂P ≤ ∫ ω, u ω * Real.log (u ω) ∂P :=
    integral_mono (hu_int.sub (integrable_const 1)) hulog_int hgibbs
  have hlhs : ∫ ω, (u ω - 1) ∂P = 0 := by
    rw [integral_sub hu_int (integrable_const 1), hu_integral, integral_const, probReal_univ,
      smul_eq_mul, mul_one, sub_self]
  have hrhs : ∫ ω, u ω * Real.log (u ω) ∂P =
      (∫ ω, g ω ∂(P.tilted g)) - Real.log Z := by
    simp_rw [hu_log_eq]
    rw [integral_sub (hmul.const_mul Z⁻¹) (hu_int.const_mul (Real.log Z)),
      integral_const_mul, integral_const_mul, hu_integral, mul_one,
      MeasureTheory.integral_tilted]
    congr 1
    simp only [smul_eq_mul, div_eq_inv_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    ring
  linarith

/-- **Lemma 5 (`lemma: log-sum-exp lowers the function`)**: for a probability measure `P` and a
bounded `P`-measurable function `g : Ω → ℝ`, `log (∫ exp g dP) ≤ ∫ g d(P.tilted g)`. -/
theorem log_integral_exp_le_integral_tilted_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg_meas : AEStronglyMeasurable g P) (hg_bdd : ∃ B : ℝ, ∀ ω, |g ω| ≤ B) :
    Real.log (∫ ω, Real.exp (g ω) ∂P) ≤ ∫ ω, g ω ∂(P.tilted g) := by
  obtain ⟨B, hB⟩ := hg_bdd
  have hexp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (g ω)) P :=
    Real.continuous_exp.comp_aestronglyMeasurable hg_meas
  have hexp : Integrable (fun ω ↦ Real.exp (g ω)) P := by
    refine Integrable.of_bound hexp_meas (Real.exp B) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB ω))
  have hmul : Integrable (fun ω ↦ g ω * Real.exp (g ω)) P := by
    refine Integrable.of_bound (hg_meas.mul hexp_meas) (B * Real.exp B)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hB0 : 0 ≤ B := (abs_nonneg (g ω)).trans (hB ω)
    exact mul_le_mul (hB ω) (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB ω)))
      (Real.exp_pos _).le hB0
  exact log_integral_exp_le_integral_tilted hexp hmul

end LogSumExpTilted

/-! ### 3. Gaussian center measure moment formulas -/

section GaussianMoments

private lemma stdGaussian_map_norm_sq_eq (d : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ‖z‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure d := by
  simp

/-- `‖z‖ ^ 2` is integrable under `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integrable_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hid := IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) 2 ENNReal.ofNat_ne_top
  simpa only [id_eq] using hid.integrable_norm_pow two_ne_zero

/-- `‖z‖ ^ 4` is integrable under `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integrable_norm_pow_four_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 4)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hid := IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) 4 ENNReal.ofNat_ne_top
  simpa only [id_eq] using hid.integrable_norm_pow (by norm_num)

/-- `‖ξ - ζ‖ ^ 2` is integrable under `gaussianCenterMeasure ξ σ`. -/
theorem integrable_sq_norm_sub_gaussianCenterMeasure {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Integrable (fun ζ ↦ ‖ξ - ζ‖ ^ 2) (gaussianCenterMeasure ξ σ) := by
  rw [gaussianCenterMeasure_eq_map_stdGaussian,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  have hcomp : ((fun ζ ↦ ‖ξ - ζ‖ ^ 2) ∘ fun z ↦ ξ + σ • z) =
      fun z ↦ σ ^ 2 * ‖z‖ ^ 2 := by
    ext z
    simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hcomp]
  exact (integrable_norm_sq_stdGaussian d).const_mul (σ ^ 2)

/-- `‖ξ - ζ‖ ^ 4` is integrable under `gaussianCenterMeasure ξ σ`. -/
theorem integrable_pow_four_norm_sub_gaussianCenterMeasure {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Integrable (fun ζ ↦ ‖ξ - ζ‖ ^ 4) (gaussianCenterMeasure ξ σ) := by
  rw [gaussianCenterMeasure_eq_map_stdGaussian,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  have hcomp : ((fun ζ ↦ ‖ξ - ζ‖ ^ 4) ∘ fun z ↦ ξ + σ • z) =
      fun z ↦ σ ^ 4 * ‖z‖ ^ 4 := by
    ext z
    have h4 : |σ| ^ 4 = σ ^ 4 := by
      have : |σ| ^ 4 = (|σ| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]
      ring
    simp [norm_smul, Real.norm_eq_abs, mul_pow, h4]
  rw [hcomp]
  exact (integrable_norm_pow_four_stdGaussian d).const_mul (σ ^ 4)

/-- `exp (-a * ‖z‖ ^ 2)` is integrable under `stdGaussian` for `0 ≤ a`. -/
theorem integrable_exp_neg_mul_norm_sq_stdGaussian {d : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖z‖ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith [sq_nonneg ‖z‖]

/-- `exp (-a * ‖ξ - ζ‖ ^ 2)` is integrable under `gaussianCenterMeasure ξ σ` for `0 ≤ a`. -/
theorem integrable_exp_neg_mul_norm_sq_gaussianCenterMeasure {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun ζ ↦ Real.exp (-a * ‖ξ - ζ‖ ^ 2)) (gaussianCenterMeasure ξ σ) := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ζ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith [sq_nonneg ‖ξ - ζ‖]

/-- Second moment of the squared Euclidean norm under `stdGaussian`: `E[‖Z‖²] = d`. -/
theorem integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = d := by
  calc
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d))
      = ∫ x : ℝ, x ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ‖z‖ ^ 2)) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ x : ℝ, x ∂TauCeti.Probability.chiSquaredMeasure d := by
        rw [stdGaussian_map_norm_sq_eq]
    _ = d := TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg d)

/-- Second moment of `‖ξ - ζ‖²` under `gaussianCenterMeasure ξ σ`: `E[‖ξ - ζ‖²] = σ² d`. -/
theorem integral_sq_norm_sub_gaussianCenterMeasure {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ∫ ζ, ‖ξ - ζ‖ ^ 2 ∂gaussianCenterMeasure ξ σ = σ ^ 2 * d := by
  rw [integral_gaussianCenterMeasure ξ σ _ (by fun_prop)]
  have hsub : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖ξ - (ξ + σ • z)‖ ^ 2) =
      fun z ↦ σ ^ 2 * ‖z‖ ^ 2 := by
    ext z
    simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsub, integral_const_mul, integral_norm_sq_stdGaussian]

/-- Fourth moment of the Euclidean norm under `stdGaussian`: `E[‖Z‖⁴] = d * (d + 2)`. -/
theorem integral_norm_pow_four_stdGaussian (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 4 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      d * (d + 2) := by
  have hmap : ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 4 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.chiSquaredMeasure d := by
    have h4 : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 4) =
        (fun x : ℝ ↦ x ^ 2) ∘ fun z ↦ ‖z‖ ^ 2 := by
      ext z
      simp only [Function.comp_apply]
      ring
    rw [h4, ← stdGaussian_map_norm_sq_eq, integral_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [TauCeti.Probability.chiSquaredMeasure_zero]
  · have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hq : -((d : ℝ) / 2) < (2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hrpow : ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.chiSquaredMeasure d =
        ∫ x : ℝ, x ^ (2 : ℝ) ∂TauCeti.Probability.chiSquaredMeasure d := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact (Real.rpow_two x).symm
    rw [hrpow, TauCeti.Probability.integral_rpow_chiSquaredMeasure hdR hq]
    have h1 : (d : ℝ) / 2 ≠ 0 := (half_pos hdR).ne'
    have h2 : (d : ℝ) / 2 + 1 ≠ 0 := by positivity
    have hG : Real.Gamma ((d : ℝ) / 2 + 2) =
        ((d : ℝ) / 2 + 1) * ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) := by
      rw [show (d : ℝ) / 2 + 2 = ((d : ℝ) / 2 + 1) + 1 by ring,
        Real.Gamma_add_one h2, Real.Gamma_add_one h1]
      ring
    rw [hG]
    have hG0 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hdR)).ne'
    field_simp
    ring

/-- Fourth moment of `‖ξ - ζ‖` under `gaussianCenterMeasure ξ σ`: `E[‖ξ - ζ‖⁴] = σ⁴ d (d + 2)`. -/
theorem integral_pow_four_norm_sub_gaussianCenterMeasure {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ∫ ζ, ‖ξ - ζ‖ ^ 4 ∂gaussianCenterMeasure ξ σ = σ ^ 4 * d * (d + 2) := by
  rw [integral_gaussianCenterMeasure ξ σ _ (by fun_prop)]
  have hsub : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖ξ - (ξ + σ • z)‖ ^ 4) =
      fun z ↦ σ ^ 4 * ‖z‖ ^ 4 := by
    ext z
    have h4 : |σ| ^ 4 = σ ^ 4 := by
      have : |σ| ^ 4 = (|σ| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]
      ring
    simp [norm_smul, Real.norm_eq_abs, mul_pow, h4]
  rw [hsub, integral_const_mul, integral_norm_pow_four_stdGaussian]
  ring

/-- Quadratic exponential moment under `stdGaussian`:
`E[exp (-a ‖Z‖²)] = (1 + 2 a) ^ (-d / 2)` for `0 ≤ a`. -/
theorem integral_exp_neg_mul_norm_sq_stdGaussian {d : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-a * ‖z‖ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (1 + 2 * a) ^ (-(d : ℝ) / 2) := by
  have hmap : ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-a * ‖z‖ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      mgf id (TauCeti.Probability.chiSquaredMeasure d) (-a) := by
    have h1 : ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-a * ‖z‖ ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        ∫ x : ℝ, Real.exp (-a * x)
          ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ‖z‖ ^ 2)) :=
      (integral_map (φ := fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
        (f := fun x : ℝ ↦ Real.exp (-a * x)) (by fun_prop) (by fun_prop)).symm
    rw [h1, stdGaussian_map_norm_sq_eq, mgf]
    rfl
  rw [hmap, TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg d) (by linarith)]
  congr 1 <;> ring

/-- Quadratic exponential moment under `gaussianCenterMeasure ξ σ`:
`E[exp (-a ‖ξ - ζ‖²)] = (1 + 2 a σ²) ^ (-d / 2)` for `0 ≤ a`. -/
theorem integral_exp_neg_mul_norm_sq_gaussianCenterMeasure {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ ζ, Real.exp (-a * ‖ξ - ζ‖ ^ 2) ∂gaussianCenterMeasure ξ σ =
      (1 + 2 * a * σ ^ 2) ^ (-(d : ℝ) / 2) := by
  rw [integral_gaussianCenterMeasure ξ σ _ (by fun_prop)]
  have hsub : (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖ξ - (ξ + σ • z)‖ ^ 2)) =
      fun z ↦ Real.exp (-(a * σ ^ 2) * ‖z‖ ^ 2) := by
    ext z
    simp only [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring_nf
  rw [hsub, integral_exp_neg_mul_norm_sq_stdGaussian (mul_nonneg ha (sq_nonneg σ))]
  ring_nf

end GaussianMoments

end Papers.arxiv_2607_11460

end
