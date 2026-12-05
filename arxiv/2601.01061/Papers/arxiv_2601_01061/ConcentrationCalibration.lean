module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Erkao Bao, Linqi Song, "A UCB
   Bandit Algorithm for General ML-Based Estimators", arXiv:2601.01061 (v1),
   https://arxiv.org/abs/2601.01061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01061.CGFDuality

/-!
# Sample-Mean CGF Scaling, Concentration Inequalities, and Learning-Curve Calibration

This module formalizes Section 3 (Equation (1)), Section 4 (Theorem 4.3 and Theorem 4.4), and
Section 5 of Yajing Liu, Erkao Bao, and Linqi Song, *"A UCB Bandit Algorithm for General ML-Based
Estimators"* (`arXiv:2601.01061v1`):

1. **CGF and Fenchel–Legendre transform of the sample mean** (`ml_ucb.tex`, Section 4,
   Theorem 4.3): `sampleMean`, `centeredCGF_sampleMean`, `fenchelLegendre_sampleMean`, and
   `rateInv_fenchelLegendre_sampleMean`.
2. **Cramér–Chernoff and sub-Gaussian Hoeffding concentration inequalities**
   (`ml_ucb.tex`, Section 3 Equation (1) and Section 4 Theorem 4.4):
   `HasCGFUpperBound.measureReal_sub_ge_le`, `HasCGFUpperBound.measureReal_sub_le_neg_le`,
   `HasCGFUpperBound.measureReal_abs_sub_ge_le`, `hoeffding_sampleMean_ge_le`,
   `hoeffding_sampleMean_abs_ge_le`, and `exists_subgaussian_two_sided_hoeffding_gt_without_two`.
3. **Power-law learning curves and generalized $\psi$-decay calibration**
   (`ml_ucb.tex`, Section 5): `powerLawMSE`, `log_powerLawMSE`,
   `measureReal_abs_sub_ge_le_of_mse_le`, `HasGeneralizedPsiDecay`, `mlUCBGaussianScore`, and
   `mlUCBPracticalBonus`.

## Main declarations

* `Papers.arxiv_2601_01061.sampleMean`
* `Papers.arxiv_2601_01061.centeredCGF_sampleMean`
* `Papers.arxiv_2601_01061.fenchelLegendre_sampleMean`
* `Papers.arxiv_2601_01061.rateInv_fenchelLegendre_sampleMean`
* `Papers.arxiv_2601_01061.HasCGFUpperBound.measureReal_sub_ge_le`
* `Papers.arxiv_2601_01061.HasCGFUpperBound.measureReal_sub_le_neg_le`
* `Papers.arxiv_2601_01061.HasCGFUpperBound.measureReal_abs_sub_ge_le`
* `Papers.arxiv_2601_01061.hoeffding_sampleMean_ge_le`
* `Papers.arxiv_2601_01061.hoeffding_sampleMean_abs_ge_le`
* `Papers.arxiv_2601_01061.exists_subgaussian_two_sided_hoeffding_gt_without_two`
* `Papers.arxiv_2601_01061.powerLawMSE`
* `Papers.arxiv_2601_01061.log_powerLawMSE`
* `Papers.arxiv_2601_01061.measureReal_abs_sub_ge_le_of_mse_le`
* `Papers.arxiv_2601_01061.HasGeneralizedPsiDecay`
* `Papers.arxiv_2601_01061.mlUCBGaussianScore`
* `Papers.arxiv_2601_01061.mlUCBPracticalBonus`

## Source correspondence

* `ml_ucb.tex` (`arXiv:2601.01061v1`):
  - Section 3, Equation (1) (lines 209–214): `hoeffding_sampleMean_ge_le`,
    `hoeffding_sampleMean_abs_ge_le`, `exists_subgaussian_two_sided_hoeffding_gt_without_two`.
  - Section 4, Theorem 4.3 (lines 270–277): `centeredCGF_sampleMean`,
    `fenchelLegendre_sampleMean`, `rateInv_fenchelLegendre_sampleMean`.
  - Section 4, Theorem 4.4, Equation `\label{eq:concentration}` (lines 279–284):
    `HasCGFUpperBound.measureReal_sub_ge_le`, `HasCGFUpperBound.measureReal_sub_le_neg_le`,
    `HasCGFUpperBound.measureReal_abs_sub_ge_le`.
  - Section 5 (lines 313–360): `powerLawMSE`, `log_powerLawMSE`,
    `measureReal_abs_sub_ge_le_of_mse_le`, `HasGeneralizedPsiDecay`, `mlUCBGaussianScore`,
    `mlUCBPracticalBonus`, `mlUCBPracticalBonus_strictAnti_in_rate`.

## Formalization Notes

* In Section 3, Equation (1) (`ml_ucb.tex:211–214`), the displayed two-sided sub-Gaussian
  Hoeffding bound writes $\exp(-n t^2 / (2 \sigma^2))$ without the prefactor $2$ (compare
  Section 4, Theorem 4.4, `ml_ucb.tex:282`, which includes the factor $2$). The one-sided bound
  holds with $\exp(-n t^2 / (2 \sigma^2))$ (`hoeffding_sampleMean_ge_le`), the two-sided bound
  holds with $2 \exp(-n t^2 / (2 \sigma^2))$ (`hoeffding_sampleMean_abs_ge_le`), and a symmetric
  Rademacher witness at $n = 1, t = \sigma$ refutes the unscaled two-sided display
  (`exists_subgaussian_two_sided_hoeffding_gt_without_two`).
  See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01061

/-! ### 1. Theorem 4.3: CGF and Fenchel–Legendre Transform of the Sample Mean -/

section SampleMean

variable {Ω ι : Type*}

/-- The sample mean $\bar{X}_s(\omega) = \frac{1}{|s|} \sum_{i \in s} X_i(\omega)$ of a finite
family of random variables indexed by $s : \mathrm{Finset}\ \iota$. -/
def sampleMean (X : ι → Ω → ℝ) (s : Finset ι) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω

/-- Definitional unfolding of `sampleMean`. -/
lemma sampleMean_def (X : ι → Ω → ℝ) (s : Finset ι) (ω : Ω) :
    sampleMean X s ω = (s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω := rfl

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pointwise centered decomposition of the sample mean of identically distributed integrable
random variables: $\bar{X}_s(\omega) - \mathbb{E}[\bar{X}_s] = \frac{1}{|s|} \sum_{i \in s}
(X_i(\omega) - \mathbb{E}[X_i])$. -/
lemma sampleMean_sub_integral {X : ι → Ω → ℝ} {s : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hident : ∀ i ∈ s, IdentDistrib (X i) (X i₀) μ μ)
    (hint : Integrable (X i₀) μ) (ω : Ω) :
    sampleMean X s ω - μ[sampleMean X s] =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, (X i ω - μ[X i]) := by
  have hne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i₀, hi₀⟩)
  have hint_i : ∀ i ∈ s, Integrable (X i) μ := fun i hi ↦ (hident i hi).integrable_iff.mpr hint
  have hmean : μ[sampleMean X s] = μ[X i₀] := by
    unfold sampleMean
    rw [integral_const_mul, integral_finsetSum s hint_i]
    have hsum : ∑ i ∈ s, μ[X i] = (s.card : ℝ) * μ[X i₀] := by
      calc ∑ i ∈ s, μ[X i]
          = ∑ _i ∈ s, μ[X i₀] := Finset.sum_congr rfl fun i hi ↦ (hident i hi).integral_eq
        _ = (s.card : ℝ) * μ[X i₀] := by simp
    rw [hsum, inv_mul_cancel_left₀ hne]
  rw [hmean, sampleMean_def, Finset.sum_sub_distrib]
  have hsum_mean : ∑ i ∈ s, μ[X i] = (s.card : ℝ) * μ[X i₀] := by
    calc ∑ i ∈ s, μ[X i]
        = ∑ _i ∈ s, μ[X i₀] := Finset.sum_congr rfl fun i hi ↦ (hident i hi).integral_eq
      _ = (s.card : ℝ) * μ[X i₀] := by simp
  rw [hsum_mean, mul_sub, inv_mul_cancel_left₀ hne]

/-- For i.i.d. random variables $\{X_i\}_{i \in s}$ with $i_0 \in s$, the centered CGF of the
sample mean $\bar{X}_s$ satisfies $\psi_{\bar{X}_s}(\lambda) = |s| \cdot \psi_{X_{i_0}}(\lambda /
|s|)$ (`ml_ucb.tex`, Section 4, Theorem 4.3). -/
theorem centeredCGF_sampleMean {X : ι → Ω → ℝ} {s : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hindep : iIndepFun X μ)
    (hident : ∀ i ∈ s, IdentDistrib (X i) (X i₀) μ μ)
    (hint : Integrable (X i₀) μ)
    (h_exp : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * (X i₀ ω - μ[X i₀]))) μ) (t : ℝ) :
    centeredCGF (sampleMean X s) μ t = (s.card : ℝ) * centeredCGF (X i₀) μ (t / (s.card : ℝ)) := by
  let Y : s → Ω → ℝ := fun i ↦ (fun x ↦ x - μ[X i.1]) ∘ X i.1
  have hsub : (fun ω ↦ sampleMean X s ω - μ[sampleMean X s]) =
      fun ω ↦ (s.card : ℝ)⁻¹ * (∑ i : s, Y i) ω := by
    ext ω
    rw [sampleMean_sub_integral hi₀ hident hint ω, Finset.sum_apply, ← Finset.sum_coe_sort s]
    rfl
  have hindep_s : iIndepFun (fun i : s ↦ X i.1) μ := hindep.precomp Subtype.val_injective
  have hindepY : iIndepFun Y μ :=
    hindep_s.comp (fun i x ↦ x - μ[X i.1]) (fun i ↦ measurable_id.sub_const _)
  have hmeasY : ∀ i : s, AEMeasurable (Y i) μ := fun i ↦
    ((hident i.1 i.2).aemeasurable_fst).sub_const _
  have hidentY : ∀ i : s, IdentDistrib (Y i) (fun ω ↦ X i₀ ω - μ[X i₀]) μ μ := fun i ↦ by
    change IdentDistrib (fun ω ↦ X i.1 ω - μ[X i.1]) (fun ω ↦ X i₀ ω - μ[X i₀]) μ μ
    rw [(hident i.1 i.2).integral_eq]
    exact (hident i.1 i.2).comp (measurable_id.sub_const _)
  have h_expY : ∀ i ∈ (Finset.univ : Finset s),
      Integrable (fun ω ↦ exp ((t / (s.card : ℝ)) * Y i ω)) μ := fun i _ ↦
    (hidentY i).comp (measurable_const_mul (t / (s.card : ℝ))).exp |>.integrable_iff.mpr
      (h_exp (t / (s.card : ℝ)))
  rw [centeredCGF_def, hsub, cgf, mgf_const_mul, ← cgf, inv_mul_eq_div,
    hindepY.cgf_sum₀ hmeasY h_expY]
  have hcgf_eq : ∀ i ∈ (Finset.univ : Finset s),
      cgf (Y i) μ (t / (s.card : ℝ)) = centeredCGF (X i₀) μ (t / (s.card : ℝ)) := by
    intro i _
    rw [cgf, mgf_congr_of_identDistrib _ _ (hidentY i), ← cgf, centeredCGF_def]
  calc ∑ i : s, cgf (Y i) μ (t / (s.card : ℝ))
      = ∑ _i : s, centeredCGF (X i₀) μ (t / (s.card : ℝ)) := Finset.sum_congr rfl hcgf_eq
    _ = (s.card : ℝ) * centeredCGF (X i₀) μ (t / (s.card : ℝ)) := by simp

/-- **CGF and Fenchel–Legendre transform of the sample mean** (`ml_ucb.tex`, Section 4,
Theorem 4.3, Equation (6), first part):
For i.i.d. random variables $\{X_i\}_{i \in s}$ with $i_0 \in s$,
$\psi_{\bar{X}_s}^*(\epsilon) = |s| \cdot \psi_{X_{i_0}}^*(\epsilon)$. -/
theorem fenchelLegendre_sampleMean {X : ι → Ω → ℝ} {s : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hindep : iIndepFun X μ)
    (hident : ∀ i ∈ s, IdentDistrib (X i) (X i₀) μ μ)
    (hint : Integrable (X i₀) μ)
    (h_exp : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * (X i₀ ω - μ[X i₀]))) μ) (ε : ℝ) :
    fenchelLegendre (centeredCGF (sampleMean X s) μ) ε =
      (s.card : ℝ) * fenchelLegendre (centeredCGF (X i₀) μ) ε := by
  have hpos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
  have hfun : centeredCGF (sampleMean X s) μ =
      fun t ↦ (s.card : ℝ) * centeredCGF (X i₀) μ (t / (s.card : ℝ)) := by
    ext t
    exact centeredCGF_sampleMean hi₀ hindep hident hint h_exp t
  rw [hfun, fenchelLegendre_perspective hpos]

/-- **Inverse Fenchel–Legendre transform of the sample mean** (`ml_ucb.tex`, Section 4,
Theorem 4.3, Equation (6), second part):
For i.i.d. random variables $\{X_i\}_{i \in s}$ with $i_0 \in s$,
$(\psi_{\bar{X}_s}^*)^{-1}(\epsilon) = (\psi_{X_{i_0}}^*)^{-1}(\epsilon / |s|)$. -/
theorem rateInv_fenchelLegendre_sampleMean {X : ι → Ω → ℝ} {s : Finset ι} {i₀ : ι}
    (hi₀ : i₀ ∈ s) (hindep : iIndepFun X μ)
    (hident : ∀ i ∈ s, IdentDistrib (X i) (X i₀) μ μ)
    (hint : Integrable (X i₀) μ)
    (h_exp : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * (X i₀ ω - μ[X i₀]))) μ) (ε : ℝ) :
    rateInv (fenchelLegendre (centeredCGF (sampleMean X s) μ)) ε =
      rateInv (fenchelLegendre (centeredCGF (X i₀) μ)) (ε / (s.card : ℝ)) := by
  have hpos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
  have hfun : fenchelLegendre (centeredCGF (sampleMean X s) μ) =
      fun u ↦ (s.card : ℝ) * fenchelLegendre (centeredCGF (X i₀) μ) u := by
    ext u
    exact fenchelLegendre_sampleMean hi₀ hindep hident hint h_exp u
  rw [hfun, rateInv_const_mul hpos]

end SampleMean

/-! ### 2. Theorem 4.4 and Section 3 Eq. (1): Cramér–Chernoff and Hoeffding Concentration -/

section Concentration

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {ψ : ℝ → ℝ}

/-- Pointwise Cramér–Chernoff upper-tail bound for every tilt $u \in \mathbb{R}$ when $t \ge 0$
and $X$ has symmetric CGF upper bound $\psi$:
$\mathbb{P}(X - \mathbb{E}[X] \ge t) \le \exp(-(t u - \psi(u)))$. -/
lemma HasCGFUpperBound.measureReal_sub_ge_le_exp_sub [IsFiniteMeasure μ]
    (h : HasCGFUpperBound X ψ μ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    μ.real {ω | t ≤ X ω - μ[X]} ≤ exp (-(t * u - ψ u)) := by
  rcases le_total 0 u with hu | hu
  · calc μ.real {ω | t ≤ X ω - μ[X]}
        ≤ exp (-u * t + cgf (fun ω ↦ X ω - μ[X]) μ u) :=
          measure_ge_le_exp_cgf t hu (h.integrable_exp_mul u)
      _ ≤ exp (-u * t + ψ u) := by
          gcongr
          exact h.centeredCGF_le u
      _ = exp (-(t * u - ψ u)) := by ring_nf
  · calc μ.real {ω | t ≤ X ω - μ[X]}
        ≤ exp (-(-u) * t + cgf (fun ω ↦ X ω - μ[X]) μ (-u)) :=
          measure_ge_le_exp_cgf t (neg_nonneg.mpr hu) (h.integrable_exp_mul (-u))
      _ ≤ exp (-(-u) * t + ψ (-u)) := by
          gcongr
          exact h.centeredCGF_le (-u)
      _ = exp (-(t * (-u) - ψ u)) := by rw [h.symm u]; ring_nf
      _ ≤ exp (-(t * u - ψ u)) := by
          gcongr
          nlinarith

/-- **One-sided upper Cramér–Chernoff concentration inequality** (`ml_ucb.tex`, Section 4,
Theorem 4.4 and Section 6, Condition (2), line 415):
If $X$ has CGF upper bound $\psi$, then for all $t \ge 0$,
$\mathbb{P}(X - \mathbb{E}[X] \ge t) \le \exp(-\psi^*(t))$. -/
theorem HasCGFUpperBound.measureReal_sub_ge_le [IsFiniteMeasure μ]
    (h : HasCGFUpperBound X ψ μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ X ω - μ[X]} ≤ exp (-fenchelLegendre ψ t) := by
  by_cases hpos : 0 < μ.real {ω | t ≤ X ω - μ[X]}
  · have hle_log : ∀ u : ℝ, t * u - ψ u ≤ -log (μ.real {ω | t ≤ X ω - μ[X]}) := fun u ↦ by
      have hexp := h.measureReal_sub_ge_le_exp_sub ht u
      have hlog := Real.log_le_log hpos hexp
      rw [Real.log_exp] at hlog
      linarith
    have hsup : fenchelLegendre ψ t ≤ -log (μ.real {ω | t ≤ X ω - μ[X]}) := by
      rw [fenchelLegendre_def]
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩
      exact hle_log u
    rw [← Real.exp_log hpos]
    gcongr
    linarith
  · have hzero : μ.real {ω | t ≤ X ω - μ[X]} = 0 :=
      le_antisymm (not_lt.mp hpos) measureReal_nonneg
    rw [hzero]
    exact (exp_pos _).le

/-- **One-sided lower Cramér–Chernoff concentration inequality** (`ml_ucb.tex`, Section 4,
Theorem 4.4 and Section 6, Condition (1), line 410):
If $X$ has CGF upper bound $\psi$, then for all $t \ge 0$,
$\mathbb{P}(X - \mathbb{E}[X] \le -t) \le \exp(-\psi^*(t))$. -/
theorem HasCGFUpperBound.measureReal_sub_le_neg_le [IsFiniteMeasure μ]
    (h : HasCGFUpperBound X ψ μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | X ω - μ[X] ≤ -t} ≤ exp (-fenchelLegendre ψ t) := by
  have hset : {ω | X ω - μ[X] ≤ -t} = {ω | t ≤ (-X) ω - μ[-X]} := by
    ext ω
    simp only [mem_ofPred_eq, Pi.neg_apply, integral_neg]
    constructor <;> intro hω <;> linarith
  rw [hset]
  exact h.neg.measureReal_sub_ge_le ht

/-- Equivalent upper-tail form $\mathbb{P}(X \ge \mathbb{E}[X] + t) \le \exp(-\psi^*(t))$
(`ml_ucb.tex:415`). -/
theorem HasCGFUpperBound.measureReal_ge_add_le [IsFiniteMeasure μ]
    (h : HasCGFUpperBound X ψ μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | μ[X] + t ≤ X ω} ≤ exp (-fenchelLegendre ψ t) := by
  have hset : {ω | μ[X] + t ≤ X ω} = {ω | t ≤ X ω - μ[X]} := by
    ext ω; simp only [mem_ofPred_eq]; constructor <;> intro hω <;> linarith
  rw [hset]
  exact h.measureReal_sub_ge_le ht

/-- Equivalent lower-tail form $\mathbb{P}(X \le \mathbb{E}[X] - t) \le \exp(-\psi^*(t))$
(`ml_ucb.tex:410`). -/
theorem HasCGFUpperBound.measureReal_le_sub_le [IsFiniteMeasure μ]
    (h : HasCGFUpperBound X ψ μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | X ω ≤ μ[X] - t} ≤ exp (-fenchelLegendre ψ t) := by
  have hset : {ω | X ω ≤ μ[X] - t} = {ω | X ω - μ[X] ≤ -t} := by
    ext ω; simp only [mem_ofPred_eq]; constructor <;> intro hω <;> linarith
  rw [hset]
  exact h.measureReal_sub_le_neg_le ht

/-- **Two-sided Cramér–Chernoff concentration inequality** (`ml_ucb.tex`, Section 4, Theorem 4.4,
Equation `\label{eq:concentration}`):
If $X$ has CGF upper bound $\psi$, then for all $t \ge 0$,
$\mathbb{P}(|X - \mathbb{E}[X]| \ge t) \le 2 \exp(-\psi^*(t))$. -/
theorem HasCGFUpperBound.measureReal_abs_sub_ge_le [IsFiniteMeasure μ]
    (h : HasCGFUpperBound X ψ μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω - μ[X]|} ≤ 2 * exp (-fenchelLegendre ψ t) := by
  have hunion : {ω | t ≤ |X ω - μ[X]|} =
      {ω | t ≤ X ω - μ[X]} ∪ {ω | X ω - μ[X] ≤ -t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, le_abs]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (by linarith)
  rw [hunion]
  calc μ.real ({ω | t ≤ X ω - μ[X]} ∪ {ω | X ω - μ[X] ≤ -t})
      ≤ μ.real {ω | t ≤ X ω - μ[X]} + μ.real {ω | X ω - μ[X] ≤ -t} :=
        measureReal_union_le _ _
    _ ≤ exp (-fenchelLegendre ψ t) + exp (-fenchelLegendre ψ t) :=
        add_le_add (h.measureReal_sub_ge_le ht) (h.measureReal_sub_le_neg_le ht)
    _ = 2 * exp (-fenchelLegendre ψ t) := by ring

/-- **One-sided Hoeffding inequality for the sample mean of independent sub-Gaussian random
variables** (`ml_ucb.tex`, Section 3, Equation (1), one-sided form):
For independent random variables $\{X_i\}_{i \in s}$ with common mean $m$ such that each
$X_i - m$ is sub-Gaussian with parameter $\sigma^2$, for all $t \ge 0$,
$\mathbb{P}(\bar{X}_s - m \ge t) \le \exp(-|s| t^2 / (2 \sigma^2))$. -/
theorem hoeffding_sampleMean_ge_le {X : ι → Ω → ℝ} {s : Finset ι} {m : ℝ} {σ : ℝ≥0}
    (hs : s.Nonempty) (hindep : iIndepFun X μ)
    (hsubG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ X i ω - m) (σ ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ sampleMean X s ω - m} ≤
      exp (-((s.card : ℝ) * t ^ 2 / (2 * (σ : ℝ) ^ 2))) := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  let Y : ι → Ω → ℝ := fun i ↦ (fun x ↦ x - m) ∘ X i
  have hindepY : iIndepFun Y μ :=
    hindep.comp (fun _ x ↦ x - m) (fun _ ↦ measurable_id.sub_const m)
  have hset : {ω | t ≤ sampleMean X s ω - m} =
      {ω | (s.card : ℝ) * t ≤ ∑ i ∈ s, Y i ω} := by
    ext ω
    simp only [mem_ofPred_eq, sampleMean_def, Y, Function.comp_apply, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    rw [← le_div_iff₀' hpos, inv_mul_eq_div, div_sub' hpos.ne']
  rw [hset]
  have hbound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepY hsubG
    (mul_nonneg hpos.le ht)
  refine hbound.trans_eq ?_
  congr 1
  simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow]
  by_cases hσ : (σ : ℝ) = 0
  · simp [hσ]
  · field_simp

/-- **Two-sided Hoeffding inequality for the sample mean of independent sub-Gaussian random
variables** (`ml_ucb.tex`, Section 3, Equation (1), repaired with the factor $2$ from
Theorem 4.4):
For independent random variables $\{X_i\}_{i \in s}$ with common mean $m$ such that each
$X_i - m$ is sub-Gaussian with parameter $\sigma^2$, for all $t \ge 0$,
$\mathbb{P}(|\bar{X}_s - m| \ge t) \le 2 \exp(-|s| t^2 / (2 \sigma^2))$. -/
theorem hoeffding_sampleMean_abs_ge_le {X : ι → Ω → ℝ} {s : Finset ι} {m : ℝ} {σ : ℝ≥0}
    (hs : s.Nonempty) (hindep : iIndepFun X μ)
    (hsubG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ X i ω - m) (σ ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |sampleMean X s ω - m|} ≤
      2 * exp (-((s.card : ℝ) * t ^ 2 / (2 * (σ : ℝ) ^ 2))) := by
  have hindep_neg : iIndepFun (fun i ω ↦ -X i ω) μ :=
    hindep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hsubG_neg : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ -X i ω - -m) (σ ^ 2) μ := by
    intro i hi
    have hneg := (hsubG i hi).neg
    convert hneg using 1
    ext ω; simp [Pi.neg_apply]; ring
  have hlow : μ.real {ω | sampleMean X s ω - m ≤ -t} ≤
      exp (-((s.card : ℝ) * t ^ 2 / (2 * (σ : ℝ) ^ 2))) := by
    have hset : {ω | sampleMean X s ω - m ≤ -t} =
        {ω | t ≤ sampleMean (fun i ω ↦ -X i ω) s ω - -m} := by
      ext ω
      simp only [mem_ofPred_eq, sampleMean_def, Finset.sum_neg_distrib, mul_neg]
      constructor <;> intro hω <;> linarith
    rw [hset]
    exact hoeffding_sampleMean_ge_le hs hindep_neg hsubG_neg ht
  have hunion : {ω | t ≤ |sampleMean X s ω - m|} =
      {ω | t ≤ sampleMean X s ω - m} ∪ {ω | sampleMean X s ω - m ≤ -t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, le_abs]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (by linarith)
  rw [hunion]
  calc μ.real ({ω | t ≤ sampleMean X s ω - m} ∪ {ω | sampleMean X s ω - m ≤ -t})
      ≤ μ.real {ω | t ≤ sampleMean X s ω - m} + μ.real {ω | sampleMean X s ω - m ≤ -t} :=
        measureReal_union_le _ _
    _ ≤ exp (-((s.card : ℝ) * t ^ 2 / (2 * (σ : ℝ) ^ 2))) +
        exp (-((s.card : ℝ) * t ^ 2 / (2 * (σ : ℝ) ^ 2))) :=
        add_le_add (hoeffding_sampleMean_ge_le hs hindep hsubG ht) hlow
    _ = 2 * exp (-((s.card : ℝ) * t ^ 2 / (2 * (σ : ℝ) ^ 2))) := by ring

/-- **Sharpness / Errata counterexample for Section 3, Equation (1)** (`ml_ucb.tex:211–214`):
For a single ($n = 1$) centered symmetric Rademacher random variable $X_1 \in \{-\sigma, \sigma\}$
with $\sigma = 1$, $X_1$ has mean $0$ and is sub-Gaussian with parameter $\sigma^2 = 1$ by
Hoeffding's lemma, yet at $t = 1$, $\mathbb{P}(|X_1 - 0| \ge 1) = 1 > \exp(-1 / 2)$, confirming
that the factor of $2$ in the two-sided Hoeffding inequality cannot be omitted. -/
theorem exists_subgaussian_two_sided_hoeffding_gt_without_two :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      HasSubgaussianMGF (fun x : ℝ ↦ x - ν[id]) 1 ν ∧
      exp (-(1 * (1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) < ν.real {x : ℝ | (1 : ℝ) ≤ |x - ν[id]|} := by
  let ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, ENNReal.inv_two_add_inv_two]
  have hmean : ν[id] = 0 := by
    change ∫ x : ℝ, x ∂ν = 0
    have hint1 : Integrable (fun x : ℝ ↦ x) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hint2 : Integrable (fun x : ℝ ↦ x) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  have hae : ∀ᵐ x ∂ν, x ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    have hsub : {x : ℝ | x ∉ Icc (-1 : ℝ) 1} ⊆ ({-1, 1} : Set ℝ)ᶜ := by
      intro x hx
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨fun h ↦ hx (by simp [h]), fun h ↦ hx (by simp [h])⟩
    refine measure_mono_null hsub ?_
    simp [ν]
  have hsubG : HasSubgaussianMGF (fun x : ℝ ↦ x - ν[id]) 1 ν := by
    have h := hasSubgaussianMGF_of_mem_Icc (X := id) measurable_id.aemeasurable hae
    have hnorm : (‖(1 : ℝ) - -1‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      ext
      simp
      norm_num
    rwa [hnorm] at h
  refine ⟨ν, hprob, hsubG, ?_⟩
  rw [hmean]
  have huniv : ν.real {x : ℝ | (1 : ℝ) ≤ |x - 0|} = 1 := by
    have hcontain : ({-1, 1} : Set ℝ) ⊆ {x : ℝ | (1 : ℝ) ≤ |x - 0|} := by
      rintro x (rfl | rfl) <;> norm_num
    have hmeas_one : ν {x : ℝ | (1 : ℝ) ≤ |x - 0|} = 1 := by
      refine le_antisymm prob_le_one ?_
      calc (1 : ℝ≥0∞)
          = ν ({-1, 1} : Set ℝ) := by
            simp [ν, ENNReal.inv_two_add_inv_two]
        _ ≤ ν {x : ℝ | (1 : ℝ) ≤ |x - 0|} := measure_mono hcontain
    rw [Measure.real, hmeas_one, ENNReal.toReal_one]
  rw [huniv]
  have hneg : -(1 * (1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 0 := by norm_num
  exact exp_lt_one_iff.mpr hneg

end Concentration

/-! ### 3. Section 5: Learning Curve Power-Law Decay and Concentration Calibration -/

section LearningCurveCalibration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The power-law Mean Squared Error learning curve model $\mathrm{MSE}(n) = C \cdot n^{-s}$
(`ml_ucb.tex`, Section 5.1, line 317). -/
def powerLawMSE (C s : ℝ) (n : ℕ) : ℝ :=
  C * (n : ℝ) ^ (-s)

/-- Definitional unfolding of `powerLawMSE`. -/
lemma powerLawMSE_def (C s : ℝ) (n : ℕ) :
    powerLawMSE C s n = C * (n : ℝ) ^ (-s) := rfl

/-- Positivity of `powerLawMSE C s n` for $C > 0$ and $n \ge 1$. -/
lemma powerLawMSE_pos {C : ℝ} (hC : 0 < C) (s : ℝ) {n : ℕ} (hn : 0 < n) :
    0 < powerLawMSE C s n := by
  rw [powerLawMSE_def]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

/-- Log-linear regression identity for the power-law learning curve (`ml_ucb.tex`, Section 5.1,
line 319): for $C > 0$ and $n \ge 1$,
$\log(\mathrm{MSE}(n)) = \log C - s \cdot \log n$. -/
theorem log_powerLawMSE {C : ℝ} (hC : 0 < C) (s : ℝ) {n : ℕ} (hn : 0 < n) :
    log (powerLawMSE C s n) = log C - s * log (n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [powerLawMSE_def, log_mul hC.ne' (rpow_pos_of_pos hn' (-s)).ne', log_rpow hn']
  ring

/-- **Chebyshev tail bound from power-law MSE decay** (`ml_ucb.tex`, Section 5.2, lines 343–347):
If an estimator $\hat{E}_n$ of true parameter $m$ has Mean Squared Error
$\mathbb{E}[(\hat{E}_n - m)^2] \le C n^{-s}$, then for every $\epsilon > 0$,
$\mathbb{P}(|\hat{E}_n - m| \ge \epsilon) \le \frac{C n^{-s}}{\epsilon^2}$. -/
theorem measureReal_abs_sub_ge_le_of_mse_le {E : Ω → ℝ} {m C s : ℝ} {n : ℕ}
    (hint : Integrable (fun ω ↦ (E ω - m) ^ 2) μ)
    (hmse : (∫ ω, (E ω - m) ^ 2 ∂μ) ≤ powerLawMSE C s n)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |E ω - m|} ≤ powerLawMSE C s n / ε ^ 2 := by
  have hset : {ω | ε ≤ |E ω - m|} = {ω | ε ^ 2 ≤ (E ω - m) ^ 2} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [← sq_abs (E ω - m), sq_le_sq, abs_of_pos hε, abs_abs]
  rw [hset, le_div_iff₀' (sq_pos_of_pos hε)]
  have hmarkov : ε ^ 2 * μ.real {ω | ε ^ 2 ≤ (E ω - m) ^ 2} ≤ ∫ ω, (E ω - m) ^ 2 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint (ε ^ 2)
  exact hmarkov.trans hmse

/-- The **generalized $\psi$-decay condition with rate $s$** (`ml_ucb.tex`, Section 5.2, lines
349–353, and Section 6, lines 367–368 and 424–426):
a family of CGF upper bounds $\{\psi_u\}_{u \in \mathbb{N}}$ satisfies generalized $\psi$-decay
with rate $s$ if for every sample count $u \ge 1$ and $\epsilon \ge 0$,
$u^s \cdot \psi_1^*(\epsilon) \le \psi_u^*(\epsilon)$. -/
def HasGeneralizedPsiDecay (ψ : ℕ → ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ ⦃u : ℕ⦄, 1 ≤ u → ∀ ⦃ε : ℝ⦄, 0 ≤ ε →
    (u : ℝ) ^ s * fenchelLegendre (ψ 1) ε ≤ fenchelLegendre (ψ u) ε

/-- Unfolding characterization of `HasGeneralizedPsiDecay`. -/
@[simp, grind =]
lemma hasGeneralizedPsiDecay_iff {ψ : ℕ → ℝ → ℝ} {s : ℝ} :
    HasGeneralizedPsiDecay ψ s ↔
      ∀ ⦃u : ℕ⦄, 1 ≤ u → ∀ ⦃ε : ℝ⦄, 0 ≤ ε →
        (u : ℝ) ^ s * fenchelLegendre (ψ 1) ε ≤ fenchelLegendre (ψ u) ε := Iff.rfl

/-- For the classical sample mean where $\psi_u(\lambda) = u \cdot \psi_1(\lambda / u)$ (as in
Theorem 4.3), `HasGeneralizedPsiDecay` holds with rate $s = 1$. -/
theorem hasGeneralizedPsiDecay_sampleMean (ψ₁ : ℝ → ℝ) :
    HasGeneralizedPsiDecay (fun u t ↦ (u : ℝ) * ψ₁ (t / (u : ℝ))) 1 := by
  intro u hu ε _hε
  have hpos : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h1 : fenchelLegendre (fun t : ℝ ↦ ((1 : ℕ) : ℝ) * ψ₁ (t / ((1 : ℕ) : ℝ))) ε =
      fenchelLegendre ψ₁ ε := by
    simp
  rw [h1, rpow_one, fenchelLegendre_perspective hpos]

/-- For a power-law calibrated Gaussian CGF family $\psi_u(\lambda) = \frac{\lambda^2 \sigma^2}{2
u^s}$ with $\sigma > 0$, the Fenchel–Legendre conjugate is $\psi_u^*(\epsilon) = u^s
\frac{\epsilon^2}{2 \sigma^2}$ (`ml_ucb.tex`, Section 5.2, Equation (9), line 353), which satisfies
`HasGeneralizedPsiDecay` with rate $s$ with equality. -/
theorem fenchelLegendre_powerLawGaussianCGF {σ : ℝ} (hσ : 0 < σ) (s : ℝ) {u : ℕ} (hu : 1 ≤ u)
    (ε : ℝ) :
    fenchelLegendre (gaussianCGF (σ / (u : ℝ) ^ (s / 2))) ε =
      (u : ℝ) ^ s * gaussianDual σ ε := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hσu : 0 < σ / (u : ℝ) ^ (s / 2) := div_pos hσ (rpow_pos_of_pos hu_pos _)
  rw [fenchelLegendre_gaussianCGF hσu, gaussianDual_def, gaussianDual_def, div_pow,
    ← rpow_natCast ((u : ℝ) ^ (s / 2)) 2, ← rpow_mul hu_pos.le]
  have hexp : s / 2 * ((2 : ℕ) : ℝ) = s := by norm_num
  rw [hexp]
  have hupow : (u : ℝ) ^ s ≠ 0 := (rpow_pos_of_pos hu_pos s).ne'
  field_simp

/-- The power-law calibrated Gaussian CGF family $\psi_u = \mathrm{gaussianCGF}(\sigma / u^{s/2})$
satisfies `HasGeneralizedPsiDecay` with rate $s$ for any $\sigma > 0$
(`ml_ucb.tex`, Section 5.2). -/
theorem hasGeneralizedPsiDecay_powerLawGaussianCGF {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    HasGeneralizedPsiDecay (fun u ↦ gaussianCGF (σ / (u : ℝ) ^ (s / 2))) s := by
  intro u hu ε _hε
  rw [fenchelLegendre_powerLawGaussianCGF hσ s hu ε,
    fenchelLegendre_powerLawGaussianCGF hσ s le_rfl ε, Nat.cast_one, one_rpow, one_mul]

/-- The Gaussian-calibrated rate-$s$ ML-UCB score
$\mathrm{UCB}_{j, t} = \hat{E}_{j, t-1} + \sqrt{6 (\log t)^{1/s}} \cdot
\hat{\sigma}_{\hat{E}_{j, t-1}}$ (`ml_ucb.tex`, Section 3, Equation (5), line 244). -/
def mlUCBGaussianScore (est stdErr s : ℝ) (t : ℕ) : ℝ :=
  est + √(6 * (log (t : ℝ)) ^ (1 / s)) * stdErr

/-- Definitional unfolding of `mlUCBGaussianScore`. -/
lemma mlUCBGaussianScore_def (est stdErr s : ℝ) (t : ℕ) :
    mlUCBGaussianScore est stdErr s t = est + √(6 * (log (t : ℝ)) ^ (1 / s)) * stdErr := rfl

/-- When $s = 1$, `mlUCBGaussianScore` reduces to the classical standard-error UCB formula
$\hat{\mu}_{j, t-1} + \sqrt{6 \log t} \cdot \hat{\sigma}_{\hat{\mu}_{j, t-1}}$
(`ml_ucb.tex`, Section 3, Equation (4), line 237). -/
@[simp, grind =]
theorem mlUCBGaussianScore_one (est stdErr : ℝ) (t : ℕ) :
    mlUCBGaussianScore est stdErr 1 t = est + √(6 * log (t : ℝ)) * stdErr := by
  simp [mlUCBGaussianScore_def]

/-- The practical ML-UCB exploration bonus
$\mathrm{bonus}_{i, t} = \alpha \sqrt{\frac{(\log(t + 1))^{1/s}}{n_i + 1}}$
(`ml_ucb.tex`, Section 5.2 line 356, Section 7.1 line 468, and Section 7.3 line 612). -/
def mlUCBPracticalBonus (α s : ℝ) (n_i t : ℕ) : ℝ :=
  α * √(((log ((t : ℝ) + 1)) ^ (1 / s)) / ((n_i : ℝ) + 1))

/-- Definitional unfolding of `mlUCBPracticalBonus`. -/
lemma mlUCBPracticalBonus_def (α s : ℝ) (n_i t : ℕ) :
    mlUCBPracticalBonus α s n_i t =
      α * √(((log ((t : ℝ) + 1)) ^ (1 / s)) / ((n_i : ℝ) + 1)) := rfl

/-- Sensitivity of `mlUCBPracticalBonus` with respect to the convergence rate $s$
(`ml_ucb.tex`, Section 5.2 lines 357–359 and Section 7.3 lines 614–628):
for $\alpha > 0$ and $\log(t + 1) > 1$ (i.e. $t \ge 2$), a larger convergence rate $s_2 > s_1 > 0$
strictly decreases the exploration bonus. -/
theorem mlUCBPracticalBonus_strictAnti_in_rate {α s₁ s₂ : ℝ} {n_i t : ℕ}
    (hα : 0 < α) (hs₁ : 0 < s₁) (hs : s₁ < s₂) (hlog : 1 < log ((t : ℝ) + 1)) :
    mlUCBPracticalBonus α s₂ n_i t < mlUCBPracticalBonus α s₁ n_i t := by
  rw [mlUCBPracticalBonus_def, mlUCBPracticalBonus_def]
  refine mul_lt_mul_of_pos_left ?_ hα
  have hden : (0 : ℝ) < (n_i : ℝ) + 1 := by positivity
  have hrpow : (log ((t : ℝ) + 1)) ^ (1 / s₂) < (log ((t : ℝ) + 1)) ^ (1 / s₁) :=
    Real.rpow_lt_rpow_of_exponent_lt hlog (one_div_lt_one_div_of_lt hs₁ hs)
  have hdiv : ((log ((t : ℝ) + 1)) ^ (1 / s₂)) / ((n_i : ℝ) + 1) <
      ((log ((t : ℝ) + 1)) ^ (1 / s₁)) / ((n_i : ℝ) + 1) :=
    div_lt_div_of_pos_right hrpow hden
  exact Real.sqrt_lt_sqrt (by positivity) hdiv

end LearningCurveCalibration

end Papers.arxiv_2601_01061
