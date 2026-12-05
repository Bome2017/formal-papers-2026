module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Weichen Jia, Engao Zhang,
   Guohong Li, Yonghan Dong, Yao Wang, Yaoyuan Wang, Yunke Peng, Kun Yuan, "GNMR: Runtime
   Stability Control for Low-Precision Large Language Model Training", arXiv:2606.00539 (v1),
   https://arxiv.org/abs/2606.00539v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Papers.arxiv_2606_00539.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import TauCeti.Probability.Moments.SubExponential

/-!
# Sub-Exponential Concentration of GNMR under Fixed Thresholds

This module formalizes the concentration analysis of the long-horizon Gradient Norm-to-Mean Ratio
(GNMR) under centered sub-exponential ($\psi_1$-Orlicz) tails from Kong et al., *GNMR: Runtime
Stability Control for Low-Precision Large Language Model Training* (`arXiv:2606.00539v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_00539.historicalMean_div_const`,
  `Papers.arxiv_2606_00539.gnmr_eq_normalized_ratio`,
  `Papers.arxiv_2606_00539.historicalMean_sub_one_eq_sum_div`: normalized-variable identities
  rewriting `gnmr` as a ratio of unit-mean normalized variables and centering the historical
  running mean.
- `Papers.arxiv_2606_00539.single_subexponential_upper_tail`: universal one-sided upper-tail
  inequality for a centered $\psi_1$-Orlicz random variable without a leading factor of $2$.
- `Papers.arxiv_2606_00539.bernstein_two_sided_historicalMean`,
  `Papers.arxiv_2606_00539.lemma_mean_conc_operator`: two-sided Bernstein bound and lower-tail
  concentration inequality for the normalized historical mean over $t - 1$ independent steps.
- `Papers.arxiv_2606_00539.lemma_ratio_event_decomposition`: deterministic inclusion of the
  spike event $\{\mathrm{GNMR}_{b,t} \ge 1 + \varepsilon\}$ into the union of a numerator upper
  tail and a historical-mean lower tail.
- `Papers.arxiv_2606_00539.theorem_gnmr_fixed`,
  `Papers.arxiv_2606_00539.theorem_gnmr_fixed_norm`: two-term sub-exponential upper-tail bound
  for $\Pr(\mathrm{GNMR}_{b,t} \ge 1 + \varepsilon)$ for scalar processes and normed gradient
  vectors $n_{b,t} = \|g_{b,t}\|$.
- `Papers.arxiv_2606_00539.exists_nontrivial_gnmr_concentration_witness`: multi-step Euclidean
  product-Rademacher witness inhabiting all hypotheses of `theorem_gnmr_fixed_norm` on which
  `gnmr` attains both $3$ and $1 / 3$ with positive probability.

## Source correspondence

- `main.tex` (`arXiv:2606.00539v1`), Section 4 and Appendix C.4
  (`sec:the_part3`):
  - Equations `eq:gnmr-x-mu-definitions`, `eq:gnmr-normalized-variable`,
    `eq:gnmr-historical-mean`, `eq:gnmr-ratio-representation`,
    `eq:historical-mean-centered-sum`: `historicalMean_div_const`, `gnmr_eq_normalized_ratio`,
    `historicalMean_sub_one_eq_sum_div`.
  - Assumption 5 (`ass:psi1-operator`, `eq:psi1-bound`, `eq:subexp-tail-bound`):
    `single_subexponential_upper_tail`.
  - Lemma 5 (`lem:mean-conc-operator`, `eq:historical-mean-concentration`,
    `eq:bernstein-two-sided-mean`): `bernstein_two_sided_historicalMean`,
    `lemma_mean_conc_operator`.
  - Lemma 6 (`lem:ratio_event_decomposition`, `eq:gnmr-ratio-event`,
    `eq:ratio-contrapositive-assumption`, `eq:ratio-contrapositive-bound`,
    `eq:ratio-choice-identity`): `lemma_ratio_event_decomposition`.
  - Theorem 2 (`thm:GNMR-fixed`, `eq:gnmr-union-bound`, `eq:gnmr-numerator-tail-s1`,
    `eq:gnmr-numerator-tail-epsilon`, `eq:gnmr-denominator-tail-s2`,
    `eq:gnmr-denominator-tail-epsilon-alpha`, `eq:gnmr_fixed_main`): `theorem_gnmr_fixed`,
    `theorem_gnmr_fixed_norm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_00539

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal

section RatioRepresentations

/-- Dividing a sequence pointwise by a constant scales `historicalMean` by the same constant. -/
theorem historicalMean_div_const (X : ℕ → ℝ) (μb : ℝ) (k : ℕ) :
    historicalMean (fun τ ↦ X τ / μb) k = historicalMean X k / μb := by
  rw [historicalMean_def, historicalMean_def, ← Finset.sum_div, div_right_comm]

/-- Scale-invariant ratio representation of `gnmr`: for $t \ge 2$ and $\mu_b > 0$, normalizing
each observation by $\mu_b$ leaves `gnmr` unchanged and expresses it as the ratio of the current
normalized value to the normalized historical mean over steps $1, \dots, t - 1$. -/
theorem gnmr_eq_normalized_ratio {Ω : Type*} (X : ℕ → Ω → ℝ) {t : ℕ} (ht : 2 ≤ t)
    {μb : ℝ} (hμb : 0 < μb) (ω : Ω) :
    gnmr (fun τ ↦ X τ ω) t =
      (X t ω / μb) / historicalMean (fun τ ↦ X τ ω / μb) (t - 1) := by
  rw [gnmr_of_two_le _ ht, historicalMean_div_const, div_div_div_cancel_right₀ hμb.ne']

/-- Centered decomposition of `historicalMean`: for $k \ge 1$, `historicalMean Y k - 1` equals
the average of the centered increments `Y τ - 1` over $\tau \in \{1, \dots, k\}$. -/
theorem historicalMean_sub_one_eq_sum_div (Y : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    historicalMean Y k - 1 = (∑ τ ∈ Finset.Icc 1 k, (Y τ - 1)) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcard : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by
    rw [Nat.card_Icc]
    have hk1 : k + 1 - 1 = k := by omega
    rw [hk1]
  rw [historicalMean_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
    sub_div, div_self hk_pos.ne']

private lemma sum_fin_succ_eq_sum_Icc (f : ℕ → ℝ) (k : ℕ) :
    (∑ i : Fin k, f (i.1 + 1)) = ∑ τ ∈ Finset.Icc 1 k, f τ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, add_comm]

end RatioRepresentations

section SubexponentialConcentration

private lemma hasSubexponentialMGF_three_mul_of_memOrliczPsi_one {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hZm : AEStronglyMeasurable Z μ) (hZpsi : MemOrliczPsi 1 Z μ)
    (hZnorm : psiOrliczNorm 1 Z μ ≤ κ) (hZmean : ∫ ω, Z ω ∂μ = 0) :
    TauCeti.Probability.HasSubexponentialMGF Z (3 * κ) μ := by
  have hfin : eOrliczPsiNorm 1 Z μ ≠ ⊤ := memOrliczPsi_iff.mp hZpsi
  have hlux : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) Z μ ≤ ENNReal.ofReal κ := by
    calc
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) Z μ
          = MeasureTheory.eLuxemburgNorm MeasureTheory.expYoung Z μ := by rw [expPowerYoung_one]
      _ = eOrliczPsiNorm 1 Z μ := (eOrliczPsiNorm_one_eq_eLuxemburgNorm Z μ).symm
      _ = ENNReal.ofReal (psiOrliczNorm 1 Z μ) := by
            rw [psiOrliczNorm_def, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal κ := ENNReal.ofReal_le_ofReal hZnorm
  exact hasSubexponentialMGF_of_eLuxemburgNorm_expPowerYoung_one hκ hZm hZmean hlux

private lemma subexp_bernstein_exponent_le {m κ u : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hu : 0 < u) :
    -u ^ 2 / (4 * (m * (3 * κ) ^ 2 + (3 * κ) * u)) ≤
      -(1 / 48) * min (u ^ 2 / (m * κ ^ 2)) (u / κ) := by
  have hden : 0 < 4 * (m * (3 * κ) ^ 2 + (3 * κ) * u) := by positivity
  rw [show -u ^ 2 / (4 * (m * (3 * κ) ^ 2 + (3 * κ) * u)) =
    -(u ^ 2 / (4 * (m * (3 * κ) ^ 2 + (3 * κ) * u))) by ring,
    show -(1 / 48 : ℝ) * min (u ^ 2 / (m * κ ^ 2)) (u / κ) =
      -((1 / 48) * min (u ^ 2 / (m * κ ^ 2)) (u / κ)) by ring,
    neg_le_neg_iff]
  rcases le_total (m * κ ^ 2) (κ * u) with h | h
  · calc
      (1 / 48 : ℝ) * min (u ^ 2 / (m * κ ^ 2)) (u / κ)
          ≤ (1 / 48) * (u / κ) := by
            gcongr
            exact min_le_right _ _
      _ = u ^ 2 / (48 * κ * u) := by field_simp [hκ.ne', hu.ne']
      _ ≤ u ^ 2 / (4 * (m * (3 * κ) ^ 2 + (3 * κ) * u)) :=
            div_le_div_of_nonneg_left (sq_nonneg u) hden (by nlinarith)
  · calc
      (1 / 48 : ℝ) * min (u ^ 2 / (m * κ ^ 2)) (u / κ)
          ≤ (1 / 48) * (u ^ 2 / (m * κ ^ 2)) := by
            gcongr
            exact min_le_left _ _
      _ = u ^ 2 / (48 * (m * κ ^ 2)) := by ring
      _ ≤ u ^ 2 / (4 * (m * (3 * κ) ^ 2 + (3 * κ) * u)) :=
            div_le_div_of_nonneg_left (sq_nonneg u) hden (by nlinarith)

private lemma half_arg_min_ge_quarter_min {r κ : ℝ} (hr : 0 ≤ r) (hκ : 0 < κ) :
    (1 / 4) * min (r ^ 2 / κ ^ 2) (r / κ) ≤
      min ((r / 2) ^ 2 / κ ^ 2) ((r / 2) / κ) := by
  rw [le_min_iff]
  refine ⟨?_, ?_⟩
  · calc
      (1 / 4 : ℝ) * min (r ^ 2 / κ ^ 2) (r / κ)
          ≤ (1 / 4) * (r ^ 2 / κ ^ 2) := by
            gcongr
            exact min_le_left _ _
      _ = (r / 2) ^ 2 / κ ^ 2 := by ring
  · have hrκ : 0 ≤ r / κ := div_nonneg hr hκ.le
    calc
      (1 / 4 : ℝ) * min (r ^ 2 / κ ^ 2) (r / κ)
          ≤ (1 / 4) * (r / κ) := by
            gcongr
            exact min_le_right _ _
      _ ≤ (1 / 2) * (r / κ) := by linarith
      _ = (r / 2) / κ := by ring

/-- One-sided sub-exponential upper-tail inequality for a centered $\psi_1$-Orlicz random
variable: there exists a universal constant $c > 0$ such that whenever $Y - 1$ is mean-zero with
$\|Y - 1\|_{\psi_1} \le \kappa$ ($\kappa > 0$), for every $x > 0$,
$\mu(\{Y - 1 \ge x\}) \le \exp(-c \min(x^2 / \kappa^2, x / \kappa))$. -/
theorem single_subexponential_upper_tail :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {Y : Ω → ℝ} {κ x : ℝ},
        0 < κ → 0 < x →
        AEStronglyMeasurable (fun ω ↦ Y ω - 1) μ →
        MemOrliczPsi 1 (fun ω ↦ Y ω - 1) μ →
        psiOrliczNorm 1 (fun ω ↦ Y ω - 1) μ ≤ κ →
        (∫ ω, (Y ω - 1) ∂μ = 0) →
        μ.real {ω | x ≤ Y ω - 1} ≤ Real.exp (-c * min (x ^ 2 / κ ^ 2) (x / κ)) := by
  refine ⟨1 / 48, by norm_num,
    fun {Ω} _ {μ} _ {Y} {κ x} hκ hx hZm hZpsi hZnorm hZmean ↦ ?_⟩
  have hsub : TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ Y ω - 1) (3 * κ) μ :=
    hasSubexponentialMGF_three_mul_of_memOrliczPsi_one hκ hZm hZpsi hZnorm hZmean
  have hindep : iIndepFun (fun (_ : Fin 1) ω ↦ Y ω - 1) μ := iIndepFun.of_subsingleton
  have htail := iIndepFun.measureReal_sum_ge_le_of_hasSubexponentialMGF
    (s := (Finset.univ : Finset (Fin 1))) hindep (by positivity : 0 < 3 * κ)
    (fun _ _ ↦ hsub) (fun _ _ ↦ hZmean) hx
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one] at htail
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have hexp := subexp_bernstein_exponent_le zero_lt_one hκ hx
  simpa [one_mul] using hexp

/-- Two-sided Bernstein concentration inequality for the normalized historical mean over $t - 1$
independent centered $\psi_1$-Orlicz variables ($t \ge 2$, $\kappa > 0$, $\nu > 0$):
$\mu(\{|S_{t-1} - 1| \ge \nu\}) \le 2 \exp(-c (t - 1) \min(\nu^2 / \kappa^2, \nu / \kappa))$. -/
theorem bernstein_two_sided_historicalMean :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {t : ℕ}, 2 ≤ t →
        ∀ {Y : ℕ → Ω → ℝ} {κ ν : ℝ},
          0 < κ → 0 < ν →
          iIndepFun (fun (i : Fin (t - 1)) ω ↦ Y (i.1 + 1) ω - 1) μ →
          (∀ τ ∈ Finset.Icc 1 (t - 1), AEStronglyMeasurable (fun ω ↦ Y τ ω - 1) μ) →
          (∀ τ ∈ Finset.Icc 1 (t - 1), MemOrliczPsi 1 (fun ω ↦ Y τ ω - 1) μ) →
          (∀ τ ∈ Finset.Icc 1 (t - 1), psiOrliczNorm 1 (fun ω ↦ Y τ ω - 1) μ ≤ κ) →
          (∀ τ ∈ Finset.Icc 1 (t - 1), ∫ ω, (Y τ ω - 1) ∂μ = 0) →
          μ.real {ω | ν ≤ |historicalMean (fun τ ↦ Y τ ω) (t - 1) - 1|} ≤
            2 * Real.exp (-c * ((t - 1 : ℕ) : ℝ) * min (ν ^ 2 / κ ^ 2) (ν / κ)) := by
  refine ⟨1 / 48, by norm_num,
    fun {Ω} _ {μ} _ {t} ht {Y} {κ ν} hκ hν hindep hZm hZpsi hZnorm hZmean ↦ ?_⟩
  have hm_nat : 1 ≤ t - 1 := by omega
  set m : ℝ := ((t - 1 : ℕ) : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr hm_nat
  have hmem_Icc : ∀ i : Fin (t - 1), i.1 + 1 ∈ Finset.Icc 1 (t - 1) := fun i ↦
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin (t - 1))),
      TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ Y (i.1 + 1) ω - 1) (3 * κ) μ :=
    fun i _ ↦ hasSubexponentialMGF_three_mul_of_memOrliczPsi_one hκ
      (hZm _ (hmem_Icc i)) (hZpsi _ (hmem_Icc i))
      (hZnorm _ (hmem_Icc i)) (hZmean _ (hmem_Icc i))
  have hset : {ω | ν ≤ |historicalMean (fun τ ↦ Y τ ω) (t - 1) - 1|} =
      {ω | m * ν ≤ |∑ i ∈ (Finset.univ : Finset (Fin (t - 1))), (Y (i.1 + 1) ω - 1)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [historicalMean_sub_one_eq_sum_div (fun τ ↦ Y τ ω) hm_nat,
      ← sum_fin_succ_eq_sum_Icc (fun τ ↦ Y τ ω - 1) (t - 1), abs_div, abs_of_pos hm,
      le_div_iff₀ hm, mul_comm]
  rw [hset]
  have hbern := iIndepFun.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF
    (s := (Finset.univ : Finset (Fin (t - 1)))) hindep (by positivity : 0 < 3 * κ) hsub
    (fun i _ ↦ hZmean _ (hmem_Icc i)) (mul_pos hm hν)
  rw [Finset.card_univ, Fintype.card_fin] at hbern
  refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hexp := subexp_bernstein_exponent_le hm hκ (mul_pos hm hν)
  have hmin_eq : min ((m * ν) ^ 2 / (m * κ ^ 2)) ((m * ν) / κ) =
      m * min (ν ^ 2 / κ ^ 2) (ν / κ) := by
    rw [mul_min_of_nonneg _ _ hm.le]
    congr 1
    · field_simp [hm.ne', hκ.ne']
    · ring
  rw [hmin_eq] at hexp
  linarith

/-- Lower-tail concentration of the normalized historical mean: there exists a universal constant
$c > 0$ such that for $t \ge 2$, $\kappa > 0$, $\nu \in (0, 1)$, and independent centered
$\psi_1$-Orlicz increments $Y_\tau - 1$ ($\tau = 1, \dots, t - 1$) bounded in $\psi_1$-norm by
$\kappa$, the lower-tail probability $\mu(\{S_{t-1} \le 1 - \nu\})$ is at most
$2 \exp(-c (t - 1) \min(\nu^2 / \kappa^2, \nu / \kappa))$. -/
theorem lemma_mean_conc_operator :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {t : ℕ}, 2 ≤ t →
        ∀ {Y : ℕ → Ω → ℝ} {κ ν : ℝ},
          0 < κ → ν ∈ Set.Ioo (0 : ℝ) 1 →
          iIndepFun (fun (i : Fin (t - 1)) ω ↦ Y (i.1 + 1) ω - 1) μ →
          (∀ τ ∈ Finset.Icc 1 (t - 1), AEStronglyMeasurable (fun ω ↦ Y τ ω - 1) μ) →
          (∀ τ ∈ Finset.Icc 1 (t - 1), MemOrliczPsi 1 (fun ω ↦ Y τ ω - 1) μ) →
          (∀ τ ∈ Finset.Icc 1 (t - 1), psiOrliczNorm 1 (fun ω ↦ Y τ ω - 1) μ ≤ κ) →
          (∀ τ ∈ Finset.Icc 1 (t - 1), ∫ ω, (Y τ ω - 1) ∂μ = 0) →
          μ.real {ω | historicalMean (fun τ ↦ Y τ ω) (t - 1) ≤ 1 - ν} ≤
            2 * Real.exp (-c * ((t - 1 : ℕ) : ℝ) * min (ν ^ 2 / κ ^ 2) (ν / κ)) := by
  obtain ⟨c, hc, hbern⟩ := bernstein_two_sided_historicalMean
  refine ⟨c, hc, fun {Ω} _ {μ} _ {t} ht {Y} {κ ν} hκ hν hindep hZm hZpsi hZnorm hZmean ↦ ?_⟩
  have hsub : {ω | historicalMean (fun τ ↦ Y τ ω) (t - 1) ≤ 1 - ν} ⊆
      {ω | ν ≤ |historicalMean (fun τ ↦ Y τ ω) (t - 1) - 1|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (by linarith : ν ≤ -(historicalMean (fun τ ↦ Y τ ω) (t - 1) - 1)).trans ( neg_le_abs _)
  exact (measureReal_mono hsub).trans (hbern ht hκ hν.1 hindep hZm hZpsi hZnorm hZmean)

/-- Ratio event decomposition for fixed GNMR thresholds: for $t \ge 2$, $\mu_b > 0$, and
$\varepsilon > 0$, setting $\alpha = 1 + \varepsilon$, $s_1 = \varepsilon / 2$, and
$s_2 = \varepsilon / (2 \alpha)$, the event $\{\mathrm{GNMR}_{b,t} \ge \alpha\}$ is contained in
$\{X_t / \mu_b \ge 1 + s_1\} \cup \{S_{t-1} \le 1 - s_2\}$. -/
theorem lemma_ratio_event_decomposition {Ω : Type*} (X : ℕ → Ω → ℝ) {t : ℕ} (ht : 2 ≤ t)
    {μb ε : ℝ} (hμb : 0 < μb) (hε : 0 < ε) :
    let α := 1 + ε
    let s₁ := ε / 2
    let s₂ := ε / (2 * α)
    {ω | α ≤ gnmr (fun τ ↦ X τ ω) t} ⊆
      {ω | 1 + s₁ ≤ X t ω / μb} ∪
        {ω | historicalMean (fun τ ↦ X τ ω / μb) (t - 1) ≤ 1 - s₂} := by
  intro α s₁ s₂ ω hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω hnot
  rcases hnot with ⟨hY, hS⟩
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hs₂_lt_one : s₂ < 1 := by
    dsimp [s₂, α]
    rw [div_lt_one (by positivity)]
    linarith
  have hS_pos : 0 < historicalMean (fun τ ↦ X τ ω / μb) (t - 1) := by linarith
  have hid : α * (1 - s₂) = 1 + s₁ := by
    dsimp [α, s₁, s₂]
    field_simp [hα_pos.ne']
    ring
  have hmul : X t ω / μb < α * historicalMean (fun τ ↦ X τ ω / μb) (t - 1) :=
    hY.trans (hid ▸ mul_lt_mul_of_pos_left hS hα_pos)
  have hratio : (X t ω / μb) / historicalMean (fun τ ↦ X τ ω / μb) (t - 1) < α :=
    (div_lt_iff₀ hS_pos).mpr hmul
  rw [gnmr_eq_normalized_ratio X ht hμb ω] at hω
  exact not_lt_of_ge hω hratio

private lemma integral_div_sub_one_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {μb : ℝ} (hμb : 0 < μb)
    (hmean : ∫ ω, f ω ∂μ = μb) (hZm : AEStronglyMeasurable (fun ω ↦ f ω / μb - 1) μ)
    (hZpsi : MemOrliczPsi 1 (fun ω ↦ f ω / μb - 1) μ) :
    ∫ ω, (f ω / μb - 1) ∂μ = 0 := by
  have hZ_int : Integrable (fun ω ↦ f ω / μb - 1) μ := hZpsi.integrable zero_lt_one hZm
  have hY_int : Integrable (fun ω ↦ f ω / μb) μ := by
    have heq : (fun ω ↦ f ω / μb) = fun ω ↦ (f ω / μb - 1) + 1 := by ext ω; ring
    rw [heq]
    exact hZ_int.add (integrable_const 1)
  rw [integral_sub hY_int (integrable_const 1), integral_div, hmean, div_self hμb.ne',
    integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self]

/-- Sub-exponential concentration bound for `gnmr` under a fixed threshold $1 + \varepsilon$:
there exists a universal constant $c > 0$ such that for any $t \ge 2$, $\mu_b > 0$, $\kappa > 0$,
$\varepsilon > 0$, and process $X$ with $\mathbb{E}[X_\tau] = \mu_b$ for $\tau \in \{1, \dots, t\}$,
independent centered normalized historical increments $X_\tau / \mu_b - 1$ over
$\tau \in \{1, \dots, t - 1\}$, and $\psi_1$-Orlicz norms bounded by $\kappa$,
$\mu(\{\mathrm{GNMR}_t \ge 1 + \varepsilon\})$ is bounded by the sum of the single-step upper-tail
term and the $(t - 1)$-step historical-mean concentration term. -/
theorem theorem_gnmr_fixed :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {t : ℕ}, 2 ≤ t →
        ∀ {X : ℕ → Ω → ℝ} {μb κ ε : ℝ},
          0 < μb → 0 < κ → 0 < ε →
          (∀ τ ∈ Finset.Icc 1 t, ∫ ω, X τ ω ∂μ = μb) →
          iIndepFun (fun (i : Fin (t - 1)) ω ↦ X (i.1 + 1) ω / μb - 1) μ →
          (∀ τ ∈ Finset.Icc 1 t, AEStronglyMeasurable (fun ω ↦ X τ ω / μb - 1) μ) →
          (∀ τ ∈ Finset.Icc 1 t, MemOrliczPsi 1 (fun ω ↦ X τ ω / μb - 1) μ) →
          (∀ τ ∈ Finset.Icc 1 t, psiOrliczNorm 1 (fun ω ↦ X τ ω / μb - 1) μ ≤ κ) →
          μ.real {ω | 1 + ε ≤ gnmr (fun τ ↦ X τ ω) t} ≤
            Real.exp (-c * min (ε ^ 2 / κ ^ 2) (ε / κ)) +
              2 * Real.exp (-c * ((t - 1 : ℕ) : ℝ) *
                min ((ε / (1 + ε)) ^ 2 / κ ^ 2) ((ε / (1 + ε)) / κ)) := by
  obtain ⟨c₁, hc₁, htail₁⟩ := single_subexponential_upper_tail
  obtain ⟨c₂, hc₂, htail₂⟩ := lemma_mean_conc_operator
  refine ⟨min c₁ c₂ / 4, by positivity,
    fun {Ω} _ {μ} _ {t} ht {X} {μb κ ε} hμb hκ hε hmean hindep hZm hZpsi hZnorm ↦ ?_⟩
  set c : ℝ := min c₁ c₂ / 4
  set α : ℝ := 1 + ε
  set s₁ : ℝ := ε / 2
  set s₂ : ℝ := ε / (2 * α)
  have hdecomp := lemma_ratio_event_decomposition X ht hμb hε
  have hunion : μ.real {ω | α ≤ gnmr (fun τ ↦ X τ ω) t} ≤
      μ.real {ω | 1 + s₁ ≤ X t ω / μb} +
        μ.real {ω | historicalMean (fun τ ↦ X τ ω / μb) (t - 1) ≤ 1 - s₂} :=
    (measureReal_mono hdecomp).trans (measureReal_union_le _ _)
  have ht_mem : t ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsub_Icc : ∀ {τ : ℕ}, τ ∈ Finset.Icc 1 (t - 1) → τ ∈ Finset.Icc 1 t :=
    fun hτ ↦ Finset.Icc_subset_Icc_right (by omega) hτ
  have hZmean_all : ∀ τ ∈ Finset.Icc 1 t, ∫ ω, (X τ ω / μb - 1) ∂μ = 0 := fun τ hτ ↦
    integral_div_sub_one_eq_zero hμb (hmean τ hτ) (hZm τ hτ) (hZpsi τ hτ)
  have hnum_set : {ω | 1 + s₁ ≤ X t ω / μb} = {ω | s₁ ≤ X t ω / μb - 1} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hnum : μ.real {ω | 1 + s₁ ≤ X t ω / μb} ≤
      Real.exp (-c * min (ε ^ 2 / κ ^ 2) (ε / κ)) := by
    rw [hnum_set]
    refine (htail₁ hκ (by dsimp [s₁]; positivity) (hZm t ht_mem) (hZpsi t ht_mem)
      (hZnorm t ht_mem) (hZmean_all t ht_mem)).trans (Real.exp_le_exp.mpr ?_)
    have hc_le : 4 * c ≤ c₁ := by dsimp [c]; linarith [min_le_left c₁ c₂]
    have hq := half_arg_min_ge_quarter_min hε.le hκ
    have hprod : c * min (ε ^ 2 / κ ^ 2) (ε / κ) ≤
        c₁ * min (s₁ ^ 2 / κ ^ 2) (s₁ / κ) := by
      rw [show c * min (ε ^ 2 / κ ^ 2) (ε / κ) =
        (4 * c) * ((1 / 4) * min (ε ^ 2 / κ ^ 2) (ε / κ)) by ring]
      exact mul_le_mul hc_le hq (by positivity) hc₁.le
    linarith
  have hs₂_Ioo : s₂ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by dsimp [s₂, α]; positivity, ?_⟩
    dsimp [s₂, α]
    rw [div_lt_one (by positivity)]
    linarith
  have hden : μ.real {ω | historicalMean (fun τ ↦ X τ ω / μb) (t - 1) ≤ 1 - s₂} ≤
      2 * Real.exp (-c * ((t - 1 : ℕ) : ℝ) *
        min ((ε / α) ^ 2 / κ ^ 2) ((ε / α) / κ)) := by
    refine (htail₂ ht hκ hs₂_Ioo hindep (fun τ hτ ↦ hZm τ (hsub_Icc hτ))
      (fun τ hτ ↦ hZpsi τ (hsub_Icc hτ)) (fun τ hτ ↦ hZnorm τ (hsub_Icc hτ))
      (fun τ hτ ↦ hZmean_all τ (hsub_Icc hτ))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hc_le : 4 * c ≤ c₂ := by dsimp [c]; linarith [min_le_right c₁ c₂]
    have hα_ne : α ≠ 0 := by dsimp [α]; positivity
    have hs₂_eq : s₂ = (ε / α) / 2 := by dsimp [s₂]; field_simp [hα_ne]
    rw [hs₂_eq]
    have hεα_nonneg : 0 ≤ ε / α := by dsimp [α]; positivity
    have hq := half_arg_min_ge_quarter_min hεα_nonneg hκ
    have hm_nonneg : (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod : c * min ((ε / α) ^ 2 / κ ^ 2) ((ε / α) / κ) ≤
        c₂ * min (((ε / α) / 2) ^ 2 / κ ^ 2) (((ε / α) / 2) / κ) := by
      rw [show c * min ((ε / α) ^ 2 / κ ^ 2) ((ε / α) / κ) =
        (4 * c) * ((1 / 4) * min ((ε / α) ^ 2 / κ ^ 2) ((ε / α) / κ)) by ring]
      exact mul_le_mul hc_le hq (by positivity) hc₂.le
    have hm_prod := mul_le_mul_of_nonneg_left hprod hm_nonneg
    linarith
  exact hunion.trans (add_le_add hnum hden)

/-- Sub-exponential concentration bound for `gnmr` applied to normed gradient vectors
$n_{b,t} = \|g_{b,t}\|$ in any normed additive group $E$ (including Euclidean space $\mathbb{R}^d$):
there exists a universal constant $c > 0$ bounding
$\mu(\{\mathrm{GNMR}_{b,t} \ge 1 + \varepsilon\})$ by the sum of the current-step upper-tail term
and the $(t - 1)$-step historical-mean term. -/
theorem theorem_gnmr_fixed_norm :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        [NormedAddCommGroup E] {t : ℕ}, 2 ≤ t →
        ∀ {g : ℕ → Ω → E} {μb κ ε : ℝ},
          0 < μb → 0 < κ → 0 < ε →
          (∀ τ ∈ Finset.Icc 1 t, ∫ ω, ‖g τ ω‖ ∂μ = μb) →
          iIndepFun (fun (i : Fin (t - 1)) ω ↦ ‖g (i.1 + 1) ω‖ / μb - 1) μ →
          (∀ τ ∈ Finset.Icc 1 t, AEStronglyMeasurable (fun ω ↦ ‖g τ ω‖ / μb - 1) μ) →
          (∀ τ ∈ Finset.Icc 1 t, MemOrliczPsi 1 (fun ω ↦ ‖g τ ω‖ / μb - 1) μ) →
          (∀ τ ∈ Finset.Icc 1 t, psiOrliczNorm 1 (fun ω ↦ ‖g τ ω‖ / μb - 1) μ ≤ κ) →
          μ.real {ω | 1 + ε ≤ gnmr (fun τ ↦ ‖g τ ω‖) t} ≤
            Real.exp (-c * min (ε ^ 2 / κ ^ 2) (ε / κ)) +
              2 * Real.exp (-c * ((t - 1 : ℕ) : ℝ) *
                min ((ε / (1 + ε)) ^ 2 / κ ^ 2) ((ε / (1 + ε)) / κ)) := by
  obtain ⟨c, hc, hthm⟩ := theorem_gnmr_fixed
  exact ⟨c, hc, fun {Ω E} _ {μ} _ _ {t} ht {g} {μb κ ε} hμb hκ hε hmean hindep
    hZm hZpsi hZnorm ↦ hthm ht hμb hκ hε hmean hindep hZm hZpsi hZnorm⟩

end SubexponentialConcentration

section NonVacuity

private noncomputable def rademacherScale (r : ℝ) : ℝ :=
  if 0 ≤ r then (3 / 2 : ℝ) else (1 / 2 : ℝ)

private lemma measurable_rademacherScale : Measurable rademacherScale :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private lemma rademacherScale_pos (r : ℝ) : 0 < rademacherScale r := by
  unfold rademacherScale
  split_ifs <;> norm_num

private lemma abs_rademacherScale_sub_one (r : ℝ) : |rademacherScale r - 1| = 1 / 2 := by
  unfold rademacherScale
  split_ifs with hr
  · norm_num
  · norm_num

private def stepCoord (τ : ℕ) : Fin 3 :=
  ⟨(τ - 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Concrete multi-step non-vacuity witness on `(Fin 3 → ℝ)` equipped with the product Rademacher
probability measure and gradient vectors in `EuclideanSpace ℝ (Fin 2)` over a two-step historical
window ($t = 3$): all hypotheses of `theorem_gnmr_fixed_norm` hold simultaneously with positive
gradient norms, unit mean, independent centered $\psi_1$-Orlicz increments, and `gnmr` attains both
$3$ (exceeding threshold $1 + \varepsilon = 2$) and $1 / 3$ with positive probability. -/
theorem exists_nontrivial_gnmr_concentration_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (_ : IsProbabilityMeasure μ)
      (g : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (μb κ ε : ℝ),
      2 ≤ t ∧ 0 < μb ∧ 0 < κ ∧ 0 < ε ∧
      (∀ τ ω, 0 < ‖g τ ω‖) ∧
      (∀ τ ∈ Finset.Icc 1 t, ∫ ω, ‖g τ ω‖ ∂μ = μb) ∧
      iIndepFun (fun (i : Fin (t - 1)) ω ↦ ‖g (i.1 + 1) ω‖ / μb - 1) μ ∧
      (∀ τ ∈ Finset.Icc 1 t, AEStronglyMeasurable (fun ω ↦ ‖g τ ω‖ / μb - 1) μ) ∧
      (∀ τ ∈ Finset.Icc 1 t, MemOrliczPsi 1 (fun ω ↦ ‖g τ ω‖ / μb - 1) μ) ∧
      (∀ τ ∈ Finset.Icc 1 t, psiOrliczNorm 1 (fun ω ↦ ‖g τ ω‖ / μb - 1) μ ≤ κ) ∧
      0 < μ.real {ω | gnmr (fun τ ↦ ‖g τ ω‖) t = 3} ∧
      0 < μ.real {ω | gnmr (fun τ ↦ ‖g τ ω‖) t = 1 / 3} := by
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ ν
  let g : ℕ → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun τ ω ↦ EuclideanSpace.single (0 : Fin 2) (rademacherScale (ω (stepCoord τ)))
  have hnorm_g : ∀ τ ω, ‖g τ ω‖ = rademacherScale (ω (stepCoord τ)) := fun τ ω ↦ by
    simp only [g, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (rademacherScale_pos (ω (stepCoord τ)))]
  have hpsi_eq : ∀ τ, eOrliczPsiNorm 1 (fun ω ↦ ‖g τ ω‖ / 1 - 1) μ =
      eOrliczPsiNorm 1 (fun _ : Fin 3 → ℝ ↦ (1 / 2 : ℝ)) μ := by
    intro τ
    rw [← eOrliczPsiNorm_abs 1 (fun ω ↦ ‖g τ ω‖ / 1 - 1),
      ← eOrliczPsiNorm_abs 1 (fun _ : Fin 3 → ℝ ↦ (1 / 2 : ℝ))]
    refine eOrliczPsiNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hnorm_g, div_one, abs_rademacherScale_sub_one, abs_of_pos (by norm_num)]
  refine ⟨Fin 3 → ℝ, inferInstance, μ, inferInstance, g, 3, 1, 1, 1,
    by decide, zero_lt_one, zero_lt_one, zero_lt_one,
    fun τ ω ↦ (hnorm_g τ ω).symm ▸ rademacherScale_pos _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ _
    simp_rw [hnorm_g τ]
    have hmp := (measurePreserving_eval (fun _ : Fin 3 ↦ ν) (stepCoord τ)).map_eq
    rw [← integral_map (measurable_pi_apply (stepCoord τ)).aemeasurable
      measurable_rademacherScale.aestronglyMeasurable, hmp]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    unfold rademacherScale
    norm_num
  · have hindep3 : iIndepFun
        (fun (j : Fin 3) (ω : Fin 3 → ℝ) ↦ rademacherScale (ω j) - 1) μ :=
      iIndepFun_pi fun _ ↦ (measurable_rademacherScale.sub measurable_const).aemeasurable
    have hinj : Function.Injective (Fin.castLE (by decide : 3 - 1 ≤ 3)) :=
      Fin.castLE_injective _
    have hindep2 := hindep3.precomp hinj
    refine hindep2.congr fun i ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    have hstep : stepCoord (i.1 + 1) = Fin.castLE (by decide : 3 - 1 ≤ 3) i := by
      ext
      simp only [stepCoord, Fin.val_castLE, Nat.add_sub_cancel]
      exact Nat.mod_eq_of_lt (by omega)
    dsimp only
    rw [hnorm_g, hstep, div_one]
  · intro τ _
    simp_rw [hnorm_g τ, div_one]
    exact ((measurable_rademacherScale.comp (measurable_pi_apply (stepCoord τ))).sub
      measurable_const).aestronglyMeasurable
  · intro τ _
    rw [memOrliczPsi_iff, hpsi_eq τ, eOrliczPsiNorm_const one_pos]
    exact ENNReal.ofReal_ne_top
  · intro τ _
    rw [psiOrliczNorm_def, hpsi_eq τ, ← psiOrliczNorm_def, psiOrliczNorm_const one_pos]
    have hlog : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [div_one, Real.rpow_one, abs_of_pos (by norm_num)]
    exact (div_le_one (by linarith)).mpr hlog.le
  · let ω₃ : Fin 3 → ℝ := ![-1, -1, 1]
    have hmem : ω₃ ∈ {ω | gnmr (fun τ ↦ ‖g τ ω‖) 3 = 3} := by
      simp only [Set.mem_ofPred_eq, gnmr_of_two_le _ (by decide : 2 ≤ 3), historicalMean_def]
      simp_rw [hnorm_g]
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      norm_num [stepCoord, ω₃, rademacherScale]
    have hsub : ({ω₃} : Set (Fin 3 → ℝ)) ⊆ {ω | gnmr (fun τ ↦ ‖g τ ω‖) 3 = 3} :=
      Set.singleton_subset_iff.mpr hmem
    have hsing : μ {ω₃} = (2⁻¹ : ℝ≥0∞) ^ 3 := by
      simp only [μ, Measure.pi_singleton, Fin.prod_univ_three, ν,
        TauCeti.Probability.rademacherMeasure_singleton, ω₃]
      norm_num
      ring
    have hpos : 0 < μ.real {ω₃} := by
      rw [Measure.real, hsing]
      norm_num
    exact hpos.trans_le (measureReal_mono hsub)
  · let ω₁₃ : Fin 3 → ℝ := ![1, 1, -1]
    have hmem : ω₁₃ ∈ {ω | gnmr (fun τ ↦ ‖g τ ω‖) 3 = 1 / 3} := by
      simp only [Set.mem_ofPred_eq, gnmr_of_two_le _ (by decide : 2 ≤ 3), historicalMean_def]
      simp_rw [hnorm_g]
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      norm_num [stepCoord, ω₁₃, rademacherScale]
    have hsub : ({ω₁₃} : Set (Fin 3 → ℝ)) ⊆ {ω | gnmr (fun τ ↦ ‖g τ ω‖) 3 = 1 / 3} :=
      Set.singleton_subset_iff.mpr hmem
    have hsing : μ {ω₁₃} = (2⁻¹ : ℝ≥0∞) ^ 3 := by
      simp only [μ, Measure.pi_singleton, Fin.prod_univ_three, ν,
        TauCeti.Probability.rademacherMeasure_singleton, ω₁₃]
      norm_num
      ring
    have hpos : 0 < μ.real {ω₁₃} := by
      rw [Measure.real, hsing]
      norm_num
    exact hpos.trans_le (measureReal_mono hsub)

end NonVacuity

end Papers.arxiv_2606_00539
