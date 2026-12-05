module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody Baker, Moshe Cohen, Henry Dam, Rebecca
   Felber, Neal Madras, Ritvik Saha, Daisy Thackrah, "A central limit theorem for the signatures
   of 2-bridge knots", arXiv:2604.21107, https://arxiv.org/abs/2604.21107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Standard Normal CDF, De Moivre–Laplace Binomial CLT, and Jacobsthal Asymptotics

This module develops the probabilistic and asymptotic ingredients used in the central limit theorem
for signatures of 2-bridge knots, proved entirely under standard Lean axioms:

1. The standard normal cumulative distribution function `stdNormalCdf` (`Φ`) and its integral
   representation, continuity, strict monotonicity, and symmetry.
2. The uniform-convergence lemma for sequences of monotone functions (and CDFs) converging
   pointwise to `stdNormalCdf` evaluated along a convergent real sequence.
3. Cumulative binomial sums `binCum`, the standardized symmetric binomial CDF `stdBinomialCdf`,
   their identification with the canonical Mathlib `ProbabilityTheory.binomial` distribution, and
   the De Moivre–Laplace central limit theorem `tendsto_stdBinomialCdf`.
4. The Jacobsthal sequence `jacobsthal`, its closed-form and summation identities, and the
   asymptotic ratios needed to normalize knot counts.
-/

public section

namespace Papers.arxiv_2604_21107

open Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval

/-! ### Standard Normal CDF -/

/-- The cumulative distribution function `Φ` of the standard normal distribution `N(0, 1)`. -/
noncomputable def stdNormalCdf (t : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t

/-- Definitional characterization of `stdNormalCdf` as a function. -/
theorem stdNormalCdf_def :
    stdNormalCdf = fun t ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := by
  rfl

/-- Pointwise evaluation of `stdNormalCdf`. -/
theorem stdNormalCdf_apply (t : ℝ) :
    stdNormalCdf t = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := by
  rfl

/-- Integral representation of the standard normal cumulative distribution function. -/
theorem stdNormalCdf_eq_integral (t : ℝ) :
    stdNormalCdf t =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in Set.Iic t, Real.exp (-x ^ 2 / 2) := by
  rw [stdNormalCdf_apply, TauCeti.Probability.cdf_gaussianReal_zero_one]
  have hpdf := TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero t
  simp only [sub_zero, NNReal.coe_one, mul_one] at hpdf
  rw [← hpdf, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp

/-- The standard normal CDF is continuous on `ℝ`. -/
theorem continuous_stdNormalCdf : Continuous stdNormalCdf := by
  rw [stdNormalCdf_def, continuous_iff_continuousAt]
  intro x
  exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

/-- The standard normal CDF is strictly increasing on `ℝ`. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf := by
  rw [stdNormalCdf_def]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The standard normal CDF is monotone on `ℝ`. -/
theorem monotone_stdNormalCdf : Monotone stdNormalCdf :=
  strictMono_stdNormalCdf.monotone

/-- Symmetry of the standard normal CDF about `0`. -/
theorem stdNormalCdf_neg (t : ℝ) : stdNormalCdf (-t) = 1 - stdNormalCdf t := by
  rw [stdNormalCdf_apply, stdNormalCdf_apply]
  exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg t

/-- The standard normal CDF is nonnegative everywhere. -/
theorem stdNormalCdf_nonneg (t : ℝ) : 0 ≤ stdNormalCdf t := by
  rw [stdNormalCdf_apply]
  exact ProbabilityTheory.cdf_nonneg _ t

/-- The standard normal CDF is bounded above by `1`. -/
theorem stdNormalCdf_le_one (t : ℝ) : stdNormalCdf t ≤ 1 := by
  rw [stdNormalCdf_apply]
  exact ProbabilityTheory.cdf_le_one _ t

/-- The standard normal CDF is strictly positive everywhere. -/
theorem stdNormalCdf_pos (t : ℝ) : 0 < stdNormalCdf t := by
  rw [stdNormalCdf_apply]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t

/-- The standard normal CDF is strictly less than `1` everywhere. -/
theorem stdNormalCdf_lt_one (t : ℝ) : stdNormalCdf t < 1 := by
  rw [stdNormalCdf_apply]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t

/-- At `0`, the standard normal CDF takes the value `1 / 2`. -/
@[simp]
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by
  rw [stdNormalCdf_apply]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-! ### Convergence Along Convergent Arguments -/

/-- If monotone functions `G n` converge pointwise to the standard normal CDF `Φ` and `u n → u₀`,
then `G n (u n) → Φ u₀`. -/
theorem tendsto_apply_of_tendsto_stdNormalCdf {G : ℕ → ℝ → ℝ}
    (hmono : ∀ n, Monotone (G n))
    (hlim : ∀ t : ℝ, Tendsto (fun n ↦ G n t) atTop (𝓝 (stdNormalCdf t)))
    {u : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ G n (u n)) atTop (𝓝 (stdNormalCdf u₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.1 (continuous_stdNormalCdf.continuousAt (x := u₀))
      (ε / 2) (half_pos hε)
  set a : ℝ := u₀ - δ / 2 with ha
  set b : ℝ := u₀ + δ / 2 with hb
  have ha_lt : a < u₀ := by linarith
  have hu₀_lt : u₀ < b := by linarith
  have ha_dist : dist (stdNormalCdf a) (stdNormalCdf u₀) < ε / 2 := by
    apply hcont
    rw [Real.dist_eq]
    have : a - u₀ = -(δ / 2) := by linarith
    rw [this, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  have hb_dist : dist (stdNormalCdf b) (stdNormalCdf u₀) < ε / 2 := by
    apply hcont
    rw [Real.dist_eq]
    have : b - u₀ = δ / 2 := by linarith
    rw [this, abs_of_pos (half_pos hδ)]
    linarith
  have ha_bound : stdNormalCdf u₀ - ε / 2 < stdNormalCdf a := by
    have := (abs_sub_lt_iff.1 (by rwa [Real.dist_eq] at ha_dist)).2
    linarith
  have hb_bound : stdNormalCdf b < stdNormalCdf u₀ + ε / 2 := by
    have := (abs_sub_lt_iff.1 (by rwa [Real.dist_eq] at hb_dist)).1
    linarith
  have hGa : ∀ᶠ n in atTop, stdNormalCdf u₀ - ε < G n a :=
    (hlim a).eventually (Ioi_mem_nhds (by linarith))
  have hGb : ∀ᶠ n in atTop, G n b < stdNormalCdf u₀ + ε :=
    (hlim b).eventually (Iio_mem_nhds (by linarith))
  have hu_mem : ∀ᶠ n in atTop, u n ∈ Set.Icc a b :=
    (hu.eventually (Ioo_mem_nhds ha_lt hu₀_lt)).mono fun _ hn ↦ ⟨hn.1.le, hn.2.le⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hGa.and (hGb.and hu_mem))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases hN₀ n hn with ⟨h1, h2, h3, h4⟩
  have hlow : G n a ≤ G n (u n) := hmono n h3
  have hhigh : G n (u n) ≤ G n b := hmono n h4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Specialization of `tendsto_apply_of_tendsto_stdNormalCdf` to sequences of cumulative
distribution functions satisfying `ProbabilityTheory.IsCdf`. -/
theorem tendsto_apply_of_isCdf_tendsto_stdNormalCdf {G : ℕ → ℝ → ℝ}
    (hG : ∀ n, ProbabilityTheory.IsCdf (G n))
    (hlim : ∀ t : ℝ, Tendsto (fun n ↦ G n t) atTop (𝓝 (stdNormalCdf t)))
    {u : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ G n (u n)) atTop (𝓝 (stdNormalCdf u₀)) :=
  tendsto_apply_of_tendsto_stdNormalCdf (fun n ↦ (hG n).monotone) hlim hu

/-- Specialization of `tendsto_apply_of_tendsto_stdNormalCdf` to Mathlib measure CDFs
`ProbabilityTheory.cdf (μ n)`. -/
theorem tendsto_cdf_apply_of_tendsto_stdNormalCdf {μ : ℕ → Measure ℝ}
    (hlim : ∀ t : ℝ, Tendsto (fun n ↦ ProbabilityTheory.cdf (μ n) t) atTop (𝓝 (stdNormalCdf t)))
    {u : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ ProbabilityTheory.cdf (μ n) (u n)) atTop (𝓝 (stdNormalCdf u₀)) :=
  tendsto_apply_of_tendsto_stdNormalCdf (fun n ↦ ProbabilityTheory.monotone_cdf (μ n)) hlim hu

/-! ### Cumulative Binomial Sums and Standardized Binomial CDF -/

/-- The cumulative sum `∑_{j ≤ x} choose k j` of binomial coefficients. -/
noncomputable def binCum (k : ℕ) (x : ℝ) : ℕ :=
  ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ x), Nat.choose k j

/-- Definitional characterization of `binCum` as a function. -/
theorem binCum_def :
    binCum = fun k x ↦
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ x), Nat.choose k j := by
  rfl

/-- Pointwise evaluation of `binCum`. -/
theorem binCum_apply (k : ℕ) (x : ℝ) :
    binCum k x =
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ x), Nat.choose k j := by
  rfl

/-- `binCum k` is monotone in its real threshold argument. -/
theorem binCum_mono (k : ℕ) : Monotone (binCum k) := by
  intro x y hxy
  rw [binCum_apply, binCum_apply]
  refine Finset.sum_le_sum_of_subset ?_
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.trans hxy⟩

/-- Every cumulative binomial sum is bounded above by `2 ^ k`. -/
theorem binCum_le_two_pow (k : ℕ) (x : ℝ) : binCum k x ≤ 2 ^ k := by
  rw [binCum_apply, ← Nat.sum_range_choose k]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- For a natural threshold `n`, `binCum k n` sums `choose k j` over `j < min (k + 1) (n + 1)`. -/
theorem binCum_eq_sum_range_add_one (k n : ℕ) :
    binCum k (n : ℝ) = ∑ j ∈ Finset.range (min (k + 1) (n + 1)), Nat.choose k j := by
  rw [binCum_apply]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Nat.cast_le, lt_min_iff]
  omega

/-- For any negative real threshold, the cumulative binomial sum vanishes. -/
@[simp]
theorem binCum_of_neg {k : ℕ} {x : ℝ} (hx : x < 0) : binCum k x = 0 := by
  rw [binCum_apply]
  have hempty : (Finset.range (k + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [hempty, Finset.sum_empty]

/-- When the threshold is at least `k`, the cumulative binomial sum equals `2 ^ k`. -/
theorem binCum_eq_two_pow_of_ge {k : ℕ} {x : ℝ} (hx : (k : ℝ) ≤ x) : binCum k x = 2 ^ k := by
  rw [binCum_apply, ← Nat.sum_range_choose k]
  congr 1
  rw [Finset.filter_eq_self]
  intro j hj
  rw [Finset.mem_range] at hj
  have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 hj
  exact hjk.trans hx

/-- The cumulative distribution function of the standardized symmetric binomial random variable
`(X_M - M / 2) / √(M / 4)` where `X_M ~ Binomial(M, 1 / 2)`. -/
noncomputable def stdBinomialCdf (M : ℕ) (t : ℝ) : ℝ :=
  (binCum M ((M : ℝ) / 2 + t * Real.sqrt ((M : ℝ) / 4)) : ℝ) / (2 : ℝ) ^ M

/-- Definitional characterization of `stdBinomialCdf` as a function. -/
theorem stdBinomialCdf_def :
    stdBinomialCdf = fun M t ↦
      (binCum M ((M : ℝ) / 2 + t * Real.sqrt ((M : ℝ) / 4)) : ℝ) / (2 : ℝ) ^ M := by
  rfl

/-- Pointwise evaluation of `stdBinomialCdf`. -/
theorem stdBinomialCdf_apply (M : ℕ) (t : ℝ) :
    stdBinomialCdf M t =
      (binCum M ((M : ℝ) / 2 + t * Real.sqrt ((M : ℝ) / 4)) : ℝ) / (2 : ℝ) ^ M := by
  rfl

/-- For every `M`, `stdBinomialCdf M` is monotone in `t`. -/
theorem monotone_stdBinomialCdf (M : ℕ) : Monotone (stdBinomialCdf M) := by
  intro t₁ t₂ ht
  rw [stdBinomialCdf_apply, stdBinomialCdf_apply]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast binCum_mono M (by
    have hsqrt : 0 ≤ Real.sqrt ((M : ℝ) / 4) := Real.sqrt_nonneg _
    nlinarith)

/-- `stdBinomialCdf` is nonnegative everywhere. -/
theorem stdBinomialCdf_nonneg (M : ℕ) (t : ℝ) : 0 ≤ stdBinomialCdf M t := by
  rw [stdBinomialCdf_apply]
  positivity

/-- `stdBinomialCdf` is bounded above by `1`. -/
theorem stdBinomialCdf_le_one (M : ℕ) (t : ℝ) : stdBinomialCdf M t ≤ 1 := by
  rw [stdBinomialCdf_apply, div_le_one (by positivity)]
  exact_mod_cast binCum_le_two_pow M _

/-- Identification of `stdBinomialCdf` with the probability assigned by Mathlib's canonical
binomial measure `ProbabilityTheory.binomial M (1 / 2)` to the standardized sublevel set. -/
theorem stdBinomialCdf_eq_binomial_measureReal (M : ℕ) (hM : 0 < M) (t : ℝ) :
    stdBinomialCdf M t =
      (ProbabilityTheory.binomial M
        ⟨1 / 2, div_nonneg zero_le_one zero_le_two,
          div_le_one_of_le₀ one_le_two zero_le_two⟩).real
        {k : ℕ | ((k : ℝ) - (M : ℝ) / 2) / Real.sqrt ((M : ℝ) / 4) ≤ t} := by
  let half : I :=
    ⟨1 / 2, div_nonneg zero_le_one zero_le_two, div_le_one_of_le₀ one_le_two zero_le_two⟩
  let s : Set ℕ := {k : ℕ | ((k : ℝ) - (M : ℝ) / 2) / Real.sqrt ((M : ℝ) / 4) ≤ t}
  have hsqrt_pos : 0 < Real.sqrt ((M : ℝ) / 4) :=
    Real.sqrt_pos.2 (div_pos (Nat.cast_pos.2 hM) (by norm_num))
  have hs_iff : ∀ k : ℕ, k ∈ s ↔ (k : ℝ) ≤ (M : ℝ) / 2 + t * Real.sqrt ((M : ℝ) / 4) := by
    intro k
    change ((k : ℝ) - (M : ℝ) / 2) / Real.sqrt ((M : ℝ) / 4) ≤ t ↔ _
    rw [div_le_iff₀ hsqrt_pos, sub_le_iff_le_add']
  have hreal :
      (ProbabilityTheory.binomial M half).real s =
        ∫ k, s.indicator (fun _ ↦ (1 : ℝ)) k ∂(ProbabilityTheory.binomial M half) :=
    (MeasureTheory.integral_indicator_one MeasurableSet.of_discrete).symm
  rw [show (⟨1 / 2, div_nonneg zero_le_one zero_le_two,
      div_le_one_of_le₀ one_le_two zero_le_two⟩ : I) = half from rfl,
    hreal, ProbabilityTheory.integral_binomial]
  have hIic : Finset.Iic M = Finset.range (M + 1) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_range]
    omega
  rw [hIic, stdBinomialCdf_apply, binCum_apply, Nat.cast_sum, Finset.sum_div]
  have hterm :
      ∑ k ∈ Finset.range (M + 1),
          ((M.choose k : ℝ) * (half : ℝ) ^ k * (1 - (half : ℝ)) ^ (M - k)) •
            s.indicator (fun _ ↦ (1 : ℝ)) k =
        ∑ k ∈ Finset.range (M + 1),
          if (k : ℝ) ≤ (M : ℝ) / 2 + t * Real.sqrt ((M : ℝ) / 4) then
            (M.choose k : ℝ) / (2 : ℝ) ^ M
          else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hpow : (half : ℝ) ^ k * (1 - (half : ℝ)) ^ (M - k) = ((2 : ℝ) ^ M)⁻¹ := by
      have hhalf : (half : ℝ) = (2 : ℝ)⁻¹ := one_div 2
      have hsub : (1 : ℝ) - (half : ℝ) = (2 : ℝ)⁻¹ := by
        rw [hhalf]
        norm_num
      rw [hsub, hhalf, ← pow_add, Nat.add_sub_of_le hkM, inv_pow]
    simp only [smul_eq_mul, Set.indicator_apply, hs_iff]
    split_ifs
    · rw [mul_one, mul_assoc, hpow, div_eq_mul_inv]
    · simp
  rw [hterm, ← Finset.sum_filter]

/-- **De Moivre–Laplace Central Limit Theorem**: the standardized symmetric binomial CDF
converges pointwise to the standard normal CDF `Φ`. -/
theorem tendsto_stdBinomialCdf (t : ℝ) :
    Tendsto (fun M ↦ stdBinomialCdf M t) atTop (𝓝 (stdNormalCdf t)) := by
  let half : I :=
    ⟨1 / 2, div_nonneg zero_le_one zero_le_two, div_le_one_of_le₀ one_le_two zero_le_two⟩
  let μ₀ : Measure ℕ := ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 half
  let P : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let X : ℕ → (ℕ → ℕ) → ℕ := fun k ω ↦ ω k
  let Y : ℕ → (ℕ → ℕ) → ℝ := fun k ω ↦ 2 * (ω k : ℝ) - 1
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ by
    change Measurable ((fun n : ℕ ↦ 2 * (n : ℝ) - 1) ∘ X k)
    exact Measurable.of_discrete.comp (hX_meas k)
  have hX_map : ∀ k, P.map (X k) = μ₀ := fun k ↦
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ₀) k
  have hX_law : ∀ k, HasLaw (X k) μ₀ P := fun k ↦ ⟨(hX_meas k).aemeasurable, hX_map k⟩
  have hX_indep : iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hY_indep : iIndepFun Y P := by
    simpa [Y, X, Function.comp_def] using
      hX_indep.comp (fun _ (n : ℕ) ↦ 2 * (n : ℝ) - 1) (fun _ ↦ Measurable.of_discrete)
  have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P := by
    intro k
    refine ⟨(hY_meas k).aemeasurable, (hY_meas 0).aemeasurable, ?_⟩
    have hk : P.map (Y k) = μ₀.map (fun n : ℕ ↦ 2 * (n : ℝ) - 1) := by
      change P.map ((fun n : ℕ ↦ 2 * (n : ℝ) - 1) ∘ X k) = _
      rw [← Measure.map_map Measurable.of_discrete (hX_meas k), hX_map k]
    have h0 : P.map (Y 0) = μ₀.map (fun n : ℕ ↦ 2 * (n : ℝ) - 1) := by
      change P.map ((fun n : ℕ ↦ 2 * (n : ℝ) - 1) ∘ X 0) = _
      rw [← Measure.map_map Measurable.of_discrete (hX_meas 0), hX_map 0]
    rw [hk, h0]
  have hint_μ₀ : ∀ f : ℕ → ℝ, ∫ n, f n ∂μ₀ = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 := by
    intro f
    have hμ₀ : μ₀ = ProbabilityTheory.binomial 1 half :=
      (ProbabilityTheory.binomial_one_eq_bernoulliMeasure half).symm
    rw [hμ₀, ProbabilityTheory.integral_binomial]
    have hIic1 : Finset.Iic (1 : ℕ) = {0, 1} := by decide
    rw [hIic1, Finset.sum_pair (by decide)]
    have hhalf : (half : ℝ) = 1 / 2 := rfl
    simp only [hhalf, Nat.choose_zero_right, Nat.choose_self, pow_zero, pow_one, Nat.sub_zero,
      Nat.sub_self, Nat.cast_one, one_mul, mul_one, smul_eq_mul]
    ring
  have hY0_mean : P[Y 0] = 0 := by
    have hmap : ∫ ω, Y 0 ω ∂P = ∫ n, (2 * (n : ℝ) - 1) ∂μ₀ := by
      rw [← hX_map 0,
        MeasureTheory.integral_map (hX_meas 0).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
    rw [hmap, hint_μ₀]
    norm_num
  have hY0_sq : P[Y 0 ^ 2] = 1 := by
    have hmap : ∫ ω, (Y 0 ^ 2) ω ∂P = ∫ n, (2 * (n : ℝ) - 1) ^ 2 ∂μ₀ := by
      rw [← hX_map 0,
        MeasureTheory.integral_map (hX_meas 0).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      rfl
    rw [hmap, hint_μ₀]
    norm_num
  have hclt :
      TendstoInDistribution (fun (M : ℕ) ω ↦ (Real.sqrt M)⁻¹ * ∑ k ∈ Finset.range M, Y k ω) atTop
        (id : ℝ → ℝ) (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum
      ⟨aemeasurable_id, Measure.map_id⟩ hY0_mean hY0_sq hY_indep hY_ident
  have hcdf_lim :
      Tendsto
        (fun M : ℕ ↦
          ProbabilityTheory.cdf
            (P.map (fun ω ↦ (Real.sqrt M)⁻¹ * ∑ k ∈ Finset.range M, Y k ω)) t)
        atTop (𝓝 (stdNormalCdf t)) := by
    have hcont : ContinuousAt (ProbabilityTheory.cdf ((ProbabilityTheory.gaussianReal 0 1).map id))
        t := by
      rw [Measure.map_id]
      exact continuous_stdNormalCdf.continuousAt
    simpa [Measure.map_id, stdNormalCdf_apply] using hclt.tendsto_cdf_of_continuousAt hcont
  refine hcdf_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMpos : 0 < M := hM
  let Z : (ℕ → ℕ) → ℝ := fun ω ↦ (Real.sqrt M)⁻¹ * ∑ k ∈ Finset.range M, Y k ω
  let S : (ℕ → ℕ) → ℕ := fun ω ↦ ∑ k : Fin M, X k.1 ω
  have hZ_meas : Measurable Z :=
    (Finset.measurable_sum _ fun k _ ↦ hY_meas k).const_mul _
  have hS_meas : Measurable S := Finset.measurable_sum _ fun k _ ↦ hX_meas k.1
  have hS_law : HasLaw S (ProbabilityTheory.binomial M half) P := by
    have hfin_indep : iIndepFun (fun k : Fin M ↦ X k.1) P := hX_indep.precomp Fin.val_injective
    simpa [S, Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hfin_indep (fun k ↦ hX_law k.1)
  have hZ_eq : ∀ ω, Z ω = ((S ω : ℝ) - (M : ℝ) / 2) / Real.sqrt ((M : ℝ) / 4) := by
    intro ω
    have hsum_eq : (∑ k ∈ Finset.range M, (ω k : ℝ)) = (S ω : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (ω k : ℝ))]
      simp [S, X]
    have hsumY : (∑ k ∈ Finset.range M, Y k ω) = 2 * (S ω : ℝ) - (M : ℝ) := by
      simp only [Y, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_eq, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    have hsqrt4 : Real.sqrt ((M : ℝ) / 4) = Real.sqrt M / 2 := by
      rw [Real.sqrt_div (Nat.cast_nonneg M), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    change (Real.sqrt M)⁻¹ * ∑ k ∈ Finset.range M, Y k ω = _
    rw [hsumY, hsqrt4]
    ring
  have hpre :
      Z ⁻¹' Set.Iic t =
        S ⁻¹' {k : ℕ | ((k : ℝ) - (M : ℝ) / 2) / Real.sqrt ((M : ℝ) / 4) ≤ t} := by
    ext ω
    simp [Set.mem_preimage, Set.mem_Iic, hZ_eq]
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).2 inferInstance
  change ProbabilityTheory.cdf (P.map Z) t = stdBinomialCdf M t
  rw [ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_def,
    Measure.map_apply hZ_meas measurableSet_Iic, hpre,
    ← Measure.map_apply hS_meas MeasurableSet.of_discrete, hS_law.map_eq,
    ← MeasureTheory.measureReal_def, ← stdBinomialCdf_eq_binomial_measureReal M hMpos t]

/-! ### Jacobsthal Numbers and Asymptotic Limits -/

/-- The Jacobsthal sequence `J(0) = 0`, `J(1) = 1`, `J(n + 2) = J(n + 1) + 2 J(n)`. -/
def jacobsthal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n

/-- Base value `J(0) = 0`. -/
@[simp]
theorem jacobsthal_zero : jacobsthal 0 = 0 := by
  rfl

/-- Base value `J(1) = 1`. -/
@[simp]
theorem jacobsthal_one : jacobsthal 1 = 1 := by
  rfl

/-- Recurrence relation for the Jacobsthal sequence. -/
theorem jacobsthal_add_two (n : ℕ) :
    jacobsthal (n + 2) = jacobsthal (n + 1) + 2 * jacobsthal n := by
  rfl

/-- Closed-form integer identity `3 * J(n) = 2 ^ n - (-1) ^ n`. -/
theorem three_mul_jacobsthal_int (n : ℕ) :
    (3 : ℤ) * jacobsthal n = 2 ^ n - (-1 : ℤ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more n ih0 ih1 =>
    rw [jacobsthal_add_two]
    push_cast
    calc
      (3 : ℤ) * ((jacobsthal (n + 1) : ℤ) + 2 * (jacobsthal n : ℤ))
          = (3 : ℤ) * (jacobsthal (n + 1) : ℤ) + 2 * ((3 : ℤ) * (jacobsthal n : ℤ)) := by ring
      _ = (2 ^ (n + 1) - (-1 : ℤ) ^ (n + 1)) + 2 * (2 ^ n - (-1 : ℤ) ^ n) := by rw [ih1, ih0]
      _ = 2 ^ (n + 2) - (-1 : ℤ) ^ (n + 2) := by ring

/-- Closed-form real identity `3 * J(n) = 2 ^ n - (-1) ^ n`. -/
theorem three_mul_jacobsthal_real (n : ℕ) :
    (3 : ℝ) * jacobsthal n = 2 ^ n - (-1 : ℝ) ^ n := by
  exact_mod_cast three_mul_jacobsthal_int n

/-- Every Jacobsthal number with index `n ≥ 1` is strictly positive. -/
theorem jacobsthal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < jacobsthal n := by
  have h1 : (2 : ℤ) ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    exact_mod_cast this
  have h2 : (-1 : ℤ) ^ n ≤ 1 := by
    rcases neg_one_pow_eq_or ℤ n with h | h <;> linarith
  have h3 : (0 : ℤ) < (3 : ℤ) * jacobsthal n := by
    rw [three_mul_jacobsthal_int]
    linarith
  omega

/-- Consecutive Jacobsthal numbers sum to a power of `2`: `J(n) + J(n + 1) = 2 ^ n`. -/
theorem jacobsthal_add_jacobsthal_succ (n : ℕ) :
    jacobsthal n + jacobsthal (n + 1) = 2 ^ n := by
  have hz : (3 : ℤ) * ((jacobsthal n : ℤ) + (jacobsthal (n + 1) : ℤ)) = (3 : ℤ) * 2 ^ n := by
    calc
      (3 : ℤ) * ((jacobsthal n : ℤ) + (jacobsthal (n + 1) : ℤ))
          = (3 : ℤ) * (jacobsthal n : ℤ) + (3 : ℤ) * (jacobsthal (n + 1) : ℤ) := by ring
      _ = (2 ^ n - (-1 : ℤ) ^ n) + (2 ^ (n + 1) - (-1 : ℤ) ^ (n + 1)) := by
        rw [three_mul_jacobsthal_int n, three_mul_jacobsthal_int (n + 1)]
      _ = (3 : ℤ) * 2 ^ n := by ring
  have hz' : (jacobsthal n : ℤ) + (jacobsthal (n + 1) : ℤ) = 2 ^ n := by linarith
  exact_mod_cast hz'

/-- Upper bound `J(n) ≤ 2 ^ n` for all `n`. -/
theorem jacobsthal_le_two_pow (n : ℕ) : jacobsthal n ≤ 2 ^ n := by
  have h := jacobsthal_add_jacobsthal_succ n
  omega

/-- Asymptotic normalization limit `2 ^ c / J(c - 2) → 12` as `c → ∞`. -/
theorem tendsto_two_pow_div_jacobsthal :
    Tendsto (fun c : ℕ ↦ (2 : ℝ) ^ c / (jacobsthal (c - 2) : ℝ)) atTop (𝓝 12) := by
  have hpow : Tendsto (fun c : ℕ ↦ (-1 / 2 : ℝ) ^ (c - 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)).comp
      (tendsto_sub_atTop_nat 2)
  have hlim : Tendsto (fun c : ℕ ↦ (12 : ℝ) / (1 - (-1 / 2 : ℝ) ^ (c - 2))) atTop (𝓝 12) := by
    have h := (tendsto_const_nhds (x := (12 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow) (by norm_num)
    simpa only [Pi.div_def, sub_zero, div_one] using h
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with c hc
  set k : ℕ := c - 2
  have hck : c = k + 2 := by omega
  have hJk_pos : 0 < jacobsthal k := jacobsthal_pos (by omega)
  have hJk : (jacobsthal k : ℝ) = (2 : ℝ) ^ k * (1 - (-1 / 2 : ℝ) ^ k) / 3 := by
    have h3 := three_mul_jacobsthal_real k
    have hmul : (2 : ℝ) ^ k * (-1 / 2 : ℝ) ^ k = (-1 : ℝ) ^ k := by
      rw [← mul_pow]
      ring
    linarith
  have hden_ne : (1 : ℝ) - (-1 / 2 : ℝ) ^ k ≠ 0 := by
    intro h0
    rw [h0] at hJk
    simp only [mul_zero, zero_div, Nat.cast_eq_zero] at hJk
    exact hJk_pos.ne' hJk
  rw [hck, hJk]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hden_ne, h2k]
  ring

/-- Ratio of consecutive Jacobsthal numbers converges to `2`. -/
theorem tendsto_jacobsthal_add_one_div :
    Tendsto (fun n : ℕ ↦ (jacobsthal (n + 1) : ℝ) / (jacobsthal n : ℝ)) atTop (𝓝 2) := by
  have hpow0 : Tendsto (fun n : ℕ ↦ (-1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hpow1 : Tendsto (fun n : ℕ ↦ (-1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    hpow0.comp (tendsto_add_atTop_nat 1)
  have hlim :
      Tendsto (fun n : ℕ ↦ 2 * (1 - (-1 / 2 : ℝ) ^ (n + 1)) / (1 - (-1 / 2 : ℝ) ^ n))
        atTop (𝓝 2) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow1)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0) (by norm_num)
    simpa only [Pi.div_def, sub_zero, mul_one, div_one] using h
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hJn_pos : 0 < jacobsthal n := jacobsthal_pos hn
  have hJn : (jacobsthal n : ℝ) = (2 : ℝ) ^ n * (1 - (-1 / 2 : ℝ) ^ n) / 3 := by
    have h3 := three_mul_jacobsthal_real n
    have hmul : (2 : ℝ) ^ n * (-1 / 2 : ℝ) ^ n = (-1 : ℝ) ^ n := by
      rw [← mul_pow]
      ring
    linarith
  have hJn1 : (jacobsthal (n + 1) : ℝ) = (2 : ℝ) ^ (n + 1) * (1 - (-1 / 2 : ℝ) ^ (n + 1)) / 3 := by
    have h3 := three_mul_jacobsthal_real (n + 1)
    have hmul : (2 : ℝ) ^ (n + 1) * (-1 / 2 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) := by
      rw [← mul_pow]
      ring
    linarith
  have hden_ne : (1 : ℝ) - (-1 / 2 : ℝ) ^ n ≠ 0 := by
    intro h0
    rw [h0] at hJn
    simp only [mul_zero, zero_div, Nat.cast_eq_zero] at hJn
    exact hJn_pos.ne' hJn
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [hJn, hJn1]
  field_simp [hden_ne, h2n]
  ring

/-- Asymptotic ratio `J(2 m) / J(2 m - 1) → 2` as `m → ∞`. -/
theorem tendsto_jacobsthal_succ_div :
    Tendsto (fun m : ℕ ↦ (jacobsthal (2 * m) : ℝ) / (jacobsthal (2 * m - 1) : ℝ))
      atTop (𝓝 2) := by
  have hidx : Tendsto (fun m : ℕ ↦ 2 * m - 1) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun m hm ↦ by omega⟩
  refine (tendsto_jacobsthal_add_one_div.comp hidx).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have h2m : 2 * m - 1 + 1 = 2 * m := by omega
  simp only [Function.comp_apply, h2m]

/-- Asymptotic dominance of `J(c - 2)` over `J((c - 1) / 2)`: the ratio
`J(c - 2) / (J(c - 2) + J((c - 1) / 2))` converges to `1` as `c → ∞`. -/
theorem tendsto_jacobsthal_div_add_half :
    Tendsto
      (fun c : ℕ ↦
        (jacobsthal (c - 2) : ℝ) /
          ((jacobsthal (c - 2) : ℝ) + (jacobsthal ((c - 1) / 2) : ℝ)))
      atTop (𝓝 1) := by
  have hratio :
      Tendsto (fun c : ℕ ↦ (jacobsthal ((c - 1) / 2) : ℝ) / (jacobsthal (c - 2) : ℝ))
        atTop (𝓝 0) := by
    have hidx : Tendsto (fun c : ℕ ↦ (c - 3) / 2) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b + 3, fun c hc ↦ by omega⟩
    have hupper : Tendsto (fun c : ℕ ↦ (6 : ℝ) * (1 / 2 : ℝ) ^ ((c - 3) / 2)) atTop (𝓝 0) := by
      simpa using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp hidx).const_mul (6 : ℝ)
    refine squeeze_zero' (Filter.Eventually.of_forall fun c ↦ by positivity) ?_ hupper
    filter_upwards [Filter.eventually_ge_atTop 3] with c hc
    set a : ℕ := (c - 1) / 2
    set b : ℕ := c - 2
    set d : ℕ := (c - 3) / 2
    have hb_ge1 : 1 ≤ b := by omega
    have habd : a + d ≤ b := by omega
    have hJa : (jacobsthal a : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast jacobsthal_le_two_pow a
    have hJb : (2 : ℝ) ^ b / 6 ≤ (jacobsthal b : ℝ) := by
      have h3 := three_mul_jacobsthal_real b
      have h2b : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
        have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb_ge1
        exact_mod_cast this
      have hneg : (-1 : ℝ) ^ b ≤ 1 := by
        rcases neg_one_pow_eq_or ℝ b with h | h <;> linarith
      linarith
    have hpow_le : (2 : ℝ) ^ a / (2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ d := by
      have hle : (2 : ℝ) ^ (a + d) ≤ (2 : ℝ) ^ b :=
        pow_le_pow_right₀ (by norm_num) habd
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (a + d) := by positivity
      calc
        (2 : ℝ) ^ a / (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ (a + d) :=
          div_le_div_of_nonneg_left (by positivity) hpos hle
        _ = (1 / 2 : ℝ) ^ d := by
          rw [pow_add, one_div, inv_pow]
          field_simp
    calc
      (jacobsthal a : ℝ) / (jacobsthal b : ℝ)
          ≤ (2 : ℝ) ^ a / ((2 : ℝ) ^ b / 6) :=
        div_le_div₀ (by positivity) hJa (by positivity) hJb
      _ = 6 * ((2 : ℝ) ^ a / (2 : ℝ) ^ b) := by ring
      _ ≤ 6 * (1 / 2 : ℝ) ^ d := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  have hlim :
      Tendsto
        (fun c : ℕ ↦ (1 : ℝ) / (1 + (jacobsthal ((c - 1) / 2) : ℝ) / (jacobsthal (c - 2) : ℝ)))
        atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hratio) (by norm_num)
    simpa only [Pi.div_def, add_zero, div_one] using h
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with c hc
  have hJb_pos : (0 : ℝ) < (jacobsthal (c - 2) : ℝ) :=
    Nat.cast_pos.2 (jacobsthal_pos (by omega))
  have hJb_ne : (jacobsthal (c - 2) : ℝ) ≠ 0 := hJb_pos.ne'
  have hsum_ne : (jacobsthal (c - 2) : ℝ) + (jacobsthal ((c - 1) / 2) : ℝ) ≠ 0 := by
    positivity
  field_simp [hJb_ne, hsum_ne]

end Papers.arxiv_2604_21107
