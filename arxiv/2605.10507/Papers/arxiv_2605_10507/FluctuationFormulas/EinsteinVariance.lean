module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.FluctuationFormulas.EinsteinWick
public import PaperLib.Probability.MarkovProcess.ErgodicAveraging
public import Mathlib.Probability.Process.Filtration

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Asymptotic Variance of the Empirical Einstein Estimator (§5.4)

This module proves the double-simplex Wick asymptotic theorem and the unconditional
Markov-semigroup four-point connected cumulant bound used in
`FluctuationFormulas.EinsteinVarianceLimit` to establish the asymptotic variance limit
(L1528–1533) of `einsteinEstimator` from Section 5.4 (`\label{sec:alternative_fluctuation}`,
`noneq_review.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `einstein_double_simplex_wick_limit`: deterministic double-simplex Wick asymptotic theorem on
   $(0, T]^4$ with exponential remainder decay.
2. `markov_four_point_cumulant_le`: unconditional Markov-semigroup exponential bound on the
   4-time connected cumulant for bounded centered observables under a $\pi$-invariant Markov
   semigroup whose action on $L^2_0(\pi)$ agrees with an exponentially decaying semigroup $T_0$.

## Main declarations

* `Papers.«arxiv-2605.10507».einstein_double_simplex_wick_limit`,
* `Papers.«arxiv-2605.10507».markov_four_point_cumulant_le`.

## Source correspondence

* `noneq_review.tex` §5.4 (`\label{sec:alternative_fluctuation}`, L1528–1533):
  double-simplex Wick asymptotics and Markov four-point cumulant control.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Asymptotics Matrix InnerProductSpace

namespace Papers.arxiv_2605_10507

/-! ### 1. Double-Simplex Wick Asymptotic Theorem -/

section WickAsymptotics

private def QuadII (T : ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
    ∀ t' ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable (g t s t') volume 0 t') ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
    IntervalIntegrable (fun t' ↦ ∫ s' in (0 : ℝ)..t', g t s t' s') volume 0 T) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    IntervalIntegrable (fun s ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', g t s t' s')
      volume 0 t) ∧
  IntervalIntegrable
    (fun t ↦ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', g t s t' s')
    volume 0 T

private lemma quadII_of_clipped {w : ℝ → ℝ} {M_w C_g : ℝ}
    (hMw : 0 ≤ M_w) (hCg : 0 ≤ C_g) (hw_meas : Measurable w)
    (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hg_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ g p.1.1 p.1.2 p.2.1 p.2.2))
    (hg_bd : ∀ t s t' s' : ℝ, |g t s t' s'| ≤ C_g)
    {T : ℝ} (hT : 0 < T) :
    QuadII T (fun t s t' s' ↦ w ((t - s) / T) * w ((t' - s') / T) * g t s t' s') := by
  let w₀ : ℝ → ℝ := fun u ↦ if u ∈ Set.Icc (0 : ℝ) 1 then w u else 0
  let K : ℝ → ℝ → ℝ → ℝ → ℝ := fun t s t' s' ↦ w₀ ((t - s) / T) * w₀ ((t' - s') / T) * g t s t' s'
  have hc := clipped_pairing_intervalIntegrable hMw hCg hw_meas hw_bdd g hg_meas hg_bd T hT
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
      w₀ ((t - s) / T) = w ((t - s) / T) := by
    intro t ht s hs
    have hmem : (t - s) / T ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs.2) hT.le, (div_le_one hT).mpr (by linarith [hs.1, ht.2])⟩
    simp only [w₀, hmem, ↓reduceIte]
  have h2 (t' : ℝ) (ht' : t' ∈ Set.Icc (0 : ℝ) T) :
      ∀ s' ∈ Set.Icc (0 : ℝ) t', w₀ ((t' - s') / T) = w ((t' - s') / T) := by
    intro s' hs'
    have hmem : (t' - s') / T ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs'.2) hT.le, (div_le_one hT).mpr (by linarith [hs'.1, ht'.2])⟩
    simp only [w₀, hmem, ↓reduceIte]
  have h4_eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t)
      (t' : ℝ) (ht' : t' ∈ Set.Icc (0 : ℝ) T) :
      Set.EqOn (K t s t') (fun s' ↦ w ((t - s) / T) * w ((t' - s') / T) * g t s t' s')
        (Set.uIcc 0 t') := by
    intro s' hs'
    rw [Set.uIcc_of_le ht'.1] at hs'
    dsimp only [K]; rw [h1 t ht s hs, h2 t' ht' s' hs']
  have hint_s' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t)
      (t' : ℝ) (ht' : t' ∈ Set.Icc (0 : ℝ) T) :
      ∫ s' in (0 : ℝ)..t', K t s t' s' =
        ∫ s' in (0 : ℝ)..t', w ((t - s) / T) * w ((t' - s') / T) * g t s t' s' :=
    intervalIntegral.integral_congr (h4_eq t ht s hs t' ht')
  have hint_t' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) :
      ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', K t s t' s' =
        ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          w ((t - s) / T) * w ((t' - s') / T) * g t s t' s' :=
    intervalIntegral.integral_congr fun t' ht' ↦
      hint_s' t ht s hs t' (by rwa [Set.uIcc_of_le hT.le] at ht')
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht s hs t' ht'
    exact (hc.1 t s t' ht'.1).congr fun s' hs' ↦
      h4_eq t ht s hs t' ht' (by
        rw [Set.uIcc_of_le ht'.1]
        exact Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le ht'.1] at hs'))
  · intro t ht s hs
    exact (hc.2.1 t s).congr fun t' ht' ↦
      hint_s' t ht s hs t' (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hT.le] at ht'))
  · intro t ht
    exact (hc.2.2.1 t ht.1).congr fun s hs ↦
      hint_t' t ht s (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le ht.1] at hs))
  · refine hc.2.2.2.congr fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc (0 : ℝ) T :=
      Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hT.le] at ht)
    exact intervalIntegral.integral_congr fun s hs ↦
      hint_t' t ht_icc s (by rwa [Set.uIcc_of_le ht_icc.1] at hs)

private lemma quadII_add {T : ℝ} (hT : 0 ≤ T) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : QuadII T F) (hG : QuadII T G) :
    QuadII T (fun t s t' s' ↦ F t s t' s' + G t s t' s') ∧
      (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        (F t s t' s' + G t s t' s')) =
        (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          F t s t' s') +
        (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          G t s t' s') := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ t' ∈ Set.Icc (0 : ℝ) T,
      IntervalIntegrable (fun s' ↦ F t s t' s' + G t s t' s') volume 0 t' := fun t ht s hs t' ht' ↦
    (hF.1 t ht s hs t' ht').add (hG.1 t ht s hs t' ht')
  have h2_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ t' ∈ Set.Icc (0 : ℝ) T,
      (∫ s' in (0 : ℝ)..t', (F t s t' s' + G t s t' s')) =
        (∫ s' in (0 : ℝ)..t', F t s t' s') + (∫ s' in (0 : ℝ)..t', G t s t' s') :=
    fun t ht s hs t' ht' ↦
      intervalIntegral.integral_add (hF.1 t ht s hs t' ht') (hG.1 t ht s hs t' ht')
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IntervalIntegrable (fun t' ↦ ∫ s' in (0 : ℝ)..t', (F t s t' s' + G t s t' s')) volume 0 T :=
    fun t ht s hs ↦ ((hF.2.1 t ht s hs).add (hG.2.1 t ht s hs)).congr
      fun t' ht' ↦ (h2_eq t ht s hs t'
        (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hT] at ht'))).symm
  have h3_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
      (∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', (F t s t' s' + G t s t' s')) =
        (∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', F t s t' s') +
          (∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', G t s t' s') := by
    intro t ht s hs
    rw [intervalIntegral.integral_congr fun t' ht' ↦
      h2_eq t ht s hs t' (by rwa [Set.uIcc_of_le hT] at ht')]
    exact intervalIntegral.integral_add (hF.2.1 t ht s hs) (hG.2.1 t ht s hs)
  have h3 : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IntervalIntegrable
        (fun s ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', (F t s t' s' + G t s t' s'))
        volume 0 t := fun t ht ↦
    ((hF.2.2.1 t ht).add (hG.2.2.1 t ht)).congr
      fun s hs ↦ (h3_eq t ht s (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le ht.1] at hs))).symm
  have h4_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', (F t s t' s' + G t s t' s')) =
        (∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', F t s t' s') +
          (∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', G t s t' s') := by
    intro t ht
    rw [intervalIntegral.integral_congr fun s hs ↦
      h3_eq t ht s (by rwa [Set.uIcc_of_le ht.1] at hs)]
    exact intervalIntegral.integral_add (hF.2.2.1 t ht) (hG.2.2.1 t ht)
  have h4 : IntervalIntegrable
      (fun t ↦ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        (F t s t' s' + G t s t' s')) volume 0 T :=
    (hF.2.2.2.add hG.2.2.2).congr
      fun t ht ↦ (h4_eq t (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hT] at ht))).symm
  refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
  rw [intervalIntegral.integral_congr fun t ht ↦ h4_eq t (by rwa [Set.uIcc_of_le hT] at ht)]
  exact intervalIntegral.integral_add hF.2.2.2 hG.2.2.2

private lemma quadII_sub {T : ℝ} (hT : 0 ≤ T) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : QuadII T F) (hG : QuadII T G) :
    QuadII T (fun t s t' s' ↦ F t s t' s' - G t s t' s') := by
  have h1 : ∀ t s t' : ℝ,
      -(∫ s' in (0 : ℝ)..t', G t s t' s') = ∫ s' in (0 : ℝ)..t', -G t s t' s' := fun t s t' ↦
    intervalIntegral.integral_neg.symm
  have h2 : ∀ t s : ℝ,
      -(∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', G t s t' s') =
        ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', -G t s t' s' := fun t s ↦ by
    simp_rw [← h1]; exact intervalIntegral.integral_neg.symm
  have h3 : ∀ t : ℝ,
      -(∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', G t s t' s') =
        ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', -G t s t' s' := fun t ↦ by
    simp_rw [← h2]; exact intervalIntegral.integral_neg.symm
  have hneg : QuadII T (fun t s t' s' ↦ -G t s t' s') := by
    refine ⟨fun t ht s hs t' ht' ↦ (hG.1 t ht s hs t' ht').neg, ?_, ?_, ?_⟩
    · intro t ht s hs
      exact ((hG.2.1 t ht s hs).neg).congr fun t' _ ↦ h1 t s t'
    · intro t ht
      exact ((hG.2.2.1 t ht).neg).congr fun s _ ↦ h2 t s
    · exact (hG.2.2.2.neg).congr fun t _ ↦ h3 t
  simpa only [sub_eq_add_neg] using (quadII_add hT hF hneg).1

/-- Double-simplex Wick asymptotics on $(0, T]^4$ with exponential remainder decay. -/
theorem einstein_double_simplex_wick_limit {w cR cS : ℝ → ℝ}
    {M_w C_R C_S C_κ κR κS κ_rem : ℝ}
    (hMw : 0 ≤ M_w) (hCR : 0 ≤ C_R) (hCS : 0 ≤ C_S) (hCκ : 0 ≤ C_κ)
    (hκR : 0 < κR) (hκS : 0 < κS) (hκ_rem : 0 < κ_rem)
    (hw_meas : Measurable w) (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    (hw_cont : ContinuousOn w (Set.Icc 0 1))
    (hcR_meas : Measurable cR) (hcS_meas : Measurable cS)
    (hcR_bd : ∀ u ≥ 0, |cR u| ≤ C_R * Real.exp (-κR * u))
    (hcS_bd : ∀ u ≥ 0, |cS u| ≤ C_S * Real.exp (-κS * u))
    (cov4 : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hcov4_bd : ∀ t s t' s' : ℝ, 0 ≤ s → s ≤ t → 0 ≤ s' → s' ≤ t' →
      |cov4 t s t' s' - cR (|t - t'|) * cS (|s - s'|)| ≤
        C_κ * Real.exp (-κ_rem * (max (max t t') (max s s') - min (min t t') (min s s'))))
    (hint4_cov : ∀ T : ℝ, 0 < T → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∀ t' ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable (fun s' ↦
        w ((t - s) / T) * w ((t' - s') / T) * cov4 t s t' s') volume 0 t')
    (hint3_cov : ∀ T : ℝ, 0 < T → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IntervalIntegrable (fun t' ↦ ∫ s' in (0 : ℝ)..t',
        w ((t - s) / T) * w ((t' - s') / T) * cov4 t s t' s') volume 0 T)
    (hint2_cov : ∀ T : ℝ, 0 < T → ∀ t ∈ Set.Icc (0 : ℝ) T,
      IntervalIntegrable (fun s ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        w ((t - s) / T) * w ((t' - s') / T) * cov4 t s t' s') volume 0 t)
    (hint1_cov : ∀ T : ℝ, 0 < T →
      IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        w ((t - s) / T) * w ((t' - s') / T) * cov4 t s t' s') volume 0 T) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          w ((t - s) / T) * w ((t' - s') / T) * cov4 t s t' s')
      atTop
      (𝓝 (4 * (∫ u in (0 : ℝ)..1, (1 - u) * w u ^ 2) *
        (∫ u in Set.Ioi (0 : ℝ), cR u) * (∫ u in Set.Ioi (0 : ℝ), cS u))) := by
  have hcR_int : IntegrableOn cR (Set.Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 hκR).const_mul C_R).mono'
      hcR_meas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦ by
        rw [Real.norm_eq_abs]
        simpa only [neg_mul] using hcR_bd u hu.le)
  have hcS_int : IntegrableOn cS (Set.Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 hκS).const_mul C_S).mono'
      hcS_meas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦ by
        rw [Real.norm_eq_abs]
        simpa only [neg_mul] using hcS_bd u hu.le)
  have hmain := einstein_wick_main_term_limit hcR_int hcS_int hMw hw_meas hw_bdd hw_cont
  let g_main (t s t' s' : ℝ) : ℝ := cR (|t - t'|) * cS (|s - s'|)
  have hm_main : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ g_main p.1.1 p.1.2 p.2.1 p.2.2) :=
    (hcR_meas.comp (continuous_abs.comp (continuous_fst.fst.sub continuous_snd.fst)).measurable).mul
      (hcS_meas.comp (continuous_abs.comp (continuous_fst.snd.sub continuous_snd.snd)).measurable)
  have hb_main (t s t' s' : ℝ) : |g_main t s t' s'| ≤ C_R * C_S := by
    have hr := (hcR_bd |t - t'| (abs_nonneg _)).trans
      (mul_le_of_le_one_right hCR (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t - t')])))
    have hs := (hcS_bd |s - s'| (abs_nonneg _)).trans
      (mul_le_of_le_one_right hCS (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (s - s')])))
    dsimp only [g_main]; rw [abs_mul]; exact mul_le_mul hr hs (abs_nonneg _) hCR
  have hQ_main (T : ℝ) (hT : 0 < T) :
      QuadII T (fun t s t' s' ↦ w ((t - s) / T) * w ((t' - s') / T) * g_main t s t' s') :=
    quadII_of_clipped hMw (mul_nonneg hCR hCS) hw_meas hw_bdd g_main hm_main hb_main hT
  have hQ_cov (T : ℝ) (hT : 0 < T) :
      QuadII T (fun t s t' s' ↦ w ((t - s) / T) * w ((t' - s') / T) * cov4 t s t' s') :=
    ⟨hint4_cov T hT, hint3_cov T hT, hint2_cov T hT, hint1_cov T hT⟩
  let lam_rem : ℝ := κ_rem / 3
  have hlam_rem : 0 < lam_rem := by dsimp [lam_rem]; positivity
  let F_rem (T t s t' s' : ℝ) : ℝ :=
    w ((t - s) / T) * w ((t' - s') / T) * (cov4 t s t' s' - g_main t s t' s')
  have hQ_rem (T : ℝ) (hT : 0 < T) : QuadII T (F_rem T) := by
    simpa only [F_rem, mul_sub] using quadII_sub hT.le (hQ_cov T hT) (hQ_main T hT)
  have hrem_lim : Tendsto (fun T : ℝ ↦
      T⁻¹ * T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        F_rem T t s t' s') atTop (𝓝 0) := by
    refine double_simplex_exp_bound_tendsto_zero (C₀ := M_w ^ 2 * C_κ) (lam := lam_rem)
      (by positivity) hlam_rem ?_
      (fun T hT t ht s hs t' ht' ↦ (hQ_rem T hT).1 t ht s hs t' ht')
      (fun T hT t ht s hs ↦ (hQ_rem T hT).2.1 t ht s hs)
      (fun T hT t ht ↦ (hQ_rem T hT).2.2.1 t ht)
      (fun T hT ↦ (hQ_rem T hT).2.2.2)
    intro T hT t ht s hs t' ht' s' hs'
    have hw1 : |w ((t - s) / T)| ≤ M_w := hw_bdd _
      ⟨div_nonneg (sub_nonneg.mpr hs.2) hT.le, (div_le_one hT).mpr (by linarith [hs.1, ht.2])⟩
    have hw2 : |w ((t' - s') / T)| ≤ M_w := hw_bdd _
      ⟨div_nonneg (sub_nonneg.mpr hs'.2) hT.le, (div_le_one hT).mpr (by linarith [hs'.1, ht'.2])⟩
    let U : ℝ := max (max t t') (max s s')
    let L : ℝ := min (min t t') (min s s')
    have ht_le : t ≤ U := (le_max_left t t').trans (le_max_left _ _)
    have ht'_le : t' ≤ U := (le_max_right t t').trans (le_max_left _ _)
    have hs_ge : L ≤ s := (min_le_right _ _).trans (min_le_left s s')
    have hs'_ge : L ≤ s' := (min_le_right _ _).trans (min_le_right s s')
    have ht_ge : L ≤ t := (min_le_left (min t t') (min s s')).trans (min_le_left t t')
    have ht'_ge : L ≤ t' := (min_le_left (min t t') (min s s')).trans (min_le_right t t')
    have hgap1 : |t - t'| ≤ U - L := by
      rw [abs_sub_le_iff]; constructor <;> linarith
    have hgap2 : t - s ≤ U - L := by linarith
    have hgap3 : t' - s' ≤ U - L := by linarith
    have hexp_gap : Real.exp (-κ_rem * (U - L)) ≤
        Real.exp (-lam_rem * |t - t'|) * Real.exp (-lam_rem * (t - s)) *
          Real.exp (-lam_rem * (t' - s')) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsum : |t - t'| + (t - s) + (t' - s') ≤ 3 * (U - L) := by linarith
      have hprod_le : lam_rem * (|t - t'| + (t - s) + (t' - s')) ≤ lam_rem * (3 * (U - L)) :=
        mul_le_mul_of_nonneg_left hsum hlam_rem.le
      have h3 : lam_rem * (3 * (U - L)) = κ_rem * (U - L) := by dsimp [lam_rem]; ring
      linarith
    dsimp only [F_rem, g_main]
    rw [abs_mul, abs_mul]
    calc |w ((t - s) / T)| * |w ((t' - s') / T)| *
            |cov4 t s t' s' - cR (|t - t'|) * cS (|s - s'|)|
        ≤ M_w * M_w * (C_κ * Real.exp (-κ_rem * (U - L))) := by
          exact mul_le_mul (mul_le_mul hw1 hw2 (abs_nonneg _) hMw)
            (hcov4_bd t s t' s' hs.1 hs.2 hs'.1 hs'.2) (abs_nonneg _) (by positivity)
      _ = M_w ^ 2 * C_κ * Real.exp (-κ_rem * (U - L)) := by ring
      _ ≤ M_w ^ 2 * C_κ *
          (Real.exp (-lam_rem * |t - t'|) * Real.exp (-lam_rem * (t - s)) *
            Real.exp (-lam_rem * (t' - s'))) := by
          exact mul_le_mul_of_nonneg_left hexp_gap (by positivity)
  have hsum := hmain.add hrem_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have h1 := quadII_add hT.le (hQ_main T hT) (hQ_rem T hT)
  have hint := h1.2
  have hpt : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        (w ((t - s) / T) * w ((t' - s') / T) * g_main t s t' s' + F_rem T t s t' s')) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        w ((t - s) / T) * w ((t' - s') / T) * cov4 t s t' s' := by
    refine intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun s _ ↦
        intervalIntegral.integral_congr fun t' _ ↦
          intervalIntegral.integral_congr fun s' _ ↦ by
      dsimp only [F_rem, g_main]; ring
  rw [hpt] at hint
  rw [← mul_add]
  have hmain_rew : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
      w ((t - s) / T) * w ((t' - s') / T) * cR (|t - t'|) * cS (|s - s'|)) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        w ((t - s) / T) * w ((t' - s') / T) * g_main t s t' s' := by
    refine intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun s _ ↦
        intervalIntegral.integral_congr fun t' _ ↦
          intervalIntegral.integral_congr fun s' _ ↦ by
      dsimp only [g_main]; ring
  rw [hmain_rew, ← hint]

end WickAsymptotics

/-! ### 2. Unconditional Markov-Semigroup Four-Point Connected Cumulant Bound -/

section MarkovCumulant

private lemma integral_condExp_mul_pullOut_le {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] (π : Measure S) [IsProbabilityMeasure π]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ → Ω → S) (hX_adapt : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t.toNNReal] (X t))
    (hlaw : ∀ t : ℝ, 0 ≤ t → HasLaw (X t) π P)
    (P_semi : ℝ → Kernel S S) (hP : IsMarkovSemigroup P_semi)
    (hmarkov : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → ∀ ⦃g : S → ℝ⦄, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
      P[fun ω ↦ g (X v ω) | ℱ u.toNNReal] =ᵐ[P] fun ω ↦ (P_semi (v - u)).integralOp g (X u ω))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C₀ : ℝ} (_hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C₀)
    (hsem : ∀ ⦃f : S → ℝ⦄, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∫ x, f x ∂π = 0 →
      ∀ (f_lp : zeroMeanL2 π),
        ((f_lp : Lp ℝ 2 π) : S → ℝ) =ᵐ[π] f →
        ∀ t ≥ 0, (P_semi t).integralOp f =ᵐ[π]
          ((T₀.realOperator t f_lp : zeroMeanL2 π) : Lp ℝ 2 π))
    {A : Ω → ℝ} {B : S → ℝ} {MA MB : ℝ}
    (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hA_sm : StronglyMeasurable[ℱ u.toNNReal] A) (hA_bd : ∀ ω, |A ω| ≤ MA)
    (hB_meas : Measurable B) (hB_bd : ∀ x, |B x| ≤ MB) (hB_mean : ∫ x, B x ∂π = 0) :
    |∫ ω, A ω * B (X v ω) ∂P| ≤ MA * (max 1 C₀ * MB) * Real.exp (-κ * (v - u)) := by
  have hB_meas_v : Measurable (fun ω ↦ B (X v ω)) :=
    hB_meas.comp ((hX_adapt v (hu.trans huv)).mono (ℱ.le v.toNNReal) le_rfl)
  have hB_int : Integrable (fun ω ↦ B (X v ω)) P :=
    (integrable_const MB).mono' hB_meas_v.aestronglyMeasurable
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hB_bd (X v ω)))
  have hA_meas : StronglyMeasurable[mΩ] A := hA_sm.mono (ℱ.le u.toNNReal)
  have hAB_int : Integrable (fun ω ↦ A ω * B (X v ω)) P :=
    (integrable_const (MA * MB)).mono'
      (hA_meas.aestronglyMeasurable.mul hB_meas_v.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hA_bd ω) (hB_bd (X v ω)) (abs_nonneg _) hMA)
  have hce_pull : P[fun ω ↦ A ω * B (X v ω) | ℱ u.toNNReal] =ᵐ[P]
      fun ω ↦ A ω * P[fun ω' ↦ B (X v ω') | ℱ u.toNNReal] ω :=
    condExp_mul_of_stronglyMeasurable_left hA_sm hAB_int hB_int
  have hmk := hmarkov hu huv hB_meas ⟨MB, hB_bd⟩
  have hce_eq : ∫ ω, A ω * B (X v ω) ∂P =
      ∫ ω, A ω * (P_semi (v - u)).integralOp B (X u ω) ∂P := by
    rw [← integral_condExp (ℱ.le u.toNNReal)]
    refine integral_congr_ae ?_
    filter_upwards [hce_pull, hmk] with ω h1 h2
    exact h1.trans (congrArg (A ω * ·) h2)
  have hB_memLp : MemLp B 2 π :=
    (memLp_const MB).mono' hB_meas.aestronglyMeasurable
      (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hB_bd x))
  let b_lp : zeroMeanL2 π :=
    ⟨hB_memLp.toLp B, mem_zeroMeanL2_iff.mpr
      (by rw [integral_congr_ae hB_memLp.coeFn_toLp, hB_mean])⟩
  have hb_ae : ((b_lp : Lp ℝ 2 π) : S → ℝ) =ᵐ[π] B := hB_memLp.coeFn_toLp
  have hsem_eq := hsem hB_meas ⟨MB, hB_bd⟩ hB_mean b_lp hb_ae (v - u) (sub_nonneg.mpr huv)
  have hT_bd : ‖((T₀.realOperator (v - u) b_lp : zeroMeanL2 π) : Lp ℝ 2 π)‖ ≤
      C₀ * Real.exp (-κ * (v - u)) * MB := by
    have hgr := hb.bound (v - u) (sub_nonneg.mpr huv)
    have hbn : ‖b_lp‖ ≤ MB := by
      have hsq : ‖(b_lp : Lp ℝ 2 π)‖ ^ 2 ≤ MB ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        calc ∫ x, ⟪((b_lp : Lp ℝ 2 π) : S → ℝ) x, ((b_lp : Lp ℝ 2 π) : S → ℝ) x⟫_ℝ ∂π
            = ∫ x, (B x) ^ 2 ∂π := by
              refine integral_congr_ae ?_
              filter_upwards [hb_ae] with x hx
              rw [hx, RCLike.inner_apply, conj_trivial, sq]
          _ ≤ ∫ _ : S, MB ^ 2 ∂π := by
              refine integral_mono hB_memLp.integrable_sq (integrable_const _) fun x ↦ ?_
              rw [← sq_abs (B x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hB_bd x) 2
          _ = MB ^ 2 := by simp [integral_const, probReal_univ]
      exact (abs_le_of_sq_le_sq' hsq hMB).2
    calc ‖((T₀.realOperator (v - u) b_lp : zeroMeanL2 π) : Lp ℝ 2 π)‖
        = ‖T₀.realOperator (v - u) b_lp‖ := rfl
      _ ≤ ‖T₀.realOperator (v - u)‖ * ‖b_lp‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C₀ * Real.exp (-κ * (v - u))) * MB := by
          refine mul_le_mul hgr hbn (norm_nonneg _) ?_
          exact mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_pos _).le
      _ = C₀ * Real.exp (-κ * (v - u)) * MB := by ring
  have hK_mk := hP.isMarkovKernel (sub_nonneg.mpr huv)
  have hmP : Measurable ((P_semi (v - u)).integralOp B) := Kernel.measurable_integralOp _ hB_meas
  have hl1_le : ∫ x, |(P_semi (v - u)).integralOp B x| ∂π ≤
      C₀ * Real.exp (-κ * (v - u)) * MB := by
    let t_lp : Lp ℝ 2 π := (T₀.realOperator (v - u) b_lp : zeroMeanL2 π)
    have hae_eq : (fun x ↦ |(P_semi (v - u)).integralOp B x|) =ᵐ[π]
        fun x ↦ |(t_lp : S → ℝ) x| :=
      hsem_eq.mono fun x hx ↦ congrArg abs hx
    have h1_le_2 : ∫ x, |(t_lp : S → ℝ) x| ∂π ≤ ‖t_lp‖ := by
      let one_lp : Lp ℝ 2 π := (memLp_const (p := 2) (1 : ℝ) (μ := π)).toLp (fun _ ↦ (1 : ℝ))
      let abs_fn : S → ℝ := fun x ↦ |(t_lp : S → ℝ) x|
      have habs_mem : MemLp abs_fn 2 π :=
        (Lp.memLp t_lp).abs.ae_eq (.of_forall fun _ ↦ rfl)
      let abs_t_lp : Lp ℝ 2 π := habs_mem.toLp abs_fn
      have hcs := abs_real_inner_le_norm one_lp abs_t_lp
      have h1n : ‖one_lp‖ = 1 := by
        have hsq : ‖one_lp‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hae := (memLp_const (p := 2) (1 : ℝ) (μ := π)).coeFn_toLp
          rw [integral_congr_ae (hae.mono fun x hx ↦ by rw [hx, RCLike.inner_apply, conj_trivial])]
          simp [integral_const, probReal_univ]
        nlinarith [norm_nonneg one_lp]
      have hinner : ⟪one_lp, abs_t_lp⟫_ℝ = ∫ x, |(t_lp : S → ℝ) x| ∂π := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_const (p := 2) (1 : ℝ) (μ := π)).coeFn_toLp,
          habs_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_one]
      have habs_n : ‖abs_t_lp‖ = ‖t_lp‖ := by
        have hsq : ‖abs_t_lp‖ ^ 2 = ‖t_lp‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [habs_mem.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ← sq, ← sq]
          exact sq_abs _
        nlinarith [norm_nonneg abs_t_lp, norm_nonneg t_lp]
      have h0 : |∫ x, |(t_lp : S → ℝ) x| ∂π| ≤ ‖t_lp‖ := by
        rwa [hinner, h1n, habs_n, one_mul] at hcs
      have hnn : 0 ≤ ∫ x, |(t_lp : S → ℝ) x| ∂π := integral_nonneg fun _ ↦ abs_nonneg _
      rwa [abs_of_nonneg hnn] at h0
    rw [integral_congr_ae hae_eq]
    exact h1_le_2.trans hT_bd
  have hP_int_P : Integrable (fun ω ↦ |(P_semi (v - u)).integralOp B (X u ω)|) P :=
    (integrable_const MB).mono'
      ((continuous_abs.measurable.comp hmP).comp
        ((hX_adapt u hu).mono (ℱ.le u.toNNReal) le_rfl)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact Kernel.abs_integralOp_le _ hMB hB_bd _)
  have hAP_int : Integrable (fun ω ↦ A ω * (P_semi (v - u)).integralOp B (X u ω)) P :=
    (integrable_const (MA * MB)).mono'
      (hA_meas.aestronglyMeasurable.mul
        (hmP.comp ((hX_adapt u hu).mono (ℱ.le u.toNNReal) le_rfl)).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hA_bd ω) (Kernel.abs_integralOp_le _ hMB hB_bd _) (abs_nonneg _) hMA)
  have hlhs_abs : |∫ ω, A ω * (P_semi (v - u)).integralOp B (X u ω) ∂P| ≤
      MA * ∫ ω, |(P_semi (v - u)).integralOp B (X u ω)| ∂P := by
    calc |∫ ω, A ω * (P_semi (v - u)).integralOp B (X u ω) ∂P|
        ≤ ∫ ω, |A ω * (P_semi (v - u)).integralOp B (X u ω)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, MA * |(P_semi (v - u)).integralOp B (X u ω)| ∂P := by
          refine integral_mono hAP_int.abs (hP_int_P.const_mul MA) fun ω ↦ ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA_bd ω) (abs_nonneg _)
      _ = MA * ∫ ω, |(P_semi (v - u)).integralOp B (X u ω)| ∂P := integral_const_mul _ _
  have hlaw_eq : ∫ ω, |(P_semi (v - u)).integralOp B (X u ω)| ∂P =
      ∫ x, |(P_semi (v - u)).integralOp B x| ∂π :=
    (hlaw u hu).integral_comp (f := fun x ↦ |(P_semi (v - u)).integralOp B x|)
      (continuous_abs.measurable.comp hmP).aestronglyMeasurable
  rw [hce_eq]
  calc |∫ ω, A ω * (P_semi (v - u)).integralOp B (X u ω) ∂P|
      ≤ MA * ∫ x, |(P_semi (v - u)).integralOp B x| ∂π := by rwa [hlaw_eq] at hlhs_abs
    _ ≤ MA * (C₀ * Real.exp (-κ * (v - u)) * MB) := mul_le_mul_of_nonneg_left hl1_le hMA
    _ ≤ MA * (max 1 C₀ * MB) * Real.exp (-κ * (v - u)) := by
        have hle : C₀ ≤ max 1 C₀ := le_max_right _ _
        have hexp : 0 ≤ Real.exp (-κ * (v - u)) := (Real.exp_pos _).le
        have hrhs : MA * (C₀ * Real.exp (-κ * (v - u)) * MB) ≤
            MA * (max 1 C₀ * Real.exp (-κ * (v - u)) * MB) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hexp) hMB) hMA
        linarith [hrhs]

private lemma condExp_mul_pullOut_eq {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ → Ω → S) (hX_adapt : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t.toNNReal] (X t))
    (P_semi : ℝ → Kernel S S)
    (hmarkov : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → ∀ ⦃g : S → ℝ⦄, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
      P[fun ω ↦ g (X v ω) | ℱ u.toNNReal] =ᵐ[P] fun ω ↦ (P_semi (v - u)).integralOp g (X u ω))
    {A : Ω → ℝ} {B : S → ℝ} {MA MB : ℝ} (hMA : 0 ≤ MA)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hA_sm : StronglyMeasurable[ℱ u.toNNReal] A) (hA_bd : ∀ ω, |A ω| ≤ MA)
    (hB_meas : Measurable B) (hB_bd : ∀ x, |B x| ≤ MB) :
    ∫ ω, A ω * B (X v ω) ∂P =
      ∫ ω, A ω * (P_semi (v - u)).integralOp B (X u ω) ∂P := by
  have hB_meas_v : Measurable (fun ω ↦ B (X v ω)) :=
    hB_meas.comp ((hX_adapt v (hu.trans huv)).mono (ℱ.le v.toNNReal) le_rfl)
  have hB_int : Integrable (fun ω ↦ B (X v ω)) P :=
    (integrable_const MB).mono' hB_meas_v.aestronglyMeasurable
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hB_bd (X v ω)))
  have hA_meas : StronglyMeasurable[mΩ] A := hA_sm.mono (ℱ.le u.toNNReal)
  have hAB_int : Integrable (fun ω ↦ A ω * B (X v ω)) P :=
    (integrable_const (MA * MB)).mono'
      (hA_meas.aestronglyMeasurable.mul hB_meas_v.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hA_bd ω) (hB_bd (X v ω)) (abs_nonneg _) hMA)
  have hce_pull : P[fun ω ↦ A ω * B (X v ω) | ℱ u.toNNReal] =ᵐ[P]
      fun ω ↦ A ω * P[fun ω' ↦ B (X v ω') | ℱ u.toNNReal] ω :=
    condExp_mul_of_stronglyMeasurable_left hA_sm hAB_int hB_int
  have hmk := hmarkov hu huv hB_meas ⟨MB, hB_bd⟩
  rw [← integral_condExp (ℱ.le u.toNNReal)]
  refine integral_congr_ae ?_
  filter_upwards [hce_pull, hmk] with ω h1 h2
  exact h1.trans (congrArg (A ω * ·) h2)

private lemma integral_backward_gap01_le {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] (π : Measure S) [IsProbabilityMeasure π]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ → Ω → S) (hX_adapt : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t.toNNReal] (X t))
    (hlaw : ∀ t : ℝ, 0 ≤ t → HasLaw (X t) π P)
    (P_semi : ℝ → Kernel S S) (hP : IsMarkovSemigroup P_semi)
    (hmarkov : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → ∀ ⦃g : S → ℝ⦄, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
      P[fun ω ↦ g (X v ω) | ℱ u.toNNReal] =ᵐ[P] fun ω ↦ (P_semi (v - u)).integralOp g (X u ω))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C₀ : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C₀)
    (hsem : ∀ ⦃f : S → ℝ⦄, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∫ x, f x ∂π = 0 →
      ∀ (f_lp : zeroMeanL2 π),
        ((f_lp : Lp ℝ 2 π) : S → ℝ) =ᵐ[π] f →
        ∀ t ≥ 0, (P_semi t).integralOp f =ᵐ[π]
          ((T₀.realOperator t f_lp : zeroMeanL2 π) : Lp ℝ 2 π))
    (u₀ u₁ u₂ u₃ : ℝ) (hu0 : 0 ≤ u₀) (h01 : u₀ ≤ u₁) (h12 : u₁ ≤ u₂) (h23 : u₂ ≤ u₃)
    (f₀ f₁ f₂ f₃ : S → ℝ) {M₀ M₁ M₂ M₃ : ℝ}
    (hM0 : 0 ≤ M₀) (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hM3 : 0 ≤ M₃)
    (hm0 : Measurable f₀) (hm1 : Measurable f₁) (hm2 : Measurable f₂) (hm3 : Measurable f₃)
    (hb0 : ∀ x, |f₀ x| ≤ M₀) (hb1 : ∀ x, |f₁ x| ≤ M₁)
    (hb2 : ∀ x, |f₂ x| ≤ M₂) (hb3 : ∀ x, |f₃ x| ≤ M₃)
    (hmean0 : ∫ x, f₀ x ∂π = 0) :
    |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P| ≤
      2 * M₀ * (max 1 C₀ * (M₁ * M₂ * M₃)) * Real.exp (-κ * (u₁ - u₀)) := by
  have hu1 : 0 ≤ u₁ := hu0.trans h01
  have hu2 : 0 ≤ u₂ := hu1.trans h12
  have hK1 := hP.isMarkovKernel (sub_nonneg.mpr h23)
  have hK2 := hP.isMarkovKernel (sub_nonneg.mpr h12)
  have hK3 := hP.isMarkovKernel (sub_nonneg.mpr h01)
  let g₂ (x : S) : ℝ := f₂ x * (P_semi (u₃ - u₂)).integralOp f₃ x
  have hg2_m : Measurable g₂ := hm2.mul (Kernel.measurable_integralOp _ hm3)
  have hg2_bd (x : S) : |g₂ x| ≤ M₂ * M₃ := by
    dsimp only [g₂]; rw [abs_mul]
    exact mul_le_mul (hb2 x) (Kernel.abs_integralOp_le _ hM3 hb3 x) (abs_nonneg _) hM2
  let g₁ (x : S) : ℝ := f₁ x * (P_semi (u₂ - u₁)).integralOp g₂ x
  have hg1_m : Measurable g₁ := hm1.mul (Kernel.measurable_integralOp _ hg2_m)
  have hg1_bd (x : S) : |g₁ x| ≤ M₁ * (M₂ * M₃) := by
    dsimp only [g₁]; rw [abs_mul]
    exact mul_le_mul (hb1 x) (Kernel.abs_integralOp_le _ (mul_nonneg hM2 hM3) hg2_bd x)
      (abs_nonneg _) hM1
  have hstep23 : ∫ ω, (f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω)) * f₃ (X u₃ ω) ∂P =
      ∫ ω, (f₀ (X u₀ ω) * f₁ (X u₁ ω)) * g₂ (X u₂ ω) ∂P := by
    have hsm0 : StronglyMeasurable[ℱ u₂.toNNReal] (fun ω ↦ f₀ (X u₀ ω)) :=
      (hm0.comp ((hX_adapt u₀ hu0).mono (ℱ.mono (Real.toNNReal_le_toNNReal (h01.trans h12)))
        le_rfl)).stronglyMeasurable
    have hsm1 : StronglyMeasurable[ℱ u₂.toNNReal] (fun ω ↦ f₁ (X u₁ ω)) :=
      (hm1.comp ((hX_adapt u₁ hu1).mono (ℱ.mono (Real.toNNReal_le_toNNReal h12))
        le_rfl)).stronglyMeasurable
    have hsm2 : StronglyMeasurable[ℱ u₂.toNNReal] (fun ω ↦ f₂ (X u₂ ω)) :=
      (hm2.comp (hX_adapt u₂ hu2)).stronglyMeasurable
    have hbd012 : ∀ ω, |f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω)| ≤ M₀ * M₁ * M₂ := fun ω ↦ by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hb0 _) (hb1 _) (abs_nonneg _) hM0) (hb2 _)
        (abs_nonneg _) (mul_nonneg hM0 hM1)
    have hce := condExp_mul_pullOut_eq P ℱ X hX_adapt P_semi hmarkov
      (mul_nonneg (mul_nonneg hM0 hM1) hM2) u₂ u₃ hu2 h23
      ((hsm0.mul hsm1).mul hsm2) hbd012 hm3 hb3
    have hpt1 : (fun ω ↦ (f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω)) * f₃ (X u₃ ω)) =
        fun ω ↦ ((fun ω' ↦ f₀ (X u₀ ω')) * (fun ω' ↦ f₁ (X u₁ ω')) *
          (fun ω' ↦ f₂ (X u₂ ω'))) ω * f₃ (X u₃ ω) := funext fun ω ↦ rfl
    have hpt2 : (fun ω ↦ (f₀ (X u₀ ω) * f₁ (X u₁ ω)) * g₂ (X u₂ ω)) =
        fun ω ↦ ((fun ω' ↦ f₀ (X u₀ ω')) * (fun ω' ↦ f₁ (X u₁ ω')) *
          (fun ω' ↦ f₂ (X u₂ ω'))) ω * (P_semi (u₃ - u₂)).integralOp f₃ (X u₂ ω) :=
      funext fun ω ↦ by dsimp only [g₂, Pi.mul_apply]; ring
    rw [hpt1, hpt2]; exact hce
  have hstep12 : ∫ ω, (f₀ (X u₀ ω) * f₁ (X u₁ ω)) * g₂ (X u₂ ω) ∂P =
      ∫ ω, f₀ (X u₀ ω) * g₁ (X u₁ ω) ∂P := by
    have hsm0 : StronglyMeasurable[ℱ u₁.toNNReal] (fun ω ↦ f₀ (X u₀ ω)) :=
      (hm0.comp ((hX_adapt u₀ hu0).mono (ℱ.mono (Real.toNNReal_le_toNNReal h01))
        le_rfl)).stronglyMeasurable
    have hsm1 : StronglyMeasurable[ℱ u₁.toNNReal] (fun ω ↦ f₁ (X u₁ ω)) :=
      (hm1.comp (hX_adapt u₁ hu1)).stronglyMeasurable
    have hbd01 : ∀ ω, |f₀ (X u₀ ω) * f₁ (X u₁ ω)| ≤ M₀ * M₁ := fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hb0 _) (hb1 _) (abs_nonneg _) hM0
    have hce := condExp_mul_pullOut_eq P ℱ X hX_adapt P_semi hmarkov (mul_nonneg hM0 hM1)
      u₁ u₂ hu1 h12 (hsm0.mul hsm1) hbd01 hg2_m hg2_bd
    have hpt1 : (fun ω ↦ (f₀ (X u₀ ω) * f₁ (X u₁ ω)) * g₂ (X u₂ ω)) =
        fun ω ↦ ((fun ω' ↦ f₀ (X u₀ ω')) * (fun ω' ↦ f₁ (X u₁ ω'))) ω * g₂ (X u₂ ω) :=
      funext fun ω ↦ rfl
    have hpt2 : (fun ω ↦ f₀ (X u₀ ω) * g₁ (X u₁ ω)) =
        fun ω ↦ ((fun ω' ↦ f₀ (X u₀ ω')) * (fun ω' ↦ f₁ (X u₁ ω'))) ω *
          (P_semi (u₂ - u₁)).integralOp g₂ (X u₁ ω) :=
      funext fun ω ↦ by dsimp only [g₁, Pi.mul_apply]; ring
    rw [hpt1, hpt2]; exact hce
  have hstep01 : ∫ ω, f₀ (X u₀ ω) * g₁ (X u₁ ω) ∂P =
      ∫ x, f₀ x * (P_semi (u₁ - u₀)).integralOp g₁ x ∂π := by
    have hsm0 : StronglyMeasurable[ℱ u₀.toNNReal] (fun ω ↦ f₀ (X u₀ ω)) :=
      (hm0.comp (hX_adapt u₀ hu0)).stronglyMeasurable
    have hce := condExp_mul_pullOut_eq P ℱ X hX_adapt P_semi hmarkov hM0
      u₀ u₁ hu0 h01 hsm0 (fun ω ↦ hb0 (X u₀ ω)) hg1_m hg1_bd
    have hmP : Measurable (fun x ↦ f₀ x * (P_semi (u₁ - u₀)).integralOp g₁ x) :=
      hm0.mul (Kernel.measurable_integralOp _ hg1_m)
    exact hce.trans ((hlaw u₀ hu0).integral_comp hmP.aestronglyMeasurable)
  let m1 : ℝ := ∫ x, g₁ x ∂π
  let g₁_c : S → ℝ := fun x ↦ g₁ x - m1
  have hm1_bd : |m1| ≤ M₁ * (M₂ * M₃) := by
    have h_int : Integrable g₁ π :=
      (integrable_const (M₁ * (M₂ * M₃))).mono' hg1_m.aestronglyMeasurable
        (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hg1_bd x))
    calc |∫ x, g₁ x ∂π| ≤ ∫ x, |g₁ x| ∂π := abs_integral_le_integral_abs
      _ ≤ ∫ _ : S, M₁ * (M₂ * M₃) ∂π := integral_mono h_int.abs (integrable_const _) hg1_bd
      _ = M₁ * (M₂ * M₃) := by simp [integral_const, probReal_univ]
  have hg1c_m : Measurable g₁_c := hg1_m.sub measurable_const
  have hg1c_bd (x : S) : |g₁_c x| ≤ 2 * (M₁ * (M₂ * M₃)) := by
    calc |g₁ x - m1| ≤ |g₁ x| + |m1| := abs_sub _ _
      _ ≤ M₁ * (M₂ * M₃) + M₁ * (M₂ * M₃) := add_le_add (hg1_bd x) hm1_bd
      _ = 2 * (M₁ * (M₂ * M₃)) := by ring
  have hg1c_mean : ∫ x, g₁_c x ∂π = 0 := by
    have h_int : Integrable g₁ π :=
      (integrable_const (M₁ * (M₂ * M₃))).mono' hg1_m.aestronglyMeasurable
        (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hg1_bd x))
    dsimp only [g₁_c]
    rw [integral_sub h_int (integrable_const m1)]
    simp [m1, integral_const, probReal_univ]
  have hsplit_g1 : ∫ x, f₀ x * (P_semi (u₁ - u₀)).integralOp g₁ x ∂π =
      ∫ x, f₀ x * (P_semi (u₁ - u₀)).integralOp g₁_c x ∂π := by
    have hker_sub (x : S) : (P_semi (u₁ - u₀)).integralOp g₁ x =
        (P_semi (u₁ - u₀)).integralOp g₁_c x + m1 := by
      have h_int1 : Integrable g₁_c ((P_semi (u₁ - u₀)) x) :=
        (integrable_const _).mono' hg1c_m.aestronglyMeasurable
          (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hg1c_bd y))
      have h_intc : Integrable (fun _ : S ↦ m1) ((P_semi (u₁ - u₀)) x) := integrable_const _
      rw [Kernel.integralOp_apply, Kernel.integralOp_apply]
      have hpt : (fun y ↦ g₁ y) = fun y ↦ g₁_c y + m1 := funext fun y ↦ by dsimp [g₁_c]; ring
      rw [hpt, integral_add h_int1 h_intc, integral_const, probReal_univ, one_smul]
    have hfun : (fun x ↦ f₀ x * (P_semi (u₁ - u₀)).integralOp g₁ x) =
        fun x ↦ f₀ x * (P_semi (u₁ - u₀)).integralOp g₁_c x + m1 * f₀ x := by
      ext x; rw [hker_sub x]; ring
    have hf0_int : Integrable f₀ π :=
      (integrable_const M₀).mono' hm0.aestronglyMeasurable
        (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hb0 x))
    have hfc_int : Integrable (fun x ↦ f₀ x * (P_semi (u₁ - u₀)).integralOp g₁_c x) π :=
      (integrable_const (M₀ * (2 * (M₁ * (M₂ * M₃))))).mono'
        (hm0.aestronglyMeasurable.mul (Kernel.measurable_integralOp _ hg1c_m).aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb0 x) (Kernel.abs_integralOp_le _ (by positivity) hg1c_bd x)
            (abs_nonneg _) hM0)
    rw [hfun, integral_add hfc_int (hf0_int.const_mul m1), integral_const_mul, hmean0, mul_zero,
      add_zero]
  have hpull := integral_condExp_mul_pullOut_le π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb
    hsem hM0 (mul_nonneg zero_le_two (mul_nonneg hM1 (mul_nonneg hM2 hM3)))
    u₀ u₁ hu0 h01 (hm0.comp (hX_adapt u₀ hu0)).stronglyMeasurable (fun ω ↦ hb0 (X u₀ ω))
    hg1c_m hg1c_bd hg1c_mean
  have hpull_eq : ∫ ω, f₀ (X u₀ ω) * g₁_c (X u₁ ω) ∂P =
      ∫ x, f₀ x * (P_semi (u₁ - u₀)).integralOp g₁_c x ∂π := by
    have hsm0 : StronglyMeasurable[ℱ u₀.toNNReal] (fun ω ↦ f₀ (X u₀ ω)) :=
      (hm0.comp (hX_adapt u₀ hu0)).stronglyMeasurable
    have hce := condExp_mul_pullOut_eq P ℱ X hX_adapt P_semi hmarkov hM0
      u₀ u₁ hu0 h01 hsm0 (fun ω ↦ hb0 (X u₀ ω)) hg1c_m hg1c_bd
    have hmP : Measurable (fun x ↦ f₀ x * (P_semi (u₁ - u₀)).integralOp g₁_c x) :=
      hm0.mul (Kernel.measurable_integralOp _ hg1c_m)
    exact hce.trans ((hlaw u₀ hu0).integral_comp hmP.aestronglyMeasurable)
  rw [hstep23, hstep12, hstep01, hsplit_g1, ← hpull_eq]
  calc |∫ ω, f₀ (X u₀ ω) * g₁_c (X u₁ ω) ∂P|
      ≤ M₀ * (max 1 C₀ * (2 * (M₁ * (M₂ * M₃)))) * Real.exp (-κ * (u₁ - u₀)) := hpull
    _ = 2 * M₀ * (max 1 C₀ * (M₁ * M₂ * M₃)) * Real.exp (-κ * (u₁ - u₀)) := by ring

private lemma integral_quad_sorted_gap_bound {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] (π : Measure S) [IsProbabilityMeasure π]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ → Ω → S) (hX_adapt : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t.toNNReal] (X t))
    (hlaw : ∀ t : ℝ, 0 ≤ t → HasLaw (X t) π P)
    (P_semi : ℝ → Kernel S S) (hP : IsMarkovSemigroup P_semi)
    (hmarkov : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → ∀ ⦃g : S → ℝ⦄, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
      P[fun ω ↦ g (X v ω) | ℱ u.toNNReal] =ᵐ[P] fun ω ↦ (P_semi (v - u)).integralOp g (X u ω))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C₀ : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C₀)
    (hsem : ∀ ⦃f : S → ℝ⦄, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∫ x, f x ∂π = 0 →
      ∀ (f_lp : zeroMeanL2 π),
        ((f_lp : Lp ℝ 2 π) : S → ℝ) =ᵐ[π] f →
        ∀ t ≥ 0, (P_semi t).integralOp f =ᵐ[π]
          ((T₀.realOperator t f_lp : zeroMeanL2 π) : Lp ℝ 2 π))
    (u₀ u₁ u₂ u₃ : ℝ) (hu0 : 0 ≤ u₀) (h01 : u₀ ≤ u₁) (h12 : u₁ ≤ u₂) (h23 : u₂ ≤ u₃)
    (f₀ f₁ f₂ f₃ : S → ℝ) {M₀ M₁ M₂ M₃ : ℝ}
    (hM0 : 0 ≤ M₀) (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hM3 : 0 ≤ M₃)
    (hm0 : Measurable f₀) (hm1 : Measurable f₁) (hm2 : Measurable f₂) (hm3 : Measurable f₃)
    (hb0 : ∀ x, |f₀ x| ≤ M₀) (hb1 : ∀ x, |f₁ x| ≤ M₁)
    (hb2 : ∀ x, |f₂ x| ≤ M₂) (hb3 : ∀ x, |f₃ x| ≤ M₃)
    (hmean0 : ∫ x, f₀ x ∂π = 0) (hmean1 : ∫ x, f₁ x ∂π = 0)
    (hmean3 : ∫ x, f₃ x ∂π = 0) :
    |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P -
      (∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) ∂P) * (∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P)| ≤
      4 * (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) := by
  have hu1 : 0 ≤ u₁ := hu0.trans h01
  have hu2 : 0 ≤ u₂ := hu1.trans h12
  have hu3 : 0 ≤ u₃ := hu2.trans h23
  have hmX_amb (t : ℝ) (ht : 0 ≤ t) : Measurable (X t) :=
    (hX_adapt t ht).mono (ℱ.le t.toNNReal) le_rfl
  have hC1 : 1 ≤ max 1 C₀ := le_max_left _ _
  have hC1_sq : 1 ≤ (max 1 C₀) ^ 2 := by nlinarith
  have hMprod_nn : 0 ≤ M₀ * M₁ * M₂ * M₃ := mul_nonneg (mul_nonneg (mul_nonneg hM0 hM1) hM2) hM3
  have htwo01 : |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) ∂P| ≤
      M₀ * (max 1 C₀ * M₁) * Real.exp (-κ * (u₁ - u₀)) :=
    integral_condExp_mul_pullOut_le π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb hsem
      hM0 hM1 u₀ u₁ hu0 h01 (hm0.comp (hX_adapt u₀ hu0)).stronglyMeasurable
      (fun ω ↦ hb0 (X u₀ ω)) hm1 hb1 hmean1
  have htwo23 : |∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P| ≤
      M₂ * (max 1 C₀ * M₃) * Real.exp (-κ * (u₃ - u₂)) :=
    integral_condExp_mul_pullOut_le π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb hsem
      hM2 hM3 u₂ u₃ hu2 h23 (hm2.comp (hX_adapt u₂ hu2)).stronglyMeasurable
      (fun ω ↦ hb2 (X u₂ ω)) hm3 hb3 hmean3
  have hprod_01_23 : |(∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) ∂P) *
      (∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P)| ≤
      (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) *
        Real.exp (-κ * ((u₁ - u₀) + (u₃ - u₂))) := by
    rw [abs_mul]
    calc |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) ∂P| * |∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P|
        ≤ (M₀ * (max 1 C₀ * M₁) * Real.exp (-κ * (u₁ - u₀))) *
            (M₂ * (max 1 C₀ * M₃) * Real.exp (-κ * (u₃ - u₂))) :=
          mul_le_mul htwo01 htwo23 (abs_nonneg _) (by positivity)
      _ = (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) *
            (Real.exp (-κ * (u₁ - u₀)) * Real.exp (-κ * (u₃ - u₂))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hgap_or : (u₃ - u₀) / 3 ≤ u₁ - u₀ ∨ (u₃ - u₀) / 3 ≤ u₂ - u₁ ∨ (u₃ - u₀) / 3 ≤ u₃ - u₂ := by
    by_contra h
    push Not at h
    linarith
  have hexp_le_gap {d : ℝ} (hd : (u₃ - u₀) / 3 ≤ d) :
      Real.exp (-κ * d) ≤ Real.exp (-(κ / 3) * (u₃ - u₀)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rcases hgap_or with hgap01 | hgap12 | hgap23
  · have hquad := integral_backward_gap01_le π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb hsem
      u₀ u₁ u₂ u₃ hu0 h01 h12 h23 f₀ f₁ f₂ f₃ hM0 hM1 hM2 hM3 hm0 hm1 hm2 hm3 hb0 hb1 hb2 hb3 hmean0
    have hexp1 := hexp_le_gap hgap01
    have hexp2 : Real.exp (-κ * ((u₁ - u₀) + (u₃ - u₂))) ≤ Real.exp (-(κ / 3) * (u₃ - u₀)) :=
      Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr h23])
    have hq' : |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P| ≤
        2 * (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) := by
      have h1 : 2 * M₀ * (max 1 C₀ * (M₁ * M₂ * M₃)) = 2 * max 1 C₀ * (M₀ * M₁ * M₂ * M₃) := by ring
      rw [h1] at hquad
      calc |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P|
          ≤ 2 * max 1 C₀ * (M₀ * M₁ * M₂ * M₃) * Real.exp (-κ * (u₁ - u₀)) := hquad
        _ ≤ 2 * (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) hMprod_nn) hexp1
              (Real.exp_pos _).le (by positivity)
    have hp' : |(∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) ∂P) *
        (∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P)| ≤
        (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) :=
      hprod_01_23.trans (mul_le_mul_of_nonneg_left hexp2 (by positivity))
    calc |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P -
            (∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) ∂P) * (∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P)|
        ≤ |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P| +
            |(∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) ∂P) * (∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P)| :=
          abs_sub _ _
      _ ≤ 2 * (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) +
            (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) :=
          add_le_add hq' hp'
      _ ≤ 4 * (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) := by
          have hnn : 0 ≤ (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) :=
            by positivity
          linarith
  · let c₂₃ : ℝ := ∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P
    let g₂ (x : S) : ℝ := f₂ x * (P_semi (u₃ - u₂)).integralOp f₃ x - c₂₃
    have hg2_m : Measurable g₂ :=
      (hm2.mul (Kernel.measurable_integralOp _ hm3)).sub measurable_const
    have hK32 := hP.isMarkovKernel (sub_nonneg.mpr h23)
    have hc23_eq : c₂₃ = ∫ x, f₂ x * (P_semi (u₃ - u₂)).integralOp f₃ x ∂π := by
      have hce := condExp_mul_pullOut_eq P ℱ X hX_adapt P_semi hmarkov hM2 u₂ u₃ hu2 h23
        (hm2.comp (hX_adapt u₂ hu2)).stronglyMeasurable (fun ω ↦ hb2 (X u₂ ω)) hm3 hb3
      exact hce.trans ((hlaw u₂ hu2).integral_comp
        (hm2.mul (Kernel.measurable_integralOp _ hm3)).aestronglyMeasurable)
    have hc23_bd : |c₂₃| ≤ M₂ * M₃ := by
      have hint : Integrable (fun ω ↦ f₂ (X u₂ ω) * f₃ (X u₃ ω)) P :=
        (integrable_const (M₂ * M₃)).mono'
          ((hm2.comp (hmX_amb u₂ hu2)).aestronglyMeasurable.mul
            (hm3.comp (hmX_amb u₃ hu3)).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb2 _) (hb3 _) (abs_nonneg _) hM2)
      calc |∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P|
          ≤ ∫ ω, |f₂ (X u₂ ω) * f₃ (X u₃ ω)| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, M₂ * M₃ ∂P := by
            refine integral_mono hint.abs (integrable_const _) fun ω ↦ ?_
            rw [abs_mul]; exact mul_le_mul (hb2 _) (hb3 _) (abs_nonneg _) hM2
        _ = M₂ * M₃ := by simp [integral_const, probReal_univ]
    have hg2_bd (x : S) : |g₂ x| ≤ 2 * (M₂ * M₃) := by
      calc |f₂ x * (P_semi (u₃ - u₂)).integralOp f₃ x - c₂₃|
          ≤ |f₂ x * (P_semi (u₃ - u₂)).integralOp f₃ x| + |c₂₃| := abs_sub _ _
        _ ≤ M₂ * M₃ + M₂ * M₃ := by
            refine add_le_add ?_ hc23_bd
            rw [abs_mul]
            exact mul_le_mul (hb2 x) (Kernel.abs_integralOp_le _ hM3 hb3 x) (abs_nonneg _) hM2
        _ = 2 * (M₂ * M₃) := by ring
    have hg2_mean : ∫ x, g₂ x ∂π = 0 := by
      have hint : Integrable (fun x ↦ f₂ x * (P_semi (u₃ - u₂)).integralOp f₃ x) π :=
        (integrable_const (M₂ * M₃)).mono'
          (hm2.mul (Kernel.measurable_integralOp _ hm3)).aestronglyMeasurable
          (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hb2 x) (Kernel.abs_integralOp_le _ hM3 hb3 x) (abs_nonneg _) hM2)
      dsimp only [g₂]
      rw [integral_sub hint (integrable_const c₂₃), ← hc23_eq]
      simp [integral_const, probReal_univ]
    have hsm0 : StronglyMeasurable[ℱ u₂.toNNReal] (fun ω ↦ f₀ (X u₀ ω)) :=
      (hm0.comp ((hX_adapt u₀ hu0).mono (ℱ.mono (Real.toNNReal_le_toNNReal (h01.trans h12)))
        le_rfl)).stronglyMeasurable
    have hsm1 : StronglyMeasurable[ℱ u₂.toNNReal] (fun ω ↦ f₁ (X u₁ ω)) :=
      (hm1.comp ((hX_adapt u₁ hu1).mono (ℱ.mono (Real.toNNReal_le_toNNReal h12))
        le_rfl)).stronglyMeasurable
    have hsm2 : StronglyMeasurable[ℱ u₂.toNNReal] (fun ω ↦ f₂ (X u₂ ω)) :=
      (hm2.comp (hX_adapt u₂ hu2)).stronglyMeasurable
    have hbd012 : ∀ ω, |f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω)| ≤ M₀ * M₁ * M₂ := fun ω ↦ by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hb0 _) (hb1 _) (abs_nonneg _) hM0) (hb2 _)
        (abs_nonneg _) (mul_nonneg hM0 hM1)
    have hstep23 := condExp_mul_pullOut_eq P ℱ X hX_adapt P_semi hmarkov
      (mul_nonneg (mul_nonneg hM0 hM1) hM2) u₂ u₃ hu2 h23 ((hsm0.mul hsm1).mul hsm2) hbd012 hm3 hb3
    have hdiff_eq : ∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P -
        (∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) ∂P) * c₂₃ =
        ∫ ω, (f₀ (X u₀ ω) * f₁ (X u₁ ω)) * g₂ (X u₂ ω) ∂P := by
      have hi1 : Integrable (fun ω ↦ f₀ (X u₀ ω) * f₁ (X u₁ ω) *
          (f₂ (X u₂ ω) * (P_semi (u₃ - u₂)).integralOp f₃ (X u₂ ω))) P :=
        (integrable_const (M₀ * M₁ * (M₂ * M₃))).mono'
          (((hm0.comp (hmX_amb u₀ hu0)).aestronglyMeasurable.mul
            (hm1.comp (hmX_amb u₁ hu1)).aestronglyMeasurable).mul
            ((hm2.mul (Kernel.measurable_integralOp _ hm3)).comp
              (hmX_amb u₂ hu2)).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hb0 _) (hb1 _) (abs_nonneg _) hM0)
              (mul_le_mul (hb2 (X u₂ ω))
                (Kernel.abs_integralOp_le (P_semi (u₃ - u₂)) hM3 hb3 (X u₂ ω))
                (abs_nonneg _) hM2)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hM0 hM1))
      have hi2 : Integrable (fun ω ↦ f₀ (X u₀ ω) * f₁ (X u₁ ω) * c₂₃) P :=
        ((integrable_const (M₀ * M₁)).mono'
          ((hm0.comp (hmX_amb u₀ hu0)).aestronglyMeasurable.mul
            (hm1.comp (hmX_amb u₁ hu1)).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            dsimp only [Pi.mul_apply, Function.comp_def]
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hb0 _) (hb1 _) (abs_nonneg _) hM0)).mul_const c₂₃
      have hsub_pt : (fun ω ↦ f₀ (X u₀ ω) * f₁ (X u₁ ω) * g₂ (X u₂ ω)) =
          fun ω ↦ f₀ (X u₀ ω) * f₁ (X u₁ ω) *
            (f₂ (X u₂ ω) * (P_semi (u₃ - u₂)).integralOp f₃ (X u₂ ω)) -
            f₀ (X u₀ ω) * f₁ (X u₁ ω) * c₂₃ := by
        ext ω; dsimp only [g₂]; ring
      rw [hsub_pt, integral_sub hi1 hi2, integral_mul_const]
      have h23' : ∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P =
          ∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) *
            (f₂ (X u₂ ω) * (P_semi (u₃ - u₂)).integralOp f₃ (X u₂ ω)) ∂P := by
        have hpt1 : (fun ω ↦ f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω)) =
            fun ω ↦ ((fun ω' ↦ f₀ (X u₀ ω')) * (fun ω' ↦ f₁ (X u₁ ω')) *
              (fun ω' ↦ f₂ (X u₂ ω'))) ω * f₃ (X u₃ ω) := funext fun ω ↦ rfl
        have hpt2 : (fun ω ↦ f₀ (X u₀ ω) * f₁ (X u₁ ω) *
              (f₂ (X u₂ ω) * (P_semi (u₃ - u₂)).integralOp f₃ (X u₂ ω))) =
            fun ω ↦ ((fun ω' ↦ f₀ (X u₀ ω')) * (fun ω' ↦ f₁ (X u₁ ω')) *
              (fun ω' ↦ f₂ (X u₂ ω'))) ω * (P_semi (u₃ - u₂)).integralOp f₃ (X u₂ ω) :=
          funext fun ω ↦ by dsimp only [Pi.mul_apply]; ring
        rw [hpt1, hpt2]; exact hstep23
      rw [h23']
    have hsm0' : StronglyMeasurable[ℱ u₁.toNNReal] (fun ω ↦ f₀ (X u₀ ω)) :=
      (hm0.comp ((hX_adapt u₀ hu0).mono (ℱ.mono (Real.toNNReal_le_toNNReal h01))
        le_rfl)).stronglyMeasurable
    have hsm1' : StronglyMeasurable[ℱ u₁.toNNReal] (fun ω ↦ f₁ (X u₁ ω)) :=
      (hm1.comp (hX_adapt u₁ hu1)).stronglyMeasurable
    have hbd01 : ∀ ω, |f₀ (X u₀ ω) * f₁ (X u₁ ω)| ≤ M₀ * M₁ := fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hb0 _) (hb1 _) (abs_nonneg _) hM0
    have hpull := integral_condExp_mul_pullOut_le π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb
      hsem (mul_nonneg hM0 hM1) (mul_nonneg zero_le_two (mul_nonneg hM2 hM3))
      u₁ u₂ hu1 h12 (hsm0'.mul hsm1') hbd01 hg2_m hg2_bd hg2_mean
    have hexp12 := hexp_le_gap hgap12
    rw [hdiff_eq]
    calc |∫ ω, (f₀ (X u₀ ω) * f₁ (X u₁ ω)) * g₂ (X u₂ ω) ∂P|
        ≤ M₀ * M₁ * (max 1 C₀ * (2 * (M₂ * M₃))) * Real.exp (-κ * (u₂ - u₁)) := hpull
      _ ≤ 2 * (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) := by
          have heq : M₀ * M₁ * (max 1 C₀ * (2 * (M₂ * M₃))) =
              2 * max 1 C₀ * (M₀ * M₁ * M₂ * M₃) := by ring
          rw [heq]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) hMprod_nn) hexp12
            (Real.exp_pos _).le (by positivity)
      _ ≤ 4 * (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) := by
          have hnn : 0 ≤ (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) :=
            by positivity
          linarith
  · have hsm0 : StronglyMeasurable[ℱ u₂.toNNReal] (fun ω ↦ f₀ (X u₀ ω)) :=
      (hm0.comp ((hX_adapt u₀ hu0).mono (ℱ.mono (Real.toNNReal_le_toNNReal (h01.trans h12)))
        le_rfl)).stronglyMeasurable
    have hsm1 : StronglyMeasurable[ℱ u₂.toNNReal] (fun ω ↦ f₁ (X u₁ ω)) :=
      (hm1.comp ((hX_adapt u₁ hu1).mono (ℱ.mono (Real.toNNReal_le_toNNReal h12))
        le_rfl)).stronglyMeasurable
    have hsm2 : StronglyMeasurable[ℱ u₂.toNNReal] (fun ω ↦ f₂ (X u₂ ω)) :=
      (hm2.comp (hX_adapt u₂ hu2)).stronglyMeasurable
    have hbd012 : ∀ ω, |f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω)| ≤ M₀ * M₁ * M₂ := fun ω ↦ by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hb0 _) (hb1 _) (abs_nonneg _) hM0) (hb2 _)
        (abs_nonneg _) (mul_nonneg hM0 hM1)
    have hquad := integral_condExp_mul_pullOut_le π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb
      hsem (mul_nonneg (mul_nonneg hM0 hM1) hM2) hM3 u₂ u₃ hu2 h23 ((hsm0.mul hsm1).mul hsm2)
      hbd012 hm3 hb3 hmean3
    have hexp1 := hexp_le_gap hgap23
    have hexp2 : Real.exp (-κ * ((u₁ - u₀) + (u₃ - u₂))) ≤ Real.exp (-(κ / 3) * (u₃ - u₀)) :=
      Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr h01])
    have hq' : |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P| ≤
        (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) := by
      have heq : M₀ * M₁ * M₂ * (max 1 C₀ * M₃) = max 1 C₀ * (M₀ * M₁ * M₂ * M₃) := by ring
      rw [heq] at hquad
      calc |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P|
          ≤ max 1 C₀ * (M₀ * M₁ * M₂ * M₃) * Real.exp (-κ * (u₃ - u₂)) := hquad
        _ ≤ (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) hMprod_nn) hexp1
              (Real.exp_pos _).le (by positivity)
    have hp' : |(∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) ∂P) *
        (∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P)| ≤
        (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) :=
      hprod_01_23.trans (mul_le_mul_of_nonneg_left hexp2 (by positivity))
    calc |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P -
            (∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) ∂P) * (∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P)|
        ≤ |∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) * f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P| +
            |(∫ ω, f₀ (X u₀ ω) * f₁ (X u₁ ω) ∂P) * (∫ ω, f₂ (X u₂ ω) * f₃ (X u₃ ω) ∂P)| :=
          abs_sub _ _
      _ ≤ 2 * (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) := by
          linarith
      _ ≤ 4 * (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) := by
          have hnn : 0 ≤ (max 1 C₀) ^ 2 * (M₀ * M₁ * M₂ * M₃) * Real.exp (-(κ / 3) * (u₃ - u₀)) :=
            by positivity
          linarith

private lemma two_pair_prod_le_sorted_gap {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] (π : Measure S) [IsProbabilityMeasure π]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ → Ω → S) (hX_adapt : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t.toNNReal] (X t))
    (hlaw : ∀ t : ℝ, 0 ≤ t → HasLaw (X t) π P)
    (P_semi : ℝ → Kernel S S) (hP : IsMarkovSemigroup P_semi)
    (hmarkov : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → ∀ ⦃g : S → ℝ⦄, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
      P[fun ω ↦ g (X v ω) | ℱ u.toNNReal] =ᵐ[P] fun ω ↦ (P_semi (v - u)).integralOp g (X u ω))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C₀ : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C₀)
    (hsem : ∀ ⦃f : S → ℝ⦄, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∫ x, f x ∂π = 0 →
      ∀ (f_lp : zeroMeanL2 π),
        ((f_lp : Lp ℝ 2 π) : S → ℝ) =ᵐ[π] f →
        ∀ t ≥ 0, (P_semi t).integralOp f =ᵐ[π]
          ((T₀.realOperator t f_lp : zeroMeanL2 π) : Lp ℝ 2 π))
    {a b c d : ℝ} (ha : 0 ≤ a) (hb_nn : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {fa fb fc fd : S → ℝ} {Ma Mb Mc Md : ℝ}
    (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc) (hMd : 0 ≤ Md)
    (hma : Measurable fa) (hmb : Measurable fb) (hmc : Measurable fc) (hmd : Measurable fd)
    (hba : ∀ x, |fa x| ≤ Ma) (hbb : ∀ x, |fb x| ≤ Mb)
    (hbc : ∀ x, |fc x| ≤ Mc) (hbd : ∀ x, |fd x| ≤ Md)
    (hmeana : ∫ x, fa x ∂π = 0) (hmeanb : ∫ x, fb x ∂π = 0)
    (hmeanc : ∫ x, fc x ∂π = 0) (hmeand : ∫ x, fd x ∂π = 0)
    {Mprod : ℝ} (hMp : Mprod = Ma * Mb * Mc * Md) :
    |(∫ ω, fa (X a ω) * fb (X b ω) ∂P) * (∫ ω, fc (X c ω) * fd (X d ω) ∂P)| ≤
      (max 1 C₀) ^ 2 * Mprod *
        Real.exp (-κ * (|a - b| + |c - d|)) := by
  have htwo {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {fu fv : S → ℝ} {Mu Mv : ℝ}
      (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv) (hmu : Measurable fu) (hmv : Measurable fv)
      (hbu : ∀ x, |fu x| ≤ Mu) (hbv : ∀ x, |fv x| ≤ Mv)
      (hmu0 : ∫ x, fu x ∂π = 0) (hmv0 : ∫ x, fv x ∂π = 0) :
      |∫ ω, fu (X u ω) * fv (X v ω) ∂P| ≤ max 1 C₀ * (Mu * Mv) * Real.exp (-κ * |u - v|) := by
    by_cases huv : u ≤ v
    · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
      have h1 := integral_condExp_mul_pullOut_le π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb
        hsem hMu hMv u v hu huv (hmu.comp (hX_adapt u hu)).stronglyMeasurable
        (fun ω ↦ hbu (X u ω)) hmv hbv hmv0
      calc |∫ ω, fu (X u ω) * fv (X v ω) ∂P|
          ≤ Mu * (max 1 C₀ * Mv) * Real.exp (-κ * (v - u)) := h1
        _ = max 1 C₀ * (Mu * Mv) * Real.exp (-κ * (v - u)) := by ring
    · have hvu : v ≤ u := le_of_not_ge huv
      rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge huv))]
      have h1 := integral_condExp_mul_pullOut_le π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb
        hsem hMv hMu v u hv hvu (hmv.comp (hX_adapt v hv)).stronglyMeasurable
        (fun ω ↦ hbv (X v ω)) hmu hbu hmu0
      have hswap : ∫ ω, fu (X u ω) * fv (X v ω) ∂P = ∫ ω, fv (X v ω) * fu (X u ω) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
      rw [hswap]
      calc |∫ ω, fv (X v ω) * fu (X u ω) ∂P|
          ≤ Mv * (max 1 C₀ * Mu) * Real.exp (-κ * (u - v)) := h1
        _ = max 1 C₀ * (Mu * Mv) * Real.exp (-κ * (u - v)) := by ring
  have h1 := htwo ha hb_nn hMa hMb hma hmb hba hbb hmeana hmeanb
  have h2 := htwo hc hd hMc hMd hmc hmd hbc hbd hmeanc hmeand
  rw [abs_mul, hMp]
  calc |∫ ω, fa (X a ω) * fb (X b ω) ∂P| * |∫ ω, fc (X c ω) * fd (X d ω) ∂P|
      ≤ (max 1 C₀ * (Ma * Mb) * Real.exp (-κ * |a - b|)) *
          (max 1 C₀ * (Mc * Md) * Real.exp (-κ * |c - d|)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (max 1 C₀) ^ 2 * (Ma * Mb * Mc * Md) *
          (Real.exp (-κ * |a - b|) * Real.exp (-κ * |c - d|)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

private lemma ordered4_pair_sum_ge {u₀ u₁ u₂ u₃ : ℝ}
    (h01 : u₀ ≤ u₁) (h12 : u₁ ≤ u₂) (h23 : u₂ ≤ u₃) :
    u₃ - u₀ ≤ |u₀ - u₂| + |u₁ - u₃| ∧ u₃ - u₀ ≤ |u₀ - u₃| + |u₁ - u₂| := by
  have h1 : |u₀ - u₂| + |u₁ - u₃| = (u₂ - u₀) + (u₃ - u₁) := by
    rw [abs_sub_comm u₀ u₂, abs_sub_comm u₁ u₃,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  have h2 : |u₀ - u₃| + |u₁ - u₂| = (u₃ - u₀) + (u₂ - u₁) := by
    rw [abs_sub_comm u₀ u₃, abs_sub_comm u₁ u₂,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  constructor <;> linarith

private lemma perm4_partition_cases (σ : Equiv.Perm (Fin 4)) :
    ((σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0) ∧ (σ 2 = 2 ∧ σ 3 = 3 ∨ σ 2 = 3 ∧ σ 3 = 2)) ∨
    ((σ 0 = 0 ∧ σ 1 = 2 ∨ σ 0 = 2 ∧ σ 1 = 0) ∧ (σ 2 = 1 ∧ σ 3 = 3 ∨ σ 2 = 3 ∧ σ 3 = 1)) ∨
    ((σ 0 = 0 ∧ σ 1 = 3 ∨ σ 0 = 3 ∧ σ 1 = 0) ∧ (σ 2 = 1 ∧ σ 3 = 2 ∨ σ 2 = 2 ∧ σ 3 = 1)) ∨
    ((σ 0 = 1 ∧ σ 1 = 2 ∨ σ 0 = 2 ∧ σ 1 = 1) ∧ (σ 2 = 0 ∧ σ 3 = 3 ∨ σ 2 = 3 ∧ σ 3 = 0)) ∨
    ((σ 0 = 1 ∧ σ 1 = 3 ∨ σ 0 = 3 ∧ σ 1 = 1) ∧ (σ 2 = 0 ∧ σ 3 = 2 ∨ σ 2 = 2 ∧ σ 3 = 0)) ∨
    ((σ 0 = 2 ∧ σ 1 = 3 ∨ σ 0 = 3 ∧ σ 1 = 2) ∧ (σ 2 = 0 ∧ σ 3 = 1 ∨ σ 2 = 1 ∧ σ 3 = 0)) := by
  have hinj := σ.injective
  have h4c (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases h4c (σ 0) with h0 | h0 | h0 | h0 <;>
  rcases h4c (σ 1) with h1 | h1 | h1 | h1 <;>
  rcases h4c (σ 2) with h2 | h2 | h2 | h2 <;>
  rcases h4c (σ 3) with h3 | h3 | h3 | h3 <;>
  try (
    exfalso
    first
    | exact absurd (hinj (h0.trans h1.symm)) (by decide)
    | exact absurd (hinj (h0.trans h2.symm)) (by decide)
    | exact absurd (hinj (h0.trans h3.symm)) (by decide)
    | exact absurd (hinj (h1.trans h2.symm)) (by decide)
    | exact absurd (hinj (h1.trans h3.symm)) (by decide)
    | exact absurd (hinj (h2.trans h3.symm)) (by decide))
  all_goals simp only [h0, h1, h2, h3]; decide

/-- **Unconditional four-point connected cumulant bound for stationary Markov processes**:
for any stationary Markov process `X` on `(Ω, P)` adapted to a filtration `ℱ` with invariant law
`π`, Markov transition semigroup `P_semi` agreeing on `L²₀(π)` with an exponentially decaying
semigroup `‖e^{t L₀}‖ ≤ C₀ e^{-κ t}`, and bounded `π`-centered observables `R, S_obs`
(`|R| ≤ M_R`, `|S_obs| ≤ M_S`), sorting the four times `0 ≤ t, s, t', s'` puts at least one
consecutive gap `≥ (max - min) / 3`, yielding an exponential bound `6 (max 1 C₀ * M_R * M_S)^2
exp(-(κ / 3)(max - min))` on the connected 4-point covariance. -/
theorem markov_four_point_cumulant_le {S Ω : Type*} [MeasurableSpace S] {mΩ : MeasurableSpace Ω}
    (π : Measure S) [IsProbabilityMeasure π] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ → Ω → S)
    (hX_adapt : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t.toNNReal] (X t))
    (hlaw : ∀ t : ℝ, 0 ≤ t → HasLaw (X t) π P)
    (P_semi : ℝ → Kernel S S) (hP : IsMarkovSemigroup P_semi)
    (hmarkov : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → ∀ ⦃g : S → ℝ⦄, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
      P[fun ω ↦ g (X v ω) | ℱ u.toNNReal] =ᵐ[P] fun ω ↦ (P_semi (v - u)).integralOp g (X u ω))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C₀ : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C₀)
    (hsem : ∀ ⦃f : S → ℝ⦄, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∫ x, f x ∂π = 0 →
      ∀ (f_lp : zeroMeanL2 π),
        ((f_lp : Lp ℝ 2 π) : S → ℝ) =ᵐ[π] f →
        ∀ t ≥ 0, (P_semi t).integralOp f =ᵐ[π]
          ((T₀.realOperator t f_lp : zeroMeanL2 π) : Lp ℝ 2 π))
    {R S_obs : S → ℝ} {M_R M_S : ℝ} (hMR : 0 ≤ M_R) (hMS : 0 ≤ M_S)
    (hR_meas : Measurable R) (hS_meas : Measurable S_obs)
    (hR_bdd : ∀ x, |R x| ≤ M_R) (hS_bdd : ∀ x, |S_obs x| ≤ M_S)
    (hR_mean : ∫ x, R x ∂π = 0) (hS_mean : ∫ x, S_obs x ∂π = 0)
    (cR cS : ℝ → ℝ)
    (hcR_eq : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ∫ ω, R (X u ω) * R (X v ω) ∂P = cR |u - v|)
    (hcS_eq : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ∫ ω, S_obs (X u ω) * S_obs (X v ω) ∂P = cS |u - v|) :
    ∀ t s t' s' : ℝ, 0 ≤ t → 0 ≤ s → 0 ≤ t' → 0 ≤ s' →
      |(∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P -
          (∫ ω, R (X t ω) * S_obs (X s ω) ∂P) * (∫ ω, R (X t' ω) * S_obs (X s' ω) ∂P)) -
        (cR (|t - t'|) * cS (|s - s'|) +
          (∫ ω, R (X t ω) * S_obs (X s' ω) ∂P) *
            (∫ ω, S_obs (X s ω) * R (X t' ω) ∂P))| ≤
        6 * (max 1 C₀ * M_R * M_S) ^ 2 *
          Real.exp (-(κ / 3) * (max (max t t') (max s s') - min (min t t') (min s s'))) := by
  intro t s t' s' ht hs ht' hs'
  let times : Fin 4 → ℝ := fun i ↦ match i with | 0 => t | 1 => s | 2 => t' | 3 => s'
  let obs : Fin 4 → S → ℝ := fun i ↦ match i with | 0 => R | 1 => S_obs | 2 => R | 3 => S_obs
  let bds : Fin 4 → ℝ := fun i ↦ match i with | 0 => M_R | 1 => M_S | 2 => M_R | 3 => M_S
  have htimes_nn : ∀ i : Fin 4, 0 ≤ times i := by
    intro i; fin_cases i <;> assumption
  have hobs_meas : ∀ i : Fin 4, Measurable (obs i) := by
    intro i; fin_cases i <;> assumption
  have hbds_nn : ∀ i : Fin 4, 0 ≤ bds i := by
    intro i; fin_cases i <;> assumption
  have hobs_bdd : ∀ i : Fin 4, ∀ x, |obs i x| ≤ bds i := by
    intro i; fin_cases i <;> assumption
  have hobs_mean : ∀ i : Fin 4, ∫ x, obs i x ∂π = 0 := by
    intro i; fin_cases i <;> assumption
  let σ := Tuple.sort times
  have hmono : Monotone (times ∘ σ) := Tuple.monotone_sort times
  let u₀ : ℝ := times (σ 0)
  let u₁ : ℝ := times (σ 1)
  let u₂ : ℝ := times (σ 2)
  let u₃ : ℝ := times (σ 3)
  have hu0 : 0 ≤ u₀ := htimes_nn (σ 0)
  have h01 : u₀ ≤ u₁ := hmono (by decide : (0 : Fin 4) ≤ 1)
  have h12 : u₁ ≤ u₂ := hmono (by decide : (1 : Fin 4) ≤ 2)
  have h23 : u₂ ≤ u₃ := hmono (by decide : (2 : Fin 4) ≤ 3)
  have hmax_min : u₃ - u₀ = max (max t t') (max s s') - min (min t t') (min s s') := by
    have hmem (i : Fin 4) : u₀ ≤ times i ∧ times i ≤ u₃ :=
      ⟨by simpa [u₀] using hmono (Fin.zero_le (σ.symm i)),
       by simpa [u₃] using hmono (show σ.symm i ≤ 3 from Fin.is_le _)⟩
    have hU_ge : max (max t t') (max s s') ≤ u₃ :=
      max_le (max_le (hmem 0).2 (hmem 2).2) (max_le (hmem 1).2 (hmem 3).2)
    have hL_le : u₀ ≤ min (min t t') (min s s') :=
      le_min (le_min (hmem 0).1 (hmem 2).1) (le_min (hmem 1).1 (hmem 3).1)
    have h4cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hU_le : u₃ ≤ max (max t t') (max s s') := by
      rcases h4cases (σ 3) with hs3 | hs3 | hs3 | hs3 <;>
        simp only [u₃, hs3, times]
      · exact (le_max_left t t').trans (le_max_left _ _)
      · exact (le_max_left s s').trans (le_max_right _ _)
      · exact (le_max_right t t').trans (le_max_left _ _)
      · exact (le_max_right s s').trans (le_max_right _ _)
    have hL_ge : min (min t t') (min s s') ≤ u₀ := by
      rcases h4cases (σ 0) with hs0 | hs0 | hs0 | hs0 <;>
        simp only [u₀, hs0, times]
      · exact (min_le_left _ _).trans (min_le_left t t')
      · exact (min_le_right _ _).trans (min_le_left s s')
      · exact (min_le_left _ _).trans (min_le_right t t')
      · exact (min_le_right _ _).trans (min_le_right s s')
    linarith
  have hquad_perm : ∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P =
      ∫ ω, obs (σ 0) (X u₀ ω) * obs (σ 1) (X u₁ ω) * obs (σ 2) (X u₂ ω) *
        obs (σ 3) (X u₃ ω) ∂P := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    let g : Fin 4 → ℝ := fun i ↦ obs i (X (times i) ω)
    have h1 : R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) = ∏ i : Fin 4, g i := by
      simp [Fin.prod_univ_four, g, times, obs]
    have h2 : obs (σ 0) (X u₀ ω) * obs (σ 1) (X u₁ ω) * obs (σ 2) (X u₂ ω) *
        obs (σ 3) (X u₃ ω) = ∏ i : Fin 4, g (σ i) := by
      simp [Fin.prod_univ_four, g, u₀, u₁, u₂, u₃]
    rw [h1, h2, (Equiv.prod_comp σ g).symm]
  have hbds_prod : bds (σ 0) * bds (σ 1) * bds (σ 2) * bds (σ 3) = M_R ^ 2 * M_S ^ 2 := by
    have h1 : bds (σ 0) * bds (σ 1) * bds (σ 2) * bds (σ 3) = ∏ i : Fin 4, bds (σ i) := by
      simp [Fin.prod_univ_four]
    have h2 : ∏ i : Fin 4, bds i = M_R ^ 2 * M_S ^ 2 := by
      simp [Fin.prod_univ_four, bds]; ring
    rw [h1, Equiv.prod_comp σ bds, h2]
  have hmain := integral_quad_sorted_gap_bound π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb
    hsem u₀ u₁ u₂ u₃ hu0 h01 h12 h23 (obs (σ 0)) (obs (σ 1)) (obs (σ 2)) (obs (σ 3))
    (hbds_nn (σ 0)) (hbds_nn (σ 1)) (hbds_nn (σ 2)) (hbds_nn (σ 3))
    (hobs_meas (σ 0)) (hobs_meas (σ 1)) (hobs_meas (σ 2)) (hobs_meas (σ 3))
    (hobs_bdd (σ 0)) (hobs_bdd (σ 1)) (hobs_bdd (σ 2)) (hobs_bdd (σ 3))
    (hobs_mean (σ 0)) (hobs_mean (σ 1)) (hobs_mean (σ 3))
  rw [← hquad_perm, hbds_prod, hmax_min] at hmain
  let P01 := (∫ ω, R (X t ω) * S_obs (X s ω) ∂P) * (∫ ω, R (X t' ω) * S_obs (X s' ω) ∂P)
  let P02 := cR |t - t'| * cS |s - s'|
  let P03 := (∫ ω, R (X t ω) * S_obs (X s' ω) ∂P) * (∫ ω, S_obs (X s ω) * R (X t' ω) ∂P)
  have hP01_bd : |P01| ≤ (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-κ * (|t - s| + |t' - s'|)) := by
    have h := two_pair_prod_le_sorted_gap π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb hsem
      ht hs ht' hs' hMR hMS hMR hMS hR_meas hS_meas hR_meas hS_meas
      hR_bdd hS_bdd hR_bdd hS_bdd hR_mean hS_mean hR_mean hS_mean
      (Mprod := M_R * M_S * M_R * M_S) rfl
    have heq : (max 1 C₀) ^ 2 * (M_R * M_S * M_R * M_S) = (max 1 C₀ * M_R * M_S) ^ 2 := by ring
    rwa [heq] at h
  have hP02_bd : |P02| ≤ (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-κ * (|t - t'| + |s - s'|)) := by
    have h := two_pair_prod_le_sorted_gap π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb hsem
      ht ht' hs hs' hMR hMR hMS hMS hR_meas hR_meas hS_meas hS_meas
      hR_bdd hR_bdd hS_bdd hS_bdd hR_mean hR_mean hS_mean hS_mean
      (Mprod := M_R * M_R * M_S * M_S) rfl
    rw [hcR_eq t t' ht ht', hcS_eq s s' hs hs'] at h
    have heq : (max 1 C₀) ^ 2 * (M_R * M_R * M_S * M_S) = (max 1 C₀ * M_R * M_S) ^ 2 := by ring
    rwa [heq] at h
  have hP03_bd : |P03| ≤ (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-κ * (|t - s'| + |s - t'|)) := by
    have h := two_pair_prod_le_sorted_gap π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb hsem
      ht hs' hs ht' hMR hMS hMS hMR hR_meas hS_meas hS_meas hR_meas
      hR_bdd hS_bdd hS_bdd hR_bdd hR_mean hS_mean hS_mean hR_mean
      (Mprod := M_R * M_S * M_S * M_R) rfl
    have heq : (max 1 C₀) ^ 2 * (M_R * M_S * M_S * M_R) = (max 1 C₀ * M_R * M_S) ^ 2 := by ring
    rwa [heq] at h
  let Q_sort := (∫ ω, obs (σ 0) (X u₀ ω) * obs (σ 1) (X u₁ ω) ∂P) *
    (∫ ω, obs (σ 2) (X u₂ ω) * obs (σ 3) (X u₃ ω) ∂P)
  have hQ_base : |(∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P) - Q_sort| ≤
      4 * (max 1 C₀ * M_R * M_S) ^ 2 *
        Real.exp (-(κ / 3) * (max (max t t') (max s s') - min (min t t') (min s s'))) := by
    have heq : 4 * (max 1 C₀) ^ 2 * (M_R ^ 2 * M_S ^ 2) = 4 * (max 1 C₀ * M_R * M_S) ^ 2 := by ring
    rwa [heq] at hmain
  let D : ℝ := max (max t t') (max s s') - min (min t t') (min s s')
  have hD_nn : 0 ≤ D := by
    change 0 ≤ max (max t t') (max s s') - min (min t t') (min s s')
    rw [← hmax_min]
    linarith
  have hfin_check :
      (Q_sort = P01 ∧ D ≤ |t - t'| + |s - s'| ∧ D ≤ |t - s'| + |s - t'|) ∨
      (Q_sort = P02 ∧ D ≤ |t - s| + |t' - s'| ∧ D ≤ |t - s'| + |s - t'|) ∨
      (Q_sort = P03 ∧ D ≤ |t - s| + |t' - s'| ∧ D ≤ |t - t'| + |s - s'|) := by
    obtain ⟨hmix1, hmix2⟩ := ordered4_pair_sum_ge h01 h12 h23
    have hD_eq : D = u₃ - u₀ := hmax_min.symm
    have hpair_sym {a b : ℝ} {fa fb : S → ℝ} :
        ∫ ω, fa (X a ω) * fb (X b ω) ∂P = ∫ ω, fb (X b ω) * fa (X a ω) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
    have hpair_eq {i j : Fin 4} :
        (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) →
          ∫ ω, obs i (X (times i) ω) * obs j (X (times j) ω) ∂P =
            ∫ ω, R (X t ω) * S_obs (X s ω) ∂P := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact hpair_sym
    have hpair_eq23 {i j : Fin 4} :
        (i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2) →
          ∫ ω, obs i (X (times i) ω) * obs j (X (times j) ω) ∂P =
            ∫ ω, R (X t' ω) * S_obs (X s' ω) ∂P := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact hpair_sym
    have hpair_eq02 {i j : Fin 4} :
        (i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) →
          ∫ ω, obs i (X (times i) ω) * obs j (X (times j) ω) ∂P = cR |t - t'| := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hcR_eq t t' ht ht'
      · rw [hcR_eq t' t ht' ht, abs_sub_comm]
    have hpair_eq13 {i j : Fin 4} :
        (i = 1 ∧ j = 3 ∨ i = 3 ∧ j = 1) →
          ∫ ω, obs i (X (times i) ω) * obs j (X (times j) ω) ∂P = cS |s - s'| := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hcS_eq s s' hs hs'
      · rw [hcS_eq s' s hs' hs, abs_sub_comm]
    have hpair_eq03 {i j : Fin 4} :
        (i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0) →
          ∫ ω, obs i (X (times i) ω) * obs j (X (times j) ω) ∂P =
            ∫ ω, R (X t ω) * S_obs (X s' ω) ∂P := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact hpair_sym
    have hpair_eq12 {i j : Fin 4} :
        (i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) →
          ∫ ω, obs i (X (times i) ω) * obs j (X (times j) ω) ∂P =
            ∫ ω, S_obs (X s ω) * R (X t' ω) ∂P := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact hpair_sym
    have habs_perm {a b c d e f g h : ℝ}
        (h_or : ((a = e ∧ b = f ∨ a = f ∧ b = e) ∧ (c = g ∧ d = h ∨ c = h ∧ d = g)) ∨
          ((a = g ∧ b = h ∨ a = h ∧ b = g) ∧ (c = e ∧ d = f ∨ c = f ∧ d = e))) :
        |a - b| + |c - d| = |e - f| + |g - h| := by
      have hab_eq {x y z w : ℝ} (h : x = z ∧ y = w ∨ x = w ∧ y = z) : |x - y| = |z - w| := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact abs_sub_comm _ _
      rcases h_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hab_eq h1, hab_eq h2]
      · rw [hab_eq h1, hab_eq h2, add_comm]
    have hD_of_or {a b c d : ℝ}
        (h : (((a = u₀ ∧ b = u₂ ∨ a = u₂ ∧ b = u₀) ∧ (c = u₁ ∧ d = u₃ ∨ c = u₃ ∧ d = u₁)) ∨
              ((a = u₁ ∧ b = u₃ ∨ a = u₃ ∧ b = u₁) ∧ (c = u₀ ∧ d = u₂ ∨ c = u₂ ∧ d = u₀))) ∨
             (((a = u₀ ∧ b = u₃ ∨ a = u₃ ∧ b = u₀) ∧ (c = u₁ ∧ d = u₂ ∨ c = u₂ ∧ d = u₁)) ∨
              ((a = u₁ ∧ b = u₂ ∨ a = u₂ ∧ b = u₁) ∧ (c = u₀ ∧ d = u₃ ∨ c = u₃ ∧ d = u₀)))) :
        D ≤ |a - b| + |c - d| := by
      rw [hD_eq]
      rcases h with h1 | h2
      · exact hmix1.trans_eq (habs_perm h1).symm
      · exact hmix2.trans_eq (habs_perm h2).symm
    rcases perm4_partition_cases σ with ⟨h01p, h23p⟩ | ⟨h02p, h13p⟩ | ⟨h03p, h12p⟩ |
        ⟨h12p, h03p⟩ | ⟨h13p, h02p⟩ | ⟨h23p, h01p⟩
    · refine Or.inl ⟨?_, hD_of_or ?_, hD_of_or ?_⟩
      · dsimp only [Q_sort, P01, u₀, u₁, u₂, u₃]
        rw [hpair_eq h01p, hpair_eq23 h23p]
      · rcases h01p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h23p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
      · rcases h01p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h23p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
    · refine Or.inr (Or.inl ⟨?_, hD_of_or ?_, hD_of_or ?_⟩)
      · dsimp only [Q_sort, P02, u₀, u₁, u₂, u₃]
        rw [hpair_eq02 h02p, hpair_eq13 h13p]
      · rcases h02p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h13p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
      · rcases h02p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h13p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
    · refine Or.inr (Or.inr ⟨?_, hD_of_or ?_, hD_of_or ?_⟩)
      · dsimp only [Q_sort, P03, u₀, u₁, u₂, u₃]
        rw [hpair_eq03 h03p, hpair_eq12 h12p]
      · rcases h03p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h12p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
      · rcases h03p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h12p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
    · refine Or.inr (Or.inr ⟨?_, hD_of_or ?_, hD_of_or ?_⟩)
      · dsimp only [Q_sort, P03, u₀, u₁, u₂, u₃]
        rw [hpair_eq12 h12p, hpair_eq03 h03p, mul_comm]
      · rcases h12p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h03p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
      · rcases h12p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h03p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
    · refine Or.inr (Or.inl ⟨?_, hD_of_or ?_, hD_of_or ?_⟩)
      · dsimp only [Q_sort, P02, u₀, u₁, u₂, u₃]
        rw [hpair_eq13 h13p, hpair_eq02 h02p, mul_comm]
      · rcases h13p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h02p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
      · rcases h13p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h02p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
    · refine Or.inl ⟨?_, hD_of_or ?_, hD_of_or ?_⟩
      · dsimp only [Q_sort, P01, u₀, u₁, u₂, u₃]
        rw [hpair_eq23 h23p, hpair_eq h01p, mul_comm]
      · rcases h23p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h01p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
      · rcases h23p with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h01p with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          simp [u₀, u₁, u₂, u₃, times, h0, h1, h2, h3]
  have hexp_mon {z : ℝ} (hz : D ≤ z) : Real.exp (-κ * z) ≤ Real.exp (-(κ / 3) * D) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  change |(∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P - P01) - (P02 + P03)| ≤
    6 * (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D)
  rcases hfin_check with ⟨hQ, h2, h3⟩ | ⟨hQ, h1, h3⟩ | ⟨hQ, h1, h2⟩
  · have hP2 := hP02_bd.trans (mul_le_mul_of_nonneg_left (hexp_mon h2) (by positivity))
    have hP3 := hP03_bd.trans (mul_le_mul_of_nonneg_left (hexp_mon h3) (by positivity))
    rw [← hQ]
    calc |(∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P - Q_sort) -
            (P02 + P03)|
        ≤ |∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P - Q_sort| +
            (|P02| + |P03|) := (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ 4 * (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) +
            ((max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) +
             (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D)) :=
          add_le_add hQ_base (add_le_add hP2 hP3)
      _ = 6 * (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) := by ring
  · have hP1 := hP01_bd.trans (mul_le_mul_of_nonneg_left (hexp_mon h1) (by positivity))
    have hP3 := hP03_bd.trans (mul_le_mul_of_nonneg_left (hexp_mon h3) (by positivity))
    have hrew : (∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P - P01) -
          (P02 + P03) =
        (∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P - Q_sort) -
          (P01 + P03) := by rw [hQ]; ring
    rw [hrew]
    calc |(∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P - Q_sort) -
            (P01 + P03)|
        ≤ |∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P - Q_sort| +
            (|P01| + |P03|) := (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ 4 * (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) +
            ((max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) +
             (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D)) :=
          add_le_add hQ_base (add_le_add hP1 hP3)
      _ = 6 * (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) := by ring
  · have hP1 := hP01_bd.trans (mul_le_mul_of_nonneg_left (hexp_mon h1) (by positivity))
    have hP2 := hP02_bd.trans (mul_le_mul_of_nonneg_left (hexp_mon h2) (by positivity))
    have hrew : (∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P - P01) -
          (P02 + P03) =
        (∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P - Q_sort) -
          (P01 + P02) := by rw [hQ]; ring
    rw [hrew]
    calc |(∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P - Q_sort) -
            (P01 + P02)|
        ≤ |∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P - Q_sort| +
            (|P01| + |P02|) := (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ 4 * (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) +
            ((max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) +
             (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D)) :=
          add_le_add hQ_base (add_le_add hP1 hP2)
      _ = 6 * (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) := by ring

/-- Double-simplex corollary of `markov_four_point_cumulant_le`: on $0 \le s \le t$ and
$0 \le s' \le t'$, the crossed pairing $P_{03}$ satisfies $D \le |t - s'| + |s - t'|$ and thus
is absorbed into the exponential remainder bound with coefficient $7$. -/
theorem markov_four_point_cumulant_simplex_le {S Ω : Type*} [MeasurableSpace S]
    {mΩ : MeasurableSpace Ω}
    (π : Measure S) [IsProbabilityMeasure π] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ → Ω → S)
    (hX_adapt : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t.toNNReal] (X t))
    (hlaw : ∀ t : ℝ, 0 ≤ t → HasLaw (X t) π P)
    (P_semi : ℝ → Kernel S S) (hP : IsMarkovSemigroup P_semi)
    (hmarkov : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → ∀ ⦃g : S → ℝ⦄, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
      P[fun ω ↦ g (X v ω) | ℱ u.toNNReal] =ᵐ[P] fun ω ↦ (P_semi (v - u)).integralOp g (X u ω))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C₀ : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C₀)
    (hsem : ∀ ⦃f : S → ℝ⦄, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∫ x, f x ∂π = 0 →
      ∀ (f_lp : zeroMeanL2 π),
        ((f_lp : Lp ℝ 2 π) : S → ℝ) =ᵐ[π] f →
        ∀ t ≥ 0, (P_semi t).integralOp f =ᵐ[π]
          ((T₀.realOperator t f_lp : zeroMeanL2 π) : Lp ℝ 2 π))
    {R S_obs : S → ℝ} {M_R M_S : ℝ} (hMR : 0 ≤ M_R) (hMS : 0 ≤ M_S)
    (hR_meas : Measurable R) (hS_meas : Measurable S_obs)
    (hR_bdd : ∀ x, |R x| ≤ M_R) (hS_bdd : ∀ x, |S_obs x| ≤ M_S)
    (hR_mean : ∫ x, R x ∂π = 0) (hS_mean : ∫ x, S_obs x ∂π = 0)
    (cR cS : ℝ → ℝ)
    (hcR_eq : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ∫ ω, R (X u ω) * R (X v ω) ∂P = cR |u - v|)
    (hcS_eq : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ∫ ω, S_obs (X u ω) * S_obs (X v ω) ∂P = cS |u - v|) :
    ∀ t s t' s' : ℝ, 0 ≤ s → s ≤ t → 0 ≤ s' → s' ≤ t' →
      |(∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P -
          (∫ ω, R (X t ω) * S_obs (X s ω) ∂P) * (∫ ω, R (X t' ω) * S_obs (X s' ω) ∂P)) -
        cR (|t - t'|) * cS (|s - s'|)| ≤
        7 * (max 1 C₀ * M_R * M_S) ^ 2 *
          Real.exp (-(κ / 3) * (max (max t t') (max s s') - min (min t t') (min s s'))) := by
  intro t s t' s' hs hst hs' hs't'
  have ht : 0 ≤ t := hs.trans hst
  have ht' : 0 ≤ t' := hs'.trans hs't'
  let D : ℝ := max (max t t') (max s s') - min (min t t') (min s s')
  have hmain := markov_four_point_cumulant_le π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb
    hsem hMR hMS hR_meas hS_meas hR_bdd hS_bdd hR_mean hS_mean cR cS hcR_eq hcS_eq
    t s t' s' ht hs ht' hs'
  have hD_le : D ≤ |t - s'| + |s - t'| := by
    have hU : max (max t t') (max s s') ≤ max t t' :=
      max_le le_rfl (max_le (hst.trans (le_max_left _ _)) (hs't'.trans (le_max_right _ _)))
    have hL : min s s' ≤ min (min t t') (min s s') :=
      le_min (le_min ((min_le_left _ _).trans hst) ((min_le_right _ _).trans hs't')) le_rfl
    have hmax_le : max t t' - min s s' ≤ |t - s'| + |s - t'| := by
      have ha1 := le_abs_self (t - s')
      have ha2 : t' - s ≤ |s - t'| := by rw [abs_sub_comm]; exact le_abs_self _
      have hb1 := abs_nonneg (t - s')
      have hb2 := abs_nonneg (s - t')
      rcases le_total t t' with htt | htt <;> rcases le_total s s' with hss | hss <;>
        simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, htt, hss] <;> linarith
    calc D = max (max t t') (max s s') - min (min t t') (min s s') := rfl
      _ ≤ max t t' - min s s' := sub_le_sub hU hL
      _ ≤ |t - s'| + |s - t'| := hmax_le
  have hP03 : |(∫ ω, R (X t ω) * S_obs (X s' ω) ∂P) *
      (∫ ω, S_obs (X s ω) * R (X t' ω) ∂P)| ≤
      (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) := by
    have h := two_pair_prod_le_sorted_gap π P ℱ X hX_adapt hlaw P_semi hP hmarkov T₀ hκ hb hsem
      ht hs' hs ht' hMR hMS hMS hMR hR_meas hS_meas hS_meas hR_meas
      hR_bdd hS_bdd hS_bdd hR_bdd hR_mean hS_mean hS_mean hR_mean
      (Mprod := M_R * M_S * M_S * M_R) rfl
    have heq : (max 1 C₀) ^ 2 * (M_R * M_S * M_S * M_R) = (max 1 C₀ * M_R * M_S) ^ 2 := by ring
    rw [heq] at h
    have hexp : Real.exp (-κ * (|t - s'| + |s - t'|)) ≤ Real.exp (-(κ / 3) * D) := by
      refine Real.exp_le_exp.mpr ?_
      have hD_nn : 0 ≤ D := sub_nonneg.mpr <|
        (le_trans (min_le_right _ _) (min_le_left s s')).trans
          ((le_max_left s s').trans (le_max_right _ _))
      nlinarith
    exact h.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hsplit : (∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P -
        (∫ ω, R (X t ω) * S_obs (X s ω) ∂P) * (∫ ω, R (X t' ω) * S_obs (X s' ω) ∂P)) -
        cR |t - t'| * cS |s - s'| =
      ((∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P -
          (∫ ω, R (X t ω) * S_obs (X s ω) ∂P) * (∫ ω, R (X t' ω) * S_obs (X s' ω) ∂P)) -
        (cR |t - t'| * cS |s - s'| +
          (∫ ω, R (X t ω) * S_obs (X s' ω) ∂P) * (∫ ω, S_obs (X s ω) * R (X t' ω) ∂P))) +
      (∫ ω, R (X t ω) * S_obs (X s' ω) ∂P) * (∫ ω, S_obs (X s ω) * R (X t' ω) ∂P) := by ring
  rw [hsplit]
  calc |((∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P -
            (∫ ω, R (X t ω) * S_obs (X s ω) ∂P) * (∫ ω, R (X t' ω) * S_obs (X s' ω) ∂P)) -
          (cR |t - t'| * cS |s - s'| +
            (∫ ω, R (X t ω) * S_obs (X s' ω) ∂P) * (∫ ω, S_obs (X s ω) * R (X t' ω) ∂P))) +
        (∫ ω, R (X t ω) * S_obs (X s' ω) ∂P) * (∫ ω, S_obs (X s ω) * R (X t' ω) ∂P)|
      ≤ 6 * (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) +
          (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) :=
        (abs_add_le _ _).trans (add_le_add hmain hP03)
    _ = 7 * (max 1 C₀ * M_R * M_S) ^ 2 * Real.exp (-(κ / 3) * D) := by ring

end MarkovCumulant

end Papers.arxiv_2605_10507

