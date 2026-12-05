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

public import Papers.arxiv_2605_10507.FluctuationFormulas.EinsteinVariance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Asymptotic Variance Limit of the Empirical Einstein Estimator (§5.4)

This module proves the asymptotic variance limit of the empirical Einstein estimator
`einsteinEstimator` (Section 5.4, `\label{sec:alternative_fluctuation}`, lines 1528–1533 of
`noneq_review.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) by
combining `einstein_double_simplex_wick_limit`, `markov_four_point_cumulant_simplex_le`,
and trajectory-wise variance additivity.

## Main declarations

* `Papers.«arxiv-2605.10507».einsteinEstimator_var_limit`:
  For $K > 0$ trajectories of a stationary Markov process $X$ with invariant probability measure
  $\pi$, Markov transition semigroup $P_{\mathrm{semi}}$ agreeing on $L^2_0(\pi)$ with an
  exponentially decaying semigroup $T_0$, bounded measurable centered observables $R, S$, and a
  bounded measurable lag weight $w$ continuous on $[0, 1]$,
  $$\lim_{T \to +\infty} \mathbb{V}\!\left[\widehat{\alpha}_{K,T}^{\mathrm{Ein}}\right]
  = \frac{4}{K}\left(\int_0^1 (1 - u)\,w(u)^2\,\mathrm{d}u\right)
  \langle R, -\mathcal{L}_0^{-1} R \rangle_{L^2(\pi)}
  \langle S, -\mathcal{L}_0^{-1} S \rangle_{L^2(\pi)}.$$

## Source correspondence

* `noneq_review.tex` §5.4 (`\label{sec:alternative_fluctuation}`, L1528–1533):
  `einsteinEstimator_var_limit`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Asymptotics Matrix InnerProductSpace

namespace Papers.arxiv_2605_10507

section EinsteinVarianceLimit

private lemma condExp_mul_pullOut_eq' {S_st Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S_st] (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ → Ω → S_st) (hX_adapt : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t.toNNReal] (X t))
    (P_semi : ℝ → Kernel S_st S_st)
    (hmarkov : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → ∀ ⦃g : S_st → ℝ⦄, Measurable g →
      (∃ M, ∀ x, |g x| ≤ M) →
      P[fun ω ↦ g (X v ω) | ℱ u.toNNReal] =ᵐ[P] fun ω ↦ (P_semi (v - u)).integralOp g (X u ω))
    {A : Ω → ℝ} {B : S_st → ℝ} {MA MB : ℝ} (hMA : 0 ≤ MA)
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

private lemma corr_eq_semigroup_inner {S_st Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S_st] (π : Measure S_st) [IsProbabilityMeasure π]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ → Ω → S_st) (hX_adapt : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t.toNNReal] (X t))
    (hlaw : ∀ t : ℝ, 0 ≤ t → HasLaw (X t) π P)
    (P_semi : ℝ → Kernel S_st S_st) (hP : IsMarkovSemigroup P_semi)
    (hmarkov : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → ∀ ⦃g : S_st → ℝ⦄, Measurable g →
      (∃ M, ∀ x, |g x| ≤ M) →
      P[fun ω ↦ g (X v ω) | ℱ u.toNNReal] =ᵐ[P] fun ω ↦ (P_semi (v - u)).integralOp g (X u ω))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    (hsem : ∀ ⦃f : S_st → ℝ⦄, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∫ x, f x ∂π = 0 →
      ∀ (f_lp : zeroMeanL2 π),
        ((f_lp : Lp ℝ 2 π) : S_st → ℝ) =ᵐ[π] f →
        ∀ t ≥ 0, (P_semi t).integralOp f =ᵐ[π]
          ((T₀.realOperator t f_lp : zeroMeanL2 π) : Lp ℝ 2 π))
    {f : S_st → ℝ} {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_meas : Measurable f)
    (hf_bdd : ∀ x, |f x| ≤ Mf) (hf_mean : ∫ x, f x ∂π = 0)
    (f_lp : zeroMeanL2 π) (hf_ae : ((f_lp : Lp ℝ 2 π) : S_st → ℝ) =ᵐ[π] f)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫ ω, f (X u ω) * f (X v ω) ∂P =
      ⟪(f_lp : Lp ℝ 2 π),
        ((T₀.realOperator (max |u - v| 0) f_lp : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
  have hmax : max |u - v| 0 = |u - v| := max_eq_left (abs_nonneg _)
  rw [hmax]
  have hordered {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      ∫ ω, f (X a ω) * f (X b ω) ∂P =
        ⟪(f_lp : Lp ℝ 2 π),
          ((T₀.realOperator (b - a) f_lp : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
    have hK := hP.isMarkovKernel (sub_nonneg.mpr hab)
    have hce := condExp_mul_pullOut_eq' P ℱ X hX_adapt P_semi hmarkov hMf a b ha hab
      (A := fun ω ↦ f (X a ω)) (hf_meas.comp (hX_adapt a ha)).stronglyMeasurable
      (fun ω ↦ hf_bdd (X a ω)) hf_meas hf_bdd
    have hmP : Measurable (fun x ↦ f x * (P_semi (b - a)).integralOp f x) :=
      hf_meas.mul (Kernel.measurable_integralOp _ hf_meas)
    have hlaw_eq : ∫ ω, f (X a ω) * (P_semi (b - a)).integralOp f (X a ω) ∂P =
        ∫ x, f x * (P_semi (b - a)).integralOp f x ∂π :=
      (hlaw a ha).integral_comp hmP.aestronglyMeasurable
    have hsem_eq := hsem hf_meas ⟨Mf, hf_bdd⟩ hf_mean f_lp hf_ae (b - a) (sub_nonneg.mpr hab)
    rw [hce, hlaw_eq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, hsem_eq] with x hx1 hx2
    rw [← hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  by_cases huv : u ≤ v
  · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hordered hu huv
  · have hvu : v ≤ u := le_of_not_ge huv
    rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge huv))]
    have hswap : ∫ ω, f (X u ω) * f (X v ω) ∂P = ∫ ω, f (X v ω) * f (X u ω) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
    rw [hswap]
    exact hordered hv hvu

private lemma clipped_pairing_quadII {w : ℝ → ℝ} {M_w C_g : ℝ}
    (hMw : 0 ≤ M_w) (hCg : 0 ≤ C_g) (hw_meas : Measurable w)
    (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hg_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ g p.1.1 p.1.2 p.2.1 p.2.2))
    (hg_bd : ∀ t s t' s' : ℝ, |g t s t' s'| ≤ C_g)
    {T : ℝ} (hT : 0 < T) :
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∀ t' ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable
        (fun s' ↦ w ((t - s) / T) * w ((t' - s') / T) * g t s t' s') volume 0 t') ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IntervalIntegrable (fun t' ↦ ∫ s' in (0 : ℝ)..t',
        w ((t - s) / T) * w ((t' - s') / T) * g t s t' s') volume 0 T) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      IntervalIntegrable (fun s ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        w ((t - s) / T) * w ((t' - s') / T) * g t s t' s') volume 0 t) ∧
    (IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
      w ((t - s) / T) * w ((t' - s') / T) * g t s t' s') volume 0 T) := by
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

private lemma single_traj_einstein_variance_eq {S_st Ω : Type*} [MeasurableSpace S_st]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℝ → Ω → S_st} (hX_meas : Measurable (fun p : ℝ × Ω ↦ X p.1 p.2))
    {w : ℝ → ℝ} {M_w M_R M_S : ℝ} (hMw : 0 ≤ M_w) (hMR : 0 ≤ M_R) (hMS : 0 ≤ M_S)
    (hw_meas : Measurable w) (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    {R S_obs : S_st → ℝ} (hR_meas : Measurable R) (hS_meas : Measurable S_obs)
    (hR_bdd : ∀ x, |R x| ≤ M_R) (hS_bdd : ∀ x, |S_obs x| ≤ M_S)
    {T : ℝ} (hT : 0 < T) :
    let Z : Ω → ℝ := fun ω ↦
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, w ((t - s) / T) * (R (X t ω) * S_obs (X s ω))
    let cov4 : ℝ → ℝ → ℝ → ℝ → ℝ := fun t s t' s' ↦
      (∫ ω, R (X t ω) * S_obs (X s ω) * R (X t' ω) * S_obs (X s' ω) ∂P) -
        (∫ ω, R (X t ω) * S_obs (X s ω) ∂P) * (∫ ω, R (X t' ω) * S_obs (X s' ω) ∂P)
    MemLp Z 2 P ∧
      variance Z P =
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          w ((t - s) / T) * w ((t' - s') / T) * cov4 t s t' s' := by
  intro Z cov4
  let μT := volume.restrict (Set.Ioc (0 : ℝ) T)
  have hfinT : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  let Tri : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hTri_meas : MeasurableSet Tri := measurableSet_le measurable_fst measurable_snd
  let F (p : ℝ × ℝ) (ω : Ω) : ℝ :=
    Tri.indicator (fun p' ↦ w ((p'.2 - p'.1) / T) * (R (X p'.2 ω) * S_obs (X p'.1 ω))) p
  have hF_meas : Measurable (fun q : (ℝ × ℝ) × Ω ↦ F q.1 q.2) := by
    have hm1 : Measurable (fun q : (ℝ × ℝ) × Ω ↦ w ((q.1.2 - q.1.1) / T)) :=
      hw_meas.comp ((measurable_fst.snd.sub measurable_fst.fst).div_const T)
    have hmR : Measurable (fun q : (ℝ × ℝ) × Ω ↦ R (X q.1.2 q.2)) :=
      hR_meas.comp (hX_meas.comp (measurable_fst.snd.prodMk measurable_snd))
    have hmS : Measurable (fun q : (ℝ × ℝ) × Ω ↦ S_obs (X q.1.1 q.2)) :=
      hS_meas.comp (hX_meas.comp (measurable_fst.fst.prodMk measurable_snd))
    have hmS_set : MeasurableSet {q : (ℝ × ℝ) × Ω | q.1 ∈ Tri} := hTri_meas.preimage measurable_fst
    have hEq : (fun q : (ℝ × ℝ) × Ω ↦ F q.1 q.2) =
        {q : (ℝ × ℝ) × Ω | q.1 ∈ Tri}.indicator
          (fun q ↦ w ((q.1.2 - q.1.1) / T) * (R (X q.1.2 q.2) * S_obs (X q.1.1 q.2))) := by
      ext q; dsimp only [F, Set.indicator]; by_cases hq : q.1 ∈ Tri <;> simp [hq]
    rw [hEq]
    exact (hm1.mul (hmR.mul hmS)).indicator hmS_set
  have hF_bd_ae : ∀ᵐ q ∂((μT.prod μT).prod P), ‖F q.1 q.2‖ ≤ M_w * M_R * M_S := by
    have hq_ae : ∀ᵐ q : (ℝ × ℝ) × Ω ∂((μT.prod μT).prod P),
        (q.1.1 ∈ Set.Ioc 0 T ∧ q.1.2 ∈ Set.Ioc 0 T) ∧ q.2 ∈ (Set.univ : Set Ω) := by
      dsimp only [μT]
      rw [Measure.prod_restrict, ← Measure.restrict_univ (μ := P), Measure.prod_restrict]
      exact ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod MeasurableSet.univ)
    refine hq_ae.mono fun ⟨p, ω⟩ ⟨hp, _⟩ ↦ ?_
    dsimp only [F]
    by_cases hpt : p ∈ Tri
    · rw [Set.indicator_of_mem hpt, Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
      have hmem : (p.2 - p.1) / T ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hpt) hT.le, (div_le_one hT).mpr (by linarith [hp.1.1, hp.2.2])⟩
      exact mul_le_mul (mul_le_mul (hw_bdd _ hmem) (hR_bdd _) (abs_nonneg _) hMw)
        (hS_bdd _) (abs_nonneg _) (mul_nonneg hMw hMR)
    · rw [Set.indicator_of_notMem hpt, norm_zero]
      exact mul_nonneg (mul_nonneg hMw hMR) hMS
  have hF_prod_int : Integrable (fun q : (ℝ × ℝ) × Ω ↦ F q.1 q.2) ((μT.prod μT).prod P) :=
    (integrable_const (M_w * M_R * M_S)).mono' hF_meas.aestronglyMeasurable hF_bd_ae
  have hF_ω_int (ω : Ω) : Integrable (fun p : ℝ × ℝ ↦ F p ω) (μT.prod μT) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ F p ω) :=
      hF_meas.comp (measurable_id.prodMk measurable_const)
    have hp_ae : ∀ᵐ p : ℝ × ℝ ∂(μT.prod μT), p.1 ∈ Set.Ioc 0 T ∧ p.2 ∈ Set.Ioc 0 T := by
      dsimp only [μT]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    refine (integrable_const (M_w * M_R * M_S)).mono' hm.aestronglyMeasurable
      (hp_ae.mono fun p hp ↦ ?_)
    dsimp only [F]; by_cases hpt : p ∈ Tri
    · rw [Set.indicator_of_mem hpt, Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
      have hmem : (p.2 - p.1) / T ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hpt) hT.le, (div_le_one hT).mpr (by linarith [hp.1.1, hp.2.2])⟩
      exact mul_le_mul (mul_le_mul (hw_bdd _ hmem) (hR_bdd _) (abs_nonneg _) hMw)
        (hS_bdd _) (abs_nonneg _) (mul_nonneg hMw hMR)
    · rw [Set.indicator_of_notMem hpt, norm_zero]
      exact mul_nonneg (mul_nonneg hMw hMR) hMS
  have hZ_eq (ω : Ω) : Z ω = ∫ p : ℝ × ℝ, F p ω ∂(μT.prod μT) := by
    dsimp only [Z]
    rw [integral_prod_symm _ (hF_ω_int ω), intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1.le]
    have hpt : (fun s : ℝ ↦ F (s, t) ω) =
        (Set.Iic t).indicator (fun s ↦ w ((t - s) / T) * (R (X t ω) * S_obs (X s ω))) := by
      ext s; by_cases hs : s ≤ t <;> simp [F, Tri, hs]
    have hinter : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [hpt, setIntegral_indicator measurableSet_Iic, hinter]
  have hZ_meas : AEStronglyMeasurable Z P := by
    have heq : (fun ω ↦ ∫ p : ℝ × ℝ, F p ω ∂(μT.prod μT)) = Z := funext fun ω ↦ (hZ_eq ω).symm
    exact heq ▸ hF_prod_int.integral_prod_right.aestronglyMeasurable
  have hZ_bd (ω : Ω) : ‖Z ω‖ ≤ (M_w * M_R * M_S) * T ^ 2 := by
    rw [hZ_eq ω]
    calc ‖∫ p : ℝ × ℝ, F p ω ∂(μT.prod μT)‖
        ≤ ∫ p : ℝ × ℝ, ‖F p ω‖ ∂(μT.prod μT) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ × ℝ, M_w * M_R * M_S ∂(μT.prod μT) := by
          refine integral_mono_ae (hF_ω_int ω).norm (integrable_const _) ?_
          have hp_ae : ∀ᵐ p : ℝ × ℝ ∂(μT.prod μT), p.1 ∈ Set.Ioc 0 T ∧ p.2 ∈ Set.Ioc 0 T := by
            dsimp only [μT]; rw [Measure.prod_restrict]
            exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
          refine hp_ae.mono fun p hp ↦ ?_
          dsimp only [F]; by_cases hpt : p ∈ Tri
          · rw [Set.indicator_of_mem hpt, Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
            have hmem : (p.2 - p.1) / T ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (sub_nonneg.mpr hpt) hT.le,
                (div_le_one hT).mpr (by linarith [hp.1.1, hp.2.2])⟩
            exact mul_le_mul (mul_le_mul (hw_bdd _ hmem) (hR_bdd _) (abs_nonneg _) hMw)
              (hS_bdd _) (abs_nonneg _) (mul_nonneg hMw hMR)
          · rw [Set.indicator_of_notMem hpt, norm_zero]
            exact mul_nonneg (mul_nonneg hMw hMR) hMS
      _ = (M_w * M_R * M_S) * T ^ 2 := by
          rw [integral_const, Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod]
          have hvol : μT Set.univ = ENNReal.ofReal T := by
            simp [μT, Real.volume_Ioc, sub_zero]
          rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hT.le, smul_eq_mul]; ring
  have hZ_mem : MemLp Z 2 P := (memLp_const ((M_w * M_R * M_S) * T ^ 2)).mono' hZ_meas
    (.of_forall hZ_bd)
  refine ⟨hZ_mem, ?_⟩
  let μ2 := μT.prod μT
  let μ4 := μ2.prod μ2
  have hF2_int : Integrable (fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × Ω ↦ F r.1.1 r.2 * F r.1.2 r.2)
      (μ4.prod P) := by
    have hm : Measurable (fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × Ω ↦ F r.1.1 r.2 * F r.1.2 r.2) :=
      (hF_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hF_meas.comp (measurable_fst.snd.prodMk measurable_snd))
    have hq_ae : ∀ᵐ r : ((ℝ × ℝ) × (ℝ × ℝ)) × Ω ∂(μ4.prod P),
        ((r.1.1.1 ∈ Set.Ioc 0 T ∧ r.1.1.2 ∈ Set.Ioc 0 T) ∧
          (r.1.2.1 ∈ Set.Ioc 0 T ∧ r.1.2.2 ∈ Set.Ioc 0 T)) ∧ r.2 ∈ (Set.univ : Set Ω) := by
      dsimp only [μ4, μ2, μT]
      rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.restrict_univ (μ := P),
        Measure.prod_restrict]
      exact ae_restrict_mem
        (((measurableSet_Ioc.prod measurableSet_Ioc).prod
          (measurableSet_Ioc.prod measurableSet_Ioc)).prod MeasurableSet.univ)
    refine (integrable_const ((M_w * M_R * M_S) ^ 2)).mono' hm.aestronglyMeasurable
      (hq_ae.mono fun ⟨q, ω⟩ ⟨⟨hq1, hq2⟩, _⟩ ↦ ?_)
    have hbd1 : |F q.1 ω| ≤ M_w * M_R * M_S := by
      dsimp only [F]; by_cases hpt : q.1 ∈ Tri
      · rw [Set.indicator_of_mem hpt, abs_mul, abs_mul, ← mul_assoc]
        have hmem : (q.1.2 - q.1.1) / T ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hpt) hT.le,
            (div_le_one hT).mpr (by linarith [hq1.1.1, hq1.2.2])⟩
        exact mul_le_mul (mul_le_mul (hw_bdd _ hmem) (hR_bdd _) (abs_nonneg _) hMw)
          (hS_bdd _) (abs_nonneg _) (mul_nonneg hMw hMR)
      · rw [Set.indicator_of_notMem hpt, abs_zero]
        exact mul_nonneg (mul_nonneg hMw hMR) hMS
    have hbd2 : |F q.2 ω| ≤ M_w * M_R * M_S := by
      dsimp only [F]; by_cases hpt : q.2 ∈ Tri
      · rw [Set.indicator_of_mem hpt, abs_mul, abs_mul, ← mul_assoc]
        have hmem : (q.2.2 - q.2.1) / T ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hpt) hT.le,
            (div_le_one hT).mpr (by linarith [hq2.1.1, hq2.2.2])⟩
        exact mul_le_mul (mul_le_mul (hw_bdd _ hmem) (hR_bdd _) (abs_nonneg _) hMw)
          (hS_bdd _) (abs_nonneg _) (mul_nonneg hMw hMR)
      · rw [Set.indicator_of_notMem hpt, abs_zero]
        exact mul_nonneg (mul_nonneg hMw hMR) hMS
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul hbd1 hbd2 (abs_nonneg _) (mul_nonneg (mul_nonneg hMw hMR) hMS)
  have hEZ_sq : ∫ ω, Z ω ^ 2 ∂P =
      ∫ q : (ℝ × ℝ) × (ℝ × ℝ), (∫ ω, F q.1 ω * F q.2 ω ∂P) ∂μ4 := by
    have hpt (ω : Ω) : Z ω ^ 2 = ∫ q : (ℝ × ℝ) × (ℝ × ℝ), F q.1 ω * F q.2 ω ∂μ4 := by
      rw [hZ_eq ω, sq, ← integral_prod_mul]
    simp_rw [hpt]
    exact (integral_prod_symm _ hF2_int).symm.trans (integral_prod _ hF2_int)
  have hEZ2 : (∫ ω, Z ω ∂P) ^ 2 =
      ∫ q : (ℝ × ℝ) × (ℝ × ℝ), (∫ ω, F q.1 ω ∂P) * (∫ ω, F q.2 ω ∂P) ∂μ4 := by
    have hmean : ∫ ω, Z ω ∂P = ∫ p : ℝ × ℝ, (∫ ω, F p ω ∂P) ∂μ2 := by
      have h1 : ∫ ω, Z ω ∂P = ∫ ω, (∫ p : ℝ × ℝ, F p ω ∂μ2) ∂P := by
        refine integral_congr_ae (.of_forall fun ω ↦ hZ_eq ω)
      rw [h1, ← integral_prod_symm _ hF_prod_int, integral_prod _ hF_prod_int]
    rw [hmean, sq, ← integral_prod_mul]
  let G (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
    (∫ ω, F q.1 ω * F q.2 ω ∂P) - (∫ ω, F q.1 ω ∂P) * (∫ ω, F q.2 ω ∂P)
  have hG_int : Integrable G μ4 := by
    have hi1 : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ ∫ ω, F q.1 ω * F q.2 ω ∂P) μ4 :=
      hF2_int.integral_prod_left
    have hF1_int : Integrable (fun p : ℝ × ℝ ↦ ∫ ω, F p ω ∂P) μ2 :=
      hF_prod_int.integral_prod_left
    have hi2 : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (∫ ω, F q.1 ω ∂P) * (∫ ω, F q.2 ω ∂P)) μ4 :=
      hF1_int.mul_prod hF1_int
    exact hi1.sub hi2
  have hvar_eq : variance Z P = ∫ q : (ℝ × ℝ) × (ℝ × ℝ), G q ∂μ4 := by
    rw [variance_eq_sub hZ_mem]
    simp only [Pi.pow_apply]
    rw [hEZ_sq, hEZ2]
    dsimp only [G]
    rw [← integral_sub hF2_int.integral_prod_left
      (hF_prod_int.integral_prod_left.mul_prod hF_prod_int.integral_prod_left)]
  have hG_eq (q : (ℝ × ℝ) × (ℝ × ℝ)) : G q =
      Tri.indicator (fun p ↦ Tri.indicator (fun p' ↦
        w ((p.2 - p.1) / T) * w ((p'.2 - p'.1) / T) * cov4 p.2 p.1 p'.2 p'.1) q.2) q.1 := by
    dsimp only [G]
    by_cases hp1 : q.1 ∈ Tri
    · rw [Set.indicator_of_mem hp1]
      by_cases hp2 : q.2 ∈ Tri
      · rw [Set.indicator_of_mem hp2]
        have hF1 (ω : Ω) : F q.1 ω =
            w ((q.1.2 - q.1.1) / T) * (R (X q.1.2 ω) * S_obs (X q.1.1 ω)) := by
          simp [F, hp1]
        have hF2 (ω : Ω) : F q.2 ω =
            w ((q.2.2 - q.2.1) / T) * (R (X q.2.2 ω) * S_obs (X q.2.1 ω)) := by
          simp [F, hp2]
        have h12 : (fun ω ↦ F q.1 ω * F q.2 ω) = fun ω ↦
            (w ((q.1.2 - q.1.1) / T) * w ((q.2.2 - q.2.1) / T)) *
              (R (X q.1.2 ω) * S_obs (X q.1.1 ω) * R (X q.2.2 ω) * S_obs (X q.2.1 ω)) := by
          ext ω; rw [hF1, hF2]; ring
        simp_rw [h12, hF1, hF2, integral_const_mul]
        dsimp only [cov4]; ring
      · rw [Set.indicator_of_notMem hp2]
        have hF20 : (fun ω ↦ F q.2 ω) = fun _ ↦ 0 := funext fun ω ↦ by simp [F, hp2]
        simp [hF20]
    · rw [Set.indicator_of_notMem hp1]
      have hF10 : (fun ω ↦ F q.1 ω) = fun _ ↦ 0 := funext fun ω ↦ by simp [F, hp1]
      simp [hF10]
  rw [hvar_eq]
  let K (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
    Tri.indicator (fun p ↦ Tri.indicator (fun p' ↦
      w ((p.2 - p.1) / T) * w ((p'.2 - p'.1) / T) * cov4 p.2 p.1 p'.2 p'.1) q.2) q.1
  have hGK : G = K := funext hG_eq
  have hK_int4 : Integrable K (μ2.prod μ2) := hGK ▸ hG_int
  rw [hGK]
  change (∫ q : (ℝ × ℝ) × (ℝ × ℝ), K q ∂(μ2.prod μ2)) = _
  rw [integral_prod _ hK_int4]
  rw [integral_prod_symm _ hK_int4.integral_prod_left, intervalIntegral.integral_of_le hT.le]
  dsimp only [μT]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [intervalIntegral.integral_of_le ht.1.le]
  have hcongr_s : ∀ s ∈ Set.Ioc (0 : ℝ) T,
      (∫ p' : ℝ × ℝ, K ((s, t), p') ∂μ2) =
        (Set.Iic t).indicator (fun s' ↦ ∫ t' in (0 : ℝ)..T, ∫ s'' in (0 : ℝ)..t',
          w ((t - s') / T) * w ((t' - s'') / T) * cov4 t s' t' s'') s := by
    intro s hs
    by_cases hst : s ≤ t
    · rw [Set.indicator_of_mem hst]
      have hK_int : Integrable (fun p' : ℝ × ℝ ↦ K ((s, t), p')) μ2 := by
        have hm_cov : Measurable (fun p' : ℝ × ℝ ↦ cov4 t s p'.2 p'.1) := by
          have hm_q : Measurable (Function.uncurry fun (p' : ℝ × ℝ) (ω : Ω) ↦
              R (X t ω) * S_obs (X s ω) * R (X p'.2 ω) * S_obs (X p'.1 ω)) :=
            (((hR_meas.comp (hX_meas.comp (measurable_const.prodMk measurable_snd))).mul
              (hS_meas.comp (hX_meas.comp (measurable_const.prodMk measurable_snd)))).mul
              (hR_meas.comp (hX_meas.comp (measurable_fst.snd.prodMk measurable_snd)))).mul
              (hS_meas.comp (hX_meas.comp (measurable_fst.fst.prodMk measurable_snd)))
          have hm_p1 : Measurable (Function.uncurry fun (p' : ℝ × ℝ) (ω : Ω) ↦
              R (X p'.2 ω) * S_obs (X p'.1 ω)) :=
            (hR_meas.comp (hX_meas.comp (measurable_fst.snd.prodMk measurable_snd))).mul
              (hS_meas.comp (hX_meas.comp (measurable_fst.fst.prodMk measurable_snd)))
          have hI1 := (hm_q.stronglyMeasurable.integral_prod_right (ν := P)).measurable
          have hI2 := (hm_p1.stronglyMeasurable.integral_prod_right (ν := P)).measurable
          exact hI1.sub (measurable_const.mul hI2)
        have hm : Measurable (fun p' : ℝ × ℝ ↦ K ((s, t), p')) := by
          have hmw : Measurable (fun p' : ℝ × ℝ ↦
              w ((t - s) / T) * w ((p'.2 - p'.1) / T) * cov4 t s p'.2 p'.1) :=
            (measurable_const.mul
              (hw_meas.comp ((measurable_snd.sub measurable_fst).div_const T))).mul hm_cov
          have hEq : (fun p' : ℝ × ℝ ↦ K ((s, t), p')) =
              Tri.indicator (fun p' ↦ w ((t - s) / T) * w ((p'.2 - p'.1) / T) *
                cov4 t s p'.2 p'.1) := by
            ext p'; dsimp only [K, Set.indicator]
            have hs_mem : (s, t) ∈ Tri := hst
            by_cases hp' : p' ∈ Tri <;> simp [hs_mem, hp']
          rw [hEq]
          exact hmw.indicator hTri_meas
        have hp_ae : ∀ᵐ p' : ℝ × ℝ ∂μ2, p'.1 ∈ Set.Ioc 0 T ∧ p'.2 ∈ Set.Ioc 0 T := by
          dsimp only [μ2, μT]; rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        refine (integrable_const (M_w ^ 2 * (2 * M_R ^ 2 * M_S ^ 2))).mono'
          hm.aestronglyMeasurable (hp_ae.mono fun p' hp' ↦ ?_)
        have hw1 : |w ((t - s) / T)| ≤ M_w := hw_bdd _
          ⟨div_nonneg (sub_nonneg.mpr hst) hT.le, (div_le_one hT).mpr (by linarith [hs.1, ht.2])⟩
        have hcov_bd : |cov4 t s p'.2 p'.1| ≤ 2 * M_R ^ 2 * M_S ^ 2 := by
          have h4 : |∫ ω, R (X t ω) * S_obs (X s ω) * R (X p'.2 ω) * S_obs (X p'.1 ω) ∂P| ≤
              M_R ^ 2 * M_S ^ 2 := by
            have hi : Integrable (fun ω ↦
                R (X t ω) * S_obs (X s ω) * R (X p'.2 ω) * S_obs (X p'.1 ω)) P :=
              (integrable_const (M_R ^ 2 * M_S ^ 2)).mono'
                (((((hR_meas.comp (hX_meas.comp (measurable_const.prodMk measurable_id))).mul
                  (hS_meas.comp (hX_meas.comp (measurable_const.prodMk measurable_id)))).mul
                  (hR_meas.comp (hX_meas.comp (measurable_const.prodMk measurable_id)))).mul
                  (hS_meas.comp
                    (hX_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
                (.of_forall fun ω ↦ by
                  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
                  calc |R (X t ω)| * |S_obs (X s ω)| * |R (X p'.2 ω)| * |S_obs (X p'.1 ω)|
                      ≤ M_R * M_S * M_R * M_S := by
                        exact mul_le_mul (mul_le_mul (mul_le_mul (hR_bdd _) (hS_bdd _)
                          (abs_nonneg _) hMR) (hR_bdd _) (abs_nonneg _) (mul_nonneg hMR hMS))
                          (hS_bdd _) (abs_nonneg _) (mul_nonneg (mul_nonneg hMR hMS) hMR)
                    _ = M_R ^ 2 * M_S ^ 2 := by ring)
            calc |∫ ω, R (X t ω) * S_obs (X s ω) * R (X p'.2 ω) * S_obs (X p'.1 ω) ∂P|
                ≤ ∫ ω, |R (X t ω) * S_obs (X s ω) * R (X p'.2 ω) * S_obs (X p'.1 ω)| ∂P :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _ : Ω, M_R ^ 2 * M_S ^ 2 ∂P :=
                  integral_mono hi.abs (integrable_const _) fun ω ↦ by
                    rw [abs_mul, abs_mul, abs_mul]
                    calc |R (X t ω)| * |S_obs (X s ω)| * |R (X p'.2 ω)| * |S_obs (X p'.1 ω)|
                        ≤ M_R * M_S * M_R * M_S :=
                          mul_le_mul (mul_le_mul (mul_le_mul (hR_bdd _) (hS_bdd _)
                            (abs_nonneg _) hMR) (hR_bdd _) (abs_nonneg _) (mul_nonneg hMR hMS))
                            (hS_bdd _) (abs_nonneg _) (mul_nonneg (mul_nonneg hMR hMS) hMR)
                      _ = M_R ^ 2 * M_S ^ 2 := by ring
              _ = M_R ^ 2 * M_S ^ 2 := by simp [integral_const, probReal_univ]
          have h2p (a b : ℝ) : |∫ ω, R (X a ω) * S_obs (X b ω) ∂P| ≤ M_R * M_S := by
            have hi : Integrable (fun ω ↦ R (X a ω) * S_obs (X b ω)) P :=
              (integrable_const (M_R * M_S)).mono'
                (((hR_meas.comp (hX_meas.comp (measurable_const.prodMk measurable_id))).mul
                  (hS_meas.comp
                    (hX_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
                (.of_forall fun ω ↦ by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul (hR_bdd _) (hS_bdd _) (abs_nonneg _) hMR)
            calc |∫ ω, R (X a ω) * S_obs (X b ω) ∂P|
                ≤ ∫ ω, |R (X a ω) * S_obs (X b ω)| ∂P := abs_integral_le_integral_abs
              _ ≤ ∫ _ : Ω, M_R * M_S ∂P := integral_mono hi.abs (integrable_const _) fun ω ↦ by
                  rw [abs_mul]; exact mul_le_mul (hR_bdd _) (hS_bdd _) (abs_nonneg _) hMR
              _ = M_R * M_S := by simp [integral_const, probReal_univ]
          dsimp only [cov4]
          calc |∫ ω, R (X t ω) * S_obs (X s ω) * R (X p'.2 ω) * S_obs (X p'.1 ω) ∂P -
                  (∫ ω, R (X t ω) * S_obs (X s ω) ∂P) *
                    (∫ ω, R (X p'.2 ω) * S_obs (X p'.1 ω) ∂P)|
              ≤ |∫ ω, R (X t ω) * S_obs (X s ω) * R (X p'.2 ω) * S_obs (X p'.1 ω) ∂P| +
                  |(∫ ω, R (X t ω) * S_obs (X s ω) ∂P) *
                    (∫ ω, R (X p'.2 ω) * S_obs (X p'.1 ω) ∂P)| := abs_sub _ _
            _ ≤ M_R ^ 2 * M_S ^ 2 + (M_R * M_S) * (M_R * M_S) := by
                rw [abs_mul]
                exact add_le_add h4 (mul_le_mul (h2p t s) (h2p p'.2 p'.1) (abs_nonneg _)
                  (mul_nonneg hMR hMS))
            _ = 2 * M_R ^ 2 * M_S ^ 2 := by ring
        dsimp only [K]; by_cases hpt' : p' ∈ Tri
        · have hmem1 : (s, t) ∈ Tri := hst
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hpt', Real.norm_eq_abs,
            abs_mul, abs_mul]
          have hw2 : |w ((p'.2 - p'.1) / T)| ≤ M_w := hw_bdd _
            ⟨div_nonneg (sub_nonneg.mpr hpt') hT.le,
              (div_le_one hT).mpr (by linarith [hp'.1.1, hp'.2.2])⟩
          calc |w ((t - s) / T)| * |w ((p'.2 - p'.1) / T)| * |cov4 t s p'.2 p'.1|
              ≤ M_w * M_w * (2 * M_R ^ 2 * M_S ^ 2) :=
                mul_le_mul (mul_le_mul hw1 hw2 (abs_nonneg _) hMw) hcov_bd (abs_nonneg _)
                  (mul_nonneg hMw hMw)
            _ = M_w ^ 2 * (2 * M_R ^ 2 * M_S ^ 2) := by ring
        · have hmem1 : (s, t) ∈ Tri := hst
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hpt', norm_zero]
          positivity
      rw [integral_prod_symm _ hK_int, intervalIntegral.integral_of_le hT.le]
      dsimp only [μT]
      refine setIntegral_congr_fun measurableSet_Ioc fun t' ht' ↦ ?_
      rw [intervalIntegral.integral_of_le ht'.1.le]
      have hpt_s' : (fun s' : ℝ ↦ K ((s, t), (s', t'))) =
          (Set.Iic t').indicator (fun s' ↦
            w ((t - s) / T) * w ((t' - s') / T) * cov4 t s t' s') := by
        ext s'; by_cases hs' : s' ≤ t' <;> simp [K, Tri, hst, hs']
      have hinter' : Set.Ioc 0 T ∩ Set.Iic t' = Set.Ioc 0 t' := by
        ext s'; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht'.2⟩, h.2⟩⟩
      rw [hpt_s', setIntegral_indicator measurableSet_Iic, hinter']
    · rw [Set.indicator_of_notMem hst]
      have h0 : (fun p' : ℝ × ℝ ↦ K ((s, t), p')) = fun _ ↦ 0 := by
        ext p'; simp [K, Tri, hst]
      rw [h0, integral_zero]
  have hinter : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr_s,
    setIntegral_indicator measurableSet_Iic, hinter]

/-- **Asymptotic variance limit of the empirical Einstein estimator (L1530–1533)**:
for $K > 0$ independent stationary Markov trajectories $X^1, \dots, X^K$ with invariant
probability measure $\pi$, Markov transition semigroup $P_{\mathrm{semi}}$ agreeing on $L^2_0(\pi)$
with an exponentially decaying semigroup $T_0$, bounded measurable centered observables $R, S$,
and bounded measurable lag weight $w$ continuous on $[0, 1]$,
$$\lim_{T \to +\infty} \mathbb{V}\!\left[\widehat{\alpha}_{K,T}^{\mathrm{Ein}}\right]
= \frac{4}{K}\left(\int_0^1 (1 - u)\,w(u)^2\,\mathrm{d}u\right)
\langle R, -\mathcal{L}_0^{-1} R \rangle_{L^2(\pi)}
\langle S, -\mathcal{L}_0^{-1} S \rangle_{L^2(\pi)}.$$ -/
theorem einsteinEstimator_var_limit {S_st Ω : Type*} [MeasurableSpace S_st]
    {mΩ : MeasurableSpace Ω}
    (π : Measure S_st) [IsProbabilityMeasure π] (P : Measure Ω) [IsProbabilityMeasure P]
    {K : ℕ} (hK : 0 < K) (ℱ : Fin K → Filtration ℝ≥0 mΩ) (X : Fin K → ℝ → Ω → S_st)
    (hX_adapt : ∀ k : Fin K, ∀ t : ℝ, 0 ≤ t → Measurable[(ℱ k) t.toNNReal] (X k t))
    (hX_meas : ∀ k : Fin K, Measurable (fun p : ℝ × Ω ↦ X k p.1 p.2))
    (hlaw : ∀ k : Fin K, ∀ t : ℝ, 0 ≤ t → HasLaw (X k t) π P)
    (P_semi : ℝ → Kernel S_st S_st) (hP : IsMarkovSemigroup P_semi)
    (hmarkov : ∀ k : Fin K, ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → ∀ ⦃g : S_st → ℝ⦄, Measurable g →
      (∃ M, ∀ x, |g x| ≤ M) →
      P[fun ω ↦ g (X k v ω) | (ℱ k) u.toNNReal] =ᵐ[P]
        fun ω ↦ (P_semi (v - u)).integralOp g (X k u ω))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C₀ M_w M_R M_S : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C₀)
    (hMw : 0 ≤ M_w) (hMR : 0 ≤ M_R) (hMS : 0 ≤ M_S)
    (hsem : ∀ ⦃f : S_st → ℝ⦄, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∫ x, f x ∂π = 0 →
      ∀ (f_lp : zeroMeanL2 π),
        ((f_lp : Lp ℝ 2 π) : S_st → ℝ) =ᵐ[π] f →
        ∀ t ≥ 0, (P_semi t).integralOp f =ᵐ[π]
          ((T₀.realOperator t f_lp : zeroMeanL2 π) : Lp ℝ 2 π))
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    (hw_cont : ContinuousOn w (Set.Icc 0 1))
    {R S_obs : S_st → ℝ} (hR_meas : Measurable R) (hS_meas : Measurable S_obs)
    (hR_bdd : ∀ x, |R x| ≤ M_R) (hS_bdd : ∀ x, |S_obs x| ≤ M_S)
    (hR_mean : ∫ x, R x ∂π = 0) (hS_mean : ∫ x, S_obs x ∂π = 0)
    (r s : zeroMeanL2 π)
    (hr_ae : ((r : Lp ℝ 2 π) : S_st → ℝ) =ᵐ[π] R)
    (hs_ae : ((s : Lp ℝ 2 π) : S_st → ℝ) =ᵐ[π] S_obs)
    (hind : ∀ T : ℝ, 0 < T → Set.Pairwise (Set.univ : Set (Fin K)) fun i j ↦
      (fun ω ↦ ∫ t in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t,
        w ((t - s') / T) * (R (X i t ω) * S_obs (X i s' ω))) ⟂ᵢ[P]
      (fun ω ↦ ∫ t in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t,
        w ((t - s') / T) * (R (X j t ω) * S_obs (X j s' ω)))) :
    Tendsto (fun T : ℝ ↦
        variance (fun ω ↦ einsteinEstimator K T w R S_obs (fun k t ↦ X k t ω)) P)
      atTop
      (𝓝 ((4 / (K : ℝ)) * (∫ u in (0 : ℝ)..1, (1 - u) * w u ^ 2) *
        ⟪(r : Lp ℝ 2 π),
          ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ *
        ⟪(s : Lp ℝ 2 π),
          ((-generatorInverse T₀ hκ hb s : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)) := by
  let cR : ℝ → ℝ := fun u ↦
    ⟪(r : Lp ℝ 2 π),
      ((T₀.realOperator (max u 0) r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ
  let cS : ℝ → ℝ := fun u ↦
    ⟪(s : Lp ℝ 2 π),
      ((T₀.realOperator (max u 0) s : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ
  have hcR_cont : Continuous cR := by
    have h1 : Continuous (fun u : ℝ ↦ max u (0 : ℝ)) := continuous_id.max continuous_const
    have h2 : Continuous (fun u : ℝ ↦ T₀.realOperator (max u 0) r) :=
      (T₀.realOperator_continuousOn_Ici r).comp_continuous h1 fun u ↦ le_max_right u 0
    exact continuous_const.inner (continuous_subtype_val.comp h2)
  have hcS_cont : Continuous cS := by
    have h1 : Continuous (fun u : ℝ ↦ max u (0 : ℝ)) := continuous_id.max continuous_const
    have h2 : Continuous (fun u : ℝ ↦ T₀.realOperator (max u 0) s) :=
      (T₀.realOperator_continuousOn_Ici s).comp_continuous h1 fun u ↦ le_max_right u 0
    exact continuous_const.inner (continuous_subtype_val.comp h2)
  have hcR_meas : Measurable cR := hcR_cont.measurable
  have hcS_meas : Measurable cS := hcS_cont.measurable
  have hC0_nn : 0 ≤ C₀ := zero_le_one.trans hb.one_le
  have hcR_bd : ∀ u ≥ 0, |cR u| ≤ (C₀ * ‖r‖ ^ 2) * Real.exp (-κ * u) := by
    intro u hu
    dsimp only [cR]
    rw [max_eq_left hu]
    have hcs := abs_real_inner_le_norm (r : Lp ℝ 2 π)
      ((T₀.realOperator u r : zeroMeanL2 π) : Lp ℝ 2 π)
    have hgr := hb.bound u hu
    have hrn : ‖((T₀.realOperator u r : zeroMeanL2 π) : Lp ℝ 2 π)‖ =
        ‖T₀.realOperator u r‖ := rfl
    have hop : ‖T₀.realOperator u r‖ ≤ C₀ * Real.exp (-κ * u) * ‖r‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hgr (norm_nonneg _))
    calc |⟪(r : Lp ℝ 2 π), ((T₀.realOperator u r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ|
        ≤ ‖(r : Lp ℝ 2 π)‖ * ‖T₀.realOperator u r‖ := by rwa [hrn] at hcs
      _ ≤ ‖r‖ * (C₀ * Real.exp (-κ * u) * ‖r‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = (C₀ * ‖r‖ ^ 2) * Real.exp (-κ * u) := by ring
  have hcS_bd : ∀ u ≥ 0, |cS u| ≤ (C₀ * ‖s‖ ^ 2) * Real.exp (-κ * u) := by
    intro u hu
    dsimp only [cS]
    rw [max_eq_left hu]
    have hcs := abs_real_inner_le_norm (s : Lp ℝ 2 π)
      ((T₀.realOperator u s : zeroMeanL2 π) : Lp ℝ 2 π)
    have hgr := hb.bound u hu
    have hsn : ‖((T₀.realOperator u s : zeroMeanL2 π) : Lp ℝ 2 π)‖ =
        ‖T₀.realOperator u s‖ := rfl
    have hop : ‖T₀.realOperator u s‖ ≤ C₀ * Real.exp (-κ * u) * ‖s‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hgr (norm_nonneg _))
    calc |⟪(s : Lp ℝ 2 π), ((T₀.realOperator u s : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ|
        ≤ ‖(s : Lp ℝ 2 π)‖ * ‖T₀.realOperator u s‖ := by rwa [hsn] at hcs
      _ ≤ ‖s‖ * (C₀ * Real.exp (-κ * u) * ‖s‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = (C₀ * ‖s‖ ^ 2) * Real.exp (-κ * u) := by ring
  have hcR_int_val : ∫ u in Set.Ioi (0 : ℝ), cR u =
      ⟪(r : Lp ℝ 2 π),
        ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
    have hgk := greenKubo_semigroup_eq_resolvent π T₀ hκ hb (r : Lp ℝ 2 π) r
    have hinv : (-generatorInverse T₀ hκ hb r : zeroMeanL2 π) =
        T₀.resolvent hb 0 (neg_lt_zero.mpr hκ) r := by
      rw [generatorInverse_apply_eq_neg_integral, neg_neg, T₀.resolvent_apply]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
    have hcongr : Set.EqOn cR
        (fun u ↦ ⟪(r : Lp ℝ 2 π), ((T₀.realOperator u r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)
        (Set.Ioi 0) := fun u hu ↦ by dsimp only [cR]; rw [max_eq_left hu.le]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hinv, hgk.2.2.1]
  have hcS_int_val : ∫ u in Set.Ioi (0 : ℝ), cS u =
      ⟪(s : Lp ℝ 2 π),
        ((-generatorInverse T₀ hκ hb s : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
    have hgk := greenKubo_semigroup_eq_resolvent π T₀ hκ hb (s : Lp ℝ 2 π) s
    have hinv : (-generatorInverse T₀ hκ hb s : zeroMeanL2 π) =
        T₀.resolvent hb 0 (neg_lt_zero.mpr hκ) s := by
      rw [generatorInverse_apply_eq_neg_integral, neg_neg, T₀.resolvent_apply]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
    have hcongr : Set.EqOn cS
        (fun u ↦ ⟪(s : Lp ℝ 2 π), ((T₀.realOperator u s : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)
        (Set.Ioi 0) := fun u hu ↦ by dsimp only [cS]; rw [max_eq_left hu.le]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hinv, hgk.2.2.1]
  let Z (k : Fin K) (T : ℝ) (ω : Ω) : ℝ :=
    ∫ t in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t, w ((t - s') / T) * (R (X k t ω) * S_obs (X k s' ω))
  let cov4 (k : Fin K) (t s' t' s'' : ℝ) : ℝ :=
    (∫ ω, R (X k t ω) * S_obs (X k s' ω) * R (X k t' ω) * S_obs (X k s'' ω) ∂P) -
      (∫ ω, R (X k t ω) * S_obs (X k s' ω) ∂P) *
        (∫ ω, R (X k t' ω) * S_obs (X k s'' ω) ∂P)
  have hZ_mem (k : Fin K) {T : ℝ} (hT : 0 < T) : MemLp (Z k T) 2 P :=
    (single_traj_einstein_variance_eq P (hX_meas k) hMw hMR hMS hw_meas hw_bdd hR_meas hS_meas
      hR_bdd hS_bdd hT).1
  have hZ_lim (k : Fin K) :
      Tendsto (fun T : ℝ ↦ T⁻¹ * T⁻¹ * variance (Z k T) P) atTop
        (𝓝 (4 * (∫ u in (0 : ℝ)..1, (1 - u) * w u ^ 2) *
          ⟪(r : Lp ℝ 2 π),
            ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ *
          ⟪(s : Lp ℝ 2 π),
            ((-generatorInverse T₀ hκ hb s : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)) := by
    have hcR_eq (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        ∫ ω, R (X k u ω) * R (X k v ω) ∂P = cR |u - v| :=
      corr_eq_semigroup_inner π P (ℱ k) (X k) (hX_adapt k) (hlaw k) P_semi hP (hmarkov k) T₀ hsem
        hMR hR_meas hR_bdd hR_mean r hr_ae hu hv
    have hcS_eq (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        ∫ ω, S_obs (X k u ω) * S_obs (X k v ω) ∂P = cS |u - v| :=
      corr_eq_semigroup_inner π P (ℱ k) (X k) (hX_adapt k) (hlaw k) P_semi hP (hmarkov k) T₀ hsem
        hMS hS_meas hS_bdd hS_mean s hs_ae hu hv
    have hcov4_bd : ∀ t s' t' s'' : ℝ, 0 ≤ s' → s' ≤ t → 0 ≤ s'' → s'' ≤ t' →
        |cov4 k t s' t' s'' - cR (|t - t'|) * cS (|s' - s''|)| ≤
          (7 * (max 1 C₀ * M_R * M_S) ^ 2) *
            Real.exp (-(κ / 3) * (max (max t t') (max s' s'') - min (min t t') (min s' s''))) :=
      markov_four_point_cumulant_simplex_le π P (ℱ k) (X k) (hX_adapt k) (hlaw k) P_semi hP
        (hmarkov k) T₀ hκ hb hsem hMR hMS hR_meas hS_meas hR_bdd hS_bdd hR_mean hS_mean cR cS
        hcR_eq hcS_eq
    have hcov4_meas : Measurable
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ cov4 k p.1.1 p.1.2 p.2.1 p.2.2) := by
      have hm_q : Measurable (Function.uncurry fun (p : (ℝ × ℝ) × (ℝ × ℝ)) (ω : Ω) ↦
          R (X k p.1.1 ω) * S_obs (X k p.1.2 ω) *
            R (X k p.2.1 ω) * S_obs (X k p.2.2 ω)) :=
        (((hR_meas.comp ((hX_meas k).comp (measurable_fst.fst.fst.prodMk measurable_snd))).mul
          (hS_meas.comp ((hX_meas k).comp (measurable_fst.fst.snd.prodMk measurable_snd)))).mul
          (hR_meas.comp ((hX_meas k).comp (measurable_fst.snd.fst.prodMk measurable_snd)))).mul
          (hS_meas.comp ((hX_meas k).comp (measurable_fst.snd.snd.prodMk measurable_snd)))
      have hm_p1 : Measurable (Function.uncurry fun (p : (ℝ × ℝ) × (ℝ × ℝ)) (ω : Ω) ↦
          R (X k p.1.1 ω) * S_obs (X k p.1.2 ω)) :=
        (hR_meas.comp ((hX_meas k).comp (measurable_fst.fst.fst.prodMk measurable_snd))).mul
          (hS_meas.comp ((hX_meas k).comp (measurable_fst.fst.snd.prodMk measurable_snd)))
      have hm_p2 : Measurable (Function.uncurry fun (p : (ℝ × ℝ) × (ℝ × ℝ)) (ω : Ω) ↦
          R (X k p.2.1 ω) * S_obs (X k p.2.2 ω)) :=
        (hR_meas.comp ((hX_meas k).comp (measurable_fst.snd.fst.prodMk measurable_snd))).mul
          (hS_meas.comp ((hX_meas k).comp (measurable_fst.snd.snd.prodMk measurable_snd)))
      exact (hm_q.stronglyMeasurable.integral_prod_right (ν := P)).measurable.sub
        ((hm_p1.stronglyMeasurable.integral_prod_right (ν := P)).measurable.mul
          (hm_p2.stronglyMeasurable.integral_prod_right (ν := P)).measurable)
    have hcov4_unif (t s' t' s'' : ℝ) : |cov4 k t s' t' s''| ≤ 2 * M_R ^ 2 * M_S ^ 2 := by
      have h4 : |∫ ω, R (X k t ω) * S_obs (X k s' ω) * R (X k t' ω) * S_obs (X k s'' ω) ∂P| ≤
          M_R ^ 2 * M_S ^ 2 := by
        have hi : Integrable (fun ω ↦
            R (X k t ω) * S_obs (X k s' ω) * R (X k t' ω) * S_obs (X k s'' ω)) P :=
          (integrable_const (M_R ^ 2 * M_S ^ 2)).mono'
            (((((hR_meas.comp ((hX_meas k).comp (measurable_const.prodMk measurable_id))).mul
              (hS_meas.comp ((hX_meas k).comp (measurable_const.prodMk measurable_id)))).mul
              (hR_meas.comp ((hX_meas k).comp (measurable_const.prodMk measurable_id)))).mul
              (hS_meas.comp
                ((hX_meas k).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
            (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
              calc |R (X k t ω)| * |S_obs (X k s' ω)| * |R (X k t' ω)| * |S_obs (X k s'' ω)|
                  ≤ M_R * M_S * M_R * M_S :=
                    mul_le_mul (mul_le_mul (mul_le_mul (hR_bdd _) (hS_bdd _)
                      (abs_nonneg _) hMR) (hR_bdd _) (abs_nonneg _) (mul_nonneg hMR hMS))
                      (hS_bdd _) (abs_nonneg _) (mul_nonneg (mul_nonneg hMR hMS) hMR)
                _ = M_R ^ 2 * M_S ^ 2 := by ring)
        calc |∫ ω, R (X k t ω) * S_obs (X k s' ω) * R (X k t' ω) * S_obs (X k s'' ω) ∂P|
            ≤ ∫ ω, |R (X k t ω) * S_obs (X k s' ω) * R (X k t' ω) * S_obs (X k s'' ω)| ∂P :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ : Ω, M_R ^ 2 * M_S ^ 2 ∂P :=
              integral_mono hi.abs (integrable_const _) fun ω ↦ by
                rw [abs_mul, abs_mul, abs_mul]
                calc |R (X k t ω)| * |S_obs (X k s' ω)| * |R (X k t' ω)| * |S_obs (X k s'' ω)|
                    ≤ M_R * M_S * M_R * M_S :=
                      mul_le_mul (mul_le_mul (mul_le_mul (hR_bdd _) (hS_bdd _)
                        (abs_nonneg _) hMR) (hR_bdd _) (abs_nonneg _) (mul_nonneg hMR hMS))
                        (hS_bdd _) (abs_nonneg _) (mul_nonneg (mul_nonneg hMR hMS) hMR)
                  _ = M_R ^ 2 * M_S ^ 2 := by ring
          _ = M_R ^ 2 * M_S ^ 2 := by simp [integral_const, probReal_univ]
      have h2p (a b : ℝ) : |∫ ω, R (X k a ω) * S_obs (X k b ω) ∂P| ≤ M_R * M_S := by
        have hi : Integrable (fun ω ↦ R (X k a ω) * S_obs (X k b ω)) P :=
          (integrable_const (M_R * M_S)).mono'
            (((hR_meas.comp ((hX_meas k).comp (measurable_const.prodMk measurable_id))).mul
              (hS_meas.comp
                ((hX_meas k).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
            (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hR_bdd _) (hS_bdd _) (abs_nonneg _) hMR)
        calc |∫ ω, R (X k a ω) * S_obs (X k b ω) ∂P|
            ≤ ∫ ω, |R (X k a ω) * S_obs (X k b ω)| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _ : Ω, M_R * M_S ∂P := integral_mono hi.abs (integrable_const _) fun ω ↦ by
              rw [abs_mul]; exact mul_le_mul (hR_bdd _) (hS_bdd _) (abs_nonneg _) hMR
          _ = M_R * M_S := by simp [integral_const, probReal_univ]
      dsimp only [cov4]
      calc |∫ ω, R (X k t ω) * S_obs (X k s' ω) * R (X k t' ω) * S_obs (X k s'' ω) ∂P -
              (∫ ω, R (X k t ω) * S_obs (X k s' ω) ∂P) *
                (∫ ω, R (X k t' ω) * S_obs (X k s'' ω) ∂P)|
          ≤ |∫ ω, R (X k t ω) * S_obs (X k s' ω) * R (X k t' ω) * S_obs (X k s'' ω) ∂P| +
              |(∫ ω, R (X k t ω) * S_obs (X k s' ω) ∂P) *
                (∫ ω, R (X k t' ω) * S_obs (X k s'' ω) ∂P)| := abs_sub _ _
        _ ≤ M_R ^ 2 * M_S ^ 2 + (M_R * M_S) * (M_R * M_S) := by
            rw [abs_mul]
            exact add_le_add h4 (mul_le_mul (h2p t s') (h2p t' s'') (abs_nonneg _)
              (mul_nonneg hMR hMS))
        _ = 2 * M_R ^ 2 * M_S ^ 2 := by ring
    have hwick := einstein_double_simplex_wick_limit hMw (by positivity) (by positivity)
      (by positivity) hκ hκ (by positivity : 0 < κ / 3) hw_meas hw_bdd hw_cont hcR_meas hcS_meas
      hcR_bd hcS_bd (cov4 k) hcov4_bd
      (fun T hT ↦ (clipped_pairing_quadII hMw (by positivity) hw_meas hw_bdd (cov4 k)
        hcov4_meas hcov4_unif hT).1)
      (fun T hT ↦ (clipped_pairing_quadII hMw (by positivity) hw_meas hw_bdd (cov4 k)
        hcov4_meas hcov4_unif hT).2.1)
      (fun T hT ↦ (clipped_pairing_quadII hMw (by positivity) hw_meas hw_bdd (cov4 k)
        hcov4_meas hcov4_unif hT).2.2.1)
      (fun T hT ↦ (clipped_pairing_quadII hMw (by positivity) hw_meas hw_bdd (cov4 k)
        hcov4_meas hcov4_unif hT).2.2.2)
    rw [hcR_int_val, hcS_int_val] at hwick
    refine hwick.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [(single_traj_einstein_variance_eq P (hX_meas k) hMw hMR hMS hw_meas hw_bdd hR_meas hS_meas
      hR_bdd hS_bdd hT).2]
  have hsum_lim : Tendsto (fun T : ℝ ↦
      ((K : ℝ)⁻¹) ^ 2 * ∑ k : Fin K, (T⁻¹ * T⁻¹ * variance (Z k T) P))
      atTop
      (𝓝 (((K : ℝ)⁻¹) ^ 2 * ∑ _ : Fin K,
        4 * (∫ u in (0 : ℝ)..1, (1 - u) * w u ^ 2) *
          ⟪(r : Lp ℝ 2 π),
            ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ *
          ⟪(s : Lp ℝ 2 π),
            ((-generatorInverse T₀ hκ hb s : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)) :=
    (tendsto_finsetSum Finset.univ fun k _ ↦ hZ_lim k).const_mul (((K : ℝ)⁻¹) ^ 2)
  have htarget_eq : ((K : ℝ)⁻¹) ^ 2 * ∑ _ : Fin K,
        4 * (∫ u in (0 : ℝ)..1, (1 - u) * w u ^ 2) *
          ⟪(r : Lp ℝ 2 π),
            ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ *
          ⟪(s : Lp ℝ 2 π),
            ((-generatorInverse T₀ hκ hb s : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ =
      (4 / (K : ℝ)) * (∫ u in (0 : ℝ)..1, (1 - u) * w u ^ 2) *
        ⟪(r : Lp ℝ 2 π),
          ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ *
        ⟪(s : Lp ℝ 2 π),
          ((-generatorInverse T₀ hκ hb s : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK_ne]
  rw [htarget_eq] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hest_fn : (fun ω ↦ einsteinEstimator K T w R S_obs (fun k t ↦ X k t ω)) =
      (T * (K : ℝ))⁻¹ • ∑ k : Fin K, Z k T := by
    ext ω; simp [einsteinEstimator_apply, Z, Finset.sum_apply, smul_eq_mul]
  rw [hest_fn, variance_smul,
    IndepFun.variance_sum (fun k _ ↦ hZ_mem k hT)
      (fun i _ j _ hij ↦ hind T hT (Set.mem_univ i) (Set.mem_univ j) hij),
    ← Finset.mul_sum]
  ring

end EinsteinVarianceLimit

end Papers.arxiv_2605_10507
