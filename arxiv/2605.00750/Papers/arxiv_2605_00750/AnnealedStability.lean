module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Herrera-Marín, "Quenched
   Amplification and Tail Shaping in Networked Systems with Memory and Regime Switching",
   arXiv:2605.00750 (v1), https://arxiv.org/abs/2605.00750. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Papers.arxiv_2605_00750.Indicators

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Susceptibility Energy Inequality and Finite-Horizon Annealed Boundedness

Formalizes the almost-everywhere differential norm inequality controlled by the instantaneous
operator susceptibility `S(t) = μ_2(A_{z(t)}^{(m(t))})`, exponential decay under strictly
negative susceptibility with zero forcing, deterministic finite-horizon Grönwall bounds under
uniform operator-norm bounds and `L^∞([0, T])` forcing, annealed expectation and `p`-th moment
boundedness on `[0, T]`, and inductive variation-of-constants concatenation across switching
partitions with `L^1([0, T])` forcing.

## Main declarations

* `Papers.«arxiv-2605.00750».ae_deriv_norm_le_susceptibility_mul_norm_add_forcing`,
  `norm_le_exp_neg_mul_of_susceptibility_le`: differential energy inequality and exponential
  decay on intervals of negative susceptibility.
* `UniformOpNormBound`, `uniformOpNormBound_def`, `uniformOpNormBound_iff`: uniform operator-norm
  bound across regimes and control modes.
* `norm_le_of_integrableOn_forcing`, `pathwise_bound_of_uniformOpNormBound`,
  `sSup_norm_le_of_uniformOpNormBound`, `energy_le_of_uniformOpNormBound`,
  `burstSize_le_of_uniformOpNormBound`, `integrable_norm_of_uniformOpNormBound`,
  `expected_norm_le_of_uniformOpNormBound`, `bddAbove_expected_norm_of_uniformOpNormBound`,
  `integrable_energy_of_integrable_norm`, `bddAbove_expected_energy_of_uniformOpNormBound`,
  `annealed_boundedness_of_uniformOpNormBound`,
  `expected_norm_rpow_le_of_uniformOpNormBound`,
  `bddAbove_expected_norm_rpow_of_uniformOpNormBound`:
  deterministic finite-horizon pathwise and annealed bounds.
* `variationOfConstants_concat_bound`, `variationOfConstants_norm_le_on_Icc`,
  `exists_uniform_exp_bound_of_finite`, `expected_norm_le_of_l1_forcing`,
  `annealed_boundedness_of_l1_forcing`: variation-of-constants concatenation across switching
  times and finite-horizon annealed boundedness for `L^1` forcing.

## Source correspondence

* `arxiv_Physica_mathDS.tex` (`arXiv:2605.00750v1`):
  `\label{lem:energy_ineq}`, `\label{eq:energy_ineq}`, `\label{ass:uniform_opnorm}`,
  `\label{thm:finite_horizon_bound}`, `\label{eq:pathwise_bound}`, `\label{eq:annealed_bound}`,
  `\label{thm:annealed}`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2605_00750

/-! ### 1. Differential Energy Inequality Controlled by Operator Susceptibility -/

section EnergyInequality

variable {n K : ℕ}

/-- Almost-everywhere differential norm inequality controlled by the instantaneous susceptibility:
along any Carathéodory solution `X` on `[0, T]`, for a.e. `t ∈ [0, T]`,
`deriv (fun s ↦ ‖X s‖) t ≤ susceptibilityPath Apath t * ‖X t‖ + ‖embedState (f t)‖`. -/
theorem ae_deriv_norm_le_susceptibility_mul_norm_add_forcing
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hT : 0 ≤ T)
    (hX : IsLiftedODESol Apath f T X₀ X) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      deriv (fun s ↦ ‖X s‖) t ≤
        susceptibilityPath Apath t * ‖X t‖ + ‖embedState (K := K) (f t)‖ := by
  have hnorm_ac : AbsolutelyContinuousOnInterval (fun s ↦ ‖X s‖) 0 T :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hX.ac
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hX.ae_hasDerivAt,
    hnorm_ac.ae_differentiableAt] with t hderiv hdiff ht
  have hderiv_t :
      HasDerivAt X (Matrix.toLpCLM 2 (Apath t) (X t) + embedState (K := K) (f t)) t :=
    hderiv ht
  have hdiff_t : DifferentiableAt ℝ (fun s ↦ ‖X s‖) t :=
    hdiff (uIcc_of_le hT ▸ ht)
  have h1 := (ODE.deriv_norm_comp_bounds hderiv_t hdiff_t).2
  have h2 := NormedSpace.normTangentPos_add_le (X t)
    (Matrix.toLpCLM 2 (Apath t) (X t)) (embedState (K := K) (f t))
  have h3 := ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm
    (Matrix.toLpCLM 2 (Apath t)) (X t)
  have h4 := NormedSpace.normTangentPos_le_norm (X t) (embedState (K := K) (f t))
  rw [← Matrix.lpLogNorm_def, ← susceptibility_def, ← susceptibilityPath_apply] at h3
  linarith

/-- Exponential contraction on any subinterval `[a, b] ⊆ [0, T]` where
`susceptibilityPath Apath t ≤ -σ` and the forcing vanishes a.e.:
`‖X t‖ ≤ Real.exp (-σ * (t - a)) * ‖X a‖` for all `t ∈ [a, b]`. -/
theorem norm_le_exp_neg_mul_of_susceptibility_le
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol Apath f T X₀ X)
    {a b σ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hA_meas : AEStronglyMeasurable (fun t ↦ Matrix.toLpCLM 2 (Apath t))
      (volume.restrict (Icc a b)))
    (hA_int : IntegrableOn (fun t ↦ ‖Matrix.toLpCLM 2 (Apath t)‖) (Icc a b))
    (hS : ∀ t ∈ Icc a b, susceptibilityPath Apath t ≤ -σ)
    (hf0 : ∀ᵐ t ∂volume.restrict (Icc a b), f t = 0) :
    ∀ t ∈ Icc a b, ‖X t‖ ≤ Real.exp (-σ * (t - a)) * ‖X a‖ := by
  have hsub_ab : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hX_ac_ab : AbsolutelyContinuousOnInterval X a b :=
    hX.ac.mono (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]; exact hsub_ab)
  have he0 : embedState (K := K) (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
    rw [embedState_def, map_zero]
  have hX_deriv_ab : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt X (Matrix.toLpCLM 2 (Apath t) (X t)) t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ab hX.ae_hasDerivAt, hf0]
      with t ht hft
    simpa only [hft, he0, add_zero] using ht
  have hlog_int : IntegrableOn (fun s ↦ susceptibilityPath Apath s) (Icc a b) := by
    have h := ODE.integrableOn_logNorm hA_meas hA_int
    simpa only [← Matrix.lpLogNorm_def, ← susceptibility_def, ← susceptibilityPath_apply] using h
  intro t ht
  have hcl := ODE.norm_le_mul_exp_integral_logNorm hab hA_meas hA_int hX_ac_ab hX_deriv_ab t ht
  have hlog_ii : IntervalIntegrable (fun s ↦ susceptibilityPath Apath s) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hlog_int.mono_set (Icc_subset_Icc_right ht.2))
  have hint_le : (∫ s in a..t, (Matrix.toLpCLM 2 (Apath s)).logNorm) ≤ -σ * (t - a) := by
    have hmono := intervalIntegral.integral_mono_on ht.1 hlog_ii intervalIntegrable_const
      (fun s hs ↦ hS s ⟨hs.1, hs.2.trans ht.2⟩)
    simp only [← Matrix.lpLogNorm_def, ← susceptibility_def, ← susceptibilityPath_apply,
      intervalIntegral.integral_const, smul_eq_mul] at hmono ⊢
    linarith
  calc ‖X t‖
    _ ≤ ‖X a‖ * Real.exp (∫ s in a..t, (Matrix.toLpCLM 2 (Apath s)).logNorm) := hcl
    _ ≤ ‖X a‖ * Real.exp (-σ * (t - a)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (norm_nonneg _)
    _ = Real.exp (-σ * (t - a)) * ‖X a‖ := mul_comm _ _

end EnergyInequality

/-! ### 2. Uniform Operator-Norm Bound and Deterministic Finite-Horizon Estimates -/

section DeterministicBound

/-- Uniform operator-norm bound `‖A_i^(m)‖₂ ≤ A_star` across all regimes `i ∈ Z` and modes `m ∈ M`.
-/
def UniformOpNormBound {Z M : Type*} {n K : ℕ}
    (A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ) (A_star : ℝ) : Prop :=
  ∀ (i : Z) (m : M), ‖Matrix.toLpCLM 2 (A i m)‖ ≤ A_star

/-- Definitional unfolding of `UniformOpNormBound`. -/
theorem uniformOpNormBound_def {Z M : Type*} {n K : ℕ}
    (A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ) (A_star : ℝ) :
    UniformOpNormBound A A_star =
      (∀ (i : Z) (m : M), ‖Matrix.toLpCLM 2 (A i m)‖ ≤ A_star) := by rfl

@[simp]
theorem uniformOpNormBound_iff {Z M : Type*} {n K : ℕ}
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ} :
    UniformOpNormBound A A_star ↔
      ∀ (i : Z) (m : M), ‖Matrix.toLpCLM 2 (A i m)‖ ≤ A_star := by rfl

variable {n K : ℕ}

/-- Deterministic finite-horizon Grönwall norm bound for `L^1([0, T])` forcing whenever the
switched operator path satisfies `‖Apath t‖₂ ≤ A_star` on `[0, T]` with `0 ≤ A_star`. -/
theorem norm_le_of_integrableOn_forcing
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T A_star : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hT : 0 ≤ T) (hA_star : 0 ≤ A_star)
    (hA_bdd : ∀ t ∈ Icc 0 T, ‖Matrix.toLpCLM 2 (Apath t)‖ ≤ A_star)
    (hf_int : IntegrableOn f (Icc 0 T))
    (hX : IsLiftedODESol Apath f T X₀ X) :
    ∀ t ∈ Icc 0 T, ‖X t‖ ≤ (‖X₀‖ + ∫ s in (0 : ℝ)..T, ‖f s‖) * Real.exp (A_star * T) := by
  let rhs : ℝ → EuclideanSpace ℝ (LiftedIdx n K) :=
    fun s ↦ Matrix.toLpCLM 2 (Apath s) (X s) + embedState (K := K) (f s)
  have hrhs_ii : IntervalIntegrable rhs volume 0 T := by
    refine hX.ac.intervalIntegrable_of_ae_hasDerivAt ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hX.ae_hasDerivAt] with s hs hmem
    exact hs (uIcc_of_le hT ▸ uIoc_subset_uIcc hmem)
  have hrhs_int : IntegrableOn rhs (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hrhs_ii
  have hX_int_eq : ∀ r ∈ Icc 0 T, X r = X₀ + ∫ s in (0 : ℝ)..r, rhs s := by
    have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hrhs_int).mp ⟨hX.ac, hX.ae_hasDerivAt⟩
    intro r hr
    simpa only [hX.initial] using heq r hr
  let C : ℝ := ‖X₀‖ + ∫ s in (0 : ℝ)..T, ‖f s‖
  have hC_nonneg : 0 ≤ C :=
    add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)
  have hf_norm_ii : IntervalIntegrable (fun s ↦ ‖f s‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hf_int.norm
  have hgronwall_hyp : ∀ r ∈ Icc 0 T, ‖X r‖ ≤ C + ∫ s in (0 : ℝ)..r, A_star * ‖X s‖ := by
    intro r hr
    have hsub_r : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
    have hrhs_ii_r : IntervalIntegrable rhs volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hrhs_int.mono_set hsub_r)
    have hAx_ii : IntervalIntegrable (fun s ↦ A_star * ‖X s‖) volume 0 r :=
      (continuousOn_const.mul (hX.continuousOn.mono hsub_r).norm).intervalIntegrable_of_Icc hr.1
    have hf_ii_r : IntervalIntegrable (fun s ↦ ‖f s‖) volume 0 r :=
      hf_norm_ii.mono_set (uIcc_of_le hr.1 ▸ uIcc_of_le hT ▸ hsub_r)
    have hpt : ∀ s ∈ Icc 0 r, ‖rhs s‖ ≤ A_star * ‖X s‖ + ‖f s‖ := fun s hs ↦ by
      calc ‖rhs s‖
        _ ≤ ‖Matrix.toLpCLM 2 (Apath s) (X s)‖ + ‖embedState (K := K) (f s)‖ := norm_add_le _ _
        _ ≤ ‖Matrix.toLpCLM 2 (Apath s)‖ * ‖X s‖ + ‖f s‖ := by
            rw [norm_embedState]
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ A_star * ‖X s‖ + ‖f s‖ := by
            gcongr
            exact hA_bdd s (hsub_r hs)
    have hint_rhs : ‖∫ s in (0 : ℝ)..r, rhs s‖ ≤
        (∫ s in (0 : ℝ)..r, A_star * ‖X s‖) + ∫ s in (0 : ℝ)..r, ‖f s‖ := by
      calc ‖∫ s in (0 : ℝ)..r, rhs s‖
        _ ≤ ∫ s in (0 : ℝ)..r, ‖rhs s‖ := intervalIntegral.norm_integral_le_integral_norm hr.1
        _ ≤ ∫ s in (0 : ℝ)..r, (A_star * ‖X s‖ + ‖f s‖) :=
            intervalIntegral.integral_mono_on hr.1 hrhs_ii_r.norm (hAx_ii.add hf_ii_r) hpt
        _ = (∫ s in (0 : ℝ)..r, A_star * ‖X s‖) + ∫ s in (0 : ℝ)..r, ‖f s‖ :=
            intervalIntegral.integral_add hAx_ii hf_ii_r
    have hf_le_T : (∫ s in (0 : ℝ)..r, ‖f s‖) ≤ ∫ s in (0 : ℝ)..T, ‖f s‖ :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hf_norm_ii
    calc ‖X r‖
      _ = ‖X₀ + ∫ s in (0 : ℝ)..r, rhs s‖ := by rw [hX_int_eq r hr]
      _ ≤ ‖X₀‖ + ‖∫ s in (0 : ℝ)..r, rhs s‖ := norm_add_le _ _
      _ ≤ ‖X₀‖ + ((∫ s in (0 : ℝ)..r, A_star * ‖X s‖) + ∫ s in (0 : ℝ)..r, ‖f s‖) := by
          gcongr
      _ ≤ C + ∫ s in (0 : ℝ)..r, A_star * ‖X s‖ := by
          dsimp only [C]; linarith
  have hgronwall := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hX.continuousOn.norm
    (integrableOn_const (hs := by simp [Real.volume_Icc]))
    (Eventually.of_forall fun _ ↦ hA_star) hgronwall_hyp
  intro t ht
  have hconst_int : (∫ _ in (0 : ℝ)..t, A_star) = A_star * t := by
    simp [intervalIntegral.integral_const, mul_comm]
  calc ‖X t‖
    _ ≤ C * Real.exp (∫ _ in (0 : ℝ)..t, A_star) := hgronwall t ht
    _ = C * Real.exp (A_star * t) := by rw [hconst_int]
    _ ≤ C * Real.exp (A_star * T) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA_star)) hC_nonneg

private lemma integral_norm_le_mul_eLpNormEssSup_embedState
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T))) :
    (∫ s in (0 : ℝ)..T, ‖f s‖) ≤
      T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
        (volume.restrict (Icc 0 T))).toReal := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hf_int : IntegrableOn f (Icc 0 T) := hf_mem.integrable le_top
  have hg_meas : AEStronglyMeasurable (fun s ↦ embedState (K := K) (f s)) μ := by
    simpa only [Function.comp_def, embedStateCLM_apply] using
      (embedStateCLM (n := n) (K := K)).continuous.comp_aestronglyMeasurable
        hf_mem.aestronglyMeasurable
  have hg_mem : MemLp (fun s ↦ embedState (K := K) (f s)) ⊤ μ :=
    hf_mem.of_le hg_meas (Eventually.of_forall fun s ↦ by rw [norm_embedState])
  have hg_ne_top : eLpNormEssSup (fun s ↦ embedState (K := K) (f s)) μ ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt eLpNormEssSup_le_eLpNorm_top hg_mem.eLpNorm_lt_top)
  let M_f : ℝ := (eLpNormEssSup (fun s ↦ embedState (K := K) (f s)) μ).toReal
  have hae_le : ∀ᵐ s ∂μ, ‖f s‖ ≤ M_f := by
    filter_upwards [ae_le_eLpNormEssSup
      (f := fun s ↦ embedState (K := K) (f s)) (μ := μ)] with s hs
    have h1 := ENNReal.toReal_mono hg_ne_top hs
    rwa [toReal_eNorm, norm_embedState] at h1
  have hmono := intervalIntegral.integral_mono_ae_restrict hT
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hf_int.norm)
    intervalIntegrable_const hae_le
  simpa [intervalIntegral.integral_const, mul_comm] using hmono

/-- Deterministic finite-horizon pathwise norm bound under `UniformOpNormBound` and `L^∞([0, T])`
forcing: for all `t ∈ [0, T]`,
`‖X t‖ ≤ (‖X₀‖ + T * ‖embedState ∘ f‖_{L^∞([0, T])}) * Real.exp (A_star * T)`. -/
theorem pathwise_bound_of_uniformOpNormBound
    {Z M : Type*}
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ}
    (hA : UniformOpNormBound A A_star) (hA_star : 0 ≤ A_star)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : ℝ → Z} {m : ℝ → M}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol (fun t ↦ A (z t) (m t)) f T X₀ X) :
    ∀ t ∈ Icc 0 T,
      ‖X t‖ ≤
        (‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
          (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T) := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp [Real.volume_Icc]⟩
  have hf_int : IntegrableOn f (Icc 0 T) := hf_mem.integrable le_top
  have hbound := norm_le_of_integrableOn_forcing hT hA_star
    (fun t _ ↦ (uniformOpNormBound_iff.mp hA) (z t) (m t)) hf_int hX
  have hint_le : (∫ s in (0 : ℝ)..T, ‖f s‖) ≤
      T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
        (volume.restrict (Icc 0 T))).toReal :=
    integral_norm_le_mul_eLpNormEssSup_embedState hT hf_mem
  intro t ht
  refine (hbound t ht).trans ?_
  gcongr

/-- Supremum form of the deterministic finite-horizon pathwise norm bound under `UniformOpNormBound`
and `L^∞([0, T])` forcing. -/
theorem sSup_norm_le_of_uniformOpNormBound
    {Z M : Type*}
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ}
    (hA : UniformOpNormBound A A_star) (hA_star : 0 ≤ A_star)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : ℝ → Z} {m : ℝ → M}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol (fun t ↦ A (z t) (m t)) f T X₀ X) :
    sSup ((fun t ↦ ‖X t‖) '' Icc 0 T) ≤
      (‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
        (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T) := by
  refine csSup_le ⟨‖X 0‖, 0, left_mem_Icc.mpr hT, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact pathwise_bound_of_uniformOpNormBound hA hA_star hT hf_mem hX t ht

/-- Deterministic finite-horizon bound on instantaneous network energy `energy X t` under
`UniformOpNormBound` and `L^∞([0, T])` forcing. -/
theorem energy_le_of_uniformOpNormBound
    {Z M : Type*}
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ}
    (hA : UniformOpNormBound A A_star) (hA_star : 0 ≤ A_star)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : ℝ → Z} {m : ℝ → M}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol (fun t ↦ A (z t) (m t)) f T X₀ X) :
    ∀ t ∈ Icc 0 T,
      energy X t ≤
        (‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
          (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T) := fun t ht ↦
  (energy_le_norm X t).trans (pathwise_bound_of_uniformOpNormBound hA hA_star hT hf_mem hX t ht)

/-- Deterministic finite-horizon bound on the burst observable `burstSize X T` under
`UniformOpNormBound` and `L^∞([0, T])` forcing. -/
theorem burstSize_le_of_uniformOpNormBound
    {Z M : Type*}
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ}
    (hA : UniformOpNormBound A A_star) (hA_star : 0 ≤ A_star)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : ℝ → Z} {m : ℝ → M}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol (fun t ↦ A (z t) (m t)) f T X₀ X) :
    burstSize X T ≤
      (‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
        (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T) :=
  burstSize_le_of_forall hT (energy_le_of_uniformOpNormBound hA hA_star hT hf_mem hX)

end DeterministicBound

/-! ### 3. Annealed Finite-Horizon Boundedness on Probability Spaces -/

section AnnealedBoundedness

variable {Ω Z M : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n K : ℕ}

/-- Integrability of sample-path norms `ω ↦ ‖X ω t‖` on `[0, T]` from `UniformOpNormBound`,
`L^∞([0, T])` forcing, and measurability of `ω ↦ X ω t`. -/
theorem integrable_norm_of_uniformOpNormBound
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ}
    (hA : UniformOpNormBound A A_star) (hA_star : 0 ≤ A_star)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → Z} {m : Ω → ℝ → M}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : ∀ ω : Ω, IsLiftedODESol (fun t ↦ A (z ω t) (m ω t)) f T X₀ (X ω))
    (hX_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ω ↦ X ω t) P) :
    ∀ t ∈ Icc 0 T, Integrable (fun ω ↦ ‖X ω t‖) P := by
  intro t ht
  let C_T : ℝ :=
    (‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
      (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T)
  refine (integrable_const C_T).mono' (hX_meas t ht).norm ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact pathwise_bound_of_uniformOpNormBound hA hA_star hT hf_mem (hX ω) t ht

/-- Pointwise expectation bound `∫ ω, ‖X ω t‖ ∂P ≤ C_T` for `t ∈ [0, T]` under `UniformOpNormBound`
and `L^∞([0, T])` forcing. -/
theorem expected_norm_le_of_uniformOpNormBound
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ}
    (hA : UniformOpNormBound A A_star) (hA_star : 0 ≤ A_star)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → Z} {m : Ω → ℝ → M}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : ∀ ω : Ω, IsLiftedODESol (fun t ↦ A (z ω t) (m ω t)) f T X₀ (X ω))
    (hX_int : ∀ t ∈ Icc 0 T, Integrable (fun ω ↦ ‖X ω t‖) P) :
    ∀ t ∈ Icc 0 T,
      ∫ ω, ‖X ω t‖ ∂P ≤
        (‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
          (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T) := by
  intro t ht
  let C_T : ℝ :=
    (‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
      (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T)
  have hmono := integral_mono (hX_int t ht) (integrable_const C_T)
    (fun ω ↦ pathwise_bound_of_uniformOpNormBound hA hA_star hT hf_mem (hX ω) t ht)
  simpa [C_T, integral_const, probReal_univ] using hmono

/-- Uniform finite-horizon annealed boundedness `sup_{t ∈ [0, T]} E‖X(t)‖₂ < ∞` under
`UniformOpNormBound` and `L^∞([0, T])` forcing. -/
theorem bddAbove_expected_norm_of_uniformOpNormBound
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ}
    (hA : UniformOpNormBound A A_star) (hA_star : 0 ≤ A_star)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → Z} {m : Ω → ℝ → M}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : ∀ ω : Ω, IsLiftedODESol (fun t ↦ A (z ω t) (m ω t)) f T X₀ (X ω))
    (hX_int : ∀ t ∈ Icc 0 T, Integrable (fun ω ↦ ‖X ω t‖) P) :
    BddAbove ((fun t ↦ ∫ ω, ‖X ω t‖ ∂P) '' Icc 0 T) := by
  refine ⟨(‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
    (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact expected_norm_le_of_uniformOpNormBound hA hA_star hT hf_mem hX hX_int t ht

omit [IsProbabilityMeasure P] in
/-- Integrability of instantaneous network energy `ω ↦ energy (X ω) t` from integrability of
`ω ↦ ‖X ω t‖` and a.e. strong measurability of `ω ↦ X ω t`. -/
theorem integrable_energy_of_integrable_norm
    {T : ℝ} {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ω ↦ X ω t) P)
    (hX_int : ∀ t ∈ Icc 0 T, Integrable (fun ω ↦ ‖X ω t‖) P) :
    ∀ t ∈ Icc 0 T, Integrable (fun ω ↦ energy (X ω) t) P := by
  intro t ht
  have he_meas : AEStronglyMeasurable (fun ω ↦ energy (X ω) t) P := by
    have hsb := (stateBlockCLM (n := n) (K := K)).continuous.comp_aestronglyMeasurable
      (hX_meas t ht)
    simpa only [energy_def, stateBlock_def] using hsb.norm
  refine (hX_int t ht).mono' he_meas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (energy_nonneg _ _)]
  exact energy_le_norm (X ω) t

/-- Uniform finite-horizon annealed boundedness of network energy `sup_{t ∈ [0, T]} E[E(t)] < ∞`
under `UniformOpNormBound` and `L^∞([0, T])` forcing. -/
theorem bddAbove_expected_energy_of_uniformOpNormBound
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ}
    (hA : UniformOpNormBound A A_star) (hA_star : 0 ≤ A_star)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → Z} {m : Ω → ℝ → M}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : ∀ ω : Ω, IsLiftedODESol (fun t ↦ A (z ω t) (m ω t)) f T X₀ (X ω))
    (hX_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ω ↦ X ω t) P)
    (hX_int : ∀ t ∈ Icc 0 T, Integrable (fun ω ↦ ‖X ω t‖) P) :
    BddAbove ((fun t ↦ ∫ ω, energy (X ω) t ∂P) '' Icc 0 T) := by
  let C_T : ℝ :=
    (‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
      (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T)
  have he_int := integrable_energy_of_integrable_norm hX_meas hX_int
  refine ⟨C_T, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hmono := integral_mono (he_int t ht) (integrable_const C_T)
    (fun ω ↦ energy_le_of_uniformOpNormBound hA hA_star hT hf_mem (hX ω) t ht)
  simpa [C_T, integral_const, probReal_univ] using hmono

/-- Combined finite-horizon annealed boundedness of both `‖X(t)‖₂` and `E(t)` under
`UniformOpNormBound`, `L^∞([0, T])` forcing, and measurability of `ω ↦ X ω t`. -/
theorem annealed_boundedness_of_uniformOpNormBound
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ}
    (hA : UniformOpNormBound A A_star) (hA_star : 0 ≤ A_star)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → Z} {m : Ω → ℝ → M}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : ∀ ω : Ω, IsLiftedODESol (fun t ↦ A (z ω t) (m ω t)) f T X₀ (X ω))
    (hX_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ω ↦ X ω t) P) :
    (∀ t ∈ Icc 0 T, ∫ ω, ‖X ω t‖ ∂P ≤
      (‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
        (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T)) ∧
    BddAbove ((fun t ↦ ∫ ω, ‖X ω t‖ ∂P) '' Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, Integrable (fun ω ↦ energy (X ω) t) P) ∧
    BddAbove ((fun t ↦ ∫ ω, energy (X ω) t ∂P) '' Icc 0 T) := by
  have hX_int := integrable_norm_of_uniformOpNormBound hA hA_star hT hf_mem hX hX_meas
  exact ⟨expected_norm_le_of_uniformOpNormBound hA hA_star hT hf_mem hX hX_int,
    bddAbove_expected_norm_of_uniformOpNormBound hA hA_star hT hf_mem hX hX_int,
    integrable_energy_of_integrable_norm hX_meas hX_int,
    bddAbove_expected_energy_of_uniformOpNormBound hA hA_star hT hf_mem hX hX_meas hX_int⟩

/-- Pointwise `p`-th moment bound `∫ ω, ‖X ω t‖ ^ p ∂P ≤ C_T ^ p` for `0 ≤ p` under
`UniformOpNormBound` and `L^∞([0, T])` forcing. -/
theorem expected_norm_rpow_le_of_uniformOpNormBound
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ}
    (hA : UniformOpNormBound A A_star) (hA_star : 0 ≤ A_star)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → Z} {m : Ω → ℝ → M}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : ∀ ω : Ω, IsLiftedODESol (fun t ↦ A (z ω t) (m ω t)) f T X₀ (X ω))
    {p : ℝ} (hp : 0 ≤ p)
    (hXp_int : ∀ t ∈ Icc 0 T, Integrable (fun ω ↦ ‖X ω t‖ ^ p) P) :
    ∀ t ∈ Icc 0 T,
      ∫ ω, ‖X ω t‖ ^ p ∂P ≤
        ((‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
          (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T)) ^ p := by
  intro t ht
  let C_T : ℝ :=
    (‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
      (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T)
  have hmono := integral_mono (hXp_int t ht) (integrable_const (C_T ^ p)) fun ω ↦
    Real.rpow_le_rpow (norm_nonneg _)
      (pathwise_bound_of_uniformOpNormBound hA hA_star hT hf_mem (hX ω) t ht) hp
  simpa [C_T, integral_const, probReal_univ] using hmono

/-- Uniform finite-horizon `p`-th moment boundedness `sup_{t ∈ [0, T]} E[‖X(t)‖₂^p] < ∞` for
`0 ≤ p` under `UniformOpNormBound` and `L^∞([0, T])` forcing. -/
theorem bddAbove_expected_norm_rpow_of_uniformOpNormBound
    {A : Z → M → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {A_star : ℝ}
    (hA : UniformOpNormBound A A_star) (hA_star : 0 ≤ A_star)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → Z} {m : Ω → ℝ → M}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : ∀ ω : Ω, IsLiftedODESol (fun t ↦ A (z ω t) (m ω t)) f T X₀ (X ω))
    {p : ℝ} (hp : 0 ≤ p)
    (hXp_int : ∀ t ∈ Icc 0 T, Integrable (fun ω ↦ ‖X ω t‖ ^ p) P) :
    BddAbove ((fun t ↦ ∫ ω, ‖X ω t‖ ^ p ∂P) '' Icc 0 T) := by
  refine ⟨((‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
    (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T)) ^ p, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact expected_norm_rpow_le_of_uniformOpNormBound hA hA_star hT hf_mem hX hp hXp_int t ht

end AnnealedBoundedness

/-! ### 4. Variation-of-Constants Concatenation and `L^1` Forcing Annealed Boundedness -/

section VariationConcatenation

variable {n K : ℕ}

private lemma isLiftedODESol_congr_ae_path {Z : Type*}
    {A : Z → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z₁ z₂ : ℝ → Z}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol (fun t ↦ A (z₁ t)) f T X₀ X)
    (hzz : ∀ᵐ t ∂volume.restrict (Icc 0 T), z₁ t = z₂ t) :
    IsLiftedODESol (fun t ↦ A (z₂ t)) f T X₀ X := by
  rw [isLiftedODESol_iff]
  refine ⟨hX.ac, hX.initial, ?_⟩
  filter_upwards [hX.ae_hasDerivAt, hzz] with t ht hzt
  simpa [hzt] using ht

private lemma variationOfConstants_step_norm_le {Z : Type*}
    {A : Z → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : ℝ → Z}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hf_int : IntegrableOn f (Icc 0 T))
    (hX : IsLiftedODESol (fun t ↦ A (z t)) f T X₀ X)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {i₀ : Z} (hconst_ioc : ∀ t ∈ Ioc a b, z t = i₀)
    {M_exp : ℝ}
    (hM_exp : ∀ s ∈ Icc 0 T, ‖NormedSpace.exp (s • Matrix.toLpCLM 2 (A i₀))‖ ≤ M_exp) :
    ‖X b‖ ≤ M_exp * (‖X a‖ + ∫ s in a..b, ‖f s‖) := by
  classical
  have hsub_ab : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha0 hbT
  let z' : ℝ → Z := fun t ↦ if t = a then i₀ else z t
  have hzz' : ∀ᵐ t ∂volume.restrict (Icc 0 T), z t = z' t := by
    have ha_null : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_mono Measure.restrict_le_self ha_null] with t hta
    simp [z', hta]
  have hconst_ab : ∀ t ∈ Icc a b, A (z' t) = A i₀ := by
    intro t ht
    by_cases hta : t = a
    · simp [z', hta]
    · simp [z', hta, hconst_ioc t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩]
  have hvoc := (isLiftedODESol_congr_ae_path hX hzz').eq_variationOfConstants_on
    hf_int ha0 hab hbT hconst_ab b ⟨hab, le_rfl⟩
  let Aclm : EuclideanSpace ℝ (LiftedIdx n K) →L[ℝ] EuclideanSpace ℝ (LiftedIdx n K) :=
    Matrix.toLpCLM 2 (A i₀)
  have hba_mem : b - a ∈ Icc 0 T := ⟨sub_nonneg.mpr hab, by linarith⟩
  have hterm1 : ‖NormedSpace.exp ((b - a) • Aclm) (X a)‖ ≤ M_exp * ‖X a‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM_exp (b - a) hba_mem) (norm_nonneg _))
  have hg_int_ab : IntegrableOn (fun s ↦ embedState (K := K) (f s)) (Icc a b) := by
    have h1 := (embedStateCLM (n := n) (K := K)).integrable_comp (hf_int.mono_set hsub_ab)
    simp only [embedStateCLM_apply] at h1
    exact h1
  have hint_phi : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((b - s) • Aclm) (embedState (K := K) (f s))) volume a b := by
    have hcont_exp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((b - s) • Aclm)) :=
      (differentiable_exp_smul_const ℝ Aclm).continuous.comp (continuous_const.sub continuous_id)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hcont_exp.continuousOn
    have hmeas : AEStronglyMeasurable
        (fun s ↦ NormedSpace.exp ((b - s) • Aclm) (embedState (K := K) (f s)))
        (volume.restrict (Icc a b)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hcont_exp.aestronglyMeasurable.prodMk hg_int_ab.aestronglyMeasurable)
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hg_int_ab.norm.const_mul (max C 0)).mono' hmeas ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖NormedSpace.exp ((b - s) • Aclm) (embedState (K := K) (f s))‖
      _ ≤ ‖NormedSpace.exp ((b - s) • Aclm)‖ * ‖embedState (K := K) (f s)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ max C 0 * ‖embedState (K := K) (f s)‖ :=
          mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (norm_nonneg _)
  have hf_ii_ab : IntervalIntegrable (fun s ↦ M_exp * ‖f s‖) volume a b :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hf_int.mono_set hsub_ab).norm).const_mul M_exp
  have hterm2 :
      ‖∫ s in a..b, NormedSpace.exp ((b - s) • Aclm) (embedState (K := K) (f s))‖ ≤
        M_exp * ∫ s in a..b, ‖f s‖ := by
    calc ‖∫ s in a..b, NormedSpace.exp ((b - s) • Aclm) (embedState (K := K) (f s))‖
      _ ≤ ∫ s in a..b,
            ‖NormedSpace.exp ((b - s) • Aclm) (embedState (K := K) (f s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ s in a..b, M_exp * ‖f s‖ := by
          refine intervalIntegral.integral_mono_on hab hint_phi.norm hf_ii_ab fun s hs ↦ ?_
          have hbs_mem : b - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
          calc ‖NormedSpace.exp ((b - s) • Aclm) (embedState (K := K) (f s))‖
            _ ≤ ‖NormedSpace.exp ((b - s) • Aclm)‖ * ‖embedState (K := K) (f s)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ M_exp * ‖f s‖ := by
                rw [norm_embedState]
                exact mul_le_mul_of_nonneg_right (hM_exp (b - s) hbs_mem) (norm_nonneg _)
      _ = M_exp * ∫ s in a..b, ‖f s‖ := intervalIntegral.integral_const_mul _ _
  calc ‖X b‖
    _ ≤ ‖NormedSpace.exp ((b - a) • Aclm) (X a)‖ +
          ‖∫ s in a..b, NormedSpace.exp ((b - s) • Aclm) (embedState (K := K) (f s))‖ := by
        rw [hvoc]; exact norm_add_le _ _
    _ ≤ M_exp * ‖X a‖ + M_exp * ∫ s in a..b, ‖f s‖ := add_le_add hterm1 hterm2
    _ = M_exp * (‖X a‖ + ∫ s in a..b, ‖f s‖) := by ring

/-- Inductive variation-of-constants concatenation bound along a monotone switching partition
`0 = t_0 ≤ t_1 ≤ ... ≤ t_N = T` with constant regimes `i_j` on `(t_j, t_{j+1}]` and uniform
matrix-exponential bound `1 ≤ M_exp` on `[0, T]`: for every `k ≤ N`,
`‖X (t_fn k)‖ ≤ M_exp ^ k * (‖X₀‖ + ∫ s in (0 : ℝ)..(t_fn k), ‖f s‖)`. -/
theorem variationOfConstants_concat_bound
    {Z : Type*}
    {A : Z → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : ℝ → Z}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hf_int : IntegrableOn f (Icc 0 T))
    (hX : IsLiftedODESol (fun t ↦ A (z t)) f T X₀ X)
    {N : ℕ} {t_fn : ℕ → ℝ} (ht0 : t_fn 0 = 0) (htN : t_fn N = T) (ht_mono : Monotone t_fn)
    {i_fn : ℕ → Z}
    (hreg : ∀ j < N, ∀ t ∈ Ioc (t_fn j) (t_fn (j + 1)), z t = i_fn j)
    {M_exp : ℝ} (hM_one : 1 ≤ M_exp)
    (hM_exp : ∀ (i : Z) (s : ℝ), s ∈ Icc 0 T →
      ‖NormedSpace.exp (s • Matrix.toLpCLM 2 (A i))‖ ≤ M_exp) :
    ∀ k ≤ N,
      ‖X (t_fn k)‖ ≤ M_exp ^ k * (‖X₀‖ + ∫ s in (0 : ℝ)..(t_fn k), ‖f s‖) := by
  have hf_norm_ii : IntervalIntegrable (fun s ↦ ‖f s‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hf_int.norm
  intro k hk
  induction k with
  | zero =>
    simp [ht0, hX.initial]
  | succ k ih =>
    have hkN : k ≤ N := Nat.le_of_succ_le hk
    have h_ih := ih hkN
    let a : ℝ := t_fn k
    let b : ℝ := t_fn (k + 1)
    have ha0 : 0 ≤ a := ht0 ▸ ht_mono (Nat.zero_le k)
    have hab : a ≤ b := ht_mono (Nat.le_succ k)
    have hbT : b ≤ T := htN ▸ ht_mono hk
    have hsub_ab : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha0 hbT
    have hXb_le := variationOfConstants_step_norm_le hf_int hX ha0 hab hbT
      (hreg k (Nat.lt_of_succ_le hk)) (hM_exp (i_fn k))
    have h_int_ab_nn : 0 ≤ ∫ s in a..b, ‖f s‖ :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
    have h_int_ab_le : (∫ s in a..b, ‖f s‖) ≤ M_exp ^ k * ∫ s in a..b, ‖f s‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hM_one) h_int_ab_nn
    have h_adj : (∫ s in (0 : ℝ)..a, ‖f s‖) + (∫ s in a..b, ‖f s‖) = ∫ s in (0 : ℝ)..b, ‖f s‖ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_norm_ii.mono_set
          (uIcc_of_le ha0 ▸ uIcc_of_le hT ▸ Icc_subset_Icc_right (hab.trans hbT)))
        (hf_norm_ii.mono_set (uIcc_of_le hab ▸ uIcc_of_le hT ▸ hsub_ab))
    have hM_nn : 0 ≤ M_exp := zero_le_one.trans hM_one
    calc ‖X b‖
      _ ≤ M_exp * (‖X a‖ + ∫ s in a..b, ‖f s‖) := hXb_le
      _ ≤ M_exp * (M_exp ^ k * (‖X₀‖ + ∫ s in (0 : ℝ)..a, ‖f s‖) +
            M_exp ^ k * ∫ s in a..b, ‖f s‖) :=
          mul_le_mul_of_nonneg_left (add_le_add h_ih h_int_ab_le) hM_nn
      _ = M_exp ^ (k + 1) * (‖X₀‖ + ((∫ s in (0 : ℝ)..a, ‖f s‖) + ∫ s in a..b, ‖f s‖)) := by
          rw [pow_succ']; ring
      _ = M_exp ^ (k + 1) * (‖X₀‖ + ∫ s in (0 : ℝ)..b, ‖f s‖) := by rw [h_adj]

/-- Global `[0, T]` norm bound via variation-of-constants concatenation along a monotone switching
partition `0 = t_0 ≤ t_1 ≤ ... ≤ t_N = T`. -/
theorem variationOfConstants_norm_le_on_Icc
    {Z : Type*}
    {A : Z → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : ℝ → Z}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hf_int : IntegrableOn f (Icc 0 T))
    (hX : IsLiftedODESol (fun t ↦ A (z t)) f T X₀ X)
    {N : ℕ} {t_fn : ℕ → ℝ} (ht0 : t_fn 0 = 0) (htN : t_fn N = T) (ht_mono : Monotone t_fn)
    {i_fn : ℕ → Z}
    (hreg : ∀ j < N, ∀ t ∈ Ioc (t_fn j) (t_fn (j + 1)), z t = i_fn j)
    {M_exp : ℝ} (hM_one : 1 ≤ M_exp)
    (hM_exp : ∀ (i : Z) (s : ℝ), s ∈ Icc 0 T →
      ‖NormedSpace.exp (s • Matrix.toLpCLM 2 (A i))‖ ≤ M_exp) :
    ∀ t ∈ Icc 0 T, ‖X t‖ ≤ M_exp ^ N * (‖X₀‖ + ∫ s in (0 : ℝ)..T, ‖f s‖) := by
  have hM_nn : 0 ≤ M_exp := zero_le_one.trans hM_one
  have hf_norm_ii : IntervalIntegrable (fun s ↦ ‖f s‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hf_int.norm
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have h_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖f s‖ :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
    calc ‖X 0‖
      _ = ‖X₀‖ := by rw [hX.initial]
      _ ≤ ‖X₀‖ + ∫ s in (0 : ℝ)..T, ‖f s‖ := le_add_of_nonneg_right h_nn
      _ ≤ M_exp ^ N * (‖X₀‖ + ∫ s in (0 : ℝ)..T, ‖f s‖) := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (one_le_pow₀ hM_one) (add_nonneg (norm_nonneg _) h_nn)
  · have hN_pos : 0 < N := by
      by_contra hN0
      have hN_eq : N = 0 := Nat.eq_zero_of_not_pos hN0
      subst hN_eq
      linarith [ht0, htN, ht.2]
    let S : Finset ℕ := (Finset.range N).filter fun j ↦ t_fn (j + 1) < t
    have hS_lt : ∀ j ∈ S, j < N := fun j hj ↦ Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    let k : ℕ := if hS : S.Nonempty then S.sup' hS id + 1 else 0
    have hkN : k < N := by
      dsimp only [k]
      split_ifs with hS
      · obtain ⟨j_max, hj_mem, hj_sup⟩ := Finset.exists_mem_eq_sup' hS id
        have hj_lt : j_max < N := hS_lt j_max hj_mem
        have hj_t : t_fn (j_max + 1) < t := (Finset.mem_filter.mp hj_mem).2
        have hj_ne : j_max + 1 ≠ N := by
          intro heq
          have : T < t := by rw [← htN, ← heq]; exact hj_t
          linarith [ht.2]
        rw [hj_sup]
        exact lt_of_le_of_ne (Nat.succ_le_of_lt hj_lt) hj_ne
      · exact hN_pos
    have htk_le : t_fn k ≤ t := by
      dsimp only [k]
      split_ifs with hS
      · obtain ⟨j_max, hj_mem, hj_sup⟩ := Finset.exists_mem_eq_sup' hS id
        rw [hj_sup]
        exact (Finset.mem_filter.mp hj_mem).2.le
      · rw [ht0]; exact ht.1
    have ht_le_k1 : t ≤ t_fn (k + 1) := by
      by_contra hlt
      push Not at hlt
      have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hlt⟩
      have hk_le : k ≤ S.sup' ⟨k, hk_mem⟩ id := Finset.le_sup' (f := id) hk_mem
      dsimp only [k] at hk_le
      split_ifs at hk_le with hS
      · omega
      · exact hS ⟨k, hk_mem⟩
    have hk0 : 0 ≤ t_fn k := ht0 ▸ ht_mono (Nat.zero_le k)
    have hconcat := variationOfConstants_concat_bound hT hf_int hX ht0 htN ht_mono hreg hM_one
      hM_exp k hkN.le
    have hstep := variationOfConstants_step_norm_le hf_int hX hk0 htk_le ht.2
      (fun s hs ↦ hreg k hkN s ⟨hs.1, hs.2.trans ht_le_k1⟩) (hM_exp (i_fn k))
    have hint_kt_nn : 0 ≤ ∫ s in (t_fn k)..t, ‖f s‖ :=
      intervalIntegral.integral_nonneg htk_le fun _ _ ↦ norm_nonneg _
    have hint_kt_le : (∫ s in (t_fn k)..t, ‖f s‖) ≤ M_exp ^ k * ∫ s in (t_fn k)..t, ‖f s‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hM_one) hint_kt_nn
    have h_adj :
        (∫ s in (0 : ℝ)..(t_fn k), ‖f s‖) + (∫ s in (t_fn k)..t, ‖f s‖) =
          ∫ s in (0 : ℝ)..t, ‖f s‖ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_norm_ii.mono_set
          (uIcc_of_le hk0 ▸ uIcc_of_le hT ▸ Icc_subset_Icc_right (htk_le.trans ht.2)))
        (hf_norm_ii.mono_set (uIcc_of_le htk_le ▸ uIcc_of_le hT ▸ Icc_subset_Icc hk0 ht.2))
    have hf_le_T : (∫ s in (0 : ℝ)..t, ‖f s‖) ≤ ∫ s in (0 : ℝ)..T, ‖f s‖ :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hf_norm_ii
    have hpow_le : M_exp ^ (k + 1) ≤ M_exp ^ N :=
      pow_le_pow_right₀ hM_one (Nat.succ_le_of_lt hkN)
    calc ‖X t‖
      _ ≤ M_exp * (‖X (t_fn k)‖ + ∫ s in (t_fn k)..t, ‖f s‖) := hstep
      _ ≤ M_exp * (M_exp ^ k * (‖X₀‖ + ∫ s in (0 : ℝ)..(t_fn k), ‖f s‖) +
            M_exp ^ k * ∫ s in (t_fn k)..t, ‖f s‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hconcat hint_kt_le) hM_nn
      _ = M_exp ^ (k + 1) * (‖X₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖) := by
          rw [pow_succ', ← h_adj]; ring
      _ ≤ M_exp ^ N * (‖X₀‖ + ∫ s in (0 : ℝ)..T, ‖f s‖) :=
          mul_le_mul hpow_le (add_le_add_right hf_le_T ‖X₀‖)
            (add_nonneg (norm_nonneg _)
              (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _))
            (pow_nonneg hM_nn N)

/-- For any finite regime set `Z`, the matrix exponential semigroups `s ↦ exp(s A_i)` admit a
uniform bound `1 ≤ M_exp` on `[0, T]`. -/
theorem exists_uniform_exp_bound_of_finite
    {Z : Type*} [Finite Z]
    (A : Z → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ) (T : ℝ) :
    ∃ M_exp : ℝ, 1 ≤ M_exp ∧
      ∀ (i : Z) (s : ℝ), s ∈ Icc 0 T →
        ‖NormedSpace.exp (s • Matrix.toLpCLM 2 (A i))‖ ≤ M_exp := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  have hex : ∀ i : Z, ∃ C : ℝ, ∀ s ∈ Icc 0 T,
      ‖NormedSpace.exp (s • Matrix.toLpCLM 2 (A i))‖ ≤ C := fun i ↦
    (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
      ((differentiable_exp_smul_const ℝ (Matrix.toLpCLM 2 (A i))).continuous.continuousOn)
  choose C hC using hex
  refine ⟨1 + ∑ i : Z, max (C i) 0, ?_, fun i s hs ↦ ?_⟩
  · linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ le_max_right (C i) 0]
  · have hi_le : max (C i) 0 ≤ ∑ j : Z, max (C j) 0 :=
      Finset.single_le_sum (fun j _ ↦ le_max_right (C j) 0) (Finset.mem_univ i)
    linarith [hC i s hs, le_max_left (C i) 0]

/-- Pointwise expectation bound on `[0, T]` for finite regime sets `Z` and `L^1([0, T])` forcing
without jump-count restrictions on the switching paths. -/
theorem expected_norm_le_of_l1_forcing
    {Ω Z : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype Z]
    {A : Z → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_int : IntegrableOn f (Icc 0 T))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → Z}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : ∀ ω : Ω, IsLiftedODESol (fun t ↦ A (z ω t)) f T X₀ (X ω))
    (hX_int : ∀ t ∈ Icc 0 T, Integrable (fun ω ↦ ‖X ω t‖) P) :
    ∀ t ∈ Icc 0 T,
      ∫ ω, ‖X ω t‖ ∂P ≤
        (‖X₀‖ + ∫ s in (0 : ℝ)..T, ‖f s‖) *
          Real.exp ((∑ i : Z, ‖Matrix.toLpCLM 2 (A i)‖) * T) := by
  let A_star : ℝ := ∑ i : Z, ‖Matrix.toLpCLM 2 (A i)‖
  have hA_star : 0 ≤ A_star := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hA_bdd : ∀ (ω : Ω) (s : ℝ), ‖Matrix.toLpCLM 2 (A (z ω s))‖ ≤ A_star := fun ω s ↦
    Finset.single_le_sum (f := fun i ↦ ‖Matrix.toLpCLM 2 (A i)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (z ω s))
  let C_T : ℝ := (‖X₀‖ + ∫ s in (0 : ℝ)..T, ‖f s‖) * Real.exp (A_star * T)
  intro t ht
  have hmono := integral_mono (hX_int t ht) (integrable_const C_T) fun ω ↦
    norm_le_of_integrableOn_forcing hT hA_star (fun s _ ↦ hA_bdd ω s) hf_int (hX ω) t ht
  simpa [C_T, A_star, integral_const, probReal_univ] using hmono

/-- Uniform finite-horizon annealed boundedness `sup_{t ∈ [0, T]} E‖X(t)‖₂ < ∞` for finite regime
sets `Z` and `L^1([0, T])` forcing without jump-count restrictions on the switching paths. -/
theorem annealed_boundedness_of_l1_forcing
    {Ω Z : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Finite Z]
    {A : Z → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hf_int : IntegrableOn f (Icc 0 T))
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → Z}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : ∀ ω : Ω, IsLiftedODESol (fun t ↦ A (z ω t)) f T X₀ (X ω))
    (hX_int : ∀ t ∈ Icc 0 T, Integrable (fun ω ↦ ‖X ω t‖) P) :
    BddAbove ((fun t ↦ ∫ ω, ‖X ω t‖ ∂P) '' Icc 0 T) := by
  let _ : Fintype Z := Fintype.ofFinite Z
  refine ⟨(‖X₀‖ + ∫ s in (0 : ℝ)..T, ‖f s‖) *
    Real.exp ((∑ i : Z, ‖Matrix.toLpCLM 2 (A i)‖) * T), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact expected_norm_le_of_l1_forcing hT hf_int hX hX_int t ht

end VariationConcatenation

end Papers.arxiv_2605_00750
