module
/-
Source paper attribution (adapted work):
- Title: "A sharp logarithmic condition for the Hardy operator on L^1(0,\infty) and \ell^1"
- Creators: Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- Source: arXiv:2603.21252 (v1), https://arxiv.org/abs/2603.21252v1
- Copyright © 2026 Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
  (see Section 5 disclaimer of warranties).
- Adaptation: AI-generated Lean 4 formalization adapted from the source preprint; modifications
  consist of formalizing definitions, statements, proofs, and statement-discrepancy repairs in
  Lean 4. No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2603_21252.ModifiedContinuousHardy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Kernel Characterization, Graph-Norm Equivalence, and Counterexamples for `modifiedHardyOp`

This module formalizes under standard Lean axioms the $L^1(0,\infty)$ kernel characterization,
homogeneous lower-bound counterexamples, and repaired graph-norm equivalence for
`modifiedHardyOp`:

1. Exact evaluation $\int_0^\infty \theta(t)\,[\ln(1 + 1/t) + \ln(1 + t)]\,dt = 2$ for the
   perturbation kernel $\theta(t) = (1 + t)^{-2}$ (`integral_hardyPerturbKernel_mul_log`),
   disproving any homogeneous $L^1(0,\infty)$ lower bound
   (`not_exists_pos_lower_bound_modifiedHardyOp`).
2. Complete characterization of the one-dimensional kernel
   $\ker(\mathcal{H}) = \mathbb{R} \cdot \theta$ in $L^1(0,\infty)$
   (`modifiedHardyOp_eq_zero_iff_ae_eq`).
3. Sharp repaired two-sided graph-norm equivalence with explicit universal constants `1 / 3` and
   `1 + 1 / (2 * ln 2)` (`graph_norm_modifiedHardyOp_equiv`,
   `exists_pos_consts_graph_norm_modifiedHardyOp`).
4. The smooth strictly positive exponential witness $t \mapsto e^{-t}$ outside $\ker(\mathcal{H})$
   (`expDecayWitness`, `expDecayWitness_mem_domain_and_pos`), refuting a homogeneous lower bound
   even on strictly positive functions with nonvanishing image norm
   (`not_exists_pos_lower_bound_modifiedHardyOp_of_pos`).
-/

public section

namespace Papers.arxiv_2603_21252

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

/-! ### Section 4: Kernel Evaluation, Homogeneous Lower-Bound Failure, and Graph Norm -/

private lemma hasDerivAt_neg_log_add_one_div {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ -((Real.log (1 + s) + 1) * (1 + s)⁻¹))
      (hardyPerturbKernel t * Real.log (1 + t)) t := by
  have h1 : 0 < 1 + t := by linarith
  have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) + 1) ((1 + t)⁻¹) t :=
    (((Real.hasDerivAt_log h1.ne').comp t
      ((hasDerivAt_id t).const_add (1 : ℝ))).add_const (1 : ℝ)).congr_deriv (by ring)
  have hd_inv : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-1 / (1 + t) ^ 2) t :=
    ((hasDerivAt_id t).const_add (1 : ℝ)).inv h1.ne'
  exact (hd_log.mul hd_inv).neg.congr_deriv
    (by rw [hardyPerturbKernel_def]; field_simp [h1.ne']; ring)

private lemma tendsto_neg_log_add_one_div_atTop :
    Tendsto (fun s : ℝ ↦ -((Real.log (1 + s) + 1) * (1 + s)⁻¹)) atTop (𝓝 0) := by
  have hsqrt : ∀ u : ℝ, 1 ≤ u → |Real.log u / u| ≤ 2 * (Real.sqrt u)⁻¹ := by
    intro u hu
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hlog_le : Real.log u ≤ 2 * Real.sqrt u := by
      linarith [Real.log_le_sub_one_of_pos hsq_pos, Real.log_sqrt hu0.le]
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hu) hu0.le)]
    calc Real.log u / u ≤ (2 * Real.sqrt u) / u := by gcongr
      _ = (2 * Real.sqrt u) / (Real.sqrt u * Real.sqrt u) := by rw [Real.mul_self_sqrt hu0.le]
      _ = 2 * (Real.sqrt u)⁻¹ := by field_simp [hsq_pos.ne']
  have hlog_div : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (g := fun u : ℝ ↦ 2 * (Real.sqrt u)⁻¹)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (by filter_upwards [Ici_mem_atTop (1 : ℝ)] with u hu
            rw [Real.norm_eq_abs]; exact hsqrt u hu) ?_)
    rw [show (0 : ℝ) = 2 * 0 by ring]
    exact (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 2
  have h1 : Tendsto (fun s : ℝ ↦ Real.log (1 + s) / (1 + s)) atTop (𝓝 0) :=
    hlog_div.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
  have h2 : Tendsto (fun s : ℝ ↦ (1 + s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
  have heq : (fun s : ℝ ↦ -((Real.log (1 + s) + 1) * (1 + s)⁻¹)) =
      fun s : ℝ ↦ -(Real.log (1 + s) / (1 + s) + (1 + s)⁻¹) := by
    ext s; rw [add_mul, one_mul, div_eq_mul_inv]
  rw [heq, show (0 : ℝ) = -(0 + 0) by ring]
  exact (h1.add h2).neg

private lemma integrableOn_and_integral_hardyPerturbKernel_mul_log_right :
    IntegrableOn (fun t ↦ hardyPerturbKernel t * Real.log (1 + t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), hardyPerturbKernel t * Real.log (1 + t) = 1 := by
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ hardyPerturbKernel t * Real.log (1 + t) := fun t ht ↦
    mul_nonneg (hardyPerturbKernel_nonneg t) (Real.log_nonneg (by linarith [mem_Ioi.mp ht]))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg'
    (fun t (ht : 0 ≤ t) ↦ hasDerivAt_neg_log_add_one_div (by linarith))
    hnn tendsto_neg_log_add_one_div_atTop, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t (ht : 0 ≤ t) ↦ hasDerivAt_neg_log_add_one_div (by linarith))
    hnn tendsto_neg_log_add_one_div_atTop]
  simp

private lemma integrableOn_and_integral_hardyPerturbKernel_mul_log_left :
    IntegrableOn (fun t ↦ hardyPerturbKernel t * Real.log (1 + 1 / t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), hardyPerturbKernel t * Real.log (1 + 1 / t) = 1 := by
  obtain ⟨hint_r, heval_r⟩ := integrableOn_and_integral_hardyPerturbKernel_mul_log_right
  have hnn_l : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ hardyPerturbKernel t * Real.log (1 + 1 / t) := fun t ht ↦
    mul_nonneg (hardyPerturbKernel_nonneg t)
      (Real.log_nonneg (by linarith [one_div_pos.mpr (mem_Ioi.mp ht)]))
  have hnn_r : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ hardyPerturbKernel t * Real.log (1 + t) := fun t ht ↦
    mul_nonneg (hardyPerturbKernel_nonneg t) (Real.log_nonneg (by linarith [mem_Ioi.mp ht]))
  have hlin_r : ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (hardyPerturbKernel s * Real.log (1 + s)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn_r), heval_r, ENNReal.ofReal_one]
  have hlin_l : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (hardyPerturbKernel t * Real.log (1 + 1 / t)) = 1 := by
    rw [← hlin_r, ← lintegral_Ioi_zero_inv_comp
      (fun s ↦ ENNReal.ofReal (hardyPerturbKernel s * Real.log (1 + s)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (hardyPerturbKernel_nonneg _)
      (Real.log_nonneg (by linarith [inv_pos.mpr ht])))]
    congr 1
    rw [hardyPerturbKernel_def, hardyPerturbKernel_def, one_div t]
    field_simp [ht.ne', (show 1 + t ≠ 0 by linarith), (show 1 + t⁻¹ ≠ 0 by positivity)]; ring
  have hmeas_k : Measurable hardyPerturbKernel := by
    rw [funext hardyPerturbKernel_def]
    exact measurable_const.div ((measurable_const.add measurable_id).pow_const 2)
  have hint_l : IntegrableOn (fun t ↦ hardyPerturbKernel t * Real.log (1 + 1 / t)) (Ioi 0) := by
    refine ⟨(hmeas_k.mul (Real.measurable_log.comp
      (measurable_const.add (measurable_const.div measurable_id)))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi
      (fun t ht ↦ Real.eNorm_eq_ofReal (hnn_l t ht)), hlin_l]
    exact ENNReal.one_lt_top
  refine ⟨hint_l, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint_l
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn_l)
  rw [hlin_l] at hof
  have h0 : 0 ≤ ∫ t in Ioi (0 : ℝ), hardyPerturbKernel t * Real.log (1 + 1 / t) :=
    setIntegral_nonneg measurableSet_Ioi hnn_l
  simpa only [ENNReal.toReal_ofReal h0, ENNReal.toReal_one] using congrArg ENNReal.toReal hof

/-- `t ↦ hardyPerturbKernel t * (ln(1 + 1 / t) + ln(1 + t))` is integrable on `(0, ∞)`. -/
theorem integrableOn_hardyPerturbKernel_mul_log :
    IntegrableOn (fun t ↦ hardyPerturbKernel t * (Real.log (1 + 1 / t) + Real.log (1 + t)))
      (Ioi 0) := by
  have heq : (fun t ↦ hardyPerturbKernel t * (Real.log (1 + 1 / t) + Real.log (1 + t))) =
      fun t ↦ hardyPerturbKernel t * Real.log (1 + 1 / t) +
        hardyPerturbKernel t * Real.log (1 + t) := by ext t; ring
  rw [heq]
  exact integrableOn_and_integral_hardyPerturbKernel_mul_log_left.1.add
    integrableOn_and_integral_hardyPerturbKernel_mul_log_right.1

/-- Exact evaluation `∫_0^∞ θ(t) [ln(1 + 1/t) + ln(1 + t)] dt = 2` for `θ = hardyPerturbKernel`. -/
theorem integral_hardyPerturbKernel_mul_log :
    ∫ t in Ioi (0 : ℝ), hardyPerturbKernel t * (Real.log (1 + 1 / t) + Real.log (1 + t)) = 2 := by
  have heq : (fun t ↦ hardyPerturbKernel t * (Real.log (1 + 1 / t) + Real.log (1 + t))) =
      fun t ↦ hardyPerturbKernel t * Real.log (1 + 1 / t) +
        hardyPerturbKernel t * Real.log (1 + t) := by ext t; ring
  rw [heq, integral_add integrableOn_and_integral_hardyPerturbKernel_mul_log_left.1
    integrableOn_and_integral_hardyPerturbKernel_mul_log_right.1,
    integrableOn_and_integral_hardyPerturbKernel_mul_log_left.2,
    integrableOn_and_integral_hardyPerturbKernel_mul_log_right.2]
  norm_num

/-- **Failure of the homogeneous `L^1(0, ∞)` lower bound**:
even among strictly positive smooth functions in `L^1(0, ∞)`, there is no positive constant `c > 0`
satisfying `c * ∫_0^∞ f(t) [ln(1 + 1/t) + ln(1 + t)] dt ≤ ∫_0^∞ |ℋ f(x)| dx`. -/
theorem not_exists_pos_lower_bound_modifiedHardyOp :
    ¬ ∃ c > 0, ∀ f : ℝ → ℝ, IntegrableOn f (Ioi 0) → (∀ t > 0, 0 < f t) →
      IntegrableOn (fun t ↦ f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0) →
      c * (∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) ≤
        ∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x| := by
  rintro ⟨c, hc, hbound⟩
  have hle := hbound hardyPerturbKernel integrableOn_hardyPerturbKernel
    (fun _ ht ↦ hardyPerturbKernel_pos ht) integrableOn_hardyPerturbKernel_mul_log
  rw [integral_hardyPerturbKernel_mul_log, integral_abs_modifiedHardyOp_hardyPerturbKernel] at hle
  linarith

/-- **Kernel characterization for `modifiedHardyOp` on `L^1(0, ∞)`**:
`modifiedHardyOp f x = 0` for all `x > 0` if and only if `f` agrees almost everywhere on `(0, ∞)`
with `(∫_0^∞ f) · hardyPerturbKernel`. -/
theorem modifiedHardyOp_eq_zero_iff_ae_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    (∀ x > 0, modifiedHardyOp f x = 0) ↔
      (∀ᵐ t ∂volume.restrict (Ioi 0),
        f t = (∫ s in Ioi (0 : ℝ), f s) * hardyPerturbKernel t) := by
  set c : ℝ := ∫ s in Ioi (0 : ℝ), f s
  constructor
  · intro h0
    let g : ℝ → ℝ := fun t ↦ f t - hardyPerturbKernel t * c
    have hg : IntegrableOn g (Ioi 0) := integrableOn_sub_hardyPerturbKernel_mul_integral hf
    have hg_int_zero : ∀ x : ℝ, 0 ≤ x → ∫ s in (0 : ℝ)..x, g s = 0 := by
      intro x hx
      rcases hx.eq_or_lt with rfl | hx_pos
      · exact intervalIntegral.integral_same
      · have hQ0 : hardyAvgOp g x = 0 := by
          rw [← modifiedHardyOp_eq_hardyAvgOp_sub hf hx_pos]; exact h0 x hx_pos
        rw [intervalIntegral.integral_of_le hx_pos.le,
          setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← hardyOp_def,
          ← mul_hardyAvgOp_eq_hardyOp g hx_pos, hQ0, mul_zero]
    have hae_n : ∀ n : ℕ, ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) ((n : ℝ) + 1) → g t = 0 := by
      intro n
      have hb : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hgI : IntervalIntegrable g volume 0 ((n : ℝ) + 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
          (hg.mono_set Ioc_subset_Ioi_self)
      filter_upwards [hgI.ae_hasDerivAt_integral] with t ht hmem
      have ht_uIcc : t ∈ uIcc (0 : ℝ) ((n : ℝ) + 1) := by
        rw [uIcc_of_le hb.le]; exact ⟨hmem.1.le, hmem.2.le⟩
      have hev : (fun x ↦ ∫ s in (0 : ℝ)..x, g s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hmem.1] with x (hx : 0 < x)
        exact hg_int_zero x hx.le
      exact (ht ht_uIcc 0 left_mem_uIcc).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hae_n),
      ae_restrict_mem measurableSet_Ioi] with t ht (ht0 : 0 < t)
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hgt : g t = 0 := ht n ⟨ht0, hn.trans (lt_add_one _)⟩
    dsimp only [g] at hgt; linarith
  · intro hae x hx
    rw [modifiedHardyOp_congr_ae hae x, modifiedHardyOp_const_mul,
      modifiedHardyOp_hardyPerturbKernel hx, mul_zero]

/-- **Sharp repaired two-sided graph-norm equivalence** for nonnegative `f ∈ L^1(0, ∞)` with
explicit universal constants `1 / 3` and `1 + 1 / (2 * Real.log 2)`:
`(1 / 3) ∫ f · w ≤ ‖ℋ f‖_{L^1} + ‖f‖_{L^1} ≤ (1 + 1 / (2 ln 2)) ∫ f · w`. -/
theorem graph_norm_modifiedHardyOp_equiv {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hlog : IntegrableOn (fun t ↦ f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0)) :
    (1 / 3) * ∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t)) ≤
        (∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x|) + (∫ t in Ioi (0 : ℝ), |f t|) ∧
      (∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x|) + (∫ t in Ioi (0 : ℝ), |f t|) ≤
        (1 + 1 / (2 * Real.log 2)) *
          ∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t)) := by
  have hlog_abs : IntegrableOn
      (fun t ↦ |f t| * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0) :=
    hlog.congr_fun (fun t ht ↦ by dsimp only; rw [abs_of_nonneg (hf_nn t ht)]) measurableSet_Ioi
  have hHf : IntegrableOn (modifiedHardyOp f) (Ioi 0) :=
    integrableOn_modifiedHardyOp_of_log_integrable hf hlog_abs
  have hf_abs_eq : ∫ t in Ioi (0 : ℝ), |f t| = ∫ t in Ioi (0 : ℝ), f t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ abs_of_nonneg (hf_nn t ht)
  have hlog_abs_eq : ∫ t in Ioi (0 : ℝ), |f t| * (Real.log (1 + 1 / t) + Real.log (1 + t)) =
      ∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_nonneg (hf_nn t ht)]
  have hF_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), f t := setIntegral_nonneg measurableSet_Ioi hf_nn
  constructor
  · have h1 := integral_mul_log_le_modifiedHardyOp_add_integral hf hf_nn hHf
    have h4lt3 : 4 * Real.log 2 ≤ 3 := by linarith [Real.log_two_lt_d9]
    rw [hf_abs_eq]; linarith [mul_le_mul_of_nonneg_right h4lt3 hF_nn]
  · have hup := integral_abs_modifiedHardyOp_le hf hlog_abs
    rw [hlog_abs_eq] at hup
    have hlog2_pos : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos one_lt_two)
    have hF_le_log : (2 * Real.log 2) * ∫ t in Ioi (0 : ℝ), f t ≤
        ∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hf.const_mul _) hlog measurableSet_Ioi fun t ht ↦ ?_
      rw [mul_comm (2 * Real.log 2) (f t), ← hardyLogWeight_def]
      exact mul_le_mul_of_nonneg_left (two_mul_log_two_le_hardyLogWeight ht) (hf_nn t ht)
    have hF_div : ∫ t in Ioi (0 : ℝ), f t ≤
        (1 / (2 * Real.log 2)) *
          ∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t)) := by
      have := mul_le_mul_of_nonneg_left hF_le_log (one_div_pos.mpr hlog2_pos).le
      rwa [← mul_assoc, one_div_mul_cancel hlog2_pos.ne', one_mul] at this
    rw [hf_abs_eq, add_mul, one_mul]
    exact add_le_add hup hF_div

/-- Universal-constant existential form of the repaired graph-norm equivalence on the cone of
nonnegative functions in `L^1(0, ∞)`. -/
theorem exists_pos_consts_graph_norm_modifiedHardyOp :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ f : ℝ → ℝ, IntegrableOn f (Ioi 0) → (∀ t > 0, 0 ≤ f t) →
      IntegrableOn (fun t ↦ f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0) →
      c₁ * ∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t)) ≤
        (∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x|) + (∫ t in Ioi (0 : ℝ), |f t|) ∧
      (∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x|) + (∫ t in Ioi (0 : ℝ), |f t|) ≤
        c₂ * ∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t)) := by
  have hc2 : 0 < 1 + 1 / (2 * Real.log 2) := by positivity [Real.log_pos one_lt_two]
  exact ⟨1 / 3, by norm_num, 1 + 1 / (2 * Real.log 2), hc2,
    fun _ hf hf_nn hlog ↦ graph_norm_modifiedHardyOp_equiv hf hf_nn hlog⟩

/-! ### Section 5: Non-Degenerate Exponential Witness Outside `ker(ℋ)` -/

/-- The smooth strictly positive exponential witness `f(t) = exp(-t)` lying in the logarithmic
domain on `(0, ∞)` outside `ker(modifiedHardyOp)`. -/
noncomputable def expDecayWitness (t : ℝ) : ℝ := Real.exp (-t)

theorem expDecayWitness_def (t : ℝ) : expDecayWitness t = Real.exp (-t) := by rfl

/-- `expDecayWitness` is strictly positive everywhere on `ℝ`. -/
theorem expDecayWitness_pos (t : ℝ) : 0 < expDecayWitness t := Real.exp_pos (-t)

private lemma hasDerivAt_neg_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (expDecayWitness t) t :=
  (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg).congr_deriv
    (by rw [expDecayWitness_def]; ring)

private lemma tendsto_neg_exp_neg_atTop :
    Tendsto (fun s : ℝ ↦ -Real.exp (-s)) atTop (𝓝 0) := by
  rw [← neg_zero]; exact (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg

/-- `expDecayWitness` belongs to `L^1(0, ∞)`. -/
theorem integrableOn_expDecayWitness : IntegrableOn expDecayWitness (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hasDerivAt_neg_exp_neg t)
    (fun t _ ↦ (expDecayWitness_pos t).le) tendsto_neg_exp_neg_atTop

/-- `expDecayWitness` has unit integral on `(0, ∞)`. -/
theorem integral_expDecayWitness : ∫ t in Ioi (0 : ℝ), expDecayWitness t = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ ↦ hasDerivAt_neg_exp_neg t)
    (fun t _ ↦ (expDecayWitness_pos t).le) tendsto_neg_exp_neg_atTop]
  simp

/-- Closed-form formula for `modifiedHardyOp expDecayWitness` on `(0, ∞)`:
`(1 - exp(-x)) / x - 1 / (1 + x)`. -/
theorem modifiedHardyOp_expDecayWitness {x : ℝ} (hx : 0 < x) :
    modifiedHardyOp expDecayWitness x = (1 - Real.exp (-x)) / x - 1 / (1 + x) := by
  have hint : IntervalIntegrable expDecayWitness volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr
      (integrableOn_expDecayWitness.mono_set Ioc_subset_Ioi_self)
  have hH : hardyOp expDecayWitness x = 1 - Real.exp (-x) := by
    rw [hardyOp_def, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_neg_exp_neg t) hint]
    simp [sub_eq_add_neg, add_comm]
  rw [modifiedHardyOp_def, hardyAvgOp_def, hH, integral_expDecayWitness, mul_one, mul_comm,
    ← div_eq_mul_inv]

/-- `expDecayWitness` satisfies the logarithmic integrability condition on `(0, ∞)`. -/
theorem integrableOn_expDecayWitness_mul_log :
    IntegrableOn (fun t ↦ |expDecayWitness t| * (Real.log (1 + 1 / t) + Real.log (1 + t)))
      (Ioi 0) := by
  have hhalf_int : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-(t / 2))) (Ioi 0) := by
    have hd : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -4 * Real.exp (-(s / 2))) (2 * Real.exp (-(t / 2))) t :=
      fun t _ ↦ (((Real.hasDerivAt_exp (-(t / 2))).comp t
        (((hasDerivAt_id t).div_const 2).neg)).const_mul (-4 : ℝ)).congr_deriv (by ring)
    have htend : Tendsto (fun s : ℝ ↦ -4 * Real.exp (-(s / 2))) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = (-4 : ℝ) * 0 by ring]
      exact (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const zero_lt_two))).const_mul (-4 : ℝ)
    exact integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ ↦ by positivity) htend
  have hint_right : IntegrableOn (fun t ↦ expDecayWitness t * Real.log (1 + t)) (Ioi 0) := by
    refine hhalf_int.mono' (integrableOn_expDecayWitness.aestronglyMeasurable.mul
      (Real.measurable_log.comp (measurable_const.add measurable_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (expDecayWitness_pos t).le
      (Real.log_nonneg (by linarith))), expDecayWitness_def]
    have hlog_le : Real.log (1 + t) ≤ t := by
      simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
    calc Real.exp (-t) * Real.log (1 + t)
        ≤ Real.exp (-t) * (2 * Real.exp (t / 2)) :=
          mul_le_mul_of_nonneg_left (hlog_le.trans (by linarith [Real.add_one_le_exp (t / 2)]))
            (Real.exp_pos _).le
      _ = 2 * Real.exp (-(t / 2)) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hint_left_Ioc : IntegrableOn (fun t ↦ expDecayWitness t * Real.log (1 + 1 / t))
      (Ioc 0 1) := by
    rw [← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
    have hrpow : IntegrableOn (fun t : ℝ ↦ (2 * Real.sqrt 2) * t ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)).const_mul _
    refine hrpow.mono' ((integrableOn_expDecayWitness.mono_set Ioo_subset_Ioi_self
      ).aestronglyMeasurable.mul (Real.measurable_log.comp
        (measurable_const.add (measurable_const.div measurable_id))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (mul_nonneg (expDecayWitness_pos t).le
      (Real.log_nonneg (by linarith [one_div_pos.mpr ht0]))), expDecayWitness_def]
    have hu : 1 + 1 / t ≤ 2 / t := by
      linarith [(one_le_div ht0).mpr ht.2.le, show 1 / t + 1 / t = 2 / t by ring]
    have hlog_u : Real.log (1 + 1 / t) ≤ (2 * Real.sqrt 2) * t ^ (-(1 / 2 : ℝ)) := by
      have hpos : 0 < 1 + 1 / t := by positivity
      have hlog_sq : Real.log (1 + 1 / t) ≤ 2 * Real.sqrt (1 + 1 / t) := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos), Real.log_sqrt hpos.le]
      calc Real.log (1 + 1 / t)
          ≤ 2 * Real.sqrt (2 / t) :=
            hlog_sq.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) zero_le_two)
        _ = (2 * Real.sqrt 2) * t ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_div zero_le_two, ← mul_div_assoc, div_eq_mul_inv,
              Real.sqrt_eq_rpow t, ← Real.rpow_neg ht0.le]
    simpa only [one_mul] using mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) hlog_u
      (Real.log_nonneg (by linarith [one_div_pos.mpr ht0])) zero_le_one
  have hint_left_Ioi : IntegrableOn (fun t ↦ expDecayWitness t * Real.log (1 + 1 / t))
      (Ioi 1) := by
    refine ((integrableOn_expDecayWitness.mono_set (Ioi_subset_Ioi zero_le_one)).mul_const
      (Real.log 2)).mono'
      ((integrableOn_expDecayWitness.mono_set (Ioi_subset_Ioi zero_le_one)
        ).aestronglyMeasurable.mul (Real.measurable_log.comp
          (measurable_const.add (measurable_const.div measurable_id))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (expDecayWitness_pos t).le
      (Real.log_nonneg (by linarith [one_div_pos.mpr ht0])))]
    refine mul_le_mul_of_nonneg_left ?_ (expDecayWitness_pos t).le
    exact Real.log_le_log (by positivity) (by linarith [(div_le_one ht0).mpr ht.le])
  have hint_left : IntegrableOn (fun t ↦ expDecayWitness t * Real.log (1 + 1 / t)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hint_left_Ioc.union hint_left_Ioi
  refine (hint_left.add hint_right).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [Pi.add_apply, abs_of_pos (expDecayWitness_pos t), mul_add]

/-- `modifiedHardyOp expDecayWitness` belongs to `L^1(0, ∞)`. -/
theorem integrableOn_modifiedHardyOp_expDecayWitness :
    IntegrableOn (modifiedHardyOp expDecayWitness) (Ioi 0) :=
  integrableOn_modifiedHardyOp_of_log_integrable integrableOn_expDecayWitness
    integrableOn_expDecayWitness_mul_log

/-- `modifiedHardyOp expDecayWitness` has strictly positive `L^1(0, ∞)` norm. -/
theorem integral_abs_modifiedHardyOp_expDecayWitness_pos :
    0 < ∫ x in Ioi (0 : ℝ), |modifiedHardyOp expDecayWitness x| := by
  let g : ℝ → ℝ := fun x ↦ |modifiedHardyOp expDecayWitness x|
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_modifiedHardyOp_expDecayWitness.abs
  have hg_cont : ContinuousOn g (Ioi 0) :=
    continuous_abs.comp_continuousOn (continuousOn_modifiedHardyOp_Ioi integrableOn_expDecayWitness)
  have hg1_pos : 0 < g 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_neg : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ zero_lt_two h2
    exact abs_pos.mpr (by rw [modifiedHardyOp_expDecayWitness zero_lt_one]; linarith :
      0 < modifiedHardyOp expDecayWitness 1).ne'
  have hcont_at : ContinuousAt g 1 :=
    (hg_cont 1 zero_lt_one).continuousAt (Ioi_mem_nhds zero_lt_one)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont_at.eventually (Ici_mem_nhds (half_lt_self hg1_pos)))
  let δ : ℝ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hsub : Ioo (1 - δ) (1 + δ) ⊆ Ioi (0 : ℝ) := fun x hx ↦
    mem_Ioi.mpr (by linarith [hx.1, min_le_right ε (1 / 2)])
  have hle_on : ∀ x ∈ Ioo (1 - δ) (1 + δ), g 1 / 2 ≤ g x := fun x hx ↦ by
    refine hball (y := x) ?_
    rw [Real.dist_eq, abs_lt]
    have hδε : δ ≤ ε := min_le_left _ _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlb1 : ∫ _ in Ioo (1 - δ) (1 + δ), g 1 / 2 ≤ ∫ x in Ioo (1 - δ) (1 + δ), g x :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hg_int.mono_set hsub)
      measurableSet_Ioo hle_on
  have hlb2 : ∫ x in Ioo (1 - δ) (1 + δ), g x ≤ ∫ x in Ioi (0 : ℝ), g x :=
    setIntegral_mono_set hg_int (ae_of_all _ fun _ ↦ abs_nonneg _) hsub.eventuallySubset
  have heval : ∫ _ in Ioo (1 - δ) (1 + δ), g 1 / 2 = δ * g 1 := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]; ring
  linarith [mul_pos hδ hg1_pos]

/-- Joint intended-domain witness theorem: `expDecayWitness` is strictly positive on `(0, ∞)`,
belongs to both `L^1(0, ∞)` and the logarithmic domain, maps into `L^1(0, ∞)` under
`modifiedHardyOp`, and has strictly positive `L^1(0, ∞)` image norm. -/
theorem expDecayWitness_mem_domain_and_pos :
    (∀ t > 0, 0 < expDecayWitness t) ∧
      IntegrableOn expDecayWitness (Ioi 0) ∧
      IntegrableOn (fun t ↦ |expDecayWitness t| * (Real.log (1 + 1 / t) + Real.log (1 + t)))
        (Ioi 0) ∧
      IntegrableOn (modifiedHardyOp expDecayWitness) (Ioi 0) ∧
      0 < ∫ x in Ioi (0 : ℝ), |modifiedHardyOp expDecayWitness x| :=
  ⟨fun t _ ↦ expDecayWitness_pos t, integrableOn_expDecayWitness,
    integrableOn_expDecayWitness_mul_log, integrableOn_modifiedHardyOp_expDecayWitness,
    integral_abs_modifiedHardyOp_expDecayWitness_pos⟩

/-- **Failure of the homogeneous `L^1(0, ∞)` lower bound on non-kernel positive functions**:
even restricting to strictly positive functions in `L^1(0, ∞)` for which both
`∫_0^∞ |ℋ f(x)| dx > 0` and `∫_0^∞ f(t) [ln(1 + 1/t) + ln(1 + t)] dt > 0`, there is no positive
constant `c > 0` satisfying
`c * ∫_0^∞ f(t) [ln(1 + 1/t) + ln(1 + t)] dt ≤ ∫_0^∞ |ℋ f(x)| dx`. -/
theorem not_exists_pos_lower_bound_modifiedHardyOp_of_pos :
    ¬ ∃ c > 0, ∀ f : ℝ → ℝ, IntegrableOn f (Ioi 0) → (∀ t > 0, 0 < f t) →
      IntegrableOn (fun t ↦ f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0) →
      0 < ∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x| →
      0 < ∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t)) →
      c * (∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) ≤
        ∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x| := by
  rintro ⟨c, hc, hbound⟩
  set M : ℝ := ∫ x in Ioi (0 : ℝ), |modifiedHardyOp expDecayWitness x|
  have hM : 0 < M := integral_abs_modifiedHardyOp_expDecayWitness_pos
  let ε : ℝ := c / M
  have hε : 0 < ε := div_pos hc hM
  let f : ℝ → ℝ := fun t ↦ hardyPerturbKernel t + ε * expDecayWitness t
  have hf : IntegrableOn f (Ioi 0) :=
    integrableOn_hardyPerturbKernel.add (integrableOn_expDecayWitness.const_mul ε)
  have hf_pos : ∀ t > 0, 0 < f t := fun t ht ↦
    add_pos (hardyPerturbKernel_pos ht) (mul_pos hε (expDecayWitness_pos t))
  have hexp_log : IntegrableOn
      (fun t ↦ expDecayWitness t * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0) :=
    integrableOn_expDecayWitness_mul_log.congr_fun
      (fun t _ ↦ by dsimp only; rw [abs_of_pos (expDecayWitness_pos t)]) measurableSet_Ioi
  have hlog : IntegrableOn
      (fun t ↦ f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0) :=
    (integrableOn_hardyPerturbKernel_mul_log.add (hexp_log.const_mul ε)).congr_fun
      (fun t _ ↦ by simp only [Pi.add_apply, f]; ring) measurableSet_Ioi
  have hH_eq : ∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x| = c := by
    have hcongr : ∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x| =
        ∫ x in Ioi (0 : ℝ), ε * |modifiedHardyOp expDecayWitness x| :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        dsimp only [f]
        rw [modifiedHardyOp_add integrableOn_hardyPerturbKernel
            (integrableOn_expDecayWitness.const_mul ε) x,
          modifiedHardyOp_hardyPerturbKernel hx, zero_add, modifiedHardyOp_const_mul,
          abs_mul, abs_of_pos hε]
    rw [hcongr, integral_const_mul, div_mul_cancel₀ c hM.ne']
  have hlog_ge : 2 ≤ ∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t)) := by
    rw [← integral_hardyPerturbKernel_mul_log]
    refine setIntegral_mono_on integrableOn_hardyPerturbKernel_mul_log hlog measurableSet_Ioi
      fun t ht ↦ mul_le_mul_of_nonneg_right ?_
        (by rw [← hardyLogWeight_def]; exact hardyLogWeight_nonneg ht)
    exact le_add_of_nonneg_right (mul_nonneg hε.le (expDecayWitness_pos t).le)
  have hle := hbound f hf hf_pos hlog (by linarith) (by linarith)
  rw [hH_eq] at hle
  nlinarith

end Papers.arxiv_2603_21252
