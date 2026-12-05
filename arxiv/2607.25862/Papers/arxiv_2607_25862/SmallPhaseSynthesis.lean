module

/- Source paper attribution (adapted work):
   Title: The Winding Number at the Critical Hölder Exponent 1/3:
     Failure of Universal Fourier Summation
   Authors: Rupert L. Frank, Paata Ivanisvili
   Source: arXiv:2607.25862 (July 28, 2026), https://arxiv.org/abs/2607.25862
   Copyright © 2026 Rupert L. Frank, Paata Ivanisvili.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
     https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation & disclaimer: Adapted into Lean 4 as an AI-generated formalization,
     provided without warranties (see Section 5 of CC BY 4.0) and without
     endorsement by the original authors. -/

public import Papers.arxiv_2607_25862.FifthOrderAutocorrelation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Basic.Denumerable

/-!
# Approximate Triangle Atoms and Small-Phase Autocorrelation Synthesis (Lemma 2.5 & Theorem 2.1)

This module completes Section 2 of Frank–Ivanisvili (`arXiv:2607.25862`):
1. Lower-order $\tau$-derivatives of $b_{r,s}(\tau) = B_{e^{i\tau\phi_{r,s}}} \in Y_0$ at
   $\tau = 0$ ($b_{r,s}^{(k)}(0) = 0$ for $k = 0, 1, 2, 4$ and
   $b_{r,s}^{(3)}(0) = -\lambda_{r,s} E_{r,s}$).
2. The fifth-order Banach-valued Taylor remainder bound (`eq:b-taylor`) and Lemma 2.5
   (`lem:approx-atoms`, `eq:Etilde`, `eq:Etilde-error`) for the approximate triangle atoms
   $\widetilde E_{r,s}^\varepsilon \in Y_0$.
3. The synthesis operator $S_\varepsilon : Y_0 \toL[\mathbb{R}] Y_0$ (`eq:S-epsilon`),
   Neumann-series invertibility (`eq:Neumann-small`), and Theorem 2.1 (`thm:synthesis`):
   every smooth, real, odd, $2\pi$-periodic function $P$ with $P'(0) = 0$ admits an absolutely
   and uniformly convergent expansion
   $P(t) = \sum_{\ell \ge 1} \Lambda_\ell B_{e^{i\theta_\ell}}(t)$
   with $\|\theta_\ell\|_{C^1} < \delta$.

## Main declarations

* `Papers.arxiv_2607_25862.approxTriangleAtom`: the approximate triangle atom
  $\widetilde E_{r,s}^\varepsilon \in Y_0$ (`eq:Etilde`).
* `Papers.arxiv_2607_25862.approx_triangle_atom_bound`: Lemma 2.5 (`lem:approx-atoms`,
  `eq:Etilde-error`).
* `Papers.arxiv_2607_25862.synthesisOp`: the synthesis operator
  $S_\varepsilon : Y_0 \toL[\mathbb{R}] Y_0$ (`eq:S-epsilon`).
* `Papers.arxiv_2607_25862.small_phase_autocorrelation_synthesis`: Theorem 2.1 (`thm:synthesis`).

## Source correspondence

* `Brezis_5.6_V4.tex` (`arXiv:2607.25862`, July 28, 2026):
  * Section 2.
  * Section 2.3.
  * Section 2.4.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Interval NNReal Real

namespace Papers.arxiv_2607_25862

/-! ### 1. Oddness and Lower-Order Derivatives of $b_{r,s}(\tau)$ at $\tau = 0$ -/

/-- Oddness in $\tau$: $b_{r,s}(-\tau) = -b_{r,s}(\tau)$ in `WeightedSineSpace`. -/
theorem cubicAutocorrFamily_neg (r s : ℕ) (τ : ℝ) :
    cubicAutocorrFamily r s (-τ) = -cubicAutocorrFamily r s τ := by
  refine ext_evalReal fun t ↦ ?_
  rw [WeightedSineSpace.evalReal_neg, evalReal_cubicAutocorrFamily, evalReal_cubicAutocorrFamily]
  have hconj :
      circleExpPeriodic (fun x : ℝ ↦ (-τ) * cubicAtomPhase r s x)
        (periodic_smul_cubicAtomPhase r s (-τ)) (contDiff_smul_cubicAtomPhase r s (-τ)).continuous =
      fun x : Torus ↦ starRingEnd ℂ
        (circleExpPeriodic (fun x : ℝ ↦ τ * cubicAtomPhase r s x)
          (periodic_smul_cubicAtomPhase r s τ)
          (contDiff_smul_cubicAtomPhase r s τ).continuous x) := by
    ext x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change Complex.exp ((((-τ) * cubicAtomPhase r s y : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.exp (((τ * cubicAtomPhase r s y : ℝ) : ℂ) * Complex.I))
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I]
  rw [hconj]
  exact imagAutocorrelation_conj _ _

/-- Value at $\tau = 0$: $b_{r,s}(0) = 0$. -/
theorem cubicAutocorrFamily_zero (r s : ℕ) :
    cubicAutocorrFamily r s 0 = 0 := by
  have h := cubicAutocorrFamily_neg r s 0
  rw [neg_zero] at h
  have h2 : (2 : ℝ) • cubicAutocorrFamily r s 0 = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Even-order derivatives of any odd curve $f : \mathbb{R} \to E$ vanish at $0$. -/
private lemma iteratedDeriv_even_zero_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hodd : ∀ τ : ℝ, f (-τ) = -f τ) {k : ℕ} (hk : Even k) :
    iteratedDeriv k f 0 = 0 := by
  have hcomp : iteratedDeriv k (fun τ : ℝ ↦ f (-τ)) 0 = (-1 : ℝ) ^ k • iteratedDeriv k f (-0) :=
    iteratedDeriv_comp_neg k f 0
  have heq_fn : (fun τ : ℝ ↦ f (-τ)) = (-1 : ℝ) • f := by
    ext τ
    simp [hodd τ]
  rw [heq_fn, iteratedDeriv_const_smul_field, neg_zero, hk.neg_one_pow, one_smul] at hcomp
  have h2 : (2 : ℝ) • iteratedDeriv k f 0 = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (by simpa using hcomp.symm)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem iteratedDeriv2_cubicAutocorrFamily_zero (r s : ℕ) :
    iteratedDeriv 2 (cubicAutocorrFamily r s) 0 = 0 :=
  iteratedDeriv_even_zero_of_odd (cubicAutocorrFamily r s)
    (cubicAutocorrFamily_neg r s) (by decide)

theorem iteratedDeriv4_cubicAutocorrFamily_zero (r s : ℕ) :
    iteratedDeriv 4 (cubicAutocorrFamily r s) 0 = 0 :=
  iteratedDeriv_even_zero_of_odd (cubicAutocorrFamily r s)
    (cubicAutocorrFamily_neg r s) (by decide)

/-- Commutation of a continuous linear functional `T : E →L[ℝ] ℝ` with `iteratedDeriv k` along a
smooth curve. -/
private lemma clm_iteratedDeriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] ℝ) (f : ℝ → E) {n : ℕ} (hf : ContDiff ℝ n f) {k : ℕ} (hk : k ≤ n) (τ : ℝ) :
    T (iteratedDeriv k f τ) = iteratedDeriv k (fun σ : ℝ ↦ T (f σ)) τ := by
  induction k generalizing τ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) τ :=
      (hf.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_of_succ_le hk)).differentiableAt
    have hd : HasDerivAt (fun σ : ℝ ↦ T (iteratedDeriv k f σ))
        (T (deriv (iteratedDeriv k f) τ)) τ :=
      T.hasFDerivAt.comp_hasDerivAt τ hdiff.hasDerivAt
    have hfun : (fun σ : ℝ ↦ T (iteratedDeriv k f σ)) = iteratedDeriv k (fun σ : ℝ ↦ T (f σ)) :=
      funext fun σ ↦ ih (Nat.le_of_succ_le hk) σ
    rw [← hfun]
    exact hd.deriv.symm

/-- Iterated $\tau$-derivative of $\tau \mapsto \int_0^{2\pi} e^{i\tau \Delta(x)}\,dx$ for a
smooth real function $\Delta$. -/
private lemma hasDerivAt_integral_exp_mul (Δ : ℝ → ℝ) (hΔ : Continuous Δ) (k : ℕ) (τ : ℝ) :
    HasDerivAt
      (fun σ : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        ((Δ x : ℂ) * Complex.I) ^ k * Complex.exp ((σ : ℂ) * (Δ x : ℂ) * Complex.I))
      (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        ((Δ x : ℂ) * Complex.I) ^ (k + 1) * Complex.exp ((τ : ℂ) * (Δ x : ℂ) * Complex.I)) τ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΔ.continuousOn
  set B : ℝ := max 1 M
  have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_left 1 M)
  have hΔ_bound : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖(Δ x : ℂ) * Complex.I‖ ≤ B := fun x hx ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact (hM x hx).trans (le_max_right 1 M)
  let F : ℝ → ℝ → ℂ := fun σ x ↦
    ((Δ x : ℂ) * Complex.I) ^ k * Complex.exp ((σ : ℂ) * (Δ x : ℂ) * Complex.I)
  let F' : ℝ → ℝ → ℂ := fun σ x ↦
    ((Δ x : ℂ) * Complex.I) ^ (k + 1) * Complex.exp ((σ : ℂ) * (Δ x : ℂ) * Complex.I)
  have hF_meas : ∀ᶠ σ in 𝓝 τ,
      AEStronglyMeasurable (F σ) (volume.restrict (Ι (0 : ℝ) (2 * Real.pi))) :=
    Filter.Eventually.of_forall fun σ ↦
      ((((Complex.continuous_ofReal.comp hΔ).mul continuous_const).pow k).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp hΔ)).mul
            continuous_const))).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F τ) volume 0 (2 * Real.pi) :=
    ((((Complex.continuous_ofReal.comp hΔ).mul continuous_const).pow k).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp hΔ)).mul
          continuous_const))).intervalIntegrable 0 (2 * Real.pi)
  have hF'_meas : AEStronglyMeasurable (F' τ) (volume.restrict (Ι (0 : ℝ) (2 * Real.pi))) :=
    ((((Complex.continuous_ofReal.comp hΔ).mul continuous_const).pow (k + 1)).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp hΔ)).mul
          continuous_const))).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) (2 * Real.pi) →
      ∀ σ ∈ Metric.ball τ 1, ‖F' σ x‖ ≤ B ^ (k + 1) := by
    refine ae_of_all _ fun x hx σ _ ↦ ?_
    rw [uIoc_of_le Real.two_pi_pos.le] at hx
    have hx' : x ∈ Icc (0 : ℝ) (2 * Real.pi) := Ioc_subset_Icc_self hx
    dsimp [F']
    rw [norm_mul, norm_pow]
    have hexp1 : ‖Complex.exp ((σ : ℂ) * (Δ x : ℂ) * Complex.I)‖ = 1 := by
      have : (σ : ℂ) * (Δ x : ℂ) * Complex.I = ((σ * Δ x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hΔ_bound x hx') (k + 1)
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) (2 * Real.pi) →
      ∀ σ ∈ Metric.ball τ 1, HasDerivAt (fun s ↦ F s x) (F' σ x) σ := by
    refine ae_of_all _ fun x _ σ _ ↦ ?_
    dsimp [F, F']
    have hd1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (Δ x : ℂ) * Complex.I)
        ((Δ x : ℂ) * Complex.I) σ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := σ)).mul_const (Δ x : ℂ)).mul_const Complex.I
    have hd2 := hd1.cexp.const_mul (((Δ x : ℂ) * Complex.I) ^ k)
    convert hd2 using 1
    rw [pow_succ]
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds τ zero_lt_one) hF_meas hF_int hF'_meas h_bound intervalIntegrable_const
    h_diff).2

/-- Exact formula for `iteratedDeriv k` at `0` of
`τ ↦ (cubicAutocorrFamily r s τ).evalReal t`. -/
private lemma iteratedDeriv_evalReal_cubicAutocorrFamily_zero (r s k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun τ : ℝ ↦ (cubicAutocorrFamily r s τ).evalReal t) 0 =
      Complex.im ((2 * Real.pi : ℂ)⁻¹ * Complex.I ^ k *
        ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          ((cubicAtomPhase r s (x + t) - cubicAtomPhase r s x : ℝ) : ℂ) ^ k) := by
  let Δ : ℝ → ℝ := fun x ↦ cubicAtomPhase r s (x + t) - cubicAtomPhase r s x
  have hΔ_cont : Continuous Δ :=
    ((contDiff_cubicAtomPhase r s).continuous.comp (continuous_id.add continuous_const)).sub
      (contDiff_cubicAtomPhase r s).continuous
  let g : ℕ → ℝ → ℂ := fun m τ ↦
    ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
      ((Δ x : ℂ) * Complex.I) ^ m * Complex.exp ((τ : ℂ) * (Δ x : ℂ) * Complex.I)
  have hg_iter (m : ℕ) : iteratedDeriv m (g 0) = g m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      ext τ
      exact (hasDerivAt_integral_exp_mul Δ hΔ_cont m τ).deriv
  have heval_eq : (fun τ : ℝ ↦ (cubicAutocorrFamily r s τ).evalReal t) =
      fun τ : ℝ ↦ Complex.imCLM ((2 * Real.pi : ℂ)⁻¹ * g 0 τ) := by
    ext τ
    rw [evalReal_cubicAutocorrFamily, imagAutocorrelation_def]
    simp only [g, pow_zero, one_mul, Complex.imCLM_apply]
    have hhaar :
        (∫ x : Torus,
          (circleExpPeriodic (fun y : ℝ ↦ τ * cubicAtomPhase r s y)
            (periodic_smul_cubicAtomPhase r s τ)
            (contDiff_smul_cubicAtomPhase r s τ).continuous (x + (t : Torus)) : ℂ) *
          starRingEnd ℂ
            (circleExpPeriodic (fun y : ℝ ↦ τ * cubicAtomPhase r s y)
              (periodic_smul_cubicAtomPhase r s τ)
              (contDiff_smul_cubicAtomPhase r s τ).continuous x) ∂AddCircle.haarAddCircle) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp ((τ : ℂ) * (Δ x : ℂ) * Complex.I) := by
      let fMap := circleExpCMap (fun y : ℝ ↦ τ * cubicAtomPhase r s y)
        (periodic_smul_cubicAtomPhase r s τ) (contDiff_smul_cubicAtomPhase r s τ).continuous
      let hC : C(Torus, ℂ) :=
        ⟨fun x : Torus ↦ fMap (x + (t : Torus)) * starRingEnd ℂ (fMap x),
          (fMap.continuous.comp (continuous_id.add continuous_const)).mul
            (continuous_star.comp fMap.continuous)⟩
      have hfc0 := fourierCoeff_eq_intervalIntegral hC 0 0
      rw [fourierCoeff] at hfc0
      simp only [neg_zero, fourier_zero, one_smul, zero_add] at hfc0
      change ∫ x : Torus, hC x ∂AddCircle.haarAddCircle = _
      rw [hfc0]
      simp only [one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      congr 1
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hxt : ((x : Torus) + (t : Torus)) = ((x + t : ℝ) : Torus) :=
        (QuotientAddGroup.mk_add _ x t).symm
      have hf1 : fMap ((x : Torus) + (t : Torus)) =
          Complex.exp ((τ * cubicAtomPhase r s (x + t) : ℝ) * Complex.I) := by
        exact (hxt ▸ circleExpPeriodic_coe (fun y : ℝ ↦ τ * cubicAtomPhase r s y)
          (periodic_smul_cubicAtomPhase r s τ) (contDiff_smul_cubicAtomPhase r s τ).continuous
          (x + t))
      have hf2 : fMap (x : Torus) =
          Complex.exp ((τ * cubicAtomPhase r s x : ℝ) * Complex.I) := by
        exact circleExpPeriodic_coe (fun y : ℝ ↦ τ * cubicAtomPhase r s y)
          (periodic_smul_cubicAtomPhase r s τ) (contDiff_smul_cubicAtomPhase r s τ).continuous x
      dsimp only [hC, ContinuousMap.coe_mk]
      rw [hf1, hf2, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      dsimp only [Δ]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg]
      ring
    rw [hhaar]
  have hgk_smooth (m n : ℕ) : ContDiff ℝ m (g n) := by
    induction m generalizing n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun τ ↦
        (hasDerivAt_integral_exp_mul Δ hΔ_cont n τ).continuousAt
    | succ m ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun τ ↦ (hasDerivAt_integral_exp_mul Δ hΔ_cont n τ).differentiableAt, by simp, ?_⟩
      have hd_n : deriv (g n) = g (n + 1) := by
        ext τ
        exact (hasDerivAt_integral_exp_mul Δ hΔ_cont n τ).deriv
      rw [hd_n]
      exact ih (n + 1)
  let L : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.lsmul ℝ ℂ ((2 * Real.pi : ℂ)⁻¹))
  rw [heval_eq]
  change iteratedDeriv k (fun τ : ℝ ↦ L (g 0 τ)) 0 = _
  rw [← clm_iteratedDeriv_comp L (g 0) (hgk_smooth k 0) le_rfl 0, hg_iter]
  dsimp [L, g, Δ]
  simp only [zero_mul, Complex.exp_zero, mul_one, mul_pow]
  rw [intervalIntegral.integral_mul_const]
  congr 1
  ring

/-- First derivative at $\tau = 0$: $b_{r,s}'(0) = 0$. -/
theorem iteratedDeriv1_cubicAutocorrFamily_zero (r s : ℕ) :
    iteratedDeriv 1 (cubicAutocorrFamily r s) 0 = 0 := by
  refine ext_evalReal fun t ↦ ?_
  rw [WeightedSineSpace.evalReal_zero, ← evalRealCLM_apply t]
  rw [clm_iteratedDeriv_comp (evalRealCLM t) (cubicAutocorrFamily r s)
    (contDiff5_cubicAutocorrFamily r s) (by decide) 0]
  simp_rw [evalRealCLM_apply]
  rw [iteratedDeriv_evalReal_cubicAutocorrFamily_zero]
  simp only [pow_one]
  have hint_zero :
      (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        ((cubicAtomPhase r s (x + t) - cubicAtomPhase r s x : ℝ) : ℂ)) = 0 := by
    have hcont : Continuous (fun x : ℝ ↦ cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) :=
      ((contDiff_cubicAtomPhase r s).continuous.comp (continuous_id.add continuous_const)).sub
        (contDiff_cubicAtomPhase r s).continuous
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
      (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
      (f := fun x : ℝ ↦ cubicAtomPhase r s (x + t) - cubicAtomPhase r s x)
      (hcont.intervalIntegrable 0 (2 * Real.pi))
    have hreal : (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x)) = 0 := by
      have hsub := intervalIntegral.integral_sub (μ := volume)
        (f := fun x : ℝ ↦ cubicAtomPhase r s (x + t)) (g := cubicAtomPhase r s)
        (((contDiff_cubicAtomPhase r s).continuous.comp
          (continuous_id.add continuous_const)).intervalIntegrable 0 (2 * Real.pi))
        ((contDiff_cubicAtomPhase r s).continuous.intervalIntegrable 0 (2 * Real.pi))
      have hshift :
          (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), cubicAtomPhase r s (x + t)) =
          ∫ x : ℝ in (0 + t)..(2 * Real.pi + t), cubicAtomPhase r s x :=
        intervalIntegral.integral_comp_add_right (cubicAtomPhase r s) t
      rw [zero_add] at hshift
      have hper_int := (periodic_cubicAtomPhase r s).intervalIntegral_add_eq 0 t
      rw [zero_add, add_comm t (2 * Real.pi)] at hper_int
      linarith [hsub]
    have hint_cast :
        (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          ((cubicAtomPhase r s (x + t) - cubicAtomPhase r s x : ℝ) : ℂ)) =
        ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using hcomm
    rw [hint_cast, hreal, Complex.ofReal_zero]
  rw [hint_zero, mul_zero, Complex.zero_im]

/-- Third derivative at $\tau = 0$: $b_{r,s}^{(3)}(0) = -\lambda_{r,s} E_{r,s}$. -/
theorem iteratedDeriv3_cubicAutocorrFamily_zero {r s : ℕ} (hbal : IsBalancedPair r s) :
    iteratedDeriv 3 (cubicAutocorrFamily r s) 0 = -(cubicAtomCoeff r s • triangleAtom r s) := by
  refine ext_evalReal fun t ↦ ?_
  rw [WeightedSineSpace.evalReal_neg, WeightedSineSpace.evalReal_smul, ← evalRealCLM_apply t]
  rw [clm_iteratedDeriv_comp (evalRealCLM t) (cubicAutocorrFamily r s)
    (contDiff5_cubicAutocorrFamily r s) (by decide) 0]
  simp_rw [evalRealCLM_apply]
  rw [iteratedDeriv_evalReal_cubicAutocorrFamily_zero]
  have hcont : Continuous (fun x : ℝ ↦
      (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) ^ 3) :=
    (((contDiff_cubicAtomPhase r s).continuous.comp (continuous_id.add continuous_const)).sub
      (contDiff_cubicAtomPhase r s).continuous).pow 3
  have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
    (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
    (f := fun x : ℝ ↦ (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) ^ 3)
    (hcont.intervalIntegrable 0 (2 * Real.pi))
  have hint_cast :
      (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        ((cubicAtomPhase r s (x + t) - cubicAtomPhase r s x : ℝ) : ℂ) ^ 3) =
      ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) ^ 3 : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply, Complex.ofReal_pow] using hcomm
  rw [hint_cast]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = (-1) * Complex.I := by rw [Complex.I_sq]
      _ = -Complex.I := by ring
  rw [hI3]
  have hprod : (2 * Real.pi : ℂ)⁻¹ * -Complex.I *
      ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) ^ 3 : ℝ) : ℂ) =
      ((-((2 * Real.pi)⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) ^ 3) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  change (((2 * Real.pi : ℂ)⁻¹ * -Complex.I *
      ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) ^ 3 : ℝ) : ℂ))).im = _
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
    mul_one, zero_mul, add_zero, cubic_autocorrelation_atom hbal t]

/-! ### 2. Banach-Valued Taylor Estimate (`eq:b-taylor`) and Lemma 2.5 (`lem:approx-atoms`) -/

/-- Scalar Mean-Value Taylor bound: if $g \in C^m(\mathbb{R}; \mathbb{R})$ has vanishing
derivatives $g^{(j)}(0) = 0$ for all $j < m$ and $|g^{(m)}(\sigma)| \le M$ for all
$|\sigma| \le |\tau|$, then $|g(\tau)| \le M |\tau|^m$. -/
private lemma abs_le_of_iteratedDeriv_zero_and_bound {g : ℝ → ℝ} {m : ℕ} (hg : ContDiff ℝ m g)
    (hzero : ∀ j : ℕ, j < m → iteratedDeriv j g 0 = 0)
    {M τ : ℝ} (hM : 0 ≤ M) (hbound : ∀ σ : ℝ, |σ| ≤ |τ| → |iteratedDeriv m g σ| ≤ M) :
    |g τ| ≤ M * |τ| ^ m := by
  induction m generalizing g τ with
  | zero =>
    simpa using hbound τ le_rfl
  | succ m ih =>
    have hg1 : ContDiff ℝ m (deriv g) :=
      (contDiff_succ_iff_deriv.mp hg).2.2
    have hzero1 : ∀ j : ℕ, j < m → iteratedDeriv j (deriv g) 0 = 0 := fun j hj ↦ by
      rw [← iteratedDeriv_succ']
      exact hzero (j + 1) (Nat.succ_lt_succ hj)
    have hbound1 : ∀ σ : ℝ, |σ| ≤ |τ| → |iteratedDeriv m (deriv g) σ| ≤ M := fun σ hσ ↦ by
      rw [← iteratedDeriv_succ']
      exact hbound σ hσ
    have hderiv_le : ∀ σ ∈ segment ℝ (0 : ℝ) τ, ‖deriv g σ‖ ≤ M * |τ| ^ m := fun σ hσ ↦ by
      rw [Real.norm_eq_abs]
      have hσ_le : |σ| ≤ |τ| := by
        rw [segment_eq_Icc'] at hσ
        rcases le_total 0 τ with h0τ | hτ0
        · rw [min_eq_left h0τ, max_eq_right h0τ] at hσ
          rw [abs_of_nonneg hσ.1, abs_of_nonneg h0τ]
          exact hσ.2
        · rw [min_eq_right hτ0, max_eq_left hτ0] at hσ
          rw [abs_of_nonpos hσ.2, abs_of_nonpos hτ0]
          linarith [hσ.1]
      have h_ih : |deriv g σ| ≤ M * |σ| ^ m :=
        ih hg1 hzero1 (fun y (hy : |y| ≤ |σ|) ↦ hbound1 y (hy.trans hσ_le))
      exact h_ih.trans (by gcongr)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := deriv g) (s := segment ℝ (0 : ℝ) τ) (x := 0) (y := τ)
      (fun σ _ ↦ ((hg.differentiable (by simp)).differentiableAt).hasDerivAt.hasDerivWithinAt)
      hderiv_le (convex_segment 0 τ) (left_mem_segment ℝ 0 τ) (right_mem_segment ℝ 0 τ)
    have hg0 : g 0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ m)
    rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hmvt
    calc |g τ| ≤ (M * |τ| ^ m) * |τ| := hmvt
      _ = M * |τ| ^ (m + 1) := by rw [pow_succ]; ring

/-- Equation (`eq:b-taylor`): there exists a universal constant $C > 0$ such that for every
balanced pair $(r, s)$ with $N = r + s$ and every $|\tau| \le 1$,
$\left\|b_{r,s}(\tau) + \frac{\tau^3 \lambda_{r,s}}{6} E_{r,s}\right\|_Y \le C |\tau|^5 N^{-2}$. -/
theorem b_taylor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {r s : ℕ}, IsBalancedPair r s → ∀ {τ : ℝ}, |τ| ≤ 1 →
      ‖cubicAutocorrFamily r s τ +
        ((τ ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s‖ ≤
      C * |τ| ^ 5 * (((r + s : ℕ) : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C5, hC5_pos, hC5⟩ := fifth_order_autocorrelation_bound
  refine ⟨C5, hC5_pos, ?_⟩
  intro r s hbal τ hτ
  let R : ℝ → WeightedSineSpace := fun σ ↦
    cubicAutocorrFamily r s σ + ((σ ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s
  obtain ⟨ℓ, hℓ_norm, hℓ_val⟩ := exists_dual_vector'' ℝ (R τ)
  let g : ℝ → ℝ := fun σ ↦ ℓ (R σ)
  have hpoly_smooth : ContDiff ℝ 5
      (fun σ : ℝ ↦ ((σ ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) :=
    (((contDiff_id.pow 3).mul contDiff_const).div_const 6).smul contDiff_const
  have hR_smooth : ContDiff ℝ 5 R :=
    (contDiff5_cubicAutocorrFamily r s).add hpoly_smooth
  have hg_smooth : ContDiff ℝ 5 g := ℓ.contDiff.comp hR_smooth
  have hpoly_deriv (k : ℕ) (σ : ℝ) :
      iteratedDeriv k (fun x : ℝ ↦ ((x ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) σ =
      (iteratedDeriv k (fun x : ℝ ↦ (x ^ 3 * cubicAtomCoeff r s) / 6) σ) • triangleAtom r s := by
    induction k generalizing σ with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hd_poly : DifferentiableAt ℝ
          (iteratedDeriv k (fun x : ℝ ↦ (x ^ 3 * cubicAtomCoeff r s) / 6)) σ :=
        ((((contDiff_id.pow 3).mul contDiff_const).div_const (6 : ℝ)).differentiable_iteratedDeriv
          k (WithTop.coe_lt_top (k : ℕ∞))).differentiableAt
      have hd : HasDerivAt
          (fun x : ℝ ↦ (iteratedDeriv k (fun u : ℝ ↦ (u ^ 3 * cubicAtomCoeff r s) / 6) x) •
            triangleAtom r s)
          ((deriv (iteratedDeriv k (fun u : ℝ ↦ (u ^ 3 * cubicAtomCoeff r s) / 6)) σ) •
            triangleAtom r s) σ :=
        hd_poly.hasDerivAt.smul_const (triangleAtom r s)
      have hfun :
          (fun x : ℝ ↦
            iteratedDeriv k (fun u : ℝ ↦ ((u ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) x) =
          fun x : ℝ ↦
            (iteratedDeriv k (fun u : ℝ ↦ (u ^ 3 * cubicAtomCoeff r s) / 6) x) •
              triangleAtom r s := funext ih
      change deriv (fun x : ℝ ↦ iteratedDeriv k (fun u : ℝ ↦
        ((u ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) x) σ = _
      rw [hfun]
      exact hd.deriv
  have hd1 : deriv (fun x : ℝ ↦ (x ^ 3 * cubicAtomCoeff r s) / 6) =
      fun x : ℝ ↦ (x ^ 2 * cubicAtomCoeff r s) / 2 := by
    ext x
    have h :=
      (((HasDerivAt.pow (hasDerivAt_id x) 3).mul_const (cubicAtomCoeff r s)).div_const
        (6 : ℝ)).deriv
    simp only [Pi.pow_apply, Nat.cast_ofNat, id_eq] at h
    rw [h]
    ring
  have hd2 : deriv (fun x : ℝ ↦ (x ^ 2 * cubicAtomCoeff r s) / 2) =
      fun x : ℝ ↦ x * cubicAtomCoeff r s := by
    ext x
    have h :=
      (((HasDerivAt.pow (hasDerivAt_id x) 2).mul_const (cubicAtomCoeff r s)).div_const
        (2 : ℝ)).deriv
    simp only [Pi.pow_apply, Nat.cast_ofNat, id_eq] at h
    rw [h]
    ring
  have hd3 : deriv (fun x : ℝ ↦ x * cubicAtomCoeff r s) = fun _ : ℝ ↦ cubicAtomCoeff r s := by
    ext x
    simp
  have hpoly_0 : iteratedDeriv 0 (fun x : ℝ ↦ (x ^ 3 * cubicAtomCoeff r s) / 6) 0 = 0 := by simp
  have hpoly_1 : iteratedDeriv 1 (fun x : ℝ ↦ (x ^ 3 * cubicAtomCoeff r s) / 6) 0 = 0 := by
    rw [iteratedDeriv_one, hd1]; simp
  have hpoly_2 : iteratedDeriv 2 (fun x : ℝ ↦ (x ^ 3 * cubicAtomCoeff r s) / 6) 0 = 0 := by
    rw [iteratedDeriv_succ', hd1, iteratedDeriv_one, hd2]; simp
  have hpoly_3 : iteratedDeriv 3 (fun x : ℝ ↦ (x ^ 3 * cubicAtomCoeff r s) / 6) 0 =
      cubicAtomCoeff r s := by
    rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_one, hd3]
  have hpoly_4 : iteratedDeriv 4 (fun x : ℝ ↦ (x ^ 3 * cubicAtomCoeff r s) / 6) 0 = 0 := by
    rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_succ', hd3,
      iteratedDeriv_one, deriv_const']
  have hpoly_5 (σ : ℝ) : iteratedDeriv 5 (fun x : ℝ ↦ (x ^ 3 * cubicAtomCoeff r s) / 6) σ = 0 := by
    rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_succ', hd3,
      iteratedDeriv_succ', deriv_const']
    simp
  have hR_deriv (k : ℕ) (hk : k ≤ 5) (σ : ℝ) :
      iteratedDeriv k R σ =
      iteratedDeriv k (cubicAutocorrFamily r s) σ +
      (iteratedDeriv k (fun u : ℝ ↦ (u ^ 3 * cubicAtomCoeff r s) / 6) σ) • triangleAtom r s := by
    have hk' : (k : WithTop ℕ∞) ≤ 5 := WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hk)
    have h1 := ((contDiff5_cubicAutocorrFamily r s).of_le hk').contDiffAt (x := σ)
    have h2 := (hpoly_smooth.of_le hk').contDiffAt (x := σ)
    rw [iteratedDeriv_fun_add h1 h2, hpoly_deriv]
  have hg_zero : ∀ j : ℕ, j < 5 → iteratedDeriv j g 0 = 0 := by
    intro j hj
    dsimp [g]
    rw [← clm_iteratedDeriv_comp ℓ R hR_smooth (Nat.le_of_lt hj) 0, hR_deriv j (Nat.le_of_lt hj) 0]
    interval_cases j
    · simp [cubicAutocorrFamily_zero, hpoly_0]
    · simp [iteratedDeriv1_cubicAutocorrFamily_zero, hpoly_1]
    · simp [iteratedDeriv2_cubicAutocorrFamily_zero, hpoly_2]
    · simp [iteratedDeriv3_cubicAutocorrFamily_zero hbal, hpoly_3]
    · simp [iteratedDeriv4_cubicAutocorrFamily_zero, hpoly_4]
  have hg_bound : ∀ σ : ℝ, |σ| ≤ |τ| →
      |iteratedDeriv 5 g σ| ≤ C5 * (((r + s : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro σ hσ
    dsimp [g]
    rw [← clm_iteratedDeriv_comp ℓ R hR_smooth le_rfl σ, hR_deriv 5 le_rfl σ, hpoly_5, zero_smul,
      add_zero]
    calc |ℓ (iteratedDeriv 5 (cubicAutocorrFamily r s) σ)|
        ≤ ‖ℓ‖ * ‖iteratedDeriv 5 (cubicAutocorrFamily r s) σ‖ := ℓ.le_opNorm _
      _ ≤ 1 * (C5 * (((r + s : ℕ) : ℝ) ^ 2)⁻¹) :=
          mul_le_mul hℓ_norm (hC5 hbal (hσ.trans hτ)) (norm_nonneg _) zero_le_one
      _ = C5 * (((r + s : ℕ) : ℝ) ^ 2)⁻¹ := one_mul _
  have hgt := abs_le_of_iteratedDeriv_zero_and_bound hg_smooth hg_zero (by positivity) hg_bound
  have hnorm_eq : ‖R τ‖ = |g τ| := by
    dsimp [g]
    simp [hℓ_val]
  rw [hnorm_eq]
  calc |g τ| ≤ C5 * (((r + s : ℕ) : ℝ) ^ 2)⁻¹ * |τ| ^ 5 := hgt
    _ = C5 * |τ| ^ 5 * (((r + s : ℕ) : ℝ) ^ 2)⁻¹ := by ring

/-- Equation (`eq:Etilde`): approximate triangle atom
$\widetilde E_{r,s}^\varepsilon = \frac{2 b_{r,s}(\varepsilon) - b_{r,s}(2\varepsilon)}
{\varepsilon^3 \lambda_{r,s}} \in Y_0$. -/
def approxTriangleAtom (r s : ℕ) (ε : ℝ) : WeightedSineSpace :=
  ((ε ^ 3 * cubicAtomCoeff r s)⁻¹) •
    ((2 : ℝ) • cubicAutocorrFamily r s ε - cubicAutocorrFamily r s (2 * ε))

theorem approxTriangleAtom_mem_zeroSlope (r s : ℕ) (ε : ℝ) :
    approxTriangleAtom r s ε ∈ ZeroSlopeSineSpace :=
  ZeroSlopeSineSpace.smul_mem _
    (ZeroSlopeSineSpace.sub_mem
      (ZeroSlopeSineSpace.smul_mem _ (cubicAutocorrFamily_mem_zeroSlope r s ε))
      (cubicAutocorrFamily_mem_zeroSlope r s (2 * ε)))

/-- Lemma 2.5 (`lem:approx-atoms`):
there exists a universal constant $C > 0$ such that for every balanced pair $(r, s)$ and
$0 < \varepsilon \le 1/2$, $\widetilde E_{r,s}^\varepsilon \in Y_0$ and
$\|\widetilde E_{r,s}^\varepsilon - E_{r,s}\|_Y \le C \varepsilon^2 (r + s)$. -/
theorem approx_triangle_atom_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {r s : ℕ}, IsBalancedPair r s → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ‖approxTriangleAtom r s ε - triangleAtom r s‖ ≤ C * ε ^ 2 * ((r + s : ℕ) : ℝ) := by
  obtain ⟨Ct, hCt_pos, hCt⟩ := b_taylor_bound
  refine ⟨12 * Ct, by positivity, ?_⟩
  intro r s hbal ε hε0 hεhalf
  set N : ℝ := ((r + s : ℕ) : ℝ)
  have hN_pos : 0 < N := by
    rcases hbal with ⟨hr1, _, _⟩
    dsimp [N]; positivity
  have hN_ne : N ≠ 0 := hN_pos.ne'
  obtain ⟨hlam_lo, _⟩ := abs_cubicAtomCoeff_bounds hbal
  have hlam_pos : 0 < |cubicAtomCoeff r s| := by
    have : 0 < 3 * (N ^ 3)⁻¹ := by positivity
    linarith
  have hlam_ne : cubicAtomCoeff r s ≠ 0 := abs_pos.mp hlam_pos
  have hscale_ne : ε ^ 3 * cubicAtomCoeff r s ≠ 0 := mul_ne_zero (pow_ne_zero 3 hε0.ne') hlam_ne
  have h_id :
      approxTriangleAtom r s ε - triangleAtom r s =
      ((ε ^ 3 * cubicAtomCoeff r s)⁻¹) •
        ((2 : ℝ) •
            (cubicAutocorrFamily r s ε +
              ((ε ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) -
          (cubicAutocorrFamily r s (2 * ε) +
            (((2 * ε) ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s)) := by
    have h1 :
        (2 : ℝ) •
            (cubicAutocorrFamily r s ε +
              ((ε ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) -
          (cubicAutocorrFamily r s (2 * ε) +
            (((2 * ε) ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) =
        ((2 : ℝ) • cubicAutocorrFamily r s ε - cubicAutocorrFamily r s (2 * ε)) -
          (ε ^ 3 * cubicAtomCoeff r s) • triangleAtom r s := by
      have hcoef :
          (2 : ℝ) • (((ε ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) -
          (((2 * ε) ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s =
          -((ε ^ 3 * cubicAtomCoeff r s) • triangleAtom r s) := by
        rw [smul_smul, ← sub_smul, ← neg_smul]
        congr 1
        ring
      calc (2 : ℝ) •
              (cubicAutocorrFamily r s ε +
                ((ε ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) -
            (cubicAutocorrFamily r s (2 * ε) +
              (((2 * ε) ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s)
          = (2 : ℝ) • cubicAutocorrFamily r s ε - cubicAutocorrFamily r s (2 * ε) +
              ((2 : ℝ) • (((ε ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) -
              (((2 * ε) ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) := by
            rw [smul_add]; abel
        _ = ((2 : ℝ) • cubicAutocorrFamily r s ε - cubicAutocorrFamily r s (2 * ε)) -
              (ε ^ 3 * cubicAtomCoeff r s) • triangleAtom r s := by
            rw [hcoef, ← sub_eq_add_neg]
    rw [h1, approxTriangleAtom]
    simp only [smul_sub, smul_smul]
    rw [inv_mul_cancel₀ hscale_ne, one_smul]
  have hε1 : |ε| ≤ 1 := by rw [abs_of_pos hε0]; linarith
  have h2ε1 : |2 * ε| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hb1 := hCt hbal hε1
  have hb2 := hCt hbal h2ε1
  have hdiff_norm :
      ‖(2 : ℝ) •
          (cubicAutocorrFamily r s ε +
            ((ε ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s) -
        (cubicAutocorrFamily r s (2 * ε) +
          (((2 * ε) ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s)‖ ≤
      34 * Ct * ε ^ 5 * (N ^ 2)⁻¹ := by
    calc ‖(2 : ℝ) • _ - _‖
        ≤ ‖(2 : ℝ) •
            (cubicAutocorrFamily r s ε +
              ((ε ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s)‖ +
          ‖cubicAutocorrFamily r s (2 * ε) +
            (((2 * ε) ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s‖ := norm_sub_le _ _
      _ = 2 * ‖cubicAutocorrFamily r s ε +
              ((ε ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s‖ +
            ‖cubicAutocorrFamily r s (2 * ε) +
              (((2 * ε) ^ 3 * cubicAtomCoeff r s) / 6) • triangleAtom r s‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
      _ ≤ 2 * (Ct * |ε| ^ 5 * (N ^ 2)⁻¹) + Ct * |2 * ε| ^ 5 * (N ^ 2)⁻¹ := by gcongr
      _ = 34 * Ct * ε ^ 5 * (N ^ 2)⁻¹ := by
          rw [abs_of_pos hε0, abs_of_pos (by linarith : 0 < 2 * ε)]
          ring
  have hlam_inv : |cubicAtomCoeff r s|⁻¹ ≤ N ^ 3 / 3 := by
    rw [inv_le_comm₀ hlam_pos (by positivity)]
    have h3 : (N ^ 3 / 3)⁻¹ = 3 * (N ^ 3)⁻¹ := by field_simp [hN_ne]
    rw [h3]
    exact hlam_lo
  rw [h_id, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_pow, abs_of_pos hε0, mul_inv]
  calc (ε ^ 3)⁻¹ * |cubicAtomCoeff r s|⁻¹ *
          ‖(2 : ℝ) • _ - _‖
      ≤ (ε ^ 3)⁻¹ * (N ^ 3 / 3) * (34 * Ct * ε ^ 5 * (N ^ 2)⁻¹) := by
        gcongr
    _ = (34 / 3) * Ct * (ε ^ 5 * (ε ^ 3)⁻¹) * (N ^ 3 * (N ^ 2)⁻¹) := by ring
    _ = (34 / 3) * Ct * ε ^ 2 * N := by
        have hε_pow : ε ^ 5 * (ε ^ 3)⁻¹ = ε ^ 2 := by field_simp [hε0.ne']
        have hN_pow : N ^ 3 * (N ^ 2)⁻¹ = N := by field_simp [hN_ne]
        rw [hε_pow, hN_pow]
    _ ≤ 12 * Ct * ε ^ 2 * N := by
        have : 0 ≤ Ct * ε ^ 2 * N := by positivity
        nlinarith

/-! ### 3. Synthesis Operator $S_\varepsilon$ (`eq:S-epsilon`) and Theorem 2.1 (`thm:synthesis`) -/

/-- Universal constant $C_{\mathrm{atom}} > 0$ from Lemma 2.5 (`approx_triangle_atom_bound`). -/
def approxAtomConst : ℝ :=
  Classical.choose approx_triangle_atom_bound

theorem approxAtomConst_spec :
    0 < approxAtomConst ∧ ∀ {r s : ℕ}, IsBalancedPair r s → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ‖approxTriangleAtom r s ε - triangleAtom r s‖ ≤
        approxAtomConst * ε ^ 2 * ((r + s : ℕ) : ℝ) :=
  Classical.choose_spec approx_triangle_atom_bound

/-- Norm bound $\|\widetilde E_{r,s}^\varepsilon\|_Y \le (2 + C_{\mathrm{atom}}) (r + s)^3$
for balanced $(r, s)$ and $0 < \varepsilon \le 1/2$. -/
theorem norm_approxTriangleAtom_le {r s : ℕ} (hbal : IsBalancedPair r s)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ‖approxTriangleAtom r s ε‖ ≤
      (2 + approxAtomConst) * ((r + s : ℕ) : ℝ) ^ 3 := by
  set N : ℝ := ((r + s : ℕ) : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by
    rcases hbal with ⟨hr1, _, _⟩
    dsimp [N]
    exact_mod_cast (by omega : 1 ≤ r + s)
  have hN_le_N3 : N ≤ N ^ 3 := by nlinarith [sq_nonneg N]
  have hatom := norm_triangleAtom_le hbal.1 (hbal.1.trans hbal.2.1)
  have herr := approxAtomConst_spec.2 hbal hε0 hεhalf
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith [hε0.le, hεhalf]
  have hC0 : 0 ≤ approxAtomConst := approxAtomConst_spec.1.le
  have hN0 : 0 ≤ N := by linarith
  have hC_bound : approxAtomConst * ε ^ 2 * N ≤ approxAtomConst * 1 * N ^ 3 := by
    calc approxAtomConst * ε ^ 2 * N
        ≤ approxAtomConst * 1 * N := by gcongr
      _ ≤ approxAtomConst * 1 * N ^ 3 := by gcongr
  calc ‖approxTriangleAtom r s ε‖
      = ‖(approxTriangleAtom r s ε - triangleAtom r s) + triangleAtom r s‖ := by simp
    _ ≤ ‖approxTriangleAtom r s ε - triangleAtom r s‖ + ‖triangleAtom r s‖ := norm_add_le _ _
    _ ≤ approxAtomConst * ε ^ 2 * N + 2 * N ^ 3 := by linarith
    _ ≤ approxAtomConst * 1 * N ^ 3 + 2 * N ^ 3 := by linarith
    _ = (2 + approxAtomConst) * N ^ 3 := by ring

theorem summable_synthesisSeries (H : ZeroSlopeSineSpace) {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    Summable (fun γ : BalancedIndex ↦
      balancedCoeff H.1 γ • approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε) := by
  obtain ⟨hcost_sum, _, _⟩ := balanced_atomic_decomposition H.2
  refine Summable.of_norm_bounded (hcost_sum.mul_left (2 + approxAtomConst)) fun γ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |balancedCoeff H.1 γ| * ‖approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε‖
      ≤ |balancedCoeff H.1 γ| *
          ((2 + approxAtomConst) * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left
          (norm_approxTriangleAtom_le (isBalancedPair_balancedIndex γ) hε0 hεhalf) (abs_nonneg _)
    _ = (2 + approxAtomConst) *
          (|balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) := by ring

theorem tsum_synthesisSeries_mem_zeroSlope (H : ZeroSlopeSineSpace) {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    (∑' γ : BalancedIndex,
      balancedCoeff H.1 γ • approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε) ∈
    ZeroSlopeSineSpace := by
  have hs := summable_synthesisSeries H hε0 hεhalf
  have hcl : IsClosed (ZeroSlopeSineSpace : Set WeightedSineSpace) :=
    ContinuousLinearMap.isClosed_ker WeightedSineSpace.slopeCLM
  refine hcl.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s ↦ ?_)
  exact ZeroSlopeSineSpace.sum_mem fun γ _ ↦
    ZeroSlopeSineSpace.smul_mem _
      (approxTriangleAtom_mem_zeroSlope (balancedLeft γ) (balancedRight γ) ε)

private lemma norm_tsum_weightedSine_le {ι : Type*} {f : ι → WeightedSineSpace}
    (hf : Summable f) (hfnorm : Summable (fun i ↦ ‖f i‖)) :
    ‖∑' i, f i‖ ≤ ∑' i, ‖f i‖ := by
  obtain ⟨ℓ, hℓ_norm, hℓ_val⟩ := exists_dual_vector'' ℝ (∑' i, f i)
  have hval : ‖∑' i, f i‖ = ℓ (∑' i, f i) := by
    simpa [Real.norm_eq_abs] using hℓ_val.symm
  have hsum_ℓ := ℓ.hasSum hf.hasSum
  rw [hval, ← hsum_ℓ.tsum_eq]
  refine Summable.tsum_le_tsum (fun i ↦ ?_) hsum_ℓ.summable hfnorm
  calc ℓ (f i) ≤ |ℓ (f i)| := le_abs_self _
    _ = ‖ℓ (f i)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ℓ‖ * ‖f i‖ := ℓ.le_opNorm _
    _ ≤ 1 * ‖f i‖ := mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)
    _ = ‖f i‖ := one_mul _

/-- Equation (`eq:S-epsilon`): the bounded linear synthesis operator
$S_\varepsilon : Y_0 \toL[\mathbb{R}] Y_0$ defined for $0 < \varepsilon \le 1/2$ by
$S_\varepsilon H = \sum_{\gamma \in \Gamma} a_\gamma(H)
\widetilde E_{r_\gamma, s_\gamma}^\varepsilon$. -/
def synthesisOp (ε : ℝ) (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ZeroSlopeSineSpace →L[ℝ] ZeroSlopeSineSpace :=
  LinearMap.mkContinuous
    { toFun := fun H ↦
        ⟨∑' γ : BalancedIndex,
          balancedCoeff H.1 γ • approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε,
        tsum_synthesisSeries_mem_zeroSlope H hε0 hεhalf⟩
      map_add' := fun H K ↦ by
        ext1
        dsimp only [Submodule.coe_add]
        simp_rw [balancedCoeff_add, add_smul]
        exact (summable_synthesisSeries H hε0 hεhalf).tsum_add
          (summable_synthesisSeries K hε0 hεhalf)
      map_smul' := fun c H ↦ by
        ext1
        change (∑' γ : BalancedIndex,
          balancedCoeff (c • H.1) γ • approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε) =
          c • ∑' γ : BalancedIndex,
            balancedCoeff H.1 γ • approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε
        simp_rw [balancedCoeff_smul, mul_smul]
        exact Summable.tsum_const_smul c (summable_synthesisSeries H hε0 hεhalf) }
    ((3 / 2 : ℝ) * (2 + approxAtomConst))
    (fun H ↦ by
      obtain ⟨hcost_sum, hcost_le, _⟩ := balanced_atomic_decomposition H.2
      have hterm_le (γ : BalancedIndex) :
          ‖balancedCoeff H.1 γ • approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε‖ ≤
          (2 + approxAtomConst) *
            (|balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |balancedCoeff H.1 γ| * ‖approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε‖
            ≤ |balancedCoeff H.1 γ| *
                ((2 + approxAtomConst) * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left
                (norm_approxTriangleAtom_le (isBalancedPair_balancedIndex γ) hε0 hεhalf)
                (abs_nonneg _)
          _ = (2 + approxAtomConst) *
                (|balancedCoeff H.1 γ| *
                  ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) := by ring
      have hnorm_sum : Summable (fun γ : BalancedIndex ↦
          ‖balancedCoeff H.1 γ • approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hcost_sum.mul_left _)
      change ‖∑' γ : BalancedIndex,
        balancedCoeff H.1 γ • approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε‖ ≤ _
      calc ‖∑' γ : BalancedIndex,
              balancedCoeff H.1 γ • approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε‖
          ≤ ∑' γ : BalancedIndex,
              ‖balancedCoeff H.1 γ •
                approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε‖ :=
            norm_tsum_weightedSine_le (summable_synthesisSeries H hε0 hεhalf) hnorm_sum
        _ ≤ ∑' γ : BalancedIndex,
              (2 + approxAtomConst) *
                (|balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) :=
            Summable.tsum_le_tsum hterm_le hnorm_sum (hcost_sum.mul_left _)
        _ = (2 + approxAtomConst) *
              (∑' γ : BalancedIndex,
                |balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) :=
            tsum_mul_left
        _ ≤ (2 + approxAtomConst) * ((3 / 2 : ℝ) * ‖H.1‖) :=
            mul_le_mul_of_nonneg_left hcost_le (by linarith [approxAtomConst_spec.1])
        _ = (3 / 2 : ℝ) * (2 + approxAtomConst) * ‖H‖ := by
            change (2 + approxAtomConst) * ((3 / 2 : ℝ) * ‖H‖) = _
            ring)

/-- Operator-norm proximity to the identity (`eq:Neumann-small`):
there exists $C > 0$ such that $\|S_\varepsilon - I\|_{Y_0 \to Y_0} \le C \varepsilon^2$ for all
$0 < \varepsilon \le 1/2$. -/
theorem norm_synthesisOp_sub_id_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2),
      ‖synthesisOp ε hε0 hεhalf - ContinuousLinearMap.id ℝ ZeroSlopeSineSpace‖ ≤ C * ε ^ 2 := by
  refine ⟨(3 / 2 : ℝ) * approxAtomConst, mul_pos (by norm_num) approxAtomConst_spec.1, ?_⟩
  intro ε hε0 hεhalf
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (by norm_num) approxAtomConst_spec.1.le) (sq_nonneg ε)) fun H ↦ ?_
  obtain ⟨hcost_sum, hcost_le, hhasSum⟩ := balanced_atomic_decomposition H.2
  simp only [balancedCoeffLM_apply] at hcost_sum hcost_le hhasSum
  have hsub_val :
      ((synthesisOp ε hε0 hεhalf - ContinuousLinearMap.id ℝ ZeroSlopeSineSpace) H :
        WeightedSineSpace) =
      ∑' γ : BalancedIndex,
        balancedCoeff H.1 γ •
          (approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε -
            triangleAtom (balancedLeft γ) (balancedRight γ)) := by
    change (∑' γ : BalancedIndex,
      balancedCoeff H.1 γ • approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε) - H.1 = _
    have hsum_sub := (summable_synthesisSeries H hε0 hεhalf).tsum_sub hhasSum.summable
    rw [hhasSum.tsum_eq] at hsum_sub
    rw [← hsum_sub]
    refine tsum_congr fun γ ↦ ?_
    rw [smul_sub]
  have hdiff_summable :
      Summable (fun γ : BalancedIndex ↦
        balancedCoeff H.1 γ •
          (approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε -
            triangleAtom (balancedLeft γ) (balancedRight γ))) := by
    have h := (summable_synthesisSeries H hε0 hεhalf).sub hhasSum.summable
    convert h using 1
    ext γ
    rw [smul_sub]
  have hCε_nonneg : 0 ≤ approxAtomConst * ε ^ 2 :=
    mul_nonneg approxAtomConst_spec.1.le (sq_nonneg ε)
  have hterm_bound (γ : BalancedIndex) :
      ‖balancedCoeff H.1 γ •
        (approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε -
          triangleAtom (balancedLeft γ) (balancedRight γ))‖ ≤
      (approxAtomConst * ε ^ 2) *
        (|balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) := by
    have hbal := isBalancedPair_balancedIndex γ
    have hN1 : (1 : ℝ) ≤ ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) := by
      rcases hbal with ⟨hr1, _, _⟩
      exact_mod_cast (by omega : 1 ≤ balancedLeft γ + balancedRight γ)
    have hN_le_N3 :
        ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ≤
        ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3 := by
      nlinarith [sq_nonneg ((balancedLeft γ + balancedRight γ : ℕ) : ℝ)]
    rw [norm_smul, Real.norm_eq_abs]
    calc |balancedCoeff H.1 γ| *
            ‖approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε -
              triangleAtom (balancedLeft γ) (balancedRight γ)‖
        ≤ |balancedCoeff H.1 γ| *
            (approxAtomConst * ε ^ 2 * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (approxAtomConst_spec.2 hbal hε0 hεhalf) (abs_nonneg _)
      _ ≤ |balancedCoeff H.1 γ| *
            (approxAtomConst * ε ^ 2 * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) := by
          gcongr
      _ = (approxAtomConst * ε ^ 2) *
            (|balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) := by ring
  have hdiff_norm_sum : Summable (fun γ : BalancedIndex ↦
      ‖balancedCoeff H.1 γ •
        (approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε -
          triangleAtom (balancedLeft γ) (balancedRight γ))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound (hcost_sum.mul_left _)
  change ‖((synthesisOp ε hε0 hεhalf - ContinuousLinearMap.id ℝ ZeroSlopeSineSpace) H :
    WeightedSineSpace)‖ ≤ _
  rw [hsub_val]
  calc ‖∑' γ : BalancedIndex,
          balancedCoeff H.1 γ •
            (approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε -
              triangleAtom (balancedLeft γ) (balancedRight γ))‖
      ≤ ∑' γ : BalancedIndex,
          ‖balancedCoeff H.1 γ •
            (approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε -
              triangleAtom (balancedLeft γ) (balancedRight γ))‖ :=
        norm_tsum_weightedSine_le hdiff_summable hdiff_norm_sum
    _ ≤ ∑' γ : BalancedIndex,
          (approxAtomConst * ε ^ 2) *
            (|balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) :=
        Summable.tsum_le_tsum hterm_bound hdiff_norm_sum (hcost_sum.mul_left _)
    _ = (approxAtomConst * ε ^ 2) *
          (∑' γ : BalancedIndex,
            |balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) :=
        tsum_mul_left
    _ ≤ (approxAtomConst * ε ^ 2) * ((3 / 2 : ℝ) * ‖H.1‖) :=
        mul_le_mul_of_nonneg_left hcost_le hCε_nonneg
    _ = (3 / 2 : ℝ) * approxAtomConst * ε ^ 2 * ‖H‖ := by
        change (approxAtomConst * ε ^ 2) * ((3 / 2 : ℝ) * ‖H‖) = _
        ring

/-- Any smooth, real, odd, $2\pi$-periodic function $P$ with $P'(0) = 0$ is represented by an
element of `ZeroSlopeSineSpace`. -/
private lemma exists_zeroSlopeSineElem_of_smooth_odd (P : ℝ → ℝ)
    (hper : Function.Periodic P (2 * Real.pi)) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) P)
    (hodd : ∀ x : ℝ, P (-x) = -P x) (hderiv0 : deriv P 0 = 0) :
    ∃ H : ZeroSlopeSineSpace, ∀ t : ℝ, H.1.evalReal t = P t := by
  let fC : ℝ → ℂ := fun x ↦ (P x : ℂ)
  have hfC_per : Function.Periodic fC (2 * Real.pi) := fun x ↦ by simp [fC, hper x]
  have hfC_smooth : ContDiff ℝ (⊤ : ℕ∞) fC := Complex.ofRealCLM.contDiff.comp hsmooth
  have hfC5 : ContDiff ℝ 5 fC := hfC_smooth.of_le (by simp)
  obtain ⟨M5, hM5⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hfC5.continuous_iteratedDeriv 5 le_rfl).continuousOn
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hfC_smooth.continuous.continuousOn
  set M : ℝ := max 1 (max M0 M5)
  have hM0' : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖fC x‖ ≤ M := fun x hx ↦
    (hM0 x hx).trans ((le_max_left M0 M5).trans (le_max_right 1 _))
  have hM5' : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖iteratedDeriv 5 fC x‖ ≤ M := fun x hx ↦
    (hM5 x hx).trans ((le_max_right M0 M5).trans (le_max_right 1 _))
  let fT : C(Torus, ℂ) := liftPeriodicC fC hfC_per hfC_smooth.continuous
  have hcoeff_decay (m : ℤ) :
      (1 + (|m| : ℝ) ^ 3) * ‖fourierCoeff fT m‖ ≤ (12 * M) * ((1 + (m : ℝ) ^ 2)⁻¹) := by
    rw [fourierCoeff_eq_torusFourierCoeff fT fC
      (liftPeriodicC_coe fC hfC_per hfC_smooth.continuous)]
    exact norm_torusFourierCoeff_le_of_contDiff5 fC hfC_per hfC5 hM0' hM5' m
  have hcoeff_summable : Summable (fourierCoeff fT) := by
    refine Summable.of_norm_bounded (summable_inv_one_add_sq_int.mul_left (12 * M)) fun m ↦ ?_
    have h1 : (1 : ℝ) ≤ 1 + (|(m : ℤ)| : ℝ) ^ 3 :=
      le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) 3)
    calc ‖fourierCoeff fT m‖ ≤ (1 + (|m| : ℝ) ^ 3) * ‖fourierCoeff fT m‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
      _ ≤ (12 * M) * ((1 + (m : ℝ) ^ 2)⁻¹) := hcoeff_decay m
  have hcoeff_symm (m : ℤ) : fourierCoeff fT (-m) = -fourierCoeff fT m := by
    rw [fourierCoeff_eq_torusFourierCoeff fT fC
        (liftPeriodicC_coe fC hfC_per hfC_smooth.continuous),
      fourierCoeff_eq_torusFourierCoeff fT fC
        (liftPeriodicC_coe fC hfC_per hfC_smooth.continuous),
      torusFourierCoeff_def, torusFourierCoeff_def]
    have hper_int : Function.Periodic
        (fun x : ℝ ↦ fC x * Complex.exp (-((-m : ℤ) : ℂ) * (x : ℝ) * Complex.I))
        (2 * Real.pi) := fun x ↦ by
      have hexp_per :
          Complex.exp (-((-m : ℤ) : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-((-m : ℤ) : ℂ) * (x : ℝ) * Complex.I) := by
        have harg : -((-m : ℤ) : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
            -((-m : ℤ) : ℂ) * (x : ℝ) * Complex.I + (m : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      dsimp only
      rw [hfC_per x, hexp_per]
    have hshift := hper_int.intervalIntegral_add_eq (0 : ℝ) (-2 * Real.pi)
    rw [zero_add, show -2 * Real.pi + 2 * Real.pi = 0 by ring,
      show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring] at hshift
    have hcomp := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2 * Real.pi)
      (fun x : ℝ ↦ fC x * Complex.exp (-((-m : ℤ) : ℂ) * (x : ℝ) * Complex.I))).symm
    have hshift' :
        (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          fC x * Complex.exp (-((-m : ℤ) : ℂ) * (x : ℝ) * Complex.I)) =
        ∫ x : ℝ in -(2 * Real.pi)..(0 : ℝ),
          fC x * Complex.exp (-((-m : ℤ) : ℂ) * (x : ℝ) * Complex.I) := by
      simpa [neg_mul] using hshift
    have hcomp' :
        (∫ x : ℝ in -(2 * Real.pi)..(0 : ℝ),
          fC x * Complex.exp (-((-m : ℤ) : ℂ) * (x : ℝ) * Complex.I)) =
        ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          fC (-x) * Complex.exp (-((-m : ℤ) : ℂ) * (-x : ℝ) * Complex.I) := by
      simpa using hcomp
    have hmain_int :
        (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          fC x * Complex.exp (-((-m : ℤ) : ℂ) * (x : ℝ) * Complex.I)) =
        ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          fC (-x) * Complex.exp (-((-m : ℤ) : ℂ) * (-x : ℝ) * Complex.I) := hshift'.trans hcomp'
    have harg1 :
        (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          fC x * Complex.exp (-((-m : ℤ) : ℂ) * (x : ℝ) * Complex.I)) =
        ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          fC x * Complex.exp (-(((-m : ℤ) : ℂ) * (x : ℝ) * Complex.I)) :=
      intervalIntegral.integral_congr fun x _ ↦ by ring_nf
    rw [← harg1, hmain_int]
    have hneg_integrand :
        (fun x : ℝ ↦ fC (-x) * Complex.exp (-((-m : ℤ) : ℂ) * (-x : ℝ) * Complex.I)) =
        fun x : ℝ ↦ -(fC x * Complex.exp (-((m : ℤ) : ℂ) * (x : ℝ) * Complex.I)) := by
      ext x
      dsimp [fC]
      rw [hodd x, Complex.ofReal_neg]
      push_cast
      ring_nf
    rw [hneg_integrand, intervalIntegral.integral_neg, mul_neg]
    congr 2
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring_nf
  have hcoeff_zero : fourierCoeff fT 0 = 0 := by
    have h0 := hcoeff_symm 0
    rw [neg_zero] at h0
    exact CharZero.eq_neg_self_iff.mp h0
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else
      2 * ((2 * Real.pi)⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        P x * Real.sin ((n : ℝ) * x))
  have hodd_cos (n : ℕ) :
      (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), P x * Real.cos ((n : ℝ) * x)) = 0 := by
    have hper_pc : Function.Periodic (fun x : ℝ ↦ P x * Real.cos ((n : ℝ) * x))
        (2 * Real.pi) := fun x ↦ by
      have hcos_p : Real.cos ((n : ℝ) * (x + 2 * Real.pi)) = Real.cos ((n : ℝ) * x) := by
        rw [show (n : ℝ) * (x + 2 * Real.pi) = (n : ℝ) * x + (n : ℤ) * (2 * Real.pi) by
          push_cast; ring]
        exact Real.cos_add_int_mul_two_pi _ n
      simp [hper x, hcos_p]
    have hsh := hper_pc.intervalIntegral_add_eq (0 : ℝ) (-2 * Real.pi)
    rw [zero_add, show -2 * Real.pi + 2 * Real.pi = 0 by ring,
      show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring] at hsh
    have hneg : (∫ x : ℝ in -(2 * Real.pi)..(0 : ℝ), P x * Real.cos ((n : ℝ) * x)) =
        -(∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), P x * Real.cos ((n : ℝ) * x)) := by
      have hcomp :
          (∫ x : ℝ in -(2 * Real.pi)..(0 : ℝ), P x * Real.cos ((n : ℝ) * x)) =
          ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), P (-x) * Real.cos ((n : ℝ) * -x) := by
        simpa using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2 * Real.pi)
          (fun x : ℝ ↦ P x * Real.cos ((n : ℝ) * x))).symm
      rw [hcomp]
      have heq : (fun x : ℝ ↦ P (-x) * Real.cos ((n : ℝ) * -x)) =
          fun x : ℝ ↦ -(P x * Real.cos ((n : ℝ) * x)) := by
        ext x; rw [hodd x, mul_neg, Real.cos_neg]; ring
      rw [heq, intervalIntegral.integral_neg]
    linarith
  have hcoeff_nat {n : ℕ} (hn : n ≠ 0) :
      fourierCoeff fT (n : ℤ) = -((a n : ℝ) : ℂ) * Complex.I / 2 := by
    have hfT_val (x : ℝ) : fT (x : Torus) = fC x := liftPeriodicC_coe fC hfC_per _ x
    rw [fourierCoeff_eq_torusFourierCoeff fT fC hfT_val (n : ℤ), torusFourierCoeff_def]
    have hcomm_sin := Complex.ofRealCLM.intervalIntegral_comp_comm
      (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
      (f := fun x : ℝ ↦ P x * Real.sin ((n : ℝ) * x))
      ((hsmooth.continuous.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 (2 * Real.pi))
    have hcomm_cos := Complex.ofRealCLM.intervalIntegral_comp_comm
      (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
      (f := fun x : ℝ ↦ P x * Real.cos ((n : ℝ) * x))
      ((hsmooth.continuous.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 (2 * Real.pi))
    have hint_expand :
        (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          fC x * Complex.exp (-((n : ℤ) : ℂ) * (x : ℝ) * Complex.I)) =
        ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), P x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
        ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), P x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) *
          Complex.I := by
      have heq_int :
          (fun x : ℝ ↦ fC x * Complex.exp (-((n : ℤ) : ℂ) * (x : ℝ) * Complex.I)) =
          fun x : ℝ ↦ ((P x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
            ((P x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
        ext x
        dsimp [fC]
        have hexp : Complex.exp (-((n : ℤ) : ℂ) * (x : ℝ) * Complex.I) =
            Complex.cos ((n : ℝ) * x) - Complex.sin ((n : ℝ) * x) * Complex.I := by
          rw [show -((n : ℤ) : ℂ) * (x : ℝ) * Complex.I =
            -(((n : ℝ) * x : ℝ) * Complex.I) by push_cast; ring, Complex.exp_neg,
            Complex.exp_mul_I]
          apply inv_eq_of_mul_eq_one_right
          calc (Complex.cos (((n : ℝ) * x : ℝ) : ℂ) +
                  Complex.sin (((n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
                (Complex.cos ((n : ℝ) * x) - Complex.sin ((n : ℝ) * x) * Complex.I)
              = Complex.cos ((n : ℝ) * x) ^ 2 -
                  Complex.sin ((n : ℝ) * x) ^ 2 * Complex.I ^ 2 := by push_cast; ring
            _ = Complex.cos ((n : ℝ) * x) ^ 2 + Complex.sin ((n : ℝ) * x) ^ 2 := by
                  rw [Complex.I_sq]; ring
            _ = 1 := Complex.cos_sq_add_sin_sq _
        rw [hexp]
        push_cast
        ring
      have hsub_int := intervalIntegral.integral_sub (μ := volume)
        (f := fun x : ℝ ↦ ((P x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ))
        (g := fun x : ℝ ↦ ((P x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I)
        ((Complex.continuous_ofReal.comp (hsmooth.continuous.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))).intervalIntegrable 0 (2 * Real.pi))
        (((Complex.continuous_ofReal.comp (hsmooth.continuous.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id)))).mul
          continuous_const).intervalIntegrable 0 (2 * Real.pi))
      have hmul_int := intervalIntegral.integral_mul_const (μ := volume) Complex.I
        (fun x : ℝ ↦ ((P x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) (a := 0) (b := 2 * Real.pi)
      rw [heq_int]
      calc (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
              ((P x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
                ((P x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I)
          = (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), ((P x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ)) -
              (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                ((P x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I) := hsub_int
        _ = ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), P x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
              ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                P x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
            rw [hmul_int]
            change (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                Complex.ofRealCLM (P x * Real.cos ((n : ℝ) * x))) -
              (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                Complex.ofRealCLM (P x * Real.sin ((n : ℝ) * x))) * Complex.I =
              Complex.ofRealCLM (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), P x * Real.cos ((n : ℝ) * x)) -
              Complex.ofRealCLM (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), P x * Real.sin ((n : ℝ) * x)) *
                Complex.I
            rw [hcomm_cos, hcomm_sin]
    have hreassoc :
        (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          fC x * Complex.exp (-(((n : ℤ) : ℂ) * (x : ℝ) * Complex.I))) =
        ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          fC x * Complex.exp (-((n : ℤ) : ℂ) * (x : ℝ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      congr 2; ring
    rw [hreassoc, hint_expand, hodd_cos n, Complex.ofReal_zero, zero_sub]
    dsimp [a]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)]
    push_cast
    ring
  have ha_summable : Summable (fun n : ℕ ↦ (n : ℝ) ^ 3 * |a n|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_inv_one_add_sq_int.comp_injective Nat.cast_injective).mul_left (24 * M))
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, Function.comp_apply]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (by positivity))
    · have han_norm : |a n| = 2 * ‖fourierCoeff fT (n : ℤ)‖ := by
        rw [hcoeff_nat hn, norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, Complex.norm_ofNat]
        ring
      rw [han_norm]
      have hdec := hcoeff_decay (n : ℤ)
      have hn3 : (n : ℝ) ^ 3 ≤ 1 + (|(n : ℤ)| : ℝ) ^ 3 := by simp
      calc (n : ℝ) ^ 3 * (2 * ‖fourierCoeff fT (n : ℤ)‖)
          = 2 * ((n : ℝ) ^ 3 * ‖fourierCoeff fT (n : ℤ)‖) := by ring
        _ ≤ 2 * ((1 + (|(n : ℤ)| : ℝ) ^ 3) * ‖fourierCoeff fT (n : ℤ)‖) := by gcongr
        _ ≤ 2 * ((12 * M) * ((1 + ((n : ℤ) : ℝ) ^ 2)⁻¹)) := by gcongr
        _ = (24 * M) * ((fun m : ℤ ↦ (1 + (m : ℝ) ^ 2)⁻¹) ∘ Nat.cast) n := by
            simp only [Function.comp_apply, Int.cast_natCast]
            ring
  let H₀ : WeightedSineSpace :=
    { coeff := a
      coeff_zero := by simp [a]
      summable_cube := ha_summable }
  have heval_H₀ (t : ℝ) : H₀.evalReal t = P t := by
    have hpt := has_pointwise_sum_fourier_series_of_summable hcoeff_summable (t : Torus)
    have hft_val : fT (t : Torus) = (P t : ℂ) :=
      liftPeriodicC_coe fC hfC_per hfC_smooth.continuous t
    rw [hft_val] at hpt
    have hnat : HasSum (fun n : ℕ ↦
        (fourierCoeff fT (n : ℤ) * fourier (n : ℤ) (t : Torus) +
          fourierCoeff fT (-(n : ℤ)) * fourier (-(n : ℤ)) (t : Torus))) (P t : ℂ) := by
      have hsplit := hpt.nat_add_neg
      simpa [hcoeff_zero, smul_eq_mul] using hsplit
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hterm_eq (n : ℕ) :
        fourierCoeff fT (n : ℤ) * fourier (n : ℤ) (t : Torus) +
          fourierCoeff fT (-(n : ℤ)) * fourier (-(n : ℤ)) (t : Torus) =
        ((H₀.coeff n * Real.sin ((n : ℝ) * t) : ℝ) : ℂ) := by
      rw [hcoeff_symm (n : ℤ)]
      by_cases hn : n = 0
      · subst hn; simp [H₀, a]
      · have hfn_pos : fourier (n : ℤ) (t : Torus) = Complex.exp ((n : ℂ) * t * Complex.I) := by
          rw [fourier_coe_apply]
          congr 1
          push_cast
          field_simp [hpi_ne]
        have hfn_neg :
            fourier (-(n : ℤ)) (t : Torus) = Complex.exp (-((n : ℂ) * t * Complex.I)) := by
          rw [fourier_coe_apply]
          congr 1
          push_cast
          field_simp [hpi_ne]
        rw [hcoeff_nat hn, hfn_pos, hfn_neg, Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
        have hinv : (Complex.cos ((n : ℂ) * t) + Complex.sin ((n : ℂ) * t) * Complex.I)⁻¹ =
            Complex.cos ((n : ℂ) * t) - Complex.sin ((n : ℂ) * t) * Complex.I := by
          apply inv_eq_of_mul_eq_one_right
          calc (Complex.cos ((n : ℂ) * t) + Complex.sin ((n : ℂ) * t) * Complex.I) *
                (Complex.cos ((n : ℂ) * t) - Complex.sin ((n : ℂ) * t) * Complex.I)
              = Complex.cos ((n : ℂ) * t) ^ 2 - Complex.sin ((n : ℂ) * t) ^ 2 * Complex.I ^ 2 := by
                ring
            _ = Complex.cos ((n : ℂ) * t) ^ 2 + Complex.sin ((n : ℂ) * t) ^ 2 := by
                rw [Complex.I_sq]; ring
            _ = 1 := Complex.cos_sq_add_sin_sq _
        rw [hinv]
        dsimp [H₀]
        simp only [Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_natCast]
        calc -((a n : ℝ) : ℂ) * Complex.I / 2 *
                (Complex.cos ((n : ℂ) * t) + Complex.sin ((n : ℂ) * t) * Complex.I) +
              -(-((a n : ℝ) : ℂ) * Complex.I / 2) *
                (Complex.cos ((n : ℂ) * t) - Complex.sin ((n : ℂ) * t) * Complex.I)
            = -((a n : ℝ) : ℂ) * Complex.sin ((n : ℂ) * t) * Complex.I ^ 2 := by ring
          _ = ((a n : ℝ) : ℂ) * Complex.sin ((n : ℂ) * t) := by rw [Complex.I_sq]; ring
    simp_rw [hterm_eq] at hnat
    have hre := Complex.reCLM.hasSum hnat
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    exact hre.tsum_eq
  have hH₀_zero : H₀ ∈ ZeroSlopeSineSpace := by
    change H₀.slope = 0
    have hd1 := hasDerivAt_evalReal_zero H₀
    rw [funext heval_H₀] at hd1
    exact hd1.deriv.symm.trans hderiv0
  exact ⟨⟨H₀, hH₀_zero⟩, heval_H₀⟩

/-- Theorem 2.1 (`thm:synthesis`, Small-phase autocorrelation synthesis):
Let $P : \mathbb{R} \to \mathbb{R}$ be a smooth, real, odd, $2\pi$-periodic function with
$P'(0) = 0$. Given $\delta > 0$, there exist real coefficients $(\Lambda_\ell)$
and smooth $2\pi$-periodic real phase functions $(\theta_\ell)_{\ell \in \mathbb{N}}$ such that:
1. $\sum_{\ell=0}^\infty |\Lambda_\ell| < \infty$ (`eq:synthesis-l1`),
2. $\|\theta_\ell\|_{C^1} = \sup_x |\theta_\ell(x)| + \sup_x |\theta_\ell'(x)| < \delta$ for
   every $\ell$ (`eq:synthesis-small`), and
3. $P(t) = \sum_{\ell=0}^\infty \Lambda_\ell B_{e^{i\theta_\ell}}(t)$ absolutely and uniformly in
   $t \in \mathbb{R}$ (`eq:synthesis-identity`). -/
theorem small_phase_autocorrelation_synthesis (P : ℝ → ℝ)
    (hper : Function.Periodic P (2 * Real.pi)) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) P)
    (hodd : ∀ x : ℝ, P (-x) = -P x) (hderiv0 : deriv P 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Λ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ)
      (hθ_per : ∀ ℓ : ℕ, Function.Periodic (θ ℓ) (2 * Real.pi))
      (hθ_smooth : ∀ ℓ : ℕ, ContDiff ℝ ⊤ (θ ℓ)),
      Summable (fun ℓ : ℕ ↦ |Λ ℓ|) ∧
      (∀ ℓ : ℕ, ∀ x y : ℝ, |θ ℓ x| + |deriv (θ ℓ) y| < δ) ∧
      (∀ t : ℝ, HasSum (fun ℓ : ℕ ↦
        Λ ℓ * imagAutocorrelation
          (circleExpPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous) (t : Torus))
        (P t)) ∧
      TendstoUniformly (fun N : ℕ ↦ fun t : ℝ ↦ ∑ ℓ ∈ Finset.range N,
        Λ ℓ * imagAutocorrelation
          (circleExpPeriodic (θ ℓ) (hθ_per ℓ) (hθ_smooth ℓ).continuous) (t : Torus))
        P atTop := by
  obtain ⟨Cop, hCop_pos, hCop⟩ := norm_synthesisOp_sub_id_le
  let ε : ℝ := min (1 / 2) (min (1 / (2 * Real.sqrt (2 * Cop))) (δ / 40))
  have hε0 : 0 < ε := by
    dsimp [ε]
    refine lt_min (by norm_num) (lt_min ?_ (by positivity))
    positivity
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hε_neumann : ε ≤ 1 / (2 * Real.sqrt (2 * Cop)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε_delta : ε ≤ δ / 40 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hop_norm :
      ‖synthesisOp ε hε0 hεhalf - ContinuousLinearMap.id ℝ ZeroSlopeSineSpace‖ < 1 := by
    have h1 := hCop hε0 hεhalf
    have hε_sq : ε ^ 2 ≤ 1 / (8 * Cop) := by
      have hsq : ε ^ 2 ≤ (1 / (2 * Real.sqrt (2 * Cop))) ^ 2 :=
        pow_le_pow_left₀ hε0.le hε_neumann 2
      have hsqrt_sq : (2 * Real.sqrt (2 * Cop)) ^ 2 = 8 * Cop := by
        calc (2 * Real.sqrt (2 * Cop)) ^ 2
            = 4 * (Real.sqrt (2 * Cop)) ^ 2 := by ring
          _ = 4 * (2 * Cop) := by rw [Real.sq_sqrt (by positivity)]
          _ = 8 * Cop := by ring
      rw [one_div_pow, hsqrt_sq] at hsq
      exact hsq
    calc ‖synthesisOp ε hε0 hεhalf - ContinuousLinearMap.id ℝ ZeroSlopeSineSpace‖
        ≤ Cop * ε ^ 2 := h1
      _ ≤ Cop * (1 / (8 * Cop)) := by gcongr
      _ = 1 / 8 := by field_simp [hCop_pos.ne']
      _ < 1 := by norm_num
  have hop_norm' :
      ‖ContinuousLinearMap.id ℝ ZeroSlopeSineSpace - synthesisOp ε hε0 hεhalf‖ < 1 := by
    rwa [norm_sub_rev]
  let u := Units.oneSub (ContinuousLinearMap.id ℝ ZeroSlopeSineSpace - synthesisOp ε hε0 hεhalf)
    hop_norm'
  have hu_eq : (u : ZeroSlopeSineSpace →L[ℝ] ZeroSlopeSineSpace) = synthesisOp ε hε0 hεhalf := by
    rw [Units.val_oneSub]
    exact sub_sub_self _ _
  obtain ⟨HP, hHP_eval⟩ := exists_zeroSlopeSineElem_of_smooth_odd P hper hsmooth hodd hderiv0
  let H : ZeroSlopeSineSpace :=
    ((u⁻¹ : (ZeroSlopeSineSpace →L[ℝ] ZeroSlopeSineSpace)ˣ) :
      ZeroSlopeSineSpace →L[ℝ] ZeroSlopeSineSpace) HP
  have hSH : synthesisOp ε hε0 hεhalf H = HP := by
    rw [← hu_eq]
    dsimp [H]
    have hmul : (u : ZeroSlopeSineSpace →L[ℝ] ZeroSlopeSineSpace) *
        ((u⁻¹ : (ZeroSlopeSineSpace →L[ℝ] ZeroSlopeSineSpace)ˣ) :
          ZeroSlopeSineSpace →L[ℝ] ZeroSlopeSineSpace) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact congrArg (fun T : ZeroSlopeSineSpace →L[ℝ] ZeroSlopeSineSpace ↦ T HP) hmul
  obtain ⟨hcost_sum, _, _⟩ := balanced_atomic_decomposition H.2
  have hlen_pos (n : ℕ) : 0 < (balancedTreePairs (n + 2)).length := by
    have hne : balancedTreePairs (n + 2) ≠ [] := by
      intro hemp
      have hmem := sineDiffAtom_eq_neg_sum_balancedTreePairs (n + 2)
      have hcoeff := congrArg (fun x : WeightedSineSpace ↦ x.coeff (n + 2)) hmem
      simp [hemp, sineDiffAtom_coeff] at hcoeff
    exact List.length_pos_iff.mpr hne
  have hinf : Infinite (BalancedIndex ⊕ BalancedIndex) :=
    Infinite.of_injective (fun n : ℕ ↦ Sum.inl ⟨n, ⟨0, hlen_pos n⟩⟩)
      fun a b h ↦ by
        injection h with h1
        exact congrArg Sigma.fst h1
  let d : Denumerable (BalancedIndex ⊕ BalancedIndex) := Denumerable.ofEncodableOfInfinite _
  let e : ℕ ≃ BalancedIndex ⊕ BalancedIndex := d.eqv.symm
  let rawCoeff : BalancedIndex ⊕ BalancedIndex → ℝ := fun p ↦
    match p with
    | Sum.inl γ =>
        2 * (balancedCoeff H.1 γ / (ε ^ 3 * cubicAtomCoeff (balancedLeft γ) (balancedRight γ)))
    | Sum.inr γ =>
        -(balancedCoeff H.1 γ / (ε ^ 3 * cubicAtomCoeff (balancedLeft γ) (balancedRight γ)))
  let rawPhase : BalancedIndex ⊕ BalancedIndex → ℝ → ℝ := fun p x ↦
    match p with
    | Sum.inl γ => ε * cubicAtomPhase (balancedLeft γ) (balancedRight γ) x
    | Sum.inr γ => (2 * ε) * cubicAtomPhase (balancedLeft γ) (balancedRight γ) x
  have hrawPhase_per (p : BalancedIndex ⊕ BalancedIndex) :
      Function.Periodic (rawPhase p) (2 * Real.pi) := by
    cases p with
    | inl γ => exact periodic_smul_cubicAtomPhase (balancedLeft γ) (balancedRight γ) ε
    | inr γ => exact periodic_smul_cubicAtomPhase (balancedLeft γ) (balancedRight γ) (2 * ε)
  have hrawPhase_smooth (p : BalancedIndex ⊕ BalancedIndex) :
      ContDiff ℝ ⊤ (rawPhase p) := by
    cases p with
    | inl γ => exact contDiff_smul_cubicAtomPhase (balancedLeft γ) (balancedRight γ) ε
    | inr γ => exact contDiff_smul_cubicAtomPhase (balancedLeft γ) (balancedRight γ) (2 * ε)
  have hrawCoeff_bound (γ : BalancedIndex) :
      |balancedCoeff H.1 γ / (ε ^ 3 * cubicAtomCoeff (balancedLeft γ) (balancedRight γ))| ≤
      (1 / (3 * ε ^ 3)) *
        (|balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) := by
    have hbal := isBalancedPair_balancedIndex γ
    have hlam := abs_cubicAtomCoeff_bounds hbal
    have hN_pos : (0 : ℝ) < ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) := by
      rcases hbal with ⟨hr1, _, _⟩
      positivity
    have hlam_pos : 0 < |cubicAtomCoeff (balancedLeft γ) (balancedRight γ)| := by
      have : 0 < 3 * (((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3)⁻¹ := by positivity
      linarith [hlam.1]
    have hlam_inv : |cubicAtomCoeff (balancedLeft γ) (balancedRight γ)|⁻¹ ≤
        ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3 / 3 := by
      rw [inv_le_comm₀ hlam_pos (by positivity)]
      have h3 : (((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3 / 3)⁻¹ =
          3 * (((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3)⁻¹ := by
        field_simp [hN_pos.ne']
      rw [h3]
      exact hlam.1
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hε0, div_eq_mul_inv, mul_inv]
    calc |balancedCoeff H.1 γ| *
            ((ε ^ 3)⁻¹ * |cubicAtomCoeff (balancedLeft γ) (balancedRight γ)|⁻¹)
        ≤ |balancedCoeff H.1 γ| *
            ((ε ^ 3)⁻¹ * (((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3 / 3)) := by
          gcongr
      _ = (1 / (3 * ε ^ 3)) *
            (|balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) := by
          ring
  have hrawCoeff_summable : Summable (fun p : BalancedIndex ⊕ BalancedIndex ↦ |rawCoeff p|) := by
    have hsum_inl : Summable (fun γ : BalancedIndex ↦ |rawCoeff (Sum.inl γ)|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun γ ↦ ?_)
        (hcost_sum.mul_left (2 * (1 / (3 * ε ^ 3))))
      dsimp [rawCoeff]
      rw [abs_mul, abs_of_pos zero_lt_two]
      calc 2 * |balancedCoeff H.1 γ /
              (ε ^ 3 * cubicAtomCoeff (balancedLeft γ) (balancedRight γ))|
          ≤ 2 * ((1 / (3 * ε ^ 3)) *
              (|balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left (hrawCoeff_bound γ) zero_le_two
        _ = 2 * (1 / (3 * ε ^ 3)) *
              (|balancedCoeff H.1 γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) := by ring
    have hsum_inr : Summable (fun γ : BalancedIndex ↦ |rawCoeff (Sum.inr γ)|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun γ ↦ ?_)
        (hcost_sum.mul_left (1 / (3 * ε ^ 3)))
      dsimp [rawCoeff]
      rw [abs_neg]
      exact hrawCoeff_bound γ
    exact Summable.sum (f := fun p : BalancedIndex ⊕ BalancedIndex ↦ |rawCoeff p|) hsum_inl hsum_inr
  have hΛ_abs : Summable (fun ℓ : ℕ ↦ |rawCoeff (e ℓ)|) := e.summable_iff.mpr hrawCoeff_summable
  have hc1 (ℓ : ℕ) (x y : ℝ) :
      |rawPhase (e ℓ) x| + |deriv (rawPhase (e ℓ)) y| < δ := by
    have hphase_c1 (γ : BalancedIndex) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ_le : τ ≤ 2 * ε) :
        |τ * cubicAtomPhase (balancedLeft γ) (balancedRight γ) x| +
          |deriv (fun z : ℝ ↦ τ * cubicAtomPhase (balancedLeft γ) (balancedRight γ) z) y| < δ := by
      have hbal := isBalancedPair_balancedIndex γ
      have hN1 : (1 : ℝ) ≤ ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) := by
        rcases hbal with ⟨hr1, _, _⟩
        exact_mod_cast (by omega : 1 ≤ balancedLeft γ + balancedRight γ)
      have hb0 : |cubicAtomPhase (balancedLeft γ) (balancedRight γ) x| ≤ 9 := by
        have h0 := norm_iteratedDeriv_cubicAtomPhase_le hbal 0 x
        rw [iteratedDeriv_zero, Real.norm_eq_abs] at h0
        have hNinv : (((balancedLeft γ + balancedRight γ : ℕ) : ℝ)) ^ ((-1 : ℤ)) ≤ 1 := by
          rw [zpow_neg_one]
          exact inv_le_one_of_one_le₀ hN1
        calc |cubicAtomPhase (balancedLeft γ) (balancedRight γ) x|
            ≤ 9 * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ ((0 : ℕ) - (1 : ℤ)) := h0
          _ = 9 * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ (-1 : ℤ) := by norm_num
          _ ≤ 9 * 1 := by gcongr
          _ = 9 := mul_one 9
      have hb1 : |deriv (cubicAtomPhase (balancedLeft γ) (balancedRight γ)) y| ≤ 9 := by
        have h1 := norm_iteratedDeriv_cubicAtomPhase_le hbal 1 y
        rw [iteratedDeriv_one, Real.norm_eq_abs] at h1
        simpa using h1
      have hderiv_mul :
          deriv (fun z : ℝ ↦ τ * cubicAtomPhase (balancedLeft γ) (balancedRight γ) z) y =
          τ * deriv (cubicAtomPhase (balancedLeft γ) (balancedRight γ)) y := by
        have hd := (((contDiff_cubicAtomPhase (balancedLeft γ) (balancedRight γ)).differentiable
          (by simp)) y).hasDerivAt.const_mul τ
        exact hd.deriv
      rw [hderiv_mul, abs_mul, abs_mul, abs_of_nonneg hτ0]
      calc τ * |cubicAtomPhase (balancedLeft γ) (balancedRight γ) x| +
              τ * |deriv (cubicAtomPhase (balancedLeft γ) (balancedRight γ)) y|
          ≤ (2 * ε) * 9 + (2 * ε) * 9 := by gcongr
        _ = 36 * ε := by ring
        _ ≤ 36 * (δ / 40) := by gcongr
        _ < δ := by linarith
    dsimp [rawPhase]
    rcases e ℓ with γ | γ
    · exact hphase_c1 γ hε0.le (by linarith)
    · exact hphase_c1 γ (by linarith) le_rfl
  have hterm_le (p : BalancedIndex ⊕ BalancedIndex) (t : ℝ) :
      |rawCoeff p * imagAutocorrelation
        (circleExpPeriodic (rawPhase p) (hrawPhase_per p)
          (hrawPhase_smooth p).continuous) (t : Torus)| ≤ |rawCoeff p| := by
    rw [abs_mul]
    calc |rawCoeff p| * |imagAutocorrelation
            (circleExpPeriodic (rawPhase p) (hrawPhase_per p)
              (hrawPhase_smooth p).continuous) (t : Torus)|
        ≤ |rawCoeff p| * 1 :=
          mul_le_mul_of_nonneg_left
            (abs_imagAutocorrelation_le_one
              (circleExpCMap (rawPhase p) (hrawPhase_per p)
                (hrawPhase_smooth p).continuous).continuous.aestronglyMeasurable
              (norm_circleExpPeriodic (rawPhase p) (hrawPhase_per p)
                (hrawPhase_smooth p).continuous)
              (t : Torus)) (abs_nonneg _)
      _ = |rawCoeff p| := mul_one _
  have hhas (t : ℝ) :
      HasSum (fun ℓ : ℕ ↦ rawCoeff (e ℓ) * imagAutocorrelation
        (circleExpPeriodic (rawPhase (e ℓ)) (hrawPhase_per (e ℓ))
          (hrawPhase_smooth (e ℓ)).continuous) (t : Torus)) (P t) := by
    rw [← hHP_eval t, ← hSH]
    let gSum : BalancedIndex ⊕ BalancedIndex → ℝ := fun p ↦
      rawCoeff p * imagAutocorrelation
        (circleExpPeriodic (rawPhase p) (hrawPhase_per p) (hrawPhase_smooth p).continuous)
        (t : Torus)
    have hgSum_summable : Summable gSum :=
      Summable.of_norm_bounded hrawCoeff_summable fun p ↦ hterm_le p t
    change HasSum (gSum ∘ e)
      (((synthesisOp ε hε0 hεhalf H : ZeroSlopeSineSpace) : WeightedSineSpace).evalReal t)
    rw [e.hasSum_iff]
    have hY_hasSum := (summable_synthesisSeries H hε0 hεhalf).hasSum
    have heval_hasSum := (evalRealCLM t).hasSum hY_hasSum
    change HasSum (fun γ : BalancedIndex ↦
      (balancedCoeff H.1 γ • approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε).evalReal t)
      (((synthesisOp ε hε0 hεhalf H : ZeroSlopeSineSpace) : WeightedSineSpace).evalReal t)
      at heval_hasSum
    have hpair (γ : BalancedIndex) :
        gSum (Sum.inl γ) + gSum (Sum.inr γ) =
        (balancedCoeff H.1 γ •
          approxTriangleAtom (balancedLeft γ) (balancedRight γ) ε).evalReal t := by
      dsimp [gSum, rawCoeff, rawPhase, approxTriangleAtom]
      rw [WeightedSineSpace.evalReal_smul, WeightedSineSpace.evalReal_smul,
        WeightedSineSpace.evalReal_sub, WeightedSineSpace.evalReal_smul,
        evalReal_cubicAutocorrFamily, evalReal_cubicAutocorrFamily]
      ring
    have htsum_eq :
        (∑' p : BalancedIndex ⊕ BalancedIndex, gSum p) =
        (((synthesisOp ε hε0 hεhalf H : ZeroSlopeSineSpace) : WeightedSineSpace).evalReal t) := by
      have hg_inl := hgSum_summable.comp_injective Sum.inl_injective
      have hg_inr := hgSum_summable.comp_injective Sum.inr_injective
      dsimp only [Function.comp_def] at hg_inl hg_inr
      rw [Summable.tsum_sum hg_inl hg_inr, ← hg_inl.tsum_add hg_inr]
      simp_rw [hpair]
      exact heval_hasSum.tsum_eq
    rw [← htsum_eq]
    exact hgSum_summable.hasSum
  have hunif :
      TendstoUniformly (fun N : ℕ ↦ fun t : ℝ ↦ ∑ ℓ ∈ Finset.range N,
        rawCoeff (e ℓ) * imagAutocorrelation
          (circleExpPeriodic (rawPhase (e ℓ)) (hrawPhase_per (e ℓ))
            (hrawPhase_smooth (e ℓ)).continuous) (t : Torus)) P atTop := by
    have hts := tendstoUniformly_tsum_nat hΛ_abs
      (fun ℓ t ↦ (Real.norm_eq_abs _).le.trans (hterm_le (e ℓ) t))
    convert hts using 1; ext t; exact (hhas t).tsum_eq.symm
  exact ⟨fun ℓ ↦ rawCoeff (e ℓ), fun ℓ ↦ rawPhase (e ℓ),
    fun ℓ ↦ hrawPhase_per (e ℓ), fun ℓ ↦ hrawPhase_smooth (e ℓ),
    hΛ_abs, hc1, hhas, hunif⟩

end Papers.arxiv_2607_25862
