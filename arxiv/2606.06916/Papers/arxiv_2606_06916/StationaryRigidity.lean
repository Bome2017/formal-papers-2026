module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2606_06916.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Rigidity for Stationary Periodic gKdV Solutions

Proves that every real-valued $L^k(\mathbb{T})$ ($k \ge 2$) distributional weak solution of the
stationary periodic $k$-gKdV equation $a u^{(3)} + b (u^k)' = 0$ with $a \neq 0$ agrees almost
everywhere with a smooth $1$-periodic function. All results are
proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_06916.stationary_gkdv_integrated_weak`:
  integrated weak formulation $a u'' + b u^k = C$ in $\mathcal{D}'(\mathbb{T})$ with
  $C = b \int_{\mathbb{T}} u^k\,dx$.
* `Papers.arxiv_2606_06916.exists_contDiff_of_weak_second_deriv`:
  one-dimensional periodic elliptic regularity: $u'' = g \in L^1(\mathbb{T})$ with mean-zero $g$
  implies $u =^{\mathrm{a.e.}} f \in C^1(\mathbb{T})$, and $g =^{\mathrm{a.e.}} g_0 \in C^m$
  implies $f \in C^{m+2}$ with $f'' = g_0$.
* `Papers.arxiv_2606_06916.stationary_gkdv_rigidity`:
  rigidity theorem: every $L^k(\mathbb{T})$ weak stationary $k$-gKdV
  solution ($k \ge 2$, $a \neq 0$) agrees almost everywhere with a `SmoothPeriodicFun`.

## Source correspondence

* `gkdv.tex` (`arXiv:2606.06916`):
  * `\label{thm:stat-gkdv-rig}` (L3432–3489) and `\label{eq:integrated-stat-gkdv}` (L3461–3464).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2606_06916

/-! ### 1. Circle Measure, Periodic Lifts, and Smooth Primitives -/

private theorem circleMeasure_eq_volume : circleMeasure = (volume : Measure UnitCircle) := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  simpa using h.symm

private theorem integral_circleMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : UnitCircle → E) :
    ∫ x : UnitCircle, f x ∂circleMeasure = ∫ t in (0 : ℝ)..1, f (t : UnitCircle) := by
  rw [circleMeasure_eq_volume, ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0 f, zero_add]

private theorem measurePreserving_mk_circle (t : ℝ) :
    MeasurePreserving (QuotientAddGroup.mk : ℝ → UnitCircle)
      (volume.restrict (Ioc t (t + 1))) circleMeasure := by
  rw [circleMeasure_eq_volume]
  exact AddCircle.measurePreserving_mk (T := (1 : ℝ)) t

private theorem integrableOn_lift_Ioc {g : UnitCircle → ℝ} (hg : Integrable g circleMeasure)
    (t : ℝ) : IntegrableOn (fun x : ℝ ↦ g (x : UnitCircle)) (Ioc t (t + 1)) volume :=
  (measurePreserving_mk_circle t).integrable_comp_of_integrable hg

private theorem intervalIntegrable_lift {g : UnitCircle → ℝ} (hg : Integrable g circleMeasure)
    (a b : ℝ) : IntervalIntegrable (fun x : ℝ ↦ g (x : UnitCircle)) volume a b := by
  rw [intervalIntegrable_iff]
  let S : Finset ℤ := Finset.Icc (⌈min a b⌉ - 1) (⌈max a b⌉ - 1)
  have hsub : uIoc a b ⊆ ⋃ m ∈ S, Ioc (m : ℝ) ((m : ℝ) + 1) := by
    intro x hx
    rw [mem_iUnion₂]
    refine ⟨⌈x⌉ - 1, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have h1 : min a b ≤ x := hx.1.le
      have h2 : x ≤ max a b := hx.2
      exact ⟨sub_le_sub_right (Int.ceil_mono h1) 1, sub_le_sub_right (Int.ceil_mono h2) 1⟩
    · refine ⟨?_, ?_⟩
      · push_cast
        linarith [Int.ceil_lt_add_one x]
      · push_cast
        linarith [Int.le_ceil x]
  have hunion : IntegrableOn (fun x : ℝ ↦ g (x : UnitCircle))
      (⋃ m ∈ S, Ioc (m : ℝ) ((m : ℝ) + 1)) volume :=
    integrableOn_finset_iUnion.2 fun m _ ↦ integrableOn_lift_Ioc hg (m : ℝ)
  exact hunion.mono_set hsub

private theorem ae_eq_lift_of_ae_eq_circleMeasure {g₁ g₂ : UnitCircle → ℝ}
    (h : g₁ =ᵐ[circleMeasure] g₂) :
    (fun x : ℝ ↦ g₁ (x : UnitCircle)) =ᵐ[volume] (fun x : ℝ ↦ g₂ (x : UnitCircle)) := by
  rw [EventuallyEq, ae_iff]
  have hsub : {x : ℝ | ¬g₁ (x : UnitCircle) = g₂ (x : UnitCircle)} ⊆
      ⋃ n : ℤ, {x : ℝ | ¬g₁ (x : UnitCircle) = g₂ (x : UnitCircle)} ∩
        Ioc (n : ℝ) ((n : ℝ) + 1) := by
    intro x hx
    rw [mem_iUnion]
    refine ⟨⌈x⌉ - 1, hx, ?_, ?_⟩
    · push_cast
      linarith [Int.ceil_lt_add_one x]
    · push_cast
      linarith [Int.le_ceil x]
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  have hn : (fun x : ℝ ↦ g₁ (x : UnitCircle)) =ᵐ[volume.restrict (Ioc (n : ℝ) ((n : ℝ) + 1))]
      (fun x : ℝ ↦ g₂ (x : UnitCircle)) :=
    (measurePreserving_mk_circle (n : ℝ)).quasiMeasurePreserving.ae_eq_comp h
  rw [EventuallyEq, ae_iff, Measure.restrict_apply'] at hn
  · exact hn
  · exact measurableSet_Ioc

private theorem contDiff_succ_of_hasDerivAt {F g : ℝ → ℝ} {m : ℕ}
    (hF : ∀ x, HasDerivAt F (g x) x) (hg : ContDiff ℝ m g) :
    ContDiff ℝ (m + 1 : ℕ) F := by
  have hdiff : Differentiable ℝ F := fun x ↦ (hF x).differentiableAt
  have hderiv : deriv F = g := funext fun x ↦ (hF x).deriv
  have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
  rw [hcast, contDiff_succ_iff_deriv]
  refine ⟨hdiff, ?_, ?_⟩
  · intro hm
    exact absurd hm (WithTop.coe_ne_top)
  · rwa [hderiv]

private theorem periodic_primitive {h : ℝ → ℝ} (hper : Function.Periodic h 1)
    (hint : ∀ a b, IntervalIntegrable h volume a b) (hzero : ∫ t in (0 : ℝ)..1, h t = 0) :
    Function.Periodic (fun x ↦ ∫ t in (0 : ℝ)..x, h t) 1 := by
  intro x
  dsimp only
  rw [hper.intervalIntegral_add_eq_add 0 x hint, zero_add, hzero, add_zero]

private theorem integrable_lp_and_pow {k : ℕ} (hk : 2 ≤ k)
    (u : Lp ℝ (k : ℝ≥0∞) circleMeasure) :
    Integrable (u : UnitCircle → ℝ) circleMeasure ∧
      Integrable (fun x : UnitCircle ↦ ((u : UnitCircle → ℝ) x) ^ k) circleMeasure := by
  have hu_mem : MemLp (u : UnitCircle → ℝ) (k : ℝ≥0∞) circleMeasure := Lp.memLp u
  have hk1 : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ k)
  have hu1 : Integrable (u : UnitCircle → ℝ) circleMeasure := hu_mem.integrable hk1
  have hnorm : Integrable (fun x : UnitCircle ↦ ‖(u : UnitCircle → ℝ) x‖ ^ k) circleMeasure :=
    hu_mem.integrable_norm_pow (by omega)
  have hpow : Integrable (fun x : UnitCircle ↦ ((u : UnitCircle → ℝ) x) ^ k) circleMeasure := by
    refine hnorm.mono' (hu_mem.aestronglyMeasurable.pow k) (Eventually.of_forall fun x ↦ ?_)
    simp [norm_pow]
  exact ⟨hu1, hpow⟩

private theorem integrable_mul_continuous {f g : UnitCircle → ℝ}
    (hf : Integrable f circleMeasure) (hg : Continuous g) :
    Integrable (fun x : UnitCircle ↦ f x * g x) circleMeasure := by
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hg.norm.continuousOn
  have h : Integrable (fun x : UnitCircle ↦ g x * f x) circleMeasure :=
    hf.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall fun x ↦ hB ⟨x, mem_univ x, rfl⟩)
  simpa only [mul_comm] using h

/-! ### 2. Integrated Weak Formulation (`eq:integrated-stat-gkdv`) -/

private def smoothPeriodicAntideriv (ψ : SmoothPeriodicFun) : SmoothPeriodicFun :=
  let cψ : ℝ := ∫ x : UnitCircle, ψ.eval x ∂circleMeasure
  let h : ℝ → ℝ := fun t ↦ ψ.liftFun t - cψ
  have hh_smooth : ContDiff ℝ ∞ h := ψ.smooth.sub contDiff_const
  have hh_cont : Continuous h := hh_smooth.continuous
  have hh_per : Function.Periodic h 1 := fun t ↦ by simp [h, ψ.periodic t]
  have hh_int : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b ↦
    hh_cont.intervalIntegrable a b
  have hh_zero : ∫ t in (0 : ℝ)..1, h t = 0 := by
    have hψ_int : ∫ t in (0 : ℝ)..1, ψ.liftFun t = cψ := by
      have heq : (fun t : ℝ ↦ ψ.liftFun t) = fun t : ℝ ↦ ψ.eval (t : UnitCircle) :=
        funext fun t ↦ (ψ.eval_coe t).symm
      rw [heq, ← integral_circleMeasure_eq_intervalIntegral]
    rw [intervalIntegral.integral_sub (ψ.smooth.continuous.intervalIntegrable 0 1)
      intervalIntegrable_const, hψ_int, intervalIntegral.integral_const]
    simp
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, h t) (h x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hh_int 0 x)
      (hh_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hh_cont.continuousAt
  { liftFun := fun x ↦ ∫ t in (0 : ℝ)..x, h t
    smooth := by
      rw [contDiff_infty]
      intro n
      cases n with
      | zero =>
        simp only [Nat.cast_zero, contDiff_zero]
        exact intervalIntegral.continuous_primitive hh_int 0
      | succ m =>
        exact contDiff_succ_of_hasDerivAt hderiv (hh_smooth.of_le (by simp))
    periodic := periodic_primitive hh_per hh_int hh_zero }

private theorem smoothPeriodicAntideriv_deriv1 (ψ : SmoothPeriodicFun) (x : UnitCircle) :
    ((smoothPeriodicAntideriv ψ).derivN 1).eval x =
      ψ.eval x - ∫ y : UnitCircle, ψ.eval y ∂circleMeasure := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothPeriodicFun.derivN_eval_coe, iteratedDeriv_one, ψ.eval_coe]
    let cψ : ℝ := ∫ y : UnitCircle, ψ.eval y ∂circleMeasure
    let h : ℝ → ℝ := fun t ↦ ψ.liftFun t - cψ
    have hh_cont : Continuous h := (ψ.smooth.sub contDiff_const).continuous
    have hd : HasDerivAt (smoothPeriodicAntideriv ψ).liftFun (h r) r :=
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 r)
        (hh_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hh_cont.continuousAt
    exact hd.deriv

private theorem smoothPeriodicAntideriv_deriv3 (ψ : SmoothPeriodicFun) (x : UnitCircle) :
    ((smoothPeriodicAntideriv ψ).derivN 3).eval x = (ψ.derivN 2).eval x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothPeriodicFun.derivN_eval_coe, SmoothPeriodicFun.derivN_eval_coe]
    have hderiv1 : deriv (smoothPeriodicAntideriv ψ).liftFun =
        fun t ↦ ψ.liftFun t - ∫ y : UnitCircle, ψ.eval y ∂circleMeasure := by
      ext t
      have h1 := smoothPeriodicAntideriv_deriv1 ψ (t : UnitCircle)
      rw [SmoothPeriodicFun.derivN_eval_coe, iteratedDeriv_one, ψ.eval_coe] at h1
      exact h1
    have hderiv2 : deriv (deriv (smoothPeriodicAntideriv ψ).liftFun) = deriv ψ.liftFun := by
      rw [hderiv1]
      ext t
      exact deriv_sub_const _
    change iteratedDeriv 3 (smoothPeriodicAntideriv ψ).liftFun r = iteratedDeriv 2 ψ.liftFun r
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv2, ← iteratedDeriv_succ']

/-- Integrated weak formulation: every $L^k(\mathbb{T})$
($k \ge 2$) weak solution of $a u^{(3)} + b (u^k)' = 0$ satisfies $a u'' + b u^k = C$ in
$\mathcal{D}'(\mathbb{T})$ with $C = b \int_{\mathbb{T}} u^k\,dx$. -/
theorem stationary_gkdv_integrated_weak {k : ℕ} (hk : 2 ≤ k)
    {a b : ℝ} {u : Lp ℝ (k : ℝ≥0∞) circleMeasure}
    (hsol : IsWeakStationaryGKdVSol k a b u) (ψ : SmoothPeriodicFun) :
    a * ∫ x : UnitCircle, (u : UnitCircle → ℝ) x * (ψ.derivN 2).eval x ∂circleMeasure +
      b * ∫ x : UnitCircle, ((u : UnitCircle → ℝ) x) ^ k * ψ.eval x ∂circleMeasure =
      (b * ∫ x : UnitCircle, ((u : UnitCircle → ℝ) x) ^ k ∂circleMeasure) *
        ∫ x : UnitCircle, ψ.eval x ∂circleMeasure := by
  have huk_int : Integrable (fun x : UnitCircle ↦ ((u : UnitCircle → ℝ) x) ^ k) circleMeasure :=
    (integrable_lp_and_pow hk u).2
  let Φ : SmoothPeriodicFun := smoothPeriodicAntideriv ψ
  have hΦ := (isWeakStationaryGKdVSol_def k a b u).mp hsol Φ
  have h3 : (∫ x : UnitCircle, (u : UnitCircle → ℝ) x * (Φ.derivN 3).eval x ∂circleMeasure) =
      ∫ x : UnitCircle, (u : UnitCircle → ℝ) x * (ψ.derivN 2).eval x ∂circleMeasure := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Φ]
    rw [smoothPeriodicAntideriv_deriv3 ψ x]
  have h1 : (∫ x : UnitCircle, ((u : UnitCircle → ℝ) x) ^ k * (Φ.derivN 1).eval x ∂circleMeasure) =
      (∫ x : UnitCircle, ((u : UnitCircle → ℝ) x) ^ k * ψ.eval x ∂circleMeasure) -
        (∫ x : UnitCircle, ((u : UnitCircle → ℝ) x) ^ k ∂circleMeasure) *
          ∫ y : UnitCircle, ψ.eval y ∂circleMeasure := by
    let cψ : ℝ := ∫ y : UnitCircle, ψ.eval y ∂circleMeasure
    have hfun : (fun x : UnitCircle ↦ ((u : UnitCircle → ℝ) x) ^ k * (Φ.derivN 1).eval x) =
        fun x : UnitCircle ↦
          ((u : UnitCircle → ℝ) x) ^ k * ψ.eval x - ((u : UnitCircle → ℝ) x) ^ k * cψ := by
      ext x
      dsimp only [Φ]
      rw [smoothPeriodicAntideriv_deriv1 ψ x, mul_sub]
    rw [hfun, integral_sub (integrable_mul_continuous huk_int ψ.continuous_eval)
      (huk_int.mul_const cψ), integral_mul_const]
  rw [h3, h1] at hΦ
  linarith

/-! ### 3. Trigonometric Test Functions and Fourier Identity for Weak Second Derivatives -/

private def cosTestFun (ξ : ℤ) : SmoothPeriodicFun where
  liftFun := fun x ↦ Real.cos (2 * Real.pi * (ξ : ℝ) * x)
  smooth := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  periodic := fun x ↦ by
    dsimp only
    have h : 2 * Real.pi * (ξ : ℝ) * (x + 1) =
        2 * Real.pi * (ξ : ℝ) * x + (ξ : ℝ) * (2 * Real.pi) := by ring
    rw [h]
    exact Real.cos_add_int_mul_two_pi _ ξ

private def sinTestFun (ξ : ℤ) : SmoothPeriodicFun where
  liftFun := fun x ↦ Real.sin (2 * Real.pi * (ξ : ℝ) * x)
  smooth := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  periodic := fun x ↦ by
    dsimp only
    have h : 2 * Real.pi * (ξ : ℝ) * (x + 1) =
        2 * Real.pi * (ξ : ℝ) * x + (ξ : ℝ) * (2 * Real.pi) := by ring
    rw [h]
    exact Real.sin_add_int_mul_two_pi _ ξ

private theorem cosTestFun_deriv2 (ξ : ℤ) (x : UnitCircle) :
    ((cosTestFun ξ).derivN 2).eval x =
      -((2 * Real.pi * (ξ : ℝ)) ^ 2) * (cosTestFun ξ).eval x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothPeriodicFun.derivN_eval_coe, SmoothPeriodicFun.eval_coe, iteratedDeriv_succ,
      iteratedDeriv_one]
    let freq : ℝ := 2 * Real.pi * (ξ : ℝ)
    have h1 : deriv (cosTestFun ξ).liftFun = fun t ↦ -freq * Real.sin (freq * t) := by
      ext t
      have hd : HasDerivAt (fun y ↦ Real.cos (freq * y)) (-Real.sin (freq * t) * freq) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul freq).cos
      rw [show (cosTestFun ξ).liftFun = fun y ↦ Real.cos (freq * y) from rfl, hd.deriv]
      ring
    rw [h1]
    have hd2 : HasDerivAt (fun t ↦ -freq * Real.sin (freq * t))
        (-freq * (Real.cos (freq * r) * freq)) r := by
      have hs : HasDerivAt (fun t ↦ Real.sin (freq * t)) (Real.cos (freq * r) * freq) r := by
        simpa [mul_one] using ((hasDerivAt_id r).const_mul freq).sin
      exact hs.const_mul (-freq)
    rw [hd2.deriv]
    change -freq * (Real.cos (freq * r) * freq) = -(freq ^ 2) * Real.cos (freq * r)
    ring

private theorem sinTestFun_deriv2 (ξ : ℤ) (x : UnitCircle) :
    ((sinTestFun ξ).derivN 2).eval x =
      -((2 * Real.pi * (ξ : ℝ)) ^ 2) * (sinTestFun ξ).eval x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothPeriodicFun.derivN_eval_coe, SmoothPeriodicFun.eval_coe, iteratedDeriv_succ,
      iteratedDeriv_one]
    let freq : ℝ := 2 * Real.pi * (ξ : ℝ)
    have h1 : deriv (sinTestFun ξ).liftFun = fun t ↦ freq * Real.cos (freq * t) := by
      ext t
      have hd : HasDerivAt (fun y ↦ Real.sin (freq * y)) (Real.cos (freq * t) * freq) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul freq).sin
      rw [show (sinTestFun ξ).liftFun = fun y ↦ Real.sin (freq * y) from rfl, hd.deriv]
      ring
    rw [h1]
    have hd2 : HasDerivAt (fun t ↦ freq * Real.cos (freq * t))
        (freq * (-Real.sin (freq * r) * freq)) r := by
      have hc : HasDerivAt (fun t ↦ Real.cos (freq * t)) (-Real.sin (freq * r) * freq) r := by
        simpa [mul_one] using ((hasDerivAt_id r).const_mul freq).cos
      exact hc.const_mul freq
    rw [hd2.deriv]
    change freq * (-Real.sin (freq * r) * freq) = -(freq ^ 2) * Real.sin (freq * r)
    ring

private theorem fourier_neg_eq_cos_sub_sin (ξ : ℤ) (x : UnitCircle) :
    fourier (-ξ) x = ((cosTestFun ξ).eval x : ℂ) - ((sinTestFun ξ).eval x : ℂ) * I := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [fourier_coe_apply, SmoothPeriodicFun.eval_coe, SmoothPeriodicFun.eval_coe]
    change Complex.exp (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (r : ℂ) / (1 : ℝ)) =
      (Real.cos (2 * Real.pi * (ξ : ℝ) * r) : ℂ) -
        (Real.sin (2 * Real.pi * (ξ : ℝ) * r) : ℂ) * I
    have harg : (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (r : ℂ) / (1 : ℝ)) =
        ((-(2 * Real.pi * (ξ : ℝ) * r) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring

private theorem realFourierCoeff_eq_cos_sub_sin {f : UnitCircle → ℝ}
    (hf : Integrable f circleMeasure) (ξ : ℤ) :
    realFourierCoeff f ξ =
      ((∫ x : UnitCircle, f x * (cosTestFun ξ).eval x ∂circleMeasure : ℝ) : ℂ) -
        ((∫ x : UnitCircle, f x * (sinTestFun ξ).eval x ∂circleMeasure : ℝ) : ℂ) * I := by
  rw [realFourierCoeff_apply, fourierCoeff]
  have hfun : (fun x : UnitCircle ↦ fourier (-ξ) x • (f x : ℂ)) =
      fun x : UnitCircle ↦
        ((f x * (cosTestFun ξ).eval x : ℝ) : ℂ) -
          ((f x * (sinTestFun ξ).eval x : ℝ) : ℂ) * I := by
    ext x
    rw [smul_eq_mul, fourier_neg_eq_cos_sub_sin]
    push_cast
    ring
  have h1 : Integrable (fun x : UnitCircle ↦ ((f x * (cosTestFun ξ).eval x : ℝ) : ℂ))
      circleMeasure :=
    (integrable_mul_continuous hf (cosTestFun ξ).continuous_eval).ofReal
  have h2 : Integrable (fun x : UnitCircle ↦ ((f x * (sinTestFun ξ).eval x : ℝ) : ℂ) * I)
      circleMeasure :=
    ((integrable_mul_continuous hf (sinTestFun ξ).continuous_eval).ofReal).mul_const I
  have hcos_c : (∫ x : UnitCircle, ((f x * (cosTestFun ξ).eval x : ℝ) : ℂ) ∂circleMeasure) =
      ((∫ x : UnitCircle, f x * (cosTestFun ξ).eval x ∂circleMeasure : ℝ) : ℂ) :=
    _root_.integral_ofReal
  have hsin_c : (∫ x : UnitCircle, ((f x * (sinTestFun ξ).eval x : ℝ) : ℂ) ∂circleMeasure) =
      ((∫ x : UnitCircle, f x * (sinTestFun ξ).eval x ∂circleMeasure : ℝ) : ℂ) :=
    _root_.integral_ofReal
  rw [hfun, integral_sub h1 h2, integral_mul_const, hcos_c, hsin_c]

private theorem realFourierCoeff_of_weak_second_deriv {u g : UnitCircle → ℝ}
    (hu : Integrable u circleMeasure) (hg : Integrable g circleMeasure)
    (hweak : ∀ ψ : SmoothPeriodicFun,
      ∫ x : UnitCircle, u x * (ψ.derivN 2).eval x ∂circleMeasure =
        ∫ x : UnitCircle, g x * ψ.eval x ∂circleMeasure)
    (ξ : ℤ) :
    ((-(2 * Real.pi * (ξ : ℝ)) ^ 2 : ℝ) : ℂ) * realFourierCoeff u ξ = realFourierCoeff g ξ := by
  rw [realFourierCoeff_eq_cos_sub_sin hu ξ, realFourierCoeff_eq_cos_sub_sin hg ξ]
  have hcos : -(2 * Real.pi * (ξ : ℝ)) ^ 2 *
      ∫ x : UnitCircle, u x * (cosTestFun ξ).eval x ∂circleMeasure =
      ∫ x : UnitCircle, g x * (cosTestFun ξ).eval x ∂circleMeasure := by
    have h := hweak (cosTestFun ξ)
    have hfun : (fun x : UnitCircle ↦ u x * ((cosTestFun ξ).derivN 2).eval x) =
        fun x : UnitCircle ↦ -(2 * Real.pi * (ξ : ℝ)) ^ 2 * (u x * (cosTestFun ξ).eval x) := by
      ext x
      rw [cosTestFun_deriv2]
      ring
    rw [hfun, integral_const_mul] at h
    exact h
  have hsin : -(2 * Real.pi * (ξ : ℝ)) ^ 2 *
      ∫ x : UnitCircle, u x * (sinTestFun ξ).eval x ∂circleMeasure =
      ∫ x : UnitCircle, g x * (sinTestFun ξ).eval x ∂circleMeasure := by
    have h := hweak (sinTestFun ξ)
    have hfun : (fun x : UnitCircle ↦ u x * ((sinTestFun ξ).derivN 2).eval x) =
        fun x : UnitCircle ↦ -(2 * Real.pi * (ξ : ℝ)) ^ 2 * (u x * (sinTestFun ξ).eval x) := by
      ext x
      rw [sinTestFun_deriv2]
      ring
    rw [hfun, integral_const_mul] at h
    exact h
  rw [mul_sub, ← Complex.ofReal_mul, hcos, ← mul_assoc, ← Complex.ofReal_mul, hsin]

/-! ### 4. Periodic Double Antiderivative and Elliptic Regularity -/

private theorem realFourierCoeff_primitive {g : UnitCircle → ℝ}
    (hg : Integrable g circleMeasure) (hg0 : ∫ x : UnitCircle, g x ∂circleMeasure = 0)
    (hper₁ : Function.Periodic (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g (t : UnitCircle)) 1)
    {ξ : ℤ} (hξ : ξ ≠ 0) :
    (2 * Real.pi * I * (ξ : ℂ)) *
      realFourierCoeff (Function.Periodic.lift hper₁) ξ = realFourierCoeff g ξ := by
  let gLift : ℝ → ℝ := fun x ↦ g (x : UnitCircle)
  let G₁ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, gLift t
  let e : ℝ → ℂ := fun x ↦ fourier (-ξ) (x : UnitCircle)
  let μ₀ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    change IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1))
    infer_instance
  have he_cont : Continuous e :=
    (fourier (-ξ)).continuous.comp QuotientAddGroup.continuous_mk
  have he_int : Integrable e μ₀ :=
    he_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hgLift_int : Integrable (fun t : ℝ ↦ (gLift t : ℂ)) μ₀ := by
    have h : IntegrableOn (fun x : ℝ ↦ (g (x : UnitCircle) : ℂ)) (Ioc (0 : ℝ) (0 + 1)) volume :=
      (integrableOn_lift_Ioc hg 0).ofReal
    change IntegrableOn (fun x : ℝ ↦ (g (x : UnitCircle) : ℂ)) (Ioc (0 : ℝ) 1) volume
    simpa only [zero_add] using h
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ e p.1 * (gLift p.2 : ℂ)) (μ₀.prod μ₀) :=
    he_int.mul_prod hgLift_int
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  let F : ℝ → ℝ → ℂ := fun x t ↦ S.indicator (fun p ↦ e p.1 * (gLift p.2 : ℂ)) (x, t)
  have hF_int : Integrable (Function.uncurry F) (μ₀.prod μ₀) := hprod_int.indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hlhs : (∫ x, ∫ t, F x t ∂μ₀ ∂μ₀) =
      realFourierCoeff (Function.Periodic.lift hper₁) ξ := by
    rw [realFourierCoeff_apply, fourierCoeff, integral_circleMeasure_eq_intervalIntegral,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hinner : (∫ t, F x t ∂μ₀) = e x * (G₁ x : ℂ) := by
      have hind : (fun t ↦ F x t) =
          (Iic x).indicator (fun t ↦ e x * (gLift t : ℂ)) := by
        ext t
        by_cases htx : t ≤ x
        · simp [F, S, htx]
        · simp [F, S, htx]
      rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hset : Iic x ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) x := by
        ext t
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        constructor
        · rintro ⟨htx, ht0, _⟩
          exact ⟨ht0, htx⟩
        · rintro ⟨ht0, htx⟩
          exact ⟨htx, ht0, htx.trans hx.2⟩
      rw [hset, integral_const_mul, ← intervalIntegral.integral_of_le hx.1.le,
        intervalIntegral.integral_ofReal]
    rw [hinner, smul_eq_mul, hper₁.lift_coe]
  let c : ℂ := -(2 * Real.pi * I * (ξ : ℂ))
  have hc_ne : c ≠ 0 := by
    simp only [c, neg_ne_zero]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hξc : (ξ : ℂ) ≠ 0 := Int.cast_ne_zero.2 hξ
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hξc
  have he_exp : ∀ x : ℝ, e x = Complex.exp (c * (x : ℂ)) := fun x ↦ by
    change fourier (-ξ) (x : UnitCircle) = Complex.exp (c * (x : ℂ))
    rw [fourier_coe_apply]
    congr 1
    simp only [c]
    push_cast
    ring
  have he_int_val : ∀ t : ℝ, ∫ x in t..1, e x = (1 - e t) / c := fun t ↦ by
    have hderiv : ∀ x ∈ uIcc t 1, HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) / c)
        (e x) x := fun x _ ↦ by
      rw [he_exp x]
      have hmul : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)))
          (Complex.exp (c * (x : ℂ)) * c) x := hmul.cexp
      simpa [mul_div_cancel_right₀ _ hc_ne] using hexp.div_const c
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (he_cont.intervalIntegrable t 1)
    rw [hftc, ← he_exp 1, ← he_exp t, sub_div]
    have he1 : e 1 = 1 := by
      change fourier (-ξ) ((1 : ℝ) : UnitCircle) = 1
      have h10 : ((1 : ℝ) : UnitCircle) = 0 := AddCircle.coe_period (1 : ℝ)
      rw [h10]
      simp [fourier_apply]
    rw [he1]
  have hrhs : (∫ t, ∫ x, F x t ∂μ₀ ∂μ₀) = c⁻¹ * (-realFourierCoeff g ξ) := by
    have hcongr : (∫ t, ∫ x, F x t ∂μ₀ ∂μ₀) =
        ∫ t in Ioc (0 : ℝ) 1, ((1 - e t) / c) * (gLift t : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hind : (fun x ↦ F x t) =
          (Ici t).indicator (fun x ↦ e x * (gLift t : ℂ)) := by
        ext x
        by_cases htx : t ≤ x
        · simp [F, S, htx]
        · simp [F, S, htx]
      rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      have hset : Ici t ∩ Ioc (0 : ℝ) 1 = Icc t 1 := by
        ext x
        simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        constructor
        · rintro ⟨htx, _, hx1⟩
          exact ⟨htx, hx1⟩
        · rintro ⟨htx, hx1⟩
          exact ⟨htx, ht.1.trans_le htx, hx1⟩
      rw [hset, integral_mul_const, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht.2, he_int_val t]
    rw [hcongr]
    have hsplit : (fun t : ℝ ↦ ((1 - e t) / c) * (gLift t : ℂ)) =
        fun t : ℝ ↦ c⁻¹ * (gLift t : ℂ) - c⁻¹ * (e t * (gLift t : ℂ)) := by
      ext t
      ring
    have he_g_int : Integrable (fun t : ℝ ↦ e t * (gLift t : ℂ)) μ₀ := by
      refine hgLift_int.bdd_mul (c := 1) he_cont.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ ?_)
      rw [he_exp t]
      have harg : c * (t : ℂ) = ((-(2 * Real.pi * (ξ : ℝ) * t) : ℝ) : ℂ) * I := by
        simp only [c]
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hsplit]
    change ∫ t, (c⁻¹ * (gLift t : ℂ) - c⁻¹ * (e t * (gLift t : ℂ))) ∂μ₀ = _
    rw [integral_sub (hgLift_int.const_mul c⁻¹) (he_g_int.const_mul c⁻¹),
      integral_const_mul, integral_const_mul]
    have hg_zero_c : (∫ t, (gLift t : ℂ) ∂μ₀) = 0 := by
      change ∫ t in Ioc (0 : ℝ) 1, (gLift t : ℂ) = 0
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal,
        ← integral_circleMeasure_eq_intervalIntegral, hg0, Complex.ofReal_zero]
    have hg_fc : (∫ t, e t * (gLift t : ℂ) ∂μ₀) = realFourierCoeff g ξ := by
      rw [realFourierCoeff_apply, fourierCoeff, integral_circleMeasure_eq_intervalIntegral,
        intervalIntegral.integral_of_le zero_le_one]
      rfl
    rw [hg_zero_c, hg_fc]
    ring
  have hcomb : realFourierCoeff (Function.Periodic.lift hper₁) ξ =
      c⁻¹ * (-realFourierCoeff g ξ) := by
    rw [← hlhs, hswap, hrhs]
  rw [hcomb]
  have hneg : (2 * Real.pi * I * (ξ : ℂ)) = -c := by simp [c]
  rw [hneg]
  calc (-c) * (c⁻¹ * (-realFourierCoeff g ξ))
      = (c * c⁻¹) * realFourierCoeff g ξ := by ring
    _ = realFourierCoeff g ξ := by rw [mul_inv_cancel₀ hc_ne, one_mul]

/-- One-dimensional periodic elliptic regularity: if $u, g \in L^1(\mathbb{T})$ satisfy
$\int_{\mathbb{T}} g\,dx = 0$ and $u'' = g$ in $\mathcal{D}'(\mathbb{T})$, then $u$ agrees almost
everywhere with a $1$-periodic $C^1$ function $f : \mathbb{R} \to \mathbb{R}$. Moreover, whenever
$g$ agrees almost everywhere with the lift of a $1$-periodic $C^m$ function $g_0$, we have
$f \in C^{m+2}(\mathbb{R})$ and $f'' = g_0$. -/
theorem exists_contDiff_of_weak_second_deriv {u g : UnitCircle → ℝ}
    (hu : Integrable u circleMeasure) (hg : Integrable g circleMeasure)
    (hg0 : ∫ x : UnitCircle, g x ∂circleMeasure = 0)
    (hweak : ∀ ψ : SmoothPeriodicFun,
      ∫ x : UnitCircle, u x * (ψ.derivN 2).eval x ∂circleMeasure =
        ∫ x : UnitCircle, g x * ψ.eval x ∂circleMeasure) :
    ∃ (f : ℝ → ℝ) (hf_per : Function.Periodic f 1),
      ContDiff ℝ 1 f ∧
      u =ᵐ[circleMeasure] Function.Periodic.lift hf_per ∧
      ∀ (m : ℕ) (g₀ : ℝ → ℝ) (hg₀_per : Function.Periodic g₀ 1),
        ContDiff ℝ m g₀ →
        g =ᵐ[circleMeasure] Function.Periodic.lift hg₀_per →
        ContDiff ℝ (m + 2 : ℕ) f ∧ iteratedDeriv 2 f = g₀ := by
  let gLift : ℝ → ℝ := fun x ↦ g (x : UnitCircle)
  have hgLift_per : Function.Periodic gLift 1 := fun x ↦ by
    change g ((x + 1 : ℝ) : UnitCircle) = g (x : UnitCircle)
    rw [AddCircle.coe_add_period]
  have hgLift_int : ∀ a b : ℝ, IntervalIntegrable gLift volume a b := intervalIntegrable_lift hg
  have hgLift_zero : ∫ t in (0 : ℝ)..1, gLift t = 0 := by
    rw [← integral_circleMeasure_eq_intervalIntegral, hg0]
  let G₁ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, gLift t
  have hG₁_cont : Continuous G₁ := intervalIntegral.continuous_primitive hgLift_int 0
  have hG₁_per : Function.Periodic G₁ 1 :=
    periodic_primitive hgLift_per hgLift_int hgLift_zero
  let c₁ : ℝ := ∫ t in (0 : ℝ)..1, G₁ t
  let h₁ : ℝ → ℝ := fun t ↦ G₁ t - c₁
  have hh₁_cont : Continuous h₁ := hG₁_cont.sub continuous_const
  have hh₁_per : Function.Periodic h₁ 1 := fun x ↦ by simp [h₁, hG₁_per x]
  have hh₁_int : ∀ a b : ℝ, IntervalIntegrable h₁ volume a b := fun a b ↦
    hh₁_cont.intervalIntegrable a b
  have hh₁_zero : ∫ t in (0 : ℝ)..1, h₁ t = 0 := by
    rw [intervalIntegral.integral_sub (hG₁_cont.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp [c₁]
  let G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, h₁ t
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (h₁ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hh₁_int 0 x)
      (hh₁_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hh₁_cont.continuousAt
  have hG_c1 : ContDiff ℝ 1 G :=
    contDiff_one_iff_deriv.2 ⟨fun x ↦ (hG_deriv x).differentiableAt, by
      have hd : deriv G = h₁ := funext fun x ↦ (hG_deriv x).deriv
      rwa [hd]⟩
  have hG_per : Function.Periodic G 1 := periodic_primitive hh₁_per hh₁_int hh₁_zero
  let c₀ : ℝ := (∫ x : UnitCircle, u x ∂circleMeasure) - ∫ t in (0 : ℝ)..1, G t
  let f : ℝ → ℝ := fun x ↦ G x + c₀
  have hf_per : Function.Periodic f 1 := fun x ↦ by simp [f, hG_per x]
  have hf_c1 : ContDiff ℝ 1 f := hG_c1.add contDiff_const
  let G₁_eval : UnitCircle → ℝ := Function.Periodic.lift hG₁_per
  let G_eval : UnitCircle → ℝ := Function.Periodic.lift hG_per
  let f_eval : UnitCircle → ℝ := Function.Periodic.lift hf_per
  have hG₁_eval_cont : Continuous G₁_eval := by
    refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 ?_
    have hcomp : G₁_eval ∘ QuotientAddGroup.mk = G₁ := funext hG₁_per.lift_coe
    rwa [hcomp]
  have hf_eval_cont : Continuous f_eval := by
    refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 ?_
    have hcomp : f_eval ∘ QuotientAddGroup.mk = f := funext hf_per.lift_coe
    rw [hcomp]
    exact hf_c1.continuous
  have hG_eval_cont : Continuous G_eval := by
    refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 ?_
    have hcomp : G_eval ∘ QuotientAddGroup.mk = G := funext hG_per.lift_coe
    rw [hcomp]
    exact hG_c1.continuous
  have hG₁_eval_int : Integrable G₁_eval circleMeasure :=
    hG₁_eval_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG_eval_int : Integrable G_eval circleMeasure :=
    hG_eval_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_eval_int : Integrable f_eval circleMeasure :=
    hf_eval_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfc_eq : ∀ ξ : ℤ, fourierCoeff (fun x : UnitCircle ↦ (u x : ℂ)) ξ =
      fourierCoeff (fun x : UnitCircle ↦ (f_eval x : ℂ)) ξ := by
    intro ξ
    rw [← realFourierCoeff_apply, ← realFourierCoeff_apply]
    by_cases hξ : ξ = 0
    · subst hξ
      rw [realFourierCoeff_zero_freq, realFourierCoeff_zero_freq]
      congr 1
      conv_rhs => rw [integral_circleMeasure_eq_intervalIntegral]
      have hf_coe : (fun t : ℝ ↦ f_eval (t : UnitCircle)) = fun t ↦ G t + c₀ :=
        funext fun t ↦ hf_per.lift_coe t
      rw [hf_coe, intervalIntegral.integral_add (hG_c1.continuous.intervalIntegrable 0 1)
        intervalIntegrable_const, intervalIntegral.integral_const]
      simp [c₀]
    · have hf_G : realFourierCoeff f_eval ξ = realFourierCoeff G_eval ξ := by
        have hfun : f_eval = fun x ↦ G_eval x + c₀ := by
          ext x
          induction x using QuotientAddGroup.induction_on with
          | H r => simp [f_eval, G_eval, f, hf_per.lift_coe, hG_per.lift_coe]
        rw [hfun, realFourierCoeff_add hG_eval_int (integrable_const c₀),
          realFourierCoeff_const, ite_eq_right_iff.mpr (fun h ↦ absurd h hξ), add_zero]
      rw [hf_G]
      have hG_fc : (2 * Real.pi * I * (ξ : ℂ)) * realFourierCoeff G_eval ξ =
          realFourierCoeff G₁_eval ξ := by
        let G_eval_c : UnitCircle → ℂ := fun x ↦ (G_eval x : ℂ)
        let h₁_eval_c : UnitCircle → ℂ := fun x ↦ ((G₁_eval x - c₁ : ℝ) : ℂ)
        have hderiv_c : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ G_eval_c (y : UnitCircle))
            (h₁_eval_c (x : UnitCircle)) x := fun x ↦ by
          have heq : (fun y : ℝ ↦ G_eval_c (y : UnitCircle)) = fun y : ℝ ↦ (G y : ℂ) :=
            funext fun y ↦ by
              dsimp only [G_eval_c, G_eval]
              rw [hG_per.lift_coe]
          rw [heq]
          have hval : h₁_eval_c (x : UnitCircle) = (h₁ x : ℂ) := by
            dsimp only [h₁_eval_c, G₁_eval, h₁]
            rw [hG₁_per.lift_coe]
          rw [hval]
          exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hG_deriv x)
        have hcont_c : Continuous h₁_eval_c :=
          Complex.continuous_ofReal.comp (hG₁_eval_cont.sub continuous_const)
        have hfc := TauCeti.fourierCoeff_of_hasDerivAt (T := (1 : ℝ))
          (f := G_eval_c) (g := h₁_eval_c) hderiv_c hcont_c ξ
        simp only [Complex.ofReal_one, div_one, smul_eq_mul] at hfc
        have hsub : fourierCoeff h₁_eval_c ξ = realFourierCoeff G₁_eval ξ := by
          change fourierCoeff (fun x : UnitCircle ↦ ((G₁_eval x - c₁ : ℝ) : ℂ)) ξ =
            realFourierCoeff G₁_eval ξ
          rw [← realFourierCoeff_apply]
          have hfun : (fun x : UnitCircle ↦ G₁_eval x - c₁) =
              fun x ↦ G₁_eval x + (-c₁) := by ext x; ring
          rw [hfun, realFourierCoeff_add hG₁_eval_int (integrable_const (-c₁)),
            realFourierCoeff_const, ite_eq_right_iff.mpr (fun h ↦ absurd h hξ), add_zero]
        rw [hsub] at hfc
        rw [realFourierCoeff_apply]
        exact hfc.symm
      have hG1_fc : (2 * Real.pi * I * (ξ : ℂ)) * realFourierCoeff G₁_eval ξ =
          realFourierCoeff g ξ :=
        realFourierCoeff_primitive hg hg0 hG₁_per hξ
      have hG_sq : ((-(2 * Real.pi * (ξ : ℝ)) ^ 2 : ℝ) : ℂ) * realFourierCoeff G_eval ξ =
          realFourierCoeff g ξ := by
        have hcoeff : ((-(2 * Real.pi * (ξ : ℝ)) ^ 2 : ℝ) : ℂ) =
            (2 * Real.pi * I * (ξ : ℂ)) * (2 * Real.pi * I * (ξ : ℂ)) := by
          push_cast
          have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
          calc -((2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2)
              = (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 * (I : ℂ) ^ 2 := by rw [hI2]; ring
            _ = (2 * (Real.pi : ℂ) * I * (ξ : ℂ)) * (2 * (Real.pi : ℂ) * I * (ξ : ℂ)) := by
                ring
        rw [hcoeff, mul_assoc, hG_fc, hG1_fc]
      have hu_sq : ((-(2 * Real.pi * (ξ : ℝ)) ^ 2 : ℝ) : ℂ) * realFourierCoeff u ξ =
          realFourierCoeff g ξ :=
        realFourierCoeff_of_weak_second_deriv hu hg hweak ξ
      have hne : ((-(2 * Real.pi * (ξ : ℝ)) ^ 2 : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        have hpi : (2 * Real.pi * (ξ : ℝ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.2 hξ)
        exact neg_ne_zero.2 (pow_ne_zero 2 hpi)
      exact mul_left_cancel₀ hne (hu_sq.trans hG_sq.symm)
  have hae_c : (fun x : UnitCircle ↦ (u x : ℂ)) =ᵐ[circleMeasure]
      (fun x : UnitCircle ↦ (f_eval x : ℂ)) :=
    hu.ofReal.ae_eq_of_forall_fourierCoeff_eq hf_eval_int.ofReal hfc_eq
  have hae : u =ᵐ[circleMeasure] f_eval := by
    filter_upwards [hae_c] with x hx
    exact Complex.ofReal_injective hx
  refine ⟨f, hf_per, hf_c1, hae, ?_⟩
  intro m g₀ hg₀_per hg₀_cm hg_ae
  have hgLift_ae : gLift =ᵐ[volume] g₀ := by
    have h := ae_eq_lift_of_ae_eq_circleMeasure hg_ae
    filter_upwards [h] with t ht
    simpa [gLift, hg₀_per.lift_coe] using ht
  have hG₁_eq : G₁ = fun x ↦ ∫ t in (0 : ℝ)..x, g₀ t := by
    ext x
    exact intervalIntegral.integral_congr_ae (hgLift_ae.mono fun t ht _ ↦ ht)
  have hG₁_deriv : ∀ x : ℝ, HasDerivAt G₁ (g₀ x) x := fun x ↦ by
    rw [hG₁_eq]
    have hc : Continuous g₀ := hg₀_cm.continuous
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt
  have hG₁_cm1 : ContDiff ℝ (m + 1 : ℕ) G₁ := contDiff_succ_of_hasDerivAt hG₁_deriv hg₀_cm
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (h₁ x) x := fun x ↦
    (hG_deriv x).add_const c₀
  have hh₁_cm1 : ContDiff ℝ (m + 1 : ℕ) h₁ := hG₁_cm1.sub contDiff_const
  have hf_cm2 : ContDiff ℝ (m + 2 : ℕ) f := contDiff_succ_of_hasDerivAt hf_deriv hh₁_cm1
  have hiter2 : iteratedDeriv 2 f = g₀ := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv f = h₁ := funext fun y ↦ (hf_deriv y).deriv
    rw [hd1]
    have hd2 : HasDerivAt h₁ (g₀ x) x := (hG₁_deriv x).sub_const c₁
    exact hd2.deriv
  exact ⟨hf_cm2, hiter2⟩

/-! ### 5. Rigidity for Stationary Periodic gKdV (`thm:stat-gkdv-rig`) -/

/-- Rigidity for stationary periodic $k$-gKdV: every real-valued
weak solution $u \in L^k(\mathbb{T})$ ($k \ge 2$) of $a u^{(3)} + b (u^k)' = 0$ with $a \neq 0$
agrees almost everywhere with a smooth $1$-periodic function. -/
theorem stationary_gkdv_rigidity {k : ℕ} (hk : 2 ≤ k)
    {a b : ℝ} (ha : a ≠ 0) (u : Lp ℝ (k : ℝ≥0∞) circleMeasure)
    (hsol : IsWeakStationaryGKdVSol k a b u) :
    ∃ f : SmoothPeriodicFun, (u : UnitCircle → ℝ) =ᵐ[circleMeasure] f.eval := by
  obtain ⟨hu_int, huk_int⟩ := integrable_lp_and_pow hk u
  let C : ℝ := b * ∫ x : UnitCircle, ((u : UnitCircle → ℝ) x) ^ k ∂circleMeasure
  let g : UnitCircle → ℝ := fun x ↦ (C - b * ((u : UnitCircle → ℝ) x) ^ k) / a
  have hg_int : Integrable g circleMeasure :=
    ((integrable_const C).sub (huk_int.const_mul b)).div_const a
  have hg0 : ∫ x : UnitCircle, g x ∂circleMeasure = 0 := by
    have hμ : (circleMeasure : Measure UnitCircle).real Set.univ = 1 := by
      simp [Measure.real, measure_univ]
    simp only [g]
    rw [integral_div, integral_sub (integrable_const C) (huk_int.const_mul b),
      integral_const, smul_eq_mul, hμ, one_mul, integral_const_mul]
    simp [C]
  have hweak : ∀ ψ : SmoothPeriodicFun,
      ∫ x : UnitCircle, (u : UnitCircle → ℝ) x * (ψ.derivN 2).eval x ∂circleMeasure =
        ∫ x : UnitCircle, g x * ψ.eval x ∂circleMeasure := by
    intro ψ
    have hint := stationary_gkdv_integrated_weak hk hsol ψ
    have hsplit : (∫ x : UnitCircle, g x * ψ.eval x ∂circleMeasure) =
        (C * ∫ x : UnitCircle, ψ.eval x ∂circleMeasure -
          b * ∫ x : UnitCircle, ((u : UnitCircle → ℝ) x) ^ k * ψ.eval x ∂circleMeasure) / a := by
      have hfun : (fun x : UnitCircle ↦ g x * ψ.eval x) =
          fun x : UnitCircle ↦
            (C * ψ.eval x - b * (((u : UnitCircle → ℝ) x) ^ k * ψ.eval x)) / a := by
        ext x
        simp only [g]
        ring
      have hψ_int : Integrable ψ.eval circleMeasure :=
        ψ.continuous_eval.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hukψ_int : Integrable (fun x : UnitCircle ↦
          ((u : UnitCircle → ℝ) x) ^ k * ψ.eval x) circleMeasure :=
        integrable_mul_continuous huk_int ψ.continuous_eval
      rw [hfun, integral_div, integral_sub (hψ_int.const_mul C) (hukψ_int.const_mul b),
        integral_const_mul, integral_const_mul]
    rw [hsplit]
    field_simp [ha]
    linarith
  obtain ⟨f, hf_per, hf_c1, hu_ae, hreg⟩ :=
    exists_contDiff_of_weak_second_deriv hu_int hg_int hg0 hweak
  have hsmooth_nat : ∀ m : ℕ, ContDiff ℝ m f := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 => exact hf_c1.of_le (by norm_num)
      | 1 => exact hf_c1
      | n + 2 =>
        have hn : ContDiff ℝ n f := ih n (by omega)
        let g₀ : ℝ → ℝ := fun t ↦ (C - b * (f t) ^ k) / a
        have hg₀_per : Function.Periodic g₀ 1 := fun t ↦ by simp [g₀, hf_per t]
        have hg₀_cm : ContDiff ℝ n g₀ :=
          (contDiff_const.sub (contDiff_const.mul (hn.pow k))).div_const a
        have hg_ae : g =ᵐ[circleMeasure] Function.Periodic.lift hg₀_per := by
          filter_upwards [hu_ae] with x hx
          induction x using QuotientAddGroup.induction_on with
          | H r =>
            simp only [g, g₀, hg₀_per.lift_coe, hx, hf_per.lift_coe]
        exact (hreg n g₀ hg₀_per hg₀_cm hg_ae).1
  have hf_smooth : ContDiff ℝ ∞ f := contDiff_infty.2 hsmooth_nat
  let fSmooth : SmoothPeriodicFun := ⟨f, hf_smooth, hf_per⟩
  have heval_eq : fSmooth.eval = Function.Periodic.lift hf_per := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [SmoothPeriodicFun.eval_coe, hf_per.lift_coe]
  refine ⟨fSmooth, ?_⟩
  rwa [heval_eq]

end Papers.arxiv_2606_06916
