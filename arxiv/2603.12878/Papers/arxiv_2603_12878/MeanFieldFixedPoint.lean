module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Guevara, Marco Zenari, Giorgio
   Nicoletti, Elisa Marini, Samir Suweis, Sandro Azaele, Marco Formentin, "Pulse
   desynchronization of neural populations by targeting the centroid of the limit cycle in phase
   space", arXiv:2603.12878 (v1), https://arxiv.org/abs/2603.12878v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12878.DrivenMeanFieldODE
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall

/-!
# McKean–Vlasov Mean-Field Fixed-Point Existence, Uniqueness, and Amplitude Bound

This module establishes global existence, uniqueness, and a uniform supremum amplitude bound on
$[0, T]$ for the McKean–Vlasov mean-field FitzHugh–Nagumo system in the dissipative cubic regime
$\delta \le 0$ (`arXiv:2603.12878v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12878.existsUnique_meanFieldSolution`: global existence and uniqueness on
  $[0, T]$ of `IsMeanFieldSolution` via Banach's fixed-point theorem in a Bielicki
  exponentially weighted norm.
* `Papers.arxiv_2603_12878.meanFieldCurve`, `meanFieldSolution_eq_drivenSol`,
  `meanFieldCurve_fixedPt`, `meanFieldCurve_eq_of_fixedPt`: canonical mean-field trajectory
  $m^*(t) = \mathbb{E}[\hat{x}(t)]$ and fixed-point uniqueness API.
* `Papers.arxiv_2603_12878.sq_integral_abs_le_integral_sq`, `integral_sq_gaussianReal_std`,
  `norm_meanFieldCurve_le`: $L^1$–$L^2$ Cauchy–Schwarz inequality and uniform amplitude bound on
  `meanFieldCurve` in terms of the initial second moments.

## Source correspondence

* `main_2026_03_05.tex` (`arXiv:2603.12878v1`), Section 3.2.2
  Eq. `\eqref{eq:FitzHugh-Nagumo_Mean_Field}` and Appendix A (`Propagation of chaos`, lines
  389–400).
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2603_12878

private noncomputable def drivenDom {Ω : Type*} (P : FitzHughNagumoParams) (T : ℝ)
    (x₀ y₀ I : Ω → ℝ) (M : ℝ) (ω : Ω) : ℝ :=
  √(drivenEnergyConst P T) * (|x₀ ω| + |y₀ ω| + M + |I ω| + 1)

private theorem integrable_drivenDom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (P : FitzHughNagumoParams) (T : ℝ) {x₀ y₀ I : Ω → ℝ}
    (hx₀ : Integrable x₀ μ) (hy₀ : Integrable y₀ μ) (hI : Integrable I μ) (M : ℝ) :
    Integrable (drivenDom P T x₀ y₀ I M) μ := by
  unfold drivenDom
  exact (((hx₀.abs.add hy₀.abs).add (integrable_const M)).add hI.abs |>.add
    (integrable_const 1)).const_mul _

/-- Integrability of the driven 2D FitzHugh–Nagumo solution coordinates `(u(t), v(t))` when
`(x₀, y₀, I)` are integrable on a finite measure space `(Ω, μ)` and `P.δ ≤ 0`. -/
theorem drivenSol_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T)
    {x₀ y₀ I : Ω → ℝ} (hx₀ : Integrable x₀ μ) (hy₀ : Integrable y₀ μ) (hI : Integrable I μ)
    (m : C(Set.Icc (0 : ℝ) T, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Integrable (fun ω ↦ (drivenSol P T m (x₀ ω) (y₀ ω) (I ω) t).1) μ ∧
      Integrable (fun ω ↦ (drivenSol P T m (x₀ ω) (y₀ ω) (I ω) t).2) μ := by
  have hcont := continuous_drivenMeanFieldODE_init P hδ hT m ht
  have haemeas : AEMeasurable (fun ω ↦ drivenSol P T m (x₀ ω) (y₀ ω) (I ω) t) μ :=
    hcont.measurable.comp_aemeasurable
      (hx₀.aemeasurable.prodMk (hy₀.aemeasurable.prodMk hI.aemeasurable))
  have haesm := haemeas.aestronglyMeasurable
  have hdom := integrable_drivenDom μ P T hx₀ hy₀ hI ‖m‖
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' hdom haesm.fst (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (drivenSol_abs_le P hδ hT m (x₀ ω) (y₀ ω) (I ω) ht).1
  · refine Integrable.mono' hdom haesm.snd (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (drivenSol_abs_le P hδ hT m (x₀ ω) (y₀ ω) (I ω) ht).2

private noncomputable def meanFieldPicard {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T)
    {x₀ y₀ I : Ω → ℝ} (hx₀ : Integrable x₀ μ) (hy₀ : Integrable y₀ μ) (hI : Integrable I μ)
    (m : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t := ∫ ω, (drivenSol P T m (x₀ ω) (y₀ ω) (I ω) t.1).1 ∂μ
  continuous_toFun := by
    have hcontOn : ContinuousOn (fun t ↦ ∫ ω, (drivenSol P T m (x₀ ω) (y₀ ω) (I ω) t).1 ∂μ)
        (Set.Icc 0 T) := by
      refine MeasureTheory.continuousOn_of_dominated
        (bound := drivenDom P T x₀ y₀ I ‖m‖) ?_ ?_ (integrable_drivenDom μ P T hx₀ hy₀ hI ‖m‖) ?_
      · exact fun t ht ↦ (drivenSol_integrable μ P hδ hT hx₀ hy₀ hI m ht).1.aestronglyMeasurable
      · exact fun t ht ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact (drivenSol_abs_le P hδ hT m (x₀ ω) (y₀ ω) (I ω) ht).1
      · exact ae_of_all _ fun ω ↦
          continuous_fst.comp_continuousOn (drivenSol_continuousOn P hδ hT m (x₀ ω) (y₀ ω) (I ω))
    exact hcontOn.comp_continuous continuous_subtype_val fun t ↦ t.2

private noncomputable def bielickiFwd (K T : ℝ) (m : C(Set.Icc (0 : ℝ) T, ℝ)) :
    C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t := Real.exp (-2 * K * t.1) * m t
  continuous_toFun := by fun_prop

private noncomputable def bielickiBwd (K T : ℝ) (g : C(Set.Icc (0 : ℝ) T, ℝ)) :
    C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t := Real.exp (2 * K * t.1) * g t
  continuous_toFun := by fun_prop

private theorem bielickiFwd_bwd (K T : ℝ) (g : C(Set.Icc (0 : ℝ) T, ℝ)) :
    bielickiFwd K T (bielickiBwd K T g) = g := by
  ext t
  simp [bielickiFwd, bielickiBwd, ← mul_assoc, ← Real.exp_add]

private theorem bielickiBwd_fwd (K T : ℝ) (m : C(Set.Icc (0 : ℝ) T, ℝ)) :
    bielickiBwd K T (bielickiFwd K T m) = m := by
  ext t
  simp [bielickiFwd, bielickiBwd, ← mul_assoc, ← Real.exp_add]

private theorem contractingWith_bielickiPicard {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T)
    {x₀ y₀ I : Ω → ℝ} (hx₀ : Integrable x₀ μ) (hy₀ : Integrable y₀ μ) (hI : Integrable I μ) :
    let K := drivenMeanFieldLipConst P T + 1
    ContractingWith (1 / 2 : ℝ≥0)
      (fun g : C(Set.Icc (0 : ℝ) T, ℝ) ↦
        bielickiFwd K T (meanFieldPicard μ P hδ hT hx₀ hy₀ hI (bielickiBwd K T g))) := by
  intro K
  have hL_nn : 0 ≤ drivenMeanFieldLipConst P T := drivenMeanFieldLipConst_nonneg P T
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith
  have hK_pos : 0 < K := by linarith
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  set m₁ := bielickiBwd K T g₁
  set m₂ := bielickiBwd K T g₂
  let p : ℝ → Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT.le
  have hm_int : drivenMeanFieldLipConst P T * ∫ s in (0 : ℝ)..t.1, |m₁ (p s) - m₂ (p s)| ≤
      ‖g₁ - g₂‖ * ((Real.exp (2 * K * t.1) - 1) / 2) := by
    have hpt : ∀ s ∈ Icc 0 t.1, |m₁ (p s) - m₂ (p s)| ≤ ‖g₁ - g₂‖ * Real.exp (2 * K * s) := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
      have hproj : p s = ⟨s, hsT⟩ := Set.projIcc_of_mem hT.le hsT
      have hg_le : |g₁ (p s) - g₂ (p s)| ≤ ‖g₁ - g₂‖ := by
        simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
          (g₁ - g₂).norm_coe_le_norm (p s)
      have heq : m₁ (p s) - m₂ (p s) = Real.exp (2 * K * s) * (g₁ (p s) - g₂ (p s)) := by
        simp only [m₁, m₂, bielickiBwd, ContinuousMap.coe_mk, hproj]
        ring
      rw [heq, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right hg_le (Real.exp_pos _).le
    have hcont_m : Continuous (fun s ↦ |m₁ (p s) - m₂ (p s)|) :=
      ((m₁.continuous.comp continuous_projIcc).sub (m₂.continuous.comp continuous_projIcc)).abs
    have hcont_e : Continuous (fun s ↦ ‖g₁ - g₂‖ * Real.exp (2 * K * s)) := by fun_prop
    have hmono := intervalIntegral.integral_mono_on (μ := volume) t.2.1
      (hcont_m.intervalIntegrable 0 t.1) (hcont_e.intervalIntegrable 0 t.1) hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hderiv : ∀ s ∈ Set.uIcc 0 t.1,
        HasDerivAt (fun r ↦ Real.exp (2 * K * r) / (2 * K)) (Real.exp (2 * K * s)) s := by
      intro s _
      have h2K : 2 * K ≠ 0 := by positivity
      simpa [h2K] using (((hasDerivAt_id s).const_mul (2 * K)).exp).div_const (2 * K)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 t.1)
    rw [mul_zero, Real.exp_zero] at hftc
    have hK_int : K * (‖g₁ - g₂‖ * ∫ s in (0 : ℝ)..t.1, Real.exp (2 * K * s)) =
        ‖g₁ - g₂‖ * ((Real.exp (2 * K * t.1) - 1) / 2) := by
      rw [hftc]
      have hK_ne : K ≠ 0 := hK_pos.ne'
      field_simp
    have h_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t.1, |m₁ (p s) - m₂ (p s)| :=
      intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ abs_nonneg _
    calc drivenMeanFieldLipConst P T * ∫ s in (0 : ℝ)..t.1, |m₁ (p s) - m₂ (p s)|
        ≤ K * ∫ s in (0 : ℝ)..t.1, |m₁ (p s) - m₂ (p s)| :=
          mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) h_int_nn
      _ ≤ K * (‖g₁ - g₂‖ * ∫ s in (0 : ℝ)..t.1, Real.exp (2 * K * s)) :=
          mul_le_mul_of_nonneg_left hmono hK_pos.le
      _ = ‖g₁ - g₂‖ * ((Real.exp (2 * K * t.1) - 1) / 2) := hK_int
  have hint1 := (drivenSol_integrable μ P hδ hT hx₀ hy₀ hI m₁ t.2).1
  have hint2 := (drivenSol_integrable μ P hδ hT hx₀ hy₀ hI m₂ t.2).1
  have hdiff_le : |meanFieldPicard μ P hδ hT hx₀ hy₀ hI m₁ t -
      meanFieldPicard μ P hδ hT hx₀ hy₀ hI m₂ t| ≤
      ‖g₁ - g₂‖ * ((Real.exp (2 * K * t.1) - 1) / 2) := by
    simp only [meanFieldPicard, ContinuousMap.coe_mk]
    rw [← integral_sub hint1 hint2]
    have hpw : ∀ ω, ‖(drivenSol P T m₁ (x₀ ω) (y₀ ω) (I ω) t.1).1 -
        (drivenSol P T m₂ (x₀ ω) (y₀ ω) (I ω) t.1).1‖ ≤
        ‖g₁ - g₂‖ * ((Real.exp (2 * K * t.1) - 1) / 2) := fun ω ↦ by
      rw [Real.norm_eq_abs]
      have hlip := drivenMeanFieldODE_lipschitz_in_mean P hδ hT m₁ m₂ (x₀ ω) (y₀ ω) (I ω) t.2
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hlip.trans hm_int)
    have hni : |∫ ω, ((drivenSol P T m₁ (x₀ ω) (y₀ ω) (I ω) t.1).1 -
        (drivenSol P T m₂ (x₀ ω) (y₀ ω) (I ω) t.1).1) ∂μ| ≤
        ∫ ω, ‖(drivenSol P T m₁ (x₀ ω) (y₀ ω) (I ω) t.1).1 -
          (drivenSol P T m₂ (x₀ ω) (y₀ ω) (I ω) t.1).1‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun ω ↦ (drivenSol P T m₁ (x₀ ω) (y₀ ω) (I ω) t.1).1 -
          (drivenSol P T m₂ (x₀ ω) (y₀ ω) (I ω) t.1).1) (μ := μ)
    calc |∫ ω, ((drivenSol P T m₁ (x₀ ω) (y₀ ω) (I ω) t.1).1 -
          (drivenSol P T m₂ (x₀ ω) (y₀ ω) (I ω) t.1).1) ∂μ|
        ≤ ∫ ω, ‖(drivenSol P T m₁ (x₀ ω) (y₀ ω) (I ω) t.1).1 -
            (drivenSol P T m₂ (x₀ ω) (y₀ ω) (I ω) t.1).1‖ ∂μ := hni
      _ ≤ ∫ _ω, ‖g₁ - g₂‖ * ((Real.exp (2 * K * t.1) - 1) / 2) ∂μ :=
          integral_mono (hint1.sub hint2).norm (integrable_const _) hpw
      _ = ‖g₁ - g₂‖ * ((Real.exp (2 * K * t.1) - 1) / 2) := by simp
  have hexp_mul : Real.exp (-2 * K * t.1) * (‖g₁ - g₂‖ * ((Real.exp (2 * K * t.1) - 1) / 2)) ≤
      1 / 2 * ‖g₁ - g₂‖ := by
    have h1 : Real.exp (-2 * K * t.1) * ((Real.exp (2 * K * t.1) - 1) / 2) =
        (1 - Real.exp (-2 * K * t.1)) / 2 := by
      rw [mul_div_assoc', mul_sub, mul_one, ← Real.exp_add]
      have hzero : -2 * K * t.1 + 2 * K * t.1 = 0 := by ring
      rw [hzero, Real.exp_zero]
    have hle : (1 - Real.exp (-2 * K * t.1)) / 2 ≤ 1 / 2 := by
      linarith [Real.exp_pos (-2 * K * t.1)]
    calc Real.exp (-2 * K * t.1) * (‖g₁ - g₂‖ * ((Real.exp (2 * K * t.1) - 1) / 2))
        = ‖g₁ - g₂‖ * (Real.exp (-2 * K * t.1) * ((Real.exp (2 * K * t.1) - 1) / 2)) := by ring
      _ = ‖g₁ - g₂‖ * ((1 - Real.exp (-2 * K * t.1)) / 2) := by rw [h1]
      _ ≤ ‖g₁ - g₂‖ * (1 / 2) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = 1 / 2 * ‖g₁ - g₂‖ := by ring
  have h_eq : bielickiFwd K T (meanFieldPicard μ P hδ hT hx₀ hy₀ hI m₁) t -
      bielickiFwd K T (meanFieldPicard μ P hδ hT hx₀ hy₀ hI m₂) t =
      Real.exp (-2 * K * t.1) * (meanFieldPicard μ P hδ hT hx₀ hy₀ hI m₁ t -
        meanFieldPicard μ P hδ hT hx₀ hy₀ hI m₂ t) := by
    simp only [bielickiFwd, ContinuousMap.coe_mk]
    ring
  rw [h_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos _).le).trans hexp_mul

/-- Global existence and uniqueness on `[0, T]` for the McKean–Vlasov mean-field FitzHugh–Nagumo
system when `P.δ ≤ 0`, `0 < T`, and `(x₀, y₀, I)` are integrable on probability space `(Ω, μ)`. -/
theorem existsUnique_meanFieldSolution (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T) {x₀ y₀ I : Ω → ℝ}
    (hx₀ : Integrable x₀ μ) (hy₀ : Integrable y₀ μ) (hI : Integrable I μ) :
    ∃ xhat yhat : ℝ → Ω → ℝ,
      IsMeanFieldSolution P μ xhat yhat x₀ y₀ I T ∧
      ∀ xhat' yhat' : ℝ → Ω → ℝ,
        IsMeanFieldSolution P μ xhat' yhat' x₀ y₀ I T →
        ∀ ω, Set.EqOn (fun t ↦ xhat t ω) (fun t ↦ xhat' t ω) (Set.Icc 0 T) ∧
          Set.EqOn (fun t ↦ yhat t ω) (fun t ↦ yhat' t ω) (Set.Icc 0 T) := by
  let K := drivenMeanFieldLipConst P T + 1
  let Φ := meanFieldPicard μ P hδ hT hx₀ hy₀ hI
  let Φ_w : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ) :=
    fun g ↦ bielickiFwd K T (Φ (bielickiBwd K T g))
  have hcontr := contractingWith_bielickiPicard μ P hδ hT hx₀ hy₀ hI
  let g_star := hcontr.fixedPoint Φ_w
  have hg_fix : Φ_w g_star = g_star := hcontr.fixedPoint_isFixedPt
  let m_star := bielickiBwd K T g_star
  have hm_fix : Φ m_star = m_star := by
    dsimp only [Φ_w] at hg_fix
    calc Φ m_star = bielickiBwd K T (bielickiFwd K T (Φ (bielickiBwd K T g_star))) :=
          (bielickiBwd_fwd K T _).symm
      _ = bielickiBwd K T g_star := by rw [hg_fix]
      _ = m_star := rfl
  refine ⟨fun t ω ↦ (drivenSol P T m_star (x₀ ω) (y₀ ω) (I ω) t).1,
    fun t ω ↦ (drivenSol P T m_star (x₀ ω) (y₀ ω) (I ω) t).2, ⟨?_, ?_, ?_, ?_⟩,
    fun xhat' yhat' hsol' ω ↦ ?_⟩
  · intro ω
    have hz := drivenSol_zero P hδ hT m_star (x₀ ω) (y₀ ω) (I ω)
    exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  · exact fun t ht ↦ (drivenSol_integrable μ P hδ hT hx₀ hy₀ hI m_star ht).1
  · have hm_eq : Set.EqOn (fun t ↦ ∫ ω', (drivenSol P T m_star (x₀ ω') (y₀ ω') (I ω') t).1 ∂μ)
        (fun t ↦ m_star (Set.projIcc 0 T hT.le t)) (Set.Icc 0 T) := by
      intro t ht
      dsimp only
      rw [Set.projIcc_of_mem hT.le ht]
      exact congrFun (congrArg DFunLike.coe hm_fix) ⟨t, ht⟩
    exact (m_star.continuous.comp continuous_projIcc).continuousOn.congr hm_eq
  · intro ω t ht
    have hmean : ∫ ω', (drivenSol P T m_star (x₀ ω') (y₀ ω') (I ω') t).1 ∂μ = m_star ⟨t, ht⟩ :=
      congrFun (congrArg DFunLike.coe hm_fix) ⟨t, ht⟩
    rw [hmean]
    exact drivenSol_hasDerivAt P hδ hT m_star (x₀ ω) (y₀ ω) (I ω) ht
  · obtain ⟨h0', _, hcont', hderiv'⟩ := hsol'
    let m' : C(Set.Icc (0 : ℝ) T, ℝ) :=
      ⟨fun t ↦ ∫ ω', xhat' t.1 ω' ∂μ, hcont'.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
    have hsol_m' : ∀ ω', Set.EqOn (fun t ↦ (xhat' t ω', yhat' t ω'))
        (drivenSol P T m' (x₀ ω') (y₀ ω') (I ω')) (Set.Icc 0 T) := fun ω' ↦
      drivenSol_eq_of_hasDerivAt P hδ hT m' (x₀ ω') (y₀ ω') (I ω')
        (Prod.ext (h0' ω').1 (h0' ω').2) (fun t ht ↦ hderiv' ω' t ht)
    have hm'_fix : Φ m' = m' := by
      ext t
      simp only [Φ, meanFieldPicard, ContinuousMap.coe_mk, m']
      refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
      exact (congrArg Prod.fst (hsol_m' ω' t.2)).symm
    have hg'_fix : Φ_w (bielickiFwd K T m') = bielickiFwd K T m' := by
      simp only [Φ_w, bielickiBwd_fwd, hm'_fix]
    have hg_eq : bielickiFwd K T m' = g_star := hcontr.fixedPoint_unique hg'_fix
    have hm_eq : m' = m_star := by
      calc m' = bielickiBwd K T (bielickiFwd K T m') := (bielickiBwd_fwd K T m').symm
        _ = bielickiBwd K T g_star := by rw [hg_eq]
        _ = m_star := rfl
    have hω := hsol_m' ω
    rw [hm_eq] at hω
    exact ⟨fun t ht ↦ (congrArg Prod.fst (hω ht)).symm,
      fun t ht ↦ (congrArg Prod.snd (hω ht)).symm⟩

/-- Canonical mean-field trajectory `m* ∈ C([0, T], ℝ)` for the McKean–Vlasov FitzHugh–Nagumo
system driven by `(x₀, y₀, I)` on `(Ω, μ)`. -/
noncomputable def meanFieldCurve (P : FitzHughNagumoParams) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : ℝ) (x₀ y₀ I : Ω → ℝ) : C(Set.Icc (0 : ℝ) T, ℝ) := by
  classical
  exact if h : P.δ ≤ 0 ∧ 0 < T ∧ IsProbabilityMeasure μ ∧
      Integrable x₀ μ ∧ Integrable y₀ μ ∧ Integrable I μ then
    let _ : IsProbabilityMeasure μ := h.2.2.1
    let xhat := Classical.choose (existsUnique_meanFieldSolution P h.1 μ h.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2)
    let _yhat := Classical.choose (Classical.choose_spec (existsUnique_meanFieldSolution P h.1 μ
      h.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2))
    let hspec := (Classical.choose_spec (Classical.choose_spec (existsUnique_meanFieldSolution P h.1
      μ h.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2))).1
    ⟨fun t ↦ ∫ ω, xhat t.1 ω ∂μ, hspec.2.2.1.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  else
    0

/-- Characterization of any McKean–Vlasov mean-field solution `(xhat, yhat)` via the
canonical fixed-point curve `meanFieldCurve` and driven solution operator `drivenSol`. -/
theorem meanFieldSolution_eq_drivenSol (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T) {x₀ y₀ I : Ω → ℝ}
    (hx₀ : Integrable x₀ μ) (hy₀ : Integrable y₀ μ) (hI : Integrable I μ)
    {xhat yhat : ℝ → Ω → ℝ} (hsol : IsMeanFieldSolution P μ xhat yhat x₀ y₀ I T) :
    (∀ t (ht : t ∈ Set.Icc 0 T), ∫ ω, xhat t ω ∂μ = meanFieldCurve P μ T x₀ y₀ I ⟨t, ht⟩) ∧
      (∀ ω, Set.EqOn (fun t ↦ (xhat t ω, yhat t ω))
        (drivenSol P T (meanFieldCurve P μ T x₀ y₀ I) (x₀ ω) (y₀ ω) (I ω)) (Set.Icc 0 T)) := by
  classical
  have hcond : P.δ ≤ 0 ∧ 0 < T ∧ IsProbabilityMeasure μ ∧
      Integrable x₀ μ ∧ Integrable y₀ μ ∧ Integrable I μ :=
    ⟨hδ, hT, ‹_›, hx₀, hy₀, hI⟩
  have huniq := (Classical.choose_spec (Classical.choose_spec
    (existsUnique_meanFieldSolution P hδ μ hT hx₀ hy₀ hI))).2 xhat yhat hsol
  have hmean_eq : ∀ t (ht : t ∈ Set.Icc 0 T),
      ∫ ω, xhat t ω ∂μ = meanFieldCurve P μ T x₀ y₀ I ⟨t, ht⟩ := by
    intro t ht
    rw [meanFieldCurve, dite_eq_left hcond]
    simp only [ContinuousMap.coe_mk]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ (huniq ω).1 ht |>.symm)
  refine ⟨hmean_eq, fun ω ↦ drivenSol_eq_of_hasDerivAt P hδ hT
    (meanFieldCurve P μ T x₀ y₀ I) (x₀ ω) (y₀ ω) (I ω)
    (Prod.ext (hsol.1 ω).1 (hsol.1 ω).2) fun t ht ↦ ?_⟩
  have hd := hsol.2.2.2 ω t ht
  rw [hmean_eq t ht] at hd
  exact hd

/-- Fixed-point identity satisfied by `meanFieldCurve P μ T x₀ y₀ I` on `[0, T]`. -/
theorem meanFieldCurve_fixedPt (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T) {x₀ y₀ I : Ω → ℝ}
    (hx₀ : Integrable x₀ μ) (hy₀ : Integrable y₀ μ) (hI : Integrable I μ)
    (t : Set.Icc (0 : ℝ) T) :
    ∫ ω, (drivenSol P T (meanFieldCurve P μ T x₀ y₀ I) (x₀ ω) (y₀ ω) (I ω) t.1).1 ∂μ =
      meanFieldCurve P μ T x₀ y₀ I t := by
  have hsol := (Classical.choose_spec (Classical.choose_spec
    (existsUnique_meanFieldSolution P hδ μ hT hx₀ hy₀ hI))).1
  have heq := meanFieldSolution_eq_drivenSol P hδ μ hT hx₀ hy₀ hI hsol
  rw [← heq.1 t.1 t.2]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (congrArg Prod.fst (heq.2 ω t.2)).symm)

/-- Uniqueness of the fixed point: any continuous function `m ∈ C([0, T], ℝ)` solving the
self-consistent expectation equation coincides with `meanFieldCurve P μ T x₀ y₀ I`. -/
theorem meanFieldCurve_eq_of_fixedPt (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T) {x₀ y₀ I : Ω → ℝ}
    (hx₀ : Integrable x₀ μ) (hy₀ : Integrable y₀ μ) (hI : Integrable I μ)
    (m : C(Set.Icc (0 : ℝ) T, ℝ))
    (hm : ∀ t : Set.Icc (0 : ℝ) T,
      ∫ ω, (drivenSol P T m (x₀ ω) (y₀ ω) (I ω) t.1).1 ∂μ = m t) :
    meanFieldCurve P μ T x₀ y₀ I = m := by
  have hsol : IsMeanFieldSolution P μ
      (fun t ω ↦ (drivenSol P T m (x₀ ω) (y₀ ω) (I ω) t).1)
      (fun t ω ↦ (drivenSol P T m (x₀ ω) (y₀ ω) (I ω) t).2) x₀ y₀ I T := by
    refine ⟨fun ω ↦ ⟨congrArg Prod.fst (drivenSol_zero P hδ hT m _ _ _),
        congrArg Prod.snd (drivenSol_zero P hδ hT m _ _ _)⟩,
      fun t ht ↦ (drivenSol_integrable μ P hδ hT hx₀ hy₀ hI m ht).1, ?_, fun ω t ht ↦ ?_⟩
    · have heq : Set.EqOn (fun t ↦ ∫ ω, (drivenSol P T m (x₀ ω) (y₀ ω) (I ω) t).1 ∂μ)
          (fun t ↦ m (Set.projIcc 0 T hT.le t)) (Set.Icc 0 T) := fun t ht ↦ by
        dsimp only
        rw [Set.projIcc_of_mem hT.le ht]
        exact hm ⟨t, ht⟩
      exact (m.continuous.comp continuous_projIcc).continuousOn.congr heq
    · have hmt : ∫ ω, (drivenSol P T m (x₀ ω) (y₀ ω) (I ω) t).1 ∂μ = m ⟨t, ht⟩ := hm ⟨t, ht⟩
      rw [hmt]
      exact drivenSol_hasDerivAt P hδ hT m (x₀ ω) (y₀ ω) (I ω) ht
  ext t
  rw [← (meanFieldSolution_eq_drivenSol P hδ μ hT hx₀ hy₀ hI hsol).1 t.1 t.2]
  exact hm t

/-- Cauchy–Schwarz inequality `(∫ |f| dμ)² ≤ ∫ f² dμ` on a probability space `(Ω, μ)`. -/
theorem sq_integral_abs_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ ω, |f ω| ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  set c : ℝ := ∫ ω, |f ω| ∂μ
  have h1 : Integrable (fun ω ↦ |f ω|) μ := (hf.integrable one_le_two).abs
  have h2 : Integrable (fun ω ↦ f ω ^ 2) μ := hf.integrable_sq
  have h3 : Integrable (fun ω ↦ -2 * c * |f ω|) μ := h1.const_mul (-2 * c)
  have h4 : Integrable (fun _ : Ω ↦ c ^ 2) μ := integrable_const (c ^ 2)
  have h23 : Integrable (fun ω ↦ f ω ^ 2 + -2 * c * |f ω|) μ := h2.add h3
  have h_eq : ∀ ω, (|f ω| - c) ^ 2 = f ω ^ 2 + -2 * c * |f ω| + c ^ 2 := fun ω ↦ by
    rw [← sq_abs (f ω)]
    ring
  have hnn : 0 ≤ ∫ ω, (|f ω| - c) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hint_expand : ∫ ω, (f ω ^ 2 + -2 * c * |f ω| + c ^ 2) ∂μ =
      (∫ ω, f ω ^ 2 ∂μ) + (-2 * c * ∫ ω, |f ω| ∂μ) + c ^ 2 := by
    rw [integral_add h23 h4, integral_add h2 h3, integral_const_mul, integral_const]
    simp
  simp_rw [h_eq] at hnn
  rw [hint_expand] at hnn
  dsimp only [c] at hnn
  linarith

/-- Second moment of a standard normal random variable `I ~ N(0, 1)`. -/
theorem integral_sq_gaussianReal_std {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {I : Ω → ℝ} (hI_meas : Measurable I)
    (hI_gauss : Measure.map I μ = ProbabilityTheory.gaussianReal 0 1) :
    ∫ ω, I ω ^ 2 ∂μ = 1 := by
  have h_id2 : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (Measure.map I μ) :=
    (measurable_id'.pow_const 2).aestronglyMeasurable
  rw [← integral_map hI_meas.aemeasurable h_id2, hI_gauss]
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal] at hvar
  simpa only [sub_zero, NNReal.coe_one] using hvar

/-- Uniform supremum bound on `meanFieldCurve P μ T x₀ y₀ I` in terms of the initial second
moments when `I` has standard Gaussian law and `P.δ ≤ 0`. -/
theorem norm_meanFieldCurve_le (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T) {x₀ y₀ I : Ω → ℝ}
    (hI_meas : Measurable I)
    (hx₀_L2 : MemLp x₀ 2 μ) (hy₀_L2 : MemLp y₀ 2 μ)
    (hI_gauss : Measure.map I μ = ProbabilityTheory.gaussianReal 0 1) :
    let L := drivenMeanFieldLipConst P T
    let C_T := drivenEnergyConst P T
    let M₂ := (∫ ω, x₀ ω ^ 2 ∂μ) + (∫ ω, y₀ ω ^ 2 ∂μ)
    ‖meanFieldCurve P μ T x₀ y₀ I‖ ≤ √C_T * (2 * M₂ + 5) * Real.exp (L * T) := by
  intro L C_T M₂
  have hL_nn : 0 ≤ L := drivenMeanFieldLipConst_nonneg P T
  have hCT_nn : 0 ≤ C_T := drivenEnergyConst_nonneg P T
  have hI_L2 : MemLp I 2 μ := by
    have hid : AEStronglyMeasurable (id : ℝ → ℝ) (Measure.map I μ) :=
      measurable_id'.aestronglyMeasurable
    refine (memLp_map_measure_iff hid hI_meas.aemeasurable).mp ?_
    rw [hI_gauss]
    exact ProbabilityTheory.memLp_id_gaussianReal 2
  have hx₀_int : Integrable x₀ μ := hx₀_L2.integrable one_le_two
  have hy₀_int : Integrable y₀ μ := hy₀_L2.integrable one_le_two
  have hI_int : Integrable I μ := hI_L2.integrable one_le_two
  set m := meanFieldCurve P μ T x₀ y₀ I
  let p : ℝ → Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT.le
  have h_abs_le_sq : ∀ {f : Ω → ℝ}, MemLp f 2 μ →
      ∫ ω, |f ω| ∂μ ≤ (∫ ω, f ω ^ 2 ∂μ) + 1 := fun {f} hf ↦ by
    have hcs := sq_integral_abs_le_integral_sq μ hf
    have h_nn : 0 ≤ ∫ ω, |f ω| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
    nlinarith [sq_nonneg ((∫ ω, |f ω| ∂μ) - 1)]
  have hI_sq : ∫ ω, I ω ^ 2 ∂μ = 1 := integral_sq_gaussianReal_std μ hI_meas hI_gauss
  have hM2_nn : 0 ≤ M₂ := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have h_sum_abs : (∫ ω, |x₀ ω| ∂μ) + (∫ ω, |y₀ ω| ∂μ) + (∫ ω, |I ω| ∂μ) + 1 ≤ 2 * M₂ + 5 := by
    have h1 := h_abs_le_sq hx₀_L2
    have h2 := h_abs_le_sq hy₀_L2
    have h3 := h_abs_le_sq hI_L2
    rw [hI_sq] at h3
    dsimp only [M₂] at hM2_nn ⊢
    linarith
  let A₀ : ℝ := √C_T * (2 * M₂ + 5)
  have hA₀_nn : 0 ≤ A₀ := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hm_cont : Continuous (fun s ↦ |m (p s)|) := (m.continuous.comp continuous_projIcc).abs
  have hm_gr : ∀ τ ∈ Icc 0 T, |m (p τ)| ≤ A₀ + L * ∫ s in (0 : ℝ)..τ, |m (p s)| := by
    intro τ hτ
    have hproj : p τ = ⟨τ, hτ⟩ := Set.projIcc_of_mem hT.le hτ
    have hfix := meanFieldCurve_fixedPt P hδ μ hT hx₀_int hy₀_int hI_int ⟨τ, hτ⟩
    have hpw : ∀ ω, ‖(drivenSol P T m (x₀ ω) (y₀ ω) (I ω) τ).1‖ ≤
        √C_T * (|x₀ ω| + |y₀ ω| + |I ω| + 1) + L * ∫ s in (0 : ℝ)..τ, |m (p s)| := by
      intro ω
      rw [Real.norm_eq_abs]
      have hlip := drivenMeanFieldODE_lipschitz_in_mean P hδ hT m 0 (x₀ ω) (y₀ ω) (I ω) hτ
      have hdiff : |(drivenSol P T m (x₀ ω) (y₀ ω) (I ω) τ).1 -
          (drivenSol P T 0 (x₀ ω) (y₀ ω) (I ω) τ).1| ≤
          L * ∫ s in (0 : ℝ)..τ, |m (p s)| := by
        simp only [ContinuousMap.zero_apply, sub_zero] at hlip
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans hlip
      have h0_bound := (drivenSol_abs_le P hδ hT 0 (x₀ ω) (y₀ ω) (I ω) hτ).1
      simp only [norm_zero, add_zero] at h0_bound
      have hsub := abs_sub_abs_le_abs_sub
        (drivenSol P T m (x₀ ω) (y₀ ω) (I ω) τ).1
        (drivenSol P T 0 (x₀ ω) (y₀ ω) (I ω) τ).1
      linarith
    have hint_sol := (drivenSol_integrable μ P hδ hT hx₀_int hy₀_int hI_int m hτ).1
    have h1_int : Integrable (fun ω ↦ |x₀ ω| + |y₀ ω|) μ := hx₀_int.abs.add hy₀_int.abs
    have h2_int : Integrable (fun ω ↦ |x₀ ω| + |y₀ ω| + |I ω|) μ := h1_int.add hI_int.abs
    have h3_int : Integrable (fun ω ↦ |x₀ ω| + |y₀ ω| + |I ω| + 1) μ :=
      h2_int.add (integrable_const 1)
    have h4_int : Integrable (fun ω ↦ √C_T * (|x₀ ω| + |y₀ ω| + |I ω| + 1)) μ :=
      h3_int.const_mul √C_T
    have hint_dom : Integrable
        (fun ω ↦ √C_T * (|x₀ ω| + |y₀ ω| + |I ω| + 1) + L * ∫ s in (0 : ℝ)..τ, |m (p s)|) μ :=
      h4_int.add (integrable_const _)
    have hint_mono : ∫ ω, ‖(drivenSol P T m (x₀ ω) (y₀ ω) (I ω) τ).1‖ ∂μ ≤
        ∫ ω, (√C_T * (|x₀ ω| + |y₀ ω| + |I ω| + 1) + L * ∫ s in (0 : ℝ)..τ, |m (p s)|) ∂μ :=
      integral_mono hint_sol.norm hint_dom hpw
    have hrhs_eq : ∫ ω, (√C_T * (|x₀ ω| + |y₀ ω| + |I ω| + 1) +
        L * ∫ s in (0 : ℝ)..τ, |m (p s)|) ∂μ =
        √C_T * ((∫ ω, |x₀ ω| ∂μ) + (∫ ω, |y₀ ω| ∂μ) + (∫ ω, |I ω| ∂μ) + 1) +
        L * ∫ s in (0 : ℝ)..τ, |m (p s)| := by
      rw [integral_add h4_int (integrable_const _), integral_const_mul,
        integral_add h2_int (integrable_const 1), integral_add h1_int hI_int.abs,
        integral_add hx₀_int.abs hy₀_int.abs, integral_const, integral_const]
      simp
    have hnorm_int : |m (p τ)| ≤ ∫ ω, ‖(drivenSol P T m (x₀ ω) (y₀ ω) (I ω) τ).1‖ ∂μ := by
      rw [hproj, ← hfix]
      have hni := norm_integral_le_integral_norm
        (fun ω ↦ (drivenSol P T m (x₀ ω) (y₀ ω) (I ω) τ).1) (μ := μ)
      simpa only [Real.norm_eq_abs] using hni
    have hA_le : √C_T * ((∫ ω, |x₀ ω| ∂μ) + (∫ ω, |y₀ ω| ∂μ) + (∫ ω, |I ω| ∂μ) + 1) ≤ A₀ :=
      mul_le_mul_of_nonneg_left h_sum_abs (Real.sqrt_nonneg _)
    linarith
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hm_cont.continuousOn hL_nn hm_gr
  refine (ContinuousMap.norm_le m (by positivity)).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs]
  have hproj : p t.1 = t := Set.projIcc_of_mem hT.le t.2
  have hg := hgr t.1 t.2
  rw [sub_zero, hproj] at hg
  have hexp : Real.exp (L * t.1) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hL_nn)
  exact hg.trans (mul_le_mul_of_nonneg_left hexp hA₀_nn)

end Papers.arxiv_2603_12878
