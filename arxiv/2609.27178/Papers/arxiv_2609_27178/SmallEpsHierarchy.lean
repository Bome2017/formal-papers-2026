module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27178.SmallEpsCavity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Small-ε Threshold Hierarchy and Infinite-Volume Threshold Crossings

Small-deformation (`ε → 0⁺`) threshold crossings (`ε_n → 0⁺` supporting bounded odd non-`L²`
threshold solutions and Dirichlet eigenvalue crossings `λ_m(W_ε; -L, L) = 1`)
(`main.tex`, `arXiv:2609.27178v1`, Section 4.4) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Odd Threshold-Crossing Sequence and Dirichlet Eigenvalue Crossings -/

private lemma isCaratheodorySLSolOn_of_contDiff {eps lam a b : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) (hode : ∀ x, deriv (deriv y) x = (hessianPotential eps x - lam) * y x) :
    ODE.IsCaratheodorySLSolOn (hessianPotential eps) lam a b y (deriv y) := by
  rw [ODE.isCaratheodorySLSolOn_iff_contDiffOn_two hab
    (contDiff_hessianPotential eps).continuous.continuousOn]
  exact ⟨hy.contDiffOn, fun x hx ↦ ((hy.differentiable (by norm_num) x).hasDerivAt
      |>.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab x hx),
    fun x hx ↦ by rw [((hy.differentiable_deriv_two x).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab x hx), hode x]⟩

private lemma continuous_hessianPotential_pair :
    Continuous (fun p : ℝ × ℝ ↦ hessianPotential p.1 p.2) := by
  have hchi : Continuous (fun p : ℝ × ℝ ↦ dimlessKink p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ dimlessKink p.1 p.2) = fun p ↦ p.1 * Real.sinh (p.2 / 2) /
        Real.sqrt (1 + p.1 ^ 2 * Real.cosh (p.2 / 2) ^ 2) from funext fun p ↦ dimlessKink_def _ _]
    exact Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun _ ↦ by positivity
  rw [show (fun p : ℝ × ℝ ↦ hessianPotential p.1 p.2) = fun p ↦
      1 - 3 * (1 - dimlessKink p.1 p.2 ^ 2) *
        (1 + 2 * p.1 ^ 2 + 5 * dimlessKink p.1 p.2 ^ 2) / (4 * (1 + p.1 ^ 2)) from
    funext fun p ↦ by rw [hessianPotential_def, localizedWell_def]]
  exact continuous_const.sub (Continuous.div ((continuous_const.mul (continuous_const.sub
    (hchi.pow 2))).mul ((continuous_const.add (continuous_const.mul (continuous_fst.pow 2))).add
      (continuous_const.mul (hchi.pow 2)))) (by fun_prop) fun _ ↦ by positivity)

private lemma exists_nhds_abs_hessianPotential_sub_lt {eps₀ a b : ℝ} (heps₀ : 0 < eps₀)
    {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ eps, |eps - eps₀| < η → ∀ t ∈ Icc a b,
      |hessianPotential eps t - hessianPotential eps₀ t| < r := by
  have hunif := ((isCompact_Icc (a := eps₀ / 2) (b := 2 * eps₀)).prod
    (isCompact_Icc (a := a) (b := b))).uniformContinuousOn_of_continuous
      continuous_hessianPotential_pair.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hunif r hr
  refine ⟨min δ (eps₀ / 2), lt_min hδ (half_pos heps₀), fun eps heps t ht ↦ ?_⟩
  have he_mem : eps ∈ Icc (eps₀ / 2) (2 * eps₀) := by
    have := abs_lt.mp (heps.trans_le (min_le_right _ _)); constructor <;> linarith
  simpa only [Real.dist_eq] using h (eps, t) ⟨he_mem, ht⟩ (eps₀, t)
    ⟨⟨by linarith, by linarith⟩, ht⟩ (by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using heps.trans_le (min_le_left _ _), hδ⟩)

private lemma oddMode_cd {eps : ℝ} (heps : 0 < eps) (σ : ℝ) :
    ContDiff ℝ 2 (oddBoundMode 1 (1 / Real.sqrt 2) eps σ) :=
  (contDiff_oddBoundMode 1 (1 / Real.sqrt 2) heps.ne' σ).of_le (by simp)

private lemma oddMode_ode {eps : ℝ} (heps : 0 < eps) (σ x : ℝ) :
    deriv (deriv (oddBoundMode 1 (1 / Real.sqrt 2) eps σ)) x =
      (hessianPotential eps x - (1 - σ ^ 2)) * oddBoundMode 1 (1 / Real.sqrt 2) eps σ x := by
  have h := deriv_deriv_oddBoundMode_sub zero_lt_one (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)
    heps σ x
  rw [vacuumMass_unit, dimLocalizedWell_unit, one_mul] at h; rw [h, hessianPotential_def]; ring

private lemma yo_ode {eps : ℝ} (heps : 0 < eps) (x : ℝ) :
    deriv (deriv (oddBoundMode 1 (1 / Real.sqrt 2) eps 0)) x +
      localizedWell eps x * oddBoundMode 1 (1 / Real.sqrt 2) eps 0 x = 0 := by
  have h := oddMode_ode heps 0 x; rw [hessianPotential_def] at h; linarith

private lemma oddMode_eq_slFundamentalS {eps b : ℝ} (heps : 0 < eps) (hb : 0 < b) (σ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    oddBoundMode 1 (1 / Real.sqrt 2) eps σ t =
        ODE.slFundamentalS (hessianPotential eps) (1 - σ ^ 2) 0 b t ∧
      deriv (oddBoundMode 1 (1 / Real.sqrt 2) eps σ) t =
        ODE.slFundamentalSDeriv (hessianPotential eps) (1 - σ ^ 2) 0 b t := by
  have h := ODE.eqOn_of_isCaratheodorySLSolOn
    (isCaratheodorySLSolOn_of_contDiff hb (oddMode_cd heps σ) (oddMode_ode heps σ))
    (ODE.isCaratheodorySLSolOn_slFundamentalS hb.le
      (integrableOn_hessianPotential eps 0 b) (1 - σ ^ 2))
    (left_mem_Icc.mpr hb.le) (by rw [oddBoundMode_zero, ODE.slFundamentalS_initial])
    (by rw [deriv_oddBoundMode_zero zero_lt_one (by positivity) eps σ,
      ODE.slFundamentalSDeriv_initial])
  exact ⟨h.1 ht, h.2 ht⟩

private lemma oddZeroMode_eq_slFundamentalS {eps b : ℝ} (heps : 0 < eps) (hb : 0 < b)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    oddBoundMode 1 (1 / Real.sqrt 2) eps 0 t =
        ODE.slFundamentalS (hessianPotential eps) 1 0 b t ∧
      deriv (oddBoundMode 1 (1 / Real.sqrt 2) eps 0) t =
        ODE.slFundamentalSDeriv (hessianPotential eps) 1 0 b t := by
  simpa [sub_zero] using oddMode_eq_slFundamentalS heps hb 0 ht

private lemma localizedWell_le_exp_of_Icc {δ M eps x : ℝ} (hδ : 0 < δ) (heps : eps ∈ Icc δ M)
    (hx : 0 ≤ x) : localizedWell eps x ≤ 6 * (3 + M ^ 2) / δ ^ 2 * Real.exp (-x) := by
  refine (localizedWell_le_exp (hδ.trans_le heps.1) x).trans ?_; rw [abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
    (by nlinarith [heps.2, hδ.trans_le heps.1]) (by positivity)
    (pow_le_pow_left₀ hδ.le heps.1 2)) (Real.exp_pos _).le

private lemma oddZeroMode_unif_bound {δ M : ℝ} (hδ : 0 < δ) (_hδM : δ ≤ M) :
    ∃ K > 0, ∀ eps ∈ Icc δ M, ∀ t ≥ 0,
      |oddBoundMode 1 (1 / Real.sqrt 2) eps 0 t| ≤ K * Real.exp (t / 2) := by
  let C : ℝ := 6 * (3 + M ^ 2) / δ ^ 2
  refine ⟨Real.exp (C / 2), Real.exp_pos _, fun eps heps t ht ↦ ?_⟩
  have heps_pos : 0 < eps := hδ.trans_le heps.1
  let yo := oddBoundMode 1 (1 / Real.sqrt 2) eps 0
  let N : ℝ → ℝ := fun x ↦ yo x ^ 2 + deriv yo x ^ 2
  let Φ : ℝ → ℝ := fun x ↦ x + C * (1 - Real.exp (-x))
  have hN_c : Continuous N := ((oddMode_cd heps_pos 0).continuous.pow 2).add
    (((contDiff_infty_iff_deriv.mp (contDiff_oddBoundMode 1 _ heps_pos.ne' 0)).2.continuous).pow
      2)
  have hΦ_d : ∀ x, HasDerivAt Φ (1 + C * Real.exp (-x)) x := fun x ↦
    ((hasDerivAt_id' x).add (((hasDerivAt_id' x).fun_neg.exp.const_sub 1).const_mul
      C)).congr_deriv (by ring)
  have hN_d : ∀ x, HasDerivAt N (2 * yo x * deriv yo x * (1 - localizedWell eps x)) x :=
    fun x ↦ by
      refine ((((oddMode_cd heps_pos 0).differentiable (by norm_num) x).hasDerivAt.fun_pow
        2).fun_add (((oddMode_cd heps_pos 0).differentiable_deriv_two x).hasDerivAt.fun_pow
          2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      linear_combination 2 * deriv yo x * yo_ode heps_pos x
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
    (f' := fun x ↦ Real.exp (-Φ x) *
      (2 * yo x * deriv yo x * (1 - localizedWell eps x) - (1 + C * Real.exp (-x)) * N x))
    ((Real.continuous_exp.comp (by fun_prop : Continuous Φ).neg).continuousOn.mul
      hN_c.continuousOn)
    (fun x _ ↦ (((hΦ_d x).fun_neg.exp.fun_mul (hN_d x)).congr_deriv (by ring)).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact hx.le
      have h1 : |1 - localizedWell eps x| ≤ 1 + C * Real.exp (-x) := abs_le.mpr
        ⟨by linarith [localizedWell_le_exp_of_Icc hδ heps hx0],
         by linarith [localizedWell_nonneg eps x,
           mul_nonneg (by positivity : 0 ≤ C) (Real.exp_pos (-x)).le]⟩
      have h2 : |2 * yo x * deriv yo x| ≤ N x := by
        dsimp only [N]; rw [abs_mul, abs_mul, abs_two, ← sq_abs (yo x), ← sq_abs (deriv yo x)]
        nlinarith [sq_nonneg (|yo x| - |deriv yo x|)]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr
        ((le_abs_self _).trans ?_))
      rw [abs_mul, mul_comm (1 + C * Real.exp (-x)) (N x)]
      exact mul_le_mul h2 h1 (abs_nonneg _) (by dsimp [N]; positivity))
    (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  change Real.exp (-Φ t) * N t ≤ Real.exp (-Φ 0) * N 0 at hanti
  have hN0 : N 0 = 1 := by
    dsimp only [N, yo]
    rw [oddBoundMode_zero, deriv_oddBoundMode_zero zero_lt_one (by positivity)]
    norm_num
  rw [show Φ 0 = 0 by dsimp [Φ]; simp, neg_zero, Real.exp_zero, hN0, mul_one] at hanti
  have hN_bd : N t ≤ Real.exp C * Real.exp t := by
    have hm := mul_le_mul_of_nonneg_left hanti (Real.exp_pos (Φ t)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hm
    exact hm.trans ((Real.exp_le_exp.mpr (by
      dsimp only [Φ]; nlinarith [Real.exp_pos (-t), show 0 ≤ C by positivity])).trans_eq
      (Real.exp_add C t))
  have hsq : yo t ^ 2 ≤ (Real.exp (C / 2) * Real.exp (t / 2)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, show (2 : ℕ) * (C / 2) = C by
      push_cast; ring, show (2 : ℕ) * (t / 2) = t by push_cast; ring]
    exact (le_add_of_nonneg_right (sq_nonneg (deriv yo t))).trans hN_bd
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

private lemma integral_one_add_abs_hessianPotential_sub_one_le {eps b : ℝ} (hb : 0 ≤ b) :
    ∫ t in Icc 0 b, (1 + |1 - hessianPotential eps t|) ≤ (1 + 9 / 2) * b := by
  have hc1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 b) :=
    integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)
  have hc2 : IntegrableOn (fun t ↦ |1 - hessianPotential eps t|) (Icc 0 b) :=
    ((continuous_const.sub (contDiff_hessianPotential eps).continuous).abs).continuousOn
      |>.integrableOn_Icc
  have h2 : ∫ t in Icc 0 b, |1 - hessianPotential eps t| ≤ 9 / 2 * b := by
    refine (setIntegral_mono_on hc2
      (integrableOn_const (C := (9 / 2 : ℝ)) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
      fun t _ ↦ ?_).trans_eq
      (by rw [setIntegral_const, Real.volume_real_Icc_of_le hb, sub_zero, smul_eq_mul]; ring)
    rw [hessianPotential_def, show 1 - (1 - localizedWell eps t) = localizedWell eps t by ring,
      abs_of_nonneg (localizedWell_nonneg eps t)]
    exact localizedWell_le_nine_halves eps t
  rw [integral_add hc1 hc2, setIntegral_const, Real.volume_real_Icc_of_le hb, sub_zero,
    smul_eq_mul, mul_one]; linarith

private lemma mul_div_lt_of_nonneg {a r E : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hE : 0 < E) :
    a * (r / (a * E + 1)) * E < r := by
  rw [show a * (r / (a * E + 1)) * E = r * (a * E) / (a * E + 1) by ring,
    div_lt_iff₀ (by positivity)]; nlinarith

private lemma oddZeroMode_continuousOn_eps {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun eps ↦ oddBoundMode 1 (1 / Real.sqrt 2) eps 0 t) (Ioi 0) :=
  fun eps₀ (heps₀ : 0 < eps₀) ↦ by
    let yo := fun eps ↦ oddBoundMode 1 (1 / Real.sqrt 2) eps 0
    let b := max t 1; have hb : 0 < b := lt_max_of_lt_right zero_lt_one
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn
      (oddMode_cd heps₀ 0).continuous.continuousOn
    have hM₀' : ∀ s ∈ Icc 0 b, |yo eps₀ s| ≤ M₀ := fun s hs ↦ by
      simpa only [Real.norm_eq_abs] using hM₀ s hs
    have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (yo eps₀ 0)).trans (hM₀' 0 ⟨le_rfl, hb.le⟩)
    let E := Real.exp ((1 + 9 / 2) * b)
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun r hr ↦ ?_)
    obtain ⟨η, hη, hW⟩ := exists_nhds_abs_hessianPotential_sub_lt (a := 0) (b := b) heps₀
      (r := r / (b * (M₀ + 1) * E + 1)) (by positivity)
    refine ⟨min η (eps₀ / 2), lt_min hη (half_pos heps₀), fun {eps} hdist ↦ ?_⟩
    have heps_pos : 0 < eps := by linarith [abs_lt.mp (hdist.trans_le (min_le_right _ _))]
    have hbd := ODE.norm_slIVPSol_sub_le (integrableOn_hessianPotential eps 0 b)
      (integrableOn_hessianPotential eps₀ 0 b) (lam₁ := 1) (lam₂ := 1) (y₁ := 0) (v₁ := 1)
      (y₂ := 0) (v₂ := 1) ⟨ht, le_max_left _ _⟩
    rw [← ODE.slFundamentalS_def, ← ODE.slFundamentalS_def, ← ODE.slFundamentalSDeriv_def,
      ← ODE.slFundamentalSDeriv_def,
      ← (oddZeroMode_eq_slFundamentalS heps_pos hb ⟨ht, le_max_left _ _⟩).1,
      ← (oddZeroMode_eq_slFundamentalS heps₀ hb ⟨ht, le_max_left _ _⟩).1,
      ← (oddZeroMode_eq_slFundamentalS heps_pos hb ⟨ht, le_max_left _ _⟩).2,
      ← (oddZeroMode_eq_slFundamentalS heps₀ hb ⟨ht, le_max_left _ _⟩).2] at hbd
    simp only [sub_self, norm_zero, zero_add] at hbd
    have hS₀_c := (ODE.isCaratheodorySLSolOn_slFundamentalS hb.le
      (integrableOn_hessianPotential eps₀ 0 b) 1).2.2.1
    have hint_le : ∫ s in (0 : ℝ)..b, ‖(hessianPotential eps s - 1) -
        (hessianPotential eps₀ s - 1)‖ * ‖ODE.slFundamentalS (hessianPotential eps₀) 1 0 b s‖ ≤
        b * (M₀ + 1) * (r / (b * (M₀ + 1) * E + 1)) := by
      have hc_int : ContinuousOn (fun s ↦ ‖(hessianPotential eps s - 1) -
          (hessianPotential eps₀ s - 1)‖ * ‖ODE.slFundamentalS (hessianPotential eps₀) 1 0 b s‖)
          (Icc 0 b) := (((contDiff_hessianPotential eps).continuous.sub continuous_const).sub
        ((contDiff_hessianPotential eps₀).continuous.sub continuous_const)).continuousOn.norm.mul
        hS₀_c.norm
      refine (intervalIntegral.integral_mono_on hb.le (hc_int.intervalIntegrable_of_Icc hb.le)
        (intervalIntegrable_const (c := (M₀ + 1) * (r / (b * (M₀ + 1) * E + 1))))
        fun s hs ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring)
      rw [show (hessianPotential eps s - 1) - (hessianPotential eps₀ s - 1) =
        hessianPotential eps s - hessianPotential eps₀ s by ring, Real.norm_eq_abs,
        Real.norm_eq_abs, ← (oddZeroMode_eq_slFundamentalS heps₀ hb hs).1]
      exact (mul_le_mul (hW eps (by simpa [Real.dist_eq] using hdist.trans_le (min_le_left _ _))
        s hs).le ((hM₀' s hs).trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)
        (by positivity)).trans_eq (mul_comm _ _)
    have hexp_le : ∫ s in (0 : ℝ)..b, (1 + ‖hessianPotential eps s - 1‖) ≤ (1 + 9 / 2) * b := by
      rw [intervalIntegral.integral_of_le hb.le, ← integral_Icc_eq_integral_Ioc]
      exact (le_of_eq (setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm])).trans
        (integral_one_add_abs_hessianPotential_sub_one_le hb.le)
    rw [Real.dist_eq]
    exact ((le_add_of_nonneg_right (norm_nonneg _) |>.trans hbd).trans (mul_le_mul hint_le
      (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity))).trans_lt
      (mul_div_lt_of_nonneg (a := b * (M₀ + 1)) (E := E) (by positivity) hr (Real.exp_pos _))

private lemma continuousOn_slPruferPhase_eps {L : ℝ} (hL : 0 < L) :
    ContinuousOn (fun eps ↦ ODE.slPruferPhase (hessianPotential eps) 1 0 L L) (Ioi 0) :=
  fun eps₀ (heps₀ : 0 < eps₀) ↦ by
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun r hr ↦ ?_)
    let E := Real.exp ((1 + 9 / 2) * L)
    obtain ⟨η, hη, hW⟩ := exists_nhds_abs_hessianPotential_sub_lt (a := 0) (b := L) heps₀
      (r := r / (L * E + 1)) (by positivity)
    refine ⟨η, hη, fun {eps} hdist ↦ ?_⟩
    have hbd := ODE.abs_slPruferPhase_sub_le (integrableOn_hessianPotential eps 0 L)
      (integrableOn_hessianPotential eps₀ 0 L) (lam₁ := 1) (lam₂ := 1) ⟨hL.le, le_rfl⟩
    rw [sub_self, abs_zero, mul_zero, zero_add] at hbd
    have hint : ∫ t in Icc 0 L, |hessianPotential eps t - hessianPotential eps₀ t| ≤
        L * (r / (L * E + 1)) := by
      have hc : Continuous (fun t ↦ |hessianPotential eps t - hessianPotential eps₀ t|) :=
        ((contDiff_hessianPotential eps).continuous.sub
          (contDiff_hessianPotential eps₀).continuous).abs
      refine (setIntegral_mono_on hc.continuousOn.integrableOn_Icc
        (integrableOn_const (C := r / (L * E + 1)) (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc fun t ht ↦
          (hW eps (by simpa [Real.dist_eq] using hdist) t ht).le).trans_eq ?_
      rw [setIntegral_const, Real.volume_real_Icc_of_le hL.le, sub_zero, smul_eq_mul]
    rw [Real.dist_eq]
    exact (hbd.trans (mul_le_mul hint (Real.exp_le_exp.mpr
      (integral_one_add_abs_hessianPotential_sub_one_le hL.le)) (Real.exp_pos _).le
      (by positivity))).trans_lt (mul_div_lt_of_nonneg hL.le hr (Real.exp_pos _))

private noncomputable def oddZeroModeSlope (eps : ℝ) : ℝ :=
  1 - ∫ x in Ioi 0, localizedWell eps x * oddBoundMode 1 (1 / Real.sqrt 2) eps 0 x

private lemma abs_localizedWell_mul_yo_le {δ M K eps x : ℝ} (hδ : 0 < δ) (heps : eps ∈ Icc δ M)
    (hx : 0 ≤ x) (hK : |oddBoundMode 1 (1 / Real.sqrt 2) eps 0 x| ≤ K * Real.exp (x / 2)) :
    ‖localizedWell eps x * oddBoundMode 1 (1 / Real.sqrt 2) eps 0 x‖ ≤
      6 * (3 + M ^ 2) / δ ^ 2 * K * Real.exp (-(1 / 2 : ℝ) * x) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (localizedWell_nonneg eps x)]
  exact (mul_le_mul (localizedWell_le_exp_of_Icc hδ heps hx) hK (abs_nonneg _)
    (by positivity)).trans_eq (by
      rw [show -(1 / 2 : ℝ) * x = -x + x / 2 by ring, Real.exp_add]; ring)

private lemma oddZeroModeSlope_lim {eps : ℝ} (heps : 0 < eps) :
    Tendsto (deriv (oddBoundMode 1 (1 / Real.sqrt 2) eps 0)) atTop
      (𝓝 (oddZeroModeSlope eps)) := by
  obtain ⟨s, hs, _⟩ := ODE.existsUnique_zero_energy_slope (contDiff_localizedWell eps).continuous
    (localizedWell_first_moment_Ici heps) (oddMode_cd heps 0) (yo_ode heps)
  obtain ⟨K, _, hK⟩ := oddZeroMode_unif_bound heps le_rfl
  have hint : IntegrableOn
      (fun x ↦ -(localizedWell eps x * oddBoundMode 1 (1 / Real.sqrt 2) eps 0 x)) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul
      (6 * (3 + eps ^ 2) / eps ^ 2 * K)).mono' (((contDiff_localizedWell eps).continuous.mul
        (oddMode_cd heps 0).continuous).neg.aestronglyMeasurable.mono_measure
          Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    simpa only [norm_neg] using abs_localizedWell_mul_yo_le heps ⟨le_rfl, le_rfl⟩ hx.le
      (hK eps ⟨le_rfl, le_rfl⟩ x hx.le)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ ((oddMode_cd heps
    0).differentiable_deriv_two x).hasDerivAt.congr_deriv (by linarith [yo_ode heps x])) hint hs
  rw [deriv_oddBoundMode_zero zero_lt_one (by positivity) eps 0, integral_neg] at hftc
  rwa [show oddZeroModeSlope eps = s by dsimp [oddZeroModeSlope]; linarith]

private lemma oddZeroModeSlope_continuousOn : ContinuousOn oddZeroModeSlope (Ioi 0) :=
  fun eps₀ (heps₀ : 0 < eps₀) ↦ by
    obtain ⟨K, _, hK⟩ := oddZeroMode_unif_bound (half_pos heps₀)
      (by linarith : eps₀ / 2 ≤ eps₀ + 1)
    let C := 6 * (3 + (eps₀ + 1) ^ 2) / (eps₀ / 2) ^ 2 * K
    have hint_lim : Tendsto
        (fun eps ↦ ∫ x in Ioi 0, localizedWell eps x * oddBoundMode 1 (1 / Real.sqrt 2) eps 0 x)
        (𝓝 eps₀)
        (𝓝 (∫ x in Ioi 0, localizedWell eps₀ x * oddBoundMode 1 (1 / Real.sqrt 2) eps₀ 0 x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝 eps₀)
        (bound := fun x ↦ C * Real.exp (-(1 / 2 : ℝ) * x)) ?_ ?_
        ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul C) ?_
      · filter_upwards [isOpen_Ioi.mem_nhds heps₀] with eps heps_pos
        exact ((contDiff_localizedWell eps).continuous.mul
          (oddMode_cd heps_pos 0).continuous).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self
      · filter_upwards [Icc_mem_nhds (by linarith : eps₀ / 2 < eps₀)
          (by linarith : eps₀ < eps₀ + 1)] with eps heps
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
        exact abs_localizedWell_mul_yo_le (half_pos heps₀) heps hx.le (hK eps heps x hx.le)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
        have hloc_c : Continuous (fun e ↦ localizedWell e x) := by
          rw [show (fun e ↦ localizedWell e x) = fun e ↦ 1 - hessianPotential e x from
            funext fun e ↦ by rw [hessianPotential_def]; ring]
          exact continuous_const.sub (continuous_hessianPotential_pair.comp
            (continuous_id.prodMk continuous_const))
        exact hloc_c.continuousAt.tendsto.mul ((oddZeroMode_continuousOn_eps hx.le).continuousAt
          (isOpen_Ioi.mem_nhds heps₀)).tendsto
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hint_lim).mono_left nhdsWithin_le_nhds

private lemma oddZeroModeSlope_sign {eps L : ℝ} {k : ℕ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hL : subkinkCenter eps + 6 ≤ L)
    (hΘk : ODE.slPruferPhase (hessianPotential eps) 1 0 L L = (k : ℝ) * Real.pi) :
    (Even k → 0 < oddZeroModeSlope eps) ∧ (Odd k → oddZeroModeSlope eps < 0) := by
  let yo := oddBoundMode 1 (1 / Real.sqrt 2) eps 0
  have hX0_nn := subkinkCenter_nonneg heps (by linarith); have hL_pos : 0 < L := by linarith
  obtain ⟨_, y₀, hy₀_cd, hy₀_ode, hy₀_slope, hy₀_lim, hy₀_ge⟩ :=
    exists_threshold_tail_pos_sol heps heps1
  obtain ⟨_, hy₀'_bd, _⟩ := tail_integral_rep heps heps1 hy₀_cd hy₀_ode hy₀_slope hy₀_lim
  obtain ⟨K, _, hK⟩ := oddZeroMode_unif_bound heps le_rfl
  have hW_const : ∀ x, TauCeti.scalarWronskian y₀ (deriv y₀) yo (deriv yo) x =
      TauCeti.scalarWronskian y₀ (deriv y₀) yo (deriv yo) L := fun x ↦
    TauCeti.scalarWronskian_eq_of_hasDerivAt (q := fun t ↦ -localizedWell eps t)
      (fun t ↦ ((oddMode_cd heps 0).differentiable (by norm_num) t).hasDerivAt)
      (fun t ↦ ((oddMode_cd heps 0).differentiable_deriv_two t).hasDerivAt.congr_deriv
        (by have := yo_ode heps t; change _ = -localizedWell eps t * _; linarith))
      (fun t ↦ (hy₀_cd.differentiable (by norm_num) t).hasDerivAt)
      (fun t ↦ (hy₀_cd.differentiable_deriv_two t).hasDerivAt.congr_deriv
        (by have := hy₀_ode t; linarith)) x L
  have hprod0 : Tendsto (fun x ↦ deriv y₀ x * yo x) atTop (𝓝 0) := by
    let L_out := subkinkCenter eps + 6; set S₀ := ⨆ s : Ici L_out, |y₀ s.1|
    let C₁ := 6 * Real.exp (-6) * S₀ * Real.exp L_out * K
    refine squeeze_zero_norm' (a := fun x ↦ C₁ * Real.exp (-x / 2)) ?_ (by
      simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)))).const_mul C₁).congr
        fun x ↦ by dsimp; rw [show -(1 / 2 * x) = -x / 2 by ring])
    filter_upwards [eventually_ge_atTop (max L_out 0)] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    calc |deriv y₀ x| * |yo x| ≤
          (6 * Real.exp (-6) * S₀ * Real.exp (-(x - L_out))) * (K * Real.exp (x / 2)) :=
        mul_le_mul (hy₀'_bd x ((le_max_left _ _).trans hx))
          (hK eps ⟨le_rfl, le_rfl⟩ x ((le_max_right _ _).trans hx)) (abs_nonneg _) (by positivity)
      _ = C₁ * (Real.exp (-x) * Real.exp (x / 2)) := by
        rw [show -(x - L_out) = L_out + -x by ring, Real.exp_add]; dsimp [C₁]; ring
      _ = C₁ * Real.exp (-x / 2) := by rw [← Real.exp_add, show -x + x / 2 = -x / 2 by ring]
  have hW_eq := tendsto_nhds_unique (tendsto_const_nhds.congr fun x ↦ (hW_const x).symm) (by
    simpa only [TauCeti.scalarWronskian_def, one_mul, sub_zero] using
      (hy₀_lim.mul (oddZeroModeSlope_lim heps)).sub hprod0 :
    Tendsto (fun x ↦ TauCeti.scalarWronskian y₀ (deriv y₀) yo (deriv yo) x)
      atTop (𝓝 (oddZeroModeSlope eps)))
  have hq := integrableOn_hessianPotential eps 0 L
  have hyo_L : yo L = 0 := by
    dsimp only [yo]
    rw [(oddZeroMode_eq_slFundamentalS heps hL_pos ⟨hL_pos.le, le_rfl⟩).1,
      ODE.slFundamentalS_eq_mul_sin_slPruferPhase hL_pos.le hq ⟨hL_pos.le, le_rfl⟩,
      hΘk, Real.sin_nat_mul_pi, mul_zero]
  have hs_eq : oddZeroModeSlope eps =
      y₀ L * ODE.slPruferAmp (hessianPotential eps) 1 0 L L * (-1) ^ k := by
    have hyo'_L : deriv yo L =
        ODE.slPruferAmp (hessianPotential eps) 1 0 L L * (-1 : ℝ) ^ k := by
      dsimp only [yo]
      rw [(oddZeroMode_eq_slFundamentalS heps hL_pos ⟨hL_pos.le, le_rfl⟩).2,
        ODE.slFundamentalSDeriv_eq_mul_cos_slPruferPhase hL_pos.le hq ⟨hL_pos.le, le_rfl⟩,
        hΘk, Real.cos_nat_mul_pi]
    rw [← hW_eq, TauCeti.scalarWronskian_apply, hyo_L, mul_zero, sub_zero, hyo'_L]; ring
  have hpos := mul_pos (by linarith [hy₀_ge L hL] : 0 < y₀ L)
    (ODE.slPruferAmp_pos (hessianPotential eps) 1 0 L L)
  exact ⟨fun hk ↦ by rw [hs_eq, hk.neg_one_pow, mul_one]; exact hpos,
    fun hk ↦ by rw [hs_eq, hk.neg_one_pow, mul_neg_one]; linarith⟩

/-- Existence of a strictly decreasing sequence `ε_n → 0⁺` of odd continuum-threshold
crossings (`0 < ε_n ≤ 1`), each supporting a globally bounded, odd, `C²` non-`L²(ℝ)` threshold
eigenmode `y'' + u_{ε_n} y = 0` (`eq:threshold-geometric`). -/
theorem exists_thresholdCrossing_seq :
    ∃ ε : ℕ → ℝ, StrictAnti ε ∧ (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
      Tendsto ε atTop (𝓝[>] 0) ∧
      ∀ n, ∃ y : ℝ → ℝ, ContDiff ℝ 2 y ∧ (∃ x, y x ≠ 0) ∧
        (∀ x, y (-x) = -y x) ∧
        (∀ x, deriv (deriv y) x + localizedWell (ε n) x * y x = 0) ∧
        BddAbove (range fun x ↦ |y x|) ∧ ¬MemLp y 2 volume := by
  have hexists_root : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∃ eps ∈ Ioo 0 δ, oddZeroModeSlope eps = 0 :=
    fun {δ} hδ hδ1 ↦ by
      let L₀ := subkinkCenter δ + 6; let Θδ := ODE.slPruferPhase (hessianPotential δ) 1 0 L₀ L₀
      let k : ℕ := 2 * (⌈(Θδ + 2 * Real.pi) / Real.pi⌉₊ + 1)
      have hk_even : Even k := ⟨⌈(Θδ + 2 * Real.pi) / Real.pi⌉₊ + 1, by dsimp [k]; ring⟩
      have hΘδ_le : Θδ + 2 * Real.pi ≤ (k : ℝ) * Real.pi := by
        have h1 := (div_le_iff₀ Real.pi_pos).mp (Nat.le_ceil ((Θδ + 2 * Real.pi) / Real.pi))
        have h3 : (⌈(Θδ + 2 * Real.pi) / Real.pi⌉₊ : ℝ) ≤ (k : ℝ) := by
          norm_cast; dsimp [k]; omega
        nlinarith [Real.pi_pos]
      obtain ⟨eps₂, hlim2, heps₂⟩ :=
        (((tendsto_subkinkCenter_nhdsGT_zero.const_mul_atTop (r := cavityMaxWavenumber)
          (by rw [cavityMaxWavenumber_def]; positivity)).eventually_ge_atTop
            (((k + 1 : ℕ) : ℝ) * Real.pi + 170)).and (Ioo_mem_nhdsGT hδ)).exists
      let L := subkinkCenter eps₂ + 6
      have hX0_mono : ∀ {eps}, eps ∈ Icc eps₂ δ → subkinkCenter eps + 6 ≤ L := fun {eps} heps ↦ by
        dsimp [L]; rw [subkinkCenter_def, subkinkCenter_def]
        exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos zero_lt_two
          (heps₂.1.trans_le heps.1)) (div_le_div_of_nonneg_left zero_le_two heps₂.1 heps.1))
          zero_le_two) le_rfl
      have hL₀_le : L₀ ≤ L := hX0_mono ⟨heps₂.2.le, le_rfl⟩
      have hX0_δ := subkinkCenter_nonneg hδ (by linarith)
      have hL_pos : 0 < L := by dsimp [L₀] at hL₀_le; linarith
      let θ : ℝ → ℝ := fun eps ↦ ODE.slPruferPhase (hessianPotential eps) 1 0 L L
      have hθδ_le : θ δ ≤ (k : ℝ) * Real.pi := by
        have heq : ODE.slPruferPhase (hessianPotential δ) 1 0 L L₀ = Θδ :=
          ((ODE.slPruferPhase_and_amp_eq_of_le (by dsimp [L₀]; linarith) hL₀_le
            (integrableOn_hessianPotential δ 0 L)).1 ⟨by dsimp [L₀]; linarith, le_rfl⟩).symm
        have htail := pruferPhase_tail_sub_lt_two_pi_right hδ hδ1 (a := 0) (b := L) (c := L₀)
          (d := L) (by dsimp [L₀]; linarith) hL₀_le le_rfl (by dsimp [L₀]; linarith)
        change θ δ - ODE.slPruferPhase (hessianPotential δ) 1 0 L L₀ < 2 * Real.pi at htail
        linarith
      have hθ2_ge : ((k + 1 : ℕ) : ℝ) * Real.pi ≤ θ eps₂ := by
        linarith [abs_le.mp (slPruferPhase_half_sub_cavity heps₂.1 (heps₂.2.le.trans hδ1)
          (L := L) (by dsimp [L]; linarith)), hlim2]
      have hk_le_k1 : (k : ℝ) * Real.pi ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; linarith [Real.pi_pos]
      have hθ_cont : ContinuousOn θ (Icc eps₂ δ) :=
        (continuousOn_slPruferPhase_eps hL_pos).mono fun _ hx ↦ heps₂.1.trans_le hx.1
      obtain ⟨eps_even, he_mem, hΘ_even⟩ := intermediate_value_Icc' heps₂.2.le hθ_cont
        ⟨hθδ_le, hk_le_k1.trans hθ2_ge⟩
      obtain ⟨eps_odd, ho_mem, hΘ_odd⟩ := intermediate_value_Icc' heps₂.2.le hθ_cont
        ⟨hθδ_le.trans hk_le_k1, hθ2_ge⟩
      have hs_even : 0 < oddZeroModeSlope eps_even := (oddZeroModeSlope_sign
        (heps₂.1.trans_le he_mem.1) (he_mem.2.trans hδ1) (hX0_mono he_mem) hΘ_even).1 hk_even
      have hs_odd : oddZeroModeSlope eps_odd < 0 := (oddZeroModeSlope_sign
        (heps₂.1.trans_le ho_mem.1) (ho_mem.2.trans hδ1) (hX0_mono ho_mem) hΘ_odd).2
        (hk_even.add_odd odd_one)
      rcases lt_or_gt_of_ne (fun h ↦ by linarith [h ▸ hs_even] : eps_even ≠ eps_odd) with
          hlt | hlt
      · obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' hlt.le (oddZeroModeSlope_continuousOn.mono
          fun _ hx ↦ (heps₂.1.trans_le he_mem.1).trans_le hx.1) ⟨hs_odd.le, hs_even.le⟩
        exact ⟨r, ⟨(heps₂.1.trans_le he_mem.1).trans_le hr.1,
          (lt_of_le_of_ne hr.2 fun h ↦ by linarith [h ▸ hz]).trans_le ho_mem.2⟩, hz⟩
      · obtain ⟨r, hr, hz⟩ := intermediate_value_Icc hlt.le (oddZeroModeSlope_continuousOn.mono
          fun _ hx ↦ (heps₂.1.trans_le ho_mem.1).trans_le hx.1) ⟨hs_odd.le, hs_even.le⟩
        exact ⟨r, ⟨(heps₂.1.trans_le ho_mem.1).trans_le hr.1,
          (lt_of_le_of_ne hr.2 fun h ↦ by linarith [h ▸ hz]).trans_le he_mem.2⟩, hz⟩
  let step : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → {e : ℝ // 0 < e ∧ e < δ ∧ oddZeroModeSlope e = 0} :=
    fun δ hδ hδ1 ↦ let h := hexists_root hδ hδ1
      ⟨h.choose, h.choose_spec.1.1, h.choose_spec.1.2, h.choose_spec.2⟩
  let seq : ℕ → {e : ℝ // 0 < e ∧ e ≤ 1 ∧ oddZeroModeSlope e = 0} :=
    Nat.rec (let s := step 1 zero_lt_one le_rfl; ⟨s.1, s.2.1, s.2.2.1.le, s.2.2.2⟩) fun n prev ↦
      let s := step (min prev.1 (1 / ((n : ℝ) + 2))) (lt_min prev.2.1 (by positivity))
        ((min_le_left _ _).trans prev.2.2.1)
      ⟨s.1, s.2.1, s.2.2.1.le.trans ((min_le_left _ _).trans prev.2.2.1), s.2.2.2⟩
  let ε : ℕ → ℝ := fun n ↦ (seq n).1
  have hε_pos : ∀ n, 0 < ε n ∧ ε n ≤ 1 := fun n ↦ ⟨(seq n).2.1, (seq n).2.2.1⟩
  have hstep_lt : ∀ n, ε (n + 1) < min (ε n) (1 / ((n : ℝ) + 2)) := fun n ↦
    (step (min (seq n).1 (1 / ((n : ℝ) + 2))) (lt_min (seq n).2.1 (by positivity))
      ((min_le_left _ _).trans (seq n).2.2.1)).2.2.1
  refine ⟨ε, strictAnti_nat_of_succ_lt fun n ↦ (hstep_lt n).trans_le (min_le_left _ _), hε_pos,
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_add_atTop_iff_nat 1).mp (squeeze_zero (fun n ↦
      (hε_pos (n + 1)).1.le) (fun n ↦ (hstep_lt n).le.trans (min_le_right _ _))
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))),
      Eventually.of_forall fun n ↦ (hε_pos n).1⟩, fun n ↦ ?_⟩
  have heps := (hε_pos n).1; let yo := oddBoundMode 1 (1 / Real.sqrt 2) (ε n) 0
  have hlim_zero : Tendsto (deriv yo) atTop (𝓝 0) := by
    have h := oddZeroModeSlope_lim heps; rwa [(seq n).2.2.2] at h
  have hbdd_pos := (ODE.bddAbove_abs_iff_tendsto_deriv_zero_energy
    (contDiff_localizedWell (ε n)).continuous (localizedWell_first_moment_Ici heps)
    (oddMode_cd heps 0) (yo_ode heps)).mpr hlim_zero
  refine ⟨yo, oddMode_cd heps 0, ?_, fun x ↦ oddBoundMode_neg 1 _ (ε n) 0 x, yo_ode heps, ?_, ?_⟩
  · by_contra! hall
    have hd := deriv_oddBoundMode_zero zero_lt_one (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0)
      (ε n) 0
    change deriv yo 0 = 1 at hd; rw [show yo = 0 from funext hall, deriv_zero] at hd
    exact zero_ne_one hd
  · obtain ⟨M, hM⟩ := hbdd_pos; refine ⟨M, ?_⟩; rintro _ ⟨x, rfl⟩
    dsimp only; rcases le_total 0 x with hx | hx
    · exact hM ⟨⟨x, hx⟩, rfl⟩
    · rw [← abs_neg, ← oddBoundMode_neg 1 _ (ε n) 0 x]; exact hM ⟨⟨-x, neg_nonneg.mpr hx⟩, rfl⟩
  · obtain ⟨L, hL_lim, _⟩ := ODE.existsUnique_zero_energy_limit_of_bddAbove
      (contDiff_localizedWell (ε n)).continuous (localizedWell_first_moment_Ici heps)
      (oddMode_cd heps 0) (yo_ode heps) hbdd_pos
    refine not_memLp_of_tendsto_ne_zero (oddMode_cd heps 0).continuous hL_lim fun hL0 ↦ ?_
    have hd0 := (eq_zero_of_tendsto_zero heps (hε_pos n).2 (oddMode_cd heps 0) (yo_ode heps)
      hlim_zero (hL0 ▸ hL_lim)).2
    have hd1 := deriv_oddBoundMode_zero zero_lt_one (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0)
      (ε n) 0
    change deriv yo 0 = 1 at hd1; linarith

/-- Existence of a Dirichlet eigenvalue crossing `λ_m(W_ε; -L, L) = 1` in any neighborhood
`(0, δ)` of `ε = 0` (`eq:threshold-geometric`). -/
theorem exists_slDirichletEigenvalue_crossing {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ eps ∈ Ioo 0 δ, ∃ L > 0, ∃ m : ℕ, 1 ≤ m ∧
      ODE.slDirichletEigenvalue (hessianPotential eps) (-L) L m = 1 := by
  obtain ⟨_, N_inf, L_stab, hL_stab, hstab⟩ := dirichletBoundCount_stabilizes hδ hδ1
  let m : ℕ := N_inf + 2; have hm : 1 ≤ m := by dsimp [m]; omega
  let L : ℝ := max L_stab (2 * (m : ℝ) * Real.pi)
  have hX0_δ := subkinkCenter_nonneg hδ (by linarith); have hL_pos : 0 < L := by positivity
  have hgt1 : 1 < ODE.slDirichletEigenvalue (hessianPotential δ) (-L) L m := by
    rw [← ODE.slPruferPhase_terminal_lt_nat_mul_pi_iff_lt_slDirichletEigenvalue
      (by linarith : -L < L) (integrableOn_hessianPotential δ (-L) L) hm]
    obtain ⟨hN_lo, _⟩ := dirichletBoundCount_bounds (eps := δ) hL_pos
    rw [hstab L (le_max_left _ _)] at hN_lo; rw [← div_lt_iff₀ Real.pi_pos]
    push_cast [m]; linarith
  obtain ⟨eps₀, hX0_ge, heps₀⟩ := ((tendsto_subkinkCenter_nhdsGT_zero.eventually_ge_atTop
    (L + 5)).and (Ioo_mem_nhdsGT (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 10)))).exists
  have heps₀_pos : 0 < eps₀ := heps₀.1
  have heps₀_lt : eps₀ < δ := heps₀.2.trans_le (min_le_left _ _)
  have heps₀_10 : eps₀ < 1 / 10 := heps₀.2.trans_le (min_le_right _ _)
  have hexp5 : 14 * (eps₀ ^ 2 + Real.exp (-5)) < 1 / 4 := by
    have he5 : Real.exp (-5) < 1 / 140 := by
      have h5 : (140 : ℝ) < Real.exp ((5 : ℕ) : ℝ) :=
        lt_trans (by norm_num) (exp_gt_two_seven_pow (n := 5) (by decide))
      rw [Real.exp_neg, one_div]; refine (inv_lt_inv₀ (Real.exp_pos 5) (by norm_num)).mpr ?_
      norm_num at h5; exact h5
    nlinarith [sq_nonneg eps₀]
  have hlt1 : ODE.slDirichletEigenvalue (hessianPotential eps₀) (-L) L m < 1 := by
    have hmono := ODE.slDirichletEigenvalue_mono_ae (by linarith : -L < L)
      (integrableOn_hessianPotential eps₀ (-L) L)
      (integrableOn_const (C := (1 / 2 : ℝ)) (hs := measure_Icc_lt_top.ne)) hm
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        have h1 := abs_hessianPotential_sub_central_le heps₀_pos (R := 5) (X := t)
          (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
        rw [smallEpsCentralPlateau_def, abs_le] at h1; linarith [h1.2])
    rw [ODE.slDirichletEigenvalue_const (by linarith : -L < L) hm (1 / 2)] at hmono
    have h2 : (m : ℝ) * Real.pi / (L - -L) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith : 0 < L - -L)]
      linarith [le_max_right L_stab (2 * (m : ℝ) * Real.pi)]
    linarith [pow_le_pow_left₀
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by linarith)) h2 2]
  have hlam_cont : ContinuousOn (fun eps ↦
      ODE.slDirichletEigenvalue (hessianPotential eps) (-L) L m) (Icc eps₀ δ) := fun eps₁ h1 ↦ by
    rw [Metric.continuousWithinAt_iff]; intro r hr
    obtain ⟨η, hη, hW⟩ := exists_nhds_abs_hessianPotential_sub_lt (a := -L) (b := L)
      (heps₀_pos.trans_le h1.1) (r := r / 2) (half_pos hr)
    refine ⟨η, hη, fun {eps} _ hdist ↦ ?_⟩
    have hq_int (c : ℝ) : IntegrableOn (fun x ↦ hessianPotential eps₁ x + c) (Icc (-L) L) :=
      ((contDiff_hessianPotential eps₁).continuous.add continuous_const).continuousOn
        |>.integrableOn_Icc
    have hup := ODE.slDirichletEigenvalue_mono_ae (by linarith : -L < L)
      (integrableOn_hessianPotential eps (-L) L) (hq_int (r / 2)) hm
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        dsimp only
        linarith [(abs_le.mp (hW eps (by simpa [Real.dist_eq] using hdist) t ht).le).2])
    have hlo := ODE.slDirichletEigenvalue_mono_ae (by linarith : -L < L)
      (hq_int (-r / 2)) (integrableOn_hessianPotential eps (-L) L) hm
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        dsimp only
        linarith [(abs_le.mp (hW eps (by simpa [Real.dist_eq] using hdist) t ht).le).1])
    rw [ODE.slDirichletEigenvalue_add_const (by linarith : -L < L)
      (integrableOn_hessianPotential eps₁ (-L) L) hm] at hup hlo
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨eps, heps_mem, heps_eq⟩ :=
    intermediate_value_Icc heps₀_lt.le hlam_cont ⟨hlt1.le, hgt1.le⟩
  exact ⟨eps, ⟨heps₀_pos.trans_le heps_mem.1, lt_of_le_of_ne heps_mem.2
    fun h ↦ by linarith [h ▸ heps_eq, hgt1]⟩, L, hL_pos, m, hm, heps_eq⟩


end Papers.arxiv_2609_27178
