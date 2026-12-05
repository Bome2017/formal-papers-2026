module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Mazzoncini, Hugo Defienne, Romain
   Alléaume, Sylvain Gigan, "Reconfigurable Optical Platform for One-way Quantum Communication
   Complexity", arXiv:2607.27181, https://arxiv.org/abs/2607.27181. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_27181.GaussianLSI
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Kamath Lower Bound on the Expected Maximum of i.i.d. Gaussians (`arXiv:2607.27181`)

This module proves Kamath's sharp lower bound on the expectation of the maximum of `m` i.i.d.
centered Gaussian random variables (Supplementary Lemma 2 of
Mazzoncini–Defienne–Alléaume–Gigan, `arXiv:2607.27181`), strictly under standard Lean axioms.

The proof combines:
1. Exact evaluations for `m = 1, 2, 3` (and monotonicity to `m = 4`) via pairwise differences
   `X_i - X_j ~ N(0, 2)` and `TauCeti.Probability.integral_abs_gaussianReal`.
2. The layer-cake integral representation
   `E[max_i Z_i] = ∫ t in Ioi 0, (1 - Φ(t)^m - (1 - Φ(t))^m)`.
3. An explicit inverse Mills ratio lower bound `1 - Φ(t) ≥ (1 / 2) exp (-t² / 2 - (4 / 5) t)`
   for `t ≥ 0`.
4. A piecewise-constant staircase bound for `5 ≤ m ≤ 99` and a single-step analytic bound for
   `m ≥ 100`.

## Main results

* `kamath_expectation_max_gaussian` (Supplementary Lemma 2, `supp:lemma:Emax`,
  `main.tex:1023-1030`): for `m ≥ 1`, `σ ≥ 0`, and i.i.d. `X_i ~ N(0, σ²)`,
  `(1 / √(π log 2)) * σ * √(log m) ≤ E[max_i X_i]`.
-/

public section

namespace Papers.arxiv_2607_27181

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real

/-! ### Standard Gaussian tail and inverse Mills ratio bound -/

private noncomputable def stdMax {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x

private noncomputable def stdCdf (t : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) t

private noncomputable def stdTail (t : ℝ) : ℝ :=
  1 - stdCdf t

/-- Integrand `h_m(p) = 1 - (1 - p)^m - p^m` of the layer-cake expectation formula. -/
private def kamathH (m : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - p) ^ m - p ^ m

private lemma continuous_stdMax {m : ℕ} (hm : 0 < m) : Continuous (stdMax (m := m) hm) := by
  have haux : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
      Continuous (fun x : Fin m → ℝ ↦ s.sup' hs x) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using continuous_apply a
    | cons a t ha ht ih =>
      have h : (fun x : Fin m → ℝ ↦ (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) x) =
          fun x ↦ max (x a) (t.sup' ht x) := by
        ext x; exact Finset.sup'_cons ht x
      rw [h]
      exact (continuous_apply a).max ih
  exact haux Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩

private lemma abs_stdMax_le_norm {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    |stdMax hm x| ≤ ‖x‖ := by
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
  change |Finset.univ.sup' _ x| ≤ ‖x‖
  rw [hi0]
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i0

private lemma integrable_stdMax {m : ℕ} (hm : 0 < m) :
    Integrable (stdMax (m := m) hm) (stdPi m) :=
  (integrable_norm_stdPi m).mono' (continuous_stdMax hm).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_stdMax_le_norm hm x)

private lemma stdTail_pos (t : ℝ) : 0 < stdTail t :=
  sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t)

private lemma stdTail_zero : stdTail 0 = 1 / 2 := by
  dsimp only [stdTail, stdCdf]
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

private lemma stdTail_anti : Antitone stdTail := fun _ _ hab ↦
  sub_le_sub_left ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hab) 1

private lemma stdTail_le_half {t : ℝ} (ht : 0 ≤ t) : stdTail t ≤ 1 / 2 := by
  rw [← stdTail_zero]
  exact stdTail_anti ht

private lemma continuous_stdTail : Continuous stdTail := by
  have hcdf : Continuous stdCdf :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  exact continuous_const.sub hcdf

private lemma stdTail_eq_measureReal_Ioi (t : ℝ) :
    stdTail t = (gaussianReal 0 1).real (Ioi t) := by
  dsimp only [stdTail, stdCdf]
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero t]
  simp [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

private lemma stdTail_le_exp_neg_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    stdTail t ≤ Real.exp (-(t ^ 2) / 2) := by
  have hsubg : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
    refine ⟨fun s ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) s, fun s ↦ ?_⟩
    rw [mgf_id_gaussianReal]
    simp
  have htail := hsubg.measure_ge_le ht
  rw [stdTail_eq_measureReal_Ioi]
  have hsub : Ioi t ⊆ {ω : ℝ | t ≤ id ω} := fun x hx ↦ le_of_lt hx
  exact le_trans (measureReal_mono hsub) (by simpa using htail)

private lemma gaussianPDFReal_zero_one_zero :
    gaussianPDFReal 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_def]
  simp

private lemma gaussianPDFReal_zero_one_le_exp (t : ℝ) :
    gaussianPDFReal 0 1 t ≤ Real.exp (-(t ^ 2) / 2) := by
  rw [gaussianPDFReal_def]
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d4]
  have hsq : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr h2pi
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
  simp only [NNReal.coe_one, mul_one, sub_zero]
  nlinarith [Real.exp_pos (-(t ^ 2) / 2)]

private lemma tendsto_linear_mul_exp_neg_sq_div_two (c : ℝ) :
    Tendsto (fun t : ℝ ↦ (t + c) * Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
  have h4 : Tendsto (fun t : ℝ ↦ 4 / t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4 : ℝ)
  refine squeeze_zero' ?_ ?_ h4
  · filter_upwards [eventually_ge_atTop (max 2 |c|)] with t ht
    have h1 : 0 ≤ t + c := by linarith [le_max_left 2 |c|, le_max_right 2 |c|, neg_abs_le c]
    exact mul_nonneg h1 (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (max 2 |c|)] with t ht
    have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
    have htc : c ≤ t := le_trans (le_abs_self c) (le_trans (le_max_right _ _) ht)
    have ht_pos : 0 < t := by linarith
    have hexp_ge : t ^ 2 / 2 ≤ Real.exp t := by
      have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hsq_ge : t ≤ t ^ 2 / 2 := by nlinarith
    have hexp_le : Real.exp (-(t ^ 2) / 2) ≤ 2 / t ^ 2 := by
      have h1 : Real.exp (-(t ^ 2) / 2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg] at h1
      have h2 : (Real.exp t)⁻¹ ≤ (t ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hexp_ge
      refine le_trans h1 (le_trans h2 ?_)
      field_simp [ht_pos.ne']
      exact le_rfl
    calc
      (t + c) * Real.exp (-(t ^ 2) / 2) ≤ (2 * t) * (2 / t ^ 2) :=
        mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by linarith)
      _ = 4 / t := by field_simp [ht_pos.ne']; ring

private lemma hasDerivAt_stdTail (u : ℝ) :
    HasDerivAt stdTail (-gaussianPDFReal 0 1 u) u := by
  have h := (hasDerivAt_const u (1 : ℝ)).sub
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u)
  convert h using 1
  · ext v; rfl
  · ring

/-- Inverse Mills ratio inequality `(t + √(2/π)) (1 - Φ(t)) ≥ φ(t)` for all `t ≥ 0`. -/
private lemma mills_aux_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (t + Real.sqrt (2 / Real.pi)) * stdTail t - gaussianPDFReal 0 1 t := by
  set c := Real.sqrt (2 / Real.pi)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  let F : ℝ → ℝ := fun u ↦ (u + c) * stdTail u - gaussianPDFReal 0 1 u
  let F' : ℝ → ℝ := fun u ↦ stdTail u - c * gaussianPDFReal 0 1 u
  have htail_d : ∀ u : ℝ, HasDerivAt stdTail (-gaussianPDFReal 0 1 u) u := hasDerivAt_stdTail
  have hpdf_d : ∀ u : ℝ, HasDerivAt (gaussianPDFReal 0 1) (-u * gaussianPDFReal 0 1 u) u :=
    fun u ↦ by
      have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 u
      convert h using 1
      simp
  have hF_d : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s + c) 1 u := by
      simpa using (hasDerivAt_id' u).add_const c
    convert (hlin.mul (htail_d u)).sub (hpdf_d u) using 1
    dsimp only [F']; ring
  have hF'_d : ∀ u : ℝ, HasDerivAt F' (gaussianPDFReal 0 1 u * (c * u - 1)) u := fun u ↦ by
    convert (htail_d u).sub ((hpdf_d u).const_mul c) using 1; ring
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [zero_add, stdTail_zero, gaussianPDFReal_zero_one_zero]
    have hsq : (c * (1 / 2)) ^ 2 = ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_pos.ne']
    have hpos1 : 0 ≤ c * (1 / 2) := by positivity
    have hpos2 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    nlinarith only [hsq, hpos1, hpos2]
  have hF'_tend : Tendsto F' atTop (𝓝 0) := by
    have h1 : Tendsto stdTail atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun u ↦ (stdTail_pos u).le) ?_
        (tendsto_linear_mul_exp_neg_sq_div_two 0)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      calc stdTail u ≤ Real.exp (-(u ^ 2) / 2) := stdTail_le_exp_neg_sq_div_two (by linarith)
           _ ≤ (u + 0) * Real.exp (-(u ^ 2) / 2) := by
             nlinarith only [hu, Real.exp_pos (-(u ^ 2) / 2)]
    have h2 : Tendsto (fun u ↦ c * gaussianPDFReal 0 1 u) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u ↦ c * ((u + 0) * Real.exp (-(u ^ 2) / 2))) atTop (𝓝 0) := by
        simpa using (tendsto_linear_mul_exp_neg_sq_div_two 0).const_mul c
      refine squeeze_zero' (Eventually.of_forall fun u ↦
          mul_nonneg hc_pos.le (gaussianPDFReal_nonneg 0 1 u)) ?_ h0
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hp := gaussianPDFReal_zero_one_le_exp u
      have h1 : gaussianPDFReal 0 1 u ≤ (u + 0) * Real.exp (-(u ^ 2) / 2) := by
        nlinarith only [hu, hp, Real.exp_pos (-(u ^ 2) / 2)]
      exact mul_le_mul_of_nonneg_left h1 hc_pos.le
    simpa using h1.sub h2
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun u ↦ (u + c) * stdTail u) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (tendsto_linear_mul_exp_neg_sq_div_two c)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        exact mul_nonneg (by linarith) (stdTail_pos u).le
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        exact mul_le_mul_of_nonneg_left (stdTail_le_exp_neg_sq_div_two hu) (by linarith)
    have h2 : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun u ↦ gaussianPDFReal_nonneg 0 1 u) ?_
        (tendsto_linear_mul_exp_neg_sq_div_two 0)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hp := gaussianPDFReal_zero_one_le_exp u
      nlinarith only [hu, hp, Real.exp_pos (-(u ^ 2) / 2)]
    simpa using h1.sub h2
  have hF'_mono_hi : MonotoneOn F' (Ici (c⁻¹)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici c⁻¹)
      (fun u _ ↦ (hF'_d u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hF'_d u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hF'_d u).deriv]
    have hcu : 1 ≤ c * u := by
      have := mul_le_mul_of_nonneg_left hu.le hc_pos.le
      rwa [mul_inv_cancel₀ hc_pos.ne'] at this
    exact mul_nonneg (gaussianPDFReal_nonneg 0 1 u) (by linarith)
  have hF'_nonpos_hi : ∀ u ≥ c⁻¹, F' u ≤ 0 := fun u hu ↦ by
    have hev : ∀ᶠ v in atTop, F' u ≤ F' v := by
      filter_upwards [eventually_ge_atTop u] with v hv
      exact hF'_mono_hi hu (le_trans hu hv) hv
    exact ge_of_tendsto hF'_tend hev
  have hF_anti_hi : AntitoneOn F (Ici c⁻¹) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici c⁻¹)
      (fun u _ ↦ (hF_d u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hF_d u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hF_d u).deriv]
    exact hF'_nonpos_hi u hu.le
  have hF_nonneg_hi : ∀ u ≥ c⁻¹, 0 ≤ F u := fun u hu ↦ by
    have hev : ∀ᶠ v in atTop, F v ≤ F u := by
      filter_upwards [eventually_ge_atTop u] with v hv
      exact hF_anti_hi hu (le_trans hu hv) hv
    exact le_of_tendsto hF_tend hev
  rcases le_total c⁻¹ t with hge | hle
  · exact hF_nonneg_hi t hge
  · rcases eq_or_lt_of_le ht with rfl | ht0
    · linarith [hF0]
    · rcases eq_or_lt_of_le hle with rfl | htc
      · exact hF_nonneg_hi c⁻¹ le_rfl
      · have hF'_anti_lo : AntitoneOn F' (Icc 0 c⁻¹) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 c⁻¹)
            (fun u _ ↦ (hF'_d u).continuousAt.continuousWithinAt)
            (fun u _ ↦ (hF'_d u).differentiableAt.differentiableWithinAt) ?_
          intro u hu
          rw [interior_Icc] at hu
          rw [(hF'_d u).deriv]
          have hcu : c * u ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hu.2.le hc_pos.le
            rwa [mul_inv_cancel₀ hc_pos.ne'] at this
          exact mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg 0 1 u) (by linarith)
        by_contra hlt
        have hlt' : F t < 0 := lt_of_not_ge hlt
        obtain ⟨s1, hs1, hs1_eq⟩ := exists_hasDerivAt_eq_slope F F' ht0
          (fun u _ ↦ (hF_d u).continuousAt.continuousWithinAt) (fun u _ ↦ hF_d u)
        obtain ⟨s2, hs2, hs2_eq⟩ := exists_hasDerivAt_eq_slope F F' htc
          (fun u _ ↦ (hF_d u).continuousAt.continuousWithinAt) (fun u _ ↦ hF_d u)
        have h1_neg : F' s1 < 0 := by
          rw [hs1_eq, hF0, sub_zero, sub_zero]
          exact div_neg_of_neg_of_pos hlt' ht0
        have h2_pos : 0 < F' s2 := by
          rw [hs2_eq]
          exact div_pos (by linarith [hF_nonneg_hi c⁻¹ le_rfl]) (by linarith)
        have hanti := hF'_anti_lo ⟨hs1.1.le, le_trans hs1.2.le htc.le⟩
          ⟨le_trans ht0.le hs2.1.le, hs2.2.le⟩ (lt_trans hs1.2 hs2.1).le
        linarith

/-- Explicit lower bound `1 - Φ(t) ≥ (1 / 2) exp (-t² / 2 - (4 / 5) t)` for all `t ≥ 0`. -/
private lemma stdTail_ge_half_exp {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * Real.exp (-(t ^ 2) / 2 - (4 / 5 : ℝ) * t) ≤ stdTail t := by
  set c := Real.sqrt (2 / Real.pi)
  let L : ℝ → ℝ := fun u ↦ Real.log (stdTail u) + u ^ 2 / 2 + c * u
  have hL_d : ∀ u : ℝ, HasDerivAt L
      (((u + c) * stdTail u - gaussianPDFReal 0 1 u) / stdTail u) u := fun u ↦ by
    have hlog := (hasDerivAt_stdTail u).log (stdTail_pos u).ne'
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) u u := by
      convert ((hasDerivAt_id' u).pow 2).div_const 2 using 1; ring
    have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c u := by
      simpa using (hasDerivAt_id' u).const_mul c
    convert (hlog.add hsq).add hlin using 1
    have hne := (stdTail_pos u).ne'
    field_simp [hne]; ring
  have hmono : MonotoneOn L (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hL_d u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hL_d u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hL_d u).deriv]
    exact div_nonneg (mills_aux_nonneg hu.le) (stdTail_pos u).le
  have hle : L 0 ≤ L t := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hL0 : L 0 = Real.log (1 / 2 : ℝ) := by
    dsimp only [L]; rw [stdTail_zero]; ring
  rw [hL0] at hle
  have hc_le : c ≤ 4 / 5 := by
    have hpi := Real.pi_gt_d4
    have hsq : 2 / Real.pi ≤ (4 / 5 : ℝ) ^ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    calc c = Real.sqrt (2 / Real.pi) := rfl
         _ ≤ Real.sqrt ((4 / 5 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
         _ = 4 / 5 := Real.sqrt_sq (by norm_num)
  have hlog_le : Real.log ((1 / 2 : ℝ) * Real.exp (-(t ^ 2) / 2 - (4 / 5 : ℝ) * t)) ≤
      Real.log (stdTail t) := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [L] at hle
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (by positivity), Real.exp_log (stdTail_pos t)] at hexp

/-! ### Layer-cake representation and staircase lower bound -/

private lemma integrableOn_measureReal_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Integrable g μ) (hg0 : 0 ≤ᵐ[μ] g) :
    IntegrableOn (fun t : ℝ ↦ μ.real {a | t < g a}) (Ioi 0) volume := by
  have hanti : Antitone (fun t : ℝ ↦ μ.real {a | t < g a}) := fun s t hst ↦
    measureReal_mono fun a (ha : t < g a) ↦ lt_of_le_of_lt hst ha
  refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ measureReal_nonneg)]
  have heq : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (μ.real {a | t < g a})) =
      ∫⁻ t in Ioi (0 : ℝ), μ {a | t < g a} :=
    setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [heq, ← lintegral_eq_lintegral_meas_lt μ hg0 hg.aemeasurable]
  exact (hasFiniteIntegral_iff_ofReal hg0).mp hg.hasFiniteIntegral

/-- Layer-cake identity and `Ioi 0` integrability for the expected maximum of `m` i.i.d.
standard Gaussians. -/
private lemma integral_stdMax_eq_integral_kamathH {m : ℕ} (hm : 0 < m) :
    IntegrableOn (fun t : ℝ ↦ kamathH m (stdTail t)) (Ioi 0) volume ∧
      (∫ x, stdMax hm x ∂(stdPi m)) = ∫ t in Ioi (0 : ℝ), kamathH m (stdTail t) := by
  let fp : (Fin m → ℝ) → ℝ := fun x ↦ max (stdMax hm x) 0
  let fm : (Fin m → ℝ) → ℝ := fun x ↦ max (-stdMax hm x) 0
  have hfp_int : Integrable fp (stdPi m) := (integrable_stdMax hm).sup (integrable_const 0)
  have hfm_int : Integrable fm (stdPi m) := (integrable_stdMax hm).neg.sup (integrable_const 0)
  have hsplit : stdMax hm = fun x ↦ fp x - fm x := by
    ext x
    dsimp only [fp, fm]
    rcases le_total (stdMax hm x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hmeas_fp : ∀ t > (0 : ℝ),
      (stdPi m).real {x | t < fp x} = 1 - stdCdf t ^ m := fun t ht ↦ by
    have hset : {x : Fin m → ℝ | t < fp x} = {x | stdMax hm x ≤ t}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, fp, lt_max_iff]
      exact ⟨fun h ↦ h.resolve_right (not_lt.mpr ht.le), Or.inl⟩
    have hpi_set : {x : Fin m → ℝ | stdMax hm x ≤ t} =
        Set.univ.pi (fun _ : Fin m ↦ Iic t) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic, stdMax]
      exact ⟨fun h i ↦ le_trans (Finset.le_sup' x (Finset.mem_univ i)) h,
        fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩
    have hle_meas : (stdPi m).real {x | stdMax hm x ≤ t} = stdCdf t ^ m := by
      rw [hpi_set, Measure.real, stdPi_apply_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
      have hcdf : ((gaussianReal 0 1) (Iic t)).toReal = stdCdf t :=
        (cdf_eq_real (gaussianReal 0 1) t).symm
      rw [hcdf]
    have hmeas_le : MeasurableSet {x : Fin m → ℝ | stdMax hm x ≤ t} :=
      measurableSet_le (continuous_stdMax hm).measurable measurable_const
    have huniv : (stdPi m).real Set.univ = 1 := by
      rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [hset, measureReal_compl hmeas_le, huniv, hle_meas]
  have hmeas_fm : ∀ t > (0 : ℝ),
      (stdPi m).real {x | t < fm x} = stdTail t ^ m := fun t ht ↦ by
    have hpi_set : {x : Fin m → ℝ | t < fm x} = Set.univ.pi (fun _ : Fin m ↦ Iio (-t)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iio, fm, lt_max_iff]
      constructor
      · intro h i
        have h1 : t < -stdMax hm x := h.resolve_right (not_lt.mpr ht.le)
        have h2 : x i ≤ stdMax hm x := Finset.le_sup' x (Finset.mem_univ i)
        linarith
      · intro h
        left
        obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
        have h1 : stdMax hm x = x i0 := hi0
        linarith [h i0]
    have hIio : (gaussianReal 0 1) (Iio (-t)) = (gaussianReal 0 1) (Iic (-t)) := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      have hsub : Iic (-t) = Iio (-t) ∪ {-t} := by ext x; simp [le_iff_lt_or_eq]
      rw [hsub]
      exact le_antisymm (measure_mono subset_union_left)
        (by simpa [measure_singleton] using
          measure_union_le (μ := gaussianReal 0 1) (Iio (-t)) {-t})
    rw [hpi_set, Measure.real, stdPi_apply_pi]
    simp only [hIio, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    have hcdf : ((gaussianReal 0 1) (Iic (-t))).toReal = stdTail t := by
      change (gaussianReal 0 1).real (Iic (-t)) = 1 - cdf (gaussianReal 0 1) t
      rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    rw [hcdf]
  have hp_int_ioi := integrableOn_measureReal_lt hfp_int (ae_of_all _ fun _ ↦ le_max_right _ _)
  have hm_int_ioi := integrableOn_measureReal_lt hfm_int (ae_of_all _ fun _ ↦ le_max_right _ _)
  have hdiff_eq : EqOn (fun t : ℝ ↦ (stdPi m).real {x | t < fp x} - (stdPi m).real {x | t < fm x})
      (fun t : ℝ ↦ kamathH m (stdTail t)) (Ioi 0) := fun t ht ↦ by
    dsimp only
    rw [hmeas_fp t ht, hmeas_fm t ht]
    dsimp only [kamathH, stdTail]
    ring
  have hint_kamath : IntegrableOn (fun t : ℝ ↦ kamathH m (stdTail t)) (Ioi 0) volume :=
    (hp_int_ioi.sub hm_int_ioi).congr_fun hdiff_eq measurableSet_Ioi
  refine ⟨hint_kamath, ?_⟩
  rw [hsplit, integral_sub hfp_int hfm_int,
    hfp_int.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_right _ _),
    hfm_int.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_right _ _),
    ← integral_sub hp_int_ioi hm_int_ioi]
  exact setIntegral_congr_fun measurableSet_Ioi hdiff_eq

private lemma kamathH_nonneg {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ kamathH m p := by
  dsimp only [kamathH]
  have h1 : (1 - p) ^ m ≤ 1 - p := pow_le_of_le_one (by linarith) (by linarith) (by omega)
  have h2 : p ^ m ≤ p := pow_le_of_le_one hp0 hp1 (by omega)
  linarith

private lemma kamathH_mono_p {m : ℕ} :
    MonotoneOn (kamathH m) (Icc 0 (1 / 2)) := by
  have hd : ∀ p : ℝ, HasDerivAt (kamathH m)
      ((m : ℝ) * ((1 - p) ^ (m - 1) - p ^ (m - 1))) p := fun p ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ m) (-(m : ℝ) * (1 - p) ^ (m - 1)) p := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) p := by
        convert (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' p) using 1; norm_num
      convert hsub.pow m using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ m) ((m : ℝ) * p ^ (m - 1)) p := by
      convert (hasDerivAt_id' p).pow m using 1; ring
    convert ((hasDerivAt_const p (1 : ℝ)).sub h1).sub h2 using 1
    · ext s; rfl
    · ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    (fun p _ ↦ (hd p).continuousAt.continuousWithinAt)
    (fun p _ ↦ (hd p).differentiableAt.differentiableWithinAt) ?_
  intro p hp
  rw [interior_Icc] at hp
  rw [(hd p).deriv]
  have hpow : p ^ (m - 1) ≤ (1 - p) ^ (m - 1) :=
    pow_le_pow_left₀ hp.1.le (by linarith [hp.2]) (m - 1)
  exact mul_nonneg (Nat.cast_nonneg m) (by linarith)

private lemma kamathH_mono_m {m1 m2 : ℕ} (hm : m1 ≤ m2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    kamathH m1 p ≤ kamathH m2 p := by
  dsimp only [kamathH]
  have h1 : (1 - p) ^ m2 ≤ (1 - p) ^ m1 := pow_le_pow_of_le_one (by linarith) (by linarith) hm
  have h2 : p ^ m2 ≤ p ^ m1 := pow_le_pow_of_le_one hp0 hp1 hm
  linarith

private lemma kamathH_interval_ge {m : ℕ} {a b p : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp0 : 0 ≤ p) (hp : p ≤ stdTail b) :
    (b - a) * kamathH m p ≤ ∫ t in a..b, kamathH m (stdTail t) := by
  have hcont : Continuous (fun t : ℝ ↦ kamathH m (stdTail t)) := by
    unfold kamathH
    have ht := continuous_stdTail
    fun_prop
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ kamathH m p) volume a b :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ kamathH m (stdTail t)) volume a b :=
    hcont.intervalIntegrable a b
  have hconst : (b - a) * kamathH m p = ∫ _t in a..b, kamathH m p := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst]
  refine intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht ↦ ?_
  have htb : p ≤ stdTail t := le_trans hp (stdTail_anti ht.2)
  have ht_half : stdTail t ≤ 1 / 2 := stdTail_le_half (le_trans ha ht.1)
  exact kamathH_mono_p ⟨hp0, le_trans htb ht_half⟩ ⟨(stdTail_pos t).le, ht_half⟩ htb

private lemma integral_stdMax_ge_interval {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in (0 : ℝ)..b, kamathH m (stdTail t)) ≤ ∫ x, stdMax hm x ∂(stdPi m) := by
  obtain ⟨hint, heq⟩ := integral_stdMax_eq_integral_kamathH hm
  rw [heq, intervalIntegral.integral_of_le hb]
  refine setIntegral_mono_set hint ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    exact kamathH_nonneg hm (stdTail_pos t).le (le_trans (stdTail_le_half ht.le) (by norm_num))
  · exact Eventually.of_forall fun t (ht : t ∈ Ioc 0 b) ↦ ht.1

/-! ### Exact cases `m = 1, 2, 3, 4` -/

private lemma integral_abs_sub_stdPi {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (∫ x : Fin m → ℝ, |x i - x j| ∂(stdPi m)) = 2 / Real.sqrt Real.pi := by
  have hmarg : ∀ k : Fin m, (stdPi m).map (fun x : Fin m → ℝ ↦ x k) = gaussianReal 0 1 :=
    stdPi_map_eval m
  have hindep_all : iIndepFun (fun k (x : Fin m → ℝ) ↦ x k) (stdPi m) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (measurable_pi_apply k).aemeasurable)]
    have hmap_id : (stdPi m).map (fun (x : Fin m → ℝ) k ↦ x k) = stdPi m := Measure.map_id
    rw [hmap_id]
    simp_rw [hmarg]
    rfl
  have hind : IndepFun (fun x : Fin m → ℝ ↦ x i) (fun x : Fin m → ℝ ↦ -x j) (stdPi m) :=
    (hindep_all.indepFun hij).comp measurable_id measurable_neg
  have hlaw_i : HasLaw (fun x : Fin m → ℝ ↦ x i) (gaussianReal 0 1) (stdPi m) :=
    ⟨(measurable_pi_apply i).aemeasurable, hmarg i⟩
  have hlaw_neg_j : HasLaw (fun x : Fin m → ℝ ↦ -x j) (gaussianReal 0 1) (stdPi m) := by
    refine ⟨(measurable_pi_apply j).neg.aemeasurable, ?_⟩
    have h1 : (stdPi m).map (fun x : Fin m → ℝ ↦ -x j) =
        ((stdPi m).map (fun x : Fin m → ℝ ↦ x j)).map (fun r : ℝ ↦ -r) :=
      (Measure.map_map measurable_neg (measurable_pi_apply j)).symm
    rw [h1, hmarg j, gaussianReal_map_neg, neg_zero]
  have hlaw_diff : (stdPi m).map (fun x : Fin m → ℝ ↦ x i - x j) = gaussianReal 0 2 := by
    have hsub : (fun x : Fin m → ℝ ↦ x i - x j) =
        (fun x : Fin m → ℝ ↦ x i) + (fun x : Fin m → ℝ ↦ -x j) := by
      ext x; simp [sub_eq_add_neg]
    rw [hsub, gaussianReal_add_gaussianReal_of_indepFun hind hlaw_i hlaw_neg_j]
    norm_num
  have hmeas_diff : Measurable (fun x : Fin m → ℝ ↦ x i - x j) :=
    (measurable_pi_apply i).sub (measurable_pi_apply j)
  have hint_abs : (∫ x : Fin m → ℝ, |x i - x j| ∂(stdPi m)) =
      ∫ u : ℝ, |u| ∂((stdPi m).map (fun x : Fin m → ℝ ↦ x i - x j)) :=
    (integral_map (φ := fun x : Fin m → ℝ ↦ x i - x j) (f := fun u : ℝ ↦ |u|)
      hmeas_diff.aemeasurable continuous_abs.aestronglyMeasurable).symm
  rw [hint_abs, hlaw_diff, TauCeti.Probability.integral_abs_gaussianReal 2]
  have hsqrt : Real.sqrt (2 * (2 : ℝ≥0) / Real.pi) = 2 / Real.sqrt Real.pi := by
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact hsqrt

private lemma integral_coord_stdPi {m : ℕ} (i : Fin m) :
    (∫ x : Fin m → ℝ, x i ∂(stdPi m)) = 0 := by
  have hmarg : (stdPi m).map (fun x : Fin m → ℝ ↦ x i) = gaussianReal 0 1 := stdPi_map_eval m i
  have hmeas_i : Measurable (fun x : Fin m → ℝ ↦ x i) := measurable_pi_apply i
  have h1 : (∫ x : Fin m → ℝ, x i ∂(stdPi m)) =
      ∫ u : ℝ, u ∂((stdPi m).map (fun x : Fin m → ℝ ↦ x i)) :=
    (integral_map (φ := fun x : Fin m → ℝ ↦ x i) (f := fun u : ℝ ↦ u)
      hmeas_i.aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [h1, hmarg, integral_id_gaussianReal]

private lemma integrable_coord_stdPi {m : ℕ} (i : Fin m) :
    Integrable (fun x : Fin m → ℝ ↦ x i) (stdPi m) :=
  (integrable_norm_stdPi m).mono' (continuous_apply i).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)

private lemma stdMax_kamath_small {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    (1 / Real.sqrt (Real.pi * Real.log 2)) * Real.sqrt (Real.log (m : ℝ)) ≤
      ∫ x, stdMax (by omega : 0 < m) x ∂(stdPi m) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm3_val : (∫ x, stdMax (by omega : 0 < 3) x ∂(stdPi 3)) = 3 / (2 * Real.sqrt Real.pi) := by
    let min3 : (Fin 3 → ℝ) → ℝ := fun x ↦ min (x 0) (min (x 1) (x 2))
    have hmax3_eq : ∀ x : Fin 3 → ℝ, stdMax (by omega : 0 < 3) x = max (x 0) (max (x 1) (x 2)) := by
      intro x
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      · exact max_le (Finset.le_sup' x (Finset.mem_univ 0))
          (max_le (Finset.le_sup' x (Finset.mem_univ 1)) (Finset.le_sup' x (Finset.mem_univ 2)))
    have hpt : ∀ x : Fin 3 → ℝ,
        stdMax (by omega : 0 < 3) x - min3 x =
          (|x 0 - x 1| + |x 1 - x 2| + |x 2 - x 0|) / 2 := fun x ↦ by
      rw [hmax3_eq x]
      dsimp only [min3]
      rcases le_total (x 0) (x 1) with h01 | h10
      · rcases le_total (x 1) (x 2) with h12 | h21
        · have h02 : x 0 ≤ x 2 := h01.trans h12
          rw [max_eq_right h12, max_eq_right h02, min_eq_left h12, min_eq_left h01,
            abs_of_nonpos (sub_nonpos.mpr h01), abs_of_nonpos (sub_nonpos.mpr h12),
            abs_of_nonneg (sub_nonneg.mpr h02)]; ring
        · rcases le_total (x 0) (x 2) with h02 | h20
          · rw [max_eq_left h21, max_eq_right h01, min_eq_right h21, min_eq_left h02,
              abs_of_nonpos (sub_nonpos.mpr h01), abs_of_nonneg (sub_nonneg.mpr h21),
              abs_of_nonneg (sub_nonneg.mpr h02)]; ring
          · rw [max_eq_left h21, max_eq_right h01, min_eq_right h21, min_eq_right h20,
              abs_of_nonpos (sub_nonpos.mpr h01), abs_of_nonneg (sub_nonneg.mpr h21),
              abs_of_nonpos (sub_nonpos.mpr h20)]; ring
      · rcases le_total (x 0) (x 2) with h02 | h20
        · have h12 : x 1 ≤ x 2 := h10.trans h02
          rw [max_eq_right h12, max_eq_right h02, min_eq_left h12, min_eq_right h10,
            abs_of_nonneg (sub_nonneg.mpr h10), abs_of_nonpos (sub_nonpos.mpr h12),
            abs_of_nonneg (sub_nonneg.mpr h02)]; ring
        · rcases le_total (x 1) (x 2) with h12 | h21
          · rw [max_eq_right h12, max_eq_left h20, min_eq_left h12, min_eq_right h10,
              abs_of_nonneg (sub_nonneg.mpr h10), abs_of_nonpos (sub_nonpos.mpr h12),
              abs_of_nonpos (sub_nonpos.mpr h20)]; ring
          · rw [max_eq_left h21, max_eq_left h10, min_eq_right h21, min_eq_right h20,
              abs_of_nonneg (sub_nonneg.mpr h10), abs_of_nonneg (sub_nonneg.mpr h21),
              abs_of_nonpos (sub_nonpos.mpr h20)]; ring
    have hneg_map : (stdPi 3).map (fun x : Fin 3 → ℝ ↦ -x) = stdPi 3 := by
      have h := stdPi_map_pi (m := 3) (f := fun (_ : Fin 3) (r : ℝ) ↦ -r)
        (fun _ ↦ measurable_neg.aemeasurable)
      rw [show (fun x : Fin 3 → ℝ ↦ -x) = fun x i ↦ -x i from rfl, h]
      simp_rw [gaussianReal_map_neg, neg_zero]
      rfl
    have hmin_eq : ∀ x : Fin 3 → ℝ, min3 x = -stdMax (by omega : 0 < 3) (-x) := fun x ↦ by
      rw [hmax3_eq (-x)]
      dsimp only [min3]
      simp [Pi.neg_apply, max_neg_neg]
    have hmin_int : Integrable min3 (stdPi 3) := by
      have heq : min3 = fun x ↦ -stdMax (by omega : 0 < 3) (-x) := funext hmin_eq
      rw [heq]
      refine (integrable_norm_stdPi 3).mono'
        ((continuous_stdMax (m := 3) (by omega)).comp continuous_neg).neg.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_neg, ← norm_neg x]
      exact abs_stdMax_le_norm (by omega : 0 < 3) (-x)
    have hint_min : (∫ x, min3 x ∂(stdPi 3)) = -(∫ x, stdMax (by omega : 0 < 3) x ∂(stdPi 3)) := by
      have heq : min3 = fun x ↦ -stdMax (by omega : 0 < 3) (-x) := funext hmin_eq
      rw [heq, integral_neg]
      congr 1
      have h1 : (∫ x, stdMax (by omega : 0 < 3) (-x) ∂(stdPi 3)) =
          ∫ y, stdMax (by omega : 0 < 3) y ∂((stdPi 3).map (fun x : Fin 3 → ℝ ↦ -x)) :=
        (integral_map measurable_neg.aemeasurable
          (continuous_stdMax (m := 3) (by omega)).aestronglyMeasurable).symm
      rw [h1, hneg_map]
    have hsum_int :
        (∫ x : Fin 3 → ℝ, (|x 0 - x 1| + |x 1 - x 2| + |x 2 - x 0|) / 2 ∂(stdPi 3)) =
          3 / Real.sqrt Real.pi := by
      have ha01 : Integrable (fun x : Fin 3 → ℝ ↦ |x 0 - x 1|) (stdPi 3) :=
        ((integrable_coord_stdPi 0).sub (integrable_coord_stdPi 1)).abs
      have ha12 : Integrable (fun x : Fin 3 → ℝ ↦ |x 1 - x 2|) (stdPi 3) :=
        ((integrable_coord_stdPi 1).sub (integrable_coord_stdPi 2)).abs
      have ha20 : Integrable (fun x : Fin 3 → ℝ ↦ |x 2 - x 0|) (stdPi 3) :=
        ((integrable_coord_stdPi 2).sub (integrable_coord_stdPi 0)).abs
      have ha012 : Integrable (fun x : Fin 3 → ℝ ↦ |x 0 - x 1| + |x 1 - x 2|) (stdPi 3) :=
        ha01.add ha12
      rw [integral_div, integral_add ha012 ha20, integral_add ha01 ha12,
        integral_abs_sub_stdPi (by decide : (0 : Fin 3) ≠ 1),
        integral_abs_sub_stdPi (by decide : (1 : Fin 3) ≠ 2),
        integral_abs_sub_stdPi (by decide : (2 : Fin 3) ≠ 0)]
      ring
    have hdiff := integral_sub (integrable_stdMax (m := 3) (by omega)) hmin_int
    have hcongr : (∫ x, (stdMax (by omega : 0 < 3) x - min3 x) ∂(stdPi 3)) =
        ∫ x : Fin 3 → ℝ, (|x 0 - x 1| + |x 1 - x 2| + |x 2 - x 0|) / 2 ∂(stdPi 3) :=
      integral_congr_ae (ae_of_all _ hpt)
    have hhalf : (3 / Real.sqrt Real.pi) / 2 = 3 / (2 * Real.sqrt Real.pi) := by ring
    linarith
  interval_cases m
  · -- `m = 1`
    have h1 : (∫ x, stdMax (by omega : 0 < 1) x ∂(stdPi 1)) = 0 := by
      have heq : stdMax (m := 1) (by omega) = fun x : Fin 1 → ℝ ↦ x 0 := by
        ext x
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun i _ ↦ by rw [Fin.eq_zero i]
        · exact Finset.le_sup' x (Finset.mem_univ 0)
      rw [heq, integral_coord_stdPi 0]
    simp [h1]
  · -- `m = 2`
    have hpt : ∀ x : Fin 2 → ℝ,
        stdMax (by omega : 0 < 2) x = (x 0 + x 1 + |x 0 - x 1|) / 2 := fun x ↦ by
      have hmax2 : stdMax (by omega : 0 < 2) x = max (x 0) (x 1) := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i _ ↦ ?_
          fin_cases i
          · exact le_max_left _ _
          · exact le_max_right _ _
        · exact max_le (Finset.le_sup' x (Finset.mem_univ 0))
            (Finset.le_sup' x (Finset.mem_univ 1))
      rw [hmax2]
      rcases le_total (x 0) (x 1) with h | h
      · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
    have hint2 : (∫ x, stdMax (by omega : 0 < 2) x ∂(stdPi 2)) = 1 / Real.sqrt Real.pi := by
      have heq := integral_congr_ae (μ := stdPi 2) (ae_of_all _ hpt)
      have ha0 : Integrable (fun x : Fin 2 → ℝ ↦ x 0) (stdPi 2) := integrable_coord_stdPi 0
      have ha1 : Integrable (fun x : Fin 2 → ℝ ↦ x 1) (stdPi 2) := integrable_coord_stdPi 1
      have ha01s : Integrable (fun x : Fin 2 → ℝ ↦ x 0 + x 1) (stdPi 2) := ha0.add ha1
      have ha01 : Integrable (fun x : Fin 2 → ℝ ↦ |x 0 - x 1|) (stdPi 2) := (ha0.sub ha1).abs
      rw [heq, integral_div, integral_add ha01s ha01, integral_add ha0 ha1,
        integral_coord_stdPi 0, integral_coord_stdPi 1,
        integral_abs_sub_stdPi (by decide : (0 : Fin 2) ≠ 1)]
      ring
    rw [hint2, Nat.cast_ofNat, Real.sqrt_mul hpi_pos.le]
    field_simp [(Real.sqrt_pos.mpr hlog2_pos).ne', (Real.sqrt_pos.mpr hpi_pos).ne']
    exact le_rfl
  · -- `m = 3`
    rw [hm3_val]
    have hlog34 : Real.log (3 : ℝ) ≤ Real.log (4 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hbound : (1 / Real.sqrt (Real.pi * Real.log 2)) * Real.sqrt (Real.log 3) ≤
        Real.sqrt 2 / Real.sqrt Real.pi := by
      rw [Real.sqrt_mul hpi_pos.le]
      calc (1 / (Real.sqrt Real.pi * Real.sqrt (Real.log 2))) * Real.sqrt (Real.log 3)
            ≤ (1 / (Real.sqrt Real.pi * Real.sqrt (Real.log 2))) *
              Real.sqrt (2 * Real.log 2) := by
                gcongr; linarith
           _ = Real.sqrt 2 / Real.sqrt Real.pi := by
                rw [Real.sqrt_mul (by norm_num)]
                field_simp [(Real.sqrt_pos.mpr hlog2_pos).ne', (Real.sqrt_pos.mpr hpi_pos).ne']
    refine le_trans (by simpa using hbound) ?_
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
           _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hsq2 (Real.sqrt_pos.mpr hpi_pos).le
    have heq : (3 / 2 : ℝ) / Real.sqrt Real.pi = 3 / (2 * Real.sqrt Real.pi) := by ring
    linarith
  · -- `m = 4`: monotonicity from `m = 3`
    have hproj_map : (stdPi 4).map (fun (x : Fin 4 → ℝ) (i : Fin 3) ↦ x i.castSucc) = stdPi 3 := by
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc)
        (MeasurableSet.univ_pi hs)]
      have hpre : (fun (x : Fin 4 → ℝ) (i : Fin 3) ↦ x i.castSucc) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun j : Fin 4 ↦ if h : j.1 < 3 then s ⟨j.1, h⟩ else Set.univ) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro hx j
          split_ifs with h
          · exact hx ⟨j.1, h⟩
          · trivial
        · intro hx i
          have h := hx i.castSucc
          have hlt : (i.castSucc : ℕ) < 3 := i.2
          rw [dite_eq_left hlt] at h
          exact h
      rw [hpre, stdPi_apply_pi, Fin.prod_univ_four, Fin.prod_univ_three]
      simp [measure_univ]
    have hmono34 : (∫ x, stdMax (by omega : 0 < 3) x ∂(stdPi 3)) ≤
        ∫ x, stdMax (by omega : 0 < 4) x ∂(stdPi 4) := by
      have h1 : (∫ x, stdMax (by omega : 0 < 3) x ∂(stdPi 3)) =
          ∫ x : Fin 4 → ℝ, stdMax (by omega : 0 < 3) (fun i ↦ x i.castSucc) ∂(stdPi 4) := by
        rw [← hproj_map, integral_map
          (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc).aemeasurable
          (continuous_stdMax (m := 3) (by omega)).aestronglyMeasurable]
      rw [h1]
      have hint_comp : Integrable (fun x : Fin 4 → ℝ ↦
          stdMax (by omega : 0 < 3) (fun i ↦ x i.castSucc)) (stdPi 4) := by
        refine (integrable_norm_stdPi 4).mono'
          ((continuous_stdMax (m := 3) (by omega)).comp
            (continuous_pi fun i ↦ continuous_apply i.castSucc)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup'
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin 3 ↦ x i.castSucc)
        change |Finset.univ.sup' _ _| ≤ ‖x‖
        rw [hi0]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm x i0.castSucc
      refine integral_mono_ae hint_comp (integrable_stdMax (m := 4) (by omega))
        (ae_of_all _ fun x ↦ ?_)
      exact Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' x (Finset.mem_univ i.castSucc)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlhs : (1 / Real.sqrt (Real.pi * Real.log 2)) * Real.sqrt (Real.log (4 : ℝ)) =
        Real.sqrt 2 / Real.sqrt Real.pi := by
      rw [hlog4, Real.sqrt_mul hpi_pos.le, Real.sqrt_mul (by norm_num)]
      field_simp [(Real.sqrt_pos.mpr hlog2_pos).ne', (Real.sqrt_pos.mpr hpi_pos).ne']
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
           _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    have hdiv : Real.sqrt 2 / Real.sqrt Real.pi ≤ 3 / (2 * Real.sqrt Real.pi) := by
      have h := div_le_div_of_nonneg_right hsq2 (Real.sqrt_pos.mpr hpi_pos).le
      have heq : (3 / 2 : ℝ) / Real.sqrt Real.pi = 3 / (2 * Real.sqrt Real.pi) := by ring
      linarith
    rw [Nat.cast_ofNat, hlhs]
    linarith [hm3_val, hmono34, hdiv]

/-! ### Grid cases `5 ≤ m ≤ 99` and analytic tail `m ≥ 100` -/

private lemma pow_one_sub_div_le_exp_neg {y : ℝ} (hy16 : y ≤ 16) :
    (1 - y / 16) ^ 16 ≤ Real.exp (-y) := by
  have h1 : 1 - y / 16 ≤ Real.exp (-(y / 16)) := by
    have := Real.add_one_le_exp (-(y / 16))
    linarith
  have hnn : 0 ≤ 1 - y / 16 := by linarith
  calc (1 - y / 16) ^ 16 ≤ (Real.exp (-(y / 16))) ^ 16 := pow_le_pow_left₀ hnn h1 16
       _ = Real.exp (16 * -(y / 16)) := (Real.exp_nat_mul _ 16).symm
       _ = Real.exp (-y) := by congr 1; ring

private lemma taylor4_pow4_le_exp {L : ℝ} (hL : 0 ≤ L) :
    (1 + L / 4 + (L / 4) ^ 2 / 2 + (L / 4) ^ 3 / 6 + (L / 4) ^ 4 / 24) ^ 4 ≤ Real.exp L := by
  have hu : 0 ≤ L / 4 := by linarith
  have h1 : 1 + L / 4 + (L / 4) ^ 2 / 2 + (L / 4) ^ 3 / 6 + (L / 4) ^ 4 / 24 ≤
      Real.exp (L / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg hu 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  calc (1 + L / 4 + (L / 4) ^ 2 / 2 + (L / 4) ^ 3 / 6 + (L / 4) ^ 4 / 24) ^ 4
        ≤ (Real.exp (L / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
       _ = Real.exp (4 * (L / 4)) := (Real.exp_nat_mul _ 4).symm
       _ = Real.exp L := by congr 1; ring

private lemma kamathH_ge_taylor4 {m : ℕ} (hm5 : 5 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - 1 / (1 + (m : ℝ) * p + ((m : ℝ) * p) ^ 2 / 2 + ((m : ℝ) * p) ^ 3 / 6 +
        ((m : ℝ) * p) ^ 4 / 24) - p ^ 5 ≤ kamathH m p := by
  set u := (m : ℝ) * p
  have hu : 0 ≤ u := by positivity
  have h1p : (1 - p) ^ m ≤ Real.exp (-u) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ m ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
         _ = Real.exp ((m : ℝ) * -p) := (Real.exp_nat_mul _ m).symm
         _ = Real.exp (-u) := by congr 1; ring
  have hpoly : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hinv : Real.exp (-u) ≤ 1 / (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) hpoly
  have hpm : p ^ m ≤ p ^ 5 := pow_le_pow_of_le_one hp0 hp1 hm5
  dsimp only [kamathH]
  linarith

private lemma pow16_ge_of_sq4 {u a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a ≤ u) (h2 : b ≤ a ^ 2) (h3 : c ≤ b ^ 2) (h4 : d ≤ c ^ 2) (h5 : e ≤ d ^ 2) :
    e ≤ u ^ 16 := by
  have hsq : e ≤ (((u ^ 2) ^ 2) ^ 2) ^ 2 := by
    have p1 : b ≤ u ^ 2 := le_trans h2 (pow_le_pow_left₀ ha h1 2)
    have p2 : c ≤ (u ^ 2) ^ 2 := le_trans h3 (pow_le_pow_left₀ hb p1 2)
    have p3 : d ≤ ((u ^ 2) ^ 2) ^ 2 := le_trans h4 (pow_le_pow_left₀ hc p2 2)
    exact le_trans h5 (pow_le_pow_left₀ hd p3 2)
  linarith [show (((u ^ 2) ^ 2) ^ 2) ^ 2 = u ^ 16 by ring]

private noncomputable def kamathGridSum (m : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (kamathH m (395 / 1000) + kamathH m (290 / 1000) + kamathH m (200 / 1000) +
    kamathH m (125 / 1000) + kamathH m (75 / 1000) + kamathH m (40 / 1000) +
    kamathH m (15 / 1000) + kamathH m (5 / 1000))

private lemma grid_stdTail_step {p q a b c d e : ℕ}
    (h : q ≤ 8 ∧ a * 2560 + (5 * q ^ 2 + 32 * q) * 10000 ≤ 25600000 ∧
      b * 10000 ≤ a ^ 2 ∧ c * 10000 ≤ b ^ 2 ∧
      d * 10000 ≤ c ^ 2 ∧ e * 10000 ≤ d ^ 2 ∧ p * 20 ≤ e) :
    (p : ℝ) / 1000 ≤ stdTail ((q : ℝ) / 4) := by
  rcases h with ⟨hq, h1, h2, h3, h4, h5, hp⟩
  have hx : (0 : ℝ) ≤ (q : ℝ) / 4 := by positivity
  have hqr : (q : ℝ) ≤ 8 := by exact_mod_cast hq
  have hy16 : ((q : ℝ) / 4) ^ 2 / 2 + 4 / 5 * ((q : ℝ) / 4) ≤ 16 := by nlinarith only [hqr]
  have h1r : (a : ℝ) / 10000 ≤ 1 - (((q : ℝ) / 4) ^ 2 / 2 + 4 / 5 * ((q : ℝ) / 4)) / 16 := by
    have h1' : (a : ℝ) * 2560 + (5 * (q : ℝ) ^ 2 + 32 * (q : ℝ)) * 10000 ≤ 25600000 := by
      exact_mod_cast h1
    linarith only [h1']
  have hsq_nat : ∀ {u v : ℕ}, u * 10000 ≤ v ^ 2 → (u : ℝ) / 10000 ≤ ((v : ℝ) / 10000) ^ 2 := by
    intro u v huv
    have huv' : (u : ℝ) * 10000 ≤ (v : ℝ) ^ 2 := by exact_mod_cast huv
    nlinarith only [huv']
  have hpr : (p : ℝ) / 1000 ≤ (1 / 2 : ℝ) * ((e : ℝ) / 10000) := by
    have hp' : (p : ℝ) * 20 ≤ (e : ℝ) := by exact_mod_cast hp
    linarith only [hp']
  have hpow := pow16_ge_of_sq4 (by positivity) (by positivity) (by positivity) (by positivity)
    h1r (hsq_nat h2) (hsq_nat h3) (hsq_nat h4) (hsq_nat h5)
  have hexp := pow_one_sub_div_le_exp_neg hy16
  have htail := stdTail_ge_half_exp hx
  have hneg : -(((q : ℝ) / 4) ^ 2 / 2 + 4 / 5 * ((q : ℝ) / 4)) =
      -(((q : ℝ) / 4) ^ 2) / 2 - 4 / 5 * ((q : ℝ) / 4) := by ring
  rw [hneg] at hexp
  linarith only [hpr, hpow, hexp, htail]

private lemma grid_stdTail_ge :
    (395 / 1000 : ℝ) ≤ stdTail (1 / 4) ∧ (290 / 1000 : ℝ) ≤ stdTail (2 / 4) ∧
    (200 / 1000 : ℝ) ≤ stdTail (3 / 4) ∧ (125 / 1000 : ℝ) ≤ stdTail (4 / 4) ∧
    (75 / 1000 : ℝ) ≤ stdTail (5 / 4) ∧ (40 / 1000 : ℝ) ≤ stdTail (6 / 4) ∧
    (15 / 1000 : ℝ) ≤ stdTail (7 / 4) ∧ (5 / 1000 : ℝ) ≤ stdTail (8 / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using grid_stdTail_step (p := 395) (q := 1) (a := 9855) (b := 9712) (c := 9432)
      (d := 8896) (e := 7913) (by norm_num)
  · simpa using grid_stdTail_step (p := 290) (q := 2) (a := 9671) (b := 9352) (c := 8745)
      (d := 7647) (e := 5847) (by norm_num)
  · simpa using grid_stdTail_step (p := 200) (q := 3) (a := 9449) (b := 8928) (c := 7970)
      (d := 6352) (e := 4034) (by norm_num)
  · simpa using grid_stdTail_step (p := 125) (q := 4) (a := 9187) (b := 8440) (c := 7123)
      (d := 5073) (e := 2573) (by norm_num)
  · simpa using grid_stdTail_step (p := 75) (q := 5) (a := 8886) (b := 7896) (c := 6234)
      (d := 3886) (e := 1510) (by norm_num)
  · simpa using grid_stdTail_step (p := 40) (q := 6) (a := 8546) (b := 7303) (c := 5333)
      (d := 2844) (e := 808) (by norm_num)
  · simpa using grid_stdTail_step (p := 15) (q := 7) (a := 8167) (b := 6669) (c := 4447)
      (d := 1977) (e := 390) (by norm_num)
  · simpa using grid_stdTail_step (p := 5) (q := 8) (a := 7750) (b := 6006) (c := 3607)
      (d := 1301) (e := 169) (by norm_num)

private lemma integral_stdMax_ge_grid {m : ℕ} (hm : 0 < m) :
    kamathGridSum m ≤ ∫ x, stdMax hm x ∂(stdPi m) := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩ := grid_stdTail_ge
  have hcont : Continuous (fun t : ℝ ↦ kamathH m (stdTail t)) := by
    unfold kamathH; have := continuous_stdTail; fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ kamathH m (stdTail t)) volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  have hsplit : (∫ t in (0 : ℝ)..2, kamathH m (stdTail t)) =
      (∫ t in (0 : ℝ)..(1 / 4), kamathH m (stdTail t)) +
      (∫ t in (1 / 4 : ℝ)..(2 / 4), kamathH m (stdTail t)) +
      (∫ t in (2 / 4 : ℝ)..(3 / 4), kamathH m (stdTail t)) +
      (∫ t in (3 / 4 : ℝ)..(4 / 4), kamathH m (stdTail t)) +
      (∫ t in (4 / 4 : ℝ)..(5 / 4), kamathH m (stdTail t)) +
      (∫ t in (5 / 4 : ℝ)..(6 / 4), kamathH m (stdTail t)) +
      (∫ t in (6 / 4 : ℝ)..(7 / 4), kamathH m (stdTail t)) +
      (∫ t in (7 / 4 : ℝ)..(8 / 4), kamathH m (stdTail t)) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4)) (hi (1 / 4) (2 / 4))
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 / 4)) (hi (2 / 4) (3 / 4))
    have s3 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 / 4)) (hi (3 / 4) (4 / 4))
    have s4 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (4 / 4)) (hi (4 / 4) (5 / 4))
    have s5 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (5 / 4)) (hi (5 / 4) (6 / 4))
    have s6 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (6 / 4)) (hi (6 / 4) (7 / 4))
    have s7 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (7 / 4)) (hi (7 / 4) (8 / 4))
    have h84 : (8 / 4 : ℝ) = 2 := by norm_num
    rw [← h84]; linarith
  have b1 := kamathH_interval_ge (m := m) (a := 0) (by norm_num) (by norm_num) (by norm_num) hg1
  have b2 := kamathH_interval_ge (m := m) (a := 1 / 4) (by norm_num) (by norm_num) (by norm_num) hg2
  have b3 := kamathH_interval_ge (m := m) (a := 2 / 4) (by norm_num) (by norm_num) (by norm_num) hg3
  have b4 := kamathH_interval_ge (m := m) (a := 3 / 4) (by norm_num) (by norm_num) (by norm_num) hg4
  have b5 := kamathH_interval_ge (m := m) (a := 4 / 4) (by norm_num) (by norm_num) (by norm_num) hg5
  have b6 := kamathH_interval_ge (m := m) (a := 5 / 4) (by norm_num) (by norm_num) (by norm_num) hg6
  have b7 := kamathH_interval_ge (m := m) (a := 6 / 4) (by norm_num) (by norm_num) (by norm_num) hg7
  have b8 := kamathH_interval_ge (m := m) (a := 7 / 4) (by norm_num) (by norm_num) (by norm_num) hg8
  have hmain := integral_stdMax_ge_interval hm (b := 2) (by norm_num)
  dsimp only [kamathGridSum]; linarith

private lemma pi_mul_log_two_gt : (21774 / 10000 : ℝ) < Real.pi * Real.log 2 := by
  nlinarith [Real.pi_gt_d4, Real.log_two_gt_d9]

private lemma stdMax_kamath_range_of_grid {m lo hi : ℕ} {L : ℝ}
    (hlo_pos : 0 < lo) (hlo : lo ≤ m) (hhi : m ≤ hi) (hL0 : 0 ≤ L)
    (hhi_exp : (hi : ℝ) ≤ (1 + L / 4 + (L / 4) ^ 2 / 2 + (L / 4) ^ 3 / 6 + (L / 4) ^ 4 / 24) ^ 4)
    (hsq : L / (21774 / 10000 : ℝ) ≤ (kamathGridSum lo) ^ 2) :
    (1 / Real.sqrt (Real.pi * Real.log 2)) * Real.sqrt (Real.log (m : ℝ)) ≤
      ∫ x, stdMax (lt_of_lt_of_le hlo_pos hlo) x ∂(stdPi m) := by
  have hm_pos : 0 < m := lt_of_lt_of_le hlo_pos hlo
  have hS_lo_nn : 0 ≤ kamathGridSum lo := by
    have h : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ kamathH lo p :=
      fun _ h0 h1 ↦ kamathH_nonneg hlo_pos h0 h1
    dsimp only [kamathGridSum]
    linarith [h (395 / 1000) (by norm_num) (by norm_num),
      h (290 / 1000) (by norm_num) (by norm_num), h (200 / 1000) (by norm_num) (by norm_num),
      h (125 / 1000) (by norm_num) (by norm_num), h (75 / 1000) (by norm_num) (by norm_num),
      h (40 / 1000) (by norm_num) (by norm_num), h (15 / 1000) (by norm_num) (by norm_num),
      h (5 / 1000) (by norm_num) (by norm_num)]
  have hS_mono : kamathGridSum lo ≤ ∫ x, stdMax hm_pos x ∂(stdPi m) := by
    refine le_trans ?_ (integral_stdMax_ge_grid hm_pos)
    have h : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → kamathH lo p ≤ kamathH m p :=
      fun _ h0 h1 ↦ kamathH_mono_m hlo h0 h1
    dsimp only [kamathGridSum]
    linarith [h (395 / 1000) (by norm_num) (by norm_num),
      h (290 / 1000) (by norm_num) (by norm_num), h (200 / 1000) (by norm_num) (by norm_num),
      h (125 / 1000) (by norm_num) (by norm_num), h (75 / 1000) (by norm_num) (by norm_num),
      h (40 / 1000) (by norm_num) (by norm_num), h (15 / 1000) (by norm_num) (by norm_num),
      h (5 / 1000) (by norm_num) (by norm_num)]
  have hlog_m : Real.log (m : ℝ) ≤ L := by
    have hm_le_exp : (m : ℝ) ≤ Real.exp L :=
      le_trans (Nat.cast_le.mpr hhi) (le_trans hhi_exp (taylor4_pow4_le_exp hL0))
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hm_pos) hm_le_exp
    rwa [Real.log_exp] at h1
  have hpi_log2 : 0 < Real.pi * Real.log 2 := mul_pos Real.pi_pos (Real.log_pos one_lt_two)
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm_pos)
  have hrhs_le :
      (1 / Real.sqrt (Real.pi * Real.log 2)) * Real.sqrt (Real.log (m : ℝ)) ≤
        kamathGridSum lo := by
    have hsq_le : ((1 / Real.sqrt (Real.pi * Real.log 2)) * Real.sqrt (Real.log (m : ℝ))) ^ 2 ≤
        (kamathGridSum lo) ^ 2 := by
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hpi_log2.le, Real.sq_sqrt hlog_nn,
        inv_mul_eq_div]
      refine le_trans (div_le_div₀ hL0 hlog_m (by norm_num) pi_mul_log_two_gt.le) hsq
    have hnn_lhs : 0 ≤ (1 / Real.sqrt (Real.pi * Real.log 2)) * Real.sqrt (Real.log (m : ℝ)) :=
      mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    nlinarith only [hsq_le, hS_lo_nn, hnn_lhs]
  exact le_trans hrhs_le hS_mono

private lemma kamathH_ge_nat_exact {lo p c : ℕ} (hlo : 1 ≤ lo) (hp : p ≤ 1000) (hc : c ≤ 1000)
    (h : (1000 - p) ^ lo + p ^ lo ≤ (1000 - c) * 1000 ^ (lo - 1)) :
    (c : ℝ) / 1000 ≤ kamathH lo ((p : ℝ) / 1000) := by
  dsimp only [kamathH]
  have h1 : (1 - (p : ℝ) / 1000) ^ lo = (((1000 - p : ℕ) : ℝ) / 1000) ^ lo := by
    congr 1; rw [Nat.cast_sub hp]; norm_num; ring
  rw [h1, div_pow, div_pow]
  have hr : ((1000 - p : ℕ) : ℝ) ^ lo + (p : ℝ) ^ lo ≤
      ((1000 - c : ℕ) : ℝ) * (1000 : ℝ) ^ (lo - 1) := by exact_mod_cast h
  have h1000 : (1000 : ℝ) ^ lo = 1000 * (1000 : ℝ) ^ (lo - 1) := by
    conv_lhs => rw [show lo = lo - 1 + 1 by omega, pow_succ]
    ring
  have hc' : ((1000 - c : ℕ) : ℝ) = 1000 - (c : ℝ) := by rw [Nat.cast_sub hc]; norm_num
  rw [hc'] at hr
  have hpow_pos : (0 : ℝ) < (1000 : ℝ) ^ (lo - 1) := by positivity
  have hdiv : (((1000 - p : ℕ) : ℝ) ^ lo + (p : ℝ) ^ lo) / (1000 : ℝ) ^ lo ≤
      (1000 - (c : ℝ)) / 1000 := by
    rw [h1000, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hr]
  have hadd : (((1000 - p : ℕ) : ℝ) ^ lo) / (1000 : ℝ) ^ lo + (p : ℝ) ^ lo / (1000 : ℝ) ^ lo =
      (((1000 - p : ℕ) : ℝ) ^ lo + (p : ℝ) ^ lo) / (1000 : ℝ) ^ lo := (add_div _ _ _).symm
  linarith only [hdiv, hadd]

private lemma kamathH_ge_nat_taylor {lo p c D E : ℕ} (hlo5 : 5 ≤ lo) (hp : p ≤ 1000)
    (hD0 : 0 < D) (hcE : 10 * c + E ≤ 10000)
    (hD : D * 24 * 10 ^ 9 ≤ 24 * 10 ^ 12 + 24 * (lo * p) * 10 ^ 9 +
      12 * (lo * p) ^ 2 * 10 ^ 6 + 4 * (lo * p) ^ 3 * 10 ^ 3 + (lo * p) ^ 4)
    (hE : p ^ 5 ≤ E * 10 ^ 11)
    (hfin : 10000000 ≤ (10000 - 10 * c - E) * D) :
    (c : ℝ) / 1000 ≤ kamathH lo ((p : ℝ) / 1000) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) / 1000 := by positivity
  have hp1 : (p : ℝ) / 1000 ≤ 1 := by
    have : (p : ℝ) ≤ 1000 := by exact_mod_cast hp
    linarith only [this]
  have hbase := kamathH_ge_taylor4 hlo5 hp0 hp1
  set u := (lo : ℝ) * ((p : ℝ) / 1000)
  have hDr : (D : ℝ) / 1000 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
    have hD' : (D : ℝ) * 24 * 10 ^ 9 ≤ 24 * 10 ^ 12 + 24 * ((lo : ℝ) * (p : ℝ)) * 10 ^ 9 +
        12 * ((lo : ℝ) * (p : ℝ)) ^ 2 * 10 ^ 6 + 4 * ((lo : ℝ) * (p : ℝ)) ^ 3 * 10 ^ 3 +
        ((lo : ℝ) * (p : ℝ)) ^ 4 := by exact_mod_cast hD
    have hu : (lo : ℝ) * (p : ℝ) = 1000 * u := by dsimp only [u]; ring
    rw [hu] at hD'
    nlinarith only [hD']
  have hDpos : (0 : ℝ) < (D : ℝ) / 1000 := by positivity
  have hinv : 1 / (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) ≤ 1000 / (D : ℝ) := by
    rw [one_div, show (1000 : ℝ) / (D : ℝ) = ((D : ℝ) / 1000)⁻¹ by field_simp]
    exact inv_anti₀ hDpos hDr
  have hEr : ((p : ℝ) / 1000) ^ 5 ≤ (E : ℝ) / 10000 := by
    have hE' : (p : ℝ) ^ 5 ≤ (E : ℝ) * 10 ^ 11 := by exact_mod_cast hE
    rw [div_pow]
    linarith only [hE']
  have hfinr : (c : ℝ) / 1000 ≤ 1 - 1000 / (D : ℝ) - (E : ℝ) / 10000 := by
    have hfin' : (10000000 : ℝ) ≤ ((10000 - 10 * c - E : ℕ) : ℝ) * (D : ℝ) := by
      exact_mod_cast hfin
    have hsub : ((10000 - 10 * c - E : ℕ) : ℝ) = 10000 - 10 * (c : ℝ) - (E : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub] at hfin'
    have hDpos' : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD0
    have hdiv : (1000 : ℝ) / (D : ℝ) ≤ (10000 - 10 * (c : ℝ) - (E : ℝ)) / 10000 := by
      rw [div_le_div_iff₀ hDpos' (by norm_num)]
      linarith only [hfin']
    linarith only [hdiv]
  linarith only [hbase, hinv, hEr, hfinr]

private lemma taylor4_pow4_ge_nat {hi L a : ℕ}
    (ha : a * (24 * 400 ^ 4) ≤ 1000 * (24 * 400 ^ 4 + 24 * L * 400 ^ 3 +
      12 * L ^ 2 * 400 ^ 2 + 4 * L ^ 3 * 400 + L ^ 4))
    (hhi : hi * 10 ^ 12 ≤ a ^ 4) :
    (hi : ℝ) ≤ (1 + ((L : ℝ) / 100) / 4 + (((L : ℝ) / 100) / 4) ^ 2 / 2 +
      (((L : ℝ) / 100) / 4) ^ 3 / 6 + (((L : ℝ) / 100) / 4) ^ 4 / 24) ^ 4 := by
  have har : (a : ℝ) / 1000 ≤ 1 + ((L : ℝ) / 100) / 4 + (((L : ℝ) / 100) / 4) ^ 2 / 2 +
      (((L : ℝ) / 100) / 4) ^ 3 / 6 + (((L : ℝ) / 100) / 4) ^ 4 / 24 := by
    have ha' : (a : ℝ) * (24 * 400 ^ 4) ≤ 1000 * (24 * 400 ^ 4 + 24 * (L : ℝ) * 400 ^ 3 +
        12 * (L : ℝ) ^ 2 * 400 ^ 2 + 4 * (L : ℝ) ^ 3 * 400 + (L : ℝ) ^ 4) := by exact_mod_cast ha
    linarith only [ha']
  have hhir : (hi : ℝ) ≤ ((a : ℝ) / 1000) ^ 4 := by
    have hhi' : (hi : ℝ) * 10 ^ 12 ≤ (a : ℝ) ^ 4 := by exact_mod_cast hhi
    rw [div_pow]
    linarith only [hhi']
  exact le_trans hhir (pow_le_pow_left₀ (by positivity) har 4)

private lemma sum_sq_ge_nat {lo L c1 c2 c3 c4 c5 c6 c7 c8 : ℕ}
    (h1 : (c1 : ℝ) / 1000 ≤ kamathH lo (395 / 1000))
    (h2 : (c2 : ℝ) / 1000 ≤ kamathH lo (290 / 1000))
    (h3 : (c3 : ℝ) / 1000 ≤ kamathH lo (200 / 1000))
    (h4 : (c4 : ℝ) / 1000 ≤ kamathH lo (125 / 1000))
    (h5 : (c5 : ℝ) / 1000 ≤ kamathH lo (75 / 1000))
    (h6 : (c6 : ℝ) / 1000 ≤ kamathH lo (40 / 1000))
    (h7 : (c7 : ℝ) / 1000 ≤ kamathH lo (15 / 1000))
    (h8 : (c8 : ℝ) / 1000 ≤ kamathH lo (5 / 1000))
    (hfin : L * 1600000000 ≤ 21774 * (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8) ^ 2) :
    ((L : ℝ) / 100) / (21774 / 10000 : ℝ) ≤ (kamathGridSum lo) ^ 2 := by
  set S : ℝ := ((c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 : ℕ) : ℝ)
  have hS_le : S / 4000 ≤ kamathGridSum lo := by
    have hS' : S = (c1 : ℝ) + c2 + c3 + c4 + c5 + c6 + c7 + c8 := by
      dsimp only [S]; push_cast; ring
    dsimp only [kamathGridSum]
    linarith only [hS', h1, h2, h3, h4, h5, h6, h7, h8]
  have hfinr : ((L : ℝ) / 100) / (21774 / 10000 : ℝ) ≤ (S / 4000) ^ 2 := by
    have hfin' : (L : ℝ) * 1600000000 ≤ 21774 * S ^ 2 := by
      dsimp only [S]
      exact_mod_cast hfin
    nlinarith only [hfin']
  have hS_nn : 0 ≤ S / 4000 := by positivity
  nlinarith only [hS_le, hS_nn, hfinr]

private lemma kamathH_ge_nat_taylor8 {lo L c1 c2 c3 c4 c5 c6 c7 c8 D1 D2 D3 D4 D5 D6 D7 D8 : ℕ}
    (hlo5 : 5 ≤ lo)
    (hD : D1 > 0 ∧ D2 > 0 ∧ D3 > 0 ∧ D4 > 0 ∧ D5 > 0 ∧ D6 > 0 ∧ D7 > 0 ∧ D8 > 0)
    (hc : 10 * c1 + 97 ≤ 10000 ∧ 10 * c2 + 21 ≤ 10000 ∧ 10 * c3 + 4 ≤ 10000 ∧
      10 * c4 + 1 ≤ 10000 ∧ 10 * c5 + 1 ≤ 10000 ∧ 10 * c6 + 1 ≤ 10000 ∧
      10 * c7 + 1 ≤ 10000 ∧ 10 * c8 + 1 ≤ 10000)
    (h1 : D1 * 24 * 10 ^ 9 ≤ 24 * 10 ^ 12 + 24 * (lo * 395) * 10 ^ 9 +
      12 * (lo * 395) ^ 2 * 10 ^ 6 + 4 * (lo * 395) ^ 3 * 10 ^ 3 + (lo * 395) ^ 4)
    (h2 : D2 * 24 * 10 ^ 9 ≤ 24 * 10 ^ 12 + 24 * (lo * 290) * 10 ^ 9 +
      12 * (lo * 290) ^ 2 * 10 ^ 6 + 4 * (lo * 290) ^ 3 * 10 ^ 3 + (lo * 290) ^ 4)
    (h3 : D3 * 24 * 10 ^ 9 ≤ 24 * 10 ^ 12 + 24 * (lo * 200) * 10 ^ 9 +
      12 * (lo * 200) ^ 2 * 10 ^ 6 + 4 * (lo * 200) ^ 3 * 10 ^ 3 + (lo * 200) ^ 4)
    (h4 : D4 * 24 * 10 ^ 9 ≤ 24 * 10 ^ 12 + 24 * (lo * 125) * 10 ^ 9 +
      12 * (lo * 125) ^ 2 * 10 ^ 6 + 4 * (lo * 125) ^ 3 * 10 ^ 3 + (lo * 125) ^ 4)
    (h5 : D5 * 24 * 10 ^ 9 ≤ 24 * 10 ^ 12 + 24 * (lo * 75) * 10 ^ 9 +
      12 * (lo * 75) ^ 2 * 10 ^ 6 + 4 * (lo * 75) ^ 3 * 10 ^ 3 + (lo * 75) ^ 4)
    (h6 : D6 * 24 * 10 ^ 9 ≤ 24 * 10 ^ 12 + 24 * (lo * 40) * 10 ^ 9 +
      12 * (lo * 40) ^ 2 * 10 ^ 6 + 4 * (lo * 40) ^ 3 * 10 ^ 3 + (lo * 40) ^ 4)
    (h7 : D7 * 24 * 10 ^ 9 ≤ 24 * 10 ^ 12 + 24 * (lo * 15) * 10 ^ 9 +
      12 * (lo * 15) ^ 2 * 10 ^ 6 + 4 * (lo * 15) ^ 3 * 10 ^ 3 + (lo * 15) ^ 4)
    (h8 : D8 * 24 * 10 ^ 9 ≤ 24 * 10 ^ 12 + 24 * (lo * 5) * 10 ^ 9 +
      12 * (lo * 5) ^ 2 * 10 ^ 6 + 4 * (lo * 5) ^ 3 * 10 ^ 3 + (lo * 5) ^ 4)
    (hf : 10000000 ≤ (10000 - 10 * c1 - 97) * D1 ∧ 10000000 ≤ (10000 - 10 * c2 - 21) * D2 ∧
      10000000 ≤ (10000 - 10 * c3 - 4) * D3 ∧ 10000000 ≤ (10000 - 10 * c4 - 1) * D4 ∧
      10000000 ≤ (10000 - 10 * c5 - 1) * D5 ∧ 10000000 ≤ (10000 - 10 * c6 - 1) * D6 ∧
      10000000 ≤ (10000 - 10 * c7 - 1) * D7 ∧ 10000000 ≤ (10000 - 10 * c8 - 1) * D8)
    (hsum : L * 1600000000 ≤ 21774 * (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8) ^ 2) :
    ((L : ℝ) / 100) / (21774 / 10000 : ℝ) ≤ (kamathGridSum lo) ^ 2 :=
  sum_sq_ge_nat
    (kamathH_ge_nat_taylor hlo5 (by norm_num) hD.1 hc.1 h1 (by norm_num) hf.1)
    (kamathH_ge_nat_taylor hlo5 (by norm_num) hD.2.1 hc.2.1 h2 (by norm_num) hf.2.1)
    (kamathH_ge_nat_taylor hlo5 (by norm_num) hD.2.2.1 hc.2.2.1 h3 (by norm_num) hf.2.2.1)
    (kamathH_ge_nat_taylor hlo5 (by norm_num) hD.2.2.2.1 hc.2.2.2.1 h4 (by norm_num) hf.2.2.2.1)
    (kamathH_ge_nat_taylor hlo5 (by norm_num) hD.2.2.2.2.1 hc.2.2.2.2.1 h5 (by norm_num)
      hf.2.2.2.2.1)
    (kamathH_ge_nat_taylor hlo5 (by norm_num) hD.2.2.2.2.2.1 hc.2.2.2.2.2.1 h6 (by norm_num)
      hf.2.2.2.2.2.1)
    (kamathH_ge_nat_taylor hlo5 (by norm_num) hD.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 h7 (by norm_num)
      hf.2.2.2.2.2.2.1)
    (kamathH_ge_nat_taylor hlo5 (by norm_num) hD.2.2.2.2.2.2.2 hc.2.2.2.2.2.2.2 h8 (by norm_num)
      hf.2.2.2.2.2.2.2)
    hsum

private lemma kamathH_ge_nat_exact8 {lo L c1 c2 c3 c4 c5 c6 c7 c8 : ℕ} (hlo : 1 ≤ lo)
    (hc : c1 ≤ 1000 ∧ c2 ≤ 1000 ∧ c3 ≤ 1000 ∧ c4 ≤ 1000 ∧
      c5 ≤ 1000 ∧ c6 ≤ 1000 ∧ c7 ≤ 1000 ∧ c8 ≤ 1000)
    (h1 : (1000 - 395) ^ lo + 395 ^ lo ≤ (1000 - c1) * 1000 ^ (lo - 1))
    (h2 : (1000 - 290) ^ lo + 290 ^ lo ≤ (1000 - c2) * 1000 ^ (lo - 1))
    (h3 : (1000 - 200) ^ lo + 200 ^ lo ≤ (1000 - c3) * 1000 ^ (lo - 1))
    (h4 : (1000 - 125) ^ lo + 125 ^ lo ≤ (1000 - c4) * 1000 ^ (lo - 1))
    (h5 : (1000 - 75) ^ lo + 75 ^ lo ≤ (1000 - c5) * 1000 ^ (lo - 1))
    (h6 : (1000 - 40) ^ lo + 40 ^ lo ≤ (1000 - c6) * 1000 ^ (lo - 1))
    (h7 : (1000 - 15) ^ lo + 15 ^ lo ≤ (1000 - c7) * 1000 ^ (lo - 1))
    (h8 : (1000 - 5) ^ lo + 5 ^ lo ≤ (1000 - c8) * 1000 ^ (lo - 1))
    (hsum : L * 1600000000 ≤ 21774 * (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8) ^ 2) :
    ((L : ℝ) / 100) / (21774 / 10000 : ℝ) ≤ (kamathGridSum lo) ^ 2 :=
  sum_sq_ge_nat
    (kamathH_ge_nat_exact hlo (by norm_num) hc.1 h1)
    (kamathH_ge_nat_exact hlo (by norm_num) hc.2.1 h2)
    (kamathH_ge_nat_exact hlo (by norm_num) hc.2.2.1 h3)
    (kamathH_ge_nat_exact hlo (by norm_num) hc.2.2.2.1 h4)
    (kamathH_ge_nat_exact hlo (by norm_num) hc.2.2.2.2.1 h5)
    (kamathH_ge_nat_exact hlo (by norm_num) hc.2.2.2.2.2.1 h6)
    (kamathH_ge_nat_exact hlo (by norm_num) hc.2.2.2.2.2.2.1 h7)
    (kamathH_ge_nat_exact hlo (by norm_num) hc.2.2.2.2.2.2.2 h8)
    hsum

private lemma stdMax_kamath_mid {m : ℕ} (hm5 : 5 ≤ m) (hm99 : m ≤ 99) :
    (1 / Real.sqrt (Real.pi * Real.log 2)) * Real.sqrt (Real.log (m : ℝ)) ≤
      ∫ x, stdMax (by omega : 0 < m) x ∂(stdPi m) := by
  by_cases h5 : m ≤ 5
  · exact stdMax_kamath_range_of_grid (lo := 5) (hi := 5) (L := (162 : ℕ) / 100)
      (by omega) (by omega) h5 (by positivity)
      (taylor4_pow4_ge_nat (a := 1499) (by norm_num) (by norm_num))
      (kamathH_ge_nat_exact8 (L := 162) (c1 := 909) (c2 := 817) (c3 := 672) (c4 := 487)
        (c5 := 322) (c6 := 184) (c7 := 72) (c8 := 24) (by omega) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
  · by_cases h6 : m ≤ 6
    · exact stdMax_kamath_range_of_grid (lo := 6) (hi := 6) (L := (180 : ℕ) / 100)
        (by omega) (by omega) h6 (by positivity)
        (taylor4_pow4_ge_nat (a := 1568) (by norm_num) (by norm_num))
        (kamathH_ge_nat_exact8 (L := 180) (c1 := 947) (c2 := 871) (c3 := 737) (c4 := 551)
          (c5 := 373) (c6 := 217) (c7 := 86) (c8 := 29) (by omega) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num))
    · by_cases h8 : m ≤ 8
      · exact stdMax_kamath_range_of_grid (lo := 7) (hi := 8) (L := (209 : ℕ) / 100)
          (by omega) (by omega) h8 (by positivity)
          (taylor4_pow4_ge_nat (a := 1685) (by norm_num) (by norm_num))
          (kamathH_ge_nat_exact8 (L := 209) (c1 := 968) (c2 := 908) (c3 := 790) (c4 := 607)
            (c5 := 420) (c6 := 248) (c7 := 100) (c8 := 34) (by omega) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num))
      · by_cases h11 : m ≤ 11
        · exact stdMax_kamath_range_of_grid (lo := 9) (hi := 11) (L := (242 : ℕ) / 100)
            (by omega) (by omega) h11 (by positivity)
            (taylor4_pow4_ge_nat (a := 1830) (by norm_num) (by norm_num))
            (kamathH_ge_nat_taylor8 (L := 242) (c1 := 950) (c2 := 913) (c3 := 828) (c4 := 673)
              (c5 := 490) (c6 := 302) (c7 := 125) (c8 := 43) (D1 := 25017) (D2 := 11912)
              (D3 := 5829) (D4 := 3061) (D5 := 1962) (D6 := 1433) (D7 := 1144) (D8 := 1046)
              (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num))
        · by_cases h18 : m ≤ 18
          · exact stdMax_kamath_range_of_grid (lo := 12) (hi := 18) (L := (291 : ℕ) / 100)
              (by omega) (by omega) h18 (by positivity)
              (taylor4_pow4_ge_nat (a := 2067) (by norm_num) (by norm_num))
              (kamathH_ge_nat_taylor8 (L := 291) (c1 := 972) (c2 := 955) (c3 := 899) (c4 := 772)
                (c5 := 592) (c6 := 380) (c7 := 164) (c8 := 57) (D1 := 55756) (D2 := 23670)
                (D3 := 9966) (D4 := 4398) (D5 := 2453) (D6 := 1615) (D7 := 1197) (D8 := 1061)
                (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num))
          · by_cases h35 : m ≤ 35
            · exact stdMax_kamath_range_of_grid (lo := 19) (hi := 35) (L := (358 : ℕ) / 100)
                (by omega) (by omega) h35 (by positivity)
                (taylor4_pow4_ge_nat (a := 2441) (by norm_num) (by norm_num))
                (kamathH_ge_nat_taylor8 (L := 358) (c1 := 986) (c2 := 986) (c3 := 966) (c4 := 897)
                  (c5 := 755) (c6 := 531) (c7 := 247) (c8 := 89) (D1 := 239308) (D2 := 87976)
                  (D3 := 29853) (D4 := 9753) (D5 := 4094) (D6 := 2135) (D7 := 1329) (D8 := 1099)
                  (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num))
            · by_cases h70 : m ≤ 70
              · exact stdMax_kamath_range_of_grid (lo := 36) (hi := 70) (L := (428 : ℕ) / 100)
                  (by omega) (by omega) h70 (by positivity)
                  (taylor4_pow4_ge_nat (a := 2901) (by norm_num) (by norm_num))
                  (kamathH_ge_nat_taylor8 (L := 428) (c1 := 989) (c2 := 996) (c3 := 994) (c4 := 979)
                    (c5 := 922) (c6 := 759) (c7 := 416) (c8 := 164) (D1 := 2299234) (D2 := 750569)
                    (D3 := 208302) (D4 := 47898) (D5 := 12839) (D6 := 4153) (D7 := 1715)
                    (D8 := 1197) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num))
              · exact stdMax_kamath_range_of_grid (lo := 71) (hi := 99) (L := (465 : ℕ) / 100)
                  (by omega) (by omega) hm99 (by positivity)
                  (taylor4_pow4_ge_nat (a := 3176) (by norm_num) (by norm_num))
                  (kamathH_ge_nat_taylor8 (L := 465) (c1 := 990) (c2 := 997) (c3 := 999) (c4 := 997)
                    (c5 := 987) (c6 := 930) (c7 := 653) (c8 := 298) (D1 := 29874345)
                    (D2 := 9177245) (D3 := 2287346) (D4 := 424266) (D5 := 79170) (D6 := 14401)
                    (D7 := 2887) (D8 := 1426) (by omega) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private lemma stdMax_kamath_large {m : ℕ} (hm100 : 100 ≤ m) :
    (1 / Real.sqrt (Real.pi * Real.log 2)) * Real.sqrt (Real.log (m : ℝ)) ≤
      ∫ x, stdMax (by omega : 0 < m) x ∂(stdPi m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge : (100 : ℝ) ≤ m := by exact_mod_cast hm100
  have hlog100 : (23 / 5 : ℝ) ≤ Real.log (100 : ℝ) := by
    have he := Real.exp_one_lt_d9
    have hpow : Real.exp 23 < (100 : ℝ) ^ 5 := by
      have h1 : Real.exp 23 = (Real.exp 1) ^ 23 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      set a := Real.exp 1
      have ha0 : 0 ≤ a := (Real.exp_pos 1).le
      have ha1 : a ≤ 27183 / 10000 := by linarith
      have ha2 : a ^ 2 ≤ 739 / 100 :=
        le_trans (pow_le_pow_left₀ ha0 ha1 2) (by norm_num)
      have ha4 : a ^ 4 ≤ 5462 / 100 := by
        have : a ^ 4 = (a ^ 2) ^ 2 := by ring
        rw [this]; exact le_trans (pow_le_pow_left₀ (by positivity) ha2 2) (by norm_num)
      have ha8 : a ^ 8 ≤ 2984 := by
        have : a ^ 8 = (a ^ 4) ^ 2 := by ring
        rw [this]; exact le_trans (pow_le_pow_left₀ (by positivity) ha4 2) (by norm_num)
      have ha16 : a ^ 16 ≤ 8905000 := by
        have : a ^ 16 = (a ^ 8) ^ 2 := by ring
        rw [this]; exact le_trans (pow_le_pow_left₀ (by positivity) ha8 2) (by norm_num)
      have h23 : a ^ 23 = a ^ 16 * a ^ 4 * a ^ 2 * a := by ring
      rw [h23]
      have hm1 : a ^ 16 * a ^ 4 ≤ 8905000 * (5462 / 100) :=
        mul_le_mul ha16 ha4 (by positivity) (by norm_num)
      have hm2 : a ^ 16 * a ^ 4 * a ^ 2 ≤ 8905000 * (5462 / 100) * (739 / 100) :=
        mul_le_mul hm1 ha2 (by positivity) (by norm_num)
      have hm3 : a ^ 16 * a ^ 4 * a ^ 2 * a ≤
          8905000 * (5462 / 100) * (739 / 100) * (27183 / 10000) :=
        mul_le_mul hm2 ha1 ha0 (by norm_num)
      linarith [show (8905000 : ℝ) * (5462 / 100) * (739 / 100) * (27183 / 10000) < (100 : ℝ) ^ 5
        by norm_num]
    have hlog := Real.log_lt_log (Real.exp_pos 23) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hlogm : (23 / 5 : ℝ) ≤ Real.log (m : ℝ) :=
    le_trans hlog100 (Real.log_le_log (by norm_num) hm_ge)
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hlog4 : Real.log (4 : ℝ) < 139 / 100 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog_m4 : Real.log ((m : ℝ) / 4) = Real.log (m : ℝ) - Real.log 4 :=
    Real.log_div hm_pos.ne' (by norm_num)
  have harg_pos : 0 < 2 * Real.log ((m : ℝ) / 4) + 16 / 25 := by linarith
  set x1 := Real.sqrt (2 * Real.log ((m : ℝ) / 4) + 16 / 25) - 4 / 5
  have hx1_pos : 0 < x1 := by
    have hgt : (4 / 5 : ℝ) < Real.sqrt (2 * Real.log ((m : ℝ) / 4) + 16 / 25) := by
      calc (4 / 5 : ℝ) = Real.sqrt ((4 / 5 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
           _ < Real.sqrt (2 * Real.log ((m : ℝ) / 4) + 16 / 25) :=
             Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    dsimp only [x1]
    linarith
  have hx1_quad : -(x1 ^ 2) / 2 - (4 / 5 : ℝ) * x1 = -Real.log ((m : ℝ) / 4) := by
    have hsq : (x1 + 4 / 5) ^ 2 = 2 * Real.log ((m : ℝ) / 4) + 16 / 25 := by
      have : x1 + 4 / 5 = Real.sqrt (2 * Real.log ((m : ℝ) / 4) + 16 / 25) := by
        dsimp only [x1]; ring
      rw [this, Real.sq_sqrt harg_pos.le]
    linarith [show (x1 + 4 / 5) ^ 2 = x1 ^ 2 + 8 / 5 * x1 + 16 / 25 by ring]
  set p := (2 : ℝ) / (m : ℝ)
  have hp_tail : p ≤ stdTail x1 := by
    have h1 := stdTail_ge_half_exp hx1_pos.le
    rw [hx1_quad, Real.exp_neg, Real.exp_log (by positivity : 0 < (m : ℝ) / 4)] at h1
    have heq : (1 / 2 : ℝ) * ((m : ℝ) / 4)⁻¹ = p := by
      dsimp only [p]; field_simp [hm_pos.ne']; ring
    linarith
  have hH_ge : (6 / 7 - 1 / 2500 : ℝ) ≤ kamathH m p := by
    have hp0 : 0 ≤ p := by positivity
    have hp_le : p ≤ 1 / 50 := by
      dsimp only [p]; rw [div_le_iff₀ hm_pos]; linarith
    have h1p : (1 - p) ^ m ≤ 1 / 7 := by
      have h1 : (1 - p) ^ m ≤ Real.exp (-2) := by
        have hle : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
        calc (1 - p) ^ m ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ (by linarith) hle m
             _ = Real.exp ((m : ℝ) * -p) := (Real.exp_nat_mul _ m).symm
             _ = Real.exp (-2) := by congr 1; dsimp only [p]; field_simp [hm_pos.ne']
      have h7 : (7 : ℝ) ≤ Real.exp 2 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      rw [Real.exp_neg] at h1
      exact le_trans h1 (by rw [one_div]; exact inv_anti₀ (by norm_num) h7)
    have hpm : p ^ m ≤ 1 / 2500 := by
      calc p ^ m ≤ p ^ 2 := pow_le_pow_of_le_one hp0 (by linarith) (by omega)
           _ ≤ (1 / 50 : ℝ) ^ 2 := pow_le_pow_left₀ hp0 hp_le 2
           _ = 1 / 2500 := by norm_num
    dsimp only [kamathH]
    linarith
  have hstep : x1 * (6 / 7 - 1 / 2500 : ℝ) ≤ ∫ x, stdMax (by omega : 0 < m) x ∂(stdPi m) := by
    have h1 := kamathH_interval_ge (m := m) (a := 0) (b := x1) (p := p)
      le_rfl hx1_pos.le (by positivity) hp_tail
    have h2 := integral_stdMax_ge_interval (by omega : 0 < m) hx1_pos.le
    rw [sub_zero] at h1
    have h3 : x1 * (6 / 7 - 1 / 2500 : ℝ) ≤ x1 * kamathH m p :=
      mul_le_mul_of_nonneg_left hH_ge hx1_pos.le
    linarith
  have hx1_ratio : (85 / 100 : ℝ) * Real.sqrt (Real.log (m : ℝ)) ≤ x1 := by
    have hlow1 : (152 / 100 : ℝ) * Real.log (m : ℝ) ≤ 2 * Real.log ((m : ℝ) / 4) + 16 / 25 := by
      rw [hlog_m4]
      linarith only [hlogm, hlog4]
    have hsq1 : (123 / 100 : ℝ) * Real.sqrt (Real.log (m : ℝ)) ≤
        Real.sqrt (2 * Real.log ((m : ℝ) / 4) + 16 / 25) := by
      calc (123 / 100 : ℝ) * Real.sqrt (Real.log (m : ℝ))
            = Real.sqrt ((123 / 100 : ℝ) ^ 2) * Real.sqrt (Real.log (m : ℝ)) := by
              rw [Real.sqrt_sq (by norm_num)]
           _ = Real.sqrt ((123 / 100 : ℝ) ^ 2 * Real.log (m : ℝ)) :=
              (Real.sqrt_mul (by norm_num) _).symm
           _ ≤ Real.sqrt (2 * Real.log ((m : ℝ) / 4) + 16 / 25) :=
              Real.sqrt_le_sqrt (by linarith only [hlow1, hlogm_pos])
    have hsq2 : (4 / 5 : ℝ) ≤ (38 / 100 : ℝ) * Real.sqrt (Real.log (m : ℝ)) := by
      have h1 : (4 / 5 : ℝ) ^ 2 ≤ ((38 / 100 : ℝ) * Real.sqrt (Real.log (m : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlogm_pos.le]
        linarith only [hlogm]
      have hnn := Real.sqrt_nonneg (Real.log (m : ℝ))
      nlinarith only [h1, hnn]
    dsimp only [x1]
    linarith only [hsq1, hsq2]
  have hconst : (1 / Real.sqrt (Real.pi * Real.log 2)) ≤ (85 / 100 : ℝ) * (6 / 7 - 1 / 2500) := by
    have hpi_log2 : 0 < Real.pi * Real.log 2 := mul_pos Real.pi_pos (Real.log_pos one_lt_two)
    have hsq : (1 / Real.sqrt (Real.pi * Real.log 2)) ^ 2 ≤
        ((85 / 100 : ℝ) * (6 / 7 - 1 / 2500)) ^ 2 := by
      rw [one_div, inv_pow, Real.sq_sqrt hpi_log2.le]
      have h1 : (Real.pi * Real.log 2)⁻¹ ≤ (21774 / 10000 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) pi_mul_log_two_gt.le
      linarith [show (21774 / 10000 : ℝ)⁻¹ ≤ ((85 / 100 : ℝ) * (6 / 7 - 1 / 2500)) ^ 2 by norm_num]
    have hnn := one_div_nonneg.mpr (Real.sqrt_nonneg (Real.pi * Real.log 2))
    nlinarith only [hsq, hnn]
  calc (1 / Real.sqrt (Real.pi * Real.log 2)) * Real.sqrt (Real.log (m : ℝ))
        ≤ ((85 / 100 : ℝ) * (6 / 7 - 1 / 2500)) * Real.sqrt (Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)
       _ = ((85 / 100 : ℝ) * Real.sqrt (Real.log (m : ℝ))) * (6 / 7 - 1 / 2500) := by ring
       _ ≤ x1 * (6 / 7 - 1 / 2500) := mul_le_mul_of_nonneg_right hx1_ratio (by norm_num)
       _ ≤ ∫ x, stdMax (by omega : 0 < m) x ∂(stdPi m) := hstep

/-! ### Supplementary Lemma 2: Kamath expected maximum lower bound -/

/-- **Kamath lower bound on the expected maximum of i.i.d. centered Gaussians**
(Supplementary Lemma 2, `supp:lemma:Emax`, `main.tex:1023-1030`).

For `m ≥ 1`, `σ ≥ 0`, and i.i.d. random variables `X : Fin m → Ω → ℝ` with
`X i ~ N(0, σ²)` on a probability space `(Ω, P)`, setting `Y ω = max_i X i ω`,
`(1 / √(π log 2)) * σ * √(log m) ≤ E[Y]`. -/
theorem kamath_expectation_max_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 ≤ σ)
    {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let Y : Ω → ℝ := fun ω ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ X i ω)
    (1 / Real.sqrt (Real.pi * Real.log 2)) * σ * Real.sqrt (Real.log (m : ℝ)) ≤
      ∫ ω, Y ω ∂P := by
  intro Y
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · -- Degenerate case `σ = 0`: every `X i` is `0` a.s., so `Y = 0` a.s.
    have hzero : ∀ i : Fin m, X i =ᵐ[P] 0 := fun i ↦ by
      have hdirac : P.map (X i) = Measure.dirac 0 := by
        have hzero_nn : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = (0 : ℝ≥0) :=
          Subtype.ext (by norm_num)
        rw [(hlaw i).map_eq, hzero_nn]
        exact gaussianReal_zero_var 0
      have h0 : P {ω | X i ω ≠ 0} = 0 := by
        have hmeas : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
        have h1 : P (X i ⁻¹' {0}ᶜ) = (P.map (X i)) {0}ᶜ :=
          (Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable hmeas).symm
        rw [hdirac, Measure.dirac_apply' _ hmeas] at h1
        change P (X i ⁻¹' {0}ᶜ) = 0
        simpa using h1
      filter_upwards [ae_iff.mpr h0] with ω hω
      simpa using hω
    have hY0 : Y =ᵐ[P] 0 := by
      have hall : ∀ᵐ ω ∂P, ∀ i : Fin m, X i ω = 0 := ae_all_iff.mpr hzero
      filter_upwards [hall] with ω hω
      dsimp only [Y]
      simp_rw [hω]
      exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ : Fin m ↦ (0 : ℝ)) (Finset.mem_univ ⟨0, hm⟩))
    rw [integral_congr_ae hY0]
    simp
  · -- Non-degenerate case `σ > 0`: rescale to `stdPi m`.
    have hstd : (1 / Real.sqrt (Real.pi * Real.log 2)) * Real.sqrt (Real.log (m : ℝ)) ≤
        ∫ x, stdMax hm x ∂(stdPi m) := by
      by_cases h4 : m ≤ 4
      · exact stdMax_kamath_small hm h4
      · by_cases h99 : m ≤ 99
        · exact stdMax_kamath_mid (by omega) h99
        · exact stdMax_kamath_large (by omega)
    have hX_map : P.map (fun ω i ↦ X i ω) = (stdPi m).map (fun x : Fin m → ℝ ↦ σ • x) := by
      have hpi : P.map (fun ω i ↦ X i ω) =
          Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) := by
        rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hlaw i).aemeasurable)).mp hindep]
        congr 1
        funext i
        exact (hlaw i).map_eq
      rw [hpi]
      have hscale : (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) =
          (gaussianReal 0 1).map (fun r : ℝ ↦ σ * r) := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · simp
        · apply Subtype.ext; simp
      have hpi_map : (stdPi m).map (fun (x : Fin m → ℝ) (i : Fin m) ↦ σ * x i) =
          Measure.pi (fun _ : Fin m ↦ (gaussianReal 0 1).map (fun r : ℝ ↦ σ * r)) :=
        stdPi_map_pi (f := fun _ r ↦ σ * r) fun _ ↦
          (measurable_const.mul measurable_id).aemeasurable
      rw [show (fun x : Fin m → ℝ ↦ σ • x) = fun x i ↦ σ * x i from rfl, hpi_map, hscale]
    have hM_scale : ∀ x : Fin m → ℝ, stdMax hm (σ • x) = σ * stdMax hm x := fun x ↦ by
      change Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ σ * x i) =
        σ * Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ i)) hσ_pos.le
      · obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
        rw [hi0]
        exact Finset.le_sup' (fun i ↦ σ * x i) (Finset.mem_univ i0)
    have hX_aemeas : AEMeasurable (fun ω i ↦ X i ω) P :=
      AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
    have hEY : (∫ ω, Y ω ∂P) = σ * ∫ x, stdMax hm x ∂(stdPi m) := by
      have h1 : (∫ ω, Y ω ∂P) = ∫ x, stdMax hm x ∂(P.map (fun ω i ↦ X i ω)) :=
        (integral_map hX_aemeas (continuous_stdMax hm).aestronglyMeasurable).symm
      rw [h1, hX_map, integral_map (by fun_prop) (continuous_stdMax hm).aestronglyMeasurable]
      simp_rw [hM_scale]
      rw [integral_const_mul]
    rw [hEY]
    have hmul := mul_le_mul_of_nonneg_left hstd hσ_pos.le
    linarith

end Papers.arxiv_2607_27181
