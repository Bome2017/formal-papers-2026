module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.ContinuousSpectrum

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# Continuous-Spectrum Continuity, DOOT Identities, and Resolution of Unity

Formalization of the continuity of $\mathcal{V}^{(p,q)}(\zeta)$ and $|\tilde{z}\rangle$, the
continuous DOOT integral identity, the logarithmic-cover continuous coherent states, and the
continuous-spectrum resolution of unity via Plancherel/Fourier theory from Section 2 of Bera, Das,
and Banerjee (`arXiv:2602.23764v1`, lines 256–279), under standard Lean axioms.

## Source correspondence
- `main.tex`: Section 2 (lines 256–279).

## Formalization Notes
None.
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped BigOperators Nat ComplexOrder FourierTransform

namespace Papers.arxiv_2602_23764

private abbrev toComplexVecR {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ := fun i ↦ (v i : ℂ)
private lemma complex_sq_sqrt' (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  rcases eq_or_ne z 0 with rfl | hz <;> [simp; rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hz]]
  norm_num
private lemma complex_sqrt_ofReal_nonneg' {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by simpa using hx), Complex.ofReal_re]
private lemma gamma_ofReal_ne_zero' {x : ℝ} (hx : 0 < x) : Complex.Gamma (x : ℂ) ≠ 0 := by
  rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'
private lemma prod_gamma_pos' {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < ∏ i : Fin n, Real.Gamma (x i) := Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hx i)
private lemma prod_gamma_ne_zero' {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, Complex.Gamma (z i) ≠ 0) :
    (∏ i : Fin n, Complex.Gamma (z i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz i
private lemma norm_cpow_ofReal_of_ne_zero' {z : ℂ} (hz : z ≠ 0) (E : ℝ) :
    ‖z ^ (E : ℂ)‖ = ‖z‖ ^ E := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, mul_re, Complex.log_re, ofReal_re,
    ofReal_im, mul_zero, sub_zero, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
private lemma continuous_cpow_ofReal_of_ne_zero' {z : ℂ} (hz : z ≠ 0) :
    Continuous (fun E : ℝ ↦ z ^ (E : ℂ)) := by
  simp_rw [Complex.cpow_def_of_ne_zero hz]
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
private lemma norm_sq_sqrt_cpow' {r : ℝ} (hr : 0 < r) (E : ℝ) :
    ‖(Real.sqrt r : ℂ) ^ (E : ℂ)‖ ^ 2 = r ^ E := by
  have hne : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  rw [norm_cpow_ofReal_of_ne_zero' hne, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg r), ← Real.rpow_two (Real.sqrt r ^ E),
    ← Real.rpow_mul (Real.sqrt_nonneg r), mul_comm E 2, Real.rpow_mul (Real.sqrt_nonneg r),
    Real.rpow_two, Real.sq_sqrt hr.le]

/-! ### Continuity of $\mathcal{V}^{(p,q)}(\zeta)$ and $|\tilde{z}\rangle$ -/

/-- Continuity of $\zeta \mapsto \mathcal{V}^{(p,q)}(\zeta)$ on $\{\zeta \in \mathbb{C} \mid
0 < \mathrm{Re}(\zeta)\}$ when $\Delta > 0$. -/
theorem continuousOn_fwGenNuFun_re_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) :
    ContinuousOn (fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B)
      {ζ : ℂ | 0 < ζ.re} := by
  intro ζ₀ hζ₀
  have hre₀ : 0 < ζ₀.re := hζ₀
  set R : ℝ := ‖ζ₀‖ + ζ₀.re / 2 + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let bound : ℝ → ℝ := fun E ↦
    fwContRealIntegrand a A b B 1 E * max 1 R + fwContRealIntegrand a A b B R E
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) :=
    ((integrableOn_fwContRealIntegrand_of_delta_pos ha hb hA hB hΔ zero_lt_one).mul_const _).add
      (integrableOn_fwContRealIntegrand_of_delta_pos ha hb hA hB hΔ hR_pos)
  have hζ_ne_of : ∀ {ζ : ℂ}, ζ ∈ Metric.ball ζ₀ (ζ₀.re / 2) → ζ ≠ 0 := fun hζ h0 ↦ by
    subst h0; rw [Metric.mem_ball, dist_zero_left] at hζ
    linarith [le_abs_self ζ₀.re, abs_re_le_norm ζ₀]
  have hpos_E : ∀ {E : ℝ}, 0 < E → 0 < (∏ l : Fin p, Real.Gamma (a l)) ∧
      0 < (∏ r : Fin q, Real.Gamma (b r)) ∧
      0 < (∏ l : Fin p, Real.Gamma (a l + E * A l)) ∧
      0 < (∏ r : Fin q, Real.Gamma (b r + E * B r)) ∧
      0 < Real.Gamma (E + 1) ∧ Complex.Gamma ((E : ℂ) + 1) = (Real.Gamma (E + 1) : ℂ) :=
    fun {E} hE ↦ ⟨prod_gamma_pos' ha, prod_gamma_pos' hb,
      prod_gamma_pos' fun l ↦ add_pos (ha l) (mul_pos hE (hA l)),
      prod_gamma_pos' fun r ↦ add_pos (hb r) (mul_pos hE (hB r)),
      Real.Gamma_pos_of_pos (by linarith),
      by rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, show fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B = fun ζ : ℂ ↦
      ∫ E : ℝ in Set.Ioi (0 : ℝ),
        ((∏ l : Fin p, Complex.Gamma ((a l : ℂ) + (E : ℂ) * (A l : ℂ)) / Complex.Gamma (a l)) /
          (∏ r : Fin q, Complex.Gamma ((b r : ℂ) + (E : ℂ) * (B r : ℂ)) / Complex.Gamma (b r))) *
          (ζ ^ (E : ℂ) / Complex.Gamma ((E : ℂ) + 1)) from
    funext (fwGenNuFun_def _ _ _ _)]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds ζ₀ (half_pos hre₀)) fun ζ hζ ↦ ?_
    have heq : (fun E : ℝ ↦
        ((∏ l : Fin p, Complex.Gamma ((a l : ℂ) + (E : ℂ) * (A l : ℂ)) / Complex.Gamma (a l)) /
          (∏ r : Fin q, Complex.Gamma ((b r : ℂ) + (E : ℂ) * (B r : ℂ)) / Complex.Gamma (b r))) *
          (ζ ^ (E : ℂ) / Complex.Gamma ((E : ℂ) + 1))) =ᵐ[contMeasure]
        fun E : ℝ ↦ (fwContRealIntegrand a A b B 1 E : ℂ) * (ζ ^ (E : ℂ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      obtain ⟨h1, h2, h3, h4, h5, h1E⟩ := hpos_E (Set.mem_Ioi.mp hE)
      rw [fwContRealIntegrand_def]
      simp only [Finset.prod_div_distrib, Real.one_rpow, ofReal_mul, ofReal_div, ofReal_prod, h1E]
      simp only [← ofReal_mul, ← ofReal_add, Complex.Gamma_ofReal]
      field_simp [Complex.ofReal_ne_zero.mpr h1.ne', Complex.ofReal_ne_zero.mpr h2.ne',
        Complex.ofReal_ne_zero.mpr h3.ne', Complex.ofReal_ne_zero.mpr h4.ne',
        Complex.ofReal_ne_zero.mpr h5.ne']
      simp only [ofReal_one]; ring
    exact AEStronglyMeasurable.congr ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (integrableOn_fwContRealIntegrand_of_delta_pos ha hb hA hB hΔ zero_lt_one).1).mul
      (continuous_cpow_ofReal_of_ne_zero' (hζ_ne_of hζ)).aestronglyMeasurable) heq.symm
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds ζ₀ (half_pos hre₀)) fun ζ hζ ↦ ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ ?_
    have hE_pos : 0 < E := Set.mem_Ioi.mp hE
    have hζR : ‖ζ‖ ≤ R := by
      have := norm_sub_norm_le ζ ζ₀; rw [← dist_eq_norm] at this
      have := Metric.mem_ball.mp hζ; dsimp [R]; linarith
    have hcpow_le : ‖ζ‖ ^ E ≤ max 1 R + R ^ E := by
      rcases le_total ‖ζ‖ 1 with hle1 | hgt1
      · linarith [Real.rpow_le_one (norm_nonneg ζ) hle1 hE_pos.le, le_max_left (1 : ℝ) R,
          Real.rpow_pos_of_pos hR_pos E]
      · linarith [Real.rpow_le_rpow (norm_nonneg ζ) hζR hE_pos.le, le_max_right (1 : ℝ) R]
    obtain ⟨h1, h2, h3, h4, h5, h1E⟩ := hpos_E hE_pos
    have hnorm_eq :
        ‖((∏ l : Fin p, Complex.Gamma ((a l : ℂ) + (E : ℂ) * (A l : ℂ)) / Complex.Gamma (a l)) /
          (∏ r : Fin q, Complex.Gamma ((b r : ℂ) + (E : ℂ) * (B r : ℂ)) / Complex.Gamma (b r))) *
          (ζ ^ (E : ℂ) / Complex.Gamma ((E : ℂ) + 1))‖ =
        fwContRealIntegrand a A b B 1 E * (‖ζ‖ ^ E) := by
      have haa : (∏ l : Fin p, |Real.Gamma (a l)|) = ∏ l : Fin p, Real.Gamma (a l) :=
        Finset.prod_congr rfl fun l _ ↦ abs_of_pos (Real.Gamma_pos_of_pos (ha l))
      have hbb : (∏ r : Fin q, |Real.Gamma (b r)|) = ∏ r : Fin q, Real.Gamma (b r) :=
        Finset.prod_congr rfl fun r _ ↦ abs_of_pos (Real.Gamma_pos_of_pos (hb r))
      have haE : (∏ l : Fin p, |Real.Gamma (a l + E * A l)|) =
          ∏ l : Fin p, Real.Gamma (a l + E * A l) := Finset.prod_congr rfl fun l _ ↦
        abs_of_pos (Real.Gamma_pos_of_pos (add_pos (ha l) (mul_pos hE_pos (hA l))))
      have hbE : (∏ r : Fin q, |Real.Gamma (b r + E * B r)|) =
          ∏ r : Fin q, Real.Gamma (b r + E * B r) := Finset.prod_congr rfl fun r _ ↦
        abs_of_pos (Real.Gamma_pos_of_pos (add_pos (hb r) (mul_pos hE_pos (hB r))))
      simp only [← ofReal_mul, ← ofReal_add, Complex.Gamma_ofReal, h1E, norm_mul, norm_div,
        norm_prod, norm_cpow_ofReal_of_ne_zero' (hζ_ne_of hζ), Complex.norm_real, Real.norm_eq_abs,
        Finset.prod_div_distrib]
      rw [haa, hbb, haE, hbE, abs_of_pos h5, fwContRealIntegrand_def]; simp only [Real.one_rpow]
      field_simp [h1.ne', h2.ne', h3.ne', h4.ne', h5.ne']
    rw [hnorm_eq]
    calc fwContRealIntegrand a A b B 1 E * (‖ζ‖ ^ E)
        ≤ fwContRealIntegrand a A b B 1 E * (max 1 R + R ^ E) := mul_le_mul_of_nonneg_left
          hcpow_le (fwContRealIntegrand_pos ha hb hA hB zero_lt_one hE_pos.le).le
      _ = bound E := by dsimp [bound]; simp only [fwContRealIntegrand_def, Real.one_rpow]; ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun E _ ↦ ?_
    have hζ₀_slit : ζ₀ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre₀)
    have hcpow_cont : ContinuousAt (fun ζ : ℂ ↦ ζ ^ (E : ℂ)) ζ₀ :=
      ContinuousAt.congr (Complex.continuous_exp.continuousAt.comp
        ((continuousAt_clog hζ₀_slit).mul (continuousAt_const (y := (E : ℂ)))))
        (Filter.eventually_of_mem (isOpen_ne.mem_nhds (Complex.slitPlane_ne_zero hζ₀_slit))
          fun ζ hζ ↦ (Complex.cpow_def_of_ne_zero hζ (E : ℂ)).symm)
    exact tendsto_const_nhds.mul (hcpow_cont.tendsto.div_const _)

/-- Norm-continuity of $z \mapsto |\tilde{z}\rangle$ on the principal slit plane
$\mathbb{C} \setminus (-\infty, 0]$ (`Complex.slitPlane`) when $\Delta > 0$ (`main.tex` line 263).
-/
theorem continuousOn_foxWrightContState {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) :
    ContinuousOn
      (fun z : ℂ ↦ foxWrightContState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z)
      Complex.slitPlane := by
  intro z₀ hz₀
  have hz₀_ne : z₀ ≠ 0 := Complex.slitPlane_ne_zero hz₀
  have hV_cont := continuousOn_fwGenNuFun_re_pos ha hb hA hB hΔ
  have hz₀_sq_pos : 0 < ‖z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz₀_ne)
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := fwGenNuFun_real_pos ha hb hA hB hΔ hz₀_sq_pos
  have hzz₀ : star z₀ * z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  have hinner_tendsto : Tendsto (fun z : ℂ ↦ inner ℂ
      (foxWrightContState (toComplexVecR a) A (toComplexVecR b) B z₀)
      (foxWrightContState (toComplexVecR a) A (toComplexVecR b) B z)) (𝓝 z₀) (𝓝 1) := by
    have hU : {z : ℂ | z ≠ 0 ∧ 0 < (star z₀ * z).re ∧ |z.arg - z₀.arg| < Real.pi} ∈ 𝓝 z₀ := by
      simp only [Set.ofPred_and]
      refine Filter.inter_mem (isOpen_ne.mem_nhds hz₀_ne) (Filter.inter_mem ?_ ?_)
      · refine (isOpen_lt continuous_const (Complex.continuous_re.comp
          (continuous_const.mul continuous_id))).mem_nhds ?_
        change 0 < (star z₀ * z₀).re; rw [hzz₀, Complex.ofReal_re]; exact hz₀_sq_pos
      · exact (continuous_abs.continuousAt.comp ((Complex.continuousAt_arg hz₀).sub
          continuousAt_const)).preimage_mem_nhds ((isOpen_gt' Real.pi).mem_nhds
          (by simp [Real.pi_pos]))
    have hre_open : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
    have hnum_cont : ContinuousAt
        (fun z : ℂ ↦ fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B (star z₀ * z)) z₀ :=
      (hV_cont.continuousAt (hre_open.mem_nhds (by
          change 0 < (star z₀ * z₀).re; rw [hzz₀, Complex.ofReal_re]; exact hz₀_sq_pos))).comp
        (f := fun z : ℂ ↦ star z₀ * z) (g := fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B)
        (continuous_const.mul continuous_id).continuousAt
    have hsqrt_cont : ContinuousAt Complex.sqrt
        (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B ((‖z₀‖ ^ 2 : ℝ) : ℂ)) :=
      (continuousAt_cpow_const (a := fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B
        ((‖z₀‖ ^ 2 : ℝ) : ℂ)) (b := (1 : ℂ) / 2)
        (Or.inl (by rw [hN₀, Complex.ofReal_re]; exact hN₀_pos))).congr
        (Filter.Eventually.of_forall fun w ↦ by rw [Complex.sqrt, one_div])
    have hden_cont : ContinuousAt (fun z : ℂ ↦ Complex.sqrt
        (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B ((‖z‖ ^ 2 : ℝ) : ℂ))) z₀ :=
      ContinuousAt.comp (f := fun z : ℂ ↦ fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B
        ((‖z‖ ^ 2 : ℝ) : ℂ)) (g := Complex.sqrt) hsqrt_cont
        ((hV_cont.continuousAt (hre_open.mem_nhds (by
            change 0 < (((‖z₀‖ ^ 2 : ℝ) : ℂ)).re; rw [Complex.ofReal_re]; exact hz₀_sq_pos))).comp
          (f := fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ))
          (g := fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B)
          (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).continuousAt)
    have hquot_tendsto : Tendsto (fun z : ℂ ↦
        fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B (star z₀ * z) /
          (Complex.sqrt (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B ((‖z₀‖ ^ 2 : ℝ) : ℂ)) *
          Complex.sqrt (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B ((‖z‖ ^ 2 : ℝ) : ℂ))))
        (𝓝 z₀) (𝓝 1) := by
      have hlim : fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B (star z₀ * z₀) /
          (Complex.sqrt (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B ((‖z₀‖ ^ 2 : ℝ) : ℂ)) *
          Complex.sqrt (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B
            ((‖z₀‖ ^ 2 : ℝ) : ℂ))) = 1 := by
        rw [hzz₀, ← sq, complex_sq_sqrt',
          hN₀]; exact div_self (Complex.ofReal_ne_zero.mpr hN₀_pos.ne')
      rw [← hlim]; refine hnum_cont.tendsto.div (tendsto_const_nhds.mul hden_cont.tendsto) ?_
      rw [← sq, complex_sq_sqrt', hN₀]; exact Complex.ofReal_ne_zero.mpr hN₀_pos.ne'
    exact hquot_tendsto.congr' (Filter.eventually_of_mem hU fun z ⟨hz_ne, _, harg⟩ ↦
      (inner_foxWrightContState ha hb hA hB hΔ hz₀_ne hz_ne harg).symm)
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  have hnorm_sq_tendsto : Tendsto (fun z : ℂ ↦ ‖foxWrightContState (toComplexVecR a) A
      (toComplexVecR b) B z - foxWrightContState (toComplexVecR a) A (toComplexVecR b) B z₀‖ ^ 2)
      (𝓝 z₀) (𝓝 0) := by
    have hre_tendsto : Tendsto (fun z : ℂ ↦ 2 - 2 * (inner ℂ
        (foxWrightContState (toComplexVecR a) A (toComplexVecR b) B z₀)
        (foxWrightContState (toComplexVecR a) A (toComplexVecR b) B z)).re) (𝓝 z₀) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (Complex.continuous_re.continuousAt.tendsto.comp hinner_tendsto))
    refine hre_tendsto.congr' (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz₀_ne)
      fun z hz_ne ↦ ?_)
    dsimp only; rw [norm_sub_sq (𝕜 := ℂ), norm_foxWrightContState ha hb hA hB hΔ hz_ne,
      norm_foxWrightContState ha hb hA hB hΔ hz₀_ne, ← inner_conj_symm, Complex.conj_re]
    simp only [RCLike.re_to_complex]; ring
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hnorm_sq_tendsto (ε ^ 2) (sq_pos_of_pos hε))
  refine ⟨δ, hδ_pos, fun {z} hz_dist ↦ ?_⟩
  have hsq_lt := hδ hz_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hsq_lt; rw [dist_eq_norm]
  nlinarith [norm_nonneg (foxWrightContState (toComplexVecR a) A (toComplexVecR b) B z -
    foxWrightContState (toComplexVecR a) A (toComplexVecR b) B z₀), hε]

/-! ### Continuous DOOT Identity and Resolution of Unity -/

/-- Continuous DOOT diagonal integral identity (`main.tex` lines 265–271):
$\int_0^\infty \frac{\zeta^E}{\tilde{\rho}^{(p,q)}(E)} \, dE = \mathcal{V}^{(p,q)}(\zeta)$. -/
theorem integral_cpow_div_foxWrightContParamRho {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ}
    (ha : ∀ l : Fin p, Complex.Gamma (a l) ≠ 0)
    (hb : ∀ r : Fin q, Complex.Gamma (b r) ≠ 0)
    (hnum : ∀ (l : Fin p) {E : ℝ}, 0 < E → Complex.Gamma (a l + (E : ℂ) * (A l : ℂ)) ≠ 0)
    (hden : ∀ (r : Fin q) {E : ℝ}, 0 < E → Complex.Gamma (b r + (E : ℂ) * (B r : ℂ)) ≠ 0)
    (ζ : ℂ) :
    (∫ E : ℝ in Set.Ioi (0 : ℝ), ζ ^ (E : ℂ) / foxWrightContParamRho a A b B E) =
      fwGenNuFun a A b B ζ := by
  rw [fwGenNuFun_def]; refine setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ ?_
  have hE_pos : 0 < E := Set.mem_Ioi.mp hE
  have ha0 := prod_gamma_ne_zero' ha; have hb0 := prod_gamma_ne_zero' hb
  have hAE := prod_gamma_ne_zero' fun l ↦ hnum l hE_pos
  have hBE := prod_gamma_ne_zero' fun r ↦ hden r hE_pos
  have h1E : Complex.Gamma ((E : ℂ) + 1) ≠ 0 := by
    rw [show ((E : ℂ) + 1) = ((E + 1 : ℝ) : ℂ) by push_cast; ring]
    exact gamma_ofReal_ne_zero' (by linarith)
  simp only [foxWrightContParamRho_def, Finset.prod_div_distrib]; field_simp [ha0, hb0, hAE, hBE,
    h1E]

/-- Specialization of the continuous DOOT diagonal integral to real positive parameters
(`main.tex` lines 265–271). -/
theorem integral_rpow_div_foxWrightContParamRho {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (x : ℝ) :
    (∫ E : ℝ in Set.Ioi (0 : ℝ),
      ((x : ℂ) ^ (E : ℂ)) /
        foxWrightContParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B E) =
      fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (x : ℂ) :=
  integral_cpow_div_foxWrightContParamRho
    (fun l ↦ gamma_ofReal_ne_zero' (ha l)) (fun r ↦ gamma_ofReal_ne_zero' (hb r))
    (fun l {E} hE ↦ by
      rw [← ofReal_mul, ← ofReal_add]
      exact gamma_ofReal_ne_zero' (add_pos (ha l) (mul_pos hE (hA l))))
    (fun r {E} hE ↦ by
      rw [← ofReal_mul, ← ofReal_add]
      exact gamma_ofReal_ne_zero' (add_pos (hb r) (mul_pos hE (hB r)))) (x : ℂ)

/-- Polar angular integral $\int_0^{2\pi} e^{i(E' - E)\theta} \frac{d\theta}{2\pi}$ on $(0, 2\pi)$
(`main.tex` line 278). -/
theorem integral_exp_sub_mul_I_div_two_pi (E E' : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (((E' : ℂ) - (E : ℂ)) * Complex.I * (θ : ℂ)) * (1 / (2 * Real.pi : ℂ))) =
      if E' = E then 1
      else (Complex.exp (((E' : ℂ) - (E : ℂ)) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) - 1) /
        (((E' : ℂ) - (E : ℂ)) * Complex.I * (2 * Real.pi : ℂ)) := by
  rw [intervalIntegral.integral_mul_const]
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hEE' : E' = E
  · subst hEE'
    simp only [↓reduceIte, sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [h2pi]
  · simp only [hEE', ↓reduceIte]
    have hc : (((E' : ℂ) - (E : ℂ)) * Complex.I) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Complex.ofReal_injective.ne hEE')) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hc, h2pi]

/-- Logarithmic-cover continuous coherent state wavefunction for $r > 0$ and
$\theta \in \mathbb{R}$, with $(r, \theta)^E := r^{E/2} e^{i E \theta}$. -/
noncomputable def foxWrightContLogFun {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (r θ E : ℝ) : ℂ :=
  (Complex.sqrt (fwGenNuFun a A b B (r : ℂ)))⁻¹ *
    (((Real.sqrt r : ℂ) ^ (E : ℂ) * Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I)) /
      Complex.sqrt (foxWrightContParamRho a A b B E))
/-- Unfolding formula for `foxWrightContLogFun`. -/
theorem foxWrightContLogFun_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (r θ E : ℝ) :
    foxWrightContLogFun a A b B r θ E =
      (Complex.sqrt (fwGenNuFun a A b B (r : ℂ)))⁻¹ *
        (((Real.sqrt r : ℂ) ^ (E : ℂ) * Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I)) /
          Complex.sqrt (foxWrightContParamRho a A b B E)) := by rfl
/-- Logarithmic-cover continuous coherent state in `ContFockSpace`. -/
noncomputable def foxWrightContLogState {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (r θ : ℝ) : ContFockSpace := by
  classical
  exact if h : MemLp (foxWrightContLogFun a A b B r θ) 2 contMeasure then h.toLp _ else 0
/-- Almost-everywhere evaluation of `foxWrightContLogState` when `MemLp` holds. -/
theorem foxWrightContLogState_coeFn {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} {r θ : ℝ}
    (hmem : MemLp (foxWrightContLogFun a A b B r θ) 2 contMeasure) :
    (foxWrightContLogState a A b B r θ : ℝ → ℂ) =ᵐ[contMeasure]
      foxWrightContLogFun a A b B r θ := by
  simp only [foxWrightContLogState, hmem, ↓reduceDIte]; exact hmem.coeFn_toLp

private lemma memLp_foxWrightContLogFun_of_delta_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    MemLp (foxWrightContLogFun (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B r θ) 2 contMeasure := by
  have hr_sqrt_ne : (Real.sqrt r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  rw [memLp_two_iff_integrable_sq_norm]
  · set c : ℝ := ‖(Complex.sqrt (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B
      (r : ℂ)))⁻¹‖ ^ 2
    have hnorm_sq : ∀ E ∈ Set.Ioi (0 : ℝ),
        ‖foxWrightContLogFun (toComplexVecR a) A (toComplexVecR b) B r θ E‖ ^ 2 =
          c * fwContRealIntegrand a A b B r E := fun E hE ↦ by
      have hE_pos : 0 < E := Set.mem_Ioi.mp hE
      have hrE_pos := fwContRealRho_pos ha hb hA hB hE_pos
      have hexp_norm : ‖Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
        rw [show (E : ℂ) * (θ : ℂ) * Complex.I = ((E * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      simp only [foxWrightContLogFun, norm_mul, norm_div, mul_pow, div_pow, hexp_norm, mul_one,
        sqrt_foxWrightContParamRho_ofReal ha hb hA hB hE_pos, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hrE_pos.le,
        norm_sq_sqrt_cpow' hr E,
          fwContRealIntegrand_eq_rpow_div_rho ha hb hA hB r hE_pos]; dsimp [c]
    exact IntegrableOn.congr_fun
      ((integrableOn_fwContRealIntegrand_of_delta_pos ha hb hA hB hΔ hr).const_mul c)
      (fun E hE ↦ (hnorm_sq E hE).symm) measurableSet_Ioi
  · rw [show foxWrightContLogFun (toComplexVecR a) A (toComplexVecR b) B r θ = fun E : ℝ ↦
        (Complex.sqrt (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B (r : ℂ)))⁻¹ *
          (((Real.sqrt r : ℂ) ^ (E : ℂ) * Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I)) *
            (Complex.sqrt (foxWrightContParamRho (toComplexVecR a) A (toComplexVecR b) B E))⁻¹)
        from funext fun E ↦ by simp only [foxWrightContLogFun, div_eq_mul_inv]]
    exact (((continuous_cpow_ofReal_of_ne_zero' hr_sqrt_ne).aestronglyMeasurable.mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).mul
        continuous_const)).aestronglyMeasurable).mul
      (aestronglyMeasurable_inv_sqrt_contParamRho ha hb hA hB)).const_mul _

private lemma inner_fourier_plancherel_Ioi {f g : ℝ → ℂ}
    (hf1 : IntegrableOn f (Set.Ioi (0 : ℝ))) (hg1 : IntegrableOn g (Set.Ioi (0 : ℝ)))
    (hf2 : MemLp f 2 contMeasure) (hg2 : MemLp g 2 contMeasure) :
    (∫ θ : ℝ,
      star (∫ E : ℝ in Set.Ioi (0 : ℝ), Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I) * f E) *
        (∫ E' : ℝ in Set.Ioi (0 : ℝ), Complex.exp ((E' : ℂ) * (θ : ℂ) * Complex.I) * g E') *
        (1 / (2 * Real.pi : ℂ))) =
      ∫ E : ℝ in Set.Ioi (0 : ℝ), star (f E) * g E := by
  let f₀ : ℝ → ℂ := Set.indicator (Set.Ioi 0) f
  let g₀ : ℝ → ℂ := Set.indicator (Set.Ioi 0) g
  have hf₀1 : Integrable f₀ := (integrableOn_iff_integrable_of_support_subset
    Set.support_indicator_subset).mp (hf1.congr_fun
      (fun x hx ↦ (Set.indicator_of_mem hx _).symm) measurableSet_Ioi)
  have hg₀1 : Integrable g₀ := (integrableOn_iff_integrable_of_support_subset
    Set.support_indicator_subset).mp (hg1.congr_fun
      (fun x hx ↦ (Set.indicator_of_mem hx _).symm) measurableSet_Ioi)
  have hf₀2 := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hf2
  have hg₀2 := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hg2
  have hF_ae : ∀ (h : ℝ → ℂ) (hh1 : Integrable h) (hh2 : MemLp h 2 volume),
      ((𝓕 (hh2.toLp h) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 h := fun h hh1 hh2 ↦ by
    refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 (hh2.toLp h))
      hh1.continuous_fourier.locallyIntegrable fun ψ ↦ ?_
    rw [← MeasureTheory.Lp.fourier_toTemperedDistribution_eq,
      MeasureTheory.Lp.fourier_toTemperedDistribution_apply (hh2.toLp h) hh1 hh2.coeFn_toLp]
  have hplanch : (∫ ξ : ℝ, star (𝓕 f₀ ξ) * 𝓕 g₀ ξ) = ∫ E : ℝ, star (f₀ E) * g₀ E := by
    have h1 := MeasureTheory.Lp.inner_fourier_eq (hf₀2.toLp f₀) (hg₀2.toLp g₀)
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at h1
    have hl : (∫ ξ : ℝ, inner ℂ ((𝓕 (hf₀2.toLp f₀)) ξ) ((𝓕 (hg₀2.toLp g₀)) ξ)) =
        ∫ ξ : ℝ, star (𝓕 f₀ ξ) * 𝓕 g₀ ξ := by
      refine integral_congr_ae ?_; filter_upwards [hF_ae f₀ hf₀1 hf₀2, hF_ae g₀ hg₀1 hg₀2]
        with ξ hξf hξg; rw [hξf, hξg, RCLike.inner_apply', Complex.star_def]
    have hr : (∫ E : ℝ, inner ℂ ((hf₀2.toLp f₀) E) ((hg₀2.toLp g₀) E)) =
        ∫ E : ℝ, star (f₀ E) * g₀ E := by
      refine integral_congr_ae ?_; filter_upwards [hf₀2.coeFn_toLp, hg₀2.coeFn_toLp]
        with E hEf hEg; rw [hEf, hEg, RCLike.inner_apply', Complex.star_def]
    rw [← hl, ← hr, h1]
  have hF_eval : ∀ (h : ℝ → ℂ) (θ : ℝ),
      𝓕 (Set.indicator (Set.Ioi 0) h) (-(θ / (2 * Real.pi))) =
        ∫ E : ℝ in Set.Ioi (0 : ℝ), Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I) * h E := by
    intro h θ; rw [Real.fourier_eq', ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun E ↦ ?_)
    by_cases hE : E ∈ Set.Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem hE, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      congr 2; push_cast; field_simp [Real.pi_ne_zero]
    · simp [Set.indicator_of_notMem hE]
  have hchange : (∫ θ : ℝ,
        star (∫ E : ℝ in Set.Ioi (0 : ℝ), Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I) * f E) *
          (∫ E' : ℝ in Set.Ioi (0 : ℝ), Complex.exp ((E' : ℂ) * (θ : ℂ) * Complex.I) * g E') *
          (1 / (2 * Real.pi : ℂ))) = ∫ ξ : ℝ, star (𝓕 f₀ ξ) * 𝓕 g₀ ξ := by
    rw [show (fun θ : ℝ ↦
        star (∫ E : ℝ in Set.Ioi (0 : ℝ), Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I) * f E) *
          (∫ E' : ℝ in Set.Ioi (0 : ℝ), Complex.exp ((E' : ℂ) * (θ : ℂ) * Complex.I) * g E') *
          (1 / (2 * Real.pi : ℂ))) = fun θ : ℝ ↦
        (star (𝓕 f₀ (-(1 / (2 * Real.pi)) * θ)) * 𝓕 g₀ (-(1 / (2 * Real.pi)) * θ)) *
          (1 / (2 * Real.pi : ℂ)) from funext fun θ ↦ by
        rw [show -(1 / (2 * Real.pi)) * θ = -(θ / (2 * Real.pi)) by ring, hF_eval f θ, hF_eval g θ],
      integral_mul_const, MeasureTheory.Measure.integral_comp_mul_left
        (fun ξ : ℝ ↦ star (𝓕 f₀ ξ) * 𝓕 g₀ ξ) (-(1 / (2 * Real.pi))),
      abs_inv, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)), one_div, inv_inv,
      real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [mul_ne_zero (two_ne_zero' ℂ) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  rw [hchange, hplanch, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun E ↦ ?_)
  by_cases hE : E ∈ Set.Ioi (0 : ℝ) <;> simp [f₀, g₀, hE]

/-- Resolution of unity for continuous-spectrum Fox–Wright coherent states (`main.tex` lines
272–279): given a non-negative measurable Mellin weight density $w : \mathbb{R} \to \mathbb{R}$
satisfying $\int_{r \in (0, \infty)} w(r) r^E \, dr = \tilde{\rho}^{(p,q)}(E)$ for all $E > 0$
and $\tilde{W}(r) = \mathcal{V}^{(p,q)}(r) w(r)$, integrating against test states
$\phi, \psi \in L^2((0, \infty); \mathbb{C})$ yields $\langle \phi | \psi \rangle$. -/
theorem resolution_of_unity_cont {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) (w : ℝ → ℝ)
    (hw_meas : AEStronglyMeasurable w (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))))
    (hw_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ w r)
    (hw : ∀ E : ℝ, 0 < E → ∫ r : ℝ in Set.Ioi (0 : ℝ), (w r : ℂ) * (r : ℂ) ^ (E : ℂ) =
      foxWrightContParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B E)
    (phi psi : ContFockSpace) :
    (∫ r : ℝ in Set.Ioi (0 : ℝ),
      (∫ θ : ℝ,
        inner ℂ phi (foxWrightContLogState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B r θ) *
        inner ℂ (foxWrightContLogState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B r θ) psi *
        (1 / (2 * Real.pi : ℂ))) *
      (fwGenNuFun (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (r : ℂ) * (w r : ℂ))) =
      inner ℂ phi psi := by
  have hinner_r : ∀ r : ℝ, r ∈ Set.Ioi (0 : ℝ) →
      (∫ θ : ℝ,
        inner ℂ phi (foxWrightContLogState (toComplexVecR a) A (toComplexVecR b) B r θ) *
        inner ℂ (foxWrightContLogState (toComplexVecR a) A (toComplexVecR b) B r θ) psi *
        (1 / (2 * Real.pi : ℂ))) *
      (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B (r : ℂ) * (w r : ℂ)) =
      ∫ E : ℝ in Set.Ioi (0 : ℝ), star ((phi : ℝ → ℂ) E) * ((psi : ℝ → ℂ) E) *
        (((w r : ℂ) * (r : ℂ) ^ (E : ℂ)) /
          foxWrightContParamRho (toComplexVecR a) A (toComplexVecR b) B E) := by
    intro r hr; have hr_pos : 0 < r := Set.mem_Ioi.mp hr
    obtain ⟨Nr, hNr_pos, hNr⟩ := fwGenNuFun_real_pos ha hb hA hB hΔ hr_pos
    have hsqrt_Nr : Complex.sqrt (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B (r : ℂ)) =
        (Real.sqrt Nr : ℂ) := by rw [hNr, complex_sqrt_ofReal_nonneg' hNr_pos.le]
    let K_r : ℝ → ℂ := fun E ↦ (Real.sqrt r : ℂ) ^ (E : ℂ) /
      Complex.sqrt (foxWrightContParamRho (toComplexVecR a) A (toComplexVecR b) B E)
    have hK_mem : MemLp K_r 2 contMeasure := by
      have hlog0 := memLp_foxWrightContLogFun_of_delta_pos ha hb hA hB hΔ hr_pos 0
      have hsqrt_ne : Complex.sqrt (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B (r : ℂ)) ≠
          0 := by rw [hsqrt_Nr]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNr_pos).ne'
      rw [show K_r = (Complex.sqrt (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B (r : ℂ))) •
          foxWrightContLogFun (toComplexVecR a) A (toComplexVecR b) B r 0 from funext fun E ↦ by
        simp only [K_r, foxWrightContLogFun, Pi.smul_apply, smul_eq_mul, ofReal_zero, mul_zero,
          zero_mul, Complex.exp_zero, mul_one, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]]
      exact hlog0.const_smul _
    have hK_bdd : ∃ M : ℝ, 0 < M ∧ ∀ E ∈ Set.Ioi (0 : ℝ), ‖K_r E‖ ≤ M := by
      obtain ⟨M₀, _, hM₀⟩ := exists_fwContIntegrand_bound ha hb hA hB hΔ hr_pos
      refine ⟨Real.sqrt M₀ + 1, by positivity, fun E hE ↦ ?_⟩
      have hE_pos : 0 < E := Set.mem_Ioi.mp hE
      have hsq : ‖K_r E‖ ^ 2 = fwContRealIntegrand a A b B r E := by
        simp only [K_r, norm_div, div_pow, sqrt_foxWrightContParamRho_ofReal ha hb hA hB hE_pos,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (fwContRealRho_pos ha hb hA hB hE_pos).le, norm_sq_sqrt_cpow' hr_pos E,
          fwContRealIntegrand_eq_rpow_div_rho ha hb hA hB r hE_pos]
      linarith [Real.le_sqrt_of_sq_le (hsq.trans_le (hM₀ E hE_pos.le))]
    obtain ⟨M, hM_pos, hM⟩ := hK_bdd
    have hprod_mem (χ : ContFockSpace) : MemLp (fun E ↦ star ((χ : ℝ → ℂ) E) * K_r E) 2
        contMeasure := by
      refine MemLp.of_le_mul (c := 1) ((Lp.memLp χ).norm.const_mul M)
        ((Lp.memLp χ).aestronglyMeasurable.star.mul hK_mem.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ ?_)
      simp only [norm_mul, norm_star, one_mul,
        Real.norm_of_nonneg (mul_nonneg hM_pos.le (norm_nonneg ((χ : ℝ → ℂ) E)))]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hM E hE) (norm_nonneg ((χ : ℝ → ℂ) E))
    have hinner1 (χ : ContFockSpace) (θ : ℝ) :
        inner ℂ χ (foxWrightContLogState (toComplexVecR a) A (toComplexVecR b) B r θ) =
          (Real.sqrt Nr : ℂ)⁻¹ * ∫ E : ℝ in Set.Ioi (0 : ℝ),
            Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I) * (star ((χ : ℝ → ℂ) E) * K_r E) := by
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [foxWrightContLogState_coeFn
        (memLp_foxWrightContLogFun_of_delta_pos ha hb hA hB hΔ hr_pos θ)] with E hE
      rw [hE, foxWrightContLogFun, hsqrt_Nr, RCLike.inner_apply', mul_comm]; dsimp [K_r]; ring
    have hθ_rew : (∫ θ : ℝ,
        inner ℂ phi (foxWrightContLogState (toComplexVecR a) A (toComplexVecR b) B r θ) *
        inner ℂ (foxWrightContLogState (toComplexVecR a) A (toComplexVecR b) B r θ) psi *
        (1 / (2 * Real.pi : ℂ))) = ((Real.sqrt Nr : ℂ)⁻¹ * (Real.sqrt Nr : ℂ)⁻¹) *
        ∫ E : ℝ in Set.Ioi (0 : ℝ),
          star (star ((psi : ℝ → ℂ) E) * K_r E) * (star ((phi : ℝ → ℂ) E) * K_r E) := by
      rw [show (fun θ : ℝ ↦
          inner ℂ phi (foxWrightContLogState (toComplexVecR a) A (toComplexVecR b) B r θ) *
          inner ℂ (foxWrightContLogState (toComplexVecR a) A (toComplexVecR b) B r θ) psi *
          (1 / (2 * Real.pi : ℂ))) = fun θ : ℝ ↦ ((Real.sqrt Nr : ℂ)⁻¹ * (Real.sqrt Nr : ℂ)⁻¹) *
            (star (∫ E' : ℝ in Set.Ioi (0 : ℝ), Complex.exp ((E' : ℂ) * (θ : ℂ) * Complex.I) *
                (star ((psi : ℝ → ℂ) E') * K_r E')) *
              (∫ E : ℝ in Set.Ioi (0 : ℝ), Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I) *
                (star ((phi : ℝ → ℂ) E) * K_r E)) * (1 / (2 * Real.pi : ℂ))) from funext fun θ ↦ by
        rw [← inner_conj_symm (foxWrightContLogState _ _ _ _ r θ) psi, hinner1 phi θ, hinner1 psi θ,
          map_mul, map_inv₀ (starRingEnd ℂ), Complex.conj_ofReal, ← Complex.star_def]; ring,
        integral_const_mul]
      exact congrArg _ (inner_fourier_plancherel_Ioi ((Lp.memLp psi).star.integrable_mul hK_mem)
        ((Lp.memLp phi).star.integrable_mul hK_mem) (hprod_mem psi) (hprod_mem phi))
    have hNr_cancel : ((Real.sqrt Nr : ℂ)⁻¹ * (Real.sqrt Nr : ℂ)⁻¹) *
        (fwGenNuFun (toComplexVecR a) A (toComplexVecR b) B (r : ℂ) * (w r : ℂ)) = (w r : ℂ) := by
      rw [hNr, ← ofReal_inv, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul]; congr 1
      rw [← mul_inv, Real.mul_self_sqrt hNr_pos.le, ← mul_assoc, inv_mul_cancel₀ hNr_pos.ne',
        one_mul]
    rw [hθ_rew, mul_comm (((Real.sqrt Nr : ℂ)⁻¹ * (Real.sqrt Nr : ℂ)⁻¹)), mul_assoc, hNr_cancel,
      ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ ?_
    have hE_pos : 0 < E := Set.mem_Ioi.mp hE
    have hr_cpow : star ((Real.sqrt r : ℂ) ^ (E : ℂ)) * ((Real.sqrt r : ℂ) ^ (E : ℂ)) =
        (r : ℂ) ^ (E : ℂ) := by
      have hr_sqrt_nn : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
      rw [(Complex.ofReal_cpow hr_sqrt_nn E).symm, Complex.star_def, Complex.conj_ofReal,
        ← ofReal_mul, ← Real.rpow_add (Real.sqrt_pos.mpr hr_pos), ← two_mul,
        Real.rpow_mul hr_sqrt_nn, Real.rpow_two, Real.sq_sqrt hr_pos.le,
          Complex.ofReal_cpow hr_pos.le]
    dsimp [K_r]; simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, map_div₀,
      sqrt_foxWrightContParamRho_ofReal ha hb hA hB hE_pos, Complex.conj_ofReal]
    calc ((psi : ℝ → ℂ) E * ((starRingEnd ℂ) ((Real.sqrt r : ℂ) ^ (E : ℂ)) /
          (Real.sqrt (fwContRealRho a A b B E) : ℂ))) * ((starRingEnd ℂ) ((phi : ℝ → ℂ) E) *
          ((Real.sqrt r : ℂ) ^ (E : ℂ) / (Real.sqrt (fwContRealRho a A b B E) : ℂ))) * (w r : ℂ)
        = (starRingEnd ℂ) ((phi : ℝ → ℂ) E) * ((psi : ℝ → ℂ) E) * (((w r : ℂ) *
            ((starRingEnd ℂ) ((Real.sqrt r : ℂ) ^ (E : ℂ)) * ((Real.sqrt r : ℂ) ^ (E : ℂ)))) /
            ((Real.sqrt (fwContRealRho a A b B E) : ℂ) *
              (Real.sqrt (fwContRealRho a A b B E) : ℂ))) := by ring
      _ = _ := by
        rw [← Complex.star_def, hr_cpow, sq_sqrt_foxWrightContParamRho_ofReal ha hb hA hB hE_pos]
  change ∫ r : ℝ in Set.Ioi 0, _ = _
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_r]
  let H : ℝ → ℝ → ℂ := fun E r ↦ star ((phi : ℝ → ℂ) E) * ((psi : ℝ → ℂ) E) *
    (((w r : ℂ) * (r : ℂ) ^ (E : ℂ)) /
      foxWrightContParamRho (toComplexVecR a) A (toComplexVecR b) B E)
  have hrho_inv_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (foxWrightContParamRho (toComplexVecR a) A (toComplexVecR b) B p.1)⁻¹)
      (contMeasure.prod contMeasure) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.inv₀ ?_ fun p hp ↦ ?_)
      (measurableSet_Ioi.prod measurableSet_Ioi)
    · rw [show (fun p : ℝ × ℝ ↦
          foxWrightContParamRho (toComplexVecR a) A (toComplexVecR b) B p.1) =
          fun p : ℝ × ℝ ↦ (fwContRealRho a A b B p.1 : ℂ) from
        funext fun p ↦ foxWrightContParamRho_ofReal a A b B p.1]
      exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_fwContRealRho ha hb hA hB).comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
    · rw [foxWrightContParamRho_ofReal]
      exact Complex.ofReal_ne_zero.mpr (fwContRealRho_pos ha hb hA hB hp.1).ne'
  have hE_int : ∀ E ∈ Set.Ioi (0 : ℝ),
      (∫ r : ℝ in Set.Ioi (0 : ℝ), ‖H E r‖) = ‖(phi : ℝ → ℂ) E‖ * ‖(psi : ℝ → ℂ) E‖ := by
    intro E hE; have hE_pos : 0 < E := Set.mem_Ioi.mp hE
    have hrE_pos := fwContRealRho_pos ha hb hA hB hE_pos
    have hw_re : (∫ r : ℝ in Set.Ioi (0 : ℝ), w r * r ^ E) = fwContRealRho a A b B E := by
      have h1 := congrArg Complex.re (hw E hE_pos)
      rw [foxWrightContParamRho_ofReal, Complex.ofReal_re] at h1
      have h2 : (∫ r : ℝ in Set.Ioi (0 : ℝ), (w r : ℂ) * (r : ℂ) ^ (E : ℂ)) =
          ((∫ r : ℝ in Set.Ioi (0 : ℝ), w r * r ^ E : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]; refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        rw [← Complex.ofReal_cpow (Set.mem_Ioi.mp hr).le, ofReal_mul]
      rw [h2, Complex.ofReal_re] at h1; exact h1
    have hnorm_eq : ∀ r ∈ Set.Ioi (0 : ℝ), ‖H E r‖ =
        (‖(phi : ℝ → ℂ) E‖ * ‖(psi : ℝ → ℂ) E‖ / fwContRealRho a A b B E) *
          (w r * r ^ E) := fun r hr ↦ by
      have hr_pos : 0 < r := Set.mem_Ioi.mp hr; dsimp [H]
      simp only [norm_mul, norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (hw_nonneg r hr_pos), foxWrightContParamRho_ofReal,
        Real.norm_of_nonneg hrE_pos.le,
        norm_cpow_ofReal_of_ne_zero' (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        Real.norm_of_nonneg hr_pos.le]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hnorm_eq, integral_const_mul, hw_re,
      div_mul_cancel₀ _ hrE_pos.ne']
  have hH_int : Integrable (Function.uncurry H) (contMeasure.prod contMeasure) := by
    rw [integrable_prod_iff]
    · refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ ?_,
        ((Lp.memLp phi).norm.integrable_mul (Lp.memLp psi).norm).congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ by
            simp only [Pi.mul_apply]; exact (hE_int E hE).symm)⟩
      have hE_pos : 0 < E := Set.mem_Ioi.mp hE; have hrE_pos := fwContRealRho_pos ha hb hA hB hE_pos
      have hw_int : IntegrableOn (fun r : ℝ ↦ w r * r ^ E) (Set.Ioi (0 : ℝ)) := by
        have hw_c := congrArg Complex.re (hw E hE_pos)
        have hfin : HasFiniteIntegral (fun r : ℝ ↦ (w r : ℂ) * (r : ℂ) ^ (E : ℂ)) contMeasure := by
          by_contra hnot
          rw [integral_undef (fun hi ↦ hnot hi.hasFiniteIntegral), Complex.zero_re,
            foxWrightContParamRho_ofReal, Complex.ofReal_re] at hw_c
          exact hrE_pos.ne' hw_c.symm
        refine ⟨hw_meas.mul (Real.continuous_rpow_const hE_pos.le).aestronglyMeasurable, ?_⟩
        have heq_enorm : (fun r : ℝ ↦ ‖w r * r ^ E‖ₑ) =ᵐ[contMeasure]
            fun r : ℝ ↦ ‖(w r : ℂ) * (r : ℂ) ^ (E : ℂ)‖ₑ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          rw [← Complex.ofReal_cpow (Set.mem_Ioi.mp hr).le, ← ofReal_mul]
          simp only [eNorm_eq_nnNorm, Complex.nnNorm_real]
        rw [HasFiniteIntegral, lintegral_congr_ae heq_enorm]; exact hfin
      let cE : ℂ := star ((phi : ℝ → ℂ) E) * ((psi : ℝ → ℂ) E) /
        foxWrightContParamRho (toComplexVecR a) A (toComplexVecR b) B E
      refine (hw_int.ofReal.const_mul cE).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      change _ = H E r; dsimp [H, cE]
      rw [ofReal_mul, Complex.ofReal_cpow (Set.mem_Ioi.mp hr).le]; ring
    · have hmeas_cpow : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (p.1 : ℂ))
          (contMeasure.prod contMeasure) := by
        rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable (s := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
          (fun p hp ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioi)
        have hp2 : (p.2 : ℂ) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hp.2))
        have hcont : ContinuousAt
            (fun q : ℝ × ℝ ↦ Complex.exp (Complex.log (q.2 : ℂ) * (q.1 : ℂ))) p :=
          Complex.continuous_exp.continuousAt.comp
            (((continuousAt_clog hp2).comp (f := fun q : ℝ × ℝ ↦ (q.2 : ℂ))
              (Complex.continuous_ofReal.comp continuous_snd).continuousAt).mul
              (Complex.continuous_ofReal.comp continuous_fst).continuousAt)
        refine (ContinuousAt.congr hcont
          (Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hp)
            fun (q : ℝ × ℝ) (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦
              (Complex.cpow_def_of_ne_zero
                (Complex.ofReal_ne_zero.mpr hq.2.ne') (q.1 : ℂ)).symm)).continuousWithinAt
      simp_rw [Function.uncurry_def, H, div_eq_mul_inv]
      exact (((Lp.memLp phi).aestronglyMeasurable.star.comp_fst).mul
        ((Lp.memLp psi).aestronglyMeasurable.comp_fst)).mul
        (((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_meas).comp_snd.mul
          hmeas_cpow).mul hrho_inv_meas)
  change ∫ r : ℝ in Set.Ioi 0, ∫ E : ℝ in Set.Ioi 0, H E r = _
  rw [← MeasureTheory.integral_integral_swap hH_int, MeasureTheory.L2.inner_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ ?_
  have hrE_pos := fwContRealRho_pos ha hb hA hB (Set.mem_Ioi.mp hE)
  rw [show (fun r : ℝ ↦ H E r) = fun r : ℝ ↦ (star ((phi : ℝ → ℂ) E) * ((psi : ℝ → ℂ) E) /
        foxWrightContParamRho (toComplexVecR a) A (toComplexVecR b) B E) *
        ((w r : ℂ) * (r : ℂ) ^ (E : ℂ)) from funext fun r ↦ by dsimp [H]; ring,
    integral_const_mul, hw E (Set.mem_Ioi.mp hE), foxWrightContParamRho_ofReal,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hrE_pos.ne'), RCLike.inner_apply', mul_comm,
    Complex.star_def]; ring

end Papers.arxiv_2602_23764
