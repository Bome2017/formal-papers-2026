module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.Polarity
public import Papers.arxiv_2604_04162.TransitionFinitePoles
public import Papers.arxiv_2604_04162.ExamplesAlmostPeriodic
public import Papers.arxiv_2604_04162.ExamplesPeriodic
public import Papers.arxiv_2604_04162.ExamplesGammaShifted
public import Papers.arxiv_2604_04162.GhostConstruction
public import Papers.arxiv_2604_04162.HeatEquation
public import Papers.arxiv_2604_04162.HarperTheorem

import PaperLib.Analysis.Complex.IsolatedSingularity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Contour.Residue.Basic

/-!
# Source Discrepancy Counterexamples for `arXiv:2604.04162`

This module provides explicit, genuine-carrier counterexamples verifying the local
discrepancies between literal formulas in
`Revised_Laplace_ghosts.tex` (`arXiv:2604.04162v2`) and their mathematically
repaired counterparts formalized in this package:

1. **Erratum 1 (`lem:transitionforfinite`, L339–417)**: necessity of the `i` factor in
   `e^{i p_n t}` in `eq:transitionformula` (L345, regression check against `e^{t p_n}`) and
   missing `e^{i t p_n}` factor after differentiating `Res (e^{s t} F(s) / s)` in
   `eq:differentiationofresidues` (L411–414).
2. **Erratum 2 (`ex:periodic`, L713–718, L734–741)**: `sgn (sin t)` is `2π`-periodic (not
   `π`-periodic), and pointwise convergence fails at measure-zero jump modifications of a bounded
   periodic function.
3. **Erratum 3 (`ex:almostperiodic`, L765)**: Stepanoff almost periodic functions with an
   accumulating Bohr spectrum (such as `∑ 2^{-(k+1)} e^{i 2^{-(k+1)} t}`) admit no meromorphic
   Laplace pair on `ℂ`.
4. **Erratum 4 (`ex:gamma`, L842–844, L852–858, L872–930)**: opposite sign `(-1)^n` vs.
   `(-1)^{n+1}` at `s = a + n`, and failure of polarity on strips when `a, b ∈ ℂ \ ℝ`.
5. **Erratum 5 (`lem:ghostconstruction`, L972–1017, Fig. 4)**: clockwise orientation of `γ_M` gives
   `-ghostEntire` outside `overline{D_M}` and `ghostExp - ghostEntire` inside `D_M`.
6. **Erratum 6 (`thm:Harper`, L1116–1120)**: pointwise vertical `L^2` integrability alone on
   `Ω_{-1, 1}` without compact-substrip uniformity allows `ghostEntire (s - 1/2 - 2πi/(s + 2))`
   as a counterexample admitting no Laplace pair.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Shared Interval-Integral & Exponential Helpers -/

private lemma tendsto_bilateral_of_integrable {h : ℝ → ℂ} (hh : Integrable h volume) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, h t) (atBot ×ˢ atTop) (𝓝 (∫ t : ℝ, h t)) := by
  rw [show ∫ t : ℝ, h t = (∫ t in Iic (0 : ℝ), h t) + ∫ t in Ioi (0 : ℝ), h t by
    rw [← setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl) measurableSet_Ioi
      hh.integrableOn hh.integrableOn, Iic_union_Ioi, setIntegral_univ] ]
  refine (((intervalIntegral_tendsto_integral_Iic 0 hh.integrableOn tendsto_id).comp
    tendsto_fst).add ((intervalIntegral_tendsto_integral_Ioi 0 hh.integrableOn tendsto_id).comp
    tendsto_snd)).congr fun _ ↦
    intervalIntegral.integral_add_adjacent_intervals hh.intervalIntegrable hh.intervalIntegrable

private lemma cexp_mul_two_cos (s : ℂ) (t : ℝ) :
    Complex.exp (-s * (t : ℂ)) * (2 * Complex.cos (t : ℂ)) =
      Complex.exp (-(s - Complex.I) * (t : ℂ)) + Complex.exp (-(s + Complex.I) * (t : ℂ)) := by
  rw [Complex.cos, show 2 * ((Complex.exp ((t : ℂ) * Complex.I) +
      Complex.exp (-(t : ℂ) * Complex.I)) / 2) =
      Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I) by ring,
    mul_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1 <;> congr 1 <;> ring

private lemma cexp_Iic_pair {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) (Iic 0) ∧
      ∫ t in Iic (0 : ℝ), Complex.exp (a * (t : ℂ)) = a⁻¹ :=
  ⟨(integrableOn_exp_mul_Iic ha 0).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (a * (t : ℂ))).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by rw [Complex.norm_exp]; simp),
   by rw [integral_exp_mul_complex_Iic ha 0]; simp⟩

private lemma cexp_Ioi_pair {a : ℂ} (ha : a.re < 0) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (a * (t : ℂ)) = -a⁻¹ :=
  ⟨(integrableOn_exp_mul_Ioi ha 0).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (a * (t : ℂ))).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by rw [Complex.norm_exp]; simp),
   by rw [integral_exp_mul_complex_Ioi ha 0]; simp [neg_div]⟩

/-! ### Erratum 1: Finite-Pole Transition Exponential Factors (`lem:transitionforfinite`) -/

private lemma pole_and_residue_inv_add {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) :
    Complex.IsPoleOfOrderAt (fun s : ℂ ↦ (s - z₀)⁻¹ + g s) z₀ 1 ∧
      TauCeti.Contour.residue (fun s : ℂ ↦ (s - z₀)⁻¹ + g s) z₀ = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Complex.isPoleOfOrderAt_iff_tendsto_mul_pow_ne_zero]
    refine ⟨one_pos, (analyticAt_id.sub analyticAt_const).meromorphicAt.inv.add hg.meromorphicAt,
      1, one_ne_zero, ?_⟩
    have hlim : Tendsto (fun z : ℂ ↦ 1 + (z - z₀) * g z) (𝓝 z₀) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add
        ((tendsto_id.sub (tendsto_const_nhds (x := z₀))).mul hg.continuousAt.tendsto)
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [pow_one, mul_add, mul_inv_cancel₀ (sub_ne_zero.2 hz)]
  · have had := TauCeti.Contour.residue_add (f := fun s : ℂ ↦ (s - z₀)⁻¹) (g := g)
      (analyticAt_id.sub analyticAt_const).meromorphicAt.inv hg.meromorphicAt
    rw [show (fun s : ℂ ↦ (s - z₀)⁻¹ + g s) = (fun s : ℂ ↦ (s - z₀)⁻¹) + g from rfl, had,
      TauCeti.Contour.residue_eq_zero_of_analyticAt hg, add_zero]
    simpa [div_eq_mul_inv] using TauCeti.Contour.residue_const_div_sub_pow (1 : ℂ) z₀ 0

/-- **Erratum 1a (`eq:transitionformula`, `Revised_Laplace_ghosts.tex` L345)**:
`F(s) = (s - i)⁻¹ + (s + i)⁻¹` forms an `IsAbsContLaplacePair` on `Ω_{-1, 1}`
satisfying `SatisfiesPLCondition F (-1) 1` with simple poles at `±i` and residues `1`, yet at
`t = 1` the expression `e^t · 1 + e^{-t} · 1` (without the `i` factor in `e^{i p_n t}`)
strictly differs from `f_r(1) - f_l(1) = 2 cos 1`. -/
theorem erratum1_missing_I_counterexample :
    let F : ℂ → ℂ := fun s ↦ (s - Complex.I)⁻¹ + (s + Complex.I)⁻¹
    let f_l : ℝ → ℂ := fun t ↦ if t < 0 then -2 * Complex.cos (t : ℂ) else 0
    let f_r : ℝ → ℂ := fun t ↦ if 0 ≤ t then 2 * Complex.cos (t : ℂ) else 0
    IsAbsContLaplacePair F f_l f_r ((-1 : ℝ) : EReal) 0 (1 : EReal) ∧
      SatisfiesPLCondition F (-1) 1 ∧
      Complex.IsPoleOfOrderAt F Complex.I 1 ∧
      Complex.IsPoleOfOrderAt F (-Complex.I) 1 ∧
      TauCeti.Contour.residue F Complex.I = 1 ∧
      TauCeti.Contour.residue F (-Complex.I) = 1 ∧
      f_r 1 - f_l 1 ≠ Complex.exp ((1 : ℂ) * 1) * 1 + Complex.exp ((1 : ℂ) * (-1)) * 1 := by
  intro F f_l f_r
  have hF_mero : MeromorphicOn F univ := fun _ _ ↦
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).add
      ((analyticAt_id.add analyticAt_const).meromorphicAt.inv)
  have hcos : LocallyIntegrable (fun t : ℝ ↦ 2 * Complex.cos (t : ℂ)) volume :=
    (by fun_prop : Continuous fun t : ℝ ↦ 2 * Complex.cos (t : ℂ)).locallyIntegrable
  have hLP : IsAbsContLaplacePair F f_l f_r ((-1 : ℝ) : EReal) 0 (1 : EReal) :=
    { hac := EReal.coe_lt_coe_iff.2 (by norm_num)
      hcb := EReal.coe_lt_coe_iff.2 (by norm_num)
      meromorphicOn := fun s _ ↦ hF_mero s (mem_univ s)
      locInt_left := (show f_l = (Iio (0 : ℝ)).indicator (fun t ↦ -(2 * Complex.cos (t : ℂ))) from
        funext fun t ↦ by by_cases ht : t < 0 <;> simp [f_l, indicator, mem_Iio, ht, neg_mul]) ▸
        hcos.neg.indicator measurableSet_Iio
      locInt_right := (show f_r = (Ici (0 : ℝ)).indicator (fun t ↦ 2 * Complex.cos (t : ℂ)) from
        funext fun t ↦ by by_cases ht : 0 ≤ t <;> simp [f_r, indicator, mem_Ici, ht]) ▸
        hcos.indicator measurableSet_Ici
      rep_left := fun s hs ↦ by
        have hs0 : s.re < 0 := EReal.coe_lt_coe_iff.1 ((mem_verticalStrip_iff _ _ _).1 hs).2
        obtain ⟨hi1, hv1⟩ := cexp_Iic_pair (a := -(s - Complex.I)) (by simp [hs0])
        obtain ⟨hi2, hv2⟩ := cexp_Iic_pair (a := -(s + Complex.I)) (by simp [hs0])
        have heq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f_l t) =
            (Iio (0 : ℝ)).indicator (fun t : ℝ ↦ -(Complex.exp (-(s - Complex.I) * (t : ℂ)) +
              Complex.exp (-(s + Complex.I) * (t : ℂ)))) := by
          ext t; by_cases ht : t < 0
          · simp only [f_l, ht, ↓reduceIte, mem_Iio, indicator_of_mem]
            rw [show Complex.exp (-s * (t : ℂ)) * (-2 * Complex.cos (t : ℂ)) =
                -(Complex.exp (-s * (t : ℂ)) * (2 * Complex.cos (t : ℂ))) by ring,
              cexp_mul_two_cos]
          · simp [f_l, ht]
        have hval : ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * f_l t = F s := by
          rw [heq, integral_indicator measurableSet_Iio, integral_neg,
            setIntegral_congr_set Iio_ae_eq_Iic, integral_add hi1 hi2, hv1, hv2]
          simp only [F, inv_neg]; ring
        exact hval ▸ tendsto_bilateral_of_integrable (heq ▸ (integrable_indicator_iff
          measurableSet_Iio).2 ((integrableOn_Iic_iff_integrableOn_Iio).1 (hi1.add hi2)).neg)
      rep_right := fun s hs ↦ by
        have hs0 : 0 < s.re := EReal.coe_lt_coe_iff.1 ((mem_verticalStrip_iff _ _ _).1 hs).1
        obtain ⟨hi1, hv1⟩ := cexp_Ioi_pair (a := -(s - Complex.I)) (by simp [hs0])
        obtain ⟨hi2, hv2⟩ := cexp_Ioi_pair (a := -(s + Complex.I)) (by simp [hs0])
        have heq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f_r t) =
            (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Complex.exp (-(s - Complex.I) * (t : ℂ)) +
              Complex.exp (-(s + Complex.I) * (t : ℂ))) := by
          ext t; by_cases ht : 0 ≤ t
          · simp only [f_r, ht, ↓reduceIte, mem_Ici, indicator_of_mem, cexp_mul_two_cos]
          · simp [f_r, ht]
        have hval : ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * f_r t = F s := by
          rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
            integral_add hi1 hi2, hv1, hv2]
          simp only [F, inv_neg]; ring
        exact hval ▸ tendsto_bilateral_of_integrable (heq ▸ (integrable_indicator_iff
          measurableSet_Ici).2 ((integrableOn_Ici_iff_integrableOn_Ioi).2 (hi1.add hi2))) }
  have hPL : SatisfiesPLCondition F (-1) 1 :=
    { hab := by norm_num
      meromorphicOn := fun s _ ↦ hF_mero s (mem_univ s)
      continuousOn_boundary := fun s hs ↦ by
        have hre : s.re ≠ 0 := by rcases hs with h | h <;> linarith
        exact (((continuousAt_id.sub (continuousAt_const :
          ContinuousAt (fun _ : ℂ ↦ Complex.I) s)).inv₀
          fun h ↦ hre (by simpa using congrArg Complex.re h)).add
          ((continuousAt_id.add (continuousAt_const :
            ContinuousAt (fun _ : ℂ ↦ Complex.I) s)).inv₀
            fun h ↦ hre (by simpa using congrArg Complex.re h))).continuousWithinAt
      exists_bound := by
        refine ⟨2, by norm_num, 1, one_pos, 2, by norm_num, 1, one_pos, ?_, fun x _ y _ ↦ ?_⟩
        · rw [show |(1 : ℝ) - (-1)| = 2 by norm_num, lt_div_iff₀ two_pos]
          linarith [Real.pi_gt_three]
        · have hbd1 (c : ℝ) (hc : |c| = 1) :
              1 ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - (c : ℂ) * Complex.I‖ := by
            have := abs_sub_abs_le_abs_sub y c; rw [hc] at this
            exact (by linarith : 1 ≤ |y - c|).trans (by
              simpa [Complex.sub_im] using
                Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I - (c : ℂ) * Complex.I))
          have hF_bd : ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 :=
            (norm_add_le _ _).trans <| by
              rw [norm_inv, norm_inv]
              exact (add_le_add (inv_le_one_of_one_le₀ (by simpa using hbd1 1 (abs_of_pos one_pos)))
                (inv_le_one_of_one_le₀ (by simpa [sub_neg_eq_add] using hbd1 (-1) (by norm_num))))
                |>.trans_eq one_add_one_eq_two
          exact hF_bd.trans (le_mul_of_one_le_right zero_le_two
            (Real.one_le_exp (mul_nonneg zero_le_one (Real.exp_pos _).le))) }
  have hp_pos := pole_and_residue_inv_add (z₀ := Complex.I) (g := fun s ↦ (s + Complex.I)⁻¹)
    ((analyticAt_id.add (analyticAt_const (v := Complex.I))).inv fun h ↦ by
      have := congrArg Complex.im h; norm_num at this)
  have hF_neg : F = fun s : ℂ ↦ (s - (-Complex.I))⁻¹ + (s - Complex.I)⁻¹ := by
    ext s; simp only [F, sub_neg_eq_add]; ring
  have hp_neg := pole_and_residue_inv_add (z₀ := -Complex.I) (g := fun s ↦ (s - Complex.I)⁻¹)
    ((analyticAt_id.sub (analyticAt_const (v := Complex.I))).inv fun h ↦ by
      have := congrArg Complex.im h; norm_num at this)
  rw [← hF_neg] at hp_neg
  refine ⟨hLP, hPL, hp_pos.1, hp_neg.1, hp_pos.2, hp_neg.2, fun heq ↦ ?_⟩
  have hre := congrArg Complex.re heq
  have hL : (f_r 1 - f_l 1).re ≤ 2 := by
    rw [show f_r 1 - f_l 1 = 2 * Complex.cos (1 : ℂ) by simp [f_r, f_l],
      show (2 * Complex.cos (1 : ℂ)).re = 2 * Real.cos 1 by simpa using Complex.cos_ofReal_re 1]
    linarith [Real.cos_le_one 1]
  have he1 : (Complex.exp (1 : ℂ)).re = Real.exp 1 := by simpa using Complex.exp_ofReal_re 1
  have he2 : (Complex.exp (-1 : ℂ)).re = Real.exp (-1) := by simpa using Complex.exp_ofReal_re (-1)
  simp only [mul_one, mul_neg, Complex.add_re, he1, he2] at hre
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0), Real.exp_pos (-1)]

/-- **Erratum 1b (`eq:differentiationofresidues`, TeX L411–414)**: differentiating
`Res_{s = i p} (e^{s u} F(s) / s)` at `p = 1`, `u = π` for `F(s) = (s - i)⁻¹` gives
`e^{i π} = -1`, whereas the literal unmultiplied RHS at L411–414 equals `1`. -/
theorem erratum1_differentiation_missing_exp_counterexample :
    let F : ℂ → ℂ := fun s ↦ (s - Complex.I)⁻¹
    let a : ℕ → ℂ := fun k ↦ if k = 1 then 1 else 0
    HasDerivAt
      (fun u : ℝ ↦ TauCeti.Contour.residue
        (fun s : ℂ ↦ Complex.exp (s * (u : ℂ)) * F s / s) ((1 : ℝ) * Complex.I))
      (-1) Real.pi ∧
      (-1 : ℂ) ≠ ∑ k ∈ Finset.Icc 1 1,
        a k * ((Real.pi : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  intro F a
  have hd := hasDerivAt_residue_cexp_mul_div_of_laurent (p := 1) one_ne_zero (r := 1) (a := a)
    (F := F) (g := fun _ ↦ 0) analyticAt_const
    (Eventually.of_forall fun s ↦ by simp [F, a, Finset.Icc_self]) Real.pi
  simp only [Complex.ofReal_one, one_mul, Finset.Icc_self, Finset.sum_singleton, a, ↓reduceIte,
    Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hd
  rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at hd
  exact ⟨by simpa using hd, by simp [a, Finset.Icc_self]; norm_num⟩

/-! ### Erratum 2: Periodicity and Pointwise Convergence (`ex:periodic`) -/

/-- **Erratum 2a (`ex:periodic`, TeX L734–736)**: `sgn (sin t)` is not `π`-periodic (it is
`π`-antiperiodic and `2π`-periodic), since `sgnSin (π/2 + π) = -1 ≠ 1 = sgnSin (π/2)`. -/
theorem erratum2_sgnSin_not_pi_periodic : ¬ Function.Periodic sgnSin Real.pi := by
  intro h
  have h0 := h (Real.pi / 2)
  rw [sgnSin_add_pi, sgnSin_apply, Real.sin_pi_div_two, Real.sign_one, Complex.ofReal_one] at h0
  norm_num at h0

/-- **Erratum 2b (`eq:fouriertransition`, TeX L714–718, L743)**: the `2π`-periodic indicator `f₀` of
`2πℤ` is bounded and measurable with identically zero `periodicPeriodLaplace`, `periodicLaplace`,
residues, and Fourier coefficients, yet `periodicRightFn f₀ 0 - periodicLeftFn f₀ 0 = 1 ≠ 0`. -/
theorem erratum2_bounded_periodic_pointwise_counterexample :
    let f₀ : ℝ → ℂ := (Set.range fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi)).indicator (fun _ ↦ 1)
    Function.Periodic f₀ (2 * Real.pi) ∧
      (∀ t : ℝ, ‖f₀ t‖ ≤ 1) ∧
      AEStronglyMeasurable f₀ volume ∧
      periodicPeriodLaplace f₀ (2 * Real.pi) = 0 ∧
      periodicLaplace f₀ (2 * Real.pi) = 0 ∧
      (∀ n : ℤ, TauCeti.Contour.residue (periodicLaplace f₀ (2 * Real.pi))
        (((2 * Real.pi * (n : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 0) ∧
      (∀ (hT : Fact (0 < 2 * Real.pi)) (hf : Function.Periodic f₀ (2 * Real.pi)) (n : ℤ),
        @fourierCoeff (2 * Real.pi) hT ℂ _ _ hf.lift n = 0) ∧
      periodicRightFn f₀ 0 - periodicLeftFn f₀ 0 ≠ 0 := by
  classical
  intro f₀
  have hper : Function.Periodic f₀ (2 * Real.pi) := fun t ↦ by
    dsimp only [f₀]; simp only [Set.indicator_apply, Set.mem_range]
    exact if_congr ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by push_cast; linarith⟩,
      fun ⟨k, hk⟩ ↦ ⟨k + 1, by push_cast; linarith⟩⟩ rfl rfl
  have hae : f₀ =ᵐ[volume] 0 := by
    filter_upwards [(Set.countable_range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi))).ae_notMem volume]
      with t ht
    simp [f₀, ht]
  have hperLap : periodicPeriodLaplace f₀ (2 * Real.pi) = 0 := by
    ext s; rw [periodicPeriodLaplace_apply, Pi.zero_apply]
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [hae] with u hu _; simp [hu]
  have hlap : periodicLaplace f₀ (2 * Real.pi) = 0 := by
    ext s; rw [periodicLaplace_apply, hperLap, Pi.zero_apply, zero_div]
  refine ⟨hper, fun t ↦ by dsimp only [f₀]; rw [Set.indicator_apply]; split_ifs <;> norm_num,
    aestronglyMeasurable_zero.congr hae.symm, hperLap, hlap,
    fun _ ↦ by rw [hlap]; exact TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const,
    fun _ hf n ↦ by rw [fourierCoeff_periodicLift_eq hf n, hperLap, Pi.zero_apply, mul_zero], ?_⟩
  rw [periodicRightFn_sub_periodicLeftFn]
  dsimp only [f₀]
  rw [Set.indicator_of_mem (⟨0, by simp⟩ : (0 : ℝ) ∈ Set.range _)]
  exact one_ne_zero

/-! ### Erratum 3: Stepanoff Almost Periodic Accumulation Counterexample (`ex:almostperiodic`) -/

/-- Concrete Stepanoff almost periodic function `∑_{k ≥ 0} 2^{-(k+1)} e^{i 2^{-(k+1)} t}` whose
Bohr spectrum `{2^{-(k+1)} : k ∈ ℕ}` accumulates at `0` (`ex:almostperiodic`, TeX L767). -/
def apAccumExample (t : ℝ) : ℂ :=
  ∑' k : ℕ, ((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) *
    Complex.exp (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) * Complex.I * (t : ℂ))

/-- Function-level unfolding of `apAccumExample`. -/
theorem apAccumExample_def :
    apAccumExample = fun t : ℝ ↦
      ∑' k : ℕ, ((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) *
        Complex.exp (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) * Complex.I * (t : ℂ)) := by
  unfold apAccumExample; rfl

/-- Pointwise evaluation of `apAccumExample`. -/
@[simp, grind =]
theorem apAccumExample_apply (t : ℝ) :
    apAccumExample t =
      ∑' k : ℕ, ((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) *
        Complex.exp (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) * Complex.I * (t : ℂ)) := by
  unfold apAccumExample; rfl

private lemma coe_two_zpow (k : ℕ) :
    (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) = ((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) := by
  push_cast; rfl

private lemma apAccum_weight_hasSum : HasSum (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ))) 1 := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
    (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [show -(k + 1 : ℤ) = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add₀ (by norm_num),
    zpow_neg_one, zpow_neg, zpow_natCast, one_div, inv_pow]

private lemma exists_two_zpow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (2 : ℝ) ^ (-(N : ℤ)) < ε := by
  obtain ⟨N₀, hN₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)).eventually (Metric.ball_mem_nhds 0 hε)).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ N), zpow_neg,
    zpow_natCast, one_div, inv_pow] using hN₀ N hN

private lemma apAccum_freq_injective :
    Function.Injective (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ))) := fun j k hjk ↦ by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd hjk (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
      (by omega : -(k + 1 : ℤ) < -(j + 1 : ℤ))).ne'
  · exact absurd hjk (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
      (by omega : -(j + 1 : ℤ) < -(k + 1 : ℤ))).ne

private lemma norm_apTerm (k : ℕ) (t : ℝ) :
    ‖((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) *
      Complex.exp (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) * Complex.I * (t : ℂ))‖ =
      (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
  rw [← coe_two_zpow, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zpow_pos two_pos _), show (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) * Complex.I *
    (t : ℂ) = ((((2 : ℝ) ^ (-(k + 1 : ℤ)) * t : ℝ)) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero, mul_one]

private lemma continuous_apAccumExample : Continuous apAccumExample :=
  apAccumExample_def ▸ continuous_tsum (u := fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ)))
    (fun _ ↦ by fun_prop) apAccum_weight_hasSum.summable fun k t ↦ (norm_apTerm k t).le

private def apAccumPartial (N : ℕ) : ℝ → ℂ :=
  Fourier.trigPolynomial (Finset.image (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ))) (Finset.range N))
    (fun lam ↦ (lam : ℂ))

private lemma norm_apAccumExample_sub_partial_le (N : ℕ) (t : ℝ) :
    ‖apAccumExample t - apAccumPartial N t‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
  let term : ℕ → ℂ := fun k ↦ ((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) *
    Complex.exp (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) * Complex.I * (t : ℂ))
  have hpart : apAccumPartial N t = ∑ k ∈ Finset.range N, term k := by
    dsimp [apAccumPartial, term]
    rw [Fourier.trigPolynomial_complex_apply,
      Finset.sum_image (fun _ _ _ _ h ↦ apAccum_freq_injective h)]
    push_cast; rfl
  have hsum_term : Summable term :=
    apAccum_weight_hasSum.summable.of_norm_bounded (fun k ↦ (norm_apTerm k t).le)
  have hdiff : apAccumExample t - apAccumPartial N t = ∑' k : ℕ, term (k + N) := by
    rw [apAccumExample_apply, hpart]
    change (∑' k : ℕ, term k) - ∑ k ∈ Finset.range N, term k = _
    rw [← hsum_term.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hnorm_tail : Summable (fun k : ℕ ↦ ‖term (k + N)‖) := by
    simp only [term]; simp_rw [norm_apTerm]
    exact (summable_nat_add_iff N).2 apAccum_weight_hasSum.summable
  rw [hdiff]
  calc ‖∑' k : ℕ, term (k + N)‖
      ≤ ∑' k : ℕ, ‖term (k + N)‖ := norm_tsum_le_tsum_norm hnorm_tail
    _ = ∑' k : ℕ, (2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ (-(k + 1 : ℤ)) := tsum_congr fun k ↦ by
        rw [norm_apTerm, show -(↑(k + N) + 1 : ℤ) = -(N : ℤ) + -(k + 1 : ℤ) by push_cast; ring,
          zpow_add₀ (by norm_num)]
    _ = (2 : ℝ) ^ (-(N : ℤ)) := by rw [tsum_mul_left, apAccum_weight_hasSum.tsum_eq, mul_one]

/-- `apAccumExample` is Stepanoff almost periodic (`Fourier.IsStepanoffAlmostPeriodic`). -/
theorem isStepanoffAlmostPeriodic_apAccumExample :
    Fourier.IsStepanoffAlmostPeriodic apAccumExample := by
  rw [Fourier.isStepanoffAlmostPeriodic_iff]
  refine ⟨continuous_apAccumExample.locallyIntegrable, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_two_zpow_lt hε
  exact ⟨Finset.image (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ))) (Finset.range N),
    fun lam ↦ (lam : ℂ), (Fourier.stepanoffENorm_le_of_norm_le
      (norm_apAccumExample_sub_partial_le N)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (hN N le_rfl))⟩

/-- Exact Bohr–Fourier coefficients of `apAccumExample` at the spectral frequencies `2^{-(k+1)}`.
-/
theorem bohrFourierCoeff_apAccumExample (k : ℕ) :
    Fourier.bohrFourierCoeff apAccumExample ((2 : ℝ) ^ (-(k + 1 : ℤ))) =
      ((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) := by
  refine sub_eq_zero.1 <| norm_eq_zero.1 <| le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_two_zpow_lt hε
  let N : ℕ := max N₀ (k + 1)
  have hmem : (2 : ℝ) ^ (-(k + 1 : ℤ)) ∈
      Finset.image (fun j : ℕ ↦ (2 : ℝ) ^ (-(j + 1 : ℤ))) (Finset.range N) :=
    Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩
  have hpart_ap : Fourier.IsStepanoffAlmostPeriodic (apAccumPartial N) := by
    unfold apAccumPartial; exact Fourier.isStepanoffAlmostPeriodic_trigPolynomial _ _
  have hcoeff_sub :
      Fourier.bohrFourierCoeff (apAccumExample - apAccumPartial N) ((2 : ℝ) ^ (-(k + 1 : ℤ))) =
        Fourier.bohrFourierCoeff apAccumExample ((2 : ℝ) ^ (-(k + 1 : ℤ))) -
          ((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) := by
    rw [isStepanoffAlmostPeriodic_apAccumExample.bohrFourierCoeff_sub hpart_ap]
    have htrig : Fourier.bohrFourierCoeff (apAccumPartial N) ((2 : ℝ) ^ (-(k + 1 : ℤ))) =
        ((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) := by
      unfold apAccumPartial
      rw [Fourier.bohrFourierCoeff_trigPolynomial, ite_eq_left_iff.2 fun h ↦ absurd hmem h]
      push_cast; rfl
    rw [htrig]
  have hbd := (isStepanoffAlmostPeriodic_apAccumExample.sub
    hpart_ap).norm_bohrFourierCoeff_le_stepanoffNorm ((2 : ℝ) ^ (-(k + 1 : ℤ)))
  have hst := Fourier.stepanoffNorm_le_of_norm_le (norm_apAccumExample_sub_partial_le N)
  rw [hcoeff_sub] at hbd; linarith [hbd.trans (hst.trans (hN₀ N (le_max_left _ _)).le)]

private lemma apAccum_eq_tsum_of_re_pos {F : ℂ → ℂ}
    (hLP : IsLaplacePair F (absContPrimitive (apLeftFn apAccumExample))
      (absContPrimitive (apRightFn apAccumExample)) ⊥ 0 ⊤) {s : ℂ} (hs : 0 < s.re) :
    F s = ∑' k : ℕ, (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) /
      (s - (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) * Complex.I) := by
  have hbi := (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).1 hLP.rep_right s
    (EReal.coe_lt_coe_iff.2 hs) (EReal.coe_lt_top _)
  have ht1 := (hasBilateralLaplace_absContPrimitive_iff
    (locallyIntegrable_apRightFn continuous_apAccumExample.locallyIntegrable) s (F s)).1 hbi
  have hFs : F s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * apAccumExample t :=
    tendsto_nhds_unique ht1 (tendsto_bilateral_cexp_apRightFn
      isStepanoffAlmostPeriodic_apAccumExample hs)
  let lam : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k + 1 : ℤ))
  let term : ℕ → ℝ → ℂ := fun k t ↦ (lam k : ℂ) *
    Complex.exp (-(s - (lam k : ℂ) * Complex.I) * (t : ℂ))
  have hterm_norm (k : ℕ) (t : ℝ) : ‖term k t‖ = lam k * Real.exp (-s.re * t) := by
    dsimp [term]
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zpow_pos two_pos _)]
    simp [Complex.sub_re]
  have hterm_int (k : ℕ) : Integrable (term k) (volume.restrict (Ioi 0)) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs) 0).const_mul (lam k)).mono'
      (by fun_prop : Continuous (term k)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ (hterm_norm k t).le)
  have hterm_sum : Summable fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖term k t‖ := by
    simp_rw [hterm_norm, integral_const_mul]; exact apAccum_weight_hasSum.summable.mul_right _
  have hint_eq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * apAccumExample t) =
      fun t : ℝ ↦ ∑' k : ℕ, term k t := by
    ext t; rw [apAccumExample_apply, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp [term, lam]; push_cast; rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
  rw [hFs, hint_eq, ← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hterm_sum]
  refine tsum_congr fun k ↦ ?_
  dsimp [term]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simp [hs] : (-(s - (lam k : ℂ) *
    Complex.I)).re < 0) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_mul_inv]
  dsimp [lam]; rw [inv_neg]; ring

/-- **Erratum 3a (`ex:almostperiodic`, TeX L767)**: `apAccumExample` admits no meromorphic Laplace
pair on `ℂ` (in the Stieltjes primitive sense `(absContPrimitive f_l, absContPrimitive f_r)`),
because any such function would have simple poles at `i · 2^{-(k+1)}` accumulating at `0`. -/
theorem erratum3_no_meromorphic_laplacePair :
    ¬ ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      IsLaplacePair F (absContPrimitive (apLeftFn apAccumExample))
        (absContPrimitive (apRightFn apAccumExample)) ⊥ 0 ⊤ := by
  rintro ⟨F, hMero, hLP⟩
  obtain ⟨r, hr, hF_diff⟩ := Complex.hasIsolatedSingularityAt_iff_exists_ball.1
    (Complex.hasIsolatedSingularityAt_of_meromorphicAt (hMero 0 (mem_univ 0)))
  obtain ⟨N₀, hN₀⟩ := exists_two_zpow_lt (half_pos hr)
  let N : ℕ := N₀ + 1
  let lam : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k + 1 : ℤ))
  have hlamN_lt : lam N < r / 2 := hN₀ (N + 1) (by omega)
  have hlamN_pos : 0 < lam N := zpow_pos two_pos _
  let sN : ℂ := (lam N : ℂ) * Complex.I
  let δ : ℝ := lam N / 4
  have hδ : 0 < δ := by positivity
  have hgap : ∀ k : ℕ, k ≠ N → 2 * δ ≤ |lam k - lam N| := fun k hk ↦ by
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have h1 : lam (N - 1) = 2 * lam N := by
        dsimp [lam]; rw [show -(↑(N - 1) + 1 : ℤ) = 1 + -(N + 1 : ℤ) by omega,
          zpow_add₀ (by norm_num), zpow_one]
      have h2 : lam (N - 1) ≤ lam k := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      rw [abs_of_nonneg (by linarith)]; dsimp [δ]; linarith
    · have h1 : lam (N + 1) = lam N / 2 := by
        dsimp [lam]; rw [show -(↑N + 1 + 1 : ℤ) = (-1 : ℤ) + -(N + 1 : ℤ) by omega,
          zpow_add₀ (by norm_num), zpow_neg_one]; ring
      have h2 : lam k ≤ lam (N + 1) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      rw [abs_of_nonpos (by linarith)]; dsimp [δ]; linarith
  let Rterm : ℕ → ℂ → ℂ := fun k s ↦
    if k = N then 0 else (lam k : ℂ) / (s - (lam k : ℂ) * Complex.I)
  let R : ℂ → ℂ := fun s ↦ ∑' k : ℕ, Rterm k s
  have hdist_low (k : ℕ) (hk : k ≠ N) {s : ℂ} (hs : s ∈ Metric.ball sN δ) :
      δ ≤ ‖s - (lam k : ℂ) * Complex.I‖ := by
    have him : |s.im - lam N| < δ :=
      lt_of_le_of_lt (by simpa [sN, Complex.sub_im] using Complex.abs_im_le_norm (s - sN))
        (by simpa [dist_eq_norm] using Metric.mem_ball.1 hs)
    have htri : |lam k - lam N| ≤ |s.im - lam k| + |s.im - lam N| := by
      simpa [abs_sub_comm] using abs_sub_le (lam k) s.im (lam N)
    exact (by linarith [hgap k hk] : δ ≤ |s.im - lam k|).trans
      (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (s - (lam k : ℂ) * Complex.I))
  have hR_bd (k : ℕ) {s : ℂ} (hs : s ∈ Metric.ball sN δ) : ‖Rterm k s‖ ≤ lam k / δ := by
    dsimp [Rterm]; split_ifs with hk
    · rw [norm_zero]; positivity
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zpow_pos two_pos _)]
      exact div_le_div_of_nonneg_left (zpow_pos two_pos _).le hδ (hdist_low k hk hs)
  have hR_diff (k : ℕ) (s : ℂ) (hs : s ∈ Metric.ball sN δ) : DifferentiableAt ℂ (Rterm k) s := by
    dsimp [Rterm]; by_cases hk : k = N
    · simp only [hk, ↓reduceIte]; exact differentiableAt_const 0
    · rw [show (fun z : ℂ ↦ if k = N then 0 else (lam k : ℂ) / (z - (lam k : ℂ) * Complex.I)) =
          fun z : ℂ ↦ (lam k : ℂ) / (z - (lam k : ℂ) * Complex.I) from
        funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
        (norm_pos_iff.1 (lt_of_lt_of_le hδ (hdist_low k hk hs)))
  have hR_diffOn : DifferentiableOn ℂ R (Metric.ball sN δ) :=
    (SummableLocallyUniformlyOn_of_locally_bounded Metric.isOpen_ball fun K hK _ ↦
      ⟨fun k ↦ lam k / δ, apAccum_weight_hasSum.summable.div_const δ,
        fun k s hs ↦ hR_bd k (hK hs)⟩).differentiableOn Metric.isOpen_ball hR_diff
  let δ₀ : ℝ := min δ (r / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (half_pos hr)
  have hsN_norm : ‖sN‖ = lam N := by
    rw [show sN = (lam N : ℂ) * Complex.I from rfl, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hlamN_pos, Complex.norm_I, mul_one]
  have hB₀_sub1 : Metric.ball sN δ₀ ⊆ Metric.ball 0 r \ {0} := fun s hs ↦ by
    have hs_dist : dist s sN < δ₀ := Metric.mem_ball.1 hs
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      calc ‖s‖ ≤ ‖sN‖ + ‖s - sN‖ := norm_le_norm_add_norm_sub' s sN
        _ < lam N + δ₀ := by rw [← dist_eq_norm, hsN_norm]; gcongr
        _ ≤ r / 2 + r / 2 := add_le_add hlamN_lt.le (min_le_right _ _)
        _ = r := add_halves r
    · rw [mem_singleton_iff.1 h0, dist_zero_left, hsN_norm] at hs_dist
      linarith [show δ₀ ≤ lam N / 4 from min_le_left _ _]
  let G : ℂ → ℂ := fun s ↦ (F s - R s) * (s - sN)
  let u : ℕ → ℂ := fun m ↦ sN + ((δ₀ / (m + 2 : ℝ) : ℝ) : ℂ)
  have hu_mem (m : ℕ) : u m ∈ Metric.ball sN δ₀ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact div_lt_self hδ₀ (by norm_cast; omega)
  have hu_ne (m : ℕ) : u m ≠ sN := fun hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [u, sN, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero] at hre
    linarith [show (0 : ℝ) < δ₀ / (m + 2 : ℝ) by positivity]
  have hu_lim : Tendsto u atTop (𝓝 sN) := by
    simpa [u] using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2
        tendsto_natCast_atTop_atTop))).congr fun _ ↦ rfl)
  have hG_u (m : ℕ) : G (u m) = (lam N : ℂ) := by
    have hre : 0 < (u m).re := by
      simp only [u, sN, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero]; positivity
    let headTerm : ℕ → ℂ := fun k ↦ if k = N then (lam N : ℂ) / (u m - sN) else 0
    have hsumm : Summable fun k : ℕ ↦ (lam k : ℂ) / (u m - (lam k : ℂ) * Complex.I) := by
      refine (((apAccum_weight_hasSum.summable.div_const δ).of_norm_bounded fun k ↦
        hR_bd k (Metric.ball_subset_ball (min_le_left _ _) (hu_mem m))).add
        (summable_of_ne_finset_zero (f := headTerm) (s := {N}) fun k hk ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_singleton.not.1 hk))).congr
          fun k ↦ ?_
      dsimp [Rterm, headTerm]; split_ifs with hk
      · subst hk; simp [sN]
      · simp
    have hF_um : F (u m) = ∑' k : ℕ, (lam k : ℂ) / (u m - (lam k : ℂ) * Complex.I) :=
      apAccum_eq_tsum_of_re_pos hLP hre
    have htsum_eq : (∑' k : ℕ, (lam k : ℂ) / (u m - (lam k : ℂ) * Complex.I)) =
        (lam N : ℂ) / (u m - sN) + R (u m) := by
      simpa only [R, Rterm, sN] using hsumm.tsum_eq_add_tsum_ite (b := N)
    dsimp only [G]
    rw [hF_um, htsum_eq, add_sub_cancel_right, div_mul_cancel₀ _ (sub_ne_zero.2 (hu_ne m))]
  have hG_zero := (Complex.eqOn_of_tendsto_eq Metric.isOpen_ball
    (convex_ball sN δ₀).isPreconnected
    (((hF_diff.mono hB₀_sub1).sub (hR_diffOn.mono (Metric.ball_subset_ball (min_le_left _ _)))).mul
      (differentiableOn_id.sub (differentiableOn_const sN)))
    (differentiableOn_const (lam N : ℂ)) (Metric.mem_ball_self hδ₀) hu_ne hu_lim hG_u)
    (Metric.mem_ball_self hδ₀)
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq, sub_self, mul_zero] at hG_zero
  exact hlamN_pos.ne' (Complex.ofReal_eq_zero.1 hG_zero.symm)

/-- **Erratum 3b (`ex:almostperiodic`, TeX L767)**: `apAccumExample` defines no
`IsAbsContLaplacePair` on `ℂ` for any meromorphic `F : ℂ → ℂ`. -/
theorem erratum3_no_meromorphic_absContLaplacePair :
    ¬ ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      IsAbsContLaplacePair F (apLeftFn apAccumExample) (apRightFn apAccumExample) ⊥ 0 ⊤ := by
  rintro ⟨F, hMero, hAC⟩
  exact erratum3_no_meromorphic_laplacePair ⟨F, hMero, hAC.toIsLaplacePair⟩

/-! ### Erratum 4: Gamma Quotient Residue Sign & Complex Polarity (`ex:gamma`) -/

private lemma neg_ne_self_gamma_ratio :
    -(Complex.Gamma (1 + ((0 : ℕ) : ℂ)) / Complex.Gamma (3 / 2 - 1 - ((0 : ℕ) : ℂ))) ≠
      Complex.Gamma (1 + ((0 : ℕ) : ℂ)) / Complex.Gamma (3 / 2 - 1 - ((0 : ℕ) : ℂ)) := by
  have hc_ne : Complex.Gamma 1 / Complex.Gamma (3 / 2 - 1) ≠ 0 :=
    div_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
  intro h
  simp only [Nat.cast_zero, add_zero, sub_zero] at h
  have h2 : 2 * (Complex.Gamma 1 / Complex.Gamma (3 / 2 - 1)) = 0 := by linear_combination -h
  exact hc_ne ((mul_eq_zero.1 h2).resolve_left (by norm_num))

/-- **Erratum 4a (`ex:gamma`, TeX L845)**: at `a = 1`, `b = 3/2`, `n = 0`, the residue of
`gammaQuotient 1 (3/2)` at `s = 1` is `-1 / √π`, opposite in sign to the literal formula
`(-1)^0 / 0! · Γ(1) / Γ(1/2) = +1 / √π`. -/
theorem erratum4_gammaQuotient_residue_sign :
    TauCeti.Contour.residue (gammaQuotient 1 (3 / 2)) (1 + (0 : ℕ)) ≠
      ((-1 : ℂ) ^ (0 : ℕ) / ((0 : ℕ).factorial : ℂ)) *
        (Complex.Gamma (1 + (0 : ℕ)) / Complex.Gamma (3 / 2 - 1 - (0 : ℕ))) := by
  have hab : ∀ k : ℤ, (1 : ℂ) - 3 / 2 ≠ (k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk; norm_num at hre
    have h2 : (-1 : ℤ) = 2 * k := by
      exact_mod_cast (by push_cast; linarith : (-1 : ℝ) = (2 * k : ℤ))
    omega
  rw [residue_gammaQuotient_add_nat (a := 1) (b := 3 / 2) (by norm_num) hab 0,
    gammaRightCoeff_apply]
  simpa only [zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    neg_one_mul] using neg_ne_self_gamma_ratio

/-- **Erratum 4b (`ex:gamma`, TeX L858)**: at `a = 1`, `b = 3/2`, `n = 0`, `t = 0`, the jump
`f_1(0) - f_0(0)` equals `-1 / √π`, opposite in sign to the literal TeX L858 RHS `+1 / √π`. -/
theorem erratum4_gammaRightFn_transition_sign :
    gammaRightFn 1 (3 / 2) 1 0 - gammaRightFn 1 (3 / 2) 0 0 ≠
      Complex.exp ((1 + (0 : ℕ)) * (0 : ℂ)) *
        (((-1 : ℂ) ^ (0 : ℕ) / ((0 : ℕ).factorial : ℂ)) *
          (Complex.Gamma (1 + (0 : ℕ)) / Complex.Gamma (3 / 2 - 1 - (0 : ℕ)))) := by
  rw [gammaRight_transition_formula (a := 1) (b := 3 / 2) (by norm_num) (by norm_num) 0 0,
    gammaRightCoeff_apply]
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_add, pow_one,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, neg_one_mul] using neg_ne_self_gamma_ratio

private lemma im_eq_zero_of_isPolar {F : ℂ → ℂ} {a b : EReal} (hF : IsPolar F a b)
    {x : ℝ} (hx : a < (x : EReal) ∧ (x : EReal) < b) : (F (x : ℂ)).im = 0 := by
  have him_co : ∀ {G : ℂ → ℂ}, IsCoPositiveDefinite G a b → (G (x : ℂ)).im = 0 := fun hG ↦ by
    rw [isCoPositiveDefinite_iff] at hG
    obtain ⟨-, M, _, hM⟩ := hG
    have hx_mem : (x : ℂ) ∈ verticalStrip a b := by rw [mem_verticalStrip_iff]; simpa using hx
    rw [(hM (x : ℂ) hx_mem).2, complexTwoSidedLaplace_apply]
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      integral_complex_ofReal, Complex.ofReal_im]
  rw [isPolar_iff, isCoNegativeDefinite_iff] at hF
  rcases hF with hpos | hneg
  · exact him_co hpos
  · exact neg_eq_zero.1 (by simpa using him_co hneg)

/-- **Erratum 4c (`ex:gamma`, TeX L874–932)**: for nonreal `a = 1 + i`, `b = 2 + i` (so
`0 < Re a, Re b` and `b - a = 1 ∈ ℤ_{>0}`), neither `Γ(a - s) / Γ(b - s)` on `Re s < Re a` nor
`Γ(a : b ; s)` on `0 < Re s < Re a` is polar (`IsPolar`), because their restrictions to real
points in the strip have nonzero imaginary parts. -/
theorem erratum4_complex_ab_not_isPolar :
    let a : ℂ := 1 + Complex.I
    let b : ℂ := 2 + Complex.I
    0 < a.re ∧ 0 < b.re ∧ b - a = 1 ∧
      ¬ IsPolar (fun s : ℂ ↦ Complex.Gamma (a - s) / Complex.Gamma (b - s)) ⊥ (a.re : EReal) ∧
      ¬ IsPolar (gammaQuotient a b) 0 (a.re : EReal) := by
  intro a b
  have hare : a.re = 1 := by simp [a]
  have hbre : b.re = 2 := by simp [b]
  have hba : b - a = 1 := by simp [a, b]; ring
  refine ⟨by linarith, by linarith, hba, fun hpol ↦ ?_, fun hpol ↦ ?_⟩
  · have him := im_eq_zero_of_isPolar hpol (x := 0)
      ⟨EReal.bot_lt_coe 0, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have ha0 : a ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [a] at this
    have hval : Complex.Gamma (a - (0 : ℂ)) / Complex.Gamma (b - (0 : ℂ)) = a⁻¹ := by
      rw [sub_zero, sub_zero, show b = a + 1 by linear_combination hba,
        Complex.Gamma_add_one a ha0, div_mul_cancel_right₀
          (Complex.Gamma_ne_zero_of_re_pos (by linarith))]
    simp only [Complex.ofReal_zero] at him; rw [hval] at him
    have him' : (a⁻¹).im = -1 / 2 := by
      rw [Complex.inv_im, show Complex.normSq a = 2 by simp [a, Complex.normSq_apply]; norm_num]
      simp [a]
    linarith
  · have him := im_eq_zero_of_isPolar hpol (x := 1 / 2)
      ⟨EReal.coe_lt_coe_iff.2 (by norm_num), EReal.coe_lt_coe_iff.2 (by linarith)⟩
    let c : ℂ := a - ((1 / 2 : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [c, a] at this; norm_num at this
    have hval : gammaQuotient a b ((1 / 2 : ℝ) : ℂ) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) / c := by
      rw [gammaQuotient_apply, Complex.Gamma_ofReal,
        show b - ((1 / 2 : ℝ) : ℂ) = c + 1 by dsimp [c]; linear_combination hba,
        Complex.Gamma_add_one c hc_ne]
      change ((Real.Gamma (1 / 2) : ℝ) : ℂ) * Complex.Gamma c / (c * Complex.Gamma c) = _
      rw [mul_div_mul_right _ _ (Complex.Gamma_ne_zero_of_re_pos (by simp [c, a]; norm_num))]
    rw [hval] at him
    have him' : (((Real.Gamma (1 / 2) : ℝ) : ℂ) / c).im = -Real.Gamma (1 / 2) / (5 / 4) := by
      have hsq : Complex.normSq c = 5 / 4 := by rw [Complex.normSq_apply]; simp [c, a]; norm_num
      rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.inv_im, show c.im = 1 by simp [c, a], hsq]
      ring
    linarith [Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-! ### Erratum 5: Clockwise Orientation of `γ_M` in `lem:ghostconstruction` -/

private lemma entire_eq_zero_of_eq_zero_outside_ghostRegion {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hzero : ∀ s ∉ closure (ghostRegion 1), H s = 0) : ∀ s : ℂ, H s = 0 := by
  let u : ℕ → ℂ := fun n ↦ ((1 / (n + 4 : ℝ) : ℝ) : ℂ)
  have hu_out (n : ℕ) : u n ∉ closure (ghostRegion 1) := fun hmem ↦ by
    rw [closure_ghostRegion_eq zero_lt_one] at hmem
    have him : (u n).im = 0 := rfl
    linarith [hmem.1]
  have hu_ne (n : ℕ) : u n ≠ 0 := fun hn ↦ by
    have hre := congrArg Complex.re hn
    dsimp [u] at hre
    exact (by positivity : (0 : ℝ) < 1 / (n + 4 : ℝ)).ne' hre
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop))).congr fun _ ↦ rfl
  exact fun s ↦ Complex.eqOn_zero_of_tendsto_zeros isOpen_univ isPreconnected_univ
    hH.differentiableOn (mem_univ 0) hu_ne hu_lim (fun n ↦ hzero _ (hu_out n)) (mem_univ s)

/-- **Erratum 5 (`lem:ghostconstruction`, `eq:entireghost`, TeX L980–1019, Fig. 4)**: with `γ_M`
oriented clockwise, `ghostCauchyCW 1` strictly disagrees with `ghostEntire` outside
`overline{D_1}`, and no entire function can equal `ghostCauchyCW 1` outside `overline{D_1}` and
`ghostExp + ghostCauchyCW 1` inside `D_1` (the true branches are `-ghostEntire`). -/
theorem erratum5_clockwise_cauchy_not_entire :
    (∃ s ∉ closure (ghostRegion 1), ghostCauchyCW 1 s ≠ ghostEntire s) ∧
      ¬ ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
        (∀ s ∉ closure (ghostRegion 1), E s = ghostCauchyCW 1 s) ∧
        (∀ s ∈ ghostRegion 1, E s = ghostExp s + ghostCauchyCW 1 s) := by
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hzero : ∀ s : ℂ, ghostEntire s = 0 :=
      entire_eq_zero_of_eq_zero_outside_ghostRegion differentiable_ghostEntire fun s hs ↦ by
        have h3 : (2 : ℂ) * ghostEntire s = 0 := by
          linear_combination -(hno s hs) - neg_ghostEntire_eq_ghostCauchyCW_of_notMem_closure
            zero_lt_one hs
        exact (mul_eq_zero.1 h3).resolve_left (by norm_num)
    obtain ⟨y, hy⟩ := ((tendsto_ghostEntire_growth zero_lt_one zero_lt_one).eventually
      (eventually_gt_atTop 1)).exists
    simp [hzero] at hy; linarith
  · rintro ⟨E, hE_diff, hE_out, hE_in⟩
    have hsum_zero : ∀ s : ℂ, E s + ghostEntire s = 0 :=
      entire_eq_zero_of_eq_zero_outside_ghostRegion (hE_diff.add differentiable_ghostEntire)
        fun s hs ↦ by
          rw [hE_out s hs, ← neg_ghostEntire_eq_ghostCauchyCW_of_notMem_closure zero_lt_one hs]
          ring
    have hs₀ : (2 : ℂ) * Complex.I ∈ ghostRegion 1 := by
      rw [mem_ghostRegion_iff]
      simp only [Complex.mul_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
      exact ⟨by norm_num, by simpa using div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2 * 2)⟩
    have h0 := hsum_zero ((2 : ℂ) * Complex.I)
    rw [hE_in _ hs₀] at h0
    have h2e : 2 * ghostExp ((2 : ℂ) * Complex.I) = 0 := by
      linear_combination h0 + neg_ghostEntire_eq_ghostCauchyCW_sub_of_mem zero_lt_one hs₀
    have he_zero := (mul_eq_zero.1 h2e).resolve_left (by norm_num)
    rw [ghostExp_def] at he_zero
    exact Complex.exp_ne_zero _ he_zero

/-! ### Erratum 6: Pointwise vs. Uniform `L^2` Counterexample to Literal `thm:Harper` -/

private def harperMap (s : ℂ) : ℂ :=
  s - 1 / 2 - (2 * Real.pi * Complex.I) / (s + 2)

/-- Counterexample `F(s) = ghostEntire (s - 1/2 - 2πi/(s + 2))` to the literal pointwise `L^2`
hypothesis of `thm:Harper` (`TeX` L1118–1122). -/
def harperCounterexample (s : ℂ) : ℂ :=
  ghostEntire (s - 1 / 2 - (2 * Real.pi * Complex.I) / (s + 2))

/-- Function-level unfolding of `harperCounterexample`. -/
theorem harperCounterexample_def :
    harperCounterexample = fun s : ℂ ↦
      ghostEntire (s - 1 / 2 - (2 * Real.pi * Complex.I) / (s + 2)) := by
  unfold harperCounterexample; rfl

/-- Pointwise evaluation of `harperCounterexample`. -/
@[simp, grind =]
theorem harperCounterexample_apply (s : ℂ) :
    harperCounterexample s = ghostEntire (s - 1 / 2 - (2 * Real.pi * Complex.I) / (s + 2)) := by
  unfold harperCounterexample; rfl

private lemma harperCounterexample_eq_ghostEntire_harperMap (s : ℂ) :
    harperCounterexample s = ghostEntire (harperMap s) := by
  unfold harperCounterexample harperMap; rfl

/-- `harperCounterexample` is holomorphic on `Ω_{-1, 1}` (`TeX` L1118). -/
theorem differentiableOn_harperCounterexample :
    DifferentiableOn ℂ harperCounterexample (verticalStrip (-1 : EReal) 1) := fun s hs ↦ by
  have hs_re : (-1 : ℝ) < s.re := EReal.coe_lt_coe_iff.1 ((mem_verticalStrip_iff _ _ _).1 hs).1
  have hne : s + 2 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  exact (differentiable_ghostEntire.differentiableAt.comp s
    ((differentiableAt_id.sub (differentiableAt_const _)).sub
      ((differentiableAt_const _).div (differentiableAt_id.add (differentiableAt_const _))
        hne))).differentiableWithinAt

private lemma harperMap_re_im (x y : ℝ) (hx : -1 < x) :
    let D : ℝ := (x + 2) ^ 2 + y ^ 2
    0 < D ∧
      (harperMap ((x : ℂ) + (y : ℂ) * Complex.I)).re = x - 1 / 2 - 2 * Real.pi * y / D ∧
      (harperMap ((x : ℂ) + (y : ℂ) * Complex.I)).im = y - 2 * Real.pi * (x + 2) / D := by
  intro D
  have hx2 : 0 < x + 2 := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hden : ((x : ℂ) + (y : ℂ) * Complex.I + 2) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have hquot : (2 * Real.pi * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I + 2) =
      ((2 * Real.pi * y / D : ℝ) : ℂ) + ((2 * Real.pi * (x + 2) / D : ℝ) : ℂ) * Complex.I := by
    rw [div_eq_iff hden]
    have hDinv : D * D⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
    apply Complex.ext
    · simp [div_eq_mul_inv]; ring
    · simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.re_ofNat,
        Complex.im_ofNat, div_eq_mul_inv]
      dsimp [D] at hDinv ⊢; linear_combination -(2 * Real.pi) * hDinv
  refine ⟨hD, ?_, ?_⟩ <;> simp [harperMap, hquot]

private lemma norm_sub_ghostCurves_ge_of_im_gap {w : ℂ} {τ r : ℝ} (hr : r ≤ |w.im - τ|) :
    r ≤ ‖w - ghostRightCurve τ‖ ∧ r ≤ ‖w - ghostLeftCurve τ‖ :=
  ⟨hr.trans <| by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - ghostRightCurve τ),
   hr.trans <| by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - ghostLeftCurve τ)⟩

private lemma norm_sub_ghostCurves_ge_of_abs_re_sub {w : ℂ} {τ r : ℝ} (hτ : 0 < τ)
    (hr : r ≤ abs (|w.re| - Real.pi / (2 * τ))) :
    r ≤ ‖w - ghostRightCurve τ‖ ∧ r ≤ ‖w - ghostLeftCurve τ‖ := by
  have hpi : 0 < Real.pi / (2 * τ) := div_pos Real.pi_pos (by positivity)
  refine ⟨hr.trans ?_, hr.trans ?_⟩
  · exact ((by rw [ghostRightCurve_re, abs_of_pos hpi] : abs (|w.re| - Real.pi / (2 * τ)) =
      abs (|w.re| - |(ghostRightCurve τ).re|)).le.trans (abs_abs_sub_abs_le_abs_sub _ _)).trans
      (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - ghostRightCurve τ))
  · exact ((by rw [ghostLeftCurve_re, neg_div, abs_neg, abs_of_pos hpi] :
      abs (|w.re| - Real.pi / (2 * τ)) = abs (|w.re| - |(ghostLeftCurve τ).re|)).le.trans
      (abs_abs_sub_abs_le_abs_sub _ _)).trans
      (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - ghostLeftCurve τ))

private lemma exists_ghostCauchyCCW_one_split_constants :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {w : ℂ} {T r₁ r₂ : ℝ}, w ∉ ghostContourSet 1 → 2 ≤ T → 0 < r₁ → 0 < r₂ →
        (∀ σ ∈ Icc (-Real.pi / 2) (Real.pi / 2), r₁ ≤ ‖w - ghostBottomPoint 1 σ‖) →
        (∀ τ ∈ Ioc 1 T, r₁ ≤ ‖w - ghostRightCurve τ‖ ∧ r₁ ≤ ‖w - ghostLeftCurve τ‖) →
        (∀ τ ∈ Ioi T, r₂ ≤ ‖w - ghostRightCurve τ‖ ∧ r₂ ≤ ‖w - ghostLeftCurve τ‖) →
        ‖ghostCauchyCCW 1 w‖ ≤ C₁ / r₁ + C₂ * Real.exp (-2 * T) / r₂ := by
  let I_bot : ℝ := ∫ σ in (-Real.pi / 2)..(Real.pi / 2), ‖ghostExp (ghostBottomPoint 1 σ)‖
  have hR_int := integrableOn_ghostRight_of_exp_bound zero_lt_one (G := fun _ ↦ (1 : ℂ))
    continuousOn_const (A := 0) (B := 1) fun _ _ ↦ by simp
  have hL_int := integrableOn_ghostLeft_of_exp_bound zero_lt_one (G := fun _ ↦ (1 : ℂ))
    continuousOn_const (A := 0) (B := 1) fun _ _ ↦ by simp
  let I_R : ℝ := ∫ τ in Ioi 1, ‖ghostRightDeriv τ * ghostExp (ghostRightCurve τ)‖
  let I_L : ℝ := ∫ τ in Ioi 1, ‖ghostLeftDeriv τ * ghostExp (ghostLeftCurve τ)‖
  let C₁ : ℝ := (2 * Real.pi)⁻¹ * (I_bot + I_R + I_L)
  let C₂ : ℝ := (2 * Real.pi)⁻¹ * (Real.pi / 2 + 1)
  have hIbot_nn : 0 ≤ I_bot :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ norm_nonneg _
  have hIR_nn : 0 ≤ I_R := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
  have hIL_nn : 0 ≤ I_L := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
  refine ⟨C₁, C₂, by positivity, by positivity,
    fun {w T r₁ r₂} hw_not hT hr₁ hr₂ hbot hlo hhi ↦ ?_⟩
  have hbot_bd : ‖∫ σ in (-Real.pi / 2)..(Real.pi / 2),
      ghostExp (ghostBottomPoint 1 σ) / (w - ghostBottomPoint 1 σ)‖ ≤ I_bot / r₁ := by
    have hab : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hc1 : ContinuousOn (fun σ : ℝ ↦
        ‖ghostExp (ghostBottomPoint 1 σ) / (w - ghostBottomPoint 1 σ)‖)
        (Icc (-Real.pi / 2) (Real.pi / 2)) :=
      ((ghostExp_continuous.comp (continuous_ghostBottomPoint 1)).continuousOn.div
        ((continuous_const.sub (continuous_ghostBottomPoint 1)).continuousOn)
        fun σ hσ ↦ sub_ne_zero.2 fun h ↦ by
          have := hbot σ hσ; change w = _ at h; rw [h, sub_self, norm_zero] at this; linarith).norm
    have hc2 : ContinuousOn (fun σ : ℝ ↦ ‖ghostExp (ghostBottomPoint 1 σ)‖ / r₁)
        (Icc (-Real.pi / 2) (Real.pi / 2)) :=
      ((ghostExp_continuous.comp (continuous_ghostBottomPoint 1)).continuousOn.norm).div_const _
    calc ‖∫ σ in (-Real.pi / 2)..(Real.pi / 2),
          ghostExp (ghostBottomPoint 1 σ) / (w - ghostBottomPoint 1 σ)‖
        ≤ ∫ σ in (-Real.pi / 2)..(Real.pi / 2),
            ‖ghostExp (ghostBottomPoint 1 σ) / (w - ghostBottomPoint 1 σ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ σ in (-Real.pi / 2)..(Real.pi / 2), ‖ghostExp (ghostBottomPoint 1 σ)‖ / r₁ :=
          intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable_of_Icc hab)
            (hc2.intervalIntegrable_of_Icc hab) fun σ hσ ↦ by
            rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hr₁ (hbot σ hσ)
      _ = I_bot / r₁ := intervalIntegral.integral_div _ _
  have h1T : (1 : ℝ) ≤ T := by linarith
  have hexp_int : IntegrableOn (fun τ : ℝ ↦ Real.exp (-2 * τ)) (Ioi T) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) T
  have hexp_val : ∫ τ in Ioi T, Real.exp (-2 * τ) = Real.exp (-2 * T) / 2 := by
    rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) T]; ring
  have htail_exp {τ : ℝ} (hτ : 2 ≤ τ) :
      Real.exp (-Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2)) ≤ Real.exp (-2 * τ) := by
    have hpi_le : Real.pi / (2 * τ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [Real.pi_lt_four]
    have hsq : (Real.pi / (2 * τ)) ^ 2 ≤ 1 := by
      nlinarith [div_nonneg Real.pi_pos.le (by linarith : (0 : ℝ) ≤ 2 * τ)]
    exact Real.exp_le_exp.2 (by
      linarith [(by nlinarith : 2 * τ ≤ (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2) + 1).trans
        (Real.add_one_le_exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2))])
  have hbranch (c d : ℝ → ℂ)
      (hint : IntegrableOn (fun τ ↦ d τ * (ghostExp (c τ) / (w - c τ))) (Ioi 1))
      (h1_int : IntegrableOn (fun τ ↦ d τ * (ghostExp (c τ) * 1)) (Ioi 1))
      (hd_bd : ∀ {τ : ℝ}, 2 ≤ τ → ‖d τ‖ ≤ Real.pi / 2 + 1)
      (hnorm_e : ∀ {τ : ℝ}, 1 ≤ τ →
        ‖ghostExp (c τ)‖ = Real.exp (-Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2)))
      (hlo_c : ∀ τ ∈ Ioc 1 T, r₁ ≤ ‖w - c τ‖) (hhi_c : ∀ τ ∈ Ioi T, r₂ ≤ ‖w - c τ‖) :
      ‖∫ τ in Ioi 1, d τ * (ghostExp (c τ) / (w - c τ))‖ ≤
        (∫ τ in Ioi 1, ‖d τ * ghostExp (c τ)‖) / r₁ +
          ((Real.pi / 2 + 1) / (2 * r₂)) * Real.exp (-2 * T) := by
    have h1_norm : IntegrableOn (fun τ ↦ ‖d τ * ghostExp (c τ)‖) (Ioi 1) :=
      (h1_int.congr_fun (fun _ _ ↦ by rw [mul_one]) measurableSet_Ioi).norm
    have hsplit : ∫ τ in Ioi 1, d τ * (ghostExp (c τ) / (w - c τ)) =
        (∫ τ in Ioc 1 T, d τ * (ghostExp (c τ) / (w - c τ))) +
          ∫ τ in Ioi T, d τ * (ghostExp (c τ) / (w - c τ)) := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi h1T)),
        Set.Ioc_union_Ioi_eq_Ioi h1T]
    have hlo_bd : ‖∫ τ in Ioc 1 T, d τ * (ghostExp (c τ) / (w - c τ))‖ ≤
        (∫ τ in Ioi 1, ‖d τ * ghostExp (c τ)‖) / r₁ :=
      (norm_integral_le_integral_norm _).trans <|
        ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((h1_norm.mono_set Ioc_subset_Ioi_self).div_const _) <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          rw [mul_div_assoc', norm_div]
          exact div_le_div_of_nonneg_left (norm_nonneg _) hr₁ (hlo_c τ hτ)).trans_eq
          (integral_div _ _)).trans <|
          div_le_div_of_nonneg_right (setIntegral_mono_set h1_norm
            (ae_of_all _ fun _ ↦ norm_nonneg _) Ioc_subset_Ioi_self.eventuallySubset) hr₁.le
    have hhi_bd : ‖∫ τ in Ioi T, d τ * (ghostExp (c τ) / (w - c τ))‖ ≤
        ((Real.pi / 2 + 1) / (2 * r₂)) * Real.exp (-2 * T) :=
      (norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hexp_int.const_mul ((Real.pi / 2 + 1) / r₂)) <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : T < τ)
          have hτ2 : 2 ≤ τ := hT.trans hτ.le
          rw [mul_div_assoc', norm_div, norm_mul, hnorm_e (by linarith), div_mul_eq_mul_div]
          exact div_le_div₀ (by positivity)
            (mul_le_mul (hd_bd hτ2) (htail_exp hτ2) (Real.exp_pos _).le (by positivity))
            hr₂ (hhi_c τ hτ)).trans_eq (by rw [integral_const_mul, hexp_val]; ring)
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hlo_bd hhi_bd)
  have hd_bd {s : ℝ} (hs : s = 1 ∨ s = -1) {τ : ℝ} (hτ : 2 ≤ τ) :
      ‖((s * Real.pi / (2 * τ ^ 2) : ℝ) : ℂ) + Complex.I‖ ≤ Real.pi / 2 + 1 := by
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, hs1, one_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * τ ^ 2), Complex.norm_I]
    gcongr; exact le_mul_of_one_le_right zero_le_two (by nlinarith)
  have hR_bd := hbranch ghostRightCurve ghostRightDeriv
    (integrableOn_ghostRight_cauchy zero_lt_one hw_not) hR_int
    (fun {τ} hτ ↦ by rw [ghostRightDeriv_def]; simpa [neg_mul] using hd_bd (Or.inr rfl) hτ)
    (fun {τ} hτ ↦ norm_ghostExp_ghostRightCurve (by linarith))
    (fun τ hτ ↦ (hlo τ hτ).1) (fun τ hτ ↦ (hhi τ hτ).1)
  have hL_bd := hbranch ghostLeftCurve ghostLeftDeriv
    (integrableOn_ghostLeft_cauchy zero_lt_one hw_not) hL_int
    (fun {τ} hτ ↦ by rw [ghostLeftDeriv_def]; simpa [one_mul] using hd_bd (Or.inl rfl) hτ)
    (fun {τ} hτ ↦ norm_ghostExp_ghostLeftCurve (by linarith))
    (fun τ hτ ↦ (hlo τ hτ).2) (fun τ hτ ↦ (hhi τ hτ).2)
  have hnorm_coeff : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [ghostCauchyCCW_def, ghostContourIntegralCCW_def, ghostRawContourCCW_def, norm_mul,
    hnorm_coeff]
  have htri : ‖(∫ σ in (-Real.pi / (2 * 1))..(Real.pi / (2 * 1)),
        ghostExp (ghostBottomPoint 1 σ) / (w - ghostBottomPoint 1 σ)) +
      (∫ τ in Ioi 1, ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) /
        (w - ghostRightCurve τ))) -
      (∫ τ in Ioi 1, ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) /
        (w - ghostLeftCurve τ)))‖ ≤
      (I_bot / r₁ + (I_R / r₁ + ((Real.pi / 2 + 1) / (2 * r₂)) * Real.exp (-2 * T))) +
        (I_L / r₁ + ((Real.pi / 2 + 1) / (2 * r₂)) * Real.exp (-2 * T)) := by
    rw [mul_one] at *
    exact le_trans (norm_sub_le _ _)
      (add_le_add (le_trans (norm_add_le _ _) (add_le_add hbot_bd hR_bd)) hL_bd)
  calc (2 * Real.pi)⁻¹ * ‖_‖
      ≤ (2 * Real.pi)⁻¹ * ((I_bot / r₁ + (I_R / r₁ + ((Real.pi / 2 + 1) / (2 * r₂)) *
          Real.exp (-2 * T))) + (I_L / r₁ + ((Real.pi / 2 + 1) / (2 * r₂)) *
          Real.exp (-2 * T))) := mul_le_mul_of_nonneg_left htri (by positivity)
    _ = C₁ / r₁ + C₂ * Real.exp (-2 * T) / r₂ := by dsimp [C₁, C₂, I_R, I_L]; ring

private lemma notMem_ghostContourSet_of_notMem_closure {M : ℝ} (hM : 0 < M) {w : ℂ}
    (hw : w ∉ closure (ghostRegion M)) : w ∉ ghostContourSet M := fun hmem ↦ by
  apply hw; rw [closure_ghostRegion_eq hM, mem_ghostContourSet_iff] at *
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact ⟨h1, h2.le⟩; exact ⟨h1.ge, h1 ▸ h2⟩]

private lemma integrable_sq_of_inv_bound {f : ℝ → ℂ} (hf : Continuous f)
    (hbd : ∃ Y > 0, ∃ K ≥ 0, ∀ y : ℝ, Y ≤ |y| → ‖f y‖ ≤ K / |y|) :
    Integrable (fun y : ℝ ↦ ‖f y‖ ^ 2) volume := by
  obtain ⟨Y, hY, K, hK, hle⟩ := hbd
  have hray (g : ℝ → ℂ) (hg : Continuous g) (hbdg : ∀ y > Y, ‖g y‖ ≤ K / y) :
      IntegrableOn (fun y : ℝ ↦ ‖g y‖ ^ 2) (Ioi Y) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hY).const_mul (K ^ 2)).mono'
      (hg.norm.pow 2).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : Y < y)
    rw [Real.norm_of_nonneg (sq_nonneg _),
      show y ^ (-2 : ℝ) = (y ^ 2)⁻¹ by rw [Real.rpow_neg (hY.trans hy).le, Real.rpow_two],
      ← div_eq_mul_inv, ← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbdg y hy) 2
  have hIoi := hray f hf fun y hy ↦ by
    have := hle y (by rw [abs_of_pos (hY.trans hy)]; exact hy.le)
    rwa [abs_of_pos (hY.trans hy)] at this
  have hIio : IntegrableOn (fun y : ℝ ↦ ‖f y‖ ^ 2) (Iio (-Y)) volume := by
    have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun y : ℝ ↦ ‖f (-y)‖ ^ 2) (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding).2 <|
      hray (fun y ↦ f (-y)) (hf.comp continuous_neg) fun y hy ↦ by
        have := hle (-y) (by rw [abs_neg, abs_of_pos (hY.trans hy)]; exact hy.le)
        rwa [abs_neg, abs_of_pos (hY.trans hy)] at this
    rw [show (fun y : ℝ ↦ -y) ⁻¹' Ioi Y = Iio (-Y) by ext y; simp] at hcomp
    exact hcomp.congr_fun (fun _ _ ↦ by simp) measurableSet_Iio
  have huniv : Iio (-Y) ∪ Icc (-Y) Y ∪ Ioi Y = univ := by
    ext y; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge y (-Y) with h1 | h1; · exact Or.inl (Or.inl h1)
    · rcases le_or_gt y Y with h2 | h2 <;> [exact Or.inl (Or.inr ⟨h1, h2⟩); exact Or.inr h2]
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union (hf.norm.pow 2).integrableOn_Icc).union hIoi

/-- Every vertical line `Re s = x` with `-1 < x < 1` has `‖harperCounterexample (x + i y)‖²`
integrable over `y ∈ ℝ` (`eq:l2norm`). -/
theorem integrable_sq_harperCounterexample {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Integrable (fun y : ℝ ↦ ‖harperCounterexample ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)
      volume := by
  have hcont : Continuous fun y : ℝ ↦ harperCounterexample ((x : ℂ) + (y : ℂ) * Complex.I) :=
    differentiableOn_harperCounterexample.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
      rw [mem_verticalStrip_iff]
      simpa [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff] using hx
  refine integrable_sq_of_inv_bound hcont ?_
  obtain ⟨C₁, C₂, hC₁, hC₂, hsplit⟩ := exists_ghostCauchyCCW_one_split_constants
  have hx2 : 0 < 2 * Real.pi * (x + 2) := mul_pos Real.two_pi_pos (by linarith [hx.1])
  have hx2_ub : 2 * Real.pi * (x + 2) < 24 := by
    have : x + 2 < 3 := by linarith [hx.2]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  let Y₀ : ℝ := if x = 1 / 2 then 100 else max 100 (16 * Real.pi / |x - 1 / 2| + 16)
  have hY₀ : 100 ≤ Y₀ := by dsimp [Y₀]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  refine ⟨Y₀, by linarith, max (C₁ + C₂) (20 * C₁ / 3 + 2 * C₂ / Real.pi),
    by positivity, fun y hy ↦ ?_⟩
  rcases le_or_gt y (-Y₀) with hneg | hpos
  · have hy_abs : |y| = -y := abs_of_neg (by linarith)
    obtain ⟨hD, -, him⟩ := harperMap_re_im x y hx.1
    let w := harperMap ((x : ℂ) + (y : ℂ) * Complex.I)
    have hw_im_lt : w.im < y := by
      have : 0 < 2 * Real.pi * (x + 2) / ((x + 2) ^ 2 + y ^ 2) := div_pos hx2 hD
      dsimp [w]; rw [him]; linarith
    have hw_not : w ∉ closure (ghostRegion 1) := by
      rw [closure_ghostRegion_eq zero_lt_one]; rintro ⟨h1, _⟩; linarith
    have hw_bot : ∀ σ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
        |y| ≤ ‖w - ghostBottomPoint 1 σ‖ := fun σ _ ↦
      (by rw [hy_abs]; linarith : |y| ≤ 1 - w.im).trans (by
        simpa [Complex.sub_im, abs_of_neg (by linarith : w.im - 1 < 0)] using
          Complex.abs_im_le_norm (w - ghostBottomPoint 1 σ))
    have hw_curve {τ : ℝ} (hτ : 1 < τ) :=
      norm_sub_ghostCurves_ge_of_im_gap (w := w) (τ := τ) (r := |y|) (by
        rw [abs_of_neg (by linarith : w.im - τ < 0), hy_abs]; linarith)
    have hbd := hsplit (w := w) (T := 2) (r₁ := |y|) (r₂ := |y|)
      (notMem_ghostContourSet_of_notMem_closure zero_lt_one hw_not) le_rfl (by linarith)
      (by linarith) hw_bot (fun τ hτ ↦ hw_curve hτ.1)
      (fun τ hτ ↦ hw_curve (by linarith [mem_Ioi.1 hτ]))
    rw [harperCounterexample_eq_ghostEntire_harperMap, show harperMap _ = w from rfl,
      ghostEntire_eq_ghostCauchyCCW_of_notMem_closure zero_lt_one hw_not]
    have hexp : Real.exp (-2 * (2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    exact hbd.trans (by
      calc C₁ / |y| + C₂ * Real.exp (-2 * 2) / |y|
          ≤ C₁ / |y| + C₂ * 1 / |y| := by gcongr
        _ = (C₁ + C₂) / |y| := by ring
        _ ≤ max (C₁ + C₂) (20 * C₁ / 3 + 2 * C₂ / Real.pi) / |y| := by
            gcongr; exact le_max_left _ _)
  · have hy_pos : Y₀ ≤ y := by
      rcases abs_cases y with ⟨heq, _⟩ | ⟨heq, _⟩ <;> [exact heq ▸ hy; linarith]
    have hy100 : 100 ≤ y := hY₀.trans hy_pos
    have hy_abs : |y| = y := abs_of_pos (by linarith)
    obtain ⟨hD, hre, him⟩ := harperMap_re_im x y hx.1
    let w := harperMap ((x : ℂ) + (y : ℂ) * Complex.I)
    have him_bounds : (9 / 10 : ℝ) * y ≤ w.im ∧ w.im ≤ y := by
      have h1 : 2 * Real.pi * (x + 2) / ((x + 2) ^ 2 + y ^ 2) ≤ 24 / (y ^ 2) :=
        div_le_div₀ (by positivity) hx2_ub.le (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
      have h2 : 24 / (y ^ 2) ≤ (1 / 10 : ℝ) * y := by rw [div_le_iff₀ (by positivity)]; nlinarith
      have h3 : 0 < 2 * Real.pi * (x + 2) / ((x + 2) ^ 2 + y ^ 2) := div_pos hx2 hD
      dsimp [w]; rw [him]; exact ⟨by linarith, by linarith⟩
    have hw_re_gap : 5 * Real.pi / (3 * y) ≤ |w.re| := by
      by_cases hx12 : x = 1 / 2
      · subst hx12
        have hD_ub : ((1 / 2 + 2 : ℝ) ^ 2 + y ^ 2) ≤ (11 / 10 : ℝ) * y ^ 2 := by nlinarith
        have h1 : w.re = -(2 * Real.pi * y / ((1 / 2 + 2 : ℝ) ^ 2 + y ^ 2)) := by
          dsimp [w]; rw [hre]; ring
        rw [h1, abs_neg, abs_of_nonneg (by positivity)]
        exact (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos] :
          5 * Real.pi / (3 * y) ≤ 2 * Real.pi * y / ((11 / 10 : ℝ) * y ^ 2)).trans
          (div_le_div_of_nonneg_left (by positivity) hD hD_ub)
      · have hδ_pos : 0 < |x - 1 / 2| := abs_pos.2 (sub_ne_zero.2 hx12)
        have hY_sub : 16 * Real.pi / |x - 1 / 2| ≤ y := by
          dsimp [Y₀] at hy_pos; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx12] at hy_pos
          linarith [le_max_right (100 : ℝ) (16 * Real.pi / |x - 1 / 2| + 16)]
        have h2pi : 2 * Real.pi / y ≤ |x - 1 / 2| / 8 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith [(div_le_iff₀ hδ_pos).1 hY_sub]
        have hrem : 2 * Real.pi * y / ((x + 2) ^ 2 + y ^ 2) ≤ |x - 1 / 2| / 8 :=
          ((div_le_div_iff₀ hD (by linarith)).2
            (by nlinarith [Real.pi_pos, sq_nonneg (x + 2)])).trans h2pi
        have hre_lb : (7 / 8 : ℝ) * |x - 1 / 2| ≤ |w.re| := by
          have h1 : |x - 1 / 2| - |2 * Real.pi * y / ((x + 2) ^ 2 + y ^ 2)| ≤ |w.re| := by
            dsimp [w]; rw [hre]; exact abs_sub_abs_le_abs_sub _ _
          rw [abs_of_nonneg (div_nonneg (by positivity) hD.le)] at h1; linarith
        have h53 : 5 * Real.pi / (3 * y) ≤ 2 * Real.pi / y := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
        linarith
    have hw_not : w ∉ closure (ghostRegion 1) := by
      rw [closure_ghostRegion_eq zero_lt_one]; rintro ⟨_, h2⟩
      have hpi_ub : Real.pi / (2 * w.im) ≤ Real.pi / (2 * ((9 / 10 : ℝ) * y)) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [him_bounds.1])
      have hcmp : Real.pi / (2 * ((9 / 10 : ℝ) * y)) < 5 * Real.pi / (3 * y) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
      linarith
    have hw_hi : ∀ τ ∈ Ioi (3 * y / 4),
        Real.pi / y ≤ ‖w - ghostRightCurve τ‖ ∧
          Real.pi / y ≤ ‖w - ghostLeftCurve τ‖ := fun τ hτ ↦ by
      have hτy : 3 * y / 4 < τ := hτ
      have hζ_abs : Real.pi / (2 * τ) ≤ 2 * Real.pi / (3 * y) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [Real.pi_pos]
      have hsum : Real.pi / y + 2 * Real.pi / (3 * y) = 5 * Real.pi / (3 * y) := by ring
      exact norm_sub_ghostCurves_ge_of_abs_re_sub (by linarith)
        ((by linarith : Real.pi / y ≤ |w.re| - Real.pi / (2 * τ)).trans (le_abs_self _))
    have hw_bot : ∀ σ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
        (3 / 20 : ℝ) * y ≤ ‖w - ghostBottomPoint 1 σ‖ := fun σ _ ↦
      (by linarith [him_bounds.1] : (3 / 20 : ℝ) * y ≤ w.im - 1).trans (by
        simpa [Complex.sub_im, abs_of_nonneg (by linarith [him_bounds.1] : 0 ≤ w.im - 1)] using
          Complex.abs_im_le_norm (w - ghostBottomPoint 1 σ))
    have hw_lo : ∀ τ ∈ Ioc 1 (3 * y / 4),
        (3 / 20 : ℝ) * y ≤ ‖w - ghostRightCurve τ‖ ∧
          (3 / 20 : ℝ) * y ≤ ‖w - ghostLeftCurve τ‖ := fun τ hτ ↦
      norm_sub_ghostCurves_ge_of_im_gap (by
        rw [abs_of_nonneg (by linarith [him_bounds.1, hτ.2] : 0 ≤ w.im - τ)]
        linarith [him_bounds.1, hτ.2])
    have hbd := hsplit (w := w) (T := 3 * y / 4) (r₁ := (3 / 20 : ℝ) * y) (r₂ := Real.pi / y)
      (notMem_ghostContourSet_of_notMem_closure zero_lt_one hw_not)
      (by linarith) (by positivity) (div_pos Real.pi_pos (by linarith)) hw_bot hw_lo hw_hi
    rw [harperCounterexample_eq_ghostEntire_harperMap, show harperMap _ = w from rfl,
      ghostEntire_eq_ghostCauchyCCW_of_notMem_closure zero_lt_one hw_not]
    have hexp_tail : y ^ 2 * Real.exp (-2 * (3 * y / 4)) ≤ 2 := by
      have hpow2 : y ^ 2 / 2 ≤ Real.exp y := by
        simpa [Nat.factorial_two, Nat.cast_two] using
          Real.pow_div_factorial_le_exp y (by linarith) 2
      have h2 : y ^ 2 * Real.exp (-y) ≤ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]; linarith
      have h3 : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [show y ^ 2 * Real.exp (-2 * (3 * y / 4)) = (y ^ 2 * Real.exp (-y)) * Real.exp (-y / 2)
        by rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
      exact (mul_le_mul h2 h3 (Real.exp_pos _).le zero_le_two).trans_eq (mul_one _)
    calc ‖ghostCauchyCCW 1 w‖
        ≤ C₁ / ((3 / 20 : ℝ) * y) + C₂ * Real.exp (-2 * (3 * y / 4)) / (Real.pi / y) := hbd
      _ = (20 * C₁ / 3) / y + (C₂ / Real.pi) * (y ^ 2 * Real.exp (-2 * (3 * y / 4))) / y := by
          field_simp [show y ≠ 0 by linarith, Real.pi_ne_zero]
      _ ≤ (20 * C₁ / 3) / y + (C₂ / Real.pi) * 2 / y := by gcongr
      _ = (20 * C₁ / 3 + 2 * C₂ / Real.pi) / |y| := by rw [hy_abs]; ring
      _ ≤ max (C₁ + C₂) (20 * C₁ / 3 + 2 * C₂ / Real.pi) / |y| := by gcongr; exact le_max_right _ _

private lemma norm_ghostExp_ge_of_bounds {w : ℂ} {y : ℝ} (hy : 32 ≤ y) (hre0 : 0 < w.re)
    (hre : w.re ≤ Real.pi / (8 * y)) (him1 : y - 1 ≤ w.im) (him2 : w.im ≤ y) :
    Real.exp (y ^ 2) ≤ ‖ghostExp w‖ := by
  have hre2 : (-w ^ 2).re = w.im ^ 2 - w.re ^ 2 := by rw [Complex.neg_re, sq, Complex.mul_re]; ring
  have him2' : (-w ^ 2).im = -(2 * w.re * w.im) := by rw [Complex.neg_im, sq, Complex.mul_im]; ring
  have hcos_lb : 1 / 2 ≤ Real.cos (-(2 * w.re * w.im)) := by
    rw [Real.cos_neg, ← Real.cos_pi_div_three]
    have hθpi : 2 * w.re * w.im ≤ Real.pi / 3 := by
      calc 2 * w.re * w.im ≤ 2 * (Real.pi / (8 * y)) * y := by nlinarith
        _ = Real.pi / 4 := by field_simp [show y ≠ 0 by linarith]; ring
        _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by nlinarith, hθpi.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθpi
  have hwre_le1 : w.re ≤ 1 :=
    hre.trans (by rw [div_le_one (by positivity)]; linarith [Real.pi_lt_four])
  have hre_w2 : w.re ^ 2 ≤ 1 := by nlinarith
  have hpow_exp : y ^ 2 ≤ (1 / 2 : ℝ) * Real.exp (w.im ^ 2 - w.re ^ 2) := by
    have him_sq : y ^ 2 / 2 ≤ w.im ^ 2 - w.re ^ 2 := by nlinarith
    have h4 := Real.pow_div_factorial_le_exp (y ^ 2 / 2) (by positivity) 2
    have h5 : (y ^ 2 / 2) ^ 2 / ((2 : ℕ).factorial : ℝ) = y ^ 4 / 8 := by
      simp [Nat.factorial_two]; ring
    have h16 : 16 ≤ y ^ 2 := by nlinarith
    have h6 : 2 * y ^ 2 ≤ y ^ 4 / 8 := by nlinarith
    calc y ^ 2 ≤ (1 / 2 : ℝ) * (y ^ 4 / 8) := by linarith
      _ ≤ (1 / 2 : ℝ) * Real.exp (y ^ 2 / 2) := by gcongr; linarith
      _ ≤ (1 / 2 : ℝ) * Real.exp (w.im ^ 2 - w.re ^ 2) := by gcongr
  rw [ghostExp_def, Complex.norm_exp, Complex.exp_re, hre2, him2']
  exact Real.exp_le_exp.2 (hpow_exp.trans (by rw [mul_comm (1 / 2 : ℝ)]; gcongr))

/-- **Erratum 6 (`thm:Harper`, TeX L1118–1122)**: `harperCounterexample` is holomorphic on
`Ω_{-1, 1}` and pointwise vertical `L^2` integrable on every line `Re s = x` (`0 < |x| < 1`),
yet admits NO `IsAbsContLaplacePair` on `(-1, 0, 1)` because its values along
`s_n = (1/2 + 2π/n) + i n` violate Widder's uniform linear growth `o(|y|)` on `[1/2, 3/4]`. -/
theorem erratum6_harper_pointwise_L2_counterexample :
    DifferentiableOn ℂ harperCounterexample (verticalStrip (-1 : EReal) 1) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1,
        Integrable (fun y : ℝ ↦ ‖harperCounterexample ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)
          volume) ∧
      ¬ ∃ f_l f_r : ℝ → ℂ, IsAbsContLaplacePair harperCounterexample f_l f_r (-1 : EReal) 0
        (1 : EReal) := by
  refine ⟨differentiableOn_harperCounterexample, fun _ hx ↦ integrable_sq_harperCounterexample hx,
    ?_⟩
  rintro ⟨f_l, f_r, hAC⟩
  have hLP := hAC.toIsLaplacePair
  obtain ⟨Y, hY, hdecay⟩ := BilateralLaplace.tendsto_div_im_uniform_of_hasBilateralLaplaceOnStrip
    hLP.lbv_right hLP.rep_right (x₁ := 1 / 2) (x₂ := 3 / 4)
    (EReal.coe_lt_coe_iff.2 (by norm_num)) (by norm_num) (EReal.coe_lt_coe_iff.2 (by norm_num))
    zero_lt_one
  obtain ⟨C₁, C₂, hC₁, hC₂, hsplit⟩ := exists_ghostCauchyCCW_one_split_constants
  let C_g : ℝ := (8 / Real.pi) * (C₁ + C₂)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 32 (max Y (C_g + 1)))
  have hN32 : (32 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN_gt.le
  have hNY : Y < (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN_gt
  have hNC : C_g + 1 < (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN_gt
  let y : ℝ := (N : ℝ)
  let x : ℝ := 1 / 2 + 2 * Real.pi / y
  let s : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hx_mem : x ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
    have hpi : 2 * Real.pi / y ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith [Real.pi_lt_four]
    exact ⟨by dsimp [x]; linarith [div_nonneg Real.two_pi_pos.le (by linarith : 0 ≤ y)],
      by dsimp [x]; linarith⟩
  have hF_bd : ‖harperCounterexample s‖ < y := by
    have h1 := hdecay x hx_mem y (by rw [abs_of_pos (by linarith)]; exact hNY)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
    exact (div_lt_one (by linarith)).1 h1
  obtain ⟨hD, hre, him⟩ := harperMap_re_im x y (by linarith [hx_mem.1])
  let w : ℂ := harperMap s
  have hu_bounds : 5 / 2 ≤ x + 2 ∧ x + 2 ≤ 11 / 4 :=
    ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
  have hD_bounds : y ^ 2 < (x + 2) ^ 2 + y ^ 2 :=
    lt_add_of_pos_left _ (sq_pos_of_pos (by linarith [hu_bounds.1]))
  have hw_re : 0 < w.re ∧ w.re ≤ 18 * Real.pi / y ^ 3 := by
    have hx_diff : x - 1 / 2 = 2 * Real.pi / y := by dsimp [x]; ring
    have heq : w.re = 2 * Real.pi * (x + 2) ^ 2 / (y * ((x + 2) ^ 2 + y ^ 2)) := by
      dsimp [w]; rw [hre, hx_diff]; field_simp [show y ≠ 0 by linarith, hD.ne']; ring
    rw [heq]
    have hpos : 0 < 2 * Real.pi * (x + 2) ^ 2 / (y * ((x + 2) ^ 2 + y ^ 2)) :=
      div_pos (mul_pos Real.two_pi_pos (sq_pos_of_pos (by linarith [hu_bounds.1])))
        (mul_pos (by linarith) hD)
    have hu2 : (x + 2) ^ 2 ≤ 9 := by nlinarith [hu_bounds.2]
    have hnum : 2 * Real.pi * (x + 2) ^ 2 ≤ 18 * Real.pi := by nlinarith [Real.pi_pos, hu2]
    have hden' : y ^ 3 ≤ y * ((x + 2) ^ 2 + y ^ 2) := by nlinarith [hD_bounds]
    exact ⟨hpos, div_le_div₀ (by positivity) hnum (by positivity) hden'⟩
  have hw_im : y - 1 ≤ w.im ∧ w.im < y := by
    have h1 : 0 < 2 * Real.pi * (x + 2) / ((x + 2) ^ 2 + y ^ 2) :=
      div_pos (mul_pos Real.two_pi_pos (by linarith [hu_bounds.1])) hD
    have h2 : 2 * Real.pi * (x + 2) / ((x + 2) ^ 2 + y ^ 2) ≤ 1 := by
      rw [div_le_one hD]; nlinarith [Real.pi_lt_four, hu_bounds.2, hD_bounds]
    dsimp [w]; rw [him]; exact ⟨by linarith, by linarith⟩
  have hw_re_small : w.re ≤ Real.pi / (8 * y) := hw_re.2.trans <| by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hy3 : 144 * y ≤ y ^ 3 := by nlinarith
    nlinarith [Real.pi_pos]
  have hw_mem : w ∈ ghostRegion 1 := by
    rw [mem_ghostRegion_iff, abs_of_pos hw_re.1]
    exact ⟨by linarith [hw_im.1], hw_re_small.trans_lt
      (div_lt_div_of_pos_left Real.pi_pos (by linarith [hw_im.1]) (by linarith [hw_im.2]))⟩
  have hCauchy_bd : ‖ghostCauchyCCW 1 w‖ ≤ C_g * y := by
    have hpi8 : Real.pi / (8 * y) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.pi_lt_four, hN32]
    have hbot : ∀ σ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
        Real.pi / (8 * y) ≤ ‖w - ghostBottomPoint 1 σ‖ := fun σ _ ↦
      (by linarith [hw_im.1, hpi8, hN32] : Real.pi / (8 * y) ≤ w.im - 1).trans (by
        simpa [Complex.sub_im, abs_of_nonneg (by linarith [hw_im.1, hN32] : 0 ≤ w.im - 1)] using
          Complex.abs_im_le_norm (w - ghostBottomPoint 1 σ))
    have hcurve {τ : ℝ} (hτ : 1 < τ) :
        Real.pi / (8 * y) ≤ ‖w - ghostRightCurve τ‖ ∧
          Real.pi / (8 * y) ≤ ‖w - ghostLeftCurve τ‖ := by
      rcases le_or_gt τ (2 * y) with hle | hgt
      · have h1 : Real.pi / (4 * y) ≤ Real.pi / (2 * τ) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by linarith)
        have h84 : Real.pi / (4 * y) = 2 * (Real.pi / (8 * y)) := by ring
        exact norm_sub_ghostCurves_ge_of_abs_re_sub (by linarith) (by
          rw [abs_of_pos hw_re.1, abs_sub_comm]
          exact (by linarith [hw_re_small, h1, h84] :
            Real.pi / (8 * y) ≤ Real.pi / (2 * τ) - w.re).trans (le_abs_self _))
      · exact norm_sub_ghostCurves_ge_of_im_gap (by
          rw [abs_of_neg (by linarith [hw_im.2] : w.im - τ < 0)]
          linarith [hw_im.2, hgt, hN32, hpi8])
    have hbd := hsplit (w := w) (T := 2) (r₁ := Real.pi / (8 * y)) (r₂ := Real.pi / (8 * y))
      (Set.disjoint_left.1 (disjoint_ghostRegion_ghostContourSet 1) hw_mem)
      le_rfl (div_pos Real.pi_pos (by positivity)) (div_pos Real.pi_pos (by positivity))
      hbot (fun τ hτ ↦ hcurve hτ.1) (fun τ hτ ↦ hcurve (by linarith [mem_Ioi.1 hτ]))
    have hexp1 : Real.exp (-2 * (2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    exact hbd.trans (by
      calc C₁ / (Real.pi / (8 * y)) + C₂ * Real.exp (-2 * 2) / (Real.pi / (8 * y))
          ≤ C₁ / (Real.pi / (8 * y)) + C₂ * 1 / (Real.pi / (8 * y)) := by gcongr
        _ = C_g * y := by dsimp [C_g]; field_simp [Real.pi_ne_zero])
  have hexp_lb : Real.exp (y ^ 2) ≤ ‖ghostExp w‖ :=
    norm_ghostExp_ge_of_bounds hN32 hw_re.1 hw_re_small hw_im.1 hw_im.2.le
  have hlow_norm : Real.exp (y ^ 2) - C_g * y ≤ ‖harperCounterexample s‖ := by
    rw [harperCounterexample_eq_ghostEntire_harperMap, show harperMap s = w from rfl,
      ghostEntire_eq_add_ghostCauchyCCW_of_mem zero_lt_one hw_mem]
    have htri := norm_sub_norm_le (ghostExp w) (-ghostCauchyCCW 1 w)
    rw [sub_neg_eq_add, norm_neg] at htri; linarith
  have hup_exp : (C_g + 1) * y < Real.exp (y ^ 2) := by
    have h1 : 1 + y ^ 2 ≤ Real.exp (y ^ 2) := by linarith [Real.add_one_le_exp (y ^ 2)]
    nlinarith [hNC]
  linarith

end Papers.arxiv_2604_04162

end
