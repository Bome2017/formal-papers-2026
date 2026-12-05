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

public import PaperLib.Analysis.ODE.JostBasis
public import Papers.arxiv_2609_27178.HeunSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall

/-!
# Large-Deformation Pöschl–Teller Limit and Shallow Even Bound State

Rigorous asymptotic spectral analysis of the Christ–Lee kink fluctuation operator `𝓚̂_ε` in the
large-deformation limit `ε → ∞`: exact `φ⁴` Pöschl–Teller limit operator `ptOp`, its discrete
eigenmodes and threshold resonance `ptThresholdRes`, closed-form Jost solution `jostDecay_ptWell`,
uniform `O(ε⁻⁴ sech⁴(X/2))` potential expansion `abs_localizedWell_sub_ptWell_add_le`, exact
perturbation integral `integral_largeEpsW1_mul_ptThresholdRes_sq = -8 / 5`, uniform small-`σ`
Volterra/Gronwall comparison, integrated Wronskian identity, and existence with asymptotic rates
`σ₂ = 4 / (5 ε²) + O(ε⁻⁴)` and `1 - ω₂ / m = 8 / (25 ε⁴) + O(ε⁻⁶)` under standard Lean axioms.

## Main declarations

* Pöschl–Teller limit and exact modes: `ptWell`, `ptPotential`, `ptOp`, `ptZeroMode`, `ptOddMode`,
  `ptThresholdRes`, `ptJostDecayExpr`, `jostDecay_ptWell`, `ptJostDecay_zero`,
  `deriv_ptJostDecay_zero`, `tendsto_ptJostDecayExpr_nhdsGT_zero`.
* Potential expansion and perturbation integral: `largeEpsW1`,
  `abs_localizedWell_sub_ptWell_add_le`, `abs_hessianPotential_sub_ptPotential_add_le`,
  `abs_localizedWell_sub_ptWell_le`, `integrable_largeEpsW1_mul_ptThresholdRes_sq`,
  `integral_Ici_largeEpsW1_mul_ptThresholdRes_sq`, `integral_largeEpsW1_mul_ptThresholdRes_sq`.
* Shallow even bound state: `abs_jostDecay_localizedWell_sub_ptJostDecayExpr_le`,
  `deriv_jostDecay_localizedWell_zero_mul`, `abs_deriv_jostDecay_localizedWell_zero_sub_le`,
  `exists_shallow_even_bound_state_asymptotics`.

## Source correspondence

- `main.tex` (`arXiv:2609.27178v1`): Section 4.5
  (`\label{sec:shallow}`–`\label{eq:shallow}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter MeasureTheory Set
open Real (exp)
open scoped ContDiff Topology

/-! ### 0. Hyperbolic, Exponential Tail, and Integrability Helpers -/

private lemma tendsto_exp_neg_mul {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : ℝ ↦ exp (-σ * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop hσ)).congr fun _ ↦ by dsimp; ring)

private lemma integrableOn_exp_neg_Ici (X : ℝ) :
    IntegrableOn (fun t : ℝ ↦ exp (-t)) (Ici X) ∧ ∫ t in Ici X, exp (-t) = exp (-X) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -exp (-s)) (exp (-t)) t := fun t ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-t)) t := by
      simpa [neg_one_mul] using ((hasDerivAt_id' t).const_mul (-1 : ℝ)).exp
    convert h.neg using 1; ring
  have hi : IntegrableOn (fun t : ℝ ↦ exp (-t)) (Ioi X) := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) X
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) hi
    (by simpa using (tendsto_exp_neg_mul one_pos).neg)]
  exact ⟨hi.congr_set_ae Ioi_ae_eq_Ici.symm, by ring⟩

private lemma one_sub_tanh_sq (u : ℝ) : 1 - Real.tanh u ^ 2 = 1 / Real.cosh u ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos u).ne']
  linear_combination Real.cosh_sq_sub_sinh_sq u

private lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u),
    div_le_one (Real.cosh_pos u), Real.abs_sinh]
  refine (sq_le_sq₀ (Real.sinh_nonneg_iff.mpr (abs_nonneg u)) (Real.cosh_pos u).le).mp ?_
  rw [← Real.abs_sinh, sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq u]

private lemma tanh_sq_le_one (u : ℝ) : Real.tanh u ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_one u) 2).trans_eq (one_pow 2)

private lemma one_sub_tanh_sq_pos (u : ℝ) : 0 < 1 - Real.tanh u ^ 2 := by
  rw [one_sub_tanh_sq]; positivity

private lemma hasDerivAt_tanh (u : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
  have hd := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  rw [show Real.sinh / Real.cosh = Real.tanh from
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm] at hd
  refine hd.congr_deriv ?_; rw [one_sub_tanh_sq]; congr 1
  linear_combination Real.cosh_sq_sub_sinh_sq u

private lemma hasDerivAt_comp_div_two {f : ℝ → ℝ} {f' X : ℝ} (hf : HasDerivAt f f' (X / 2)) :
    HasDerivAt (fun y : ℝ ↦ f (y / 2)) (f' / 2) X := by
  have h := hf.comp X ((hasDerivAt_id' X).div_const 2); exact h.congr_deriv (by ring)

private lemma hasDerivAt_tanh_half (X : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.tanh (y / 2)) ((1 - Real.tanh (X / 2) ^ 2) / 2) X :=
  hasDerivAt_comp_div_two (hasDerivAt_tanh (X / 2))

private lemma contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hfn : Real.tanh =ᶠ[atTop] fun x ↦ (1 - exp (-2 * x)) / (1 + exp (-2 * x)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    have h2x : exp (-2 * x) = (exp x ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.exp_neg,
        show (2 : ℝ) * x = ((2 : ℕ) : ℝ) * x by norm_num, Real.exp_nat_mul]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h2x, Real.exp_neg]
    field_simp [Real.exp_ne_zero x, (by positivity : (exp x + (exp x)⁻¹) / 2 ≠ 0),
      (by positivity : 1 + (exp x ^ 2)⁻¹ ≠ 0)]
  have hex : Tendsto (fun x : ℝ ↦ exp (-2 * x)) atTop (𝓝 0) :=
    (tendsto_exp_neg_mul zero_lt_two).congr fun x ↦ by simp only [neg_mul]
  have hlim0 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hex).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hex) (by norm_num)
  norm_num at hlim0
  exact (hlim0.congr fun x ↦ by simp only [Pi.div_apply, neg_mul]).congr' hfn.symm

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  rw [show Real.tanh = fun x ↦ -Real.tanh (-x) from funext fun x ↦ by simp [Real.tanh_neg]]
  exact tendsto_tanh_atTop.neg.comp tendsto_neg_atBot_atTop

private lemma one_div_cosh_half_sq_le_exp (X : ℝ) :
    1 / Real.cosh (X / 2) ^ 2 ≤ 4 * exp (-|X|) := by
  have hcosh : exp (|X| / 2) / 2 ≤ Real.cosh (X / 2) := by
    rw [← Real.cosh_abs, abs_div, Nat.abs_ofNat, Real.cosh_eq]
    linarith [Real.exp_pos (-(|X| / 2))]
  have hsq : exp |X| / 4 ≤ Real.cosh (X / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hcosh 2
    rw [div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (|X| / 2) = |X| by ring] at h1; linarith
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (one_div_le_one_div_of_le (by positivity) hsq).trans_eq
    (by field_simp [Real.exp_ne_zero _])

private lemma integrable_of_even_Ioi {h : ℝ → ℝ} (heven : ∀ x, h (-x) = h x)
    (hIoi : IntegrableOn h (Ioi 0)) : Integrable h := by
  have hneg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi
  simp only [neg_preimage, neg_Ioi, neg_zero, Function.comp_def] at hneg
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((hneg.congr_fun (fun x _ ↦ heven x) measurableSet_Iio).congr_set_ae
    Iio_ae_eq_Iic.symm).union hIoi

private lemma memLp_two_of_even_le_exp {f : ℝ → ℝ} {C : ℝ} (hf : Continuous f)
    (hev : ∀ x, f (-x) ^ 2 = f x ^ 2) (hle : ∀ t ≥ 0, f t ^ 2 ≤ C * exp (-t)) :
    MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine integrable_of_even_Ioi hev (((integrableOn_exp_neg_Ioi 0).const_mul C).mono'
    ((hf.pow 2).aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle t ht.le

private lemma intOn_Ici_of_le {f g : ℝ → ℝ} {X : ℝ} (hf : Continuous f)
    (hg : IntegrableOn g (Ici X)) (hle : ∀ t ≥ X, |f t| ≤ g t) : IntegrableOn f (Ici X) :=
  hg.mono' (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    simpa only [Real.norm_eq_abs] using hle t ht

private lemma tendsto_add_mul_exp_neg (c : ℝ) :
    Tendsto (fun t : ℝ ↦ (c + t) * exp (-t)) atTop (𝓝 0) := by
  have hbd : ∀ᶠ t : ℝ in atTop, ‖(c + t) * exp (-t)‖ ≤ (|c| + 2) * exp (-t / 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hle : t ≤ 2 * exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have hexp1 : exp (-t) ≤ exp (-t / 2) := Real.exp_le_exp.mpr (by linarith)
    have hexp2 : exp (t / 2) * exp (-t) = exp (-t / 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hct : |c + t| ≤ |c| + t := (abs_add_le c t).trans (by rw [abs_of_nonneg ht])
    nlinarith [Real.exp_pos (-t), Real.exp_pos (-t / 2), abs_nonneg c]
  refine squeeze_zero_norm' hbd ?_
  simpa [neg_div, mul_comm, div_eq_mul_inv] using
    (tendsto_exp_neg_mul (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (|c| + 2)

private lemma integrableOn_add_mul_exp_neg_Ici (c X : ℝ) (hX : 0 ≤ X) (hc : 0 ≤ c) :
    IntegrableOn (fun t : ℝ ↦ (c + t) * exp (-t)) (Ici X) ∧
      ∫ t in Ici X, (c + t) * exp (-t) = (c + 1 + X) * exp (-X) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(c + 1 + s) * exp (-s)) ((c + t) * exp (-t)) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(c + 1 + s)) (-1) t := by
        simpa [neg_one_mul] using ((hasDerivAt_id' t).const_add (c + 1)).const_mul (-1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-t)) t := by
        simpa [neg_one_mul] using ((hasDerivAt_id' t).const_mul (-1 : ℝ)).exp
      convert h1.mul h2 using 1; ring
  have hlim : Tendsto (fun t : ℝ ↦ -(c + 1 + t) * exp (-t)) atTop (𝓝 0) := by
    simpa [neg_mul] using ((tendsto_add_mul_exp_neg (c + 1)).neg).congr fun t ↦ by ring
  have hi_oi : IntegrableOn (fun t : ℝ ↦ (c + t) * exp (-t)) (Ioi X) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hd t)
      (fun t ht ↦ mul_nonneg (by linarith [hX.trans ht.le]) (Real.exp_pos _).le) hlim
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (_ : t ∈ Ici X) ↦ hd t) hi_oi hlim]
  exact ⟨hi_oi.congr_set_ae Ioi_ae_eq_Ici.symm, by ring⟩

private lemma one_sub_exp_neg_div_le {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) :
    0 ≤ (1 - exp (-2 * σ * u)) / (2 * σ) ∧ (1 - exp (-2 * σ * u)) / (2 * σ) ≤ u :=
  ⟨div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -2 * σ * u ≤ 0)])
    (by positivity), (div_le_iff₀ (by positivity)).mpr
      (by linarith [Real.add_one_le_exp (-2 * σ * u)])⟩

private lemma exp_neg_ten_le : exp (-10 : ℝ) ≤ 1 / 1024 := by
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1) 10
  rw [← Real.exp_nat_mul] at hpow; rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by norm_num at hpow ⊢; simpa using hpow)

private lemma one_sub_tanh_half_sq_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.tanh (t / 2) ^ 2 ≤ 4 * exp (-t) := by
  rw [one_sub_tanh_sq]; simpa [abs_of_nonneg ht] using one_div_cosh_half_sq_le_exp t

private lemma inv_sq_le_one {eps : ℝ} (heps : 1 ≤ eps) : eps⁻¹ ^ 2 ≤ 1 := by
  have := inv_le_one_of_one_le₀ heps; nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ eps)]

private lemma inv_sq_le_one_ninth {eps : ℝ} (heps : 3 ≤ eps) : eps⁻¹ ^ 2 ≤ 1 / 9 := by
  rw [inv_pow, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)

/-! ### 1. Large-`ε` Pöschl–Teller Limit `𝓚_∞` and Exact Eigenmodes -/

/-- Large-`ε` Pöschl–Teller potential well `u_∞(X) = (3/2) sech²(X/2)`. -/
noncomputable def ptWell (X : ℝ) : ℝ := 3 / 2 * (1 - Real.tanh (X / 2) ^ 2)

theorem ptWell_def : ptWell = fun X ↦ 3 / 2 * (1 - Real.tanh (X / 2) ^ 2) := by rfl
@[simp] theorem ptWell_apply (X : ℝ) : ptWell X = 3 / 2 * (1 - Real.tanh (X / 2) ^ 2) := by rfl

theorem ptWell_eq_div_cosh (X : ℝ) : ptWell X = 3 / (2 * Real.cosh (X / 2) ^ 2) := by
  rw [ptWell_apply, one_sub_tanh_sq]; ring

theorem ptWell_neg (X : ℝ) : ptWell (-X) = ptWell X := by
  simp [ptWell_apply, neg_div, Real.tanh_neg]

theorem ptWell_pos (X : ℝ) : 0 < ptWell X := by rw [ptWell_eq_div_cosh]; positivity
theorem ptWell_nonneg (X : ℝ) : 0 ≤ ptWell X := (ptWell_pos X).le

theorem contDiff_ptWell : ContDiff ℝ ∞ ptWell := by
  rw [ptWell_def]; exact contDiff_const.mul
    (contDiff_const.sub ((contDiff_tanh.comp (contDiff_id.div_const 2)).pow 2))

theorem ptWell_le_exp (X : ℝ) : ptWell X ≤ 6 * exp (-|X|) := by
  rw [ptWell_eq_div_cosh]
  linarith [one_div_cosh_half_sq_le_exp X,
    show 3 / (2 * Real.cosh (X / 2) ^ 2) = 3 / 2 * (1 / Real.cosh (X / 2) ^ 2) by ring]

theorem integrableOn_ptWell_Ici : IntegrableOn ptWell (Ici 0) :=
  intOn_Ici_of_le contDiff_ptWell.continuous ((integrableOn_exp_neg_Ici 0).1.const_mul 6)
    fun t ht ↦ by
      rw [abs_of_pos (ptWell_pos t)]; simpa [abs_of_nonneg ht] using ptWell_le_exp t

/-- Large-`ε` Pöschl–Teller Hessian potential `W_∞(X) = 1 - (3/2) sech²(X/2)`. -/
noncomputable def ptPotential (X : ℝ) : ℝ := 1 - ptWell X

theorem ptPotential_def : ptPotential = fun X ↦ 1 - ptWell X := by rfl
theorem ptPotential_apply (X : ℝ) : ptPotential X = 1 - ptWell X := by rfl
theorem ptPotential_neg (X : ℝ) : ptPotential (-X) = ptPotential X := by
  simp [ptPotential_apply, neg_div, Real.tanh_neg]
theorem contDiff_ptPotential : ContDiff ℝ ∞ ptPotential := by
  rw [ptPotential_def]; exact contDiff_const.sub contDiff_ptWell

/-- Large-`ε` Pöschl–Teller Schrödinger operator `𝓚_∞ ψ(X) = -ψ''(X) + (1 - u_∞(X)) ψ(X)`. -/
noncomputable def ptOp (ψ : ℝ → ℝ) (X : ℝ) : ℝ := ODE.schrodingerOp ptPotential ψ X

theorem ptOp_def (ψ : ℝ → ℝ) : ptOp ψ = ODE.schrodingerOp ptPotential ψ := by rfl
@[simp] theorem ptOp_apply (ψ : ℝ → ℝ) (X : ℝ) :
    ptOp ψ X = -deriv (deriv ψ) X + ptPotential X * ψ X := by rfl

/-- Exact zero mode `ψ₀(X) = sech²(X/2)` of `ptOp` (`ω / m = 0`). -/
noncomputable def ptZeroMode (X : ℝ) : ℝ := 1 / Real.cosh (X / 2) ^ 2

theorem ptZeroMode_def : ptZeroMode = fun X ↦ 1 / Real.cosh (X / 2) ^ 2 := by rfl
theorem ptZeroMode_apply (X : ℝ) : ptZeroMode X = 1 / Real.cosh (X / 2) ^ 2 := by rfl
theorem ptZeroMode_neg (X : ℝ) : ptZeroMode (-X) = ptZeroMode X := by
  simp [ptZeroMode_apply, neg_div, Real.cosh_neg]
theorem ptZeroMode_zero : ptZeroMode 0 = 1 := by simp [ptZeroMode_apply]

theorem contDiff_ptZeroMode : ContDiff ℝ ∞ ptZeroMode := by
  rw [ptZeroMode_def]
  exact contDiff_const.div ((Real.contDiff_cosh.comp (contDiff_id.div_const 2)).pow 2)
    fun _ ↦ by positivity

private lemma hasDerivAt_cosh_half (X : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cosh (y / 2)) (Real.sinh (X / 2) / 2) X :=
  hasDerivAt_comp_div_two (Real.hasDerivAt_cosh (X / 2))

private lemma hasDerivAt_sinh_half (X : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sinh (y / 2)) (Real.cosh (X / 2) / 2) X :=
  hasDerivAt_comp_div_two (Real.hasDerivAt_sinh (X / 2))

theorem ptOp_ptZeroMode (X : ℝ) : ptOp ptZeroMode X = 0 := by
  have hd1 : ∀ y : ℝ, HasDerivAt ptZeroMode (-Real.sinh (y / 2) / Real.cosh (y / 2) ^ 3) y :=
    fun y ↦ by
      rw [ptZeroMode_def]; have hc : Real.cosh (y / 2) ≠ 0 := (Real.cosh_pos _).ne'
      have hpow : HasDerivAt (fun z : ℝ ↦ Real.cosh (z / 2) ^ 2)
          (Real.cosh (y / 2) * Real.sinh (y / 2)) y := by
        convert (hasDerivAt_cosh_half y).pow 2 using 1; ring
      convert (hasDerivAt_const y (1 : ℝ)).div hpow (pow_ne_zero 2 hc) using 1
      field_simp [hc]; ring
  have hc : Real.cosh (X / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hden : HasDerivAt (fun y : ℝ ↦ Real.cosh (y / 2) ^ 3)
      (3 / 2 * Real.cosh (X / 2) ^ 2 * Real.sinh (X / 2)) X := by
    convert (hasDerivAt_cosh_half X).pow 3 using 1; ring
  have hd2 := (show HasDerivAt (fun y : ℝ ↦ -Real.sinh (y / 2) / Real.cosh (y / 2) ^ 3) _ X from
    (hasDerivAt_sinh_half X).neg.div hden (pow_ne_zero 3 hc)).deriv
  rw [ptOp_apply, show deriv ptZeroMode = _ from funext fun y ↦ (hd1 y).deriv, hd2,
    ptPotential_apply, ptWell_eq_div_cosh, ptZeroMode_apply]
  dsimp only [Pi.neg_apply]
  have hcs : Real.sinh (X / 2) ^ 2 = Real.cosh (X / 2) ^ 2 - 1 := by
    linear_combination -Real.cosh_sq_sub_sinh_sq (X / 2)
  field_simp [hc]; rw [hcs]; ring

theorem memLp_ptZeroMode : MemLp ptZeroMode 2 volume := by
  refine memLp_two_of_even_le_exp (C := 16) contDiff_ptZeroMode.continuous
    (fun x ↦ by rw [ptZeroMode_neg]) fun t ht ↦ ?_
  have h1 : ptZeroMode t ≤ 4 * exp (-t) := by
    simpa [ptZeroMode_apply, abs_of_nonneg ht] using one_div_cosh_half_sq_le_exp t
  have hsq := pow_le_pow_left₀ (by rw [ptZeroMode_apply]; positivity) h1 2
  nlinarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0), Real.exp_pos (-t)]

/-- Exact odd bound mode `ψ₁(X) = sinh(X/2) sech²(X/2)` of `ptOp` (`ω / m = √3 / 2`). -/
noncomputable def ptOddMode (X : ℝ) : ℝ := Real.sinh (X / 2) / Real.cosh (X / 2) ^ 2

theorem ptOddMode_def : ptOddMode = fun X ↦ Real.sinh (X / 2) / Real.cosh (X / 2) ^ 2 := by rfl
@[simp] theorem ptOddMode_apply (X : ℝ) :
    ptOddMode X = Real.sinh (X / 2) / Real.cosh (X / 2) ^ 2 := by rfl
theorem ptOddMode_neg (X : ℝ) : ptOddMode (-X) = -ptOddMode X := by
  simp [ptOddMode_apply, neg_div, Real.sinh_neg, Real.cosh_neg]
theorem ptOddMode_zero : ptOddMode 0 = 0 := by simp [ptOddMode_apply]

theorem contDiff_ptOddMode : ContDiff ℝ ∞ ptOddMode := by
  rw [ptOddMode_def]
  exact (Real.contDiff_sinh.comp (contDiff_id.div_const 2)).div
    ((Real.contDiff_cosh.comp (contDiff_id.div_const 2)).pow 2) fun _ ↦ by positivity

theorem ptOp_ptOddMode (X : ℝ) : ptOp ptOddMode X = (3 / 4) * ptOddMode X := by
  have hd1 : ∀ y : ℝ, HasDerivAt ptOddMode
      ((2 - Real.cosh (y / 2) ^ 2) / (2 * Real.cosh (y / 2) ^ 3)) y := fun y ↦ by
    rw [ptOddMode_def]; have hc : Real.cosh (y / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.cosh (z / 2) ^ 2)
        (Real.cosh (y / 2) * Real.sinh (y / 2)) y := by
      convert (hasDerivAt_cosh_half y).pow 2 using 1; ring
    convert (hasDerivAt_sinh_half y).div h2 (pow_ne_zero 2 hc) using 1
    have hcs : Real.sinh (y / 2) ^ 2 = Real.cosh (y / 2) ^ 2 - 1 := by
      linear_combination -Real.cosh_sq_sub_sinh_sq (y / 2)
    field_simp [hc]; rw [hcs]; ring
  have hc : Real.cosh (X / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 - Real.cosh (y / 2) ^ 2)
      (-(Real.cosh (X / 2) * Real.sinh (X / 2))) X := by
    convert ((hasDerivAt_cosh_half X).pow 2).const_sub 2 using 1; ring
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * Real.cosh (y / 2) ^ 3)
      (3 * Real.cosh (X / 2) ^ 2 * Real.sinh (X / 2)) X := by
    convert ((hasDerivAt_cosh_half X).pow 3).const_mul 2 using 1; ring
  have hd2 := (show HasDerivAt (fun y : ℝ ↦ (2 - Real.cosh (y / 2) ^ 2) /
      (2 * Real.cosh (y / 2) ^ 3)) _ X from
    h1.div h2 (mul_ne_zero two_ne_zero (pow_ne_zero 3 hc))).deriv
  rw [ptOp_apply, show deriv ptOddMode = _ from funext fun y ↦ (hd1 y).deriv, hd2,
    ptPotential_apply, ptWell_eq_div_cosh, ptOddMode_apply]
  field_simp [hc]; ring

theorem memLp_ptOddMode : MemLp ptOddMode 2 volume := by
  refine memLp_two_of_even_le_exp (C := 4) contDiff_ptOddMode.continuous
    (fun x ↦ by rw [ptOddMode_neg, neg_sq]) fun t ht ↦ ?_
  rw [ptOddMode_apply, div_pow]
  have hdiv : Real.sinh (t / 2) ^ 2 / (Real.cosh (t / 2) ^ 2) ^ 2 ≤
      1 / Real.cosh (t / 2) ^ 2 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith [Real.cosh_sq_sub_sinh_sq (t / 2), Real.cosh_pos (t / 2)])
  have h1 := one_div_cosh_half_sq_le_exp t; rw [abs_of_nonneg ht] at h1; linarith

/-- Even threshold resonance `h_*(X) = (3 tanh²(X/2) - 1) / 2` of `ptOp` at `ω = m`. -/
noncomputable def ptThresholdRes (X : ℝ) : ℝ := (3 * Real.tanh (X / 2) ^ 2 - 1) / 2

theorem ptThresholdRes_def :
    ptThresholdRes = fun X ↦ (3 * Real.tanh (X / 2) ^ 2 - 1) / 2 := by rfl
@[simp] theorem ptThresholdRes_apply (X : ℝ) :
    ptThresholdRes X = (3 * Real.tanh (X / 2) ^ 2 - 1) / 2 := by rfl
theorem ptThresholdRes_neg (X : ℝ) : ptThresholdRes (-X) = ptThresholdRes X := by
  simp [ptThresholdRes_apply, neg_div, Real.tanh_neg]
theorem ptThresholdRes_zero : ptThresholdRes 0 = -1 / 2 := by norm_num [ptThresholdRes_apply]

theorem abs_ptThresholdRes_le_one (X : ℝ) : |ptThresholdRes X| ≤ 1 := by
  rw [ptThresholdRes_apply, abs_div, abs_two, div_le_one two_pos, abs_le]
  exact ⟨by linarith [sq_nonneg (Real.tanh (X / 2))], by linarith [tanh_sq_le_one (X / 2)]⟩

theorem contDiff_ptThresholdRes : ContDiff ℝ ∞ ptThresholdRes := by
  rw [ptThresholdRes_def]; exact ((contDiff_const.mul
    ((contDiff_tanh.comp (contDiff_id.div_const 2)).pow 2)).sub contDiff_const).div_const 2

theorem ptOp_ptThresholdRes (X : ℝ) : ptOp ptThresholdRes X = ptThresholdRes X := by
  have hd1 : ∀ y : ℝ, HasDerivAt ptThresholdRes
      (3 / 2 * Real.tanh (y / 2) * (1 - Real.tanh (y / 2) ^ 2)) y := fun y ↦ by
    rw [ptThresholdRes_def]
    convert ((((hasDerivAt_tanh_half y).pow 2).const_mul 3).sub_const 1).div_const 2
      using 1; ring
  have ht := hasDerivAt_tanh_half X
  have hs : HasDerivAt (fun y : ℝ ↦ 1 - Real.tanh (y / 2) ^ 2)
      (-Real.tanh (X / 2) * (1 - Real.tanh (X / 2) ^ 2)) X := by
    convert (ht.pow 2).const_sub 1 using 1; ring
  have hd2 := (show HasDerivAt (fun y : ℝ ↦ 3 / 2 * Real.tanh (y / 2) *
      (1 - Real.tanh (y / 2) ^ 2)) _ X from (ht.const_mul (3 / 2)).mul hs).deriv
  rw [ptOp_apply, show deriv ptThresholdRes = _ from funext fun y ↦ (hd1 y).deriv, hd2,
    ptPotential_apply, ptWell_apply, ptThresholdRes_apply]; ring

theorem tendsto_ptThresholdRes_atTop : Tendsto ptThresholdRes atTop (𝓝 1) := by
  rw [ptThresholdRes_def]; have hlim := ((((tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const
    two_pos)).pow 2).const_mul 3).sub_const 1).div_const 2; norm_num at hlim; exact hlim

theorem tendsto_ptThresholdRes_atBot : Tendsto ptThresholdRes atBot (𝓝 1) := by
  rw [ptThresholdRes_def]; have hlim := ((((tendsto_tanh_atBot.comp (tendsto_id.atBot_div_const
    two_pos)).pow 2).const_mul 3).sub_const 1).div_const 2; norm_num at hlim; exact hlim

/-- Closed-form decaying Jost solution `g_∞(σ, X)` of `ptWell` for `σ > 0`. -/
noncomputable def ptJostDecayExpr (σ X : ℝ) : ℝ :=
  exp (-σ * X) * (3 * Real.tanh (X / 2) ^ 2 + 6 * σ * Real.tanh (X / 2) + 4 * σ ^ 2 - 1) /
    ((2 * σ + 1) * (2 * σ + 2))

theorem ptJostDecayExpr_def (σ : ℝ) : ptJostDecayExpr σ = fun X ↦
    exp (-σ * X) * (3 * Real.tanh (X / 2) ^ 2 + 6 * σ * Real.tanh (X / 2) + 4 * σ ^ 2 - 1) /
      ((2 * σ + 1) * (2 * σ + 2)) := by rfl

theorem ptJostDecayExpr_apply (σ X : ℝ) : ptJostDecayExpr σ X =
    exp (-σ * X) * (3 * Real.tanh (X / 2) ^ 2 + 6 * σ * Real.tanh (X / 2) + 4 * σ ^ 2 - 1) /
      ((2 * σ + 1) * (2 * σ + 2)) := by rfl

theorem contDiff_ptJostDecayExpr (σ : ℝ) : ContDiff ℝ ∞ (ptJostDecayExpr σ) := by
  rw [ptJostDecayExpr_def]
  have ht : ContDiff ℝ ∞ (fun X : ℝ ↦ Real.tanh (X / 2)) :=
    contDiff_tanh.comp (contDiff_id.div_const 2)
  exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
    ((((contDiff_const.mul (ht.pow 2)).add (contDiff_const.mul ht)).add
      contDiff_const).sub contDiff_const)).div_const _

private lemma hasDerivAt_ptJostPoly (σ X : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 3 * Real.tanh (y / 2) ^ 2 + 6 * σ * Real.tanh (y / 2) + 4 * σ ^ 2 - 1)
      (3 * (Real.tanh (X / 2) + σ) * (1 - Real.tanh (X / 2) ^ 2)) X := by
  have ht := hasDerivAt_tanh_half X
  convert ((((ht.pow 2).const_mul 3).add (ht.const_mul (6 * σ))).add_const
    (4 * σ ^ 2)).sub_const 1 using 1; ring

private lemma hasDerivAt_ptJostDecayExpr (σ X : ℝ) :
    HasDerivAt (ptJostDecayExpr σ) (exp (-σ * X) *
      (-σ * (3 * Real.tanh (X / 2) ^ 2 + 6 * σ * Real.tanh (X / 2) + 4 * σ ^ 2 - 1) +
        3 * (Real.tanh (X / 2) + σ) * (1 - Real.tanh (X / 2) ^ 2)) /
      ((2 * σ + 1) * (2 * σ + 2))) X := by
  rw [ptJostDecayExpr_def]
  have he : HasDerivAt (fun y : ℝ ↦ exp (-σ * y)) (-σ * exp (-σ * X)) X := by
    simpa [mul_comm] using ((hasDerivAt_id' X).const_mul (-σ)).exp
  convert (he.mul (hasDerivAt_ptJostPoly σ X)).div_const ((2 * σ + 1) * (2 * σ + 2)) using 1; ring

theorem deriv_deriv_ptJostDecayExpr (σ X : ℝ) :
    deriv (deriv (ptJostDecayExpr σ)) X = (σ ^ 2 - ptWell X) * ptJostDecayExpr σ X := by
  have he : HasDerivAt (fun y : ℝ ↦ exp (-σ * y)) (-σ * exp (-σ * X)) X := by
    simpa [mul_comm] using ((hasDerivAt_id' X).const_mul (-σ)).exp
  have ht := hasDerivAt_tanh_half X
  have hs : HasDerivAt (fun y : ℝ ↦ 1 - Real.tanh (y / 2) ^ 2)
      (-Real.tanh (X / 2) * (1 - Real.tanh (X / 2) ^ 2)) X := by
    convert (ht.pow 2).const_sub 1 using 1; ring
  have hd2 := ((he.mul (((hasDerivAt_ptJostPoly σ X).const_mul (-σ)).add
    (((ht.add_const σ).const_mul 3).mul hs))).div_const ((2 * σ + 1) * (2 * σ + 2))).deriv
  simp only [Pi.add_apply, Pi.mul_apply] at hd2
  rw [show deriv (ptJostDecayExpr σ) = _ from
    funext fun y ↦ (hasDerivAt_ptJostDecayExpr σ y).deriv]
  refine Eq.trans (by rfl) (hd2.trans ?_); rw [ptWell_apply, ptJostDecayExpr_apply]; ring

theorem tendsto_exp_mul_ptJostDecayExpr {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun X ↦ exp (σ * X) * ptJostDecayExpr σ X) atTop (𝓝 1) := by
  have hden : (2 * σ + 1) * (2 * σ + 2) ≠ 0 := by positivity
  have ht : Tendsto (fun X : ℝ ↦ Real.tanh (X / 2)) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const two_pos)
  have hlim := ((((ht.pow 2).const_mul 3).add (ht.const_mul (6 * σ))).add_const
    (4 * σ ^ 2)).sub_const 1 |>.div_const ((2 * σ + 1) * (2 * σ + 2))
  rw [show (3 * (1 : ℝ) ^ 2 + 6 * σ * 1 + 4 * σ ^ 2 - 1) /
    ((2 * σ + 1) * (2 * σ + 2)) = 1 by field_simp [hden]; ring] at hlim
  refine hlim.congr' (Eventually.of_forall fun X ↦ ?_)
  dsimp only; rw [ptJostDecayExpr_apply]
  have hex : exp (σ * X) * exp (-σ * X) = 1 := by rw [← Real.exp_add]; simp
  rw [← mul_div_assoc, ← mul_assoc, hex, one_mul]

theorem jostDecay_ptWell {σ : ℝ} (hσ : 0 < σ) : ODE.jostDecay σ ptWell = ptJostDecayExpr σ :=
  (ODE.eq_jostDecay_of_tendsto_exp_mul hσ contDiff_ptWell.continuous integrableOn_ptWell_Ici
    ((contDiff_ptJostDecayExpr σ).of_le (by simp))
    (deriv_deriv_ptJostDecayExpr σ) (tendsto_exp_mul_ptJostDecayExpr hσ)).symm

theorem ptJostDecay_zero {σ : ℝ} (hσ : 0 < σ) :
    ptJostDecayExpr σ 0 = (2 * σ - 1) / (2 * σ + 2) := by
  rw [ptJostDecayExpr_apply]; simp [Real.tanh_zero]
  field_simp [(by positivity : 2 * σ + 1 ≠ 0), (by positivity : 2 * σ + 2 ≠ 0)]; ring

theorem deriv_ptJostDecay_zero {σ : ℝ} (hσ : 0 < σ) :
    deriv (ptJostDecayExpr σ) 0 = 2 * σ * (1 - σ) / (2 * σ + 1) := by
  rw [(hasDerivAt_ptJostDecayExpr σ 0).deriv]; simp [Real.tanh_zero]
  field_simp [(by positivity : 2 * σ + 1 ≠ 0), (by positivity : 2 * σ + 2 ≠ 0)]; ring

theorem tendsto_ptJostDecayExpr_nhdsGT_zero (X : ℝ) :
    Tendsto (fun σ ↦ ptJostDecayExpr σ X) (𝓝[>] 0) (𝓝 (ptThresholdRes X)) := by
  have hcont : ContinuousAt (fun σ : ℝ ↦ ptJostDecayExpr σ X) 0 := by
    simp_rw [ptJostDecayExpr_apply]
    refine ContinuousAt.div ((Real.continuous_exp.continuousAt.comp
      (continuousAt_id.neg.mul continuousAt_const)).mul (by fun_prop)) (by fun_prop) (by norm_num)
  have hval : ptJostDecayExpr 0 X = ptThresholdRes X := by
    rw [ptJostDecayExpr_apply, ptThresholdRes_apply]; norm_num
  simpa only [hval] using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

/-! ### 2. Asymptotic Expansion of `localizedWell` and `hessianPotential` -/

/-- Perturbation potential `W₁(X) = -(3/4) (1 - tanh²(X/2)) (7 tanh²(X/2) - 1)`. -/
noncomputable def largeEpsW1 (X : ℝ) : ℝ :=
  -(3 / 4) * (1 - Real.tanh (X / 2) ^ 2) * (7 * Real.tanh (X / 2) ^ 2 - 1)

theorem largeEpsW1_def : largeEpsW1 =
    fun X ↦ -(3 / 4) * (1 - Real.tanh (X / 2) ^ 2) * (7 * Real.tanh (X / 2) ^ 2 - 1) := by rfl

theorem largeEpsW1_apply (X : ℝ) : largeEpsW1 X =
    -(3 / 4) * (1 - Real.tanh (X / 2) ^ 2) * (7 * Real.tanh (X / 2) ^ 2 - 1) := by rfl

theorem largeEpsW1_neg (X : ℝ) : largeEpsW1 (-X) = largeEpsW1 X := by
  simp [largeEpsW1_apply, neg_div, Real.tanh_neg]

theorem contDiff_largeEpsW1 : ContDiff ℝ ∞ largeEpsW1 := by
  rw [largeEpsW1_def]; have ht : ContDiff ℝ ∞ (fun X : ℝ ↦ Real.tanh (X / 2) ^ 2) :=
    (contDiff_tanh.comp (contDiff_id.div_const 2)).pow 2
  exact (contDiff_const.mul (contDiff_const.sub ht)).mul
    ((contDiff_const.mul ht).sub contDiff_const)

theorem abs_largeEpsW1_le (X : ℝ) : |largeEpsW1 X| ≤ 9 / 2 * (1 - Real.tanh (X / 2) ^ 2) := by
  rw [largeEpsW1_apply, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
    abs_of_pos (one_sub_tanh_sq_pos (X / 2))]
  have h7 : |7 * Real.tanh (X / 2) ^ 2 - 1| ≤ 6 :=
    abs_le.mpr ⟨by linarith [sq_nonneg (Real.tanh (X / 2))], by linarith [tanh_sq_le_one (X / 2)]⟩
  nlinarith [one_sub_tanh_sq_pos (X / 2)]

private lemma localizedWell_eq_rat {eps : ℝ} (heps : eps ≠ 0) (X : ℝ) :
    let s := 1 - Real.tanh (X / 2) ^ 2; let d := eps⁻¹ ^ 2
    localizedWell eps X =
      3 * s * ((d + 2) * (1 + d * s) + 5 * d * (1 - s)) / (4 * (1 + d * s) ^ 2) := by
  intro s d; have hc : Real.cosh (X / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hs : s = 1 / Real.cosh (X / 2) ^ 2 := one_sub_tanh_sq (X / 2)
  have hd_pos : 0 < 1 + d * (1 / Real.cosh (X / 2) ^ 2) := by dsimp [d]; positivity
  have hd2 : 0 < 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 := by positivity
  have hchi : dimlessKink eps X ^ 2 = (1 - s) / (1 + d * s) := by
    rw [dimlessKink_sq, show 1 - s = Real.tanh (X / 2) ^ 2 by dsimp [s]; ring, hs,
      Real.tanh_eq_sinh_div_cosh]
    dsimp [d]; field_simp [heps, hc, hd_pos.ne', hd2.ne']; ring
  rw [localizedWell_eq_div_cosh, hchi, hs]
  dsimp [d]; field_simp [heps, hc, hd_pos.ne', hd2.ne']; ring

theorem localizedWell_sub_ptWell_add_eq {eps : ℝ} (heps : eps ≠ 0) (X : ℝ) :
    let s := 1 - Real.tanh (X / 2) ^ 2; let d := eps⁻¹ ^ 2
    localizedWell eps X - (ptWell X - d * largeEpsW1 X) =
      3 * d ^ 2 * s ^ 2 * (12 * s - 11 - d * s * (6 - 7 * s)) / (4 * (1 + d * s) ^ 2) := by
  intro s d; rw [localizedWell_eq_rat heps X, ptWell_apply, largeEpsW1_apply]; dsimp only [s, d]
  have hden : 1 + eps⁻¹ ^ 2 * (1 - Real.tanh (X / 2) ^ 2) ≠ 0 := by
    have := one_sub_tanh_sq_pos (X / 2); positivity
  generalize Real.tanh (X / 2) ^ 2 = t at hden ⊢; generalize eps⁻¹ ^ 2 = d' at hden ⊢
  have hden2 : 4 * (1 + d' * (1 - t)) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hden)
  refine mul_right_cancel₀ hden2 ?_
  rw [sub_mul, div_mul_cancel₀ _ hden2, div_mul_cancel₀ _ hden2]; ring

theorem abs_localizedWell_sub_ptWell_add_le {eps : ℝ} (heps : 1 ≤ eps) (X : ℝ) :
    |localizedWell eps X - (ptWell X - eps⁻¹ ^ 2 * largeEpsW1 X)| ≤
      15 * eps⁻¹ ^ 4 * (1 - Real.tanh (X / 2) ^ 2) ^ 2 := by
  rw [localizedWell_sub_ptWell_add_eq (by linarith) X]
  set s := 1 - Real.tanh (X / 2) ^ 2; set d := eps⁻¹ ^ 2
  have hs0 : 0 ≤ s := (one_sub_tanh_sq_pos (X / 2)).le
  have hs1 : s ≤ 1 := by dsimp [s]; linarith [sq_nonneg (Real.tanh (X / 2))]
  have hd0 : 0 ≤ d := sq_nonneg _; have hd1 : d ≤ 1 := inv_sq_le_one heps
  have hfac : |12 * s - 11 - d * s * (6 - 7 * s)| ≤ 20 := by
    have hds1 : d * s ≤ 1 := by nlinarith
    have h1 : |12 * s - 11| ≤ 11 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hds : |d * s * (6 - 7 * s)| ≤ 6 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_nonneg hs0]
      exact (mul_le_mul hds1 (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 6)
    exact (abs_sub _ _).trans (by linarith)
  have hden : (4 : ℝ) ≤ 4 * (1 + d * s) ^ 2 := by nlinarith [mul_nonneg hd0 hs0]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (1 + d * s) ^ 2),
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * d ^ 2 * s ^ 2)]
  exact ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hfac (by positivity))
    (by norm_num : (0 : ℝ) < 4) hden).trans_eq (by dsimp [d]; ring))

theorem abs_hessianPotential_sub_ptPotential_add_le {eps : ℝ} (heps : 1 ≤ eps) (X : ℝ) :
    |hessianPotential eps X - (ptPotential X + eps⁻¹ ^ 2 * largeEpsW1 X)| ≤
      15 * eps⁻¹ ^ 4 * (1 - Real.tanh (X / 2) ^ 2) ^ 2 := by
  rw [show hessianPotential eps X - (ptPotential X + eps⁻¹ ^ 2 * largeEpsW1 X) =
    -(localizedWell eps X - (ptWell X - eps⁻¹ ^ 2 * largeEpsW1 X)) by
    rw [hessianPotential_def, ptPotential_apply]; ring, abs_neg]
  exact abs_localizedWell_sub_ptWell_add_le heps X

theorem abs_localizedWell_sub_ptWell_le {eps : ℝ} (heps : 1 ≤ eps) (X : ℝ) :
    |localizedWell eps X - ptWell X| ≤ 20 * eps⁻¹ ^ 2 * (1 - Real.tanh (X / 2) ^ 2) := by
  set s := 1 - Real.tanh (X / 2) ^ 2; set d := eps⁻¹ ^ 2
  have hs0 : 0 ≤ s := (one_sub_tanh_sq_pos (X / 2)).le
  have hs1 : s ≤ 1 := by dsimp [s]; linarith [sq_nonneg (Real.tanh (X / 2))]
  have hd0 : 0 ≤ d := sq_nonneg _; have hd1 : d ≤ 1 := inv_sq_le_one heps
  have htri : |localizedWell eps X - ptWell X| ≤
      |localizedWell eps X - (ptWell X - d * largeEpsW1 X)| + d * |largeEpsW1 X| := by
    rw [show localizedWell eps X - ptWell X =
      (localizedWell eps X - (ptWell X - d * largeEpsW1 X)) + -(d * largeEpsW1 X) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_mul, abs_of_nonneg hd0])
  have hrem : 15 * eps⁻¹ ^ 4 * s ^ 2 ≤ 15 * d * s := by
    rw [show eps⁻¹ ^ 4 = d ^ 2 by dsimp [d]; ring]
    exact mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg s) (by positivity)
  nlinarith [abs_localizedWell_sub_ptWell_add_le heps X, abs_largeEpsW1_le X]

/-! ### 3. Exact Perturbation Integral `-8 / 5` -/

private noncomputable def largeEpsIntPrim (X : ℝ) : ℝ :=
  -(3 / 8 : ℝ) * (9 * Real.tanh (X / 2) ^ 7 - 51 / 5 * Real.tanh (X / 2) ^ 5 +
    13 / 3 * Real.tanh (X / 2) ^ 3 - Real.tanh (X / 2))

private lemma hasDerivAt_largeEpsIntPrim (X : ℝ) :
    HasDerivAt largeEpsIntPrim (largeEpsW1 X * ptThresholdRes X ^ 2) X := by
  change HasDerivAt (fun y : ℝ ↦ -(3 / 8 : ℝ) * (9 * Real.tanh (y / 2) ^ 7 -
    51 / 5 * Real.tanh (y / 2) ^ 5 + 13 / 3 * Real.tanh (y / 2) ^ 3 - Real.tanh (y / 2))) _ X
  have ht := hasDerivAt_tanh_half X
  refine (((((((ht.pow 7).const_mul 9).sub ((ht.pow 5).const_mul (51 / 5))).add
    ((ht.pow 3).const_mul (13 / 3))).sub ht).const_mul (-(3 / 8 : ℝ))).congr_deriv ?_)
  rw [largeEpsW1_apply, ptThresholdRes_apply]; ring

private lemma tendsto_largeEpsIntPrim_of {F : Filter ℝ} {L : ℝ}
    (ht : Tendsto (fun X : ℝ ↦ Real.tanh (X / 2)) F (𝓝 L)) : Tendsto largeEpsIntPrim F
      (𝓝 (-(3 / 8 : ℝ) * (9 * L ^ 7 - 51 / 5 * L ^ 5 + 13 / 3 * L ^ 3 - L))) :=
  ((((((ht.pow 7).const_mul 9).sub ((ht.pow 5).const_mul (51 / 5))).add
    ((ht.pow 3).const_mul (13 / 3))).sub ht).const_mul (-(3 / 8 : ℝ)))

private lemma tendsto_largeEpsIntPrim_atTop : Tendsto largeEpsIntPrim atTop (𝓝 (-4 / 5)) := by
  convert tendsto_largeEpsIntPrim_of
    (tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const two_pos)); norm_num

private lemma tendsto_largeEpsIntPrim_atBot : Tendsto largeEpsIntPrim atBot (𝓝 (4 / 5)) := by
  convert tendsto_largeEpsIntPrim_of
    (tendsto_tanh_atBot.comp (tendsto_id.atBot_div_const two_pos)); norm_num

theorem integrable_largeEpsW1_mul_ptThresholdRes_sq :
    Integrable (fun X ↦ largeEpsW1 X * ptThresholdRes X ^ 2) := by
  refine integrable_of_even_Ioi (fun X ↦ by rw [largeEpsW1_neg, ptThresholdRes_neg]) ?_
  have hcont : Continuous (fun X ↦ largeEpsW1 X * ptThresholdRes X ^ 2) :=
    contDiff_largeEpsW1.continuous.mul (contDiff_ptThresholdRes.continuous.pow 2)
  refine (intOn_Ici_of_le hcont
    ((integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm |>.const_mul 18)
    fun t ht ↦ ?_).mono_set Ioi_subset_Ici_self
  rw [abs_mul, abs_sq]; have hr := abs_le.mp (abs_ptThresholdRes_le_one t)
  have h1 := mul_le_mul (abs_largeEpsW1_le t) (by nlinarith : ptThresholdRes t ^ 2 ≤ 1)
    (sq_nonneg _) (by have := one_sub_tanh_sq_pos (t / 2); positivity)
  linarith [h1, one_sub_tanh_half_sq_le_exp ht]

theorem integral_Ici_largeEpsW1_mul_ptThresholdRes_sq :
    (∫ X in Ici (0 : ℝ), largeEpsW1 X * ptThresholdRes X ^ 2) = -4 / 5 := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun X (_ : X ∈ Ici (0 : ℝ)) ↦ hasDerivAt_largeEpsIntPrim X)
    integrable_largeEpsW1_mul_ptThresholdRes_sq.integrableOn tendsto_largeEpsIntPrim_atTop]
  simp [largeEpsIntPrim]

theorem integral_largeEpsW1_mul_ptThresholdRes_sq :
    (∫ X : ℝ, largeEpsW1 X * ptThresholdRes X ^ 2) = -8 / 5 := by
  rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_largeEpsIntPrim
    integrable_largeEpsW1_mul_ptThresholdRes_sq
    tendsto_largeEpsIntPrim_atBot tendsto_largeEpsIntPrim_atTop]
  norm_num

/-! ### 4. Uniform Small-`σ` Comparison, Wronskian Identity, and Shallow Bound State -/

section ShallowBoundState

open scoped intervalIntegral

private lemma c2_props {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) :
    Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ Continuous (deriv y) ∧
      ∀ x, HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (deriv (deriv y) x) x := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hy
  obtain ⟨hd, _, hc1⟩ := hy; obtain ⟨hd', _⟩ := contDiff_one_iff_deriv.mp hc1
  exact ⟨hd, hd', hc1.continuous, fun x ↦ ⟨(hd x).hasDerivAt, (hd' x).hasDerivAt⟩⟩

private noncomputable def bcfOfTendsto {X L : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hlim : Tendsto f atTop (𝓝 L)) : BoundedContinuousFunction (Ici X) ℝ := by
  have hbd : ∃ B : ℝ, ∀ x ≥ X, |f x| ≤ B := by
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (((tendsto_order.mp hlim).2 (|L| + 1)
      (by linarith [le_abs_self L])).and ((tendsto_order.mp hlim).1 (-(|L| + 1))
      (by linarith [neg_abs_le L])))
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_Icc (a := X) (b := max R₀ X)).exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max M₀ (|L| + 1), fun t ht ↦ ?_⟩
    by_cases htR : t ≤ max R₀ X
    · exact (by simpa [Real.norm_eq_abs] using hM₀ t ⟨ht, htR⟩ : |f t| ≤ M₀).trans
        (le_max_left _ _)
    · push Not at htR; obtain ⟨h1, h2⟩ := hR₀ t ((le_max_left R₀ X).trans htR.le)
      exact (abs_le.mpr ⟨h2.le, h1.le⟩).trans (le_max_right _ _)
  exact BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Ici X ↦ f x.1)
    (hf.comp continuous_subtype_val) (Classical.choose hbd) fun x ↦ by
      rw [Real.norm_eq_abs]; exact Classical.choose_spec hbd x.1 x.2

private lemma tendsto_jostDecay_and_deriv_atTop {σ : ℝ} {q : ℝ → ℝ} (hσ : 0 < σ)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) :
    Tendsto (ODE.jostDecay σ q) atTop (𝓝 0) ∧
      Tendsto (deriv (ODE.jostDecay σ q)) atTop (𝓝 0) := by
  have h0 := (tendsto_exp_neg_mul hσ).mul (ODE.tendsto_exp_mul_jostDecay hσ hq_cont hq_int)
  have h1 := (tendsto_exp_neg_mul hσ).mul (ODE.tendsto_exp_mul_deriv_jostDecay hσ hq_cont hq_int)
  rw [zero_mul] at h0 h1
  exact ⟨h0.congr fun t ↦ by rw [← mul_assoc, ← Real.exp_add]; simp,
    h1.congr fun t ↦ by rw [← mul_assoc, ← Real.exp_add]; simp⟩

theorem integrableOn_localizedWell_Ici {eps : ℝ} (heps : 0 < eps) :
    IntegrableOn (localizedWell eps) (Ici 0) :=
  intOn_Ici_of_le (contDiff_localizedWell eps).continuous
    ((integrableOn_exp_neg_Ici 0).1.const_mul (6 * (3 + eps ^ 2) / eps ^ 2)) fun t ht ↦ by
      rw [abs_of_pos (localizedWell_pos eps t)]
      simpa [abs_of_nonneg ht] using localizedWell_le_exp heps t

private lemma localizedWell_le_exp_of_one_le {eps : ℝ} (heps : 1 ≤ eps) (X : ℝ) :
    localizedWell eps X ≤ 24 * exp (-|X|) :=
  (localizedWell_le_exp (by linarith) X).trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr (by nlinarith)) (Real.exp_pos _).le)

private lemma localizedWell_abs_le_exp {eps : ℝ} (heps : 1 ≤ eps) {t : ℝ} (ht : 0 ≤ t) :
    |localizedWell eps t| ≤ 24 * exp (-t) := by
  rw [abs_of_pos (localizedWell_pos eps t)]
  simpa [abs_of_nonneg ht] using localizedWell_le_exp_of_one_le heps t

private lemma ptWell_abs_le_exp {t : ℝ} (ht : 0 ≤ t) : |ptWell t| ≤ 6 * exp (-t) := by
  rw [abs_of_pos (ptWell_pos t)]; simpa [abs_of_nonneg ht] using ptWell_le_exp t

private lemma abs_sq_sub_localizedWell_le {eps σ : ℝ} (heps : 1 ≤ eps) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (s : ℝ) : |σ ^ 2 - localizedWell eps s| ≤ 24 := by
  have hq24 : localizedWell eps s ≤ 24 := (localizedWell_le_exp_of_one_le heps s).trans
    (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg s])))
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
  exact abs_le.mpr ⟨by linarith [sq_nonneg σ], by linarith [(localizedWell_pos eps s).le]⟩

private lemma volterra_integrand_le (C : ℝ) {σ x : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ) (hx : 10 ≤ x)
    (hle : ∀ t ≥ x, |g t| ≤ C * exp (-t)) {t : ℝ} (ht : x ≤ t) :
    |(1 - exp (-2 * σ * (t - x))) / (2 * σ) * g t| ≤ C * ((0 + t) * exp (-t)) := by
  have hk := one_sub_exp_neg_div_le hσ (sub_nonneg.mpr ht)
  rw [abs_mul, abs_of_nonneg hk.1]
  exact (mul_le_mul (hk.2.trans (sub_le_self t (by linarith))) (hle t ht)
    (abs_nonneg _) (by linarith)).trans_eq (by ring)

private lemma integrableOn_volterra_tail (C : ℝ) {σ x : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ) (hx : 10 ≤ x)
    (hg_cont : Continuous g) (hle : ∀ t ≥ x, |g t| ≤ C * exp (-t)) :
    IntegrableOn (fun t ↦ (1 - exp (-2 * σ * (t - x))) / (2 * σ) * g t) (Ici x) :=
  intOn_Ici_of_le (by fun_prop)
    (((integrableOn_add_mul_exp_neg_Ici 0 10 (by norm_num) le_rfl).1.mono_set
      (Ici_subset_Ici.mpr hx)).const_mul C) fun _ ht ↦ volterra_integrand_le C hσ hx hle ht

private lemma abs_integral_volterra_tail_le (C : ℝ) {σ x : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ)
    (hx : 10 ≤ x) (hg_cont : Continuous g) (hle : ∀ t ≥ x, |g t| ≤ C * exp (-t)) :
    |∫ t in Ici x, (1 - exp (-2 * σ * (t - x))) / (2 * σ) * g t| ≤ C * (11 / 1024) := by
  have h10 := integrableOn_add_mul_exp_neg_Ici 0 10 (by norm_num) le_rfl
  have hmono : ∫ t in Ici x, |(1 - exp (-2 * σ * (t - x))) / (2 * σ) * g t| ≤
      C * ∫ t in Ici x, (0 + t) * exp (-t) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrableOn_volterra_tail C hσ hx hg_cont hle).abs
      ((h10.1.mono_set (Ici_subset_Ici.mpr hx)).const_mul C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact volterra_integrand_le C hσ hx hle ht
  have hset : ∫ t in Ici x, (0 + t) * exp (-t) ≤ ∫ t in Ici 10, (0 + t) * exp (-t) :=
    setIntegral_mono_set h10.1 (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦
      mul_nonneg (by linarith [show (10 : ℝ) ≤ t from ht]) (Real.exp_pos _).le)
      (Eventually.of_forall (Ici_subset_Ici.mpr hx))
  have hC0 : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp ((abs_nonneg (g x)).trans (hle x le_rfl))
  have hbd := mul_le_mul_of_nonneg_left (hset.trans_eq h10.2) hC0
  have hfin := abs_integral_le_integral_abs.trans hmono; nlinarith [exp_neg_ten_le]

private lemma abs_exp_mul_jostDecay_le_two {σ : ℝ} {q : ℝ → ℝ} (hσ : 0 < σ)
    (hq_cont : Continuous q) (hq_bd : ∀ t ≥ 0, |q t| ≤ 24 * exp (-t)) :
    ∀ x ≥ (10 : ℝ), |exp (σ * x) * ODE.jostDecay σ q x| ≤ 2 := by
  have hq_int := intOn_Ici_of_le hq_cont ((integrableOn_exp_neg_Ici 0).1.const_mul 24) hq_bd
  let Z : ℝ → ℝ := fun x ↦ exp (σ * x) * ODE.jostDecay σ q x
  have hZ_cont : Continuous Z :=
    by have := (ODE.contDiff_jostDecay hσ hq_cont hq_int).continuous; fun_prop
  let Z_bcf := bcfOfTendsto (X := (10 : ℝ)) hZ_cont
    (ODE.tendsto_exp_mul_jostDecay hσ hq_cont hq_int)
  have hnorm : ‖Z_bcf‖ ≤ 1 + (1 / 2 : ℝ) * ‖Z_bcf‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
    have hx10 : (10 : ℝ) ≤ x.1 := x.2
    have hvol := ODE.volterra_jostDecay hσ hq_cont hq_int (x := x.1) (by linarith)
    have hint := abs_integral_volterra_tail_le (24 * ‖Z_bcf‖) (g := fun t ↦ q t * Z t) hσ hx10
      (hq_cont.mul hZ_cont) fun t ht ↦ (abs_mul _ _).trans_le ((mul_le_mul (hq_bd t
        (by linarith)) (Z_bcf.norm_coe_le_norm ⟨t, hx10.trans ht⟩) (abs_nonneg _)
        (by positivity)).trans_eq (by ring))
    change |Z x.1| ≤ 1 + 1 / 2 * ‖Z_bcf‖; dsimp only [Z]; rw [hvol]; simp_rw [mul_assoc] at hint ⊢
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith [norm_nonneg Z_bcf])
  exact fun x hx ↦ (Z_bcf.norm_coe_le_norm ⟨x, hx⟩).trans (by linarith)

private lemma abs_exp_mul_jostDecay_localizedWell_le_two {eps σ : ℝ} (heps : 1 ≤ eps)
    (hσ : 0 < σ) : ∀ x ≥ (10 : ℝ), |exp (σ * x) * ODE.jostDecay σ (localizedWell eps) x| ≤ 2 :=
  abs_exp_mul_jostDecay_le_two hσ (contDiff_localizedWell eps).continuous
    fun _ ht ↦ localizedWell_abs_le_exp heps ht

private lemma abs_exp_mul_ptJostDecayExpr_le_two {σ : ℝ} (hσ : 0 < σ) :
    ∀ x ≥ (10 : ℝ), |exp (σ * x) * ptJostDecayExpr σ x| ≤ 2 := fun x hx ↦ by
  have h := abs_exp_mul_jostDecay_le_two hσ contDiff_ptWell.continuous
    (fun t ht ↦ (ptWell_abs_le_exp ht).trans (by linarith [Real.exp_pos (-t)])) x hx
  rwa [jostDecay_ptWell hσ] at h

private lemma deriv_jostDecay_add_mul_eq {σ : ℝ} {q : ℝ → ℝ} (hσ : 0 < σ)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    deriv (ODE.jostDecay σ q) x + σ * ODE.jostDecay σ q x =
      exp (-σ * x) * ∫ t in Ici x, exp (-2 * σ * (t - x)) * q t *
        (exp (σ * t) * ODE.jostDecay σ q t) := by
  let g := ODE.jostDecay σ q
  have hg_cont := (ODE.contDiff_jostDecay hσ hq_cont hq_int).continuous
  obtain ⟨_, _, _, hgd⟩ := c2_props (ODE.contDiff_jostDecay hσ hq_cont hq_int)
  let F : ℝ → ℝ := fun t ↦ -exp (-σ * t) * (deriv g t + σ * g t)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (exp (-σ * t) * q t * g t) t := fun t ↦ by
    have he : HasDerivAt (fun s : ℝ ↦ -exp (-σ * s)) (σ * exp (-σ * t)) t := by
      convert ((hasDerivAt_id' t).const_mul (-σ)).exp.neg using 1; ring
    have hg_lin : HasDerivAt (fun s : ℝ ↦ deriv g s + σ * g s)
        ((σ ^ 2 - q t) * g t + σ * deriv g t) t := by
      rw [← ODE.deriv_deriv_jostDecay hσ hq_cont hq_int t]
      exact (hgd t).2.add ((hgd t).1.const_mul σ)
    convert he.mul hg_lin using 1; ring
  obtain ⟨hg_lim, hg'_lim⟩ := tendsto_jostDecay_and_deriv_atTop hσ hq_cont hq_int
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_exp_neg_mul hσ).neg.mul (hg'_lim.add (hg_lim.const_mul σ))
  let g_bcf := bcfOfTendsto (X := 0) hg_cont hg_lim
  have hi_ci : IntegrableOn (fun t ↦ exp (-σ * t) * q t * g t) (Ici x) := by
    refine intOn_Ici_of_le (by fun_prop)
      ((hq_int.mono_set (Ici_subset_Ici.mpr hx)).abs.const_mul ‖g_bcf‖) fun t ht ↦ ?_
    have hexp : exp (-σ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [show x ≤ t from ht])
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
      (g_bcf.norm_coe_le_norm ⟨t, hx.trans ht⟩) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (_ : t ∈ Ici x) ↦ hF_deriv t) (hi_ci.mono_set Ioi_subset_Ici_self) hF_lim
  rw [← integral_Ici_eq_integral_Ioi] at hint
  have hmul : deriv g x + σ * g x = exp (σ * x) * ∫ t in Ici x, exp (-σ * t) * q t * g t := by
    rw [hint]; dsimp [F]; rw [show 0 - -exp (-σ * x) * (deriv g x + σ * g x) =
      exp (-σ * x) * (deriv g x + σ * g x) by ring, ← mul_assoc, ← Real.exp_add]; simp
  have hint_eq : ∫ t in Ici x, exp (-2 * σ * (t - x)) * q t * (exp (σ * t) * g t) =
      exp (2 * σ * x) * ∫ t in Ici x, exp (-σ * t) * q t * g t := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [show -2 * σ * (t - x) = 2 * σ * x + (-2 * σ * t) by ring, Real.exp_add]
    have he : exp (-2 * σ * t) * exp (σ * t) = exp (-σ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination q t * g t * exp (2 * σ * x) * he
  rw [hmul, hint_eq, ← mul_assoc, ← Real.exp_add]; congr 1; ring_nf

private lemma ptJostDecayExpr_abs_le_two {σ X : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 4) (hX : 0 ≤ X) :
    |ptJostDecayExpr σ X| ≤ 2 := by
  rw [ptJostDecayExpr_apply, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : 0 < (2 * σ + 1) * (2 * σ + 2))]
  have hexp : exp (-σ * X) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have ht0 : 0 ≤ Real.tanh (X / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le
  have hnum : |3 * Real.tanh (X / 2) ^ 2 + 6 * σ * Real.tanh (X / 2) + 4 * σ ^ 2 - 1| ≤ 4 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg σ, sq_nonneg (Real.tanh (X / 2)), mul_nonneg hσ0.le ht0],
      by nlinarith [sq_nonneg σ, tanh_sq_le_one (X / 2)]⟩
  have hden : (2 : ℝ) ≤ (2 * σ + 1) * (2 * σ + 2) := by nlinarith
  exact (div_le_div₀ (by norm_num) ((mul_le_mul hexp hnum (abs_nonneg _) zero_le_one).trans_eq
    (one_mul 4)) (by norm_num) hden).trans_eq (by norm_num)

private lemma abs_localizedWell_sub_ptWell_exp_le {eps : ℝ} (heps : 1 ≤ eps) {t : ℝ}
    (ht : 0 ≤ t) : |localizedWell eps t - ptWell t| ≤ 80 * eps⁻¹ ^ 2 * exp (-t) :=
  ((abs_localizedWell_sub_ptWell_le heps t).trans (mul_le_mul_of_nonneg_left
    (one_sub_tanh_half_sq_le_exp ht) (by positivity))).trans_eq (by ring)

private lemma integrableOn_volterra_prod {σ x Cq : ℝ} {q Z : ℝ → ℝ} (hσ : 0 < σ) (hx : 10 ≤ x)
    (hq_c : Continuous q) (hZ_c : Continuous Z)
    (hq_bd : ∀ t ≥ (0 : ℝ), |q t| ≤ Cq * exp (-t)) (hZ_bd : ∀ t ≥ (10 : ℝ), |Z t| ≤ 2) :
    IntegrableOn (fun t ↦ (1 - exp (-2 * σ * (t - x))) / (2 * σ) * (q t * Z t)) (Ici x) := by
  have hCq : 0 ≤ Cq := by simpa using (abs_nonneg (q 0)).trans (hq_bd 0 le_rfl)
  exact integrableOn_volterra_tail (2 * Cq) hσ hx (hq_c.mul hZ_c) fun t ht ↦ by
    rw [abs_mul]; exact (mul_le_mul (hq_bd t (by linarith)) (hZ_bd t (hx.trans ht))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma integrableOn_exp_tail_mul {σ Cq : ℝ} {q Z : ℝ → ℝ} (hσ : 0 < σ)
    (hq_c : Continuous q) (hZ_c : Continuous Z)
    (hq_bd : ∀ t ≥ (0 : ℝ), |q t| ≤ Cq * exp (-t)) (hZ_bd : ∀ t ≥ (10 : ℝ), |Z t| ≤ 2) :
    IntegrableOn (fun t ↦ exp (-2 * σ * (t - 10)) * q t * Z t) (Ici 10) := by
  have hCq : 0 ≤ Cq := by simpa using (abs_nonneg (q 0)).trans (hq_bd 0 le_rfl)
  refine intOn_Ici_of_le (by fun_prop) ((integrableOn_exp_neg_Ici 10).1.const_mul (2 * Cq))
    fun t ht ↦ ?_
  have hex : exp (-2 * σ * (t - 10)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [show (10 : ℝ) ≤ t from ht])
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (mul_le_mul hex (hq_bd t (by linarith [show (10 : ℝ) ≤ t from ht]))
    (abs_nonneg _) zero_le_one) (hZ_bd t ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_jostDecay_localizedWell_sub_tail_le {eps σ : ℝ} (heps : 1 ≤ eps) (hσ : 0 < σ) :
    ∀ x ≥ (10 : ℝ), |exp (σ * x) * ODE.jostDecay σ (localizedWell eps) x -
      exp (σ * x) * ptJostDecayExpr σ x| ≤ 4 * eps⁻¹ ^ 2 := by
  have heps0 : 0 < eps := by linarith
  have hq1_c := (contDiff_localizedWell eps).continuous; have hq2_c := contDiff_ptWell.continuous
  have hq1_i := integrableOn_localizedWell_Ici heps0; have hq2_i := integrableOn_ptWell_Ici
  let Z₁ : ℝ → ℝ := fun x ↦ exp (σ * x) * ODE.jostDecay σ (localizedWell eps) x
  let Z₂ : ℝ → ℝ := fun x ↦ exp (σ * x) * ptJostDecayExpr σ x
  have hZ1_c : Continuous Z₁ :=
    by have := (ODE.contDiff_jostDecay hσ hq1_c hq1_i).continuous; fun_prop
  have hZ2_c : Continuous Z₂ := by have := (contDiff_ptJostDecayExpr σ).continuous; fun_prop
  let B₁ := bcfOfTendsto (X := (10 : ℝ)) hZ1_c (ODE.tendsto_exp_mul_jostDecay hσ hq1_c hq1_i)
  let B₂ := bcfOfTendsto (X := (10 : ℝ)) hZ2_c (tendsto_exp_mul_ptJostDecayExpr hσ)
  have hZ1_le := abs_exp_mul_jostDecay_localizedWell_le_two heps hσ
  have hZ2_le := abs_exp_mul_ptJostDecayExpr_le_two hσ
  have hnorm : ‖B₁ - B₂‖ ≤ 2 * eps⁻¹ ^ 2 + (1 / 2 : ℝ) * ‖B₁ - B₂‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
    have hx10 : (10 : ℝ) ≤ x.1 := x.2
    have hv1 := ODE.volterra_jostDecay hσ hq1_c hq1_i (x := x.1) (by linarith)
    have hv2 := ODE.volterra_jostDecay hσ hq2_c hq2_i (x := x.1) (by linarith)
    rw [jostDecay_ptWell hσ] at hv2
    have hi1 := integrableOn_volterra_prod hσ hx10 hq1_c hZ1_c
      (fun _ ht ↦ localizedWell_abs_le_exp heps ht) hZ1_le
    have hi2 := integrableOn_volterra_prod hσ hx10 hq2_c hZ2_c
      (fun _ ht ↦ ptWell_abs_le_exp ht) hZ2_le
    let gd : ℝ → ℝ := fun t ↦ (localizedWell eps t - ptWell t) * Z₁ t + ptWell t * (Z₁ t - Z₂ t)
    have hint := abs_integral_volterra_tail_le (160 * eps⁻¹ ^ 2 + 6 * ‖B₁ - B₂‖)
      (g := gd) hσ hx10 (by fun_prop) fun t ht ↦ by
        have ht0 : 0 ≤ t := by linarith
        have ha : |(localizedWell eps t - ptWell t) * Z₁ t| ≤ 160 * eps⁻¹ ^ 2 * exp (-t) :=
          (abs_mul _ _).trans_le ((mul_le_mul (abs_localizedWell_sub_ptWell_exp_le heps ht0)
            (hZ1_le t (hx10.trans ht)) (abs_nonneg _) (by positivity)).trans_eq (by ring))
        have hb : |ptWell t * (Z₁ t - Z₂ t)| ≤ 6 * ‖B₁ - B₂‖ * exp (-t) :=
          (abs_mul _ _).trans_le ((mul_le_mul (ptWell_abs_le_exp ht0)
            ((B₁ - B₂).norm_coe_le_norm ⟨t, hx10.trans ht⟩) (abs_nonneg _)
            (by positivity)).trans_eq (by ring))
        exact ((abs_add_le _ _).trans (add_le_add ha hb)).trans_eq (by ring)
    have hdiff_eq : (B₁ - B₂) x =
        -(∫ t in Ici x.1, (1 - exp (-2 * σ * (t - x.1))) / (2 * σ) * gd t) := by
      change Z₁ x.1 - Z₂ x.1 = _; dsimp only [Z₁, Z₂]; rw [hv1, hv2]
      rw [show ∀ a b : ℝ, (1 - a) - (1 - b) = -(a - b) by intros; ring,
        ← integral_sub (hi1.congr_fun (fun t _ ↦ by dsimp [Z₁]; ring) measurableSet_Ici)
          (hi2.congr_fun (fun t _ ↦ by dsimp [Z₂]; ring) measurableSet_Ici)]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp [gd, Z₁, Z₂]; ring)
    rw [Real.norm_eq_abs, hdiff_eq, abs_neg]
    exact hint.trans (by nlinarith [sq_nonneg (eps⁻¹), norm_nonneg (B₁ - B₂)])
  exact fun x hx ↦ ((B₁ - B₂).norm_coe_le_norm ⟨x, hx⟩).trans (by linarith)

theorem abs_jostDecay_localizedWell_sub_ptJostDecayExpr_le :
    ∃ C₀ > (0 : ℝ), ∀ {eps σ : ℝ}, 1 ≤ eps → σ ∈ Ioc (0 : ℝ) (1 / 4) →
      ∀ X ≥ (0 : ℝ), |ODE.jostDecay σ (localizedWell eps) X - ptJostDecayExpr σ X| ≤
        C₀ * eps⁻¹ ^ 2 := by
  refine ⟨max 4 (Real.sqrt (16025 * exp 260)), by positivity, fun {eps σ} heps hσ X hX ↦ ?_⟩
  have heps0 : 0 < eps := by linarith
  have hσ0 : 0 < σ := hσ.1; have hσ1 : σ ≤ 1 / 4 := hσ.2
  have hq1_c := (contDiff_localizedWell eps).continuous; have hq2_c := contDiff_ptWell.continuous
  have hq1_i := integrableOn_localizedWell_Ici heps0; have hq2_i := integrableOn_ptWell_Ici
  let g₁ := ODE.jostDecay σ (localizedWell eps); let g₂ := ptJostDecayExpr σ
  have htail := abs_jostDecay_localizedWell_sub_tail_le heps hσ0
  have htail_g : ∀ x ≥ (10 : ℝ), |g₁ x - g₂ x| ≤ 4 * eps⁻¹ ^ 2 := fun x hx ↦ by
    have hex1 : exp (-σ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [show g₁ x - g₂ x = exp (-σ * x) * (exp (σ * x) * g₁ x - exp (σ * x) * g₂ x) by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← Real.exp_add]; simp,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hex1 (htail x hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  by_cases hX10 : 10 ≤ X
  · exact (htail_g X hX10).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  push Not at hX10
  have hderiv10 : |deriv g₁ 10 - deriv g₂ 10| ≤ 3 * eps⁻¹ ^ 2 := by
    have hd1 := deriv_jostDecay_add_mul_eq hσ0 hq1_c hq1_i (by norm_num : (0 : ℝ) ≤ 10)
    have hd2 := deriv_jostDecay_add_mul_eq hσ0 hq2_c hq2_i (by norm_num : (0 : ℝ) ≤ 10)
    rw [jostDecay_ptWell hσ0] at hd2
    have h10e := integrableOn_exp_neg_Ici 10
    let k1 : ℝ → ℝ := fun t ↦ exp (-2 * σ * (t - 10)) * localizedWell eps t * (exp (σ * t) * g₁ t)
    let k2 : ℝ → ℝ := fun t ↦ exp (-2 * σ * (t - 10)) * ptWell t * (exp (σ * t) * g₂ t)
    have hZt1_le := abs_exp_mul_jostDecay_localizedWell_le_two heps hσ0
    have hZt2_le := abs_exp_mul_ptJostDecayExpr_le_two hσ0
    have hi1 : IntegrableOn k1 (Ici 10) := integrableOn_exp_tail_mul hσ0 hq1_c
      (by have := (ODE.contDiff_jostDecay hσ0 hq1_c hq1_i).continuous; fun_prop)
      (fun _ ht ↦ localizedWell_abs_le_exp heps ht) hZt1_le
    have hi2 : IntegrableOn k2 (Ici 10) := integrableOn_exp_tail_mul hσ0 hq2_c
      (by have := (contDiff_ptJostDecayExpr σ).continuous; fun_prop)
      (fun _ ht ↦ ptWell_abs_le_exp ht) hZt2_le
    have hmono : ∫ t in Ici 10, |k1 t - k2 t| ≤ 184 * eps⁻¹ ^ 2 * ∫ t in Ici 10, exp (-t) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hi1.sub hi2).abs (h10e.1.const_mul (184 * eps⁻¹ ^ 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht10 : (10 : ℝ) ≤ t := ht
      rw [show k1 t - k2 t = exp (-2 * σ * (t - 10)) * ((localizedWell eps t - ptWell t) *
        (exp (σ * t) * g₁ t) + ptWell t * (exp (σ * t) * g₁ t - exp (σ * t) * g₂ t)) by
        dsimp [k1, k2]; ring, abs_mul, abs_of_pos (Real.exp_pos _)]
      have ha : |(localizedWell eps t - ptWell t) * (exp (σ * t) * g₁ t)| ≤
          160 * eps⁻¹ ^ 2 * exp (-t) := (abs_mul _ _).trans_le ((mul_le_mul
        (abs_localizedWell_sub_ptWell_exp_le heps (by linarith)) (hZt1_le t ht10)
        (abs_nonneg _) (by positivity)).trans_eq (by ring))
      have hb : |ptWell t * (exp (σ * t) * g₁ t - exp (σ * t) * g₂ t)| ≤
          24 * eps⁻¹ ^ 2 * exp (-t) := (abs_mul _ _).trans_le ((mul_le_mul
        (ptWell_abs_le_exp (by linarith)) (htail t ht10) (abs_nonneg _)
        (by positivity)).trans_eq (by ring))
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) ((abs_add_le _ _).trans
        (by linarith : _ ≤ 184 * eps⁻¹ ^ 2 * exp (-t))) (abs_nonneg _) zero_le_one).trans_eq
        (by ring)
    have hint_diff : |∫ t in Ici 10, k1 t - k2 t| ≤ eps⁻¹ ^ 2 := by
      have h1 := abs_integral_le_integral_abs.trans (by simpa only [h10e.2] using hmono)
      nlinarith [mul_le_mul_of_nonneg_left exp_neg_ten_le (by positivity : 0 ≤ 184 * eps⁻¹ ^ 2),
        sq_nonneg (eps⁻¹)]
    have hd_eq : deriv g₁ 10 - deriv g₂ 10 =
        -σ * (g₁ 10 - g₂ 10) + exp (-σ * 10) * ∫ t in Ici 10, k1 t - k2 t := by
      change deriv g₁ 10 + σ * g₁ 10 = exp (-σ * 10) * ∫ t in Ici 10, k1 t at hd1
      change deriv g₂ 10 + σ * g₂ 10 = exp (-σ * 10) * ∫ t in Ici 10, k2 t at hd2
      rw [← (integral_sub hi1 hi2).symm, mul_sub]; linarith
    have ht1 : |-σ * (g₁ 10 - g₂ 10)| ≤ eps⁻¹ ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos hσ0]; nlinarith [htail_g 10 le_rfl, sq_nonneg (eps⁻¹)]
    have ht2 : |exp (-σ * 10) * ∫ t in Ici 10, k1 t - k2 t| ≤ eps⁻¹ ^ 2 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) hint_diff
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [hd_eq]; exact (abs_add_le _ _).trans (by linarith [sq_nonneg (eps⁻¹)])
  obtain ⟨hg1_d, _, _, hg1d⟩ := c2_props (ODE.contDiff_jostDecay hσ0 hq1_c hq1_i)
  obtain ⟨hg2_d, _, _, hg2d⟩ := c2_props ((contDiff_ptJostDecayExpr σ).of_le (by simp))
  let y : ℝ → ℝ := fun s ↦ g₁ (10 - s) - g₂ (10 - s)
  let v : ℝ → ℝ := fun s ↦ deriv g₁ (10 - s) - deriv g₂ (10 - s)
  let φ : ℝ → ℝ := fun s ↦ y s ^ 2 + v s ^ 2
  let φ' : ℝ → ℝ := fun s ↦ 2 * y s * (-v s) + 2 * v s *
    (-((σ ^ 2 - localizedWell eps (10 - s)) * g₁ (10 - s) -
      (σ ^ 2 - ptWell (10 - s)) * g₂ (10 - s)))
  have hs_d : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ 10 - r) (-1) s := fun s ↦ by
    simpa using (hasDerivAt_id' s).const_sub 10
  have hy_d : ∀ s : ℝ, HasDerivAt y (-v s) s := fun s ↦
    (((hg1d (10 - s)).1.comp s (hs_d s)).sub ((hg2d (10 - s)).1.comp s (hs_d s))).congr_deriv
      (by dsimp [v]; ring)
  have hv_d : ∀ s : ℝ, HasDerivAt v (-((σ ^ 2 - localizedWell eps (10 - s)) * g₁ (10 - s) -
      (σ ^ 2 - ptWell (10 - s)) * g₂ (10 - s))) s := fun s ↦ by
    have ha := ((hg1d (10 - s)).2.comp s (hs_d s)).sub ((hg2d (10 - s)).2.comp s (hs_d s))
    rw [ODE.deriv_deriv_jostDecay hσ0 hq1_c hq1_i, deriv_deriv_ptJostDecayExpr] at ha
    exact ha.congr_deriv (by ring)
  have hφ_d : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    convert ((hy_d s).pow 2).add ((hv_d s).pow 2) using 1; dsimp [φ']; ring
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hφ_d s).continuousAt
  have hφ'_cont : Continuous φ' := by
    have := hg1_d.continuous; have := hg2_d.continuous; fun_prop
  have hφ_ineq : ∀ s ∈ Icc (0 : ℝ) 10, φ' s ≤ 26 * φ s + 1600 * eps⁻¹ ^ 4 := fun s hs ↦ by
    have hQ := abs_sq_sub_localizedWell_le heps hσ0.le (by linarith) (10 - s)
    have hqd : |localizedWell eps (10 - s) - ptWell (10 - s)| ≤ 20 * eps⁻¹ ^ 2 :=
      (abs_localizedWell_sub_ptWell_le heps (10 - s)).trans <| mul_le_of_le_one_right
        (by positivity) (by linarith [sq_nonneg (Real.tanh ((10 - s) / 2))])
    have hq25 : |-1 - (σ ^ 2 - localizedWell eps (10 - s))| ≤ 25 :=
      (abs_sub _ _).trans (by rw [abs_neg, abs_one]; linarith)
    have h1 : (-1 - (σ ^ 2 - localizedWell eps (10 - s))) * y s * v s ≤ 25 * (|y s| * |v s|) :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          hq25 (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
    have hf : |(localizedWell eps (10 - s) - ptWell (10 - s)) * g₂ (10 - s)| ≤ 40 * eps⁻¹ ^ 2 :=
      (abs_mul _ _).trans_le ((mul_le_mul hqd (ptJostDecayExpr_abs_le_two hσ0 hσ1
        (by linarith [hs.2] : 0 ≤ 10 - s)) (abs_nonneg _) (by positivity)).trans_eq (by ring))
    have hsq : ((localizedWell eps (10 - s) - ptWell (10 - s)) * g₂ (10 - s)) ^ 2 ≤
        1600 * eps⁻¹ ^ 4 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hf 2).trans_eq (by ring)
    rw [show φ' s = 2 * (-1 - (σ ^ 2 - localizedWell eps (10 - s))) * y s * v s +
      2 * v s * ((localizedWell eps (10 - s) - ptWell (10 - s)) * g₂ (10 - s)) by
      dsimp [φ', y, v]; ring]
    dsimp [φ]; nlinarith [sq_nonneg (|y s| - |v s|), sq_abs (y s), sq_abs (v s), sq_nonneg (y s),
      sq_nonneg (v s - (localizedWell eps (10 - s) - ptWell (10 - s)) * g₂ (10 - s))]
  have hφ0 : φ 0 ≤ 25 * eps⁻¹ ^ 4 := by
    have hy0 := pow_le_pow_left₀ (abs_nonneg _) (htail_g 10 le_rfl) 2
    have hv0 := pow_le_pow_left₀ (abs_nonneg _) hderiv10 2
    rw [sq_abs] at hy0 hv0; dsimp [φ, y, v]; rw [sub_zero]
    linarith [show (4 * eps⁻¹ ^ 2) ^ 2 + (3 * eps⁻¹ ^ 2) ^ 2 = 25 * eps⁻¹ ^ 4 by ring]
  have hgron_hyp : ∀ t ∈ Icc (0 : ℝ) 10, φ t ≤ 16025 * eps⁻¹ ^ 4 + 26 * ∫ s in 0..t, φ s :=
    fun t ht ↦ by
      have hiφ' := hφ'_cont.intervalIntegrable (μ := volume) 0 t
      have hi26 := (hφ_cont.const_mul 26).intervalIntegrable (μ := volume) 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ ↦ hφ_d s) hiφ'
      have hmono := intervalIntegral.integral_mono_on ht.1 hiφ'
        (hi26.add intervalIntegrable_const) fun s hs ↦ hφ_ineq s ⟨hs.1, hs.2.trans ht.2⟩
      rw [intervalIntegral.integral_add hi26 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul] at hmono
      nlinarith [ht.2, show (0 : ℝ) ≤ eps⁻¹ ^ 4 by positivity]
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.continuousOn
    (by norm_num : (0 : ℝ) ≤ 26) hgron_hyp (10 - X) ⟨by linarith, by linarith⟩
  have hex : exp (26 * (10 - X - 0)) ≤ exp 260 := Real.exp_le_exp.mpr (by linarith)
  have hysq : y (10 - X) ^ 2 ≤ 16025 * exp 260 * eps⁻¹ ^ 4 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      (hgron.trans ((mul_le_mul_of_nonneg_left hex (by positivity)).trans_eq (by ring)))
  have hy_abs : |g₁ X - g₂ X| ≤ Real.sqrt (16025 * exp 260) * eps⁻¹ ^ 2 := by
    rw [show g₁ X - g₂ X = y (10 - X) by dsimp [y]; ring_nf]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]; exact hysq.trans_eq (by ring)
  exact hy_abs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Integrated Wronskian identity between `ODE.jostDecay σ (localizedWell eps)` and
`ptJostDecayExpr σ` on `[0, ∞)` (`0 < eps, σ`). -/
theorem deriv_jostDecay_localizedWell_zero_mul {eps σ : ℝ} (heps : 0 < eps) (hσ : 0 < σ) :
    deriv (ODE.jostDecay σ (localizedWell eps)) 0 * ptJostDecayExpr σ 0 =
      ODE.jostDecay σ (localizedWell eps) 0 * deriv (ptJostDecayExpr σ) 0 +
        ∫ X in Ici (0 : ℝ), (localizedWell eps X - ptWell X) *
          ODE.jostDecay σ (localizedWell eps) X * ptJostDecayExpr σ X := by
  have hq1_c := (contDiff_localizedWell eps).continuous; have hq2_c := contDiff_ptWell.continuous
  have hq1_i := integrableOn_localizedWell_Ici heps; have hq2_i := integrableOn_ptWell_Ici
  let g₁ := ODE.jostDecay σ (localizedWell eps); let g₂ := ODE.jostDecay σ ptWell
  have hg₂_eq : g₂ = ptJostDecayExpr σ := jostDecay_ptWell hσ
  have hg1_c := (ODE.contDiff_jostDecay hσ hq1_c hq1_i).continuous
  have hg2_c := (ODE.contDiff_jostDecay hσ hq2_c hq2_i).continuous
  obtain ⟨_, _, _, hg1d⟩ := c2_props (ODE.contDiff_jostDecay hσ hq1_c hq1_i)
  obtain ⟨_, _, _, hg2d⟩ := c2_props (ODE.contDiff_jostDecay hσ hq2_c hq2_i)
  let W : ℝ → ℝ := fun X ↦ g₁ X * deriv g₂ X - deriv g₁ X * g₂ X
  have hW_d : ∀ X : ℝ, HasDerivAt W ((localizedWell eps X - ptWell X) * g₁ X * g₂ X) X :=
    fun X ↦ by
      have h1 := (hg1d X).1.mul (hg2d X).2; have h2 := (hg1d X).2.mul (hg2d X).1
      rw [ODE.deriv_deriv_jostDecay hσ hq1_c hq1_i] at h2
      rw [ODE.deriv_deriv_jostDecay hσ hq2_c hq2_i] at h1
      exact (h1.sub h2).congr_deriv (by ring)
  obtain ⟨h1_0, h1'_0⟩ := tendsto_jostDecay_and_deriv_atTop hσ hq1_c hq1_i
  obtain ⟨h2_0, h2'_0⟩ := tendsto_jostDecay_and_deriv_atTop hσ hq2_c hq2_i
  let b₁ := bcfOfTendsto (X := 0) hg1_c h1_0; let b₂ := bcfOfTendsto (X := 0) hg2_c h2_0
  have hint : IntegrableOn (fun X ↦ (localizedWell eps X - ptWell X) * g₁ X * g₂ X) (Ioi 0) := by
    refine (intOn_Ici_of_le (((hq1_c.sub hq2_c).mul hg1_c).mul hg2_c)
      ((hq1_i.abs.add hq2_i.abs).const_mul (‖b₁‖ * ‖b₂‖)) fun t ht ↦ ?_).mono_set
      Ioi_subset_Ici_self
    dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul (abs_sub _ _) (b₁.norm_coe_le_norm ⟨t, ht⟩) (abs_nonneg _)
      (by positivity)) (b₂.norm_coe_le_norm ⟨t, ht⟩) (abs_nonneg _) (by positivity)).trans_eq
      (by dsimp; ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun X (_ : X ∈ Ici (0 : ℝ)) ↦ hW_d X) hint
    (by simpa [W] using (h1_0.mul h2'_0).sub (h1'_0.mul h2_0))
  dsimp only [g₁] at hftc; rw [hg₂_eq] at hftc
  rw [integral_Ici_eq_integral_Ioi, hftc]; dsimp [W]; rw [hg₂_eq]; linarith

private lemma abs_ptJostDecayExpr_sub_ptThresholdRes_le {σ X : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1 / 4) (hX : 0 ≤ X) :
    |ptJostDecayExpr σ X - ptThresholdRes X| ≤ σ * (6 + X) := by
  set t := Real.tanh (X / 2)
  have ht0 : 0 ≤ t := by
    rw [show t = Real.sinh (X / 2) / Real.cosh (X / 2) from Real.tanh_eq_sinh_div_cosh _]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le
  have ht1 : t ≤ 1 := (abs_le.mp (abs_tanh_le_one (X / 2))).2
  set P := (3 * t ^ 2 + 6 * σ * t + 4 * σ ^ 2 - 1) / ((2 * σ + 1) * (2 * σ + 2))
  have hden : (2 : ℝ) ≤ (2 * σ + 1) * (2 * σ + 2) := by nlinarith
  have hP_eq : P - ptThresholdRes X =
      3 * σ * (1 + 2 * t - 3 * t ^ 2 + 2 * σ * (1 - t ^ 2)) / ((2 * σ + 1) * (2 * σ + 2)) := by
    rw [ptThresholdRes_apply]; dsimp [P, t]
    field_simp [(by positivity : (2 * σ + 1) * (2 * σ + 2) ≠ 0)]; ring
  have hnum : |1 + 2 * t - 3 * t ^ 2 + 2 * σ * (1 - t ^ 2)| ≤ 7 / 2 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
  have hP_bd : |P - ptThresholdRes X| ≤ 6 * σ := by
    rw [hP_eq, abs_div, abs_of_pos (by positivity : 0 < (2 * σ + 1) * (2 * σ + 2)),
      abs_mul, abs_of_pos (by positivity : 0 < 3 * σ)]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
      (by norm_num) hden).trans (by linarith)
  have hexp0 : 0 ≤ 1 - exp (-σ * X) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hexp1 : 1 - exp (-σ * X) ≤ σ * X := by linarith [Real.add_one_le_exp (-σ * X)]
  rw [show ptJostDecayExpr σ X - ptThresholdRes X =
    exp (-σ * X) * (P - ptThresholdRes X) + (exp (-σ * X) - 1) * ptThresholdRes X by
    rw [ptJostDecayExpr_apply]; dsimp [P, t]; ring]
  have h1 : |exp (-σ * X) * (P - ptThresholdRes X)| ≤ 6 * σ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (by linarith) hP_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 : |(exp (-σ * X) - 1) * ptThresholdRes X| ≤ σ * X := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg hexp0]
    exact (mul_le_mul hexp1 (abs_ptThresholdRes_le_one X) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  exact (abs_add_le _ _).trans (by linarith)

private lemma largeEps_sigma_props {eps σ : ℝ} (heps : 3 ≤ eps)
    (hσ_lo : 2 / (5 * eps ^ 2) ≤ σ) (hσ_hi : σ ≤ 6 / (5 * eps ^ 2)) :
    let d := eps⁻¹ ^ 2
    d = 1 / eps ^ 2 ∧ 0 < d ∧ d ≤ 1 / 9 ∧
      2 / 5 * d ≤ σ ∧ σ ≤ 6 / 5 * d ∧ 0 < σ ∧ σ ≤ 1 / 4 := by
  intro d; have hd_eq : d = 1 / eps ^ 2 := by dsimp [d]; rw [inv_pow, one_div]
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hd_le := inv_sq_le_one_ninth heps
  have h1 : 2 / 5 * d ≤ σ := by linarith [show 2 / (5 * eps ^ 2) = 2 / 5 * d by rw [hd_eq]; ring]
  have h2 : σ ≤ 6 / 5 * d := by linarith [show 6 / (5 * eps ^ 2) = 6 / 5 * d by rw [hd_eq]; ring]
  exact ⟨hd_eq, hd_pos, hd_le, h1, h2, by linarith, by linarith⟩

private lemma abs_integral_perturbation_sub_le {C₀ eps σ : ℝ} (hC₀ : 0 < C₀) (heps : 3 ≤ eps)
    (hσ_lo : 2 / (5 * eps ^ 2) ≤ σ) (hσ_hi : σ ≤ 6 / (5 * eps ^ 2))
    (hdiff : ∀ X ≥ (0 : ℝ), |ODE.jostDecay σ (localizedWell eps) X - ptJostDecayExpr σ X| ≤
      C₀ * eps⁻¹ ^ 2) :
    |(∫ X in Ici (0 : ℝ), (localizedWell eps X - ptWell X) *
        ODE.jostDecay σ (localizedWell eps) X * ptJostDecayExpr σ X) - 4 / (5 * eps ^ 2)| ≤
      7 * (120 * (2 + C₀) + 36 * C₀ + 65) * eps⁻¹ ^ 4 := by
  obtain ⟨heps1, heps0⟩ : 1 ≤ eps ∧ 0 < eps := ⟨by linarith, by linarith⟩
  set d := eps⁻¹ ^ 2
  obtain ⟨hd_eq, hd_pos, hd_le, _, hσ_hi', hσ0, hσ1⟩ := largeEps_sigma_props heps hσ_lo hσ_hi
  let g₁ := ODE.jostDecay σ (localizedWell eps); let g₂ := ptJostDecayExpr σ
  have hg1_c : Continuous g₁ := (ODE.contDiff_jostDecay hσ0
    (contDiff_localizedWell eps).continuous (integrableOn_localizedWell_Ici heps0)).continuous
  have hg2_c : Continuous g₂ := (contDiff_ptJostDecayExpr σ).continuous
  have hg1_bd : ∀ X ≥ (0 : ℝ), |g₁ X| ≤ 2 + C₀ := fun X hX ↦ by
    have := abs_sub_abs_le_abs_sub (g₁ X) (g₂ X)
    nlinarith [hdiff X hX, ptJostDecayExpr_abs_le_two hσ0 hσ1 hX, hC₀, hd_le]
  let M : ℝ := 120 * (2 + C₀) + 36 * C₀ + 65
  let F : ℝ → ℝ := fun X ↦ (localizedWell eps X - ptWell X) * g₁ X * g₂ X -
    (-d * largeEpsW1 X) * ptThresholdRes X ^ 2
  have hF_bd : ∀ X ≥ (0 : ℝ), |F X| ≤ M * d ^ 2 * ((6 + X) * exp (-X)) := fun X hX ↦ by
    have hs_exp := one_sub_tanh_half_sq_le_exp hX
    have hs_sq : (1 - Real.tanh (X / 2) ^ 2) ^ 2 ≤ 1 - Real.tanh (X / 2) ^ 2 := by
      have := one_sub_tanh_sq_pos (X / 2); nlinarith [sq_nonneg (Real.tanh (X / 2))]
    have hu_diff : |localizedWell eps X - ptWell X - (-d * largeEpsW1 X)| ≤
        60 * d ^ 2 * exp (-X) := by
      rw [show localizedWell eps X - ptWell X - (-d * largeEpsW1 X) =
        localizedWell eps X - (ptWell X - eps⁻¹ ^ 2 * largeEpsW1 X) by dsimp [d]; ring]
      exact (((abs_localizedWell_sub_ptWell_add_le heps1 X).trans (mul_le_mul_of_nonneg_left
        hs_sq (by positivity))).trans (mul_le_mul_of_nonneg_left hs_exp
          (by positivity))).trans_eq (by dsimp [d]; ring)
    have hu0 : |-d * largeEpsW1 X| ≤ 18 * d * exp (-X) := by
      rw [abs_mul, abs_neg, abs_of_pos hd_pos]; nlinarith [abs_largeEpsW1_le X, hs_exp]
    have hgg : |g₁ X * g₂ X| ≤ (2 + C₀) * 2 := (abs_mul _ _).trans_le
      (mul_le_mul (hg1_bd X hX) (ptJostDecayExpr_abs_le_two hσ0 hσ1 hX)
        (abs_nonneg _) (by positivity))
    have hbr : |(g₁ X - g₂ X) * g₂ X + (g₂ X + ptThresholdRes X) * (g₂ X - ptThresholdRes X)| ≤
        2 * C₀ * d + 18 / 5 * d * (6 + X) := by
      have h1 : |(g₁ X - g₂ X) * g₂ X| ≤ 2 * C₀ * d := (abs_mul _ _).trans_le
        ((mul_le_mul (hdiff X hX) (ptJostDecayExpr_abs_le_two hσ0 hσ1 hX) (abs_nonneg _)
          (by positivity)).trans_eq (by ring))
      have hsum : |g₂ X + ptThresholdRes X| ≤ 3 := (abs_add_le _ _).trans
        (by linarith [ptJostDecayExpr_abs_le_two hσ0 hσ1 hX, abs_ptThresholdRes_le_one X])
      have h2 : |(g₂ X + ptThresholdRes X) * (g₂ X - ptThresholdRes X)| ≤ 18 / 5 * d * (6 + X) :=
        (abs_mul _ _).trans_le ((mul_le_mul hsum ((abs_ptJostDecayExpr_sub_ptThresholdRes_le hσ0
          hσ1 hX).trans (mul_le_mul_of_nonneg_right hσ_hi' (by linarith)))
          (abs_nonneg _) zero_le_three).trans_eq (by ring))
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hex_le : exp (-X) ≤ (6 + X) * exp (-X) := by nlinarith [Real.exp_pos (-X)]
    rw [show F X = (localizedWell eps X - ptWell X - (-d * largeEpsW1 X)) * (g₁ X * g₂ X) +
      (-d * largeEpsW1 X) * ((g₁ X - g₂ X) * g₂ X +
        (g₂ X + ptThresholdRes X) * (g₂ X - ptThresholdRes X)) by dsimp [F]; ring]
    have hF1 := (abs_mul _ _).trans_le (mul_le_mul hu_diff hgg (abs_nonneg _) (by positivity))
    have hF2 := (abs_mul _ _).trans_le (mul_le_mul hu0 hbr (abs_nonneg _) (by positivity))
    have := mul_le_mul_of_nonneg_left hex_le
      (by positivity : 0 ≤ (120 * (2 + C₀) + 36 * C₀) * d ^ 2)
    have h6X : 0 ≤ 6 + X := by linarith
    exact (abs_add_le _ _).trans (by
      dsimp [M]; nlinarith [sq_nonneg d, mul_nonneg h6X (Real.exp_pos (-X)).le])
  have hi_I : IntegrableOn (fun X ↦ (localizedWell eps X - ptWell X) * g₁ X * g₂ X) (Ici 0) :=
    intOn_Ici_of_le (((contDiff_localizedWell eps).continuous.sub
      contDiff_ptWell.continuous).mul hg1_c |>.mul hg2_c)
      ((integrableOn_exp_neg_Ici 0).1.const_mul (80 * d * (2 + C₀) * 2)) fun X hX ↦ by
        rw [abs_mul, abs_mul]
        have h1 : |localizedWell eps X - ptWell X| ≤ 80 * d * exp (-X) := by
          simpa [d] using abs_localizedWell_sub_ptWell_exp_le heps1 hX
        exact (mul_le_mul (mul_le_mul h1 (hg1_bd X hX) (abs_nonneg _) (by positivity))
          (ptJostDecayExpr_abs_le_two hσ0 hσ1 hX) (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
  have hi_0 : IntegrableOn (fun X ↦ (-d * largeEpsW1 X) * ptThresholdRes X ^ 2) (Ici 0) := by
    simpa only [mul_assoc] using
      (integrable_largeEpsW1_mul_ptThresholdRes_sq.const_mul (-d)).integrableOn
  have hI0_val : ∫ X in Ici (0 : ℝ), (-d * largeEpsW1 X) * ptThresholdRes X ^ 2 = 4 / 5 * d := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_Ici_largeEpsW1_mul_ptThresholdRes_sq]; ring
  have h6 := integrableOn_add_mul_exp_neg_Ici 6 0 le_rfl (by norm_num)
  have hmono : ∫ X in Ici (0 : ℝ), |F X| ≤
      M * d ^ 2 * ∫ X in Ici (0 : ℝ), (6 + X) * exp (-X) := by
    rw [← integral_const_mul]; refine integral_mono_ae (hi_I.sub hi_0).abs
      (h6.1.const_mul (M * d ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with X hX; exact hF_bd X hX
  have hF_bd_int : |∫ X in Ici (0 : ℝ), F X| ≤ 7 * M * d ^ 2 :=
    abs_integral_le_integral_abs.trans (hmono.trans (by simp [h6.2]; ring_nf; rfl))
  rw [show 4 / (5 * eps ^ 2) = 4 / 5 * d by dsimp [d]; rw [hd_eq]; ring,
    ← hI0_val, ← integral_sub hi_I hi_0]
  exact hF_bd_int.trans_eq (by dsimp [M, d]; ring)

/-- Asymptotic derivative formula `g_ε'(0) = 2 σ - 8 / (5 ε²) + O(ε⁻⁴)` for
`σ ∈ [2/(5ε²), 6/(5ε²)]` and `ε ≥ ε₀`. -/
theorem abs_deriv_jostDecay_localizedWell_zero_sub_le :
    ∃ C₁ > (0 : ℝ), ∃ ε₀ ≥ (1 : ℝ), ∀ {eps σ : ℝ}, ε₀ ≤ eps →
      σ ∈ Icc (2 / (5 * eps ^ 2)) (6 / (5 * eps ^ 2)) →
        |deriv (ODE.jostDecay σ (localizedWell eps)) 0 - (2 * σ - 8 / (5 * eps ^ 2))| ≤
          C₁ * eps⁻¹ ^ 4 := by
  obtain ⟨C₀, hC₀, hdiff⟩ := abs_jostDecay_localizedWell_sub_ptJostDecayExpr_le
  let M : ℝ := 120 * (2 + C₀) + 36 * C₀ + 65
  refine ⟨5 * (3 * C₀ + 9 + 7 * M), by positivity, 3, by norm_num, fun {eps σ} heps hσ ↦ ?_⟩
  obtain ⟨heps1, heps0⟩ : 1 ≤ eps ∧ 0 < eps := ⟨by linarith, by linarith⟩
  set d := eps⁻¹ ^ 2
  obtain ⟨hd_eq, hd_pos, hd_le, _, hσ_hi, hσ0, hσ1⟩ := largeEps_sigma_props heps hσ.1 hσ.2
  let g₁ := ODE.jostDecay σ (localizedWell eps); let g₂ := ptJostDecayExpr σ
  have hg2_0_eq : g₂ 0 = (2 * σ - 1) / (2 * σ + 2) := ptJostDecay_zero hσ0
  have hg2_0_le : g₂ 0 ≤ -1 / 5 := by
    rw [hg2_0_eq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hg2_0_abs_le : |g₂ 0| ≤ 1 / 2 := abs_le.mpr
    ⟨by rw [hg2_0_eq, le_div_iff₀ (by positivity : 0 < 2 * σ + 2)]; linarith, by linarith⟩
  have hg2_0_add : |g₂ 0 + 1 / 2| ≤ 2 * d := by
    rw [show g₂ 0 + 1 / 2 = 3 * σ / (2 * σ + 2) by
      rw [hg2_0_eq]; field_simp [show (2 * σ + 2 : ℝ) ≠ 0 by positivity]; ring, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hσ0,
      abs_of_pos (by positivity : 0 < 2 * σ + 2), div_le_iff₀ (by positivity : 0 < 2 * σ + 2)]
    nlinarith
  have hg2'_0_bd : 0 ≤ deriv g₂ 0 ∧ deriv g₂ 0 ≤ 3 * d := by
    rw [deriv_ptJostDecay_zero hσ0]; exact ⟨div_nonneg (mul_nonneg (by positivity) (by linarith))
      (by positivity), (div_le_iff₀ (by positivity : 0 < 2 * σ + 1)).mpr (by nlinarith)⟩
  have hg2'_0_sub : |deriv g₂ 0 - 2 * σ| ≤ 9 * d ^ 2 := by
    rw [show deriv g₂ 0 - 2 * σ = -(6 * σ ^ 2 / (2 * σ + 1)) by
      rw [deriv_ptJostDecay_zero hσ0]; field_simp [show (2 * σ + 1 : ℝ) ≠ 0 by positivity]; ring,
      abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * σ + 1),
      div_le_iff₀ (by positivity : 0 < 2 * σ + 1), abs_of_nonneg (by positivity : 0 ≤ 6 * σ ^ 2)]
    have hsq := pow_le_pow_left₀ hσ0.le hσ_hi 2; nlinarith
  have hg1_0_sub : |g₁ 0 - g₂ 0| ≤ C₀ * d := hdiff heps1 ⟨hσ0, hσ1⟩ 0 le_rfl
  have hI_bd : |(∫ X in Ici (0 : ℝ), (localizedWell eps X - ptWell X) * g₁ X * g₂ X) -
      4 / (5 * eps ^ 2)| ≤ 7 * M * d ^ 2 := by
    simpa only [show eps⁻¹ ^ 4 = d ^ 2 by dsimp [d]; ring] using
      abs_integral_perturbation_sub_le hC₀ heps hσ.1 hσ.2 (hdiff heps1 ⟨hσ0, hσ1⟩)
  have hwr := deriv_jostDecay_localizedWell_zero_mul heps0 hσ0
  have hmul_eq : g₂ 0 * (deriv g₁ 0 - (2 * σ - 8 / (5 * eps ^ 2))) =
      (g₁ 0 - g₂ 0) * deriv g₂ 0 + g₂ 0 * (deriv g₂ 0 - 2 * σ) +
        ((∫ X in Ici (0 : ℝ), (localizedWell eps X - ptWell X) * g₁ X * g₂ X) -
          4 / (5 * eps ^ 2)) + (g₂ 0 + 1 / 2) * (8 / 5 * d) := by
    rw [show 8 / (5 * eps ^ 2) = 8 / 5 * d by dsimp [d]; rw [hd_eq]; ring,
      show 4 / (5 * eps ^ 2) = 4 / 5 * d by dsimp [d]; rw [hd_eq]; ring]
    dsimp [g₁, g₂] at hwr ⊢; linarith [hwr]
  have ht1 : |(g₁ 0 - g₂ 0) * deriv g₂ 0| ≤ 3 * C₀ * d ^ 2 := by
    rw [abs_mul, abs_of_nonneg hg2'_0_bd.1]
    nlinarith [hg1_0_sub, hg2'_0_bd.2, abs_nonneg (g₁ 0 - g₂ 0), hg2'_0_bd.1]
  have ht2 : |g₂ 0 * (deriv g₂ 0 - 2 * σ)| ≤ 5 * d ^ 2 := by
    rw [abs_mul]; nlinarith [hg2_0_abs_le, hg2'_0_sub, sq_nonneg d,
      abs_nonneg (g₂ 0), abs_nonneg (deriv g₂ 0 - 2 * σ)]
  have ht4 : |(g₂ 0 + 1 / 2) * (8 / 5 * d)| ≤ 4 * d ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 8 / 5 * d)]; nlinarith [hg2_0_add, sq_nonneg d]
  have htot : |g₂ 0 * (deriv g₁ 0 - (2 * σ - 8 / (5 * eps ^ 2)))| ≤
      (3 * C₀ + 9 + 7 * M) * d ^ 2 := by
    rw [hmul_eq]; exact (abs_add_le _ _).trans <| add_le_add ((abs_add_le _ _).trans <|
      add_le_add ((abs_add_le _ _).trans <| add_le_add ht1 ht2) hI_bd) ht4 |>.trans_eq (by ring)
  rw [abs_mul] at htot
  have hdiv : 1 / 5 * |deriv g₁ 0 - (2 * σ - 8 / (5 * eps ^ 2))| ≤ (3 * C₀ + 9 + 7 * M) * d ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (g₂ 0)]) (abs_nonneg _)).trans htot
  rw [show eps⁻¹ ^ 4 = d ^ 2 by dsimp [d]; ring]; linarith only [hdiv]

private lemma jostDecay_even_of_deriv_zero {eps σ : ℝ} (heps : 1 ≤ eps) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hd0 : deriv (ODE.jostDecay σ (localizedWell eps)) 0 = 0) (X : ℝ) :
    ODE.jostDecay σ (localizedWell eps) (-X) = ODE.jostDecay σ (localizedWell eps) X := by
  let f := ODE.jostDecay σ (localizedWell eps)
  have hq_c := (contDiff_localizedWell eps).continuous
  have hq_i := integrableOn_localizedWell_Ici (by linarith : 0 < eps)
  obtain ⟨_, _, _, hfd⟩ := c2_props (ODE.contDiff_jostDecay hσ0 hq_c hq_i)
  let w : ℝ → ℝ × ℝ := fun s ↦ (f s - f (-s), deriv f s + deriv f (-s))
  let w' : ℝ → ℝ × ℝ := fun s ↦ ((w s).2, (σ ^ 2 - localizedWell eps s) * (w s).1)
  have hw_d : ∀ s, HasDerivAt w (w' s) s := fun s ↦ by
    have hn : HasDerivAt (fun r : ℝ ↦ -r) (-1) s := (hasDerivAt_id' s).neg
    have h1 : HasDerivAt (fun r ↦ f r - f (-r)) ((w s).2) s :=
      ((hfd s).1.sub ((hfd (-s)).1.comp s hn)).congr_deriv (by dsimp [w]; ring)
    have h2 : HasDerivAt (fun r ↦ deriv f r + deriv f (-r))
        ((σ ^ 2 - localizedWell eps s) * (w s).1) s := by
      have hd := (hfd s).2.add ((hfd (-s)).2.comp s hn)
      rw [ODE.deriv_deriv_jostDecay hσ0 hq_c hq_i,
        ODE.deriv_deriv_jostDecay hσ0 hq_c hq_i, localizedWell_neg] at hd
      exact hd.congr_deriv (by dsimp [w]; ring)
    exact h1.prodMk h2
  have hw_bd : ∀ s, ‖w' s‖ ≤ 24 * ‖w s‖ := fun s ↦ by
    have hQ := abs_sq_sub_localizedWell_le heps hσ0.le hσ1.le s
    have hnorm : 0 ≤ ‖w s‖ := norm_nonneg (w s)
    simp_rw [Prod.norm_def] at hnorm ⊢
    refine max_le ((le_max_right ‖(w s).1‖ ‖(w s).2‖).trans (by linarith)) ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hQ (by rw [← Real.norm_eq_abs]; exact le_max_left _ _)
      (abs_nonneg _) (by positivity)
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (a := -|X|) (b := |X|) (c := 0) (fun s _ ↦ (hw_d s).hasDerivWithinAt)
    (fun s _ ↦ hw_bd s) ⟨by linarith [abs_nonneg X], abs_nonneg X⟩
    (by simp [w, show deriv f 0 = 0 from hd0]) X ⟨neg_abs_le X, le_abs_self X⟩
  have hfst : f X - f (-X) = 0 := congrArg Prod.fst hzero; linarith

/-- Main shallow even bound-state existence and asymptotic scaling theorem (`eq:shallow`):
for all sufficiently large `ε ≥ ε₀`, there exists an even `C²` `L²(ℝ)` bound state of
`fluctOp lam v eps` with binding exponent `σ₂ = 4 / (5 ε²) + O(ε⁻⁴)` and threshold binding energy
`1 - ω₂ / m = 8 / (25 ε⁴) + O(ε⁻⁶)`. -/
theorem exists_shallow_even_bound_state_asymptotics :
    ∃ C > (0 : ℝ), ∃ ε₀ ≥ (1 : ℝ), ∀ {eps : ℝ}, ε₀ ≤ eps →
      ∃ σ₂ ∈ Ioo (0 : ℝ) 1,
        |σ₂ - 4 / (5 * eps ^ 2)| ≤ C * eps⁻¹ ^ 4 ∧
        |(1 - Real.sqrt (1 - σ₂ ^ 2)) - 8 / (25 * eps ^ 4)| ≤ C * eps⁻¹ ^ 6 ∧
        ∀ {lam v : ℝ}, 0 < lam → 0 < v →
          ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ MemLp g 2 volume ∧ (∀ x, g (-x) = g x) ∧
            g 0 ≠ 0 ∧ ∀ x, fluctOp lam v eps g x =
              (vacuumMass lam v * Real.sqrt (1 - σ₂ ^ 2)) ^ 2 * g x := by
  obtain ⟨C₀, hC₀, hdiff⟩ := abs_jostDecay_localizedWell_sub_ptJostDecayExpr_le
  obtain ⟨C₁, hC₁, ε₁, hε₁, hder⟩ := abs_deriv_jostDecay_localizedWell_zero_sub_le
  refine ⟨2 + C₁ / 2, by positivity,
    max ε₁ (max 3 (max (Real.sqrt (3 * C₁)) (Real.sqrt (10 * C₀)))),
    le_trans (by norm_num) (le_trans (le_max_left 3 _) (le_max_right ε₁ _)),
    fun {eps} heps ↦ ?_⟩
  have hε₁_le : ε₁ ≤ eps := (le_max_left _ _).trans heps
  have hr := (le_max_right ε₁ _).trans heps
  have h3_le : (3 : ℝ) ≤ eps := (le_max_left 3 _).trans hr
  have hC1_le : Real.sqrt (3 * C₁) ≤ eps := ((le_max_left _ _).trans (le_max_right 3 _)).trans hr
  have hC0_le : Real.sqrt (10 * C₀) ≤ eps :=
    ((le_max_right _ _).trans (le_max_right 3 _)).trans hr
  have heps0 : 0 < eps := by linarith only [h3_le]
  set d := eps⁻¹ ^ 2
  have hd_eq : d = 1 / eps ^ 2 := by dsimp [d]; rw [inv_pow, one_div]
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hd_le : d ≤ 1 / 9 := inv_sq_le_one_ninth h3_le
  have hC1_d : C₁ * d ≤ 1 / 3 := by
    have hsq := (Real.sqrt_le_left heps0.le).mp hC1_le
    rw [hd_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hC0_d : C₀ * d ≤ 1 / 10 := by
    have hsq := (Real.sqrt_le_left heps0.le).mp hC0_le
    rw [hd_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set a := 2 / (5 * eps ^ 2); set b := 6 / (5 * eps ^ 2)
  have hab : a < b := by
    dsimp [a, b]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [heps0]
  have hb_eq : b = 6 / 5 * d := by dsimp [b]; rw [hd_eq]; ring
  let F : ℝ → ℝ := fun σ ↦ deriv (ODE.jostDecay σ (localizedWell eps)) 0
  have hC1_d2 : C₁ * eps⁻¹ ^ 4 ≤ 1 / 3 * d := by
    rw [show eps⁻¹ ^ 4 = d ^ 2 by dsimp [d]; ring]
    exact (mul_le_mul_of_nonneg_right hC1_d hd_pos.le).trans_eq' (by ring)
  have hFa : F a ≤ 0 := by
    have h1 := (abs_le.mp (hder hε₁_le (left_mem_Icc.mpr hab.le))).2
    rw [show 2 * a - 8 / (5 * eps ^ 2) = -(4 / 5 * d) by dsimp [a]; rw [hd_eq]; ring] at h1
    change F a - -(4 / 5 * d) ≤ C₁ * eps⁻¹ ^ 4 at h1; linarith only [h1, hC1_d2, hd_pos]
  have hFb : 0 ≤ F b := by
    have h1 := (abs_le.mp (hder hε₁_le (right_mem_Icc.mpr hab.le))).1
    rw [show 2 * b - 8 / (5 * eps ^ 2) = 4 / 5 * d by rw [hb_eq, hd_eq]; ring] at h1
    change -(C₁ * eps⁻¹ ^ 4) ≤ F b - 4 / 5 * d at h1; linarith only [h1, hC1_d2, hd_pos]
  have hq_c := (contDiff_localizedWell eps).continuous
  have hq_i := integrableOn_localizedWell_Ici heps0
  have hF_cont : ContinuousOn F (Icc a b) := fun σ hσ ↦ (ODE.continuousAt_deriv_jostDecay_left
    ((by positivity : 0 < a).trans_le hσ.1) hq_c hq_i 0).continuousWithinAt
  obtain ⟨σ₂, hσ₂_icc, hσ₂_zero⟩ := intermediate_value_Icc hab.le hF_cont ⟨hFa, hFb⟩
  have hσ₂_mem : σ₂ ∈ Ioo (0 : ℝ) 1 := ⟨(by positivity : 0 < a).trans_le hσ₂_icc.1,
    hσ₂_icc.2.trans_lt (by linarith only [hb_eq, hd_le])⟩
  have hσ₂_diff : |σ₂ - 4 / (5 * eps ^ 2)| ≤ C₁ / 2 * d ^ 2 := by
    have hbd := hder hε₁_le hσ₂_icc
    change |F σ₂ - (2 * σ₂ - 8 / (5 * eps ^ 2))| ≤ C₁ * eps⁻¹ ^ 4 at hbd
    rw [hσ₂_zero, zero_sub, abs_neg,
      show 2 * σ₂ - 8 / (5 * eps ^ 2) = 2 * (σ₂ - 4 / (5 * eps ^ 2)) by ring,
      abs_mul, abs_two, show eps⁻¹ ^ 4 = d ^ 2 by dsimp [d]; ring] at hbd; linarith only [hbd]
  have hσ₂_rate : |σ₂ - 4 / (5 * eps ^ 2)| ≤ (2 + C₁ / 2) * eps⁻¹ ^ 4 :=
    hσ₂_diff.trans (by rw [show eps⁻¹ ^ 4 = d ^ 2 by dsimp [d]; ring]; nlinarith [sq_nonneg d])
  have hω_rate : |(1 - Real.sqrt (1 - σ₂ ^ 2)) - 8 / (25 * eps ^ 4)| ≤
      (2 + C₁ / 2) * eps⁻¹ ^ 6 := by
    set r := Real.sqrt (1 - σ₂ ^ 2)
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by nlinarith [hσ₂_mem.1, hσ₂_mem.2])
    have hr2 : r ^ 2 = 1 - σ₂ ^ 2 := Real.sq_sqrt (by nlinarith [hσ₂_mem.1, hσ₂_mem.2])
    have hid2 : 1 - r - σ₂ ^ 2 / 2 = σ₂ ^ 4 / (2 * (1 + r) ^ 2) := by
      field_simp [show (1 + r : ℝ) ≠ 0 by linarith only [hr0]]
      rw [show σ₂ ^ 4 = (σ₂ ^ 2) ^ 2 by ring, show σ₂ ^ 2 = 1 - r ^ 2 by linarith only [hr2]]
      ring
    have hsplit : (1 - r) - 8 / (25 * eps ^ 4) = σ₂ ^ 4 / (2 * (1 + r) ^ 2) +
        1 / 2 * (σ₂ - 4 / (5 * eps ^ 2)) * (σ₂ + 4 / (5 * eps ^ 2)) := by rw [← hid2]; ring
    have hσ_hi2 : σ₂ ≤ 6 / 5 * d := by linarith only [hσ₂_icc.2, hb_eq]
    have ht1 : |σ₂ ^ 4 / (2 * (1 + r) ^ 2)| ≤ d ^ 3 := by
      rw [abs_of_nonneg (div_nonneg (pow_nonneg hσ₂_mem.1.le 4) (by positivity))]
      have := pow_le_pow_left₀ hσ₂_mem.1.le hσ_hi2 4
      exact (div_le_self (pow_nonneg hσ₂_mem.1.le 4) (by nlinarith [hr0])).trans
        (by nlinarith [pow_pos hd_pos 3])
    have ht2 : |1 / 2 * (σ₂ - 4 / (5 * eps ^ 2)) * (σ₂ + 4 / (5 * eps ^ 2))| ≤
        (C₁ / 2) * d ^ 3 := by
      have hσ_sum : |σ₂ + 4 / (5 * eps ^ 2)| ≤ 2 * d := by
        rw [show 4 / (5 * eps ^ 2) = 4 / 5 * d by rw [hd_eq]; ring,
          abs_of_pos (by linarith only [hσ₂_mem.1, hd_pos])]; linarith only [hσ_hi2]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hσ₂_diff (by norm_num)) hσ_sum
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hsplit, show eps⁻¹ ^ 6 = d ^ 3 by dsimp [d]; ring]
    exact (abs_add_le _ _).trans (by linarith only [ht1, ht2, pow_pos hd_pos 3])
  refine ⟨σ₂, hσ₂_mem, hσ₂_rate, hω_rate, fun {lam v} hlam hv ↦ ?_⟩
  let f := ODE.jostDecay σ₂ (localizedWell eps)
  have hf_even : ∀ X, f (-X) = f X :=
    jostDecay_even_of_deriv_zero (by linarith only [h3_le]) hσ₂_mem.1 hσ₂_mem.2 hσ₂_zero
  have hf0_ne : f 0 ≠ 0 := by
    have hbd := hdiff (eps := eps) (σ := σ₂) (by linarith only [h3_le])
      ⟨hσ₂_mem.1, by linarith only [hσ₂_icc.2, hb_eq, hd_le]⟩ 0 le_rfl
    have hpt : ptJostDecayExpr σ₂ 0 ≤ -1 / 5 := by
      rw [ptJostDecay_zero hσ₂_mem.1,
        div_le_div_iff₀ (by linarith only [hσ₂_mem.1]) (by norm_num)]
      linarith only [hσ₂_icc.2, hb_eq, hd_le]
    linarith only [(abs_le.mp hbd).2, hpt, hC0_d]
  let m := vacuumMass lam v; have hm : 0 < m := vacuumMass_pos hlam hv
  let g : ℝ → ℝ := fun x ↦ f (m * x)
  have hg_c2 : ContDiff ℝ 2 g :=
    (ODE.contDiff_jostDecay hσ₂_mem.1 hq_c hq_i).comp (contDiff_const.mul contDiff_id)
  have hsq_int : Integrable (fun X ↦ f X ^ 2) := integrable_of_even_Ioi
    (fun X ↦ by rw [hf_even X]) ((ODE.integrableOn_sq_jostDecay hσ₂_mem.1 hq_c hq_i).mono_set
      Ioi_subset_Ici_self)
  refine ⟨g, hg_c2, (memLp_two_iff_integrable_sq hg_c2.continuous.aestronglyMeasurable).mpr
      (hsq_int.comp_mul_left' hm.ne'), fun x ↦ by dsimp [g]; rw [mul_neg, hf_even],
    by dsimp [g]; rw [mul_zero]; exact hf0_ne, fun x ↦ ?_⟩
  dsimp only [g, m]
  rw [fluctOp_comp_vacuumMass hlam.le hv.ne', dimlessFluctOp_apply,
    ODE.deriv_deriv_jostDecay hσ₂_mem.1 hq_c hq_i, hessianPotential_def, mul_pow,
    Real.sq_sqrt (by nlinarith [hσ₂_mem.1, hσ₂_mem.2])]; ring

end ShallowBoundState

end Papers.arxiv_2609_27178
