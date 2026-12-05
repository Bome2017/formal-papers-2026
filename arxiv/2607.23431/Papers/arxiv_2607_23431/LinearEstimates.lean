module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.LinearSemigroup

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Duhamel Integral Operator and Linear Damped BBM Estimates

Formalization of the Duhamel integral operator, universal $Y_{\tau,T}$ space-time bounds, and
linear mild-solution estimates for the damped Benjamin–Bona–Mahony equation on the unit torus
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (Section 3: repaired Lemma 3.2, Remark 3.4, and Lemma 3.6)
under standard Lean axioms.

## Main declarations

* `duhamelInt`, `duhamelInt_continuousOn`, `duhamelInt_isReal`, `norm_duhamelInt_le`,
  `l2NormIcc_duhamelInt_le`, `yNorm_duhamelInt_le`, `yNorm_semigroup_le`,
  `duhamelInt_hasDerivAt`, `duhamelInt_split`.
* `linearMildSol`, `linearMildSolDeriv`, `linearMildSol_continuousOn`,
  `linearMildSol_hasDerivAt`, `linearMildSol_split`, `linearMildSol_isReal`,
  `lemma3_2_linear_est`, `lemma3_2_linear_est_yNorm`, `remark3_4_pointwise`,
  `remark3_4_linfty_pointwise`, `remark3_4_linfty`, `lemma3_6_shifted_linear_est`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology
open scoped NNReal

/-! ### Duhamel integral operator and universal space-time $Y_{\tau,T}$ bounds -/

section DuhamelIntegral

private theorem integral_exp_neg_sub_le {c a b : ℝ} (hc : 0 < c) :
    ∫ s in a..b, Real.exp (-c * (b - s)) ≤ 1 / c := by
  have hrew : (fun s : ℝ ↦ Real.exp (-c * (b - s))) =
      fun s : ℝ ↦ Real.exp (-c * b) * Real.exp (c * s) := by
    funext s; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul hc.ne', mul_div_assoc',
    mul_sub, ← Real.exp_add, ← Real.exp_add, show -c * b + c * b = 0 by ring, Real.exp_zero,
    show -c * b + c * a = -c * (b - a) by ring]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-c * (b - a))]) hc.le

private theorem integral_exp_neg_right_le {c a b : ℝ} (hc : 0 < c) :
    ∫ t in a..b, Real.exp (-c * (t - a)) ≤ 1 / c := by
  have hrew : (fun t : ℝ ↦ Real.exp (-c * (t - a))) =
      fun t : ℝ ↦ Real.exp (c * a) * Real.exp ((-c) * t) := by
    funext t; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul (neg_ne_zero.2 hc.ne'),
    mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add, show c * a + -c * a = 0 by ring,
    Real.exp_zero, show c * a + -c * b = -c * (b - a) by ring, div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-c * (b - a))]) hc.le

/-- Cauchy–Schwarz inequality on a closed interval $[a, b]$ for continuous real functions. -/
private theorem intervalIntegral_mul_le_sqrt {a b : ℝ} (hab : a ≤ b) {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc a b)) (hq : ContinuousOn q (Set.Icc a b)) :
    (∫ s in a..b, p s * q s) ≤
      Real.sqrt (∫ s in a..b, p s ^ 2) * Real.sqrt (∫ s in a..b, q s ^ 2) := by
  set Ipp := ∫ s in a..b, p s ^ 2
  set Iqq := ∫ s in a..b, q s ^ 2
  set Ipq := ∫ s in a..b, p s * q s
  have hIpp : 0 ≤ Ipp := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hIqq : 0 ≤ Iqq := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * Ipp - 2 * t * Ipq + Iqq := by
    have h1 : IntervalIntegrable (fun s ↦ t ^ 2 * p s ^ 2) volume a b :=
      ((hp.pow 2).const_mul (t ^ 2)).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (fun s ↦ 2 * t * (p s * q s)) volume a b :=
      ((hp.mul hq).const_mul (2 * t)).intervalIntegrable_of_Icc hab
    have h3 : IntervalIntegrable (fun s ↦ q s ^ 2) volume a b :=
      (hq.pow 2).intervalIntegrable_of_Icc hab
    have hnn : 0 ≤ ∫ s in a..b, (t * p s - q s) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : ∫ s in a..b, (t * p s - q s) ^ 2 = t ^ 2 * Ipp - 2 * t * Ipq + Iqq := by
      have hfn : (fun s ↦ (t * p s - q s) ^ 2) =
          fun s ↦ (t ^ 2 * p s ^ 2 - 2 * t * (p s * q s)) + q s ^ 2 := by funext s; ring
      rw [hfn, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hdisc : Ipq ^ 2 ≤ Ipp * Iqq := by
    rcases eq_or_lt_of_le hIpp with h0 | hpos
    · have hzero : Ipq = 0 := by
        by_contra hne
        have hq := hquad ((Iqq + 1) / (2 * Ipq))
        rw [← h0, mul_zero, zero_sub] at hq
        have : 2 * ((Iqq + 1) / (2 * Ipq)) * Ipq = Iqq + 1 := by field_simp
        linarith
      rw [hzero, sq, zero_mul]; exact mul_nonneg hIpp hIqq
    · have hq := hquad (Ipq / Ipp)
      rw [show (Ipq / Ipp) ^ 2 * Ipp - 2 * (Ipq / Ipp) * Ipq + Iqq =
        (Ipp * Iqq - Ipq ^ 2) / Ipp by field_simp; ring] at hq
      have hnum : 0 ≤ Ipp * Iqq - Ipq ^ 2 :=
        (div_nonneg_iff.mp hq).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.2 hpos))
      linarith
  calc Ipq ≤ Real.sqrt (Ipq ^ 2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self Ipq
    _ ≤ Real.sqrt (Ipp * Iqq) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt Ipp * Real.sqrt Iqq := Real.sqrt_mul hIpp Iqq

private theorem continuousOn_exp_conv {ω a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc a b)) :
    ContinuousOn (fun t ↦ ∫ s in a..t, Real.exp (-ω * (t - s)) * h s) (Set.Icc a b) := by
  have hprim : ContinuousOn (fun t ↦ ∫ s in a..t, Real.exp (ω * s) * h s) (Set.Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      ((((Real.continuous_exp.comp (continuous_id.const_mul ω)).continuousOn.mul
        hh).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self) ⟨le_rfl, hab⟩
  have hmul : ContinuousOn (fun t ↦ Real.exp (-ω * t) * ∫ s in a..t, Real.exp (ω * s) * h s)
      (Set.Icc a b) :=
    ((Real.continuous_exp.comp (continuous_id.const_mul (-ω))).continuousOn).mul hprim
  refine hmul.congr fun t _ ↦ ?_
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Young-type $L^2$ convolution bound via 1D FTC on $w'(t) = -\omega w(t) + h(t)^2$. -/
private theorem l2_exp_conv_bound {ω a τ b : ℝ} (hω : 0 < ω) (haτ : a ≤ τ) (hτb : τ ≤ b)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_nn : ∀ s ∈ Set.Icc a b, 0 ≤ h s) :
    (∫ t in τ..b, (∫ s in a..t, Real.exp (-ω * (t - s)) * h s) ^ 2) ≤
      (1 / ω ^ 2) * (∫ s in a..b, h s ^ 2) := by
  have hab : a ≤ b := haτ.trans hτb
  have hh2_cont : ContinuousOn (fun s ↦ h s ^ 2) (Set.Icc a b) := hh_cont.pow 2
  let H : ℝ → ℝ := fun t ↦ ∫ s in a..t, Real.exp (ω * s) * h s ^ 2
  let w : ℝ → ℝ := fun t ↦ Real.exp (-ω * t) * H t
  have hw_eq (t : ℝ) : w t = ∫ s in a..t, Real.exp (-ω * (t - s)) * h s ^ 2 := by
    dsimp only [w, H]; rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hkern_cont : ContinuousOn (fun s ↦ Real.exp (ω * s) * h s ^ 2) (Set.Icc a b) :=
    ((Real.continuous_exp.comp (continuous_id.const_mul ω)).continuousOn).mul hh2_cont
  have hw_cont : ContinuousOn w (Set.Icc a b) :=
    (continuousOn_exp_conv hab hh2_cont).congr fun t _ ↦ hw_eq t
  have hw_nn (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 ≤ w t := by
    rw [hw_eq t]; exact intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity
  have hw_deriv (t : ℝ) (ht : t ∈ Set.Ioo a b) : HasDerivAt w (-ω * w t + h t ^ 2) t := by
    have hH_int : IntervalIntegrable (fun s ↦ Real.exp (ω * s) * h s ^ 2) volume a t :=
      (hkern_cont.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hkern_oo := hkern_cont.mono Set.Ioo_subset_Icc_self
    have hH_d : HasDerivAt H (Real.exp (ω * t) * h t ^ 2) t :=
      intervalIntegral.integral_hasDerivAt_right hH_int
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          (hkern_oo.aestronglyMeasurable measurableSet_Ioo) (isOpen_Ioo.mem_nhds ht))
        (hkern_oo.continuousAt (isOpen_Ioo.mem_nhds ht))
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-ω * s)) (-ω * Real.exp (-ω * t)) t :=
      (((hasDerivAt_id t).const_mul (-ω)).exp).congr_deriv (by simp only [id_eq]; ring)
    refine (hexp_d.mul hH_d).congr_deriv ?_
    have hcancel : Real.exp (-ω * t) * Real.exp (ω * t) = 1 := by
      rw [← Real.exp_add, show -ω * t + ω * t = 0 by ring, Real.exp_zero]
    dsimp only [w]
    linear_combination (h t ^ 2) * hcancel
  have hftc : ∫ t in a..b, (-ω * w t + h t ^ 2) = w b - w a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hw_cont hw_deriv
      (((hw_cont.const_mul (-ω)).add hh2_cont).intervalIntegrable_of_Icc hab)
  have hw_int_ab : ∫ t in a..b, w t ≤ (1 / ω) * (∫ s in a..b, h s ^ 2) := by
    rw [intervalIntegral.integral_add ((hw_cont.const_mul (-ω)).intervalIntegrable_of_Icc hab)
      (hh2_cont.intervalIntegrable_of_Icc hab), intervalIntegral.integral_const_mul,
      show w a = 0 by simp [w, H], sub_zero] at hftc
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hω]; linarith [hw_nn b ⟨hab, le_rfl⟩]
  have hw_int_τb : ∫ t in τ..b, w t ≤ ∫ t in a..b, w t := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hw_cont.mono (Set.Icc_subset_Icc_right hτb)).intervalIntegrable_of_Icc (μ := volume) haτ)
      ((hw_cont.mono (Set.Icc_subset_Icc_left haτ)).intervalIntegrable_of_Icc (μ := volume) hτb)
    have hnn : 0 ≤ ∫ t in a..τ, w t :=
      intervalIntegral.integral_nonneg (μ := volume) haτ fun t ht ↦
        hw_nn t (Set.Icc_subset_Icc_right hτb ht)
    linarith
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc τ b) :
      (∫ s in a..t, Real.exp (-ω * (t - s)) * h s) ^ 2 ≤ (1 / ω) * w t := by
    have hat : a ≤ t := haτ.trans ht.1
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    have hp : ContinuousOn (fun s ↦ Real.exp (-ω / 2 * (t - s))) (Set.Icc a t) :=
      (Real.continuous_exp.comp ((continuous_const.sub continuous_id).const_mul _)).continuousOn
    have hq : ContinuousOn (fun s ↦ Real.exp (-ω / 2 * (t - s)) * h s) (Set.Icc a t) :=
      hp.mul (hh_cont.mono hsub)
    have hcs := intervalIntegral_mul_le_sqrt hat hp hq
    rw [show (fun s ↦ Real.exp (-ω / 2 * (t - s)) * (Real.exp (-ω / 2 * (t - s)) * h s)) =
          fun s ↦ Real.exp (-ω * (t - s)) * h s by
        funext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring,
      show (fun s ↦ Real.exp (-ω / 2 * (t - s)) ^ 2) = fun s ↦ Real.exp (-ω * (t - s)) by
        funext s; rw [sq, ← Real.exp_add]; congr 1; ring,
      show (fun s ↦ (Real.exp (-ω / 2 * (t - s)) * h s) ^ 2) =
          fun s ↦ Real.exp (-ω * (t - s)) * h s ^ 2 by
        funext s; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring,
      ← hw_eq t] at hcs
    have hsq := pow_le_pow_left₀
      (intervalIntegral.integral_nonneg hat fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (hh_nn s (hsub hs))) hcs 2
    rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hat fun _ _ ↦ (Real.exp_pos _).le),
      Real.sq_sqrt (hw_nn t (Set.Icc_subset_Icc_left haτ ht))] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right (integral_exp_neg_sub_le hω)
      (hw_nn t (Set.Icc_subset_Icc_left haτ ht)))
  have hcont_lhs : ContinuousOn (fun t ↦ (∫ s in a..t, Real.exp (-ω * (t - s)) * h s) ^ 2)
      (Set.Icc τ b) :=
    ((continuousOn_exp_conv hab hh_cont).mono (Set.Icc_subset_Icc_left haτ)).pow 2
  have hmono : (∫ t in τ..b, (∫ s in a..t, Real.exp (-ω * (t - s)) * h s) ^ 2) ≤
      (1 / ω) * (∫ t in τ..b, w t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hτb (hcont_lhs.intervalIntegrable_of_Icc hτb)
      (((hw_cont.mono (Set.Icc_subset_Icc_left haτ)).const_mul (1 / ω)).intervalIntegrable_of_Icc
        hτb) hpoint
  calc (∫ t in τ..b, (∫ s in a..t, Real.exp (-ω * (t - s)) * h s) ^ 2)
      ≤ (1 / ω) * (∫ t in τ..b, w t) := hmono
    _ ≤ (1 / ω) * (∫ t in a..b, w t) := mul_le_mul_of_nonneg_left hw_int_τb (by positivity)
    _ ≤ (1 / ω) * ((1 / ω) * (∫ s in a..b, h s ^ 2)) :=
        mul_le_mul_of_nonneg_left hw_int_ab (by positivity)
    _ = (1 / ω ^ 2) * (∫ s in a..b, h s ^ 2) := by ring

/-- The Duhamel integral operator
$(\mathcal{D}_\tau g)(t) = \int_\tau^t e^{A(t-s)} g(s)\,ds$ on
$H^\ell_{\mathrm{per},0}(\mathbb{T})$. -/
def duhamelInt (β γ ℓ τ : ℝ) (g : ℝ → HPerZero ℓ) (t : ℝ) : HPerZero ℓ :=
  ∫ s in τ..t, bbmSemigroupOp β γ ℓ (t - s) (g s)

theorem duhamelInt_def (β γ ℓ τ : ℝ) (g : ℝ → HPerZero ℓ) :
    duhamelInt β γ ℓ τ g = fun t : ℝ ↦ ∫ s in τ..t, bbmSemigroupOp β γ ℓ (t - s) (g s) := by rfl

@[simp, grind =] theorem duhamelInt_self (β γ ℓ τ : ℝ) (g : ℝ → HPerZero ℓ) :
    duhamelInt β γ ℓ τ g τ = 0 := by simp [duhamelInt]

/-- Group factorization identity $\mathcal{D}_\tau g(t) = e^{At} \int_\tau^t e^{-As} g(s)\,ds$. -/
theorem duhamelInt_eq_semigroup_apply (β γ ℓ τ t : ℝ) {g : ℝ → HPerZero ℓ}
    (hg : IntervalIntegrable (fun s ↦ bbmSemigroupOp β γ ℓ (-s) (g s)) volume τ t) :
    duhamelInt β γ ℓ τ g t =
      bbmSemigroupOp β γ ℓ t (∫ s in τ..t, bbmSemigroupOp β γ ℓ (-s) (g s)) := by
  rw [duhamelInt, ← ContinuousLinearMap.intervalIntegral_comp_comm (bbmSemigroupOp β γ ℓ t) hg]
  congr 1; funext s; exact bbmSemigroupOp_sub_apply β γ ℓ t s (g s)

private theorem continuousOn_neg_semigroup_apply {β γ ℓ a b : ℝ} {g : ℝ → HPerZero ℓ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ContinuousOn (fun s ↦ bbmSemigroupOp β γ ℓ (-s) (g s)) (Set.Icc a b) :=
  (((continuous_bbmSemigroupOp β γ ℓ).comp continuous_neg).continuousOn).clm_apply hg

/-- Continuity of `duhamelInt β γ ℓ τ g` on $[\tau, \tau + T]$ for continuous forcing $g$. -/
theorem duhamelInt_continuousOn {β γ ℓ τ T : ℝ} (hT : 0 ≤ T) {g : ℝ → HPerZero ℓ}
    (hg : ContinuousOn g (Set.Icc τ (τ + T))) :
    ContinuousOn (duhamelInt β γ ℓ τ g) (Set.Icc τ (τ + T)) := by
  have hcont_neg := continuousOn_neg_semigroup_apply (β := β) (γ := γ) hg
  have hprim : ContinuousOn (fun t ↦ ∫ s in τ..t, bbmSemigroupOp β γ ℓ (-s) (g s))
      (Set.Icc τ (τ + T)) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (hcont_neg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) ⟨le_rfl, by linarith⟩
  refine ((continuous_bbmSemigroupOp β γ ℓ).continuousOn.clm_apply hprim).congr fun t ht ↦ ?_
  exact duhamelInt_eq_semigroup_apply β γ ℓ τ t
    ((hcont_neg.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)

/-- Reality preservation for the Duhamel integral. -/
theorem duhamelInt_isReal {β γ ℓ τ t : ℝ} (hτt : τ ≤ t) {g : ℝ → HPerZero ℓ}
    (hg_cont : ContinuousOn g (Set.Icc τ t)) (hg_real : ∀ s ∈ Set.Icc τ t, (g s).IsReal) :
    (duhamelInt β γ ℓ τ g t).IsReal := by
  rw [HPerZero.isReal_iff]
  intro k
  have hcont_int : ContinuousOn (fun s ↦ bbmSemigroupOp β γ ℓ (t - s) (g s)) (Set.Icc τ t) :=
    (((continuous_bbmSemigroupOp β γ ℓ).comp
      (continuous_const.sub continuous_id)).continuousOn).clm_apply hg_cont
  have hint : IntervalIntegrable (fun s ↦ bbmSemigroupOp β γ ℓ (t - s) (g s)) volume τ t :=
    hcont_int.intervalIntegrable_of_Icc hτt
  let evalK (j : ℤ) : HPerZero ℓ →L[ℂ] ℂ :=
    (HPer.coeffCLM (ℓ := ℓ) j).comp (hPerZeroSubmodule ℓ).subtypeL
  have hevalK (j : ℤ) (u : HPerZero ℓ) : evalK j u = u.1.coeff j := by
    simp only [evalK, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, HPer.coeffCLM_apply]
  have hcoeff (j : ℤ) : (duhamelInt β γ ℓ τ g t).1.coeff j =
      ∫ s in τ..t, (bbmSemigroupOp β γ ℓ (t - s) (g s)).1.coeff j := by
    rw [← hevalK j, duhamelInt, ← ContinuousLinearMap.intervalIntegral_comp_comm (evalK j) hint]
    congr 1; funext s; exact hevalK j _
  rw [hcoeff (-k), hcoeff k]
  have hcont_k : ContinuousOn (fun s ↦ (bbmSemigroupOp β γ ℓ (t - s) (g s)).1.coeff k)
      (Set.Icc τ t) :=
    ((evalK k).continuous.comp_continuousOn hcont_int).congr fun s _ ↦ (hevalK k _).symm
  have hint_k : IntervalIntegrable (fun s ↦ (bbmSemigroupOp β γ ℓ (t - s) (g s)).1.coeff k)
      volume τ t := hcont_k.intervalIntegrable_of_Icc hτt
  have hstar_int : star (∫ s in τ..t, (bbmSemigroupOp β γ ℓ (t - s) (g s)).1.coeff k) =
      ∫ s in τ..t, star ((bbmSemigroupOp β γ ℓ (t - s) (g s)).1.coeff k) := by
    simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.star_def] using
      (ContinuousLinearMap.intervalIntegral_comp_comm Complex.conjCLE.toContinuousLinearMap
        hint_k).symm
  rw [hstar_int]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hτt] at hs
  exact (HPerZero.isReal_iff _).1 (bbmSemigroupOp_isReal β γ ℓ (t - s) (hg_real s hs)) k

/-- Semigroup-splitting identity for the Duhamel integral on $\tau_1 \le \tau_2 \le t$. -/
theorem duhamelInt_split {β γ ℓ τ₁ τ₂ t : ℝ} (h12 : τ₁ ≤ τ₂) (h2t : τ₂ ≤ t)
    {g : ℝ → HPerZero ℓ} (hg : ContinuousOn g (Set.Icc τ₁ t)) :
    duhamelInt β γ ℓ τ₁ g t =
      bbmSemigroupOp β γ ℓ (t - τ₂) (duhamelInt β γ ℓ τ₁ g τ₂) +
        duhamelInt β γ ℓ τ₂ g t := by
  have hcont_neg := continuousOn_neg_semigroup_apply (β := β) (γ := γ) hg
  have h1 : IntervalIntegrable (fun s ↦ bbmSemigroupOp β γ ℓ (-s) (g s)) volume τ₁ τ₂ :=
    (hcont_neg.mono (Set.Icc_subset_Icc_right h2t)).intervalIntegrable_of_Icc h12
  have h2 : IntervalIntegrable (fun s ↦ bbmSemigroupOp β γ ℓ (-s) (g s)) volume τ₂ t :=
    (hcont_neg.mono (Set.Icc_subset_Icc_left h12)).intervalIntegrable_of_Icc h2t
  rw [duhamelInt_eq_semigroup_apply β γ ℓ τ₁ t (h1.trans h2),
    duhamelInt_eq_semigroup_apply β γ ℓ τ₁ τ₂ h1,
    duhamelInt_eq_semigroup_apply β γ ℓ τ₂ t h2,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    map_add, ← bbmSemigroupOp_add_apply, show t - τ₂ + τ₂ = t by ring]

/-- Differentiability of `duhamelInt β γ ℓ τ g` on the interior of $[a, b]$:
$\frac{d}{dt} \mathcal{D}_\tau g(t) = A(\mathcal{D}_\tau g(t)) + g(t)$. -/
theorem duhamelInt_hasDerivAt {β γ ℓ a b τ t : ℝ} (hτ : τ ∈ Set.Icc a b) (ht : t ∈ Set.Ioo a b)
    {g : ℝ → HPerZero ℓ} (hg : ContinuousOn g (Set.Icc a b)) :
    HasDerivAt (duhamelInt β γ ℓ τ g)
      (bbmLinearOp β γ ℓ (duhamelInt β γ ℓ τ g t) + g t) t := by
  let F : ℝ → HPerZero ℓ := fun s ↦ bbmSemigroupOp β γ ℓ (-s) (g s)
  have hF_cont : ContinuousOn F (Set.Icc a b) := continuousOn_neg_semigroup_apply hg
  have hF_oo := hF_cont.mono Set.Ioo_subset_Icc_self
  have hF_int (u : ℝ) (hu : u ∈ Set.Icc a b) : IntervalIntegrable F volume τ u :=
    (hF_cont.mono (Set.uIcc_subset_Icc hτ hu)).intervalIntegrable
  have hprim : HasDerivAt (fun u ↦ ∫ s in τ..u, F s) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF_int t (Set.Ioo_subset_Icc_self ht))
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hF_oo.aestronglyMeasurable measurableSet_Ioo) (isOpen_Ioo.mem_nhds ht))
      (hF_oo.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hprod := (hasDerivAt_bbmSemigroupOp_restrictScalars β γ ℓ t).clm_apply hprim
  have hval :
      (((bbmLinearOp β γ ℓ).comp (bbmSemigroupOp β γ ℓ t)).restrictScalars ℝ)
            (∫ s in τ..t, F s) +
          (bbmSemigroupOp β γ ℓ t).restrictScalars ℝ (F t) =
        bbmLinearOp β γ ℓ (duhamelInt β γ ℓ τ g t) + g t := by
    change bbmLinearOp β γ ℓ (bbmSemigroupOp β γ ℓ t (∫ s in τ..t, F s)) +
      bbmSemigroupOp β γ ℓ t (F t) = _
    rw [← duhamelInt_eq_semigroup_apply β γ ℓ τ t (hF_int t (Set.Ioo_subset_Icc_self ht))]
    dsimp only [F]; rw [← bbmSemigroupOp_add_apply, add_neg_cancel, bbmSemigroupOp_zero_apply]
  rw [hval] at hprod
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact duhamelInt_eq_semigroup_apply β γ ℓ τ u (hF_int u (Set.Ioo_subset_Icc_self hu))

/-- Pointwise exponential-kernel estimate for `duhamelInt`. -/
theorem norm_duhamelInt_le_exp_integral {β γ ℓ τ t : ℝ} (hτt : τ ≤ t)
    {g : ℝ → HPerZero ℓ} (hg : ContinuousOn g (Set.Icc τ t)) :
    ‖duhamelInt β γ ℓ τ g t‖ ≤
      ∫ s in τ..t, Real.exp (-bbmDecayRate β γ * (t - s)) * ‖g s‖ := by
  have hcont_rhs : ContinuousOn (fun s ↦ Real.exp (-bbmDecayRate β γ * (t - s)) * ‖g s‖)
      (Set.Icc τ t) :=
    ((Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).const_mul _)).continuousOn).mul hg.norm
  refine intervalIntegral.norm_integral_le_of_norm_le hτt
    (Filter.Eventually.of_forall fun s hs ↦ ?_) (hcont_rhs.intervalIntegrable_of_Icc hτt)
  exact norm_bbmSemigroupOp_apply_le β γ ℓ (sub_nonneg.2 hs.2) (g s)

/-- Pointwise $L^2$-in-time estimate for `duhamelInt` on $[\tau, t]$. -/
theorem norm_duhamelInt_le_sqrt_integral {β γ ℓ τ t : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hτt : τ ≤ t)
    {g : ℝ → HPerZero ℓ} (hg : ContinuousOn g (Set.Icc τ t)) :
    ‖duhamelInt β γ ℓ τ g t‖ ≤
      (1 / Real.sqrt (2 * bbmDecayRate β γ)) * Real.sqrt (∫ s in τ..t, ‖g s‖ ^ 2) := by
  set ω := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  have hp : ContinuousOn (fun s ↦ Real.exp (-ω * (t - s))) (Set.Icc τ t) :=
    (Real.continuous_exp.comp ((continuous_const.sub continuous_id).const_mul (-ω))).continuousOn
  have hcs := intervalIntegral_mul_le_sqrt hτt hp hg.norm
  rw [show (fun s ↦ Real.exp (-ω * (t - s)) ^ 2) = fun s ↦ Real.exp (-(2 * ω) * (t - s)) by
    funext s; rw [sq, ← Real.exp_add]; congr 1; ring] at hcs
  have hker : Real.sqrt (∫ s in τ..t, Real.exp (-(2 * ω) * (t - s))) ≤ 1 / Real.sqrt (2 * ω) := by
    calc Real.sqrt (∫ s in τ..t, Real.exp (-(2 * ω) * (t - s)))
        ≤ Real.sqrt (1 / (2 * ω)) := Real.sqrt_le_sqrt (integral_exp_neg_sub_le (by positivity))
      _ = 1 / Real.sqrt (2 * ω) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact (norm_duhamelInt_le_exp_integral hτt hg).trans <|
    hcs.trans (mul_le_mul_of_nonneg_right hker (Real.sqrt_nonneg _))

/-- Pointwise exponentially weighted $L^2$-in-time estimate for `duhamelInt`. -/
theorem norm_duhamelInt_le_sqrt_weighted {β γ ℓ τ t : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hτt : τ ≤ t)
    {g : ℝ → HPerZero ℓ} (hg : ContinuousOn g (Set.Icc τ t)) :
    ‖duhamelInt β γ ℓ τ g t‖ ≤
      (1 / Real.sqrt (bbmDecayRate β γ)) *
        Real.sqrt (∫ s in τ..t, Real.exp (-bbmDecayRate β γ * (t - s)) * ‖g s‖ ^ 2) := by
  set ω := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  have hp : ContinuousOn (fun s ↦ Real.exp (-ω / 2 * (t - s))) (Set.Icc τ t) :=
    (Real.continuous_exp.comp ((continuous_const.sub continuous_id).const_mul _)).continuousOn
  have hq : ContinuousOn (fun s ↦ Real.exp (-ω / 2 * (t - s)) * ‖g s‖) (Set.Icc τ t) :=
    hp.mul hg.norm
  have hcs := intervalIntegral_mul_le_sqrt hτt hp hq
  rw [show (fun s ↦ Real.exp (-ω / 2 * (t - s)) * (Real.exp (-ω / 2 * (t - s)) * ‖g s‖)) =
        fun s ↦ Real.exp (-ω * (t - s)) * ‖g s‖ by
      funext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring,
    show (fun s ↦ Real.exp (-ω / 2 * (t - s)) ^ 2) = fun s ↦ Real.exp (-ω * (t - s)) by
      funext s; rw [sq, ← Real.exp_add]; congr 1; ring,
    show (fun s ↦ (Real.exp (-ω / 2 * (t - s)) * ‖g s‖) ^ 2) =
        fun s ↦ Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 by
      funext s; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring] at hcs
  have hker : Real.sqrt (∫ s in τ..t, Real.exp (-ω * (t - s))) ≤ 1 / Real.sqrt ω := by
    calc Real.sqrt (∫ s in τ..t, Real.exp (-ω * (t - s)))
        ≤ Real.sqrt (1 / ω) := Real.sqrt_le_sqrt (integral_exp_neg_sub_le hω)
      _ = 1 / Real.sqrt ω := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact (norm_duhamelInt_le_exp_integral hτt hg).trans <|
    hcs.trans (mul_le_mul_of_nonneg_right hker (Real.sqrt_nonneg _))

/-- Pointwise $L^\infty$-in-time estimate for `duhamelInt`. -/
theorem norm_duhamelInt_le_of_bound {β γ ℓ τ t M : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hτt : τ ≤ t) (hM : 0 ≤ M)
    {g : ℝ → HPerZero ℓ} (hg_cont : ContinuousOn g (Set.Icc τ t))
    (hg_bound : ∀ s ∈ Set.Icc τ t, ‖g s‖ ≤ M) :
    ‖duhamelInt β γ ℓ τ g t‖ ≤ (1 / bbmDecayRate β γ) * M := by
  set ω := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  have hcont_l : ContinuousOn (fun s ↦ Real.exp (-ω * (t - s)) * ‖g s‖) (Set.Icc τ t) :=
    ((Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).const_mul (-ω))).continuousOn).mul hg_cont.norm
  have hcont_r : ContinuousOn (fun s ↦ Real.exp (-ω * (t - s)) * M) (Set.Icc τ t) :=
    ((Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).const_mul (-ω))).continuousOn).mul continuousOn_const
  calc ‖duhamelInt β γ ℓ τ g t‖
      ≤ ∫ s in τ..t, Real.exp (-ω * (t - s)) * ‖g s‖ := norm_duhamelInt_le_exp_integral hτt hg_cont
    _ ≤ ∫ s in τ..t, Real.exp (-ω * (t - s)) * M :=
        intervalIntegral.integral_mono_on hτt (hcont_l.intervalIntegrable_of_Icc hτt)
          (hcont_r.intervalIntegrable_of_Icc hτt) fun s hs ↦
            mul_le_mul_of_nonneg_left (hg_bound s hs) (Real.exp_pos _).le
    _ = (∫ s in τ..t, Real.exp (-ω * (t - s))) * M := intervalIntegral.integral_mul_const M _
    _ ≤ (1 / ω) * M := mul_le_mul_of_nonneg_right (integral_exp_neg_sub_le hω) hM

/-- Pointwise bound on `duhamelInt` over $[\tau, \tau + T]$ in terms of `l2NormIcc τ T g`. -/
theorem norm_duhamelInt_le {β γ ℓ τ T : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (hT : 0 ≤ T) {g : ℝ → HPerZero ℓ} (hg : ContinuousOn g (Set.Icc τ (τ + T)))
    {t : ℝ} (ht : t ∈ Set.Icc τ (τ + T)) :
    ‖duhamelInt β γ ℓ τ g t‖ ≤ (1 / Real.sqrt (2 * bbmDecayRate β γ)) * l2NormIcc τ T g := by
  refine (norm_duhamelInt_le_sqrt_integral hγ ht.1 (hg.mono (Set.Icc_subset_Icc_right ht.2))).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [l2NormIcc_eq_intervalIntegral hT]
  refine Real.sqrt_le_sqrt ?_
  have h1 : IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2) volume τ t :=
    ((hg.mono (Set.Icc_subset_Icc_right ht.2)).norm.pow 2).intervalIntegrable_of_Icc ht.1
  have h2 : IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2) volume t (τ + T) :=
    ((hg.mono (Set.Icc_subset_Icc_left ht.1)).norm.pow 2).intervalIntegrable_of_Icc ht.2
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hnn : 0 ≤ ∫ s in t..(τ + T), ‖g s‖ ^ 2 :=
    intervalIntegral.integral_nonneg (μ := volume) ht.2 fun _ _ ↦ sq_nonneg _
  linarith

/-- Shifted time-$L^2$ bound for `duhamelInt` started at $a \le \tau$ and measured on
$[\tau, \tau + T]$. -/
private theorem l2NormIcc_duhamelInt_shifted_le {β γ ℓ a τ T : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (haτ : a ≤ τ) (hT : 0 ≤ T)
    {g : ℝ → HPerZero ℓ} (hg : ContinuousOn g (Set.Icc a (τ + T))) :
    l2NormIcc τ T (duhamelInt β γ ℓ a g) ≤
      (1 / bbmDecayRate β γ) * Real.sqrt (∫ s in a..(τ + T), ‖g s‖ ^ 2) := by
  set ω := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  have hτT : τ ≤ τ + T := by linarith
  have haT : a ≤ τ + T := haτ.trans hτT
  have hcont_d : ContinuousOn (duhamelInt β γ ℓ a g) (Set.Icc τ (τ + T)) := by
    have h := duhamelInt_continuousOn (β := β) (γ := γ) (τ := a) (T := τ + T - a) (by linarith)
      (by simpa only [add_sub_cancel] using hg)
    rw [add_sub_cancel] at h
    exact h.mono (Set.Icc_subset_Icc_left haτ)
  have hcont_r : ContinuousOn
      (fun t ↦ (∫ s in a..t, Real.exp (-ω * (t - s)) * ‖g s‖) ^ 2) (Set.Icc τ (τ + T)) :=
    ((continuousOn_exp_conv haT hg.norm).mono (Set.Icc_subset_Icc_left haτ)).pow 2
  have hsq : l2NormIcc τ T (duhamelInt β γ ℓ a g) ^ 2 ≤
      ((1 / ω) * Real.sqrt (∫ s in a..(τ + T), ‖g s‖ ^ 2)) ^ 2 := by
    rw [l2NormIcc_sq_eq_intervalIntegral hT, mul_pow,
      Real.sq_sqrt (intervalIntegral.integral_nonneg haT fun _ _ ↦ sq_nonneg _)]
    have hmono : ∫ t in τ..(τ + T), ‖duhamelInt β γ ℓ a g t‖ ^ 2 ≤
        ∫ t in τ..(τ + T), (∫ s in a..t, Real.exp (-ω * (t - s)) * ‖g s‖) ^ 2 :=
      intervalIntegral.integral_mono_on hτT ((hcont_d.norm.pow 2).intervalIntegrable_of_Icc hτT)
        (hcont_r.intervalIntegrable_of_Icc hτT) fun t ht ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (norm_duhamelInt_le_exp_integral (haτ.trans ht.1)
              (hg.mono (Set.Icc_subset_Icc_right ht.2))) 2
    simpa only [one_div, inv_pow] using
      hmono.trans (l2_exp_conv_bound hω haτ hτT hg.norm fun _ _ ↦ norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (l2NormIcc_nonneg _ _ _) (by positivity) two_ne_zero).1 hsq

/-- Time-$L^2$ bound for `duhamelInt` on $[\tau, \tau + T]$. -/
theorem l2NormIcc_duhamelInt_le {β γ ℓ τ T : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (hT : 0 ≤ T) {g : ℝ → HPerZero ℓ} (hg : ContinuousOn g (Set.Icc τ (τ + T))) :
    l2NormIcc τ T (duhamelInt β γ ℓ τ g) ≤ (1 / bbmDecayRate β γ) * l2NormIcc τ T g := by
  simpa only [← l2NormIcc_eq_intervalIntegral hT] using
    l2NormIcc_duhamelInt_shifted_le hγ le_rfl hT hg

/-- Universal $Y_{\tau,T}$ estimate for `duhamelInt`, independent of $\tau$ and $T$. -/
theorem yNorm_duhamelInt_le {β γ ℓ τ T : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (hT : 0 ≤ T) {g : ℝ → HPerZero ℓ} (hg : ContinuousOn g (Set.Icc τ (τ + T))) :
    yNorm τ T (duhamelInt β γ ℓ τ g) ≤
      (1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ) * l2NormIcc τ T g := by
  have hsup := supNormIcc_le (mul_nonneg (by positivity) (l2NormIcc_nonneg _ _ _)) fun t ht ↦
    norm_duhamelInt_le hγ hT hg ht
  rw [yNorm_def, add_mul]
  exact add_le_add hsup (l2NormIcc_duhamelInt_le hγ hT hg)

/-- Universal $Y_{\tau,T}$ estimate for $t \mapsto e^{(t-\tau)A} w_0$, with constant independent of
$\tau$ and $T$. -/
theorem yNorm_semigroup_le {β γ ℓ : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (τ : ℝ) {T : ℝ} (hT : 0 ≤ T) (w₀ : HPerZero ℓ) :
    yNorm τ T (fun t ↦ bbmSemigroupOp β γ ℓ (t - τ) w₀) ≤
      (1 + 1 / Real.sqrt (2 * bbmDecayRate β γ)) * ‖w₀‖ := by
  set ω := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  have hτT : τ ≤ τ + T := by linarith
  have hsup : supNormIcc τ T (fun t ↦ bbmSemigroupOp β γ ℓ (t - τ) w₀) ≤ ‖w₀‖ := by
    refine supNormIcc_le (norm_nonneg w₀) fun t ht ↦ ?_
    have hexp : Real.exp (-ω * (t - τ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    exact (norm_bbmSemigroupOp_apply_le β γ ℓ (sub_nonneg.2 ht.1) w₀).trans <|
      (mul_le_mul_of_nonneg_right hexp (norm_nonneg w₀)).trans_eq (one_mul _)
  have hl2 : l2NormIcc τ T (fun t ↦ bbmSemigroupOp β γ ℓ (t - τ) w₀) ≤
      (1 / Real.sqrt (2 * ω)) * ‖w₀‖ := by
    have hcont_l : ContinuousOn (fun t ↦ ‖bbmSemigroupOp β γ ℓ (t - τ) w₀‖ ^ 2)
        (Set.Icc τ (τ + T)) :=
      ((((continuous_bbmSemigroupOp β γ ℓ).comp
        (continuous_id.sub continuous_const)).clm_apply continuous_const).norm.pow 2).continuousOn
    have hcont_r : ContinuousOn (fun t ↦ Real.exp (-(2 * ω) * (t - τ)) * ‖w₀‖ ^ 2)
        (Set.Icc τ (τ + T)) :=
      ((Real.continuous_exp.comp
        ((continuous_id.sub continuous_const).const_mul _)).continuousOn).mul continuousOn_const
    rw [l2NormIcc_eq_intervalIntegral hT]
    have hle : ∫ t in τ..(τ + T), ‖bbmSemigroupOp β γ ℓ (t - τ) w₀‖ ^ 2 ≤
        (1 / (2 * ω)) * ‖w₀‖ ^ 2 := by
      calc ∫ t in τ..(τ + T), ‖bbmSemigroupOp β γ ℓ (t - τ) w₀‖ ^ 2
          ≤ ∫ t in τ..(τ + T), Real.exp (-(2 * ω) * (t - τ)) * ‖w₀‖ ^ 2 :=
            intervalIntegral.integral_mono_on hτT (hcont_l.intervalIntegrable_of_Icc hτT)
              (hcont_r.intervalIntegrable_of_Icc hτT) fun t ht ↦ by
                have h1 := pow_le_pow_left₀ (norm_nonneg _)
                  (norm_bbmSemigroupOp_apply_le β γ ℓ (sub_nonneg.2 ht.1) w₀) 2
                rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
                  show -bbmDecayRate β γ * (t - τ) + -bbmDecayRate β γ * (t - τ) =
                    -(2 * ω) * (t - τ) by dsimp only [ω]; ring] at h1
                exact h1
        _ = (∫ t in τ..(τ + T), Real.exp (-(2 * ω) * (t - τ))) * ‖w₀‖ ^ 2 :=
            intervalIntegral.integral_mul_const _ _
        _ ≤ (1 / (2 * ω)) * ‖w₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (integral_exp_neg_right_le (by positivity)) (sq_nonneg _)
    calc Real.sqrt (∫ t in τ..(τ + T), ‖bbmSemigroupOp β γ ℓ (t - τ) w₀‖ ^ 2)
        ≤ Real.sqrt ((1 / (2 * ω)) * ‖w₀‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = (1 / Real.sqrt (2 * ω)) * ‖w₀‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
            Real.sqrt_sq (norm_nonneg w₀)]
  rw [yNorm_def, add_mul, one_mul]; exact add_le_add hsup hl2

end DuhamelIntegral

/-! ### Linear mild solution, Lemma 3.2, Remark 3.4, and Lemma 3.6 -/

section LinearEstimates

/-- Mild solution of the linear damped BBM equation $v_t = Av + (I - \Delta)^{-1} f$, $v(0) = \phi$:
$v(t) = e^{tA}\phi + \int_0^t e^{(t-s)A}(I - \Delta)^{-1} f(s)\,ds$. -/
def linearMildSol (β γ ℓ : ℝ) (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) (t : ℝ) :
    HPerZero ℓ :=
  bbmSemigroupOp β γ ℓ t ϕ + duhamelInt β γ ℓ 0 (fun s ↦ invHelmholtzSubTwo ℓ (f s)) t

theorem linearMildSol_def (β γ ℓ : ℝ) (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) :
    linearMildSol β γ ℓ ϕ f = fun t : ℝ ↦
      bbmSemigroupOp β γ ℓ t ϕ +
        duhamelInt β γ ℓ 0 (fun s ↦ invHelmholtzSubTwo ℓ (f s)) t := by rfl

@[simp, grind =] theorem linearMildSol_zero (β γ ℓ : ℝ) (ϕ : HPerZero ℓ)
    (f : ℝ → HPerZero (ℓ - 2)) : linearMildSol β γ ℓ ϕ f 0 = ϕ := by
  simp [linearMildSol]

/-- Formal time derivative $v_t = Av + (I - \Delta)^{-1} f$ of `linearMildSol`. -/
def linearMildSolDeriv (β γ ℓ : ℝ) (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) (t : ℝ) :
    HPerZero ℓ :=
  bbmLinearOp β γ ℓ (linearMildSol β γ ℓ ϕ f t) + invHelmholtzSubTwo ℓ (f t)

theorem linearMildSolDeriv_def (β γ ℓ : ℝ) (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) :
    linearMildSolDeriv β γ ℓ ϕ f = fun t : ℝ ↦
      bbmLinearOp β γ ℓ (linearMildSol β γ ℓ ϕ f t) + invHelmholtzSubTwo ℓ (f t) := by rfl

theorem linearMildSol_continuousOn {β γ ℓ T : ℝ} (hT : 0 ≤ T) (ϕ : HPerZero ℓ)
    {f : ℝ → HPerZero (ℓ - 2)} (hf : ContinuousOn f (Set.Icc 0 T)) :
    ContinuousOn (linearMildSol β γ ℓ ϕ f) (Set.Icc 0 T) := by
  have hhom : ContinuousOn (fun t ↦ bbmSemigroupOp β γ ℓ t ϕ) (Set.Icc 0 T) :=
    ((continuous_bbmSemigroupOp β γ ℓ).clm_apply continuous_const).continuousOn
  have hg : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s)) (Set.Icc 0 (0 + T)) := by
    rw [zero_add]; exact (invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf
  have hduh : ContinuousOn (duhamelInt β γ ℓ 0 (fun s ↦ invHelmholtzSubTwo ℓ (f s)))
      (Set.Icc 0 T) := by
    have h := duhamelInt_continuousOn (β := β) (γ := γ) (τ := 0) hT hg
    rwa [zero_add] at h
  exact hhom.add hduh

theorem linearMildSolDeriv_continuousOn {β γ ℓ T : ℝ} (hT : 0 ≤ T) (ϕ : HPerZero ℓ)
    {f : ℝ → HPerZero (ℓ - 2)} (hf : ContinuousOn f (Set.Icc 0 T)) :
    ContinuousOn (linearMildSolDeriv β γ ℓ ϕ f) (Set.Icc 0 T) :=
  ((bbmLinearOp β γ ℓ).continuous.comp_continuousOn (linearMildSol_continuousOn hT ϕ hf)).add
    ((invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf)

/-- Semigroup-splitting identity for the linear mild solution on $0 \le \tau \le t$. -/
theorem linearMildSol_split {β γ ℓ τ t : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t)
    (ϕ : HPerZero ℓ) {f : ℝ → HPerZero (ℓ - 2)} (hf : ContinuousOn f (Set.Icc 0 t)) :
    linearMildSol β γ ℓ ϕ f t =
      bbmSemigroupOp β γ ℓ (t - τ) (linearMildSol β γ ℓ ϕ f τ) +
        duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s)) t := by
  have hg : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s)) (Set.Icc 0 t) :=
    (invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf
  rw [linearMildSol, linearMildSol, duhamelInt_split hτ hτt hg, map_add,
    ← bbmSemigroupOp_add_apply, show t - τ + τ = t by ring, add_assoc]

/-- Differentiability of `linearMildSol`: on $(0, T)$, $v'(t) = A v(t) + (I - \Delta)^{-1} f(t)$. -/
theorem linearMildSol_hasDerivAt {β γ ℓ T t : ℝ} (ht : t ∈ Set.Ioo 0 T) (ϕ : HPerZero ℓ)
    {f : ℝ → HPerZero (ℓ - 2)} (hf : ContinuousOn f (Set.Icc 0 T)) :
    HasDerivAt (linearMildSol β γ ℓ ϕ f) (linearMildSolDeriv β γ ℓ ϕ f t) t := by
  have hg : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s)) (Set.Icc 0 T) :=
    (invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf
  have h1 := hasDerivAt_bbmSemigroupOp_apply β γ ℓ ϕ t
  have h2 := duhamelInt_hasDerivAt (β := β) (γ := γ) (a := 0) (b := T) (τ := 0)
    ⟨le_rfl, (ht.1.trans ht.2).le⟩ ht hg
  refine (h1.add h2).congr_deriv ?_
  rw [linearMildSolDeriv, linearMildSol, map_add, add_assoc]

/-- Reality preservation for the linear mild solution. -/
theorem linearMildSol_isReal {β γ ℓ t : ℝ} (ht : 0 ≤ t) {ϕ : HPerZero ℓ} (hϕ : ϕ.IsReal)
    {f : ℝ → HPerZero (ℓ - 2)} (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hf_real : ∀ s ∈ Set.Icc 0 t, (f s).IsReal) :
    (linearMildSol β γ ℓ ϕ f t).IsReal :=
  (bbmSemigroupOp_isReal β γ ℓ t hϕ).add <|
    duhamelInt_isReal ht ((invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf_cont) fun s hs ↦
      invHelmholtzSubTwo_isReal ℓ (hf_real s hs)

/-- Remark 3.4 pointwise estimates: sharp unweighted and exponentially weighted $L^2$-in-time
bounds for `linearMildSol`. -/
theorem remark3_4_pointwise {β γ ℓ t : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (ht : 0 ≤ t) (ϕ : HPerZero ℓ) {f : ℝ → HPerZero (ℓ - 2)}
    (hf : ContinuousOn f (Set.Icc 0 t)) :
    ‖linearMildSol β γ ℓ ϕ f t‖ ≤
        Real.exp (-bbmDecayRate β γ * t) * ‖ϕ‖ +
          (1 / Real.sqrt (2 * bbmDecayRate β γ)) * Real.sqrt (∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) ∧
      ‖linearMildSol β γ ℓ ϕ f t‖ ≤
        Real.exp (-bbmDecayRate β γ * t) * ‖ϕ‖ +
          (1 / Real.sqrt (bbmDecayRate β γ)) *
            Real.sqrt (∫ s in (0 : ℝ)..t, Real.exp (-bbmDecayRate β γ * (t - s)) * ‖f s‖ ^ 2) := by
  have hg : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s)) (Set.Icc 0 t) :=
    (invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf
  have hhom := norm_bbmSemigroupOp_apply_le β γ ℓ ht ϕ
  have h1 := norm_duhamelInt_le_sqrt_integral (β := β) (γ := γ) hγ ht hg
  have h2 := norm_duhamelInt_le_sqrt_weighted (β := β) (γ := γ) hγ ht hg
  simp only [norm_invHelmholtzSubTwo] at h1 h2
  exact ⟨(norm_add_le _ _).trans (add_le_add hhom h1),
    (norm_add_le _ _).trans (add_le_add hhom h2)⟩

/-- Remark 3.4 pointwise $L^\infty$-in-time forcing bound:
$\|v(t)\|_{H^\ell} \le e^{-\omega t}\|\phi\|_{H^\ell} + \omega^{-1} M_f$. -/
theorem remark3_4_linfty_pointwise {β γ ℓ t M_f : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (ht : 0 ≤ t) (hM : 0 ≤ M_f)
    (ϕ : HPerZero ℓ) {f : ℝ → HPerZero (ℓ - 2)} (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hf_bound : ∀ s ∈ Set.Icc 0 t, ‖f s‖ ≤ M_f) :
    ‖linearMildSol β γ ℓ ϕ f t‖ ≤
      Real.exp (-bbmDecayRate β γ * t) * ‖ϕ‖ + (1 / bbmDecayRate β γ) * M_f := by
  have hg : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s)) (Set.Icc 0 t) :=
    (invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf_cont
  exact (norm_add_le _ _).trans <| add_le_add (norm_bbmSemigroupOp_apply_le β γ ℓ ht ϕ)
    (norm_duhamelInt_le_of_bound (β := β) (γ := γ) hγ ht hM hg fun s hs ↦ by
      rw [norm_invHelmholtzSubTwo]; exact hf_bound s hs)

/-- Remark 3.4: uniform-in-$\tau$ $Y_{\tau,T}$
estimate for `linearMildSol` under an $L^\infty$-in-time bound on $f$. -/
theorem remark3_4_linfty {β γ ℓ T : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 ≤ T) :
    ∃ C > 0, ∀ (τ : ℝ), 0 ≤ τ → ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) (M_f : ℝ),
      0 ≤ M_f → ContinuousOn f (Set.Icc 0 (τ + T)) →
      (∀ s ∈ Set.Icc 0 (τ + T), ‖f s‖ ≤ M_f) →
        yNorm τ T (linearMildSol β γ ℓ ϕ f) ≤ C * (‖ϕ‖ + M_f) := by
  set ω := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  refine ⟨(1 + Real.sqrt T) * max 1 (1 / ω), by positivity, fun τ hτ ϕ f M_f hM hf_cont hf_b ↦ ?_⟩
  have hcont_v : ContinuousOn (linearMildSol β γ ℓ ϕ f) (Set.Icc τ (τ + T)) :=
    (linearMildSol_continuousOn (by linarith) ϕ hf_cont).mono (Set.Icc_subset_Icc_left hτ)
  have hsup : supNormIcc τ T (linearMildSol β γ ℓ ϕ f) ≤ max 1 (1 / ω) * (‖ϕ‖ + M_f) := by
    refine supNormIcc_le (mul_nonneg (by positivity) (add_nonneg (norm_nonneg ϕ) hM)) fun t ht ↦ ?_
    have hpt := remark3_4_linfty_pointwise (β := β) (γ := γ) hγ (hτ.trans ht.1) hM ϕ
      (hf_cont.mono (Set.Icc_subset_Icc_right ht.2))
      fun s hs ↦ hf_b s (Set.Icc_subset_Icc_right ht.2 hs)
    have hexp : Real.exp (-ω * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hτ.trans ht.1])
    rw [mul_add]
    exact hpt.trans <| add_le_add
      (mul_le_mul_of_nonneg_right (hexp.trans (le_max_left _ _)) (norm_nonneg ϕ))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)
  exact (yNorm_le_one_add_sqrt_mul_supNormIcc hcont_v).trans <|
    (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (by ring)

/-- Lemma 3.6: shifted $Y_{\tau,T}$ estimate for `linearMildSol` with a constant independent of
both $\tau$ and $T$. -/
theorem lemma3_6_shifted_linear_est {β γ ℓ : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    ∃ C > 0, ∀ (τ T : ℝ), 0 ≤ τ → 0 ≤ T →
      ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)),
        ContinuousOn f (Set.Icc 0 (τ + T)) →
          yNorm τ T (linearMildSol β γ ℓ ϕ f) ≤
            C * (‖ϕ‖ + Real.sqrt (∫ s in (0 : ℝ)..(τ + T), ‖f s‖ ^ 2)) := by
  set ω := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  set C : ℝ := max (1 + 1 / Real.sqrt (2 * ω)) (1 / Real.sqrt (2 * ω) + 1 / ω)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun τ T hτ hT ϕ f hf ↦ ?_⟩
  have h0τT : 0 ≤ τ + T := by linarith
  let g : ℝ → HPerZero ℓ := fun s ↦ invHelmholtzSubTwo ℓ (f s)
  have hg : ContinuousOn g (Set.Icc 0 (τ + T)) :=
    (invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf
  have hhom_cont : ContinuousOn (fun t ↦ bbmSemigroupOp β γ ℓ t ϕ) (Set.Icc τ (τ + T)) :=
    ((continuous_bbmSemigroupOp β γ ℓ).clm_apply continuous_const).continuousOn
  have hduh_cont : ContinuousOn (duhamelInt β γ ℓ 0 g) (Set.Icc τ (τ + T)) := by
    have h := duhamelInt_continuousOn (β := β) (γ := γ) (τ := 0) h0τT
      (by rwa [zero_add])
    rw [zero_add] at h; exact h.mono (Set.Icc_subset_Icc_left hτ)
  have hhom_y : yNorm τ T (fun t ↦ bbmSemigroupOp β γ ℓ t ϕ) ≤
      (1 + 1 / Real.sqrt (2 * ω)) * ‖ϕ‖ := by
    have heq : ∀ t ∈ Set.Icc τ (τ + T),
        bbmSemigroupOp β γ ℓ t ϕ = bbmSemigroupOp β γ ℓ (t - τ) (bbmSemigroupOp β γ ℓ τ ϕ) :=
      fun t _ ↦ by rw [← bbmSemigroupOp_add_apply, sub_add_cancel]
    rw [yNorm_congr heq]
    have h2 : ‖bbmSemigroupOp β γ ℓ τ ϕ‖ ≤ ‖ϕ‖ :=
      (norm_bbmSemigroupOp_apply_le β γ ℓ hτ ϕ).trans <|
        (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by nlinarith))
          (norm_nonneg ϕ)).trans_eq (one_mul _)
    exact (yNorm_semigroup_le (β := β) (γ := γ) hγ τ hT _).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hduh_sup : supNormIcc τ T (duhamelInt β γ ℓ 0 g) ≤
      (1 / Real.sqrt (2 * ω)) * Real.sqrt (∫ s in (0 : ℝ)..(τ + T), ‖f s‖ ^ 2) := by
    refine supNormIcc_le (by positivity) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := hτ.trans ht.1
    refine (norm_duhamelInt_le_sqrt_integral hγ ht0
      (hg.mono (Set.Icc_subset_Icc_right ht.2))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    rw [show (fun s ↦ ‖g s‖ ^ 2) = fun s ↦ ‖f s‖ ^ 2 by
      funext s; simp only [g, norm_invHelmholtzSubTwo]]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (((hf.mono (Set.Icc_subset_Icc_right ht.2)).norm.pow 2).intervalIntegrable_of_Icc
        (μ := volume) ht0)
      (((hf.mono (Set.Icc_subset_Icc_left ht0)).norm.pow 2).intervalIntegrable_of_Icc
        (μ := volume) ht.2)
    dsimp only [Pi.pow_apply] at hadd
    have hnn : 0 ≤ ∫ s in t..(τ + T), ‖f s‖ ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) ht.2 fun s _ ↦ sq_nonneg ‖f s‖
    linarith
  have hduh_l2 : l2NormIcc τ T (duhamelInt β γ ℓ 0 g) ≤
      (1 / ω) * Real.sqrt (∫ s in (0 : ℝ)..(τ + T), ‖f s‖ ^ 2) := by
    simpa only [g, norm_invHelmholtzSubTwo] using l2NormIcc_duhamelInt_shifted_le hγ hτ hT hg
  have hduh_y : yNorm τ T (duhamelInt β γ ℓ 0 g) ≤
      (1 / Real.sqrt (2 * ω) + 1 / ω) * Real.sqrt (∫ s in (0 : ℝ)..(τ + T), ‖f s‖ ^ 2) := by
    rw [yNorm_def, add_mul]; exact add_le_add hduh_sup hduh_l2
  rw [mul_add]
  exact ((yNorm_add_le hhom_cont hduh_cont).trans (add_le_add hhom_y hduh_y)).trans <|
    add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg ϕ))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

private theorem l2NormIcc_bbmLinearOp_le {β γ ℓ T : ℝ} (hT : 0 ≤ T) {v : ℝ → HPerZero ℓ}
    (hv : ContinuousOn v (Set.Icc 0 T)) :
    l2NormIcc 0 T (fun t ↦ bbmLinearOp β γ ℓ (v t)) ≤ (|β| + |γ| + 1) * l2NormIcc 0 T v := by
  have hM : 0 ≤ |β| + |γ| + 1 := by positivity
  have hAv : ContinuousOn (fun t ↦ bbmLinearOp β γ ℓ (v t)) (Set.Icc 0 T) :=
    (bbmLinearOp β γ ℓ).continuous.comp_continuousOn hv
  have hsq : l2NormIcc 0 T (fun t ↦ bbmLinearOp β γ ℓ (v t)) ^ 2 ≤
      ((|β| + |γ| + 1) * l2NormIcc 0 T v) ^ 2 := by
    rw [l2NormIcc_sq_eq_intervalIntegral hT, mul_pow, l2NormIcc_sq_eq_intervalIntegral hT,
      zero_add, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT ((hAv.norm.pow 2).intervalIntegrable_of_Icc hT)
      (((hv.norm.pow 2).const_mul _).intervalIntegrable_of_Icc hT) fun t _ ↦ by
        simpa only [mul_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (norm_bbmLinearOp_apply_le β γ ℓ (v t)) 2
  exact (pow_le_pow_iff_left₀ (l2NormIcc_nonneg _ _ _)
    (mul_nonneg hM (l2NormIcc_nonneg _ _ _)) two_ne_zero).1 hsq

/-- Repaired Lemma 3.2: under $\gamma > \max(0, -\beta / (4\pi^2))$,
$\|v\|_{Y^\ell_{0,T}}^2 + \|v_t\|_{L^2([0,T]; H^\ell)}^2 \le
C(\|\phi\|_{H^\ell}^2 + \int_0^T \|f(t)\|_{H^{\ell-2}}^2\,dt)$. -/
theorem lemma3_2_linear_est {β γ ℓ T : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (_hℓ : 1 ≤ ℓ) (hT : 0 < T) :
    ∃ C > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)),
      ContinuousOn f (Set.Icc 0 T) →
        yNorm 0 T (linearMildSol β γ ℓ ϕ f) ^ 2 +
            l2NormIcc 0 T (linearMildSolDeriv β γ ℓ ϕ f) ^ 2 ≤
          C * (‖ϕ‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hlin⟩ := lemma3_6_shifted_linear_est (β := β) (γ := γ) (ℓ := ℓ) hγ
  set M : ℝ := |β| + |γ| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨2 * C₀ ^ 2 * (1 + 2 * M ^ 2) + 2, by positivity, fun ϕ f hf ↦ ?_⟩
  have hI_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hv := hlin 0 T le_rfl hT.le ϕ f (by rwa [zero_add])
  rw [zero_add] at hv
  have hv_sq : yNorm 0 T (linearMildSol β γ ℓ ϕ f) ^ 2 ≤
      2 * C₀ ^ 2 * (‖ϕ‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (yNorm_nonneg _ _ _) hv 2
    rw [mul_pow] at hsq
    nlinarith [sq_nonneg C₀, Real.sq_sqrt hI_nn,
      sq_nonneg (‖ϕ‖ - Real.sqrt (∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2))]
  have hcont_v := linearMildSol_continuousOn (β := β) (γ := γ) hT.le ϕ hf
  have hcont_Av : ContinuousOn (fun t ↦ bbmLinearOp β γ ℓ (linearMildSol β γ ℓ ϕ f t))
      (Set.Icc 0 (0 + T)) := by
    rw [zero_add]; exact (bbmLinearOp β γ ℓ).continuous.comp_continuousOn hcont_v
  have hcont_If : ContinuousOn (fun t ↦ invHelmholtzSubTwo ℓ (f t)) (Set.Icc 0 (0 + T)) := by
    rw [zero_add]; exact (invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf
  have hIf_l2 : l2NormIcc 0 T (fun t ↦ invHelmholtzSubTwo ℓ (f t)) ^ 2 =
      ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
    rw [l2NormIcc_sq_eq_intervalIntegral hT.le, zero_add]
    congr 1; funext t; rw [norm_invHelmholtzSubTwo]
  have hvt_le : l2NormIcc 0 T (linearMildSolDeriv β γ ℓ ϕ f) ≤
      M * yNorm 0 T (linearMildSol β γ ℓ ϕ f) +
        l2NormIcc 0 T (fun t ↦ invHelmholtzSubTwo ℓ (f t)) :=
    (l2NormIcc_add_le hcont_Av hcont_If).trans <| add_le_add
      ((l2NormIcc_bbmLinearOp_le hT.le hcont_v).trans
        (mul_le_mul_of_nonneg_left (l2NormIcc_le_yNorm _ _ _) hM.le)) le_rfl
  have hvt_sq : l2NormIcc 0 T (linearMildSolDeriv β γ ℓ ϕ f) ^ 2 ≤
      2 * M ^ 2 * yNorm 0 T (linearMildSol β γ ℓ ϕ f) ^ 2 + 2 * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (l2NormIcc_nonneg _ _ _) hvt_le 2
    nlinarith [hIf_l2, sq_nonneg (M * yNorm 0 T (linearMildSol β γ ℓ ϕ f) -
      l2NormIcc 0 T (fun t ↦ invHelmholtzSubTwo ℓ (f t)))]
  nlinarith [sq_nonneg ‖ϕ‖, hI_nn]

/-- $Y$-norm counterpart of Lemma 3.2 when the forcing $f$ is controlled in $Y^{\ell-2}_{0,T}$:
$\|v\|_{Y^\ell_{0,T}}^2 + \|v_t\|_{Y^\ell_{0,T}}^2 \le
C(\|\phi\|_{H^\ell}^2 + \|f\|_{Y^{\ell-2}_{0,T}}^2)$. -/
theorem lemma3_2_linear_est_yNorm {β γ ℓ T : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (_hℓ : 1 ≤ ℓ) (hT : 0 < T) :
    ∃ C > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)),
      ContinuousOn f (Set.Icc 0 T) →
        yNorm 0 T (linearMildSol β γ ℓ ϕ f) ^ 2 +
            yNorm 0 T (linearMildSolDeriv β γ ℓ ϕ f) ^ 2 ≤
          C * (‖ϕ‖ ^ 2 + yNorm 0 T f ^ 2) := by
  obtain ⟨C₀, hC₀, hlin⟩ := lemma3_6_shifted_linear_est (β := β) (γ := γ) (ℓ := ℓ) hγ
  set M : ℝ := |β| + |γ| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨2 * C₀ ^ 2 * (1 + 2 * M ^ 2) + 2, by positivity, fun ϕ f hf ↦ ?_⟩
  have hf_l2 : Real.sqrt (∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2) ≤ yNorm 0 T f := by
    have heq := l2NormIcc_eq_intervalIntegral (τ := 0) hT.le f
    rw [zero_add] at heq; rw [← heq]; exact l2NormIcc_le_yNorm 0 T f
  have hv : yNorm 0 T (linearMildSol β γ ℓ ϕ f) ≤ C₀ * (‖ϕ‖ + yNorm 0 T f) := by
    have h1 := hlin 0 T le_rfl hT.le ϕ f (by rwa [zero_add])
    rw [zero_add] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hf_l2) hC₀.le)
  have hv_sq : yNorm 0 T (linearMildSol β γ ℓ ϕ f) ^ 2 ≤
      2 * C₀ ^ 2 * (‖ϕ‖ ^ 2 + yNorm 0 T f ^ 2) := by
    have hsq := pow_le_pow_left₀ (yNorm_nonneg _ _ _) hv 2
    rw [mul_pow] at hsq; nlinarith [sq_nonneg C₀, sq_nonneg (‖ϕ‖ - yNorm 0 T f)]
  have hcont_v := linearMildSol_continuousOn (β := β) (γ := γ) hT.le ϕ hf
  have hcont_Av : ContinuousOn (fun t ↦ bbmLinearOp β γ ℓ (linearMildSol β γ ℓ ϕ f t))
      (Set.Icc 0 (0 + T)) := by
    rw [zero_add]; exact (bbmLinearOp β γ ℓ).continuous.comp_continuousOn hcont_v
  have hcont_If : ContinuousOn (fun t ↦ invHelmholtzSubTwo ℓ (f t)) (Set.Icc 0 (0 + T)) := by
    rw [zero_add]; exact (invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf
  have hAv_y : yNorm 0 T (fun t ↦ bbmLinearOp β γ ℓ (linearMildSol β γ ℓ ϕ f t)) ≤
      M * yNorm 0 T (linearMildSol β γ ℓ ϕ f) := by
    have hsup := supNormIcc_le (mul_nonneg hM.le (supNormIcc_nonneg 0 T (linearMildSol β γ ℓ ϕ f)))
      fun t ht ↦ (norm_bbmLinearOp_apply_le β γ ℓ _).trans <|
        mul_le_mul_of_nonneg_left (norm_le_supNormIcc (by rwa [zero_add]) ht) hM.le
    rw [yNorm_def, yNorm_def, mul_add]
    exact add_le_add hsup (l2NormIcc_bbmLinearOp_le hT.le hcont_v)
  have hIf_y : yNorm 0 T (fun t ↦ invHelmholtzSubTwo ℓ (f t)) = yNorm 0 T f := by
    rw [yNorm_def, yNorm_def, supNormIcc_def, supNormIcc_def, l2NormIcc_def, l2NormIcc_def]
    simp only [norm_invHelmholtzSubTwo]
  have hvt_y : yNorm 0 T (linearMildSolDeriv β γ ℓ ϕ f) ≤
      M * yNorm 0 T (linearMildSol β γ ℓ ϕ f) + yNorm 0 T f := by
    have htri := yNorm_add_le hcont_Av hcont_If
    rw [hIf_y] at htri; exact htri.trans (add_le_add hAv_y le_rfl)
  have hvt_sq : yNorm 0 T (linearMildSolDeriv β γ ℓ ϕ f) ^ 2 ≤
      2 * M ^ 2 * yNorm 0 T (linearMildSol β γ ℓ ϕ f) ^ 2 + 2 * yNorm 0 T f ^ 2 := by
    have hsq := pow_le_pow_left₀ (yNorm_nonneg _ _ _) hvt_y 2
    nlinarith [sq_nonneg (M * yNorm 0 T (linearMildSol β γ ℓ ϕ f) - yNorm 0 T f)]
  nlinarith [sq_nonneg ‖ϕ‖, sq_nonneg (yNorm 0 T f)]

end LinearEstimates

end Papers.arxiv_2607_23431
