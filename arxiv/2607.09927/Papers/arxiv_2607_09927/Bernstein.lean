module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krit Grover, "A λ-Resonance Theorem for
   Constrained QAOA: Spectral Structure and Recurrence Bounds", arXiv:2607.09927,
   https://arxiv.org/abs/2607.09927, DOI: https://doi.org/10.1088/2058-9565/aebe5b. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic

/-!
# Bernstein's Inequality for Entire Functions of Exponential Type

Proves Lemma 2 (`lem:bernstein`, citing Boas, *Entire Functions*, Ch. 11) of Krit Grover,
*A λ-Resonance Theorem for Constrained QAOA: Spectral Structure and Recurrence Bounds*
(`arXiv:2607.09927`), unconditionally under standard Lean axioms via the Phragmén–Lindelöf
principle and the Riesz interpolation formula on expanding square contours.

## Main definitions

* `Papers.arxiv_2607_09927.IsExponentialType` — entire function of exponential type at most `σ`.

## Main results

* `Papers.arxiv_2607_09927.isExponentialType_of_im_bound` — exponential bound in `|Im z|` implies
  `IsExponentialType`.
* `Papers.arxiv_2607_09927.IsExponentialType.norm_le_mul_exp_im` — Phragmén–Lindelöf bound on `ℂ`.
* `Papers.arxiv_2607_09927.bernstein_deriv_bound` — pointwise Bernstein inequality (Lemma 2).
* `Papers.arxiv_2607_09927.bernstein_sSup_deriv_le` — supremum Bernstein inequality (Lemma 2).
* `Papers.arxiv_2607_09927.bernstein_iteratedDeriv_bound` — iterated `k`-th derivative bound.
* `Papers.arxiv_2607_09927.bernstein_second_deriv_bound` — second-derivative bound (Lemma 2).
-/

public section

namespace Papers.arxiv_2607_09927

open Complex Filter MeasureTheory Set Topology

/-! ### Exponential type and Phragmén–Lindelöf half-plane bound -/

/-- An entire function `f : ℂ → ℂ` has exponential type at most `σ` if for every `ε > 0` there
exists `C` such that `‖f z‖ ≤ C * exp ((σ + ε) * ‖z‖)` for all `z : ℂ`. -/
def IsExponentialType (f : ℂ → ℂ) (σ : ℝ) : Prop :=
  Differentiable ℂ f ∧ ∀ ε > 0, ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp ((σ + ε) * ‖z‖)

/-- Exponential growth in the imaginary direction `‖f z‖ ≤ C * exp (σ * |z.im|)` with `σ ≥ 0`
implies `IsExponentialType f σ`. -/
theorem isExponentialType_of_im_bound {f : ℂ → ℂ} {σ C : ℝ} (hσ : 0 ≤ σ)
    (hf : Differentiable ℂ f) (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * |z.im|)) :
    IsExponentialType f σ := by
  refine ⟨hf, fun ε hε ↦ ⟨C, fun z ↦ ?_⟩⟩
  refine (hbound z).trans ?_
  have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z])) hC

private theorem norm_le_mul_exp_im_upper {f : ℂ → ℂ} {σ M : ℝ} (hσ : 0 ≤ σ)
    (hf : IsExponentialType f σ) (hb : ∀ x : ℝ, ‖f x‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖f z‖ ≤ M * Real.exp (σ * z.im) := by
  suffices hε : ∀ ε > 0, ‖f z‖ ≤ M * Real.exp ((σ + ε) * z.im) by
    have h1 : Continuous (fun ε : ℝ ↦ M * Real.exp ((σ + ε) * z.im)) := by fun_prop
    have htend : Tendsto (fun ε : ℝ ↦ M * Real.exp ((σ + ε) * z.im))
        (𝓝[>] (0 : ℝ)) (𝓝 (M * Real.exp (σ * z.im))) := by
      simpa [add_zero] using (h1.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε0 ↦ hε ε hε0)
  intro ε hε
  obtain ⟨C, hC⟩ := hf.2 (ε / 2) (half_pos hε)
  set C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hC_le : ∀ w : ℂ, ‖f w‖ ≤ C₀ * Real.exp ((σ + ε / 2) * ‖w‖) := fun w ↦
    (hC w).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
  let g : ℂ → ℂ := fun w ↦ Complex.exp (I * ((σ + ε : ℝ) : ℂ) * w) * f w
  have hg_diff : Differentiable ℂ g := by
    have h1 : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (I * ((σ + ε : ℝ) : ℂ) * w)) := by
      fun_prop
    exact h1.mul hf.1
  have hg_norm : ∀ w : ℂ, ‖g w‖ = Real.exp (-(σ + ε) * w.im) * ‖f w‖ := by
    intro w
    simp only [g, norm_mul, Complex.norm_exp]
    congr 2
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hg_re : ∀ x : ℝ, ‖g x‖ ≤ M := by
    intro x
    rw [hg_norm]
    simpa using hb x
  have hg_im : ∀ y : ℝ, 0 ≤ y → ‖g (y * I)‖ ≤ C₀ := by
    intro y hy
    rw [hg_norm]
    have hyim : ((y : ℂ) * I).im = y := by simp
    have hynorm : ‖(y : ℂ) * I‖ = y := by simp [abs_of_nonneg hy]
    rw [hyim]
    calc Real.exp (-(σ + ε) * y) * ‖f (y * I)‖
        ≤ Real.exp (-(σ + ε) * y) * (C₀ * Real.exp ((σ + ε / 2) * ‖(y : ℂ) * I‖)) := by
          gcongr; exact hC_le _
      _ = C₀ * Real.exp (-(ε / 2) * y) := by
          rw [hynorm, ← mul_assoc, mul_comm (Real.exp _) C₀, mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ C₀ * Real.exp 0 := by gcongr; nlinarith
      _ = C₀ := by simp
  have hg_growth : ∀ (s : Set ℂ), (∀ w ∈ s, 0 ≤ w.im) →
      ∃ c < (2 : ℝ), ∃ B,
        g =O[Bornology.cobounded ℂ ⊓ 𝓟 s] fun w ↦ Real.exp (B * ‖w‖ ^ c) := by
    intro s hs
    refine ⟨1, by norm_num, σ + ε / 2, Asymptotics.IsBigO.of_bound C₀ ?_⟩
    filter_upwards [inf_le_right (a := Bornology.cobounded ℂ) (b := 𝓟 s)
      (Filter.mem_principal_self s)] with w hw
    rw [hg_norm, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
    have h1 : Real.exp (-(σ + ε) * w.im) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs w hw])
    calc Real.exp (-(σ + ε) * w.im) * ‖f w‖
        ≤ 1 * (C₀ * Real.exp ((σ + ε / 2) * ‖w‖)) := by
          gcongr; exact hC_le w
      _ = C₀ * Real.exp ((σ + ε / 2) * ‖w‖) := one_mul _
  set K : ℝ := max M C₀
  have hQ1 : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → ‖g w‖ ≤ K := by
    intro w hre him
    exact PhragmenLindelof.quadrant_I hg_diff.diffContOnCl
      (hg_growth (Ioi 0 ×ℂ Ioi 0) fun u hu ↦ le_of_lt hu.2)
      (fun x _ ↦ (hg_re x).trans (le_max_left M C₀))
      (fun y hy ↦ (hg_im y hy).trans (le_max_right M C₀))
      hre him
  have hQ2 : ∀ w : ℂ, w.re ≤ 0 → 0 ≤ w.im → ‖g w‖ ≤ K := by
    intro w hre him
    exact PhragmenLindelof.quadrant_II hg_diff.diffContOnCl
      (hg_growth (Iio 0 ×ℂ Ioi 0) fun u hu ↦ le_of_lt hu.2)
      (fun x _ ↦ (hg_re x).trans (le_max_left M C₀))
      (fun y hy ↦ (hg_im y hy).trans (le_max_right M C₀))
      hre him
  have hbdd : Bornology.IsBounded (g '' {w : ℂ | 0 < w.im}) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨K, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases le_total 0 w.re with h | h
    · exact hQ1 w h (le_of_lt hw)
    · exact hQ2 w h (le_of_lt hw)
  have hbound_uhp := TauCeti.PhragmenLindelof.upper_half_plane_of_isBounded
    hg_diff.diffContOnCl hbdd hg_re hz
  rw [hg_norm] at hbound_uhp
  calc ‖f z‖
      = Real.exp ((σ + ε) * z.im) * (Real.exp (-(σ + ε) * z.im) * ‖f z‖) := by
        rw [← mul_assoc, ← Real.exp_add]
        have hzero : (σ + ε) * z.im + -(σ + ε) * z.im = 0 := by ring
        rw [hzero, Real.exp_zero, one_mul]
    _ ≤ Real.exp ((σ + ε) * z.im) * M := by gcongr
    _ = M * Real.exp ((σ + ε) * z.im) := mul_comm _ _

/-- Phragmén–Lindelöf bound: an entire function of exponential type `σ ≥ 0` bounded by `M` on `ℝ`
satisfies `‖f z‖ ≤ M * exp (σ * |z.im|)` on all of `ℂ`. -/
theorem IsExponentialType.norm_le_mul_exp_im {f : ℂ → ℂ} {σ M : ℝ} (hσ : 0 ≤ σ)
    (hf : IsExponentialType f σ) (hb : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) :
    ‖f z‖ ≤ M * Real.exp (σ * |z.im|) := by
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]
    exact norm_le_mul_exp_im_upper hσ hf hb hz
  · have hneg : IsExponentialType (fun w ↦ f (-w)) σ := by
      refine ⟨hf.1.comp differentiable_neg, fun ε hε ↦ ?_⟩
      obtain ⟨C, hC⟩ := hf.2 ε hε
      exact ⟨C, fun w ↦ by simpa [norm_neg] using hC (-w)⟩
    have hbneg : ∀ x : ℝ, ‖f (-(x : ℂ))‖ ≤ M := fun x ↦ by
      simpa [Complex.ofReal_neg] using hb (-x)
    have hres := norm_le_mul_exp_im_upper hσ hneg hbneg (z := -z) (by simp [hz])
    simpa [abs_of_nonpos hz] using hres

/-! ### Rectangle contour integrals for the Riesz interpolation formula -/

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t : ℝ in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t : ℝ in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      have heq : (fun t ↦ ∑ j ∈ s, f j t) = ∑ j ∈ s, f j := by ext t; simp [Finset.sum_apply]
      rw [heq]
      exact IntervalIntegrable.sum s hfs
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int, ih hfs]

private lemma continuousAt_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private noncomputable def rectIntegral (h : ℂ → ℂ) (N : ℕ) : ℂ :=
  (∫ x : ℝ in (-(N : ℝ))..(N : ℝ), h (x - (N : ℂ) * I)) -
  (∫ x : ℝ in (-(N : ℝ))..(N : ℝ), h (x + (N : ℂ) * I)) +
  I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ), h ((N : ℂ) + y * I)) -
  I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ), h (-(N : ℂ) + y * I))

private lemma rectIntegral_eq_mathlib (h : ℂ → ℂ) (N : ℕ) :
    rectIntegral h N =
      (∫ x : ℝ in (-(N : ℂ) - (N : ℂ) * I).re..((N : ℂ) + (N : ℂ) * I).re,
        h (x + (-(N : ℂ) - (N : ℂ) * I).im * I)) -
      (∫ x : ℝ in (-(N : ℂ) - (N : ℂ) * I).re..((N : ℂ) + (N : ℂ) * I).re,
        h (x + ((N : ℂ) + (N : ℂ) * I).im * I)) +
      I • (∫ y : ℝ in (-(N : ℂ) - (N : ℂ) * I).im..((N : ℂ) + (N : ℂ) * I).im,
        h (((N : ℂ) + (N : ℂ) * I).re + y * I)) -
      I • (∫ y : ℝ in (-(N : ℂ) - (N : ℂ) * I).im..((N : ℂ) + (N : ℂ) * I).im,
        h ((-(N : ℂ) - (N : ℂ) * I).re + y * I)) := by
  simp [rectIntegral, sub_eq_add_neg, smul_eq_mul]

private lemma rectIntegral_sub {f g : ℂ → ℂ} {N : ℕ}
    (hf1 : IntervalIntegrable (fun x : ℝ ↦ f (x - (N : ℂ) * I)) volume (-(N : ℝ)) N)
    (hg1 : IntervalIntegrable (fun x : ℝ ↦ g (x - (N : ℂ) * I)) volume (-(N : ℝ)) N)
    (hf2 : IntervalIntegrable (fun x : ℝ ↦ f (x + (N : ℂ) * I)) volume (-(N : ℝ)) N)
    (hg2 : IntervalIntegrable (fun x : ℝ ↦ g (x + (N : ℂ) * I)) volume (-(N : ℝ)) N)
    (hf3 : IntervalIntegrable (fun y : ℝ ↦ f ((N : ℂ) + y * I)) volume (-(N : ℝ)) N)
    (hg3 : IntervalIntegrable (fun y : ℝ ↦ g ((N : ℂ) + y * I)) volume (-(N : ℝ)) N)
    (hf4 : IntervalIntegrable (fun y : ℝ ↦ f (-(N : ℂ) + y * I)) volume (-(N : ℝ)) N)
    (hg4 : IntervalIntegrable (fun y : ℝ ↦ g (-(N : ℂ) + y * I)) volume (-(N : ℝ)) N) :
    rectIntegral (fun z ↦ f z - g z) N = rectIntegral f N - rectIntegral g N := by
  simp only [rectIntegral, intervalIntegral.integral_sub hf1 hg1,
    intervalIntegral.integral_sub hf2 hg2, intervalIntegral.integral_sub hf3 hg3,
    intervalIntegral.integral_sub hf4 hg4]
  ring

private lemma rectIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (N : ℕ) :
    rectIntegral (fun z ↦ c * f z) N = c * rectIntegral f N := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

private lemma rectIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (N : ℕ)
    (h1 : ∀ i ∈ s, IntervalIntegrable (fun x : ℝ ↦ f i (x - (N : ℂ) * I)) volume (-(N : ℝ)) N)
    (h2 : ∀ i ∈ s, IntervalIntegrable (fun x : ℝ ↦ f i (x + (N : ℂ) * I)) volume (-(N : ℝ)) N)
    (h3 : ∀ i ∈ s, IntervalIntegrable (fun y : ℝ ↦ f i ((N : ℂ) + y * I)) volume (-(N : ℝ)) N)
    (h4 : ∀ i ∈ s, IntervalIntegrable (fun y : ℝ ↦ f i (-(N : ℂ) + y * I)) volume (-(N : ℝ)) N) :
    rectIntegral (fun z ↦ ∑ i ∈ s, f i z) N = ∑ i ∈ s, rectIntegral (f i) N := by
  simp only [rectIntegral, intervalIntegral_finset_sum s _ _ _ h1,
    intervalIntegral_finset_sum s _ _ _ h2, intervalIntegral_finset_sum s _ _ _ h3,
    intervalIntegral_finset_sum s _ _ _ h4, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

private lemma integral_div_sq_add_sq {H a b : ℝ} (hH : 0 < H) :
    ∫ t : ℝ in a..b, H / (t ^ 2 + H ^ 2) = Real.arctan (b / H) - Real.arctan (a / H) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Real.arctan (x / H)) (H / (t ^ 2 + H ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x / H) (1 / H) t := (hasDerivAt_id t).div_const H
    have h2 := h1.arctan
    convert h2 using 1
    field_simp [hH.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ H / (t ^ 2 + H ^ 2)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact continuous_const.div (by fun_prop) (fun t ↦ by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integral_odd_div_sq_add_sq (H c : ℝ) :
    ∫ y : ℝ in (-H)..H, y / (c ^ 2 + y ^ 2) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -H) (b := H)
    (f := fun y : ℝ ↦ y / (c ^ 2 + y ^ 2))
  simp only [neg_neg, neg_div, neg_sq, intervalIntegral.integral_neg] at h
  linarith

private lemma rectIntegral_inv_sub {c : ℝ} {N : ℕ} (hc : |c| < (N : ℝ)) :
    rectIntegral (fun z ↦ (z - (c : ℂ))⁻¹) N = 2 * (Real.pi : ℂ) * I := by
  have hN : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (abs_nonneg c) hc
  have hNne : (N : ℝ) ≠ 0 := hN.ne'
  have ha_neg : -(N : ℝ) - c < 0 := by linarith [(abs_lt.mp hc).1]
  have hb_pos : 0 < (N : ℝ) - c := by linarith [(abs_lt.mp hc).2]
  have hne_bot : ∀ x : ℝ, ((x : ℂ) - (N : ℂ) * I - (c : ℂ)) ≠ 0 := by
    intro x h0
    have him : -(N : ℝ) = 0 := by simpa using congr_arg Complex.im h0
    linarith
  have hne_top : ∀ x : ℝ, ((x : ℂ) + (N : ℂ) * I - (c : ℂ)) ≠ 0 := by
    intro x h0
    have him : (N : ℝ) = 0 := by simpa using congr_arg Complex.im h0
    linarith
  -- Bottom minus top integral
  have hbt : (∫ x : ℝ in (-(N : ℝ))..(N : ℝ), ((x : ℂ) - (N : ℂ) * I - c)⁻¹) -
      (∫ x : ℝ in (-(N : ℝ))..(N : ℝ), ((x : ℂ) + (N : ℂ) * I - c)⁻¹) =
      2 * I * ((Real.arctan (((N : ℝ) - c) / N) - Real.arctan ((-(N : ℝ) - c) / N) : ℝ) : ℂ) := by
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) - (N : ℂ) * I - c)⁻¹)
        volume (-(N : ℝ)) N :=
      (Continuous.inv₀ (by fun_prop) hne_bot).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + (N : ℂ) * I - c)⁻¹)
        volume (-(N : ℝ)) N :=
      (Continuous.inv₀ (by fun_prop) hne_top).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hpt : ∀ x : ℝ, ((x : ℂ) - (N : ℂ) * I - c)⁻¹ - ((x : ℂ) + (N : ℂ) * I - c)⁻¹ =
        (2 * I) * (((N : ℝ) / ((x - c) ^ 2 + (N : ℝ) ^ 2) : ℝ) : ℂ) := by
      intro x
      have h1 := hne_bot x
      have h2 := hne_top x
      have h3 : ((x : ℂ) - (c : ℂ)) ^ 2 + (N : ℂ) ^ 2 ≠ 0 := by
        have hpos : (0 : ℝ) < (x - c) ^ 2 + (N : ℝ) ^ 2 := by positivity
        exact_mod_cast hpos.ne'
      push_cast
      rw [inv_sub_inv h1 h2]
      have hmul : ((x : ℂ) - (N : ℂ) * I - (c : ℂ)) * ((x : ℂ) + (N : ℂ) * I - (c : ℂ)) =
          ((x : ℂ) - (c : ℂ)) ^ 2 + (N : ℂ) ^ 2 := by
        ring_nf; simp
      rw [hmul]
      field_simp [h3]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ (N : ℝ) / (t ^ 2 + (N : ℝ) ^ 2)) c]
    exact integral_div_sq_add_sq hN
  -- Right side integral
  have hright : I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ), ((N : ℂ) + y * I - c)⁻¹) =
      2 * I * ((Real.arctan ((N : ℝ) / ((N : ℝ) - c)) : ℝ) : ℂ) := by
    set d : ℝ := (N : ℝ) - c
    have hd : 0 < d := hb_pos
    have hpt : ∀ y : ℝ, ((N : ℂ) + y * I - c)⁻¹ =
        (((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ) - I * ((y / (d ^ 2 + y ^ 2) : ℝ) : ℂ)) := by
      intro y
      have hNc : (N : ℂ) + y * I - c = (d : ℂ) + y * I := by
        simp only [d, Complex.ofReal_sub, Complex.ofReal_natCast]; ring
      rw [hNc]
      have h1 : (d : ℂ) + y * I ≠ 0 := fun h0 ↦
        hd.ne' (by simpa using congr_arg Complex.re h0)
      have h3 : (d : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        have hpos : (0 : ℝ) < d ^ 2 + y ^ 2 := by positivity
        exact_mod_cast hpos.ne'
      have h2 : (y : ℂ) ^ 2 + (d : ℂ) ^ 2 ≠ 0 := by rw [add_comm]; exact h3
      push_cast
      apply inv_eq_of_mul_eq_one_right
      field_simp [h2, h3]
      ring_nf; simp; ring
    simp_rw [hpt]
    have hintA : IntervalIntegrable (fun y : ℝ ↦ ((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ))
        volume (-(N : ℝ)) N :=
      (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun y ↦ by positivity)).intervalIntegrable _ _
    have hintB : IntervalIntegrable (fun y : ℝ ↦ I * ((y / (d ^ 2 + y ^ 2) : ℝ) : ℂ))
        volume (-(N : ℝ)) N :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) fun y ↦ by positivity))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hintA hintB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_odd_div_sq_add_sq N d, integral_div_sq_add_sq hd]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, neg_div, Real.arctan_neg, sub_neg_eq_add]
    push_cast
    ring
  -- Left side integral
  have hleft : I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ), (-(N : ℂ) + y * I - c)⁻¹) =
      -(2 * I * ((Real.arctan ((N : ℝ) / ((N : ℝ) + c)) : ℝ) : ℂ)) := by
    set d : ℝ := (N : ℝ) + c
    have hd : 0 < d := by linarith
    have hpt : ∀ y : ℝ, (-(N : ℂ) + y * I - c)⁻¹ =
        -(((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ) + I * ((y / (d ^ 2 + y ^ 2) : ℝ) : ℂ)) := by
      intro y
      have hNc : -(N : ℂ) + y * I - c = -(d : ℂ) + y * I := by
        simp only [d, Complex.ofReal_add, Complex.ofReal_natCast]; ring
      rw [hNc]
      have h1 : -(d : ℂ) + y * I ≠ 0 := fun h0 ↦
        (neg_ne_zero.mpr hd.ne') (by simpa using congr_arg Complex.re h0)
      have h3 : (d : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        have hpos : (0 : ℝ) < d ^ 2 + y ^ 2 := by positivity
        exact_mod_cast hpos.ne'
      have h2 : (y : ℂ) ^ 2 + (d : ℂ) ^ 2 ≠ 0 := by rw [add_comm]; exact h3
      push_cast
      apply inv_eq_of_mul_eq_one_right
      field_simp [h2, h3]
      ring_nf; simp; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_neg]
    have hintA : IntervalIntegrable (fun y : ℝ ↦ ((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ))
        volume (-(N : ℝ)) N :=
      (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun y ↦ by positivity)).intervalIntegrable _ _
    have hintB : IntervalIntegrable (fun y : ℝ ↦ I * ((y / (d ^ 2 + y ^ 2) : ℝ) : ℂ))
        volume (-(N : ℝ)) N :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) fun y ↦ by positivity))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hintA hintB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_odd_div_sq_add_sq N d, integral_div_sq_add_sq hd]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, neg_div, Real.arctan_neg, sub_neg_eq_add]
    push_cast
    ring
  -- Combine all four sides using `arctan x + arctan x⁻¹ = π / 2`
  rw [rectIntegral, hbt, hright, hleft]
  have h1 : Real.arctan (((N : ℝ) - c) / N) + Real.arctan ((N : ℝ) / ((N : ℝ) - c)) =
      Real.pi / 2 := by
    have hpos : 0 < ((N : ℝ) - c) / N := div_pos hb_pos hN
    have hinv : ((N : ℝ) / ((N : ℝ) - c)) = (((N : ℝ) - c) / N)⁻¹ := by
      field_simp [hNne, hb_pos.ne']
    rw [hinv, Real.arctan_inv_of_pos hpos]
    ring
  have h2 : -Real.arctan ((-(N : ℝ) - c) / N) + Real.arctan ((N : ℝ) / ((N : ℝ) + c)) =
      Real.pi / 2 := by
    have hpos : 0 < ((N : ℝ) + c) / N := div_pos (by linarith) hN
    have hneg : (-(N : ℝ) - c) / N = -(((N : ℝ) + c) / N) := by ring
    have hinv : (N : ℝ) / ((N : ℝ) + c) = (((N : ℝ) + c) / N)⁻¹ := by
      field_simp [hNne, (by linarith : (0 : ℝ) < (N : ℝ) + c).ne']
    rw [hneg, Real.arctan_neg, neg_neg, hinv, Real.arctan_inv_of_pos hpos]
    ring
  have hsum : (Real.arctan (((N : ℝ) - c) / N) - Real.arctan ((-(N : ℝ) - c) / N) +
      Real.arctan ((N : ℝ) / ((N : ℝ) - c)) + Real.arctan ((N : ℝ) / ((N : ℝ) + c))) = Real.pi := by
    linarith
  have hsumC : ((Real.arctan (((N : ℝ) - c) / N) - Real.arctan ((-(N : ℝ) - c) / N) +
      Real.arctan ((N : ℝ) / ((N : ℝ) - c)) + Real.arctan ((N : ℝ) / ((N : ℝ) + c)) : ℝ) : ℂ) =
      (Real.pi : ℂ) := by exact_mod_cast hsum
  calc 2 * I * ↑(Real.arctan (((N : ℝ) - c) / N) - Real.arctan ((-(N : ℝ) - c) / N)) +
        2 * I * ↑(Real.arctan ((N : ℝ) / ((N : ℝ) - c))) -
        -(2 * I * ↑(Real.arctan ((N : ℝ) / ((N : ℝ) + c))))
      = 2 * I * ((Real.arctan (((N : ℝ) - c) / N) - Real.arctan ((-(N : ℝ) - c) / N) +
          Real.arctan ((N : ℝ) / ((N : ℝ) - c)) +
          Real.arctan ((N : ℝ) / ((N : ℝ) + c)) : ℝ) : ℂ) := by
        push_cast; ring
    _ = 2 * I * (Real.pi : ℂ) := by rw [hsumC]
    _ = 2 * (Real.pi : ℂ) * I := by ring

private lemma rectIntegral_inv_sq {N : ℕ} (hN : 0 < N) :
    rectIntegral (fun z ↦ (z ^ 2)⁻¹) N = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have horiz : ∀ (b : ℝ), b ≠ 0 →
      ∫ x : ℝ in (-(N : ℝ))..(N : ℝ), (((x : ℂ) + b * I) ^ 2)⁻¹ =
        -(((N : ℂ) + b * I)⁻¹) - (-((-(N : ℂ) + b * I)⁻¹)) := by
    intro b hb
    have hne : ∀ x : ℝ, (x : ℂ) + b * I ≠ 0 := by
      intro x h0; exact hb (by simpa using congr_arg Complex.im h0)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -(((x : ℂ) + b * I)⁻¹))
      (f' := fun x : ℝ ↦ (((x : ℂ) + b * I) ^ 2)⁻¹)
      (a := -(N : ℝ)) (b := (N : ℝ))
      (fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + b * I) 1 x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((b : ℂ) * I)
        have h2 := (h1.inv (hne x)).neg
        convert h2 using 1
        field_simp [hne x])
      ((Continuous.inv₀ (by fun_prop) fun x ↦ pow_ne_zero 2 (hne x)).intervalIntegrable _ _)
    simpa using h
  have vert : ∀ (a : ℝ), a ≠ 0 →
      I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ), (((a : ℂ) + y * I) ^ 2)⁻¹) =
        -(((a : ℂ) + (N : ℂ) * I)⁻¹) - (-(((a : ℂ) - (N : ℂ) * I)⁻¹)) := by
    intro a ha
    have hne : ∀ y : ℝ, (a : ℂ) + y * I ≠ 0 := by
      intro y h0; exact ha (by simpa using congr_arg Complex.re h0)
    have hint : ∫ y : ℝ in (-(N : ℝ))..(N : ℝ), (((a : ℂ) + y * I) ^ 2)⁻¹ =
        (I * (((a : ℂ) + (N : ℂ) * I)⁻¹)) - (I * (((a : ℂ) - (N : ℂ) * I)⁻¹)) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ ↦ I * (((a : ℂ) + y * I)⁻¹))
        (f' := fun y : ℝ ↦ (((a : ℂ) + y * I) ^ 2)⁻¹)
        (a := -(N : ℝ)) (b := (N : ℝ))
        (fun y _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * I) I y := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (a : ℂ)
          have h2 := (h1.inv (hne y)).const_mul I
          convert h2 using 1
          field_simp [hne y]
          simp)
        ((Continuous.inv₀ (by fun_prop) fun y ↦ pow_ne_zero 2 (hne y)).intervalIntegrable _ _)
      simpa [sub_eq_add_neg] using h
    rw [hint]
    have hI2 : I * I = -1 := Complex.I_mul_I
    calc I * (I * ((a : ℂ) + (N : ℂ) * I)⁻¹ - I * ((a : ℂ) - (N : ℂ) * I)⁻¹)
        = (I * I) * ((a : ℂ) + (N : ℂ) * I)⁻¹ - (I * I) * ((a : ℂ) - (N : ℂ) * I)⁻¹ := by ring
      _ = -((a : ℂ) + (N : ℂ) * I)⁻¹ - -((a : ℂ) - (N : ℂ) * I)⁻¹ := by rw [hI2]; ring
  have h1 : ∫ x : ℝ in (-(N : ℝ))..(N : ℝ), (((x : ℂ) - (N : ℂ) * I) ^ 2)⁻¹ =
      -(((N : ℂ) - (N : ℂ) * I)⁻¹) - (-((-(N : ℂ) - (N : ℂ) * I)⁻¹)) := by
    simpa [sub_eq_add_neg] using horiz (-(N : ℝ)) (neg_ne_zero.mpr hNpos.ne')
  have h2 : ∫ x : ℝ in (-(N : ℝ))..(N : ℝ), (((x : ℂ) + (N : ℂ) * I) ^ 2)⁻¹ =
      -(((N : ℂ) + (N : ℂ) * I)⁻¹) - (-((-(N : ℂ) + (N : ℂ) * I)⁻¹)) := by
    simpa using horiz (N : ℝ) hNpos.ne'
  have h3 : I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ), (((N : ℂ) + y * I) ^ 2)⁻¹) =
      -(((N : ℂ) + (N : ℂ) * I)⁻¹) - (-(((N : ℂ) - (N : ℂ) * I)⁻¹)) := by
    simpa using vert (N : ℝ) hNpos.ne'
  have h4 : I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ), ((-(N : ℂ) + y * I) ^ 2)⁻¹) =
      -((-(N : ℂ) + (N : ℂ) * I)⁻¹) - (-((-(N : ℂ) - (N : ℂ) * I)⁻¹)) := by
    simpa using vert (-(N : ℝ)) (neg_ne_zero.mpr hNpos.ne')
  simp only [rectIntegral, h1, h2, h3, h4]
  ring

/-! ### Riesz interpolation formula via Cauchy's theorem on squares -/

private lemma cos_pi_mul_eq_zero_iff (z : ℂ) :
    Complex.cos ((Real.pi : ℂ) * z) = 0 ↔ ∃ k : ℤ, z = ((k : ℝ) + 1 / 2 : ℂ) := by
  rw [Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ hpi
    rw [hk]
    push_cast
    ring
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private lemma norm_cos_pi_horiz {N : ℕ} (hN : 1 ≤ N) (x : ℝ) (s : ℝ) (hs : |s| = (N : ℝ)) :
    (1 / 4 : ℝ) * Real.exp (Real.pi * N) ≤ ‖Complex.cos ((Real.pi : ℂ) * (x + s * I))‖ := by
  have harg : (Real.pi : ℂ) * (x + s * I) = (Real.pi * x : ℝ) + (Real.pi * s : ℝ) * I := by
    push_cast; ring
  rw [harg, Complex.cos]
  set w : ℂ := ((Real.pi * x : ℝ) + (Real.pi * s : ℝ) * I) * I
  have h1 : ‖Complex.exp w‖ = Real.exp (-(Real.pi * s)) := by
    rw [Complex.norm_exp]; congr 1
    simp [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have h2 : ‖Complex.exp (-w)‖ = Real.exp (Real.pi * s) := by
    rw [Complex.norm_exp]; congr 1
    simp [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hrev : |Real.exp (Real.pi * s) - Real.exp (-(Real.pi * s))| / 2 ≤
      ‖(Complex.exp w + Complex.exp (-w)) / 2‖ := by
    rw [norm_div, Complex.norm_ofNat]
    gcongr
    have htr := abs_norm_sub_norm_le (Complex.exp (-w)) (-Complex.exp w)
    rw [sub_neg_eq_add, add_comm, norm_neg, h1, h2] at htr
    exact htr
  have hpiN : (1 : ℝ) ≤ Real.pi * N := by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    nlinarith [Real.two_le_pi]
  have hexp_ge : 2 ≤ Real.exp (2 * (Real.pi * N)) := by
    linarith [Real.add_one_le_exp (2 * (Real.pi * N))]
  have hsinh : (1 / 2 : ℝ) * Real.exp (Real.pi * N) ≤
      Real.exp (Real.pi * N) - Real.exp (-(Real.pi * N)) := by
    have hpos : 0 < Real.exp (Real.pi * N) := Real.exp_pos _
    have hprod : Real.exp (-(Real.pi * N)) * Real.exp (Real.pi * N) = 1 := by
      rw [← Real.exp_add]; simp
    have hsq : Real.exp (Real.pi * N) * Real.exp (Real.pi * N) = Real.exp (2 * (Real.pi * N)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hinv : Real.exp (-(Real.pi * N)) ≤ (1 / 2 : ℝ) * Real.exp (Real.pi * N) := by
      nlinarith [hprod, hsq, hexp_ge, hpos]
    linarith
  have habs_eq : |Real.exp (Real.pi * s) - Real.exp (-(Real.pi * s))| =
      Real.exp (Real.pi * N) - Real.exp (-(Real.pi * N)) := by
    rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
    · rw [abs_of_nonneg]
      have : Real.exp (-(Real.pi * N)) ≤ Real.exp (Real.pi * N) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    · rw [mul_neg, neg_neg, abs_sub_comm, abs_of_nonneg]
      have : Real.exp (-(Real.pi * N)) ≤ Real.exp (Real.pi * N) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
  rw [habs_eq] at hrev
  have hnegw : -((Real.pi * x : ℝ) + (Real.pi * s : ℝ) * I) * I = -w := by
    simp only [w]; ring
  rw [hnegw]
  linarith

private lemma norm_cos_pi_vert (m : ℤ) (y : ℝ) :
    (1 / 2 : ℝ) * Real.exp (Real.pi * |y|) ≤ ‖Complex.cos ((Real.pi : ℂ) * ((m : ℂ) + y * I))‖ := by
  have harg : (Real.pi : ℂ) * ((m : ℂ) + y * I) = (m : ℂ) * Real.pi + (Real.pi * y : ℝ) * I := by
    push_cast; ring
  rw [harg, Complex.cos_add]
  have hsin : Complex.sin ((m : ℂ) * Real.pi) = 0 := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
      Real.sin_int_mul_pi, Complex.ofReal_zero]
  rw [hsin, zero_mul, sub_zero, norm_mul]
  have hcos_m : ‖Complex.cos ((m : ℂ) * Real.pi)‖ = 1 := by
    have h1 : Complex.cos ((m : ℂ) * Real.pi) = ((Real.cos (m * Real.pi) : ℝ) : ℂ) := by
      simp [Complex.ofReal_cos]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, Real.cos_int_mul_pi]
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [zpow_add₀]
    · simp [zpow_add₀]
  rw [hcos_m, one_mul, Complex.cos_mul_I]
  have hcosh : Complex.cosh (Real.pi * y : ℝ) = ((Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
    simp [Complex.ofReal_cosh]
  rw [hcosh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    linarith [Real.exp_pos (-(Real.pi * y))]
  · rw [abs_of_nonpos hy, mul_neg]
    linarith [Real.exp_pos (Real.pi * y)]

private lemma norm_sin_pi_half_int (k : ℤ) :
    ‖Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ))‖ = 1 := by
  have h1 : (Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ) =
      (((k : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs,
    Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [zpow_add₀]
  · simp [zpow_add₀]

private lemma sin_pi_half_int_ne_zero (k : ℤ) :
    Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ)) ≠ 0 := by
  intro h0
  have := norm_sin_pi_half_int k
  rw [h0, norm_zero] at this
  norm_num at this

private lemma tendsto_pole_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    ∃ L : ℂ, Tendsto
      (fun z : ℂ ↦ f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) - f 0 / z ^ 2 - deriv f 0 / z)
      (𝓝[≠] 0) (𝓝 L) := by
  have hf_an : AnalyticAt ℂ f 0 := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf) 0 trivial
  have hg2_an : AnalyticAt ℂ (dslope (dslope f 0) 0) 0 := (hf_an.dslope 0).dslope 0
  have hcos_an : AnalyticAt ℂ (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z)) 0 :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (by fun_prop)) 0 trivial
  have hc2_an : AnalyticAt ℂ
      (dslope (dslope (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z)) 0) 0) 0 :=
    (hcos_an.dslope 0).dslope 0
  let g := dslope (dslope f 0) 0
  let c := dslope (dslope (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z)) 0) 0
  have hcos_d0 : deriv (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z)) 0 = 0 := by
    have hd : HasDerivAt (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z))
        (-Complex.sin ((Real.pi : ℂ) * 0) * (Real.pi : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).ccos
    simpa using hd.deriv
  have heq : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) - f 0 / z ^ 2 - deriv f 0 / z =
      (g z - (f 0 + deriv f 0 * z) * c z) / Complex.cos ((Real.pi : ℂ) * z) := by
    have hcos_ne : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.cos ((Real.pi : ℂ) * z) ≠ 0 :=
      hcos_an.continuousAt.eventually_ne (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hcos_ne] with z hz hcz
    have hz0 : z ≠ 0 := hz
    have hf_exp : f z = f 0 + deriv f 0 * z + z ^ 2 * g z := by
      have h1 : dslope f 0 z = (f z - f 0) / z := by
        rw [dslope_of_ne f hz0, slope_def_field]; simp
      have h2 : g z = (dslope f 0 z - dslope f 0 0) / z := by
        dsimp only [g]
        rw [dslope_of_ne (dslope f 0) hz0, slope_def_field]; simp
      rw [dslope_same, h1] at h2
      field_simp [hz0] at h2
      linear_combination -h2
    have hcos_exp : Complex.cos ((Real.pi : ℂ) * z) = 1 + z ^ 2 * c z := by
      have h1 : dslope (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w)) 0 z =
          (Complex.cos ((Real.pi : ℂ) * z) - 1) / z := by
        rw [dslope_of_ne _ hz0, slope_def_field]; simp
      have h2 : c z = (dslope (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w)) 0 z -
          dslope (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w)) 0 0) / z := by
        dsimp only [c]
        rw [dslope_of_ne _ hz0, slope_def_field]; simp
      rw [dslope_same, hcos_d0, h1] at h2
      field_simp [hz0] at h2
      linear_combination -h2
    have hnum : f z - (f 0 + deriv f 0 * z) * Complex.cos ((Real.pi : ℂ) * z) =
        z ^ 2 * (g z - (f 0 + deriv f 0 * z) * c z) := by
      rw [hf_exp, hcos_exp]; ring
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    have hmul : (f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) - f 0 / z ^ 2 - deriv f 0 / z) *
        (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) =
        (g z - (f 0 + deriv f 0 * z) * c z) / Complex.cos ((Real.pi : ℂ) * z) *
        (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) := by
      have hL : (f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) - f 0 / z ^ 2 - deriv f 0 / z) *
          (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) =
          f z - (f 0 + deriv f 0 * z) * Complex.cos ((Real.pi : ℂ) * z) := by
        rw [sub_mul, sub_mul, div_mul_cancel₀ _ (mul_ne_zero hz2 hcz)]
        have hA : f 0 / z ^ 2 * (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) =
            f 0 * Complex.cos ((Real.pi : ℂ) * z) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hz2]
        have hB : deriv f 0 / z * (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) =
            deriv f 0 * z * Complex.cos ((Real.pi : ℂ) * z) := by
          rw [sq, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hz0]
        rw [hA, hB]; ring
      have hR : (g z - (f 0 + deriv f 0 * z) * c z) / Complex.cos ((Real.pi : ℂ) * z) *
          (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) =
          z ^ 2 * (g z - (f 0 + deriv f 0 * z) * c z) := by
        rw [mul_comm (z ^ 2), ← mul_assoc, div_mul_cancel₀ _ hcz]; ring
      rw [hL, hR, hnum]
    exact mul_right_cancel₀ (mul_ne_zero hz2 hcz) hmul
  refine ⟨(g 0 - (f 0 + deriv f 0 * 0) * c 0) / Complex.cos ((Real.pi : ℂ) * 0), ?_⟩
  have hcont : ContinuousAt
      (fun z : ℂ ↦ (g z - (f 0 + deriv f 0 * z) * c z) / Complex.cos ((Real.pi : ℂ) * z)) 0 := by
    refine ContinuousAt.div ?_ hcos_an.continuousAt (by simp)
    exact hg2_an.continuousAt.sub
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul hc2_an.continuousAt)
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h ↦ h.symm)

private lemma tendsto_pole_half_int (f : ℂ → ℂ) (hf : Differentiable ℂ f) (k : ℤ) :
    let zk : ℂ := ((k : ℝ) + 1 / 2 : ℂ)
    ∃ L : ℂ, Tendsto
      (fun z : ℂ ↦ f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) +
        (f zk / ((Real.pi : ℂ) * zk ^ 2 * Complex.sin ((Real.pi : ℂ) * zk))) * (z - zk)⁻¹)
      (𝓝[≠] zk) (𝓝 L) := by
  intro zk
  have hzk_ne : zk ≠ 0 := by
    intro h0
    have hre : (k : ℝ) + 1 / 2 = 0 := by
      simpa [zk, Complex.ofReal_re] using congr_arg Complex.re h0
    have h2 : (2 * k + 1 : ℤ) = 0 := by
      have : ((2 * k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    omega
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * zk) ≠ 0 := sin_pi_half_int_ne_zero k
  have hcos_zk : Complex.cos ((Real.pi : ℂ) * zk) = 0 :=
    (cos_pi_mul_eq_zero_iff zk).mpr ⟨k, rfl⟩
  let q : ℂ → ℂ := fun z ↦ z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)
  have hq_an : AnalyticAt ℂ q zk :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (by fun_prop)) zk trivial
  have hf_an : AnalyticAt ℂ f zk :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf) zk trivial
  have hq_deriv : deriv q zk = -(Real.pi : ℂ) * zk ^ 2 * Complex.sin ((Real.pi : ℂ) * zk) := by
    have hd1 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * zk) zk := by
      simpa using hasDerivAt_pow 2 zk
    have hd2 : HasDerivAt (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z))
        (-Complex.sin ((Real.pi : ℂ) * zk) * (Real.pi : ℂ)) zk := by
      simpa using ((hasDerivAt_id zk).const_mul (Real.pi : ℂ)).ccos
    have hd : HasDerivAt q (2 * zk * Complex.cos ((Real.pi : ℂ) * zk) +
        zk ^ 2 * (-Complex.sin ((Real.pi : ℂ) * zk) * (Real.pi : ℂ))) zk := hd1.mul hd2
    rw [hd.deriv, hcos_zk]
    ring
  have hq_dne : dslope q zk zk ≠ 0 := by
    rw [dslope_same, hq_deriv]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hpi_ne) (pow_ne_zero 2 hzk_ne)) hsin_ne
  let r : ℂ → ℂ := dslope q zk
  let df : ℂ → ℂ := dslope f zk
  let dr : ℂ → ℂ := dslope r zk
  have hr_an : AnalyticAt ℂ r zk := hq_an.dslope zk
  have hdf_an : AnalyticAt ℂ df zk := hf_an.dslope zk
  have hdr_an : AnalyticAt ℂ dr zk := hr_an.dslope zk
  have heq : ∀ᶠ z in 𝓝[≠] zk,
      f z / q z + (f zk / ((Real.pi : ℂ) * zk ^ 2 * Complex.sin ((Real.pi : ℂ) * zk))) *
        (z - zk)⁻¹ =
      (df z * r zk - f zk * dr z) / (r z * r zk) := by
    have hr_ne : ∀ᶠ z in 𝓝 zk, r z ≠ 0 := hr_an.continuousAt.eventually_ne hq_dne
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hr_ne] with z hz hrz
    have hzzk : z - zk ≠ 0 := sub_ne_zero.mpr hz
    have hq_eq : q z = (z - zk) * r z := by
      have : r z = (q z - q zk) / (z - zk) := by
        dsimp only [r]
        rw [dslope_of_ne q hz, slope_def_field]
      have hq0 : q zk = 0 := by simp [q, hcos_zk]
      rw [hq0, sub_zero] at this
      field_simp [hzzk] at this
      linear_combination -this
    have hf_eq : f z = f zk + (z - zk) * df z := by
      have : df z = (f z - f zk) / (z - zk) := by
        dsimp only [df]
        rw [dslope_of_ne f hz, slope_def_field]
      field_simp [hzzk] at this
      linear_combination -this
    have hr_eq : r z = r zk + (z - zk) * dr z := by
      have : dr z = (r z - r zk) / (z - zk) := by
        dsimp only [dr]
        rw [dslope_of_ne r hz, slope_def_field]
      field_simp [hzzk] at this
      linear_combination -this
    have hrzk : r zk = -(Real.pi : ℂ) * zk ^ 2 * Complex.sin ((Real.pi : ℂ) * zk) := by
      dsimp only [r]
      rw [dslope_same, hq_deriv]
    have hdenom : (Real.pi : ℂ) * zk ^ 2 * Complex.sin ((Real.pi : ℂ) * zk) = -r zk := by
      rw [hrzk]; ring
    have hrzk_ne : r zk ≠ 0 := hq_dne
    have hmul : (f z / q z + (f zk / ((Real.pi : ℂ) * zk ^ 2 * Complex.sin ((Real.pi : ℂ) * zk))) *
          (z - zk)⁻¹) * ((z - zk) * r z * r zk) =
        ((df z * r zk - f zk * dr z) / (r z * r zk)) * ((z - zk) * r z * r zk) := by
      rw [hdenom, hq_eq]
      have hL1 : f z / ((z - zk) * r z) * ((z - zk) * r z * r zk) = f z * r zk := by
        rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hzzk hrz)]
      have hL2 : f zk / -r zk * (z - zk)⁻¹ * ((z - zk) * r z * r zk) = -f zk * r z := by
        have h1 : (z - zk)⁻¹ * ((z - zk) * r z * r zk) = r z * r zk := by
          rw [mul_assoc, ← mul_assoc (z - zk)⁻¹, inv_mul_cancel₀ hzzk, one_mul]
        rw [mul_assoc, h1, div_neg, neg_mul, mul_comm (r z), ← mul_assoc,
          div_mul_cancel₀ _ hrzk_ne, neg_mul]
      have hR : (df z * r zk - f zk * dr z) / (r z * r zk) * ((z - zk) * r z * r zk) =
          (z - zk) * (df z * r zk - f zk * dr z) := by
        rw [mul_assoc (z - zk), mul_comm (z - zk), ← mul_assoc,
          div_mul_cancel₀ _ (mul_ne_zero hrz hrzk_ne)]
        ring
      rw [add_mul, hL1, hL2, hR, hf_eq, hr_eq]
      ring
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hzzk hrz) hrzk_ne) hmul
  refine ⟨(df zk * r zk - f zk * dr zk) / (r zk * r zk), ?_⟩
  have hcont : ContinuousAt (fun z : ℂ ↦ (df z * r zk - f zk * dr z) / (r z * r zk)) zk := by
    refine ContinuousAt.div ?_ (hr_an.continuousAt.mul continuousAt_const)
      (mul_ne_zero hq_dne hq_dne)
    exact (hdf_an.continuousAt.mul continuousAt_const).sub
      (continuousAt_const.mul hdr_an.continuousAt)
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h ↦ h.symm)

private lemma riesz_rect_identity (f : ℂ → ℂ) (hf : Differentiable ℂ f) {N : ℕ} (hN : 1 ≤ N) :
    rectIntegral (fun z ↦ f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z))) N =
      2 * (Real.pi : ℂ) * I *
        (deriv f 0 - ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          f ((k : ℝ) + 1 / 2 : ℂ) /
            ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ) ^ 2 *
              Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ)))) := by
  classical
  let sK : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
  let pole : ℤ → ℂ := fun k ↦ ((k : ℝ) + 1 / 2 : ℂ)
  let coeff : ℤ → ℂ := fun k ↦
    f (pole k) / ((Real.pi : ℂ) * (pole k) ^ 2 * Complex.sin ((Real.pi : ℂ) * pole k))
  let S : Finset ℂ := insert 0 (sK.image pole)
  let rawH : ℂ → ℂ := fun z ↦
    f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) - f 0 * (z ^ 2)⁻¹ - deriv f 0 * z⁻¹ +
      ∑ k ∈ sK, coeff k * (z - pole k)⁻¹
  have hpole_lt : ∀ k ∈ sK, |((k : ℝ) + 1 / 2)| < (N : ℝ) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h1 : -(N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have h2 : (k : ℝ) ≤ (N : ℝ) - 1 := by
      have : k ≤ (N : ℤ) - 1 := by omega
      exact_mod_cast this
    rw [abs_lt]
    constructor <;> linarith
  have hnot_mem_S_of_cos_ne : ∀ z : ℂ, z ∈ (Set.uIcc (-(N : ℝ)) N) ×ℂ (Set.uIcc (-(N : ℝ)) N) →
      z ∉ (S : Set ℂ) → z ≠ 0 ∧ Complex.cos ((Real.pi : ℂ) * z) ≠ 0 := by
    intro z hz hnotS
    refine ⟨fun h0 ↦ hnotS (by simp [S, h0]), fun hcos ↦ hnotS ?_⟩
    obtain ⟨k, rfl⟩ := (cos_pi_mul_eq_zero_iff z).mp hcos
    have hre : (k : ℝ) + 1 / 2 ∈ Set.Icc (-(N : ℝ)) N := by
      have hN0 : -(N : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
      simpa [Set.uIcc_of_le hN0, Complex.ofReal_re] using hz.1
    have hk1 : -(N : ℤ) ≤ k := by
      by_contra hlt
      push Not at hlt
      have : (k : ℝ) ≤ -(N : ℝ) - 1 := by
        have : k ≤ -(N : ℤ) - 1 := by omega
        exact_mod_cast this
      linarith [hre.1]
    have hk2 : k < (N : ℤ) := by
      by_contra hge
      push Not at hge
      have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      linarith [hre.2]
    have hksK : k ∈ sK := Finset.mem_Ico.mpr ⟨hk1, hk2⟩
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem pole hksK))
  have hrawH_diff : ∀ z ∈ (Set.uIcc (-(N : ℝ)) N) ×ℂ (Set.uIcc (-(N : ℝ)) N),
      z ∉ (S : Set ℂ) → DifferentiableAt ℂ rawH z := by
    intro z hz hnotS
    obtain ⟨hz0, hcos⟩ := hnot_mem_S_of_cos_ne z hz hnotS
    have h1 : DifferentiableAt ℂ (fun w ↦ f w / (w ^ 2 * Complex.cos ((Real.pi : ℂ) * w))) z :=
      (hf z).div ((differentiableAt_pow 2).mul (by fun_prop))
        (mul_ne_zero (pow_ne_zero 2 hz0) hcos)
    have h2 : DifferentiableAt ℂ (fun w ↦ f 0 * (w ^ 2)⁻¹) z :=
      (differentiableAt_const _).mul ((differentiableAt_pow 2).inv (pow_ne_zero 2 hz0))
    have h3 : DifferentiableAt ℂ (fun w ↦ deriv f 0 * w⁻¹) z :=
      (differentiableAt_const _).mul (differentiableAt_id.inv hz0)
    have h4 : DifferentiableAt ℂ (fun w ↦ ∑ k ∈ sK, coeff k * (w - pole k)⁻¹) z := by
      refine DifferentiableAt.fun_sum fun k hk ↦ ?_
      have hne : z - pole k ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hnotS (by
        rw [hEq]
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem pole hk)))
      exact (differentiableAt_const _).mul
        ((differentiableAt_id.sub (differentiableAt_const _)).inv hne)
    exact ((h1.sub h2).sub h3).add h4
  have hex_lim : ∀ p ∈ (S : Set ℂ), ∃ L : ℂ, Tendsto rawH (𝓝[≠] p) (𝓝 L) := by
    intro p hp
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hp'
    · obtain ⟨L0, hL0⟩ := tendsto_pole_zero f hf
      have hsum_cont : ContinuousAt (fun z ↦ ∑ k ∈ sK, coeff k * (z - pole k)⁻¹) 0 := by
        refine continuousAt_finset_sum' sK (fun k z ↦ coeff k * (z - pole k)⁻¹) 0 fun k _ ↦ ?_
        have hne : (0 : ℂ) - pole k ≠ 0 := by
          simp only [zero_sub, neg_ne_zero]
          intro h0
          have hre : (k : ℝ) + 1 / 2 = 0 := by simpa [pole] using congr_arg Complex.re h0
          have h2 : ((2 * k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
          have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h2
          omega
        exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hne)
      refine ⟨L0 + ∑ k ∈ sK, coeff k * (0 - pole k)⁻¹, ?_⟩
      have hraw : rawH = fun z ↦
          (f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) - f 0 / z ^ 2 - deriv f 0 / z) +
          ∑ k ∈ sK, coeff k * (z - pole k)⁻¹ := by
        ext z; simp [rawH, div_eq_mul_inv]
      rw [hraw]
      exact hL0.add (hsum_cont.tendsto.mono_left nhdsWithin_le_nhds)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨Lk, hLk⟩ := tendsto_pole_half_int f hf k
      have hzk_ne : pole k ≠ 0 := by
        intro h0
        have hre : (k : ℝ) + 1 / 2 = 0 := by simpa [pole] using congr_arg Complex.re h0
        have h2 : ((2 * k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
        have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h2
        omega
      have hrest_cont : ContinuousAt
          (fun z ↦ -(f 0 * (z ^ 2)⁻¹) - deriv f 0 * z⁻¹ +
            ∑ j ∈ sK.erase k, coeff j * (z - pole j)⁻¹) (pole k) := by
        refine ((ContinuousAt.neg (continuousAt_const.mul
          ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hzk_ne)))).sub
          (continuousAt_const.mul (continuousAt_id.inv₀ hzk_ne))).add ?_
        refine continuousAt_finset_sum' (sK.erase k) (fun j z ↦ coeff j * (z - pole j)⁻¹)
          (pole k) fun j hj ↦ ?_
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        have hne : pole k - pole j ≠ 0 := by
          refine sub_ne_zero.mpr fun hEq ↦ hjk ?_
          have hre : (k : ℝ) + 1 / 2 = (j : ℝ) + 1 / 2 := by
            simpa [pole] using congr_arg Complex.re hEq
          have : (k : ℝ) = (j : ℝ) := by linarith
          exact_mod_cast this.symm
        exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hne)
      refine ⟨Lk + (-(f 0 * ((pole k) ^ 2)⁻¹) - deriv f 0 * (pole k)⁻¹ +
          ∑ j ∈ sK.erase k, coeff j * (pole k - pole j)⁻¹), ?_⟩
      have hraw : rawH = fun z ↦
          (f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) + coeff k * (z - pole k)⁻¹) +
          (-(f 0 * (z ^ 2)⁻¹) - deriv f 0 * z⁻¹ +
            ∑ j ∈ sK.erase k, coeff j * (z - pole j)⁻¹) := by
        ext z
        simp only [rawH]
        rw [← Finset.add_sum_erase sK (fun j ↦ coeff j * (z - pole j)⁻¹) hk]
        ring
      rw [hraw]
      exact hLk.add (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)
  -- Patch `rawH` at the finite pole set `S` using `limUnder`
  let patchedH : ℂ → ℂ := fun z ↦ if z ∈ S then limUnder (𝓝[≠] z) rawH else rawH z
  have hpatched_eq_off : ∀ z, z ∉ (S : Set ℂ) → patchedH z = rawH z := by
    intro z hz
    have hz' : z ∉ S := hz
    simp [patchedH, hz']
  have hpatched_cont : ContinuousOn patchedH
      ((Set.uIcc (-(N : ℝ)) N) ×ℂ (Set.uIcc (-(N : ℝ)) N)) := by
    intro z hz
    by_cases hzS : z ∈ S
    · obtain ⟨L, hL⟩ := hex_lim z (Finset.mem_coe.mpr hzS)
      have hval : patchedH z = L := by simp [patchedH, hzS, hL.limUnder_eq]
      have hev : ∀ᶠ w in 𝓝[≠] z, patchedH w = rawH w := by
        have hopen : IsOpen ((S : Set ℂ)ᶜ ∪ {z}) := by
          have hc : IsClosed ((S : Set ℂ) \ {z}) :=
            (S.finite_toSet.subset Set.sdiff_subset).isClosed
          have hcompl : ((S : Set ℂ) \ {z})ᶜ = (S : Set ℂ)ᶜ ∪ {z} := by
            ext w; simp; tauto
          rw [← hcompl]; exact hc.isOpen_compl
        have hmem : (S : Set ℂ)ᶜ ∪ {z} ∈ 𝓝 z := hopen.mem_nhds (Or.inr rfl)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with w hw hne
        have hwS : w ∉ S := by
          rcases hw with h | h
          · exact h
          · exact absurd h hne
        simp [patchedH, hwS]
      have htend : Tendsto patchedH (𝓝[≠] z) (𝓝 (patchedH z)) := by
        rw [hval]; exact hL.congr' (hev.mono fun _ h ↦ h.symm)
      have hcont_at : ContinuousAt patchedH z := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
        refine ⟨δ, hδ, fun w hw ↦ ?_⟩
        by_cases hEq : w = z
        · subst hEq; simp [hε]
        · exact hball hEq hw
      exact hcont_at.continuousWithinAt
    · have hopen : IsOpen (S : Set ℂ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
      have hev : patchedH =ᶠ[𝓝 z] rawH :=
        Filter.eventually_of_mem (hopen.mem_nhds hzS) fun w (hw : w ∉ S) ↦ by simp [patchedH, hw]
      exact ((hrawH_diff z hz hzS).continuousAt.congr hev.symm).continuousWithinAt
  have hpatched_diff : ∀ z ∈ (Ioo (-(N : ℝ)) N ×ℂ Ioo (-(N : ℝ)) N) \ (S : Set ℂ),
      DifferentiableAt ℂ patchedH z := by
    intro z ⟨hz_int, hzS⟩
    have hN0 : -(N : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hz_cl : z ∈ (Set.uIcc (-(N : ℝ)) N) ×ℂ (Set.uIcc (-(N : ℝ)) N) := by
      rw [Set.uIcc_of_le hN0]
      exact ⟨Ioo_subset_Icc_self hz_int.1, Ioo_subset_Icc_self hz_int.2⟩
    have hopen : IsOpen (S : Set ℂ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
    have hev : patchedH =ᶠ[𝓝 z] rawH :=
      Filter.eventually_of_mem (hopen.mem_nhds hzS) fun w (hw : w ∉ S) ↦ by simp [patchedH, hw]
    exact (hrawH_diff z hz_cl hzS).congr_of_eventuallyEq hev
  -- Apply Cauchy's theorem on the square `[-N, N] × [-N, N]`
  have hzero_patched : rectIntegral patchedH N = 0 := by
    rw [rectIntegral_eq_mathlib]
    have hN0 : -(N : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    exact Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      patchedH (-(N : ℂ) - (N : ℂ) * I) ((N : ℂ) + (N : ℂ) * I) (S : Set ℂ)
      S.finite_toSet.countable
      (by simpa [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
        Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im] using hpatched_cont)
      (by
        intro z hz
        apply hpatched_diff z
        simpa [min_eq_left hN0, max_eq_right hN0] using hz)
  have hS_im : ∀ p ∈ S, p.im = 0 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · simp
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp'; simp [pole]
  have hS_re_lt : ∀ p ∈ S, |p.re| < (N : ℝ) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · simp only [Complex.zero_re, abs_zero, Nat.cast_pos]; omega
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
      simpa [pole] using hpole_lt k hk
  have hbnd_not_S : ∀ z : ℂ, |z.re| = (N : ℝ) ∨ |z.im| = (N : ℝ) → z ∉ (S : Set ℂ) := by
    intro z hbd hzS
    rcases hbd with hre | him
    · linarith [hS_re_lt z (Finset.mem_coe.mp hzS)]
    · rw [hS_im z (Finset.mem_coe.mp hzS), abs_zero] at him
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      linarith
  have hraw_eq_patched_rect : rectIntegral rawH N = rectIntegral patchedH N := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hside1 : ∀ x : ℝ, patchedH ((x : ℂ) - (N : ℂ) * I) = rawH ((x : ℂ) - (N : ℂ) * I) :=
      fun x ↦ hpatched_eq_off _ (hbnd_not_S _ (Or.inr (by simp [abs_of_pos hNpos])))
    have hside2 : ∀ x : ℝ, patchedH ((x : ℂ) + (N : ℂ) * I) = rawH ((x : ℂ) + (N : ℂ) * I) :=
      fun x ↦ hpatched_eq_off _ (hbnd_not_S _ (Or.inr (by simp [abs_of_pos hNpos])))
    have hside3 : ∀ y : ℝ, patchedH ((N : ℂ) + y * I) = rawH ((N : ℂ) + y * I) :=
      fun y ↦ hpatched_eq_off _ (hbnd_not_S _ (Or.inl (by simp [abs_of_pos hNpos])))
    have hside4 : ∀ y : ℝ, patchedH (-(N : ℂ) + y * I) = rawH (-(N : ℂ) + y * I) :=
      fun y ↦ hpatched_eq_off _ (hbnd_not_S _ (Or.inl (by simp [abs_of_pos hNpos])))
    simp only [rectIntegral, hside1, hside2, hside3, hside4]
  have hzero_raw : rectIntegral rawH N = 0 := hraw_eq_patched_rect.trans hzero_patched
  have hcont_on_side : ∀ (γ : ℝ → ℂ), Continuous γ →
      (∀ t ∈ Set.uIcc (-(N : ℝ)) N, |((γ t).re)| = (N : ℝ) ∨ |((γ t).im)| = (N : ℝ)) →
      (∀ t ∈ Set.uIcc (-(N : ℝ)) N,
        γ t ∈ (Set.uIcc (-(N : ℝ)) N) ×ℂ (Set.uIcc (-(N : ℝ)) N)) →
      IntervalIntegrable (fun t ↦ f (γ t) / ((γ t) ^ 2 * Complex.cos ((Real.pi : ℂ) * γ t)))
        volume (-(N : ℝ)) N ∧
      IntervalIntegrable (fun t ↦ f 0 * ((γ t) ^ 2)⁻¹) volume (-(N : ℝ)) N ∧
      IntervalIntegrable (fun t ↦ deriv f 0 * (γ t)⁻¹) volume (-(N : ℝ)) N ∧
      (∀ k ∈ sK, IntervalIntegrable (fun t ↦ coeff k * (γ t - pole k)⁻¹) volume (-(N : ℝ)) N) := by
    intro γ hγ hbd hrect
    have hne0 : ∀ t ∈ Set.uIcc (-(N : ℝ)) N, γ t ≠ 0 := fun t ht ↦
      (hnot_mem_S_of_cos_ne (γ t) (hrect t ht) (hbnd_not_S _ (hbd t ht))).1
    have hcos : ∀ t ∈ Set.uIcc (-(N : ℝ)) N, Complex.cos ((Real.pi : ℂ) * γ t) ≠ 0 := fun t ht ↦
      (hnot_mem_S_of_cos_ne (γ t) (hrect t ht) (hbnd_not_S _ (hbd t ht))).2
    refine ⟨ContinuousOn.intervalIntegrable ?_, ContinuousOn.intervalIntegrable ?_,
      ContinuousOn.intervalIntegrable ?_, fun k hk ↦ ContinuousOn.intervalIntegrable ?_⟩
    · exact (hf.continuous.comp hγ).continuousOn.div
        (((hγ.pow 2).continuousOn).mul (by fun_prop))
        fun t ht ↦ mul_ne_zero (pow_ne_zero 2 (hne0 t ht)) (hcos t ht)
    · exact continuousOn_const.mul
        (((hγ.pow 2).continuousOn).inv₀ fun t ht ↦ pow_ne_zero 2 (hne0 t ht))
    · exact continuousOn_const.mul (hγ.continuousOn.inv₀ hne0)
    · exact continuousOn_const.mul ((hγ.sub continuous_const).continuousOn.inv₀ fun t ht ↦
        sub_ne_zero.mpr fun hEq ↦ hbnd_not_S (γ t) (hbd t ht) (by
          rw [hEq]
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem pole hk))))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : -(N : ℝ) ≤ (N : ℝ) := by linarith
  have hs1 := hcont_on_side (fun x : ℝ ↦ (x : ℂ) - (N : ℂ) * I) (by fun_prop)
    (fun _ _ ↦ Or.inr (by simp [abs_of_pos hNpos]))
    (fun x hx ↦ ⟨by simpa using hx, by simp [hN0]⟩)
  have hs2 := hcont_on_side (fun x : ℝ ↦ (x : ℂ) + (N : ℂ) * I) (by fun_prop)
    (fun _ _ ↦ Or.inr (by simp [abs_of_pos hNpos]))
    (fun x hx ↦ ⟨by simpa using hx, by simp [hN0]⟩)
  have hs3 := hcont_on_side (fun y : ℝ ↦ (N : ℂ) + y * I) (by fun_prop)
    (fun _ _ ↦ Or.inl (by simp [abs_of_pos hNpos]))
    (fun y hy ↦ ⟨by simp [hN0], by simpa using hy⟩)
  have hs4 := hcont_on_side (fun y : ℝ ↦ -(N : ℂ) + y * I) (by fun_prop)
    (fun _ _ ↦ Or.inl (by simp [abs_of_pos hNpos]))
    (fun y hy ↦ ⟨by simp [hN0], by simpa using hy⟩)
  have hmk_sum : ∀ {g : ℤ → ℝ → ℂ},
      (∀ k ∈ sK, IntervalIntegrable (g k) volume (-(N : ℝ)) N) →
      IntervalIntegrable (fun t ↦ ∑ k ∈ sK, g k t) volume (-(N : ℝ)) N := by
    intro g hg
    have heq : (fun t ↦ ∑ k ∈ sK, g k t) = ∑ k ∈ sK, g k := by ext t; simp [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum sK hg
  have hsum_int1 := hmk_sum hs1.2.2.2
  have hsum_int2 := hmk_sum hs2.2.2.2
  have hsum_int3 := hmk_sum hs3.2.2.2
  have hsum_int4 := hmk_sum hs4.2.2.2
  have hexpand : rectIntegral rawH N =
      rectIntegral (fun z ↦ f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z))) N -
      f 0 * rectIntegral (fun z ↦ (z ^ 2)⁻¹) N -
      deriv f 0 * rectIntegral (fun z ↦ z⁻¹) N +
      ∑ k ∈ sK, coeff k * rectIntegral (fun z ↦ (z - pole k)⁻¹) N := by
    have hA : rectIntegral rawH N =
        rectIntegral (fun z ↦ (f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z)) -
          f 0 * (z ^ 2)⁻¹ - deriv f 0 * z⁻¹) -
          (-(∑ k ∈ sK, coeff k * (z - pole k)⁻¹))) N := by
      congr 1; ext z; simp [rawH]
    rw [hA, rectIntegral_sub ((hs1.1.sub hs1.2.1).sub hs1.2.2.1) hsum_int1.neg
      ((hs2.1.sub hs2.2.1).sub hs2.2.2.1) hsum_int2.neg
      ((hs3.1.sub hs3.2.1).sub hs3.2.2.1) hsum_int3.neg
      ((hs4.1.sub hs4.2.1).sub hs4.2.2.1) hsum_int4.neg]
    rw [rectIntegral_sub (hs1.1.sub hs1.2.1) hs1.2.2.1 (hs2.1.sub hs2.2.1) hs2.2.2.1
      (hs3.1.sub hs3.2.1) hs3.2.2.1 (hs4.1.sub hs4.2.1) hs4.2.2.1]
    rw [rectIntegral_sub hs1.1 hs1.2.1 hs2.1 hs2.2.1 hs3.1 hs3.2.1 hs4.1 hs4.2.1]
    have hneg_rect : rectIntegral (fun z ↦ -(∑ k ∈ sK, coeff k * (z - pole k)⁻¹)) N =
        -rectIntegral (fun z ↦ ∑ k ∈ sK, coeff k * (z - pole k)⁻¹) N := by
      simpa using rectIntegral_const_mul (-1) (fun z ↦ ∑ k ∈ sK, coeff k * (z - pole k)⁻¹) N
    rw [hneg_rect, sub_neg_eq_add, rectIntegral_const_mul, rectIntegral_const_mul,
      rectIntegral_finset_sum sK _ N hs1.2.2.2 hs2.2.2.2 hs3.2.2.2 hs4.2.2.2]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ rectIntegral_const_mul (coeff k) _ N
  rw [hexpand, rectIntegral_inv_sq (by omega)] at hzero_raw
  have hinv0 : rectIntegral (fun z ↦ z⁻¹) N = 2 * (Real.pi : ℂ) * I := by
    simpa using rectIntegral_inv_sub (c := 0) (N := N)
      (by simp only [abs_zero, Nat.cast_pos]; omega)
  rw [hinv0] at hzero_raw
  have hsum_poles : ∑ k ∈ sK, coeff k * rectIntegral (fun z ↦ (z - pole k)⁻¹) N =
      (∑ k ∈ sK, coeff k) * (2 * (Real.pi : ℂ) * I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hp : (fun z : ℂ ↦ (z - pole k)⁻¹) = fun z : ℂ ↦ (z - (((k : ℝ) + 1 / 2 : ℝ) : ℂ))⁻¹ := by
      ext z; simp [pole]
    rw [hp, rectIntegral_inv_sub (c := (k : ℝ) + 1 / 2) (hpole_lt k hk)]
  rw [hsum_poles] at hzero_raw
  linear_combination hzero_raw

private lemma norm_riesz_rect_le {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * |z.im|)) {N : ℕ} (hN : 1 ≤ N) :
    ‖rectIntegral (fun z ↦ f z / (z ^ 2 * Complex.cos ((Real.pi : ℂ) * z))) N‖ ≤
      24 * M / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hhoriz : ∀ (s : ℝ), |s| = (N : ℝ) →
      ‖∫ x : ℝ in (-(N : ℝ))..(N : ℝ),
        f ((x : ℂ) + s * I) / (((x : ℂ) + s * I) ^ 2 *
          Complex.cos ((Real.pi : ℂ) * ((x : ℂ) + s * I)))‖ ≤
        8 * M / (N : ℝ) := by
    intro s hs
    have hpt : ∀ x ∈ Set.uIoc (-(N : ℝ)) N,
        ‖f ((x : ℂ) + s * I) / (((x : ℂ) + s * I) ^ 2 *
          Complex.cos ((Real.pi : ℂ) * ((x : ℂ) + s * I)))‖ ≤ 4 * M / (N : ℝ) ^ 2 := by
      intro x _
      rw [norm_div, norm_mul, norm_pow]
      have hz : (N : ℝ) ≤ ‖(x : ℂ) + s * I‖ := by
        have h1 : |s| ≤ ‖(x : ℂ) + s * I‖ := by
          simpa using Complex.abs_im_le_norm ((x : ℂ) + s * I)
        linarith
      have hcos := norm_cos_pi_horiz hN x s hs
      have hf_le : ‖f ((x : ℂ) + s * I)‖ ≤ M * Real.exp (Real.pi * N) := by
        simpa [hs] using hbound ((x : ℂ) + s * I)
      calc ‖f ((x : ℂ) + s * I)‖ / (‖(x : ℂ) + s * I‖ ^ 2 *
            ‖Complex.cos ((Real.pi : ℂ) * ((x : ℂ) + s * I))‖)
          ≤ (M * Real.exp (Real.pi * N)) /
            ((N : ℝ) ^ 2 * ((1 / 4 : ℝ) * Real.exp (Real.pi * N))) := by gcongr
        _ = 4 * M / (N : ℝ) ^ 2 := by
            have hexp_ne : Real.exp (Real.pi * N) ≠ 0 := (Real.exp_pos _).ne'
            field_simp [hNpos.ne', hexp_ne]
    calc ‖∫ x : ℝ in (-(N : ℝ))..(N : ℝ),
            f ((x : ℂ) + s * I) / (((x : ℂ) + s * I) ^ 2 *
              Complex.cos ((Real.pi : ℂ) * ((x : ℂ) + s * I)))‖
        ≤ (4 * M / (N : ℝ) ^ 2) * |(N : ℝ) - (-(N : ℝ))| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = 8 * M / (N : ℝ) := by
          have habs : |(N : ℝ) - (-(N : ℝ))| = 2 * (N : ℝ) := by
            rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
          rw [habs]
          field_simp [hNpos.ne']
          ring
  have hvert : ∀ (m : ℤ), |(m : ℝ)| = (N : ℝ) →
      ‖I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ),
        f ((m : ℂ) + y * I) / (((m : ℂ) + y * I) ^ 2 *
          Complex.cos ((Real.pi : ℂ) * ((m : ℂ) + y * I))))‖ ≤
        4 * M / (N : ℝ) := by
    intro m hm
    rw [norm_mul, Complex.norm_I, one_mul]
    have hpt : ∀ y ∈ Set.uIoc (-(N : ℝ)) N,
        ‖f ((m : ℂ) + y * I) / (((m : ℂ) + y * I) ^ 2 *
          Complex.cos ((Real.pi : ℂ) * ((m : ℂ) + y * I)))‖ ≤ 2 * M / (N : ℝ) ^ 2 := by
      intro y _
      rw [norm_div, norm_mul, norm_pow]
      have hz : (N : ℝ) ≤ ‖(m : ℂ) + y * I‖ := by
        have h1 : |(m : ℝ)| ≤ ‖(m : ℂ) + y * I‖ := by
          simpa using Complex.abs_re_le_norm ((m : ℂ) + y * I)
        linarith
      have hcos := norm_cos_pi_vert m y
      have hf_le : ‖f ((m : ℂ) + y * I)‖ ≤ M * Real.exp (Real.pi * |y|) := by
        simpa using hbound ((m : ℂ) + y * I)
      calc ‖f ((m : ℂ) + y * I)‖ / (‖(m : ℂ) + y * I‖ ^ 2 *
            ‖Complex.cos ((Real.pi : ℂ) * ((m : ℂ) + y * I))‖)
          ≤ (M * Real.exp (Real.pi * |y|)) /
            ((N : ℝ) ^ 2 * ((1 / 2 : ℝ) * Real.exp (Real.pi * |y|))) := by gcongr
        _ = 2 * M / (N : ℝ) ^ 2 := by
            have hexp_ne : Real.exp (Real.pi * |y|) ≠ 0 := (Real.exp_pos _).ne'
            field_simp [hNpos.ne', hexp_ne]
    calc ‖∫ y : ℝ in (-(N : ℝ))..(N : ℝ),
            f ((m : ℂ) + y * I) / (((m : ℂ) + y * I) ^ 2 *
              Complex.cos ((Real.pi : ℂ) * ((m : ℂ) + y * I)))‖
        ≤ (2 * M / (N : ℝ) ^ 2) * |(N : ℝ) - (-(N : ℝ))| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = 4 * M / (N : ℝ) := by
          have habs : |(N : ℝ) - (-(N : ℝ))| = 2 * (N : ℝ) := by
            rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
          rw [habs]
          field_simp [hNpos.ne']
          ring
  have h1' : ‖∫ x : ℝ in (-(N : ℝ))..(N : ℝ),
      f ((x : ℂ) - (N : ℂ) * I) / (((x : ℂ) - (N : ℂ) * I) ^ 2 *
        Complex.cos ((Real.pi : ℂ) * ((x : ℂ) - (N : ℂ) * I)))‖ ≤ 8 * M / (N : ℝ) := by
    simpa [sub_eq_add_neg] using hhoriz (-(N : ℝ)) (by simp [abs_of_pos hNpos])
  have h2' : ‖∫ x : ℝ in (-(N : ℝ))..(N : ℝ),
      f ((x : ℂ) + (N : ℂ) * I) / (((x : ℂ) + (N : ℂ) * I) ^ 2 *
        Complex.cos ((Real.pi : ℂ) * ((x : ℂ) + (N : ℂ) * I)))‖ ≤ 8 * M / (N : ℝ) := by
    simpa using hhoriz (N : ℝ) (by simp [abs_of_pos hNpos])
  have h3' : ‖I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ),
      f ((N : ℂ) + y * I) / (((N : ℂ) + y * I) ^ 2 *
        Complex.cos ((Real.pi : ℂ) * ((N : ℂ) + y * I))))‖ ≤ 4 * M / (N : ℝ) := by
    simpa using hvert (N : ℤ) (by simp [abs_of_pos hNpos])
  have h4' : ‖I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ),
      f (-(N : ℂ) + y * I) / ((-(N : ℂ) + y * I) ^ 2 *
        Complex.cos ((Real.pi : ℂ) * (-(N : ℂ) + y * I))))‖ ≤ 4 * M / (N : ℝ) := by
    simpa using hvert (-(N : ℤ)) (by simp [abs_of_pos hNpos])
  have htri : ∀ a b c d : ℂ, ‖a - b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    intro a b c d
    calc ‖a - b + c - d‖ ≤ ‖a - b + c‖ + ‖d‖ := norm_sub_le _ _
      _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
  simp only [rectIntegral]
  calc ‖(∫ x : ℝ in (-(N : ℝ))..(N : ℝ),
          f ((x : ℂ) - (N : ℂ) * I) / (((x : ℂ) - (N : ℂ) * I) ^ 2 *
            Complex.cos ((Real.pi : ℂ) * ((x : ℂ) - (N : ℂ) * I)))) -
        (∫ x : ℝ in (-(N : ℝ))..(N : ℝ),
          f ((x : ℂ) + (N : ℂ) * I) / (((x : ℂ) + (N : ℂ) * I) ^ 2 *
            Complex.cos ((Real.pi : ℂ) * ((x : ℂ) + (N : ℂ) * I)))) +
        I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ),
          f ((N : ℂ) + y * I) / (((N : ℂ) + y * I) ^ 2 *
            Complex.cos ((Real.pi : ℂ) * ((N : ℂ) + y * I)))) -
        I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ),
          f (-(N : ℂ) + y * I) / ((-(N : ℂ) + y * I) ^ 2 *
            Complex.cos ((Real.pi : ℂ) * (-(N : ℂ) + y * I))))‖
      ≤ ‖∫ x : ℝ in (-(N : ℝ))..(N : ℝ),
          f ((x : ℂ) - (N : ℂ) * I) / (((x : ℂ) - (N : ℂ) * I) ^ 2 *
            Complex.cos ((Real.pi : ℂ) * ((x : ℂ) - (N : ℂ) * I)))‖ +
        ‖∫ x : ℝ in (-(N : ℝ))..(N : ℝ),
          f ((x : ℂ) + (N : ℂ) * I) / (((x : ℂ) + (N : ℂ) * I) ^ 2 *
            Complex.cos ((Real.pi : ℂ) * ((x : ℂ) + (N : ℂ) * I)))‖ +
        ‖I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ),
          f ((N : ℂ) + y * I) / (((N : ℂ) + y * I) ^ 2 *
            Complex.cos ((Real.pi : ℂ) * ((N : ℂ) + y * I))))‖ +
        ‖I * (∫ y : ℝ in (-(N : ℝ))..(N : ℝ),
          f (-(N : ℂ) + y * I) / ((-(N : ℂ) + y * I) ^ 2 *
            Complex.cos ((Real.pi : ℂ) * (-(N : ℂ) + y * I))))‖ := htri _ _ _ _
    _ ≤ 8 * M / (N : ℝ) + 8 * M / (N : ℝ) + 4 * M / (N : ℝ) + 4 * M / (N : ℝ) := by
        linarith [h1', h2', h3', h4']
    _ = 24 * M / (N : ℝ) := by ring

private lemma tendsto_riesz_partial_sum {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : Differentiable ℂ f) (hbound : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * |z.im|)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
      f ((k : ℝ) + 1 / 2 : ℂ) /
        ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ) ^ 2 *
          Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ))))
      atTop (𝓝 (deriv f 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (24 * M / (2 * Real.pi * ε))
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN0 : (24 * M / (2 * Real.pi * ε)) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hN))
  have hid := riesz_rect_identity f hf hN1
  have hle := norm_riesz_rect_le hM hbound hN1
  rw [hid, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at hle
  rw [dist_comm, dist_eq_norm]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlt : 24 * M / (N : ℝ) < 2 * Real.pi * ε := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ (mul_pos hpi hε)] at hN0
    nlinarith
  nlinarith

private lemma bernstein_deriv_zero_pi {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : Differentiable ℂ f) (hbound : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * |z.im|)) :
    ‖deriv f 0‖ ≤ Real.pi * M := by
  have ht_f := (tendsto_riesz_partial_sum hM hf hbound).norm
  have hsin_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) := by fun_prop
  have hsin_bound : ∀ z : ℂ,
      ‖Complex.sin ((Real.pi : ℂ) * z)‖ ≤ 1 * Real.exp (Real.pi * |z.im|) := by
    intro z
    rw [one_mul, Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have h1 : ‖Complex.exp (-((Real.pi : ℂ) * z) * I)‖ = Real.exp (Real.pi * z.im) := by
      rw [Complex.norm_exp]; congr 1
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have h2 : ‖Complex.exp ((Real.pi : ℂ) * z * I)‖ = Real.exp (-(Real.pi * z.im)) := by
      rw [Complex.norm_exp]; congr 1
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have htr : ‖Complex.exp (-((Real.pi : ℂ) * z) * I) - Complex.exp ((Real.pi : ℂ) * z * I)‖ ≤
        Real.exp (Real.pi * z.im) + Real.exp (-(Real.pi * z.im)) := by
      calc ‖Complex.exp (-((Real.pi : ℂ) * z) * I) - Complex.exp ((Real.pi : ℂ) * z * I)‖
          ≤ ‖Complex.exp (-((Real.pi : ℂ) * z) * I)‖ + ‖Complex.exp ((Real.pi : ℂ) * z * I)‖ :=
            norm_sub_le _ _
        _ = Real.exp (Real.pi * z.im) + Real.exp (-(Real.pi * z.im)) := by rw [h1, h2]
    have hle1 : Real.exp (Real.pi * z.im) ≤ Real.exp (Real.pi * |z.im|) :=
      Real.exp_le_exp.mpr (by nlinarith [le_abs_self z.im, Real.pi_pos])
    have hle2 : Real.exp (-(Real.pi * z.im)) ≤ Real.exp (Real.pi * |z.im|) :=
      Real.exp_le_exp.mpr (by nlinarith [neg_le_abs z.im, Real.pi_pos])
    linarith
  have hsin_deriv : deriv (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) 0 = (Real.pi : ℂ) := by
    have hd : HasDerivAt (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z))
        (Complex.cos ((Real.pi : ℂ) * 0) * (Real.pi : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).csin
    simpa using hd.deriv
  have ht_sin := (tendsto_riesz_partial_sum zero_le_one hsin_diff hsin_bound).norm
  rw [hsin_deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at ht_sin
  have ht_rhs : Tendsto (fun N : ℕ ↦ M * ‖∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
      Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ)) /
        ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ) ^ 2 *
          Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ)))‖)
      atTop (𝓝 (M * Real.pi)) := ht_sin.const_mul M
  have hle_N : ∀ N : ℕ, ‖∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
      f ((k : ℝ) + 1 / 2 : ℂ) /
        ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ) ^ 2 *
          Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ)))‖ ≤
      M * ‖∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ)) /
          ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ) ^ 2 *
            Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ)))‖ := by
    intro N
    have hsin_sum : ‖∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ)) /
          ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ) ^ 2 *
            Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ)))‖ =
        ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (1 : ℝ) / (Real.pi * ((k : ℝ) + 1 / 2) ^ 2) := by
      have hterm : ∀ k : ℤ,
          Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ)) /
            ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ) ^ 2 *
              Complex.sin ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ))) =
            (((1 : ℝ) / (Real.pi * ((k : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
        intro k
        have hs := sin_pi_half_int_ne_zero k
        rw [mul_comm ((Real.pi : ℂ) * ((k : ℝ) + 1 / 2 : ℂ) ^ 2), div_mul_eq_div_div,
          div_self hs]
        push_cast
        rfl
      simp_rw [hterm, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)
    rw [hsin_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_div, norm_mul, norm_mul, norm_sin_pi_half_int, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_pow]
    have hzk : ‖(((k : ℝ) + 1 / 2 : ℝ) : ℂ)‖ = |(k : ℝ) + 1 / 2| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hzk' : ‖((k : ℝ) + 1 / 2 : ℂ)‖ ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 := by
      have : ((k : ℝ) + 1 / 2 : ℂ) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, hzk, sq_abs]
    rw [hzk']
    have hfk : ‖f ((k : ℝ) + 1 / 2 : ℂ)‖ ≤ M := by
      have h1 := hbound ((k : ℝ) + 1 / 2 : ℂ)
      have him : (((k : ℝ) + 1 / 2 : ℂ)).im = 0 := by simp
      simpa [him] using h1
    calc ‖f ((k : ℝ) + 1 / 2 : ℂ)‖ / (Real.pi * ((k : ℝ) + 1 / 2) ^ 2)
        ≤ M / (Real.pi * ((k : ℝ) + 1 / 2) ^ 2) := by gcongr
      _ = M * (1 / (Real.pi * ((k : ℝ) + 1 / 2) ^ 2)) := by ring
  have hfinal := le_of_tendsto_of_tendsto ht_f ht_rhs (Eventually.of_forall hle_N)
  linarith

/-! ### Lemma 2: Bernstein's inequality -/

/-- **Lemma 2 (`lem:bernstein`, pointwise form)**: If `f : ℂ → ℂ` is entire of exponential type
`σ ≥ 0` and bounded by `M` on `ℝ`, then `‖deriv f x‖ ≤ σ * M` for every `x : ℝ`. -/
theorem bernstein_deriv_bound {f : ℂ → ℂ} {σ M : ℝ} (hσ : 0 ≤ σ)
    (hf : IsExponentialType f σ) (hb : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    ‖deriv f x‖ ≤ σ * M := by
  have hM : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hb 0)
  have hphrag := hf.norm_le_mul_exp_im hσ hb
  rcases eq_or_lt_of_le hσ with rfl | hσpos
  · have hbdd : Bornology.IsBounded (Set.range f) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨M, ?_⟩
      rintro _ ⟨z, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa using hphrag z
    have hd0 : deriv f x = 0 := by
      have hconst : f = fun _ ↦ f 0 := funext fun z ↦ hf.1.apply_eq_apply_of_bounded hbdd z 0
      rw [hconst, deriv_const]
    simp [hd0]
  · let c : ℝ := Real.pi / σ
    have hcpos : 0 < c := div_pos Real.pi_pos hσpos
    let g : ℂ → ℂ := fun z ↦ f ((c : ℂ) * z + (x : ℂ))
    have hg_diff : Differentiable ℂ g := hf.1.comp (by fun_prop)
    have hg_bound : ∀ z : ℂ, ‖g z‖ ≤ M * Real.exp (Real.pi * |z.im|) := by
      intro z
      have him : ((c : ℂ) * z + (x : ℂ)).im = c * z.im := by
        simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      have h1 := hphrag ((c : ℂ) * z + (x : ℂ))
      rw [him, abs_mul, abs_of_pos hcpos] at h1
      have hsc : σ * (c * |z.im|) = Real.pi * |z.im| := by
        simp only [c]; field_simp [hσpos.ne']
      rwa [hsc] at h1
    have hg0 : ‖deriv g 0‖ ≤ Real.pi * M := bernstein_deriv_zero_pi hM hg_diff hg_bound
    have hderiv_g : deriv g 0 = (c : ℂ) * deriv f x := by
      have hlin : HasDerivAt (fun z : ℂ ↦ (c : ℂ) * z + (x : ℂ)) (c : ℂ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (c : ℂ)).add_const (x : ℂ)
      have hcomp := (hf.1 ((c : ℂ) * 0 + (x : ℂ))).hasDerivAt.comp 0 hlin
      have hdg : deriv g 0 = deriv f ((c : ℂ) * 0 + (x : ℂ)) * (c : ℂ) := hcomp.deriv
      rw [hdg]
      simp [mul_comm]
    rw [hderiv_g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos] at hg0
    simp only [c] at hg0
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hσpos] at hg0
    nlinarith

/-- **Lemma 2 (`lem:bernstein`, supremum form)**: If `f : ℂ → ℂ` is entire of exponential type
`σ ≥ 0` and bounded on `ℝ`, then `sup_{x : ℝ} ‖f' x‖ ≤ σ * sup_{x : ℝ} ‖f x‖`. -/
theorem bernstein_sSup_deriv_le {f : ℂ → ℂ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hf : IsExponentialType f σ) (hbdd : BddAbove (Set.range fun x : ℝ ↦ ‖f x‖)) :
    sSup (Set.range fun x : ℝ ↦ ‖deriv f x‖) ≤ σ * sSup (Set.range fun x : ℝ ↦ ‖f x‖) := by
  have hne : (Set.range fun x : ℝ ↦ ‖deriv f x‖).Nonempty := ⟨‖deriv f 0‖, 0, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨x, rfl⟩
  exact bernstein_deriv_bound hσ hf (fun t ↦ le_csSup hbdd ⟨t, rfl⟩) x

/-- If `f` is entire of exponential type `σ ≥ 0` and bounded on `ℝ`, then `deriv f` is also entire
of exponential type `σ`. -/
theorem IsExponentialType.deriv_of_bounded {f : ℂ → ℂ} {σ M : ℝ} (hσ : 0 ≤ σ)
    (hf : IsExponentialType f σ) (hb : ∀ x : ℝ, ‖f x‖ ≤ M) :
    IsExponentialType (deriv f) σ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hb 0)
  have hphrag := hf.norm_le_mul_exp_im hσ hb
  refine isExponentialType_of_im_bound hσ hf.1.deriv (by positivity : 0 ≤ M * Real.exp σ) ?_
  intro z
  have hsphere : ∀ w ∈ Metric.sphere z 1, ‖f w‖ ≤ M * Real.exp σ * Real.exp (σ * |z.im|) := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have him : |w.im| ≤ |z.im| + 1 := by
      have h1 : |w.im - z.im| ≤ 1 := by
        calc |w.im - z.im| = |(w - z).im| := by simp
          _ ≤ ‖w - z‖ := Complex.abs_im_le_norm (w - z)
          _ = 1 := hw
      have h2 := abs_sub_abs_le_abs_sub w.im z.im
      linarith
    calc ‖f w‖ ≤ M * Real.exp (σ * |w.im|) := hphrag w
      _ ≤ M * Real.exp (σ * (|z.im| + 1)) := by gcongr
      _ = M * Real.exp σ * Real.exp (σ * |z.im|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := z) (R := 1) zero_lt_one hf.1.diffContOnCl hsphere

/-- **Lemma 2 (`lem:bernstein`, iterated form)**: For every `k : ℕ`, an entire function of
exponential type `σ ≥ 0` bounded by `M` on `ℝ` satisfies `‖iteratedDeriv k f x‖ ≤ σ ^ k * M`. -/
theorem bernstein_iteratedDeriv_bound {f : ℂ → ℂ} {σ M : ℝ} (hσ : 0 ≤ σ)
    (hf : IsExponentialType f σ) (hb : ∀ x : ℝ, ‖f x‖ ≤ M) :
    ∀ (k : ℕ) (x : ℝ), ‖iteratedDeriv k f x‖ ≤ σ ^ k * M
  | 0, x => by simpa using hb x
  | k + 1, x => by
    have hfd : IsExponentialType (deriv f) σ := hf.deriv_of_bounded hσ hb
    have hbd : ∀ t : ℝ, ‖deriv f t‖ ≤ σ * M := bernstein_deriv_bound hσ hf hb
    rw [iteratedDeriv_succ']
    calc ‖iteratedDeriv k (deriv f) x‖ ≤ σ ^ k * (σ * M) :=
          bernstein_iteratedDeriv_bound hσ hfd hbd k x
      _ = σ ^ (k + 1) * M := by ring

/-- **Lemma 2 (`lem:bernstein`, second derivative)**: Iterating Bernstein's inequality twice yields
`‖deriv (deriv f) x‖ ≤ σ ^ 2 * M` on `ℝ`. -/
theorem bernstein_second_deriv_bound {f : ℂ → ℂ} {σ M : ℝ} (hσ : 0 ≤ σ)
    (hf : IsExponentialType f σ) (hb : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    ‖deriv (deriv f) x‖ ≤ σ ^ 2 * M := by
  have h := bernstein_iteratedDeriv_bound hσ hf hb 2 x
  simpa [iteratedDeriv_succ, iteratedDeriv_zero] using h

end Papers.arxiv_2607_09927
