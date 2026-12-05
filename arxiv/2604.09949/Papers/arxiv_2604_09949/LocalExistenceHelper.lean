module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09949.WholeLineReduction
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic

import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Analytic Heat-Potential and Smoothness Helpers for Local Parabolic Existence

Provides the 1D heat-kernel `L¹ ∩ L∞`, higher-derivative, Duhamel-potential, and 2D smoothness
bootstrap lemmas supporting the Picard local existence proof in
`Papers.arxiv_2604_09949.LocalExistence`.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`), supporting the standard 1D parabolic well-posedness and
  continuation restart used in Section 4 and Appendix A.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter MeasureTheory Set Topology
open scoped Convolution Interval NNReal ENNReal

section AnalyticHelpers

/-- Clamp the time coordinate of a time-first field `f : ℝ → ℝ → ℝ` to the interval `[0, δ]`. -/
def clampTime {δ : ℝ} (hδ : 0 ≤ δ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  f (Set.projIcc 0 δ hδ t) x

/-- Definitional formula for `clampTime`. -/
theorem clampTime_apply {δ : ℝ} (hδ : 0 ≤ δ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    clampTime hδ f t x = f (Set.projIcc 0 δ hδ t) x := by rfl

/-- On `[0, δ]`, `clampTime` agrees pointwise with the original field. -/
theorem clampTime_eq_of_mem {δ : ℝ} (hδ : 0 ≤ δ) (f : ℝ → ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 δ) (x : ℝ) :
    clampTime hδ f t x = f t x := by
  rw [clampTime_apply, Set.projIcc_of_mem hδ ht]

/-- Clamping a field continuous on `[0, δ] × ℝ` produces a globally continuous field on `ℝ × ℝ`. -/
theorem continuous_clampTime {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 δ ×ˢ univ)) :
    Continuous (Function.uncurry (clampTime hδ f)) := by
  have hmap : Continuous (fun p : ℝ × ℝ ↦ ((Set.projIcc 0 δ hδ p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  exact hf.comp_continuous hmap fun p ↦ ⟨(Set.projIcc 0 δ hδ p.1).2, mem_univ p.2⟩

/-- Pointwise bound on the antiderivative from `0` to `x` by the global `L¹` norm. -/
theorem abs_intervalIntegral_zero_le_integral_abs {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    |∫ y in (0 : ℝ)..x, g y| ≤ ∫ y, |g y| := by
  have h1 : |∫ y in (0 : ℝ)..x, g y| ≤ ∫ y in Ι (0 : ℝ) x, |g y| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm_uIoc (f := g) (a := (0 : ℝ)) (b := x)
  exact h1.trans (setIntegral_le_integral hg.abs (ae_of_all _ fun y ↦ abs_nonneg (g y)))

/-- Elementary bound `∫ τ in 0..t, τ^(-1/2) * exp(-lam * τ) ≤ 3 / √lam` for `t ≥ 0` and
`lam > 0`. -/
theorem integral_rpow_neg_half_mul_exp_le {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, τ ^ (-1 / 2 : ℝ) * Real.exp (-(lam * τ)) ≤ 3 / Real.sqrt lam := by
  have hcont_exp : Continuous (fun τ : ℝ ↦ Real.exp (-(lam * τ))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hint_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun τ : ℝ ↦ τ ^ (-1 / 2 : ℝ) * Real.exp (-(lam * τ))) volume a b := by
    intro a b ha hab
    have hrpow : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (-1 / 2 : ℝ)) volume a b :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine hrpow.mono_fun'
      ((continuous_id.measurable.pow_const (-1 / 2 : ℝ)).mul
        hcont_exp.measurable).aestronglyMeasurable ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτpos : 0 < τ := ha.trans_lt hτ.1
    have hτnonneg : 0 ≤ τ ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hτpos.le _
    have hexp_le : Real.exp (-(lam * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hτnonneg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right hτnonneg hexp_le
  have hpart0 : ∀ b : ℝ, 0 ≤ b →
      ∫ τ in (0 : ℝ)..b, τ ^ (-1 / 2 : ℝ) * Real.exp (-(lam * τ)) ≤ 2 * Real.sqrt b := by
    intro b hb
    have hle : ∫ τ in (0 : ℝ)..b, τ ^ (-1 / 2 : ℝ) * Real.exp (-(lam * τ)) ≤
        ∫ τ in (0 : ℝ)..b, τ ^ (-1 / 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on hb (hint_sub 0 b le_rfl hb)
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)) fun τ hτ ↦ ?_
      exact mul_le_of_le_one_right (Real.rpow_nonneg hτ.1 _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hτ.1]))
    have hval : ∫ τ in (0 : ℝ)..b, τ ^ (-1 / 2 : ℝ) = 2 * Real.sqrt b := by
      rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
        show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      ring
    linarith
  set r : ℝ := lam⁻¹
  have hr : 0 < r := inv_pos.mpr hlam
  have hsqrtr : Real.sqrt r = (Real.sqrt lam)⁻¹ := Real.sqrt_inv lam
  rcases le_total t r with htr | hrt
  · calc ∫ τ in (0 : ℝ)..t, τ ^ (-1 / 2 : ℝ) * Real.exp (-(lam * τ))
        ≤ 2 * Real.sqrt t := hpart0 t ht
      _ ≤ 2 * Real.sqrt r := by gcongr
      _ = 2 / Real.sqrt lam := by rw [hsqrtr, div_eq_mul_inv]
      _ ≤ 3 / Real.sqrt lam := by gcongr; norm_num
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 r le_rfl hr.le) (hint_sub r t hr.le hrt)
    have hfirst :
        ∫ τ in (0 : ℝ)..r, τ ^ (-1 / 2 : ℝ) * Real.exp (-(lam * τ)) ≤ 2 / Real.sqrt lam := by
      calc ∫ τ in (0 : ℝ)..r, τ ^ (-1 / 2 : ℝ) * Real.exp (-(lam * τ))
          ≤ 2 * Real.sqrt r := hpart0 r hr.le
        _ = 2 / Real.sqrt lam := by rw [hsqrtr, div_eq_mul_inv]
    have hsecond : ∫ τ in r..t, τ ^ (-1 / 2 : ℝ) * Real.exp (-(lam * τ)) ≤ 1 / Real.sqrt lam := by
      have hrpow_r : r ^ (-1 / 2 : ℝ) = Real.sqrt lam := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hr.le,
          ← Real.sqrt_eq_rpow, hsqrtr, inv_inv]
      have hmono : ∫ τ in r..t, τ ^ (-1 / 2 : ℝ) * Real.exp (-(lam * τ)) ≤
          ∫ τ in r..t, Real.sqrt lam * Real.exp ((-lam) * τ) := by
        refine intervalIntegral.integral_mono_on hrt (hint_sub r t hr.le hrt)
          ((hcont_exp.const_mul (Real.sqrt lam)).intervalIntegrable r t |>.congr fun τ _ ↦ by
            ring_nf) fun τ hτ ↦ ?_
        have hτle : τ ^ (-1 / 2 : ℝ) ≤ Real.sqrt lam := by
          rw [← hrpow_r]
          exact Real.rpow_le_rpow_of_nonpos hr hτ.1 (by norm_num)
        rw [show -(lam * τ) = (-lam) * τ by ring]
        exact mul_le_mul_of_nonneg_right hτle (Real.exp_pos _).le
      have hexp_int : ∫ τ in r..t, Real.sqrt lam * Real.exp ((-lam) * τ) ≤ 1 / Real.sqrt lam := by
        rw [intervalIntegral.integral_const_mul,
          TauCeti.integral_exp_mul (neg_ne_zero.mpr hlam.ne')]
        have h1 : (Real.exp (-lam * t) - Real.exp (-lam * r)) / -lam ≤ 1 / lam := by
          rw [div_neg, ← neg_div, neg_sub]
          refine div_le_div_of_nonneg_right ?_ hlam.le
          have hle1 : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          linarith [Real.exp_pos (-lam * t)]
        calc Real.sqrt lam * ((Real.exp (-lam * t) - Real.exp (-lam * r)) / -lam)
            ≤ Real.sqrt lam * (1 / lam) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg lam)
          _ = 1 / Real.sqrt lam := by
              have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
              have hsne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
              field_simp [hsne, hlam.ne']
              linarith
      exact hmono.trans hexp_int
    have hsum : 2 / Real.sqrt lam + 1 / Real.sqrt lam = 3 / Real.sqrt lam := by ring
    linarith

/-- Nonnegative sequence satisfying `W (n + 1) = (1 / 2) * W n + b n` with summable `b ≥ 0` is
summable. -/
theorem summable_of_half_rec {W b : ℕ → ℝ} (hW0 : 0 ≤ W 0) (hb0 : ∀ n, 0 ≤ b n)
    (hb : Summable b) (hrec : ∀ n, W (n + 1) = (1 / 2 : ℝ) * W n + b n) :
    Summable W := by
  have hW_nonneg : ∀ n, 0 ≤ W n := fun n ↦ by
    induction n with
    | zero => exact hW0
    | succ n ih => rw [hrec n]; linarith [hb0 n]
  refine summable_of_sum_range_le hW_nonneg (c := 2 * (W 0 + ∑' n, b n)) fun N ↦ ?_
  have hsum : ∑ n ∈ Finset.range (N + 1), W n =
      W 0 + (1 / 2 : ℝ) * (∑ n ∈ Finset.range N, W n) + ∑ n ∈ Finset.range N, b n := by
    rw [Finset.sum_range_succ']
    simp_rw [hrec]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hle : ∑ n ∈ Finset.range N, W n ≤ ∑ n ∈ Finset.range (N + 1), W n := by
    rw [Finset.sum_range_succ]
    linarith [hW_nonneg N]
  have hb_le : ∑ n ∈ Finset.range N, b n ≤ ∑' n, b n :=
    hb.sum_le_tsum (Finset.range N) (fun n _ ↦ hb0 n)
  linarith

/-- Uniform limit on `s` from a summable bound on consecutive differences. -/
theorem exists_tendstoUniformlyOn_of_summable_diff {α : Type*} {s : Set α}
    {f : ℕ → α → ℝ} {D : ℕ → ℝ} (hD : Summable D)
    (hdiff : ∀ n, ∀ p ∈ s, |f (n + 1) p - f n p| ≤ D n) :
    ∃ g : α → ℝ, TendstoUniformlyOn f g atTop s ∧
      ∀ n, ∀ p ∈ s, |g p - f n p| ≤ ∑' k, D (n + k) := by
  let g : α → ℝ := fun p ↦ f 0 p + ∑' k, (f (k + 1) p - f k p)
  have hsum_p : ∀ p ∈ s, Summable (fun k ↦ f (k + 1) p - f k p) := fun p hp ↦
    Summable.of_norm_bounded hD fun k ↦ by simpa [Real.norm_eq_abs] using hdiff k p hp
  have hbound : ∀ n, ∀ p ∈ s, |g p - f n p| ≤ ∑' k, D (n + k) := fun n p hp ↦ by
    have htele : ∑ k ∈ Finset.range n, (f (k + 1) p - f k p) = f n p - f 0 p :=
      Finset.sum_range_sub (fun k ↦ f k p) n
    have htail := (hsum_p p hp).sum_add_tsum_nat_add n
    have hgp : g p - f n p = ∑' k, (f (n + k + 1) p - f (n + k) p) := by
      dsimp only [g]
      have : f 0 p + (∑ k ∈ Finset.range n, (f (k + 1) p - f k p) +
          ∑' k, (f (k + n + 1) p - f (k + n) p)) =
          f n p + ∑' k, (f (n + k + 1) p - f (n + k) p) := by
        rw [htele]
        have hcomm : (∑' k, (f (k + n + 1) p - f (k + n) p)) =
            ∑' k, (f (n + k + 1) p - f (n + k) p) := by
          congr 1; funext k; rw [Nat.add_comm k n]
        rw [hcomm]; ring
      linarith [htail]
    rw [hgp]
    have hDshift : Summable (fun k ↦ D (n + k)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).mpr hD
    have hnorm :=
      norm_tsum_le_tsum_norm ((hsum_p p hp).comp_injective (add_right_injective n) |>.norm)
    have hcomm2 : (fun k ↦ f (n + k + 1) p - f (n + k) p) =
        (fun k ↦ f (k + 1) p - f k p) ∘ (· + n) := by
      funext k; simp [Nat.add_comm]
    have hnorm2 : |∑' k, (f (n + k + 1) p - f (n + k) p)| ≤
        ∑' k, |f (n + k + 1) p - f (n + k) p| := by
      rw [← Real.norm_eq_abs]
      simpa [hcomm2, Real.norm_eq_abs, Nat.add_comm] using hnorm
    refine hnorm2.trans ?_
    exact Summable.tsum_le_tsum (fun k ↦ hdiff (n + k) p hp)
      (Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) (fun k ↦ hdiff (n + k) p hp) hDshift)
      hDshift
  refine ⟨g, ?_, hbound⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail_lim : Tendsto (fun n ↦ ∑' k, D (n + k)) atTop (𝓝 0) := by
    have hsub : ∀ n, ∑' k, D (n + k) = (∑' k, D k) - ∑ k ∈ Finset.range n, D k := fun n ↦ by
      have hsplit := hD.sum_add_tsum_nat_add n
      have hcomm : (∑' k, D (k + n)) = ∑' k, D (n + k) := by
        congr 1; funext k; rw [Nat.add_comm]
      linarith [hsplit, hcomm]
    simp_rw [hsub]
    have hlim := (tendsto_const_nhds (x := ∑' k, D k)).sub hD.hasSum.tendsto_sum_nat
    rwa [sub_self] at hlim
  filter_upwards [htail_lim.eventually (gt_mem_nhds hε)] with n hn p hp
  rw [Real.dist_eq]
  exact (hbound n p hp).trans_lt hn

/-- Fatou-based `L¹` integrability and norm preservation under pointwise convergence. -/
theorem integrable_and_integral_abs_le_of_tendsto {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hg_meas : AEStronglyMeasurable g volume)
    (hf_int : ∀ n, Integrable (f n)) (hf_le : ∀ n, ∫ x, |f n x| ≤ R)
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Integrable g ∧ ∫ x, |g x| ≤ R := by
  have hlint : ∫⁻ x, ‖g x‖ₑ ≤ ENNReal.ofReal R := by
    have hfatou : ∫⁻ x, ‖g x‖ₑ ≤ Filter.liminf (fun n ↦ ∫⁻ x, ‖f n x‖ₑ) atTop := by
      have hpt : ∀ x, ‖g x‖ₑ = Filter.liminf (fun n ↦ ‖f n x‖ₑ) atTop := fun x ↦
        ((hlim x).eNorm).liminf_eq.symm
      simp_rw [hpt]
      exact lintegral_liminf_le' fun n ↦ (hf_int n).aestronglyMeasurable.eNorm
    refine hfatou.trans ?_
    refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf_int n)]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hf_le n)
  have hg_int : Integrable g := ⟨hg_meas, hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hg_int, ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hg_int] at hlint
  have hnorm : ∫ x, ‖g x‖ ≤ R := (ENNReal.ofReal_le_ofReal_iff hR).mp hlint
  simpa [Real.norm_eq_abs] using hnorm

/-- Tail `L¹` convergence bound from geometric consecutive `L¹` differences. -/
theorem integral_abs_sub_le_of_geom_L1 {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {D₀ : ℝ}
    (hD₀ : 0 ≤ D₀) (hg_meas : AEStronglyMeasurable g volume)
    (hf_int : ∀ n, Integrable (f n))
    (hdiff : ∀ n, ∫ x, |f (n + 1) x - f n x| ≤ (1 / 2 : ℝ) ^ n * D₀)
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) (n : ℕ) :
    ∫ x, |g x - f n x| ≤ 2 * (1 / 2 : ℝ) ^ n * D₀ := by
  have hstep : ∀ k : ℕ, ∫ x, |f (n + k) x - f n x| ≤ 2 * (1 / 2 : ℝ) ^ n * D₀ := fun k ↦ by
    have htri : ∀ x, |f (n + k) x - f n x| ≤
        ∑ j ∈ Finset.range k, |f (n + j + 1) x - f (n + j) x| := fun x ↦ by
      have htele : f (n + k) x - f n x = ∑ j ∈ Finset.range k, (f (n + j + 1) x - f (n + j) x) :=
        (Finset.sum_range_sub (fun j ↦ f (n + j) x) k).symm
      rw [htele]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsum_int : Integrable
        (fun x ↦ ∑ j ∈ Finset.range k, |f (n + j + 1) x - f (n + j) x|) :=
      integrable_finsetSum _ fun j _ ↦ ((hf_int (n + j + 1)).sub (hf_int (n + j))).abs
    have hle1 : ∫ x, |f (n + k) x - f n x| ≤
        ∑ j ∈ Finset.range k, ∫ x, |f (n + j + 1) x - f (n + j) x| := by
      calc ∫ x, |f (n + k) x - f n x|
          ≤ ∫ x, ∑ j ∈ Finset.range k, |f (n + j + 1) x - f (n + j) x| :=
            integral_mono ((hf_int (n + k)).sub (hf_int n)).abs hsum_int htri
        _ = ∑ j ∈ Finset.range k, ∫ x, |f (n + j + 1) x - f (n + j) x| :=
            integral_finsetSum _ fun j _ ↦ ((hf_int (n + j + 1)).sub (hf_int (n + j))).abs
    have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + j) * D₀ ≤ 2 * (1 / 2 : ℝ) ^ n * D₀ := by
      have h1 : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + j) * D₀ =
          ((1 / 2 : ℝ) ^ n * D₀) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]; ring
      rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hle2 : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) ≤ 2 := by
        have hpos : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith [show ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) by ring]
      calc (1 / 2 : ℝ) ^ n * D₀ * (((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1))
          ≤ (1 / 2 : ℝ) ^ n * D₀ * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ n * D₀ := by ring
    refine hle1.trans ((Finset.sum_le_sum fun j _ ↦ hdiff (n + j)).trans hgeom)
  have hshift : Tendsto (fun k : ℕ ↦ n + k) atTop atTop :=
    (tendsto_add_atTop_nat n).congr fun k ↦ Nat.add_comm k n
  have hres := integrable_and_integral_abs_le_of_tendsto
    (f := fun k x ↦ f (n + k) x - f n x) (g := fun x ↦ g x - f n x)
    (R := 2 * (1 / 2 : ℝ) ^ n * D₀) (by positivity)
    (hg_meas.sub (hf_int n).aestronglyMeasurable)
    (fun k ↦ (hf_int (n + k)).sub (hf_int n)) hstep
    (fun x ↦ ((hlim x).comp hshift).sub tendsto_const_nhds)
  exact hres.2

end AnalyticHelpers

section HeatPotentials

/-- Scale-invariant `L¹` constant `C₁ ≥ 1` for the first derivative of the 1D heat kernel. -/
theorem exists_heatKernelDerivConst :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ τ : ℝ, 0 < τ →
      ∫ z : ℝ, |deriv (TauCeti.heatKernel τ) z| ≤ C₁ * τ ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 1
  refine ⟨max C 1, le_max_right _ _, fun τ hτ ↦ ?_⟩
  have h1 := hC τ hτ
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, Real.norm_eq_abs,
    Nat.cast_one] at h1
  refine h1.trans ?_
  have hpos : 0 ≤ τ ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hτ.le _
  rw [show -(1 : ℝ) / 2 = -1 / 2 by ring]
  exact mul_le_mul_of_nonneg_right (le_max_left C 1) hpos

/-- Young `L¹ * L¹ → L¹` convolution estimate on `ℝ`. -/
theorem integrable_convolution_and_integral_abs_le {K g : ℝ → ℝ}
    (hK : Integrable K) (hg : Integrable g) :
    Integrable (K ⋆ g) ∧ ∫ x, |(K ⋆ g) x| ≤ (∫ z, |K z|) * (∫ y, |g y|) := by
  have hmeas : AEStronglyMeasurable (K ⋆ g) volume :=
    hK.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg.aestronglyMeasurable
  have hlint : ∫⁻ x, ‖(K ⋆ g) x‖ₑ ≤ (∫⁻ z, ‖K z‖ₑ) * (∫⁻ y, ‖g y‖ₑ) := by
    calc ∫⁻ x, ‖(K ⋆ g) x‖ₑ
        ≤ ∫⁻ x, ∫⁻ z, ‖K z‖ₑ * ‖g (x - z)‖ₑ := by
          refine lintegral_mono fun x ↦ ?_
          simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          exact (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono fun z ↦ by simp)
      _ = ∫⁻ z, ∫⁻ x, ‖K z‖ₑ * ‖g (x - z)‖ₑ := by
          refine lintegral_lintegral_swap ?_
          exact (hK.aestronglyMeasurable.eNorm.comp_snd).mul
            ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_sub_of_right_invariant volume volume)).eNorm)
      _ = ∫⁻ z, ‖K z‖ₑ * (∫⁻ y, ‖g y‖ₑ) := by
          refine lintegral_congr fun z ↦ ?_
          have hgz : AEMeasurable (fun x ↦ ‖g (x - z)‖ₑ) volume :=
            (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
              (measurePreserving_sub_right volume z).quasiMeasurePreserving).eNorm
          rw [lintegral_const_mul'' _ hgz, lintegral_sub_right_eq_self (fun y ↦ ‖g y‖ₑ) z]
      _ = (∫⁻ z, ‖K z‖ₑ) * (∫⁻ y, ‖g y‖ₑ) :=
          lintegral_mul_const'' _ hK.aestronglyMeasurable.eNorm
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hK, ← ofReal_integral_norm_eq_lintegral_eNorm hg,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)] at hlint
  have hint : Integrable (K ⋆ g) := ⟨hmeas, hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint] at hlint
  have hle := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _))).mp hlint
  simpa [Real.norm_eq_abs] using hle

/-- First spatial derivative of the 1D heat kernel in closed form. -/
private lemma deriv_heatKernel_eq {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    deriv (TauCeti.heatKernel τ) z = -(z / (2 * τ)) * TauCeti.heatKernel τ z := by
  set c : ℝ := (4 * Real.pi * τ) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2)
  have hfun : (TauCeti.heatKernel τ : ℝ → ℝ) = fun y ↦ c * Real.exp (-(y ^ 2) / (4 * τ)) := by
    funext y
    rw [TauCeti.heatKernel_apply, Real.norm_eq_abs, sq_abs]
  have hsq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / (4 * τ)) (-(2 * z) / (4 * τ)) z := by
    simpa [pow_one] using (((hasDerivAt_id z).pow 2).neg).div_const (4 * τ)
  rw [hfun]
  have hd := (hsq.exp.const_mul c).deriv
  rw [hd]
  have hτne : τ ≠ 0 := hτ.ne'
  field_simp [hτne]; ring

private lemma integrable_deriv_heatKernel {τ : ℝ} (hτ : 0 < τ) :
    Integrable (deriv (TauCeti.heatKernel τ : ℝ → ℝ)) := by
  have h1 := TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) hτ 1
  have hcont : Continuous (deriv (TauCeti.heatKernel τ : ℝ → ℝ)) :=
    ((TauCeti.contDiff_heatKernel (E := ℝ) (k := 2) τ).continuous_deriv (by norm_num))
  refine h1.norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one]

/-- On `ℝ`, the derivative of a heat convolution equals convolution with `deriv (heatKernel τ)`. -/
private lemma deriv_heatKernel_convolution_eq {τ M : ℝ} (hτ : 0 < τ) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (x : ℝ) :
    deriv (TauCeti.heatKernel τ ⋆ g) x = (deriv (TauCeti.heatKernel τ) ⋆ g) x := by
  have h1 := TauCeti.iteratedFDeriv_heatKernel_convolution (E := ℝ) hτ hg
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y) 1 x
  have hfe : deriv (TauCeti.heatKernel τ ⋆ g) x =
      iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ ⋆ g) x (fun _ ↦ 1) := by
    rw [← iteratedDeriv_one, iteratedDeriv_eq_iteratedFDeriv]
  have hint : Integrable (fun z : ℝ ↦
      (iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : ℝ → ℝ) z).smulRight (g (x - z))) := by
    have hK := (TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) hτ 1).norm.mul_const M
    have hmeas : AEStronglyMeasurable (fun z : ℝ ↦
        (iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : ℝ → ℝ) z).smulRight (g (x - z))) volume := by
      have hKcont : Continuous (iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : ℝ → ℝ)) :=
        (TauCeti.contDiff_heatKernel (E := ℝ) (k := ⊤) τ).continuous_iteratedFDeriv le_top
      have hg' : AEStronglyMeasurable (fun z : ℝ ↦ g (x - z)) volume :=
        hg.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x)
      exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ ℝ) ℝ).continuous₂
        |>.comp_aestronglyMeasurable (hKcont.aestronglyMeasurable.prodMk hg')
    refine hK.mono' hmeas (ae_of_all _ fun z ↦ ?_)
    rw [ContinuousMultilinearMap.norm_smulRight, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  rw [hfe, h1, ContinuousMultilinearMap.integral_apply hint]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    ContinuousMultilinearMap.smulRight_apply]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one]

/-- Young `L¹` bound for `heatCauchyPotential g t` when `t ≥ 0`. -/
theorem integrable_heatCauchyPotential_and_integral_abs_le {g : ℝ → ℝ}
    (hg : Integrable g) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (TauCeti.heatCauchyPotential g t) ∧
      ∫ x, |TauCeti.heatCauchyPotential g t x| ≤ ∫ x, |g x| := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [TauCeti.heatCauchyPotential_zero]
    exact ⟨hg, le_rfl⟩
  · rw [TauCeti.heatCauchyPotential_eq_convolution_fun g ht]
    obtain ⟨hint, hle⟩ :=
      integrable_convolution_and_integral_abs_le (TauCeti.integrable_heatKernel (E := ℝ) ht) hg
    have hK1 : ∫ z : ℝ, |TauCeti.heatKernel t z| = 1 := by
      have : (fun z : ℝ ↦ |TauCeti.heatKernel t z|) = TauCeti.heatKernel t :=
        funext fun z ↦ abs_of_pos (TauCeti.heatKernel_pos ht z)
      rw [this, TauCeti.integral_heatKernel ht]
    rw [hK1, one_mul] at hle
    exact ⟨hint, hle⟩

/-- Spatial derivatives of all orders commute with `TauCeti.heatCauchyPotential`. -/
theorem iteratedDeriv_heatCauchyPotential {g : ℝ → ℝ} {m : ℕ}
    (hg : ContDiff ℝ m g) (hbdd : ∀ j ≤ m, ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv j g x| ≤ C)
    (t : ℝ) :
    ContDiff ℝ m (TauCeti.heatCauchyPotential g t) ∧
      ∀ j ≤ m, iteratedDeriv j (TauCeti.heatCauchyPotential g t) =
        TauCeti.heatCauchyPotential (iteratedDeriv j g) t := by
  induction m generalizing g with
  | zero =>
    obtain ⟨C, hC⟩ := hbdd 0 le_rfl
    have hcont : Continuous (TauCeti.heatCauchyPotential g t) :=
      (TauCeti.continuous_heatCauchyPotential hg.continuous
        (fun x ↦ by simpa [Real.norm_eq_abs] using hC x)).comp
        (continuous_const.prodMk continuous_id)
    exact ⟨contDiff_zero.mpr hcont, fun j hj ↦ by
      obtain rfl := Nat.le_zero.mp hj
      simp [iteratedDeriv_zero]⟩
  | succ m ih =>
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    obtain ⟨C₁, hC₁⟩ := hbdd 1 (Nat.succ_le_succ (Nat.zero_le m))
    have hfderiv_bdd : ∀ y : ℝ, ‖fderiv ℝ g y‖ ≤ C₁ := fun y ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact hC₁ y
    have hderiv_eq : deriv (TauCeti.heatCauchyPotential g t) =
        TauCeti.heatCauchyPotential (deriv g) t := by
      funext x
      have hfd := TauCeti.hasFDerivAt_heatCauchyPotential
        (fun y ↦ (hg1.differentiable one_ne_zero y).hasFDerivAt)
        (hg1.continuous_fderiv one_ne_zero) hfderiv_bdd t x
      have h1 : deriv (TauCeti.heatCauchyPotential g t) x =
          TauCeti.heatCauchyPotential (fderiv ℝ g) t x 1 := by
        simpa using hfd.hasDerivAt.deriv
      have h2 : TauCeti.heatCauchyPotential (fderiv ℝ g) t x 1 =
          TauCeti.heatCauchyPotential (deriv g) t x := by
        rw [TauCeti.heatCauchyPotential_def, TauCeti.heatCauchyPotential_def]
        have hint := TauCeti.integrable_heatKernel_one_smul_sub_smul_of_norm_le
          (hg1.continuous_fderiv one_ne_zero) hfderiv_bdd x (Real.sqrt t)
        change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ y, _) = _
        rw [← ContinuousLinearMap.integral_comp_comm
          (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) hint]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul]
        rfl
      exact h1.trans h2
    have hdg_cd : ContDiff ℝ m (deriv g) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hg
      exact hg.2.2
    have hdg_bdd : ∀ j ≤ m, ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv j (deriv g) x| ≤ C := fun j hj ↦ by
      obtain ⟨C, hC⟩ := hbdd (j + 1) (Nat.succ_le_succ hj)
      refine ⟨C, fun x ↦ ?_⟩
      rw [← iteratedDeriv_succ']
      exact hC x
    obtain ⟨hd_cd, hd_iter⟩ := ih hdg_cd hdg_bdd
    have hdiff : Differentiable ℝ (TauCeti.heatCauchyPotential g t) := fun x ↦
      (TauCeti.hasFDerivAt_heatCauchyPotential
        (fun y ↦ (hg1.differentiable one_ne_zero y).hasFDerivAt)
        (hg1.continuous_fderiv one_ne_zero) hfderiv_bdd t x).differentiableAt
    have hcd : ContDiff ℝ (m + 1 : ℕ) (TauCeti.heatCauchyPotential g t) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hdiff, by simp, ?_⟩
      rw [hderiv_eq]
      exact hd_cd
    refine ⟨hcd, fun j hj ↦ ?_⟩
    cases j with
    | zero => simp [iteratedDeriv_zero]
    | succ j =>
      rw [iteratedDeriv_succ', hderiv_eq, hd_iter j (Nat.le_of_succ_le_succ hj),
        ← iteratedDeriv_succ']

/-- Tonelli `L¹` bound for an interval integral `x ↦ ∫ s in 0..t, Φ s x`. -/
private lemma integrable_intervalIntegral_and_integral_abs_le {Φ : ℝ → ℝ → ℝ} {B : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hΦ_meas : StronglyMeasurable (Function.uncurry Φ))
    (hB_int : IntervalIntegrable B volume 0 t) (hB_nonneg : ∀ s ∈ Ioc 0 t, 0 ≤ B s)
    (hΦ_L1 : ∀ s ∈ Ioc 0 t, Integrable (Φ s) ∧ ∫ x, |Φ s x| ≤ B s) :
    Integrable (fun x ↦ ∫ s in (0 : ℝ)..t, Φ s x) ∧
      ∫ x, |∫ s in (0 : ℝ)..t, Φ s x| ≤ ∫ s in (0 : ℝ)..t, B s := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ∫ s in (0 : ℝ)..t, Φ s x) volume := by
    have heq : (fun x ↦ ∫ s in (0 : ℝ)..t, Φ s x) =
        fun x ↦ ∫ s in Ioc 0 t, Φ s x := funext fun x ↦ intervalIntegral.integral_of_le ht
    rw [heq]
    exact hΦ_meas.integral_prod_left'.aestronglyMeasurable
  have hlint : ∫⁻ x, ‖∫ s in (0 : ℝ)..t, Φ s x‖ₑ ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..t, B s) := by
    calc ∫⁻ x, ‖∫ s in (0 : ℝ)..t, Φ s x‖ₑ
        ≤ ∫⁻ x, ∫⁻ s in Ioc 0 t, ‖Φ s x‖ₑ := by
          refine lintegral_mono fun x ↦ ?_
          rw [intervalIntegral.integral_of_le ht]
          exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ s in Ioc 0 t, ∫⁻ x, ‖Φ s x‖ₑ := by
          refine (lintegral_lintegral_swap ?_).symm
          exact hΦ_meas.eNorm.aemeasurable
      _ ≤ ∫⁻ s in Ioc 0 t, ENNReal.ofReal (B s) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (hΦ_L1 s hs).1]
          exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using (hΦ_L1 s hs).2)
      _ = ENNReal.ofReal (∫ s in (0 : ℝ)..t, B s) := by
          rw [intervalIntegral.integral_of_le ht,
            ofReal_integral_eq_lintegral_ofReal (hB_int.1)
              (ae_restrict_of_forall_mem measurableSet_Ioc hB_nonneg)]
  have hint : Integrable (fun x ↦ ∫ s in (0 : ℝ)..t, Φ s x) :=
    ⟨hmeas, hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint] at hlint
  have hB_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, B s := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_nonneg measurableSet_Ioc hB_nonneg
  have hle := (ENNReal.ofReal_le_ofReal_iff hB_int_nonneg).mp hlint
  simpa [Real.norm_eq_abs] using hle

/-- `L¹` bound for `TauCeti.heatDuhamelPotential f t`. -/
theorem integrable_heatDuhamelPotential_and_integral_abs_le {f : ℝ → ℝ → ℝ} {M₁ t : ℝ}
    (ht : 0 ≤ t) (hM₁ : 0 ≤ M₁) (hf_cont : Continuous (Function.uncurry f))
    (hf_L1 : ∀ s ∈ Ioc 0 t, Integrable (f s) ∧ ∫ y, |f s y| ≤ M₁) :
    Integrable (TauCeti.heatDuhamelPotential f t) ∧
      ∫ x, |TauCeti.heatDuhamelPotential f t x| ≤ M₁ * t := by
  have hK_meas : Measurable (fun q : ℝ × ℝ ↦ TauCeti.heatKernel q.1 q.2) := by
    simp only [TauCeti.heatKernel_apply]
    fun_prop
  have hΦ_meas : StronglyMeasurable
      (Function.uncurry fun s x ↦ (TauCeti.heatKernel (t - s) ⋆ f s) x) := by
    simp only [Function.uncurry_def, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine StronglyMeasurable.integral_prod_right'
      (f := fun p : (ℝ × ℝ) × ℝ ↦ TauCeti.heatKernel (t - p.1.1) p.2 * f p.1.1 (p.1.2 - p.2)) ?_
    exact (hK_meas.comp ((measurable_const.sub measurable_fst.fst).prodMk
      measurable_snd)).stronglyMeasurable.mul
      (hf_cont.stronglyMeasurable.comp_measurable
        (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)))
  have hres := integrable_intervalIntegral_and_integral_abs_le ht hΦ_meas
    (intervalIntegrable_const (c := M₁)) (fun _ _ ↦ hM₁) fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hlt
      · have hK0 : (TauCeti.heatKernel (0 : ℝ) : ℝ → ℝ) = 0 := by
          funext z; simp [TauCeti.heatKernel_apply]
        simp [hK0, hM₁]
      · have hts : 0 < t - s := sub_pos.mpr hlt
        obtain ⟨hint, hle⟩ := integrable_convolution_and_integral_abs_le
          (TauCeti.integrable_heatKernel (E := ℝ) hts) (hf_L1 s hs).1
        have hK1 : ∫ z : ℝ, |TauCeti.heatKernel (t - s) z| = 1 := by
          have : (fun z : ℝ ↦ |TauCeti.heatKernel (t - s) z|) = TauCeti.heatKernel (t - s) :=
            funext fun z ↦ abs_of_pos (TauCeti.heatKernel_pos hts z)
          rw [this, TauCeti.integral_heatKernel hts]
        rw [hK1, one_mul] at hle
        exact ⟨hint, hle.trans (hf_L1 s hs).2⟩
  have hfun : TauCeti.heatDuhamelPotential f t =
      fun x ↦ ∫ s in (0 : ℝ)..t, (TauCeti.heatKernel (t - s) ⋆ f s) x :=
    funext (TauCeti.heatDuhamelPotential_def f t)
  rw [hfun]
  simpa [mul_comm] using hres

/-- `L¹` bound for `deriv (TauCeti.heatDuhamelPotential f t)`. -/
theorem integrable_deriv_heatDuhamelPotential_and_integral_abs_le {C₁ M M₁ t : ℝ}
    (hC₁ : ∀ τ : ℝ, 0 < τ → ∫ z : ℝ, |deriv (TauCeti.heatKernel τ) z| ≤ C₁ * τ ^ (-1 / 2 : ℝ))
    (hC₁_nonneg : 0 ≤ C₁) (ht : 0 ≤ t) (hM₁ : 0 ≤ M₁) {f : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∀ s y, |f s y| ≤ M)
    (hf_L1 : ∀ s ∈ Ioc 0 t, Integrable (f s) ∧ ∫ y, |f s y| ≤ M₁) :
    Integrable (deriv (TauCeti.heatDuhamelPotential f t)) ∧
      ∫ x, |deriv (TauCeti.heatDuhamelPotential f t) x| ≤ 2 * C₁ * M₁ * Real.sqrt t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [TauCeti.heatDuhamelPotential_zero]
  have hK_meas : Measurable (fun q : ℝ × ℝ ↦ TauCeti.heatKernel q.1 q.2) := by
    simp only [TauCeti.heatKernel_apply]
    fun_prop
  let Φ : ℝ → ℝ → ℝ := fun s x ↦
    if s < t then
      ∫ y : ℝ, (-(y / (2 * (t - s))) * TauCeti.heatKernel (t - s) y) * f s (x - y)
    else 0
  have hΦ_meas : StronglyMeasurable (Function.uncurry Φ) := by
    refine StronglyMeasurable.ite (measurableSet_lt measurable_fst measurable_const) ?_
      stronglyMeasurable_const
    refine StronglyMeasurable.integral_prod_right'
      (f := fun p : (ℝ × ℝ) × ℝ ↦
        (-(p.2 / (2 * (t - p.1.1))) * TauCeti.heatKernel (t - p.1.1) p.2) *
          f p.1.1 (p.1.2 - p.2)) ?_
    have hm1 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        -(p.2 / (2 * (t - p.1.1))) * TauCeti.heatKernel (t - p.1.1) p.2) :=
      ((measurable_snd.div
        (measurable_const.mul (measurable_const.sub measurable_fst.fst))).neg).mul
        (hK_meas.comp ((measurable_const.sub measurable_fst.fst).prodMk measurable_snd))
    exact hm1.stronglyMeasurable.mul
      (hf_cont.stronglyMeasurable.comp_measurable
        (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)))
  have hΦ_eq : ∀ s < t, ∀ x, Φ s x = deriv (TauCeti.heatKernel (t - s) ⋆ f s) x := fun s hs x ↦ by
    have hts : 0 < t - s := sub_pos.mpr hs
    have hfs : AEStronglyMeasurable (f s) volume :=
      (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    rw [deriv_heatKernel_convolution_eq hts hfs (hf_bdd s) x]
    simp only [Φ, hs, ↓reduceIte, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [deriv_heatKernel_eq hts y]
  have hderiv_eq : deriv (TauCeti.heatDuhamelPotential f t) =
      fun x ↦ ∫ s in (0 : ℝ)..t, Φ s x := by
    have hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M :=
      ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd s y
    have hid := TauCeti.iteratedFDeriv_heatDuhamelPotential (E := ℝ)
      hf_cont.stronglyMeasurable hfM ht (k := 1) le_rfl
    funext x
    have h1 : deriv (TauCeti.heatDuhamelPotential f t) x =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ (fun _ ↦ 1))
          (∫ s in (0 : ℝ)..t,
            iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - s) ⋆ f s) x) := by
      rw [← iteratedDeriv_one, iteratedDeriv_eq_iteratedFDeriv, congrFun hid x]
      rfl
    have hint_s := TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution (E := ℝ)
      hf_cont.stronglyMeasurable hfM ht (k := 1) le_rfl x
    rw [h1, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_s]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [ContinuousMultilinearMap.apply_apply, ← iteratedDeriv_eq_iteratedFDeriv,
      iteratedDeriv_one, hΦ_eq s hs.2 x]
  have hB_int : IntervalIntegrable (fun s : ℝ ↦ C₁ * M₁ * (t - s) ^ (-1 / 2 : ℝ)) volume 0 t :=
    (TauCeti.intervalIntegrable_sub_rpow (by norm_num) 0 t).const_mul (C₁ * M₁)
  have hres := integrable_intervalIntegral_and_integral_abs_le ht.le hΦ_meas hB_int
    (fun s hs ↦ mul_nonneg (mul_nonneg hC₁_nonneg hM₁)
      (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)) fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hlt
      · simp [Φ]
      · have hts : 0 < t - s := sub_pos.mpr hlt
        have hslice : Φ s = deriv (TauCeti.heatKernel (t - s)) ⋆ f s := funext fun x ↦ by
          have hfs : AEStronglyMeasurable (f s) volume :=
            (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          rw [hΦ_eq s hlt x, deriv_heatKernel_convolution_eq hts hfs (hf_bdd s) x]
        rw [hslice]
        obtain ⟨hint, hle⟩ := integrable_convolution_and_integral_abs_le
          (integrable_deriv_heatKernel hts) (hf_L1 s hs).1
        refine ⟨hint, hle.trans ?_⟩
        calc (∫ z, |deriv (TauCeti.heatKernel (t - s)) z|) * (∫ y, |f s y|)
            ≤ (C₁ * (t - s) ^ (-1 / 2 : ℝ)) * M₁ :=
              mul_le_mul (hC₁ (t - s) hts) (hf_L1 s hs).2 (integral_nonneg fun _ ↦ abs_nonneg _)
                (mul_nonneg hC₁_nonneg (Real.rpow_nonneg hts.le _))
          _ = C₁ * M₁ * (t - s) ^ (-1 / 2 : ℝ) := by ring
  have hval : ∫ s in (0 : ℝ)..t, C₁ * M₁ * (t - s) ^ (-1 / 2 : ℝ) =
      2 * C₁ * M₁ * Real.sqrt t := by
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_sub_rpow (by norm_num), sub_zero,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  rw [hval] at hres
  rw [hderiv_eq]
  exact hres

/-- Joint continuity of `(t, x) ↦ TauCeti.heatDuhamelPotential f t x` on `[0, ∞) × ℝ` for bounded
jointly continuous forcing `f`. -/
theorem continuousOn_heatDuhamelPotential {f : ℝ → ℝ → ℝ} {M : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∀ s y, |f s y| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ ↦ TauCeti.heatDuhamelPotential f p.1 p.2) (Ici 0 ×ˢ univ) := by
  have hΨ : Continuous fun q : ℝ × ℝ × ℝ ↦
      ∫ y : ℝ, TauCeti.heatKernel 1 y * f (q.2.1 - q.1) (q.2.2 - Real.sqrt q.1 * y) := by
    refine continuous_of_dominated
      (bound := fun y ↦ TauCeti.heatKernel 1 y * M) (fun q ↦ ?_)
      (fun q ↦ ae_of_all _ fun y ↦ ?_)
      ((TauCeti.integrable_heatKernel (E := ℝ) one_pos).mul_const M)
      (ae_of_all _ fun y ↦ ?_)
    · exact ((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.mul
        (hf_cont.comp (by fun_prop :
          Continuous fun y : ℝ ↦ (q.2.1 - q.1, q.2.2 - Real.sqrt q.1 * y)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos one_pos y)]
      exact mul_le_mul_of_nonneg_left (hf_bdd _ _) (TauCeti.heatKernel_pos one_pos y).le
    · exact continuous_const.mul (hf_cont.comp (by fun_prop :
        Continuous fun q : ℝ × ℝ × ℝ ↦ (q.2.1 - q.1, q.2.2 - Real.sqrt q.1 * y)))
  let ind : ℝ × ℝ → ℝ → ℝ := fun p τ ↦
    (Iic p.1).indicator (fun τ ↦ ∫ y : ℝ, TauCeti.heatKernel 1 y *
      f (p.1 - τ) (p.2 - Real.sqrt τ * y)) τ
  have hrep : ∀ {T : ℝ} {p : ℝ × ℝ}, 0 ≤ p.1 → p.1 ≤ T →
      TauCeti.heatDuhamelPotential f p.1 p.2 = ∫ τ in (0 : ℝ)..T, ind p τ := by
    intro T p hp0 hpT
    have hrhs : ∫ τ in (0 : ℝ)..T, ind p τ =
        ∫ τ in (0 : ℝ)..p.1, ∫ y : ℝ, TauCeti.heatKernel 1 y *
          f (p.1 - τ) (p.2 - Real.sqrt τ * y) := by
      rw [intervalIntegral.integral_of_le (hp0.trans hpT), intervalIntegral.integral_of_le hp0]
      simp only [ind]
      rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.2 hpT]
    rw [hrhs, TauCeti.heatDuhamelPotential_def]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun τ ↦ (TauCeti.heatKernel τ ⋆ f (p.1 - τ)) p.2) (a := (0 : ℝ)) (b := p.1) p.1
    simp only [sub_sub_cancel, sub_self, sub_zero] at hsub
    rw [hsub]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hp0, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    simpa [TauCeti.heatCauchyPotential_def, smul_eq_mul] using
      (TauCeti.heatCauchyPotential_eq_convolution (f (p.1 - τ)) hτ.1 p.2).symm
  have hind_cont : ∀ T : ℝ, Continuous fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..T, ind p τ := fun T ↦ by
    rw [continuous_iff_continuousAt]
    intro p₀
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M)
      (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun p ↦ ae_of_all _ fun τ _ ↦ ?_)
      intervalIntegrable_const ?_
    · exact ((hΨ.comp (by fun_prop : Continuous fun τ : ℝ ↦ (τ, p.1, p.2))).stronglyMeasurable
        |>.indicator measurableSet_Iic).aestronglyMeasurable
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      simpa [TauCeti.heatCauchyPotential_def, smul_eq_mul] using
        TauCeti.norm_heatCauchyPotential_le (E := ℝ) (g := f (p.1 - τ)) (M := M)
          (fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd (p.1 - τ) y) τ p.2
    · filter_upwards [Measure.ae_ne volume p₀.1] with τ hτ _
      rcases hτ.lt_or_gt with hlt | hlt
      · refine (hΨ.comp (by fun_prop :
            Continuous fun p : ℝ × ℝ ↦ (τ, p.1, p.2))).continuousAt.congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hlt)] with p hp
        exact indicator_of_mem (mem_Iic.mpr hp.le) _
      · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hlt)] with p hp
        exact indicator_of_notMem (notMem_Iic.mpr hp) _
  rintro p₀ ⟨hp₀, -⟩
  set T : ℝ := p₀.1 + 1
  have hmem : Icc 0 T ×ˢ (univ : Set ℝ) ∈ 𝓝[Ici 0 ×ˢ univ] p₀ := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ, ← Ici_inter_Iic]
    exact prod_mem_prod (inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))) univ_mem
  refine (hind_cont T).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hmem] with p hp
    exact hrep hp.1.1 hp.1.2
  · exact hrep hp₀ (by linarith)

/-- Spatial smoothness and commutation of `iteratedDeriv` with `TauCeti.heatDuhamelPotential`
for smooth forcing with continuous bounded derivatives of all orders. -/
theorem contDiff_and_iteratedDeriv_heatDuhamelPotential {f : ℝ → ℝ → ℝ}
    (hf_cd : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (f s))
    (hf_cont : ∀ k, Continuous (Function.uncurry (fun s x ↦ iteratedDeriv k (f s) x)))
    (hf_bdd : ∀ k, ∃ M, ∀ s x, |iteratedDeriv k (f s) x| ≤ M) :
    (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (TauCeti.heatDuhamelPotential f t)) ∧
    (∀ t ≥ 0, ∀ k, iteratedDeriv k (TauCeti.heatDuhamelPotential f t) =
      TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv k (f s)) t) ∧
    (∀ k, ContinuousOn
      (Function.uncurry (fun t x ↦ iteratedDeriv k (TauCeti.heatDuhamelPotential f t) x))
      (Ici 0 ×ˢ univ)) := by
  have hslice_iter : ∀ (s τ : ℝ) (k : ℕ), 0 < τ →
      iteratedDeriv k (TauCeti.heatKernel τ ⋆ f s) =
        TauCeti.heatKernel τ ⋆ iteratedDeriv k (f s) := fun s τ k hτ ↦ by
    rw [← TauCeti.heatCauchyPotential_eq_convolution_fun (f s) hτ,
      ← TauCeti.heatCauchyPotential_eq_convolution_fun (iteratedDeriv k (f s)) hτ]
    exact (iteratedDeriv_heatCauchyPotential ((hf_cd s).of_le (by simp))
      (fun j _ ↦ by obtain ⟨M, hM⟩ := hf_bdd j; exact ⟨M, hM s⟩) τ).2 k le_rfl
  have hmain : ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
      ContDiff ℝ N (TauCeti.heatDuhamelPotential f t) ∧
        ∀ k ≤ N, iteratedDeriv k (TauCeti.heatDuhamelPotential f t) =
          TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv k (f s)) t := by
    intro N t ht
    rcases ht.eq_or_lt with rfl | ht
    · refine ⟨by rw [TauCeti.heatDuhamelPotential_zero]; exact contDiff_const, fun k _ ↦ ?_⟩
      rw [TauCeti.heatDuhamelPotential_zero, TauCeti.heatDuhamelPotential_zero]
      funext x
      exact iteratedDeriv_const_zero
    choose M hM using hf_bdd
    have hf0_meas : StronglyMeasurable (Function.uncurry f) := by
      simpa [iteratedDeriv_zero] using (hf_cont 0).stronglyMeasurable
    have hae_Ioo : ∀ᵐ s ∂volume.restrict (Ι 0 t), s ∈ Ioo 0 t := by
      rw [uIoc_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    have hu : ∀ᵐ s ∂volume.restrict (Ι 0 t),
        ContDiff ℝ N (TauCeti.heatKernel (t - s) ⋆ f s) := by
      filter_upwards [hae_Ioo] with s hs
      exact (TauCeti.contDiff_heatKernel_convolution (sub_pos.mpr hs.2)
        (ae_of_all _ fun y ↦ by
          simpa [Real.norm_eq_abs, iteratedDeriv_zero] using hM 0 s y)).of_le (by simp)
    have hmeas : ∀ k ≤ N, ∀ x : ℝ,
        AEStronglyMeasurable
          (fun s ↦ iteratedFDeriv ℝ k (TauCeti.heatKernel (t - s) ⋆ f s) x)
          (volume.restrict (Ι 0 t)) := fun k _ x ↦ by
      obtain ⟨Φ, hΦ, hΦeq⟩ :=
        TauCeti.exists_stronglyMeasurable_eq_iteratedFDeriv_heatKernel_convolution (E := ℝ)
          hf0_meas k x
      refine (hΦ.comp_measurable
        (by fun_prop : Measurable fun s : ℝ ↦ (s, t - s))).aestronglyMeasurable.congr ?_
      filter_upwards [hae_Ioo] with s hs
      exact hΦeq s (t - s) (M 0) (sub_pos.mpr hs.2)
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs, iteratedDeriv_zero] using hM 0 s y)
    have hub : ∀ k ≤ N, ∀ᵐ s ∂volume.restrict (Ι 0 t), ∀ x : ℝ,
        ‖iteratedFDeriv ℝ k (TauCeti.heatKernel (t - s) ⋆ f s) x‖ ≤ M k := fun k _ ↦ by
      filter_upwards [hae_Ioo] with s hs x
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hslice_iter s (t - s) k hts]
      exact TauCeti.norm_heatKernel_convolution_le hts
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM k s y) x
    have hfun : TauCeti.heatDuhamelPotential f t =
        fun x ↦ ∫ s in (0 : ℝ)..t, (TauCeti.heatKernel (t - s) ⋆ f s) x :=
      funext (TauCeti.heatDuhamelPotential_def f t)
    have hcd := TauCeti.contDiff_intervalIntegral (E := ℝ) (F := ℝ) (N := N)
      (u := fun s ↦ TauCeti.heatKernel (t - s) ⋆ f s) hu hmeas
      (bound := fun k _ ↦ M k) (fun k _ ↦ intervalIntegrable_const) hub
    refine ⟨hfun ▸ hcd, fun k hk ↦ ?_⟩
    have hit := TauCeti.iteratedFDeriv_intervalIntegral (E := ℝ) (F := ℝ) (N := N)
      (u := fun s ↦ TauCeti.heatKernel (t - s) ⋆ f s) hu hmeas
      (bound := fun k _ ↦ M k) (fun k _ ↦ intervalIntegrable_const) hub hk
    have hint_k : ∀ x, IntervalIntegrable
        (fun s ↦ iteratedFDeriv ℝ k (TauCeti.heatKernel (t - s) ⋆ f s) x) volume 0 t := fun x ↦
      (intervalIntegrable_const (c := M k)).mono_fun' (hmeas k hk x)
        ((hub k hk).mono fun s hs ↦ hs x)
    funext x
    have h1 : iteratedDeriv k (TauCeti.heatDuhamelPotential f t) x =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1))
          (∫ s in (0 : ℝ)..t,
            iteratedFDeriv ℝ k (TauCeti.heatKernel (t - s) ⋆ f s) x) := by
      rw [hfun, iteratedDeriv_eq_iteratedFDeriv, congrFun hit x]
      rfl
    rw [h1, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hint_k x),
      TauCeti.heatDuhamelPotential_def]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [hae_Ioo] with s hs
    simp only [ContinuousMultilinearMap.apply_apply, ← iteratedDeriv_eq_iteratedFDeriv,
      hslice_iter s (t - s) k (sub_pos.mpr hs.2)]
  refine ⟨fun t ht ↦ contDiff_infty.mpr fun N ↦ (hmain N t ht).1,
    fun t ht k ↦ (hmain k t ht).2 k le_rfl, fun k ↦ ?_⟩
  obtain ⟨M, hM⟩ := hf_bdd k
  have hcont := continuousOn_heatDuhamelPotential (hf_cont k) hM
  refine hcont.congr fun p hp ↦ ?_
  exact congrFun ((hmain k p.1 hp.1).2 k le_rfl) p.2

/-- Exponentially weighted sup bound on `deriv (TauCeti.heatDuhamelPotential f t)`. -/
theorem abs_deriv_heatDuhamelPotential_le_exp {C₁ M A B lam t : ℝ}
    (hC₁ : ∀ τ : ℝ, 0 < τ → ∫ z : ℝ, |deriv (TauCeti.heatKernel τ) z| ≤ C₁ * τ ^ (-1 / 2 : ℝ))
    (hC₁_nonneg : 0 ≤ C₁) (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam) (ht : 0 ≤ t)
    {f : ℝ → ℝ → ℝ} (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∀ s y, |f s y| ≤ M)
    (hf_exp : ∀ s ∈ Ioo 0 t, ∀ y, |f s y| ≤ A * Real.exp (lam * s) + B) (x : ℝ) :
    |deriv (TauCeti.heatDuhamelPotential f t) x| ≤
      C₁ * A * (3 / Real.sqrt lam) * Real.exp (lam * t) + 2 * C₁ * B * Real.sqrt t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [TauCeti.heatDuhamelPotential_zero, show deriv (0 : ℝ → ℝ) x = 0 from by simp,
      abs_zero, mul_zero, Real.exp_zero, mul_one, Real.sqrt_zero, mul_zero, add_zero]
    positivity
  have hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M :=
    ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd s y
  have hid := TauCeti.iteratedFDeriv_heatDuhamelPotential (E := ℝ)
    hf_cont.stronglyMeasurable hfM ht (k := 1) le_rfl
  have hint_s := TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution (E := ℝ)
    hf_cont.stronglyMeasurable hfM ht (k := 1) le_rfl x
  have h1 : deriv (TauCeti.heatDuhamelPotential f t) x =
      ∫ s in (0 : ℝ)..t, deriv (TauCeti.heatKernel (t - s) ⋆ f s) x := by
    have h0 : deriv (TauCeti.heatDuhamelPotential f t) x =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ (fun _ ↦ 1))
          (∫ s in (0 : ℝ)..t,
            iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - s) ⋆ f s) x) := by
      rw [← iteratedDeriv_one, iteratedDeriv_eq_iteratedFDeriv, congrFun hid x]
      rfl
    rw [h0, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_s]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards with s
    simp only [ContinuousMultilinearMap.apply_apply, ← iteratedDeriv_eq_iteratedFDeriv,
      iteratedDeriv_one]
  rw [h1]
  have hbound_int : IntervalIntegrable
      (fun s ↦ C₁ * (t - s) ^ (-1 / 2 : ℝ) * (A * Real.exp (lam * s) + B)) volume 0 t := by
    have hcont_exp : Continuous (fun s : ℝ ↦ A * Real.exp (lam * s) + B) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
        continuous_const
    have hMexp : ∀ s ∈ uIcc 0 t, |A * Real.exp (lam * s) + B| ≤ A * Real.exp (lam * t) + B := by
      intro s hs
      rw [uIcc_of_le ht.le] at hs
      rw [abs_of_nonneg (by positivity)]
      gcongr
      exact hs.2
    refine ((TauCeti.intervalIntegrable_sub_rpow (r := -1 / 2) (by norm_num) 0 t).const_mul
      (C₁ * (A * Real.exp (lam * t) + B))).mono_fun' ?_ ?_
    · exact (((continuous_const.sub continuous_id).measurable.pow_const (-1 / 2 : ℝ)
        |>.const_mul C₁).mul hcont_exp.measurable).aestronglyMeasurable
    · rw [uIoc_of_le ht.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hts : 0 ≤ (t - s) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC₁_nonneg, abs_of_nonneg hts]
      have hle := hMexp s (by rw [uIcc_of_le ht.le]; exact ⟨hs.1.le, hs.2⟩)
      have := mul_le_mul_of_nonneg_left hle (mul_nonneg hC₁_nonneg hts)
      linarith
  have hnorm_le : |∫ s in (0 : ℝ)..t, deriv (TauCeti.heatKernel (t - s) ⋆ f s) x| ≤
      ∫ s in (0 : ℝ)..t, C₁ * (t - s) ^ (-1 / 2 : ℝ) * (A * Real.exp (lam * s) + B) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.le ?_ hbound_int
    filter_upwards with s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · have hK0 : (TauCeti.heatKernel (0 : ℝ) : ℝ → ℝ) = 0 := by
        funext z; simp [TauCeti.heatKernel_apply]
      simp [hK0]
    · have hts : 0 < t - s := sub_pos.mpr hlt
      have hconv := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (E := ℝ) (g := f s)
        (M := A * Real.exp (lam * s) + B) hts
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hf_exp s ⟨hs.1, hlt⟩ y) 1 x
      simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one,
        Real.norm_eq_abs] at hconv
      rw [Real.norm_eq_abs]
      exact hconv.trans (mul_le_mul_of_nonneg_right (hC₁ (t - s) hts) (by positivity))
  have hpartA_int : IntervalIntegrable
      (fun s ↦ C₁ * A * Real.exp (lam * t) * ((t - s) ^ (-1 / 2 : ℝ) *
        Real.exp (-(lam * (t - s))))) volume 0 t := by
    have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (-(lam * (t - s)))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)).neg
    refine ((TauCeti.intervalIntegrable_sub_rpow (r := -1 / 2) (by norm_num) 0 t).const_mul
      (C₁ * A * Real.exp (lam * t))).mono_fun' ?_ ?_
    · exact (((continuous_const.sub continuous_id).measurable.pow_const (-1 / 2 : ℝ)).mul
        hcont_exp.measurable |>.const_mul _).aestronglyMeasurable
    · rw [uIoc_of_le ht.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hts : 0 ≤ (t - s) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
      have hexp1 : Real.exp (-(lam * (t - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 := mul_le_of_le_one_right hts hexp1
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₁ * A * Real.exp (lam * t) by positivity)
      linarith
  have hpartB_int : IntervalIntegrable (fun s ↦ C₁ * B * (t - s) ^ (-1 / 2 : ℝ)) volume 0 t :=
    (TauCeti.intervalIntegrable_sub_rpow (r := -1 / 2) (by norm_num) 0 t).const_mul (C₁ * B)
  have hsplit : ∫ s in (0 : ℝ)..t, C₁ * (t - s) ^ (-1 / 2 : ℝ) * (A * Real.exp (lam * s) + B) =
      (∫ s in (0 : ℝ)..t, C₁ * A * Real.exp (lam * t) *
        ((t - s) ^ (-1 / 2 : ℝ) * Real.exp (-(lam * (t - s))))) +
      ∫ s in (0 : ℝ)..t, C₁ * B * (t - s) ^ (-1 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_add hpartA_int hpartB_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Real.exp (lam * t) * Real.exp (-(lam * (t - s))) = Real.exp (lam * s) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination C₁ * A * (t - s) ^ (-1 / 2 : ℝ) * hexp.symm
  have hA_val : ∫ s in (0 : ℝ)..t, C₁ * A * Real.exp (lam * t) *
      ((t - s) ^ (-1 / 2 : ℝ) * Real.exp (-(lam * (t - s)))) ≤
      C₁ * A * (3 / Real.sqrt lam) * Real.exp (lam * t) := by
    rw [intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ ↦ τ ^ (-1 / 2 : ℝ) * Real.exp (-(lam * τ))) (a := (0 : ℝ)) (b := t) t
    simp only [sub_self, sub_zero] at hsub
    rw [hsub]
    have hle := integral_rpow_neg_half_mul_exp_le hlam ht.le
    calc C₁ * A * Real.exp (lam * t) * ∫ τ in (0 : ℝ)..t, τ ^ (-1 / 2 : ℝ) * Real.exp (-(lam * τ))
        ≤ C₁ * A * Real.exp (lam * t) * (3 / Real.sqrt lam) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C₁ * A * (3 / Real.sqrt lam) * Real.exp (lam * t) := by ring
  have hB_val : ∫ s in (0 : ℝ)..t, C₁ * B * (t - s) ^ (-1 / 2 : ℝ) =
      2 * C₁ * B * Real.sqrt t := by
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_sub_rpow (by norm_num), sub_zero,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  linarith

/-- Unweighted sup bound `|deriv (TauCeti.heatDuhamelPotential f t) x| ≤ 2 * C₁ * M * √t`. -/
theorem abs_deriv_heatDuhamelPotential_le {C₁ M t : ℝ}
    (hC₁ : ∀ τ : ℝ, 0 < τ → ∫ z : ℝ, |deriv (TauCeti.heatKernel τ) z| ≤ C₁ * τ ^ (-1 / 2 : ℝ))
    (hC₁_nonneg : 0 ≤ C₁) (hM : 0 ≤ M) (ht : 0 ≤ t) {f : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∀ s y, |f s y| ≤ M) (x : ℝ) :
    |deriv (TauCeti.heatDuhamelPotential f t) x| ≤ 2 * C₁ * M * Real.sqrt t := by
  simpa using abs_deriv_heatDuhamelPotential_le_exp hC₁ hC₁_nonneg le_rfl hM one_pos ht hf_cont
    hf_bdd (fun s _ y ↦ by simpa using hf_bdd s y) x

/-- Subtraction identity for `TauCeti.heatDuhamelPotential` on bounded continuous forcing. -/
theorem heatDuhamelPotential_sub {f g : ℝ → ℝ → ℝ} {Mf Mg t : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∀ s y, |f s y| ≤ Mf)
    (hg_cont : Continuous (Function.uncurry g)) (hg_bdd : ∀ s y, |g s y| ≤ Mg)
    (ht : 0 ≤ t) (x : ℝ) :
    TauCeti.heatDuhamelPotential f t x - TauCeti.heatDuhamelPotential g t x =
      TauCeti.heatDuhamelPotential (fun s y ↦ f s y - g s y) t x := by
  have hneg : TauCeti.heatDuhamelPotential (fun s y ↦ -g s y) t x =
      -TauCeti.heatDuhamelPotential g t x := by
    have hneg_fn : (fun s y ↦ -g s y) = (-1 : ℝ) • g := by funext s y; simp
    rw [hneg_fn, TauCeti.heatDuhamelPotential_smul]
    simp
  have hadd := TauCeti.heatDuhamelPotential_add (E := ℝ) (f := f) (g := fun s y ↦ -g s y)
    (M := Mf) (N := Mg) hf_cont.stronglyMeasurable
    (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd s y)
    hg_cont.neg.stronglyMeasurable
    (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd s y) ht x
  have hfun : f + (fun s y ↦ -g s y) = fun s y ↦ f s y - g s y := by
    funext s y; simp [sub_eq_add_neg]
  rw [hfun, hneg, ← sub_eq_add_neg] at hadd
  exact hadd.symm

/-- Classical inhomogeneous heat equation for `heatCauchyPotential g + heatDuhamelPotential f`
on `(0, δ) × ℝ` when `g` is bounded `C²` and `f` is jointly continuous, bounded, and uniformly
spatially Lipschitz. -/
theorem hasDerivAt_heatCauchy_add_duhamel {δ M₀ M₁ M₂ Mf L : ℝ} {g : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ}
    (hg_cd : ContDiff ℝ 2 g) (hg0 : ∀ y, |g y| ≤ M₀) (hg1 : ∀ y, |deriv g y| ≤ M₁)
    (hg2 : ∀ y, |iteratedDeriv 2 g y| ≤ M₂)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∀ s y, |f s y| ≤ Mf)
    (hf_diff : ∀ s, Differentiable ℝ (f s)) (hf_lip : ∀ s y, |deriv (f s) y| ≤ L)
    {t : ℝ} (ht : t ∈ Ioo 0 δ) (x : ℝ) :
    HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential g s x + TauCeti.heatDuhamelPotential f s x)
      (spaceDeriv2 (fun s y ↦ TauCeti.heatCauchyPotential g s y +
        TauCeti.heatDuhamelPotential f s y) t x + f t x) t := by
  have hg_f1 : ∀ y : ℝ, ‖fderiv ℝ g y‖ ≤ M₁ := fun y ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one,
      Real.norm_eq_abs]
    exact hg1 y
  have hg_f2 : ∀ y : ℝ, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂ := fun y ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hg2 y
  have hc_t := TauCeti.hasDerivAt_heatCauchyPotential (E := ℝ) hg_cd
    (fun y ↦ by simpa [Real.norm_eq_abs] using hg0 y) hg_f1 hg_f2 ht.1 x
  rw [← TauCeti.laplacian_heatCauchyPotential hg_cd hg_f1 hg_f2 t] at hc_t
  have hlip : ∀ s : ℝ, HolderWith L.toNNReal 1 (f s) := fun s ↦
    (lipschitzWith_of_nnNorm_deriv_le (hf_diff s) fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact (hf_lip s y).trans (Real.le_coe_toNNReal L)).holderWith
  have hfM_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 δ), ∀ᵐ y, ‖f s y‖ ≤ Mf :=
    ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd s y
  have hH_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 δ), HolderWith L.toNNReal 1 (f s) :=
    ae_of_all _ hlip
  have hfx_cont : ContinuousAt (fun s ↦ f s x) t :=
    (hf_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hd_t := TauCeti.hasDerivAt_heatDuhamelPotential (E := ℝ) (T := δ)
    hf_cont.stronglyMeasurable hfM_ae hH_ae zero_lt_one (by norm_num) ht hfx_cont
  have hsum := hc_t.add hd_t
  have hc_cd2 : ContDiff ℝ 2 (TauCeti.heatCauchyPotential g t) :=
    (iteratedDeriv_heatCauchyPotential hg_cd (fun j hj ↦ by
      interval_cases j
      · exact ⟨M₀, fun y ↦ by simpa [iteratedDeriv_zero] using hg0 y⟩
      · exact ⟨M₁, fun y ↦ by simpa [iteratedDeriv_one] using hg1 y⟩
      · exact ⟨M₂, hg2⟩) t).1
  have hd_cd2 : ContDiff ℝ 2 (TauCeti.heatDuhamelPotential f t) :=
    TauCeti.contDiff_heatDuhamelPotential_of_holderWith (E := ℝ) hf_cont.stronglyMeasurable
      (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd s y)
      (ae_of_all _ hlip) zero_lt_one ht.1
  refine hsum.congr_deriv ?_
  rw [spaceDeriv2_add hc_cd2.contDiffAt hd_cd2.contDiffAt,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    spaceDeriv2_def, spaceDeriv2_def]
  ring

end HeatPotentials

section JointSmoothness

/-- Total Fréchet differentiability on `ℝ × ℝ` from a time partial derivative at `(t, x)` and a
jointly continuous spatial partial derivative on an open neighborhood. -/
theorem hasFDerivAt_of_partial_continuous {F Ft Fx : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) {p : ℝ × ℝ} (hp : p ∈ S)
    (hFt : HasDerivAt (fun s ↦ F (s, p.2)) (Ft p) p.1)
    (hFx : ∀ q ∈ S, HasDerivAt (fun y ↦ F (q.1, y)) (Fx q) q.2)
    (hFx_cont : ContinuousAt Fx p) :
    HasFDerivAt F (Ft p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Fx p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hS p hp
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hFx_cont (ε / 2) hε2
  have ht_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hFt)
  rw [Asymptotics.isLittleO_iff] at ht_o
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.eventually_nhds_iff.mp (ht_o hε2)
  set r : ℝ := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun h hh ↦ ?_⟩
  have hh_norm : ‖h‖ < r := by simpa [dist_zero_right] using hh
  have h1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have h2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  have hpart1 : ‖F (p.1 + h.1, p.2) - F p - Ft p * h.1‖ ≤ (ε / 2) * ‖h‖ := by
    have hlt3 : dist h.1 0 < r₃ := by
      rw [dist_zero_right]
      exact h1.trans_lt (hh_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have h3 := hball₃ hlt3
    simp only [smul_eq_mul, mul_comm (h.1) (Ft p)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left h1 hε2.le)
  have hpart2 : ‖F (p + h) - F (p.1 + h.1, p.2) - Fx p * h.2‖ ≤ (ε / 2) * ‖h‖ := by
    let g : ℝ → ℝ := fun y ↦ F (p.1 + h.1, y) - Fx p * y
    have hseg : ∀ y ∈ Set.uIcc p.2 (p.2 + h.2), (p.1 + h.1, y) ∈ Metric.ball p r := fun y hy ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · simpa [Real.dist_eq] using h1.trans_lt hh_norm
      · have hy_le : |y - p.2| ≤ |h.2| := by
          rw [Set.mem_uIcc] at hy
          rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rw [abs_le] <;>
            constructor <;> linarith [le_abs_self h.2, neg_abs_le h.2]
        rw [Real.dist_eq]
        exact hy_le.trans_lt (by simpa [Real.norm_eq_abs] using h2.trans_lt hh_norm)
    have hdiff_g : ∀ y ∈ Set.uIcc p.2 (p.2 + h.2),
        HasDerivAt g (Fx (p.1 + h.1, y) - Fx p) y := fun y hy ↦ by
      have hmemS : (p.1 + h.1, y) ∈ S :=
        hball₁ (Metric.ball_subset_ball (min_le_left _ _) (hseg y hy))
      simpa [g] using (hFx (p.1 + h.1, y) hmemS).fun_sub ((hasDerivAt_id y).const_mul (Fx p))
    have hbound_g : ∀ y ∈ Set.uIcc p.2 (p.2 + h.2), ‖deriv g y‖ ≤ ε / 2 := fun y hy ↦ by
      rw [(hdiff_g y hy).deriv, ← dist_eq_norm]
      have hlt2 : dist (p.1 + h.1, y) p < r₂ :=
        Metric.mem_ball.mp (Metric.ball_subset_ball
          ((min_le_right _ _).trans (min_le_left _ _)) (hseg y hy))
      exact (hball₂ hlt2).le
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (C := ε / 2)
      (fun y hy ↦ (hdiff_g y hy).differentiableAt) hbound_g (convex_uIcc p.2 (p.2 + h.2))
      Set.left_mem_uIcc Set.right_mem_uIcc
    have hpadd : p + h = (p.1 + h.1, p.2 + h.2) := rfl
    have hg_eq : g (p.2 + h.2) - g p.2 = F (p + h) - F (p.1 + h.1, p.2) - Fx p * h.2 := by
      rw [hpadd]; dsimp only [g]; ring
    rw [hg_eq, add_sub_cancel_left] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left h2 hε2.le)
  have hsplit : F (p + h) - F p -
      ((Ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fx p • ContinuousLinearMap.snd ℝ ℝ ℝ) h) =
      (F (p.1 + h.1, p.2) - F p - Ft p * h.1) +
      (F (p + h) - F (p.1 + h.1, p.2) - Fx p * h.2) := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  rw [hsplit]
  calc ‖(F (p.1 + h.1, p.2) - F p - Ft p * h.1) +
          (F (p + h) - F (p.1 + h.1, p.2) - Fx p * h.2)‖
      ≤ ‖F (p.1 + h.1, p.2) - F p - Ft p * h.1‖ +
          ‖F (p + h) - F (p.1 + h.1, p.2) - Fx p * h.2‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := add_le_add hpart1 hpart2
    _ = ε * ‖h‖ := by ring

/-- Upgrading `ContDiffOn ℝ n` on both partial derivatives to `ContDiffOn ℝ (n + 1)` on an open
set in `ℝ × ℝ`. -/
theorem contDiffOn_succ_of_partials {F Ft Fx : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {n : ℕ}
    (hS : IsOpen S)
    (hFt : ∀ p ∈ S, HasDerivAt (fun s ↦ F (s, p.2)) (Ft p) p.1)
    (hFx : ∀ p ∈ S, HasDerivAt (fun y ↦ F (p.1, y)) (Fx p) p.2)
    (hFt_cd : ContDiffOn ℝ n Ft S) (hFx_cd : ContDiffOn ℝ n Fx S) :
    ContDiffOn ℝ (n + 1 : ℕ) F S := by
  have hfd : ∀ p ∈ S, HasFDerivAt F (Ft p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Fx p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p hp ↦
    hasFDerivAt_of_partial_continuous hS hp (hFt p hp) hFx
      (hFx_cd.continuousOn.continuousAt (hS.mem_nhds hp))
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hS]
  refine ⟨fun p hp ↦ (hfd p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hclm : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦
      Ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fx p • ContinuousLinearMap.snd ℝ ℝ ℝ) S :=
    (hFt_cd.smul contDiffOn_const).add (hFx_cd.smul contDiffOn_const)
  exact hclm.congr fun p hp ↦ (hfd p hp).fderiv

/-- Joint continuity of the antiderivative `V(t, x) = ∫ y in 0..x, g(t, y)` on `[0, δ] × ℝ`. -/
theorem continuousOn_intervalIntegral_zero {δ M : ℝ} (hδ : 0 ≤ δ) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 δ ×ˢ univ))
    (hM : ∀ t ∈ Icc 0 δ, ∀ y, |g t y| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.2, g p.1 y) (Icc 0 δ ×ˢ univ) := by
  let gc := clampTime hδ g
  have hgc : Continuous (Function.uncurry gc) := continuous_clampTime hδ hg
  have hgc_bdd : ∀ s y, |gc s y| ≤ M := fun s y ↦ hM _ (Set.projIcc 0 δ hδ s).2 y
  have hint_cont : Continuous (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1, gc p.1 (p.2 * u)) := by
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ M)
      (fun p ↦ (hgc.comp (by fun_prop :
        Continuous fun u : ℝ ↦ (p.1, p.2 * u))).aestronglyMeasurable)
      (fun p ↦ ae_of_all _ fun u _ ↦ by simpa [Real.norm_eq_abs] using hgc_bdd p.1 (p.2 * u))
      intervalIntegrable_const
      (ae_of_all _ fun u _ ↦ hgc.comp (by fun_prop :
        Continuous fun p : ℝ × ℝ ↦ (p.1, p.2 * u)))
  refine (continuous_snd.mul hint_cont).continuousOn.congr fun p hp ↦ ?_
  have hscale : (∫ y in (0 : ℝ)..p.2, g p.1 y) = p.2 * ∫ u in (0 : ℝ)..1, g p.1 (p.2 * u) := by
    have h := intervalIntegral.smul_integral_comp_mul_left (f := g p.1) (a := (0 : ℝ)) (b := 1) p.2
    rw [mul_zero, mul_one, smul_eq_mul] at h
    exact h.symm
  rw [hscale]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  exact (clampTime_eq_of_mem hδ g hp.1 _).symm

/-- Joint smoothness of the antiderivative `V(t, x) = ∫ y in 0..x, g(t, y)` on `T ×ˢ univ`. -/
theorem contDiffOn_intervalIntegral_zero {T : Set ℝ} (hT : IsOpen T) {g : ℝ → ℝ → ℝ}
    {n : ℕ∞} (hg : ContDiffOn ℝ n (Function.uncurry g) (T ×ˢ univ)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.2, g p.1 y) (T ×ˢ univ) := by
  have hopen : IsOpen (T ×ˢ (univ : Set ℝ)) := hT.prod isOpen_univ
  have hscale : ∀ p : ℝ × ℝ,
      (∫ y in (0 : ℝ)..p.2, g p.1 y) = p.2 * ∫ s in (0 : ℝ)..1, g p.1 (p.2 * s) := fun p ↦ by
    have h := intervalIntegral.smul_integral_comp_mul_left (f := g p.1) (a := (0 : ℝ)) (b := 1) p.2
    rw [mul_zero, mul_one, smul_eq_mul] at h
    exact h.symm
  let G : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦ g p.1 (p.2 * s)
  have hG : ContDiffOn ℝ n (Function.uncurry G) ((T ×ˢ univ) ×ˢ [[(0 : ℝ), 1]]) := by
    have hmap : ContDiff ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2 * q.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)
    exact hg.comp hmap.contDiffOn fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
  exact (contDiffOn_snd.mul (hG.parametric_intervalIntegral hopen)).congr fun p _ ↦ hscale p

end JointSmoothness

end Papers.arxiv_2604_09949

end
