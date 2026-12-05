module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.TransportDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Corrected Transport Potentials and `prop:transport` for `arXiv:2608.21053`

Construction of the normalized bump `ψ`, the `x`-dependent correction `g_η`, and the corrected
radial-fiber test potentials `V_η(x, w) = W_η(x, w) + g_η(x)` satisfying all three conclusions
of `\cref{prop:transport}` from §4 (Steps 3–4) of Mingchen Xia and Kewei Zhang, *"A counterexample
to the bounded mass property"* (`arXiv:2608.21053`).

## Main declarations

- `psiBump`, `gCorr1`, `gCorr`: normalized bump on `(-2, -1)` and second antiderivative of
  `r_η - m_η ψ`.
- `VTransport`: corrected radial-fiber potential `V_η(x, w) = W_η(x, w) + g_η(x)`.
- `prop_transport`: full formalization of `\cref{prop:transport}` `(1)–(3)`.

## Source correspondence & errata

- Compiled source `main.tex` §4 (`\cref{prop:transport}`).
  Errata: None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2608_21053

private lemma contDiff_intervalIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ∫ s in a..x, f s) := by
  refine contDiff_all_iff_nat.2 (fun n ↦ ?_) (⊤ : ℕ∞)
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_primitive (fun u v ↦ hf.continuous.intervalIntegrable u v) a
  | succ n _ =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    have hd (x : ℝ) : HasDerivAt (fun v : ℝ ↦ ∫ s in a..v, f s) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a x)
        (hf.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuous.continuousAt
    refine ⟨fun x ↦ (hd x).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun v : ℝ ↦ ∫ s in a..v, f s) = f from funext fun x ↦ (hd x).deriv]
    exact hf.of_le (by simp)

private def psiRaw (x : ℝ) : ℝ := chiCutoff (8 * x + 15) * (1 - chiCutoff (8 * x + 10))

private lemma contDiff_psiRaw : ContDiff ℝ ∞ psiRaw :=
  (contDiff_chiCutoff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (contDiff_const.sub (contDiff_chiCutoff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)))

private lemma psiRaw_nonneg (x : ℝ) : 0 ≤ psiRaw x := by
  rw [psiRaw]; exact mul_nonneg (chiCutoff_nonneg _) (sub_nonneg.mpr (chiCutoff_le_one _))

private lemma psiRaw_le_one (x : ℝ) : psiRaw x ≤ 1 := by
  rw [psiRaw]
  nlinarith [chiCutoff_nonneg (8 * x + 15), chiCutoff_le_one (8 * x + 15),
    chiCutoff_nonneg (8 * x + 10), chiCutoff_le_one (8 * x + 10)]

private lemma psiRaw_eq_zero_of_le {x : ℝ} (hx : x ≤ -15 / 8) : psiRaw x = 0 := by
  rw [psiRaw, chiCutoff_eq_zero_of_nonpos (by linarith), zero_mul]

private lemma psiRaw_eq_zero_of_ge {x : ℝ} (hx : -9 / 8 ≤ x) : psiRaw x = 0 := by
  rw [psiRaw, chiCutoff_eq_one_of_one_le (s := 8 * x + 10) (by linarith), sub_self, mul_zero]

private lemma psiRaw_eq_one_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (-7 / 4 : ℝ) (-11 / 8)) :
    psiRaw x = 1 := by
  rw [psiRaw, chiCutoff_eq_one_of_one_le (by linarith [hx.1]),
    chiCutoff_eq_zero_of_nonpos (by linarith [hx.2]), sub_zero, mul_one]

private def psiMass : ℝ := ∫ s in (-2 : ℝ)..(-1), psiRaw s

private lemma three_eighths_le_psiMass : (3 / 8 : ℝ) ≤ psiMass := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (contDiff_psiRaw.continuous.intervalIntegrable (-2) (-7 / 4) (μ := volume))
    (contDiff_psiRaw.continuous.intervalIntegrable (-7 / 4) (-11 / 8) (μ := volume))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (contDiff_psiRaw.continuous.intervalIntegrable (-2) (-11 / 8) (μ := volume))
    (contDiff_psiRaw.continuous.intervalIntegrable (-11 / 8) (-1) (μ := volume))
  have ha : 0 ≤ ∫ s in (-2 : ℝ)..(-7 / 4), psiRaw s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ psiRaw_nonneg s
  have hc : 0 ≤ ∫ s in (-11 / 8 : ℝ)..(-1), psiRaw s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ psiRaw_nonneg s
  have hb : ∫ s in (-7 / 4 : ℝ)..(-11 / 8), psiRaw s = 3 / 8 := by
    rw [intervalIntegral.integral_congr fun s hs ↦ psiRaw_eq_one_on_Icc
      ((Set.uIcc_of_le (by norm_num)).subset hs)]
    simp; norm_num
  rw [psiMass]; linarith

private lemma psiMass_pos : 0 < psiMass := by linarith [three_eighths_le_psiMass]

/-- Normalized nonnegative bump `ψ : ℝ → ℝ` supported in `(-2, -1)` with `∫ ψ = 1`. -/
def psiBump (x : ℝ) : ℝ := psiRaw x / psiMass

private lemma contDiff_psiBump : ContDiff ℝ ∞ psiBump :=
  contDiff_psiRaw.div_const psiMass

private lemma psiBump_nonneg (x : ℝ) : 0 ≤ psiBump x :=
  div_nonneg (psiRaw_nonneg x) psiMass_pos.le

private lemma psiBump_le_inv_psiMass (x : ℝ) : psiBump x ≤ psiMass⁻¹ := by
  rw [psiBump, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr psiMass_pos.le) (psiRaw_le_one x)

private lemma psiBump_eq_zero_of_le_neg_two {x : ℝ} (hx : x ≤ -2) : psiBump x = 0 := by
  rw [psiBump, psiRaw_eq_zero_of_le (by linarith), zero_div]

private lemma psiBump_eq_zero_of_ge_neg_one {x : ℝ} (hx : -1 ≤ x) : psiBump x = 0 := by
  rw [psiBump, psiRaw_eq_zero_of_ge (by linarith), zero_div]

private lemma intervalIntegral_psiBump : ∫ s in (-2 : ℝ)..(-1), psiBump s = 1 := by
  rw [show psiBump = fun s ↦ psiRaw s / psiMass from rfl, intervalIntegral.integral_div,
    ← psiMass, div_self psiMass_pos.ne']

/-- First antiderivative `g_η'(x) = ∫_{-2}^x (r_η(s) - m_η ψ(s)) ds`. -/
def gCorr1 (η x : ℝ) : ℝ := ∫ s in (-2 : ℝ)..x, (rRaw η s - mCorr η * psiBump s)

/-- Definitional formula for `gCorr1`. -/
theorem gCorr1_def (η x : ℝ) :
    gCorr1 η x = ∫ s in (-2 : ℝ)..x, (rRaw η s - mCorr η * psiBump s) := by
  rw [gCorr1]

/-- Second antiderivative `g_η(x) = ∫_{-2}^x g_η'(s) ds`. -/
def gCorr (η x : ℝ) : ℝ := ∫ s in (-2 : ℝ)..x, gCorr1 η s

/-- Definitional formula for `gCorr`. -/
theorem gCorr_def (η x : ℝ) : gCorr η x = ∫ s in (-2 : ℝ)..x, gCorr1 η s := by
  rw [gCorr]

private lemma contDiff_gCorr1 {η : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100) :
    ContDiff ℝ ∞ (gCorr1 η) :=
  contDiff_intervalIntegral
    ((contDiff_rRaw hη0 hη100).sub ((contDiff_const (c := mCorr η)).mul contDiff_psiBump))
    (-2)

private lemma contDiff_gCorr {η : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100) :
    ContDiff ℝ ∞ (gCorr η) :=
  contDiff_intervalIntegral (contDiff_gCorr1 hη0 hη100) (-2)

private lemma hasDerivAt_gCorr1 {η : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100) (x : ℝ) :
    HasDerivAt (gCorr1 η) (rRaw η x - mCorr η * psiBump x) x := by
  have hc : Continuous (fun s ↦ rRaw η s - mCorr η * psiBump s) :=
    ((contDiff_rRaw hη0 hη100).sub
      ((contDiff_const (c := mCorr η)).mul contDiff_psiBump)).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-2) x)
    (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt

private lemma hasDerivAt_gCorr {η : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100) (x : ℝ) :
    HasDerivAt (gCorr η) (gCorr1 η x) x := by
  have hc := (contDiff_gCorr1 hη0 hη100).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-2) x)
    (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt

private lemma gCorr1_eq_zero_of_le_neg_two {η x : ℝ} (hx : x ≤ -2) : gCorr1 η x = 0 := by
  rw [gCorr1_def, intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
  have hs' := (Set.uIcc_of_ge hx).subset hs
  rw [rRaw_eq_zero_of_le (by linarith [hs'.2]), psiBump_eq_zero_of_le_neg_two hs'.2]
  ring

private lemma gCorr_eq_zero_of_le_neg_two {η x : ℝ} (hx : x ≤ -2) : gCorr η x = 0 := by
  rw [gCorr_def, intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
  have hs' := (Set.uIcc_of_ge hx).subset hs
  exact gCorr1_eq_zero_of_le_neg_two hs'.2

private lemma gCorr1_eq_zero_of_ge_xStar {η x : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100)
    (hx : xStarParam η ≤ x) : gCorr1 η x = 0 := by
  have hc : Continuous (fun s ↦ rRaw η s - mCorr η * psiBump s) :=
    ((contDiff_rRaw hη0 hη100).sub
      ((contDiff_const (c := mCorr η)).mul contDiff_psiBump)).continuous
  have hx0 : 0 < xStarParam η := by
    rw [xStarParam_def]; exact div_pos (by linarith [ten_lt_qZeroParam hη0 (by linarith)])
      (aParam_pos hη0)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-2) (-1) (μ := volume))
    (hc.intervalIntegrable (-1) (xStarParam η) (μ := volume))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-2) (xStarParam η) (μ := volume))
    (hc.intervalIntegrable (xStarParam η) x (μ := volume))
  have hA : ∫ s in (-2 : ℝ)..(-1), (rRaw η s - mCorr η * psiBump s) = -mCorr η := by
    have hr : IntervalIntegrable (rRaw η) volume (-2) (-1) :=
      (contDiff_rRaw hη0 hη100).continuous.intervalIntegrable (-2) (-1)
    have hp : IntervalIntegrable (fun s ↦ mCorr η * psiBump s) volume (-2) (-1) :=
      ((continuous_const (y := mCorr η)).mul
        contDiff_psiBump.continuous).intervalIntegrable (-2) (-1)
    rw [intervalIntegral.integral_sub hr hp, intervalIntegral.integral_const_mul,
      intervalIntegral_psiBump]
    have hz : ∫ s in (-2 : ℝ)..(-1), rRaw η s = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      exact rRaw_eq_zero_of_le (by linarith [((Set.uIcc_of_le (by norm_num)).subset hs).2])
    rw [hz, zero_sub, mul_one]
  have hB : ∫ s in (-1 : ℝ)..(xStarParam η), (rRaw η s - mCorr η * psiBump s) = mCorr η := by
    have hr1 : IntervalIntegrable (rRaw η) volume (-2) (-1) :=
      (contDiff_rRaw hη0 hη100).continuous.intervalIntegrable (-2) (-1)
    have hr2 : IntervalIntegrable (rRaw η) volume (-1) (xStarParam η) :=
      (contDiff_rRaw hη0 hη100).continuous.intervalIntegrable (-1) (xStarParam η)
    have hp : IntervalIntegrable (fun s ↦ mCorr η * psiBump s) volume (-1) (xStarParam η) :=
      ((continuous_const (y := mCorr η)).mul
        contDiff_psiBump.continuous).intervalIntegrable (-1) (xStarParam η)
    have hsp := intervalIntegral.integral_add_adjacent_intervals hr1 hr2
    have hz1 : ∫ s in (-2 : ℝ)..(-1), rRaw η s = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      exact rRaw_eq_zero_of_le (by linarith [((Set.uIcc_of_le (by norm_num)).subset hs).2])
    have hz2 : ∫ s in (-1 : ℝ)..(xStarParam η), mCorr η * psiBump s = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      have hs' := (Set.uIcc_of_le (by linarith : (-1 : ℝ) ≤ xStarParam η)).subset hs
      rw [psiBump_eq_zero_of_ge_neg_one hs'.1, mul_zero]
    rw [intervalIntegral.integral_sub hr2 hp, hz2, sub_zero, mCorr_def]
    linarith only [hsp, hz1]
  have hC : ∫ s in (xStarParam η)..x, (rRaw η s - mCorr η * psiBump s) = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
    have hs' := (Set.uIcc_of_le hx).subset hs
    rw [rRaw_eq_zero_of_ge_xStar hη0 hs'.1,
      psiBump_eq_zero_of_ge_neg_one (by linarith only [hx0, hs'.1]), mul_zero, sub_zero]
  rw [gCorr1_def]; linarith only [h1, h2, hA, hB, hC]

private lemma gCorr_eq_const_of_ge_xStar {η x : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100)
    (hx : xStarParam η ≤ x) : gCorr η x = gCorr η (xStarParam η) := by
  have hc := (contDiff_gCorr1 hη0 hη100).continuous
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-2) (xStarParam η) (μ := volume))
    (hc.intervalIntegrable (xStarParam η) x (μ := volume))
  have hz : ∫ s in (xStarParam η)..x, gCorr1 η s = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
    exact gCorr1_eq_zero_of_ge_xStar hη0 hη100 ((Set.uIcc_of_le hx).subset hs).1
  rw [gCorr_def, gCorr_def, ← hsp, hz, add_zero]

private lemma gCorr1_bounds {η : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100) (x : ℝ) :
    -mCorr η ≤ gCorr1 η x ∧ gCorr1 η x ≤ 0 := by
  have hη1 : η < 1 / 10 := by linarith
  have hm_nn := mCorr_nonneg hη0 hη1
  rcases le_or_gt x (-2) with hx2 | hx2
  · rw [gCorr1_eq_zero_of_le_neg_two hx2]; exact ⟨by linarith, le_rfl⟩
  · rcases le_or_gt x (-1) with hx1 | hx1
    · have hr : ∫ s in (-2 : ℝ)..x, rRaw η s = 0 := by
        rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
        exact rRaw_eq_zero_of_le (by linarith [((Set.uIcc_of_le hx2.le).subset hs).2])
      have hp_lo : 0 ≤ ∫ s in (-2 : ℝ)..x, psiBump s :=
        intervalIntegral.integral_nonneg hx2.le fun s _ ↦ psiBump_nonneg s
      have hp_hi : ∫ s in (-2 : ℝ)..x, psiBump s ≤ 1 := by
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (contDiff_psiBump.continuous.intervalIntegrable (-2) x (μ := volume))
          (contDiff_psiBump.continuous.intervalIntegrable x (-1) (μ := volume))
        have hr2 : 0 ≤ ∫ s in x..(-1 : ℝ), psiBump s :=
          intervalIntegral.integral_nonneg hx1 fun s _ ↦ psiBump_nonneg s
        linarith only [hsp, hr2, intervalIntegral_psiBump]
      have hr_int : IntervalIntegrable (rRaw η) volume (-2) x :=
        (contDiff_rRaw hη0 hη100).continuous.intervalIntegrable (-2) x
      have hp_int : IntervalIntegrable (fun s ↦ mCorr η * psiBump s) volume (-2) x :=
        ((continuous_const (y := mCorr η)).mul
          contDiff_psiBump.continuous).intervalIntegrable (-2) x
      have heq : gCorr1 η x = -(mCorr η * ∫ s in (-2 : ℝ)..x, psiBump s) := by
        rw [gCorr1_def, intervalIntegral.integral_sub hr_int hp_int,
          hr, intervalIntegral.integral_const_mul, zero_sub]
      rw [heq]; constructor <;> nlinarith
    · rcases le_or_gt (xStarParam η) x with hx_star | hx_star
      · rw [gCorr1_eq_zero_of_ge_xStar hη0 hη100 hx_star]; exact ⟨by linarith, le_rfl⟩
      · have hp1 : ∫ s in (-2 : ℝ)..x, psiBump s = 1 := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            (contDiff_psiBump.continuous.intervalIntegrable (-2) (-1) (μ := volume))
            (contDiff_psiBump.continuous.intervalIntegrable (-1) x (μ := volume))
          have hz : ∫ s in (-1 : ℝ)..x, psiBump s = 0 := by
            rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
            exact psiBump_eq_zero_of_ge_neg_one ((Set.uIcc_of_le hx1.le).subset hs).1
          linarith only [hsp, hz, intervalIntegral_psiBump]
        have hr_lo : 0 ≤ ∫ s in (-2 : ℝ)..x, rRaw η s :=
          intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ rRaw_nonneg hη0 s
        have hr_hi : ∫ s in (-2 : ℝ)..x, rRaw η s ≤ mCorr η := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            ((contDiff_rRaw hη0 hη100).continuous.intervalIntegrable (-2) x (μ := volume))
            ((contDiff_rRaw hη0 hη100).continuous.intervalIntegrable x (xStarParam η)
              (μ := volume))
          have hr2 : 0 ≤ ∫ s in x..(xStarParam η), rRaw η s :=
            intervalIntegral.integral_nonneg hx_star.le fun s _ ↦ rRaw_nonneg hη0 s
          rw [mCorr_def]; linarith only [hsp, hr2]
        have hr_int : IntervalIntegrable (rRaw η) volume (-2) x :=
          (contDiff_rRaw hη0 hη100).continuous.intervalIntegrable (-2) x
        have hp_int : IntervalIntegrable (fun s ↦ mCorr η * psiBump s) volume (-2) x :=
          ((continuous_const (y := mCorr η)).mul
            contDiff_psiBump.continuous).intervalIntegrable (-2) x
        have heq : gCorr1 η x = (∫ s in (-2 : ℝ)..x, rRaw η s) - mCorr η := by
          rw [gCorr1_def, intervalIntegral.integral_sub hr_int hp_int,
            intervalIntegral.integral_const_mul, hp1, mul_one]
        rw [heq]; constructor <;> linarith

/-- Corrected radial-fiber test potential `V_η(x, w) = W_η(x, w) + g_η(x)` from
`\cref{prop:transport}`. -/
def VTransport (η x : ℝ) (w : EllipticFiber) : ℝ := WTransport η x w + gCorr η x

/-- Definitional formula for `VTransport`. -/
theorem VTransport_def (η x : ℝ) (w : EllipticFiber) :
    VTransport η x w = WTransport η x w + gCorr η x := by
  rw [VTransport]

/-- Smoothness of `VTransport η` on `ℝ × EllipticFiber`. -/
theorem contMDiff_VTransport {η : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (VTransport η)) :=
  (contMDiff_WTransport hη0).add ((contDiff_gCorr hη0 hη100).contMDiff.comp contMDiff_fst)

private lemma fderiv_VTransport_ellipticProj (η x : ℝ) (z : ℂ) :
    fderiv ℝ (fun u : ℂ ↦ VTransport η x (ellipticProj u)) z =
      fderiv ℝ (fun u : ℂ ↦ WTransport η x (ellipticProj u)) z := by
  have heq : (fun u : ℂ ↦ VTransport η x (ellipticProj u)) =
      fun u ↦ WTransport η x (ellipticProj u) + gCorr η x :=
    funext fun u ↦ VTransport_def η x (ellipticProj u)
  rw [heq, fderiv_add_const]

/-- Fiber complex derivative `fiberDel (VTransport η x)` equals `fiberDel (WTransport η x)`. -/
theorem fiberDel_VTransport (η x : ℝ) (w : EllipticFiber) :
    fiberDel (VTransport η x) w = fiberDel (WTransport η x) w := by
  induction w using Quotient.inductionOn with | h z =>
  rw [fiberDel_def, fiberDel_def, fiberDerivRe_ellipticProj, fiberDerivRe_ellipticProj,
    fiberDerivIm_ellipticProj, fiberDerivIm_ellipticProj, fderiv_VTransport_ellipticProj]

private lemma fiberDelBar_VTransport (η x : ℝ) (w : EllipticFiber) :
    fiberDelBar (VTransport η x) w = fiberDelBar (WTransport η x) w := by
  induction w using Quotient.inductionOn with | h z =>
  rw [fiberDelBar_def, fiberDelBar_def, fiberDerivRe_ellipticProj, fiberDerivRe_ellipticProj,
    fiberDerivIm_ellipticProj, fiberDerivIm_ellipticProj, fderiv_VTransport_ellipticProj]

private lemma fiberLaplacian_VTransport (η x : ℝ) (w : EllipticFiber) :
    fiberLaplacian (VTransport η x) w = fiberLaplacian (WTransport η x) w := by
  induction w using Quotient.inductionOn with | h z =>
  rw [fiberLaplacian_ellipticProj, fiberLaplacian_ellipticProj]
  simp_rw [fderiv_VTransport_ellipticProj]

private lemma deriv_VTransport {η : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100) (x : ℝ)
    (w : EllipticFiber) :
    deriv (fun s ↦ VTransport η s w) x = deriv (fun s ↦ WTransport η s w) x + gCorr1 η x := by
  have hW : DifferentiableAt ℝ (fun s ↦ WTransport η s w) x :=
    (contMDiff_iff_contDiff.mp ((contMDiff_WTransport hη0).comp
      (contMDiff_id.prodMk contMDiff_const))).differentiable (by simp) x
  have hg := hasDerivAt_gCorr hη0 hη100 x
  rw [show (fun s ↦ VTransport η s w) = fun s ↦ WTransport η s w + gCorr η s from
    funext fun s ↦ VTransport_def η s w]
  exact (hW.hasDerivAt.add hg).deriv

private lemma deriv_deriv_VTransport {η : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100) (x : ℝ)
    (w : EllipticFiber) :
    deriv (fun s ↦ deriv (fun r ↦ VTransport η r w) s) x =
      deriv (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x + (rRaw η x - mCorr η * psiBump x) := by
  have hW_cd : ContDiff ℝ ∞ (fun s ↦ WTransport η s w) :=
    contMDiff_iff_contDiff.mp
      ((contMDiff_WTransport hη0).comp (contMDiff_id.prodMk contMDiff_const))
  have hdW : DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x :=
    (((contDiff_succ_iff_deriv (n := 1)).mp (hW_cd.of_le (by simp))).2.2.differentiable
      one_ne_zero) x
  have hg1 := hasDerivAt_gCorr1 hη0 hη100 x
  rw [show (fun s ↦ deriv (fun r ↦ VTransport η r w) s) =
      fun s ↦ deriv (fun r ↦ WTransport η r w) s + gCorr1 η s from
    funext fun s ↦ deriv_VTransport hη0 hη100 s w]
  exact (hdW.hasDerivAt.add hg1).deriv

private lemma QOp_VTransport {η : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100) (x : ℝ)
    (w : EllipticFiber) :
    QOp (VTransport η) x w = QOp (WTransport η) x w + rRaw η x - mCorr η * psiBump x := by
  rw [QOp_def, QOp_def, deriv_deriv_VTransport hη0 hη100 x w, fiberLaplacian_VTransport,
    show (fun s ↦ fiberDelBar (VTransport η s) w) = fun s ↦ fiberDelBar (WTransport η s) w from
      funext fun s ↦ fiberDelBar_VTransport η s w]
  ring

/-- Endpoint identity `VTransport η x w = fiberPotential η (epsParam η) w` for `x ≤ -2`. -/
theorem VTransport_eq_fiberPotential_of_le_neg_two {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ -2) (w : EllipticFiber) :
    VTransport η x w = fiberPotential η (epsParam η) w := by
  rw [VTransport_def, WTransport_eq_of_nonpos hη0 hη1 (by linarith) w,
    gCorr_eq_zero_of_le_neg_two hx, add_zero]

/-- Positive-end constancy `VTransport η x w = gCorr η (xStarParam η)` for `x ≥ xStarParam η`. -/
theorem VTransport_eq_const_of_ge_xStar {η x : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100)
    (hx : xStarParam η ≤ x) (w : EllipticFiber) :
    VTransport η x w = gCorr η (xStarParam η) := by
  rw [VTransport_def, WTransport_eq_zero_of_ge_xStar hη0 (by linarith) hx w, zero_add,
    gCorr_eq_const_of_ge_xStar hη0 hη100 hx]

/-- Main transport proposition `\cref{prop:transport}` `(1)–(3)` for `VTransport`. -/
theorem prop_transport :
    ∃ η₀ ∈ Set.Ioo (0 : ℝ) (1 / 10),
      (∀ η ∈ Set.Ioo 0 η₀,
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (VTransport η)) ∧
        (∃ x₀, ∀ x ≤ x₀, ∀ w, VTransport η x w = VTransport η x₀ w) ∧
        (∃ x₁ c, ∀ x ≥ x₁, ∀ w, VTransport η x w = c) ∧
        (∀ (x : ℝ) (w : EllipticFiber),
          0 < 1 + fiberLaplacian (VTransport η x) w ∧
          0 < muCoord x + deriv (fun s ↦ VTransport η s w) x ∧
          0 < QOp (VTransport η) x w)) ∧
      Tendsto (fun η : ℝ ↦ sInf {e : ℝ | ∃ x ≤ (-3 : ℝ),
        e = fiberIntegral fun w ↦ ‖fiberDel (VTransport η x) w‖ ^ 2}) (𝓝[>] 0) atTop := by
  have hpsi := psiMass_pos
  let mThr : ℝ := min (1 / 20) (1 / (27 * psiMass⁻¹ + 1))
  have hmThr_pos : 0 < mThr := by positivity
  obtain ⟨δ_m, hδ_m, hm_bd⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp tendsto_mCorr_nhdsGT_zero mThr hmThr_pos
  let η₀ : ℝ := min δ_m (min negQZeroEta (min bStarPosEta (min negSlopeEta (1 / 100))))
  have hη₀_pos : 0 < η₀ := by
    refine lt_min hδ_m (lt_min negQZeroEta_mem.1 (lt_min bStarPosEta_mem.1
      (lt_min negSlopeEta_mem.1 (by norm_num))))
  have hη₀_lt : η₀ < 1 / 10 :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))))
  refine ⟨η₀, ⟨hη₀_pos, hη₀_lt⟩, fun η ⟨hη0, hη_lt⟩ ↦ ?_, ?_⟩
  · have hη_δ : η < δ_m := hη_lt.trans_le (min_le_left _ _)
    have hη_neg : η < negQZeroEta :=
      hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hη_b : η < bStarPosEta :=
      hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hη_sl : η < negSlopeEta :=
      hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hη100 : η < 1 / 100 :=
      hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hη1 : η < 1 / 10 := by linarith
    have hm_lt : mCorr η < mThr := by
      have hd := hm_bd hη0 (by simpa [Real.dist_eq, abs_of_pos hη0] using hη_δ)
      simpa [Real.dist_eq, abs_of_nonneg (mCorr_nonneg hη0 hη1)] using hd
    have hm_20 : mCorr η < 1 / 20 := hm_lt.trans_le (min_le_left _ _)
    have hm_psi : mCorr η * psiMass⁻¹ < 2 / 27 := by
      have h1 : mCorr η < 1 / (27 * psiMass⁻¹ + 1) := hm_lt.trans_le (min_le_right _ _)
      have h2 : mCorr η * (27 * psiMass⁻¹ + 1) < 1 :=
        (lt_div_iff₀ (by positivity)).mp h1
      nlinarith [mCorr_nonneg hη0 hη1, psiMass_pos]
    refine ⟨contMDiff_VTransport hη0 hη100,
      ⟨-2, fun x hx w ↦ by
        rw [VTransport_eq_fiberPotential_of_le_neg_two hη0 hη1 hx w,
          VTransport_eq_fiberPotential_of_le_neg_two hη0 hη1 le_rfl w]⟩,
      ⟨xStarParam η, gCorr η (xStarParam η), fun x hx w ↦
        VTransport_eq_const_of_ge_xStar hη0 hη100 hx w⟩,
      fun x w ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [fiberLaplacian_VTransport]
      linarith [one_sub_lt_one_add_fiberLaplacian_WTransport hη0 x w]
    · rw [deriv_VTransport hη0 hη100 x w]
      have hg_bd := gCorr1_bounds hη0 hη100 x
      rcases le_or_gt x (-2) with hx2 | hx2
      · rw [deriv_WTransport_eq_zero_of_nonpos hη0 hη1 (by linarith) w,
          gCorr1_eq_zero_of_le_neg_two hx2, add_zero, add_zero]
        exact muCoord_pos x
      · rcases le_or_gt x 0 with hx0 | hx0
        · rw [deriv_WTransport_eq_zero_of_nonpos hη0 hη1 hx0 w, zero_add]
          have hμ_m2 : (1 / 9 : ℝ) < muCoord (-2) := by
            have he2 : Real.exp 2 < 8 := by
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
              nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
            have hm2 : (1 / 8 : ℝ) < Real.exp (-2) := by
              rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg, one_div]
              exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)).mpr he2
            rw [muCoord_def, lt_div_iff₀ (by positivity)]; linarith
          have hμ_mono : muCoord (-2) ≤ muCoord x := by
            rw [muCoord_def, muCoord_def, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [Real.exp_le_exp.mpr hx2.le]
          linarith
        · have hμ_ge : (1 / 2 : ℝ) ≤ muCoord x := by
            rw [muCoord_def, le_div_iff₀ (by positivity)]
            linarith [Real.one_le_exp hx0.le]
          have hdw := negPart_deriv_WTransport_le_eighth ⟨hη0, hη_sl⟩ x w
          linarith [le_max_left (-(deriv (fun s ↦ WTransport η s w) x)) 0]
    · rw [QOp_VTransport hη0 hη100 x w]
      by_cases hx_b : x ∈ Set.Icc 0 (bParam η)
      · rw [psiBump_eq_zero_of_ge_neg_one (by linarith [hx_b.1]), mul_zero, sub_zero]
        have hlt := negPart_QOp_WTransport_lt_rRaw_on_Icc hη0 hη_neg hη100 hx_b w
        linarith [le_max_left (-(QOp (WTransport η) x w)) 0]
      · by_cases hx_21 : x ∈ Set.Ioo (-2 : ℝ) (-1)
        · have hQ := two_div_27_le_QOp_WTransport hη0 hη1 ⟨hx_21.1.le, hx_21.2.le⟩ w
          have hr := rRaw_nonneg hη0 x
          have hp := mul_le_mul_of_nonneg_left (psiBump_le_inv_psiMass x) (mCorr_nonneg hη0 hη1)
          linarith
        · have hpsi0 : psiBump x = 0 := by
            rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx_21
            rcases hx_21 with hle | hge
            · exact psiBump_eq_zero_of_le_neg_two hle
            · exact psiBump_eq_zero_of_ge_neg_one hge
          rw [hpsi0, mul_zero, sub_zero]
          have hr := rRaw_nonneg hη0 x
          have hQ_pos : 0 < QOp (WTransport η) x w := by
            rcases le_or_gt x 0 with hx0 | hx0
            · exact QOp_WTransport_pos_of_nonpos hη0 hη1 hx0 w
            · have hb_lt : bParam η < x := by
                by_contra hle; push Not at hle; exact hx_b ⟨hx0.le, hle⟩
              rcases le_or_gt x (xStarParam η) with hx_star | hx_star
              · exact QOp_WTransport_pos_on_bStar ⟨hη0, hη_b⟩ ⟨hb_lt.le, hx_star⟩ w
              · exact QOp_WTransport_pos_of_ge_xStar hη0 hη1 hx_star.le w
          linarith
  · obtain ⟨C_E, hC_E, hE_bd⟩ := exists_fiberEnergy_sub_two_mul_sq_log_le
    have hlog_top : Tendsto (fun η : ℝ ↦ 2 * Real.log (1 / η) - C_E * η ^ 2) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun η : ℝ ↦ 2 * Real.log (1 / η)) (𝓝[>] 0) atTop := by
        have h := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
        have h' : Tendsto (fun η : ℝ ↦ Real.log (1 / η)) (𝓝[>] 0) atTop := by
          simpa only [Function.comp_def, ← one_div] using h
        exact Tendsto.const_mul_atTop two_pos h'
      have h2 : Tendsto (fun η : ℝ ↦ -(C_E * η ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun η : ℝ ↦ -(C_E * η ^ 2)) :=
          (continuous_const.mul (continuous_pow 2)).neg
        have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          neg_zero] using h0
      simpa only [sub_eq_add_neg] using h1.atTop_add h2
    refine tendsto_atTop_mono' _ ?_ hlog_top
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10)] with η ⟨hη0, hη1⟩
    have hset : {e : ℝ | ∃ x ≤ (-3 : ℝ),
        e = fiberIntegral fun w ↦ ‖fiberDel (VTransport η x) w‖ ^ 2} =
        {fiberIntegral fun w ↦ ‖fiberDel (fiberPotential η (epsParam η)) w‖ ^ 2} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx3, rfl⟩
        congr 1; ext w
        have hfn : VTransport η x = fiberPotential η (epsParam η) :=
          funext fun u ↦ VTransport_eq_fiberPotential_of_le_neg_two hη0 hη1 (by linarith) u
        rw [hfn]
      · rintro rfl
        refine ⟨-3, le_rfl, ?_⟩
        congr 1; ext w
        have hfn : VTransport η (-3) = fiberPotential η (epsParam η) :=
          funext fun u ↦ VTransport_eq_fiberPotential_of_le_neg_two hη0 hη1 (by norm_num) u
        rw [hfn]
    rw [hset, csInf_singleton]
    have heps_mem : epsParam η ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨epsParam_pos hη0, (epsParam_lt_one hη0 (by linarith)).le⟩
    have hbd := hE_bd η ⟨hη0, hη1⟩ (epsParam η) heps_mem
    have hlog_eq : 2 * η ^ 2 * Real.log (1 / epsParam η) = 2 * Real.log (1 / η) := by
      rw [one_div, epsParam_eq_exp hη0, ← Real.exp_neg, neg_neg, Real.log_exp]
      field_simp
    rw [hlog_eq] at hbd
    linarith [(abs_sub_le_iff.mp hbd).2]

end Papers.arxiv_2608_21053

end
