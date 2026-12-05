module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.TaylorSobolev.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2610_28224.BeamSpace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dual Weighted Residual (DWR) Equilibrium Evaluation and Jacobian Repair

Formalization of `thm:dwr` and Appendix A.6 of
*Norm-optimal model order reduction in reproducing kernel Hilbert spaces* (`arXiv:2610.28224`),
together with the counterexample and sharp repair for the diagonal Jacobian entry of `thm:dwr`,
publicly re-exporting `BeamSpace`.

## Main declarations

- DWR formulas (`thm:dwr`, App. A.6) and Erratum 4 repair: `beamDual1`, `memLp_beamDual1Deriv`,
  `beamDual1Elem`, `beamDual1Elem_apply`, `beamBilinear_beamDual1Elem`, `hasDerivAt_beamEvalExt`,
  `deriv_beamEvalExt_eq_beamBilinear`, `beamDual2`, `beamDual2_integral_eq_iteratedDeriv`,
  `beamEquibFun`, `thm_dwr_equibFun`, `beamKernelDerivX`, `beamKernelDerivX_second_x`,
  `hasFDerivAt_beamKernelDerivX`, `deriv_beamEvalExt_beamKer`,
  `iteratedDeriv_two_beamEvalExt_beamKer`, `beamPerturbNodes`, `beamGalerkinCoeffs`,
  `beamProjDerivX`, `thm_dwr_jacobian_repaired`, `beamUnitLoadSol`,
  `dwr_diag_jacobian_counterexample`, `dwr_diag_jacobian_repaired_unitLoad`,
  `dwr_jacobian_repaired_twoNodes_unitLoad`.

## Source correspondence

From `sections/experiments.tex` (`§7.4`, lines 1096--1211) and
`sections/appendix.tex` (`App. A.6`, lines 211--273):
- `thm:dwr`, `eq:dualWeakProb`, `eq:soli1`, `eq:soli2`, `eq:phixi`, `eq:Kie`, `eq:removeG`.

## Formalization Notes

In `thm:dwr` (`experiments.tex:1118-1122`), the diagonal Jacobian entry `[∂D/∂λ_j]_j` omits the
parameter-variation derivative `-(∂/∂λ_j G_r')(λ_j)`. For `r = 1` and `F(x) = 1` at `λ = 1/2`,
`dwr_diag_jacobian_counterexample` proves `D'(1/2) = -3/64 ≠ 1/8 = G''(1/2) - G_1''(1/2)`, while
`thm_dwr_jacobian_repaired`, `dwr_diag_jacobian_repaired_unitLoad`, and the two-node instantiation
`dwr_jacobian_repaired_twoNodes_unitLoad` recover the exact off-diagonal and diagonal entries
without external coefficient assumptions.
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Set Submodule
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2610_28224

section DWRAndErratum4

/-- First dual solution `φ_1(x)` from `eq:soli1` (`appendix.tex:237-242`):
`(1/2) x^2` for `x ≤ λ` and `λ x - (1/2) λ^2` for `x > λ`. -/
def beamDual1 (lam x : ℝ) : ℝ :=
  if x ≤ lam then (1 / 2 : ℝ) * x ^ 2 else lam * x - (1 / 2 : ℝ) * lam ^ 2

theorem beamDual1_def (lam x : ℝ) :
    beamDual1 lam x =
      if x ≤ lam then (1 / 2 : ℝ) * x ^ 2 else lam * x - (1 / 2 : ℝ) * lam ^ 2 := rfl

private lemma beamDual1_eq_min (lam x : ℝ) :
    beamDual1 lam x = x * min x lam - (1 / 2 : ℝ) * (min x lam) ^ 2 := by
  by_cases hle : x ≤ lam
  · simp only [beamDual1, hle, ↓reduceIte, min_eq_left hle]; ring
  · simp only [beamDual1, hle, ↓reduceIte, min_eq_right (le_of_not_ge hle)]; ring

/-- `L²((0, 1))` membership of `1_{(0, λ)}` representing `φ_1''`. -/
theorem memLp_beamDual1Deriv (lam : Icc (0 : ℝ) 1) :
    MemLp ((Ioo (0 : ℝ) (lam : ℝ)).indicator fun _ : ℝ ↦ (1 : ℝ)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  refine MemLp.of_bound ((measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable) 1
    (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Ioo (0 : ℝ) (lam : ℝ) <;> simp [ht]

/-- Riesz representer `φ_1 ∈ beamSubmodule` of first-derivative evaluation at `λ ∈ [0, 1]`
(`eq:dualWeakProb`, `eq:soli1`). -/
def beamDual1Elem (lam : Icc (0 : ℝ) 1) : beamSubmodule :=
  ⟨TaylorSobolev.mkPair 0 ((memLp_beamDual1Deriv lam).toLp _), by simp⟩

private lemma beamDual1Elem_topDeriv_ae (lam : Icc (0 : ℝ) 1) :
    (beamDual1Elem lam).1.topDeriv =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (Ioo (0 : ℝ) (lam : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
  have htop : (beamDual1Elem lam).1.topDeriv = (memLp_beamDual1Deriv lam).toLp _ := by
    change (TaylorSobolev.mkPair 0 ((memLp_beamDual1Deriv lam).toLp _)).topDeriv = _
    exact TaylorSobolev.topDeriv_mkPair _ _
  rw [htop]; exact (memLp_beamDual1Deriv lam).coeFn_toLp

/-- Pointwise identity `(beamDual1Elem lam) x = beamDual1 lam.1 x.1` (`eq:soli1`). -/
@[simp, grind =]
theorem beamDual1Elem_apply (lam x : Icc (0 : ℝ) 1) :
    beamDual1Elem lam x = beamDual1 lam.1 x.1 := by
  rw [beamSubmodule_coe_apply]
  have hcongr : (fun t ↦ ((x : ℝ) - t) * (beamDual1Elem lam).1.topDeriv t)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) (x : ℝ))]
      (Ioo (0 : ℝ) (lam : ℝ)).indicator (fun t ↦ (x : ℝ) - t) := by
    have hae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right x.2.2)
      (beamDual1Elem_topDeriv_ae lam)
    filter_upwards [hae] with t ht
    rw [ht]; by_cases hmem : t ∈ Ioo (0 : ℝ) (lam : ℝ) <;> simp [hmem]
  rw [integral_congr_ae hcongr, beam_integral_Ioo_indicator_Ioo x.2.1 lam.2.1]
  simp_rw [show ∀ t : ℝ, (x : ℝ) - t = (x : ℝ) + (-1 : ℝ) * t + 0 * t ^ 2 from fun _ ↦ by ring]
  rw [beam_integral_poly2, beamDual1_eq_min]; ring

/-- `beamBilinear H (beamDual1Elem lam) = ∫ t in 0..lam, H''(t)`. -/
theorem beamBilinear_beamDual1Elem (H : beamSubmodule) (lam : Icc (0 : ℝ) 1) :
    beamBilinear H (beamDual1Elem lam) = ∫ t in (0 : ℝ)..(lam : ℝ), H.1.topDeriv t := by
  rw [beamBilinear_def, beamSubmodule_inner_eq_integral]
  have hcongr : (fun t ↦ H.1.topDeriv t * (beamDual1Elem lam).1.topDeriv t)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (Ioo (0 : ℝ) (lam : ℝ)).indicator (fun t ↦ H.1.topDeriv t) :=
    (beamDual1Elem_topDeriv_ae lam).mono fun t ht ↦ by
      dsimp only; rw [ht]; by_cases hmem : t ∈ Ioo (0 : ℝ) (lam : ℝ) <;> simp [hmem]
  rw [integral_congr_ae hcongr, beam_integral_Ioo_indicator_Ioo zero_le_one lam.2.1,
    min_eq_right lam.2.2]

/-- Every element `H ∈ beamSubmodule` is classically differentiable at every interior point
`x ∈ (0, 1)` with derivative `beamBilinear H (beamDual1Elem x)` (`eq:dualWeakProb`, `eq:phixi`). -/
theorem hasDerivAt_beamEvalExt (H : beamSubmodule) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (beamEvalExt H)
      (beamBilinear H (beamDual1Elem ⟨x, Ioo_subset_Icc_self hx⟩)) x := by
  let d : ℝ := beamBilinear H (beamDual1Elem ⟨x, Ioo_subset_Icc_self hx⟩)
  have hd_eq : d = ∫ t in (0 : ℝ)..x, H.1.topDeriv t :=
    beamBilinear_beamDual1Elem H ⟨x, Ioo_subset_Icc_self hx⟩
  have hg_int : IntervalIntegrable (fun t : ℝ ↦ (H.1.topDeriv : ℝ → ℝ) t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (beam_integrable_topDeriv_Ioo H)
  have hg_sub : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun t : ℝ ↦ (H.1.topDeriv : ℝ → ℝ) t) volume a b := fun a b ha hb ↦
    hg_int.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb)
  have htend_abs :
      Tendsto (fun t : ℝ ↦ ‖∫ s in x..(x + t), |H.1.topDeriv s|‖) (𝓝[≠] 0) (𝓝 0) := by
    have hcontOn := intervalIntegral.continuousOn_primitive_interval' hg_int.abs
      (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx)
    have hcont : ContinuousAt (fun y : ℝ ↦ ‖∫ t in x..y, |H.1.topDeriv t|‖) (x + 0) := by
      rw [add_zero]
      exact (hcontOn.continuousAt
        (by rw [uIcc_of_le zero_le_one]; exact Icc_mem_nhds hx.1 hx.2)).norm
    have hadd : ContinuousAt (fun t : ℝ ↦ x + t) 0 := by fun_prop
    simpa only [Function.comp_def, add_zero, intervalIntegral.integral_same, norm_zero] using
      (hcont.comp hadd).tendsto.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ htend_abs
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ x + t ∈ Ioo (0 : ℝ) 1 :=
    Eventually.and self_mem_nhdsWithin <| nhdsWithin_le_nhds
      ((isOpen_Ioo.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hx))
  filter_upwards [hev] with t ⟨ht0, hxt⟩
  have hxy : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hxty : x + t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxt
  have hi0 : IntervalIntegrable (fun s : ℝ ↦ ((x + t) - s) * H.1.topDeriv s) volume 0 x :=
    (hg_sub 0 x (left_mem_Icc.mpr zero_le_one) hxy).continuousOn_mul (by fun_prop)
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ ((x + t) - s) * H.1.topDeriv s) volume x (x + t) :=
    (hg_sub x (x + t) hxy hxty).continuousOn_mul (by fun_prop)
  have hib : IntervalIntegrable (fun s : ℝ ↦ (x - s) * H.1.topDeriv s) volume 0 x :=
    (hg_sub 0 x (left_mem_Icc.mpr zero_le_one) hxy).continuousOn_mul (by fun_prop)
  have hsplit : beamEvalExt H (x + t) - beamEvalExt H x - t * d =
      ∫ s in x..(x + t), ((x + t) - s) * H.1.topDeriv s := by
    rw [beamEvalExt_eq_integral H hxty, beamEvalExt_eq_integral H hxy, hd_eq,
      ← intervalIntegral.integral_add_adjacent_intervals hi0 hi1,
      ← sub_add_cancel (∫ s in (0 : ℝ)..x, ((x + t) - s) * H.1.topDeriv s)
        (∫ s in (0 : ℝ)..x, (x - s) * H.1.topDeriv s),
      ← intervalIntegral.integral_sub hi0 hib,
      show (fun s : ℝ ↦ ((x + t) - s) * H.1.topDeriv s - (x - s) * H.1.topDeriv s) =
        fun s : ℝ ↦ t * H.1.topDeriv s from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul]
    ring
  have habs : ∀ s ∈ uIcc x (x + t),
      ‖((x + t) - s) * H.1.topDeriv s‖ ≤ |t| * |H.1.topDeriv s| := fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rcases le_or_gt x (x + t) with hle | hlt
    · rw [uIcc_of_le hle] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg (by linarith)]; linarith [hs.1]
    · rw [uIcc_of_ge hlt.le] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs.1), abs_of_nonpos (by linarith)]; linarith [hs.2]
  have hi_rhs : IntervalIntegrable (fun s : ℝ ↦ |t| * |H.1.topDeriv s|) volume x (x + t) :=
    (hg_sub x (x + t) hxy hxty).abs.const_mul |t|
  have hmono : ∀ a b, a ≤ b → uIcc a b = uIcc x (x + t) →
      IntervalIntegrable (fun s : ℝ ↦ ((x + t) - s) * H.1.topDeriv s) volume a b →
      IntervalIntegrable (fun s : ℝ ↦ |t| * |H.1.topDeriv s|) volume a b →
      ‖∫ s in a..b, ((x + t) - s) * H.1.topDeriv s‖ ≤ |t| * ‖∫ s in a..b, |H.1.topDeriv s|‖ :=
    fun a b hab hu hia hib' ↦ by
      calc ‖∫ s in a..b, ((x + t) - s) * H.1.topDeriv s‖
          ≤ ∫ s in a..b, ‖((x + t) - s) * H.1.topDeriv s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ s in a..b, |t| * |H.1.topDeriv s| :=
            intervalIntegral.integral_mono_on hab hia.norm hib' fun s hs ↦
              habs s (hu ▸ Set.Icc_subset_uIcc hs)
        _ = |t| * ‖∫ s in a..b, |H.1.topDeriv s|‖ := by
            rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs, abs_of_nonneg
              (intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _)]
  have hbound : ‖∫ s in x..(x + t), ((x + t) - s) * H.1.topDeriv s‖ ≤
      |t| * ‖∫ s in x..(x + t), |H.1.topDeriv s|‖ := by
    rcases le_or_gt 0 t with htp | htn
    · exact hmono x (x + t) (by linarith) rfl hi1 hi_rhs
    · rw [intervalIntegral.integral_symm (x + t) x, norm_neg,
        intervalIntegral.integral_symm (x + t) x, norm_neg]
      exact hmono (x + t) x (by linarith) (Set.uIcc_comm (x + t) x) hi1.symm hi_rhs.symm
  rw [smul_eq_mul, Real.norm_eq_abs]
  calc |t⁻¹ * (beamEvalExt H (x + t) - beamEvalExt H x) - d|
      = |t|⁻¹ * ‖beamEvalExt H (x + t) - beamEvalExt H x - t * d‖ := by
        rw [Real.norm_eq_abs, ← abs_inv, ← abs_mul]; congr 1; field_simp [ht0]
    _ ≤ |t|⁻¹ * (|t| * ‖∫ s in x..(x + t), |H.1.topDeriv s|‖) := by
        gcongr; simpa [hsplit] using hbound
    _ = ‖∫ s in x..(x + t), |H.1.topDeriv s|‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht0), one_mul]

/-- Exact Riesz representation formula for `H'(x)` (`eq:phixi`):
`deriv (beamEvalExt H) x = a(H, φ_1)`. -/
theorem deriv_beamEvalExt_eq_beamBilinear (H : beamSubmodule) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (beamEvalExt H) x = beamBilinear H (beamDual1Elem ⟨x, Ioo_subset_Icc_self hx⟩) :=
  (hasDerivAt_beamEvalExt H hx).deriv

/-- Second dual kernel function `φ_2(x)` from `eq:soli2` (`appendix.tex:246-249`):
`0` for `x ≤ λ` and `x - λ` for `x > λ`. -/
def beamDual2 (lam x : ℝ) : ℝ := if x ≤ lam then 0 else x - lam

theorem beamDual2_def (lam x : ℝ) :
    beamDual2 lam x = if x ≤ lam then 0 else x - lam := rfl

/-- Second-derivative DWR identity (`thm:dwr`, `appendix.tex:261-268`):
for `G ∈ C^4[0, 1]` with `G''(1) = G'''(1) = 0` and `G^{(4)} = F`,
`∫_0^1 F(x) φ_2(x) dx = ∫_λ^1 F(x)(x - λ) dx = G''(λ)`. -/
theorem beamDual2_integral_eq_iteratedDeriv (G F : ℝ → ℝ)
    (hG : ContDiffOn ℝ 4 G (Icc (0 : ℝ) 1))
    (h2 : iteratedDerivWithin 2 G (Icc (0 : ℝ) 1) 1 = 0)
    (h3 : iteratedDerivWithin 3 G (Icc (0 : ℝ) 1) 1 = 0)
    (hF : ∀ x ∈ Ioo (0 : ℝ) 1, iteratedDerivWithin 4 G (Icc (0 : ℝ) 1) x = F x)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, F x * beamDual2 lam x = iteratedDeriv 2 G lam) ∧
      (∫ x in lam..1, F x * (x - lam) = iteratedDeriv 2 G lam) := by
  have hc4 := hG.continuousOn_iteratedDerivWithin (m := 4) le_rfl (uniqueDiffOn_Icc zero_lt_one)
  have hint_main : ∫ x in lam..1, F x * (x - lam) = iteratedDeriv 2 G lam := by
    rw [beam_intervalIntegral_congr_Ioo hlam.2.le
        (g := fun x ↦ iteratedDerivWithin 4 G (Icc (0 : ℝ) 1) x * (x - lam))
        fun x hx ↦ by dsimp only; rw [hF x ⟨hlam.1.trans hx.1, hx.2⟩],
      beam_integral_sub_mul_iteratedDerivWithin_four G hG (Ioo_subset_Icc_self hlam),
      h2, h3, zero_mul, sub_zero, zero_add]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (((hG lam (Ioo_subset_Icc_self hlam)).contDiffAt (Icc_mem_nhds hlam.1 hlam.2)).of_le
        (m := 2) (by norm_num)) (Ioo_subset_Icc_self hlam)
  have hint1 : IntervalIntegrable (fun x ↦ F x * beamDual2 lam x) volume 0 lam := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.1.le]
    exact (integrable_zero _ _ _).congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by simp [beamDual2, hx.2.le])
  have hint2 : IntervalIntegrable (fun x ↦ F x * beamDual2 lam x) volume lam 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.2.le]
    have hc_prod : ContinuousOn
        (fun x ↦ iteratedDerivWithin 4 G (Icc (0 : ℝ) 1) x * (x - lam)) (Icc lam 1) :=
      (hc4.mono (Icc_subset_Icc hlam.1.le le_rfl)).mul (continuousOn_id.sub continuousOn_const)
    refine (hc_prod.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only; rw [hF x ⟨hlam.1.trans hx.1, hx.2⟩]; simp [beamDual2, not_le.mpr hx.1]
  have hzero : ∫ x in (0 : ℝ)..lam, F x * beamDual2 lam x = 0 := by
    rw [intervalIntegral.integral_of_le hlam.1.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [beamDual2, hx.2.le]
  refine ⟨?_, hint_main⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hzero, zero_add,
    beam_intervalIntegral_congr_Ioo hlam.2.le
      (g := fun x ↦ F x * (x - lam)) fun x hx ↦ by simp [beamDual2, not_le.mpr hx.1],
    hint_main]

/-- Real beam equilibrium function `[D(λ̃)]_j = G'(λ̃_j) - (P_{V_r^{λ̃}}[G])'(λ̃_j)`
(`experiments.tex:1101`, `thm:dwr`). -/
def beamEquibFun {r : ℕ} (G : beamSubmodule) (lam : Fin r → Ioo (0 : ℝ) 1) (j : Fin r) : ℝ :=
  deriv (beamEvalExt G) (lam j).1 -
    deriv (beamEvalExt ((beamGalerkinSubspace lam).starProjection G)) (lam j).1

theorem beamEquibFun_def {r : ℕ} (G : beamSubmodule) (lam : Fin r → Ioo (0 : ℝ) 1) (j : Fin r) :
    beamEquibFun G lam j =
      deriv (beamEvalExt G) (lam j).1 -
        deriv (beamEvalExt ((beamGalerkinSubspace lam).starProjection G)) (lam j).1 := rfl

/-- Part 1 of `thm:dwr` (`experiments.tex:1113-1115`):
`[D(λ̃)]_j = (1/2) ∫_0^{λ_j} F(x) x^2 dx + ∫_{λ_j}^1 F(x)(λ_j x - λ_j^2/2) dx - G_r'(λ_j)`. -/
theorem thm_dwr_equibFun {r : ℕ} (G F : ℝ → ℝ)
    (hG : ContDiffOn ℝ 4 G (Icc (0 : ℝ) 1)) (h0 : G 0 = 0)
    (h1 : iteratedDerivWithin 1 G (Icc (0 : ℝ) 1) 0 = 0)
    (h2 : iteratedDerivWithin 2 G (Icc (0 : ℝ) 1) 1 = 0)
    (h3 : iteratedDerivWithin 3 G (Icc (0 : ℝ) 1) 1 = 0)
    (hF : ∀ x ∈ Ioo (0 : ℝ) 1, iteratedDerivWithin 4 G (Icc (0 : ℝ) 1) x = F x)
    (lam : Fin r → Ioo (0 : ℝ) 1) (j : Fin r) :
    let Ge := beamOfContDiffOn G (hG.of_le (by norm_num)) h0 h1
    let Gr := (beamGalerkinSubspace lam).starProjection Ge
    beamEquibFun Ge lam j =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(lam j).1, F x * x ^ 2) +
        (∫ x in (lam j).1..1, F x * ((lam j).1 * x - (1 / 2 : ℝ) * (lam j).1 ^ 2)) -
        deriv (beamEvalExt Gr) (lam j).1 := by
  intro Ge Gr
  rw [beamEquibFun_def, deriv_beamEvalExt_eq_beamBilinear Ge (lam j).2,
    beamBilinear_eq_load_of_contDiffOn G F hG h0 h1 h2 h3 hF, beamLoad_def]
  have hc4 := hG.continuousOn_iteratedDerivWithin (m := 4) le_rfl (uniqueDiffOn_Icc zero_lt_one)
  let phi1 := beamDual1Elem ⟨(lam j).1, Ioo_subset_Icc_self (lam j).2⟩
  have hF_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun x ↦ F x * beamEvalExt phi1 x) volume a b := by
    intro a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    have hcd : Continuous (fun x ↦ beamDual1 (lam j).1 x) := by
      simp_rw [beamDual1_eq_min]; fun_prop
    refine (((hc4.mono (Icc_subset_Icc ha hb)).mul hcd.continuousOn).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    rw [Pi.mul_apply, hF x (hsub hx), beamEvalExt_apply_mem _ (Ioo_subset_Icc_self (hsub hx)),
      beamDual1Elem_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF_int 0 (lam j).1 le_rfl (lam j).2.1.le (lam j).2.2.le)
    (hF_int (lam j).1 1 (lam j).2.1.le (lam j).2.2.le le_rfl)]
  have hp1 : ∫ x in (0 : ℝ)..(lam j).1, F x * beamEvalExt phi1 x =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(lam j).1, F x * x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact beam_intervalIntegral_congr_Ioo (lam j).2.1.le fun x hx ↦ by
      rw [beamEvalExt_apply_mem _ ⟨hx.1.le, hx.2.le.trans (lam j).2.2.le⟩, beamDual1Elem_apply]
      simp [beamDual1_def, hx.2.le]; ring
  have hp2 : ∫ x in (lam j).1..1, F x * beamEvalExt phi1 x =
      ∫ x in (lam j).1..1, F x * ((lam j).1 * x - (1 / 2 : ℝ) * (lam j).1 ^ 2) :=
    beam_intervalIntegral_congr_Ioo (lam j).2.2.le fun x hx ↦ by
      rw [beamEvalExt_apply_mem _ ⟨(lam j).2.1.le.trans hx.1.le, hx.2.le⟩, beamDual1Elem_apply]
      simp [beamDual1_def, not_le.mpr hx.1]
  rw [hp1, hp2]

/-- Spatial derivative `∂_x ξ(x, s)` of `beamKernelFun` (`C^1` jointly on `ℝ × ℝ`). -/
def beamKernelDerivX (x s : ℝ) : ℝ :=
  if x ≤ s then s * x - (1 / 2 : ℝ) * x ^ 2 else (1 / 2 : ℝ) * s ^ 2

/-- Second spatial derivative `∂_x^2 ξ(x, s)` (`s - x` if `x ≤ s`, else `0`). -/
def beamKernelDerivX_second_x (x s : ℝ) : ℝ :=
  if x ≤ s then s - x else 0

/-- Joint Fréchet differentiability of `(x, s) ↦ ∂_x ξ(x, s)` on `ℝ × ℝ`:
`D(beamKernelDerivX)(x₀, s₀) = (∂_x^2 ξ(x₀, s₀)) dx + min(x₀, s₀) ds`. -/
theorem hasFDerivAt_beamKernelDerivX (x₀ s₀ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ beamKernelDerivX p.1 p.2)
      (beamKernelDerivX_second_x x₀ s₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        min x₀ s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, s₀) := by
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    beamKernelDerivX_second_x x₀ s₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      min x₀ s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ
  rcases lt_trichotomy x₀ s₀ with hlt | rfl | hgt
  · have hev : (fun p : ℝ × ℝ ↦ beamKernelDerivX p.1 p.2) =ᶠ[𝓝 (x₀, s₀)]
        fun p : ℝ × ℝ ↦ p.2 * p.1 - (1 / 2 : ℝ) * p.1 ^ 2 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_fst continuous_snd).mem_nhds hlt)
        fun p hp ↦ by simp [beamKernelDerivX, hp.le]
    have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * p.1 - (1 / 2 : ℝ) * p.1 ^ 2) L (x₀, s₀) := by
      have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x₀, s₀))).fun_mul
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (x₀, s₀)))
      have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x₀, s₀))).pow 2).const_mul (1 / 2 : ℝ)
      convert h1.fun_sub h2 using 1
      apply ContinuousLinearMap.ext; rintro ⟨v1, v2⟩
      simp [L, beamKernelDerivX_second_x, hlt.le]; ring
    exact hd.congr_of_eventuallyEq hev
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε; rw [Metric.eventually_nhds_iff]
    refine ⟨(2 / 3 : ℝ) * ε, by positivity, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    have h1 : |h.1| ≤ ‖h‖ := norm_fst_le h
    have h2 : |h.2| ≤ ‖h‖ := norm_snd_le h
    have hL : L h = x₀ * h.2 := by simp [L, beamKernelDerivX_second_x]
    have hrem : |beamKernelDerivX (x₀ + h.1) (x₀ + h.2) - beamKernelDerivX x₀ x₀ - L h| ≤
        (3 / 2 : ℝ) * ‖h‖ ^ 2 := by
      rw [hL]
      by_cases hle : x₀ + h.1 ≤ x₀ + h.2
      · have hval : beamKernelDerivX (x₀ + h.1) (x₀ + h.2) - beamKernelDerivX x₀ x₀ - x₀ * h.2 =
            h.1 * h.2 - (1 / 2 : ℝ) * h.1 ^ 2 := by
          simp only [beamKernelDerivX, hle, le_refl, ↓reduceIte]; ring
        calc |beamKernelDerivX (x₀ + h.1) (x₀ + h.2) - beamKernelDerivX x₀ x₀ - x₀ * h.2|
            ≤ |h.1 * h.2| + |(1 / 2 : ℝ) * h.1 ^ 2| := by rw [hval]; exact abs_sub _ _
          _ = |h.1| * |h.2| + (1 / 2 : ℝ) * |h.1| ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
          _ ≤ ‖h‖ * ‖h‖ + (1 / 2 : ℝ) * ‖h‖ ^ 2 := by gcongr
          _ = (3 / 2 : ℝ) * ‖h‖ ^ 2 := by ring
      · have hval : beamKernelDerivX (x₀ + h.1) (x₀ + h.2) - beamKernelDerivX x₀ x₀ - x₀ * h.2 =
            (1 / 2 : ℝ) * h.2 ^ 2 := by
          simp only [beamKernelDerivX, hle, le_refl, ↓reduceIte]; ring
        rw [hval, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
        nlinarith [pow_le_pow_left₀ (abs_nonneg _) h2 2, sq_nonneg ‖h‖]
    calc ‖beamKernelDerivX ((x₀, x₀) + h).1 ((x₀, x₀) + h).2 - beamKernelDerivX x₀ x₀ - L h‖
        ≤ (3 / 2 : ℝ) * ‖h‖ ^ 2 := hrem
      _ = ((3 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := by gcongr; linarith
  · have hev : (fun p : ℝ × ℝ ↦ beamKernelDerivX p.1 p.2) =ᶠ[𝓝 (x₀, s₀)]
        fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.2 ^ 2 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_snd continuous_fst).mem_nhds hgt)
        fun p hp ↦ by simp [beamKernelDerivX, not_le.mpr hp]
    have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.2 ^ 2) L (x₀, s₀) := by
      convert ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x₀, s₀))).pow 2).const_mul (1 / 2 : ℝ) using 1
      apply ContinuousLinearMap.ext; rintro ⟨v1, v2⟩
      simp [L, beamKernelDerivX_second_x, not_le.mpr hgt, min_eq_right hgt.le]; ring
    exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_beamKernelDerivX_comp {u v : ℝ → ℝ} {u' v' t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (hv : HasDerivAt v v' t₀) :
    HasDerivAt (fun t ↦ beamKernelDerivX (u t) (v t))
      (beamKernelDerivX_second_x (u t₀) (v t₀) * u' + min (u t₀) (v t₀) * v') t₀ := by
  have hd := (hasFDerivAt_beamKernelDerivX (u t₀) (v t₀)).comp_hasDerivAt t₀ (hu.prodMk hv)
  exact hd.congr_deriv (by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul])

/-- Exact first derivative `ξ_λ'(x) = beamKernelDerivX x λ` for `x ∈ (0, 1)`. -/
theorem deriv_beamEvalExt_beamKer (lam : Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (beamEvalExt (beamKer lam)) x = beamKernelDerivX x lam.1 := by
  rw [deriv_beamEvalExt_eq_beamBilinear (beamKer lam) hx, beamBilinear_beamDual1Elem]
  have hcongr : (fun t ↦ (beamKer lam).1.topDeriv t) =ᵐ[volume.restrict (Ioo (0 : ℝ) x)]
      (Ioo (0 : ℝ) lam.1).indicator (fun t ↦ lam.1 - t) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le)
      (beamKer_topDeriv_ae_indicator lam)
  rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hcongr, beam_integral_Ioo_indicator_Ioo hx.1.le lam.2.1]
  simp_rw [show ∀ t : ℝ, lam.1 - t = lam.1 + (-1 : ℝ) * t + 0 * t ^ 2 from fun _ ↦ by ring]
  rw [beam_integral_poly2]
  by_cases hle : x ≤ lam.1
  · simp only [beamKernelDerivX, hle, ↓reduceIte, min_eq_left hle]; ring
  · simp only [beamKernelDerivX, hle, ↓reduceIte, min_eq_right (le_of_not_ge hle)]; ring

/-- Exact second derivative `ξ_λ''(x) = beamKernelDerivX_second_x x λ` for `x ∈ (0, 1)`
(including at `x = λ`). -/
theorem iteratedDeriv_two_beamEvalExt_beamKer (lam : Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (beamEvalExt (beamKer lam)) x = beamKernelDerivX_second_x x lam.1 := by
  have hev : deriv (beamEvalExt (beamKer lam)) =ᶠ[𝓝 x] fun y ↦ beamKernelDerivX y lam.1 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ deriv_beamEvalExt_beamKer lam hy
  have hcomp := hasDerivAt_beamKernelDerivX_comp (hasDerivAt_id' x) (hasDerivAt_const x lam.1)
  rw [mul_one, mul_zero, add_zero] at hcomp
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hcomp.congr_of_eventuallyEq hev).deriv

/-- Coordinate perturbation of interior centers `λ̃` along index `i` (`t ↦ λ̃[i ↦ t]`). -/
def beamPerturbNodes {r : ℕ} (lam : Fin r → Ioo (0 : ℝ) 1) (i : Fin r) (t : ℝ) :
    Fin r → Ioo (0 : ℝ) 1 := by
  classical exact if ht : t ∈ Ioo (0 : ℝ) 1 then Function.update lam i ⟨t, ht⟩ else lam

/-- Canonical Galerkin projection coefficients `c(μ) = A(μ)⁻¹ (G(μ_k))` (`experiments.tex:1053`). -/
def beamGalerkinCoeffs {r : ℕ} (G : beamSubmodule) (mu : Fin r → Ioo (0 : ℝ) 1) : Fin r → ℝ :=
  (beamGalerkinMatrix mu)⁻¹ *ᵥ fun k ↦ G ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩

theorem beamGalerkinCoeffs_def {r : ℕ} (G : beamSubmodule) (mu : Fin r → Ioo (0 : ℝ) 1) :
    beamGalerkinCoeffs G mu =
      (beamGalerkinMatrix mu)⁻¹ *ᵥ fun k ↦ G ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩ := rfl

/-- Spatial derivative `(P_{V_r^μ}[G])'(x)` at fixed evaluation point `x` as a function of
center configuration `μ`. -/
def beamProjDerivX {r : ℕ} (G : beamSubmodule) (mu : Fin r → Ioo (0 : ℝ) 1) (x : ℝ) : ℝ :=
  deriv (beamEvalExt ((beamGalerkinSubspace mu).starProjection G)) x

theorem beamProjDerivX_def {r : ℕ} (G : beamSubmodule) (mu : Fin r → Ioo (0 : ℝ) 1) (x : ℝ) :
    beamProjDerivX G mu x =
      deriv (beamEvalExt ((beamGalerkinSubspace mu).starProjection G)) x := rfl

private lemma beamEvalExt_lincomb_deriv {r : ℕ} (c : Fin r → ℝ)
    (mu : Fin r → Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (beamEvalExt (∑ k : Fin r, c k • RKHS.scalarKer beamSubmodule
        ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩)) x =
      ∑ k : Fin r, c k * beamKernelDerivX x (mu k).1 := by
  let v : beamSubmodule := ∑ k : Fin r, c k • RKHS.scalarKer beamSubmodule
    ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩
  have hev : beamEvalExt v =ᶠ[𝓝 x]
      fun y ↦ ∑ k : Fin r, c k *
        beamEvalExt (beamKer ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hyIcc : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
    rw [beamEvalExt_apply_mem v hyIcc]
    let L : beamSubmodule →ₗ[ℝ] (Icc (0 : ℝ) 1 → ℝ) := (RKHS.coeCLM ℝ).toLinearMap
    change L v ⟨y, hyIcc⟩ = _
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    change c k * (RKHS.scalarKer beamSubmodule
      ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩ ⟨y, hyIcc⟩) = _
    rw [scalarKer_beamSubmodule_eq, beamEvalExt_apply_mem _ hyIcc]
  have hhd : HasDerivAt
      (fun y ↦ ∑ k : Fin r, c k *
        beamEvalExt (beamKer ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩) y)
      (∑ k : Fin r, c k * beamKernelDerivX x (mu k).1) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk := hasDerivAt_beamEvalExt (beamKer ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩) hx
    rw [← deriv_beamEvalExt_eq_beamBilinear _ hx, deriv_beamEvalExt_beamKer _ hx] at hk
    exact hk.const_mul (c k)
  exact (hhd.congr_of_eventuallyEq hev).deriv

private lemma beamEvalExt_lincomb_iteratedDeriv2 {r : ℕ} (c : Fin r → ℝ)
    (mu : Fin r → Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (beamEvalExt (∑ k : Fin r, c k • RKHS.scalarKer beamSubmodule
        ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩)) x =
      ∑ k : Fin r, c k * beamKernelDerivX_second_x x (mu k).1 := by
  have hev : deriv (beamEvalExt (∑ k : Fin r, c k • RKHS.scalarKer beamSubmodule
        ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩)) =ᶠ[𝓝 x]
      fun y ↦ ∑ k : Fin r, c k * beamKernelDerivX y (mu k).1 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ beamEvalExt_lincomb_deriv c mu hy
  have hhd : HasDerivAt (fun y ↦ ∑ k : Fin r, c k * beamKernelDerivX y (mu k).1)
      (∑ k : Fin r, c k * beamKernelDerivX_second_x x (mu k).1) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk := hasDerivAt_beamKernelDerivX_comp (hasDerivAt_id' x) (hasDerivAt_const x (mu k).1)
    rw [mul_one, mul_zero, add_zero] at hk; exact hk.const_mul (c k)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hhd.congr_of_eventuallyEq hev).deriv

private lemma starProjection_eq_sum_beamGalerkinCoeffs {r : ℕ} (G : beamSubmodule)
    {mu : Fin r → Ioo (0 : ℝ) 1} (hmu : Function.Injective mu) :
    (beamGalerkinSubspace mu).starProjection G =
      ∑ k : Fin r, beamGalerkinCoeffs G mu k • RKHS.scalarKer beamSubmodule
        ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩ := by
  let muIcc : Fin r → Icc (0 : ℝ) 1 := fun k ↦ ⟨(mu k).1, Ioo_subset_Icc_self (mu k).2⟩
  let c : Fin r → ℝ := beamGalerkinCoeffs G mu
  let Gr : beamSubmodule := ∑ k : Fin r, c k • RKHS.scalarKer beamSubmodule (muIcc k)
  have hGr_mem : Gr ∈ beamGalerkinSubspace mu :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hunit : IsUnit (beamGalerkinMatrix mu).det :=
    (beamGalerkinMatrix_posDef hmu).det_pos.ne'.isUnit
  have hsys : beamGalerkinMatrix mu *ᵥ c = fun k ↦ G (muIcc k) := by
    dsimp only [c, beamGalerkinCoeffs]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hmul : ∀ k : Fin r, (beamGalerkinMatrix mu *ᵥ c) k =
      beamBilinear Gr (RKHS.scalarKer beamSubmodule (muIcc k)) := fun k ↦ by
    rw [Matrix.mulVec, dotProduct, beamBilinear_def]
    change ∑ j : Fin r, beamBilinear (RKHS.scalarKer beamSubmodule (muIcc j))
        (RKHS.scalarKer beamSubmodule (muIcc k)) * c j = ⟪Gr, _⟫_ℝ
    rw [sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, beamBilinear_def]; ring
  change (beamGalerkinSubspace mu).starProjection G = Gr
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hGr_mem fun w hw ↦ ?_
  rw [beamGalerkinSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨d, rfl⟩ := hw; rw [inner_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [inner_smul_right, inner_sub_left]
  have hfk := congrFun hsys k
  rw [hmul k, beamBilinear_def] at hfk
  have hGk : ⟪G, RKHS.scalarKer beamSubmodule (muIcc k)⟫_ℝ = G (muIcc k) := by
    rw [RKHS.inner_scalarKer_right, starRingEnd_apply, star_trivial]
  rw [hfk, hGk, sub_self, mul_zero]

private lemma eventually_injective_beamPerturbNodes {r : ℕ}
    {lam : Fin r → Ioo (0 : ℝ) 1} (hlam : Function.Injective lam) (i : Fin r) :
    ∀ᶠ t in 𝓝 (lam i).1, Function.Injective (beamPerturbNodes lam i t) := by
  classical
  have hne : ∀ k : Fin r, ∀ᶠ t in 𝓝 (lam i).1, k ≠ i → t ≠ (lam k).1 := fun k ↦ by
    by_cases hki : k = i
    · exact Eventually.of_forall fun _ h ↦ absurd hki h
    · exact Filter.Eventually.mono (isOpen_ne.mem_nhds fun heq ↦
        hki (hlam (Subtype.ext heq)).symm) fun t ht _ ↦ ht
  filter_upwards [isOpen_Ioo.mem_nhds (lam i).2, Filter.eventually_all.mpr hne] with t ht hne_t
  intro a b hab
  by_cases hai : a = i <;> by_cases hbi : b = i
  · exact hai.trans hbi.symm
  · have hval : t = (lam b).1 := by
      simpa [beamPerturbNodes, ht, hai, hbi] using congrArg Subtype.val hab
    exact absurd hval (hne_t b hbi)
  · have hval : (lam a).1 = t := by
      simpa [beamPerturbNodes, ht, hai, hbi] using congrArg Subtype.val hab
    exact absurd hval.symm (hne_t a hai)
  · have hval : lam a = lam b := by
      simpa [beamPerturbNodes, ht, hai, hbi] using hab
    exact hlam hval

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (t₀ : ℝ) (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) t₀) :
    DifferentiableAt ℝ (fun t ↦ ∏ a ∈ s, f a t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma differentiableAt_beamKernelFun_left {s t₀ : ℝ} (hne : t₀ ≠ s) :
    DifferentiableAt ℝ (fun t ↦ beamKernelFun t s) t₀ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : (fun t ↦ beamKernelFun t s) =ᶠ[𝓝 t₀]
        fun t ↦ (1 / 2 : ℝ) * t ^ 2 * s - (1 / 6 : ℝ) * t ^ 3 := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      simp [beamKernelFun_def, min_eq_left ht.le, max_eq_right ht.le]
    have hd :
        DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 * s - (1 / 6 : ℝ) * t ^ 3) t₀ := by
      fun_prop
    exact hd.congr_of_eventuallyEq hev
  · have hev : (fun t ↦ beamKernelFun t s) =ᶠ[𝓝 t₀]
        fun t ↦ (1 / 2 : ℝ) * s ^ 2 * t - (1 / 6 : ℝ) * s ^ 3 := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      simp [beamKernelFun_def, min_eq_right ht.le, max_eq_left ht.le]
    have hd :
        DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * t - (1 / 6 : ℝ) * s ^ 3) t₀ := by
      fun_prop
    exact hd.congr_of_eventuallyEq hev

private lemma differentiableAt_beamGalerkinMatrix_entry {r : ℕ}
    {lam : Fin r → Ioo (0 : ℝ) 1} (hlam : Function.Injective lam) (i k l : Fin r) :
    DifferentiableAt ℝ (fun t ↦ beamGalerkinMatrix (beamPerturbNodes lam i t) k l) (lam i).1 := by
  classical
  let t₀ := (lam i).1
  by_cases hki : k = i <;> by_cases hli : l = i
  · subst k l
    have hev : (fun t ↦ beamGalerkinMatrix (beamPerturbNodes lam i t) i i) =ᶠ[𝓝 t₀]
        fun t ↦ (1 / 3 : ℝ) * t ^ 3 := by
      filter_upwards [isOpen_Ioo.mem_nhds (lam i).2] with t ht
      rw [beamGalerkinMatrix_apply]
      simp [beamPerturbNodes, ht, beamKernelFun_def, min_self, max_self]; ring
    have hd : DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 3 : ℝ) * t ^ 3) t₀ := by fun_prop
    exact hd.congr_of_eventuallyEq hev
  · subst k
    have hne : t₀ ≠ (lam l).1 := fun heq ↦ hli (hlam (Subtype.ext heq)).symm
    have hev : (fun t ↦ beamGalerkinMatrix (beamPerturbNodes lam i t) i l) =ᶠ[𝓝 t₀]
        fun t ↦ beamKernelFun t (lam l).1 := by
      filter_upwards [isOpen_Ioo.mem_nhds (lam i).2] with t ht
      rw [beamGalerkinMatrix_apply]; simp [beamPerturbNodes, ht, hli]
    exact (differentiableAt_beamKernelFun_left hne).congr_of_eventuallyEq hev
  · subst l
    have hne : t₀ ≠ (lam k).1 := fun heq ↦ hki (hlam (Subtype.ext heq)).symm
    have hev : (fun t ↦ beamGalerkinMatrix (beamPerturbNodes lam i t) k i) =ᶠ[𝓝 t₀]
        fun t ↦ beamKernelFun t (lam k).1 := by
      filter_upwards [isOpen_Ioo.mem_nhds (lam i).2] with t ht
      rw [beamGalerkinMatrix_apply, beamKernelFun_symm]; simp [beamPerturbNodes, ht, hki]
    exact (differentiableAt_beamKernelFun_left hne).congr_of_eventuallyEq hev
  · have hev : (fun t ↦ beamGalerkinMatrix (beamPerturbNodes lam i t) k l) =ᶠ[𝓝 t₀]
        fun _ ↦ beamKernelFun (lam k).1 (lam l).1 := by
      filter_upwards [isOpen_Ioo.mem_nhds (lam i).2] with t ht
      rw [beamGalerkinMatrix_apply]; simp [beamPerturbNodes, ht, hki, hli]
    exact (differentiableAt_const _).congr_of_eventuallyEq hev

private lemma differentiableAt_matrix_det {r : ℕ} (M : ℝ → Matrix (Fin r) (Fin r) ℝ) (t₀ : ℝ)
    (hM : ∀ k l : Fin r, DifferentiableAt ℝ (fun t ↦ M t k l) t₀) :
    DifferentiableAt ℝ (fun t ↦ (M t).det) t₀ := by
  have hdet : (fun t ↦ (M t).det) =
      fun t ↦ ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin r, M t (σ a) a := by
    ext t; simp [Matrix.det_apply']
  rw [hdet]
  refine DifferentiableAt.fun_sum fun σ _ ↦ (differentiableAt_finset_prod Finset.univ
    (fun a t ↦ M t (σ a) a) t₀ fun a _ ↦ hM (σ a) a).const_mul _

private lemma differentiableAt_beamGalerkinCoeffs {r : ℕ} (G : ℝ → ℝ)
    (hG : ContDiffOn ℝ 4 G (Icc (0 : ℝ) 1)) (h0 : G 0 = 0)
    (h1 : iteratedDerivWithin 1 G (Icc (0 : ℝ) 1) 0 = 0)
    {lam : Fin r → Ioo (0 : ℝ) 1} (hlam : Function.Injective lam) (i k : Fin r) :
    let Ge := beamOfContDiffOn G (hG.of_le (by norm_num)) h0 h1
    DifferentiableAt ℝ (fun t ↦ beamGalerkinCoeffs Ge (beamPerturbNodes lam i t) k) (lam i).1 := by
  classical
  intro Ge
  let t₀ := (lam i).1
  let M : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ beamGalerkinMatrix (beamPerturbNodes lam i t)
  have hM : ∀ a b : Fin r, DifferentiableAt ℝ (fun t ↦ M t a b) t₀ :=
    differentiableAt_beamGalerkinMatrix_entry hlam i
  have hdet : DifferentiableAt ℝ (fun t ↦ (M t).det) t₀ := differentiableAt_matrix_det M t₀ hM
  have hpert0 : beamPerturbNodes lam i t₀ = lam := by
    ext a; by_cases hai : a = i <;> simp [beamPerturbNodes, (lam i).2, hai, t₀]
  have hdet_ne : (M t₀).det ≠ 0 := by
    change (beamGalerkinMatrix (beamPerturbNodes lam i t₀)).det ≠ 0
    rw [hpert0]; exact (beamGalerkinMatrix_posDef hlam).det_pos.ne'
  have hinv_entry : ∀ a b : Fin r, DifferentiableAt ℝ (fun t ↦ (M t)⁻¹ a b) t₀ := fun a b ↦ by
    have heq : (fun t ↦ (M t)⁻¹ a b) =
        fun t ↦ (M t).det⁻¹ * ((M t).updateRow b (Pi.single a 1)).det := by
      ext t; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
        Matrix.adjugate_apply]
    rw [heq]
    refine (hdet.inv hdet_ne).mul (differentiableAt_matrix_det _ t₀ fun u v ↦ ?_)
    by_cases hub : u = b
    · subst hub; simp_rw [Matrix.updateRow_self]; exact differentiableAt_const _
    · simp_rw [Matrix.updateRow_ne hub]; exact hM u v
  have hrhs_diff : ∀ l : Fin r, DifferentiableAt ℝ
      (fun t ↦ Ge ⟨(beamPerturbNodes lam i t l).1,
        Ioo_subset_Icc_self (beamPerturbNodes lam i t l).2⟩) t₀ := fun l ↦ by
    by_cases hli : l = i
    · subst hli
      have hev : (fun t ↦ Ge ⟨(beamPerturbNodes lam l t l).1,
          Ioo_subset_Icc_self (beamPerturbNodes lam l t l).2⟩) =ᶠ[𝓝 t₀] G := by
        filter_upwards [isOpen_Ioo.mem_nhds (lam l).2] with t ht
        have hpt : beamPerturbNodes lam l t l = ⟨t, ht⟩ := by simp [beamPerturbNodes, ht]
        simp_rw [hpt]; exact beamOfContDiffOn_apply _ _ _ _ _
      have hG_diff : DifferentiableAt ℝ G t₀ :=
        ((hG t₀ (Ioo_subset_Icc_self (lam l).2)).contDiffAt
          (Icc_mem_nhds (lam l).2.1 (lam l).2.2)).differentiableAt (by norm_num)
      exact hG_diff.congr_of_eventuallyEq hev
    · have hev : (fun t ↦ Ge ⟨(beamPerturbNodes lam i t l).1,
          Ioo_subset_Icc_self (beamPerturbNodes lam i t l).2⟩) =ᶠ[𝓝 t₀]
          fun _ ↦ Ge ⟨(lam l).1, Ioo_subset_Icc_self (lam l).2⟩ := by
        filter_upwards [isOpen_Ioo.mem_nhds (lam i).2] with t ht
        have hpt : beamPerturbNodes lam i t l = lam l := by simp [beamPerturbNodes, ht, hli]
        simp_rw [hpt]
      exact (differentiableAt_const _).congr_of_eventuallyEq hev
  have hmulvec : (fun t ↦ beamGalerkinCoeffs Ge (beamPerturbNodes lam i t) k) =
      fun t ↦ ∑ l : Fin r, (M t)⁻¹ k l * Ge ⟨(beamPerturbNodes lam i t l).1,
        Ioo_subset_Icc_self (beamPerturbNodes lam i t l).2⟩ := by
    ext t; simp [beamGalerkinCoeffs, Matrix.mulVec, dotProduct, M]
  rw [hmulvec]
  exact DifferentiableAt.fun_sum fun l _ ↦ (hinv_entry k l).mul (hrhs_diff l)

/-- Sharp repaired Jacobian formula for `thm:dwr` (`experiments.tex:1118-1122`):
under distinct interior centers `λ̃ ∈ Ω_≠^r`, off-diagonal entries equal `-(∂/∂λ_i G_r')(λ_j)`,
while diagonal entries equal `G''(λ_j) - G_r''(λ_j) - (∂/∂λ_j G_r')(λ_j)` with
`G''(λ_j) = ∫_{λ_j}^1 F(x)(x - λ_j) dx`. -/
theorem thm_dwr_jacobian_repaired {r : ℕ} (G F : ℝ → ℝ)
    (hG : ContDiffOn ℝ 4 G (Icc (0 : ℝ) 1)) (h0 : G 0 = 0)
    (h1 : iteratedDerivWithin 1 G (Icc (0 : ℝ) 1) 0 = 0)
    (h2 : iteratedDerivWithin 2 G (Icc (0 : ℝ) 1) 1 = 0)
    (h3 : iteratedDerivWithin 3 G (Icc (0 : ℝ) 1) 1 = 0)
    (hF : ∀ x ∈ Ioo (0 : ℝ) 1, iteratedDerivWithin 4 G (Icc (0 : ℝ) 1) x = F x)
    {lam : Fin r → Ioo (0 : ℝ) 1} (hlam : Function.Injective lam) (i j : Fin r) :
    let Ge := beamOfContDiffOn G (hG.of_le (by norm_num)) h0 h1
    let Gr := (beamGalerkinSubspace lam).starProjection Ge
    let t₀ := (lam i).1
    (i ≠ j →
      HasDerivAt (fun t ↦ beamEquibFun Ge (beamPerturbNodes lam i t) j)
        (-deriv (fun t ↦ beamProjDerivX Ge (beamPerturbNodes lam i t) (lam j).1) t₀) t₀) ∧
    (i = j →
      HasDerivAt (fun t ↦ beamEquibFun Ge (beamPerturbNodes lam i t) i)
        (iteratedDeriv 2 G t₀ - iteratedDeriv 2 (beamEvalExt Gr) t₀ -
          deriv (fun t ↦ beamProjDerivX Ge (beamPerturbNodes lam i t) t₀) t₀) t₀) ∧
    (iteratedDeriv 2 G t₀ - iteratedDeriv 2 (beamEvalExt Gr) t₀ =
      (∫ x in t₀..1, F x * (x - t₀)) - iteratedDeriv 2 (beamEvalExt Gr) t₀) := by
  classical
  intro Ge Gr t₀
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := (lam i).2
  let c : Fin r → ℝ → ℝ := fun k t ↦ beamGalerkinCoeffs Ge (beamPerturbNodes lam i t) k
  have hc_diff : ∀ k : Fin r, DifferentiableAt ℝ (c k) t₀ :=
    differentiableAt_beamGalerkinCoeffs G hG h0 h1 hlam i
  have hc_proj : ∀ᶠ t in 𝓝 t₀,
      (beamGalerkinSubspace (beamPerturbNodes lam i t)).starProjection Ge =
        ∑ k : Fin r, c k t • RKHS.scalarKer beamSubmodule
          ⟨(beamPerturbNodes lam i t k).1,
            Ioo_subset_Icc_self (beamPerturbNodes lam i t k).2⟩ := by
    filter_upwards [eventually_injective_beamPerturbNodes hlam i] with t hinj
    exact starProjection_eq_sum_beamGalerkinCoeffs Ge hinj
  let param : ℝ → ℝ → ℝ := fun x t ↦
    ∑ k : Fin r, c k t * beamKernelDerivX x (if k = i then t else (lam k).1)
  have hparam_eq : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Ioo (0 : ℝ) 1,
      beamProjDerivX Ge (beamPerturbNodes lam i t) y = param y t := by
    filter_upwards [hc_proj, isOpen_Ioo.mem_nhds ht₀] with t hpt ht y hy
    rw [beamProjDerivX_def, hpt, beamEvalExt_lincomb_deriv (c · t) (beamPerturbNodes lam i t) hy]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i <;> simp [beamPerturbNodes, ht, hki]
  have hd_param : ∀ x : ℝ,
      HasDerivAt (fun t ↦ param x t)
        (∑ k : Fin r, deriv (c k) t₀ * beamKernelDerivX x (lam k).1 + c i t₀ * min x t₀) t₀ := by
    intro x
    have heach : ∀ k : Fin r,
        HasDerivAt (fun t ↦ c k t * beamKernelDerivX x (if k = i then t else (lam k).1))
          (deriv (c k) t₀ * beamKernelDerivX x (lam k).1 +
            (if k = i then c i t₀ * min x t₀ else 0)) t₀ := fun k ↦ by
      by_cases hki : k = i
      · have hk := hasDerivAt_beamKernelDerivX_comp (hasDerivAt_const t₀ x) (hasDerivAt_id' t₀)
        convert (hc_diff k).hasDerivAt.fun_mul hk using 1
        · ext t; simp [hki]
        · simp [hki, t₀]
      · simpa [hki] using (hc_diff k).hasDerivAt.mul_const (beamKernelDerivX x (lam k).1)
    exact (HasDerivAt.fun_sum fun k _ ↦ heach k).congr_deriv
      (by rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq'])
  have hd_projDerivX : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ beamProjDerivX Ge (beamPerturbNodes lam i t) y)
        (∑ k : Fin r, deriv (c k) t₀ * beamKernelDerivX y (lam k).1 + c i t₀ * min y t₀) t₀ :=
    fun y hy ↦ (hd_param y).congr_of_eventuallyEq
      (hparam_eq.mono fun _ hpt ↦ hpt y hy)
  refine ⟨?_, ?_, ?_⟩
  · intro hij
    have hconst_val : ∀ᶠ t in 𝓝 t₀,
        beamEquibFun Ge (beamPerturbNodes lam i t) j =
          deriv (beamEvalExt Ge) (lam j).1 -
            beamProjDerivX Ge (beamPerturbNodes lam i t) (lam j).1 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
      rw [beamEquibFun_def, beamProjDerivX_def, show (beamPerturbNodes lam i t j).1 = (lam j).1 by
        simp [beamPerturbNodes, ht, hij.symm]]
    have hdj := hd_projDerivX (lam j).1 (lam j).2
    have hsub := (hasDerivAt_const t₀ (deriv (beamEvalExt Ge) (lam j).1)).fun_sub hdj
    rw [← hdj.deriv, zero_sub] at hsub
    exact hsub.congr_of_eventuallyEq hconst_val
  · rintro rfl
    have hpert0 : beamPerturbNodes lam i t₀ = lam := by
      ext k; by_cases hki : k = i <;> simp [beamPerturbNodes, ht₀, hki, t₀]
    have hc_proj0 : Gr = ∑ k : Fin r, c k t₀ • RKHS.scalarKer beamSubmodule
        ⟨(lam k).1, Ioo_subset_Icc_self (lam k).2⟩ := by
      have h0' := hc_proj.self_of_nhds
      change _ = ∑ k : Fin r, c k t₀ • RKHS.scalarKer beamSubmodule
        ⟨(lam k).1, Ioo_subset_Icc_self (lam k).2⟩
      change (beamGalerkinSubspace (beamPerturbNodes lam i t₀)).starProjection Ge = _ at h0'
      rwa [hpert0] at h0'
    have hGr2 : iteratedDeriv 2 (beamEvalExt Gr) t₀ =
        ∑ k : Fin r, c k t₀ * beamKernelDerivX_second_x t₀ (lam k).1 := by
      rw [hc_proj0]; exact beamEvalExt_lincomb_iteratedDeriv2 (c · t₀) lam ht₀
    have hGe_eq : beamEvalExt Ge =ᶠ[𝓝 t₀] G :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) fun y hy ↦ by
        rw [beamEvalExt_apply_mem Ge (Ioo_subset_Icc_self hy), beamOfContDiffOn_apply]
    have hG2 : HasDerivAt (deriv (beamEvalExt Ge)) (iteratedDeriv 2 G t₀) t₀ := by
      have hU := uniqueDiffOn_Icc zero_lt_one
      have hdiff1 := hG.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hU t₀
        (Ioo_subset_Icc_self ht₀)
      have hd1 : HasDerivAt (iteratedDerivWithin 1 G (Icc (0 : ℝ) 1))
          (iteratedDerivWithin 2 G (Icc (0 : ℝ) 1) t₀) t₀ := by
        nth_rw 2 [iteratedDerivWithin_succ]
        exact hdiff1.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht₀.1 ht₀.2)
      have hev1 : iteratedDerivWithin 1 G (Icc (0 : ℝ) 1) =ᶠ[𝓝 t₀] deriv G :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) fun y hy ↦ by
          have hycd : ContDiffAt ℝ 1 G y :=
            ((hG y (Ioo_subset_Icc_self hy)).contDiffAt (Icc_mem_nhds hy.1 hy.2)).of_le
              (m := 1) (by norm_num)
          rw [iteratedDerivWithin_eq_iteratedDeriv hU hycd (Ioo_subset_Icc_self hy),
            iteratedDeriv_one]
      have ht₀cd : ContDiffAt ℝ 2 G t₀ :=
        ((hG t₀ (Ioo_subset_Icc_self ht₀)).contDiffAt (Icc_mem_nhds ht₀.1 ht₀.2)).of_le
          (m := 2) (by norm_num)
      rw [iteratedDerivWithin_eq_iteratedDeriv hU ht₀cd (Ioo_subset_Icc_self ht₀)] at hd1
      exact hd1.congr_of_eventuallyEq (hGe_eq.deriv.trans hev1.symm)
    have hdiag_model : HasDerivAt (fun t ↦ param t t)
        (iteratedDeriv 2 (beamEvalExt Gr) t₀ +
          deriv (fun t ↦ beamProjDerivX Ge (beamPerturbNodes lam i t) t₀) t₀) t₀ := by
      have heach : ∀ k : Fin r,
          HasDerivAt (fun t ↦ c k t * beamKernelDerivX t (if k = i then t else (lam k).1))
            (deriv (c k) t₀ * beamKernelDerivX t₀ (lam k).1 +
              c k t₀ * (beamKernelDerivX_second_x t₀ (lam k).1 +
                (if k = i then min t₀ t₀ else 0))) t₀ := fun k ↦ by
        by_cases hki : k = i
        · have hk := hasDerivAt_beamKernelDerivX_comp (hasDerivAt_id' t₀) (hasDerivAt_id' t₀)
          convert (hc_diff k).hasDerivAt.fun_mul hk using 1
          · ext t; simp [hki]
          · simp [hki, t₀]
        · have hk := hasDerivAt_beamKernelDerivX_comp (hasDerivAt_id' t₀)
            (hasDerivAt_const t₀ (lam k).1)
          convert (hc_diff k).hasDerivAt.fun_mul hk using 1
          · ext t; simp [hki]
          · simp [hki, t₀]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ heach k
      rw [(hd_projDerivX t₀ ht₀).deriv, hGr2]
      refine hsum.congr_deriv ?_
      simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have heq_val : ∀ᶠ t in 𝓝 t₀,
        beamEquibFun Ge (beamPerturbNodes lam i t) i =
          deriv (beamEvalExt Ge) t - param t t := by
      filter_upwards [hparam_eq, isOpen_Ioo.mem_nhds ht₀] with t hpt ht
      rw [beamEquibFun_def, show (beamPerturbNodes lam i t i).1 = t by
        simp [beamPerturbNodes, ht], ← beamProjDerivX_def, hpt t ht]
    convert (hG2.fun_sub hdiag_model).congr_of_eventuallyEq heq_val using 1
    ring
  · rw [(beamDual2_integral_eq_iteratedDeriv G F hG h2 h3 hF ht₀).2]

/-- Exact clamped--free beam solution for constant load `F(x) = 1`:
`G(x) = x^4 / 24 - x^3 / 6 + x^2 / 4`. -/
def beamUnitLoadSol (x : ℝ) : ℝ := x ^ 4 / 24 - x ^ 3 / 6 + x ^ 2 / 4

theorem beamUnitLoadSol_def (x : ℝ) :
    beamUnitLoadSol x = x ^ 4 / 24 - x ^ 3 / 6 + x ^ 2 / 4 := rfl

theorem beamUnitLoadSol_contDiff : ContDiff ℝ ⊤ beamUnitLoadSol := by
  change ContDiff ℝ ⊤ fun x : ℝ ↦ x ^ 4 / 24 - x ^ 3 / 6 + x ^ 2 / 4; fun_prop

theorem beamUnitLoadSol_derivs :
    (∀ x : ℝ, deriv beamUnitLoadSol x = x ^ 3 / 6 - x ^ 2 / 2 + x / 2) ∧
      (∀ x : ℝ, iteratedDeriv 2 beamUnitLoadSol x = x ^ 2 / 2 - x + 1 / 2) := by
  let g1 : ℝ → ℝ := fun x ↦ x ^ 3 / 6 - x ^ 2 / 2 + x / 2
  have hd0 : ∀ x : ℝ, HasDerivAt beamUnitLoadSol (g1 x) x := fun x ↦
    ((((hasDerivAt_pow 4 x).div_const 24).fun_sub
      ((hasDerivAt_pow 3 x).div_const 6)).fun_add ((hasDerivAt_pow 2 x).div_const 4)).congr_deriv
      (by dsimp only [g1]; ring)
  have hd1 : ∀ x : ℝ, HasDerivAt g1 (x ^ 2 / 2 - x + 1 / 2) x := fun x ↦
    ((((hasDerivAt_pow 3 x).div_const 6).fun_sub
      ((hasDerivAt_pow 2 x).div_const 2)).fun_add ((hasDerivAt_id' x).div_const 2)).congr_deriv
      (by ring)
  have h01 : deriv beamUnitLoadSol = g1 := funext fun x ↦ (hd0 x).deriv
  exact ⟨fun x ↦ congrFun h01 x,
    fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, h01]; exact (hd1 x).deriv⟩

/-- `beamUnitLoadSol` embedded in `beamSubmodule`. -/
def beamUnitLoadElem : beamSubmodule :=
  beamOfContDiffOn beamUnitLoadSol (beamUnitLoadSol_contDiff.contDiffOn.of_le le_top)
    (by norm_num [beamUnitLoadSol])
    (by
      have hd := (beamUnitLoadSol_contDiff.differentiable (by simp) 0).hasDerivAt
      rw [iteratedDerivWithin_one, hd.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)),
        beamUnitLoadSol_derivs.1 0]
      norm_num)

@[simp, grind =]
theorem beamUnitLoadElem_apply (x : Icc (0 : ℝ) 1) :
    beamUnitLoadElem x = beamUnitLoadSol x :=
  beamOfContDiffOn_apply _ _ _ _ x

/-- Explicit 1-center Galerkin projection `G_1(·; λ) = (λ/8 - 1/2 + 3/(4λ)) ξ_λ` for
`beamUnitLoadElem`. -/
theorem beamUnitLoad_r1_proj (lam : Ioo (0 : ℝ) 1) :
    (beamGalerkinSubspace (fun _ : Fin 1 ↦ lam)).starProjection beamUnitLoadElem =
      (lam.1 / 8 - 1 / 2 + 3 / (4 * lam.1)) •
        beamKer ⟨lam.1, Ioo_subset_Icc_self lam.2⟩ := by
  let lamIcc : Icc (0 : ℝ) 1 := ⟨lam.1, Ioo_subset_Icc_self lam.2⟩
  let c0 : ℝ := lam.1 / 8 - 1 / 2 + 3 / (4 * lam.1)
  have hmem : c0 • beamKer lamIcc ∈ beamGalerkinSubspace (fun _ : Fin 1 ↦ lam) := by
    rw [← scalarKer_beamSubmodule_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  rw [beamGalerkinSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨d, rfl⟩ := hw
  rw [Fin.sum_univ_one, inner_smul_right, scalarKer_beamSubmodule_eq, inner_sub_left,
    inner_smul_left, starRingEnd_apply, star_trivial]
  have h1 : ⟪beamUnitLoadElem, beamKer lamIcc⟫_ℝ = beamUnitLoadSol lam.1 := by
    rw [← scalarKer_beamSubmodule_eq, RKHS.inner_scalarKer_right, starRingEnd_apply, star_trivial]
    exact beamUnitLoadElem_apply lamIcc
  have h2 : ⟪beamKer lamIcc, beamKer lamIcc⟫_ℝ = lam.1 ^ 3 / 3 := by
    rw [← scalarKer_beamSubmodule_eq, RKHS.inner_scalarKer_left, scalarKer_beamSubmodule_apply,
      beamKernelFun_def, min_self, max_self]
    ring
  rw [h1, h2, beamUnitLoadSol_def]
  have hzero : lam.1 ^ 4 / 24 - lam.1 ^ 3 / 6 + lam.1 ^ 2 / 4 - c0 * (lam.1 ^ 3 / 3) = 0 := by
    dsimp only [c0]; field_simp [lam.2.1.ne']; ring
  rw [hzero, mul_zero]

/-- Explicit equilibrium function `beamEquibFun beamUnitLoadElem (fun _ ↦ λ) 0 =
(5/48) λ^3 - (1/4) λ^2 + (1/8) λ`. -/
theorem beamUnitLoad_r1_equibFun (lam : Ioo (0 : ℝ) 1) :
    beamEquibFun beamUnitLoadElem (fun _ : Fin 1 ↦ lam) 0 =
      (5 / 48 : ℝ) * lam.1 ^ 3 - (1 / 4 : ℝ) * lam.1 ^ 2 + (1 / 8 : ℝ) * lam.1 := by
  have hevG : beamEvalExt beamUnitLoadElem =ᶠ[𝓝 lam.1] beamUnitLoadSol :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds lam.2) fun y hy ↦ by
      rw [beamEvalExt_apply_mem _ (Ioo_subset_Icc_self hy), beamUnitLoadElem_apply]
  have hG' : deriv (beamEvalExt beamUnitLoadElem) lam.1 =
      lam.1 ^ 3 / 6 - lam.1 ^ 2 / 2 + lam.1 / 2 := by
    rw [hevG.deriv_eq, beamUnitLoadSol_derivs.1]
  have hsum : (beamGalerkinSubspace (fun _ : Fin 1 ↦ lam)).starProjection beamUnitLoadElem =
      ∑ k : Fin 1, (fun _ : Fin 1 ↦ lam.1 / 8 - 1 / 2 + 3 / (4 * lam.1)) k •
        RKHS.scalarKer beamSubmodule ⟨lam.1, Ioo_subset_Icc_self lam.2⟩ := by
    rw [beamUnitLoad_r1_proj, Fin.sum_univ_one, scalarKer_beamSubmodule_eq]
  have hGr' : deriv (beamEvalExt
      ((beamGalerkinSubspace (fun _ : Fin 1 ↦ lam)).starProjection beamUnitLoadElem)) lam.1 =
      (lam.1 / 8 - 1 / 2 + 3 / (4 * lam.1)) * ((1 / 2 : ℝ) * lam.1 ^ 2) := by
    rw [hsum, beamEvalExt_lincomb_deriv _ _ lam.2, Fin.sum_univ_one]
    simp only [beamKernelDerivX, le_refl, ↓reduceIte]; ring
  rw [beamEquibFun_def, hG', hGr']; field_simp [lam.2.1.ne']; ring

/-- Erratum 4 counterexample (`thm:dwr`, `experiments.tex:1118-1122`): for `r = 1`, `F(x) = 1`,
and `λ = 1/2`, the true diagonal derivative of the equilibrium function is `-3 / 64`, whereas
`G''(1/2) - G_1''(1/2) = 1 / 8`, and `-3 / 64 ≠ 1 / 8`. -/
theorem dwr_diag_jacobian_counterexample :
    let hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    let lamHalf : Fin 1 → Ioo (0 : ℝ) 1 := fun _ ↦ ⟨1 / 2, hhalf⟩
    let D0 : ℝ → ℝ := fun t ↦
      if ht : t ∈ Ioo (0 : ℝ) 1 then
        beamEquibFun beamUnitLoadElem (fun _ : Fin 1 ↦ ⟨t, ht⟩) 0 else 0
    let G1 := (beamGalerkinSubspace lamHalf).starProjection beamUnitLoadElem
    deriv D0 (1 / 2) = -3 / 64 ∧
      iteratedDeriv 2 beamUnitLoadSol (1 / 2) - iteratedDeriv 2 (beamEvalExt G1) (1 / 2) = 1 / 8 ∧
      deriv D0 (1 / 2) ≠
        iteratedDeriv 2 beamUnitLoadSol (1 / 2) - iteratedDeriv 2 (beamEvalExt G1) (1 / 2) := by
  intro hhalf lamHalf D0 G1
  have hev : D0 =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun t : ℝ ↦ (5 / 48 : ℝ) * t ^ 3 - (1 / 4 : ℝ) * t ^ 2 + (1 / 8 : ℝ) * t :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hhalf) fun t ht ↦ by
      simp only [D0, ht, ↓reduceDIte]; exact beamUnitLoad_r1_equibFun ⟨t, ht⟩
  have hd_poly : HasDerivAt
      (fun t : ℝ ↦ (5 / 48 : ℝ) * t ^ 3 - (1 / 4 : ℝ) * t ^ 2 + (1 / 8 : ℝ) * t)
      (-3 / 64) (1 / 2) :=
    ((((hasDerivAt_pow 3 (1 / 2 : ℝ)).const_mul (5 / 48)).fun_sub
      ((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul (1 / 4))).fun_add
      ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul (1 / 8))).congr_deriv (by norm_num)
  have hD0 : deriv D0 (1 / 2) = -3 / 64 := (hd_poly.congr_of_eventuallyEq hev).deriv
  have hG2 : iteratedDeriv 2 beamUnitLoadSol (1 / 2) = 1 / 8 := by
    rw [beamUnitLoadSol_derivs.2]; norm_num
  have hGr2 : iteratedDeriv 2 (beamEvalExt G1) (1 / 2) = 0 := by
    have hsum : G1 = ∑ k : Fin 1, (fun _ : Fin 1 ↦ (17 / 16 : ℝ)) k •
        RKHS.scalarKer beamSubmodule ⟨(lamHalf k).1, Ioo_subset_Icc_self (lamHalf k).2⟩ := by
      rw [Fin.sum_univ_one, show G1 = _ from beamUnitLoad_r1_proj ⟨1 / 2, hhalf⟩,
        scalarKer_beamSubmodule_eq]
      norm_num
    rw [hsum, beamEvalExt_lincomb_iteratedDeriv2 _ lamHalf hhalf, Fin.sum_univ_one]
    simp [beamKernelDerivX_second_x, lamHalf]
  refine ⟨hD0, by rw [hG2, hGr2]; norm_num, by rw [hD0, hG2, hGr2]; norm_num⟩

private lemma beamUnitLoadSol_h2 :
    iteratedDerivWithin 2 beamUnitLoadSol (Icc (0 : ℝ) 1) 1 = 0 := by
  have hU := uniqueDiffOn_Icc zero_lt_one
  have hd2 : ContDiffAt ℝ 2 beamUnitLoadSol 1 :=
    (beamUnitLoadSol_contDiff.contDiffAt.of_le (le_top : (2 : WithTop ℕ∞) ≤ ⊤))
  rw [iteratedDerivWithin_eq_iteratedDeriv hU hd2 (right_mem_Icc.mpr zero_le_one),
    beamUnitLoadSol_derivs.2 1]
  norm_num

private lemma beamUnitLoadSol_h3 :
    iteratedDerivWithin 3 beamUnitLoadSol (Icc (0 : ℝ) 1) 1 = 0 := by
  have hU := uniqueDiffOn_Icc zero_lt_one
  have hd3 : ContDiffAt ℝ 3 beamUnitLoadSol 1 :=
    (beamUnitLoadSol_contDiff.contDiffAt.of_le (le_top : (3 : WithTop ℕ∞) ≤ ⊤))
  have h2' : deriv (fun x : ℝ ↦ x ^ 2 / 2 - x + 1 / 2) 1 = 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x + 1 / 2) 0 1 :=
      ((((hasDerivAt_pow 2 (1 : ℝ)).div_const 2).fun_sub
        (hasDerivAt_id' (1 : ℝ))).fun_add (hasDerivAt_const (1 : ℝ) (1 / 2 : ℝ))).congr_deriv
        (by norm_num)
    exact hd.deriv
  rw [iteratedDerivWithin_eq_iteratedDeriv hU hd3 (right_mem_Icc.mpr zero_le_one),
    iteratedDeriv_succ, show iteratedDeriv 2 beamUnitLoadSol =
      fun x : ℝ ↦ x ^ 2 / 2 - x + 1 / 2 from funext beamUnitLoadSol_derivs.2, h2']

private lemma beamUnitLoadSol_hF : ∀ x ∈ Ioo (0 : ℝ) 1,
    iteratedDerivWithin 4 beamUnitLoadSol (Icc (0 : ℝ) 1) x = (1 : ℝ) := by
  intro x hx
  have hU := uniqueDiffOn_Icc zero_lt_one
  have hd4 : ContDiffAt ℝ 4 beamUnitLoadSol x :=
    (beamUnitLoadSol_contDiff.contDiffAt.of_le (le_top : (4 : WithTop ℕ∞) ≤ ⊤))
  have h3fun : iteratedDeriv 3 beamUnitLoadSol = fun y : ℝ ↦ y - 1 := funext fun y ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 beamUnitLoadSol =
      fun z : ℝ ↦ z ^ 2 / 2 - z + 1 / 2 from funext beamUnitLoadSol_derivs.2]
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2 - z + 1 / 2) (y - 1) y :=
      ((((hasDerivAt_pow 2 y).div_const 2).fun_sub
        (hasDerivAt_id' y)).fun_add (hasDerivAt_const y (1 / 2 : ℝ))).congr_deriv (by ring)
    exact hd.deriv
  rw [iteratedDerivWithin_eq_iteratedDeriv hU hd4 (Ioo_subset_Icc_self hx),
    iteratedDeriv_succ, h3fun]
  exact ((hasDerivAt_id' x).sub_const (1 : ℝ)).deriv

/-- Verification of the sharp repaired diagonal Jacobian formula `thm_dwr_jacobian_repaired` on the
Erratum 4 witness (`r = 1`, `F = 1`, `λ = 1/2`): `1/8 - 0 - 11/64 = -3/64`. -/
theorem dwr_diag_jacobian_repaired_unitLoad :
    let hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    let lamHalf : Fin 1 → Ioo (0 : ℝ) 1 := fun _ ↦ ⟨1 / 2, hhalf⟩
    let G1 := (beamGalerkinSubspace lamHalf).starProjection beamUnitLoadElem
    HasDerivAt (fun t ↦ beamEquibFun beamUnitLoadElem (beamPerturbNodes lamHalf 0 t) 0)
      (iteratedDeriv 2 beamUnitLoadSol (1 / 2) - iteratedDeriv 2 (beamEvalExt G1) (1 / 2) -
        deriv (fun t ↦ beamProjDerivX beamUnitLoadElem (beamPerturbNodes lamHalf 0 t) (1 / 2))
          (1 / 2)) (1 / 2) ∧
      deriv (fun t ↦ beamProjDerivX beamUnitLoadElem (beamPerturbNodes lamHalf 0 t) (1 / 2))
        (1 / 2) = 11 / 64 ∧
      iteratedDeriv 2 beamUnitLoadSol (1 / 2) - iteratedDeriv 2 (beamEvalExt G1) (1 / 2) -
        deriv (fun t ↦ beamProjDerivX beamUnitLoadElem (beamPerturbNodes lamHalf 0 t) (1 / 2))
          (1 / 2) = -3 / 64 := by
  intro hhalf lamHalf G1
  have hG4 : ContDiffOn ℝ 4 beamUnitLoadSol (Icc (0 : ℝ) 1) :=
    beamUnitLoadSol_contDiff.contDiffOn.of_le le_top
  have h0 : beamUnitLoadSol 0 = 0 := by norm_num [beamUnitLoadSol]
  have h1 : iteratedDerivWithin 1 beamUnitLoadSol (Icc (0 : ℝ) 1) 0 = 0 := by
    have hd := (beamUnitLoadSol_contDiff.differentiable (by simp) 0).hasDerivAt
    rw [iteratedDerivWithin_one, hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)),
      beamUnitLoadSol_derivs.1 0]
    norm_num
  have hGe : beamOfContDiffOn beamUnitLoadSol (hG4.of_le (by norm_num)) h0 h1 =
      beamUnitLoadElem := by
    apply RKHS.ext; intro x; simp
  have hlam : Function.Injective lamHalf := fun a b _ ↦ Subsingleton.elim a b
  have hrep := (thm_dwr_jacobian_repaired beamUnitLoadSol (fun _ ↦ 1) hG4 h0 h1
    beamUnitLoadSol_h2 beamUnitLoadSol_h3 beamUnitLoadSol_hF hlam 0 0).2.1 rfl
  have hderiv_param :
      deriv (fun t ↦ beamProjDerivX beamUnitLoadElem (beamPerturbNodes lamHalf 0 t) (1 / 2))
        (1 / 2) = 11 / 64 := by
    have hev : (fun t ↦ beamProjDerivX beamUnitLoadElem (beamPerturbNodes lamHalf 0 t) (1 / 2)) =ᶠ[
        𝓝 (1 / 2 : ℝ)]
        fun t ↦ (t / 8 - 1 / 2 + 3 / (4 * t)) * beamKernelDerivX (1 / 2) t := by
      filter_upwards [isOpen_Ioo.mem_nhds hhalf] with t ht
      have hpert : beamPerturbNodes lamHalf 0 t = fun _ : Fin 1 ↦ ⟨t, ht⟩ := by
        ext k; fin_cases k; simp [beamPerturbNodes, ht]
      have hsum : (beamGalerkinSubspace (beamPerturbNodes lamHalf 0 t)).starProjection
            beamUnitLoadElem =
          ∑ k : Fin 1, (fun _ : Fin 1 ↦ t / 8 - 1 / 2 + 3 / (4 * t)) k •
            RKHS.scalarKer beamSubmodule ⟨(beamPerturbNodes lamHalf 0 t k).1,
              Ioo_subset_Icc_self (beamPerturbNodes lamHalf 0 t k).2⟩ := by
        rw [hpert, beamUnitLoad_r1_proj ⟨t, ht⟩, Fin.sum_univ_one, scalarKer_beamSubmodule_eq]
      rw [beamProjDerivX_def, hsum, beamEvalExt_lincomb_deriv _ _ hhalf, Fin.sum_univ_one,
        show (beamPerturbNodes lamHalf 0 t 0).1 = t by simp [beamPerturbNodes, ht]]
    have hdc : HasDerivAt (fun t : ℝ ↦ t / 8 - 1 / 2 + 3 / (4 * t)) (-23 / 8) (1 / 2) := by
      have h3' : HasDerivAt (fun t : ℝ ↦ (3 / 4 : ℝ) * t⁻¹) (-3) (1 / 2) :=
        ((hasDerivAt_inv (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_mul (3 / 4 : ℝ)).congr_deriv
          (by norm_num)
      rw [show (fun t : ℝ ↦ t / 8 - 1 / 2 + 3 / (4 * t)) =
          fun t : ℝ ↦ t / 8 - 1 / 2 + (3 / 4 : ℝ) * t⁻¹ from funext fun t ↦ by ring]
      exact ((((hasDerivAt_id' (1 / 2 : ℝ)).div_const 8).sub_const (1 / 2 : ℝ)).add h3').congr_deriv
        (by norm_num)
    have hdk := hasDerivAt_beamKernelDerivX_comp (hasDerivAt_const (1 / 2 : ℝ) (1 / 2))
      (hasDerivAt_id' (1 / 2))
    have hmul : HasDerivAt (fun t ↦ (t / 8 - 1 / 2 + 3 / (4 * t)) * beamKernelDerivX (1 / 2) t)
        (11 / 64) (1 / 2) := (hdc.fun_mul hdk).congr_deriv (by
      rw [show (1 / 2 : ℝ) / 8 - 1 / 2 + 3 / (4 * (1 / 2 : ℝ)) = 17 / 16 by norm_num,
        show beamKernelDerivX (1 / 2) (1 / 2) = 1 / 8 by simp [beamKernelDerivX]; norm_num,
        show beamKernelDerivX_second_x (1 / 2) (1 / 2) = 0 by simp [beamKernelDerivX_second_x],
        min_self]
      norm_num)
    exact (hmul.congr_of_eventuallyEq hev).deriv
  have hval := dwr_diag_jacobian_counterexample.2.1
  refine ⟨by simpa only [hGe] using hrep, hderiv_param, ?_⟩
  rw [hderiv_param]; linarith [hval]

/-- Multi-node non-vacuity witness (`r = 2`, `λ̃ = (1/3, 2/3)`, `F = 1`) instantiating
`thm_dwr_jacobian_repaired` for both an off-diagonal entry (`i = 0, j = 1`) and a diagonal entry
(`i = 0, j = 0`), together with the integral identity `∫_{1/3}^1 1 · (x - 1/3) dx = 2/9`. -/
theorem dwr_jacobian_repaired_twoNodes_unitLoad :
    let h13 : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    let h23 : (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    let lam2 : Fin 2 → Ioo (0 : ℝ) 1 := ![⟨1 / 3, h13⟩, ⟨2 / 3, h23⟩]
    let Gr := (beamGalerkinSubspace lam2).starProjection beamUnitLoadElem
    HasDerivAt (fun t ↦ beamEquibFun beamUnitLoadElem (beamPerturbNodes lam2 0 t) 1)
      (-deriv (fun t ↦ beamProjDerivX beamUnitLoadElem (beamPerturbNodes lam2 0 t) (2 / 3))
        (1 / 3)) (1 / 3) ∧
    HasDerivAt (fun t ↦ beamEquibFun beamUnitLoadElem (beamPerturbNodes lam2 0 t) 0)
      (iteratedDeriv 2 beamUnitLoadSol (1 / 3) - iteratedDeriv 2 (beamEvalExt Gr) (1 / 3) -
        deriv (fun t ↦ beamProjDerivX beamUnitLoadElem (beamPerturbNodes lam2 0 t) (1 / 3))
          (1 / 3)) (1 / 3) ∧
    (iteratedDeriv 2 beamUnitLoadSol (1 / 3) - iteratedDeriv 2 (beamEvalExt Gr) (1 / 3) =
      (∫ x in (1 / 3 : ℝ)..1, (1 : ℝ) * (x - 1 / 3)) -
        iteratedDeriv 2 (beamEvalExt Gr) (1 / 3)) := by
  intro h13 h23 lam2 Gr
  have hG4 : ContDiffOn ℝ 4 beamUnitLoadSol (Icc (0 : ℝ) 1) :=
    beamUnitLoadSol_contDiff.contDiffOn.of_le le_top
  have h0 : beamUnitLoadSol 0 = 0 := by norm_num [beamUnitLoadSol]
  have h1 : iteratedDerivWithin 1 beamUnitLoadSol (Icc (0 : ℝ) 1) 0 = 0 := by
    have hd := (beamUnitLoadSol_contDiff.differentiable (by simp) 0).hasDerivAt
    rw [iteratedDerivWithin_one, hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)),
      beamUnitLoadSol_derivs.1 0]
    norm_num
  have hGe : beamOfContDiffOn beamUnitLoadSol (hG4.of_le (by norm_num)) h0 h1 =
      beamUnitLoadElem := by
    apply RKHS.ext; intro x; simp
  have hlam : Function.Injective lam2 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd (congrArg Subtype.val hab) (by norm_num [lam2])
  have hrep01 := thm_dwr_jacobian_repaired beamUnitLoadSol (fun _ ↦ 1) hG4 h0 h1
    beamUnitLoadSol_h2 beamUnitLoadSol_h3 beamUnitLoadSol_hF hlam 0 1
  have hrep00 := thm_dwr_jacobian_repaired beamUnitLoadSol (fun _ ↦ 1) hG4 h0 h1
    beamUnitLoadSol_h2 beamUnitLoadSol_h3 beamUnitLoadSol_hF hlam 0 0
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hlam0 : (lam2 0).1 = 1 / 3 := rfl
  have hlam1 : (lam2 1).1 = 2 / 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hGe, hlam0, hlam1] using hrep01.1 h01
  · simpa only [hGe, hlam0] using hrep00.2.1 rfl
  · simpa only [hGe, hlam0] using hrep00.2.2

end DWRAndErratum4

end Papers.arxiv_2610_28224
