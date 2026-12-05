/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei
   Xia, "Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in
   $\mathbb{C}$", arXiv:2609.02601, https://arxiv.org/abs/2609.02601. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2609_02601.Basic
public import Papers.arxiv_2609_02601.DifferentialIdentities
public import TauCeti.Analysis.Sobolev.Local.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2609_02601.AnnulusGreen
import Papers.arxiv_2609_02601.LogLogSobolev
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Universal Calderón–Zygmund counterexample `u = log(-log|f|²)` at `p = 1` (Theorem 1.4)

Formalization of **Theorem 1.4** of `arXiv:2609.02601`:
1. `u ∈ W^{1,2}_{loc}(Ω)` (via Lemma 3.2) and `u ∉ W^{1,p}_{loc}` near `Z(f)` for every `p > 2`
   (`logLogU_not_memWkpLoc_gt_two`).
2. `g_u ∈ L¹_{loc}(Ω)` (`logLogG_memLpLoc_one`).
3. `Δ u = g_u` in the sense of distributions on `Ω` (`logLogU_hasWeakLaplacianOn`), proved by
   conformal reduction to normal-form annuli and Green's second identity (`AnnulusGreen`).
4. `u ∉ W^{2,1}_{loc}` near `Z(f)` (`logLogU_not_memWkpLoc_one`).
5. Bundled statement `theorem_endpoint_L1_u`.
-/

public noncomputable section

open Complex Filter InnerProductSpace LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Laplacian RealInnerProductSpace Topology

namespace Papers.arxiv_2609_02601

section Helpers

private lemma exists_ne_zero_of_ne {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf_nc : ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ ≠ f z₂) : ∃ z ∈ Ω, f z ≠ 0 := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := hf_nc
  by_cases h1 : f z₁ = 0
  · exact ⟨z₂, hz₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
  · exact ⟨z₁, hz₁, h1⟩

private def wirtingerOfRealFDerivCLM : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (2 : ℝ)⁻¹ • (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) -
    (I • Complex.ofRealCLM).comp (ContinuousLinearMap.apply ℝ ℝ (I : ℂ)))

private lemma wirtingerOfRealFDerivCLM_realFDerivOfWirtinger (w : ℂ) :
    wirtingerOfRealFDerivCLM (realFDerivOfWirtingerCLM w) = w := by
  apply Complex.ext
  · simp [wirtingerOfRealFDerivCLM, realFDerivOfWirtingerCLM_apply, two_smul]
    ring
  · simp [wirtingerOfRealFDerivCLM, realFDerivOfWirtingerCLM_apply, two_smul]
    ring

private lemma wirtingerDeriv_comp_analytic {k g : ℂ → ℂ} {w : ℂ}
    (hk : DifferentiableAt ℝ k (g w)) (hg : DifferentiableAt ℂ g w) :
    TauCeti.wirtingerDeriv (k ∘ g) w 1 =
      TauCeti.wirtingerDeriv k (g w) 1 * deriv g w := by
  have hgR : DifferentiableAt ℝ g w := hg.restrictScalars ℝ
  have h1 : fderiv ℝ (k ∘ g) w 1 = fderiv ℝ k (g w) (deriv g w) := by
    have h := (hk.hasFDerivAt.comp w hgR.hasFDerivAt).fderiv
    change fderiv ℝ (k ∘ g) w = _ at h
    rw [h, ContinuousLinearMap.comp_apply, hg.fderiv_restrictScalars ℝ]
    simp [smul_eq_mul]
  have hI : fderiv ℝ (k ∘ g) w I = fderiv ℝ k (g w) (I • deriv g w) := by
    have h := (hk.hasFDerivAt.comp w hgR.hasFDerivAt).fderiv
    change fderiv ℝ (k ∘ g) w = _ at h
    rw [h, ContinuousLinearMap.comp_apply, hg.fderiv_restrictScalars ℝ]
    simp [smul_eq_mul, mul_comm I]
  rw [TauCeti.wirtingerDeriv_apply, show (I • (1 : ℂ)) = I by simp, h1, hI,
    ← TauCeti.wirtingerDeriv_apply k (g w) (deriv g w),
    TauCeti.wirtingerDeriv_apply_eq_smul_apply_one]
  simp only [smul_eq_mul, mul_comm]

private lemma conjWirtingerDeriv_comp_analytic {k g : ℂ → ℂ} {w : ℂ}
    (hk : DifferentiableAt ℝ k (g w)) (hg : DifferentiableAt ℂ g w) :
    TauCeti.conjWirtingerDeriv (k ∘ g) w 1 =
      star (deriv g w) * TauCeti.conjWirtingerDeriv k (g w) 1 := by
  have hgR : DifferentiableAt ℝ g w := hg.restrictScalars ℝ
  have h1 : fderiv ℝ (k ∘ g) w 1 = fderiv ℝ k (g w) (deriv g w) := by
    have h := (hk.hasFDerivAt.comp w hgR.hasFDerivAt).fderiv
    change fderiv ℝ (k ∘ g) w = _ at h
    rw [h, ContinuousLinearMap.comp_apply, hg.fderiv_restrictScalars ℝ]
    simp [smul_eq_mul]
  have hI : fderiv ℝ (k ∘ g) w I = fderiv ℝ k (g w) (I • deriv g w) := by
    have h := (hk.hasFDerivAt.comp w hgR.hasFDerivAt).fderiv
    change fderiv ℝ (k ∘ g) w = _ at h
    rw [h, ContinuousLinearMap.comp_apply, hg.fderiv_restrictScalars ℝ]
    simp [smul_eq_mul, mul_comm I]
  rw [TauCeti.conjWirtingerDeriv_apply, show (I • (1 : ℂ)) = I by simp, h1, hI,
    ← TauCeti.conjWirtingerDeriv_apply k (g w) (deriv g w),
    TauCeti.conjWirtingerDeriv_apply_eq_conj_smul_apply_one]
  simp only [smul_eq_mul, Complex.star_def]

private lemma laplacian_comp_analytic {φ : ℂ → ℝ} {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : AnalyticOnNhd ℂ g U) {w : ℂ} (hw : w ∈ U) (hφ : ContDiffAt ℝ 2 φ (g w)) :
    Δ (φ ∘ g) w = ‖deriv g w‖ ^ 2 * Δ φ (g w) := by
  let ψ : ℂ → ℂ := fun z ↦ (φ z : ℂ)
  have hψ : ContDiffAt ℝ 2 ψ (g w) := Complex.ofRealCLM.contDiff.contDiffAt.comp (g w) hφ
  have hg_cd : ContDiffAt ℝ 2 g w := ((hg w hw).contDiffAt (n := 2)).restrict_scalars ℝ
  have hcomp_cd : ContDiffAt ℝ 2 (φ ∘ g) w := hφ.comp w hg_cd
  have hcompC_cd : ContDiffAt ℝ 2 (ψ ∘ g) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hcomp_cd
  have hev : (fun y ↦ TauCeti.conjWirtingerDeriv (ψ ∘ g) y 1) =ᶠ[𝓝 w]
      fun y ↦ (Complex.conjCLE ∘ deriv g) y •
        (fun z ↦ TauCeti.conjWirtingerDeriv ψ z 1) (g y) := by
    have hev_g : ∀ᶠ y in 𝓝 w, y ∈ U := hU.mem_nhds hw
    have hev_ψ : ∀ᶠ z in 𝓝 (g w), ContDiffAt ℝ 2 ψ z := hψ.eventually (by simp)
    filter_upwards [hev_g, ((hg w hw).continuousAt.eventually hev_ψ)] with y hyU hyψ
    rw [conjWirtingerDeriv_comp_analytic (hyψ.differentiableAt (by norm_num))
      (hg y hyU).differentiableAt]
    simp [Function.comp_apply, smul_eq_mul]
  have hqc : DifferentiableAt ℝ (Complex.conjCLE ∘ deriv g) w :=
    Complex.conjCLE.differentiableAt.comp w ((hg w hw).deriv.differentiableAt.restrictScalars ℝ)
  have hk : ContDiffAt ℝ 1 (fun z ↦ TauCeti.conjWirtingerDeriv ψ z 1) (g w) :=
    hψ.conjWirtingerDeriv_apply (m := 1) le_rfl 1
  have hkg : DifferentiableAt ℝ (fun y ↦ TauCeti.conjWirtingerDeriv ψ (g y) 1) w :=
    (hk.comp w (hg_cd.of_le (by norm_num))).differentiableAt one_ne_zero
  have hLapC : (Δ (φ ∘ g) w : ℂ) = (‖deriv g w‖ ^ 2 * Δ φ (g w) : ℝ) := by
    rw [← Complex.laplacian_ofReal_comp hcomp_cd,
      show (fun y ↦ ((φ ∘ g) y : ℂ)) = ψ ∘ g from rfl,
      ← Complex.four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian hcompC_cd,
      hev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_smul_apply hqc hkg 1,
      show TauCeti.wirtingerDeriv (Complex.conjCLE ∘ deriv g) w 1 = 0 from
        Complex.wirtingerDeriv_conj_holomorphic (hg w hw).deriv.differentiableAt,
      zero_smul, add_zero,
      show (fun y ↦ TauCeti.conjWirtingerDeriv ψ (g y) 1) =
        (fun z ↦ TauCeti.conjWirtingerDeriv ψ z 1) ∘ g from rfl,
      wirtingerDeriv_comp_analytic (hk.differentiableAt one_ne_zero)
        (hg w hw).differentiableAt]
    simp only [Function.comp_apply, Complex.conjCLE_apply, smul_eq_mul]
    have hmul : starRingEnd ℂ (deriv g w) * deriv g w = ((‖deriv g w‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show 4 * (starRingEnd ℂ (deriv g w) *
          (TauCeti.wirtingerDeriv (fun z ↦ TauCeti.conjWirtingerDeriv ψ z 1) (g w) 1 *
            deriv g w)) =
        (starRingEnd ℂ (deriv g w) * deriv g w) *
          (4 * TauCeti.wirtingerDeriv (fun z ↦ TauCeti.conjWirtingerDeriv ψ z 1) (g w) 1) by
        ring,
      hmul, Complex.four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian hψ,
      Complex.laplacian_ofReal_comp hφ]
    push_cast; ring
  exact Complex.ofReal_injective hLapC

private lemma second_wirtingerDeriv_comp_analytic {k g : ℂ → ℂ} {w : ℂ}
    (hk : ContDiffAt ℝ 2 k (g w)) (hg : AnalyticAt ℂ g w) :
    TauCeti.wirtingerDeriv (fun y ↦ TauCeti.wirtingerDeriv (k ∘ g) y 1) w 1 =
      TauCeti.wirtingerDeriv (fun z ↦ TauCeti.wirtingerDeriv k z 1) (g w) 1 * deriv g w ^ 2 +
        TauCeti.wirtingerDeriv k (g w) 1 * deriv (deriv g) w := by
  have hg_cd : ContDiffAt ℝ 2 g w := (hg.contDiffAt (n := 2)).restrict_scalars ℝ
  have hev : (fun y ↦ TauCeti.wirtingerDeriv (k ∘ g) y 1) =ᶠ[𝓝 w]
      fun y ↦ (deriv g y) • (fun z ↦ TauCeti.wirtingerDeriv k z 1) (g y) := by
    have hev_k : ∀ᶠ z in 𝓝 (g w), ContDiffAt ℝ 2 k z := hk.eventually (by simp)
    filter_upwards [hg.eventually_analyticAt, hg.continuousAt.eventually hev_k] with y hy hyk
    rw [wirtingerDeriv_comp_analytic (hyk.differentiableAt (by norm_num)) hy.differentiableAt]
    simp [smul_eq_mul, mul_comm]
  have hwk_cont : ContDiffAt ℝ 1 (fun z ↦ TauCeti.wirtingerDeriv k z 1) (g w) := by
    have hconj : ContDiffAt ℝ 1 (fun z ↦ TauCeti.conjWirtingerDeriv k z 1) (g w) :=
      hk.conjWirtingerDeriv_apply (m := 1) le_rfl 1
    have hfd : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ k z 1) (g w) :=
      (hk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have heq : (fun z ↦ TauCeti.wirtingerDeriv k z 1) =
        fun z ↦ fderiv ℝ k z 1 - TauCeti.conjWirtingerDeriv k z 1 := funext fun z ↦
      eq_sub_of_add_eq (TauCeti.wirtingerDeriv_add_conjWirtingerDeriv (g := k) (x := z) 1)
    rw [heq]; exact hfd.sub hconj
  have hd1 : DifferentiableAt ℝ (deriv g) w := hg.deriv.differentiableAt.restrictScalars ℝ
  have hd2 : DifferentiableAt ℝ (fun y ↦ TauCeti.wirtingerDeriv k (g y) 1) w :=
    (hwk_cont.comp w (hg_cd.of_le (by norm_num))).differentiableAt one_ne_zero
  rw [hev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_smul_apply hd1 hd2 1,
    hg.deriv.differentiableAt.wirtingerDeriv_eq_fderiv, fderiv_eq_smul_deriv, one_smul,
    show (fun y ↦ TauCeti.wirtingerDeriv k (g y) 1) =
      (fun z ↦ TauCeti.wirtingerDeriv k z 1) ∘ g from rfl,
    wirtingerDeriv_comp_analytic (hwk_cont.differentiableAt one_ne_zero) hg.differentiableAt]
  simp only [smul_eq_mul]; ring

private lemma deriv_pow_self_mul {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : w ≠ 0) :
    deriv (fun y : ℂ ↦ y ^ m) w / w ^ m = (m : ℂ) / w := by
  have hd : deriv (fun y : ℂ ↦ y ^ m) w = (m : ℂ) * w ^ (m - 1) := by
    simp
  have hpow : w ^ m = w * w ^ (m - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [hd, hpow]
  have hne : w ^ (m - 1) ≠ 0 := pow_ne_zero _ hw
  field_simp [hw, hne]

private lemma second_deriv_pow_self_div {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : w ≠ 0) :
    deriv (deriv (fun y : ℂ ↦ y ^ m)) w / w ^ m -
        (deriv (fun y : ℂ ↦ y ^ m) w / w ^ m) ^ 2 =
      -(m : ℂ) / w ^ 2 := by
  have hev : deriv (fun y : ℂ ↦ y ^ m) =ᶠ[𝓝 w] fun y : ℂ ↦ (m : ℂ) * y ^ (m - 1) :=
    Eventually.of_forall fun y ↦ by simp
  have hd2 : deriv (deriv (fun y : ℂ ↦ y ^ m)) w =
      (m : ℂ) * ((m - 1 : ℕ) : ℂ) * w ^ (m - 2) := by
    rw [hev.deriv_eq, deriv_const_mul _ (differentiableAt_id.pow (m - 1)),
      show deriv (fun y : ℂ ↦ y ^ (m - 1)) w = ((m - 1 : ℕ) : ℂ) * w ^ (m - 2) from by
        rw [show m - 2 = m - 1 - 1 by omega]; simp]
    ring
  rw [deriv_pow_self_mul hm hw, hd2]
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp; ring
    | succ k' =>
      have hpow : w ^ (k' + 2) = w ^ 2 * w ^ k' := by ring
      have hne : w ^ k' ≠ 0 := pow_ne_zero _ hw
      simp only [Nat.add_sub_cancel] at *
      rw [show k' + 2 - 2 = k' by omega, hpow]
      push_cast
      field_simp [hw, hne]
      ring

private lemma tendsto_inv_abs_log_atTop {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ |Real.log (δ n)|⁻¹) atTop (𝓝 0) := by
  have h_log_lim : Tendsto (fun n ↦ Real.log (δ n)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hδ_lim (Eventually.of_forall fun n ↦ hδ_pos n))
  have h_abs : Tendsto (fun n ↦ |Real.log (δ n)|) atTop atTop :=
    tendsto_abs_atBot_atTop.comp h_log_lim
  exact tendsto_inv_atTop_zero.comp h_abs

private lemma exp_neg_exp_one_lt_one_div_ten : Real.exp (-Real.exp 1) < 1 / 10 := by
  have h1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_pow, div_one] at hs
    norm_num at hs
    linarith
  have h2 : (10 : ℝ) < Real.exp (Real.exp 1) := by
    have hs := Real.sum_le_exp_of_nonneg (x := Real.exp 1) (Real.exp_pos 1).le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one] at hs
    have hf2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    have hf3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hf2, hf3] at hs
    nlinarith [pow_le_pow_left₀ (by norm_num) h1 2, pow_le_pow_left₀ (by norm_num) h1 3]
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact h2)

end Helpers

section MainParts

/-- **Theorem 1.4(1)** failure: `u = log(-log|f|²) ∉ W^{1,p}_{loc}(V)` for every `p > 2` on any
open subset `V ⊆ Ω` intersecting `Z(f)`. -/
theorem logLogU_not_memWkpLoc_gt_two {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) {p : ℝ≥0∞} (hp : 2 < p)
    {V : Opens ℂ} (hVΩ : (V : Set ℂ) ⊆ Ω) (hV_zero : ∃ a ∈ (V : Set ℂ), f a = 0) :
    ¬ TauCeti.MemWkpLoc p V 1 (logLogU f) := by
  intro hu_w
  suffices hfin_fail : ∀ {q₀ : ℝ≥0∞}, 2 < q₀ → q₀ ≠ ⊤ → ¬ TauCeti.MemWkpLoc q₀ V 1 (logLogU f) by
    by_cases htop : p = ⊤
    · exact hfin_fail (by norm_num : (2 : ℝ≥0∞) < 3) ENNReal.ofNat_ne_top
        (hu_w.mono_exponent (htop ▸ le_top))
    · exact hfin_fail hp htop hu_w
  intro q₀ hq₀ hq₀_top hq₀_w
  let q : ℝ := q₀.toReal
  have h2_lt_q : 2 < q := by
    have := (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hq₀_top).mpr hq₀
    simpa [q] using this
  obtain ⟨a, haV, hfa⟩ := hV_zero
  have haΩ : a ∈ Ω := hVΩ haV
  obtain ⟨r_cmp, hr_cmp, hcb_Ω⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds haΩ)
  have hcb_sub : Metric.closedBall a (r_cmp / 2) ⊆ Ω := fun z hz ↦
    hcb_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr_cmp)))
  obtain ⟨_, hord⟩ := finite_zeros_of_isCompact hΩo hΩc hf hf_nz
    (isCompact_closedBall a (r_cmp / 2)) hcb_sub
  obtain ⟨hm_pos, hntop⟩ := hord a haΩ hfa
  obtain ⟨r₀, e, hr₀_pos, hr₀_exp, _, _, he_subV, he_tgt, _, hesa, hpow, _, hds_ne,
      ⟨c₁, c₂, hc₁, hc₁c₂, _, hds_bd⟩, hK_cmp, hK_sub⟩ :=
    exists_local_normalForm_ball hΩo hf haΩ hfa hm_pos hntop (V.isOpen.mem_nhds haV)
  let B : Opens ℂ := ⟨e.source, e.open_source⟩
  let Ω₀ : Opens ℂ := ⟨Ω, hΩo⟩
  have hB_V : B ≤ V := he_subV
  have hB_Ω : (B : Set ℂ) ⊆ Ω := he_subV.trans hVΩ
  obtain ⟨D', hD', hD'_loc⟩ :=
    (TauCeti.memWkpLoc_succ_iff_of_isOpen.mp (hq₀_w.mono hB_V)).2
  have hD_eq : D' =ᵐ[volume.restrict B]
      fun z ↦ realFDerivOfWirtingerCLM (logLogUDeriv f z) :=
    hD'.ae_eq ((hasWeakFDerivOn_logLogU (Ω := Ω₀) hΩc hf hf_nz hbd).mono hB_Ω)
  have hD_loc : TauCeti.MemLpLoc q₀ B (fun z ↦ realFDerivOfWirtingerCLM (logLogUDeriv f z)) :=
    (TauCeti.memWkpLoc_zero_iff.mp hD'_loc).congr_ae hD_eq
  have hdu_loc : TauCeti.MemLpLoc q₀ B (logLogUDeriv f) := by
    have hc := hD_loc.clm_comp wirtingerOfRealFDerivCLM
    refine hc.congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact wirtingerOfRealFDerivCLM_realFDerivOfWirtinger (logLogUDeriv f z)
  let K : Set ℂ := e.symm '' Metric.closedBall 0 (r₀ / 2)
  have hmem_K : MemLp (logLogUDeriv f) q₀ (volume.restrict K) :=
    TauCeti.memLpLoc_iff.1 hdu_loc K hK_sub hK_cmp
  have hball_half_sub : Metric.ball (0 : ℂ) (r₀ / 2) ⊆ Metric.closedBall 0 (r₀ / 2) :=
    Metric.ball_subset_closedBall
  have hmem_ball : MemLp (logLogUDeriv f) q₀
      (volume.restrict (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2))) :=
    hmem_K.mono_measure (Measure.restrict_mono (Set.image_mono hball_half_sub) le_rfl)
  have hq₀_ne_zero : q₀ ≠ 0 := (lt_trans (by norm_num) hq₀).ne'
  have hint_src : IntegrableOn (fun z ↦ ‖logLogUDeriv f z‖ ^ q)
      (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2)) :=
    hmem_ball.integrable_norm_rpow hq₀_ne_zero hq₀_top
  have hball_half_in : Metric.ball (0 : ℂ) (r₀ / 2) ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (half_le_self hr₀_pos.le)
  have hint_w : IntegrableOn (fun w ↦ ‖deriv e.symm w‖ ^ 2 * ‖logLogUDeriv f (e.symm w)‖ ^ q)
      (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    change IntegrableOn (fun z ↦ ‖logLogUDeriv f z‖ ^ q)
      (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2)) at hint_src
    rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun w hw ↦ (hesa w (hball_half_in hw)).differentiableAt) Metric.isOpen_ball.measurableSet
      (e.symm.injOn.mono (by rw [e.symm_source, he_tgt]; exact hball_half_in))] at hint_src
    simpa only [smul_eq_mul] using hint_src
  let rad : ℝ → ℝ := fun r ↦ (r ^ (1 + (q - 2)) * |Real.log r| ^ q *
    (Real.log (-Real.log r)) ^ (0 : ℝ))⁻¹
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁c₂
  have hrad_int : IntegrableOn (fun w : ℂ ↦ (‖w‖ ^ q * |Real.log ‖w‖| ^ q)⁻¹)
      (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    have hmeas : Measurable (fun w : ℂ ↦ (‖w‖ ^ q * |Real.log ‖w‖| ^ q)⁻¹) :=
      (((continuous_norm.measurable.pow_const q).mul
        ((continuous_abs.measurable.comp (Real.measurable_log.comp
          continuous_norm.measurable)).pow_const q))).inv
    let C : ℝ := c₁ ^ 2 * (2 * c₂) ^ (-q)
    have hC_pos : 0 < C := mul_pos (pow_pos hc₁ 2) (Real.rpow_pos_of_pos (by linarith) (-q))
    have hmaj : IntegrableOn (fun w ↦ C⁻¹ * (‖deriv e.symm w‖ ^ 2 *
        ‖logLogUDeriv f (e.symm w)‖ ^ q)) (Metric.ball (0 : ℂ) (r₀ / 2)) :=
      hint_w.const_mul C⁻¹
    refine hmaj.mono' hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw0 hwb
    have hw_punc : w ∈ Metric.ball (0 : ℂ) r₀ \ {0} := ⟨hball_half_in hwb, hw0⟩
    rw [Real.norm_of_nonneg (by positivity),
      norm_logLogUDeriv_comp_symm hΩo hf hm_pos hB_Ω he_tgt hesa hpow hw_punc]
    have hds_bd_w := hds_bd w (hball_half_in hwb)
    have hnds_pos : 0 < ‖deriv e.symm w‖ := norm_pos_iff.mpr (hds_ne w (hball_half_in hwb))
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hwn_lt_1 : ‖w‖ < 1 := by
      have h1 : r₀ < 1 := by
        have h_exp : Real.exp (-Real.exp 1) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos 1])
        linarith
      exact (dist_zero_right w ▸ Metric.mem_ball.mp (hball_half_in hwb)).trans h1
    have hlog_ne : Real.log ‖w‖ ≠ 0 := (Real.log_neg hw_norm_pos hwn_lt_1).ne
    have hden_pos : 0 < 2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖ := by
      positivity [hw_norm_pos, abs_pos.mpr hlog_ne, hnds_pos]
    have hden_le : 2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖ ≤
        (2 * c₂) * (‖w‖ * |Real.log ‖w‖|) := by
      calc 2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖
          ≤ 2 * ‖w‖ * |Real.log ‖w‖| * c₂ := by gcongr; exact hds_bd_w.2
        _ = (2 * c₂) * (‖w‖ * |Real.log ‖w‖|) := by ring
    have hinv_ge : ((2 * c₂) * (‖w‖ * |Real.log ‖w‖|))⁻¹ ≤
        (2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖)⁻¹ :=
      inv_anti₀ hden_pos hden_le
    have hrpow_ge : ((2 * c₂) * (‖w‖ * |Real.log ‖w‖|))⁻¹ ^ q ≤
        ((2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖)⁻¹) ^ q :=
      Real.rpow_le_rpow (inv_nonneg.mpr (by positivity)) hinv_ge (by linarith)
    have hsplit : ((2 * c₂) * (‖w‖ * |Real.log ‖w‖|))⁻¹ ^ q =
        (2 * c₂) ^ (-q) * (‖w‖ ^ q * |Real.log ‖w‖| ^ q)⁻¹ := by
      conv_lhs =>
        rw [Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hw_norm_pos.le (abs_nonneg _), mul_inv, ← Real.rpow_neg (by positivity)]
    have hc1_sq : c₁ ^ 2 ≤ ‖deriv e.symm w‖ ^ 2 := pow_le_pow_left₀ hc₁.le hds_bd_w.1 2
    have hmul_ge : C * (‖w‖ ^ q * |Real.log ‖w‖| ^ q)⁻¹ ≤
        ‖deriv e.symm w‖ ^ 2 * ((2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖)⁻¹) ^ q := by
      calc C * (‖w‖ ^ q * |Real.log ‖w‖| ^ q)⁻¹
          = c₁ ^ 2 * (((2 * c₂) * (‖w‖ * |Real.log ‖w‖|))⁻¹ ^ q) := by rw [hsplit]; ring
        _ ≤ ‖deriv e.symm w‖ ^ 2 * ((2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖)⁻¹) ^ q :=
            mul_le_mul hc1_sq hrpow_ge
              (Real.rpow_nonneg (inv_nonneg.mpr (by positivity)) _) (sq_nonneg _)
    calc (‖w‖ ^ q * |Real.log ‖w‖| ^ q)⁻¹
        = C⁻¹ * (C * (‖w‖ ^ q * |Real.log ‖w‖| ^ q)⁻¹) := by field_simp [hC_pos.ne']
      _ ≤ C⁻¹ * (‖deriv e.symm w‖ ^ 2 *
          ((2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖)⁻¹) ^ q) :=
          mul_le_mul_of_nonneg_left hmul_ge (inv_nonneg.mpr hC_pos.le)
  have hrad_meas : Measurable (fun r : ℝ ↦ (r ^ q * |Real.log r| ^ q)⁻¹) :=
    ((measurable_id.pow_const q).mul
      ((continuous_abs.measurable.comp Real.measurable_log).pow_const q)).inv
  rw [integrableOn_ball_radial_iff (g := fun r : ℝ ↦ (r ^ q * |Real.log r| ^ q)⁻¹) hrad_meas]
    at hrad_int
  have hrad_eq : EqOn (fun r : ℝ ↦ r * (r ^ q * |Real.log r| ^ q)⁻¹) rad (Ioo 0 (r₀ / 2)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    simp only [rad, Real.rpow_zero, mul_one,
      show 1 + (q - 2) = q - 1 by ring, Real.rpow_sub hr0, Real.rpow_one]
    field_simp [hr0.ne']
  exact not_integrableOn_Ioo_rpow_mul_log (r₀ := r₀ / 2) (α := q - 2) (β := q)
    (γ := 0) (half_pos hr₀_pos) (by linarith)
    (hrad_int.congr_fun hrad_eq measurableSet_Ioo)

/-- **Theorem 1.4(2)**: `g_u = Δ u` (`0` on `Z(f)`) belongs to `L¹_{loc}(Ω)`. -/
theorem logLogG_memLpLoc_one {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    TauCeti.MemLpLoc 1 Ω (logLogG f) := by
  have hfan := hf.analyticOnNhd hΩo
  have hdu := logLogUDeriv_memLpLoc_two hΩo hΩc hf hf_nz hbd
  rw [TauCeti.memLpLoc_iff]
  intro K hKΩ hKc
  have hmem2 : MemLp (logLogUDeriv f) 2 (volume.restrict K) :=
    TauCeti.memLpLoc_iff.1 hdu K hKΩ hKc
  have hsq : Integrable (fun z ↦ ‖logLogUDeriv f z‖ ^ 2) (volume.restrict K) :=
    (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2
  refine memLp_one_iff_integrable.mpr ((hsq.const_mul (-4 : ℝ)).congr ?_)
  rw [Filter.EventuallyEq, ae_restrict_iff' hKc.measurableSet]
  exact Eventually.of_forall fun z hz ↦
    (logLogG_eq_neg_four_mul_norm_sq (hfan z (hKΩ hz)) (hbd z (hKΩ hz))).symm

/-- **Theorem 1.4(3)**: `Δ u = g_u` holds in the sense of distributions on `Ω`. -/
theorem logLogU_hasWeakLaplacianOn {f : ℂ → ℂ} {Ω : Opens ℂ}
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hf : DifferentiableOn ℂ f Ω)
    (hf_nz : ∃ z ∈ (Ω : Set ℂ), f z ≠ 0) (hbd : ∀ z ∈ (Ω : Set ℂ), ‖f z‖ < 1 / 10) :
    HasWeakLaplacianOn Ω (logLogU f) (logLogG f) := by
  rw [hasWeakLaplacianOn_iff_locally]
  intro z₀ hz₀
  have hfan := hf.analyticOnNhd Ω.isOpen
  by_cases hfz : f z₀ ≠ 0
  · obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Ω.isOpen.mem_nhds hz₀)
      ((hf.continuousOn.continuousAt (Ω.isOpen.mem_nhds hz₀)).eventually_ne hfz))
    let V : Opens ℂ := ⟨Metric.ball z₀ r, Metric.isOpen_ball⟩
    refine ⟨V, Metric.mem_ball_self hr, ?_⟩
    have hu2 : ContDiffOn ℝ 2 (logLogU f) V :=
      logLogU_contDiffOn_of_ne_zero V.isOpen (hf.mono fun _ hw ↦ (hbr hw).1)
        (fun _ hw ↦ (hbr hw).2) (fun _ hw ↦ hbd _ (hbr hw).1)
    refine (hasWeakLaplacianOn_of_contDiffOn hu2).congr_ae EventuallyEq.rfl ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' V.isOpen.measurableSet]
    exact Eventually.of_forall fun w hw ↦ (logLogG_of_ne_zero (hbr hw).2).symm
  · push Not at hfz
    classical
    obtain ⟨r_cmp, hr_cmp, hcb_Ω⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hz₀)
    have hcb_sub : Metric.closedBall z₀ (r_cmp / 2) ⊆ Ω := fun z hz ↦
      hcb_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr_cmp)))
    obtain ⟨_, hord⟩ := finite_zeros_of_isCompact Ω.isOpen hΩc hf hf_nz
      (isCompact_closedBall z₀ (r_cmp / 2)) hcb_sub
    obtain ⟨hm_pos, hntop⟩ := hord z₀ hz₀ hfz
    obtain ⟨r₀, e, hr₀_pos, hr₀_exp, hz₀_src, _, he_sub, he_tgt, hea, hesa, hpow, huniq,
        _, ⟨_, c₂, _, _, _, hds_bd⟩, _, _⟩ :=
      exists_local_normalForm_ball Ω.isOpen hf hz₀ hfz hm_pos hntop (Ω.isOpen.mem_nhds hz₀)
    let B : Opens ℂ := ⟨e.source, e.open_source⟩
    let D₀ : Opens ℂ := ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩
    have hu_loc : LocallyIntegrableOn (logLogU f) B volume :=
      (logLogU_memLpLoc (p := 1) ENNReal.one_ne_top Ω.isOpen hΩc hf hf_nz hbd).locallyIntegrableOn
        le_rfl Ω.isOpen.isLocallyClosed |>.mono_set he_sub
    have hg_loc : LocallyIntegrableOn (logLogG f) B volume :=
      (logLogG_memLpLoc_one Ω.isOpen hΩc hf hf_nz hbd).locallyIntegrableOn
        le_rfl Ω.isOpen.isLocallyClosed |>.mono_set he_sub
    refine ⟨B, hz₀_src, hasWeakLaplacianOn_iff.2 ⟨hu_loc, hg_loc, fun φ ↦ ?_⟩⟩
    let φtildeFun : ℂ → ℝ :=
      fun w ↦ if w ∈ Metric.ball (0 : ℂ) r₀ then (φ : ℂ → ℝ) (e.symm w) else 0
    have hsupp_cmp : IsCompact (e '' tsupport (φ : ℂ → ℝ)) :=
      φ.hasCompactSupport.isCompact.image_of_continuousOn
        (hea.continuousOn.mono φ.tsupport_subset)
    have hsupp_sub : e '' tsupport (φ : ℂ → ℝ) ⊆ Metric.ball (0 : ℂ) r₀ := fun w ⟨z, hz, hzw⟩ ↦ by
      rw [← hzw, ← he_tgt]
      exact e.map_source (φ.tsupport_subset hz)
    have hφt_out : ∀ w ∉ e '' tsupport (φ : ℂ → ℝ), φtildeFun w = 0 := fun w hw ↦ by
      dsimp only [φtildeFun]; split_ifs with hwb
      · refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hw ?_
        have hwt : w ∈ e.target := he_tgt ▸ hwb
        exact ⟨e.symm w, hmem, e.right_inv hwt⟩
      · rfl
    have hts_sub : tsupport φtildeFun ⊆ e '' tsupport (φ : ℂ → ℝ) :=
      closure_minimal (Function.support_subset_iff'.mpr hφt_out) hsupp_cmp.isClosed
    have hφt_cd : ContDiff ℝ ∞ φtildeFun := by
      rw [contDiff_iff_contDiffAt]
      intro w
      by_cases hwb : w ∈ Metric.ball (0 : ℂ) r₀
      · have hev : φtildeFun =ᶠ[𝓝 w] (φ : ℂ → ℝ) ∘ e.symm := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hwb] with y hy
          simp only [φtildeFun, hy, ↓reduceIte, Function.comp_apply]
        exact (((φ.contDiff.contDiffAt).comp w
          (((hesa w hwb).contDiffAt (n := ∞)).restrict_scalars ℝ)).congr_of_eventuallyEq hev)
      · have hnot : w ∉ e '' tsupport (φ : ℂ → ℝ) := fun h ↦ hwb (hsupp_sub h)
        have hev : φtildeFun =ᶠ[𝓝 w] 0 := by
          filter_upwards [hsupp_cmp.isClosed.isOpen_compl.mem_nhds hnot] with y hy
          exact hφt_out y hy
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    let φtilde : 𝓓(D₀, ℝ) :=
      ⟨φtildeFun, hφt_cd, hsupp_cmp.of_isClosed_subset (isClosed_tsupport φtildeFun) hts_sub,
        hts_sub.trans hsupp_sub⟩
    have hφt_coe : (φtilde : ℂ → ℝ) = φtildeFun := rfl
    let utilde : ℂ → ℝ := fun w ↦ logLogU f (e.symm w)
    have hu_cd_punc : ContDiffOn ℝ 2 utilde (Metric.ball 0 r₀ \ {0}) := fun w hw ↦ by
      have hwt : w ∈ e.target := he_tgt ▸ hw.1
      have hz_src : e.symm w ∈ e.source := e.map_target hwt
      have hz_ne0 : f (e.symm w) ≠ 0 := by
        intro h0
        have hza := (huniq _ hz_src).mp h0
        have heq := congrArg e hza
        rw [e.right_inv hwt, ‹e z₀ = 0›] at heq
        exact hw.2 heq
      have h_cd := (logLogU_contDiffAt_of_ne_zero (hfan _ (he_sub hz_src)) hz_ne0
        (hbd _ (he_sub hz_src))).comp w (((hesa w hw.1).contDiffAt (n := 2)).restrict_scalars ℝ)
      exact h_cd.contDiffWithinAt
    let δ : ℕ → ℝ := fun n ↦ (r₀ / 2) / (n + 1 : ℝ)
    have hδ_pos : ∀ n, 0 < δ n := fun n ↦ div_pos (half_pos hr₀_pos) (by positivity)
    have hδ_lt : ∀ n, δ n < r₀ := fun n ↦
      (div_le_self (half_pos hr₀_pos).le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt
        (half_lt_self hr₀_pos)
    have hδ_lim : Tendsto δ atTop (𝓝 0) := by
      simpa only [zero_div] using
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let A : ℕ → Set ℂ := fun n ↦ {w : ℂ | δ n ≤ ‖w‖ ∧ ‖w‖ ≤ r₀}
    have hA_meas (n : ℕ) : MeasurableSet (A n) :=
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    let F : ℂ → ℝ := fun z ↦ Δ (φ : ℂ → ℝ) z * logLogU f z - (φ : ℂ → ℝ) z * logLogG f z
    have hF_int : Integrable F volume := by
      have h1 : Integrable (fun z ↦ Δ (φ : ℂ → ℝ) z • logLogU f z) volume := by
        simpa only [TestFunction.laplacianCLM_apply] using
          TestFunction.integrable_smul (laplacianCLM ℝ ℂ 𝓓(B, ℝ) φ) hu_loc
      have h2 : Integrable (fun z ↦ (φ : ℂ → ℝ) z • logLogG f z) volume :=
        TestFunction.integrable_smul φ hg_loc
      exact (h1.sub h2).congr (Eventually.of_forall fun z ↦ by simp [F, smul_eq_mul])
    have hLHS_eq (n : ℕ) : (∫ w in A n, Δ (φtilde : ℂ → ℝ) w * utilde w -
        (φtilde : ℂ → ℝ) w * Δ utilde w) = ∫ z in e.symm '' (A n ∩ Metric.ball 0 r₀), F z := by
      have hsub_zero : (∫ w in A n, Δ (φtilde : ℂ → ℝ) w * utilde w -
            (φtilde : ℂ → ℝ) w * Δ utilde w) =
          ∫ w in A n ∩ Metric.ball 0 r₀,
            Δ (φtilde : ℂ → ℝ) w * utilde w - (φtilde : ℂ → ℝ) w * Δ utilde w := by
        rw [← integral_indicator (hA_meas n),
          ← integral_indicator ((hA_meas n).inter Metric.isOpen_ball.measurableSet)]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        by_cases hwb : w ∈ Metric.ball (0 : ℂ) r₀
        · by_cases hwA : w ∈ A n <;> simp [hwA, hwb]
        · have hnot : w ∉ e '' tsupport (φ : ℂ → ℝ) := fun h ↦ hwb (hsupp_sub h)
          have hφ0 : (φtilde : ℂ → ℝ) w = 0 := hφt_out w hnot
          have hΔ0 : Δ (φtilde : ℂ → ℝ) w = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
            hwb (φtilde.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h))
          by_cases hwA : w ∈ A n <;> simp [hwA, hwb, hφ0, hΔ0]
      rw [hsub_zero, TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
        (s := A n ∩ Metric.ball 0 r₀) (f := e.symm)
        (fun w hw ↦ (hesa w hw.2).differentiableAt)
        ((hA_meas n).inter Metric.isOpen_ball.measurableSet)
        (e.symm.injOn.mono (by rw [e.symm_source, he_tgt]; exact inter_subset_right))]
      refine setIntegral_congr_fun ((hA_meas n).inter Metric.isOpen_ball.measurableSet)
        fun w hw ↦ ?_
      have hw1 : δ n ≤ ‖w‖ := by simpa [A] using hw.1.1
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith [hw1, hδ_pos n])
      have hwt : w ∈ e.target := he_tgt ▸ hw.2
      have hz_src : e.symm w ∈ e.source := e.map_target hwt
      have hz_ne0 : f (e.symm w) ≠ 0 := by
        intro h0
        have heq := congrArg e ((huniq _ hz_src).mp h0)
        rw [e.right_inv hwt, ‹e z₀ = 0›] at heq
        exact hw0 heq
      have hev_φt : (φtilde : ℂ → ℝ) =ᶠ[𝓝 w] (φ : ℂ → ℝ) ∘ e.symm := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw.2] with y hy
        rw [hφt_coe]
        simp only [φtildeFun, hy, ↓reduceIte, Function.comp_apply]
      have hΔφt : Δ (φtilde : ℂ → ℝ) w =
          ‖deriv e.symm w‖ ^ 2 * Δ (φ : ℂ → ℝ) (e.symm w) := by
        rw [(laplacian_congr_nhds hev_φt).eq_of_nhds,
          laplacian_comp_analytic Metric.isOpen_ball hesa hw.2
            ((φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
      have hΔut : Δ utilde w = ‖deriv e.symm w‖ ^ 2 * logLogG f (e.symm w) := by
        have h_u2 := logLogU_contDiffAt_of_ne_zero (hfan _ (he_sub hz_src)) hz_ne0
          (hbd _ (he_sub hz_src)) (n := (2 : WithTop ℕ∞))
        rw [show utilde = (logLogU f) ∘ e.symm from rfl,
          laplacian_comp_analytic Metric.isOpen_ball hesa hw.2 h_u2, logLogG_of_ne_zero hz_ne0]
      have hφt_w : (φtilde : ℂ → ℝ) w = (φ : ℂ → ℝ) (e.symm w) := by
        rw [hφt_coe]
        simp only [φtildeFun, hw.2, ↓reduceIte]
      dsimp only [F, utilde]
      rw [hΔφt, hΔut, hφt_w]
      ring
    have hLHS_lim : Tendsto (fun n ↦ ∫ z in e.symm '' (A n ∩ Metric.ball 0 r₀), F z)
        atTop (𝓝 (∫ z, F z)) := by
      have hm_img (n : ℕ) : MeasurableSet (e.symm '' (A n ∩ Metric.ball 0 r₀)) := by
        have hopen (ρ : ℝ) (hρ : ρ ≤ r₀) : IsOpen (e.symm '' Metric.ball (0 : ℂ) ρ) := by
          have h_eq : e.symm '' Metric.ball (0 : ℂ) ρ = e.source ∩ e ⁻¹' Metric.ball 0 ρ := by
            ext z; simp only [mem_image, mem_inter_iff, mem_preimage]
            constructor
            · rintro ⟨w, hw, rfl⟩
              have hwt : w ∈ e.target := he_tgt ▸ Metric.ball_subset_ball hρ hw
              exact ⟨e.map_target hwt, by simpa [e.right_inv hwt] using hw⟩
            · rintro ⟨hz, hez⟩
              exact ⟨e z, hez, e.left_inv hz⟩
          rw [h_eq]
          exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
        have hdiff : A n ∩ Metric.ball (0 : ℂ) r₀ = Metric.ball 0 r₀ \ Metric.ball 0 (δ n) := by
          ext w
          simp only [A, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball,
            dist_zero_right]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h3, not_lt.mpr h1⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨not_lt.mp h2, h1.le⟩, h1⟩⟩
        have himg : e.symm '' (Metric.ball (0 : ℂ) r₀ \ Metric.ball 0 (δ n)) =
            (e.symm '' Metric.ball 0 r₀) \ (e.symm '' Metric.ball 0 (δ n)) := by
          refine Set.Subset.antisymm (fun z ⟨w, ⟨hw1, hw2⟩, hzw⟩ ↦ ⟨⟨w, hw1, hzw⟩, ?_⟩)
            (fun z ⟨⟨w, hw, hzw⟩, hnot⟩ ↦ ⟨w, ⟨hw, fun hwδ ↦ hnot ⟨w, hwδ, hzw⟩⟩, hzw⟩)
          rintro ⟨w', hw', hzw'⟩
          have hw'b : w' ∈ Metric.ball (0 : ℂ) r₀ :=
            Metric.ball_subset_ball (hδ_lt n).le hw'
          have heq_w : w' = w := e.symm.injOn (by rw [e.symm_source, he_tgt]; exact hw'b)
            (by rw [e.symm_source, he_tgt]; exact hw1) (hzw'.trans hzw.symm)
          exact hw2 (heq_w ▸ hw')
        rw [hdiff, himg]
        exact (hopen r₀ le_rfl).measurableSet.diff (hopen (δ n) (hδ_lt n).le).measurableSet
      have heq_ind (n : ℕ) : (∫ z in e.symm '' (A n ∩ Metric.ball 0 r₀), F z) =
          ∫ z, (e.symm '' (A n ∩ Metric.ball 0 r₀)).indicator F z :=
        (integral_indicator (hm_img n)).symm
      simp_rw [heq_ind]
      refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖F z‖)
        (fun n ↦ hF_int.aestronglyMeasurable.indicator (hm_img n)) hF_int.norm
        (fun n ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _) ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton z₀)] with z hz0
      by_cases hz_src : z ∈ e.source
      · have hez_ball : e z ∈ Metric.ball (0 : ℂ) r₀ := he_tgt ▸ e.map_source hz_src
        have hez_ne : e z ≠ 0 := by
          intro h0; exact hz0 (e.injOn hz_src hz₀_src (h0.trans ‹e z₀ = 0›.symm))
        have hez_pos : 0 < ‖e z‖ := norm_pos_iff.mpr hez_ne
        have hev : ∀ᶠ n in atTop, (e.symm '' (A n ∩ Metric.ball 0 r₀)).indicator F z = F z := by
          refine (hδ_lim.eventually (gt_mem_nhds hez_pos)).mono fun n hn ↦ ?_
          have hz_mem : z ∈ e.symm '' (A n ∩ Metric.ball 0 r₀) := by
            refine ⟨e z, ⟨⟨hn.le, ?_⟩, hez_ball⟩, e.left_inv hz_src⟩
            simpa [dist_zero_right] using (Metric.mem_ball.mp hez_ball).le
          exact Set.indicator_of_mem hz_mem F
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · have hnot : z ∉ tsupport (φ : ℂ → ℝ) := fun h ↦ hz_src (φ.tsupport_subset h)
        have hφ0 : (φ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport hnot
        have hΔ0 : Δ (φ : ℂ → ℝ) z = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hnot (TauCeti.tsupport_laplacian_subset _ h)
        have hFz0 : F z = 0 := by simp [F, hφ0, hΔ0]
        simp only [Set.indicator_apply, hFz0, ite_self, tendsto_const_nhds]
    obtain ⟨M_φ, hM_φ⟩ :=
      φtilde.continuous.bounded_above_of_compact_support φtilde.hasCompactSupport
    obtain ⟨M_Dφ, hM_Dφ⟩ :=
      (φtilde.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
        (φtilde.hasCompactSupport.fderiv ℝ)
    have hRHS_lim : Tendsto (fun n ↦ δ n • ∫ θ in -Real.pi..Real.pi,
        ((φtilde : ℂ → ℝ) (circleMap 0 (δ n) θ) •
          fderiv ℝ utilde (circleMap 0 (δ n) θ) (Complex.exp (θ * I))) -
        (fderiv ℝ (φtilde : ℂ → ℝ) (circleMap 0 (δ n) θ) (Complex.exp (θ * I)) •
          utilde (circleMap 0 (δ n) θ))) atTop (𝓝 0) := by
      have h_circ_eval (n : ℕ) (θ : ℝ) :
          let w := circleMap 0 (δ n) θ
          let v := Complex.exp (θ * I)
          δ n * ((φtilde : ℂ → ℝ) w * fderiv ℝ utilde w v -
            fderiv ℝ (φtilde : ℂ → ℝ) w v * utilde w) =
          (Real.log (δ n))⁻¹ * (φtilde : ℂ → ℝ) w -
            δ n * utilde w * fderiv ℝ (φtilde : ℂ → ℝ) w v := by
        intro w v
        have hw_norm : ‖w‖ = δ n := by simp [w, abs_of_pos (hδ_pos n)]
        have hw_ball : w ∈ Metric.ball (0 : ℂ) r₀ \ {0} := by
          refine ⟨Metric.mem_ball.mpr (by rw [dist_zero_right, hw_norm]; exact hδ_lt n), ?_⟩
          exact norm_ne_zero_iff.mp (by rw [hw_norm]; exact (hδ_pos n).ne')
        have hev_u : utilde =ᶠ[𝓝 w]
            fun y : ℂ ↦
              Real.log (2 * (analyticOrderNatAt f z₀ : ℝ)) + Real.log (-Real.log ‖y‖) := by
          filter_upwards [(Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hw_ball] with y hy
          exact (logLogU_comp_symm_eq hm_pos hr₀_exp.le he_tgt hpow hy).1
        have hw0 : w ≠ 0 := hw_ball.2
        have h1_neg : 1 < -Real.log ‖w‖ :=
          (logLogU_comp_symm_eq hm_pos hr₀_exp.le he_tgt hpow hw_ball).2.1
        have hlog_neg_ne : -Real.log ‖w‖ ≠ 0 := by linarith
        have hf_ln := TauCeti.hasFDerivAt_log_norm_of_ne hw0
        have hf_comp : HasFDerivAt (fun y : ℂ ↦ Real.log (-Real.log ‖y‖))
            (((-Real.log ‖w‖)⁻¹) • (-((‖w‖ ^ 2)⁻¹ • innerSL ℝ w))) w := by
          have hd_neg := hf_ln.neg
          have hd_log := (Real.hasDerivAt_log hlog_neg_ne).comp_hasFDerivAt w hd_neg
          simpa [Function.comp_def] using hd_log
        have h_fderiv_u : fderiv ℝ utilde w v = (δ n * Real.log (δ n))⁻¹ := by
          rw [hev_u.fderiv_eq, (hf_comp.const_add _).fderiv]
          have hvn : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          have hw_smul : w = δ n • v := by simp [w, v, circleMap, Complex.real_smul]
          have hinner : innerSL ℝ w v = δ n := by
            rw [innerSL_apply_apply, hw_smul, real_inner_smul_left, real_inner_self_eq_norm_sq,
              hvn, one_pow, mul_one]
          simp only [smul_apply, neg_apply, hinner, smul_eq_mul, hw_norm]
          have hδne : δ n ≠ 0 := (hδ_pos n).ne'
          have hlne : Real.log (δ n) ≠ 0 := by rw [← hw_norm]; linarith [h1_neg]
          field_simp [hδne, hlne]
        rw [h_fderiv_u]
        have hδne : δ n ≠ 0 := (hδ_pos n).ne'
        field_simp [hδne]
      have h_bd (n : ℕ) : ‖δ n • ∫ θ in -Real.pi..Real.pi,
          ((φtilde : ℂ → ℝ) (circleMap 0 (δ n) θ) •
            fderiv ℝ utilde (circleMap 0 (δ n) θ) (Complex.exp (θ * I))) -
          (fderiv ℝ (φtilde : ℂ → ℝ) (circleMap 0 (δ n) θ) (Complex.exp (θ * I)) •
            utilde (circleMap 0 (δ n) θ))‖ ≤
          (Real.pi + Real.pi) * (M_φ * |Real.log (δ n)|⁻¹ +
            M_Dφ * (|Real.log (2 * (analyticOrderNatAt f z₀ : ℝ))| * δ n +
              δ n * (-Real.log (δ n)))) := by
        simp only [smul_eq_mul, ← intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_congr (fun θ _ ↦ h_circ_eval n θ)]
        have hle_pt : ∀ θ ∈ uIoc (-Real.pi) Real.pi,
            ‖(Real.log (δ n))⁻¹ * (φtilde : ℂ → ℝ) (circleMap 0 (δ n) θ) -
              δ n * utilde (circleMap 0 (δ n) θ) *
                fderiv ℝ (φtilde : ℂ → ℝ) (circleMap 0 (δ n) θ) (Complex.exp (θ * I))‖ ≤
            M_φ * |Real.log (δ n)|⁻¹ +
              M_Dφ * (|Real.log (2 * (analyticOrderNatAt f z₀ : ℝ))| * δ n +
                δ n * (-Real.log (δ n))) := fun θ _ ↦ by
          let w := circleMap 0 (δ n) θ
          let v := Complex.exp (θ * I)
          have hw_norm : ‖w‖ = δ n := by simp [w, abs_of_pos (hδ_pos n)]
          have hw_ball : w ∈ Metric.ball (0 : ℂ) r₀ \ {0} := by
            refine ⟨Metric.mem_ball.mpr (by rw [dist_zero_right, hw_norm]; exact hδ_lt n), ?_⟩
            exact norm_ne_zero_iff.mp (by rw [hw_norm]; exact (hδ_pos n).ne')
          obtain ⟨hu_eq, h1_neg, hll_pos, _, hu_pos⟩ :=
            logLogU_comp_symm_eq hm_pos hr₀_exp.le he_tgt hpow hw_ball
          have hll_le : Real.log (-Real.log (δ n)) ≤ -Real.log (δ n) := by
            rw [← hw_norm]
            exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          have hu_bd : δ n * |utilde w| ≤
              |Real.log (2 * (analyticOrderNatAt f z₀ : ℝ))| * δ n + δ n * (-Real.log (δ n)) := by
            have hu_eq' : utilde w =
                Real.log (2 * (analyticOrderNatAt f z₀ : ℝ)) + Real.log (-Real.log (δ n)) := by
              simpa [utilde, hw_norm] using hu_eq
            change 0 < utilde w at hu_pos
            rw [abs_of_pos hu_pos, hu_eq']
            have h1 : Real.log (2 * (analyticOrderNatAt f z₀ : ℝ)) ≤
                |Real.log (2 * (analyticOrderNatAt f z₀ : ℝ))| := le_abs_self _
            nlinarith [(hδ_pos n).le]
          have h_fd_bd : ‖fderiv ℝ (φtilde : ℂ → ℝ) w v‖ ≤ M_Dφ :=
            ((fderiv ℝ (φtilde : ℂ → ℝ) w).le_opNorm v).trans
              (by rw [Complex.norm_exp_ofReal_mul_I, mul_one]; exact hM_Dφ w)
          have h_φ_bd : ‖(φtilde : ℂ → ℝ) w‖ ≤ M_φ := hM_φ w
          calc ‖(Real.log (δ n))⁻¹ * (φtilde : ℂ → ℝ) w -
                  δ n * utilde w * fderiv ℝ (φtilde : ℂ → ℝ) w v‖
              ≤ ‖(Real.log (δ n))⁻¹ * (φtilde : ℂ → ℝ) w‖ +
                  ‖δ n * utilde w * fderiv ℝ (φtilde : ℂ → ℝ) w v‖ := norm_sub_le _ _
            _ = |Real.log (δ n)|⁻¹ * ‖(φtilde : ℂ → ℝ) w‖ +
                  (δ n * |utilde w|) * ‖fderiv ℝ (φtilde : ℂ → ℝ) w v‖ := by
                simp only [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδ_pos n), mul_assoc]
            _ ≤ |Real.log (δ n)|⁻¹ * M_φ +
                  (|Real.log (2 * (analyticOrderNatAt f z₀ : ℝ))| * δ n +
                    δ n * (-Real.log (δ n))) * M_Dφ := by
                have hlog_nn : 0 ≤ -Real.log (δ n) := by
                  have hlt1 : ‖w‖ < 1 := by
                    have hexp1 : Real.exp (-Real.exp 1) < 1 :=
                      Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos 1])
                    exact (dist_zero_right w ▸ Metric.mem_ball.mp hw_ball.1).trans
                      (hr₀_exp.trans hexp1)
                  rw [← hw_norm]
                  exact neg_nonneg.mpr (Real.log_neg (norm_pos_iff.mpr hw_ball.2) hlt1).le
                have h_rhs_nn : 0 ≤ |Real.log (2 * (analyticOrderNatAt f z₀ : ℝ))| * δ n +
                    δ n * (-Real.log (δ n)) :=
                  add_nonneg (mul_nonneg (abs_nonneg _) (hδ_pos n).le)
                    (mul_nonneg (hδ_pos n).le hlog_nn)
                exact add_le_add (mul_le_mul_of_nonneg_left h_φ_bd (inv_nonneg.mpr (abs_nonneg _)))
                  (mul_le_mul hu_bd h_fd_bd (norm_nonneg _) h_rhs_nn)
            _ = _ := by ring
        have h_int_bd := intervalIntegral.norm_integral_le_of_norm_le_const hle_pt
        simpa [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi + Real.pi),
          mul_comm (Real.pi + Real.pi)] using h_int_bd
      have h_rhs_zero : Tendsto (fun n ↦ (Real.pi + Real.pi) * (M_φ * |Real.log (δ n)|⁻¹ +
          M_Dφ * (|Real.log (2 * (analyticOrderNatAt f z₀ : ℝ))| * δ n +
            δ n * (-Real.log (δ n))))) atTop (𝓝 0) := by
        have hlog_mul0 : Tendsto (fun n ↦ δ n * (-Real.log (δ n))) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n ↦ δ n * Real.log (δ n)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, zero_mul] using
              (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.comp hδ_lim
          simpa using h0.neg
        have h1 := (tendsto_inv_abs_log_atTop hδ_pos hδ_lim).const_mul M_φ
        have h2 := ((hδ_lim.const_mul
          |Real.log (2 * (analyticOrderNatAt f z₀ : ℝ))|).add hlog_mul0).const_mul M_Dφ
        simpa using (h1.add h2).const_mul (Real.pi + Real.pi)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds h_rhs_zero (fun _ ↦ norm_nonneg _) h_bd)
    have h_eq_all (n : ℕ) : (∫ z in e.symm '' (A n ∩ Metric.ball 0 r₀), F z) =
        δ n • ∫ θ in -Real.pi..Real.pi,
          ((φtilde : ℂ → ℝ) (circleMap 0 (δ n) θ) •
            fderiv ℝ utilde (circleMap 0 (δ n) θ) (Complex.exp (θ * I))) -
          (fderiv ℝ (φtilde : ℂ → ℝ) (circleMap 0 (δ n) θ) (Complex.exp (θ * I)) •
            utilde (circleMap 0 (δ n) θ)) := by
      rw [← hLHS_eq n]
      have hA_eq : {z : ℂ | δ n ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r₀} = A n := by simp [A]
      simpa only [smul_eq_mul, hA_eq] using
        integral_annulus_laplacian_sub_eq_circleIntegral (hδ_pos n) (hδ_lt n) hu_cd_punc φtilde
    have hF_zero : ∫ z, F z = 0 :=
      tendsto_nhds_unique (hLHS_lim.congr fun n ↦ h_eq_all n) hRHS_lim
    have h1 : Integrable (fun z ↦ Δ (φ : ℂ → ℝ) z • logLogU f z) volume := by
      simpa only [TestFunction.laplacianCLM_apply] using
        TestFunction.integrable_smul (laplacianCLM ℝ ℂ 𝓓(B, ℝ) φ) hu_loc
    have h2 : Integrable (fun z ↦ (φ : ℂ → ℝ) z • logLogG f z) volume :=
      TestFunction.integrable_smul φ hg_loc
    have hsub_int : (∫ z, Δ (φ : ℂ → ℝ) z • logLogU f z) -
        (∫ z, (φ : ℂ → ℝ) z • logLogG f z) = 0 := by
      rw [← integral_sub h1 h2]
      simpa only [F, smul_eq_mul] using hF_zero
    exact sub_eq_zero.mp hsub_int

/-- **Theorem 1.4(4)**: `u = log(-log|f|²) ∉ W^{2,1}_{loc}(V)` on any open subset `V ⊆ Ω`
intersecting `Z(f)`. -/
theorem logLogU_not_memWkpLoc_one {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) {V : Opens ℂ} (hVΩ : (V : Set ℂ) ⊆ Ω)
    (hV_zero : ∃ a ∈ (V : Set ℂ), f a = 0) :
    ¬ TauCeti.MemWkpLoc 1 V 2 (logLogU f) := by
  intro hu2
  have hfan := hf.analyticOnNhd hΩo
  obtain ⟨a, haV, hfa⟩ := hV_zero
  have haΩ : a ∈ Ω := hVΩ haV
  obtain ⟨r_cmp, hr_cmp, hcb_Ω⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds haΩ)
  have hcb_sub : Metric.closedBall a (r_cmp / 2) ⊆ Ω := fun z hz ↦
    hcb_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr_cmp)))
  obtain ⟨_, hord⟩ := finite_zeros_of_isCompact hΩo hΩc hf hf_nz
    (isCompact_closedBall a (r_cmp / 2)) hcb_sub
  obtain ⟨hm_pos, hntop⟩ := hord a haΩ hfa
  obtain ⟨r₀, e, hr₀_pos, hr₀_exp, _, _, he_subV, he_tgt, _, hesa, hpow, huniq, _,
      ⟨c₁, c₂, hc₁, _, _, hds_bd⟩, hK_cmp, hK_sub⟩ :=
    exists_local_normalForm_ball hΩo hf haΩ hfa hm_pos hntop (V.isOpen.mem_nhds haV)
  let B : Opens ℂ := ⟨e.source, e.open_source⟩
  have hB_Ω : (B : Set ℂ) ⊆ Ω := he_subV.trans hVΩ
  have hu2_B : TauCeti.MemWkpLoc 1 B 2 (fun z ↦ (logLogU f z : ℂ)) :=
    (memWkpLoc_ofReal_iff 1 B 2 (logLogU f)).mpr (hu2.mono he_subV)
  have hu_C2 : ContDiffOn ℝ 2 (fun z ↦ (logLogU f z : ℂ)) ((B : Set ℂ) \ {a}) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (logLogU_contDiffOn_of_ne_zero (B.isOpen.sdiff isClosed_singleton)
        (hf.mono (sdiff_subset.trans hB_Ω)) (fun z hz h0 ↦ hz.2 ((huniq z hz.1).mp h0))
        (fun z hz ↦ hbd z (hB_Ω hz.1)))
  have h2_loc := memLpLoc_second_fderiv_of_memWkpLoc (measure_singleton a) hu2_B hu_C2
    isClosed_singleton
  let K : Set ℂ := e.symm '' Metric.closedBall 0 (r₀ / 2)
  have hmem_K2 : MemLp (fderiv ℝ (fderiv ℝ (fun z ↦ (logLogU f z : ℂ)))) 1 (volume.restrict K) :=
    TauCeti.memLpLoc_iff.1 h2_loc K hK_sub hK_cmp
  let B_half : Set ℂ := e.symm '' Metric.ball 0 (r₀ / 2)
  have hball_half_sub : Metric.ball (0 : ℂ) (r₀ / 2) ⊆ Metric.closedBall 0 (r₀ / 2) :=
    Metric.ball_subset_closedBall
  have hball_half_in : Metric.ball (0 : ℂ) (r₀ / 2) ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (half_le_self hr₀_pos.le)
  have hB_open : IsOpen B_half := by
    have h_eq : B_half = e.source ∩ e ⁻¹' Metric.ball 0 (r₀ / 2) := by
      ext z; simp only [B_half, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hwt : w ∈ e.target := he_tgt ▸ hball_half_in hw
        exact ⟨e.map_target hwt, by simpa [e.right_inv hwt] using hw⟩
      · rintro ⟨hz, hez⟩
        exact ⟨e z, hez, e.left_inv hz⟩
    rw [h_eq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have h_int_d2 : IntegrableOn (fderiv ℝ (fderiv ℝ (fun z ↦ (logLogU f z : ℂ)))) B_half :=
    memLp_one_iff_integrable.mp
      (hmem_K2.mono_measure (Measure.restrict_mono (Set.image_mono hball_half_sub) le_rfl))
  let h2z : ℂ → ℂ := fun z ↦
    TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z 1
  have h2z_cont : ContinuousOn h2z (B_half \ {a}) := fun z hz ↦ by
    have hz_src : z ∈ e.source := hK_sub (Set.image_mono hball_half_sub hz.1)
    have hz_ne0 : f z ≠ 0 := fun h0 ↦ hz.2 ((huniq z hz_src).mp h0)
    have hu_C3 : ContDiffAt ℝ 3 (fun y ↦ (logLogU f y : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (logLogU_contDiffAt_of_ne_zero (hfan z (hB_Ω hz_src)) hz_ne0 (hbd z (hB_Ω hz_src)))
    have h1 : ContDiffAt ℝ 2 (fun w ↦
        TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z := by
      have hconj := hu_C3.conjWirtingerDeriv_apply (m := 2) (by norm_num) 1
      have hfd : ContDiffAt ℝ 2 (fun w ↦ fderiv ℝ (fun y ↦ (logLogU f y : ℂ)) w 1) z :=
        (hu_C3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
      have heq : (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) =
          fun w ↦ fderiv ℝ (fun y ↦ (logLogU f y : ℂ)) w 1 -
            TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1 := funext fun w ↦
        eq_sub_of_add_eq
          (TauCeti.wirtingerDeriv_add_conjWirtingerDeriv (g := fun y ↦ (logLogU f y : ℂ)) (x := w)
            1)
      rw [heq]; exact hfd.sub hconj
    have h2 : ContDiffAt ℝ 1 h2z z := by
      have hconj := h1.conjWirtingerDeriv_apply (m := 1) le_rfl 1
      have hfd : ContDiffAt ℝ 1 (fun w ↦
          fderiv ℝ (fun y ↦ TauCeti.wirtingerDeriv (fun t ↦ (logLogU f t : ℂ)) y 1) w 1) z :=
        (h1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      have heq : h2z = fun w ↦
          fderiv ℝ (fun y ↦ TauCeti.wirtingerDeriv (fun t ↦ (logLogU f t : ℂ)) y 1) w 1 -
            TauCeti.conjWirtingerDeriv
              (fun y ↦ TauCeti.wirtingerDeriv (fun t ↦ (logLogU f t : ℂ)) y 1) w 1 :=
        funext fun w ↦ eq_sub_of_add_eq (TauCeti.wirtingerDeriv_add_conjWirtingerDeriv
          (g := fun y ↦ TauCeti.wirtingerDeriv (fun t ↦ (logLogU f t : ℂ)) y 1) (x := w) 1)
      rw [heq]; exact hfd.sub hconj
    exact h2.continuousAt.continuousWithinAt
  have h2z_int : IntegrableOn h2z B_half := by
    have hvol_eq : volume.restrict B_half = volume.restrict (B_half \ {a}) := by
      refine Measure.restrict_congr_set ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with z hz
      by_cases hzb : z ∈ B_half <;> simp [hzb, show z ≠ a from hz]
    have haes : AEStronglyMeasurable h2z (volume.restrict B_half) := by
      rw [hvol_eq]
      exact h2z_cont.aestronglyMeasurable (hB_open.sdiff isClosed_singleton).measurableSet
    refine h_int_d2.norm.mono' haes ?_
    rw [ae_restrict_iff' hB_open.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with z hza hzB
    have hz_src : z ∈ e.source := hK_sub (Set.image_mono hball_half_sub hzB)
    have hz_ne0 : f z ≠ 0 := fun h0 ↦ hza ((huniq z hz_src).mp h0)
    have hu_C2z : ContDiffAt ℝ 2 (fun y ↦ (logLogU f y : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (logLogU_contDiffAt_of_ne_zero (hfan z (hB_Ω hz_src)) hz_ne0 (hbd z (hB_Ω hz_src)))
    exact norm_wirtingerDeriv_wirtingerDeriv_le hu_C2z
  have h1z_int : IntegrableOn (logLogUDeriv f) B_half := by
    have hdu := (logLogUDeriv_memLpLoc_two hΩo hΩc hf hf_nz hbd).mono_exponent one_le_two
    exact memLp_one_iff_integrable.mp
      ((TauCeti.memLpLoc_iff.1 hdu K (hK_sub.trans hB_Ω) hK_cmp).mono_measure
        (Measure.restrict_mono (Set.image_mono hball_half_sub) le_rfl))
  have hvol_w : volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2)) =
      volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw
    by_cases hwb : w ∈ Metric.ball (0 : ℂ) (r₀ / 2) <;> simp [hwb, show w ≠ 0 from hw]
  have h2z_w : IntegrableOn (fun w ↦ h2z (e.symm w)) (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    change IntegrableOn h2z (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2)) at h2z_int
    rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun w hw ↦ (hesa w (hball_half_in hw)).differentiableAt) Metric.isOpen_ball.measurableSet
      (e.symm.injOn.mono (by rw [e.symm_source, he_tgt]; exact hball_half_in))] at h2z_int
    have haes : AEStronglyMeasurable (fun w ↦ h2z (e.symm w))
        (volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2))) := by
      rw [hvol_w]
      have hcont_w : ContinuousOn (fun w ↦ h2z (e.symm w)) (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) :=
        h2z_cont.comp (fun w hw ↦ (hesa w (hball_half_in hw.1)).continuousAt.continuousWithinAt)
          fun w hw ↦ ⟨⟨w, hw.1, rfl⟩, fun heq ↦ hw.2 (by
            have hwt : w ∈ e.target := he_tgt ▸ hball_half_in hw.1
            simpa [e.right_inv hwt, ‹e a = 0›] using congrArg e heq)⟩
      exact hcont_w.aestronglyMeasurable (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
    refine (h2z_int.norm.const_mul (c₁ ^ 2)⁻¹).mono' haes ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    refine Eventually.of_forall fun w hwb ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    have hc1_sq : c₁ ^ 2 ≤ ‖deriv e.symm w‖ ^ 2 :=
      pow_le_pow_left₀ hc₁.le (hds_bd w (hball_half_in hwb)).1 2
    calc ‖h2z (e.symm w)‖
        = (c₁ ^ 2)⁻¹ * (c₁ ^ 2 * ‖h2z (e.symm w)‖) := by field_simp [hc₁.ne']
      _ ≤ (c₁ ^ 2)⁻¹ * (‖deriv e.symm w‖ ^ 2 * ‖h2z (e.symm w)‖) := by gcongr
  have h1z_w : IntegrableOn (fun w ↦ logLogUDeriv f (e.symm w))
      (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    change IntegrableOn (logLogUDeriv f) (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2)) at h1z_int
    rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun w hw ↦ (hesa w (hball_half_in hw)).differentiableAt) Metric.isOpen_ball.measurableSet
      (e.symm.injOn.mono (by rw [e.symm_source, he_tgt]; exact hball_half_in))] at h1z_int
    have haes : AEStronglyMeasurable (fun w ↦ logLogUDeriv f (e.symm w))
        (volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2))) := by
      rw [hvol_w]
      have hcont_d : ContinuousOn (fun w : ℂ ↦
          (2 * w * (Real.log ‖w‖ : ℂ) * deriv e.symm w)⁻¹)
          (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) := by
        intro w hw
        have hw0 : w ≠ 0 := hw.2
        have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hwn_lt1 : ‖w‖ < 1 := by
          have hexp1 : Real.exp (-Real.exp 1) < 1 :=
            Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos 1])
          exact (dist_zero_right w ▸ Metric.mem_ball.mp (hball_half_in hw.1)).trans
            (hr₀_exp.trans hexp1)
        have hlog_ne : Real.log ‖w‖ ≠ 0 := (Real.log_neg hwn_pos hwn_lt1).ne
        have hds_ne_w : deriv e.symm w ≠ 0 := by
          intro h0
          have hge := (hds_bd w (hball_half_in hw.1)).1
          rw [h0, norm_zero] at hge
          linarith [hc₁]
        have h_den_ne : 2 * w * (Real.log ‖w‖ : ℂ) * deriv e.symm w ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hw0)
            (Complex.ofReal_ne_zero.mpr hlog_ne)) hds_ne_w
        have hc_log : ContinuousAt (fun y : ℂ ↦ (Real.log ‖y‖ : ℂ)) w :=
          Complex.continuous_ofReal.continuousAt.comp
            ((Real.continuousAt_log hwn_pos.ne').comp continuous_norm.continuousAt)
        have hc_den : ContinuousAt (fun y : ℂ ↦
            2 * y * (Real.log ‖y‖ : ℂ) * deriv e.symm y) w :=
          (((continuousAt_const.mul continuousAt_id).mul hc_log).mul
            (hesa w (hball_half_in hw.1)).deriv.continuousAt)
        exact (hc_den.inv₀ h_den_ne).continuousWithinAt
      have hcont_w : ContinuousOn (fun w ↦ logLogUDeriv f (e.symm w))
          (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) :=
        hcont_d.congr fun w hw ↦
          logLogUDeriv_comp_symm_eq hΩo hf hm_pos hB_Ω he_tgt hesa hpow ⟨hball_half_in hw.1, hw.2⟩
      exact hcont_w.aestronglyMeasurable (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
    refine (h1z_int.norm.const_mul (c₁ ^ 2)⁻¹).mono' haes ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    refine Eventually.of_forall fun w hwb ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    have hc1_sq : c₁ ^ 2 ≤ ‖deriv e.symm w‖ ^ 2 :=
      pow_le_pow_left₀ hc₁.le (hds_bd w (hball_half_in hwb)).1 2
    calc ‖logLogUDeriv f (e.symm w)‖
        = (c₁ ^ 2)⁻¹ * (c₁ ^ 2 * ‖logLogUDeriv f (e.symm w)‖) := by field_simp [hc₁.ne']
      _ ≤ (c₁ ^ 2)⁻¹ * (‖deriv e.symm w‖ ^ 2 * ‖logLogUDeriv f (e.symm w)‖) := by gcongr
  have hcb_sub_r0 : Metric.closedBall (0 : ℂ) (r₀ / 2) ⊆ Metric.ball 0 r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀_pos)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) (r₀ / 2)).exists_bound_of_continuousOn
    (hesa.deriv.deriv.continuousOn.mono hcb_sub_r0)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans
    (hM₂ 0 (Metric.mem_closedBall_self (half_pos hr₀_pos).le))
  let term1 : ℂ → ℂ := fun w ↦ h2z (e.symm w) * deriv e.symm w ^ 2
  let term2 : ℂ → ℂ := fun w ↦ logLogUDeriv f (e.symm w) * deriv (deriv e.symm) w
  have ht1_int : IntegrableOn term1 (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    have haes : AEStronglyMeasurable term1 (volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2))) :=
      h2z_w.aestronglyMeasurable.mul
        ((hesa.deriv.continuousOn.mono hball_half_in).pow 2 |>.aestronglyMeasurable
          Metric.isOpen_ball.measurableSet)
    refine (h2z_w.norm.const_mul (c₂ ^ 2)).mono' haes ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    refine Eventually.of_forall fun w hwb ↦ ?_
    have hc2_sq : ‖deriv e.symm w‖ ^ 2 ≤ c₂ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hds_bd w (hball_half_in hwb)).2 2
    dsimp only [term1]
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right hc2_sq (norm_nonneg _)
  have ht2_int : IntegrableOn term2 (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    have haes : AEStronglyMeasurable term2 (volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2))) :=
      h1z_w.aestronglyMeasurable.mul
        ((hesa.deriv.deriv.continuousOn.mono hball_half_in).aestronglyMeasurable
          Metric.isOpen_ball.measurableSet)
    refine (h1z_w.norm.const_mul M₂).mono' haes ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    refine Eventually.of_forall fun w hwb ↦ ?_
    dsimp only [term2]
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM₂ w (Metric.ball_subset_closedBall hwb)) (norm_nonneg _)
  have hsum_int : IntegrableOn (fun w ↦ term1 w + term2 w) (Metric.ball (0 : ℂ) (r₀ / 2)) :=
    ht1_int.add ht2_int
  let m : ℕ := analyticOrderNatAt f a
  let p : ℂ → ℂ := fun t ↦ t ^ m
  let rhs : ℂ → ℂ := fun w ↦
    -(1 + (Real.log (‖w‖ ^ 2) : ℂ)) / (w ^ 2 * (Real.log (‖w‖ ^ 2) : ℂ) ^ 2)
  have hrhs_eq : ∀ w ∈ Metric.ball (0 : ℂ) (r₀ / 2) \ {0}, term1 w + term2 w = rhs w := by
    intro w hw
    have hw_r0 : w ∈ Metric.ball (0 : ℂ) r₀ \ {0} := ⟨hball_half_in hw.1, hw.2⟩
    have hwt : w ∈ e.target := he_tgt ▸ hw_r0.1
    have hz_src : e.symm w ∈ e.source := e.map_target hwt
    have hz_ne0 : f (e.symm w) ≠ 0 := by
      intro h0
      exact hw.2 (by
        simpa [e.right_inv hwt, ‹e a = 0›] using congrArg e ((huniq _ hz_src).mp h0))
    have hu_C2 : ContDiffAt ℝ 2 (fun y ↦ (logLogU f y : ℂ)) (e.symm w) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (e.symm w)
        (logLogU_contDiffAt_of_ne_zero (hfan _ (hB_Ω hz_src)) hz_ne0 (hbd _ (hB_Ω hz_src)))
    have hcomp := second_wirtingerDeriv_comp_analytic hu_C2 (hesa w hw_r0.1)
    have h1w := wirtingerDeriv_logLogU_of_ne_zero (hfan _ (hB_Ω hz_src)) hz_ne0
      (hbd _ (hB_Ω hz_src))
    have h_lhs : term1 w + term2 w = TauCeti.wirtingerDeriv
        (fun y ↦ TauCeti.wirtingerDeriv ((fun y ↦ (logLogU f y : ℂ)) ∘ e.symm) y 1) w 1 := by
      dsimp only [term1, term2, h2z]
      rw [hcomp, h1w]
    have hev_first : (fun y ↦ TauCeti.wirtingerDeriv
          ((fun y ↦ (logLogU f y : ℂ)) ∘ e.symm) y 1) =ᶠ[𝓝 w]
        fun y ↦ TauCeti.wirtingerDeriv (fun t ↦ (logLogU p t : ℂ)) y 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw_r0.1] with y hy
      have hev_y : ((fun z ↦ (logLogU f z : ℂ)) ∘ e.symm) =ᶠ[𝓝 y]
          fun t ↦ (logLogU p t : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with t ht
        have htt : t ∈ e.target := he_tgt ▸ ht
        dsimp only [Function.comp_apply, p, m]
        rw [logLogU_def, logLogU_def, hpow _ (e.map_target htt), e.right_inv htt]
      exact congrArg (· (1 : ℂ)) hev_y.wirtingerDeriv_eq
    have hpm_ne : p w ≠ 0 := pow_ne_zero m hw.2
    have hpm_bd : ‖p w‖ < 1 / 10 := by
      have hw_lt1 : ‖w‖ < 1 := by
        have hexp1 : Real.exp (-Real.exp 1) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos 1])
        exact (dist_zero_right w ▸ Metric.mem_ball.mp hw_r0.1).trans (hr₀_exp.trans hexp1)
      have hpow_le : ‖w‖ ^ m ≤ ‖w‖ := pow_le_of_le_one (norm_nonneg w) hw_lt1.le hm_pos.ne'
      have hwr : ‖w‖ < Real.exp (-Real.exp 1) :=
        (dist_zero_right w ▸ Metric.mem_ball.mp hw_r0.1).trans hr₀_exp
      simpa [p, norm_pow] using hpow_le.trans_lt (hwr.trans exp_neg_exp_one_lt_one_div_ten)
    have h_p2 : TauCeti.wirtingerDeriv
          (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (logLogU p y : ℂ)) w 1) w 1 =
        deriv (deriv p) w / (p w * (Real.log (‖p w‖ ^ 2) : ℂ)) -
          (deriv p w / p w) ^ 2 / (Real.log (‖p w‖ ^ 2) : ℂ) -
          (deriv p w / p w) ^ 2 / (Real.log (‖p w‖ ^ 2) : ℂ) ^ 2 := by
      have hp_eq : p = (id ^ m : ℂ → ℂ) := rfl
      simpa only [← hp_eq] using
        second_wirtingerDeriv_logLogU_of_ne_zero (analyticAt_id.pow m) hpm_ne hpm_bd
    have hlog_p : Real.log (‖p w‖ ^ 2) = (m : ℝ) * Real.log (‖w‖ ^ 2) := by
      simp only [p, norm_pow, ← pow_mul, mul_comm m 2, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw.2
    have hwn_lt1 : ‖w‖ < 1 := by
      have hexp1 : Real.exp (-Real.exp 1) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos 1])
      exact (dist_zero_right w ▸ Metric.mem_ball.mp hw_r0.1).trans (hr₀_exp.trans hexp1)
    have hLw_ne : (Real.log (‖w‖ ^ 2) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.mpr ?_
      rw [Real.log_pow]; push_cast
      exact mul_ne_zero two_ne_zero (Real.log_neg hwn_pos hwn_lt1).ne
    have hpow2 := second_deriv_pow_self_div hm_pos hw.2
    have hpow1 := deriv_pow_self_mul hm_pos hw.2
    rw [h_lhs, congrArg (· (1 : ℂ)) hev_first.wirtingerDeriv_eq, h_p2]
    dsimp only [rhs]
    rw [hlog_p]
    push_cast
    have hsplit : deriv (deriv p) w / (p w * ((m : ℂ) * (Real.log (‖w‖ ^ 2) : ℂ))) -
          (deriv p w / p w) ^ 2 / ((m : ℂ) * (Real.log (‖w‖ ^ 2) : ℂ)) -
          (deriv p w / p w) ^ 2 / ((m : ℂ) * (Real.log (‖w‖ ^ 2) : ℂ)) ^ 2 =
        (deriv (deriv p) w / p w - (deriv p w / p w) ^ 2) /
          ((m : ℂ) * (Real.log (‖w‖ ^ 2) : ℂ)) -
          (deriv p w / p w) ^ 2 / ((m : ℂ) ^ 2 * (Real.log (‖w‖ ^ 2) : ℂ) ^ 2) := by
      ring
    rw [hsplit, show p = fun y : ℂ ↦ y ^ m from rfl, show (m : ℕ) = analyticOrderNatAt f a from rfl,
      hpow2, hpow1]
    have hord_ne : (analyticOrderNatAt f a : ℂ) ≠ 0 := hm_ne
    field_simp [hw.2, hord_ne, hLw_ne]
    ring
  have hrhs_int : IntegrableOn rhs (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    refine hsum_int.congr_fun_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw0 hwb
    exact hrhs_eq w ⟨hwb, hw0⟩
  have hrad_int : IntegrableOn (fun w : ℂ ↦ (4 * ‖w‖ ^ 2 * |Real.log ‖w‖|)⁻¹)
      (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    have hmeas : Measurable (fun w : ℂ ↦ (4 * ‖w‖ ^ 2 * |Real.log ‖w‖|)⁻¹) :=
      (((measurable_const.mul (continuous_norm.measurable.pow_const 2)).mul
        (continuous_abs.measurable.comp (Real.measurable_log.comp continuous_norm.measurable)))).inv
    refine hrhs_int.norm.mono' hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw0 hwb
    have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hwn_exp : ‖w‖ < Real.exp (-1) :=
      (dist_zero_right w ▸ Metric.mem_ball.mp (hball_half_in hwb)).trans
        (hr₀_exp.trans (Real.exp_lt_exp.mpr (by linarith [Real.add_one_lt_exp one_ne_zero])))
    have hlog_lt : Real.log ‖w‖ < -1 := (Real.log_lt_iff_lt_exp hwn_pos).mpr hwn_exp
    have hlog_sq_le : Real.log (‖w‖ ^ 2) < -2 := by
      rw [Real.log_pow]; push_cast; linarith
    have hnum_ge : |Real.log ‖w‖| ≤ |1 + Real.log (‖w‖ ^ 2)| := by
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith), Real.log_pow]
      push_cast; linarith
    have h_abs_sq : |Real.log (‖w‖ ^ 2)| = 2 * |Real.log ‖w‖| := by
      rw [Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos two_pos]
    have hden_pos : 0 < 4 * ‖w‖ ^ 2 * |Real.log ‖w‖| ^ 2 := by
      positivity [hwn_pos, abs_pos.mpr (by linarith : Real.log ‖w‖ ≠ 0)]
    have hrhs_norm : ‖rhs w‖ = |1 + Real.log (‖w‖ ^ 2)| / (4 * ‖w‖ ^ 2 * |Real.log ‖w‖| ^ 2) := by
      dsimp only [rhs]
      rw [norm_div, norm_neg, show (1 + (Real.log (‖w‖ ^ 2) : ℂ)) =
          ((1 + Real.log (‖w‖ ^ 2) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, h_abs_sq]
      ring_nf
    rw [Real.norm_of_nonneg (by positivity), hrhs_norm]
    calc (4 * ‖w‖ ^ 2 * |Real.log ‖w‖|)⁻¹
        = |Real.log ‖w‖| / (4 * ‖w‖ ^ 2 * |Real.log ‖w‖| ^ 2) := by
          have hl : |Real.log ‖w‖| ≠ 0 := abs_ne_zero.mpr (by linarith)
          field_simp [hwn_pos.ne', hl]
      _ ≤ |1 + Real.log (‖w‖ ^ 2)| / (4 * ‖w‖ ^ 2 * |Real.log ‖w‖| ^ 2) :=
          div_le_div_of_nonneg_right hnum_ge hden_pos.le
  have hrad_meas : Measurable (fun r : ℝ ↦ (4 * r ^ 2 * |Real.log r|)⁻¹) :=
    (((measurable_const.mul (measurable_id.pow_const 2)).mul
      (continuous_abs.measurable.comp Real.measurable_log))).inv
  rw [integrableOn_ball_radial_iff hrad_meas] at hrad_int
  have hr₀_lt1 : r₀ / 2 < 1 := by
    have hexp1 : Real.exp (-Real.exp 1) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos 1])
    linarith [half_lt_self hr₀_pos]
  have heq_r : EqOn (fun r : ℝ ↦ r * (4 * r ^ 2 * |Real.log r|)⁻¹)
      (fun r : ℝ ↦ (4 : ℝ)⁻¹ * (r * |Real.log r|)⁻¹) (Ioo 0 (r₀ / 2)) := fun r hr ↦ by
    have hr0 : r ≠ 0 := hr.1.ne'
    field_simp [hr0]
  have hbad : IntegrableOn (fun r : ℝ ↦ (r * |Real.log r|)⁻¹) (Ioo 0 (r₀ / 2)) := by
    have h4 : IntegrableOn (fun r : ℝ ↦ 4 * ((4 : ℝ)⁻¹ * (r * |Real.log r|)⁻¹)) (Ioo 0 (r₀ / 2)) :=
      (hrad_int.congr_fun heq_r measurableSet_Ioo).const_mul 4
    refine h4.congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
    ring
  exact not_integrableOn_Ioo_inv_mul_abs_log (half_pos hr₀_pos) hr₀_lt1 hbad

/-- **Theorem 1.4**: Universal Calderón–Zygmund counterexample at the
endpoint `p = 1`. For any domain `Ω ⊂ ℂ` and nonconstant holomorphic function `f` on `Ω` with
`‖f‖ < 1 / 10` and `Z(f) ≠ ∅`, `u = log(-log|f|²)` and `g_u = Δ u` (`0` on `Z(f)`) satisfy:
1. `u ∈ W^{1,2}_{loc}(Ω)`, while `u ∉ W^{1,p}_{loc}` near `Z(f)` for every `p > 2`;
2. `g_u ∈ L¹_{loc}(Ω)`;
3. `Δ u = g_u` in the sense of distributions on `Ω`;
4. `u ∉ W^{2,1}_{loc}` near `Z(f)`. -/
theorem theorem_endpoint_L1_u {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω)
    (hf_nc : ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ ≠ f z₂) (hf_zero : ∃ a ∈ Ω, f a = 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    TauCeti.MemWkpLoc 2 Ω 1 (logLogU f) ∧
      (∀ {p : ℝ≥0∞}, 2 < p → ∀ {V : Opens ℂ}, (V : Set ℂ) ⊆ Ω →
        (∃ a ∈ (V : Set ℂ), f a = 0) → ¬ TauCeti.MemWkpLoc p V 1 (logLogU f)) ∧
      (∀ {p : ℝ≥0∞}, 2 < p → ¬ TauCeti.MemWkpLoc p Ω 1 (logLogU f)) ∧
      TauCeti.MemLpLoc 1 Ω (logLogG f) ∧
      HasWeakLaplacianOn ⟨Ω, hΩo⟩ (logLogU f) (logLogG f) ∧
      (∀ {V : Opens ℂ}, (V : Set ℂ) ⊆ Ω → (∃ a ∈ (V : Set ℂ), f a = 0) →
        ¬ TauCeti.MemWkpLoc 1 V 2 (logLogU f)) ∧
      ¬ TauCeti.MemWkpLoc 1 Ω 2 (logLogU f) :=
  have hf_nz := exists_ne_zero_of_ne hf_nc
  ⟨lemma_logLogU_memWkpLoc_two hΩo hΩc hf hf_nz hbd,
    fun {_p} hp {V} hVΩ hV_zero ↦
      logLogU_not_memWkpLoc_gt_two hΩo hΩc hf hf_nz hbd hp (V := V) hVΩ hV_zero,
    fun {_p} hp ↦ logLogU_not_memWkpLoc_gt_two hΩo hΩc hf hf_nz hbd hp
      (V := ⟨Ω, hΩo⟩) Subset.rfl hf_zero,
    logLogG_memLpLoc_one hΩo hΩc hf hf_nz hbd,
    logLogU_hasWeakLaplacianOn hΩc hf hf_nz hbd,
    fun {V} hVΩ hV_zero ↦
      logLogU_not_memWkpLoc_one hΩo hΩc hf hf_nz hbd (V := V) hVΩ hV_zero,
    logLogU_not_memWkpLoc_one hΩo hΩc hf hf_nz hbd (V := ⟨Ω, hΩo⟩) Subset.rfl hf_zero⟩

example :
    TauCeti.MemWkpLoc 2 (Metric.ball (0 : ℂ) (1 / 20)) 1 (logLogU id) ∧
      (∀ {p : ℝ≥0∞}, 2 < p → ¬ TauCeti.MemWkpLoc p (Metric.ball (0 : ℂ) (1 / 20)) 1 (logLogU id)) ∧
      TauCeti.MemLpLoc 1 (Metric.ball (0 : ℂ) (1 / 20)) (logLogG id) ∧
      HasWeakLaplacianOn ⟨Metric.ball (0 : ℂ) (1 / 20), Metric.isOpen_ball⟩
        (logLogU id) (logLogG id) ∧
      ¬ TauCeti.MemWkpLoc 1 (Metric.ball (0 : ℂ) (1 / 20)) 2 (logLogU id) := by
  have h := theorem_endpoint_L1_u (f := id) (Ω := Metric.ball (0 : ℂ) (1 / 20))
    Metric.isOpen_ball (convex_ball (0 : ℂ) (1 / 20)).isPreconnected
    differentiableOn_id
    ⟨0, Metric.mem_ball_self (by norm_num), 1 / 40,
      Metric.mem_ball.mpr (by norm_num), by norm_num⟩
    ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩
    fun z hz ↦ by
      simpa [dist_zero_right] using (Metric.mem_ball.mp hz).trans (by norm_num)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

end MainParts

end Papers.arxiv_2609_02601
