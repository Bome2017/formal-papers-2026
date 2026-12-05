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
public import Papers.arxiv_2609_02601.LogLogSobolev
public import Papers.arxiv_2609_02601.RecipLogLogWeakDeriv
public import Papers.arxiv_2609_02601.Removability
public import TauCeti.Analysis.Sobolev.Local.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2609_02601.AnnulusGreen
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Local.Locality
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Second-order weak derivatives and `W^{2,1}_{loc}` regularity of `v` (Theorem 1.5(4))

Formalization of the local `L¹` integrability of the pure second Wirtinger derivative `∂_z² v`,
the distributional identity `∂_z² v = recipLogLogVPureSecond f` across `Z(f)` via Lemma 3.3, and
algebraic recovery of the full second-order weak Fréchet derivative showing `v ∈ W^{2,1}_{loc}(Ω)`
in **Theorem 1.5(4)** of `arXiv:2609.02601`.

## Main declarations

* `Papers.arxiv_2609_02601.recipLogLogVPureSecond_pow_eq`: exact monomial `w^m` formula with the
  `m² - m(m - 1) = m` cancellation.
* `Papers.arxiv_2609_02601.recipLogLogVPureSecond_comp_symm_identity`: conformal
  change-of-variables identity linking `recipLogLogVPureSecond (fun t ↦ t ^ m)` and
  `recipLogLogVPureSecond f`.
* `Papers.arxiv_2609_02601.recipLogLogVPureSecond_memLpLoc_one`: `∂_z² v ∈ L¹_{loc}(Ω)`.
* `Papers.arxiv_2609_02601.recipLogLogV_hasWeakPureSecondWirtingerDerivOn`: distributional
  `∂_z² v` across `Z(f)` via Lemma 3.3.
* `Papers.arxiv_2609_02601.recipLogLogV_memWkpLoc_one_two`: **Theorem 1.5(4)**
  (`v ∈ W^{2,1}_{loc}(Ω)`).
-/

public noncomputable section

open Complex Filter InnerProductSpace LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Laplacian RealInnerProductSpace Topology

namespace Papers.arxiv_2609_02601

section Helpers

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

private lemma eight_thirds_le_exp_one : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_pow, div_one] at hs
  norm_num at hs
  linarith

private lemma deriv_pow_self_mul {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : w ≠ 0) :
    deriv (fun y : ℂ ↦ y ^ m) w / w ^ m = (m : ℂ) / w := by
  have hd : deriv (fun y : ℂ ↦ y ^ m) w = (m : ℂ) * w ^ (m - 1) := by simp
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

private lemma exists_isolated_zero_ball {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    {z : ℂ} (hzΩ : z ∈ Ω) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall z R ⊆ Ω ∧ ∀ w ∈ Metric.ball z R, f w = 0 → w = z := by
  obtain ⟨r_cmp, hr_cmp, hcb_Ω⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hzΩ)
  let r₁ := r_cmp / 2
  have hr₁ : 0 < r₁ := half_pos hr_cmp
  have hcb₁ : Metric.closedBall z r₁ ⊆ Ω := fun w hw ↦
    hcb_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hr_cmp)))
  obtain ⟨hfin, _⟩ := finite_zeros_of_isCompact hΩo hΩc hf hf_nz
    (isCompact_closedBall z r₁) hcb₁
  classical
  let S : Finset ℂ := hfin.toFinset.erase z
  let R : ℝ := if hS : S.Nonempty then min r₁ ((S.inf' hS fun w ↦ dist w z) / 2) else r₁
  have hR_pos : 0 < R := by
    dsimp only [R]; split_ifs with hS
    · refine lt_min hr₁ (half_pos ?_)
      rw [Finset.lt_inf'_iff]; intro w hw
      exact dist_pos.mpr (Finset.mem_erase.mp hw).1
    · exact hr₁
  have hR_le : R ≤ r₁ := by
    dsimp only [R]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨R, hR_pos, (Metric.closedBall_subset_closedBall hR_le).trans hcb₁, fun w hw hfw ↦ ?_⟩
  by_contra hne
  have hw1 : w ∈ Metric.closedBall z r₁ :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball hR_le hw)
  have hwS : w ∈ S := Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr ⟨hw1, hfw⟩⟩
  have hS_ne : S.Nonempty := ⟨w, hwS⟩
  have hdist : dist w z < R := Metric.mem_ball.mp hw
  have hR_le_half : R ≤ (S.inf' hS_ne fun y ↦ dist y z) / 2 := by
    dsimp only [R]; simp only [hS_ne, ↓reduceDIte]; exact min_le_right _ _
  have hinf_le : S.inf' hS_ne (fun y ↦ dist y z) ≤ dist w z :=
    Finset.inf'_le (fun y ↦ dist y z) hwS
  linarith [dist_pos.mpr hne]

private lemma coe_lineDerivCLM_comp_apply {Ω : Opens ℂ} (φ : 𝓓(Ω, ℝ)) (v w x : ℂ) :
    ((TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ w
      (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ v φ) : 𝓓(Ω, ℝ)) : ℂ → ℝ) x =
      fderiv ℝ (fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y v) x w := by
  rw [TestFunction.lineDerivCLM_apply_of_le (k := ⊤) le_top,
    show ((TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ v φ : 𝓓(Ω, ℝ)) : ℂ → ℝ) =
      fun y ↦ lineDeriv ℝ (φ : ℂ → ℝ) y v from
        funext fun y ↦ TestFunction.lineDerivCLM_apply_of_le (k := ⊤) le_top,
    TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv]

private lemma second_wirtingerDeriv_ofReal_eq {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (u y : ℂ)) w 1) z 1 =
      ((fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 : ℂ) -
        fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I -
        2 * I * fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z I) / 4 := by
  have hev_cd : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 u w := hu.eventually (by simp)
  have h1 : (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (u y : ℂ)) w 1) =ᶠ[𝓝 z]
      fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ u w 1 : ℂ) - I * fderiv ℝ u w I) := by
    filter_upwards [hev_cd] with w hw
    have hw_d : DifferentiableAt ℝ u w := hw.differentiableAt (by norm_num)
    have hfd (v : ℂ) : fderiv ℝ (fun y ↦ (u y : ℂ)) w v = (fderiv ℝ u w v : ℂ) := by
      have h := (Complex.ofRealCLM.hasFDerivAt.comp w hw_d.hasFDerivAt).fderiv
      change fderiv ℝ (fun y ↦ (u y : ℂ)) w = _ at h; rw [h]; simp
    rw [TauCeti.wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul, hfd 1,
      show (I • (1 : ℂ)) = I by simp, hfd I]
  have hd_of (v : ℂ) : DifferentiableAt ℝ (fun y ↦ (fderiv ℝ u y v : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const v))
  have hfd_of (v x : ℂ) : fderiv ℝ (fun y ↦ (fderiv ℝ u y v : ℂ)) z x =
      (fderiv ℝ (fun w ↦ fderiv ℝ u w v) z x : ℂ) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp z
      ((((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const v)).hasFDerivAt)).fderiv
    change fderiv ℝ (fun y ↦ (fderiv ℝ u y v : ℂ)) z = _ at h; rw [h]; simp
  have hd2 (x : ℂ) :
      fderiv ℝ (fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ u w 1 : ℂ) - I * fderiv ℝ u w I)) z x =
        (2 : ℂ)⁻¹ * ((fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z x : ℂ) -
          I * fderiv ℝ (fun w ↦ fderiv ℝ u w I) z x) := by
    have h := (((hd_of 1).hasFDerivAt.sub ((hd_of I).hasFDerivAt.const_mul I)).const_mul
      (2 : ℂ)⁻¹).fderiv
    change fderiv ℝ (fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ u w 1 : ℂ) - I * fderiv ℝ u w I)) z = _ at h
    rw [h]; simp [hfd_of]
  have hsymm : fderiv ℝ (fun w ↦ fderiv ℝ u w I) z 1 = fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z I := by
    have hDu : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [TauCeti.fderiv_clm_apply_const_apply hDu I 1, TauCeti.fderiv_clm_apply_const_apply hDu 1 I]
    exact (hu.isSymmSndFDerivAt (by simp)).eq 1 I
  rw [h1.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul, hd2 1,
    show (I • (1 : ℂ)) = I by simp, hd2 I, hsymm]
  ring_nf; rw [Complex.I_sq]; ring

private lemma continuousOn_second_wirtingerDeriv_ofReal {Ω : Opens ℂ} {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (fun z ↦ TauCeti.wirtingerDeriv
      (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (u y : ℂ)) w 1) z 1) Ω := by
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    (hu.fderiv_of_isOpen Ω.isOpen (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      Ω.isOpen le_rfl
  have hcomp (v w : ℂ) : ContinuousOn (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y v) z w) Ω := by
    refine ((hD2.clm_apply (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ w) Ω)).clm_apply
        (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ v) Ω)).congr fun z hz ↦ ?_
    have hDu : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (((hu.contDiffAt (Ω.isOpen.mem_nhds hz)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero)
    exact TauCeti.fderiv_clm_apply_const_apply hDu v w
  have hc : ContinuousOn (fun z ↦ ((fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 : ℂ) -
        fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I -
        2 * I * fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z I) / 4) Ω :=
    (((Complex.continuous_ofReal.comp_continuousOn (hcomp 1 1)).sub
      (Complex.continuous_ofReal.comp_continuousOn (hcomp I I))).sub
      (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (hcomp 1 I)))).div_const 4
  exact hc.congr fun z hz ↦ second_wirtingerDeriv_ofReal_eq (hu.contDiffAt (Ω.isOpen.mem_nhds hz))

private lemma hasWeakPureSecondWirtingerDerivOn_of_contDiffOn {Ω : Opens ℂ} {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) :
    HasWeakPureSecondWirtingerDerivOn Ω (fun z ↦ (u z : ℂ))
      (fun z ↦ TauCeti.wirtingerDeriv
        (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (u y : ℂ)) w 1) z 1) := by
  have hu_loc : LocallyIntegrableOn u Ω volume :=
    hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have huC_loc : LocallyIntegrableOn (fun z ↦ (u z : ℂ)) Ω volume :=
    (Complex.continuous_ofReal.comp_continuousOn hu.continuousOn).locallyIntegrableOn
      Ω.isOpen.measurableSet
  have hzz_cont := continuousOn_second_wirtingerDeriv_ofReal hu
  have hzz_loc : LocallyIntegrableOn (fun z ↦ TauCeti.wirtingerDeriv
      (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (u y : ℂ)) w 1) z 1) Ω volume :=
    hzz_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  refine (hasWeakPureSecondWirtingerDerivOn_iff Ω _ _).2 ⟨huC_loc, hzz_loc, fun φ ↦ ?_⟩
  have h11 : ∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 * u z =
      ∫ z, (φ : ℂ → ℝ) z * fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 := by
    simpa only [smul_eq_mul] using
      hu.integral_fderiv_fderiv_smul_eq_integral_smul_fderiv_fderiv φ 1
  have hII : ∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I * u z =
      ∫ z, (φ : ℂ → ℝ) z * fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I := by
    simpa only [smul_eq_mul] using
      hu.integral_fderiv_fderiv_smul_eq_integral_smul_fderiv_fderiv φ I
  have h1I : ∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I * u z =
      ∫ z, (φ : ℂ → ℝ) z * fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z I := by
    have hu_fd : TauCeti.HasWeakFDerivOn volume Ω u (fderiv ℝ u) := by
      refine TauCeti.hasWeakFDerivOn_of_differentiableOn
        ((hu.continuousOn_fderiv_of_isOpen Ω.isOpen (by norm_num)).locallyIntegrableOn
          Ω.isOpen.measurableSet)
        fun z hz ↦ (hu.differentiableOn (by norm_num)).differentiableAt (Ω.isOpen.mem_nhds hz)
    have hu1_cd : ContDiffOn ℝ 1 (fun w ↦ fderiv ℝ u w 1) Ω :=
      (hu.fderiv_of_isOpen Ω.isOpen (m := 1) (by norm_num)).clm_apply contDiffOn_const
    have hu1_fd : TauCeti.HasWeakFDerivOn volume Ω (fun w ↦ fderiv ℝ u w 1)
        (fderiv ℝ (fun w ↦ fderiv ℝ u w 1)) := by
      refine TauCeti.hasWeakFDerivOn_of_differentiableOn
        ((hu1_cd.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
          Ω.isOpen.measurableSet)
        fun z hz ↦ (hu1_cd.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hz)
    have step1 := (hu_fd.hasWeakLineDerivOn 1).integral_lineDeriv_smul_eq_neg_integral_smul
      (∂_{I} φ : 𝓓(Ω, ℝ))
    have step2 := (hu1_fd.hasWeakLineDerivOn I).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hcoe_I : ((∂_{I} φ : 𝓓(Ω, ℝ)) : ℂ → ℝ) = fun y ↦ lineDeriv ℝ (φ : ℂ → ℝ) y I :=
      funext fun y ↦ TestFunction.lineDerivOp_apply φ I y
    have hL : ∫ z, lineDeriv ℝ ((∂_{I} φ : 𝓓(Ω, ℝ)) : ℂ → ℝ) z 1 • u z =
        ∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I * u z := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hDφ : DifferentiableAt ℝ (fderiv ℝ (φ : ℂ → ℝ)) z :=
        (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
      have hsymm_φ : fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z 1 =
          fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I := by
        rw [TauCeti.fderiv_clm_apply_const_apply hDφ I 1,
          TauCeti.fderiv_clm_apply_const_apply hDφ 1 I]
        exact ((φ.contDiff.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq 1 I
      dsimp only
      rw [smul_eq_mul, hcoe_I, TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv, hsymm_φ]
    have hM : ∫ z, ((∂_{I} φ : 𝓓(Ω, ℝ)) : ℂ → ℝ) z • fderiv ℝ u z 1 =
        ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • fderiv ℝ u z 1 := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [TestFunction.lineDerivOp_apply]
    rw [hL, hM, step2, neg_neg] at step1
    simpa only [smul_eq_mul] using step1
  have hL_split :
      (∫ z, TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 •
          (u z : ℂ)) =
        (4 : ℂ)⁻¹ * ((∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 * u z : ℝ) : ℂ) -
        (4 : ℂ)⁻¹ * ((∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I * u z : ℝ) : ℂ) -
        (I / 2) * ((∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I * u z : ℝ) : ℂ) := by
    have hi1_base : Integrable
        (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 * u z) := by
      simpa only [coe_lineDerivCLM_comp_apply, smul_eq_mul] using
        TestFunction.integrable_smul (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (1 : ℂ)
          (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (1 : ℂ) φ)) hu_loc
    have hi2_base : Integrable
        (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I * u z) := by
      simpa only [coe_lineDerivCLM_comp_apply, smul_eq_mul] using
        TestFunction.integrable_smul (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (I : ℂ)
          (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (I : ℂ) φ)) hu_loc
    have hi3_base : Integrable
        (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I * u z) := by
      simpa only [coe_lineDerivCLM_comp_apply, smul_eq_mul] using
        TestFunction.integrable_smul (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (I : ℂ)
          (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (1 : ℂ) φ)) hu_loc
    have hi1 : Integrable (fun z ↦ (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 : ℂ) *
        (u z : ℂ)) :=
      (Complex.ofRealCLM.integrable_comp hi1_base).congr (ae_of_all _ fun z ↦ by simp)
    have hi2 : Integrable (fun z ↦ (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I : ℂ) *
        (u z : ℂ)) :=
      (Complex.ofRealCLM.integrable_comp hi2_base).congr (ae_of_all _ fun z ↦ by simp)
    have hi3 : Integrable (fun z ↦ (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I : ℂ) *
        (u z : ℂ)) :=
      (Complex.ofRealCLM.integrable_comp hi3_base).congr (ae_of_all _ fun z ↦ by simp)
    have hrew : (fun z ↦ TauCeti.wirtingerDeriv
          (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 • (u z : ℂ)) =
        fun z ↦ (4 : ℂ)⁻¹ * ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 : ℂ) * (u z : ℂ)) -
          (4 : ℂ)⁻¹ * ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I : ℂ) * (u z : ℂ)) -
          (I / 2) * ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I : ℂ) * (u z : ℂ)) := by
      ext z; rw [wirtingerDeriv_wirtingerDeriv_ofReal_eq, smul_eq_mul]; ring
    have hi1' : Integrable (fun z ↦ (4 : ℂ)⁻¹ *
        ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 : ℂ) * (u z : ℂ))) := hi1.const_mul _
    have hi2' : Integrable (fun z ↦ (4 : ℂ)⁻¹ *
        ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I : ℂ) * (u z : ℂ))) := hi2.const_mul _
    have hi3' : Integrable (fun z ↦ (I / 2) *
        ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I : ℂ) * (u z : ℂ))) := hi3.const_mul _
    have hi12' : Integrable (fun z ↦ (4 : ℂ)⁻¹ *
          ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 : ℂ) * (u z : ℂ)) -
        (4 : ℂ)⁻¹ * ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I : ℂ) * (u z : ℂ))) :=
      hi1'.sub hi2'
    rw [hrew, integral_sub hi12' hi3', integral_sub hi1' hi2',
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hc1 := Complex.ofRealCLM.integral_comp_comm hi1_base
    have hc2 := Complex.ofRealCLM.integral_comp_comm hi2_base
    have hc3 := Complex.ofRealCLM.integral_comp_comm hi3_base
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul] at hc1 hc2 hc3
    rw [← hc1, ← hc2, ← hc3]
  have hR_split :
      (∫ z, (φ : ℂ → ℝ) z • TauCeti.wirtingerDeriv
          (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (u y : ℂ)) w 1) z 1) =
        (4 : ℂ)⁻¹ * ((∫ z, (φ : ℂ → ℝ) z * fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 : ℝ) : ℂ) -
        (4 : ℂ)⁻¹ * ((∫ z, (φ : ℂ → ℝ) z * fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I : ℝ) : ℂ) -
        (I / 2) * ((∫ z, (φ : ℂ → ℝ) z * fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z I : ℝ) : ℂ) := by
    have hD2_loc (v w : ℂ) :
        LocallyIntegrableOn (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y v) z w) Ω volume := by
      have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
        (hu.fderiv_of_isOpen Ω.isOpen (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
          Ω.isOpen le_rfl
      refine (((hD2.clm_apply (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ w) Ω)).clm_apply
          (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ v) Ω)).congr
        fun z hz ↦ ?_).locallyIntegrableOn Ω.isOpen.measurableSet
      exact TauCeti.fderiv_clm_apply_const_apply
        (((hu.contDiffAt (Ω.isOpen.mem_nhds hz)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero) v w
    have hi1 : Integrable (fun z ↦ ((φ : ℂ → ℝ) z : ℂ) *
        (fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 : ℂ)) := by
      refine (Complex.ofRealCLM.integrable_comp
        (TestFunction.integrable_smul φ (hD2_loc 1 1))).congr
        (ae_of_all _ fun z ↦ by simp [smul_eq_mul])
    have hi2 : Integrable (fun z ↦ ((φ : ℂ → ℝ) z : ℂ) *
        (fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I : ℂ)) := by
      refine (Complex.ofRealCLM.integrable_comp
        (TestFunction.integrable_smul φ (hD2_loc I I))).congr
        (ae_of_all _ fun z ↦ by simp [smul_eq_mul])
    have hi3 : Integrable (fun z ↦ ((φ : ℂ → ℝ) z : ℂ) *
        (fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z I : ℂ)) := by
      refine (Complex.ofRealCLM.integrable_comp
        (TestFunction.integrable_smul φ (hD2_loc 1 I))).congr
        (ae_of_all _ fun z ↦ by simp [smul_eq_mul])
    have hrew : (fun z ↦ (φ : ℂ → ℝ) z • TauCeti.wirtingerDeriv
          (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (u y : ℂ)) w 1) z 1) =
        fun z ↦ (4 : ℂ)⁻¹ * (((φ : ℂ → ℝ) z : ℂ) *
            (fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 : ℂ)) -
          (4 : ℂ)⁻¹ * (((φ : ℂ → ℝ) z : ℂ) *
            (fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I : ℂ)) -
          (I / 2) * (((φ : ℂ → ℝ) z : ℂ) *
            (fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z I : ℂ)) := by
      ext z
      by_cases hz : z ∈ (Ω : Set ℂ)
      · rw [Complex.real_smul,
          second_wirtingerDeriv_ofReal_eq (hu.contDiffAt (Ω.isOpen.mem_nhds hz))]
        ring
      · have hφ0 : (φ : ℂ → ℝ) z = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hz (φ.tsupport_subset h)
        simp [hφ0]
    have hi1' : Integrable (fun z ↦ (4 : ℂ)⁻¹ * (((φ : ℂ → ℝ) z : ℂ) *
        (fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 : ℂ))) := hi1.const_mul (4 : ℂ)⁻¹
    have hi2' : Integrable (fun z ↦ (4 : ℂ)⁻¹ * (((φ : ℂ → ℝ) z : ℂ) *
        (fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I : ℂ))) := hi2.const_mul (4 : ℂ)⁻¹
    have hi3' : Integrable (fun z ↦ (I / 2) * (((φ : ℂ → ℝ) z : ℂ) *
        (fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z I : ℂ))) := hi3.const_mul (I / 2)
    have hi12' : Integrable (fun z ↦ (4 : ℂ)⁻¹ * (((φ : ℂ → ℝ) z : ℂ) *
          (fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 : ℂ)) -
        (4 : ℂ)⁻¹ * (((φ : ℂ → ℝ) z : ℂ) *
          (fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I : ℂ))) := hi1'.sub hi2'
    rw [hrew, integral_sub hi12' hi3', integral_sub hi1' hi2',
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hc1 := Complex.ofRealCLM.integral_comp_comm (TestFunction.integrable_smul φ (hD2_loc 1 1))
    have hc2 := Complex.ofRealCLM.integral_comp_comm (TestFunction.integrable_smul φ (hD2_loc I I))
    have hc3 := Complex.ofRealCLM.integral_comp_comm (TestFunction.integrable_smul φ (hD2_loc 1 I))
    simp only [Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul] at hc1 hc2 hc3
    rw [← hc1, ← hc2, ← hc3]
  rw [hL_split, hR_split, h11, hII, h1I]

private lemma hasWeakPureSecondWirtingerDerivOn_congr_ae {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {Ω : Opens ℂ} {u u' h h' : ℂ → F}
    (hw : HasWeakPureSecondWirtingerDerivOn Ω u h)
    (hu : u =ᵐ[volume.restrict Ω] u') (hh : h =ᵐ[volume.restrict Ω] h') :
    HasWeakPureSecondWirtingerDerivOn Ω u' h' := by
  obtain ⟨hw1, hw21, hw22⟩ := (hasWeakPureSecondWirtingerDerivOn_iff Ω u h).mp hw
  refine (hasWeakPureSecondWirtingerDerivOn_iff Ω u' h').mpr ⟨hw1.congr hu, hw21.congr hh,
    fun φ ↦ ?_⟩
  have hL : (∫ z, TauCeti.wirtingerDeriv
        (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 • u' z) =
      ∫ z, TauCeti.wirtingerDeriv
        (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 • u z := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hu] with z hz
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · rw [hz hzΩ]
    · have hφ0 : ∀ᶠ y in 𝓝 z, (φ : ℂ → ℝ) y = 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
          fun h ↦ hzΩ (φ.tsupport_subset h)] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hd1 : (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
          fun h ↦ hzΩ (φ.tsupport_subset h)] with w hw
        have h0 : (fun y ↦ (φ y : ℂ)) =ᶠ[𝓝 w] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        simp [h0.wirtingerDeriv_eq]
      have hd2 : TauCeti.wirtingerDeriv
          (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 = 0 := by
        simp [hd1.wirtingerDeriv_eq]
      rw [hd2, zero_smul, zero_smul]
  have hR : (∫ z, (φ : ℂ → ℝ) z • h' z) = ∫ z, (φ : ℂ → ℝ) z • h z := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hh] with z hz
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · rw [hz hzΩ]
    · rw [image_eq_zero_of_notMem_tsupport fun ht ↦ hzΩ (φ.tsupport_subset ht), zero_smul,
        zero_smul]
  rw [hL, hw22 φ, hR]

private lemma hasWeakPureSecondWirtingerDerivOn_iff_locally {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {Ω : Opens ℂ} {u h : ℂ → F} :
    HasWeakPureSecondWirtingerDerivOn Ω u h ↔
      ∀ z ∈ (Ω : Set ℂ), ∃ V : Opens ℂ, z ∈ V ∧ HasWeakPureSecondWirtingerDerivOn V u h := by
  constructor
  · intro hw z hz
    obtain ⟨hw1, hw21, hw22⟩ := (hasWeakPureSecondWirtingerDerivOn_iff Ω u h).mp hw
    exact ⟨Ω, hz, (hasWeakPureSecondWirtingerDerivOn_iff Ω u h).mpr ⟨hw1, hw21, hw22⟩⟩
  · intro hloc
    have hu : LocallyIntegrableOn u Ω volume := by
      intro z hz
      obtain ⟨V, hzV, hV⟩ := hloc z hz
      have hi := ((hasWeakPureSecondWirtingerDerivOn_iff V u h).mp hV).1 z hzV
      rw [V.isOpen.nhdsWithin_eq hzV] at hi
      exact hi.filter_mono nhdsWithin_le_nhds
    have hh : LocallyIntegrableOn h Ω volume := by
      intro z hz
      obtain ⟨V, hzV, hV⟩ := hloc z hz
      have hi := ((hasWeakPureSecondWirtingerDerivOn_iff V u h).mp hV).2.1 z hzV
      rw [V.isOpen.nhdsWithin_eq hzV] at hi
      exact hi.filter_mono nhdsWithin_le_nhds
    let D₁₁ : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
      (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (1 : ℂ)).comp
        (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (1 : ℂ))
    let D_II : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
      (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (I : ℂ)).comp
        (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (I : ℂ))
    let D₁I : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
      (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (I : ℂ)).comp
        (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (1 : ℂ))
    let Iu : 𝓓(Ω, ℝ) →L[ℝ] F :=
      TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume u
    let Ih : 𝓓(Ω, ℝ) →L[ℝ] F :=
      TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume h
    let c4 : F →L[ℝ] F := (4 : ℂ)⁻¹ • ContinuousLinearMap.id ℝ F
    let cI2 : F →L[ℝ] F := (I / 2) • ContinuousLinearMap.id ℝ F
    let T : 𝓓(Ω, ℝ) →+ F :=
      AddMonoidHom.ofClass (c4.comp (Iu.comp D₁₁ - Iu.comp D_II) - cI2.comp (Iu.comp D₁I) - Ih)
    have hT (φ : 𝓓(Ω, ℝ)) : T φ =
        (∫ z, TauCeti.wirtingerDeriv
          (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 • u z) -
        ∫ z, (φ : ℂ → ℝ) z • h z := by
      have hi1 : Integrable (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 • u z) := by
        simpa only [D₁₁, ContinuousLinearMap.comp_apply, coe_lineDerivCLM_comp_apply] using
          TestFunction.integrable_smul (D₁₁ φ) hu
      have hi2 : Integrable (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I • u z) := by
        simpa only [D_II, ContinuousLinearMap.comp_apply, coe_lineDerivCLM_comp_apply] using
          TestFunction.integrable_smul (D_II φ) hu
      have hi3 : Integrable (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I • u z) := by
        simpa only [D₁I, ContinuousLinearMap.comp_apply, coe_lineDerivCLM_comp_apply] using
          TestFunction.integrable_smul (D₁I φ) hu
      have heq : (fun z ↦ TauCeti.wirtingerDeriv
            (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 • u z) =
          fun z ↦ (4 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 • u z -
              fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I • u z) -
            (I / 2) • (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I • u z) := by
        ext z; rw [wirtingerDeriv_wirtingerDeriv_ofReal_eq]
        have hs1 : ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 : ℂ) / 4) • u z =
            (4 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 • u z) := by
          rw [div_eq_mul_inv, ← Complex.real_smul, smul_assoc, smul_comm]
        have hs2 : ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I : ℂ) / 4) • u z =
            (4 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I • u z) := by
          rw [div_eq_mul_inv, ← Complex.real_smul, smul_assoc, smul_comm]
        have hs3 : (2 * I * (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I : ℂ) / 4) • u z =
            (I / 2) • (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I • u z) := by
          rw [show 2 * I * (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I : ℂ) / 4 =
              (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I : ℂ) * (I / 2) by ring,
            ← Complex.real_smul, smul_assoc, smul_comm]
        rw [div_eq_mul_inv, sub_mul, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv,
          ← div_eq_mul_inv, sub_smul, sub_smul, hs1, hs2, hs3, smul_sub]
      have hint_rew : (∫ z, TauCeti.wirtingerDeriv
            (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 • u z) =
          (4 : ℂ)⁻¹ • ((∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 • u z) -
            ∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I • u z) -
          (I / 2) • ∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I • u z := by
        have h12 : Integrable (fun z ↦ (4 : ℂ)⁻¹ •
            (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 • u z -
              fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I • u z)) :=
          (hi1.sub hi2).smul (4 : ℂ)⁻¹
        have h3 : Integrable (fun z ↦ (I / 2) •
            (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I • u z)) :=
          hi3.smul (I / 2)
        rw [heq, integral_sub h12 h3, integral_smul, integral_smul, integral_sub hi1 hi2]
      simp only [T, AddMonoidHom.coe_ofClass, sub_apply, ContinuousLinearMap.comp_apply,
        c4, cI2, smul_apply, ContinuousLinearMap.id_apply, Iu, Ih, D₁₁, D_II, D₁I,
        TestFunction.integralAgainstBilinCLM_eq_integral hu,
        TestFunction.integralAgainstBilinCLM_eq_integral hh,
        ContinuousLinearMap.lsmul_apply, coe_lineDerivCLM_comp_apply, hint_rew]
    have hzero := AddMonoidHom.eq_zero_of_locally_vanishing T fun z hz ↦ ?_
    · refine (hasWeakPureSecondWirtingerDerivOn_iff Ω u h).2 ⟨hu, hh, fun φ ↦ ?_⟩
      apply sub_eq_zero.1
      simpa only [← hT, AddMonoidHom.zero_apply] using DFunLike.congr_fun hzero φ
    · obtain ⟨V, hzV, hV⟩ := hloc z hz
      refine ⟨V, V.isOpen, hzV, fun φ hφ ↦ ?_⟩
      let ψ : 𝓓(V, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
      rw [hT]
      exact sub_eq_zero.2 (((hasWeakPureSecondWirtingerDerivOn_iff V u h).1 hV).2.2 ψ)

end Helpers

section NormalFormPureSecond

/-- Exact monomial `w^m` formula for `recipLogLogVPureSecond`, exhibiting the cancellation
`m^2 - m(m - 1) = m`. -/
theorem recipLogLogVPureSecond_pow_eq {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : w ≠ 0)
    (hw_exp : ‖w‖ < Real.exp (-Real.exp 1)) :
    recipLogLogVPureSecond (fun t : ℂ ↦ t ^ m) w =
      (w ^ 2 * (Real.log (‖w‖ ^ 2) : ℂ) *
          (logLogU (fun t : ℂ ↦ t ^ m) w : ℂ) ^ 2)⁻¹ *
        (1 + (Real.log (‖w‖ ^ 2) : ℂ)⁻¹ +
          2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU (fun t : ℂ ↦ t ^ m) w : ℂ))⁻¹) := by
  let p : ℂ → ℂ := fun t ↦ t ^ m
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hwn_lt1 : ‖w‖ < 1 := hw_exp.trans (Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos 1]))
  have hpm_ne : p w ≠ 0 := pow_ne_zero m hw
  have hpm_bd : ‖p w‖ < 1 / 10 := by
    have hpow_le : ‖w‖ ^ m ≤ ‖w‖ := pow_le_of_le_one (norm_nonneg w) hwn_lt1.le hm.ne'
    simpa [p, norm_pow] using hpow_le.trans_lt (hw_exp.trans exp_neg_exp_one_lt_one_div_ten)
  have hlog_p : Real.log (‖p w‖ ^ 2) = (m : ℝ) * Real.log (‖w‖ ^ 2) := by
    simp only [p, norm_pow, ← pow_mul, mul_comm m 2, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hLw_ne : (Real.log (‖w‖ ^ 2) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr ?_
    rw [Real.log_pow]; push_cast
    exact mul_ne_zero two_ne_zero (Real.log_neg hwn_pos hwn_lt1).ne
  have hUw_ne : (logLogU p w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (logLogU_pos hpm_ne hpm_bd).ne'
  have hpow2 := second_deriv_pow_self_div hm hw
  have hpow1 := deriv_pow_self_mul hm hw
  rw [recipLogLogVPureSecond_of_ne_zero hpm_ne]
  dsimp only [p] at hlog_p hpow2 hpow1 hUw_ne ⊢
  rw [hlog_p]
  push_cast
  have hsplit : -(deriv (deriv fun t : ℂ ↦ t ^ m) w / w ^ m) /
        ((m : ℂ) * (Real.log (‖w‖ ^ 2) : ℂ) * (logLogU (fun t : ℂ ↦ t ^ m) w : ℂ) ^ 2) +
      (deriv (fun t : ℂ ↦ t ^ m) w / w ^ m) ^ 2 /
        ((m : ℂ) * (Real.log (‖w‖ ^ 2) : ℂ) * (logLogU (fun t : ℂ ↦ t ^ m) w : ℂ) ^ 2) =
      -(deriv (deriv fun t : ℂ ↦ t ^ m) w / w ^ m -
          (deriv (fun t : ℂ ↦ t ^ m) w / w ^ m) ^ 2) /
        ((m : ℂ) * (Real.log (‖w‖ ^ 2) : ℂ) * (logLogU (fun t : ℂ ↦ t ^ m) w : ℂ) ^ 2) := by
    ring
  rw [hsplit, hpow2, hpow1]
  field_simp [hw, hm_ne, hLw_ne, hUw_ne]

/-- Conformal change-of-variables identity linking `recipLogLogVPureSecond (fun t ↦ t ^ m)` in
normal-form coordinates to `recipLogLogVPureSecond f` and `recipLogLogVDeriv f`. -/
theorem recipLogLogVPureSecond_comp_symm_identity {f : ℂ → ℂ} {Ω : Set ℂ}
    {e : OpenPartialHomeomorph ℂ ℂ} {r₀ : ℝ} {a : ℂ} (hΩo : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (ha_eq : e a = 0)
    (heΩ : e.source ⊆ Ω) (htgt : e.target = Metric.ball 0 r₀)
    (hesa : AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀))
    (hpow : ∀ z ∈ e.source, f z = e z ^ analyticOrderNatAt f a)
    (huniq : ∀ z ∈ e.source, f z = 0 ↔ z = a) (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀ \ {0}) :
    recipLogLogVPureSecond (fun t : ℂ ↦ t ^ analyticOrderNatAt f a) w =
      recipLogLogVPureSecond f (e.symm w) * deriv e.symm w ^ 2 +
        recipLogLogVDeriv f (e.symm w) * deriv (deriv e.symm) w := by
  have hfan := hf.analyticOnNhd hΩo
  have hwt : w ∈ e.target := htgt ▸ hw.1
  have hz_src : e.symm w ∈ e.source := e.map_target hwt
  have hz_ne0 : f (e.symm w) ≠ 0 := by
    intro h0
    have heq := congrArg e ((huniq _ hz_src).mp h0)
    rw [e.right_inv hwt, ha_eq] at heq
    exact hw.2 heq
  have hv_C2 : ContDiffAt ℝ 2 (fun y ↦ (recipLogLogV f y : ℂ)) (e.symm w) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (e.symm w)
      (recipLogLogV_contDiffAt_of_ne_zero (hfan _ (heΩ hz_src)) hz_ne0 (hbd _ (heΩ hz_src)))
  have hcomp := second_wirtingerDeriv_comp_analytic hv_C2 (hesa w hw.1)
  have h1w := wirtingerDeriv_recipLogLogV_of_ne_zero (hfan _ (heΩ hz_src)) hz_ne0
    (hbd _ (heΩ hz_src))
  have h2w := second_wirtingerDeriv_recipLogLogV_of_ne_zero (hfan _ (heΩ hz_src)) hz_ne0
    (hbd _ (heΩ hz_src))
  let p : ℂ → ℂ := fun t ↦ t ^ analyticOrderNatAt f a
  have hev_first : (fun y ↦ TauCeti.wirtingerDeriv
        ((fun z ↦ (recipLogLogV f z : ℂ)) ∘ e.symm) y 1) =ᶠ[𝓝 w]
      fun y ↦ TauCeti.wirtingerDeriv (fun t ↦ (recipLogLogV p t : ℂ)) y 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw.1] with y hy
    have hev_y : ((fun z ↦ (recipLogLogV f z : ℂ)) ∘ e.symm) =ᶠ[𝓝 y]
        fun t ↦ (recipLogLogV p t : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with t ht
      have htt : t ∈ e.target := htgt ▸ ht
      dsimp only [Function.comp_apply, p]
      rw [recipLogLogV_def, recipLogLogV_def, logLogU_def, logLogU_def,
        hpow _ (e.map_target htt), e.right_inv htt]
    exact congrArg (· (1 : ℂ)) hev_y.wirtingerDeriv_eq
  have hpm_ne : p w ≠ 0 := pow_ne_zero _ hw.2
  have hpm_bd : ‖p w‖ < 1 / 10 := by
    have hfp : p w = f (e.symm w) := by
      dsimp only [p]
      rw [hpow _ hz_src, e.right_inv hwt]
    rw [hfp]; exact hbd _ (heΩ hz_src)
  have hp_anal : AnalyticAt ℂ p w := analyticAt_id.pow (analyticOrderNatAt f a)
  have hp2 := second_wirtingerDeriv_recipLogLogV_of_ne_zero hp_anal hpm_ne hpm_bd
  rw [← hp2, ← congrArg (· (1 : ℂ)) hev_first.wirtingerDeriv_eq, hcomp, h1w, h2w]

end NormalFormPureSecond

section MainSecondOrderRegularity

/-- `recipLogLogVPureSecond f` (`∂_z² v`, extended by `0` on `Z(f)`) belongs to `L¹_{loc}(Ω)`. -/
theorem recipLogLogVPureSecond_memLpLoc_one {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    TauCeti.MemLpLoc 1 Ω (recipLogLogVPureSecond f) := by
  have hfan := hf.analyticOnNhd hΩo
  rw [TauCeti.memLpLoc_iff_locally]
  intro a haΩ
  by_cases hfa : f a ≠ 0
  · obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩo.mem_nhds haΩ)
      ((hf.continuousOn.continuousAt (hΩo.mem_nhds haΩ)).eventually_ne hfa))
    let V : Opens ℂ := ⟨Metric.ball a r, Metric.isOpen_ball⟩
    refine ⟨V, nhdsWithin_le_nhds (Metric.ball_mem_nhds a hr), ?_⟩
    have hv2 : ContDiffOn ℝ 2 (recipLogLogV f) V :=
      recipLogLogV_contDiffOn_of_ne_zero V.isOpen (hf.mono fun _ hw ↦ (hbr hw).1)
        (fun _ hw ↦ (hbr hw).2) (fun _ hw ↦ hbd _ (hbr hw).1)
    have hcont : ContinuousOn (recipLogLogVPureSecond f) V :=
      (continuousOn_second_wirtingerDeriv_ofReal hv2).congr fun w hw ↦
        (second_wirtingerDeriv_recipLogLogV_of_ne_zero (hfan w (hbr hw).1) (hbr hw).2
          (hbd w (hbr hw).1)).symm
    exact hcont.memLpLoc
  · push Not at hfa
    obtain ⟨r_cmp, hr_cmp, hcb_Ω⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds haΩ)
    have hcb_sub : Metric.closedBall a (r_cmp / 2) ⊆ Ω := fun z hz ↦
      hcb_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr_cmp)))
    obtain ⟨_, hord⟩ := finite_zeros_of_isCompact hΩo hΩc hf hf_nz
      (isCompact_closedBall a (r_cmp / 2)) hcb_sub
    obtain ⟨hm_pos, hntop⟩ := hord a haΩ hfa
    obtain ⟨r₀, e, hr₀_pos, hr₀_exp, ha_src, ha_eq, he_sub, he_tgt, _, hesa, hpow, huniq, _,
        ⟨c₁, c₂, hc₁, hc₁c₂, _, hds_bd⟩, hK_cmp, hK_sub⟩ :=
      exists_local_normalForm_ball hΩo hf haΩ hfa hm_pos hntop (hΩo.mem_nhds haΩ)
    have hball_half_sub : Metric.ball (0 : ℂ) (r₀ / 2) ⊆ Metric.closedBall 0 (r₀ / 2) :=
      Metric.ball_subset_closedBall
    have hball_half_in : Metric.ball (0 : ℂ) (r₀ / 2) ⊆ Metric.ball 0 r₀ :=
      Metric.ball_subset_ball (half_le_self hr₀_pos.le)
    let B_half : Set ℂ := e.symm '' Metric.ball (0 : ℂ) (r₀ / 2)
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
    have ha_B : a ∈ B_half := ⟨0, Metric.mem_ball_self (half_pos hr₀_pos), by
      simpa [ha_eq] using e.left_inv ha_src⟩
    refine ⟨B_half, nhdsWithin_le_nhds (hB_open.mem_nhds ha_B), ?_⟩
    have hB_src : B_half ⊆ e.source := fun z hz ↦ hK_sub (Set.image_mono hball_half_sub hz)
    have hB_Ω : B_half ⊆ Ω := hB_src.trans he_sub
    have hcont_punc : ContinuousOn (recipLogLogVPureSecond f) (B_half \ {a}) := by
      let B₀ : Opens ℂ := ⟨B_half \ {a}, hB_open.sdiff isClosed_singleton⟩
      have hv2 : ContDiffOn ℝ 2 (recipLogLogV f) B₀ :=
        recipLogLogV_contDiffOn_of_ne_zero B₀.isOpen (hf.mono (sdiff_subset.trans hB_Ω))
          (fun z hz h0 ↦ hz.2 ((huniq z (hB_src hz.1)).mp h0))
          (fun z hz ↦ hbd z (hB_Ω hz.1))
      exact (continuousOn_second_wirtingerDeriv_ofReal hv2).congr fun z hz ↦
        (second_wirtingerDeriv_recipLogLogV_of_ne_zero (hfan z (hB_Ω hz.1))
          (fun h0 ↦ hz.2 ((huniq z (hB_src hz.1)).mp h0)) (hbd z (hB_Ω hz.1))).symm
    have hdv_int_B : IntegrableOn (recipLogLogVDeriv f) B_half := by
      have hdv := (recipLogLogVDeriv_memLpLoc_two hΩo hΩc hf hf_nz hbd).mono_exponent one_le_two
      exact memLp_one_iff_integrable.mp
        ((TauCeti.memLpLoc_iff.1 hdv _ (hK_sub.trans he_sub) hK_cmp).mono_measure
          (Measure.restrict_mono (Set.image_mono hball_half_sub) le_rfl))
    have hvol_w : volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2)) =
        volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) := by
      refine Measure.restrict_congr_set ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw
      by_cases hwb : w ∈ Metric.ball (0 : ℂ) (r₀ / 2) <;> simp [hwb, show w ≠ 0 from hw]
    have hdv_w : IntegrableOn (fun w ↦ recipLogLogVDeriv f (e.symm w))
        (Metric.ball (0 : ℂ) (r₀ / 2)) := by
      change IntegrableOn (recipLogLogVDeriv f)
        (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2)) at hdv_int_B
      rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
        (fun w hw ↦ (hesa w (hball_half_in hw)).differentiableAt) Metric.isOpen_ball.measurableSet
        (e.symm.injOn.mono (by rw [e.symm_source, he_tgt]; exact hball_half_in))] at hdv_int_B
      have haes : AEStronglyMeasurable (fun w ↦ recipLogLogVDeriv f (e.symm w))
          (volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2))) := by
        rw [hvol_w]
        have hcont_w : ContinuousOn (fun w ↦ recipLogLogVDeriv f (e.symm w))
            (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) := by
          intro w hw
          have hw_B : e.symm w ∈ B_half \ {a} := ⟨⟨w, hw.1, rfl⟩, fun heq ↦ hw.2 (by
            have hwt : w ∈ e.target := he_tgt ▸ hball_half_in hw.1
            simpa [e.right_inv hwt, ha_eq] using congrArg e heq)⟩
          have hwt : w ∈ e.target := he_tgt ▸ hball_half_in hw.1
          have hz_src : e.symm w ∈ e.source := e.map_target hwt
          have hz_ne0 : f (e.symm w) ≠ 0 := fun h0 ↦ hw_B.2 ((huniq _ hz_src).mp h0)
          have hu_C2 : ContDiffAt ℝ 2 (fun y ↦ (recipLogLogV f y : ℂ)) (e.symm w) :=
            Complex.ofRealCLM.contDiff.contDiffAt.comp (e.symm w)
              (recipLogLogV_contDiffAt_of_ne_zero (hfan _ (he_sub hz_src)) hz_ne0
                (hbd _ (he_sub hz_src)))
          have hev_fd : (fun y ↦ recipLogLogVDeriv f (e.symm y)) =ᶠ[𝓝 w]
              fun y ↦ TauCeti.wirtingerDeriv (fun z ↦ (recipLogLogV f z : ℂ)) (e.symm y) 1 := by
            filter_upwards [(Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds
              ⟨hball_half_in hw.1, hw.2⟩] with y hy
            have hyt : y ∈ e.target := he_tgt ▸ hy.1
            have hy_src : e.symm y ∈ e.source := e.map_target hyt
            have hy_ne0 : f (e.symm y) ≠ 0 := fun h0 ↦ hy.2 (by
              simpa [e.right_inv hyt, ha_eq] using congrArg e ((huniq _ hy_src).mp h0))
            exact (wirtingerDeriv_recipLogLogV_of_ne_zero (hfan _ (he_sub hy_src)) hy_ne0
              (hbd _ (he_sub hy_src))).symm
          have hcont_v1 : ContinuousAt (fun z ↦
              TauCeti.wirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) z 1) (e.symm w) := by
            have hconj := (hu_C2.conjWirtingerDeriv_apply (m := 1) le_rfl 1).continuousAt
            have hfd := ((hu_C2.fderiv_right (m := 1) (by norm_num)).clm_apply
              (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℂ ↦ (1 : ℂ)) (e.symm w))).continuousAt
            have heq : (fun z ↦ TauCeti.wirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) z 1) =
                fun z ↦ fderiv ℝ (fun y ↦ (recipLogLogV f y : ℂ)) z 1 -
                  TauCeti.conjWirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) z 1 :=
              funext fun z ↦ eq_sub_of_add_eq (TauCeti.wirtingerDeriv_add_conjWirtingerDeriv
                (g := fun y ↦ (recipLogLogV f y : ℂ)) (x := z) 1)
            rw [heq]; exact hfd.sub hconj
          exact (ContinuousAt.congr (hcont_v1.comp (hesa w (hball_half_in hw.1)).continuousAt)
            hev_fd.symm).continuousWithinAt
        exact hcont_w.aestronglyMeasurable
          (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
      refine (hdv_int_B.norm.const_mul (c₁ ^ 2)⁻¹).mono' haes ?_
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      refine Eventually.of_forall fun w hwb ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have hc1_sq : c₁ ^ 2 ≤ ‖deriv e.symm w‖ ^ 2 :=
        pow_le_pow_left₀ hc₁.le (hds_bd w (hball_half_in hwb)).1 2
      calc ‖recipLogLogVDeriv f (e.symm w)‖
          = (c₁ ^ 2)⁻¹ * (c₁ ^ 2 * ‖recipLogLogVDeriv f (e.symm w)‖) := by field_simp [hc₁.ne']
        _ ≤ (c₁ ^ 2)⁻¹ * (‖deriv e.symm w‖ ^ 2 * ‖recipLogLogVDeriv f (e.symm w)‖) := by gcongr
    have hcb_sub_r0 : Metric.closedBall (0 : ℂ) (r₀ / 2) ⊆ Metric.ball 0 r₀ :=
      Metric.closedBall_subset_ball (half_lt_self hr₀_pos)
    obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) (r₀ / 2)).exists_bound_of_continuousOn
      (hesa.deriv.deriv.continuousOn.mono hcb_sub_r0)
    have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans
      (hM₂ 0 (Metric.mem_closedBall_self (half_pos hr₀_pos).le))
    have hrad_int : IntegrableOn
        (fun w : ℂ ↦ (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2)⁻¹)
        (Metric.ball (0 : ℂ) (r₀ / 2)) := by
      have hmeas : Measurable (fun r : ℝ ↦
          (r ^ 2 * |Real.log r| * (Real.log (-Real.log r)) ^ 2)⁻¹) :=
        (((measurable_id.pow_const 2).mul
            (continuous_abs.measurable.comp Real.measurable_log)).mul
          ((Real.measurable_log.comp (measurable_neg.comp Real.measurable_log)).pow_const 2)).inv
      rw [integrableOn_ball_radial_iff hmeas]
      have hr₀_exp1 : r₀ / 2 < Real.exp (-1) := by
        have h1 : Real.exp (-Real.exp 1) < Real.exp (-1) :=
          Real.exp_lt_exp.mpr (by linarith [Real.add_one_lt_exp (one_ne_zero)])
        linarith [half_lt_self hr₀_pos]
      have heq : EqOn (fun r : ℝ ↦
            r * (r ^ 2 * |Real.log r| * (Real.log (-Real.log r)) ^ 2)⁻¹)
          (fun r : ℝ ↦ (r * |Real.log r| * (Real.log (-Real.log r)) ^ 2)⁻¹) (Ioo 0 (r₀ / 2)) :=
        fun r hr ↦ by have hr0 : r ≠ 0 := hr.1.ne'; field_simp [hr0]
      exact (integrableOn_Ioo_inv_mul_abs_log_mul_log_sq (half_pos hr₀_pos) hr₀_exp1).congr_fun
        (fun r hr ↦ (heq hr).symm) measurableSet_Ioo
    have hint_w : IntegrableOn
        (fun w ↦ ‖deriv e.symm w‖ ^ 2 • recipLogLogVPureSecond f (e.symm w))
        (Metric.ball (0 : ℂ) (r₀ / 2)) := by
      have haes : AEStronglyMeasurable
          (fun w ↦ ‖deriv e.symm w‖ ^ 2 • recipLogLogVPureSecond f (e.symm w))
          (volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2))) := by
        rw [hvol_w]
        have hcont_d : ContinuousOn (fun w ↦ ‖deriv e.symm w‖ ^ 2)
            (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) :=
          ((hesa.deriv.continuousOn.mono (sdiff_subset.trans hball_half_in)).norm).pow 2
        have hcont_s : ContinuousOn (fun w ↦ recipLogLogVPureSecond f (e.symm w))
            (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) :=
          hcont_punc.comp (fun w hw ↦ (hesa w (hball_half_in hw.1)).continuousAt.continuousWithinAt)
            fun w hw ↦ ⟨⟨w, hw.1, rfl⟩, fun heq ↦ hw.2 (by
              have hwt : w ∈ e.target := he_tgt ▸ hball_half_in hw.1
              simpa [e.right_inv hwt, ha_eq] using congrArg e heq)⟩
        exact (hcont_d.smul hcont_s).aestronglyMeasurable
          (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
      refine (hrad_int.add (hdv_w.norm.const_mul M₂)).mono' haes ?_
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw0 hwb
      have hw_r0 : w ∈ Metric.ball (0 : ℂ) r₀ \ {0} := ⟨hball_half_in hwb, hw0⟩
      have hid := recipLogLogVPureSecond_comp_symm_identity hΩo hf ha_eq he_sub he_tgt hesa hpow
        huniq hbd hw_r0
      have hpow_eq := recipLogLogVPureSecond_pow_eq hm_pos hw0
        ((dist_zero_right w ▸ Metric.mem_ball.mp hw_r0.1).trans hr₀_exp)
      have hsol : recipLogLogVPureSecond f (e.symm w) * deriv e.symm w ^ 2 =
          recipLogLogVPureSecond (fun t : ℂ ↦ t ^ analyticOrderNatAt f a) w -
            recipLogLogVDeriv f (e.symm w) * deriv (deriv e.symm) w :=
        eq_sub_of_add_eq hid.symm
      have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hwn_exp : ‖w‖ < Real.exp (-Real.exp 1) :=
        (dist_zero_right w ▸ Metric.mem_ball.mp hw_r0.1).trans hr₀_exp
      have hlog_lt : Real.log ‖w‖ < -Real.exp 1 := (Real.log_lt_iff_lt_exp hwn_pos).mpr hwn_exp
      have hneg_log_gt : 8 / 3 < -Real.log ‖w‖ :=
        lt_of_le_of_lt eight_thirds_le_exp_one (by linarith)
      have h1_lt_ll : 1 < Real.log (-Real.log ‖w‖) := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
      have hm_ge : (1 : ℝ) ≤ 2 * (analyticOrderNatAt f a : ℝ) := by
        have : (1 : ℝ) ≤ analyticOrderNatAt f a := Nat.one_le_cast.mpr hm_pos
        linarith
      let p : ℂ → ℂ := fun t ↦ t ^ analyticOrderNatAt f a
      have hp_ne : p w ≠ 0 := pow_ne_zero _ hw0
      have hp_bd : ‖p w‖ < 1 / 10 := by
        have hlt1 : ‖w‖ < 1 :=
          hwn_exp.trans (Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos 1]))
        have hple : ‖w‖ ^ analyticOrderNatAt f a ≤ ‖w‖ :=
          pow_le_of_le_one (norm_nonneg w) hlt1.le hm_pos.ne'
        simpa [p, norm_pow] using hple.trans_lt (hwn_exp.trans exp_neg_exp_one_lt_one_div_ten)
      have hu_ge : Real.log (-Real.log ‖w‖) ≤ logLogU p w := by
        have h1 : Real.log (‖p w‖ ^ 2) =
            (2 * (analyticOrderNatAt f a : ℝ)) * Real.log ‖w‖ := by
          simp only [p, norm_pow, ← pow_mul, mul_comm (analyticOrderNatAt f a) 2, Real.log_pow,
            Nat.cast_mul, Nat.cast_ofNat]
        rw [logLogU_def, h1,
          show -(2 * (analyticOrderNatAt f a : ℝ) * Real.log ‖w‖) =
            (2 * (analyticOrderNatAt f a : ℝ)) * (-Real.log ‖w‖) by ring,
          Real.log_mul (by positivity) (by linarith)]
        linarith [Real.log_nonneg hm_ge]
      have hLsq_abs : 16 / 3 < |Real.log (‖w‖ ^ 2)| := by
        rw [Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos two_pos,
          abs_of_neg (by linarith : Real.log ‖w‖ < 0)]
        linarith
      have hLsq_pos : 0 < |Real.log (‖w‖ ^ 2)| := by linarith
      have hfac_bd : ‖1 + (Real.log (‖w‖ ^ 2) : ℂ)⁻¹ +
          2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU p w : ℂ))⁻¹‖ ≤ 2 := by
        have h1 : ‖(Real.log (‖w‖ ^ 2) : ℂ)⁻¹‖ ≤ 3 / 16 := by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
          exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
        have h2 : ‖2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU p w : ℂ))⁻¹‖ ≤ 6 / 16 := by
          rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (logLogU_pos hp_ne hp_bd)]
          have hden : 16 / 3 ≤ |Real.log (‖w‖ ^ 2)| * logLogU p w := by
            calc (16 / 3 : ℝ) = (16 / 3) * 1 := by ring
              _ ≤ |Real.log (‖w‖ ^ 2)| * logLogU p w :=
                  mul_le_mul hLsq_abs.le (by linarith) zero_le_one (by linarith)
          have hinv : (|Real.log (‖w‖ ^ 2)| * logLogU p w)⁻¹ ≤ 3 / 16 :=
            inv_le_of_inv_le₀ (by norm_num) (by linarith)
          linarith
        calc ‖1 + (Real.log (‖w‖ ^ 2) : ℂ)⁻¹ +
                2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU p w : ℂ))⁻¹‖
            ≤ ‖(1 : ℂ) + (Real.log (‖w‖ ^ 2) : ℂ)⁻¹‖ +
                ‖2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU p w : ℂ))⁻¹‖ := norm_add_le _ _
          _ ≤ (‖(1 : ℂ)‖ + ‖(Real.log (‖w‖ ^ 2) : ℂ)⁻¹‖) +
                ‖2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU p w : ℂ))⁻¹‖ := by
                gcongr; exact norm_add_le _ _
          _ ≤ (1 + 3 / 16) + 6 / 16 := by rw [norm_one]; linarith
          _ ≤ 2 := by norm_num
      have hpow_norm : ‖recipLogLogVPureSecond p w‖ ≤
          (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2)⁻¹ := by
        rw [hpow_eq, norm_mul, norm_inv, norm_mul, norm_mul, norm_pow, norm_pow,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (logLogU_pos hp_ne hp_bd),
          show |Real.log (‖w‖ ^ 2)| = 2 * |Real.log ‖w‖| from by
            rw [Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos two_pos]]
        have hden_ge : 2 * (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2) ≤
            ‖w‖ ^ 2 * (2 * |Real.log ‖w‖|) * (logLogU p w) ^ 2 := by
          have hll_sq : (Real.log (-Real.log ‖w‖)) ^ 2 ≤ (logLogU p w) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hu_ge 2
          calc 2 * (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2)
              = ‖w‖ ^ 2 * (2 * |Real.log ‖w‖|) * (Real.log (-Real.log ‖w‖)) ^ 2 := by ring
            _ ≤ ‖w‖ ^ 2 * (2 * |Real.log ‖w‖|) * (logLogU p w) ^ 2 := by gcongr
        have hpos_lhs : 0 < 2 * (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2) := by
          positivity [hwn_pos, abs_pos.mpr (by linarith : Real.log ‖w‖ ≠ 0), h1_lt_ll]
        have hinv_le : (‖w‖ ^ 2 * (2 * |Real.log ‖w‖|) * (logLogU p w) ^ 2)⁻¹ ≤
            (2 * (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹ :=
          inv_anti₀ hpos_lhs hden_ge
        calc (‖w‖ ^ 2 * (2 * |Real.log ‖w‖|) * (logLogU p w) ^ 2)⁻¹ *
                ‖1 + (Real.log (‖w‖ ^ 2) : ℂ)⁻¹ +
                  2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU p w : ℂ))⁻¹‖
            ≤ (2 * (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹ * 2 :=
                mul_le_mul hinv_le hfac_bd (norm_nonneg _) (inv_nonneg.mpr hpos_lhs.le)
          _ = (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2)⁻¹ := by ring
      have hlhs_norm : ‖‖deriv e.symm w‖ ^ 2 • recipLogLogVPureSecond f (e.symm w)‖ =
          ‖recipLogLogVPureSecond f (e.symm w) * deriv e.symm w ^ 2‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_pow, mul_comm]
      rw [hlhs_norm, hsol]
      calc ‖recipLogLogVPureSecond p w - recipLogLogVDeriv f (e.symm w) * deriv (deriv e.symm) w‖
          ≤ ‖recipLogLogVPureSecond p w‖ +
              ‖recipLogLogVDeriv f (e.symm w) * deriv (deriv e.symm) w‖ := norm_sub_le _ _
        _ ≤ (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2)⁻¹ +
              M₂ * ‖recipLogLogVDeriv f (e.symm w)‖ := by
            gcongr
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hM₂ w (Metric.ball_subset_closedBall hwb))
              (norm_nonneg _)
    have hint_B : IntegrableOn (recipLogLogVPureSecond f) B_half := by
      change IntegrableOn (recipLogLogVPureSecond f) (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2))
      rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
        (fun w hw ↦ (hesa w (hball_half_in hw)).differentiableAt) Metric.isOpen_ball.measurableSet
        (e.symm.injOn.mono (by rw [e.symm_source, he_tgt]; exact hball_half_in))]
      exact hint_w
    exact TauCeti.memLpLoc_iff.2 fun K hK _ ↦
      (memLp_one_iff_integrable.mpr hint_B).mono_measure (Measure.restrict_mono hK le_rfl)

/-- Distributional pure second Wirtinger identity `∂_z² v = recipLogLogVPureSecond f` on `Ω`,
proved across `Z(f)` via Lemma 3.3
(`hasWeakPureSecondWirtingerDerivOn_ball_of_punctured_of_continuousOn`). -/
theorem recipLogLogV_hasWeakPureSecondWirtingerDerivOn {f : ℂ → ℂ} {Ω : Opens ℂ}
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hf : DifferentiableOn ℂ f Ω)
    (hf_nz : ∃ z ∈ (Ω : Set ℂ), f z ≠ 0) (hbd : ∀ z ∈ (Ω : Set ℂ), ‖f z‖ < 1 / 10) :
    HasWeakPureSecondWirtingerDerivOn Ω (fun z ↦ (recipLogLogV f z : ℂ))
      (recipLogLogVPureSecond f) := by
  rw [hasWeakPureSecondWirtingerDerivOn_iff_locally]
  intro z₀ hz₀
  have hfan := hf.analyticOnNhd Ω.isOpen
  by_cases hfz : f z₀ ≠ 0
  · obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Ω.isOpen.mem_nhds hz₀)
      ((hf.continuousOn.continuousAt (Ω.isOpen.mem_nhds hz₀)).eventually_ne hfz))
    let V : Opens ℂ := ⟨Metric.ball z₀ r, Metric.isOpen_ball⟩
    refine ⟨V, Metric.mem_ball_self hr, ?_⟩
    have hv2 : ContDiffOn ℝ 2 (recipLogLogV f) V :=
      recipLogLogV_contDiffOn_of_ne_zero V.isOpen (hf.mono fun _ hw ↦ (hbr hw).1)
        (fun _ hw ↦ (hbr hw).2) (fun _ hw ↦ hbd _ (hbr hw).1)
    refine hasWeakPureSecondWirtingerDerivOn_congr_ae
      (hasWeakPureSecondWirtingerDerivOn_of_contDiffOn hv2) EventuallyEq.rfl ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' V.isOpen.measurableSet]
    exact Eventually.of_forall fun w hw ↦
      second_wirtingerDeriv_recipLogLogV_of_ne_zero
        (hfan w (hbr hw).1) (hbr hw).2 (hbd w (hbr hw).1)
  · obtain ⟨R, hR_pos, hcb_R, huniq⟩ := exists_isolated_zero_ball Ω.isOpen hΩc hf hf_nz hz₀
    let B : Opens ℂ := ⟨Metric.ball z₀ R, Metric.isOpen_ball⟩
    let B₀ : Opens ℂ := ⟨Metric.ball z₀ R \ {z₀}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
    have hv_punc : HasWeakPureSecondWirtingerDerivOn B₀
        (fun z ↦ (recipLogLogV f z : ℂ)) (recipLogLogVPureSecond f) := by
      rw [hasWeakPureSecondWirtingerDerivOn_iff_locally]
      intro y hy
      have hfy : f y ≠ 0 := fun h0 ↦ hy.2 (huniq y hy.1 h0)
      obtain ⟨r', hr', hbr'⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (B₀.isOpen.mem_nhds hy)
        ((hf.continuousOn.continuousAt
          (Ω.isOpen.mem_nhds (hcb_R (ball_subset_closedBall hy.1)))).eventually_ne hfy))
      let W : Opens ℂ := ⟨Metric.ball y r', Metric.isOpen_ball⟩
      refine ⟨W, Metric.mem_ball_self hr', ?_⟩
      have hW_Ω : (W : Set ℂ) ⊆ Ω := fun w hw ↦ hcb_R (ball_subset_closedBall ((hbr' hw).1.1))
      have hv2 : ContDiffOn ℝ 2 (recipLogLogV f) W :=
        recipLogLogV_contDiffOn_of_ne_zero W.isOpen (hf.mono hW_Ω)
          (fun _ hw ↦ (hbr' hw).2) (fun _ hw ↦ hbd _ (hW_Ω hw))
      refine hasWeakPureSecondWirtingerDerivOn_congr_ae
        (hasWeakPureSecondWirtingerDerivOn_of_contDiffOn hv2) EventuallyEq.rfl ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' W.isOpen.measurableSet]
      exact Eventually.of_forall fun w hw ↦
        second_wirtingerDeriv_recipLogLogV_of_ne_zero (hfan w (hW_Ω hw)) (hbr' hw).2
          (hbd w (hW_Ω hw))
    have hv_cont : ContinuousOn (fun z ↦ (recipLogLogV f z : ℂ)) (Metric.ball z₀ R) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((recipLogLogV_continuousOn Ω.isOpen hf hbd).mono
          (Metric.ball_subset_closedBall.trans hcb_R))
    have hh_loc : LocallyIntegrableOn (recipLogLogVPureSecond f) (Metric.ball z₀ R) volume :=
      (recipLogLogVPureSecond_memLpLoc_one Ω.isOpen hΩc hf hf_nz hbd).locallyIntegrableOn
        le_rfl Ω.isOpen.isLocallyClosed |>.mono_set (Metric.ball_subset_closedBall.trans hcb_R)
    exact ⟨B, Metric.mem_ball_self hR_pos,
      hasWeakPureSecondWirtingerDerivOn_ball_of_punctured_of_continuousOn hR_pos hv_cont hh_loc
        hv_punc⟩

private def hessianFromLaplacianCLM : ℝ →L[ℝ] (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ ℝ).smulRight
    (Complex.reCLM.smulRight Complex.reCLM + Complex.imCLM.smulRight Complex.imCLM)

private def hessianFromPureSecondCLM : ℂ →L[ℝ] (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  ((2 : ℝ) • Complex.reCLM).smulRight
      (Complex.reCLM.smulRight Complex.reCLM - Complex.imCLM.smulRight Complex.imCLM) -
    ((2 : ℝ) • Complex.imCLM).smulRight
      (Complex.reCLM.smulRight Complex.imCLM + Complex.imCLM.smulRight Complex.reCLM)

@[simp]
private lemma hessianFromLaplacianCLM_apply (s : ℝ) (b w : ℂ) :
    hessianFromLaplacianCLM s b w = (s / 2) * (b.re * w.re + b.im * w.im) := by
  simp [hessianFromLaplacianCLM, smul_eq_mul, div_eq_inv_mul]
  ring

@[simp]
private lemma hessianFromPureSecondCLM_apply (z : ℂ) (b w : ℂ) :
    hessianFromPureSecondCLM z b w =
      2 * z.re * (b.re * w.re - b.im * w.im) - 2 * z.im * (b.re * w.im + b.im * w.re) := by
  simp [hessianFromPureSecondCLM, smul_eq_mul]
  ring

/-- **Theorem 1.5(4) positive regularity**: `v = (log(-log|f|²))⁻¹ ∈ W^{2,1}_{loc}(Ω)`. -/
theorem recipLogLogV_memWkpLoc_one_two {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    TauCeti.MemWkpLoc 1 Ω 2 (recipLogLogV f) := by
  let Ω₀ : Opens ℂ := ⟨Ω, hΩo⟩
  change TauCeti.MemWkpLoc 1 (Ω₀ : Set ℂ) 2 (recipLogLogV f)
  have hv1 := (recipLogLogV_memWkpLoc_two hΩo hΩc hf hf_nz hbd).mono_exponent
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hD₁ := hasWeakFDerivOn_recipLogLogV (Ω := Ω₀) hΩc hf hf_nz hbd
  have hΔ := recipLogLogV_hasWeakLaplacianOn (Ω := Ω₀) hΩc hf hf_nz hbd
  have hzz := recipLogLogV_hasWeakPureSecondWirtingerDerivOn (Ω := Ω₀) hΩc hf hf_nz hbd
  let D₁ : ℂ → ℂ →L[ℝ] ℝ := fun z ↦ realFDerivOfWirtingerCLM (recipLogLogVDeriv f z)
  let D₂ : ℂ → ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := fun z ↦
    hessianFromLaplacianCLM (recipLogLogG f z) +
      hessianFromPureSecondCLM (recipLogLogVPureSecond f z)
  have hD₁_lp : TauCeti.MemLpLoc 1 Ω D₁ :=
    ((recipLogLogVDeriv_memLpLoc_two hΩo hΩc hf hf_nz hbd).mono_exponent one_le_two).clm_comp
      realFDerivOfWirtingerCLM
  have hD₂_lp : TauCeti.MemLpLoc 1 Ω D₂ :=
    ((recipLogLogG_memLpLoc_one hΩo hΩc hf hf_nz hbd).clm_comp hessianFromLaplacianCLM).add
      ((recipLogLogVPureSecond_memLpLoc_one hΩo hΩc hf hf_nz hbd).clm_comp hessianFromPureSecondCLM)
  have hD₁_loc : LocallyIntegrableOn D₁ Ω₀ volume :=
    hD₁_lp.locallyIntegrableOn le_rfl Ω₀.isOpen.isLocallyClosed
  have hD₂_loc : LocallyIntegrableOn D₂ Ω₀ volume :=
    hD₂_lp.locallyIntegrableOn le_rfl Ω₀.isOpen.isLocallyClosed
  have h_dir : ∀ b ∈ ({(1 : ℂ), I} : Set ℂ),
      TauCeti.HasWeakLineDerivOn volume Ω₀ D₁ (fun z ↦ D₂ z b) b := by
    intro b hb
    have hD₂b_loc : LocallyIntegrableOn (fun z ↦ D₂ z b) Ω₀ volume :=
      hD₂_loc.continuousOn_clm_apply (A := fun _ ↦ ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) b)
        Ω₀.isOpen.isLocallyClosed continuousOn_const
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hD₁_loc, hD₂b_loc,
      fun φ ↦ ?_⟩
    have hDφ (z : ℂ) : DifferentiableAt ℝ (fderiv ℝ (φ : ℂ → ℝ)) z :=
      (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
    have hlap_pt : (fun z ↦ Δ (φ : ℂ → ℝ) z • recipLogLogV f z) =
        fun z ↦ (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 +
          fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I) * recipLogLogV f z := by
      ext z
      rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I (hDφ z),
        smul_eq_mul]
    have hi11 : Integrable (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 * recipLogLogV f z) := by
      simpa only [coe_lineDerivCLM_comp_apply, smul_eq_mul] using
        TestFunction.integrable_smul
          (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (1 : ℂ)
            (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (1 : ℂ) φ))
          hΔ.locallyIntegrableOn
    have hiII : Integrable (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I * recipLogLogV f z) := by
      simpa only [coe_lineDerivCLM_comp_apply, smul_eq_mul] using
        TestFunction.integrable_smul
          (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (I : ℂ)
            (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (I : ℂ) φ))
          hΔ.locallyIntegrableOn
    have hi1I : Integrable (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I * recipLogLogV f z) := by
      simpa only [coe_lineDerivCLM_comp_apply, smul_eq_mul] using
        TestFunction.integrable_smul
          (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (I : ℂ)
            (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (1 : ℂ) φ))
          hΔ.locallyIntegrableOn
    have hig : Integrable (fun z ↦ (φ : ℂ → ℝ) z * recipLogLogG f z) := by
      simpa only [smul_eq_mul] using TestFunction.integrable_smul φ hΔ.locallyIntegrableOn_rhs
    have hzz_loc := ((hasWeakPureSecondWirtingerDerivOn_iff Ω₀ _ _).mp hzz).2.1
    have hzz_eq := ((hasWeakPureSecondWirtingerDerivOn_iff Ω₀ _ _).mp hzz).2.2
    have hih_re : Integrable (fun z ↦ (φ : ℂ → ℝ) z * (recipLogLogVPureSecond f z).re) := by
      have hi := TestFunction.integrable_smul φ hzz_loc
      refine (Complex.reCLM.integrable_comp hi).congr (ae_of_all _ fun z ↦ ?_)
      simp
    have hih_im : Integrable (fun z ↦ (φ : ℂ → ℝ) z * (recipLogLogVPureSecond f z).im) := by
      have hi := TestFunction.integrable_smul φ hzz_loc
      refine (Complex.imCLM.integrable_comp hi).congr (ae_of_all _ fun z ↦ ?_)
      simp
    have hlap_int : (∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 * recipLogLogV f z) +
          (∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I * recipLogLogV f z) =
        ∫ z, (φ : ℂ → ℝ) z * recipLogLogG f z := by
      have heq := hΔ.integral_laplacian_smul_eq φ
      rw [hlap_pt] at heq
      simp only [add_mul] at heq
      rw [integral_add hi11 hiII] at heq
      simpa only [smul_eq_mul] using heq
    have hzz_L_int : Integrable (fun z ↦
        TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 •
          (recipLogLogV f z : ℂ)) := by
      have hrew : (fun z ↦ TauCeti.wirtingerDeriv
            (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 •
              (recipLogLogV f z : ℂ)) =
          fun z ↦ (4 : ℂ)⁻¹ *
              ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 * recipLogLogV f z : ℝ) : ℂ) -
            (4 : ℂ)⁻¹ *
              ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I * recipLogLogV f z : ℝ) : ℂ) -
            (I / 2) *
              ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I * recipLogLogV f z : ℝ) : ℂ) := by
        ext z; rw [wirtingerDeriv_wirtingerDeriv_ofReal_eq, smul_eq_mul]; push_cast; ring
      rw [hrew]
      exact (((Complex.ofRealCLM.integrable_comp hi11).const_mul (4 : ℂ)⁻¹).sub
        ((Complex.ofRealCLM.integrable_comp hiII).const_mul (4 : ℂ)⁻¹)).sub
        ((Complex.ofRealCLM.integrable_comp hi1I).const_mul (I / 2))
    have hzz_re : ((∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 * recipLogLogV f z) -
          (∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I * recipLogLogV f z)) / 4 =
        ∫ z, (φ : ℂ → ℝ) z * (recipLogLogVPureSecond f z).re := by
      have heq := congrArg Complex.re (hzz_eq φ)
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hzz_L_int,
        ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (TestFunction.integrable_smul φ hzz_loc)] at heq
      have hL_rew : (fun z ↦ Complex.reCLM (TauCeti.wirtingerDeriv
            (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 •
              (recipLogLogV f z : ℂ))) =
          fun z ↦ (4 : ℝ)⁻¹ * (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 * recipLogLogV f z) -
            (4 : ℝ)⁻¹ * (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I * recipLogLogV f z) := by
        ext z
        simp only [Complex.reCLM_apply, smul_eq_mul, wirtingerDeriv_wirtingerDeriv_ofReal_eq]
        simp [div_eq_mul_inv]
        ring
      have hi11' : Integrable (fun z ↦
          (4 : ℝ)⁻¹ * (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 * recipLogLogV f z)) :=
        hi11.const_mul (4 : ℝ)⁻¹
      have hiII' : Integrable (fun z ↦
          (4 : ℝ)⁻¹ * (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I * recipLogLogV f z)) :=
        hiII.const_mul (4 : ℝ)⁻¹
      rw [hL_rew, integral_sub hi11' hiII', integral_const_mul, integral_const_mul] at heq
      simp only [Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul] at heq
      linarith
    have hzz_im : ∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I * recipLogLogV f z =
        ∫ z, (φ : ℂ → ℝ) z * (-2 * (recipLogLogVPureSecond f z).im) := by
      have heq := congrArg Complex.im (hzz_eq φ)
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hzz_L_int,
        ← Complex.imCLM_apply,
        ← Complex.imCLM.integral_comp_comm (TestFunction.integrable_smul φ hzz_loc)] at heq
      have hL_rew : (fun z ↦ Complex.imCLM (TauCeti.wirtingerDeriv
            (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 •
              (recipLogLogV f z : ℂ))) =
          fun z ↦ (-2 : ℝ)⁻¹ *
            (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I * recipLogLogV f z) := by
        ext z
        simp only [Complex.imCLM_apply, smul_eq_mul, wirtingerDeriv_wirtingerDeriv_ofReal_eq]
        simp [div_eq_mul_inv]
        ring
      rw [hL_rew, integral_const_mul] at heq
      simp only [Complex.imCLM_apply, Complex.real_smul, Complex.im_ofReal_mul] at heq
      have hR_rew : (fun z ↦ (φ : ℂ → ℝ) z * (-2 * (recipLogLogVPureSecond f z).im)) =
          fun z ↦ (-2 : ℝ) * ((φ : ℂ → ℝ) z * (recipLogLogVPureSecond f z).im) := by
        ext z; ring
      rw [hR_rew, integral_const_mul]
      linarith
    have h_11 : ∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 * recipLogLogV f z =
        ∫ z, (φ : ℂ → ℝ) z * (recipLogLogG f z / 2 + 2 * (recipLogLogVPureSecond f z).re) := by
      have hrew : (fun z ↦ (φ : ℂ → ℝ) z *
            (recipLogLogG f z / 2 + 2 * (recipLogLogVPureSecond f z).re)) =
          fun z ↦ (2 : ℝ)⁻¹ * ((φ : ℂ → ℝ) z * recipLogLogG f z) +
            2 * ((φ : ℂ → ℝ) z * (recipLogLogVPureSecond f z).re) := by ext z; ring
      rw [hrew, integral_add (hig.const_mul (2 : ℝ)⁻¹) (hih_re.const_mul 2),
        integral_const_mul, integral_const_mul]
      linarith
    have h_II : ∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I * recipLogLogV f z =
        ∫ z, (φ : ℂ → ℝ) z * (recipLogLogG f z / 2 - 2 * (recipLogLogVPureSecond f z).re) := by
      have hrew : (fun z ↦ (φ : ℂ → ℝ) z *
            (recipLogLogG f z / 2 - 2 * (recipLogLogVPureSecond f z).re)) =
          fun z ↦ (2 : ℝ)⁻¹ * ((φ : ℂ → ℝ) z * recipLogLogG f z) -
            2 * ((φ : ℂ → ℝ) z * (recipLogLogVPureSecond f z).re) := by ext z; ring
      rw [hrew, integral_sub (hig.const_mul (2 : ℝ)⁻¹) (hih_re.const_mul 2),
        integral_const_mul, integral_const_mul]
      linarith
    have h_comp (w : ℂ) (hw : w ∈ ({(1 : ℂ), I} : Set ℂ)) :
        (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z b • D₁ z) w = (-∫ z, (φ : ℂ → ℝ) z • D₂ z b) w := by
      have hintL := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hD₁_loc φ b
      have hintR := TestFunction.integrable_smul φ hD₂b_loc
      let ev := ContinuousLinearMap.apply ℝ ℝ w
      change ev (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z b • D₁ z) =
        -(ev (∫ z, (φ : ℂ → ℝ) z • D₂ z b))
      rw [← ev.integral_comp_comm hintL, ← ev.integral_comp_comm hintR]
      simp only [ev, ContinuousLinearMap.apply_apply, smul_apply]
      have hstep :=
        (hD₁.hasWeakLineDerivOn w).integral_lineDeriv_smul_eq_neg_integral_smul
          (∂_{b} φ : 𝓓(Ω₀, ℝ))
      have hstep' : (∫ z, ((∂_{b} φ : 𝓓(Ω₀, ℝ)) : ℂ → ℝ) z • D₁ z w) =
          -∫ z, lineDeriv ℝ ((∂_{b} φ : 𝓓(Ω₀, ℝ)) : ℂ → ℝ) z w • recipLogLogV f z := by
        linarith [hstep]
      have hL_eq : (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z b • D₁ z w) =
          ∫ z, ((∂_{b} φ : 𝓓(Ω₀, ℝ)) : ℂ → ℝ) z • D₁ z w := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [TestFunction.lineDerivOp_apply]
      have hcoe (v : ℂ) : ((∂_{v} φ : 𝓓(Ω₀, ℝ)) : ℂ → ℝ) = fun y ↦ lineDeriv ℝ (φ : ℂ → ℝ) y v :=
        funext fun y ↦ TestFunction.lineDerivOp_apply φ v y
      have hL2 : (∫ z, lineDeriv ℝ ((∂_{b} φ : 𝓓(Ω₀, ℝ)) : ℂ → ℝ) z w • recipLogLogV f z) =
          ∫ z, fderiv ℝ (fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y b) z w * recipLogLogV f z := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [smul_eq_mul, hcoe b, TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv]
      rw [hL_eq, hstep', hL2]
      rcases hb with rfl | rfl <;> rcases hw with rfl | rfl
      · rw [h_11]; congr 1
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        simp only [D₂, add_apply, hessianFromLaplacianCLM_apply,
          hessianFromPureSecondCLM_apply, smul_eq_mul, Complex.one_re, Complex.one_im]
        ring
      · rw [hzz_im]; congr 1
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        simp only [D₂, add_apply, hessianFromLaplacianCLM_apply,
          hessianFromPureSecondCLM_apply, smul_eq_mul, Complex.one_re, Complex.one_im,
          Complex.I_re, Complex.I_im]
        ring
      · have hsymm : (∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z 1 * recipLogLogV f z) =
            ∫ z, fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I * recipLogLogV f z := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [TauCeti.fderiv_clm_apply_const_apply (hDφ z) I 1,
            TauCeti.fderiv_clm_apply_const_apply (hDφ z) 1 I,
            ((φ.contDiff.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq 1 I]
        rw [hsymm, hzz_im]; congr 1
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        simp only [D₂, add_apply, hessianFromLaplacianCLM_apply,
          hessianFromPureSecondCLM_apply, smul_eq_mul, Complex.one_re, Complex.one_im,
          Complex.I_re, Complex.I_im]
        ring
      · rw [h_II]; congr 1
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        simp only [D₂, add_apply, hessianFromLaplacianCLM_apply,
          hessianFromPureSecondCLM_apply, smul_eq_mul, Complex.I_re, Complex.I_im]
        ring
    ext ξ
    have hξ : ξ = ξ.re • (1 : ℂ) + ξ.im • I := by simp [Complex.real_smul, Complex.re_add_im]
    have h1 := h_comp 1 (by simp)
    have hI := h_comp I (by simp)
    conv_lhs => rw [hξ]
    conv_rhs => rw [hξ]
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, h1, hI]
  have hD₂_fd : TauCeti.HasWeakFDerivOn volume Ω₀ D₁ D₂ := by
    refine Complex.orthonormalBasisOneI.toBasis.hasWeakFDerivOn_of_forall hD₁_loc fun i ↦ ?_
    fin_cases i
    · simpa [Complex.toBasis_orthonormalBasisOneI, Complex.coe_orthonormalBasisOneI] using
        h_dir 1 (by simp)
    · simpa [Complex.toBasis_orthonormalBasisOneI, Complex.coe_orthonormalBasisOneI] using
        h_dir I (by simp)
  rw [TauCeti.memWkpLoc_succ_iff_of_isOpen]
  refine ⟨hv1.memLpLoc, D₁, hD₁, ?_⟩
  rw [TauCeti.memWkpLoc_succ_iff_of_isOpen]
  exact ⟨hD₁_lp, D₂, hD₂_fd, TauCeti.memWkpLoc_zero_iff.mpr hD₂_lp⟩

end MainSecondOrderRegularity

end Papers.arxiv_2609_02601
