/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.SpaceD
public import Papers.arxiv_2607_05919.SuperSolutions

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Integrability, Energy Identity, and Integral Supersolution Representation

This module establishes the main distributional estimates of Section 2 of Tiantian Zhou and
Yutian Lei, *"Distribution solutions of a static dispersion Schrödinger equation"*
(`arXiv:2607.05919`, `20236.tex:529-875`):

- `th8_1` and `th8_1_memLp`: positive distribution solutions satisfy $u \in L^{q+1}(\mathbb{R}^3)$
  (Theorem `\ref{th8.1}`).
- `energy_identity_distSol`: the energy identity
  $\int |\nabla u|^2 + a^2 \int (\Delta u)^2 = \int u^{q+1}$ (`\eqref{qian}`).
- `coulombConvTest`, `coulombConvTestSpaceD`, `pairing_coulombConvTestSpaceD`: the modified
  Coulomb convolution $\mathcal{K}_a * \psi$ of a test function lies in $\mathcal{D}$ and pairs
  with $u \in \mathcal{D}$ to give $4\pi \int u \psi$ (`\eqref{ding}` with exact $4\pi$ factor).
- `rem2_2_sharp` and `th_star_1_i`: every positive distribution supersolution is an
  almost-everywhere $(4\pi)^{-1}$-scaled integral supersolution (repaired Remark `\ref{rem2.2}`),
  forcing $q > 3$ (Theorem `\ref{th*1}`(i)).

## Source correspondence

- Theorem `\ref{th8.1}` (`20236.tex:529-602`): `th8_1`, `th8_1_memLp`.
- `\eqref{qian}` (`20236.tex:616-623`): `energy_identity_distSol`.
- Steps 1–2 of `\ref{th2.*1}` (`20236.tex:723-845`): `coulombConvTest`,
  `coulombConvTestSpaceD`, `pairing_coulombConvTestSpaceD`.
- Remark `\ref{rem2.2}` (`20236.tex:866-875`) and Theorem `\ref{th*1}`(i)
  (`20236.tex:300-301, 1000-1004`): `rem2_2_sharp`, `th_star_1_i`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped Convolution ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝓓ℝ³" => 𝓓((⊤ : Opens ℝ³), ℝ)

local instance instFactOneLeSixPohozaev : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeThreePohozaev : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeTwoPohozaev : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instHolderTripleSixThreeTwoPohozaev : ENNReal.HolderTriple 6 3 2 := ⟨by
  rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num⟩

/-! ### Shared $L^2$, Cutoff, and Limit Helpers -/

section Helpers

private lemma tendsto_real_eq {f : ℕ → ℝ} {a b : ℝ} (h : Tendsto f atTop (𝓝 a)) (hab : a = b) :
    Tendsto f atTop (𝓝 b) := hab ▸ h
private lemma eLpNorm_two_toReal_sq {F : Type*} [NormedAddCommGroup F] {f : ℝ³ → F}
    (hf : MemLp f 2 volume) : (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hi : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), ← Real.rpow_natCast _ 2,
    Nat.cast_ofNat, Real.rpow_inv_rpow hi two_ne_zero]
private lemma integral_norm_mul_le_eLpNorm_two {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {f : ℝ³ → F} {g : ℝ³ → G} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    (∫ x, ‖f x‖ * ‖g x‖) ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf.norm hg.norm
  rw [← eLpNorm_two_toReal_sq hf, ← eLpNorm_two_toReal_sq hg, ← mul_pow] at hcs
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hcs
private lemma integrable_inner_of_memLp_two {f g : ℝ³ → ℝ³} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) volume :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
private lemma abs_integral_inner_le_eLpNorm_two {f g : ℝ³ → ℝ³} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    |∫ x, ⟪f x, g x⟫_ℝ| ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal :=
  ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans <|
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hf.norm.integrable_mul hg.norm)
      (ae_of_all _ fun _ ↦ by dsimp only; rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _))
      |>.trans (integral_norm_mul_le_eLpNorm_two hf hg)
private lemma abs_integral_mul_le_eLpNorm_two {f g : ℝ³ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    |∫ x, f x * g x| ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal :=
  (((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans_eq
    (by simp_rw [norm_mul])).trans (integral_norm_mul_le_eLpNorm_two hf hg)
private lemma integrable_mul_of_bdd {g f : ℝ³ → ℝ} (hg : Integrable g volume)
    (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable (fun x ↦ g x * f x) volume :=
  (hg.norm.const_mul (max M 0)).mono' (hg.aestronglyMeasurable.mul hf) (ae_of_all _ fun x ↦ by
    rw [norm_mul, mul_comm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _))
private lemma hasCompactSupport_sq {f : ℝ³ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ (f x) ^ 2) :=
  hf.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero)
private lemma lintegral_closedBall_le {f g : ℝ³ → ℝ≥0∞} {R : ℝ} (h : ∀ x, ‖x‖ ≤ R → f x ≤ g x) :
    ∫⁻ x in closedBall (0 : ℝ³) R, f x ≤ ∫⁻ x, g x := by
  rw [← lintegral_indicator measurableSet_closedBall]
  exact lintegral_mono fun x ↦ by
    by_cases hx : x ∈ closedBall (0 : ℝ³) R
    · rw [Set.indicator_of_mem hx]; exact h x (mem_closedBall_zero_iff.mp hx)
    · rw [Set.indicator_of_notMem hx]; exact zero_le
private lemma lintegral_le_of_closedBall_le {f : ℝ³ → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0∞}
    (hball : ∀ n : ℕ, ∫⁻ x in closedBall (0 : ℝ³) ((n : ℝ) + 1), f x ≤ C) : ∫⁻ x, f x ≤ C := by
  let F : ℕ → ℝ³ → ℝ≥0∞ := fun n ↦ Set.indicator (closedBall (0 : ℝ³) ((n : ℝ) + 1)) f
  have hmono : Monotone F := fun m n hmn x ↦ by
    dsimp only [F]; by_cases hx : x ∈ closedBall (0 : ℝ³) ((m : ℝ) + 1)
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem (closedBall_subset_closedBall (by gcongr) hx)]
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have hsup : f = fun x ↦ ⨆ n : ℕ, F n x := by
    ext x; refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self _ _ x)
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact le_iSup_of_le n (by
      dsimp only [F]; rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr (by linarith))])
  rw [hsup, lintegral_iSup (fun n ↦ hf.indicator measurableSet_closedBall) hmono]
  exact iSup_le fun n ↦ by
    simpa only [F, lintegral_indicator measurableSet_closedBall] using hball n

private lemma eLpNorm_cutoff_sub_one_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ³ → F} (hw : AEStronglyMeasurable w volume) {R : ℝ} (hR : 0 < R) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ (cutoffRadius R x - 1) • w x) p volume ≤
      eLpNorm (Set.indicator {x | R ≤ ‖x‖} w) p volume :=
  eLpNorm_mono_eNorm
    (((contDiff_cutoffRadius R).continuous.sub continuous_const).aestronglyMeasurable.smul hw)
    fun x ↦ by
      by_cases hx : R ≤ ‖x‖
      · rw [Set.indicator_of_mem (show x ∈ {y : ℝ³ | R ≤ ‖y‖} from hx),
          eNorm_smul, Real.eNorm_eq_ofReal_abs]
        exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (show |cutoffRadius R x - 1| ≤ 1
          from abs_le.mpr ⟨by linarith [cutoffRadius_nonneg R x],
            by linarith [cutoffRadius_le_one R x]⟩)) zero_le).trans_eq (by simp)
      · push Not at hx
        rw [cutoffRadius_eq_one_of_norm_le hR hx.le, sub_self, zero_smul, eNorm_zero]; exact zero_le

private lemma eLpNorm_tail_tendsto_zero' {F : Type*} [NormedAddCommGroup F] {v : ℝ³ → F}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hv : MemLp v p volume) :
    Tendsto (fun R : ℝ ↦ eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) p volume) atTop (𝓝 0) := by
  set r := p.toReal; have hrpos : 0 < r := ENNReal.toReal_pos hp0 hp_top
  have hint_norm : Integrable (fun x ↦ ‖v x‖ ^ r) volume := hv.integrable_norm_rpow hp0 hp_top
  have hclosed : ∀ R : ℝ, MeasurableSet {x : ℝ³ | R ≤ ‖x‖} :=
    fun _ ↦ (isClosed_le continuous_const continuous_norm).measurableSet
  have hlim : Tendsto (fun R : ℝ ↦ ∫ x, Set.indicator {x | R ≤ ‖x‖} (fun y ↦ ‖v y‖ ^ r) x)
      atTop (𝓝 0) := by
    rw [← integral_zero (ℝ³) ℝ]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖v x‖ ^ r)
      (Eventually.of_forall fun R ↦ hint_norm.aestronglyMeasurable.indicator (hclosed R))
      (Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x)]
        exact Set.indicator_le_self' (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x)
      hint_norm (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <|
        (eventually_gt_atTop ‖x‖).mono fun R hR ↦ by
          dsimp only; rw [Set.indicator_of_notMem (by simpa using not_le.mpr hR)])
  have hlim_e : Tendsto (fun R : ℝ ↦ ENNReal.ofReal
      (∫ x, Set.indicator {x | R ≤ ‖x‖} (fun y ↦ ‖v y‖ ^ r) x) ^ r⁻¹) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuous_rpow_const (y := r⁻¹)).tendsto (0 : ℝ≥0∞) |>.comp
      (by simpa using ENNReal.tendsto_ofReal hlim)
    rwa [ENNReal.zero_rpow_of_pos (inv_pos.mpr hrpos)] at hcomp
  refine hlim_e.congr fun R ↦ ?_
  rw [(hv.indicator (hclosed R).nullMeasurableSet).eLpNorm_eq_integral_rpow_norm hp0 hp_top,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (inv_nonneg.mpr hrpos.le)]
  congr 2; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : R ≤ ‖x‖
  · simp [r, Set.indicator_of_mem (show x ∈ {y : ℝ³ | R ≤ ‖y‖} from hx)]
  · simp [r, Set.indicator_of_notMem (show x ∉ {y : ℝ³ | R ≤ ‖y‖} from hx),
      Real.zero_rpow hrpos.ne']

private lemma gradient_mul_of_contDiff {f g : ℝ³ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ³) :
    ∇ (fun y ↦ f y * g y) x = g x • ∇ f x + f x • ∇ g x := by
  have hd : ∀ {h : ℝ³ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) h →
      HasFDerivAt h (InnerProductSpace.toDual ℝ (ℝ³) (∇ h x)) x := fun hh ↦ by
    rw [toDual_gradient]; exact (hh.differentiable (by simp) x).hasFDerivAt
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left]; change fderiv ℝ (f * g) x w = _; rw [((hd hf).mul (hd hg)).fderiv]
  simp [inner_add_left, real_inner_smul_left, add_comm]
private lemma gradient_sq_of_contDiff {g : ℝ³ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ³) :
    ∇ (fun y ↦ (g y) ^ 2) x = (2 * g x) • ∇ g x := by
  rw [show (fun y ↦ (g y) ^ 2) = fun y ↦ g y * g y from funext fun _ ↦ sq _,
    gradient_mul_of_contDiff hg hg x, ← add_smul, two_mul]
private lemma gradient_mul_sq_of_contDiff {f g : ℝ³ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ³) :
    ∇ (fun y ↦ f y * (g y) ^ 2) x = (g x) ^ 2 • ∇ f x + (2 * f x * g x) • ∇ g x := by
  rw [gradient_mul_of_contDiff hf (hg.pow 2) x, gradient_sq_of_contDiff hg x, smul_smul]
  congr 2; ring
private lemma laplacian_mul_sq_of_contDiff {f g : ℝ³ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ³) :
    Δ (fun y ↦ f y * (g y) ^ 2) x = (g x) ^ 2 * Δ f x + 4 * g x * ⟪∇ g x, ∇ f x⟫_ℝ +
      2 * f x * (‖∇ g x‖ ^ 2 + g x * Δ g x) := by
  have hsq_l : Δ (fun y ↦ (g y) ^ 2) x = 2 * (‖∇ g x‖ ^ 2 + g x * Δ g x) := by
    rw [show (fun y ↦ (g y) ^ 2) = fun y ↦ g y * g y from funext fun _ ↦ sq _,
      (hg.contDiffAt.of_le (by simp)).laplacian_fun_mul (hg.contDiffAt.of_le (by simp)),
      real_inner_self_eq_norm_sq]; ring
  rw [(hf.contDiffAt.of_le (by simp)).laplacian_fun_mul ((hg.pow 2).contDiffAt.of_le (by simp)),
    gradient_sq_of_contDiff hg x, hsq_l, real_inner_smul_right, real_inner_comm (∇ f x) (∇ g x)]
  ring
private lemma eLpNorm_grad_sub_tendsto_zero {u : SpaceD} {φ : ℕ → 𝓓ℝ³}
    (hnorm : Tendsto (fun n ↦ SpaceD.normD 1 (SpaceD.ofTestFunction (φ n) - u)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (∇ (φ n : ℝ³ → ℝ) - u.gradFun) 2 volume).toReal) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ by
    have hae : (SpaceD.ofTestFunction (φ n) - u).gradFun =ᵐ[volume]
        ∇ (φ n : ℝ³ → ℝ) - u.gradFun := by
      filter_upwards [SpaceD.gradFun_sub_ae (SpaceD.ofTestFunction (φ n)) u,
        SpaceD.gradFun_ofTestFunction_ae (φ n)] with x hx1 hx2; rw [hx1, hx2, Pi.sub_apply]
    rw [← eLpNorm_congr_ae hae, SpaceD.gradFun_def,
      show (eLpNorm _ 2 volume).toReal = ‖(SpaceD.ofTestFunction (φ n) - u).d12‖ by
        rw [← Submodule.norm_coe _, Lp.norm_def]; simp [Opens.coe_top]]
    exact SpaceD.norm_d12_le_normD 1 _) hnorm
private lemma eLpNorm_laplacian_sub_tendsto_zero {u : SpaceD} {φ : ℕ → 𝓓ℝ³}
    (hnorm : Tendsto (fun n ↦ SpaceD.normD 1 (SpaceD.ofTestFunction (φ n) - u)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (Δ (φ n : ℝ³ → ℝ) - u.laplacianFun) 2 volume).toReal)
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ by
    have hae : (SpaceD.ofTestFunction (φ n) - u).laplacianFun =ᵐ[volume]
        Δ (φ n : ℝ³ → ℝ) - u.laplacianFun := by
      filter_upwards [SpaceD.laplacianFun_sub_ae (SpaceD.ofTestFunction (φ n)) u,
        SpaceD.laplacianFun_ofTestFunction_ae (φ n)] with x hx1 hx2; rw [hx1, hx2, Pi.sub_apply]
    rw [← eLpNorm_congr_ae hae, SpaceD.laplacianFun_def, ← Lp.norm_def]
    simpa using SpaceD.mul_norm_laplacian_le_normD 1 (SpaceD.ofTestFunction (φ n) - u)) hnorm

private lemma hasCompactSupport_grad_testFunction (φ : 𝓓ℝ³) :
    HasCompactSupport (∇ (φ : ℝ³ → ℝ)) := by
  rw [show ∇ (φ : ℝ³ → ℝ) = fun x ↦ (InnerProductSpace.toDual ℝ (ℝ³)).symm
      (fderiv ℝ (φ : ℝ³ → ℝ) x) from by
    ext x i; rw [← toDual_gradient (𝕜 := ℝ) (f := (φ : ℝ³ → ℝ)),
      LinearIsometryEquiv.symm_apply_apply]]
  exact (φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)

private lemma memLp_two_grad_testFunction (φ : 𝓓ℝ³) : MemLp (∇ (φ : ℝ³ → ℝ)) 2 volume :=
  (continuous_gradient_of_contDiff φ.contDiff).memLp_of_hasCompactSupport
    (hasCompactSupport_grad_testFunction φ)

private lemma memLp_two_laplacian_testFunction (φ : 𝓓ℝ³) : MemLp (Δ (φ : ℝ³ → ℝ)) 2 volume :=
  (φ.contDiff.of_le (by simp)).continuous_laplacian.memLp_of_hasCompactSupport
    φ.hasCompactSupport.laplacian

private lemma tendsto_integral_mul_of_tendstoUniformly {g : ℝ³ → ℝ} (hg : Integrable g volume)
    {f : ℕ → ℝ³ → ℝ} {u : ℝ³ → ℝ} (hf_cont : ∀ n, Continuous (f n)) (hu_cont : Continuous u)
    (hgu : Integrable (fun x ↦ g x * u x) volume) (hunif : TendstoUniformly f u atTop) :
    Tendsto (fun n ↦ ∫ x, g x * f n x) atTop (𝓝 (∫ x, g x * u x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set I := ∫ x, ‖g x‖; have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  set δ := ε / (I + 1); rw [Metric.tendstoUniformly_iff] at hunif
  filter_upwards [hunif δ (div_pos hε (by linarith))] with n hn
  have hdiff_int : Integrable (fun x ↦ g x * (f n x - u x)) volume :=
    integrable_mul_of_bdd hg ((hf_cont n).sub hu_cont).aestronglyMeasurable (M := δ) fun x ↦ by
      have hd := hn x; rw [Real.dist_eq, abs_sub_comm] at hd; exact hd.le
  have hfn_int : Integrable (fun x ↦ g x * f n x) volume :=
    (hdiff_int.add hgu).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  rw [Real.dist_eq, ← integral_sub hfn_int hgu,
    show (fun x ↦ g x * f n x - g x * u x) = fun x ↦ g x * (f n x - u x) by ext x; ring]
  calc |∫ x, g x * (f n x - u x)| ≤ ∫ x, ‖g x * (f n x - u x)‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ x, δ * ‖g x‖ := integral_mono hdiff_int.norm (hg.norm.const_mul δ) fun x ↦ by
        rw [norm_mul, mul_comm, Real.norm_eq_abs]
        have hd := hn x; rw [Real.dist_eq, abs_sub_comm] at hd
        exact mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)
    _ = δ * I := integral_const_mul δ _
    _ < ε := by dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith

private lemma tendsto_integral_inner_of_tendsto_eLpNorm_two {h v : ℝ³ → ℝ³} {f : ℕ → ℝ³ → ℝ³}
    (hh : MemLp h 2 volume) (hv : MemLp v 2 volume) (hf : ∀ n, MemLp (f n) 2 volume)
    (htend : Tendsto (fun n ↦ (eLpNorm (f n - v) 2 volume).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ⟪h x, f n x⟫_ℝ) atTop (𝓝 (∫ x, ⟪h x, v x⟫_ℝ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (tendsto_const_nhds (x := (eLpNorm h 2 volume).toReal)).mul htend)
  rw [Real.norm_eq_abs, ← integral_sub (integrable_inner_of_memLp_two hh (hf n))
    (integrable_inner_of_memLp_two hh hv),
    show (fun x ↦ ⟪h x, f n x⟫_ℝ - ⟪h x, v x⟫_ℝ) = fun x ↦ ⟪h x, (f n - v) x⟫_ℝ by
      ext x; rw [Pi.sub_apply, inner_sub_right]]
  exact abs_integral_inner_le_eLpNorm_two hh ((hf n).sub hv)

private lemma tendsto_integral_mul_of_tendsto_eLpNorm_two {h v : ℝ³ → ℝ} {f : ℕ → ℝ³ → ℝ}
    (hh : MemLp h 2 volume) (hv : MemLp v 2 volume) (hf : ∀ n, MemLp (f n) 2 volume)
    (htend : Tendsto (fun n ↦ (eLpNorm (f n - v) 2 volume).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, h x * f n x) atTop (𝓝 (∫ x, h x * v x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (tendsto_const_nhds (x := (eLpNorm h 2 volume).toReal)).mul htend)
  have h1 : Integrable (fun x ↦ h x * f n x) volume := hh.integrable_mul (hf n)
  have h2 : Integrable (fun x ↦ h x * v x) volume := hh.integrable_mul hv
  rw [Real.norm_eq_abs, ← integral_sub h1 h2,
    show (fun x ↦ h x * f n x - h x * v x) = fun x ↦ h x * (f n - v) x by
      ext x; rw [Pi.sub_apply, mul_sub]]
  exact abs_integral_mul_le_eLpNorm_two hh ((hf n).sub hv)

private lemma tendsto_integral_cutoff_sq_mul {g : ℝ³ → ℝ} (hg : Integrable g volume)
    (hnn : ∀ x, 0 ≤ g x) :
    Tendsto (fun R : ℝ ↦ ∫ x, (cutoffRadius R x) ^ 2 * g x) atTop (𝓝 (∫ x, g x)) :=
  tendsto_integral_filter_of_dominated_convergence g (Eventually.of_forall fun R ↦
      ((contDiff_cutoffRadius R).continuous.pow 2).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hnn x))]
      have : (cutoffRadius R x) ^ 2 ≤ 1 := by
        nlinarith [cutoffRadius_nonneg R x, cutoffRadius_le_one R x]
      nlinarith [hnn x])
    hg (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <|
      (eventually_gt_atTop (max 0 ‖x‖)).mono fun R hR ↦ by
        dsimp only
        rw [cutoffRadius_eq_one_of_norm_le (lt_of_le_of_lt (le_max_left 0 ‖x‖) hR)
          ((le_max_right 0 ‖x‖).trans hR.le), one_pow, one_mul])

end Helpers

/-! ### Theorem `\ref{th8.1}` and Energy Identity `\eqref{qian}` -/

section EnergyAndIntegrability

private lemma norm_gradient_cutoffRadius_le {R Cg : ℝ} (hR : 0 < R)
    (hCg : ∀ x, ‖∇ cutoffUnit x‖ ≤ Cg) (x : ℝ³) :
    ‖∇ (cutoffRadius R) x‖ ≤ R⁻¹ * Cg := by
  rw [gradient_cutoffRadius, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  exact mul_le_mul_of_nonneg_left (hCg _) (inv_nonneg.mpr hR.le)

private lemma distSol_cutoff_identity {a q R : ℝ} (hR : 0 < R) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    (∫ x, (cutoffRadius R x) ^ 2 * ‖u.gradFun x‖ ^ 2) +
    (∫ x, 2 * u.contFun x * cutoffRadius R x * ⟪u.gradFun x, ∇ (cutoffRadius R) x⟫_ℝ) +
    a ^ 2 * (∫ x, (cutoffRadius R x) ^ 2 * (u.laplacianFun x) ^ 2) +
    a ^ 2 * (∫ x, 4 * cutoffRadius R x * u.laplacianFun x *
      ⟪∇ (cutoffRadius R) x, u.gradFun x⟫_ℝ) +
    a ^ 2 * (∫ x, 2 * u.contFun x * u.laplacianFun x *
      (‖∇ (cutoffRadius R) x‖ ^ 2 + cutoffRadius R x * Δ (cutoffRadius R) x)) =
    ∫ x, (u.contFun x) ^ (q + 1) * (cutoffRadius R x) ^ 2 := by
  set η : ℝ³ → ℝ := cutoffRadius R
  have hη_cd := contDiff_cutoffRadius R; have hη_cs := hasCompactSupport_cutoffRadius hR
  have hη_cont := hη_cd.continuous; have hgradη_cont := continuous_gradient_of_contDiff hη_cd
  have hlapη_cont := (hη_cd.of_le (by simp)).continuous_laplacian
  have hgradη_cs : HasCompactSupport (∇ η) := by
    rw [show ∇ η = fun x ↦ R⁻¹ • ∇ cutoffUnit (R⁻¹ • x) from funext (gradient_cutoffRadius R)]
    exact (hasCompactSupport_gradient_cutoffUnit.comp_homeomorph
      (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne')))).comp_left (smul_zero R⁻¹)
  obtain ⟨φ, hφ_unif, hφ_norm, _⟩ := u.exists_seq_ofTestFunction_tendstoUniformly
  have hgrad_lim := eLpNorm_grad_sub_tendsto_zero hφ_norm
  have hlap_lim := eLpNorm_laplacian_sub_tendsto_zero hφ_norm
  have hmul_lim : ∀ {g : ℝ³ → ℝ}, Integrable g volume →
      Tendsto (fun n ↦ ∫ x, g x * (φ n : ℝ³ → ℝ) x) atTop (𝓝 (∫ x, g x * u.contFun x)) :=
    fun hg ↦ tendsto_integral_mul_of_tendstoUniformly hg (fun n ↦ (φ n).contDiff.continuous)
      u.continuous_contFun (integrable_mul_of_bdd hg u.continuous_contFun.aestronglyMeasurable
        (SpaceD.abs_contFun_le_normD u)) hφ_unif
  have hη_sq_bdd : ∀ x, |(η x) ^ 2| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [cutoffRadius_nonneg R x, cutoffRadius_le_one R x]
  have hη2_grad : MemLp (fun x ↦ (η x) ^ 2 • u.gradFun x) 2 volume :=
    (u.memLp_two_gradFun.norm.const_mul 1).mono'
      ((hη_cont.pow 2).aestronglyMeasurable.smul u.memLp_two_gradFun.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hη_sq_bdd x) (norm_nonneg _))
  have ht1a := tendsto_real_eq
    (tendsto_integral_inner_of_tendsto_eLpNorm_two hη2_grad u.memLp_two_gradFun
      (fun n ↦ memLp_two_grad_testFunction (φ n)) hgrad_lim)
    (integral_congr_ae (g := fun x ↦ (η x) ^ 2 * ‖u.gradFun x‖ ^ 2) (ae_of_all _ fun _ ↦ by
      dsimp only; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]))
  have h1b_g_int : Integrable (fun x ↦ 2 * η x * ⟪u.gradFun x, ∇ η x⟫_ℝ) volume :=
    (integrable_inner_of_memLp_two u.memLp_two_gradFun
      (((continuous_const (y := (2 : ℝ))).mul hη_cont).smul hgradη_cont
        |>.memLp_of_hasCompactSupport hgradη_cs.smul_left)).congr
      (ae_of_all _ fun x ↦ by
        change ⟪u.gradFun x, (2 * η x) • ∇ η x⟫_ℝ = _; rw [real_inner_smul_right])
  have ht1b := tendsto_real_eq (hmul_lim h1b_g_int)
    (integral_congr_ae (g := fun x ↦ 2 * u.contFun x * η x * ⟪u.gradFun x, ∇ η x⟫_ℝ)
      (ae_of_all _ fun _ ↦ by ring))
  have hη2_lap : MemLp (fun x ↦ (η x) ^ 2 * u.laplacianFun x) 2 volume :=
    (u.memLp_two_laplacianFun.norm.const_mul 1).mono'
      ((hη_cont.pow 2).aestronglyMeasurable.mul u.memLp_two_laplacianFun.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hη_sq_bdd x) (abs_nonneg _))
  have ht2a := tendsto_real_eq
    (tendsto_integral_mul_of_tendsto_eLpNorm_two hη2_lap u.memLp_two_laplacianFun
      (fun n ↦ memLp_two_laplacian_testFunction (φ n)) hlap_lim)
    (integral_congr_ae (g := fun x ↦ (η x) ^ 2 * (u.laplacianFun x) ^ 2)
      (ae_of_all _ fun _ ↦ by ring))
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_bound_gradient_cutoffUnit
  have h2b_vec_mem : MemLp (fun x ↦ (4 * η x * u.laplacianFun x) • ∇ η x) 2 volume := by
    refine (u.memLp_two_laplacianFun.norm.const_mul (4 * (R⁻¹ * Cg))).mono'
      (((continuous_const.mul hη_cont).aestronglyMeasurable.mul
        u.memLp_two_laplacianFun.aestronglyMeasurable).smul hgradη_cont.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (cutoffRadius_nonneg R x), Real.norm_eq_abs]
    have hgr := norm_gradient_cutoffRadius_le hR hCg x
    have hη1 := cutoffRadius_le_one R x; have hη0 := cutoffRadius_nonneg R x
    calc 4 * η x * |u.laplacianFun x| * ‖∇ η x‖ ≤ 4 * 1 * |u.laplacianFun x| * (R⁻¹ * Cg) := by
          gcongr
      _ = 4 * (R⁻¹ * Cg) * |u.laplacianFun x| := by ring
  have ht2b := tendsto_real_eq
    (tendsto_integral_inner_of_tendsto_eLpNorm_two h2b_vec_mem u.memLp_two_gradFun
      (fun n ↦ memLp_two_grad_testFunction (φ n)) hgrad_lim)
    (integral_congr_ae (g := fun x ↦ 4 * η x * u.laplacianFun x * ⟪∇ η x, u.gradFun x⟫_ℝ)
      (ae_of_all _ fun _ ↦ by dsimp only; rw [real_inner_smul_left]))
  have h2c_g_int : Integrable (fun x ↦ 2 * u.laplacianFun x * (‖∇ η x‖ ^ 2 + η x * Δ η x))
      volume :=
    (u.memLp_two_laplacianFun.integrable_mul
      (((continuous_const (y := (2 : ℝ))).mul ((hgradη_cont.norm.pow 2).add
        (hη_cont.mul hlapη_cont))).memLp_of_hasCompactSupport (p := 2)
        (((hasCompactSupport_sq hgradη_cs.norm).add hη_cs.laplacian.mul_left).mul_left))).congr
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]; ring)
  have ht2c := tendsto_real_eq (hmul_lim h2c_g_int)
    (integral_congr_ae (g := fun x ↦ 2 * u.contFun x * u.laplacianFun x *
      (‖∇ η x‖ ^ 2 + η x * Δ η x)) (ae_of_all _ fun _ ↦ by ring))
  have hrhs_g_int : Integrable (fun x ↦ (u.contFun x) ^ q * (η x) ^ 2) volume :=
    ((u.continuous_contFun.rpow_const fun x ↦ Or.inl (hpos x).ne').mul
      (hη_cont.pow 2)).integrable_of_hasCompactSupport (hasCompactSupport_sq hη_cs).mul_left
  have htrhs := tendsto_real_eq (hmul_lim hrhs_g_int)
    (integral_congr_ae (g := fun x ↦ (u.contFun x) ^ (q + 1) * (η x) ^ 2) (ae_of_all _ fun x ↦ by
      dsimp only; rw [Real.rpow_add_one (hpos x).ne' q]; ring))
  refine tendsto_nhds_unique (((((ht1a.add ht1b).add (ht2a.const_mul (a ^ 2))).add
    (ht2b.const_mul (a ^ 2))).add (ht2c.const_mul (a ^ 2))).congr fun n ↦ ?_) htrhs
  let ψ : 𝓓ℝ³ := ⟨fun x ↦ (φ n : ℝ³ → ℝ) x * (η x) ^ 2,
      (φ n).contDiff.mul (hη_cd.pow 2), (φ n).hasCompactSupport.mul_right, fun _ _ ↦ trivial⟩
  have htest := (isDistSol_iff_grad_laplacian a q u).mp hsol ψ
  have hψ_fun : (ψ : ℝ³ → ℝ) = fun y ↦ (φ n : ℝ³ → ℝ) y * (η y) ^ 2 := rfl
  obtain ⟨Mφ, hMφ⟩ := (φ n).contDiff.continuous.bounded_above_of_compact_support
    (φ n).hasCompactSupport
  have hMφ' : ∀ x, |(φ n : ℝ³ → ℝ) x| ≤ Mφ := fun x ↦ by simpa [Real.norm_eq_abs] using hMφ x
  have h2_int1 : Integrable (fun x ↦ ((η x) ^ 2 * u.laplacianFun x) * Δ (φ n : ℝ³ → ℝ) x) volume :=
    hη2_lap.integrable_mul (memLp_two_laplacian_testFunction (φ n))
  have h2_int2 := integrable_inner_of_memLp_two h2b_vec_mem (memLp_two_grad_testFunction (φ n))
  have h2_int12 : Integrable (fun x ↦ ((η x) ^ 2 * u.laplacianFun x) * Δ (φ n : ℝ³ → ℝ) x +
      ⟪(4 * η x * u.laplacianFun x) • ∇ η x, ∇ (φ n : ℝ³ → ℝ) x⟫_ℝ) volume := h2_int1.add h2_int2
  rw [show (∫ x, ⟪u.gradFun x, ∇ (ψ : ℝ³ → ℝ) x⟫_ℝ) =
        (∫ x, ⟪(η x) ^ 2 • u.gradFun x, ∇ (φ n : ℝ³ → ℝ) x⟫_ℝ) +
        ∫ x, (2 * η x * ⟪u.gradFun x, ∇ η x⟫_ℝ) * (φ n : ℝ³ → ℝ) x by
      rw [← integral_add (integrable_inner_of_memLp_two hη2_grad
            (memLp_two_grad_testFunction (φ n)))
        (integrable_mul_of_bdd h1b_g_int (φ n).contDiff.continuous.aestronglyMeasurable hMφ'),
        hψ_fun]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [gradient_mul_sq_of_contDiff (φ n).contDiff hη_cd x, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_left]; ring),
    show (∫ x, u.laplacianFun x * Δ (ψ : ℝ³ → ℝ) x) =
        (∫ x, ((η x) ^ 2 * u.laplacianFun x) * Δ (φ n : ℝ³ → ℝ) x) +
        (∫ x, ⟪(4 * η x * u.laplacianFun x) • ∇ η x, ∇ (φ n : ℝ³ → ℝ) x⟫_ℝ) +
        ∫ x, (2 * u.laplacianFun x * (‖∇ η x‖ ^ 2 + η x * Δ η x)) * (φ n : ℝ³ → ℝ) x by
      rw [← integral_add h2_int1 h2_int2, ← integral_add h2_int12
        (integrable_mul_of_bdd h2c_g_int (φ n).contDiff.continuous.aestronglyMeasurable hMφ'),
        hψ_fun]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [laplacian_mul_sq_of_contDiff (φ n).contDiff hη_cd x,
          real_inner_smul_left]; ring),
    show (∫ x, (u.contFun x) ^ q * (ψ : ℝ³ → ℝ) x) =
        ∫ x, ((u.contFun x) ^ q * (η x) ^ 2) * (φ n : ℝ³ → ℝ) x by
      rw [hψ_fun]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)] at htest
  linarith

private lemma cross_term_bounds {u : SpaceD} {R : ℝ} (hR : 0 < R) :
    let tailU := Set.indicator {x : ℝ³ | R ≤ ‖x‖} u.contFun
    let N1 := (eLpNorm u.gradFun 2 volume).toReal
    let N2 := (eLpNorm u.laplacianFun 2 volume).toReal
    let G3 := (eLpNorm (∇ cutoffUnit) 3 volume).toReal
    let L3 := (eLpNorm (Δ cutoffUnit) 3 volume).toReal
    ∀ {Cg : ℝ}, 0 ≤ Cg → (∀ x, ‖∇ cutoffUnit x‖ ≤ Cg) →
      |∫ x, 2 * u.contFun x * cutoffRadius R x * ⟪u.gradFun x, ∇ (cutoffRadius R) x⟫_ℝ| ≤
        2 * N1 * (eLpNorm tailU 6 volume).toReal * G3 ∧
      |∫ x, 4 * cutoffRadius R x * u.laplacianFun x *
          ⟪∇ (cutoffRadius R) x, u.gradFun x⟫_ℝ| ≤ 4 * R⁻¹ * Cg * N2 * N1 ∧
      |∫ x, 2 * u.contFun x * u.laplacianFun x *
          (‖∇ (cutoffRadius R) x‖ ^ 2 + cutoffRadius R x * Δ (cutoffRadius R) x)| ≤
        2 * R⁻¹ * Cg * N2 * (eLpNorm tailU 6 volume).toReal * G3 +
          2 * R⁻¹ * N2 * (eLpNorm tailU 6 volume).toReal * L3 := by
  intro tailU N1 N2 G3 L3 Cg hCg_nn hCg
  set η : ℝ³ → ℝ := cutoffRadius R; have hgradη_bdd := norm_gradient_cutoffRadius_le hR hCg
  have h_abs_le : ∀ {f g : ℝ³ → ℝ}, Integrable g volume → (∀ x, ‖f x‖ ≤ g x) →
      |∫ x, f x| ≤ ∫ x, g x := fun hg hfg ↦
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hg (ae_of_all _ hfg))
  have htail_mem6 : MemLp tailU 6 volume := u.memLp_six_contFun.indicator
    (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet
  have htail_grad_eLp : eLpNorm (fun x ↦ tailU x • ∇ η x) 2 volume ≤
      eLpNorm tailU 6 volume * eLpNorm (∇ cutoffUnit) 3 volume := by
    rw [← eLpNorm_three_gradient_cutoffRadius hR]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := tailU) (f := ∇ η) (p := 6) (q := 3) (r := 2)
      (by norm_num)
  have htail_grad_mem2 : MemLp (fun x ↦ tailU x • ∇ η x) 2 volume :=
    memLp_iff.mpr (htail_grad_eLp.trans_lt (ENNReal.mul_lt_top htail_mem6.eLpNorm_lt_top
      memLp_three_gradient_cutoffUnit.eLpNorm_lt_top))
  have htail_grad_toReal : (eLpNorm (fun x ↦ tailU x • ∇ η x) 2 volume).toReal ≤
      (eLpNorm tailU 6 volume).toReal * G3 := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top
      htail_mem6.eLpNorm_lt_top.ne memLp_three_gradient_cutoffUnit.eLpNorm_lt_top.ne) htail_grad_eLp
  have htail_lap_eLp : eLpNorm (fun x ↦ tailU x * Δ η x) 2 volume ≤
      eLpNorm tailU 6 volume * (ENNReal.ofReal R⁻¹ * eLpNorm (Δ cutoffUnit) 3 volume) := by
    rw [← eLpNorm_three_laplacian_cutoffRadius hR]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := tailU) (f := Δ η) (p := 6) (q := 3) (r := 2)
      (by norm_num)
  have htail_lap_mem2 : MemLp (fun x ↦ tailU x * Δ η x) 2 volume :=
    memLp_iff.mpr (htail_lap_eLp.trans_lt (ENNReal.mul_lt_top htail_mem6.eLpNorm_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top memLp_three_laplacian_cutoffUnit.eLpNorm_lt_top)))
  have htail_lap_toReal : (eLpNorm (fun x ↦ tailU x * Δ η x) 2 volume).toReal ≤
      R⁻¹ * ((eLpNorm tailU 6 volume).toReal * L3) := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top htail_mem6.eLpNorm_lt_top.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        memLp_three_laplacian_cutoffUnit.eLpNorm_lt_top.ne)) htail_lap_eLp
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le)] at hle
    linarith
  refine ⟨?_, ?_, ?_⟩
  · calc |∫ x, 2 * u.contFun x * η x * ⟪u.gradFun x, ∇ η x⟫_ℝ|
        ≤ ∫ x, 2 * (‖u.gradFun x‖ * ‖tailU x • ∇ η x‖) :=
          h_abs_le ((u.memLp_two_gradFun.norm.integrable_mul htail_grad_mem2.norm).const_mul 2)
            fun x ↦ by
              by_cases hx : R ≤ ‖x‖
              · dsimp only [tailU]
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_nonneg (cutoffRadius_nonneg R x), norm_smul, Real.norm_eq_abs,
                  Set.indicator_of_mem (show x ∈ {y : ℝ³ | R ≤ ‖y‖} from hx)]
                have := abs_real_inner_le_norm (u.gradFun x) (∇ η x)
                have := cutoffRadius_le_one R x
                exact (by gcongr : _ ≤ 2 * |u.contFun x| * 1 * (‖u.gradFun x‖ * ‖∇ η x‖)).trans_eq
                  (by ring)
              · push Not at hx; dsimp only [η]
                rw [gradient_cutoffRadius_eq_zero_of_norm_lt hR hx]; simp
      _ = 2 * ∫ x, ‖u.gradFun x‖ * ‖tailU x • ∇ η x‖ := integral_const_mul 2 _
      _ ≤ 2 * (N1 * ((eLpNorm tailU 6 volume).toReal * G3)) := mul_le_mul_of_nonneg_left
          ((integral_norm_mul_le_eLpNorm_two u.memLp_two_gradFun htail_grad_mem2).trans
            (by gcongr)) (by norm_num)
      _ = 2 * N1 * (eLpNorm tailU 6 volume).toReal * G3 := by ring
  · calc |∫ x, 4 * η x * u.laplacianFun x * ⟪∇ η x, u.gradFun x⟫_ℝ|
        ≤ ∫ x, (4 * R⁻¹ * Cg) * (‖u.laplacianFun x‖ * ‖u.gradFun x‖) :=
          h_abs_le ((u.memLp_two_laplacianFun.norm.integrable_mul
            u.memLp_two_gradFun.norm).const_mul _) fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_nonneg (cutoffRadius_nonneg R x), Real.norm_eq_abs]
            have := (abs_real_inner_le_norm (∇ η x) (u.gradFun x)).trans
              (mul_le_mul_of_nonneg_right (hgradη_bdd x) (norm_nonneg _))
            have := cutoffRadius_le_one R x
            exact (by gcongr : _ ≤ 4 * 1 * |u.laplacianFun x| * (R⁻¹ * Cg * ‖u.gradFun x‖)).trans_eq
              (by ring)
      _ = (4 * R⁻¹ * Cg) * ∫ x, ‖u.laplacianFun x‖ * ‖u.gradFun x‖ := integral_const_mul _ _
      _ ≤ (4 * R⁻¹ * Cg) * (N2 * N1) := mul_le_mul_of_nonneg_left
          (integral_norm_mul_le_eLpNorm_two u.memLp_two_laplacianFun u.memLp_two_gradFun)
          (by positivity)
      _ = 4 * R⁻¹ * Cg * N2 * N1 := by ring
  · have hdom1 : Integrable (fun x ↦ (2 * R⁻¹ * Cg) *
        (‖u.laplacianFun x‖ * ‖tailU x • ∇ η x‖)) volume :=
      (u.memLp_two_laplacianFun.norm.integrable_mul htail_grad_mem2.norm).const_mul _
    have hdom2 : Integrable (fun x ↦ 2 * (‖u.laplacianFun x‖ * ‖tailU x * Δ η x‖)) volume :=
      (u.memLp_two_laplacianFun.norm.integrable_mul htail_lap_mem2.norm).const_mul 2
    calc |∫ x, 2 * u.contFun x * u.laplacianFun x * (‖∇ η x‖ ^ 2 + η x * Δ η x)|
        ≤ ∫ x, ((2 * R⁻¹ * Cg) * (‖u.laplacianFun x‖ * ‖tailU x • ∇ η x‖) +
            2 * (‖u.laplacianFun x‖ * ‖tailU x * Δ η x‖)) :=
          h_abs_le (hdom1.add hdom2) fun x ↦ by
            by_cases hx : R ≤ ‖x‖
            · dsimp only [tailU]
              rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                Real.norm_eq_abs, Set.indicator_of_mem (show x ∈ {y : ℝ³ | R ≤ ‖y‖} from hx),
                abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
              have htri : |‖∇ η x‖ ^ 2 + η x * Δ η x| ≤ ‖∇ η x‖ ^ 2 + η x * |Δ η x| :=
                (abs_add_le _ _).trans (by
                  rw [abs_of_nonneg (sq_nonneg _), abs_mul,
                    abs_of_nonneg (cutoffRadius_nonneg R x)])
              have := cutoffRadius_le_one R x; have := hgradη_bdd x
              calc 2 * |u.contFun x| * |u.laplacianFun x| * |‖∇ η x‖ ^ 2 + η x * Δ η x|
                  ≤ 2 * |u.contFun x| * |u.laplacianFun x| * (‖∇ η x‖ ^ 2 + η x * |Δ η x|) := by
                    gcongr
                _ = 2 * |u.laplacianFun x| * (|u.contFun x| * ‖∇ η x‖) * ‖∇ η x‖ +
                      2 * |u.laplacianFun x| * (|u.contFun x| * |Δ η x|) * η x := by ring
                _ ≤ 2 * |u.laplacianFun x| * (|u.contFun x| * ‖∇ η x‖) * (R⁻¹ * Cg) +
                      2 * |u.laplacianFun x| * (|u.contFun x| * |Δ η x|) * 1 := by gcongr
                _ = (2 * R⁻¹ * Cg) * (|u.laplacianFun x| * (|u.contFun x| * ‖∇ η x‖)) +
                      2 * (|u.laplacianFun x| * (|u.contFun x| * |Δ η x|)) := by ring
            · push Not at hx; dsimp only [η]
              rw [gradient_cutoffRadius_eq_zero_of_norm_lt hR hx,
                laplacian_cutoffRadius_eq_zero_of_norm_lt hR hx]; simp
      _ = (2 * R⁻¹ * Cg) * (∫ x, ‖u.laplacianFun x‖ * ‖tailU x • ∇ η x‖) +
            2 * ∫ x, ‖u.laplacianFun x‖ * ‖tailU x * Δ η x‖ := by
          rw [integral_add hdom1 hdom2, integral_const_mul, integral_const_mul]
      _ ≤ (2 * R⁻¹ * Cg) * (N2 * ((eLpNorm tailU 6 volume).toReal * G3)) +
            2 * (N2 * (R⁻¹ * ((eLpNorm tailU 6 volume).toReal * L3))) :=
          add_le_add (mul_le_mul_of_nonneg_left
            ((integral_norm_mul_le_eLpNorm_two u.memLp_two_laplacianFun htail_grad_mem2).trans
              (by gcongr)) (by positivity))
            (mul_le_mul_of_nonneg_left
              ((integral_norm_mul_le_eLpNorm_two u.memLp_two_laplacianFun htail_lap_mem2).trans
                (by gcongr)) (by positivity))
      _ = 2 * R⁻¹ * Cg * N2 * (eLpNorm tailU 6 volume).toReal * G3 +
            2 * R⁻¹ * N2 * (eLpNorm tailU 6 volume).toReal * L3 := by ring

/-- Every positive distribution solution $u \in \mathcal{D}$ satisfies
$u^{q+1} \in L^1(\mathbb{R}^3)$. -/
theorem th8_1 {a q : ℝ} (_ha : 0 < a) (_hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    Integrable (fun x ↦ (u.contFun x) ^ (q + 1)) volume := by
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_bound_gradient_cutoffUnit
  set N1 := (eLpNorm u.gradFun 2 volume).toReal; set N2 := (eLpNorm u.laplacianFun 2 volume).toReal
  set U6 := (eLpNorm u.contFun 6 volume).toReal; set G3 := (eLpNorm (∇ cutoffUnit) 3 volume).toReal
  set L3 := (eLpNorm (Δ cutoffUnit) 3 volume).toReal
  set M : ℝ := N1 ^ 2 + a ^ 2 * N2 ^ 2 + 2 * N1 * U6 * G3 +
    a ^ 2 * (4 * Cg * N2 * N1 + 2 * Cg * N2 * U6 * G3 + 2 * N2 * U6 * L3)
  have huq1_cont : Continuous (fun x ↦ (u.contFun x) ^ (q + 1)) :=
    u.continuous_contFun.rpow_const fun x ↦ Or.inl (hpos x).ne'
  have hlint_le : ∫⁻ x, ENNReal.ofReal ((u.contFun x) ^ (q + 1)) ≤ ENNReal.ofReal M := by
    refine lintegral_le_of_closedBall_le (ENNReal.measurable_ofReal.comp huq1_cont.measurable)
      fun n ↦ ?_
    set R : ℝ := (n : ℝ) + 1; have hR : 0 < R := by positivity
    have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by dsimp only [R]; linarith)
    have hid := distSol_cutoff_identity hR hpos hsol
    have hcross := cross_term_bounds (u := u) hR hCg_nn hCg
    have htail_le : (eLpNorm (Set.indicator {x : ℝ³ | R ≤ ‖x‖} u.contFun) 6 volume).toReal ≤ U6 :=
      ENNReal.toReal_mono u.memLp_six_contFun.eLpNorm_lt_top.ne <|
        eLpNorm_mono_eNorm (u.memLp_six_contFun.indicator
          (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet
          ).aestronglyMeasurable fun x ↦ by
            by_cases hx : R ≤ ‖x‖
            · rw [Set.indicator_of_mem (show x ∈ {y : ℝ³ | R ≤ ‖y‖} from hx)]
            · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ³ | R ≤ ‖y‖} from hx), eNorm_zero]
              exact zero_le
    have hη_sq_le : ∀ x, (cutoffRadius R x) ^ 2 ≤ 1 := fun x ↦ by
      nlinarith [cutoffRadius_nonneg R x, cutoffRadius_le_one R x]
    have hmain1 : ∫ x, (cutoffRadius R x) ^ 2 * ‖u.gradFun x‖ ^ 2 ≤ N1 ^ 2 := by
      rw [eLpNorm_two_toReal_sq u.memLp_two_gradFun]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
        u.memLp_two_gradFun.norm.integrable_sq
        (ae_of_all _ fun x ↦ by nlinarith [hη_sq_le x, sq_nonneg ‖u.gradFun x‖])
    have hmain2 : ∫ x, (cutoffRadius R x) ^ 2 * (u.laplacianFun x) ^ 2 ≤ N2 ^ 2 := by
      rw [eLpNorm_two_toReal_sq u.memLp_two_laplacianFun]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
        u.memLp_two_laplacianFun.norm.integrable_sq (ae_of_all _ fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs]
          nlinarith [hη_sq_le x, sq_nonneg (u.laplacianFun x)])
    have hc1 := (le_abs_self _).trans (hcross.1.trans (by gcongr : _ ≤ 2 * N1 * U6 * G3))
    have hc2 : _ ≤ 4 * Cg * N2 * N1 := ((le_abs_self _).trans hcross.2.1).trans
      ((by gcongr : 4 * R⁻¹ * Cg * N2 * N1 ≤ 4 * 1 * Cg * N2 * N1).trans_eq (by ring))
    have hc3 : _ ≤ 2 * Cg * N2 * U6 * G3 + 2 * N2 * U6 * L3 :=
      ((le_abs_self _).trans hcross.2.2).trans
        ((by gcongr : _ ≤ 2 * 1 * Cg * N2 * U6 * G3 + 2 * 1 * N2 * U6 * L3).trans_eq (by ring))
    have hint_cut : Integrable (fun x ↦ (u.contFun x) ^ (q + 1) * (cutoffRadius R x) ^ 2) volume :=
      (huq1_cont.mul ((contDiff_cutoffRadius R).continuous.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_sq (hasCompactSupport_cutoffRadius hR)).mul_left
    calc ∫⁻ x in closedBall (0 : ℝ³) R, ENNReal.ofReal ((u.contFun x) ^ (q + 1))
        ≤ ∫⁻ x, ENNReal.ofReal ((u.contFun x) ^ (q + 1) * (cutoffRadius R x) ^ 2) :=
          lintegral_closedBall_le fun x hx ↦ by
            rw [cutoffRadius_eq_one_of_norm_le hR hx, one_pow, mul_one]
      _ = ENNReal.ofReal (∫ x, (u.contFun x) ^ (q + 1) * (cutoffRadius R x) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint_cut
            (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (hpos x).le _) (sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by rw [← hid]; nlinarith [sq_nonneg a])
  refine ⟨huq1_cont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ x, ‖(u.contFun x) ^ (q + 1)‖ₑ) =
      ∫⁻ x, ENNReal.ofReal ((u.contFun x) ^ (q + 1)) from
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (hpos x).le _)]
  exact hlint_le.trans_lt ENNReal.ofReal_lt_top

/-- $L^{q+1}$ membership corollary of `th8_1`. -/
theorem th8_1_memLp {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    MemLp u.contFun (ENNReal.ofReal (q + 1)) volume := by
  have hp0 : ENNReal.ofReal (q + 1) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  refine memLp_iff.mpr ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
    u.continuous_contFun.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)]
  have hfin := (th8_1 ha hq hpos hsol).hasFiniteIntegral; rw [HasFiniteIntegral] at hfin
  rw [show (∫⁻ x, ‖u.contFun x‖ₑ ^ (q + 1)) = ∫⁻ x, ‖(u.contFun x) ^ (q + 1)‖ₑ from
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal (hpos x).le, Real.eNorm_eq_ofReal (Real.rpow_nonneg (hpos x).le _),
        ENNReal.ofReal_rpow_of_pos (hpos x)]]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

/-- Energy identity: $\int |\nabla u|^2 + a^2 \int (\Delta u)^2 = \int u^{q+1}$ for every
positive distribution solution $u \in \mathcal{D}$. -/
theorem energy_identity_distSol {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    (∫ x, ‖u.gradFun x‖ ^ 2) + a ^ 2 * (∫ x, (u.laplacianFun x) ^ 2) =
      ∫ x, (u.contFun x) ^ (q + 1) := by
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_bound_gradient_cutoffUnit
  have hsq : ∀ {f g : ℝ → ℝ}, (∀ᶠ R in atTop, |f R| ≤ g R) → Tendsto g atTop (𝓝 0) →
      Tendsto f atTop (𝓝 0) := fun hle hg ↦ tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hle.mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h) hg
  have htail_lim : Tendsto (fun R : ℝ ↦
      (eLpNorm (Set.indicator {x : ℝ³ | R ≤ ‖x‖} u.contFun) 6 volume).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))).tendsto.comp
        (eLpNorm_tail_tendsto_zero' (by norm_num) ENNReal.ofNat_ne_top u.memLp_six_contFun)
  have hmain1 := tendsto_integral_cutoff_sq_mul u.memLp_two_gradFun.norm.integrable_sq
    fun _ ↦ sq_nonneg _
  have hmain2 := tendsto_integral_cutoff_sq_mul
    (by simpa [Real.norm_eq_abs, sq_abs] using u.memLp_two_laplacianFun.norm.integrable_sq)
    fun _ ↦ sq_nonneg _
  have hrhs_lim := (tendsto_integral_cutoff_sq_mul (th8_1 ha hq hpos hsol)
      fun x ↦ Real.rpow_nonneg (hpos x).le _).congr
      fun _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  set N1 := (eLpNorm u.gradFun 2 volume).toReal; set N2 := (eLpNorm u.laplacianFun 2 volume).toReal
  set G3 := (eLpNorm (∇ cutoffUnit) 3 volume).toReal
  set L3 := (eLpNorm (Δ cutoffUnit) 3 volume).toReal
  have hc1_lim := hsq ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦
      (cross_term_bounds (u := u) hR hCg_nn hCg).1)
    (by simpa using ((tendsto_const_nhds (x := 2 * N1)).mul htail_lim).mul_const G3)
  have hc2_lim := hsq ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦
      (cross_term_bounds (u := u) hR hCg_nn hCg).2.1)
    (by simpa using ((((tendsto_const_nhds (x := (4 : ℝ))).mul tendsto_inv_atTop_zero).mul_const
      Cg).mul_const N2).mul_const N1)
  have hinv := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
  have hc3_lim := hsq ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦
      (cross_term_bounds (u := u) hR hCg_nn hCg).2.2)
    (by
      simpa using ((((hinv.mul_const Cg).mul_const N2).mul htail_lim).mul_const G3).add
        (((hinv.mul_const N2).mul htail_lim).mul_const L3))
  have hlhs_lim := (((hmain1.add hc1_lim).add (hmain2.const_mul (a ^ 2))).add
    (hc2_lim.const_mul (a ^ 2))).add (hc3_lim.const_mul (a ^ 2))
  rw [show ((((∫ x, ‖u.gradFun x‖ ^ 2) + 0) + a ^ 2 * ∫ x, (u.laplacianFun x) ^ 2) +
    a ^ 2 * 0) + a ^ 2 * 0 = (∫ x, ‖u.gradFun x‖ ^ 2) + a ^ 2 * ∫ x, (u.laplacianFun x) ^ 2 by
      ring] at hlhs_lim
  exact tendsto_nhds_unique (hlhs_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono
    fun R hR ↦ distSol_cutoff_identity hR hpos hsol)) hrhs_lim

end EnergyAndIntegrability

/-! ### Coulomb Convolution of Test Functions in $\mathcal{D}$ (`\eqref{ding}`) -/

section CoulombConvTest

/-- Convolution of the modified Coulomb potential $\mathcal{K}_a$ with a test function
$\psi \in C_0^\infty(\mathbb{R}^3)$. -/
def coulombConvTest (a : ℝ) (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y, coulombKernel a (x - y) * (ψ : ℝ³ → ℝ) y

theorem coulombConvTest_def (a : ℝ) (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    coulombConvTest a ψ x =
      ∫ y, coulombKernel a (x - y) * (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) y := by
  rw [coulombConvTest]

private lemma coulombConvTest_eq_convolution (a : ℝ) (ψ : 𝓓ℝ³) :
    coulombConvTest a ψ =
      coulombKernel a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ψ : ℝ³ → ℝ) := by
  ext x; rw [coulombConvTest_def, convolution_def, ← integral_sub_left_eq_self _ volume x]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel])

theorem coulombConvTest_contDiff {a : ℝ} (ha : 0 < a)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (coulombConvTest a ψ) := by
  rw [coulombConvTest_eq_convolution]
  exact ψ.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (locallyIntegrable_coulombKernel ha) ψ.contDiff

private lemma measurable_coulombGrad (a : ℝ) : Measurable (coulombGrad a) := by
  rw [show coulombGrad a = fun x ↦
      ((-1 + (‖x‖ / a + 1) * Real.exp (-‖x‖ / a)) / ‖x‖ ^ 3) • x from funext (coulombGrad_def a)]
  exact (((measurable_const.add (((continuous_norm.measurable.div_const a).add
    measurable_const).mul (Real.continuous_exp.measurable.comp
      (continuous_norm.measurable.neg.div_const a))))).div
    (continuous_norm.measurable.pow_const 3)).smul measurable_id

private lemma measurable_coulombLaplacian (a : ℝ) : Measurable (coulombLaplacian a) := by
  rw [show coulombLaplacian a = fun x ↦ -Real.exp (-‖x‖ / a) / (a ^ 2 * ‖x‖) from
    funext (coulombLaplacian_def a)]
  exact (Real.continuous_exp.measurable.comp (continuous_norm.measurable.neg.div_const a)).neg.div
    (measurable_const.mul continuous_norm.measurable)

private lemma integrable_smul_coulombGrad {a : ℝ} (ha : 0 < a) (ψ : 𝓓ℝ³) (x : ℝ³) :
    Integrable (fun y ↦ (ψ : ℝ³ → ℝ) y • coulombGrad a (x - y)) volume :=
  ((ψ.contDiff.continuous.norm.integrable_of_hasCompactSupport
    ψ.hasCompactSupport.norm).const_mul (2 * a ^ 2)⁻¹).mono'
    (ψ.contDiff.continuous.aestronglyMeasurable.smul
      ((measurable_coulombGrad a).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_coulombGrad_le ha (x - y)) (norm_nonneg _))

theorem gradient_coulombConvTest {a : ℝ} (ha : 0 < a)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (coulombConvTest a ψ) x =
      ∫ y, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) y • coulombGrad a (x - y) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, coulombConvTest_eq_convolution]
  have hf := ψ.hasCompactSupport.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (locallyIntegrable_coulombKernel ha) (ψ.contDiff.of_le (by simp)) x
  have hconv_fd := (ψ.hasCompactSupport.fderiv (𝕜 := ℝ)).convolutionExists_right
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (ℝ³))
    (locallyIntegrable_coulombKernel ha) (ψ.contDiff.continuous_fderiv (by simp)) x
  rw [hf.fderiv, convolution_def, ContinuousLinearMap.integral_apply hconv_fd v]
  simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hfd_g : ∀ t, fderiv ℝ ((ψ : ℝ³ → ℝ) ∘ fun s ↦ x - id s) t v =
      -(fderiv ℝ (ψ : ℝ³ → ℝ) (x - t) v) := fun t ↦ by
    have hd := (ψ.contDiff.differentiable (by simp) (x - t)).hasFDerivAt.comp t
      ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
    change fderiv ℝ ((ψ : ℝ³ → ℝ) ∘ HSub.hSub x) t v = _; rw [hd.fderiv]; simp
  have hibp := integral_coulombKernel_mul_fderiv_eq_neg_grad_mul ha
    ((ψ.contDiff.of_le (by simp)).comp (contDiff_const.sub contDiff_id))
    (ψ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x)) v
  rw [show (∫ t, coulombKernel a t * fderiv ℝ ((ψ : ℝ³ → ℝ) ∘ fun s ↦ x - id s) t v) =
      -∫ t, coulombKernel a t * fderiv ℝ (ψ : ℝ³ → ℝ) (x - t) v from by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only; rw [hfd_g t]; ring)] at hibp
  rw [neg_inj.mp hibp, ← integral_sub_left_eq_self _ volume x,
    real_inner_comm v (∫ y, (ψ : ℝ³ → ℝ) y • coulombGrad a (x - y)),
    ← integral_inner (integrable_smul_coulombGrad ha ψ x) v]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    simp only [Function.comp_apply, id_eq, sub_sub_cancel, real_inner_smul_right,
      real_inner_comm v]; ring)

theorem laplacian_coulombConvTest {a : ℝ} (ha : 0 < a)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (coulombConvTest a ψ) x =
      ∫ y, coulombLaplacian a (x - y) * (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) y := by
  have hconv : Δ (coulombConvTest a ψ) x = ∫ y, coulombKernel a (x - y) * Δ (ψ : ℝ³ → ℝ) y := by
    rw [coulombConvTest_eq_convolution,
      ψ.hasCompactSupport.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (locallyIntegrable_coulombKernel ha) (ψ.contDiff.of_le (by simp)),
      convolution_def, ← integral_sub_left_eq_self _ volume x]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel])
  rw [hconv]
  have hψ2 : ContDiff ℝ 2 (ψ : ℝ³ → ℝ) := ψ.contDiff.of_le (by simp)
  have hint_comp : ∀ {f g : ℝ³ → ℝ}, LocallyIntegrable f volume → Continuous g →
      HasCompactSupport g → Integrable (fun y ↦ f (x - y) * g y) volume := fun hf hg hcg ↦
    (((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (Homeomorph.subLeft x).measurableEmbedding).mpr (hf.integrable_smul_right_of_hasCompactSupport
        (hg.comp (continuous_const.sub continuous_id))
        (hcg.comp_homeomorph (Homeomorph.subLeft x)))).congr
      (ae_of_all _ fun _ ↦ by simp [sub_sub_cancel])
  have hloc_N : LocallyIntegrable (TauCeti.newtonianKernel 3) volume :=
    locallyIntegrableOn_univ.mp (by
      simpa using (TauCeti.hasWeakFDerivOn_newtonianKernel (n := 3) ⊤
        ).locallyIntegrableOn)
  have hloc_Y : LocallyIntegrable (CoulombEigenfunction.yukawaKernel a⁻¹ : ℝ³ → ℝ) volume :=
    (CoulombEigenfunction.integrable_yukawaKernel (E := ℝ³) (inv_pos.mpr ha)).locallyIntegrable
  have hint_N := hint_comp hloc_N hψ2.continuous_laplacian ψ.hasCompactSupport.laplacian
  have hint_Y := hint_comp hloc_Y hψ2.continuous_laplacian ψ.hasCompactSupport.laplacian
  have hint_Y0 := hint_comp hloc_Y ψ.contDiff.continuous ψ.hasCompactSupport
  have hae : ∀ᵐ y : ℝ³ ∂volume, x - y ≠ 0 := by
    rw [ae_iff, show {y : ℝ³ | ¬x - y ≠ 0} = {x} by ext y; simp [sub_eq_zero, eq_comm]]
    exact measure_singleton x
  have hsp : (∫ y, coulombKernel a (x - y) * Δ (ψ : ℝ³ → ℝ) y) =
      4 * Real.pi * ((∫ y, TauCeti.newtonianKernel 3 (x - y) * Δ (ψ : ℝ³ → ℝ) y) -
        ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) * Δ (ψ : ℝ³ → ℝ) y) := by
    rw [← integral_sub hint_N hint_Y, ← integral_const_mul]
    exact integral_congr_ae (hae.mono fun _ hy ↦ by
      dsimp only; rw [coulombKernel_eq_four_pi_sub ha hy]; ring)
  have hN : (∫ y, TauCeti.newtonianKernel 3 (x - y) * Δ (ψ : ℝ³ → ℝ) y) = -(ψ : ℝ³ → ℝ) x := by
    rw [show (fun y ↦ TauCeti.newtonianKernel 3 (x - y) * Δ (ψ : ℝ³ → ℝ) y) =
        fun y ↦ Δ (ψ : ℝ³ → ℝ) y * TauCeti.newtonianKernel 3 (y - x) by
      ext y; rw [TauCeti.newtonianKernel_sub_comm, mul_comm]]
    exact TauCeti.integral_laplacian_mul_newtonianKernel_sub (by norm_num) (by norm_num) hψ2
      ψ.hasCompactSupport x
  have hy := CoulombEigenfunction.yukawaConv_neg_laplacian_add (E := ℝ³)
    (inv_pos.mpr ha) hψ2 ψ.hasCompactSupport x
  rw [CoulombEigenfunction.yukawaConv_def] at hy
  have hY : (∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) * Δ (ψ : ℝ³ → ℝ) y) =
      -(ψ : ℝ³ → ℝ) x + (a⁻¹) ^ 2 * ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
          (ψ : ℝ³ → ℝ) y := by
    have hsplit : (-∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) * Δ (ψ : ℝ³ → ℝ) y) +
        (a⁻¹) ^ 2 * ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
          (ψ : ℝ³ → ℝ) y = (ψ : ℝ³ → ℝ) x := by
      have h1 : Integrable (fun y ↦ -(CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
          Δ (ψ : ℝ³ → ℝ) y)) volume := hint_Y.neg
      rw [← integral_neg, ← integral_const_mul, ← integral_add h1 (hint_Y0.const_mul _)]
      exact (integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [smul_eq_mul]; ring)).trans hy
    linarith
  have hL : (∫ y, coulombLaplacian a (x - y) * (ψ : ℝ³ → ℝ) y) =
      -(4 * Real.pi / a ^ 2) * ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
        (ψ : ℝ³ → ℝ) y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hae.mono fun _ hy ↦ by
      dsimp only; rw [coulombLaplacian_eq_yukawaKernel ha hy]; ring)
  rw [hsp, hN, hY, hL]; field_simp [ha.ne']; ring

private lemma memLp_of_continuous_of_decay {F : Type*} [NormedAddCommGroup F] {f : ℝ³ → F}
    (hf : Continuous f) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞)) {R C k : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hk : 3 < k * p.toReal)
    (hdecay : ∀ x, R < ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ (-k)) : MemLp f p volume := by
  set r := p.toReal; have hrpos : 0 < r := ENNReal.toReal_pos hp0 hp_top
  have hint_in : IntegrableOn (fun x ↦ ‖f x‖ ^ r) (closedBall 0 R) volume :=
    (hf.norm.rpow_const fun _ ↦ Or.inr hrpos.le).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  have hpow_out : IntegrableOn (fun x : ℝ³ ↦ C ^ r * ‖x‖ ^ (-(k * r))) (closedBall 0 R)ᶜ volume :=
    (by rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR, finrank_euclideanSpace_fin]
        push_cast; linarith
      : IntegrableOn (fun x : ℝ³ ↦ ‖x‖ ^ (-(k * r))) (closedBall 0 R)ᶜ volume).const_mul (C ^ r)
  have hint_out : IntegrableOn (fun x ↦ ‖f x‖ ^ r) (closedBall 0 R)ᶜ volume := by
    refine hpow_out.mono' (hf.norm.rpow_const fun _ ↦ Or.inr hrpos.le).aestronglyMeasurable.restrict
      ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖f x‖ ^ r ≤ (C * ‖x‖ ^ (-k)) ^ r := Real.rpow_le_rpow (norm_nonneg _)
            (hdecay x (by simpa [mem_closedBall, dist_zero_right] using hx)) hrpos.le
      _ = C ^ r * ‖x‖ ^ (-(k * r)) := by
          rw [Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg x), neg_mul]
  have hfin : HasFiniteIntegral (fun x ↦ ‖f x‖ ^ r) volume :=
    (integrableOn_univ.mp (by rw [← union_compl_self (closedBall 0 R)]
                              exact hint_in.union hint_out)).hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin; refine memLp_iff.mpr ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable,
    show (∫⁻ x, ‖f x‖ₑ ^ r) = ∫⁻ x, ‖‖f x‖ ^ r‖ₑ from lintegral_congr fun x ↦ by
      rw [← ofReal_norm, Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hrpos.le]]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

private lemma memLp_conv_of_decay {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f K : ℝ³ → F} (ψ : 𝓓ℝ³) (hf : Continuous f)
    (hfeq : ∀ x, f x = ∫ y, (ψ : ℝ³ → ℝ) y • K (x - y)) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {C k : ℝ} (hC : 0 ≤ C) (hk0 : 0 ≤ k) (hk : 3 < k * p.toReal)
    (hK : ∀ z, z ≠ 0 → ‖K z‖ ≤ C * ‖z‖ ^ (-k)) : MemLp f p volume := by
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ³)
  set R := max R₀ 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hsupp : tsupport (ψ : ℝ³ → ℝ) ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  set I := ∫ y, |(ψ : ℝ³ → ℝ) y|; have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hψ_int : Integrable (fun y ↦ |(ψ : ℝ³ → ℝ) y|) volume :=
    ψ.contDiff.continuous.abs.integrable_of_hasCompactSupport ψ.hasCompactSupport.abs
  refine memLp_of_continuous_of_decay hf hp0 hp_top (R := 2 * R) (C := (2 : ℝ) ^ k * C * I)
    (k := k) (by positivity) (by positivity) hk fun x hx ↦ ?_
  have hxpos : 0 < ‖x‖ := by linarith
  rw [hfeq x]
  calc ‖∫ y, (ψ : ℝ³ → ℝ) y • K (x - y)‖
      ≤ ∫ y, ‖(ψ : ℝ³ → ℝ) y • K (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ((2 : ℝ) ^ k * C * ‖x‖ ^ (-k)) * |(ψ : ℝ³ → ℝ) y| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hψ_int.const_mul _) (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [norm_smul, Real.norm_eq_abs, mul_comm]
        by_cases hy : y ∈ tsupport (ψ : ℝ³ → ℝ)
        · have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hsupp hy)
          have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
          exact mul_le_mul_of_nonneg_right ((hK _ (norm_pos_iff.mp (by linarith))).trans <|
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hxy
              (by linarith)) hC).trans_eq (by
              rw [Real.div_rpow hxpos.le (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring)) (abs_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero, mul_zero, mul_zero]
    _ = ((2 : ℝ) ^ k * C * I) * ‖x‖ ^ (-k) := by rw [integral_const_mul]; ring

theorem memLp_six_coulombConvTest {a : ℝ} (ha : 0 < a)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    MemLp (coulombConvTest a ψ) 6 volume :=
  memLp_conv_of_decay (K := coulombKernel a) ψ (coulombConvTest_contDiff ha ψ).continuous
    (fun x ↦ by rw [coulombConvTest_def]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp [smul_eq_mul, mul_comm]))
    (by norm_num) ENNReal.ofNat_ne_top (C := 1) (k := 1) zero_le_one zero_le_one (by norm_num)
    fun z hz ↦ by
      rw [Real.norm_of_nonneg (coulombKernel_nonneg ha.le z), one_mul, Real.rpow_neg_one]
      exact coulombKernel_le_inv_norm ha hz

theorem memLp_two_gradient_coulombConvTest {a : ℝ} (ha : 0 < a)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    MemLp (∇ (coulombConvTest a ψ)) 2 volume :=
  memLp_conv_of_decay (K := coulombGrad a) ψ
    (continuous_gradient_of_contDiff (coulombConvTest_contDiff ha ψ))
    (gradient_coulombConvTest ha ψ) (by norm_num) ENNReal.ofNat_ne_top (C := 1) (k := 2)
    zero_le_one (by norm_num) (by norm_num) fun z hz ↦ by
      rw [one_mul]; exact norm_coulombGrad_le_inv_sq ha hz

theorem memLp_two_laplacian_coulombConvTest {a : ℝ} (ha : 0 < a)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    MemLp (Δ (coulombConvTest a ψ)) 2 volume :=
  memLp_conv_of_decay (K := coulombLaplacian a) ψ
    ((coulombConvTest_contDiff ha ψ).of_le (by simp)).continuous_laplacian
    (fun x ↦ by rw [laplacian_coulombConvTest ha ψ x]; exact integral_congr_ae (ae_of_all _
      fun _ ↦ by simp [smul_eq_mul, mul_comm]))
    (by norm_num) ENNReal.ofNat_ne_top (C := a⁻¹) (k := 2) (inv_nonneg.mpr ha.le) (by norm_num)
    (by norm_num) fun z hz ↦ by
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hexp : Real.exp (-‖z‖ / a) ≤ a / ‖z‖ := by
        rw [neg_div, Real.exp_neg, ← inv_div ‖z‖ a]
        exact inv_anti₀ (div_pos hzpos ha) (by linarith [Real.add_one_le_exp (‖z‖ / a)])
      rw [Real.norm_eq_abs, coulombLaplacian_def, abs_div, abs_neg, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < a ^ 2 * ‖z‖)]
      calc Real.exp (-‖z‖ / a) / (a ^ 2 * ‖z‖) ≤ (a / ‖z‖) / (a ^ 2 * ‖z‖) :=
            div_le_div_of_nonneg_right hexp (by positivity)
        _ = a⁻¹ * ‖z‖ ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hzpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]; field_simp [ha.ne', hzpos.ne']

private def cutoffTestSeq (v : ℝ³ → ℝ) (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v) (n : ℕ) : 𝓓ℝ³ :=
  ⟨fun x ↦ cutoffRadius ((n : ℝ) + 1) x * v x, (contDiff_cutoffRadius ((n : ℝ) + 1)).mul hv_cd,
    (hasCompactSupport_cutoffRadius (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mul_right,
    fun _ _ ↦ trivial⟩

private lemma tendsto_cutoffTestSeq_eLpNorm {v : ℝ³ → ℝ} (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv6 : MemLp v 6 volume) (hg2 : MemLp (∇ v) 2 volume) (hl2 : MemLp (Δ v) 2 volume) :
    Tendsto (fun n : ℕ ↦ eLpNorm ((cutoffTestSeq v hv_cd n : ℝ³ → ℝ) - v) 6 volume) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ eLpNorm (∇ (cutoffTestSeq v hv_cd n : ℝ³ → ℝ) - ∇ v) 2 volume)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ eLpNorm (Δ (cutoffTestSeq v hv_cd n : ℝ³ → ℝ) - Δ v) 2 volume)
      atTop (𝓝 0) := by
  have hRn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hgv_cont := continuous_gradient_of_contDiff hv_cd
  have hlv_cont := (hv_cd.of_le (by simp)).continuous_laplacian
  have ht0 := (eLpNorm_tail_tendsto_zero' (by norm_num) ENNReal.ofNat_ne_top hv6).comp hRn
  have ht1 := (eLpNorm_tail_tendsto_zero' (by norm_num) ENNReal.ofNat_ne_top hg2).comp hRn
  have ht2 := (eLpNorm_tail_tendsto_zero' (by norm_num) ENNReal.ofNat_ne_top hl2).comp hRn
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_bound_gradient_cutoffUnit
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0 (fun _ ↦ zero_le)
      fun n ↦ by
        rw [show (cutoffTestSeq v hv_cd n : ℝ³ → ℝ) - v =
            fun x ↦ (cutoffRadius ((n : ℝ) + 1) x - 1) • v x from by
          ext x; change cutoffRadius ((n : ℝ) + 1) x * v x - v x = _; simp [sub_mul]]
        exact eLpNorm_cutoff_sub_one_smul_le hv6.aestronglyMeasurable
          (by positivity : (0 : ℝ) < (n : ℝ) + 1) 6, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ht1.add (ENNReal.Tendsto.mul_const ht0
        (Or.inr memLp_three_gradient_cutoffUnit.eLpNorm_lt_top.ne))) (fun _ ↦ zero_le) fun n ↦ ?_
    set R : ℝ := (n : ℝ) + 1; have hR : 0 < R := by positivity
    rw [show ∇ (cutoffTestSeq v hv_cd n : ℝ³ → ℝ) - ∇ v =
        (fun x ↦ (cutoffRadius R x - 1) • ∇ v x) + (fun x ↦ v x • ∇ (cutoffRadius R) x) from by
      ext x i
      have hg : ∇ (cutoffTestSeq v hv_cd n : ℝ³ → ℝ) x =
          cutoffRadius R x • ∇ v x + v x • ∇ (cutoffRadius R) x := by
        change ∇ (fun y ↦ cutoffRadius R y * v y) x = _
        rw [gradient_mul_of_contDiff (contDiff_cutoffRadius R) hv_cd x, add_comm]
      simp only [Pi.sub_apply, Pi.add_apply, hg, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring]
    refine (eLpNorm_add_le (by norm_num)).trans
      (add_le_add (eLpNorm_cutoff_sub_one_smul_le hgv_cont.aestronglyMeasurable hR 2) ?_)
    rw [show (fun x ↦ v x • ∇ (cutoffRadius R) x) =
        fun x ↦ (Set.indicator {x | R ≤ ‖x‖} v x) • ∇ (cutoffRadius R) x from by
      ext x; by_cases hx : R ≤ ‖x‖
      · rw [Set.indicator_of_mem (show x ∈ {y : ℝ³ | R ≤ ‖y‖} from hx)]
      · push Not at hx; rw [gradient_cutoffRadius_eq_zero_of_norm_lt hR hx, smul_zero, smul_zero],
      ← eLpNorm_three_gradient_cutoffRadius hR]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := Set.indicator {x | R ≤ ‖x‖} v)
      (f := ∇ (cutoffRadius R)) (p := 6) (q := 3) (r := 2) (by norm_num)
  · have hinv0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp hRn)
    have hlim : Tendsto (fun n : ℕ ↦
        (eLpNorm (Set.indicator {x | (n : ℝ) + 1 ≤ ‖x‖} (Δ v)) 2 volume +
          ENNReal.ofReal (2 * ((n : ℝ) + 1)⁻¹ * Cg) * eLpNorm (∇ v) 2 volume) +
        eLpNorm v 6 volume * (ENNReal.ofReal ((n : ℝ) + 1)⁻¹ *
          eLpNorm (Δ cutoffUnit) 3 volume)) atTop (𝓝 0) := by
      have hs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * ((n : ℝ) + 1)⁻¹ * Cg)) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal
          ((tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hRn)).mul_const Cg)
      have h3 := ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.mul_const hinv0
          (Or.inr memLp_three_laplacian_cutoffUnit.eLpNorm_lt_top.ne))
        (Or.inr hv6.eLpNorm_lt_top.ne)
      rw [show (0 : ℝ≥0∞) = (0 + 0) + 0 by simp]
      exact (ht2.add (by simpa using ENNReal.Tendsto.mul_const hs (Or.inr
        hg2.eLpNorm_lt_top.ne))).add (by simpa using h3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ ?_
    set R : ℝ := (n : ℝ) + 1; have hR : 0 < R := by positivity
    set f₁ : ℝ³ → ℝ := fun x ↦ (cutoffRadius R x - 1) • Δ v x
    set f₂ : ℝ³ → ℝ := fun x ↦ 2 * ⟪∇ (cutoffRadius R) x, ∇ v x⟫_ℝ
    set f₃ : ℝ³ → ℝ := fun x ↦ v x * Δ (cutoffRadius R) x
    rw [show Δ (cutoffTestSeq v hv_cd n : ℝ³ → ℝ) - Δ v = (f₁ + f₂) + f₃ from by
      ext x
      have hl : Δ (cutoffTestSeq v hv_cd n : ℝ³ → ℝ) x = cutoffRadius R x * Δ v x +
          2 * ⟪∇ (cutoffRadius R) x, ∇ v x⟫_ℝ + v x * Δ (cutoffRadius R) x := by
        change Δ (fun y ↦ cutoffRadius R y * v y) x = _
        exact ((contDiff_cutoffRadius R).contDiffAt.of_le (by simp)).laplacian_fun_mul
          (hv_cd.contDiffAt.of_le (by simp))
      simp only [f₁, f₂, f₃, Pi.sub_apply, Pi.add_apply, hl, smul_eq_mul]; ring]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ((eLpNorm_add_le (by norm_num)).trans
      (add_le_add (eLpNorm_cutoff_sub_one_smul_le hlv_cont.aestronglyMeasurable hR 2) ?_)) ?_)
    · calc eLpNorm f₂ 2 volume ≤ eLpNorm ((2 * R⁻¹ * Cg) • ∇ v) 2 volume := by
            refine eLpNorm_mono (continuous_const.mul ((continuous_gradient_of_contDiff
              (contDiff_cutoffRadius R)).inner hgv_cont)).aestronglyMeasurable fun x ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
            have := norm_gradient_cutoffRadius_le hR hCg x
            have := abs_real_inner_le_norm (∇ (cutoffRadius R) x) (∇ v x)
            exact ((by gcongr : _ ≤ 2 * (‖∇ (cutoffRadius R) x‖ * ‖∇ v x‖)).trans
              (by gcongr : _ ≤ 2 * (R⁻¹ * Cg * ‖∇ v x‖))).trans_eq (by ring)
        _ = ENNReal.ofReal (2 * R⁻¹ * Cg) * eLpNorm (∇ v) 2 volume := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    · rw [← eLpNorm_three_laplacian_cutoffRadius hR]
      exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := v) (f := Δ (cutoffRadius R))
        (p := 6) (q := 3) (r := 2) (by norm_num)

private lemma exists_spaceD_of_smooth {v : ℝ³ → ℝ} (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv6 : MemLp v 6 volume) (hg2 : MemLp (∇ v) 2 volume) (hl2 : MemLp (Δ v) 2 volume) :
    ∃ u : SpaceD, u.contFun = v ∧ u.gradFun =ᵐ[volume] ∇ v ∧ u.laplacianFun =ᵐ[volume] Δ v := by
  have ht := tendsto_cutoffTestSeq_eLpNorm hv_cd hv6 hg2 hl2
  have hrestr : (volume : Measure (ℝ³)).restrict ((⊤ : Opens (ℝ³)) : Set (ℝ³)) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  obtain ⟨d, hd_sob', hd_grad'⟩ := TauCeti.D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto
    (mu := (volume : Measure (ℝ³))) (Omega := (⊤ : Opens (ℝ³))) ENNReal.ofNat_ne_top hexp32
    (by rwa [hrestr]) (by rwa [hrestr]) (cutoffTestSeq v hv_cd)
    (by simpa [hrestr] using ht.1) (by simpa [hrestr] using ht.2.1)
  have hd_sob : (TauCeti.D1p0.sobolevEmbeddingL hexp32 d : _ → ℝ) =ᵐ[volume] v := by
    simpa [Opens.coe_top] using hd_sob'
  let u : SpaceD :=
    { d12 := d, laplacian := hl2.toLp (Δ v), weak_laplacian := fun χ ↦ by
        rw [sobolev6L_def,
          integral_congr_ae (hd_sob.mono fun x hx ↦ congrArg (Δ (χ : ℝ³ → ℝ) x * ·) hx),
          integral_congr_ae (hl2.coeFn_toLp.mono fun x hx ↦ congrArg ((χ : ℝ³ → ℝ) x * ·) hx)]
        simpa only [smul_eq_mul, mul_comm, Opens.coe_top, Measure.restrict_univ] using
          (hv_cd.of_le (by simp)).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
            (μ := volume) χ }
  refine ⟨u, (SpaceD.contFun_eq_of_continuous_ae hv_cd.continuous
      (by rw [SpaceD.sobolevFun_def, sobolev6L_def]; exact hd_sob.symm)).symm,
    by rw [SpaceD.gradFun_def]; simpa [Opens.coe_top] using hd_grad',
    by rw [SpaceD.laplacianFun_def]; exact hl2.coeFn_toLp⟩

private lemma coulombConvTestSpaceD_exists {a : ℝ} (ha : 0 < a) (ψ : 𝓓ℝ³) :
    ∃ u : SpaceD, u.contFun = coulombConvTest a ψ ∧ u.gradFun =ᵐ[volume] ∇ (coulombConvTest a ψ) ∧
      u.laplacianFun =ᵐ[volume] Δ (coulombConvTest a ψ) :=
  exists_spaceD_of_smooth (coulombConvTest_contDiff ha ψ) (memLp_six_coulombConvTest ha ψ)
    (memLp_two_gradient_coulombConvTest ha ψ) (memLp_two_laplacian_coulombConvTest ha ψ)

/-- Modified Coulomb convolution $\mathcal{K}_a * \psi$ viewed as an element of $\mathcal{D}$. -/
def coulombConvTestSpaceD (a : ℝ) (ha : 0 < a)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) : SpaceD :=
  Classical.choose (coulombConvTestSpaceD_exists ha ψ)

theorem contFun_coulombConvTestSpaceD {a : ℝ} (ha : 0 < a)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    (coulombConvTestSpaceD a ha ψ).contFun = coulombConvTest a ψ :=
  (Classical.choose_spec (coulombConvTestSpaceD_exists ha ψ)).1

theorem gradFun_coulombConvTestSpaceD_ae {a : ℝ} (ha : 0 < a)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    (coulombConvTestSpaceD a ha ψ).gradFun =ᵐ[volume] ∇ (coulombConvTest a ψ) :=
  (Classical.choose_spec (coulombConvTestSpaceD_exists ha ψ)).2.1

theorem laplacianFun_coulombConvTestSpaceD_ae {a : ℝ} (ha : 0 < a)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    (coulombConvTestSpaceD a ha ψ).laplacianFun =ᵐ[volume] Δ (coulombConvTest a ψ) :=
  (Classical.choose_spec (coulombConvTestSpaceD_exists ha ψ)).2.2

private lemma pairing_coulombConvTestSpaceD_ofTestFunction {a : ℝ} (ha : 0 < a) (φ ψ : 𝓓ℝ³) :
    (∫ x, ⟪(SpaceD.ofTestFunction φ).gradFun x, (coulombConvTestSpaceD a ha ψ).gradFun x⟫_ℝ) +
      a ^ 2 * ∫ x, (SpaceD.ofTestFunction φ).laplacianFun x *
        (coulombConvTestSpaceD a ha ψ).laplacianFun x =
      4 * Real.pi * ∫ x, (SpaceD.ofTestFunction φ).contFun x * (ψ : ℝ³ → ℝ) x := by
  rw [integral_congr_ae ((SpaceD.gradFun_ofTestFunction_ae φ).and
        (gradFun_coulombConvTestSpaceD_ae ha ψ) |>.mono fun _ ⟨h1, h2⟩ ↦
          congrArg₂ (inner ℝ) h1 h2),
    integral_congr_ae ((SpaceD.laplacianFun_ofTestFunction_ae φ).and
        (laplacianFun_coulombConvTestSpaceD_ae ha ψ) |>.mono fun _ ⟨h1, h2⟩ ↦
          congrArg₂ (· * ·) h1 h2),
    integral_congr_ae (ae_of_all _ fun x ↦ congrArg (· * (ψ : ℝ³ → ℝ) x)
      (SpaceD.contFun_ofTestFunction φ x))]
  have hgradφ_int : Integrable (fun x ↦ ‖∇ (φ : ℝ³ → ℝ) x‖) volume :=
    (continuous_gradient_of_contDiff φ.contDiff).norm.integrable_of_hasCompactSupport
      (hasCompactSupport_grad_testFunction φ).norm
  have hψ_abs_int : Integrable (fun y ↦ |(ψ : ℝ³ → ℝ) y|) volume :=
    ψ.contDiff.continuous.abs.integrable_of_hasCompactSupport ψ.hasCompactSupport.abs
  have hfub1_int : Integrable (Function.uncurry fun x y : ℝ³ ↦
      (ψ : ℝ³ → ℝ) y * ⟪∇ (φ : ℝ³ → ℝ) x, coulombGrad a (x - y)⟫_ℝ) (volume.prod volume) := by
    refine ((hgradφ_int.mul_prod hψ_abs_int).const_mul (2 * a ^ 2)⁻¹).mono'
      ((ψ.contDiff.continuous.comp continuous_snd).aestronglyMeasurable.mul
        (((continuous_gradient_of_contDiff φ.contDiff).comp
          continuous_fst).aestronglyMeasurable.inner
          ((measurable_coulombGrad a).comp
            (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable))
      (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_mul]
    calc |(ψ : ℝ³ → ℝ) y| * |⟪∇ (φ : ℝ³ → ℝ) x, coulombGrad a (x - y)⟫_ℝ|
        ≤ |(ψ : ℝ³ → ℝ) y| * (‖∇ (φ : ℝ³ → ℝ) x‖ * (2 * a ^ 2)⁻¹) := by
          gcongr; exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (norm_coulombGrad_le ha _) (norm_nonneg _))
      _ = (2 * a ^ 2)⁻¹ * (‖∇ (φ : ℝ³ → ℝ) x‖ * |(ψ : ℝ³ → ℝ) y|) := by ring
  have hrow1 : ∀ y, (∫ x, (ψ : ℝ³ → ℝ) y * ⟪∇ (φ : ℝ³ → ℝ) x, coulombGrad a (x - y)⟫_ℝ) =
      (ψ : ℝ³ → ℝ) y * (-∫ x, ⟪coulombGrad a (y - x), ∇ (φ : ℝ³ → ℝ) x⟫_ℝ) := fun y ↦ by
    rw [integral_const_mul, ← integral_neg]; congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [show x - y = -(y - x) by abel, coulombGrad_neg, inner_neg_right,
        real_inner_comm])
  have hterm1 : (∫ x, ⟪∇ (φ : ℝ³ → ℝ) x, ∇ (coulombConvTest a ψ) x⟫_ℝ) = ∫ y, (ψ : ℝ³ → ℝ) y *
        (-∫ x, ⟪coulombGrad a (y - x), ∇ (φ : ℝ³ → ℝ) x⟫_ℝ) := by
    rw [integral_congr_ae (ae_of_all _ fun x ↦
          (congrArg (⟪∇ (φ : ℝ³ → ℝ) x, ·⟫_ℝ) (gradient_coulombConvTest ha ψ x)).trans <|
            (integral_inner (integrable_smul_coulombGrad ha ψ x) _).symm.trans <|
              integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_smul_right _ _ _)),
      integral_integral_swap hfub1_int]
    exact integral_congr_ae (ae_of_all _ hrow1)
  have hL1_lap : Integrable (coulombLaplacian a) volume :=
    ((CoulombEigenfunction.integrable_yukawaKernel (E := ℝ³)
      (inv_pos.mpr ha)).const_mul (-(4 * Real.pi / a ^ 2))).congr
        ((by rw [ae_iff]; simp : ∀ᵐ z : ℝ³ ∂volume, z ≠ 0).mono
          fun _ hz ↦ (coulombLaplacian_eq_yukawaKernel ha hz).symm)
  obtain ⟨MΔ, hMΔ⟩ := ((φ.contDiff.of_le (by simp)).continuous_laplacian)
    |>.bounded_above_of_compact_support φ.hasCompactSupport.laplacian
  have hfub2_int : Integrable (Function.uncurry fun x y : ℝ³ ↦
      Δ (φ : ℝ³ → ℝ) x * (coulombLaplacian a (x - y) * (ψ : ℝ³ → ℝ) y)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun x y : ℝ³ ↦
        Δ (φ : ℝ³ → ℝ) x * (coulombLaplacian a (x - y) * (ψ : ℝ³ → ℝ) y)) (volume.prod volume) :=
      (((φ.contDiff.of_le (by simp)).continuous_laplacian.comp
        continuous_fst).aestronglyMeasurable).mul (((measurable_coulombLaplacian a).comp
            (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable.mul
            (ψ.contDiff.continuous.comp continuous_snd).aestronglyMeasurable)
    rw [integrable_prod_iff' hmeas]
    have hdom_row : ∀ y x, ‖Δ (φ : ℝ³ → ℝ) x * (coulombLaplacian a (x - y) * (ψ : ℝ³ → ℝ) y)‖ ≤
        MΔ * |(ψ : ℝ³ → ℝ) y| * ‖coulombLaplacian a (x - y)‖ := fun y x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have : |Δ (φ : ℝ³ → ℝ) x| ≤ MΔ := by simpa [Real.norm_eq_abs] using hMΔ x
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by ring)
    refine ⟨ae_of_all _ fun y ↦ ((hL1_lap.norm.comp_sub_right y).const_mul _).mono'
        ((φ.contDiff.of_le (by simp)).continuous_laplacian.aestronglyMeasurable.mul
          (((measurable_coulombLaplacian a).comp (measurable_id.sub measurable_const)
            ).aestronglyMeasurable.mul (aestronglyMeasurable_const (b := (ψ : ℝ³ → ℝ) y))))
        (ae_of_all _ (hdom_row y)), ?_⟩
    set L1 := ∫ z, ‖coulombLaplacian a z‖
    refine (hψ_abs_int.const_mul (MΔ * L1)).mono'
      (hmeas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      ((hL1_lap.norm.comp_sub_right y).const_mul _) (ae_of_all _ (hdom_row y))).trans_eq (by
        rw [integral_const_mul, integral_sub_right_eq_self (fun z ↦ ‖coulombLaplacian a z‖) y]
        ring)
  have hrow2 : ∀ y, (∫ x, Δ (φ : ℝ³ → ℝ) x * (coulombLaplacian a (x - y) * (ψ : ℝ³ → ℝ) y)) =
      (ψ : ℝ³ → ℝ) y * ∫ x, coulombLaplacian a (y - x) * Δ (φ : ℝ³ → ℝ) x := fun y ↦ by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [show coulombLaplacian a (x - y) = coulombLaplacian a (y - x) by
        simp [coulombLaplacian_def, norm_sub_rev]]; ring)
  rw [hterm1,
    show a ^ 2 * (∫ x, Δ (φ : ℝ³ → ℝ) x * Δ (coulombConvTest a ψ) x) = ∫ y, (ψ : ℝ³ → ℝ) y *
        (a ^ 2 * ∫ x, coulombLaplacian a (y - x) * Δ (φ : ℝ³ → ℝ) x) by
      rw [integral_congr_ae (ae_of_all _ fun x ↦
            (congrArg (Δ (φ : ℝ³ → ℝ) x * ·) (laplacian_coulombConvTest ha ψ x)).trans
              (integral_const_mul _ _).symm),
        integral_integral_swap hfub2_int, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hrow2 y]; ring),
    ← integral_add (hfub1_int.integral_prod_right.congr (ae_of_all _ hrow1))
      ((hfub2_int.integral_prod_right.const_mul (a ^ 2)).congr
        (ae_of_all _ fun y ↦ by dsimp only [Function.uncurry]; rw [hrow2 y]; ring)),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [← mul_add, ← testFunction_eq_coulombPairing ha φ y]; ring)

/-- Exact pairing identity with the $4\pi$ factor: for every $u \in \mathcal{D}$ and test function
$\psi \in C_0^\infty(\mathbb{R}^3)$,
$\int \langle \nabla u, \nabla (\mathcal{K}_a * \psi) \rangle +
a^2 \int \Delta u \, \Delta (\mathcal{K}_a * \psi) = 4\pi \int u \psi$. -/
theorem pairing_coulombConvTestSpaceD {a : ℝ} (ha : 0 < a) (u : SpaceD)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    (∫ x, ⟪u.gradFun x, (coulombConvTestSpaceD a ha ψ).gradFun x⟫_ℝ) +
      a ^ 2 * ∫ x, u.laplacianFun x * (coulombConvTestSpaceD a ha ψ).laplacianFun x =
        4 * Real.pi * ∫ x, u.contFun x * (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  set U := coulombConvTestSpaceD a ha ψ
  obtain ⟨φ, hφ_unif, hφ_norm, _⟩ := u.exists_seq_ofTestFunction_tendstoUniformly
  have h1 := (tendsto_real_eq (tendsto_integral_inner_of_tendsto_eLpNorm_two U.memLp_two_gradFun
      u.memLp_two_gradFun (fun n ↦ memLp_two_grad_testFunction (φ n))
      (eLpNorm_grad_sub_tendsto_zero hφ_norm))
      (integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _))).congr fun n ↦
        integral_congr_ae ((SpaceD.gradFun_ofTestFunction_ae (φ n)).mono fun x hx ↦
          (real_inner_comm _ _).trans (congrArg (⟪·, U.gradFun x⟫_ℝ) hx.symm))
  have h2 := (tendsto_real_eq (tendsto_integral_mul_of_tendsto_eLpNorm_two U.memLp_two_laplacianFun
      u.memLp_two_laplacianFun (fun n ↦ memLp_two_laplacian_testFunction (φ n))
      (eLpNorm_laplacian_sub_tendsto_zero hφ_norm))
      (integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _))).congr fun n ↦
        integral_congr_ae ((SpaceD.laplacianFun_ofTestFunction_ae (φ n)).mono fun x hx ↦
          (mul_comm _ _).trans (congrArg (· * U.laplacianFun x) hx.symm))
  have hψ_int : Integrable (ψ : ℝ³ → ℝ) volume :=
    ψ.contDiff.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hrhs := ((tendsto_real_eq (tendsto_integral_mul_of_tendstoUniformly hψ_int
      (fun n ↦ (φ n).contDiff.continuous) u.continuous_contFun
      (integrable_mul_of_bdd hψ_int u.continuous_contFun.aestronglyMeasurable
        (SpaceD.abs_contFun_le_normD u)) hφ_unif)
      (integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _))).const_mul (4 * Real.pi)).congr
      fun n ↦ congrArg (4 * Real.pi * ·) (integral_congr_ae (ae_of_all _ fun x ↦
        (mul_comm _ _).trans
          (congrArg (· * (ψ : ℝ³ → ℝ) x) (SpaceD.contFun_ofTestFunction (φ n) x).symm)))
  exact tendsto_nhds_unique ((h1.add (h2.const_mul (a ^ 2))).congr
    fun n ↦ pairing_coulombConvTestSpaceD_ofTestFunction ha (φ n) ψ) hrhs

end CoulombConvTest

/-! ### Remark `\ref{rem2.2}` (Sharp) and Theorem `\ref{th*1}`(i) -/

section SupersolutionReduction

/-- Every positive distribution supersolution $u \in \mathcal{D}$ is an almost-everywhere
$(4\pi)^{-1}$-scaled integral supersolution. -/
theorem rem2_2_sharp {a q : ℝ} (ha : 0 < a) (_hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsuper : IsDistSuperSol a q u) :
    IsScaledIntegralSuperSolAE a (4 * Real.pi)⁻¹ q u.contFun := by
  have huq_cont : Continuous (fun x ↦ (u.contFun x) ^ q) :=
    u.continuous_contFun.rpow_const fun x ↦ Or.inl (hpos x).ne'
  set G : ℝ³ → ℝ≥0∞ := fun y ↦ ∫⁻ x, ENNReal.ofReal (coulombKernel a (y - x) * (u.contFun x) ^ q)
  have hK_meas : Measurable (fun p : ℝ³ × ℝ³ ↦
      ENNReal.ofReal (coulombKernel a (p.2 - p.1) * (u.contFun p.1) ^ q)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_coulombKernel ha).comp (continuous_snd.sub continuous_fst)).mul
        (huq_cont.comp continuous_fst)).measurable
  have hG_meas : Measurable G := (ENNReal.measurable_ofReal.comp
      (((continuous_coulombKernel ha).comp (continuous_fst.sub continuous_snd)).mul
        (huq_cont.comp continuous_snd)).measurable).lintegral_prod_right'
  have hpair_le : ∀ ψ : 𝓓ℝ³, (∀ x, 0 ≤ ψ x) → ∫⁻ y, ENNReal.ofReal ((ψ : ℝ³ → ℝ) y) * G y ≤
        ENNReal.ofReal (4 * Real.pi * ∫ y, u.contFun y * (ψ : ℝ³ → ℝ) y) := by
    intro ψ hψ_nn
    set Φ := coulombConvTest a ψ; set U := coulombConvTestSpaceD a ha ψ
    set φ := cutoffTestSeq Φ (coulombConvTest_contDiff ha ψ)
    have hφ_nn : ∀ n x, 0 ≤ (φ n : ℝ³ → ℝ) x := fun n x ↦ mul_nonneg (cutoffRadius_nonneg _ x)
        (integral_nonneg fun y ↦ mul_nonneg (coulombKernel_nonneg ha.le _) (hψ_nn y))
    have ht := tendsto_cutoffTestSeq_eLpNorm (coulombConvTest_contDiff ha ψ)
      (memLp_six_coulombConvTest ha ψ) (memLp_two_gradient_coulombConvTest ha ψ)
      (memLp_two_laplacian_coulombConvTest ha ψ)
    have htoReal : ∀ {F : Type} [NormedAddCommGroup F] (fn : ℕ → ℝ³ → F) {g₁ g₂ : ℝ³ → F},
        Tendsto (fun n ↦ eLpNorm (fn n - g₁) 2 volume) atTop (𝓝 0) → g₂ =ᵐ[volume] g₁ →
        Tendsto (fun n ↦ (eLpNorm (fn n - g₂) 2 volume).toReal) atTop (𝓝 0) := by
      intro F _ fn g₁ g₂ hlim hae
      exact (by simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))).tendsto.comp hlim
        : Tendsto (fun n ↦ (eLpNorm (fn n - g₁) 2 volume).toReal) atTop (𝓝 0)).congr fun n ↦
        congrArg ENNReal.toReal (eLpNorm_congr_ae <| hae.mono fun x hx ↦ by
          rw [Pi.sub_apply, Pi.sub_apply, hx])
    have hrhs_lim : Tendsto (fun n ↦ (∫ x, ⟪u.gradFun x, ∇ (φ n : ℝ³ → ℝ) x⟫_ℝ) +
          a ^ 2 * ∫ x, u.laplacianFun x * Δ (φ n : ℝ³ → ℝ) x)
        atTop (𝓝 (4 * Real.pi * ∫ y, u.contFun y * (ψ : ℝ³ → ℝ) y)) :=
      tendsto_real_eq
        ((tendsto_integral_inner_of_tendsto_eLpNorm_two u.memLp_two_gradFun U.memLp_two_gradFun
          (fun n ↦ memLp_two_grad_testFunction (φ n))
          (htoReal (F := ℝ³) (fun n ↦ ∇ (φ n : ℝ³ → ℝ)) ht.2.1
            (gradFun_coulombConvTestSpaceD_ae ha ψ))).add
          ((tendsto_integral_mul_of_tendsto_eLpNorm_two u.memLp_two_laplacianFun
            U.memLp_two_laplacianFun (fun n ↦ memLp_two_laplacian_testFunction (φ n))
            (htoReal (F := ℝ) (fun n ↦ Δ (φ n : ℝ³ → ℝ)) ht.2.2
              (laplacianFun_coulombConvTestSpaceD_ae ha ψ))).const_mul (a ^ 2)))
        (pairing_coulombConvTestSpaceD ha u ψ)
    have hfull_le : ∫⁻ x, ENNReal.ofReal ((u.contFun x) ^ q * Φ x) ≤
        ENNReal.ofReal (4 * Real.pi * ∫ y, u.contFun y * (ψ : ℝ³ → ℝ) y) := by
      refine lintegral_le_of_closedBall_le (ENNReal.measurable_ofReal.comp
        (huq_cont.mul (coulombConvTest_contDiff ha ψ).continuous).measurable) fun N ↦
        ge_of_tendsto (ENNReal.tendsto_ofReal hrhs_lim) ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hint_n : Integrable (fun x ↦ (u.contFun x) ^ q * (φ n : ℝ³ → ℝ) x) volume :=
        (huq_cont.mul (φ n).contDiff.continuous).integrable_of_hasCompactSupport
          (φ n).hasCompactSupport.mul_left
      calc ∫⁻ x in closedBall (0 : ℝ³) ((N : ℝ) + 1), ENNReal.ofReal ((u.contFun x) ^ q * Φ x)
          ≤ ∫⁻ x, ENNReal.ofReal ((u.contFun x) ^ q * (φ n : ℝ³ → ℝ) x) :=
            lintegral_closedBall_le fun x hx ↦ by
              change ENNReal.ofReal ((u.contFun x) ^ q * Φ x) ≤
                ENNReal.ofReal ((u.contFun x) ^ q * (cutoffRadius ((n : ℝ) + 1) x * Φ x))
              rw [cutoffRadius_eq_one_of_norm_le (by positivity) (hx.trans (by gcongr)), one_mul]
        _ = ENNReal.ofReal (∫ x, (u.contFun x) ^ q * (φ n : ℝ³ → ℝ) x) :=
            (ofReal_integral_eq_lintegral_ofReal hint_n
              (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (hpos x).le _) (hφ_nn n x))).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal
            ((isDistSuperSol_iff_grad_laplacian a q u).mp hsuper (φ n) (hφ_nn n))
    have htonelli : (∫⁻ y, ENNReal.ofReal ((ψ : ℝ³ → ℝ) y) * G y) =
        ∫⁻ x, ENNReal.ofReal ((u.contFun x) ^ q * Φ x) := by
      have h1 : (∫⁻ y, ENNReal.ofReal ((ψ : ℝ³ → ℝ) y) * G y) =
          ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((ψ : ℝ³ → ℝ) y) *
            ENNReal.ofReal (coulombKernel a (y - x) * (u.contFun x) ^ q) :=
        lintegral_congr fun _ ↦ (lintegral_const_mul _ (hK_meas.comp measurable_prodMk_right)).symm
      rw [h1, lintegral_lintegral_swap ((ENNReal.measurable_ofReal.comp
        (ψ.contDiff.continuous.comp continuous_fst).measurable).mul
        (ENNReal.measurable_ofReal.comp
          (((continuous_coulombKernel ha).comp (continuous_fst.sub continuous_snd)).mul
            (huq_cont.comp continuous_snd)).measurable)).aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      have hKψ_int : Integrable (fun y ↦ coulombKernel a (x - y) * (ψ : ℝ³ → ℝ) y) volume :=
        (((continuous_coulombKernel ha).comp (continuous_const.sub continuous_id)).mul
          ψ.contDiff.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
      dsimp only [Φ]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hpos x).le _), coulombConvTest_def,
        ofReal_integral_eq_lintegral_ofReal hKψ_int
          (ae_of_all _ fun y ↦ mul_nonneg (coulombKernel_nonneg ha.le _) (hψ_nn y)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun y ↦ by
        rw [← ENNReal.ofReal_mul (hψ_nn y), ← ENNReal.ofReal_mul (Real.rpow_nonneg (hpos x).le _),
          coulombKernel_sub_comm]; congr 1; ring
    rwa [htonelli]
  have hG_ball_lt_top : ∀ R : ℝ, 0 < R → ∫⁻ y in closedBall (0 : ℝ³) R, G y < (∞ : ℝ≥0∞) := by
    intro R hR
    let ψR : 𝓓ℝ³ := ⟨cutoffRadius R, contDiff_cutoffRadius R, hasCompactSupport_cutoffRadius hR,
      fun _ _ ↦ trivial⟩
    calc ∫⁻ y in closedBall (0 : ℝ³) R, G y
        ≤ ∫⁻ y, ENNReal.ofReal ((ψR : ℝ³ → ℝ) y) * G y := lintegral_closedBall_le fun y hy ↦ by
            change G y ≤ ENNReal.ofReal (cutoffRadius R y) * G y
            rw [cutoffRadius_eq_one_of_norm_le hR hy, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := hpair_le ψR (cutoffRadius_nonneg R)
      _ < (∞ : ℝ≥0∞) := ENNReal.ofReal_lt_top
  have hG_lt_top_ae : ∀ᵐ y ∂volume, G y < (∞ : ℝ≥0∞) := by
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ n : ℕ, {y : ℝ³ | ‖y‖ ≤ (n : ℝ) + 1 ∧ ¬G y < (∞ : ℝ≥0∞)})
      (fun y hy ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
        exact mem_iUnion.mpr ⟨n, by linarith, hy⟩)
      (measure_iUnion_null fun n : ℕ ↦ by
        have hae_n := ae_lt_top hG_meas (hG_ball_lt_top ((n : ℝ) + 1) (by positivity)).ne
        rw [ae_restrict_iff' measurableSet_closedBall, ae_iff] at hae_n
        simpa [not_imp, mem_closedBall, dist_zero_right] using hae_n)
  set g : ℝ³ → ℝ := fun y ↦ (G y).toReal
  have hg_loc : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]; intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ³)
    refine IntegrableOn.mono_set ⟨(ENNReal.measurable_toReal.comp hG_meas).aestronglyMeasurable,
      (lintegral_mono fun y ↦ by
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le).trans_lt
        (hG_ball_lt_top (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1)))⟩
      (hR.trans (closedBall_subset_closedBall (le_max_left R 1)))
  set h : ℝ³ → ℝ := fun y ↦ u.contFun y - (4 * Real.pi)⁻¹ * g y
  have hh_loc : LocallyIntegrable h volume :=
    u.continuous_contFun.locallyIntegrable.sub (hg_loc.smul (4 * Real.pi)⁻¹)
  have hh_pair : ∀ ψ : 𝓓ℝ³, (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ y, (ψ : ℝ³ → ℝ) y * h y := by
    intro ψ hψ_nn
    have hψg_int : Integrable (fun y ↦ (ψ : ℝ³ → ℝ) y * g y) volume :=
      hg_loc.integrable_smul_left_of_hasCompactSupport ψ.contDiff.continuous ψ.hasCompactSupport
    have hψu_int : Integrable (fun y ↦ (ψ : ℝ³ → ℝ) y * u.contFun y) volume :=
      (ψ.contDiff.continuous.mul u.continuous_contFun).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right
    have hle_real : ∫ y, (ψ : ℝ³ → ℝ) y * g y ≤
        4 * Real.pi * ∫ y, u.contFun y * (ψ : ℝ³ → ℝ) y := by
      refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (integral_nonneg fun y ↦ mul_nonneg (hpos y).le (hψ_nn y)))).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal hψg_int
        (ae_of_all _ fun y ↦ mul_nonneg (hψ_nn y) ENNReal.toReal_nonneg)]
      exact (lintegral_congr_ae (hG_lt_top_ae.mono fun y hy ↦ by
        rw [ENNReal.ofReal_mul (hψ_nn y), ENNReal.ofReal_toReal hy.ne])).trans_le
        (hpair_le ψ hψ_nn)
    rw [show (∫ y, (ψ : ℝ³ → ℝ) y * h y) = (∫ y, u.contFun y * (ψ : ℝ³ → ℝ) y) -
        (4 * Real.pi)⁻¹ * ∫ y, (ψ : ℝ³ → ℝ) y * g y by
      rw [← integral_const_mul,
        integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _) (f := fun y ↦ u.contFun y * ψ y),
        ← integral_sub hψu_int (hψg_int.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [h]; ring), sub_nonneg]
    exact (mul_le_mul_of_nonneg_left hle_real (by positivity)).trans_eq (by
      field_simp [Real.pi_ne_zero])
  let e : (⊤ : Opens (ℝ³)) ≃ᵐ ℝ³ := (Homeomorph.Set.univ (ℝ³)).toMeasurableEquiv
  set ρ : Measure (⊤ : Opens (ℝ³)) := Measure.map e.symm volume
  have hmp : MeasurePreserving e ρ volume := ⟨e.measurable, by
      rw [Measure.map_map e.measurable e.symm.measurable, MeasurableEquiv.self_comp_symm,
        Measure.map_id]⟩
  have hh_loc_top : LocallyIntegrable (fun x : (⊤ : Opens (ℝ³)) ↦ h (e x)) ρ := by
    let _ : LocallyCompactSpace (⊤ : Opens (ℝ³)) := (⊤ : Opens (ℝ³)).isOpen.locallyCompactSpace
    rw [locallyIntegrable_iff]; intro K hK; rw [← Set.preimage_image_eq K e.injective]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (hh_loc.integrableOn_isCompact (hK.image continuous_subtype_val))
  have hh_ae_nonneg : ∀ᵐ y ∂volume, 0 ≤ h y := by
    have hh_meas : MeasurableSet {y : ℝ³ | 0 ≤ h y} := measurableSet_Ici.preimage
      (u.continuous_contFun.measurable.sub
        (measurable_const.mul (ENNReal.measurable_toReal.comp hG_meas)))
    rw [← hmp.map_eq, ae_map_iff e.measurable.aemeasurable hh_meas]
    exact TauCeti.ae_nonneg_of_forall_integral_mul_nonneg hh_loc_top fun ψ hψ ↦ by
      change 0 ≤ ∫ x : (⊤ : Opens (ℝ³)), (ψ : ℝ³ → ℝ) (e x) * h (e x) ∂ρ
      rw [hmp.integral_comp e.measurableEmbedding (fun y ↦ (ψ : ℝ³ → ℝ) y * h y)]
      exact hh_pair ψ hψ
  have hint_of_fin : ∀ {y}, G y < (∞ : ℝ≥0∞) →
      Integrable (fun x ↦ coulombKernel a (y - x) * (u.contFun x) ^ q) volume := fun {y} hy ↦
    ⟨(((continuous_coulombKernel ha).comp (continuous_const.sub continuous_id)).mul
      huq_cont).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (∫⁻ x, ‖coulombKernel a (y - x) * (u.contFun x) ^ q‖ₑ) = G y from
        lintegral_congr fun x ↦ Real.eNorm_eq_ofReal
          (mul_nonneg (coulombKernel_nonneg ha.le _) (Real.rpow_nonneg (hpos x).le _))]
      exact hy⟩
  refine IsScaledIntegralSuperSolAE.mk' u.continuous_contFun.aestronglyMeasurable
    (ae_of_all _ hpos) (hG_lt_top_ae.mono fun _ hy ↦ hint_of_fin hy) ?_
  filter_upwards [hG_lt_top_ae, hh_ae_nonneg] with y hy_fin hy_nn
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ mul_nonneg (coulombKernel_nonneg ha.le _) (Real.rpow_nonneg (hpos x).le _))
    (hint_of_fin hy_fin).aestronglyMeasurable]
  exact sub_nonneg.mp hy_nn

/-- Any positive distribution supersolution $u \in \mathcal{D}$ requires $q > 3$. -/
theorem th_star_1_i {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsuper : IsDistSuperSol a q u) : 3 < q :=
  by_contra fun hle ↦
    tha1_scaled_ae ha (by positivity) hq (not_lt.mp hle) (rem2_2_sharp ha hq hpos hsuper)

end SupersolutionReduction

end Papers.arxiv_2607_05919

end
