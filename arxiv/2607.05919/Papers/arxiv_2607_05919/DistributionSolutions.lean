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

public import Papers.arxiv_2607_05919.CoulombKernel
public import Papers.arxiv_2607_05919.Defs
public import Papers.arxiv_2607_05919.DistributionPohozaev
public import Papers.arxiv_2607_05919.LiouvilleIntegral
public import Papers.arxiv_2607_05919.RegularityIntegrability
public import Papers.arxiv_2607_05919.SpaceD

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Integral Representation, Liouville Theorem, and Non-Attainment for Distribution Solutions

This module completes Section 2 (and the `\eqref{zhao}` half of Remark `\ref{rem1.2}`) of
Tiantian Zhou and Yutian Lei, *"Distribution solutions of a static dispersion Schrödinger
equation"* (`arXiv:2607.05919`, `20236.tex:188-195, 298-305, 332-338, 606-880`):

- `th2_star_2`: everywhere integrability $\mathcal{K}_a(x - \cdot) u^q \in L^1(\mathbb{R}^3)$
  for positive distribution solutions $u \in \mathcal{D}$.
- `th2_star_1_sharp` and `th2_star_1_pointwise_sharp`: every positive distribution solution
  $u \in \mathcal{D}$ of `\eqref{A2}` satisfies the scaled integral equation
  $u = (4\pi)^{-1} \mathcal{K}_a * u^q$ almost everywhere and pointwise everywhere.
- `th2_star_3` and `th_star_1`: every positive distribution solution $u \in \mathcal{D}$ forces
  $q > 5$ (combined with the supersolution threshold $q > 3$ in Theorem `\ref{th*1}`).
- `th8_2` and `rem2_3_sharp`: $u \in L^{3(q-1)/2}(\mathbb{R}^3)$ and the first part of
  Theorem `\ref{theq}` (repaired with the $(4\pi)^{-1}$ scaling).
- `zhao_sobolev_ineq` (`zhao_sobolev_ineq_normD`) and `rem1_2_zhao` (`rem1_2_zhao_normD`):
  the Sobolev-type embedding `\eqref{zhao}` on $\mathcal{D}$ and non-attainment of its
  optimal constant at $q = 5$ for all nonzero $u \in \mathcal{D}$.

All results are proved under standard Lean axioms.

## Source correspondence

- `\eqref{zhao}` (`20236.tex:188-195`): `zhao_sobolev_ineq`, `zhao_sobolev_ineq_normD`.
- Theorem `\ref{th*1}` (`20236.tex:298-305`): `th_star_1`.
- Remark `\ref{rem1.2}` for `\eqref{zhao}` (`20236.tex:332-336`): `rem1_2_zhao`,
  `rem1_2_zhao_normD`.
- Theorem `\ref{th2.*3}` (`20236.tex:606-651`): `th2_star_3`.
- Theorem `\ref{th8.2}` (`20236.tex:656-667`): `th8_2`.
- Theorem `\ref{th2.*2}` (`20236.tex:672-708`): `th2_star_2`.
- Theorem `\ref{th2.*1}` (`20236.tex:717-864`): `th2_star_1_sharp`, `th2_star_1_pointwise_sharp`.
- Remark `\ref{rem2.3}` (`20236.tex:877-880`): `rem2_3_sharp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace
  Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝓓ℝ³" => 𝓓((⊤ : Opens ℝ³), ℝ)

local instance instFactOneLeSixDistSol : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeThreeDistSol : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeTwoDistSol : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instHolderTripleSixThreeTwoDistSol : ENNReal.HolderTriple 6 3 2 := ⟨by
  rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

/-! ### Private Helpers -/

section Helpers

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

private lemma gradient_mul_of_contDiff {f g : ℝ³ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ³) :
    ∇ (fun y ↦ f y * g y) x = g x • ∇ f x + f x • ∇ g x := by
  have hd : ∀ {h : ℝ³ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) h →
      HasFDerivAt h (InnerProductSpace.toDual ℝ (ℝ³) (∇ h x)) x := fun hh ↦ by
    rw [toDual_gradient]; exact (hh.differentiable (by simp) x).hasFDerivAt
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left]; change fderiv ℝ (f * g) x w = _; rw [((hd hf).mul (hd hg)).fderiv]
  simp [inner_add_left, real_inner_smul_left, add_comm]

private lemma tendsto_tail_eLpNorm_two_zero {f : ℝ³ → ℝ³} (hf : MemLp f 2 volume) :
    Tendsto (fun R : ℝ ↦ (eLpNorm (Set.indicator {x : ℝ³ | R ≤ ‖x‖} f) 2 volume).toReal)
      atTop (𝓝 0) := by
  have hclosed : ∀ R : ℝ, MeasurableSet {x : ℝ³ | R ≤ ‖x‖} :=
    fun _ ↦ (isClosed_le continuous_const continuous_norm).measurableSet
  have hsq_int : Integrable (fun x ↦ ‖f x‖ ^ 2) volume := hf.norm.integrable_sq
  have hlim_int : Tendsto (fun R : ℝ ↦ ∫ x, Set.indicator {x | R ≤ ‖x‖} (fun y ↦ ‖f y‖ ^ 2) x)
      atTop (𝓝 0) := by
    rw [← integral_zero (ℝ³) ℝ]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖ ^ 2)
      (Eventually.of_forall fun R ↦ hsq_int.aestronglyMeasurable.indicator (hclosed R))
      (Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
        exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) x)
      hsq_int (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <|
        (eventually_gt_atTop ‖x‖).mono fun R hR ↦ by
          dsimp only; rw [Set.indicator_of_notMem (by simpa using not_le.mpr hR)])
  have hsqrt : Tendsto (fun R : ℝ ↦ √(∫ x, Set.indicator {x | R ≤ ‖x‖} (fun y ↦ ‖f y‖ ^ 2) x))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hlim_int
  refine hsqrt.congr fun R ↦ ?_
  have hmem : MemLp (Set.indicator {x : ℝ³ | R ≤ ‖x‖} f) 2 volume :=
    hf.indicator (hclosed R).nullMeasurableSet
  have heq : (eLpNorm (Set.indicator {x : ℝ³ | R ≤ ‖x‖} f) 2 volume).toReal ^ 2 =
      ∫ x, Set.indicator {x | R ≤ ‖x‖} (fun y ↦ ‖f y‖ ^ 2) x := by
    rw [eLpNorm_two_toReal_sq hmem]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : R ≤ ‖x‖
    · simp [Set.indicator_of_mem (show x ∈ {y : ℝ³ | R ≤ ‖y‖} from hx)]
    · simp [Set.indicator_of_notMem (show x ∉ {y : ℝ³ | R ≤ ‖y‖} from hx)]
  rw [← heq, Real.sqrt_sq ENNReal.toReal_nonneg]

end Helpers

/-! ### Everywhere Integrability and Integral Representation -/

section Representation

/-- For every positive distribution solution $u \in \mathcal{D}$ and every $x \in \mathbb{R}^3$,
the kernel product $y \mapsto \mathcal{K}_a(x - y) u(y)^q$ is integrable on $\mathbb{R}^3$. -/
theorem th2_star_2 {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦ coulombKernel a (x - y) * (u.contFun y) ^ q) volume := by
  have hq3 : 3 < q := th_star_1_i ha hq hpos hsol.toSuperSol
  have hq1_pos : 0 < q + 1 := by linarith
  have hK : MemLp (coulombKernel a) (ENNReal.ofReal (q + 1)) volume :=
    memLp_coulombKernel_of_three_lt ha (by linarith)
  have hKx : MemLp (fun y ↦ coulombKernel a (x - y)) (ENNReal.ofReal (q + 1)) volume :=
    hK.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  set r : ℝ := (q + 1) / q
  have hr_pos : 0 < r := by positivity
  have huq_cont : Continuous (fun y ↦ (u.contFun y) ^ q) :=
    u.continuous_contFun.rpow_const fun y ↦ Or.inl (hpos y).ne'
  have huq_mem : MemLp (fun y ↦ (u.contFun y) ^ q) (ENNReal.ofReal r) volume := by
    rw [← integrable_norm_rpow_iff huq_cont.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr_pos.le]
    refine (th8_1 ha hq hpos hsol).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos y).le q), ← Real.rpow_mul (hpos y).le,
      show q * r = q + 1 by dsimp only [r]; field_simp [hq.ne']]
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal (q + 1)) (ENNReal.ofReal r) 1 := ⟨by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
      ← ENNReal.ofReal_inv_of_pos hq1_pos,
      ← ENNReal.ofReal_inv_of_pos hr_pos,
      ← ENNReal.ofReal_inv_of_pos one_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [r]; field_simp [hq1_pos.ne', hq.ne']; ring⟩
  exact hKx.integrable_mul huq_mem

private lemma distSol_pairing_coulombConvTest {a q : ℝ} (ha : 0 < a) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) (ψ : 𝓓ℝ³)
    (hint_uq : Integrable (fun y ↦ (u.contFun y) ^ q * coulombConvTest a ψ y) volume) :
    4 * Real.pi * ∫ x, u.contFun x * (ψ : ℝ³ → ℝ) x =
      ∫ y, (u.contFun y) ^ q * coulombConvTest a ψ y := by
  set Φ := coulombConvTest a ψ
  set U := coulombConvTestSpaceD a ha ψ
  have hΦ_cd := coulombConvTest_contDiff ha ψ
  have hΦ_6 := memLp_six_coulombConvTest ha ψ
  have hgΦ_2 := memLp_two_gradient_coulombConvTest ha ψ
  have hlΦ_2 := memLp_two_laplacian_coulombConvTest ha ψ
  have hΦ_cont := hΦ_cd.continuous
  have hgΦ_cont := continuous_gradient_of_contDiff hΦ_cd
  have hlΦ_cont := (hΦ_cd.of_le (by simp)).continuous_laplacian
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_bound_gradient_cutoffUnit
  let φ : ℕ → 𝓓ℝ³ := fun n ↦
    ⟨fun x ↦ cutoffRadius ((n : ℝ) + 1) x * Φ x,
      (contDiff_cutoffRadius ((n : ℝ) + 1)).mul hΦ_cd,
      (hasCompactSupport_cutoffRadius (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mul_right,
      fun _ _ ↦ trivial⟩
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦ ∫ y, (u.contFun y) ^ q * (φ n : ℝ³ → ℝ) y) atTop
        (𝓝 (∫ y, (u.contFun y) ^ q * Φ y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖(u.contFun y) ^ q * Φ y‖)
      (fun n ↦ (((u.continuous_contFun.rpow_const fun x ↦ Or.inl (hpos x).ne').mul
        (φ n).contDiff.continuous)).aestronglyMeasurable)
      hint_uq.norm (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · change ‖(u.contFun y) ^ q * (cutoffRadius ((n : ℝ) + 1) y * Φ y)‖ ≤ _
      rw [show (u.contFun y) ^ q * (cutoffRadius ((n : ℝ) + 1) y * Φ y) =
          cutoffRadius ((n : ℝ) + 1) y * ((u.contFun y) ^ q * Φ y) by ring, norm_mul,
        Real.norm_of_nonneg (cutoffRadius_nonneg _ y)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoffRadius_le_one _ y)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hy_le : ‖y‖ ≤ (n : ℝ) + 1 := by
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      change (u.contFun y) ^ q * Φ y = (u.contFun y) ^ q * (cutoffRadius ((n : ℝ) + 1) y * Φ y)
      rw [cutoffRadius_eq_one_of_norm_le (by positivity) hy_le, one_mul]
  have ht_grad1 :
      Tendsto (fun n : ℕ ↦ ∫ x, cutoffRadius ((n : ℝ) + 1) x * ⟪u.gradFun x, ∇ Φ x⟫_ℝ) atTop
        (𝓝 (∫ x, ⟪u.gradFun x, ∇ Φ x⟫_ℝ)) := by
    have hint_in := integrable_inner_of_memLp_two u.memLp_two_gradFun hgΦ_2
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖⟪u.gradFun x, ∇ Φ x⟫_ℝ‖)
      (fun n ↦ ((contDiff_cutoffRadius ((n : ℝ) + 1)).continuous.aestronglyMeasurable.mul
        hint_in.aestronglyMeasurable))
      hint_in.norm (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (cutoffRadius_nonneg _ x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoffRadius_le_one _ x)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hx_le : ‖x‖ ≤ (n : ℝ) + 1 := by
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [cutoffRadius_eq_one_of_norm_le (by positivity) hx_le, one_mul]
  have hRn : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht_grad2 :
      Tendsto (fun n : ℕ ↦ ∫ x, Φ x * ⟪u.gradFun x, ∇ (cutoffRadius ((n : ℝ) + 1)) x⟫_ℝ)
        atTop (𝓝 0) := by
    set C₁ : ℝ := (eLpNorm Φ 6 volume * eLpNorm (∇ cutoffUnit) 3 volume).toReal
    have htail_lim : Tendsto (fun n : ℕ ↦
        (eLpNorm (Set.indicator {x : ℝ³ | (n : ℝ) + 1 ≤ ‖x‖} u.gradFun) 2 volume).toReal * C₁)
        atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ ↦
          (eLpNorm (Set.indicator {x : ℝ³ | (n : ℝ) + 1 ≤ ‖x‖} u.gradFun) 2 volume).toReal * C₁)
          atTop (𝓝 (0 * C₁)) :=
        ((tendsto_tail_eLpNorm_two_zero u.memLp_two_gradFun).comp
          (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ))))).mul_const C₁
      simpa using h
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ htail_lim)
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    set tailU := Set.indicator {x : ℝ³ | R ≤ ‖x‖} u.gradFun
    have htail_mem : MemLp tailU 2 volume :=
      u.memLp_two_gradFun.indicator
        (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet
    have hphi_mem2 : MemLp (fun x ↦ Φ x • ∇ (cutoffRadius R) x) 2 volume := by
      have hle : eLpNorm (fun x ↦ Φ x • ∇ (cutoffRadius R) x) 2 volume ≤
          eLpNorm Φ 6 volume * eLpNorm (∇ cutoffUnit) 3 volume := by
        rw [← eLpNorm_three_gradient_cutoffRadius hR]
        exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := Φ) (f := ∇ (cutoffRadius R))
          (p := 6) (q := 3) (r := 2) (by norm_num)
      exact memLp_iff.mpr (hle.trans_lt (ENNReal.mul_lt_top hΦ_6.eLpNorm_lt_top
        memLp_three_gradient_cutoffUnit.eLpNorm_lt_top))
    have hphi_toReal :
        (eLpNorm (fun x ↦ Φ x • ∇ (cutoffRadius R) x) 2 volume).toReal ≤ C₁ := by
      have hle : eLpNorm (fun x ↦ Φ x • ∇ (cutoffRadius R) x) 2 volume ≤
          eLpNorm Φ 6 volume * eLpNorm (∇ cutoffUnit) 3 volume := by
        rw [← eLpNorm_three_gradient_cutoffRadius hR]
        exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := Φ) (f := ∇ (cutoffRadius R))
          (p := 6) (q := 3) (r := 2) (by norm_num)
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hΦ_6.eLpNorm_lt_top.ne
        memLp_three_gradient_cutoffUnit.eLpNorm_lt_top.ne) hle
    have heq_int : (∫ x, Φ x * ⟪u.gradFun x, ∇ (cutoffRadius R) x⟫_ℝ) =
        ∫ x, ⟪tailU x, Φ x • ∇ (cutoffRadius R) x⟫_ℝ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [tailU]
      by_cases hx : R ≤ ‖x‖
      · rw [Set.indicator_of_mem (show x ∈ {y : ℝ³ | R ≤ ‖y‖} from hx), real_inner_smul_right]
      · push Not at hx
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hx),
          gradient_cutoffRadius_eq_zero_of_norm_lt hR hx, inner_zero_right, mul_zero,
          smul_zero, inner_zero_right]
    rw [Real.norm_eq_abs, heq_int]
    exact (abs_integral_inner_le_eLpNorm_two htail_mem hphi_mem2).trans
      (mul_le_mul_of_nonneg_left hphi_toReal ENNReal.toReal_nonneg)
  have ht_lap1 :
      Tendsto (fun n : ℕ ↦ ∫ x, cutoffRadius ((n : ℝ) + 1) x * (u.laplacianFun x * Δ Φ x)) atTop
        (𝓝 (∫ x, u.laplacianFun x * Δ Φ x)) := by
    have hint_in := u.memLp_two_laplacianFun.integrable_mul hlΦ_2
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖u.laplacianFun x * Δ Φ x‖)
      (fun n ↦ ((contDiff_cutoffRadius ((n : ℝ) + 1)).continuous.aestronglyMeasurable.mul
        hint_in.aestronglyMeasurable))
      hint_in.norm (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (cutoffRadius_nonneg _ x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoffRadius_le_one _ x)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hx_le : ‖x‖ ≤ (n : ℝ) + 1 := by
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [cutoffRadius_eq_one_of_norm_le (by positivity) hx_le, one_mul]
  have ht_lap2 :
      Tendsto (fun n : ℕ ↦ ∫ x, 2 * u.laplacianFun x * ⟪∇ (cutoffRadius ((n : ℝ) + 1)) x, ∇ Φ x⟫_ℝ)
        atTop (𝓝 0) := by
    set C₂ : ℝ := 2 * Cg * (eLpNorm u.laplacianFun 2 volume).toReal *
      (eLpNorm (∇ Φ) 2 volume).toReal
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_
      (by simpa using hRn.mul_const C₂))
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hgradR_bdd : ∀ x, ‖∇ (cutoffRadius R) x‖ ≤ R⁻¹ * Cg := fun x ↦ by
      rw [gradient_cutoffRadius, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact mul_le_mul_of_nonneg_left (hCg _) (inv_nonneg.mpr hR.le)
    rw [Real.norm_eq_abs]
    calc |∫ x, 2 * u.laplacianFun x * ⟪∇ (cutoffRadius R) x, ∇ Φ x⟫_ℝ|
        ≤ ∫ x, ‖2 * u.laplacianFun x * ⟪∇ (cutoffRadius R) x, ∇ Φ x⟫_ℝ‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ x, (2 * R⁻¹ * Cg) * (‖u.laplacianFun x‖ * ‖∇ Φ x‖) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((u.memLp_two_laplacianFun.norm.integrable_mul hgΦ_2.norm).const_mul _)
            (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            Real.norm_eq_abs]
          have h1 := (abs_real_inner_le_norm (∇ (cutoffRadius R) x) (∇ Φ x)).trans
            (mul_le_mul_of_nonneg_right (hgradR_bdd x) (norm_nonneg _))
          calc 2 * |u.laplacianFun x| * |⟪∇ (cutoffRadius R) x, ∇ Φ x⟫_ℝ|
              ≤ 2 * |u.laplacianFun x| * (R⁻¹ * Cg * ‖∇ Φ x‖) := by gcongr
            _ = (2 * R⁻¹ * Cg) * (|u.laplacianFun x| * ‖∇ Φ x‖) := by ring
      _ = (2 * R⁻¹ * Cg) * ∫ x, ‖u.laplacianFun x‖ * ‖∇ Φ x‖ := integral_const_mul _ _
      _ ≤ (2 * R⁻¹ * Cg) *
            ((eLpNorm u.laplacianFun 2 volume).toReal * (eLpNorm (∇ Φ) 2 volume).toReal) :=
          mul_le_mul_of_nonneg_left
            (integral_norm_mul_le_eLpNorm_two u.memLp_two_laplacianFun hgΦ_2) (by positivity)
      _ = R⁻¹ * C₂ := by dsimp only [C₂]; ring
  have ht_lap3 :
      Tendsto (fun n : ℕ ↦ ∫ x, u.laplacianFun x * (Φ x * Δ (cutoffRadius ((n : ℝ) + 1)) x))
        atTop (𝓝 0) := by
    set C₃ : ℝ := (eLpNorm u.laplacianFun 2 volume).toReal *
      (eLpNorm Φ 6 volume * eLpNorm (Δ cutoffUnit) 3 volume).toReal
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_
      (by simpa using hRn.mul_const C₃))
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hle : eLpNorm (fun x ↦ Φ x * Δ (cutoffRadius R) x) 2 volume ≤
        ENNReal.ofReal R⁻¹ * (eLpNorm Φ 6 volume * eLpNorm (Δ cutoffUnit) 3 volume) := by
      have h1 := eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := volume)
        (φ := Φ) (f := Δ (cutoffRadius R)) (p := 6) (q := 3) (r := 2) (by norm_num)
      rw [eLpNorm_three_laplacian_cutoffRadius hR] at h1
      exact h1.trans_eq (by ring)
    have hmem2 : MemLp (fun x ↦ Φ x * Δ (cutoffRadius R) x) 2 volume :=
      memLp_iff.mpr (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top hΦ_6.eLpNorm_lt_top memLp_three_laplacian_cutoffUnit.eLpNorm_lt_top)))
    have htoReal : (eLpNorm (fun x ↦ Φ x * Δ (cutoffRadius R) x) 2 volume).toReal ≤
        R⁻¹ * (eLpNorm Φ 6 volume * eLpNorm (Δ cutoffUnit) 3 volume).toReal := by
      have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top hΦ_6.eLpNorm_lt_top.ne
          memLp_three_laplacian_cutoffUnit.eLpNorm_lt_top.ne)) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le)] at hm
    exact (abs_integral_mul_le_eLpNorm_two u.memLp_two_laplacianFun hmem2).trans
      ((mul_le_mul_of_nonneg_left htoReal ENNReal.toReal_nonneg).trans_eq (by
        dsimp only [C₃]; ring))
  have hlhs_lim :
      Tendsto (fun n : ℕ ↦ (∫ x, ⟪u.gradFun x, ∇ (φ n : ℝ³ → ℝ) x⟫_ℝ) +
        a ^ 2 * ∫ x, u.laplacianFun x * Δ (φ n : ℝ³ → ℝ) x)
        atTop (𝓝 (4 * Real.pi * ∫ x, u.contFun x * (ψ : ℝ³ → ℝ) x)) := by
    have hlim_sum :
        Tendsto (fun n : ℕ ↦
          ((∫ x, cutoffRadius ((n : ℝ) + 1) x * ⟪u.gradFun x, ∇ Φ x⟫_ℝ) +
            ∫ x, Φ x * ⟪u.gradFun x, ∇ (cutoffRadius ((n : ℝ) + 1)) x⟫_ℝ) +
          a ^ 2 * (((∫ x, cutoffRadius ((n : ℝ) + 1) x * (u.laplacianFun x * Δ Φ x)) +
            ∫ x, 2 * u.laplacianFun x * ⟪∇ (cutoffRadius ((n : ℝ) + 1)) x, ∇ Φ x⟫_ℝ) +
            ∫ x, u.laplacianFun x * (Φ x * Δ (cutoffRadius ((n : ℝ) + 1)) x)))
          atTop (𝓝 ((∫ x, ⟪u.gradFun x, ∇ Φ x⟫_ℝ) + a ^ 2 * ∫ x, u.laplacianFun x * Δ Φ x)) := by
      have hA := ht_grad1.add ht_grad2
      have hB := ((ht_lap1.add ht_lap2).add ht_lap3).const_mul (a ^ 2)
      simpa using hA.add hB
    have heq_target : (∫ x, ⟪u.gradFun x, ∇ Φ x⟫_ℝ) + a ^ 2 * ∫ x, u.laplacianFun x * Δ Φ x =
        4 * Real.pi * ∫ x, u.contFun x * (ψ : ℝ³ → ℝ) x := by
      have h1 : (∫ x, ⟪u.gradFun x, ∇ Φ x⟫_ℝ) = ∫ x, ⟪u.gradFun x, U.gradFun x⟫_ℝ :=
        integral_congr_ae ((gradFun_coulombConvTestSpaceD_ae ha ψ).symm.mono fun _ hx ↦ by
          dsimp only; rw [hx])
      have h2 : (∫ x, u.laplacianFun x * Δ Φ x) = ∫ x, u.laplacianFun x * U.laplacianFun x :=
        integral_congr_ae ((laplacianFun_coulombConvTestSpaceD_ae ha ψ).symm.mono fun _ hx ↦ by
          dsimp only; rw [hx])
      rw [h1, h2]
      exact pairing_coulombConvTestSpaceD ha u ψ
    rw [heq_target] at hlim_sum
    refine hlim_sum.congr fun n ↦ ?_
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hη_cd := contDiff_cutoffRadius R
    have hη_cs := hasCompactSupport_cutoffRadius hR
    have hgradη_cs : HasCompactSupport (∇ (cutoffRadius R)) := by
      rw [show ∇ (cutoffRadius R) = fun x ↦ R⁻¹ • ∇ cutoffUnit (R⁻¹ • x) from
        funext (gradient_cutoffRadius R)]
      exact (hasCompactSupport_gradient_cutoffUnit.comp_homeomorph
        (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne')))).comp_left (smul_zero R⁻¹)
    have h1a : Integrable (fun x ↦ cutoffRadius R x * ⟪u.gradFun x, ∇ Φ x⟫_ℝ) volume := by
      have hm : MemLp (fun x ↦ cutoffRadius R x • ∇ Φ x) 2 volume :=
        (hgΦ_2.norm.const_mul 1).mono'
          (hη_cd.continuous.aestronglyMeasurable.smul hgΦ_2.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [norm_smul, Real.norm_of_nonneg (cutoffRadius_nonneg R x), one_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (cutoffRadius_le_one R x))
      exact (integrable_inner_of_memLp_two u.memLp_two_gradFun hm).congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_smul_right])
    have h1b : Integrable (fun x ↦ Φ x * ⟪u.gradFun x, ∇ (cutoffRadius R) x⟫_ℝ) volume := by
      have hm : MemLp (fun x ↦ Φ x • ∇ (cutoffRadius R) x) 2 volume :=
        (hΦ_cont.smul (continuous_gradient_of_contDiff hη_cd)).memLp_of_hasCompactSupport
          hgradη_cs.smul_left
      exact (integrable_inner_of_memLp_two u.memLp_two_gradFun hm).congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_smul_right])
    have h2a : Integrable (fun x ↦ cutoffRadius R x * (u.laplacianFun x * Δ Φ x)) volume := by
      have hm : MemLp (fun x ↦ cutoffRadius R x * Δ Φ x) 2 volume :=
        (hlΦ_2.norm.const_mul 1).mono'
          (hη_cd.continuous.aestronglyMeasurable.mul hlΦ_2.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoffRadius_nonneg R x), one_mul,
              Real.norm_eq_abs]
            exact mul_le_of_le_one_left (abs_nonneg _) (cutoffRadius_le_one R x))
      exact (u.memLp_two_laplacianFun.integrable_mul hm).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    have h2b : Integrable (fun x ↦ 2 * u.laplacianFun x * ⟪∇ (cutoffRadius R) x, ∇ Φ x⟫_ℝ)
        volume := by
      have hm : MemLp (fun x ↦ 2 * ⟪∇ (cutoffRadius R) x, ∇ Φ x⟫_ℝ) 2 volume :=
        (hgΦ_2.norm.const_mul (2 * (R⁻¹ * Cg))).mono'
          ((continuous_const.mul ((continuous_gradient_of_contDiff hη_cd).inner
            hgΦ_cont)).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hgr : ‖∇ (cutoffRadius R) x‖ ≤ R⁻¹ * Cg := by
              rw [gradient_cutoffRadius, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
              exact mul_le_mul_of_nonneg_left (hCg _) (inv_nonneg.mpr hR.le)
            have h1 := (abs_real_inner_le_norm (∇ (cutoffRadius R) x) (∇ Φ x)).trans
              (mul_le_mul_of_nonneg_right hgr (norm_nonneg _))
            calc 2 * |⟪∇ (cutoffRadius R) x, ∇ Φ x⟫_ℝ| ≤ 2 * (R⁻¹ * Cg * ‖∇ Φ x‖) := by gcongr
              _ = 2 * (R⁻¹ * Cg) * ‖∇ Φ x‖ := by ring)
      exact (u.memLp_two_laplacianFun.integrable_mul hm).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    have h2c : Integrable (fun x ↦ u.laplacianFun x * (Φ x * Δ (cutoffRadius R) x)) volume := by
      have hm : MemLp (fun x ↦ Φ x * Δ (cutoffRadius R) x) 2 volume :=
        (hΦ_cont.mul ((hη_cd.of_le (by simp)).continuous_laplacian)).memLp_of_hasCompactSupport
          hη_cs.laplacian.mul_left
      exact u.memLp_two_laplacianFun.integrable_mul hm
    have hG_eq : (∫ x, ⟪u.gradFun x, ∇ (φ n : ℝ³ → ℝ) x⟫_ℝ) =
        (∫ x, cutoffRadius R x * ⟪u.gradFun x, ∇ Φ x⟫_ℝ) +
          ∫ x, Φ x * ⟪u.gradFun x, ∇ (cutoffRadius R) x⟫_ℝ := by
      rw [← integral_add h1a h1b]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change ⟪u.gradFun x, ∇ (fun y ↦ cutoffRadius R y * Φ y) x⟫_ℝ = _
      rw [gradient_mul_of_contDiff hη_cd hΦ_cd x, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      dsimp only [Pi.add_apply]; ring
    have hL_eq : (∫ x, u.laplacianFun x * Δ (φ n : ℝ³ → ℝ) x) =
        (∫ x, cutoffRadius R x * (u.laplacianFun x * Δ Φ x)) +
          (∫ x, 2 * u.laplacianFun x * ⟪∇ (cutoffRadius R) x, ∇ Φ x⟫_ℝ) +
          ∫ x, u.laplacianFun x * (Φ x * Δ (cutoffRadius R) x) := by
      have hadd1 := integral_add h2a h2b
      have hadd2 := integral_add (h2a.add h2b) h2c
      simp only [Pi.add_apply] at hadd1 hadd2
      rw [← hadd1, ← hadd2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change u.laplacianFun x * Δ (fun y ↦ cutoffRadius R y * Φ y) x = _
      rw [(hη_cd.contDiffAt.of_le (by simp)).laplacian_fun_mul (hΦ_cd.contDiffAt.of_le (by simp))]
      ring
    rw [hG_eq, hL_eq]
  have heq_seq : ∀ n : ℕ,
      (∫ x, ⟪u.gradFun x, ∇ (φ n : ℝ³ → ℝ) x⟫_ℝ) +
        a ^ 2 * ∫ x, u.laplacianFun x * Δ (φ n : ℝ³ → ℝ) x =
      ∫ y, (u.contFun y) ^ q * (φ n : ℝ³ → ℝ) y :=
    fun n ↦ (isDistSol_iff_grad_laplacian a q u).mp hsol (φ n)
  exact tendsto_nhds_unique (hlhs_lim.congr heq_seq) hrhs_lim

private lemma ae_eq_scaled_coulomb_of_distSol {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    u.contFun =ᵐ[volume] fun x ↦
      (4 * Real.pi)⁻¹ * ∫ y, coulombKernel a (x - y) * (u.contFun y) ^ q := by
  have hint := th2_star_2 ha hq hpos hsol
  set v : ℝ³ → ℝ := fun x ↦ ∫ y, coulombKernel a (x - y) * (u.contFun y) ^ q
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun x ↦ by
    have hg := coulomb_hasGradientAt (cStar := 1) ha (fun y ↦ Real.rpow_nonneg (hpos y).le q)
      hint x
    rw [show (fun z ↦ (1 : ℝ) * ∫ y, coulombKernel a (z - y) * (u.contFun y) ^ q) = v from
      funext fun z ↦ one_mul _] at hg
    exact hg.hasFDerivAt.continuousAt
  have huq_cont : Continuous (fun y ↦ (u.contFun y) ^ q) :=
    u.continuous_contFun.rpow_const fun y ↦ Or.inl (hpos y).ne'
  have hpair : ∀ ψ : 𝓓ℝ³,
      4 * Real.pi * ∫ x, u.contFun x * (ψ : ℝ³ → ℝ) x = ∫ x, (ψ : ℝ³ → ℝ) x * v x := by
    intro ψ
    let F_abs : ℝ³ × ℝ³ → ℝ := fun p ↦
      coulombKernel a (p.1 - p.2) * (u.contFun p.2) ^ q * |(ψ : ℝ³ → ℝ) p.1|
    have hF_abs_cont : Continuous F_abs :=
      (((continuous_coulombKernel ha).comp (continuous_fst.sub continuous_snd)).mul
        (huq_cont.comp continuous_snd)).mul (ψ.contDiff.continuous.abs.comp continuous_fst)
    have hF_abs_int : Integrable F_abs (volume.prod volume) := by
      rw [integrable_prod_iff hF_abs_cont.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun x ↦ (hint x).mul_const |(ψ : ℝ³ → ℝ) x|, ?_⟩
      have hrow_eq : (fun x ↦ ∫ y, ‖F_abs (x, y)‖) = fun x ↦ v x * |(ψ : ℝ³ → ℝ) x| := by
        ext x
        have heq : (fun y ↦ ‖F_abs (x, y)‖) =
            fun y ↦ (coulombKernel a (x - y) * (u.contFun y) ^ q) * |(ψ : ℝ³ → ℝ) x| := by
          ext y
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (coulombKernel_nonneg ha.le _)
            (Real.rpow_nonneg (hpos y).le q)) (abs_nonneg _))]
        rw [heq, integral_mul_const]
      rw [hrow_eq]
      exact (hv_cont.mul ψ.contDiff.continuous.abs).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.abs.mul_left
    let F : ℝ³ → ℝ³ → ℝ := fun x y ↦
      coulombKernel a (x - y) * (u.contFun y) ^ q * (ψ : ℝ³ → ℝ) x
    have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
      have hF_cont : Continuous (Function.uncurry F) :=
        (((continuous_coulombKernel ha).comp (continuous_fst.sub continuous_snd)).mul
          (huq_cont.comp continuous_snd)).mul (ψ.contDiff.continuous.comp continuous_fst)
      refine hF_abs_int.mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry, F, F_abs]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (coulombKernel_nonneg ha.le _),
        abs_of_nonneg (Real.rpow_nonneg (hpos p.2).le q)]
    have hint_uq : Integrable (fun y ↦ (u.contFun y) ^ q * coulombConvTest a ψ y) volume := by
      refine hF_abs_int.integral_prod_right.mono'
        (huq_cont.mul (coulombConvTest_contDiff ha ψ).continuous).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hpos y).le q),
        coulombConvTest_def]
      calc (u.contFun y) ^ q * |∫ x, coulombKernel a (y - x) * (ψ : ℝ³ → ℝ) x|
          ≤ (u.contFun y) ^ q * ∫ x, ‖coulombKernel a (y - x) * (ψ : ℝ³ → ℝ) x‖ :=
            mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _))
              (Real.rpow_nonneg (hpos y).le q)
        _ = ∫ x, (u.contFun y) ^ q * ‖coulombKernel a (y - x) * (ψ : ℝ³ → ℝ) x‖ :=
            (integral_const_mul _ _).symm
        _ = ∫ x, F_abs (x, y) := integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only [F_abs]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coulombKernel_nonneg ha.le _),
              coulombKernel_sub_comm a y x]
            ring)
    have hfub : (∫ y, (u.contFun y) ^ q * coulombConvTest a ψ y) =
        ∫ x, (ψ : ℝ³ → ℝ) x * v x := by
      have hswap := integral_integral_swap hF_int
      have hL : (∫ x, ∫ y, F x y) = ∫ x, (ψ : ℝ³ → ℝ) x * v x :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only [v, F]
          rw [integral_mul_const, mul_comm])
      have hR : (∫ y, ∫ x, F x y) = ∫ y, (u.contFun y) ^ q * coulombConvTest a ψ y :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only [F]
          rw [coulombConvTest_def, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only; rw [coulombKernel_sub_comm a x y]; ring))
      rw [← hR, ← hL, hswap]
    exact (distSol_pairing_coulombConvTest ha hpos hsol ψ hint_uq).trans hfub
  set h : ℝ³ → ℝ := fun x ↦ u.contFun x - (4 * Real.pi)⁻¹ * v x
  have hh_cont : Continuous h := u.continuous_contFun.sub (hv_cont.const_mul _)
  have hh_pair_zero : ∀ ψ : 𝓓ℝ³, ∫ x, (ψ : ℝ³ → ℝ) x * h x = 0 := by
    intro ψ
    have h1 : Integrable (fun x ↦ (ψ : ℝ³ → ℝ) x * u.contFun x) volume :=
      (ψ.contDiff.continuous.mul u.continuous_contFun).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right
    have h2 : Integrable (fun x ↦ (ψ : ℝ³ → ℝ) x * ((4 * Real.pi)⁻¹ * v x)) volume :=
      (ψ.contDiff.continuous.mul (hv_cont.const_mul _)).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right
    rw [show (fun x ↦ (ψ : ℝ³ → ℝ) x * h x) =
        fun x ↦ (ψ : ℝ³ → ℝ) x * u.contFun x - (ψ : ℝ³ → ℝ) x * ((4 * Real.pi)⁻¹ * v x) by
      ext x; dsimp only [h]; ring, integral_sub h1 h2,
      show (∫ x, (ψ : ℝ³ → ℝ) x * ((4 * Real.pi)⁻¹ * v x)) =
        (4 * Real.pi)⁻¹ * ∫ x, (ψ : ℝ³ → ℝ) x * v x by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
      show (∫ x, (ψ : ℝ³ → ℝ) x * u.contFun x) = ∫ x, u.contFun x * (ψ : ℝ³ → ℝ) x from
        integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _),
      ← hpair ψ, sub_eq_zero]
    field_simp [Real.pi_ne_zero]
  let e : (⊤ : Opens (ℝ³)) ≃ᵐ ℝ³ := (Homeomorph.Set.univ (ℝ³)).toMeasurableEquiv
  set ρ : Measure (⊤ : Opens (ℝ³)) := Measure.map e.symm volume
  have hmp : MeasurePreserving e ρ volume := ⟨e.measurable, by
    rw [Measure.map_map e.measurable e.symm.measurable, MeasurableEquiv.self_comp_symm,
      Measure.map_id]⟩
  have hloc_top : ∀ {f : ℝ³ → ℝ}, Continuous f →
      LocallyIntegrable (fun x : (⊤ : Opens (ℝ³)) ↦ f (e x)) ρ := by
    intro f hf
    let _ : LocallyCompactSpace (⊤ : Opens (ℝ³)) := (⊤ : Opens (ℝ³)).isOpen.locallyCompactSpace
    rw [locallyIntegrable_iff]; intro K hK; rw [← Set.preimage_image_eq K e.injective]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (hf.locallyIntegrable.integrableOn_isCompact (hK.image continuous_subtype_val))
  have hh_nonneg : ∀ᵐ x ∂volume, 0 ≤ h x := by
    have hm : MeasurableSet {y : ℝ³ | 0 ≤ h y} :=
      measurableSet_Ici.preimage hh_cont.measurable
    rw [← hmp.map_eq]
    refine (ae_map_iff e.measurable.aemeasurable hm).mpr ?_
    exact TauCeti.ae_nonneg_of_forall_integral_mul_nonneg (hloc_top hh_cont) fun ψ _ ↦ by
      change 0 ≤ ∫ x : (⊤ : Opens (ℝ³)), (ψ : ℝ³ → ℝ) (e x) * h (e x) ∂ρ
      rw [hmp.integral_comp e.measurableEmbedding (fun y ↦ (ψ : ℝ³ → ℝ) y * h y), hh_pair_zero ψ]
  have hh_nonpos : ∀ᵐ x ∂volume, 0 ≤ -h x := by
    have hm : MeasurableSet {y : ℝ³ | 0 ≤ -h y} :=
      measurableSet_Ici.preimage hh_cont.neg.measurable
    rw [← hmp.map_eq]
    refine (ae_map_iff e.measurable.aemeasurable hm).mpr ?_
    exact TauCeti.ae_nonneg_of_forall_integral_mul_nonneg (hloc_top hh_cont.neg) fun ψ _ ↦ by
      change 0 ≤ ∫ x : (⊤ : Opens (ℝ³)), (ψ : ℝ³ → ℝ) (e x) * (-h (e x)) ∂ρ
      rw [hmp.integral_comp e.measurableEmbedding (fun y ↦ (ψ : ℝ³ → ℝ) y * (-h y)),
        show (fun y ↦ (ψ : ℝ³ → ℝ) y * (-h y)) = fun y ↦ -((ψ : ℝ³ → ℝ) y * h y) by
          ext y; ring,
        integral_neg, hh_pair_zero ψ, neg_zero]
  filter_upwards [hh_nonneg, hh_nonpos] with x h1 h2
  have hx0 : h x = 0 := le_antisymm (by linarith) h1
  dsimp only [h] at hx0
  linarith

/-- Every positive distribution solution $u \in \mathcal{D}$ is an almost-everywhere
$(4\pi)^{-1}$-scaled integral solution. -/
theorem th2_star_1_sharp {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    IsScaledIntegralSolAE a (4 * Real.pi)⁻¹ q u.contFun :=
  IsScaledIntegralSolAE.mk' u.continuous_contFun.aestronglyMeasurable
    (ae_of_all _ hpos) (ae_of_all _ (th2_star_2 ha hq hpos hsol))
    (ae_eq_scaled_coulomb_of_distSol ha hq hpos hsol)

/-- Every positive distribution solution $u \in \mathcal{D}$ satisfies the $(4\pi)^{-1}$-scaled
Coulomb integral equation pointwise everywhere on $\mathbb{R}^3$. -/
theorem th2_star_1_pointwise_sharp {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    ∀ x, u.contFun x = (4 * Real.pi)⁻¹ * ∫ y, coulombKernel a (x - y) * (u.contFun y) ^ q := by
  have hint := th2_star_2 ha hq hpos hsol
  have hv_cont : Continuous (fun x ↦
      (4 * Real.pi)⁻¹ * ∫ y, coulombKernel a (x - y) * (u.contFun y) ^ q) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (coulomb_hasGradientAt (cStar := (4 * Real.pi)⁻¹) ha
        (fun y ↦ Real.rpow_nonneg (hpos y).le q) hint x).hasFDerivAt.continuousAt
  exact funext_iff.mp ((u.continuous_contFun.ae_eq_iff_eq volume hv_cont).mp
    (ae_eq_scaled_coulomb_of_distSol ha hq hpos hsol))

end Representation

/-! ### Liouville Theorem and $L^{3(q-1)/2}$ Integrability -/

section LiouvilleAndIntegrability

/-- Every positive distribution solution $u \in \mathcal{D}$ forces $q > 5$. -/
theorem th2_star_3 {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    5 < q :=
  th1_ii_scaled ha (by positivity : 0 < (4 * Real.pi)⁻¹) hq
    u.continuous_contFun.aestronglyMeasurable hpos (th2_star_2 ha hq hpos hsol)
    (th2_star_1_pointwise_sharp ha hq hpos hsol) (th8_1_memLp ha hq hpos hsol)

/-- Combined Liouville theorem for the PDE on $\mathcal{D}$: positive distribution
supersolutions force $q > 3$, while positive distribution solutions force $q > 5$. -/
theorem th_star_1 {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (∀ u : SpaceD, (∀ x, 0 < u.contFun x) → IsDistSuperSol a q u → 3 < q) ∧
      (∀ u : SpaceD, (∀ x, 0 < u.contFun x) → IsDistSol a q u → 5 < q) :=
  ⟨fun _ hpos hsuper ↦ th_star_1_i ha hq hpos hsuper,
    fun _ hpos hsol ↦ th2_star_3 ha hq hpos hsol⟩

/-- Every positive distribution solution $u \in \mathcal{D}$ belongs to
$L^{3(q-1)/2}(\mathbb{R}^3)$. -/
theorem th8_2 {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    MemLp u.contFun (ENNReal.ofReal (3 * (q - 1) / 2)) volume := by
  have hq5 : 5 < q := th2_star_3 ha hq hpos hsol
  have hp6 : (6 : ℝ≥0∞) ≤ ENNReal.ofReal (3 * (q - 1) / 2) := by
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact u.memLp_contFun_of_six_le hp6

/-- First direction of the sharp equivalence theorem: any positive distribution solution
$u \in \mathcal{D}$ lies in $L^{3(q-1)/2}(\mathbb{R}^3)$ and satisfies the
$(4\pi)^{-1}$-scaled Coulomb integral equation almost everywhere. -/
theorem rem2_3_sharp {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    MemLp u.contFun (ENNReal.ofReal (3 * (q - 1) / 2)) volume ∧
      IsScaledIntegralSolAE a (4 * Real.pi)⁻¹ q u.contFun :=
  ⟨th8_2 ha hq hpos hsol, th2_star_1_sharp ha hq hpos hsol⟩

end LiouvilleAndIntegrability

/-! ### Sobolev Embedding and Non-Attainment at $q = 5$ -/

section SobolevNonAttainment

/-- Sobolev-type embedding inequality `\eqref{zhao}` on $\mathcal{D}$ for all $q \ge 5$:
$\|u\|_{L^{q+1}(\mathbb{R}^3)} \le C (\|\nabla u\|_{L^2(\mathbb{R}^3)} +
a \|\Delta u\|_{L^2(\mathbb{R}^3)})$. -/
theorem zhao_sobolev_ineq {a q : ℝ} (ha : 0 < a) (hq : 5 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SpaceD,
      (eLpNorm u.contFun (ENNReal.ofReal (q + 1)) volume).toReal ≤
        C * (‖u.d12‖ + a * ‖u.laplacian‖) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := SpaceD.exists_eLpNorm_contFun_le_of_six_le ha
  refine ⟨(C₀ : ℝ), hC₀_pos, fun u ↦ ?_⟩
  have hp6 : (6 : ℝ≥0∞) ≤ ENNReal.ofReal (q + 1) := by
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hle := hC₀ u hp6
  have hne_top : (C₀ : ℝ≥0∞) * ENNReal.ofReal (‖u.d12‖ + a * ‖u.laplacian‖) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono hne_top hle
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖u.d12‖ + a * ‖u.laplacian‖)] at h

/-- Variant of the Sobolev-type embedding `\eqref{zhao}` on $\mathcal{D}$ for all $q \ge 5$ in
terms of the Hilbert norm $\|u\|_{\mathcal{D}}$:
$\|u\|_{L^{q+1}(\mathbb{R}^3)} \le C \|u\|_{\mathcal{D}}$. -/
theorem zhao_sobolev_ineq_normD {a q : ℝ} (ha : 0 < a) (hq : 5 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SpaceD,
      (eLpNorm u.contFun (ENNReal.ofReal (q + 1)) volume).toReal ≤ C * SpaceD.normD a u := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := zhao_sobolev_ineq ha hq
  refine ⟨C₀ * √2, mul_pos hC₀_pos (Real.sqrt_pos.mpr two_pos), fun u ↦ ?_⟩
  have hsum_le : ‖u.d12‖ + a * ‖u.laplacian‖ ≤ √2 * SpaceD.normD a u := by
    refine le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (SpaceD.normD_nonneg a u)) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), SpaceD.normD_sq]
    have hsq : 0 ≤ (‖u.d12‖ - a * ‖u.laplacian‖) ^ 2 := sq_nonneg _
    nlinarith
  calc (eLpNorm u.contFun (ENNReal.ofReal (q + 1)) volume).toReal
      ≤ C₀ * (‖u.d12‖ + a * ‖u.laplacian‖) := hC₀ u
    _ ≤ C₀ * (√2 * SpaceD.normD a u) := mul_le_mul_of_nonneg_left hsum_le hC₀_pos.le
    _ = C₀ * √2 * SpaceD.normD a u := by ring

private lemma laplacian_ne_zero_of_ne_zero {u : SpaceD} (hu : u ≠ 0) : u.laplacian ≠ 0 := by
  intro hlap
  have hinner : ∀ φ : 𝓓ℝ³, ⟪TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ, u.d12⟫_ℝ = 0 := by
    intro φ
    have h1 := u.integral_laplacian_mul_sobolevFun_eq_neg_grad φ
    have h2 := u.integral_laplacian_mul_sobolevFun_eq_laplacian φ
    have hl0 : (u.laplacianFun : ℝ³ → ℝ) =ᵐ[volume] 0 := by
      rw [SpaceD.laplacianFun_def, hlap]
      exact Lp.coeFn_zero ℝ 2 volume
    have hI0 : ∫ x, (φ : ℝ³ → ℝ) x * u.laplacianFun x = 0 := by
      rw [← integral_zero (ℝ³) ℝ]
      refine integral_congr_ae (hl0.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, Pi.zero_apply, mul_zero]
    have hgrad0 : ∫ x, ⟪∇ (φ : ℝ³ → ℝ) x, u.gradFun x⟫_ℝ = 0 := by linarith
    have hinner_eq : ⟪TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ, u.d12⟫_ℝ =
        ∫ x, ⟪(TauCeti.D1p0.ofTestFunctionₗ volume (⊤ : Opens ℝ³) 2 φ :
          Lp (ℝ³) 2 (volume.restrict ((⊤ : Opens ℝ³) : Set ℝ³))) x,
          (u.d12 : Lp (ℝ³) 2 (volume.restrict ((⊤ : Opens ℝ³) : Set ℝ³))) x⟫_ℝ := by
      rw [TauCeti.D1p0.inner_def]
      exact setIntegral_univ (μ := volume)
    have hφ_ae : ∀ᵐ x ∂volume, (TauCeti.D1p0.ofTestFunctionₗ volume (⊤ : Opens ℝ³) 2 φ :
        Lp (ℝ³) 2 (volume.restrict ((⊤ : Opens ℝ³) : Set ℝ³))) x = ∇ (φ : ℝ³ → ℝ) x := by
      rw [TauCeti.D1p0.coe_ofTestFunctionₗ]
      have h := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 φ
      simpa [Opens.coe_top] using h
    have hcongr : (∫ x, ⟪(TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ :
        Lp (ℝ³) 2 (volume.restrict ((⊤ : Opens ℝ³) : Set ℝ³))) x,
        (u.d12 : Lp (ℝ³) 2 (volume.restrict ((⊤ : Opens ℝ³) : Set ℝ³))) x⟫_ℝ) =
        ∫ x, ⟪∇ (φ : ℝ³ → ℝ) x, u.gradFun x⟫_ℝ := by
      refine integral_congr_ae (hφ_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, SpaceD.gradFun_def]
    rw [hinner_eq, hcongr, hgrad0]
  have hd_self : ⟪u.d12, u.d12⟫_ℝ = 0 :=
    (TauCeti.D1p0.denseRange_ofTestFunctionₗ).induction_on (p := fun w ↦ ⟪w, u.d12⟫_ℝ = 0)
      u.d12 (isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const) hinner
  have hd0 : u.d12 = 0 := inner_self_eq_zero.mp hd_self
  exact hu (SpaceD.ext hd0 hlap)

private lemma eLpNorm_six_contFun_pos_of_ne_zero {u : SpaceD} (hu : u ≠ 0) :
    0 < (eLpNorm u.contFun (ENNReal.ofReal 6) volume).toReal := by
  have hmem := u.memLp_six_contFun
  have hlt : eLpNorm u.contFun (ENNReal.ofReal 6) volume ≠ ⊤ := by
    rw [show ENNReal.ofReal 6 = (6 : ℝ≥0∞) by norm_num]
    exact hmem.eLpNorm_lt_top.ne
  refine ENNReal.toReal_pos (fun h0 ↦ ?_) hlt
  rw [show ENNReal.ofReal 6 = (6 : ℝ≥0∞) by norm_num] at h0
  have hae0 : u.contFun =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num : (6 : ℝ≥0∞) ≠ 0)).mp h0
  have hsob0 : u.sobolevFun =ᵐ[volume] 0 := u.contFun_ae_eq_sobolevFun.symm.trans hae0
  have hL0 : sobolev6L u.d12 = 0 := by
    refine Lp.ext ?_
    have h1 : (sobolev6L u.d12 : ℝ³ → ℝ) =ᵐ[volume] 0 := by
      rw [← SpaceD.sobolevFun_def]
      exact hsob0
    have h2 : (0 : Lp ℝ 6 (volume.restrict ((⊤ : Opens ℝ³) : Set ℝ³))) =ᵐ[volume] 0 := by
      have h := Lp.coeFn_zero ℝ 6 (volume.restrict ((⊤ : Opens ℝ³) : Set ℝ³))
      simpa [Opens.coe_top] using h
    simpa [Opens.coe_top] using h1.trans h2.symm
  have hd0 : u.d12 = 0 := by
    rw [sobolev6L_def] at hL0
    have hinj := TauCeti.D1p0.sobolevEmbeddingL_injective
      (mu := volume) (Omega := (⊤ : Opens ℝ³)) (p := 2) (pstar := 6)
      ENNReal.ofNat_ne_top hexp32
    exact hinj (hL0.trans (map_zero _).symm)
  have hpair0 : ∀ φ : 𝓓ℝ³, ∫ x, (φ : ℝ³ → ℝ) x * u.laplacianFun x = 0 := by
    intro φ
    rw [← u.integral_laplacian_mul_sobolevFun_eq_laplacian φ, ← integral_zero (ℝ³) ℝ]
    refine integral_congr_ae (hsob0.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, Pi.zero_apply, mul_zero]
  let e : (⊤ : Opens (ℝ³)) ≃ᵐ ℝ³ := (Homeomorph.Set.univ (ℝ³)).toMeasurableEquiv
  set ρ : Measure (⊤ : Opens (ℝ³)) := Measure.map e.symm volume
  have hmp : MeasurePreserving e ρ volume := ⟨e.measurable, by
    rw [Measure.map_map e.measurable e.symm.measurable, MeasurableEquiv.self_comp_symm,
      Measure.map_id]⟩
  have hloc_top : ∀ {f : ℝ³ → ℝ}, LocallyIntegrable f volume →
      LocallyIntegrable (fun x : (⊤ : Opens (ℝ³)) ↦ f (e x)) ρ := by
    intro f hf
    let _ : LocallyCompactSpace (⊤ : Opens (ℝ³)) := (⊤ : Opens (ℝ³)).isOpen.locallyCompactSpace
    rw [locallyIntegrable_iff]; intro K hK; rw [← Set.preimage_image_eq K e.injective]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (hf.integrableOn_isCompact (hK.image continuous_subtype_val))
  have hloc_lap : LocallyIntegrable u.laplacianFun volume :=
    u.memLp_two_laplacianFun.locallyIntegrable (by norm_num)
  have hlap_nonneg : ∀ᵐ x ∂volume, 0 ≤ u.laplacianFun x := by
    have hm : MeasurableSet {y : ℝ³ | 0 ≤ u.laplacianFun y} := by
      rw [SpaceD.laplacianFun_def]
      exact measurableSet_Ici.preimage (Lp.stronglyMeasurable u.laplacian).measurable
    rw [← hmp.map_eq]
    refine (ae_map_iff e.measurable.aemeasurable hm).mpr ?_
    exact TauCeti.ae_nonneg_of_forall_integral_mul_nonneg (hloc_top hloc_lap) fun ψ _ ↦ by
      change 0 ≤ ∫ x : (⊤ : Opens (ℝ³)), (ψ : ℝ³ → ℝ) (e x) * u.laplacianFun (e x) ∂ρ
      rw [hmp.integral_comp e.measurableEmbedding
        (fun y ↦ (ψ : ℝ³ → ℝ) y * u.laplacianFun y), hpair0 ψ]
  have hlap_nonpos : ∀ᵐ x ∂volume, 0 ≤ -u.laplacianFun x := by
    have hm : MeasurableSet {y : ℝ³ | 0 ≤ -u.laplacianFun y} := by
      rw [SpaceD.laplacianFun_def]
      exact measurableSet_Ici.preimage (Lp.stronglyMeasurable u.laplacian).measurable.neg
    rw [← hmp.map_eq]
    refine (ae_map_iff e.measurable.aemeasurable hm).mpr ?_
    exact TauCeti.ae_nonneg_of_forall_integral_mul_nonneg (hloc_top hloc_lap.neg) fun ψ _ ↦ by
      change 0 ≤ ∫ x : (⊤ : Opens (ℝ³)), (ψ : ℝ³ → ℝ) (e x) * (-u.laplacianFun (e x)) ∂ρ
      rw [hmp.integral_comp e.measurableEmbedding
        (fun y ↦ (ψ : ℝ³ → ℝ) y * (-u.laplacianFun y)),
        show (fun y ↦ (ψ : ℝ³ → ℝ) y * (-u.laplacianFun y)) =
          fun y ↦ -((ψ : ℝ³ → ℝ) y * u.laplacianFun y) by ext y; ring,
        integral_neg, hpair0 ψ, neg_zero]
  have hlap_ae : u.laplacianFun =ᵐ[volume] 0 := by
    filter_upwards [hlap_nonneg, hlap_nonpos] with x h1 h2
    have h2' : u.laplacianFun x ≤ 0 := neg_nonneg.mp h2
    exact le_antisymm h2' h1
  have hlap0 : u.laplacian = 0 := by
    refine Lp.ext ?_
    rw [← SpaceD.laplacianFun_def]
    exact hlap_ae.trans (Lp.coeFn_zero ℝ 2 volume).symm
  exact hu (SpaceD.ext hd0 hlap0)

private def dilateHalf (φ : 𝓓ℝ³) : 𝓓ℝ³ :=
  ⟨fun x ↦ (φ : ℝ³ → ℝ) ((1 / 2 : ℝ) • x),
    φ.contDiff.comp ((contDiff_const (c := (1 / 2 : ℝ))).smul contDiff_id),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.smul (Units.mk0 (1 / 2 : ℝ) (by norm_num))),
    fun _ _ ↦ trivial⟩

private lemma eLpNorm_comp_half_smul {F : Type*} [NormedAddCommGroup F] {g : ℝ³ → F}
    (hg : AEStronglyMeasurable g volume)
    (hg_comp : AEStronglyMeasurable (fun x ↦ g ((1 / 2 : ℝ) • x)) volume)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    (eLpNorm (fun x ↦ g ((1 / 2 : ℝ) • x)) p volume).toReal =
      (8 : ℝ) ^ (1 / p.toReal) * (eLpNorm g p volume).toReal := by
  have h1 : eLpNorm (fun x ↦ g ((1 / 2 : ℝ) • x)) p volume =
      ENNReal.ofReal 8 ^ (1 / p.toReal) * eLpNorm g p volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg_comp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg]
    have hlin := Measure.lintegral_comp_smul
      (fun x : ℝ³ ↦ ‖g x‖ₑ ^ p.toReal) (by norm_num : (1 / 2 : ℝ) ≠ 0) (μ := volume)
    simp only [finrank_euclideanSpace_fin] at hlin
    have h8 : |(((1 / 2 : ℝ) ^ 3)⁻¹)| = (8 : ℝ) := by norm_num
    rw [h8] at hlin
    rw [hlin, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [h1, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by norm_num)]

private lemma eLpNorm_six_ofTestFunction_dilateHalf (φ : 𝓓ℝ³) :
    (eLpNorm (SpaceD.ofTestFunction (dilateHalf φ)).contFun (ENNReal.ofReal 6) volume).toReal =
      √2 * (eLpNorm (φ : ℝ³ → ℝ) (ENNReal.ofReal 6) volume).toReal := by
  have hfun : (dilateHalf φ : ℝ³ → ℝ) = fun x ↦ (φ : ℝ³ → ℝ) ((1 / 2 : ℝ) • x) := rfl
  have hcongr : (SpaceD.ofTestFunction (dilateHalf φ)).contFun =
      fun x ↦ (φ : ℝ³ → ℝ) ((1 / 2 : ℝ) • x) := by
    ext x
    rw [SpaceD.contFun_ofTestFunction (dilateHalf φ) x, hfun]
  rw [hcongr]
  have hc_smul : Continuous (fun x : ℝ³ ↦ (1 / 2 : ℝ) • x) := by fun_prop
  have hcomp := eLpNorm_comp_half_smul (g := (φ : ℝ³ → ℝ))
    φ.contDiff.continuous.aestronglyMeasurable
    (φ.contDiff.continuous.comp hc_smul).aestronglyMeasurable
    (p := ENNReal.ofReal 6) (by simp) ENNReal.ofReal_ne_top
  rw [hcomp, ENNReal.toReal_ofReal (by norm_num)]
  congr 1
  rw [Real.sqrt_eq_rpow]
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h8, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma norm_d12_ofTestFunction (ψ : 𝓓ℝ³) :
    ‖(SpaceD.ofTestFunction ψ).d12‖ =
      (eLpNorm (∇ (ψ : ℝ³ → ℝ)) 2 volume).toReal := by
  have h1 : ‖(SpaceD.ofTestFunction ψ).d12‖ =
      ‖((SpaceD.ofTestFunction ψ).d12 :
        Lp (ℝ³) 2 (volume.restrict ((⊤ : Opens ℝ³) : Set ℝ³)))‖ :=
    (Submodule.norm_coe _).symm
  rw [h1, Lp.norm_def]
  congr 1
  have h2 : (((SpaceD.ofTestFunction ψ).d12 :
      Lp (ℝ³) 2 (volume.restrict ((⊤ : Opens ℝ³) : Set ℝ³))) : ℝ³ → ℝ³) =ᵐ[volume]
      ∇ (ψ : ℝ³ → ℝ) := by
    rw [← SpaceD.gradFun_def]
    exact SpaceD.gradFun_ofTestFunction_ae ψ
  have hres : volume.restrict ((⊤ : Opens ℝ³) : Set ℝ³) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  exact (congrArg (fun μ ↦ eLpNorm (((SpaceD.ofTestFunction ψ).d12 :
      Lp (ℝ³) 2 (volume.restrict ((⊤ : Opens ℝ³) : Set ℝ³))) : ℝ³ → ℝ³) 2 μ) hres).trans
    (eLpNorm_congr_ae h2)

private lemma norm_d12_ofTestFunction_dilateHalf (φ : 𝓓ℝ³) :
    ‖(SpaceD.ofTestFunction (dilateHalf φ)).d12‖ =
      √2 * ‖(SpaceD.ofTestFunction φ).d12‖ := by
  rw [norm_d12_ofTestFunction, norm_d12_ofTestFunction]
  have hfun : (dilateHalf φ : ℝ³ → ℝ) = fun x ↦ (φ : ℝ³ → ℝ) ((1 / 2 : ℝ) • x) := rfl
  have hgrad_eq : ∇ (dilateHalf φ : ℝ³ → ℝ) =
      (1 / 2 : ℝ) • fun x ↦ ∇ (φ : ℝ³ → ℝ) ((1 / 2 : ℝ) • x) := by
    funext x
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [Pi.smul_apply, real_inner_smul_left, inner_gradient_left, inner_gradient_left, hfun,
      fderiv_comp_smul (1 / 2 : ℝ), smul_apply, smul_eq_mul]
  have hcont_grad : Continuous (∇ (φ : ℝ³ → ℝ)) :=
    continuous_gradient_of_contDiff φ.contDiff
  have hc_smul : Continuous (fun x : ℝ³ ↦ (1 / 2 : ℝ) • x) := by fun_prop
  have hcomp := eLpNorm_comp_half_smul (g := ∇ (φ : ℝ³ → ℝ))
    hcont_grad.aestronglyMeasurable
    (hcont_grad.comp hc_smul).aestronglyMeasurable
    (p := 2) two_ne_zero ENNReal.ofNat_ne_top
  rw [hgrad_eq, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ENNReal.toReal_ofReal (by norm_num), hcomp]
  simp only [ENNReal.toReal_ofNat]
  have h8 : (8 : ℝ) ^ (1 / (2 : ℝ)) = 2 * √2 := by
    rw [← Real.sqrt_eq_rpow, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  rw [h8]
  ring

private lemma norm_laplacian_ofTestFunction (ψ : 𝓓ℝ³) :
    ‖(SpaceD.ofTestFunction ψ).laplacian‖ =
      (eLpNorm (Δ (ψ : ℝ³ → ℝ)) 2 volume).toReal := by
  rw [Lp.norm_def]
  congr 1
  rw [← SpaceD.laplacianFun_def]
  exact eLpNorm_congr_ae (SpaceD.laplacianFun_ofTestFunction_ae ψ)

private lemma norm_laplacian_ofTestFunction_dilateHalf (φ : 𝓓ℝ³) :
    ‖(SpaceD.ofTestFunction (dilateHalf φ)).laplacian‖ =
      (√2)⁻¹ * ‖(SpaceD.ofTestFunction φ).laplacian‖ := by
  rw [norm_laplacian_ofTestFunction, norm_laplacian_ofTestFunction]
  have hfun : (dilateHalf φ : ℝ³ → ℝ) = fun x ↦ (φ : ℝ³ → ℝ) ((1 / 2 : ℝ) • x) := rfl
  have hlap_eq : Δ (dilateHalf φ : ℝ³ → ℝ) =
      (1 / 4 : ℝ) • fun x ↦ Δ (φ : ℝ³ → ℝ) ((1 / 2 : ℝ) • x) := by
    rw [hfun, TauCeti.laplacian_comp_smul_right (1 / 2 : ℝ) (φ : ℝ³ → ℝ)]
    ext x
    norm_num [smul_eq_mul]
  have hcont_lap : Continuous (Δ (φ : ℝ³ → ℝ)) :=
    (φ.contDiff.of_le (by simp)).continuous_laplacian
  have hc_smul : Continuous (fun x : ℝ³ ↦ (1 / 2 : ℝ) • x) := by fun_prop
  have hcomp := eLpNorm_comp_half_smul (g := Δ (φ : ℝ³ → ℝ))
    hcont_lap.aestronglyMeasurable
    (hcont_lap.comp hc_smul).aestronglyMeasurable
    (p := 2) two_ne_zero ENNReal.ofNat_ne_top
  rw [hlap_eq, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ENNReal.toReal_ofReal (by norm_num), hcomp]
  simp only [ENNReal.toReal_ofNat]
  have h8 : (8 : ℝ) ^ (1 / (2 : ℝ)) = 2 * √2 := by
    rw [← Real.sqrt_eq_rpow, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  rw [h8]
  have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hsq2]
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma tendsto_eLpNorm_six_seq {u : SpaceD} {φ : ℕ → 𝓓ℝ³}
    (hL6 : Tendsto (fun n ↦ eLpNorm ((φ n : ℝ³ → ℝ) - u.sobolevFun) 6 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (φ n : ℝ³ → ℝ) (ENNReal.ofReal 6) volume).toReal) atTop
      (𝓝 (eLpNorm u.contFun (ENNReal.ofReal 6) volume).toReal) := by
  have heq_u : eLpNorm u.contFun (ENNReal.ofReal 6) volume = eLpNorm u.sobolevFun 6 volume := by
    rw [show ENNReal.ofReal 6 = (6 : ℝ≥0∞) by norm_num]
    exact eLpNorm_congr_ae u.contFun_ae_eq_sobolevFun
  rw [heq_u, show ENNReal.ofReal 6 = (6 : ℝ≥0∞) by norm_num]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (g := fun n ↦ (eLpNorm ((φ n : ℝ³ → ℝ) - u.sobolevFun) 6 volume).toReal)
      (fun _ ↦ norm_nonneg _) ?_ ?_)
  · intro n
    have hmem_φ : MemLp (φ n : ℝ³ → ℝ) 6 volume :=
      (φ n).contDiff.continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport
    have hmem_u : MemLp u.sobolevFun 6 volume := u.memLp_six_sobolevFun
    have hmem_diff : MemLp ((φ n : ℝ³ → ℝ) - u.sobolevFun) 6 volume := hmem_φ.sub hmem_u
    have h1 : eLpNorm (φ n : ℝ³ → ℝ) 6 volume ≤
        eLpNorm ((φ n : ℝ³ → ℝ) - u.sobolevFun) 6 volume + eLpNorm u.sobolevFun 6 volume := by
      simpa [sub_add_cancel] using
        eLpNorm_add_le (f := (φ n : ℝ³ → ℝ) - u.sobolevFun) (g := u.sobolevFun) (μ := volume)
          (by norm_num : (1 : ℝ≥0∞) ≤ 6)
    have h2 : eLpNorm u.sobolevFun 6 volume ≤
        eLpNorm ((φ n : ℝ³ → ℝ) - u.sobolevFun) 6 volume + eLpNorm (φ n : ℝ³ → ℝ) 6 volume := by
      have hsub := eLpNorm_add_le (f := u.sobolevFun - (φ n : ℝ³ → ℝ))
        (g := (φ n : ℝ³ → ℝ)) (μ := volume) (by norm_num : (1 : ℝ≥0∞) ≤ 6)
      have heq_neg : eLpNorm (u.sobolevFun - (φ n : ℝ³ → ℝ)) 6 volume =
          eLpNorm ((φ n : ℝ³ → ℝ) - u.sobolevFun) 6 volume := by
        rw [show u.sobolevFun - (φ n : ℝ³ → ℝ) = -((φ n : ℝ³ → ℝ) - u.sobolevFun) by
          ext x; simp, eLpNorm_neg]
      simpa [sub_add_cancel, heq_neg] using hsub
    have h1r := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hmem_diff.eLpNorm_lt_top.ne, hmem_u.eLpNorm_lt_top.ne⟩) h1
    have h2r := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hmem_diff.eLpNorm_lt_top.ne, hmem_φ.eLpNorm_lt_top.ne⟩) h2
    rw [ENNReal.toReal_add hmem_diff.eLpNorm_lt_top.ne hmem_u.eLpNorm_lt_top.ne] at h1r
    rw [ENNReal.toReal_add hmem_diff.eLpNorm_lt_top.ne hmem_φ.eLpNorm_lt_top.ne] at h2r
    rw [Real.norm_eq_abs]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · simpa [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL6

private lemma tendsto_norm_d12_seq {u : SpaceD} {φ : ℕ → 𝓓ℝ³}
    (hnormD : Tendsto (fun n ↦ SpaceD.normD 1 (SpaceD.ofTestFunction (φ n) - u)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(SpaceD.ofTestFunction (φ n)).d12‖) atTop (𝓝 ‖u.d12‖) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hnormD)
  intro n
  rw [Real.norm_eq_abs]
  calc |‖(SpaceD.ofTestFunction (φ n)).d12‖ - ‖u.d12‖|
      ≤ ‖(SpaceD.ofTestFunction (φ n)).d12 - u.d12‖ := abs_norm_sub_norm_le _ _
    _ = ‖(SpaceD.ofTestFunction (φ n) - u).d12‖ := by rw [SpaceD.sub_d12]
    _ ≤ SpaceD.normD 1 (SpaceD.ofTestFunction (φ n) - u) := SpaceD.norm_d12_le_normD 1 _

private lemma tendsto_norm_laplacian_seq {u : SpaceD} {φ : ℕ → 𝓓ℝ³}
    (hnormD : Tendsto (fun n ↦ SpaceD.normD 1 (SpaceD.ofTestFunction (φ n) - u)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(SpaceD.ofTestFunction (φ n)).laplacian‖) atTop (𝓝 ‖u.laplacian‖) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hnormD)
  intro n
  rw [Real.norm_eq_abs]
  calc |‖(SpaceD.ofTestFunction (φ n)).laplacian‖ - ‖u.laplacian‖|
      ≤ ‖(SpaceD.ofTestFunction (φ n)).laplacian - u.laplacian‖ := abs_norm_sub_norm_le _ _
    _ = 1 * ‖(SpaceD.ofTestFunction (φ n) - u).laplacian‖ := by
        rw [one_mul, SpaceD.sub_laplacian]
    _ ≤ SpaceD.normD 1 (SpaceD.ofTestFunction (φ n) - u) :=
        SpaceD.mul_norm_laplacian_le_normD 1 _

/-- Non-attainment of the optimal constant in the Sobolev-type embedding `\eqref{zhao}`
at the critical exponent $q = 5$: no nonzero $u \in \mathcal{D}$ achieves equality. -/
theorem rem1_2_zhao {a : ℝ} (ha : 0 < a) {u : SpaceD} (hu : u ≠ 0)
    (hmax : ∀ v : SpaceD,
      (eLpNorm v.contFun (ENNReal.ofReal 6) volume).toReal * (‖u.d12‖ + a * ‖u.laplacian‖) ≤
        (eLpNorm u.contFun (ENNReal.ofReal 6) volume).toReal *
          (‖v.d12‖ + a * ‖v.laplacian‖)) :
    False := by
  have hlap_pos : 0 < ‖u.laplacian‖ := norm_pos_iff.mpr (laplacian_ne_zero_of_ne_zero hu)
  have hN6_pos : 0 < (eLpNorm u.contFun (ENNReal.ofReal 6) volume).toReal :=
    eLpNorm_six_contFun_pos_of_ne_zero hu
  obtain ⟨φ, _, hnormD_lim, hL6_lim⟩ := u.exists_seq_ofTestFunction_tendstoUniformly
  have hL6_seq := tendsto_eLpNorm_six_seq hL6_lim
  have hd12_seq := tendsto_norm_d12_seq hnormD_lim
  have hlap_seq := tendsto_norm_laplacian_seq hnormD_lim
  set N₆ : ℝ := (eLpNorm u.contFun (ENNReal.ofReal 6) volume).toReal
  have hseq : ∀ n : ℕ,
      (√2 * (eLpNorm (φ n : ℝ³ → ℝ) (ENNReal.ofReal 6) volume).toReal) *
          (‖u.d12‖ + a * ‖u.laplacian‖) ≤
        N₆ * (√2 * ‖(SpaceD.ofTestFunction (φ n)).d12‖ +
          a * ((√2)⁻¹ * ‖(SpaceD.ofTestFunction (φ n)).laplacian‖)) := by
    intro n
    have h := hmax (SpaceD.ofTestFunction (dilateHalf (φ n)))
    rwa [eLpNorm_six_ofTestFunction_dilateHalf, norm_d12_ofTestFunction_dilateHalf,
      norm_laplacian_ofTestFunction_dilateHalf] at h
  have hlim : √2 * N₆ * (‖u.d12‖ + a * ‖u.laplacian‖) ≤
      N₆ * (√2 * ‖u.d12‖ + a * ((√2)⁻¹ * ‖u.laplacian‖)) :=
    le_of_tendsto_of_tendsto'
      ((tendsto_const_nhds.mul hL6_seq).mul_const (‖u.d12‖ + a * ‖u.laplacian‖))
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hd12_seq).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul hlap_seq)))) hseq
  have hmul_le : (N₆ * a * ‖u.laplacian‖) * √2 ≤ (N₆ * a * ‖u.laplacian‖) * (√2)⁻¹ := by
    linarith
  have hpos_coeff : 0 < N₆ * a * ‖u.laplacian‖ := by positivity
  have hsqrt_le : √2 ≤ (√2)⁻¹ := le_of_mul_le_mul_left hmul_le hpos_coeff
  have h2_le_1 : (2 : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg 2)
    rw [Real.mul_self_sqrt (by norm_num),
      mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne'] at h
    exact h
  linarith

/-- Non-attainment of the optimal constant in the Hilbert-norm Sobolev-type embedding on
$\mathcal{D}$ at $q = 5$: no nonzero $u \in \mathcal{D}$ achieves equality with respect to
`SpaceD.normD a`. -/
theorem rem1_2_zhao_normD {a : ℝ} (ha : 0 < a) {u : SpaceD} (hu : u ≠ 0)
    (hmax : ∀ v : SpaceD,
      (eLpNorm v.contFun (ENNReal.ofReal 6) volume).toReal * SpaceD.normD a u ≤
        (eLpNorm u.contFun (ENNReal.ofReal 6) volume).toReal * SpaceD.normD a v) :
    False := by
  have hlap_pos : 0 < ‖u.laplacian‖ := norm_pos_iff.mpr (laplacian_ne_zero_of_ne_zero hu)
  have hN6_pos : 0 < (eLpNorm u.contFun (ENNReal.ofReal 6) volume).toReal :=
    eLpNorm_six_contFun_pos_of_ne_zero hu
  obtain ⟨φ, _, hnormD_lim, hL6_lim⟩ := u.exists_seq_ofTestFunction_tendstoUniformly
  have hL6_seq := tendsto_eLpNorm_six_seq hL6_lim
  have hd12_seq := tendsto_norm_d12_seq hnormD_lim
  have hlap_seq := tendsto_norm_laplacian_seq hnormD_lim
  set N₆ : ℝ := (eLpNorm u.contFun (ENNReal.ofReal 6) volume).toReal
  have hseq : ∀ n : ℕ,
      (√2 * (eLpNorm (φ n : ℝ³ → ℝ) (ENNReal.ofReal 6) volume).toReal) * SpaceD.normD a u ≤
        N₆ * √((√2 * ‖(SpaceD.ofTestFunction (φ n)).d12‖) ^ 2 +
          a ^ 2 * ((√2)⁻¹ * ‖(SpaceD.ofTestFunction (φ n)).laplacian‖) ^ 2) := by
    intro n
    have h := hmax (SpaceD.ofTestFunction (dilateHalf (φ n)))
    rw [eLpNorm_six_ofTestFunction_dilateHalf] at h
    conv_rhs at h => rw [SpaceD.normD_def]
    rwa [norm_d12_ofTestFunction_dilateHalf, norm_laplacian_ofTestFunction_dilateHalf] at h
  have hlim : √2 * N₆ * SpaceD.normD a u ≤
      N₆ * √((√2 * ‖u.d12‖) ^ 2 + a ^ 2 * ((√2)⁻¹ * ‖u.laplacian‖) ^ 2) := by
    have hrhs : Tendsto (fun n ↦ N₆ * √((√2 * ‖(SpaceD.ofTestFunction (φ n)).d12‖) ^ 2 +
        a ^ 2 * ((√2)⁻¹ * ‖(SpaceD.ofTestFunction (φ n)).laplacian‖) ^ 2)) atTop
        (𝓝 (N₆ * √((√2 * ‖u.d12‖) ^ 2 + a ^ 2 * ((√2)⁻¹ * ‖u.laplacian‖) ^ 2))) := by
      have harg : Tendsto (fun n ↦ (√2 * ‖(SpaceD.ofTestFunction (φ n)).d12‖) ^ 2 +
          a ^ 2 * ((√2)⁻¹ * ‖(SpaceD.ofTestFunction (φ n)).laplacian‖) ^ 2) atTop
          (𝓝 ((√2 * ‖u.d12‖) ^ 2 + a ^ 2 * ((√2)⁻¹ * ‖u.laplacian‖) ^ 2)) :=
        ((tendsto_const_nhds.mul hd12_seq).pow 2).add
          (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hlap_seq).pow 2))
      exact tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp harg)
    exact le_of_tendsto_of_tendsto'
      ((tendsto_const_nhds.mul hL6_seq).mul_const (SpaceD.normD a u)) hrhs hseq
  have hle_norm : √2 * SpaceD.normD a u ≤
      √((√2 * ‖u.d12‖) ^ 2 + a ^ 2 * ((√2)⁻¹ * ‖u.laplacian‖) ^ 2) :=
    le_of_mul_le_mul_left (by simpa [mul_assoc, mul_left_comm] using hlim) hN6_pos
  have hsq := pow_le_pow_left₀
    (mul_nonneg (Real.sqrt_nonneg 2) (SpaceD.normD_nonneg a u)) hle_norm 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), SpaceD.normD_sq,
    Real.sq_sqrt (by positivity), mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num)] at hsq
  have hpos_term : 0 < a ^ 2 * ‖u.laplacian‖ ^ 2 := by positivity
  linarith

end SobolevNonAttainment

end Papers.arxiv_2607_05919

end
