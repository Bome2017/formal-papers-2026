module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "Almost Positive Sectional
   Curvature with Bounded Geometry on $S^2\times S^2$", arXiv:2608.20888,
   https://arxiv.org/abs/2608.20888. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2608_20888.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
import PaperLib.Geometry.Riemannian.ProductSpectrum
import PaperLib.Geometry.Riemannian.SphereMoments
import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Almost Concave Functions on $S^2$ and the Base Conformal Metric on $S^2 \times S^2$

This module formalizes Section 3 of Yuhang Liu, *Almost Positive Sectional Curvature with
Bounded Geometry on $S^2 \times S^2$* (`arXiv:2608.20888`): the round-sphere height function
$z : S^2 \to [-1, 1]$, a fixed smooth even compactly supported mollifier $\beta$, its scaled
smoothing $\psi_\delta = |\cdot| * \beta_\delta$ of $|t|$, the spherical function
$\phi_\delta = \psi_\delta \circ z$, the equatorial band $E_\delta$ and slab $\Sigma_\delta$
volume ratios, the separated sum $u_{a,\delta}(x, y) = a(\phi_\delta(x) + \phi_\delta(y))$, and
the base conformal metric $\bar g_{a,\delta} = e^{2 u_{a,\delta}} g_0$.

All proofs use standard Lean axioms only.

## Main definitions

* `Papers.«arxiv-2608.20888».Npole`, `qBase`, `zHeight`: north pole on $S^2$, base point
  $q = (N, N) \in M$, and height function $z(x) = \langle e_2, x \rangle$.
* `Papers.«arxiv-2608.20888».beta`, `cBeta`, `betaScaled`, `psi`, `phi`: fixed even mollifier
  $\beta \in C_c^\infty((-1, 1))$, $C_\beta = 2 \|\beta\|_\infty$, scaled mollifier
  $\beta_\delta$, smoothed absolute value $\psi_\delta$, and $\phi_\delta = \psi_\delta \circ z$.
* `Papers.«arxiv-2608.20888».bandSet`, `sigmaSlab`: equatorial band
  $E_\delta = \{|z| \le \delta\} \subset S^2$ and slabs
  $\Sigma_\delta = (E_\delta \times S^2) \cup (S^2 \times E_\delta) \subset M$.
* `Papers.«arxiv-2608.20888».uFunc`, `gBar`: conformal factor $u_{a,\delta}$ and metric
  $\bar g_{a,\delta} = e^{2 u_{a,\delta}} g_0$.

## Main results

* `norm_sq_mgradient_zHeight`, `hessian_zHeight`: gradient and Hessian identities for $z$ on $S^2$.
* `contDiff_psi`, `psi_even`, `convexOn_psi`, `psi_eq_abs_of_le`, `abs_deriv_psi_le_one`,
  `mul_deriv_psi_nonneg`, `deriv_deriv_psi_eq`, `deriv_deriv_psi_bounds`, `psi_nonneg_and_le`:
  1D smoothing properties of $\psi_\delta$.
* `hessian_phi_eq`, `hessian_phi_global_bounds`, `norm_mgradient_phi_le_one`,
  `hessian_phi_eq_of_abs_gt`, `hessian_phi_le_of_abs_gt`: gradient and Hessian bounds for
  $\phi_\delta$.
* `bandSet_volume_ratio`, `sigmaSlab_volume_ratio`, `sigmaSlab_volume_ratio_lt`: exact area and
  volume ratios $\mathrm{Area}(E_\delta, h)/\mathrm{Area}(S^2, h) = \delta$ and
  $\mathrm{Vol}(\Sigma_\delta, g_0)/\mathrm{Vol}(M, g_0) = 2\delta - \delta^2$.
* `hessian_uFunc_global`, `hessian_uFunc_concave`, `prop_base_conformal`: Hessian bounds for
  $u_{a,\delta}$ and strict positivity plus global curvature bounds for $\bar g_{a,\delta}$.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set
open scoped ContDiff Convolution ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti
open scoped Topology

namespace Papers.arxiv_2608_20888

/-! ### 1. North pole, base point, and height function on $S^2$ (`eq:height`) -/

/-- The north pole $N = e_2 \in S^2 \subset \mathbb{R}^3$. -/
def Npole : S2 :=
  ⟨EuclideanSpace.single 2 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]
    simp⟩

/-- Definitional unfolding of `Npole`. -/
theorem Npole_def :
    Npole = ⟨EuclideanSpace.single 2 (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm]
      simp⟩ := by
  rw [Npole]

/-- Underlying Euclidean vector of the north pole `Npole`. -/
@[simp]
theorem coe_Npole :
    (Npole : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 (1 : ℝ) := by
  rw [Npole_def]

/-- The base point $q = (N, N) \in M = S^2 \times S^2$. -/
def qBase : M := (Npole, Npole)

/-- Definitional unfolding of `qBase`. -/
theorem qBase_def : qBase = (Npole, Npole) := by
  rw [qBase]

/-- First coordinate of `qBase`. -/
@[simp]
theorem qBase_fst : qBase.1 = Npole := by
  rw [qBase_def]

/-- Second coordinate of `qBase`. -/
@[simp]
theorem qBase_snd : qBase.2 = Npole := by
  rw [qBase_def]

/-- The height function $z : S^2 \to [-1, 1]$, given by $z(x) = \langle e_2, x \rangle$. -/
def zHeight (x : S2) : ℝ :=
  ⟪(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)),
    (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ

/-- Definitional unfolding of `zHeight`. -/
theorem zHeight_def :
    zHeight = fun x : S2 ↦
      ⟪(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)),
        (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  ext x
  rw [zHeight]

/-- `zHeight x` equals the third Euclidean coordinate of `x`. -/
theorem zHeight_eq_coord (x : S2) : zHeight x = (x : EuclideanSpace ℝ (Fin 3)) 2 := by
  rw [zHeight_def]
  simp [EuclideanSpace.inner_single_left]

/-- `zHeight x` written as `⟪(x : ℝ³), (Npole : ℝ³)⟫`. -/
theorem zHeight_eq_inner_Npole (x : S2) :
    zHeight x = ⟪(x : EuclideanSpace ℝ (Fin 3)), (Npole : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  rw [zHeight_def, coe_Npole, real_inner_comm]

/-- The height function evaluates to `1` at the north pole `Npole`. -/
@[simp]
theorem zHeight_Npole : zHeight Npole = 1 := by
  rw [zHeight_eq_coord, coe_Npole]
  simp

/-- The height function `zHeight` is smooth on $S^2$. -/
theorem contMDiff_zHeight : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ zHeight := by
  rw [zHeight_def]
  exact (((innerSL ℝ (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).contDiff
    ).contMDiff.comp contMDiff_coe_sphere).of_le le_top

/-- The height function `zHeight` is continuous on $S^2$. -/
theorem continuous_zHeight : Continuous zHeight :=
  contMDiff_zHeight.continuous

/-- Global bound `|zHeight x| ≤ 1` on $S^2$. -/
theorem abs_zHeight_le_one (x : S2) : |zHeight x| ≤ 1 := by
  rw [zHeight_def]
  have hcs := abs_real_inner_le_norm
    (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3))
  have h1 : ‖(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have h2 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [h1, h2, mul_one] at hcs
  exact hcs

/-- The height function maps $S^2$ into `[-1, 1]`. -/
theorem zHeight_mem_Icc (x : S2) : zHeight x ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_zHeight_le_one x)

/-- Height gradient norm squared (`eq:height`): $|\nabla z|^2 = 1 - z^2$ on $(S^2, h)$. -/
theorem norm_sq_mgradient_zHeight (x : S2) :
    ‖TauCeti.Manifold.mgradient (𝓡 2) zHeight x‖ ^ 2 = 1 - zHeight x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, zHeight_def,
    TauCeti.Manifold.inner_mgradient_inner_coe_sphere]
  have h1 : ⟪(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)),
      (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 := by
    simp
  rw [h1, sq]

/-- Pointwise gradient norm bound $|\nabla z| \le 1$ on $(S^2, h)$. -/
theorem norm_mgradient_zHeight_le_one (x : S2) :
    ‖TauCeti.Manifold.mgradient (𝓡 2) zHeight x‖ ≤ 1 := by
  have hsq : ‖TauCeti.Manifold.mgradient (𝓡 2) zHeight x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_sq_mgradient_zHeight]
    nlinarith [sq_nonneg (zHeight x)]
  nlinarith [norm_nonneg (TauCeti.Manifold.mgradient (𝓡 2) zHeight x)]

/-- Quadratic form bound $dz \otimes dz \le h$ on $(S^2, h)$. -/
theorem sq_mvfderiv_zHeight_le (x : S2) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) zHeight x v ^ 2 ≤ hRound.inner x v v := by
  rw [← TauCeti.Manifold.inner_mgradient, hRound_inner, real_inner_self_eq_norm_sq]
  have hcs := real_inner_mul_inner_self_le (TauCeti.Manifold.mgradient (𝓡 2) zHeight x) v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sq_mgradient_zHeight] at hcs
  have h1 : (1 - zHeight x ^ 2) * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (zHeight x), sq_nonneg ‖v‖]
  nlinarith

/-- Height Hessian identity (`eq:height`): $\mathrm{Hess}_h z = -z h$ on $(S^2, h)$. -/
theorem hessian_zHeight (x : S2) (u v : TangentSpace (𝓡 2) x) :
    TauCeti.Manifold.hessian (𝓡 2) zHeight x u v = -zHeight x * hRound.inner x u v := by
  rw [zHeight_def, TauCeti.Manifold.hessian_inner_coe_sphere, hRound_inner]

/-! ### 2. Fixed even mollifier $\beta \in C_c^\infty((-1, 1))$ and $C_\beta$ -/

/-- Fixed smooth even nonnegative mollifier $\beta \in C_c^\infty((-1, 1))$ with
$\int_{\mathbb{R}} \beta = 1$, constructed from a normalized symmetric bump supported in
$[-1/2, 1/2] \subset (-1, 1)$. -/
def beta : ℝ → ℝ :=
  ({ rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
    ContDiffBump (0 : ℝ)).normed volume

/-- Definitional unfolding of `beta`. -/
theorem beta_def :
    beta =
      ({ rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
        ContDiffBump (0 : ℝ)).normed volume := by
  rw [beta]

/-- `beta` is smooth on $\mathbb{R}$. -/
theorem contDiff_beta : ContDiff ℝ ∞ beta := by
  rw [beta_def]
  exact ContDiffBump.contDiff_normed _

/-- `beta` is continuous on $\mathbb{R}$. -/
theorem continuous_beta : Continuous beta :=
  contDiff_beta.continuous

/-- `beta` is everywhere nonnegative. -/
theorem beta_nonneg (t : ℝ) : 0 ≤ beta t := by
  rw [beta_def]
  exact ContDiffBump.nonneg_normed _ t

/-- `beta` is an even function. -/
theorem beta_even (t : ℝ) : beta (-t) = beta t := by
  rw [beta_def]
  exact ContDiffBump.normed_neg _ t

/-- The closed support of `beta` lies strictly inside `(-1, 1)`. -/
theorem tsupport_beta_subset : tsupport beta ⊆ Set.Ioo (-1) 1 := by
  rw [beta_def, ContDiffBump.tsupport_normed_eq]
  intro t ht
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
  have h1 : |t| ≤ (1 / 2 : ℝ) := ht
  rw [abs_le] at h1
  exact ⟨by linarith, by linarith⟩

/-- `beta` has compact support. -/
theorem hasCompactSupport_beta : HasCompactSupport beta := by
  rw [beta_def]
  exact ContDiffBump.hasCompactSupport_normed _

/-- `beta` vanishes whenever `1 ≤ |t|`. -/
theorem beta_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : beta t = 0 := by
  by_contra hne
  have hmem : t ∈ tsupport beta := subset_tsupport beta hne
  have hIoo := tsupport_beta_subset hmem
  have habs : |t| < 1 := abs_lt.mpr hIoo
  linarith

/-- `beta` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_beta : Integrable beta := by
  rw [beta_def]
  exact ContDiffBump.integrable_normed _

/-- `beta` has total integral `1`. -/
theorem integral_beta : ∫ t : ℝ, beta t = 1 := by
  rw [beta_def]
  exact ContDiffBump.integral_normed _

/-- The constant $C_\beta = 2 \|\beta\|_\infty$. -/
def cBeta : ℝ := 2 * sSup (Set.range (fun t : ℝ ↦ |beta t|))

/-- Definitional unfolding of `cBeta`. -/
theorem cBeta_def : cBeta = 2 * sSup (Set.range (fun t : ℝ ↦ |beta t|)) := by
  rw [cBeta]

private theorem bddAbove_range_abs_beta : BddAbove (Set.range (fun t : ℝ ↦ |beta t|)) := by
  let φ : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  refine ⟨1 / volume.real (closedBall (0 : ℝ) φ.rIn), ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [abs_of_nonneg (beta_nonneg t), beta_def]
  exact φ.normed_le_div_measure_closedBall_rIn volume t

/-- Pointwise bound `2 * beta t ≤ cBeta`. -/
theorem two_mul_beta_le_cBeta (t : ℝ) : 2 * beta t ≤ cBeta := by
  rw [cBeta_def]
  have hle : |beta t| ≤ sSup (Set.range (fun s : ℝ ↦ |beta s|)) :=
    le_csSup bddAbove_range_abs_beta ⟨t, rfl⟩
  rw [abs_of_nonneg (beta_nonneg t)] at hle
  linarith

/-- Pointwise bound `beta t ≤ cBeta / 2`. -/
theorem beta_le_half_cBeta (t : ℝ) : beta t ≤ cBeta / 2 := by
  linarith [two_mul_beta_le_cBeta t]

/-- Strict positivity $C_\beta > 0$. -/
theorem cBeta_pos : 0 < cBeta := by
  have h0_mem : (0 : ℝ) ∈ Function.support beta := by
    rw [beta_def, ContDiffBump.support_normed_eq]
    simp
  have h0_pos : 0 < beta 0 := lt_of_le_of_ne (beta_nonneg 0) (Ne.symm h0_mem)
  linarith [two_mul_beta_le_cBeta 0]

/-! ### 3. Scaled mollifier $\beta_\delta$ and smoothing $\psi_\delta = |\cdot| * \beta_\delta$
(`lem:smoothing`) -/

/-- Scaled mollifier $\beta_\delta(t) = \delta^{-1} \beta(t / \delta)$. -/
def betaScaled (δ t : ℝ) : ℝ := δ⁻¹ * beta (t / δ)

/-- Definitional unfolding of `betaScaled`. -/
theorem betaScaled_def (δ : ℝ) : betaScaled δ = fun t : ℝ ↦ δ⁻¹ * beta (t / δ) := by
  ext t
  rw [betaScaled]

/-- `betaScaled δ` is smooth for every `δ > 0`. -/
theorem contDiff_betaScaled {δ : ℝ} (_hδ : 0 < δ) : ContDiff ℝ ∞ (betaScaled δ) := by
  rw [betaScaled_def]
  exact contDiff_const.mul (contDiff_beta.comp (contDiff_id.div_const δ))

/-- `betaScaled δ` is continuous for every `δ > 0`. -/
theorem continuous_betaScaled {δ : ℝ} (hδ : 0 < δ) : Continuous (betaScaled δ) :=
  (contDiff_betaScaled hδ).continuous

/-- `betaScaled δ` is nonnegative for `δ > 0`. -/
theorem betaScaled_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ betaScaled δ t := by
  rw [betaScaled_def]
  exact mul_nonneg (inv_nonneg.mpr hδ.le) (beta_nonneg _)

/-- `betaScaled δ` is even. -/
theorem betaScaled_even (δ t : ℝ) : betaScaled δ (-t) = betaScaled δ t := by
  rw [betaScaled_def]
  simp only [neg_div, beta_even]

/-- `betaScaled δ t = 0` whenever `δ ≤ |t|` (for `δ > 0`). -/
theorem betaScaled_eq_zero_of_le_abs {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ |t|) :
    betaScaled δ t = 0 := by
  rw [betaScaled_def]
  dsimp only
  have h1 : 1 ≤ |t / δ| := by
    rw [abs_div, abs_of_pos hδ]
    exact (one_le_div hδ).mpr ht
  rw [beta_eq_zero_of_one_le_abs h1, mul_zero]

/-- `betaScaled δ` has compact support for `δ > 0`. -/
theorem hasCompactSupport_betaScaled {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (betaScaled δ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ)) ?_
  intro t ht
  by_contra hnot
  have hge : δ ≤ |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact ht (betaScaled_eq_zero_of_le_abs hδ hge)

/-- `betaScaled δ` is Lebesgue integrable for `δ > 0`. -/
theorem integrable_betaScaled {δ : ℝ} (hδ : 0 < δ) : Integrable (betaScaled δ) :=
  (continuous_betaScaled hδ).integrable_of_hasCompactSupport (hasCompactSupport_betaScaled hδ)

/-- `betaScaled δ` integrates to `1` for `δ > 0`. -/
theorem integral_betaScaled {δ : ℝ} (hδ : 0 < δ) : ∫ s : ℝ, betaScaled δ s = 1 := by
  rw [betaScaled_def, integral_const_mul, Measure.integral_comp_div beta δ,
    abs_of_pos hδ, smul_eq_mul, integral_beta, mul_one, inv_mul_cancel₀ hδ.ne']

/-- First moment of the even mollifier `betaScaled δ` vanishes. -/
private theorem integral_mul_betaScaled {δ : ℝ} (_hδ : 0 < δ) :
    ∫ s : ℝ, s * betaScaled δ s = 0 := by
  have hneg : ∫ s : ℝ, (-s) * betaScaled δ (-s) = ∫ s : ℝ, s * betaScaled δ s :=
    integral_neg_eq_self (fun s : ℝ ↦ s * betaScaled δ s) volume
  have hsimp : (fun s : ℝ ↦ (-s) * betaScaled δ (-s)) = fun s : ℝ ↦ -(s * betaScaled δ s) := by
    ext s
    rw [betaScaled_even, neg_mul]
  rw [hsimp, integral_neg] at hneg
  linarith

/-- Smoothed absolute value $\psi_\delta = |\cdot| * \beta_\delta$. -/
def psi (δ t : ℝ) : ℝ := ∫ s : ℝ, |t - s| * betaScaled δ s

/-- Definitional unfolding of `psi`. -/
theorem psi_def (δ : ℝ) : psi δ = fun t : ℝ ↦ ∫ s : ℝ, |t - s| * betaScaled δ s := by
  ext t
  rw [psi]

/-- `psi δ` coincides with the standard Mathlib convolution `abs ⋆ betaScaled δ`. -/
theorem psi_eq_convolution (δ t : ℝ) :
    psi δ t = (abs ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] betaScaled δ) t := by
  rw [psi_def, MeasureTheory.convolution_def]
  dsimp only
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using
    integral_sub_left_eq_self (fun s : ℝ ↦ |s| * betaScaled δ (t - s)) volume t

/-- `psi δ` is smooth on $\mathbb{R}$ for every `δ > 0` (`lem:smoothing`). -/
theorem contDiff_psi {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (psi δ) := by
  have heq : psi δ = abs ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] betaScaled δ :=
    funext (psi_eq_convolution δ)
  rw [heq]
  exact (hasCompactSupport_betaScaled hδ).contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) continuous_abs.locallyIntegrable (contDiff_betaScaled hδ)

/-- `psi δ` is an even function (`lem:smoothing`). -/
theorem psi_even {δ : ℝ} (_hδ : 0 < δ) (t : ℝ) : psi δ (-t) = psi δ t := by
  rw [psi_def]
  dsimp only
  have h := integral_neg_eq_self (fun s : ℝ ↦ |-t - s| * betaScaled δ s) volume
  rw [← h]
  congr 1
  ext s
  rw [betaScaled_even]
  have habs : |-t - -s| = |t - s| := by
    rw [show -t - -s = -(t - s) by ring, abs_neg]
  rw [habs]

private theorem integrable_abs_sub_mul_betaScaled {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Integrable (fun s : ℝ ↦ |t - s| * betaScaled δ s) := by
  refine ((continuous_const.sub continuous_id).abs.mul
    (continuous_betaScaled hδ)).integrable_of_hasCompactSupport ?_
  exact (hasCompactSupport_betaScaled hδ).mul_left

/-- `psi δ` is globally convex on $\mathbb{R}$ (`lem:smoothing`). -/
theorem convexOn_psi {δ : ℝ} (hδ : 0 < δ) : ConvexOn ℝ Set.univ (psi δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [psi_def]
  dsimp only
  have h1 := integrable_abs_sub_mul_betaScaled hδ x
  have h2 := integrable_abs_sub_mul_betaScaled hδ y
  have hcomb : Integrable (fun s : ℝ ↦ a * (|x - s| * betaScaled δ s) +
      b * (|y - s| * betaScaled δ s)) := (h1.const_mul a).add (h2.const_mul b)
  calc
    ∫ s : ℝ, |a * x + b * y - s| * betaScaled δ s
        ≤ ∫ s : ℝ, (a * (|x - s| * betaScaled δ s) + b * (|y - s| * betaScaled δ s)) := by
      refine integral_mono (integrable_abs_sub_mul_betaScaled hδ (a * x + b * y)) hcomb fun s ↦ ?_
      have hdecomp : a * x + b * y - s = a * (x - s) + b * (y - s) := by
        calc
          a * x + b * y - s = a * x + b * y - (a + b) * s := by rw [hab, one_mul]
          _ = a * (x - s) + b * (y - s) := by ring
      have htri : |a * x + b * y - s| ≤ a * |x - s| + b * |y - s| := by
        rw [hdecomp]
        calc
          |a * (x - s) + b * (y - s)| ≤ |a * (x - s)| + |b * (y - s)| := abs_add_le _ _
          _ = a * |x - s| + b * |y - s| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have hmul := mul_le_mul_of_nonneg_right htri (betaScaled_nonneg hδ s)
      linarith
    _ = a * (∫ s : ℝ, |x - s| * betaScaled δ s) + b * (∫ s : ℝ, |y - s| * betaScaled δ s) := by
      rw [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul]

/-- `lem:smoothing` (i): $\psi_\delta(t) = |t|$ whenever $|t| \ge \delta$. -/
theorem psi_eq_abs_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ |t|) : psi δ t = |t| := by
  suffices hpos : ∀ x : ℝ, δ ≤ x → psi δ x = x by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at ht ⊢
      exact hpos t ht
    · rw [abs_of_neg ht0] at ht ⊢
      rw [← psi_even hδ t]
      exact hpos (-t) ht
  intro x hx
  rw [psi_def]
  dsimp only
  have hpoint : (fun s : ℝ ↦ |x - s| * betaScaled δ s) =
      fun s : ℝ ↦ x * betaScaled δ s - s * betaScaled δ s := by
    ext s
    by_cases hs : δ ≤ |s|
    · rw [betaScaled_eq_zero_of_le_abs hδ hs]
      ring
    · push Not at hs
      have hxs : 0 ≤ x - s := by linarith [(abs_lt.mp hs).2]
      rw [abs_of_nonneg hxs]
      ring
  have hint_s : Integrable (fun s : ℝ ↦ s * betaScaled δ s) :=
    (continuous_id.mul (continuous_betaScaled hδ)).integrable_of_hasCompactSupport
      (hasCompactSupport_betaScaled hδ).mul_left
  rw [hpoint, integral_sub ((integrable_betaScaled hδ).const_mul x) hint_s,
    integral_const_mul, integral_betaScaled hδ, integral_mul_betaScaled hδ, mul_one, sub_zero]

/-- Exact local interval-integral formula for `psi δ` on `(-R, R)` when `δ < R`. -/
private theorem psi_eq_intervalIntegral_split {δ R t : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    (ht : t ∈ Set.Ioo (-R) R) :
    psi δ t =
      t * (∫ s in (-R)..t, betaScaled δ s) - (∫ s in (-R)..t, s * betaScaled δ s) +
        (∫ s in t..R, s * betaScaled δ s) - t * (∫ s in t..R, betaScaled δ s) := by
  rw [psi_def]
  dsimp only
  have hsub : Function.support (fun s : ℝ ↦ |t - s| * betaScaled δ s) ⊆ Set.Ioc (-R) R := by
    intro s hs
    have hne : betaScaled δ s ≠ 0 := by
      intro h0
      exact hs (by simp [h0])
    have habs : |s| < δ := by
      by_contra hge
      push Not at hge
      exact hne (betaScaled_eq_zero_of_le_abs hδ hge)
    have hbounds := abs_lt.mp habs
    exact ⟨by linarith, by linarith⟩
  have hwhole : (∫ s : ℝ, |t - s| * betaScaled δ s) =
      ∫ s in (-R)..R, |t - s| * betaScaled δ s := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
      Function.notMem_support.mp fun hsup ↦ hs (hsub hsup)
  have hcont : Continuous (fun s : ℝ ↦ |t - s| * betaScaled δ s) :=
    (continuous_const.sub continuous_id).abs.mul (continuous_betaScaled hδ)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-R) t)
    (hcont.intervalIntegrable (μ := volume) t R)).symm
  have hleft : (∫ s in (-R)..t, |t - s| * betaScaled δ s) =
      t * (∫ s in (-R)..t, betaScaled δ s) - (∫ s in (-R)..t, s * betaScaled δ s) := by
    have hcongr : Set.EqOn (fun s : ℝ ↦ |t - s| * betaScaled δ s)
        (fun s : ℝ ↦ t * betaScaled δ s - s * betaScaled δ s) (Set.uIcc (-R) t) := by
      intro s hs
      rw [Set.uIcc_of_le ht.1.le] at hs
      dsimp only
      rw [abs_of_nonneg (by linarith [hs.2])]
      ring
    have hmul_int : IntervalIntegrable (fun s : ℝ ↦ s * betaScaled δ s) volume (-R) t :=
      (continuous_id.mul (continuous_betaScaled hδ)).intervalIntegrable (μ := volume) (-R) t
    have hconst_int : IntervalIntegrable (fun s : ℝ ↦ t * betaScaled δ s) volume (-R) t :=
      ((continuous_betaScaled hδ).const_mul t).intervalIntegrable (μ := volume) (-R) t
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub hconst_int hmul_int,
      intervalIntegral.integral_const_mul]
  have hright : (∫ s in t..R, |t - s| * betaScaled δ s) =
      (∫ s in t..R, s * betaScaled δ s) - t * (∫ s in t..R, betaScaled δ s) := by
    have hcongr : Set.EqOn (fun s : ℝ ↦ |t - s| * betaScaled δ s)
        (fun s : ℝ ↦ s * betaScaled δ s - t * betaScaled δ s) (Set.uIcc t R) := by
      intro s hs
      rw [Set.uIcc_of_le ht.2.le] at hs
      dsimp only
      rw [abs_of_nonpos (by linarith [hs.1])]
      ring
    have hmul_int : IntervalIntegrable (fun s : ℝ ↦ s * betaScaled δ s) volume t R :=
      (continuous_id.mul (continuous_betaScaled hδ)).intervalIntegrable (μ := volume) t R
    have hconst_int : IntervalIntegrable (fun s : ℝ ↦ t * betaScaled δ s) volume t R :=
      ((continuous_betaScaled hδ).const_mul t).intervalIntegrable (μ := volume) t R
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub hmul_int hconst_int,
      intervalIntegral.integral_const_mul]
  rw [hwhole, hsplit, hleft, hright]
  ring

/-- Interval integral of `betaScaled δ` over `(-R)..R` equals `1` when `δ < R`. -/
private theorem intervalIntegral_betaScaled_eq_one {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    ∫ s in (-R)..R, betaScaled δ s = 1 := by
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← integral_betaScaled hδ]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
  have hge : δ ≤ |s| := by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
    rcases hs with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact betaScaled_eq_zero_of_le_abs hδ hge

/-- Exact local formula for `deriv (psi δ)` on `(-R, R)` when `δ < R`. -/
private theorem deriv_psi_eq_two_mul_integral_sub_one {δ R t : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    (ht : t ∈ Set.Ioo (-R) R) :
    deriv (psi δ) t = 2 * (∫ s in (-R)..t, betaScaled δ s) - 1 := by
  let F : ℝ → ℝ := fun x ↦
    x * (∫ s in (-R)..x, betaScaled δ s) - (∫ s in (-R)..x, s * betaScaled δ s) +
      (∫ s in x..R, s * betaScaled δ s) - x * (∫ s in x..R, betaScaled δ s)
  have hfeq : psi δ =ᶠ[𝓝 t] F :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx ↦
      psi_eq_intervalIntegral_split hδ hδR hx
  have hc := continuous_betaScaled hδ
  have hcs : Continuous (fun s : ℝ ↦ s * betaScaled δ s) := continuous_id.mul hc
  have h1 : HasDerivAt (fun x ↦ ∫ s in (-R)..x, betaScaled δ s) (betaScaled δ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-R) t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h2 : HasDerivAt (fun x ↦ ∫ s in (-R)..x, s * betaScaled δ s) (t * betaScaled δ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hcs.intervalIntegrable (-R) t)
      hcs.stronglyMeasurable.stronglyMeasurableAtFilter hcs.continuousAt
  have h3 : HasDerivAt (fun x ↦ ∫ s in x..R, s * betaScaled δ s) (-(t * betaScaled δ t)) t :=
    intervalIntegral.integral_hasDerivAt_left (hcs.intervalIntegrable t R)
      hcs.stronglyMeasurable.stronglyMeasurableAtFilter hcs.continuousAt
  have h4 : HasDerivAt (fun x ↦ ∫ s in x..R, betaScaled δ s) (-betaScaled δ t) t :=
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable t R)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hF : HasDerivAt F
      ((∫ s in (-R)..t, betaScaled δ s) - (∫ s in t..R, betaScaled δ s)) t := by
    have hcomb :=
      ((((hasDerivAt_id' t).fun_mul h1).fun_sub h2).fun_add h3).fun_sub
        ((hasDerivAt_id' t).fun_mul h4)
    exact hcomb.congr_deriv (by ring)
  have hsum : (∫ s in (-R)..t, betaScaled δ s) + (∫ s in t..R, betaScaled δ s) = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-R) t) (hc.intervalIntegrable t R),
      intervalIntegral_betaScaled_eq_one hδ hδR]
  rw [hfeq.deriv_eq, hF.deriv]
  linarith

/-- Second derivative identity (`lem:smoothing`): $\psi_\delta'' = 2 \beta_\delta$. -/
theorem deriv_deriv_psi_eq {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    deriv (deriv (psi δ)) t = 2 * betaScaled δ t := by
  let R : ℝ := |t| + δ + 1
  have hδR : δ < R := by linarith [abs_nonneg t]
  have ht : t ∈ Set.Ioo (-R) R := by
    have hle := le_abs_self t
    have hneg := neg_le_abs t
    exact ⟨by linarith, by linarith⟩
  have hfeq : deriv (psi δ) =ᶠ[𝓝 t] fun x ↦ 2 * (∫ s in (-R)..x, betaScaled δ s) - 1 :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx ↦
      deriv_psi_eq_two_mul_integral_sub_one hδ hδR hx
  have hc := continuous_betaScaled hδ
  have h1 : HasDerivAt (fun x ↦ ∫ s in (-R)..x, betaScaled δ s) (betaScaled δ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-R) t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h2 : HasDerivAt (fun x ↦ 2 * (∫ s in (-R)..x, betaScaled δ s) - 1)
      (2 * betaScaled δ t) t := by
    simpa using (h1.const_mul 2).sub_const 1
  rw [hfeq.deriv_eq, h2.deriv]

/-- `lem:smoothing` (ii): $0 \le \psi_\delta''(t) \le C_\beta / \delta$. -/
theorem deriv_deriv_psi_bounds {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ deriv (deriv (psi δ)) t ∧ deriv (deriv (psi δ)) t ≤ cBeta / δ := by
  rw [deriv_deriv_psi_eq hδ t]
  refine ⟨mul_nonneg (by norm_num) (betaScaled_nonneg hδ t), ?_⟩
  rw [betaScaled_def, show 2 * (δ⁻¹ * beta (t / δ)) = (2 * beta (t / δ)) / δ by ring]
  exact div_le_div_of_nonneg_right (two_mul_beta_le_cBeta (t / δ)) hδ.le

/-- `lem:smoothing` (ii): $|\psi_\delta'(t)| \le 1$. -/
theorem abs_deriv_psi_le_one {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |deriv (psi δ) t| ≤ 1 := by
  let R : ℝ := |t| + δ + 1
  have hδR : δ < R := by linarith [abs_nonneg t]
  have ht : t ∈ Set.Ioo (-R) R := by
    have hle := le_abs_self t
    have hneg := neg_le_abs t
    exact ⟨by linarith, by linarith⟩
  rw [deriv_psi_eq_two_mul_integral_sub_one hδ hδR ht]
  have hc := continuous_betaScaled hδ
  have hnonneg : 0 ≤ ∫ s in (-R)..t, betaScaled δ s :=
    intervalIntegral.integral_nonneg ht.1.le fun s _ ↦ betaScaled_nonneg hδ s
  have htail : 0 ≤ ∫ s in t..R, betaScaled δ s :=
    intervalIntegral.integral_nonneg ht.2.le fun s _ ↦ betaScaled_nonneg hδ s
  have hsum : (∫ s in (-R)..t, betaScaled δ s) + (∫ s in t..R, betaScaled δ s) = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-R) t) (hc.intervalIntegrable t R),
      intervalIntegral_betaScaled_eq_one hδ hδR]
  rw [abs_le]
  constructor <;> linarith

/-- `lem:smoothing` (ii): $t \psi_\delta'(t) \ge 0$ for every $t \in \mathbb{R}$. -/
theorem mul_deriv_psi_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ t * deriv (psi δ) t := by
  have hderiv_zero : deriv (psi δ) 0 = 0 := by
    have hdiff : DifferentiableAt ℝ (psi δ) 0 :=
      (contDiff_psi hδ).differentiable (by simp) 0
    have hdiff' : HasDerivAt (psi δ) (deriv (psi δ) 0) (-(0 : ℝ)) := by
      simpa using hdiff.hasDerivAt
    have h1 : HasDerivAt (fun x ↦ psi δ (-x)) (deriv (psi δ) 0 * (-1)) 0 :=
      hdiff'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have h2 : (fun x ↦ psi δ (-x)) = psi δ := funext (psi_even hδ)
    rw [h2] at h1
    have heq := h1.unique hdiff.hasDerivAt
    linarith
  have hmono : Monotone (deriv (psi δ)) := by
    refine monotone_of_deriv_nonneg ?_ (fun x ↦ (deriv_deriv_psi_bounds hδ x).1)
    have h2 : ContDiff ℝ 2 (psi δ) := (contDiff_psi hδ).of_le (by simp)
    exact ((contDiff_succ_iff_deriv.mp h2).2.2).differentiable one_ne_zero
  rcases le_or_gt 0 t with ht0 | ht0
  · have hge : 0 ≤ deriv (psi δ) t := by rw [← hderiv_zero]; exact hmono ht0
    exact mul_nonneg ht0 hge
  · have hle : deriv (psi δ) t ≤ 0 := by rw [← hderiv_zero]; exact hmono ht0.le
    exact mul_nonneg_of_nonpos_of_nonpos ht0.le hle

/-- `lem:smoothing` (iii): $0 \le \psi_\delta(t) \le 1 + \delta$ whenever $|t| \le 1$. -/
theorem psi_nonneg_and_le {δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ 1) :
    0 ≤ psi δ t ∧ psi δ t ≤ 1 + δ := by
  rw [psi_def]
  dsimp only
  refine ⟨integral_nonneg fun s ↦ mul_nonneg (abs_nonneg _) (betaScaled_nonneg hδ s), ?_⟩
  calc
    ∫ s : ℝ, |t - s| * betaScaled δ s
        ≤ ∫ s : ℝ, (1 + δ) * betaScaled δ s := by
      refine integral_mono (integrable_abs_sub_mul_betaScaled hδ t)
        ((integrable_betaScaled hδ).const_mul (1 + δ)) fun s ↦ ?_
      by_cases hs : δ ≤ |s|
      · rw [betaScaled_eq_zero_of_le_abs hδ hs, mul_zero, mul_zero]
      · push Not at hs
        have htri : |t - s| ≤ 1 + δ := by
          calc
            |t - s| ≤ |t| + |s| := abs_sub t s
            _ ≤ 1 + δ := by linarith
        exact mul_le_mul_of_nonneg_right htri (betaScaled_nonneg hδ s)
    _ = 1 + δ := by
      rw [integral_const_mul, integral_betaScaled hδ, mul_one]

/-- Derivative of `psi δ` equals `1` on `t > δ` and `-1` on `t < -δ`. -/
private theorem mul_deriv_psi_eq_abs_of_gt {δ t : ℝ} (hδ : 0 < δ) (ht : δ < |t|) :
    t * deriv (psi δ) t = |t| := by
  rcases lt_or_gt_of_ne (by
      intro h0
      rw [h0, abs_zero] at ht
      linarith : t ≠ 0) with ht0 | ht0
  · rw [abs_of_neg ht0] at ht ⊢
    have hfeq : psi δ =ᶠ[𝓝 t] fun x : ℝ ↦ -x :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds (by linarith : t < -δ)) fun x hx ↦ by
        rw [mem_Iio] at hx
        have hx' : δ ≤ |x| := by rw [abs_of_neg (by linarith)]; linarith
        rw [psi_eq_abs_of_le hδ hx', abs_of_neg (by linarith)]
    rw [hfeq.deriv_eq, (hasDerivAt_neg t).deriv]
    ring
  · rw [abs_of_pos ht0] at ht ⊢
    have hfeq : psi δ =ᶠ[𝓝 t] fun x : ℝ ↦ x :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun x hx ↦ by
        rw [mem_Ioi] at hx
        have hx' : δ ≤ |x| := by rw [abs_of_pos (by linarith)]; linarith
        rw [psi_eq_abs_of_le hδ hx', abs_of_pos (by linarith)]
    rw [hfeq.deriv_eq, (hasDerivAt_id' t).deriv, mul_one]

/-! ### 4. Spherical function $\phi_\delta = \psi_\delta \circ z$
(`eq:hess-phi`–`eq:hess-concave`) -/

/-- The smooth spherical function $\phi_\delta = \psi_\delta \circ z$ on $S^2$. -/
def phi (δ : ℝ) (x : S2) : ℝ := psi δ (zHeight x)

/-- Definitional unfolding of `phi`. -/
theorem phi_def (δ : ℝ) : phi δ = fun x : S2 ↦ psi δ (zHeight x) := by
  ext x
  rw [phi]

/-- `phi δ` is smooth on $S^2$ for every `δ > 0`. -/
theorem contMDiff_phi {δ : ℝ} (hδ : 0 < δ) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (phi δ) := by
  rw [phi_def]
  exact (contDiff_psi hδ).contMDiff.comp contMDiff_zHeight

/-- Global range bound $0 \le \phi_\delta(x) \le 1 + \delta$ on $S^2$. -/
theorem phi_nonneg_and_le {δ : ℝ} (hδ : 0 < δ) (x : S2) :
    0 ≤ phi δ x ∧ phi δ x ≤ 1 + δ := by
  rw [phi_def]
  exact psi_nonneg_and_le hδ (abs_zHeight_le_one x)

/-- Hessian formula for $\phi_\delta = \psi_\delta \circ z$ (`eq:hess-phi`). -/
theorem hessian_phi_eq {δ : ℝ} (hδ : 0 < δ) (x : S2) (u v : TangentSpace (𝓡 2) x) :
    TauCeti.Manifold.hessian (𝓡 2) (phi δ) x u v =
      deriv (deriv (psi δ)) (zHeight x) *
          mvfderiv (𝓡 2) zHeight x u * mvfderiv (𝓡 2) zHeight x v -
        zHeight x * deriv (psi δ) (zHeight x) * hRound.inner x u v := by
  have hpsi2 : ContDiffAt ℝ 2 (psi δ) (zHeight x) :=
    ((contDiff_psi hδ).of_le (by simp)).contDiffAt
  have hz2 : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 zHeight x :=
    (contMDiff_zHeight.of_le (by simp)).contMDiffAt
  change TauCeti.Manifold.hessian (𝓡 2) (psi δ ∘ zHeight) x u v = _
  rw [TauCeti.Manifold.hessian_comp hpsi2 hz2 u v, hessian_zHeight]
  ring

/-- Global gradient bound $|\nabla \phi_\delta| \le 1$ (`eq:hess-global-bounds`). -/
theorem norm_mgradient_phi_le_one {δ : ℝ} (hδ : 0 < δ) (x : S2) :
    ‖TauCeti.Manifold.mgradient (𝓡 2) (phi δ) x‖ ≤ 1 := by
  have hpsi_diff : DifferentiableAt ℝ (psi δ) (zHeight x) :=
    (contDiff_psi hδ).differentiable (by simp) (zHeight x)
  have hz_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ) zHeight x :=
    contMDiff_zHeight.mdifferentiable (by simp) x
  change ‖TauCeti.Manifold.mgradient (𝓡 2) (psi δ ∘ zHeight) x‖ ≤ 1
  rw [TauCeti.Manifold.mgradient_comp_deriv hpsi_diff hz_diff, norm_smul, Real.norm_eq_abs]
  have h1 := abs_deriv_psi_le_one hδ (zHeight x)
  have h2 := norm_mgradient_zHeight_le_one x
  nlinarith [abs_nonneg (deriv (psi δ) (zHeight x)),
    norm_nonneg (TauCeti.Manifold.mgradient (𝓡 2) zHeight x)]

/-- Global Hessian bounds (`eq:hess-global-bounds`):
$-h \le \mathrm{Hess}_h \phi_\delta \le (C_\beta / \delta) h$. -/
theorem hessian_phi_global_bounds {δ : ℝ} (hδ : 0 < δ) (x : S2) (v : TangentSpace (𝓡 2) x) :
    -hRound.inner x v v ≤ TauCeti.Manifold.hessian (𝓡 2) (phi δ) x v v ∧
      TauCeti.Manifold.hessian (𝓡 2) (phi δ) x v v ≤ (cBeta / δ) * hRound.inner x v v := by
  rw [hessian_phi_eq hδ x v v]
  have hh_nonneg : 0 ≤ hRound.inner x v v := by
    rw [hRound_inner]
    exact real_inner_self_nonneg
  have hdz_sq : mvfderiv (𝓡 2) zHeight x v ^ 2 ≤ hRound.inner x v v :=
    sq_mvfderiv_zHeight_le x v
  have hdd := deriv_deriv_psi_bounds hδ (zHeight x)
  have hz_d_nonneg : 0 ≤ zHeight x * deriv (psi δ) (zHeight x) :=
    mul_deriv_psi_nonneg hδ (zHeight x)
  have hz_d_le_one : zHeight x * deriv (psi δ) (zHeight x) ≤ 1 := by
    have h1 := abs_zHeight_le_one x
    have h2 := abs_deriv_psi_le_one hδ (zHeight x)
    have habs : |zHeight x * deriv (psi δ) (zHeight x)| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (zHeight x), abs_nonneg (deriv (psi δ) (zHeight x))]
    exact (abs_le.mp habs).2
  have hterm1_nonneg :
      0 ≤ deriv (deriv (psi δ)) (zHeight x) *
        mvfderiv (𝓡 2) zHeight x v * mvfderiv (𝓡 2) zHeight x v := by
    rw [mul_assoc, ← sq]
    exact mul_nonneg hdd.1 (sq_nonneg _)
  have hterm1_le :
      deriv (deriv (psi δ)) (zHeight x) *
        mvfderiv (𝓡 2) zHeight x v * mvfderiv (𝓡 2) zHeight x v ≤
        (cBeta / δ) * hRound.inner x v v := by
    rw [mul_assoc, ← sq]
    calc
      deriv (deriv (psi δ)) (zHeight x) * mvfderiv (𝓡 2) zHeight x v ^ 2
          ≤ (cBeta / δ) * mvfderiv (𝓡 2) zHeight x v ^ 2 :=
        mul_le_mul_of_nonneg_right hdd.2 (sq_nonneg _)
      _ ≤ (cBeta / δ) * hRound.inner x v v :=
        mul_le_mul_of_nonneg_left hdz_sq (div_nonneg cBeta_pos.le hδ.le)
  constructor <;> nlinarith

/-- Away from the equatorial band (`δ < |zHeight x|`), $\mathrm{Hess}_h \phi_\delta = -|z| h$
(`eq:hess-concave`). -/
theorem hessian_phi_eq_of_abs_gt {δ : ℝ} (hδ : 0 < δ) {x : S2} (hx : δ < |zHeight x|)
    (u v : TangentSpace (𝓡 2) x) :
    TauCeti.Manifold.hessian (𝓡 2) (phi δ) x u v = -|zHeight x| * hRound.inner x u v := by
  rw [hessian_phi_eq hδ x u v, deriv_deriv_psi_eq hδ,
    betaScaled_eq_zero_of_le_abs hδ hx.le, mul_deriv_psi_eq_abs_of_gt hδ hx]
  ring

/-- Concavity inequality on `{|z| > δ}` (`eq:hess-concave`):
$\mathrm{Hess}_h \phi_\delta(v, v) \le -\delta h(v, v)$. -/
theorem hessian_phi_le_of_abs_gt {δ : ℝ} (hδ : 0 < δ) {x : S2} (hx : δ < |zHeight x|)
    (v : TangentSpace (𝓡 2) x) :
    TauCeti.Manifold.hessian (𝓡 2) (phi δ) x v v ≤ -δ * hRound.inner x v v := by
  rw [hessian_phi_eq_of_abs_gt hδ hx v v]
  have hh_nonneg : 0 ≤ hRound.inner x v v := by
    rw [hRound_inner]
    exact real_inner_self_nonneg
  nlinarith

/-! ### 5. Equatorial band area and slab volume (`eq:band-area`, `eq:S0`, `eq:S0-volume`) -/

/-- The closed equatorial band $E_\delta = \{x \in S^2 \mid |z(x)| \le \delta\}$. -/
def bandSet (δ : ℝ) : Set S2 := {x : S2 | |zHeight x| ≤ δ}

/-- Definitional unfolding of `bandSet`. -/
theorem bandSet_def (δ : ℝ) : bandSet δ = {x : S2 | |zHeight x| ≤ δ} := by
  rw [bandSet]

/-- Membership characterization for `bandSet`. -/
@[simp]
theorem mem_bandSet {δ : ℝ} {x : S2} : x ∈ bandSet δ ↔ |zHeight x| ≤ δ := by
  rw [bandSet_def, mem_ofPred_eq]

/-- `bandSet δ` is closed in $S^2$. -/
theorem isClosed_bandSet (δ : ℝ) : IsClosed (bandSet δ) := by
  rw [bandSet_def]
  exact isClosed_le continuous_zHeight.abs continuous_const

/-- `bandSet δ` is Borel measurable in $S^2$. -/
theorem measurableSet_bandSet (δ : ℝ) : MeasurableSet (bandSet δ) :=
  (isClosed_bandSet δ).measurableSet

/-- The union of equatorial slabs $\Sigma_\delta = (E_\delta \times S^2) \cup (S^2 \times E_\delta)$
(`eq:S0`). -/
def sigmaSlab (δ : ℝ) : Set M :=
  (bandSet δ ×ˢ Set.univ) ∪ (Set.univ ×ˢ bandSet δ)

/-- Definitional unfolding of `sigmaSlab`. -/
theorem sigmaSlab_def (δ : ℝ) :
    sigmaSlab δ = (bandSet δ ×ˢ Set.univ) ∪ (Set.univ ×ˢ bandSet δ) := by
  rw [sigmaSlab]

/-- Membership characterization for `sigmaSlab`. -/
@[simp]
theorem mem_sigmaSlab {δ : ℝ} {p : M} :
    p ∈ sigmaSlab δ ↔ |zHeight p.1| ≤ δ ∨ |zHeight p.2| ≤ δ := by
  rw [sigmaSlab_def]
  simp

/-- Complement characterization for `sigmaSlab`. -/
theorem notMem_sigmaSlab_iff {δ : ℝ} {p : M} :
    p ∉ sigmaSlab δ ↔ δ < |zHeight p.1| ∧ δ < |zHeight p.2| := by
  rw [mem_sigmaSlab, not_or, not_le, not_le]

/-- `sigmaSlab δ` is closed in $M = S^2 \times S^2$. -/
theorem isClosed_sigmaSlab (δ : ℝ) : IsClosed (sigmaSlab δ) := by
  rw [sigmaSlab_def]
  exact ((isClosed_bandSet δ).prod isClosed_univ).union (isClosed_univ.prod (isClosed_bandSet δ))

/-- The complement `(sigmaSlab δ)ᶜ` is open in $M$. -/
theorem isOpen_compl_sigmaSlab (δ : ℝ) : IsOpen (sigmaSlab δ)ᶜ :=
  (isClosed_sigmaSlab δ).isOpen_compl

/-- `sigmaSlab δ` is Borel measurable in $M$. -/
theorem measurableSet_sigmaSlab (δ : ℝ) : MeasurableSet (sigmaSlab δ) :=
  (isClosed_sigmaSlab δ).measurableSet

/-- Monotonicity of `sigmaSlab` in the band half-width $\delta$. -/
theorem sigmaSlab_mono {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) : sigmaSlab δ₁ ⊆ sigmaSlab δ₂ := by
  intro p hp
  rw [mem_sigmaSlab] at hp ⊢
  exact hp.imp (fun h1 ↦ h1.trans h) (fun h2 ↦ h2.trans h)

/-- For $\delta < 1$, the base point $q = (N, N)$ lies outside $\Sigma_\delta$. -/
theorem qBase_notMem_sigmaSlab {δ : ℝ} (hδ : δ < 1) : qBase ∉ sigmaSlab δ := by
  rw [notMem_sigmaSlab_iff]
  simp [hδ]

private theorem measurePreserving_ofWithMetric_hRound :
    MeasurePreserving (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric hRound → S2)
      (TauCeti.riemannianVolume (𝓡 2) (TauCeti.WithMetric hRound))
      (TauCeti.riemannianVolume (𝓡 2) S2) := by
  let Ψ : TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) (TauCeti.WithMetric hRound) S2 :=
    { toDiffeomorph := TauCeti.WithMetric.diffeomorph hRound ∞
      inner_mfderiv' := fun x v w ↦ by
        rw [TauCeti.WithMetric.coe_diffeomorph, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.inner_def,
          hRound_inner, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply] }
  have hmp := Ψ.measurePreserving_riemannianVolume
  rw [show (Ψ : TauCeti.WithMetric hRound → S2) = TauCeti.WithMetric.ofWithMetric from
    funext fun x ↦ by
      change (TauCeti.WithMetric.diffeomorph hRound ∞) x = TauCeti.WithMetric.ofWithMetric x
      rw [TauCeti.WithMetric.coe_diffeomorph]] at hmp
  exact hmp

private theorem riemannianSetVol_hRound_eq_real {S : Set S2} (hS : MeasurableSet S) :
    riemannianSetVol hRound S = (TauCeti.riemannianVolume (𝓡 2) S2).real S := by
  rw [riemannianSetVol_def, Measure.real_def]
  have hpre : TauCeti.WithMetric.toWithMetric hRound '' S =
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric hRound → S2) ⁻¹' S := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x.ofWithMetric, hx, TauCeti.WithMetric.toWithMetric_ofWithMetric hRound x⟩
  rw [hpre, measurePreserving_ofWithMetric_hRound.measure_preimage hS.nullMeasurableSet]

private theorem measurePreserving_ofWithMetric_g0 :
    MeasurePreserving (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g0 → M)
      (TauCeti.riemannianVolume I_M (TauCeti.WithMetric g0))
      (TauCeti.riemannianVolume I_M M) := by
  let Ψ : TauCeti.RiemannianIsometry I_M I_M (TauCeti.WithMetric g0) M :=
    { toDiffeomorph := TauCeti.WithMetric.diffeomorph g0 ∞
      inner_mfderiv' := fun x v w ↦ by
        rw [TauCeti.WithMetric.coe_diffeomorph, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.inner_def,
          g0_inner_eq_inner, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply] }
  have hmp := Ψ.measurePreserving_riemannianVolume
  rw [show (Ψ : TauCeti.WithMetric g0 → M) = TauCeti.WithMetric.ofWithMetric from
    funext fun x ↦ by
      change (TauCeti.WithMetric.diffeomorph g0 ∞) x = TauCeti.WithMetric.ofWithMetric x
      rw [TauCeti.WithMetric.coe_diffeomorph]] at hmp
  exact hmp

private theorem riemannianSetVol_g0_eq_real {S : Set M} (hS : MeasurableSet S) :
    riemannianSetVol g0 S = (TauCeti.riemannianVolume I_M M).real S := by
  rw [riemannianSetVol_def, Measure.real_def]
  have hpre : TauCeti.WithMetric.toWithMetric g0 '' S =
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g0 → M) ⁻¹' S := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x.ofWithMetric, hx, TauCeti.WithMetric.toWithMetric_ofWithMetric g0 x⟩
  rw [hpre, measurePreserving_ofWithMetric_g0.measure_preimage hS.nullMeasurableSet]

private theorem riemannianSetVol_hRound_bandSet {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    riemannianSetVol hRound (bandSet δ) = TauCeti.roundSphereVolume 1 * (2 * δ) := by
  rw [riemannianSetVol_hRound_eq_real (measurableSet_bandSet δ),
    ← integral_indicator_one (measurableSet_bandSet δ)]
  have hfun : (bandSet δ).indicator (1 : S2 → ℝ) =
      fun x : S2 ↦ (Set.Icc (-δ) δ).indicator (fun _ : ℝ ↦ (1 : ℝ))
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (Npole : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    ext x
    by_cases hx : x ∈ bandSet δ
    · have hx' : ⟪(x : EuclideanSpace ℝ (Fin 3)), (Npole : EuclideanSpace ℝ (Fin 3))⟫_ℝ ∈
          Set.Icc (-δ) δ := by
        rw [← zHeight_eq_inner_Npole, mem_Icc, ← abs_le]
        exact mem_bandSet.mp hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      rfl
    · have hx' : ⟪(x : EuclideanSpace ℝ (Fin 3)), (Npole : EuclideanSpace ℝ (Fin 3))⟫_ℝ ∉
          Set.Icc (-δ) δ := by
        rw [← zHeight_eq_inner_Npole, mem_Icc, ← abs_le]
        exact fun h ↦ hx (mem_bandSet.mpr h)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hfun, TauCeti.integral_comp_inner_riemannianVolume (n := 2) (by decide : 1 ≤ 2) Npole]
  simp only [Nat.reduceSub, pow_one, smul_eq_mul]
  congr 1
  let a : ℝ := Real.arccos δ
  let b : ℝ := Real.arccos (-δ)
  have ha0 : 0 ≤ a := Real.arccos_nonneg δ
  have hbpi : b ≤ Real.pi := Real.arccos_le_pi (-δ)
  have hab : a ≤ b := Real.arccos_le_arccos (by linarith)
  have hcongr : Set.EqOn
      (fun r : ℝ ↦ Real.sin r * (Set.Icc (-δ) δ).indicator (fun _ : ℝ ↦ (1 : ℝ)) (Real.cos r))
      ((Set.Icc a b).indicator Real.sin) (Set.Ioo 0 Real.pi) := by
    intro r hr
    have hiff : Real.cos r ∈ Set.Icc (-δ) δ ↔ r ∈ Set.Icc a b := by
      rw [mem_Icc, mem_Icc]
      constructor
      · rintro ⟨hlo, hhi⟩
        have harc : Real.arccos (Real.cos r) = r := Real.arccos_cos hr.1.le hr.2.le
        exact ⟨by rw [← harc]; exact Real.arccos_le_arccos hhi,
          by rw [← harc]; exact Real.arccos_le_arccos hlo⟩
      · rintro ⟨hlo, hhi⟩
        have hcos_a : Real.cos a = δ := Real.cos_arccos (by linarith) hδ1
        have hcos_b : Real.cos b = -δ := Real.cos_arccos (by linarith) (by linarith)
        have hanti := Real.strictAntiOn_cos.antitoneOn
        have ha_mem : a ∈ Set.Icc 0 Real.pi := ⟨ha0, Real.arccos_le_pi δ⟩
        have hb_mem : b ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg (-δ), hbpi⟩
        have hr_mem : r ∈ Set.Icc 0 Real.pi := ⟨hr.1.le, hr.2.le⟩
        exact ⟨by rw [← hcos_b]; exact hanti hr_mem hb_mem hhi,
          by rw [← hcos_a]; exact hanti ha_mem hr_mem hlo⟩
    by_cases hmem : r ∈ Set.Icc a b
    · have hmem' : Real.cos r ∈ Set.Icc (-δ) δ := hiff.mpr hmem
      simp [hmem, hmem']
    · have hmem' : Real.cos r ∉ Set.Icc (-δ) δ := fun h ↦ hmem (hiff.mp h)
      simp [hmem, hmem']
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_indicator measurableSet_Icc]
  have hae : (Set.Ioo 0 Real.pi ∩ Set.Icc a b : Set ℝ) =ᵐ[volume] Set.Ioc a b := by
    have h1 : (Set.Ioo a b : Set ℝ) =ᵐ[volume] Set.Ioc a b := Ioo_ae_eq_Ioc
    have h2 : (Set.Ioo a b : Set ℝ) =ᵐ[volume] Set.Icc a b := Ioo_ae_eq_Icc
    have hsub1 : Set.Ioo a b ⊆ Set.Ioo 0 Real.pi ∩ Set.Icc a b := fun x hx ↦
      ⟨⟨lt_of_le_of_lt ha0 hx.1, lt_of_lt_of_le hx.2 hbpi⟩, ⟨hx.1.le, hx.2.le⟩⟩
    have hsub2 : Set.Ioo 0 Real.pi ∩ Set.Icc a b ⊆ Set.Icc a b := inter_subset_right
    have heq : (Set.Ioo 0 Real.pi ∩ Set.Icc a b : Set ℝ) =ᵐ[volume] Set.Ioo a b :=
      ae_eq_set.mpr
        ⟨measure_mono_null (Set.sdiff_subset_sdiff_left hsub2) (ae_eq_set.mp h2).2,
          measure_mono_null (sdiff_eq_empty.mpr hsub1 ▸ Subset.rfl) measure_empty⟩
    exact heq.trans h1
  rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hab, integral_sin]
  have hcos_a : Real.cos a = δ := Real.cos_arccos (by linarith) hδ1
  have hcos_b : Real.cos b = -δ := Real.cos_arccos (by linarith) (by linarith)
  rw [hcos_a, hcos_b]
  ring

/-- Total area of $(S^2, h)$ equals `2 * TauCeti.roundSphereVolume 1` (i.e. $4\pi$). -/
theorem riemannianTotalVol_hRound_eq :
    riemannianTotalVol hRound = TauCeti.roundSphereVolume 1 * 2 := by
  have huniv : bandSet 1 = Set.univ := by
    ext x
    simp [abs_zHeight_le_one x]
  have h := riemannianSetVol_hRound_bandSet (δ := 1) zero_le_one le_rfl
  rw [huniv, riemannianSetVol_univ, mul_one] at h
  exact h

/-- Equatorial band area ratio (`eq:band-area`):
$\mathrm{Area}(E_\delta, h) / \mathrm{Area}(S^2, h) = \delta$
for $0 \le \delta \le 1$. -/
theorem bandSet_volume_ratio {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    riemannianSetVol hRound (bandSet δ) / riemannianTotalVol hRound = δ := by
  rw [riemannianSetVol_hRound_bandSet hδ0 hδ1, riemannianTotalVol_hRound_eq]
  have hpos : TauCeti.roundSphereVolume 1 ≠ 0 := (TauCeti.roundSphereVolume_pos 1).ne'
  field_simp [hpos]

/-- Total volume of $(M, g_0) = (S^2 \times S^2, h \oplus h)$ equals the square of the area of
$(S^2, h)$. -/
theorem riemannianTotalVol_g0_eq :
    riemannianTotalVol g0 = riemannianTotalVol hRound * riemannianTotalVol hRound := by
  rw [← riemannianSetVol_univ g0, riemannianSetVol_g0_eq_real MeasurableSet.univ,
    TauCeti.Manifold.riemannianVolume_prod, Measure.real_def, ← univ_prod_univ,
    Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
    ← riemannianSetVol_hRound_eq_real MeasurableSet.univ, riemannianSetVol_univ]

/-- Slab volume ratio (`eq:S0-volume`):
$\mathrm{Vol}(\Sigma_\delta, g_0) / \mathrm{Vol}(M, g_0) = 2\delta - \delta^2$
for $0 \le \delta \le 1$. -/
theorem sigmaSlab_volume_ratio {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    riemannianSetVol g0 (sigmaSlab δ) / riemannianTotalVol g0 = 2 * δ - δ ^ 2 := by
  let μ := TauCeti.riemannianVolume (𝓡 2) S2
  have _ : IsFiniteMeasure μ := TauCeti.isFiniteMeasure_riemannianVolume_sphere
  let E := bandSet δ
  have hE : MeasurableSet E := measurableSet_bandSet δ
  let A : Set M := E ×ˢ Set.univ
  let B : Set M := Set.univ ×ˢ E
  have hB : MeasurableSet B := MeasurableSet.univ.prod hE
  have hAB : A ∩ B = E ×ˢ E := by
    ext p
    simp [A, B]
  have hadd : (μ.prod μ) (sigmaSlab δ) + (μ.prod μ) (E ×ˢ E) =
      (μ.prod μ) A + (μ.prod μ) B := by
    rw [sigmaSlab_def, ← hAB]
    exact measure_union_add_inter A hB
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  have hS : riemannianSetVol g0 (sigmaSlab δ) = ((μ.prod μ) (sigmaSlab δ)).toReal := by
    rw [riemannianSetVol_g0_eq_real (measurableSet_sigmaSlab δ),
      TauCeti.Manifold.riemannianVolume_prod, Measure.real_def]
  have hEreal : riemannianSetVol hRound E = (μ E).toReal := by
    rw [riemannianSetVol_hRound_eq_real hE, Measure.real_def]
  have hUreal : riemannianTotalVol hRound = (μ Set.univ).toReal := by
    rw [← riemannianSetVol_univ hRound, riemannianSetVol_hRound_eq_real MeasurableSet.univ,
      Measure.real_def]
  have hvol_eq : riemannianSetVol g0 (sigmaSlab δ) =
      2 * riemannianSetVol hRound E * riemannianTotalVol hRound -
        riemannianSetVol hRound E ^ 2 := by
    rw [hS, hEreal, hUreal]
    linarith
  have htot_pos : riemannianTotalVol hRound ≠ 0 := (riemannianTotalVol_pos hRound).ne'
  have hratio : riemannianSetVol hRound E / riemannianTotalVol hRound = δ :=
    bandSet_volume_ratio hδ0 hδ1
  rw [hvol_eq, riemannianTotalVol_g0_eq]
  have halg :
      (2 * riemannianSetVol hRound E * riemannianTotalVol hRound -
          riemannianSetVol hRound E ^ 2) /
        (riemannianTotalVol hRound * riemannianTotalVol hRound) =
      2 * (riemannianSetVol hRound E / riemannianTotalVol hRound) -
        (riemannianSetVol hRound E / riemannianTotalVol hRound) ^ 2 := by
    field_simp [htot_pos]
  rw [halg, hratio]

/-- Strict slab volume upper bound (`eq:S0-volume`):
$\mathrm{Vol}(\Sigma_\delta, g_0) / \mathrm{Vol}(M, g_0) < 2\delta$
for $0 < \delta \le 1$. -/
theorem sigmaSlab_volume_ratio_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    riemannianSetVol g0 (sigmaSlab δ) / riemannianTotalVol g0 < 2 * δ := by
  rw [sigmaSlab_volume_ratio hδ0.le hδ1]
  nlinarith

/-! ### 6. Conformal factor $u_{a,\delta}$ and base metric $\bar g_{a,\delta}$
(`eq:u-def`–`prop:base-conformal`) -/

/-- The separated conformal factor $u_{a,\delta}(x, y) = a(\phi_\delta(x) + \phi_\delta(y))$
(`eq:u-def`). -/
def uFunc (a δ : ℝ) (p : M) : ℝ := a * (phi δ p.1 + phi δ p.2)

/-- Definitional unfolding of `uFunc`. -/
theorem uFunc_def (a δ : ℝ) : uFunc a δ = fun p : M ↦ a * (phi δ p.1 + phi δ p.2) := by
  ext p
  rw [uFunc]

/-- `uFunc a δ` is smooth on $M$ for every `δ > 0`. -/
theorem contMDiff_uFunc {a δ : ℝ} (hδ : 0 < δ) : ContMDiff I_M 𝓘(ℝ) ∞ (uFunc a δ) := by
  rw [uFunc_def]
  exact contMDiff_const.mul
    (((contMDiff_phi hδ).comp contMDiff_fst).add ((contMDiff_phi hδ).comp contMDiff_snd))

/-- Nonnegativity of `uFunc a δ` for `a ≥ 0` and `δ > 0`. -/
theorem uFunc_nonneg {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (p : M) : 0 ≤ uFunc a δ p := by
  rw [uFunc_def]
  exact mul_nonneg ha (add_nonneg (phi_nonneg_and_le hδ p.1).1 (phi_nonneg_and_le hδ p.2).1)

/-- Uniform upper bound $u_{a,\delta}(p) \le 2 a (1 + \delta)$ for `a ≥ 0` and `δ > 0`. -/
theorem uFunc_le {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (p : M) :
    uFunc a δ p ≤ 2 * a * (1 + δ) := by
  rw [uFunc_def]
  have h1 := (phi_nonneg_and_le hδ p.1).2
  have h2 := (phi_nonneg_and_le hδ p.2).2
  nlinarith

/-- Global gradient norm-squared bound (`eq:u-global`): $|\nabla u_{a,\delta}|^2 \le 2 a^2$. -/
theorem norm_sq_mgradient_uFunc_le {a δ : ℝ} (hδ : 0 < δ) (p : M) :
    ‖TauCeti.Manifold.mgradient I_M (uFunc a δ) p‖ ^ 2 ≤ 2 * a ^ 2 := by
  have heq : uFunc a δ = fun q : M ↦ (a • phi δ) q.1 + (a • phi δ) q.2 := by
    ext q
    rw [uFunc_def]
    simp [smul_eq_mul, mul_add]
  have hdiff : MDifferentiable (𝓡 2) 𝓘(ℝ) (a • phi δ) :=
    (contMDiff_const.mul (contMDiff_phi hδ)).mdifferentiable (by simp)
  rw [heq, norm_sq_mgradient_add_prod (hdiff p.1) (hdiff p.2),
    TauCeti.Manifold.mgradient_smul, Pi.smul_apply, Pi.smul_apply,
    norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  have h1 := norm_mgradient_phi_le_one hδ p.1
  have h2 := norm_mgradient_phi_le_one hδ p.2
  have hs1 : ‖TauCeti.Manifold.mgradient (𝓡 2) (phi δ) p.1‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (TauCeti.Manifold.mgradient (𝓡 2) (phi δ) p.1)]
  have hs2 : ‖TauCeti.Manifold.mgradient (𝓡 2) (phi δ) p.2‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (TauCeti.Manifold.mgradient (𝓡 2) (phi δ) p.2)]
  nlinarith [sq_nonneg a]

/-- Global Hessian and gradient bounds for `uFunc a δ` (`eq:u-global`):
$-a g_0 \le \mathrm{Hess}_{g_0} u_{a,\delta} \le (a C_\beta / \delta) g_0$ and
$|\nabla u_{a,\delta}|^2 \le 2 a^2$. -/
theorem hessian_uFunc_global {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (p : M)
    (v : TangentSpace I_M p) :
    -a * g0.inner p v v ≤ TauCeti.Manifold.hessian I_M (uFunc a δ) p v v ∧
      TauCeti.Manifold.hessian I_M (uFunc a δ) p v v ≤ (a * cBeta / δ) * g0.inner p v v ∧
      ‖TauCeti.Manifold.mgradient I_M (uFunc a δ) p‖ ^ 2 ≤ 2 * a ^ 2 := by
  have heq : uFunc a δ = fun q : M ↦ (a • phi δ) q.1 + (a • phi δ) q.2 := by
    ext q
    rw [uFunc_def]
    simp [smul_eq_mul, mul_add]
  have hphi2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (phi δ) := (contMDiff_phi hδ).of_le (by simp)
  have hsmul2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (a • phi δ) := contMDiff_const.mul hphi2
  set v₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
  set v₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
  have hhess : TauCeti.Manifold.hessian I_M (uFunc a δ) p v v =
      a * TauCeti.Manifold.hessian (𝓡 2) (phi δ) p.1 v₁ v₁ +
        a * TauCeti.Manifold.hessian (𝓡 2) (phi δ) p.2 v₂ v₂ := by
    rw [heq, hessian_add_prod hsmul2 hsmul2,
      TauCeti.Manifold.hessian_smul (𝓡 2) a hphi2,
      TauCeti.Manifold.hessian_smul (𝓡 2) a hphi2]
  have hb1 := hessian_phi_global_bounds hδ p.1 v₁
  have hb2 := hessian_phi_global_bounds hδ p.2 v₂
  rw [hhess, g0_inner]
  refine ⟨?_, ?_, norm_sq_mgradient_uFunc_le hδ p⟩
  · nlinarith
  · have hmul : (a * cBeta / δ) * (hRound.inner p.1 v₁ v₁ + hRound.inner p.2 v₂ v₂) =
        a * ((cBeta / δ) * hRound.inner p.1 v₁ v₁) +
          a * ((cBeta / δ) * hRound.inner p.2 v₂ v₂) := by ring
    rw [hmul]
    nlinarith

/-- Strict concavity of `uFunc a δ` on $M \setminus \Sigma_\delta$ (`eq:u-concave`):
$\mathrm{Hess}_{g_0} u_{a,\delta} \le -a \delta g_0$. -/
theorem hessian_uFunc_concave {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) {p : M}
    (hp : p ∉ sigmaSlab δ) (v : TangentSpace I_M p) :
    TauCeti.Manifold.hessian I_M (uFunc a δ) p v v ≤ -(a * δ) * g0.inner p v v := by
  have heq : uFunc a δ = fun q : M ↦ (a • phi δ) q.1 + (a • phi δ) q.2 := by
    ext q
    rw [uFunc_def]
    simp [smul_eq_mul, mul_add]
  have hphi2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (phi δ) := (contMDiff_phi hδ).of_le (by simp)
  have hsmul2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (a • phi δ) := contMDiff_const.mul hphi2
  set v₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
  set v₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
  have hhess : TauCeti.Manifold.hessian I_M (uFunc a δ) p v v =
      a * TauCeti.Manifold.hessian (𝓡 2) (phi δ) p.1 v₁ v₁ +
        a * TauCeti.Manifold.hessian (𝓡 2) (phi δ) p.2 v₂ v₂ := by
    rw [heq, hessian_add_prod hsmul2 hsmul2,
      TauCeti.Manifold.hessian_smul (𝓡 2) a hphi2,
      TauCeti.Manifold.hessian_smul (𝓡 2) a hphi2]
  obtain ⟨hp1, hp2⟩ := notMem_sigmaSlab_iff.mp hp
  have hb1 := hessian_phi_le_of_abs_gt hδ hp1 v₁
  have hb2 := hessian_phi_le_of_abs_gt hδ hp2 v₂
  rw [hhess, g0_inner]
  nlinarith

/-- The base conformal metric $\bar g_{a,\delta} = e^{2 u_{a,\delta}} g_0$ on $M = S^2 \times S^2$.
-/
def gBar (a δ : ℝ) (hδ : 0 < δ) :
    Bundle.ContMDiffRiemannianMetric I_M ∞ E_M (fun p : M ↦ TangentSpace I_M p) :=
  conformalMetric g0 (contMDiff_uFunc (a := a) hδ)

/-- Definitional unfolding of `gBar`. -/
theorem gBar_def (a δ : ℝ) (hδ : 0 < δ) :
    gBar a δ hδ = conformalMetric g0 (contMDiff_uFunc (a := a) hδ) := by
  rw [gBar]

private theorem g0_inner_self_of_orthonormal {p : M} {e₁ e₂ : TangentSpace I_M p}
    (he : Orthonormal ℝ ![e₁, e₂]) :
    g0.inner p e₁ e₁ = 1 ∧ g0.inner p e₂ e₂ = 1 := by
  have he1_norm : ‖e₁‖ = 1 := he.1 0
  have he2_norm : ‖e₂‖ = 1 := he.1 1
  exact ⟨by rw [g0_inner_eq_inner, real_inner_self_eq_norm_sq, he1_norm, one_pow],
    by rw [g0_inner_eq_inner, real_inner_self_eq_norm_sq, he2_norm, one_pow]⟩

/-- Strict positivity of sectional curvature for $\bar g_{a,\delta}$ on $M \setminus \Sigma_\delta$
(`prop:base-conformal`). -/
theorem sectionalCurvature_gBar_pos_of_notMem_sigmaSlab {a δ : ℝ} (ha : 0 < a) (haδ : a < δ)
    {p : M} (hp : p ∉ sigmaSlab δ) {u v : TangentSpace I_M p}
    (huv : LinearIndependent ℝ ![u, v]) :
    0 < (gBar a δ (ha.trans haδ)).sectionalCurvature p u v := by
  have hδ : 0 < δ := ha.trans haδ
  obtain ⟨e₁, e₂, he, _, hsec⟩ := exists_orthonormal_same_sectionalCurvature p huv
  rw [hsec (gBar a δ hδ), gBar_def]
  have hconf := exp_two_mul_sectionalCurvature_conformalMetric g0
    riemannianBundle_prod_sphere_eq_g0 (contMDiff_uFunc (a := a) hδ) p he
  have hg0_ge : 0 ≤ g0.sectionalCurvature p e₁ e₂ :=
    (sectionalCurvature_g0_bounds p he.linearIndependent).1
  obtain ⟨he1_inner, he2_inner⟩ := g0_inner_self_of_orthonormal he
  have hh1 : TauCeti.Manifold.hessian I_M (uFunc a δ) p e₁ e₁ ≤ -(a * δ) := by
    simpa [he1_inner] using hessian_uFunc_concave ha.le hδ hp e₁
  have hh2 : TauCeti.Manifold.hessian I_M (uFunc a δ) p e₂ e₂ ≤ -(a * δ) := by
    simpa [he2_inner] using hessian_uFunc_concave ha.le hδ hp e₂
  have hgrad_ge := gradient_plane_terms_ge (uFunc a δ) p e₁ e₂
  have hgrad_le := norm_sq_mgradient_uFunc_le (a := a) hδ p
  have hprod_pos : 0 < Real.exp (2 * uFunc a δ p) *
      (conformalMetric g0 (contMDiff_uFunc (a := a) hδ)).sectionalCurvature p e₁ e₂ := by
    rw [hconf]
    nlinarith
  exact pos_of_mul_pos_right hprod_pos (Real.exp_pos _).le

/-- Global sectional curvature lower bound for $\bar g_{a,\delta}$ (`eq:base-lower`). -/
theorem sectionalCurvature_gBar_ge {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (p : M) {u v : TangentSpace I_M p} (huv : LinearIndependent ℝ ![u, v]) :
    -(2 * a * cBeta / δ + 2 * a ^ 2) ≤ (gBar a δ hδ).sectionalCurvature p u v := by
  obtain ⟨e₁, e₂, he, _, hsec⟩ := exists_orthonormal_same_sectionalCurvature p huv
  rw [hsec (gBar a δ hδ), gBar_def]
  have hconf := exp_two_mul_sectionalCurvature_conformalMetric g0
    riemannianBundle_prod_sphere_eq_g0 (contMDiff_uFunc (a := a) hδ) p he
  have hg0_ge : 0 ≤ g0.sectionalCurvature p e₁ e₂ :=
    (sectionalCurvature_g0_bounds p he.linearIndependent).1
  obtain ⟨he1_inner, he2_inner⟩ := g0_inner_self_of_orthonormal he
  have hh1 : TauCeti.Manifold.hessian I_M (uFunc a δ) p e₁ e₁ ≤ a * cBeta / δ := by
    simpa [he1_inner] using (hessian_uFunc_global ha.le hδ p e₁).2.1
  have hh2 : TauCeti.Manifold.hessian I_M (uFunc a δ) p e₂ e₂ ≤ a * cBeta / δ := by
    simpa [he2_inner] using (hessian_uFunc_global ha.le hδ p e₂).2.1
  have hgrad_ge := gradient_plane_terms_ge (uFunc a δ) p e₁ e₂
  have hgrad_le := norm_sq_mgradient_uFunc_le (a := a) hδ p
  have hB_nonneg : 0 ≤ 2 * a * cBeta / δ + 2 * a ^ 2 := by
    have h1 : 0 ≤ 2 * a * cBeta / δ :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha.le) cBeta_pos.le) hδ.le
    nlinarith [sq_nonneg a]
  have hexp_ge : 1 ≤ Real.exp (2 * uFunc a δ p) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (uFunc_nonneg ha.le hδ p))
  have hprod_ge : -(2 * a * cBeta / δ + 2 * a ^ 2) ≤ Real.exp (2 * uFunc a δ p) *
      (conformalMetric g0 (contMDiff_uFunc (a := a) hδ)).sectionalCurvature p e₁ e₂ := by
    rw [hconf]
    have h2 : 2 * a * cBeta / δ = a * cBeta / δ + a * cBeta / δ := by ring
    linarith
  have hmul_le : Real.exp (2 * uFunc a δ p) * (-(2 * a * cBeta / δ + 2 * a ^ 2)) ≤
      Real.exp (2 * uFunc a δ p) *
        (conformalMetric g0 (contMDiff_uFunc (a := a) hδ)).sectionalCurvature p e₁ e₂ := by
    nlinarith
  exact le_of_mul_le_mul_left hmul_le (Real.exp_pos _)

/-- Global sectional curvature upper bound for $\bar g_{a,\delta}$ (`eq:base-upper`). -/
theorem sectionalCurvature_gBar_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (p : M) {u v : TangentSpace I_M p} (huv : LinearIndependent ℝ ![u, v]) :
    (gBar a δ hδ).sectionalCurvature p u v ≤ 1 + 2 * a + 2 * a ^ 2 := by
  obtain ⟨e₁, e₂, he, _, hsec⟩ := exists_orthonormal_same_sectionalCurvature p huv
  rw [hsec (gBar a δ hδ), gBar_def]
  have hconf := exp_two_mul_sectionalCurvature_conformalMetric g0
    riemannianBundle_prod_sphere_eq_g0 (contMDiff_uFunc (a := a) hδ) p he
  have hg0_le : g0.sectionalCurvature p e₁ e₂ ≤ 1 :=
    (sectionalCurvature_g0_bounds p he.linearIndependent).2
  obtain ⟨he1_inner, he2_inner⟩ := g0_inner_self_of_orthonormal he
  have hh1 : -a ≤ TauCeti.Manifold.hessian I_M (uFunc a δ) p e₁ e₁ := by
    simpa [he1_inner] using (hessian_uFunc_global ha.le hδ p e₁).1
  have hh2 : -a ≤ TauCeti.Manifold.hessian I_M (uFunc a δ) p e₂ e₂ := by
    simpa [he2_inner] using (hessian_uFunc_global ha.le hδ p e₂).1
  have hgrad_le := gradient_plane_terms_le (uFunc a δ) p he
  have hexp_ge : 1 ≤ Real.exp (2 * uFunc a δ p) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (uFunc_nonneg ha.le hδ p))
  have hprod_le : Real.exp (2 * uFunc a δ p) *
      (conformalMetric g0 (contMDiff_uFunc (a := a) hδ)).sectionalCurvature p e₁ e₂ ≤
      1 + 2 * a + 2 * a ^ 2 := by
    rw [hconf]
    nlinarith [sq_nonneg a]
  have hU_nonneg : 0 ≤ 1 + 2 * a + 2 * a ^ 2 := by nlinarith [sq_nonneg a]
  have hmul_le : Real.exp (2 * uFunc a δ p) *
      (conformalMetric g0 (contMDiff_uFunc (a := a) hδ)).sectionalCurvature p e₁ e₂ ≤
      Real.exp (2 * uFunc a δ p) * (1 + 2 * a + 2 * a ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul_le (Real.exp_pos _)

/-- Proposition (`prop:base-conformal`, `eq:base-lower`, `eq:base-upper`): if $0 < a < \delta$,
then $\bar g_{a,\delta} = e^{2 u_{a,\delta}} g_0$ has strictly positive sectional curvature on
$M \setminus \Sigma_\delta$, and globally satisfies
$-(2 a C_\beta / \delta + 2 a^2) \le \sec_{\bar g_{a,\delta}} \le 1 + 2 a + 2 a^2$. -/
theorem prop_base_conformal {a δ : ℝ} (ha : 0 < a) (haδ : a < δ)
    (p : M) {u v : TangentSpace I_M p} (huv : LinearIndependent ℝ ![u, v]) :
    (p ∉ sigmaSlab δ → 0 < (gBar a δ (ha.trans haδ)).sectionalCurvature p u v) ∧
      -(2 * a * cBeta / δ + 2 * a ^ 2) ≤ (gBar a δ (ha.trans haδ)).sectionalCurvature p u v ∧
      (gBar a δ (ha.trans haδ)).sectionalCurvature p u v ≤ 1 + 2 * a + 2 * a ^ 2 :=
  ⟨fun hp ↦ sectionalCurvature_gBar_pos_of_notMem_sigmaSlab ha haδ hp huv,
    sectionalCurvature_gBar_ge ha (ha.trans haδ) p huv,
    sectionalCurvature_gBar_le ha (ha.trans haδ) p huv⟩

end Papers.arxiv_2608_20888
