module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runkai Feng, Jie Shen, Haijun Yu, "Fast
   Jacobi Spectral Methods and Closure Approximations for the Homogeneous FENE Model of Complex
   Fluids", arXiv:2602.07752, https://arxiv.org/abs/2602.07752. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.WeightedSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for the Homogeneous 3D FENE Fokker–Planck Model

Defines the canonical configuration domain $\Omega = B(0, 1) \subset \mathbb{R}^3$, the singular
weight $w_s(\bm{q}) = (1 - |\bm{q}|^2)^s$, the weighted spaces $L^2_s(\Omega)$ and
$H^1_s(\Omega)$ via `WeightedSobolev.WeightedH1`, the FENE elastic potential, equilibrium
distributions, the Shen stability threshold $\gamma(s)$ and dissipation factor $\beta(\gamma)$,
and the semi-implicit BDF2 variational scheme from Sections 2–3 of Feng, Shen, and Yu
(`arXiv:2602.07752`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07752

open MeasureTheory Set TopologicalSpace WeightedSobolev
open scoped ContDiff InnerProductSpace Matrix Real Topology

/-! ### Configuration Space, Weight, and Weighted Function Spaces -/

/-- Three-dimensional configuration space $\mathbb{R}^3$ for dumbbell orientation vectors. -/
abbrev ConfigSpace : Type := EuclideanSpace ℝ (Fin 3)

/-- The open unit ball $\Omega = \{\bm{q} \in \mathbb{R}^3 : |\bm{q}| < 1\}$ (having the same
Lebesgue integrals as the closed unit ball in Section 2). -/
def unitBall : Opens ConfigSpace :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Carrier set of `unitBall`. -/
@[simp] theorem unitBall_coe : (unitBall : Set ConfigSpace) = Metric.ball (0 : ConfigSpace) 1 := by
  rfl

/-- Membership in `unitBall` is equivalent to `‖q‖ < 1`. -/
@[simp] theorem mem_unitBall_iff {q : ConfigSpace} : q ∈ unitBall ↔ ‖q‖ < 1 := by
  simp [unitBall, Metric.mem_ball, dist_zero_right]

/-- The FENE boundary weight $w_s(\bm{q}) = (1 - |\bm{q}|^2)^s$. -/
def feneWeight (s : ℝ) (q : ConfigSpace) : ℝ :=
  (1 - ‖q‖ ^ 2) ^ s

/-- Defining formula for `feneWeight`. -/
theorem feneWeight_def (s : ℝ) (q : ConfigSpace) :
    feneWeight s q = (1 - ‖q‖ ^ 2) ^ s := by
  rfl

/-- On `unitBall`, `0 < 1 - ‖q‖ ^ 2`. -/
theorem one_sub_norm_sq_pos {q : ConfigSpace} (hq : q ∈ unitBall) : 0 < 1 - ‖q‖ ^ 2 := by
  have h1 : ‖q‖ < 1 := mem_unitBall_iff.mp hq
  have h0 : 0 ≤ ‖q‖ := norm_nonneg q
  nlinarith

/-- On `unitBall`, `1 - ‖q‖ ^ 2 ≤ 1`. -/
theorem one_sub_norm_sq_le_one (q : ConfigSpace) : 1 - ‖q‖ ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg ‖q‖]

/-- On `unitBall`, the weight `feneWeight s q` is strictly positive for every exponent `s : ℝ`. -/
theorem feneWeight_pos {s : ℝ} {q : ConfigSpace} (hq : q ∈ unitBall) : 0 < feneWeight s q :=
  Real.rpow_pos_of_pos (one_sub_norm_sq_pos hq) s

/-- On `unitBall`, `feneWeight s q` is nonnegative. -/
theorem feneWeight_nonneg {s : ℝ} {q : ConfigSpace} (hq : q ∈ unitBall) : 0 ≤ feneWeight s q :=
  (feneWeight_pos hq).le

/-- For `0 ≤ s` and `q ∈ unitBall`, `feneWeight s q ≤ 1`. -/
theorem feneWeight_le_one {s : ℝ} (hs : 0 ≤ s) {q : ConfigSpace} (hq : q ∈ unitBall) :
    feneWeight s q ≤ 1 :=
  Real.rpow_le_one (one_sub_norm_sq_pos hq).le (one_sub_norm_sq_le_one q) hs

/-- Monotonicity of `feneWeight` in the exponent on `unitBall`: if `s₁ ≤ s₂`, then
`w_{s₂}(q) ≤ w_{s₁}(q)`. -/
theorem feneWeight_le_feneWeight {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {q : ConfigSpace} (hq : q ∈ unitBall) :
    feneWeight s₂ q ≤ feneWeight s₁ q :=
  Real.rpow_le_rpow_of_exponent_ge (one_sub_norm_sq_pos hq) (one_sub_norm_sq_le_one q) h

/-- Additive law for `feneWeight` on `unitBall`. -/
theorem feneWeight_add {s₁ s₂ : ℝ} {q : ConfigSpace} (hq : q ∈ unitBall) :
    feneWeight (s₁ + s₂) q = feneWeight s₁ q * feneWeight s₂ q :=
  Real.rpow_add (one_sub_norm_sq_pos hq) s₁ s₂

/-- Dividing `feneWeight s q` by `1 - ‖q‖ ^ 2` gives `feneWeight (s - 1) q` on `unitBall`. -/
theorem feneWeight_div_one_sub_norm_sq {s : ℝ} {q : ConfigSpace} (hq : q ∈ unitBall) :
    feneWeight s q / (1 - ‖q‖ ^ 2) = feneWeight (s - 1) q := by
  have hpos : 0 < 1 - ‖q‖ ^ 2 := one_sub_norm_sq_pos hq
  rw [feneWeight_def, feneWeight_def, Real.rpow_sub hpos, Real.rpow_one]

/-- `feneWeight s` is measurable on `ConfigSpace`. -/
theorem measurable_feneWeight (s : ℝ) : Measurable (feneWeight s) := by
  unfold feneWeight
  exact (measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const s

/-- `feneWeight s` is a.e. measurable with respect to `volume`. -/
theorem aemeasurable_feneWeight (s : ℝ) : AEMeasurable (feneWeight s) volume :=
  (measurable_feneWeight s).aemeasurable

/-- `feneWeight s` is strictly positive almost everywhere on `unitBall`. -/
theorem ae_pos_feneWeight (s : ℝ) :
    ∀ᵐ q ∂volume.restrict (unitBall : Set ConfigSpace), 0 < feneWeight s q := by
  filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
  exact feneWeight_pos hq

/-- `feneWeight s` is continuous on `unitBall`. -/
theorem continuousOn_feneWeight (s : ℝ) : ContinuousOn (feneWeight s) unitBall := by
  intro q hq
  exact ((continuous_const.sub (continuous_norm.pow 2)).continuousWithinAt).rpow_const
    (Or.inl (one_sub_norm_sq_pos hq).ne')

/-- `(feneWeight s)⁻¹` is continuous on `unitBall`, hence locally integrable on `unitBall`. -/
theorem locallyIntegrableOn_feneWeight_inv (s : ℝ) :
    LocallyIntegrableOn (fun q ↦ (feneWeight s q)⁻¹) unitBall volume := by
  refine ContinuousOn.locallyIntegrableOn ?_ unitBall.isOpen.measurableSet
  exact (continuousOn_feneWeight s).inv₀ (fun q hq ↦ (feneWeight_pos hq).ne')

/-- `feneWeight s` is locally integrable on `unitBall`. -/
theorem locallyIntegrableOn_feneWeight (s : ℝ) :
    LocallyIntegrableOn (feneWeight s) unitBall volume :=
  (continuousOn_feneWeight s).locallyIntegrableOn unitBall.isOpen.measurableSet

/-- The weighted Lebesgue measure $(1 - |\bm{q}|^2)^s\,\mathrm{d}\bm{q}$ restricted to
`unitBall`. -/
abbrev feneMeasure (s : ℝ) : Measure ConfigSpace :=
  (MeasureTheory.weightedLebesgue (feneWeight s)).restrict unitBall

/-- Defining formula for `feneMeasure`. -/
theorem feneMeasure_def (s : ℝ) :
    feneMeasure s = (MeasureTheory.weightedLebesgue (feneWeight s)).restrict unitBall := by
  rfl

/-- The weighted $L^2_s(\Omega)$ Hilbert space on `unitBall`. -/
abbrev FeneL2 (s : ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (feneMeasure s)

/-- The weighted Sobolev space $H^1_s(\Omega)$ on `unitBall`, using the canonical
`WeightedSobolev.WeightedH1` carrier. -/
abbrev FeneH1 (s : ℝ) : Type :=
  WeightedSobolev.WeightedH1 (feneWeight s) unitBall

/-- `FeneH1 s` is a complete Hilbert space for every exponent `s : ℝ`. -/
theorem completeSpace_feneH1 (s : ℝ) : CompleteSpace (FeneH1 s) :=
  WeightedH1.completeSpace (aemeasurable_feneWeight s) (ae_pos_feneWeight s)
    (locallyIntegrableOn_feneWeight_inv s)

/-- Weighted scalar inner product $(u, v)_s = \int_\Omega u(\bm{q}) v(\bm{q}) (1 - |\bm{q}|^2)^s
\,\mathrm{d}\bm{q}$. -/
def weightedInner (s : ℝ) (u v : ConfigSpace → ℝ) : ℝ :=
  ∫ q in (unitBall : Set ConfigSpace), u q * v q * feneWeight s q

/-- Defining formula for `weightedInner`. -/
theorem weightedInner_def (s : ℝ) (u v : ConfigSpace → ℝ) :
    weightedInner s u v = ∫ q in (unitBall : Set ConfigSpace), u q * v q * feneWeight s q := by
  rfl

/-- Weighted squared $L^2_s$ norm $\|u\|_s^2 = \int_\Omega u(\bm{q})^2 (1 - |\bm{q}|^2)^s
\,\mathrm{d}\bm{q}$. -/
def weightedNormSq (s : ℝ) (u : ConfigSpace → ℝ) : ℝ :=
  ∫ q in (unitBall : Set ConfigSpace), (u q) ^ 2 * feneWeight s q

/-- Defining formula for `weightedNormSq`. -/
theorem weightedNormSq_def (s : ℝ) (u : ConfigSpace → ℝ) :
    weightedNormSq s u = ∫ q in (unitBall : Set ConfigSpace), (u q) ^ 2 * feneWeight s q := by
  rfl

/-- `weightedNormSq s u` is nonnegative. -/
theorem weightedNormSq_nonneg (s : ℝ) (u : ConfigSpace → ℝ) : 0 ≤ weightedNormSq s u := by
  refine setIntegral_nonneg unitBall.isOpen.measurableSet fun q hq ↦ ?_
  exact mul_nonneg (sq_nonneg _) (feneWeight_nonneg hq)

/-- Weighted vector inner product $(\bm{u}, \bm{v})_s = \int_\Omega \langle \bm{u}(\bm{q}),
\bm{v}(\bm{q})\rangle (1 - |\bm{q}|^2)^s\,\mathrm{d}\bm{q}$. -/
def weightedVecInner (s : ℝ) (u v : ConfigSpace → ConfigSpace) : ℝ :=
  ∫ q in (unitBall : Set ConfigSpace), ⟪u q, v q⟫_ℝ * feneWeight s q

/-- Defining formula for `weightedVecInner`. -/
theorem weightedVecInner_def (s : ℝ) (u v : ConfigSpace → ConfigSpace) :
    weightedVecInner s u v =
      ∫ q in (unitBall : Set ConfigSpace), ⟪u q, v q⟫_ℝ * feneWeight s q := by
  rfl

/-- Weighted squared vector norm $\|\bm{u}\|_s^2 = \int_\Omega |\bm{u}(\bm{q})|^2
(1 - |\bm{q}|^2)^s\,\mathrm{d}\bm{q}$. -/
def weightedVecNormSq (s : ℝ) (u : ConfigSpace → ConfigSpace) : ℝ :=
  ∫ q in (unitBall : Set ConfigSpace), ‖u q‖ ^ 2 * feneWeight s q

/-- Defining formula for `weightedVecNormSq`. -/
theorem weightedVecNormSq_def (s : ℝ) (u : ConfigSpace → ConfigSpace) :
    weightedVecNormSq s u =
      ∫ q in (unitBall : Set ConfigSpace), ‖u q‖ ^ 2 * feneWeight s q := by
  rfl

/-- Bochner integration against `feneMeasure s` equals the weighted set integral on `unitBall`. -/
theorem integral_feneMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℝ) (g : ConfigSpace → F) :
    ∫ q, g q ∂feneMeasure s =
      ∫ q in (unitBall : Set ConfigSpace), feneWeight s q • g q := by
  rw [feneMeasure_def, MeasureTheory.weightedLebesgue_def,
    MeasureTheory.restrict_withDensity unitBall.isOpen.measurableSet,
    integral_withDensity_eq_integral_toReal_smul₀
      (aemeasurable_feneWeight s).restrict.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q hq ↦ ?_
  rw [ENNReal.toReal_ofReal (feneWeight_nonneg hq)]

/-- The Hilbert inner product on `FeneL2 s` equals `weightedInner s`. -/
theorem inner_feneL2_eq_weightedInner (s : ℝ) (u v : FeneL2 s) :
    ⟪u, v⟫_ℝ = weightedInner s u v := by
  rw [L2.inner_def, integral_feneMeasure, weightedInner_def]
  refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  ring

/-- The squared Hilbert norm on `FeneL2 s` equals `weightedNormSq s`. -/
theorem norm_sq_feneL2_eq_weightedNormSq (s : ℝ) (u : FeneL2 s) :
    ‖u‖ ^ 2 = weightedNormSq s u := by
  rw [← real_inner_self_eq_norm_sq, inner_feneL2_eq_weightedInner, weightedInner_def,
    weightedNormSq_def]
  refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ ?_
  ring

/-- The Hilbert inner product on `Lp ConfigSpace 2 (feneMeasure s)` equals `weightedVecInner s`. -/
theorem inner_feneVecL2_eq_weightedVecInner (s : ℝ)
    (u v : Lp ConfigSpace 2 (feneMeasure s)) :
    ⟪u, v⟫_ℝ = weightedVecInner s u v := by
  rw [L2.inner_def, integral_feneMeasure, weightedVecInner_def]
  refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ ?_
  rw [smul_eq_mul, real_inner_comm]
  ring

/-- The squared norm of `WeightedH1.gradient u` equals `weightedVecNormSq s`. -/
theorem norm_sq_gradient_eq_weightedVecNormSq (s : ℝ) (u : FeneH1 s) :
    ‖WeightedH1.gradient u‖ ^ 2 = weightedVecNormSq s (WeightedH1.gradient u) := by
  rw [← real_inner_self_eq_norm_sq, inner_feneVecL2_eq_weightedVecInner, weightedVecInner_def,
    weightedVecNormSq_def]
  refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]

/-- The FENE potential bilinear pairing
$\left(u, \frac{\bm{q}\cdot \nabla v}{1 - |\bm{q}|^2}\right)_s$ appearing in eqs. (139), (189),
(196), and Lemma 3.1. -/
def fenePotentialForm (s : ℝ) (u v : FeneH1 s) : ℝ :=
  ∫ q in (unitBall : Set ConfigSpace),
    WeightedH1.value u q * ⟪q, WeightedH1.gradient v q⟫_ℝ * feneWeight (s - 1) q

/-- Defining formula for `fenePotentialForm`. -/
theorem fenePotentialForm_def (s : ℝ) (u v : FeneH1 s) :
    fenePotentialForm s u v =
      ∫ q in (unitBall : Set ConfigSpace),
        WeightedH1.value u q * ⟪q, WeightedH1.gradient v q⟫_ℝ * feneWeight (s - 1) q := by
  rfl

/-- Rewrites `fenePotentialForm s u v` in the literal weighted-inner-product form
$\int_\Omega u(\bm{q}) \frac{\bm{q}\cdot\nabla v(\bm{q})}{1 - |\bm{q}|^2} (1 - |\bm{q}|^2)^s
\,\mathrm{d}\bm{q}$. -/
theorem fenePotentialForm_eq_div (s : ℝ) (u v : FeneH1 s) :
    fenePotentialForm s u v =
      ∫ q in (unitBall : Set ConfigSpace),
        WeightedH1.value u q * (⟪q, WeightedH1.gradient v q⟫_ℝ / (1 - ‖q‖ ^ 2)) *
          feneWeight s q := by
  rw [fenePotentialForm_def]
  refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q hq ↦ ?_
  rw [← feneWeight_div_one_sub_norm_sq hq]
  ring

/-! ### Stability Threshold $\gamma(s)$ and Dissipation Factor $\beta(\gamma)$ (Lemma 3.1) -/

/-- Threshold constant $\gamma(s) = \frac{3}{4}\left(1 + \frac{s-1}{3} + \frac{3}{4(s-1)}\right)$
from Lemma 3.1 (eq. 212). -/
def gammaThreshold (s : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (1 + (s - 1) / 3 + 3 / (4 * (s - 1)))

/-- Defining formula for `gammaThreshold`. -/
theorem gammaThreshold_def (s : ℝ) :
    gammaThreshold s = (3 / 4 : ℝ) * (1 + (s - 1) / 3 + 3 / (4 * (s - 1))) := by
  rfl

/-- Closed-form identity $\gamma(s) = \frac{(s + 1/2)^2}{4(s - 1)}$ for $s \ne 1$. -/
theorem gammaThreshold_eq_sq_div {s : ℝ} (hs : s ≠ 1) :
    gammaThreshold s = (s + 1 / 2) ^ 2 / (4 * (s - 1)) := by
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [gammaThreshold_def]
  field_simp [hne]
  ring

/-- `gammaThreshold s` is strictly positive for $s > 1$. -/
theorem gammaThreshold_pos {s : ℝ} (hs : 1 < s) : 0 < gammaThreshold s := by
  rw [gammaThreshold_eq_sq_div hs.ne']
  exact div_pos (sq_pos_of_pos (by linarith)) (by linarith)

/-- Universal lower bound $\gamma(s) \ge \frac{3}{2}$ for $s > 1$. -/
theorem three_div_two_le_gammaThreshold {s : ℝ} (hs : 1 < s) :
    (3 / 2 : ℝ) ≤ gammaThreshold s := by
  rw [gammaThreshold_eq_sq_div hs.ne']
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (s - 5 / 2)]

/-- Dissipation coefficient $\beta(\gamma) = (s - 1)\left(1 - \frac{\gamma(s)}{\gamma}\right)$
from Lemma 3.1 (eq. 212). -/
def betaDissipation (s γ : ℝ) : ℝ :=
  (s - 1) * (1 - gammaThreshold s / γ)

/-- Defining formula for `betaDissipation`. -/
theorem betaDissipation_def (s γ : ℝ) :
    betaDissipation s γ = (s - 1) * (1 - gammaThreshold s / γ) := by
  rfl

/-- `betaDissipation s γ` is strictly positive for $s > 1$ and $\gamma > \gamma(s)$. -/
theorem betaDissipation_pos {s γ : ℝ} (hs : 1 < s) (hγ : gammaThreshold s < γ) :
    0 < betaDissipation s γ := by
  have hγpos : 0 < γ := (gammaThreshold_pos hs).trans hγ
  rw [betaDissipation_def]
  refine mul_pos (by linarith) ?_
  rw [sub_pos, div_lt_one hγpos]
  exact hγ

/-- `betaDissipation s γ` is nonnegative for $s > 1$ and $\gamma \ge \gamma(s)$. -/
theorem betaDissipation_nonneg {s γ : ℝ} (hs : 1 < s) (hγ : gammaThreshold s ≤ γ) :
    0 ≤ betaDissipation s γ := by
  have hγpos : 0 < γ := (gammaThreshold_pos hs).trans_le hγ
  rw [betaDissipation_def]
  refine mul_nonneg (by linarith) ?_
  rw [sub_nonneg, div_le_one hγpos]
  exact hγ

/-- Exact completing-the-square identity underlying eq. (208) of Lemma 3.1:
$\gamma w^2 + (s - 1)(1 - w) - \frac{3}{2} w - \beta(\gamma)
  = \gamma \left(w - \frac{s + 1/2}{2\gamma}\right)^2$. -/
theorem shen_quadratic_identity {s γ : ℝ} (hs : s ≠ 1) (hγ : γ ≠ 0) (w : ℝ) :
    γ * w ^ 2 + (s - 1) * (1 - w) - (3 / 2 : ℝ) * w - betaDissipation s γ =
      γ * (w - (s + 1 / 2) / (2 * γ)) ^ 2 := by
  rw [betaDissipation_def, gammaThreshold_eq_sq_div hs]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hs1, hγ]
  ring

/-- Pointwise nonnegativity of the Shen quadratic form for $s > 1$ and $\gamma > 0$. -/
theorem shen_quadratic_ge_beta {s γ : ℝ} (hs : 1 < s) (hγ : 0 < γ) (w : ℝ) :
    betaDissipation s γ ≤ γ * w ^ 2 + (s - 1) * (1 - w) - (3 / 2 : ℝ) * w := by
  have h := shen_quadratic_identity hs.ne' hγ.ne' w
  have hsq : 0 ≤ γ * (w - (s + 1 / 2) / (2 * γ)) ^ 2 := mul_nonneg hγ.le (sq_nonneg _)
  linarith

/-! ### Velocity Gradient Tensor, FENE Potential, and Equilibrium Distributions (Section 2) -/

/-- Rate-of-strain (symmetric) tensor $\bm{D} = (\bm{K} + \bm{K}^\top) / 2$. -/
def rateOfStrain (K : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (K + Kᵀ)

/-- Vorticity (antisymmetric) tensor $\bm{W} = (\bm{K} - \bm{K}^\top) / 2$. -/
def vorticityTensor (K : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (K - Kᵀ)

/-- Defining formula for `rateOfStrain`. -/
theorem rateOfStrain_def (K : Matrix (Fin 3) (Fin 3) ℝ) :
    rateOfStrain K = (1 / 2 : ℝ) • (K + Kᵀ) := by
  rfl

/-- Defining formula for `vorticityTensor`. -/
theorem vorticityTensor_def (K : Matrix (Fin 3) (Fin 3) ℝ) :
    vorticityTensor K = (1 / 2 : ℝ) • (K - Kᵀ) := by
  rfl

/-- Decomposition $\bm{K} = \bm{D} + \bm{W}$. -/
theorem rateOfStrain_add_vorticityTensor (K : Matrix (Fin 3) (Fin 3) ℝ) :
    rateOfStrain K + vorticityTensor K = K := by
  ext i j
  simp [rateOfStrain_def, vorticityTensor_def]
  ring

/-- Symmetry of the rate-of-strain tensor $\bm{D}^\top = \bm{D}$. -/
theorem rateOfStrain_transpose (K : Matrix (Fin 3) (Fin 3) ℝ) :
    (rateOfStrain K)ᵀ = rateOfStrain K := by
  ext i j
  simp [rateOfStrain_def]
  ring

/-- Antisymmetry of the vorticity tensor $\bm{W}^\top = -\bm{W}$. -/
theorem vorticityTensor_transpose (K : Matrix (Fin 3) (Fin 3) ℝ) :
    (vorticityTensor K)ᵀ = -vorticityTensor K := by
  ext i j
  simp [vorticityTensor_def]
  ring

/-- Incompressible velocity gradient tensor: $\mathrm{tr}(\bm{K}) = 0$. -/
def IsIncompressible (K : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Matrix.trace K = 0

/-- Defining equivalence for `IsIncompressible`. -/
@[simp] theorem isIncompressible_iff (K : Matrix (Fin 3) (Fin 3) ℝ) :
    IsIncompressible K ↔ Matrix.trace K = 0 := Iff.rfl

/-- Action of a $3 \times 3$ matrix $\bm{K}$ on $\bm{q} \in \mathbb{R}^3$ as a continuous linear
map on `ConfigSpace`. -/
def matMulConfigCLM (K : Matrix (Fin 3) (Fin 3) ℝ) : ConfigSpace →L[ℝ] ConfigSpace :=
  (Matrix.toEuclideanLin K).toContinuousLinearMap

/-- Matrix-vector product $\bm{K}\cdot\bm{q}$ in `ConfigSpace`. -/
def matMulConfig (K : Matrix (Fin 3) (Fin 3) ℝ) (q : ConfigSpace) : ConfigSpace :=
  matMulConfigCLM K q

/-- Defining formula for `matMulConfig`. -/
@[simp] theorem matMulConfig_apply (K : Matrix (Fin 3) (Fin 3) ℝ) (q : ConfigSpace) :
    matMulConfig K q = matMulConfigCLM K q := by
  rfl

/-- Coordinate formula for `matMulConfig K q`. -/
theorem matMulConfig_coord (K : Matrix (Fin 3) (Fin 3) ℝ) (q : ConfigSpace) (i : Fin 3) :
    matMulConfig K q i = ∑ j : Fin 3, K i j * q j := by
  simp [matMulConfig, matMulConfigCLM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Operator norm bound $|\bm{K}\cdot\bm{q}| \le \|\bm{K}\|_{\mathrm{op}}$ on `unitBall`. -/
theorem norm_matMulConfig_le_opNorm (K : Matrix (Fin 3) (Fin 3) ℝ) {q : ConfigSpace}
    (hq : q ∈ unitBall) : ‖matMulConfig K q‖ ≤ ‖matMulConfigCLM K‖ := by
  calc
    ‖matMulConfig K q‖ ≤ ‖matMulConfigCLM K‖ * ‖q‖ := (matMulConfigCLM K).le_opNorm q
    _ ≤ ‖matMulConfigCLM K‖ * 1 :=
      mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hq).le (norm_nonneg _)
    _ = ‖matMulConfigCLM K‖ := mul_one _

/-- FENE elastic spring potential $U(\bm{q}) = -\frac{b}{2}\ln(1 - |\bm{q}|^2)$ (Section 1). -/
def fenePotential (b : ℝ) (q : ConfigSpace) : ℝ :=
  -(b / 2) * Real.log (1 - ‖q‖ ^ 2)

/-- Defining formula for `fenePotential`. -/
theorem fenePotential_def (b : ℝ) (q : ConfigSpace) :
    fenePotential b q = -(b / 2) * Real.log (1 - ‖q‖ ^ 2) := by
  rfl

/-- Exact gradient of the FENE potential on `unitBall`:
$\nabla_{\bm{q}} U(\bm{q}) = \frac{b}{1 - |\bm{q}|^2}\bm{q}$. -/
theorem hasGradientAt_fenePotential (b : ℝ) {q : ConfigSpace} (hq : q ∈ unitBall) :
    HasGradientAt (fenePotential b) ((b / (1 - ‖q‖ ^ 2)) • q) q := by
  have hpos : 0 < 1 - ‖q‖ ^ 2 := one_sub_norm_sq_pos hq
  have hnorm : HasFDerivAt (fun x : ConfigSpace ↦ ‖x‖ ^ 2)
      ((InnerProductSpace.toDual ℝ ConfigSpace) ((2 : ℝ) • q)) q := by
    have h1 := (hasFDerivAt_id q).inner ℝ (hasFDerivAt_id q)
    convert h1 using 1
    · ext x; exact (real_inner_self_eq_norm_sq x).symm
    · ext v
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq]
      rw [real_inner_comm v q]
      ring
  have hsub : HasFDerivAt (fun x : ConfigSpace ↦ 1 - ‖x‖ ^ 2)
      ((InnerProductSpace.toDual ℝ ConfigSpace) (-((2 : ℝ) • q))) q := by
    have h1 := (hasFDerivAt_const (1 : ℝ) q).sub hnorm
    convert h1 using 1
    simp
  have hlog : HasFDerivAt (fun x : ConfigSpace ↦ Real.log (1 - ‖x‖ ^ 2))
      ((1 - ‖q‖ ^ 2)⁻¹ • (InnerProductSpace.toDual ℝ ConfigSpace) (-((2 : ℝ) • q))) q :=
    hsub.log hpos.ne'
  have hmul : HasFDerivAt (fenePotential b)
      ((-(b / 2)) • ((1 - ‖q‖ ^ 2)⁻¹ •
        (InnerProductSpace.toDual ℝ ConfigSpace) (-((2 : ℝ) • q)))) q := by
    have h := hlog.const_mul (-(b / 2))
    convert h using 1
    ext y
    exact fenePotential_def b y
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hmul using 1
  simp only [map_neg, map_smul, smul_neg, smul_smul]
  rw [← neg_smul]
  congr 1
  field_simp [hpos.ne']

/-- Quadratic form contraction $\bm{A} : \bm{q}\bm{q} = \langle \bm{q}, \bm{A}\bm{q} \rangle$. -/
def tensorContract (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ConfigSpace) : ℝ :=
  ⟪q, matMulConfig A q⟫_ℝ

/-- Defining formula for `tensorContract`. -/
theorem tensorContract_def (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ConfigSpace) :
    tensorContract A q = ⟪q, matMulConfig A q⟫_ℝ := by
  rfl

/-- Coordinate expansion $\bm{A} : \bm{q}\bm{q} = \sum_{i,j} A_{ij} q_i q_j$. -/
theorem tensorContract_eq_sum (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ConfigSpace) :
    tensorContract A q = ∑ i : Fin 3, ∑ j : Fin 3, A i j * q i * q j := by
  rw [tensorContract_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, matMulConfig_coord]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Irrotational steady-state distribution (eq. 121):
$f_{eq}^{\bm{D}}(\bm{q}) = Z_{\bm{D}}^{-1}(1 - |\bm{q}|^2)^{b/2}
\exp\left(\frac{\mathrm{De}}{2}\bm{D}:\bm{q}\bm{q}\right)$. -/
def fEqD (b De : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (Z : ℝ) (q : ConfigSpace) : ℝ :=
  Z⁻¹ * feneWeight (b / 2) q * Real.exp ((De / 2) * tensorContract D q)

/-- Defining formula for `fEqD`. -/
theorem fEqD_def (b De : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (Z : ℝ) (q : ConfigSpace) :
    fEqD b De D Z q =
      Z⁻¹ * feneWeight (b / 2) q * Real.exp ((De / 2) * tensorContract D q) := by
  rfl

/-- True normalizing constant $C_{eq}^{\mathrm{true}}(b) = \frac{\Gamma(b/2 + 5/2)}
{\pi^{3/2}\Gamma(b/2 + 1)}$ so that $\int_\Omega C_{eq}^{\mathrm{true}}(1 - |\bm{q}|^2)^{b/2}
\,\mathrm{d}\bm{q} = 1$. -/
def cEqTrue (b : ℝ) : ℝ :=
  Real.Gamma (b / 2 + 5 / 2) / (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (b / 2 + 1))

/-- Paper's stated constant in eq. (126):
$C_{eq}^{\mathrm{paper}}(b) = \frac{\Gamma(b/2 + 5/2)}{2\pi^{3/2}\Gamma(b/2 + 1)}$
(off by a factor of $1/2$; see `README.md#formalization-notes`). -/
def cEqPaper (b : ℝ) : ℝ :=
  Real.Gamma (b / 2 + 5 / 2) / (2 * Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (b / 2 + 1))

/-- Defining formula for `cEqTrue`. -/
theorem cEqTrue_def (b : ℝ) :
    cEqTrue b = Real.Gamma (b / 2 + 5 / 2) / (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (b / 2 + 1)) := by
  rfl

/-- Defining formula for `cEqPaper`. -/
theorem cEqPaper_def (b : ℝ) :
    cEqPaper b =
      Real.Gamma (b / 2 + 5 / 2) / (2 * Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (b / 2 + 1)) := by
  rfl

/-- Exact ratio between `cEqPaper` and `cEqTrue`. -/
theorem cEqPaper_eq_half_cEqTrue (b : ℝ) : cEqPaper b = (1 / 2 : ℝ) * cEqTrue b := by
  rw [cEqPaper_def, cEqTrue_def]
  ring

/-- Free energy functional $A[f]$ from Section 2 (eq. 115). -/
def freeEnergy (b De : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (f : ConfigSpace → ℝ) : ℝ :=
  ∫ q in (unitBall : Set ConfigSpace),
    (f q * Real.log (f q) - f q) +
      (fenePotential b q * f q - f q * (De / 2) * tensorContract D q)

/-- Defining formula for `freeEnergy`. -/
theorem freeEnergy_def (b De : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (f : ConfigSpace → ℝ) :
    freeEnergy b De D f =
      ∫ q in (unitBall : Set ConfigSpace),
        (f q * Real.log (f q) - f q) +
          (fenePotential b q * f q - f q * (De / 2) * tensorContract D q) := by
  rfl

/-! ### Semi-Implicit BDF2 Variational Formulation (Section 3, eqs. 188–196) -/

/-- The elliptic bilinear form $a(u, v)$ on $H^1_s(\Omega)$ from eq. (196):
$$a(u, v) = \frac{3}{2\Delta t}(u, v)_s + \frac{1}{\mathrm{De}}(\nabla u, \nabla v)_s
  + \frac{b - 2s}{\mathrm{De}}\left(u, \frac{\bm{q}\cdot \nabla v}{1 - |\bm{q}|^2}\right)_s.$$ -/
def bdf2Bilin (b s De dt : ℝ) (u v : FeneH1 s) : ℝ :=
  (3 / (2 * dt)) * ⟪WeightedH1.value u, WeightedH1.value v⟫_ℝ +
    (1 / De) * ⟪WeightedH1.gradient u, WeightedH1.gradient v⟫_ℝ +
    ((b - 2 * s) / De) * fenePotentialForm s u v

/-- Defining formula for `bdf2Bilin`. -/
theorem bdf2Bilin_def (b s De dt : ℝ) (u v : FeneH1 s) :
    bdf2Bilin b s De dt u v =
      (3 / (2 * dt)) * ⟪WeightedH1.value u, WeightedH1.value v⟫_ℝ +
        (1 / De) * ⟪WeightedH1.gradient u, WeightedH1.gradient v⟫_ℝ +
        ((b - 2 * s) / De) * fenePotentialForm s u v := by
  rfl

/-- The explicit convection pairing $(f, (\bm{K}\cdot\bm{q})\cdot\nabla v)_s$. -/
def convectionForm (s : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) (f : FeneL2 s) (v : FeneH1 s) : ℝ :=
  ∫ q in (unitBall : Set ConfigSpace),
    f q * ⟪matMulConfig K q, WeightedH1.gradient v q⟫_ℝ * feneWeight s q

/-- Defining formula for `convectionForm`. -/
theorem convectionForm_def (s : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) (f : FeneL2 s) (v : FeneH1 s) :
    convectionForm s K f v =
      ∫ q in (unitBall : Set ConfigSpace),
        f q * ⟪matMulConfig K q, WeightedH1.gradient v q⟫_ℝ * feneWeight s q := by
  rfl

/-- Right-hand side linear functional $L(v)$ of the BDF2 scheme (eq. 188–190) given
$h^n, h^{n-1} \in L^2_s(\Omega)$. -/
def bdf2Rhs (s dt : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hCurr hPrev : FeneL2 s) (v : FeneH1 s) : ℝ :=
  (1 / (2 * dt)) * ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value v⟫_ℝ +
    convectionForm s K ((2 : ℝ) • hCurr - hPrev) v

/-- Defining formula for `bdf2Rhs`. -/
theorem bdf2Rhs_def (s dt : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hCurr hPrev : FeneL2 s) (v : FeneH1 s) :
    bdf2Rhs s dt K hCurr hPrev v =
      (1 / (2 * dt)) * ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value v⟫_ℝ +
        convectionForm s K ((2 : ℝ) • hCurr - hPrev) v := by
  rfl

/-- Variational solution predicate for one step of the semi-implicit BDF2 scheme (eq. 188–190):
for every $g \in H^1_s(\Omega)$,
$$\frac{1}{2\Delta t}(3 h^{n+1} - 4 h^n + h^{n-1}, g)_s + \frac{1}{\mathrm{De}}(\nabla h^{n+1},
\nabla g)_s + \frac{b-2s}{\mathrm{De}}\left(h^{n+1}, \frac{\bm{q}\cdot\nabla g}{1-|\bm{q}|^2}
\right)_s = (2 h^n - h^{n-1}, (\bm{K}\cdot\bm{q})\cdot\nabla g)_s.$$ -/
def IsBDF2StepSolution (b s De dt : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hPrev hCurr : FeneL2 s) (hNext : FeneH1 s) : Prop :=
  ∀ g : FeneH1 s,
    (1 / (2 * dt)) * ⟪(3 : ℝ) • WeightedH1.value hNext - (4 : ℝ) • hCurr + hPrev,
        WeightedH1.value g⟫_ℝ +
      (1 / De) * ⟪WeightedH1.gradient hNext, WeightedH1.gradient g⟫_ℝ +
      ((b - 2 * s) / De) * fenePotentialForm s hNext g =
    convectionForm s K ((2 : ℝ) • hCurr - hPrev) g

/-- Equivalence between `IsBDF2StepSolution` and the elliptic variational equation
`bdf2Bilin b s De dt hNext g = bdf2Rhs s dt K hCurr hPrev g`. -/
theorem isBDF2StepSolution_iff_bdf2Bilin_eq_bdf2Rhs (b s De dt : ℝ)
    (K : Matrix (Fin 3) (Fin 3) ℝ) (hPrev hCurr : FeneL2 s) (hNext : FeneH1 s) :
    IsBDF2StepSolution b s De dt K hPrev hCurr hNext ↔
      ∀ g : FeneH1 s, bdf2Bilin b s De dt hNext g = bdf2Rhs s dt K hCurr hPrev g := by
  constructor <;> intro h g <;> have hg := h g
  · rw [bdf2Bilin_def, bdf2Rhs_def]
    have hlin :
        ⟪(3 : ℝ) • WeightedH1.value hNext - (4 : ℝ) • hCurr + hPrev, WeightedH1.value g⟫_ℝ =
          3 * ⟪WeightedH1.value hNext, WeightedH1.value g⟫_ℝ -
            ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value g⟫_ℝ := by
      have hvec : (3 : ℝ) • WeightedH1.value hNext - (4 : ℝ) • hCurr + hPrev =
          (3 : ℝ) • WeightedH1.value hNext - ((4 : ℝ) • hCurr - hPrev) := by abel
      rw [hvec, inner_sub_left, real_inner_smul_left]
    rw [hlin] at hg
    have hring :
        1 / (2 * dt) * (3 * ⟪WeightedH1.value hNext, WeightedH1.value g⟫_ℝ -
          ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value g⟫_ℝ) =
        3 / (2 * dt) * ⟪WeightedH1.value hNext, WeightedH1.value g⟫_ℝ -
          1 / (2 * dt) * ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value g⟫_ℝ := by ring
    linarith
  · rw [bdf2Bilin_def, bdf2Rhs_def] at hg
    have hlin :
        ⟪(3 : ℝ) • WeightedH1.value hNext - (4 : ℝ) • hCurr + hPrev, WeightedH1.value g⟫_ℝ =
          3 * ⟪WeightedH1.value hNext, WeightedH1.value g⟫_ℝ -
            ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value g⟫_ℝ := by
      have hvec : (3 : ℝ) • WeightedH1.value hNext - (4 : ℝ) • hCurr + hPrev =
          (3 : ℝ) • WeightedH1.value hNext - ((4 : ℝ) • hCurr - hPrev) := by abel
      rw [hvec, inner_sub_left, real_inner_smul_left]
    rw [hlin]
    have hring :
        1 / (2 * dt) * (3 * ⟪WeightedH1.value hNext, WeightedH1.value g⟫_ℝ -
          ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value g⟫_ℝ) =
        3 / (2 * dt) * ⟪WeightedH1.value hNext, WeightedH1.value g⟫_ℝ -
          1 / (2 * dt) * ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value g⟫_ℝ := by ring
    linarith

/-- Non-vacuity witness: `FeneH1 s` contains nonzero elements (constructed from a smooth radial
bump compactly supported in `unitBall`). -/
theorem exists_nonzero_feneH1 (s : ℝ) : ∃ u : FeneH1 s, WeightedH1.value u ≠ 0 := by
  let B : ContDiffBump (0 : ConfigSpace) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsupp : tsupport (⇑B : ConfigSpace → ℝ) ⊆ (unitBall : Set ConfigSpace) := by
    intro q hq
    rw [B.tsupport_eq] at hq
    rw [unitBall_coe, Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hq) (by norm_num)
  let u : FeneH1 s :=
    WeightedH1.ofContDiffCompactSupport (⇑B) (B.contDiff (n := 1)) B.hasCompactSupport hsupp
      (locallyIntegrableOn_feneWeight s)
  refine ⟨u, ?_⟩
  intro hzero
  have hae : (WeightedH1.value u : ConfigSpace → ℝ) =ᵐ[feneMeasure s] (⇑B : ConfigSpace → ℝ) :=
    WeightedH1.value_ofContDiffCompactSupport_ae (⇑B) (B.contDiff (n := 1)) B.hasCompactSupport
      hsupp (locallyIntegrableOn_feneWeight s)
  have hzero_ae : (WeightedH1.value u : ConfigSpace → ℝ) =ᵐ[feneMeasure s] (0 : ConfigSpace → ℝ) :=
    by rw [hzero]; exact Lp.coeFn_zero ℝ 2 (feneMeasure s)
  have hB0 : (B : ConfigSpace → ℝ) =ᵐ[feneMeasure s] (0 : ConfigSpace → ℝ) :=
    hae.symm.trans hzero_ae
  have hB0_vol : (B : ConfigSpace → ℝ) =ᵐ[volume.restrict (unitBall : Set ConfigSpace)] 0 :=
    (ae_restrict_weightedLebesgue_iff (aemeasurable_feneWeight s) (ae_pos_feneWeight s)).mp hB0
  have hball_sub : Metric.ball (0 : ConfigSpace) (1 / 4) ⊆ (unitBall : Set ConfigSpace) :=
    Metric.ball_subset_ball (by norm_num)
  have hpos_meas : 0 < volume (Metric.ball (0 : ConfigSpace) (1 / 4)) :=
    Metric.measure_ball_pos volume 0 (by norm_num)
  have hmem_ae : ∀ᵐ q ∂volume.restrict (Metric.ball (0 : ConfigSpace) (1 / 4)),
      B q = 0 ∧ B q = 1 := by
    have h1 : ∀ᵐ q ∂volume.restrict (Metric.ball (0 : ConfigSpace) (1 / 4)), B q = 0 :=
      ae_restrict_of_ae_restrict_of_subset hball_sub hB0_vol
    have h2 : ∀ᵐ q ∂volume.restrict (Metric.ball (0 : ConfigSpace) (1 / 4)), B q = 1 := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with q hq
      exact B.one_of_mem_closedBall (Metric.ball_subset_closedBall hq)
    exact h1.and h2
  have h_empty : volume.restrict (Metric.ball (0 : ConfigSpace) (1 / 4)) Set.univ = 0 := by
    have hfalse : ∀ᵐ (_ : ConfigSpace) ∂volume.restrict (Metric.ball (0 : ConfigSpace) (1 / 4)),
        False := by
      filter_upwards [hmem_ae] with q ⟨h0, h1⟩
      linarith
    rwa [ae_iff, not_false_eq_true] at hfalse
  rw [Measure.restrict_apply_univ] at h_empty
  exact hpos_meas.ne' h_empty

end Papers.arxiv_2602_07752
