module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_02933.Anisotropic
public import Papers.arxiv_2608_02933.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Damped Duffing System and Elliptical Disturbance Benchmarks

Damped Duffing system and elliptical anisotropic disturbance benchmarks for `arXiv:2608.02933`
(*From Flows to Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape*, Sections
6.4–6.5), formalized under standard Lean axioms on `EuclideanSpace ℝ (Fin 2)`:

1. **Damped Duffing system**: smooth vector field $(\dot x, \dot y) = (y, x - x^3 - \delta y)$,
   three equilibria $(\pm 1, 0)$ and $(0, 0)$, and global forward completeness for $\delta \ge 0$
   via the mechanical energy Lyapunov function $V(x, y) = \frac{1}{2} y^2 + \frac{1}{4}(x^2 - 1)^2$.
2. **Elliptical disturbance bodies**: $C_s = \{(u, v) : (u / s_x)^2 + (v / s_y)^2 \le 1\}$ for
   $s_x, s_y > 0$, disturbance-body and strict-convexity proofs, Minkowski gauge, support function
   $h_{C_s}(n) = \sqrt{s_x^2 n_0^2 + s_y^2 n_1^2}$ and its gradient $\nabla h_{C_s}(n)$ for
   $n \ne 0$, and ball-sandwich $C$-intensity comparison bounds including the $s = (3/5, 7/5)$ and
   $s = (7/5, 3/5)$ comparison bracket $[5 / 7 \cdot \mu, 5 / 3 \cdot \mu]$.

## Main declarations

* `Papers.«arxiv-2608.02933».duffingField`, `Papers.«arxiv-2608.02933».duffingEnergy`,
  `Papers.«arxiv-2608.02933».contDiff_duffingField`,
  `Papers.«arxiv-2608.02933».isForwardComplete_duffingField`
* `Papers.«arxiv-2608.02933».ellipticalBody`,
  `Papers.«arxiv-2608.02933».isDisturbanceBody_ellipticalBody`,
  `Papers.«arxiv-2608.02933».ellipticalBody_ball_sandwich`,
  `Papers.«arxiv-2608.02933».gauge_ellipticalBody`,
  `Papers.«arxiv-2608.02933».supportFun_ellipticalBody`,
  `Papers.«arxiv-2608.02933».hasGradientAt_supportFun_ellipticalBody`,
  `Papers.«arxiv-2608.02933».anisotropicIntensity_ellipticalBody_bounds`,
  `Papers.«arxiv-2608.02933».anisotropicIntensity_ellipticalBody_three_fifths_seven_fifths`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933`):
  `\label{subsec:duffing-escape}`, `\label{eq:duffing-system}`,
  `\label{subsec:anisotropic-example}`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Damped Duffing System: Smoothness, Equilibria, and Forward Completeness -/

section DampedDuffing

/-- Damped Duffing vector field $(\dot x, \dot y) = (y, x - x^3 - \delta y)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def duffingField (δ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 1, z 0 - z 0 ^ 3 - δ * z 1]

/-- Defining equality for `duffingField`. -/
theorem duffingField_def (δ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    duffingField δ z = WithLp.toLp 2 ![z 1, z 0 - z 0 ^ 3 - δ * z 1] := by rfl

/-- Evaluation rule for `duffingField`. -/
@[simp, grind =] theorem duffingField_apply (δ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    duffingField δ z = WithLp.toLp 2 ![z 1, z 0 - z 0 ^ 3 - δ * z 1] := by rfl

/-- Mechanical energy Lyapunov function $V(x, y) = \frac{1}{2} y^2 + \frac{1}{4}(x^2 - 1)^2$. -/
def duffingEnergy (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (z 1) ^ 2 / 2 + ((z 0) ^ 2 - 1) ^ 2 / 4

/-- Defining equality for `duffingEnergy`. -/
theorem duffingEnergy_def (z : EuclideanSpace ℝ (Fin 2)) :
    duffingEnergy z = (z 1) ^ 2 / 2 + ((z 0) ^ 2 - 1) ^ 2 / 4 := by rfl

/-- Evaluation rule for `duffingEnergy`. -/
@[simp, grind =] theorem duffingEnergy_apply (z : EuclideanSpace ℝ (Fin 2)) :
    duffingEnergy z = (z 1) ^ 2 / 2 + ((z 0) ^ 2 - 1) ^ 2 / 4 := by rfl

theorem duffingField_eq_zero_origin (δ : ℝ) : duffingField δ 0 = 0 := by
  ext i; fin_cases i <;> simp [duffingField_apply]

theorem duffingField_eq_zero_pos_well (δ : ℝ) : duffingField δ (WithLp.toLp 2 ![1, 0]) = 0 := by
  ext i; fin_cases i <;> simp [duffingField_apply]

theorem duffingField_eq_zero_neg_well (δ : ℝ) : duffingField δ (WithLp.toLp 2 ![-1, 0]) = 0 := by
  ext i; fin_cases i <;> simp [duffingField_apply]; ring

private lemma contDiff_coord {n : ℕ∞} (i : Fin 2) :
    ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) :=
  (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).contDiff

theorem contDiff_duffingField (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (duffingField δ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := contDiff_coord 1
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := contDiff_coord 0
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - z 0 ^ 3 - δ * z 1) :=
    (h0.sub (h0.pow 3)).sub (contDiff_const.mul h1)
  have heq : duffingField δ = fun z ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i ↦ if i = 0 then z 1 else z 0 - z 0 ^ 3 - δ * z 1) := by
    ext z i; fin_cases i <;> simp [duffingField_apply]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using h1
  · simpa using h2

/-- Global forward completeness of the damped Duffing vector field for any damping `δ ≥ 0`,
proved via `duffingEnergy` dissipation. -/
theorem isForwardComplete_duffingField {δ : ℝ} (hδ : 0 ≤ δ) :
    IsForwardComplete (duffingField δ) := by
  have hlip : LocallyLipschitz (duffingField δ) :=
    ((contDiff_duffingField δ).of_le (by norm_num)).locallyLipschitz
  intro z₀
  let R : ℝ := Real.sqrt (2 * duffingEnergy z₀ + 2 + Real.sqrt (4 * duffingEnergy z₀) + 1) + 1
  have hR_pos : 0 < R := by positivity
  let p₀ := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0
  let p₁ := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1
  let V' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun z ↦ (z 1) • p₁ + ((z 0) * ((z 0) ^ 2 - 1)) • p₀
  have hV' : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), HasFDerivAt duffingEnergy (V' z) z := by
    intro z _
    have hp₀ := p₀.hasFDerivAt (x := z)
    have hp₁ := p₁.hasFDerivAt (x := z)
    have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1) ^ 2 / 2)
        ((z 1) • p₁) z := by
      refine (((hp₁.pow 2).mul_const (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by
          simp only [p₁, EuclideanSpace.proj, PiLp.proj_apply]; ring)).congr_fderiv ?_
      ext v; simp [p₁, EuclideanSpace.proj, PiLp.proj_apply]; ring
    have hd0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((w 0) ^ 2 - 1) ^ 2 / 4)
        ((z 0 * ((z 0) ^ 2 - 1)) • p₀) z := by
      have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2 - 1)
          ((2 * z 0) • p₀) z := by
        refine ((hp₀.pow 2).sub_const 1).congr_fderiv ?_
        ext v; simp [p₀, EuclideanSpace.proj, PiLp.proj_apply]
      have hq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((w 0) ^ 2 - 1) ^ 2)
          ((2 * ((z 0) ^ 2 - 1) * (2 * z 0)) • p₀) z := by
        refine (hsq.pow 2).congr_fderiv ?_
        ext v; simp [p₀, EuclideanSpace.proj, PiLp.proj_apply]; ring
      refine ((hq.mul_const (1 / 4 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by ring)).congr_fderiv ?_
      ext v; simp [p₀, EuclideanSpace.proj, PiLp.proj_apply]; ring
    exact (hd1.add hd0).congr_fderiv (by ext v; simp [V'])
  have hdiss : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      V' z (duffingField δ z) ≤ 0 := fun z _ ↦ by
    have hv0 : p₀ (duffingField δ z) = z 1 := by
      simp [p₀, EuclideanSpace.proj, PiLp.proj_apply, duffingField_apply]
    have hv1 : p₁ (duffingField δ z) = z 0 - z 0 ^ 3 - δ * z 1 := by
      simp [p₁, EuclideanSpace.proj, PiLp.proj_apply, duffingField_apply]
    have heq : V' z (duffingField δ z) = -δ * (z 1) ^ 2 := by
      simp only [V', add_apply, smul_apply, smul_eq_mul, hv0, hv1]; ring
    rw [heq]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (sq_nonneg _)
  have hsub : {z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) | duffingEnergy z ≤ duffingEnergy z₀} ⊆
      closedBall 0 R := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    have hV : (z 1) ^ 2 / 2 + ((z 0) ^ 2 - 1) ^ 2 / 4 ≤ duffingEnergy z₀ := hz.2
    have hE0 : 0 ≤ duffingEnergy z₀ := by dsimp [duffingEnergy]; positivity
    have hy2 : (z 1) ^ 2 ≤ 2 * duffingEnergy z₀ := by
      have : 0 ≤ ((z 0) ^ 2 - 1) ^ 2 / 4 := by positivity
      linarith
    have hx2_sub : ((z 0) ^ 2 - 1) ^ 2 ≤ 4 * duffingEnergy z₀ := by
      have : 0 ≤ (z 1) ^ 2 / 2 := by positivity
      linarith
    have hx2 : (z 0) ^ 2 ≤ 1 + Real.sqrt (4 * duffingEnergy z₀) := by
      have hsqrt : |z 0 ^ 2 - 1| ≤ Real.sqrt (4 * duffingEnergy z₀) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hx2_sub
      linarith [(abs_le.mp hsqrt).2]
    have hnorm2 : ‖z‖ ^ 2 ≤ R ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have h_le : (z 0) ^ 2 + (z 1) ^ 2 ≤
          2 * duffingEnergy z₀ + 2 + Real.sqrt (4 * duffingEnergy z₀) + 1 := by linarith
      have hR2 : 2 * duffingEnergy z₀ + 2 + Real.sqrt (4 * duffingEnergy z₀) + 1 ≤ R ^ 2 := by
        have hnn : 0 ≤ 2 * duffingEnergy z₀ + 2 + Real.sqrt (4 * duffingEnergy z₀) + 1 := by
          positivity
        dsimp only [R]; nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg
          (2 * duffingEnergy z₀ + 2 + Real.sqrt (4 * duffingEnergy z₀) + 1)]
      exact h_le.trans hR2
    exact le_of_pow_le_pow_left₀ two_ne_zero hR_pos.le hnorm2
  obtain ⟨γ, hγ, _⟩ := ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt isOpen_univ
    hlip.locallyLipschitzOn (isCompact_closedBall 0 R) (subset_univ _) (mem_univ z₀) hsub hV' hdiss
  exact ⟨γ, hγ⟩

end DampedDuffing

/-! ## 2. Elliptical Disturbance Body, Gauge, Support Function, and Comparison Bounds -/

section EllipticalBody

/-- Elliptical disturbance body $C_s = \{(u, v) : (u / s_x)^2 + (v / s_y)^2 \le 1\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def ellipticalBody (sx sy : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { z | (z 0 / sx) ^ 2 + (z 1 / sy) ^ 2 ≤ 1 }

theorem ellipticalBody_def (sx sy : ℝ) :
    ellipticalBody sx sy =
      { z : EuclideanSpace ℝ (Fin 2) | (z 0 / sx) ^ 2 + (z 1 / sy) ^ 2 ≤ 1 } := by rfl

@[simp, grind =] theorem mem_ellipticalBody_iff {sx sy : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ ellipticalBody sx sy ↔ (z 0 / sx) ^ 2 + (z 1 / sy) ^ 2 ≤ 1 := Iff.rfl

private def invScaleMap (sx sy : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z 0 / sx, z 1 / sy]
  map_add' x y := by ext i; fin_cases i <;> simp [add_div]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_div_assoc]

private lemma invScaleMap_continuous (sx sy : ℝ) : Continuous (invScaleMap sx sy) := by
  have h : ⇑(invScaleMap sx sy) = fun z ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i ↦ if i = 0 then z 0 / sx else z 1 / sy) := by
    ext z i; fin_cases i <;> simp [invScaleMap]
  rw [h]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).continuous.div_const sx
  · exact (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).continuous.div_const sy

private lemma invScaleMap_injective {sx sy : ℝ} (hsx : sx ≠ 0) (hsy : sy ≠ 0) :
    Injective (invScaleMap sx sy) := by
  intro x y hxy
  ext i; fin_cases i
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
    dsimp only [invScaleMap, LinearMap.coe_mk, AddHom.coe_mk] at this
    exact (div_left_inj₀ hsx).mp this
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
    dsimp only [invScaleMap, LinearMap.coe_mk, AddHom.coe_mk] at this
    exact (div_left_inj₀ hsy).mp this

private lemma ellipticalBody_eq_preimage (sx sy : ℝ) :
    ellipticalBody sx sy = (invScaleMap sx sy) ⁻¹' closedBall 0 1 := by
  ext z; rw [mem_preimage, mem_closedBall_zero_iff, mem_ellipticalBody_iff]
  have hnorm2 : ‖invScaleMap sx sy z‖ ^ 2 = (z 0 / sx) ^ 2 + (z 1 / sy) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [invScaleMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  constructor
  · intro h; exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa [hnorm2] using h)
  · intro h; rw [← hnorm2]; exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow 2)

/-- Isotropic unit ball agreement: `ellipticalBody 1 1 = closedBall 0 1`. -/
@[simp, grind =] theorem ellipticalBody_one_one :
    ellipticalBody 1 1 = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext z; simp only [mem_ellipticalBody_iff, div_one, mem_closedBall_zero_iff]
  rw [← sq_le_one_iff₀ (norm_nonneg z), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `ellipticalBody sx sy` is strictly convex and a disturbance body for `sx, sy > 0`. -/
theorem isDisturbanceBody_ellipticalBody {sx sy : ℝ} (hsx : 0 < sx) (hsy : 0 < sy) :
    IsDisturbanceBody (ellipticalBody sx sy) ∧ StrictConvex ℝ (ellipticalBody sx sy) := by
  have hsc : StrictConvex ℝ (ellipticalBody sx sy) := by
    rw [ellipticalBody_eq_preimage]
    exact (strictConvex_closedBall ℝ (0 : EuclideanSpace ℝ (Fin 2)) 1).linear_preimage
      (invScaleMap sx sy) (invScaleMap_continuous sx sy)
      (invScaleMap_injective hsx.ne' hsy.ne')
  have hcl : IsClosed (ellipticalBody sx sy) := by
    rw [ellipticalBody_eq_preimage]
    exact isClosed_closedBall.preimage (invScaleMap_continuous sx sy)
  have hsub : ellipticalBody sx sy ⊆ closedBall 0 (Real.sqrt (sx ^ 2 + sy ^ 2)) := by
    intro z hz; rw [mem_ellipticalBody_iff] at hz; rw [mem_closedBall_zero_iff]
    have h0 : (z 0) ^ 2 ≤ sx ^ 2 := by
      have : (z 0 / sx) ^ 2 ≤ 1 := by linarith [sq_nonneg (z 1 / sy)]
      rw [div_pow] at this; exact (div_le_one (sq_pos_of_pos hsx)).mp this
    have h1 : (z 1) ^ 2 ≤ sy ^ 2 := by
      have : (z 1 / sy) ^ 2 ≤ 1 := by linarith [sq_nonneg (z 0 / sx)]
      rw [div_pow] at this; exact (div_le_one (sq_pos_of_pos hsy)).mp this
    have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt (sx ^ 2 + sy ^ 2)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp only [Real.norm_eq_abs, sq_abs]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
  have hcomp : IsCompact (ellipticalBody sx sy) :=
    (isCompact_closedBall 0 _).of_isClosed_subset hcl hsub
  have hint : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (ellipticalBody sx sy) := by
    rw [ellipticalBody_eq_preimage, mem_interior_iff_mem_nhds]
    have hmem : invScaleMap sx sy 0 ∈ interior (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      have h0 : invScaleMap sx sy 0 = 0 := map_zero _
      rw [h0, interior_closedBall 0 one_ne_zero]
      exact mem_ball_self zero_lt_one
    exact ((invScaleMap_continuous sx sy).continuousAt (x := 0)).preimage_mem_nhds
      (mem_of_superset (isOpen_interior.mem_nhds hmem) interior_subset)
  exact ⟨⟨hcomp, hsc.convex, hint⟩, hsc⟩

/-- Ball-sandwich inclusions for `ellipticalBody sx sy`:
`min sx sy • closedBall 0 1 ⊆ ellipticalBody sx sy ⊆ max sx sy • closedBall 0 1`. -/
theorem ellipticalBody_ball_sandwich {sx sy : ℝ} (hsx : 0 < sx) (hsy : 0 < sy) :
    min sx sy • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ ellipticalBody sx sy ∧
      ellipticalBody sx sy ⊆ max sx sy • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  let ρ := min sx sy
  let R := max sx sy
  have hρ : 0 < ρ := lt_min hsx hsy
  have hR : 0 < R := hρ.trans_le (le_max_of_le_left (min_le_left _ _))
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    rw [mem_closedBall_zero_iff] at hc
    rw [mem_ellipticalBody_iff, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hc2 : (c 0) ^ 2 + (c 1) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg c) hc 2
      rwa [one_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs] at this
    have h0 : (ρ * c 0 / sx) ^ 2 ≤ (c 0) ^ 2 := by
      rw [show (ρ * c 0 / sx) ^ 2 = (ρ / sx) ^ 2 * (c 0) ^ 2 by ring]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (by positivity) ((div_le_one hsx).mpr (min_le_left sx sy)))
    have h1 : (ρ * c 1 / sy) ^ 2 ≤ (c 1) ^ 2 := by
      rw [show (ρ * c 1 / sy) ^ 2 = (ρ / sy) ^ 2 * (c 1) ^ 2 by ring]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (by positivity) ((div_le_one hsy).mpr (min_le_right sx sy)))
    linarith
  · intro z hz
    rw [mem_ellipticalBody_iff] at hz
    rw [smul_closedBall' hR.ne', smul_zero, Real.norm_of_nonneg hR.le, mul_one,
      mem_closedBall_zero_iff]
    have h0 : (z 0) ^ 2 ≤ R ^ 2 * (z 0 / sx) ^ 2 := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hsx)]
      have hpow : sx ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hsx.le (le_max_left sx sy) 2
      nlinarith [sq_nonneg (z 0)]
    have h1 : (z 1) ^ 2 ≤ R ^ 2 * (z 1 / sy) ^ 2 := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hsy)]
      have hpow : sy ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hsy.le (le_max_right sx sy) 2
      nlinarith [sq_nonneg (z 1)]
    have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero hR.le hsq

/-- Explicit Minkowski gauge of `ellipticalBody sx sy`:
`gauge (ellipticalBody sx sy) z = Real.sqrt ((z 0 / sx) ^ 2 + (z 1 / sy) ^ 2)`. -/
theorem gauge_ellipticalBody {sx sy : ℝ} (hsx : 0 < sx) (hsy : 0 < sy)
    (z : EuclideanSpace ℝ (Fin 2)) :
    gauge (ellipticalBody sx sy) z = Real.sqrt ((z 0 / sx) ^ 2 + (z 1 / sy) ^ 2) := by
  let g := Real.sqrt ((z 0 / sx) ^ 2 + (z 1 / sy) ^ 2)
  have hC := (isDisturbanceBody_ellipticalBody hsx hsy).1
  have hg_nn : 0 ≤ g := Real.sqrt_nonneg _
  rcases hg_nn.eq_or_lt with hg0 | hg_pos
  · have hsum : (z 0 / sx) ^ 2 + (z 1 / sy) ^ 2 = 0 := by
      have h0 : Real.sqrt ((z 0 / sx) ^ 2 + (z 1 / sy) ^ 2) = 0 := hg0.symm
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (z 0 / sx) ^ 2 + (z 1 / sy) ^ 2), h0, sq, mul_zero]
    have h0sq : (z 0 / sx) ^ 2 = 0 := by nlinarith [sq_nonneg (z 0 / sx), sq_nonneg (z 1 / sy)]
    have h1sq : (z 1 / sy) ^ 2 = 0 := by nlinarith [sq_nonneg (z 0 / sx), sq_nonneg (z 1 / sy)]
    have hz0 : z 0 = 0 := (div_eq_zero_iff.mp (sq_eq_zero_iff.mp h0sq)).resolve_right hsx.ne'
    have hz1 : z 1 = 0 := (div_eq_zero_iff.mp (sq_eq_zero_iff.mp h1sq)).resolve_right hsy.ne'
    have hz : z = 0 := by ext i; fin_cases i <;> simp [hz0, hz1]
    simp [hz]
  · refine le_antisymm ?_ ?_
    · rw [hC.gauge_le_iff hg_pos]
      refine ⟨g⁻¹ • z, ?_, by dsimp; rw [smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]⟩
      rw [mem_ellipticalBody_iff, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have hsq : g ^ 2 = (z 0 / sx) ^ 2 + (z 1 / sy) ^ 2 := Real.sq_sqrt (by positivity)
      exact le_of_eq <| calc
        (g⁻¹ * z 0 / sx) ^ 2 + (g⁻¹ * z 1 / sy) ^ 2
            = ((z 0 / sx) ^ 2 + (z 1 / sy) ^ 2) / g ^ 2 := by ring
        _ = g ^ 2 / g ^ 2 := by rw [← hsq]
        _ = 1 := div_self (pow_ne_zero 2 hg_pos.ne')
    · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
      have hr0 : 0 < r := (gauge_nonneg _).trans_lt hr
      have hmem : z ∈ r • ellipticalBody sx sy := (hC.gauge_le_iff hr0).mp hr.le
      rcases hmem with ⟨c, hc, rfl⟩
      rw [mem_ellipticalBody_iff] at hc
      have hcalc : ((r • c) 0 / sx) ^ 2 + ((r • c) 1 / sy) ^ 2 =
          r ^ 2 * ((c 0 / sx) ^ 2 + (c 1 / sy) ^ 2) := by
        rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      have hle : Real.sqrt (((r • c) 0 / sx) ^ 2 + ((r • c) 1 / sy) ^ 2) ^ 2 ≤ r ^ 2 := by
        rw [Real.sq_sqrt (by positivity), hcalc]
        exact mul_le_of_le_one_right (sq_nonneg r) hc
      exact le_of_pow_le_pow_left₀ two_ne_zero hr0.le hle

/-- Explicit support function of `ellipticalBody sx sy`:
`supportFun (ellipticalBody sx sy) n = Real.sqrt (sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2)`. -/
theorem supportFun_ellipticalBody {sx sy : ℝ} (hsx : 0 < sx) (hsy : 0 < sy)
    (n : EuclideanSpace ℝ (Fin 2)) :
    supportFun (ellipticalBody sx sy) n = Real.sqrt (sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2) := by
  let h := Real.sqrt (sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2)
  have hle : ∀ c ∈ ellipticalBody sx sy, ⟪n, c⟫_ℝ ≤ h := fun c hc ↦ by
    rw [mem_ellipticalBody_iff] at hc
    rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
      conj_trivial, conj_trivial]
    have hcs : (c 0 * n 0 + c 1 * n 1) ^ 2 ≤
        (sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2) * ((c 0 / sx) ^ 2 + (c 1 / sy) ^ 2) := by
      have hnn : 0 ≤ (sx * n 0 * (c 1 / sy) - sy * n 1 * (c 0 / sx)) ^ 2 := sq_nonneg _
      have hid : (c 0 * n 0 + c 1 * n 1) ^ 2 + (sx * n 0 * (c 1 / sy) - sy * n 1 * (c 0 / sx)) ^ 2 =
          (sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2) * ((c 0 / sx) ^ 2 + (c 1 / sy) ^ 2) := by
        field_simp [hsx.ne', hsy.ne']; ring
      linarith
    have hsq : (c 0 * n 0 + c 1 * n 1) ^ 2 ≤ h ^ 2 := by
      dsimp only [h]; rw [Real.sq_sqrt (by positivity)]
      exact hcs.trans (mul_le_of_le_one_right (by positivity) hc)
    exact (le_abs_self _).trans (le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
      (by simpa [sq_abs] using hsq))
  rcases (Real.sqrt_nonneg (sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2)).eq_or_lt with hh0 | hh_pos
  · have hn0 : n = 0 := by
      have hsq : sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2 = 0 := by
        have h0 : Real.sqrt (sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2) = 0 := hh0.symm
        rw [← Real.sq_sqrt (by positivity : 0 ≤ sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2), h0,
          sq, mul_zero]
      have hn0_0 : n 0 = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (by nlinarith)).resolve_left (sq_pos_of_pos hsx).ne')
      have hn0_1 : n 1 = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (by nlinarith)).resolve_left (sq_pos_of_pos hsy).ne')
      ext i; fin_cases i <;> simp [hn0_0, hn0_1]
    simp [hn0]
  · refine IsGreatest.csSup_eq ⟨⟨WithLp.toLp 2 ![sx ^ 2 * n 0 / h, sy ^ 2 * n 1 / h], ?_, ?_⟩,
        fun _ ⟨c, hc, hy⟩ ↦ hy ▸ hle c hc⟩
    · rw [mem_ellipticalBody_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : h ^ 2 = sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2 := Real.sq_sqrt (by positivity)
      exact le_of_eq <| calc
        (sx ^ 2 * n 0 / h / sx) ^ 2 + (sy ^ 2 * n 1 / h / sy) ^ 2
            = (sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2) / h ^ 2 := by
                field_simp [hsx.ne', hsy.ne', hh_pos.ne']
        _ = h ^ 2 / h ^ 2 := by rw [← hsq]
        _ = 1 := div_self (pow_ne_zero 2 hh_pos.ne')
    · dsimp only
      rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
        conj_trivial, conj_trivial]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : h ^ 2 = sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2 := Real.sq_sqrt (by positivity)
      calc sx ^ 2 * n 0 / h * n 0 + sy ^ 2 * n 1 / h * n 1
          = (sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2) / h := by ring
        _ = h ^ 2 / h := by rw [hsq]
        _ = h := by field_simp [hh_pos.ne']

/-- Explicit gradient of `supportFun (ellipticalBody sx sy)` away from `0`:
$\nabla h_{C_s}(n) = (s_x^2 n_0, s_y^2 n_1) / h_{C_s}(n)$. -/
theorem hasGradientAt_supportFun_ellipticalBody {sx sy : ℝ} (hsx : 0 < sx) (hsy : 0 < sy)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) :
    HasGradientAt (supportFun (ellipticalBody sx sy))
      (WithLp.toLp 2 ![sx ^ 2 * n 0 / supportFun (ellipticalBody sx sy) n,
        sy ^ 2 * n 1 / supportFun (ellipticalBody sx sy) n]) n := by
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ sx ^ 2 * (w 0) ^ 2 + sy ^ 2 * (w 1) ^ 2
  have hq_pos : 0 < q n := by
    rcases ne_or_eq (n 0) 0 with h0 | h0
    · have : 0 < sx ^ 2 * (n 0) ^ 2 := mul_pos (sq_pos_of_pos hsx) (sq_pos_iff.mpr h0)
      dsimp [q]; linarith [mul_nonneg (sq_nonneg sy) (sq_nonneg (n 1))]
    · have h1 : n 1 ≠ 0 := fun h1 ↦ hn (by ext i; fin_cases i <;> simp [h0, h1])
      have : 0 < sy ^ 2 * (n 1) ^ 2 := mul_pos (sq_pos_of_pos hsy) (sq_pos_iff.mpr h1)
      dsimp [q]; linarith [mul_nonneg (sq_nonneg sx) (sq_nonneg (n 0))]
  let p₀ := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0
  let p₁ := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1
  have hq_grad : HasGradientAt q (WithLp.toLp 2 ![2 * sx ^ 2 * n 0, 2 * sy ^ 2 * n 1]) n := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ sx ^ 2 * (w 0) ^ 2)
        ((2 * sx ^ 2 * n 0) • p₀) n := by
      refine ((p₀.hasFDerivAt.pow 2).const_mul (sx ^ 2)).congr_fderiv ?_
      ext v; simp [p₀, EuclideanSpace.proj, PiLp.proj_apply]; ring
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ sy ^ 2 * (w 1) ^ 2)
        ((2 * sy ^ 2 * n 1) • p₁) n := by
      refine ((p₁.hasFDerivAt.pow 2).const_mul (sy ^ 2)).congr_fderiv ?_
      ext v; simp [p₁, EuclideanSpace.proj, PiLp.proj_apply]; ring
    refine (h0.add h1).congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, add_apply, smul_apply, p₀, p₁, EuclideanSpace.proj,
      PiLp.proj_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hcomp := (Real.hasDerivAt_sqrt hq_pos.ne').comp_hasFDerivAt n
    (hasGradientAt_iff_hasFDerivAt.mp hq_grad)
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq_f : supportFun (ellipticalBody sx sy) = fun w ↦ Real.sqrt (q w) :=
    funext (supportFun_ellipticalBody hsx hsy)
  rw [heq_f]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp only [q]
  have hsq_pos : 0 < Real.sqrt (sx ^ 2 * (n 0) ^ 2 + sy ^ 2 * (n 1) ^ 2) := Real.sqrt_pos.mpr hq_pos
  field_simp [hsq_pos.ne']

/-- **Elliptical $C$-intensity comparison bounds**:
$\mu(A) / \max(s_x, s_y) \le \mu_{C_s}(A) \le \mu(A) / \min(s_x, s_y)$. -/
theorem anisotropicIntensity_ellipticalBody_bounds
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {sx sy : ℝ} (hsx : 0 < sx) (hsy : 0 < sy) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    continuousIntensity f A / max sx sy ≤ anisotropicIntensity f (ellipticalBody sx sy) A ∧
      anisotropicIntensity f (ellipticalBody sx sy) A ≤ continuousIntensity f A / min sx sy :=
  have ⟨h1, h2⟩ := ellipticalBody_ball_sandwich hsx hsy
  anisotropicIntensity_bounds_of_ball_sandwich f (isDisturbanceBody_ellipticalBody hsx hsy).1.convex
    (lt_min hsx hsy) min_le_max h1 h2 A

/-- Specializes `anisotropicIntensity_ellipticalBody_bounds` to the benchmark pair
$s = (3/5, 7/5)$ and $s = (7/5, 3/5)$, yielding $[5/7 \cdot \mu(A), 5/3 \cdot \mu(A)]$. -/
theorem anisotropicIntensity_ellipticalBody_three_fifths_seven_fifths
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    (5 / 7 * continuousIntensity f A ≤
        anisotropicIntensity f (ellipticalBody (3 / 5) (7 / 5)) A ∧
      anisotropicIntensity f (ellipticalBody (3 / 5) (7 / 5)) A ≤
        5 / 3 * continuousIntensity f A) ∧
    (5 / 7 * continuousIntensity f A ≤
        anisotropicIntensity f (ellipticalBody (7 / 5) (3 / 5)) A ∧
      anisotropicIntensity f (ellipticalBody (7 / 5) (3 / 5)) A ≤
        5 / 3 * continuousIntensity f A) := by
  have hb₁ := anisotropicIntensity_ellipticalBody_bounds f
    (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num : (0 : ℝ) < 7 / 5) A
  have hb₂ := anisotropicIntensity_ellipticalBody_bounds f
    (by norm_num : (0 : ℝ) < 7 / 5) (by norm_num : (0 : ℝ) < 3 / 5) A
  norm_num [div_eq_mul_inv] at hb₁ hb₂
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end EllipticalBody

end Papers.arxiv_2608_02933
