module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_18433.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Calculus.Gradient

/-!
# Domain Geometry and Boundary Conditions (`arXiv:2606.18433`, Remark 1)

Proves Remark 1 (`\label{remark1}`, `\eqref{boundary_conditions}`) of Mohammed Elhachemy,
*On a class of Reflected Mean-Field Stochastic Differential Equations with jumps*
(`arXiv:2606.18433`), together with smooth defining domains for open Euclidean balls `B(0, R)`
and the non-convex two-dimensional annulus `{1 < ‖x‖ < 3}`.

## Main declarations

* `Papers.«arxiv-2606.18433».exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain`: Remark 1(1),
  existence of `c₀ > 0` satisfying `\eqref{boundary_conditions}` for any $C_b^2$ smooth
  defining domain.
* `Papers.«arxiv-2606.18433».satisfiesConvexBoundaryCond_of_convex`: Remark 1(2), the
  $c_0 = +\infty$ boundary inequality for convex smooth defining domains.
* `Papers.«arxiv-2606.18433».ballDefiningFn`, `isSmoothDefiningDomain_ball`,
  `satisfiesConvexBoundaryCond_ball`: $C_b^2$ defining function for open Euclidean balls `B(0, R)`.
* `Papers.«arxiv-2606.18433».annulusSet`, `annulusDefiningFn`, `isSmoothDefiningDomain_annulus`,
  `gradient_annulusDefiningFn_on_inner`, `gradient_annulusDefiningFn_on_outer`: $C_b^2$ smooth
  defining data for the non-convex 2D annulus `{1 < ‖x‖ < 3}`.

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 2, `\label{remark1}` and
  `\eqref{boundary_conditions}` (lines 131–143).

## Formalization notes

None for Remark 1.
-/

public section

noncomputable section

open Filter Function Metric Set TauCeti
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2606_18433

/-! ### 1. Proof of Remark 1 (`\label{remark1}`) -/

section Remark1

private lemma phi_nonneg_on_closure {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hCont : Continuous φ)
    (hPos : ∀ x, x ∈ G ↔ 0 < φ x) {x' : EuclideanSpace ℝ (Fin d)} (hx' : x' ∈ closure G) :
    0 ≤ φ x' := by
  have hsub : G ⊆ {y | 0 ≤ φ y} := fun y hy ↦ ((hPos y).mp hy).le
  have hclosed : IsClosed {y | 0 ≤ φ y} := isClosed_le continuous_const hCont
  exact closure_minimal hsub hclosed hx'

/-- **Remark 1, Part (1)** (`\label{remark1}`, `\eqref{boundary_conditions}`):
every smooth defining domain $(G, \varphi)$ satisfies
$\frac{1}{2 c_0} |x - x'|^2 + (x' - x) \cdot D\varphi(x) \ge 0$ for some $c_0 > 0$. -/
theorem exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsSmoothDefiningDomain G φ) :
    ∃ c₀ : ℝ, SatisfiesBoundaryCond G φ c₀ := by
  rcases isSmoothDefiningDomain_iff.mp hG with
    ⟨_, _, _, _, hC2, _, _, hBdd2, hPos, hFront, _⟩
  let M₂ : ℝ := max 1 (sSup (Set.range fun y ↦ ‖fderiv ℝ (fderiv ℝ φ) y‖))
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₂_bound : ∀ y : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M₂ := fun y ↦
    (le_csSup hBdd2 (Set.mem_range_self y)).trans (le_max_right _ _)
  refine ⟨1 / (2 * M₂), satisfiesBoundaryCond_iff.mpr ⟨by positivity, fun x hx x' hx' ↦ ?_⟩⟩
  have hx_zero : φ x = 0 := (hFront x).mp hx
  have hx'_nonneg : 0 ≤ φ x' := phi_nonneg_on_closure hC2.continuous hPos hx'
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (x' - x)
  let g : ℝ → ℝ := fun t ↦ φ (γ t)
  have hγ_c2 : ContDiff ℝ 2 γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_c2 : ContDiff ℝ (1 + 1 : ℕ) g := hC2.comp hγ_c2
  have hγ_deriv : ∀ t, HasDerivAt γ (x' - x) t := fun t ↦
    (((hasDerivAt_id t).smul_const (x' - x)).const_add x).congr_deriv (one_smul ℝ _)
  have hg_deriv : ∀ t, HasDerivAt g (fderiv ℝ φ (γ t) (x' - x)) t := fun t ↦
    ((hC2.differentiable (by norm_num) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
  have hdf_diff : Differentiable ℝ (fderiv ℝ φ) :=
    (hC2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hdg_deriv : ∀ t,
      HasDerivAt (fun s ↦ fderiv ℝ φ (γ s) (x' - x))
        (fderiv ℝ (fderiv ℝ φ) (γ t) (x' - x) (x' - x)) t := fun t ↦ by
    have h1 := ((hdf_diff (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
    exact (ContinuousLinearMap.apply ℝ ℝ (x' - x)).hasFDerivAt.comp_hasDerivAt t h1
  have hiter2 : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (1 + 1) g (Set.Icc 0 1) y‖ ≤ M₂ * ‖x' - x‖ ^ 2 := by
    intro y hy
    have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hdg_eq : EqOn (derivWithin g (Set.Icc 0 1)) (fun t ↦ fderiv ℝ φ (γ t) (x' - x))
        (Set.Icc 0 1) := fun t ht ↦ by
      rw [(hg_deriv t).differentiableAt.derivWithin (hud t ht), (hg_deriv t).deriv]
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rw [derivWithin_congr hdg_eq (hdg_eq hy),
      (hdg_deriv y).differentiableAt.derivWithin (hud y hy), (hdg_deriv y).deriv]
    calc ‖fderiv ℝ (fderiv ℝ φ) (γ y) (x' - x) (x' - x)‖
        ≤ ‖fderiv ℝ (fderiv ℝ φ) (γ y) (x' - x)‖ * ‖x' - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ φ) (γ y)‖ * ‖x' - x‖) * ‖x' - x‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fderiv ℝ φ) (γ y)‖ * ‖x' - x‖ ^ 2 := by ring
      _ ≤ M₂ * ‖x' - x‖ ^ 2 := by gcongr; exact hM₂_bound (γ y)
  have hrem := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) (x := 1) (n := 1)
    hg_c2.contDiffOn (right_mem_Icc.mpr zero_le_one) hiter2
  have hP1 : taylorWithinEval g 1 (Set.Icc 0 1) 0 1 = ⟪x' - x, gradient φ x⟫_ℝ := by
    have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
      uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, inv_one, one_mul, pow_zero, pow_one, sub_zero, smul_eq_mul, mul_one]
    have hg0 : g 0 = 0 := by simp [g, γ, hx_zero]
    have hdg0 : derivWithin g (Set.Icc 0 1) 0 = ⟪x' - x, gradient φ x⟫_ℝ := by
      rw [(hg_deriv 0).differentiableAt.derivWithin hud, (hg_deriv 0).deriv]
      simp [γ]
    rw [hg0, hdg0, zero_add]
  rw [hP1, Real.norm_eq_abs, Nat.factorial_one, Nat.cast_one, div_one, sub_zero, one_pow,
    mul_one] at hrem
  have hg1 : g 1 = φ x' := by simp [g, γ]
  rw [hg1] at hrem
  have hle : φ x' - ⟪x' - x, gradient φ x⟫_ℝ ≤ M₂ * ‖x' - x‖ ^ 2 :=
    (le_abs_self _).trans hrem
  have hcoef : (1 / (2 * (1 / (2 * M₂)))) = M₂ := by field_simp [hM₂_pos.ne']
  rw [hcoef, norm_sub_rev]
  linarith

/-- **Remark 1, Part (2)** (`\label{remark1}`):
if $G$ is convex, then the boundary condition holds with $c_0 = +\infty$, i.e.,
$(x' - x) \cdot D\varphi(x) \ge 0$ for all $x \in \partial G$ and $x' \in \overline{G}$. -/
theorem satisfiesConvexBoundaryCond_of_convex {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsSmoothDefiningDomain G φ) (hconv : Convex ℝ G) :
    SatisfiesConvexBoundaryCond G φ := by
  rcases isSmoothDefiningDomain_iff.mp hG with ⟨_, _, _, _, hC2, _, _, _, hPos, hFront, _⟩
  rw [satisfiesConvexBoundaryCond_iff]
  intro x hx x' hx'
  have hx_zero : φ x = 0 := (hFront x).mp hx
  have hx_cl : x ∈ closure G := frontier_subset_closure hx
  have hconv_cl : Convex ℝ (closure G) := hconv.closure
  let g : ℝ → ℝ := fun t ↦ φ (x + t • (x' - x))
  have hg_deriv : HasDerivAt g ⟪x' - x, gradient φ x⟫_ℝ (0 : ℝ) := by
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (x' - x)) (x' - x) (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (x' - x)).const_add x).congr_deriv (one_smul ℝ _)
    have hf :=
      ((hC2.differentiable (by norm_num) (x + (0 : ℝ) • (x' - x))).hasFDerivAt).comp_hasDerivAt
        (0 : ℝ) hγ
    change HasDerivAt g ((fderiv ℝ φ (x + (0 : ℝ) • (x' - x))) (x' - x)) (0 : ℝ) at hf
    simpa [real_inner_comm] using hf
  have htend : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0)
      (𝓝 ⟪x' - x, gradient φ x⟫_ℝ) := by
    have hslope := (hasDerivAt_iff_tendsto_slope_zero).mp hg_deriv
    have hmono := hslope.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    simpa [zero_add, smul_eq_mul, div_eq_inv_mul] using hmono
  have hnonneg : ∀ᶠ t in 𝓝[>] 0, 0 ≤ (g t - g 0) / t := by
    filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds <|
      isOpen_Iio.mem_nhds zero_lt_one)] with t ⟨ht0, ht1⟩
    have hmem_cl : x + t • (x' - x) ∈ closure G := by
      have heq : (1 - t) • x + t • x' = x + t • (x' - x) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [← heq]
      exact hconv_cl hx_cl hx' (by linarith [ht1.out]) ht0.out.le (by linarith)
    have hg0 : g 0 = 0 := by simp [g, hx_zero]
    have hgt : 0 ≤ g t := phi_nonneg_on_closure hC2.continuous hPos hmem_cl
    rw [hg0, sub_zero]
    exact div_nonneg hgt ht0.out.le
  exact ge_of_tendsto htend hnonneg

end Remark1

/-! ### 2. Smooth Defining Domains for Balls and Non-Convex Annuli -/

section ConcreteDomains

/-- Smooth $C_b^2(\mathbb{R}^d)$ defining function for the open Euclidean ball `Metric.ball 0 R`:
$\varphi_R(x) = \frac{R}{2} \arctan\!\left(\frac{R^2 - |x|^2}{R^2}\right)$. -/
def ballDefiningFn (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (R / 2) * Real.arctan ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2)

/-- Unfolding of `ballDefiningFn`. -/
theorem ballDefiningFn_def (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballDefiningFn d R x = (R / 2) * Real.arctan ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2) := by
  rfl

private lemma hasGradientAt_ballDefiningFn {d : ℕ} {R : ℝ} (hR : R ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (ballDefiningFn d R)
      ((-1 / (R * (1 + ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2) ^ 2))) • x) x := by
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa [sub_zero] using hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x
  let f : ℝ → ℝ := fun s ↦ (R / 2) * Real.arctan ((R ^ 2 - s) / R ^ 2)
  have hu : HasDerivAt (fun s : ℝ ↦ (R ^ 2 - s) / R ^ 2) (-1 / R ^ 2) (‖x‖ ^ 2) := by
    have h1 := ((hasDerivAt_const (‖x‖ ^ 2) (R ^ 2)).sub (hasDerivAt_id (‖x‖ ^ 2))).div_const
      (R ^ 2)
    refine h1.congr_deriv ?_
    ring
  have hf : HasDerivAt f
      ((R / 2) * (1 / (1 + ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2) ^ 2) * (-1 / R ^ 2))) (‖x‖ ^ 2) :=
    (hu.arctan).const_mul (R / 2)
  have hg := HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
    hf hsq
  change HasGradientAt (ballDefiningFn d R) _ x at hg
  have hc : ((R / 2) * (1 / (1 + ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2) ^ 2) * (-1 / R ^ 2))) •
      ((2 : ℝ) • x) = (-1 / (R * (1 + ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2) ^ 2))) • x := by
    rw [smul_smul]
    congr 1
    field_simp [hR]
  rw [hc] at hg
  exact hg

/-- Gradient of `ballDefiningFn d R` at `x`: `-(R * (1 + ((R^2 - ‖x‖^2)/R^2)^2))⁻¹ • x`. -/
theorem gradient_ballDefiningFn {d : ℕ} {R : ℝ} (hR : R ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (ballDefiningFn d R) x =
      (-1 / (R * (1 + ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2) ^ 2))) • x :=
  (hasGradientAt_ballDefiningFn hR x).gradient

/-- On the boundary sphere `‖x‖ = R`, `gradient (ballDefiningFn d R) x = (-1 / R) • x`. -/
@[simp]
theorem gradient_ballDefiningFn_of_norm_eq {d : ℕ} {R : ℝ} (hR : R ≠ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = R) :
    gradient (ballDefiningFn d R) x = (-1 / R) • x := by
  rw [gradient_ballDefiningFn hR x, hx]
  simp [sub_self, zero_div, zero_pow two_ne_zero]

/-- For `0 < d` and `0 < R`, `Metric.ball 0 R` with `ballDefiningFn d R` satisfies
`IsSmoothDefiningDomain`. -/
theorem isSmoothDefiningDomain_ball {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    IsSmoothDefiningDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballDefiningFn d R) := by
  have hR_ne : R ≠ 0 := hR.ne'
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩⟩
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp ⟨0, hd⟩) h
    simp at h0
  have hOpen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := isOpen_ball
  have hConn : IsPreconnected (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    (convex_ball 0 R).isPreconnected
  have hBdd : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isBounded_ball
  have hNE : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty := ⟨0, mem_ball_self hR⟩
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (R ^ 2 - ‖y‖ ^ 2) / R ^ 2
  have hu_c2 : ContDiff ℝ 2 u :=
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const (R ^ 2))
  have hC2 : ContDiff ℝ 2 (ballDefiningFn d R) :=
    contDiff_const.mul (hu_c2.arctan)
  have hBdd0 : BddAbove (Set.range fun x ↦ |ballDefiningFn d R x|) := by
    refine ⟨(R / 2) * (Real.pi / 2), ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [ballDefiningFn_def, abs_mul, abs_of_pos (half_pos hR)]
    have harc : |Real.arctan ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2)| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    exact mul_le_mul_of_nonneg_left harc (half_pos hR).le
  have hBdd1 : BddAbove (Set.range fun x ↦ ‖fderiv ℝ (ballDefiningFn d R) x‖) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [← norm_gradient_eq_norm_fderiv, gradient_ballDefiningFn hR_ne x, norm_smul,
      Real.norm_eq_abs, abs_div, abs_neg, abs_one,
      abs_of_pos (mul_pos hR (by positivity))]
    rw [one_div, inv_mul_le_iff₀ (mul_pos hR (by positivity))]
    by_cases hxR : ‖x‖ ≤ 2 * R
    · have h1 : 1 ≤ 1 + ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      calc ‖x‖ ≤ 2 * R := hxR
        _ = 2 * R * 1 := by ring
        _ ≤ 2 * R * (1 + ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2) ^ 2) := by gcongr
        _ = (R * (1 + ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2) ^ 2)) * 2 := by ring
    · have hxgt : 2 * R < ‖x‖ := lt_of_not_ge hxR
      set s := ‖x‖ / R
      have hs : 2 < s := by rw [lt_div_iff₀ hR]; exact hxgt
      have hsq : 1 + ((R ^ 2 - ‖x‖ ^ 2) / R ^ 2) ^ 2 = 1 + (1 - s ^ 2) ^ 2 := by
        congr 2; simp only [s]; field_simp [hR_ne]
      rw [hsq]
      have hs_bound : s ≤ 2 * (1 + (1 - s ^ 2) ^ 2) := by nlinarith [sq_nonneg (s - 2)]
      calc ‖x‖ = R * s := by simp only [s]; field_simp [hR_ne]
        _ ≤ R * (2 * (1 + (1 - s ^ 2) ^ 2)) := by gcongr
        _ = (R * (1 + (1 - s ^ 2) ^ 2)) * 2 := by ring
  have hBdd2 : BddAbove (Set.range fun x ↦ ‖fderiv ℝ (fderiv ℝ (ballDefiningFn d R)) x‖) := by
    let α : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ -1 / (R * (1 + ((R ^ 2 - ‖y‖ ^ 2) / R ^ 2) ^ 2))
    have hg1_eq : fderiv ℝ (ballDefiningFn d R) = fun y ↦ α y • innerSL ℝ y := by
      ext y v
      rw [← inner_gradient_left, gradient_ballDefiningFn hR_ne y]
      simp [α, real_inner_smul_left]
    have hα_deriv : ∀ y : EuclideanSpace ℝ (Fin d),
        HasFDerivAt α ((-4 * u y / (R ^ 3 * (1 + u y ^ 2) ^ 2)) • innerSL ℝ y) y := fun y ↦ by
      have hsq : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) ((2 : ℝ) • y) y := by
        simpa [sub_zero] using hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) y
      let us : ℝ → ℝ := fun s ↦ (R ^ 2 - s) / R ^ 2
      have hus : HasDerivAt us (-1 / R ^ 2) (‖y‖ ^ 2) := by
        refine (((hasDerivAt_const (‖y‖ ^ 2) (R ^ 2)).sub
          (hasDerivAt_id (‖y‖ ^ 2))).div_const (R ^ 2)).congr_deriv ?_
        ring
      have hden_d : HasDerivAt (fun s : ℝ ↦ R * (1 + us s ^ 2))
          (2 * R * us (‖y‖ ^ 2) * (-1 / R ^ 2)) (‖y‖ ^ 2) := by
        refine (((hus.pow 2).const_add 1).const_mul R).congr_deriv ?_
        ring
      have hden_ne : R * (1 + us (‖y‖ ^ 2) ^ 2) ≠ 0 := by positivity
      have hgrad := HasDerivAt.comp_hasGradientAt (g := fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
        ((hden_d.inv hden_ne).const_mul (-1 : ℝ)) hsq
      have hf := hasGradientAt_iff_hasFDerivAt.mp hgrad
      have hα_eq : α = fun z ↦ (-1 : ℝ) * (R * (1 + us (‖z‖ ^ 2) ^ 2))⁻¹ := by
        ext z; simp [α, us, div_eq_mul_inv]
      change HasFDerivAt (fun z ↦ (-1 : ℝ) * (R * (1 + us (‖z‖ ^ 2) ^ 2))⁻¹) _ y at hf
      rw [hα_eq]
      refine hf.congr_fderiv ?_
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
        smul_apply, innerSL_apply_apply, smul_eq_mul, u, us]
      field_simp [hR_ne]
      ring
    refine ⟨1 / R + 8 / R, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [hg1_eq]
    let ι : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
    have hinner : HasFDerivAt (fun y ↦ innerSL ℝ y) ι x := by
      have heq : (fun y ↦ innerSL ℝ (E := EuclideanSpace ℝ (Fin d)) y) = ι := by
        ext y w; simp [ι]
      rw [heq]
      exact ι.hasFDerivAt
    have hprod : HasFDerivAt (fun y ↦ α y • innerSL ℝ y)
        (α x • ι +
          ((-4 * u x / (R ^ 3 * (1 + u x ^ 2) ^ 2)) • innerSL ℝ x).smulRight (innerSL ℝ x))
        x :=
      (hα_deriv x).smul hinner
    rw [hprod.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    have ht1 : ‖((-4 * u x / (R ^ 3 * (1 + u x ^ 2) ^ 2)) * ⟪x, v⟫_ℝ) • innerSL ℝ x‖ ≤
        (8 / R) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
      have hux_norm : ‖x‖ ^ 2 / R ^ 2 = 1 - u x := by
        simp only [u]; field_simp [hR_ne]; ring
      have hbound : 4 * |u x| * ‖x‖ ^ 2 ≤ 8 * R ^ 2 * (1 + u x ^ 2) ^ 2 := by
        have h1 : |u x| * (1 - u x) ≤ 2 * (1 + u x ^ 2) ^ 2 := by
          have hsq1 : |u x| ≤ 1 + u x ^ 2 := by
            rcases abs_choice (u x) with h | h <;> nlinarith [sq_nonneg (u x)]
          have hsq2 : |u x| * (1 - u x) ≤ |u x| + u x ^ 2 := by
            calc |u x| * (1 - u x) = |u x| + |u x| * (-u x) := by ring
              _ ≤ |u x| + |u x| * |u x| := by gcongr; exact neg_le_abs (u x)
              _ = |u x| + u x ^ 2 := by rw [← sq, sq_abs]
          nlinarith [sq_nonneg (u x), sq_nonneg (1 + u x ^ 2 - 1)]
        calc 4 * |u x| * ‖x‖ ^ 2 = 4 * R ^ 2 * (|u x| * (‖x‖ ^ 2 / R ^ 2)) := by
              field_simp [hR_ne]
          _ = 4 * R ^ 2 * (|u x| * (1 - u x)) := by rw [hux_norm]
          _ ≤ 4 * R ^ 2 * (2 * (1 + u x ^ 2) ^ 2) := by gcongr
          _ = 8 * R ^ 2 * (1 + u x ^ 2) ^ 2 := by ring
      calc |-4 * u x / (R ^ 3 * (1 + u x ^ 2) ^ 2) * ⟪x, v⟫_ℝ| * ‖x‖
          = (4 * |u x| / (R ^ 3 * (1 + u x ^ 2) ^ 2) * |⟪x, v⟫_ℝ|) * ‖x‖ := by
            rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num),
              abs_of_pos (mul_pos (pow_pos hR 3) (by positivity))]
        _ ≤ (4 * |u x| / (R ^ 3 * (1 + u x ^ 2) ^ 2) * (‖x‖ * ‖v‖)) * ‖x‖ := by
            gcongr
            exact abs_real_inner_le_norm x v
        _ = (4 * |u x| * ‖x‖ ^ 2) / (R ^ 3 * (1 + u x ^ 2) ^ 2) * ‖v‖ := by ring
        _ ≤ (8 * R ^ 2 * (1 + u x ^ 2) ^ 2) / (R ^ 3 * (1 + u x ^ 2) ^ 2) * ‖v‖ := by
            gcongr
        _ = (8 / R) * ‖v‖ := by field_simp [hR_ne]
    have ht2 : ‖α x • ι v‖ ≤ (1 / R) * ‖v‖ := by
      have hιv : ι v = innerSL ℝ v := by ext w; simp [ι]
      rw [hιv, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
      have hα_abs : |α x| ≤ 1 / R := by
        simp only [α, abs_div, abs_neg, abs_one]
        rw [abs_of_pos (mul_pos hR (by positivity))]
        exact one_div_le_one_div_of_le hR
          (le_mul_of_one_le_right hR.le (le_add_of_nonneg_right (sq_nonneg _)))
      exact mul_le_mul_of_nonneg_right hα_abs (norm_nonneg v)
    calc ‖α x • ι v +
            ((-4 * u x / (R ^ 3 * (1 + u x ^ 2) ^ 2)) * ⟪x, v⟫_ℝ) • innerSL ℝ x‖
        ≤ ‖α x • ι v‖ +
            ‖((-4 * u x / (R ^ 3 * (1 + u x ^ 2) ^ 2)) * ⟪x, v⟫_ℝ) • innerSL ℝ x‖ :=
          norm_add_le _ _
      _ ≤ (1 / R) * ‖v‖ + (8 / R) * ‖v‖ := add_le_add ht2 ht1
      _ = (1 / R + 8 / R) * ‖v‖ := by ring
  have hPos : ∀ x, x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ↔ 0 < ballDefiningFn d R x := by
    intro x
    rw [mem_ball_zero_iff, ballDefiningFn_def, mul_pos_iff_of_pos_left (half_pos hR),
      Real.arctan_pos, div_pos_iff_of_pos_right (sq_pos_of_pos hR), sub_pos]
    constructor
    · intro hx; exact sq_lt_sq' (by linarith [norm_nonneg x]) hx
    · intro hx; simpa [abs_norm] using abs_lt_of_sq_lt_sq hx hR.le
  have hFront : ∀ x, x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ↔
      ballDefiningFn d R x = 0 := by
    intro x
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) hR_ne, mem_sphere_zero_iff_norm,
      ballDefiningFn_def, mul_eq_zero, or_iff_right (half_pos hR).ne', Real.arctan_eq_zero_iff,
      div_eq_zero_iff, or_iff_left (sq_pos_of_pos hR).ne', sub_eq_zero]
    constructor
    · intro hx; rw [hx]
    · intro hx
      exact (sq_eq_sq₀ (norm_nonneg x) hR.le).mp hx.symm
  have hGrad : ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
      ‖gradient (ballDefiningFn d R) x‖ = 1 := by
    intro x hx
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) hR_ne, mem_sphere_zero_iff_norm] at hx
    rw [gradient_ballDefiningFn_of_norm_eq hR_ne hx, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
      abs_one, abs_of_pos hR, hx, one_div_mul_cancel hR_ne]
  exact isSmoothDefiningDomain_iff.mpr
    ⟨hOpen, hConn, hBdd, hNE, hC2, hBdd0, hBdd1, hBdd2, hPos, hFront, hGrad⟩

/-- On open Euclidean balls `Metric.ball 0 R`, the convex boundary condition holds
(`c₀ = +∞`). -/
theorem satisfiesConvexBoundaryCond_ball {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    SatisfiesConvexBoundaryCond (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
      (ballDefiningFn d R) :=
  satisfiesConvexBoundaryCond_of_convex (isSmoothDefiningDomain_ball hd hR) (convex_ball 0 R)

/-- Non-convex 2D open annulus `{x ∈ ℝ² | 1 < ‖x‖ < 3}`. -/
def annulusSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 1 < ‖x‖ ∧ ‖x‖ < 3}

/-- Membership characterization of `annulusSet`. -/
@[simp]
theorem mem_annulusSet {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ annulusSet ↔ 1 < ‖x‖ ∧ ‖x‖ < 3 :=
  Iff.rfl

/-- Smooth $C_b^2(\mathbb{R}^2)$ defining function for `annulusSet`:
$\varphi_{\mathrm{ann}}(x) = \arctan\!\left(\frac{(|x|^2 - 1)(9 - |x|^2)}{4|x|^2 + 12}\right)$. -/
def annulusDefiningFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan (((‖x‖ ^ 2 - 1) * (9 - ‖x‖ ^ 2)) / (4 * ‖x‖ ^ 2 + 12))

/-- Definitional expansion of `annulusDefiningFn`. -/
theorem annulusDefiningFn_def (x : EuclideanSpace ℝ (Fin 2)) :
    annulusDefiningFn x =
      Real.arctan (((‖x‖ ^ 2 - 1) * (9 - ‖x‖ ^ 2)) / (4 * ‖x‖ ^ 2 + 12)) := by
  rfl

private def annulusBeta (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let s := ‖x‖ ^ 2
  (-8 * s ^ 2 - 48 * s + 312) / ((4 * s + 12) ^ 2 + ((s - 1) * (9 - s)) ^ 2)

private lemma hasGradientAt_annulusDefiningFn (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt annulusDefiningFn (annulusBeta x • x) x := by
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa [sub_zero] using hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) x
  let p : ℝ → ℝ := fun s ↦ (s - 1) * (9 - s)
  let q : ℝ → ℝ := fun s ↦ 4 * s + 12
  have hp : HasDerivAt p (10 - 2 * ‖x‖ ^ 2) (‖x‖ ^ 2) := by
    have hp1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 (‖x‖ ^ 2) :=
      (hasDerivAt_id (‖x‖ ^ 2)).sub_const 1
    have hp2 : HasDerivAt (fun s : ℝ ↦ 9 - s) (-1) (‖x‖ ^ 2) := by
      have h0 := (hasDerivAt_id (‖x‖ ^ 2)).neg.const_add 9
      exact h0.congr_deriv (by ring)
    exact (hp1.mul hp2).congr_deriv (by ring)
  have hq : HasDerivAt q 4 (‖x‖ ^ 2) := by
    have h0 := ((hasDerivAt_id (‖x‖ ^ 2)).const_mul 4).add_const 12
    exact h0.congr_deriv (by ring)
  have hq_ne : q (‖x‖ ^ 2) ≠ 0 := by dsimp [q]; positivity
  have harc := HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
    ((hp.div hq hq_ne).arctan) hsq
  change HasGradientAt annulusDefiningFn _ x at harc
  have hc : (1 / (1 + (p / q) (‖x‖ ^ 2) ^ 2) *
      (((10 - 2 * ‖x‖ ^ 2) * q (‖x‖ ^ 2) - p (‖x‖ ^ 2) * 4) / q (‖x‖ ^ 2) ^ 2)) •
      ((2 : ℝ) • x) = annulusBeta x • x := by
    rw [smul_smul]
    congr 1
    dsimp [annulusBeta, p, q]
    have hden_ne : (4 * ‖x‖ ^ 2 + 12) ^ 2 + ((‖x‖ ^ 2 - 1) * (9 - ‖x‖ ^ 2)) ^ 2 ≠ 0 := by
      positivity
    field_simp [hq_ne, hden_ne]
    ring
  rw [hc] at harc
  exact harc

private lemma gradient_annulusDefiningFn (x : EuclideanSpace ℝ (Fin 2)) :
    gradient annulusDefiningFn x = annulusBeta x • x :=
  (hasGradientAt_annulusDefiningFn x).gradient

/-- On the inner boundary `‖x‖ = 1`, `gradient annulusDefiningFn x = x` (inward unit normal). -/
@[simp]
theorem gradient_annulusDefiningFn_on_inner {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    gradient annulusDefiningFn x = x := by
  rw [gradient_annulusDefiningFn]
  have hβ : annulusBeta x = 1 := by
    simp [annulusBeta, hx]
    norm_num
  rw [hβ, one_smul]

/-- On the outer boundary `‖x‖ = 3`, `gradient annulusDefiningFn x = (-1 / 3 : ℝ) • x`
(inward unit normal). -/
@[simp]
theorem gradient_annulusDefiningFn_on_outer {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 3) :
    gradient annulusDefiningFn x = (-1 / 3 : ℝ) • x := by
  rw [gradient_annulusDefiningFn]
  have hβ : annulusBeta x = -1 / 3 := by
    simp [annulusBeta, hx]
    norm_num
  rw [hβ]

/-- Closure of `annulusSet` is `{x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 3}`. -/
theorem closure_annulusSet :
    closure annulusSet = {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 3} := by
  apply Subset.antisymm
  · refine closure_minimal (fun x hx ↦ ⟨hx.1.le, hx.2.le⟩) ?_
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x ⟨hx1, hx3⟩
    by_cases h1 : 1 < ‖x‖
    · by_cases h3 : ‖x‖ < 3
      · exact subset_closure ⟨h1, h3⟩
      · have hx_eq : ‖x‖ = 3 := le_antisymm hx3 (not_lt.mp h3)
        rw [Metric.mem_closure_iff]
        intro ε hε
        let t : ℝ := max (1 / 2 : ℝ) (1 - ε / 6)
        have ht_lt : t < 1 := max_lt (by norm_num) (by linarith)
        have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        refine ⟨t • x, ?_, ?_⟩
        · simp only [mem_annulusSet, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hx_eq]
          constructor <;> linarith [le_max_left (1 / 2 : ℝ) (1 - ε / 6)]
        · rw [dist_eq_norm, show x - t • x = (1 - t) • x by rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht_lt), hx_eq]
          have : 1 - t ≤ ε / 6 := by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 6)]
          linarith
    · have hx_eq : ‖x‖ = 1 := le_antisymm (not_lt.mp h1) hx1
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := min 2 (1 + ε / 2)
      have ht_gt : 1 < t := lt_min (by norm_num) (by linarith)
      have ht_pos : 0 < t := zero_lt_one.trans ht_gt
      refine ⟨t • x, ?_, ?_⟩
      · simp only [mem_annulusSet, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hx_eq]
        constructor <;> linarith [min_le_left (2 : ℝ) (1 + ε / 2)]
      · rw [dist_eq_norm, show x - t • x = (1 - t) • x by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht_gt), neg_sub, hx_eq, mul_one]
        linarith [min_le_right (2 : ℝ) (1 + ε / 2)]

/-- Frontier of `annulusSet` is `{x | ‖x‖ = 1 ∨ ‖x‖ = 3}`. -/
theorem frontier_annulusSet :
    frontier annulusSet = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1 ∨ ‖x‖ = 3} := by
  have hOpen : IsOpen annulusSet :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  rw [show frontier annulusSet = closure annulusSet \ interior annulusSet from rfl,
    hOpen.interior_eq, closure_annulusSet]
  ext x
  rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  change ((1 ≤ ‖x‖ ∧ ‖x‖ ≤ 3) ∧ ¬(1 < ‖x‖ ∧ ‖x‖ < 3)) ↔ (‖x‖ = 1 ∨ ‖x‖ = 3)
  constructor
  · rintro ⟨⟨h1, h3⟩, hnot⟩
    by_cases h1e : ‖x‖ = 1
    · exact Or.inl h1e
    · right
      have h1lt : 1 < ‖x‖ := lt_of_le_of_ne h1 (Ne.symm h1e)
      have : ¬ ‖x‖ < 3 := fun h3lt ↦ hnot ⟨h1lt, h3lt⟩
      exact le_antisymm h3 (not_lt.mp this)
  · intro hx
    rcases hx with h1 | h3
    · exact ⟨⟨h1.ge, by linarith⟩, fun ⟨hlt, _⟩ ↦ by linarith⟩
    · exact ⟨⟨by linarith, h3.le⟩, fun ⟨_, hlt⟩ ↦ by linarith⟩

private lemma annulus_isPreconnected : IsPreconnected annulusSet := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ p.1 • (Real.cos p.2 • e0 + Real.sin p.2 • e1)
  have hΦ_cont : Continuous Φ :=
    continuous_fst.smul
      (((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
        ((Real.continuous_sin.comp continuous_snd).smul continuous_const))
  have hΦ_norm : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ‖Φ p‖ = p.1 := by
    intro p hp
    have hsq : ‖Real.cos p.2 • e0 + Real.sin p.2 • e1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, e0, e1, Real.cos_sq_add_sin_sq]
    have hunit : ‖Real.cos p.2 • e0 + Real.sin p.2 • e1‖ = 1 := by
      nlinarith [norm_nonneg (Real.cos p.2 • e0 + Real.sin p.2 • e1)]
    dsimp only [Φ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, hunit, mul_one]
  have himg : Φ '' (Set.Ioo (1 : ℝ) 3 ×ˢ Set.univ) = annulusSet := by
    ext x
    constructor
    · rintro ⟨p, ⟨⟨h1, h3⟩, _⟩, rfl⟩
      rw [mem_annulusSet, hΦ_norm p (by linarith)]
      exact ⟨h1, h3⟩
    · intro hx
      rw [mem_annulusSet] at hx
      have hpos : 0 < ‖x‖ := by linarith
      let u0 : ℝ := x.ofLp 0 / ‖x‖
      let u1 : ℝ := x.ofLp 1 / ‖x‖
      have hunit : u0 ^ 2 + u1 ^ 2 = 1 := by
        have hnorm : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two, Real.norm_eq_abs]
        dsimp [u0, u1]
        field_simp [hpos.ne']
        linarith
      have hu0_bdd : -1 ≤ u0 ∧ u0 ≤ 1 := ⟨by nlinarith [sq_nonneg u1], by nlinarith [sq_nonneg u1]⟩
      let θ0 : ℝ := Real.arccos u0
      let θ : ℝ := if 0 ≤ u1 then θ0 else -θ0
      refine ⟨(‖x‖, θ), ⟨hx, Set.mem_univ _⟩, ?_⟩
      have hcos : Real.cos θ = u0 := by
        by_cases hu1 : 0 ≤ u1
        · simp [θ, θ0, hu1, Real.cos_arccos hu0_bdd.1 hu0_bdd.2]
        · simp [θ, θ0, hu1, Real.cos_arccos hu0_bdd.1 hu0_bdd.2]
      have hsin : Real.sin θ = u1 := by
        have hs0 : Real.sin θ0 = √(1 - u0 ^ 2) := Real.sin_arccos u0
        have hsub : 1 - u0 ^ 2 = u1 ^ 2 := by linarith
        rw [hsub, Real.sqrt_sq_eq_abs] at hs0
        by_cases hu1 : 0 ≤ u1
        · simp [θ, hu1, hs0, abs_of_nonneg hu1]
        · have hu1' : u1 < 0 := lt_of_not_ge hu1
          simp [θ, hu1, Real.sin_neg, hs0, abs_of_neg hu1']
      ext i
      fin_cases i
      · simp [Φ, e0, e1, hcos, u0, mul_div_cancel₀ _ hpos.ne']
      · simp [Φ, e0, e1, hsin, u1, mul_div_cancel₀ _ hpos.ne']
  rw [← himg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image Φ hΦ_cont.continuousOn

private def annulusNumFn (s : ℝ) : ℝ := -8 * s ^ 2 - 48 * s + 312

private def annulusDenFn (s : ℝ) : ℝ := (4 * s + 12) ^ 2 + ((s - 1) * (9 - s)) ^ 2

private lemma annulusDenFn_ge (s : ℝ) (hs : 0 ≤ s) : 144 ≤ annulusDenFn s := by
  have h1 : 12 ≤ 4 * s + 12 := by linarith
  have hsq : 144 ≤ (4 * s + 12) ^ 2 := by nlinarith
  have hnonneg : 0 ≤ ((s - 1) * (9 - s)) ^ 2 := sq_nonneg _
  dsimp [annulusDenFn]
  linarith

private lemma annulusDenFn_ge_large (s : ℝ) (hs : 16 ≤ s) : s ^ 4 / 64 ≤ annulusDenFn s := by
  have h1 : s / 2 ≤ s - 1 := by linarith
  have h2 : s / 4 ≤ s - 9 := by linarith
  have hprod : s ^ 2 / 8 ≤ (s - 1) * (s - 9) :=
    mul_le_mul h1 h2 (by linarith) (by linarith) |>.trans_eq' (by ring)
  have hsq : s ^ 4 / 64 ≤ ((s - 1) * (9 - s)) ^ 2 := by
    have heq : ((s - 1) * (9 - s)) ^ 2 = ((s - 1) * (s - 9)) ^ 2 := by ring
    rw [heq]
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ s ^ 2 / 8) hprod 2
    linarith [show (s ^ 2 / 8) ^ 2 = s ^ 4 / 64 by ring]
  have hnonneg : 0 ≤ (4 * s + 12) ^ 2 := sq_nonneg _
  dsimp [annulusDenFn]
  linarith

private lemma annulus_fderiv_eq :
    fderiv ℝ annulusDefiningFn = fun y ↦ annulusBeta y • innerSL ℝ y := by
  ext y v
  rw [← inner_gradient_left, gradient_annulusDefiningFn]
  simp [real_inner_smul_left]

private lemma abs_annulusNumFn_le_large {s : ℝ} (hs : 16 ≤ s) :
    |annulusNumFn s| ≤ 13 * s ^ 2 := by
  dsimp [annulusNumFn]
  have hs_nn : 0 ≤ s := by linarith
  have hlin : 48 * s ≤ 3 * s ^ 2 := by
    calc 48 * s = 3 * (16 * s) := by ring
      _ ≤ 3 * (s * s) := by gcongr
      _ = 3 * s ^ 2 := by ring
  have hc : (312 : ℝ) ≤ 2 * s ^ 2 := by
    have : (16 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma abs_annulusBeta_le (x : EuclideanSpace ℝ (Fin 2)) :
    |annulusBeta x| ≤ 1000 := by
  set s := ‖x‖ ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg ‖x‖
  have hden_pos : 0 < annulusDenFn s := lt_of_lt_of_le (by norm_num) (annulusDenFn_ge s hs_nn)
  have hβ_eq : annulusBeta x = annulusNumFn s / annulusDenFn s := rfl
  rw [hβ_eq, abs_div, abs_of_pos hden_pos]
  by_cases hs16 : s ≤ 16
  · have hnum : |annulusNumFn s| ≤ 8 * 16 ^ 2 + 48 * 16 + 312 := by
      dsimp [annulusNumFn]
      have hsq : s ^ 2 ≤ 16 ^ 2 := pow_le_pow_left₀ hs_nn hs16 2
      have hs_sq_nn : 0 ≤ s ^ 2 := sq_nonneg s
      rw [abs_le]
      constructor <;> linarith
    calc |annulusNumFn s| / annulusDenFn s
        ≤ (8 * 16 ^ 2 + 48 * 16 + 312) / 144 :=
          div_le_div₀ (by positivity) hnum (by norm_num) (annulusDenFn_ge s hs_nn)
      _ ≤ 1000 := by norm_num
  · have hs16' : 16 ≤ s := (lt_of_not_ge hs16).le
    calc |annulusNumFn s| / annulusDenFn s
        ≤ (13 * s ^ 2) / (s ^ 4 / 64) :=
          div_le_div₀ (by positivity) (abs_annulusNumFn_le_large hs16') (by positivity)
            (annulusDenFn_ge_large s hs16')
      _ ≤ 1000 := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : 13 * s ^ 2 * 256 ≤ 13 * s ^ 4 := by
            have : (16 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs16' 2
            calc 13 * s ^ 2 * 256 = 13 * s ^ 2 * 16 ^ 2 := by ring
              _ ≤ 13 * s ^ 2 * s ^ 2 := by gcongr
              _ = 13 * s ^ 4 := by ring
          linarith [show (13 * s ^ 2) * 1 = 13 * s ^ 2 by ring,
            show 1000 * (s ^ 4 / 64) = 125 * s ^ 4 / 8 by ring,
            show (0 : ℝ) ≤ s ^ 4 by positivity]

private lemma annulus_fderiv_bdd :
    BddAbove (Set.range fun x ↦ ‖fderiv ℝ annulusDefiningFn x‖) := by
  refine ⟨10000, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [annulus_fderiv_eq, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
  by_cases hx4 : ‖x‖ ≤ 4
  · calc |annulusBeta x| * ‖x‖ ≤ 1000 * 4 :=
          mul_le_mul (abs_annulusBeta_le x) hx4 (norm_nonneg x) (by norm_num)
      _ ≤ 10000 := by norm_num
  · have hxgt : 4 < ‖x‖ := lt_of_not_ge hx4
    set s := ‖x‖ ^ 2
    have hs16 : 16 ≤ s := by
      have : (4 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hxgt.le 2
      linarith
    have hden_pos : 0 < annulusDenFn s :=
      lt_of_lt_of_le (by norm_num) (annulusDenFn_ge s (sq_nonneg ‖x‖))
    have hβ_eq : annulusBeta x = annulusNumFn s / annulusDenFn s := rfl
    have hs3 : 64 * (13 * s ^ 2 * ‖x‖) ≤ 10000 * s ^ 4 := by
      have hx_s : 4 * ‖x‖ ≤ s := by
        calc 4 * ‖x‖ ≤ ‖x‖ * ‖x‖ := by gcongr
          _ = s := by dsimp [s]; ring
      have h1 : 64 * (13 * s ^ 2 * ‖x‖) = 13 * 16 * s ^ 2 * (4 * ‖x‖) := by ring
      have h2 : 13 * 16 * s ^ 2 * (4 * ‖x‖) ≤ 13 * s * s ^ 2 * s := by
        gcongr
      calc 64 * (13 * s ^ 2 * ‖x‖) ≤ 13 * s ^ 4 := by linarith
        _ ≤ 10000 * s ^ 4 := by
            have : 0 ≤ s ^ 4 := by positivity
            linarith
    calc |annulusBeta x| * ‖x‖
        = (|annulusNumFn s| * ‖x‖) / annulusDenFn s := by
          rw [hβ_eq, abs_div, abs_of_pos hden_pos]; ring
      _ ≤ (13 * s ^ 2 * ‖x‖) / (s ^ 4 / 64) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (abs_annulusNumFn_le_large hs16) (norm_nonneg x))
            (by positivity) (annulusDenFn_ge_large s hs16)
      _ ≤ 10000 := by
          rw [div_le_iff₀ (by positivity)]
          linarith

private def annulusDBetaCoef (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let s := ‖x‖ ^ 2
  let dnum := -16 * s - 48
  let dden := 8 * (4 * s + 12) + 2 * ((s - 1) * (9 - s)) * (10 - 2 * s)
  2 * (dnum * annulusDenFn s - annulusNumFn s * dden) / (annulusDenFn s) ^ 2

private lemma hasFDerivAt_annulusBeta (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt annulusBeta (annulusDBetaCoef y • innerSL ℝ y) y := by
  have hsq : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ((2 : ℝ) • y) y := by
    simpa [sub_zero] using hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) y
  have hnum_d : HasDerivAt annulusNumFn (-16 * ‖y‖ ^ 2 - 48) (‖y‖ ^ 2) := by
    have h1 := ((hasDerivAt_pow 2 (‖y‖ ^ 2)).const_mul (-8)).sub
      ((hasDerivAt_id (‖y‖ ^ 2)).const_mul 48)
    have h2 : HasDerivAt (fun s : ℝ ↦ -8 * s ^ 2 - 48 * s + 312)
        (-16 * ‖y‖ ^ 2 - 48) (‖y‖ ^ 2) :=
      (h1.add_const 312).congr_deriv (by ring)
    exact h2
  have hden_d : HasDerivAt annulusDenFn
      (8 * (4 * ‖y‖ ^ 2 + 12) + 2 * ((‖y‖ ^ 2 - 1) * (9 - ‖y‖ ^ 2)) * (10 - 2 * ‖y‖ ^ 2))
      (‖y‖ ^ 2) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * s + 12) 4 (‖y‖ ^ 2) := by
      have h0 := ((hasDerivAt_id (‖y‖ ^ 2)).const_mul 4).add_const 12
      exact h0.congr_deriv (by ring)
    have hp1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 (‖y‖ ^ 2) :=
      (hasDerivAt_id (‖y‖ ^ 2)).sub_const 1
    have hp2 : HasDerivAt (fun s : ℝ ↦ 9 - s) (-1) (‖y‖ ^ 2) := by
      have h0 := (hasDerivAt_id (‖y‖ ^ 2)).neg.const_add 9
      exact h0.congr_deriv (by ring)
    have hpoly : HasDerivAt (fun s : ℝ ↦ (s - 1) * (9 - s)) (10 - 2 * ‖y‖ ^ 2) (‖y‖ ^ 2) :=
      (hp1.mul hp2).congr_deriv (by ring)
    exact ((hlin.pow 2).add (hpoly.pow 2)).congr_deriv (by ring)
  have hden_ne : annulusDenFn (‖y‖ ^ 2) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (annulusDenFn_ge (‖y‖ ^ 2) (sq_nonneg ‖y‖))).ne'
  have hgrad := HasDerivAt.comp_hasGradientAt (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
    (hnum_d.div hden_d hden_ne) hsq
  have hf := hasGradientAt_iff_hasFDerivAt.mp hgrad
  change HasFDerivAt annulusBeta _ y at hf
  refine hf.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
    innerSL_apply_apply, smul_eq_mul, annulusDBetaCoef]
  ring

private lemma abs_annulusDBetaCoef_mul_le (x : EuclideanSpace ℝ (Fin 2)) :
    |annulusDBetaCoef x| * ‖x‖ ^ 2 ≤ 900000 := by
  set s := ‖x‖ ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg ‖x‖
  set den := annulusDenFn s
  have hden_pos : 0 < den := lt_of_lt_of_le (by norm_num) (annulusDenFn_ge s hs_nn)
  let dnum := -16 * s - 48
  let dden := 8 * (4 * s + 12) + 2 * ((s - 1) * (9 - s)) * (10 - 2 * s)
  have hcomb_eq : annulusDBetaCoef x = 2 * (dnum * den - annulusNumFn s * dden) / den ^ 2 := rfl
  rw [hcomb_eq, abs_div, abs_of_pos (sq_pos_of_pos hden_pos)]
  by_cases hs16 : s ≤ 16
  · have hdnum_ub : |dnum| ≤ 16 * 16 + 48 := by
      dsimp [dnum]; rw [abs_le]; constructor <;> linarith
    have hp_abs : |(s - 1) * (9 - s)| ≤ 16 * 16 := by
      have h1 : |s - 1| ≤ 16 := by rw [abs_le]; constructor <;> linarith
      have h2 : |9 - s| ≤ 16 := by rw [abs_le]; constructor <;> linarith
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    have hden_ub : den ≤ (4 * 16 + 12) ^ 2 + (16 * 16) ^ 2 := by
      have hp2 : ((s - 1) * (9 - s)) ^ 2 ≤ (16 * 16) ^ 2 := by
        rw [← sq_abs ((s - 1) * (9 - s))]
        exact pow_le_pow_left₀ (abs_nonneg _) hp_abs 2
      have hq2 : (4 * s + 12) ^ 2 ≤ (4 * 16 + 12) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      dsimp [den, annulusDenFn]; linarith
    have hnum_ub : |annulusNumFn s| ≤ 8 * 16 ^ 2 + 48 * 16 + 312 := by
      have hsq : s ^ 2 ≤ 16 ^ 2 := pow_le_pow_left₀ hs_nn hs16 2
      have hs_sq_nn : 0 ≤ s ^ 2 := sq_nonneg s
      dsimp [annulusNumFn]; rw [abs_le]; constructor <;> linarith
    have hdden_ub : |dden| ≤ 8 * (4 * 16 + 12) + 2 * (16 * 16) * (10 + 2 * 16) := by
      have hdq : |10 - 2 * s| ≤ 10 + 2 * 16 := by rw [abs_le]; constructor <;> linarith
      have h1 : |2 * ((s - 1) * (9 - s)) * (10 - 2 * s)| ≤ 2 * (16 * 16) * (10 + 2 * 16) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp_abs two_pos.le) hdq
          (abs_nonneg _) (by positivity)
      have h2 : |8 * (4 * s + 12)| ≤ 8 * (4 * 16 + 12) := by
        rw [abs_of_nonneg (by linarith)]; linarith
      dsimp [dden]
      exact (abs_add_le _ _).trans (add_le_add h2 h1)
    have htop : |2 * (dnum * den - annulusNumFn s * dden)| * s ≤
        2 * ((16 * 16 + 48) * ((4 * 16 + 12) ^ 2 + (16 * 16) ^ 2) +
          (8 * 16 ^ 2 + 48 * 16 + 312) *
            (8 * (4 * 16 + 12) + 2 * (16 * 16) * (10 + 2 * 16))) * 16 := by
      have h1 : |dnum * den - annulusNumFn s * dden| ≤
          |dnum| * den + |annulusNumFn s| * |dden| := by
        calc |dnum * den - annulusNumFn s * dden|
            ≤ |dnum * den| + |annulusNumFn s * dden| := abs_sub _ _
          _ = |dnum| * den + |annulusNumFn s| * |dden| := by
              rw [abs_mul, abs_mul, abs_of_pos hden_pos]
      have h2 : |dnum| * den + |annulusNumFn s| * |dden| ≤
          (16 * 16 + 48) * ((4 * 16 + 12) ^ 2 + (16 * 16) ^ 2) +
            (8 * 16 ^ 2 + 48 * 16 + 312) *
              (8 * (4 * 16 + 12) + 2 * (16 * 16) * (10 + 2 * 16)) :=
        add_le_add
          (mul_le_mul hdnum_ub hden_ub hden_pos.le (by positivity))
          (mul_le_mul hnum_ub hdden_ub (abs_nonneg _) (by positivity))
      rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans h2) two_pos.le)
        hs16 hs_nn (by positivity)
    have hden_sq : (144 : ℝ) ^ 2 ≤ den ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (annulusDenFn_ge s hs_nn) 2
    calc |2 * (dnum * den - annulusNumFn s * dden)| / den ^ 2 * s
        = (|2 * (dnum * den - annulusNumFn s * dden)| * s) / den ^ 2 := by ring
      _ ≤ (2 * ((16 * 16 + 48) * ((4 * 16 + 12) ^ 2 + (16 * 16) ^ 2) +
            (8 * 16 ^ 2 + 48 * 16 + 312) *
              (8 * (4 * 16 + 12) + 2 * (16 * 16) * (10 + 2 * 16))) * 16) / 144 ^ 2 :=
          div_le_div₀ (by positivity) htop (by positivity) hden_sq
      _ ≤ 900000 := by norm_num
  · have hs16' : 16 ≤ s := (lt_of_not_ge hs16).le
    have hdnum_ub : |dnum| ≤ 20 * s := by
      dsimp [dnum]; rw [abs_le]; constructor <;> linarith
    have hp_abs : |(s - 1) * (9 - s)| ≤ s ^ 2 := by
      have h1 : |s - 1| ≤ s := by rw [abs_le]; constructor <;> linarith
      have h2 : |9 - s| ≤ s := by rw [abs_le]; constructor <;> linarith
      rw [abs_mul]; exact (mul_le_mul h1 h2 (abs_nonneg _) hs_nn).trans_eq (by ring)
    have hden_ub : den ≤ 2 * s ^ 4 := by
      have hp2 : ((s - 1) * (9 - s)) ^ 2 ≤ s ^ 4 := by
        rw [← sq_abs ((s - 1) * (9 - s))]
        exact (pow_le_pow_left₀ (abs_nonneg _) hp_abs 2).trans_eq (by ring)
      have hq_le : 4 * s + 12 ≤ 5 * s := by linarith
      have hq2 : (4 * s + 12) ^ 2 ≤ s ^ 4 := by
        have h1 : (4 * s + 12) ^ 2 ≤ (5 * s) ^ 2 := pow_le_pow_left₀ (by linarith) hq_le 2
        have h2 : (25 : ℝ) ≤ s ^ 2 := by
          have : (16 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs16' 2
          linarith
        have h3 : 25 * s ^ 2 ≤ s ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
        linarith [show (5 * s) ^ 2 = 25 * s ^ 2 by ring, show s ^ 2 * s ^ 2 = s ^ 4 by ring]
      dsimp [den, annulusDenFn]; linarith
    have hnum_ub : |annulusNumFn s| ≤ 13 * s ^ 2 := abs_annulusNumFn_le_large hs16'
    have hdden_ub : |dden| ≤ 10 * s ^ 3 := by
      have hdq : |10 - 2 * s| ≤ 3 * s := by rw [abs_le]; constructor <;> linarith
      have h1 : |2 * ((s - 1) * (9 - s)) * (10 - 2 * s)| ≤ 6 * s ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |(s - 1) * (9 - s)| * |10 - 2 * s| ≤ 2 * s ^ 2 * (3 * s) := by gcongr
          _ = 6 * s ^ 3 := by ring
      have h2 : |8 * (4 * s + 12)| ≤ 4 * s ^ 3 := by
        rw [abs_of_nonneg (by linarith)]
        have hsq : 40 * s ≤ 4 * s ^ 3 := by
          have : (16 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs16' 2
          calc 40 * s ≤ 4 * 16 ^ 2 * s := by linarith [hs_nn]
            _ ≤ 4 * s ^ 2 * s := by gcongr
            _ = 4 * s ^ 3 := by ring
        linarith
      dsimp [dden]
      exact (abs_add_le _ _).trans (by linarith)
    have htop : |2 * (dnum * den - annulusNumFn s * dden)| * s ≤ 340 * s ^ 6 := by
      have h1 : |dnum * den - annulusNumFn s * dden| ≤
          |dnum| * den + |annulusNumFn s| * |dden| := by
        calc |dnum * den - annulusNumFn s * dden|
            ≤ |dnum * den| + |annulusNumFn s * dden| := abs_sub _ _
          _ = |dnum| * den + |annulusNumFn s| * |dden| := by
              rw [abs_mul, abs_mul, abs_of_pos hden_pos]
      have h2 : |dnum| * den + |annulusNumFn s| * |dden| ≤
          (20 * s) * (2 * s ^ 4) + (13 * s ^ 2) * (10 * s ^ 3) :=
        add_le_add
          (mul_le_mul hdnum_ub hden_ub hden_pos.le (by positivity))
          (mul_le_mul hnum_ub hdden_ub (abs_nonneg _) (by positivity))
      rw [abs_mul, abs_of_pos two_pos]
      calc 2 * |dnum * den - annulusNumFn s * dden| * s
          ≤ 2 * ((20 * s) * (2 * s ^ 4) + (13 * s ^ 2) * (10 * s ^ 3)) * s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans h2) two_pos.le) hs_nn
        _ = 340 * s ^ 6 := by ring
    have hden_sq : (s ^ 4 / 64) ^ 2 ≤ den ^ 2 :=
      pow_le_pow_left₀ (by positivity) (annulusDenFn_ge_large s hs16') 2
    calc |2 * (dnum * den - annulusNumFn s * dden)| / den ^ 2 * s
        = (|2 * (dnum * den - annulusNumFn s * dden)| * s) / den ^ 2 := by ring
      _ ≤ (340 * s ^ 6) / (s ^ 4 / 64) ^ 2 :=
          div_le_div₀ (by positivity) htop (by positivity) hden_sq
      _ ≤ 900000 := by
          rw [div_le_iff₀ (by positivity)]
          have hs8 : s ^ 6 * 256 ≤ s ^ 8 := by
            have h16 : (16 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs16' 2
            calc s ^ 6 * 256 = s ^ 6 * 16 ^ 2 := by ring
              _ ≤ s ^ 6 * s ^ 2 := by gcongr
              _ = s ^ 8 := by ring
          have hs8_nn : 0 ≤ s ^ 8 := by positivity
          have heq : 900000 * (s ^ 4 / 64) ^ 2 = (900000 / 4096) * s ^ 8 := by ring
          have h1 : 340 * s ^ 6 ≤ (340 / 256) * s ^ 8 := by linarith
          have h2 : (340 / 256 : ℝ) * s ^ 8 ≤ (900000 / 4096) * s ^ 8 :=
            mul_le_mul_of_nonneg_right (by norm_num) hs8_nn
          linarith

private lemma annulus_fderiv2_bdd :
    BddAbove (Set.range fun x ↦ ‖fderiv ℝ (fderiv ℝ annulusDefiningFn) x‖) := by
  refine ⟨1000000, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [annulus_fderiv_eq]
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
  have hinner : HasFDerivAt (fun y ↦ innerSL ℝ y) ι x := by
    have heq : (fun y ↦ innerSL ℝ (E := EuclideanSpace ℝ (Fin 2)) y) = ι := by
      ext y w; simp [ι]
    rw [heq]
    exact ι.hasFDerivAt
  have hprod : HasFDerivAt (fun y ↦ annulusBeta y • innerSL ℝ y)
      (annulusBeta x • ι + (annulusDBetaCoef x • innerSL ℝ x).smulRight (innerSL ℝ x))
      x :=
    (hasFDerivAt_annulusBeta x).smul hinner
  rw [hprod.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul]
  have ht1 : ‖annulusBeta x • ι v‖ ≤ 1000 * ‖v‖ := by
    have hιv : ι v = innerSL ℝ v := by ext w; simp [ι]
    rw [hιv, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    exact mul_le_mul_of_nonneg_right (abs_annulusBeta_le x) (norm_nonneg v)
  have ht2 : ‖(annulusDBetaCoef x * ⟪x, v⟫_ℝ) • innerSL ℝ x‖ ≤ 900000 * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm, abs_mul]
    calc (|annulusDBetaCoef x| * |⟪x, v⟫_ℝ|) * ‖x‖
        ≤ (|annulusDBetaCoef x| * (‖x‖ * ‖v‖)) * ‖x‖ := by
          gcongr; exact abs_real_inner_le_norm x v
      _ = (|annulusDBetaCoef x| * ‖x‖ ^ 2) * ‖v‖ := by ring
      _ ≤ 900000 * ‖v‖ := mul_le_mul_of_nonneg_right (abs_annulusDBetaCoef_mul_le x) (norm_nonneg v)
  calc ‖annulusBeta x • innerSL ℝ v + (annulusDBetaCoef x * ⟪x, v⟫_ℝ) • innerSL ℝ x‖
      ≤ ‖annulusBeta x • innerSL ℝ v‖ + ‖(annulusDBetaCoef x * ⟪x, v⟫_ℝ) • innerSL ℝ x‖ :=
        norm_add_le _ _
    _ ≤ 1000 * ‖v‖ + 900000 * ‖v‖ := add_le_add ht1 ht2
    _ ≤ 1000000 * ‖v‖ := by linarith [norm_nonneg v]

/-- `annulusSet` with `annulusDefiningFn` is a smooth $C_b^2$ defining domain. -/
theorem isSmoothDefiningDomain_annulus :
    IsSmoothDefiningDomain annulusSet annulusDefiningFn := by
  have hOpen : IsOpen annulusSet :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hBdd : Bornology.IsBounded annulusSet := by
    refine (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 3)).subset ?_
    intro x hx
    exact mem_ball_zero_iff.mpr hx.2
  have hNE : annulusSet.Nonempty := by
    refine ⟨(2 : ℝ) • EuclideanSpace.single 0 1, ?_⟩
    norm_num [mem_annulusSet, norm_smul]
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (‖y‖ ^ 2 - 1) * (9 - ‖y‖ ^ 2)
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 4 * ‖y‖ ^ 2 + 12
  have hq_ne : ∀ y : EuclideanSpace ℝ (Fin 2), q y ≠ 0 := fun y ↦ by dsimp [q]; positivity
  have hp_c2 : ContDiff ℝ 2 p :=
    ((contDiff_id.norm_sq ℝ).sub contDiff_const).mul
      (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  have hq_c2 : ContDiff ℝ 2 q :=
    (contDiff_const.mul (contDiff_id.norm_sq ℝ)).add contDiff_const
  have hC2 : ContDiff ℝ 2 annulusDefiningFn := (hp_c2.div hq_c2 hq_ne).arctan
  have hBdd0 : BddAbove (Set.range fun x ↦ |annulusDefiningFn x|) := by
    refine ⟨Real.pi / 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hPos : ∀ x, x ∈ annulusSet ↔ 0 < annulusDefiningFn x := by
    intro x
    have hq_pos : 0 < 4 * ‖x‖ ^ 2 + 12 := by positivity
    rw [mem_annulusSet, annulusDefiningFn_def, Real.arctan_pos, div_pos_iff_of_pos_right hq_pos,
      mul_pos_iff]
    constructor
    · intro ⟨h1, h3⟩
      left
      exact ⟨sub_pos.mpr (by nlinarith [norm_nonneg x]),
        sub_pos.mpr (by nlinarith [norm_nonneg x])⟩
    · rintro (⟨h1, h3⟩ | ⟨h1, h3⟩)
      · exact ⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg x]⟩
      · exfalso; linarith
  have hFront : ∀ x, x ∈ frontier annulusSet ↔ annulusDefiningFn x = 0 := by
    intro x
    have hq_pos : 0 < 4 * ‖x‖ ^ 2 + 12 := by positivity
    rw [frontier_annulusSet, Set.mem_ofPred_eq, annulusDefiningFn_def, Real.arctan_eq_zero_iff,
      div_eq_zero_iff, or_iff_left hq_pos.ne', mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro (h1 | h3)
      · left; norm_num [h1]
      · right; norm_num [h3]
    · rintro (h1 | h3)
      · left; nlinarith [norm_nonneg x]
      · right; nlinarith [norm_nonneg x]
  have hGrad : ∀ x ∈ frontier annulusSet, ‖gradient annulusDefiningFn x‖ = 1 := by
    intro x hx
    rw [frontier_annulusSet, Set.mem_ofPred_eq] at hx
    rcases hx with h1 | h3
    · rw [gradient_annulusDefiningFn_on_inner h1, h1]
    · rw [gradient_annulusDefiningFn_on_outer h3, norm_smul, Real.norm_eq_abs, h3]
      norm_num
  exact isSmoothDefiningDomain_iff.mpr ⟨hOpen, annulus_isPreconnected, hBdd, hNE, hC2, hBdd0,
    annulus_fderiv_bdd, annulus_fderiv2_bdd, hPos, hFront, hGrad⟩

/-- `annulusSet` satisfies `SatisfiesBoundaryCond` for some `c₀ > 0` by Remark 1(1). -/
theorem satisfiesBoundaryCond_annulus :
    ∃ c₀ : ℝ, SatisfiesBoundaryCond annulusSet annulusDefiningFn c₀ :=
  exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain isSmoothDefiningDomain_annulus

end ConcreteDomains

end Papers.arxiv_2606_18433
