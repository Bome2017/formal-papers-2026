module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Pocrnic, Danial Motlagh, "Improved
   constant factors for qubitized Hamiltonian simulation", arXiv:2608.02734,
   https://arxiv.org/abs/2608.02734. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2608_02734.Defs
public import Papers.arxiv_2608_02734.WatsonKapteyn

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Jacobi--Anger Truncation Bounds (Lemmas 1--3)

This module proves Lemmas 1, 2, and 3 of Matthew Pocrnic and Danial Motlagh,
*Improved constant factors for qubitized Hamiltonian simulation* (`arXiv:2608.02734`), together
with the asymptotic expansion for Theorem 1, the ceiling rounding note, and the domain
counterexample and sharp repair for Lemma 3 / Theorem 2:

* `jacobiAngerTruncationError_le` (Lemma 1, `lem:error`): Kapteyn majorant tail bound
  $\mathcal{T}_\epsilon(\tau, d) \le 2 e^{-d \mathrm{arcosh}(d/\tau) + \sqrt{d^2 - \tau^2}}
  / (1 - e^{-\mathrm{arcosh}(d/\tau)})$;
* `jacobiAngerTruncationError_kapteynDegree_le` (Lemma 2, `lem:degree`): sufficiency of
  `kapteynDegree τ ε` for $\tau > 0$ and $\epsilon \in (0, 1/2)$;
* `kapteynDegreeReal_asymptotic` and `kapteynDegree_ceiling_gap_not_tendsto_zero`: exact
  $\tilde{O}(\tau^{-1/3})$ asymptotic expansion for the unrounded Kapteyn degree and proof that
  the ceiling adds a non-vanishing $O(1)$ rounding term;
* `watson_thetaLoArg_lt_one_counterexample`: concrete counterexample $(\tau, \epsilon) =
  (1/1000, 1/4)$ where the logarithm argument inside $\theta_{\mathrm{lo}}$ is strictly less than
  $1$;
* `jacobiAngerTruncationError_watsonDegree_le` and `watsonDegree_ge_sqrt` (Lemma 3,
  `lem:watson_degree`, repaired): under the sharp domain hypothesis `1 < thetaLoArg τ ε`,
  `watsonDegree τ ε` automatically satisfies $d \ge \sqrt{\tau^2 + 1/(4\pi^2)}$ and achieves
  $\mathcal{T}_\epsilon(\tau, d) \le \epsilon$.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2608_02734

/-! ### Kapteyn Exponent and Hyperbolic Inequalities -/

/-- Kapteyn exponent $\Phi_\tau(s) := s \mathrm{arcosh}(s/\tau) - \sqrt{s^2 - \tau^2}$. -/
noncomputable def kapteynExponent (τ s : ℝ) : ℝ :=
  s * Real.arcosh (s / τ) - Real.sqrt (s ^ 2 - τ ^ 2)

theorem kapteynExponent_eq (τ s : ℝ) :
    kapteynExponent τ s = s * Real.arcosh (s / τ) - Real.sqrt (s ^ 2 - τ ^ 2) := by rfl

private theorem hasDerivAt_kapteynExponent {τ s : ℝ} (hτ : 0 < τ) (hτs : τ < s) :
    HasDerivAt (kapteynExponent τ) (Real.arcosh (s / τ)) s := by
  have hst : 1 < s / τ := (one_lt_div hτ).mpr hτs
  have hsq_pos : 0 < s ^ 2 - τ ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (s ^ 2 - τ ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have har : HasDerivAt (fun x : ℝ => Real.arcosh (x / τ))
      ((Real.sqrt ((s / τ) ^ 2 - 1))⁻¹ * τ⁻¹) s := by
    have hdiv : HasDerivAt (fun x : ℝ => x / τ) (1 / τ) s := (hasDerivAt_id s).div_const τ
    have hc := (Real.hasDerivAt_arcosh hst).comp s hdiv
    refine hc.congr_deriv ?_
    simp [div_eq_mul_inv]
  have h1 : HasDerivAt (fun x : ℝ => x * Real.arcosh (x / τ))
      (1 * Real.arcosh (s / τ) + s * ((Real.sqrt ((s / τ) ^ 2 - 1))⁻¹ * τ⁻¹)) s :=
    (hasDerivAt_id s).mul har
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - τ ^ 2))
      ((2 * s) / (2 * Real.sqrt (s ^ 2 - τ ^ 2))) s := by
    have hpoly : HasDerivAt (fun x : ℝ => x ^ 2 - τ ^ 2) (2 * s) s := by
      have hp := (hasDerivAt_pow 2 s).sub_const (τ ^ 2)
      simpa using hp
    have hs := (Real.hasDerivAt_sqrt hsq_pos.ne').comp s hpoly
    refine hs.congr_deriv ?_
    ring
  have hsqrt_eq : Real.sqrt ((s / τ) ^ 2 - 1) = Real.sqrt (s ^ 2 - τ ^ 2) / τ := by
    have hdiv : (s / τ) ^ 2 - 1 = (s ^ 2 - τ ^ 2) / τ ^ 2 := by field_simp [hτ.ne']
    rw [hdiv, Real.sqrt_div hsq_pos.le, Real.sqrt_sq hτ.le]
  refine (h1.sub h2).congr_deriv ?_
  rw [hsqrt_eq]
  field_simp [hτ.ne', hsqrt_pos.ne']
  ring

private theorem kapteynExponent_step_ge {τ s : ℝ} (hτ : 0 < τ) (hτs : τ < s) :
    Real.arcosh (s / τ) ≤ kapteynExponent τ (s + 1) - kapteynExponent τ s := by
  have hcont : ContinuousOn (kapteynExponent τ) (Icc s (s + 1)) := fun x hx =>
    (hasDerivAt_kapteynExponent hτ (lt_of_lt_of_le hτs hx.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (kapteynExponent τ) (Ioo s (s + 1)) := fun x hx =>
    (hasDerivAt_kapteynExponent hτ (lt_trans hτs hx.1)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (kapteynExponent τ) (by linarith : s < s + 1)
    hcont hdiff
  have hderiv : deriv (kapteynExponent τ) c = Real.arcosh (c / τ) :=
    (hasDerivAt_kapteynExponent hτ (lt_trans hτs hc.1)).deriv
  rw [hderiv] at hslope
  have h1 : Real.arcosh (c / τ) = kapteynExponent τ (s + 1) - kapteynExponent τ s := by
    have hden : (s + 1) - s = 1 := by ring
    rw [hden, div_one] at hslope
    exact hslope
  rw [← h1]
  have hs0 : 0 < s / τ := lt_trans zero_lt_one ((one_lt_div hτ).mpr hτs)
  have hsc : s / τ ≤ c / τ := div_le_div_of_nonneg_right hc.1.le hτ.le
  exact (Real.arcosh_le_arcosh hs0 (lt_of_lt_of_le hs0 hsc)).mpr hsc

private theorem kapteynExponent_add_nat_ge {τ : ℝ} {d : ℕ} (hτ : 0 < τ) (hτd : τ < d) (j : ℕ) :
    kapteynExponent τ d + (j : ℝ) * Real.arcosh ((d : ℝ) / τ) ≤
      kapteynExponent τ ((d + j : ℕ) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hdj : (d : ℝ) ≤ ((d + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right d j
    have hstep := kapteynExponent_step_ge hτ (lt_of_lt_of_le hτd hdj)
    have hmono : Real.arcosh ((d : ℝ) / τ) ≤ Real.arcosh (((d + j : ℕ) : ℝ) / τ) := by
      have hd0 : 0 < (d : ℝ) / τ := lt_trans zero_lt_one ((one_lt_div hτ).mpr hτd)
      have hle : (d : ℝ) / τ ≤ ((d + j : ℕ) : ℝ) / τ := div_le_div_of_nonneg_right hdj hτ.le
      exact (Real.arcosh_le_arcosh hd0 (lt_of_lt_of_le hd0 hle)).mpr hle
    have hcast : (((d + (j + 1) : ℕ) : ℝ)) = ((d + j : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, Nat.cast_succ]
    linarith

theorem exp_neg_kapteynExponent_le {τ : ℝ} {d : ℕ} (hτ : 0 < τ) (hτd : τ < d) (j : ℕ) :
    Real.exp (-kapteynExponent τ ((d + j : ℕ) : ℝ)) ≤
      Real.exp (-kapteynExponent τ d) * (Real.exp (-Real.arcosh ((d : ℝ) / τ))) ^ j := by
  have hge := kapteynExponent_add_nat_ge hτ hτd j
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem sinh_ge_self {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sinh t - t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact ((Real.differentiable_sinh.sub differentiable_id).differentiableOn)
    · intro t _
      have hd : HasDerivAt (fun s : ℝ => Real.sinh s - s) (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
      rw [hd.deriv]
      linarith [Real.one_le_cosh t]
  have h0 := hmono (le_refl (0 : ℝ)) hx hx
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

private theorem cosh_ge_one_add_sq_div_two (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 + t ^ 2 / 2 ≤ Real.cosh t by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have hneg := h (-x) (neg_nonneg.mpr hx)
      rw [Real.cosh_neg, neg_sq] at hneg
      exact hneg
  intro t ht
  have hmono : MonotoneOn (fun s : ℝ => Real.cosh s - (1 + s ^ 2 / 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_cosh.sub (continuous_const.add
        ((continuous_id.pow 2).div_const 2))).continuousOn
    · exact (Real.differentiable_cosh.sub (differentiable_const 1 |>.add
        ((differentiable_id.pow 2).div_const 2))).differentiableOn
    · intro s hs
      rw [interior_Ici] at hs
      have hd : HasDerivAt (fun u : ℝ => Real.cosh u - (1 + u ^ 2 / 2)) (Real.sinh s - s) s := by
        have h1 : HasDerivAt (fun u : ℝ => 1 + u ^ 2 / 2) s s := by
          have hp := ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).const_add (1 : ℝ)
          refine hp.congr_deriv ?_; ring
        exact (Real.hasDerivAt_cosh s).sub h1
      rw [hd.deriv]
      linarith [sinh_ge_self hs.le]
  have h0 := hmono (le_refl (0 : ℝ)) ht ht
  simp only [Real.cosh_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, sub_self] at h0
  linarith

private theorem sinh_ge_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun s : ℝ => Real.sinh s - s ^ 3 / 6) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_sinh.sub ((continuous_id.pow 3).div_const 6)).continuousOn
    · exact (Real.differentiable_sinh.sub ((differentiable_id.pow 3).div_const 6)).differentiableOn
    · intro s _
      have hd : HasDerivAt (fun u : ℝ => Real.sinh u - u ^ 3 / 6)
          (Real.cosh s - s ^ 2 / 2) s := by
        have hp : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (s ^ 2 / 2) s := by
          refine ((hasDerivAt_pow 3 s).div_const (6 : ℝ)).congr_deriv ?_; ring
        exact (Real.hasDerivAt_sinh s).sub hp
      rw [hd.deriv]
      linarith [cosh_ge_one_add_sq_div_two s]
  have h0 := hmono (le_refl (0 : ℝ)) hx hx
  simp only [Real.sinh_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
  linarith

/-- Elementary Taylor lower bound $\theta \cosh\theta - \sinh\theta \ge \theta^3 / 3$
for $\theta \ge 0$, used in Lemmas 2 and 3 of `arXiv:2608.02734`. -/
theorem mul_cosh_sub_sinh_ge {θ : ℝ} (hθ : 0 ≤ θ) :
    θ ^ 3 / 3 ≤ θ * Real.cosh θ - Real.sinh θ := by
  have hmono : MonotoneOn (fun s : ℝ => s * Real.cosh s - Real.sinh s - s ^ 3 / 3) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).sub
        ((continuous_id.pow 3).div_const 3)).continuousOn
    · exact (((differentiable_id.mul Real.differentiable_cosh).sub Real.differentiable_sinh).sub
        ((differentiable_id.pow 3).div_const 3)).differentiableOn
    · intro s hs
      rw [interior_Ici] at hs
      have hd : HasDerivAt (fun u : ℝ => u * Real.cosh u - Real.sinh u - u ^ 3 / 3)
          (s * (Real.sinh s - s)) s := by
        have h1 : HasDerivAt (fun u : ℝ => u * Real.cosh u - Real.sinh u) (s * Real.sinh s) s := by
          have hm := (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
          refine (hm.sub (Real.hasDerivAt_sinh s)).congr_deriv ?_; dsimp only [id]; ring
        have h2 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (s ^ 2) s := by
          refine ((hasDerivAt_pow 3 s).div_const (3 : ℝ)).congr_deriv ?_; ring
        refine (h1.sub h2).congr_deriv ?_; ring
      rw [hd.deriv]
      exact mul_nonneg hs.le (sub_nonneg.mpr (sinh_ge_self hs.le))
  have h0 := hmono (le_refl (0 : ℝ)) hθ hθ
  simp only [zero_mul, Real.sinh_zero, sub_self, zero_pow (by norm_num : 3 ≠ 0), zero_div] at h0
  linarith

private theorem cosh_le_one_add_sq_div_two_add_pow_four {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cosh x ≤ 1 + x ^ 2 / 2 + Real.cosh 1 * x ^ 4 / 24 := by
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, Real.sinh t - t ≤ Real.cosh 1 * t ^ 3 / 6 := by
    intro t ht
    have h2 : ∀ u ∈ Icc (0 : ℝ) 1, Real.cosh u - 1 ≤ Real.cosh 1 * u ^ 2 / 2 := by
      intro u hu
      have h1 : ∀ v ∈ Icc (0 : ℝ) 1, Real.sinh v ≤ Real.cosh 1 * v := by
        intro v hv
        have hm : MonotoneOn (fun s : ℝ => Real.cosh 1 * s - Real.sinh s) (Icc 0 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
          · exact ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
          · exact ((differentiable_const _ |>.mul differentiable_id).sub
              Real.differentiable_sinh).differentiableOn
          · intro s hs
            rw [interior_Icc] at hs
            have hd : HasDerivAt (fun w : ℝ => Real.cosh 1 * w - Real.sinh w)
                (Real.cosh 1 - Real.cosh s) s := by
              have ha := ((hasDerivAt_id s).const_mul (Real.cosh 1)).congr_deriv (mul_one _)
              exact ha.sub (Real.hasDerivAt_sinh s)
            rw [hd.deriv]
            have hle : Real.cosh s ≤ Real.cosh 1 := by
              rw [Real.cosh_le_cosh, abs_of_nonneg hs.1.le, abs_of_nonneg zero_le_one]
              exact hs.2.le
            linarith
        have h0 := hm ⟨le_rfl, zero_le_one⟩ hv hv.1
        simp only [mul_zero, Real.sinh_zero, sub_self] at h0
        linarith
      have hm : MonotoneOn (fun s : ℝ => Real.cosh 1 * s ^ 2 / 2 - (Real.cosh s - 1))
          (Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
        · exact (((continuous_const.mul (continuous_id.pow 2)).div_const 2).sub
            (Real.continuous_cosh.sub continuous_const)).continuousOn
        · exact (((differentiable_const _ |>.mul (differentiable_id.pow 2)).div_const 2).sub
            (Real.differentiable_cosh.sub (differentiable_const _))).differentiableOn
        · intro s hs
          rw [interior_Icc] at hs
          have hd : HasDerivAt (fun w : ℝ => Real.cosh 1 * w ^ 2 / 2 - (Real.cosh w - 1))
              (Real.cosh 1 * s - Real.sinh s) s := by
            have ha : HasDerivAt (fun w : ℝ => Real.cosh 1 * w ^ 2 / 2) (Real.cosh 1 * s) s := by
              refine (((hasDerivAt_pow 2 s).const_mul (Real.cosh 1)).div_const (2 : ℝ)).congr_deriv
                ?_
              ring
            exact ha.sub ((Real.hasDerivAt_cosh s).sub_const 1)
          rw [hd.deriv]
          linarith [h1 s ⟨hs.1.le, hs.2.le⟩]
      have h0 := hm ⟨le_rfl, zero_le_one⟩ hu hu.1
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, Real.cosh_zero, sub_self] at h0
      linarith
    have hm : MonotoneOn (fun s : ℝ => Real.cosh 1 * s ^ 3 / 6 - (Real.sinh s - s))
        (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact (((continuous_const.mul (continuous_id.pow 3)).div_const 6).sub
          (Real.continuous_sinh.sub continuous_id)).continuousOn
      · exact (((differentiable_const _ |>.mul (differentiable_id.pow 3)).div_const 6).sub
          (Real.differentiable_sinh.sub differentiable_id)).differentiableOn
      · intro s hs
        rw [interior_Icc] at hs
        have hd : HasDerivAt (fun w : ℝ => Real.cosh 1 * w ^ 3 / 6 - (Real.sinh w - w))
            (Real.cosh 1 * s ^ 2 / 2 - (Real.cosh s - 1)) s := by
          have ha : HasDerivAt (fun w : ℝ => Real.cosh 1 * w ^ 3 / 6)
              (Real.cosh 1 * s ^ 2 / 2) s := by
            refine (((hasDerivAt_pow 3 s).const_mul (Real.cosh 1)).div_const (6 : ℝ)).congr_deriv ?_
            ring
          exact ha.sub ((Real.hasDerivAt_sinh s).sub (hasDerivAt_id s))
        rw [hd.deriv]
        linarith [h2 s ⟨hs.1.le, hs.2.le⟩]
    have h0 := hm ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_div, Real.sinh_zero, sub_self] at h0
    linarith
  have hm : MonotoneOn (fun s : ℝ => 1 + s ^ 2 / 2 + Real.cosh 1 * s ^ 4 / 24 - Real.cosh s)
      (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact (((continuous_const.add ((continuous_id.pow 2).div_const 2)).add
        ((continuous_const.mul (continuous_id.pow 4)).div_const 24)).sub
        Real.continuous_cosh).continuousOn
    · exact (((differentiable_const _ |>.add ((differentiable_id.pow 2).div_const 2)).add
        ((differentiable_const _ |>.mul (differentiable_id.pow 4)).div_const 24)).sub
        Real.differentiable_cosh).differentiableOn
    · intro s hs
      rw [interior_Icc] at hs
      have hd : HasDerivAt (fun w : ℝ => 1 + w ^ 2 / 2 + Real.cosh 1 * w ^ 4 / 24 - Real.cosh w)
          (Real.cosh 1 * s ^ 3 / 6 - (Real.sinh s - s)) s := by
        have h1 : HasDerivAt (fun w : ℝ => 1 + w ^ 2 / 2) s s := by
          refine (((hasDerivAt_pow 2 s).div_const (2 : ℝ)).const_add (1 : ℝ)).congr_deriv ?_; ring
        have h2 : HasDerivAt (fun w : ℝ => Real.cosh 1 * w ^ 4 / 24)
            (Real.cosh 1 * s ^ 3 / 6) s := by
          refine (((hasDerivAt_pow 4 s).const_mul (Real.cosh 1)).div_const (24 : ℝ)).congr_deriv ?_
          ring
        refine ((h1.add h2).sub (Real.hasDerivAt_cosh s)).congr_deriv ?_; ring
      rw [hd.deriv]
      linarith [h3 s ⟨hs.1.le, hs.2.le⟩]
  have h0 := hm ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), mul_zero, zero_div,
    add_zero, Real.cosh_zero, sub_self] at h0
  linarith

/-! ### Lemma 1: Jacobi--Anger Truncation Error via Kapteyn's Inequality -/

private theorem norm_chebyshevT_le_one (k : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ)‖ ≤ 1 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  have hT : (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) =
      (Real.cos ((k : ℝ) * Real.arccos x) : ℂ) := by
    conv_lhs => rw [← hcos, Complex.ofReal_cos]
    rw [Polynomial.Chebyshev.T_complex_cos]
    simp [Complex.ofReal_cos]
  rw [hT, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private theorem tsum_besselJReal_kapteyn_le {τ : ℝ} {d : ℕ} (hτ : 0 < τ) (hd : 1 ≤ d)
    (hτd : τ < d) :
    ∑' j : ℕ, ‖Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ)‖ ≤
      Real.exp (-kapteynExponent τ d) / (1 - Real.exp (-Real.arcosh ((d : ℝ) / τ))) := by
  set r : ℝ := Real.exp (-Real.arcosh ((d : ℝ) / τ))
  have har_pos : 0 < Real.arcosh ((d : ℝ) / τ) := Real.arcosh_pos ((one_lt_div hτ).mpr hτd)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun j : ℕ => Real.exp (-kapteynExponent τ d) * r ^ j) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hsum_eq : ∑' j : ℕ, Real.exp (-kapteynExponent τ d) * r ^ j =
      Real.exp (-kapteynExponent τ d) / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, div_eq_mul_inv]
  have hle : ∀ j : ℕ, ‖Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ)‖ ≤
      Real.exp (-kapteynExponent τ d) * r ^ j := fun j => by
    have hkj : 1 ≤ d + j := by omega
    have hτkj : τ ≤ ((d + j : ℕ) : ℝ) :=
      le_trans hτd.le (by exact_mod_cast Nat.le_add_right d j)
    refine le_trans (kapteyn_inequality_exp hkj hτ hτkj) ?_
    have hkap := exp_neg_kapteynExponent_le hτ hτd j
    have heq : -((d + j : ℕ) : ℝ) * Real.arcosh (((d + j : ℕ) : ℝ) / τ) +
        Real.sqrt (((d + j : ℕ) : ℝ) ^ 2 - τ ^ 2) = -kapteynExponent τ ((d + j : ℕ) : ℝ) := by
      unfold kapteynExponent; ring
    rw [heq]
    exact hkap
  have hsum_lhs : Summable (fun j : ℕ => ‖Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
  rw [← hsum_eq]
  exact hsum_lhs.tsum_le_tsum hle hgeom

/-- **Lemma 1 (`lem:error`, Eq. (8)) of `arXiv:2608.02734`**:
For every $d \in \mathbb{Z}_+$ and $\tau \in \mathbb{R}_+$ with $\tau < d$,
$$\mathcal{T}_\epsilon(\tau, d) \le
2 \frac{e^{-d \mathrm{arcosh}(d/\tau) + \sqrt{d^2 - \tau^2}}}
{1 - e^{-\mathrm{arcosh}(d/\tau)}}.$$ -/
theorem jacobiAngerTruncationError_le {τ : ℝ} {d : ℕ} (hτ : 0 < τ) (hd : 1 ≤ d) (hτd : τ < d) :
    jacobiAngerTruncationError τ d ≤
      2 * (Real.exp (-(d : ℝ) * Real.arcosh ((d : ℝ) / τ) + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)) /
        (1 - Real.exp (-Real.arcosh ((d : ℝ) / τ)))) := by
  rw [jacobiAngerTruncationError_le_iff]
  intro x hx
  rw [← (jacobiAnger_tail_eq (d := d) τ hd hx).tsum_eq]
  have hsum_J : Summable (fun j : ℕ => ‖Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ)‖) := by
    have hshift := (summable_norm_besselJ_nat τ).comp_injective
      (fun j₁ j₂ (h : d + j₁ = d + j₂) => by omega)
    exact hshift
  have hterm_le : ∀ j : ℕ,
      ‖2 * Complex.I ^ (d + j) * Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ) *
        (Polynomial.Chebyshev.T ℂ ((d + j : ℕ) : ℤ)).eval (x : ℂ)‖ ≤
        2 * ‖Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ)‖ := fun j => by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_I, one_pow,
      mul_one]
    have hT := norm_chebyshevT_le_one (d + j) hx
    nlinarith [norm_nonneg (Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ))]
  have hsum_term : Summable (fun j : ℕ =>
      ‖2 * Complex.I ^ (d + j) * Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ) *
        (Polynomial.Chebyshev.T ℂ ((d + j : ℕ) : ℤ)).eval (x : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hsum_J.mul_left 2)
  have h1 := norm_tsum_le_tsum_norm hsum_term
  have h2 := hsum_term.tsum_le_tsum hterm_le (hsum_J.mul_left 2)
  rw [tsum_mul_left] at h2
  have h3 := tsum_besselJReal_kapteyn_le hτ hd hτd
  have hkap_eq : -(d : ℝ) * Real.arcosh ((d : ℝ) / τ) + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2) =
      -kapteynExponent τ d := by unfold kapteynExponent; ring
  rw [hkap_eq]
  linarith

/-- **Watson tail bound (Eq. (28) of `arXiv:2608.02734`)**:
for integer $d \ge 1$ and $0 < \tau < d$,
$\mathcal{T}_\epsilon(\tau, d) \le \frac{2}{\sqrt{2\pi \sqrt{d^2 - \tau^2}}}
\frac{e^{-d \mathrm{arcosh}(d/\tau) + \sqrt{d^2 - \tau^2}}}
{1 - e^{-\mathrm{arcosh}(d/\tau)}}$. -/
theorem jacobiAngerTruncationError_watson_le {τ : ℝ} {d : ℕ} (hτ : 0 < τ) (hd : 1 ≤ d)
    (hτd : τ < d) :
    jacobiAngerTruncationError τ d ≤
      (2 / Real.sqrt (2 * π * Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2))) *
        (Real.exp (-(d : ℝ) * Real.arcosh ((d : ℝ) / τ) + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)) /
          (1 - Real.exp (-Real.arcosh ((d : ℝ) / τ)))) := by
  rw [jacobiAngerTruncationError_le_iff]
  intro x hx
  rw [← (jacobiAnger_tail_eq (d := d) τ hd hx).tsum_eq]
  set r : ℝ := Real.exp (-Real.arcosh ((d : ℝ) / τ))
  set C : ℝ := (Real.sqrt (2 * π * Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)))⁻¹
  have hd_sq : 0 < (d : ℝ) ^ 2 - τ ^ 2 := by nlinarith
  have hC_pos : 0 < C := by positivity
  have har_pos : 0 < Real.arcosh ((d : ℝ) / τ) := Real.arcosh_pos ((one_lt_div hτ).mpr hτd)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun j : ℕ => 2 * C * Real.exp (-kapteynExponent τ d) * r ^ j) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hterm_le : ∀ j : ℕ,
      ‖2 * Complex.I ^ (d + j) * Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ) *
        (Polynomial.Chebyshev.T ℂ ((d + j : ℕ) : ℤ)).eval (x : ℂ)‖ ≤
        2 * C * Real.exp (-kapteynExponent τ d) * r ^ j := fun j => by
    have hkj : 1 ≤ d + j := by omega
    have hτkj : τ < ((d + j : ℕ) : ℝ) :=
      lt_of_lt_of_le hτd (by exact_mod_cast Nat.le_add_right d j)
    have hJpos := besselJReal_pos hkj hτ hτkj
    have hJnorm : ‖Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ)‖ = besselJReal (d + j) τ := by
      rw [← ofReal_besselJReal, Complex.norm_real, Real.norm_of_nonneg hJpos.le]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_I, one_pow,
      mul_one, hJnorm]
    have hT := norm_chebyshevT_le_one (d + j) hx
    have hW := watson_inequality hkj hτ hτkj
    have hden_le : Real.sqrt (2 * π * Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)) ≤
        Real.sqrt (2 * π * Real.sqrt (((d + j : ℕ) : ℝ) ^ 2 - τ ^ 2)) := by
      gcongr
      have hdj : (d : ℝ) ≤ ((d + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right d j
      nlinarith
    have hinv_le : (Real.sqrt (2 * π * Real.sqrt (((d + j : ℕ) : ℝ) ^ 2 - τ ^ 2)))⁻¹ ≤ C :=
      inv_anti₀ (by positivity) hden_le
    have hkap := exp_neg_kapteynExponent_le hτ hτd j
    have heq : -((d + j : ℕ) : ℝ) * Real.arcosh (((d + j : ℕ) : ℝ) / τ) +
        Real.sqrt (((d + j : ℕ) : ℝ) ^ 2 - τ ^ 2) = -kapteynExponent τ ((d + j : ℕ) : ℝ) := by
      unfold kapteynExponent; ring
    rw [heq, div_eq_mul_inv] at hW
    have hJb : besselJReal (d + j) τ ≤ C * (Real.exp (-kapteynExponent τ d) * r ^ j) := by
      calc
        besselJReal (d + j) τ
            ≤ Real.exp (-kapteynExponent τ ((d + j : ℕ) : ℝ)) *
                (Real.sqrt (2 * π * Real.sqrt (((d + j : ℕ) : ℝ) ^ 2 - τ ^ 2)))⁻¹ := hW
        _ ≤ (Real.exp (-kapteynExponent τ d) * r ^ j) * C := by
              gcongr
        _ = C * (Real.exp (-kapteynExponent τ d) * r ^ j) := by ring
    calc
      2 * besselJReal (d + j) τ *
          ‖(Polynomial.Chebyshev.T ℂ ((d + j : ℕ) : ℤ)).eval (x : ℂ)‖
          ≤ 2 * besselJReal (d + j) τ * 1 := by gcongr
      _ = 2 * besselJReal (d + j) τ := mul_one _
      _ ≤ 2 * (C * (Real.exp (-kapteynExponent τ d) * r ^ j)) := by gcongr
      _ = 2 * C * Real.exp (-kapteynExponent τ d) * r ^ j := by ring
  have hsum_term : Summable (fun j : ℕ =>
      ‖2 * Complex.I ^ (d + j) * Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ) *
        (Polynomial.Chebyshev.T ℂ ((d + j : ℕ) : ℤ)).eval (x : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom
  have h1 := norm_tsum_le_tsum_norm hsum_term
  have h2 := hsum_term.tsum_le_tsum hterm_le hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt] at h2
  have hkap_eq : -(d : ℝ) * Real.arcosh ((d : ℝ) / τ) + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2) =
      -kapteynExponent τ d := by unfold kapteynExponent; ring
  rw [hkap_eq]
  refine le_trans h1 (le_trans h2 (le_of_eq ?_))
  simp only [C]
  ring

/-! ### Lemma 2: Analytic Kapteyn Degree Bound -/

theorem theta0_pos {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    0 < theta0 τ ε := by
  rw [theta0_eq]
  have hlog : 0 < Real.log (2 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  exact Real.rpow_pos_of_pos (by positivity) _

theorem theta0_cube {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    (theta0 τ ε) ^ 3 = (3 / τ) * Real.log (2 / ε) := by
  rw [theta0_eq]
  have hlog : 0 < Real.log (2 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hnn : 0 ≤ (3 / τ) * Real.log (2 / ε) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

theorem theta0_lt_thetaUp {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    theta0 τ ε < thetaUp τ ε := by
  have ht0 := theta0_pos hτ hε0 hε
  have hexp_lt : Real.exp (-theta0 τ ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsub_pos : 0 < 1 - Real.exp (-theta0 τ ε) := sub_pos.mpr hexp_lt
  have hsub_lt : 1 - Real.exp (-theta0 τ ε) < 1 := by linarith [Real.exp_pos (-theta0 τ ε)]
  have harg_lt : 2 / ε < 2 / (ε * (1 - Real.exp (-theta0 τ ε))) := by
    rw [div_lt_div_iff₀ hε0 (by positivity)]
    nlinarith
  have hlog_lt : Real.log (2 / ε) < Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε)))) :=
    Real.log_lt_log (by positivity) harg_lt
  have hlog0 : 0 < Real.log (2 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  rw [theta0_eq, thetaUp_eq]
  exact Real.rpow_lt_rpow (by positivity) (by gcongr) (by norm_num)

theorem thetaUp_pos {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    0 < thetaUp τ ε :=
  lt_trans (theta0_pos hτ hε0 hε) (theta0_lt_thetaUp hτ hε0 hε)

theorem thetaUp_cube {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    (thetaUp τ ε) ^ 3 = (3 / τ) * Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε)))) := by
  have ht0 := theta0_pos hτ hε0 hε
  have hsub_pos : 0 < 1 - Real.exp (-theta0 τ ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsub_lt : 1 - Real.exp (-theta0 τ ε) < 1 := by linarith [Real.exp_pos (-theta0 τ ε)]
  have harg_gt : 1 < 2 / (ε * (1 - Real.exp (-theta0 τ ε))) := by
    rw [one_lt_div (by positivity)]; nlinarith
  have hlog : 0 < Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε)))) := Real.log_pos harg_gt
  have hnn : 0 ≤ (3 / τ) * Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε)))) := by positivity
  rw [thetaUp_eq, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

private theorem one_lt_cosh_of_pos' {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  linarith [cosh_ge_one_add_sq_div_two x, sq_pos_of_pos hx]

theorem kapteynDegree_gt {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    τ < (kapteynDegree τ ε : ℝ) := by
  have hup := thetaUp_pos hτ hε0 hε
  have hcosh : 1 < Real.cosh (thetaUp τ ε) := one_lt_cosh_of_pos' hup
  have hreal : τ < kapteynDegreeReal τ ε := by
    rw [kapteynDegreeReal_eq]; nlinarith
  rw [kapteynDegree_eq]
  exact lt_of_lt_of_le hreal (Nat.le_ceil _)

theorem kapteynDegree_pos {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    1 ≤ kapteynDegree τ ε := by
  have hlt := kapteynDegree_gt hτ hε0 hε
  have hpos : (0 : ℝ) < (kapteynDegree τ ε : ℝ) := lt_trans hτ hlt
  exact Nat.succ_le_of_lt (by exact_mod_cast hpos)

theorem kapteyn_tail_expr_eq_theta {τ : ℝ} {d : ℕ} (hτ : 0 < τ) (hτd : τ < d) :
    let θ := Real.arcosh ((d : ℝ) / τ)
    2 * (Real.exp (-(d : ℝ) * θ + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)) /
        (1 - Real.exp (-θ))) =
      2 * (Real.exp (-τ * (θ * Real.cosh θ - Real.sinh θ)) / (1 - Real.exp (-θ))) := by
  intro θ
  have hd_gt : 1 < (d : ℝ) / τ := (one_lt_div hτ).mpr hτd
  have hcosh : τ * Real.cosh θ = (d : ℝ) := by
    rw [Real.cosh_arcosh hd_gt.le]; field_simp [hτ.ne']
  have hsinh : τ * Real.sinh θ = Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2) := by
    rw [Real.sinh_arcosh hd_gt.le]
    have hdiv : ((d : ℝ) / τ) ^ 2 - 1 = ((d : ℝ) ^ 2 - τ ^ 2) / τ ^ 2 := by field_simp [hτ.ne']
    rw [hdiv, Real.sqrt_div (by nlinarith), Real.sqrt_sq hτ.le]
    field_simp [hτ.ne']
  congr 3
  rw [← hsinh, ← hcosh]
  ring

/-- Core linearized Kapteyn inequality: for every $\theta \ge \theta_{\mathrm{up}}(\tau, \epsilon)$,
$2 e^{-\tau \theta^3 / 3} / (1 - e^{-\theta}) \le \epsilon$. -/
theorem kapteyn_linearized_le {τ ε θ : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hθ : thetaUp τ ε ≤ θ) :
    2 * (Real.exp (-τ * θ ^ 3 / 3) / (1 - Real.exp (-θ))) ≤ ε := by
  have ht0 := theta0_pos hτ hε0 hε
  have hup := thetaUp_pos hτ hε0 hε
  have h0lt : theta0 τ ε < θ := lt_of_lt_of_le (theta0_lt_thetaUp hτ hε0 hε) hθ
  have hsub0_pos : 0 < 1 - Real.exp (-theta0 τ ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsub_ge : 1 - Real.exp (-theta0 τ ε) ≤ 1 - Real.exp (-θ) := by
    have : Real.exp (-θ) ≤ Real.exp (-theta0 τ ε) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hsub_pos : 0 < 1 - Real.exp (-θ) := lt_of_lt_of_le hsub0_pos hsub_ge
  have hcube : (thetaUp τ ε) ^ 3 ≤ θ ^ 3 := by gcongr
  have harg_pos : 0 < 2 / (ε * (1 - Real.exp (-theta0 τ ε))) := by positivity
  have hexp_up : Real.exp (-τ * (thetaUp τ ε) ^ 3 / 3) =
      ε * (1 - Real.exp (-theta0 τ ε)) / 2 := by
    have hmul : -τ * (thetaUp τ ε) ^ 3 / 3 =
        -Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε)))) := by
      rw [thetaUp_cube hτ hε0 hε]; field_simp [hτ.ne']
    rw [hmul, Real.exp_neg, Real.exp_log harg_pos, inv_div]
  have hexp_le : Real.exp (-τ * θ ^ 3 / 3) ≤ ε * (1 - Real.exp (-theta0 τ ε)) / 2 := by
    rw [← hexp_up]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [mul_div_assoc', div_le_iff₀ hsub_pos]
  nlinarith

/-- Kapteyn majorant inequality at any degree $d \ge d_{\mathrm{Kapteyn}}(\tau, \epsilon)$. -/
theorem kapteyn_majorant_le_eps {τ ε : ℝ} {d : ℕ}
    (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) (hd : kapteynDegree τ ε ≤ d) :
    2 * (Real.exp (-(d : ℝ) * Real.arcosh ((d : ℝ) / τ) + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)) /
      (1 - Real.exp (-Real.arcosh ((d : ℝ) / τ)))) ≤ ε := by
  have hτd : τ < (d : ℝ) := lt_of_lt_of_le (kapteynDegree_gt hτ hε0 hε) (by exact_mod_cast hd)
  rw [kapteyn_tail_expr_eq_theta hτ hτd]
  set θ : ℝ := Real.arcosh ((d : ℝ) / τ)
  have hup_pos := thetaUp_pos hτ hε0 hε
  have hθ_ge : thetaUp τ ε ≤ θ := by
    have hd_real : τ * Real.cosh (thetaUp τ ε) ≤ (d : ℝ) := by
      calc
        τ * Real.cosh (thetaUp τ ε) = kapteynDegreeReal τ ε := (kapteynDegreeReal_eq τ ε).symm
        _ ≤ (kapteynDegree τ ε : ℝ) := by rw [kapteynDegree_eq]; exact Nat.le_ceil _
        _ ≤ (d : ℝ) := by exact_mod_cast hd
    have hdiv : Real.cosh (thetaUp τ ε) ≤ (d : ℝ) / τ := (le_div_iff₀ hτ).mpr (by linarith)
    rw [← Real.arcosh_cosh hup_pos.le]
    exact (Real.arcosh_le_arcosh (Real.cosh_pos _)
      (lt_of_lt_of_le (Real.cosh_pos _) hdiv)).mpr hdiv
  have hθ_pos : 0 < θ := lt_of_lt_of_le hup_pos hθ_ge
  have hsub_pos : 0 < 1 - Real.exp (-θ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hlin : Real.exp (-τ * (θ * Real.cosh θ - Real.sinh θ)) ≤ Real.exp (-τ * θ ^ 3 / 3) := by
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_cosh_sub_sinh_ge hθ_pos.le
    nlinarith
  calc
    2 * (Real.exp (-τ * (θ * Real.cosh θ - Real.sinh θ)) / (1 - Real.exp (-θ)))
        ≤ 2 * (Real.exp (-τ * θ ^ 3 / 3) / (1 - Real.exp (-θ))) := by gcongr
    _ ≤ ε := kapteyn_linearized_le hτ hε0 hε hθ_ge

/-- **Lemma 2 (`lem:degree`) of `arXiv:2608.02734`**:
For every $\tau > 0$ and $\epsilon \in (0, 1/2)$, any integer degree $d \ge d_{\mathrm{Kapteyn}}
(\tau, \epsilon)$ achieves uniform Jacobi--Anger truncation error
$\mathcal{T}_\epsilon(\tau, d) \le \epsilon$. -/
theorem jacobiAngerTruncationError_le_of_kapteynDegree_le {τ ε : ℝ} {d : ℕ}
    (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) (hd : kapteynDegree τ ε ≤ d) :
    jacobiAngerTruncationError τ d ≤ ε := by
  have hτd : τ < (d : ℝ) := lt_of_lt_of_le (kapteynDegree_gt hτ hε0 hε) (by exact_mod_cast hd)
  have hd1 : 1 ≤ d := le_trans (kapteynDegree_pos hτ hε0 hε) hd
  exact le_trans (jacobiAngerTruncationError_le hτ hd1 hτd)
    (kapteyn_majorant_le_eps hτ hε0 hε hd)

/-- Exact statement of Lemma 2 at $d = d_{\mathrm{Kapteyn}}(\tau, \epsilon)$. -/
theorem jacobiAngerTruncationError_kapteynDegree_le {τ ε : ℝ}
    (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    jacobiAngerTruncationError τ (kapteynDegree τ ε) ≤ ε :=
  jacobiAngerTruncationError_le_of_kapteynDegree_le hτ hε0 hε le_rfl

/-! ### Asymptotic Expansion for Theorem 1 and Ceiling Rounding Note -/

/-- Exact unrounded asymptotic expansion of Eq. (2) (`thm:hamsim`) of `arXiv:2608.02734`:
for fixed $\epsilon \in (0, 1/2)$,
$$\tau \cosh(\theta_{\mathrm{up}}(\tau, \epsilon)) = \tau + \frac{\tau^{1/3}}{2}
\left(3 \ln\left(\frac{2}{\epsilon (1 - e^{-\theta_0(\tau, \epsilon)})}\right)\right)^{2/3}
+ O\!\left(\frac{(\ln \tau)^{4/3}}{\tau^{1/3}}\right)$$
as $\tau \to \infty$. -/
theorem kapteynDegreeReal_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ τ₀ > (1 : ℝ), ∀ τ ≥ τ₀,
      0 ≤ kapteynDegreeReal τ ε -
          (τ + (τ ^ ((1 : ℝ) / 3) / 2) *
            (3 * Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε))))) ^ ((2 : ℝ) / 3)) ∧
      kapteynDegreeReal τ ε -
          (τ + (τ ^ ((1 : ℝ) / 3) / 2) *
            (3 * Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε))))) ^ ((2 : ℝ) / 3)) ≤
        C * (Real.log τ) ^ ((4 : ℝ) / 3) / τ ^ ((1 : ℝ) / 3) := by
  set L0 : ℝ := Real.log (2 / ε)
  have hL0_pos : 0 < L0 := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  set K : ℝ := L0 + Real.log 2 + 1
  have hK_pos : 0 < K := by positivity
  -- Choose τ₀ large enough that θ₀(τ, ε) ≤ 1, 3 log(2/ε) ≤ τ, and θ_up(τ, ε) ≤ 1.
  set τ₀ : ℝ := max (max 3 (3 * L0)) (Real.exp (6 * K) + (36 * K) ^ 2)
  have hτ₀_gt1 : 1 < τ₀ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨Real.cosh 1 / 24 * (3 * (K + 1 / 3)) ^ ((4 : ℝ) / 3), by positivity, τ₀, hτ₀_gt1, ?_⟩
  intro τ hτ_ge
  have hτ_gt1 : 1 < τ := lt_of_lt_of_le hτ₀_gt1 hτ_ge
  have hτ_pos : 0 < τ := lt_trans zero_lt_one hτ_gt1
  have hlogτ_ge1 : 1 ≤ Real.log τ := by
    have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hτ3 : 3 ≤ τ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hτ_ge
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans h3 hτ3)
  have h3L0_le : 3 * L0 ≤ τ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hτ_ge
  have ht0_pos := theta0_pos hτ_pos hε0 hε
  have ht0_le1 : theta0 τ ε ≤ 1 := by
    rw [theta0_eq]
    have harg_le1 : (3 / τ) * L0 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hτ_pos]; exact h3L0_le
    exact Real.rpow_le_one (by positivity) harg_le1 (by norm_num)
  have h1sub_ge : theta0 τ ε / 2 ≤ 1 - Real.exp (-theta0 τ ε) := by
    -- For x ∈ [0, 1], e^{-x} ≤ 1 / (1 + x) ≤ 1 - x / 2.
    have hexp_ge : 1 + theta0 τ ε ≤ Real.exp (theta0 τ ε) := by
      linarith [Real.add_one_le_exp (theta0 τ ε)]
    have hinv : Real.exp (-theta0 τ ε) ≤ (1 + theta0 τ ε)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) hexp_ge
    have hfrac : (1 + theta0 τ ε)⁻¹ ≤ 1 - theta0 τ ε / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    linarith
  have hsub_pos : 0 < 1 - Real.exp (-theta0 τ ε) := lt_of_lt_of_le (by positivity) h1sub_ge
  set L : ℝ := Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε))))
  have hL_pos : 0 < L := by
    have hsub_lt1 : 1 - Real.exp (-theta0 τ ε) < 1 := by linarith [Real.exp_pos (-theta0 τ ε)]
    exact Real.log_pos (by rw [one_lt_div (by positivity)]; nlinarith)
  have hL_le : L ≤ (K + 1 / 3) * Real.log τ := by
    have harg_le : 2 / (ε * (1 - Real.exp (-theta0 τ ε))) ≤ (2 / ε) * (2 / theta0 τ ε) := by
      have h1 : 2 / (ε * (1 - Real.exp (-theta0 τ ε))) =
          (2 / ε) * (1 - Real.exp (-theta0 τ ε))⁻¹ := by
        field_simp [hε0.ne', hsub_pos.ne']
      have h2 : (1 - Real.exp (-theta0 τ ε))⁻¹ ≤ 2 / theta0 τ ε := by
        rw [inv_le_iff_one_le_mul₀ hsub_pos, div_mul_eq_mul_div, le_div_iff₀ ht0_pos]
        linarith
      rw [h1]
      gcongr
    have hlog_le : L ≤ L0 + Real.log 2 - Real.log (theta0 τ ε) := by
      have h1 := Real.log_le_log (by positivity) harg_le
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (by norm_num) ht0_pos.ne'] at h1
      linarith
    have hlog_t0 : Real.log (theta0 τ ε) = (1 / 3) * Real.log (3 * L0 / τ) := by
      rw [theta0_eq, Real.log_rpow (by positivity)]
      have : (3 / τ) * L0 = 3 * L0 / τ := by ring
      rw [this]
    have hlog_3L0 : -Real.log (3 * L0) ≤ 1 := by
      have h3L0_ge1 : 1 ≤ 3 * L0 := by
        have h4 : (4 : ℝ) < 2 / ε := by rw [lt_div_iff₀ hε0]; linarith
        have hlog4 : 2 * Real.log 2 < L0 := by
          have h := Real.log_lt_log (by positivity) h4
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
          simpa [L0] using h
        have hlog2 := Real.log_two_gt_d9
        linarith
      linarith [Real.log_nonneg h3L0_ge1]
    have hneg_t0 : -Real.log (theta0 τ ε) ≤ (1 / 3) * Real.log τ + 1 := by
      rw [hlog_t0, Real.log_div (by positivity) hτ_pos.ne']
      linarith
    nlinarith [hlogτ_ge1, hK_pos]
  have hup_pos := thetaUp_pos hτ_pos hε0 hε
  have hup_le1 : thetaUp τ ε ≤ 1 := by
    have hlog_le_sqrt : Real.log τ ≤ 2 * Real.sqrt τ := by
      have h1 : Real.log (Real.sqrt τ) ≤ Real.sqrt τ := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hτ_pos)]
      rw [Real.log_sqrt hτ_pos.le] at h1
      linarith
    have hτ_sq : (36 * K) ^ 2 ≤ τ :=
      le_trans (by linarith [Real.exp_pos (6 * K)]) (le_trans (le_max_right _ _) hτ_ge)
    have hsqrt_ge : 36 * K ≤ Real.sqrt τ := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 36 * K)]
      exact Real.sqrt_le_sqrt hτ_sq
    have h3L_le : 3 * L ≤ τ := by
      have hK1 : K + 1 / 3 ≤ 2 * K := by
        have hK_ge1 : 1 ≤ K := by
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          linarith
        linarith
      have h1 : 3 * L ≤ 6 * K * Real.log τ := by nlinarith [hL_le, hlogτ_ge1]
      have h2 : 6 * K * Real.log τ ≤ 12 * K * Real.sqrt τ := by nlinarith [hlog_le_sqrt]
      have h3 : 12 * K * Real.sqrt τ ≤ Real.sqrt τ * Real.sqrt τ := by
        nlinarith [Real.sqrt_nonneg τ]
      rw [Real.mul_self_sqrt hτ_pos.le] at h3
      linarith
    rw [thetaUp_eq]
    have harg_le1 : (3 / τ) * L ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hτ_pos]; exact h3L_le
    exact Real.rpow_le_one (by positivity) harg_le1 (by norm_num)
  have hmain_eq : τ * (thetaUp τ ε) ^ 2 / 2 =
      (τ ^ ((1 : ℝ) / 3) / 2) * (3 * L) ^ ((2 : ℝ) / 3) := by
    rw [thetaUp_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (1 : ℝ) / 3 * (2 : ℕ) = 2 / 3 := by norm_num
    rw [hexp, show (3 / τ) * L = (3 * L) / τ by ring,
      Real.div_rpow (by positivity) hτ_pos.le]
    have hτ_pow : τ / τ ^ ((2 : ℝ) / 3) = τ ^ ((1 : ℝ) / 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one τ]
      rw [← Real.rpow_sub hτ_pos]
      norm_num
    calc
      τ * ((3 * L) ^ ((2 : ℝ) / 3) / τ ^ ((2 : ℝ) / 3)) / 2
          = (τ / τ ^ ((2 : ℝ) / 3)) / 2 * (3 * L) ^ ((2 : ℝ) / 3) := by ring
      _ = (τ ^ ((1 : ℝ) / 3) / 2) * (3 * L) ^ ((2 : ℝ) / 3) := by rw [hτ_pow]
  have hpow4_eq : τ * (thetaUp τ ε) ^ 4 = (3 * L) ^ ((4 : ℝ) / 3) / τ ^ ((1 : ℝ) / 3) := by
    rw [thetaUp_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (1 : ℝ) / 3 * (4 : ℕ) = 4 / 3 := by norm_num
    rw [hexp, show (3 / τ) * L = (3 * L) / τ by ring,
      Real.div_rpow (by positivity) hτ_pos.le]
    have hτ_pow : τ / τ ^ ((4 : ℝ) / 3) = (τ ^ ((1 : ℝ) / 3))⁻¹ := by
      conv_lhs => arg 1; rw [← Real.rpow_one τ]
      rw [← Real.rpow_sub hτ_pos, show (1 : ℝ) - 4 / 3 = -((1 : ℝ) / 3) by norm_num,
        Real.rpow_neg hτ_pos.le]
    calc
      τ * ((3 * L) ^ ((4 : ℝ) / 3) / τ ^ ((4 : ℝ) / 3))
          = (3 * L) ^ ((4 : ℝ) / 3) * (τ / τ ^ ((4 : ℝ) / 3)) := by ring
      _ = (3 * L) ^ ((4 : ℝ) / 3) / τ ^ ((1 : ℝ) / 3) := by rw [hτ_pow, ← div_eq_mul_inv]
  constructor
  · rw [kapteynDegreeReal_eq, ← hmain_eq]
    have hc := cosh_ge_one_add_sq_div_two (thetaUp τ ε)
    nlinarith
  · rw [kapteynDegreeReal_eq, ← hmain_eq]
    have hc := cosh_le_one_add_sq_div_two_add_pow_four hup_pos.le hup_le1
    have hdiff : τ * Real.cosh (thetaUp τ ε) - (τ + τ * (thetaUp τ ε) ^ 2 / 2) ≤
        Real.cosh 1 / 24 * (τ * (thetaUp τ ε) ^ 4) := by nlinarith
    refine le_trans hdiff ?_
    rw [hpow4_eq]
    have h3L_bound : (3 * L) ^ ((4 : ℝ) / 3) ≤
        (3 * (K + 1 / 3)) ^ ((4 : ℝ) / 3) * (Real.log τ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [hL_le]) (by norm_num)
    have hτ13_pos : 0 < τ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hτ_pos _
    have hc1_pos : 0 < Real.cosh 1 / 24 := by positivity
    calc
      Real.cosh 1 / 24 * ((3 * L) ^ ((4 : ℝ) / 3) / τ ^ ((1 : ℝ) / 3))
          ≤ Real.cosh 1 / 24 * (((3 * (K + 1 / 3)) ^ ((4 : ℝ) / 3) *
              (Real.log τ) ^ ((4 : ℝ) / 3)) / τ ^ ((1 : ℝ) / 3)) := by gcongr
      _ = Real.cosh 1 / 24 * (3 * (K + 1 / 3)) ^ ((4 : ℝ) / 3) *
            (Real.log τ) ^ ((4 : ℝ) / 3) / τ ^ ((1 : ℝ) / 3) := by ring

/-- **Ceiling rounding note for Theorem 1 (Eq. (2) of `arXiv:2608.02734`)**:
Because `kapteynDegree τ ε = ⌈kapteynDegreeReal τ ε⌉₊` takes integer values while
`kapteynDegreeReal τ ε` varies continuously and unboundedly, the difference between the ceiling
`kapteynDegree τ ε` and the main asymptotic expression
$\tau + \frac{\tau^{1/3}}{2}(3 \ln(2 / (\epsilon (1 - e^{-\theta_0}))))^{2/3}$ is $\ge 1/2$
for arbitrarily large $\tau$, so the $\tilde{O}(\tau^{-1/3})$ remainder applies to the unrounded
expression `kapteynDegreeReal` while the ceiling adds an $O(1)$ rounding term in $[0, 1)$. -/
theorem kapteynDegree_ceiling_gap_not_tendsto_zero {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (M : ℝ) :
    ∃ τ ≥ M, 0 < τ ∧
      1 / 2 ≤ |(kapteynDegree τ ε : ℝ) -
        (τ + (τ ^ ((1 : ℝ) / 3) / 2) *
          (3 * Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε))))) ^ ((2 : ℝ) / 3))| := by
  obtain ⟨C, hC_pos, τ₀, hτ₀_gt1, hasymp⟩ := kapteynDegreeReal_asymptotic hε0 hε
  set a : ℝ := max (max M τ₀) 2
  have ha_ge_M : M ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have ha_ge_τ₀ : τ₀ ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  set k : ℕ := ⌈kapteynDegreeReal a ε⌉₊ + 1
  have ha_lt_target : kapteynDegreeReal a ε < (k : ℝ) + 1 / 4 := by
    have hle : kapteynDegreeReal a ε ≤ (⌈kapteynDegreeReal a ε⌉₊ : ℝ) := Nat.le_ceil _
    have hk_eq : (k : ℝ) = (⌈kapteynDegreeReal a ε⌉₊ : ℝ) + 1 := by push_cast [k]; rfl
    linarith
  set b : ℝ := max (a + 1) ((k : ℝ) + 1)
  have hab : a ≤ b := by linarith [le_max_left (a + 1) ((k : ℝ) + 1)]
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hb_gt_target : (k : ℝ) + 1 / 4 < kapteynDegreeReal b ε := by
    have h1 : b < kapteynDegreeReal b ε := by
      rw [kapteynDegreeReal_eq]
      nlinarith [one_lt_cosh_of_pos' (thetaUp_pos hb_pos hε0 hε)]
    linarith [le_max_right (a + 1) ((k : ℝ) + 1)]
  have hcont : ContinuousOn (fun t : ℝ => kapteynDegreeReal t ε) (Icc a b) := by
    have ht0_cont : ContinuousOn (fun t : ℝ => theta0 t ε) (Icc a b) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have hlog : 0 < Real.log (2 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
      simp_rw [theta0_eq]
      refine ContinuousAt.continuousWithinAt ?_
      exact (((continuousAt_const.div continuousAt_id ht_pos.ne').mul continuousAt_const).rpow
        continuousAt_const (Or.inl (mul_ne_zero (div_ne_zero (by norm_num) ht_pos.ne') hlog.ne')))
    have htup_cont : ContinuousOn (fun t : ℝ => thetaUp t ε) (Icc a b) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have ht0_p := theta0_pos ht_pos hε0 hε
      have hsub_p : 0 < 1 - Real.exp (-theta0 t ε) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hsub_lt : 1 - Real.exp (-theta0 t ε) < 1 := by linarith [Real.exp_pos (-theta0 t ε)]
      have harg_gt : 1 < 2 / (ε * (1 - Real.exp (-theta0 t ε))) := by
        rw [one_lt_div (by positivity)]; nlinarith
      have hlog_p : 0 < Real.log (2 / (ε * (1 - Real.exp (-theta0 t ε)))) := Real.log_pos harg_gt
      have hsub_cont : ContinuousWithinAt (fun s : ℝ => 1 - Real.exp (-theta0 s ε)) (Icc a b) t :=
        continuousWithinAt_const.sub (Real.continuous_exp.continuousAt.comp_continuousWithinAt
          (ht0_cont t ht).neg)
      have harg_cont : ContinuousWithinAt (fun s : ℝ => 2 / (ε * (1 - Real.exp (-theta0 s ε))))
          (Icc a b) t :=
        continuousWithinAt_const.div (continuousWithinAt_const.mul hsub_cont) (by positivity)
      have hlog_cont : ContinuousWithinAt
          (fun s : ℝ => Real.log (2 / (ε * (1 - Real.exp (-theta0 s ε))))) (Icc a b) t :=
        (Real.continuousAt_log (by positivity)).comp_continuousWithinAt harg_cont
      have hmul_cont : ContinuousWithinAt
          (fun s : ℝ => (3 / s) * Real.log (2 / (ε * (1 - Real.exp (-theta0 s ε))))) (Icc a b) t :=
        (continuousWithinAt_const.div continuousWithinAt_id ht_pos.ne').mul hlog_cont
      simp_rw [thetaUp_eq]
      exact hmul_cont.rpow continuousWithinAt_const (Or.inl (by positivity))
    simp_rw [kapteynDegreeReal_eq]
    exact continuousOn_id.mul (Real.continuous_cosh.comp_continuousOn htup_cont)
  have hmem : (k : ℝ) + 1 / 4 ∈ Icc (kapteynDegreeReal a ε) (kapteynDegreeReal b ε) :=
    ⟨ha_lt_target.le, hb_gt_target.le⟩
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc hab hcont hmem
  dsimp only at hτ_eq
  have hτ_ge_M : M ≤ τ := le_trans ha_ge_M hτ_mem.1
  have hτ_pos : 0 < τ := lt_of_lt_of_le ha_pos hτ_mem.1
  have hτ_ge_τ₀ : τ₀ ≤ τ := le_trans ha_ge_τ₀ hτ_mem.1
  have hceil : kapteynDegree τ ε = k + 1 := by
    rw [kapteynDegree_eq, hτ_eq]
    have hlt : (k : ℝ) < (k : ℝ) + 1 / 4 := by linarith
    have hle : (k : ℝ) + 1 / 4 ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact le_antisymm (Nat.ceil_le.mpr hle) (Nat.lt_ceil.mpr hlt)
  have hge0 := (hasymp τ hτ_ge_τ₀).1
  refine ⟨τ, hτ_ge_M, hτ_pos, ?_⟩
  have hdiff_ge : 3 / 4 ≤ (kapteynDegree τ ε : ℝ) -
      (τ + (τ ^ ((1 : ℝ) / 3) / 2) *
        (3 * Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε))))) ^ ((2 : ℝ) / 3)) := by
    rw [hceil]
    push_cast
    linarith [hτ_eq, hge0]
  rw [abs_of_nonneg (by linarith)]
  linarith

/-! ### Lemma 3: Watson Degree Bound, Domain Counterexample, and Sharp Repair -/

/-- **Domain counterexample for Lemma 3 (`lem:watson_degree`) and Theorem 2 (`thm:hamsim2`)**:
At $(\tau, \epsilon) = (1/1000, 1/4)$ (which satisfies $\tau > 0$ and $\epsilon \in (0, 1/2)$),
the logarithm argument inside $\theta_{\mathrm{lo}}(\tau, \epsilon)$ satisfies
$\frac{2}{\epsilon (1 - e^{-\theta_{\mathrm{up}}}) \sqrt{2\pi \tau \sinh(\theta_{\mathrm{up}})}}
< 1$, so its logarithm is strictly negative. -/
theorem watson_thetaLoArg_lt_one_counterexample :
    (0 : ℝ) < 1 / 1000 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      thetaLoArg (1 / 1000) (1 / 4) < 1 ∧
      Real.log (thetaLoArg (1 / 1000) (1 / 4)) < 0 := by
  have hτ : (0 : ℝ) < 1 / 1000 := by norm_num
  have hε0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hε : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hlog8 : (2 : ℝ) < Real.log (2 / (1 / 4 : ℝ)) := by
    have h8 : (2 / (1 / 4 : ℝ)) = 2 ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    have h2 := Real.log_two_gt_d9
    norm_num at *
    linarith
  have ht0_gt18 : (18 : ℝ) < theta0 (1 / 1000) (1 / 4) := by
    have hcube : (18 : ℝ) ^ 3 < (theta0 (1 / 1000) (1 / 4)) ^ 3 := by
      rw [theta0_cube hτ hε0 hε]
      linarith
    have ht0_nn : 0 ≤ theta0 (1 / 1000) (1 / 4) := (theta0_pos hτ hε0 hε).le
    by_contra hle
    push Not at hle
    have : (theta0 (1 / 1000) (1 / 4)) ^ 3 ≤ (18 : ℝ) ^ 3 := by gcongr
    linarith
  have hup_gt18 : (18 : ℝ) < thetaUp (1 / 1000) (1 / 4) :=
    lt_trans ht0_gt18 (theta0_lt_thetaUp hτ hε0 hε)
  have hexp18 : (2 : ℝ) ^ 18 ≤ Real.exp (thetaUp (1 / 1000) (1 / 4)) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ^ 18 ≤ (Real.exp 1) ^ 18 := by gcongr
    rw [← Real.exp_nat_mul] at h2
    have h3 : Real.exp ((18 : ℕ) * (1 : ℝ)) ≤ Real.exp (thetaUp (1 / 1000) (1 / 4)) := by
      apply Real.exp_le_exp.mpr
      norm_num
      linarith
    exact le_trans h2 h3
  have hexp_neg : Real.exp (-thetaUp (1 / 1000) (1 / 4)) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have hge2 : (2 : ℝ) ≤ Real.exp (thetaUp (1 / 1000) (1 / 4)) :=
      le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 18) hexp18
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hge2
  have hsub_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-thetaUp (1 / 1000) (1 / 4)) := by linarith
  have hsinh_gt : (100000 : ℝ) < Real.sinh (thetaUp (1 / 1000) (1 / 4)) := by
    rw [Real.sinh_eq]
    have h218 : (262144 : ℝ) = (2 : ℝ) ^ 18 := by norm_num
    linarith
  have hrad_gt : (400 : ℝ) < 2 * π * (1 / 1000) * Real.sinh (thetaUp (1 / 1000) (1 / 4)) := by
    have hpi := Real.pi_gt_three
    nlinarith
  have hsqrt_gt : (20 : ℝ) < Real.sqrt (2 * π * (1 / 1000) *
      Real.sinh (thetaUp (1 / 1000) (1 / 4))) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hden_gt : (2 : ℝ) < (1 / 4 : ℝ) * (1 - Real.exp (-thetaUp (1 / 1000) (1 / 4))) *
      Real.sqrt (2 * π * (1 / 1000) * Real.sinh (thetaUp (1 / 1000) (1 / 4))) := by
    nlinarith
  have harg_pos : 0 < thetaLoArg (1 / 1000) (1 / 4) := by
    rw [thetaLoArg_eq]; positivity
  have harg_lt : thetaLoArg (1 / 1000) (1 / 4) < 1 := by
    rw [thetaLoArg_eq, div_lt_one (by linarith)]
    exact hden_gt
  exact ⟨hτ, hε0, hε, harg_lt, Real.log_neg harg_pos harg_lt⟩

/-- Unconditional positivity/size lemma: for every $\tau > 0$ and $\epsilon \in (0, 1/2)$,
$2 \pi \tau \sinh(\theta_{\mathrm{up}}(\tau, \epsilon)) > 1$. -/
theorem one_lt_two_pi_mul_tau_mul_sinh_thetaUp {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε)
    (hε : ε < 1 / 2) :
    1 < 2 * π * τ * Real.sinh (thetaUp τ ε) := by
  have ht0 := theta0_pos hτ hε0 hε
  have hup := thetaUp_pos hτ hε0 hε
  have h0lt := theta0_lt_thetaUp hτ hε0 hε
  have hsinh_ge := sinh_ge_cube_div_six hup.le
  have hcube_gt : (theta0 τ ε) ^ 3 < (thetaUp τ ε) ^ 3 := by gcongr
  have hlog4 : 2 * Real.log 2 < Real.log (2 / ε) := by
    have h4 : (4 : ℝ) < 2 / ε := by rw [lt_div_iff₀ hε0]; linarith
    have h := Real.log_lt_log (by norm_num) h4
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
    simpa using h
  have hpi := Real.pi_gt_three
  have hlog2 := Real.log_two_gt_d9
  have htau_cube : τ * (theta0 τ ε) ^ 3 = 3 * Real.log (2 / ε) := by
    rw [theta0_cube hτ hε0 hε]; field_simp [hτ.ne']
  have hstep1 : π * Real.log (2 / ε) < 2 * π * τ * Real.sinh (thetaUp τ ε) := by
    have h1 : 2 * π * τ * ((theta0 τ ε) ^ 3 / 6) = π * Real.log (2 / ε) := by
      have : 2 * π * τ * ((theta0 τ ε) ^ 3 / 6) = π * (τ * (theta0 τ ε) ^ 3) / 3 := by ring
      rw [this, htau_cube]; ring
    have h2 : 2 * π * τ * ((theta0 τ ε) ^ 3 / 6) < 2 * π * τ * ((thetaUp τ ε) ^ 3 / 6) := by
      gcongr
    have h3 : 2 * π * τ * ((thetaUp τ ε) ^ 3 / 6) ≤ 2 * π * τ * Real.sinh (thetaUp τ ε) := by
      gcongr
    linarith
  nlinarith

theorem thetaLo_pos {τ ε : ℝ} (hτ : 0 < τ) (hdom : 1 < thetaLoArg τ ε) :
    0 < thetaLo τ ε := by
  rw [thetaLo_eq]
  exact Real.rpow_pos_of_pos (mul_pos (by positivity) (Real.log_pos hdom)) _

theorem thetaLo_cube {τ ε : ℝ} (hτ : 0 < τ) (hdom : 1 < thetaLoArg τ ε) :
    (thetaLo τ ε) ^ 3 = (3 / τ) * Real.log (thetaLoArg τ ε) := by
  have hlog := Real.log_pos hdom
  have hnn : 0 ≤ (3 / τ) * Real.log (thetaLoArg τ ε) := by positivity
  rw [thetaLo_eq, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

theorem thetaLo_lt_thetaUp {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hdom : 1 < thetaLoArg τ ε) :
    thetaLo τ ε < thetaUp τ ε := by
  have ht0 := theta0_pos hτ hε0 hε
  have hup := thetaUp_pos hτ hε0 hε
  have h0lt := theta0_lt_thetaUp hτ hε0 hε
  have hsqrt_gt1 : 1 < Real.sqrt (2 * π * τ * Real.sinh (thetaUp τ ε)) := by
    rw [Real.lt_sqrt zero_le_one, one_pow]
    exact one_lt_two_pi_mul_tau_mul_sinh_thetaUp hτ hε0 hε
  have hsub0_pos : 0 < 1 - Real.exp (-theta0 τ ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsub_lt : 1 - Real.exp (-theta0 τ ε) < 1 - Real.exp (-thetaUp τ ε) := by
    have : Real.exp (-thetaUp τ ε) < Real.exp (-theta0 τ ε) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hsub_up_pos : 0 < 1 - Real.exp (-thetaUp τ ε) := lt_trans hsub0_pos hsub_lt
  have harg_lt : thetaLoArg τ ε < 2 / (ε * (1 - Real.exp (-theta0 τ ε))) := by
    rw [thetaLoArg_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul' hsub_lt.le hsqrt_gt1 zero_le_one hsub_up_pos]
  have hlog_lt : Real.log (thetaLoArg τ ε) <
      Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε)))) :=
    Real.log_lt_log (lt_trans zero_lt_one hdom) harg_lt
  rw [thetaLo_eq, thetaUp_eq]
  exact Real.rpow_lt_rpow (mul_nonneg (by positivity) (Real.log_pos hdom).le) (by gcongr)
    (by norm_num)

theorem thetaLo_lt_thetaWatson {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hdom : 1 < thetaLoArg τ ε) :
    thetaLo τ ε < thetaWatson τ ε := by
  have hlo_pos := thetaLo_pos hτ hdom
  have hlo_lt_up := thetaLo_lt_thetaUp hτ hε0 hε hdom
  have hsub_lo_pos : 0 < 1 - Real.exp (-thetaLo τ ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsub_lt : 1 - Real.exp (-thetaLo τ ε) < 1 - Real.exp (-thetaUp τ ε) := by
    have : Real.exp (-thetaUp τ ε) < Real.exp (-thetaLo τ ε) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hsub_up_pos : 0 < 1 - Real.exp (-thetaUp τ ε) := lt_trans hsub_lo_pos hsub_lt
  have hsinh_lo_pos : 0 < Real.sinh (thetaLo τ ε) := Real.sinh_pos_iff.mpr hlo_pos
  have hsinh_lt : Real.sinh (thetaLo τ ε) < Real.sinh (thetaUp τ ε) :=
    Real.sinh_lt_sinh.mpr hlo_lt_up
  have hsinh_up_pos : 0 < Real.sinh (thetaUp τ ε) := lt_trans hsinh_lo_pos hsinh_lt
  have hsqrt_lt : Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)) <
      Real.sqrt (2 * π * τ * Real.sinh (thetaUp τ ε)) :=
    Real.sqrt_lt_sqrt (by positivity) (by gcongr)
  have hden_lt : ε * (1 - Real.exp (-thetaLo τ ε)) *
      Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)) <
      ε * (1 - Real.exp (-thetaUp τ ε)) *
      Real.sqrt (2 * π * τ * Real.sinh (thetaUp τ ε)) := by
    have h1 : ε * (1 - Real.exp (-thetaLo τ ε)) < ε * (1 - Real.exp (-thetaUp τ ε)) := by gcongr
    have hsqrt_pos : 0 < Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)) := by positivity
    exact mul_lt_mul'' h1 hsqrt_lt (by positivity) hsqrt_pos.le
  have harg_gt : thetaLoArg τ ε < 2 / (ε * (1 - Real.exp (-thetaLo τ ε)) *
      Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε))) := by
    rw [thetaLoArg_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hlog_gt : Real.log (thetaLoArg τ ε) <
      Real.log (2 / (ε * (1 - Real.exp (-thetaLo τ ε)) *
        Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)))) :=
    Real.log_lt_log (lt_trans zero_lt_one hdom) harg_gt
  rw [thetaLo_eq, thetaWatson_eq]
  exact Real.rpow_lt_rpow (mul_nonneg (by positivity) (Real.log_pos hdom).le) (by gcongr)
    (by norm_num)

theorem thetaWatson_pos {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hdom : 1 < thetaLoArg τ ε) :
    0 < thetaWatson τ ε :=
  lt_trans (thetaLo_pos hτ hdom) (thetaLo_lt_thetaWatson hτ hε0 hε hdom)

theorem thetaWatson_cube {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hdom : 1 < thetaLoArg τ ε) :
    (thetaWatson τ ε) ^ 3 = (3 / τ) * Real.log (2 / (ε * (1 - Real.exp (-thetaLo τ ε)) *
      Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)))) := by
  have hlo_pos := thetaLo_pos hτ hdom
  have hlo_lt_up := thetaLo_lt_thetaUp hτ hε0 hε hdom
  have hsub_lo_pos : 0 < 1 - Real.exp (-thetaLo τ ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsinh_lo_pos : 0 < Real.sinh (thetaLo τ ε) := Real.sinh_pos_iff.mpr hlo_pos
  have hsub_lt : 1 - Real.exp (-thetaLo τ ε) < 1 - Real.exp (-thetaUp τ ε) := by
    have : Real.exp (-thetaUp τ ε) < Real.exp (-thetaLo τ ε) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hsub_up_pos : 0 < 1 - Real.exp (-thetaUp τ ε) := lt_trans hsub_lo_pos hsub_lt
  have hsinh_up_pos : 0 < Real.sinh (thetaUp τ ε) :=
    lt_trans hsinh_lo_pos (Real.sinh_lt_sinh.mpr hlo_lt_up)
  have hsqrt_lt : Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)) <
      Real.sqrt (2 * π * τ * Real.sinh (thetaUp τ ε)) :=
    Real.sqrt_lt_sqrt (by positivity) (by gcongr; exact Real.sinh_lt_sinh.mpr hlo_lt_up)
  have hden_lt : ε * (1 - Real.exp (-thetaLo τ ε)) *
      Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)) <
      ε * (1 - Real.exp (-thetaUp τ ε)) *
      Real.sqrt (2 * π * τ * Real.sinh (thetaUp τ ε)) := by
    have h1 : ε * (1 - Real.exp (-thetaLo τ ε)) < ε * (1 - Real.exp (-thetaUp τ ε)) := by gcongr
    have hsqrt_pos : 0 < Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)) := by positivity
    exact mul_lt_mul'' h1 hsqrt_lt (by positivity) hsqrt_pos.le
  have harg_gt1 : 1 < 2 / (ε * (1 - Real.exp (-thetaLo τ ε)) *
      Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε))) := by
    refine lt_trans hdom ?_
    rw [thetaLoArg_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hnn : 0 ≤ (3 / τ) * Real.log (2 / (ε * (1 - Real.exp (-thetaLo τ ε)) *
      Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)))) :=
    mul_nonneg (by positivity) (Real.log_pos harg_gt1).le
  rw [thetaWatson_eq, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- Core linearized Watson inequality: under `1 < thetaLoArg τ ε`, for every
$\theta \ge \theta_{\mathrm{Watson}}(\tau, \epsilon)$,
$\frac{2}{\sqrt{2\pi\tau\sinh\theta}} \frac{e^{-\tau \theta^3 / 3}}{1 - e^{-\theta}} < \epsilon$.
-/
theorem watson_linearized_lt {τ ε θ : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hdom : 1 < thetaLoArg τ ε) (hθ : thetaWatson τ ε ≤ θ) :
    (2 / Real.sqrt (2 * π * τ * Real.sinh θ)) *
        (Real.exp (-τ * θ ^ 3 / 3) / (1 - Real.exp (-θ))) < ε := by
  have hlo_pos := thetaLo_pos hτ hdom
  have hlo_lt_w := thetaLo_lt_thetaWatson hτ hε0 hε hdom
  have hw_pos := thetaWatson_pos hτ hε0 hε hdom
  have hlo_lt_θ : thetaLo τ ε < θ := lt_of_lt_of_le hlo_lt_w hθ
  have hsub_lo_pos : 0 < 1 - Real.exp (-thetaLo τ ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsub_lt : 1 - Real.exp (-thetaLo τ ε) < 1 - Real.exp (-θ) := by
    have : Real.exp (-θ) < Real.exp (-thetaLo τ ε) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hsub_pos : 0 < 1 - Real.exp (-θ) := lt_trans hsub_lo_pos hsub_lt
  have hsinh_lo_pos : 0 < Real.sinh (thetaLo τ ε) := Real.sinh_pos_iff.mpr hlo_pos
  have hsinh_lt : Real.sinh (thetaLo τ ε) < Real.sinh θ := Real.sinh_lt_sinh.mpr hlo_lt_θ
  have hsqrt_lo_pos : 0 < Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)) := by positivity
  have hsqrt_lt : Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)) <
      Real.sqrt (2 * π * τ * Real.sinh θ) :=
    Real.sqrt_lt_sqrt (by positivity) (by gcongr)
  have hsqrt_pos : 0 < Real.sqrt (2 * π * τ * Real.sinh θ) := lt_trans hsqrt_lo_pos hsqrt_lt
  have hcube : (thetaWatson τ ε) ^ 3 ≤ θ ^ 3 := by gcongr
  have harg_pos : 0 < 2 / (ε * (1 - Real.exp (-thetaLo τ ε)) *
      Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε))) := by positivity
  have hexp_w : Real.exp (-τ * (thetaWatson τ ε) ^ 3 / 3) =
      ε * (1 - Real.exp (-thetaLo τ ε)) * Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)) / 2 := by
    have hmul : -τ * (thetaWatson τ ε) ^ 3 / 3 =
        -Real.log (2 / (ε * (1 - Real.exp (-thetaLo τ ε)) *
          Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)))) := by
      rw [thetaWatson_cube hτ hε0 hε hdom]; field_simp [hτ.ne']
    rw [hmul, Real.exp_neg, Real.exp_log harg_pos, inv_div]
  have hexp_le : Real.exp (-τ * θ ^ 3 / 3) ≤
      ε * (1 - Real.exp (-thetaLo τ ε)) * Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)) / 2 := by
    rw [← hexp_w]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hprod_lt : (1 - Real.exp (-thetaLo τ ε)) *
      Real.sqrt (2 * π * τ * Real.sinh (thetaLo τ ε)) <
      (1 - Real.exp (-θ)) * Real.sqrt (2 * π * τ * Real.sinh θ) :=
    mul_lt_mul'' hsub_lt hsqrt_lt hsub_lo_pos.le hsqrt_lo_pos.le
  rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Under `1 < thetaLoArg τ ε`, `watsonDegree τ ε` automatically satisfies
$d \ge \sqrt{\tau^2 + 1 / (4 \pi^2)}$ (and in particular $d > \tau$ and $d \ge 1$). -/
theorem watsonDegree_ge_sqrt {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hdom : 1 < thetaLoArg τ ε) :
    Real.sqrt (τ ^ 2 + 1 / (4 * π ^ 2)) ≤ (watsonDegree τ ε : ℝ) := by
  set θ_poi : ℝ := Real.arsinh (1 / (2 * π * τ))
  have hpoi_pos : 0 < θ_poi := by
    have hpos : (0 : ℝ) < 1 / (2 * π * τ) := by positivity
    rw [← Real.arsinh_zero]
    exact Real.arsinh_lt_arsinh.mpr hpos
  have hsinh_poi : Real.sinh θ_poi = 1 / (2 * π * τ) := Real.sinh_arsinh _
  have hrad_poi : 2 * π * τ * Real.sinh θ_poi = 1 := by
    rw [hsinh_poi]; field_simp [Real.pi_pos.ne', hτ.ne']
  have hcube_poi : τ * θ_poi ^ 3 / 3 ≤ 1 / π := by
    have h1 := sinh_ge_cube_div_six hpoi_pos.le
    rw [hsinh_poi] at h1
    have h2 : τ * (θ_poi ^ 3 / 6) ≤ τ * (1 / (2 * π * τ)) := by gcongr
    have h3 : τ * (1 / (2 * π * τ)) = 1 / (2 * π) := by field_simp [hτ.ne', Real.pi_pos.ne']
    have h4 : τ * θ_poi ^ 3 / 3 = 2 * (τ * (θ_poi ^ 3 / 6)) := by ring
    have h5 : 2 * (1 / (2 * π)) = 1 / π := by ring
    linarith
  have hW_poi_gt : ε < (2 / Real.sqrt (2 * π * τ * Real.sinh θ_poi)) *
      (Real.exp (-τ * θ_poi ^ 3 / 3) / (1 - Real.exp (-θ_poi))) := by
    rw [hrad_poi, Real.sqrt_one, div_one]
    have hsub_pos : 0 < 1 - Real.exp (-θ_poi) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hsub_lt1 : 1 - Real.exp (-θ_poi) < 1 := by linarith [Real.exp_pos (-θ_poi)]
    have hexp_gt : (1 / 3 : ℝ) < Real.exp (-τ * θ_poi ^ 3 / 3) := by
      have h1 : -1 ≤ -τ * θ_poi ^ 3 / 3 := by
        have hpi := Real.pi_gt_three
        have : 1 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
        linarith
      have h2 : Real.exp (-1 : ℝ) ≤ Real.exp (-τ * θ_poi ^ 3 / 3) := Real.exp_le_exp.mpr h1
      have h3 : (1 / 3 : ℝ) < Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
      linarith
    have hdiv_gt : (1 / 3 : ℝ) < Real.exp (-τ * θ_poi ^ 3 / 3) / (1 - Real.exp (-θ_poi)) := by
      rw [lt_div_iff₀ hsub_pos]; nlinarith
    linarith
  have hpoi_lt_w : θ_poi < thetaWatson τ ε := by
    by_contra hle
    push Not at hle
    have hW_le := watson_linearized_lt hτ hε0 hε hdom hle
    linarith
  have hcosh_poi : τ * Real.cosh θ_poi = Real.sqrt (τ ^ 2 + 1 / (4 * π ^ 2)) := by
    rw [Real.cosh_arsinh]
    have h1 : 1 + (1 / (2 * π * τ)) ^ 2 = (τ ^ 2 + 1 / (4 * π ^ 2)) / τ ^ 2 := by
      field_simp [hτ.ne', Real.pi_pos.ne']; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hτ.le]
    field_simp [hτ.ne']
  have hcosh_le : Real.cosh θ_poi ≤ Real.cosh (thetaWatson τ ε) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hpoi_pos.le,
      abs_of_nonneg (thetaWatson_pos hτ hε0 hε hdom).le]
    exact hpoi_lt_w.le
  calc
    Real.sqrt (τ ^ 2 + 1 / (4 * π ^ 2))
        = τ * Real.cosh θ_poi := hcosh_poi.symm
    _ ≤ τ * Real.cosh (thetaWatson τ ε) := by gcongr
    _ = watsonDegreeReal τ ε := (watsonDegreeReal_eq τ ε).symm
    _ ≤ (watsonDegree τ ε : ℝ) := by rw [watsonDegree_eq]; exact Nat.le_ceil _

theorem watsonDegree_gt {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hdom : 1 < thetaLoArg τ ε) :
    τ < (watsonDegree τ ε : ℝ) := by
  have hsq := watsonDegree_ge_sqrt hτ hε0 hε hdom
  have hlt : τ < Real.sqrt (τ ^ 2 + 1 / (4 * π ^ 2)) := by
    calc
      τ = Real.sqrt (τ ^ 2) := (Real.sqrt_sq hτ.le).symm
      _ < Real.sqrt (τ ^ 2 + 1 / (4 * π ^ 2)) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right (τ ^ 2) (by positivity))
  linarith

theorem watsonDegree_pos {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hdom : 1 < thetaLoArg τ ε) :
    1 ≤ watsonDegree τ ε := by
  have hpos : (0 : ℝ) < (watsonDegree τ ε : ℝ) := lt_trans hτ (watsonDegree_gt hτ hε0 hε hdom)
  exact Nat.succ_le_of_lt (by exact_mod_cast hpos)

theorem watson_tail_expr_eq_theta {τ : ℝ} {d : ℕ} (hτ : 0 < τ) (hτd : τ < d) :
    let θ := Real.arcosh ((d : ℝ) / τ)
    (2 / Real.sqrt (2 * π * Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2))) *
        (Real.exp (-(d : ℝ) * θ + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)) /
          (1 - Real.exp (-θ))) =
      (2 / Real.sqrt (2 * π * τ * Real.sinh θ)) *
        (Real.exp (-τ * (θ * Real.cosh θ - Real.sinh θ)) / (1 - Real.exp (-θ))) := by
  intro θ
  have hd_gt : 1 < (d : ℝ) / τ := (one_lt_div hτ).mpr hτd
  have hcosh : τ * Real.cosh θ = (d : ℝ) := by
    rw [Real.cosh_arcosh hd_gt.le]; field_simp [hτ.ne']
  have hsinh : τ * Real.sinh θ = Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2) := by
    rw [Real.sinh_arcosh hd_gt.le]
    have hdiv : ((d : ℝ) / τ) ^ 2 - 1 = ((d : ℝ) ^ 2 - τ ^ 2) / τ ^ 2 := by field_simp [hτ.ne']
    rw [hdiv, Real.sqrt_div (by nlinarith), Real.sqrt_sq hτ.le]
    field_simp [hτ.ne']
  rw [← hsinh, mul_assoc (2 * π)]
  congr 4
  rw [← hcosh]
  ring

/-- Watson majorant inequality at any integer degree $d \ge d_{\mathrm{Watson}}(\tau, \epsilon)$
under the sharp domain condition `1 < thetaLoArg τ ε`. -/
theorem watson_majorant_le_eps {τ ε : ℝ} {d : ℕ}
    (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) (hdom : 1 < thetaLoArg τ ε)
    (hd : watsonDegree τ ε ≤ d) :
    (2 / Real.sqrt (2 * π * Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2))) *
        (Real.exp (-(d : ℝ) * Real.arcosh ((d : ℝ) / τ) + Real.sqrt ((d : ℝ) ^ 2 - τ ^ 2)) /
          (1 - Real.exp (-Real.arcosh ((d : ℝ) / τ)))) ≤ ε := by
  have hτd : τ < (d : ℝ) := lt_of_lt_of_le (watsonDegree_gt hτ hε0 hε hdom) (by exact_mod_cast hd)
  rw [watson_tail_expr_eq_theta hτ hτd]
  set θ : ℝ := Real.arcosh ((d : ℝ) / τ)
  have hw_pos := thetaWatson_pos hτ hε0 hε hdom
  have hθ_ge : thetaWatson τ ε ≤ θ := by
    have hd_real : τ * Real.cosh (thetaWatson τ ε) ≤ (d : ℝ) := by
      calc
        τ * Real.cosh (thetaWatson τ ε) = watsonDegreeReal τ ε := (watsonDegreeReal_eq τ ε).symm
        _ ≤ (watsonDegree τ ε : ℝ) := by rw [watsonDegree_eq]; exact Nat.le_ceil _
        _ ≤ (d : ℝ) := by exact_mod_cast hd
    have hdiv : Real.cosh (thetaWatson τ ε) ≤ (d : ℝ) / τ := (le_div_iff₀ hτ).mpr (by linarith)
    rw [← Real.arcosh_cosh hw_pos.le]
    exact (Real.arcosh_le_arcosh (Real.cosh_pos _)
      (lt_of_lt_of_le (Real.cosh_pos _) hdiv)).mpr hdiv
  have hθ_pos : 0 < θ := lt_of_lt_of_le hw_pos hθ_ge
  have hsub_pos : 0 < 1 - Real.exp (-θ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsinh_pos : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ_pos
  have hlin : Real.exp (-τ * (θ * Real.cosh θ - Real.sinh θ)) ≤ Real.exp (-τ * θ ^ 3 / 3) := by
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_cosh_sub_sinh_ge hθ_pos.le
    nlinarith
  calc
    (2 / Real.sqrt (2 * π * τ * Real.sinh θ)) *
        (Real.exp (-τ * (θ * Real.cosh θ - Real.sinh θ)) / (1 - Real.exp (-θ)))
        ≤ (2 / Real.sqrt (2 * π * τ * Real.sinh θ)) *
            (Real.exp (-τ * θ ^ 3 / 3) / (1 - Real.exp (-θ))) := by gcongr
    _ ≤ ε := (watson_linearized_lt hτ hε0 hε hdom hθ_ge).le

/-- **Lemma 3 (`lem:watson_degree`) of `arXiv:2608.02734` (with sharp domain repair
`1 < thetaLoArg τ ε`)**:
For every $\tau > 0$ and $\epsilon \in (0, 1/2)$ with `1 < thetaLoArg τ ε`, any integer degree
$d \ge d_{\mathrm{Watson}}(\tau, \epsilon)$ achieves uniform Jacobi--Anger truncation error
$\mathcal{T}_\epsilon(\tau, d) \le \epsilon$. -/
theorem jacobiAngerTruncationError_le_of_watsonDegree_le {τ ε : ℝ} {d : ℕ}
    (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) (hdom : 1 < thetaLoArg τ ε)
    (hd : watsonDegree τ ε ≤ d) :
    jacobiAngerTruncationError τ d ≤ ε := by
  have hτd : τ < (d : ℝ) := lt_of_lt_of_le (watsonDegree_gt hτ hε0 hε hdom) (by exact_mod_cast hd)
  have hd1 : 1 ≤ d := le_trans (watsonDegree_pos hτ hε0 hε hdom) hd
  exact le_trans (jacobiAngerTruncationError_watson_le hτ hd1 hτd)
    (watson_majorant_le_eps hτ hε0 hε hdom hd)

/-- Exact statement of Lemma 3 (repaired) at $d = d_{\mathrm{Watson}}(\tau, \epsilon)$. -/
theorem jacobiAngerTruncationError_watsonDegree_le {τ ε : ℝ}
    (hτ : 0 < τ) (hε0 : 0 < ε) (hε : ε < 1 / 2) (hdom : 1 < thetaLoArg τ ε) :
    jacobiAngerTruncationError τ (watsonDegree τ ε) ≤ ε :=
  jacobiAngerTruncationError_le_of_watsonDegree_le hτ hε0 hε hdom le_rfl

end Papers.arxiv_2608_02734
