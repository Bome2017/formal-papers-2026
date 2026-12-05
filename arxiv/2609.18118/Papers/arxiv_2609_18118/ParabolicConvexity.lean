module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18118.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Midpoint
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Korevaar Two-Point Parabolic Maximum Principle for Strong Log-Concavity

This module proves the classical Korevaar two-point parabolic maximum principle on finite-
dimensional Euclidean spaces and applies it directly to classical solutions of the Wasserstein and
Wasserstein--Fisher--Rao (WFR) gradient-flow PDEs (`SolvesWassersteinPDE` and
`SolvesWFRGradientFlowPDE`), establishing strong log-concavity preservation without auxiliary
Feynman--Kac convergence hypotheses.

## Main declarations

- `Papers.arxiv_2609_18118.strongConvexOn_univ_of_continuous_midpoint`: continuous midpoint
  strong convexity implies global `StrongConvexOn Set.univ κ`.
- `Papers.arxiv_2609_18118.midpoint_diff_le_of_hessian_le`: two-point midpoint remainder upper
  bound from a global Hessian upper bound `hessianPotential V x v v ≤ L * ‖v‖ ^ 2`.
- `Papers.arxiv_2609_18118.StrongLogConcaveSmoothPotential.exists_grad_linear_bound` and
  `Papers.arxiv_2609_18118.StrongLogConcaveSmoothPotential.exists_quad_abs_bound`: global linear
  gradient growth and two-sided quadratic potential growth for `StrongLogConcaveSmoothPotential`.
- `Papers.arxiv_2609_18118.korevaar_parabolic_strongConvexOn`: general Korevaar two-point
  parabolic maximum principle for `G(s, x) = -log ρ_s(x) - (1/2) V_π(x)` driven by a positive
  Riccati modulus `c(s)`.
- `Papers.arxiv_2609_18118.wassersteinPDE_strongConvexOn_of_riccati`: specialization to
  classical solutions of `SolvesWassersteinPDE`.
- `Papers.arxiv_2609_18118.wfrPDE_strongConvexOn_of_riccati` and
  `Papers.arxiv_2609_18118.wfrPDE_preserves_logConcave_uniform`: specialization to classical
  solutions of `SolvesWFRGradientFlowPDE` and PDE-native Theorem 1.

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 2 (`\label{eq:WFRpde}`, lines 161–168).
  - Section 3 (`\label{lem:Wlogconc}`, lines 265–345).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_18118

open Filter MeasureTheory ODE Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian

section MidpointAndGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A continuous function on a real inner product space satisfying the `κ`-strong midpoint
inequality is globally `κ`-strongly convex. -/
theorem strongConvexOn_univ_of_continuous_midpoint {κ : ℝ} {f : E → ℝ}
    (hcont : Continuous f)
    (hmid : ∀ x y : E,
      f ((1 / 2 : ℝ) • (x + y)) ≤
        (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y - (κ / 8) * ‖x - y‖ ^ 2) :
    StrongConvexOn Set.univ κ f := by
  refine strongConvexOn_univ_iff_convexOn_sub_norm_sq.mpr ?_
  have hg_cont : Continuous (fun x ↦ f x - (κ / 2) * ‖x‖ ^ 2) :=
    hcont.sub (continuous_const.mul (continuous_norm.pow 2))
  refine TauCeti.convexOn_of_midpoint convex_univ hg_cont.continuousOn.upperSemicontinuousOn
    fun x _ y _ ↦ ?_
  have hnorm : ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_add_sq_real x y, norm_sub_sq_real x y]
    ring
  rw [midpoint_eq_smul_add, invOf_eq_inv, ← one_div, hnorm]
  linarith [hmid x y]

/-- Midpoint upper remainder bound for a $C^2$ potential whose Hessian satisfies
$\nabla^2 V(x)[v, v] \le L \|v\|^2$. -/
theorem midpoint_diff_le_of_hessian_le {V : E → ℝ} {L : ℝ}
    (hc2 : ContDiff ℝ 2 V) (hupper : ∀ x v : E, hessianPotential V x v v ≤ L * ‖v‖ ^ 2)
    (x y : E) :
    (1 / 2 : ℝ) * V x + (1 / 2 : ℝ) * V y - V ((1 / 2 : ℝ) • (x + y)) ≤
      (L / 8) * ‖x - y‖ ^ 2 := by
  let z : E := (1 / 2 : ℝ) • (x + y)
  let v : E := (1 / 2 : ℝ) • (x - y)
  let γ : ℝ → E := fun s ↦ z + s • v
  let ψ : ℝ → ℝ := fun s ↦ (L / 2) * ‖v‖ ^ 2 * s ^ 2 - V (γ s)
  let ψ' : ℝ → ℝ := fun s ↦ L * ‖v‖ ^ 2 * s - fderiv ℝ V (γ s) v
  let ψ'' : ℝ → ℝ := fun s ↦ L * ‖v‖ ^ 2 - hessianPotential V (γ s) v v
  have hγ (s : ℝ) : HasDerivAt γ v s :=
    (((hasDerivAt_id s).smul_const v).const_add z).congr_deriv (one_smul ℝ v)
  have hV1 : Differentiable ℝ V := hc2.differentiable (by norm_num)
  have hV2 : Differentiable ℝ (fderiv ℝ V) :=
    (hc2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hψ_deriv (s : ℝ) : HasDerivAt ψ (ψ' s) s := by
    have hq : HasDerivAt (fun r : ℝ ↦ (L / 2) * ‖v‖ ^ 2 * r ^ 2) (L * ‖v‖ ^ 2 * s) s := by
      refine (((hasDerivAt_id s).pow 2).const_mul ((L / 2) * ‖v‖ ^ 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]
      ring
    exact hq.sub ((hV1 (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s))
  have hψ'_deriv (s : ℝ) : HasDerivAt ψ' (ψ'' s) s := by
    have hq : HasDerivAt (fun r : ℝ ↦ L * ‖v‖ ^ 2 * r) (L * ‖v‖ ^ 2) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (L * ‖v‖ ^ 2)
    have hfd : HasDerivAt (fun r : ℝ ↦ fderiv ℝ V (γ r) v) (hessianPotential V (γ s) v v) s := by
      rw [hessianPotential_def]
      exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s
        ((hV2 (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s))
    exact hq.sub hfd
  have hψ_conv : ConvexOn ℝ Set.univ ψ :=
    convexOn_of_hasDerivWithinAt2_nonneg (f' := ψ') (f'' := ψ'') convex_univ
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).hasDerivWithinAt)
      (fun s _ ↦ (hψ'_deriv s).hasDerivWithinAt)
      fun s _ ↦ sub_nonneg.mpr (hupper (γ s) v)
  have hcv := hψ_conv.2 (mem_univ (1 : ℝ)) (mem_univ (-1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hγ0 : γ 0 = z := by simp only [γ, zero_smul, add_zero]
  have hγ1 : γ 1 = x := by
    dsimp only [γ, z, v]
    rw [one_smul, ← smul_add, show x + y + (x - y) = (2 : ℝ) • x by module, smul_smul]
    norm_num
  have hγm1 : γ (-1) = y := by
    dsimp only [γ, z, v]
    rw [neg_smul, one_smul, ← sub_eq_add_neg, ← smul_sub,
      show x + y - (x - y) = (2 : ℝ) • y by module, smul_smul]
    norm_num
  have hv_sq : ‖v‖ ^ 2 = (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  simp only [smul_eq_mul] at hcv
  rw [show (1 / 2 : ℝ) * (1 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) = 0 by ring] at hcv
  dsimp only [ψ] at hcv; rw [hγ0, hγ1, hγm1, hv_sq] at hcv; linarith

private lemma hessianPotential_ge_of_strongConvexOn {V : E → ℝ} {α : ℝ}
    (hc2 : ContDiff ℝ 2 V) (hsc : StrongConvexOn Set.univ α V) (x v : E) :
    α * ‖v‖ ^ 2 ≤ hessianPotential V x v v := by
  by_contra hlt
  push Not at hlt
  let φ : E → ℝ := fun y ↦ V y - (α / 2) * ‖y‖ ^ 2
  have hφ_conv : ConvexOn ℝ Set.univ φ := strongConvexOn_univ_iff_convexOn_sub_norm_sq.mp hsc
  let γ : ℝ → E := fun s ↦ x + s • v
  let g : ℝ → ℝ := fun s ↦ φ (γ s)
  let g' : ℝ → ℝ := fun s ↦ fderiv ℝ V (γ s) v - α * (⟪x, v⟫_ℝ + ‖v‖ ^ 2 * s)
  let g'' : ℝ → ℝ := fun s ↦ hessianPotential V (γ s) v v - α * ‖v‖ ^ 2
  have hγ (s : ℝ) : HasDerivAt γ v s :=
    (((hasDerivAt_id s).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have hV1 : Differentiable ℝ V := hc2.differentiable (by norm_num)
  have hV2 : Differentiable ℝ (fderiv ℝ V) :=
    (hc2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hnorm_sq (s : ℝ) : ‖γ s‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * s + ‖v‖ ^ 2 * s ^ 2 := by
    dsimp only [γ]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hg_deriv (s : ℝ) : HasDerivAt g (g' s) s := by
    have hq : HasDerivAt (fun r ↦ (α / 2) * ‖γ r‖ ^ 2) (α * (⟪x, v⟫_ℝ + ‖v‖ ^ 2 * s)) s := by
      rw [show (fun r ↦ (α / 2) * ‖γ r‖ ^ 2) =
          fun r ↦ (α / 2) * (‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * r + ‖v‖ ^ 2 * r ^ 2) from
        funext fun r ↦ by rw [hnorm_sq r]]
      exact ((((hasDerivAt_id s).const_mul (2 * ⟪x, v⟫_ℝ)).const_add (‖x‖ ^ 2)).add
        (((hasDerivAt_id s).pow 2).const_mul (‖v‖ ^ 2)) |>.const_mul (α / 2)).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring)
    exact ((hV1 (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)).sub hq
  have hg'_deriv (s : ℝ) : HasDerivAt g' (g'' s) s := by
    have h1 : HasDerivAt (fun r ↦ fderiv ℝ V (γ r) v) (hessianPotential V (γ s) v v) s := by
      rw [hessianPotential_def]
      exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s
        ((hV2 (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s))
    have h2 : HasDerivAt (fun r ↦ α * (⟪x, v⟫_ℝ + ‖v‖ ^ 2 * r)) (α * ‖v‖ ^ 2) s := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id s).const_mul (‖v‖ ^ 2)).const_add ⟪x, v⟫_ℝ).const_mul α
    exact h1.sub h2
  have hg''_cont : Continuous g'' := by
    have hd2 : Continuous (fderiv ℝ (fderiv ℝ V)) :=
      ((hc2.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.comp (hd2.comp hγc))).sub
      continuous_const
  let ε : ℝ := -(g'' 0) / 2
  have hg''0 : g'' 0 < 0 := by
    dsimp only [g'', γ]; rw [zero_smul, add_zero]; linarith
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg''_cont.continuousAt (x := 0)) ε hε
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ_pos
  have hg''_le : ∀ s ∈ Set.Icc (-r) r, g'' s ≤ -ε := fun s hs ↦ by
    have h_abs : |s| ≤ r := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdist : dist s 0 < δ := by rw [Real.dist_eq, sub_zero]; dsimp only [r] at h_abs; linarith
    have hclose := hδ hdist
    rw [Real.dist_eq] at hclose
    dsimp only [ε] at *; linarith [(abs_lt.mp hclose).2]
  let ψ : ℝ → ℝ := fun s ↦ g s + (ε / 2) * s ^ 2
  let ψ' : ℝ → ℝ := fun s ↦ g' s + ε * s
  let ψ'' : ℝ → ℝ := fun s ↦ g'' s + ε
  have hψ_deriv (s : ℝ) : HasDerivAt ψ (ψ' s) s := by
    have hq : HasDerivAt (fun u : ℝ ↦ (ε / 2) * u ^ 2) (ε * s) s := by
      refine (((hasDerivAt_id s).pow 2).const_mul (ε / 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring
    exact (hg_deriv s).add hq
  have hψ'_deriv (s : ℝ) : HasDerivAt ψ' (ψ'' s) s :=
    (hg'_deriv s).add (by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul ε)
  have hψ_conc : ConcaveOn ℝ (Set.Icc (-r) r) ψ :=
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := ψ') (f'' := ψ'') (convex_Icc (-r) r)
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).hasDerivWithinAt)
      (fun s _ ↦ (hψ'_deriv s).hasDerivWithinAt)
      fun s hs ↦ by dsimp only [ψ'']; linarith [hg''_le s (interior_subset hs)]
  have hcc := hψ_conc.2 (⟨by linarith, le_rfl⟩ : r ∈ Set.Icc (-r) r)
    (⟨le_rfl, by linarith⟩ : -r ∈ Set.Icc (-r) r)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcv := hφ_conv.2 (mem_univ (γ r)) (mem_univ (γ (-r)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_g : (1 / 2 : ℝ) • γ r + (1 / 2 : ℝ) • γ (-r) = γ 0 := by dsimp only [γ]; module
  simp only [smul_eq_mul] at hcc hcv; rw [hmid_g] at hcv
  rw [show (1 / 2 : ℝ) * r + (1 / 2 : ℝ) * (-r) = 0 by ring] at hcc
  dsimp only [ψ, g] at hcc; ring_nf at hcc
  have hpos_r : 0 < (ε / 2) * r ^ 2 := by positivity
  linarith

private lemma opNorm_hessianPotential_le_of_bounds {V : E → ℝ} {α L : ℝ}
    (hα : 0 < α) (hαL : α ≤ L) (hc2 : ContDiff ℝ 2 V) (hsc : StrongConvexOn Set.univ α V)
    (hupper : ∀ x v : E, hessianPotential V x v v ≤ L * ‖v‖ ^ 2) (p : E) :
    ‖hessianPotential V p‖ ≤ L := by
  have hL_nn : 0 ≤ L := hα.le.trans hαL
  have hsym : ∀ u v : E, hessianPotential V p u v = hessianPotential V p v u :=
    ((hc2.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)).eq
  have hdiag_nn (w : E) : 0 ≤ hessianPotential V p w w :=
    (mul_nonneg hα.le (sq_nonneg ‖w‖)).trans (hessianPotential_ge_of_strongConvexOn hc2 hsc p w)
  have hpol (a b : E) : 4 * hessianPotential V p a b =
      hessianPotential V p (a + b) (a + b) - hessianPotential V p (a - b) (a - b) := by
    have h1 : hessianPotential V p (a + b) (a + b) =
        hessianPotential V p a a + 2 * hessianPotential V p a b + hessianPotential V p b b := by
      simp only [map_add, add_apply, hsym b a]; ring
    have h2 : hessianPotential V p (a - b) (a - b) =
        hessianPotential V p a a - 2 * hessianPotential V p a b + hessianPotential V p b b := by
      simp only [map_sub, sub_apply, hsym b a]; ring
    linarith
  have hunit {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : hessianPotential V p a b ≤ L := by
    have hnorm : ‖a + b‖ ^ 2 ≤ 4 := by
      have htri : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans (by linarith)
      nlinarith [norm_nonneg (a + b)]
    nlinarith [hpol a b, hupper p (a + b), hdiag_nn (a - b)]
  have hbilin (u v : E) : |hessianPotential V p u v| ≤ L * ‖u‖ * ‖v‖ := by
    by_cases hu : u = 0
    · simp [hu]
    · by_cases hv : v = 0
      · simp [hv]
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let a : E := ‖u‖⁻¹ • u
        let b : E := ‖v‖⁻¹ • v
        have ha : ‖a‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne']
        have hb : ‖b‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
        have hmb : ‖-b‖ = 1 := by simpa only [norm_neg] using hb
        have habs : |hessianPotential V p a b| ≤ L := abs_le.mpr ⟨by
          have hneg := hunit ha hmb; rw [map_neg] at hneg; linarith, hunit ha hb⟩
        have hscale : hessianPotential V p u v = ‖u‖ * ‖v‖ * hessianPotential V p a b := by
          dsimp only [a, b]
          simp only [map_smul, smul_apply, smul_eq_mul]
          rw [show ‖u‖ * ‖v‖ * (‖v‖⁻¹ * (‖u‖⁻¹ * hessianPotential V p u v)) =
              (‖u‖ * ‖u‖⁻¹) * (‖v‖ * ‖v‖⁻¹) * hessianPotential V p u v by ring,
            mul_inv_cancel₀ hnu.ne', mul_inv_cancel₀ hnv.ne', one_mul, one_mul]
        rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hnu.le hnv.le)]
        exact (mul_le_mul_of_nonneg_left habs (mul_nonneg hnu.le hnv.le)).trans_eq (by ring)
  refine ContinuousLinearMap.opNorm_le_bound _ hL_nn fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL_nn (norm_nonneg u)) fun v ↦ ?_
  simpa only [Real.norm_eq_abs] using hbilin u v

/-- Global linear gradient growth bound `‖∇ V x‖ ≤ C * (1 + ‖x‖)` for any `C²`
`α`-strongly convex and `L`-smooth potential (`StrongLogConcaveSmoothPotential`). -/
theorem StrongLogConcaveSmoothPotential.exists_grad_linear_bound [CompleteSpace E]
    {V : E → ℝ} {α L : ℝ} (hV : StrongLogConcaveSmoothPotential V α L) :
    ∃ C : ℝ, ∀ x : E, ‖∇ V x‖ ≤ C * (1 + ‖x‖) := by
  obtain ⟨hα, hαL, hc2, hsc, hupper⟩ := hV
  have hL_nn : 0 ≤ L := hα.le.trans hαL
  have hop := opNorm_hessianPotential_le_of_bounds hα hαL hc2 hsc hupper
  have hV2 : Differentiable ℝ (fderiv ℝ V) :=
    (hc2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  let L_dual : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_fd (p : E) : HasFDerivAt (∇ V) (L_dual.comp (hessianPotential V p)) p := by
    rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
    exact L_dual.hasFDerivAt.comp p (hV2 p).hasFDerivAt
  have hgrad_norm (p : E) : ‖fderiv ℝ (∇ V) p‖ ≤ L := by
    rw [(hgrad_fd p).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hL_nn fun v ↦ ?_
    change ‖(InnerProductSpace.toDual ℝ E).symm (hessianPotential V p v)‖ ≤ L * ‖v‖
    rw [LinearIsometryEquiv.norm_map]
    exact (hessianPotential V p).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (hop p) (norm_nonneg v))
  refine ⟨‖∇ V 0‖ + L, fun x ↦ ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ ↦ (hgrad_fd p).differentiableAt) (fun p _ ↦ hgrad_norm p)
    (mem_univ (0 : E)) (mem_univ x)
  rw [sub_zero] at hmvt
  have htri : ‖∇ V x‖ ≤ ‖∇ V 0‖ + ‖∇ V x - ∇ V 0‖ := by
    simpa only [add_sub_cancel] using norm_add_le (∇ V 0) (∇ V x - ∇ V 0)
  nlinarith [norm_nonneg x, norm_nonneg (∇ V 0)]

/-- Two-sided quadratic growth bound `|V x| ≤ C * (1 + ‖x‖ ^ 2)` for any `C²`
`α`-strongly convex and `L`-smooth potential on a finite-dimensional inner product space. -/
theorem StrongLogConcaveSmoothPotential.exists_quad_abs_bound [FiniteDimensional ℝ E]
    {V : E → ℝ} {α L : ℝ} (hV : StrongLogConcaveSmoothPotential V α L) :
    ∃ C : ℝ, ∀ x : E, |V x| ≤ C * (1 + ‖x‖ ^ 2) := by
  obtain ⟨C₁, hC₁⟩ := hV.exists_quad_upper_bound
  obtain ⟨x₀, hx₀, _⟩ := hV.2.2.2.1.existsUnique_isMinOn_univ hV.1
  refine ⟨max C₁ 0 + |V x₀|, fun x ↦ ?_⟩
  have hlow : V x₀ ≤ V x := by
    have hl := hV.2.2.2.1.le_of_isMinOn_univ hx₀ x
    have hnn : 0 ≤ (α / 2) * ‖x - x₀‖ ^ 2 := mul_nonneg (half_pos hV.1).le (sq_nonneg _)
    linarith
  have hup : V x ≤ (max C₁ 0 + |V x₀|) * (1 + ‖x‖ ^ 2) := by
    have h1 : C₁ * (1 + ‖x‖ ^ 2) ≤ max C₁ 0 * (1 + ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h2 : 0 ≤ |V x₀| * (1 + ‖x‖ ^ 2) := by positivity
    linarith [hC₁ x]
  have hlow2 : -((max C₁ 0 + |V x₀|) * (1 + ‖x‖ ^ 2)) ≤ V x := by
    have h1 : 0 ≤ max C₁ 0 * (1 + ‖x‖ ^ 2) := by positivity
    have h2 : 0 ≤ |V x₀| * ‖x‖ ^ 2 := by positivity
    linarith [neg_abs_le (V x₀)]
  exact abs_le.mpr ⟨hlow2, hup⟩

end MidpointAndGrowth

section KorevaarMaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positivity of `logConcavePartition W` for any $C^2$ potential with integrable $e^{-W}$. -/
theorem logConcavePartition_pos_of_contDiff_integrable {W : E → ℝ}
    (hc2 : ContDiff ℝ 2 W) (hint : Integrable (fun x : E ↦ Real.exp (-W x)) volume) :
    0 < logConcavePartition W := by
  rw [logConcavePartition_def]
  exact integral_pos_of_integrable_nonneg_ne_zero (Real.continuous_exp.comp hc2.continuous.neg)
    hint (fun _ ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'

/-- Positivity and log-partition decomposition of `logConcaveDensity W` when $0 < Z_W$. -/
theorem logConcaveDensity_pos_of_pos_partition {W : E → ℝ}
    (hZ : 0 < logConcavePartition W) (x : E) :
    0 < logConcaveDensity W x ∧
      -Real.log (logConcaveDensity W x) = Real.log (logConcavePartition W) + W x := by
  refine ⟨by rw [logConcaveDensity_apply]; exact mul_pos (inv_pos.mpr hZ) (Real.exp_pos _), ?_⟩
  rw [logConcaveDensity_apply, Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp]
  ring

private lemma parabolic_G_properties
    {V_π : E → ℝ} {V : ℝ → E → ℝ} {c : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hV_π_c2 : ContDiff ℝ 2 V_π)
    (hV_π_grad : ∃ K_π : ℝ, ∀ x : E, ‖∇ V_π x‖ ≤ K_π * (1 + ‖x‖))
    (hc_cont : ContinuousOn c (Set.Icc 0 t))
    (h_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (V s))
    (h_int : ∀ s ∈ Set.Icc 0 t, Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (hG_tcont : ∀ x : E, ContinuousOn (fun s : ℝ ↦
      -Real.log (logConcaveDensity (V s) x) - (1 / 2 : ℝ) * V_π x) (Set.Icc 0 t)) :
    let G : ℝ → E → ℝ := fun u y ↦ -Real.log (logConcaveDensity (V u) y) - (1 / 2 : ℝ) * V_π y
    let Φ : ℝ → E → E → ℝ := fun u x y ↦
      (1 / 2 : ℝ) * G u x + (1 / 2 : ℝ) * G u y - G u ((1 / 2 : ℝ) • (x + y)) -
        (c u / 8) * ‖x - y‖ ^ 2
    (∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (G s)) ∧
    (∃ K_G : ℝ, 0 ≤ K_G ∧
      (∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (G s) x‖ ≤ K_G * (1 + ‖x‖)) ∧
      (∀ s ∈ Set.Icc 0 t, ∀ x x' : E,
        |G s x' - G s x| ≤ K_G * (1 + max ‖x‖ ‖x'‖) * ‖x' - x‖)) ∧
    ContinuousOn (fun p : ℝ × E × E ↦ Φ p.1 p.2.1 p.2.2) (Set.Icc 0 t ×ˢ Set.univ) ∧
    (∃ C_Φ : ℝ, 0 ≤ C_Φ ∧
      ∀ s ∈ Set.Icc 0 t, ∀ x y : E, |Φ s x y| ≤ C_Φ * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
  intro G Φ
  have hG_eq : ∀ s ∈ Set.Icc 0 t, ∀ y : E,
      G s y = Real.log (logConcavePartition (V s)) + V s y - (1 / 2 : ℝ) * V_π y := fun s hs y ↦ by
    have hZ := logConcavePartition_pos_of_contDiff_integrable (h_c2 s hs) (h_int s hs)
    have hlog := (logConcaveDensity_pos_of_pos_partition hZ y).2
    dsimp only [G]; linarith
  have hG_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (G s) := fun s hs ↦ by
    rw [show G s = fun y ↦ Real.log (logConcavePartition (V s)) + V s y - (1 / 2 : ℝ) * V_π y
      from funext (hG_eq s hs)]
    exact (contDiff_const.add (h_c2 s hs)).sub (contDiff_const.mul hV_π_c2)
  have hG_grad_eq : ∀ s ∈ Set.Icc 0 t, ∀ y : E,
      ∇ (G s) y = ∇ (V s) y - (1 / 2 : ℝ) • ∇ V_π y := fun s hs y ↦ by
    have heq : G s = fun z : E ↦
        (V s - (1 / 2 : ℝ) • V_π) z + Real.log (logConcavePartition (V s)) := by
      ext z; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hG_eq s hs z]; ring
    have hsm : DifferentiableAt ℝ ((1 / 2 : ℝ) • V_π) y :=
      (hV_π_c2.const_smul (1 / 2 : ℝ)).differentiable (by norm_num) y
    rw [heq, TauCeti.gradient_add_const, TauCeti.gradient_sub
      ((h_c2 s hs).differentiable (by norm_num) y) hsm,
      TauCeti.gradient_const_smul, conj_trivial]
  obtain ⟨K_π, hK_π⟩ := hV_π_grad
  obtain ⟨K, hK⟩ := h_grad
  let K_G : ℝ := max K 0 + (1 / 2 : ℝ) * max K_π 0
  have hK_G_nn : 0 ≤ K_G := by positivity
  have hG_grad_bd : ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (G s) x‖ ≤ K_G * (1 + ‖x‖) := by
    intro s hs x
    rw [hG_grad_eq s hs x]
    have h1 : ‖∇ (V s) x‖ ≤ max K 0 * (1 + ‖x‖) :=
      (hK s hs x).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity))
    have h2 : ‖(1 / 2 : ℝ) • ∇ V_π x‖ ≤ (1 / 2 : ℝ) * max K_π 0 * (1 + ‖x‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith [(hK_π x).trans (mul_le_mul_of_nonneg_right (le_max_left K_π 0) (by positivity))]
    exact (norm_sub_le _ _).trans (by dsimp only [K_G]; linarith)
  have hG_mvt : ∀ s ∈ Set.Icc 0 t, ∀ x x' : E,
      |G s x' - G s x| ≤ K_G * (1 + max ‖x‖ ‖x'‖) * ‖x' - x‖ := fun s hs x x' ↦ by
    let R : ℝ := max ‖x‖ ‖x'‖
    have hfd_bd : ∀ y ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ (G s) y‖ ≤ K_G * (1 + R) := by
      intro y hy
      rw [← TauCeti.norm_gradient_eq_norm_fderiv]
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact (hG_grad_bd s hs y).trans (mul_le_mul_of_nonneg_left (by linarith) hK_G_nn)
    simpa only [Real.norm_eq_abs] using
      (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ (hG_c2 s hs).differentiable (by norm_num) y) hfd_bd
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_left _ _)
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right _ _)
  have hG_jcont : ContinuousOn (Function.uncurry G) (Set.Icc 0 t ×ˢ Set.univ) := by
    rw [Metric.continuousOn_iff]
    rintro ⟨s₀, x₀⟩ ⟨hs₀, _⟩ ε hε
    let L₀ : ℝ := K_G * (2 + ‖x₀‖) + 1
    have hL₀ : 0 < L₀ := by positivity
    let δ₁ : ℝ := min 1 (ε / (2 * L₀))
    obtain ⟨δ₂, hδ₂, hs_cont⟩ :=
      Metric.continuousWithinAt_iff.mp (hG_tcont x₀ s₀ hs₀) (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min (lt_min zero_lt_one (div_pos hε (by positivity))) hδ₂,
      fun ⟨s, x⟩ ⟨hs, _⟩ hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hdx : ‖x - x₀‖ < δ₁ := by
      rw [← dist_eq_norm]; exact hdist.2.trans_le (min_le_left _ _)
    have hnorm_x : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have htri := norm_add_le (x - x₀) x₀
      rw [sub_add_cancel] at htri; linarith [hdx.le.trans (min_le_left _ _)]
    have hmvt1 : |G s x - G s x₀| < ε / 2 := by
      have hm := hG_mvt s hs x₀ x
      have hmax : 1 + max ‖x₀‖ ‖x‖ ≤ 2 + ‖x₀‖ := by
        linarith [max_le (by linarith : ‖x₀‖ ≤ ‖x₀‖ + 1) hnorm_x]
      have h1 : K_G * (1 + max ‖x₀‖ ‖x‖) * ‖x - x₀‖ ≤ L₀ * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right
          (by have := mul_le_mul_of_nonneg_left hmax hK_G_nn; dsimp only [L₀]; linarith)
          (norm_nonneg _)
      have h2 := mul_lt_mul_of_pos_left (hdx.trans_le (min_le_right _ _)) hL₀
      have h3 : L₀ * (ε / (2 * L₀)) = ε / 2 := by
        rw [show L₀ * (ε / (2 * L₀)) = (ε * L₀) / (2 * L₀) by ring,
          mul_div_mul_right ε 2 hL₀.ne']
      linarith
    have htime : |G s x₀ - G s₀ x₀| < ε / 2 := by
      simpa only [Real.dist_eq] using hs_cont hs (hdist.1.trans_le (min_le_right _ _))
    rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair]
    have htri : |G s x - G s₀ x₀| ≤ |G s x - G s x₀| + |G s x₀ - G s₀ x₀| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (G s x - G s x₀) (G s x₀ - G s₀ x₀)
    linarith
  have hΦ_cont : ContinuousOn (fun p : ℝ × E × E ↦ Φ p.1 p.2.1 p.2.2)
      (Set.Icc 0 t ×ˢ Set.univ) :=
    (((continuousOn_const.mul (hG_jcont.comp'
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (fun (p : ℝ × E × E) (hp : p ∈ Set.Icc 0 t ×ˢ Set.univ) ↦ ⟨hp.1, mem_univ _⟩))).add
      (continuousOn_const.mul (hG_jcont.comp'
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun (p : ℝ × E × E) (hp : p ∈ Set.Icc 0 t ×ˢ Set.univ) ↦ ⟨hp.1, mem_univ _⟩)))).sub
      (hG_jcont.comp' (continuous_fst.prodMk (continuous_const.smul
      ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)))).continuousOn
      (fun (p : ℝ × E × E) (hp : p ∈ Set.Icc 0 t ×ˢ Set.univ) ↦ ⟨hp.1, mem_univ _⟩))).sub
      (((hc_cont.comp' continuous_fst.continuousOn
      (fun (p : ℝ × E × E) (hp : p ∈ Set.Icc 0 t ×ˢ Set.univ) ↦ hp.1)).div_const 8).mul
      (((continuous_fst.comp continuous_snd).sub
      (continuous_snd.comp continuous_snd)).norm.pow 2).continuousOn)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG_tcont 0)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (G 0 0)).trans (hM₀ 0 ⟨le_rfl, ht.le⟩)
  obtain ⟨M_c, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  have hMc_nn : 0 ≤ M_c := (norm_nonneg (c 0)).trans (hMc 0 ⟨le_rfl, ht.le⟩)
  let B_G : ℝ := M₀ + 2 * K_G
  have hB_G_nn : 0 ≤ B_G := by positivity
  have hG_quad : ∀ s ∈ Set.Icc 0 t, ∀ x : E, |G s x| ≤ B_G * (1 + ‖x‖ ^ 2) := fun s hs x ↦ by
    have hmvt := hG_mvt s hs 0 x
    rw [norm_zero, sub_zero, max_eq_right (norm_nonneg x)] at hmvt
    have hmvt2 : |G s x - G s 0| ≤ K_G * (1 + 2 * ‖x‖ ^ 2) := by
      have hp : 0 ≤ (‖x‖ - 1) ^ 2 + ‖x‖ ^ 2 + 1 := by positivity
      have hx_le : K_G * (1 + ‖x‖) * ‖x‖ ≤ K_G * (1 + 2 * ‖x‖ ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith [show 2 * (1 + 2 * ‖x‖ ^ 2 -
          (1 + ‖x‖) * ‖x‖) = (‖x‖ - 1) ^ 2 + ‖x‖ ^ 2 + 1 by ring]) hK_G_nn
      exact hmvt.trans hx_le
    have h0 : |G s 0| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ s hs
    have htri : |G s x| ≤ |G s x - G s 0| + |G s 0| := by
      simpa only [sub_add_cancel] using abs_add_le (G s x - G s 0) (G s 0)
    dsimp only [B_G]; nlinarith [sq_nonneg ‖x‖]
  let C_Φ : ℝ := 2 * B_G + M_c / 4
  have hC_Φ_nn : 0 ≤ C_Φ := by positivity
  have hΦ_quad : ∀ s ∈ Set.Icc 0 t, ∀ x y : E,
      |Φ s x y| ≤ C_Φ * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := fun s hs x y ↦ by
    let z : E := (1 / 2 : ℝ) • (x + y)
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hz_sq : ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      dsimp only [z]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      linarith [sq_nonneg ‖x - y‖, sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    have hxy_sq : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by linarith [sq_nonneg ‖x + y‖]
    have hx : |G s x| ≤ B_G * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := (hG_quad s hs x).trans
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖y‖]) hB_G_nn)
    have hy : |G s y| ≤ B_G * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := (hG_quad s hs y).trans
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖x‖]) hB_G_nn)
    have hz : |G s z| ≤ B_G * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := (hG_quad s hs z).trans
      (mul_le_mul_of_nonneg_left (by linarith) hB_G_nn)
    have hc : |c s| ≤ M_c := by simpa only [Real.norm_eq_abs] using hMc s hs
    have h_tri1 : |Φ s x y| ≤
        |(1 / 2 : ℝ) * G s x + (1 / 2 : ℝ) * G s y - G s z| + |(c s / 8) * ‖x - y‖ ^ 2| :=
      abs_sub _ _
    have h_tri2 : |(1 / 2 : ℝ) * G s x + (1 / 2 : ℝ) * G s y - G s z| ≤
        |(1 / 2 : ℝ) * G s x| + |(1 / 2 : ℝ) * G s y| + |G s z| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul (c s / 8), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_nonneg (sq_nonneg ‖x - y‖)] at h_tri1
    rw [abs_mul (1 / 2 : ℝ), abs_mul (1 / 2 : ℝ),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at h_tri2
    have h1 : (1 / 2 : ℝ) * |G s x| + (1 / 2 : ℝ) * |G s y| + |G s z| ≤
        2 * B_G * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by linarith
    have h2 : (|c s| / 8) * ‖x - y‖ ^ 2 ≤ (M_c / 4) * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have hcs1 : |c s| / 8 * ‖x - y‖ ^ 2 ≤ (M_c / 8) * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
        mul_le_mul (div_le_div_of_nonneg_right hc (by positivity)) hxy_sq (sq_nonneg _)
          (by positivity)
      nlinarith
    dsimp only [C_Φ]
    linarith [show (2 * B_G + M_c / 4) * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) =
      2 * B_G * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) + (M_c / 4) * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) by ring]
  exact ⟨hG_c2, ⟨K_G, hK_G_nn, hG_grad_bd, hG_mvt⟩, hΦ_cont, ⟨C_Φ, hC_Φ_nn, hΦ_quad⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma parabolic_barrier_outside_ball
    {Φ : ℝ → E → E → ℝ} {A C_Φ ε t : ℝ} (hA : 0 ≤ A) (hC_Φ : 0 ≤ C_Φ) (hε : 0 < ε)
    (hΦ_quad : ∀ s ∈ Set.Icc 0 t, ∀ x y : E, |Φ s x y| ≤ C_Φ * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    let R : ℝ := max 1 ((2 / ε) * (1 + C_Φ + 2 * C_Φ ^ 2 / ε))
    0 < R ∧ ∀ s ∈ Set.Icc 0 t, ∀ p : E × E,
      p ∉ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R →
      1 ≤ Φ s p.1 p.2 + ε * Real.exp (A * s) * (1 + ‖p.1‖ ^ 4 + ‖p.2‖ ^ 4) := by
  intro R
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  refine ⟨lt_of_lt_of_le zero_lt_one hR_ge1, fun s hs ⟨x, y⟩ hp ↦ ?_⟩
  let u : ℝ := max ‖x‖ ‖y‖
  have hRu : R < u := by
    rw [Set.mem_prod, Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right,
      dist_zero_right, not_and_or, not_le, not_le] at hp
    exact hp.elim (fun h ↦ h.trans_le (le_max_left _ _)) (fun h ↦ h.trans_le (le_max_right _ _))
  have hu1 : 1 ≤ u := hR_ge1.trans hRu.le
  have hu4_ge_u : u ≤ u ^ 4 := by have : 1 ≤ u ^ 3 := one_le_pow₀ hu1; nlinarith
  have hbound : 1 + C_Φ + 2 * C_Φ ^ 2 / ε ≤ (ε / 2) * u ^ 4 := by
    have hmul : (ε / 2) * ((2 / ε) * (1 + C_Φ + 2 * C_Φ ^ 2 / ε)) ≤ (ε / 2) * u :=
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hRu.le) (by positivity)
    have hsimp : (ε / 2) * ((2 / ε) * (1 + C_Φ + 2 * C_Φ ^ 2 / ε)) =
        1 + C_Φ + 2 * C_Φ ^ 2 / ε := by
      have := hε.ne'; field_simp
    nlinarith
  have hyoung : 2 * C_Φ * u ^ 2 ≤ (ε / 2) * u ^ 4 + 2 * C_Φ ^ 2 / ε := by
    have hsq : 0 ≤ (ε / 2) * (u ^ 2 - 2 * C_Φ / ε) ^ 2 := by positivity
    have heq : (ε / 2) * (u ^ 2 - 2 * C_Φ / ε) ^ 2 =
        (ε / 2) * u ^ 4 - 2 * C_Φ * u ^ 2 + 2 * C_Φ ^ 2 / ε := by
      have := hε.ne'; field_simp; ring
    linarith
  have hx2y2 : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 2 * u ^ 2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg x) (le_max_left ‖x‖ ‖y‖) 2,
      pow_le_pow_left₀ (norm_nonneg y) (le_max_right ‖x‖ ‖y‖) 2]
  have hu4 : u ^ 4 ≤ ‖x‖ ^ 4 + ‖y‖ ^ 4 := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · rw [show u = ‖y‖ from max_eq_right hxy]; linarith [pow_nonneg (norm_nonneg x) 4]
    · rw [show u = ‖x‖ from max_eq_left hyx]; linarith [pow_nonneg (norm_nonneg y) 4]
  have hΦ_low : -(C_Φ + (ε / 2) * u ^ 4 + 2 * C_Φ ^ 2 / ε) ≤ Φ s x y := by
    linarith [neg_le_of_abs_le (hΦ_quad s hs x y),
      mul_le_mul_of_nonneg_left (by linarith : 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 1 + 2 * u ^ 2) hC_Φ]
  have hexp_ge : 1 ≤ Real.exp (A * s) := Real.one_le_exp (mul_nonneg hA hs.1)
  have hbar : ε * (1 + u ^ 4) ≤ ε * Real.exp (A * s) * (1 + ‖x‖ ^ 4 + ‖y‖ ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 + u ^ 4 ≤ 1 + ‖x‖ ^ 4 + ‖y‖ ^ 4) hε.le
    have h2 : ε ≤ ε * Real.exp (A * s) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_ge hε.le
    have hnn : 0 ≤ 1 + ‖x‖ ^ 4 + ‖y‖ ^ 4 := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hnn)
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma parabolic_first_order_optimality
    {G₀ : E → ℝ} (hG₀ : ContDiff ℝ 2 G₀) {c₀ η : ℝ} {x₀ y₀ : E}
    (hmin_x : IsMinOn (fun x : E ↦
      (1 / 2 : ℝ) * G₀ x + (1 / 2 : ℝ) * G₀ y₀ - G₀ ((1 / 2 : ℝ) • (x + y₀)) -
        (c₀ / 8) * ‖x - y₀‖ ^ 2 + η * (1 + ‖x‖ ^ 4 + ‖y₀‖ ^ 4)) Set.univ x₀)
    (hmin_y : IsMinOn (fun y : E ↦
      (1 / 2 : ℝ) * G₀ x₀ + (1 / 2 : ℝ) * G₀ y - G₀ ((1 / 2 : ℝ) • (x₀ + y)) -
        (c₀ / 8) * ‖x₀ - y‖ ^ 2 + η * (1 + ‖x₀‖ ^ 4 + ‖y‖ ^ 4)) Set.univ y₀) :
    let z₀ : E := (1 / 2 : ℝ) • (x₀ + y₀)
    ∇ G₀ x₀ = ∇ G₀ z₀ + (c₀ / 2) • (x₀ - y₀) - (8 * η * ‖x₀‖ ^ 2) • x₀ ∧
    ∇ G₀ y₀ = ∇ G₀ z₀ - (c₀ / 2) • (x₀ - y₀) - (8 * η * ‖y₀‖ ^ 2) • y₀ := by
  intro z₀
  have hG1 : Differentiable ℝ G₀ := hG₀.differentiable (by norm_num)
  have h_pow4 (a : E) :
      HasFDerivAt (fun w : E ↦ ‖w‖ ^ 4) ((4 * ‖a‖ ^ 2) • innerSL ℝ a) a := by
    have hs : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ‖a‖ ^ 2) (‖a‖ ^ 2) :=
      (hasDerivAt_pow 2 (‖a‖ ^ 2)).congr_deriv (by simp)
    refine ((hs.comp_hasFDerivAt a (hasStrictFDerivAt_norm_sq a).hasFDerivAt).congr_fderiv ?_)
      |>.congr_of_eventuallyEq (.of_forall fun w ↦ by dsimp only [Function.comp_def]; ring)
    ext w; simp only [smul_apply, two_smul, add_apply, smul_eq_mul]; ring
  have h_toDual_symm (v : E) :
      (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ v) = v := by
    apply (InnerProductSpace.toDual ℝ E).injective; ext w; simp
  have h_dual_fderiv (a : E) :
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ G₀ a) = ∇ G₀ a := rfl
  have hx_fd :
      HasFDerivAt (fun x : E ↦
        (1 / 2 : ℝ) * G₀ x + (1 / 2 : ℝ) * G₀ y₀ - G₀ ((1 / 2 : ℝ) • (x + y₀)) -
          (c₀ / 8) * ‖x - y₀‖ ^ 2 + η * (1 + ‖x‖ ^ 4 + ‖y₀‖ ^ 4))
        ((1 / 2 : ℝ) • fderiv ℝ G₀ x₀ - (1 / 2 : ℝ) • fderiv ℝ G₀ z₀ -
          (c₀ / 4 : ℝ) • innerSL ℝ (x₀ - y₀) +
          (4 * η * ‖x₀‖ ^ 2) • innerSL ℝ x₀) x₀ := by
    have h1 := (hG1 x₀).hasFDerivAt.const_mul (1 / 2 : ℝ) |>.add_const ((1 / 2 : ℝ) * G₀ y₀)
    have h2 : HasFDerivAt (fun x : E ↦ G₀ ((1 / 2 : ℝ) • (x + y₀)))
        ((1 / 2 : ℝ) • fderiv ℝ G₀ z₀) x₀ := by
      refine ((hG1 z₀).hasFDerivAt.comp x₀
        (((hasFDerivAt_id x₀).add_const y₀).const_smul (1 / 2 : ℝ))).congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_smul]
    have h3 : HasFDerivAt (fun x : E ↦ (c₀ / 8) * ‖x - y₀‖ ^ 2)
        ((c₀ / 4 : ℝ) • innerSL ℝ (x₀ - y₀)) x₀ := by
      refine ((((hasFDerivAt_id x₀).sub_const y₀).norm_sq).const_mul (c₀ / 8)).congr_fderiv ?_
      ext w
      simp only [smul_apply, two_smul, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, id_eq, smul_eq_mul]
      ring
    have h4 : HasFDerivAt (fun x : E ↦ η * (1 + ‖x‖ ^ 4 + ‖y₀‖ ^ 4))
        ((4 * η * ‖x₀‖ ^ 2) • innerSL ℝ x₀) x₀ := by
      refine ((((h_pow4 x₀).const_add 1).add_const (‖y₀‖ ^ 4)).const_mul η).congr_fderiv ?_
      ext w; simp only [smul_apply, smul_eq_mul]; ring
    exact (((h1.sub h2).sub h3).add h4)
  have hy_fd :
      HasFDerivAt (fun y : E ↦
        (1 / 2 : ℝ) * G₀ x₀ + (1 / 2 : ℝ) * G₀ y - G₀ ((1 / 2 : ℝ) • (x₀ + y)) -
          (c₀ / 8) * ‖x₀ - y‖ ^ 2 + η * (1 + ‖x₀‖ ^ 4 + ‖y‖ ^ 4))
        ((1 / 2 : ℝ) • fderiv ℝ G₀ y₀ - (1 / 2 : ℝ) • fderiv ℝ G₀ z₀ +
          (c₀ / 4 : ℝ) • innerSL ℝ (x₀ - y₀) +
          (4 * η * ‖y₀‖ ^ 2) • innerSL ℝ y₀) y₀ := by
    have h1 := (hG1 y₀).hasFDerivAt.const_mul (1 / 2 : ℝ) |>.const_add ((1 / 2 : ℝ) * G₀ x₀)
    have h2 : HasFDerivAt (fun y : E ↦ G₀ ((1 / 2 : ℝ) • (x₀ + y)))
        ((1 / 2 : ℝ) • fderiv ℝ G₀ z₀) y₀ := by
      refine ((hG1 z₀).hasFDerivAt.comp y₀
        (((hasFDerivAt_id y₀).const_add x₀).const_smul (1 / 2 : ℝ))).congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_smul]
    have h3 : HasFDerivAt (fun y : E ↦ (c₀ / 8) * ‖x₀ - y‖ ^ 2)
        ((-(c₀ / 4 : ℝ)) • innerSL ℝ (x₀ - y₀)) y₀ := by
      refine ((((hasFDerivAt_id y₀).const_sub x₀).norm_sq).const_mul (c₀ / 8)).congr_fderiv ?_
      ext w
      simp only [smul_apply, two_smul, add_apply, ContinuousLinearMap.comp_apply,
        neg_apply, ContinuousLinearMap.id_apply, id_eq, map_neg, smul_eq_mul]
      ring
    have h4 : HasFDerivAt (fun y : E ↦ η * (1 + ‖x₀‖ ^ 4 + ‖y‖ ^ 4))
        ((4 * η * ‖y₀‖ ^ 2) • innerSL ℝ y₀) y₀ := by
      refine (((h_pow4 y₀).const_add (1 + ‖x₀‖ ^ 4)).const_mul η).congr_fderiv ?_
      ext w; simp only [smul_apply, smul_eq_mul]; ring
    refine (((h1.sub h2).sub h3).add h4).congr_fderiv ?_
    ext w; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have hx0 := (hmin_x.isLocalMin univ_mem).fderiv_eq_zero
  have hy0 := (hmin_y.isLocalMin univ_mem).fderiv_eq_zero
  rw [hx_fd.fderiv] at hx0; rw [hy_fd.fderiv] at hy0
  have hdx := congrArg (InnerProductSpace.toDual ℝ E).symm hx0
  have hdy := congrArg (InnerProductSpace.toDual ℝ E).symm hy0
  simp only [map_add, map_sub, map_smul, map_zero, h_toDual_symm, h_dual_fderiv] at hdx hdy
  refine ⟨?_, ?_⟩
  · have h2 := congrArg ((2 : ℝ) • ·) hdx
    simp only [smul_add, smul_sub, smul_smul, smul_zero] at h2
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, show (2 : ℝ) * (c₀ / 4 : ℝ) = c₀ / 2 by ring,
      show (2 : ℝ) * (4 * η * ‖x₀‖ ^ 2) = 8 * η * ‖x₀‖ ^ 2 by ring, one_smul, one_smul] at h2
    rw [← sub_eq_zero, ← h2]; module
  · have h2 := congrArg ((2 : ℝ) • ·) hdy
    simp only [smul_add, smul_sub, smul_smul, smul_zero] at h2
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, show (2 : ℝ) * (c₀ / 4 : ℝ) = c₀ / 2 by ring,
      show (2 : ℝ) * (4 * η * ‖y₀‖ ^ 2) = 8 * η * ‖y₀‖ ^ 2 by ring, one_smul, one_smul] at h2
    rw [← sub_eq_zero, ← h2]; module

omit [MeasurableSpace E] [BorelSpace E] in
private lemma parabolic_second_order_optimality
    {G₀ : E → ℝ} (hG₀ : ContDiff ℝ 2 G₀) {c₀ η : ℝ} (hη : 0 ≤ η) {x₀ y₀ : E}
    (hmin_diag : IsMinOn (fun h : E ↦
      (1 / 2 : ℝ) * G₀ (x₀ + h) + (1 / 2 : ℝ) * G₀ (y₀ + h) -
        G₀ ((1 / 2 : ℝ) • ((x₀ + h) + (y₀ + h))) -
        (c₀ / 8) * ‖(x₀ + h) - (y₀ + h)‖ ^ 2 +
        η * (1 + ‖x₀ + h‖ ^ 4 + ‖y₀ + h‖ ^ 4)) Set.univ 0) :
    -12 * (Module.finrank ℝ E : ℝ) * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) ≤
      (1 / 2 : ℝ) * Δ G₀ x₀ + (1 / 2 : ℝ) * Δ G₀ y₀ -
        Δ G₀ ((1 / 2 : ℝ) • (x₀ + y₀)) := by
  let z₀ : E := (1 / 2 : ℝ) • (x₀ + y₀)
  let f₁ : E → ℝ := fun h ↦ (1 / 2 : ℝ) * G₀ (x₀ + h)
  let f₂ : E → ℝ := fun h ↦ (1 / 2 : ℝ) * G₀ (y₀ + h)
  let f₃ : E → ℝ := fun h ↦ G₀ (z₀ + h)
  let f₄ : E → ℝ := fun h ↦ ‖x₀ + h‖ ^ 4
  let f₅ : E → ℝ := fun h ↦ ‖y₀ + h‖ ^ 4
  let f₆ : E → ℝ := fun _ ↦ -(c₀ / 8) * ‖x₀ - y₀‖ ^ 2
  let f₀ : E → ℝ := fun _ ↦ (1 : ℝ)
  let w : E → ℝ := (f₁ + f₂ - f₃) + (f₆ + η • (f₀ + f₄ + f₅))
  have hw_eq : w = fun h : E ↦
      (1 / 2 : ℝ) * G₀ (x₀ + h) + (1 / 2 : ℝ) * G₀ (y₀ + h) -
        G₀ ((1 / 2 : ℝ) • ((x₀ + h) + (y₀ + h))) -
        (c₀ / 8) * ‖(x₀ + h) - (y₀ + h)‖ ^ 2 +
        η * (1 + ‖x₀ + h‖ ^ 4 + ‖y₀ + h‖ ^ 4) := by
    ext h
    simp only [w, f₁, f₂, f₃, f₄, f₅, f₆, f₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [show (1 / 2 : ℝ) • ((x₀ + h) + (y₀ + h)) = z₀ + h by dsimp only [z₀]; module,
      show (x₀ + h) - (y₀ + h) = x₀ - y₀ by abel]
    ring
  rw [← hw_eq] at hmin_diag
  have hshift_c2 (a : E) : ContDiffAt ℝ 2 (fun h : E ↦ G₀ (a + h)) 0 :=
    (hG₀.comp (contDiff_const.add contDiff_id)).contDiffAt
  have hnorm4_c2 (a : E) : ContDiffAt ℝ 2 (fun h : E ↦ ‖a + h‖ ^ 4) 0 := by
    rw [show (fun h : E ↦ ‖a + h‖ ^ 4) = fun h : E ↦ (‖a + h‖ ^ 2) ^ 2 by ext h; ring]
    exact (((contDiff_norm_sq ℝ).comp (contDiff_const.add contDiff_id)).pow 2).contDiffAt
  have h1c : ContDiffAt ℝ 2 f₁ 0 := contDiffAt_const.mul (hshift_c2 x₀)
  have h2c : ContDiffAt ℝ 2 f₂ 0 := contDiffAt_const.mul (hshift_c2 y₀)
  have h3c : ContDiffAt ℝ 2 f₃ 0 := hshift_c2 z₀
  have h4c : ContDiffAt ℝ 2 f₄ 0 := hnorm4_c2 x₀
  have h5c : ContDiffAt ℝ 2 f₅ 0 := hnorm4_c2 y₀
  have hf₆c : ContDiffAt ℝ 2 f₆ 0 := contDiffAt_const
  have hf₀c : ContDiffAt ℝ 2 f₀ 0 := contDiffAt_const
  have h12 : ContDiffAt ℝ 2 (f₁ + f₂) 0 := h1c.add h2c
  have h123 : ContDiffAt ℝ 2 (f₁ + f₂ - f₃) 0 := h12.sub h3c
  have h04 : ContDiffAt ℝ 2 (f₀ + f₄) 0 := hf₀c.add h4c
  have h45c : ContDiffAt ℝ 2 (f₀ + f₄ + f₅) 0 := h04.add h5c
  have hη45 : ContDiffAt ℝ 2 (η • (f₀ + f₄ + f₅)) 0 := h45c.const_smul η
  have hrhs : ContDiffAt ℝ 2 (f₆ + η • (f₀ + f₄ + f₅)) 0 := hf₆c.add hη45
  have hlap_nn : 0 ≤ Δ w 0 :=
    TauCeti.laplacian_nonneg_of_isLocalMin (h123.add hrhs) (hmin_diag.isLocalMin univ_mem)
  have hlap_shift (a : E) : Δ (fun h : E ↦ G₀ (a + h)) 0 = Δ G₀ a := by
    rw [show (fun h : E ↦ G₀ (a + h)) = fun h : E ↦ G₀ (h + a) by ext h; rw [add_comm],
      TauCeti.laplacian_comp_add_right G₀ a]
    dsimp only; rw [zero_add]
  have hlap_norm4 (a : E) :
      Δ (fun h : E ↦ ‖a + h‖ ^ 4) 0 = (8 + 4 * (Module.finrank ℝ E : ℝ)) * ‖a‖ ^ 2 := by
    let ρ : ℝ → ℝ := fun r ↦ r ^ 2
    have hρ : ContDiff ℝ 2 ρ := contDiff_id.pow 2
    rw [show (fun h : E ↦ ‖a + h‖ ^ 4) = fun h : E ↦ (fun y : E ↦ ρ (‖y‖ ^ 2)) (h + a) by
        ext h; dsimp only [ρ]; rw [add_comm]; ring,
      TauCeti.laplacian_comp_add_right (fun y : E ↦ ρ (‖y‖ ^ 2)) a]
    dsimp only; rw [zero_add, hρ.laplacian_comp_norm_sq a]
    have hd1 : deriv ρ = fun r : ℝ ↦ 2 * r := by
      ext r; rw [(hasDerivAt_pow 2 r).deriv]; simp
    have hd2 : deriv (deriv ρ) (‖a‖ ^ 2) = 2 := by
      rw [hd1]; simpa only [id_eq, mul_one] using ((hasDerivAt_id (‖a‖ ^ 2)).const_mul 2).deriv
    rw [hd2, hd1]; ring
  have hw_lap : Δ w 0 = (1 / 2 : ℝ) * Δ G₀ x₀ + (1 / 2 : ℝ) * Δ G₀ y₀ - Δ G₀ z₀ +
      η * ((8 + 4 * (Module.finrank ℝ E : ℝ)) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)) := by
    have hsm1 : Δ f₁ 0 = (1 / 2 : ℝ) * Δ G₀ x₀ := by
      have h := InnerProductSpace.laplacian_smul (1 / 2 : ℝ) (hshift_c2 x₀)
      change Δ f₁ 0 = (1 / 2 : ℝ) * Δ (fun h : E ↦ G₀ (x₀ + h)) 0 at h
      rwa [hlap_shift x₀] at h
    have hsm2 : Δ f₂ 0 = (1 / 2 : ℝ) * Δ G₀ y₀ := by
      have h := InnerProductSpace.laplacian_smul (1 / 2 : ℝ) (hshift_c2 y₀)
      change Δ f₂ 0 = (1 / 2 : ℝ) * Δ (fun h : E ↦ G₀ (y₀ + h)) 0 at h
      rwa [hlap_shift y₀] at h
    have hsm3 : Δ (η • (f₀ + f₄ + f₅)) 0 = η * Δ (f₀ + f₄ + f₅) 0 :=
      InnerProductSpace.laplacian_smul η h45c
    have hc6 : Δ f₆ 0 = 0 := congrFun InnerProductSpace.laplacian_const 0
    have hc0 : Δ f₀ 0 = 0 := congrFun InnerProductSpace.laplacian_const 0
    dsimp only [w]
    rw [h123.laplacian_add hrhs, h12.laplacian_sub h3c, h1c.laplacian_add h2c,
      hf₆c.laplacian_add hη45, hsm3, h04.laplacian_add h5c,
      hf₀c.laplacian_add h4c, hsm1, hsm2, hlap_shift z₀, hc6, hc0, hlap_norm4 x₀, hlap_norm4 y₀]
    ring
  rw [hw_lap] at hlap_nn
  have hdim_bound : (8 + 4 * (Module.finrank ℝ E : ℝ)) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ≤
      12 * (Module.finrank ℝ E : ℝ) * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by
    by_cases hdim : Module.finrank ℝ E = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
      simp [Subsingleton.elim x₀ 0, Subsingleton.elim y₀ 0]
    · have hd1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hdim)
      have hp : 0 ≤ (1 - ‖x₀‖ ^ 2) ^ 2 + (1 - ‖y₀‖ ^ 2) ^ 2 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4 := by
        positivity
      have hsq : ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 ≤ 1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4 := by
        linarith [show 2 * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4 - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)) =
          (1 - ‖x₀‖ ^ 2) ^ 2 + (1 - ‖y₀‖ ^ 2) ^ 2 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4 by ring]
      exact mul_le_mul (by linarith) hsq (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hdim_bound hη]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma parabolic_algebra_inequalities {c₀ η C_Φ : ℝ}
    (hc₀ : 0 < c₀) (hη : 0 < η) (hC_Φ : 0 ≤ C_Φ) (x₀ y₀ : E)
    (hbal : η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) ≤ C_Φ * (1 + ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)) :
    0 ≤ ⟪(c₀ / 2) • (x₀ - y₀),
        (8 * η * ‖x₀‖ ^ 2) • x₀ - (8 * η * ‖y₀‖ ^ 2) • y₀⟫_ℝ ∧
    (1 + (‖x₀‖ + ‖y₀‖) / 2) * (‖x₀‖ ^ 3 + ‖y₀‖ ^ 3) ≤ 2 * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) ∧
    (1 / 2 : ℝ) * (‖(8 * η * ‖x₀‖ ^ 2) • x₀‖ ^ 2 + ‖(8 * η * ‖y₀‖ ^ 2) • y₀‖ ^ 2) ≤
      128 * C_Φ * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm x₀ y₀]
    have hdiff := mul_le_mul_of_nonneg_left (real_inner_le_norm x₀ y₀)
      (by positivity : 0 ≤ ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)
    have hpoly : 0 ≤ ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4 - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * (‖x₀‖ * ‖y₀‖) := by
      rw [show ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4 - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * (‖x₀‖ * ‖y₀‖) =
        (‖x₀‖ - ‖y₀‖) ^ 2 * (‖x₀‖ ^ 2 + ‖x₀‖ * ‖y₀‖ + ‖y₀‖ ^ 2) by ring]
      exact mul_nonneg (sq_nonneg _) (by positivity)
    have h0 : 0 ≤ (c₀ / 2) * (8 * η *
        (‖x₀‖ ^ 4 + ‖y₀‖ ^ 4 - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * ⟪x₀, y₀⟫_ℝ)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    exact h0.trans_eq (by ring)
  · have hpos_diff : 0 ≤ (‖x₀‖ - 1) ^ 2 * (3 * ‖x₀‖ ^ 2 + 2 * ‖x₀‖ + 1) +
        (‖y₀‖ - 1) ^ 2 * (3 * ‖y₀‖ ^ 2 + 2 * ‖y₀‖ + 1) +
        2 * (‖x₀‖ - ‖y₀‖) ^ 2 * (‖x₀‖ ^ 2 + ‖x₀‖ * ‖y₀‖ + ‖y₀‖ ^ 2) +
        (6 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by
      positivity
    linarith [show 4 * (2 * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) -
        (1 + (‖x₀‖ + ‖y₀‖) / 2) * (‖x₀‖ ^ 3 + ‖y₀‖ ^ 3)) =
      (‖x₀‖ - 1) ^ 2 * (3 * ‖x₀‖ ^ 2 + 2 * ‖x₀‖ + 1) +
      (‖y₀‖ - 1) ^ 2 * (3 * ‖y₀‖ ^ 2 + 2 * ‖y₀‖ + 1) +
      2 * (‖x₀‖ - ‖y₀‖) ^ 2 * (‖x₀‖ ^ 2 + ‖x₀‖ * ‖y₀‖ + ‖y₀‖ ^ 2) +
      (6 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) by ring]
  · have hη_s2 : η * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ≤ 4 * C_Φ := by
      rcases le_or_gt (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) 1 with hs2 | hs2
      · have hpow : (1 : ℝ) ≤ 1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4 := by
          linarith [pow_nonneg (norm_nonneg x₀) 4, pow_nonneg (norm_nonneg y₀) 4]
        have h1 : η ≤ C_Φ * (1 + ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by
          rw [← mul_one η]
          exact (mul_le_mul_of_nonneg_left hpow hη.le).trans hbal
        have h2 : η ≤ 2 * C_Φ := (h1.trans (mul_le_mul_of_nonneg_left
          (by linarith : 1 + ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 ≤ 2) hC_Φ)).trans_eq (mul_comm C_Φ 2)
        exact (mul_le_mul_of_nonneg_left hs2 hη.le).trans (by linarith [mul_one η])
      · have hsq4 : (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by
          have hp : 0 ≤ (‖x₀‖ ^ 2 - ‖y₀‖ ^ 2) ^ 2 + 2 := by positivity
          linarith [show 2 * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) - (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ^ 2 =
            (‖x₀‖ ^ 2 - ‖y₀‖ ^ 2) ^ 2 + 2 by ring]
        have h1 : η * ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ^ 2 / 2) ≤ C_Φ * (2 * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)) :=
          (mul_le_mul_of_nonneg_left (by linarith) hη.le).trans
            (hbal.trans (mul_le_mul_of_nonneg_left (by linarith) hC_Φ))
        exact le_of_mul_le_mul_left (by linarith :
          (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) / 2 * (η * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)) ≤
            (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) / 2 * (4 * C_Φ)) (by positivity)
    have hnorm_sq (z : E) : ‖(8 * η * ‖z‖ ^ 2) • z‖ ^ 2 = 64 * η ^ 2 * ‖z‖ ^ 6 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; ring
    have h6 : ‖x₀‖ ^ 6 + ‖y₀‖ ^ 6 ≤ (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by
      have hnn : 0 ≤ ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 + ‖x₀‖ ^ 2 * ‖y₀‖ ^ 4 + ‖y₀‖ ^ 2 * ‖x₀‖ ^ 4 := by
        positivity
      linarith [show (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) =
        ‖x₀‖ ^ 6 + ‖y₀‖ ^ 6 + (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 +
          ‖x₀‖ ^ 2 * ‖y₀‖ ^ 4 + ‖y₀‖ ^ 2 * ‖x₀‖ ^ 4) by ring]
    rw [hnorm_sq x₀, hnorm_sq y₀]
    calc (1 / 2 : ℝ) * (64 * η ^ 2 * ‖x₀‖ ^ 6 + 64 * η ^ 2 * ‖y₀‖ ^ 6)
        = 32 * η * (η * (‖x₀‖ ^ 6 + ‖y₀‖ ^ 6)) := by ring
      _ ≤ 32 * η * (η * ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4))) := by gcongr
      _ = 32 * (η * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)) * (η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4)) := by ring
      _ ≤ 32 * (4 * C_Φ) * (η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4)) := by gcongr
      _ = 128 * C_Φ * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma parabolic_barrier_pos_on_Icc
    {G : ℝ → E → ℝ} {Q : E → ℝ} {c C_t : ℝ → ℝ} {β μ t K_G C_Φ ε : ℝ}
    (ht : 0 < t) (hβ : 0 ≤ β) (hK_G : 0 ≤ K_G) (hC_Φ : 0 ≤ C_Φ) (hε : 0 < ε)
    (hQ_mid : ∀ x y : E,
      (μ / 8) * ‖x - y‖ ^ 2 ≤
        (1 / 2 : ℝ) * Q x + (1 / 2 : ℝ) * Q y - Q ((1 / 2 : ℝ) • (x + y)))
    (hc_pos : ∀ s ∈ Set.Icc 0 t, 0 < c s)
    (hc_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt c (-2 * (c s) ^ 2 - β * c s + μ) s)
    (h_evol : ∀ s ∈ Set.Icc 0 t, ∀ x : E,
      HasDerivAt (fun u : ℝ ↦ G u x)
        (Δ (G s) x - ‖∇ (G s) x‖ ^ 2 - β * G s x + Q x + C_t s) s)
    (hG_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (G s))
    (hG_grad : ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (G s) x‖ ≤ K_G * (1 + ‖x‖))
    (hΦ0 : ∀ x y : E,
      0 ≤ (1 / 2 : ℝ) * G 0 x + (1 / 2 : ℝ) * G 0 y - G 0 ((1 / 2 : ℝ) • (x + y)) -
        (c 0 / 8) * ‖x - y‖ ^ 2)
    (hΦ_cont : ContinuousOn (fun p : ℝ × E × E ↦
      (1 / 2 : ℝ) * G p.1 p.2.1 + (1 / 2 : ℝ) * G p.1 p.2.2 -
        G p.1 ((1 / 2 : ℝ) • (p.2.1 + p.2.2)) - (c p.1 / 8) * ‖p.2.1 - p.2.2‖ ^ 2)
      (Set.Icc 0 t ×ˢ Set.univ))
    (hΦ_quad : ∀ s ∈ Set.Icc 0 t, ∀ x y : E,
      |(1 / 2 : ℝ) * G s x + (1 / 2 : ℝ) * G s y - G s ((1 / 2 : ℝ) • (x + y)) -
        (c s / 8) * ‖x - y‖ ^ 2| ≤ C_Φ * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2))
    (hε_small :
      ε * Real.exp ((12 * (Module.finrank ℝ E : ℝ) + 8 * K_G * 2 + 128 * C_Φ + 1) * t) ≤
        1 / 2) :
    ∀ x y : E,
      let A : ℝ := 12 * (Module.finrank ℝ E : ℝ) + 8 * K_G * 2 + 128 * C_Φ + 1
      0 < (1 / 2 : ℝ) * G t x + (1 / 2 : ℝ) * G t y - G t ((1 / 2 : ℝ) • (x + y)) -
        (c t / 8) * ‖x - y‖ ^ 2 + ε * Real.exp (A * t) * (1 + ‖x‖ ^ 4 + ‖y‖ ^ 4) := by
  let Φ : ℝ → E → E → ℝ := fun u x y ↦
    (1 / 2 : ℝ) * G u x + (1 / 2 : ℝ) * G u y - G u ((1 / 2 : ℝ) • (x + y)) -
      (c u / 8) * ‖x - y‖ ^ 2
  let A : ℝ := 12 * (Module.finrank ℝ E : ℝ) + 8 * K_G * 2 + 128 * C_Φ + 1
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let F : ℝ → E → E → ℝ := fun u x y ↦ Φ u x y + ε * Real.exp (A * u) * (1 + ‖x‖ ^ 4 + ‖y‖ ^ 4)
  obtain ⟨hR_pos, hF_out⟩ := parabolic_barrier_outside_ball hA_pos.le hC_Φ hε hΦ_quad
  let R : ℝ := max 1 ((2 / ε) * (1 + C_Φ + 2 * C_Φ ^ 2 / ε))
  let K_ball : Set (E × E) := Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R
  have hK_compact : IsCompact K_ball :=
    (isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : E) R)
  have hK_ne : K_ball.Nonempty :=
    ⟨(0, 0), Metric.mem_closedBall_self hR_pos.le, Metric.mem_closedBall_self hR_pos.le⟩
  have hF_on_prod :
      ContinuousOn (fun p : ℝ × E × E ↦ F p.1 p.2.1 p.2.2) (Set.Icc 0 t ×ˢ Set.univ) :=
    hΦ_cont.add ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).mul ((continuous_const.add
        ((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow 4)).add
        ((continuous_norm.comp (continuous_snd.comp continuous_snd)).pow 4))).continuousOn
  let g : ℝ → ℝ := fun s ↦ sInf ((fun p : E × E ↦ F s p.1 p.2) '' K_ball)
  have hg_attains : ∀ s ∈ Set.Icc 0 t,
      ∃ p ∈ K_ball, g s = F s p.1 p.2 ∧ ∀ q : E × E, g s ≤ F s q.1 q.2 := by
    intro s hs
    have hFs_cont : Continuous (fun q : E × E ↦ F s q.1 q.2) := continuousOn_univ.mp
      (hF_on_prod.comp' (continuous_const.prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨hs, mem_univ _⟩)
    obtain ⟨p, hp_mem, hp_min⟩ := hK_compact.exists_isMinOn hK_ne hFs_cont.continuousOn
    have hbdd : BddBelow ((fun q : E × E ↦ F s q.1 q.2) '' K_ball) :=
      ⟨F s p.1 p.2, by rintro _ ⟨q, hq, rfl⟩; exact hp_min hq⟩
    have hgs : g s = F s p.1 p.2 := le_antisymm (csInf_le hbdd (mem_image_of_mem _ hp_mem))
      (le_csInf (hK_ne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hp_min hq))
    have hF00 : F s 0 0 = ε * Real.exp (A * s) := by
      simp only [F, Φ, add_zero, smul_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]; ring
    have hgs_le_half : g s ≤ 1 / 2 := by
      have h0R : (0 : E) ∈ Metric.closedBall (0 : E) R :=
        Metric.mem_closedBall_self (by dsimp only [R]; exact hR_pos.le)
      have h1 : g s ≤ F s 0 0 := by
        rw [hgs]
        exact (hp_min (⟨h0R, h0R⟩ : (0, 0) ∈ K_ball) : F s p.1 p.2 ≤ F s 0 0)
      have h2 := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hA_pos.le)) hε.le
      dsimp only [A] at h2
      linarith [hε_small]
    refine ⟨p, hp_mem, hgs, fun q ↦ ?_⟩
    by_cases hq : q ∈ K_ball
    · rw [hgs]; exact hp_min hq
    · have hq1 := hF_out s hs q hq; dsimp only [F, Φ] at hq1 ⊢; linarith
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    have hunif := (isCompact_Icc.prod hK_compact).uniformContinuousOn_of_continuous
      (hF_on_prod.mono (Set.prod_mono_right (subset_univ K_ball)))
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ δ hδ
    obtain ⟨η', hη', hU⟩ := Metric.uniformContinuousOn_iff.mp hunif δ hδ
    refine ⟨η', hη', fun s hs hdist ↦ ?_⟩
    obtain ⟨p₀, hp₀, hgs₀, hmin₀⟩ := hg_attains s₀ hs₀
    obtain ⟨p₁, hp₁, hgs₁, hmin₁⟩ := hg_attains s hs
    have hdiff (q : E × E) (hq : q ∈ K_ball) : dist (F s q.1 q.2) (F s₀ q.1 q.2) < δ :=
      hU (s, q) ⟨hs, hq⟩ (s₀, q) ⟨hs₀, hq⟩
        (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist)
    have hdiff₀ := hdiff p₀ hp₀; have hdiff₁ := hdiff p₁ hp₁
    rw [Real.dist_eq] at hdiff₀ hdiff₁ ⊢
    rw [abs_lt] at hdiff₀ hdiff₁ ⊢
    exact ⟨by have := hmin₀ p₁; linarith, by have := hmin₁ p₀; linarith⟩
  have hg0_ge : ε ≤ g 0 := by
    obtain ⟨p₀, _, hgs0, _⟩ := hg_attains 0 ⟨le_rfl, ht.le⟩
    have hbar0 : ε ≤ ε * Real.exp (A * 0) * (1 + ‖p₀.1‖ ^ 4 + ‖p₀.2‖ ^ 4) := by
      rw [mul_zero, Real.exp_zero, mul_one]
      calc ε = ε * 1 := (mul_one ε).symm
        _ ≤ ε * (1 + ‖p₀.1‖ ^ 4 + ‖p₀.2‖ ^ 4) := mul_le_mul_of_nonneg_left
            (by linarith [pow_nonneg (norm_nonneg p₀.1) 4, pow_nonneg (norm_nonneg p₀.2) 4]) hε.le
    have h0 := hΦ0 p₀.1 p₀.2
    rw [hgs0]; dsimp only [F, Φ] at h0 ⊢; linarith
  have hg_pos : ∀ s ∈ Set.Icc 0 t, 0 < g s := by
    by_contra hnot; push Not at hnot; obtain ⟨s₁, hs₁, hgs₁⟩ := hnot
    let S : Set ℝ := {s ∈ Set.Icc 0 t | g s ≤ 0}
    have hS_closed : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem ⟨s₁, hs₁, hgs₁⟩ hS_bdd
    have hs₀_Icc : s₀ ∈ Set.Icc 0 t := hs₀_mem.1
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_Icc.1 (fun heq ↦ by
      have : g 0 ≤ 0 := heq ▸ hs₀_mem.2; linarith)
    have hg_Ico : ∀ s ∈ Set.Ico 0 s₀, 0 < g s := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact notMem_of_lt_csInf hs.2 hS_bdd ⟨⟨hs.1, hs.2.le.trans hs₀_Icc.2⟩, hle⟩
    have hg_s₀ : g s₀ = 0 := by
      refine le_antisymm hs₀_mem.2 ?_
      let seq : ℕ → ℝ := fun n ↦ s₀ - s₀ / ((n : ℝ) + 2)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc 0 t := fun n ↦ by
        have h1 : 0 ≤ s₀ / ((n : ℝ) + 2) := by positivity
        have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 := div_le_self hs₀_pos.le hge1
        exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith [hs₀_Icc.2]⟩
      have hseq_lim : Tendsto seq atTop (𝓝 s₀) := by
        have hdiv : Tendsto (fun n : ℕ ↦ s₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
        simpa only [seq, sub_zero] using tendsto_const_nhds.sub hdiv
      have hg_lim := (hg_cont s₀ hs₀_Icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Eventually.of_forall hseq_mem))
      exact ge_of_tendsto' hg_lim fun n ↦ (hg_Ico (seq n) ⟨(hseq_mem n).1, by
        have : 0 < s₀ / ((n : ℝ) + 2) := div_pos hs₀_pos (by positivity)
        dsimp only [seq]; linarith⟩).le
    obtain ⟨⟨x₀, y₀⟩, _, hF_eq0, hF_glob⟩ := hg_attains s₀ hs₀_Icc
    have hF_s₀_eq0 : F s₀ x₀ y₀ = 0 := hF_eq0.symm.trans hg_s₀
    have hF_nn : ∀ x y : E, 0 ≤ F s₀ x y := fun x y ↦ hg_s₀ ▸ hF_glob (x, y)
    let η : ℝ := ε * Real.exp (A * s₀)
    have hη_pos : 0 < η := mul_pos hε (Real.exp_pos _)
    let z₀ : E := (1 / 2 : ℝ) • (x₀ + y₀)
    have hmin_x : IsMinOn (fun x : E ↦
        (1 / 2 : ℝ) * G s₀ x + (1 / 2 : ℝ) * G s₀ y₀ - G s₀ ((1 / 2 : ℝ) • (x + y₀)) -
          (c s₀ / 8) * ‖x - y₀‖ ^ 2 + η * (1 + ‖x‖ ^ 4 + ‖y₀‖ ^ 4)) Set.univ x₀ :=
      fun x _ ↦ hF_s₀_eq0.le.trans (hF_nn x y₀)
    have hmin_y : IsMinOn (fun y : E ↦
        (1 / 2 : ℝ) * G s₀ x₀ + (1 / 2 : ℝ) * G s₀ y - G s₀ ((1 / 2 : ℝ) • (x₀ + y)) -
          (c s₀ / 8) * ‖x₀ - y‖ ^ 2 + η * (1 + ‖x₀‖ ^ 4 + ‖y‖ ^ 4)) Set.univ y₀ :=
      fun y _ ↦ hF_s₀_eq0.le.trans (hF_nn x₀ y)
    have hmin_diag : IsMinOn (fun h : E ↦
        (1 / 2 : ℝ) * G s₀ (x₀ + h) + (1 / 2 : ℝ) * G s₀ (y₀ + h) -
          G s₀ ((1 / 2 : ℝ) • ((x₀ + h) + (y₀ + h))) -
          (c s₀ / 8) * ‖(x₀ + h) - (y₀ + h)‖ ^ 2 +
          η * (1 + ‖x₀ + h‖ ^ 4 + ‖y₀ + h‖ ^ 4)) Set.univ 0 := by
      intro h _
      have h0 : F s₀ (x₀ + 0) (y₀ + 0) = F s₀ x₀ y₀ := by rw [add_zero, add_zero]
      exact (h0.trans hF_s₀_eq0).le.trans (hF_nn (x₀ + h) (y₀ + h))
    obtain ⟨hgrad_x, hgrad_y⟩ := parabolic_first_order_optimality (hG_c2 s₀ hs₀_Icc) hmin_x hmin_y
    have hlap_ineq := parabolic_second_order_optimality (hG_c2 s₀ hs₀_Icc) hη_pos.le hmin_diag
    have hΦ_eq : -Φ s₀ x₀ y₀ = η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by
      dsimp only [F, η] at hF_s₀_eq0; linarith
    have hbal : η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) ≤ C_Φ * (1 + ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by
      rw [← hΦ_eq]
      have hq := hΦ_quad s₀ hs₀_Icc x₀ y₀
      change |Φ s₀ x₀ y₀| ≤ _ at hq
      linarith [neg_abs_le (Φ s₀ x₀ y₀), hq]
    obtain ⟨hmono_u, hp_bound, hab_sq_bound⟩ :=
      parabolic_algebra_inequalities (hc_pos s₀ hs₀_Icc) hη_pos hC_Φ x₀ y₀ hbal
    let p : E := ∇ (G s₀) z₀
    let u : E := (c s₀ / 2) • (x₀ - y₀)
    let a : E := (8 * η * ‖x₀‖ ^ 2) • x₀
    let b : E := (8 * η * ‖y₀‖ ^ 2) • y₀
    have hgrad_id :
        ‖p‖ ^ 2 - (1 / 2 : ℝ) * (‖∇ (G s₀) x₀‖ ^ 2 + ‖∇ (G s₀) y₀‖ ^ 2) =
          -‖u‖ ^ 2 + ⟪u, a - b⟫_ℝ + ⟪p, a + b⟫_ℝ - (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rw [hgrad_x, hgrad_y]
      change ‖p‖ ^ 2 - (1 / 2 : ℝ) * (‖p + u - a‖ ^ 2 + ‖p - u - b‖ ^ 2) = _
      rw [norm_sub_sq_real (p + u) a, norm_sub_sq_real (p - u) b, norm_add_sq_real p u,
        norm_sub_sq_real p u, inner_add_left, inner_sub_left, inner_sub_right, inner_add_right]
      ring
    have hp_norm_bound : |⟪p, a + b⟫_ℝ| ≤ 8 * K_G * 2 * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by
      have hp_norm : ‖p‖ ≤ K_G * (1 + (‖x₀‖ + ‖y₀‖) / 2) := by
        have hz_norm : ‖z₀‖ ≤ (‖x₀‖ + ‖y₀‖) / 2 := by
          dsimp only [z₀]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          linarith [norm_add_le x₀ y₀]
        exact (hG_grad s₀ hs₀_Icc z₀).trans (mul_le_mul_of_nonneg_left (by linarith) hK_G)
      have hab_norm : ‖a + b‖ ≤ 8 * η * (‖x₀‖ ^ 3 + ‖y₀‖ ^ 3) := by
        have hn (z : E) : ‖(8 * η * ‖z‖ ^ 2) • z‖ = 8 * η * ‖z‖ ^ 3 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
        exact (norm_add_le a b).trans_eq (by dsimp only [a, b]; rw [hn x₀, hn y₀]; ring)
      calc |⟪p, a + b⟫_ℝ| ≤ ‖p‖ * ‖a + b‖ := abs_real_inner_le_norm _ _
        _ ≤ (K_G * (1 + (‖x₀‖ + ‖y₀‖) / 2)) * (8 * η * (‖x₀‖ ^ 3 + ‖y₀‖ ^ 3)) :=
            mul_le_mul hp_norm hab_norm (norm_nonneg _) (by positivity)
        _ = 8 * K_G * η * ((1 + (‖x₀‖ + ‖y₀‖) / 2) * (‖x₀‖ ^ 3 + ‖y₀‖ ^ 3)) := by ring
        _ ≤ 8 * K_G * η * (2 * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4)) := by gcongr
        _ = 8 * K_G * 2 * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by ring
    have hu_sq : ‖u‖ ^ 2 = (c s₀) ^ 2 / 4 * ‖x₀ - y₀‖ ^ 2 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hc_pos s₀ hs₀_Icc).le zero_le_two), mul_pow]
      ring
    let d : ℝ :=
      (1 / 2 : ℝ) * (Δ (G s₀) x₀ - ‖∇ (G s₀) x₀‖ ^ 2 - β * G s₀ x₀ + Q x₀ + C_t s₀) +
      (1 / 2 : ℝ) * (Δ (G s₀) y₀ - ‖∇ (G s₀) y₀‖ ^ 2 - β * G s₀ y₀ + Q y₀ + C_t s₀) -
      (Δ (G s₀) z₀ - ‖∇ (G s₀) z₀‖ ^ 2 - β * G s₀ z₀ + Q z₀ + C_t s₀) -
      ((-2 * (c s₀) ^ 2 - β * c s₀ + μ) / 8) * ‖x₀ - y₀‖ ^ 2 +
      A * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4)
    have hF_deriv : HasDerivAt (fun s : ℝ ↦ F s x₀ y₀) d s₀ := by
      have hbar_d : HasDerivAt (fun s : ℝ ↦ ε * Real.exp (A * s) * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4))
          (A * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4)) s₀ :=
        (((((hasDerivAt_id s₀).const_mul A).exp).const_mul ε).mul_const
          (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4)).congr_deriv
          (by dsimp only [η]; simp only [id_eq, mul_one]; ring)
      exact (((((h_evol s₀ hs₀_Icc x₀).const_mul (1 / 2 : ℝ)).add
        ((h_evol s₀ hs₀_Icc y₀).const_mul (1 / 2 : ℝ))).sub (h_evol s₀ hs₀_Icc z₀)).sub
        (((hc_deriv s₀ hs₀_Icc).div_const 8).mul_const (‖x₀ - y₀‖ ^ 2))).add hbar_d
    have hmin_left : IsLocalMinOn (fun s : ℝ ↦ F s x₀ y₀) (Set.Iic s₀) s₀ := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hs₀_pos),
        self_mem_nhdsWithin] with s hs_gt hs_le
      rcases hs_le.eq_or_lt with rfl | hlt
      · exact le_rfl
      · obtain ⟨_, _, _, hmin_s⟩ := hg_attains s ⟨hs_gt.le, hlt.le.trans hs₀_Icc.2⟩
        exact hF_s₀_eq0.le.trans ((hg_Ico s ⟨hs_gt.le, hlt⟩).le.trans (hmin_s (x₀, y₀)))
    have hd_nonpos : d ≤ 0 := hmin_left.hasDerivWithinAt_Iic_nonpos hF_deriv.hasDerivWithinAt
    have hd_eq : d =
        ((1 / 2 : ℝ) * Δ (G s₀) x₀ + (1 / 2 : ℝ) * Δ (G s₀) y₀ - Δ (G s₀) z₀) +
        (‖p‖ ^ 2 - (1 / 2 : ℝ) * (‖∇ (G s₀) x₀‖ ^ 2 + ‖∇ (G s₀) y₀‖ ^ 2) +
          (c s₀) ^ 2 / 4 * ‖x₀ - y₀‖ ^ 2) +
        ((1 / 2 : ℝ) * Q x₀ + (1 / 2 : ℝ) * Q y₀ - Q z₀ - (μ / 8) * ‖x₀ - y₀‖ ^ 2) -
        β * Φ s₀ x₀ y₀ + A * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by dsimp only [d, p, Φ, z₀]; ring
    have hQ_nn : 0 ≤ (1 / 2 : ℝ) * Q x₀ + (1 / 2 : ℝ) * Q y₀ - Q z₀ - (μ / 8) * ‖x₀ - y₀‖ ^ 2 :=
      sub_nonneg.mpr (hQ_mid x₀ y₀)
    have hβ_nn : 0 ≤ -β * Φ s₀ x₀ y₀ := by
      rw [show -β * Φ s₀ x₀ y₀ = β * (-Φ s₀ x₀ y₀) by ring, hΦ_eq]
      exact mul_nonneg hβ (by positivity)
    have hgrad_ge : -(8 * K_G * 2 + 128 * C_Φ) * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) ≤
        ‖p‖ ^ 2 - (1 / 2 : ℝ) * (‖∇ (G s₀) x₀‖ ^ 2 + ‖∇ (G s₀) y₀‖ ^ 2) +
          (c s₀) ^ 2 / 4 * ‖x₀ - y₀‖ ^ 2 := by
      rw [hgrad_id, hu_sq]
      change 0 ≤ ⟪u, a - b⟫_ℝ at hmono_u
      have hab_bd : (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
          128 * C_Φ * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := hab_sq_bound
      linarith [neg_le_of_abs_le hp_norm_bound]
    have hA_mul : A * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) =
        (12 * (Module.finrank ℝ E : ℝ) * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4)) +
          ((8 * K_G * 2 + 128 * C_Φ) * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4)) +
          η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by dsimp only [A]; ring
    change -12 * (Module.finrank ℝ E : ℝ) * η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) ≤
      (1 / 2 : ℝ) * Δ (G s₀) x₀ + (1 / 2 : ℝ) * Δ (G s₀) y₀ - Δ (G s₀) z₀ at hlap_ineq
    have hd_pos : η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) ≤ d := by rw [hd_eq, hA_mul]; linarith
    have hη1 : 0 < η * (1 + ‖x₀‖ ^ 4 + ‖y₀‖ ^ 4) := by positivity
    linarith
  intro x y
  dsimp only
  obtain ⟨_, _, _, hmin_t⟩ := hg_attains t ⟨ht.le, le_rfl⟩
  exact (hg_pos t ⟨ht.le, le_rfl⟩).trans_le (hmin_t (x, y))

/-- **Korevaar two-point parabolic maximum principle**: if $G(s, x) := -\log \rho_s(x) -
\frac{1}{2} V_\pi(x)$ solves $\partial_s G = \Delta G - \|\nabla G\|^2 - \beta G + Q(x) + C_t(s)$
with $Q$ satisfying the $\mu$-midpoint bound and $c(s) > 0$ solving
$\dot{c} = -2c^2 - \beta c + \mu$, then strong convexity of $G(0, \cdot)$ with parameter $c(0)$
propagates to $c(t)$-strong convexity of $G(t, \cdot)$, hence $(\alpha_\pi / 2 + c(t))$-strong
convexity of $V(t, \cdot)$. -/
theorem korevaar_parabolic_strongConvexOn
    {V_π : E → ℝ} {V : ℝ → E → ℝ} {Q : E → ℝ} {c C_t : ℝ → ℝ} {α_π β μ t : ℝ}
    (ht : 0 < t) (hβ : 0 ≤ β)
    (hV_π_c2 : ContDiff ℝ 2 V_π)
    (hV_π_grad : ∃ K_π : ℝ, ∀ x : E, ‖∇ V_π x‖ ≤ K_π * (1 + ‖x‖))
    (hV_π_sc : StrongConvexOn Set.univ α_π V_π)
    (hQ_mid : ∀ x y : E,
      (μ / 8) * ‖x - y‖ ^ 2 ≤
        (1 / 2 : ℝ) * Q x + (1 / 2 : ℝ) * Q y - Q ((1 / 2 : ℝ) • (x + y)))
    (hc_pos : ∀ s ∈ Set.Icc 0 t, 0 < c s)
    (hc_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt c (-2 * (c s) ^ 2 - β * c s + μ) s)
    (h0_G : StrongConvexOn Set.univ (c 0) (fun x : E ↦ V 0 x - (1 / 2 : ℝ) * V_π x))
    (h_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (V s))
    (h_int : ∀ s ∈ Set.Icc 0 t, Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_evol : ∀ s ∈ Set.Icc 0 t, ∀ x : E,
      let G : ℝ → E → ℝ := fun u y ↦ -Real.log (logConcaveDensity (V u) y) - (1 / 2 : ℝ) * V_π y
      HasDerivAt (fun u : ℝ ↦ G u x)
        (Δ (G s) x - ‖∇ (G s) x‖ ^ 2 - β * G s x + Q x + C_t s) s) :
    StrongConvexOn Set.univ (α_π / 2 + c t) (V t) := by
  have hc_cont : ContinuousOn c (Set.Icc 0 t) :=
    fun s hs ↦ (hc_deriv s hs).continuousAt.continuousWithinAt
  have hG_tcont : ∀ x : E, ContinuousOn (fun s : ℝ ↦
      -Real.log (logConcaveDensity (V s) x) - (1 / 2 : ℝ) * V_π x) (Set.Icc 0 t) :=
    fun x s hs ↦ (h_evol s hs x).continuousAt.continuousWithinAt
  obtain ⟨hG_c2, ⟨K_G, hK_G_nn, hG_grad, _⟩, hΦ_cont, ⟨C_Φ, hC_Φ_nn, hΦ_quad⟩⟩ :=
    parabolic_G_properties ht hV_π_c2 hV_π_grad hc_cont h_c2 h_int h_grad hG_tcont
  let G : ℝ → E → ℝ := fun u y ↦ -Real.log (logConcaveDensity (V u) y) - (1 / 2 : ℝ) * V_π y
  let A : ℝ := 12 * (Module.finrank ℝ E : ℝ) + 8 * K_G * 2 + 128 * C_Φ + 1
  have hZ0 := logConcavePartition_pos_of_contDiff_integrable
    (h_c2 0 ⟨le_rfl, ht.le⟩) (h_int 0 ⟨le_rfl, ht.le⟩)
  have hΦ0 : ∀ x y : E,
      0 ≤ (1 / 2 : ℝ) * G 0 x + (1 / 2 : ℝ) * G 0 y - G 0 ((1 / 2 : ℝ) • (x + y)) -
        (c 0 / 8) * ‖x - y‖ ^ 2 := fun x y ↦ by
    have hmid0 := h0_G.midpoint_le x y; rw [← one_div] at hmid0
    have hlog1 := (logConcaveDensity_pos_of_pos_partition hZ0 x).2
    have hlog2 := (logConcaveDensity_pos_of_pos_partition hZ0 y).2
    have hlog3 := (logConcaveDensity_pos_of_pos_partition hZ0 ((1 / 2 : ℝ) • (x + y))).2
    dsimp only [G]; linarith
  have hmid_Gt : ∀ x y : E,
      G t ((1 / 2 : ℝ) • (x + y)) ≤
        (1 / 2 : ℝ) * G t x + (1 / 2 : ℝ) * G t y - (c t / 8) * ‖x - y‖ ^ 2 := fun x y ↦ by
    suffices hnn : 0 ≤ (1 / 2 : ℝ) * G t x + (1 / 2 : ℝ) * G t y - G t ((1 / 2 : ℝ) • (x + y)) -
        (c t / 8) * ‖x - y‖ ^ 2 by linarith
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let M : ℝ := Real.exp (A * t) * (1 + ‖x‖ ^ 4 + ‖y‖ ^ 4)
    have hM : 0 < M := by positivity
    let ε : ℝ := min (1 / (2 * Real.exp (A * t))) (δ / (2 * M))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_small : ε * Real.exp (A * t) ≤ 1 / 2 := by
      calc ε * Real.exp (A * t)
          ≤ 1 / (2 * Real.exp (A * t)) * Real.exp (A * t) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos (A * t)).le
        _ = 1 / 2 := by have := (Real.exp_pos (A * t)).ne'; field_simp
    have hpos := parabolic_barrier_pos_on_Icc (G := G) ht hβ hK_G_nn hC_Φ_nn hε_pos hQ_mid hc_pos
      hc_deriv h_evol hG_c2 hG_grad hΦ0 hΦ_cont hΦ_quad hε_small x y
    have hbar_lt : ε * M < δ := by
      have h1 : ε * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      have h2 : δ / (2 * M) * M = δ / 2 := by have := hM.ne'; field_simp
      linarith
    dsimp only [M] at hbar_lt; linarith
  have ht_mem : t ∈ Set.Icc 0 t := ⟨ht.le, le_rfl⟩
  have hGt_sc : StrongConvexOn Set.univ (c t) (G t) :=
    strongConvexOn_univ_of_continuous_midpoint (hG_c2 t ht_mem).continuous hmid_Gt
  have hZt := logConcavePartition_pos_of_contDiff_integrable (h_c2 t ht_mem) (h_int t ht_mem)
  have hVt_eq : ∀ y : E,
      V t y = (G t y - Real.log (logConcavePartition (V t))) + (1 / 2 : ℝ) * V_π y := fun y ↦ by
    have hlog := (logConcaveDensity_pos_of_pos_partition hZt y).2; dsimp only [G]; linarith
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq] at hV_π_sc hGt_sc ⊢
  have hsum := (hV_π_sc.smul (by norm_num : 0 ≤ (1 / 2 : ℝ))).add hGt_sc
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h2 := hsum.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [Pi.add_apply, smul_eq_mul] at h2
  let Z_log : ℝ := Real.log (logConcavePartition (V t))
  let F_comb : E → ℝ := fun w ↦
    (1 / 2 : ℝ) * (V_π w - (α_π / 2) * ‖w‖ ^ 2) + (G t w - (c t / 2) * ‖w‖ ^ 2)
  have hid (w : E) : V t w - ((α_π / 2 + c t) / 2) * ‖w‖ ^ 2 = F_comb w - Z_log := by
    dsimp only [F_comb, Z_log]; rw [hVt_eq w]; ring
  dsimp only; rw [hid x, hid y, hid (a • x + b • y)]
  have hZ : a * Z_log + b * Z_log = Z_log := by rw [← add_mul, hab, one_mul]
  change F_comb (a • x + b • y) ≤ a * F_comb x + b * F_comb y at h2
  simp only [smul_eq_mul]; linarith

end KorevaarMaximumPrinciple

section PDEApplications

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma divVectorField_smul {f : E → ℝ} {F : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    divVectorField (fun y : E ↦ f y • F y) x = ⟪∇ f x, F x⟫_ℝ + f x * divVectorField F x := by
  have hd_prod : HasFDerivAt (fun y : E ↦ f y • F y)
      (f x • fderiv ℝ F x + (fderiv ℝ f x).smulRight (F x)) x :=
    hf.hasFDerivAt.fun_smul hF.hasFDerivAt
  have hb := stdOrthonormalBasis ℝ E
  rw [divVectorField_def, divVectorField_def, hd_prod.fderiv,
    LinearMap.trace_eq_matrix_trace ℝ hb.toBasis, LinearMap.trace_eq_matrix_trace ℝ hb.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      hb.repr (f x • fderiv ℝ F x (hb i) + fderiv ℝ f x (hb i) • F x) i =
        ⟪∇ f x, hb i⟫_ℝ * ⟪hb i, F x⟫_ℝ + f x * hb.repr (fderiv ℝ F x (hb i)) i := by
    rw [hb.repr_apply_apply, hb.repr_apply_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, ← inner_gradient_left]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hb.sum_inner_mul_inner]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma divVectorField_gradient {W : E → ℝ} (hW : ContDiff ℝ 2 W) (x : E) :
    divVectorField (∇ W) x = Δ W x := by
  let hb := stdOrthonormalBasis ℝ E
  rw [divVectorField_def, LinearMap.trace_eq_matrix_trace ℝ hb.toBasis, TauCeti.laplacian_eq_traceL,
    TauCeti.traceL_apply]
  have hd_W : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) x) x :=
    ((hW.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  have hd_grad : HasFDerivAt (∇ W)
      ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ W) x)) x := by
    let L := (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
    change HasFDerivAt (fun y : E ↦ L (fderiv ℝ W y)) _ x
    exact L.hasFDerivAt.comp x hd_W
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    hb.repr_apply_apply, hd_grad.fderiv, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply

private lemma wassersteinFlowOp_density_expand {V_π W : E → ℝ}
    (hV_π_c2 : ContDiff ℝ 2 V_π) (hW_c2 : ContDiff ℝ 2 W)
    (hZ : 0 < logConcavePartition W) (x : E) :
    wassersteinFlowOp V_π (logConcaveDensity W) x =
      logConcaveDensity W x * (Δ V_π x - Δ W x + ‖∇ W x‖ ^ 2 - ⟪∇ W x, ∇ V_π x⟫_ℝ) := by
  let ρ : E → ℝ := logConcaveDensity W
  let F₀ : E → E := fun y ↦ ∇ V_π y - ∇ W y
  have hlog_grad : ∀ y : E, ∇ (fun z : E ↦ Real.log (ρ z) + V_π z) y = F₀ y := fun y ↦ by
    have heq : (fun z : E ↦ Real.log (ρ z) + V_π z) =
        fun z : E ↦ (V_π - W) z + (-Real.log (logConcavePartition W)) := by
      ext z; have hlog := (logConcaveDensity_pos_of_pos_partition hZ z).2; dsimp only [ρ]
      simp only [Pi.sub_apply]; linarith
    rw [heq, TauCeti.gradient_add_const, TauCeti.gradient_sub
      (hV_π_c2.differentiable (by norm_num) y) (hW_c2.differentiable (by norm_num) y)]
  rw [wassersteinFlowOp_def, show (fun y : E ↦ ρ y • ∇ (fun z : E ↦ Real.log (ρ z) + V_π z) y) =
    fun y : E ↦ ρ y • F₀ y from funext fun y ↦ by rw [hlog_grad y]]
  have hρ_eq : ρ = fun y : E ↦ (logConcavePartition W)⁻¹ * Real.exp (-W y) :=
    funext (logConcaveDensity_apply W)
  have hρ_c2 : ContDiff ℝ 2 ρ := by rw [hρ_eq]; exact contDiff_const.mul hW_c2.neg.exp
  have hV_c1 : ContDiff ℝ 1 (∇ V_π) := hV_π_c2.gradient_right (by norm_num)
  have hW_c1 : ContDiff ℝ 1 (∇ W) := hW_c2.gradient_right (by norm_num)
  have hF₀_diff : DifferentiableAt ℝ F₀ x :=
    (hV_c1.differentiable one_ne_zero x).sub (hW_c1.differentiable one_ne_zero x)
  rw [divVectorField_smul (hρ_c2.differentiable (by norm_num) x) hF₀_diff]
  have hρ_grad : ∇ ρ x = -(ρ x) • ∇ W x := by
    have hfd : HasFDerivAt ρ (-(ρ x) • fderiv ℝ W x) x := by
      rw [hρ_eq]
      refine (((hW_c2.differentiable (by norm_num) x).hasFDerivAt.neg.exp).const_mul
        (logConcavePartition W)⁻¹).congr_fderiv ?_
      ext v; simp only [smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul]; ring
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, hfd.fderiv, map_smul, toDual_gradient]
  have hdiv_F₀ : divVectorField F₀ x = Δ V_π x - Δ W x := by
    have hfd := fderiv_sub (hV_c1.differentiable one_ne_zero x) (hW_c1.differentiable one_ne_zero x)
    rw [divVectorField_def, show fderiv ℝ F₀ x = fderiv ℝ (∇ V_π) x - fderiv ℝ (∇ W) x from hfd,
      ContinuousLinearMap.toLinearMap_sub, map_sub, ← divVectorField_def, ← divVectorField_def,
      divVectorField_gradient hV_π_c2 x, divVectorField_gradient hW_c2 x]
  rw [hρ_grad, hdiv_F₀, real_inner_smul_left]; dsimp only [F₀]
  rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring

/-- Exact PDE identity for $-\frac{f_{\mathrm{W}}(\rho)(x)}{\rho(x)}$ in shifted potential
$G(y) = -\log\rho(y) - \frac{1}{2}V_\pi(y)$. -/
theorem neg_wassersteinFlowOp_div_eq {V_π W : E → ℝ}
    (hV_π_c2 : ContDiff ℝ 2 V_π) (hW_c2 : ContDiff ℝ 2 W)
    (hZ : 0 < logConcavePartition W) (x : E) :
    let G : E → ℝ := fun y ↦ -Real.log (logConcaveDensity W y) - (1 / 2 : ℝ) * V_π y;
    -(wassersteinFlowOp V_π (logConcaveDensity W) x / logConcaveDensity W x) =
      Δ G x - ‖∇ G x‖ ^ 2 + schrodingerKinetic V_π x := by
  intro G
  have hρ_pos := (logConcaveDensity_pos_of_pos_partition hZ x).1
  rw [wassersteinFlowOp_density_expand hV_π_c2 hW_c2 hZ x, mul_div_cancel_left₀ _ hρ_pos.ne']
  have hG_eq : G = (fun _ : E ↦ Real.log (logConcavePartition W)) + (W - (1 / 2 : ℝ) • V_π) := by
    ext y; have hlog := (logConcaveDensity_pos_of_pos_partition hZ y).2
    simp only [G, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hG_lap : Δ G x = Δ W x - (1 / 2 : ℝ) * Δ V_π x := by
    have h1 : ContDiffAt ℝ 2 (fun _ : E ↦ Real.log (logConcavePartition W)) x := contDiffAt_const
    have h3 : ContDiffAt ℝ 2 ((1 / 2 : ℝ) • V_π) x := hV_π_c2.contDiffAt.const_smul (1 / 2 : ℝ)
    have h23 : ContDiffAt ℝ 2 (W - (1 / 2 : ℝ) • V_π) x := hW_c2.contDiffAt.sub h3
    rw [hG_eq, h1.laplacian_add h23, hW_c2.contDiffAt.laplacian_sub h3,
      InnerProductSpace.laplacian_smul (1 / 2 : ℝ) hV_π_c2.contDiffAt,
      InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add, smul_eq_mul]
  have hG_grad : ∇ G x = ∇ W x - (1 / 2 : ℝ) • ∇ V_π x := by
    have heq : G = fun y : E ↦ (W - (1 / 2 : ℝ) • V_π) y + Real.log (logConcavePartition W) := by
      ext y; rw [hG_eq]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsm : DifferentiableAt ℝ ((1 / 2 : ℝ) • V_π) x :=
      (hV_π_c2.const_smul (1 / 2 : ℝ)).differentiable (by norm_num) x
    rw [heq, TauCeti.gradient_add_const,
      TauCeti.gradient_sub (hW_c2.differentiable (by norm_num) x) hsm,
      TauCeti.gradient_const_smul, conj_trivial]
  have hG_norm : ‖∇ G x‖ ^ 2 = ‖∇ W x‖ ^ 2 - ⟪∇ W x, ∇ V_π x⟫_ℝ + (1 / 4 : ℝ) * ‖∇ V_π x‖ ^ 2 := by
    rw [hG_grad, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by positivity)]; ring
  rw [hG_lap, hG_norm, schrodingerKinetic_apply]; ring

/-- **Wasserstein gradient-flow PDE strong log-concavity preservation**:
any classical solution $\rho_s = \mathrm{logConcaveDensity}(V_s)$ of `SolvesWassersteinPDE` on
$[0, t]$ whose potential $V_0 - \frac{1}{2} V_\pi$ is $c(0)$-strongly convex preserves
$(\frac{\alpha_\pi}{2} + c(t))$-strong convexity of $V_t$ for any positive Riccati solution
$c(s)$ of $\dot{c} = -2c^2 + (\alpha_h - L_\pi)$. -/
theorem wassersteinPDE_strongConvexOn_of_riccati
    {V_π : E → ℝ} {V : ℝ → E → ℝ} {c : ℝ → ℝ} {α_π L_π α_h t : ℝ}
    (ht : 0 < t)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (hsc_H : StrongConvexOn Set.univ α_h (schrodingerPotential V_π))
    (hc_pos : ∀ s ∈ Set.Icc 0 t, 0 < c s)
    (hc_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt c (-2 * (c s) ^ 2 + (α_h - L_π)) s)
    (h0_G : StrongConvexOn Set.univ (c 0) (fun x : E ↦ V 0 x - (1 / 2 : ℝ) * V_π x))
    (h_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (V s))
    (h_int : ∀ s ∈ Set.Icc 0 t, Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWassersteinPDE V_π (fun s ↦ logConcaveDensity (V s))) :
    StrongConvexOn Set.univ (α_π / 2 + c t) (V t) := by
  have hQ_mid : ∀ x y : E, ((α_h - L_π) / 8) * ‖x - y‖ ^ 2 ≤
      (1 / 2 : ℝ) * schrodingerKinetic V_π x + (1 / 2 : ℝ) * schrodingerKinetic V_π y -
        schrodingerKinetic V_π ((1 / 2 : ℝ) • (x + y)) := fun x y ↦ by
    have hH := hsc_H.midpoint_le x y; rw [← one_div] at hH
    have hV := midpoint_diff_le_of_hessian_le hV_π.2.2.1 hV_π.2.2.2.2 x y
    have hkin (z : E) : schrodingerKinetic V_π z = schrodingerPotential V_π z - V_π z := by
      rw [schrodingerPotential_apply]; ring
    rw [hkin x, hkin y, hkin ((1 / 2 : ℝ) • (x + y))]; linarith
  have h_evol : ∀ s ∈ Set.Icc 0 t, ∀ x : E,
      let G : ℝ → E → ℝ := fun u y ↦ -Real.log (logConcaveDensity (V u) y) - (1 / 2 : ℝ) * V_π y
      HasDerivAt (fun u : ℝ ↦ G u x)
        (Δ (G s) x - ‖∇ (G s) x‖ ^ 2 - 0 * G s x + schrodingerKinetic V_π x + (0 : ℝ)) s := by
    intro s hs x; dsimp only
    have hZ := logConcavePartition_pos_of_contDiff_integrable (h_c2 s hs) (h_int s hs)
    have hG_d := ((h_pde s hs.1 x).log (logConcaveDensity_pos_of_pos_partition hZ x).1.ne').neg
      |>.sub_const ((1 / 2 : ℝ) * V_π x)
    refine hG_d.congr_deriv ?_
    have hexp := neg_wassersteinFlowOp_div_eq hV_π.2.2.1 (h_c2 s hs) hZ x
    dsimp only at hexp; linarith
  exact korevaar_parabolic_strongConvexOn ht le_rfl hV_π.2.2.1
    hV_π.exists_grad_linear_bound hV_π.2.2.2.1 hQ_mid hc_pos
    (fun s hs ↦ (hc_deriv s hs).congr_deriv (by ring)) h0_G h_c2 h_int h_grad h_evol

/-- **Wasserstein--Fisher--Rao gradient-flow PDE strong log-concavity preservation**:
any classical solution $\rho_s = \mathrm{logConcaveDensity}(V_s)$ of `SolvesWFRGradientFlowPDE`
on $[0, t]$ whose potential $V_0 - \frac{1}{2} V_\pi$ is $c(0)$-strongly convex preserves
$(\frac{\alpha_\pi}{2} + c(t))$-strong convexity of $V_t$ for any positive solution $c(s)$ of the
damped Riccati equation $\dot{c} = -2c^2 - c + (\frac{\alpha_\pi}{2} + \alpha_h - L_\pi)$. -/
theorem wfrPDE_strongConvexOn_of_riccati
    {V_π : E → ℝ} {V : ℝ → E → ℝ} {c : ℝ → ℝ} {α_π L_π α_h t : ℝ}
    (ht : 0 < t)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (hsc_H : StrongConvexOn Set.univ α_h (schrodingerPotential V_π))
    (hc_pos : ∀ s ∈ Set.Icc 0 t, 0 < c s)
    (hc_deriv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt c (-2 * (c s) ^ 2 - c s + wfrRateParam α_π α_h L_π) s)
    (h0_G : StrongConvexOn Set.univ (c 0) (fun x : E ↦ V 0 x - (1 / 2 : ℝ) * V_π x))
    (h_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (V s))
    (h_int : ∀ s ∈ Set.Icc 0 t, Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWFRGradientFlowPDE V_π (fun s ↦ logConcaveDensity (V s))) :
    StrongConvexOn Set.univ (α_π / 2 + c t) (V t) := by
  let Q : E → ℝ := fun x ↦ schrodingerKinetic V_π x + (1 / 2 : ℝ) * V_π x
  let C_t : ℝ → ℝ := fun s ↦ Real.log (logConcavePartition V_π) -
    ∫ y : E, Real.log (logConcaveDensity (V s) y / logConcaveDensity V_π y) *
      logConcaveDensity (V s) y ∂volume
  have hQ_mid : ∀ x y : E, (wfrRateParam α_π α_h L_π / 8) * ‖x - y‖ ^ 2 ≤
      (1 / 2 : ℝ) * Q x + (1 / 2 : ℝ) * Q y - Q ((1 / 2 : ℝ) • (x + y)) := fun x y ↦ by
    have hH := hsc_H.midpoint_le x y
    have hV_sc := hV_π.2.2.2.1.midpoint_le x y
    rw [← one_div] at hH hV_sc
    have hV_sm := midpoint_diff_le_of_hessian_le hV_π.2.2.1 hV_π.2.2.2.2 x y
    have hQ_eq (z : E) : Q z = schrodingerPotential V_π z - V_π z + (1 / 2 : ℝ) * V_π z := by
      dsimp only [Q]; rw [schrodingerPotential_apply]; ring
    rw [hQ_eq x, hQ_eq y, hQ_eq ((1 / 2 : ℝ) • (x + y)), wfrRateParam_def]; linarith
  have hZπ : 0 < logConcavePartition V_π := hV_π.2.2.2.1.logConcavePartition_pos hV_π.1
  have h_evol : ∀ s ∈ Set.Icc 0 t, ∀ x : E,
      let G : ℝ → E → ℝ := fun u y ↦ -Real.log (logConcaveDensity (V u) y) - (1 / 2 : ℝ) * V_π y
      HasDerivAt (fun u : ℝ ↦ G u x)
        (Δ (G s) x - ‖∇ (G s) x‖ ^ 2 - 1 * G s x + Q x + C_t s) s := by
    intro s hs x; dsimp only
    have hZs := logConcavePartition_pos_of_contDiff_integrable (h_c2 s hs) (h_int s hs)
    have hρs_pos := (logConcaveDensity_pos_of_pos_partition hZs x).1
    have hρπ_pos := (logConcaveDensity_pos_of_pos_partition hZπ x).1
    have hG_d := ((h_pde s hs.1 x).log hρs_pos.ne').neg.sub_const ((1 / 2 : ℝ) * V_π x)
    refine hG_d.congr_deriv ?_
    have hexp := neg_wassersteinFlowOp_div_eq hV_π.2.2.1 (h_c2 s hs) hZs x
    dsimp only at hexp
    have hfr :
        -(fisherRaoFlowOp V_π (logConcaveDensity (V s)) x / logConcaveDensity (V s) x) =
          Real.log (logConcaveDensity (V s) x / logConcaveDensity V_π x) -
            ∫ y : E, Real.log (logConcaveDensity (V s) y / logConcaveDensity V_π y) *
              logConcaveDensity (V s) y ∂volume := by
      rw [fisherRaoFlowOp_def, neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ hρs_pos.ne']
    have hlog_ratio : Real.log (logConcaveDensity (V s) x / logConcaveDensity V_π x) =
        -(-Real.log (logConcaveDensity (V s) x) - (1 / 2 : ℝ) * V_π x) +
          (1 / 2 : ℝ) * V_π x + Real.log (logConcavePartition V_π) := by
      rw [Real.log_div hρs_pos.ne' hρπ_pos.ne']
      linarith [(logConcaveDensity_pos_of_pos_partition hZπ x).2]
    rw [show -((wassersteinFlowOp V_π (logConcaveDensity (V s)) x +
        fisherRaoFlowOp V_π (logConcaveDensity (V s)) x) / logConcaveDensity (V s) x) =
      -(wassersteinFlowOp V_π (logConcaveDensity (V s)) x / logConcaveDensity (V s) x) +
        -(fisherRaoFlowOp V_π (logConcaveDensity (V s)) x / logConcaveDensity (V s) x) by ring,
      hexp, hfr, hlog_ratio]
    dsimp only [Q, C_t]; ring
  exact korevaar_parabolic_strongConvexOn ht zero_le_one hV_π.2.2.1
    hV_π.exists_grad_linear_bound hV_π.2.2.2.1 hQ_mid hc_pos
    (fun s hs ↦ (hc_deriv s hs).congr_deriv (by ring)) h0_G h_c2 h_int h_grad h_evol

/-- PDE-native Theorem 1: any classical solution
$\rho_s = \mathrm{logConcaveDensity}(V_s)$ of `SolvesWFRGradientFlowPDE` starting from
$(V_\pi, V_0)$ satisfying `WassersteinLogConcaveAssumptions` and the subcritical threshold
$(\alpha_h - L_\pi < 0 \implies (L_\pi - \alpha_h) / 2 < \alpha_\pi / 4)$ is
`wfrAlpha α_π α_d δ α_h L_π t`-strongly log-concave for all $t > 0$. -/
theorem wfrPDE_preserves_logConcave_uniform
    {V_π V_0 : E → ℝ} {V : ℝ → E → ℝ} {α_π L_π α_0 L_0 δ α_d α_h t : ℝ}
    (hass : WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h)
    (hη : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4) (ht : 0 < t)
    (hV0 : V 0 = V_0)
    (h_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (V s))
    (h_int : ∀ s ∈ Set.Icc 0 t, Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWFRGradientFlowPDE V_π (fun s ↦ logConcaveDensity (V s))) :
    StrongConvexOn Set.univ (wfrAlpha α_π α_d δ α_h L_π t) (V t) := by
  obtain ⟨hV_π, _, hδ0, _, hα_d, hsc_diff, _, _, hsc_H⟩ := hass
  have hα_π : 0 < α_π := hV_π.1
  set r : ℝ := wfrRateParam α_π α_h L_π
  set c₀ : ℝ := wfrCZero α_d δ α_π
  have hr : 0 < r := by
    by_cases hlt : α_h - L_π < 0
    · exact wfrRateParam_pos_of_lt hα_π hlt (hη hlt)
    · exact wfrRateParam_pos_of_nonneg hα_π (not_lt.mp hlt)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; rw [wfrCZero_def]; positivity
  have h0_G : StrongConvexOn Set.univ (riccatiSplitSol r c₀ 0)
      (fun x : E ↦ V 0 x - (1 / 2 : ℝ) * V_π x) := by
    rw [riccatiSplitSol_zero (by linarith)]
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq] at hsc_diff ⊢
    have hV_π_sc := strongConvexOn_univ_iff_convexOn_sub_norm_sq.mp hV_π.2.2.2.1
    have hsum := hsc_diff.add (hV_π_sc.smul (by positivity : 0 ≤ δ / 2))
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h2 := hsum.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [Pi.add_apply, smul_eq_mul] at h2
    have hid (w : E) : V 0 w - (1 / 2 : ℝ) * V_π w - (c₀ / 2) * ‖w‖ ^ 2 =
        (V_0 w - ((1 + δ) / 2) * V_π w - (α_d / 2) * ‖w‖ ^ 2) +
          (δ / 2) * (V_π w - (α_π / 2) * ‖w‖ ^ 2) := by
      rw [hV0]; dsimp only [c₀]; rw [wfrCZero_def]; ring
    dsimp only; rw [hid x, hid y, hid (a • x + b • y)]
    exact h2
  have hres := wfrPDE_strongConvexOn_of_riccati ht hV_π hsc_H
    (fun s hs ↦ riccatiSplitSol_pos hc₀ hr hs.1)
    (fun s hs ↦ hasDerivAt_riccatiSplitSol hc₀ hr hs.1)
    h0_G h_c2 h_int h_grad h_pde
  simpa only [wfrAlpha_def] using hres

end PDEApplications

end Papers.arxiv_2609_18118

end

end
