module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Laura Zinnel,
   "A Primal-Dual Level Set Method for Computing Geodesic Distances",
   arXiv:2601.23244 (v1), https://arxiv.org/abs/2601.23244.
   Original paper copyright (c) 2026 Hailiang Liu, Laura Zinnel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23244.VariationalOptimality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Planar Ergodic $O(1/k)$ Convergence Rate and General Lagrangian Extension

Formalization of Sections 5 and 6 of Liu and Zinnel (`arXiv:2601.23244v1`): planar level-set
function $\varphi(x) = \langle a, x\rangle$, Dirichlet Green's function representation and
$C^2([0, 1])$ regularity of $(1 - \tau_\gamma \partial_t^2)^{-1}$, explicit Green-operator
realization and sequence existence for implicit planar PDHG, block-metric positive definiteness
and polarization, exact three-term Lagrangian difference, one-step descent, ergodic $O(1/k)$
rate under $\tau_\lambda \tau_\gamma \|a\|^2 < 1$ (Theorem 8), stationary and non-stationary
witnesses, and the general Lagrangian PDHG formulation of Section 6.

## Main declarations

- `Papers.arxiv_2601_23244.planarLevelSet`, `Papers.arxiv_2601_23244.planarGreenFunction`,
  `Papers.arxiv_2601_23244.gradient_planarLevelSet`,
  `Papers.arxiv_2601_23244.planarGreenIntegral`,
  `Papers.arxiv_2601_23244.planarGreenIntegral_zero`,
  `Papers.arxiv_2601_23244.planarGreenIntegral_one`,
  `Papers.arxiv_2601_23244.planarGreenIntegral_ode`,
  `Papers.arxiv_2601_23244.contDiffOn_planarGreenIntegral`,
  `Papers.arxiv_2601_23244.planarGreenFunctionRepaired`,
  `Papers.arxiv_2601_23244.planarGreenIntegralRepaired`,
  `Papers.arxiv_2601_23244.planarGreenIntegralRepaired_zero`,
  `Papers.arxiv_2601_23244.planarGreenIntegralRepaired_one`,
  `Papers.arxiv_2601_23244.contDiffOn_planarGreenIntegralRepaired`,
  `Papers.arxiv_2601_23244.planarGreenIntegralRepaired_ode`: planar level-set function,
  Dirichlet Green's function, $C^2([0, 1])$ regularity, and repaired Green operator solving
  $(1 - \tau_\gamma\partial_t^2)u = f$ on $[0, 1]$.
- `Papers.arxiv_2601_23244.IsPlanarImplicitPdhgStep`,
  `Papers.arxiv_2601_23244.planarImplicitPdhgStep_rewrite`,
  `Papers.arxiv_2601_23244.planarImplicitPdhgNext`,
  `Papers.arxiv_2601_23244.isPlanarImplicitPdhgStep_planarImplicitPdhgNext`,
  `Papers.arxiv_2601_23244.exists_isPlanarImplicitPdhgStep_seq`,
  `Papers.arxiv_2601_23244.pdhgMetricInner`, `Papers.arxiv_2601_23244.pdhgMetricNormSq`,
  `Papers.arxiv_2601_23244.pdhgMetricNormSq_nonneg`,
  `Papers.arxiv_2601_23244.pdhgMetricInner_polarization`: implicit-diffusion planar PDHG step,
  Green-operator next-iterate map and sequence existence, and block-metric positive definiteness
  and polarization.
- `Papers.arxiv_2601_23244.planar_regLagrangian_sub_identity`,
  `Papers.arxiv_2601_23244.planar_pdhg_one_step_descent`,
  `Papers.arxiv_2601_23244.ergodicDualAvg`, `Papers.arxiv_2601_23244.ergodicPrimalAvg`,
  `Papers.arxiv_2601_23244.planar_regLagrangian_ergodic_le`,
  `Papers.arxiv_2601_23244.planar_pdhg_ergodic_convergence`,
  `Papers.arxiv_2601_23244.planar_pdhg_ergodic_convergence_from_init`,
  `Papers.arxiv_2601_23244.planar_pdhg_ergodic_convergence_horizontal_plane`,
  `Papers.arxiv_2601_23244.planar_pdhg_ergodic_convergence_nonstationary_witness`: three-term
  Lagrangian difference, one-step descent, Jensen ergodic bound, $O(1/k)$ convergence theorem
  with sequence existence from initial data, and stationary/non-stationary horizontal-plane
  witnesses.
- `Papers.arxiv_2601_23244.generalGeodesicLagrangian`,
  `Papers.arxiv_2601_23244.lagrangianEulerLagrange`,
  `Papers.arxiv_2601_23244.lagrangianEulerLagrange_kinetic`,
  `Papers.arxiv_2601_23244.generalLagrangianPdhgPrimalStep`,
  `Papers.arxiv_2601_23244.generalLagrangianPdhgStep`,
  `Papers.arxiv_2601_23244.generalLagrangianPdhgStep_kinetic_eq_pdhgStep`: general Lagrangian
  saddle-point functional, Euler-Lagrange operator, regularized PDHG iteration from Section 6,
  and reduction to `pdhgStep` for kinetic energy.

## Source correspondence

- Section 5 (`ll. 951–976`): `Papers.arxiv_2601_23244.planarLevelSet`,
  `Papers.arxiv_2601_23244.planarGreenFunction`,
  `Papers.arxiv_2601_23244.gradient_planarLevelSet`,
  `Papers.arxiv_2601_23244.planarGreenIntegral`,
  `Papers.arxiv_2601_23244.planarGreenIntegral_zero`,
  `Papers.arxiv_2601_23244.planarGreenIntegral_one`,
  `Papers.arxiv_2601_23244.planarGreenIntegral_ode`,
  `Papers.arxiv_2601_23244.contDiffOn_planarGreenIntegral`,
  `Papers.arxiv_2601_23244.planarGreenFunctionRepaired`,
  `Papers.arxiv_2601_23244.planarGreenIntegralRepaired`,
  `Papers.arxiv_2601_23244.planarGreenIntegralRepaired_zero`,
  `Papers.arxiv_2601_23244.planarGreenIntegralRepaired_one`,
  `Papers.arxiv_2601_23244.contDiffOn_planarGreenIntegralRepaired`,
  `Papers.arxiv_2601_23244.planarGreenIntegralRepaired_ode`.
- Section 5, Theorem 8 (`ll. 978–1065`): `Papers.arxiv_2601_23244.IsPlanarImplicitPdhgStep`,
  `Papers.arxiv_2601_23244.planarImplicitPdhgStep_rewrite`,
  `Papers.arxiv_2601_23244.planarImplicitPdhgNext`,
  `Papers.arxiv_2601_23244.isPlanarImplicitPdhgStep_planarImplicitPdhgNext`,
  `Papers.arxiv_2601_23244.exists_isPlanarImplicitPdhgStep_seq`,
  `Papers.arxiv_2601_23244.pdhgMetricInner`, `Papers.arxiv_2601_23244.pdhgMetricNormSq`,
  `Papers.arxiv_2601_23244.pdhgMetricNormSq_nonneg`,
  `Papers.arxiv_2601_23244.pdhgMetricInner_polarization`,
  `Papers.arxiv_2601_23244.planar_regLagrangian_sub_identity`,
  `Papers.arxiv_2601_23244.planar_pdhg_one_step_descent`,
  `Papers.arxiv_2601_23244.ergodicDualAvg`, `Papers.arxiv_2601_23244.ergodicPrimalAvg`,
  `Papers.arxiv_2601_23244.planar_regLagrangian_ergodic_le`,
  `Papers.arxiv_2601_23244.planar_pdhg_ergodic_convergence`,
  `Papers.arxiv_2601_23244.planar_pdhg_ergodic_convergence_from_init`,
  `Papers.arxiv_2601_23244.planar_pdhg_ergodic_convergence_horizontal_plane`,
  `Papers.arxiv_2601_23244.planar_pdhg_ergodic_convergence_nonstationary_witness`.
- Section 6 (`ll. 1079–1093`): `Papers.arxiv_2601_23244.generalGeodesicLagrangian`,
  `Papers.arxiv_2601_23244.lagrangianEulerLagrange`,
  `Papers.arxiv_2601_23244.lagrangianEulerLagrange_kinetic`,
  `Papers.arxiv_2601_23244.generalLagrangianPdhgPrimalStep`,
  `Papers.arxiv_2601_23244.generalLagrangianPdhgStep`,
  `Papers.arxiv_2601_23244.generalLagrangianPdhgStep_kinetic_eq_pdhgStep`.

## Formalization Notes

- Section 5 (`ll. 966–976`, `arXiv:2601.23244v1`): for the Dirichlet problem
  $(1 - \tau_\gamma\partial_t^2)u = f$ on $(0, 1)$, the paper writes
  $u(t) = \int_0^1 G(t, s) f(s)\,ds$ with prefactor
  $\sqrt{\tau_\gamma}/\sinh(1/\sqrt{\tau_\gamma})$, which carries an extra factor of $\tau_\gamma$
  so that $u - \tau_\gamma\ddot{u} = \tau_\gamma f$
  (`Papers.arxiv_2601_23244.planarGreenIntegral_ode`). Rescaling by $\tau_\gamma^{-1}$
  (`Papers.arxiv_2601_23244.planarGreenFunctionRepaired`,
  `Papers.arxiv_2601_23244.planarGreenIntegralRepaired`) yields
  $u_{\mathrm{rep}} - \tau_\gamma\ddot{u}_{\mathrm{rep}} = f$ on $[0, 1]$
  (`Papers.arxiv_2601_23244.planarGreenIntegralRepaired_ode`).
-/

@[expose] public section

namespace Papers.arxiv_2601_23244

open EuclideanGeometry Filter MeasureTheory Set
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 5.1: Planar level-set function and Dirichlet Green's function -/

/-- Planar level-set function $\varphi(x) = \langle a, x\rangle$ on $\mathbb{R}^3$ with normal
vector $a \in \mathbb{R}^3$ (Section 5). -/
noncomputable def planarLevelSet (a x : ℝ³) : ℝ := ⟪a, x⟫_ℝ
lemma planarLevelSet_def (a x : ℝ³) : planarLevelSet a x = ⟪a, x⟫_ℝ := rfl
@[simp, grind =]
lemma planarLevelSet_apply (a x : ℝ³) : planarLevelSet a x = ⟪a, x⟫_ℝ := rfl

/-- The gradient of `planarLevelSet a` at every $x \in \mathbb{R}^3$ is $a$. -/
@[simp]
theorem gradient_planarLevelSet (a x : ℝ³) : gradient (planarLevelSet a) x = a := by
  have hfd : HasFDerivAt (planarLevelSet a) (InnerProductSpace.toDual ℝ ℝ³ a) x := by
    rw [show planarLevelSet a = fun w ↦ ⟪a, w⟫_ℝ from rfl]
    exact (innerSL ℝ a).hasFDerivAt.congr_fderiv
      (by ext v; simp [InnerProductSpace.toDual_apply_apply])
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- Green's function $G(t, s)$ for $(1 - \tau_\gamma \partial_t^2)$ with zero Dirichlet boundary
conditions on $[0, 1]$ (Section 5):
$G(t, s) = \frac{\sqrt{\tau_\gamma}}{\sinh(1/\sqrt{\tau_\gamma})}
\sinh((1 - s)/\sqrt{\tau_\gamma})\sinh(t/\sqrt{\tau_\gamma})$
for $t \le s$, and symmetric for $s < t$. -/
noncomputable def planarGreenFunction (τGam t s : ℝ) : ℝ :=
  (Real.sqrt τGam / Real.sinh (1 / Real.sqrt τGam)) *
    if t ≤ s then Real.sinh ((1 - s) / Real.sqrt τGam) * Real.sinh (t / Real.sqrt τGam)
    else Real.sinh (s / Real.sqrt τGam) * Real.sinh ((1 - t) / Real.sqrt τGam)
lemma planarGreenFunction_def (τGam t s : ℝ) :
    planarGreenFunction τGam t s =
      (Real.sqrt τGam / Real.sinh (1 / Real.sqrt τGam)) *
        if t ≤ s then Real.sinh ((1 - s) / Real.sqrt τGam) * Real.sinh (t / Real.sqrt τGam)
        else Real.sinh (s / Real.sqrt τGam) * Real.sinh ((1 - t) / Real.sqrt τGam) := rfl

/-- Symmetry $G(t, s) = G(s, t)$ of `planarGreenFunction`. -/
theorem planarGreenFunction_symm (τGam t s : ℝ) :
    planarGreenFunction τGam t s = planarGreenFunction τGam s t := by
  rw [planarGreenFunction_def, planarGreenFunction_def]
  congr 1
  split_ifs with h1 h2
  · have hts : t = s := le_antisymm h1 h2
    simp [hts]
  · exact mul_comm _ _
  · exact mul_comm _ _
  · linarith

/-- Zero left boundary condition $G(0, s) = 0$ for `planarGreenFunction` when $0 \le s$. -/
@[simp]
theorem planarGreenFunction_zero_left (τGam : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    planarGreenFunction τGam 0 s = 0 := by
  simp [planarGreenFunction_def, hs]

/-- Zero right boundary condition $G(1, s) = 0$ for `planarGreenFunction` when $s \le 1$. -/
@[simp]
theorem planarGreenFunction_one_left (τGam : ℝ) {s : ℝ} (hs : s ≤ 1) :
    planarGreenFunction τGam 1 s = 0 := by
  rw [planarGreenFunction_def]
  split_ifs with hs1
  · have h1s : s = 1 := le_antisymm hs hs1
    simp [h1s]
  · simp

/-- Green's operator $(1 - \tau_\gamma \partial_t^2)^{-1} f(t) = \int_0^1 G(t, s) f(s)\,ds$. -/
noncomputable def planarGreenIntegral (τGam : ℝ) (f : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  ∫ s in (0 : ℝ)..1, planarGreenFunction τGam t s • f s
lemma planarGreenIntegral_def (τGam : ℝ) (f : ℝ → ℝ³) (t : ℝ) :
    planarGreenIntegral τGam f t = ∫ s in (0 : ℝ)..1, planarGreenFunction τGam t s • f s := rfl

/-- Boundary value `planarGreenIntegral τGam f 0 = 0`. -/
@[simp]
theorem planarGreenIntegral_zero (τGam : ℝ) (f : ℝ → ℝ³) :
    planarGreenIntegral τGam f 0 = 0 := by
  rw [planarGreenIntegral_def]
  have h0 : ∫ s in (0 : ℝ)..1, planarGreenFunction τGam 0 s • f s =
      ∫ _ in (0 : ℝ)..1, (0 : ℝ³) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      simp [planarGreenFunction_zero_left τGam hs.1]
  rw [h0, intervalIntegral.integral_zero]

/-- Boundary value `planarGreenIntegral τGam f 1 = 0`. -/
@[simp]
theorem planarGreenIntegral_one (τGam : ℝ) (f : ℝ → ℝ³) :
    planarGreenIntegral τGam f 1 = 0 := by
  rw [planarGreenIntegral_def]
  have h0 : ∫ s in (0 : ℝ)..1, planarGreenFunction τGam 1 s • f s =
      ∫ _ in (0 : ℝ)..1, (0 : ℝ³) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      simp [planarGreenFunction_one_left τGam hs.2]
  rw [h0, intervalIntegral.integral_zero]

private theorem planarGreenIntegral_contDiffOn_and_ode {τGam : ℝ} (hτ : 0 < τGam) {f : ℝ → ℝ³}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContDiffOn ℝ 2 (planarGreenIntegral τGam f) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        planarGreenIntegral τGam f t - τGam • curveAccel (planarGreenIntegral τGam f) t =
          τGam • f t := by
  have hsq_pos : 0 < Real.sqrt τGam := Real.sqrt_pos.mpr hτ
  set r : ℝ := 1 / Real.sqrt τGam
  have hr_pos : 0 < r := one_div_pos.mpr hsq_pos
  have hsinh_r : Real.sinh r ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hr_pos)
  set c : ℝ := Real.sqrt τGam / Real.sinh r
  have hc_prod : c * r * Real.sinh r = 1 := by
    dsimp only [c, r]
    field_simp [hsq_pos.ne', hsinh_r]
  have hr_sq : r ^ 2 * τGam = 1 := by
    dsimp only [r]
    rw [one_div, inv_pow, Real.sq_sqrt hτ.le, inv_mul_cancel₀ hτ.ne']
  let f₀ : ℝ → ℝ³ := fun s ↦ f (max 0 (min 1 s))
  have hf₀_cont : Continuous f₀ :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hf₀_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, f₀ s = f s := fun s hs ↦ by
    dsimp only [f₀]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let g₁ : ℝ → ℝ³ := fun s ↦ Real.sinh (r * s) • f₀ s
  let g₂ : ℝ → ℝ³ := fun s ↦ Real.sinh (r * (1 - s)) • f₀ s
  have hg₁_cont : Continuous g₁ :=
    (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).smul hf₀_cont
  have hg₂_cont : Continuous g₂ :=
    (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
      hf₀_cont
  let I₁ : ℝ → ℝ³ := fun x ↦ ∫ s in (0 : ℝ)..x, g₁ s
  let I₂ : ℝ → ℝ³ := fun x ↦ ∫ s in x..(1 : ℝ), g₂ s
  have hI₁_d : ∀ x : ℝ, HasDerivAt I₁ (g₁ x) x := fun x ↦
    (hg₁_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hI₂_d : ∀ x : ℝ, HasDerivAt I₂ (-g₂ x) x := fun x ↦ by
    have h := (hg₂_cont.integral_hasStrictDerivAt 1 x).hasDerivAt
    have heq : I₂ = fun y ↦ -∫ s in (1 : ℝ)..y, g₂ s :=
      funext fun y ↦ intervalIntegral.integral_symm 1 y
    rw [heq]
    exact h.neg
  let u : ℝ → ℝ³ := fun x ↦
    (c * Real.sinh (r * (1 - x))) • I₁ x + (c * Real.sinh (r * x)) • I₂ x
  have hu_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, planarGreenIntegral τGam f x = u x := fun x hx ↦ by
    rw [planarGreenIntegral_def]
    have hG_cont : Continuous (fun s ↦ planarGreenFunction τGam x s • f₀ s) := by
      have hpiece : Continuous (fun s ↦
          if x ≤ s then Real.sinh ((1 - s) / Real.sqrt τGam) * Real.sinh (x / Real.sqrt τGam)
          else Real.sinh (s / Real.sqrt τGam) * Real.sinh ((1 - x) / Real.sqrt τGam)) :=
        Continuous.if_le
          (hf' := (Real.continuous_sinh.comp ((continuous_const.sub continuous_id).div_const _)).mul
            continuous_const)
          (hg' := (Real.continuous_sinh.comp (continuous_id.div_const _)).mul continuous_const)
          (hf := continuous_const) (hg := continuous_id)
          (hfg := fun s (hxs : x = s) ↦ by rw [hxs, mul_comm])
      exact (continuous_const.mul hpiece).smul hf₀_cont
    have hcongr0 : ∫ s in (0 : ℝ)..1, planarGreenFunction τGam x s • f s =
        ∫ s in (0 : ℝ)..1, planarGreenFunction τGam x s • f₀ s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        rw [hf₀_eq s hs]
    rw [hcongr0, ← intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable 0 x) (hG_cont.intervalIntegrable x 1)]
    have hleft : ∫ s in (0 : ℝ)..x, planarGreenFunction τGam x s • f₀ s =
        (c * Real.sinh (r * (1 - x))) • I₁ x := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx.1] at hs; dsimp only [g₁]; rw [smul_smul]; congr 1
      simp only [planarGreenFunction_def, c, r, div_eq_mul_inv]
      split_ifs with hxs
      · rw [← le_antisymm hxs hs.2]; ring_nf
      · ring_nf
    have hright : ∫ s in x..(1 : ℝ), planarGreenFunction τGam x s • f₀ s =
        (c * Real.sinh (r * x)) • I₂ x := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx.2] at hs; dsimp only [g₂]; rw [smul_smul]; congr 1
      simp only [planarGreenFunction_def, hs.1, ↓reduceIte, c, r, div_eq_mul_inv]; ring_nf
    rw [hleft, hright]
  have hlin1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ r * (1 - y)) (-r) x := fun x ↦ by
    simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul r
  have hlin2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ r * y) r x := fun x ↦ by
    simpa using (hasDerivAt_id' x).const_mul r
  let u' : ℝ → ℝ³ := fun x ↦
    (-c * r * Real.cosh (r * (1 - x))) • I₁ x + (c * r * Real.cosh (r * x)) • I₂ x
  have hu_d1 : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    have ha : HasDerivAt (fun y : ℝ ↦ c * Real.sinh (r * (1 - y)))
        (-c * r * Real.cosh (r * (1 - x))) x :=
      (((Real.hasDerivAt_sinh _).comp x (hlin1 x)).const_mul c).congr_deriv (by ring)
    have hb : HasDerivAt (fun y : ℝ ↦ c * Real.sinh (r * y))
        (c * r * Real.cosh (r * x)) x :=
      (((Real.hasDerivAt_sinh _).comp x (hlin2 x)).const_mul c).congr_deriv (by ring)
    refine ((ha.smul (hI₁_d x)).add (hb.smul (hI₂_d x))).congr_deriv ?_
    dsimp only [u', g₁, g₂]
    rw [smul_smul, smul_neg, smul_smul,
      show c * Real.sinh (r * (1 - x)) * Real.sinh (r * x) =
        c * Real.sinh (r * x) * Real.sinh (r * (1 - x)) by ring]
    abel
  let u'' : ℝ → ℝ³ := fun x ↦ (r ^ 2) • u x - (c * r * Real.sinh r) • f₀ x
  have hu_d2 : ∀ x : ℝ, HasDerivAt u' (u'' x) x := fun x ↦ by
    have ha : HasDerivAt (fun y : ℝ ↦ -c * r * Real.cosh (r * (1 - y)))
        (c * r ^ 2 * Real.sinh (r * (1 - x))) x :=
      (((Real.hasDerivAt_cosh _).comp x (hlin1 x)).const_mul (-c * r)).congr_deriv (by ring)
    have hb : HasDerivAt (fun y : ℝ ↦ c * r * Real.cosh (r * y))
        (c * r ^ 2 * Real.sinh (r * x)) x :=
      (((Real.hasDerivAt_cosh _).comp x (hlin2 x)).const_mul (c * r)).congr_deriv (by ring)
    refine ((ha.smul (hI₁_d x)).add (hb.smul (hI₂_d x))).congr_deriv ?_
    dsimp only [u'', u, g₁, g₂]
    rw [smul_smul, smul_neg, smul_smul, smul_add, smul_smul, smul_smul]
    have hsinh_id : Real.sinh (r * (1 - x)) * Real.cosh (r * x) +
        Real.cosh (r * (1 - x)) * Real.sinh (r * x) = Real.sinh r := by
      have h := Real.sinh_add (r * (1 - x)) (r * x)
      rw [show r * (1 - x) + r * x = r by ring] at h; linarith
    have hcoeff_f : (-c * r * Real.cosh (r * (1 - x)) * Real.sinh (r * x) -
        c * r * Real.cosh (r * x) * Real.sinh (r * (1 - x))) = -(c * r * Real.sinh r) := by
      have hfac : -c * r * Real.cosh (r * (1 - x)) * Real.sinh (r * x) -
          c * r * Real.cosh (r * x) * Real.sinh (r * (1 - x)) =
          -(c * r * (Real.sinh (r * (1 - x)) * Real.cosh (r * x) +
            Real.cosh (r * (1 - x)) * Real.sinh (r * x))) := by ring
      rw [hfac, hsinh_id]
    have h1 : (c * r ^ 2 * Real.sinh (r * (1 - x))) • I₁ x +
        (c * r ^ 2 * Real.sinh (r * x)) • I₂ x =
        (r ^ 2 * (c * Real.sinh (r * (1 - x)))) • I₁ x +
        (r ^ 2 * (c * Real.sinh (r * x))) • I₂ x := by
      congr 1 <;> congr 1 <;> ring
    rw [add_add_add_comm, h1, ← sub_eq_add_neg, ← sub_smul, hcoeff_f, neg_smul, sub_eq_add_neg,
      add_comm, ← sub_eq_add_neg]
  have hu_diff : Differentiable ℝ u := fun x ↦ (hu_d1 x).differentiableAt
  have hu'_diff : Differentiable ℝ u' := fun x ↦ (hu_d2 x).differentiableAt
  have hu''_cont : Continuous u'' :=
    ((continuous_const (y := r ^ 2)).smul hu_diff.continuous).sub
      ((continuous_const (y := c * r * Real.sinh r)).smul hf₀_cont)
  have hu'_C1 : ContDiff ℝ 1 u' :=
    contDiff_one_iff_deriv.mpr ⟨hu'_diff, by
      rwa [show deriv u' = u'' from funext fun x ↦ (hu_d2 x).deriv]⟩
  have hu_C2 : ContDiff ℝ 2 u :=
    (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hu_diff, fun h ↦ absurd h (by decide), by
      rwa [show deriv u = u' from funext fun x ↦ (hu_d1 x).deriv]⟩
  refine ⟨hu_C2.contDiffOn.congr hu_eq, fun t ht ↦ ?_⟩
  have hvel_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      curveVel (planarGreenIntegral τGam f) s = curveVel u s := fun s hs ↦
    derivWithin_congr hu_eq (hu_eq s hs)
  have hacc_eq : curveAccel (planarGreenIntegral τGam f) t = u'' t := by
    rw [curveAccel_def, derivWithin_congr hvel_eq (hvel_eq t ht), ← curveAccel_def,
      curveAccel_eq_deriv_deriv_of_contDiff ht hu_C2,
      show deriv u = u' from funext fun x ↦ (hu_d1 x).deriv, (hu_d2 t).deriv]
  rw [hu_eq t ht, hacc_eq]
  dsimp only [u'']
  rw [smul_sub, smul_smul, smul_smul, mul_comm τGam (r ^ 2), hr_sq, one_smul,
    mul_comm τGam (c * r * Real.sinh r), hc_prod, one_mul, hf₀_eq t ht, sub_sub_cancel]

/-- Differential equation $(1 - \tau_\gamma \partial_t^2) u(t) = \tau_\gamma f(t)$ on $(0, 1)$ for
$u(t) = \mathrm{planarGreenIntegral}\,\tau_\gamma\,f\,t$ when $\tau_\gamma > 0$ and
$f \in C^0([0, 1]; \mathbb{R}^3)$ (Section 5; note the factor of $\tau_\gamma$ from the
prefactor $\sqrt{\tau_\gamma}/\sinh(1/\sqrt{\tau_\gamma})$ in $G(t, s)$). -/
theorem planarGreenIntegral_ode {τGam : ℝ} (hτ : 0 < τGam) {f : ℝ → ℝ³}
    (hf : ContinuousOn f (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    planarGreenIntegral τGam f t - τGam • curveAccel (planarGreenIntegral τGam f) t =
      τGam • f t :=
  (planarGreenIntegral_contDiffOn_and_ode hτ hf).2 t (Ioo_subset_Icc_self ht)

/-- Regularity `ContDiffOn ℝ 2 (planarGreenIntegral τGam f) (Set.Icc 0 1)` for $\tau_\gamma > 0$
and $f \in C^0([0, 1]; \mathbb{R}^3)$. -/
theorem contDiffOn_planarGreenIntegral {τGam : ℝ} (hτ : 0 < τGam) {f : ℝ → ℝ³}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContDiffOn ℝ 2 (planarGreenIntegral τGam f) (Set.Icc 0 1) :=
  (planarGreenIntegral_contDiffOn_and_ode hτ hf).1

/-- Normalized Dirichlet Green's function $G_{\mathrm{rep}}(t, s) = \tau_\gamma^{-1} G(t, s)$
for $(1 - \tau_\gamma \partial_t^2)^{-1}$ on $[0, 1]$ (Section 5). -/
noncomputable def planarGreenFunctionRepaired (τGam t s : ℝ) : ℝ :=
  τGam⁻¹ * planarGreenFunction τGam t s
lemma planarGreenFunctionRepaired_def (τGam t s : ℝ) :
    planarGreenFunctionRepaired τGam t s = τGam⁻¹ * planarGreenFunction τGam t s := rfl
@[simp, grind =]
lemma planarGreenFunctionRepaired_apply (τGam t s : ℝ) :
    planarGreenFunctionRepaired τGam t s = τGam⁻¹ * planarGreenFunction τGam t s := rfl

/-- Normalized Dirichlet Green's operator
$(1 - \tau_\gamma \partial_t^2)^{-1} f(t) = \tau_\gamma^{-1} \int_0^1 G(t, s) f(s)\,ds$. -/
noncomputable def planarGreenIntegralRepaired (τGam : ℝ) (f : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  τGam⁻¹ • planarGreenIntegral τGam f t
lemma planarGreenIntegralRepaired_def (τGam : ℝ) (f : ℝ → ℝ³) (t : ℝ) :
    planarGreenIntegralRepaired τGam f t = τGam⁻¹ • planarGreenIntegral τGam f t := rfl
@[simp, grind =]
lemma planarGreenIntegralRepaired_apply (τGam : ℝ) (f : ℝ → ℝ³) (t : ℝ) :
    planarGreenIntegralRepaired τGam f t = τGam⁻¹ • planarGreenIntegral τGam f t := rfl

/-- Boundary value `planarGreenIntegralRepaired τGam f 0 = 0`. -/
theorem planarGreenIntegralRepaired_zero (τGam : ℝ) (f : ℝ → ℝ³) :
    planarGreenIntegralRepaired τGam f 0 = 0 := by
  simp

/-- Boundary value `planarGreenIntegralRepaired τGam f 1 = 0`. -/
theorem planarGreenIntegralRepaired_one (τGam : ℝ) (f : ℝ → ℝ³) :
    planarGreenIntegralRepaired τGam f 1 = 0 := by
  simp

/-- Regularity `ContDiffOn ℝ 2 (planarGreenIntegralRepaired τGam f) (Set.Icc 0 1)` for
$\tau_\gamma > 0$ and $f \in C^0([0, 1]; \mathbb{R}^3)$. -/
theorem contDiffOn_planarGreenIntegralRepaired {τGam : ℝ} (hτ : 0 < τGam) {f : ℝ → ℝ³}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContDiffOn ℝ 2 (planarGreenIntegralRepaired τGam f) (Set.Icc 0 1) :=
  (contDiffOn_const (c := τGam⁻¹)).smul (contDiffOn_planarGreenIntegral hτ hf)

/-- Differential equation $(1 - \tau_\gamma \partial_t^2) u_{\mathrm{rep}}(t) = f(t)$ on $[0, 1]$
for $u_{\mathrm{rep}} = \mathrm{planarGreenIntegralRepaired}\,\tau_\gamma\,f$ when
$\tau_\gamma > 0$ and $f \in C^0([0, 1]; \mathbb{R}^3)$. -/
theorem planarGreenIntegralRepaired_ode {τGam : ℝ} (hτ : 0 < τGam) {f : ℝ → ℝ³}
    (hf : ContinuousOn f (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    planarGreenIntegralRepaired τGam f t -
      τGam • curveAccel (planarGreenIntegralRepaired τGam f) t = f t := by
  have hacc : curveAccel (planarGreenIntegralRepaired τGam f) t =
      τGam⁻¹ • curveAccel (planarGreenIntegral τGam f) t :=
    curveAccel_smul τGam⁻¹ ht (contDiffOn_planarGreenIntegral hτ hf)
  rw [planarGreenIntegralRepaired_apply, hacc, smul_smul, mul_comm τGam τGam⁻¹,
    ← smul_smul, ← smul_sub, (planarGreenIntegral_contDiffOn_and_ode hτ hf).2 t ht,
    smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]

/-! ### Section 5.2: Implicit planar PDHG scheme, PDHG block metric, and $O(1/k)$ convergence -/

/-- One step of the implicit-diffusion planar PDHG scheme at $\omega = 1$ with fixed endpoints
$\gamma(0) = \gamma_{\mathrm{next}}(0) = p$ and $\gamma(1) = \gamma_{\mathrm{next}}(1) = q$
(Section 5):
$\lambda_{k+1} = \lambda_k + \tau_\lambda(\langle a, \gamma_k\rangle - \varepsilon\lambda_{k+1})$
and
$\gamma_{k+1} = \gamma_k - \tau_\gamma(-\ddot{\gamma}_{k+1} + (2\lambda_{k+1} - \lambda_k)a)$. -/
def IsPlanarImplicitPdhgStep (a : ℝ³) (ε τLam τGam : ℝ) (p q : ℝ³)
    (lam lamNext : ℝ → ℝ) (γ γNext : ℝ → ℝ³) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ γNext 0 = p ∧ γNext 1 = q ∧
    ContinuousOn lam (Set.Icc 0 1) ∧ ContinuousOn lamNext (Set.Icc 0 1) ∧
    ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧ ContDiffOn ℝ 2 γNext (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      lamNext t = lam t + τLam * (⟪a, γ t⟫_ℝ - ε * lamNext t) ∧
        γNext t = γ t - τGam • (-curveAccel γNext t + (2 * lamNext t - lam t) • a)
lemma isPlanarImplicitPdhgStep_def (a : ℝ³) (ε τLam τGam : ℝ) (p q : ℝ³)
    (lam lamNext : ℝ → ℝ) (γ γNext : ℝ → ℝ³) :
    IsPlanarImplicitPdhgStep a ε τLam τGam p q lam lamNext γ γNext =
      (γ 0 = p ∧ γ 1 = q ∧ γNext 0 = p ∧ γNext 1 = q ∧
        ContinuousOn lam (Set.Icc 0 1) ∧ ContinuousOn lamNext (Set.Icc 0 1) ∧
        ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧ ContDiffOn ℝ 2 γNext (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          lamNext t = lam t + τLam * (⟪a, γ t⟫_ℝ - ε * lamNext t) ∧
            γNext t = γ t - τGam • (-curveAccel γNext t + (2 * lamNext t - lam t) • a)) := rfl
@[simp, grind =]
lemma isPlanarImplicitPdhgStep_iff {a : ℝ³} {ε τLam τGam : ℝ} {p q : ℝ³}
    {lam lamNext : ℝ → ℝ} {γ γNext : ℝ → ℝ³} :
    IsPlanarImplicitPdhgStep a ε τLam τGam p q lam lamNext γ γNext ↔
      γ 0 = p ∧ γ 1 = q ∧ γNext 0 = p ∧ γNext 1 = q ∧
        ContinuousOn lam (Set.Icc 0 1) ∧ ContinuousOn lamNext (Set.Icc 0 1) ∧
        ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧ ContDiffOn ℝ 2 γNext (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          lamNext t = lam t + τLam * (⟪a, γ t⟫_ℝ - ε * lamNext t) ∧
            γNext t = γ t - τGam • (-curveAccel γNext t + (2 * lamNext t - lam t) • a) := Iff.rfl

/-- Algebraic variational-derivative rewrite of `IsPlanarImplicitPdhgStep` (Section 5):
$\frac{\lambda_k - \lambda_{k+1}}{\tau_\lambda} + \langle a, \gamma_k - \gamma_{k+1}\rangle
= \varepsilon\lambda_{k+1} - \langle a, \gamma_{k+1}\rangle$ and
$\tau_\gamma^{-1}(\gamma_k - \gamma_{k+1}) + (\lambda_k - \lambda_{k+1})a
= -\ddot{\gamma}_{k+1} + \lambda_{k+1}a$. -/
theorem planarImplicitPdhgStep_rewrite {a : ℝ³} {ε τLam τGam : ℝ}
    (hτLam : τLam ≠ 0) (hτGam : τGam ≠ 0) {p q : ℝ³} {lam lamNext : ℝ → ℝ} {γ γNext : ℝ → ℝ³}
    (hstep : IsPlanarImplicitPdhgStep a ε τLam τGam p q lam lamNext γ γNext)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (lam t - lamNext t) / τLam + ⟪a, γ t - γNext t⟫_ℝ = ε * lamNext t - ⟪a, γNext t⟫_ℝ ∧
      τGam⁻¹ • (γ t - γNext t) + (lam t - lamNext t) • a =
        -curveAccel γNext t + lamNext t • a := by
  obtain ⟨h1, h2⟩ := (isPlanarImplicitPdhgStep_iff.mp hstep).2.2.2.2.2.2.2.2 t ht
  refine ⟨?_, ?_⟩
  · have h1' : lam t - lamNext t = τLam * (ε * lamNext t - ⟪a, γ t⟫_ℝ) := by linarith
    have hdiv : (lam t - lamNext t) / τLam = ε * lamNext t - ⟪a, γ t⟫_ℝ := by
      rw [h1', mul_div_cancel_left₀ _ hτLam]
    rw [hdiv, inner_sub_right]
    ring
  · have hsmul : τGam⁻¹ • (γ t - γNext t) = -curveAccel γNext t + (2 * lamNext t - lam t) • a := by
      rw [h2, sub_sub_self, smul_smul, inv_mul_cancel₀ hτGam, one_smul]
    rw [hsmul]
    module

/-- Inner product induced by the PDHG block matrix
$A = \begin{bmatrix} \tau_\lambda^{-1} & a^\top \\ a & \tau_\gamma^{-1} I_3 \end{bmatrix}$
on $L^2([0, 1]; \mathbb{R} \times \mathbb{R}^3)$ (Section 5). -/
noncomputable def pdhgMetricInner (a : ℝ³) (τLam τGam : ℝ)
    (ξ η : (ℝ → ℝ) × (ℝ → ℝ³)) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    ((1 / τLam) * (ξ.1 t * η.1 t) + ξ.1 t * ⟪a, η.2 t⟫_ℝ +
      η.1 t * ⟪a, ξ.2 t⟫_ℝ + (1 / τGam) * ⟪ξ.2 t, η.2 t⟫_ℝ)
lemma pdhgMetricInner_def (a : ℝ³) (τLam τGam : ℝ) (ξ η : (ℝ → ℝ) × (ℝ → ℝ³)) :
    pdhgMetricInner a τLam τGam ξ η =
      ∫ t in (0 : ℝ)..1,
        ((1 / τLam) * (ξ.1 t * η.1 t) + ξ.1 t * ⟪a, η.2 t⟫_ℝ +
          η.1 t * ⟪a, ξ.2 t⟫_ℝ + (1 / τGam) * ⟪ξ.2 t, η.2 t⟫_ℝ) := rfl

/-- Squared PDHG block-matrix norm $\|\xi\|_A^2 = \langle \xi, \xi \rangle_A$ (Section 5). -/
noncomputable def pdhgMetricNormSq (a : ℝ³) (τLam τGam : ℝ) (ξ : (ℝ → ℝ) × (ℝ → ℝ³)) : ℝ :=
  pdhgMetricInner a τLam τGam ξ ξ
lemma pdhgMetricNormSq_def (a : ℝ³) (τLam τGam : ℝ) (ξ : (ℝ → ℝ) × (ℝ → ℝ³)) :
    pdhgMetricNormSq a τLam τGam ξ = pdhgMetricInner a τLam τGam ξ ξ := rfl

/-- Symmetry $\langle \xi, \eta \rangle_A = \langle \eta, \xi \rangle_A$ of `pdhgMetricInner`. -/
theorem pdhgMetricInner_symm (a : ℝ³) (τLam τGam : ℝ) (ξ η : (ℝ → ℝ) × (ℝ → ℝ³)) :
    pdhgMetricInner a τLam τGam ξ η = pdhgMetricInner a τLam τGam η ξ := by
  rw [pdhgMetricInner_def, pdhgMetricInner_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [real_inner_comm (ξ.2 t) (η.2 t)]
  ring

/-- Three-point polarization identity for `pdhgMetricInner` on continuous pairs
(Section 5):
$\langle \xi_k - \xi_{k+1}, \xi_{k+1} - \xi \rangle_A
= \frac{1}{2}\|\xi_k - \xi\|_A^2 - \frac{1}{2}\|\xi_{k+1} - \xi\|_A^2
- \frac{1}{2}\|\xi_k - \xi_{k+1}\|_A^2$. -/
theorem pdhgMetricInner_polarization (a : ℝ³) (τLam τGam : ℝ)
    {ξ₀ ξ₁ ξ : (ℝ → ℝ) × (ℝ → ℝ³)}
    (hξ₀1 : ContinuousOn ξ₀.1 (Set.Icc 0 1)) (hξ₀2 : ContinuousOn ξ₀.2 (Set.Icc 0 1))
    (hξ₁1 : ContinuousOn ξ₁.1 (Set.Icc 0 1)) (hξ₁2 : ContinuousOn ξ₁.2 (Set.Icc 0 1))
    (hξ1 : ContinuousOn ξ.1 (Set.Icc 0 1)) (hξ2 : ContinuousOn ξ.2 (Set.Icc 0 1)) :
    pdhgMetricInner a τLam τGam (ξ₀.1 - ξ₁.1, ξ₀.2 - ξ₁.2) (ξ₁.1 - ξ.1, ξ₁.2 - ξ.2) =
      (1 / 2 : ℝ) * pdhgMetricNormSq a τLam τGam (ξ₀.1 - ξ.1, ξ₀.2 - ξ.2) -
        (1 / 2 : ℝ) * pdhgMetricNormSq a τLam τGam (ξ₁.1 - ξ.1, ξ₁.2 - ξ.2) -
        (1 / 2 : ℝ) * pdhgMetricNormSq a τLam τGam (ξ₀.1 - ξ₁.1, ξ₀.2 - ξ₁.2) := by
  let q : (ℝ → ℝ) × (ℝ → ℝ³) → ℝ → ℝ := fun u t ↦
    (1 / τLam) * (u.1 t * u.1 t) + u.1 t * ⟪a, u.2 t⟫_ℝ +
      u.1 t * ⟪a, u.2 t⟫_ℝ + (1 / τGam) * ⟪u.2 t, u.2 t⟫_ℝ
  have hq_int : ∀ u : (ℝ → ℝ) × (ℝ → ℝ³),
      ContinuousOn u.1 (Set.Icc 0 1) → ContinuousOn u.2 (Set.Icc 0 1) →
      IntervalIntegrable (q u) volume 0 1 := fun u hu1 hu2 ↦ by
    have ha_in : ContinuousOn (fun t ↦ ⟪a, u.2 t⟫_ℝ) (Set.Icc 0 1) :=
      continuousOn_const.inner (𝕜 := ℝ) hu2
    have hu_in : ContinuousOn (fun t ↦ ⟪u.2 t, u.2 t⟫_ℝ) (Set.Icc 0 1) :=
      hu2.inner (𝕜 := ℝ) hu2
    exact (((continuousOn_const.mul (hu1.mul hu1)).add (hu1.mul ha_in)).add
      (hu1.mul ha_in)).add (continuousOn_const.mul hu_in) |>.intervalIntegrable_of_Icc zero_le_one
  have hi_0 := hq_int (ξ₀.1 - ξ.1, ξ₀.2 - ξ.2) (hξ₀1.sub hξ1) (hξ₀2.sub hξ2)
  have hi_1 := hq_int (ξ₁.1 - ξ.1, ξ₁.2 - ξ.2) (hξ₁1.sub hξ1) (hξ₁2.sub hξ2)
  have hi_01 := hq_int (ξ₀.1 - ξ₁.1, ξ₀.2 - ξ₁.2) (hξ₀1.sub hξ₁1) (hξ₀2.sub hξ₁2)
  rw [pdhgMetricInner_def, pdhgMetricNormSq_def, pdhgMetricNormSq_def, pdhgMetricNormSq_def,
    pdhgMetricInner_def, pdhgMetricInner_def, pdhgMetricInner_def]
  have hcongr : ∫ t in (0 : ℝ)..1,
      ((1 / τLam) * ((ξ₀.1 - ξ₁.1) t * (ξ₁.1 - ξ.1) t) +
        (ξ₀.1 - ξ₁.1) t * ⟪a, (ξ₁.2 - ξ.2) t⟫_ℝ +
        (ξ₁.1 - ξ.1) t * ⟪a, (ξ₀.2 - ξ₁.2) t⟫_ℝ +
        (1 / τGam) * ⟪(ξ₀.2 - ξ₁.2) t, (ξ₁.2 - ξ.2) t⟫_ℝ) =
      ∫ t in (0 : ℝ)..1,
        ((1 / 2 : ℝ) * q (ξ₀.1 - ξ.1, ξ₀.2 - ξ.2) t -
          (1 / 2 : ℝ) * q (ξ₁.1 - ξ.1, ξ₁.2 - ξ.2) t -
          (1 / 2 : ℝ) * q (ξ₀.1 - ξ₁.1, ξ₀.2 - ξ₁.2) t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [q]
    simp only [Pi.sub_apply, inner_sub_right, inner_sub_left]
    have hcomm1 : ⟪ξ₁.2 t, ξ₀.2 t⟫_ℝ = ⟪ξ₀.2 t, ξ₁.2 t⟫_ℝ := real_inner_comm _ _
    have hcomm2 : ⟪ξ.2 t, ξ₀.2 t⟫_ℝ = ⟪ξ₀.2 t, ξ.2 t⟫_ℝ := real_inner_comm _ _
    have hcomm3 : ⟪ξ.2 t, ξ₁.2 t⟫_ℝ = ⟪ξ₁.2 t, ξ.2 t⟫_ℝ := real_inner_comm _ _
    rw [hcomm1, hcomm2, hcomm3]
    ring
  rw [hcongr, intervalIntegral.integral_sub ((hi_0.const_mul _).sub (hi_1.const_mul _))
      (hi_01.const_mul _),
    intervalIntegral.integral_sub (hi_0.const_mul _) (hi_1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Nonnegativity $0 \le \|\xi\|_A^2$ of the PDHG block-matrix quadratic form under the step-size
condition $\tau_\lambda > 0$, $\tau_\gamma > 0$, and $\tau_\lambda \tau_\gamma \|a\|^2 < 1$
(Section 5). -/
theorem pdhgMetricNormSq_nonneg {a : ℝ³} {τLam τGam : ℝ}
    (hτLam : 0 < τLam) (hτGam : 0 < τGam) (hstep : τLam * τGam * ‖a‖ ^ 2 < 1)
    (ξ : (ℝ → ℝ) × (ℝ → ℝ³)) :
    0 ≤ pdhgMetricNormSq a τLam τGam ξ := by
  rw [pdhgMetricNormSq_def, pdhgMetricInner_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
  set u := ξ.1 t
  set v := ξ.2 t
  have hcs : ⟪a, v⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := abs_real_inner_le_norm a v
    have hsq : |⟪a, v⟫_ℝ| ^ 2 ≤ (‖a‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  have hgap : 0 < 1 / τGam - τLam * ‖a‖ ^ 2 := by
    rw [sub_pos, lt_div_iff₀ hτGam]
    linarith
  have hsq_term : 0 ≤ (1 / τLam) * (u + τLam * ⟪a, v⟫_ℝ) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hvec_term : 0 ≤ (1 / τGam - τLam * ‖a‖ ^ 2) * ‖v‖ ^ 2 :=
    mul_nonneg hgap.le (sq_nonneg _)
  have hid : (1 / τLam) * (u * u) + u * ⟪a, v⟫_ℝ + u * ⟪a, v⟫_ℝ + (1 / τGam) * ⟪v, v⟫_ℝ =
      (1 / τLam) * (u + τLam * ⟪a, v⟫_ℝ) ^ 2 +
        ((1 / τGam) * ‖v‖ ^ 2 - τLam * ⟪a, v⟫_ℝ ^ 2) := by
    rw [real_inner_self_eq_norm_sq]
    field_simp [hτLam.ne']
    ring
  rw [hid]
  nlinarith

/-- Exact three-term Lagrangian difference identity on a plane $\varphi(x) = \langle a, x\rangle$
(Section 5): for any curves $\gamma_{k+1} \in C^2([0, 1])$ and $\gamma \in C^1([0, 1])$ with the
same endpoints $\gamma(0) = \gamma_{k+1}(0)$, $\gamma(1) = \gamma_{k+1}(1)$, and continuous
$\lambda, \lambda_{k+1}$ on $[0, 1]$,
$\mathcal{L}_\varepsilon[\gamma_{k+1}, \lambda] - \mathcal{L}_\varepsilon[\gamma, \lambda_{k+1}]
= \int_0^1 \langle \gamma - \gamma_{k+1}, \ddot{\gamma}_{k+1} - \lambda_{k+1} a\rangle\,dt
+ \int_0^1 (\lambda - \lambda_{k+1})(\langle a, \gamma_{k+1}\rangle - \varepsilon\lambda_{k+1})\,dt
- \frac{1}{2}\int_0^1 \|\dot{\gamma} - \dot{\gamma}_{k+1}\|^2\,dt
- \frac{\varepsilon}{2}\int_0^1 (\lambda - \lambda_{k+1})^2\,dt$. -/
theorem planar_regLagrangian_sub_identity (a : ℝ³) (ε : ℝ)
    {γNext γ : ℝ → ℝ³} {lamNext lam : ℝ → ℝ}
    (hγNext : ContDiffOn ℝ 2 γNext (Set.Icc 0 1)) (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hp : γ 0 = γNext 0) (hq : γ 1 = γNext 1)
    (hlamNext : ContinuousOn lamNext (Set.Icc 0 1)) (hlam : ContinuousOn lam (Set.Icc 0 1)) :
    regGeodesicLagrangian (planarLevelSet a) ε γNext lam -
      regGeodesicLagrangian (planarLevelSet a) ε γ lamNext =
      (∫ t in (0 : ℝ)..1, ⟪γ t - γNext t, curveAccel γNext t - lamNext t • a⟫_ℝ) +
      (∫ t in (0 : ℝ)..1, (lam t - lamNext t) * (⟪a, γNext t⟫_ℝ - ε * lamNext t)) -
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ‖curveVel γ t - curveVel γNext t‖ ^ 2) -
      (ε / 2) * ∫ t in (0 : ℝ)..1, (lam t - lamNext t) ^ 2 := by
  have hγNext_C1 : ContDiffOn ℝ 1 γNext (Set.Icc 0 1) := hγNext.of_le one_le_two
  have hdiff_C1 : ContDiffOn ℝ 1 (fun t ↦ γ t - γNext t) (Set.Icc 0 1) :=
    fun t ht ↦ (hγ t ht).sub (hγNext_C1 t ht)
  have hibp : ∫ t in (0 : ℝ)..1, ⟪curveVel γNext t, curveVel γ t - curveVel γNext t⟫_ℝ =
      -∫ t in (0 : ℝ)..1, ⟪curveAccel γNext t, γ t - γNext t⟫_ℝ := by
    have h := integral_inner_curveVel_eq_sub hγNext hdiff_C1
    have hcongr : ∫ t in (0 : ℝ)..1, ⟪curveVel γNext t, curveVel (fun s ↦ γ s - γNext s) t⟫_ℝ =
        ∫ t in (0 : ℝ)..1, ⟪curveVel γNext t, curveVel γ t - curveVel γNext t⟫_ℝ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        rw [curveVel_sub ((hγ t ht).differentiableWithinAt one_ne_zero)
          ((hγNext_C1 t ht).differentiableWithinAt one_ne_zero)]
    rw [hcongr, sub_eq_zero.mpr hp, sub_eq_zero.mpr hq, inner_zero_right, inner_zero_right,
      sub_self, zero_sub] at h
    exact h
  have hi_v1 : IntervalIntegrable (fun t ↦ ‖curveVel γNext t‖ ^ 2) volume 0 1 :=
    (((continuousOn_curveVel hγNext_C1).norm).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi_v2 : IntervalIntegrable (fun t ↦ ‖curveVel γ t‖ ^ 2) volume 0 1 :=
    (((continuousOn_curveVel hγ).norm).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi_dv : IntervalIntegrable (fun t ↦ ‖curveVel γ t - curveVel γNext t‖ ^ 2) volume 0 1 :=
    ((((continuousOn_curveVel hγ).sub (continuousOn_curveVel hγNext_C1)).norm).pow
      2).intervalIntegrable_of_Icc zero_le_one
  have hi_in : IntervalIntegrable
      (fun t ↦ ⟪curveVel γNext t, curveVel γ t - curveVel γNext t⟫_ℝ) volume 0 1 :=
    ((continuousOn_curveVel hγNext_C1).inner (𝕜 := ℝ)
      ((continuousOn_curveVel hγ).sub (continuousOn_curveVel hγNext_C1))).intervalIntegrable_of_Icc
      zero_le_one
  have hΔ₁ : curveKineticEnergy γNext - curveKineticEnergy γ =
      (∫ t in (0 : ℝ)..1, ⟪γ t - γNext t, curveAccel γNext t⟫_ℝ) -
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ‖curveVel γ t - curveVel γNext t‖ ^ 2 := by
    rw [curveKineticEnergy_def, curveKineticEnergy_def, ← mul_sub,
      ← intervalIntegral.integral_sub hi_v1 hi_v2]
    have hpt : ∫ t in (0 : ℝ)..1, (‖curveVel γNext t‖ ^ 2 - ‖curveVel γ t‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, ((-2 : ℝ) * ⟪curveVel γNext t, curveVel γ t - curveVel γNext t⟫_ℝ -
          ‖curveVel γ t - curveVel γNext t‖ ^ 2) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hsq : ‖curveVel γ t‖ ^ 2 =
          ‖curveVel γNext t + (curveVel γ t - curveVel γNext t)‖ ^ 2 := by
        rw [add_sub_cancel]
      rw [hsq, norm_add_sq_real]
      ring
    rw [hpt, intervalIntegral.integral_sub (hi_in.const_mul _) hi_dv,
      intervalIntegral.integral_const_mul, hibp]
    have hcomm : ∫ t in (0 : ℝ)..1, ⟪curveAccel γNext t, γ t - γNext t⟫_ℝ =
        ∫ t in (0 : ℝ)..1, ⟪γ t - γNext t, curveAccel γNext t⟫_ℝ :=
      intervalIntegral.integral_congr fun t _ ↦ real_inner_comm _ _
    rw [hcomm]
    ring
  have hi_b1 : IntervalIntegrable (fun t ↦ lam t * ⟪a, γNext t⟫_ℝ) volume 0 1 :=
    (hlam.mul (continuousOn_const.inner (𝕜 := ℝ) hγNext_C1.continuousOn)).intervalIntegrable_of_Icc
      zero_le_one
  have hi_b2 : IntervalIntegrable (fun t ↦ lamNext t * ⟪a, γ t⟫_ℝ) volume 0 1 :=
    (hlamNext.mul (continuousOn_const.inner (𝕜 := ℝ) hγ.continuousOn)).intervalIntegrable_of_Icc
      zero_le_one
  have hi_b3 : IntervalIntegrable (fun t ↦ (lam t - lamNext t) * ⟪a, γNext t⟫_ℝ) volume 0 1 :=
    ((hlam.sub hlamNext).mul
      (continuousOn_const.inner (𝕜 := ℝ) hγNext_C1.continuousOn)).intervalIntegrable_of_Icc
      zero_le_one
  have hi_b4 : IntervalIntegrable (fun t ↦ ⟪γ t - γNext t, -(lamNext t • a)⟫_ℝ) volume 0 1 :=
    ((hdiff_C1.continuousOn).inner (𝕜 := ℝ)
      (hlamNext.smul continuousOn_const).neg).intervalIntegrable_of_Icc zero_le_one
  have hΔ₂ : (∫ t in (0 : ℝ)..1, lam t * planarLevelSet a (γNext t)) -
      (∫ t in (0 : ℝ)..1, lamNext t * planarLevelSet a (γ t)) =
      (∫ t in (0 : ℝ)..1, ⟪γ t - γNext t, -(lamNext t • a)⟫_ℝ) +
        ∫ t in (0 : ℝ)..1, (lam t - lamNext t) * ⟪a, γNext t⟫_ℝ := by
    simp only [planarLevelSet_apply]
    rw [← intervalIntegral.integral_sub hi_b1 hi_b2, ← intervalIntegral.integral_add hi_b4 hi_b3]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_neg_right, real_inner_smul_right, inner_sub_left, real_inner_comm (γ t) a,
      real_inner_comm (γNext t) a]
    ring
  have hi_r1 : IntervalIntegrable (fun t ↦ lam t ^ 2) volume 0 1 :=
    (hlam.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi_r2 : IntervalIntegrable (fun t ↦ lamNext t ^ 2) volume 0 1 :=
    (hlamNext.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi_r3 : IntervalIntegrable (fun t ↦ (lam t - lamNext t) * (-ε * lamNext t)) volume 0 1 :=
    ((hlam.sub hlamNext).mul (continuousOn_const.mul hlamNext)).intervalIntegrable_of_Icc
      zero_le_one
  have hi_r4 : IntervalIntegrable (fun t ↦ (lam t - lamNext t) ^ 2) volume 0 1 :=
    ((hlam.sub hlamNext).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hΔ₃ : -((ε / 2) * ∫ t in (0 : ℝ)..1, lam t ^ 2) +
      (ε / 2) * ∫ t in (0 : ℝ)..1, lamNext t ^ 2 =
      (∫ t in (0 : ℝ)..1, (lam t - lamNext t) * (-ε * lamNext t)) -
        (ε / 2) * ∫ t in (0 : ℝ)..1, (lam t - lamNext t) ^ 2 := by
    have h1 : -((ε / 2) * ∫ t in (0 : ℝ)..1, lam t ^ 2) +
        (ε / 2) * ∫ t in (0 : ℝ)..1, lamNext t ^ 2 =
        -(ε / 2) * ∫ t in (0 : ℝ)..1, (lam t ^ 2 - lamNext t ^ 2) := by
      rw [intervalIntegral.integral_sub hi_r1 hi_r2]; ring
    have h2 : ∫ t in (0 : ℝ)..1, (lam t - lamNext t) * (-ε * lamNext t) =
        -ε * ∫ t in (0 : ℝ)..1, (lam t - lamNext t) * lamNext t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hi_mid : IntervalIntegrable (fun t ↦ (lam t - lamNext t) * lamNext t) volume 0 1 :=
      ((hlam.sub hlamNext).mul hlamNext).intervalIntegrable_of_Icc zero_le_one
    rw [h1, h2]
    have hpt : ∫ t in (0 : ℝ)..1, (lam t ^ 2 - lamNext t ^ 2) =
        ∫ t in (0 : ℝ)..1, (2 * ((lam t - lamNext t) * lamNext t) + (lam t - lamNext t) ^ 2) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hpt, intervalIntegral.integral_add (hi_mid.const_mul 2) hi_r4,
      intervalIntegral.integral_const_mul]
    ring
  have hi_acc1 : IntervalIntegrable (fun t ↦ ⟪γ t - γNext t, curveAccel γNext t⟫_ℝ) volume 0 1 :=
    ((hdiff_C1.continuousOn).inner (𝕜 := ℝ)
      (continuousOn_curveAccel hγNext)).intervalIntegrable_of_Icc zero_le_one
  have hi_comb1 : ∫ t in (0 : ℝ)..1, ⟪γ t - γNext t, curveAccel γNext t - lamNext t • a⟫_ℝ =
      (∫ t in (0 : ℝ)..1, ⟪γ t - γNext t, curveAccel γNext t⟫_ℝ) +
        ∫ t in (0 : ℝ)..1, ⟪γ t - γNext t, -(lamNext t • a)⟫_ℝ := by
    rw [← intervalIntegral.integral_add hi_acc1 hi_b4]
    refine intervalIntegral.integral_congr fun t _ ↦ by
      rw [← inner_add_right, ← sub_eq_add_neg]
  have hi_comb2 : ∫ t in (0 : ℝ)..1, (lam t - lamNext t) * (⟪a, γNext t⟫_ℝ - ε * lamNext t) =
      (∫ t in (0 : ℝ)..1, (lam t - lamNext t) * ⟪a, γNext t⟫_ℝ) +
        ∫ t in (0 : ℝ)..1, (lam t - lamNext t) * (-ε * lamNext t) := by
    rw [← intervalIntegral.integral_add hi_b3 hi_r3]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [regGeodesicLagrangian_eq, regGeodesicLagrangian_eq, hi_comb1, hi_comb2]
  linarith [hΔ₁, hΔ₂, hΔ₃]

/-- One-step PDHG metric-descent inequality on a plane (Section 5): for $\varepsilon \ge 0$,
$\tau_\lambda > 0$, $\tau_\gamma > 0$, and $\tau_\lambda \tau_\gamma \|a\|^2 < 1$,
$\mathcal{L}_\varepsilon[\gamma_{k+1}, \lambda] - \mathcal{L}_\varepsilon[\gamma, \lambda_{k+1}]
\le \frac{1}{2}\|\xi_k - \xi\|_A^2 - \frac{1}{2}\|\xi_{k+1} - \xi\|_A^2$. -/
theorem planar_pdhg_one_step_descent {a : ℝ³} {ε τLam τGam : ℝ}
    (hε : 0 ≤ ε) (hτLam : 0 < τLam) (hτGam : 0 < τGam) (hstep_sz : τLam * τGam * ‖a‖ ^ 2 < 1)
    {p q : ℝ³} {lam lamNext : ℝ → ℝ} {γ γNext γ_cmp : ℝ → ℝ³} {lam_cmp : ℝ → ℝ}
    (hstep : IsPlanarImplicitPdhgStep a ε τLam τGam p q lam lamNext γ γNext)
    (hγ_cmp : ContDiffOn ℝ 1 γ_cmp (Set.Icc 0 1))
    (hp_cmp : γ_cmp 0 = p) (hq_cmp : γ_cmp 1 = q)
    (hlam_cmp : ContinuousOn lam_cmp (Set.Icc 0 1)) :
    regGeodesicLagrangian (planarLevelSet a) ε γNext lam_cmp -
      regGeodesicLagrangian (planarLevelSet a) ε γ_cmp lamNext ≤
      (1 / 2 : ℝ) * pdhgMetricNormSq a τLam τGam (lam - lam_cmp, γ - γ_cmp) -
        (1 / 2 : ℝ) * pdhgMetricNormSq a τLam τGam (lamNext - lam_cmp, γNext - γ_cmp) := by
  obtain ⟨hp0, hq0, hp1, hq1, hlam0, hlam1, hγ0, hγ1, _⟩ := isPlanarImplicitPdhgStep_iff.mp hstep
  rw [planar_regLagrangian_sub_identity a ε hγ1 hγ_cmp (hp_cmp.trans hp1.symm)
    (hq_cmp.trans hq1.symm) hlam1 hlam_cmp]
  have hdrop1 : 0 ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ‖curveVel γ_cmp t - curveVel γNext t‖ ^ 2 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have hdrop2 : 0 ≤ (ε / 2) * ∫ t in (0 : ℝ)..1, (lam_cmp t - lamNext t) ^ 2 :=
    mul_nonneg (by linarith) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have hdiff_cmp_C1 : ContDiffOn ℝ 1 (fun t ↦ γ_cmp t - γNext t) (Set.Icc 0 1) :=
    fun t ht ↦ (hγ_cmp t ht).sub ((hγ1.of_le one_le_two) t ht)
  have hi_primal : IntervalIntegrable
      (fun t ↦ ⟪γ_cmp t - γNext t, curveAccel γNext t - lamNext t • a⟫_ℝ) volume 0 1 :=
    ((hdiff_cmp_C1.continuousOn).inner (𝕜 := ℝ)
      ((continuousOn_curveAccel hγ1).sub (hlam1.smul continuousOn_const))).intervalIntegrable_of_Icc
      zero_le_one
  have hi_dual : IntervalIntegrable
      (fun t ↦ (lam_cmp t - lamNext t) * (⟪a, γNext t⟫_ℝ - ε * lamNext t)) volume 0 1 :=
    ((hlam_cmp.sub hlam1).mul ((continuousOn_const.inner (𝕜 := ℝ)
      (hγ1.of_le one_le_two).continuousOn).sub
      (continuousOn_const.mul hlam1))).intervalIntegrable_of_Icc zero_le_one
  have hinner_eq :
      (∫ t in (0 : ℝ)..1, ⟪γ_cmp t - γNext t, curveAccel γNext t - lamNext t • a⟫_ℝ) +
        (∫ t in (0 : ℝ)..1, (lam_cmp t - lamNext t) * (⟪a, γNext t⟫_ℝ - ε * lamNext t)) =
      pdhgMetricInner a τLam τGam (lam - lamNext, γ - γNext)
        (lamNext - lam_cmp, γNext - γ_cmp) := by
    rw [← intervalIntegral.integral_add hi_primal hi_dual, pdhgMetricInner_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨hr1, hr2⟩ := planarImplicitPdhgStep_rewrite hτLam.ne' hτGam.ne' hstep ht
    simp only [Pi.sub_apply]
    have h1 : ⟪γ_cmp t - γNext t, curveAccel γNext t - lamNext t • a⟫_ℝ =
        ⟪γNext t - γ_cmp t, τGam⁻¹ • (γ t - γNext t) + (lam t - lamNext t) • a⟫_ℝ := by
      rw [hr2, ← neg_sub (γNext t) (γ_cmp t), inner_neg_left, ← inner_neg_right, neg_sub, add_comm]
      congr 1
    have h2 : (lam_cmp t - lamNext t) * (⟪a, γNext t⟫_ℝ - ε * lamNext t) =
        (lamNext t - lam_cmp t) * ((lam t - lamNext t) / τLam + ⟪a, γ t - γNext t⟫_ℝ) := by
      rw [hr1]; ring
    rw [h1, h2, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (γNext t - γ_cmp t) a, real_inner_comm (γNext t - γ_cmp t) (γ t - γNext t)]
    ring
  rw [hinner_eq, pdhgMetricInner_polarization a τLam τGam (ξ₀ := (lam, γ)) (ξ₁ := (lamNext, γNext))
    (ξ := (lam_cmp, γ_cmp)) hlam0 (hγ0.of_le one_le_two).continuousOn
    hlam1 (hγ1.of_le one_le_two).continuousOn hlam_cmp hγ_cmp.continuousOn]
  have hmetric_nn := pdhgMetricNormSq_nonneg hτLam hτGam hstep_sz (lam - lamNext, γ - γNext)
  linarith

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume 0 1 := by
      convert IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) using 1
      ext t; simp
    rw [intervalIntegral.integral_add (f := f a) (g := fun t ↦ ∑ i ∈ s, f i t)
        (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuousOn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc 0 1)) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Icc 0 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffOn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ³)
    (hf : ∀ i ∈ s, ContDiffOn ℝ 1 (f i) (Set.Icc 0 1)) :
    ContDiffOn ℝ 1 (fun t ↦ ∑ i ∈ s, f i t) (Set.Icc 0 1) :=
  ContDiffOn.sum hf

/-- Ergodic dual average $\bar{\lambda}_k(t) = \frac{1}{k}\sum_{i=1}^k \lambda_i(t)$ for
$k \ge 1$ (Section 5). -/
noncomputable def ergodicDualAvg (lamSeq : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, lamSeq (i + 1) t
lemma ergodicDualAvg_def (lamSeq : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    ergodicDualAvg lamSeq k t = (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, lamSeq (i + 1) t := rfl

/-- Ergodic primal average $\bar{\gamma}_k(t) = \frac{1}{k}\sum_{i=1}^k \gamma_i(t)$ for
$k \ge 1$ (Section 5). -/
noncomputable def ergodicPrimalAvg (γSeq : ℕ → ℝ → ℝ³) (k : ℕ) (t : ℝ) : ℝ³ :=
  (1 / (k : ℝ)) • ∑ i ∈ Finset.range k, γSeq (i + 1) t
lemma ergodicPrimalAvg_def (γSeq : ℕ → ℝ → ℝ³) (k : ℕ) (t : ℝ) :
    ergodicPrimalAvg γSeq k t = (1 / (k : ℝ)) • ∑ i ∈ Finset.range k, γSeq (i + 1) t := rfl

/-- Jensen convexity bound for the regularized planar Lagrangian gap (Section 5): for any
$k \ge 1$ and $\varepsilon \ge 0$,
$\mathcal{L}_\varepsilon[\bar{\gamma}_k, \lambda] - \mathcal{L}_\varepsilon[\gamma, \bar{\lambda}_k]
\le \frac{1}{k}\sum_{i=0}^{k-1}
(\mathcal{L}_\varepsilon[\gamma_{i+1}, \lambda] -
\mathcal{L}_\varepsilon[\gamma, \lambda_{i+1}])$. -/
theorem planar_regLagrangian_ergodic_le (a : ℝ³) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k)
    {lamSeq : ℕ → ℝ → ℝ} {γSeq : ℕ → ℝ → ℝ³}
    (hlam_seq : ∀ i, ContinuousOn (lamSeq (i + 1)) (Set.Icc 0 1))
    (hγ_seq : ∀ i, ContDiffOn ℝ 1 (γSeq (i + 1)) (Set.Icc 0 1))
    {γ : ℝ → ℝ³} {lam : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) (hlam : ContinuousOn lam (Set.Icc 0 1)) :
    regGeodesicLagrangian (planarLevelSet a) ε (ergodicPrimalAvg γSeq k) lam -
      regGeodesicLagrangian (planarLevelSet a) ε γ (ergodicDualAvg lamSeq k) ≤
      (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
        (regGeodesicLagrangian (planarLevelSet a) ε (γSeq (i + 1)) lam -
          regGeodesicLagrangian (planarLevelSet a) ε γ (lamSeq (i + 1))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsum_vel : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      curveVel (ergodicPrimalAvg γSeq k) t =
        (1 / (k : ℝ)) • ∑ i ∈ Finset.range k, curveVel (γSeq (i + 1)) t := fun t ht ↦ by
    have hfun : ergodicPrimalAvg γSeq k =
        fun s ↦ (1 / (k : ℝ)) • ∑ i ∈ Finset.range k, γSeq (i + 1) s := rfl
    rw [hfun, curveVel_smul _ (DifferentiableWithinAt.fun_sum fun i _ ↦
      ((hγ_seq i t ht).differentiableWithinAt one_ne_zero))]
    congr 1
    rw [curveVel_def, derivWithin_fun_sum fun i _ ↦
      (hγ_seq i t ht).differentiableWithinAt one_ne_zero]
    rfl
  have hjensen_vec : ∀ (w : ℕ → ℝ³),
      ‖(1 / (k : ℝ)) • ∑ i ∈ Finset.range k, w i‖ ^ 2 ≤
        (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, ‖w i‖ ^ 2 := fun w ↦ by
    set μ := (1 / (k : ℝ)) • ∑ i ∈ Finset.range k, w i
    have hnn : 0 ≤ ∑ i ∈ Finset.range k, ‖w i - μ‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsum_in : ∑ i ∈ Finset.range k, ⟪w i, μ⟫_ℝ = ⟪∑ i ∈ Finset.range k, w i, μ⟫_ℝ := by
      induction Finset.range k using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih => simp [Finset.sum_insert hx, inner_add_left, ih]
    have hexp : ∑ i ∈ Finset.range k, ‖w i - μ‖ ^ 2 =
        (∑ i ∈ Finset.range k, ‖w i‖ ^ 2) - (k : ℝ) * ‖μ‖ ^ 2 := by
      simp_rw [norm_sub_sq_real]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, hsum_in,
        show ∑ i ∈ Finset.range k, w i = (k : ℝ) • μ by
          dsimp only [μ]; rw [smul_smul, mul_one_div_cancel hk_pos.ne', one_smul],
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    rw [hexp] at hnn
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hk_pos]
    linarith
  have hjensen_real : ∀ (w : ℕ → ℝ),
      ((1 / (k : ℝ)) * ∑ i ∈ Finset.range k, w i) ^ 2 ≤
        (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (w i) ^ 2 := fun w ↦ by
    set μ := (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, w i
    have hnn : 0 ≤ ∑ i ∈ Finset.range k, (w i - μ) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ Finset.range k, (w i - μ) ^ 2 =
        (∑ i ∈ Finset.range k, (w i) ^ 2) - (k : ℝ) * μ ^ 2 := by
      simp_rw [sub_sq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul,
        show ∑ x ∈ Finset.range k, 2 * w x * μ = (∑ x ∈ Finset.range k, w x) * (2 * μ) by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring,
        show ∑ i ∈ Finset.range k, w i = (k : ℝ) * μ by
          dsimp only [μ]; rw [← mul_assoc, mul_one_div_cancel hk_pos.ne', one_mul]]
      ring
    rw [hexp] at hnn
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hk_pos]
    linarith
  have hkin_jensen : curveKineticEnergy (ergodicPrimalAvg γSeq k) ≤
      (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, curveKineticEnergy (γSeq (i + 1)) := by
    rw [curveKineticEnergy_def, Finset.mul_sum]
    simp_rw [curveKineticEnergy_def]
    have hpull : ∑ i ∈ Finset.range k,
        (1 / (k : ℝ)) * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ‖curveVel (γSeq (i + 1)) t‖ ^ 2) =
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
          (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, ‖curveVel (γSeq (i + 1)) t‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum]
      · simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      · intro i _
        exact ((continuousOn_curveVel (hγ_seq i)).norm.pow 2).intervalIntegrable_of_Icc
          zero_le_one
    rw [hpull]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have havg_C1 : ContDiffOn ℝ 1 (ergodicPrimalAvg γSeq k) (Set.Icc 0 1) := by
      rw [show ergodicPrimalAvg γSeq k =
          fun t ↦ (1 / (k : ℝ)) • ∑ i ∈ Finset.range k, γSeq (i + 1) t from rfl]
      exact fun t ht ↦ (contDiffWithinAt_const (c := (1 / (k : ℝ)))).smul
        ((contDiffOn_finset_sum (Finset.range k) (fun i s ↦ γSeq (i + 1) s)
          fun i _ ↦ hγ_seq i) t ht)
    have hrhs_cont : ContinuousOn
        (fun t ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, ‖curveVel (γSeq (i + 1)) t‖ ^ 2)
        (Set.Icc 0 1) :=
      continuousOn_const.mul
        (continuousOn_finset_sum (Finset.range k) (fun i s ↦ ‖curveVel (γSeq (i + 1)) s‖ ^ 2)
          fun i _ ↦ (continuousOn_curveVel (hγ_seq i)).norm.pow 2)
    refine intervalIntegral.integral_mono_on zero_le_one
      (((continuousOn_curveVel havg_C1).norm.pow 2).intervalIntegrable_of_Icc zero_le_one)
      (hrhs_cont.intervalIntegrable_of_Icc zero_le_one)
      fun t ht ↦ ?_
    rw [hsum_vel t ht]
    exact hjensen_vec fun i ↦ curveVel (γSeq (i + 1)) t
  have hreg_jensen : (ε / 2) * (∫ t in (0 : ℝ)..1, (ergodicDualAvg lamSeq k t) ^ 2) ≤
      (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
        ((ε / 2) * ∫ t in (0 : ℝ)..1, (lamSeq (i + 1) t) ^ 2) := by
    rw [Finset.mul_sum]
    have hpull : ∑ i ∈ Finset.range k,
        (1 / (k : ℝ)) * ((ε / 2) * ∫ t in (0 : ℝ)..1, (lamSeq (i + 1) t) ^ 2) =
        (ε / 2) * ∫ t in (0 : ℝ)..1,
          (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (lamSeq (i + 1) t) ^ 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum]
      · simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      · intro i _
        exact ((hlam_seq i).pow 2).intervalIntegrable_of_Icc zero_le_one
    rw [hpull]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have havg_cont : ContinuousOn (ergodicDualAvg lamSeq k) (Set.Icc 0 1) :=
      continuousOn_const.mul
        (continuousOn_finset_sum (Finset.range k) (fun i s ↦ lamSeq (i + 1) s)
          fun i _ ↦ hlam_seq i)
    have hrhs_cont : ContinuousOn
        (fun t ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (lamSeq (i + 1) t) ^ 2)
        (Set.Icc 0 1) :=
      continuousOn_const.mul
        (continuousOn_finset_sum (Finset.range k) (fun i s ↦ (lamSeq (i + 1) s) ^ 2)
          fun i _ ↦ (hlam_seq i).pow 2)
    refine intervalIntegral.integral_mono_on zero_le_one
      ((havg_cont.pow 2).intervalIntegrable_of_Icc zero_le_one)
      (hrhs_cont.intervalIntegrable_of_Icc zero_le_one)
      fun t _ ↦ ?_
    exact hjensen_real fun i ↦ lamSeq (i + 1) t
  have hbilin1 : (∫ t in (0 : ℝ)..1, lam t * planarLevelSet a (ergodicPrimalAvg γSeq k t)) =
      (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
        ∫ t in (0 : ℝ)..1, lam t * planarLevelSet a (γSeq (i + 1) t) := by
    simp only [planarLevelSet_apply, ergodicPrimalAvg_def, inner_smul_right, inner_sum]
    have hcongr :
        ∫ t in (0 : ℝ)..1, lam t * ((1 / (k : ℝ)) * ∑ i ∈ Finset.range k, ⟪a, γSeq (i + 1) t⟫_ℝ) =
        (1 / (k : ℝ)) * ∫ t in (0 : ℝ)..1, ∑ i ∈ Finset.range k, lam t * ⟪a, γSeq (i + 1) t⟫_ℝ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hcongr, intervalIntegral_finset_sum]
    intro i _
    exact (hlam.mul (continuousOn_const.inner (𝕜 := ℝ)
      (hγ_seq i).continuousOn)).intervalIntegrable_of_Icc zero_le_one
  have hbilin2 : (∫ t in (0 : ℝ)..1, ergodicDualAvg lamSeq k t * planarLevelSet a (γ t)) =
      (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
        ∫ t in (0 : ℝ)..1, lamSeq (i + 1) t * planarLevelSet a (γ t) := by
    simp only [planarLevelSet_apply, ergodicDualAvg_def]
    have hcongr :
        ∫ t in (0 : ℝ)..1, ((1 / (k : ℝ)) * ∑ i ∈ Finset.range k, lamSeq (i + 1) t) * ⟪a, γ t⟫_ℝ =
        (1 / (k : ℝ)) * ∫ t in (0 : ℝ)..1, ∑ i ∈ Finset.range k, lamSeq (i + 1) t * ⟪a, γ t⟫_ℝ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hsum_mul : (∑ i ∈ Finset.range k, lamSeq (i + 1) t) * ⟪a, γ t⟫_ℝ =
          ∑ i ∈ Finset.range k, lamSeq (i + 1) t * ⟪a, γ t⟫_ℝ := by
        induction Finset.range k using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih => simp [Finset.sum_insert hx, add_mul, ih]
      rw [mul_assoc, hsum_mul, Finset.mul_sum]
    rw [hcongr, intervalIntegral_finset_sum]
    intro i _
    exact ((hlam_seq i).mul (continuousOn_const.inner (𝕜 := ℝ)
      hγ.continuousOn)).intervalIntegrable_of_Icc zero_le_one
  rw [regGeodesicLagrangian_eq, regGeodesicLagrangian_eq]
  simp_rw [regGeodesicLagrangian_eq]
  have hsum_split : (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
      (((curveKineticEnergy (γSeq (i + 1)) +
          (∫ t in (0 : ℝ)..1, lam t * planarLevelSet a (γSeq (i + 1) t))) -
          (ε / 2) * (∫ t in (0 : ℝ)..1, lam t ^ 2)) -
        ((curveKineticEnergy γ +
          (∫ t in (0 : ℝ)..1, lamSeq (i + 1) t * planarLevelSet a (γ t))) -
          (ε / 2) * (∫ t in (0 : ℝ)..1, lamSeq (i + 1) t ^ 2))) =
      ((1 / (k : ℝ)) * ∑ i ∈ Finset.range k, curveKineticEnergy (γSeq (i + 1)) +
        (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
          (∫ t in (0 : ℝ)..1, lam t * planarLevelSet a (γSeq (i + 1) t)) -
        (ε / 2) * (∫ t in (0 : ℝ)..1, lam t ^ 2)) -
      (curveKineticEnergy γ +
        (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
          (∫ t in (0 : ℝ)..1, lamSeq (i + 1) t * planarLevelSet a (γ t)) -
        (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
          (ε / 2) * (∫ t in (0 : ℝ)..1, lamSeq (i + 1) t ^ 2)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_sub, mul_add, ← mul_assoc,
      one_div_mul_cancel hk_pos.ne', one_mul]
  rw [hsum_split]
  linarith [hkin_jensen, hreg_jensen, hbilin1, hbilin2]

/-- Ergodic $O(1/k)$ convergence rate for the planar surface
$\varphi(\gamma) = \langle a, \gamma\rangle$ (Theorem 8): for any $\varepsilon \ge 0$,
$\tau_\lambda > 0$, $\tau_\gamma > 0$ satisfying $\tau_\lambda \tau_\gamma \|a\|^2 < 1$, any
sequence $(\lambda_i, \gamma_i)$ generated by the implicit planar PDHG scheme with endpoints
$\gamma_i(0) = p, \gamma_i(1) = q$, any $k \ge 1$, and any comparison pair $(\gamma, \lambda)$
with $\gamma(0) = p, \gamma(1) = q$,
$\mathcal{L}_\varepsilon[\bar{\gamma}_k, \lambda] - \mathcal{L}_\varepsilon[\gamma, \bar{\lambda}_k]
\le \frac{1}{2k} \|\xi_0 - \xi\|_A^2$. -/
theorem planar_pdhg_ergodic_convergence {a : ℝ³} {ε τLam τGam : ℝ}
    (hε : 0 ≤ ε) (hτLam : 0 < τLam) (hτGam : 0 < τGam) (hstep_sz : τLam * τGam * ‖a‖ ^ 2 < 1)
    {p q : ℝ³} {lamSeq : ℕ → ℝ → ℝ} {γSeq : ℕ → ℝ → ℝ³}
    (hseq : ∀ i : ℕ, IsPlanarImplicitPdhgStep a ε τLam τGam p q
      (lamSeq i) (lamSeq (i + 1)) (γSeq i) (γSeq (i + 1)))
    {k : ℕ} (hk : 1 ≤ k) {γ : ℝ → ℝ³} {lam : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) (hp : γ 0 = p) (hq : γ 1 = q)
    (hlam : ContinuousOn lam (Set.Icc 0 1)) :
    regGeodesicLagrangian (planarLevelSet a) ε (ergodicPrimalAvg γSeq k) lam -
      regGeodesicLagrangian (planarLevelSet a) ε γ (ergodicDualAvg lamSeq k) ≤
      (1 / (2 * (k : ℝ))) * pdhgMetricNormSq a τLam τGam (lamSeq 0 - lam, γSeq 0 - γ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hjensen := planar_regLagrangian_ergodic_le a hε hk
    (fun i ↦ (isPlanarImplicitPdhgStep_iff.mp (hseq i)).2.2.2.2.2.1)
    (fun i ↦ ((isPlanarImplicitPdhgStep_iff.mp (hseq i)).2.2.2.2.2.2.2.1).of_le one_le_two)
    hγ hlam
  let Φ : ℕ → ℝ := fun i ↦ pdhgMetricNormSq a τLam τGam (lamSeq i - lam, γSeq i - γ)
  have hstep_i : ∀ i : ℕ,
      regGeodesicLagrangian (planarLevelSet a) ε (γSeq (i + 1)) lam -
        regGeodesicLagrangian (planarLevelSet a) ε γ (lamSeq (i + 1)) ≤
        (1 / 2 : ℝ) * Φ i - (1 / 2 : ℝ) * Φ (i + 1) := fun i ↦
    planar_pdhg_one_step_descent hε hτLam hτGam hstep_sz (hseq i) hγ hp hq hlam
  have hsum_le : ∑ i ∈ Finset.range k,
      (regGeodesicLagrangian (planarLevelSet a) ε (γSeq (i + 1)) lam -
        regGeodesicLagrangian (planarLevelSet a) ε γ (lamSeq (i + 1))) ≤
      (1 / 2 : ℝ) * Φ 0 - (1 / 2 : ℝ) * Φ k := by
    calc ∑ i ∈ Finset.range k,
          (regGeodesicLagrangian (planarLevelSet a) ε (γSeq (i + 1)) lam -
            regGeodesicLagrangian (planarLevelSet a) ε γ (lamSeq (i + 1)))
        ≤ ∑ i ∈ Finset.range k, ((1 / 2 : ℝ) * Φ i - (1 / 2 : ℝ) * Φ (i + 1)) :=
          Finset.sum_le_sum fun i _ ↦ hstep_i i
      _ = (1 / 2 : ℝ) * Φ 0 - (1 / 2 : ℝ) * Φ k := by
          rw [Finset.sum_range_sub' (fun i ↦ (1 / 2 : ℝ) * Φ i) k]
  have hΦk_nn : 0 ≤ Φ k := pdhgMetricNormSq_nonneg hτLam hτGam hstep_sz _
  have hdiv_eq : (1 / (k : ℝ)) * ((1 / 2 : ℝ) * Φ 0) = (1 / (2 * (k : ℝ))) * Φ 0 := by
    field_simp [hk_pos.ne']
  calc regGeodesicLagrangian (planarLevelSet a) ε (ergodicPrimalAvg γSeq k) lam -
        regGeodesicLagrangian (planarLevelSet a) ε γ (ergodicDualAvg lamSeq k)
      ≤ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
          (regGeodesicLagrangian (planarLevelSet a) ε (γSeq (i + 1)) lam -
            regGeodesicLagrangian (planarLevelSet a) ε γ (lamSeq (i + 1))) := hjensen
    _ ≤ (1 / (k : ℝ)) * ((1 / 2 : ℝ) * Φ 0 - (1 / 2 : ℝ) * Φ k) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (1 / (k : ℝ)) * ((1 / 2 : ℝ) * Φ 0) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (1 / (2 * (k : ℝ))) * pdhgMetricNormSq a τLam τGam (lamSeq 0 - lam, γSeq 0 - γ) :=
        hdiv_eq

private lemma contDiff_lineInitCurve (p q : ℝ³) : ContDiff ℝ 2 (lineInitCurve p q) := by
  rw [lineInitCurve_def]
  exact (((contDiff_const (c := (1 : ℝ))).sub contDiff_id).smul (contDiff_const (c := p))).add
    (contDiff_id.smul (contDiff_const (c := q)))

private lemma curveAccel_lineInitCurve (p q : ℝ³) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveAccel (lineInitCurve p q) t = 0 := by
  rw [curveAccel_eq_deriv_deriv_of_contDiff ht (contDiff_lineInitCurve p q)]
  have hvel : deriv (lineInitCurve p q) = fun _ ↦ q - p := funext fun s ↦ by
    have h1 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).smul_const p
    have h2 := (hasDerivAt_id' s).smul_const q
    exact ((h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])).deriv
  rw [hvel, deriv_const]

/-- Explicit Green-operator realization of one step of the implicit planar PDHG scheme with
fixed endpoints $\gamma(0) = p$, $\gamma(1) = q$ and $\omega = 1$ (Section 5):
$\lambda_{k+1} = \frac{1}{1 + \varepsilon\tau_\lambda}(\lambda_k + \tau_\lambda\langle a,
\gamma_k\rangle)$ and
$\gamma_{k+1}(t) = \gamma_{\mathrm{line}}(t)
+ (1 - \tau_\gamma\partial_t^2)^{-1}\bigl((\gamma_k - \gamma_{\mathrm{line}})
- \tau_\gamma(2\lambda_{k+1} - \lambda_k)a\bigr)(t)$. -/
noncomputable def planarImplicitPdhgNext (a : ℝ³) (ε τLam τGam : ℝ) (p q : ℝ³)
    (u : (ℝ → ℝ) × (ℝ → ℝ³)) : (ℝ → ℝ) × (ℝ → ℝ³) :=
  let lamNext := regDualStep (planarLevelSet a) ε τLam u.1 u.2
  (lamNext, fun t ↦ lineInitCurve p q t +
    planarGreenIntegralRepaired τGam
      (fun s ↦ (u.2 s - lineInitCurve p q s) - τGam • ((2 * lamNext s - u.1 s) • a)) t)
lemma planarImplicitPdhgNext_def (a : ℝ³) (ε τLam τGam : ℝ) (p q : ℝ³)
    (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    planarImplicitPdhgNext a ε τLam τGam p q u =
      let lamNext := regDualStep (planarLevelSet a) ε τLam u.1 u.2
      (lamNext, fun t ↦ lineInitCurve p q t +
        planarGreenIntegralRepaired τGam
          (fun s ↦ (u.2 s - lineInitCurve p q s) - τGam • ((2 * lamNext s - u.1 s) • a)) t) := rfl
@[simp, grind =]
lemma planarImplicitPdhgNext_apply (a : ℝ³) (ε τLam τGam : ℝ) (p q : ℝ³)
    (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    planarImplicitPdhgNext a ε τLam τGam p q u =
      (regDualStep (planarLevelSet a) ε τLam u.1 u.2,
        fun t ↦ lineInitCurve p q t +
          planarGreenIntegralRepaired τGam
            (fun s ↦ (u.2 s - lineInitCurve p q s) -
              τGam • ((2 * regDualStep (planarLevelSet a) ε τLam u.1 u.2 s - u.1 s) • a)) t) := rfl

/-- For $\varepsilon \ge 0$, $\tau_\lambda > 0$, $\tau_\gamma > 0$, and admissible regular state
$(\lambda, \gamma)$ with $\gamma(0) = p$, $\gamma(1) = q$, $\lambda \in C^0([0, 1])$, and
$\gamma \in C^2([0, 1])$, `planarImplicitPdhgNext` produces a valid transition satisfying
`IsPlanarImplicitPdhgStep`. -/
theorem isPlanarImplicitPdhgStep_planarImplicitPdhgNext {a : ℝ³} {ε τLam τGam : ℝ}
    (hε : 0 ≤ ε) (hτLam : 0 < τLam) (hτGam : 0 < τGam) {p q : ℝ³}
    {lam : ℝ → ℝ} {γ : ℝ → ℝ³} (hp : γ 0 = p) (hq : γ 1 = q)
    (hlam : ContinuousOn lam (Set.Icc 0 1)) (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 1)) :
    IsPlanarImplicitPdhgStep a ε τLam τGam p q
      lam (planarImplicitPdhgNext a ε τLam τGam p q (lam, γ)).1
      γ (planarImplicitPdhgNext a ε τLam τGam p q (lam, γ)).2 := by
  set lamNext := regDualStep (planarLevelSet a) ε τLam lam γ
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := (hγ.of_le one_le_two).continuousOn
  have hlamNext_cont : ContinuousOn lamNext (Set.Icc 0 1) :=
    (continuousOn_const (c := 1 / (1 + ε * τLam))).mul
      (hlam.add ((continuousOn_const (c := τLam)).mul
        ((continuousOn_const (c := a)).inner hγ_cont)))
  let rhs : ℝ → ℝ³ := fun s ↦ (γ s - lineInitCurve p q s) - τGam • ((2 * lamNext s - lam s) • a)
  have hrhs_cont : ContinuousOn rhs (Set.Icc 0 1) :=
    (hγ_cont.sub (contDiff_lineInitCurve p q).continuous.continuousOn).sub
      ((continuousOn_const (c := τGam)).smul
        ((((continuousOn_const (c := (2 : ℝ))).mul hlamNext_cont).sub hlam).smul
          (continuousOn_const (c := a))))
  have hw_C2 := contDiffOn_planarGreenIntegralRepaired hτGam hrhs_cont
  have hγNext_C2 : ContDiffOn ℝ 2
      (fun t ↦ lineInitCurve p q t + planarGreenIntegralRepaired τGam rhs t) (Set.Icc 0 1) :=
    fun t ht ↦ ((contDiff_lineInitCurve p q).contDiffOn t ht).add (hw_C2 t ht)
  have hden : 1 + ε * τLam ≠ 0 := by have := mul_nonneg hε hτLam.le; linarith
  refine isPlanarImplicitPdhgStep_iff.mpr ⟨hp, hq, ?_, ?_, hlam, hlamNext_cont, hγ, hγNext_C2, ?_⟩
  · simp [planarImplicitPdhgNext_apply]
  · simp [planarImplicitPdhgNext_apply]
  · intro t ht
    refine ⟨(implicit_regDualStep_iff (φ := planarLevelSet a) hden lam lamNext γ t).mpr rfl, ?_⟩
    have hfun : (planarImplicitPdhgNext a ε τLam τGam p q (lam, γ)).2 =
        fun s ↦ lineInitCurve p q s + planarGreenIntegralRepaired τGam rhs s := rfl
    have hacc : curveAccel (planarImplicitPdhgNext a ε τLam τGam p q (lam, γ)).2 t =
        curveAccel (planarGreenIntegralRepaired τGam rhs) t := by
      rw [hfun, curveAccel_add ht (contDiff_lineInitCurve p q).contDiffOn hw_C2,
        curveAccel_lineInitCurve p q ht, zero_add]
    have hsub := sub_eq_iff_eq_add'.mp (planarGreenIntegralRepaired_ode hτGam hrhs_cont ht)
    change lineInitCurve p q t + planarGreenIntegralRepaired τGam rhs t =
      γ t - τGam • (-curveAccel (planarImplicitPdhgNext a ε τLam τGam p q (lam, γ)).2 t +
        (2 * lamNext t - lam t) • a)
    rw [hacc, smul_add, smul_neg, hsub]
    dsimp only [rhs]; abel

/-- Existence of an infinite iterate sequence $(\lambda_i, \gamma_i)_{i \in \mathbb{N}}$ of the
implicit planar PDHG scheme starting from any initial pair $(\lambda_0, \gamma_0)$ with
$\gamma_0(0) = p$, $\gamma_0(1) = q$, $\lambda_0 \in C^0([0, 1])$, and
$\gamma_0 \in C^2([0, 1])$ (Section 5, Theorem 8). -/
theorem exists_isPlanarImplicitPdhgStep_seq {a : ℝ³} {ε τLam τGam : ℝ}
    (hε : 0 ≤ ε) (hτLam : 0 < τLam) (hτGam : 0 < τGam) {p q : ℝ³}
    {lam₀ : ℝ → ℝ} {γ₀ : ℝ → ℝ³}
    (hp₀ : γ₀ 0 = p) (hq₀ : γ₀ 1 = q)
    (hlam₀ : ContinuousOn lam₀ (Set.Icc 0 1)) (hγ₀ : ContDiffOn ℝ 2 γ₀ (Set.Icc 0 1)) :
    ∃ (lamSeq : ℕ → ℝ → ℝ) (γSeq : ℕ → ℝ → ℝ³),
      lamSeq 0 = lam₀ ∧ γSeq 0 = γ₀ ∧
        ∀ i : ℕ, IsPlanarImplicitPdhgStep a ε τLam τGam p q
          (lamSeq i) (lamSeq (i + 1)) (γSeq i) (γSeq (i + 1)) := by
  let uSeq : ℕ → (ℝ → ℝ) × (ℝ → ℝ³) :=
    Nat.rec (lam₀, γ₀) (fun _ u ↦ planarImplicitPdhgNext a ε τLam τGam p q u)
  have hreg : ∀ i : ℕ, (uSeq i).2 0 = p ∧ (uSeq i).2 1 = q ∧
      ContinuousOn (uSeq i).1 (Set.Icc 0 1) ∧ ContDiffOn ℝ 2 (uSeq i).2 (Set.Icc 0 1) := by
    intro i
    induction i with
    | zero => exact ⟨hp₀, hq₀, hlam₀, hγ₀⟩
    | succ n ih =>
      obtain ⟨hpn, hqn, hlamn, hγn⟩ := ih
      obtain ⟨_, _, hp1, hq1, _, hlam1, _, hγ1, _⟩ := isPlanarImplicitPdhgStep_iff.mp
        (isPlanarImplicitPdhgStep_planarImplicitPdhgNext (a := a) hε hτLam hτGam hpn hqn hlamn hγn)
      exact ⟨hp1, hq1, hlam1, hγ1⟩
  exact ⟨fun i ↦ (uSeq i).1, fun i ↦ (uSeq i).2, rfl, rfl, fun i ↦
    isPlanarImplicitPdhgStep_planarImplicitPdhgNext (a := a) hε hτLam hτGam
      (hreg i).1 (hreg i).2.1 (hreg i).2.2.1 (hreg i).2.2.2⟩

/-- Existence plus $O(1/k)$ ergodic saddle-point convergence from arbitrary regular initial data
$(\lambda_0, \gamma_0)$ on $[0, 1]$ (Theorem 8). -/
theorem planar_pdhg_ergodic_convergence_from_init {a : ℝ³} {ε τLam τGam : ℝ}
    (hε : 0 ≤ ε) (hτLam : 0 < τLam) (hτGam : 0 < τGam) (hstep_sz : τLam * τGam * ‖a‖ ^ 2 < 1)
    {p q : ℝ³} {lam₀ : ℝ → ℝ} {γ₀ : ℝ → ℝ³}
    (hp₀ : γ₀ 0 = p) (hq₀ : γ₀ 1 = q)
    (hlam₀ : ContinuousOn lam₀ (Set.Icc 0 1)) (hγ₀ : ContDiffOn ℝ 2 γ₀ (Set.Icc 0 1)) :
    ∃ (lamSeq : ℕ → ℝ → ℝ) (γSeq : ℕ → ℝ → ℝ³),
      lamSeq 0 = lam₀ ∧ γSeq 0 = γ₀ ∧
        (∀ i : ℕ, IsPlanarImplicitPdhgStep a ε τLam τGam p q
          (lamSeq i) (lamSeq (i + 1)) (γSeq i) (γSeq (i + 1))) ∧
        ∀ {k : ℕ}, 1 ≤ k → ∀ {γ : ℝ → ℝ³} {lam : ℝ → ℝ},
          ContDiffOn ℝ 1 γ (Set.Icc 0 1) → γ 0 = p → γ 1 = q →
          ContinuousOn lam (Set.Icc 0 1) →
          regGeodesicLagrangian (planarLevelSet a) ε (ergodicPrimalAvg γSeq k) lam -
            regGeodesicLagrangian (planarLevelSet a) ε γ (ergodicDualAvg lamSeq k) ≤
            (1 / (2 * (k : ℝ))) * pdhgMetricNormSq a τLam τGam (lam₀ - lam, γ₀ - γ) := by
  obtain ⟨lamSeq, γSeq, h0_lam, h0_γ, hseq⟩ :=
    exists_isPlanarImplicitPdhgStep_seq hε hτLam hτGam hp₀ hq₀ hlam₀ hγ₀
  refine ⟨lamSeq, γSeq, h0_lam, h0_γ, hseq, fun {k} hk {γ lam} hγ hp hq hlam ↦ ?_⟩
  rw [← h0_lam, ← h0_γ]
  exact planar_pdhg_ergodic_convergence hε hτLam hτGam hstep_sz hseq hk hγ hp hq hlam

/-- Intended-domain witness instantiation of Theorem 8 on the horizontal plane
$\{x \in \mathbb{R}^3 \mid \langle e_2, x\rangle = 0\}$ connecting $p = e_0$ to $q = e_1$ along the
stationary geodesic $\gamma^*(t) = (1 - t)e_0 + t e_1$, $\lambda^*(t) = 0$ with
$\tau_\lambda = \tau_\gamma = 1/2$ ($\tau_\lambda \tau_\gamma \|e_2\|^2 = 1/4 < 1$). -/
theorem planar_pdhg_ergodic_convergence_horizontal_plane {ε : ℝ} (hε : 0 ≤ ε)
    {k : ℕ} (hk : 1 ≤ k) {γ : ℝ → ℝ³} {lam : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) (hp : γ 0 = stdBasisVec 0) (hq : γ 1 = stdBasisVec 1)
    (hlam : ContinuousOn lam (Set.Icc 0 1)) :
    let γ₀ := lineInitCurve (stdBasisVec 0) (stdBasisVec 1)
    regGeodesicLagrangian (planarLevelSet (stdBasisVec 2)) ε
        (ergodicPrimalAvg (fun _ ↦ γ₀) k) lam -
      regGeodesicLagrangian (planarLevelSet (stdBasisVec 2)) ε
        γ (ergodicDualAvg (fun _ ↦ zeroDualInit) k) ≤
      (1 / (2 * (k : ℝ))) *
        pdhgMetricNormSq (stdBasisVec 2) (1 / 2) (1 / 2) (zeroDualInit - lam, γ₀ - γ) := by
  intro γ₀
  have hstep_sz : (1 / 2 : ℝ) * (1 / 2 : ℝ) * ‖(stdBasisVec 2 : ℝ³)‖ ^ 2 < 1 := by
    rw [norm_stdBasisVec]; norm_num
  have hγ₀_C2 : ContDiff ℝ 2 γ₀ := contDiff_lineInitCurve _ _
  have hseq : ∀ i : ℕ, IsPlanarImplicitPdhgStep (stdBasisVec 2) ε (1 / 2) (1 / 2)
      (stdBasisVec 0) (stdBasisVec 1) zeroDualInit zeroDualInit γ₀ γ₀ := fun _ ↦
    isPlanarImplicitPdhgStep_iff.mpr ⟨lineInitCurve_zero _ _, lineInitCurve_one _ _,
      lineInitCurve_zero _ _, lineInitCurve_one _ _, continuousOn_const, continuousOn_const,
      hγ₀_C2.contDiffOn, hγ₀_C2.contDiffOn, fun t ht ↦ by
        have horth : ⟪(stdBasisVec 2 : ℝ³), γ₀ t⟫_ℝ = 0 := by
          dsimp only [γ₀]; rw [lineInitCurve_apply, inner_add_right, real_inner_smul_right,
            real_inner_smul_right, inner_stdBasisVec, inner_stdBasisVec]; norm_num
        have hacc0 : curveAccel γ₀ t = 0 := curveAccel_lineInitCurve _ _ ht
        simp [horth, hacc0]⟩
  exact planar_pdhg_ergodic_convergence hε (by norm_num) (by norm_num) hstep_sz hseq hk
    hγ hp hq hlam

/-- Genuinely non-stationary witness instantiation of Theorem 8 on the horizontal plane
$\{x \in \mathbb{R}^3 \mid \langle e_2, x\rangle = 0\}$ connecting $p = e_0$ to $q = e_1$ with
$\varepsilon = 1$, $\tau_\lambda = \tau_\gamma = 1/2$, and perturbed quadratic initial curve
$\gamma_0(t) = (1 - t)e_0 + t(1 - t)e_2 + t e_1$ leaving the plane
($\langle e_2, \gamma_0(1/2)\rangle = 1/4 \ne 0$, so $\lambda_1(1/2) \ne \lambda_0(1/2)$). -/
theorem planar_pdhg_ergodic_convergence_nonstationary_witness :
    let a : ℝ³ := stdBasisVec 2
    let p : ℝ³ := stdBasisVec 0
    let q : ℝ³ := stdBasisVec 1
    let γ₀ : ℝ → ℝ³ := randomQuadInitCurve p q a 1
    ∃ (lamSeq : ℕ → ℝ → ℝ) (γSeq : ℕ → ℝ → ℝ³),
      lamSeq 0 = zeroDualInit ∧ γSeq 0 = γ₀ ∧
        (∀ i : ℕ, IsPlanarImplicitPdhgStep a 1 (1 / 2) (1 / 2) p q
          (lamSeq i) (lamSeq (i + 1)) (γSeq i) (γSeq (i + 1))) ∧
        lamSeq 1 (1 / 2) ≠ lamSeq 0 (1 / 2) ∧
        ∀ {k : ℕ}, 1 ≤ k → ∀ {γ : ℝ → ℝ³} {lam : ℝ → ℝ},
          ContDiffOn ℝ 1 γ (Set.Icc 0 1) → γ 0 = p → γ 1 = q →
          ContinuousOn lam (Set.Icc 0 1) →
          regGeodesicLagrangian (planarLevelSet a) 1 (ergodicPrimalAvg γSeq k) lam -
            regGeodesicLagrangian (planarLevelSet a) 1 γ (ergodicDualAvg lamSeq k) ≤
            (1 / (2 * (k : ℝ))) * pdhgMetricNormSq a (1 / 2) (1 / 2) (zeroDualInit - lam, γ₀ -
              γ) := by
  intro a p q γ₀
  have hstep_sz : (1 / 2 : ℝ) * (1 / 2 : ℝ) * ‖a‖ ^ 2 < 1 := by
    dsimp only [a]; rw [norm_stdBasisVec]; norm_num
  have hγ₀_C2 : ContDiff ℝ 2 γ₀ := by
    dsimp only [γ₀]; rw [randomQuadInitCurve_def]
    have hpoly : ContDiff ℝ 2 (fun t : ℝ ↦ (1 : ℝ) * (1 - t) * t) :=
      ((contDiff_const (c := (1 : ℝ))).mul
        ((contDiff_const (c := (1 : ℝ))).sub contDiff_id)).mul contDiff_id
    exact ((((contDiff_const (c := (1 : ℝ))).sub contDiff_id).smul
      (contDiff_const (c := p))).add (hpoly.smul (contDiff_const (c := a)))).add
      (contDiff_id.smul (contDiff_const (c := q)))
  obtain ⟨lamSeq, γSeq, h0_lam, h0_γ, hseq, hconv⟩ :=
    planar_pdhg_ergodic_convergence_from_init zero_le_one (by norm_num) (by norm_num) hstep_sz
      (randomQuadInitCurve_zero p q a 1) (randomQuadInitCurve_one p q a 1)
      continuousOn_const hγ₀_C2.contDiffOn
  refine ⟨lamSeq, γSeq, h0_lam, h0_γ, hseq, ?_, hconv⟩
  have hstep0 := (isPlanarImplicitPdhgStep_iff.mp (hseq 0)).2.2.2.2.2.2.2.2 (1 / 2) (by norm_num)
  have hlam0_half : lamSeq 0 (1 / 2) = 0 := by rw [h0_lam]; rfl
  have hinner_half : ⟪a, γSeq 0 (1 / 2)⟫_ℝ = 1 / 4 := by
    rw [h0_γ]; dsimp only [γ₀, a, p, q]
    rw [randomQuadInitCurve_apply, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, inner_stdBasisVec, inner_stdBasisVec,
      inner_stdBasisVec]; norm_num
  have hlam1_eq := hstep0.1
  rw [hlam0_half, hinner_half] at hlam1_eq
  rw [hlam0_half]; linarith

/-! ### Section 6: General Lagrangian saddle-point functional and regularized PDHG update -/

/-- General Lagrangian saddle-point functional
$\mathcal{L}_{\mathrm{gen}}[\gamma, \lambda] = \int_0^1 L(\gamma(t), \dot{\gamma}(t))\,dt
+ \int_0^1 \lambda(t)\varphi(\gamma(t))\,dt$ (Section 6). -/
noncomputable def generalGeodesicLagrangian (L : ℝ³ → ℝ³ → ℝ) (φ : ℝ³ → ℝ)
    (γ : ℝ → ℝ³) (lam : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, L (γ t) (curveVel γ t)) + ∫ t in (0 : ℝ)..1, lam t * φ (γ t)
lemma generalGeodesicLagrangian_def (L : ℝ³ → ℝ³ → ℝ) (φ : ℝ³ → ℝ)
    (γ : ℝ → ℝ³) (lam : ℝ → ℝ) :
    generalGeodesicLagrangian L φ γ lam =
      (∫ t in (0 : ℝ)..1, L (γ t) (curveVel γ t)) + ∫ t in (0 : ℝ)..1, lam t * φ (γ t) := rfl

/-- Euler-Lagrange variational derivative
$E_L(\gamma, t) = \nabla_x L(\gamma(t), \dot{\gamma}(t))
- \frac{d}{dt}\nabla_v L(\gamma(t), \dot{\gamma}(t))$ of a general Lagrangian
$L \colon \mathbb{R}^3 \times \mathbb{R}^3 \to \mathbb{R}$ along $\gamma$ on $[0, 1]$
(Section 6). -/
noncomputable def lagrangianEulerLagrange (L : ℝ³ → ℝ³ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  gradient (fun x ↦ L x (curveVel γ t)) (γ t) -
    derivWithin (fun s ↦ gradient (fun v ↦ L (γ s) v) (curveVel γ s)) (Set.Icc 0 1) t
lemma lagrangianEulerLagrange_def (L : ℝ³ → ℝ³ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    lagrangianEulerLagrange L γ t =
      gradient (fun x ↦ L x (curveVel γ t)) (γ t) -
        derivWithin (fun s ↦ gradient (fun v ↦ L (γ s) v) (curveVel γ s)) (Set.Icc 0 1) t := rfl

/-- For the kinetic Lagrangian $L(x, v) = \frac{1}{2}\|v\|^2$, `lagrangianEulerLagrange` reduces
to $-\ddot{\gamma}(t)$. -/
theorem lagrangianEulerLagrange_kinetic (γ : ℝ → ℝ³) (t : ℝ) :
    lagrangianEulerLagrange (fun _ v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) γ t = -curveAccel γ t := by
  rw [lagrangianEulerLagrange_def]
  have hgrad_x : gradient (fun _ : ℝ³ ↦ (1 / 2 : ℝ) * ‖curveVel γ t‖ ^ 2) (γ t) = 0 :=
    (hasGradientAt_const (γ t) _).gradient
  have hgrad_v : ∀ w : ℝ³, gradient (fun v : ℝ³ ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) w = w := fun w ↦ by
    have hfd_in : HasFDerivAt (fun v : ℝ³ ↦ ⟪v, v⟫_ℝ)
        (InnerProductSpace.toDual ℝ ℝ³ ((2 : ℝ) • w)) w := by
      refine ((hasFDerivAt_id w).inner (𝕜 := ℝ) (hasFDerivAt_id w)).congr_fderiv ?_
      ext h
      simp only [id_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, map_smul, smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      rw [real_inner_comm h w]; ring
    have hfd : HasFDerivAt (fun v : ℝ³ ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2)
        (InnerProductSpace.toDual ℝ ℝ³ w) w := by
      have heq : (fun v : ℝ³ ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) = fun v : ℝ³ ↦ (1 / 2 : ℝ) * ⟪v, v⟫_ℝ :=
        funext fun v ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]
      refine (hfd_in.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext h; simp [InnerProductSpace.toDual_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hfun_v : (fun s ↦ gradient (fun v : ℝ³ ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) (curveVel γ s)) =
      curveVel γ := funext fun s ↦ hgrad_v (curveVel γ s)
  rw [hgrad_x, hfun_v, ← curveAccel_def, zero_sub]

/-- Primal update for the general Lagrangian PDHG iteration (Section 6):
$\gamma_{k+1}(t) = \gamma_k(t) - \tau_\gamma(E_L(\gamma_k, t)
+ \tilde{\lambda}_{k+1}(t)\nabla\varphi(\gamma_k(t)))$. -/
noncomputable def generalLagrangianPdhgPrimalStep (L : ℝ³ → ℝ³ → ℝ)
    (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  γ t - τGam •
    (lagrangianEulerLagrange L γ t + pdhgExtrapolatedDual φ ε τLam ω lam γ t • gradient φ (γ t))
lemma generalLagrangianPdhgPrimalStep_def (L : ℝ³ → ℝ³ → ℝ)
    (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    generalLagrangianPdhgPrimalStep L φ ε τLam τGam ω lam γ =
      fun t ↦ γ t - τGam •
        (lagrangianEulerLagrange L γ t +
          pdhgExtrapolatedDual φ ε τLam ω lam γ t • gradient φ (γ t)) := rfl
@[simp, grind =]
lemma generalLagrangianPdhgPrimalStep_apply (L : ℝ³ → ℝ³ → ℝ)
    (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    generalLagrangianPdhgPrimalStep L φ ε τLam τGam ω lam γ t =
      γ t - τGam •
        (lagrangianEulerLagrange L γ t +
          pdhgExtrapolatedDual φ ε τLam ω lam γ t • gradient φ (γ t)) := rfl

/-- Combined regularized PDHG update $(\lambda_k, \gamma_k) \mapsto (\lambda_{k+1}, \gamma_{k+1})$
for a general Lagrangian (Section 6). -/
noncomputable def generalLagrangianPdhgStep (L : ℝ³ → ℝ³ → ℝ)
    (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) : (ℝ → ℝ) × (ℝ → ℝ³) :=
  (regDualStep φ ε τLam u.1 u.2,
    generalLagrangianPdhgPrimalStep L φ ε τLam τGam ω u.1 u.2)
lemma generalLagrangianPdhgStep_def (L : ℝ³ → ℝ³ → ℝ)
    (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    generalLagrangianPdhgStep L φ ε τLam τGam ω u =
      (regDualStep φ ε τLam u.1 u.2,
        generalLagrangianPdhgPrimalStep L φ ε τLam τGam ω u.1 u.2) := rfl
@[simp, grind =]
lemma generalLagrangianPdhgStep_apply (L : ℝ³ → ℝ³ → ℝ)
    (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    generalLagrangianPdhgStep L φ ε τLam τGam ω u =
      (regDualStep φ ε τLam u.1 u.2,
        generalLagrangianPdhgPrimalStep L φ ε τLam τGam ω u.1 u.2) := rfl

/-- When $L(x, v) = \frac{1}{2}\|v\|^2$, `generalLagrangianPdhgStep` reduces identically to the
accelerated geodesic PDHG step `pdhgStep`. -/
theorem generalLagrangianPdhgStep_kinetic_eq_pdhgStep
    (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    generalLagrangianPdhgStep (fun _ v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) φ ε τLam τGam ω u =
      pdhgStep φ ε τLam τGam ω u :=
  Prod.ext rfl (funext fun t ↦ by
    dsimp only [generalLagrangianPdhgStep_apply, pdhgStep_apply]
    rw [generalLagrangianPdhgPrimalStep_apply, lagrangianEulerLagrange_kinetic,
      pdhgPrimalStep_apply])

end Papers.arxiv_2601_23244
