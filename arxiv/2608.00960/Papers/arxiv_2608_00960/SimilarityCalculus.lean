module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yavkreet Swami and Amneet Pal Singh Bhalla, "Self-similar structure of non-isothermal
variable-density mushy Stefan problems and an improved low-Mach enthalpy method",
arXiv:2608.00960, https://arxiv.org/abs/2608.00960. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_00960.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Similarity Coordinates, Chain-Rule Calculus, and PDE–ODE Equivalences

Self-similar coordinate transformation, moving-front geometry, chain-rule derivative identities,
mean-value constancy helpers, equal-density mass-conservation velocity vanishing, and
bidirectional heat PDE–similarity ODE equivalences for the 1D mushy Stefan solidification problem.

## Main declarations

- `Papers.arxiv_2608_00960.similarityVar`, `Papers.arxiv_2608_00960.frontPos`,
  `Papers.arxiv_2608_00960.mushyWidth`, `Papers.arxiv_2608_00960.mushyWidth_eq`,
  `Papers.arxiv_2608_00960.mushyWidth_pos`, `Papers.arxiv_2608_00960.strictMonoOn_mushyWidth`
- `Papers.arxiv_2608_00960.solid_region_iff`, `Papers.arxiv_2608_00960.mushy_region_iff`,
  `Papers.arxiv_2608_00960.liquid_region_iff`
- `Papers.arxiv_2608_00960.hasDerivAt_similarityVar_t`,
  `Papers.arxiv_2608_00960.hasDerivAt_similarityVar_x`,
  `Papers.arxiv_2608_00960.hasDerivAt_similarity_t`,
  `Papers.arxiv_2608_00960.deriv_similarity_t`,
  `Papers.arxiv_2608_00960.hasDerivAt_similarity_x`,
  `Papers.arxiv_2608_00960.deriv_similarity_x`,
  `Papers.arxiv_2608_00960.hasDerivAt_similarity_xx`,
  `Papers.arxiv_2608_00960.deriv_similarity_xx`
- `Papers.arxiv_2608_00960.eq_of_continuousOn_deriv_zero`,
  `Papers.arxiv_2608_00960.eq_of_continuousOn_Ici_deriv_zero`,
  `Papers.arxiv_2608_00960.tendsto_similarityVar_initial_atTop`,
  `Papers.arxiv_2608_00960.heat_pde_eq_similarity_ode_iff`
- `Papers.arxiv_2608_00960.velocity_vanishes_of_eq_density_mass_conservation`,
  `Papers.arxiv_2608_00960.heat_solid_eq_similarity_ode_iff`,
  `Papers.arxiv_2608_00960.heat_mush_eq_similarity_ode_iff`,
  `Papers.arxiv_2608_00960.heat_liquid_eq_similarity_ode_iff`

## Source correspondence

- `paper.tex` (`subsec_matched_density_mushy_stefan`):
  - `eqn_mushy_stefan_regions`, `eqn_eta_definition`, `eqn_interface_similarity`,
    `eqn_eta_regions`, `eqn_st_pc`: similarity variable, front positions, mushy width,
    and physical/similarity region equivalences.
  - `eqn_similarity_derivatives`, `eqn_Tt_similarity`, `eqn_Tx_similarity`,
    `eqn_Txx_similarity`: similarity chain-rule derivative formulas.
  - `eqn_mass`, `eqn_heat_equations_matched_summary`, `eqn_similarity_odes_matched`:
    equal-density zero velocity and bidirectional heat PDE–similarity ODE equivalences.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Filter Set
open scoped Topology

/-! ### 1. Similarity Variable, Moving Fronts, and Region Equivalences -/

/-- Similarity variable $\eta(x, t) = x / (2\sqrt{t})$. -/
noncomputable def similarityVar (x t : ℝ) : ℝ := x / (2 * Real.sqrt t)

/-- Unfolding identity for `similarityVar`. -/
lemma similarityVar_def (x t : ℝ) : similarityVar x t = x / (2 * Real.sqrt t) := by rfl

/-- At $x = 0$, the similarity variable vanishes: $\eta(0, t) = 0$. -/
@[simp] lemma similarityVar_zero (t : ℝ) : similarityVar 0 t = 0 := by
  rw [similarityVar_def, zero_div]

/-- Nonnegativity of $\eta(x, t)$ for $x \ge 0$. -/
lemma similarityVar_nonneg {x t : ℝ} (hx : 0 ≤ x) : 0 ≤ similarityVar x t :=
  similarityVar_def x t ▸ div_nonneg hx (mul_nonneg (by norm_num) (Real.sqrt_nonneg t))

/-- Strict positivity of $\eta(x, t)$ for $x > 0$ and $t > 0$. -/
lemma similarityVar_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) : 0 < similarityVar x t :=
  similarityVar_def x t ▸ div_pos hx (mul_pos (by norm_num) (Real.sqrt_pos.mpr ht))

/-- Moving front trajectory $s(t) = 2 \lambda \sqrt{t}$. -/
noncomputable def frontPos (lambdaVal t : ℝ) : ℝ := 2 * lambdaVal * Real.sqrt t

/-- Unfolding identity for `frontPos`. -/
lemma frontPos_def (lambdaVal t : ℝ) :
    frontPos lambdaVal t = 2 * lambdaVal * Real.sqrt t := by rfl

/-- Initial front location at $t = 0$: $s(0) = 0$. -/
@[simp] lemma frontPos_zero_time (lambdaVal : ℝ) : frontPos lambdaVal 0 = 0 := by
  rw [frontPos_def, Real.sqrt_zero, mul_zero]

/-- Stationary front for $\lambda = 0$: $s(t) = 0$. -/
@[simp] lemma frontPos_zero_lambda (t : ℝ) : frontPos 0 t = 0 := by
  rw [frontPos_def, mul_zero, zero_mul]

/-- Strict positivity of the moving front $s(t) > 0$ for $\lambda > 0$ and $t > 0$. -/
lemma frontPos_pos {lambdaVal t : ℝ} (hlam : 0 < lambdaVal) (ht : 0 < t) :
    0 < frontPos lambdaVal t :=
  frontPos_def lambdaVal t ▸ mul_pos (mul_pos (by norm_num) hlam) (Real.sqrt_pos.mpr ht)

/-- Strict monotonicity of the moving front in $\lambda$ at any time $t > 0$. -/
lemma frontPos_lt_frontPos {lam1 lam2 t : ℝ} (hlam : lam1 < lam2) (ht : 0 < t) :
    frontPos lam1 t < frontPos lam2 t := by
  rw [frontPos_def, frontPos_def]
  exact mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.mpr ht)

/-- Evaluating $\eta(s(t), t)$ along $s(t) = 2\lambda\sqrt{t}$ recovers $\lambda$ for
$t > 0$. -/
@[simp] lemma similarityVar_frontPos (lambdaVal : ℝ) {t : ℝ} (ht : 0 < t) :
    similarityVar (frontPos lambdaVal t) t = lambdaVal := by
  rw [similarityVar_def, frontPos_def]
  have hsq : 2 * Real.sqrt t ≠ 0 := (mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)).ne'
  field_simp [hsq]

/-- Width of the mushy region $w(t) = s_2(t) - s_1(t)$. -/
noncomputable def mushyWidth (lambdas lambdal t : ℝ) : ℝ :=
  frontPos lambdal t - frontPos lambdas t

/-- Unfolding identity for `mushyWidth`. -/
lemma mushyWidth_def (lambdas lambdal t : ℝ) :
    mushyWidth lambdas lambdal t = frontPos lambdal t - frontPos lambdas t := by rfl

/-- Closed-form $\sqrt{t}$-growth formula $w(t) = 2(\lambda^{\mathrm{L}} -
\lambda^{\mathrm{S}})\sqrt{t}$. -/
theorem mushyWidth_eq (lambdas lambdal t : ℝ) :
    mushyWidth lambdas lambdal t = 2 * (lambdal - lambdas) * Real.sqrt t := by
  rw [mushyWidth_def, frontPos_def, frontPos_def]; ring

/-- Strict positivity of the mushy-zone width for $\lambda^{\mathrm{S}} < \lambda^{\mathrm{L}}$
and $t > 0$. -/
theorem mushyWidth_pos {lambdas lambdal t : ℝ} (hlam : lambdas < lambdal) (ht : 0 < t) :
    0 < mushyWidth lambdas lambdal t := by
  rw [mushyWidth_eq]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlam)) (Real.sqrt_pos.mpr ht)

/-- Strict monotonicity of the mushy-zone width in $t \ge 0$ when
$\lambda^{\mathrm{S}} < \lambda^{\mathrm{L}}$. -/
theorem strictMonoOn_mushyWidth {lambdas lambdal : ℝ} (hlam : lambdas < lambdal) :
    StrictMonoOn (mushyWidth lambdas lambdal) (Ici 0) := by
  intro t1 ht1 t2 _ h12; rw [mushyWidth_eq, mushyWidth_eq]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ht1 h12)
    (mul_pos (by norm_num) (sub_pos.mpr hlam))

/-- Equivalence between physical solid region $0 < x < s_1(t)$ and similarity solid region
$0 < \eta < \lambda^{\mathrm{S}}$ for $t > 0$. -/
theorem solid_region_iff {lambdas x t : ℝ} (ht : 0 < t) :
    (0 < x ∧ x < frontPos lambdas t) ↔
      (0 < similarityVar x t ∧ similarityVar x t < lambdas) := by
  have hden : 0 < 2 * Real.sqrt t := mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)
  rw [similarityVar_def, frontPos_def, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Equivalence between physical mushy region $s_1(t) < x < s_2(t)$ and similarity mushy region
$\lambda^{\mathrm{S}} < \eta < \lambda^{\mathrm{L}}$ for $t > 0$. -/
theorem mushy_region_iff {lambdas lambdal x t : ℝ} (ht : 0 < t) :
    (frontPos lambdas t < x ∧ x < frontPos lambdal t) ↔
      (lambdas < similarityVar x t ∧ similarityVar x t < lambdal) := by
  have hden : 0 < 2 * Real.sqrt t := mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)
  rw [similarityVar_def, frontPos_def, frontPos_def, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Equivalence between physical liquid region $x > s_2(t)$ and similarity liquid region
$\eta > \lambda^{\mathrm{L}}$ for $t > 0$. -/
theorem liquid_region_iff {lambdal x t : ℝ} (ht : 0 < t) :
    frontPos lambdal t < x ↔ lambdal < similarityVar x t := by
  have hden : 0 < 2 * Real.sqrt t := mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)
  rw [similarityVar_def, frontPos_def, lt_div_iff₀ hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 2. Similarity Chain-Rule Derivative Identities -/

/-- Time derivative of the similarity variable $\eta(x, t) = x / (2\sqrt{t})$ for $t > 0$. -/
theorem hasDerivAt_similarityVar_t (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ similarityVar x s) (-(similarityVar x t / (2 * t))) t := by
  have hden := (Real.hasDerivAt_sqrt ht.ne').const_mul 2
  have hmul := (hden.inv (mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)).ne').const_mul x
  change HasDerivAt (fun s ↦ x * (2 * Real.sqrt s)⁻¹) _ t at hmul
  have hcongr : (fun s ↦ x * (2 * Real.sqrt s)⁻¹) = fun s ↦ similarityVar x s := by
    funext s; rw [similarityVar_def, div_eq_mul_inv]
  rw [hcongr] at hmul; convert hmul using 1; rw [similarityVar_def]
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  field_simp [(Real.sqrt_pos.mpr ht).ne']; rw [hsq]

/-- Spatial derivative of the similarity variable $\eta(x, t) = x / (2\sqrt{t})$. -/
theorem hasDerivAt_similarityVar_x (x t : ℝ) :
    HasDerivAt (fun y ↦ similarityVar y t) (1 / (2 * Real.sqrt t)) x :=
  (hasDerivAt_id x).div_const (2 * Real.sqrt t)

/-- First time derivative of $T(x, t) = \Theta(\eta)$ for $t > 0$:
$\partial_t T = -(\eta / (2t))\,\Theta'(\eta)$. -/
theorem hasDerivAt_similarity_t {Θ : ℝ → ℝ} {d1 x t : ℝ} (ht : 0 < t)
    (hΘ : HasDerivAt Θ d1 (similarityVar x t)) :
    HasDerivAt (fun s ↦ Θ (similarityVar x s)) (-(similarityVar x t / (2 * t)) * d1) t := by
  simpa only [Function.comp_def, mul_comm d1] using hΘ.comp t (hasDerivAt_similarityVar_t x ht)

/-- `deriv` form of the first time derivative of $T(x, t) = \Theta(\eta)$ for $t > 0$. -/
theorem deriv_similarity_t {Θ : ℝ → ℝ} {d1 x t : ℝ} (ht : 0 < t)
    (hΘ : HasDerivAt Θ d1 (similarityVar x t)) :
    deriv (fun s ↦ Θ (similarityVar x s)) t = -(similarityVar x t / (2 * t)) * d1 :=
  (hasDerivAt_similarity_t ht hΘ).deriv

/-- First spatial derivative of $T(x, t) = \Theta(\eta)$:
$\partial_x T = (1 / (2\sqrt{t}))\,\Theta'(\eta)$. -/
theorem hasDerivAt_similarity_x {Θ : ℝ → ℝ} {d1 x t : ℝ}
    (hΘ : HasDerivAt Θ d1 (similarityVar x t)) :
    HasDerivAt (fun y ↦ Θ (similarityVar y t)) ((1 / (2 * Real.sqrt t)) * d1) x := by
  simpa only [Function.comp_def, mul_comm d1] using hΘ.comp x (hasDerivAt_similarityVar_x x t)

/-- `deriv` form of the first spatial derivative of $T(x, t) = \Theta(\eta)$. -/
theorem deriv_similarity_x {Θ : ℝ → ℝ} {d1 x t : ℝ}
    (hΘ : HasDerivAt Θ d1 (similarityVar x t)) :
    deriv (fun y ↦ Θ (similarityVar y t)) x = (1 / (2 * Real.sqrt t)) * d1 :=
  (hasDerivAt_similarity_x hΘ).deriv

/-- Second spatial derivative of $T(x, t) = \Theta(\eta)$ for $t > 0$:
$\partial_{xx} T = (1 / (4t))\,\Theta''(\eta)$. -/
theorem hasDerivAt_similarity_xx {Θ Θ' : ℝ → ℝ} {d2 x t : ℝ} (ht : 0 < t)
    (hΘ1 : ∀ᶠ η in 𝓝 (similarityVar x t), HasDerivAt Θ (Θ' η) η)
    (hΘ2 : HasDerivAt Θ' d2 (similarityVar x t)) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ Θ (similarityVar z t)) y) ((1 / (4 * t)) * d2) x := by
  have hev : (fun y ↦ deriv (fun z ↦ Θ (similarityVar z t)) y) =ᶠ[𝓝 x]
      fun y ↦ (1 / (2 * Real.sqrt t)) * Θ' (similarityVar y t) := by
    filter_upwards [(hasDerivAt_similarityVar_x x t).continuousAt.preimage_mem_nhds hΘ1]
      with y hy using deriv_similarity_x hy
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hcomp := (hΘ2.comp x (hasDerivAt_similarityVar_x x t)).const_mul (1 / (2 * Real.sqrt t))
  change HasDerivAt (fun y ↦ (1 / (2 * Real.sqrt t)) * Θ' (similarityVar y t)) _ x at hcomp
  convert hcomp using 1
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  field_simp [(Real.sqrt_pos.mpr ht).ne']; rw [hsq]; ring

/-- `deriv` form of the second spatial derivative of $T(x, t) = \Theta(\eta)$ for $t > 0$. -/
theorem deriv_similarity_xx {Θ Θ' : ℝ → ℝ} {d2 x t : ℝ} (ht : 0 < t)
    (hΘ1 : ∀ᶠ η in 𝓝 (similarityVar x t), HasDerivAt Θ (Θ' η) η)
    (hΘ2 : HasDerivAt Θ' d2 (similarityVar x t)) :
    deriv (fun y ↦ deriv (fun z ↦ Θ (similarityVar z t)) y) x = (1 / (4 * t)) * d2 :=
  (hasDerivAt_similarity_xx ht hΘ1 hΘ2).deriv

/-! ### 3. Shared Mean-Value/Limit Helpers, Zero Velocity, and PDE–ODE Equivalences -/

/-- A function continuous on $[a, b]$ and differentiable with zero derivative on $(a, b)$
satisfies $f(b) = f(a)$. -/
lemma eq_of_continuousOn_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hz : ∀ x ∈ Ioo a b, deriv f x = 0) : f b = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt hc
      fun x hx ↦ (hd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    rw [hz c hc_mem, eq_comm, div_eq_zero_iff] at hc_eq
    rcases hc_eq with hnum | hden <;> linarith

/-- A function continuous on $[a, \infty)$ and differentiable with zero derivative on
$(a, \infty)$ satisfies $f(x) = f(a)$ for all $x \ge a$. -/
lemma eq_of_continuousOn_Ici_deriv_zero {f : ℝ → ℝ} {a x : ℝ} (hax : a ≤ x)
    (hc : ContinuousOn f (Ici a)) (hd : DifferentiableOn ℝ f (Ioi a))
    (hz : ∀ y ∈ Ioi a, deriv f y = 0) : f x = f a :=
  eq_of_continuousOn_deriv_zero hax (hc.mono Icc_subset_Ici_self)
    (hd.mono Ioo_subset_Ioi_self) fun y hy ↦ hz y hy.1

/-- Initial-time divergence of the similarity variable: for any fixed $x > 0$,
$\eta(x, t) = x / (2\sqrt{t}) \to +\infty$ as $t \to 0^+$. -/
lemma tendsto_similarityVar_initial_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ similarityVar x t) (𝓝[>] 0) atTop := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ)).tendsto).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ ht ↦ Real.sqrt_pos.mpr ht⟩
  have h2sqrt : Tendsto (fun t ↦ 2 * Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun _ ht ↦
      mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)⟩
    simpa using (tendsto_const_nhds.mul (hsqrt.mono_right nhdsWithin_le_nhds) :
      Tendsto (fun t : ℝ ↦ 2 * Real.sqrt t) (𝓝[>] 0) (𝓝 (2 * 0)))
  refine ((tendsto_inv_nhdsGT_zero.comp h2sqrt).const_mul_atTop hx).congr fun t ↦ ?_
  dsimp only [Function.comp_def]; rw [similarityVar_def, div_eq_mul_inv]

/-- Equal-density mass conservation implies vanishing velocity everywhere on $[0, \infty)$:
if $u$ is continuous on $[0, \infty)$ with $u(0) = 0$, differentiable on $(0, s_1)$, $(s_1, s_2)$,
and $(s_2, \infty)$, and $\partial_x (\rho u) = 0$ on each open region for constant $\rho > 0$,
then $u(x) = 0$ for all $x \ge 0$. -/
theorem velocity_vanishes_of_eq_density_mass_conservation {ρ s1 s2 : ℝ} {u : ℝ → ℝ}
    (hρ : 0 < ρ) (hs1 : 0 < s1) (hs12 : s1 < s2)
    (hcont : ContinuousOn u (Ici 0)) (hu0 : u 0 = 0)
    (hd1 : DifferentiableOn ℝ u (Ioo 0 s1)) (hd2 : DifferentiableOn ℝ u (Ioo s1 s2))
    (hd3 : DifferentiableOn ℝ u (Ioi s2))
    (hmass : ∀ x ∈ Ioo 0 s1 ∪ Ioo s1 s2 ∪ Ioi s2, deriv (fun y ↦ ρ * u y) x = 0) :
    ∀ x ≥ 0, u x = 0 := by
  have hderiv_zero : ∀ x ∈ Ioo 0 s1 ∪ Ioo s1 s2 ∪ Ioi s2, deriv u x = 0 := fun x hx ↦ by
    have hdiff_at : DifferentiableAt ℝ u x := by
      rcases hx with (hx1 | hx2) | hx3
      · exact hd1.differentiableAt (isOpen_Ioo.mem_nhds hx1)
      · exact hd2.differentiableAt (isOpen_Ioo.mem_nhds hx2)
      · exact hd3.differentiableAt (isOpen_Ioi.mem_nhds hx3)
    have hmul : deriv (fun y ↦ ρ * u y) x = ρ * deriv u x :=
      (hdiff_at.hasDerivAt.const_mul ρ).deriv
    exact (mul_eq_zero.mp (hmul ▸ hmass x hx)).resolve_left hρ.ne'
  have hs1_eq : u s1 = 0 := hu0 ▸ eq_of_continuousOn_deriv_zero hs1.le
    (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl))) hd1
    fun x hx ↦ hderiv_zero x (Or.inl (Or.inl hx))
  have hs2_eq : u s2 = 0 := hs1_eq ▸ eq_of_continuousOn_deriv_zero hs12.le
    (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs1.le))) hd2
    fun x hx ↦ hderiv_zero x (Or.inl (Or.inr hx))
  intro x hx
  by_cases hx1 : x ≤ s1
  · exact hu0 ▸ eq_of_continuousOn_deriv_zero hx
      (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl)))
      (hd1.mono (Ioo_subset_Ioo_right hx1)) fun y hy ↦ hderiv_zero y (Or.inl (Or.inl ⟨hy.1,
        hy.2.trans_le hx1⟩))
  · push Not at hx1
    by_cases hx2 : x ≤ s2
    · exact hs1_eq ▸ eq_of_continuousOn_deriv_zero hx1.le
        (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs1.le)))
        (hd2.mono (Ioo_subset_Ioo_right hx2)) fun y hy ↦ hderiv_zero y (Or.inl (Or.inr ⟨hy.1,
          hy.2.trans_le hx2⟩))
    · push Not at hx2
      exact hs2_eq ▸ eq_of_continuousOn_Ici_deriv_zero hx2.le
        (hcont.mono (Ici_subset_Ici.mpr (hs1.le.trans hs12.le))) hd3
        fun y hy ↦ hderiv_zero y (Or.inr hy)

/-- Bidirectional equivalence between a constant-coefficient 1D heat equation
$\rho C \partial_t T = \kappa \partial_{xx} T$ for $T(x, t) = \Theta(\eta)$ and the
similarity ODE $(\kappa / (\rho C))\,\Theta''(\eta) + 2\eta\Theta'(\eta) = 0$ for $t > 0$. -/
lemma heat_pde_eq_similarity_ode_iff {ρ C κ : ℝ} (hρ : 0 < ρ) (hC : 0 < C)
    {Θ Θ' : ℝ → ℝ} {d2 x t : ℝ} (ht : 0 < t)
    (hΘ1 : ∀ᶠ η in 𝓝 (similarityVar x t), HasDerivAt Θ (Θ' η) η)
    (hΘ2 : HasDerivAt Θ' d2 (similarityVar x t)) :
    (ρ * C * deriv (fun s ↦ Θ (similarityVar x s)) t =
        κ * deriv (fun y ↦ deriv (fun z ↦ Θ (similarityVar z t)) y) x) ↔
      ((κ / (ρ * C)) * d2 + 2 * similarityVar x t * Θ' (similarityVar x t) = 0) := by
  rw [deriv_similarity_t ht hΘ1.self_of_nhds, deriv_similarity_xx ht hΘ1 hΘ2]
  have hρC : ρ * C ≠ 0 := (mul_pos hρ hC).ne'; have ht_ne : t ≠ 0 := ht.ne'
  constructor <;> intro h
  · have hmul : (κ / (ρ * C)) * d2 + 2 * similarityVar x t * Θ' (similarityVar x t) =
        (4 * t / (ρ * C)) * (κ * ((1 / (4 * t)) * d2) -
          ρ * C * (-(similarityVar x t / (2 * t)) * Θ' (similarityVar x t))) := by
      field_simp [hρC, ht_ne]; ring
    rw [hmul, h, sub_self, mul_zero]
  · have h4t : κ * ((1 / (4 * t)) * d2) -
        ρ * C * (-(similarityVar x t / (2 * t)) * Θ' (similarityVar x t)) = ((ρ * C) / (4 * t)) *
          ((κ / (ρ * C)) * d2 + 2 * similarityVar x t * Θ' (similarityVar x t)) := by
      field_simp [hρC, ht_ne]; ring
    have hzero : κ * ((1 / (4 * t)) * d2) -
        ρ * C * (-(similarityVar x t / (2 * t)) * Θ' (similarityVar x t)) = 0 := by
      rw [h4t, h, mul_zero]
    linarith

/-- Bidirectional equivalence between the solid heat equation and the solid similarity ODE
$\alpha^{\mathrm{S}} \Theta''(\eta) + 2\eta \Theta'(\eta) = 0$. -/
theorem heat_solid_eq_similarity_ode_iff (p : ThermophysicalParams) {Θ Θ' : ℝ → ℝ}
    {d2 x t : ℝ} (ht : 0 < t)
    (hΘ1 : ∀ᶠ η in 𝓝 (similarityVar x t), HasDerivAt Θ (Θ' η) η)
    (hΘ2 : HasDerivAt Θ' d2 (similarityVar x t)) :
    (p.ρS * p.CS * deriv (fun s ↦ Θ (similarityVar x s)) t =
        p.κS * deriv (fun y ↦ deriv (fun z ↦ Θ (similarityVar z t)) y) x) ↔
      (p.αS * d2 + 2 * similarityVar x t * Θ' (similarityVar x t) = 0) := by
  rw [p.αS_def]
  exact heat_pde_eq_similarity_ode_iff p.hρS p.hCS ht hΘ1 hΘ2

/-- Bidirectional equivalence between the mushy heat equation and the mushy similarity ODE
$\alpha^{\mathrm{M}} \Theta''(\eta) + 2\eta \Theta'(\eta) = 0$. -/
theorem heat_mush_eq_similarity_ode_iff (p : ThermophysicalParams) {Θ Θ' : ℝ → ℝ}
    {d2 x t : ℝ} (ht : 0 < t)
    (hΘ1 : ∀ᶠ η in 𝓝 (similarityVar x t), HasDerivAt Θ (Θ' η) η)
    (hΘ2 : HasDerivAt Θ' d2 (similarityVar x t)) :
    (p.ρS * p.effectiveHeatCap * deriv (fun s ↦ Θ (similarityVar x s)) t =
        p.κM * deriv (fun y ↦ deriv (fun z ↦ Θ (similarityVar z t)) y) x) ↔
      (p.αM * d2 + 2 * similarityVar x t * Θ' (similarityVar x t) = 0) := by
  rw [p.αM_def]
  exact heat_pde_eq_similarity_ode_iff p.hρS p.effectiveHeatCap_pos ht hΘ1 hΘ2

/-- Bidirectional equivalence between the equal-density liquid heat equation and the liquid
similarity ODE $\alpha^{\mathrm{L}} \Theta''(\eta) + 2\eta \Theta'(\eta) = 0$. -/
theorem heat_liquid_eq_similarity_ode_iff (p : ThermophysicalParams) (hρ : p.ρS = p.ρL)
    {Θ Θ' : ℝ → ℝ} {d2 x t : ℝ} (ht : 0 < t)
    (hΘ1 : ∀ᶠ η in 𝓝 (similarityVar x t), HasDerivAt Θ (Θ' η) η)
    (hΘ2 : HasDerivAt Θ' d2 (similarityVar x t)) :
    (p.ρS * p.CL * deriv (fun s ↦ Θ (similarityVar x s)) t =
        p.κL * deriv (fun y ↦ deriv (fun z ↦ Θ (similarityVar z t)) y) x) ↔
      (p.αL * d2 + 2 * similarityVar x t * Θ' (similarityVar x t) = 0) := by
  rw [p.αL_def, hρ]
  exact heat_pde_eq_similarity_ode_iff p.hρL p.hCL ht hΘ1 hΘ2

end Papers.arxiv_2608_00960
