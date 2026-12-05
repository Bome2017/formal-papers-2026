module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Moreno-Insertis, E. R. Priest, D.
   Nóbrega-Siverio, "The Singular Behaviour of Ambipolar Diffusion Revealed by 1D Cartesian
   Solutions", arXiv:2604.25013 (v1), https://arxiv.org/abs/2604.25013v1, DOI:
   https://doi.org/10.1051/0004-6361/202659489. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Papers.arxiv_2604_25013.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Conservation Theorems, Two-Point Steady Solutions, and Parker's 1963 Solution

Formalization of Section 2 and Section 2.1 (`sec:general_solutions`, `sec:nulls`,
`sec:the_Parker_solution`, and `sec:the_singular_profile`) of `arXiv:2604.25013v1` using
standard Lean axioms:

- Magnetic flux integral rate of change in terms of boundary total diffusive fluxes;
- Steady-state conservation and the two-point purely ambipolar boundary-value solution,
  contrasting same-sign smoothness with opposite-sign $x^{1/3}$ singularity at the null;
- Existence, uniqueness, odd symmetry, smoothness, constant diffusive flux, normalized form,
  and origin slope of Parker's 1963 stationary mixed ambipolar-Ohmic solution;
- Asymptotic $x^{1/3}$ and linear Ohmic profiles, diffusive crossover scale $l_d$, equal flux
  transfer rate across the null, and the exact Joule dissipation integral ratio $(2/\sqrt{3}) q$.

## Main declarations

- `Papers.arxiv_2604_25013.fluxIntegral_hasDerivAt`: flux integral rate law.
- `Papers.arxiv_2604_25013.stationary_isAmbipolarOhmicSol_iff`,
  `Papers.arxiv_2604_25013.stationaryFlux_const_of_hasDerivAt_zero`,
  `Papers.arxiv_2604_25013.hasDerivAt_pureAmbipolar_cube`: steady-state conservation.
- `Papers.arxiv_2604_25013.steadyPureAmbipolar`: two-point purely ambipolar steady solution,
  with smoothness for same-sign endpoints and $x^{1/3}$ null singularity for opposite signs.
- `Papers.arxiv_2604_25013.parkerCubic`, `Papers.arxiv_2604_25013.parkerField`: Parker's
  1963 stationary mixed ambipolar-Ohmic profile and its differential properties.
- `Papers.arxiv_2604_25013.parkerAmbipolar`, `Papers.arxiv_2604_25013.parkerLinear`,
  `Papers.arxiv_2604_25013.parkerDiffusiveLength`,
  `Papers.arxiv_2604_25013.parkerPureOhmic`: asymptotic regimes, crossover scale, flux
  transfer equality, and Joule dissipation integral ratio.

## Source correspondence

- `ambipolar_diffusion_accepted.tex`, Section 2 (`sec:general_solutions`): `eq14b`, steady-state
  conservation, and `fig:fig1` (`steadyPureAmbipolar`).
- `ambipolar_diffusion_accepted.tex`, Section 2.1.1 (`sec:the_Parker_solution`):
  `eq:stationary_Parker`, `eq:stationary_Parker_2`, `eq:Parker_x_to_onethird`,
  `eq:diffusive_length`, and `eq:Parker_linear`.
- `ambipolar_diffusion_accepted.tex`, Section 2.1.2 (`sec:the_singular_profile`) and line 518:
  flux transfer rate equality and Joule dissipation integral ratio.

## Formalization Notes

None. The text in Section 2.1.1 summarizes the Joule dissipation ratio on $[-l_d, l_d]$ versus
$[0, L_0]$ as "a factor $q$"; the exact algebraic value proved here is $(2 / \sqrt{3}) q$.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_25013

open Real Filter Set MeasureTheory
open scoped Topology

/-! ### General results from conservation theorems -/

/-- Rate of change of the magnetic flux $\int_a^b B(x, t)\,\mathrm{d}x$ equals the difference
$F_d(a, t_0) - F_d(b, t_0)$ of boundary diffusive fluxes for any classical solution on
$[a, b] \times [t_0 - \delta, t_0 + \delta]$. -/
theorem fluxIntegral_hasDerivAt {η χ_a a b t₀ δ : ℝ} {B : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hδ : 0 < δ)
    (hB : ContinuousOn (Function.uncurry B) (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFx : ContinuousOn
      (Function.uncurry fun x t ↦ -deriv (fun y ↦ diffusiveFlux η χ_a B y t) x)
      (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hsol : IsAmbipolarOhmicSol η χ_a B (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ))) :
    HasDerivAt (fun t ↦ ∫ x in a..b, B x t)
      (diffusiveFlux η χ_a B a t₀ - diffusiveFlux η χ_a B b t₀) t₀ := by
  let Ft : ℝ → ℝ → ℝ := fun x t ↦ -deriv (fun y ↦ diffusiveFlux η χ_a B y t) x
  have hsol' := (isAmbipolarOhmicSol_iff η χ_a B _).mp hsol
  have hderiv : ∀ x ∈ Icc a b, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun τ ↦ B x τ) (Ft x t) t := by
    intro x hx t ht
    obtain ⟨_, h1, h2⟩ := hsol' x t ⟨hx, ht⟩
    have hFt_eq : Ft x t = deriv (fun s ↦ B x s) t := by
      dsimp [Ft]
      rw [h2.deriv]
      ring
    rwa [hFt_eq]
  have hr_mem : ∀ᶠ _ in 𝓝 t₀, a ∈ Icc a b := Eventually.of_forall fun _ ↦ ⟨le_rfl, hab⟩
  have hs_mem : ∀ᶠ _ in 𝓝 t₀, b ∈ Icc a b := Eventually.of_forall fun _ ↦ ⟨hab, le_rfl⟩
  have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hB hFx hderiv
    hr_mem hs_mem (hasDerivAt_const t₀ a) (hasDerivAt_const t₀ b)
  have ht₀ : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hint : IntervalIntegrable (fun x ↦ Ft x t₀) volume a b :=
    intervalIntegral.intervalIntegrable_slice_left hFx ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ht₀
  have hflux_deriv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y ↦ -diffusiveFlux η χ_a B y t₀) (Ft x t₀) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    obtain ⟨_, _, h2⟩ := hsol' x t₀ ⟨hx, ht₀⟩
    have hneg : -( -deriv (fun s ↦ B x s) t₀) = Ft x t₀ := by
      dsimp [Ft]
      rw [h2.deriv]
    exact hneg ▸ h2.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_deriv hint
  refine hleib.congr_deriv ?_
  rw [mul_zero, mul_zero, sub_zero, zero_add, hftc]
  ring

/-- A time-independent magnetic profile $B(x)$ solves the 1D ambipolar-Ohmic induction equation on
$S \times T$ ($T$ nonempty) if and only if $B$ is spatially differentiable on $S$ and its
stationary diffusive flux has zero spatial derivative at every $x \in S$. -/
theorem stationary_isAmbipolarOhmicSol_iff {η χ_a : ℝ} {B : ℝ → ℝ}
    {S T : Set ℝ} (hT : T.Nonempty) :
    IsAmbipolarOhmicSol η χ_a (fun x _ ↦ B x) (S ×ˢ T) ↔
      ∀ x ∈ S, DifferentiableAt ℝ B x ∧ HasDerivAt (stationaryFlux η χ_a B) 0 x := by
  rw [isAmbipolarOhmicSol_iff]
  have hflux_eq : ∀ y t : ℝ,
      diffusiveFlux η χ_a (fun x _ ↦ B x) y t = stationaryFlux η χ_a B y := fun y _ ↦ by
    rw [diffusiveFlux_def, stationaryFlux_def]
  constructor
  · intro h x hx
    obtain ⟨t, ht⟩ := hT
    obtain ⟨hBx, _, h2⟩ := h x t ⟨hx, ht⟩
    have hderiv0 : deriv (fun _ : ℝ ↦ B x) t = 0 := deriv_const t (B x)
    have h2' := h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hflux_eq y t).symm)
    exact ⟨hBx, by simpa [hderiv0] using h2'⟩
  · intro h x t ⟨hx, _⟩
    have hderiv0 : deriv (fun _ : ℝ ↦ B x) t = 0 := deriv_const t (B x)
    obtain ⟨hBx, hF⟩ := h x hx
    refine ⟨hBx, ?_, ?_⟩
    · simpa [hderiv0] using hasDerivAt_const t (B x)
    · have h2 := hF.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hflux_eq y t)
      simpa [hderiv0] using h2

/-- Any profile whose stationary diffusive flux has zero derivative on a convex set $s$ has
uniform stationary diffusive flux on $s$. -/
theorem stationaryFlux_eq_of_hasDerivAt_zero {η χ_a : ℝ} {B : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hflux : ∀ x ∈ s, HasDerivAt (stationaryFlux η χ_a B) 0 x)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    stationaryFlux η χ_a B x = stationaryFlux η χ_a B y := by
  have hnorm : ‖stationaryFlux η χ_a B y - stationaryFlux η χ_a B x‖ ≤ 0 * ‖y - x‖ :=
    hs.norm_image_sub_le_of_norm_deriv_le (fun z hz ↦ (hflux z hz).differentiableAt)
      (fun z hz ↦ by rw [(hflux z hz).deriv, norm_zero]) hx hy
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm.symm

/-- Existence of a uniform constant value for a stationary diffusive flux with zero derivative on
a convex set $s$. -/
theorem stationaryFlux_const_of_hasDerivAt_zero {η χ_a : ℝ} {B : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hflux : ∀ x ∈ s, HasDerivAt (stationaryFlux η χ_a B) 0 x) :
    ∃ c : ℝ, ∀ x ∈ s, stationaryFlux η χ_a B x = c := by
  by_cases hne : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨stationaryFlux η χ_a B x₀,
      fun x hx ↦ stationaryFlux_eq_of_hasDerivAt_zero hs hflux hx hx₀⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨0, fun _ hx ↦ False.elim hx⟩

/-- Purely ambipolar flux identity: $-(\chi_a / 3) (B^3)' = F_d$ wherever $B$ is differentiable
with $\eta = 0$. -/
theorem hasDerivAt_pureAmbipolar_cube {χ_a : ℝ} {B : ℝ → ℝ} {x : ℝ}
    (hB : DifferentiableAt ℝ B x) :
    HasDerivAt (fun y ↦ -(χ_a / 3) * B y ^ 3) (stationaryFlux 0 χ_a B x) x := by
  have hsq : HasDerivAt (fun y ↦ B y ^ 2) (2 * B x * deriv B x) x :=
    ((hB.hasDerivAt.mul hB.hasDerivAt).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [Pi.mul_apply, sq])
  have hcube : HasDerivAt (fun y ↦ B y ^ 3) (3 * B x ^ 2 * deriv B x) x :=
    ((hsq.mul hB.hasDerivAt).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [Pi.mul_apply]; ring)
  refine (hcube.const_mul (-(χ_a / 3))).congr_deriv ?_
  rw [stationaryFlux_pure]
  ring

/-! ### Two-point steady purely ambipolar solution -/

/-- Two-point steady purely ambipolar magnetic profile joining $B(-L_0) = B_1$ to
$B(L_0) = B_0$ via $B(x)^3 = \frac{B_0^3 + B_1^3}{2} + \frac{B_0^3 - B_1^3}{2}\frac{x}{L_0}$. -/
def steadyPureAmbipolar (B₀ B₁ L₀ x : ℝ) : ℝ :=
  Real.signedCbrt ((B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * (x / L₀))

/-- Definitional unfolding of `steadyPureAmbipolar`. -/
theorem steadyPureAmbipolar_def (B₀ B₁ L₀ x : ℝ) :
    steadyPureAmbipolar B₀ B₁ L₀ x =
      Real.signedCbrt ((B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * (x / L₀)) := by rfl

/-- Cubing `steadyPureAmbipolar` yields an affine function of $x$. -/
@[simp]
theorem steadyPureAmbipolar_cube (B₀ B₁ L₀ x : ℝ) :
    steadyPureAmbipolar B₀ B₁ L₀ x ^ 3 =
      (B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * (x / L₀) := by
  rw [steadyPureAmbipolar_def, Real.signedCbrt_pow_three]

/-- Left boundary value `steadyPureAmbipolar B₀ B₁ L₀ (-L₀) = B₁` for `L₀ ≠ 0`. -/
@[simp]
theorem steadyPureAmbipolar_neg_endpoint {B₀ B₁ L₀ : ℝ} (hL : L₀ ≠ 0) :
    steadyPureAmbipolar B₀ B₁ L₀ (-L₀) = B₁ := by
  rw [steadyPureAmbipolar_def]
  have harg : (B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * ((-L₀) / L₀) = B₁ ^ 3 := by
    field_simp [hL]
    ring
  rw [harg, Real.signedCbrt_cube]

/-- Right boundary value `steadyPureAmbipolar B₀ B₁ L₀ L₀ = B₀` for `L₀ ≠ 0`. -/
@[simp]
theorem steadyPureAmbipolar_pos_endpoint {B₀ B₁ L₀ : ℝ} (hL : L₀ ≠ 0) :
    steadyPureAmbipolar B₀ B₁ L₀ L₀ = B₀ := by
  rw [steadyPureAmbipolar_def]
  have harg : (B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * (L₀ / L₀) = B₀ ^ 3 := by
    field_simp [hL]
    ring
  rw [harg, Real.signedCbrt_cube]

/-- Continuity of `steadyPureAmbipolar` everywhere on $\mathbb{R}$. -/
theorem continuous_steadyPureAmbipolar (B₀ B₁ L₀ : ℝ) :
    Continuous (steadyPureAmbipolar B₀ B₁ L₀) := by
  have hlin : Continuous fun x : ℝ ↦
      (B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * (x / L₀) :=
    continuous_const.add (continuous_const.mul (continuous_id.div_const L₀))
  have hfun : steadyPureAmbipolar B₀ B₁ L₀ =
      fun x ↦ Real.signedCbrt ((B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * (x / L₀)) :=
    funext (steadyPureAmbipolar_def B₀ B₁ L₀)
  rw [hfun]
  exact Real.continuous_signedCbrt.comp hlin

/-- Constant spatial derivative of `steadyPureAmbipolar ^ 3`. -/
theorem hasDerivAt_steadyPureAmbipolar_cube (B₀ B₁ : ℝ) {L₀ : ℝ} (hL : L₀ ≠ 0) (x : ℝ) :
    HasDerivAt (fun y ↦ steadyPureAmbipolar B₀ B₁ L₀ y ^ 3)
      ((B₀ ^ 3 - B₁ ^ 3) / (2 * L₀)) x := by
  have harg : HasDerivAt
      (fun y ↦ (B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * (y / L₀))
      ((B₀ ^ 3 - B₁ ^ 3) / (2 * L₀)) x := by
    have hd := (((hasDerivAt_id x).div_const L₀).const_mul ((B₀ ^ 3 - B₁ ^ 3) / 2)).const_add
      ((B₀ ^ 3 + B₁ ^ 3) / 2)
    refine hd.congr_deriv ?_
    field_simp [hL]
  exact harg.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ steadyPureAmbipolar_cube _ _ _ y)

/-- Derivative of `steadyPureAmbipolar` away from any zero. -/
theorem hasDerivAt_steadyPureAmbipolar {B₀ B₁ L₀ x : ℝ} (hL : L₀ ≠ 0)
    (hx : steadyPureAmbipolar B₀ B₁ L₀ x ≠ 0) :
    HasDerivAt (steadyPureAmbipolar B₀ B₁ L₀)
      ((B₀ ^ 3 - B₁ ^ 3) / (6 * L₀ * steadyPureAmbipolar B₀ B₁ L₀ x ^ 2)) x := by
  let u : ℝ → ℝ := fun y ↦ (B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * (y / L₀)
  have hu : HasDerivAt u ((B₀ ^ 3 - B₁ ^ 3) / (2 * L₀)) x := by
    have hd := (((hasDerivAt_id x).div_const L₀).const_mul ((B₀ ^ 3 - B₁ ^ 3) / 2)).const_add
      ((B₀ ^ 3 + B₁ ^ 3) / 2)
    refine hd.congr_deriv ?_
    field_simp [hL]
  have hux : u x ≠ 0 := by
    intro h0
    apply hx
    rw [steadyPureAmbipolar_def]
    exact Real.signedCbrt_eq_zero_iff.mpr h0
  have hcomp := (Real.hasDerivAt_signedCbrt hux).comp x hu
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · rfl
  · change (1 / (3 * steadyPureAmbipolar B₀ B₁ L₀ x ^ 2)) * ((B₀ ^ 3 - B₁ ^ 3) / (2 * L₀)) =
      (B₀ ^ 3 - B₁ ^ 3) / (6 * L₀ * steadyPureAmbipolar B₀ B₁ L₀ x ^ 2)
    have hsq : steadyPureAmbipolar B₀ B₁ L₀ x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    field_simp [hL, hsq]; ring

/-- Constant purely ambipolar diffusive flux of `steadyPureAmbipolar` away from any zero. -/
theorem stationaryFlux_steadyPureAmbipolar {χ_a B₀ B₁ L₀ x : ℝ} (hL : L₀ ≠ 0)
    (hx : steadyPureAmbipolar B₀ B₁ L₀ x ≠ 0) :
    stationaryFlux 0 χ_a (steadyPureAmbipolar B₀ B₁ L₀) x =
      -χ_a * (B₀ ^ 3 - B₁ ^ 3) / (6 * L₀) := by
  rw [stationaryFlux_pure, (hasDerivAt_steadyPureAmbipolar hL hx).deriv]
  have hsq : steadyPureAmbipolar B₀ B₁ L₀ x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  field_simp [hL, hsq]

private lemma same_sign_arg_ne_zero {B₀ B₁ L₀ x : ℝ} (hL : 0 < L₀) (hsame : 0 < B₀ * B₁)
    (hx : x ∈ Icc (-L₀) L₀) :
    (B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * (x / L₀) ≠ 0 := by
  have hsplit : (B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * (x / L₀) =
      ((1 + x / L₀) / 2) * B₀ ^ 3 + ((1 - x / L₀) / 2) * B₁ ^ 3 := by
    ring
  rw [hsplit]
  have hx1 : -1 ≤ x / L₀ := (le_div_iff₀ hL).mpr (by linarith [hx.1])
  have hx2 : x / L₀ ≤ 1 := (div_le_one hL).mpr hx.2
  have ha : 0 ≤ (1 + x / L₀) / 2 := by linarith
  have hb : 0 ≤ (1 - x / L₀) / 2 := by linarith
  rcases mul_pos_iff.mp hsame with ⟨hB₀, hB₁⟩ | ⟨hB₀, hB₁⟩
  · have hpos : 0 < ((1 + x / L₀) / 2) * B₀ ^ 3 + ((1 - x / L₀) / 2) * B₁ ^ 3 := by
      have hm : 0 < min (B₀ ^ 3) (B₁ ^ 3) := lt_min (pow_pos hB₀ 3) (pow_pos hB₁ 3)
      nlinarith [min_le_left (B₀ ^ 3) (B₁ ^ 3), min_le_right (B₀ ^ 3) (B₁ ^ 3)]
    exact hpos.ne'
  · have hneg : ((1 + x / L₀) / 2) * B₀ ^ 3 + ((1 - x / L₀) / 2) * B₁ ^ 3 < 0 := by
      have hB₀3 : B₀ ^ 3 < 0 := Odd.pow_neg (by decide) hB₀
      have hB₁3 : B₁ ^ 3 < 0 := Odd.pow_neg (by decide) hB₁
      have hm := max_lt hB₀3 hB₁3
      nlinarith [le_max_left (B₀ ^ 3) (B₁ ^ 3), le_max_right (B₀ ^ 3) (B₁ ^ 3)]
    exact hneg.ne

/-- Nonvanishing of `steadyPureAmbipolar` on $[-L_0, L_0]$ when $B_0$ and $B_1$ have the same
strict sign ($B_0 B_1 > 0$). -/
theorem steadyPureAmbipolar_ne_zero_of_same_sign {B₀ B₁ L₀ x : ℝ} (hL : 0 < L₀)
    (hsame : 0 < B₀ * B₁) (hx : x ∈ Icc (-L₀) L₀) :
    steadyPureAmbipolar B₀ B₁ L₀ x ≠ 0 := by
  rw [steadyPureAmbipolar_def, ne_eq, Real.signedCbrt_eq_zero_iff]
  exact same_sign_arg_ne_zero hL hsame hx

/-- Differentiability of `steadyPureAmbipolar` on $[-L_0, L_0]$ when $B_0$ and $B_1$ have the
same strict sign ($B_0 B_1 > 0$). -/
theorem differentiableAt_steadyPureAmbipolar_of_same_sign {B₀ B₁ L₀ x : ℝ} (hL : 0 < L₀)
    (hsame : 0 < B₀ * B₁) (hx : x ∈ Icc (-L₀) L₀) :
    DifferentiableAt ℝ (steadyPureAmbipolar B₀ B₁ L₀) x :=
  (hasDerivAt_steadyPureAmbipolar hL.ne'
    (steadyPureAmbipolar_ne_zero_of_same_sign hL hsame hx)).differentiableAt

private lemma opp_sign_cube_sub_ne_zero {B₀ B₁ : ℝ} (hopp : B₀ * B₁ < 0) :
    B₀ ^ 3 - B₁ ^ 3 ≠ 0 := by
  rcases mul_neg_iff.mp hopp with ⟨hB₀, hB₁⟩ | ⟨hB₀, hB₁⟩
  · have h1 : 0 < B₀ ^ 3 := pow_pos hB₀ 3
    have h2 : B₁ ^ 3 < 0 := Odd.pow_neg (by decide) hB₁
    linarith
  · have h1 : B₀ ^ 3 < 0 := Odd.pow_neg (by decide) hB₀
    have h2 : 0 < B₁ ^ 3 := pow_pos hB₁ 3
    linarith

/-- Exact null-point characterization for `steadyPureAmbipolar` when $B_0$ and $B_1$ have opposite
signs ($B_0 B_1 < 0$). -/
theorem steadyPureAmbipolar_eq_zero_iff_of_opp_sign {B₀ B₁ L₀ x : ℝ} (hL : 0 < L₀)
    (hopp : B₀ * B₁ < 0) :
    steadyPureAmbipolar B₀ B₁ L₀ x = 0 ↔
      x = -L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3) := by
  have hsub : B₀ ^ 3 - B₁ ^ 3 ≠ 0 := opp_sign_cube_sub_ne_zero hopp
  rw [steadyPureAmbipolar_def, Real.signedCbrt_eq_zero_iff]
  constructor
  · intro h
    have hmul : (B₀ ^ 3 - B₁ ^ 3) * x = -L₀ * (B₀ ^ 3 + B₁ ^ 3) := by
      have h2 : 2 * L₀ * ((B₀ ^ 3 + B₁ ^ 3) / 2 + (B₀ ^ 3 - B₁ ^ 3) / 2 * (x / L₀)) = 0 := by
        rw [h, mul_zero]
      have hLne : L₀ ≠ 0 := hL.ne'
      field_simp [hLne] at h2
      linarith
    exact eq_div_of_mul_eq hsub (by linarith)
  · intro hx
    rw [hx]
    have hLne : L₀ ≠ 0 := hL.ne'
    field_simp [hLne, hsub]
    ring

/-- The unique null point of `steadyPureAmbipolar` lies in the open interval $(-L_0, L_0)$ when
$B_0 B_1 < 0$ and $L_0 > 0$. -/
theorem steadyPureAmbipolar_null_mem_Ioo {B₀ B₁ L₀ : ℝ} (hL : 0 < L₀) (hopp : B₀ * B₁ < 0) :
    -L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3) ∈ Ioo (-L₀) L₀ := by
  have hsub : B₀ ^ 3 - B₁ ^ 3 ≠ 0 := opp_sign_cube_sub_ne_zero hopp
  have hleft : -L₀ < -L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3) := by
    rw [← sub_pos]
    have heq : -L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3) - (-L₀) =
        -2 * L₀ * B₁ ^ 3 / (B₀ ^ 3 - B₁ ^ 3) := by
      field_simp [hsub]; ring
    rw [heq]
    rcases mul_neg_iff.mp hopp with ⟨hB₀, hB₁⟩ | ⟨hB₀, hB₁⟩
    · have h1 : 0 < B₀ ^ 3 - B₁ ^ 3 := by
        linarith [pow_pos hB₀ 3, Odd.pow_neg (by decide : Odd 3) hB₁]
      have h2 : 0 < -2 * L₀ * B₁ ^ 3 := by
        nlinarith [Odd.pow_neg (by decide : Odd 3) hB₁]
      exact div_pos h2 h1
    · have h1 : B₀ ^ 3 - B₁ ^ 3 < 0 := by
        linarith [Odd.pow_neg (by decide : Odd 3) hB₀, pow_pos hB₁ 3]
      have h2 : -2 * L₀ * B₁ ^ 3 < 0 := by nlinarith [pow_pos hB₁ 3]
      exact div_pos_of_neg_of_neg h2 h1
  have hright : -L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3) < L₀ := by
    rw [← sub_pos]
    have heq : L₀ - -L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3) =
        2 * L₀ * B₀ ^ 3 / (B₀ ^ 3 - B₁ ^ 3) := by
      field_simp [hsub]; ring
    rw [heq]
    rcases mul_neg_iff.mp hopp with ⟨hB₀, hB₁⟩ | ⟨hB₀, hB₁⟩
    · have h1 : 0 < B₀ ^ 3 - B₁ ^ 3 := by
        linarith [pow_pos hB₀ 3, Odd.pow_neg (by decide : Odd 3) hB₁]
      have h2 : 0 < 2 * L₀ * B₀ ^ 3 := by nlinarith [pow_pos hB₀ 3]
      exact div_pos h2 h1
    · have h1 : B₀ ^ 3 - B₁ ^ 3 < 0 := by
        linarith [Odd.pow_neg (by decide : Odd 3) hB₀, pow_pos hB₁ 3]
      have h2 : 2 * L₀ * B₀ ^ 3 < 0 := by
        nlinarith [Odd.pow_neg (by decide : Odd 3) hB₀]
      exact div_pos_of_neg_of_neg h2 h1
  exact ⟨hleft, hright⟩

/-- Existence and uniqueness of the interior null point in $(-L_0, L_0)$ when $B_0 B_1 < 0$. -/
theorem steadyPureAmbipolar_existsUnique_null {B₀ B₁ L₀ : ℝ} (hL : 0 < L₀)
    (hopp : B₀ * B₁ < 0) :
    ∃! x₀, x₀ ∈ Ioo (-L₀) L₀ ∧ steadyPureAmbipolar B₀ B₁ L₀ x₀ = 0 := by
  refine ⟨-L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3),
    ⟨steadyPureAmbipolar_null_mem_Ioo hL hopp,
      (steadyPureAmbipolar_eq_zero_iff_of_opp_sign hL hopp).mpr rfl⟩, ?_⟩
  rintro x ⟨_, hx0⟩
  exact (steadyPureAmbipolar_eq_zero_iff_of_opp_sign hL hopp).mp hx0

/-- Quotient identity $B(x)^3 / (x - x_0) = (B_0^3 - B_1^3) / (2 L_0)$ for $x \ne x_0$ around
the opposite-sign null point $x_0$. -/
theorem steadyPureAmbipolar_cube_div_sub {B₀ B₁ L₀ x : ℝ} (hL : 0 < L₀)
    (hopp : B₀ * B₁ < 0)
    (hx : x ≠ -L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3)) :
    steadyPureAmbipolar B₀ B₁ L₀ x ^ 3 /
        (x - -L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3)) =
      (B₀ ^ 3 - B₁ ^ 3) / (2 * L₀) := by
  set x₀ : ℝ := -L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3)
  have hsub : B₀ ^ 3 - B₁ ^ 3 ≠ 0 := opp_sign_cube_sub_ne_zero hopp
  have hx_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hcube : steadyPureAmbipolar B₀ B₁ L₀ x ^ 3 =
      ((B₀ ^ 3 - B₁ ^ 3) / (2 * L₀)) * (x - x₀) := by
    rw [steadyPureAmbipolar_cube]
    dsimp [x₀]
    field_simp [hL.ne', hsub]
    ring
  rw [hcube]
  field_simp [hx_ne]

/-- Non-differentiability of `steadyPureAmbipolar` at its interior null point when $B_0$ and
$B_1$ have opposite signs. -/
theorem not_differentiableAt_steadyPureAmbipolar_null {B₀ B₁ L₀ : ℝ} (hL : 0 < L₀)
    (hopp : B₀ * B₁ < 0) :
    ¬ DifferentiableAt ℝ (steadyPureAmbipolar B₀ B₁ L₀)
      (-L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3)) := by
  intro hd
  set x₀ : ℝ := -L₀ * (B₀ ^ 3 + B₁ ^ 3) / (B₀ ^ 3 - B₁ ^ 3)
  set c : ℝ := (B₀ ^ 3 - B₁ ^ 3) / (2 * L₀)
  have hsub : B₀ ^ 3 - B₁ ^ 3 ≠ 0 := opp_sign_cube_sub_ne_zero hopp
  have hc : c ≠ 0 := div_ne_zero hsub (by linarith)
  let g : ℝ → ℝ := fun y ↦ y / c + x₀
  have hg_diff : DifferentiableAt ℝ g 0 :=
    ((differentiableAt_id.div_const c).add_const x₀)
  have hg0 : g 0 = x₀ := by simp [g]
  have hd' : DifferentiableAt ℝ (steadyPureAmbipolar B₀ B₁ L₀) (g 0) := hg0 ▸ hd
  have hcomp : DifferentiableAt ℝ (steadyPureAmbipolar B₀ B₁ L₀ ∘ g) 0 :=
    hd'.comp 0 hg_diff
  have heq : steadyPureAmbipolar B₀ B₁ L₀ ∘ g = Real.signedCbrt := by
    ext y
    dsimp [Function.comp, g]
    rw [steadyPureAmbipolar_def]
    congr 1
    dsimp [c, x₀]
    field_simp [hL.ne', hsub, hc]
    ring
  rw [heq] at hcomp
  exact Real.not_differentiableAt_signedCbrt_zero hcomp

/-- Antisymmetric specialization ($B_1 = -B_0$) of `steadyPureAmbipolar`. -/
theorem steadyPureAmbipolar_antisym (B₀ L₀ x : ℝ) :
    steadyPureAmbipolar B₀ (-B₀) L₀ x = B₀ * Real.signedCbrt (x / L₀) := by
  rw [steadyPureAmbipolar_def]
  have harg : (B₀ ^ 3 + (-B₀) ^ 3) / 2 + (B₀ ^ 3 - (-B₀) ^ 3) / 2 * (x / L₀) =
      B₀ ^ 3 * (x / L₀) := by
    ring
  rw [harg, Real.signedCbrt_mul, Real.signedCbrt_cube]

/-! ### Parker's 1963 stationary solution -/

/-- Cubic polynomial $b \mapsto \frac{1}{3} \chi_a b^3 + \eta b$ appearing in Parker's 1963
mixed ambipolar-Ohmic stationary equation. -/
def parkerCubic (χ_a η b : ℝ) : ℝ := (1 / 3) * χ_a * b ^ 3 + η * b

/-- Definitional unfolding of `parkerCubic`. -/
theorem parkerCubic_def (χ_a η b : ℝ) :
    parkerCubic χ_a η b = (1 / 3) * χ_a * b ^ 3 + η * b := by rfl

/-- `parkerCubic χ_a η 0 = 0`. -/
@[simp]
theorem parkerCubic_zero (χ_a η : ℝ) : parkerCubic χ_a η 0 = 0 := by
  simp [parkerCubic_def]

/-- `parkerCubic` is odd in the field variable. -/
@[simp]
theorem parkerCubic_neg (χ_a η b : ℝ) : parkerCubic χ_a η (-b) = -parkerCubic χ_a η b := by
  simp only [parkerCubic_def]; ring

/-- Continuity of `parkerCubic`. -/
theorem parkerCubic_continuous (χ_a η : ℝ) : Continuous (parkerCubic χ_a η) := by
  have hfun : parkerCubic χ_a η = fun b ↦ (1 / 3) * χ_a * b ^ 3 + η * b :=
    funext (parkerCubic_def χ_a η)
  rw [hfun]
  exact (continuous_const.mul (continuous_pow 3)).add (continuous_const.mul continuous_id)

/-- Derivative of `parkerCubic χ_a η` at `b` equals $\chi_a b^2 + \eta$. -/
theorem parkerCubic_hasDerivAt (χ_a η b : ℝ) :
    HasDerivAt (parkerCubic χ_a η) (χ_a * b ^ 2 + η) b := by
  have hd : HasDerivAt (fun t ↦ (1 / 3) * χ_a * t ^ 3 + η * t)
      (((1 / 3) * χ_a) * (3 * b ^ 2) + η * 1) b :=
    (((hasDerivAt_pow 3 b).const_mul ((1 / 3) * χ_a)).add
      ((hasDerivAt_id b).const_mul η))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  exact (parkerCubic_def χ_a η t).symm

/-- Strict monotonicity of `parkerCubic χ_a η` for $\chi_a \ge 0$ and $\eta > 0$. -/
theorem parkerCubic_strictMono {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) :
    StrictMono (parkerCubic χ_a η) := by
  intro a b hab
  have hquad : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
  have hfactor : 0 < (1 / 3) * χ_a * (a ^ 2 + a * b + b ^ 2) + η := by
    have hmul : 0 ≤ (1 / 3) * χ_a * (a ^ 2 + a * b + b ^ 2) := by positivity
    linarith
  have hdiff : parkerCubic χ_a η b - parkerCubic χ_a η a =
      (b - a) * ((1 / 3) * χ_a * (a ^ 2 + a * b + b ^ 2) + η) := by
    simp only [parkerCubic_def]; ring
  linarith [mul_pos (sub_pos.mpr hab) hfactor]

/-- Surjectivity of `parkerCubic χ_a η` onto $\mathbb{R}$ for $\chi_a \ge 0$ and $\eta > 0$. -/
theorem parkerCubic_surjective {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) :
    Function.Surjective (parkerCubic χ_a η) := by
  intro y
  let M : ℝ := |y| / η + 1
  have hM : 0 < M := by positivity
  have hle : -M ≤ M := by linarith
  have hlow : parkerCubic χ_a η (-M) ≤ y := by
    rw [parkerCubic_def]
    have h1 : (1 / 3) * χ_a * (-M) ^ 3 ≤ 0 := by
      have : (-M) ^ 3 ≤ 0 := by nlinarith [sq_nonneg M]
      nlinarith
    have h2 : η * (-M) = -|y| - η := by dsimp [M]; field_simp [hη.ne']; ring
    linarith [neg_abs_le y]
  have hhigh : y ≤ parkerCubic χ_a η M := by
    rw [parkerCubic_def]
    have h1 : 0 ≤ (1 / 3) * χ_a * M ^ 3 := by positivity
    have h2 : η * M = |y| + η := by dsimp [M]; field_simp [hη.ne']
    linarith [le_abs_self y]
  obtain ⟨b, _, hb⟩ := intermediate_value_Icc hle (parkerCubic_continuous χ_a η).continuousOn
    ⟨hlow, hhigh⟩
  exact ⟨b, hb⟩

/-- Bijectivity of `parkerCubic χ_a η` on $\mathbb{R}$ for $\chi_a \ge 0$ and $\eta > 0$. -/
theorem parkerCubic_bijective {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) :
    Function.Bijective (parkerCubic χ_a η) :=
  ⟨(parkerCubic_strictMono hχ hη).injective, parkerCubic_surjective hχ hη⟩

/-- Parker's 1963 stationary mixed ambipolar-Ohmic field profile, defined as the inverse of
`parkerCubic χ_a η` evaluated at $c_2 x$. -/
def parkerField (χ_a η c₂ x : ℝ) : ℝ :=
  Function.invFun (parkerCubic χ_a η) (c₂ * x)

/-- Definitional unfolding of `parkerField`. -/
theorem parkerField_def (χ_a η c₂ x : ℝ) :
    parkerField χ_a η c₂ x = Function.invFun (parkerCubic χ_a η) (c₂ * x) := by rfl

/-- Characterization of `parkerField χ_a η c₂ x = b` via Parker's cubic algebraic equation. -/
theorem parkerField_eq_iff {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) (c₂ x b : ℝ) :
    parkerField χ_a η c₂ x = b ↔ (1 / 3) * χ_a * b ^ 3 + η * b = c₂ * x := by
  have hbij := parkerCubic_bijective hχ hη
  rw [parkerField_def, ← parkerCubic_def]
  constructor
  · intro h
    rw [← h]
    exact Function.rightInverse_invFun hbij.surjective (c₂ * x)
  · intro h
    rw [← h]
    exact Function.leftInverse_invFun hbij.injective b

/-- Parker's cubic equation satisfied pointwise by `parkerField`. -/
theorem parkerField_cubic_eq {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) (c₂ x : ℝ) :
    (1 / 3) * χ_a * parkerField χ_a η c₂ x ^ 3 + η * parkerField χ_a η c₂ x = c₂ * x :=
  (parkerField_eq_iff hχ hη c₂ x _).mp rfl

/-- Null at the origin: `parkerField χ_a η c₂ 0 = 0` for $\chi_a \ge 0$ and $\eta > 0$. -/
theorem parkerField_zero {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) (c₂ : ℝ) :
    parkerField χ_a η c₂ 0 = 0 := by
  rw [parkerField_eq_iff hχ hη]
  ring

/-- Odd symmetry of `parkerField`: $B(-x) = -B(x)$. -/
theorem parkerField_neg {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) (c₂ x : ℝ) :
    parkerField χ_a η c₂ (-x) = -parkerField χ_a η c₂ x := by
  rw [parkerField_eq_iff hχ hη]
  have h := parkerField_cubic_eq hχ hη c₂ x
  linarith [show (1 / 3) * χ_a * (-parkerField χ_a η c₂ x) ^ 3 +
    η * (-parkerField χ_a η c₂ x) =
      -((1 / 3) * χ_a * parkerField χ_a η c₂ x ^ 3 + η * parkerField χ_a η c₂ x) by ring]

private lemma parkerCubic_invFun_continuousAt {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) (y : ℝ) :
    ContinuousAt (Function.invFun (parkerCubic χ_a η)) y := by
  have hmono := parkerCubic_strictMono hχ hη
  have hsurj := parkerCubic_surjective hχ hη
  set g : ℝ → ℝ := Function.invFun (parkerCubic χ_a η)
  set b : ℝ := g y
  have hgb : parkerCubic χ_a η b = y := Function.rightInverse_invFun hsurj y
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlt1 : parkerCubic χ_a η (b - ε) < y := hgb ▸ hmono (by linarith)
  have hlt2 : y < parkerCubic χ_a η (b + ε) := hgb ▸ hmono (by linarith)
  set δ : ℝ := min (y - parkerCubic χ_a η (b - ε)) (parkerCubic χ_a η (b + ε) - y)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)
  refine ⟨δ, hδ, fun {z} hz ↦ ?_⟩
  rw [Real.dist_eq] at hz ⊢
  have hδ1 : δ ≤ y - parkerCubic χ_a η (b - ε) := min_le_left _ _
  have hδ2 : δ ≤ parkerCubic χ_a η (b + ε) - y := min_le_right _ _
  have hzy := abs_sub_lt_iff.mp hz
  have hz1 : parkerCubic χ_a η (b - ε) < z := by linarith [hzy.2, hδ1]
  have hz2 : z < parkerCubic χ_a η (b + ε) := by linarith [hzy.1, hδ2]
  have hgz : parkerCubic χ_a η (g z) = z := Function.rightInverse_invFun hsurj z
  have hg1 : b - ε < g z := hmono.lt_iff_lt.mp (hgz.symm ▸ hz1)
  have hg2 : g z < b + ε := hmono.lt_iff_lt.mp (hgz.symm ▸ hz2)
  change |g z - b| < ε
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Continuity of `parkerField` on $\mathbb{R}$ for $\chi_a \ge 0$ and $\eta > 0$. -/
theorem parkerField_continuous {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) (c₂ : ℝ) :
    Continuous (parkerField χ_a η c₂) := by
  have hinv : Continuous (Function.invFun (parkerCubic χ_a η)) :=
    continuous_iff_continuousAt.mpr (parkerCubic_invFun_continuousAt hχ hη)
  have hfun : parkerField χ_a η c₂ = fun x ↦ Function.invFun (parkerCubic χ_a η) (c₂ * x) :=
    funext (parkerField_def χ_a η c₂)
  rw [hfun]
  exact hinv.comp (continuous_const.mul continuous_id)

/-- Derivative of `parkerField` at every $x \in \mathbb{R}$. -/
theorem parkerField_hasDerivAt {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) (c₂ x : ℝ) :
    HasDerivAt (parkerField χ_a η c₂)
      (c₂ / (χ_a * parkerField χ_a η c₂ x ^ 2 + η)) x := by
  have hsurj := parkerCubic_surjective hχ hη
  set g : ℝ → ℝ := Function.invFun (parkerCubic χ_a η)
  have hne : χ_a * g (c₂ * x) ^ 2 + η ≠ 0 := by
    have hpos : 0 < χ_a * g (c₂ * x) ^ 2 + η := by positivity
    exact hpos.ne'
  have hinv_deriv : HasDerivAt g (χ_a * g (c₂ * x) ^ 2 + η)⁻¹ (c₂ * x) :=
    (parkerCubic_hasDerivAt χ_a η (g (c₂ * x))).of_local_left_inverse
      (parkerCubic_invFun_continuousAt hχ hη (c₂ * x)) hne
      (Eventually.of_forall (Function.rightInverse_invFun hsurj))
  have hlin : HasDerivAt (fun y : ℝ ↦ c₂ * y) c₂ x := by
    simpa using (hasDerivAt_id x).const_mul c₂
  have hcomp := hinv_deriv.comp x hlin
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · exact (parkerField_def χ_a η c₂ y).symm
  · rw [parkerField_def, div_eq_mul_inv, mul_comm]

/-- `parkerField` has constant total stationary diffusive flux equal to $-c_2$ everywhere on
$\mathbb{R}$. -/
theorem stationaryFlux_parkerField {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) (c₂ x : ℝ) :
    stationaryFlux η χ_a (parkerField χ_a η c₂) x = -c₂ := by
  rw [stationaryFlux_def, (parkerField_hasDerivAt hχ hη c₂ x).deriv]
  have hpos : 0 < χ_a * parkerField χ_a η c₂ x ^ 2 + η := by positivity
  field_simp [hpos.ne']
  ring

/-- `parkerField` defines a global classical steady solution to the 1D ambipolar-Ohmic induction
PDE on all of $\mathbb{R}^2$. -/
theorem parkerField_isAmbipolarOhmicSol {χ_a η : ℝ} (hχ : 0 ≤ χ_a) (hη : 0 < η) (c₂ : ℝ) :
    IsAmbipolarOhmicSol η χ_a (fun x _ ↦ parkerField χ_a η c₂ x) Set.univ := by
  rw [← univ_prod_univ, stationary_isAmbipolarOhmicSol_iff ⟨(0 : ℝ), mem_univ 0⟩]
  intro x _
  refine ⟨(parkerField_hasDerivAt hχ hη c₂ x).differentiableAt, ?_⟩
  refine (hasDerivAt_const x (-c₂)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  exact stationaryFlux_parkerField hχ hη c₂ y

/-- At $x = L_0$, choosing $c_2 = (\frac{1}{3} \chi_a B_0^3 + \eta B_0) / L_0$ yields
$B(L_0) = B_0$. -/
theorem parkerField_at_L₀ {B₀ L₀ η χ_a : ℝ} (hL : L₀ ≠ 0)
    (hη : 0 < η) (hχ : 0 ≤ χ_a) :
    parkerField χ_a η (((1 / 3) * χ_a * B₀ ^ 3 + η * B₀) / L₀) L₀ = B₀ := by
  rw [parkerField_eq_iff hχ hη]
  field_simp [hL]

/-- Dimensionless normalized algebraic equation for Parker's 1963 solution in terms of
$q^2 = \chi_a B_0^2 / \eta$. -/
theorem parkerField_normalized_eq {B₀ L₀ η χ_a : ℝ} (hB : 0 < B₀) (hL : 0 < L₀)
    (hη : 0 < η) (hχ : 0 < χ_a) (x : ℝ) :
    let q2 := parkerRatioSq χ_a B₀ η
    let B := parkerField χ_a η (((1 / 3) * χ_a * B₀ ^ 3 + η * B₀) / L₀)
    x / L₀ = (B x / B₀) * (3 / q2 + (B x / B₀) ^ 2) * (3 / q2 + 1)⁻¹ := by
  intro q2 B
  have hcubic := parkerField_cubic_eq hχ.le hη
    (((1 / 3) * χ_a * B₀ ^ 3 + η * B₀) / L₀) x
  have hq2 : q2 = χ_a * B₀ ^ 2 / η := parkerRatioSq_def χ_a B₀ η
  have hq_pos : 0 < q2 := by rw [hq2]; positivity
  have hdenom : 3 / q2 + 1 ≠ 0 := by positivity
  rw [hq2]
  have hx_eq : x = L₀ * ((1 / 3) * χ_a * B x ^ 3 + η * B x) /
      ((1 / 3) * χ_a * B₀ ^ 3 + η * B₀) := by
    have hc_pos : 0 < (1 / 3) * χ_a * B₀ ^ 3 + η * B₀ := by positivity
    have hmul : ((1 / 3) * χ_a * B₀ ^ 3 + η * B₀) * x =
        L₀ * ((1 / 3) * χ_a * B x ^ 3 + η * B x) := by
      have h1 : (((1 / 3) * χ_a * B₀ ^ 3 + η * B₀) / L₀) * x =
          (1 / 3) * χ_a * B x ^ 3 + η * B x := hcubic.symm
      field_simp [hL.ne'] at h1 ⊢
      linarith
    exact eq_div_of_mul_eq hc_pos.ne' (by linarith)
  conv_lhs => rw [hx_eq]
  have hden1 : (1 / 3) * χ_a * B₀ ^ 3 + η * B₀ ≠ 0 := by positivity
  have hden2 : 3 / (χ_a * B₀ ^ 2 / η) + 1 ≠ 0 := by rw [← hq2]; exact hdenom
  field_simp [hL.ne', hB.ne', hη.ne', hχ.ne', hden1, hden2]
  ring

/-- Exact slope at the null point for Parker's 1963 solution:
$B'(0) = (B_0 / L_0) (q^2 / 3 + 1)$. -/
theorem parkerField_deriv_zero {B₀ L₀ η χ_a : ℝ} (hL : L₀ ≠ 0)
    (hη : 0 < η) (hχ : 0 ≤ χ_a) :
    let q2 := parkerRatioSq χ_a B₀ η
    deriv (parkerField χ_a η (((1 / 3) * χ_a * B₀ ^ 3 + η * B₀) / L₀)) 0 =
      (B₀ / L₀) * (q2 / 3 + 1) := by
  intro q2
  set c₂ : ℝ := ((1 / 3) * χ_a * B₀ ^ 3 + η * B₀) / L₀
  rw [(parkerField_hasDerivAt hχ hη c₂ 0).deriv, parkerField_zero hχ hη c₂]
  dsimp [q2, c₂]
  rw [parkerRatioSq_def]
  field_simp [hL, hη.ne']
  ring

/-! ### Asymptotic profiles and diffusive length scale -/

/-- Purely ambipolar outer asymptotic profile $B_0 (x / L_0)^{1/3}$ (signed). -/
def parkerAmbipolar (B₀ L₀ x : ℝ) : ℝ := B₀ * Real.signedCbrt (x / L₀)

/-- Definitional unfolding of `parkerAmbipolar`. -/
theorem parkerAmbipolar_def (B₀ L₀ x : ℝ) :
    parkerAmbipolar B₀ L₀ x = B₀ * Real.signedCbrt (x / L₀) := by rfl

/-- Linear inner Ohmic-core asymptotic profile $B_0 (x / L_0) (q^2 / 3)$. -/
def parkerLinear (B₀ L₀ q2 x : ℝ) : ℝ := B₀ * (x / L₀) * (q2 / 3)

/-- Definitional unfolding of `parkerLinear`. -/
theorem parkerLinear_def (B₀ L₀ q2 x : ℝ) :
    parkerLinear B₀ L₀ q2 x = B₀ * (x / L₀) * (q2 / 3) := by rfl

/-- Diffusive half-thickness $l_d = L_0 (3 / q^2)^{3/2}$ where the asymptotic Ohmic core and
purely ambipolar profile intersect. -/
def parkerDiffusiveLength (L₀ q2 : ℝ) : ℝ := L₀ * (3 / q2) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `parkerDiffusiveLength`. -/
theorem parkerDiffusiveLength_def (L₀ q2 : ℝ) :
    parkerDiffusiveLength L₀ q2 = L₀ * (3 / q2) ^ (3 / 2 : ℝ) := by rfl

/-- Positivity of `parkerDiffusiveLength` for $L_0 > 0$ and $q^2 > 0$. -/
theorem parkerDiffusiveLength_pos {L₀ q2 : ℝ} (hL : 0 < L₀) (hq : 0 < q2) :
    0 < parkerDiffusiveLength L₀ q2 := by
  rw [parkerDiffusiveLength_def]
  exact mul_pos hL (Real.rpow_pos_of_pos (div_pos (by norm_num) hq) _)

/-- Positive intersection of `parkerAmbipolar` and `parkerLinear` occurs uniquely at
$x = l_d$. -/
theorem parkerAmbipolar_eq_parkerLinear_iff_pos {B₀ L₀ q2 x : ℝ}
    (hB : 0 < B₀) (hL : 0 < L₀) (hq : 0 < q2) (hx : 0 < x) :
    parkerAmbipolar B₀ L₀ x = parkerLinear B₀ L₀ q2 x ↔
      x = parkerDiffusiveLength L₀ q2 := by
  rw [parkerAmbipolar_def, parkerLinear_def, parkerDiffusiveLength_def]
  set u : ℝ := x / L₀
  have hu : 0 < u := div_pos hx hL
  have h3q : 0 < 3 / q2 := div_pos (by norm_num) hq
  have hiff1 : B₀ * Real.signedCbrt u = B₀ * u * (q2 / 3) ↔
      Real.signedCbrt u = u * (q2 / 3) := by
    have hmul : B₀ * u * (q2 / 3) = B₀ * (u * (q2 / 3)) := by ring
    rw [hmul]
    exact mul_right_inj' hB.ne'
  have hiff2 : Real.signedCbrt u = u * (q2 / 3) ↔ u = (u * (q2 / 3)) ^ 3 := by
    constructor
    · intro h
      calc u = Real.signedCbrt u ^ 3 := (Real.signedCbrt_pow_three u).symm
        _ = (u * (q2 / 3)) ^ 3 := by rw [h]
    · intro h
      calc Real.signedCbrt u = Real.signedCbrt ((u * (q2 / 3)) ^ 3) := by rw [← h]
        _ = u * (q2 / 3) := Real.signedCbrt_cube _
  have hiff3 : u = (u * (q2 / 3)) ^ 3 ↔ u ^ 2 = (3 / q2) ^ 3 := by
    have hu0 : u ≠ 0 := hu.ne'
    have hq0 : q2 ≠ 0 := hq.ne'
    have hexp : (u * (q2 / 3)) ^ 3 = u * (u ^ 2 * (q2 / 3) ^ 3) := by ring
    constructor
    · intro h
      have h1 : u * 1 = u * (u ^ 2 * (q2 / 3) ^ 3) := by linarith [hexp]
      have h2 := mul_left_cancel₀ hu0 h1
      field_simp [hq0] at h2 ⊢
      linarith
    · intro h
      have h1 : u ^ 2 * (q2 / 3) ^ 3 = 1 := by
        rw [h]
        field_simp [hq0]
      calc u = u * 1 := by ring
        _ = u * (u ^ 2 * (q2 / 3) ^ 3) := by rw [h1]
        _ = (u * (q2 / 3)) ^ 3 := hexp.symm
  have hiff4 : u ^ 2 = (3 / q2) ^ 3 ↔ u = (3 / q2) ^ (3 / 2 : ℝ) := by
    have hrhs : 0 < (3 / q2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h3q _
    have hrhs_sq : ((3 / q2) ^ (3 / 2 : ℝ)) ^ 2 = (3 / q2) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h3q.le]
      norm_num
    rw [← hrhs_sq]
    constructor
    · intro hsq
      nlinarith
    · intro heq
      rw [heq]
  have hiff5 : u = (3 / q2) ^ (3 / 2 : ℝ) ↔ x = L₀ * (3 / q2) ^ (3 / 2 : ℝ) := by
    dsimp [u]
    rw [div_eq_iff hL.ne', mul_comm]
  exact hiff1.trans (hiff2.trans (hiff3.trans (hiff4.trans hiff5)))

/-! ### Flux transfer rate and Joule dissipation -/

/-- Constant purely ambipolar stationary diffusive flux of `parkerAmbipolar` away from $x = 0$. -/
theorem stationaryFlux_parkerAmbipolar {χ_a B₀ L₀ x : ℝ} (hL : L₀ ≠ 0) (hx : x ≠ 0) :
    stationaryFlux 0 χ_a (parkerAmbipolar B₀ L₀) x = -(1 / 3) * χ_a * B₀ ^ 3 / L₀ := by
  have hdiv : x / L₀ ≠ 0 := div_ne_zero hx hL
  have hlin : HasDerivAt (fun y ↦ y / L₀) (L₀⁻¹) x := by
    simpa [one_div] using (hasDerivAt_id x).div_const L₀
  have hcomp := ((Real.hasDerivAt_signedCbrt hdiv).comp x hlin).const_mul B₀
  have hd : HasDerivAt (parkerAmbipolar B₀ L₀)
      (B₀ * ((1 / (3 * Real.signedCbrt (x / L₀) ^ 2)) * L₀⁻¹)) x :=
    hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (parkerAmbipolar_def B₀ L₀ y).symm)
  rw [stationaryFlux_pure, parkerAmbipolar_def, hd.deriv]
  have hsne : Real.signedCbrt (x / L₀) ≠ 0 := mt Real.signedCbrt_eq_zero_iff.mp hdiv
  have hsq : Real.signedCbrt (x / L₀) ^ 2 ≠ 0 := pow_ne_zero 2 hsne
  field_simp [hL, hsq]

/-- Derivative of `parkerLinear`. -/
theorem hasDerivAt_parkerLinear (B₀ L₀ q2 x : ℝ) :
    HasDerivAt (parkerLinear B₀ L₀ q2) (B₀ * q2 / (3 * L₀)) x := by
  have hd : HasDerivAt (fun y ↦ B₀ * (y / L₀) * (q2 / 3))
      (B₀ * (1 / L₀) * (q2 / 3)) x := by
    exact (((hasDerivAt_id x).div_const L₀).const_mul B₀).mul_const (q2 / 3)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    (parkerLinear_def B₀ L₀ q2 y).symm)).congr_deriv ?_
  ring

/-- Equality between the Ohmic flux transfer rate of `parkerLinear` and the purely ambipolar
flux transfer rate of `parkerAmbipolar`. -/
theorem parker_flux_transfer_rate_eq {η χ_a B₀ L₀ x : ℝ} (hη : η ≠ 0) (hL : L₀ ≠ 0)
    (hx : x ≠ 0) :
    η * deriv (parkerLinear B₀ L₀ (parkerRatioSq χ_a B₀ η)) x =
        (1 / 3) * χ_a * B₀ ^ 3 / L₀ ∧
      (1 / 3) * χ_a * B₀ ^ 3 / L₀ = -stationaryFlux 0 χ_a (parkerAmbipolar B₀ L₀) x := by
  rw [(hasDerivAt_parkerLinear B₀ L₀ _ x).deriv, parkerRatioSq_def,
    stationaryFlux_parkerAmbipolar hL hx]
  constructor
  · field_simp [hη, hL]
  · ring

/-- Signed flux matching between the Ohmic inner core `parkerLinear` and the outer
`parkerAmbipolar` profile. -/
theorem stationaryFlux_parkerLinear_eq_parkerAmbipolar {η χ_a B₀ L₀ x : ℝ}
    (hη : η ≠ 0) (hL : L₀ ≠ 0) (hx : x ≠ 0) :
    stationaryFlux η 0 (parkerLinear B₀ L₀ (parkerRatioSq χ_a B₀ η)) x =
      stationaryFlux 0 χ_a (parkerAmbipolar B₀ L₀) x := by
  rw [stationaryFlux_def, zero_mul, add_zero]
  have h := parker_flux_transfer_rate_eq (χ_a := χ_a) (B₀ := B₀) hη hL hx
  linarith [h.1, h.2]

/-- Linear purely Ohmic solution $B_0 (x / L_0)$ connecting $(-L_0, -B_0)$ to $(L_0, B_0)$. -/
def parkerPureOhmic (B₀ L₀ x : ℝ) : ℝ := B₀ * (x / L₀)

/-- Definitional unfolding of `parkerPureOhmic`. -/
theorem parkerPureOhmic_def (B₀ L₀ x : ℝ) : parkerPureOhmic B₀ L₀ x = B₀ * (x / L₀) := by rfl

/-- Derivative of `parkerPureOhmic`. -/
theorem hasDerivAt_parkerPureOhmic (B₀ L₀ x : ℝ) :
    HasDerivAt (parkerPureOhmic B₀ L₀) (B₀ / L₀) x := by
  have hd : HasDerivAt (fun y ↦ B₀ * (y / L₀)) (B₀ * (1 / L₀)) x :=
    ((hasDerivAt_id x).div_const L₀).const_mul B₀
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    (parkerPureOhmic_def B₀ L₀ y).symm)).congr_deriv ?_
  ring

/-- Exact Joule dissipation integral ratio: the total Ohmic Joule dissipation of the inner
Parker profile over $[-l_d, l_d]$ is $(2 / \sqrt{3}) q$ times that of the simple pure Ohmic
profile over $[0, L_0]$. -/
theorem parker_joule_dissipation_ratio {μ₀ η χ_a B₀ L₀ : ℝ}
    (hμ : 0 < μ₀) (hη : 0 < η) (hχ : 0 < χ_a) (hB : 0 < B₀) (hL : 0 < L₀) :
    let q := √(parkerRatioSq χ_a B₀ η)
    let l_d := parkerDiffusiveLength L₀ (q ^ 2)
    (∫ x in (-l_d)..l_d, (η / μ₀) * (deriv (parkerLinear B₀ L₀ (q ^ 2)) x) ^ 2) /
      (∫ x in 0..L₀, (η / μ₀) * (deriv (parkerPureOhmic B₀ L₀) x) ^ 2) =
      (2 / √3) * q := by
  intro q l_d
  have hq2_pos : 0 < parkerRatioSq χ_a B₀ η := by rw [parkerRatioSq_def]; positivity
  have hq : 0 < q := Real.sqrt_pos.mpr hq2_pos
  have hq_sq : q ^ 2 = parkerRatioSq χ_a B₀ η := Real.sq_sqrt hq2_pos.le
  have hderiv_lin : ∀ x : ℝ, deriv (parkerLinear B₀ L₀ (q ^ 2)) x = B₀ * q ^ 2 / (3 * L₀) :=
    fun x ↦ (hasDerivAt_parkerLinear B₀ L₀ (q ^ 2) x).deriv
  have hderiv_ohm : ∀ x : ℝ, deriv (parkerPureOhmic B₀ L₀) x = B₀ / L₀ :=
    fun x ↦ (hasDerivAt_parkerPureOhmic B₀ L₀ x).deriv
  have hint_lin : ∫ x in (-l_d)..l_d, (η / μ₀) * (deriv (parkerLinear B₀ L₀ (q ^ 2)) x) ^ 2 =
      (2 * l_d) * ((η / μ₀) * (B₀ * q ^ 2 / (3 * L₀)) ^ 2) := by
    simp only [hderiv_lin, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint_ohm : ∫ x in 0..L₀, (η / μ₀) * (deriv (parkerPureOhmic B₀ L₀) x) ^ 2 =
      L₀ * ((η / μ₀) * (B₀ / L₀) ^ 2) := by
    simp only [hderiv_ohm, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hld : l_d = L₀ * (3 * √3 / q ^ 3) := by
    dsimp [l_d]
    rw [parkerDiffusiveLength_def]
    have hnum : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * √3 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hden : (q ^ 2) ^ (3 / 2 : ℝ) = q ^ 3 := by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq.le]
      norm_num
    rw [Real.div_rpow (by norm_num) (sq_nonneg q), hnum, hden]
  rw [hint_lin, hint_ohm, hld]
  have hsq3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hden_ne : L₀ * ((η / μ₀) * (B₀ / L₀) ^ 2) ≠ 0 := by positivity
  field_simp [hμ.ne', hη.ne', hχ.ne', hB.ne', hL.ne', hq.ne', hsqrt3_ne, hden_ne]
  nlinarith [hsq3]

end Papers.arxiv_2604_25013
