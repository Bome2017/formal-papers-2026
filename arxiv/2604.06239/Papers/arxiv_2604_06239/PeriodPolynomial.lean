module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "The Domb Ap'ery-limit and a
   proof of the Ramanujan Machine conjecture Z2", arXiv:2604.06239,
   https://arxiv.org/abs/2604.06239. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06239.EichlerIntegral

import PaperLib.Analysis.MellinTransform.Asymptotics
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.MellinTransform

/-!
# Period Polynomial of the Eichler Integral and Fixed-Point Derivative Relation

Formalizes the Atkin–Lehner period polynomial law for the weight-$-2$ Eichler integral $E(\tau)$
and its fixed-point derivative consequence at $\tau_*$ from Sections 5 and 6 of Alex Shvets's
paper *"The Domb Apéry-limit and a proof of the Ramanujan Machine conjecture Z2"*
(`arXiv:2604.06239`) under standard Lean axioms:

1. **Period polynomial $H(\tau) = (E \mid_{-2} W)(\tau) + E(\tau)$ (`dombPeriodPoly`)**:
   holomorphy, vanishing of $D^3 H$ via Bol's identity and $g \mid_4 W = -g$, and deduction that
   $H(\tau)$ is a quadratic polynomial in $\tau$.
2. **Geodesic restriction $F(y) = E(\tau(y))$ (`dombGeodesicEichler`)**: exponential Dirichlet
   series expansion, continuity on $(0, \infty)$, and geodesic Atkin–Lehner relation
   $(E \mid_{-2} W)(\tau(y)) = -y^2 F(1 / y)$.
3. **Mellin transform and Mellin inversion**: convergence and identification
   $\mathcal{M}[F](s) = -\Gamma(s)(\pi / \sqrt{3})^{-s} L^*(s + 3)$ for $\mathrm{Re}\,s > 1$, and
   vertical-line Mellin inversion for $c > 1$.
4. **Contour shift and line functional equation**: removable singularities at $s = -1, -3$,
   simple-pole residues at $s = 0, -2$, Cauchy–Goursat rectangle contour shift from
   $\mathrm{Re}\,s = 3 / 2$ to $\mathrm{Re}\,s = -7 / 2$, and the functional equation
   $F(y) - y^2 F(1 / y) = \frac{7}{24}\zeta(3)(1 - y^2)$.
5. **Atkin–Lehner transformation law and fixed-point derivative identity**: evaluation of
   $(E \mid_{-2} W)(\tau) + E(\tau)$ on all $\tau \in \mathbb{H}$ and differentiation at $\tau_*$
   yielding $E(\tau_*) + \frac{E'(\tau_*)}{2i\sqrt{3}} = \frac{7}{24}\zeta(3)$.

## Main declarations

- `dombPeriodPoly`, `dombPeriodPoly_def`, `dombPeriodPoly_apply`,
  `dombPeriodPoly_mdifferentiable`, `iterate_three_normalizedDerivOfComplex_dombPeriodPoly`,
  `iteratedDeriv_three_dombPeriodPoly`, `exists_quadratic_dombPeriodPoly`.
- `dombGeodesicEichler`, `dombGeodesicEichler_def`, `dombGeodesicEichler_of_pos`,
  `hasSum_dombGeodesicEichler`, `continuousOn_dombGeodesicEichler`,
  `dombSlash_dombEichler_dombGeodesic`, `dombPeriodPoly_dombGeodesic`.
- `mellinConvergent_dombGeodesicEichler`, `mellin_dombGeodesicEichler`,
  `dombGeodesicEichler_eq_neg_mellinInv`.
- `tendsto_dombCompletedLStar_neg_three`, `dombGeodesicEichler_functional_eq`.
- `dombEichler_atkinLehner`, `dombEichler_atkinLehner_eq_dombGLFunction`,
  `dombEichler_dombTauStar_add_deriv`.

## Source correspondence

- `domb_apery_lim.tex`, `\label{prop:E-transform}` and
  `\eqref{eq:E-transform}`:
  `dombPeriodPoly`, `iterate_three_normalizedDerivOfComplex_dombPeriodPoly`,
  `exists_quadratic_dombPeriodPoly`, `dombEichler_atkinLehner`,
  `dombEichler_atkinLehner_eq_dombGLFunction`.
- `domb_apery_lim.tex`, `\eqref{eq:F-y-def}`:
  `dombGeodesicEichler`, `hasSum_dombGeodesicEichler`, `dombSlash_dombEichler_dombGeodesic`,
  `dombPeriodPoly_dombGeodesic`.
- `domb_apery_lim.tex`, `\eqref{eq:Mellin-E}`:
  `mellinConvergent_dombGeodesicEichler`, `mellin_dombGeodesicEichler`,
  `dombGeodesicEichler_eq_neg_mellinInv`.
- `domb_apery_lim.tex`, `\eqref{eq:line-functional}`:
  `tendsto_dombCompletedLStar_neg_three`, `dombGeodesicEichler_functional_eq`.
- `domb_apery_lim.tex`, `\eqref{eq:E-derivative-relation}`:
  `dombEichler_dombTauStar_add_deriv`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2604_06239

open UpperHalfPlane hiding I
open Complex Real Filter Set MeasureTheory ModularForm Derivative TauCeti
open scoped Manifold ModularForm Topology

local notation "𝕢" => Function.Periodic.qParam

/-! ### 1. Period Polynomial $H(\tau) = (E \mid_{-2} W)(\tau) + E(\tau)$ -/

section PeriodPoly

/-- The weight-$-2$ Atkin–Lehner period combination
$H(\tau) = (E \mid_{-2} W)(\tau) + E(\tau)$ on $\mathbb{H}$. -/
def dombPeriodPoly (τ : ℍ) : ℂ :=
  dombSlash (-2) dombW dombEichler τ + dombEichler τ

/-- Function-level unfolding of `dombPeriodPoly`. -/
theorem dombPeriodPoly_def :
    dombPeriodPoly = fun τ : ℍ ↦ dombSlash (-2) dombW dombEichler τ + dombEichler τ := by rfl

@[simp, grind =] theorem dombPeriodPoly_apply (τ : ℍ) :
    dombPeriodPoly τ = dombSlash (-2) dombW dombEichler τ + dombEichler τ := by rfl

/-- `dombPeriodPoly` is holomorphic on $\mathbb{H}$. -/
theorem dombPeriodPoly_mdifferentiable : MDiff dombPeriodPoly :=
  (dombSlash_mdifferentiable (-2) dombW_det_pos dombEichler_mdifferentiable).add
    dombEichler_mdifferentiable

/-- Bol's identity and the anti-invariance $g \mid_4 W = -g$ annihilate $D^3 H$ on
$\mathbb{H}$. -/
theorem iterate_three_normalizedDerivOfComplex_dombPeriodPoly (τ : ℍ) :
    D^[3] dombPeriodPoly τ = 0 := by
  have hmd1 : MDiff (dombSlash (-2) dombW dombEichler) :=
    dombSlash_mdifferentiable (-2) dombW_det_pos dombEichler_mdifferentiable
  have hfn : dombPeriodPoly = dombSlash (-2) dombW dombEichler + dombEichler := dombPeriodPoly_def
  rw [hfn, Derivative.iterate_normalizedDerivOfComplex_add hmd1 dombEichler_mdifferentiable 3,
    Pi.add_apply, bol_identity_dombW dombEichler_mdifferentiable τ,
    iterate_three_normalizedDerivOfComplex_dombEichler, Pi.neg_apply, dombSlash_neg,
    dombG_slash_dombW]
  ring

/-- Vanishing of the third complex coordinate derivative of `dombPeriodPoly ∘ ofComplex` on the
upper half-plane. -/
theorem iteratedDeriv_three_dombPeriodPoly (z : ℂ) (hz : 0 < z.im) :
    iteratedDeriv 3 (dombPeriodPoly ∘ ofComplex) z = 0 := by
  let τ : ℍ := ⟨z, hz⟩
  have h := iterate_normalizedDerivOfComplex_eq_iteratedDeriv dombPeriodPoly_mdifferentiable 3 τ
  rw [iterate_three_normalizedDerivOfComplex_dombPeriodPoly τ] at h
  have hc : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 3 ≠ 0 :=
    pow_ne_zero 3 (inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]))
  exact (mul_eq_zero.mp h.symm).resolve_left hc

private lemma eq_const_on_upperHalfPlaneSet {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hd : ∀ z : ℂ, 0 < z.im → deriv f z = 0) {z : ℂ} (hz : 0 < z.im) :
    f z = f Complex.I := by
  have hU_open : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hU_pre : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hI : Complex.I ∈ {w : ℂ | 0 < w.im} := by simp
  exact hU_open.is_const_of_deriv_eq_zero hU_pre hf (fun w hw ↦ hd w hw) hz hI

/-- Because $H^{(3)} = 0$ on the upper half-plane, `dombPeriodPoly` is a polynomial of degree at
most $2$ in $\tau$. -/
theorem exists_quadratic_dombPeriodPoly :
    ∃ c₀ c₁ c₂ : ℂ, ∀ τ : ℍ, dombPeriodPoly τ = c₀ + c₁ * (τ : ℂ) + c₂ * (τ : ℂ) ^ 2 := by
  let g : ℂ → ℂ := dombPeriodPoly ∘ ofComplex
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have han : ∀ m : ℕ, ∀ z ∈ U, AnalyticAt ℂ (iteratedDeriv m g) z := fun m ↦ by
    induction m with
    | zero =>
      intro z hz
      simpa [iteratedDeriv_zero] using
        TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex dombPeriodPoly_mdifferentiable hz
    | succ m ihm =>
      intro z hz
      simpa [iteratedDeriv_succ] using (ihm z hz).deriv
  have hd2_const : ∀ z ∈ U, iteratedDeriv 2 g z = iteratedDeriv 2 g Complex.I := by
    refine fun z hz ↦ eq_const_on_upperHalfPlaneSet
      (fun w hw ↦ (han 2 w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ ?_) hz
    rw [← iteratedDeriv_succ]
    exact iteratedDeriv_three_dombPeriodPoly w hw
  set c₂ : ℂ := iteratedDeriv 2 g Complex.I / 2
  let g₁ : ℂ → ℂ := fun z ↦ deriv g z - 2 * c₂ * z
  have hg₁_diff : ∀ z ∈ U, DifferentiableAt ℂ g₁ z := fun z hz ↦ by
    have hd1 : DifferentiableAt ℂ (deriv g) z := by
      simpa [iteratedDeriv_one] using (han 1 z hz).differentiableAt
    exact hd1.sub ((differentiableAt_const (2 * c₂)).mul differentiableAt_id)
  have hg₁_const : ∀ z ∈ U, g₁ z = g₁ Complex.I := by
    refine fun z hz ↦ eq_const_on_upperHalfPlaneSet
      (fun w hw ↦ (hg₁_diff w hw).differentiableWithinAt) (fun w hw ↦ ?_) hz
    have hd1 : HasDerivAt (deriv g) (iteratedDeriv 2 g w) w := by
      have h := (han 1 w hw).differentiableAt.hasDerivAt
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
    have hd_lin : HasDerivAt (fun u : ℂ ↦ 2 * c₂ * u) (2 * c₂) w := by
      simpa using (hasDerivAt_id w).const_mul (2 * c₂)
    change deriv (fun u ↦ deriv g u - 2 * c₂ * u) w = 0
    rw [(hd1.fun_sub hd_lin).deriv, hd2_const w hw]
    dsimp only [c₂]; ring
  set c₁ : ℂ := g₁ Complex.I
  let g₀ : ℂ → ℂ := fun z ↦ g z - c₁ * z - c₂ * z ^ 2
  have hg₀_const : ∀ z ∈ U, g₀ z = g₀ Complex.I := by
    refine fun z hz ↦ eq_const_on_upperHalfPlaneSet (fun w hw ↦ ?_) (fun w hw ↦ ?_) hz
    · have hd0 : DifferentiableAt ℂ g w := by
        simpa [iteratedDeriv_zero] using (han 0 w hw).differentiableAt
      exact ((hd0.sub ((differentiableAt_const c₁).mul differentiableAt_id)).sub
        ((differentiableAt_const c₂).mul (differentiableAt_id.pow 2))).differentiableWithinAt
    · have hd0 : HasDerivAt g (deriv g w) w := by
        have h : DifferentiableAt ℂ g w := by
          simpa [iteratedDeriv_zero] using (han 0 w hw).differentiableAt
        exact h.hasDerivAt
      have hd_c1 : HasDerivAt (fun u : ℂ ↦ c₁ * u) c₁ w := by
        simpa using (hasDerivAt_id w).const_mul c₁
      have hd_c2 : HasDerivAt (fun u : ℂ ↦ c₂ * u ^ 2) (2 * c₂ * w) w :=
        (((hasDerivAt_id w).fun_pow 2).const_mul c₂).congr_deriv (by simp; ring)
      change deriv (fun u ↦ g u - c₁ * u - c₂ * u ^ 2) w = 0
      rw [((hd0.fun_sub hd_c1).fun_sub hd_c2).deriv]
      have h1 := hg₁_const w hw
      dsimp only [g₁, c₁] at h1 ⊢
      linear_combination h1
  refine ⟨g₀ Complex.I, c₁, c₂, fun τ ↦ ?_⟩
  have h0 := hg₀_const (τ : ℂ) τ.im_pos
  have hgτ : g (τ : ℂ) = dombPeriodPoly τ := by simp [g, ofComplex_apply]
  dsimp only [g₀] at h0
  rw [hgτ] at h0
  linear_combination h0

end PeriodPoly

/-! ### 2. Geodesic Restriction $F(y) = E(\tau(y))$ -/

section GeodesicRestriction

/-- Restriction $F(y) = E(\tau(y))$ of `dombEichler` to the $W$-invariant vertical geodesic
$\tau(y) = \frac{1}{2} + \frac{iy}{2\sqrt{3}}$ for $y > 0$ (extended by $0$ for $y \le 0$). -/
def dombGeodesicEichler (y : ℝ) : ℂ :=
  if hy : 0 < y then dombEichler (dombGeodesic y hy) else 0

/-- Function-level unfolding of `dombGeodesicEichler`. -/
theorem dombGeodesicEichler_def :
    dombGeodesicEichler = fun y : ℝ ↦ if hy : 0 < y then dombEichler (dombGeodesic y hy) else 0 :=
  by rfl

@[simp] theorem dombGeodesicEichler_of_pos {y : ℝ} (hy : 0 < y) :
    dombGeodesicEichler y = dombEichler (dombGeodesic y hy) := by
  simp [dombGeodesicEichler, hy]

/-- Exponential series expansion
$F(y) = -\sum_{n \ge 0} \frac{(-1)^n a_n}{n^3} \exp(-\pi n y / \sqrt{3})$ for $y > 0$. -/
theorem hasSum_dombGeodesicEichler {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ ↦ -((-1 : ℂ) ^ n * dombEisensteinCoeff n / (n : ℂ) ^ 3 *
      Real.exp (-Real.pi * n * y / Real.sqrt 3))) (dombGeodesicEichler y) := by
  rw [dombGeodesicEichler_of_pos hy]
  refine (hasSum_dombEichler_dombEisensteinCoeff (dombGeodesic y hy)).congr_fun fun n ↦ ?_
  rw [qParam_one_dombGeodesic y hy, Complex.ofReal_neg,
    show (-((Real.exp (-Real.pi * y / Real.sqrt 3) : ℝ) : ℂ)) ^ n =
      (-1 : ℂ) ^ n * ((Real.exp (-Real.pi * y / Real.sqrt 3) ^ n : ℝ) : ℂ) by
      rw [neg_eq_neg_one_mul, mul_pow, Complex.ofReal_pow],
    ← Real.exp_nat_mul, show (n : ℝ) * (-Real.pi * y / Real.sqrt 3) =
      -Real.pi * n * y / Real.sqrt 3 by ring]
  ring

private lemma continuousAt_dombGeodesicEichler {y : ℝ} (hy : 0 < y) :
    ContinuousAt dombGeodesicEichler y := by
  let path : ℝ → ℂ := fun t ↦ 1 / 2 + Complex.I * (t : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ)
  have hpath : ContinuousAt path y := by fun_prop
  have hE : ContinuousAt (dombEichler ∘ ofComplex) (path y) := by
    have hcoe : path y = (dombGeodesic y hy : ℂ) := (coe_dombGeodesic y hy).symm
    rw [hcoe]
    exact (UpperHalfPlane.mdifferentiableAt_iff.mp
      (dombEichler_mdifferentiable (dombGeodesic y hy))).continuousAt
  refine (hE.comp hpath).congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
  have hof : ofComplex (path t) = dombGeodesic t ht := by
    change ofComplex (1 / 2 + Complex.I * (t : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ)) = _
    rw [← coe_dombGeodesic t ht, ofComplex_apply]
  simp [Function.comp_apply, hof, dombGeodesicEichler_of_pos ht]

/-- `dombGeodesicEichler` is continuous on $(0, \infty)$. -/
theorem continuousOn_dombGeodesicEichler : ContinuousOn dombGeodesicEichler (Set.Ioi 0) :=
  fun _ hy ↦ (continuousAt_dombGeodesicEichler hy).continuousWithinAt

/-- Evaluation of $(E \mid_{-2} W)(\tau(y)) = -y^2 F(1 / y)$ along the $W$-invariant geodesic. -/
theorem dombSlash_dombEichler_dombGeodesic {y : ℝ} (hy : 0 < y) :
    dombSlash (-2) dombW dombEichler (dombGeodesic y hy) =
      -(y : ℂ) ^ 2 * dombGeodesicEichler (1 / y) := by
  rw [dombSlash_neg_two_apply, dombW_det,
    denom_dombW_dombGeodesic y hy, dombW_smul_dombGeodesic y hy,
    ← dombGeodesicEichler_of_pos (one_div_pos.mpr hy)]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hden : (Complex.I * (Real.sqrt 3 : ℂ) * (y : ℂ)) ^ 2 = -3 * (y : ℂ) ^ 2 := by
    calc (Complex.I * (Real.sqrt 3 : ℂ) * (y : ℂ)) ^ 2
        = Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * (y : ℂ) ^ 2 := by ring
      _ = -3 * (y : ℂ) ^ 2 := by rw [Complex.I_sq, hsq]; ring
  rw [hden]
  push_cast
  ring

/-- Along the geodesic, $H(\tau(y)) = F(y) - y^2 F(1 / y)$ for all $y > 0$. -/
theorem dombPeriodPoly_dombGeodesic {y : ℝ} (hy : 0 < y) :
    dombPeriodPoly (dombGeodesic y hy) =
      dombGeodesicEichler y - (y : ℂ) ^ 2 * dombGeodesicEichler (1 / y) := by
  rw [dombPeriodPoly_apply, dombSlash_dombEichler_dombGeodesic hy, dombGeodesicEichler_of_pos hy]
  ring

end GeodesicRestriction

/-! ### 3. Mellin Transform and Mellin Inversion -/

section MellinTransform

private lemma pi_div_sqrt3_pos : 0 < Real.pi / Real.sqrt 3 :=
  div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))

private lemma mellin_exp_neg_pi_div_sqrt3 {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ (Real.exp (-(Real.pi / Real.sqrt 3 * t)) : ℂ)) s =
      ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s) * Complex.Gamma s := by
  have hm0 : mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) s = Complex.Gamma s := by
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  have hcomp := mellin_comp_mul_left (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) s pi_div_sqrt3_pos
  change mellin (fun t : ℝ ↦ (Real.exp (-(Real.pi / Real.sqrt 3 * t)) : ℂ)) s = _ at hcomp
  rw [hcomp, hm0, smul_eq_mul]
  push_cast
  rfl

private lemma summable_norm_dombGeodesic_coeff {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦
      ‖-((-1 : ℂ) ^ n * dombEisensteinCoeff n / (n : ℂ) ^ 3)‖ * (n : ℝ) ^ (-s.re) := by
  have hs3 : 4 < (s + 3).re := by simp only [Complex.add_re, Complex.re_ofNat]; linarith
  refine (LSeriesSummable_alt_dombEisensteinCoeff hs3).norm.congr fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [hn, ↓reduceIte, norm_neg, norm_div, norm_pow, Complex.norm_natCast,
      Complex.add_re, Complex.re_ofNat]
    rw [Real.rpow_add hn0, Real.rpow_ofNat, Real.rpow_neg hn0.le]
    field_simp [hn0.ne']

private lemma hasSum_smul_exp_dombGeodesicEichler {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ ↦ (-((-1 : ℂ) ^ n * dombEisensteinCoeff n / (n : ℂ) ^ 3)) •
      (Real.exp (-(Real.pi / Real.sqrt 3 * ((n : ℝ) * y))) : ℂ)) (dombGeodesicEichler y) := by
  refine (hasSum_dombGeodesicEichler hy).congr_fun fun n ↦ ?_
  rw [show -(Real.pi / Real.sqrt 3 * ((n : ℝ) * y)) = -Real.pi * n * y / Real.sqrt 3 by ring]
  simp only [smul_eq_mul, neg_mul]

/-- The Mellin transform of `dombGeodesicEichler` converges absolutely for
$\mathrm{Re}\,s > 1$. -/
theorem mellinConvergent_dombGeodesicEichler {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent dombGeodesicEichler s := by
  refine MeasureTheory.mellinConvergent_of_hasSum_smul_comp_mul
    (lam := fun n : ℕ ↦ -((-1 : ℂ) ^ n * dombEisensteinCoeff n / (n : ℂ) ^ 3))
    (mu := fun n : ℕ ↦ (n : ℝ))
    (g := fun t : ℝ ↦ (Real.exp (-(Real.pi / Real.sqrt 3 * t)) : ℂ))
    (fun n ↦ ?_) (TauCeti.mellinConvergent_exp_neg_mul pi_div_sqrt3_pos (by linarith))
    (summable_norm_dombGeodesic_coeff hs) (fun _ hy ↦ hasSum_smul_exp_dombGeodesicEichler hy)
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl (by simp)
  · exact Or.inr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))

/-- Identification of the Mellin transform $\mathcal{M}[F](s) = -\Gamma(s)(\pi / \sqrt{3})^{-s}
L^*(s + 3)$ for $\mathrm{Re}\,s > 1$. -/
theorem mellin_dombGeodesicEichler {s : ℂ} (hs : 1 < s.re) :
    mellin dombGeodesicEichler s = -dombCompletedLStar s := by
  have hs3 : 4 < (s + 3).re := by simp only [Complex.add_re, Complex.re_ofNat]; linarith
  have hmu : ∀ n : ℕ, -((-1 : ℂ) ^ n * dombEisensteinCoeff n / (n : ℂ) ^ 3) = 0 ∨ 0 < (n : ℝ) :=
    fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · exact Or.inl (by simp)
      · exact Or.inr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  rw [MeasureTheory.mellin_eq_tsum_smul_mellin_of_hasSum_smul_comp_mul hmu
    (TauCeti.mellinConvergent_exp_neg_mul pi_div_sqrt3_pos (by linarith))
    (summable_norm_dombGeodesic_coeff hs) (fun _ hy ↦ hasSum_smul_exp_dombGeodesicEichler hy),
    mellin_exp_neg_pi_div_sqrt3 (by linarith), smul_eq_mul]
  have hterm : (fun n : ℕ ↦ -((-1 : ℂ) ^ n * dombEisensteinCoeff n / (n : ℂ) ^ 3) *
      ((n : ℝ) : ℂ) ^ (-s)) =
      fun n : ℕ ↦ -LSeries.term (fun m : ℕ ↦ (-1 : ℂ) ^ m * dombEisensteinCoeff m) (s + 3) n := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, Complex.ofReal_natCast]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [Complex.cpow_add _ _ hn0, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
        Complex.cpow_natCast, Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
  rw [hterm, tsum_neg, ← LSeries, LSeries_alt_dombEisensteinCoeff_eq hs3, dombCompletedLStar_def]
  ring

/-- Mellin inversion formula $F(y) = -\frac{1}{2\pi}\int_{-\infty}^\infty
\Gamma(c + it)(\pi / \sqrt{3})^{-(c + it)} L^*(c + 3 + it) y^{-(c + it)}\,\mathrm{d}t$ for
$c > 1$ and $y > 0$. -/
theorem dombGeodesicEichler_eq_neg_mellinInv {c : ℝ} (hc : 1 < c) {y : ℝ} (hy : 0 < y) :
    dombGeodesicEichler y = -mellinInv c dombCompletedLStar y := by
  have hc_re : 1 < (c : ℂ).re := by simpa using hc
  have hc_nat : ∀ n : ℕ, c ≠ -(n : ℝ) := fun n h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hline : ∀ t : ℝ, mellin dombGeodesicEichler ((c : ℂ) + (t : ℂ) * I) =
      -dombCompletedLStar ((c : ℂ) + (t : ℂ) * I) := fun t ↦
    mellin_dombGeodesicEichler (by simp [hc])
  have hvi : Complex.VerticalIntegrable (mellin dombGeodesicEichler) c := by
    change Integrable (fun t : ℝ ↦ mellin dombGeodesicEichler ((c : ℂ) + (t : ℂ) * I)) volume
    simp_rw [hline]
    exact (verticalIntegrable_dombCompletedLStar hc_nat).neg
  rw [← mellinInv_mellin_eq c dombGeodesicEichler hy
    (mellinConvergent_dombGeodesicEichler hc_re) hvi (continuousAt_dombGeodesicEichler hy)]
  simp only [mellinInv, hline, smul_neg, integral_neg]

end MellinTransform

/-! ### 4. Contour Shift and Line Functional Equation -/

section ContourShift

/-- Because $L^*(0) = 0$, the completed Mellin integrand `dombCompletedLStar` has a finite limit
(removable singularity) at $s = -3$. -/
theorem tendsto_dombCompletedLStar_neg_three :
    ∃ L : ℂ, Tendsto dombCompletedLStar (𝓝[≠] (-3)) (𝓝 L) := by
  let F : ℂ → ℂ := fun s ↦ Complex.Gamma (s + 4) / (s * (s + 1) * (s + 2)) *
    ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s) * dslope (fun z ↦ dombLStar (z + 3)) (-3) s
  have hpi3 : (Real.pi : ℂ) / Real.sqrt 3 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have hF_cont : ContinuousAt F (-3) := by
    have hΓ : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + 4)) (-3) :=
      (Complex.differentiableAt_Gamma _ fun n h ↦ by
        have := congr_arg Complex.re h
        simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat,
          Complex.natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n]).continuousAt.comp (by fun_prop)
    have hd : ContinuousAt (dslope (fun z : ℂ ↦ dombLStar (z + 3)) (-3)) (-3) :=
      continuousAt_dslope_same.mpr
        (differentiable_dombLStar.comp (differentiable_id.add_const 3) (-3))
    exact (((hΓ.div (by fun_prop) (by norm_num)).mul
      (continuousAt_id.neg.const_cpow (Or.inl hpi3))).mul hd)
  refine ⟨F (-3), (hF_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (-3 : ℂ) ≠ 0)),
    nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (-3 : ℂ) ≠ -1)),
    nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (-3 : ℂ) ≠ -2))]
    with s hs3 hs0 hs1 hs2
  have hs3_ne : s ≠ -3 := Set.mem_compl_singleton_iff.mp hs3
  have hs1' : s + 1 ≠ 0 := fun h ↦ hs1 (by linear_combination h)
  have hs2' : s + 2 ≠ 0 := fun h ↦ hs2 (by linear_combination h)
  have hs3' : s + 3 ≠ 0 := fun h ↦ hs3_ne (by linear_combination h)
  have hΓ4 : Complex.Gamma (s + 4) = (s + 3) * (s + 2) * (s + 1) * s * Complex.Gamma s := by
    rw [show s + 4 = (s + 3) + 1 by ring, Complex.Gamma_add_one (s + 3) hs3',
      show s + 3 = (s + 2) + 1 by ring, Complex.Gamma_add_one (s + 2) hs2',
      show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one (s + 1) hs1',
      Complex.Gamma_add_one s hs0]
    ring
  have hds : dslope (fun z : ℂ ↦ dombLStar (z + 3)) (-3) s = dombLStar (s + 3) / (s + 3) := by
    rw [dslope_of_ne _ hs3_ne, slope_def_field, show (-3 : ℂ) + 3 = 0 by norm_num, dombLStar_zero,
      sub_zero, sub_neg_eq_add]
  simp only [F, dombCompletedLStar_def, hΓ4, hds]
  field_simp [hs0, hs1', hs2', hs3']

private lemma remove_pole_on_sdiff {U T : Set ℂ} (hU : IsOpen U) (hT : T.Finite)
    {c : ℂ} (hcU : c ∈ U) (hcT : c ∉ T) {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (U \ insert c T))
    (ht : Tendsto (fun z : ℂ ↦ (z - c) * g z) (𝓝[≠] c) (𝓝 0)) :
    ∃ g' : ℂ → ℂ, DifferentiableOn ℂ g' (U \ T) ∧ ∀ z, z ≠ c → g' z = g z := by
  have hsdiff : U \ insert c T = (U \ T) \ {c} := by
    ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hV : U \ insert c T ∈ 𝓝[≠] c := by
    rw [hsdiff]
    exact sdiff_mem_nhdsWithin_compl ((hU.sdiff hT.isClosed).mem_nhds ⟨hcU, hcT⟩) {c}
  have ho : (fun z : ℂ ↦ g z - g c) =o[𝓝[≠] c] fun z : ℂ ↦ (z - c)⁻¹ := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hc0 : Tendsto (fun z : ℂ ↦ (z - c) * g c) (𝓝[≠] c) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds <| by
          have hc : Continuous (fun z : ℂ ↦ (z - c) * g c) :=
            (continuous_id.sub continuous_const).mul continuous_const
          simpa using hc.tendsto c
      have hsub : Tendsto (fun z : ℂ ↦ (z - c) * g z - (z - c) * g c) (𝓝[≠] c) (𝓝 0) := by
        simpa using ht.sub hc0
      refine hsub.congr' (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [div_inv_eq_mul]; ring
    · filter_upwards [self_mem_nhdsWithin] with z hz hinv
      exact absurd (inv_eq_zero.mp hinv) (sub_ne_zero.mpr hz)
  have hins : insert c (U \ insert c T) = U \ T := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_sdiff]; constructor
    · rintro (rfl | ⟨hzU, hz⟩)
      · exact ⟨hcU, hcT⟩
      · exact ⟨hzU, fun h ↦ hz (Or.inr h)⟩
    · rintro ⟨hzU, hzT⟩
      by_cases hzc : z = c
      · exact Or.inl hzc
      · exact Or.inr ⟨hzU, fun h ↦ h.elim hzc hzT⟩
  refine ⟨Function.update g c (limUnder (𝓝[≠] c) g), ?_, fun z hz ↦ Function.update_of_ne hz _ _⟩
  rw [← hins]
  exact Complex.differentiableOn_update_limUnder_insert_of_isLittleO hV hd ho

private def regularizedMellinIntegrand (y : ℝ) (s : ℂ) : ℂ :=
  (y : ℂ) ^ (-s) * dombCompletedLStar s -
    ((-(7 / 24 : ℂ) * riemannZeta 3) * s⁻¹ +
      ((7 / 24 : ℂ) * riemannZeta 3 * (y : ℂ) ^ (2 : ℕ)) * (s + 2)⁻¹)

private lemma regularizedMellinIntegrand_tendsto_mul_zero {y : ℝ} (hy : 0 < y) :
    (Tendsto (fun z : ℂ ↦ (z - 0) * regularizedMellinIntegrand y z) (𝓝[≠] 0) (𝓝 0)) ∧
      (Tendsto (fun z : ℂ ↦ (z - (-1)) * regularizedMellinIntegrand y z) (𝓝[≠] (-1)) (𝓝 0)) ∧
      (Tendsto (fun z : ℂ ↦ (z - (-2)) * regularizedMellinIntegrand y z) (𝓝[≠] (-2)) (𝓝 0)) ∧
      (Tendsto (fun z : ℂ ↦ (z - (-3)) * regularizedMellinIntegrand y z) (𝓝[≠] (-3)) (𝓝 0)) := by
  let r₀ : ℂ := -(7 / 24 : ℂ) * riemannZeta 3
  let r₂ : ℂ := (7 / 24 : ℂ) * riemannZeta 3 * (y : ℂ) ^ (2 : ℕ)
  let Φ : ℂ → ℂ := fun s ↦ (y : ℂ) ^ (-s) * dombCompletedLStar s
  let P : ℂ → ℂ := fun s ↦ r₀ * s⁻¹ + r₂ * (s + 2)⁻¹
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have ht0 : Tendsto (fun z : ℂ ↦ (z - 0) * regularizedMellinIntegrand y z) (𝓝[≠] 0) (𝓝 0) := by
    have hpow : Tendsto (fun z : ℂ ↦ (y : ℂ) ^ (-z)) (𝓝[≠] 0) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        simpa using (continuousAt_id.neg.const_cpow (Or.inl hy0)).tendsto (x := (0 : ℂ))
    have hΦ0 : Tendsto (fun z : ℂ ↦ z * Φ z) (𝓝[≠] 0) (𝓝 r₀) := by
      simpa [Φ, r₀, one_mul, mul_left_comm] using
        hpow.mul tendsto_self_mul_dombCompletedLStar_zero
    have hrem : Tendsto (fun z : ℂ ↦ z * (r₂ * (z + 2)⁻¹)) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        have hc : ContinuousAt (fun z : ℂ ↦ z * (r₂ * (z + 2)⁻¹)) 0 :=
          continuousAt_id.mul (continuousAt_const.mul
            ((continuousAt_id.add continuousAt_const).inv₀ (by norm_num)))
        simpa using hc.tendsto
    have hlim := (hΦ0.sub (tendsto_const_nhds (x := r₀))).sub hrem
    rw [show r₀ - r₀ - 0 = (0 : ℂ) by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
    dsimp only [regularizedMellinIntegrand, Φ, r₀, r₂]
    rw [sub_zero]
    field_simp [hz0]; ring
  have ht1 : Tendsto (fun z : ℂ ↦ (z - (-1)) * regularizedMellinIntegrand y z)
      (𝓝[≠] (-1)) (𝓝 0) := by
    have hpow : Tendsto (fun z : ℂ ↦ (y : ℂ) ^ (-z)) (𝓝[≠] (-1)) (𝓝 ((y : ℂ) ^ (1 : ℂ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        simpa using (continuousAt_id.neg.const_cpow (Or.inl hy0)).tendsto (x := (-1 : ℂ))
    have hΦ1 : Tendsto (fun z : ℂ ↦ (z + 1) * Φ z) (𝓝[≠] (-1)) (𝓝 0) := by
      simpa [Φ, mul_left_comm] using hpow.mul tendsto_add_one_mul_dombCompletedLStar_neg_one
    have hP1 : Tendsto (fun z : ℂ ↦ (z + 1) * P z) (𝓝[≠] (-1)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        have hc : ContinuousAt (fun z : ℂ ↦ (z + 1) * P z) (-1) :=
          (continuousAt_id.add continuousAt_const).mul
            ((continuousAt_const.mul (continuousAt_id.inv₀ (by norm_num))).add
              (continuousAt_const.mul
                ((continuousAt_id.add continuousAt_const).inv₀ (by norm_num))))
        simpa using hc.tendsto
    simpa [regularizedMellinIntegrand, Φ, P, r₀, r₂, sub_neg_eq_add, mul_sub] using hΦ1.sub hP1
  have ht2 : Tendsto (fun z : ℂ ↦ (z - (-2)) * regularizedMellinIntegrand y z)
      (𝓝[≠] (-2)) (𝓝 0) := by
    have hpow : Tendsto (fun z : ℂ ↦ (y : ℂ) ^ (-z)) (𝓝[≠] (-2)) (𝓝 ((y : ℂ) ^ (2 : ℕ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        simpa [Complex.cpow_natCast] using
          (continuousAt_id.neg.const_cpow (Or.inl hy0)).tendsto (x := (-2 : ℂ))
    have hΦ2 : Tendsto (fun z : ℂ ↦ (z + 2) * Φ z) (𝓝[≠] (-2)) (𝓝 r₂) :=
      (tendsto_add_two_mul_dombCompletedLStar_neg_two.mul hpow).congr'
        (Filter.Eventually.of_forall fun z ↦ by dsimp only [Φ]; ring)
    have hrem : Tendsto (fun z : ℂ ↦ (z + 2) * (r₀ * z⁻¹)) (𝓝[≠] (-2)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        have hc : ContinuousAt (fun z : ℂ ↦ (z + 2) * (r₀ * z⁻¹)) (-2) :=
          (continuousAt_id.add continuousAt_const).mul
            (continuousAt_const.mul (continuousAt_id.inv₀ (by norm_num)))
        simpa using hc.tendsto
    have hlim := (hΦ2.sub hrem).sub (tendsto_const_nhds (x := r₂))
    rw [show r₂ - 0 - r₂ = (0 : ℂ) by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz2 : z + 2 ≠ 0 := fun h ↦ Set.mem_compl_singleton_iff.mp hz (by linear_combination h)
    dsimp only [regularizedMellinIntegrand, Φ, r₀, r₂]
    rw [sub_neg_eq_add]
    field_simp [hz2]; ring
  have ht3 : Tendsto (fun z : ℂ ↦ (z - (-3)) * regularizedMellinIntegrand y z)
      (𝓝[≠] (-3)) (𝓝 0) := by
    obtain ⟨L₃, hL₃⟩ := tendsto_dombCompletedLStar_neg_three
    have h0 : Tendsto (fun z : ℂ ↦ z + 3) (𝓝[≠] (-3)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        have hc : Continuous (fun z : ℂ ↦ z + 3) := continuous_id.add continuous_const
        simpa using hc.tendsto (-3)
    have hpow : Tendsto (fun z : ℂ ↦ (y : ℂ) ^ (-z)) (𝓝[≠] (-3)) (𝓝 ((y : ℂ) ^ (3 : ℂ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        simpa using (continuousAt_id.neg.const_cpow (Or.inl hy0)).tendsto (x := (-3 : ℂ))
    have hΦ3 : Tendsto (fun z : ℂ ↦ (z + 3) * Φ z) (𝓝[≠] (-3)) (𝓝 0) := by
      simpa [Φ, mul_assoc, mul_left_comm] using h0.mul (hpow.mul hL₃)
    have hP3 : Tendsto (fun z : ℂ ↦ (z + 3) * P z) (𝓝[≠] (-3)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        have hc : ContinuousAt (fun z : ℂ ↦ (z + 3) * P z) (-3) :=
          (continuousAt_id.add continuousAt_const).mul
            ((continuousAt_const.mul (continuousAt_id.inv₀ (by norm_num))).add
              (continuousAt_const.mul
                ((continuousAt_id.add continuousAt_const).inv₀ (by norm_num))))
        simpa using hc.tendsto
    simpa [regularizedMellinIntegrand, Φ, P, r₀, r₂, sub_neg_eq_add, mul_sub] using hΦ3.sub hP3
  exact ⟨ht0, ht1, ht2, ht3⟩

private lemma exists_holomorphic_regularized_integrand {y : ℝ} (hy : 0 < y) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ {s : ℂ | -4 < s.re} ∧
      ∀ s : ℂ, s ∉ ({-3, -2, -1, 0} : Set ℂ) → Ψ s = regularizedMellinIntegrand y s := by
  let U : Set ℂ := {s : ℂ | -4 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  let S₄ : Set ℂ := {-3, -2, -1, 0}
  have hg₀_diff : DifferentiableOn ℂ (regularizedMellinIntegrand y) (U \ S₄) :=
    fun s ⟨hsU, hsS⟩ ↦ by
      have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ by
        have hsU' : -4 < s.re := hsU
        rw [h] at hsU'
        simp only [Complex.neg_re, Complex.natCast_re] at hsU'
        have hn4 : n < 4 := by exact_mod_cast (by linarith : (n : ℝ) < 4)
        interval_cases n <;> exact hsS (by simp [S₄, h])
      have hs0 : s ≠ 0 := fun h ↦ hsS (by simp [S₄, h])
      have hs2 : s + 2 ≠ 0 := fun h ↦ hsS (by
        have : s = -2 := by linear_combination h
        simp [S₄, this])
      have hdΦ : DifferentiableAt ℂ (fun z : ℂ ↦ (y : ℂ) ^ (-z) * dombCompletedLStar z) s :=
        (differentiableAt_id.neg.const_cpow (Or.inl hy0)).mul
          (analyticAt_dombCompletedLStar hs_nat).differentiableAt
      have hdP : DifferentiableAt ℂ (fun z : ℂ ↦
          (-(7 / 24 : ℂ) * riemannZeta 3) * z⁻¹ +
            ((7 / 24 : ℂ) * riemannZeta 3 * (y : ℂ) ^ (2 : ℕ)) * (z + 2)⁻¹) s :=
        ((differentiableAt_const _).mul (differentiableAt_id.inv hs0)).add
          ((differentiableAt_const _).mul ((differentiableAt_id.add_const 2).inv hs2))
      exact (hdΦ.sub hdP).differentiableWithinAt
  obtain ⟨ht0, ht1, ht2, ht3⟩ := regularizedMellinIntegrand_tendsto_mul_zero hy
  obtain ⟨g₁, hg₁_diff, hg₁_eq⟩ := remove_pole_on_sdiff hU_open
    (by simp : ({-2, -1, 0} : Set ℂ).Finite)
    (by change (-4 : ℝ) < (-3 : ℂ).re; norm_num) (by norm_num) hg₀_diff ht3
  have ht2' : Tendsto (fun z : ℂ ↦ (z - (-2)) * g₁ z) (𝓝[≠] (-2)) (𝓝 0) :=
    ht2.congr' <| by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (-2 : ℂ) ≠ -3))]
        with z hz
      rw [hg₁_eq z hz]
  obtain ⟨g₂, hg₂_diff, hg₂_eq⟩ := remove_pole_on_sdiff hU_open
    (by simp : ({-1, 0} : Set ℂ).Finite)
    (by change (-4 : ℝ) < (-2 : ℂ).re; norm_num) (by norm_num) hg₁_diff ht2'
  have ht1' : Tendsto (fun z : ℂ ↦ (z - (-1)) * g₂ z) (𝓝[≠] (-1)) (𝓝 0) :=
    ht1.congr' <| by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ -2)),
        nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ -3))] with z hz2 hz3
      rw [hg₂_eq z hz2, hg₁_eq z hz3]
  obtain ⟨g₃, hg₃_diff, hg₃_eq⟩ := remove_pole_on_sdiff hU_open
    (by simp : ({0} : Set ℂ).Finite)
    (by change (-4 : ℝ) < (-1 : ℂ).re; norm_num) (by norm_num) hg₂_diff ht1'
  have ht0' : Tendsto (fun z : ℂ ↦ (z - 0) * g₃ z) (𝓝[≠] 0) (𝓝 0) :=
    ht0.congr' <| by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ -1)),
        nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ -2)),
        nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ -3))]
        with z hz1 hz2 hz3
      rw [hg₃_eq z hz1, hg₂_eq z hz2, hg₁_eq z hz3]
  have hg₃_diff' : DifferentiableOn ℂ g₃ (U \ insert (0 : ℂ) ∅) := by
    simpa using hg₃_diff
  obtain ⟨g₄, hg₄_diff, hg₄_eq⟩ := remove_pole_on_sdiff hU_open Set.finite_empty
    (by change (-4 : ℝ) < (0 : ℂ).re; norm_num) (Set.notMem_empty 0) hg₃_diff' ht0'
  rw [Set.sdiff_empty] at hg₄_diff
  refine ⟨g₄, hg₄_diff, fun s hs ↦ ?_⟩
  have hs3 : s ≠ -3 := fun h ↦ hs (by simp [h])
  have hs2 : s ≠ -2 := fun h ↦ hs (by simp [h])
  have hs1 : s ≠ -1 := fun h ↦ hs (by simp [h])
  have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
  rw [hg₄_eq s hs0, hg₃_eq s hs1, hg₂_eq s hs2, hg₁_eq s hs3]

private lemma vertical_inv_integral_eq_arctan {u : ℝ} (hu : u ≠ 0) (T : ℝ) :
    I * (∫ t : ℝ in (-T)..T, ((u : ℂ) + (t : ℂ) * I)⁻¹) =
      ((2 * Real.arctan (T / u) : ℝ) : ℂ) * I := by
  have hcongr : ∀ t : ℝ, I * ((u : ℂ) + (t : ℂ) * I)⁻¹ =
      ((t / (u ^ 2 + t ^ 2) : ℝ) : ℂ) + ((u / (u ^ 2 + t ^ 2) : ℝ) : ℂ) * I := fun t ↦ by
    have hpos : (0 : ℝ) < u ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu)
      (sq_nonneg t)
    have hden_ne : (u : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦
      hu (by simpa using congr_arg Complex.re h)
    have hpos_c : (u : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
    rw [← div_eq_mul_inv, div_eq_iff hden_ne]
    push_cast
    field_simp [hpos_c]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ ((t / (u ^ 2 + t ^ 2) : ℝ) : ℂ)) volume (-T) T :=
    Continuous.intervalIntegrable (by
      refine Continuous.comp Complex.continuous_ofReal
        (continuous_id.div (by fun_prop) fun t ↦ ?_)
      exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg t)).ne') (-T) T
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ ((u / (u ^ 2 + t ^ 2) : ℝ) : ℂ) * I)
      volume (-T) T :=
    Continuous.intervalIntegrable (by
      refine (Continuous.comp Complex.continuous_ofReal
        (continuous_const.div (by fun_prop) fun t ↦ ?_)).mul continuous_const
      exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg t)).ne') (-T) T
  have hodd : ∫ t : ℝ in (-T)..T, t / (u ^ 2 + t ^ 2) = 0 := by
    have hd : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (u ^ 2 + x ^ 2))
          (t / (u ^ 2 + t ^ 2)) t := fun t _ ↦ by
      have hpos : 0 < u ^ 2 + t ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg t)
      have hquad : HasDerivAt (fun x : ℝ ↦ u ^ 2 + x ^ 2) (2 * t) t := by
        simpa using ((hasDerivAt_id t).fun_pow 2).const_add (u ^ 2)
      exact ((hquad.log hpos.ne').const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp [hpos.ne'])
    have hci : IntervalIntegrable (fun t : ℝ ↦ t / (u ^ 2 + t ^ 2)) volume (-T) T :=
      Continuous.intervalIntegrable (continuous_id.div (by fun_prop) fun t ↦
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg t)).ne') (-T) T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
    simp
  have heven : ∫ t : ℝ in (-T)..T, u / (u ^ 2 + t ^ 2) = 2 * Real.arctan (T / u) := by
    have hd : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt (fun x : ℝ ↦ Real.arctan (x / u)) (u / (u ^ 2 + t ^ 2)) t := fun t _ ↦ by
      have hpos : 0 < u ^ 2 + t ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg t)
      have hlin : HasDerivAt (fun x : ℝ ↦ x / u) (1 / u) t := by
        simpa using (hasDerivAt_id t).div_const u
      exact hlin.arctan.congr_deriv (by field_simp [hu, hpos.ne'])
    have hci : IntervalIntegrable (fun t : ℝ ↦ u / (u ^ 2 + t ^ 2)) volume (-T) T :=
      Continuous.intervalIntegrable (continuous_const.div (by fun_prop) fun t ↦
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg t)).ne') (-T) T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci, neg_div, Real.arctan_neg]
    ring
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hodd, heven]
  simp

private lemma tendsto_rect_inv_pole {a b p : ℝ} (hap : a < p) (hpb : p < b) :
    Tendsto (fun T : ℝ ↦
      (∫ x : ℝ in a..b, ((x : ℂ) + ((-T : ℝ) : ℂ) * I - (p : ℂ))⁻¹) -
        (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℂ) * I - (p : ℂ))⁻¹) +
        I * (∫ t : ℝ in (-T)..T, ((b : ℂ) + (t : ℂ) * I - (p : ℂ))⁻¹) -
        I * (∫ t : ℝ in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (p : ℂ))⁻¹))
      atTop (𝓝 (2 * (Real.pi : ℂ) * I)) := by
  have h_horiz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦ ∫ x : ℝ in a..b, ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (p : ℂ))⁻¹)
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    have hlim : Tendsto (fun T : ℝ ↦ T⁻¹ * |b - a|) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const |b - a|
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
    have him : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (p : ℂ)‖ := by
      have h := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (p : ℂ))
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_add, sub_zero, abs_mul, hsgn, one_mul,
        abs_of_pos (lt_of_lt_of_le zero_lt_one hT)] at h
      exact h
    rw [norm_inv]
    exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hT) him
  have hbot : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in a..b, ((x : ℂ) + ((-T : ℝ) : ℂ) * I - (p : ℂ))⁻¹)
      atTop (𝓝 0) :=
    (h_horiz (-1) (by norm_num)).congr fun T ↦
      intervalIntegral.integral_congr fun x _ ↦ by congr 3; ring
  have htop : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in a..b, ((x : ℂ) + (T : ℂ) * I - (p : ℂ))⁻¹)
      atTop (𝓝 0) :=
    (h_horiz 1 (by norm_num)).congr fun T ↦
      intervalIntegral.integral_congr fun x _ ↦ by congr 3; ring
  have hub : 0 < b - p := sub_pos.mpr hpb
  have hua : 0 < p - a := sub_pos.mpr hap
  have harc_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hright : Tendsto (fun T : ℝ ↦ I * ∫ t : ℝ in (-T)..T, ((b : ℂ) + (t : ℂ) * I - (p : ℂ))⁻¹)
      atTop (𝓝 ((Real.pi : ℂ) * I)) := by
    have heq : (fun T : ℝ ↦ I * ∫ t : ℝ in (-T)..T, ((b : ℂ) + (t : ℂ) * I - (p : ℂ))⁻¹) =
        fun T : ℝ ↦ ((2 * Real.arctan (T / (b - p)) : ℝ) : ℂ) * I := by
      ext T
      have hsub : ∀ t : ℝ, (b : ℂ) + (t : ℂ) * I - (p : ℂ) =
          ((b - p : ℝ) : ℂ) + (t : ℂ) * I := fun t ↦ by push_cast; ring
      simp_rw [hsub]
      exact vertical_inv_integral_eq_arctan hub.ne' T
    rw [heq]
    have harc : Tendsto (fun T : ℝ ↦ 2 * Real.arctan (T / (b - p))) atTop (𝓝 Real.pi) := by
      have h1 := (harc_top.comp (tendsto_id.atTop_div_const hub)).const_mul 2
      rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h1
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp harc).mul_const I
  have hleft : Tendsto (fun T : ℝ ↦ I * ∫ t : ℝ in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (p : ℂ))⁻¹)
      atTop (𝓝 (-((Real.pi : ℂ) * I))) := by
    have heq : (fun T : ℝ ↦ I * ∫ t : ℝ in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (p : ℂ))⁻¹) =
        fun T : ℝ ↦ ((-2 * Real.arctan (T / (p - a)) : ℝ) : ℂ) * I := by
      ext T
      have hsub : ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I - (p : ℂ) =
          ((a - p : ℝ) : ℂ) + (t : ℂ) * I := fun t ↦ by push_cast; ring
      simp_rw [hsub]
      rw [vertical_inv_integral_eq_arctan (sub_ne_zero.mpr hap.ne) T,
        show T / (a - p) = -(T / (p - a)) by rw [← div_neg, neg_sub], Real.arctan_neg]
      push_cast; ring
    rw [heq]
    have harc : Tendsto (fun T : ℝ ↦ -2 * Real.arctan (T / (p - a))) atTop (𝓝 (-Real.pi)) := by
      have h1 := (harc_top.comp (tendsto_id.atTop_div_const hua)).const_mul (-2)
      rwa [show (-2 : ℝ) * (Real.pi / 2) = -Real.pi by ring] at h1
    have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp harc).mul_const I
    rwa [Complex.ofReal_neg, neg_mul] at hc
  have htot := ((hbot.sub htop).add hright).sub hleft
  rwa [show (0 : ℂ) - 0 + (Real.pi : ℂ) * I - -((Real.pi : ℂ) * I) =
    2 * (Real.pi : ℂ) * I by ring] at htot

private def rectBoundaryIntegral (a b : ℝ) (K : ℂ → ℂ) (T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, K ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
    (∫ x : ℝ in a..b, K ((x : ℂ) + (T : ℂ) * I)) +
    I * (∫ t : ℝ in (-T)..T, K ((b : ℂ) + (t : ℂ) * I)) -
    I * (∫ t : ℝ in (-T)..T, K ((a : ℂ) + (t : ℂ) * I))

private lemma rectBoundaryIntegral_dombCompletedLStar_eq {y : ℝ} (hy : 0 < y) :
    ∀ᶠ T : ℝ in atTop,
      rectBoundaryIntegral (-7 / 2) (3 / 2)
        (fun s ↦ (y : ℂ) ^ (-s) * dombCompletedLStar s) T =
      (-(7 / 24 : ℂ) * riemannZeta 3) *
        rectBoundaryIntegral (-7 / 2) (3 / 2) (fun s ↦ (s - ((0 : ℝ) : ℂ))⁻¹) T +
      ((7 / 24 : ℂ) * riemannZeta 3 * (y : ℂ) ^ (2 : ℕ)) *
        rectBoundaryIntegral (-7 / 2) (3 / 2) (fun s ↦ (s - ((-2 : ℝ) : ℂ))⁻¹) T := by
  set a : ℝ := -7 / 2
  set b : ℝ := 3 / 2
  have hab : a ≤ b := by norm_num [a, b]
  set r₀ : ℂ := -(7 / 24 : ℂ) * riemannZeta 3
  set r₂ : ℂ := (7 / 24 : ℂ) * riemannZeta 3 * (y : ℂ) ^ (2 : ℕ)
  let Φ : ℂ → ℂ := fun s ↦ (y : ℂ) ^ (-s) * dombCompletedLStar s
  let pole : ℝ → ℂ → ℂ := fun p s ↦ (s - (p : ℂ))⁻¹
  obtain ⟨Ψ, hΨ_diff, hΨ_eq₀⟩ := exists_holomorphic_regularized_integrand hy
  have hΨ_eq : ∀ s : ℂ, s ∉ ({-3, -2, -1, 0} : Set ℂ) →
      Ψ s = Φ s - r₀ * pole 0 s - r₂ * pole (-2) s := fun s hs ↦ by
    rw [hΨ_eq₀ s hs]
    dsimp only [regularizedMellinIntegrand, Φ, r₀, r₂, pole]
    push_cast
    simp only [sub_zero, sub_neg_eq_add]
    ring
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hb_nat : ∀ n : ℕ, b ≠ -(n : ℝ) := fun n h ↦ by
    dsimp only [b] at h; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha_nat : ∀ n : ℕ, a ≠ -(n : ℝ) := fun n h ↦ by
    dsimp only [a] at h
    have : (2 : ℝ) * n = 7 := by linarith
    have hz_eq : (2 : ℤ) * n = 7 := by exact_mod_cast this
    omega
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  let z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * I
  let w : ℂ := (b : ℂ) + (T : ℂ) * I
  have hz_re : z.re = a := by simp [z]
  have hw_re : w.re = b := by simp [w]
  have hz_im : z.im = -T := by simp [z]
  have hw_im : w.im = T := by simp [w]
  have hsub_U : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {s : ℂ | -4 < s.re} := by
    intro s hs
    have hre : s.re ∈ Set.uIcc a b := by simpa [hz_re, hw_re] using hs.1
    rw [Set.uIcc_of_le hab] at hre
    change -4 < s.re
    dsimp only [a] at hre
    linarith [hre.1]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Ψ z w
    (hΨ_diff.mono hsub_U)
  simp only [hz_re, hw_re, hz_im, hw_im, smul_eq_mul] at hcauchy
  have hnot_im : ∀ x : ℝ, ∀ v : ℝ, 1 ≤ |v| →
      (x : ℂ) + (v : ℂ) * I ∉ ({-3, -2, -1, 0} : Set ℂ) := by
    intro x v hv hmem
    have him : ((x : ℂ) + (v : ℂ) * I).im = v := by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have him0 : ((x : ℂ) + (v : ℂ) * I).im = 0 := by
      rcases hmem with h | h | h | h <;> simp [h]
    have : v = 0 := him.symm.trans him0
    simp [this] at hv
    linarith
  have hnot_re : ∀ r : ℝ, (∀ n : ℕ, r ≠ -(n : ℝ)) → ∀ t : ℝ,
      (r : ℂ) + (t : ℂ) * I ∉ ({-3, -2, -1, 0} : Set ℂ) := by
    intro r hr t hmem
    have hre : ((r : ℂ) + (t : ℂ) * I).re = r := by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h
    · exact hr 3 (by
        have := congr_arg Complex.re h; rw [hre] at this; norm_num at this ⊢; exact this)
    · exact hr 2 (by
        have := congr_arg Complex.re h; rw [hre] at this; norm_num at this ⊢; exact this)
    · exact hr 1 (by
        have := congr_arg Complex.re h; rw [hre] at this; norm_num at this ⊢; exact this)
    · exact hr 0 (by
        have := congr_arg Complex.re h; rw [hre] at this; norm_num at this ⊢; exact this)
  have hcont_horiz : ∀ v : ℝ, v ≠ 0 → ∀ K : ℂ → ℂ,
      (∀ s : ℂ, s.im ≠ 0 → ContinuousAt K s) →
      IntervalIntegrable (fun x : ℝ ↦ K ((x : ℂ) + (v : ℂ) * I)) volume a b := by
    intro v hv K hK
    refine Continuous.intervalIntegrable (continuous_iff_continuousAt.mpr fun x ↦ ?_) a b
    exact (hK _ (by simp [hv])).comp (by fun_prop)
  have hcont_vert : ∀ r : ℝ, (∀ n : ℕ, r ≠ -(n : ℝ)) → ∀ K : ℂ → ℂ,
      (∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) → ContinuousAt K s) →
      IntervalIntegrable (fun t : ℝ ↦ K ((r : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    intro r hr K hK
    refine Continuous.intervalIntegrable (continuous_iff_continuousAt.mpr fun t ↦ ?_) (-T) T
    refine (hK _ fun n h ↦ ?_).comp (by fun_prop)
    have him : t = 0 := by simpa using congr_arg Complex.im h
    have hre : r = -(n : ℝ) := by simpa [him] using congr_arg Complex.re h
    exact hr n hre
  have hΦ_im : ∀ s : ℂ, s.im ≠ 0 → ContinuousAt Φ s := fun s hs ↦
    (continuousAt_id.neg.const_cpow (Or.inl hy0)).mul
      (analyticAt_dombCompletedLStar fun n h ↦ hs (by simp [h])).continuousAt
  have hΦ_nat : ∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) → ContinuousAt Φ s := fun s hs ↦
    (continuousAt_id.neg.const_cpow (Or.inl hy0)).mul
      (analyticAt_dombCompletedLStar hs).continuousAt
  have hpole_im : ∀ (p : ℝ) (s : ℂ), s.im ≠ 0 → ContinuousAt (pole p) s := fun p s hs ↦
    (continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr fun h ↦ hs (by change s = (p : ℂ) at h; rw [h]; simp))
  have hpole_nat : ∀ (n₀ : ℕ) (s : ℂ), (∀ n : ℕ, s ≠ -(n : ℂ)) →
      ContinuousAt (pole (-(n₀ : ℝ))) s := fun n₀ s hs ↦
    (continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr fun h ↦ hs n₀ (by push_cast at h; exact h))
  have hp0_nat : ∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) → ContinuousAt (pole 0) s := fun s hs ↦ by
    simpa [pole] using hpole_nat 0 s hs
  have hp2_nat : ∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) → ContinuousAt (pole (-2)) s := fun s hs ↦ by
    simpa [pole] using hpole_nat 2 s hs
  have hedge_horiz : ∀ v : ℝ, 1 ≤ |v| →
      (∫ x : ℝ in a..b, Ψ ((x : ℂ) + (v : ℂ) * I)) =
        (∫ x : ℝ in a..b, Φ ((x : ℂ) + (v : ℂ) * I)) -
          r₀ * (∫ x : ℝ in a..b, pole 0 ((x : ℂ) + (v : ℂ) * I)) -
          r₂ * (∫ x : ℝ in a..b, pole (-2) ((x : ℂ) + (v : ℂ) * I)) := by
    intro v hv
    have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv; linarith
    have h1 : ∀ x : ℝ, Ψ ((x : ℂ) + (v : ℂ) * I) =
        Φ ((x : ℂ) + (v : ℂ) * I) - r₀ * pole 0 ((x : ℂ) + (v : ℂ) * I) -
          r₂ * pole (-2) ((x : ℂ) + (v : ℂ) * I) := fun x ↦ hΨ_eq _ (hnot_im x v hv)
    simp_rw [h1]
    have hiΦ := hcont_horiz v hv0 Φ hΦ_im
    have hi0 := (hcont_horiz v hv0 (pole 0) (hpole_im 0)).const_mul r₀
    have hi2 := (hcont_horiz v hv0 (pole (-2)) (hpole_im (-2))).const_mul r₂
    rw [intervalIntegral.integral_sub (hiΦ.sub hi0) hi2, intervalIntegral.integral_sub hiΦ hi0,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hedge_vert : ∀ r : ℝ, (∀ n : ℕ, r ≠ -(n : ℝ)) →
      (∫ t : ℝ in (-T)..T, Ψ ((r : ℂ) + (t : ℂ) * I)) =
        (∫ t : ℝ in (-T)..T, Φ ((r : ℂ) + (t : ℂ) * I)) -
          r₀ * (∫ t : ℝ in (-T)..T, pole 0 ((r : ℂ) + (t : ℂ) * I)) -
          r₂ * (∫ t : ℝ in (-T)..T, pole (-2) ((r : ℂ) + (t : ℂ) * I)) := by
    intro r hr
    have h1 : ∀ t : ℝ, Ψ ((r : ℂ) + (t : ℂ) * I) =
        Φ ((r : ℂ) + (t : ℂ) * I) - r₀ * pole 0 ((r : ℂ) + (t : ℂ) * I) -
          r₂ * pole (-2) ((r : ℂ) + (t : ℂ) * I) := fun t ↦ hΨ_eq _ (hnot_re r hr t)
    simp_rw [h1]
    have hiΦ := hcont_vert r hr Φ hΦ_nat
    have hi0 := (hcont_vert r hr (pole 0) hp0_nat).const_mul r₀
    have hi2 := (hcont_vert r hr (pole (-2)) hp2_nat).const_mul r₂
    rw [intervalIntegral.integral_sub (hiΦ.sub hi0) hi2, intervalIntegral.integral_sub hiΦ hi0,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have habs_neg : 1 ≤ |-T| := by
    rw [abs_neg, abs_of_pos (lt_of_lt_of_le zero_lt_one hT)]; exact hT
  have habs_pos : 1 ≤ |T| := by
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hT)]; exact hT
  rw [hedge_horiz (-T) habs_neg, hedge_horiz T habs_pos, hedge_vert b hb_nat,
    hedge_vert a ha_nat] at hcauchy
  dsimp only [rectBoundaryIntegral, Φ, pole]
  linear_combination hcauchy

private lemma mellinInv_shift_dombCompletedLStar {y : ℝ} (hy : 0 < y) :
    mellinInv (3 / 2) dombCompletedLStar y - mellinInv (-7 / 2) dombCompletedLStar y =
      -(7 / 24 : ℂ) * riemannZeta 3 + (7 / 24 : ℂ) * riemannZeta 3 * (y : ℂ) ^ (2 : ℕ) := by
  set a : ℝ := -7 / 2
  set b : ℝ := 3 / 2
  have hab : a ≤ b := by norm_num [a, b]
  set r₀ : ℂ := -(7 / 24 : ℂ) * riemannZeta 3
  set r₂ : ℂ := (7 / 24 : ℂ) * riemannZeta 3 * (y : ℂ) ^ (2 : ℕ)
  let Φ : ℂ → ℂ := fun s ↦ (y : ℂ) ^ (-s) * dombCompletedLStar s
  let pole : ℝ → ℂ → ℂ := fun p s ↦ (s - (p : ℂ))⁻¹
  have hb_nat : ∀ n : ℕ, b ≠ -(n : ℝ) := fun n h ↦ by
    dsimp only [b] at h; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha_nat : ∀ n : ℕ, a ≠ -(n : ℝ) := fun n h ↦ by
    dsimp only [a] at h
    have : (2 : ℝ) * n = 7 := by linarith
    have hz_eq : (2 : ℤ) * n = 7 := by exact_mod_cast this
    omega
  have hΦ_bot : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in a..b, Φ ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    have hneg_cob : Tendsto (fun T : ℝ ↦ -T) atTop (Bornology.cobounded ℝ) :=
      tendsto_norm_atTop_iff_cobounded.mp
        (by simpa only [norm_neg] using tendsto_norm_atTop_atTop)
    exact ((tendsto_integral_dombCompletedLStar_horiz hab hy).comp hneg_cob).congr fun T ↦
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hΦ_top : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in a..b, Φ ((x : ℂ) + (T : ℂ) * I))
      atTop (𝓝 0) := by
    have hpos_cob : Tendsto (fun T : ℝ ↦ T) atTop (Bornology.cobounded ℝ) :=
      tendsto_norm_atTop_iff_cobounded.mp tendsto_norm_atTop_atTop
    exact ((tendsto_integral_dombCompletedLStar_horiz hab hy).comp hpos_cob).congr fun T ↦
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hΦ_vert : ∀ (r : ℝ), (∀ n : ℕ, r ≠ -(n : ℝ)) →
      Tendsto (fun T : ℝ ↦ I * ∫ t : ℝ in (-T)..T, Φ ((r : ℂ) + (t : ℂ) * I)) atTop
        (𝓝 (2 * (Real.pi : ℂ) * I * mellinInv r dombCompletedLStar y)) := fun r hr ↦ by
    have hint := MeasureTheory.intervalIntegral_tendsto_integral
      (verticalIntegrable_cpow_neg_mul_dombCompletedLStar hr hy)
      tendsto_neg_atTop_atBot tendsto_id
    have hval : I * (∫ t : ℝ, Φ ((r : ℂ) + (t : ℂ) * I)) =
        2 * (Real.pi : ℂ) * I * mellinInv r dombCompletedLStar y := by
      rw [mellinInv, Complex.real_smul]
      dsimp only [Φ, smul_eq_mul]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [← hval]
    exact hint.const_mul I
  have hlhs : Tendsto (rectBoundaryIntegral a b Φ) atTop
      (𝓝 (2 * (Real.pi : ℂ) * I *
        (mellinInv b dombCompletedLStar y - mellinInv a dombCompletedLStar y))) := by
    have htot := ((hΦ_bot.sub hΦ_top).add (hΦ_vert b hb_nat)).sub (hΦ_vert a ha_nat)
    rwa [show (0 : ℂ) - 0 + 2 * (Real.pi : ℂ) * I * mellinInv b dombCompletedLStar y -
      2 * (Real.pi : ℂ) * I * mellinInv a dombCompletedLStar y =
      2 * (Real.pi : ℂ) * I *
        (mellinInv b dombCompletedLStar y - mellinInv a dombCompletedLStar y) by ring] at htot
  have hrhs : Tendsto
      (fun T : ℝ ↦
        r₀ * rectBoundaryIntegral a b (pole 0) T +
          r₂ * rectBoundaryIntegral a b (pole (-2)) T) atTop
      (𝓝 (2 * (Real.pi : ℂ) * I * (r₀ + r₂))) := by
    have hp0 := (tendsto_rect_inv_pole (a := a) (b := b) (p := 0)
      (by norm_num [a]) (by norm_num [b])).const_mul r₀
    have hp2 := (tendsto_rect_inv_pole (a := a) (b := b) (p := -2)
      (by norm_num [a]) (by norm_num [b])).const_mul r₂
    have htot := hp0.add hp2
    rwa [show r₀ * (2 * (Real.pi : ℂ) * I) + r₂ * (2 * (Real.pi : ℂ) * I) =
      2 * (Real.pi : ℂ) * I * (r₀ + r₂) by ring] at htot
  have heq := tendsto_nhds_unique
    (hlhs.congr' (rectBoundaryIntegral_dombCompletedLStar_eq hy)) hrhs
  have hc0 : 2 * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact mul_left_cancel₀ hc0 heq

private lemma mellinInv_neg_seven_half_eq {y : ℝ} (hy : 0 < y) :
    mellinInv (-7 / 2) dombCompletedLStar y =
      -(y : ℂ) ^ 2 * dombGeodesicEichler (1 / y) := by
  have hy_inv : 0 < 1 / y := one_div_pos.mpr hy
  rw [dombGeodesicEichler_eq_neg_mellinInv (by norm_num : (1 : ℝ) < 3 / 2) hy_inv, neg_mul_neg]
  simp only [mellinInv, Complex.real_smul]
  rw [← MeasureTheory.integral_neg_eq_self]
  have hcongr : ∀ t : ℝ,
      (y : ℂ) ^ (-(((-7 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) •
        dombCompletedLStar (((-7 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) =
      (y : ℂ) ^ 2 * ((((1 / y : ℝ) : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I))) •
        dombCompletedLStar (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := fun t ↦ by
    simp only [smul_eq_mul]
    set u : ℂ := ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I
    have hu_int : ∀ m : ℤ, u ≠ m := fun m h ↦ by
      have hre : (3 / 2 : ℝ) = m := by simpa [u] using congr_arg Complex.re h
      have : (2 : ℝ) * m = 3 := by linarith
      have hz : (2 : ℤ) * m = 3 := by exact_mod_cast this
      omega
    have harg : ((-7 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = -u - 2 := by
      dsimp only [u]; push_cast; ring
    rw [harg, (dombCompletedLStar_funcEq hu_int).symm, show -(-u - 2) = 2 + u by ring]
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hy10 : ((1 / y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_inv.ne'
    have hpow_inv : (y : ℂ) ^ u = ((1 / y : ℝ) : ℂ) ^ (-u) := by
      rw [Complex.cpow_def_of_ne_zero hy0, Complex.cpow_def_of_ne_zero hy10,
        ← Complex.ofReal_log hy.le, ← Complex.ofReal_log hy_inv.le, one_div, Real.log_inv]
      push_cast; congr 1; ring
    rw [Complex.cpow_add _ _ hy0, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast, hpow_inv, mul_assoc]
  simp_rw [hcongr]
  rw [MeasureTheory.integral_const_mul]
  ring

/-- Geodesic functional equation $F(y) - y^2 F(1 / y) = \frac{7}{24}\zeta(3)(1 - y^2)$ for
$y > 0$. -/
theorem dombGeodesicEichler_functional_eq {y : ℝ} (hy : 0 < y) :
    dombGeodesicEichler y - (y : ℂ) ^ 2 * dombGeodesicEichler (1 / y) =
      (7 / 24 : ℂ) * riemannZeta 3 * (1 - (y : ℂ) ^ 2) := by
  have hshift := mellinInv_shift_dombCompletedLStar hy
  have h1 := dombGeodesicEichler_eq_neg_mellinInv (by norm_num : (1 : ℝ) < 3 / 2) hy
  rw [mellinInv_neg_seven_half_eq hy] at hshift
  linear_combination h1 - hshift

end ContourShift

/-! ### 5. Atkin–Lehner Transformation Law and Fixed-Point Derivative Relation -/

section AtkinLehnerAndDerivative

/-- Weight-$-2$ Atkin–Lehner transformation law for the Eichler integral:
$(E \mid_{-2} W)(\tau) + E(\tau) = \frac{7}{6}\zeta(3)(3\tau^2 - 3\tau + 1)$ for every
$\tau \in \mathbb{H}$. -/
theorem dombEichler_atkinLehner (τ : ℍ) :
    dombSlash (-2) dombW dombEichler τ + dombEichler τ =
      (7 / 6 : ℂ) * riemannZeta 3 * (3 * (τ : ℂ) ^ 2 - 3 * (τ : ℂ) + 1) := by
  obtain ⟨c₀, c₁, c₂, hquad_H⟩ := exists_quadratic_dombPeriodPoly
  have hgeod : ∀ (y : ℝ) (hy : 0 < y),
      dombPeriodPoly (dombGeodesic y hy) =
        (7 / 6 : ℂ) * riemannZeta 3 *
          (3 * (dombGeodesic y hy : ℂ) ^ 2 - 3 * (dombGeodesic y hy : ℂ) + 1) := by
    intro y hy
    rw [dombPeriodPoly_dombGeodesic hy, dombGeodesicEichler_functional_eq hy,
      quad_dombGeodesic y hy]
    ring
  set d₀ : ℂ := c₀ - (7 / 6 : ℂ) * riemannZeta 3
  set d₁ : ℂ := c₁ + (7 / 2 : ℂ) * riemannZeta 3
  set d₂ : ℂ := c₂ - (7 / 2 : ℂ) * riemannZeta 3
  let α : ℂ := Complex.I / ((2 * Real.sqrt 3 : ℝ) : ℂ)
  have hα_ne : α ≠ 0 := div_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (by positivity))
  have hvan : ∀ (y : ℝ) (hy : 0 < y),
      d₀ + d₁ * (1 / 2 + (y : ℂ) * α) + d₂ * (1 / 2 + (y : ℂ) * α) ^ 2 = 0 := by
    intro y hy
    have h1 := hquad_H (dombGeodesic y hy)
    have h2 := hgeod y hy
    have hcoe : (dombGeodesic y hy : ℂ) = 1 / 2 + (y : ℂ) * α := by
      rw [coe_dombGeodesic]; dsimp only [α]; ring
    rw [h1, hcoe] at h2
    dsimp only [d₀, d₁, d₂]
    linear_combination h2
  have hv1 := hvan 1 (by norm_num)
  have hv2 := hvan 2 (by norm_num)
  have hv3 := hvan 3 (by norm_num)
  push_cast at hv1 hv2 hv3
  have hd₂ : d₂ = 0 := by
    have hdiff2 : 2 * α ^ 2 * d₂ = 0 := by linear_combination hv3 - 2 * hv2 + hv1
    exact (mul_eq_zero.mp hdiff2).resolve_left
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hα_ne))
  rw [hd₂] at hv1 hv2
  have hd₁ : d₁ = 0 := by
    have hdiff1 : α * d₁ = 0 := by linear_combination hv2 - hv1
    exact (mul_eq_zero.mp hdiff1).resolve_left hα_ne
  rw [hd₁] at hv1
  have hd₀ : d₀ = 0 := by linear_combination hv1
  rw [← dombPeriodPoly_apply, hquad_H τ]
  dsimp only [d₀, d₁, d₂] at hd₀ hd₁ hd₂
  linear_combination hd₀ + (τ : ℂ) * hd₁ + (τ : ℂ) ^ 2 * hd₂

/-- Weight-$-2$ Atkin–Lehner transformation law for `dombEichler` in terms of `dombGLFunction 3`:
$(E \mid_{-2} W)(\tau) + E(\tau) = -4 L(g, 3)(3\tau^2 - 3\tau + 1)$. -/
theorem dombEichler_atkinLehner_eq_dombGLFunction (τ : ℍ) :
    dombSlash (-2) dombW dombEichler τ + dombEichler τ =
      -4 * dombGLFunction 3 * (3 * (τ : ℂ) ^ 2 - 3 * (τ : ℂ) + 1) := by
  rw [dombEichler_atkinLehner τ, dombGLFunction_three]
  ring

/-- Fixed-point derivative relation
$E(\tau_*) + \frac{E'(\tau_*)}{2i\sqrt{3}} = \frac{7}{24}\zeta(3)$ obtained by differentiating
the Atkin–Lehner law at $\tau_*$. -/
theorem dombEichler_dombTauStar_add_deriv :
    dombEichler dombTauStar +
      deriv (dombEichler ∘ ofComplex) (dombTauStar : ℂ) / (2 * Complex.I * Real.sqrt 3) =
      (7 / 24 : ℂ) * riemannZeta 3 := by
  have hev : (fun w : ℂ ↦ ((6 * w - 3) ^ 2 / 3) *
        (dombEichler ∘ ofComplex) ↑(dombW • ofComplex w) + (dombEichler ∘ ofComplex) w)
      =ᶠ[𝓝 (dombTauStar : ℂ)]
      fun w : ℂ ↦ (7 / 6 : ℂ) * riemannZeta 3 * (3 * w ^ 2 - 3 * w + 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds dombTauStar.im_pos] with w hw
    have hlaw := dombEichler_atkinLehner ⟨w, hw⟩
    rw [dombSlash_neg_two_apply, dombW_det, denom_dombW] at hlaw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply]
    push_cast at hlaw
    linear_combination hlaw
  have hE_at : HasDerivAt (dombEichler ∘ ofComplex)
      (deriv (dombEichler ∘ ofComplex) (dombTauStar : ℂ)) (dombTauStar : ℂ) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (dombEichler_mdifferentiable dombTauStar)).hasDerivAt
  have hE_at' : HasDerivAt (dombEichler ∘ ofComplex)
      (deriv (dombEichler ∘ ofComplex) (dombTauStar : ℂ))
      ↑(dombW • ofComplex (dombTauStar : ℂ)) :=
    by simpa [ofComplex_apply, dombW_smul_dombTauStar] using hE_at
  have hE_W : HasDerivAt (fun w : ℂ ↦ (dombEichler ∘ ofComplex) ↑(dombW • ofComplex w))
      (-deriv (dombEichler ∘ ofComplex) (dombTauStar : ℂ)) (dombTauStar : ℂ) :=
    (hE_at'.comp (dombTauStar : ℂ)
      hasStrictDerivAt_dombW_smul_dombTauStar.hasDerivAt).congr_deriv (by ring)
  have hpoly : HasDerivAt (fun w : ℂ ↦ (6 * w - 3) ^ 2 / 3)
      (4 * (6 * (dombTauStar : ℂ) - 3)) (dombTauStar : ℂ) := by
    have hlin : HasDerivAt (fun w : ℂ ↦ 6 * w - 3) 6 (dombTauStar : ℂ) := by
      simpa using ((hasDerivAt_id (dombTauStar : ℂ)).const_mul 6).sub_const 3
    exact ((hlin.fun_pow 2).div_const 3).congr_deriv (by ring)
  have hsqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hval : (6 * (dombTauStar : ℂ) - 3) ^ 2 / 3 = -1 := by
    rw [six_mul_dombTauStar_sub_three]
    have hsq : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
      calc (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 =
            Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 := by ring
        _ = -3 := by rw [Complex.I_sq, hsqrt3_sq]; ring
    rw [hsq]; norm_num
  have hlhs := (hpoly.fun_mul hE_W).fun_add hE_at
  have hrhs : HasDerivAt (fun w : ℂ ↦ (7 / 6 : ℂ) * riemannZeta 3 * (3 * w ^ 2 - 3 * w + 1))
      ((7 / 6 : ℂ) * riemannZeta 3 * (6 * (dombTauStar : ℂ) - 3)) (dombTauStar : ℂ) := by
    have hq : HasDerivAt (fun w : ℂ ↦ 3 * w ^ 2 - 3 * w + 1)
        (6 * (dombTauStar : ℂ) - 3) (dombTauStar : ℂ) := by
      have h1 := ((hasDerivAt_id (dombTauStar : ℂ)).fun_pow 2).const_mul 3
      have h2 := (hasDerivAt_id (dombTauStar : ℂ)).const_mul 3
      exact ((h1.fun_sub h2).add_const 1).congr_deriv (by simp; ring)
    exact hq.const_mul ((7 / 6 : ℂ) * riemannZeta 3)
  have hderiv_eq : 4 * (6 * (dombTauStar : ℂ) - 3) * dombEichler dombTauStar +
      2 * deriv (dombEichler ∘ ofComplex) (dombTauStar : ℂ) =
      (7 / 6 : ℂ) * riemannZeta 3 * (6 * (dombTauStar : ℂ) - 3) := by
    have h := hlhs.deriv.symm.trans (hev.deriv_eq.trans hrhs.deriv)
    simp only [Function.comp_apply, ofComplex_apply, dombW_smul_dombTauStar, hval] at h
    linear_combination h
  rw [six_mul_dombTauStar_sub_three] at hderiv_eq
  have hne : 2 * Complex.I * (Real.sqrt 3 : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [add_div' _ _ _ hne, div_eq_iff hne]
  calc dombEichler dombTauStar * (2 * Complex.I * (Real.sqrt 3 : ℂ)) +
        deriv (dombEichler ∘ ofComplex) (dombTauStar : ℂ)
      = (1 / 2 : ℂ) * (4 * (Complex.I * (Real.sqrt 3 : ℂ)) * dombEichler dombTauStar +
          2 * deriv (dombEichler ∘ ofComplex) (dombTauStar : ℂ)) := by ring
    _ = (1 / 2 : ℂ) * ((7 / 6 : ℂ) * riemannZeta 3 * (Complex.I * (Real.sqrt 3 : ℂ))) := by
        rw [hderiv_eq]
    _ = (7 / 24 : ℂ) * riemannZeta 3 * (2 * Complex.I * (Real.sqrt 3 : ℂ)) := by ring

end AtkinLehnerAndDerivative

end Papers.arxiv_2604_06239

end
