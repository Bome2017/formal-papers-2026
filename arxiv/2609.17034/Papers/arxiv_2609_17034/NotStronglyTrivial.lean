module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debomita Chakraborty, Saurabh Trivedi, "On
   Strong Bi-Lipschitz Triviality of Deformations", arXiv:2609.17034,
   https://arxiv.org/abs/2609.17034. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2609_17034.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Failure of Strong Bi-Lipschitz Triviality for the Counterexample Deformation

Formalization of Proposition 2.3 from Debomita Chakraborty and Saurabh Trivedi, *On Strong
Bi-Lipschitz Triviality of Deformations* (`arXiv:2609.17034`, `StrongTriviality.tex:431-466`),
proving that for every $0 < \varepsilon < 1$, the one-parameter deformation
$F_\varepsilon(x, y, t) = \rho(\kappa_\varepsilon(x, t)) + y^2$ is not strongly bi-Lipschitz
trivial, together with a joint non-vacuity witness showing that the trivial deformation of the
non-polynomial flat germ $f_0(x, y) = \rho(x) + y^2$ simultaneously satisfies
`IsOneParamDeformation`, `IsBiLipschitzTrivial`, and `IsStronglyBiLipschitzTrivial`.

## Main declarations

- `Papers.arxiv_2609_17034.hasDerivAt_kappa_snd_at_zero`: partial time derivative
  $\partial_t \kappa_\varepsilon(x, 0) = \varepsilon \mathrm{sgn}(x)$ for $x \neq 0$.
- `Papers.arxiv_2609_17034.hasDerivAt_rho`, `Papers.arxiv_2609_17034.deriv_rho_ne_zero`:
  derivative $\rho'(u) = 2 u^{-3} e^{-1/u^2}$ and its non-vanishing for $u \neq 0$.
- `Papers.arxiv_2609_17034.fderiv_counterexampleDefm_axis`: total Fréchet derivative of
  $F_\varepsilon$ along the spatial axis $(x, 0, 0)$ for $x \neq 0$.
- `Papers.arxiv_2609_17034.thomLevine_axis_eq`: algebraic deduction
  $v_1(x, 0, 0) = -\varepsilon \mathrm{sgn}(x)$ from the Thom–Levine PDE.
- `Papers.arxiv_2609_17034.not_continuousAt_of_eq_neg_eps_sign`: jump discontinuity at $0$ for
  any function agreeing with $x \mapsto -\varepsilon \mathrm{sgn}(x)$ on
  $\mathcal{N}_{\neq}(0)$ when $\varepsilon \neq 0$.
- `Papers.arxiv_2609_17034.counterexampleDefm_not_isStronglyBiLipschitzTrivial`: main theorem
  (Proposition 2.3) that $F_\varepsilon$ is not strongly bi-Lipschitz trivial for
  $0 < \varepsilon < 1$.
- `Papers.arxiv_2609_17034.exists_stronglyBiLipschitzTrivial_nontrivial`: joint inhabitation
  witness for `IsOneParamDeformation`, `IsBiLipschitzTrivial`, and
  `IsStronglyBiLipschitzTrivial`.

## Source correspondence

- `StrongTriviality.tex:433-435`: `counterexampleDefm_not_isStronglyBiLipschitzTrivial`.
- `StrongTriviality.tex:443-449`: `hasDerivAt_kappa_fst_at_zero`, `hasDerivAt_kappa_snd_at_zero`.
- `StrongTriviality.tex:451-453`: `fderiv_counterexampleDefm_axis`.
- `StrongTriviality.tex:454-460`: `hasDerivAt_rho`, `deriv_rho_ne_zero`, `thomLevine_axis_eq`.
- `StrongTriviality.tex:460-465`: `not_continuousAt_of_eq_neg_eps_sign`,
  `counterexampleDefm_not_isStronglyBiLipschitzTrivial`.

## Formalization Notes

None.
-/

public section

open scoped Topology NNReal

namespace Papers.arxiv_2609_17034

/-! ### Derivatives of `κ_ε` along the Coordinate Axes at `(x, 0)` -/

/-- The spatial slice `y ↦ κ_ε(y, 0)` equals `id`, hence has derivative `1` at every `x`. -/
theorem hasDerivAt_kappa_fst_at_zero (ε x : ℝ) :
    HasDerivAt (fun y ↦ kappa ε (y, 0)) 1 x := by
  have hfun : (fun y : ℝ ↦ kappa ε (y, 0)) = id := by
    ext y
    exact kappa_zero_right ε y
  rw [hfun]
  exact hasDerivAt_id x

private theorem div_abs_eq_sign {x : ℝ} (hx : x ≠ 0) : x / |x| = Real.sign x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt, div_neg, div_self hx]
  · exact (hx rfl).elim
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt, div_self hx]

/-- Partial time derivative of `κ_ε` at `(x, 0)` for `x ≠ 0`:
`∂_t κ_ε(x, 0) = ε * Real.sign x`. -/
theorem hasDerivAt_kappa_snd_at_zero {ε x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ kappa ε (x, t)) (ε * Real.sign x) 0 := by
  have hx2 : x ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
    simp [hx]
  have hden_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (x ^ 2 + t ^ 2)) 0 0 := by
    have hquad : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (x ^ 2)
    simpa using hquad.sqrt hx2
  have hnum_deriv : HasDerivAt (fun t : ℝ ↦ t * x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const x
  have hsqrt_x2 : Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) = |x| := by
    simp [Real.sqrt_sq_eq_abs]
  have hdiv_val :
      (x * Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) - 0 * x * 0) /
        Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) ^ 2 = Real.sign x := by
    rw [hsqrt_x2, sq_abs]
    have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
    calc
      (x * |x| - 0 * x * 0) / x ^ 2 = (x * |x|) / (|x| * |x|) := by
        rw [← sq_abs, sq]
        ring
      _ = x / |x| := mul_div_mul_right x |x| habs
      _ = Real.sign x := div_abs_eq_sign hx
  have hquot :
      HasDerivAt (fun t : ℝ ↦ t * x / Real.sqrt (x ^ 2 + t ^ 2)) (Real.sign x) 0 := by
    have hraw := hnum_deriv.div hden_deriv (by rw [hsqrt_x2]; exact abs_ne_zero.mpr hx)
    rwa [hdiv_val] at hraw
  have hformula :
      HasDerivAt (fun t : ℝ ↦ x + ε * (t * x / Real.sqrt (x ^ 2 + t ^ 2)))
        (ε * Real.sign x) 0 := by
    simpa using (hquot.const_mul ε).const_add x
  have hfun :
      (fun t : ℝ ↦ kappa ε (x, t)) =
        fun t : ℝ ↦ x + ε * (t * x / Real.sqrt (x ^ 2 + t ^ 2)) := by
    ext t
    have hne : (x, t) ≠ (0 : ℝ × ℝ) := fun h ↦ hx (Prod.mk.inj h).1
    exact kappa_of_ne ε hne
  rwa [hfun]

private theorem differentiableAt_kappa_axis {ε x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (kappa ε) (x, (0 : ℝ)) := by
  have hx2 : x ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simp [hx]
  have hsqrt_ne : Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have h1 : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1) (x, (0 : ℝ)) := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2) (x, (0 : ℝ)) := differentiableAt_snd
  have hnum : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2 * z.1) (x, (0 : ℝ)) := h2.mul h1
  have hden : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) (x, (0 : ℝ)) :=
    ((h1.pow 2).add (h2.pow 2)).sqrt hx2
  have hquot :
      DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2 * z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2))
        (x, (0 : ℝ)) :=
    hnum.mul (hden.inv hsqrt_ne)
  have hform :
      DifferentiableAt ℝ
        (fun z : ℝ × ℝ ↦ z.1 + ε * (z.2 * z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))
        (x, (0 : ℝ)) :=
    h1.add (hquot.const_mul ε)
  refine hform.congr_of_eventuallyEq ?_
  have hopen : IsOpen {z : ℝ × ℝ | z.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  filter_upwards [hopen.mem_nhds hx] with z hz
  have hzne : z ≠ (0 : ℝ × ℝ) := fun h ↦ hz (congrArg Prod.fst h)
  exact kappa_of_ne ε hzne

private theorem fderiv_kappa_axis_apply {ε x : ℝ} (hx : x ≠ 0) (a b : ℝ) :
    fderiv ℝ (kappa ε) (x, (0 : ℝ)) (a, b) = a + ε * Real.sign x * b := by
  set D := fderiv ℝ (kappa ε) (x, (0 : ℝ))
  have hD : HasFDerivAt (kappa ε) D (x, (0 : ℝ)) := (differentiableAt_kappa_axis hx).hasFDerivAt
  let γ₁ : ℝ → ℝ × ℝ := fun t ↦ (x + t, 0)
  have hγ1_zero : γ₁ 0 = (x, 0) := by simp [γ₁]
  have hγ1_fst : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have hγ1 :
      HasFDerivAt γ₁
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 1).prod (0 : ℝ →L[ℝ] ℝ)) 0 :=
    hγ1_fst.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ))
  have hD_at1 : HasFDerivAt (kappa ε) D (γ₁ 0) := hγ1_zero ▸ hD
  have hcomp1 : HasDerivAt (fun t : ℝ ↦ kappa ε (x + t, 0)) (D (1, 0)) 0 := by
    have h := (hD_at1.comp 0 hγ1).hasDerivAt
    have h10 :
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 1).prod (0 : ℝ →L[ℝ] ℝ)) 1 =
          ((1 : ℝ), (0 : ℝ)) := by
      simp
    rw [ContinuousLinearMap.comp_apply, h10] at h
    exact h
  have hval1 : HasDerivAt (fun t : ℝ ↦ kappa ε (x + t, 0)) 1 0 := by
    have hfun : (fun t : ℝ ↦ kappa ε (x + t, 0)) = fun t : ℝ ↦ x + t := by
      ext t
      exact kappa_zero_right ε (x + t)
    rw [hfun]
    exact hγ1_fst
  have hD10 : D (1, 0) = 1 := hcomp1.unique hval1
  have hγ2 :
      HasFDerivAt (fun t : ℝ ↦ (x, t))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 1)) 0 :=
    (hasFDerivAt_const x (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)).hasFDerivAt
  have hcomp2 : HasDerivAt (fun t : ℝ ↦ kappa ε (x, t)) (D (0, 1)) 0 := by
    have h := (hD.comp 0 hγ2).hasDerivAt
    have h01 :
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 1)) 1 =
          ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [ContinuousLinearMap.comp_apply, h01] at h
    exact h
  have hD01 : D (0, 1) = ε * Real.sign x := hcomp2.unique (hasDerivAt_kappa_snd_at_zero hx)
  have hdecomp : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  calc
    D (a, b) = D (a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ))) := congrArg D hdecomp
    _ = a * D (1, 0) + b * D (0, 1) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = a + ε * Real.sign x * b := by rw [hD10, hD01]; ring

/-! ### Derivative and Non-Vanishing of `ρ` Away from `0` -/

/-- Derivative of Cauchy's flat function `ρ(u) = exp(-1 / u^2)` at `u ≠ 0`:
`ρ'(u) = 2 * u ^ (-3 : ℤ) * exp(-1 / u^2)`. -/
theorem hasDerivAt_rho {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt rho (2 * u ^ (-3 : ℤ) * Real.exp (-(u ^ 2)⁻¹)) u := by
  have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hinv : HasDerivAt (fun v : ℝ ↦ (v ^ 2)⁻¹) (-(2 * u) / (u ^ 2) ^ 2) u :=
    hsq.inv (pow_ne_zero 2 hu)
  have hneg : HasDerivAt (fun v : ℝ ↦ -(v ^ 2)⁻¹) ((2 * u) / (u ^ 2) ^ 2) u := by
    have h := hinv.neg
    rw [neg_div, neg_neg] at h
    exact h
  have hexp :
      HasDerivAt (fun v : ℝ ↦ Real.exp (-(v ^ 2)⁻¹))
        (Real.exp (-(u ^ 2)⁻¹) * ((2 * u) / (u ^ 2) ^ 2)) u :=
    hneg.exp
  have hcoeff :
      Real.exp (-(u ^ 2)⁻¹) * ((2 * u) / (u ^ 2) ^ 2) =
        2 * u ^ (-3 : ℤ) * Real.exp (-(u ^ 2)⁻¹) := by
    field_simp [hu]
  rw [hcoeff] at hexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hu] with v hv
  exact rho_of_ne_zero hv

/-- For every `u ≠ 0`, `deriv ρ u ≠ 0`. -/
theorem deriv_rho_ne_zero {u : ℝ} (hu : u ≠ 0) : deriv rho u ≠ 0 := by
  rw [(hasDerivAt_rho hu).deriv]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (zpow_ne_zero (-3) hu)) (Real.exp_ne_zero _)

/-! ### Total Derivative of `counterexampleDefm ε` and Thom–Levine Evaluation -/

/-- Total Fréchet derivative of `counterexampleDefm ε` at `(mkVec2 x 0, 0)` for `x ≠ 0`:
`DF_ε(x, 0, 0)(v, c) = ρ'(x) * (v_0 + ε * Real.sign x * c)`. -/
theorem fderiv_counterexampleDefm_axis {ε x : ℝ} (hx : x ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    fderiv ℝ (counterexampleDefm ε) (mkVec2 x 0, 0) (v, c) =
      deriv rho x * (v 0 + ε * Real.sign x * c) := by
  let π₁ : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  let π₂ : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  have hπ₁_at : π₁ (mkVec2 x 0, 0) = (x, 0) := by
    ext <;> simp [π₁]
  have hπ₂_at : π₂ (mkVec2 x 0, 0) = 0 := by
    simp [π₂]
  have hkap_at : kappa ε (π₁ (mkVec2 x 0, 0)) = x := by
    rw [hπ₁_at, kappa_zero_right]
  have hrho :
      HasFDerivAt rho
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (2 * x ^ (-3 : ℤ) * Real.exp (-(x ^ 2)⁻¹)))
        (kappa ε (π₁ (mkVec2 x 0, 0))) := by
    rw [hkap_at]
    exact (hasDerivAt_rho hx).hasFDerivAt
  have hkap :
      HasFDerivAt (kappa ε) (fderiv ℝ (kappa ε) (π₁ (mkVec2 x 0, 0)))
        (π₁ (mkVec2 x 0, 0)) := by
    rw [hπ₁_at]
    exact (differentiableAt_kappa_axis hx).hasFDerivAt
  have hterm1 := HasFDerivAt.comp (mkVec2 x 0, 0) hrho (hkap.comp (mkVec2 x 0, 0) π₁.hasFDerivAt)
  have hsq0 : HasFDerivAt (fun u : ℝ ↦ u ^ 2) (0 : ℝ →L[ℝ] ℝ) (π₂ (mkVec2 x 0, 0)) := by
    rw [hπ₂_at]
    have h0 : HasDerivAt (fun u : ℝ ↦ u ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa using h0.hasFDerivAt
  have hterm2 :
      HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (π₂ p) ^ 2)
        ((0 : ℝ →L[ℝ] ℝ).comp π₂) (mkVec2 x 0, 0) :=
    hsq0.comp (mkVec2 x 0, 0) π₂.hasFDerivAt
  have hF :
      HasFDerivAt (counterexampleDefm ε)
        (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (2 * x ^ (-3 : ℤ) * Real.exp (-(x ^ 2)⁻¹))).comp
            ((fderiv ℝ (kappa ε) (π₁ (mkVec2 x 0, 0))).comp π₁)) +
          ((0 : ℝ →L[ℝ] ℝ).comp π₂))
        (mkVec2 x 0, 0) :=
    hterm1.add hterm2
  rw [hF.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, add_zero,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  rw [hπ₁_at, (hasDerivAt_rho hx).deriv]
  have hπ₁_vc : π₁ (v, c) = (v 0, c) := rfl
  rw [hπ₁_vc, fderiv_kappa_axis_apply hx (v 0) c, smul_eq_mul, mul_comm]

/-- Evaluating the Thom–Levine PDE `DF_ε(x, 0, 0)(v, 1) = 0` at `x ≠ 0` forces the horizontal
component of the vector field to satisfy `v 0 = -(ε * Real.sign x)`. -/
theorem thomLevine_axis_eq {ε x : ℝ} (hx : x ≠ 0) {v : EuclideanSpace ℝ (Fin 2)}
    (hPDE : fderiv ℝ (counterexampleDefm ε) (mkVec2 x 0, 0) (v, 1) = 0) :
    v 0 = -(ε * Real.sign x) := by
  rw [fderiv_counterexampleDefm_axis hx v 1] at hPDE
  rcases mul_eq_zero.mp hPDE with hρ | hlin
  · exact (deriv_rho_ne_zero hx hρ).elim
  · linarith

/-! ### Jump Discontinuity and Main Proposition 2.3 -/

/-- Any function `g : ℝ → ℝ` agreeing with `x ↦ -(ε * Real.sign x)` on `𝓝[≠] (0 : ℝ)` has a jump
discontinuity at `0` whenever `ε ≠ 0`. -/
theorem not_continuousAt_of_eq_neg_eps_sign {ε : ℝ} (hε : ε ≠ 0) {g : ℝ → ℝ}
    (hg : ∀ᶠ x in 𝓝[≠] (0 : ℝ), g x = -(ε * Real.sign x)) :
    ¬ ContinuousAt g 0 := by
  intro hcont
  have hpos_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx)
  have hneg_le : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 (fun _ hx ↦ ne_of_lt hx)
  have ht_pos : Filter.Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (-ε)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hg.filter_mono hpos_le] with x hx hg_x
    rw [hg_x, Real.sign_of_pos hx, mul_one]
  have ht_neg : Filter.Tendsto g (𝓝[<] (0 : ℝ)) (𝓝 ε) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hg.filter_mono hneg_le] with x hx hg_x
    rw [hg_x, Real.sign_of_neg hx, mul_neg_one, neg_neg]
  have hg0_pos : g 0 = -ε :=
    tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) ht_pos
  have hg0_neg : g 0 = ε :=
    tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) ht_neg
  have hcontra : -ε = ε := hg0_pos.symm.trans hg0_neg
  exact hε (by linarith)

/-- **Proposition 2.3** (`StrongTriviality.tex:433-466`): for `0 < ε < 1`, the one-parameter
deformation `counterexampleDefm ε` is not strongly bi-Lipschitz trivial. -/
theorem counterexampleDefm_not_isStronglyBiLipschitzTrivial {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ IsStronglyBiLipschitzTrivial (counterexampleDefm ε) := by
  let _ := hε1
  rintro ⟨v, U, K, hU, hLip, _, _, hPDE⟩
  let g : ℝ → ℝ := fun x ↦ (v (mkVec2 x 0, 0)) 0
  have haxis_cont : Continuous (fun x : ℝ ↦ (mkVec2 x 0, (0 : ℝ))) := by
    have hvec : Continuous (fun x : ℝ ↦ mkVec2 x 0) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    exact hvec.prodMk continuous_const
  have haxis_zero : (mkVec2 (0 : ℝ) 0, (0 : ℝ)) = 0 := by
    simp
  have hg_cont : ContinuousAt g 0 := by
    rw [Metric.continuousAt_iff]
    intro δ hδ
    have haxis_at0 : ContinuousAt (fun x : ℝ ↦ (mkVec2 x 0, (0 : ℝ))) 0 := haxis_cont.continuousAt
    rw [Metric.continuousAt_iff] at haxis_at0
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := haxis_at0 r₁ hr₁_pos
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    refine ⟨min r₂ (δ / ((K : ℝ) + 1)), lt_min hr₂_pos (div_pos hδ hK_pos), fun {x} hx ↦ ?_⟩
    have hx_r₂ : dist x 0 < r₂ := lt_of_lt_of_le hx (min_le_left _ _)
    have hx_U : (mkVec2 x 0, (0 : ℝ)) ∈ U := by
      apply hr₁
      rw [← haxis_zero]
      exact hr₂ hx_r₂
    have h0_U : (0 : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ U := mem_of_mem_nhds hU
    have hv_lip : dist (v (mkVec2 x 0, 0)) (v 0) ≤ (K : ℝ) * dist (mkVec2 x 0) 0 :=
      hLip (mkVec2 x 0, 0) hx_U 0 h0_U rfl
    have hg_coord : dist (g x) (g 0) ≤ dist (v (mkVec2 x 0, 0)) (v 0) := by
      have hg0 : g 0 = (v 0) 0 := by simp [g, Prod.zero_eq_mk]
      rw [hg0, Real.dist_eq, dist_eq_norm]
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (v (mkVec2 x 0, 0) - v 0) (0 : Fin 2)
    have hmk_dist : dist (mkVec2 x 0) 0 = dist x 0 := by
      rw [← mkVec2_zero_zero, dist_mkVec2]
      simp [Real.sqrt_sq_eq_abs]
    have hx_δ : dist x 0 < δ / ((K : ℝ) + 1) := lt_of_lt_of_le hx (min_le_right _ _)
    calc
      dist (g x) (g 0) ≤ dist (v (mkVec2 x 0, 0)) (v 0) := hg_coord
      _ ≤ (K : ℝ) * dist (mkVec2 x 0) 0 := hv_lip
      _ = (K : ℝ) * dist x 0 := by rw [hmk_dist]
      _ ≤ ((K : ℝ) + 1) * dist x 0 := by
        gcongr
        linarith
      _ < ((K : ℝ) + 1) * (δ / ((K : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hx_δ hK_pos
      _ = δ := mul_div_cancel₀ δ hK_pos.ne'
  have hg_eq : ∀ᶠ x in 𝓝[≠] (0 : ℝ), g x = -(ε * Real.sign x) := by
    have hPDE_axis :
        ∀ᶠ x in 𝓝 (0 : ℝ),
          fderiv ℝ (counterexampleDefm ε) (mkVec2 x 0, 0) (v (mkVec2 x 0, 0), 1) = 0 := by
      have htend :
          Filter.Tendsto (fun x : ℝ ↦ (mkVec2 x 0, (0 : ℝ))) (𝓝 (0 : ℝ)) (𝓝 0) := by
        rw [← haxis_zero]
        exact haxis_cont.tendsto 0
      exact htend.eventually hPDE
    filter_upwards [self_mem_nhdsWithin, hPDE_axis.filter_mono nhdsWithin_le_nhds] with x hx hpx
    exact thomLevine_axis_eq hx hpx
  exact not_continuousAt_of_eq_neg_eps_sign hε0.ne' hg_eq hg_cont

/-! ### Joint Non-Vacuity Witness for Strong Bi-Lipschitz Triviality -/

/-- The central flat function germ `f_0(x, y) = ρ(x) + y^2` is `C^∞` everywhere on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem centralGerm_contDiff : ContDiff ℝ (⊤ : ℕ∞) centralGerm := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ rho (p 0)) :=
    expNegInvGlue.contDiff.comp (p₀.contDiff.pow 2)
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 1) ^ 2) :=
    p₁.contDiff.pow 2
  exact hρ.add hy

/-- The constant deformation `F(p, t) = centralGerm p` is a valid one-parameter deformation of
`centralGerm`. -/
theorem trivialDefm_isOneParamDeformation :
    IsOneParamDeformation centralGerm (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ centralGerm p.1) := by
  refine ⟨centralGerm_contDiff.contDiffAt, centralGerm_zero, ?_, ?_, ?_⟩
  · exact (centralGerm_contDiff.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).contDiff).contDiffAt
  · exact Filter.Eventually.of_forall fun _ ↦ rfl
  · exact Filter.Eventually.of_forall fun _ ↦ centralGerm_zero

/-- The constant deformation `F(p, t) = centralGerm p` is bi-Lipschitz trivial via the identity
family `h t p = p`. -/
theorem trivialDefm_isBiLipschitzTrivial :
    IsBiLipschitzTrivial centralGerm (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ centralGerm p.1) :=
  ⟨Set.univ, Set.univ, 1, 1, fun _ x ↦ x, Filter.univ_mem, Filter.univ_mem,
    Set.bijOn_id Set.univ, BiLipschitzOnWith.id, rfl,
    Filter.Eventually.of_forall fun _ ↦ rfl, Filter.Eventually.of_forall fun _ ↦ rfl⟩

/-- The constant deformation `F(p, t) = centralGerm p` is strongly bi-Lipschitz trivial via the
zero spatial vector field `v = 0`. -/
theorem trivialDefm_isStronglyBiLipschitzTrivial :
    IsStronglyBiLipschitzTrivial (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ centralGerm p.1) := by
  refine ⟨fun _ ↦ 0, Set.univ, 0, Filter.univ_mem, fun _ _ _ _ _ ↦ by simp, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ ↦ continuousAt_const
  · exact Filter.Eventually.of_forall fun _ ↦ rfl
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    have hF :
        HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ centralGerm q.1)
          ((fderiv ℝ centralGerm p.1).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) p :=
      (centralGerm_contDiff.differentiable (by simp) p.1).hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt
    rw [hF.fderiv]
    simp

/-- Joint inhabitation sanity check: there exist a nontrivial smooth function germ
`f : EuclideanSpace ℝ (Fin 2) → ℝ` and a one-parameter deformation `F` of `f` satisfying
`IsOneParamDeformation f F`, `IsBiLipschitzTrivial f F`, and `IsStronglyBiLipschitzTrivial F`. -/
theorem exists_stronglyBiLipschitzTrivial_nontrivial :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ),
      IsOneParamDeformation f F ∧ IsBiLipschitzTrivial f F ∧ IsStronglyBiLipschitzTrivial F :=
  ⟨centralGerm, fun p ↦ centralGerm p.1,
    trivialDefm_isOneParamDeformation,
    trivialDefm_isBiLipschitzTrivial,
    trivialDefm_isStronglyBiLipschitzTrivial⟩

end Papers.arxiv_2609_17034
