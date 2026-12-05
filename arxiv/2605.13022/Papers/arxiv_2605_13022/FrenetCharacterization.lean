module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A necessary condition for
   cylindrical curves in terms of curvature and torsion", arXiv:2605.13022v1,
   https://arxiv.org/abs/2605.13022v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13022.Defs
public import Papers.arxiv_2605_13022.FrenetFrame

import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
import PaperLib.Geometry.DifferentialGeometry.Lancret
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fundamental Function $\psi$, Compatibility Equations, and Resultant Elimination ODE

This module derives the degenerate $\psi \equiv 0$ and $\psi \equiv 1$ characterizations, the
first- and second-order differential equations `\eqref{eq5}`, `\eqref{p1}`, `\eqref{p2}`, the
eighth-degree compatibility polynomial equation `\eqref{eq7}`, and the main resultant elimination
theorem (`Theorem \ref{t1}` / `\eqref{e1}`) for $C^4$ unit-speed cylindrical curves, under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.13022».frenetCurvature_eq_zero_of_fundamentalPsi_eq_zero`,
  `Papers.«arxiv-2605.13022».frenetTorsion_eq_zero_of_fundamentalPsi_eq_one`:
  line and planarity degeneracies when $\psi \equiv 0$ or $\psi \equiv 1$.
- `Papers.«arxiv-2605.13022».hasDerivAt_fundamentalPsi`,
  `Papers.«arxiv-2605.13022».sq_deriv_fundamentalPsi_eq`,
  `Papers.«arxiv-2605.13022».fundamentalPsi_sq_ode`,
  `Papers.«arxiv-2605.13022».fundamentalPsi_sign_ode`,
  `Papers.«arxiv-2605.13022».secondDeriv_fundamentalPsi`:
  first- and second-order differential equations `\eqref{eq5}`, `\eqref{p1}`, `\eqref{p2}` for
  $\psi$ (with translation-invariant `circularCylinderAt` versions).
- `Papers.«arxiv-2605.13022».eval_fundamentalPsi_cylindricalPoly_eq_zero`,
  `Papers.«arxiv-2605.13022».eval_fundamentalPsi_cylindricalDiffPoly_eq_zero`:
  vanishing of the degree-$8$ and degree-$16$ compatibility polynomials.
- `Papers.«arxiv-2605.13022».theorem1_cylindricalCurve_ode`,
  `Papers.«arxiv-2605.13022».theorem1_cylindricalCurve_exists_psi`,
  `Papers.«arxiv-2605.13022».prod_roots_cylindricalPsiSqODE_eq_zero`:
  `Theorem \ref{t1}` (`\eqref{e1}`) and root-product remark.

## Source correspondence

- Degenerate $\psi \equiv 0, 1$ (`cylindrical-curve-revised.tex:252`):
  `frenetCurvature_eq_zero_of_fundamentalPsi_eq_zero`,
  `frenetTorsion_eq_zero_of_fundamentalPsi_eq_one`.
- `\eqref{eq5}`, `\eqref{p1}`, `\eqref{p2}`, `\eqref{eq7}`
  (`cylindrical-curve-revised.tex:255-300`):
  `fundamentalPsi_sq_ode`, `fundamentalPsi_sign_ode`, `fundamentalPsi_eq5_of_torsion_ne_zero`,
  `secondDeriv_fundamentalPsi`, `eval_fundamentalPsi_cylindricalPoly_eq_zero`.
- `Theorem \ref{t1}` / `\eqref{e1}` and root-product remark
  (`cylindrical-curve-revised.tex:309-328`):
  `theorem1_cylindricalCurve_ode`, `theorem1_cylindricalCurve_ode_origin`,
  `theorem1_cylindricalCurve_exists_psi`, `prod_roots_cylindricalPsiSqODE_eq_zero`.
-/

public section

open InnerProductGeometry Polynomial Set
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2605_13022

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Fundamental Function $\psi$, First- and Second-Order ODEs, and Degree-8 Constraint -/

/-- If $\psi \equiv 0$ on $(c, d)$ for a unit-speed $C^2$ curve and unit vector $\mathbf{a}$,
then $\kappa \equiv 0$ on $(c, d)$ (the curve is a straight line). -/
theorem frenetCurvature_eq_zero_of_fundamentalPsi_eq_zero {r : ℝ → ℝ³} {a : ℝ³} {c d : ℝ}
    (ha : ‖a‖ = 1) (hr : ContDiffOn ℝ 2 r (Ioo c d))
    (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hψ : ∀ t ∈ Ioo c d, fundamentalPsi r a t = 0) :
    ∀ s ∈ Ioo c d, frenetCurvature r s = 0 := by
  intro s hs
  have hsq : ∀ t ∈ Ioo c d, ⟪curveTangent r t, a⟫ ^ 2 = 1 := fun t ht ↦ by
    have h0 := hψ t ht; rw [fundamentalPsi_eq] at h0; linarith
  have hcont : ContinuousOn (fun t ↦ ⟪curveTangent r t, a⟫) (Ioo c d) := by
    have hderiv_cont : ContinuousOn (deriv r) (Ioo c d) :=
      (hr.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn
    refine (hderiv_cont.inner (continuousOn_const (c := a))).congr fun t ht ↦ ?_
    rw [curveTangent_def, hunit t ht, inv_one, one_smul]
  have hconst : ∀ t ∈ Ioo c d, ⟪curveTangent r t, a⟫ = ⟪curveTangent r s, a⟫ := by
    intro t ht
    by_contra hne
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((hsq t ht).trans (hsq s hs).symm) with h | h
    · exact hne h
    · have hzero : (0 : ℝ) ∈ uIcc ⟪curveTangent r s, a⟫ ⟪curveTangent r t, a⟫ := by
        rw [h]; rcases sq_eq_one_iff.mp (hsq s hs) with hs1 | hs1 <;> rw [hs1] <;> norm_num
      have hsub : uIcc s t ⊆ Ioo c d := ordConnected_Ioo.uIcc_subset hs ht
      obtain ⟨u, hu_mem, hu_val⟩ := intermediate_value_uIcc (hcont.mono hsub) hzero
      have hu2 := hsq u (hsub hu_mem)
      dsimp only at hu_val; rw [hu_val] at hu2; norm_num at hu2
  have htan : ∀ t ∈ Ioo c d, curveTangent r t = ⟪curveTangent r s, a⟫ • a := fun t ht ↦ by
    have hnorm : ‖curveTangent r t‖ = 1 :=
      norm_curveTangent (norm_ne_zero_iff.mp (by rw [hunit t ht]; exact one_ne_zero))
    have hdiff : ‖curveTangent r t - ⟪curveTangent r s, a⟫ • a‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hnorm, norm_smul, Real.norm_eq_abs, ha, mul_one, sq_abs,
        real_inner_smul_right, hconst t ht]
      linear_combination -(hsq s hs)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  have hrs : ContDiffAt ℝ 2 r s := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hreg : deriv r s ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit s hs]; exact one_ne_zero)
  have hacc0 : ‖deriv r s‖⁻¹ • curveNormalAccel r s = 0 :=
    (hasDerivAt_curveTangent_eq_curveNormalAccel hrs hreg).unique
      ((hasDerivAt_const s _).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) htan))
  rw [hunit s hs, inv_one, one_smul] at hacc0
  rw [frenetCurvature_def, hacc0, norm_zero, mul_zero]

/-- If $\psi \equiv 1$ on $(c, d)$ for a $C^3$ curve with $\kappa > 0$ and unit axis $\mathbf{a}$,
then $\tau \equiv 0$ on $(c, d)$ (the curve is planar). -/
theorem frenetTorsion_eq_zero_of_fundamentalPsi_eq_one {r : ℝ → ℝ³} {a : ℝ³} {c d : ℝ}
    (ha : ‖a‖ = 1) (hr : ContDiffOn ℝ 3 r (Ioo c d))
    (hκ : ∀ t ∈ Ioo c d, 0 < frenetCurvature r t)
    (hψ : ∀ t ∈ Ioo c d, fundamentalPsi r a t = 1) :
    ∀ s ∈ Ioo c d, frenetTorsion r s = 0 := by
  intro s hs
  have h_orth : ∀ t ∈ Ioo c d, ⟪r t - r s, a⟫ = 0 := by
    intro t ht
    have hf : ∀ u ∈ Ioo c d, HasDerivAt (fun x ↦ ⟪r x - r s, a⟫) 0 u := fun u hu ↦ by
      have hru : DifferentiableAt ℝ r u :=
        (hr.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by norm_num)
      refine ((hru.hasDerivAt.sub_const (r s)).inner ℝ (hasDerivAt_const u a)).congr_deriv ?_
      have htan0 : ⟪curveTangent r u, a⟫ = 0 := by
        have h1 := hψ u hu; rw [fundamentalPsi_eq] at h1; exact sq_eq_zero_iff.mp (by linarith)
      have hreg := (frenetCurvature_pos_iff.mp (hκ u hu)).1
      have hdr : deriv r u = ‖deriv r u‖ • curveTangent r u := by
        rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
      rw [inner_zero_right, zero_add, hdr, real_inner_smul_left, htan0, mul_zero]
    have hconst : ⟪r t - r s, a⟫ = ⟪r s - r s, a⟫ := by
      refine (convex_Ioo c d).is_const_of_fderivWithin_eq_zero
        (fun u hu ↦ (hf u hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ ?_) ht hs
      rw [fderivWithin_of_isOpen isOpen_Ioo hu]; ext; simp [(hf u hu).deriv]
    simpa using hconst
  exact (frenetTorsion_eq_zero_on_Ioo_iff_planar hs hr hκ).mpr ⟨a, ha, h_orth⟩ s hs

/-- Derivative of $\psi = 1 - \cos^2 \alpha$ (`HasDerivAt` form). -/
theorem hasDerivAt_fundamentalPsi {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 2 r s) (hunit : ‖deriv r s‖ = 1) :
    HasDerivAt (fundamentalPsi r a)
      (-2 * frenetCurvature r s * cosAlpha r a s * cosBeta r a s) s := by
  have h1 := ((hasDerivAt_const s (1 : ℝ)).sub
    ((hasDerivAt_cosAlpha (a := a) hr hunit).pow 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ fundamentalPsi_def r a t)
  refine h1.congr_deriv ?_
  rw [Nat.cast_ofNat, pow_one]; ring

/-- Derivative of $\psi = 1 - \cos^2 \alpha$. -/
theorem deriv_fundamentalPsi {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 2 r s) (hunit : ‖deriv r s‖ = 1) :
    deriv (fundamentalPsi r a) s = -2 * frenetCurvature r s * cosAlpha r a s * cosBeta r a s :=
  (hasDerivAt_fundamentalPsi hr hunit).deriv

/-- Product $\cos \alpha \cos \beta = -\psi' / (2 \kappa)$ for $\kappa \neq 0$. -/
theorem cosAlpha_mul_cosBeta_eq {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 2 r s) (hunit : ‖deriv r s‖ = 1) (hκ : frenetCurvature r s ≠ 0) :
    cosAlpha r a s * cosBeta r a s =
      -(deriv (fundamentalPsi r a) s / (2 * frenetCurvature r s)) := by
  rw [deriv_fundamentalPsi hr hunit]; field_simp [hκ]

/-- Singularity-free squared identity
$\rho^2 (\psi')^2 = 4(\rho^2 \kappa^2 - \psi^2)\psi(1-\psi)$. -/
theorem sq_deriv_fundamentalPsi_eq {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 2 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    ρ ^ 2 * deriv (fundamentalPsi r a) s ^ 2 =
      4 * (ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r a s ^ 2) *
        fundamentalPsi r a s * (1 - fundamentalPsi r a s) := by
  have hrs : ContDiffAt ℝ 2 r s := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hr1 : DifferentiableAt ℝ r s := hrs.differentiableAt (by norm_num)
  have hab := cylCoeffA_mul_cosBeta_add_cylCoeffB_mul_cosGamma ha hs hcyl hr1 hκ
  have hAB := cylCoeffA_sq_add_cylCoeffB_sq ha hs hcyl hr1 hκ
  have hcos := cosAlpha_sq_add_cosBeta_sq_add_cosGamma_sq ha hκ
  have hpsi := fundamentalPsi_def r a s
  have hA := cylCoeffA_eq_neg_fundamentalPsi_div hs hcyl hr hunit hκ.ne'
  have hαβ := cosAlpha_mul_cosBeta_eq (a := a) hrs (hunit s hs) hκ.ne'
  have hmain : cylCoeffA r a s ^ 2 * (cosAlpha r a s * cosBeta r a s) ^ 2 =
      cylCoeffB r a s ^ 2 * (cosAlpha r a s ^ 2 * cosGamma r a s ^ 2) := by
    have hmul : cylCoeffA r a s * (cosAlpha r a s * cosBeta r a s) =
        -(cylCoeffB r a s * (cosAlpha r a s * cosGamma r a s)) := by
      linear_combination cosAlpha r a s * hab
    rw [← mul_pow, ← mul_pow, hmul, neg_sq, mul_pow, mul_pow]
  have hαγ : cosAlpha r a s ^ 2 * cosGamma r a s ^ 2 =
      fundamentalPsi r a s * (1 - fundamentalPsi r a s) -
        (cosAlpha r a s * cosBeta r a s) ^ 2 := by
    have hbg : cosBeta r a s ^ 2 + cosGamma r a s ^ 2 = fundamentalPsi r a s := by linarith
    have ha2 : cosAlpha r a s ^ 2 = 1 - fundamentalPsi r a s := by linarith
    calc cosAlpha r a s ^ 2 * cosGamma r a s ^ 2
      _ = cosAlpha r a s ^ 2 * (fundamentalPsi r a s - cosBeta r a s ^ 2) := by
          rw [← hbg, add_sub_cancel_left]
      _ = (1 - fundamentalPsi r a s) * fundamentalPsi r a s -
            (cosAlpha r a s * cosBeta r a s) ^ 2 := by
          linear_combination fundamentalPsi r a s * ha2
      _ = _ := by ring
  have h_id : ρ ^ 2 * (cosAlpha r a s * cosBeta r a s) ^ 2 =
      (ρ ^ 2 - cylCoeffA r a s ^ 2) * fundamentalPsi r a s * (1 - fundamentalPsi r a s) := by
    rw [hαγ] at hmain
    have hB2 : cylCoeffB r a s ^ 2 = ρ ^ 2 - cylCoeffA r a s ^ 2 := by linarith
    rw [hB2] at hmain; linarith
  have hA2 : frenetCurvature r s ^ 2 * cylCoeffA r a s ^ 2 = fundamentalPsi r a s ^ 2 := by
    rw [hA]; field_simp [hκ.ne']
  have hαβ2 : 4 * frenetCurvature r s ^ 2 * (cosAlpha r a s * cosBeta r a s) ^ 2 =
      deriv (fundamentalPsi r a) s ^ 2 := by
    rw [hαβ]; field_simp [hκ.ne']; ring
  calc ρ ^ 2 * deriv (fundamentalPsi r a) s ^ 2
    _ = 4 * frenetCurvature r s ^ 2 * (ρ ^ 2 * (cosAlpha r a s * cosBeta r a s) ^ 2) := by
        rw [← hαβ2]; ring
    _ = 4 * frenetCurvature r s ^ 2 *
          ((ρ ^ 2 - cylCoeffA r a s ^ 2) * fundamentalPsi r a s * (1 - fundamentalPsi r a s)) := by
        rw [h_id]
    _ = 4 * (ρ ^ 2 * frenetCurvature r s ^ 2 - frenetCurvature r s ^ 2 * cylCoeffA r a s ^ 2) *
          fundamentalPsi r a s * (1 - fundamentalPsi r a s) := by ring
    _ = _ := by rw [hA2]

/-- Radical-free first-order ODE for $\psi$ (no $\tau \neq 0$ hypothesis needed). -/
theorem fundamentalPsi_sq_ode {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    cylindricalPsiSqODE ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
      (frenetTorsion r s) (fundamentalPsi r a s) (deriv (fundamentalPsi r a) s) := by
  have hrs : ContDiffAt ℝ 3 r s := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hus_ev : ∀ᶠ t in nhds s, ‖deriv r t‖ = 1 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hunit
  have hκ_has := hasDerivAt_frenetCurvature hrs hus_ev hκ
  have hψ_has := hasDerivAt_fundamentalPsi (a := a) (hrs.of_le (by norm_num)) (hunit s hs)
  have hA_ev : cylCoeffA r a =ᶠ[nhds s] fun t ↦ -(fundamentalPsi r a t / frenetCurvature r t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs, hκ_has.continuousAt.eventually_ne hκ.ne']
      with t ht hκt
    exact cylCoeffA_eq_neg_fundamentalPsi_div ht hcyl (hr.of_le (by norm_num)) hunit hκt
  have hderiv_eq := (hasDerivAt_cylCoeffA hs hcyl hrs (hunit s hs) hκ).unique
    (((hψ_has.div hκ_has hκ.ne').neg).congr_of_eventuallyEq hA_ev)
  have hψd : deriv (fundamentalPsi r a) s =
      -2 * frenetCurvature r s * cosAlpha r a s * cosBeta r a s := hψ_has.deriv
  have hκ0 : frenetCurvature r s ≠ 0 := hκ.ne'
  have hαβ_eq : cosAlpha r a s * cosBeta r a s =
      -(deriv (fundamentalPsi r a) s / (2 * frenetCurvature r s)) := by
    rw [hψd]; field_simp [hκ0]
  rw [hαβ_eq] at hderiv_eq
  have hmul := congrArg (· * (2 * frenetCurvature r s ^ 2)) hderiv_eq
  field_simp [hκ0] at hmul
  have hlin : 3 * frenetCurvature r s * deriv (fundamentalPsi r a) s -
      2 * fundamentalPsi r a s * deriv (frenetCurvature r) s =
      -(2 * frenetCurvature r s ^ 2 * frenetTorsion r s * cylCoeffB r a s) := by
    linear_combination hmul + 2 * frenetCurvature r s * hψd
  have hAB := cylCoeffA_sq_add_cylCoeffB_sq ha hs hcyl (hrs.differentiableAt (by norm_num)) hκ
  have hA := cylCoeffA_eq_neg_fundamentalPsi_div hs hcyl (hr.of_le (by norm_num)) hunit hκ0
  have hB2 : frenetCurvature r s ^ 2 * cylCoeffB r a s ^ 2 =
      ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r a s ^ 2 := by
    rw [hA] at hAB; field_simp [hκ0] at hAB; linarith
  rw [cylindricalPsiSqODE_def, hlin]
  calc (-(2 * frenetCurvature r s ^ 2 * frenetTorsion r s * cylCoeffB r a s)) ^ 2
    _ = 4 * frenetCurvature r s ^ 2 * frenetTorsion r s ^ 2 *
          (frenetCurvature r s ^ 2 * cylCoeffB r a s ^ 2) := by ring
    _ = _ := by rw [hB2]

/-- Upper bound $\psi(s)^2 \le \rho^2 \kappa(s)^2$ along the cylinder. -/
theorem fundamentalPsi_sq_le {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 2 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    fundamentalPsi r a s ^ 2 ≤ ρ ^ 2 * frenetCurvature r s ^ 2 := by
  have hrs : ContDiffAt ℝ 2 r s := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hAB := cylCoeffA_sq_add_cylCoeffB_sq ha hs hcyl (hrs.differentiableAt (by norm_num)) hκ
  have hA := cylCoeffA_eq_neg_fundamentalPsi_div hs hcyl hr hunit hκ.ne'
  have hκ0 : frenetCurvature r s ≠ 0 := hκ.ne'
  have hB2 : frenetCurvature r s ^ 2 * cylCoeffB r a s ^ 2 =
      ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r a s ^ 2 := by
    rw [hA] at hAB; field_simp [hκ0] at hAB; linarith
  have hnn : 0 ≤ frenetCurvature r s ^ 2 * cylCoeffB r a s ^ 2 := by positivity
  linarith

/-- Signed first-order ODE for $\psi$. -/
theorem fundamentalPsi_sign_ode {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    cylindricalPsiSignODE ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
      (frenetTorsion r s) (fundamentalPsi r a s) (deriv (fundamentalPsi r a) s) :=
  (fundamentalPsi_sq_ode ha hs hcyl hr hunit hκ).toSignODE hκ.ne'
    (fundamentalPsi_sq_le ha hs hcyl (hr.of_le (by norm_num)) hunit hκ)

/-- Divided first-order ODE for $\psi$ when $\tau(s) \neq 0$. -/
theorem fundamentalPsi_eq5_of_torsion_ne_zero {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) (hτ : frenetTorsion r s ≠ 0) :
    ρ ^ 2 = (fundamentalPsi r a s / frenetCurvature r s) ^ 2 +
      (1 / frenetTorsion r s ^ 2) *
        (3 * deriv (fundamentalPsi r a) s / (2 * frenetCurvature r s) -
          fundamentalPsi r a s * deriv (frenetCurvature r) s / frenetCurvature r s ^ 2) ^ 2 := by
  have hsq := fundamentalPsi_sq_ode ha hs hcyl hr hunit hκ
  rw [cylindricalPsiSqODE_def] at hsq
  have hκ0 : frenetCurvature r s ≠ 0 := hκ.ne'
  field_simp [hκ0, hτ]; linarith

private lemma translate_cylinder_data {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d s : ℝ} {n : ℕ∞ω}
    (hn : 2 ≤ n) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ n r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1) :
    let r' := fun t ↦ r t - p₀
    (∀ t ∈ Ioo c d, r' t ∈ circularCylinder a ρ) ∧
      ContDiffOn ℝ n r' (Ioo c d) ∧
      (∀ t ∈ Ioo c d, ‖deriv r' t‖ = 1) ∧
      frenetCurvature r' =ᶠ[nhds s] frenetCurvature r ∧
      fundamentalPsi r' a =ᶠ[nhds s] fundamentalPsi r a := by
  intro r'
  have hr' : ContDiffOn ℝ n r' (Ioo c d) := hr.sub contDiffOn_const
  have hcyl' : ∀ t ∈ Ioo c d, r' t ∈ circularCylinder a ρ := fun t ht ↦
    sub_mem_circularCylinder_iff.mpr (hcyl t ht)
  have hunit' : ∀ t ∈ Ioo c d, ‖deriv r' t‖ = 1 := fun t ht ↦ by
    have hrt : DifferentiableAt ℝ r t :=
      ((hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le hn).differentiableAt (by norm_num)
    rw [show deriv r' t = deriv r t from (hrt.hasDerivAt.sub_const p₀).deriv, hunit t ht]
  have hκ_eq : frenetCurvature r' =ᶠ[nhds s] frenetCurvature r := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have hrt : ContDiffAt ℝ 2 r t := (hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le hn
    have h := frenetCurvature_rigidMotion (LinearIsometry.id : ℝ³ →ₗᵢ[ℝ] ℝ³) (-p₀) hrt
    simpa [r', sub_eq_add_neg] using h
  have hψ_eq : fundamentalPsi r' a =ᶠ[nhds s] fundamentalPsi r a := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have hrt : DifferentiableAt ℝ r t :=
      ((hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le hn).differentiableAt (by norm_num)
    exact fundamentalPsi_sub_const hrt
  exact ⟨hcyl', hr', hunit', hκ_eq, hψ_eq⟩

private lemma frenetTorsion_sub_const_eq {r : ℝ → ℝ³} {p₀ : ℝ³} {t : ℝ}
    (hr : ContDiffAt ℝ 3 r t) (hreg : deriv r t ≠ 0) (hacc : curveNormalAccel r t ≠ 0) :
    frenetTorsion (fun u ↦ r u - p₀) t = frenetTorsion r t := by
  have h := frenetTorsion_rigidMotion_of_det_one
    (ρ := LinearIsometryEquiv.refl ℝ ℝ³) (by simp) (-p₀) hr hreg hacc
  simpa [sub_eq_add_neg] using h

/-- Translation-invariant `sq_deriv_fundamentalPsi_eq` on `circularCylinderAt p₀ a ρ`. -/
theorem sq_deriv_fundamentalPsi_eq_of_mem_circularCylinderAt {r : ℝ → ℝ³} {p₀ a : ℝ³}
    {ρ c d s : ℝ} (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d)
    (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 2 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    ρ ^ 2 * deriv (fundamentalPsi r a) s ^ 2 =
      4 * (ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r a s ^ 2) *
        fundamentalPsi r a s * (1 - fundamentalPsi r a s) := by
  obtain ⟨hcyl', hr', hunit', hκ_eq, hψ_eq⟩ := translate_cylinder_data le_rfl hs hcyl hr hunit
  have h := sq_deriv_fundamentalPsi_eq ha hs hcyl' hr' hunit' (by rwa [hκ_eq.self_of_nhds])
  rwa [hκ_eq.self_of_nhds, hψ_eq.self_of_nhds, hψ_eq.deriv_eq] at h

/-- Translation-invariant upper bound $\psi^2 \le \rho^2 \kappa^2$ on `circularCylinderAt`. -/
theorem fundamentalPsi_sq_le_of_mem_circularCylinderAt {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 2 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    fundamentalPsi r a s ^ 2 ≤ ρ ^ 2 * frenetCurvature r s ^ 2 := by
  obtain ⟨hcyl', hr', hunit', hκ_eq, hψ_eq⟩ := translate_cylinder_data le_rfl hs hcyl hr hunit
  have h := fundamentalPsi_sq_le ha hs hcyl' hr' hunit' (by rwa [hκ_eq.self_of_nhds])
  rwa [hκ_eq.self_of_nhds, hψ_eq.self_of_nhds] at h

/-- Translation-invariant `cylindricalPsiSqODE` for a curve on `circularCylinderAt p₀ a ρ`. -/
theorem fundamentalPsi_sq_ode_of_mem_circularCylinderAt {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    cylindricalPsiSqODE ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
      (frenetTorsion r s) (fundamentalPsi r a s) (deriv (fundamentalPsi r a) s) := by
  obtain ⟨hcyl', hr', hunit', hκ_eq, hψ_eq⟩ :=
    translate_cylinder_data (by norm_num) hs hcyl hr hunit
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hτ_s := frenetTorsion_sub_const_eq (hr.contDiffAt (isOpen_Ioo.mem_nhds hs)) hreg hacc
    (p₀ := p₀)
  have hode := fundamentalPsi_sq_ode ha hs hcyl' hr' hunit' (by rwa [hκ_eq.self_of_nhds])
  rwa [hκ_eq.self_of_nhds, hκ_eq.deriv_eq, hψ_eq.self_of_nhds, hψ_eq.deriv_eq, hτ_s] at hode

/-- Translation-invariant `cylindricalPsiSignODE` for a curve on `circularCylinderAt p₀ a ρ`. -/
theorem fundamentalPsi_sign_ode_of_mem_circularCylinderAt {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    cylindricalPsiSignODE ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
      (frenetTorsion r s) (fundamentalPsi r a s) (deriv (fundamentalPsi r a) s) :=
  (fundamentalPsi_sq_ode_of_mem_circularCylinderAt ha hs hcyl hr hunit hκ).toSignODE hκ.ne'
    (fundamentalPsi_sq_le_of_mem_circularCylinderAt ha hs hcyl (hr.of_le (by norm_num)) hunit hκ)

private lemma secondDeriv_fundamentalPsi_branch {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s σ : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : ∀ t ∈ Ioo c d, 0 < frenetCurvature r t)
    (hlt : fundamentalPsi r a s ^ 2 < ρ ^ 2 * frenetCurvature r s ^ 2)
    (hσ : σ = 1 ∨ σ = -1)
    (hbranch : 3 * frenetCurvature r s * deriv (fundamentalPsi r a) s -
        2 * fundamentalPsi r a s * deriv (frenetCurvature r) s =
      σ * (2 * frenetCurvature r s * frenetTorsion r s *
        √(ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r a s ^ 2)))
    (hτ : frenetTorsion r s ≠ 0) :
    let κ := frenetCurvature r s
    let κ' := deriv (frenetCurvature r) s
    let κ'' := deriv (deriv (frenetCurvature r)) s
    let τ := frenetTorsion r s
    let τ' := deriv (frenetTorsion r) s
    let ψ := fundamentalPsi r a s
    let P := √(ρ ^ 2 * κ ^ 2 - ψ ^ 2)
    deriv (deriv (fundamentalPsi r a)) s =
      2 * (5 * ρ ^ 2 * κ ^ 3 * (σ * τ) * κ' - ψ * κ' ^ 2 * P -
          κ * ψ * (4 * (σ * τ) * ψ * κ' - 3 * κ'' * P) -
          κ ^ 2 * ψ * (2 * τ ^ 2 * P + 3 * ψ * (σ * τ')) +
          3 * ρ ^ 2 * κ ^ 4 * (σ * τ')) /
        (9 * κ ^ 2 * P) := by
  intro κ κ' κ'' τ τ' ψ P
  have hrs : ContDiffAt ℝ 4 r s := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hrs3 : ContDiffAt ℝ 3 r s := hrs.of_le (by norm_num)
  have hus_ev : ∀ᶠ t in nhds s, ‖deriv r t‖ = 1 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hunit
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
  have hκ_has := hasDerivAt_frenetCurvature hrs3 hus_ev (hκ s hs)
  have hκ'_has := hasDerivAt_deriv_frenetCurvature hrs hus_ev (hκ s hs)
  have hτ_has := hasDerivAt_frenetTorsion hrs hreg hacc
  have hψ_cont : ContDiffAt ℝ 2 (fundamentalPsi r a) s := by
    have hd1 : ContDiffAt ℝ 2 (deriv r) s :=
      (hrs.derivWithin (m := 3) (by norm_num)).of_le (by norm_num)
    have hcos_cd : ContDiffAt ℝ 2 (cosAlpha r a) s := by
      refine (hd1.inner ℝ (contDiffAt_const (c := a))).congr_of_eventuallyEq ?_
      filter_upwards [hus_ev] with t ht
      rw [cosAlpha_def, curveTangent_def, ht, inv_one, one_smul]
    exact (contDiffAt_const.sub (hcos_cd.pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ fundamentalPsi_def r a t)
  have hψ_has : HasDerivAt (fundamentalPsi r a) (deriv (fundamentalPsi r a) s) s :=
    (hψ_cont.differentiableAt (by norm_num)).hasDerivAt
  have hψ'_cont : ContinuousAt (deriv (fundamentalPsi r a)) s :=
    (hψ_cont.derivWithin (m := 1) (by norm_num)).continuousAt
  let D : ℝ → ℝ := fun t ↦ 3 * frenetCurvature r t * deriv (fundamentalPsi r a) t -
    2 * fundamentalPsi r a t * deriv (frenetCurvature r) t
  let R : ℝ → ℝ := fun t ↦ 2 * frenetCurvature r t * frenetTorsion r t *
    √(ρ ^ 2 * frenetCurvature r t ^ 2 - fundamentalPsi r a t ^ 2)
  have hD_cont : ContinuousAt D s :=
    ((continuous_const.continuousAt.mul hκ_has.continuousAt).mul hψ'_cont).sub
      ((continuous_const.continuousAt.mul hψ_has.continuousAt).mul hκ'_has.continuousAt)
  have hR_cont : ContinuousAt R s :=
    ((continuous_const.continuousAt.mul hκ_has.continuousAt).mul hτ_has.continuousAt).mul
      (((continuous_const.continuousAt.mul (hκ_has.continuousAt.pow 2)).sub
        (hψ_has.continuousAt.pow 2)).sqrt)
  have hP_pos : 0 < P := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsum_ne : D s + σ * R s ≠ 0 := by
    have hRs : R s ≠ 0 := by
      dsimp [R]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (hκ s hs).ne') hτ) hP_pos.ne'
    have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    change D s + σ * R s ≠ 0; rw [show D s = σ * R s from hbranch]
    intro h0; exact hRs (mul_left_cancel₀ hσne (by linarith))
  have hD_eq : D =ᶠ[nhds s] fun t ↦ σ * R t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs,
      (hD_cont.add (continuous_const.continuousAt.mul hR_cont)).eventually_ne hsum_ne]
      with t ht hne
    have hsq := fundamentalPsi_sq_ode ha ht hcyl (hr.of_le (by norm_num)) hunit (hκ t ht)
    rw [cylindricalPsiSqODE_def] at hsq
    have hle := fundamentalPsi_sq_le ha ht hcyl (hr.of_le (by norm_num)) hunit (hκ t ht)
    have hDR : D t ^ 2 = R t ^ 2 := by
      dsimp [D, R]; rw [hsq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hle)]; ring
    have hfac : (D t - σ * R t) * (D t + σ * R t) = 0 := by
      calc (D t - σ * R t) * (D t + σ * R t) = D t ^ 2 - σ ^ 2 * R t ^ 2 := by ring
        _ = 0 := by rw [hσ2, one_mul, hDR, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  have hψ'_ev : deriv (fundamentalPsi r a) =ᶠ[nhds s] fun t ↦
      (2 / 3 : ℝ) * (fundamentalPsi r a t * deriv (frenetCurvature r) t / frenetCurvature r t +
        σ * frenetTorsion r t *
          √(ρ ^ 2 * frenetCurvature r t ^ 2 - fundamentalPsi r a t ^ 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs, hD_eq] with t ht hDt
    have hκt : frenetCurvature r t ≠ 0 := (hκ t ht).ne'
    have hDt' : D t = σ * R t := hDt
    dsimp [D, R] at hDt'
    calc deriv (fundamentalPsi r a) t
      _ = (3 * frenetCurvature r t * deriv (fundamentalPsi r a) t) /
            (3 * frenetCurvature r t) := by field_simp [hκt]
      _ = (2 * fundamentalPsi r a t * deriv (frenetCurvature r) t +
            σ * (2 * frenetCurvature r t * frenetTorsion r t *
              √(ρ ^ 2 * frenetCurvature r t ^ 2 - fundamentalPsi r a t ^ 2))) /
            (3 * frenetCurvature r t) := by congr 1; linarith
      _ = _ := by field_simp [hκt]
  have hrad_has : HasDerivAt
      (fun t ↦ √(ρ ^ 2 * frenetCurvature r t ^ 2 - fundamentalPsi r a t ^ 2))
      ((2 * ρ ^ 2 * κ * κ' - 2 * ψ * deriv (fundamentalPsi r a) s) / (2 * P)) s := by
    have hin := ((hκ_has.pow 2).const_mul (ρ ^ 2)).sub (hψ_has.pow 2)
    refine (hin.sqrt (sub_pos.mpr hlt).ne').congr_deriv ?_
    change (ρ ^ 2 * (2 * κ ^ (2 - 1) * κ') - 2 * ψ ^ (2 - 1) * deriv (fundamentalPsi r a) s) /
        (2 * P) = _
    norm_num; ring
  have hquot_has : HasDerivAt
      (fun t ↦ fundamentalPsi r a t * deriv (frenetCurvature r) t / frenetCurvature r t)
      (((deriv (fundamentalPsi r a) s * κ' + ψ * κ'') * κ - ψ * κ' * κ') / κ ^ 2) s :=
    (hψ_has.mul hκ'_has).div hκ_has (hκ s hs).ne'
  have hψ''_has : HasDerivAt (deriv (fundamentalPsi r a))
      ((2 / 3 : ℝ) * ((((deriv (fundamentalPsi r a) s * κ' + ψ * κ'') * κ - ψ * κ' * κ') /
          κ ^ 2) +
        (σ * τ' * P +
          σ * τ * ((2 * ρ ^ 2 * κ * κ' - 2 * ψ * deriv (fundamentalPsi r a) s) / (2 * P))))) s :=
    (((hquot_has.add ((hτ_has.const_mul σ).mul hrad_has)).const_mul
      (2 / 3 : ℝ)).congr_of_eventuallyEq hψ'_ev)
  rw [hψ''_has.deriv]
  have hψ's : deriv (fundamentalPsi r a) s = (2 / 3 : ℝ) * (ψ * κ' / κ + σ * τ * P) := by
    have hκs : κ ≠ 0 := (hκ s hs).ne'
    calc deriv (fundamentalPsi r a) s
      _ = (3 * κ * deriv (fundamentalPsi r a) s) / (3 * κ) := by field_simp [hκs]
      _ = (2 * ψ * κ' + σ * (2 * κ * τ * P)) / (3 * κ) := by congr 1; linarith [hbranch]
      _ = _ := by field_simp [hκs]
  have hP2 : (√(ρ ^ 2 * κ ^ 2 - ψ ^ 2)) ^ 2 = ρ ^ 2 * κ ^ 2 - ψ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hlt.le)
  have hκs : κ ≠ 0 := (hκ s hs).ne'
  have hPs : P ≠ 0 := hP_pos.ne'
  rw [hψ's]; field_simp [hκs, hPs]
  dsimp only [P]
  ring_nf; rw [hP2, hσ2]; ring

/-- Second derivative of $\psi$ when $\psi(s)^2 < \rho^2 \kappa(s)^2$ and $\tau(s) \neq 0$. -/
theorem secondDeriv_fundamentalPsi {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : ∀ t ∈ Ioo c d, 0 < frenetCurvature r t)
    (hlt : fundamentalPsi r a s ^ 2 < ρ ^ 2 * frenetCurvature r s ^ 2)
    (hτ : frenetTorsion r s ≠ 0) :
    let κ := frenetCurvature r s
    let κ' := deriv (frenetCurvature r) s
    let κ'' := deriv (deriv (frenetCurvature r)) s
    let τ := frenetTorsion r s
    let τ' := deriv (frenetTorsion r) s
    let ψ := fundamentalPsi r a s
    let P := √(ρ ^ 2 * κ ^ 2 - ψ ^ 2)
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      deriv (deriv (fundamentalPsi r a)) s =
        2 * (5 * ρ ^ 2 * κ ^ 3 * (σ * τ) * κ' - ψ * κ' ^ 2 * P -
            κ * ψ * (4 * (σ * τ) * ψ * κ' - 3 * κ'' * P) -
            κ ^ 2 * ψ * (2 * τ ^ 2 * P + 3 * ψ * (σ * τ')) +
            3 * ρ ^ 2 * κ ^ 4 * (σ * τ')) /
          (9 * κ ^ 2 * P) := by
  have hsq := fundamentalPsi_sq_ode ha hs hcyl (hr.of_le (by norm_num)) hunit (hκ s hs)
  rw [cylindricalPsiSqODE_def] at hsq
  have hsq' : (3 * frenetCurvature r s * deriv (fundamentalPsi r a) s -
      2 * fundamentalPsi r a s * deriv (frenetCurvature r) s) ^ 2 =
      (2 * frenetCurvature r s * frenetTorsion r s *
        √(ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r a s ^ 2)) ^ 2 := by
    rw [hsq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hlt.le)]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
  · exact ⟨1, Or.inl rfl, secondDeriv_fundamentalPsi_branch ha hs hcyl hr hunit hκ hlt
      (Or.inl rfl) (by simpa using hpos) hτ⟩
  · exact ⟨-1, Or.inr rfl, secondDeriv_fundamentalPsi_branch ha hs hcyl hr hunit hκ hlt
      (Or.inr rfl) (by simpa using hneg) hτ⟩

/-- Purely algebraic elimination of $\psi'$ between the squared identity and first-order ODE
yielding the degree-$8$ compatibility polynomial vanishing condition. -/
lemma eval_cylindricalPoly_eq_zero_of_sq_identities {ρ κ κ' τ ψ ψ' : ℝ}
    (hsq : ρ ^ 2 * ψ' ^ 2 = 4 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2) * ψ * (1 - ψ))
    (hode : cylindricalPsiSqODE ρ κ κ' τ ψ ψ') :
    (cylindricalPoly ρ κ κ' τ).eval ψ = 0 := by
  rw [cylindricalPsiSqODE_def] at hode
  have h12 : 12 * ρ ^ 2 * κ * ψ * κ' * ψ' =
      4 * (ρ ^ 2 * ψ ^ 2 * κ' ^ 2 -
        κ ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2) * (ρ ^ 2 * τ ^ 2 + 9 * ψ * (ψ - 1))) := by
    linear_combination -ρ ^ 2 * hode + 9 * κ ^ 2 * hsq
  have h12sq := congrArg (· ^ 2) h12
  have hlhs : (12 * ρ ^ 2 * κ * ψ * κ' * ψ') ^ 2 =
      144 * ρ ^ 2 * κ ^ 2 * ψ ^ 2 * κ' ^ 2 * (ρ ^ 2 * ψ' ^ 2) := by ring
  rw [hlhs, hsq] at h12sq
  rw [eval_cylindricalPoly]; linarith

/-- Vanishing of the degree-$8$ compatibility polynomial at $\psi(s)$. -/
theorem eval_fundamentalPsi_cylindricalPoly_eq_zero {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    (cylindricalPoly ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
      (frenetTorsion r s)).eval (fundamentalPsi r a s) = 0 :=
  eval_cylindricalPoly_eq_zero_of_sq_identities
    (sq_deriv_fundamentalPsi_eq ha hs hcyl (hr.of_le (by norm_num)) hunit hκ)
    (fundamentalPsi_sq_ode ha hs hcyl hr hunit hκ)

/-- Translation-invariant degree-$8$ compatibility polynomial vanishing for `circularCylinderAt`. -/
theorem eval_fundamentalPsi_cylindricalPoly_eq_zero_of_mem_circularCylinderAt
    {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    (cylindricalPoly ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
      (frenetTorsion r s)).eval (fundamentalPsi r a s) = 0 :=
  eval_cylindricalPoly_eq_zero_of_sq_identities
    (sq_deriv_fundamentalPsi_eq_of_mem_circularCylinderAt ha hs hcyl
      (hr.of_le (by norm_num)) hunit hκ)
    (fundamentalPsi_sq_ode_of_mem_circularCylinderAt ha hs hcyl hr hunit hκ)

/-! ### Resultant Elimination Theorem (`Theorem \ref{t1}` / `\eqref{e1}`) -/

private lemma natDegree_cylindricalPoly_le (ρ κ κ' τ : ℝ) :
    (cylindricalPoly ρ κ κ' τ).natDegree ≤ 8 := by
  rw [cylindricalPoly_def]; compute_degree!

private lemma natDegree_cylindricalDiffPoly_le (ρ κ κ' κ'' τ τ' : ℝ) :
    (cylindricalDiffPoly ρ κ κ' κ'' τ τ').natDegree ≤ 16 := by
  set P := cylindricalPoly ρ κ κ' τ
  set Pt := cylindricalPolyArcDeriv ρ κ κ' κ'' τ τ'
  have hP8 : P.natDegree ≤ 8 := natDegree_cylindricalPoly_le ρ κ κ' τ
  have hPd7 : P.derivative.natDegree ≤ 7 := le_trans (natDegree_derivative_le (p := P)) (by omega)
  have hPt8 : Pt.natDegree ≤ 8 := by
    dsimp only [Pt]
    rw [cylindricalPolyArcDeriv_def]
    refine natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)
  have hCX1 : (C (2 * κ') * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
  have hCXd : (C (2 * κ') * X * P.derivative).natDegree ≤ 8 :=
    le_trans (natDegree_mul_le (p := C (2 * κ') * X) (q := P.derivative)) (by omega)
  have hA8 : (C (3 * κ) * Pt + C (2 * κ') * X * P.derivative).natDegree ≤ 8 :=
    le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_C_mul_le _ _) hPt8) hCXd)
  have hA2 : ((C (3 * κ) * Pt + C (2 * κ') * X * P.derivative) ^ 2).natDegree ≤ 16 :=
    le_trans (natDegree_pow_le (p := C (3 * κ) * Pt + C (2 * κ') * X * P.derivative) (n := 2))
      (by omega)
  have hq2 : (C (4 * κ ^ 2 * τ ^ 2) * (C (ρ ^ 2 * κ ^ 2) - X ^ 2) : ℝ[X]).natDegree ≤ 2 := by
    compute_degree!
  have hPd2 : (P.derivative ^ 2).natDegree ≤ 14 :=
    le_trans (natDegree_pow_le (p := P.derivative) (n := 2)) (by omega)
  have hB16 : (C (4 * κ ^ 2 * τ ^ 2) * (C (ρ ^ 2 * κ ^ 2) - X ^ 2) *
      P.derivative ^ 2).natDegree ≤ 16 :=
    le_trans (natDegree_mul_le (p := C (4 * κ ^ 2 * τ ^ 2) * (C (ρ ^ 2 * κ ^ 2) - X ^ 2))
      (q := P.derivative ^ 2)) (add_le_add hq2 hPd2)
  rw [cylindricalDiffPoly_def]
  exact le_trans (natDegree_sub_le _ _) (max_le hA2 hB16)

/-- Arc-length differentiation of $\mathcal{P}(\psi(s))$ along curves
$\kappa, \kappa', \tau, \psi$. -/
theorem hasDerivAt_eval_cylindricalPoly {ρ : ℝ} {κ κ' τ ψ : ℝ → ℝ} {κ'' τ' ψ' s : ℝ}
    (hκ : HasDerivAt κ (κ' s) s) (hκ' : HasDerivAt κ' κ'' s)
    (hτ : HasDerivAt τ τ' s) (hψ : HasDerivAt ψ ψ' s) :
    HasDerivAt (fun t ↦ (cylindricalPoly ρ (κ t) (κ' t) (τ t)).eval (ψ t))
      ((cylindricalPolyArcDeriv ρ (κ s) (κ' s) κ'' (τ s) τ').eval (ψ s) +
        (cylindricalPoly ρ (κ s) (κ' s) (τ s)).derivative.eval (ψ s) * ψ') s := by
  have hd_diff := ((hκ.pow 2).const_mul (ρ ^ 2)).sub (hψ.pow 2)
  have hd_t1 := (((((hκ.pow 2).const_mul (4 * ρ ^ 4)).mul (hτ.pow 2)).mul
    (hψ.pow 2)).mul (hκ'.pow 2)).mul hd_diff
  have hd_a := ((hψ.pow 2).const_mul (ρ ^ 2)).mul (hκ'.pow 2)
  have hd_b2 := ((hτ.pow 2).const_mul (ρ ^ 2)).add ((hψ.const_mul 9).mul (hψ.sub_const 1))
  have hd_all : HasDerivAt (fun t ↦ (cylindricalPoly ρ (κ t) (κ' t) (τ t)).eval (ψ t)) _ s :=
    (hd_t1.sub ((hd_a.add ((hκ.pow 2).mul hd_diff |>.mul hd_b2)).pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
        rw [eval_cylindricalPoly])
  refine hd_all.congr_deriv ?_
  rw [eval_cylindricalPolyArcDeriv, eval_derivative_cylindricalPoly_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cylindricalPolyDerivCoeff_zero,
    cylindricalPolyDerivCoeff_one, cylindricalPolyDerivCoeff_two, cylindricalPolyDerivCoeff_three,
    cylindricalPolyDerivCoeff_four, cylindricalPolyDerivCoeff_five, cylindricalPolyDerivCoeff_six,
    cylindricalPolyDerivCoeff_seven, cylindricalPolyDerivCoeff_eight, cylindricalPolyCoeff_zero,
    cylindricalPolyCoeff_one, cylindricalPolyCoeff_two, cylindricalPolyCoeff_three,
    cylindricalPolyCoeff_four, cylindricalPolyCoeff_five, cylindricalPolyCoeff_six,
    cylindricalPolyCoeff_seven, cylindricalPolyCoeff_eight]
  norm_num; ring

/-- Vanishing of the degree-$16$ differential elimination polynomial `cylindricalDiffPoly` at
$\psi(s)$ for any $C^4$ unit-speed cylindrical curve with $\kappa > 0$. -/
theorem eval_fundamentalPsi_cylindricalDiffPoly_eq_zero {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : ∀ t ∈ Ioo c d, 0 < frenetCurvature r t) :
    (cylindricalDiffPoly ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
      (deriv (deriv (frenetCurvature r)) s) (frenetTorsion r s)
      (deriv (frenetTorsion r) s)).eval (fundamentalPsi r a s) = 0 := by
  have hrs : ContDiffAt ℝ 4 r s := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hus_ev : ∀ᶠ t in nhds s, ‖deriv r t‖ = 1 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hunit
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
  have hψ_has : HasDerivAt (fundamentalPsi r a) (deriv (fundamentalPsi r a) s) s :=
    (hasDerivAt_fundamentalPsi (a := a) (hrs.of_le (by norm_num)) (hunit s hs)).congr_deriv
      (deriv_fundamentalPsi (a := a) (hrs.of_le (by norm_num)) (hunit s hs)).symm
  have hpoly_deriv := hasDerivAt_eval_cylindricalPoly (ρ := ρ)
    (hasDerivAt_frenetCurvature (hrs.of_le (by norm_num)) hus_ev (hκ s hs))
    (hasDerivAt_deriv_frenetCurvature hrs hus_ev (hκ s hs))
    (hasDerivAt_frenetTorsion hrs hreg hacc) hψ_has
  have hev0 : (fun t ↦ (cylindricalPoly ρ (frenetCurvature r t) (deriv (frenetCurvature r) t)
      (frenetTorsion r t)).eval (fundamentalPsi r a t)) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact eval_fundamentalPsi_cylindricalPoly_eq_zero_of_mem_circularCylinderAt ha ht hcyl
      (hr.of_le (by norm_num)) hunit (hκ t ht)
  have hlin : (cylindricalPolyArcDeriv ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
        (deriv (deriv (frenetCurvature r)) s) (frenetTorsion r s)
        (deriv (frenetTorsion r) s)).eval (fundamentalPsi r a s) +
      (cylindricalPoly ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
        (frenetTorsion r s)).derivative.eval (fundamentalPsi r a s) *
        deriv (fundamentalPsi r a) s = 0 :=
    hpoly_deriv.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev0)
  have hode := fundamentalPsi_sq_ode_of_mem_circularCylinderAt ha hs hcyl
    (hr.of_le (by norm_num)) hunit (hκ s hs)
  rw [cylindricalPsiSqODE_def] at hode
  rw [eval_cylindricalDiffPoly]
  set Pt := (cylindricalPolyArcDeriv ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
    (deriv (deriv (frenetCurvature r)) s) (frenetTorsion r s)
    (deriv (frenetTorsion r) s)).eval (fundamentalPsi r a s)
  set Pd := (cylindricalPoly ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
    (frenetTorsion r s)).derivative.eval (fundamentalPsi r a s)
  set κ := frenetCurvature r s
  set κ' := deriv (frenetCurvature r) s
  set ψ := fundamentalPsi r a s
  set ψ' := deriv (fundamentalPsi r a) s
  have hfac : 3 * κ * Pt + 2 * κ' * ψ * Pd = -(Pd * (3 * κ * ψ' - 2 * ψ * κ')) := by
    linear_combination 3 * κ * hlin
  rw [hfac, neg_sq, mul_pow, hode]
  ring

/-- Common-root criterion for Sylvester resultants. -/
theorem resultant_eq_zero_of_common_root {P Q : ℝ[X]} {m n : ℕ} {ψ : ℝ}
    (hPdeg : P.natDegree ≤ m) (hQdeg : Q.natDegree ≤ n) (hm : m ≠ 0 ∨ n ≠ 0)
    (hP : P.eval ψ = 0) (hQ : Q.eval ψ = 0) :
    P.resultant Q m n = 0 := by
  obtain ⟨u, v, _, _, huv⟩ := exists_mul_add_mul_eq_C_resultant P Q hPdeg hQdeg hm
  have hev := congrArg (Polynomial.eval ψ) huv
  simp [hP, hQ] at hev
  exact hev.symm

/-- Necessary resultant ODE condition for any $C^4$ unit-speed curve on a circular cylinder
`circularCylinderAt p₀ a ρ` with $\kappa > 0$: $\kappa$ and $\tau$ satisfy
$\mathcal{E}(\rho, \kappa, \kappa', \kappa'', \tau, \tau') = 0$. -/
theorem theorem1_cylindricalCurve_ode {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d : ℝ}
    (ha : ‖a‖ = 1) (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ : ∀ s ∈ Ioo c d, 0 < frenetCurvature r s) :
    ∀ s ∈ Ioo c d,
      cylindricalElimODE ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
        (deriv (deriv (frenetCurvature r)) s) (frenetTorsion r s)
        (deriv (frenetTorsion r) s) = 0 := fun s hs ↦ by
  rw [cylindricalElimODE_def]
  exact resultant_eq_zero_of_common_root (natDegree_cylindricalPoly_le _ _ _ _)
    (natDegree_cylindricalDiffPoly_le _ _ _ _ _ _) (Or.inl (by norm_num))
    (eval_fundamentalPsi_cylindricalPoly_eq_zero_of_mem_circularCylinderAt ha hs hcyl
      (hr.of_le (by norm_num)) hunit (hκ s hs))
    (eval_fundamentalPsi_cylindricalDiffPoly_eq_zero ha hs hcyl hr hunit hκ)

/-- Origin-centered cylinder specialization of `theorem1_cylindricalCurve_ode`. -/
theorem theorem1_cylindricalCurve_ode_origin {r : ℝ → ℝ³} {a : ℝ³} {ρ c d : ℝ}
    (ha : ‖a‖ = 1) (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ : ∀ s ∈ Ioo c d, 0 < frenetCurvature r s) :
    ∀ s ∈ Ioo c d,
      cylindricalElimODE ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
        (deriv (deriv (frenetCurvature r)) s) (frenetTorsion r s)
        (deriv (frenetTorsion r) s) = 0 :=
  theorem1_cylindricalCurve_ode ha
    (fun s hs ↦ (circularCylinderAt_zero a ρ).symm ▸ hcyl s hs) hr hunit hκ

/-- Witnessed cylindrical characterization: there exists $\psi : \mathbb{R} \to \mathbb{R}$
simultaneously satisfying the degree-$8$ compatibility polynomial, the signed first-order ODE, and
the eliminated resultant ODE on $(c, d)$. -/
theorem theorem1_cylindricalCurve_exists_psi {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d : ℝ}
    (ha : ‖a‖ = 1) (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ : ∀ s ∈ Ioo c d, 0 < frenetCurvature r s) :
    ∃ ψ : ℝ → ℝ, ∀ s ∈ Ioo c d,
      (cylindricalPoly ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
        (frenetTorsion r s)).eval (ψ s) = 0 ∧
      cylindricalPsiSignODE ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
        (frenetTorsion r s) (ψ s) (deriv ψ s) ∧
      cylindricalElimODE ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
        (deriv (deriv (frenetCurvature r)) s) (frenetTorsion r s)
        (deriv (frenetTorsion r) s) = 0 :=
  ⟨fundamentalPsi r a, fun s hs ↦
    ⟨eval_fundamentalPsi_cylindricalPoly_eq_zero_of_mem_circularCylinderAt ha hs hcyl
      (hr.of_le (by norm_num)) hunit (hκ s hs),
     fundamentalPsi_sign_ode_of_mem_circularCylinderAt ha hs hcyl
      (hr.of_le (by norm_num)) hunit (hκ s hs),
     theorem1_cylindricalCurve_ode ha hcyl hr hunit hκ s hs⟩⟩

/-- Product-of-roots elimination identity: if `cylindricalPoly` splits over roots
$\psi_1, \dots, \psi_8$ and a root $\psi_0$ satisfies `cylindricalPsiSqODE`, the product of the
first-order ODE residuals over all $8$ roots vanishes. -/
theorem prod_roots_cylindricalPsiSqODE_eq_zero {ρ κ κ' τ ψ₀ ψ₀' : ℝ} {ψ ψ' : Fin 8 → ℝ}
    (hκ : κ ≠ 0)
    (hsplit : cylindricalPoly ρ κ κ' τ = C (-(81 * κ ^ 4)) * ∏ i : Fin 8, (X - C (ψ i)))
    (hroot : (cylindricalPoly ρ κ κ' τ).eval ψ₀ = 0)
    (hode : cylindricalPsiSqODE ρ κ κ' τ ψ₀ ψ₀')
    (hψ' : ∀ i : Fin 8, ψ i = ψ₀ → ψ' i = ψ₀') :
    ∏ i : Fin 8, ((3 * κ * ψ' i - 2 * ψ i * κ') ^ 2 -
      4 * κ ^ 2 * τ ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ i ^ 2)) = 0 := by
  have hev := congrArg (Polynomial.eval ψ₀) hsplit
  rw [hroot, eval_mul, eval_C, eval_prod] at hev
  have hc0 : -(81 * κ ^ 4) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 4 hκ))
  have hprod0 : ∏ i : Fin 8, (ψ₀ - ψ i) = 0 := by
    have h1 := (mul_eq_zero.mp hev.symm).resolve_left hc0
    simp only [eval_sub, eval_X, eval_C] at h1
    exact h1
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hpsi_eq : ψ i = ψ₀ := (sub_eq_zero.mp hi).symm
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hpsi_eq, hψ' i hpsi_eq]
  rw [cylindricalPsiSqODE_def] at hode; linarith

end Papers.arxiv_2605_13022
