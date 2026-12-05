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
public import Papers.arxiv_2605_13022.FrenetCharacterization
public import Papers.arxiv_2605_13022.ExactTorsion
public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import PaperLib.Geometry.DifferentialGeometry.Lancret

import Papers.arxiv_2605_13022.FrenetFrame
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Special Classes of Cylindrical Curves: Circular Helices, Lancret Curves, and Constant Curvature

This module formalizes Section 3 of the paper:

1. Circular helices (`Proposition \ref{prop3.1}`, `\eqref{pk}`): any unit-speed $C^3$ cylindrical
   curve of constant nonzero curvature $\kappa_0 > 0$ and constant nonzero torsion $\tau_0 \neq 0$
   has constant $\psi = \kappa_0^2 / (\kappa_0^2 + \tau_0^2)$ and cylinder radius
   $\rho = \kappa_0 / (\kappa_0^2 + \tau_0^2)$, witnessed explicitly by
   `InnerProductGeometry.unitSpeedHelix`.
2. Generalized helices / Lancret curves (`\eqref{l1}`, `\eqref{l2}`): the first-order signed ODE
   and algebraic polynomial relation when $\tau = a \kappa$, combined with Lancret's theorem
   `InnerProductGeometry.isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const`.
3. Constant curvature (`Theorem \ref{t2}`, `\eqref{eqs}`): a unit-speed $C^4$ cylindrical curve of
   constant nonzero curvature $\kappa_0 > 0$ is either rigid-motion congruent to a circular helix
   (`InnerProductGeometry.unitSpeedHelix`) or has nonconstant torsion bounded by
   $|\tau| \le 3 / (2\rho)$ satisfying `\eqref{eqs}`.
4. Bridge theorems into `Corollary \ref{eq26}` (`elliptic_integral_of_constCurvatureTorsionODE`)
   and `Corollary \ref{cor34}` (`cor34_torsion_eq_of_sqODE`, `cor34_torsion_eq_of_eqs`), plus
   concrete joint non-vacuity checks on `uIcc 0 (1 / 10)`.

## Main declarations

- `Papers.«arxiv-2605.13022».proposition31_circularHelix_radius`,
  `Papers.«arxiv-2605.13022».unitSpeedHelix_mem_circularCylinder`,
  `Papers.«arxiv-2605.13022».unitSpeedHelix_cylindrical_witness`:
  radius formula for cylindrical circular helices and explicit `unitSpeedHelix` witnesses.
- `Papers.«arxiv-2605.13022».lancretCurve_cylindricalPsiSignODE`,
  `Papers.«arxiv-2605.13022».lancretCurve_cylindricalPoly_eq`,
  `Papers.«arxiv-2605.13022».isGeneralizedHelixOn_cylindrical_eq`:
  necessary cylindrical equations for generalized helices (Lancret curves).
- `Papers.«arxiv-2605.13022».theorem2_constCurvature_cylindricalCurve`:
  constant-curvature dichotomy between circular helices and the torsion ODE `\eqref{eqs}`.
- `Papers.«arxiv-2605.13022».theorem2_to_elliptic_integral`,
  `Papers.«arxiv-2605.13022».theorem2_to_cor34`,
  `Papers.«arxiv-2605.13022».cor34TorsionSigned_satisfies_elliptic_hypotheses`,
  `Papers.«arxiv-2605.13022».cor34TorsionSigned_eqs_satisfies_elliptic_hypotheses`:
  single-branch bridges to elliptic integrals and exact $\kappa_0 = 1/\rho$ solutions, plus
  joint non-vacuity witnesses.

## Source correspondence

- `Proposition \ref{prop3.1}` / `\eqref{pk}` (`cylindrical-curve-revised.tex:382-393`):
  `proposition31_circularHelix_radius`, `unitSpeedHelix_mem_circularCylinder`,
  `unitSpeedHelix_cylindrical_witness`.
- Generalized helices `\eqref{l1}`, `\eqref{l2}` (`cylindrical-curve-revised.tex:398-407`):
  `lancretCurve_cylindricalPsiSignODE`, `lancretCurve_cylindricalPoly_eq`,
  `isGeneralizedHelixOn_cylindrical_eq`.
- `Theorem \ref{t2}` / `\eqref{eqs}` (`cylindrical-curve-revised.tex:421-456`):
  `theorem2_constCurvature_cylindricalCurve`.
- Bridges to `Corollary \ref{eq26}` and `Corollary \ref{cor34}`
  (`cylindrical-curve-revised.tex:458-523`):
  `theorem2_to_elliptic_integral`, `theorem2_to_cor34`,
  `cor34TorsionSigned_satisfies_elliptic_hypotheses`,
  `cor34TorsionSigned_eqs_satisfies_elliptic_hypotheses`.
-/

public section

open InnerProductGeometry Polynomial Set Real
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2605_13022

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Auxiliary Lemmas on Regularity, Connectedness, and Helices -/

private lemma nine_sub_four_mul_sq_pos {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : |τ| < 3 / (2 * ρ)) :
    0 < 9 - 4 * ρ ^ 2 * τ ^ 2 := by
  have h0 : 0 < 3 / (2 * ρ) := by positivity
  have h1 : τ ^ 2 < (3 / (2 * ρ)) ^ 2 := by
    rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg τ]) hτ
  have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 4 * ρ ^ 2)
  have h3 : 4 * ρ ^ 2 * (3 / (2 * ρ)) ^ 2 = 9 := by field_simp [hρ.ne']; ring
  linarith

private lemma fundamentalPsi_nonneg_and_le_one {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (ha : ‖a‖ = 1) (hunit : ‖deriv r s‖ = 1) :
    0 ≤ fundamentalPsi r a s ∧ fundamentalPsi r a s ≤ 1 := by
  have hreg : deriv r s ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  have hcs : |⟪curveTangent r s, a⟫| ≤ 1 := by
    calc |⟪curveTangent r s, a⟫|
      _ ≤ ‖curveTangent r s‖ * ‖a‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [norm_curveTangent hreg, ha, mul_one]
  have hsq : ⟪curveTangent r s, a⟫ ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ⟪curveTangent r s, a⟫]
  rw [fundamentalPsi_eq]
  exact ⟨by linarith, by linarith [sq_nonneg ⟪curveTangent r s, a⟫]⟩

private lemma continuousOn_fundamentalPsi {r : ℝ → ℝ³} {a : ℝ³} {c d : ℝ}
    (hr : ContDiffOn ℝ 2 r (Ioo c d)) (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1) :
    ContinuousOn (fundamentalPsi r a) (Ioo c d) := fun s hs ↦
  (hasDerivAt_fundamentalPsi (hr.contDiffAt (isOpen_Ioo.mem_nhds hs))
    (hunit s hs)).continuousAt.continuousWithinAt

private lemma const_on_Ioo_of_continuousOn_finite_range {f : ℝ → ℝ} {c d : ℝ}
    (hf : ContinuousOn f (Ioo c d)) (S : Set ℝ) (hS : S.Finite)
    (himg : ∀ t ∈ Ioo c d, f t ∈ S) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo c d) (hs₂ : s₂ ∈ Ioo c d) :
    f s₁ = f s₂ := by
  by_contra hne
  have hsub : uIcc s₁ s₂ ⊆ Ioo c d := ordConnected_Ioo.uIcc_subset hs₁ hs₂
  have himg_sub : uIcc (f s₁) (f s₂) ⊆ S := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc (hf.mono hsub) hy
    exact himg t (hsub ht)
  have hinf := Icc_infinite (min_lt_max.mpr hne)
  exact hinf (hS.subset (by simpa [uIcc] using himg_sub))

private lemma frenetTorsion_continuousAt_of_constCurv {r : ℝ → ℝ³} {c d κ₀ s : ℝ}
    (hs : s ∈ Ioo c d) (hr : ContDiffOn ℝ 4 r (Ioo c d))
    (hκ₀ : 0 < κ₀) (hκ : ∀ t ∈ Ioo c d, frenetCurvature r t = κ₀) :
    ContinuousAt (frenetTorsion r) s ∧
      HasDerivAt (frenetTorsion r) (deriv (frenetTorsion r) s) s ∧
      ContinuousAt (deriv (frenetTorsion r)) s := by
  have hrs := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (by rw [hκ s hs]; exact hκ₀)
  have hc1 := contDiffAt_frenetTorsion hrs hreg hacc
  have hderiv := hasDerivAt_frenetTorsion hrs hreg hacc
  have hc0 : ContinuousAt (deriv (frenetTorsion r)) s := by
    simpa only [derivWithin_univ] using (hc1.derivWithin (m := 0) (by norm_num)).continuousAt
  exact ⟨hderiv.continuousAt, hderiv, hc0⟩

private lemma constCurvature_constTorsion_helix {r : ℝ → ℝ³} {c d κ₀ τ₀ : ℝ}
    (hr : ContDiffOn ℝ 3 r (Ioo c d)) (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ₀ : 0 < κ₀) (hκ : ∀ s ∈ Ioo c d, frenetCurvature r s = κ₀)
    (hτ : ∀ s ∈ Ioo c d, frenetTorsion r s = τ₀) :
    ∀ s₀ ∈ Ioo c d, ∃ (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (v : ℝ³),
      R.toLinearMap.det = 1 ∧ ∀ s ∈ Ioo c d, r s = R (unitSpeedHelix κ₀ τ₀ s) + v := by
  intro s₀ hs₀
  obtain ⟨⟨R, v⟩, ⟨hdet, heq⟩, _⟩ :=
    existsUnique_rigidMotion_of_frenet_eqOn_Ioo hs₀
      (contDiff_unitSpeedHelix κ₀ τ₀).contDiffOn hr
      (fun s _ ↦ norm_deriv_unitSpeedHelix (by positivity) s) hunit
      (fun s _ ↦ by rw [frenetCurvature_unitSpeedHelix hκ₀ τ₀ s]; exact hκ₀)
      (fun s hs ↦ by rw [frenetCurvature_unitSpeedHelix hκ₀ τ₀ s, hκ s hs])
      (fun s hs ↦ by rw [frenetTorsion_unitSpeedHelix hκ₀ τ₀ s, hτ s hs])
  exact ⟨R, v, hdet, heq⟩

/-! ### Circular Helices on Circular Cylinders -/

/-- Radius and angle characterization of circular helices lying on a circular cylinder:
a $C^3$ unit-speed curve of constant curvature $\kappa_0 > 0$ and constant torsion $\tau_0 \neq 0$
on a circular cylinder of radius $\rho > 0$ satisfies
$\psi(s) = \kappa_0^2 / (\kappa_0^2 + \tau_0^2)$ and $\rho = \kappa_0 / (\kappa_0^2 + \tau_0^2)$.
-/
theorem proposition31_circularHelix_radius {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d κ₀ τ₀ : ℝ}
    (hρ : 0 < ρ) (ha : ‖a‖ = 1)
    (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d))
    (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ₀ : 0 < κ₀) (hκ : ∀ s ∈ Ioo c d, frenetCurvature r s = κ₀)
    (hτ₀ : τ₀ ≠ 0) (hτ : ∀ s ∈ Ioo c d, frenetTorsion r s = τ₀)
    (hcd : c < d) :
    (∀ s ∈ Ioo c d, fundamentalPsi r a s = κ₀ ^ 2 / (κ₀ ^ 2 + τ₀ ^ 2)) ∧
      ρ = κ₀ / (κ₀ ^ 2 + τ₀ ^ 2) := by
  let P : ℝ[X] := cylindricalPoly ρ κ₀ 0 τ₀
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hdeg := natDegree_cylindricalPoly (ρ := ρ) (κ' := 0) (τ := τ₀) hκ₀.ne'
    change P.natDegree = 8 at hdeg
    rw [h0, natDegree_zero] at hdeg; norm_num at hdeg
  have hκ'_zero : ∀ s ∈ Ioo c d, deriv (frenetCurvature r) s = 0 := fun s hs ↦ by
    have hev : frenetCurvature r =ᶠ[nhds s] fun _ ↦ κ₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hκ
    rw [hev.deriv_eq, deriv_const]
  have hψ_root : ∀ s ∈ Ioo c d, fundamentalPsi r a s ∈ (P.roots.toFinset : Set ℝ) := fun s hs ↦ by
    have hev := eval_fundamentalPsi_cylindricalPoly_eq_zero_of_mem_circularCylinderAt ha hs hcyl
      hr hunit (by rw [hκ s hs]; exact hκ₀)
    rw [hκ s hs, hκ'_zero s hs, hτ s hs] at hev
    simpa [P] using (mem_roots hP_ne).mpr hev
  have hψ_const : ∀ s₁ ∈ Ioo c d, ∀ s₂ ∈ Ioo c d,
      fundamentalPsi r a s₁ = fundamentalPsi r a s₂ := fun s₁ hs₁ s₂ hs₂ ↦
    const_on_Ioo_of_continuousOn_finite_range
      (continuousOn_fundamentalPsi (hr.of_le (by norm_num)) hunit) _ P.roots.toFinset.finite_toSet
      hψ_root hs₁ hs₂
  let s₀ : ℝ := (c + d) / 2
  have hs₀ : s₀ ∈ Ioo c d := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hψ'_zero : deriv (fundamentalPsi r a) s₀ = 0 := by
    have hev : fundamentalPsi r a =ᶠ[nhds s₀] fun _ ↦ fundamentalPsi r a s₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) fun t ht ↦ hψ_const t ht s₀ hs₀
    rw [hev.deriv_eq, deriv_const]
  have hode := fundamentalPsi_sq_ode_of_mem_circularCylinderAt ha hs₀ hcyl hr hunit
    (by rw [hκ s₀ hs₀]; exact hκ₀)
  rw [cylindricalPsiSqODE_def, hκ s₀ hs₀, hκ'_zero s₀ hs₀, hτ s₀ hs₀, hψ'_zero] at hode
  have hsq_eq : fundamentalPsi r a s₀ ^ 2 = (ρ * κ₀) ^ 2 := by
    have h0 : 4 * κ₀ ^ 2 * τ₀ ^ 2 * (ρ ^ 2 * κ₀ ^ 2 - fundamentalPsi r a s₀ ^ 2) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp h0).resolve_left (by positivity)]
  have hψ_eq_ρκ : fundamentalPsi r a s₀ = ρ * κ₀ :=
    (sq_eq_sq₀ (fundamentalPsi_nonneg_and_le_one (r := r) (s := s₀) ha (hunit s₀ hs₀)).1
      (by positivity)).mp hsq_eq
  have hψ_ne_one : fundamentalPsi r a s₀ ≠ 1 := fun h1 ↦ hτ₀ (by
    rw [← hτ s₀ hs₀]
    exact frenetTorsion_eq_zero_of_fundamentalPsi_eq_one ha hr
      (fun t ht ↦ by rw [hκ t ht]; exact hκ₀)
      (fun t ht ↦ (hψ_const t ht s₀ hs₀).trans h1) s₀ hs₀)
  have hcosα_sq : cosAlpha r a s₀ ^ 2 = 1 - fundamentalPsi r a s₀ := by
    rw [fundamentalPsi_def]; ring
  have hcosβ_zero : ∀ t ∈ Ioo c d, cosBeta r a t = 0 := fun t ht ↦ by
    have hmul := cosAlpha_mul_cosBeta_eq (a := a)
      ((hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
      (hunit t ht) (by rw [hκ t ht]; exact hκ₀.ne')
    have hψ'_t : deriv (fundamentalPsi r a) t = 0 := by
      have hev : fundamentalPsi r a =ᶠ[nhds t] fun _ ↦ fundamentalPsi r a s₀ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ hψ_const u hu s₀ hs₀
      rw [hev.deriv_eq, deriv_const]
    rw [hψ'_t, zero_div, neg_zero] at hmul
    have hcα_ne : cosAlpha r a t ≠ 0 := fun h0 ↦ hψ_ne_one (by
      rw [← hψ_const t ht s₀ hs₀, fundamentalPsi_def, h0, zero_pow two_ne_zero, sub_zero])
    exact (mul_eq_zero.mp hmul).resolve_left hcα_ne
  have hcosβ'_zero : deriv (cosBeta r a) s₀ = 0 := by
    have hev : cosBeta r a =ᶠ[nhds s₀] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hcosβ_zero
    rw [hev.deriv_eq, deriv_const]
  have hcosβ_deriv := (hasDerivAt_cosBeta (a := a) (hr.contDiffAt (isOpen_Ioo.mem_nhds hs₀))
    (hunit s₀ hs₀) (by rw [hκ s₀ hs₀]; exact hκ₀)).deriv
  rw [hcosβ'_zero, hκ s₀ hs₀, hτ s₀ hs₀] at hcosβ_deriv
  have hcosγ_sq : cosGamma r a s₀ ^ 2 = fundamentalPsi r a s₀ := by
    have h1 := cosGamma_sq_eq (r := r) ha (by rw [hκ s₀ hs₀]; exact hκ₀)
    rw [hcosβ_zero s₀ hs₀, zero_pow two_ne_zero, sub_zero, ← fundamentalPsi_def] at h1
    exact h1
  have hsq_ab := congrArg (· ^ 2) (show κ₀ * cosAlpha r a s₀ = τ₀ * cosGamma r a s₀ by linarith)
  rw [mul_pow, mul_pow, hcosα_sq, hcosγ_sq] at hsq_ab
  have hsum_pos : 0 < κ₀ ^ 2 + τ₀ ^ 2 := by positivity
  have hψ_val : fundamentalPsi r a s₀ = κ₀ ^ 2 / (κ₀ ^ 2 + τ₀ ^ 2) :=
    (eq_div_iff hsum_pos.ne').mpr (by linarith)
  have hρ_val : ρ = κ₀ / (κ₀ ^ 2 + τ₀ ^ 2) := by
    have h1 : ρ * κ₀ = κ₀ ^ 2 / (κ₀ ^ 2 + τ₀ ^ 2) := hψ_eq_ρκ.symm.trans hψ_val
    field_simp [hκ₀.ne', hsum_pos.ne'] at h1 ⊢; linarith
  exact ⟨fun s hs ↦ (hψ_const s hs s₀ hs₀).trans hψ_val, hρ_val⟩

/-- The canonical unit-speed helix `InnerProductGeometry.unitSpeedHelix κ₀ τ₀` satisfies the
origin-centered circular cylinder equation around the vertical axis $(0, 0, 1)$ with radius
parameter $\kappa_0 / (\kappa_0^2 + \tau_0^2)$. -/
theorem unitSpeedHelix_mem_circularCylinder (κ₀ τ₀ s : ℝ) :
    unitSpeedHelix κ₀ τ₀ s ∈
      circularCylinder (WithLp.toLp 2 ![0, 0, 1]) (κ₀ / (κ₀ ^ 2 + τ₀ ^ 2)) := by
  rw [mem_circularCylinder_iff, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Fin.isValue, Real.norm_eq_abs, sq_abs,
    unitSpeedHelix_apply_zero, unitSpeedHelix_apply_one, unitSpeedHelix_apply_two]
  have hinner : ⟪unitSpeedHelix κ₀ τ₀ s, WithLp.toLp 2 ![0, 0, 1]⟫ =
      (τ₀ / (κ₀ ^ 2 + τ₀ ^ 2)) * (s * √(κ₀ ^ 2 + τ₀ ^ 2)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      WithLp.ofLp_toLp, Matrix.vec3_dotProduct]
    simp [unitSpeedHelix_apply_two]
  rw [hinner]
  linear_combination
    (κ₀ / (κ₀ ^ 2 + τ₀ ^ 2)) ^ 2 * Real.cos_sq_add_sin_sq (s * √(κ₀ ^ 2 + τ₀ ^ 2))

/-- Explicit verification that `InnerProductGeometry.unitSpeedHelix κ₀ τ₀` witnesses both the
helix radius formula and the eliminated resultant ODE on `(c, d)`. -/
theorem unitSpeedHelix_cylindrical_witness {κ₀ τ₀ c d : ℝ}
    (hκ₀ : 0 < κ₀) (hτ₀ : τ₀ ≠ 0) (hcd : c < d) :
    let a : ℝ³ := WithLp.toLp 2 ![0, 0, 1]
    let ρ : ℝ := κ₀ / (κ₀ ^ 2 + τ₀ ^ 2)
    (∀ s ∈ Ioo c d, fundamentalPsi (unitSpeedHelix κ₀ τ₀) a s = κ₀ ^ 2 / (κ₀ ^ 2 + τ₀ ^ 2)) ∧
      (∀ s ∈ Ioo c d,
        cylindricalElimODE ρ (frenetCurvature (unitSpeedHelix κ₀ τ₀) s)
          (deriv (frenetCurvature (unitSpeedHelix κ₀ τ₀)) s)
          (deriv (deriv (frenetCurvature (unitSpeedHelix κ₀ τ₀))) s)
          (frenetTorsion (unitSpeedHelix κ₀ τ₀) s)
          (deriv (frenetTorsion (unitSpeedHelix κ₀ τ₀)) s) = 0) ∧
      cylindricalElimODE ρ κ₀ 0 0 τ₀ 0 = 0 := by
  intro a ρ
  have ha : ‖a‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [EuclideanSpace.norm_sq_eq]; simp [a, Fin.sum_univ_three])
  have hkt : 0 < κ₀ ^ 2 + τ₀ ^ 2 := by positivity
  have hcyl : ∀ s ∈ Ioo c d, unitSpeedHelix κ₀ τ₀ s ∈ circularCylinderAt 0 a ρ := fun s _ ↦ by
    rw [circularCylinderAt_zero]; exact unitSpeedHelix_mem_circularCylinder κ₀ τ₀ s
  have hr4 : ContDiffOn ℝ 4 (unitSpeedHelix κ₀ τ₀) (Ioo c d) :=
    (contDiff_unitSpeedHelix κ₀ τ₀).contDiffOn
  have hunit : ∀ s ∈ Ioo c d, ‖deriv (unitSpeedHelix κ₀ τ₀) s‖ = 1 := fun s _ ↦
    norm_deriv_unitSpeedHelix hkt s
  have hκ_eq : ∀ s ∈ Ioo c d, frenetCurvature (unitSpeedHelix κ₀ τ₀) s = κ₀ := fun s _ ↦
    frenetCurvature_unitSpeedHelix hκ₀ τ₀ s
  have hτ_eq : ∀ s ∈ Ioo c d, frenetTorsion (unitSpeedHelix κ₀ τ₀) s = τ₀ := fun s _ ↦
    frenetTorsion_unitSpeedHelix hκ₀ τ₀ s
  have hprop := (proposition31_circularHelix_radius (div_pos hκ₀ hkt) ha hcyl
    (hr4.of_le (by norm_num)) hunit hκ₀ hκ_eq hτ₀ hτ_eq hcd).1
  have hthm1 := theorem1_cylindricalCurve_ode ha hcyl hr4 hunit
    (fun s hs ↦ by rw [hκ_eq s hs]; exact hκ₀)
  let s₀ : ℝ := (c + d) / 2
  have h0 := hthm1 s₀ ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hκ_fn : frenetCurvature (unitSpeedHelix κ₀ τ₀) = fun _ ↦ κ₀ :=
    funext fun s ↦ frenetCurvature_unitSpeedHelix hκ₀ τ₀ s
  have hτ_fn : frenetTorsion (unitSpeedHelix κ₀ τ₀) = fun _ ↦ τ₀ :=
    funext fun s ↦ frenetTorsion_unitSpeedHelix hκ₀ τ₀ s
  have hd_κ : deriv (fun _ : ℝ ↦ κ₀) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ κ₀
  rw [hκ_fn, hτ_fn, hd_κ] at h0
  simp only [deriv_const] at h0
  exact ⟨hprop, hthm1, h0⟩

/-! ### Generalized Helices (Lancret Curves) on Circular Cylinders -/

/-- First-order signed ODE for $\psi$ along a cylindrical Lancret curve satisfying
$\tau(s) = a \kappa(s)$. -/
theorem lancretCurve_cylindricalPsiSignODE {r : ℝ → ℝ³} {p₀ u₀ : ℝ³} {ρ c d s a : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hs : s ∈ Ioo c d)
    (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ u₀ ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d))
    (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s)
    (hτ : frenetTorsion r s = a * frenetCurvature r s) :
    fundamentalPsi r u₀ s ^ 2 ≤ ρ ^ 2 * frenetCurvature r s ^ 2 ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        deriv (fundamentalPsi r u₀) s =
          (2 / 3 : ℝ) *
            (fundamentalPsi r u₀ s * deriv (frenetCurvature r) s / frenetCurvature r s +
              σ * a * frenetCurvature r s *
                √(ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r u₀ s ^ 2)) := by
  have hode := fundamentalPsi_sign_ode_of_mem_circularCylinderAt hu₀ hs hcyl hr hunit hκ
  rw [cylindricalPsiSignODE_def, hτ] at hode
  rcases hode with ⟨hle, σ, hσ, heq⟩
  exact ⟨hle, σ, hσ, by rw [heq]; ring⟩

/-- Algebraic compatibility identity for $\psi$ and $\kappa'$ along a cylindrical Lancret curve
satisfying $\tau(s) = a \kappa(s)$. -/
theorem lancretCurve_cylindricalPoly_eq {r : ℝ → ℝ³} {p₀ u₀ : ℝ³} {ρ c d s a : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hs : s ∈ Ioo c d)
    (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ u₀ ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d))
    (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s)
    (hτ : frenetTorsion r s = a * frenetCurvature r s) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      σ * (2 * a * ρ ^ 2 * frenetCurvature r s ^ 2 * fundamentalPsi r u₀ s *
          deriv (frenetCurvature r) s *
          √(ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r u₀ s ^ 2)) =
        ρ ^ 2 * fundamentalPsi r u₀ s ^ 2 * deriv (frenetCurvature r) s ^ 2 +
          frenetCurvature r s ^ 2 *
            (ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r u₀ s ^ 2) *
            (a ^ 2 * ρ ^ 2 * frenetCurvature r s ^ 2 +
              9 * fundamentalPsi r u₀ s * (fundamentalPsi r u₀ s - 1)) := by
  have hev := eval_fundamentalPsi_cylindricalPoly_eq_zero_of_mem_circularCylinderAt
    hu₀ hs hcyl hr hunit hκ
  have hle := fundamentalPsi_sq_le_of_mem_circularCylinderAt hu₀ hs hcyl
    (hr.of_le (by norm_num)) hunit hκ
  rw [hτ, eval_cylindricalPoly] at hev
  set κ := frenetCurvature r s
  set κ' := deriv (frenetCurvature r) s
  set ψ := fundamentalPsi r u₀ s
  set R := √(ρ ^ 2 * κ ^ 2 - ψ ^ 2)
  have hR2 : R ^ 2 = ρ ^ 2 * κ ^ 2 - ψ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hle)
  have hsq : (2 * a * ρ ^ 2 * κ ^ 2 * ψ * κ' * R) ^ 2 =
      (ρ ^ 2 * ψ ^ 2 * κ' ^ 2 +
        κ ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2) * (a ^ 2 * ρ ^ 2 * κ ^ 2 + 9 * ψ * (ψ - 1))) ^ 2 := by
    have hlhs : (2 * a * ρ ^ 2 * κ ^ 2 * ψ * κ' * R) ^ 2 =
        4 * a ^ 2 * ρ ^ 4 * κ ^ 4 * ψ ^ 2 * κ' ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2) := by
      rw [mul_pow, hR2]; ring
    rw [hlhs]; linarith [hev]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; linarith [hneg]⟩

/-- Combination with Lancret's theorem: any $C^3$ unit-speed generalized helix with $\kappa > 0$
on $(c, d)$ lying on `circularCylinderAt p₀ u₀ ρ` admits a constant ratio $a = \tau / \kappa$
satisfying both first-order cylindrical Lancret conditions at every $s \in (c, d)$. -/
theorem isGeneralizedHelixOn_cylindrical_eq {r : ℝ → ℝ³} {p₀ u₀ : ℝ³} {ρ c d : ℝ}
    (hcd : c < d) (hhel : IsGeneralizedHelixOn r (Ioo c d))
    (hu₀ : ‖u₀‖ = 1)
    (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ u₀ ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d))
    (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : ∀ t ∈ Ioo c d, 0 < frenetCurvature r t) :
    ∃ a : ℝ, ∀ s ∈ Ioo c d,
      frenetTorsion r s = a * frenetCurvature r s ∧
      (fundamentalPsi r u₀ s ^ 2 ≤ ρ ^ 2 * frenetCurvature r s ^ 2 ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          deriv (fundamentalPsi r u₀) s =
            (2 / 3 : ℝ) *
              (fundamentalPsi r u₀ s * deriv (frenetCurvature r) s / frenetCurvature r s +
                σ * a * frenetCurvature r s *
                  √(ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r u₀ s ^ 2))) ∧
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        σ * (2 * a * ρ ^ 2 * frenetCurvature r s ^ 2 * fundamentalPsi r u₀ s *
            deriv (frenetCurvature r) s *
            √(ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r u₀ s ^ 2)) =
          ρ ^ 2 * fundamentalPsi r u₀ s ^ 2 * deriv (frenetCurvature r) s ^ 2 +
            frenetCurvature r s ^ 2 *
              (ρ ^ 2 * frenetCurvature r s ^ 2 - fundamentalPsi r u₀ s ^ 2) *
              (a ^ 2 * ρ ^ 2 * frenetCurvature r s ^ 2 +
                9 * fundamentalPsi r u₀ s * (fundamentalPsi r u₀ s - 1))) := by
  obtain ⟨a, ha⟩ := (isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const hcd hr hκ).mp hhel
  refine ⟨a, fun s hs ↦ ?_⟩
  have hτ : frenetTorsion r s = a * frenetCurvature r s :=
    (div_eq_iff (hκ s hs).ne').mp (ha s hs)
  exact ⟨hτ,
    lancretCurve_cylindricalPsiSignODE hu₀ hs hcyl hr hunit (hκ s hs) hτ,
    lancretCurve_cylindricalPoly_eq hu₀ hs hcyl hr hunit (hκ s hs) hτ⟩

/-! ### Curves with Constant Nonzero Curvature -/

private lemma translate_cylinder_Ioo_data {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d κ₀ : ℝ}
    (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d))
    (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ₀ : 0 < κ₀) (hκ : ∀ s ∈ Ioo c d, frenetCurvature r s = κ₀) :
    let r' := fun s ↦ r s - p₀
    (∀ s ∈ Ioo c d, r' s ∈ circularCylinder a ρ) ∧
      ContDiffOn ℝ 4 r' (Ioo c d) ∧ (∀ s ∈ Ioo c d, ‖deriv r' s‖ = 1) ∧
      (∀ s ∈ Ioo c d, frenetCurvature r' s = κ₀) ∧
      (∀ s ∈ Ioo c d, fundamentalPsi r' a s = fundamentalPsi r a s) ∧
      (∀ s ∈ Ioo c d, frenetTorsion r' s = frenetTorsion r s) := by
  intro r'
  refine ⟨fun s hs ↦ sub_mem_circularCylinder_iff.mpr (hcyl s hs),
    hr.sub contDiffOn_const, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hrt := (hr.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
    rw [show deriv r' s = deriv r s from (hrt.hasDerivAt.sub_const p₀).deriv, hunit s hs]
  · intro s hs
    have hrt : ContDiffAt ℝ 2 r s := (hr.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by norm_num)
    rw [← hκ s hs]
    simpa [r', sub_eq_add_neg] using
      frenetCurvature_rigidMotion (LinearIsometry.id : ℝ³ →ₗᵢ[ℝ] ℝ³) (-p₀) hrt
  · intro s hs
    exact fundamentalPsi_sub_const
      ((hr.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num))
  · intro s hs
    have hrt : ContDiffAt ℝ 3 r s := (hr.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by norm_num)
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (by rw [hκ s hs]; exact hκ₀)
    simpa [r', sub_eq_add_neg] using frenetTorsion_rigidMotion_of_det_one
      (ρ := LinearIsometryEquiv.refl ℝ ℝ³) (by simp) (-p₀) hrt hreg hacc

private lemma torsion_eq_zero_of_fundamentalPsi_eq_one_at {r : ℝ → ℝ³} {p₀ a : ℝ³}
    {ρ c d κ₀ s : ℝ} (hρ : 0 < ρ) (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d)
    (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ₀ : 0 < κ₀) (hκ : ∀ t ∈ Ioo c d, frenetCurvature r t = κ₀)
    (hρκ : ρ * κ₀ = 1) (hψ : fundamentalPsi r a s = 1) :
    frenetTorsion r s = 0 := by
  obtain ⟨hcyl', hr', hunit', hκ', hψ', hτ'⟩ :=
    translate_cylinder_Ioo_data hcyl hr hunit hκ₀ hκ
  rw [← hτ' s hs]
  let r' : ℝ → ℝ³ := fun t ↦ r t - p₀
  have hrs4 : ContDiffAt ℝ 4 r' s := hr'.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hrs3 : ContDiffAt ℝ 3 r' s := hrs4.of_le (by norm_num)
  have hrs2 : ContDiffAt ℝ 2 r' s := hrs4.of_le (by norm_num)
  have hrs1 : DifferentiableAt ℝ r' s := hrs4.differentiableAt (by norm_num)
  have hκs : 0 < frenetCurvature r' s := by rw [hκ' s hs]; exact hκ₀
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκs
  have hψ1 : fundamentalPsi r' a s = 1 := by rw [hψ' s hs, hψ]
  have hcαs : cosAlpha r' a s = 0 :=
    sq_eq_zero_iff.mp (by rw [fundamentalPsi_def] at hψ1; linarith)
  have hAs : cylCoeffA r' a s = -ρ := by
    have hA := cylCoeffA_eq_neg_fundamentalPsi_div hs hcyl' (hr'.of_le (by norm_num)) hunit'
      hκs.ne'
    rw [hψ1, hκ' s hs] at hA
    have hinv : 1 / κ₀ = ρ := by field_simp [hκ₀.ne']; linarith
    linarith
  have hBs : cylCoeffB r' a s = 0 := by
    have hAB := cylCoeffA_sq_add_cylCoeffB_sq ha hs hcyl' hrs1 hκs
    rw [hAs, neg_sq] at hAB
    exact sq_eq_zero_iff.mp (by linarith)
  have hcβs : cosBeta r' a s = 0 := by
    have hab := cylCoeffA_mul_cosBeta_add_cylCoeffB_mul_cosGamma ha hs hcyl' hrs1 hκs
    rw [hAs, hBs, zero_mul, add_zero] at hab
    exact (mul_eq_zero.mp hab).resolve_left (neg_ne_zero.mpr hρ.ne')
  have hA_has := hasDerivAt_cylCoeffA hs hcyl' hrs3 (hunit' s hs) hκs
  have hB_has := hasDerivAt_cylCoeffB (a := a) hrs3 (hunit' s hs) hκs
  have hA's : deriv (cylCoeffA r' a) s = 0 := by rw [hA_has.deriv, hBs, hcαs, hcβs]; ring
  have hB's : deriv (cylCoeffB r' a) s = ρ * frenetTorsion r' s := by
    rw [hB_has.deriv, hAs, hcαs]; ring
  have hcα_cd2 : ContDiffAt ℝ 2 (cosAlpha r' a) s := by
    have hd1 : ContDiffAt ℝ 2 (deriv r') s :=
      (hrs4.derivWithin (m := 3) (by norm_num)).of_le (by norm_num)
    refine (hd1.inner ℝ (contDiffAt_const (c := a))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [cosAlpha_def, curveTangent_def, hunit' t ht, inv_one, one_smul]
  have hcα'_diff : DifferentiableAt ℝ (deriv (cosAlpha r' a)) s := by
    simpa only [derivWithin_univ] using
      (hcα_cd2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcα_has0 : HasDerivAt (cosAlpha r' a) 0 s := by
    simpa [hcβs] using hasDerivAt_cosAlpha (a := a) hrs2 (hunit' s hs)
  have hA'_ev : deriv (cylCoeffA r' a) =ᶠ[nhds s]
      fun t ↦ 2 * cosAlpha r' a t * deriv (cosAlpha r' a) t / κ₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have hrt2 : ContDiffAt ℝ 2 r' t :=
      (hr'.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num)
    have hA_ev : cylCoeffA r' a =ᶠ[nhds t] fun u ↦ -(1 - cosAlpha r' a u ^ 2) / κ₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      have hκu : frenetCurvature r' u ≠ 0 := by rw [hκ' u hu]; exact hκ₀.ne'
      have hA := cylCoeffA_eq_neg_fundamentalPsi_div hu hcyl' (hr'.of_le (by norm_num)) hunit' hκu
      rw [hκ' u hu, fundamentalPsi_def] at hA; rw [hA, neg_div]
    have hcα_der := hasDerivAt_cosAlpha (a := a) hrt2 (hunit' t ht)
    have hder := (((hasDerivAt_const t (1 : ℝ)).sub (hcα_der.pow 2)).neg).div_const κ₀
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.pow_apply] at hder
    rw [hA_ev.deriv_eq, hder.deriv, ← hcα_der.deriv]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hA'_has : HasDerivAt (deriv (cylCoeffA r' a)) 0 s := by
    have hmul := ((hcα_has0.const_mul 2).mul hcα'_diff.hasDerivAt).div_const κ₀
    have hA'_ev' : deriv (cylCoeffA r' a) =ᶠ[nhds s]
        fun t ↦ ((fun y ↦ 2 * cosAlpha r' a y) * deriv (cosAlpha r' a)) t / κ₀ := by
      filter_upwards [hA'_ev] with t ht; simpa using ht
    refine (hmul.congr_of_eventuallyEq hA'_ev').congr_deriv ?_
    rw [hcαs]; ring
  have hB'_ev : deriv (cylCoeffB r' a) =ᶠ[nhds s]
      fun t ↦ -frenetTorsion r' t * cylCoeffA r' a t - cosGamma r' a t * cosAlpha r' a t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact (hasDerivAt_cylCoeffB ((hr'.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
      (hunit' t ht) (by rw [hκ' t ht]; exact hκ₀)).deriv
  have hB'_diff : DifferentiableAt ℝ (deriv (cylCoeffB r' a)) s :=
    (((hasDerivAt_frenetTorsion hrs4 hreg hacc).differentiableAt.neg.mul
      hA_has.differentiableAt).sub
      ((hasDerivAt_cosGamma (a := a) hrs3 (hunit' s hs) hκs).differentiableAt.mul
        (hasDerivAt_cosAlpha (a := a) hrs2 (hunit' s hs)).differentiableAt)).congr_of_eventuallyEq
      hB'_ev
  have hprod_ev : (fun t ↦ cylCoeffA r' a t * deriv (cylCoeffA r' a) t +
      cylCoeffB r' a t * deriv (cylCoeffB r' a) t) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact cylCoeffA_mul_deriv_add_cylCoeffB_mul_deriv ha ht hcyl'
      ((hr'.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
      (hunit' t ht) (by rw [hκ' t ht]; exact hκ₀)
  have hprod_der :=
    ((hA_has.mul hA'_has).add (hB_has.mul hB'_diff.hasDerivAt)).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hprod_ev)
  dsimp only [r'] at hA's hBs hB's hAs hcαs hprod_der
  rw [hA's, hBs, hB's, hAs, hcαs] at hprod_der
  have hsq0 : (ρ * frenetTorsion (fun t ↦ r t - p₀) s) ^ 2 = 0 := by linarith
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).resolve_left hρ.ne'

private lemma eval_cylindricalPoly_constCurv {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d κ₀ s : ℝ}
    (hρ : 0 < ρ) (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d)
    (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ₀ : 0 < κ₀) (hκ : ∀ t ∈ Ioo c d, frenetCurvature r t = κ₀) :
    fundamentalPsi r a s = ρ * κ₀ ∨
      ρ ^ 2 * frenetTorsion r s ^ 2 +
        9 * fundamentalPsi r a s * (fundamentalPsi r a s - 1) = 0 := by
  have hκ'_zero : deriv (frenetCurvature r) s = 0 := by
    have hev : frenetCurvature r =ᶠ[nhds s] fun _ ↦ κ₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hκ
    rw [hev.deriv_eq, deriv_const]
  have hev := eval_fundamentalPsi_cylindricalPoly_eq_zero_of_mem_circularCylinderAt ha hs hcyl
    (hr.of_le (by norm_num)) hunit (by rw [hκ s hs]; exact hκ₀)
  rw [hκ s hs, hκ'_zero, eval_cylindricalPoly] at hev
  have h0 : κ₀ ^ 4 * (ρ ^ 2 * κ₀ ^ 2 - fundamentalPsi r a s ^ 2) ^ 2 *
      (ρ ^ 2 * frenetTorsion r s ^ 2 +
        9 * fundamentalPsi r a s * (fundamentalPsi r a s - 1)) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | hsq
  · left
    have h2 : (ρ ^ 2 * κ₀ ^ 2 - fundamentalPsi r a s ^ 2) ^ 2 = 0 :=
      (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 4 hκ₀.ne')
    have h3 : fundamentalPsi r a s ^ 2 = (ρ * κ₀) ^ 2 := by
      linarith [sq_eq_zero_iff.mp h2]
    exact (sq_eq_sq₀ (fundamentalPsi_nonneg_and_le_one (r := r) (s := s) ha (hunit s hs)).1
      (by positivity)).mp h3
  · exact Or.inr (sq_eq_zero_iff.mp hsq)

private lemma torsion_const_on_Ioo_of_psi_eq {r : ℝ → ℝ³} {a : ℝ³} {ρ c d κ₀ u v : ℝ}
    (hρ : 0 < ρ) (ha : ‖a‖ = 1) (hr : ContDiffOn ℝ 4 r (Ioo c d))
    (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1) (hκ₀ : 0 < κ₀)
    (hκ : ∀ t ∈ Ioo c d, frenetCurvature r t = κ₀) (hρκ : ρ * κ₀ ≠ 1)
    (huv : u < v) (hsub : Ioo u v ⊆ Ioo c d)
    (hψ : ∀ t ∈ Ioo u v, fundamentalPsi r a t = ρ * κ₀) :
    ρ * κ₀ < 1 ∧
      (∀ t ∈ Ioo u v, frenetTorsion r t ^ 2 * (ρ * κ₀) = κ₀ ^ 2 * (1 - ρ * κ₀)) ∧
      (∀ t₁ ∈ Ioo u v, ∀ t₂ ∈ Ioo u v, frenetTorsion r t₁ = frenetTorsion r t₂) := by
  let t₀ : ℝ := (u + v) / 2
  have ht₀ : t₀ ∈ Ioo u v := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hlt1 : ρ * κ₀ < 1 := lt_of_le_of_ne (by
    rw [← hψ t₀ ht₀]
    exact (fundamentalPsi_nonneg_and_le_one (r := r) (s := t₀) ha (hunit t₀ (hsub ht₀))).2) hρκ
  have hcβ_eq : ∀ w ∈ Ioo u v, cosBeta r a w = 0 := fun w hw ↦ by
    have hw_cd := hsub hw
    have hψ'_w : deriv (fundamentalPsi r a) w = 0 := by
      have hev : fundamentalPsi r a =ᶠ[nhds w] fun _ ↦ ρ * κ₀ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hw) hψ
      rw [hev.deriv_eq, deriv_const]
    have hmul := cosAlpha_mul_cosBeta_eq (a := a)
      ((hr.contDiffAt (isOpen_Ioo.mem_nhds hw_cd)).of_le (by norm_num))
      (hunit w hw_cd) (by rw [hκ w hw_cd]; exact hκ₀.ne')
    rw [hψ'_w, zero_div, neg_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left fun h0 ↦ by
      have h1 := hψ w hw; rw [fundamentalPsi_def, h0, zero_pow two_ne_zero, sub_zero] at h1
      linarith
  have hsq_rel : ∀ t ∈ Ioo u v,
      frenetTorsion r t ^ 2 * (ρ * κ₀) = κ₀ ^ 2 * (1 - ρ * κ₀) := fun t ht ↦ by
    have ht_cd := hsub ht
    have hcα_sq : cosAlpha r a t ^ 2 = 1 - ρ * κ₀ := by
      have h1 := hψ t ht; rw [fundamentalPsi_def] at h1; linarith
    have hcβ'_zero : deriv (cosBeta r a) t = 0 := by
      have hev : cosBeta r a =ᶠ[nhds t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hcβ_eq
      rw [hev.deriv_eq, deriv_const]
    have hcβ_der := (hasDerivAt_cosBeta (a := a)
      ((hr.contDiffAt (isOpen_Ioo.mem_nhds ht_cd)).of_le (by norm_num))
      (hunit t ht_cd) (by rw [hκ t ht_cd]; exact hκ₀)).deriv
    rw [hcβ'_zero, hκ t ht_cd] at hcβ_der
    have hcγ_sq : cosGamma r a t ^ 2 = ρ * κ₀ := by
      have h1 := cosGamma_sq_eq (r := r) ha (by rw [hκ t ht_cd]; exact hκ₀)
      rw [hcβ_eq t ht, zero_pow two_ne_zero, sub_zero, ← fundamentalPsi_def, hψ t ht] at h1
      exact h1
    have hsq := congrArg (· ^ 2) (show κ₀ * cosAlpha r a t = frenetTorsion r t * cosGamma r a t
      by linarith)
    rw [mul_pow, mul_pow, hcα_sq, hcγ_sq] at hsq
    exact hsq.symm
  have hτ_cont : ContinuousOn (frenetTorsion r) (Ioo u v) := fun t ht ↦
    (frenetTorsion_continuousAt_of_constCurv (hsub ht) hr hκ₀ hκ).1.continuousWithinAt
  have hconst : ∀ t₁ ∈ Ioo u v, ∀ t₂ ∈ Ioo u v, frenetTorsion r t₁ = frenetTorsion r t₂ := by
    intro t₁ ht₁ t₂ ht₂
    by_contra hne
    have h1 := hsq_rel t₁ ht₁
    have hsq_eq : frenetTorsion r t₁ ^ 2 = frenetTorsion r t₂ ^ 2 :=
      mul_right_cancel₀ (mul_pos hρ hκ₀).ne' (h1.trans (hsq_rel t₂ ht₂).symm)
    have hneg := (eq_or_eq_neg_of_sq_eq_sq _ _ hsq_eq).resolve_left hne
    have hpos_sq : 0 < frenetTorsion r t₁ ^ 2 * (ρ * κ₀) := by rw [h1]; positivity
    have hne0 : frenetTorsion r t₁ ≠ 0 := fun h0 ↦ by rw [h0] at hpos_sq; norm_num at hpos_sq
    have h0_mem : (0 : ℝ) ∈ uIcc (frenetTorsion r t₁) (frenetTorsion r t₂) := by
      rw [hneg]
      rcases lt_trichotomy (frenetTorsion r t₂) 0 with hn | hz | hp
      · exact mem_uIcc.mpr (Or.inr ⟨hn.le, by linarith⟩)
      · exact absurd (by rw [hz] at hneg; simpa using hneg) hne0
      · exact mem_uIcc.mpr (Or.inl ⟨by linarith, hp.le⟩)
    have hsub_t := ordConnected_Ioo.uIcc_subset ht₁ ht₂
    obtain ⟨w, hw_mem, hw_val⟩ := intermediate_value_uIcc (hτ_cont.mono hsub_t) h0_mem
    have hw := hsq_rel w (hsub_t hw_mem)
    rw [hw_val] at hw
    have hrhs_pos : 0 < κ₀ ^ 2 * (1 - ρ * κ₀) := mul_pos (sq_pos_of_pos hκ₀) (sub_pos.mpr hlt1)
    linarith
  exact ⟨hlt1, hsq_rel, hconst⟩

private lemma constCurvature_constTorsion_of_factor_ne_zero {r : ℝ → ℝ³} {p₀ a : ℝ³}
    {ρ c d κ₀ s₁ : ℝ} (hρ : 0 < ρ) (ha : ‖a‖ = 1)
    (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ₀ : 0 < κ₀) (hκ : ∀ t ∈ Ioo c d, frenetCurvature r t = κ₀)
    (hρκ : ρ * κ₀ ≠ 1) (hs₁ : s₁ ∈ Ioo c d)
    (hQ₁ : ρ ^ 2 * frenetTorsion r s₁ ^ 2 +
      9 * fundamentalPsi r a s₁ * (fundamentalPsi r a s₁ - 1) ≠ 0) :
    ∃ τ₀ : ℝ, ∀ s ∈ Ioo c d, frenetTorsion r s = τ₀ := by
  let ψ := fundamentalPsi r a
  let τ := frenetTorsion r
  let Q : ℝ → ℝ := fun t ↦ ρ ^ 2 * τ t ^ 2 + 9 * ψ t * (ψ t - 1)
  have hQ_cont : ∀ t ∈ Ioo c d, ContinuousAt Q t := fun t ht ↦ by
    have hψc := (hasDerivAt_fundamentalPsi (a := a)
      ((hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num)) (hunit t ht)).continuousAt
    have hτc := (frenetTorsion_continuousAt_of_constCurv ht hr hκ₀ hκ).1
    exact (continuousAt_const.mul (hτc.pow 2)).add
      ((continuousAt_const.mul hψc).mul (hψc.sub continuousAt_const))
  have hnhds1 : ∀ᶠ t in nhds s₁, t ∈ Ioo c d ∧ Q t ≠ 0 :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds hs₁) ((hQ_cont s₁ hs₁).eventually_ne hQ₁)
  obtain ⟨δ₁, _, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hnhds1
  rw [Real.ball_eq_Ioo] at hδ₁_sub
  have hψ_loc1 : ∀ t ∈ Ioo (s₁ - δ₁) (s₁ + δ₁), ψ t = ρ * κ₀ := fun t ht ↦
    (eval_cylindricalPoly_constCurv hρ ha (hδ₁_sub ht).1 hcyl hr hunit hκ₀ hκ).resolve_right
      (hδ₁_sub ht).2
  obtain ⟨hlt1, hsq_rel1, _⟩ := torsion_const_on_Ioo_of_psi_eq hρ ha hr hunit hκ₀ hκ hρκ
    (by linarith : s₁ - δ₁ < s₁ + δ₁) (fun t ht ↦ (hδ₁_sub ht).1) hψ_loc1
  have hs₁_ball : s₁ ∈ Ioo (s₁ - δ₁) (s₁ + δ₁) := ⟨by linarith, by linarith⟩
  let τ₀ : ℝ := τ s₁
  have hτ₀_sq : τ₀ ^ 2 * (ρ * κ₀) = κ₀ ^ 2 * (1 - ρ * κ₀) := hsq_rel1 s₁ hs₁_ball
  let U : Set ℝ := {t ∈ Ioo c d | ψ t = ρ * κ₀ ∧ τ t = τ₀}
  let V : Set ℝ := {t ∈ Ioo c d | ψ t ≠ ρ * κ₀ ∨ τ t ≠ τ₀}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ⟨ht₀_cd, ht₀_ψ, ht₀_τ⟩
    have hQt₀ : Q t₀ ≠ 0 := by
      have hρτ : ρ ^ 2 * τ₀ ^ 2 = ρ * κ₀ * (1 - ρ * κ₀) := by
        calc ρ ^ 2 * τ₀ ^ 2
          _ = (ρ / κ₀) * (τ₀ ^ 2 * (ρ * κ₀)) := by field_simp [hκ₀.ne']
          _ = (ρ / κ₀) * (κ₀ ^ 2 * (1 - ρ * κ₀)) := by rw [hτ₀_sq]
          _ = ρ * κ₀ * (1 - ρ * κ₀) := by field_simp [hκ₀.ne']
      have hval : Q t₀ = -8 * (ρ * κ₀) * (1 - ρ * κ₀) := by
        dsimp [Q]; rw [ht₀_ψ, ht₀_τ, hρτ]; ring
      rw [hval]
      nlinarith [mul_pos hρ hκ₀, sub_pos.mpr hlt1]
    have hnhds_t := Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀_cd)
      ((hQ_cont t₀ ht₀_cd).eventually_ne hQt₀)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds_t
    rw [Real.ball_eq_Ioo] at hδ_sub
    have hψ_loc : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ψ t = ρ * κ₀ := fun t ht ↦
      (eval_cylindricalPoly_constCurv hρ ha (hδ_sub ht).1 hcyl hr hunit hκ₀ hκ).resolve_right
        (hδ_sub ht).2
    obtain ⟨_, _, hτ_loc⟩ := torsion_const_on_Ioo_of_psi_eq hρ ha hr hunit hκ₀ hκ hρκ
      (by linarith : t₀ - δ < t₀ + δ) (fun t ht ↦ (hδ_sub ht).1) hψ_loc
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    rw [Real.ball_eq_Ioo] at ht
    exact ⟨(hδ_sub ht).1, hψ_loc t ht,
      (hτ_loc t ht t₀ ⟨by linarith, by linarith⟩).trans ht₀_τ⟩
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ⟨ht₀_cd, ht₀_ne⟩
    have hψc := (hasDerivAt_fundamentalPsi (a := a)
      ((hr.contDiffAt (isOpen_Ioo.mem_nhds ht₀_cd)).of_le (by norm_num))
      (hunit t₀ ht₀_cd)).continuousAt
    have hτc := (frenetTorsion_continuousAt_of_constCurv ht₀_cd hr hκ₀ hκ).1
    rcases ht₀_ne with hne_ψ | hne_τ
    · exact Filter.Eventually.mono (Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀_cd)
        (hψc.eventually_ne hne_ψ)) fun t ⟨ht_cd, ht_ne⟩ ↦ ⟨ht_cd, Or.inl ht_ne⟩
    · exact Filter.Eventually.mono (Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀_cd)
        (hτc.eventually_ne hne_τ)) fun t ⟨ht_cd, ht_ne⟩ ↦ ⟨ht_cd, Or.inr ht_ne⟩
  have hcover : Ioo c d ⊆ U ∪ V := fun t ht ↦ by
    by_cases h1 : ψ t = ρ * κ₀ ∧ τ t = τ₀
    · exact Or.inl ⟨ht, h1⟩
    · exact Or.inr ⟨ht, not_and_or.mp h1⟩
  have hdisj : Ioo c d ∩ (U ∩ V) = ∅ := by
    ext t; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ ⟨_, hψt, hτt⟩ ⟨_, hne⟩; rcases hne with h | h <;> exact h (by assumption)
  rcases (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Ioo)
      U V hU_open hV_open hcover hdisj with hsubU | hsubV
  · exact ⟨τ₀, fun s hs ↦ (hsubU hs).2.2⟩
  · exfalso
    rcases (hsubV hs₁).2 with h | h
    · exact h (hψ_loc1 s₁ hs₁_ball)
    · exact h rfl

private lemma constCurvature_sqODE_of_nonzero_lt {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d κ₀ t : ℝ}
    (hρ : 0 < ρ) (ha : ‖a‖ = 1) (ht : t ∈ Ioo c d)
    (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ₀ : 0 < κ₀) (hκ : ∀ s ∈ Ioo c d, frenetCurvature r s = κ₀)
    (hQ : ∀ s ∈ Ioo c d,
      ρ ^ 2 * frenetTorsion r s ^ 2 + 9 * fundamentalPsi r a s * (fundamentalPsi r a s - 1) = 0)
    (hτ_nz : frenetTorsion r t ≠ 0) (hτ_lt : |frenetTorsion r t| < 3 / (2 * ρ)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      constCurvatureTorsionSqODE ρ κ₀ σ (frenetTorsion r t) (deriv (frenetTorsion r) t) := by
  let ψ := fundamentalPsi r a
  let τ := frenetTorsion r
  have h9pos := nine_sub_four_mul_sq_pos hρ hτ_lt
  have hψ_sq : (6 * ψ t - 3) ^ 2 = 9 - 4 * ρ ^ 2 * τ t ^ 2 := by linarith [hQ t ht]
  have hψ_ne_half : ψ t ≠ 1 / 2 := fun hhalf ↦ by
    rw [hhalf] at hψ_sq; norm_num at hψ_sq; linarith
  have hψ_cont : ContinuousAt ψ t :=
    (hasDerivAt_fundamentalPsi ((hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
      (hunit t ht)).continuousAt
  obtain ⟨_, hτ_has, _⟩ := frenetTorsion_continuousAt_of_constCurv ht hr hκ₀ hκ
  have hbranch_ev : ∃ σ₀ : ℝ, (σ₀ = 1 ∨ σ₀ = -1) ∧
      ψ =ᶠ[nhds t] fun u ↦ 1 / 2 + σ₀ * (1 / 6) * √(9 - 4 * ρ ^ 2 * τ u ^ 2) := by
    rcases lt_or_gt_of_ne hψ_ne_half with hlt | hgt
    · refine ⟨-1, Or.inr rfl, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds ht, hψ_cont.eventually (gt_mem_nhds hlt)] with u hu hult
      have hQu := hQ u hu
      have hu_eq : 3 - 6 * ψ u = √(9 - 4 * ρ ^ 2 * τ u ^ 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 - 6 * ψ u),
          show (3 - 6 * ψ u) ^ 2 = 9 - 4 * ρ ^ 2 * τ u ^ 2 by linarith]
      linarith
    · refine ⟨1, Or.inl rfl, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds ht, hψ_cont.eventually (lt_mem_nhds hgt)] with u hu hugt
      have hQu := hQ u hu
      have hu_eq : 6 * ψ u - 3 = √(9 - 4 * ρ ^ 2 * τ u ^ 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 6 * ψ u - 3),
          show (6 * ψ u - 3) ^ 2 = 9 - 4 * ρ ^ 2 * τ u ^ 2 by linarith]
      linarith
  rcases hbranch_ev with ⟨σ₀, hσ₀, hev⟩
  let U : ℝ := √(9 - 4 * ρ ^ 2 * τ t ^ 2)
  have hU_pos : 0 < U := Real.sqrt_pos.mpr h9pos
  have hU_sq : U ^ 2 = 9 - 4 * ρ ^ 2 * τ t ^ 2 := Real.sq_sqrt h9pos.le
  have hψ_val : ψ t = 1 / 2 + σ₀ * (1 / 6) * U := hev.self_of_nhds
  have hψ'_val : deriv ψ t = -(σ₀ * (2 * ρ ^ 2 * τ t * deriv τ t) / (3 * U)) := by
    have hinner : HasDerivAt (fun u ↦ 9 - 4 * ρ ^ 2 * τ u ^ 2)
        (-8 * ρ ^ 2 * τ t * deriv τ t) t := by
      convert ((hτ_has.pow 2).const_mul (4 * ρ ^ 2)).const_sub 9 using 1; simp [pow_one]; ring
    have hder := (((hinner.sqrt h9pos.ne').const_mul (σ₀ * (1 / 6))).const_add
      (1 / 2)).congr_of_eventuallyEq hev
    have hU_eq' : √(9 - 4 * ρ ^ 2 * τ t ^ 2) = U := rfl
    rw [hder.deriv, hU_eq']; field_simp [hU_pos.ne']; ring
  have hκ'_zero : deriv (frenetCurvature r) t = 0 := by
    have hevκ : frenetCurvature r =ᶠ[nhds t] fun _ ↦ κ₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hκ
    rw [hevκ.deriv_eq, deriv_const]
  have hode := fundamentalPsi_sq_ode_of_mem_circularCylinderAt ha ht hcyl
    (hr.of_le (by norm_num)) hunit (by rw [hκ t ht]; exact hκ₀)
  rw [cylindricalPsiSqODE_def, hκ t ht, hκ'_zero] at hode
  change (3 * κ₀ * deriv ψ t - 2 * ψ t * 0) ^ 2 =
    4 * κ₀ ^ 2 * τ t ^ 2 * (ρ ^ 2 * κ₀ ^ 2 - ψ t ^ 2) at hode
  have hσ₀2 : σ₀ ^ 2 = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have h4kt : 4 * κ₀ ^ 2 * τ t ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ₀.ne')) (pow_ne_zero 2 hτ_nz)
  have hlhs_eq : (3 * κ₀ * deriv ψ t - 2 * ψ t * 0) ^ 2 =
      (4 * κ₀ ^ 2 * τ t ^ 2) * (ρ ^ 4 * deriv τ t ^ 2 / U ^ 2) := by
    rw [hψ'_val]
    have h3 : 3 * κ₀ * -(σ₀ * (2 * ρ ^ 2 * τ t * deriv τ t) / (3 * U)) - 2 * ψ t * 0 =
        -(σ₀ * 2 * κ₀ * ρ ^ 2 * τ t * deriv τ t / U) := by field_simp [hU_pos.ne']; ring
    rw [h3, neg_sq]
    calc (σ₀ * 2 * κ₀ * ρ ^ 2 * τ t * deriv τ t / U) ^ 2
      _ = σ₀ ^ 2 * (4 * κ₀ ^ 2 * τ t ^ 2) * (ρ ^ 4 * deriv τ t ^ 2 / U ^ 2) := by ring
      _ = (4 * κ₀ ^ 2 * τ t ^ 2) * (ρ ^ 4 * deriv τ t ^ 2 / U ^ 2) := by rw [hσ₀2, one_mul]
  have hdiv_eq : ρ ^ 4 * deriv τ t ^ 2 / U ^ 2 = ρ ^ 2 * κ₀ ^ 2 - ψ t ^ 2 :=
    mul_left_cancel₀ h4kt (hlhs_eq.symm.trans hode)
  have hψ2_eq : ψ t ^ 2 = 1 / 2 - ρ ^ 2 * τ t ^ 2 / 9 + σ₀ * (1 / 6) * U := by
    rw [hψ_val]
    have hU2' : σ₀ ^ 2 * (1 / 36) * U ^ 2 = (1 / 36) * (9 - 4 * ρ ^ 2 * τ t ^ 2) := by
      rw [hσ₀2, hU_sq, one_mul]
    linarith [show (1 / 2 + σ₀ * (1 / 6) * U) ^ 2 =
      1 / 4 + σ₀ * (1 / 6) * U + σ₀ ^ 2 * (1 / 36) * U ^ 2 by ring]
  refine ⟨-σ₀, by rcases hσ₀ with rfl | rfl <;> simp, ?_⟩
  rw [constCurvatureTorsionSqODE_def]
  change ρ ^ 4 * deriv τ t ^ 2 = (9 - 4 * ρ ^ 2 * τ t ^ 2) *
    (ρ ^ 2 * κ₀ ^ 2 - 1 / 2 + ρ ^ 2 * τ t ^ 2 / 9 + -σ₀ * (1 / 6) * U)
  have h1 : ρ ^ 4 * deriv τ t ^ 2 = (ρ ^ 2 * κ₀ ^ 2 - ψ t ^ 2) * U ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 hU_pos.ne')).mp hdiv_eq
  rw [h1, hU_sq, hψ2_eq]; ring

private lemma constCurvature_case2_ode {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d κ₀ : ℝ}
    (hρ : 0 < ρ) (ha : ‖a‖ = 1)
    (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ₀ : 0 < κ₀) (hκ : ∀ s ∈ Ioo c d, frenetCurvature r s = κ₀)
    (hQ : ∀ s ∈ Ioo c d,
      ρ ^ 2 * frenetTorsion r s ^ 2 + 9 * fundamentalPsi r a s * (fundamentalPsi r a s - 1) = 0) :
    (∀ s ∈ Ioo c d, |frenetTorsion r s| ≤ 3 / (2 * ρ)) ∧
      (∀ s ∈ Ioo c d, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        constCurvatureTorsionSqODE ρ κ₀ σ (frenetTorsion r s) (deriv (frenetTorsion r) s)) := by
  have hbd : ∀ s ∈ Ioo c d, |frenetTorsion r s| ≤ 3 / (2 * ρ) := fun s hs ↦ by
    have hQs := hQ s hs
    have h4 : 4 * ρ ^ 2 * frenetTorsion r s ^ 2 ≤ 9 := by
      have hsq : 4 * fundamentalPsi r a s * (1 - fundamentalPsi r a s) ≤ 1 := by
        nlinarith [sq_nonneg (2 * fundamentalPsi r a s - 1)]
      linarith
    have hsq : frenetTorsion r s ^ 2 ≤ (3 / (2 * ρ)) ^ 2 := by
      rw [show (3 / (2 * ρ)) ^ 2 = 9 / (4 * ρ ^ 2) by field_simp [hρ.ne']; ring,
        le_div_iff₀ (by positivity)]
      linarith
    rw [← sq_abs] at hsq
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  refine ⟨hbd, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le (hbd s hs) with h_eq | h_lt
  · have hτs_ne : frenetTorsion r s ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at h_eq; linarith [show (0 : ℝ) < 3 / (2 * ρ) by positivity]
    have hmax : IsLocalMax (fun t ↦ frenetTorsion r t ^ 2) s :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ by
        have h0 : 0 < 3 / (2 * ρ) := by positivity
        have ht_le : frenetTorsion r t ^ 2 ≤ (3 / (2 * ρ)) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (frenetTorsion r t)]) (hbd t ht)
        have hs_eq : frenetTorsion r s ^ 2 = (3 / (2 * ρ)) ^ 2 := by rw [← sq_abs, h_eq]
        linarith
    obtain ⟨_, hτ_has, _⟩ := frenetTorsion_continuousAt_of_constCurv hs hr hκ₀ hκ
    have hder0 : 2 * frenetTorsion r s * deriv (frenetTorsion r) s = 0 := by
      have h := hmax.hasDerivAt_eq_zero (hτ_has.pow 2)
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h; linarith
    have hτ'_zero : deriv (frenetTorsion r) s = 0 :=
      (mul_eq_zero.mp hder0).resolve_left (mul_ne_zero two_ne_zero hτs_ne)
    have h9zero : 9 - 4 * ρ ^ 2 * frenetTorsion r s ^ 2 = 0 := by
      rw [show frenetTorsion r s ^ 2 = (3 / (2 * ρ)) ^ 2 by rw [← sq_abs, h_eq]]
      field_simp [hρ.ne']; ring
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [constCurvatureTorsionSqODE_def, hτ'_zero, h9zero]; ring
  · by_cases hτs_ne : frenetTorsion r s ≠ 0
    · exact constCurvature_sqODE_of_nonzero_lt hρ ha hs hcyl hr hunit hκ₀ hκ hQ hτs_ne h_lt
    · have hτs_zero : frenetTorsion r s = 0 := not_not.mp hτs_ne
      let Z : Set ℝ := {t ∈ Ioo c d | frenetTorsion r t ≠ 0}
      by_cases hcl : s ∈ closure Z
      · let A₁ : Set ℝ := {t ∈ Ioo c d | frenetTorsion r t ≠ 0 ∧
            |frenetTorsion r t| < 3 / (2 * ρ) ∧
            constCurvatureTorsionSqODE ρ κ₀ 1 (frenetTorsion r t) (deriv (frenetTorsion r) t)}
        let A₂ : Set ℝ := {t ∈ Ioo c d | frenetTorsion r t ≠ 0 ∧
            |frenetTorsion r t| < 3 / (2 * ρ) ∧
            constCurvatureTorsionSqODE ρ κ₀ (-1) (frenetTorsion r t) (deriv (frenetTorsion r) t)}
        obtain ⟨hτ_cont, _, hτ'_cont⟩ := frenetTorsion_continuousAt_of_constCurv hs hr hκ₀ hκ
        have hcl_union : s ∈ closure A₁ ∪ closure A₂ := by
          rw [← closure_union]
          rw [mem_closure_iff_nhds] at hcl ⊢
          intro W hW
          have hlt_ev : ∀ᶠ t in nhds s, |frenetTorsion r t| < 3 / (2 * ρ) :=
            hτ_cont.abs.eventually (gt_mem_nhds h_lt)
          obtain ⟨t, ⟨htW, ht_lt⟩, htZ⟩ := hcl _ (Filter.inter_mem hW hlt_ev)
          obtain ⟨σ, hσ, hode⟩ := constCurvature_sqODE_of_nonzero_lt hρ ha htZ.1 hcyl hr hunit
            hκ₀ hκ hQ htZ.2 ht_lt
          rcases hσ with rfl | rfl
          · exact ⟨t, htW, Or.inl ⟨htZ.1, htZ.2, ht_lt, hode⟩⟩
          · exact ⟨t, htW, Or.inr ⟨htZ.1, htZ.2, ht_lt, hode⟩⟩
        have hlim : ∀ σ : ℝ, ∀ A : Set ℝ, s ∈ closure A →
            (∀ t ∈ A, constCurvatureTorsionSqODE ρ κ₀ σ
              (frenetTorsion r t) (deriv (frenetTorsion r) t)) →
            constCurvatureTorsionSqODE ρ κ₀ σ
              (frenetTorsion r s) (deriv (frenetTorsion r) s) := by
          intro σ A hsA hA
          let F : ℝ → ℝ := fun t ↦ ρ ^ 4 * deriv (frenetTorsion r) t ^ 2 -
            (9 - 4 * ρ ^ 2 * frenetTorsion r t ^ 2) * (ρ ^ 2 * κ₀ ^ 2 - 1 / 2 +
              ρ ^ 2 * frenetTorsion r t ^ 2 / 9 +
              σ * (1 / 6) * √(9 - 4 * ρ ^ 2 * frenetTorsion r t ^ 2))
          have hF_cont : ContinuousAt F s := by fun_prop
          have hF0 : F s = 0 := by
            by_contra hne
            obtain ⟨t, ht_ne, htA⟩ := (mem_closure_iff_nhds.mp hsA) _ (hF_cont.eventually_ne hne)
            have hAt := hA t htA; rw [constCurvatureTorsionSqODE_def] at hAt
            exact ht_ne (sub_eq_zero.mpr hAt)
          rw [constCurvatureTorsionSqODE_def]; exact sub_eq_zero.mp hF0
        rcases hcl_union with h1 | h2
        · exact ⟨1, Or.inl rfl, hlim 1 A₁ h1 fun t ht ↦ ht.2.2.2⟩
        · exact ⟨-1, Or.inr rfl, hlim (-1) A₂ h2 fun t ht ↦ ht.2.2.2⟩
      · have hnhds0 : ∀ᶠ t in nhds s, t ∈ Ioo c d ∧ frenetTorsion r t = 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds hs,
            isClosed_closure.isOpen_compl.mem_nhds hcl] with t ht_cd ht_nc
          exact ⟨ht_cd, not_not.mp fun hne ↦ ht_nc (subset_closure ⟨ht_cd, hne⟩)⟩
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds0
        rw [Real.ball_eq_Ioo] at hδ_sub
        have hτ'_zero : deriv (frenetTorsion r) s = 0 := by
          have hev : frenetTorsion r =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := hnhds0.mono fun t ht ↦ ht.2
          rw [hev.deriv_eq, deriv_const]
        have hψ_01 : ∀ t ∈ Ioo (s - δ) (s + δ), fundamentalPsi r a t ∈ ({0, 1} : Set ℝ) :=
          fun t ht ↦ by
            have hQt := hQ t (hδ_sub ht).1
            rw [(hδ_sub ht).2] at hQt
            rcases mul_eq_zero.mp (show fundamentalPsi r a t * (fundamentalPsi r a t - 1) = 0
              by linarith) with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (sub_eq_zero.mp h1)
        have hψ_cont : ContinuousOn (fundamentalPsi r a) (Ioo (s - δ) (s + δ)) :=
          (continuousOn_fundamentalPsi (hr.of_le (by norm_num)) hunit).mono
            fun t ht ↦ (hδ_sub ht).1
        have hs_ball : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
        have hψ_const : ∀ t ∈ Ioo (s - δ) (s + δ),
            fundamentalPsi r a t = fundamentalPsi r a s := fun t ht ↦
          const_on_Ioo_of_continuousOn_finite_range hψ_cont _ (by simp) hψ_01 ht hs_ball
        have hψ_one : ∀ t ∈ Ioo (s - δ) (s + δ), fundamentalPsi r a t = 1 := by
          rcases hψ_01 s hs_ball with h0 | h1
          · exfalso
            have hκ0 := frenetCurvature_eq_zero_of_fundamentalPsi_eq_zero ha
              ((hr.of_le (by norm_num)).mono fun t ht ↦ (hδ_sub ht).1)
              (fun t ht ↦ hunit t (hδ_sub ht).1)
              (fun t ht ↦ (hψ_const t ht).trans h0) s hs_ball
            rw [hκ s hs] at hκ0; exact hκ₀.ne' hκ0
          · exact fun t ht ↦ (hψ_const t ht).trans h1
        have hρκ_one : ρ * κ₀ = 1 := by
          obtain ⟨hcyl', hr', hunit', hκ', hψ', _⟩ :=
            translate_cylinder_Ioo_data hcyl hr hunit hκ₀ hκ
          have hκs' : 0 < frenetCurvature (fun t ↦ r t - p₀) s := by rw [hκ' s hs]; exact hκ₀
          have hrs3' : ContDiffAt ℝ 3 (fun t ↦ r t - p₀) s :=
            (hr'.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by norm_num)
          have hcα_zero : ∀ t ∈ Ioo (s - δ) (s + δ), cosAlpha (fun u ↦ r u - p₀) a t = 0 :=
            fun t ht ↦ by
              have h1 := hψ_one t ht; rw [← hψ' t (hδ_sub ht).1, fundamentalPsi_def] at h1
              exact sq_eq_zero_iff.mp (by linarith)
          have hcα'_zero : deriv (cosAlpha (fun u ↦ r u - p₀) a) s = 0 := by
            have hev : cosAlpha (fun u ↦ r u - p₀) a =ᶠ[nhds s] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hcα_zero
            rw [hev.deriv_eq, deriv_const]
          have hcβ_zero : cosBeta (fun u ↦ r u - p₀) a s = 0 := by
            have hd := (hasDerivAt_cosAlpha (a := a) (hrs3'.of_le (by norm_num))
              (hunit' s hs)).deriv
            rw [hcα'_zero, hκ' s hs] at hd
            exact (mul_eq_zero.mp hd.symm).resolve_left hκ₀.ne'
          have hcγ_sq : cosGamma (fun u ↦ r u - p₀) a s ^ 2 = 1 := by
            have h1 := cosGamma_sq_eq (r := fun u ↦ r u - p₀) ha hκs'
            rw [hcα_zero s hs_ball, hcβ_zero] at h1; linarith
          have hcγ_ne : cosGamma (fun u ↦ r u - p₀) a s ≠ 0 := fun h0 ↦ by
            rw [h0] at hcγ_sq; norm_num at hcγ_sq
          have hB_zero : cylCoeffB (fun u ↦ r u - p₀) a s = 0 := by
            have hab := cylCoeffA_mul_cosBeta_add_cylCoeffB_mul_cosGamma ha hs hcyl'
              (hrs3'.differentiableAt (by norm_num)) hκs'
            rw [hcβ_zero, mul_zero, zero_add] at hab
            exact (mul_eq_zero.mp hab).resolve_right hcγ_ne
          have hA_eq : cylCoeffA (fun u ↦ r u - p₀) a s = -(1 / κ₀) := by
            have hA := cylCoeffA_eq_neg_fundamentalPsi_div hs hcyl' (hr'.of_le (by norm_num))
              hunit' hκs'.ne'
            rw [hψ' s hs, hψ_one s hs_ball, hκ' s hs] at hA; exact hA
          have hAB := cylCoeffA_sq_add_cylCoeffB_sq ha hs hcyl'
            (hrs3'.differentiableAt (by norm_num)) hκs'
          rw [hA_eq, hB_zero, zero_pow two_ne_zero, add_zero, neg_sq] at hAB
          have hinv := (sq_eq_sq₀ (div_nonneg zero_le_one hκ₀.le) hρ.le).mp hAB
          field_simp [hκ₀.ne'] at hinv; linarith
        refine ⟨-1, Or.inr rfl, ?_⟩
        rw [constCurvatureTorsionSqODE_def, hτs_zero, hτ'_zero]
        rw [show ρ ^ 2 * κ₀ ^ 2 = 1 by linear_combination (ρ * κ₀ + 1) * hρκ_one]
        rw [show √(9 - 4 * ρ ^ 2 * 0 ^ 2) = 3 by simp [show (9 : ℝ) = 3 ^ 2 by norm_num]]
        norm_num

/-- Dichotomy for unit-speed $C^4$ cylindrical curves of constant nonzero curvature
$\kappa_0 > 0$: either the curve has constant torsion $\tau_0$ and is rigid-motion congruent to a
circular helix `unitSpeedHelix κ₀ τ₀`, or its torsion is nonconstant, satisfies
$|\tau(s)| \le 3 / (2\rho)$, and solves the first-order constant-curvature torsion ODE. -/
theorem theorem2_constCurvature_cylindricalCurve
    {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d κ₀ : ℝ}
    (hρ : 0 < ρ) (ha : ‖a‖ = 1)
    (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d))
    (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ₀ : 0 < κ₀) (hκ : ∀ s ∈ Ioo c d, frenetCurvature r s = κ₀) :
    (∃ τ₀ : ℝ, (∀ s ∈ Ioo c d, frenetTorsion r s = τ₀) ∧
      (∀ s₀ ∈ Ioo c d, ∃ (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (v : ℝ³),
        R.toLinearMap.det = 1 ∧ ∀ s ∈ Ioo c d, r s = R (unitSpeedHelix κ₀ τ₀ s) + v)) ∨
    (¬ (∃ τ₀ : ℝ, ∀ s ∈ Ioo c d, frenetTorsion r s = τ₀) ∧
      (∀ s ∈ Ioo c d, |frenetTorsion r s| ≤ 3 / (2 * ρ)) ∧
      (∀ s ∈ Ioo c d, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        constCurvatureTorsionSqODE ρ κ₀ σ (frenetTorsion r s) (deriv (frenetTorsion r) s)) ∧
      (∀ s ∈ Ioo c d, |frenetTorsion r s| < 3 / (2 * ρ) →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          constCurvatureTorsionODE ρ κ₀ σ (frenetTorsion r s) (deriv (frenetTorsion r) s))) := by
  by_cases hcd : c < d
  · by_cases hQ_all : ∀ s ∈ Ioo c d,
        ρ ^ 2 * frenetTorsion r s ^ 2 +
          9 * fundamentalPsi r a s * (fundamentalPsi r a s - 1) = 0
    · by_cases hconst : ∃ τ₀ : ℝ, ∀ s ∈ Ioo c d, frenetTorsion r s = τ₀
      · rcases hconst with ⟨τ₀, hτ⟩
        exact Or.inl ⟨τ₀, hτ, constCurvature_constTorsion_helix (hr.of_le (by norm_num))
          hunit hκ₀ hκ hτ⟩
      · obtain ⟨hbd, hsqODE⟩ := constCurvature_case2_ode hρ ha hcyl hr hunit hκ₀ hκ hQ_all
        exact Or.inr ⟨hconst, hbd, hsqODE, fun s hs hlt ↦
          let ⟨σ, hσ, hode⟩ := hsqODE s hs; ⟨σ, hσ, hode.toDivided_of_abs_lt hρ hlt⟩⟩
    · push Not at hQ_all
      rcases hQ_all with ⟨s₁, hs₁, hQ₁⟩
      by_cases hρκ : ρ * κ₀ = 1
      · exfalso
        have hψ1 : fundamentalPsi r a s₁ = 1 := by
          have h := (eval_cylindricalPoly_constCurv hρ ha hs₁ hcyl hr hunit hκ₀ hκ).resolve_right
            hQ₁
          rw [h, hρκ]
        have hτ0 := torsion_eq_zero_of_fundamentalPsi_eq_one_at hρ ha hs₁ hcyl hr hunit hκ₀ hκ
          hρκ hψ1
        apply hQ₁; rw [hψ1, hτ0]; ring
      · obtain ⟨τ₀, hτ⟩ := constCurvature_constTorsion_of_factor_ne_zero hρ ha hcyl hr hunit
          hκ₀ hκ hρκ hs₁ hQ₁
        exact Or.inl ⟨τ₀, hτ, constCurvature_constTorsion_helix (hr.of_le (by norm_num))
          hunit hκ₀ hκ hτ⟩
  · have hemp : Ioo c d = ∅ := Ioo_eq_empty hcd
    exact Or.inl ⟨0, fun s hs ↦ by simp [hemp] at hs, fun s₀ hs₀ ↦ by simp [hemp] at hs₀⟩

/-! ### Bridges to the Elliptic Integral Equation and Explicit $\kappa_0 = 1/\rho$ Solutions -/

private lemma branch_const_on_uIcc {ρ κ₀ s₀ s₁ : ℝ} {τ τ' : ℝ → ℝ} (hρ : 0 < ρ)
    (hτ_cont : ContinuousOn τ (uIcc s₀ s₁)) (hτ'_cont : ContinuousOn τ' (uIcc s₀ s₁))
    (hτ_lt : ∀ t ∈ uIcc s₀ s₁, |τ t| < 3 / (2 * ρ))
    (hode : ∀ t ∈ uIcc s₀ s₁, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      constCurvatureTorsionSqODE ρ κ₀ σ (τ t) (τ' t)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ t ∈ uIcc s₀ s₁, constCurvatureTorsionSqODE ρ κ₀ σ (τ t) (τ' t) := by
  let S : ℝ → ℝ := fun t ↦
    6 * (ρ ^ 4 * τ' t ^ 2 / (9 - 4 * ρ ^ 2 * τ t ^ 2) -
      (ρ ^ 2 * κ₀ ^ 2 - 1 / 2 + ρ ^ 2 * τ t ^ 2 / 9)) / √(9 - 4 * ρ ^ 2 * τ t ^ 2)
  have h9pos : ∀ t ∈ uIcc s₀ s₁, 0 < 9 - 4 * ρ ^ 2 * τ t ^ 2 := fun t ht ↦
    nine_sub_four_mul_sq_pos hρ (hτ_lt t ht)
  have hS_cont : ContinuousOn S (uIcc s₀ s₁) := by
    have hu_cont : ContinuousOn (fun t ↦ √(9 - 4 * ρ ^ 2 * τ t ^ 2)) (uIcc s₀ s₁) :=
      (continuousOn_const.sub (continuousOn_const.mul (hτ_cont.pow 2))).sqrt
    have hden_cont : ContinuousOn (fun t ↦ 9 - 4 * ρ ^ 2 * τ t ^ 2) (uIcc s₀ s₁) :=
      continuousOn_const.sub (continuousOn_const.mul (hτ_cont.pow 2))
    have hnum_cont : ContinuousOn (fun t ↦ 6 * (ρ ^ 4 * τ' t ^ 2 / (9 - 4 * ρ ^ 2 * τ t ^ 2) -
        (ρ ^ 2 * κ₀ ^ 2 - 1 / 2 + ρ ^ 2 * τ t ^ 2 / 9))) (uIcc s₀ s₁) :=
      continuousOn_const.mul (((continuousOn_const.mul (hτ'_cont.pow 2)).div hden_cont
        fun t ht ↦ (h9pos t ht).ne').sub
          (((continuousOn_const.sub continuousOn_const).add
            ((continuousOn_const.mul (hτ_cont.pow 2)).div_const 9))))
    exact hnum_cont.div hu_cont fun t ht ↦ (Real.sqrt_pos.mpr (h9pos t ht)).ne'
  have hS_eq : ∀ t ∈ uIcc s₀ s₁, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ S t = σ := fun t ht ↦ by
    obtain ⟨σ, hσ, hsq⟩ := hode t ht
    have hdiv := hsq.toDivided_of_abs_lt hρ (hτ_lt t ht)
    rw [constCurvatureTorsionODE_def] at hdiv
    refine ⟨σ, hσ, ?_⟩
    dsimp [S]; rw [hdiv]
    obtain ⟨u, hu_eq⟩ : ∃ u, √(9 - 4 * ρ ^ 2 * τ t ^ 2) = u := ⟨_, rfl⟩
    have hu_ne : u ≠ 0 := hu_eq ▸ (Real.sqrt_pos.mpr (h9pos t ht)).ne'
    rw [hu_eq]; field_simp [hu_ne]; ring
  have hS_const : ∀ t ∈ uIcc s₀ s₁, S t = S s₀ := fun t ht ↦ by
    by_contra hne
    have hsub := uIcc_subset_uIcc left_mem_uIcc ht
    have himg : uIcc (S s₀) (S t) ⊆ ({1, -1} : Set ℝ) := fun y hy ↦ by
      obtain ⟨w, hw, rfl⟩ := intermediate_value_uIcc (hS_cont.mono hsub) hy
      obtain ⟨σ, hσ, hSw⟩ := hS_eq w (hsub hw)
      rw [hSw]; exact hσ
    have hfin : ({1, -1} : Set ℝ).Finite := by simp
    exact (Icc_infinite (min_lt_max.mpr (Ne.symm hne))) (hfin.subset himg)
  obtain ⟨σ₀, hσ₀, hS0⟩ := hS_eq s₀ left_mem_uIcc
  refine ⟨σ₀, hσ₀, fun t ht ↦ ?_⟩
  have hSt : S t = σ₀ := (hS_const t ht).trans hS0
  have hdiv : constCurvatureTorsionODE ρ κ₀ σ₀ (τ t) (τ' t) := by
    rw [constCurvatureTorsionODE_def]; dsimp [S] at hSt
    obtain ⟨D, hD_eq⟩ : ∃ D, 9 - 4 * ρ ^ 2 * τ t ^ 2 = D := ⟨_, rfl⟩
    obtain ⟨u, hu_eq⟩ : ∃ u, √D = u := ⟨_, rfl⟩
    have hD_ne : D ≠ 0 := hD_eq ▸ (h9pos t ht).ne'
    have hu_ne : u ≠ 0 := hu_eq ▸ hD_eq ▸ (Real.sqrt_pos.mpr (h9pos t ht)).ne'
    rw [hD_eq, hu_eq] at hSt ⊢; field_simp [hu_ne, hD_ne] at hSt ⊢; linarith
  exact hdiv.toSq_of_abs_lt hρ (hτ_lt t ht)

private lemma theorem2_single_branch_setup
    {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d κ₀ s₀ s₁ : ℝ}
    (hρ : 0 < ρ) (ha : ‖a‖ = 1)
    (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ₀ : 0 < κ₀) (hκ : ∀ s ∈ Ioo c d, frenetCurvature r s = κ₀)
    (hsub : uIcc s₀ s₁ ⊆ Ioo c d)
    (hτ_nz : ∀ t ∈ uIcc s₀ s₁, frenetTorsion r t ≠ 0)
    (hτ_lt : ∀ t ∈ uIcc s₀ s₁, |frenetTorsion r t| < 3 / (2 * ρ))
    (hτ'_nz : ∀ t ∈ uIcc s₀ s₁, deriv (frenetTorsion r) t ≠ 0) :
    (∀ t ∈ uIcc s₀ s₁, HasDerivAt (frenetTorsion r) (deriv (frenetTorsion r) t) t) ∧
      ContinuousOn (deriv (frenetTorsion r)) (uIcc s₀ s₁) ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        (∀ t ∈ uIcc s₀ s₁, constCurvatureTorsionSqODE ρ κ₀ σ
          (frenetTorsion r t) (deriv (frenetTorsion r) t)) ∧
        (∀ t ∈ uIcc s₀ s₁,
          0 < 36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * constCurvatureVarU ρ (frenetTorsion r) t -
            constCurvatureVarU ρ (frenetTorsion r) t ^ 2) := by
  have hnonconst : ¬ (∃ τ₀ : ℝ, ∀ s ∈ Ioo c d, frenetTorsion r s = τ₀) := by
    rintro ⟨τ₀, hτ⟩
    have hev : frenetTorsion r =ᶠ[nhds s₀] fun _ ↦ τ₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (hsub left_mem_uIcc)) hτ
    exact hτ'_nz s₀ left_mem_uIcc (by rw [hev.deriv_eq, deriv_const])
  rcases theorem2_constCurvature_cylindricalCurve hρ ha hcyl hr hunit hκ₀ hκ with
    ⟨τ₀, hτ, _⟩ | ⟨_, _, hsqODE, _⟩
  · exact absurd ⟨τ₀, hτ⟩ hnonconst
  have hτ_cont : ContinuousOn (frenetTorsion r) (uIcc s₀ s₁) := fun t ht ↦
    (frenetTorsion_continuousAt_of_constCurv (hsub ht) hr hκ₀ hκ).1.continuousWithinAt
  have hτ_diff : ∀ t ∈ uIcc s₀ s₁,
      HasDerivAt (frenetTorsion r) (deriv (frenetTorsion r) t) t := fun t ht ↦
    (frenetTorsion_continuousAt_of_constCurv (hsub ht) hr hκ₀ hκ).2.1
  have hτ'_cont : ContinuousOn (deriv (frenetTorsion r)) (uIcc s₀ s₁) := fun t ht ↦
    (frenetTorsion_continuousAt_of_constCurv (hsub ht) hr hκ₀ hκ).2.2.continuousWithinAt
  obtain ⟨σ, hσ, hbranch⟩ := branch_const_on_uIcc hρ hτ_cont hτ'_cont hτ_lt
    fun t ht ↦ hsqODE t (hsub ht)
  have hdisc_pos : ∀ t ∈ uIcc s₀ s₁,
      0 < 36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * constCurvatureVarU ρ (frenetTorsion r) t -
        constCurvatureVarU ρ (frenetTorsion r) t ^ 2 := fun t ht ↦ by
    have h9pos := nine_sub_four_mul_sq_pos hρ (hτ_lt t ht)
    have hu_sq := constCurvatureVarU_deriv_sq (ρ := ρ) (κ₀ := κ₀) (σ := σ)
      (τ := frenetTorsion r) (τ' := deriv (frenetTorsion r) t) (s := t)
      hρ.ne' h9pos (hbranch t ht)
    have hu_pos : 0 < constCurvatureVarU ρ (frenetTorsion r) t := by
      rw [constCurvatureVarU_def]; exact Real.sqrt_pos.mpr h9pos
    have hlhs_pos : 0 < (-4 * ρ ^ 2 * frenetTorsion r t * deriv (frenetTorsion r) t /
        constCurvatureVarU ρ (frenetTorsion r) t) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hρ.ne'))
          (hτ_nz t ht)) (hτ'_nz t ht)) hu_pos.ne')
    have hfac1_pos : 0 < (9 - constCurvatureVarU ρ (frenetTorsion r) t ^ 2) / (9 * ρ ^ 2) := by
      rw [constCurvatureVarU_sq h9pos.le]
      have htau2 : 0 < 4 * ρ ^ 2 * frenetTorsion r t ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero (hτ_nz t ht))
      exact div_pos (by linarith) (by positivity)
    rw [hu_sq] at hlhs_pos
    exact (mul_pos_iff.mp hlhs_pos).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.1 (not_lt.mpr hfac1_pos.le))
  exact ⟨hτ_diff, hτ'_cont, σ, hσ, hbranch, hdisc_pos⟩

/-- Bridge from the constant-curvature theorem to the elliptic integral equation on any compact
subinterval `uIcc s₀ s₁ ⊆ Ioo c d` where $\tau$, $\tau'$ do not vanish and $|\tau| < 3/(2\rho)$.
-/
theorem theorem2_to_elliptic_integral
    {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d κ₀ s₀ s₁ : ℝ}
    (hρ : 0 < ρ) (ha : ‖a‖ = 1)
    (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ₀ : 0 < κ₀) (hκ : ∀ s ∈ Ioo c d, frenetCurvature r s = κ₀)
    (hsub : uIcc s₀ s₁ ⊆ Ioo c d)
    (hτ_nz : ∀ t ∈ uIcc s₀ s₁, frenetTorsion r t ≠ 0)
    (hτ_lt : ∀ t ∈ uIcc s₀ s₁, |frenetTorsion r t| < 3 / (2 * ρ))
    (hτ'_nz : ∀ t ∈ uIcc s₀ s₁, deriv (frenetTorsion r) t ≠ 0) :
    ∃ σ ε : ℝ, (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ t ∈ uIcc s₀ s₁,
        constCurvatureTorsionSqODE ρ κ₀ σ (frenetTorsion r t) (deriv (frenetTorsion r) t)) ∧
      (∀ t ∈ uIcc s₀ s₁,
        ε * (t - s₀) / (3 * ρ) =
          ∫ x in (constCurvatureVarU ρ (frenetTorsion r) s₀)..
              (constCurvatureVarU ρ (frenetTorsion r) t),
            ellipticIntegrand ρ κ₀ σ x) := by
  obtain ⟨hτ_diff, hτ'_cont, σ, hσ, hbranch, hdisc_pos⟩ :=
    theorem2_single_branch_setup hρ ha hcyl hr hunit hκ₀ hκ hsub hτ_nz hτ_lt hτ'_nz
  obtain ⟨ε, hε, hint⟩ := elliptic_integral_of_constCurvatureTorsionODE hρ hτ_diff hτ'_cont
    hτ_nz hτ_lt hdisc_pos hbranch
  exact ⟨σ, ε, hσ, hε, hbranch, hint⟩

/-- Bridge from the constant-curvature theorem under $\kappa_0 = 1/\rho$ to the explicit
hyperbolic/exponential torsion formula on `uIcc s₀ s₁ ⊆ Ioo c d`. -/
theorem theorem2_to_cor34
    {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d s₀ s₁ : ℝ}
    (hρ : 0 < ρ) (ha : ‖a‖ = 1)
    (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hκ : ∀ s ∈ Ioo c d, frenetCurvature r s = 1 / ρ)
    (hsub : uIcc s₀ s₁ ⊆ Ioo c d)
    (hτ_nz : ∀ t ∈ uIcc s₀ s₁, frenetTorsion r t ≠ 0)
    (hτ_lt : ∀ t ∈ uIcc s₀ s₁, |frenetTorsion r t| < 3 / (2 * ρ))
    (hτ'_nz : ∀ t ∈ uIcc s₀ s₁, deriv (frenetTorsion r) t ≠ 0) :
    ∃ C σ ε : ℝ, 0 < C ∧ (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ t ∈ uIcc s₀ s₁, frenetTorsion r t = cor34TorsionAbs C ρ σ ε t := by
  obtain ⟨hτ_diff, hτ'_cont, σ, hσ, hbranch, _⟩ :=
    theorem2_single_branch_setup hρ ha hcyl hr hunit (one_div_pos.mpr hρ) hκ hsub
      hτ_nz hτ_lt hτ'_nz
  rcases hσ with rfl | rfl
  · exact cor34_torsion_eq_of_sqODE hρ (Or.inl rfl) hτ_diff hτ'_cont hτ_nz hτ_lt hbranch
  · exact cor34_torsion_eq_of_eqs hρ hτ_diff hτ'_cont hτ_nz hτ_lt hbranch

/-! ### Non-Vacuity Witnesses for Elliptic Reduction and Exact Torsion -/

private lemma cor34Y_bounds_on_unit_tenth {C : ℝ} (hC : 0 < C) {t : ℝ}
    (ht : t ∈ uIcc (0 : ℝ) (1 / 10)) :
    C ≤ cor34Y C 1 1 t ∧ cor34Y C 1 1 t ≤ 10 / 7 * C := by
  have ht_Icc : t ∈ Icc (0 : ℝ) (1 / 10) := by simpa [uIcc] using ht
  have hsqrt2_lt : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have harg_nn : 0 ≤ 1 * (2 * √2 / 1) * t := by have := ht_Icc.1; positivity
  have harg_le : 1 * (2 * √2 / 1) * t ≤ 3 / 10 := by
    have := ht_Icc.2; have := Real.sqrt_nonneg 2; nlinarith
  have hexp_ge : 1 ≤ Real.exp (1 * (2 * √2 / 1) * t) := Real.one_le_exp harg_nn
  have hexp_le : Real.exp (1 * (2 * √2 / 1) * t) ≤ 10 / 7 := by
    have h1 : 1 - 1 * (2 * √2 / 1) * t ≤ (Real.exp (1 * (2 * √2 / 1) * t))⁻¹ := by
      linarith [Real.add_one_le_exp (-(1 * (2 * √2 / 1) * t)),
        Real.exp_neg (1 * (2 * √2 / 1) * t)]
    have h2 : Real.exp (1 * (2 * √2 / 1) * t) ≤ (1 - 1 * (2 * √2 / 1) * t)⁻¹ :=
      (le_inv_comm₀ (by linarith) (Real.exp_pos _)).mp h1
    have h3 : (1 - 1 * (2 * √2 / 1) * t)⁻¹ ≤ (7 / 10 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith)
    linarith [show (7 / 10 : ℝ)⁻¹ = 10 / 7 by norm_num]
  rw [cor34Y_def]; exact ⟨by nlinarith, by nlinarith⟩

private lemma cor34TorsionSigned_tenth_core {C σ : ℝ} (hC : 2 ≤ C) (hσ : σ = 1 ∨ σ = -1)
    (hroot : ∀ t ∈ uIcc (0 : ℝ) (1 / 10),
      cor34Y C 1 1 t ^ 2 - 10 * cor34Y C 1 1 t + 1 ≠ 0) :
    let τ := cor34TorsionSigned C 1 1 1
    let τ' := deriv τ
    ContinuousOn τ' (uIcc (0 : ℝ) (1 / 10)) ∧
      (∀ t ∈ uIcc (0 : ℝ) (1 / 10),
        HasDerivAt τ (τ' t) t ∧ τ t ≠ 0 ∧ |τ t| < 3 / (2 * 1) ∧
          0 < 36 * 1 ^ 2 * 1 ^ 2 - 9 + 6 * σ * constCurvatureVarU 1 τ t -
            constCurvatureVarU 1 τ t ^ 2) := by
  intro τ τ'
  have hCpos : 0 < C := by linarith
  have hτ_cd : ContDiff ℝ 2 τ := cor34TorsionSigned_contDiff hCpos
  have hτ_nz : ∀ t ∈ uIcc (0 : ℝ) (1 / 10), τ t ≠ 0 := fun t ht ↦ by
    have hlo : C ≤ cor34Y C 1 1 t := (cor34Y_bounds_on_unit_tenth hCpos ht).1
    dsimp [τ]; rw [cor34TorsionSigned_def]
    exact mul_ne_zero (by positivity) (div_ne_zero
      (mul_ne_zero (Real.sqrt_pos.mpr (cor34Y_pos hCpos)).ne' (by linarith))
      (cor34Y_den_pos hCpos).ne')
  have hτ_lt : ∀ t ∈ uIcc (0 : ℝ) (1 / 10), |τ t| < 3 / (2 * 1) := fun t ht ↦
    abs_cor34TorsionSigned_lt_of_ne one_pos hCpos (Or.inl rfl) (hroot t ht)
  refine ⟨(ContDiff.deriv' (n := 1) hτ_cd).continuous.continuousOn, fun t ht ↦ ?_⟩
  have h9pos : 0 < 9 - 4 * 1 ^ 2 * τ t ^ 2 := nine_sub_four_mul_sq_pos one_pos (hτ_lt t ht)
  have hu_pos : 0 < constCurvatureVarU 1 τ t := by
    rw [constCurvatureVarU_def]; exact Real.sqrt_pos.mpr h9pos
  have hu2 := constCurvatureVarU_sq h9pos.le
  have htau2 : 0 < 4 * 1 ^ 2 * τ t ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (hτ_nz t ht))
  have hu_lt : constCurvatureVarU 1 τ t < 3 :=
    (sq_lt_sq₀ hu_pos.le (by norm_num)).mp (by linarith)
  refine ⟨(hτ_cd.differentiable (by norm_num) t).hasDerivAt, hτ_nz t ht, hτ_lt t ht, ?_⟩
  rcases hσ with rfl | rfl
  · rw [show 36 * 1 ^ 2 * 1 ^ 2 - 9 + 6 * 1 * constCurvatureVarU 1 τ t -
        constCurvatureVarU 1 τ t ^ 2 =
        (3 + constCurvatureVarU 1 τ t) * (9 - constCurvatureVarU 1 τ t) by ring]
    exact mul_pos (by linarith) (by linarith)
  · rw [show 36 * 1 ^ 2 * 1 ^ 2 - 9 + 6 * (-1) * constCurvatureVarU 1 τ t -
        constCurvatureVarU 1 τ t ^ 2 =
        (3 - constCurvatureVarU 1 τ t) * (9 + constCurvatureVarU 1 τ t) by ring]
    exact mul_pos (by linarith) (by linarith)

/-- Joint non-vacuity check on `uIcc 0 (1 / 10)`: `cor34TorsionSigned 2 1 1 1` has
$Y(t) \in [2, 20/7] \subset (1, 3)$, so it jointly satisfies every hypothesis of both
`elliptic_integral_of_constCurvatureTorsionODE` (with $\rho = 1, \kappa_0 = 1, \sigma = 1$) and
`cor34_torsion_eq_of_sqODE` (with $\rho = 1, \alpha = 1$). -/
theorem cor34TorsionSigned_satisfies_elliptic_hypotheses :
    let τ := cor34TorsionSigned 2 1 1 1
    let τ' := deriv τ
    (∀ t ∈ uIcc (0 : ℝ) (1 / 10), HasDerivAt τ (τ' t) t) ∧
      ContinuousOn τ' (uIcc (0 : ℝ) (1 / 10)) ∧
      (∀ t ∈ uIcc (0 : ℝ) (1 / 10), τ t ≠ 0) ∧
      (∀ t ∈ uIcc (0 : ℝ) (1 / 10), |τ t| < 3 / (2 * 1)) ∧
      (∀ t ∈ uIcc (0 : ℝ) (1 / 10),
        0 < 36 * 1 ^ 2 * 1 ^ 2 - 9 + 6 * 1 * constCurvatureVarU 1 τ t -
          constCurvatureVarU 1 τ t ^ 2) ∧
      (∀ t ∈ uIcc (0 : ℝ) (1 / 10),
        constCurvatureTorsionSqODE 1 1 1 (τ t) (τ' t)) ∧
      (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ uIcc (0 : ℝ) (1 / 10),
        ε * (t - 0) / (3 * 1) =
          ∫ x in (constCurvatureVarU 1 τ 0)..(constCurvatureVarU 1 τ t),
            ellipticIntegrand 1 1 1 x) ∧
      (∃ C σ ε : ℝ, 0 < C ∧ (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧
        ∀ t ∈ uIcc (0 : ℝ) (1 / 10), τ t = cor34TorsionAbs C 1 σ ε t) := by
  intro τ τ'
  have hroot_neg : ∀ t ∈ uIcc (0 : ℝ) (1 / 10),
      cor34Y 2 1 1 t ^ 2 - 10 * cor34Y 2 1 1 t + 1 ≤ -15 := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := cor34Y_bounds_on_unit_tenth (by norm_num : (0 : ℝ) < 2) ht
    nlinarith [show (cor34Y 2 1 1 t - 2) * (cor34Y 2 1 1 t - 8) ≤ 0 by nlinarith]
  obtain ⟨hτ'_cont, h_all⟩ :=
    cor34TorsionSigned_tenth_core (C := 2) (σ := 1) le_rfl (Or.inl rfl)
      fun t ht ↦ by linarith [hroot_neg t ht]
  have hτ_diff : ∀ t ∈ uIcc (0 : ℝ) (1 / 10), HasDerivAt τ (τ' t) t := fun t ht ↦ (h_all t ht).1
  have hτ_nz : ∀ t ∈ uIcc (0 : ℝ) (1 / 10), τ t ≠ 0 := fun t ht ↦ (h_all t ht).2.1
  have hτ_lt : ∀ t ∈ uIcc (0 : ℝ) (1 / 10), |τ t| < 3 / (2 * 1) := fun t ht ↦ (h_all t ht).2.2.1
  have hdisc_pos : ∀ t ∈ uIcc (0 : ℝ) (1 / 10),
      0 < 36 * 1 ^ 2 * 1 ^ 2 - 9 + 6 * 1 * constCurvatureVarU 1 τ t -
        constCurvatureVarU 1 τ t ^ 2 := fun t ht ↦ (h_all t ht).2.2.2
  have hode : ∀ t ∈ uIcc (0 : ℝ) (1 / 10),
      constCurvatureTorsionSqODE 1 1 1 (τ t) (τ' t) := fun t ht ↦ by
    simpa only [div_one] using cor34TorsionSigned_satisfies_sqODE_pos one_ne_zero
      (by norm_num) (Or.inl rfl) (Or.inl rfl) (by linarith [hroot_neg t ht])
  exact ⟨hτ_diff, hτ'_cont, hτ_nz, hτ_lt, hdisc_pos, hode,
    elliptic_integral_of_constCurvatureTorsionODE one_pos hτ_diff hτ'_cont hτ_nz hτ_lt
      hdisc_pos hode,
    cor34_torsion_eq_of_sqODE one_pos (Or.inl rfl) hτ_diff hτ'_cont hτ_nz hτ_lt
      (by simpa only [div_one] using hode)⟩

/-- Joint non-vacuity check on `uIcc 0 (1 / 10)` for the `-` branch of the constant-curvature
torsion ODE: `cor34TorsionSigned 10 1 1 1` has $Y(t) \ge 10$, so it jointly satisfies every
hypothesis of both `elliptic_integral_of_constCurvatureTorsionODE` (with $\sigma = -1$) and
`cor34_torsion_eq_of_eqs`. -/
theorem cor34TorsionSigned_eqs_satisfies_elliptic_hypotheses :
    let τ := cor34TorsionSigned 10 1 1 1
    let τ' := deriv τ
    (∀ t ∈ uIcc (0 : ℝ) (1 / 10), HasDerivAt τ (τ' t) t) ∧
      ContinuousOn τ' (uIcc (0 : ℝ) (1 / 10)) ∧
      (∀ t ∈ uIcc (0 : ℝ) (1 / 10), τ t ≠ 0) ∧
      (∀ t ∈ uIcc (0 : ℝ) (1 / 10), |τ t| < 3 / (2 * 1)) ∧
      (∀ t ∈ uIcc (0 : ℝ) (1 / 10),
        0 < 36 * 1 ^ 2 * 1 ^ 2 - 9 + 6 * (-1) * constCurvatureVarU 1 τ t -
          constCurvatureVarU 1 τ t ^ 2) ∧
      (∀ t ∈ uIcc (0 : ℝ) (1 / 10),
        constCurvatureTorsionSqODE 1 (1 / 1) (-1) (τ t) (τ' t)) ∧
      (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ uIcc (0 : ℝ) (1 / 10),
        ε * (t - 0) / (3 * 1) =
          ∫ x in (constCurvatureVarU 1 τ 0)..(constCurvatureVarU 1 τ t),
            ellipticIntegrand 1 1 (-1) x) ∧
      (∃ C σ ε : ℝ, 0 < C ∧ (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧
        ∀ t ∈ uIcc (0 : ℝ) (1 / 10), τ t = cor34TorsionAbs C 1 σ ε t) := by
  intro τ τ'
  have hroot_pos : ∀ t ∈ uIcc (0 : ℝ) (1 / 10),
      1 ≤ cor34Y 10 1 1 t ^ 2 - 10 * cor34Y 10 1 1 t + 1 := fun t ht ↦ by
    have hlo := (cor34Y_bounds_on_unit_tenth (by norm_num : (0 : ℝ) < 10) ht).1; nlinarith
  obtain ⟨hτ'_cont, h_all⟩ :=
    cor34TorsionSigned_tenth_core (C := 10) (σ := -1) (by norm_num) (Or.inr rfl)
      fun t ht ↦ by linarith [hroot_pos t ht]
  have hτ_diff : ∀ t ∈ uIcc (0 : ℝ) (1 / 10), HasDerivAt τ (τ' t) t := fun t ht ↦ (h_all t ht).1
  have hτ_nz : ∀ t ∈ uIcc (0 : ℝ) (1 / 10), τ t ≠ 0 := fun t ht ↦ (h_all t ht).2.1
  have hτ_lt : ∀ t ∈ uIcc (0 : ℝ) (1 / 10), |τ t| < 3 / (2 * 1) := fun t ht ↦ (h_all t ht).2.2.1
  have hdisc_pos : ∀ t ∈ uIcc (0 : ℝ) (1 / 10),
      0 < 36 * 1 ^ 2 * 1 ^ 2 - 9 + 6 * (-1) * constCurvatureVarU 1 τ t -
        constCurvatureVarU 1 τ t ^ 2 := fun t ht ↦ (h_all t ht).2.2.2
  have hode : ∀ t ∈ uIcc (0 : ℝ) (1 / 10),
      constCurvatureTorsionSqODE 1 (1 / 1) (-1) (τ t) (τ' t) := fun t ht ↦
    cor34TorsionSigned_satisfies_sqODE_neg one_ne_zero (by norm_num) (Or.inl rfl) (Or.inl rfl)
      (by linarith [hroot_pos t ht])
  exact ⟨hτ_diff, hτ'_cont, hτ_nz, hτ_lt, hdisc_pos, hode,
    elliptic_integral_of_constCurvatureTorsionODE one_pos hτ_diff hτ'_cont hτ_nz hτ_lt hdisc_pos
      (by simpa only [div_one] using hode),
    cor34_torsion_eq_of_eqs one_pos hτ_diff hτ'_cont hτ_nz hτ_lt hode⟩

end Papers.arxiv_2605_13022
