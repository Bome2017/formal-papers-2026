module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie
   Zhou, Lei Zhang, "Beyond Continuity: Simulation-free Reconstruction of Discrete Branching
   Dynamics from Single-cell Snapshots", arXiv:2605.00545 (v1),
   https://arxiv.org/abs/2605.00545v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# RUOT Growth Penalty, Legendre–Fenchel Duality, WFR Expansion, and No-Growth Limit

Formalizes the Regularized Unbalanced Optimal Transport (RUOT) growth-rate penalty induced by a
symmetric binary split/apoptosis branching Brownian motion, its exact Legendre–Fenchel duality,
its second-order Wasserstein–Fisher–Rao (WFR) Taylor approximation, and its balanced no-growth
limit as $\lambda \to 0^+$ from `arXiv:2605.00545v1` (Sections 3.4, 4.6, Appendices B.3 and D.1)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_00545.dualGrowthPenalty`: dual RUOT growth penalty
  $\Psi^*_{\nu,\lambda}(s) = \nu^2 \lambda (\cosh(s / \nu^2) - 1)$.
- `Papers.arxiv_2605_00545.unitGrowthPenalty`, `Papers.arxiv_2605_00545.growthPenalty`:
  unit Legendre dual $\Psi(g) = 1 - \sqrt{1 + g^2} + g \ln(\sqrt{1 + g^2} + g)$ and scaled RUOT
  growth penalty $\Psi_{\nu,\lambda}(g) = \nu^2 \lambda \Psi(g / \lambda)$.
- `Papers.arxiv_2605_00545.fenchelConjugate_cosh_sub_one`,
  `Papers.arxiv_2605_00545.fenchelConjugate_dualGrowthPenalty`: exact Legendre–Fenchel duality
  $(\Psi^*_{\nu,\lambda})^* = \Psi_{\nu,\lambda}$ on `TauCeti.fenchelConjugate`.
- `Papers.arxiv_2605_00545.abs_unitGrowthPenalty_sub_sq_div_two_le`,
  `Papers.arxiv_2605_00545.isLittleO_unitGrowthPenalty_sub_sq`,
  `Papers.arxiv_2605_00545.isLittleO_growthPenalty_sub_sq`,
  `Papers.arxiv_2605_00545.wfrParam_sq_div_two`: global quartic remainder bound, third-order
  asymptotic expansion $\Psi_{\nu,\lambda}(g) = \frac{\nu^2}{2\lambda} g^2 + o(g^3)$, and WFR
  parameter identification $\delta = \nu / \sqrt{\lambda}$.
- `Papers.arxiv_2605_00545.tendsto_growthPenalty_zero`,
  `Papers.arxiv_2605_00545.tendsto_growthPenalty_atTop_of_ne_zero`: balanced SF²M limit of
  $\Psi_{\nu,\lambda}(g)$ as $\lambda \to 0^+$ ($0$ at $g = 0$ and $+\infty$ for $g \neq 0$).

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Section 3.4 Eq. `\label{growth penalty}` (lines 347–350) and Appendix B.3
  Eq. `\label{supp eq:dual growth penalty}` (lines 1086–1106): `dualGrowthPenalty`,
  `unitGrowthPenalty`, `growthPenalty`, `fenchelConjugate_cosh_sub_one`,
  `fenchelConjugate_dualGrowthPenalty`, `sSup_mul_sub_dualGrowthPenalty`,
  `abs_unitGrowthPenalty_sub_sq_div_two_le`, `isLittleO_unitGrowthPenalty_sub_sq`,
  `isLittleO_growthPenalty_sub_sq`, `wfrParam_sq_div_two`.
- Appendix D.1 (lines 1796–1809): `growthPenalty_zero`, `tendsto_growthPenalty_zero`,
  `tendsto_growthPenalty_atTop_of_ne_zero`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00545

open Asymptotics Filter Metric Real Set
open scoped Topology

section GrowthPenalty

/-- Dual RUOT growth penalty $\Psi^*_{\nu,\lambda}(s) = \nu^2 \lambda (\cosh(s / \nu^2) - 1)$
corresponding to a symmetric binary split/apoptosis branching mechanism. -/
def dualGrowthPenalty (ν lam s : ℝ) : ℝ :=
  ν ^ 2 * lam * (Real.cosh (s / ν ^ 2) - 1)

/-- Definitional unfolding of `dualGrowthPenalty`. -/
theorem dualGrowthPenalty_def (ν lam s : ℝ) :
    dualGrowthPenalty ν lam s = ν ^ 2 * lam * (Real.cosh (s / ν ^ 2) - 1) :=
  rfl

/-- `dualGrowthPenalty` vanishes at `s = 0`. -/
@[simp]
theorem dualGrowthPenalty_zero (ν lam : ℝ) : dualGrowthPenalty ν lam 0 = 0 := by
  simp [dualGrowthPenalty_def]

/-- Unit-parameter RUOT growth penalty
$\Psi(g) = 1 - \sqrt{1 + g^2} + g \ln(\sqrt{1 + g^2} + g)$. -/
def unitGrowthPenalty (g : ℝ) : ℝ :=
  1 - Real.sqrt (1 + g ^ 2) + g * Real.log (Real.sqrt (1 + g ^ 2) + g)

/-- Definitional unfolding of `unitGrowthPenalty`. -/
theorem unitGrowthPenalty_def (g : ℝ) :
    unitGrowthPenalty g = 1 - Real.sqrt (1 + g ^ 2) + g * Real.log (Real.sqrt (1 + g ^ 2) + g) :=
  rfl

/-- Scaled RUOT growth penalty $\Psi_{\nu,\lambda}(g) = \nu^2 \lambda \Psi(g / \lambda)$. -/
def growthPenalty (ν lam g : ℝ) : ℝ :=
  ν ^ 2 * lam * unitGrowthPenalty (g / lam)

/-- Definitional unfolding of `growthPenalty`. -/
theorem growthPenalty_def (ν lam g : ℝ) :
    growthPenalty ν lam g = ν ^ 2 * lam * unitGrowthPenalty (g / lam) :=
  rfl

/-- The argument $\sqrt{1 + g^2} + g$ of the logarithm in `unitGrowthPenalty` is strictly
positive for every real `g`. -/
theorem sqrt_one_add_sq_add_pos (g : ℝ) : 0 < Real.sqrt (1 + g ^ 2) + g := by
  have h1 : |g| < Real.sqrt (1 + g ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg g) (by linarith)
  have h2 : -g ≤ |g| := neg_le_abs g
  linarith

private lemma sqrt_one_add_sq_add_mul_sub (g : ℝ) :
    (Real.sqrt (1 + g ^ 2) + g) * (Real.sqrt (1 + g ^ 2) - g) = 1 := by
  have hsq : Real.sqrt (1 + g ^ 2) ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

private lemma log_sqrt_one_add_sq_sub (g : ℝ) :
    Real.log (Real.sqrt (1 + g ^ 2) - g) = -Real.log (Real.sqrt (1 + g ^ 2) + g) := by
  have hinv : Real.sqrt (1 + g ^ 2) - g = (Real.sqrt (1 + g ^ 2) + g)⁻¹ :=
    eq_inv_of_mul_eq_one_right (sqrt_one_add_sq_add_mul_sub g)
  rw [hinv, Real.log_inv]

/-- `unitGrowthPenalty` vanishes at `0`. -/
@[simp]
theorem unitGrowthPenalty_zero : unitGrowthPenalty 0 = 0 := by
  simp [unitGrowthPenalty_def]

/-- `unitGrowthPenalty` is an even function. -/
theorem unitGrowthPenalty_neg (g : ℝ) : unitGrowthPenalty (-g) = unitGrowthPenalty g := by
  rw [unitGrowthPenalty_def, unitGrowthPenalty_def]
  have hsub : Real.sqrt (1 + (-g) ^ 2) + -g = Real.sqrt (1 + g ^ 2) - g := by ring_nf
  rw [hsub, log_sqrt_one_add_sq_sub]
  ring_nf

/-- `growthPenalty` vanishes at `g = 0`. -/
@[simp]
theorem growthPenalty_zero (ν lam : ℝ) : growthPenalty ν lam 0 = 0 := by
  simp [growthPenalty_def]

/-- `growthPenalty` is even in the growth rate `g`. -/
theorem growthPenalty_neg (ν lam g : ℝ) : growthPenalty ν lam (-g) = growthPenalty ν lam g := by
  rw [growthPenalty_def, growthPenalty_def, neg_div, unitGrowthPenalty_neg]

private lemma sinh_log_sqrt_one_add_sq_add (g : ℝ) :
    Real.sinh (Real.log (Real.sqrt (1 + g ^ 2) + g)) = g := by
  have hp := sqrt_one_add_sq_add_pos g
  have hinv : (Real.sqrt (1 + g ^ 2) + g)⁻¹ = Real.sqrt (1 + g ^ 2) - g :=
    (eq_inv_of_mul_eq_one_right (sqrt_one_add_sq_add_mul_sub g)).symm
  rw [Real.sinh_eq, Real.exp_log hp, Real.exp_neg, Real.exp_log hp, hinv]
  ring

private lemma cosh_log_sqrt_one_add_sq_add (g : ℝ) :
    Real.cosh (Real.log (Real.sqrt (1 + g ^ 2) + g)) = Real.sqrt (1 + g ^ 2) := by
  have hp := sqrt_one_add_sq_add_pos g
  have hinv : (Real.sqrt (1 + g ^ 2) + g)⁻¹ = Real.sqrt (1 + g ^ 2) - g :=
    (eq_inv_of_mul_eq_one_right (sqrt_one_add_sq_add_mul_sub g)).symm
  rw [Real.cosh_eq, Real.exp_log hp, Real.exp_neg, Real.exp_log hp, hinv]
  ring

/-- Pointwise Fenchel–Young upper bound $g s - (\cosh s - 1) \le \Psi(g)$ for all real `g, s`. -/
theorem mul_sub_cosh_sub_one_le_unitGrowthPenalty (g s : ℝ) :
    g * s - (Real.cosh s - 1) ≤ unitGrowthPenalty g := by
  set s₀ : ℝ := Real.log (Real.sqrt (1 + g ^ 2) + g)
  set f : ℝ → ℝ := fun u ↦ g * u - (Real.cosh u - 1)
  have hderiv : ∀ u, HasDerivAt f (g - Real.sinh u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x ↦ g * x) g u := by
      simpa using (hasDerivAt_id u).const_mul g
    have h2 : HasDerivAt (fun x ↦ Real.cosh x - 1) (Real.sinh u) u :=
      (Real.hasDerivAt_cosh u).sub_const 1
    exact h1.sub h2
  have hs₀ : f s₀ = unitGrowthPenalty g := by
    dsimp only [f]
    rw [cosh_log_sqrt_one_add_sq_add, unitGrowthPenalty_def]
    ring
  rw [← hs₀]
  have hsinh_s₀ : Real.sinh s₀ = g := sinh_log_sqrt_one_add_sq_add g
  rcases le_total s s₀ with hle | hle
  · have hmono : MonotoneOn f (Icc s s₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s s₀)
        (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      rw [(hderiv u).deriv]
      have hu_le : u ≤ s₀ := (interior_subset hu).2
      have hsh : Real.sinh u ≤ Real.sinh s₀ := Real.sinh_le_sinh.mpr hu_le
      linarith
    exact hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  · have hanti : AntitoneOn f (Icc s₀ s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ s)
        (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      rw [(hderiv u).deriv]
      have hu_ge : s₀ ≤ u := (interior_subset hu).1
      have hsh : Real.sinh s₀ ≤ Real.sinh u := Real.sinh_le_sinh.mpr hu_ge
      linarith
    exact hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle

/-- Nonnegativity of `unitGrowthPenalty`. -/
theorem unitGrowthPenalty_nonneg (g : ℝ) : 0 ≤ unitGrowthPenalty g := by
  simpa using mul_sub_cosh_sub_one_le_unitGrowthPenalty g 0

/-- `unitGrowthPenalty g` vanishes if and only if `g = 0`. -/
theorem unitGrowthPenalty_eq_zero_iff (g : ℝ) : unitGrowthPenalty g = 0 ↔ g = 0 := by
  constructor
  · intro hg
    by_contra hne
    set s₀ : ℝ := Real.log (Real.sqrt (1 + g ^ 2) + g)
    have hs₀_ne : s₀ ≠ 0 := by
      intro h0
      have hsh := sinh_log_sqrt_one_add_sq_add g
      rw [show Real.log (Real.sqrt (1 + g ^ 2) + g) = s₀ from rfl, h0, Real.sinh_zero] at hsh
      exact hne hsh.symm
    set f : ℝ → ℝ := fun u ↦ g * u - (Real.cosh u - 1)
    have hf0 : f 0 = 0 := by simp [f]
    have hfs₀ : f s₀ = unitGrowthPenalty g := by
      dsimp only [f]
      rw [cosh_log_sqrt_one_add_sq_add, unitGrowthPenalty_def]
      ring
    have hderiv : ∀ u, HasDerivAt f (g - Real.sinh u) u := fun u ↦ by
      have h1 : HasDerivAt (fun x ↦ g * x) g u := by
        simpa using (hasDerivAt_id u).const_mul g
      have h2 : HasDerivAt (fun x ↦ Real.cosh x - 1) (Real.sinh u) u :=
        (Real.hasDerivAt_cosh u).sub_const 1
      exact h1.sub h2
    have hsh₀ : Real.sinh s₀ = g := sinh_log_sqrt_one_add_sq_add g
    rcases lt_or_gt_of_ne hs₀_ne with hlt | hgt
    · have hanti : StrictAntiOn f (Icc s₀ 0) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc s₀ 0)
          (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt) ?_
        intro u hu
        rw [(hderiv u).deriv]
        rw [interior_Icc] at hu
        have hsh : Real.sinh s₀ < Real.sinh u := Real.sinh_strictMono hu.1
        linarith
      have : f 0 < f s₀ := hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
      linarith
    · have hmono : StrictMonoOn f (Icc 0 s₀) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 s₀)
          (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt) ?_
        intro u hu
        rw [(hderiv u).deriv]
        rw [interior_Icc] at hu
        have hsh : Real.sinh u < Real.sinh s₀ := Real.sinh_strictMono hu.2
        linarith
      have : f 0 < f s₀ := hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
      linarith
  · rintro rfl
    exact unitGrowthPenalty_zero

/-- Nonnegativity of `growthPenalty ν lam g` whenever `0 ≤ lam`. -/
theorem growthPenalty_nonneg (ν : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (g : ℝ) :
    0 ≤ growthPenalty ν lam g := by
  rw [growthPenalty_def]
  exact mul_nonneg (mul_nonneg (sq_nonneg ν) hlam) (unitGrowthPenalty_nonneg _)

/-- Exact Legendre–Fenchel conjugate of `s ↦ cosh s - 1` on `TauCeti.fenchelConjugate`:
$(\cosh - 1)^*(g) = \Psi(g)$. -/
theorem fenchelConjugate_cosh_sub_one (g : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun s : ℝ ↦ ((Real.cosh s - 1 : ℝ) : EReal)) g = (unitGrowthPenalty g : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun s ↦ ?_
    change ((s * g : ℝ) : EReal) - ((Real.cosh s - 1 : ℝ) : EReal) ≤
      (unitGrowthPenalty g : EReal)
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, mul_comm s g]
    exact mul_sub_cosh_sub_one_le_unitGrowthPenalty g s
  · set s₀ : ℝ := Real.log (Real.sqrt (1 + g ^ 2) + g)
    have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun s : ℝ ↦ ((Real.cosh s - 1 : ℝ) : EReal)) s₀ g
    have heq : (unitGrowthPenalty g : EReal) =
        ((LinearMap.mul ℝ ℝ s₀ g : ℝ) : EReal) - ((Real.cosh s₀ - 1 : ℝ) : EReal) := by
      change (unitGrowthPenalty g : EReal) =
        ((s₀ * g : ℝ) : EReal) - ((Real.cosh s₀ - 1 : ℝ) : EReal)
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff, cosh_log_sqrt_one_add_sq_add,
        unitGrowthPenalty_def]
      ring
    exact heq.le.trans hle

/-- Real supremum characterization of `unitGrowthPenalty` as the Legendre transform of
`s ↦ cosh s - 1`. -/
theorem sSup_mul_sub_cosh_sub_one (g : ℝ) :
    sSup {y : ℝ | ∃ s : ℝ, y = g * s - (Real.cosh s - 1)} = unitGrowthPenalty g := by
  set S : Set ℝ := {y : ℝ | ∃ s : ℝ, y = g * s - (Real.cosh s - 1)}
  have hmem : unitGrowthPenalty g ∈ S := by
    refine ⟨Real.log (Real.sqrt (1 + g ^ 2) + g), ?_⟩
    rw [cosh_log_sqrt_one_add_sq_add, unitGrowthPenalty_def]
    ring
  have hbdd : BddAbove S := by
    refine ⟨unitGrowthPenalty g, ?_⟩
    rintro y ⟨s, rfl⟩
    exact mul_sub_cosh_sub_one_le_unitGrowthPenalty g s
  refine le_antisymm ?_ (le_csSup hbdd hmem)
  refine csSup_le ⟨unitGrowthPenalty g, hmem⟩ ?_
  rintro y ⟨s, rfl⟩
  exact mul_sub_cosh_sub_one_le_unitGrowthPenalty g s

/-- Pointwise Fenchel–Young upper bound for `dualGrowthPenalty` and `growthPenalty`. -/
theorem mul_sub_dualGrowthPenalty_le_growthPenalty {ν lam : ℝ} (hν : ν ≠ 0) (hlam : 0 < lam)
    (g s : ℝ) :
    g * s - dualGrowthPenalty ν lam s ≤ growthPenalty ν lam g := by
  have hν2 : 0 < ν ^ 2 := sq_pos_of_ne_zero hν
  have hunit := mul_sub_cosh_sub_one_le_unitGrowthPenalty (g / lam) (s / ν ^ 2)
  have hmul := mul_le_mul_of_nonneg_left hunit (mul_nonneg hν2.le hlam.le)
  have hlhs : ν ^ 2 * lam * (g / lam * (s / ν ^ 2) - (Real.cosh (s / ν ^ 2) - 1)) =
      g * s - dualGrowthPenalty ν lam s := by
    rw [dualGrowthPenalty_def]
    field_simp [hν, hlam.ne']
  rw [hlhs, ← growthPenalty_def] at hmul
  exact hmul

/-- Exact Legendre–Fenchel conjugate of `dualGrowthPenalty ν lam` on `TauCeti.fenchelConjugate`:
for `ν ≠ 0` and `0 < lam`, $(\Psi^*_{\nu,\lambda})^*(g) = \Psi_{\nu,\lambda}(g)$. -/
theorem fenchelConjugate_dualGrowthPenalty {ν lam : ℝ} (hν : ν ≠ 0) (hlam : 0 < lam) (g : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun s : ℝ ↦ (dualGrowthPenalty ν lam s : EReal)) g = (growthPenalty ν lam g : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun s ↦ ?_
    change ((s * g : ℝ) : EReal) - (dualGrowthPenalty ν lam s : EReal) ≤
      (growthPenalty ν lam g : EReal)
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, mul_comm s g]
    exact mul_sub_dualGrowthPenalty_le_growthPenalty hν hlam g s
  · set s₀ : ℝ := ν ^ 2 * Real.log (Real.sqrt (1 + (g / lam) ^ 2) + g / lam)
    have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun s : ℝ ↦ (dualGrowthPenalty ν lam s : EReal)) s₀ g
    have hν2 : ν ^ 2 ≠ 0 := pow_ne_zero 2 hν
    have heq : (growthPenalty ν lam g : EReal) =
        ((LinearMap.mul ℝ ℝ s₀ g : ℝ) : EReal) - (dualGrowthPenalty ν lam s₀ : EReal) := by
      change (growthPenalty ν lam g : EReal) =
        ((s₀ * g : ℝ) : EReal) - (dualGrowthPenalty ν lam s₀ : EReal)
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff, growthPenalty_def, dualGrowthPenalty_def,
        unitGrowthPenalty_def]
      have hdiv : s₀ / ν ^ 2 = Real.log (Real.sqrt (1 + (g / lam) ^ 2) + g / lam) := by
        dsimp only [s₀]
        exact mul_div_cancel_left₀ _ hν2
      rw [hdiv, cosh_log_sqrt_one_add_sq_add]
      dsimp only [s₀]
      field_simp [hlam.ne']
      ring
    exact heq.le.trans hle

/-- Real supremum characterization of `growthPenalty ν lam` as the Legendre transform of
`dualGrowthPenalty ν lam` for `ν ≠ 0` and `0 < lam`. -/
theorem sSup_mul_sub_dualGrowthPenalty {ν lam : ℝ} (hν : ν ≠ 0) (hlam : 0 < lam) (g : ℝ) :
    sSup {y : ℝ | ∃ s : ℝ, y = g * s - dualGrowthPenalty ν lam s} = growthPenalty ν lam g := by
  set S : Set ℝ := {y : ℝ | ∃ s : ℝ, y = g * s - dualGrowthPenalty ν lam s}
  have hν2 : ν ^ 2 ≠ 0 := pow_ne_zero 2 hν
  have hmem : growthPenalty ν lam g ∈ S := by
    refine ⟨ν ^ 2 * Real.log (Real.sqrt (1 + (g / lam) ^ 2) + g / lam), ?_⟩
    rw [growthPenalty_def, dualGrowthPenalty_def, unitGrowthPenalty_def,
      mul_div_cancel_left₀ _ hν2, cosh_log_sqrt_one_add_sq_add]
    field_simp [hlam.ne']
    ring
  have hbdd : BddAbove S := by
    refine ⟨growthPenalty ν lam g, ?_⟩
    rintro y ⟨s, rfl⟩
    exact mul_sub_dualGrowthPenalty_le_growthPenalty hν hlam g s
  refine le_antisymm ?_ (le_csSup hbdd hmem)
  refine csSup_le ⟨growthPenalty ν lam g, hmem⟩ ?_
  rintro y ⟨s, rfl⟩
  exact mul_sub_dualGrowthPenalty_le_growthPenalty hν hlam g s

/-- First derivative of `unitGrowthPenalty` equals `g ↦ log (sqrt (1 + g ^ 2) + g)`. -/
theorem hasDerivAt_unitGrowthPenalty (g : ℝ) :
    HasDerivAt unitGrowthPenalty (Real.log (Real.sqrt (1 + g ^ 2) + g)) g := by
  have h1g : (1 : ℝ) + g ^ 2 ≠ 0 := by positivity
  have harg : 0 < Real.sqrt (1 + g ^ 2) + g := sqrt_one_add_sq_add_pos g
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * g) g := by
    convert (hasDerivAt_pow 2 g).const_add (1 : ℝ) using 1
    ring
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      (2 * g / (2 * Real.sqrt (1 + g ^ 2))) g := hsq.sqrt h1g
  have hsum : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) + x)
      (2 * g / (2 * Real.sqrt (1 + g ^ 2)) + 1) g := hsqrt.add (hasDerivAt_id g)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (Real.sqrt (1 + x ^ 2) + x))
      ((2 * g / (2 * Real.sqrt (1 + g ^ 2)) + 1) / (Real.sqrt (1 + g ^ 2) + g)) g :=
    hsum.log harg.ne'
  have hmul : HasDerivAt (fun x : ℝ ↦ x * Real.log (Real.sqrt (1 + x ^ 2) + x))
      (1 * Real.log (Real.sqrt (1 + g ^ 2) + g) +
        g * ((2 * g / (2 * Real.sqrt (1 + g ^ 2)) + 1) / (Real.sqrt (1 + g ^ 2) + g))) g :=
    (hasDerivAt_id g).mul hlog
  have hall := ((hasDerivAt_const g (1 : ℝ)).sub hsqrt).add hmul
  have hsqrt_ne : Real.sqrt (1 + g ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsimp : 0 - 2 * g / (2 * Real.sqrt (1 + g ^ 2)) +
      (1 * Real.log (Real.sqrt (1 + g ^ 2) + g) +
        g * ((2 * g / (2 * Real.sqrt (1 + g ^ 2)) + 1) / (Real.sqrt (1 + g ^ 2) + g))) =
      Real.log (Real.sqrt (1 + g ^ 2) + g) := by
    field_simp [hsqrt_ne, harg.ne']
    ring
  rw [hsimp] at hall
  exact hall

/-- Derivative of `g ↦ log (sqrt (1 + g ^ 2) + g)` equals `(sqrt (1 + g ^ 2))⁻¹`. -/
theorem hasDerivAt_asinh_log (g : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (Real.sqrt (1 + x ^ 2) + x))
      (Real.sqrt (1 + g ^ 2))⁻¹ g := by
  have h1g : (1 : ℝ) + g ^ 2 ≠ 0 := by positivity
  have harg : 0 < Real.sqrt (1 + g ^ 2) + g := sqrt_one_add_sq_add_pos g
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * g) g := by
    convert (hasDerivAt_pow 2 g).const_add (1 : ℝ) using 1
    ring
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      (2 * g / (2 * Real.sqrt (1 + g ^ 2))) g := hsq.sqrt h1g
  have hsum : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) + x)
      (2 * g / (2 * Real.sqrt (1 + g ^ 2)) + 1) g := hsqrt.add (hasDerivAt_id g)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (Real.sqrt (1 + x ^ 2) + x))
      ((2 * g / (2 * Real.sqrt (1 + g ^ 2)) + 1) / (Real.sqrt (1 + g ^ 2) + g)) g :=
    hsum.log harg.ne'
  have hsqrt_ne : Real.sqrt (1 + g ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsimp : (2 * g / (2 * Real.sqrt (1 + g ^ 2)) + 1) / (Real.sqrt (1 + g ^ 2) + g) =
      (Real.sqrt (1 + g ^ 2))⁻¹ := by
    field_simp [hsqrt_ne, harg.ne']
    ring
  rw [hsimp] at hlog
  exact hlog

/-- Quartic error bound $|\Psi(g) - g^2 / 2| \le g^4 / 8$ for every real `g`, establishing both
the third-order remainder estimate $\Psi(g) = \frac{1}{2}g^2 + o(g^3)$ and an explicit global
error bound. -/
theorem abs_unitGrowthPenalty_sub_sq_div_two_le (g : ℝ) :
    |unitGrowthPenalty g - g ^ 2 / 2| ≤ g ^ 4 / 8 := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x →
      -(x ^ 4 / 8) ≤ unitGrowthPenalty x - x ^ 2 / 2 ∧ unitGrowthPenalty x - x ^ 2 / 2 ≤ 0 by
    rcases le_total 0 g with hg | hg
    · obtain ⟨hlo, hhi⟩ := hnonneg g hg
      rw [abs_le]
      exact ⟨hlo, hhi.trans (by positivity)⟩
    · have hng : 0 ≤ -g := neg_nonneg.mpr hg
      obtain ⟨hlo, hhi⟩ := hnonneg (-g) hng
      rw [unitGrowthPenalty_neg, show (-g) ^ 2 = g ^ 2 by ring,
        show (-g) ^ 4 = g ^ 4 by ring] at hlo
      rw [unitGrowthPenalty_neg, show (-g) ^ 2 = g ^ 2 by ring] at hhi
      rw [abs_le]
      exact ⟨hlo, hhi.trans (by positivity)⟩
  have hstep2 : ∀ t : ℝ, -(t ^ 2 / 2) ≤ (Real.sqrt (1 + t ^ 2))⁻¹ - 1 ∧
      (Real.sqrt (1 + t ^ 2))⁻¹ - 1 ≤ 0 := fun t ↦ by
    have hge1 : 1 ≤ Real.sqrt (1 + t ^ 2) := by
      have h1 : Real.sqrt 1 ≤ Real.sqrt (1 + t ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
      rwa [Real.sqrt_one] at h1
    have hpos : 0 < Real.sqrt (1 + t ^ 2) := by linarith
    constructor
    · suffices hmul : (1 - t ^ 2 / 2) * Real.sqrt (1 + t ^ 2) ≤ 1 by
        have hdiv : 1 - t ^ 2 / 2 ≤ 1 / Real.sqrt (1 + t ^ 2) :=
          (le_div_iff₀ hpos).mpr hmul
        rw [one_div] at hdiv
        linarith
      by_cases hsign : 1 - t ^ 2 / 2 ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hsign hpos.le).trans zero_le_one
      · push Not at hsign
        have hsq : ((1 - t ^ 2 / 2) * Real.sqrt (1 + t ^ 2)) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hpoly : 1 ^ 2 - (1 - t ^ 2 / 2) ^ 2 * (1 + t ^ 2) =
              t ^ 4 * (3 - t ^ 2) / 4 := by ring
          have h3 : 0 ≤ 3 - t ^ 2 := by linarith
          have hnn : 0 ≤ t ^ 4 * (3 - t ^ 2) / 4 :=
            div_nonneg (mul_nonneg (by positivity) h3) (by norm_num)
          linarith
        nlinarith [mul_pos hsign hpos]
    · exact sub_nonpos.mpr (inv_le_one_of_one_le₀ hge1)
  have hstep1 : ∀ y : ℝ, 0 ≤ y →
      -(y ^ 3 / 6) ≤ Real.log (Real.sqrt (1 + y ^ 2) + y) - y ∧
        Real.log (Real.sqrt (1 + y ^ 2) + y) - y ≤ 0 := fun y hy ↦ by
    set φ₁ : ℝ → ℝ := fun t ↦ Real.log (Real.sqrt (1 + t ^ 2) + t) - t + t ^ 3 / 6
    set ψ₁ : ℝ → ℝ := fun t ↦ Real.log (Real.sqrt (1 + t ^ 2) + t) - t
    have hdφ₁ : ∀ t, HasDerivAt φ₁ ((Real.sqrt (1 + t ^ 2))⁻¹ - 1 + t ^ 2 / 2) t := fun t ↦ by
      have h1 := (hasDerivAt_asinh_log t).sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (6 : ℝ) using 1
        ring
      exact h1.add h2
    have hdψ₁ : ∀ t, HasDerivAt ψ₁ ((Real.sqrt (1 + t ^ 2))⁻¹ - 1) t := fun t ↦
      (hasDerivAt_asinh_log t).sub (hasDerivAt_id t)
    have hφ₁_mono : MonotoneOn φ₁ (Icc 0 y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        (fun t _ ↦ (hdφ₁ t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hdφ₁ t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
      rw [(hdφ₁ t).deriv]
      linarith [(hstep2 t).1]
    have hψ₁_anti : AntitoneOn ψ₁ (Icc 0 y) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 y)
        (fun t _ ↦ (hdψ₁ t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hdψ₁ t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
      rw [(hdψ₁ t).deriv]
      exact (hstep2 t).2
    have hlo := hφ₁_mono (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
    have hhi := hψ₁_anti (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
    have hφ0 : φ₁ 0 = 0 := by simp [φ₁]
    have hψ0 : ψ₁ 0 = 0 := by simp [ψ₁]
    rw [hφ0] at hlo
    rw [hψ0] at hhi
    exact ⟨by dsimp only [φ₁] at hlo; linarith, hhi⟩
  intro x hx
  set φ₀ : ℝ → ℝ := fun t ↦ unitGrowthPenalty t - t ^ 2 / 2 + t ^ 4 / 8
  set ψ₀ : ℝ → ℝ := fun t ↦ unitGrowthPenalty t - t ^ 2 / 2
  have hdφ₀ : ∀ t, HasDerivAt φ₀
      (Real.log (Real.sqrt (1 + t ^ 2) + t) - t + t ^ 3 / 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 8) (t ^ 3 / 2) t := by
      convert (hasDerivAt_pow 4 t).div_const (8 : ℝ) using 1
      ring
    exact ((hasDerivAt_unitGrowthPenalty t).sub h1).add h2
  have hdψ₀ : ∀ t, HasDerivAt ψ₀ (Real.log (Real.sqrt (1 + t ^ 2) + t) - t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1
      ring
    exact (hasDerivAt_unitGrowthPenalty t).sub h1
  have hφ₀_mono : MonotoneOn φ₀ (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t _ ↦ (hdφ₀ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdφ₀ t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hdφ₀ t).deriv]
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have h1 := (hstep1 t ht0).1
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
    linarith
  have hψ₀_anti : AntitoneOn ψ₀ (Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (fun t _ ↦ (hdψ₀ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdψ₀ t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hdψ₀ t).deriv]
    exact (hstep1 t (interior_subset ht).1).2
  have hlo := hφ₀_mono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hhi := hψ₀_anti (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hφ0 : φ₀ 0 = 0 := by simp [φ₀]
  have hψ0 : ψ₀ 0 = 0 := by simp [ψ₀]
  rw [hφ0] at hlo
  rw [hψ0] at hhi
  exact ⟨by dsimp only [φ₀] at hlo; linarith, hhi⟩

/-- Second-order Taylor expansion of `unitGrowthPenalty` at `0`:
$\Psi(g) = \frac{1}{2}g^2 + o(g^3)$ as $g \to 0$. -/
theorem isLittleO_unitGrowthPenalty_sub_sq :
    (fun g : ℝ ↦ unitGrowthPenalty g - g ^ 2 / 2) =o[𝓝 0] (fun g : ℝ ↦ g ^ 3) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < 8 * c by positivity)] with g hg
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hle := abs_unitGrowthPenalty_sub_sq_div_two_le g
  have hpow : g ^ 4 / 8 = (|g| / 8) * |g| ^ 3 := by
    rw [show g ^ 4 = |g| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    ring
  rw [hpow] at hle
  have hcoeff : |g| / 8 ≤ c := by linarith
  exact hle.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-- Second-order WFR Taylor expansion of `growthPenalty ν lam` at `0`: for `0 < lam`,
$\Psi_{\nu,\lambda}(g) = \frac{\nu^2}{2\lambda} g^2 + o(g^3)$ as $g \to 0$. -/
theorem isLittleO_growthPenalty_sub_sq (ν : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (fun g : ℝ ↦ growthPenalty ν lam g - (ν ^ 2 / (2 * lam)) * g ^ 2) =o[𝓝 0]
      (fun g : ℝ ↦ g ^ 3) := by
  have hcomp : (fun g : ℝ ↦ unitGrowthPenalty (g / lam) - (g / lam) ^ 2 / 2) =o[𝓝 0]
      (fun g : ℝ ↦ (g / lam) ^ 3) := by
    have htend : Tendsto (fun g : ℝ ↦ g / lam) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.div_const lam).tendsto (0 : ℝ)
    exact isLittleO_unitGrowthPenalty_sub_sq.comp_tendsto htend
  have hscaled := hcomp.const_mul_left (ν ^ 2 * lam)
  have hlhs : (fun g : ℝ ↦ ν ^ 2 * lam * (unitGrowthPenalty (g / lam) - (g / lam) ^ 2 / 2)) =
      fun g : ℝ ↦ growthPenalty ν lam g - (ν ^ 2 / (2 * lam)) * g ^ 2 := by
    ext g
    rw [growthPenalty_def]
    field_simp [hlam.ne']
  have hrhs : (fun g : ℝ ↦ (g / lam) ^ 3) = fun g : ℝ ↦ (lam⁻¹) ^ 3 * g ^ 3 := by
    ext g
    rw [div_eq_inv_mul, mul_pow]
  rw [hlhs, hrhs] at hscaled
  exact hscaled.of_const_mul_right

/-- Identification of the WFR growth-penalty parameter $\delta = \nu / \sqrt{\lambda}$:
for `0 < lam`, $\nu^2 / (2\lambda) = \delta^2 / 2$. -/
theorem wfrParam_sq_div_two (ν : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ν ^ 2 / (2 * lam) = (ν / Real.sqrt lam) ^ 2 / 2 := by
  rw [div_pow, Real.sq_sqrt hlam.le]
  ring

/-- Balanced SF²M no-growth limit at `g = 0`: `growthPenalty ν lam 0 → 0` as `lam → 0⁺`. -/
theorem tendsto_growthPenalty_zero (ν : ℝ) :
    Tendsto (fun lam : ℝ ↦ growthPenalty ν lam 0) (𝓝[>] 0) (𝓝 0) := by
  simp only [growthPenalty_zero]
  exact tendsto_const_nhds

/-- Balanced SF²M no-growth limit for `g ≠ 0` and `ν ≠ 0`:
$\lim_{\lambda \to 0^+} \Psi_{\nu,\lambda}(g) = +\infty$. -/
theorem tendsto_growthPenalty_atTop_of_ne_zero {ν g : ℝ} (hν : ν ≠ 0) (hg : g ≠ 0) :
    Tendsto (fun lam : ℝ ↦ growthPenalty ν lam g) (𝓝[>] 0) atTop := by
  have habs_pos : 0 < |g| := abs_pos.mpr hg
  have hν2_pos : 0 < ν ^ 2 := sq_pos_of_ne_zero hν
  have hlower : ∀ lam : ℝ, 0 < lam →
      ν ^ 2 * |g| * (Real.log (|g| / lam) - 1) ≤ growthPenalty ν lam g := fun lam hlam ↦ by
    have hunit_eq : growthPenalty ν lam g = growthPenalty ν lam |g| := by
      rcases le_total 0 g with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, growthPenalty_neg]
    rw [hunit_eq, growthPenalty_def, unitGrowthPenalty_def]
    set u : ℝ := |g| / lam
    have hu_pos : 0 < u := div_pos habs_pos hlam
    have hsqrt_le : Real.sqrt (1 + u ^ 2) ≤ 1 + u := by
      have hsq : 1 + u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
      calc Real.sqrt (1 + u ^ 2) ≤ Real.sqrt ((1 + u) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 + u := Real.sqrt_sq (by linarith)
    have hlog_ge : Real.log u ≤ Real.log (Real.sqrt (1 + u ^ 2) + u) :=
      Real.log_le_log hu_pos (by linarith [Real.sqrt_nonneg (1 + u ^ 2)])
    have hineq : u * (Real.log u - 1) ≤
        1 - Real.sqrt (1 + u ^ 2) + u * Real.log (Real.sqrt (1 + u ^ 2) + u) := by
      have h1 : u * Real.log u ≤ u * Real.log (Real.sqrt (1 + u ^ 2) + u) :=
        mul_le_mul_of_nonneg_left hlog_ge hu_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hineq (mul_nonneg hν2_pos.le hlam.le)
    have hlhs : ν ^ 2 * lam * (u * (Real.log u - 1)) =
        ν ^ 2 * |g| * (Real.log (|g| / lam) - 1) := by
      dsimp only [u]
      field_simp [hlam.ne']
    linarith
  have htend_div : Tendsto (fun lam : ℝ ↦ |g| / lam) (𝓝[>] 0) atTop := by
    have h := tendsto_inv_nhdsGT_zero.const_mul_atTop habs_pos
    simpa [div_eq_mul_inv] using h
  have htend_low : Tendsto (fun lam : ℝ ↦ ν ^ 2 * |g| * (Real.log (|g| / lam) - 1))
      (𝓝[>] 0) atTop := by
    have hlog : Tendsto (fun lam : ℝ ↦ Real.log (|g| / lam)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp htend_div
    have hsub : Tendsto (fun lam : ℝ ↦ Real.log (|g| / lam) - 1) (𝓝[>] 0) atTop := by
      simpa [sub_eq_add_neg] using hlog.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    exact hsub.const_mul_atTop (mul_pos hν2_pos habs_pos)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ htend_low
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact hlower lam hlam

end GrowthPenalty

end Papers.arxiv_2605_00545
