module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_21122.Contrast

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRight

/-!
# Continuum Orthogonal Hinge Projections and Population Recursion for LABS

This module formalizes the continuum $L^2(\alpha, \beta)$ orthogonal hinge projection
$\Psi^{\alpha\beta}_v$, the closed-form Gram inner products, the noiseless population profile
$\bar D_{\alpha\beta}(v)$, the population LABS recursion $\mathrm{POP}(\alpha, \beta)$,
exact population recovery under termination, and the non-degeneracy condition on population
tree nodes.

## Main declarations
- `continuumProjHinge`, `integral_continuumProjHinge_one`, `integral_continuumProjHinge_id`,
  `continuum_inner_unit`, `continuum_normSq_unit`, `continuum_inner_scaling`: explicit
  $L^2(\alpha, \beta)$ orthogonal projection of hinges onto $\mathrm{span}\{1, u\}^\perp$ and
  its Gram inner products and scaling law.
- `unitGram`, `unitGram_symm`, `unitGram_eq_inner`, `popLiveKinks`, `popProfileSubset`,
  `popProfile`, `popAmplitude`, `popArgmax`, `popProfileSubset_tendsto_zero_left`,
  `popProfileSubset_tendsto_zero_right`, `popAmplitude_pos_of_nonempty`, `popArgmax_mem`,
  `popArgmax_singleton`: noiseless profile and its leftmost maximizer.
- `popRun`, `IsPopClosed`, `PopTerminates`, `popTree`, `pop`, `pop_eq_liveKinks`,
  `pop_root_eq_image`, `PopNonDegenerate`: population LABS recursion, exact kink recovery, and
  non-degeneracy.

## Source correspondence
Formalizes Section 4.2 (`\ref{def:pop}`, `\ref{prop:popexact}`, `\ref{ass:term}`,
`\ref{ass:nondeg}`) and Supplement Section S3.1 (`\ref{lem:gram}`) of Piotr Fryzlewicz,
*"LABS: Extending the scope of binary segmentation via a look-ahead device"*, `arXiv:2608.21122v1`.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_21122

open scoped Topology

section ContinuumProjection

/-- The $L^2(\alpha, \beta)$ orthogonal projection
$\Psi^{\alpha\beta}_v(u) = \Pi^\perp_{\alpha\beta}[(u - v)_+]$ onto the orthogonal complement
of affine functions $\mathrm{span}\{\mathbf{1}, u\}$ on $(\alpha, \beta)$, extended by $0$
when $\beta \le \alpha$. -/
def continuumProjHinge (α β v u : ℝ) : ℝ :=
  if α < β then
    let w := (u - α) / (β - α)
    let v' := max 0 (min ((v - α) / (β - α)) 1)
    (β - α) * (max (w - v') 0 - (1 - v') ^ 2 * ((1 + 2 * v') * w - v'))
  else 0

/-- Definitional unfolding lemma for `continuumProjHinge`. -/
theorem continuumProjHinge_def (α β v u : ℝ) :
    continuumProjHinge α β v u =
      if α < β then
        let w := (u - α) / (β - α)
        let v' := max 0 (min ((v - α) / (β - α)) 1)
        (β - α) * (max (w - v') 0 - (1 - v') ^ 2 * ((1 + 2 * v') * w - v'))
      else 0 :=
  rfl

/-- Closed-form evaluation of `continuumProjHinge 0 1 v u` for $v \in [0, 1]$. -/
theorem continuumProjHinge_unit {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (u : ℝ) :
    continuumProjHinge 0 1 v u =
      max (u - v) 0 - (1 - v) ^ 2 * ((1 + 2 * v) * u - v) := by
  rw [continuumProjHinge, ite_eq_left (by norm_num : (0 : ℝ) < 1)]
  simp only [sub_zero, div_one, one_mul]
  rw [min_eq_left hv1, max_eq_right hv0]

private lemma continuumProjHinge_scale {α β : ℝ} (hαβ : α < β) (v u : ℝ) :
    continuumProjHinge α β v u =
      (β - α) * continuumProjHinge 0 1
        (max 0 (min ((v - α) / (β - α)) 1)) ((u - α) / (β - α)) := by
  rw [continuumProjHinge, ite_eq_left hαβ,
    continuumProjHinge_unit (le_max_left _ _) (max_le (by norm_num) (min_le_right _ _))]

private lemma integral_affine_mul_affine (a b A₁ B₁ A₂ B₂ : ℝ) :
    ∫ u in a..b, (A₁ * u + B₁) * (A₂ * u + B₂) =
      ((A₁ * A₂) / 3 * b ^ 3 + (A₁ * B₂ + A₂ * B₁) / 2 * b ^ 2 + B₁ * B₂ * b) -
      ((A₁ * A₂) / 3 * a ^ 3 + (A₁ * B₂ + A₂ * B₁) / 2 * a ^ 2 + B₁ * B₂ * a) := by
  let F : ℝ → ℝ := fun u ↦
    (A₁ * A₂) / 3 * u ^ 3 + (A₁ * B₂ + A₂ * B₁) / 2 * u ^ 2 + B₁ * B₂ * u
  have hF : ∀ u ∈ Set.uIcc a b, HasDerivAt F ((A₁ * u + B₁) * (A₂ * u + B₂)) u := by
    intro u _
    exact ((((hasDerivAt_pow 3 u).const_mul ((A₁ * A₂) / 3)).add
      ((hasDerivAt_pow 2 u).const_mul ((A₁ * B₂ + A₂ * B₁) / 2))).add
      ((hasDerivAt_id u).const_mul (B₁ * B₂))).congr_deriv (by ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) a b)

private lemma continuous_continuumProjHinge (α β v : ℝ) :
    Continuous (continuumProjHinge α β v) := by
  by_cases h : α < β
  · have heq : continuumProjHinge α β v = fun u ↦ (β - α) *
        (max ((u - α) / (β - α) - max 0 (min ((v - α) / (β - α)) 1)) 0 -
          (1 - max 0 (min ((v - α) / (β - α)) 1)) ^ 2 *
            ((1 + 2 * max 0 (min ((v - α) / (β - α)) 1)) * ((u - α) / (β - α)) -
              max 0 (min ((v - α) / (β - α)) 1))) := by
      ext u
      rw [continuumProjHinge_scale h v u,
        continuumProjHinge_unit (le_max_left _ _) (max_le (by norm_num) (min_le_right _ _))]
    rw [heq]; fun_prop
  · have heq : continuumProjHinge α β v = fun _ ↦ 0 :=
      funext fun u ↦ by simp [continuumProjHinge, h]
    rw [heq]; exact continuous_const

private lemma integral_comp_sub_div' (f : ℝ → ℝ) {c d : ℝ} (hd : d ≠ 0) (a b : ℝ) :
    ∫ u in a..b, f ((u - c) / d) = d * ∫ w in ((a - c) / d)..((b - c) / d), f w := by
  have hrew : (fun u ↦ f ((u - c) / d)) = (fun u ↦ f (d⁻¹ * u + -c / d)) := by ext u; ring_nf
  rw [hrew, intervalIntegral.integral_comp_mul_add f (inv_ne_zero hd)]
  simp only [inv_inv, smul_eq_mul]
  congr 2 <;> ring

private lemma integral_unit_proj_one {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∫ u in (0 : ℝ)..1, continuumProjHinge 0 1 v u = 0 := by
  have hcont := continuous_continuumProjHinge 0 1 v
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 v) (hcont.intervalIntegrable v 1)]
  have hL : ∫ u in (0 : ℝ)..v, continuumProjHinge 0 1 v u =
      ∫ u in (0 : ℝ)..v, (-(1 - v) ^ 2 * (1 + 2 * v) * u + (1 - v) ^ 2 * v) * (0 * u + 1) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hv0] at hu
    rw [continuumProjHinge_unit hv0 hv1, max_eq_right (by linarith [hu.2])]; ring
  have hR : ∫ u in v..1, continuumProjHinge 0 1 v u =
      ∫ u in v..1,
        ((1 - (1 - v) ^ 2 * (1 + 2 * v)) * u + ((1 - v) ^ 2 * v - v)) * (0 * u + 1) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hv1] at hu
    rw [continuumProjHinge_unit hv0 hv1, max_eq_left (by linarith [hu.1])]; ring
  rw [hL, hR, integral_affine_mul_affine, integral_affine_mul_affine]; ring

private lemma integral_unit_proj_id {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∫ u in (0 : ℝ)..1, u * continuumProjHinge 0 1 v u = 0 := by
  have hcont : Continuous fun u ↦ u * continuumProjHinge 0 1 v u :=
    continuous_id.mul (continuous_continuumProjHinge 0 1 v)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 v) (hcont.intervalIntegrable v 1)]
  have hL : ∫ u in (0 : ℝ)..v, u * continuumProjHinge 0 1 v u =
      ∫ u in (0 : ℝ)..v, (-(1 - v) ^ 2 * (1 + 2 * v) * u + (1 - v) ^ 2 * v) * (1 * u + 0) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hv0] at hu
    rw [continuumProjHinge_unit hv0 hv1, max_eq_right (by linarith [hu.2])]; ring
  have hR : ∫ u in v..1, u * continuumProjHinge 0 1 v u =
      ∫ u in v..1,
        ((1 - (1 - v) ^ 2 * (1 + 2 * v)) * u + ((1 - v) ^ 2 * v - v)) * (1 * u + 0) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hv1] at hu
    rw [continuumProjHinge_unit hv0 hv1, max_eq_left (by linarith [hu.1])]; ring
  rw [hL, hR, integral_affine_mul_affine, integral_affine_mul_affine]; ring

/-- Zero-mean orthogonality $\int_\alpha^\beta \Psi^{\alpha\beta}_v(u)\,du = 0$ of the
continuum projected hinge. -/
theorem integral_continuumProjHinge_one (α β v : ℝ) :
    ∫ u in α..β, continuumProjHinge α β v u = 0 := by
  by_cases hαβ : α < β
  · set v' := max 0 (min ((v - α) / (β - α)) 1)
    have hcongr : (∫ u in α..β, continuumProjHinge α β v u) =
        (β - α) * ∫ u in α..β, continuumProjHinge 0 1 v' ((u - α) / (β - α)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ continuumProjHinge_scale hαβ v u
    have hne : β - α ≠ 0 := sub_ne_zero.mpr hαβ.ne'
    rw [hcongr, integral_comp_sub_div' (continuumProjHinge 0 1 v') hne,
      sub_self, zero_div, div_self hne,
      integral_unit_proj_one (le_max_left _ _) (max_le (by norm_num) (min_le_right _ _)),
      mul_zero, mul_zero]
  · simp [continuumProjHinge, hαβ]

/-- Linear-trend orthogonality $\int_\alpha^\beta u\,\Psi^{\alpha\beta}_v(u)\,du = 0$ of the
continuum projected hinge. -/
theorem integral_continuumProjHinge_id (α β v : ℝ) :
    ∫ u in α..β, u * continuumProjHinge α β v u = 0 := by
  by_cases hαβ : α < β
  · set v' := max 0 (min ((v - α) / (β - α)) 1)
    have hne : β - α ≠ 0 := sub_ne_zero.mpr hαβ.ne'
    have hterm : ∀ u, u * continuumProjHinge α β v u =
        α * continuumProjHinge α β v u +
          (β - α) ^ 2 * (((u - α) / (β - α)) * continuumProjHinge 0 1 v' ((u - α) / (β - α))) := by
      intro u; rw [continuumProjHinge_scale hαβ v u]; field_simp; ring
    have hi1 : IntervalIntegrable (fun u ↦ α * continuumProjHinge α β v u)
        MeasureTheory.volume α β :=
      (continuous_const.mul (continuous_continuumProjHinge α β v)).intervalIntegrable α β
    have hi2 : IntervalIntegrable (fun u ↦
        (β - α) ^ 2 * (((u - α) / (β - α)) * continuumProjHinge 0 1 v' ((u - α) / (β - α))))
        MeasureTheory.volume α β :=
      (continuous_const.mul ((by fun_prop : Continuous fun u ↦ (u - α) / (β - α)).mul
        ((continuous_continuumProjHinge 0 1 v').comp (by fun_prop)))).intervalIntegrable α β
    rw [intervalIntegral.integral_congr fun u _ ↦ hterm u,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_continuumProjHinge_one, mul_zero, zero_add,
      integral_comp_sub_div' (fun w ↦ w * continuumProjHinge 0 1 v' w) hne,
      sub_self, zero_div, div_self hne,
      integral_unit_proj_id (le_max_left _ _) (max_le (by norm_num) (min_le_right _ _)),
      mul_zero, mul_zero]
  · simp [continuumProjHinge, hαβ]

/-- Closed-form $L^2(0, 1)$ inner product $\langle \Psi^{0,1}_p, \Psi^{0,1}_v \rangle$ for
$0 \le p \le v \le 1$, expressed in terms of $a = 1 - p$ and $b = 1 - v$. -/
theorem continuum_inner_unit {p v : ℝ} (hp0 : 0 ≤ p) (hpv : p ≤ v) (hv1 : v ≤ 1) :
    let a := 1 - p
    let b := 1 - v
    ∫ u in (0 : ℝ)..1, continuumProjHinge 0 1 p u * continuumProjHinge 0 1 v u =
      a * b ^ 2 / 2 - b ^ 3 / 6 - a ^ 2 * b ^ 2 + a ^ 2 * b ^ 3 / 2 +
        a ^ 3 * b ^ 2 / 2 - a ^ 3 * b ^ 3 / 3 := by
  have hp1 : p ≤ 1 := hpv.trans hv1
  have hv0 : 0 ≤ v := hp0.trans hpv
  have hcont : Continuous fun u ↦ continuumProjHinge 0 1 p u * continuumProjHinge 0 1 v u :=
    (continuous_continuumProjHinge 0 1 p).mul (continuous_continuumProjHinge 0 1 v)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 p) (hcont.intervalIntegrable p 1),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable p v) (hcont.intervalIntegrable v 1)]
  have h1 : ∫ u in (0 : ℝ)..p, continuumProjHinge 0 1 p u * continuumProjHinge 0 1 v u =
      ∫ u in (0 : ℝ)..p, (-(1 - p) ^ 2 * (1 + 2 * p) * u + (1 - p) ^ 2 * p) *
        (-(1 - v) ^ 2 * (1 + 2 * v) * u + (1 - v) ^ 2 * v) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hp0] at hu
    rw [continuumProjHinge_unit hp0 hp1, continuumProjHinge_unit hv0 hv1,
      max_eq_right (by linarith [hu.2]), max_eq_right (by linarith [hu.2, hpv])]; ring
  have h2 : ∫ u in p..v, continuumProjHinge 0 1 p u * continuumProjHinge 0 1 v u =
      ∫ u in p..v, ((1 - (1 - p) ^ 2 * (1 + 2 * p)) * u + ((1 - p) ^ 2 * p - p)) *
        (-(1 - v) ^ 2 * (1 + 2 * v) * u + (1 - v) ^ 2 * v) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hpv] at hu
    rw [continuumProjHinge_unit hp0 hp1, continuumProjHinge_unit hv0 hv1,
      max_eq_left (by linarith [hu.1]), max_eq_right (by linarith [hu.2])]; ring
  have h3 : ∫ u in v..1, continuumProjHinge 0 1 p u * continuumProjHinge 0 1 v u =
      ∫ u in v..1, ((1 - (1 - p) ^ 2 * (1 + 2 * p)) * u + ((1 - p) ^ 2 * p - p)) *
        ((1 - (1 - v) ^ 2 * (1 + 2 * v)) * u + ((1 - v) ^ 2 * v - v)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hv1] at hu
    rw [continuumProjHinge_unit hp0 hp1, continuumProjHinge_unit hv0 hv1,
      max_eq_left (by linarith [hu.1, hpv]), max_eq_left (by linarith [hu.1])]; ring
  rw [h1, h2, h3, integral_affine_mul_affine, integral_affine_mul_affine,
    integral_affine_mul_affine]; ring

/-- Simplified polynomial closed form of $\langle \Psi^{0,1}_p, \Psi^{0,1}_v \rangle$ for
$0 \le p \le v \le 1$. -/
theorem continuum_inner_unit_simplified {p v : ℝ} (hp0 : 0 ≤ p) (hpv : p ≤ v) (hv1 : v ≤ 1) :
    ∫ u in (0 : ℝ)..1, continuumProjHinge 0 1 p u * continuumProjHinge 0 1 v u =
      -p ^ 2 * (1 - v) ^ 2 * (2 * p * v + p - 3 * v) / 6 := by
  rw [continuum_inner_unit hp0 hpv hv1]; ring

/-- Closed-form $L^2(0, 1)$ squared norm $\|\Psi^{0,1}_v\|^2 = v^3 (1 - v)^3 / 3$ for
$0 \le v \le 1$. -/
theorem continuum_normSq_unit {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∫ u in (0 : ℝ)..1, continuumProjHinge 0 1 v u ^ 2 = v ^ 3 * (1 - v) ^ 3 / 3 := by
  have hsq : (∫ u in (0 : ℝ)..1, continuumProjHinge 0 1 v u ^ 2) =
      ∫ u in (0 : ℝ)..1, continuumProjHinge 0 1 v u * continuumProjHinge 0 1 v u :=
    intervalIntegral.integral_congr fun u _ ↦ sq _
  rw [hsq, continuum_inner_unit hv0 le_rfl hv1]; ring

private lemma continuum_inner_scaling_uncond {α β : ℝ} (hαβ : α < β) (p v : ℝ) :
    ∫ u in α..β, continuumProjHinge α β p u * continuumProjHinge α β v u =
      (β - α) ^ 3 *
        ∫ w in (0 : ℝ)..1,
          continuumProjHinge 0 1 (max 0 (min ((p - α) / (β - α)) 1)) w *
            continuumProjHinge 0 1 (max 0 (min ((v - α) / (β - α)) 1)) w := by
  have hden : 0 < β - α := sub_pos.mpr hαβ
  set p' := max 0 (min ((p - α) / (β - α)) 1)
  set v' := max 0 (min ((v - α) / (β - α)) 1)
  have hcongr :
      (∫ u in α..β, continuumProjHinge α β p u * continuumProjHinge α β v u) =
        (β - α) ^ 2 *
          ∫ u in α..β,
            continuumProjHinge 0 1 p' ((u - α) / (β - α)) *
              continuumProjHinge 0 1 v' ((u - α) / (β - α)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [continuumProjHinge_scale hαβ p u, continuumProjHinge_scale hαβ v u]; ring
  rw [hcongr, integral_comp_sub_div'
    (fun w ↦ continuumProjHinge 0 1 p' w * continuumProjHinge 0 1 v' w) hden.ne',
    sub_self, zero_div, div_self hden.ne']; ring

/-- Scaling relation for the $L^2(\alpha, \beta)$ inner product of continuum projected hinges
under the affine rescaling $w = (u - \alpha) / (\beta - \alpha)$. -/
theorem continuum_inner_scaling {α β p v : ℝ} (hαβ : α < β)
    (hp : p ∈ Set.Icc α β) (hv : v ∈ Set.Icc α β) :
    ∫ u in α..β, continuumProjHinge α β p u * continuumProjHinge α β v u =
      (β - α) ^ 3 *
        ∫ w in (0 : ℝ)..1,
          continuumProjHinge 0 1 ((p - α) / (β - α)) w *
            continuumProjHinge 0 1 ((v - α) / (β - α)) w := by
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hp0 : 0 ≤ (p - α) / (β - α) := div_nonneg (sub_nonneg.mpr hp.1) hden.le
  have hp1 : (p - α) / (β - α) ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hp.2 α)
  have hv0 : 0 ≤ (v - α) / (β - α) := div_nonneg (sub_nonneg.mpr hv.1) hden.le
  have hv1 : (v - α) / (β - α) ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hv.2 α)
  rw [continuum_inner_scaling_uncond hαβ p v,
    min_eq_left hp1, max_eq_right hp0, min_eq_left hv1, max_eq_right hv0]

end ContinuumProjection

section PopulationProfile

/-- Rescaled continuum Gram kernel on $[0, 1]^2$. -/
def unitGram (p v : ℝ) : ℝ :=
  -v ^ 2 * (1 - p) ^ 2 * (2 * v * p + v - 3 * p) / 6 + max (v - p) 0 ^ 3 / 6

/-- Definitional unfolding lemma for `unitGram`. -/
theorem unitGram_def (p v : ℝ) :
    unitGram p v = -v ^ 2 * (1 - p) ^ 2 * (2 * v * p + v - 3 * p) / 6 + max (v - p) 0 ^ 3 / 6 :=
  rfl

/-- Symmetry of the rescaled continuum Gram kernel `unitGram`. -/
theorem unitGram_symm (p v : ℝ) : unitGram p v = unitGram v p := by
  rcases le_total p v with h | h
  · rw [unitGram, unitGram, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [unitGram, unitGram, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring

/-- Closed-form evaluation of the unit-interval continuum hinge inner product via `unitGram`. -/
theorem unitGram_eq_inner {p v : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u in (0 : ℝ)..1, continuumProjHinge 0 1 p u * continuumProjHinge 0 1 v u =
      unitGram p v := by
  by_cases hpv : p ≤ v
  · rw [continuum_inner_unit_simplified hp.1 hpv hv.2, unitGram,
      max_eq_left (sub_nonneg.mpr hpv)]; ring
  · have hvp : v ≤ p := le_of_not_ge hpv
    have hcomm :
        (∫ u in (0 : ℝ)..1, continuumProjHinge 0 1 p u * continuumProjHinge 0 1 v u) =
          ∫ u in (0 : ℝ)..1, continuumProjHinge 0 1 v u * continuumProjHinge 0 1 p u :=
      intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
    rw [hcomm, continuum_inner_unit_simplified hv.1 hvp hp.2, unitGram,
      max_eq_right (sub_nonpos.mpr hvp)]; ring

private lemma unitGram_zero {v : ℝ} (hv0 : 0 ≤ v) : unitGram 0 v = 0 := by
  rw [unitGram, max_eq_left (by linarith)]; ring

private lemma unitGram_one {v : ℝ} (hv1 : v ≤ 1) : unitGram 1 v = 0 := by
  rw [unitGram, max_eq_right (by linarith)]; ring

/-- The set $V(\alpha, \beta) = \{j : \alpha < q_j < \beta\}$ of live kinks strictly inside
the population window $(\alpha, \beta)$. -/
def popLiveKinks {N : ℕ} (q : Fin N → ℝ) (α β : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun j ↦ α < q j ∧ q j < β)

/-- Definitional unfolding lemma for `popLiveKinks`. -/
theorem popLiveKinks_def {N : ℕ} (q : Fin N → ℝ) (α β : ℝ) :
    popLiveKinks q α β = Finset.univ.filter (fun j ↦ α < q j ∧ q j < β) :=
  rfl

/-- Membership characterization for `popLiveKinks`. -/
@[simp, grind =]
theorem mem_popLiveKinks {N : ℕ} {q : Fin N → ℝ} {α β : ℝ} {j : Fin N} :
    j ∈ popLiveKinks q α β ↔ α < q j ∧ q j < β := by
  simp [popLiveKinks]

/-- The noiseless population contrast profile
$\bar D_{\alpha\beta}[V](v) = \sum_{j \in V} d_j \langle \Psi^{\alpha\beta}_{q_j},
\Psi^{\alpha\beta}_v \rangle / \sqrt{\|\Psi^{\alpha\beta}_v\|^2}$ formed from the kink
subset $V$ on window $(\alpha, \beta)$. -/
def popProfileSubset {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N)) (α β v : ℝ) : ℝ :=
  (∑ j ∈ V, d j * ∫ u in α..β, continuumProjHinge α β (q j) u * continuumProjHinge α β v u) /
    Real.sqrt (∫ u in α..β, continuumProjHinge α β v u ^ 2)

/-- Definitional unfolding lemma for `popProfileSubset`. -/
theorem popProfileSubset_def {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N)) (α β v : ℝ) :
    popProfileSubset q d V α β v =
      (∑ j ∈ V, d j *
          ∫ u in α..β, continuumProjHinge α β (q j) u * continuumProjHinge α β v u) /
        Real.sqrt (∫ u in α..β, continuumProjHinge α β v u ^ 2) :=
  rfl

/-- The noiseless population profile $\bar D_{\alpha\beta}(v) = \bar D_{\alpha\beta}[V(\alpha,
\beta)](v)$ on $(\alpha, \beta)$. -/
def popProfile {N : ℕ} (q d : Fin N → ℝ) (α β v : ℝ) : ℝ :=
  popProfileSubset q d (popLiveKinks q α β) α β v

/-- Definitional unfolding lemma for `popProfile`. -/
theorem popProfile_def {N : ℕ} (q d : Fin N → ℝ) (α β v : ℝ) :
    popProfile q d α β v = popProfileSubset q d (popLiveKinks q α β) α β v :=
  rfl

/-- The population maximum absolute profile $\Lambda(\alpha, \beta) =
\sup_{v \in (\alpha, \beta)} |\bar D_{\alpha\beta}(v)|$. -/
def popAmplitude {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) : ℝ :=
  sSup ((fun v ↦ |popProfile q d α β v|) '' Set.Ioo α β)

/-- Definitional unfolding lemma for `popAmplitude`. -/
theorem popAmplitude_def {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) :
    popAmplitude q d α β = sSup ((fun v ↦ |popProfile q d α β v|) '' Set.Ioo α β) :=
  rfl

/-- The leftmost maximizer $c(\alpha, \beta) = \min \arg\max_{v \in (\alpha, \beta)}
|\bar D_{\alpha\beta}(v)|$. -/
def popArgmax {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) : ℝ :=
  sInf {v ∈ Set.Ioo α β | |popProfile q d α β v| = popAmplitude q d α β}

/-- Definitional unfolding lemma for `popArgmax`. -/
theorem popArgmax_def {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) :
    popArgmax q d α β =
      sInf {v ∈ Set.Ioo α β | |popProfile q d α β v| = popAmplitude q d α β} :=
  rfl

private lemma continuumNormSq_eq_zero_of_notMem_Ioo {α β v : ℝ} (hv : v ∉ Set.Ioo α β) :
    ∫ u in α..β, continuumProjHinge α β v u ^ 2 = 0 := by
  by_cases hαβ : α < β
  · have hsq : (∫ u in α..β, continuumProjHinge α β v u ^ 2) =
        ∫ u in α..β, continuumProjHinge α β v u * continuumProjHinge α β v u :=
      intervalIntegral.integral_congr fun u _ ↦ sq _
    rw [hsq, continuum_inner_scaling_uncond hαβ v v]
    have hden : 0 < β - α := sub_pos.mpr hαβ
    rcases le_or_gt v α with hva | hav
    · have hle : (v - α) / (β - α) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hva) hden.le
      rw [min_eq_left (hle.trans zero_le_one), max_eq_left hle,
        unitGram_eq_inner ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩,
        unitGram_zero le_rfl, mul_zero]
    · have hbv : β ≤ v := not_lt.mp fun h ↦ hv ⟨hav, h⟩
      have hge : 1 ≤ (v - α) / (β - α) := (one_le_div hden).mpr (sub_le_sub_right hbv α)
      rw [min_eq_right hge, max_eq_right zero_le_one,
        unitGram_eq_inner ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩,
        unitGram_one le_rfl, mul_zero]
  · simp [continuumProjHinge, hαβ]

private lemma popProfileSubset_eq_zero_of_notMem_Ioo {N : ℕ} (q d : Fin N → ℝ)
    (V : Finset (Fin N)) {α β v : ℝ} (hv : v ∉ Set.Ioo α β) :
    popProfileSubset q d V α β v = 0 := by
  rw [popProfileSubset, continuumNormSq_eq_zero_of_notMem_Ioo hv, Real.sqrt_zero, div_zero]

/-- Representation of `popProfileSubset` on $(\alpha, \beta)$ in terms of `unitGram`. -/
theorem popProfileSubset_eq_sum_unit {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β v : ℝ} (hαβ : α < β) (hv : v ∈ Set.Ioo α β) :
    let w := (v - α) / (β - α)
    popProfileSubset q d V α β v =
      (β - α) ^ (3 / 2 : ℝ) *
        ∑ j ∈ V, d j *
          (unitGram (max 0 (min ((q j - α) / (β - α)) 1)) w /
            Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3)) := by
  intro w
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hw0 : 0 < w := div_pos (sub_pos.mpr hv.1) hden
  have hw1 : w < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hv.2 α)
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hnorm : (∫ u in α..β, continuumProjHinge α β v u ^ 2) =
      (β - α) ^ 3 * (w ^ 3 * (1 - w) ^ 3 / 3) := by
    have hsq : (∫ u in α..β, continuumProjHinge α β v u ^ 2) =
        ∫ u in α..β, continuumProjHinge α β v u * continuumProjHinge α β v u :=
      intervalIntegral.integral_congr fun u _ ↦ sq _
    rw [hsq, continuum_inner_scaling hαβ ⟨hv.1.le, hv.2.le⟩ ⟨hv.1.le, hv.2.le⟩]
    have h1 : (∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 w x * continuumProjHinge 0 1 w x) =
        ∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 w x ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ (sq _).symm
    rw [h1, continuum_normSq_unit hw0.le hw1.le]
  have hnum :
      (∑ j ∈ V, d j *
          ∫ u in α..β, continuumProjHinge α β (q j) u * continuumProjHinge α β v u) =
        (β - α) ^ 3 *
          ∑ j ∈ V, d j * unitGram (max 0 (min ((q j - α) / (β - α)) 1)) w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [continuum_inner_scaling_uncond hαβ (q j) v, min_eq_left hw1.le, max_eq_right hw0.le,
      unitGram_eq_inner ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
        ⟨hw0.le, hw1.le⟩]; ring
  rw [popProfileSubset, hnum, hnorm, Real.sqrt_mul (by positivity)]
  have hpow : (β - α) ^ 3 / Real.sqrt ((β - α) ^ 3) = (β - α) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (β - α) 3, ← Real.rpow_mul hden.le,
      ← Real.rpow_sub hden]; norm_num
  rw [← div_mul_div_comm, hpow, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_div_assoc, mul_div_assoc]

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {α : Type*}
    {l : Filter α} {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma unitRatio_tendsto_zero_right {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Filter.Tendsto
      (fun w : ℝ ↦ unitGram p w / Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3))
      (𝓝[>] 0) (𝓝 0) := by
  by_cases hp : p = 0
  · subst hp
    exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [unitGram_zero (le_of_lt hw), zero_div])
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    have hev : (fun w : ℝ ↦ unitGram p w / Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3)) =ᶠ[𝓝[>] 0]
        fun w : ℝ ↦ -(1 - p) ^ 2 * Real.sqrt 3 / 6 *
          (Real.sqrt w * (2 * w * p + w - 3 * p) / (1 - w) ^ (3 / 2 : ℝ)) := by
      filter_upwards [Ioo_mem_nhdsGT hp_pos] with w hw
      have hw0 : 0 < w := hw.1
      have h1w : 0 < 1 - w := sub_pos.mpr (hw.2.trans_le hp1)
      rw [unitGram, max_eq_right (sub_nonpos.mpr hw.2.le)]
      have hsq : Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3) =
          w * Real.sqrt w * (1 - w) ^ (3 / 2 : ℝ) / Real.sqrt 3 := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          show w ^ 3 = w ^ 2 * w from by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hw0.le, Real.sqrt_eq_rpow (x := (1 - w) ^ 3),
          ← Real.rpow_natCast (1 - w) 3, ← Real.rpow_mul h1w.le]; norm_num
      have hsw : Real.sqrt w ≠ 0 := Real.sqrt_ne_zero'.mpr hw0
      have h1w_ne : (1 - w) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      calc (-w ^ 2 * (1 - p) ^ 2 * (2 * w * p + w - 3 * p) / 6 + 0 ^ 3 / 6) /
            Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3)
          = (-(Real.sqrt w ^ 2) ^ 2 * (1 - p) ^ 2 * (2 * w * p + w - 3 * p) / 6) /
              (Real.sqrt w ^ 2 * Real.sqrt w * (1 - w) ^ (3 / 2 : ℝ) / Real.sqrt 3) := by
            rw [hsq, Real.sq_sqrt hw0.le]; ring
        _ = -(1 - p) ^ 2 * Real.sqrt 3 / 6 *
              (Real.sqrt w * (2 * w * p + w - 3 * p) / (1 - w) ^ (3 / 2 : ℝ)) := by
            field_simp
    have hsub : Filter.Tendsto
        (fun w : ℝ ↦ -(1 - p) ^ 2 * Real.sqrt 3 / 6 *
          (Real.sqrt w * (2 * w * p + w - 3 * p) / (1 - w) ^ (3 / 2 : ℝ)))
        (𝓝 0) (𝓝 0) := by
      have hnum : ContinuousAt (fun w : ℝ ↦ Real.sqrt w * (2 * w * p + w - 3 * p)) 0 :=
        Real.continuous_sqrt.continuousAt.mul (by fun_prop)
      have hden : ContinuousAt (fun w : ℝ ↦ (1 - w) ^ (3 / 2 : ℝ)) 0 :=
        ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
      have ht : ContinuousAt (fun w : ℝ ↦ -(1 - p) ^ 2 * Real.sqrt 3 / 6 *
          (Real.sqrt w * (2 * w * p + w - 3 * p) / (1 - w) ^ (3 / 2 : ℝ))) 0 :=
        ContinuousAt.const_mul (hnum.div hden (by norm_num)) _
      rw [ContinuousAt, Real.sqrt_zero, zero_mul, zero_div, mul_zero] at ht
      exact ht
    exact (hsub.mono_left nhdsWithin_le_nhds).congr' hev.symm

private lemma unitRatio_tendsto_zero_left {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Filter.Tendsto
      (fun w : ℝ ↦ unitGram p w / Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3))
      (𝓝[<] 1) (𝓝 0) := by
  have hmap : Filter.Tendsto (fun w : ℝ ↦ 1 - w) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    have hc : ContinuousAt (fun w : ℝ ↦ 1 - w) 1 := by fun_prop
    have h0 : (1 : ℝ) - 1 = 0 := sub_self 1
    exact ⟨h0 ▸ hc.continuousWithinAt,
      by filter_upwards [self_mem_nhdsWithin] with w hw; exact sub_pos.mpr hw⟩
  have hcomp := (unitRatio_tendsto_zero_right (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)).comp hmap
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with w hw
  simp only [Function.comp_apply]
  rw [unitGram_symm (1 - p) (1 - w), unitGram_symm p w]
  have heq : unitGram (1 - w) (1 - p) = unitGram w p := by
    rcases le_total w p with h | h
    · rw [unitGram, unitGram, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [unitGram, unitGram, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [heq, show (1 - w) ^ 3 * (1 - (1 - w)) ^ 3 / 3 = w ^ 3 * (1 - w) ^ 3 / 3 by ring]

/-- Right-hand endpoint limit $\lim_{v \to \alpha^+} \bar D_{\alpha\beta}[V](v) = 0$. -/
theorem popProfileSubset_tendsto_zero_left {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β : ℝ} (hαβ : α < β) :
    Filter.Tendsto (popProfileSubset q d V α β) (𝓝[>] α) (𝓝 0) := by
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hw_tend : Filter.Tendsto (fun v ↦ (v - α) / (β - α)) (𝓝[>] α) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by have hc : ContinuousAt (fun v ↦ (v - α) / (β - α)) α := by fun_prop
              have h0 : (α - α) / (β - α) = 0 := by simp
              exact h0 ▸ hc.continuousWithinAt,
      by filter_upwards [self_mem_nhdsWithin] with v hv; exact div_pos (sub_pos.mpr hv) hden⟩
  have hsum : Filter.Tendsto
      (fun v ↦ (β - α) ^ (3 / 2 : ℝ) *
        ∑ j ∈ V, d j *
          (unitGram (max 0 (min ((q j - α) / (β - α)) 1)) ((v - α) / (β - α)) /
            Real.sqrt (((v - α) / (β - α)) ^ 3 * (1 - (v - α) / (β - α)) ^ 3 / 3)))
      (𝓝[>] α) (𝓝 0) := by
    have h := Filter.Tendsto.const_mul ((β - α) ^ (3 / 2 : ℝ))
      (tendsto_finset_sum' V fun j _ ↦ Filter.Tendsto.const_mul (d j)
        ((unitRatio_tendsto_zero_right (p := max 0 (min ((q j - α) / (β - α)) 1))
          (le_max_left _ _) (max_le (by norm_num) (min_le_right _ _))).comp hw_tend))
    simpa using h
  exact hsum.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hαβ] with v hv
    exact (popProfileSubset_eq_sum_unit q d V hαβ hv).symm)

/-- Left-hand endpoint limit $\lim_{v \to \beta^-} \bar D_{\alpha\beta}[V](v) = 0$. -/
theorem popProfileSubset_tendsto_zero_right {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β : ℝ} (hαβ : α < β) :
    Filter.Tendsto (popProfileSubset q d V α β) (𝓝[<] β) (𝓝 0) := by
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hw_tend : Filter.Tendsto (fun v ↦ (v - α) / (β - α)) (𝓝[<] β) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by have hc : ContinuousAt (fun v ↦ (v - α) / (β - α)) β := by fun_prop
              have h1 : (β - α) / (β - α) = 1 := div_self hden.ne'
              exact h1 ▸ hc.continuousWithinAt,
      by filter_upwards [self_mem_nhdsWithin] with v hv
         exact (div_lt_one hden).mpr (sub_lt_sub_right hv α)⟩
  have hsum : Filter.Tendsto
      (fun v ↦ (β - α) ^ (3 / 2 : ℝ) *
        ∑ j ∈ V, d j *
          (unitGram (max 0 (min ((q j - α) / (β - α)) 1)) ((v - α) / (β - α)) /
            Real.sqrt (((v - α) / (β - α)) ^ 3 * (1 - (v - α) / (β - α)) ^ 3 / 3)))
      (𝓝[<] β) (𝓝 0) := by
    have h := Filter.Tendsto.const_mul ((β - α) ^ (3 / 2 : ℝ))
      (tendsto_finset_sum' V fun j _ ↦ Filter.Tendsto.const_mul (d j)
        ((unitRatio_tendsto_zero_left (p := max 0 (min ((q j - α) / (β - α)) 1))
          (le_max_left _ _) (max_le (by norm_num) (min_le_right _ _))).comp hw_tend))
    simpa using h
  exact hsum.congr' (by
    filter_upwards [Ioo_mem_nhdsLT hαβ] with v hv
    exact (popProfileSubset_eq_sum_unit q d V hαβ hv).symm)

private lemma continuous_popProfileSubset {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β : ℝ} (hαβ : α < β) :
    Continuous (popProfileSubset q d V α β) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy v α with hva | hva_eq | hav
  · exact continuousAt_const.congr (by
      filter_upwards [Iio_mem_nhds hva] with x hx
      exact (popProfileSubset_eq_zero_of_notMem_Ioo q d V fun h ↦ lt_asymm hx h.1).symm)
  · obtain rfl : α = v := hva_eq.symm
    have h0 : popProfileSubset q d V α β α = 0 :=
      popProfileSubset_eq_zero_of_notMem_Ioo q d V fun h ↦ lt_irrefl α h.1
    rw [continuousAt_iff_continuous_left_right]
    refine ⟨continuousWithinAt_const.congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with x hx
          exact popProfileSubset_eq_zero_of_notMem_Ioo q d V (α := α) (β := β)
            fun h ↦ not_lt_of_ge hx h.1)
      h0, ?_⟩
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, h0]
    exact popProfileSubset_tendsto_zero_left q d V hαβ
  · rcases lt_trichotomy v β with hvb | hvb_eq | hbv
    · have hev : popProfileSubset q d V α β =ᶠ[𝓝 v] fun x ↦
          (β - α) ^ (3 / 2 : ℝ) *
            ∑ j ∈ V, d j *
              (unitGram (max 0 (min ((q j - α) / (β - α)) 1)) ((x - α) / (β - α)) /
                Real.sqrt (((x - α) / (β - α)) ^ 3 * (1 - (x - α) / (β - α)) ^ 3 / 3)) := by
        filter_upwards [Ioo_mem_nhds hav hvb] with x hx
        exact popProfileSubset_eq_sum_unit q d V hαβ hx
      have hsub : ContinuousAt (fun x : ℝ ↦ (β - α) ^ (3 / 2 : ℝ) *
          ∑ j ∈ V, d j *
            (unitGram (max 0 (min ((q j - α) / (β - α)) 1)) ((x - α) / (β - α)) /
              Real.sqrt (((x - α) / (β - α)) ^ 3 * (1 - (x - α) / (β - α)) ^ 3 / 3))) v := by
        refine (tendsto_finset_sum' V fun j _ ↦ ?_).const_mul _
        unfold unitGram
        refine (ContinuousAt.div (by fun_prop)
          (Real.continuous_sqrt.continuousAt.comp (by fun_prop)) ?_).const_mul _
        have hden : 0 < β - α := sub_pos.mpr hαβ
        have hw0 : 0 < (v - α) / (β - α) := div_pos (sub_pos.mpr hav) hden
        have hw1 : 0 < 1 - (v - α) / (β - α) :=
          sub_pos.mpr ((div_lt_one hden).mpr (sub_lt_sub_right hvb α))
        rw [Function.comp_apply]
        positivity
      exact hsub.congr hev.symm
    · obtain rfl : β = v := hvb_eq.symm
      have h0 : popProfileSubset q d V α β β = 0 :=
        popProfileSubset_eq_zero_of_notMem_Ioo q d V fun h ↦ lt_irrefl β h.2
      rw [continuousAt_iff_continuous_left_right]
      refine ⟨?_, continuousWithinAt_const.congr_of_eventuallyEq
        (by filter_upwards [self_mem_nhdsWithin] with x hx
            exact popProfileSubset_eq_zero_of_notMem_Ioo q d V (α := α) (β := β)
              fun h ↦ not_lt_of_ge hx h.2)
        h0⟩
      rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, h0]
      exact popProfileSubset_tendsto_zero_right q d V hαβ
    · exact continuousAt_const.congr (by
        filter_upwards [Ioi_mem_nhds hbv] with x hx
        exact (popProfileSubset_eq_zero_of_notMem_Ioo q d V fun h ↦ lt_asymm hx h.2).symm)

private lemma popProfileSubset_bddAbove {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β : ℝ} (hαβ : α < β) :
    BddAbove ((fun v ↦ |popProfileSubset q d V α β v|) '' Set.Ioo α β) :=
  (isCompact_Icc.bddAbove_image
    (continuous_popProfileSubset q d V hαβ).abs.continuousOn).mono
    (Set.image_mono Set.Ioo_subset_Icc_self)

private lemma exists_nonzero_popProfileSubset {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ}
    (hαβ : α < β) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    (V : Finset (Fin N)) (hVne : V.Nonempty) (hV : ∀ j ∈ V, α < q j ∧ q j < β) :
    ∃ v ∈ Set.Ioo α β, popProfileSubset q d V α β v ≠ 0 := by
  obtain ⟨j₀, hj₀, hj₀_min⟩ := V.exists_min_image q hVne
  have hden : 0 < β - α := sub_pos.mpr hαβ
  let p : Fin N → ℝ := fun j ↦ (q j - α) / (β - α)
  have hp₀0 : 0 < p j₀ := div_pos (sub_pos.mpr (hV j₀ hj₀).1) hden
  have hp₀1 : p j₀ < 1 := (div_lt_one hden).mpr (sub_lt_sub_right (hV j₀ hj₀).2 α)
  set S' := V.erase j₀
  have hgap : ∃ t : ℝ, 0 < t ∧ t < p j₀ ∧ t < 1 - p j₀ ∧ ∀ j ∈ S', t < p j - p j₀ := by
    by_cases hS' : S'.Nonempty
    · obtain ⟨j₁, hj₁, hj₁_min⟩ := S'.exists_min_image (fun j ↦ p j - p j₀) hS'
      have hlt : q j₀ < q j₁ := lt_of_le_of_ne (hj₀_min j₁ (Finset.erase_subset _ _ hj₁))
        (hq.injective.ne (Finset.mem_erase.mp hj₁).1.symm)
      have hg1 : 0 < p j₁ - p j₀ := by
        rw [show p j₁ - p j₀ = (q j₁ - q j₀) / (β - α) by dsimp [p]; ring]
        exact div_pos (sub_pos.mpr hlt) hden
      let t := min (min (p j₀) (1 - p j₀)) (p j₁ - p j₀) / 2
      exact ⟨t, by positivity,
        (half_lt_self_iff.mpr (by positivity)).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
        (half_lt_self_iff.mpr (by positivity)).trans_le
          ((min_le_left _ _).trans (min_le_right _ _)),
        fun j hj ↦ ((half_lt_self_iff.mpr (by positivity)).trans_le
          (min_le_right _ _)).trans_le (hj₁_min j hj)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      let t := min (p j₀) (1 - p j₀) / 2
      exact ⟨t, by positivity,
        (half_lt_self_iff.mpr (by positivity)).trans_le (min_le_left _ _),
        (half_lt_self_iff.mpr (by positivity)).trans_le (min_le_right _ _),
        fun j hj ↦ by simp [hS'] at hj⟩
  rcases hgap with ⟨t, ht0, htp₀, ht1p₀, htS'⟩
  let A : ℝ := ∑ j ∈ V, d j * (-(1 - p j) ^ 2 * (-3 * p j) / 6)
  let B : ℝ := ∑ j ∈ V, d j * (-(1 - p j) ^ 2 * (2 * p j + 1) / 6)
  let f : ℝ → ℝ := fun w ↦ ∑ j ∈ V, d j * unitGram (p j) w
  have hf_le : ∀ w, (∀ j ∈ V, w ≤ p j) → f w = A * w ^ 2 + B * w ^ 3 := by
    intro w hw
    simp only [f, A, B, unitGram]
    have hterm : ∀ j ∈ V,
        d j * (-w ^ 2 * (1 - p j) ^ 2 * (2 * w * p j + w - 3 * p j) / 6 +
            max (w - p j) 0 ^ 3 / 6) =
          d j * (-(1 - p j) ^ 2 * (-3 * p j) / 6) * w ^ 2 +
          d j * (-(1 - p j) ^ 2 * (2 * p j + 1) / 6) * w ^ 3 := by
      intro j hj; rw [max_eq_right (sub_nonpos.mpr (hw j hj))]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hf_gt : ∀ w, p j₀ ≤ w → (∀ j ∈ S', w ≤ p j) →
      f w = A * w ^ 2 + B * w ^ 3 + d j₀ / 6 * (w - p j₀) ^ 3 := by
    intro w hpw hwS'
    dsimp only [f]
    rw [← Finset.add_sum_erase V _ hj₀]
    have hrest : (∑ j ∈ S', d j * unitGram (p j) w) = ∑ j ∈ S',
        (d j * (-(1 - p j) ^ 2 * (-3 * p j) / 6) * w ^ 2 +
         d j * (-(1 - p j) ^ 2 * (2 * p j + 1) / 6) * w ^ 3) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [unitGram, max_eq_right (sub_nonpos.mpr (hwS' j hj))]; ring
    have hj₀_term : d j₀ * unitGram (p j₀) w =
        d j₀ * (-(1 - p j₀) ^ 2 * (-3 * p j₀) / 6) * w ^ 2 +
        d j₀ * (-(1 - p j₀) ^ 2 * (2 * p j₀ + 1) / 6) * w ^ 3 +
        d j₀ / 6 * (w - p j₀) ^ 3 := by
      rw [unitGram, max_eq_left (sub_nonneg.mpr hpw)]; ring
    have hA_split : A = d j₀ * (-(1 - p j₀) ^ 2 * (-3 * p j₀) / 6) +
        ∑ j ∈ S', d j * (-(1 - p j) ^ 2 * (-3 * p j) / 6) :=
      (Finset.add_sum_erase V _ hj₀).symm
    have hB_split : B = d j₀ * (-(1 - p j₀) ^ 2 * (2 * p j₀ + 1) / 6) +
        ∑ j ∈ S', d j * (-(1 - p j) ^ 2 * (2 * p j + 1) / 6) :=
      (Finset.add_sum_erase V _ hj₀).symm
    rw [hrest, hj₀_term, hA_split, hB_split, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul]; ring
  have hval_ne : ∀ w ∈ Set.Ioo (0 : ℝ) 1, f w ≠ 0 →
      ∃ v ∈ Set.Ioo α β, popProfileSubset q d V α β v ≠ 0 := by
    intro w hw hfw
    refine ⟨α + (β - α) * w, ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩, ?_⟩
    rw [popProfileSubset_eq_sum_unit q d V hαβ ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩]
    have hw_eq : (α + (β - α) * w - α) / (β - α) = w := by field_simp [hden.ne']; ring
    rw [hw_eq]
    have hsum_eq :
        (∑ j ∈ V, d j * (unitGram (max 0 (min (p j) 1)) w /
            Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3))) =
          f w / Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [min_eq_left ((div_le_one hden).mpr (sub_le_sub_right (hV j hj).2.le α)),
        max_eq_right (div_nonneg (sub_nonneg.mpr (hV j hj).1.le) hden.le), mul_div_assoc']
    rw [hsum_eq]
    have h1w : 0 < 1 - w := sub_pos.mpr hw.2
    exact mul_ne_zero (Real.rpow_pos_of_pos hden _).ne'
      (div_ne_zero hfw (Real.sqrt_ne_zero'.mpr
        (div_pos (mul_pos (pow_pos hw.1 3) (pow_pos h1w 3)) (by norm_num))))
  set w₁ := p j₀ - t
  set w₂ := p j₀
  set w₃ := p j₀ + t
  have hw₁ : w₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hw₂ : w₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp₀0, hp₀1⟩
  have hw₃ : w₃ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  by_cases h1 : f w₁ = 0
  · by_cases h2 : f w₂ = 0
    · have hf1 := hf_le w₁ fun j hj ↦ by
        linarith [div_le_div_of_nonneg_right (sub_le_sub_right (hj₀_min j hj) α) hden.le]
      have hf2 := hf_le w₂ fun j hj ↦
        div_le_div_of_nonneg_right (sub_le_sub_right (hj₀_min j hj) α) hden.le
      have hAB1 : A + B * w₁ = 0 :=
        (mul_eq_zero.mp (by linarith : w₁ ^ 2 * (A + B * w₁) = 0)).resolve_left
          (pow_ne_zero 2 hw₁.1.ne')
      have hAB2 : A + B * w₂ = 0 :=
        (mul_eq_zero.mp (by linarith : w₂ ^ 2 * (A + B * w₂) = 0)).resolve_left
          (pow_ne_zero 2 hw₂.1.ne')
      have hB : B = 0 :=
        (mul_eq_zero.mp (by linarith : B * (w₂ - w₁) = 0)).resolve_right (by linarith)
      have hA : A = 0 := by simpa [hB] using hAB1
      have hf3 : f w₃ = d j₀ / 6 * t ^ 3 := by
        rw [hf_gt w₃ (by linarith) fun j hj ↦ by linarith [htS' j hj], hA, hB]; ring
      exact hval_ne w₃ hw₃ (by
        rw [hf3]
        exact mul_ne_zero (div_ne_zero (hd j₀) (by norm_num)) (pow_ne_zero 3 ht0.ne'))
    · exact hval_ne w₂ hw₂ h2
  · exact hval_ne w₁ hw₁ h1

/-- Strict positivity $\Lambda(\alpha, \beta) > 0$ of the population maximum whenever
$(\alpha, \beta)$ contains at least one live kink and all slope jumps are non-zero. -/
theorem popAmplitude_pos_of_nonempty {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ}
    (hαβ : α < β) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    (hV : (popLiveKinks q α β).Nonempty) :
    0 < popAmplitude q d α β := by
  obtain ⟨v, hv, hne⟩ := exists_nonzero_popProfileSubset hαβ hq hd (popLiveKinks q α β) hV
    fun j hj ↦ mem_popLiveKinks.mp hj
  exact (abs_pos.mpr hne).trans_le (le_csSup
    (popProfileSubset_bddAbove q d (popLiveKinks q α β) hαβ) (Set.mem_image_of_mem _ hv))

/-- The leftmost maximizer $c(\alpha, \beta)$ lies strictly inside $(\alpha, \beta)$ and
attains $\Lambda(\alpha, \beta)$. -/
theorem popArgmax_mem {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ}
    (hαβ : α < β) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    (hV : (popLiveKinks q α β).Nonempty) :
    popArgmax q d α β ∈ Set.Ioo α β ∧
      |popProfile q d α β (popArgmax q d α β)| = popAmplitude q d α β := by
  have hamp_pos : 0 < popAmplitude q d α β := popAmplitude_pos_of_nonempty hαβ hq hd hV
  have hcont : Continuous (fun v ↦ |popProfile q d α β v|) :=
    (continuous_popProfileSubset q d (popLiveKinks q α β) hαβ).abs
  obtain ⟨v₀, hv₀_Icc, hv₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨α, ⟨le_rfl, hαβ.le⟩⟩ hcont.continuousOn
  have h0_α : |popProfile q d α β α| = 0 := by
    rw [popProfile, popProfileSubset_eq_zero_of_notMem_Ioo q d _ (fun h ↦ lt_irrefl _ h.1),
      abs_zero]
  have h0_β : |popProfile q d α β β| = 0 := by
    rw [popProfile, popProfileSubset_eq_zero_of_notMem_Ioo q d _ (fun h ↦ lt_irrefl _ h.2),
      abs_zero]
  have hv₀_Ioo : v₀ ∈ Set.Ioo α β := by
    refine ⟨lt_of_le_of_ne hv₀_Icc.1 ?_, lt_of_le_of_ne hv₀_Icc.2 ?_⟩
    · intro h
      obtain ⟨v₁, hv₁_Ioo, hv₁_ne⟩ := exists_nonzero_popProfileSubset hαβ hq hd
        (popLiveKinks q α β) hV fun j hj ↦ mem_popLiveKinks.mp hj
      have hle : |popProfile q d α β v₁| ≤ |popProfile q d α β v₀| :=
        hv₀_max (Set.Ioo_subset_Icc_self hv₁_Ioo)
      rw [← h, h0_α] at hle
      exact (abs_pos.mpr hv₁_ne).not_ge hle
    · intro h
      obtain ⟨v₁, hv₁_Ioo, hv₁_ne⟩ := exists_nonzero_popProfileSubset hαβ hq hd
        (popLiveKinks q α β) hV fun j hj ↦ mem_popLiveKinks.mp hj
      have hle : |popProfile q d α β v₁| ≤ |popProfile q d α β v₀| :=
        hv₀_max (Set.Ioo_subset_Icc_self hv₁_Ioo)
      rw [h, h0_β] at hle
      exact (abs_pos.mpr hv₁_ne).not_ge hle
  have hv₀_eq : |popProfile q d α β v₀| = popAmplitude q d α β := by
    apply le_antisymm
    · exact le_csSup (popProfileSubset_bddAbove q d (popLiveKinks q α β) hαβ)
        (Set.mem_image_of_mem _ hv₀_Ioo)
    · refine csSup_le (Set.image_nonempty.mpr ⟨v₀, hv₀_Ioo⟩) ?_
      rintro y ⟨v, hv, rfl⟩
      exact hv₀_max (Set.Ioo_subset_Icc_self hv)
  let S : Set ℝ := {v ∈ Set.Ioo α β | |popProfile q d α β v| = popAmplitude q d α β}
  have hS_eq : S = {v ∈ Set.Icc α β | |popProfile q d α β v| = popAmplitude q d α β} := by
    ext v
    simp only [S, Set.mem_Ioo, Set.mem_Icc]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1.le, h2.le⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨?_, ?_⟩, h3⟩⟩
    · exact lt_of_le_of_ne h1 fun h ↦ by rw [← h, h0_α] at h3; linarith
    · exact lt_of_le_of_ne h2 fun h ↦ by rw [h, h0_β] at h3; linarith
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Icc.inter (isClosed_singleton.preimage hcont)
  exact hS_closed.csInf_mem ⟨v₀, hv₀_Ioo, hv₀_eq⟩ ⟨α, fun _ hv ↦ hv.1.1.le⟩

private lemma unitGram_sq_lt_normSq_mul {p w : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hw0 : 0 < w) (hw1 : w < 1) (hpw : p ≠ w) :
    unitGram p w ^ 2 < (p ^ 3 * (1 - p) ^ 3 / 3) * (w ^ 3 * (1 - w) ^ 3 / 3) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  rcases lt_or_gt_of_ne hpw with hlt | hgt
  · have hgram : unitGram p w = -p ^ 2 * (1 - w) ^ 2 * (2 * p * w + p - 3 * w) / 6 := by
      rw [unitGram, max_eq_left (sub_nonneg.mpr hlt.le)]; ring
    rw [hgram, ← sub_pos, show (p ^ 3 * (1 - p) ^ 3 / 3) * (w ^ 3 * (1 - w) ^ 3 / 3) -
        (-p ^ 2 * (1 - w) ^ 2 * (2 * p * w + p - 3 * w) / 6) ^ 2 =
        p ^ 3 * (1 - w) ^ 3 * (w - p) ^ 2 * (3 * w * (1 - p) + (w - p)) / 36 by ring]
    have hwp : 0 < w - p := sub_pos.mpr hlt
    positivity
  · have hgram : unitGram p w = -w ^ 2 * (1 - p) ^ 2 * (2 * w * p + w - 3 * p) / 6 := by
      rw [unitGram, max_eq_right (sub_nonpos.mpr hgt.le)]; ring
    rw [hgram, ← sub_pos, show (p ^ 3 * (1 - p) ^ 3 / 3) * (w ^ 3 * (1 - w) ^ 3 / 3) -
        (-w ^ 2 * (1 - p) ^ 2 * (2 * w * p + w - 3 * p) / 6) ^ 2 =
        w ^ 3 * (1 - p) ^ 3 * (p - w) ^ 2 * (3 * p * (1 - w) + (p - w)) / 36 by ring]
    have hpw' : 0 < p - w := sub_pos.mpr hgt
    positivity

/-- Exact recovery of a single live kink: when $V(\alpha, \beta) = \{j\}$, $c(\alpha, \beta) =
q_j$ and $q_j$ is the unique maximizer of $|\bar D_{\alpha\beta}|$ on $(\alpha, \beta)$. -/
theorem popArgmax_singleton {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ}
    (hαβ : α < β) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) {j : Fin N}
    (hV : popLiveKinks q α β = {j}) :
    popArgmax q d α β = q j ∧
      ∀ v ∈ Set.Ioo α β, |popProfile q d α β v| = popAmplitude q d α β → v = q j := by
  have hj_mem : j ∈ popLiveKinks q α β := hV ▸ Finset.mem_singleton_self j
  obtain ⟨haj, hjb⟩ := mem_popLiveKinks.mp hj_mem
  have hden : 0 < β - α := sub_pos.mpr hαβ
  set p := (q j - α) / (β - α)
  have hp0 : 0 < p := div_pos (sub_pos.mpr haj) hden
  have hp1 : p < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hjb α)
  have hprof : ∀ v ∈ Set.Ioo α β,
      popProfile q d α β v =
        (β - α) ^ (3 / 2 : ℝ) * d j *
          (unitGram p ((v - α) / (β - α)) /
            Real.sqrt (((v - α) / (β - α)) ^ 3 * (1 - (v - α) / (β - α)) ^ 3 / 3)) := by
    intro v hv
    rw [popProfile, popProfileSubset_eq_sum_unit q d (popLiveKinks q α β) hαβ hv, hV,
      Finset.sum_singleton, min_eq_left hp1.le, max_eq_right hp0.le]; ring
  have hval_qj : |popProfile q d α β (q j)| =
      (β - α) ^ (3 / 2 : ℝ) * |d j| * Real.sqrt (p ^ 3 * (1 - p) ^ 3 / 3) := by
    rw [hprof (q j) ⟨haj, hjb⟩]
    change |((β - α) ^ (3 / 2 : ℝ) * d j *
        (unitGram p p / Real.sqrt (p ^ 3 * (1 - p) ^ 3 / 3)))| = _
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hgram_pp : unitGram p p = p ^ 3 * (1 - p) ^ 3 / 3 := by
      rw [unitGram, sub_self, max_self]; ring
    rw [hgram_pp, Real.div_sqrt, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hden _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hstrict : ∀ v ∈ Set.Ioo α β, v ≠ q j →
      |popProfile q d α β v| < |popProfile q d α β (q j)| := by
    intro v hv hvne
    set w := (v - α) / (β - α)
    have hw0 : 0 < w := div_pos (sub_pos.mpr hv.1) hden
    have hw1 : w < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hv.2 α)
    have hpw : p ≠ w := fun heq ↦ hvne (by
      have hqeq : q j - α = v - α := (div_left_inj₀ hden.ne').mp heq
      linarith)
    have hsq_lt : |popProfile q d α β v| ^ 2 < |popProfile q d α β (q j)| ^ 2 := by
      rw [hprof v hv, hval_qj, sq_abs]
      change ((β - α) ^ (3 / 2 : ℝ) * d j *
          (unitGram p w / Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3))) ^ 2 <
        ((β - α) ^ (3 / 2 : ℝ) * |d j| * Real.sqrt (p ^ 3 * (1 - p) ^ 3 / 3)) ^ 2
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      have h1w : 0 < 1 - w := sub_pos.mpr hw1
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
        mul_pow, mul_pow, sq_abs (d j), Real.sq_sqrt (by positivity)]
      have hscale_pos : 0 < ((β - α) ^ (3 / 2 : ℝ)) ^ 2 * d j ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero (hd j))
      have hratio_lt := (div_lt_iff₀ (by positivity)).mpr
        (unitGram_sq_lt_normSq_mul hp0 hp1 hw0 hw1 hpw)
      nlinarith
    exact (abs_lt_of_sq_lt_sq' hsq_lt (abs_nonneg _)).2
  have hamp_eq : popAmplitude q d α β = |popProfile q d α β (q j)| := by
    apply le_antisymm
    · refine csSup_le (Set.image_nonempty.mpr ⟨q j, ⟨haj, hjb⟩⟩) ?_
      rintro y ⟨v, hv, rfl⟩
      by_cases hvq : v = q j <;> [rw [hvq]; exact (hstrict v hv hvq).le]
    · exact le_csSup (popProfileSubset_bddAbove q d (popLiveKinks q α β) hαβ)
        (Set.mem_image_of_mem _ ⟨haj, hjb⟩)
  have huniq : ∀ v ∈ Set.Ioo α β, |popProfile q d α β v| = popAmplitude q d α β → v = q j := by
    intro v hv hveq
    by_contra hvne
    linarith [hstrict v hv hvne]
  obtain ⟨hc_mem, hc_eq⟩ := popArgmax_mem hαβ hq hd ⟨j, hj_mem⟩
  exact ⟨huniq (popArgmax q d α β) hc_mem hc_eq, huniq⟩

end PopulationProfile

section PopulationRecursion

/-- Fuel-bounded execution of the population LABS recursion $\mathrm{POP}(\alpha, \beta)$,
returning `some (S, T)` where `S` is the set of detected change-points and `T` is the set
of visited windows. -/
def popRun {N : ℕ} (q d : Fin N → ℝ) :
    ℕ → ℝ → ℝ → Option (Finset ℝ × Finset (ℝ × ℝ))
  | 0, _, _ => none
  | fuel + 1, α, β =>
    if (popLiveKinks q α β).Nonempty then
      let c := popArgmax q d α β
      match popRun q d fuel α c, popRun q d fuel c β with
      | some (L, TL), some (R, TR) =>
        let T := insert (α, β) (TL ∪ TR)
        if L.Nonempty ∨ R.Nonempty then
          let α' := if hL : L.Nonempty then L.max' hL else α
          let β' := if hR : R.Nonempty then R.min' hR else β
          if (popLiveKinks q α' β').Nonempty then
            some (L ∪ {popArgmax q d α' β'} ∪ R, T)
          else
            some (L ∪ R, T)
        else
          some ({c}, T)
      | _, _ => none
    else
      some (∅, {(α, β)})

/-- Predicate stating that a finite set `T` of windows contains `(α₀, β₀)` and is closed
under population LABS splits. -/
def IsPopClosed {N : ℕ} (q d : Fin N → ℝ) (α₀ β₀ : ℝ) (T : Finset (ℝ × ℝ)) : Prop :=
  (α₀, β₀) ∈ T ∧
    ∀ α β, (α, β) ∈ T → (popLiveKinks q α β).Nonempty →
      (α, popArgmax q d α β) ∈ T ∧ (popArgmax q d α β, β) ∈ T

/-- Definitional unfolding lemma for `IsPopClosed`. -/
theorem IsPopClosed_def {N : ℕ} (q d : Fin N → ℝ) (α₀ β₀ : ℝ) (T : Finset (ℝ × ℝ)) :
    IsPopClosed q d α₀ β₀ T ↔
      (α₀, β₀) ∈ T ∧
        ∀ α β, (α, β) ∈ T → (popLiveKinks q α β).Nonempty →
          (α, popArgmax q d α β) ∈ T ∧ (popArgmax q d α β, β) ∈ T :=
  Iff.rfl

/-- Termination assumption for the population LABS recursion started at `(0, 1)`. -/
def PopTerminates {N : ℕ} (q d : Fin N → ℝ) : Prop :=
  ∃ fuel, (popRun q d fuel 0 1).isSome

/-- Definitional unfolding lemma for `PopTerminates`. -/
theorem PopTerminates_def {N : ℕ} (q d : Fin N → ℝ) :
    PopTerminates q d ↔ ∃ fuel, (popRun q d fuel 0 1).isSome :=
  Iff.rfl

/-- The finite population recursion tree $\mathcal{T}(g)$ of windows visited starting from
$\mathrm{POP}(0, 1)$, or `∅` if `PopTerminates q d` fails. -/
def popTree {N : ℕ} (q d : Fin N → ℝ) : Finset (ℝ × ℝ) :=
  have := Classical.propDecidable
  if h : PopTerminates q d then
    (Option.get _ (Classical.choose_spec h)).2
  else ∅

/-- The population LABS change-point set $\mathrm{POP}(\alpha, \beta)$, or `∅` if the
recursion from $(\alpha, \beta)$ does not terminate. -/
def pop {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) : Finset ℝ :=
  have := Classical.propDecidable
  if h : ∃ fuel, (popRun q d fuel α β).isSome then
    (Option.get _ (Classical.choose_spec h)).1
  else ∅

private lemma popRun_mono {N : ℕ} (q d : Fin N → ℝ) {fuel₁ fuel₂ : ℕ} (hle : fuel₁ ≤ fuel₂)
    {α β : ℝ} {res : Finset ℝ × Finset (ℝ × ℝ)} (hrun : popRun q d fuel₁ α β = some res) :
    popRun q d fuel₂ α β = some res := by
  induction fuel₁ generalizing fuel₂ α β res with
  | zero => simp [popRun] at hrun
  | succ k ih =>
      obtain ⟨m, rfl⟩ : ∃ m, fuel₂ = m + 1 := ⟨fuel₂ - 1, by omega⟩
      have hkm : k ≤ m := by omega
      rw [popRun] at hrun ⊢
      by_cases hV : (popLiveKinks q α β).Nonempty
      · rw [ite_eq_left hV] at hrun ⊢
        dsimp only at hrun ⊢
        cases hL : popRun q d k α (popArgmax q d α β) with
        | none => rw [hL] at hrun; simp at hrun
        | some pL =>
            cases hR : popRun q d k (popArgmax q d α β) β with
            | none => rw [hL, hR] at hrun; simp at hrun
            | some pR =>
                rw [hL, hR] at hrun
                rw [ih hkm hL, ih hkm hR]
                exact hrun
      · rw [ite_eq_right hV] at hrun ⊢
        exact hrun

private lemma popRun_mem_tree {N : ℕ} (q d : Fin N → ℝ) {fuel : ℕ} {α β : ℝ}
    {S : Finset ℝ} {T : Finset (ℝ × ℝ)} (hrun : popRun q d fuel α β = some (S, T)) :
    (α, β) ∈ T := by
  cases fuel with
  | zero => simp [popRun] at hrun
  | succ k =>
      rw [popRun] at hrun
      by_cases hV : (popLiveKinks q α β).Nonempty
      · rw [ite_eq_left hV] at hrun
        dsimp only at hrun
        cases hL : popRun q d k α (popArgmax q d α β) with
        | none => rw [hL] at hrun; simp at hrun
        | some pL =>
            cases hR : popRun q d k (popArgmax q d α β) β with
            | none => rw [hL, hR] at hrun; simp at hrun
            | some pR =>
                rw [hL, hR] at hrun
                dsimp only at hrun
                split_ifs at hrun <;> cases hrun <;> exact Finset.mem_insert_self _ _
      · rw [ite_eq_right hV] at hrun
        cases hrun
        exact Finset.mem_singleton_self _

private lemma popRun_eq_of_popTree {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d) :
    ∃ fuel, popRun q d fuel 0 1 = some (pop q d 0 1, popTree q d) := by
  have := Classical.propDecidable
  have hterm₀ : ∃ fuel, (popRun q d fuel 0 1).isSome := hterm
  obtain ⟨res₂, hres₂⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hterm₀)
  have htree : popTree q d = res₂.2 := by
    rw [popTree, dite_eq_left hterm]
    obtain ⟨res₃, hres₃⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hterm)
    have heq23 : res₂ = res₃ := Option.some.inj
      ((popRun_mono q d (le_max_left _ _) hres₂).symm.trans
        (popRun_mono q d (le_max_right _ _) hres₃))
    simp only [hres₃, Option.get_some, heq23]
  have hpop : pop q d 0 1 = res₂.1 := by
    rw [pop, dite_eq_left hterm₀]
    simp only [hres₂, Option.get_some]
  refine ⟨Classical.choose hterm₀, ?_⟩
  rw [hres₂, hpop, htree]

private lemma pop_eq_of_popRun {N : ℕ} {q d : Fin N → ℝ} {fuel : ℕ} {α β : ℝ}
    {S : Finset ℝ} {T : Finset (ℝ × ℝ)} (hrun : popRun q d fuel α β = some (S, T)) :
    pop q d α β = S := by
  have := Classical.propDecidable
  have hex : ∃ f, (popRun q d f α β).isSome := ⟨fuel, by simp [hrun]⟩
  rw [pop, dite_eq_left hex]
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hex)
  have heq : (S, T) = res := Option.some.inj
    ((popRun_mono q d (le_max_left _ _) hrun).symm.trans
      (popRun_mono q d (le_max_right _ _) hres))
  simp only [hres, Option.get_some, ← heq]

private lemma popRun_eq_liveKinks_aux {N : ℕ} {q d : Fin N → ℝ}
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) :
    ∀ {fuel : ℕ} {α₀ β₀ : ℝ} {S : Finset ℝ} {T : Finset (ℝ × ℝ)},
      α₀ < β₀ → popRun q d fuel α₀ β₀ = some (S, T) →
      S = (popLiveKinks q α₀ β₀).image q ∧
        ∀ α β, (α, β) ∈ T → pop q d α β = (popLiveKinks q α β).image q := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hrun; simp [popRun] at hrun
  | succ k ih =>
      intro α₀ β₀ S T hαβ hrun
      have hrun' := hrun
      rw [popRun] at hrun'
      by_cases hV : (popLiveKinks q α₀ β₀).Nonempty
      · rw [ite_eq_left hV] at hrun'
        dsimp only at hrun'
        set c := popArgmax q d α₀ β₀
        have hc_mem := (popArgmax_mem hαβ hq hd hV).1
        cases hL : popRun q d k α₀ c with
        | none => rw [hL] at hrun'; simp at hrun'
        | some pL =>
            cases hR : popRun q d k c β₀ with
            | none => rw [hL, hR] at hrun'; simp at hrun'
            | some pR =>
                rcases pL with ⟨L, TL⟩
                rcases pR with ⟨R, TR⟩
                rw [hL, hR] at hrun'
                dsimp only at hrun'
                obtain ⟨hL_eq, ihL⟩ := ih hc_mem.1 hL
                obtain ⟨hR_eq, ihR⟩ := ih hc_mem.2 hR
                have hTeq : T = insert (α₀, β₀) (TL ∪ TR) := by
                  split_ifs at hrun' <;> cases hrun' <;> rfl
                have hroot_eq : S = (popLiveKinks q α₀ β₀).image q := by
                  by_cases hLR : L.Nonempty ∨ R.Nonempty
                  · rw [ite_eq_left hLR] at hrun'
                    set α' := if hLne : L.Nonempty then L.max' hLne else α₀
                    set β' := if hRne : R.Nonempty then R.min' hRne else β₀
                    have hα'_bounds : α' < c ∧ α₀ ≤ α' := by
                      by_cases hLne : L.Nonempty
                      · simp only [α', dite_eq_left hLne]
                        obtain ⟨jL, hjL, heq⟩ := Finset.mem_image.mp
                          (Finset.mem_of_subset hL_eq.subset (Finset.max'_mem L hLne))
                        rw [← heq]
                        exact ⟨(mem_popLiveKinks.mp hjL).2, (mem_popLiveKinks.mp hjL).1.le⟩
                      · simp only [α', dite_eq_right hLne]; exact ⟨hc_mem.1, le_rfl⟩
                    have hβ'_bounds : c < β' ∧ β' ≤ β₀ := by
                      by_cases hRne : R.Nonempty
                      · simp only [β', dite_eq_left hRne]
                        obtain ⟨jR, hjR, heq⟩ := Finset.mem_image.mp
                          (Finset.mem_of_subset hR_eq.subset (Finset.min'_mem R hRne))
                        rw [← heq]
                        exact ⟨(mem_popLiveKinks.mp hjR).1, (mem_popLiveKinks.mp hjR).2.le⟩
                      · simp only [β', dite_eq_right hRne]; exact ⟨hc_mem.2, le_rfl⟩
                    have hretest : ∀ j, j ∈ popLiveKinks q α' β' ↔ q j = c := by
                      intro j
                      rw [mem_popLiveKinks]
                      refine ⟨fun ⟨h1, h2⟩ ↦ ?_,
                        fun heq ↦ ⟨heq ▸ hα'_bounds.1, heq ▸ hβ'_bounds.1⟩⟩
                      rcases lt_trichotomy (q j) c with hlt | heq | hgt
                      · have hjL : q j ∈ L := hL_eq ▸ Finset.mem_image_of_mem q
                          (mem_popLiveKinks.mpr ⟨hα'_bounds.2.trans_lt h1, hlt⟩)
                        have hα'_eq : α' = L.max' ⟨q j, hjL⟩ := by
                          dsimp [α']; exact dite_eq_left ⟨q j, hjL⟩
                        have hle_max : q j ≤ α' := hα'_eq ▸ Finset.le_max' L _ hjL
                        linarith
                      · exact heq
                      · have hjR : q j ∈ R := hR_eq ▸ Finset.mem_image_of_mem q
                          (mem_popLiveKinks.mpr ⟨hgt, h2.trans_le hβ'_bounds.2⟩)
                        have hβ'_eq : β' = R.min' ⟨q j, hjR⟩ := by
                          dsimp [β']; exact dite_eq_left ⟨q j, hjR⟩
                        have hmin_le : β' ≤ q j := hβ'_eq ▸ Finset.min'_le R _ hjR
                        linarith
                    by_cases hV' : (popLiveKinks q α' β').Nonempty
                    · rw [ite_eq_left hV'] at hrun'
                      cases hrun'
                      obtain ⟨jstar, hjstar⟩ := hV'
                      have hqjstar : q jstar = c := (hretest jstar).mp hjstar
                      have hsing : popLiveKinks q α' β' = {jstar} := by
                        ext j; rw [hretest j, Finset.mem_singleton, ← hqjstar]
                        exact hq.injective.eq_iff
                      have hc'_eq : popArgmax q d α' β' = c := by
                        rw [(popArgmax_singleton (hα'_bounds.1.trans hβ'_bounds.1) hq hd hsing).1,
                          hqjstar]
                      rw [hc'_eq, hL_eq, hR_eq]
                      ext x
                      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
                        mem_popLiveKinks]
                      refine ⟨?_, ?_⟩
                      · rintro ((⟨j, ⟨h1, h2⟩, rfl⟩ | rfl) | ⟨j, ⟨h1, h2⟩, rfl⟩)
                        · exact ⟨j, ⟨h1, h2.trans hc_mem.2⟩, rfl⟩
                        · exact ⟨jstar, ⟨hα'_bounds.2.trans_lt (hqjstar ▸ hα'_bounds.1),
                            (hqjstar ▸ hβ'_bounds.1).trans_le hβ'_bounds.2⟩, hqjstar⟩
                        · exact ⟨j, ⟨hc_mem.1.trans h1, h2⟩, rfl⟩
                      · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
                        rcases lt_trichotomy (q j) c with hlt | heq | hgt
                        · exact Or.inl (Or.inl ⟨j, ⟨h1, hlt⟩, rfl⟩)
                        · exact Or.inl (Or.inr heq)
                        · exact Or.inr ⟨j, ⟨hgt, h2⟩, rfl⟩
                    · rw [ite_eq_right hV'] at hrun'
                      cases hrun'
                      have hne_c : ∀ j, q j ≠ c := fun j heq ↦ hV' ⟨j, (hretest j).mpr heq⟩
                      rw [hL_eq, hR_eq]
                      ext x
                      simp only [Finset.mem_union, Finset.mem_image, mem_popLiveKinks]
                      refine ⟨?_, ?_⟩
                      · rintro (⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩)
                        · exact ⟨j, ⟨h1, h2.trans hc_mem.2⟩, rfl⟩
                        · exact ⟨j, ⟨hc_mem.1.trans h1, h2⟩, rfl⟩
                      · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
                        rcases lt_trichotomy (q j) c with hlt | heq | hgt
                        · exact Or.inl ⟨j, ⟨h1, hlt⟩, rfl⟩
                        · exact absurd heq (hne_c j)
                        · exact Or.inr ⟨j, ⟨hgt, h2⟩, rfl⟩
                  · rw [ite_eq_right hLR] at hrun'
                    cases hrun'
                    obtain ⟨hnL, hnR⟩ := not_or.mp hLR
                    have hVL_empty : popLiveKinks q α₀ c = ∅ := Finset.not_nonempty_iff_eq_empty.mp
                      fun ⟨j, hj⟩ ↦ hnL ⟨q j, hL_eq ▸ Finset.mem_image_of_mem q hj⟩
                    have hVR_empty : popLiveKinks q c β₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp
                      fun ⟨j, hj⟩ ↦ hnR ⟨q j, hR_eq ▸ Finset.mem_image_of_mem q hj⟩
                    obtain ⟨jstar, hjstar⟩ := hV
                    have hqjstar : q jstar = c := by
                      have hb := mem_popLiveKinks.mp hjstar
                      rcases lt_trichotomy (q jstar) c with hlt | heq | hgt
                      · exact absurd (mem_popLiveKinks.mpr ⟨hb.1, hlt⟩) (by rw [hVL_empty]; simp)
                      · exact heq
                      · exact absurd (mem_popLiveKinks.mpr ⟨hgt, hb.2⟩) (by rw [hVR_empty]; simp)
                    have hV_sing : popLiveKinks q α₀ β₀ = {jstar} := by
                      ext j
                      rw [mem_popLiveKinks, Finset.mem_singleton]
                      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun heq ↦ heq ▸ mem_popLiveKinks.mp hjstar⟩
                      rcases lt_trichotomy (q j) c with hlt | heq | hgt
                      · exact absurd (mem_popLiveKinks.mpr ⟨h1, hlt⟩) (by rw [hVL_empty]; simp)
                      · exact hq.injective (heq.trans hqjstar.symm)
                      · exact absurd (mem_popLiveKinks.mpr ⟨hgt, h2⟩) (by rw [hVR_empty]; simp)
                    rw [hV_sing, Finset.image_singleton, hqjstar]
                refine ⟨hroot_eq, fun α β hmem ↦ ?_⟩
                rw [hTeq, Finset.mem_insert, Finset.mem_union] at hmem
                rcases hmem with hroot | (hTL | hTR)
                · cases hroot; rw [pop_eq_of_popRun hrun, hroot_eq]
                · exact ihL α β hTL
                · exact ihR α β hTR
      · rw [ite_eq_right hV] at hrun'
        cases hrun'
        have hroot_eq : (∅ : Finset ℝ) = (popLiveKinks q α₀ β₀).image q := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hV, Finset.image_empty]
        refine ⟨hroot_eq, fun α β hmem ↦ ?_⟩
        rw [Finset.mem_singleton] at hmem
        cases hmem
        rw [pop_eq_of_popRun hrun, hroot_eq]

/-- Exact population recovery: under termination of the population recursion,
$\mathrm{POP}(\alpha, \beta) = \{q_j : j \in V(\alpha, \beta)\}$ at every node
$(\alpha, \beta) \in \mathcal{T}(g)$. -/
theorem pop_eq_liveKinks {N : ℕ} {q d : Fin N → ℝ}
    (hterm : PopTerminates q d) (hq : StrictMono q)
    (_hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0) :
    ∀ α β, (α, β) ∈ popTree q d →
      pop q d α β = (popLiveKinks q α β).image q := by
  obtain ⟨fuel, hrun⟩ := popRun_eq_of_popTree hterm
  exact (popRun_eq_liveKinks_aux hq hd (by norm_num : (0 : ℝ) < 1) hrun).2

/-- Root specialization of exact population recovery: when all kinks lie in $(0, 1)$,
$\mathrm{POP}(0, 1) = \{q_0, \ldots, q_{N-1}\}$. -/
theorem pop_root_eq_image {N : ℕ} {q d : Fin N → ℝ}
    (hterm : PopTerminates q d) (hq : StrictMono q)
    (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0) :
    pop q d 0 1 = Finset.univ.image q := by
  obtain ⟨fuel, hrun⟩ := popRun_eq_of_popTree hterm
  rw [pop_eq_liveKinks hterm hq hq01 hd 0 1 (popRun_mem_tree q d hrun)]
  congr 1; ext j
  simp only [mem_popLiveKinks, Finset.mem_univ, iff_true]
  exact hq01 j

/-- Non-degeneracy assumption: at every non-empty node $(\alpha, \beta) \in \mathcal{T}(g)$,
the absolute population profile $|\bar D_{\alpha\beta}|$ has a unique maximizer
$c(\alpha, \beta)$ on $(\alpha, \beta)$ and strictly negative second derivative there. -/
def PopNonDegenerate {N : ℕ} (q d : Fin N → ℝ) : Prop :=
  ∀ (α β : ℝ), (α, β) ∈ popTree q d → (popLiveKinks q α β).Nonempty →
    (∀ v ∈ Set.Ioo α β,
      |popProfile q d α β v| = popAmplitude q d α β → v = popArgmax q d α β) ∧
      deriv (deriv (fun v ↦ |popProfile q d α β v|)) (popArgmax q d α β) < 0

/-- Definitional unfolding lemma for `PopNonDegenerate`. -/
theorem PopNonDegenerate_def {N : ℕ} (q d : Fin N → ℝ) :
    PopNonDegenerate q d ↔
      ∀ (α β : ℝ), (α, β) ∈ popTree q d → (popLiveKinks q α β).Nonempty →
        (∀ v ∈ Set.Ioo α β,
          |popProfile q d α β v| = popAmplitude q d α β → v = popArgmax q d α β) ∧
          deriv (deriv (fun v ↦ |popProfile q d α β v|)) (popArgmax q d α β) < 0 :=
  Iff.rfl

end PopulationRecursion

end Papers.arxiv_2608_21122

end

end
