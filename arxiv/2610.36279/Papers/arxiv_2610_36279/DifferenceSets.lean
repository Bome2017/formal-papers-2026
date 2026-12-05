module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Kewarth, "Boundary and Interior of
   Root Sets of Power Series", arXiv:2610.36279v1, https://arxiv.org/abs/2610.36279v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36279.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.ContinuousLog.Basic

/-!
# Difference Sets and Locally Uniform Neighborhoods of Zero

This module formalizes Section 3 ("Difference Sets") of Jacob Kewarth's paper *Boundary and
Interior of Root Sets of Power Series*, establishing that when $\lambda \in \mathcal{M}_M \setminus
\mathbb{R}$ and $\mathrm{int}\, A_{\lambda, M} = \emptyset$, the difference set $D_{\eta, M} =
A_{\eta, M} - A_{\eta, M}$ contains a ball around $0$ of uniform radius for all $\eta \in
\mathcal{M}_M$ near $\lambda$ (and uniformly on compact subsets of such parameters).

## Main declarations

- `exists_inter_add_real_of_im_gt`: horizontal translation intersection lemma for a planar arc
  whose interior lies strictly above the horizontal line through its endpoints.
- `not_mem_both_of_disjoint_rect`: rectangle-obstruction lemma for compact connected planar sets
  disjoint from a horizontal translate.
- `ordConnected_line_inter_of_tendsto_hausdorffDist`: Hausdorff-limit line-convexity lemma for
  sequences of compact connected planar sets disjoint from vanishing translates.
- `nonempty_interior_attractorSet_of_line_connected`: nonempty interior of $A_{\lambda, M}$ for
  $\lambda \in \mathbb{D} \setminus \mathbb{R}$ when every line in some direction intersects
  $A_{\lambda, M}$ in a connected set.
- `exists_ball_subset_differenceSet_nhds`: local uniform ball around $0$ inside $D_{\eta, M}$ for
  $\eta \in \mathcal{M}_M$ near $\lambda \in \mathcal{M}_M \setminus \mathbb{R}$ with
  $\mathrm{int}\, A_{\lambda, M} = \emptyset$.
- `exists_ball_subset_differenceSet_compact`: uniform ball around $0$ inside $D_{\eta, M}$ for
  $\eta \in \mathcal{M}_M$ close to a compact subset $K \subseteq \mathcal{M}_M \setminus
  \mathbb{R}$ on which $\mathrm{int}\, A_{\lambda, M} = \emptyset$.

## Source correspondence

- `Interiorpts.tex` (Section 3, Lemma 3.1): `exists_inter_add_real_of_im_gt`.
- `Interiorpts.tex` (Section 3, Lemma 3.2): `not_mem_both_of_disjoint_rect`.
- `Interiorpts.tex` (Section 3, Lemma 3.3): `ordConnected_line_inter_of_tendsto_hausdorffDist`.
- `Interiorpts.tex` (Section 3, Lemma 3.4): `nonempty_interior_attractorSet_of_line_connected`.
- `Interiorpts.tex` (Section 3, Proposition 3.5): `exists_ball_subset_differenceSet_nhds`.
- `Interiorpts.tex` (Section 3, Corollary 3.6): `exists_ball_subset_differenceSet_compact`.
-/

public section

namespace Papers.arxiv_2610_36279

section GeometricSeparation

open Complex Metric Set TauCeti
open scoped Real Topology

private lemma borsuk_mem_slitPlane_of_notMem_segment_ds {q₁ q₂ z : ℂ}
    (hz : z ∉ segment ℝ q₁ q₂) : (z - q₁) / (z - q₂) ∈ Complex.slitPlane := by
  have hz2 : z ≠ q₂ := fun h ↦ hz (h ▸ right_mem_segment ℝ q₁ q₂)
  rw [Complex.mem_slitPlane_iff]
  by_contra! hnot
  let r : ℝ := -((z - q₁) / (z - q₂)).re
  have hr0 : 0 ≤ r := neg_nonneg.mpr hnot.1
  have heq_r : (z - q₁) / (z - q₂) = ((-r : ℝ) : ℂ) :=
    Complex.ext (by simp [r]) (by simp [hnot.2])
  have hmul : z - q₁ = ((-r : ℝ) : ℂ) * (z - q₂) := (div_eq_iff (sub_ne_zero.mpr hz2)).mp heq_r
  have h1r : (0 : ℝ) < 1 + r := by linarith
  have hc : (1 + (r : ℂ)) ≠ 0 := by exact_mod_cast h1r.ne'
  refine hz ⟨1 / (1 + r), r / (1 + r), by positivity, by positivity,
    by field_simp [h1r.ne'], ?_⟩
  apply mul_left_cancel₀ hc
  rw [Complex.real_smul, Complex.real_smul, mul_add]; push_cast at hmul ⊢
  have h1 : (1 + (r : ℂ)) * ((1 / (1 + (r : ℂ))) * q₁) = q₁ := by field_simp [hc]
  have h2 : (1 + (r : ℂ)) * (((r : ℂ) / (1 + (r : ℂ))) * q₂) = (r : ℂ) * q₂ := by field_simp [hc]
  rw [h1, h2]; linear_combination -hmul

private lemma eq_of_isPreconnected_of_forall_exp_eq_one_ds {S : Set ℂ} (hS : IsPreconnected S)
    (hexp : ∀ z ∈ S, Complex.exp z = 1) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  classical
  let k : ℂ → ℤ := fun z ↦
    if hz : z ∈ S then Classical.choose (Complex.exp_eq_one_iff.mp (hexp z hz)) else 0
  have hk : ∀ z ∈ S, z = (k z : ℂ) * (2 * Real.pi * Complex.I) := fun z hz ↦ by
    simp only [k, hz, ↓reduceDIte]
    exact Classical.choose_spec (Complex.exp_eq_one_iff.mp (hexp z hz))
  have him_k : ∀ z ∈ S, z.im / (2 * Real.pi) = (k z : ℝ) := fun z hz ↦ by
    have him := congrArg Complex.im (hk z hz)
    have h2pi_im : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by simp
    have h2pi_re : (2 * (Real.pi : ℂ) * Complex.I).re = 0 := by simp
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, h2pi_im, h2pi_re,
      mul_zero, add_zero] at him
    rw [him, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  have hle : ∀ {x y : ℂ}, x ∈ S → y ∈ S → k x ≤ k y := fun {x y} hx hy ↦ by
    by_contra! hgt
    have hgt1 : (k y : ℝ) + 1 ≤ (k x : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    obtain ⟨z, hzS, hzm⟩ := hS.intermediate_value hy hx
      (Complex.continuous_im.div_const _).continuousOn
      (⟨by linarith [him_k y hy], by linarith [him_k x hx]⟩ :
        (k y : ℝ) + 1 / 2 ∈ Set.Icc (y.im / (2 * Real.pi)) (x.im / (2 * Real.pi)))
    dsimp only at hzm; rw [him_k z hzS] at hzm
    have h2 : (2 * k z : ℤ) = 2 * k y + 1 := by
      exact_mod_cast (show ((2 * k z : ℤ) : ℝ) = ((2 * k y + 1 : ℤ) : ℝ) by
        push_cast at hzm ⊢; linarith)
    omega
  rw [hk a ha, hk b hb, le_antisymm (hle ha hb) (hle hb ha)]

private lemma eq_of_exp_eq_of_im_diff_lt_ds {u v : ℂ} (hexp : Complex.exp u = Complex.exp v)
    (hbound : |u.im - v.im| < 2 * Real.pi) : u = v := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  have h2pi_im : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by simp
  have h2pi_re : (2 * (Real.pi : ℂ) * Complex.I).re = 0 := by simp
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    h2pi_im, h2pi_re, mul_zero, add_zero] at him
  have hk0 : k = 0 := by
    by_contra hkne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    have him' : u.im - v.im = (k : ℝ) * (2 * Real.pi) := by linarith
    rw [him', abs_mul, abs_of_pos Real.two_pi_pos] at hbound; nlinarith [Real.pi_pos]
  rw [hk, hk0]; simp

private lemma cross_ratio_im_sign {x₀ x₁ y₀ : ℝ} {z : ℂ} :
    ((z - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)) /
      (z - ((x₁ : ℂ) + (y₀ : ℂ) * Complex.I))).im =
    (z.im - y₀) * (x₀ - x₁) / Complex.normSq (z - ((x₁ : ℂ) + (y₀ : ℂ) * Complex.I)) := by
  rw [Complex.div_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, zero_add, add_zero]; ring

private lemma exp_log_upper_half {u : ℂ} (hu_im : 0 ≤ u.im) (hu_ne : u ≠ 0) :
    Complex.exp ((Real.log ‖u‖ : ℂ) + (Real.arccos (u.re / ‖u‖) : ℂ) * Complex.I -
      Real.pi * Complex.I) = -u := by
  have hlog : (Real.log ‖u‖ : ℂ) + (Real.arccos (u.re / ‖u‖) : ℂ) * Complex.I = Complex.log u := by
    rw [Complex.log, Complex.arg_of_im_nonneg_of_ne_zero hu_im hu_ne]
  rw [hlog, Complex.exp_sub, Complex.exp_log hu_ne, Complex.exp_pi_mul_I]; ring

private lemma exp_log_lower_half {u : ℂ} (hu_im : u.im ≤ 0) (hu_ne : u ≠ 0) :
    Complex.exp ((Real.log ‖u‖ : ℂ) - (Real.arccos (u.re / ‖u‖) : ℂ) * Complex.I +
      Real.pi * Complex.I) = -u := by
  rcases lt_or_eq_of_le hu_im with hlt | heq
  · have hlog :
        (Real.log ‖u‖ : ℂ) - (Real.arccos (u.re / ‖u‖) : ℂ) * Complex.I = Complex.log u := by
      rw [Complex.log, Complex.arg_of_im_neg hlt]; push_cast; ring
    rw [hlog, Complex.exp_add, Complex.exp_log hu_ne, Complex.exp_pi_mul_I]; ring
  · have hre_ne : u.re ≠ 0 := fun hre ↦ hu_ne (Complex.ext hre heq)
    have hnorm : ‖u‖ = |u.re| := by
      rw [Complex.norm_def, Complex.normSq_apply, heq, mul_zero, add_zero, ← sq,
        Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hre_ne with hneg | hpos
    · have hdiv : u.re / ‖u‖ = -1 := by rw [hnorm, abs_of_neg hneg]; field_simp [hneg.ne]
      rw [hdiv, Real.arccos_neg_one, show (Real.log ‖u‖ : ℂ) - (Real.pi : ℂ) * Complex.I +
        (Real.pi : ℂ) * Complex.I = (Real.log ‖u‖ : ℂ) by ring, ← Complex.ofReal_exp,
        Real.exp_log (norm_pos_iff.mpr hu_ne), hnorm, abs_of_neg hneg]
      apply Complex.ext <;> simp [heq]
    · have hdiv : u.re / ‖u‖ = 1 := by rw [hnorm, abs_of_pos hpos]; field_simp [hpos.ne]
      rw [hdiv, Real.arccos_one]; simp only [Complex.ofReal_zero, zero_mul, sub_zero]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hu_ne),
        Complex.exp_pi_mul_I, hnorm, abs_of_pos hpos]
      apply Complex.ext <;> simp [heq]

/-- **Lemma 3.1** (`\label{gammalemma}`): If $\gamma : [0, 1] \to \mathbb{C}$ is continuous with
$\mathrm{Im}\,\gamma(0) = \mathrm{Im}\,\gamma(1)$, $\mathrm{Re}\,\gamma(0) <
\mathrm{Re}\,\gamma(1)$, and $\mathrm{Im}\,\gamma(t) > \mathrm{Im}\,\gamma(0)$ for
all $t \in (0, 1)$, then $\gamma([0, 1])$ intersects $\gamma([0, 1]) + s$ for every $0 < s <
\mathrm{Re}\,\gamma(1) - \mathrm{Re}\,\gamma(0)$. -/
theorem exists_inter_add_real_of_im_gt {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hγ_im : (γ 0).im = (γ 1).im) (hγ_re : (γ 0).re < (γ 1).re)
    (hγ_gt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (γ 0).im < (γ t).im) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < (γ 1).re - (γ 0).re) :
    (γ '' Set.Icc 0 1 ∩ ((· + (s : ℂ)) '' (γ '' Set.Icc 0 1))).Nonempty := by
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot
  let x₀ : ℝ := (γ 0).re; let x₁ : ℝ := (γ 1).re; let y₀ : ℝ := (γ 0).im
  let q₁ : ℂ := γ 0; let q₂ : ℂ := γ 1
  have hq₁_eq : q₁ = (x₀ : ℂ) + (y₀ : ℂ) * Complex.I := by apply Complex.ext <;> simp [q₁, x₀, y₀]
  have hq₂_eq : q₂ = (x₁ : ℂ) + (y₀ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [q₂, x₁, y₀, hγ_im]
  have hγ_im_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, y₀ ≤ (γ t).im := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0; · exact le_rfl
    rcases eq_or_lt_of_le ht.2 with rfl | ht1; · dsimp [y₀]; exact hγ_im.le
    exact (hγ_gt t ⟨ht0, ht1⟩).le
  let p₁ : ℂ := q₁ + (s : ℂ); let p₂ : ℂ := q₂ + (s : ℂ)
  let p₁' : ℂ := p₁ - Complex.I; let p₂' : ℂ := p₂ - Complex.I
  let segL : Set ℂ := (fun t : ℝ ↦ p₁' + (t : ℂ) * Complex.I) '' Set.Icc 0 1
  let arc : Set ℂ := (· + (s : ℂ)) '' (γ '' Set.Icc 0 1)
  let segR : Set ℂ := (fun t : ℝ ↦ p₂ - (t : ℂ) * Complex.I) '' Set.Icc 0 1
  let segB : Set ℂ := (fun t : ℝ ↦ p₁' + (t : ℂ) * (x₁ - x₀)) '' Set.Icc 0 1
  let K_loop : Set ℂ := (segL ∪ arc) ∪ (segR ∪ segB)
  have hK_closed : IsClosed K_loop :=
    (((isCompact_Icc.image (by fun_prop)).union
      ((isCompact_Icc.image_of_continuousOn hγ_cont).image (by fun_prop))).union
      ((isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop)))).isClosed
  have hγ_disj_K : γ '' Set.Icc 0 1 ⊆ K_loopᶜ := by
    rintro _ ⟨t, ht, rfl⟩ ((⟨τ, hτ, heq⟩ | h2) | (⟨τ, hτ, heq⟩ | ⟨τ, _, heq⟩))
    · have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
      simp [p₁', p₁, q₁] at hre him
      rcases eq_or_lt_of_le ht.1 with rfl | ht0; · linarith
      rcases eq_or_lt_of_le ht.2 with rfl | ht1; · linarith
      have := hγ_gt t ⟨ht0, ht1⟩; linarith [hτ.2]
    · exact Set.disjoint_left.mp hnot (Set.mem_image_of_mem _ ht) h2
    · have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
      simp [p₂, q₂] at hre him
      rcases eq_or_lt_of_le ht.1 with rfl | ht0; · linarith
      rcases eq_or_lt_of_le ht.2 with rfl | ht1; · linarith
      have := hγ_gt t ⟨ht0, ht1⟩; linarith [hτ.1, hγ_im]
    · have him := congrArg Complex.im heq; simp [p₁', p₁, q₁] at him; linarith [hγ_im_ge t ht]
  have hq12_cc : q₂ ∈ connectedComponentIn K_loopᶜ q₁ :=
    (isPreconnected_Icc.image γ hγ_cont).subset_connectedComponentIn
      (Set.mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one))
      hγ_disj_K (Set.mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))
  obtain ⟨L, hLc, hLeq⟩ :=
    hasContinuousLogOn_iff.mp (hasContinuousLogOn_sub_div_sub hK_closed hq12_cc)
  let w : ℂ → ℂ := fun z ↦ (z - q₁) / (z - q₂)
  have hw_cont : ∀ S : Set ℂ, (∀ z ∈ S, z ≠ q₂) → ContinuousOn w S := fun S hS ↦
    (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn fun z hz ↦ sub_ne_zero.mpr (hS z hz)
  have hK_ne_q1 : ∀ z ∈ K_loop, z ≠ q₁ := fun z hz hzq ↦
    hγ_disj_K (Set.mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one))
      (show q₁ ∈ K_loop from hzq ▸ hz)
  have hK_ne_q2 : ∀ z ∈ K_loop, z ≠ q₂ := fun z hz hzq ↦
    hγ_disj_K (Set.mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))
      (show q₂ ∈ K_loop from hzq ▸ hz)
  have hw_ne : ∀ z ∈ K_loop, w z ≠ 0 := fun z hz ↦
    div_ne_zero (sub_ne_zero.mpr (hK_ne_q1 z hz)) (sub_ne_zero.mpr (hK_ne_q2 z hz))
  have him_sign_of : ∀ {z : ℂ},
      ((z.im - y₀) ≤ 0 → (-w z).im ≤ 0) ∧ (0 ≤ (z.im - y₀) → 0 ≤ (-w z).im) := fun {z} ↦ by
    have him := cross_ratio_im_sign (x₀ := x₀) (x₁ := x₁) (y₀ := y₀) (z := z)
    rw [← hq₁_eq, ← hq₂_eq] at him; dsimp only [w]; rw [Complex.neg_im, him]
    dsimp only [x₀, x₁]
    exact ⟨fun hz ↦ neg_nonpos.mpr (div_nonneg (mul_nonneg_of_nonpos_of_nonpos hz
        (sub_nonpos.mpr hγ_re.le)) (Complex.normSq_nonneg (z - q₂))),
      fun hz ↦ neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz
        (sub_nonpos.mpr hγ_re.le)) (Complex.normSq_nonneg (z - q₂)))⟩
  have hsegL_im : ∀ z ∈ segL, (-w z).im ≤ 0 := fun _ ⟨τ, hτ, heq⟩ ↦
    heq ▸ him_sign_of.1 (by simp [p₁', p₁, q₁, y₀]; linarith [hτ.2])
  have harc_im : ∀ z ∈ arc, 0 ≤ (-w z).im := fun _ ⟨_, ⟨t, ht, rfl⟩, heq⟩ ↦
    heq ▸ him_sign_of.2
      (by simp only [Complex.add_im, Complex.ofReal_im, add_zero]; linarith [hγ_im_ge t ht])
  have hsegR_im : ∀ z ∈ segR, (-w z).im ≤ 0 := fun _ ⟨τ, hτ, heq⟩ ↦
    heq ▸ him_sign_of.1 (by simp [p₂, q₂, y₀, hγ_im]; linarith [hτ.1])
  let g_branch : ℝ → ℂ → ℂ := fun sgn z ↦
    (Real.log ‖-w z‖ : ℂ) + (sgn : ℂ) *
      ((Real.arccos ((-w z).re / ‖-w z‖) : ℂ) * Complex.I - Real.pi * Complex.I)
  have hg_cont : ∀ sgn : ℝ, ∀ S : Set ℂ, S ⊆ K_loop → ContinuousOn (g_branch sgn) S :=
    fun sgn S hS ↦ by
      have hwc := (hw_cont S fun z hz ↦ hK_ne_q2 z (hS hz)).neg
      have hnc : ContinuousOn (fun z ↦ ‖-w z‖) S := continuous_norm.comp_continuousOn hwc
      have hpos : ∀ z ∈ S, ‖-w z‖ ≠ 0 :=
        fun z hz ↦ norm_ne_zero_iff.mpr (neg_ne_zero.mpr (hw_ne z (hS hz)))
      exact (Complex.continuous_ofReal.comp_continuousOn (hnc.log hpos)).add
        (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
          (Real.continuous_arccos.comp_continuousOn
            ((Complex.continuous_re.comp_continuousOn hwc).div hnc hpos))).mul
          continuousOn_const |>.sub continuousOn_const))
  let g_up : ℂ → ℂ := g_branch 1; let g_dn : ℂ → ℂ := g_branch (-1)
  have hp₁'_L : p₁' ∈ segL := ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
  have hp₁_L : p₁ ∈ segL := ⟨1, right_mem_Icc.mpr zero_le_one, by simp [p₁']⟩
  have hp₁_arc : p₁ ∈ arc := ⟨q₁, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩, rfl⟩
  have hp₂_arc : p₂ ∈ arc := ⟨q₂, ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩, rfl⟩
  have hp₂_R : p₂ ∈ segR := ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
  have hp₂'_R : p₂' ∈ segR := ⟨1, right_mem_Icc.mpr zero_le_one, by simp [p₂']⟩
  have hp₁'_B : p₁' ∈ segB := ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
  have hp₂'_B : p₂' ∈ segB := ⟨1, right_mem_Icc.mpr zero_le_one, by
    apply Complex.ext
    · simp only [Complex.ofReal_one, one_mul, Complex.add_re, p₁', p₁, q₁, p₂', p₂, q₂, x₀, x₁,
        Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero]; ring
    · simp [p₂', p₁', p₂, p₁, q₂, q₁, hγ_im]⟩
  have hg_dn_form : ∀ z : ℂ, g_dn z = (Real.log ‖-w z‖ : ℂ) -
      (Real.arccos ((-w z).re / ‖-w z‖) : ℂ) * Complex.I + Real.pi * Complex.I := fun z ↦ by
    dsimp [g_dn, g_branch]; push_cast; ring
  have hdiff_L : g_dn p₁ - L p₁ = g_dn p₁' - L p₁' := by
    refine eq_of_isPreconnected_of_forall_exp_eq_one_ds
      ((isPreconnected_Icc.image _ (by fun_prop)).image (fun z ↦ g_dn z - L z)
        ((hg_cont (-1) segL fun _ h ↦ Or.inl (Or.inl h)).sub
          (hLc.mono fun _ h ↦ Or.inl (Or.inl h))))
      ?_ (Set.mem_image_of_mem _ hp₁_L) (Set.mem_image_of_mem _ hp₁'_L)
    rintro _ ⟨z, hzL, rfl⟩; have hzK : z ∈ K_loop := Or.inl (Or.inl hzL)
    rw [Complex.exp_sub, hg_dn_form, exp_log_lower_half (hsegL_im z hzL)
      (neg_ne_zero.mpr (hw_ne z hzK)), neg_neg, hLeq z hzK, div_self (hw_ne z hzK)]
  have hdiff_arc : g_up p₂ - L p₂ = g_up p₁ - L p₁ := by
    refine eq_of_isPreconnected_of_forall_exp_eq_one_ds
      (((isPreconnected_Icc.image γ hγ_cont).image (· + (s : ℂ)) (by fun_prop)).image
        (fun z ↦ g_up z - L z)
        ((hg_cont 1 arc fun _ h ↦ Or.inl (Or.inr h)).sub (hLc.mono fun _ h ↦ Or.inl (Or.inr h))))
      ?_ (Set.mem_image_of_mem _ hp₂_arc) (Set.mem_image_of_mem _ hp₁_arc)
    rintro _ ⟨z, hzA, rfl⟩; have hzK : z ∈ K_loop := Or.inl (Or.inr hzA)
    have hge : g_up z = (Real.log ‖-w z‖ : ℂ) + (Real.arccos ((-w z).re / ‖-w z‖) : ℂ) * Complex.I -
        Real.pi * Complex.I := by dsimp [g_up, g_branch]; ring
    rw [Complex.exp_sub, hge, exp_log_upper_half (harc_im z hzA) (neg_ne_zero.mpr (hw_ne z hzK)),
      neg_neg, hLeq z hzK, div_self (hw_ne z hzK)]
  have hdiff_R : g_dn p₂' - L p₂' = g_dn p₂ - L p₂ := by
    refine eq_of_isPreconnected_of_forall_exp_eq_one_ds
      ((isPreconnected_Icc.image _ (by fun_prop)).image (fun z ↦ g_dn z - L z)
        ((hg_cont (-1) segR fun _ h ↦ Or.inr (Or.inl h)).sub
          (hLc.mono fun _ h ↦ Or.inr (Or.inl h))))
      ?_ (Set.mem_image_of_mem _ hp₂'_R) (Set.mem_image_of_mem _ hp₂_R)
    rintro _ ⟨z, hzR, rfl⟩; have hzK : z ∈ K_loop := Or.inr (Or.inl hzR)
    rw [Complex.exp_sub, hg_dn_form, exp_log_lower_half (hsegR_im z hzR)
      (neg_ne_zero.mpr (hw_ne z hzK)), neg_neg, hLeq z hzK, div_self (hw_ne z hzK)]
  have hsegB_slit : ∀ z ∈ segB, w z ∈ Complex.slitPlane := by
    rintro _ ⟨τ, _, rfl⟩
    refine borsuk_mem_slitPlane_of_notMem_segment_ds fun hseg ↦ ?_
    obtain ⟨a, b, _, _, hab, heq⟩ := hseg
    have him := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, p₁', p₁, q₁, q₂, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, add_zero, sub_im, hγ_im] at him
    exact one_ne_zero (by linear_combination him - (γ 1).im * hab)
  have hdiff_B : Complex.log (w p₂') - L p₂' = Complex.log (w p₁') - L p₁' := by
    refine eq_of_isPreconnected_of_forall_exp_eq_one_ds
      ((isPreconnected_Icc.image _ (by fun_prop)).image (fun z ↦ Complex.log (w z) - L z)
        (((hw_cont segB fun z hz ↦ hK_ne_q2 z (Or.inr (Or.inr hz))).clog hsegB_slit).sub
          (hLc.mono fun _ h ↦ Or.inr (Or.inr h))))
      ?_ (Set.mem_image_of_mem _ hp₂'_B) (Set.mem_image_of_mem _ hp₁'_B)
    rintro _ ⟨z, hzB, rfl⟩
    have hzK : z ∈ K_loop := Or.inr (Or.inr hzB)
    rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hsegB_slit z hzB)),
      hLeq z hzK, div_self (hw_ne z hzK)]
  have hp1_match : g_dn p₁ = g_up p₁ + 2 * Real.pi * Complex.I := by
    have hwp1_im : (-w p₁).im = 0 := le_antisymm (hsegL_im p₁ hp₁_L) (harc_im p₁ hp₁_arc)
    have hwp1_re : 0 < (-w p₁).re := by
      have hw1 : w p₁ = ((s / (x₀ + s - x₁) : ℝ) : ℂ) := by
        dsimp [w]; rw [show p₁ - q₁ = (s : ℂ) by simp [p₁],
          show p₁ - q₂ = ((x₀ + s - x₁ : ℝ) : ℂ) by
            apply Complex.ext <;> simp [p₁, q₁, q₂, x₀, x₁, hγ_im], Complex.ofReal_div]
      rw [hw1]; simp only [Complex.neg_re, Complex.ofReal_re]
      exact neg_pos.mpr (div_neg_of_pos_of_neg hs0 (by linarith))
    have hnorm : ‖-w p₁‖ = (-w p₁).re := by
      rw [Complex.norm_def, Complex.normSq_apply, hwp1_im, mul_zero, add_zero,
        Real.sqrt_mul_self hwp1_re.le]
    have hdiv : (-w p₁).re / ‖-w p₁‖ = 1 := by rw [hnorm]; exact div_self hwp1_re.ne'
    dsimp [g_dn, g_up, g_branch]; rw [show -(w p₁).re / ‖-w p₁‖ = 1 from hdiv, Real.arccos_one]
    simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_neg, Complex.ofReal_one]; ring
  have hp2_match : g_dn p₂ = g_up p₂ := by
    have hwp2_im : (-w p₂).im = 0 := le_antisymm (hsegR_im p₂ hp₂_R) (harc_im p₂ hp₂_arc)
    have hwp2_re : (-w p₂).re < 0 := by
      have hw2 : w p₂ = (((x₁ + s - x₀) / s : ℝ) : ℂ) := by
        dsimp [w]; rw [show p₂ - q₁ = ((x₁ + s - x₀ : ℝ) : ℂ) by
            apply Complex.ext <;> simp [p₂, q₁, q₂, x₀, x₁, hγ_im],
          show p₂ - q₂ = (s : ℂ) by simp [p₂], Complex.ofReal_div]
      rw [hw2]; simp only [Complex.neg_re, Complex.ofReal_re]
      exact neg_neg_of_pos (div_pos (by linarith) hs0)
    have hnorm : ‖-w p₂‖ = -(-w p₂).re := by
      rw [Complex.norm_def, Complex.normSq_apply, hwp2_im, mul_zero, add_zero, ← sq,
        Real.sqrt_sq_eq_abs, abs_of_neg hwp2_re]
    have hdiv : (-w p₂).re / ‖-w p₂‖ = -1 := by rw [hnorm, div_neg, div_self hwp2_re.ne]
    dsimp [g_dn, g_up, g_branch]
    rw [show -(w p₂).re / ‖-w p₂‖ = -1 from hdiv, Real.arccos_neg_one]; push_cast; ring
  have hg_dn_rel : ∀ p ∈ segL ∪ segR, p.im < y₀ → p ∈ segB → g_dn p = Complex.log (w p) := by
    intro p hpLR hp_im hpB
    have hpK : p ∈ K_loop := Or.elim hpLR (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr (Or.inl h))
    have hneg_im : (-w p).im ≤ 0 := Or.elim hpLR (fun h ↦ hsegL_im p h) (fun h ↦ hsegR_im p h)
    refine eq_of_exp_eq_of_im_diff_lt_ds ?_ ?_
    · rw [hg_dn_form, exp_log_lower_half hneg_im (neg_ne_zero.mpr (hw_ne p hpK)),
        neg_neg, Complex.exp_log (Complex.slitPlane_ne_zero (hsegB_slit p hpB))]
    · have hw_im : 0 < (w p).im := by
        have him := cross_ratio_im_sign (x₀ := x₀) (x₁ := x₁) (y₀ := y₀) (z := p)
        rw [← hq₁_eq, ← hq₂_eq] at him; dsimp [w]; rw [him]
        exact div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
          (Complex.normSq_pos.mpr (sub_ne_zero.mpr (hK_ne_q2 p hpK)))
      have hlog_im : 0 < (Complex.log (w p)).im ∧ (Complex.log (w p)).im < Real.pi := by
        rw [Complex.log_im]; exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw_im.le)
          (fun h ↦ hw_im.ne' (Complex.arg_eq_zero_iff.mp h.symm).2),
          Complex.arg_lt_pi_iff.mpr (Or.inr hw_im.ne')⟩
      have hneg_lt : (-w p).im < 0 := by simpa using hw_im
      have hg_im : 0 < (g_dn p).im ∧ (g_dn p).im < Real.pi := by
        have hlog_eq :
            (Real.log ‖-w p‖ : ℂ) - (Real.arccos ((-w p).re / ‖-w p‖) : ℂ) * Complex.I =
            Complex.log (-w p) := by
          rw [Complex.log, Complex.arg_of_im_neg hneg_lt]; push_cast; ring
        rw [hg_dn_form, hlog_eq, Complex.add_im, Complex.log_im,
          show ((Real.pi : ℂ) * Complex.I).im = Real.pi by simp]
        exact ⟨by linarith [Complex.neg_pi_lt_arg (-w p)],
          by linarith [Complex.arg_neg_iff.mpr hneg_lt]⟩
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  have hp1'_rel : g_dn p₁' = Complex.log (w p₁') :=
    hg_dn_rel p₁' (Or.inl hp₁'_L) (by simp [p₁', p₁, q₁, y₀]) hp₁'_B
  have hp2'_rel : g_dn p₂' = Complex.log (w p₂') :=
    hg_dn_rel p₂' (Or.inr hp₂'_R) (by simp [p₂', p₂, q₂, y₀, hγ_im]) hp₂'_B
  have h2pi : (2 * Real.pi : ℂ) * Complex.I = 0 := by
    linear_combination hdiff_R + hp2_match + hdiff_arc - hp1_match + hdiff_L - hdiff_B -
      hp2'_rel + hp1'_rel
  simpa using congrArg Complex.im h2pi

private lemma isConnected_thickening {K : Set ℂ} (hKconn : IsConnected K) {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (Metric.thickening δ K) := by
  have heq : Metric.thickening δ K =
      (fun p : ℂ × ℂ ↦ p.1 + p.2) '' (K ×ˢ Metric.ball (0 : ℂ) δ) := by
    ext z; simp only [Metric.mem_thickening_iff, Set.mem_image, Set.mem_prod, Prod.exists,
      Metric.mem_ball, dist_zero_right]
    exact ⟨fun ⟨w, hwK, hdist⟩ ↦ ⟨w, z - w, ⟨hwK, by simpa [Complex.dist_eq] using hdist⟩,
      add_sub_cancel w z⟩, fun ⟨w, d, ⟨hwK, hd⟩, hwd⟩ ↦
      ⟨w, hwK, by rw [← hwd, Complex.dist_eq, add_sub_cancel_left]; exact hd⟩⟩
  rw [heq]
  exact (hKconn.prod ⟨⟨0, Metric.mem_ball_self hδ⟩, (convex_ball (0 : ℂ) δ).isPreconnected⟩).image
    _ (continuous_fst.add continuous_snd).continuousOn

private lemma isClosed_rect_ds (c h a b : ℝ) :
    IsClosed {z : ℂ | |z.re - c| ≤ a ∧ |z.im - h| ≤ b} :=
  (isClosed_le (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
    continuous_const).inter
    (isClosed_le (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
      continuous_const)

/-- **Lemma 3.2** (`\label{squarelemma}`): Let $K \subseteq \mathbb{C}$ be compact and
connected, $0 < s < 2a$, $b > 0$, and $K \cap (K + s) = \emptyset$. If the closed rectangle
$Q = \{z \in \mathbb{C} \mid |\mathrm{Re}(z) - c| \le a,\, |\mathrm{Im}(z) - h| \le b\}$
is disjoint from $K$, then $K$ cannot contain both a point $z_1$ with $\mathrm{Re}(z_1) <
c - a$, $|\mathrm{Im}(z_1) - h| < b$ and a point $z_2$ with $\mathrm{Re}(z_2) > c + a$,
$|\mathrm{Im}(z_2) - h| < b$. -/
theorem not_mem_both_of_disjoint_rect {K : Set ℂ} (hKc : IsCompact K) (hKconn : IsConnected K)
    {c h a b s : ℝ} (hs0 : 0 < s) (hsa : s < 2 * a) (hb0 : 0 < b)
    (hdisj_shift : Disjoint K ((· + (s : ℂ)) '' K))
    (hdisj_rect : Disjoint {z : ℂ | |z.re - c| ≤ a ∧ |z.im - h| ≤ b} K)
    {z₁ z₂ : ℂ} (hz₁K : z₁ ∈ K) (hz₂K : z₂ ∈ K)
    (hz₁_re : z₁.re < c - a) (hz₁_im : |z₁.im - h| < b)
    (hz₂_re : c + a < z₂.re) (hz₂_im : |z₂.im - h| < b) : False := by
  let Q : Set ℂ := {z : ℂ | |z.re - c| ≤ a ∧ |z.im - h| ≤ b}
  have hQ_comp : IsCompact Q := Metric.isCompact_of_isClosed_isBounded (isClosed_rect_ds c h a b) <|
    isBounded_iff_forall_norm_le.mpr ⟨|c| + a + (|h| + b), fun z hz ↦
      (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add
        (by linarith [abs_sub_abs_le_abs_sub z.re c, hz.1])
        (by linarith [abs_sub_abs_le_abs_sub z.im h, hz.2]))⟩
  obtain ⟨r₁, hr₁, hth₁⟩ :=
    hdisj_shift.exists_thickenings hKc (hKc.image (continuous_id.add continuous_const)).isClosed
  obtain ⟨r₂, hr₂, hth₂⟩ := hdisj_rect.exists_thickenings hQ_comp hKc.isClosed
  let δ : ℝ := min r₁ r₂
  have hδ : 0 < δ := lt_min hr₁ hr₂
  let U : Set ℂ := Metric.thickening δ K
  have hU_path : IsPathConnected U :=
    (Metric.isOpen_thickening.isConnected_iff_isPathConnected).mp (isConnected_thickening hKconn hδ)
  have hU_disj_Q : Disjoint Q U :=
    hth₂.mono (Metric.self_subset_thickening hr₂ Q) (Metric.thickening_mono (min_le_right _ _) K)
  have hU_disj_shift : Disjoint U ((· + (s : ℂ)) '' U) := by
    refine hth₁.mono (Metric.thickening_mono (min_le_left _ _) K) ?_
    rintro _ ⟨w, hwU, rfl⟩
    obtain ⟨k, hkK, hdist⟩ := Metric.mem_thickening_iff.mp hwU
    exact Metric.mem_thickening_iff.mpr ⟨k + (s : ℂ), Set.mem_image_of_mem _ hkK, by
      simpa [Complex.dist_eq] using hdist.trans_le (min_le_left r₁ r₂)⟩
  obtain ⟨γ, hγU⟩ := hU_path.joinedIn z₁ (Metric.self_subset_thickening hδ K hz₁K)
    z₂ (Metric.self_subset_thickening hδ K hz₂K)
  let f : ℝ → ℂ := γ.extend
  have hf_cont : Continuous f := γ.continuous_extend
  have hf_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ U := fun t ht ↦ by
    change γ.extend ((⟨t, ht⟩ : unitInterval) : ℝ) ∈ U
    rw [γ.extend_apply]; exact hγU ⟨t, ht⟩
  let L_left : Set ℂ := {z : ℂ | z.re ≤ c - a ∧ |z.im - h| ≤ b}
  let L_right : Set ℂ := {z : ℂ | c + a ≤ z.re ∧ |z.im - h| ≤ b}
  have hL_left_closed : IsClosed L_left :=
    (isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
        continuous_const)
  have hL_right_closed : IsClosed L_right :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
        continuous_const)
  have hL_disj : Disjoint L_left L_right :=
    Set.disjoint_left.mpr fun z hzL hzR ↦ by linarith [hzL.1, hzR.1]
  let S_right : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | f t ∈ L_right}
  let t_right : ℝ := sInf S_right
  have ht_right_mem : t_right ∈ S_right :=
    (isClosed_Icc.inter (hL_right_closed.preimage hf_cont)).csInf_mem
      ⟨1, right_mem_Icc.mpr zero_le_one, by simp [f, L_right, hz₂_re.le, hz₂_im.le]⟩
      ⟨0, fun _ ht ↦ ht.1.1⟩
  let S_left : Set ℝ := {t ∈ Set.Icc (0 : ℝ) t_right | f t ∈ L_left}
  let t_left : ℝ := sSup S_left
  have ht_left_mem : t_left ∈ S_left :=
    (isClosed_Icc.inter (hL_left_closed.preimage hf_cont)).csSup_mem
      ⟨0, ⟨le_rfl, ht_right_mem.1.1⟩, by simp [f, L_left, hz₁_re.le, hz₁_im.le]⟩
      ⟨t_right, fun _ ht ↦ ht.1.2⟩
  have ht_lt : t_left < t_right := lt_of_le_of_ne ht_left_mem.1.2 fun heq ↦
    Set.disjoint_left.mp hL_disj (heq ▸ ht_left_mem.2) ht_right_mem.2
  have hIoo_gt_b : ∀ t ∈ Set.Ioo t_left t_right, b < |(f t).im - h| := by
    intro t ht; by_contra! hle
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht_left_mem.1.1.trans ht.1.le, ht.2.le.trans ht_right_mem.1.2⟩
    have hre_gt : a < |(f t).re - c| := by
      by_contra! hre_le; exact Set.disjoint_left.mp hU_disj_Q ⟨hre_le, hle⟩ (hf_mem t ht01)
    rcases lt_abs.mp hre_gt with hright | hleft
    · exact not_lt_of_ge (csInf_le (⟨(0 : ℝ), fun _ hx ↦ hx.1.1⟩ : BddBelow S_right)
        (⟨ht01, ⟨by linarith, hle⟩⟩ : t ∈ S_right)) ht.2
    · exact not_lt_of_ge (le_csSup (⟨t_right, fun _ hx ↦ hx.1.2⟩ : BddAbove S_left)
        (⟨⟨ht01.1, ht.2.le⟩, ⟨by linarith, hle⟩⟩ : t ∈ S_left)) ht.1
  let t_mid : ℝ := (t_left + t_right) / 2
  have ht_mid : t_mid ∈ Set.Ioo t_left t_right := by dsimp [t_mid]; constructor <;> linarith
  have hstep_pos : ∀ {V : Set ℂ} {h₀ : ℝ} {g : ℝ → ℂ},
      Disjoint V ((· + (s : ℂ)) '' V) → Continuous g →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ V) →
      (g t_left).re ≤ c - a → |(g t_left).im - h₀| ≤ b →
      c + a ≤ (g t_right).re → |(g t_right).im - h₀| ≤ b →
      (∀ t ∈ Set.Ioo t_left t_right, b < |(g t).im - h₀|) →
      b < (g t_mid).im - h₀ → False := by
    intro V h₀ g hV_disj hg_cont hg_V hgL_re hgL_im hgR_re hgR_im hg_gt hg_mid
    have hIoo_pos : ∀ t ∈ Set.Ioo t_left t_right, h₀ + b < (g t).im := by
      intro t ht; by_contra! hle
      have hlt_neg : (g t).im - h₀ < -b :=
        by rcases lt_abs.mp (hg_gt t ht) with h1 | h2 <;> linarith
      have hg_im_cont : ContinuousOn (fun s ↦ (g s).im - h₀) (Set.Icc 0 1) :=
        ((Complex.continuous_im.comp hg_cont).sub continuous_const).continuousOn
      rcases le_total t t_mid with hle_m | hge_m
      · obtain ⟨t', ht', heq⟩ := intermediate_value_Ioo hle_m
          (hg_im_cont.mono fun x hx ↦
            ⟨ht_left_mem.1.1.trans (ht.1.le.trans hx.1),
             hx.2.trans (ht_mid.2.le.trans ht_right_mem.1.2)⟩)
          (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo ((g t).im - h₀) ((g t_mid).im - h₀))
        have := hg_gt t' ⟨ht.1.trans ht'.1, ht'.2.trans ht_mid.2⟩
        dsimp only at heq; rw [heq, abs_zero] at this; linarith
      · obtain ⟨t', ht', heq⟩ := intermediate_value_Ioo' hge_m
          (hg_im_cont.mono fun x hx ↦
            ⟨ht_left_mem.1.1.trans (ht_mid.1.le.trans hx.1),
             hx.2.trans (ht.2.le.trans ht_right_mem.1.2)⟩)
          (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo ((g t).im - h₀) ((g t_mid).im - h₀))
        have := hg_gt t' ⟨ht_mid.1.trans ht'.1, ht'.2.trans ht.2⟩
        dsimp only at heq; rw [heq, abs_zero] at this; linarith
    have h_end_ge : ∀ t₀ ∈ ({t_left, t_right} : Set ℝ), h₀ + b ≤ (g t₀).im := by
      intro t₀ ht₀; by_contra! hlt
      obtain ⟨δ, hδ_pos, hδ_im⟩ := Metric.continuous_iff.mp
        (Complex.continuous_im.comp hg_cont) t₀ (h₀ + b - (g t₀).im) (by linarith)
      let η : ℝ := min ((t_right - t_left) / 2) (δ / 2)
      have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
      have hη_le1 : η ≤ (t_right - t_left) / 2 := min_le_left _ _
      have hη_le2 : η ≤ δ / 2 := min_le_right _ _
      rcases ht₀ with rfl | rfl
      · have hdist_lt : dist (t_left + η) t_left < δ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]; linarith
        have hdiff := (abs_lt.mp (hδ_im (t_left + η) hdist_lt)).2
        dsimp only [Function.comp_apply] at hdiff
        linarith [hIoo_pos (t_left + η) ⟨by linarith, by linarith⟩]
      · have hdist_lt : dist (t_right - η) t_right < δ := by
          rw [Real.dist_eq, show t_right - η - t_right = -η by ring,
            abs_neg, abs_of_pos hη_pos]; linarith
        have hdiff := (abs_lt.mp (hδ_im (t_right - η) hdist_lt)).2
        dsimp only [Function.comp_apply] at hdiff
        linarith [hIoo_pos (t_right - η) ⟨by linarith, by linarith⟩]
    have hgL_eq : (g t_left).im = h₀ + b :=
      le_antisymm (by linarith [(abs_le.mp hgL_im).2]) (h_end_ge t_left (by simp))
    have hgR_eq : (g t_right).im = h₀ + b :=
      le_antisymm (by linarith [(abs_le.mp hgR_im).2]) (h_end_ge t_right (by simp))
    let g_seg : ℝ → ℂ := fun u ↦ g (t_left + u * (t_right - t_left))
    have hg_seg_cont : ContinuousOn g_seg (Set.Icc 0 1) := (hg_cont.comp (by fun_prop)).continuousOn
    have hg_seg_0 : g_seg 0 = g t_left := by simp [g_seg]
    have hg_seg_1 : g_seg 1 = g t_right := by simp [g_seg]
    have hg_seg_im : (g_seg 0).im = (g_seg 1).im := by rw [hg_seg_0, hg_seg_1, hgL_eq, hgR_eq]
    have hg_seg_re : (g_seg 0).re < (g_seg 1).re := by rw [hg_seg_0, hg_seg_1]; linarith
    have hg_seg_gt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (g_seg 0).im < (g_seg u).im := fun u hu ↦ by
      rw [hg_seg_0, hgL_eq]; exact hIoo_pos _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    obtain ⟨w, hw1, hw2⟩ := exists_inter_add_real_of_im_gt hg_seg_cont hg_seg_im hg_seg_re
      hg_seg_gt hs0 (by rw [hg_seg_0, hg_seg_1]; linarith)
    have hg_seg_sub_V : g_seg '' Set.Icc 0 1 ⊆ V := by
      rintro _ ⟨u, hu, rfl⟩
      exact hg_V _ ⟨by nlinarith [hu.1, ht_left_mem.1.1], by nlinarith [hu.2, ht_right_mem.1.2]⟩
    exact Set.disjoint_left.mp hV_disj (hg_seg_sub_V hw1) (Set.image_mono hg_seg_sub_V hw2)
  by_cases hmid : b < (f t_mid).im - h
  · exact hstep_pos hU_disj_shift hf_cont hf_mem ht_left_mem.2.1 ht_left_mem.2.2
      ht_right_mem.2.1 ht_right_mem.2.2 hIoo_gt_b hmid
  · have hmid_neg : b < (starRingEnd ℂ (f t_mid)).im - (-h) := by
      rcases lt_abs.mp (hIoo_gt_b t_mid ht_mid) with h1 | h2
      · exact absurd h1 hmid
      · simp only [Complex.conj_im]; linarith
    have hconj_disj : Disjoint (starRingEnd ℂ '' U) ((· + (s : ℂ)) '' (starRingEnd ℂ '' U)) := by
      rw [Set.disjoint_left]; rintro _ ⟨z, hzU, rfl⟩ ⟨_, ⟨w, hwU, rfl⟩, heq⟩
      dsimp only at heq
      have hzw : z = w + (s : ℂ) := (starRingEnd ℂ).injective <| by
        rw [← heq, map_add, Complex.conj_ofReal]
      exact Set.disjoint_left.mp hU_disj_shift hzU ⟨w, hwU, hzw.symm⟩
    refine hstep_pos hconj_disj (Complex.continuous_conj.comp hf_cont)
      (fun t ht ↦ Set.mem_image_of_mem _ (hf_mem t ht)) (by simpa using ht_left_mem.2.1)
      (by change |-(f t_left).im - (-h)| ≤ b
          rw [show -(f t_left).im - (-h) = -((f t_left).im - h) by ring, abs_neg]
          exact ht_left_mem.2.2)
      (by simpa using ht_right_mem.2.1)
      (by change |-(f t_right).im - (-h)| ≤ b
          rw [show -(f t_right).im - (-h) = -((f t_right).im - h) by ring, abs_neg]
          exact ht_right_mem.2.2)
      (fun t ht ↦ by
        simp only [Function.comp_apply, Complex.conj_im]
        rw [show -((f t).im) - (-h) = -((f t).im - h) by ring, abs_neg]; exact hIoo_gt_b t ht)
      hmid_neg

/-- **Lemma 3.3** (`\label{convexlemma}`): Let $K_n, K \subseteq \mathbb{C}$ be nonempty compact
connected sets with $d_H(K_n, K) \to 0$, and let $v_n \neq 0$ satisfy $v_n \to 0$,
$v_n / |v_n| \to u$, and $K_n \cap (K_n + v_n) = \emptyset$. Then every line parallel to $u$
intersects $K$ in an order-connected set (an interval, a point, or empty). -/
theorem ordConnected_line_inter_of_tendsto_hausdorffDist {K_seq : ℕ → Set ℂ} {K : Set ℂ}
    (hK_seq_ne : ∀ n, (K_seq n).Nonempty) (hK_seq_comp : ∀ n, IsCompact (K_seq n))
    (hK_seq_conn : ∀ n, IsConnected (K_seq n))
    (hK_ne : K.Nonempty) (hKc : IsCompact K) (_hKconn : IsConnected K)
    (htend_H : Filter.Tendsto (fun n ↦ Metric.hausdorffDist (K_seq n) K) Filter.atTop (𝓝 0))
    {v : ℕ → ℂ} {u : ℂ} (hv_ne : ∀ n, v n ≠ 0)
    (hv_tend : Filter.Tendsto v Filter.atTop (𝓝 0))
    (hu_tend : Filter.Tendsto (fun n ↦ v n / (‖v n‖ : ℂ)) Filter.atTop (𝓝 u))
    (hdisj : ∀ n, Disjoint (K_seq n) ((· + v n) '' K_seq n)) (z₀ : ℂ) :
    Set.OrdConnected {t : ℝ | z₀ + (t : ℂ) * u ∈ K} := by
  let u_seq : ℕ → ℂ := fun n ↦ v n / (‖v n‖ : ℂ)
  have hu_seq_norm : ∀ n, ‖u_seq n‖ = 1 := fun n ↦ by
    dsimp [u_seq]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr (hv_ne n)), div_self (norm_ne_zero_iff.mpr (hv_ne n))]
  have hu_norm : ‖u‖ = 1 := tendsto_nhds_unique (tendsto_norm.comp hu_tend)
    (tendsto_const_nhds.congr fun n ↦ (hu_seq_norm n).symm)
  have hu_mul_conj : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
  have hu_seq_mul_conj : ∀ n, starRingEnd ℂ (u_seq n) * u_seq n = 1 := fun n ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_seq_norm n]; norm_num
  let s_seq : ℕ → ℝ := fun n ↦ ‖v n‖
  have hs_pos : ∀ n, 0 < s_seq n := fun n ↦ norm_pos_iff.mpr (hv_ne n)
  have hs_tend : Filter.Tendsto s_seq Filter.atTop (𝓝 0) :=
    (tendsto_norm.comp hv_tend).trans (by simp)
  have hu_seq_v : ∀ n, starRingEnd ℂ (u_seq n) * v n = (s_seq n : ℂ) := fun n ↦ by
    have hvn : v n = u_seq n * (s_seq n : ℂ) := by
      dsimp [u_seq, s_seq]
      rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv_ne n)))]
    rw [hvn, ← mul_assoc, hu_seq_mul_conj n, one_mul]
  let E_seq : ℕ → Set ℂ := fun n ↦ (starRingEnd ℂ (u_seq n) * ·) '' K_seq n
  let E : Set ℂ := (starRingEnd ℂ u * ·) '' K
  have hE_ne : E.Nonempty := hK_ne.image _
  have hEc : IsCompact E := hKc.image (continuous_const.mul continuous_id)
  have hE_seq_ne : ∀ n, (E_seq n).Nonempty := fun n ↦ (hK_seq_ne n).image _
  have hE_seq_comp : ∀ n, IsCompact (E_seq n) := fun n ↦
    (hK_seq_comp n).image (continuous_const.mul continuous_id)
  have hE_seq_conn : ∀ n, IsConnected (E_seq n) := fun n ↦
    (hK_seq_conn n).image _ (continuous_const.mul continuous_id).continuousOn
  have hE_disj : ∀ n, Disjoint (E_seq n) ((· + (s_seq n : ℂ)) '' E_seq n) := by
    intro n; rw [Set.disjoint_left]; rintro _ ⟨x, hxK, rfl⟩ ⟨_, ⟨y, hyK, rfl⟩, heq⟩
    have hxy : x = y + v n := by
      have hmul := congrArg (u_seq n * ·) heq
      simp only [mul_add] at hmul
      rw [← mul_assoc, mul_comm (u_seq n) (starRingEnd ℂ (u_seq n)), hu_seq_mul_conj n, one_mul,
        ← mul_assoc, mul_comm (u_seq n) (starRingEnd ℂ (u_seq n)), hu_seq_mul_conj n, one_mul,
        ← hu_seq_v n, ← mul_assoc, mul_comm (u_seq n) (starRingEnd ℂ (u_seq n)),
        hu_seq_mul_conj n, one_mul] at hmul
      exact hmul.symm
    exact Set.disjoint_left.mp (hdisj n) hxK ⟨y, hyK, hxy.symm⟩
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
  let R₀ : ℝ := max R 0
  have hR₀ : ∀ z ∈ K, ‖z‖ ≤ R₀ := fun z hz ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz : ‖z‖ ≤ R).trans
      (le_max_left R 0)
  have htend_HE : Filter.Tendsto (fun n ↦ Metric.hausdorffDist (E_seq n) E) Filter.atTop (𝓝 0) := by
    have hbound : ∀ n, Metric.hausdorffDist (E_seq n) E ≤
        Metric.hausdorffDist (K_seq n) K + ‖u_seq n - u‖ * R₀ := fun n ↦ by
      let F_n : Set ℂ := (starRingEnd ℂ (u_seq n) * ·) '' K
      have hFn_ne : F_n.Nonempty := hK_ne.image _
      have hFn_comp : IsCompact F_n := hKc.image (continuous_const.mul continuous_id)
      have hne_top1 := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hK_seq_ne n) hK_ne
        (hK_seq_comp n).isBounded hKc.isBounded
      have h1 : Metric.hausdorffDist (E_seq n) F_n ≤ Metric.hausdorffDist (K_seq n) K := by
        refine Metric.hausdorffDist_le_of_mem_dist Metric.hausdorffDist_nonneg ?_ ?_
        · rintro _ ⟨x, hxK, rfl⟩
          obtain ⟨y, hyK, hxy⟩ := hKc.exists_infDist_eq_dist hK_ne x
          refine ⟨starRingEnd ℂ (u_seq n) * y, ⟨y, hyK, rfl⟩, ?_⟩
          rw [Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_conj, hu_seq_norm n, one_mul,
            ← Complex.dist_eq, ← hxy]
          exact Metric.infDist_le_hausdorffDist_of_mem hxK hne_top1
        · rintro _ ⟨y, hyK, rfl⟩
          obtain ⟨x, hxK, hxy⟩ := (hK_seq_comp n).exists_infDist_eq_dist (hK_seq_ne n) y
          refine ⟨starRingEnd ℂ (u_seq n) * x, ⟨x, hxK, rfl⟩, ?_⟩
          rw [Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_conj, hu_seq_norm n, one_mul,
            ← Complex.dist_eq, ← hxy, Metric.hausdorffDist_comm]
          exact Metric.infDist_le_hausdorffDist_of_mem hyK (by rwa [Metric.hausdorffEDist_comm])
      have h2 : Metric.hausdorffDist F_n E ≤ ‖u_seq n - u‖ * R₀ := by
        refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
        · rintro _ ⟨z, hzK, rfl⟩
          refine ⟨starRingEnd ℂ u * z, ⟨z, hzK, rfl⟩, ?_⟩
          rw [Complex.dist_eq, ← sub_mul, ← map_sub, norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left (hR₀ z hzK) (norm_nonneg _)
        · rintro _ ⟨z, hzK, rfl⟩
          refine ⟨starRingEnd ℂ (u_seq n) * z, ⟨z, hzK, rfl⟩, ?_⟩
          rw [Complex.dist_eq, ← sub_mul, ← map_sub, norm_mul, Complex.norm_conj, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (hR₀ z hzK) (norm_nonneg _)
      exact (Metric.hausdorffDist_triangle
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hE_seq_ne n) hFn_ne
          (hE_seq_comp n).isBounded hFn_comp.isBounded)).trans (add_le_add h1 h2)
    have hlim : Filter.Tendsto
        (fun n ↦ Metric.hausdorffDist (K_seq n) K + ‖u_seq n - u‖ * R₀) Filter.atTop (𝓝 0) := by
      simpa using htend_H.add ((tendsto_iff_norm_sub_tendsto_zero.mp hu_tend).mul_const R₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg)
      (Filter.Eventually.of_forall hbound)
  rw [Set.ordConnected_iff]
  intro t₁ ht₁ t₂ ht₂ ht₁₂ t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht1_lt; · exact ht₁
  rcases eq_or_lt_of_le ht.2 with rfl | ht2_lt; · exact ht₂
  by_contra hnotK
  let w₀ : ℂ := starRingEnd ℂ u * z₀; let h : ℝ := w₀.im
  have hrot : ∀ τ : ℝ, starRingEnd ℂ u * (z₀ + (τ : ℂ) * u) =
      ((w₀.re + τ : ℝ) : ℂ) + (h : ℂ) * Complex.I := fun τ ↦ by
    have h1 : starRingEnd ℂ u * (z₀ + (τ : ℂ) * u) = w₀ + (τ : ℂ) := by
      dsimp [w₀]; rw [mul_add, ← mul_assoc, mul_comm (starRingEnd ℂ u) (τ : ℂ), mul_assoc,
        hu_mul_conj, mul_one]
    rw [h1]; apply Complex.ext <;> simp [h]
  let p₁ : ℂ := ((w₀.re + t₁ : ℝ) : ℂ) + (h : ℂ) * Complex.I
  let p₂ : ℂ := ((w₀.re + t₂ : ℝ) : ℂ) + (h : ℂ) * Complex.I
  let p : ℂ := ((w₀.re + t : ℝ) : ℂ) + (h : ℂ) * Complex.I
  have hp₁_E : p₁ ∈ E := ⟨z₀ + (t₁ : ℂ) * u, ht₁, hrot t₁⟩
  have hp₂_E : p₂ ∈ E := ⟨z₀ + (t₂ : ℂ) * u, ht₂, hrot t₂⟩
  have hp_not_E : p ∉ E := by
    rintro ⟨z, hzK, heq⟩
    have hmul := congrArg (u * ·) (heq.trans (hrot t).symm)
    simp only [← mul_assoc, mul_comm u (starRingEnd ℂ u), hu_mul_conj, one_mul] at hmul
    exact hnotK (show z₀ + (t : ℂ) * u ∈ K by rw [← hmul]; exact hzK)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hEc.isClosed.isOpen_compl p hp_not_E
  let a : ℝ := min (r / 4) (min ((t - t₁) / 2) ((t₂ - t) / 2))
  let b : ℝ := r / 4
  have ha_pos : 0 < a := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hb_pos : 0 < b := by dsimp [b]; linarith
  let c : ℝ := w₀.re + t
  let Q : Set ℂ := {z : ℂ | |z.re - c| ≤ a ∧ |z.im - h| ≤ b}
  have hQ_sub : Q ⊆ Metric.ball p r := fun z hz ↦ by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hre : |(z - p).re| ≤ r / 4 := by
      have := hz.1.trans (min_le_left _ _); simpa [p, c] using this
    have him : |(z - p).im| ≤ r / 4 := by simpa [p, b] using hz.2
    calc ‖z - p‖ ≤ |(z - p).re| + |(z - p).im| := Complex.norm_le_abs_re_add_abs_im (z - p)
      _ ≤ r / 4 + r / 4 := add_le_add hre him
      _ < r := by linarith
  have hQ_disj_E : Disjoint Q E :=
    Set.disjoint_left.mpr fun z hzQ hzE ↦ hr_ball (hQ_sub hzQ) hzE
  have hQ_comp : IsCompact Q := Metric.isCompact_of_isClosed_isBounded
    (isClosed_rect_ds c h a b) ((Metric.isBounded_ball (x := p) (r := r)).subset hQ_sub)
  obtain ⟨ρ, hρ_pos, hth⟩ := hQ_disj_E.exists_thickenings hQ_comp hEc.isClosed
  obtain ⟨n, hsn_lt, hHn_lt⟩ := (Filter.eventually_and.mpr
    ⟨hs_tend.eventually (gt_mem_nhds (by linarith : 0 < 2 * a)),
     htend_HE.eventually (gt_mem_nhds (lt_min hρ_pos (lt_min ha_pos hb_pos)))⟩).exists
  have hne_topE := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hE_seq_ne n) hE_ne
    (hE_seq_comp n).isBounded hEc.isBounded
  have hQ_disj_En : Disjoint Q (E_seq n) := by
    refine hth.mono (Metric.self_subset_thickening hρ_pos Q) fun z hzEn ↦ ?_
    obtain ⟨y, hyE, hzy⟩ := hEc.exists_infDist_eq_dist hE_ne z
    exact Metric.mem_thickening_iff.mpr ⟨y, hyE, by
      rw [← hzy]; exact (Metric.infDist_le_hausdorffDist_of_mem hzEn hne_topE).trans_lt
        (hHn_lt.trans_le (min_le_left _ _))⟩
  have hnear_coord : ∀ q ∈ E, ∃ w ∈ E_seq n, |w.re - q.re| < a ∧ |w.im - q.im| < b := by
    intro q hqE
    obtain ⟨w, hwEn, hqw⟩ := (hE_seq_comp n).exists_infDist_eq_dist (hE_seq_ne n) q
    have hdist : ‖w - q‖ < min a b := by
      have hle :=
        Metric.infDist_le_hausdorffDist_of_mem hqE (by rwa [Metric.hausdorffEDist_comm])
      rw [Metric.hausdorffDist_comm] at hle
      rw [norm_sub_rev, ← Complex.dist_eq, ← hqw]
      exact hle.trans_lt (hHn_lt.trans_le (min_le_right _ _))
    exact ⟨w, hwEn, (Complex.abs_re_le_norm (w - q)).trans_lt (hdist.trans_le (min_le_left _ _)),
      (Complex.abs_im_le_norm (w - q)).trans_lt (hdist.trans_le (min_le_right _ _))⟩
  obtain ⟨w₁, hw₁_En, hw₁_c⟩ := hnear_coord p₁ hp₁_E
  obtain ⟨w₂, hw₂_En, hw₂_c⟩ := hnear_coord p₂ hp₂_E
  simp only [p₁, p₂, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    zero_add] at hw₁_c hw₂_c
  have ha_t1 : 2 * a ≤ t - t₁ := by
    have := (min_le_right (r / 4) _).trans (min_le_left ((t - t₁) / 2) ((t₂ - t) / 2))
    dsimp [a] at this ⊢; linarith
  have ha_t2 : 2 * a ≤ t₂ - t := by
    have := (min_le_right (r / 4) _).trans (min_le_right ((t - t₁) / 2) ((t₂ - t) / 2))
    dsimp [a] at this ⊢; linarith
  exact not_mem_both_of_disjoint_rect (hE_seq_comp n) (hE_seq_conn n)
    (hs_pos n) hsn_lt hb_pos (hE_disj n) hQ_disj_En hw₁_En hw₂_En
    (by linarith [(abs_lt.mp hw₁_c.1).2]) hw₁_c.2
    (by linarith [(abs_lt.mp hw₂_c.1).1]) hw₂_c.2

end GeometricSeparation

section AttractorInteriorAndDifferenceSet

open Complex Metric Set
open scoped Real Topology

private lemma not_same_strict_sign_even_pow_mul {lam w₀ : ℂ} (hlam_im : lam.im ≠ 0)
    (hw₀ : w₀ ≠ 0) :
    ¬ ((∀ n : ℕ, 0 < (lam ^ (2 * n) * w₀).im) ∨ (∀ n : ℕ, (lam ^ (2 * n) * w₀).im < 0)) := by
  have hlam_ne : lam ≠ 0 := fun h ↦ hlam_im (by simp [h])
  have hunit : ∀ {z : ℂ}, z ≠ 0 → ‖z / (‖z‖ : ℂ)‖ = 1 := fun {z} hz ↦ by
    have hp := norm_pos_iff.mpr hz
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_self hp.ne']
  let u : ℂ := lam / (‖lam‖ : ℂ); let ζ : ℂ := u ^ 2
  have hζ_norm : ‖ζ‖ = 1 := by dsimp [ζ, u]; rw [norm_pow, hunit hlam_ne, one_pow]
  have hζ_ne_one : ζ ≠ 1 := by
    intro hζ1
    have hmul0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hlam_ne).ne'
    rcases mul_eq_zero.mp (show (u - 1) * (u + 1) = 0 by linear_combination hζ1) with h1 | hm1
    · have h := congrArg (· * (‖lam‖ : ℂ)) (sub_eq_zero.mp h1)
      dsimp [u] at h; rw [div_mul_cancel₀ _ hmul0, one_mul] at h; exact hlam_im (by rw [h]; simp)
    · have h := congrArg (· * (‖lam‖ : ℂ)) (eq_neg_of_add_eq_zero_left hm1)
      dsimp [u] at h; rw [div_mul_cancel₀ _ hmul0, neg_one_mul] at h
      exact hlam_im (by rw [h]; simp)
  let w : ℕ → ℂ := fun n ↦ ζ ^ n * (w₀ / (‖w₀‖ : ℂ))
  have hw_norm : ∀ n, ‖w n‖ = 1 := fun n ↦ by
    dsimp [w]; rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul, hunit hw₀]
  have hw_rel : ∀ n : ℕ, lam ^ (2 * n) * w₀ = ((‖lam‖ ^ (2 * n) * ‖w₀‖ : ℝ) : ℂ) * w n := fun n ↦ by
    have hlam_eq : lam = (‖lam‖ : ℂ) * u :=
      (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hlam_ne).ne')).symm
    have hw₀_eq : w₀ = (‖w₀‖ : ℂ) * (w₀ / (‖w₀‖ : ℂ)) :=
      (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw₀).ne')).symm
    calc lam ^ (2 * n) * w₀ = ((‖lam‖ : ℂ) * u) ^ (2 * n) * ((‖w₀‖ : ℂ) * (w₀ / (‖w₀‖ : ℂ))) := by
          rw [← hlam_eq, ← hw₀_eq]
      _ = ((‖lam‖ ^ (2 * n) * ‖w₀‖ : ℝ) : ℂ) * w n := by
          dsimp [w, ζ]; push_cast; rw [mul_pow, pow_mul]; ring
  rintro hsign
  have hsame : (∀ n : ℕ, 0 < (w n).im) ∨ (∀ n : ℕ, (w n).im < 0) := by
    rcases hsign with hpos | hneg
    · refine Or.inl fun n ↦ ?_
      have h1 := hpos n; rw [hw_rel n] at h1
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h1
      exact pos_of_mul_pos_right h1 (by positivity)
    · refine Or.inr fun n ↦ ?_
      have h1 := hneg n; rw [hw_rel n] at h1
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h1
      exact neg_of_mul_neg_right h1 (by positivity)
  have hsum_bound : ∀ N : ℕ, ∑ n ∈ Finset.range N, |(w n).im| ≤ 2 / ‖1 - ζ‖ := fun N ↦ by
    have habs_sum : ∑ n ∈ Finset.range N, |(w n).im| = |(∑ n ∈ Finset.range N, w n).im| := by
      rw [Complex.im_sum]
      rcases hsame with hpos | hneg
      · rw [abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ (hpos n).le)]
        exact Finset.sum_congr rfl fun n _ ↦ abs_of_pos (hpos n)
      · rw [abs_of_nonpos (Finset.sum_nonpos fun n _ ↦ (hneg n).le), ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ abs_of_neg (hneg n)
    have hgeom : ∑ n ∈ Finset.range N, w n = ((1 - ζ ^ N) / (1 - ζ)) * (w₀ / (‖w₀‖ : ℂ)) := by
      dsimp [w]; rw [← Finset.sum_mul, geom_sum_eq hζ_ne_one]
      congr 1; field_simp [sub_ne_zero.mpr hζ_ne_one, sub_ne_zero.mpr hζ_ne_one.symm]; ring
    rw [habs_sum, hgeom]
    calc |(((1 - ζ ^ N) / (1 - ζ)) * (w₀ / (‖w₀‖ : ℂ))).im|
        ≤ ‖((1 - ζ ^ N) / (1 - ζ)) * (w₀ / (‖w₀‖ : ℂ))‖ := Complex.abs_im_le_norm _
      _ = ‖1 - ζ ^ N‖ / ‖1 - ζ‖ := by rw [norm_mul, norm_div, hunit hw₀, mul_one]
      _ ≤ (‖(1 : ℂ)‖ + ‖ζ ^ N‖) / ‖1 - ζ‖ := by gcongr; exact norm_sub_le 1 (ζ ^ N)
      _ = 2 / ‖1 - ζ‖ := by rw [norm_one, norm_pow, hζ_norm, one_pow]; norm_num
  by_cases hζ_im : ζ.im = 0
  · have hζ_re_sq : ζ.re ^ 2 = 1 := by
      have h1 := Complex.normSq_apply ζ
      rw [Complex.normSq_eq_norm_sq, hζ_norm, hζ_im] at h1; linarith
    have hζ_neg_one : ζ = -1 := by
      rcases sq_eq_one_iff.mp hζ_re_sq with h1 | hm1
      · exact absurd (Complex.ext h1 hζ_im) hζ_ne_one
      · exact Complex.ext (by simpa using hm1) (by simpa using hζ_im)
    have hw1 : (w 1).im = -(w 0).im := by simp [w, hζ_neg_one]
    rcases hsame with hpos | hneg
    · linarith [hpos 0, hpos 1]
    · linarith [hneg 0, hneg 1]
  · have hζ_im_pos : 0 < |ζ.im| := abs_pos.mpr hζ_im
    let ε : ℝ := min (|ζ.im| / 4) (1 / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hpair : ∀ k : ℕ, ε ≤ |(w (2 * k)).im| + |(w (2 * k + 1)).im| := by
      intro k; by_cases hk0 : ε ≤ |(w (2 * k)).im|
      · linarith [abs_nonneg (w (2 * k + 1)).im]
      · push Not at hk0
        have hre_sq : 3 / 4 ≤ (w (2 * k)).re ^ 2 := by
          have h1 := Complex.normSq_apply (w (2 * k))
          rw [Complex.normSq_eq_norm_sq, hw_norm (2 * k)] at h1
          have him_sq : (w (2 * k)).im ^ 2 ≤ 1 / 4 := by
            have hle : |(w (2 * k)).im| ≤ 1 / 2 := hk0.le.trans (min_le_right _ _)
            nlinarith [sq_abs (w (2 * k)).im, abs_nonneg (w (2 * k)).im]
          nlinarith
        have hre_ge : 1 / 2 ≤ |(w (2 * k)).re| := by
          nlinarith [sq_abs (w (2 * k)).re, abs_nonneg (w (2 * k)).re]
        have hstep_eq : (w (2 * k + 1)).im = ζ.re * (w (2 * k)).im + ζ.im * (w (2 * k)).re := by
          rw [show w (2 * k + 1) = ζ * w (2 * k) by dsimp [w]; rw [pow_succ']; ring, Complex.mul_im]
        have hterm1 : |ζ.re * (w (2 * k)).im| ≤ |(w (2 * k)).im| := by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
            (by simpa [hζ_norm] using Complex.abs_re_le_norm ζ)
        have hterm2 : |ζ.im| / 2 ≤ |ζ.im * (w (2 * k)).re| := by
          rw [abs_mul]; nlinarith [hre_ge, hζ_im_pos]
        have htri : |ζ.im * (w (2 * k)).re| ≤ |(w (2 * k + 1)).im| + |ζ.re * (w (2 * k)).im| := by
          rw [show ζ.im * (w (2 * k)).re = (w (2 * k + 1)).im - ζ.re * (w (2 * k)).im by linarith]
          exact abs_sub _ _
        have hε1 : |(w (2 * k)).im| ≤ |ζ.im| / 4 := hk0.le.trans (min_le_left _ _)
        have hε2 : ε ≤ |ζ.im| / 4 := min_le_left _ _
        linarith [abs_nonneg (w (2 * k)).im]
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 / ‖1 - ζ‖) / ε)
    have hK_mul : 2 / ‖1 - ζ‖ < (K : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hK
    have hsplit : ∀ M₀ : ℕ, ∑ n ∈ Finset.range (2 * M₀), |(w n).im| =
        ∑ k ∈ Finset.range M₀, (|(w (2 * k)).im| + |(w (2 * k + 1)).im|) := fun M₀ ↦ by
      induction M₀ with
      | zero => simp
      | succ m ih =>
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    have hsum_ge : (K : ℝ) * ε ≤ ∑ n ∈ Finset.range (2 * K), |(w n).im| := by
      rw [hsplit K]; calc (K : ℝ) * ε = ∑ _ ∈ Finset.range K, ε := by simp
        _ ≤ ∑ k ∈ Finset.range K, (|(w (2 * k)).im| + |(w (2 * k + 1)).im|) :=
          Finset.sum_le_sum fun k _ ↦ hpair k
    linarith [hsum_bound (2 * K)]

private lemma not_collinear_affine_orbit {lam u₀ : ℂ} (hlam_im : lam.im ≠ 0) (hu₀ : u₀ ≠ 0)
    (c : ℂ) (m : ℕ) :
    let u₁ : ℂ := starRingEnd ℂ u₀
    let u₂ : ℂ := starRingEnd ℂ u₀ * lam
    (∀ d : ℝ, ¬ ((c + lam ^ m * 0).im = d ∧ (c + lam ^ m * u₁).im = d ∧
      (c + lam ^ m * u₂).im = d)) ∧
    (∀ k d : ℝ, ¬ ((c + lam ^ m * 0).re = k * (c + lam ^ m * 0).im + d ∧
      (c + lam ^ m * u₁).re = k * (c + lam ^ m * u₁).im + d ∧
      (c + lam ^ m * u₂).re = k * (c + lam ^ m * u₂).im + d)) := by
  intro u₁ u₂
  have hlam_ne : lam ≠ 0 := fun h ↦ hlam_im (by simp [h])
  have hu₁_ne : u₁ ≠ 0 := star_ne_zero.mpr hu₀
  let δ : ℂ := lam ^ m * u₁
  have hδ_ne : δ ≠ 0 := mul_ne_zero (pow_ne_zero m hlam_ne) hu₁_ne
  have hu₂_eq : lam ^ m * u₂ = lam * δ := by dsimp [δ, u₂]; ring
  refine ⟨fun d ⟨h0, h1, h2⟩ ↦ ?_, fun k d ⟨h0, h1, h2⟩ ↦ ?_⟩
  · simp only [mul_zero, add_zero] at h0
    have hδ_im : δ.im = 0 := by simp only [Complex.add_im] at h1; linarith
    have hlamδ_im : (lam * δ).im = 0 := by rw [hu₂_eq, Complex.add_im] at h2; linarith
    rw [Complex.mul_im, hδ_im, mul_zero, zero_add] at hlamδ_im
    rcases mul_eq_zero.mp hlamδ_im with him0 | hre0
    · exact hlam_im him0
    · exact hδ_ne (Complex.ext hre0 hδ_im)
  · simp only [mul_zero, add_zero] at h0
    rw [Complex.add_re, Complex.add_im] at h1
    rw [hu₂_eq, Complex.add_re, Complex.add_im] at h2
    have hδ_rel : δ.re = k * δ.im := by linarith
    have hlamδ_rel : (lam * δ).re = k * (lam * δ).im := by linarith
    rw [Complex.mul_re (z := lam) (w := δ), Complex.mul_im (z := lam) (w := δ)] at hlamδ_rel
    have hfac : lam.im * (1 + k ^ 2) * δ.im = 0 := by
      linear_combination -hlamδ_rel + (lam.re - k * lam.im) * hδ_rel
    rcases mul_eq_zero.mp hfac with h12 | hδ_im0
    · rcases mul_eq_zero.mp h12 with him0 | hk0
      · exact hlam_im him0
      · nlinarith [sq_nonneg k]
    · have hδ_re0 : δ.re = 0 := by rw [hδ_rel, hδ_im0, mul_zero]
      exact hδ_ne (Complex.ext hδ_re0 hδ_im0)

private lemma partial_sum_add_pow_mul_mem_attractorSet {M : ℕ} {lam : ℂ} (hlam : ‖lam‖ < 1)
    {b : ℕ → ℤ} (hb : ∀ j, b j ∈ digitT M) {z : ℂ} (hz : z ∈ attractorSet M lam) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), (b j : ℂ) * lam ^ j) + lam ^ (n + 1) * z ∈
      attractorSet M lam := by
  have hstep1 : ∀ {d : ℤ} {w : ℂ}, d ∈ digitT M → w ∈ attractorSet M lam →
      (d : ℂ) + lam * w ∈ attractorSet M lam := by
    intro d w hd hw
    have hd0 := mem_digitT_iff.mp hd
    let s : Fin (M + 1) := ⟨d.toNat, Nat.lt_succ_of_le (by omega)⟩
    have hs_eq : ((s : ℕ) : ℂ) = (d : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hd0.1
    rw [← attractorSet_eq_iUnion hlam]
    exact Set.mem_iUnion.mpr ⟨s, w, hw, by simp only [ifsMap_apply, hs_eq]; ring⟩
  intro n; induction n generalizing b with
  | zero => simpa using hstep1 (hb 0) hz
  | succ n ih =>
      have hsplit : (∑ j ∈ Finset.range (n + 2), (b j : ℂ) * lam ^ j) + lam ^ (n + 2) * z =
          (b 0 : ℂ) + lam * ((∑ j ∈ Finset.range (n + 1), (b (j + 1) : ℂ) * lam ^ j) +
            lam ^ (n + 1) * z) := by
        rw [Finset.sum_range_succ', pow_zero, mul_one, mul_add, Finset.mul_sum]
        have hsum : ∑ j ∈ Finset.range (n + 1), (b (j + 1) : ℂ) * lam ^ (j + 1) =
            ∑ j ∈ Finset.range (n + 1), lam * ((b (j + 1) : ℂ) * lam ^ j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
        rw [hsum, show lam ^ (n + 2) * z = lam * (lam ^ (n + 1) * z) by rw [pow_succ']; ring]
        ring
      rw [hsplit]
      exact hstep1 (hb 0) (ih fun j ↦ hb (j + 1))

/-- **Lemma 3.4** (`\label{intlemma}`): Let $M \ge 1$, $\lambda \in \mathbb{D} \setminus
\mathbb{R}$, and suppose $A_{\lambda, M}$ is connected and there exists $u \neq 0$ such that
every line parallel to $u$ meets $A_{\lambda, M}$ in a connected set. Then
$\mathrm{int}\, A_{\lambda, M} \neq \emptyset$. -/
theorem nonempty_interior_attractorSet_of_line_connected {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam : lam ∈ Metric.ball (0 : ℂ) 1) (hlam_im : lam.im ≠ 0)
    (hconn : IsConnected (attractorSet M lam))
    (hline : ∃ u : ℂ, u ≠ 0 ∧
      ∀ z₀ : ℂ, IsPreconnected {t : ℝ | z₀ + (t : ℂ) * u ∈ attractorSet M lam}) :
    (interior (attractorSet M lam)).Nonempty := by
  have hlam1 : ‖lam‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hlam
  have hA_comp : IsCompact (attractorSet M lam) := isCompact_attractorSet hlam1
  obtain ⟨u, hu_ne, hu_line⟩ := hline
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let u₀ : ℂ := u / (‖u‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_norm_pos,
      div_self hu_norm_pos.ne']
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  have hu₀_conj1 : starRingEnd ℂ u₀ * u₀ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu₀_norm]; norm_num
  have hu₀_conj2 : u₀ * starRingEnd ℂ u₀ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu₀_norm]; norm_num
  let E : Set ℂ := (starRingEnd ℂ u₀ * ·) '' attractorSet M lam
  have hE_comp : IsCompact E := hA_comp.image (continuous_const.mul continuous_id)
  have hE_conn : IsConnected E := hconn.image _ (continuous_const.mul continuous_id).continuousOn
  have hmem_E_iff : ∀ w : ℂ, w ∈ E ↔ u₀ * w ∈ attractorSet M lam := fun w ↦ by
    constructor
    · rintro ⟨z, hzA, rfl⟩; rw [← mul_assoc, hu₀_conj2, one_mul]; exact hzA
    · intro hw; refine ⟨u₀ * w, hw, ?_⟩; dsimp only; rw [← mul_assoc, hu₀_conj1, one_mul]
  have hE_horiz : ∀ y : ℝ, Set.OrdConnected {x : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ E} := by
    intro y
    have heq : {x : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ E} =
        (fun s : ℝ ↦ s * ‖u‖) ''
          {s : ℝ | (u₀ * ((y : ℂ) * Complex.I)) + (s : ℂ) * u ∈ attractorSet M lam} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, hmem_E_iff]
      constructor
      · intro hx
        refine ⟨x / ‖u‖, ?_, div_mul_cancel₀ x hu_norm_pos.ne'⟩
        have hxu : ((x / ‖u‖ : ℝ) : ℂ) * u = (x : ℂ) * u₀ := by dsimp [u₀]; push_cast; ring
        rw [hxu]; convert hx using 1; ring
      · rintro ⟨s, hs, rfl⟩
        have hsu : (s : ℂ) * u = ((s * ‖u‖ : ℝ) : ℂ) * u₀ := by
          dsimp [u₀]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hu_norm_pos.ne']
        rw [hsu] at hs; convert hs using 1; ring
    rw [heq]
    exact ((hu_line (u₀ * ((y : ℂ) * Complex.I))).image _ (by fun_prop)).ordConnected
  have hE_mul_lam : ∀ w ∈ E, lam * w ∈ E := fun w hw ↦ by
    rw [hmem_E_iff] at hw ⊢
    have h0 := partial_sum_add_pow_mul_mem_attractorSet hlam1 (fun _ ↦ zero_mem_digitT M) hw 0
    convert h0 using 1
    simp only [Finset.range_one, Finset.sum_singleton, Int.cast_zero, zero_mul, pow_one, zero_add]
    ring
  have hE_zero : (0 : ℂ) ∈ E := ⟨0, zero_mem_attractorSet M lam, mul_zero _⟩
  have hE_u1 : starRingEnd ℂ u₀ ∈ E := ⟨1, one_mem_attractorSet hM lam, mul_one _⟩
  have hE_ulam : starRingEnd ℂ u₀ * lam ∈ E := ⟨lam, lam_mem_attractorSet hM lam, rfl⟩
  have hE_block : ∀ {b : ℕ → ℤ}, (∀ j, b j ∈ digitT M) → ∀ n : ℕ, ∀ w ∈ E,
      starRingEnd ℂ u₀ * (∑ j ∈ Finset.range (n + 1), (b j : ℂ) * lam ^ j) +
        lam ^ (n + 1) * w ∈ E := by
    intro b hb n w hw
    rw [hmem_E_iff] at hw ⊢
    have hmem := partial_sum_add_pow_mul_mem_attractorSet hlam1 hb hw n
    convert hmem using 1
    rw [mul_add, ← mul_assoc, hu₀_conj2, one_mul]; ring
  let homeoE : ℂ ≃ₜ ℂ :=
    { toFun := fun z ↦ starRingEnd ℂ u₀ * z
      invFun := fun w ↦ u₀ * w
      left_inv := fun z ↦ by dsimp only; rw [← mul_assoc, hu₀_conj2, one_mul]
      right_inv := fun w ↦ by dsimp only; rw [← mul_assoc, hu₀_conj1, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hint_iff : (interior (attractorSet M lam)).Nonempty ↔ (interior E).Nonempty := by
    change (interior (attractorSet M lam)).Nonempty ↔
      (interior (homeoE '' attractorSet M lam)).Nonempty
    rw [← homeoE.image_interior]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨x, hx, rfl⟩⟩, fun ⟨_, ⟨x, hx, _⟩⟩ ↦ ⟨x, hx⟩⟩
  rw [hint_iff]
  by_cases htwo : ∃ y₀ a b : ℝ, a < b ∧
      (a : ℂ) + (y₀ : ℂ) * Complex.I ∈ E ∧ (b : ℂ) + (y₀ : ℂ) * Complex.I ∈ E
  · rcases htwo with ⟨y₀, a, b, hab, haE, hbE⟩
    have hseg_I : ∀ x ∈ Set.Icc a b, (x : ℂ) + (y₀ : ℂ) * Complex.I ∈ E := fun x hx ↦
      (hE_horiz y₀).out haE hbE hx
    let t_of_x : ℝ → ℝ := fun x ↦ lam.im * x + lam.re * y₀
    let x_of_t : ℝ → ℝ := fun t ↦ (t - lam.re * y₀) / lam.im
    let j : ℝ → ℝ := fun t ↦ lam.re * x_of_t t - lam.im * y₀
    have hlam_seg : ∀ x : ℝ, lam * ((x : ℂ) + (y₀ : ℂ) * Complex.I) =
        (j (t_of_x x) : ℂ) + (t_of_x x : ℂ) * Complex.I := fun x ↦ by
      have hxt : x_of_t (t_of_x x) = x := by dsimp [x_of_t, t_of_x]; field_simp [hlam_im]; ring
      apply Complex.ext
      · simp [j, t_of_x, hxt]
      · simp [t_of_x]; ring
    let α : ℝ := min (t_of_x a) (t_of_x b)
    let β : ℝ := max (t_of_x a) (t_of_x b)
    have hαβ : α < β := by
      rcases lt_or_gt_of_ne hlam_im with hneg | hpos
      · have : t_of_x b < t_of_x a := by dsimp [t_of_x]; nlinarith
        exact lt_of_le_of_lt (min_le_right _ _) (this.trans_le (le_max_left _ _))
      · have : t_of_x a < t_of_x b := by dsimp [t_of_x]; nlinarith
        exact lt_of_le_of_lt (min_le_left _ _) (this.trans_le (le_max_right _ _))
    have hJ_mem : ∀ τ ∈ Set.Icc α β, (j τ : ℂ) + (τ : ℂ) * Complex.I ∈ E := by
      intro τ hτ
      have hx_mem : x_of_t τ ∈ Set.Icc a b := by
        rcases lt_or_gt_of_ne hlam_im with hneg | hpos
        · have h1 : t_of_x b ≤ τ :=
            (min_eq_right (by dsimp [t_of_x]; nlinarith)).symm.trans_le hτ.1
          have h2 : τ ≤ t_of_x a := hτ.2.trans_eq (max_eq_left (by dsimp [t_of_x]; nlinarith))
          dsimp [x_of_t, t_of_x] at h1 h2 ⊢
          exact ⟨(le_div_iff_of_neg hneg).mpr (by linarith),
            (div_le_iff_of_neg hneg).mpr (by linarith)⟩
        · have h1 : t_of_x a ≤ τ :=
            (min_eq_left (by dsimp [t_of_x]; nlinarith)).symm.trans_le hτ.1
          have h2 : τ ≤ t_of_x b := hτ.2.trans_eq (max_eq_right (by dsimp [t_of_x]; nlinarith))
          dsimp [x_of_t, t_of_x] at h1 h2 ⊢
          exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩
      have ht_eq : t_of_x (x_of_t τ) = τ := by dsimp [t_of_x, x_of_t]; field_simp [hlam_im]; ring
      rw [← ht_eq, ← hlam_seg]; exact hE_mul_lam _ (hseg_I _ hx_mem)
    let L : Set ℂ := {z : ℂ | z.re = j z.im}
    have hj_cont : Continuous j :=
      (continuous_const.mul ((continuous_id.sub continuous_const).div_const _)).sub
        continuous_const
    have hL_closed : IsClosed L :=
      isClosed_eq Complex.continuous_re (hj_cont.comp Complex.continuous_im)
    let τ₀ : ℝ := (α + β) / 2
    have hτ₀_Ioo : τ₀ ∈ Set.Ioo α β := ⟨by dsimp [τ₀]; linarith, by dsimp [τ₀]; linarith⟩
    let z₀ : ℂ := (j τ₀ : ℂ) + (τ₀ : ℂ) * Complex.I
    have hz₀_E : z₀ ∈ E := hJ_mem τ₀ ⟨hτ₀_Ioo.1.le, hτ₀_Ioo.2.le⟩
    obtain ⟨p, hp, hp_sum⟩ := mem_attractorSet_iff.mp ((hmem_E_iff z₀).mp hz₀_E)
    obtain ⟨R, hR⟩ := hE_comp.isBounded.subset_closedBall (0 : ℂ)
    let D : ℝ := max (2 * R) 1
    have hD_pos : 0 < D := by positivity
    have hD_diam : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ D := fun x hx y hy ↦ by
      have hx' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      have hy' : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
      exact (norm_sub_le x y).trans (by linarith [le_max_left (2 * R) 1])
    have hsplit_series : ∀ {c : ℕ → ℤ} (hc : ∀ k, c k ∈ digitT M) (d : ℕ),
        evalSeries c lam = (∑ k ∈ Finset.range d, (c k : ℂ) * lam ^ k) +
          lam ^ d * evalSeries (fun k ↦ c (k + d)) lam := by
      intro c hc d
      have hcs := summable_evalSeries (fun k ↦ norm_int_le_of_mem_digitT (hc k)) hlam1
      have hts := summable_evalSeries (fun k ↦ norm_int_le_of_mem_digitT (hc (k + d))) hlam1
      rw [evalSeries_def, evalSeries_def, ← hcs.sum_add_tsum_nat_add d]
      congr 1; rw [← hts.tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [add_comm k d, pow_add]; ring
    let C_set : ℕ → Set ℂ := fun n ↦
      (fun w ↦ starRingEnd ℂ u₀ * (∑ k ∈ Finset.range (n + 1), (p k : ℂ) * lam ^ k) +
        lam ^ (n + 1) * w) '' E
    have hz₀_C : ∀ n : ℕ, z₀ ∈ C_set n := fun n ↦ by
      refine ⟨starRingEnd ℂ u₀ * evalSeries (fun k ↦ p (k + (n + 1))) lam,
        ⟨_, ⟨_, fun k ↦ hp _, rfl⟩, rfl⟩, ?_⟩
      have hdecomp := hp_sum.symm.trans (hsplit_series hp (n + 1))
      calc _ = starRingEnd ℂ u₀ * ((∑ k ∈ Finset.range (n + 1), (p k : ℂ) * lam ^ k) +
              lam ^ (n + 1) * evalSeries (fun k ↦ p (k + (n + 1))) lam) := by ring
        _ = z₀ := by rw [← hdecomp, ← mul_assoc, hu₀_conj1, one_mul]
    have htend_N : Filter.Tendsto (fun n : ℕ ↦ ‖lam‖ ^ (n + 1) * D) Filter.atTop (𝓝 0) := by
      simpa [zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam) hlam1).comp
          (Filter.tendsto_add_atTop_nat 1)).mul_const D
    obtain ⟨N, hN⟩ := (htend_N.eventually (gt_mem_nhds (by linarith : 0 < (β - α) / 2))).exists
    have hex_z₁ : ∃ z₁ ∈ C_set N, z₁ ∉ L := by
      by_contra! hall
      let c_N : ℂ := starRingEnd ℂ u₀ * (∑ k ∈ Finset.range (N + 1), (p k : ℂ) * lam ^ k)
      have hL_eq : ∀ z : ℂ, z ∈ L →
          z.re = lam.re / lam.im * z.im + (-lam.re * (lam.re * y₀) / lam.im - lam.im * y₀) := by
        intro z hzL; dsimp [L, Set.mem_ofPred_eq, j, x_of_t] at hzL
        field_simp [hlam_im] at hzL ⊢; linarith
      exact (not_collinear_affine_orbit hlam_im hu₀_ne c_N (N + 1)).2
        (lam.re / lam.im) (-lam.re * (lam.re * y₀) / lam.im - lam.im * y₀)
        ⟨hL_eq _ (hall _ ⟨0, hE_zero, rfl⟩),
         hL_eq _ (hall _ ⟨starRingEnd ℂ u₀, hE_u1, rfl⟩),
         hL_eq _ (hall _ ⟨starRingEnd ℂ u₀ * lam, hE_ulam, rfl⟩)⟩
    obtain ⟨z₁, hz₁_CN, hz₁_not_L⟩ := hex_z₁
    rcases hz₁_CN with ⟨w₁, hw₁_E, rfl⟩
    obtain ⟨r, hr, hr_sum⟩ := mem_attractorSet_iff.mp ((hmem_E_iff w₁).mp hw₁_E)
    let q : ℕ → ℤ := fun k ↦ if k ≤ N then p k else r (k - (N + 1))
    have hq : ∀ k, q k ∈ digitT M := fun k ↦ by dsimp [q]; split_ifs <;> [exact hp k; exact hr _]
    have hsum_q : ∀ m : ℕ, N ≤ m → ∑ k ∈ Finset.range (m + 1), (q k : ℂ) * lam ^ k =
        (∑ k ∈ Finset.range (N + 1), (p k : ℂ) * lam ^ k) +
          lam ^ (N + 1) * ∑ k ∈ Finset.range (m - N), (r k : ℂ) * lam ^ k := by
      intro m hm
      rw [show m + 1 = (N + 1) + (m - N) by omega, Finset.sum_range_add, Finset.mul_sum]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k hk ↦ by simp [q, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)])
        (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hnot : ¬ (N + 1 + k ≤ N) := by omega
      simp only [q, hnot, ↓reduceIte, Nat.add_sub_cancel_left]; rw [pow_add]; ring
    let B_set : ℕ → Set ℂ := fun m ↦
      (fun w ↦ starRingEnd ℂ u₀ * (∑ k ∈ Finset.range (m + 1), (q k : ℂ) * lam ^ k) +
        lam ^ (m + 1) * w) '' E
    have hz₁_B : ∀ m : ℕ, N ≤ m →
        starRingEnd ℂ u₀ * (∑ k ∈ Finset.range (N + 1), (p k : ℂ) * lam ^ k) +
          lam ^ (N + 1) * w₁ ∈ B_set m := fun m hm ↦ by
      let d : ℕ := m - N
      refine ⟨starRingEnd ℂ u₀ * evalSeries (fun k ↦ r (k + d)) lam,
        ⟨_, ⟨_, fun k ↦ hr _, rfl⟩, rfl⟩, ?_⟩
      have hw₁_eq := hr_sum.symm.trans (hsplit_series hr d)
      rw [hsum_q m hm, show m + 1 = (N + 1) + d by omega, pow_add]
      calc _ = starRingEnd ℂ u₀ * (∑ k ∈ Finset.range (N + 1), (p k : ℂ) * lam ^ k) +
              lam ^ (N + 1) * (starRingEnd ℂ u₀ * ((∑ k ∈ Finset.range d, (r k : ℂ) * lam ^ k) +
                lam ^ d * evalSeries (fun k ↦ r (k + d)) lam)) := by ring
        _ = _ := by rw [← hw₁_eq]; linear_combination lam ^ (N + 1) * w₁ * hu₀_conj1
    have hB_sub_CN : ∀ m : ℕ, N ≤ m → B_set m ⊆ C_set N := by
      intro m hm z ⟨w, hwE, hz⟩
      let d : ℕ := m - N
      let w' : ℂ := starRingEnd ℂ u₀ * (∑ k ∈ Finset.range d, (r k : ℂ) * lam ^ k) + lam ^ d * w
      have hw'_E : w' ∈ E := by
        rcases eq_or_ne d 0 with hd0 | hd0
        · simpa [w', hd0] using hwE
        · obtain ⟨d', hd_succ⟩ := Nat.exists_eq_succ_of_ne_zero hd0
          simpa [w', hd_succ] using hE_block (fun k ↦ hr k) d' w hwE
      refine ⟨w', hw'_E, ?_⟩
      dsimp only [w']; rw [← hz, hsum_q m hm, show m + 1 = (N + 1) + d by omega, pow_add]; ring
    let c_N : ℂ := starRingEnd ℂ u₀ * (∑ k ∈ Finset.range (N + 1), (p k : ℂ) * lam ^ k)
    let z₁_pt : ℂ := c_N + lam ^ (N + 1) * w₁
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.isOpen_iff.mp hL_closed.isOpen_compl z₁_pt hz₁_not_L
    obtain ⟨N', hN'⟩ := (htend_N.eventually (gt_mem_nhds hρ_pos)).exists
    let m : ℕ := max N N'
    have hm_N : N ≤ m := le_max_left N N'
    have hm_bound : ‖lam‖ ^ (m + 1) * D < ρ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg lam) hlam1.le
        (Nat.add_le_add_right (le_max_right N N') 1)) hD_pos.le).trans_lt hN'
    let B : Set ℂ := B_set m
    have hB_comp : IsCompact B := hE_comp.image (by fun_prop)
    have hB_conn : IsConnected B := hE_conn.image _ (by fun_prop)
    have hB_sub_E : B ⊆ E := by rintro _ ⟨w, hwE, rfl⟩; exact hE_block hq m w hwE
    have hB_diam : ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ ‖lam‖ ^ (m + 1) * D := by
      rintro _ ⟨x, hxE, rfl⟩ _ ⟨y, hyE, rfl⟩
      rw [show _ - _ = lam ^ (m + 1) * (x - y) by ring, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hD_diam x hxE y hyE) (pow_nonneg (norm_nonneg lam) _)
    have hB_disj_L : Disjoint B L := Set.disjoint_left.mpr fun z hzB hzL ↦ hρ_ball (by
      rw [Metric.mem_ball, Complex.dist_eq]
      exact (hB_diam z hzB z₁_pt (hz₁_B m hm_N)).trans_lt hm_bound) hzL
    have hB_im_Ioo : ∀ z ∈ B, z.im ∈ Set.Ioo α β := by
      intro z hzB
      obtain ⟨u_z, hu_z, rfl⟩ := hB_sub_CN m hm_N hzB
      obtain ⟨u_0, hu_0, hz0_eq⟩ := hz₀_C N
      have hdist : ‖(c_N + lam ^ (N + 1) * u_z) - z₀‖ < (β - α) / 2 := by
        rw [← hz0_eq, show (c_N + lam ^ (N + 1) * u_z) - (c_N + lam ^ (N + 1) * u_0) =
          lam ^ (N + 1) * (u_z - u_0) by ring, norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_left (hD_diam u_z hu_z u_0 hu_0)
          (pow_nonneg (norm_nonneg lam) _)).trans_lt hN
      have him_diff : |(c_N + lam ^ (N + 1) * u_z).im - τ₀| < (β - α) / 2 := by
        simpa [show z₀.im = τ₀ by simp [z₀]] using (Complex.abs_im_le_norm _).trans_lt hdist
      rw [abs_lt] at him_diff; dsimp only [τ₀, c_N] at him_diff
      dsimp only; exact ⟨by linarith, by linarith⟩
    let Δ : ℂ → ℝ := fun z ↦ z.re - j z.im
    have hΔ_cont : Continuous Δ := Complex.continuous_re.sub (hj_cont.comp Complex.continuous_im)
    have hΔ_ne : ∀ z ∈ B, Δ z ≠ 0 := fun z hzB h0 ↦
      Set.disjoint_left.mp hB_disj_L hzB (sub_eq_zero.mp h0)
    obtain ⟨w_min, hw_min_B, hw_min⟩ :=
      hB_comp.exists_isMinOn hB_conn.nonempty (continuous_abs.comp hΔ_cont).continuousOn
    let e : ℝ := |Δ w_min|
    have he_pos : 0 < e := abs_pos.mpr (hΔ_ne w_min hw_min_B)
    obtain ⟨z_min_im, hz_min_B, hz_min_im⟩ :=
      hB_comp.exists_isMinOn hB_conn.nonempty Complex.continuous_im.continuousOn
    obtain ⟨z_max_im, hz_max_B, hz_max_im⟩ :=
      hB_comp.exists_isMaxOn hB_conn.nonempty Complex.continuous_im.continuousOn
    let α' : ℝ := z_min_im.im; let β' : ℝ := z_max_im.im
    have hα'β' : α' < β' := by
      refine lt_of_le_of_ne (hz_min_im hz_max_B) fun heq ↦ ?_
      let c_m : ℂ := starRingEnd ℂ u₀ * (∑ k ∈ Finset.range (m + 1), (q k : ℂ) * lam ^ k)
      have hmax_le : ∀ w ∈ B, w.im ≤ α' := fun w hw ↦ (hz_max_im hw).trans_eq heq.symm
      exact (not_collinear_affine_orbit hlam_im hu₀_ne c_m (m + 1)).1 α'
        ⟨le_antisymm (hmax_le _ ⟨0, hE_zero, rfl⟩) (hz_min_im ⟨0, hE_zero, rfl⟩),
         le_antisymm (hmax_le _ ⟨starRingEnd ℂ u₀, hE_u1, rfl⟩)
           (hz_min_im ⟨starRingEnd ℂ u₀, hE_u1, rfl⟩),
         le_antisymm (hmax_le _ ⟨starRingEnd ℂ u₀ * lam, hE_ulam, rfl⟩)
           (hz_min_im ⟨starRingEnd ℂ u₀ * lam, hE_ulam, rfl⟩)⟩
    have hIcc_im : ∀ τ ∈ Set.Icc α' β', ∃ z ∈ B, z.im = τ := fun τ hτ ↦
      (hB_conn.image _ Complex.continuous_im.continuousOn).Icc_subset
        (Set.mem_image_of_mem _ hz_min_B) (Set.mem_image_of_mem _ hz_max_B) hτ
    have hIcc_sub : Set.Icc α' β' ⊆ Set.Icc α β := fun τ hτ ↦
      ⟨(hB_im_Ioo z_min_im hz_min_B).1.le.trans hτ.1, hτ.2.trans (hB_im_Ioo z_max_im hz_max_B).2.le⟩
    have hpara_int : ∀ {lo hi : ℝ → ℝ}, Continuous lo → Continuous hi →
        (∀ τ ∈ Set.Icc α' β', lo τ < hi τ) →
        (∀ τ ∈ Set.Icc α' β', (lo τ : ℂ) + (τ : ℂ) * Complex.I ∈ E) →
        (∀ τ ∈ Set.Icc α' β', (hi τ : ℂ) + (τ : ℂ) * Complex.I ∈ E) →
        (interior E).Nonempty := by
      intro lo hi hlo_c hhi_c hlt_lh hlo_E hhi_E
      let U_open : Set ℂ := {z : ℂ | α' < z.im ∧ z.im < β' ∧ lo z.im < z.re ∧ z.re < hi z.im}
      have hU_open : IsOpen U_open := (isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_lt Complex.continuous_im continuous_const).inter
          ((isOpen_lt (hlo_c.comp Complex.continuous_im) Complex.continuous_re).inter
            (isOpen_lt Complex.continuous_re (hhi_c.comp Complex.continuous_im))))
      have hU_ne : U_open.Nonempty := by
        let τ_mid : ℝ := (α' + β') / 2
        have hτm : τ_mid ∈ Set.Icc α' β' := ⟨by dsimp [τ_mid]; linarith, by dsimp [τ_mid]; linarith⟩
        refine ⟨((lo τ_mid + hi τ_mid) / 2 : ℝ) + (τ_mid : ℂ) * Complex.I, ?_⟩
        change α' < _ ∧ _ < β' ∧ _ < _ ∧ _ < _
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, mul_one, mul_zero, add_zero, sub_zero,
          zero_add]
        exact ⟨by dsimp [τ_mid]; linarith, by dsimp [τ_mid]; linarith,
          by linarith [hlt_lh τ_mid hτm], by linarith [hlt_lh τ_mid hτm]⟩
      have hU_sub : U_open ⊆ E := fun z hz ↦ by
        rw [show z = (z.re : ℂ) + (z.im : ℂ) * Complex.I by apply Complex.ext <;> simp]
        exact (hE_horiz z.im).out (hlo_E z.im ⟨hz.1.le, hz.2.1.le⟩)
          (hhi_E z.im ⟨hz.1.le, hz.2.1.le⟩) ⟨hz.2.2.1.le, hz.2.2.2.le⟩
      exact hU_ne.mono (interior_maximal hU_sub hU_open)
    obtain hneg | hpos := lt_or_gt_of_ne (hΔ_ne w_min hw_min_B)
    · have hall_neg : ∀ z ∈ B, Δ z ≤ -e := fun z hzB ↦ by
        by_contra! hgt
        have hmin : e ≤ |Δ z| := hw_min hzB
        have hge_pos : e ≤ Δ z := by rcases le_abs.mp hmin with h1 | h2 <;> linarith
        obtain ⟨z₀_zero, hz₀_B, hΔ0⟩ := hB_conn.isPreconnected.intermediate_value hw_min_B hzB
          hΔ_cont.continuousOn (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (Δ w_min) (Δ z))
        exact hΔ_ne z₀_zero hz₀_B hΔ0
      refine hpara_int (hj_cont.sub (continuous_const : Continuous fun _ : ℝ ↦ e)) hj_cont
        (fun _ _ ↦ by simp only [Pi.sub_apply]; linarith)
        (fun τ hτ ↦ ?_) (fun τ hτ ↦ hJ_mem τ (hIcc_sub hτ))
      obtain ⟨w_z, hw_z_B, hw_z_im⟩ := hIcc_im τ hτ
      have hw_z_re : w_z.re ≤ j τ - e := by
        have := hall_neg w_z hw_z_B; dsimp [Δ] at this; rw [hw_z_im] at this; linarith
      have hw_eq : (w_z.re : ℂ) + (τ : ℂ) * Complex.I = w_z := by
        apply Complex.ext <;> simp [hw_z_im]
      exact (hE_horiz τ).out (x := w_z.re) (y := j τ)
        (by change (w_z.re : ℂ) + (τ : ℂ) * Complex.I ∈ E; rw [hw_eq]; exact hB_sub_E hw_z_B)
        (hJ_mem τ (hIcc_sub hτ))
        ⟨by simp only [Pi.sub_apply]; linarith, by simp only [Pi.sub_apply]; linarith⟩
    · have hall_pos : ∀ z ∈ B, e ≤ Δ z := fun z hzB ↦ by
        by_contra! hlt
        have hmin : e ≤ |Δ z| := hw_min hzB
        have hle_neg : Δ z ≤ -e := by rcases le_abs.mp hmin with h1 | h2 <;> linarith
        obtain ⟨z₀_zero, hz₀_B, hΔ0⟩ := hB_conn.isPreconnected.intermediate_value hzB hw_min_B
          hΔ_cont.continuousOn (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (Δ z) (Δ w_min))
        exact hΔ_ne z₀_zero hz₀_B hΔ0
      refine hpara_int hj_cont (hj_cont.add (continuous_const : Continuous fun _ : ℝ ↦ e))
        (fun _ _ ↦ by simp only [Pi.add_apply]; linarith)
        (fun τ hτ ↦ hJ_mem τ (hIcc_sub hτ)) (fun τ hτ ↦ ?_)
      obtain ⟨w_z, hw_z_B, hw_z_im⟩ := hIcc_im τ hτ
      have hw_z_re : j τ + e ≤ w_z.re := by
        have := hall_pos w_z hw_z_B; dsimp [Δ] at this; rw [hw_z_im] at this; linarith
      have hw_eq : (w_z.re : ℂ) + (τ : ℂ) * Complex.I = w_z := by
        apply Complex.ext <;> simp [hw_z_im]
      exact (hE_horiz τ).out (x := j τ) (y := w_z.re) (hJ_mem τ (hIcc_sub hτ))
        (by change (w_z.re : ℂ) + (τ : ℂ) * Complex.I ∈ E; rw [hw_eq]; exact hB_sub_E hw_z_B)
        ⟨by simp only [Pi.add_apply]; linarith, by simp only [Pi.add_apply]; linarith⟩
  · push Not at htwo
    have hinj_im : Set.InjOn Complex.im E := fun z₁ hz₁ z₂ hz₂ him ↦ by
      have hz₁_eq : (z₁.re : ℂ) + (z₁.im : ℂ) * Complex.I ∈ E := by
        convert hz₁ using 1; apply Complex.ext <;> simp
      have hz₂_eq : (z₂.re : ℂ) + (z₁.im : ℂ) * Complex.I ∈ E := by
        convert hz₂ using 1; apply Complex.ext <;> simp [him]
      have hre : z₁.re = z₂.re := by
        by_contra hne; obtain hlt | hgt := lt_or_gt_of_ne hne
        · exact htwo z₁.im z₁.re z₂.re hlt hz₁_eq hz₂_eq
        · exact htwo z₁.im z₂.re z₁.re hgt hz₂_eq hz₁_eq
      exact Complex.ext hre him
    let I_im : Set ℝ := Complex.im '' E
    let π_sub : E → I_im := fun z ↦ ⟨z.1.im, Set.mem_image_of_mem _ z.2⟩
    have : CompactSpace E := isCompact_iff_compactSpace.mp hE_comp
    let homeo_im : E ≃ₜ I_im := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective π_sub ⟨fun a b hab ↦
        Subtype.ext (hinj_im a.2 b.2 (congrArg Subtype.val hab)),
        fun ⟨_, z, hzE, rfl⟩ ↦ ⟨⟨z, hzE⟩, rfl⟩⟩)
      ((Complex.continuous_im.comp continuous_subtype_val).subtype_mk _)
    let g : I_im → E := homeo_im.symm
    have hg_im : ∀ y : I_im, ((g y : ℂ)).im = y.1 := fun y ↦
      congrArg Subtype.val (homeo_im.apply_symm_apply y)
    have hg_eq_of_im : ∀ (w : ℂ) (hw : w ∈ E) (y : I_im), w.im = y.1 → (g y : ℂ) = w :=
      fun w hw y him ↦ hinj_im (g y).2 hw ((hg_im y).trans him.symm)
    let f : I_im → I_im :=
      fun y ↦ ⟨(lam * (g y : ℂ)).im, Set.mem_image_of_mem _ (hE_mul_lam _ (g y).2)⟩
    have hf_cont : Continuous f := (Complex.continuous_im.comp
      (continuous_const.mul (continuous_subtype_val.comp homeo_im.symm.continuous))).subtype_mk _
    have hf_inj : Function.Injective f := fun y₁ y₂ hfeq ↦ homeo_im.symm.injective <| Subtype.ext <|
      mul_left_cancel₀ (fun h ↦ hlam_im (by simp [h])) <|
        hinj_im (hE_mul_lam _ (g y₁).2) (hE_mul_lam _ (g y₂).2) (congrArg Subtype.val hfeq)
    obtain ⟨y_min, hy_min_E, hy_min⟩ :=
      hE_comp.exists_isMinOn hE_conn.nonempty Complex.continuous_im.continuousOn
    obtain ⟨y_max, hy_max_E, hy_max⟩ :=
      hE_comp.exists_isMaxOn hE_conn.nonempty Complex.continuous_im.continuousOn
    have hI_im_eq : I_im = Set.Icc y_min.im y_max.im := Set.Subset.antisymm
      (fun y ⟨z, hzE, hz⟩ ↦ hz ▸ ⟨hy_min hzE, hy_max hzE⟩)
      ((hE_conn.image (fun z : ℂ ↦ z.im) Complex.continuous_im.continuousOn).Icc_subset
        ⟨y_min, hy_min_E, rfl⟩ ⟨y_max, hy_max_E, rfl⟩)
    classical
    let F : ℝ → ℝ := fun y ↦ if hy : y ∈ I_im then (f ⟨y, hy⟩).1 else y
    have hF_eq : ∀ y : I_im, F y.1 = (f y).1 := fun y ↦ by simp [F]
    have hsub : Set.Icc y_min.im y_max.im ⊆ I_im := hI_im_eq.symm.subset
    have hF_cont : ContinuousOn F (Set.Icc y_min.im y_max.im) := by
      rw [continuousOn_iff_continuous_domRestrict,
        show (Set.Icc y_min.im y_max.im).domRestrict F =
          fun x : Set.Icc y_min.im y_max.im ↦ (f ⟨x.1, hsub x.2⟩).1 from
          funext fun ⟨y, hy⟩ ↦ hF_eq ⟨y, hsub hy⟩]
      exact continuous_subtype_val.comp
        (hf_cont.comp (continuous_subtype_val.subtype_mk fun x ↦ hsub x.2))
    have hF_inj : Set.InjOn F (Set.Icc y_min.im y_max.im) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
      rw [hF_eq ⟨x₁, hsub hx₁⟩, hF_eq ⟨x₂, hsub hx₂⟩] at heq
      exact congrArg Subtype.val (hf_inj (Subtype.ext heq))
    have hmaps : Set.MapsTo F (Set.Icc y_min.im y_max.im) (Set.Icc y_min.im y_max.im) :=
      fun x hx ↦ by rw [hF_eq ⟨x, hsub hx⟩, ← hI_im_eq]; exact (f ⟨x, hsub hx⟩).2
    have hF2_mono : StrictMonoOn (F ∘ F) (Set.Icc y_min.im y_max.im) := by
      rcases hF_cont.strictMonoOn_of_injOn_Icc' (hy_min hy_max_E) hF_inj with hm | ha
      · exact hm.comp hm hmaps
      · exact ha.comp ha hmaps
    have hiter1 : ∀ m : ℕ, ∀ y : I_im, (g ((f^[m]) y) : ℂ) = lam ^ m * (g y : ℂ) ∧
        (F^[m]) y.1 = ((f^[m]) y).1 := by
      intro m; induction m with
      | zero => intro y; exact ⟨by simp, rfl⟩
      | succ k ih =>
          intro y
          have hmem : lam * (lam ^ k * (g y : ℂ)) ∈ E := by
            rw [← (ih y).1]; exact hE_mul_lam _ (g ((f^[k]) y)).2
          have hg_succ : (g ((f^[k + 1]) y) : ℂ) = lam ^ (k + 1) * (g y : ℂ) := by
            rw [Function.iterate_succ_apply']
            refine (hg_eq_of_im _ hmem _ ?_).trans (by ring)
            dsimp [f]; rw [(ih y).1]
          refine ⟨hg_succ, ?_⟩
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (ih y).2, hF_eq]
    let y₀_im : I_im := ⟨0, ⟨0, hE_zero, rfl⟩⟩
    have hf_zero : f y₀_im = y₀_im := by
      ext; dsimp [f, y₀_im]; rw [hg_eq_of_im 0 hE_zero y₀_im rfl, mul_zero, Complex.zero_im]
    have hF_zero : F 0 = 0 := (hF_eq y₀_im).trans (congrArg Subtype.val hf_zero)
    let y₁_im : I_im := ⟨(starRingEnd ℂ u₀).im, Set.mem_image_of_mem _ hE_u1⟩
    have hg_u1 : (g y₁_im : ℂ) = starRingEnd ℂ u₀ := hg_eq_of_im _ hE_u1 y₁_im rfl
    have hF2_iter_mono : ∀ n : ℕ, StrictMonoOn ((F ∘ F)^[n]) (Set.Icc y_min.im y_max.im) := by
      intro n; induction n with
      | zero => intro x _ y _ hxy; exact hxy
      | succ k ih =>
          rw [Function.iterate_succ']; exact hF2_mono.comp ih ((hmaps.comp hmaps).iterate k)
    have hy0_Icc : (0 : ℝ) ∈ Set.Icc y_min.im y_max.im := hI_im_eq ▸ y₀_im.2
    have hy1_Icc : y₁_im.1 ∈ Set.Icc y_min.im y_max.im := hI_im_eq ▸ y₁_im.2
    have hsign : (∀ n : ℕ, 0 < (lam ^ (2 * n) * starRingEnd ℂ u₀).im) ∨
        (∀ n : ℕ, (lam ^ (2 * n) * starRingEnd ℂ u₀).im < 0) := by
      have hF2_0 : ∀ n, ((F ∘ F)^[n]) 0 = 0 :=
        fun n ↦ Function.iterate_fixed (by simp [Function.comp_apply, hF_zero]) n
      obtain hneg | hpos := lt_or_gt_of_ne
        (fun h0 : y₁_im.1 = 0 ↦ (star_ne_zero.mpr hu₀_ne) (hinj_im hE_u1 hE_zero h0))
      · refine Or.inr fun n ↦ ?_
        rw [← hg_u1, ← (hiter1 (2 * n) y₁_im).1, hg_im, ← (hiter1 (2 * n) y₁_im).2,
          Function.iterate_mul, ← hF2_0 n]
        exact hF2_iter_mono n hy1_Icc hy0_Icc hneg
      · refine Or.inl fun n ↦ ?_
        rw [← hg_u1, ← (hiter1 (2 * n) y₁_im).1, hg_im, ← (hiter1 (2 * n) y₁_im).2,
          Function.iterate_mul, ← hF2_0 n]
        exact hF2_iter_mono n hy0_Icc hy1_Icc hpos
    exact False.elim (not_same_strict_sign_even_pow_mul hlam_im (star_ne_zero.mpr hu₀_ne) hsign)

/-- **Proposition 3.5** (`\label{prop1}`): Let $M \ge 1$ and $\lambda \in \mathcal{M}_M \setminus
\mathbb{R}$ with $\mathrm{int}\, A_{\lambda, M} = \emptyset$. Then there exist $\varepsilon,
\delta > 0$ such that $B(0, \varepsilon) \subseteq D_{\eta, M}$ for every $\eta \in \mathcal{M}_M$
with $\|\eta - \lambda\| < \delta$. -/
theorem exists_ball_subset_differenceSet_nhds {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam : lam ∈ rootSet M) (hlam_im : lam.im ≠ 0)
    (hint : interior (attractorSet M lam) = ∅) :
    ∃ ε > 0, ∃ δ > 0, ∀ eta ∈ rootSet M, ‖eta - lam‖ < δ →
      Metric.ball (0 : ℂ) ε ⊆ differenceSet M eta := by
  by_contra! hnot
  choose eta heta_root heta_dist hnot_sub using
    fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity) (1 / ((n : ℝ) + 1)) (by positivity)
  choose v hv_ball hv_not using fun n ↦ Set.not_subset.mp (hnot_sub n)
  have hv_ne : ∀ n, v n ≠ 0 := fun n hv0 ↦ hv_not n (hv0 ▸ zero_mem_differenceSet M (eta n))
  have h1n_tend : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hv_tend : Filter.Tendsto v Filter.atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1n_tend
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun n ↦ by
        simpa [dist_zero_right] using (Metric.mem_ball.mp (hv_ball n)).le)
  have heta_tend : Filter.Tendsto eta Filter.atTop (𝓝 lam) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1n_tend
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun n ↦ (heta_dist n).le)
  let u_seq : ℕ → ℂ := fun n ↦ v n / (‖v n‖ : ℂ)
  have hu_sphere : ∀ n, u_seq n ∈ Metric.sphere (0 : ℂ) 1 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right]; dsimp [u_seq]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr (hv_ne n)),
      div_self (norm_ne_zero_iff.mpr (hv_ne n))]
  obtain ⟨u, hu_mem, φ, hφ_mono, hu_tend⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hu_sphere
  have hu_ne : u ≠ 0 := fun hu0 ↦ by simp [hu0] at hu_mem
  have hlam_ball : lam ∈ Metric.ball (0 : ℂ) 1 := rootSet_subset_ball M hlam
  have hlam1 : ‖lam‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hlam_ball
  have hK_conn : IsConnected (attractorSet M lam) :=
    (isConnected_attractorSet_iff_mem_rootSet hM hlam_ball).mpr hlam
  have hdisj : ∀ k, Disjoint (attractorSet M (eta (φ k)))
      ((· + v (φ k)) '' attractorSet M (eta (φ k))) := by
    intro k; rw [Set.disjoint_left]; rintro _ hx ⟨y, hy, rfl⟩
    exact hv_not (φ k) (mem_differenceSet_iff.mpr ⟨y + v (φ k), hx, y, hy, by ring⟩)
  have hline : ∀ z₀ : ℂ, IsPreconnected {t : ℝ | z₀ + (t : ℂ) * u ∈ attractorSet M lam} :=
    fun z₀ ↦ (ordConnected_line_inter_of_tendsto_hausdorffDist
      (fun k ↦ attractorSet_nonempty M (eta (φ k)))
      (fun k ↦ isCompact_attractorSet
        (by simpa [Metric.mem_ball] using rootSet_subset_ball M (heta_root (φ k))))
      (fun k ↦ (isConnected_attractorSet_iff_mem_rootSet hM
        (rootSet_subset_ball M (heta_root (φ k)))).mpr (heta_root (φ k)))
      (attractorSet_nonempty M lam) (isCompact_attractorSet hlam1) hK_conn
      ((tendsto_hausdorffDist_attractorSet hlam_ball).comp (heta_tend.comp hφ_mono.tendsto_atTop))
      (fun k ↦ hv_ne (φ k)) (hv_tend.comp hφ_mono.tendsto_atTop) hu_tend hdisj z₀).isPreconnected
  obtain ⟨w, hw_int⟩ :=
    nonempty_interior_attractorSet_of_line_connected hM hlam_ball hlam_im hK_conn ⟨u, hu_ne, hline⟩
  rw [hint] at hw_int; exact hw_int

/-- **Corollary 3.6** (`\label{cor1}`): Let $M \ge 1$ and let $K \subseteq \mathcal{M}_M \setminus
\mathbb{R}$ be nonempty and compact with $\mathrm{int}\, A_{\lambda, M} = \emptyset$ for all
$\lambda \in K$. Then there exist $\delta, \varepsilon > 0$ such that $B(0, \varepsilon) \subseteq
D_{\eta, M}$ for every $\eta \in \mathcal{M}_M$ with $\mathrm{dist}(\eta, K) < \delta$. -/
theorem exists_ball_subset_differenceSet_compact {M : ℕ} (hM : 1 ≤ M) {K : Set ℂ}
    (hK_ne : K.Nonempty) (hKc : IsCompact K)
    (hK_sub : K ⊆ {z ∈ rootSet M | z.im ≠ 0})
    (hK_int : ∀ lam ∈ K, interior (attractorSet M lam) = ∅) :
    ∃ δ > 0, ∃ ε > 0, ∀ eta ∈ rootSet M, Metric.infDist eta K < δ →
      Metric.ball (0 : ℂ) ε ⊆ differenceSet M eta := by
  choose! ε_of hε_pos δ_of hδ_pos hball_sub using fun lam (hlamK : lam ∈ K) ↦
    exists_ball_subset_differenceSet_nhds hM (hK_sub hlamK).1 (hK_sub hlamK).2 (hK_int lam hlamK)
  obtain ⟨s, hs_cov⟩ := hKc.elim_finite_subcover
    (fun p : K ↦ Metric.ball (p : ℂ) (δ_of p / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun lam hlamK ↦ Set.mem_iUnion.mpr
      ⟨⟨lam, hlamK⟩, Metric.mem_ball_self (half_pos (hδ_pos lam hlamK))⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨lam₀, hlam₀⟩ := hK_ne; obtain ⟨c, hc_mem⟩ := Set.mem_iUnion.mp (hs_cov hlam₀)
    obtain ⟨hcs, _⟩ := Set.mem_iUnion.mp hc_mem; exact ⟨c, hcs⟩
  refine ⟨s.inf' hs_ne fun c ↦ δ_of c / 2,
    (Finset.lt_inf'_iff hs_ne).mpr fun c _ ↦ half_pos (hδ_pos c c.2),
    s.inf' hs_ne fun c ↦ ε_of c,
    (Finset.lt_inf'_iff hs_ne).mpr fun c _ ↦ hε_pos c c.2, fun eta heta_root heta_dist ↦ ?_⟩
  obtain ⟨lam₀, hlam₀_K, hdist_eq⟩ := hKc.exists_infDist_eq_dist hK_ne eta
  obtain ⟨c, hc_mem⟩ := Set.mem_iUnion.mp (hs_cov hlam₀_K)
  obtain ⟨hcs, hlam₀_ball⟩ := Set.mem_iUnion.mp hc_mem
  have heta_c : ‖eta - c‖ < δ_of c := by
    rw [← Complex.dist_eq]; have htri := dist_triangle eta lam₀ c
    have hball := Metric.mem_ball.mp hlam₀_ball
    have hδ_le : s.inf' hs_ne (fun c ↦ δ_of c / 2) ≤ δ_of c / 2 := Finset.inf'_le _ hcs
    linarith
  exact (Metric.ball_subset_ball (Finset.inf'_le _ hcs)).trans
    (hball_sub c c.2 eta heta_root heta_c)

end AttractorInteriorAndDifferenceSet

end Papers.arxiv_2610_36279

end
