module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Nasyrov, "Distortion of the triangular
   ratio metric under Moebius transformations", arXiv:2605.25779,
   https://arxiv.org/abs/2605.25779. Original paper copyright (c) 2026 S. Nasyrov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25779.Defs
public import Papers.arxiv_2605_25779.HyperbolicSupport

import PaperLib.Analysis.Complex.HyperbolicDomain
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proof of the Main Distortion Theorem for Unit-Disk Möbius Automorphisms

Formalization of Theorem `\ref{th1}` and Section 2 of S. Nasyrov, *Distortion of the triangular
ratio metric under Moebius transformations* (`arXiv:2605.25779`): the supporting-line and algebraic
lower bound on the ellipse $x \mapsto 2 - \bar{x} z_1 - x \bar{z}_2$, the preimage case analysis
(Cases `(a)` and `(b)`) for $D_\phi = f^{-1}(\mathbb{H}_\phi)$ under $f(z) = (z + a)/(1 + a z)$,
the contact-angle distortion refinement, and the sharp bound
$s_{\mathbb{U}}(f(z_1), f(z_2)) \le (1 + a)\, s_{\mathbb{U}}(z_1, z_2)$. All results are proved
under standard Lean axioms inside `namespace Papers.arxiv_2605_25779`.

## Main declarations

- `Papers.arxiv_2605_25779.ellipse_supporting_halfPlane`: supporting half-plane inequality for
  the convex ellipse image $\{2 - \bar{x} z_1 - x \bar{z}_2 \mid |x| \le 1\}$.
- `Papers.arxiv_2605_25779.main_algebraic_bound`: the key algebraic lower bound
  $((2 R - 1)/2)\, m \le |(2 R - 1) - (R - 1)(\bar{x} z_1 + x \bar{z}_2) - z_1 \bar{z}_2|$
  for all $|x| \le 1$ and $R \ge 1$.
- `Papers.arxiv_2605_25779.moebiusDisk_case_a`,
  `Papers.arxiv_2605_25779.moebiusDisk_case_b`,
  `Papers.arxiv_2605_25779.contact_angle_distortion_bound`: Cases `(a)` and `(b)` of the
  preimage analysis and exact contact-angle distortion bound.
- `Papers.arxiv_2605_25779.theorem_th1_upper`,
  `Papers.arxiv_2605_25779.theorem_th1_sharp`,
  `Papers.arxiv_2605_25779.theorem_th1`: upper bound, sharpness, and combined statement of
  Theorem `\ref{th1}`.

## Source correspondence

Corresponds to Theorem `\label{th1}` (lines 84–90) and Section 2 (lines 161–273) of
`s-metric_under_moebius_transform_arx1.tex` (`arXiv:2605.25779`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_25779

open Metric Set Topology
open scoped ComplexConjugate RealInnerProductSpace

/-! ### Ellipse Supporting-Line Inequality and Core Algebraic Bound -/

section AlgebraicCore

private theorem tanh_mono {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y),
    Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
  have hexp : Real.exp (x - y) ≤ Real.exp (y - x) := Real.exp_le_exp.mpr (by linarith)
  rw [sub_eq_add_neg, Real.exp_add, sub_eq_add_neg, Real.exp_add] at hexp
  linarith

private theorem focalRadius_ball_self_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    focalRadius (ball (0 : ℂ) 1) z z ≤ 2 - 2 * ‖z‖ := by
  rw [mem_ball_zero_iff] at hz
  have hle : ∀ w ∈ sphere (0 : ℂ) 1, focalRadius (ball (0 : ℂ) 1) z z ≤ ‖z - w‖ + ‖w - z‖ := by
    intro w hw
    rw [focalRadius_def, frontier_ball 0 one_ne_zero]
    exact csInf_le ⟨0, by rintro _ ⟨u, -, rfl⟩; positivity⟩ ⟨w, hw, rfl⟩
  by_cases hz0 : z = 0
  · refine (hle 1 (by simp)).trans ?_; simp [hz0]; norm_num
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set w : ℂ := z / (‖z‖ : ℂ)
    have hw_norm : ‖w‖ = 1 := by
      simp only [w, norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
      exact div_self hz_pos.ne'
    have hzw : ‖z - w‖ = 1 - ‖z‖ := by
      have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
      rw [show z - w = ((‖z‖ - 1 : ℝ) : ℂ) * w by simp only [w]; push_cast; field_simp [hzC],
        norm_mul, hw_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      ring
    refine (hle w (mem_sphere_zero_iff_norm.mpr hw_norm)).trans ?_
    rw [norm_sub_rev w z, hzw]; linarith

private theorem ellipse_map_norm_pos {z₁ z₂ x : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1)
    (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hx : x ∈ closedBall (0 : ℂ) 1) :
    0 < ‖2 - conj x * z₁ - x * conj z₂‖ := by
  rw [mem_ball_zero_iff] at hz₁ hz₂
  rw [mem_closedBall_zero_iff] at hx
  have hsum : ‖conj x * z₁ + x * conj z₂‖ < 2 := by
    calc ‖conj x * z₁ + x * conj z₂‖
        ≤ ‖conj x * z₁‖ + ‖x * conj z₂‖ := norm_add_le _ _
      _ = ‖x‖ * ‖z₁‖ + ‖x‖ * ‖z₂‖ := by simp
      _ ≤ 1 * ‖z₁‖ + 1 * ‖z₂‖ := by nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      _ < 2 := by linarith
  have hrev := norm_sub_norm_le (2 : ℂ) (conj x * z₁ + x * conj z₂)
  simp only [Complex.norm_ofNat] at hrev
  rw [show 2 - conj x * z₁ - x * conj z₂ = 2 - (conj x * z₁ + x * conj z₂) by ring]
  linarith

private theorem ellipse_min_attained_on_sphere {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1)
    {x₀ : ℂ} (hx₀ : x₀ ∈ closedBall (0 : ℂ) 1)
    (hmin : IsMinOn (fun x : ℂ ↦ ‖2 - conj x * z₁ - x * conj z₂‖) (closedBall (0 : ℂ) 1) x₀) :
    ∃ x₁ ∈ sphere (0 : ℂ) 1,
      ‖2 - conj x₁ * z₁ - x₁ * conj z₂‖ ≤ ‖2 - conj x₀ * z₁ - x₀ * conj z₂‖ := by
  let L : ℂ → ℂ := fun x ↦ 2 - conj x * z₁ - x * conj z₂
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hx₀) with hx₀_eq | hx₀_lt
  · exact ⟨x₀, mem_sphere_zero_iff_norm.mpr hx₀_eq, le_rfl⟩
  · by_cases hnorm : ‖z₁‖ = ‖z₂‖
    · have hker : ∃ d : ℂ, d ≠ 0 ∧ conj d * z₁ + d * conj z₂ = 0 := by
        by_cases hsum : z₁ + z₂ ≠ 0
        · refine ⟨Complex.I * (z₁ + z₂), mul_ne_zero Complex.I_ne_zero hsum, ?_⟩
          have hz1sq : conj z₁ * z₁ = ((‖z₁‖ : ℂ) ^ 2) := by rw [Complex.conj_mul']
          have hz2sq : z₂ * conj z₂ = ((‖z₂‖ : ℂ) ^ 2) := by rw [Complex.mul_conj']
          simp only [map_mul, map_add, Complex.conj_I]
          calc -Complex.I * (conj z₁ + conj z₂) * z₁ + Complex.I * (z₁ + z₂) * conj z₂
              = Complex.I * (z₂ * conj z₂ - conj z₁ * z₁) := by ring
            _ = Complex.I * (((‖z₂‖ : ℂ) ^ 2) - ((‖z₁‖ : ℂ) ^ 2)) := by rw [hz1sq, hz2sq]
            _ = 0 := by rw [hnorm, sub_self, mul_zero]
        · push Not at hsum
          have hz₂_eq : z₂ = -z₁ := eq_neg_of_add_eq_zero_right hsum
          by_cases hz₁0 : z₁ = 0
          · exact ⟨1, one_ne_zero, by simp [hz₁0, hz₂_eq]⟩
          · exact ⟨z₁, hz₁0, by rw [hz₂_eq, map_neg]; ring⟩
      obtain ⟨d, hd_ne, hd_ker⟩ := hker
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      set T : ℝ := (1 + ‖x₀‖) / ‖d‖
      have hT_pos : 0 < T := div_pos (by linarith [norm_nonneg x₀]) hd_pos
      have hg_cont : Continuous (fun t : ℝ ↦ ‖x₀ + (t : ℂ) * d‖) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm
      have hg0 : ‖x₀ + ((0 : ℝ) : ℂ) * d‖ ≤ 1 := by simpa using hx₀_lt.le
      have hgT : 1 ≤ ‖x₀ + (T : ℂ) * d‖ := by
        have h1 := norm_sub_norm_le ((T : ℂ) * d) (-x₀)
        have h2 : (T : ℂ) * d - -x₀ = x₀ + (T : ℂ) * d := by ring
        have h3 : ‖(T : ℂ) * d‖ = 1 + ‖x₀‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hT_pos.le]
          exact div_mul_cancel₀ _ hd_pos.ne'
        rw [h2, norm_neg, h3] at h1
        linarith
      obtain ⟨t, -, ht_eq⟩ := intermediate_value_Icc hT_pos.le hg_cont.continuousOn ⟨hg0, hgT⟩
      refine ⟨x₀ + (t : ℂ) * d, mem_sphere_zero_iff_norm.mpr ht_eq, ?_⟩
      change ‖L (x₀ + (t : ℂ) * d)‖ ≤ ‖L x₀‖
      have hL_eq : L (x₀ + (t : ℂ) * d) = L x₀ := by
        have h1 : conj (x₀ + (t : ℂ) * d) = conj x₀ + (t : ℂ) * conj d := by
          simp [map_add, map_mul]
        calc L (x₀ + (t : ℂ) * d)
            = L x₀ - (t : ℂ) * (conj d * z₁ + d * conj z₂) := by simp only [L, h1]; ring
          _ = L x₀ := by rw [hd_ker, mul_zero, sub_zero]
      rw [hL_eq]
    · exfalso
      set q₀ : ℂ := L x₀
      have hq₀_pos : 0 < ‖q₀‖ := ellipse_map_norm_pos hz₁ hz₂ hx₀
      set d : ℝ := ‖z₂‖ ^ 2 - ‖z₁‖ ^ 2
      have hd_ne : d ≠ 0 := fun hd0 ↦
        hnorm (by nlinarith [sub_eq_zero.mp hd0, norm_nonneg z₁, norm_nonneg z₂])
      have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
      set y₀ : ℂ := (z₂ * q₀ - z₁ * conj q₀) / (d : ℂ)
      have hy₀_eq : conj y₀ * z₁ + y₀ * conj z₂ = q₀ := by
        have hcy₀ : conj y₀ = (conj z₂ * conj q₀ - conj z₁ * q₀) / (d : ℂ) := by
          simp only [y₀, map_div₀, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
            Complex.conj_ofReal]
        rw [hcy₀]
        have hnum : (conj z₂ * conj q₀ - conj z₁ * q₀) * z₁ +
            (z₂ * q₀ - z₁ * conj q₀) * conj z₂ = (d : ℂ) * q₀ := by
          have hz1sq : conj z₁ * z₁ = ((‖z₁‖ : ℂ) ^ 2) := by rw [Complex.conj_mul']
          have hz2sq : z₂ * conj z₂ = ((‖z₂‖ : ℂ) ^ 2) := by rw [Complex.mul_conj']
          calc (conj z₂ * conj q₀ - conj z₁ * q₀) * z₁ + (z₂ * q₀ - z₁ * conj q₀) * conj z₂
              = (z₂ * conj z₂ - conj z₁ * z₁) * q₀ := by ring
            _ = (d : ℂ) * q₀ := by rw [hz1sq, hz2sq]; simp only [d]; push_cast; ring
        calc (conj z₂ * conj q₀ - conj z₁ * q₀) / (d : ℂ) * z₁ +
              (z₂ * q₀ - z₁ * conj q₀) / (d : ℂ) * conj z₂
            = ((conj z₂ * conj q₀ - conj z₁ * q₀) * z₁ +
                (z₂ * q₀ - z₁ * conj q₀) * conj z₂) / (d : ℂ) := by ring
          _ = q₀ := by rw [hnum]; exact mul_div_cancel_left₀ q₀ hdC
      set ε : ℝ := min (1 / 2) ((1 - ‖x₀‖) / (‖y₀‖ + 1))
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hε_le : ε ≤ 1 / 2 := min_le_left _ _
      have hε_mul : ε * ‖y₀‖ < 1 - ‖x₀‖ := by
        have h1 : ε * (‖y₀‖ + 1) ≤ 1 - ‖x₀‖ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        linarith
      set x' : ℂ := x₀ + (ε : ℂ) * y₀
      have hx'_mem : x' ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]
        calc ‖x₀ + (ε : ℂ) * y₀‖ ≤ ‖x₀‖ + ‖(ε : ℂ) * y₀‖ := norm_add_le _ _
          _ = ‖x₀‖ + ε * ‖y₀‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
          _ ≤ 1 := by linarith
      have hLx' : L x' = ((1 - ε : ℝ) : ℂ) * q₀ := by
        have hcx' : conj x' = conj x₀ + (ε : ℂ) * conj y₀ := by
          simp only [x', map_add, map_mul, Complex.conj_ofReal]
        calc L x' = q₀ - (ε : ℂ) * (conj y₀ * z₁ + y₀ * conj z₂) := by
                simp only [L, q₀, hcx', x']; ring
          _ = ((1 - ε : ℝ) : ℂ) * q₀ := by rw [hy₀_eq]; push_cast; ring
      have hlt : ‖L x'‖ < ‖L x₀‖ := by
        rw [hLx', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        change (1 - ε) * ‖q₀‖ < ‖q₀‖
        nlinarith
      exact not_lt_of_ge (hmin hx'_mem) hlt

/-- Supporting half-plane inequality for the closed unit-disk image
$\{2 - \bar{x} z_1 - x \bar{z}_2 \mid |x| \le 1\}$ at a contact angle $\psi$: the contact image
$p = 2 - e^{-i\psi} z_1 - e^{i\psi} \bar{z}_2$ has norm equal to the focal radius (in $(0, 2]$)
and satisfies $\|p\|^2 \le \langle 2 - \bar{x} z_1 - x \bar{z}_2, p \rangle$ for all $|x| \le 1$.
-/
theorem ellipse_supporting_halfPlane {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) {ψ : ℝ}
    (hψ : IsFocalEllipseContact (ball (0 : ℂ) 1) z₁ z₂ (Complex.exp (Complex.I * ψ))) :
    let p : ℂ := 2 - Complex.exp (-Complex.I * ψ) * z₁ - Complex.exp (Complex.I * ψ) * conj z₂
    ‖p‖ = focalRadius (ball (0 : ℂ) 1) z₁ z₂ ∧
    0 < ‖p‖ ∧
    ‖p‖ ≤ 2 ∧
    ∀ x ∈ closedBall (0 : ℂ) 1, ‖p‖ ^ 2 ≤ ⟪2 - conj x * z₁ - x * conj z₂, p⟫ := by
  let L : ℂ → ℂ := fun x ↦ 2 - conj x * z₁ - x * conj z₂
  set p : ℂ := 2 - Complex.exp (-Complex.I * ψ) * z₁ - Complex.exp (Complex.I * ψ) * conj z₂
  have hbd : (frontier (ball (0 : ℂ) 1)).Nonempty :=
    ⟨1, by rw [frontier_ball 0 one_ne_zero]; simp⟩
  have hp_rad : ‖p‖ = focalRadius (ball (0 : ℂ) 1) z₁ z₂ := by
    obtain ⟨-, hsum, hrad⟩ := same_direction_at_unitDisk_contact hz₁ hz₂ hψ
    rw [show p = (1 - Complex.exp (-Complex.I * ψ) * z₁) +
      (1 - Complex.exp (Complex.I * ψ) * conj z₂) by simp only [p]; ring, hsum, hrad]
  have hp_pos : 0 < ‖p‖ := hp_rad ▸ lt_of_le_of_lt (norm_nonneg _)
    (norm_sub_lt_focalRadius isOpen_ball (convex_ball (0 : ℂ) 1) hbd hz₁ hz₂)
  have hp_le2 : ‖p‖ ≤ 2 := hp_rad ▸ focalRadius_ball_le_two hz₁ hz₂
  have hstep1 : ∀ x ∈ sphere (0 : ℂ) 1, ‖p‖ ≤ ‖L x‖ := by
    intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    set φ : ℝ := Complex.arg x
    have hx_exp : Complex.exp (Complex.I * φ) = x := by
      have h1 := Complex.norm_mul_exp_arg_mul_I x
      rwa [hx, Complex.ofReal_one, one_mul, mul_comm] at h1
    have hcx_exp : Complex.exp (-Complex.I * φ) = conj x := by
      rw [← hx_exp, ← Complex.exp_conj]; simp
    have hLx_eq : L x =
        2 - Complex.exp (-Complex.I * φ) * z₁ - Complex.exp (Complex.I * φ) * conj z₂ := by
      simp only [L, hx_exp, hcx_exp]
    by_cases hne : z₁ = z₂
    · subst hne
      have hLx_re : (L x).re = 2 - 2 * (conj x * z₁).re := by
        have h1 : (x * conj z₁).re = (conj x * z₁).re := by
          rw [← Complex.conj_re (conj x * z₁)]
          simp [map_mul, mul_comm]
        simp only [L, Complex.sub_re, Complex.re_ofNat, h1]; ring
      have hre_bound : 2 - 2 * ‖z₁‖ ≤ ‖L x‖ := by
        have h1 : (conj x * z₁).re ≤ ‖z₁‖ := by
          calc (conj x * z₁).re ≤ ‖conj x * z₁‖ := Complex.re_le_norm _
            _ = ‖x‖ * ‖z₁‖ := by simp
            _ = ‖z₁‖ := by rw [hx, one_mul]
        linarith [Complex.re_le_norm (L x)]
      exact (hp_rad.le.trans (focalRadius_ball_self_le hz₁)).trans hre_bound
    · have hdist_pos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hLx_pos : 0 < ‖L x‖ :=
        ellipse_map_norm_pos hz₁ hz₂ (mem_closedBall_zero_iff.mpr hx.le)
      have hle_phi : ‖z₁ - z₂‖ / ‖L x‖ ≤ Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ := by
        rw [hLx_eq, ← tanh_half_domainHyperbolicDist_supportingHalfPlane φ
          (ball_subset_supportingHalfPlane φ hz₁) (ball_subset_supportingHalfPlane φ hz₂)]
        exact tanh_half_supportingHalfPlane_le_triangularRatio_ball φ hz₁ hz₂
      have heq_psi : Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ = ‖z₁ - z₂‖ / ‖p‖ := by
        rw [triangularRatio_eq_tanh_half_contactHalfPlane isOpen_ball (convex_ball (0 : ℂ) 1) hbd
          hz₁ hz₂ hψ (supportingHalfPlane_isSupportingHalfPlaneAt ψ),
          tanh_half_domainHyperbolicDist_supportingHalfPlane ψ
            (ball_subset_supportingHalfPlane ψ hz₁) (ball_subset_supportingHalfPlane ψ hz₂)]
      rw [heq_psi, div_le_div_iff₀ hLx_pos hp_pos] at hle_phi
      exact (mul_le_mul_iff_right₀ hdist_pos).mp hle_phi
  have hstep2 : ∀ x ∈ closedBall (0 : ℂ) 1, ‖p‖ ≤ ‖L x‖ := by
    have hcont : Continuous (fun x : ℂ ↦ ‖L x‖) :=
      ((continuous_const.sub (Complex.continuous_conj.mul continuous_const)).sub
        (continuous_id.mul continuous_const)).norm
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
      ⟨0, mem_closedBall_self zero_le_one⟩ hcont.continuousOn
    obtain ⟨x₁, hx₁_sp, hx₁_le⟩ := ellipse_min_attained_on_sphere hz₁ hz₂ hx₀_mem hx₀_min
    exact fun x hx ↦ (hstep1 x₁ hx₁_sp).trans (hx₁_le.trans (hx₀_min hx))
  refine ⟨hp_rad, hp_pos, hp_le2, fun x hx ↦ ?_⟩
  set wψ : ℂ := Complex.exp (Complex.I * ψ)
  have hwψ_mem : wψ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; exact (Complex.norm_exp_I_mul_ofReal ψ).le
  have hLwψ : L wψ = p := by
    have hconj : conj wψ = Complex.exp (-Complex.I * ψ) := by
      simp only [wψ, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    simp only [L, hconj, wψ, p]
  have hinner_nonneg : 0 ≤ ⟪p, L x - p⟫ := by
    by_contra hneg
    push Not at hneg
    set t : ℝ := min 1 (-⟪p, L x - p⟫ / (‖L x - p‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min one_pos (div_pos (by linarith) (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_mul : t * (‖L x - p‖ ^ 2 + 1) ≤ -⟪p, L x - p⟫ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    set xt : ℂ := (1 - t) • wψ + t • x
    have hxt_mem : xt ∈ closedBall (0 : ℂ) 1 :=
      convex_closedBall (0 : ℂ) 1 hwψ_mem hx (by linarith) ht_pos.le (by ring)
    have hLxt : L xt = p + t • (L x - p) := by
      have h1 : L xt = (1 - t) • L wψ + t • L x := by
        simp only [L, xt, Complex.real_smul, map_add, map_mul, Complex.conj_ofReal]
        push_cast; ring
      rw [h1, hLwψ, Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
    have hge : ‖p‖ ^ 2 ≤ ‖p + t • (L x - p)‖ ^ 2 := by
      have hle := hstep2 xt hxt_mem; rw [hLxt] at hle; nlinarith [norm_nonneg p]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hge
    have ht_sq : t ^ 2 * ‖L x - p‖ ^ 2 < -t * ⟪p, L x - p⟫ := by nlinarith
    nlinarith
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at hinner_nonneg
  linarith

/-- Core algebraic lower bound from Section 2: for all $z_1, z_2 \in \mathbb{U}$, $|x| \le 1$, and
$R \ge 1$,
$\frac{2R - 1}{2}\, \mathrm{focalRadius}(\mathbb{U}, z_1, z_2) \le
|(2R - 1) - (R - 1)(\bar{x} z_1 + x \bar{z}_2) - z_1 \bar{z}_2|$. -/
theorem main_algebraic_bound {z₁ z₂ x : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1)
    (hx : x ∈ closedBall (0 : ℂ) 1) {R : ℝ} (hR : 1 ≤ R) :
    ((2 * R - 1) / 2) * focalRadius (ball (0 : ℂ) 1) z₁ z₂ ≤
      ‖(2 * (R : ℂ) - 1) - ((R : ℂ) - 1) * (conj x * z₁ + x * conj z₂) - z₁ * conj z₂‖ := by
  obtain ⟨ψ, -, hψ, -⟩ := exists_contact_angle_unitDisk hz₁ hz₂
  set ζ₁ : ℂ := 1 - Complex.exp (-Complex.I * ψ) * z₁
  set ζ₂b : ℂ := 1 - Complex.exp (Complex.I * ψ) * conj z₂
  set p : ℂ := 2 - Complex.exp (-Complex.I * ψ) * z₁ - Complex.exp (Complex.I * ψ) * conj z₂
  have hp_eq : p = ζ₁ + ζ₂b := by simp only [p, ζ₁, ζ₂b]; ring
  obtain ⟨hp_rad, hp_pos, hp_le2, hsupp⟩ := ellipse_supporting_halfPlane hz₁ hz₂ hψ
  obtain ⟨-, hnorm_sum, -⟩ := same_direction_at_unitDisk_contact hz₁ hz₂ hψ
  have hp_norm_sum : ‖p‖ = ‖ζ₁‖ + ‖ζ₂b‖ := by rw [hp_eq]; exact hnorm_sum
  have h1z : (1 : ℂ) - z₁ * conj z₂ = p - ζ₁ * ζ₂b := by
    have hexp : Complex.exp (-Complex.I * ψ) * Complex.exp (Complex.I * ψ) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    calc (1 : ℂ) - z₁ * conj z₂
        = 1 - (Complex.exp (-Complex.I * ψ) * Complex.exp (Complex.I * ψ)) * (z₁ * conj z₂) := by
            rw [hexp, one_mul]
      _ = p - ζ₁ * ζ₂b := by simp only [p, ζ₁, ζ₂b]; ring
  set D : ℝ := 2 * R - 1
  have hD_pos : 0 < D := by linarith
  have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  set A : ℂ := (((R - 1) / D : ℝ) : ℂ) * (2 - conj x * z₁ - x * conj z₂) +
    ((1 / D : ℝ) : ℂ) * p
  set B : ℂ := ((1 / D : ℝ) : ℂ) * (ζ₁ * ζ₂b)
  have hAB : (D : ℂ) * (A - B) =
      (2 * (R : ℂ) - 1) - ((R : ℂ) - 1) * (conj x * z₁ + x * conj z₂) - z₁ * conj z₂ := by
    have h1 : (D : ℂ) * A = ((R - 1 : ℝ) : ℂ) * (2 - conj x * z₁ - x * conj z₂) + p := by
      simp only [A]; push_cast; field_simp [hDC]
    have h2 : (D : ℂ) * B = ζ₁ * ζ₂b := by simp only [B]; push_cast; field_simp [hDC]
    calc (D : ℂ) * (A - B) = ((R - 1 : ℝ) : ℂ) * (2 - conj x * z₁ - x * conj z₂) +
            (p - ζ₁ * ζ₂b) := by rw [mul_sub, h1, h2]; ring
      _ = (2 * (R : ℂ) - 1) - ((R : ℂ) - 1) * (conj x * z₁ + x * conj z₂) - z₁ * conj z₂ := by
            rw [← h1z]; push_cast; ring
  have hA_ge : R * ‖p‖ / D ≤ ‖A‖ := by
    have hinnerA : ⟪A, p⟫ = ((R - 1) / D) * ⟪2 - conj x * z₁ - x * conj z₂, p⟫ +
        (1 / D) * ‖p‖ ^ 2 := by
      simp only [A, ← Complex.real_smul, inner_add_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq]
    have hge_inner : (R / D) * ‖p‖ ^ 2 ≤ ⟪A, p⟫ := by
      have h1 := mul_le_mul_of_nonneg_left (hsupp x hx) (div_nonneg (sub_nonneg.mpr hR) hD_pos.le)
      have h2 : ((R - 1) / D) * ‖p‖ ^ 2 + (1 / D) * ‖p‖ ^ 2 = (R / D) * ‖p‖ ^ 2 := by ring
      linarith
    have hcs : (R * ‖p‖ / D) * ‖p‖ ≤ ‖A‖ * ‖p‖ := by
      calc (R * ‖p‖ / D) * ‖p‖ = (R / D) * ‖p‖ ^ 2 := by ring
        _ ≤ ‖A‖ * ‖p‖ := hge_inner.trans (real_inner_le_norm A p)
    exact (mul_le_mul_iff_left₀ hp_pos).mp hcs
  have hB_le : ‖B‖ ≤ ‖p‖ / (2 * D) := by
    have hamgm : 4 * (‖ζ₁‖ * ‖ζ₂b‖) ≤ ‖p‖ ^ 2 := by
      rw [hp_norm_sum]; nlinarith [sq_nonneg (‖ζ₁‖ - ‖ζ₂b‖)]
    have hprod : ‖ζ₁ * ζ₂b‖ ≤ ‖p‖ / 2 := by rw [norm_mul]; nlinarith [norm_nonneg p]
    have hB_norm : ‖B‖ = (1 / D) * ‖ζ₁ * ζ₂b‖ := by
      rw [show B = ((1 / D : ℝ) : ℂ) * (ζ₁ * ζ₂b) from rfl, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hB_norm]
    calc (1 / D) * ‖ζ₁ * ζ₂b‖ ≤ (1 / D) * (‖p‖ / 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = ‖p‖ / (2 * D) := by field_simp [hD_pos.ne']
  have hAB_ge : ‖p‖ / 2 ≤ ‖A - B‖ := by
    have htri : ‖A‖ - ‖B‖ ≤ ‖A - B‖ := norm_sub_norm_le A B
    have hdiff : R * ‖p‖ / D - ‖p‖ / (2 * D) = ‖p‖ / 2 := by
      field_simp [hD_pos.ne']
      simp only [D]
      ring
    linarith
  rw [← hp_rad, ← hAB, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD_pos.le]
  calc ((2 * R - 1) / 2) * ‖p‖ = D * (‖p‖ / 2) := by simp only [D]; ring
    _ ≤ D * ‖A - B‖ := mul_le_mul_of_nonneg_left hAB_ge hD_pos.le

end AlgebraicCore

/-! ### Preimage Analysis and Exact Contact-Angle Distortion Bounds -/

section PreimageAnalysis

private theorem moebiusDisk_supportingHalfPlane_numerator {a φ θ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hθ : Complex.exp (Complex.I * θ) = moebiusDisk (-a) (Complex.exp (Complex.I * φ))) (z : ℂ) :
    ((1 + z * (a : ℂ) - Complex.exp (-Complex.I * φ) * (z + (a : ℂ))) *
        conj (1 + z * (a : ℂ))).re =
      (1 - a ^ 2) * (1 - (Complex.exp (-Complex.I * θ) * z).re) +
        a * (a - Real.cos φ) * ‖z - Complex.exp (Complex.I * θ)‖ ^ 2 := by
  set eφ : ℂ := Complex.exp (Complex.I * φ)
  set eφ' : ℂ := Complex.exp (-Complex.I * φ)
  set eθ : ℂ := Complex.exp (Complex.I * θ)
  set eθ' : ℂ := Complex.exp (-Complex.I * θ)
  have heφ_conj : conj eφ = eφ' := by
    simp only [eφ, eφ', ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have heφ'_conj : conj eφ' = eφ := by
    simp only [eφ, eφ', ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      neg_neg]
  have heθ_conj : conj eθ = eθ' := by
    simp only [eθ, eθ', ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have heφ_mul : eφ' * eφ = 1 := by
    simp only [eφ', eφ, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have heφ'_re : eφ'.re = Real.cos φ := by
    simp only [eφ']
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hden_ne : (1 : ℂ) - (a : ℂ) * eφ' ≠ 0 := by
    have h1 := moebiusDisk_denom_ne_zero (a := -a) (z := eφ')
      (by rw [abs_neg, abs_of_nonneg ha0]; exact ha1)
      (by rw [← heφ_conj, Complex.norm_conj]; exact (Complex.norm_exp_I_mul_ofReal φ).le)
    simpa [mul_neg, mul_comm, sub_eq_add_neg] using h1
  have heθ'_eq : eθ' = (eφ' - (a : ℂ)) / (1 - (a : ℂ) * eφ') := by
    rw [← heθ_conj, hθ, moebiusDisk_def]
    simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_ofReal, heφ_conj]
    push_cast; ring
  have hprod_den : (1 - (a : ℂ) * eφ) * (1 - (a : ℂ) * eφ') =
      ((1 - 2 * a * Real.cos φ + a ^ 2 : ℝ) : ℂ) := by
    have hadd : eφ + eφ' = ((2 * Real.cos φ : ℝ) : ℂ) := by
      rw [← heφ_conj, Complex.add_conj]
      rw [show eφ.re = Real.cos φ by rw [← heφ'_re, ← heφ_conj, Complex.conj_re]]
    calc (1 - (a : ℂ) * eφ) * (1 - (a : ℂ) * eφ')
        = 1 - (a : ℂ) * (eφ + eφ') + (a : ℂ) ^ 2 * (eφ' * eφ) := by ring
      _ = ((1 - 2 * a * Real.cos φ + a ^ 2 : ℝ) : ℂ) := by rw [hadd, heφ_mul]; push_cast; ring
  have hcoef_z : ((a : ℂ) - eφ') + (a : ℂ) * (1 - (a : ℂ) * eφ) =
      -((1 - 2 * a * Real.cos φ + a ^ 2 : ℝ) : ℂ) * eθ' := by
    rw [← hprod_den, heθ'_eq]
    have hcancel : (1 - (a : ℂ) * eφ) * (1 - (a : ℂ) * eφ') *
        ((eφ' - (a : ℂ)) / (1 - (a : ℂ) * eφ')) = (1 - (a : ℂ) * eφ) * (eφ' - (a : ℂ)) := by
      field_simp [hden_ne]
    calc ((a : ℂ) - eφ') + (a : ℂ) * (1 - (a : ℂ) * eφ)
        = (a : ℂ) * (eφ' * eφ) - eφ' + (a : ℂ) - (a : ℂ) ^ 2 * eφ := by rw [heφ_mul]; ring
      _ = -((1 - (a : ℂ) * eφ) * (eφ' - (a : ℂ))) := by ring
      _ = -((1 - (a : ℂ) * eφ) * (1 - (a : ℂ) * eφ')) *
            ((eφ' - (a : ℂ)) / (1 - (a : ℂ) * eφ')) := by rw [← hcancel]; ring
  have hL_exp : ((1 + z * (a : ℂ) - eφ' * (z + (a : ℂ))) * conj (1 + z * (a : ℂ))).re =
      (1 - a * Real.cos φ) + a * (a - Real.cos φ) * ‖z‖ ^ 2 -
        (1 - 2 * a * Real.cos φ + a ^ 2) * (eθ' * z).re := by
    have hconj_den : conj (1 + z * (a : ℂ)) = 1 + (a : ℂ) * conj z := by
      simp [map_add, map_mul, mul_comm]
    have hexpand : (1 + z * (a : ℂ) - eφ' * (z + (a : ℂ))) * conj (1 + z * (a : ℂ)) =
        (1 - (a : ℂ) * eφ') + (a : ℂ) * ((a : ℂ) - eφ') * (z * conj z) +
          (((a : ℂ) - eφ') * z + (a : ℂ) * (1 - (a : ℂ) * eφ') * conj z) := by
      rw [hconj_den]; ring
    rw [hexpand, Complex.add_re, Complex.add_re, Complex.add_re]
    have hterm1 : (1 - (a : ℂ) * eφ').re = 1 - a * Real.cos φ := by simp [heφ'_re]
    have hterm2 : ((a : ℂ) * ((a : ℂ) - eφ') * (z * conj z)).re =
        a * (a - Real.cos φ) * ‖z‖ ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, mul_comm _ (((‖z‖ ^ 2 : ℝ) : ℂ)),
        Complex.re_ofReal_mul]
      simp [heφ'_re]; ring
    have hterm3 : (((a : ℂ) - eφ') * z).re + ((a : ℂ) * (1 - (a : ℂ) * eφ') * conj z).re =
        -(1 - 2 * a * Real.cos φ + a ^ 2) * (eθ' * z).re := by
      have hconj_swap : ((a : ℂ) * (1 - (a : ℂ) * eφ') * conj z).re =
          ((a : ℂ) * (1 - (a : ℂ) * eφ) * z).re := by
        rw [← Complex.conj_re ((a : ℂ) * (1 - (a : ℂ) * eφ') * conj z)]
        simp only [map_mul, map_sub, map_one, Complex.conj_ofReal, heφ'_conj,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [hconj_swap, ← Complex.add_re, ← add_mul, hcoef_z, neg_mul, neg_mul, Complex.neg_re,
        mul_assoc, Complex.re_ofReal_mul]
      ring
    linarith
  have hnorm_sub : ‖z - eθ‖ ^ 2 = ‖z‖ ^ 2 - 2 * (eθ' * z).re + 1 := by
    have hinner : ⟪z, eθ⟫ = (eθ' * z).re := by
      rw [real_inner_comm, Complex.inner, heθ_conj, mul_comm]
    rw [norm_sub_sq_real, hinner, Complex.norm_exp_I_mul_ofReal θ]; ring
  rw [hL_exp, hnorm_sub]; ring

private theorem moebiusDisk_mem_supportingHalfPlane_iff {a φ : ℝ} {z : ℂ}
    (hden : (1 : ℂ) + z * (a : ℂ) ≠ 0) :
    moebiusDisk a z ∈ supportingHalfPlane φ ↔
      0 < ((1 + z * (a : ℂ) - Complex.exp (-Complex.I * φ) * (z + (a : ℂ))) *
        conj (1 + z * (a : ℂ))).re := by
  rw [mem_supportingHalfPlane_iff, moebiusDisk_def]
  have hpos : 0 < ‖(1 : ℂ) + z * (a : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have hrew : 1 - Complex.exp (-Complex.I * φ) * ((z + (a : ℂ)) / (1 + z * (a : ℂ))) =
      ((1 + z * (a : ℂ) - Complex.exp (-Complex.I * φ) * (z + (a : ℂ))) *
        conj (1 + z * (a : ℂ))) / ((‖(1 : ℂ) + z * (a : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ((‖(1 : ℂ) + z * (a : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        (1 + z * (a : ℂ)) * conj (1 + z * (a : ℂ)) := by rw [Complex.mul_conj']; push_cast; rfl
    have hconj_ne : conj ((1 : ℂ) + z * (a : ℂ)) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hden
    rw [hsq]
    field_simp [hden, hconj_ne]
  rw [hrew, Complex.div_ofReal_re]
  exact div_pos_iff_of_pos_right hpos

private theorem moebiusDisk_comp_neg_of_denom_ne_zero {a : ℝ} (ha : 1 - a ^ 2 ≠ 0) {z : ℂ}
    (hden : (1 : ℂ) + z * (a : ℂ) ≠ 0) :
    (1 : ℂ) + moebiusDisk a z * ((-a : ℝ) : ℂ) ≠ 0 ∧ moebiusDisk (-a) (moebiusDisk a z) = z := by
  have ha1C : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast ha
  have h2 : (1 : ℂ) + moebiusDisk a z * ((-a : ℝ) : ℂ) =
      (1 - (a : ℂ) ^ 2) / (1 + z * (a : ℂ)) := by
    rw [moebiusDisk_def]; push_cast; field_simp [hden]; ring
  refine ⟨by rw [h2]; exact div_ne_zero ha1C hden, ?_⟩
  have h1 : moebiusDisk a z + ((-a : ℝ) : ℂ) = z * (1 - (a : ℂ) ^ 2) / (1 + z * (a : ℂ)) := by
    rw [moebiusDisk_def]; push_cast; field_simp [hden]; ring
  rw [moebiusDisk_def, h1, h2]
  field_simp [hden, ha1C]

/-- Case `(a)` of Section 2: when the contact angle $\phi$ of $f(z_1), f(z_2)$ satisfies
$\cos \phi \le a$, the preimage $f^{-1}(\mathbb{H}_\phi)$ contains $\mathbb{H}_\theta$, giving the
contraction bound $s_{\mathbb{U}}(f(z_1), f(z_2)) \le s_{\mathbb{U}}(z_1, z_2)$. -/
theorem moebiusDisk_case_a {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) {φ : ℝ}
    (hφ : IsFocalEllipseContact (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂)
      (Complex.exp (Complex.I * φ))) (hcos : Real.cos φ ≤ a) :
    Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ≤
      Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ := by
  have ha_abs : |a| < 1 := by rwa [abs_of_nonneg ha0]
  have hbd : (frontier (ball (0 : ℂ) 1)).Nonempty :=
    ⟨1, by rw [frontier_ball 0 one_ne_zero]; simp⟩
  obtain ⟨θ, -, hθ, -⟩ := exists_angle_moebiusDisk_exp ha_abs φ
  have hnum_pos : ∀ z ∈ supportingHalfPlane θ,
      0 < ((1 + z * (a : ℂ) - Complex.exp (-Complex.I * φ) * (z + (a : ℂ))) *
        conj (1 + z * (a : ℂ))).re := by
    intro z hz
    rw [moebiusDisk_supportingHalfPlane_numerator ha0 ha1 hθ z]
    have hz_pos : 0 < 1 - (Complex.exp (-Complex.I * θ) * z).re := by
      simpa [mem_supportingHalfPlane_iff] using hz
    have h1 : 0 < (1 - a ^ 2) * (1 - (Complex.exp (-Complex.I * θ) * z).re) :=
      mul_pos (by nlinarith) hz_pos
    have h2 : 0 ≤ a * (a - Real.cos φ) * ‖z - Complex.exp (Complex.I * θ)‖ ^ 2 :=
      mul_nonneg (mul_nonneg ha0 (by linarith)) (sq_nonneg _)
    linarith
  have hden_ne : ∀ z ∈ supportingHalfPlane θ, (1 : ℂ) + z * (a : ℂ) ≠ 0 := by
    intro z hz hzero
    have hpos := hnum_pos z hz
    rw [hzero, map_zero, mul_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hmaps : MapsTo (moebiusDisk a) (supportingHalfPlane θ) (supportingHalfPlane φ) :=
    fun z hz ↦ (moebiusDisk_mem_supportingHalfPlane_iff (hden_ne z hz)).mpr (hnum_pos z hz)
  have hdiff : DifferentiableOn ℂ (moebiusDisk a) (supportingHalfPlane θ) := by
    rw [show moebiusDisk a = fun z ↦ (z + (a : ℂ)) / (1 + z * (a : ℂ)) from
      funext (moebiusDisk_def a)]
    exact DifferentiableOn.div (differentiableOn_id.add (differentiableOn_const _))
      ((differentiableOn_const _).add (differentiableOn_id.mul (differentiableOn_const _)))
      hden_ne
  have hHθ := isHyperbolicDomain_supportingHalfPlane θ
  have hHφ := isHyperbolicDomain_supportingHalfPlane φ
  have hz₁θ : z₁ ∈ supportingHalfPlane θ := ball_subset_supportingHalfPlane θ hz₁
  have hd_le := Complex.domainHyperbolicDist_map_le hHθ.isHyperbolicOpen hHφ.isHyperbolicOpen
    hdiff hmaps hz₁θ z₂
  have hd_ne_top : Complex.domainHyperbolicDist (supportingHalfPlane θ) z₁ z₂ ≠ ⊤ := by
    rw [Complex.domainHyperbolicDist_ne_top_iff hHθ.isHyperbolicOpen]
    exact ⟨hz₁θ, by
      rw [hHθ.isPreconnected.connectedComponentIn hz₁θ]
      exact ball_subset_supportingHalfPlane θ hz₂⟩
  have htanh_le := tanh_mono
    (div_le_div_of_nonneg_right (ENNReal.toReal_mono hd_ne_top hd_le) (by norm_num : (0 : ℝ) ≤ 2))
  rw [triangularRatio_eq_tanh_half_contactHalfPlane isOpen_ball (convex_ball (0 : ℂ) 1) hbd
    (moebiusDisk_mem_ball ha_abs hz₁) (moebiusDisk_mem_ball ha_abs hz₂) hφ
    (supportingHalfPlane_isSupportingHalfPlaneAt φ)]
  exact htanh_le.trans (tanh_half_supportingHalfPlane_le_triangularRatio_ball θ hz₁ hz₂)

/-- Case `(b)` of Section 2: when $0 < a < 1$ and the contact angle $\phi$ of $f(z_1), f(z_2)$
satisfies $a < \cos \phi$, the preimage $f^{-1}(\mathbb{H}_\phi)$ is an open disk $B(z_0, R)$
internally tangent to $\partial\mathbb{U}$ at $e^{i\theta}$, yielding the sharp contact-angle bound
$s_{\mathbb{U}}(f(z_1), f(z_2)) \le \left(1 + a \frac{\cos\phi - a}{1 - a\cos\phi}\right)
s_{\mathbb{U}}(z_1, z_2)$. -/
theorem moebiusDisk_case_b {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) {φ : ℝ}
    (hφ : IsFocalEllipseContact (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂)
      (Complex.exp (Complex.I * φ))) (hcos : a < Real.cos φ) :
    Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ≤
      (1 + a * (Real.cos φ - a) / (1 - a * Real.cos φ)) *
        Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ := by
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  have hbd : (frontier (ball (0 : ℂ) 1)).Nonempty :=
    ⟨1, by rw [frontier_ball 0 one_ne_zero]; simp⟩
  obtain ⟨θ, -, hθ, -⟩ := exists_angle_moebiusDisk_exp ha_abs φ
  set eθ : ℂ := Complex.exp (Complex.I * θ)
  set eθ' : ℂ := Complex.exp (-Complex.I * θ)
  have heθ_norm : ‖eθ‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have heθ_conj : conj eθ = eθ' := by
    simp only [eθ, eθ', ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have heθ_mul : eθ * eθ' = 1 := by
    simp only [eθ, eθ', ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have h1ma2 : 0 < 1 - a ^ 2 := by nlinarith
  have hca_pos : 0 < a * (Real.cos φ - a) := mul_pos ha0 (by linarith)
  set R : ℝ := (1 - a ^ 2) / (2 * a * (Real.cos φ - a))
  have hR_gt1 : 1 < R := by
    rw [show R = (1 - a ^ 2) / (2 * a * (Real.cos φ - a)) from rfl, lt_div_iff₀ (by linarith)]
    nlinarith [Real.cos_le_one φ]
  have hR_pos : 0 < R := by linarith
  have h2R1_pos : 0 < 2 * R - 1 := by linarith
  have h1mac_pos : 0 < 1 - a * Real.cos φ := by nlinarith [Real.cos_le_one φ]
  have hratio : 2 * R / (2 * R - 1) = 1 + a * (Real.cos φ - a) / (1 - a * Real.cos φ) := by
    have h2R : 2 * R = (1 - a ^ 2) / (a * (Real.cos φ - a)) := by
      simp only [R]; field_simp [hca_pos.ne']
    have h2R1 : 2 * R - 1 = (1 - a * Real.cos φ) / (a * (Real.cos φ - a)) := by
      rw [h2R]; field_simp [hca_pos.ne']; ring
    rw [h2R1, h2R]; field_simp [hca_pos.ne', h1mac_pos.ne']; ring
  set z₀ : ℂ := -((R - 1 : ℝ) : ℂ) * eθ
  have hnum_ball : ∀ z : ℂ,
      ((1 + z * (a : ℂ) - Complex.exp (-Complex.I * φ) * (z + (a : ℂ))) *
        conj (1 + z * (a : ℂ))).re =
      a * (Real.cos φ - a) * (R ^ 2 - ‖z - z₀‖ ^ 2) := by
    intro z
    rw [moebiusDisk_supportingHalfPlane_numerator ha0.le ha1 hθ z]
    have hzz₀ : z - z₀ = (z - eθ) + R • eθ := by
      simp only [z₀, Complex.real_smul]; push_cast; ring
    have hinner : ⟪z, eθ⟫ = (eθ' * z).re := by
      rw [real_inner_comm, Complex.inner, heθ_conj, mul_comm]
    have hnorm_sq : ‖z - z₀‖ ^ 2 = ‖z - eθ‖ ^ 2 + 2 * R * ((eθ' * z).re - 1) + R ^ 2 := by
      rw [hzz₀, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hR_pos.le,
        heθ_norm, mul_one, inner_sub_left, real_inner_self_eq_norm_sq, heθ_norm, hinner]
      ring
    have hRmul : a * (Real.cos φ - a) * (2 * R) = 1 - a ^ 2 := by
      simp only [R]; field_simp [hca_pos.ne']
    rw [hnorm_sq]
    linear_combination -hRmul * (1 - (eθ' * z).re)
  have hball_iff : ∀ z : ℂ, z ∈ ball z₀ R ↔
      0 < ((1 + z * (a : ℂ) - Complex.exp (-Complex.I * φ) * (z + (a : ℂ))) *
        conj (1 + z * (a : ℂ))).re := by
    intro z
    rw [hnum_ball z, mem_ball, dist_eq_norm, mul_pos_iff_of_pos_left hca_pos, sub_pos]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (z - z₀)], fun h ↦ by nlinarith [norm_nonneg (z - z₀)]⟩
  have hden_ball : ∀ z ∈ ball z₀ R, (1 : ℂ) + z * (a : ℂ) ≠ 0 := by
    intro z hz hzero
    have hpos := (hball_iff z).mp hz
    rw [hzero, map_zero, mul_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hden_inv : ∀ w ∈ supportingHalfPlane φ, (1 : ℂ) + w * ((-a : ℝ) : ℂ) ≠ 0 := by
    intro w hw hzero
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
    have hw_eq : w = (a⁻¹ : ℝ) := by
      push_cast at hzero
      have h1 : w * (a : ℂ) = 1 := by linear_combination -hzero
      calc w = w * (a : ℂ) * (a : ℂ)⁻¹ := (mul_inv_cancel_right₀ haC w).symm
        _ = ((a⁻¹ : ℝ) : ℂ) := by rw [h1]; push_cast; ring
    have hw_pos := (mem_supportingHalfPlane_iff φ w).mp hw
    have hre : (1 - Complex.exp (-Complex.I * φ) * w).re = (a - Real.cos φ) / a := by
      rw [hw_eq, Complex.sub_re, Complex.one_re, mul_comm, Complex.re_ofReal_mul]
      have heφ' : (Complex.exp (-Complex.I * φ)).re = Real.cos φ := by
        rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rw [heφ']; field_simp [ha0.ne']
    rw [hre] at hw_pos
    linarith [(div_pos_iff_of_pos_right ha0).mp hw_pos]
  have hbij : BijOn (moebiusDisk a) (ball z₀ R) (supportingHalfPlane φ) := by
    refine ⟨fun z hz ↦ (moebiusDisk_mem_supportingHalfPlane_iff (hden_ball z hz)).mpr
        ((hball_iff z).mp hz),
      fun z₁ hz₁' z₂ hz₂' heq ↦ by
        rw [← (moebiusDisk_comp_neg_of_denom_ne_zero h1ma2.ne' (hden_ball z₁ hz₁')).2,
          ← (moebiusDisk_comp_neg_of_denom_ne_zero h1ma2.ne' (hden_ball z₂ hz₂')).2, heq],
      fun w hw ↦ ?_⟩
    have hneg_sq : 1 - (-a) ^ 2 ≠ 0 := by simpa using h1ma2.ne'
    obtain ⟨hden_z, hfz⟩ := moebiusDisk_comp_neg_of_denom_ne_zero hneg_sq (hden_inv w hw)
    rw [neg_neg] at hden_z hfz
    exact ⟨moebiusDisk (-a) w, (hball_iff _).mpr
      ((moebiusDisk_mem_supportingHalfPlane_iff hden_z).mp (hfz.symm ▸ hw)), hfz⟩
  have hdiff : DifferentiableOn ℂ (moebiusDisk a) (ball z₀ R) := by
    rw [show moebiusDisk a = fun z ↦ (z + (a : ℂ)) / (1 + z * (a : ℂ)) from
      funext (moebiusDisk_def a)]
    exact DifferentiableOn.div (differentiableOn_id.add (differentiableOn_const _))
      ((differentiableOn_const _).add (differentiableOn_id.mul (differentiableOn_const _)))
      hden_ball
  have hsub_ball : ball (0 : ℂ) 1 ⊆ ball z₀ R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_eq_norm]
    have hz₀_norm : ‖z₀‖ = R - 1 := by
      simp only [z₀, norm_mul, norm_neg, Complex.norm_real, heθ_norm, mul_one]
      exact Real.norm_of_nonneg (by linarith)
    calc ‖z - z₀‖ ≤ ‖z‖ + ‖z₀‖ := norm_sub_le z z₀
      _ < 1 + (R - 1) := by linarith
      _ = R := by ring
  have hz₁B : z₁ ∈ ball z₀ R := hsub_ball hz₁
  have hz₂B : z₂ ∈ ball z₀ R := hsub_ball hz₂
  rw [triangularRatio_eq_tanh_half_contactHalfPlane isOpen_ball (convex_ball (0 : ℂ) 1) hbd
    (moebiusDisk_mem_ball ha_abs hz₁) (moebiusDisk_mem_ball ha_abs hz₂) hφ
    (supportingHalfPlane_isSupportingHalfPlaneAt φ),
    Complex.domainHyperbolicDist_biholomorph (Complex.isHyperbolicDomain_ball hR_pos)
      (isHyperbolicDomain_supportingHalfPlane φ) hdiff hbij hz₁B hz₂B,
    Complex.tanh_half_domainHyperbolicDist_ball hR_pos hz₁B hz₂B]
  have hden_alg : (R : ℂ) ^ 2 - (z₁ - z₀) * conj (z₂ - z₀) =
      (2 * (R : ℂ) - 1) - ((R : ℂ) - 1) * (conj eθ * z₁ + eθ * conj z₂) - z₁ * conj z₂ := by
    have hcz₀ : conj z₀ = -((R - 1 : ℝ) : ℂ) * eθ' := by
      simp only [z₀, map_mul, map_neg, Complex.conj_ofReal, heθ_conj]
    rw [map_sub, hcz₀, heθ_conj]
    calc (R : ℂ) ^ 2 - (z₁ - -((R - 1 : ℝ) : ℂ) * eθ) * (conj z₂ - -((R - 1 : ℝ) : ℂ) * eθ')
        = (R : ℂ) ^ 2 - (((R - 1 : ℝ) : ℂ) ^ 2 * (eθ * eθ')) -
            ((R - 1 : ℝ) : ℂ) * (eθ' * z₁ + eθ * conj z₂) - z₁ * conj z₂ := by ring
      _ = (2 * (R : ℂ) - 1) - ((R : ℂ) - 1) * (eθ' * z₁ + eθ * conj z₂) - z₁ * conj z₂ := by
            rw [heθ_mul, mul_one]; push_cast; ring
  rw [hden_alg]
  have hbound := main_algebraic_bound hz₁ hz₂
    (by rw [mem_closedBall_zero_iff]; exact heθ_norm.le) hR_gt1.le
  have hm_pos : 0 < focalRadius (ball (0 : ℂ) 1) z₁ z₂ := lt_of_le_of_lt (norm_nonneg _)
    (norm_sub_lt_focalRadius isOpen_ball (convex_ball (0 : ℂ) 1) hbd hz₁ hz₂)
  have htri_eq : Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ =
      ‖z₁ - z₂‖ / focalRadius (ball (0 : ℂ) 1) z₁ z₂ := by
    rw [Metric.triangularRatio_def, dist_eq_norm, focalRadius_def]; simp only [dist_eq_norm]
  rw [htri_eq, ← hratio]
  calc R * ‖z₁ - z₂‖ /
        ‖(2 * (R : ℂ) - 1) - ((R : ℂ) - 1) * (conj eθ * z₁ + eθ * conj z₂) - z₁ * conj z₂‖
      ≤ R * ‖z₁ - z₂‖ / (((2 * R - 1) / 2) * focalRadius (ball (0 : ℂ) 1) z₁ z₂) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hbound
    _ = 2 * R / (2 * R - 1) * (‖z₁ - z₂‖ / focalRadius (ball (0 : ℂ) 1) z₁ z₂) := by
        field_simp [h2R1_pos.ne', hm_pos.ne']

/-- Exact contact-angle distortion bound combining Cases `(a)` and `(b)` for every $0 \le a < 1$. -/
theorem contact_angle_distortion_bound {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) {φ : ℝ}
    (hφ : IsFocalEllipseContact (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂)
      (Complex.exp (Complex.I * φ))) :
    (a ≤ Real.cos φ →
      Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ≤
        (1 + a * (Real.cos φ - a) / (1 - a * Real.cos φ)) *
          Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂) ∧
    (Real.cos φ < a →
      Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ≤
        Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂) := by
  refine ⟨fun hge ↦ ?_, fun hlt ↦ moebiusDisk_case_a ha0 ha1 hz₁ hz₂ hφ hlt.le⟩
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp [moebiusDisk_zero_param]
  · rcases eq_or_lt_of_le hge with hcos_eq | hcos_gt
    · rw [← hcos_eq, sub_self, mul_zero, zero_div, add_zero, one_mul]
      exact moebiusDisk_case_a ha_pos.le ha1 hz₁ hz₂ hφ hcos_eq.ge
    · exact moebiusDisk_case_b ha_pos ha1 hz₁ hz₂ hφ hcos_gt

end PreimageAnalysis

/-! ### Main Theorem and Sharpness -/

section MainTheorem

/-- Upper distortion bound of Theorem `\ref{th1}`: for every $0 \le a < 1$ and $z_1, z_2 \in
\mathbb{U}$, $s_{\mathbb{U}}(f(z_1), f(z_2)) \le (1 + a)\, s_{\mathbb{U}}(z_1, z_2)$. -/
theorem theorem_th1_upper {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ≤
      (1 + a) * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ := by
  have ha_abs : |a| < 1 := by rwa [abs_of_nonneg ha0]
  obtain ⟨φ, -, hφ, -⟩ := exists_contact_angle_unitDisk
    (moebiusDisk_mem_ball ha_abs hz₁) (moebiusDisk_mem_ball ha_abs hz₂)
  obtain ⟨hge, hlt⟩ := contact_angle_distortion_bound ha0 ha1 hz₁ hz₂ hφ
  have hs_nonneg := Metric.triangularRatio_nonneg (ball (0 : ℂ) 1) z₁ z₂
  rcases le_or_gt a (Real.cos φ) with hcos | hcos
  · have h1mac : 0 < 1 - a * Real.cos φ := by nlinarith [Real.cos_le_one φ]
    have hfac : 1 + a * (Real.cos φ - a) / (1 - a * Real.cos φ) ≤ 1 + a := by
      have hdiv : (Real.cos φ - a) / (1 - a * Real.cos φ) ≤ 1 := by
        rw [div_le_one h1mac]; nlinarith [Real.cos_le_one φ]
      rw [mul_div_assoc]
      nlinarith [mul_le_mul_of_nonneg_left hdiv ha0]
    exact (hge hcos).trans (mul_le_mul_of_nonneg_right hfac hs_nonneg)
  · exact (hlt hcos).trans (by nlinarith)

/-- Sharpness of Theorem `\ref{th1}`: for every $0 \le a < 1$ and every $C < 1 + a$, there exist
points $z_1, z_2 \in \mathbb{U}$ such that
$C\, s_{\mathbb{U}}(z_1, z_2) < s_{\mathbb{U}}(f(z_1), f(z_2))$. -/
theorem theorem_th1_sharp {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {C : ℝ} (hC : C < 1 + a) :
    ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1,
      C * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ <
        Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) := by
  set t : ℝ := min (1 / 2) ((1 + a - C) / ((1 + a) + |C| + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  have ht_lt1 : t < 1 := by linarith
  have ht_mul : t * ((1 + a) + |C| + 1) ≤ 1 + a - C :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨0, mem_ball_self one_pos, (t : ℂ), by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht_lt1, ?_⟩
  have hs0 : Metric.triangularRatio (ball (0 : ℂ) 1) (0 : ℂ) (t : ℂ) = t / (2 - t) := by
    have h := Metric.triangularRatio_ball_complex_ofReal (x := 0) (y := t)
      (by norm_num) (by rw [abs_of_pos ht_pos]; exact ht_lt1)
    simpa [abs_of_pos ht_pos] using h
  set b : ℝ := (t + a) / (1 + a * t)
  have h1at : 0 < 1 + a * t := by nlinarith
  have hb_nonneg : 0 ≤ b := div_nonneg (by linarith) h1at.le
  have hb_lt1 : b < 1 := by rw [div_lt_one h1at]; nlinarith
  have hab : a < b := by
    rw [lt_div_iff₀ h1at]
    have h1ma2 : 0 < 1 - a ^ 2 := by nlinarith
    nlinarith [mul_pos ht_pos h1ma2]
  have hft : moebiusDisk a (t : ℂ) = (b : ℂ) := by
    rw [moebiusDisk_def]; simp only [b]; push_cast; ring
  have hsf : Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a 0) (moebiusDisk a (t : ℂ)) =
      (1 + a) * t / (2 - (1 - a) * t) := by
    rw [moebiusDisk_zero, hft,
      Metric.triangularRatio_ball_complex_ofReal (by rw [abs_of_nonneg ha0]; exact ha1)
        (by rw [abs_of_nonneg hb_nonneg]; exact hb_lt1),
      abs_of_neg (by linarith), abs_of_nonneg (by linarith)]
    have hnum_eq : -(a - b) = (1 - a) * ((1 + a) * t) / (1 + a * t) := by
      simp only [b]; field_simp [h1at.ne']; ring
    have hden_eq : 2 - (a + b) = (1 - a) * (2 - (1 - a) * t) / (1 + a * t) := by
      simp only [b]; field_simp [h1at.ne']; ring
    have hden2 : 2 - (1 - a) * t ≠ 0 := by nlinarith
    have h1ma : 1 - a ≠ 0 := by linarith
    rw [hnum_eq, hden_eq]
    field_simp [h1at.ne', h1ma, hden2]
  rw [hs0, hsf]
  have h2mt : 0 < 2 - t := by linarith
  have h2mat : 0 < 2 - (1 - a) * t := by nlinarith
  rw [mul_div_assoc', div_lt_div_iff₀ h2mt h2mat]
  have hbound : t * ((1 + a) - C * (1 - a)) < 2 * (1 + a - C) := by
    have h1 : -C * (1 - a) ≤ |C| := by nlinarith [neg_le_abs C, abs_nonneg C]
    nlinarith
  nlinarith

/-- Main theorem (Theorem `\ref{th1}`): for every Möbius automorphism
$f(z) = (z + a)/(1 + a z)$ of the unit disk with $0 \le a < 1$, we have
$s_{\mathbb{U}}(f(z_1), f(z_2)) \le (1 + a)\, s_{\mathbb{U}}(z_1, z_2)$ for all
$z_1, z_2 \in \mathbb{U}$, and the constant $1 + a$ is best possible. -/
theorem theorem_th1 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1,
      Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ≤
        (1 + a) * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂) ∧
    (∀ C : ℝ, C < 1 + a →
      ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1,
        C * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ <
          Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂)) :=
  ⟨fun _ hz₁ _ hz₂ ↦ theorem_th1_upper ha0 ha1 hz₁ hz₂,
    fun _ hC ↦ theorem_th1_sharp ha0 ha1 hC⟩

end MainTheorem

end Papers.arxiv_2605_25779
