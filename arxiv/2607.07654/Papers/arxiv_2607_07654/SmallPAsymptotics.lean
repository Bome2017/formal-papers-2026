module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Balk, "Extra Invariant in
   Magnetohydrodynamics of Planets and Stars", arXiv:2607.07654 (v1),
   https://arxiv.org/abs/2607.07654v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07654.ModifiedInvariant

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Small-$p$ Asymptotics and $q$-Axis Decay of $\tilde\varphi / \omega$

This module formalizes the small zonal wavenumber ($p \to 0$) asymptotic estimates and $q$-axis
decay from Section 3 of Alexander M. Balk,
*Extra Invariant in Magnetohydrodynamics of Planets and Stars* (`arXiv:2607.07654v1`):

- `modifiedExtraKernel_small_p_asymptotic`: $\tilde\varphi(p, q) = O(p^3)$ globally in $p$ for
  every $q \neq 0$.
- `mhdExtraKernel_small_p_asymptotic`: $\varphi(p, q) =
  \frac{2 \mathsf{m} \sqrt{3\alpha}\, p}{1 + \mathsf{m}^2 q^2} + O(p^3)$.
- `extraPerEnergyRatio_q_axis_tendsto_zero`: $\tilde\varphi(p, q) / \omega_{\mathrm{Pade}}(p, q)
  = O(p^2) \to 0$ as $p \to 0$ along fixed $q \neq 0$, permitting
  large-scale energy accumulation along the $q$-axis ($|p| \ll |q|$).

## Source correspondence

- `adiabatic3.tex`:
  - `\label{phiAsy}`, `\label{tildePhi}` (Section 3)
  - `\label{fig:ContourPlot}` (Section 3)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07654

private lemma arctan_sub_self_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - Real.arctan t ∧ t - Real.arctan t ≤ t ^ 3 / 3 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · refine ⟨?_, ?_⟩
    · let g : ℝ → ℝ := fun x ↦ x - Real.arctan x
      let g' : ℝ → ℝ := fun x ↦ x ^ 2 / (1 + x ^ 2)
      have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦
        ((hasDerivAt_id x).sub (hasDerivAt_id x).arctan).congr_deriv <| by
          dsimp only [g', id_eq]; field_simp [show 1 + x ^ 2 ≠ 0 by positivity]; ring
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hpos
        (continuous_id.sub Real.continuous_arctan).continuousOn (fun x _ ↦ hderiv x)
      have hg0 : g 0 = 0 := by simp [g]
      have hgp : 0 ≤ g' c := by dsimp only [g']; positivity
      rw [hc_eq, hg0, sub_zero, sub_zero] at hgp
      exact (div_nonneg_iff.1 hgp).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    · let h : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - (x - Real.arctan x)
      let h' : ℝ → ℝ := fun x ↦ x ^ 4 / (1 + x ^ 2)
      have hcont : Continuous h :=
        ((continuous_id.pow 3).div_const 3).sub (continuous_id.sub Real.continuous_arctan)
      have hderiv : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x ↦
        ((((hasDerivAt_id x).pow 3).div_const 3).sub
          ((hasDerivAt_id x).sub (hasDerivAt_id x).arctan)).congr_deriv <| by
            dsimp only [h', id_eq]; field_simp [show 1 + x ^ 2 ≠ 0 by positivity]; ring
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        exists_hasDerivAt_eq_slope h h' hpos hcont.continuousOn (fun x _ ↦ hderiv x)
      have hh0 : h 0 = 0 := by simp [h]
      have hhp : 0 ≤ h' c := by dsimp only [h']; positivity
      rw [hc_eq, hh0, sub_zero, sub_zero] at hhp
      have hnonneg : 0 ≤ h t := (div_nonneg_iff.1 hhp).elim (fun h1 ↦ h1.1) (fun h1 ↦ by linarith)
      dsimp only [h] at hnonneg; linarith

private lemma arctan_sub_self_abs_le (u : ℝ) : |Real.arctan u - u| ≤ |u| ^ 3 / 3 := by
  rcases le_total 0 u with hu | hu
  · obtain ⟨h1, h2⟩ := arctan_sub_self_nonneg hu
    rw [abs_of_nonneg hu, abs_sub_comm, abs_of_nonneg h1]
    exact h2
  · obtain ⟨h1, h2⟩ := arctan_sub_self_nonneg (neg_nonneg.2 hu)
    rw [abs_of_nonpos hu, show Real.arctan u - u = (-u) - Real.arctan (-u) by
      rw [Real.arctan_neg]; ring, abs_of_nonneg h1]
    exact h2

private lemma abs_arctan_sub_arctan_le_pi (a b : ℝ) :
    |Real.arctan a - Real.arctan b| ≤ Real.pi := by
  have ha := Real.arctan_lt_pi_div_two a
  have ha' := Real.neg_pi_div_two_lt_arctan a
  have hb := Real.arctan_lt_pi_div_two b
  have hb' := Real.neg_pi_div_two_lt_arctan b
  rw [abs_le]; constructor <;> linarith

/-- Small-$p$ bound: for any nonzero meridional wavenumber $q \neq 0$,
the modified extra-invariant kernel satisfies $\tilde\varphi(p, q) = O(p^3)$ globally in
$p \in \mathbb{R}$. -/
theorem modifiedExtraKernel_small_p_asymptotic {f β A c : ℝ}
    (hf : f ≠ 0) (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) {q : ℝ} (hq : q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ,
      |modifiedExtraKernel f β A c p q| ≤ C * |p| ^ 3 := by
  have hm_ne : magRossbyRadius f β A c ≠ 0 := magRossbyRadius_ne_zero hf hβ hA hc
  have hm_pos : 0 < |magRossbyRadius f β A c| := abs_pos.2 hm_ne
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  have hq_pos : 0 < |q| := abs_pos.2 hq
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  obtain ⟨m, hm_eq⟩ : ∃ m : ℝ, m = magRossbyRadius f β A c := ⟨_, rfl⟩
  have hm_ne' : m ≠ 0 := by rw [hm_eq]; exact hm_ne
  obtain ⟨α, hα_eq⟩ : ∃ α : ℝ, α = anisotropyRatio A c := ⟨_, rfl⟩
  have hα_pos' : 0 < α := by rw [hα_eq]; exact hα_pos
  obtain ⟨s3α, hs_eq⟩ : ∃ s3α : ℝ, s3α = Real.sqrt (3 * α) := ⟨_, rfl⟩
  have hs_pos : 0 < s3α := by rw [hs_eq]; exact Real.sqrt_pos.2 (by positivity)
  have hs_sq : s3α ^ 2 = 3 * α := by rw [hs_eq]; exact Real.sq_sqrt (by positivity)
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = min |q| (|q| / (2 * s3α)) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_eq]; exact lt_min hq_pos (by positivity)
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ,
      C = (16 * |m| * s3α) ^ 3 / 3 + 32 * |m| * α * s3α / q ^ 2 +
        Real.pi / δ ^ 3 + 2 * |m| * s3α / δ ^ 2 + 1 := ⟨_, rfl⟩
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  refine ⟨C, hC_pos, fun p ↦ ?_⟩
  rw [modifiedExtraKernel_eq_sub_enstrophy hβ hA p q, mhdExtraKernel_apply, enstrophyKernel_apply,
    ← hm_eq, ← hα_eq, ← hs_eq]
  have hS_pos : 0 < q ^ 2 + α * p ^ 2 := by positivity
  by_cases hp : δ ≤ |p|
  · have hδ3 : δ ^ 3 ≤ |p| ^ 3 := pow_le_pow_left₀ (le_of_lt hδ_pos) hp 3
    have hp1 : |p| ≤ |p| ^ 3 / δ ^ 2 := by
      have h1 : δ ^ 2 ≤ |p| ^ 2 := pow_le_pow_left₀ (le_of_lt hδ_pos) hp 2
      rw [le_div_iff₀ (by positivity)]
      calc
        |p| * δ ^ 2 ≤ |p| * |p| ^ 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg p)
        _ = |p| ^ 3 := by ring
    have hphi_le := abs_arctan_sub_arctan_le_pi
      ((q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))) ((q - s3α * p) / (m * (q ^ 2 + α * p ^ 2)))
    have hens_le : |2 * m * s3α * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)))| ≤
        2 * |m| * s3α * |p| := by
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num), abs_of_pos hs_pos,
        abs_of_pos (by positivity : 0 < 1 + m ^ 2 * (q ^ 2 + α * p ^ 2))]
      have hdiv : |p| / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)) ≤ |p| :=
        div_le_self (abs_nonneg p) (by nlinarith [sq_nonneg m])
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    have htri := abs_sub
      (Real.arctan ((q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))) -
        Real.arctan ((q - s3α * p) / (m * (q ^ 2 + α * p ^ 2))))
      (2 * m * s3α * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2))))
    have hpi : Real.pi ≤ (Real.pi / δ ^ 3) * |p| ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hδ3 (le_of_lt Real.pi_pos)
    have hlin3 : 2 * |m| * s3α * |p| ≤ (2 * |m| * s3α / δ ^ 2) * |p| ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left hp1 (by positivity)) (le_of_eq (by ring))
    have hC_ge : Real.pi / δ ^ 3 + 2 * |m| * s3α / δ ^ 2 ≤ C := by
      have hp1' : 0 ≤ (16 * |m| * s3α) ^ 3 / 3 := by positivity
      have hp2' : 0 ≤ 32 * |m| * α * s3α / q ^ 2 := by positivity
      rw [hC_eq]; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC_ge (by positivity))
    linarith [add_mul (Real.pi / δ ^ 3) (2 * |m| * s3α / δ ^ 2) (|p| ^ 3)]
  · push Not at hp
    have hp_lt_q : |p| < |q| := lt_of_lt_of_le hp (by rw [hδ_eq]; exact min_le_left _ _)
    have hp_lt_2s : |p| < |q| / (2 * s3α) :=
      lt_of_lt_of_le hp (by rw [hδ_eq]; exact min_le_right _ _)
    have hp2_lt_q2 : p ^ 2 < q ^ 2 := by
      have : |p| ^ 2 < |q| ^ 2 := pow_lt_pow_left₀ hp_lt_q (abs_nonneg p) (by norm_num)
      rwa [sq_abs, sq_abs] at this
    have h3αp2 : 3 * α * p ^ 2 ≤ q ^ 2 / 4 := by
      have h1 : |p| * (2 * s3α) ≤ |q| := (lt_div_iff₀ (by positivity)).1 hp_lt_2s |>.le
      have h2 : (|p| * (2 * s3α)) ^ 2 ≤ |q| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, mul_pow, sq_abs, sq_abs, hs_sq] at h2
      linarith
    have hrew : Real.arctan ((q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))) -
        Real.arctan ((q - s3α * p) / (m * (q ^ 2 + α * p ^ 2))) =
        Real.arctan ((q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))) +
          Real.arctan ((-q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))) := by
      have h1 : (-q + s3α * p) / (m * (q ^ 2 + α * p ^ 2)) =
          -((q - s3α * p) / (m * (q ^ 2 + α * p ^ 2))) := by ring
      rw [h1, Real.arctan_neg, sub_eq_add_neg]
    have hxy_lt : ((q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))) *
        ((-q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))) < 1 := by
      have h1 : ((q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))) *
          ((-q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))) =
          (3 * α * p ^ 2 - q ^ 2) / (m * (q ^ 2 + α * p ^ 2)) ^ 2 := by
        have hnum : (q + s3α * p) * (-q + s3α * p) = 3 * α * p ^ 2 - q ^ 2 := by
          linear_combination p ^ 2 * hs_sq
        rw [div_mul_div_comm, hnum, ← sq]
      rw [h1, div_lt_one (by positivity)]
      nlinarith [sq_nonneg (m * (q ^ 2 + α * p ^ 2))]
    rw [hrew, Real.arctan_add hxy_lt]
    have hD_pos : 0 < m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 + q ^ 2 - 3 * α * p ^ 2 := by
      have : 0 < m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 := by positivity
      linarith
    have harg : (((q + s3α * p) / (m * (q ^ 2 + α * p ^ 2)) +
          (-q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))) /
        (1 - (q + s3α * p) / (m * (q ^ 2 + α * p ^ 2)) *
          ((-q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))))) =
        2 * m * s3α * p * (q ^ 2 + α * p ^ 2) /
          (m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 + q ^ 2 - 3 * α * p ^ 2) := by
      have hm_ne' : m ≠ 0 := by rw [hm_eq]; exact hm_ne
      have hden_id : m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 - (q + s3α * p) * (-q + s3α * p) =
          m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 + q ^ 2 - 3 * α * p ^ 2 := by
        linear_combination -p ^ 2 * hs_sq
      calc
        ((q + s3α * p) / (m * (q ^ 2 + α * p ^ 2)) +
              (-q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))) /
            (1 - (q + s3α * p) / (m * (q ^ 2 + α * p ^ 2)) *
              ((-q + s3α * p) / (m * (q ^ 2 + α * p ^ 2))))
          = ((2 * s3α * p) / (m * (q ^ 2 + α * p ^ 2))) /
              ((m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 - (q + s3α * p) * (-q + s3α * p)) /
                (m * (q ^ 2 + α * p ^ 2)) ^ 2) := by
              congr 1
              · ring
              · field_simp [hm_ne', hS_pos.ne']
        _ = 2 * m * s3α * p * (q ^ 2 + α * p ^ 2) /
              (m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 + q ^ 2 - 3 * α * p ^ 2) := by
              rw [hden_id]
              field_simp [hm_ne', hS_pos.ne', hD_pos.ne']
    rw [harg]
    obtain ⟨u, hu_eq⟩ : ∃ u : ℝ,
        u = 2 * m * s3α * p * (q ^ 2 + α * p ^ 2) /
          (m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 + q ^ 2 - 3 * α * p ^ 2) := ⟨_, rfl⟩
    rw [← hu_eq]
    have hD_ge : q ^ 2 / 4 ≤ m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 + q ^ 2 - 3 * α * p ^ 2 := by
      have : 0 ≤ m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 := by positivity
      linarith
    have hS_le : q ^ 2 + α * p ^ 2 ≤ 2 * q ^ 2 := by nlinarith
    have hu_abs : |u| ≤ 16 * |m| * s3α * |p| := by
      rw [hu_eq, abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
        abs_of_nonneg (le_of_lt hs_pos), abs_of_pos hS_pos, abs_of_pos hD_pos]
      calc
        2 * |m| * s3α * |p| * (q ^ 2 + α * p ^ 2) /
            (m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 + q ^ 2 - 3 * α * p ^ 2)
          ≤ (2 * |m| * s3α * |p| * (2 * q ^ 2)) / (q ^ 2 / 4) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hD_ge
        _ = 16 * |m| * s3α * |p| := by field_simp [hq2_pos.ne']; ring
    have harctan_le : |Real.arctan u - u| ≤ ((16 * |m| * s3α) ^ 3 / 3) * |p| ^ 3 := by
      calc
        |Real.arctan u - u| ≤ |u| ^ 3 / 3 := arctan_sub_self_abs_le u
        _ ≤ (16 * |m| * s3α * |p|) ^ 3 / 3 := by gcongr
        _ = ((16 * |m| * s3α) ^ 3 / 3) * |p| ^ 3 := by ring
    have hden1_pos : 0 < 1 + m ^ 2 * (q ^ 2 + α * p ^ 2) := by
      have : 0 ≤ m ^ 2 * (q ^ 2 + α * p ^ 2) := by positivity
      linarith
    have hdiff : u - 2 * m * s3α * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2))) =
        8 * m * α * s3α * p ^ 3 /
          ((m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 + q ^ 2 - 3 * α * p ^ 2) *
            (1 + m ^ 2 * (q ^ 2 + α * p ^ 2))) := by
      rw [hu_eq, ← mul_div_assoc, div_sub_div _ _ hD_pos.ne' hden1_pos.ne']
      congr 1
      ring
    have hdiff_le : |u - 2 * m * s3α * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)))| ≤
        (32 * |m| * α * s3α / q ^ 2) * |p| ^ 3 := by
      rw [hdiff, abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by norm_num), abs_of_pos hα_pos', abs_of_nonneg (le_of_lt hs_pos),
        abs_of_pos (mul_pos hD_pos hden1_pos)]
      have hden_ge : q ^ 2 / 4 ≤
          (m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 + q ^ 2 - 3 * α * p ^ 2) *
            (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)) := by
        have h1 : 1 ≤ 1 + m ^ 2 * (q ^ 2 + α * p ^ 2) := by
          linarith [show 0 ≤ m ^ 2 * (q ^ 2 + α * p ^ 2) by positivity]
        calc
          q ^ 2 / 4 = (q ^ 2 / 4) * 1 := (mul_one _).symm
          _ ≤ (m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 + q ^ 2 - 3 * α * p ^ 2) *
                (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)) :=
              mul_le_mul hD_ge h1 zero_le_one (by positivity)
      calc
        8 * |m| * α * s3α * |p| ^ 3 /
            ((m ^ 2 * (q ^ 2 + α * p ^ 2) ^ 2 + q ^ 2 - 3 * α * p ^ 2) *
              (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)))
          ≤ (8 * |m| * α * s3α * |p| ^ 3) / (q ^ 2 / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = (32 * |m| * α * s3α / q ^ 2) * |p| ^ 3 := by field_simp [hq2_pos.ne']; ring
    have htri := abs_sub_le (Real.arctan u) u
      (2 * m * s3α * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2))))
    have hC_ge : (16 * |m| * s3α) ^ 3 / 3 + 32 * |m| * α * s3α / q ^ 2 ≤ C := by
      have hp1' : 0 ≤ Real.pi / δ ^ 3 := by positivity
      have hp2' : 0 ≤ 2 * |m| * s3α / δ ^ 2 := by positivity
      rw [hC_eq]; linarith
    calc
      |Real.arctan u - 2 * m * s3α * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)))|
        ≤ |Real.arctan u - u| +
            |u - 2 * m * s3α * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)))| := htri
      _ ≤ ((16 * |m| * s3α) ^ 3 / 3 + 32 * |m| * α * s3α / q ^ 2) * |p| ^ 3 := by linarith
      _ ≤ C * |p| ^ 3 := mul_le_mul_of_nonneg_right hC_ge (by positivity)

/-- Small-$p$ asymptotic expansion: for any nonzero meridional wavenumber
$q \neq 0$, $\varphi(p, q) = \frac{2 \mathsf{m} \sqrt{3\alpha}\, p}{1 + \mathsf{m}^2 q^2} + O(p^3)$
globally in $p \in \mathbb{R}$. -/
theorem mhdExtraKernel_small_p_asymptotic {f β A c : ℝ}
    (hf : f ≠ 0) (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) {q : ℝ} (hq : q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ,
      |mhdExtraKernel f β A c p q -
          2 * magRossbyRadius f β A c * Real.sqrt (3 * anisotropyRatio A c) * p /
            (1 + magRossbyRadius f β A c ^ 2 * q ^ 2)| ≤
        C * |p| ^ 3 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := modifiedExtraKernel_small_p_asymptotic hf hβ hA hc hq
  have hm_ne : magRossbyRadius f β A c ≠ 0 := magRossbyRadius_ne_zero hf hβ hA hc
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  obtain ⟨m, hm_eq⟩ : ∃ m : ℝ, m = magRossbyRadius f β A c := ⟨_, rfl⟩
  have hm_ne' : m ≠ 0 := by rw [hm_eq]; exact hm_ne
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm_ne'
  obtain ⟨α, hα_eq⟩ : ∃ α : ℝ, α = anisotropyRatio A c := ⟨_, rfl⟩
  have hα_pos' : 0 < α := by rw [hα_eq]; exact hα_pos
  obtain ⟨s3α, hs_eq⟩ : ∃ s3α : ℝ, s3α = Real.sqrt (3 * α) := ⟨_, rfl⟩
  have hs_nn : 0 ≤ s3α := by rw [hs_eq]; positivity
  refine ⟨C₁ + 2 * |m| ^ 3 * α * s3α, by positivity, fun p ↦ ?_⟩
  have hrel : mhdExtraKernel f β A c p q -
      2 * magRossbyRadius f β A c * Real.sqrt (3 * anisotropyRatio A c) * p /
        (1 + magRossbyRadius f β A c ^ 2 * q ^ 2) =
      modifiedExtraKernel f β A c p q +
        (2 * m * s3α * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2))) -
          2 * m * s3α * p / (1 + m ^ 2 * q ^ 2)) := by
    rw [modifiedExtraKernel_eq_sub_enstrophy hβ hA p q, enstrophyKernel_apply,
      ← hm_eq, ← hα_eq, ← hs_eq]
    ring
  have hdiff_eq : 2 * m * s3α * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2))) -
      2 * m * s3α * p / (1 + m ^ 2 * q ^ 2) =
      -(2 * m ^ 3 * α * s3α * p ^ 3) /
        ((1 + m ^ 2 * q ^ 2) * (1 + m ^ 2 * (q ^ 2 + α * p ^ 2))) := by
    have hd1 : 1 + m ^ 2 * (q ^ 2 + α * p ^ 2) ≠ 0 := by positivity
    have hd2 : 1 + m ^ 2 * q ^ 2 ≠ 0 := by positivity
    rw [mul_div_assoc', div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2)
      (mul_ne_zero hd2 hd1)]
    ring
  have hdiff_le : |2 * m * s3α * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2))) -
      2 * m * s3α * p / (1 + m ^ 2 * q ^ 2)| ≤
      2 * |m| ^ 3 * α * s3α * |p| ^ 3 := by
    have hm3_pos : 0 < |m| ^ 3 := pow_pos (abs_pos.2 hm_ne') 3
    have hden_pos12 : 0 < (1 + m ^ 2 * q ^ 2) * (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)) := by
      positivity
    rw [hdiff_eq, abs_div, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hα_pos', abs_of_nonneg hs_nn,
      abs_of_pos hden_pos12]
    have hden_ge : 1 ≤ (1 + m ^ 2 * q ^ 2) * (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)) := by
      have h1 : 1 ≤ 1 + m ^ 2 * q ^ 2 := by linarith [mul_nonneg hm2_pos.le (sq_nonneg q)]
      have h2 : 1 ≤ 1 + m ^ 2 * (q ^ 2 + α * p ^ 2) := by
        linarith [mul_nonneg hm2_pos.le (show 0 ≤ q ^ 2 + α * p ^ 2 by positivity)]
      nlinarith
    exact div_le_self (by positivity) hden_ge
  rw [hrel]
  have htri := abs_add_le (modifiedExtraKernel f β A c p q)
    (2 * m * s3α * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2))) -
      2 * m * s3α * p / (1 + m ^ 2 * q ^ 2))
  have h1 := hC₁ p
  linarith [show (C₁ + 2 * |m| ^ 3 * α * s3α) * |p| ^ 3 =
    C₁ * |p| ^ 3 + 2 * |m| ^ 3 * α * s3α * |p| ^ 3 by ring]

/-- Along the $q$-axis ($q \neq 0$ fixed, $p \to 0$), the invariant-per-energy ratio
$\tilde\varphi(p, q) / \omega_{\mathrm{Pade}}(p, q) = O(p^2) \to 0$, permitting large-scale
energy accumulation in toroidal magnetic fields (`|p| \ll |q|`). -/
theorem extraPerEnergyRatio_q_axis_tendsto_zero {f β A c : ℝ}
    (hf : f ≠ 0) (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) {q : ℝ} (hq : q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, p ≠ 0 →
      |extraPerEnergyRatio f β A c p q| ≤ C * p ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := modifiedExtraKernel_small_p_asymptotic hf hβ hA hc hq
  have hm_ne : magRossbyRadius f β A c ≠ 0 := magRossbyRadius_ne_zero hf hβ hA hc
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  obtain ⟨m, hm_eq⟩ : ∃ m : ℝ, m = magRossbyRadius f β A c := ⟨_, rfl⟩
  have hm_ne' : m ≠ 0 := by rw [hm_eq]; exact hm_ne
  obtain ⟨α, hα_eq⟩ : ∃ α : ℝ, α = anisotropyRatio A c := ⟨_, rfl⟩
  have hα_pos' : 0 < α := by rw [hα_eq]; exact hα_pos
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ,
      C = C₁ * (|β| / A ^ 2) * (1 + m ^ 2 * (q ^ 2 + α * q ^ 2)) / q ^ 2 +
        (Real.pi / |q| ^ 3 + 2 * |m| * Real.sqrt (3 * α) / q ^ 2) * (|β| / A ^ 2) *
          (1 + m ^ 2 * α * q ^ 2) / (α * q ^ 2) + 1 := ⟨_, rfl⟩
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  refine ⟨C, hC_pos, fun p hp ↦ ?_⟩
  rw [extraPerEnergyRatio_apply, abs_div]
  have hS_pos : 0 < q ^ 2 + α * p ^ 2 := by positivity
  have hden_pos : 0 < 1 + m ^ 2 * (q ^ 2 + α * p ^ 2) := by positivity
  have hω_abs : |padeSlowFreq f β A c p q| =
      (A ^ 2 / |β|) * |p| * (q ^ 2 + α * p ^ 2) / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)) := by
    rw [padeSlowFreq_apply, leadingSlowFreq_apply, ← hm_eq, ← hα_eq, abs_div, abs_mul, abs_mul,
      abs_div, abs_sq, abs_of_pos hS_pos, abs_of_pos hden_pos]
  rw [hω_abs]
  have hp_pos : 0 < |p| := abs_pos.2 hp
  by_cases hpq : |p| ≤ |q|
  · have hp2_le_q2 : p ^ 2 ≤ q ^ 2 := by
      have : |p| ^ 2 ≤ |q| ^ 2 := pow_le_pow_left₀ (abs_nonneg p) hpq 2
      rwa [sq_abs, sq_abs] at this
    have hden_le : 1 + m ^ 2 * (q ^ 2 + α * p ^ 2) ≤ 1 + m ^ 2 * (q ^ 2 + α * q ^ 2) := by
      gcongr
    have hS_ge : q ^ 2 ≤ q ^ 2 + α * p ^ 2 := by
      linarith [mul_nonneg (le_of_lt hα_pos') (sq_nonneg p)]
    have hω_ge : (A ^ 2 / |β|) * |p| * q ^ 2 / (1 + m ^ 2 * (q ^ 2 + α * q ^ 2)) ≤
        (A ^ 2 / |β|) * |p| * (q ^ 2 + α * p ^ 2) / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)) := by
      refine div_le_div₀ (by positivity) ?_ hden_pos hden_le
      gcongr
    have hω_ge_pos : 0 < (A ^ 2 / |β|) * |p| * q ^ 2 / (1 + m ^ 2 * (q ^ 2 + α * q ^ 2)) := by
      positivity
    have hC_ge1 : C₁ * (|β| / A ^ 2) * (1 + m ^ 2 * (q ^ 2 + α * q ^ 2)) / q ^ 2 ≤ C := by
      have hterm2 : 0 ≤ (Real.pi / |q| ^ 3 + 2 * |m| * Real.sqrt (3 * α) / q ^ 2) *
          (|β| / A ^ 2) * (1 + m ^ 2 * α * q ^ 2) / (α * q ^ 2) := by positivity
      rw [hC_eq]
      linarith
    calc
      |modifiedExtraKernel f β A c p q| /
          ((A ^ 2 / |β|) * |p| * (q ^ 2 + α * p ^ 2) / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)))
        ≤ (C₁ * |p| ^ 3) /
            ((A ^ 2 / |β|) * |p| * q ^ 2 / (1 + m ^ 2 * (q ^ 2 + α * q ^ 2))) :=
          div_le_div₀ (by positivity) (hC₁ p) hω_ge_pos hω_ge
      _ = (C₁ * (|β| / A ^ 2) * (1 + m ^ 2 * (q ^ 2 + α * q ^ 2)) / q ^ 2) * p ^ 2 := by
          rw [show |p| ^ 3 = |p| * p ^ 2 by rw [← sq_abs p]; ring]
          field_simp [hA, hβ, hp_pos.ne', hq2_pos.ne']
      _ ≤ C * p ^ 2 := by gcongr
  · push Not at hpq
    have hq2_le_p2 : q ^ 2 ≤ p ^ 2 := by
      have : |q| ^ 2 ≤ |p| ^ 2 := pow_le_pow_left₀ (abs_nonneg q) (le_of_lt hpq) 2
      rwa [sq_abs, sq_abs] at this
    have hq3_le_p3 : |q| ^ 3 ≤ |p| ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg q) (le_of_lt hpq) 3
    have hnum_le : |modifiedExtraKernel f β A c p q| ≤
        (Real.pi / |q| ^ 3 + 2 * |m| * Real.sqrt (3 * α) / q ^ 2) * |p| ^ 3 := by
      rw [modifiedExtraKernel_eq_sub_enstrophy hβ hA p q, mhdExtraKernel_apply,
        enstrophyKernel_apply, ← hm_eq, ← hα_eq]
      have htri := abs_sub
        (Real.arctan ((q + Real.sqrt (3 * α) * p) / (m * (q ^ 2 + α * p ^ 2))) -
          Real.arctan ((q - Real.sqrt (3 * α) * p) / (m * (q ^ 2 + α * p ^ 2))))
        (2 * m * Real.sqrt (3 * α) * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2))))
      have hphi_le := abs_arctan_sub_arctan_le_pi
        ((q + Real.sqrt (3 * α) * p) / (m * (q ^ 2 + α * p ^ 2)))
        ((q - Real.sqrt (3 * α) * p) / (m * (q ^ 2 + α * p ^ 2)))
      have hens_le : |2 * m * Real.sqrt (3 * α) * (p / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)))| ≤
          2 * |m| * Real.sqrt (3 * α) * |p| := by
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hden_pos]
        exact mul_le_mul_of_nonneg_left
          (div_le_self (abs_nonneg p) (by nlinarith [sq_nonneg m])) (by positivity)
      have hpi : Real.pi ≤ (Real.pi / |q| ^ 3) * |p| ^ 3 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hq3_le_p3 (le_of_lt Real.pi_pos)
      have hlin3 : 2 * |m| * Real.sqrt (3 * α) * |p| ≤
          (2 * |m| * Real.sqrt (3 * α) / q ^ 2) * |p| ^ 3 := by
        have hp1 : |p| ≤ |p| ^ 3 / q ^ 2 := by
          rw [le_div_iff₀ hq2_pos, show |p| ^ 3 = |p| * p ^ 2 by rw [← sq_abs p]; ring]
          exact mul_le_mul_of_nonneg_left hq2_le_p2 (abs_nonneg p)
        exact le_trans (mul_le_mul_of_nonneg_left hp1 (by positivity)) (le_of_eq (by ring))
      linarith [add_mul (Real.pi / |q| ^ 3) (2 * |m| * Real.sqrt (3 * α) / q ^ 2) (|p| ^ 3)]
    have hS_ge_αq2 : α * q ^ 2 ≤ q ^ 2 + α * p ^ 2 := by
      have : α * q ^ 2 ≤ α * p ^ 2 := mul_le_mul_of_nonneg_left hq2_le_p2 (le_of_lt hα_pos')
      linarith [sq_nonneg q]
    have hfrac_ge : α * q ^ 2 / (1 + m ^ 2 * α * q ^ 2) ≤
        (q ^ 2 + α * p ^ 2) / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith [sq_nonneg m]
    have hω_ge : (A ^ 2 / |β|) * |p| * (α * q ^ 2 / (1 + m ^ 2 * α * q ^ 2)) ≤
        (A ^ 2 / |β|) * |p| * (q ^ 2 + α * p ^ 2) / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)) := by
      rw [show (A ^ 2 / |β|) * |p| * (q ^ 2 + α * p ^ 2) / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)) =
          (A ^ 2 / |β|) * |p| * ((q ^ 2 + α * p ^ 2) / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2))) by ring]
      exact mul_le_mul_of_nonneg_left hfrac_ge
        (mul_nonneg (div_nonneg (sq_nonneg A) (abs_nonneg β)) (abs_nonneg p))
    have hC_ge2 : (Real.pi / |q| ^ 3 + 2 * |m| * Real.sqrt (3 * α) / q ^ 2) *
        (|β| / A ^ 2) * (1 + m ^ 2 * α * q ^ 2) / (α * q ^ 2) ≤ C := by
      have hterm1 : 0 ≤ C₁ * (|β| / A ^ 2) * (1 + m ^ 2 * (q ^ 2 + α * q ^ 2)) / q ^ 2 := by
        positivity
      rw [hC_eq]; linarith
    calc
      |modifiedExtraKernel f β A c p q| /
          ((A ^ 2 / |β|) * |p| * (q ^ 2 + α * p ^ 2) / (1 + m ^ 2 * (q ^ 2 + α * p ^ 2)))
        ≤ ((Real.pi / |q| ^ 3 + 2 * |m| * Real.sqrt (3 * α) / q ^ 2) * |p| ^ 3) /
            ((A ^ 2 / |β|) * |p| * (α * q ^ 2 / (1 + m ^ 2 * α * q ^ 2))) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hω_ge
      _ = ((Real.pi / |q| ^ 3 + 2 * |m| * Real.sqrt (3 * α) / q ^ 2) * (|β| / A ^ 2) *
            (1 + m ^ 2 * α * q ^ 2) / (α * q ^ 2)) * p ^ 2 := by
          rw [show |p| ^ 3 = |p| * p ^ 2 by rw [← sq_abs p]; ring]
          field_simp [hA, hβ, hp_pos.ne', hα_pos'.ne', hq2_pos.ne']
      _ ≤ C * p ^ 2 := by gcongr

end Papers.arxiv_2607_07654
