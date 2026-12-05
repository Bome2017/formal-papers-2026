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

public import Papers.arxiv_2607_07654.Dispersion

import Mathlib.Topology.Order.IntermediateValue

/-!
# Small-Wavenumber Slow-Wave Asymptotics for $\beta$-Plane SMHD

This module formalizes the small-wavenumber ($k \to 0$) asymptotic root existence theorems for
the $\beta$-plane shallow-water MHD dispersion relation `\label{Zaqa}` from Section 2 of
Alexander M. Balk, *Extra Invariant in Magnetohydrodynamics of Planets and Stars*
(`arXiv:2607.07654v1`).

## Main declarations

- `betaSmhdDispersionPoly_leadingSlowFreq_residual`, `betaSmhdDispersionPoly_secondOrder_residual`:
  exact algebraic residual factorizations at $\omega_0$ and $\omega_2$.
- `exists_betaSmhd_root_leading_asymptotic`: existence of a real root of `betaSmhdDispersionPoly`
  within $O(\|(p, q)\|^5)$ of `leadingSlowFreq` near $(0, 0)$.
- `exists_betaSmhd_root_secondOrder_asymptotic`: existence of a real root within
  $O(\|(p, q)\|^7)$ of `secondOrderSlowFreq` near $(0, 0)$.
- `padeSlowFreq_sub_secondOrder_asymptotic`: $O(\|(p, q)\|^7)$ agreement between `padeSlowFreq`
  and `secondOrderSlowFreq`.

## Source correspondence

- `adiabatic3.tex`:
  - `\label{Zaqa}`, `\label{Pade}` (Section 2)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07654

/-- Exact algebraic residual of `leadingSlowFreq` in `betaSmhdDispersionPoly`:
the linear-in-$\omega$ and constant-in-$\omega$ terms cancel identically, leaving
$\omega_0^4 - \omega_0^2(f^2 + c^2 k^2 + 2 A^2 p^2) = O(k^6)$. -/
theorem betaSmhdDispersionPoly_leadingSlowFreq_residual {f β A c : ℝ}
    (hβ : β ≠ 0) (hc : c ≠ 0) (p q : ℝ) :
    betaSmhdDispersionPoly f β A c p q (leadingSlowFreq β A c p q) =
      leadingSlowFreq β A c p q ^ 2 *
        (leadingSlowFreq β A c p q ^ 2 -
          (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2)) := by
  rw [betaSmhdDispersionPoly_def, leadingSlowFreq_apply, anisotropyRatio_apply]
  field_simp
  ring

/-- Exact algebraic cancellation of the $O(k^6)$ residual in `betaSmhdDispersionPoly` when
evaluated at `secondOrderSlowFreq`: the remainder factors with $p^2 (q^2 + \alpha p^2)^2$ and
degree $\ge 8$ in $(p, q)$. -/
theorem betaSmhdDispersionPoly_secondOrder_residual {f β A c : ℝ}
    (hβ : β ≠ 0) (hc : c ≠ 0) (p q : ℝ) :
    betaSmhdDispersionPoly f β A c p q (secondOrderSlowFreq f β A c p q) =
      secondOrderSlowFreq f β A c p q ^ 4 -
        secondOrderSlowFreq f β A c p q ^ 2 *
          (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) +
        (A ^ 4 * f ^ 2 / β ^ 2) * p ^ 2 *
          (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 2 *
          (2 * magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) -
            magRossbyRadius f β A c ^ 4 *
              (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 2) := by
  have hkS : c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2 =
      c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) :=
    c_sq_k_sq_add_A_sq_p_sq A c p q hc
  have hm_cancel : A ^ 2 * c ^ 2 * magRossbyRadius f β A c ^ 2 = A ^ 4 * f ^ 2 / β ^ 2 := by
    rw [magRossbyRadius_apply]
    field_simp [hβ, hc]
  rw [betaSmhdDispersionPoly_def, hkS, secondOrderSlowFreq_apply, leadingSlowFreq_apply]
  have hβ_cancel : ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2)) * c ^ 2 * β * p =
      A ^ 2 * c ^ 2 * p ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by
    field_simp [hβ]
  have hβ2_cancel : ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2)) ^ 2 =
      (A ^ 4 / β ^ 2) * p ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 2 := by
    field_simp [hβ]
  calc
    ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2) *
        (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) ^ 4 -
      ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2) *
        (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) ^ 2 *
        (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) -
      ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2) *
        (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) *
        c ^ 2 * β * p +
      A ^ 2 * p ^ 2 * (c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))
    _ = ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2) *
          (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) ^ 4 -
        ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2) *
          (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) ^ 2 *
          (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) -
        f ^ 2 * ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2)) ^ 2 *
          (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) ^ 2 -
        (((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2)) * c ^ 2 * β * p) *
          (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) +
        A ^ 2 * c ^ 2 * p ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by ring
    _ = ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2) *
          (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) ^ 4 -
        ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2) *
          (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) ^ 2 *
          (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) -
        f ^ 2 * ((A ^ 4 / β ^ 2) * p ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 2) *
          (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) ^ 2 +
        (A ^ 2 * c ^ 2 * magRossbyRadius f β A c ^ 2) * p ^ 2 *
          (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 2 := by
        rw [hβ_cancel, hβ2_cancel]; ring
    _ = ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2) *
          (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) ^ 4 -
        ((A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2) *
          (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) ^ 2 *
          (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) +
        (A ^ 4 * f ^ 2 / β ^ 2) * p ^ 2 *
          (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 2 *
          (2 * magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) -
            magRossbyRadius f β A c ^ 4 *
              (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 2) := by
        rw [hm_cancel]; ring

private lemma exists_quartic_root_near {B L D w₀ R : ℝ} (hL : L ≠ 0) (hR : 0 ≤ R)
    (hw₀ : |w₀ ^ 4 - B * w₀ ^ 2 - L * w₀ + D| ≤ R)
    (hdom : (2 * |w₀| + 2 * R / |L|) * ((|w₀| + 2 * R / |L|) ^ 2 + w₀ ^ 2 + |B|) ≤
      |L| / 2) :
    ∃ ω : ℝ, ω ^ 4 - B * ω ^ 2 - L * ω + D = 0 ∧ |ω - w₀| ≤ 2 * R / |L| := by
  let P : ℝ → ℝ := fun t ↦ t ^ 4 - B * t ^ 2 - L * t + D
  have hcont : Continuous P := by continuity
  by_cases hR0 : R = 0
  · refine ⟨w₀, ?_, ?_⟩
    · rw [hR0, abs_nonpos_iff] at hw₀
      exact hw₀
    · simp [hR0]
  · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hL_pos : 0 < |L| := abs_pos.2 hL
    have hδ_pos : 0 < 2 * R / |L| := div_pos (by positivity) hL_pos
    have hstep : ∀ t : ℝ, |t - w₀| ≤ 2 * R / |L| →
        |(t ^ 4 - B * t ^ 2) - (w₀ ^ 4 - B * w₀ ^ 2)| ≤ (|L| / 2) * |t - w₀| := by
      intro t ht
      have hid : (t ^ 4 - B * t ^ 2) - (w₀ ^ 4 - B * w₀ ^ 2) =
          (t - w₀) * ((t + w₀) * (t ^ 2 + w₀ ^ 2 - B)) := by ring
      rw [hid, abs_mul, abs_mul]
      have ht_abs : |t| ≤ |w₀| + 2 * R / |L| := by
        have := abs_sub_abs_le_abs_sub t w₀
        linarith
      have h1 : |t + w₀| ≤ 2 * |w₀| + 2 * R / |L| := by
        have := abs_add_le t w₀
        linarith
      have h2 : |t ^ 2 + w₀ ^ 2 - B| ≤ (|w₀| + 2 * R / |L|) ^ 2 + w₀ ^ 2 + |B| := by
        have ht2 : t ^ 2 ≤ (|w₀| + 2 * R / |L|) ^ 2 := by
          calc
            t ^ 2 = |t| ^ 2 := (sq_abs t).symm
            _ ≤ (|w₀| + 2 * R / |L|) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
        rw [abs_le]
        constructor <;>
          nlinarith [sq_nonneg t, sq_nonneg w₀, abs_nonneg B, neg_abs_le B, le_abs_self B]
      have h3 : |t + w₀| * |t ^ 2 + w₀ ^ 2 - B| ≤ |L| / 2 :=
        le_trans (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) hdom
      calc
        |t - w₀| * (|t + w₀| * |t ^ 2 + w₀ ^ 2 - B|)
          ≤ |t - w₀| * (|L| / 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = (|L| / 2) * |t - w₀| := mul_comm _ _
    let s : ℝ := if 0 < L then 1 else -1
    have hs_abs : |s| = 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    have hLs : L * s = |L| := by
      dsimp only [s]
      split_ifs with hLp
      · rw [mul_one, abs_of_pos hLp]
      · have hLn : L < 0 := lt_of_le_of_ne (le_of_not_gt hLp) hL
        rw [mul_neg_one, abs_of_neg hLn]
    let t₁ : ℝ := w₀ - s * (2 * R / |L|)
    let t₂ : ℝ := w₀ + s * (2 * R / |L|)
    have ht₁_diff : t₁ - w₀ = -(s * (2 * R / |L|)) := by dsimp only [t₁]; ring
    have ht₂_diff : t₂ - w₀ = s * (2 * R / |L|) := by dsimp only [t₂]; ring
    have ht₁_abs : |t₁ - w₀| = 2 * R / |L| := by
      rw [ht₁_diff, abs_neg, abs_mul, hs_abs, one_mul, abs_of_pos hδ_pos]
    have ht₂_abs : |t₂ - w₀| = 2 * R / |L| := by
      rw [ht₂_diff, abs_mul, hs_abs, one_mul, abs_of_pos hδ_pos]
    have hhalf : (|L| / 2) * (2 * R / |L|) = R := by field_simp
    have hPt₁ : 0 ≤ P t₁ := by
      have hid : P t₁ =
          P w₀ + ((t₁ ^ 4 - B * t₁ ^ 2) - (w₀ ^ 4 - B * w₀ ^ 2)) - L * (t₁ - w₀) := by
        dsimp only [P]; ring
      have hrem := hstep t₁ (le_of_eq ht₁_abs)
      rw [ht₁_abs, hhalf] at hrem
      have hlin : -L * (t₁ - w₀) = 2 * R := by
        rw [ht₁_diff]
        calc
          -L * -(s * (2 * R / |L|)) = (L * s) * (2 * R / |L|) := by ring
          _ = |L| * (2 * R / |L|) := by rw [hLs]
          _ = 2 * R := mul_div_cancel₀ _ (ne_of_gt hL_pos)
      have hP0 : -R ≤ P w₀ := (abs_le.1 hw₀).1
      have hrem1 : -R ≤ (t₁ ^ 4 - B * t₁ ^ 2) - (w₀ ^ 4 - B * w₀ ^ 2) := (abs_le.1 hrem).1
      linarith
    have hPt₂ : P t₂ ≤ 0 := by
      have hid : P t₂ =
          P w₀ + ((t₂ ^ 4 - B * t₂ ^ 2) - (w₀ ^ 4 - B * w₀ ^ 2)) - L * (t₂ - w₀) := by
        dsimp only [P]; ring
      have hrem := hstep t₂ (le_of_eq ht₂_abs)
      rw [ht₂_abs, hhalf] at hrem
      have hlin : -L * (t₂ - w₀) = -(2 * R) := by
        rw [ht₂_diff]
        calc
          -L * (s * (2 * R / |L|)) = -((L * s) * (2 * R / |L|)) := by ring
          _ = -(|L| * (2 * R / |L|)) := by rw [hLs]
          _ = -(2 * R) := by rw [mul_div_cancel₀ _ (ne_of_gt hL_pos)]
      have hP0 : P w₀ ≤ R := (abs_le.1 hw₀).2
      have hrem2 : (t₂ ^ 4 - B * t₂ ^ 2) - (w₀ ^ 4 - B * w₀ ^ 2) ≤ R := (abs_le.1 hrem).2
      linarith
    by_cases ht_ord : t₁ ≤ t₂
    · obtain ⟨ω, hω_mem, hω_eq⟩ :=
        intermediate_value_Icc' ht_ord hcont.continuousOn ⟨hPt₂, hPt₁⟩
      refine ⟨ω, hω_eq, ?_⟩
      rw [abs_le]
      have h1 : w₀ - 2 * R / |L| ≤ t₁ := by dsimp only [t₁, s]; split_ifs <;> linarith
      have h2 : t₂ ≤ w₀ + 2 * R / |L| := by dsimp only [t₂, s]; split_ifs <;> linarith
      exact ⟨by linarith [hω_mem.1], by linarith [hω_mem.2]⟩
    · obtain ⟨ω, hω_mem, hω_eq⟩ :=
        intermediate_value_Icc (le_of_not_ge ht_ord) hcont.continuousOn ⟨hPt₂, hPt₁⟩
      refine ⟨ω, hω_eq, ?_⟩
      rw [abs_le]
      have h1 : w₀ - 2 * R / |L| ≤ t₂ := by dsimp only [t₂, s]; split_ifs <;> linarith
      have h2 : t₁ ≤ w₀ + 2 * R / |L| := by dsimp only [t₁, s]; split_ifs <;> linarith
      exact ⟨by linarith [hω_mem.1], by linarith [hω_mem.2]⟩

private lemma coord_sq_bounds {p q : ℝ} (hk : ‖(p, q)‖ ≤ 1) :
    |p| ≤ ‖(p, q)‖ ∧ |q| ≤ ‖(p, q)‖ ∧ p ^ 2 ≤ ‖(p, q)‖ ^ 2 ∧ q ^ 2 ≤ ‖(p, q)‖ ^ 2 ∧
      p ^ 2 ≤ 1 ∧ q ^ 2 ≤ 1 ∧ ‖(p, q)‖ ^ 2 ≤ 1 := by
  have hp : |p| ≤ ‖(p, q)‖ := norm_fst_le (p, q)
  have hq : |q| ≤ ‖(p, q)‖ := norm_snd_le (p, q)
  have hp2 : p ^ 2 ≤ ‖(p, q)‖ ^ 2 := by
    calc
      p ^ 2 = |p| ^ 2 := (sq_abs p).symm
      _ ≤ ‖(p, q)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg p) hp 2
  have hq2 : q ^ 2 ≤ ‖(p, q)‖ ^ 2 := by
    calc
      q ^ 2 = |q| ^ 2 := (sq_abs q).symm
      _ ≤ ‖(p, q)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg q) hq 2
  have hk2 : ‖(p, q)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p, q)]
  exact ⟨hp, hq, hp2, hq2, le_trans hp2 hk2, le_trans hq2 hk2, hk2⟩

private lemma quad_combo_le {α p q k : ℝ} (hα : 0 ≤ α) (hp2 : p ^ 2 ≤ k ^ 2)
    (hq2 : q ^ 2 ≤ k ^ 2) :
    0 ≤ q ^ 2 + α * p ^ 2 ∧ q ^ 2 + α * p ^ 2 ≤ (1 + α) * k ^ 2 := by
  refine ⟨by positivity, ?_⟩
  have h1 : α * p ^ 2 ≤ α * k ^ 2 := mul_le_mul_of_nonneg_left hp2 hα
  linarith

private lemma unit_box_energy_bound {f c A p q : ℝ} (hp2 : p ^ 2 ≤ 1) (hq2 : q ^ 2 ≤ 1) :
    f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2 ≤ f ^ 2 + 2 * c ^ 2 + 2 * A ^ 2 := by
  have h1 : c ^ 2 * (p ^ 2 + q ^ 2) ≤ c ^ 2 * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c)
  have h2 : 2 * A ^ 2 * p ^ 2 ≤ 2 * A ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hp2 (by positivity)
  linarith

private lemma quartic_dom_of_p_k_bounds {w₀ δ B p k cb C₀ C B₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hδ0 : 0 ≤ δ) (hp0 : 0 ≤ |p|) (hk1 : k ≤ 1) (hp1 : |p| ≤ 1)
    (hw0 : |w₀| ≤ C₀ * |p| * k) (hδ : δ ≤ C * |p| * k) (hB : |B| ≤ B₀)
    (hsmall : (2 * C₀ + C) * ((C₀ + C) ^ 2 + (C₀ + C) ^ 2 + B₀) * k ≤ cb / 2) :
    (2 * |w₀| + δ) * ((|w₀| + δ) ^ 2 + w₀ ^ 2 + |B|) ≤ (cb * |p|) / 2 := by
  have hlin : 2 * |w₀| + δ ≤ ((2 * C₀ + C) * k) * |p| := by linarith
  have hw_p : |w₀| ≤ C₀ * |p| := by
    calc
      |w₀| ≤ C₀ * |p| * k := hw0
      _ ≤ C₀ * |p| * 1 := mul_le_mul_of_nonneg_left hk1 (mul_nonneg hC₀ hp0)
      _ = C₀ * |p| := mul_one _
  have hd_p : δ ≤ C * |p| := by
    calc
      δ ≤ C * |p| * k := hδ
      _ ≤ C * |p| * 1 := mul_le_mul_of_nonneg_left hk1 (mul_nonneg hC hp0)
      _ = C * |p| := mul_one _
  have hw1 : |w₀| ≤ C₀ + C := by nlinarith
  have hsum1 : |w₀| + δ ≤ C₀ + C := by nlinarith
  have hq1 : (|w₀| + δ) ^ 2 ≤ (C₀ + C) ^ 2 := pow_le_pow_left₀ (by positivity) hsum1 2
  have hq2 : w₀ ^ 2 ≤ (C₀ + C) ^ 2 := by
    calc
      w₀ ^ 2 = |w₀| ^ 2 := (sq_abs w₀).symm
      _ ≤ (C₀ + C) ^ 2 := pow_le_pow_left₀ (abs_nonneg w₀) hw1 2
  have hquad : (|w₀| + δ) ^ 2 + w₀ ^ 2 + |B| ≤ (C₀ + C) ^ 2 + (C₀ + C) ^ 2 + B₀ := by linarith
  have hlin_nn : 0 ≤ ((2 * C₀ + C) * k) * |p| := le_trans (by positivity) hlin
  calc
    (2 * |w₀| + δ) * ((|w₀| + δ) ^ 2 + w₀ ^ 2 + |B|)
      ≤ (((2 * C₀ + C) * k) * |p|) * ((C₀ + C) ^ 2 + (C₀ + C) ^ 2 + B₀) :=
        mul_le_mul hlin hquad (by positivity) hlin_nn
    _ = ((2 * C₀ + C) * ((C₀ + C) ^ 2 + (C₀ + C) ^ 2 + B₀) * k) * |p| := by ring
    _ ≤ (cb / 2) * |p| := mul_le_mul_of_nonneg_right hsmall hp0
    _ = (cb * |p|) / 2 := by ring

private lemma pow_two_le_self {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) : k ^ 2 ≤ k := by
  nlinarith

private lemma pow_four_le_self {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) : k ^ 4 ≤ k := by
  have h2 := pow_two_le_self hk0 hk1
  nlinarith

private lemma pow_six_le_self {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) : k ^ 6 ≤ k := by
  have h2 := pow_two_le_self hk0 hk1
  have h4 := pow_four_le_self hk0 hk1
  nlinarith

private lemma small_mul_dom_le {k M cb : ℝ} (hk0 : 0 ≤ k) (_hM0 : 0 ≤ M)
    (h : k * (2 * M + 1) ≤ cb) : M * k ≤ cb / 2 := by
  nlinarith

/-- Existence of a slow root of `betaSmhdDispersionPoly` near $(p, q) = (0, 0)$ with
$|\omega - \omega_0(p, q)| = O(\|(p, q)\|^5)$ as $(p, q) \to 0$. -/
theorem exists_betaSmhd_root_leading_asymptotic {f β A c : ℝ}
    (hβ : β ≠ 0) (hc : c ≠ 0) :
    ∃ (C : ℝ) (r : ℝ), 0 < C ∧ 0 < r ∧
      ∀ p q : ℝ, ‖(p, q)‖ < r →
        ∃ ω : ℝ, betaSmhdDispersionPoly f β A c p q ω = 0 ∧
          |ω - leadingSlowFreq β A c p q| ≤ C * ‖(p, q)‖ ^ 5 := by
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  have hcb_pos : 0 < c ^ 2 * |β| := mul_pos (sq_pos_of_ne_zero hc) (abs_pos.2 hβ)
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℝ, C₀ = (A ^ 2 / |β|) * (1 + anisotropyRatio A c) := ⟨_, rfl⟩
  have hC₀_nn : 0 ≤ C₀ := by rw [hC₀_eq]; positivity
  obtain ⟨B₀, hB₀_eq⟩ : ∃ B₀ : ℝ, B₀ = f ^ 2 + 2 * c ^ 2 + 2 * A ^ 2 := ⟨_, rfl⟩
  have hB₀_nn : 0 ≤ B₀ := by rw [hB₀_eq]; positivity
  obtain ⟨C_R, hCR_eq⟩ : ∃ C_R : ℝ, C_R = C₀ ^ 2 * (B₀ + C₀ ^ 2) := ⟨_, rfl⟩
  have hCR_nn : 0 ≤ C_R := by rw [hCR_eq]; positivity
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, C = 2 * C_R / (c ^ 2 * |β|) + 1 := ⟨_, rfl⟩
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  obtain ⟨M_dom, hM_eq⟩ : ∃ M_dom : ℝ,
      M_dom = (2 * C₀ + C) * ((C₀ + C) ^ 2 + (C₀ + C) ^ 2 + B₀) := ⟨_, rfl⟩
  have hM_nn : 0 ≤ M_dom := by rw [hM_eq]; positivity
  obtain ⟨r, hr_eq⟩ : ∃ r : ℝ, r = min 1 ((c ^ 2 * |β|) / (2 * M_dom + 1)) := ⟨_, rfl⟩
  have hr_pos : 0 < r := by rw [hr_eq]; exact lt_min zero_lt_one (by positivity)
  refine ⟨C, r, hC_pos, hr_pos, fun p q hk ↦ ?_⟩
  by_cases hp : p = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [betaSmhdDispersionPoly_def, hp]; ring
    · rw [leadingSlowFreq_apply, hp]
      simp only [mul_zero, zero_mul, sub_self, abs_zero]
      positivity
  · have hk_lt : ‖(p, q)‖ < min 1 ((c ^ 2 * |β|) / (2 * M_dom + 1)) := by rwa [hr_eq] at hk
    have hk1 : ‖(p, q)‖ ≤ 1 := le_trans (le_of_lt hk_lt) (min_le_left _ _)
    obtain ⟨hp_le, _, hp2_le, hq2_le, hp2_1, hq2_1, hk2_1⟩ := coord_sq_bounds hk1
    obtain ⟨hS_nn, hS_le⟩ := quad_combo_le (le_of_lt hα_pos) hp2_le hq2_le
    have hw₀_bound : |leadingSlowFreq β A c p q| ≤ C₀ * |p| * ‖(p, q)‖ ^ 2 := by
      rw [leadingSlowFreq_apply, abs_mul, abs_mul, abs_div, abs_sq, abs_of_nonneg hS_nn]
      have h1 : (A ^ 2 / |β|) * |p| * (q ^ 2 + anisotropyRatio A c * p ^ 2) ≤
          (A ^ 2 / |β|) * |p| * ((1 + anisotropyRatio A c) * ‖(p, q)‖ ^ 2) := by
        gcongr
      calc
        A ^ 2 / |β| * |p| * (q ^ 2 + anisotropyRatio A c * p ^ 2)
          ≤ A ^ 2 / |β| * |p| * ((1 + anisotropyRatio A c) * ‖(p, q)‖ ^ 2) := h1
        _ = C₀ * |p| * ‖(p, q)‖ ^ 2 := by rw [hC₀_eq]; ring
    have hB_le : f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2 ≤ B₀ := by
      rw [hB₀_eq]; exact unit_box_energy_bound hp2_1 hq2_1
    have hB : |f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2| ≤ B₀ := by
      rwa [abs_of_nonneg (by positivity)]
    obtain ⟨R, hR_eq⟩ : ∃ R : ℝ, R = C_R * p ^ 2 * ‖(p, q)‖ ^ 4 := ⟨_, rfl⟩
    have hR_nn : 0 ≤ R := by rw [hR_eq]; positivity
    have hw₀_res : |leadingSlowFreq β A c p q ^ 4 -
        (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) * leadingSlowFreq β A c p q ^ 2 -
        (c ^ 2 * β * p) * leadingSlowFreq β A c p q +
        A ^ 2 * p ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2)| ≤ R := by
      have heq : leadingSlowFreq β A c p q ^ 4 -
          (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) * leadingSlowFreq β A c p q ^ 2 -
          (c ^ 2 * β * p) * leadingSlowFreq β A c p q +
          A ^ 2 * p ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2) =
          betaSmhdDispersionPoly f β A c p q (leadingSlowFreq β A c p q) := by
        rw [betaSmhdDispersionPoly_def]; ring
      rw [heq, betaSmhdDispersionPoly_leadingSlowFreq_residual hβ hc, abs_mul, abs_sq]
      clear heq
      have hw0_sq : leadingSlowFreq β A c p q ^ 2 ≤ C₀ ^ 2 * p ^ 2 * ‖(p, q)‖ ^ 4 := by
        calc
          leadingSlowFreq β A c p q ^ 2 = |leadingSlowFreq β A c p q| ^ 2 := (sq_abs _).symm
          _ ≤ (C₀ * |p| * ‖(p, q)‖ ^ 2) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hw₀_bound 2
          _ = C₀ ^ 2 * p ^ 2 * ‖(p, q)‖ ^ 4 := by rw [mul_pow, mul_pow, sq_abs]; ring
      have hfac : |leadingSlowFreq β A c p q ^ 2 -
          (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2)| ≤ B₀ + C₀ ^ 2 := by
        have hk4_1 : ‖(p, q)‖ ^ 4 ≤ 1 := by
          calc
            ‖(p, q)‖ ^ 4 = (‖(p, q)‖ ^ 2) ^ 2 := by ring
            _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hk2_1 2
            _ = 1 := one_pow 2
        have hpk4 : p ^ 2 * ‖(p, q)‖ ^ 4 ≤ 1 := by
          calc
            p ^ 2 * ‖(p, q)‖ ^ 4 ≤ 1 * 1 := mul_le_mul hp2_1 hk4_1 (by positivity) zero_le_one
            _ = 1 := one_mul 1
        have hw0_1 : leadingSlowFreq β A c p q ^ 2 ≤ C₀ ^ 2 := by
          calc
            leadingSlowFreq β A c p q ^ 2 ≤ C₀ ^ 2 * (p ^ 2 * ‖(p, q)‖ ^ 4) := by linarith
            _ ≤ C₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hpk4 (sq_nonneg C₀)
            _ = C₀ ^ 2 := mul_one _
        have hB_nonneg : 0 ≤ f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2 := by positivity
        rw [abs_le]
        constructor <;> linarith [sq_nonneg (leadingSlowFreq β A c p q)]
      calc
        leadingSlowFreq β A c p q ^ 2 *
            |leadingSlowFreq β A c p q ^ 2 -
              (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2)|
          ≤ (C₀ ^ 2 * p ^ 2 * ‖(p, q)‖ ^ 4) * (B₀ + C₀ ^ 2) :=
            mul_le_mul hw0_sq hfac (abs_nonneg _) (by positivity)
        _ = R := by rw [hR_eq, hCR_eq]; ring
    have hL_ne : c ^ 2 * β * p ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sq_pos_of_ne_zero hc).ne' hβ) hp
    have hL_abs : |c ^ 2 * β * p| = c ^ 2 * |β| * |p| := by rw [abs_mul, abs_mul, abs_sq]
    have hδ_le : 2 * R / |c ^ 2 * β * p| ≤ C * |p| * ‖(p, q)‖ ^ 4 := by
      rw [hL_abs, hR_eq]
      have hp_pos : 0 < |p| := abs_pos.2 hp
      have h1 : 2 * (C_R * p ^ 2 * ‖(p, q)‖ ^ 4) / (c ^ 2 * |β| * |p|) =
          (2 * C_R / (c ^ 2 * |β|)) * |p| * ‖(p, q)‖ ^ 4 := by
        have hp2 : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
        rw [hp2]; field_simp
      have hC_ge : 2 * C_R / (c ^ 2 * |β|) ≤ C := by rw [hC_eq]; linarith
      calc
        2 * (C_R * p ^ 2 * ‖(p, q)‖ ^ 4) / (c ^ 2 * |β| * |p|)
          = (2 * C_R / (c ^ 2 * |β|)) * |p| * ‖(p, q)‖ ^ 4 := h1
        _ ≤ C * |p| * ‖(p, q)‖ ^ 4 := by gcongr
    have hk_le_k : ‖(p, q)‖ ^ 2 ≤ ‖(p, q)‖ := pow_two_le_self (norm_nonneg (p, q)) hk1
    have hk4_le_k : ‖(p, q)‖ ^ 4 ≤ ‖(p, q)‖ := pow_four_le_self (norm_nonneg (p, q)) hk1
    have hw0_k : |leadingSlowFreq β A c p q| ≤ C₀ * |p| * ‖(p, q)‖ :=
      le_trans hw₀_bound (by gcongr)
    have hδ_k : 2 * R / |c ^ 2 * β * p| ≤ C * |p| * ‖(p, q)‖ :=
      le_trans hδ_le (by gcongr)
    have hsmall : M_dom * ‖(p, q)‖ ≤ (c ^ 2 * |β|) / 2 := by
      have hk_small : ‖(p, q)‖ ≤ (c ^ 2 * |β|) / (2 * M_dom + 1) :=
        le_trans (le_of_lt hk_lt) (min_le_right _ _)
      have hk_mul : ‖(p, q)‖ * (2 * M_dom + 1) ≤ c ^ 2 * |β| :=
        (le_div_iff₀ (by positivity)).1 hk_small
      exact small_mul_dom_le (norm_nonneg (p, q)) hM_nn hk_mul
    have hdom := quartic_dom_of_p_k_bounds hC₀_nn (le_of_lt hC_pos) (by positivity)
      (abs_nonneg p) hk1 (le_trans hp_le hk1) hw0_k hδ_k hB (hM_eq ▸ hsmall)
    have hdom' : (2 * |leadingSlowFreq β A c p q| + 2 * R / |c ^ 2 * β * p|) *
        ((|leadingSlowFreq β A c p q| + 2 * R / |c ^ 2 * β * p|) ^ 2 +
          leadingSlowFreq β A c p q ^ 2 +
          |f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2|) ≤
        |c ^ 2 * β * p| / 2 := by
      nth_rw 3 [hL_abs]
      exact hdom
    obtain ⟨ω, hω_eq, hω_bound⟩ := exists_quartic_root_near hL_ne hR_nn hw₀_res hdom'
    refine ⟨ω, ?_, ?_⟩
    · rw [betaSmhdDispersionPoly_def]
      linarith
    · have hk5 : |p| * ‖(p, q)‖ ^ 4 ≤ ‖(p, q)‖ ^ 5 := by
        calc
          |p| * ‖(p, q)‖ ^ 4 ≤ ‖(p, q)‖ * ‖(p, q)‖ ^ 4 :=
            mul_le_mul_of_nonneg_right hp_le (pow_nonneg (norm_nonneg _) 4)
          _ = ‖(p, q)‖ ^ 5 := by ring
      calc
        |ω - leadingSlowFreq β A c p q| ≤ 2 * R / |c ^ 2 * β * p| := hω_bound
        _ ≤ C * |p| * ‖(p, q)‖ ^ 4 := hδ_le
        _ = C * (|p| * ‖(p, q)‖ ^ 4) := by ring
        _ ≤ C * ‖(p, q)‖ ^ 5 := mul_le_mul_of_nonneg_left hk5 (le_of_lt hC_pos)

private lemma secondOrder_residual_est {w₂ S k C₀ m α₁ f β A c p q : ℝ}
    (_hC₀ : 0 ≤ C₀) (_hα₁ : 0 < α₁) (_hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (_hp2_1 : p ^ 2 ≤ 1) (hp2_k : p ^ 2 ≤ k ^ 2) (hq2_k : q ^ 2 ≤ k ^ 2)
    (hS0 : 0 ≤ S) (hSk : S ≤ α₁ * k ^ 2) (hw2 : |w₂| ≤ C₀ * |p| * k ^ 2) :
    |w₂ ^ 4 - w₂ ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) +
        (A ^ 4 * f ^ 2 / β ^ 2) * p ^ 2 * S ^ 2 * (2 * m ^ 2 * S - m ^ 4 * S ^ 2)| ≤
      (C₀ ^ 4 + C₀ ^ 2 * (2 * c ^ 2 + 2 * A ^ 2) +
        (A ^ 4 * f ^ 2 / β ^ 2) * α₁ ^ 2 * (2 * m ^ 2 * α₁ + m ^ 4 * α₁ ^ 2)) *
        p ^ 2 * k ^ 6 := by
  have hk2_1 : k ^ 2 ≤ 1 := by nlinarith
  have hw2_sq : w₂ ^ 2 ≤ C₀ ^ 2 * p ^ 2 * k ^ 4 := by
    calc
      w₂ ^ 2 = |w₂| ^ 2 := (sq_abs w₂).symm
      _ ≤ (C₀ * |p| * k ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg w₂) hw2 2
      _ = C₀ ^ 2 * p ^ 2 * k ^ 4 := by rw [mul_pow, mul_pow, sq_abs]; ring
  have hw2_four : w₂ ^ 4 ≤ C₀ ^ 4 * p ^ 2 * k ^ 6 := by
    have h1 : w₂ ^ 4 ≤ (C₀ ^ 2 * p ^ 2 * k ^ 4) ^ 2 := by
      calc
        w₂ ^ 4 = (w₂ ^ 2) ^ 2 := by ring
        _ ≤ (C₀ ^ 2 * p ^ 2 * k ^ 4) ^ 2 := pow_le_pow_left₀ (sq_nonneg w₂) hw2_sq 2
    have h2 : p ^ 2 * k ^ 2 ≤ 1 := by nlinarith
    calc
      w₂ ^ 4 ≤ (C₀ ^ 2 * p ^ 2 * k ^ 4) ^ 2 := h1
      _ = C₀ ^ 4 * p ^ 2 * k ^ 6 * (p ^ 2 * k ^ 2) := by ring
      _ ≤ C₀ ^ 4 * p ^ 2 * k ^ 6 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C₀ ^ 4 * p ^ 2 * k ^ 6 := mul_one _
  have hterm2 : w₂ ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) ≤
      C₀ ^ 2 * (2 * c ^ 2 + 2 * A ^ 2) * p ^ 2 * k ^ 6 := by
    have hk_part : c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2 ≤
        (2 * c ^ 2 + 2 * A ^ 2) * k ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg A]
    calc
      w₂ ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2)
        ≤ (C₀ ^ 2 * p ^ 2 * k ^ 4) * ((2 * c ^ 2 + 2 * A ^ 2) * k ^ 2) :=
          mul_le_mul hw2_sq hk_part (by positivity) (by positivity)
      _ = C₀ ^ 2 * (2 * c ^ 2 + 2 * A ^ 2) * p ^ 2 * k ^ 6 := by ring
  have hS2 : S ^ 2 ≤ α₁ ^ 2 * k ^ 4 := by
    calc
      S ^ 2 ≤ (α₁ * k ^ 2) ^ 2 := pow_le_pow_left₀ hS0 hSk 2
      _ = α₁ ^ 2 * k ^ 4 := by ring
  have hS_lin : |2 * m ^ 2 * S - m ^ 4 * S ^ 2| ≤
      (2 * m ^ 2 * α₁ + m ^ 4 * α₁ ^ 2) * k ^ 2 := by
    have hS2_k2 : S ^ 2 ≤ α₁ ^ 2 * k ^ 2 := by
      calc
        S ^ 2 ≤ α₁ ^ 2 * k ^ 4 := hS2
        _ = α₁ ^ 2 * k ^ 2 * k ^ 2 := by ring
        _ ≤ α₁ ^ 2 * k ^ 2 * 1 := mul_le_mul_of_nonneg_left hk2_1 (by positivity)
        _ = α₁ ^ 2 * k ^ 2 := mul_one _
    have hmS0 : 0 ≤ m ^ 2 * S := mul_nonneg (sq_nonneg m) hS0
    have hmS_le : m ^ 2 * S ≤ m ^ 2 * α₁ * k ^ 2 := by
      calc
        m ^ 2 * S ≤ m ^ 2 * (α₁ * k ^ 2) := mul_le_mul_of_nonneg_left hSk (sq_nonneg m)
        _ = m ^ 2 * α₁ * k ^ 2 := by ring
    have hm4S2_0 : 0 ≤ m ^ 4 * S ^ 2 := by positivity
    have hm4S2_le : m ^ 4 * S ^ 2 ≤ m ^ 4 * α₁ ^ 2 * k ^ 2 := by
      calc
        m ^ 4 * S ^ 2 ≤ m ^ 4 * (α₁ ^ 2 * k ^ 2) := mul_le_mul_of_nonneg_left hS2_k2 (by positivity)
        _ = m ^ 4 * α₁ ^ 2 * k ^ 2 := by ring
    rw [abs_le]
    constructor <;> linarith
  have hterm3 : |(A ^ 4 * f ^ 2 / β ^ 2) * p ^ 2 * S ^ 2 * (2 * m ^ 2 * S - m ^ 4 * S ^ 2)| ≤
      (A ^ 4 * f ^ 2 / β ^ 2) * α₁ ^ 2 * (2 * m ^ 2 * α₁ + m ^ 4 * α₁ ^ 2) * p ^ 2 * k ^ 6 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      (A ^ 4 * f ^ 2 / β ^ 2) * p ^ 2 * S ^ 2 * |2 * m ^ 2 * S - m ^ 4 * S ^ 2|
        ≤ ((A ^ 4 * f ^ 2 / β ^ 2) * p ^ 2 * (α₁ ^ 2 * k ^ 4)) *
            ((2 * m ^ 2 * α₁ + m ^ 4 * α₁ ^ 2) * k ^ 2) := by
          have h1 : (A ^ 4 * f ^ 2 / β ^ 2) * p ^ 2 * S ^ 2 ≤
              (A ^ 4 * f ^ 2 / β ^ 2) * p ^ 2 * (α₁ ^ 2 * k ^ 4) := by gcongr
          exact mul_le_mul h1 hS_lin (abs_nonneg _) (by positivity)
      _ = (A ^ 4 * f ^ 2 / β ^ 2) * α₁ ^ 2 *
            (2 * m ^ 2 * α₁ + m ^ 4 * α₁ ^ 2) * p ^ 2 * k ^ 6 := by ring
  have h1 := abs_add_le
    (w₂ ^ 4 - w₂ ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2))
    ((A ^ 4 * f ^ 2 / β ^ 2) * p ^ 2 * S ^ 2 * (2 * m ^ 2 * S - m ^ 4 * S ^ 2))
  have h2 := abs_sub_le (w₂ ^ 4) 0 (w₂ ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2))
  have h2_nn : 0 ≤ w₂ ^ 4 := by
    have : w₂ ^ 4 = (w₂ ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have h2_nn2 : 0 ≤ w₂ ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) := by positivity
  rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg h2_nn, abs_of_nonneg h2_nn2] at h2
  calc
    |w₂ ^ 4 - w₂ ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) +
        (A ^ 4 * f ^ 2 / β ^ 2) * p ^ 2 * S ^ 2 * (2 * m ^ 2 * S - m ^ 4 * S ^ 2)|
      ≤ w₂ ^ 4 + w₂ ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) +
          |(A ^ 4 * f ^ 2 / β ^ 2) * p ^ 2 * S ^ 2 * (2 * m ^ 2 * S - m ^ 4 * S ^ 2)| := by
        linarith
    _ ≤ C₀ ^ 4 * p ^ 2 * k ^ 6 + C₀ ^ 2 * (2 * c ^ 2 + 2 * A ^ 2) * p ^ 2 * k ^ 6 +
          (A ^ 4 * f ^ 2 / β ^ 2) * α₁ ^ 2 *
            (2 * m ^ 2 * α₁ + m ^ 4 * α₁ ^ 2) * p ^ 2 * k ^ 6 := by
        linarith
    _ = (C₀ ^ 4 + C₀ ^ 2 * (2 * c ^ 2 + 2 * A ^ 2) +
          (A ^ 4 * f ^ 2 / β ^ 2) * α₁ ^ 2 * (2 * m ^ 2 * α₁ + m ^ 4 * α₁ ^ 2)) *
          p ^ 2 * k ^ 6 := by ring

/-- Existence of a slow root of `betaSmhdDispersionPoly` near $(p, q) = (0, 0)$ with
$|\omega - \omega_2(p, q)| = O(\|(p, q)\|^7)$ as $(p, q) \to 0$. -/
theorem exists_betaSmhd_root_secondOrder_asymptotic {f β A c : ℝ}
    (hβ : β ≠ 0) (hc : c ≠ 0) :
    ∃ (C : ℝ) (r : ℝ), 0 < C ∧ 0 < r ∧
      ∀ p q : ℝ, ‖(p, q)‖ < r →
        ∃ ω : ℝ, betaSmhdDispersionPoly f β A c p q ω = 0 ∧
          |ω - secondOrderSlowFreq f β A c p q| ≤ C * ‖(p, q)‖ ^ 7 := by
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  have hcb_pos : 0 < c ^ 2 * |β| := mul_pos (sq_pos_of_ne_zero hc) (abs_pos.2 hβ)
  obtain ⟨m, hm_eq⟩ : ∃ m : ℝ, m = magRossbyRadius f β A c := ⟨_, rfl⟩
  obtain ⟨α₁, hα₁_eq⟩ : ∃ α₁ : ℝ, α₁ = 1 + anisotropyRatio A c := ⟨_, rfl⟩
  have hα₁_pos : 0 < α₁ := by rw [hα₁_eq]; positivity
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℝ, C₀ = (A ^ 2 / |β|) * α₁ * (1 + m ^ 2 * α₁) := ⟨_, rfl⟩
  have hC₀_nn : 0 ≤ C₀ := by rw [hC₀_eq]; positivity
  obtain ⟨B₀, hB₀_eq⟩ : ∃ B₀ : ℝ, B₀ = f ^ 2 + 2 * c ^ 2 + 2 * A ^ 2 := ⟨_, rfl⟩
  have hB₀_nn : 0 ≤ B₀ := by rw [hB₀_eq]; positivity
  obtain ⟨C_R, hCR_eq⟩ : ∃ C_R : ℝ,
      C_R = C₀ ^ 4 + C₀ ^ 2 * (2 * c ^ 2 + 2 * A ^ 2) +
        (A ^ 4 * f ^ 2 / β ^ 2) * α₁ ^ 2 * (2 * m ^ 2 * α₁ + m ^ 4 * α₁ ^ 2) := ⟨_, rfl⟩
  have hCR_nn : 0 ≤ C_R := by rw [hCR_eq]; positivity
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, C = 2 * C_R / (c ^ 2 * |β|) + 1 := ⟨_, rfl⟩
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  obtain ⟨M_dom, hM_eq⟩ : ∃ M_dom : ℝ,
      M_dom = (2 * C₀ + C) * ((C₀ + C) ^ 2 + (C₀ + C) ^ 2 + B₀) := ⟨_, rfl⟩
  have hM_nn : 0 ≤ M_dom := by rw [hM_eq]; positivity
  obtain ⟨r, hr_eq⟩ : ∃ r : ℝ, r = min 1 ((c ^ 2 * |β|) / (2 * M_dom + 1)) := ⟨_, rfl⟩
  have hr_pos : 0 < r := by rw [hr_eq]; exact lt_min zero_lt_one (by positivity)
  refine ⟨C, r, hC_pos, hr_pos, fun p q hk ↦ ?_⟩
  by_cases hp : p = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [betaSmhdDispersionPoly_def, hp]; ring
    · rw [secondOrderSlowFreq_apply, leadingSlowFreq_apply, hp]
      simp only [mul_zero, zero_mul, sub_self, abs_zero]
      positivity
  · have hk_lt : ‖(p, q)‖ < min 1 ((c ^ 2 * |β|) / (2 * M_dom + 1)) := by rwa [hr_eq] at hk
    have hk1 : ‖(p, q)‖ ≤ 1 := le_trans (le_of_lt hk_lt) (min_le_left _ _)
    obtain ⟨hp_le, _, hp2_le, hq2_le, hp2_1, hq2_1, hk2_1⟩ := coord_sq_bounds hk1
    obtain ⟨hS_nn, hS_le'⟩ := quad_combo_le (le_of_lt hα_pos) hp2_le hq2_le
    have hS_le : q ^ 2 + anisotropyRatio A c * p ^ 2 ≤ α₁ * ‖(p, q)‖ ^ 2 := by
      rwa [hα₁_eq]
    have hw₂_bound : |secondOrderSlowFreq f β A c p q| ≤ C₀ * |p| * ‖(p, q)‖ ^ 2 := by
      rw [secondOrderSlowFreq_apply, leadingSlowFreq_apply, abs_mul, abs_mul, abs_mul,
        abs_div, abs_sq, abs_of_nonneg hS_nn]
      have hfac1 : |1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)| ≤
          1 + m ^ 2 * α₁ := by
        rw [← hm_eq, abs_le]
        have hmS : m ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) ≤ m ^ 2 * α₁ := by
          calc
            m ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)
              ≤ m ^ 2 * (α₁ * ‖(p, q)‖ ^ 2) := mul_le_mul_of_nonneg_left hS_le (sq_nonneg m)
            _ = (m ^ 2 * α₁) * ‖(p, q)‖ ^ 2 := by ring
            _ ≤ (m ^ 2 * α₁) * 1 := mul_le_mul_of_nonneg_left hk2_1 (by positivity)
            _ = m ^ 2 * α₁ := mul_one _
        have hmS_nn : 0 ≤ m ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by positivity
        constructor <;> linarith
      have hfac0 : (A ^ 2 / |β|) * |p| * (q ^ 2 + anisotropyRatio A c * p ^ 2) ≤
          (A ^ 2 / |β|) * |p| * (α₁ * ‖(p, q)‖ ^ 2) := by
        gcongr
      calc
        (A ^ 2 / |β| * |p| * (q ^ 2 + anisotropyRatio A c * p ^ 2)) *
            |1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)|
          ≤ (A ^ 2 / |β| * |p| * (α₁ * ‖(p, q)‖ ^ 2)) * (1 + m ^ 2 * α₁) :=
            mul_le_mul hfac0 hfac1 (abs_nonneg _) (by positivity)
        _ = C₀ * |p| * ‖(p, q)‖ ^ 2 := by rw [hC₀_eq]; ring
    have hB_le : f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2 ≤ B₀ := by
      rw [hB₀_eq]; exact unit_box_energy_bound hp2_1 hq2_1
    have hB : |f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2| ≤ B₀ := by
      rwa [abs_of_nonneg (by positivity)]
    obtain ⟨R, hR_eq⟩ : ∃ R : ℝ, R = C_R * p ^ 2 * ‖(p, q)‖ ^ 6 := ⟨_, rfl⟩
    have hR_nn : 0 ≤ R := by rw [hR_eq]; positivity
    have hw₂_res : |secondOrderSlowFreq f β A c p q ^ 4 -
        (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) *
          secondOrderSlowFreq f β A c p q ^ 2 -
        (c ^ 2 * β * p) * secondOrderSlowFreq f β A c p q +
        A ^ 2 * p ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2)| ≤ R := by
      have heq : secondOrderSlowFreq f β A c p q ^ 4 -
          (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) *
            secondOrderSlowFreq f β A c p q ^ 2 -
          (c ^ 2 * β * p) * secondOrderSlowFreq f β A c p q +
          A ^ 2 * p ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2) =
          betaSmhdDispersionPoly f β A c p q (secondOrderSlowFreq f β A c p q) := by
        rw [betaSmhdDispersionPoly_def]; ring
      rw [heq, betaSmhdDispersionPoly_secondOrder_residual hβ hc, ← hm_eq, hR_eq, hCR_eq]
      exact secondOrder_residual_est hC₀_nn hα₁_pos (norm_nonneg (p, q)) hk1 hp2_1 hp2_le
        hq2_le hS_nn hS_le hw₂_bound
    have hL_ne : c ^ 2 * β * p ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sq_pos_of_ne_zero hc).ne' hβ) hp
    have hL_abs : |c ^ 2 * β * p| = c ^ 2 * |β| * |p| := by rw [abs_mul, abs_mul, abs_sq]
    have hδ_le : 2 * R / |c ^ 2 * β * p| ≤ C * |p| * ‖(p, q)‖ ^ 6 := by
      rw [hL_abs, hR_eq]
      have hp_pos : 0 < |p| := abs_pos.2 hp
      have h1 : 2 * (C_R * p ^ 2 * ‖(p, q)‖ ^ 6) / (c ^ 2 * |β| * |p|) =
          (2 * C_R / (c ^ 2 * |β|)) * |p| * ‖(p, q)‖ ^ 6 := by
        have hp2 : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
        rw [hp2]; field_simp
      have hC_ge : 2 * C_R / (c ^ 2 * |β|) ≤ C := by rw [hC_eq]; linarith
      calc
        2 * (C_R * p ^ 2 * ‖(p, q)‖ ^ 6) / (c ^ 2 * |β| * |p|)
          = (2 * C_R / (c ^ 2 * |β|)) * |p| * ‖(p, q)‖ ^ 6 := h1
        _ ≤ C * |p| * ‖(p, q)‖ ^ 6 := by gcongr
    have hk_le_k : ‖(p, q)‖ ^ 2 ≤ ‖(p, q)‖ := pow_two_le_self (norm_nonneg (p, q)) hk1
    have hk6_le_k : ‖(p, q)‖ ^ 6 ≤ ‖(p, q)‖ := pow_six_le_self (norm_nonneg (p, q)) hk1
    have hw2_k : |secondOrderSlowFreq f β A c p q| ≤ C₀ * |p| * ‖(p, q)‖ :=
      le_trans hw₂_bound (by gcongr)
    have hδ_k : 2 * R / |c ^ 2 * β * p| ≤ C * |p| * ‖(p, q)‖ :=
      le_trans hδ_le (by gcongr)
    have hsmall : M_dom * ‖(p, q)‖ ≤ (c ^ 2 * |β|) / 2 := by
      have hk_small : ‖(p, q)‖ ≤ (c ^ 2 * |β|) / (2 * M_dom + 1) :=
        le_trans (le_of_lt hk_lt) (min_le_right _ _)
      have hk_mul : ‖(p, q)‖ * (2 * M_dom + 1) ≤ c ^ 2 * |β| :=
        (le_div_iff₀ (by positivity)).1 hk_small
      exact small_mul_dom_le (norm_nonneg (p, q)) hM_nn hk_mul
    have hdom := quartic_dom_of_p_k_bounds hC₀_nn (le_of_lt hC_pos) (by positivity)
      (abs_nonneg p) hk1 (le_trans hp_le hk1) hw2_k hδ_k hB (hM_eq ▸ hsmall)
    have hdom' : (2 * |secondOrderSlowFreq f β A c p q| + 2 * R / |c ^ 2 * β * p|) *
        ((|secondOrderSlowFreq f β A c p q| + 2 * R / |c ^ 2 * β * p|) ^ 2 +
          secondOrderSlowFreq f β A c p q ^ 2 +
          |f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2|) ≤
        |c ^ 2 * β * p| / 2 := by
      nth_rw 3 [hL_abs]
      exact hdom
    obtain ⟨ω, hω_eq, hω_bound⟩ := exists_quartic_root_near hL_ne hR_nn hw₂_res hdom'
    refine ⟨ω, ?_, ?_⟩
    · rw [betaSmhdDispersionPoly_def]
      linarith
    · have hk7 : |p| * ‖(p, q)‖ ^ 6 ≤ ‖(p, q)‖ ^ 7 := by
        calc
          |p| * ‖(p, q)‖ ^ 6 ≤ ‖(p, q)‖ * ‖(p, q)‖ ^ 6 :=
            mul_le_mul_of_nonneg_right hp_le (pow_nonneg (norm_nonneg _) 6)
          _ = ‖(p, q)‖ ^ 7 := by ring
      calc
        |ω - secondOrderSlowFreq f β A c p q| ≤ 2 * R / |c ^ 2 * β * p| := hω_bound
        _ ≤ C * |p| * ‖(p, q)‖ ^ 6 := hδ_le
        _ = C * (|p| * ‖(p, q)‖ ^ 6) := by ring
        _ ≤ C * ‖(p, q)‖ ^ 7 := mul_le_mul_of_nonneg_left hk7 (le_of_lt hC_pos)

/-- Padé approximant agrees with the second-order expansion `secondOrderSlowFreq` up to
$O(\|(p, q)\|^7)$ as $(p, q) \to 0$. -/
theorem padeSlowFreq_sub_secondOrder_asymptotic {f β A c : ℝ}
    (hβ : β ≠ 0) (hc : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ,
      |padeSlowFreq f β A c p q - secondOrderSlowFreq f β A c p q| ≤ C * ‖(p, q)‖ ^ 7 := by
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  obtain ⟨m, hm_eq⟩ : ∃ m : ℝ, m = magRossbyRadius f β A c := ⟨_, rfl⟩
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ,
      C = (A ^ 2 / |β|) * m ^ 4 * (1 + anisotropyRatio A c) ^ 3 + 1 := ⟨_, rfl⟩
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  refine ⟨C, hC_pos, fun p q ↦ ?_⟩
  have hp_le_k : |p| ≤ ‖(p, q)‖ := norm_fst_le (p, q)
  have hq_le_k : |q| ≤ ‖(p, q)‖ := norm_snd_le (p, q)
  have hp2 : p ^ 2 ≤ ‖(p, q)‖ ^ 2 := by
    calc
      p ^ 2 = |p| ^ 2 := (sq_abs p).symm
      _ ≤ ‖(p, q)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg p) hp_le_k 2
  have hq2 : q ^ 2 ≤ ‖(p, q)‖ ^ 2 := by
    calc
      q ^ 2 = |q| ^ 2 := (sq_abs q).symm
      _ ≤ ‖(p, q)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg q) hq_le_k 2
  obtain ⟨hS_nn, hS_le⟩ := quad_combo_le (le_of_lt hα_pos) hp2 hq2
  have hden_ge : 1 ≤ 1 + m ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by
    nlinarith [sq_nonneg m]
  have hden_pos : 0 < 1 + m ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by linarith
  have hdiff : padeSlowFreq f β A c p q - secondOrderSlowFreq f β A c p q =
      (A ^ 2 / β) * p * m ^ 4 * (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 3 /
        (1 + m ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) := by
    rw [padeSlowFreq_apply, secondOrderSlowFreq_apply, leadingSlowFreq_apply, ← hm_eq]
    field_simp
    ring
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  have hm4 : |m ^ 4| = m ^ 4 := abs_of_nonneg (by positivity)
  have hnum : |(A ^ 2 / β) * p * m ^ 4 * (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 3| ≤
      (A ^ 2 / |β|) * m ^ 4 * (1 + anisotropyRatio A c) ^ 3 * ‖(p, q)‖ ^ 7 := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_sq, hm4, abs_pow, abs_of_nonneg hS_nn]
    have hS3 : (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 3 ≤
        ((1 + anisotropyRatio A c) * ‖(p, q)‖ ^ 2) ^ 3 :=
      pow_le_pow_left₀ hS_nn hS_le 3
    calc
      A ^ 2 / |β| * |p| * m ^ 4 * (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 3
        ≤ A ^ 2 / |β| * ‖(p, q)‖ * m ^ 4 * ((1 + anisotropyRatio A c) * ‖(p, q)‖ ^ 2) ^ 3 := by
          gcongr
      _ = (A ^ 2 / |β|) * m ^ 4 * (1 + anisotropyRatio A c) ^ 3 * ‖(p, q)‖ ^ 7 := by ring
  calc
    |(A ^ 2 / β) * p * m ^ 4 * (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 3| /
        (1 + m ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))
      ≤ |(A ^ 2 / β) * p * m ^ 4 * (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 3| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden_ge
    _ = |(A ^ 2 / β) * p * m ^ 4 * (q ^ 2 + anisotropyRatio A c * p ^ 2) ^ 3| := div_one _
    _ ≤ (A ^ 2 / |β|) * m ^ 4 * (1 + anisotropyRatio A c) ^ 3 * ‖(p, q)‖ ^ 7 := hnum
    _ ≤ C * ‖(p, q)‖ ^ 7 := by
        have : (A ^ 2 / |β|) * m ^ 4 * (1 + anisotropyRatio A c) ^ 3 ≤ C := by
          rw [hC_eq]; linarith
        gcongr

end Papers.arxiv_2607_07654
