module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Maeta, "Biharmonic rotational surfaces
   in the four-dimensional Euclidean space are minimal", arXiv:2605.09587 (v1),
   https://arxiv.org/abs/2605.09587v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_09587/README.md.
-/

public import Papers.arxiv_2605_09587.TaylorCoefficients

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exclusion of Non-Minimal Case (VI)

This module formalizes Section 3.6 (`\label{secB3}`, Proposition `\ref{prop-case2}`) of Shun Maeta,
*Biharmonic rotational surfaces in the four-dimensional Euclidean space are minimal*
(`arXiv:2605.09587v1`):

- **Exclusion of Case (VI) (`not_caseVI`)**:
  when $c \not\equiv 0$, $\det(P, Q) = 0$, and $P \ne 0$, rotating $(x, y)$ and translating $\tau$
  normalizes $q(\tau) = (\alpha\tau, 0)$ with $\alpha > 0$.
  Writing $c(\tau) = c_0 + c_1\tau + \cdots$ and $r(\tau) = r_0 + r_1\tau + \cdots$ ($r_0 > 0$):
  1. **Case 1 ($c_0 = 0$)**: $c \not\equiv 0 \implies c_1 \ne 0$, while order-2 compatibility
     gives $c_1 r_0 = 0$, contradicting $r_0 > 0$.
  2. **Case 2 ($c_0 \ne 0$)**: order-0 compatibility gives $r_1 = 0$, and order-2 compatibility
     gives $c_1 r_0 (3 c_0 r_0 + 2) = 0$, so $c_1 = 0$ or $c_0 r_0 = -2/3$.
     - **Subcase 2b ($c_0 r_0 = -2/3$)**: order-4 compatibility gives $-\frac{34}{9} c_1 r_0 = 0$,
       forcing $c_1 = 0$ and reducing to Subcase 2a.
     - **Subcase 2a ($c_1 = 0$)**: orders 3 and 5 yield $3 A + 2 t^3 + 7 t^2 + 4 t = 0$ and
       $15 A(t + 1) + 5 t^4 + 27 t^3 + 35 t^2 + 8 t = 0$ ($A = \alpha^2 r_0^2 > 0$, $t = c_0 r_0$),
       so $5 t^3 + 18 t^2 + 20 t + 12 = 0$, placing $t \in (-12/5, -9/4)$, where
       $2 t^2 + 7 t + 4 < 0$ and hence $3 A = -t(2 t^2 + 7 t + 4) < 0$, a contradiction.

## Main declarations

- `Papers.arxiv_2605_09587.not_caseVI`.

## Source correspondence

- Section 3.6 (`\label{secB3}`, lines 603–753): Proposition `\ref{prop-case2}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_09587

private lemma exists_angle_unit (u v : ℝ) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ θ : ℝ, Real.cos θ * u + Real.sin θ * v > 0 ∧
      -Real.sin θ * u + Real.cos θ * v = 0 := by
  have hnorm_sq : 0 < u ^ 2 + v ^ 2 := by
    rcases huv with hu | hv
    · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]
    · nlinarith [sq_nonneg u, sq_pos_of_ne_zero hv]
  let R := Real.sqrt (u ^ 2 + v ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr hnorm_sq
  have hR2 : R ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hnorm_sq.le
  have hunit : (u / R) ^ 2 + (v / R) ^ 2 = 1 := by
    field_simp [hR.ne']; exact hR2.symm
  by_cases hv0 : 0 ≤ v
  · refine ⟨Real.arccos (u / R), ?_, ?_⟩
    · have hcos : Real.cos (Real.arccos (u / R)) = u / R := by
        apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (Real.arccos (u / R)) = v / R := by
        rw [Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (v / R) ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq (div_nonneg hv0 hR.le)]
      rw [hcos, hsin]
      have : (u / R) * u + (v / R) * v = R := by
        field_simp [hR.ne']; exact hR2.symm
      linarith
    · have hcos : Real.cos (Real.arccos (u / R)) = u / R := by
        apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (Real.arccos (u / R)) = v / R := by
        rw [Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (v / R) ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq (div_nonneg hv0 hR.le)]
      rw [hcos, hsin]; ring
  · push Not at hv0
    refine ⟨-Real.arccos (u / R), ?_, ?_⟩
    · have hcos : Real.cos (-Real.arccos (u / R)) = u / R := by
        rw [Real.cos_neg]; apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (-Real.arccos (u / R)) = v / R := by
        rw [Real.sin_neg, Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (v / R) ^ 2 := by linarith
        have hv_neg : 0 ≤ -(v / R) := by
          rw [← neg_div]; exact div_nonneg (neg_nonneg.mpr hv0.le) hR.le
        have hsq' : (v / R) ^ 2 = (-(v / R)) ^ 2 := by ring
        rw [hsq, hsq', Real.sqrt_sq hv_neg]; ring
      rw [hcos, hsin]
      have : (u / R) * u + (v / R) * v = R := by
        field_simp [hR.ne']; exact hR2.symm
      linarith
    · have hcos : Real.cos (-Real.arccos (u / R)) = u / R := by
        rw [Real.cos_neg]; apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (-Real.arccos (u / R)) = v / R := by
        rw [Real.sin_neg, Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (v / R) ^ 2 := by linarith
        have hv_neg : 0 ≤ -(v / R) := by
          rw [← neg_div]; exact div_nonneg (neg_nonneg.mpr hv0.le) hR.le
        have hsq' : (v / R) ^ 2 = (-(v / R)) ^ 2 := by ring
        rw [hsq, hsq', Real.sqrt_sq hv_neg]; ring
      rw [hcos, hsin]; ring

/-- Subcase 2a algebraic contradiction: $3 A + 2 t^3 + 7 t^2 + 4 t = 0$ and
$15 A(t + 1) + 5 t^4 + 27 t^3 + 35 t^2 + 8 t = 0$ cannot hold with $A > 0$. -/
private lemma caseVI_subcase2a_contra {A t : ℝ} (hA : 0 < A)
    (heq1 : 3 * A + 2 * t ^ 3 + 7 * t ^ 2 + 4 * t = 0)
    (heq2 : 15 * A * (t + 1) + 5 * t ^ 4 + 27 * t ^ 3 + 35 * t ^ 2 + 8 * t = 0) : False := by
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0] at heq1
    linarith
  have hprod : t * (5 * t ^ 3 + 18 * t ^ 2 + 20 * t + 12) = 0 := by
    linear_combination 5 * (t + 1) * heq1 - heq2
  have hcubic : 5 * t ^ 3 + 18 * t ^ 2 + 20 * t + 12 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left ht_ne
  have ht_lt : t < -(9 / 4 : ℝ) := by
    by_contra hge
    push Not at hge
    set s := t + 9 / 4
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have ht_eq : t = s - 9 / 4 := by dsimp [s]; ring
    rw [ht_eq] at hcubic
    have hpos : 0 < 5 * (s - 9 / 4) ^ 3 + 18 * (s - 9 / 4) ^ 2 + 20 * (s - 9 / 4) + 12 := by
      have hid : 5 * (s - 9 / 4) ^ 3 + 18 * (s - 9 / 4) ^ 2 + 20 * (s - 9 / 4) + 12 =
          5 * s * (s - 63 / 40) ^ 2 + (811 / 320 : ℝ) * s + 75 / 64 := by ring
      rw [hid]
      nlinarith [sq_nonneg (s - 63 / 40)]
    linarith
  have ht_gt : -(12 / 5 : ℝ) < t := by
    by_contra hle
    push Not at hle
    set u := -(12 / 5 : ℝ) - t
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have ht_eq : t = -(12 / 5 : ℝ) - u := by dsimp [u]; ring
    rw [ht_eq] at hcubic
    have hneg : 5 * (-(12 / 5 : ℝ) - u) ^ 3 + 18 * (-(12 / 5 : ℝ) - u) ^ 2 +
        20 * (-(12 / 5 : ℝ) - u) + 12 < 0 := by
      have hid : 5 * (-(12 / 5 : ℝ) - u) ^ 3 + 18 * (-(12 / 5 : ℝ) - u) ^ 2 +
          20 * (-(12 / 5 : ℝ) - u) + 12 =
          -(5 * u ^ 3 + 18 * u ^ 2 + 20 * u + 36 / 25) := by ring
      rw [hid]
      nlinarith [sq_nonneg u]
    linarith
  have hphi_neg : 2 * t ^ 2 + 7 * t + 4 < 0 := by
    have h1 : t + 12 / 5 > 0 := by linarith
    have h2 : t + 9 / 4 < 0 := by linarith
    have hprod : (t + 12 / 5) * (t + 9 / 4) < 0 := mul_neg_of_pos_of_neg h1 h2
    nlinarith [hprod]
  have ht_neg : t < 0 := by linarith
  have h3A_neg : 3 * A < 0 := by
    have hprod : 0 < t * (2 * t ^ 2 + 7 * t + 4) := mul_pos_of_neg_of_neg ht_neg hphi_neg
    linarith [hprod]
  linarith

/-- **Exclusion of Case (VI)**:
$c \not\equiv 0$, $\det(P, Q) = 0$, and $P \ne 0$ cannot occur. -/
theorem not_caseVI (S : BiharmonicTauSystem)
    (hc : ∃ τ, S.c τ ≠ 0)
    (hdet : deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0 = 0)
    (hne : deriv S.a 0 ≠ 0 ∨ deriv S.b 0 ≠ 0) : False := by
  set p₁ := deriv S.a 0
  set p₂ := deriv S.b 0
  obtain ⟨θ, hα_pos, horth⟩ := exists_angle_unit p₁ p₂ hne
  let S₁ := S.rotate (-θ)
  set α := Real.cos θ * p₁ + Real.sin θ * p₂
  set α₀ := Real.cos θ * S.a 0 + Real.sin θ * S.b 0
  have ha₁ : ∀ τ, S₁.a τ = α * τ + α₀ := by
    intro τ
    simp only [S₁, BiharmonicTauSystem.rotate_a, Real.cos_neg, Real.sin_neg,
      neg_mul, sub_neg_eq_add]
    rw [S.a_eq_affine τ, S.b_eq_affine τ]
    dsimp [α, α₀, p₁, p₂]; ring
  have hb₁_const : -Real.sin θ * S.a 0 + Real.cos θ * S.b 0 = 0 := by
    set w := -Real.sin θ * S.a 0 + Real.cos θ * S.b 0
    have hw1 : p₁ * w = 0 := by
      dsimp [w, p₁, p₂] at horth ⊢
      linear_combination Real.cos θ * hdet + S.a 0 * horth
    have hw2 : p₂ * w = 0 := by
      dsimp [w, p₁, p₂] at horth ⊢
      linear_combination Real.sin θ * hdet + S.b 0 * horth
    rcases hne with hp1 | hp2
    · exact (mul_eq_zero.mp hw1).resolve_left hp1
    · exact (mul_eq_zero.mp hw2).resolve_left hp2
  have hb₁ : ∀ τ, S₁.b τ = 0 := by
    intro τ
    simp only [S₁, BiharmonicTauSystem.rotate_b, Real.cos_neg, Real.sin_neg]
    rw [S.a_eq_affine τ, S.b_eq_affine τ]
    dsimp [p₁, p₂] at horth
    linear_combination τ * horth + hb₁_const
  let τ₀ := -(α₀ / α)
  let S₂ := S₁.shift τ₀
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have ha₂ : ∀ τ, S₂.a τ = α * τ := by
    intro τ
    change S₁.a (τ + τ₀) = α * τ
    rw [ha₁]
    dsimp [τ₀]; field_simp [hα_ne]; ring
  have hb₂ : ∀ τ, S₂.b τ = 0 := fun τ ↦ hb₁ (τ + τ₀)
  have hc₂_ne : ∃ τ, S₂.c τ ≠ 0 := by
    obtain ⟨τ0, hτ0⟩ := hc
    refine ⟨τ0 - τ₀, ?_⟩
    change S₁.c ((τ0 - τ₀) + τ₀) ≠ 0
    have heq : (τ0 - τ₀) + τ₀ = τ0 := by ring
    rw [heq]; exact hτ0
  obtain ⟨h0, _, h2, h3, h4, h5, _⟩ := compat_deriv_hierarchy S₂ ha₂ hb₂
  set r₀ := S₂.r 0; set r₁ := deriv S₂.r 0; set c₀ := S₂.c 0; set c₁ := deriv S₂.c 0
  have hr₀_pos : 0 < r₀ := S₂.pos_r 0
  have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
  simp only [zero_mul, zero_add, sq, mul_zero] at h0 h2 h3 h4 h5
  by_cases hc₀ : c₀ = 0
  · -- Case 1: c₀ = 0 => c₁ ≠ 0, while h2 gives 2 * c₁ * r₀ = 0
    have hc₁_ne : c₁ ≠ 0 := by
      intro hc₁
      obtain ⟨τ1, hτ1⟩ := hc₂_ne
      have hexp := S₂.c_eq_exp τ1
      change S₂.c τ1 =
        (c₀ + c₁) / 2 * Real.exp τ1 + (c₀ - c₁) / 2 * Real.exp (-τ1) at hexp
      rw [hc₀, hc₁] at hexp; ring_nf at hexp; exact hτ1 hexp
    rw [hc₀] at h2
    have hfac : c₁ * r₀ = 0 := by linarith
    exact hr₀_ne ((mul_eq_zero.mp hfac).resolve_left hc₁_ne)
  · -- Case 2: c₀ ≠ 0 => r₁ = 0 and c₁ * r₀ * (3 * c₀ * r₀ + 2) = 0
    have hr₁_zero : r₁ = 0 := (mul_eq_zero.mp h0).resolve_left hc₀
    rw [hr₁_zero] at h2 h3 h4 h5
    have hbranch : c₁ = 0 ∨ 3 * (c₀ * r₀) + 2 = 0 := by
      have hfac : r₀ * (c₁ * (3 * (c₀ * r₀) + 2)) = 0 := by linarith
      exact mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hr₀_ne)
    have hc₁_zero : c₁ = 0 := by
      rcases hbranch with h | h
      · exact h
      · -- Subcase 2b: c₀ * r₀ = -2/3 => h4 gives -(34/9) * c₁ * r₀ = 0 => c₁ = 0
        have ht_val : c₀ * r₀ = -(2 / 3 : ℝ) := by linarith
        have hfac4 : c₁ * r₀ * (8 * (c₀ * r₀) ^ 2 + 17 * (c₀ * r₀) + 4) = 0 := by
          linear_combination (1 / 2 : ℝ) * h4
        rw [ht_val] at hfac4
        norm_num at hfac4
        exact hfac4.resolve_right hr₀_ne
    -- Subcase 2a: c₁ = 0
    rw [hc₁_zero] at h3 h5
    set A := α ^ 2 * r₀ ^ 2
    set t := c₀ * r₀
    have hA_pos : 0 < A := mul_pos (sq_pos_of_ne_zero hα_ne) (sq_pos_of_ne_zero hr₀_ne)
    have heq1 : 3 * A + 2 * t ^ 3 + 7 * t ^ 2 + 4 * t = 0 := by
      dsimp [A, t]; linear_combination h3
    have heq2 : 15 * A * (t + 1) + 5 * t ^ 4 + 27 * t ^ 3 + 35 * t ^ 2 + 8 * t = 0 := by
      dsimp [A, t]; linear_combination (1 / 2 : ℝ) * h5
    exact caseVI_subcase2a_contra hA_pos heq1 heq2

end Papers.arxiv_2605_09587
