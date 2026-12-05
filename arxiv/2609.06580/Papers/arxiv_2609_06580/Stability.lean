/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cortild, Mathias Staudigl, Juan
   Peypouquet, Coralia Cartis, "Stochastic Nonconvex Bilevel Optimization: Improved Rates
   Without Rare-Visit Assumption", arXiv:2609.06580 (v1), https://arxiv.org/abs/2609.06580v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06580.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Deterministic Stability of the SDBGD Direction

Lipschitz continuity bounds and joint continuity for the denominator-regularized SDBGD direction
`Papers.arxiv_2609_06580.sdbgdDir β ρ a b` on any real inner product space `H`.

## Main declarations

- `Papers.arxiv_2609_06580.norm_sdbgdDir_sub_left_le`: `1`-Lipschitzness in the first argument
  `a` for `0 ≤ ρ`.
- `Papers.arxiv_2609_06580.norm_sdbgdDir_sub_right_le`: `(3 * β / 2 + 2 * ‖a‖ / √ρ)`-Lipschitz
  bound in the second argument `b` for `0 ≤ β` and `0 < ρ`.
- `Papers.arxiv_2609_06580.norm_sdbgdDir_sub_le`: joint stability bound
  `‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b'‖ ≤ ‖a - a'‖ + (3 * β / 2 + 2 * ‖a‖ / √ρ) * ‖b - b'‖`.
- `Papers.arxiv_2609_06580.norm_sdbgdDir_sub_sq_le`: squared stability bound used for
  conditional variance control.
- `Papers.arxiv_2609_06580.continuous_sdbgdDir`: joint continuity of `sdbgdDir β ρ` on `H × H`
  for `0 < ρ`.

## Source correspondence

From `arXiv:2609.06580v1`:

- `SA_Proofs.tex`: deterministic Lipschitz bound of `\label{lem:stability}`
  (`norm_sdbgdDir_sub_left_le`, `norm_sdbgdDir_sub_right_le`, `norm_sdbgdDir_sub_le`,
  `norm_sdbgdDir_sub_sq_le`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_06580

section Stability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma posPart_sub_sq_le (c c' : ℝ) :
    (max 0 c - max 0 c') ^ 2 ≤ (max 0 c - max 0 c') * (c - c') := by
  rcases le_or_gt c 0 with hc | hc <;> rcases le_or_gt c' 0 with hc' | hc'
  · simp [max_eq_left hc, max_eq_left hc']
  · rw [max_eq_left hc, max_eq_right hc'.le]
    nlinarith
  · rw [max_eq_right hc.le, max_eq_left hc']
    nlinarith
  · rw [max_eq_right hc.le, max_eq_right hc'.le, sq]

/-- For fixed `b` and `0 ≤ ρ`, `a ↦ sdbgdDir β ρ a b` is `1`-Lipschitz:
`‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b‖ ≤ ‖a - a'‖`. -/
theorem norm_sdbgdDir_sub_left_le {β ρ : ℝ} (hρ : 0 ≤ ρ) (a a' b : H) :
    ‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b‖ ≤ ‖a - a'‖ := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hb_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hb)
    set r : ℝ := ‖b‖ ^ 2 + ρ
    have hr_pos : 0 < r := add_pos_of_pos_of_nonneg hb_pos hρ
    set c : ℝ := β * ‖b‖ ^ 2 - ⟪a, b⟫
    set c' : ℝ := β * ‖b‖ ^ 2 - ⟪a', b⟫
    set p : ℝ := max 0 c
    set p' : ℝ := max 0 c'
    have hdiff :
        sdbgdDir β ρ a b - sdbgdDir β ρ a' b = (a - a') + ((p - p') / r) • b := by
      rw [sdbgdDir_def, sdbgdDir_def, sdbgdMultiplier_def, sdbgdMultiplier_def]
      change (a + (p / r) • b) - (a' + (p' / r) • b) = (a - a') + ((p - p') / r) • b
      rw [sub_div, sub_smul]
      abel
    have hin : ⟪a - a', b⟫ = -(c - c') := by
      simp only [c, c', inner_sub_left]
      ring
    have hsq : ‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b‖ ^ 2 ≤ ‖a - a'‖ ^ 2 := by
      rw [hdiff, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        hin]
      have hpospart := posPart_sub_sq_le c c'
      change (p - p') ^ 2 ≤ (p - p') * (c - c') at hpospart
      have hle_b : ‖b‖ ^ 2 ≤ r := by dsimp only [r]; linarith
      have hterm :
          ((p - p') / r) ^ 2 * ‖b‖ ^ 2 ≤ (p - p') * (c - c') / r := by
        calc
          ((p - p') / r) ^ 2 * ‖b‖ ^ 2
              ≤ ((p - p') / r) ^ 2 * r :=
                mul_le_mul_of_nonneg_left hle_b (sq_nonneg _)
          _ = (p - p') ^ 2 / r := by field_simp [hr_pos.ne']
          _ ≤ (p - p') * (c - c') / r := div_le_div_of_nonneg_right hpospart hr_pos.le
      have hnn : 0 ≤ (p - p') * (c - c') / r :=
        div_nonneg ((sq_nonneg (p - p')).trans hpospart) hr_pos.le
      have hlin :
          2 * ((p - p') / r) * -(c - c') + ((p - p') / r) ^ 2 * ‖b‖ ^ 2 ≤ 0 := by
        have heq : 2 * ((p - p') / r) * -(c - c') = -(2 * ((p - p') * (c - c') / r)) := by ring
        linarith
      linarith
    nlinarith [norm_nonneg (sdbgdDir β ρ a b - sdbgdDir β ρ a' b), norm_nonneg (a - a')]

private lemma norm_sq_div_den_sq_le {t ρ : ℝ} (hρ : 0 < ρ) :
    t ^ 2 / (t ^ 2 + ρ) ^ 2 ≤ 1 / (4 * ρ) := by
  have hden : 0 < (t ^ 2 + ρ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith [sq_nonneg (t ^ 2 - ρ)]

private lemma norm_div_den_le {t ρ : ℝ} (hρ : 0 < ρ) :
    t / (t ^ 2 + ρ) ≤ 1 / (2 * Real.sqrt ρ) := by
  have hden : 0 < t ^ 2 + ρ := by positivity
  have hsqrt : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  rw [div_le_div_iff₀ hden (by positivity)]
  have hr : (Real.sqrt ρ) ^ 2 = ρ := Real.sq_sqrt hρ.le
  nlinarith [sq_nonneg (t - Real.sqrt ρ)]

private lemma norm_cube_div_den_sq_le {t ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 < ρ) :
    t ^ 3 / (t ^ 2 + ρ) ^ 2 ≤ 1 / (2 * Real.sqrt ρ) := by
  have hden : 0 < t ^ 2 + ρ := by positivity
  have h1 : t ^ 2 / (t ^ 2 + ρ) ≤ 1 := (div_le_one hden).2 (by linarith)
  have h2 : t / (t ^ 2 + ρ) ≤ 1 / (2 * Real.sqrt ρ) := norm_div_den_le hρ
  calc
    t ^ 3 / (t ^ 2 + ρ) ^ 2
        = (t ^ 2 / (t ^ 2 + ρ)) * (t / (t ^ 2 + ρ)) := by field_simp [hden.ne']
    _ ≤ 1 * (1 / (2 * Real.sqrt ρ)) :=
        mul_le_mul h1 h2 (div_nonneg ht hden.le) zero_le_one
    _ = 1 / (2 * Real.sqrt ρ) := one_mul _

private lemma max_zero_eq_add_abs_div (y : ℝ) : max 0 y = (y + |y|) / 2 := by
  rcases le_or_gt y 0 with hy | hy
  · rw [max_eq_left hy, abs_of_nonpos hy]; ring
  · rw [max_eq_right hy.le, abs_of_nonneg hy.le]; ring

private lemma max_zero_div_eq {c r : ℝ} (hr : 0 < r) : max 0 (c / r) = max 0 c / r := by
  rcases le_or_gt c 0 with hc | hc
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hc hr.le), max_eq_left hc, zero_div]
  · rw [max_eq_right (div_nonneg hc.le hr.le), max_eq_right hc.le]

private lemma smoothPos_bounds {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    0 ≤ (1 + y / Real.sqrt (y ^ 2 + ε ^ 2)) / 2 ∧
      (1 + y / Real.sqrt (y ^ 2 + ε ^ 2)) / 2 ≤ 1 ∧
      0 ≤ (y + Real.sqrt (y ^ 2 + ε ^ 2)) / 2 ∧
      max 0 y ≤ (y + Real.sqrt (y ^ 2 + ε ^ 2)) / 2 ∧
      (y + Real.sqrt (y ^ 2 + ε ^ 2)) / 2 ≤ max 0 y + ε / 2 := by
  have hsqrt_pos : 0 < Real.sqrt (y ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hrad_ge : |y| ≤ Real.sqrt (y ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hrad_le : Real.sqrt (y ^ 2 + ε ^ 2) ≤ |y| + ε := by
    have hsq : (Real.sqrt (y ^ 2 + ε ^ 2)) ^ 2 ≤ (|y| + ε) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_abs y, abs_nonneg y]
    nlinarith [hsqrt_pos.le, abs_nonneg y]
  have hdiv_ge : -1 ≤ y / Real.sqrt (y ^ 2 + ε ^ 2) := by
    rw [le_div_iff₀ hsqrt_pos]
    linarith [neg_abs_le y]
  have hdiv_le : y / Real.sqrt (y ^ 2 + ε ^ 2) ≤ 1 :=
    (div_le_one hsqrt_pos).2 ((le_abs_self y).trans hrad_ge)
  have hmax : max 0 y = (y + |y|) / 2 := max_zero_eq_add_abs_div y
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩ <;> linarith [neg_abs_le y, hmax]

private lemma sdbgdDir_right_lip_approx {β ρ ε : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (hε : 0 < ε)
    (a b b' : H) :
    ‖(a + (((β * ‖b'‖ ^ 2 - ⟪a, b'⟫) / (‖b'‖ ^ 2 + ρ) +
            Real.sqrt (((β * ‖b'‖ ^ 2 - ⟪a, b'⟫) / (‖b'‖ ^ 2 + ρ)) ^ 2 + ε ^ 2)) / 2) • b') -
      (a + (((β * ‖b‖ ^ 2 - ⟪a, b⟫) / (‖b‖ ^ 2 + ρ) +
            Real.sqrt (((β * ‖b‖ ^ 2 - ⟪a, b⟫) / (‖b‖ ^ 2 + ρ)) ^ 2 + ε ^ 2)) / 2) • b)‖ ≤
      (3 * β / 2 + 2 * ‖a‖ / Real.sqrt ρ + ε / 2) * ‖b' - b‖ := by
  let u : H := b' - b
  let γ : ℝ → H := fun t ↦ b + t • u
  let n : ℝ → ℝ := fun t ↦ β * ‖γ t‖ ^ 2 - ⟪a, γ t⟫
  let n' : ℝ → ℝ := fun t ↦ 2 * β * ⟪γ t, u⟫ - ⟪a, u⟫
  let d : ℝ → ℝ := fun t ↦ ‖γ t‖ ^ 2 + ρ
  let d' : ℝ → ℝ := fun t ↦ 2 * ⟪γ t, u⟫
  let lam : ℝ → ℝ := fun t ↦ n t / d t
  let lam' : ℝ → ℝ := fun t ↦
    2 * ρ * β * ⟪γ t, u⟫ / (d t) ^ 2 - ⟪a, u⟫ / d t + 2 * ⟪a, γ t⟫ * ⟪γ t, u⟫ / (d t) ^ 2
  let φ : ℝ → ℝ := fun y ↦ (y + Real.sqrt (y ^ 2 + ε ^ 2)) / 2
  let φ' : ℝ → ℝ := fun y ↦ (1 + y / Real.sqrt (y ^ 2 + ε ^ 2)) / 2
  let ψ : ℝ → H := fun t ↦ a + φ (lam t) • γ t
  let ψ' : ℝ → H := fun t ↦ (φ' (lam t) * lam' t) • γ t + φ (lam t) • u
  have hγ : ∀ t : ℝ, HasDerivAt γ u t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).smul_const u).const_add b
    simpa only [id_eq, one_smul] using h1
  have hnorm_sq : ∀ t : ℝ, HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * ⟪γ t, u⟫) t := fun t ↦ by
    have hexp :
        (fun s ↦ ‖γ s‖ ^ 2) = fun s ↦ ‖b‖ ^ 2 + 2 * ⟪b, u⟫ * s + ‖u‖ ^ 2 * s ^ 2 := by
      ext s
      simp only [γ, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      ring
    have hd : HasDerivAt (fun s ↦ ‖b‖ ^ 2 + 2 * ⟪b, u⟫ * s + ‖u‖ ^ 2 * s ^ 2)
        (2 * ⟪b, u⟫ + ‖u‖ ^ 2 * (2 * t)) t := by
      have hlin : HasDerivAt (fun s ↦ ‖b‖ ^ 2 + 2 * ⟪b, u⟫ * s) (2 * ⟪b, u⟫) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * ⟪b, u⟫)).const_add (‖b‖ ^ 2)
      have hqd : HasDerivAt (fun s ↦ ‖u‖ ^ 2 * s ^ 2) (‖u‖ ^ 2 * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (‖u‖ ^ 2)
      simpa [Pi.add_def] using hlin.add hqd
    rw [hexp]
    refine hd.congr_deriv ?_
    simp only [γ, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hinner : ∀ t : ℝ, HasDerivAt (fun s ↦ ⟪a, γ s⟫) ⟪a, u⟫ t := fun t ↦ by
    have hexp : (fun s ↦ ⟪a, γ s⟫) = fun s ↦ ⟪a, b⟫ + ⟪a, u⟫ * s := by
      ext s
      simp only [γ, inner_add_right, real_inner_smul_right]
      ring
    rw [hexp]
    simpa using ((hasDerivAt_id t).const_mul ⟪a, u⟫).const_add ⟪a, b⟫
  have hlam : ∀ t : ℝ, HasDerivAt lam (lam' t) t := fun t ↦ by
    have hn : HasDerivAt n (n' t) t := by
      have h1 := ((hnorm_sq t).const_mul β).sub (hinner t)
      refine h1.congr_deriv ?_
      dsimp only [n']
      ring
    have hd : HasDerivAt d (d' t) t := (hnorm_sq t).add_const ρ
    have hdt : d t ≠ 0 := by dsimp only [d]; positivity
    refine (hn.div hd hdt).congr_deriv ?_
    dsimp only [lam', n, n', d, d']
    field_simp [hdt]
    ring
  have hphi : ∀ y : ℝ, HasDerivAt φ (φ' y) y := fun y ↦ by
    have hrad : HasDerivAt (fun z : ℝ ↦ z ^ 2 + ε ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const (ε ^ 2)
    have hsqrt : HasDerivAt (fun z : ℝ ↦ Real.sqrt (z ^ 2 + ε ^ 2))
        ((1 / (2 * Real.sqrt (y ^ 2 + ε ^ 2))) * (2 * y)) y :=
      (Real.hasDerivAt_sqrt (by positivity)).comp y hrad
    have hsum := ((hasDerivAt_id y).add hsqrt).div_const 2
    refine hsum.congr_deriv ?_
    dsimp only [φ']
    have hsqpos : 0 < Real.sqrt (y ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp [hsqpos.ne']
  have hpsi : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hc : HasDerivAt (fun s ↦ φ (lam s)) (φ' (lam t) * lam' t) t :=
      (hphi (lam t)).comp t (hlam t)
    have hsm : HasDerivAt (fun s ↦ a + φ (lam s) • γ s)
        ((φ' (lam t) * lam' t) • γ t + φ (lam t) • u) t :=
      ((hc.smul (hγ t)).const_add a).congr_deriv (add_comm _ _)
    exact hsm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖ψ' t‖ ≤ (3 * β / 2 + 2 * ‖a‖ / Real.sqrt ρ + ε / 2) * ‖u‖ := fun t _ ↦ by
    set x : H := γ t
    have hdx_pos : 0 < d t := by dsimp only [d]; positivity
    have hsqrt_ρ : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
    obtain ⟨hphi'_nn, hphi'_le, hphi_nn, _, hphi_le⟩ := smoothPos_bounds hε (lam t)
    have hlam_max_le : max 0 (lam t) ≤ β + ‖a‖ / (2 * Real.sqrt ρ) := by
      have hmult_eq : max 0 (lam t) = sdbgdMultiplier β ρ a x := by
        dsimp only [lam, n, d, x]
        rw [sdbgdMultiplier_def, max_zero_div_eq hdx_pos]
      rw [hmult_eq]
      exact sdbgdMultiplier_le hβ hρ a x
    have hlam'_bound : |lam' t| * ‖x‖ ≤ (β / 2 + 3 * ‖a‖ / (2 * Real.sqrt ρ)) * ‖u‖ := by
      have ht1 : |2 * ρ * β * ⟪x, u⟫ / (d t) ^ 2| * ‖x‖ ≤ (β / 2) * ‖u‖ := by
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)),
          abs_of_pos hρ, abs_of_nonneg hβ, abs_of_pos (sq_pos_of_pos hdx_pos)]
        have h1 : 2 * ρ * β * |⟪x, u⟫| / (d t) ^ 2 * ‖x‖ ≤
            2 * ρ * β * (‖x‖ * ‖u‖) / (d t) ^ 2 * ‖x‖ := by
          gcongr
          exact abs_real_inner_le_norm x u
        have h2 : 2 * ρ * β * (‖x‖ * ‖u‖) / (d t) ^ 2 * ‖x‖ =
            (2 * ρ * β * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ρ) ^ 2)) * ‖u‖ := by
          dsimp only [d, x]; ring
        have h3 : 2 * ρ * β * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ρ) ^ 2) ≤ 2 * ρ * β * (1 / (4 * ρ)) :=
          mul_le_mul_of_nonneg_left (norm_sq_div_den_sq_le hρ) (by positivity)
        have h4 : 2 * ρ * β * (1 / (4 * ρ)) = β / 2 := by
          field_simp [hρ.ne']
          ring
        nlinarith [norm_nonneg u]
      have ht2 : |⟪a, u⟫ / d t| * ‖x‖ ≤ (‖a‖ / (2 * Real.sqrt ρ)) * ‖u‖ := by
        rw [abs_div, abs_of_pos hdx_pos]
        have h1 : |⟪a, u⟫| / d t * ‖x‖ ≤ (‖a‖ * ‖u‖) / d t * ‖x‖ := by
          gcongr
          exact abs_real_inner_le_norm a u
        have h2 : (‖a‖ * ‖u‖) / d t * ‖x‖ = (‖a‖ * (‖x‖ / (‖x‖ ^ 2 + ρ))) * ‖u‖ := by
          dsimp only [d, x]; ring
        have h3 : ‖a‖ * (‖x‖ / (‖x‖ ^ 2 + ρ)) ≤ ‖a‖ * (1 / (2 * Real.sqrt ρ)) :=
          mul_le_mul_of_nonneg_left (norm_div_den_le hρ) (norm_nonneg a)
        have h4 : ‖a‖ * (1 / (2 * Real.sqrt ρ)) = ‖a‖ / (2 * Real.sqrt ρ) := by ring
        nlinarith [norm_nonneg u]
      have ht3 : |2 * ⟪a, x⟫ * ⟪x, u⟫ / (d t) ^ 2| * ‖x‖ ≤ (‖a‖ / Real.sqrt ρ) * ‖u‖ := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)),
          abs_of_pos (sq_pos_of_pos hdx_pos)]
        have h1 : 2 * |⟪a, x⟫| * |⟪x, u⟫| / (d t) ^ 2 * ‖x‖ ≤
            2 * (‖a‖ * ‖x‖) * (‖x‖ * ‖u‖) / (d t) ^ 2 * ‖x‖ := by
          gcongr
          · exact abs_real_inner_le_norm a x
          · exact abs_real_inner_le_norm x u
        have h2 : 2 * (‖a‖ * ‖x‖) * (‖x‖ * ‖u‖) / (d t) ^ 2 * ‖x‖ =
            (2 * ‖a‖ * (‖x‖ ^ 3 / (‖x‖ ^ 2 + ρ) ^ 2)) * ‖u‖ := by
          dsimp only [d, x]; ring
        have h3 : 2 * ‖a‖ * (‖x‖ ^ 3 / (‖x‖ ^ 2 + ρ) ^ 2) ≤
            2 * ‖a‖ * (1 / (2 * Real.sqrt ρ)) :=
          mul_le_mul_of_nonneg_left (norm_cube_div_den_sq_le (norm_nonneg x) hρ) (by positivity)
        have h4 : 2 * ‖a‖ * (1 / (2 * Real.sqrt ρ)) = ‖a‖ / Real.sqrt ρ := by
          field_simp [hsqrt_ρ.ne']
        nlinarith [norm_nonneg u]
      have htri : |lam' t| ≤
          |2 * ρ * β * ⟪x, u⟫ / (d t) ^ 2| + |⟪a, u⟫ / d t| +
            |2 * ⟪a, x⟫ * ⟪x, u⟫ / (d t) ^ 2| := by
        dsimp only [lam', x]
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have hmul := mul_le_mul_of_nonneg_right htri (norm_nonneg x)
      have hsum : (β / 2) * ‖u‖ + (‖a‖ / (2 * Real.sqrt ρ)) * ‖u‖ +
          (‖a‖ / Real.sqrt ρ) * ‖u‖ =
            (β / 2 + 3 * ‖a‖ / (2 * Real.sqrt ρ)) * ‖u‖ := by
        ring
      linarith
    have hnorm_psi' : ‖ψ' t‖ ≤ |φ' (lam t) * lam' t| * ‖x‖ + |φ (lam t)| * ‖u‖ := by
      dsimp only [ψ', x]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hpart1 : |φ' (lam t) * lam' t| * ‖x‖ ≤ |lam' t| * ‖x‖ := by
      rw [abs_mul, abs_of_nonneg hphi'_nn, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hphi'_le
    have hpart2 : |φ (lam t)| * ‖u‖ ≤ (β + ‖a‖ / (2 * Real.sqrt ρ) + ε / 2) * ‖u‖ := by
      rw [abs_of_nonneg hphi_nn]
      exact mul_le_mul_of_nonneg_right (hphi_le.trans (by linarith)) (norm_nonneg u)
    have hcombine : (β / 2 + 3 * ‖a‖ / (2 * Real.sqrt ρ)) * ‖u‖ +
        (β + ‖a‖ / (2 * Real.sqrt ρ) + ε / 2) * ‖u‖ =
          (3 * β / 2 + 2 * ‖a‖ / Real.sqrt ρ + ε / 2) * ‖u‖ := by
      ring
    linarith
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (hpsi t).hasDerivWithinAt) hbound
  have h1 : ψ 1 = a + (((β * ‖b'‖ ^ 2 - ⟪a, b'⟫) / (‖b'‖ ^ 2 + ρ) +
      Real.sqrt (((β * ‖b'‖ ^ 2 - ⟪a, b'⟫) / (‖b'‖ ^ 2 + ρ)) ^ 2 + ε ^ 2)) / 2) • b' := by
    simp [ψ, φ, lam, n, d, γ, u, -smul_add]
  have h0 : ψ 0 = a + (((β * ‖b‖ ^ 2 - ⟪a, b⟫) / (‖b‖ ^ 2 + ρ) +
      Real.sqrt (((β * ‖b‖ ^ 2 - ⟪a, b⟫) / (‖b‖ ^ 2 + ρ)) ^ 2 + ε ^ 2)) / 2) • b := by
    simp [ψ, φ, lam, n, d, γ]
  simpa only [h1, h0, u] using hmvt

/-- For fixed `a`, `0 ≤ β`, and `0 < ρ`, `b ↦ sdbgdDir β ρ a b` is
`(3 * β / 2 + 2 * ‖a‖ / √ρ)`-Lipschitz:
`‖sdbgdDir β ρ a b - sdbgdDir β ρ a b'‖ ≤ (3 * β / 2 + 2 * ‖a‖ / √ρ) * ‖b - b'‖`. -/
theorem norm_sdbgdDir_sub_right_le {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (a b b' : H) :
    ‖sdbgdDir β ρ a b - sdbgdDir β ρ a b'‖ ≤
      (3 * β / 2 + 2 * ‖a‖ / Real.sqrt ρ) * ‖b - b'‖ := by
  rw [norm_sub_rev (sdbgdDir β ρ a b), norm_sub_rev b]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set M : ℝ := ‖b‖ + ‖b'‖ + ‖b' - b‖ + 1
  have hM : 0 < M := by positivity
  set ε : ℝ := 2 * δ / M
  have hε : 0 < ε := by positivity
  let approx : H → H := fun x ↦
    a + (((β * ‖x‖ ^ 2 - ⟪a, x⟫) / (‖x‖ ^ 2 + ρ) +
      Real.sqrt (((β * ‖x‖ ^ 2 - ⟪a, x⟫) / (‖x‖ ^ 2 + ρ)) ^ 2 + ε ^ 2)) / 2) • x
  have happ_err : ∀ x : H, ‖sdbgdDir β ρ a x - approx x‖ ≤ (ε / 2) * ‖x‖ := fun x ↦ by
    have hden : 0 < ‖x‖ ^ 2 + ρ := by positivity
    set y : ℝ := (β * ‖x‖ ^ 2 - ⟪a, x⟫) / (‖x‖ ^ 2 + ρ)
    have hmult : sdbgdMultiplier β ρ a x = max 0 y := by
      rw [sdbgdMultiplier_def, max_zero_div_eq hden]
    have hdiff : sdbgdDir β ρ a x - approx x =
        (max 0 y - (y + Real.sqrt (y ^ 2 + ε ^ 2)) / 2) • x := by
      rw [sdbgdDir_def, hmult]
      dsimp only [approx, y]
      rw [sub_smul]
      abel
    obtain ⟨_, _, _, hge, hle⟩ := smoothPos_bounds hε y
    have habs : |max 0 y - (y + Real.sqrt (y ^ 2 + ε ^ 2)) / 2| ≤ ε / 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg x)
  have hmvt : ‖approx b' - approx b‖ ≤
      (3 * β / 2 + 2 * ‖a‖ / Real.sqrt ρ + ε / 2) * ‖b' - b‖ :=
    sdbgdDir_right_lip_approx hβ hρ hε a b b'
  have htri :
      ‖sdbgdDir β ρ a b' - sdbgdDir β ρ a b‖ ≤
        ‖sdbgdDir β ρ a b' - approx b'‖ + ‖approx b' - approx b‖ +
          ‖approx b - sdbgdDir β ρ a b‖ := by
    calc
      ‖sdbgdDir β ρ a b' - sdbgdDir β ρ a b‖
          = ‖(sdbgdDir β ρ a b' - approx b') +
              ((approx b' - approx b) + (approx b - sdbgdDir β ρ a b))‖ := by
            congr 1; abel
      _ ≤ ‖sdbgdDir β ρ a b' - approx b'‖ +
              ‖(approx b' - approx b) + (approx b - sdbgdDir β ρ a b)‖ := norm_add_le _ _
      _ ≤ ‖sdbgdDir β ρ a b' - approx b'‖ +
              (‖approx b' - approx b‖ + ‖approx b - sdbgdDir β ρ a b‖) :=
            add_le_add le_rfl (norm_add_le _ _)
      _ = _ := by ring
  have happrox_b : ‖approx b - sdbgdDir β ρ a b‖ ≤ (ε / 2) * ‖b‖ := by
    rw [norm_sub_rev]
    exact happ_err b
  have hεM : (ε / 2) * (‖b‖ + ‖b'‖ + ‖b' - b‖) ≤ δ := by
    have hmul : (ε / 2) * M = δ := by dsimp only [ε]; field_simp [hM.ne']
    have hleM : ‖b‖ + ‖b'‖ + ‖b' - b‖ ≤ M := by dsimp only [M]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hleM (div_nonneg hε.le zero_le_two)]
  linarith [happ_err b']

/-- Joint Lipschitz stability bound for `sdbgdDir`: for `0 ≤ β`, `0 < ρ`, and any
`a, a', b, b' ∈ H`,
`‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b'‖ ≤ ‖a - a'‖ + (3 * β / 2 + 2 * ‖a‖ / √ρ) * ‖b - b'‖`. -/
theorem norm_sdbgdDir_sub_le {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (a a' b b' : H) :
    ‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b'‖ ≤
      ‖a - a'‖ + (3 * β / 2 + 2 * ‖a‖ / Real.sqrt ρ) * ‖b - b'‖ := by
  have htri :
      ‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b'‖ ≤
        ‖sdbgdDir β ρ a b - sdbgdDir β ρ a b'‖ +
          ‖sdbgdDir β ρ a b' - sdbgdDir β ρ a' b'‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (sdbgdDir β ρ a b - sdbgdDir β ρ a b')
        (sdbgdDir β ρ a b' - sdbgdDir β ρ a' b')
  linarith [norm_sdbgdDir_sub_right_le hβ hρ a b b',
    norm_sdbgdDir_sub_left_le (β := β) hρ.le a a' b']

/-- Squared stability bound for `sdbgdDir`:
`‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b'‖ ^ 2 ≤`
`2 * ‖a - a'‖ ^ 2 + 2 * (3 * β / 2 + 2 * ‖a‖ / √ρ) ^ 2 * ‖b - b'‖ ^ 2`. -/
theorem norm_sdbgdDir_sub_sq_le {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (a a' b b' : H) :
    ‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b'‖ ^ 2 ≤
      2 * ‖a - a'‖ ^ 2 + 2 * (3 * β / 2 + 2 * ‖a‖ / Real.sqrt ρ) ^ 2 * ‖b - b'‖ ^ 2 := by
  set L1 : ℝ := ‖a - a'‖
  set L2 : ℝ := (3 * β / 2 + 2 * ‖a‖ / Real.sqrt ρ) * ‖b - b'‖
  have hlin : ‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b'‖ ≤ L1 + L2 :=
    norm_sdbgdDir_sub_le hβ hρ a a' b b'
  have hsq : ‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b'‖ ^ 2 ≤ (L1 + L2) ^ 2 := by
    have hnn : 0 ≤ ‖sdbgdDir β ρ a b - sdbgdDir β ρ a' b'‖ := norm_nonneg _
    have hL : 0 ≤ L1 + L2 := by
      dsimp only [L1, L2]
      positivity
    nlinarith
  have h2 : (L1 + L2) ^ 2 ≤ 2 * L1 ^ 2 + 2 * L2 ^ 2 := by
    nlinarith [sq_nonneg (L1 - L2)]
  have hL2 : L2 ^ 2 = (3 * β / 2 + 2 * ‖a‖ / Real.sqrt ρ) ^ 2 * ‖b - b'‖ ^ 2 := by
    dsimp only [L2]
    ring
  linarith

/-- Joint continuity of `(a, b) ↦ sdbgdDir β ρ a b` on `H × H` whenever `0 < ρ`. -/
theorem continuous_sdbgdDir (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (fun p : H × H ↦ sdbgdDir β ρ p.1 p.2) := by
  have heq :
      (fun p : H × H ↦ sdbgdDir β ρ p.1 p.2) =
        fun p : H × H ↦ p.1 + (max 0 (β * ‖p.2‖ ^ 2 - ⟪p.1, p.2⟫) / (‖p.2‖ ^ 2 + ρ)) • p.2 := by
    ext p
    rw [sdbgdDir_def, sdbgdMultiplier_def]
  rw [heq]
  have hnum : Continuous fun p : H × H ↦ max 0 (β * ‖p.2‖ ^ 2 - ⟪p.1, p.2⟫) :=
    continuous_const.max
      ((continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2)).sub
        (continuous_fst.inner continuous_snd))
  have hden : Continuous fun p : H × H ↦ ‖p.2‖ ^ 2 + ρ :=
    ((continuous_norm.comp continuous_snd).pow 2).add continuous_const
  exact continuous_fst.add ((hnum.div hden (fun p ↦ by positivity)).smul continuous_snd)

end Stability

end Papers.arxiv_2609_06580

end
