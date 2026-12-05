module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_11092.NegativeRefraction.Fresnel

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Endpoint Values, Monotonicity, Sharp Bounds, and Level Sets for Fresnel Coefficients

This module formalizes endpoint evaluations, exact difference identities, derivatives,
monotonicity, sharp uniform bounds strictly below `1`, continuity, finite level sets, and
boundary counterexamples for the Fresnel reflection and transmission coefficients in negative
refractive index media.

## Main declarations

* Endpoint evaluations (`Papers.arxiv_2603_11092.fresnelP_one`,
  `Papers.arxiv_2603_11092.fresnelQ_one`, `Papers.arxiv_2603_11092.fresnelP_inv`,
  `Papers.arxiv_2603_11092.fresnelQ_inv`, `Papers.arxiv_2603_11092.fresnelP_self`,
  `Papers.arxiv_2603_11092.fresnelQ_self`), exact difference identities
  (`Papers.arxiv_2603_11092.fresnelP_sub_fresnelP`,
  `Papers.arxiv_2603_11092.fresnelQ_sub_fresnelQ`), derivatives
  (`Papers.arxiv_2603_11092.hasDerivAt_fresnelP`,
  `Papers.arxiv_2603_11092.hasDerivAt_fresnelQ`), and monotonicity
  (`Papers.arxiv_2603_11092.fresnelP_strictMonoOn_lt_neg_one`,
  `Papers.arxiv_2603_11092.fresnelQ_strictMonoOn_lt_neg_one`,
  `Papers.arxiv_2603_11092.fresnelP_strictAntiOn_neg_one_lt`,
  `Papers.arxiv_2603_11092.fresnelQ_strictAntiOn_neg_one_lt`).
* `Papers.arxiv_2603_11092.fresnelBoundLtNegOne`,
  `Papers.arxiv_2603_11092.fresnelBoundNegOneLt`: sharp uniform reflection upper bounds
  strictly below `1`, with nonnegativity, transmission positivity, and continuity
  (`fresnelReflect_le_fresnelBoundLtNegOne`, `fresnelTransmit_pos_of_lt_neg_one`,
  `fresnelReflect_le_fresnelBoundNegOneLt`, `fresnelTransmit_pos_of_neg_one_lt`,
  `continuousOn_fresnelReflect_lt_neg_one`, `continuousOn_fresnelTransmit_lt_neg_one`,
  `continuousOn_fresnelReflect_neg_one_lt`, `continuousOn_fresnelTransmit_neg_one_lt`).
* `Papers.arxiv_2603_11092.finite_fresnelReflect_preimage_lt_neg_one`,
  `Papers.arxiv_2603_11092.finite_fresnelReflect_preimage_neg_one_lt`: finiteness of level
  sets on `[1 / κ, 1]` and `[κ, 1]`.
* `Papers.arxiv_2603_11092.counterexample_prop3_1_strict_lt_one`,
  `Papers.arxiv_2603_11092.counterexample_prop3_1_lower_bound`,
  `Papers.arxiv_2603_11092.counterexample_prop4_1_strict_lt_one`,
  `Papers.arxiv_2603_11092.counterexample_prop4_1_lower_bound`: counterexamples to the
  literal strict inequalities `C_ε < t < 1` in the source propositions.

## Source correspondence

Formalizes `arXiv:2603.11092v1`, Section 3.2 (`(3.5)`),
and Section 4.2 (`(4.3)`), plus the finite-level-set
property used in `\label{thm3.3}` and `\label{thm4.2}`.

## Source notes

In `arXiv:2603.11092v1`, `\label{prop3.1}` and `\label{prop4.1}` state the existence of a
constant `C_ε` such that `r_Γ(x) ≤ C_ε` and `C_ε < t_Γ(x) < 1`. Both strict inequalities in
`C_ε < t_Γ(x) < 1` admit counterexamples under the standing hypotheses: when `σ = 1` and
`x · m = 1`, `t_Γ = 1`; and when `ε` is small (e.g., `ε = 1 / 100`), `r_Γ` exceeds `1 / 2` near
the boundary while `t_Γ = 1 - r_Γ < 1 / 2`, making `r_Γ ≤ C_ε < 1 - r_Γ` impossible. The
repaired bounds proved here are `0 ≤ fresnelReflect ≤ C_ε < 1` and
`0 < 1 - C_ε ≤ fresnelTransmit ≤ 1`, which match how the bounds are applied downstream.
-/

@[expose] public section

namespace Papers.arxiv_2603_11092

/-! ### Endpoint Values, Difference Identities, Derivatives, and Monotonicity -/

/-- Endpoint evaluation `fresnelP κ σ 1 = (σ - 1) / (σ + 1)` for `κ ≠ 1`. -/
theorem fresnelP_one {κ σ : ℝ} (hκ : κ ≠ 1) : fresnelP κ σ 1 = (σ - 1) / (σ + 1) := by
  rw [fresnelP_def]
  have h1κ : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ.symm
  have hnum : σ + κ - (1 + κ * σ) * 1 = (σ - 1) * (1 - κ) := by ring
  have hden : σ - κ + (1 - κ * σ) * 1 = (σ + 1) * (1 - κ) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ h1κ]

/-- Endpoint evaluation `fresnelQ κ σ 1 = -(σ - 1) / (σ + 1)` for `κ ≠ 1`. -/
theorem fresnelQ_one {κ σ : ℝ} (hκ : κ ≠ 1) : fresnelQ κ σ 1 = -(σ - 1) / (σ + 1) := by
  rw [fresnelQ_def]
  have h1κ : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ.symm
  have hnum : 1 + κ * σ - (σ + κ) * 1 = -(σ - 1) * (1 - κ) := by ring
  have hden : 1 - κ * σ + (σ - κ) * 1 = (σ + 1) * (1 - κ) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ h1κ]

/-- Endpoint evaluation `fresnelP κ σ (1 / κ) = -1` for `κ < -1`. -/
theorem fresnelP_inv {κ σ : ℝ} (hκ : κ < -1) : fresnelP κ σ (1 / κ) = -1 := by
  rw [fresnelP_def]
  have hκ0 : κ ≠ 0 := by linarith
  have hden : σ - κ + (1 - κ * σ) * (1 / κ) ≠ 0 := by
    have heq : σ - κ + (1 - κ * σ) * (1 / κ) = (κ ^ 2 - 1) / (-κ) := by
      field_simp
      ring
    rw [heq]
    exact (div_pos (by nlinarith) (by linarith)).ne'
  rw [div_eq_iff hden]
  field_simp
  ring

/-- Endpoint evaluation `fresnelQ κ σ (1 / κ) = -1` for `κ < -1` and `0 < σ`. -/
theorem fresnelQ_inv {κ σ : ℝ} (hκ : κ < -1) (hσ : 0 < σ) : fresnelQ κ σ (1 / κ) = -1 := by
  rw [fresnelQ_def]
  have hκ0 : κ ≠ 0 := by linarith
  have hden : 1 - κ * σ + (σ - κ) * (1 / κ) ≠ 0 := by
    have heq : 1 - κ * σ + (σ - κ) * (1 / κ) = σ * (κ ^ 2 - 1) / (-κ) := by
      field_simp
      ring
    rw [heq]
    exact (div_pos (mul_pos hσ (by nlinarith)) (by linarith)).ne'
  rw [div_eq_iff hden]
  field_simp
  ring

/-- Endpoint evaluation `fresnelP κ σ κ = 1` for `-1 < κ < 0` and `0 < σ`. -/
theorem fresnelP_self {κ σ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) :
    fresnelP κ σ κ = 1 := by
  rw [fresnelP_def]
  have hden : σ - κ + (1 - κ * σ) * κ ≠ 0 :=
    (fresnelPDen_pos_of_neg_one_lt hκ₁ hκ₂ hσ le_rfl (by linarith)).ne'
  rw [div_eq_one_iff_eq hden]
  ring

/-- Endpoint evaluation `fresnelQ κ σ κ = 1` for `-1 < κ < 0`. -/
theorem fresnelQ_self {κ σ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) : fresnelQ κ σ κ = 1 := by
  rw [fresnelQ_def]
  have hden : 1 - κ * σ + (σ - κ) * κ ≠ 0 := by
    have heq : 1 - κ * σ + (σ - κ) * κ = (1 - κ) * (1 + κ) := by ring
    rw [heq]
    exact (mul_pos (by linarith) (by linarith)).ne'
  rw [div_eq_one_iff_eq hden]
  ring

/-- Exact difference identity for `fresnelP`. -/
theorem fresnelP_sub_fresnelP {κ σ t₁ t₂ : ℝ}
    (h₁ : σ - κ + (1 - κ * σ) * t₁ ≠ 0) (h₂ : σ - κ + (1 - κ * σ) * t₂ ≠ 0) :
    fresnelP κ σ t₂ - fresnelP κ σ t₁ =
      2 * σ * (κ ^ 2 - 1) * (t₂ - t₁) /
        ((σ - κ + (1 - κ * σ) * t₁) * (σ - κ + (1 - κ * σ) * t₂)) := by
  rw [fresnelP_def, fresnelP_def, div_sub_div _ _ h₂ h₁,
    mul_comm (σ - κ + (1 - κ * σ) * t₂) (σ - κ + (1 - κ * σ) * t₁)]
  congr 1
  ring

/-- Exact difference identity for `fresnelQ`. -/
theorem fresnelQ_sub_fresnelQ {κ σ t₁ t₂ : ℝ}
    (h₁ : 1 - κ * σ + (σ - κ) * t₁ ≠ 0) (h₂ : 1 - κ * σ + (σ - κ) * t₂ ≠ 0) :
    fresnelQ κ σ t₂ - fresnelQ κ σ t₁ =
      2 * σ * (κ ^ 2 - 1) * (t₂ - t₁) /
        ((1 - κ * σ + (σ - κ) * t₁) * (1 - κ * σ + (σ - κ) * t₂)) := by
  rw [fresnelQ_def, fresnelQ_def, div_sub_div _ _ h₂ h₁,
    mul_comm (1 - κ * σ + (σ - κ) * t₂) (1 - κ * σ + (σ - κ) * t₁)]
  congr 1
  ring

/-- Derivative of `fresnelP κ σ` with respect to `t`. -/
theorem hasDerivAt_fresnelP {κ σ t : ℝ} (hden : σ - κ + (1 - κ * σ) * t ≠ 0) :
    HasDerivAt (fresnelP κ σ)
      (2 * σ * (κ ^ 2 - 1) / (σ - κ + (1 - κ * σ) * t) ^ 2) t := by
  have hnum : HasDerivAt (fun s ↦ σ + κ - (1 + κ * σ) * s) (-(1 + κ * σ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (1 + κ * σ)).const_sub (σ + κ)
  have hden' : HasDerivAt (fun s ↦ σ - κ + (1 - κ * σ) * s) (1 - κ * σ) t := by
    simpa using ((hasDerivAt_id t).const_mul (1 - κ * σ)).const_add (σ - κ)
  convert hnum.div hden' hden using 1
  · ext s
    exact fresnelP_def κ σ s
  · ring

/-- Derivative of `fresnelQ κ σ` with respect to `t`. -/
theorem hasDerivAt_fresnelQ {κ σ t : ℝ} (hden : 1 - κ * σ + (σ - κ) * t ≠ 0) :
    HasDerivAt (fresnelQ κ σ)
      (2 * σ * (κ ^ 2 - 1) / (1 - κ * σ + (σ - κ) * t) ^ 2) t := by
  have hnum : HasDerivAt (fun s ↦ 1 + κ * σ - (σ + κ) * s) (-(σ + κ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (σ + κ)).const_sub (1 + κ * σ)
  have hden' : HasDerivAt (fun s ↦ 1 - κ * σ + (σ - κ) * s) (σ - κ) t := by
    simpa using ((hasDerivAt_id t).const_mul (σ - κ)).const_add (1 - κ * σ)
  convert hnum.div hden' hden using 1
  · ext s
    exact fresnelQ_def κ σ s
  · ring

/-- When `κ < -1` and `0 < σ`, `fresnelP κ σ` is strictly increasing on `[1 / κ, 1]`. -/
theorem fresnelP_strictMonoOn_lt_neg_one {κ σ : ℝ} (hκ : κ < -1) (hσ : 0 < σ) :
    StrictMonoOn (fresnelP κ σ) (Set.Icc (1 / κ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hd₁ : 0 < σ - κ + (1 - κ * σ) * t₁ :=
    fresnelPDen_pos_of_lt_neg_one hκ hσ ht₁.1 ht₁.2
  have hd₂ : 0 < σ - κ + (1 - κ * σ) * t₂ :=
    fresnelPDen_pos_of_lt_neg_one hκ hσ ht₂.1 ht₂.2
  rw [← sub_pos, fresnelP_sub_fresnelP hd₁.ne' hd₂.ne']
  exact div_pos (mul_pos (mul_pos (by linarith) (by nlinarith)) (sub_pos.mpr hlt))
    (mul_pos hd₁ hd₂)

/-- When `κ < -1` and `0 < σ`, `fresnelQ κ σ` is strictly increasing on `[1 / κ, 1]`. -/
theorem fresnelQ_strictMonoOn_lt_neg_one {κ σ : ℝ} (hκ : κ < -1) (hσ : 0 < σ) :
    StrictMonoOn (fresnelQ κ σ) (Set.Icc (1 / κ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hd₁ : 0 < 1 - κ * σ + (σ - κ) * t₁ :=
    fresnelQDen_pos_of_lt_neg_one hκ hσ ht₁.1 ht₁.2
  have hd₂ : 0 < 1 - κ * σ + (σ - κ) * t₂ :=
    fresnelQDen_pos_of_lt_neg_one hκ hσ ht₂.1 ht₂.2
  rw [← sub_pos, fresnelQ_sub_fresnelQ hd₁.ne' hd₂.ne']
  exact div_pos (mul_pos (mul_pos (by linarith) (by nlinarith)) (sub_pos.mpr hlt))
    (mul_pos hd₁ hd₂)

/-- When `-1 < κ < 0` and `0 < σ`, `fresnelP κ σ` is strictly decreasing on `[κ, 1]`. -/
theorem fresnelP_strictAntiOn_neg_one_lt {κ σ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) :
    StrictAntiOn (fresnelP κ σ) (Set.Icc κ 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hd₁ : 0 < σ - κ + (1 - κ * σ) * t₁ :=
    fresnelPDen_pos_of_neg_one_lt hκ₁ hκ₂ hσ ht₁.1 ht₁.2
  have hd₂ : 0 < σ - κ + (1 - κ * σ) * t₂ :=
    fresnelPDen_pos_of_neg_one_lt hκ₁ hκ₂ hσ ht₂.1 ht₂.2
  rw [← sub_neg, fresnelP_sub_fresnelP hd₁.ne' hd₂.ne']
  have hκsq : κ ^ 2 - 1 < 0 := by nlinarith
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hκsq) (sub_pos.mpr hlt))
    (mul_pos hd₁ hd₂)

/-- When `-1 < κ < 0` and `0 < σ`, `fresnelQ κ σ` is strictly decreasing on `[κ, 1]`. -/
theorem fresnelQ_strictAntiOn_neg_one_lt {κ σ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) :
    StrictAntiOn (fresnelQ κ σ) (Set.Icc κ 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hd₁ : 0 < 1 - κ * σ + (σ - κ) * t₁ :=
    fresnelQDen_pos_of_neg_one_lt hκ₁ hκ₂ hσ ht₁.1 ht₁.2
  have hd₂ : 0 < 1 - κ * σ + (σ - κ) * t₂ :=
    fresnelQDen_pos_of_neg_one_lt hκ₁ hκ₂ hσ ht₂.1 ht₂.2
  rw [← sub_neg, fresnelQ_sub_fresnelQ hd₁.ne' hd₂.ne']
  have hκsq : κ ^ 2 - 1 < 0 := by nlinarith
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hκsq) (sub_pos.mpr hlt))
    (mul_pos hd₁ hd₂)

/-! ### Sharp Uniform Bounds and Continuity -/

/-- Uniform upper bound on `fresnelReflect` over `[1 / κ + ε, 1]` for `κ < -1`. -/
noncomputable def fresnelBoundLtNegOne (κ σ ε : ℝ) : ℝ :=
  max (max ((fresnelP κ σ (1 / κ + ε)) ^ 2) ((fresnelQ κ σ (1 / κ + ε)) ^ 2))
    (((σ - 1) / (σ + 1)) ^ 2)

/-- Definitional unfolding of `fresnelBoundLtNegOne`. -/
theorem fresnelBoundLtNegOne_def (κ σ ε : ℝ) :
    fresnelBoundLtNegOne κ σ ε =
      max (max ((fresnelP κ σ (1 / κ + ε)) ^ 2) ((fresnelQ κ σ (1 / κ + ε)) ^ 2))
        (((σ - 1) / (σ + 1)) ^ 2) :=
  rfl

/-- Uniform upper bound on `fresnelReflect` over `[κ + ε, 1]` for `-1 < κ < 0`. -/
noncomputable def fresnelBoundNegOneLt (κ σ ε : ℝ) : ℝ :=
  max (max ((fresnelP κ σ (κ + ε)) ^ 2) ((fresnelQ κ σ (κ + ε)) ^ 2))
    (((σ - 1) / (σ + 1)) ^ 2)

/-- Definitional unfolding of `fresnelBoundNegOneLt`. -/
theorem fresnelBoundNegOneLt_def (κ σ ε : ℝ) :
    fresnelBoundNegOneLt κ σ ε =
      max (max ((fresnelP κ σ (κ + ε)) ^ 2) ((fresnelQ κ σ (κ + ε)) ^ 2))
        (((σ - 1) / (σ + 1)) ^ 2) :=
  rfl

/-- Nonnegativity of `fresnelBoundLtNegOne`. -/
theorem fresnelBoundLtNegOne_nonneg (κ σ ε : ℝ) : 0 ≤ fresnelBoundLtNegOne κ σ ε :=
  le_max_of_le_right (sq_nonneg _)

/-- Nonnegativity of `fresnelBoundNegOneLt`. -/
theorem fresnelBoundNegOneLt_nonneg (κ σ ε : ℝ) : 0 ≤ fresnelBoundNegOneLt κ σ ε :=
  le_max_of_le_right (sq_nonneg _)

private lemma ratio_sq_lt_one {σ : ℝ} (hσ : 0 < σ) : ((σ - 1) / (σ + 1)) ^ 2 < 1 := by
  have hpos : 0 < σ + 1 := by linarith
  rw [div_pow, div_lt_one (pow_pos hpos 2)]
  nlinarith

private lemma sq_lt_one_of_Ioo {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : x ^ 2 < 1 := by
  nlinarith

private lemma sq_le_max_sq {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  rcases le_total 0 x with hx | hx
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

/-- Strict upper bound `fresnelBoundLtNegOne κ σ ε < 1` when `κ < -1`, `0 < σ`, `0 < ε`, and
`1 / κ + ε ≤ 1`. -/
theorem fresnelBoundLtNegOne_lt_one {κ σ ε : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hε_le : 1 / κ + ε ≤ 1) :
    fresnelBoundLtNegOne κ σ ε < 1 := by
  have hinv_le : 1 / κ ≤ 1 := ((div_lt_one_of_neg (by linarith)).mpr (by linarith)).le
  have hmem_inv : (1 / κ : ℝ) ∈ Set.Icc (1 / κ) 1 := ⟨le_rfl, hinv_le⟩
  have hmem_eps : 1 / κ + ε ∈ Set.Icc (1 / κ) 1 := ⟨by linarith, hε_le⟩
  have hmem_one : (1 : ℝ) ∈ Set.Icc (1 / κ) 1 := ⟨hinv_le, le_rfl⟩
  have hlt_inv : 1 / κ < 1 / κ + ε := by linarith
  have hκ_ne : κ ≠ 1 := by linarith
  have hp_left : -1 < fresnelP κ σ (1 / κ + ε) := by
    rw [← fresnelP_inv hκ]
    exact fresnelP_strictMonoOn_lt_neg_one hκ hσ hmem_inv hmem_eps hlt_inv
  have hp_right : fresnelP κ σ (1 / κ + ε) < 1 := by
    have hle : fresnelP κ σ (1 / κ + ε) ≤ fresnelP κ σ 1 :=
      (fresnelP_strictMonoOn_lt_neg_one hκ hσ).monotoneOn hmem_eps hmem_one hε_le
    rw [fresnelP_one hκ_ne] at hle
    have hdiv : (σ - 1) / (σ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact hle.trans_lt hdiv
  have hq_left : -1 < fresnelQ κ σ (1 / κ + ε) := by
    rw [← fresnelQ_inv hκ hσ]
    exact fresnelQ_strictMonoOn_lt_neg_one hκ hσ hmem_inv hmem_eps hlt_inv
  have hq_right : fresnelQ κ σ (1 / κ + ε) < 1 := by
    have hle : fresnelQ κ σ (1 / κ + ε) ≤ fresnelQ κ σ 1 :=
      (fresnelQ_strictMonoOn_lt_neg_one hκ hσ).monotoneOn hmem_eps hmem_one hε_le
    rw [fresnelQ_one hκ_ne] at hle
    have hdiv : -(σ - 1) / (σ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact hle.trans_lt hdiv
  rw [fresnelBoundLtNegOne_def]
  exact max_lt
    (max_lt (sq_lt_one_of_Ioo hp_left hp_right) (sq_lt_one_of_Ioo hq_left hq_right))
    (ratio_sq_lt_one hσ)

/-- Strict upper bound `fresnelBoundNegOneLt κ σ ε < 1` when `-1 < κ < 0`, `0 < σ`, `0 < ε`, and
`κ + ε ≤ 1`. -/
theorem fresnelBoundNegOneLt_lt_one {κ σ ε : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (hε : 0 < ε) (hε_le : κ + ε ≤ 1) :
    fresnelBoundNegOneLt κ σ ε < 1 := by
  have hk_le : κ ≤ 1 := by linarith
  have hmem_k : κ ∈ Set.Icc κ 1 := ⟨le_rfl, hk_le⟩
  have hmem_eps : κ + ε ∈ Set.Icc κ 1 := ⟨by linarith, hε_le⟩
  have hmem_one : (1 : ℝ) ∈ Set.Icc κ 1 := ⟨hk_le, le_rfl⟩
  have hlt_k : κ < κ + ε := by linarith
  have hκ_ne : κ ≠ 1 := by linarith
  have hp_right : fresnelP κ σ (κ + ε) < 1 := by
    rw [← fresnelP_self hκ₁ hκ₂ hσ]
    exact fresnelP_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ hmem_k hmem_eps hlt_k
  have hp_left : -1 < fresnelP κ σ (κ + ε) := by
    have hle : fresnelP κ σ 1 ≤ fresnelP κ σ (κ + ε) :=
      (fresnelP_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ).antitoneOn hmem_eps hmem_one hε_le
    rw [fresnelP_one hκ_ne] at hle
    have hdiv : -1 < (σ - 1) / (σ + 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    exact hdiv.trans_le hle
  have hq_right : fresnelQ κ σ (κ + ε) < 1 := by
    rw [← fresnelQ_self hκ₁ hκ₂]
    exact fresnelQ_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ hmem_k hmem_eps hlt_k
  have hq_left : -1 < fresnelQ κ σ (κ + ε) := by
    have hle : fresnelQ κ σ 1 ≤ fresnelQ κ σ (κ + ε) :=
      (fresnelQ_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ).antitoneOn hmem_eps hmem_one hε_le
    rw [fresnelQ_one hκ_ne] at hle
    have hdiv : -1 < -(σ - 1) / (σ + 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    exact hdiv.trans_le hle
  rw [fresnelBoundNegOneLt_def]
  exact max_lt
    (max_lt (sq_lt_one_of_Ioo hp_left hp_right) (sq_lt_one_of_Ioo hq_left hq_right))
    (ratio_sq_lt_one hσ)

/-- Nonnegativity of `fresnelReflect` for nonnegative weights `α, β`. -/
theorem fresnelReflect_nonneg {κ σ α β t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ fresnelReflect κ σ α β t := by
  rw [fresnelReflect_def]
  exact add_nonneg (mul_nonneg hα (sq_nonneg _)) (mul_nonneg hβ (sq_nonneg _))

/-- Upper bound `fresnelTransmit ≤ 1` for nonnegative weights `α, β`. -/
theorem fresnelTransmit_le_one {κ σ α β t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    fresnelTransmit κ σ α β t ≤ 1 := by
  rw [fresnelTransmit_def]
  linarith [fresnelReflect_nonneg (κ := κ) (σ := σ) (t := t) hα hβ]

/-- Sharp upper bound on `fresnelReflect` over `[1 / κ + ε, 1]` when `κ < -1`, `0 < σ`, `0 < ε`,
and `α, β ≥ 0` with `α + β = 1`. -/
theorem fresnelReflect_le_fresnelBoundLtNegOne {κ σ ε α β t : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (ht : t ∈ Set.Icc (1 / κ + ε) 1) :
    fresnelReflect κ σ α β t ≤ fresnelBoundLtNegOne κ σ ε := by
  have hmem_eps : 1 / κ + ε ∈ Set.Icc (1 / κ) 1 := ⟨by linarith, le_trans ht.1 ht.2⟩
  have hmem_t : t ∈ Set.Icc (1 / κ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hmem_one : (1 : ℝ) ∈ Set.Icc (1 / κ) 1 := ⟨le_trans hmem_eps.1 hmem_eps.2, le_rfl⟩
  have hκ_ne : κ ≠ 1 := by linarith
  have hp_sq : (fresnelP κ σ t) ^ 2 ≤ fresnelBoundLtNegOne κ σ ε := by
    have hlo : fresnelP κ σ (1 / κ + ε) ≤ fresnelP κ σ t :=
      (fresnelP_strictMonoOn_lt_neg_one hκ hσ).monotoneOn hmem_eps hmem_t ht.1
    have hhi : fresnelP κ σ t ≤ (σ - 1) / (σ + 1) := by
      rw [← fresnelP_one hκ_ne]
      exact (fresnelP_strictMonoOn_lt_neg_one hκ hσ).monotoneOn hmem_t hmem_one ht.2
    rw [fresnelBoundLtNegOne_def]
    rcases le_max_iff.mp (sq_le_max_sq hlo hhi) with h | h
    · exact le_max_of_le_left (le_max_of_le_left h)
    · exact le_max_of_le_right h
  have hq_sq : (fresnelQ κ σ t) ^ 2 ≤ fresnelBoundLtNegOne κ σ ε := by
    have hlo : fresnelQ κ σ (1 / κ + ε) ≤ fresnelQ κ σ t :=
      (fresnelQ_strictMonoOn_lt_neg_one hκ hσ).monotoneOn hmem_eps hmem_t ht.1
    have hhi : fresnelQ κ σ t ≤ -(σ - 1) / (σ + 1) := by
      rw [← fresnelQ_one hκ_ne]
      exact (fresnelQ_strictMonoOn_lt_neg_one hκ hσ).monotoneOn hmem_t hmem_one ht.2
    rw [fresnelBoundLtNegOne_def]
    rcases le_max_iff.mp (sq_le_max_sq hlo hhi) with h | h
    · exact le_max_of_le_left (le_max_of_le_right h)
    · refine le_max_of_le_right ?_
      simpa only [neg_div, neg_sq] using h
  rw [fresnelReflect_def]
  calc
    α * (fresnelP κ σ t) ^ 2 + β * (fresnelQ κ σ t) ^ 2
        ≤ α * fresnelBoundLtNegOne κ σ ε + β * fresnelBoundLtNegOne κ σ ε :=
      add_le_add (mul_le_mul_of_nonneg_left hp_sq hα) (mul_le_mul_of_nonneg_left hq_sq hβ)
    _ = (α + β) * fresnelBoundLtNegOne κ σ ε := by ring
    _ = fresnelBoundLtNegOne κ σ ε := by rw [hαβ, one_mul]

/-- Sharp lower bound on `fresnelTransmit` over `[1 / κ + ε, 1]` when `κ < -1`, `0 < σ`, `0 < ε`,
and `α, β ≥ 0` with `α + β = 1`. -/
theorem one_sub_fresnelBoundLtNegOne_le_fresnelTransmit {κ σ ε α β t : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (ht : t ∈ Set.Icc (1 / κ + ε) 1) :
    1 - fresnelBoundLtNegOne κ σ ε ≤ fresnelTransmit κ σ α β t := by
  rw [fresnelTransmit_def]
  exact sub_le_sub_left (fresnelReflect_le_fresnelBoundLtNegOne hκ hσ hε hα hβ hαβ ht) 1

/-- Strict positivity of `fresnelTransmit` over `[1 / κ + ε, 1]` when `κ < -1`, `0 < σ`, `0 < ε`,
and `α, β ≥ 0` with `α + β = 1`. -/
theorem fresnelTransmit_pos_of_lt_neg_one {κ σ ε α β t : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (ht : t ∈ Set.Icc (1 / κ + ε) 1) :
    0 < fresnelTransmit κ σ α β t := by
  have hlt : fresnelBoundLtNegOne κ σ ε < 1 :=
    fresnelBoundLtNegOne_lt_one hκ hσ hε (le_trans ht.1 ht.2)
  have hle : 1 - fresnelBoundLtNegOne κ σ ε ≤ fresnelTransmit κ σ α β t :=
    one_sub_fresnelBoundLtNegOne_le_fresnelTransmit hκ hσ hε hα hβ hαβ ht
  linarith

/-- Sharp upper bound on `fresnelReflect` over `[κ + ε, 1]` when `-1 < κ < 0`, `0 < σ`, `0 < ε`,
and `α, β ≥ 0` with `α + β = 1`. -/
theorem fresnelReflect_le_fresnelBoundNegOneLt {κ σ ε α β t : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (hε : 0 < ε)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (ht : t ∈ Set.Icc (κ + ε) 1) :
    fresnelReflect κ σ α β t ≤ fresnelBoundNegOneLt κ σ ε := by
  have hmem_eps : κ + ε ∈ Set.Icc κ 1 := ⟨by linarith, le_trans ht.1 ht.2⟩
  have hmem_t : t ∈ Set.Icc κ 1 := ⟨by linarith [ht.1], ht.2⟩
  have hmem_one : (1 : ℝ) ∈ Set.Icc κ 1 := ⟨le_trans hmem_eps.1 hmem_eps.2, le_rfl⟩
  have hκ_ne : κ ≠ 1 := by linarith
  have hp_sq : (fresnelP κ σ t) ^ 2 ≤ fresnelBoundNegOneLt κ σ ε := by
    have hlo : (σ - 1) / (σ + 1) ≤ fresnelP κ σ t := by
      rw [← fresnelP_one hκ_ne]
      exact (fresnelP_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ).antitoneOn hmem_t hmem_one ht.2
    have hhi : fresnelP κ σ t ≤ fresnelP κ σ (κ + ε) :=
      (fresnelP_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ).antitoneOn hmem_eps hmem_t ht.1
    rw [fresnelBoundNegOneLt_def]
    rcases le_max_iff.mp (sq_le_max_sq hlo hhi) with h | h
    · exact le_max_of_le_right h
    · exact le_max_of_le_left (le_max_of_le_left h)
  have hq_sq : (fresnelQ κ σ t) ^ 2 ≤ fresnelBoundNegOneLt κ σ ε := by
    have hlo : -(σ - 1) / (σ + 1) ≤ fresnelQ κ σ t := by
      rw [← fresnelQ_one hκ_ne]
      exact (fresnelQ_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ).antitoneOn hmem_t hmem_one ht.2
    have hhi : fresnelQ κ σ t ≤ fresnelQ κ σ (κ + ε) :=
      (fresnelQ_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ).antitoneOn hmem_eps hmem_t ht.1
    rw [fresnelBoundNegOneLt_def]
    rcases le_max_iff.mp (sq_le_max_sq hlo hhi) with h | h
    · refine le_max_of_le_right ?_
      simpa only [neg_div, neg_sq] using h
    · exact le_max_of_le_left (le_max_of_le_right h)
  rw [fresnelReflect_def]
  calc
    α * (fresnelP κ σ t) ^ 2 + β * (fresnelQ κ σ t) ^ 2
        ≤ α * fresnelBoundNegOneLt κ σ ε + β * fresnelBoundNegOneLt κ σ ε :=
      add_le_add (mul_le_mul_of_nonneg_left hp_sq hα) (mul_le_mul_of_nonneg_left hq_sq hβ)
    _ = (α + β) * fresnelBoundNegOneLt κ σ ε := by ring
    _ = fresnelBoundNegOneLt κ σ ε := by rw [hαβ, one_mul]

/-- Sharp lower bound on `fresnelTransmit` over `[κ + ε, 1]` when `-1 < κ < 0`, `0 < σ`, `0 < ε`,
and `α, β ≥ 0` with `α + β = 1`. -/
theorem one_sub_fresnelBoundNegOneLt_le_fresnelTransmit {κ σ ε α β t : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (hε : 0 < ε)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (ht : t ∈ Set.Icc (κ + ε) 1) :
    1 - fresnelBoundNegOneLt κ σ ε ≤ fresnelTransmit κ σ α β t := by
  rw [fresnelTransmit_def]
  exact sub_le_sub_left (fresnelReflect_le_fresnelBoundNegOneLt hκ₁ hκ₂ hσ hε hα hβ hαβ ht) 1

/-- Strict positivity of `fresnelTransmit` over `[κ + ε, 1]` when `-1 < κ < 0`, `0 < σ`, `0 < ε`,
and `α, β ≥ 0` with `α + β = 1`. -/
theorem fresnelTransmit_pos_of_neg_one_lt {κ σ ε α β t : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (hε : 0 < ε)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (ht : t ∈ Set.Icc (κ + ε) 1) :
    0 < fresnelTransmit κ σ α β t := by
  have hlt : fresnelBoundNegOneLt κ σ ε < 1 :=
    fresnelBoundNegOneLt_lt_one hκ₁ hκ₂ hσ hε (le_trans ht.1 ht.2)
  have hle : 1 - fresnelBoundNegOneLt κ σ ε ≤ fresnelTransmit κ σ α β t :=
    one_sub_fresnelBoundNegOneLt_le_fresnelTransmit hκ₁ hκ₂ hσ hε hα hβ hαβ ht
  linarith

/-- Continuity of `fresnelP κ σ` on `[1 / κ, 1]` when `κ < -1` and `0 < σ`. -/
theorem continuousOn_fresnelP_lt_neg_one {κ σ : ℝ} (hκ : κ < -1) (hσ : 0 < σ) :
    ContinuousOn (fresnelP κ σ) (Set.Icc (1 / κ) 1) := by
  have hfun : fresnelP κ σ = fun t ↦ (σ + κ - (1 + κ * σ) * t) / (σ - κ + (1 - κ * σ) * t) := by
    ext t
    exact fresnelP_def κ σ t
  rw [hfun]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro t ht
  exact (fresnelPDen_pos_of_lt_neg_one hκ hσ ht.1 ht.2).ne'

/-- Continuity of `fresnelQ κ σ` on `[1 / κ, 1]` when `κ < -1` and `0 < σ`. -/
theorem continuousOn_fresnelQ_lt_neg_one {κ σ : ℝ} (hκ : κ < -1) (hσ : 0 < σ) :
    ContinuousOn (fresnelQ κ σ) (Set.Icc (1 / κ) 1) := by
  have hfun : fresnelQ κ σ = fun t ↦ (1 + κ * σ - (σ + κ) * t) / (1 - κ * σ + (σ - κ) * t) := by
    ext t
    exact fresnelQ_def κ σ t
  rw [hfun]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro t ht
  exact (fresnelQDen_pos_of_lt_neg_one hκ hσ ht.1 ht.2).ne'

/-- Continuity of `fresnelReflect κ σ α β` on `[1 / κ, 1]` when `κ < -1` and `0 < σ`. -/
theorem continuousOn_fresnelReflect_lt_neg_one {κ σ α β : ℝ} (hκ : κ < -1) (hσ : 0 < σ) :
    ContinuousOn (fresnelReflect κ σ α β) (Set.Icc (1 / κ) 1) := by
  have hfun : fresnelReflect κ σ α β =
      fun t ↦ α * (fresnelP κ σ t) ^ 2 + β * (fresnelQ κ σ t) ^ 2 := by
    ext t
    exact fresnelReflect_def κ σ α β t
  rw [hfun]
  exact ((continuousOn_const.mul ((continuousOn_fresnelP_lt_neg_one hκ hσ).pow 2)).add
    (continuousOn_const.mul ((continuousOn_fresnelQ_lt_neg_one hκ hσ).pow 2)))

/-- Continuity of `fresnelTransmit κ σ α β` on `[1 / κ, 1]` when `κ < -1` and `0 < σ`. -/
theorem continuousOn_fresnelTransmit_lt_neg_one {κ σ α β : ℝ} (hκ : κ < -1) (hσ : 0 < σ) :
    ContinuousOn (fresnelTransmit κ σ α β) (Set.Icc (1 / κ) 1) := by
  have hfun : fresnelTransmit κ σ α β = fun t ↦ 1 - fresnelReflect κ σ α β t := by
    ext t
    exact fresnelTransmit_def κ σ α β t
  rw [hfun]
  exact continuousOn_const.sub (continuousOn_fresnelReflect_lt_neg_one hκ hσ)

/-- Continuity of `fresnelP κ σ` on `[κ, 1]` when `-1 < κ < 0` and `0 < σ`. -/
theorem continuousOn_fresnelP_neg_one_lt {κ σ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) :
    ContinuousOn (fresnelP κ σ) (Set.Icc κ 1) := by
  have hfun : fresnelP κ σ = fun t ↦ (σ + κ - (1 + κ * σ) * t) / (σ - κ + (1 - κ * σ) * t) := by
    ext t
    exact fresnelP_def κ σ t
  rw [hfun]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro t ht
  exact (fresnelPDen_pos_of_neg_one_lt hκ₁ hκ₂ hσ ht.1 ht.2).ne'

/-- Continuity of `fresnelQ κ σ` on `[κ, 1]` when `-1 < κ < 0` and `0 < σ`. -/
theorem continuousOn_fresnelQ_neg_one_lt {κ σ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) :
    ContinuousOn (fresnelQ κ σ) (Set.Icc κ 1) := by
  have hfun : fresnelQ κ σ = fun t ↦ (1 + κ * σ - (σ + κ) * t) / (1 - κ * σ + (σ - κ) * t) := by
    ext t
    exact fresnelQ_def κ σ t
  rw [hfun]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro t ht
  exact (fresnelQDen_pos_of_neg_one_lt hκ₁ hκ₂ hσ ht.1 ht.2).ne'

/-- Continuity of `fresnelReflect κ σ α β` on `[κ, 1]` when `-1 < κ < 0` and `0 < σ`. -/
theorem continuousOn_fresnelReflect_neg_one_lt {κ σ α β : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) :
    ContinuousOn (fresnelReflect κ σ α β) (Set.Icc κ 1) := by
  have hfun : fresnelReflect κ σ α β =
      fun t ↦ α * (fresnelP κ σ t) ^ 2 + β * (fresnelQ κ σ t) ^ 2 := by
    ext t
    exact fresnelReflect_def κ σ α β t
  rw [hfun]
  exact ((continuousOn_const.mul ((continuousOn_fresnelP_neg_one_lt hκ₁ hκ₂ hσ).pow 2)).add
    (continuousOn_const.mul ((continuousOn_fresnelQ_neg_one_lt hκ₁ hκ₂ hσ).pow 2)))

/-- Continuity of `fresnelTransmit κ σ α β` on `[κ, 1]` when `-1 < κ < 0` and `0 < σ`. -/
theorem continuousOn_fresnelTransmit_neg_one_lt {κ σ α β : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) :
    ContinuousOn (fresnelTransmit κ σ α β) (Set.Icc κ 1) := by
  have hfun : fresnelTransmit κ σ α β = fun t ↦ 1 - fresnelReflect κ σ α β t := by
    ext t
    exact fresnelTransmit_def κ σ α β t
  rw [hfun]
  exact continuousOn_const.sub (continuousOn_fresnelReflect_neg_one_lt hκ₁ hκ₂ hσ)

/-! ### Finite Level Sets -/

private lemma finite_fresnelReflect_preimage_aux {κ σ α β c a : ℝ}
    (ha : a ≤ 1)
    (hdenP : ∀ t ∈ Set.Icc a 1, σ - κ + (1 - κ * σ) * t ≠ 0)
    (hdenQ : ∀ t ∈ Set.Icc a 1, 1 - κ * σ + (σ - κ) * t ≠ 0)
    (hneq : fresnelReflect κ σ α β a ≠ fresnelReflect κ σ α β 1) :
    ({t ∈ Set.Icc a 1 | fresnelReflect κ σ α β t = c}).Finite := by
  let np : Polynomial ℝ := Polynomial.C (σ + κ) - Polynomial.C (1 + κ * σ) * Polynomial.X
  let dp : Polynomial ℝ := Polynomial.C (σ - κ) + Polynomial.C (1 - κ * σ) * Polynomial.X
  let nq : Polynomial ℝ := Polynomial.C (1 + κ * σ) - Polynomial.C (σ + κ) * Polynomial.X
  let dq : Polynomial ℝ := Polynomial.C (1 - κ * σ) + Polynomial.C (σ - κ) * Polynomial.X
  let P : Polynomial ℝ :=
    Polynomial.C α * np ^ 2 * dq ^ 2 +
      Polynomial.C β * nq ^ 2 * dp ^ 2 -
      Polynomial.C c * dp ^ 2 * dq ^ 2
  have heval : ∀ t ∈ Set.Icc a 1,
      P.eval t = (fresnelReflect κ σ α β t - c) *
        (σ - κ + (1 - κ * σ) * t) ^ 2 * (1 - κ * σ + (σ - κ) * t) ^ 2 := by
    intro t ht
    have hp : np.eval t = σ + κ - (1 + κ * σ) * t := by simp [np]
    have hdp : dp.eval t = σ - κ + (1 - κ * σ) * t := by simp [dp]
    have hq : nq.eval t = 1 + κ * σ - (σ + κ) * t := by simp [nq]
    have hdq : dq.eval t = 1 - κ * σ + (σ - κ) * t := by simp [dq]
    have hd1 : (σ - κ + (1 - κ * σ) * t) ^ 2 ≠ 0 := pow_ne_zero 2 (hdenP t ht)
    have hd2 : (1 - κ * σ + (σ - κ) * t) ^ 2 ≠ 0 := pow_ne_zero 2 (hdenQ t ht)
    rw [show P.eval t = α * (np.eval t) ^ 2 * (dq.eval t) ^ 2 +
        β * (nq.eval t) ^ 2 * (dp.eval t) ^ 2 - c * (dp.eval t) ^ 2 * (dq.eval t) ^ 2 by
      simp [P]]
    rw [hp, hdp, hq, hdq, fresnelReflect_def, fresnelP_def, fresnelQ_def]
    calc
      α * (σ + κ - (1 + κ * σ) * t) ^ 2 * (1 - κ * σ + (σ - κ) * t) ^ 2 +
          β * (1 + κ * σ - (σ + κ) * t) ^ 2 * (σ - κ + (1 - κ * σ) * t) ^ 2 -
          c * (σ - κ + (1 - κ * σ) * t) ^ 2 * (1 - κ * σ + (σ - κ) * t) ^ 2
          = α * ((σ + κ - (1 + κ * σ) * t) ^ 2 / (σ - κ + (1 - κ * σ) * t) ^ 2 *
                (σ - κ + (1 - κ * σ) * t) ^ 2) * (1 - κ * σ + (σ - κ) * t) ^ 2 +
              β * ((1 + κ * σ - (σ + κ) * t) ^ 2 / (1 - κ * σ + (σ - κ) * t) ^ 2 *
                (1 - κ * σ + (σ - κ) * t) ^ 2) * (σ - κ + (1 - κ * σ) * t) ^ 2 -
              c * (σ - κ + (1 - κ * σ) * t) ^ 2 * (1 - κ * σ + (σ - κ) * t) ^ 2 := by
        rw [div_mul_cancel₀ _ hd1, div_mul_cancel₀ _ hd2]
      _ = (α * ((σ + κ - (1 + κ * σ) * t) / (σ - κ + (1 - κ * σ) * t)) ^ 2 +
            β * ((1 + κ * σ - (σ + κ) * t) / (1 - κ * σ + (σ - κ) * t)) ^ 2 - c) *
            (σ - κ + (1 - κ * σ) * t) ^ 2 * (1 - κ * σ + (σ - κ) * t) ^ 2 := by
        rw [div_pow, div_pow]
        ring
  have hP0 : P ≠ 0 := by
    intro h0
    have hmem_a : a ∈ Set.Icc a 1 := ⟨le_rfl, ha⟩
    have hmem_1 : (1 : ℝ) ∈ Set.Icc a 1 := ⟨ha, le_rfl⟩
    have ha0 : P.eval a = 0 := by rw [h0, Polynomial.eval_zero]
    have h10 : P.eval 1 = 0 := by rw [h0, Polynomial.eval_zero]
    rw [heval a hmem_a] at ha0
    rw [heval 1 hmem_1] at h10
    have ha_eq : fresnelReflect κ σ α β a = c := by
      rcases mul_eq_zero.mp ha0 with hleft | hdq0
      · rcases mul_eq_zero.mp hleft with hdiff | hdp0
        · exact sub_eq_zero.mp hdiff
        · exact False.elim ((hdenP a hmem_a) (sq_eq_zero_iff.mp hdp0))
      · exact False.elim ((hdenQ a hmem_a) (sq_eq_zero_iff.mp hdq0))
    have h1_eq : fresnelReflect κ σ α β 1 = c := by
      rcases mul_eq_zero.mp h10 with hleft | hdq0
      · rcases mul_eq_zero.mp hleft with hdiff | hdp0
        · exact sub_eq_zero.mp hdiff
        · exact False.elim ((hdenP 1 hmem_1) (sq_eq_zero_iff.mp hdp0))
      · exact False.elim ((hdenQ 1 hmem_1) (sq_eq_zero_iff.mp hdq0))
    exact hneq (ha_eq.trans h1_eq.symm)
  refine Set.Finite.subset (P.roots.toFinset.finite_toSet) ?_
  intro t ht
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def,
    heval t ht.1, ht.2, sub_self, zero_mul, zero_mul]

/-- Finiteness of every level set of `fresnelReflect κ σ α β` on `[1 / κ, 1]` when `κ < -1`,
`0 < σ`, `0 ≤ α`, `0 ≤ β`, and `α + β = 1`. -/
theorem finite_fresnelReflect_preimage_lt_neg_one {κ σ α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (c : ℝ) :
    ({t ∈ Set.Icc (1 / κ) 1 | fresnelReflect κ σ α β t = c}).Finite := by
  have ha : 1 / κ ≤ 1 := ((div_lt_one_of_neg (by linarith)).mpr (by linarith)).le
  have hε : 0 < 1 - 1 / κ := sub_pos.mpr ((div_lt_one_of_neg (by linarith)).mpr (by linarith))
  have h1_mem : (1 : ℝ) ∈ Set.Icc (1 / κ + (1 - 1 / κ)) 1 := ⟨by linarith, le_rfl⟩
  have hlt1 : fresnelReflect κ σ α β 1 < 1 :=
    (fresnelReflect_le_fresnelBoundLtNegOne hκ hσ hε hα hβ hαβ h1_mem).trans_lt
      (fresnelBoundLtNegOne_lt_one hκ hσ hε (by linarith))
  have hinv1 : fresnelReflect κ σ α β (1 / κ) = 1 := by
    rw [fresnelReflect_def, fresnelP_inv hκ, fresnelQ_inv hκ hσ]
    linarith
  exact finite_fresnelReflect_preimage_aux ha
    (fun t ht ↦ (fresnelPDen_pos_of_lt_neg_one hκ hσ ht.1 ht.2).ne')
    (fun t ht ↦ (fresnelQDen_pos_of_lt_neg_one hκ hσ ht.1 ht.2).ne')
    (by rw [hinv1]; exact hlt1.ne')

/-- Finiteness of every level set of `fresnelReflect κ σ α β` on `[κ, 1]` when `-1 < κ < 0`,
`0 < σ`, `0 ≤ α`, `0 ≤ β`, and `α + β = 1`. -/
theorem finite_fresnelReflect_preimage_neg_one_lt {κ σ α β : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (c : ℝ) :
    ({t ∈ Set.Icc κ 1 | fresnelReflect κ σ α β t = c}).Finite := by
  have ha : κ ≤ 1 := by linarith
  have hε : 0 < 1 - κ := by linarith
  have h1_mem : (1 : ℝ) ∈ Set.Icc (κ + (1 - κ)) 1 := ⟨by linarith, le_rfl⟩
  have hlt1 : fresnelReflect κ σ α β 1 < 1 :=
    (fresnelReflect_le_fresnelBoundNegOneLt hκ₁ hκ₂ hσ hε hα hβ hαβ h1_mem).trans_lt
      (fresnelBoundNegOneLt_lt_one hκ₁ hκ₂ hσ hε (by linarith))
  have hk1 : fresnelReflect κ σ α β κ = 1 := by
    rw [fresnelReflect_def, fresnelP_self hκ₁ hκ₂ hσ, fresnelQ_self hκ₁ hκ₂]
    linarith
  exact finite_fresnelReflect_preimage_aux ha
    (fun t ht ↦ (fresnelPDen_pos_of_neg_one_lt hκ₁ hκ₂ hσ ht.1 ht.2).ne')
    (fun t ht ↦ (fresnelQDen_pos_of_neg_one_lt hκ₁ hκ₂ hσ ht.1 ht.2).ne')
    (by rw [hk1]; exact hlt1.ne')

/-! ### Counterexamples to Literal Inequalities in Propositions 3.1 and 4.1 -/

/-- Counterexample showing `t_Γ(x) < 1` can fail for `κ < -1` when `σ = 1` and `x · m = 1`. -/
theorem counterexample_prop3_1_strict_lt_one :
    fresnelTransmit (-2) 1 1 0 1 = 1 := by
  rw [fresnelTransmit_def, fresnelReflect_def, fresnelP_def, fresnelQ_def]
  norm_num

/-- Counterexample showing there need not exist `C` with `r_Γ ≤ C` and `C < t_Γ` on
`[1 / κ + ε, 1]` for `κ < -1`. -/
theorem counterexample_prop3_1_lower_bound :
    ¬ ∃ C : ℝ,
      (∀ t ∈ Set.Icc (1 / (-2 : ℝ) + 1 / 100) 1, fresnelReflect (-2) 1 1 0 t ≤ C) ∧
      (∀ t ∈ Set.Icc (1 / (-2 : ℝ) + 1 / 100) 1, C < fresnelTransmit (-2) 1 1 0 t) := by
  rintro ⟨C, hle, hlt⟩
  have hmem : (1 / (-2 : ℝ) + 1 / 100 : ℝ) ∈ Set.Icc (1 / (-2 : ℝ) + 1 / 100) 1 :=
    ⟨le_rfl, by norm_num⟩
  have h1 := hle _ hmem
  have h2 := hlt _ hmem
  rw [fresnelReflect_def, fresnelP_def, fresnelQ_def] at h1
  rw [fresnelTransmit_def, fresnelReflect_def, fresnelP_def, fresnelQ_def] at h2
  norm_num at h1 h2
  linarith

/-- Counterexample showing `t_Γ(x) < 1` can fail for `-1 < κ < 0` when `σ = 1` and `x · m = 1`. -/
theorem counterexample_prop4_1_strict_lt_one :
    fresnelTransmit (-1 / 2) 1 1 0 1 = 1 := by
  rw [fresnelTransmit_def, fresnelReflect_def, fresnelP_def, fresnelQ_def]
  norm_num

/-- Counterexample showing there need not exist `C` with `r_Γ ≤ C` and `C < t_Γ` on
`[κ + ε, 1]` for `-1 < κ < 0`. -/
theorem counterexample_prop4_1_lower_bound :
    ¬ ∃ C : ℝ,
      (∀ t ∈ Set.Icc (-1 / 2 + 1 / 100 : ℝ) 1, fresnelReflect (-1 / 2) 1 1 0 t ≤ C) ∧
      (∀ t ∈ Set.Icc (-1 / 2 + 1 / 100 : ℝ) 1, C < fresnelTransmit (-1 / 2) 1 1 0 t) := by
  rintro ⟨C, hle, hlt⟩
  have hmem : (-1 / 2 + 1 / 100 : ℝ) ∈ Set.Icc (-1 / 2 + 1 / 100 : ℝ) 1 :=
    ⟨le_rfl, by norm_num⟩
  have h1 := hle _ hmem
  have h2 := hlt _ hmem
  rw [fresnelReflect_def, fresnelP_def, fresnelQ_def] at h1
  rw [fresnelTransmit_def, fresnelReflect_def, fresnelP_def, fresnelQ_def] at h2
  norm_num at h1 h2
  linarith

end Papers.arxiv_2603_11092

end
