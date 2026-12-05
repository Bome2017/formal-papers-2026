module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe S. Abril-Bermúdez, David N. Fisher,
   Jean-Baptiste Gramain, Francisco J. Pérez-Reche, "Environment-Driven Emergence of
   Higher-Order Collective Behavior", arXiv:2602.15256 (v1), https://arxiv.org/abs/2602.15256v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15256.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Static Shared-Environment No-Go Theorem and Dynamic Transition

This module formalizes Appendix C and the static-vs-dynamic results of Felipe S.
Abril-Bermúdez, David N. Fisher, Jean-Baptiste Gramain, and Francisco J. Pérez-Reche,
*Environment-Driven Emergence of Higher-Order Collective Behavior* (`arXiv:2602.15256v1`,
`main.tex` pp. 3–5 & Figs. 2–3, Supplemental Material Appendix C Theorem C.1 & Eqs. (C1)–(C7)),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_15256.static_gaussianCov_apply`, `static_corrCoeff_eq`,
  `static_gaussianOInfo_eq`: closed-form covariance matrix, pairwise correlation coefficients,
  and constant O-information under time-independent environmental coupling `f_k(t) = φ_k`
  (`SM` Eqs. (C1)–(C3)).
* `Papers.arxiv_2602_15256.static_oInfo_poly_identity`, `static_oInfo_quotient_ge_one`,
  `theorem_C1_no_go_synergy`: polynomial identity (`SM` Eqs. (C4)–(C5)) and Theorem C.1
  proving that static shared environments cannot generate synergy (`Ω ≥ 0`, with `Ω = 0` iff at
  least one `φ_k = 0`).
* `Papers.arxiv_2602_15256.single_theta_zero_corr_and_oInfo`,
  `fig2c_static_oInfo_benchmark`, `two_theta_zero_degenerate`: boundary behavior when one or
  more local noise parameters `θ_k` vanish (`main.tex` p. 4, Fig. 2(c), `SM` Eqs. (C6)–(C7)).
* `Papers.arxiv_2602_15256.dynamic_redundancy_to_synergy_transition`: proof of a continuous
  redundancy-to-synergy transition (`Ω(1) > 0`, `Ω(10) < 0`, and `∃ t ∈ (1, 10), Ω(t) = 0`) for
  exponential-power coupling `f_k(t) = φ_k t^{α_k} exp(-β_k t)` (`main.tex` pp. 4–5 & Fig. 3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_15256

open MeasureTheory Real
open scoped Matrix

/-! ### Correlation-Space Algebraic Identities -/

private lemma corrCoeff_sq_eq {C : Matrix (Fin 3) (Fin 3) ℝ} {i j : Fin 3}
    (hii : 0 < C i i) (hjj : 0 < C j j) :
    corrCoeff C i j ^ 2 = C i j ^ 2 / (C i i * C j j) := by
  rw [corrCoeff_apply, div_pow, Real.sq_sqrt (mul_nonneg hii.le hjj.le)]

private lemma corrCoeff_triple_prod {C : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : 0 < C 0 0) (h11 : 0 < C 1 1) (h22 : 0 < C 2 2) :
    corrCoeff C 0 1 * corrCoeff C 0 2 * corrCoeff C 1 2 =
      (C 0 1 * C 0 2 * C 1 2) / (C 0 0 * C 1 1 * C 2 2) := by
  rw [corrCoeff_apply, corrCoeff_apply, corrCoeff_apply, div_mul_div_comm, div_mul_div_comm]
  congr 1
  have hprod : (C 0 0 * C 1 1) * (C 0 0 * C 2 2) * (C 1 1 * C 2 2) =
      (C 0 0 * C 1 1 * C 2 2) ^ 2 := by ring
  rw [← Real.sqrt_mul (mul_nonneg h00.le h11.le),
    ← Real.sqrt_mul (mul_nonneg (mul_nonneg h00.le h11.le) (mul_nonneg h00.le h22.le)),
    hprod, Real.sqrt_sq (by positivity)]

/-- For any symmetric `3 × 3` matrix `C` with strictly positive diagonal entries,
`g*(ρ₀₁, ρ₀₂, ρ₁₂) = det(C) / (C₀₀ C₁₁ C₂₂)` (`SM` Eq. (A8)). -/
theorem corrPosDefFunctional_eq_det_div {C : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : C 1 0 = C 0 1) (h20 : C 2 0 = C 0 2) (h21 : C 2 1 = C 1 2)
    (h00 : 0 < C 0 0) (h11 : 0 < C 1 1) (h22 : 0 < C 2 2) :
    corrPosDefFunctional (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) =
      C.det / (C 0 0 * C 1 1 * C 2 2) := by
  rw [corrPosDefFunctional_apply, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ),
    corrCoeff_triple_prod h00 h11 h22, corrCoeff_sq_eq h00 h11, corrCoeff_sq_eq h00 h22,
    corrCoeff_sq_eq h11 h22, Matrix.det_fin_three, h10, h20, h21]
  have hd : C 0 0 * C 1 1 * C 2 2 ≠ 0 := (mul_pos (mul_pos h00 h11) h22).ne'
  field_simp [hd]
  ring

private lemma one_sub_corrCoeff_sq {C : Matrix (Fin 3) (Fin 3) ℝ} {i j : Fin 3}
    (hii : 0 < C i i) (hjj : 0 < C j j) :
    1 - corrCoeff C i j ^ 2 = (C i i * C j j - C i j ^ 2) / (C i i * C j j) := by
  rw [corrCoeff_sq_eq hii hjj]
  have hij : C i i * C j j ≠ 0 := (mul_pos hii hjj).ne'
  field_simp [hij]

private lemma zeroOInfoFunctional_eq_div {C : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : 0 < C 0 0) (h11 : 0 < C 1 1) (h22 : 0 < C 2 2) :
    zeroOInfoFunctional (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) =
      (2 * C 0 0 * C 1 1 * C 2 2 * C 0 1 * C 0 2 * C 1 2 -
        C 0 1 ^ 2 * C 0 2 ^ 2 * C 1 1 * C 2 2 - C 0 1 ^ 2 * C 1 2 ^ 2 * C 0 0 * C 2 2 -
        C 0 2 ^ 2 * C 1 2 ^ 2 * C 0 0 * C 1 1 + C 0 1 ^ 2 * C 0 2 ^ 2 * C 1 2 ^ 2) /
      (C 0 0 * C 1 1 * C 2 2) ^ 2 := by
  rw [zeroOInfoFunctional_apply, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ),
    corrCoeff_triple_prod h00 h11 h22, corrCoeff_sq_eq h00 h11, corrCoeff_sq_eq h00 h22,
    corrCoeff_sq_eq h11 h22]
  have hd : C 0 0 * C 1 1 * C 2 2 ≠ 0 := (mul_pos (mul_pos h00 h11) h22).ne'
  field_simp [hd]

private lemma gaussianOInfoCorr_pos_of_zeroOInfo_pos {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (hd1 : 0 < 1 - ρ₁₂ ^ 2) (hd2 : 0 < 1 - ρ₁₃ ^ 2) (hd3 : 0 < 1 - ρ₂₃ ^ 2)
    (hg : 0 < zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃) :
    0 < gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ := by
  rw [gaussianOInfoCorr_def]; rw [zeroOInfoFunctional_apply] at hg
  have hden : 0 < (1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) * (1 - ρ₂₃ ^ 2) := mul_pos (mul_pos hd1 hd2) hd3
  have hgt : 1 < (1 + 2 * ρ₁₂ * ρ₁₃ * ρ₂₃ - ρ₁₂ ^ 2 - ρ₁₃ ^ 2 - ρ₂₃ ^ 2) /
      ((1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) * (1 - ρ₂₃ ^ 2)) := by rw [one_lt_div hden]; linarith
  linarith [Real.logb_pos (by norm_num : (1 : ℝ) < 2) hgt]

private lemma gaussianOInfoCorr_neg_of_zeroOInfo_neg {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (hgstar : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃)
    (hd1 : 0 < 1 - ρ₁₂ ^ 2) (hd2 : 0 < 1 - ρ₁₃ ^ 2) (hd3 : 0 < 1 - ρ₂₃ ^ 2)
    (hg : zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ < 0) :
    gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ < 0 := by
  rw [gaussianOInfoCorr_def]; rw [corrPosDefFunctional_apply] at hgstar
  rw [zeroOInfoFunctional_apply] at hg
  have hden : 0 < (1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) * (1 - ρ₂₃ ^ 2) := mul_pos (mul_pos hd1 hd2) hd3
  have hpos : 0 < (1 + 2 * ρ₁₂ * ρ₁₃ * ρ₂₃ - ρ₁₂ ^ 2 - ρ₁₃ ^ 2 - ρ₂₃ ^ 2) /
      ((1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) * (1 - ρ₂₃ ^ 2)) := div_pos hgstar hden
  have hlt : (1 + 2 * ρ₁₂ * ρ₁₃ * ρ₂₃ - ρ₁₂ ^ 2 - ρ₁₃ ^ 2 - ρ₂₃ ^ 2) /
      ((1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) * (1 - ρ₂₃ ^ 2)) < 1 := by rw [div_lt_one hden]; linarith
  linarith [Real.logb_neg (by norm_num : (1 : ℝ) < 2) hpos hlt]

/-! ### Static Covariance, Correlation Coefficients, and Closed-Form O-Information -/

/-- Closed-form covariance matrix `C_{kl}(t) = (δ_{kl} θ_k θ_l + φ_k φ_l)(t - t₀)` under constant
coupling `f_k(t) = φ_k` to the shared environment (`SM` Eq. (C1)). -/
theorem static_gaussianCov_apply (θ φ : Fin 3 → ℝ) (t₀ t : ℝ) (k l : Fin 3) :
    gaussianCov θ (fun k _ ↦ φ k) t₀ t k l =
      (if k = l then θ k * θ l else 0) * (t - t₀) + φ k * φ l * (t - t₀) := by
  rw [gaussianCov_apply, intervalIntegral.integral_const, smul_eq_mul]
  split_ifs <;> ring

/-- Pairwise correlation coefficient `ρ_{kl} = a_k a_l / (√(1 + a_k²) √(1 + a_l²))` for `k ≠ l`
with dimensionless ratios `a_k = φ_k / θ_k` under constant coupling (`SM` Eq. (C2)). -/
theorem static_corrCoeff_eq {θ : Fin 3 → ℝ} (φ : Fin 3 → ℝ) {t₀ t : ℝ}
    (hθ : ∀ k : Fin 3, 0 < θ k) (ht : t₀ < t) {k l : Fin 3} (hkl : k ≠ l) :
    let a : Fin 3 → ℝ := fun i ↦ φ i / θ i
    corrCoeff (gaussianCov θ (fun i _ ↦ φ i) t₀ t) k l =
      (a k * a l) / (Real.sqrt (1 + a k ^ 2) * Real.sqrt (1 + a l ^ 2)) := by
  intro a
  have hdt : 0 < t - t₀ := sub_pos.mpr ht
  have ha_diag : ∀ i : Fin 3,
      gaussianCov θ (fun j _ ↦ φ j) t₀ t i i = θ i ^ 2 * (1 + a i ^ 2) * (t - t₀) := fun i ↦ by
    have hθi : θ i ≠ 0 := (hθ i).ne'
    rw [static_gaussianCov_apply]; simp only [↓reduceIte]; dsimp only [a]; field_simp [hθi]
  rw [corrCoeff_apply, static_gaussianCov_apply, ite_eq_right_iff.mpr (fun h ↦ (hkl h).elim),
    ha_diag k, ha_diag l, zero_mul, zero_add]
  have h1k : 0 < 1 + (φ k / θ k) ^ 2 := by positivity
  have h1l : 0 < 1 + (φ l / θ l) ^ 2 := by positivity
  have hprod : (θ k ^ 2 * (1 + a k ^ 2) * (t - t₀)) * (θ l ^ 2 * (1 + a l ^ 2) * (t - t₀)) =
      (θ k * θ l * (t - t₀)) ^ 2 * ((1 + a k ^ 2) * (1 + a l ^ 2)) := by ring
  have hnn : 0 ≤ θ k * θ l * (t - t₀) := mul_nonneg (mul_nonneg (hθ k).le (hθ l).le) hdt.le
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn, Real.sqrt_mul h1k.le]
  dsimp only [a]
  have hden : Real.sqrt (1 + (φ k / θ k) ^ 2) * Real.sqrt (1 + (φ l / θ l) ^ 2) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr h1k) (Real.sqrt_pos.mpr h1l)).ne'
  field_simp [(hθ k).ne', (hθ l).ne', hdt.ne', hden]

/-- Closed-form constant O-information of a non-interacting Gaussian system under constant
environmental coupling `f_k(t) = φ_k` (`SM` Eq. (C3)). -/
theorem static_gaussianOInfo_eq {θ : Fin 3 → ℝ} (φ : Fin 3 → ℝ) {t₀ t : ℝ}
    (hθ : ∀ k : Fin 3, 0 < θ k) (ht : t₀ < t) :
    let C := gaussianCov θ (fun i _ ↦ φ i) t₀ t
    let a : Fin 3 → ℝ := fun i ↦ φ i / θ i
    gaussianOInfoCorr (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) =
      (1 / 2 : ℝ) * Real.logb 2
        (((1 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (1 + a 0 ^ 2) * (1 + a 1 ^ 2) * (1 + a 2 ^ 2)) /
          ((1 + a 0 ^ 2 + a 1 ^ 2) * (1 + a 0 ^ 2 + a 2 ^ 2) * (1 + a 1 ^ 2 + a 2 ^ 2))) := by
  intro C a
  have h01 := static_corrCoeff_eq φ hθ ht (by decide : (0 : Fin 3) ≠ 1)
  have h02 := static_corrCoeff_eq φ hθ ht (by decide : (0 : Fin 3) ≠ 2)
  have h12 := static_corrCoeff_eq φ hθ ht (by decide : (1 : Fin 3) ≠ 2)
  have hsq_a : ∀ i : Fin 3, Real.sqrt (1 + a i ^ 2) ^ 2 = 1 + a i ^ 2 :=
    fun i ↦ Real.sq_sqrt (by positivity)
  have h01_sq : corrCoeff C 0 1 ^ 2 = a 0 ^ 2 * a 1 ^ 2 / ((1 + a 0 ^ 2) * (1 + a 1 ^ 2)) := by
    dsimp only [C]; rw [h01, div_pow, mul_pow, mul_pow, hsq_a 0, hsq_a 1]
  have h02_sq : corrCoeff C 0 2 ^ 2 = a 0 ^ 2 * a 2 ^ 2 / ((1 + a 0 ^ 2) * (1 + a 2 ^ 2)) := by
    dsimp only [C]; rw [h02, div_pow, mul_pow, mul_pow, hsq_a 0, hsq_a 2]
  have h12_sq : corrCoeff C 1 2 ^ 2 = a 1 ^ 2 * a 2 ^ 2 / ((1 + a 1 ^ 2) * (1 + a 2 ^ 2)) := by
    dsimp only [C]; rw [h12, div_pow, mul_pow, mul_pow, hsq_a 1, hsq_a 2]
  have h1_sub : ∀ i j : Fin 3, i ≠ j →
      1 - corrCoeff C i j ^ 2 = (1 + a i ^ 2 + a j ^ 2) / ((1 + a i ^ 2) * (1 + a j ^ 2)) := by
    intro i j hij
    have hρ := static_corrCoeff_eq φ hθ ht hij
    dsimp only [C]
    rw [hρ, div_pow, mul_pow, mul_pow, hsq_a i, hsq_a j]
    have hui : 1 + a i ^ 2 ≠ 0 := by positivity
    have huj : 1 + a j ^ 2 ≠ 0 := by positivity
    field_simp [hui, huj]; ring
  have htrip : corrCoeff C 0 1 * corrCoeff C 0 2 * corrCoeff C 1 2 =
      a 0 ^ 2 * a 1 ^ 2 * a 2 ^ 2 / ((1 + a 0 ^ 2) * (1 + a 1 ^ 2) * (1 + a 2 ^ 2)) := by
    dsimp only [C]; rw [h01, h02, h12, div_mul_div_comm, div_mul_div_comm]
    have hden : (Real.sqrt (1 + a 0 ^ 2) * Real.sqrt (1 + a 1 ^ 2)) *
        (Real.sqrt (1 + a 0 ^ 2) * Real.sqrt (1 + a 2 ^ 2)) *
        (Real.sqrt (1 + a 1 ^ 2) * Real.sqrt (1 + a 2 ^ 2)) =
        Real.sqrt (1 + a 0 ^ 2) ^ 2 * Real.sqrt (1 + a 1 ^ 2) ^ 2 *
          Real.sqrt (1 + a 2 ^ 2) ^ 2 := by ring
    rw [hden, hsq_a 0, hsq_a 1, hsq_a 2]; ring
  rw [gaussianOInfoCorr_def, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ), htrip,
    h1_sub 0 1 (by decide), h1_sub 0 2 (by decide), h1_sub 1 2 (by decide),
    h01_sq, h02_sq, h12_sq]
  apply congrArg fun x ↦ (1 / 2 : ℝ) * Real.logb 2 x
  have hu0 : 1 + a 0 ^ 2 ≠ 0 := by positivity
  have hu1 : 1 + a 1 ^ 2 ≠ 0 := by positivity
  have hu2 : 1 + a 2 ^ 2 ≠ 0 := by positivity
  have hd01 : 1 + a 0 ^ 2 + a 1 ^ 2 ≠ 0 := by positivity
  have hd02 : 1 + a 0 ^ 2 + a 2 ^ 2 ≠ 0 := by positivity
  have hd12 : 1 + a 1 ^ 2 + a 2 ^ 2 ≠ 0 := by positivity
  field_simp [hu0, hu1, hu2, hd01, hd02, hd12]; ring

/-! ### Theorem C.1: No-Go Theorem for Synergy under Static Shared Environments -/

/-- Exact polynomial difference between numerator and denominator of the static O-information
argument (`SM` Eq. (C4)). -/
theorem static_oInfo_poly_identity (a₀ a₁ a₂ : ℝ) :
    (1 + a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) * (1 + a₀ ^ 2) * (1 + a₁ ^ 2) * (1 + a₂ ^ 2) -
      (1 + a₀ ^ 2 + a₁ ^ 2) * (1 + a₀ ^ 2 + a₂ ^ 2) * (1 + a₁ ^ 2 + a₂ ^ 2) =
    a₀ ^ 2 * a₁ ^ 2 * a₂ ^ 2 * (2 + a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) := by
  ring

/-- The argument of `log₂` in the static O-information formula is at least `1` (`SM` Eq. (C5)). -/
theorem static_oInfo_quotient_ge_one (a₀ a₁ a₂ : ℝ) :
    1 ≤ ((1 + a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) * (1 + a₀ ^ 2) * (1 + a₁ ^ 2) * (1 + a₂ ^ 2)) /
      ((1 + a₀ ^ 2 + a₁ ^ 2) * (1 + a₀ ^ 2 + a₂ ^ 2) * (1 + a₁ ^ 2 + a₂ ^ 2)) := by
  have hden : 0 < (1 + a₀ ^ 2 + a₁ ^ 2) * (1 + a₀ ^ 2 + a₂ ^ 2) * (1 + a₁ ^ 2 + a₂ ^ 2) := by
    positivity
  rw [one_le_div hden]
  have hid := static_oInfo_poly_identity a₀ a₁ a₂
  have hnonneg : 0 ≤ a₀ ^ 2 * a₁ ^ 2 * a₂ ^ 2 * (2 + a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) := by positivity
  linarith

/-- **Theorem C.1 (No-go theorem for synergy under static shared environments)** (`main.tex`
pp. 3–4, `SM` Theorem C.1): for a non-interacting 3-variable system (`m(z) = 0`) with strictly
positive local noise strengths `θ_k > 0` and time-independent shared-environment couplings
`f_k(t) = φ_k`:
(a) `0 ≤ Ω` (synergy `Ω < 0` cannot occur),
(b) `Ω = 0 ↔ φ 0 = 0 ∨ φ 1 = 0 ∨ φ 2 = 0`, and
(c) `0 < Ω ↔ φ 0 ≠ 0 ∧ φ 1 ≠ 0 ∧ φ 2 ≠ 0`. -/
theorem theorem_C1_no_go_synergy {θ : Fin 3 → ℝ} (φ : Fin 3 → ℝ) {t₀ t : ℝ}
    (hθ : ∀ k : Fin 3, 0 < θ k) (ht : t₀ < t) :
    let C := gaussianCov θ (fun k _ ↦ φ k) t₀ t
    let Ω := gaussianOInfoCorr (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2)
    (0 ≤ Ω) ∧ (Ω = 0 ↔ φ 0 = 0 ∨ φ 1 = 0 ∨ φ 2 = 0) ∧
      (0 < Ω ↔ φ 0 ≠ 0 ∧ φ 1 ≠ 0 ∧ φ 2 ≠ 0) := by
  intro C Ω
  set a₀ := φ 0 / θ 0; set a₁ := φ 1 / θ 1; set a₂ := φ 2 / θ 2
  set Q := ((1 + a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) * (1 + a₀ ^ 2) * (1 + a₁ ^ 2) * (1 + a₂ ^ 2)) /
    ((1 + a₀ ^ 2 + a₁ ^ 2) * (1 + a₀ ^ 2 + a₂ ^ 2) * (1 + a₁ ^ 2 + a₂ ^ 2))
  have hΩ_eq : Ω = (1 / 2 : ℝ) * Real.logb 2 Q := static_gaussianOInfo_eq φ hθ ht
  have hQ_ge : 1 ≤ Q := static_oInfo_quotient_ge_one a₀ a₁ a₂
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ_ge
  have hnonneg : 0 ≤ Ω := by
    rw [hΩ_eq]; linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hQ_ge]
  have hzero_iff : Ω = 0 ↔ φ 0 = 0 ∨ φ 1 = 0 ∨ φ 2 = 0 := by
    rw [hΩ_eq, mul_eq_zero, Real.logb_eq_zero]
    have h2 : (1 / 2 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 1 ∧ (2 : ℝ) ≠ -1 := by norm_num
    have hQ_ne0 : Q ≠ 0 := hQ_pos.ne'
    have hQ_ne_neg1 : Q ≠ -1 := by linarith
    simp only [h2, hQ_ne0, hQ_ne_neg1, false_or, or_false]
    have hden : (1 + a₀ ^ 2 + a₁ ^ 2) * (1 + a₀ ^ 2 + a₂ ^ 2) * (1 + a₁ ^ 2 + a₂ ^ 2) ≠ 0 := by
      positivity
    rw [div_eq_one_iff_eq hden, ← sub_eq_zero, static_oInfo_poly_identity]
    have hsum_pos : 2 + a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 ≠ 0 := by positivity
    simp only [mul_eq_zero, hsum_pos, or_false, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff]
    rw [div_eq_zero_iff.trans (or_iff_left (hθ 0).ne'),
      div_eq_zero_iff.trans (or_iff_left (hθ 1).ne'),
      div_eq_zero_iff.trans (or_iff_left (hθ 2).ne'), or_assoc]
  have hpos_iff : 0 < Ω ↔ φ 0 ≠ 0 ∧ φ 1 ≠ 0 ∧ φ 2 ≠ 0 := by
    rw [lt_iff_le_and_ne, and_iff_right hnonneg, ne_comm, ne_eq, hzero_iff]; push Not; rfl
  exact ⟨hnonneg, hzero_iff, hpos_iff⟩

/-! ### Boundary Cases with Vanishing Local Noise -/

/-- Boundary case with one local noise parameter turned off (`θ 0 = 0`, `θ 1 > 0`, `θ 2 > 0`,
`φ 0 ≠ 0`): correlations factor as `ρ₁₂ = ρ₀₁ ρ₀₂` (`SM` Eq. (C6)) and
`Ω = -(1 / 2) log₂(1 - ρ₁₂²) ≥ 0` (`SM` Eq. (C7), `main.tex` p. 4). -/
theorem single_theta_zero_corr_and_oInfo {θ : Fin 3 → ℝ} (φ : Fin 3 → ℝ) {t₀ t : ℝ}
    (hθ0 : θ 0 = 0) (hθ1 : 0 < θ 1) (hθ2 : 0 < θ 2) (hφ0 : φ 0 ≠ 0) (ht : t₀ < t) :
    let C := gaussianCov θ (fun k _ ↦ φ k) t₀ t
    corrCoeff C 1 2 = corrCoeff C 0 1 * corrCoeff C 0 2 ∧
      gaussianOInfoCorr (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) =
        -(1 / 2 : ℝ) * Real.logb 2 (1 - corrCoeff C 1 2 ^ 2) ∧
      0 ≤ gaussianOInfoCorr (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) := by
  intro C
  have hdt : 0 < t - t₀ := sub_pos.mpr ht
  have hC00 : C 0 0 = φ 0 ^ 2 * (t - t₀) := by
    dsimp only [C]; rw [static_gaussianCov_apply]; simp only [↓reduceIte, hθ0]; ring
  have hC11 : C 1 1 = (θ 1 ^ 2 + φ 1 ^ 2) * (t - t₀) := by
    dsimp only [C]; rw [static_gaussianCov_apply]; simp only [↓reduceIte]; ring
  have hC22 : C 2 2 = (θ 2 ^ 2 + φ 2 ^ 2) * (t - t₀) := by
    dsimp only [C]; rw [static_gaussianCov_apply]; simp only [↓reduceIte]; ring
  have hC01 : C 0 1 = φ 0 * φ 1 * (t - t₀) := by
    dsimp only [C]; rw [static_gaussianCov_apply]; simp only [zero_ne_one, ↓reduceIte]; ring
  have hC02 : C 0 2 = φ 0 * φ 2 * (t - t₀) := by
    dsimp only [C]; rw [static_gaussianCov_apply]; simp only [Fin.reduceEq, ↓reduceIte]; ring
  have hC12 : C 1 2 = φ 1 * φ 2 * (t - t₀) := by
    dsimp only [C]; rw [static_gaussianCov_apply]; simp only [Fin.reduceEq, ↓reduceIte]; ring
  have hs0 : Real.sqrt (C 0 0) = |φ 0| * Real.sqrt (t - t₀) := by
    rw [hC00, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hs1 : Real.sqrt (C 1 1) = Real.sqrt (θ 1 ^ 2 + φ 1 ^ 2) * Real.sqrt (t - t₀) := by
    rw [hC11, Real.sqrt_mul (by positivity)]
  have hs2 : Real.sqrt (C 2 2) = Real.sqrt (θ 2 ^ 2 + φ 2 ^ 2) * Real.sqrt (t - t₀) := by
    rw [hC22, Real.sqrt_mul (by positivity)]
  have h00_pos : 0 < C 0 0 := by rw [hC00]; positivity
  have h11_pos : 0 < C 1 1 := by rw [hC11]; positivity
  have h22_pos : 0 < C 2 2 := by rw [hC22]; positivity
  have habs : |φ 0| ≠ 0 := abs_ne_zero.mpr hφ0
  have hsqt : Real.sqrt (t - t₀) ≠ 0 := (Real.sqrt_pos.mpr hdt).ne'
  have hsq1 : Real.sqrt (θ 1 ^ 2 + φ 1 ^ 2) ≠ 0 := by positivity
  have hsq2 : Real.sqrt (θ 2 ^ 2 + φ 2 ^ 2) ≠ 0 := by positivity
  have hρ01 : corrCoeff C 0 1 = (φ 0 / |φ 0|) * (φ 1 / Real.sqrt (θ 1 ^ 2 + φ 1 ^ 2)) := by
    rw [corrCoeff_apply, Real.sqrt_mul h00_pos.le, hs0, hs1, hC01]
    field_simp [habs, hsqt, hsq1]; rw [Real.sq_sqrt hdt.le]
  have hρ02 : corrCoeff C 0 2 = (φ 0 / |φ 0|) * (φ 2 / Real.sqrt (θ 2 ^ 2 + φ 2 ^ 2)) := by
    rw [corrCoeff_apply, Real.sqrt_mul h00_pos.le, hs0, hs2, hC02]
    field_simp [habs, hsqt, hsq2]; rw [Real.sq_sqrt hdt.le]
  have hρ12 : corrCoeff C 1 2 =
      (φ 1 / Real.sqrt (θ 1 ^ 2 + φ 1 ^ 2)) * (φ 2 / Real.sqrt (θ 2 ^ 2 + φ 2 ^ 2)) := by
    rw [corrCoeff_apply, Real.sqrt_mul h11_pos.le, hs1, hs2, hC12]
    field_simp [hsqt, hsq1, hsq2]; rw [Real.sq_sqrt hdt.le]
  have hsign : (φ 0 / |φ 0|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hφ0)]
  have hfactor : corrCoeff C 1 2 = corrCoeff C 0 1 * corrCoeff C 0 2 := by
    rw [hρ01, hρ02, hρ12]; calc
      _ = (φ 0 / |φ 0|) ^ 2 * ((φ 1 / Real.sqrt (θ 1 ^ 2 + φ 1 ^ 2)) *
            (φ 2 / Real.sqrt (θ 2 ^ 2 + φ 2 ^ 2))) := by rw [hsign, one_mul]
      _ = _ := by ring
  have hρ01_sq : corrCoeff C 0 1 ^ 2 = φ 1 ^ 2 / (θ 1 ^ 2 + φ 1 ^ 2) := by
    rw [hρ01, mul_pow, hsign, one_mul, div_pow, Real.sq_sqrt (by positivity)]
  have hρ02_sq : corrCoeff C 0 2 ^ 2 = φ 2 ^ 2 / (θ 2 ^ 2 + φ 2 ^ 2) := by
    rw [hρ02, mul_pow, hsign, one_mul, div_pow, Real.sq_sqrt (by positivity)]
  have h1_sub_01 : 0 < 1 - corrCoeff C 0 1 ^ 2 := by
    rw [hρ01_sq, sub_pos, div_lt_one (by positivity)]; linarith [sq_pos_of_pos hθ1]
  have h1_sub_02 : 0 < 1 - corrCoeff C 0 2 ^ 2 := by
    rw [hρ02_sq, sub_pos, div_lt_one (by positivity)]; linarith [sq_pos_of_pos hθ2]
  have h1_sub_12_pos : 0 < 1 - corrCoeff C 1 2 ^ 2 := by
    rw [hfactor, mul_pow]; nlinarith [sq_nonneg (corrCoeff C 0 1), sq_nonneg (corrCoeff C 0 2)]
  have hΩ_eq : gaussianOInfoCorr (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) =
      -(1 / 2 : ℝ) * Real.logb 2 (1 - corrCoeff C 1 2 ^ 2) := by
    rw [gaussianOInfoCorr_def, hfactor]
    have hnum : 1 + 2 * corrCoeff C 0 1 * corrCoeff C 0 2 * (corrCoeff C 0 1 * corrCoeff C 0 2) -
          corrCoeff C 0 1 ^ 2 - corrCoeff C 0 2 ^ 2 - (corrCoeff C 0 1 * corrCoeff C 0 2) ^ 2 =
        (1 - corrCoeff C 0 1 ^ 2) * (1 - corrCoeff C 0 2 ^ 2) := by ring
    have hd12 : 1 - (corrCoeff C 0 1 * corrCoeff C 0 2) ^ 2 ≠ 0 := by
      rw [← hfactor]; exact h1_sub_12_pos.ne'
    have hfrac : ((1 - corrCoeff C 0 1 ^ 2) * (1 - corrCoeff C 0 2 ^ 2)) /
          ((1 - corrCoeff C 0 1 ^ 2) * (1 - corrCoeff C 0 2 ^ 2) *
            (1 - (corrCoeff C 0 1 * corrCoeff C 0 2) ^ 2)) =
        (1 - (corrCoeff C 0 1 * corrCoeff C 0 2) ^ 2)⁻¹ := by
      field_simp [h1_sub_01.ne', h1_sub_02.ne', hd12]
    rw [hnum, hfrac, Real.logb_inv]; ring
  have hΩ_nonneg : 0 ≤ gaussianOInfoCorr (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) := by
    rw [hΩ_eq]
    linarith [Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) h1_sub_12_pos.le
      (by linarith [sq_nonneg (corrCoeff C 1 2)])]
  exact ⟨hfactor, hΩ_eq, hΩ_nonneg⟩

/-- Quantitative benchmark from `main.tex` p. 4 & Fig. 2(c): for `θ = ![0, 0.25, 0.15]` and
`φ = ![0.2, 0.2, 0.2]` (`t₀ < t`), `Ω = -(1 / 2) log₂(769 / 1025) ≈ 0.20728 ∈ (0.206, 0.208)`. -/
theorem fig2c_static_oInfo_benchmark {t₀ t : ℝ} (ht : t₀ < t) :
    let θ : Fin 3 → ℝ := ![0, 0.25, 0.15]
    let φ : Fin 3 → ℝ := ![0.2, 0.2, 0.2]
    let C := gaussianCov θ (fun k _ ↦ φ k) t₀ t
    let Ω := gaussianOInfoCorr (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2)
    (0.206 : ℝ) < Ω ∧ Ω < 0.208 := by
  intro θ φ C Ω
  have hdt : 0 < t - t₀ := sub_pos.mpr ht
  have hΩ_eq : Ω = -(1 / 2 : ℝ) * Real.logb 2 (1 - corrCoeff C 1 2 ^ 2) :=
    (single_theta_zero_corr_and_oInfo φ rfl (by norm_num [θ]) (by norm_num [θ])
      (by norm_num [φ]) ht).2.1
  have hC11 : C 1 1 = (41 / 400 : ℝ) * (t - t₀) := by
    dsimp only [C]; rw [static_gaussianCov_apply]; simp only [↓reduceIte]
    change ((0.25 : ℝ) * 0.25) * (t - t₀) + 0.2 * 0.2 * (t - t₀) = _; ring
  have hC22 : C 2 2 = (1 / 16 : ℝ) * (t - t₀) := by
    dsimp only [C]; rw [static_gaussianCov_apply]; simp only [↓reduceIte]
    change ((0.15 : ℝ) * 0.15) * (t - t₀) + 0.2 * 0.2 * (t - t₀) = _; ring
  have hC12 : C 1 2 = (1 / 25 : ℝ) * (t - t₀) := by
    dsimp only [C]; rw [static_gaussianCov_apply]; simp only [Fin.reduceEq, ↓reduceIte]
    change 0 * (t - t₀) + 0.2 * 0.2 * (t - t₀) = _; ring
  have hρ12_sq : corrCoeff C 1 2 ^ 2 = 256 / 1025 := by
    rw [corrCoeff_sq_eq (by rw [hC11]; positivity) (by rw [hC22]; positivity), hC11, hC22, hC12]
    field_simp [hdt.ne']; norm_num
  have hΩ_val : Ω = Real.log (1025 / 769) / (2 * Real.log 2) := by
    rw [hΩ_eq, hρ12_sq, Real.logb, show (1 - (256 / 1025 : ℝ)) = (1025 / 769 : ℝ)⁻¹ by norm_num,
      Real.log_inv]; ring
  rw [hΩ_val]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    have hlog := Real.log_lt_log (by positivity)
      (by norm_num : (2 : ℝ) ^ (103 : ℕ) < (1025 / 769 : ℝ) ^ (250 : ℕ))
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  · rw [div_lt_iff₀ (by positivity)]
    have hlog := Real.log_lt_log (by positivity)
      (by norm_num : (1025 / 769 : ℝ) ^ (125 : ℕ) < (2 : ℝ) ^ (52 : ℕ))
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Degeneracy when at least two local noise coefficients `θ_k` vanish (`main.tex` p. 4, `SM`
Appendix C p. 5): `det(C) = 0`, `¬ C.PosDef`, and whenever `C₀₀, C₁₁, C₂₂ > 0`,
`g*(ρ₀₁, ρ₀₂, ρ₁₂) ≤ 0`. -/
theorem two_theta_zero_degenerate {θ : Fin 3 → ℝ} (φ : Fin 3 → ℝ) (t₀ t : ℝ)
    (hθ : (θ 0 = 0 ∧ θ 1 = 0) ∨ (θ 0 = 0 ∧ θ 2 = 0) ∨ (θ 1 = 0 ∧ θ 2 = 0)) :
    let C := gaussianCov θ (fun k _ ↦ φ k) t₀ t
    C.det = 0 ∧ ¬ C.PosDef ∧
      (0 < C 0 0 → 0 < C 1 1 → 0 < C 2 2 →
        corrPosDefFunctional (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) ≤ 0) := by
  intro C
  have hsymm : ∀ i j : Fin 3, C i j = C j i := fun i j ↦ by
    dsimp only [C]; rw [static_gaussianCov_apply, static_gaussianCov_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hij h.symm).elim)]; ring
  have hdet : C.det = 0 := by
    dsimp only [C]; rw [Matrix.det_fin_three]
    simp only [static_gaussianCov_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
      Fin.reduceEq, zero_mul, zero_add]
    rcases hθ with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · simp [h0, h1]; ring
    · simp [h0, h2]; ring
    · simp [h1, h2]; ring
  refine ⟨hdet, fun hpd ↦ by linarith [hpd.det_pos], fun h00 h11 h22 ↦ ?_⟩
  rw [corrPosDefFunctional_eq_det_div (hsymm 1 0) (hsymm 2 0) (hsymm 2 1) h00 h11 h22, hdet,
    zero_div]

/-! ### Dynamic Redundancy-to-Synergy Transition -/

private lemma integral_t_mul_exp {b c : ℝ} (hc : c ≠ 0) :
    ∫ x in (0 : ℝ)..b, x * Real.exp (c * x) = ((c * b - 1) * Real.exp (c * b) + 1) / c ^ 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun u ↦ ((c * u - 1) * Real.exp (c * u)) / c ^ 2) (x * Real.exp (c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u ↦ c * u - 1) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).sub_const 1
    have h2 : HasDerivAt (fun u ↦ Real.exp (c * u)) (Real.exp (c * x) * c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).exp
    convert (h1.mul h2).div_const (c ^ 2) using 1; field_simp [hc]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((continuous_id.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 b)]
  simp only [mul_zero, zero_sub, Real.exp_zero, mul_one]; ring

private lemma integral_t_sq_mul_exp {b c : ℝ} (hc : c ≠ 0) :
    ∫ x in (0 : ℝ)..b, x ^ 2 * Real.exp (c * x) =
      ((c ^ 2 * b ^ 2 - 2 * c * b + 2) * Real.exp (c * b) - 2) / c ^ 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) b, HasDerivAt
      (fun u ↦ ((c ^ 2 * u ^ 2 - 2 * c * u + 2) * Real.exp (c * u)) / c ^ 3)
      (x ^ 2 * Real.exp (c * x)) x := by
    intro x _
    have hp : HasDerivAt (fun u ↦ c ^ 2 * u ^ 2 - 2 * c * u + 2) (c ^ 2 * (2 * x) - 2 * c) x := by
      have hp1 : HasDerivAt (fun u ↦ c ^ 2 * u ^ 2) (c ^ 2 * (2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul (c ^ 2))
      have hp2 : HasDerivAt (fun u ↦ 2 * c * u) (2 * c) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * c)
      convert (hp1.sub hp2).add_const 2 using 1
    have hexp : HasDerivAt (fun u ↦ Real.exp (c * u)) (Real.exp (c * x) * c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).exp
    convert (hp.mul hexp).div_const (c ^ 3) using 1; field_simp [hc]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (((continuous_pow 2).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 b)]
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_add,
    Real.exp_zero, mul_one]; ring

private lemma dyn_integral_entries (t : ℝ) :
    let θ : Fin 3 → ℝ := ![0, 0.1, 0.1]
    let φ : Fin 3 → ℝ := ![0.1, 0.1, 0.1]
    let α : Fin 3 → ℝ := ![0, 0, 1]
    let β : Fin 3 → ℝ := ![0, 1, 0.1]
    let f : Fin 3 → ℝ → ℝ := fun k s ↦ expPowerCoupling (φ k) (α k) (β k) s
    let C := gaussianCov θ f 0 t
    C 0 0 = t / 100 ∧ C 0 1 = (1 - Real.exp (-t)) / 100 ∧
    C 0 2 = 1 - (1 + t / 10) * Real.exp (-t / 10) ∧
    C 1 1 = t / 100 + (1 - Real.exp (-2 * t)) / 200 ∧
    C 1 2 = (1 - (1 + 11 * t / 10) * Real.exp (-11 * t / 10)) / 121 ∧
    C 2 2 = t / 100 + (5 / 2 : ℝ) * (1 - (1 + t / 5 + t ^ 2 / 50) * Real.exp (-t / 5)) := by
  intro θ φ α β f C
  have hθ0 : θ 0 = 0 := rfl; have hθ1 : θ 1 = 0.1 := rfl; have hθ2 : θ 2 = 0.1 := rfl
  have hf0 : ∀ s : ℝ, f 0 s = 1 / 10 := fun s ↦ by
    dsimp only [f]; rw [expPowerCoupling_apply]
    change (0.1 : ℝ) * s ^ (0 : ℝ) * Real.exp (-0 * s) = _; norm_num
  have hf1 : ∀ s : ℝ, f 1 s = (1 / 10 : ℝ) * Real.exp (-s) := fun s ↦ by
    dsimp only [f]; rw [expPowerCoupling_apply]
    change (0.1 : ℝ) * s ^ (0 : ℝ) * Real.exp (-1 * s) = _; norm_num
  have hf2 : ∀ s : ℝ, f 2 s = (1 / 10 : ℝ) * s * Real.exp (-s / 10) := fun s ↦ by
    dsimp only [f]; rw [expPowerCoupling_apply]
    change (0.1 : ℝ) * s ^ (1 : ℝ) * Real.exp (-0.1 * s) = _; rw [Real.rpow_one]; ring_nf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [C]; rw [gaussianCov_apply]; simp only [↓reduceIte, hθ0, hf0, zero_mul, sub_zero,
      zero_add, intervalIntegral.integral_const, smul_eq_mul]; ring
  · dsimp only [C]; rw [gaussianCov_apply]; simp only [zero_ne_one, ↓reduceIte, zero_add]
    rw [show (fun s ↦ f 0 s * f 1 s) = fun s ↦ (1 / 100 : ℝ) * Real.exp (-1 * s) by
        ext s; rw [hf0, hf1]; ring_nf,
      intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul (by norm_num : (-1 : ℝ) ≠ 0)]
    simp only [mul_zero, Real.exp_zero, neg_mul, one_mul]; ring
  · dsimp only [C]; rw [gaussianCov_apply]; simp only [Fin.reduceEq, ↓reduceIte, zero_add]
    rw [show (fun s ↦ f 0 s * f 2 s) = fun s ↦ (1 / 100 : ℝ) * (s * Real.exp ((-1 / 10) * s)) by
        ext s; rw [hf0, hf2]; ring_nf,
      intervalIntegral.integral_const_mul, integral_t_mul_exp (by norm_num : (-1 / 10 : ℝ) ≠ 0)]
    ring_nf
  · dsimp only [C]; rw [gaussianCov_apply]; simp only [↓reduceIte, hθ1]
    rw [show (fun s ↦ f 1 s * f 1 s) = fun s ↦ (1 / 100 : ℝ) * Real.exp (-2 * s) by
        ext s; rw [hf1]; calc
          _ = (1 / 100 : ℝ) * (Real.exp (-s) * Real.exp (-s)) := by ring
          _ = _ := by rw [← Real.exp_add]; ring_nf,
      intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul (by norm_num : (-2 : ℝ) ≠ 0)]
    simp only [sub_zero, mul_zero, Real.exp_zero]; ring
  · dsimp only [C]; rw [gaussianCov_apply]; simp only [Fin.reduceEq, ↓reduceIte, zero_add]
    rw [show (fun s ↦ f 1 s * f 2 s) = fun s ↦ (1 / 100 : ℝ) * (s * Real.exp ((-11 / 10) * s)) by
        ext s; rw [hf1, hf2]; calc
          _ = (1 / 100 : ℝ) * s * (Real.exp (-s) * Real.exp (-s / 10)) := by ring
          _ = _ := by rw [← Real.exp_add]; ring_nf,
      intervalIntegral.integral_const_mul, integral_t_mul_exp (by norm_num : (-11 / 10 : ℝ) ≠ 0)]
    ring_nf
  · dsimp only [C]; rw [gaussianCov_apply]; simp only [↓reduceIte, hθ2]
    rw [show (fun s ↦ f 2 s * f 2 s) = fun s ↦ (1 / 100 : ℝ) * (s ^ 2 * Real.exp ((-1 / 5) * s)) by
        ext s; rw [hf2]; calc
          _ = (1 / 100 : ℝ) * s ^ 2 * (Real.exp (-s / 10) * Real.exp (-s / 10)) := by ring
          _ = _ := by rw [← Real.exp_add]; ring_nf,
      intervalIntegral.integral_const_mul, integral_t_sq_mul_exp (by norm_num : (-1 / 5 : ℝ) ≠ 0)]
    simp only [sub_zero]; ring_nf

private lemma psd3_det_nonneg {I00 I01 I02 I11 I12 I22 : ℝ} (h00 : 0 < I00)
    (hquad : ∀ v0 v1 v2 : ℝ, 0 ≤ v0 ^ 2 * I00 + v1 ^ 2 * I11 + v2 ^ 2 * I22 +
      2 * v0 * v1 * I01 + 2 * v0 * v2 * I02 + 2 * v1 * v2 * I12) :
    0 ≤ I00 * I11 - I01 ^ 2 ∧ 0 ≤ I00 * I22 - I02 ^ 2 ∧ 0 ≤ I11 * I22 - I12 ^ 2 ∧
      0 ≤ I00 * I11 * I22 + 2 * I01 * I02 * I12 - I00 * I12 ^ 2 -
        I11 * I02 ^ 2 - I22 * I01 ^ 2 := by
  have hm01 : 0 ≤ I00 * I11 - I01 ^ 2 := by
    have hq := hquad I01 (-I00) 0
    have hid : I01 ^ 2 * I00 + (-I00) ^ 2 * I11 + 0 ^ 2 * I22 + 2 * I01 * (-I00) * I01 +
        2 * I01 * 0 * I02 + 2 * (-I00) * 0 * I12 = I00 * (I00 * I11 - I01 ^ 2) := by ring
    rw [hid] at hq; exact nonneg_of_mul_nonneg_right hq h00
  have hm02 : 0 ≤ I00 * I22 - I02 ^ 2 := by
    have hq := hquad I02 0 (-I00)
    have hid : I02 ^ 2 * I00 + 0 ^ 2 * I11 + (-I00) ^ 2 * I22 + 2 * I02 * 0 * I01 +
        2 * I02 * (-I00) * I02 + 2 * 0 * (-I00) * I12 = I00 * (I00 * I22 - I02 ^ 2) := by ring
    rw [hid] at hq; exact nonneg_of_mul_nonneg_right hq h00
  have hm12 : 0 ≤ I11 * I22 - I12 ^ 2 := by
    rcases eq_or_lt_of_le (by simpa using hquad 0 1 0 : 0 ≤ I11) with h11_zero | h11_pos
    · have h12_zero : I12 = 0 := by
        by_contra h12_ne
        have hq' := hquad 0 (-I22 / (2 * I12) - I12) 1; rw [← h11_zero] at hq'
        have hid : 0 ^ 2 * I00 + (-I22 / (2 * I12) - I12) ^ 2 * 0 + 1 ^ 2 * I22 +
            2 * 0 * (-I22 / (2 * I12) - I12) * I01 + 2 * 0 * 1 * I02 +
            2 * (-I22 / (2 * I12) - I12) * 1 * I12 = -2 * I12 ^ 2 := by field_simp [h12_ne]; ring
        rw [hid] at hq'; nlinarith [sq_pos_of_ne_zero h12_ne]
      rw [← h11_zero, h12_zero]; norm_num
    · have hq := hquad 0 I12 (-I11)
      have hid : 0 ^ 2 * I00 + I12 ^ 2 * I11 + (-I11) ^ 2 * I22 + 2 * 0 * I12 * I01 +
          2 * 0 * (-I11) * I02 + 2 * I12 * (-I11) * I12 = I11 * (I11 * I22 - I12 ^ 2) := by ring
      rw [hid] at hq; exact nonneg_of_mul_nonneg_right hq h11_pos
  set detI := I00 * I11 * I22 + 2 * I01 * I02 * I12 - I00 * I12 ^ 2 - I11 * I02 ^ 2 - I22 * I01 ^ 2
  have hdet : 0 ≤ detI := by
    rcases eq_or_lt_of_le hm01 with hm01_zero | hm01_pos
    · set A := I00 * (I00 * I22 - I02 ^ 2); set B := I00 * (I00 * I12 - I01 * I02)
      have hA : 0 ≤ A := mul_nonneg h00.le hm02
      have hB : B = 0 := by
        by_contra hB_ne
        have hq := hquad (I01 - (B / (A + 1)) * I02) (-I00) ((B / (A + 1)) * I00)
        have hid : (I01 - (B / (A + 1)) * I02) ^ 2 * I00 + (-I00) ^ 2 * I11 +
            ((B / (A + 1)) * I00) ^ 2 * I22 + 2 * (I01 - (B / (A + 1)) * I02) * (-I00) * I01 +
            2 * (I01 - (B / (A + 1)) * I02) * ((B / (A + 1)) * I00) * I02 +
            2 * (-I00) * ((B / (A + 1)) * I00) * I12 =
            (I00 * I11 - I01 ^ 2) * I00 + (B / (A + 1)) ^ 2 * A - 2 * (B / (A + 1)) * B := by
          dsimp only [A, B]; ring
        rw [hid, ← hm01_zero] at hq
        have hA1 : A + 1 ≠ 0 := by linarith
        have hneg : (0 : ℝ) * I00 + (B / (A + 1)) ^ 2 * A - 2 * (B / (A + 1)) * B =
            -(B ^ 2 * (A + 2) / (A + 1) ^ 2) := by field_simp [hA1]; ring
        rw [hneg] at hq
        have hpos : 0 < B ^ 2 * (A + 2) / (A + 1) ^ 2 :=
          div_pos (mul_pos (sq_pos_of_ne_zero hB_ne) (by linarith)) (sq_pos_of_ne_zero hA1)
        linarith
      have h12_eq : I00 * I12 - I01 * I02 = 0 := (mul_eq_zero.mp hB).resolve_left h00.ne'
      have hschur : I00 * detI =
          (I00 * I11 - I01 ^ 2) * (I00 * I22 - I02 ^ 2) - (I00 * I12 - I01 * I02) ^ 2 := by
        dsimp only [detI]; ring
      rw [← hm01_zero, h12_eq] at hschur
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self,
        mul_eq_zero, h00.ne', false_or] at hschur
      rw [hschur]
    · have hq := hquad (I01 * I12 - I02 * I11) (I01 * I02 - I00 * I12) (I00 * I11 - I01 ^ 2)
      have hid : (I01 * I12 - I02 * I11) ^ 2 * I00 + (I01 * I02 - I00 * I12) ^ 2 * I11 +
          (I00 * I11 - I01 ^ 2) ^ 2 * I22 +
          2 * (I01 * I12 - I02 * I11) * (I01 * I02 - I00 * I12) * I01 +
          2 * (I01 * I12 - I02 * I11) * (I00 * I11 - I01 ^ 2) * I02 +
          2 * (I01 * I02 - I00 * I12) * (I00 * I11 - I01 ^ 2) * I12 =
          detI * (I00 * I11 - I01 ^ 2) := by dsimp only [detI]; ring
      rw [hid] at hq; exact nonneg_of_mul_nonneg_left hq hm01_pos
  exact ⟨hm01, hm02, hm12, hdet⟩

private lemma exp_neg_unit_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((∑ m ∈ Finset.range 6, x ^ m / m.factorial) + x ^ 6 * 7 / (Nat.factorial 6 * 6))⁻¹ ≤
      Real.exp (-x) ∧ Real.exp (-x) ≤ (∑ m ∈ Finset.range 6, x ^ m / m.factorial)⁻¹ := by
  have hlo : 0 < ∑ m ∈ Finset.range 6, x ^ m / m.factorial := by
    rw [Finset.sum_range_succ']; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith [Finset.sum_nonneg (s := Finset.range 5) (f := fun k ↦ x ^ (k + 1) / (k + 1).factorial)
      fun _ _ ↦ by positivity]
  have hle2 : Real.exp x ≤ (∑ m ∈ Finset.range 6, x ^ m / m.factorial) +
      x ^ 6 * 7 / (Nat.factorial 6 * 6) := by
    have hb := Real.exp_bound' hx0 hx1 (by decide : 0 < 6); norm_num at hb ⊢; linarith
  rw [Real.exp_neg]
  exact ⟨inv_anti₀ (Real.exp_pos x) hle2, inv_anti₀ hlo (Real.sum_le_exp_of_nonneg hx0 6)⟩

private lemma exp_neg_small_bounds :
    (0.9048374 : ℝ) ≤ Real.exp (-1 / 10) ∧ Real.exp (-1 / 10) ≤ 0.904838 ∧
    (0.8187307 : ℝ) ≤ Real.exp (-1 / 5) ∧ Real.exp (-1 / 5) ≤ 0.818731 ∧
    (0.367879 : ℝ) ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ 0.36788 ∧
    (0.332871 : ℝ) ≤ Real.exp (-11 / 10) ∧ Real.exp (-11 / 10) ≤ 0.332872 ∧
    (0.13533 : ℝ) ≤ Real.exp (-2) ∧ Real.exp (-2) ≤ 0.13534 := by
  have h1 := exp_neg_unit_bounds (x := 1 / 10) (by norm_num) (by norm_num)
  have h2 := exp_neg_unit_bounds (x := 1 / 5) (by norm_num) (by norm_num)
  have h4q := exp_neg_unit_bounds (x := 11 / 40) (by norm_num) (by norm_num)
  have h3_eq : Real.exp (-1) = Real.exp (-1 / 5) ^ 5 := by rw [← Real.exp_nat_mul]; ring_nf
  have h4_eq : Real.exp (-11 / 10) = Real.exp (-(11 / 40)) ^ 4 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h5_eq : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2 h4q
  norm_num at h1 h2 h4q
  rw [show -(1 / 10 : ℝ) = -1 / 10 by norm_num] at h1
  rw [show -(1 / 5 : ℝ) = -1 / 5 by norm_num] at h2
  have h3_lo : (0.367879 : ℝ) ≤ Real.exp (-1) := by
    rw [h3_eq]; exact (by norm_num : (0.367879 : ℝ) ≤ (67500000 / 82444687) ^ 5).trans
      (pow_le_pow_left₀ (by norm_num) h2.1 5)
  have h3_hi : Real.exp (-1) ≤ 0.36788 := by
    rw [h3_eq]; exact (pow_le_pow_left₀ (Real.exp_pos _).le h2.2 5).trans (by norm_num)
  have h4_lo : (0.332871 : ℝ) ≤ Real.exp (-11 / 10) := by
    rw [h4_eq]; exact (by norm_num : (0.332871 : ℝ) ≤ (17694720000000 / 23295643002367) ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) h4q.1 4)
  have h4_hi : Real.exp (-11 / 10) ≤ 0.332872 := by
    rw [h4_eq]; exact (pow_le_pow_left₀ (Real.exp_pos _).le h4q.2 4).trans (by norm_num)
  have h5_lo : (0.13533 : ℝ) ≤ Real.exp (-2) := by
    rw [h5_eq]; exact (by norm_num : (0.13533 : ℝ) ≤ (0.367879 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h3_lo 2)
  have h5_hi : Real.exp (-2) ≤ 0.13534 := by
    rw [h5_eq]; exact (pow_le_pow_left₀ (Real.exp_pos _).le h3_hi 2).trans (by norm_num)
  exact ⟨(by norm_num : (0.9048374 : ℝ) ≤ _).trans h1.1, h1.2.trans (by norm_num),
    (by norm_num : (0.8187307 : ℝ) ≤ _).trans h2.1, h2.2.trans (by norm_num),
    h3_lo, h3_hi, h4_lo, h4_hi, h5_lo, h5_hi⟩

private lemma exp_neg_large_bounds :
    (0 : ℝ) ≤ Real.exp (-10) ∧ Real.exp (-10) ≤ 1 / 833 ∧
    (0 : ℝ) ≤ Real.exp (-11) ∧ Real.exp (-11) ≤ 1 / 1342 ∧
    (0 : ℝ) ≤ Real.exp (-20) ∧ Real.exp (-20) ≤ 1 / 26666 := by
  have h10 := Real.sum_le_exp_of_nonneg (x := 10) (by norm_num) 6
  have h11 := Real.sum_le_exp_of_nonneg (x := 11) (by norm_num) 6
  have h20 := Real.sum_le_exp_of_nonneg (x := 20) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h10 h11 h20
  norm_num at h10 h11 h20; rw [Real.exp_neg, Real.exp_neg, Real.exp_neg]
  refine ⟨inv_nonneg.mpr (Real.exp_pos 10).le, inv_le_of_inv_le₀ (by norm_num) (by linarith),
    inv_nonneg.mpr (Real.exp_pos 11).le, inv_le_of_inv_le₀ (by norm_num) (by linarith),
    inv_nonneg.mpr (Real.exp_pos 20).le, inv_le_of_inv_le₀ (by norm_num) (by linarith)⟩

private lemma poly6_pos_at_one {x00 x01 x02 x11 x12 x22 : ℝ}
    (h00 : x00 = 1 / 100) (h01 : x01 = (1 - Real.exp (-1)) / 100)
    (h02 : x02 = 1 - (1 + 1 / 10) * Real.exp (-1 / 10))
    (h11 : x11 = 1 / 100 + (1 - Real.exp (-2)) / 200)
    (h12 : x12 = (1 - (1 + 11 / 10) * Real.exp (-11 / 10)) / 121)
    (h22 : x22 = 1 / 100 + (5 / 2 : ℝ) * (1 - (1 + 1 / 5 + 1 / 50) * Real.exp (-1 / 5))) :
    0 < 2 * x00 * x11 * x22 * x01 * x02 * x12 -
      x01 ^ 2 * x02 ^ 2 * x11 * x22 - x01 ^ 2 * x12 ^ 2 * x00 * x22 -
      x02 ^ 2 * x12 ^ 2 * x00 * x11 + x01 ^ 2 * x02 ^ 2 * x12 ^ 2 := by
  obtain ⟨he01_lo, he01_hi, he02_lo, he02_hi, he1_lo, he1_hi, he11_lo, he11_hi, he2_lo,
    he2_hi⟩ := exp_neg_small_bounds
  have h00_lo : (0.01 : ℝ) ≤ x00 := by linarith
  have h00_hi : x00 ≤ 0.01 := by linarith
  have h01_lo : (0.006321 : ℝ) ≤ x01 := by linarith
  have h01_hi : x01 ≤ 0.006322 := by linarith
  have h02_lo : (0.004678 : ℝ) ≤ x02 := by linarith
  have h02_hi : x02 ≤ 0.004679 := by linarith
  have h11_lo : (0.014323 : ℝ) ≤ x11 := by linarith
  have h11_hi : x11 ≤ 0.014324 := by linarith
  have h12_lo : (0.002487 : ℝ) ≤ x12 := by linarith
  have h12_hi : x12 ≤ 0.002488 := by linarith
  have h22_lo : (0.01287 : ℝ) ≤ x22 := by linarith
  have h22_hi : x22 ≤ 0.012872 := by linarith
  have hp01 : (0 : ℝ) ≤ x01 := by linarith
  have hp02 : (0 : ℝ) ≤ x02 := by linarith
  have hp12 : (0 : ℝ) ≤ x12 := by linarith
  have ht1 : (2 : ℝ) * 0.01 * 0.014323 * 0.01287 * 0.006321 * 0.004678 * 0.002487 ≤
      2 * x00 * x11 * x22 * x01 * x02 * x12 := by gcongr
  have ht2 : x01 ^ 2 * x02 ^ 2 * x11 * x22 ≤
      (0.006322 : ℝ) ^ 2 * 0.004679 ^ 2 * 0.014324 * 0.012872 := by gcongr
  have ht3 : x01 ^ 2 * x12 ^ 2 * x00 * x22 ≤
      (0.006322 : ℝ) ^ 2 * 0.002488 ^ 2 * 0.01 * 0.012872 := by gcongr
  have ht4 : x02 ^ 2 * x12 ^ 2 * x00 * x11 ≤
      (0.004679 : ℝ) ^ 2 * 0.002488 ^ 2 * 0.01 * 0.014324 := by gcongr
  have ht5 : (0 : ℝ) ≤ x01 ^ 2 * x02 ^ 2 * x12 ^ 2 := by positivity
  linarith

private lemma poly6_neg_at_ten {y00 y01 y02 y11 y12 y22 : ℝ}
    (h00 : y00 = 10 / 100) (h01 : y01 = (1 - Real.exp (-10)) / 100)
    (h02 : y02 = 1 - (1 + 10 / 10) * Real.exp (-1))
    (h11 : y11 = 10 / 100 + (1 - Real.exp (-20)) / 200)
    (h12 : y12 = (1 - (1 + 11) * Real.exp (-11)) / 121)
    (h22 : y22 = 10 / 100 + (5 / 2 : ℝ) * (1 - (1 + 2 + 2) * Real.exp (-2))) :
    2 * y00 * y11 * y22 * y01 * y02 * y12 -
      y01 ^ 2 * y02 ^ 2 * y11 * y22 - y01 ^ 2 * y12 ^ 2 * y00 * y22 -
      y02 ^ 2 * y12 ^ 2 * y00 * y11 + y01 ^ 2 * y02 ^ 2 * y12 ^ 2 < 0 := by
  obtain ⟨_, _, _, _, he1_lo, he1_hi, _, _, he2_lo, he2_hi⟩ := exp_neg_small_bounds
  obtain ⟨he10_lo, he10_hi, he11_lo, he11_hi, he20_lo, he20_hi⟩ := exp_neg_large_bounds
  have h00_hi : y00 ≤ 0.1 := by linarith
  have h01_lo : (0.00998 : ℝ) ≤ y01 := by linarith
  have h01_hi : y01 ≤ 0.01 := by linarith
  have h02_lo : (0.264 : ℝ) ≤ y02 := by linarith
  have h02_hi : y02 ≤ 0.265 := by linarith
  have h11_lo : (0.1049 : ℝ) ≤ y11 := by linarith
  have h11_hi : y11 ≤ 0.105 := by linarith
  have h12_hi : y12 ≤ 0.00827 := by linarith
  have h22_lo : (0.908 : ℝ) ≤ y22 := by linarith
  have h22_hi : y22 ≤ 0.909 := by linarith
  have hp01 : (0 : ℝ) ≤ y01 := by linarith
  have hp02 : (0 : ℝ) ≤ y02 := by linarith
  have hp12 : (0 : ℝ) ≤ y12 := by linarith
  have ht1 : 2 * y00 * y11 * y22 * y01 * y02 * y12 ≤
      2 * 0.1 * 0.105 * 0.909 * 0.01 * 0.265 * 0.00827 := by gcongr
  have ht2 : (0.00998 : ℝ) ^ 2 * 0.264 ^ 2 * 0.1049 * 0.908 ≤ y01 ^ 2 * y02 ^ 2 * y11 * y22 := by
    gcongr
  have ht3 : (0 : ℝ) ≤ y01 ^ 2 * y12 ^ 2 * y00 * y22 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)) (by linarith)
  have ht4 : (0 : ℝ) ≤ y02 ^ 2 * y12 ^ 2 * y00 * y11 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)) (by linarith)
  have ht5 : y01 ^ 2 * y02 ^ 2 * y12 ^ 2 ≤ (0.01 : ℝ) ^ 2 * 0.265 ^ 2 * 0.00827 ^ 2 := by
    gcongr
  linarith

/-- Dynamic redundancy-to-synergy transition for exponential-power environmental coupling
`f_k(t) = φ_k t^{α_k} exp(-β_k t)` with `θ = ![0, 0.1, 0.1]`, `φ = ![0.1, 0.1, 0.1]`,
`α = ![0, 0, 1]`, `β = ![0, 1, 0.1]`, `t₀ = 0` (`main.tex` pp. 4–5 & Fig. 3):
(a) `g*(ρ₀₁(t), ρ₀₂(t), ρ₁₂(t)) > 0` for all `t > 0`,
(b) `Ω(1) > 0` (redundancy at `t = 1`),
(c) `Ω(10) < 0` (synergy at `t = 10`), and
(d) `∃ t ∈ (1, 10), Ω(t) = 0` by the intermediate value theorem. -/
theorem dynamic_redundancy_to_synergy_transition :
    let θ : Fin 3 → ℝ := ![0, 0.1, 0.1]
    let φ : Fin 3 → ℝ := ![0.1, 0.1, 0.1]
    let α : Fin 3 → ℝ := ![0, 0, 1]
    let β : Fin 3 → ℝ := ![0, 1, 0.1]
    let f : Fin 3 → ℝ → ℝ := fun k t ↦ expPowerCoupling (φ k) (α k) (β k) t
    let C : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ gaussianCov θ f 0 t
    let Ω : ℝ → ℝ := fun t ↦
      gaussianOInfoCorr (corrCoeff (C t) 0 1) (corrCoeff (C t) 0 2) (corrCoeff (C t) 1 2)
    (∀ t : ℝ, 0 < t → 0 < corrPosDefFunctional
      (corrCoeff (C t) 0 1) (corrCoeff (C t) 0 2) (corrCoeff (C t) 1 2)) ∧
    0 < Ω 1 ∧ Ω 10 < 0 ∧ ∃ t ∈ Set.Ioo (1 : ℝ) 10, Ω t = 0 := by
  intro θ φ α β f C Ω
  have hθ0 : θ 0 = 0 := rfl; have hθ1 : θ 1 = 0.1 := rfl; have hθ2 : θ 2 = 0.1 := rfl
  have hsymm : ∀ (t : ℝ) (i j : Fin 3), C t i j = C t j i := fun t i j ↦ by
    dsimp only [C]; rw [gaussianCov_apply, gaussianCov_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hij h.symm).elim)]
      simp only [zero_add, mul_comm (f i _)]
  have hC00_eq : ∀ t : ℝ, C t 0 0 = ∫ s in (0 : ℝ)..t, f 0 s * f 0 s := fun t ↦ by
    dsimp only [C]; rw [gaussianCov_apply]; simp only [↓reduceIte, hθ0]; ring
  have hC11_eq : ∀ t : ℝ, C t 1 1 = t / 100 + ∫ s in (0 : ℝ)..t, f 1 s * f 1 s := fun t ↦ by
    dsimp only [C]; rw [gaussianCov_apply]; simp only [↓reduceIte, hθ1]; ring
  have hC22_eq : ∀ t : ℝ, C t 2 2 = t / 100 + ∫ s in (0 : ℝ)..t, f 2 s * f 2 s := fun t ↦ by
    dsimp only [C]; rw [gaussianCov_apply]; simp only [↓reduceIte, hθ2]; ring
  have hC01_eq : ∀ t : ℝ, C t 0 1 = ∫ s in (0 : ℝ)..t, f 0 s * f 1 s := fun t ↦ by
    dsimp only [C]; rw [gaussianCov_apply]; simp only [zero_ne_one, ↓reduceIte, zero_add]
  have hC02_eq : ∀ t : ℝ, C t 0 2 = ∫ s in (0 : ℝ)..t, f 0 s * f 2 s := fun t ↦ by
    dsimp only [C]; rw [gaussianCov_apply]; simp only [Fin.reduceEq, ↓reduceIte, zero_add]
  have hC12_eq : ∀ t : ℝ, C t 1 2 = ∫ s in (0 : ℝ)..t, f 1 s * f 2 s := fun t ↦ by
    dsimp only [C]; rw [gaussianCov_apply]; simp only [Fin.reduceEq, ↓reduceIte, zero_add]
  have hdiag_pos : ∀ {t : ℝ}, 0 < t → 0 < C t 0 0 ∧ 0 < C t 1 1 ∧ 0 < C t 2 2 := fun {t} ht ↦ by
    have h00_val : C t 0 0 = t / 100 := (dyn_integral_entries t).1
    have hi11 : 0 ≤ ∫ s in (0 : ℝ)..t, f 1 s * f 1 s :=
      intervalIntegral.integral_nonneg ht.le fun s _ ↦ mul_self_nonneg _
    have hi22 : 0 ≤ ∫ s in (0 : ℝ)..t, f 2 s * f 2 s :=
      intervalIntegral.integral_nonneg ht.le fun s _ ↦ mul_self_nonneg _
    exact ⟨by linarith, by rw [hC11_eq]; linarith, by rw [hC22_eq]; linarith⟩
  have hgram : ∀ {t : ℝ}, 0 < t →
      let I : Fin 3 → Fin 3 → ℝ := fun k l ↦ ∫ s in (0 : ℝ)..t, f k s * f l s
      0 ≤ I 0 0 * I 1 1 - I 0 1 ^ 2 ∧ 0 ≤ I 0 0 * I 2 2 - I 0 2 ^ 2 ∧
        0 ≤ I 1 1 * I 2 2 - I 1 2 ^ 2 ∧ 0 ≤ I 0 0 * I 1 1 * I 2 2 + 2 * I 0 1 * I 0 2 * I 1 2 -
          I 0 0 * I 1 2 ^ 2 - I 1 1 * I 0 2 ^ 2 - I 2 2 * I 0 1 ^ 2 := by
    intro t ht I
    have hfk : ∀ i : Fin 3, Continuous (f i) := fun i ↦ match i with
      | 0 => by
          rw [show f 0 = fun _ : ℝ ↦ (1 / 10 : ℝ) by
            ext s; dsimp only [f]; rw [expPowerCoupling_apply]
            change (0.1 : ℝ) * s ^ (0 : ℝ) * Real.exp (-0 * s) = _; norm_num]
          exact continuous_const
      | 1 => by
          rw [show f 1 = fun s : ℝ ↦ (1 / 10 : ℝ) * Real.exp (-s) by
            ext s; dsimp only [f]; rw [expPowerCoupling_apply]
            change (0.1 : ℝ) * s ^ (0 : ℝ) * Real.exp (-1 * s) = _; norm_num]
          exact continuous_const.mul (Real.continuous_exp.comp continuous_neg)
      | 2 => by
          rw [show f 2 = fun s : ℝ ↦ (1 / 10 : ℝ) * s * Real.exp (-s / 10) by
            ext s; dsimp only [f]; rw [expPowerCoupling_apply]
            change (0.1 : ℝ) * s ^ (1 : ℝ) * Real.exp (-0.1 * s) = _; rw [Real.rpow_one]; ring_nf]
          exact (continuous_const.mul continuous_id).mul
            (Real.continuous_exp.comp (continuous_neg.div_const 10))
    have hint : ∀ k l : Fin 3, IntervalIntegrable (fun s ↦ f k s * f l s) volume 0 t :=
      fun k l ↦ ((hfk k).mul (hfk l)).intervalIntegrable 0 t
    have hI00 : I 0 0 = t / 100 := by
      dsimp only [I]; rw [← hC00_eq t]; exact (dyn_integral_entries t).1
    refine psd3_det_nonneg (by rw [hI00]; positivity) fun v0 v1 v2 ↦ ?_
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (v0 * f 0 s + v1 * f 1 s + v2 * f 2 s) ^ 2 :=
      intervalIntegral.integral_nonneg ht.le fun s _ ↦ sq_nonneg _
    rw [show (fun s ↦ (v0 * f 0 s + v1 * f 1 s + v2 * f 2 s) ^ 2) = fun s ↦
        v0 ^ 2 * (f 0 s * f 0 s) + v1 ^ 2 * (f 1 s * f 1 s) + v2 ^ 2 * (f 2 s * f 2 s) +
          2 * v0 * v1 * (f 0 s * f 1 s) + 2 * v0 * v2 * (f 0 s * f 2 s) +
          2 * v1 * v2 * (f 1 s * f 2 s) by ext s; ring] at hnonneg
    have hlin : ∫ s in (0 : ℝ)..t, (v0 ^ 2 * (f 0 s * f 0 s) + v1 ^ 2 * (f 1 s * f 1 s) +
          v2 ^ 2 * (f 2 s * f 2 s) + 2 * v0 * v1 * (f 0 s * f 1 s) +
          2 * v0 * v2 * (f 0 s * f 2 s) + 2 * v1 * v2 * (f 1 s * f 2 s)) =
        v0 ^ 2 * I 0 0 + v1 ^ 2 * I 1 1 + v2 ^ 2 * I 2 2 +
          2 * v0 * v1 * I 0 1 + 2 * v0 * v2 * I 0 2 + 2 * v1 * v2 * I 1 2 := by
      simp only [I]; rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      all_goals repeat' apply IntervalIntegrable.add
      all_goals exact (hint _ _).const_mul _
    linarith
  have hgstar_pos : ∀ t : ℝ, 0 < t → 0 < corrPosDefFunctional
      (corrCoeff (C t) 0 1) (corrCoeff (C t) 0 2) (corrCoeff (C t) 1 2) := by
    intro t ht
    obtain ⟨h00, h11, h22⟩ := hdiag_pos ht
    rw [corrPosDefFunctional_eq_det_div (hsymm t 1 0) (hsymm t 2 0) (hsymm t 2 1) h00 h11 h22]
    apply div_pos _ (mul_pos (mul_pos h00 h11) h22)
    obtain ⟨hm01, hm02, _, hdetI⟩ := hgram ht
    have hI00 : (∫ s in (0 : ℝ)..t, f 0 s * f 0 s) = t / 100 := by
      rw [← hC00_eq t]; exact (dyn_integral_entries t).1
    rw [Matrix.det_fin_three, hsymm t 1 0, hsymm t 2 0, hsymm t 2 1,
      hC00_eq t, hC11_eq t, hC22_eq t, hC01_eq t, hC02_eq t, hC12_eq t]
    set j00 := ∫ s in (0 : ℝ)..t, f 0 s * f 0 s; set j11 := ∫ s in (0 : ℝ)..t, f 1 s * f 1 s
    set j22 := ∫ s in (0 : ℝ)..t, f 2 s * f 2 s; set j01 := ∫ s in (0 : ℝ)..t, f 0 s * f 1 s
    set j02 := ∫ s in (0 : ℝ)..t, f 0 s * f 2 s; set j12 := ∫ s in (0 : ℝ)..t, f 1 s * f 2 s
    change 0 ≤ j00 * j11 - j01 ^ 2 at hm01; change 0 ≤ j00 * j22 - j02 ^ 2 at hm02
    change 0 ≤ j00 * j11 * j22 + 2 * j01 * j02 * j12 - j00 * j12 ^ 2 -
      j11 * j02 ^ 2 - j22 * j01 ^ 2 at hdetI
    have hdecomp : j00 * (t / 100 + j11) * (t / 100 + j22) - j00 * j12 * j12 -
          j01 * j01 * (t / 100 + j22) + j01 * j12 * j02 + j02 * j01 * j12 -
          j02 * (t / 100 + j11) * j02 =
        (j00 * j11 * j22 + 2 * j01 * j02 * j12 - j00 * j12 ^ 2 - j11 * j02 ^ 2 - j22 * j01 ^ 2) +
          (t / 100) * (j00 * j11 - j01 ^ 2) + (t / 100) * (j00 * j22 - j02 ^ 2) +
          (t / 100) ^ 2 * j00 := by ring
    rw [hdecomp]; rw [hI00] at hm01 hm02 hdetI ⊢
    have ht100 : 0 < t / 100 := by positivity
    have hterm4 : 0 < (t / 100) ^ 2 * (t / 100) := by positivity
    linarith [mul_nonneg ht100.le hm01, mul_nonneg ht100.le hm02]
  have hden_pos : ∀ {t : ℝ}, 0 < t → 0 < 1 - corrCoeff (C t) 0 1 ^ 2 ∧
      0 < 1 - corrCoeff (C t) 0 2 ^ 2 ∧ 0 < 1 - corrCoeff (C t) 1 2 ^ 2 := by
    intro t ht
    obtain ⟨h00, h11, h22⟩ := hdiag_pos ht
    obtain ⟨hm01, hm02, hm12, _⟩ := hgram ht; dsimp only at hm01 hm02 hm12
    have hI00 : (∫ s in (0 : ℝ)..t, f 0 s * f 0 s) = t / 100 := by
      rw [← hC00_eq t]; exact (dyn_integral_entries t).1
    have hI11 : 0 ≤ ∫ s in (0 : ℝ)..t, f 1 s * f 1 s :=
      intervalIntegral.integral_nonneg ht.le fun s _ ↦ mul_self_nonneg _
    have hI22 : 0 ≤ ∫ s in (0 : ℝ)..t, f 2 s * f 2 s :=
      intervalIntegral.integral_nonneg ht.le fun s _ ↦ mul_self_nonneg _
    rw [one_sub_corrCoeff_sq h00 h11, one_sub_corrCoeff_sq h00 h22, one_sub_corrCoeff_sq h11 h22]
    refine ⟨div_pos ?_ (mul_pos h00 h11), div_pos ?_ (mul_pos h00 h22),
      div_pos ?_ (mul_pos h11 h22)⟩
    · rw [hC00_eq t, hC11_eq t, hC01_eq t, hI00]
      nlinarith [sq_pos_of_pos (by positivity : 0 < t / 100)]
    · rw [hC00_eq t, hC22_eq t, hC02_eq t, hI00]
      nlinarith [sq_pos_of_pos (by positivity : 0 < t / 100)]
    · rw [hC11_eq t, hC22_eq t, hC12_eq t]
      nlinarith [sq_pos_of_pos (by positivity : 0 < t / 100)]
  have hΩ1 : 0 < Ω 1 := by
    obtain ⟨hd01, hd02, hd12⟩ := hden_pos zero_lt_one
    apply gaussianOInfoCorr_pos_of_zeroOInfo_pos hd01 hd02 hd12
    obtain ⟨h00, h11, h22⟩ := hdiag_pos zero_lt_one
    rw [zeroOInfoFunctional_eq_div h00 h11 h22]
    apply div_pos _ (sq_pos_of_pos (mul_pos (mul_pos h00 h11) h22))
    obtain ⟨c00, c01, c02, c11, c12, c22⟩ := dyn_integral_entries 1
    dsimp only [C, θ, φ, α, β, f]
    exact poly6_pos_at_one c00 c01 c02 (by rw [c11]; norm_num) (by rw [c12]; norm_num)
      (by rw [c22]; norm_num)
  have hΩ10 : Ω 10 < 0 := by
    obtain ⟨hd01, hd02, hd12⟩ := hden_pos (by norm_num : (0 : ℝ) < 10)
    apply gaussianOInfoCorr_neg_of_zeroOInfo_neg (hgstar_pos 10 (by norm_num)) hd01 hd02 hd12
    obtain ⟨h00, h11, h22⟩ := hdiag_pos (by norm_num : (0 : ℝ) < 10)
    rw [zeroOInfoFunctional_eq_div h00 h11 h22]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (mul_pos (mul_pos h00 h11) h22))
    obtain ⟨c00, c01, c02, c11, c12, c22⟩ := dyn_integral_entries 10
    dsimp only [C, θ, φ, α, β, f]
    exact poly6_neg_at_ten c00 c01 (by rw [c02]; norm_num) (by rw [c11]; norm_num)
      (by rw [c12]; norm_num) (by rw [c22]; norm_num)
  have hcont : ContinuousOn Ω (Set.Icc (1 : ℝ) 10) := by
    have hc00 : ContinuousOn (fun t ↦ C t 0 0) (Set.Icc (1 : ℝ) 10) :=
      ((continuous_id.div_const 100).congr fun t ↦ (dyn_integral_entries t).1.symm).continuousOn
    have hc01 : ContinuousOn (fun t ↦ C t 0 1) (Set.Icc (1 : ℝ) 10) :=
      (((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).div_const
        100).congr fun t ↦ (dyn_integral_entries t).2.1.symm).continuousOn
    have hc02 : ContinuousOn (fun t ↦ C t 0 2) (Set.Icc (1 : ℝ) 10) :=
      ((continuous_const.sub ((continuous_const.add (continuous_id.div_const 10)).mul
        (Real.continuous_exp.comp (continuous_neg.div_const 10)))).congr fun t ↦
        (dyn_integral_entries t).2.2.1.symm).continuousOn
    have hc11 : ContinuousOn (fun t ↦ C t 1 1) (Set.Icc (1 : ℝ) 10) :=
      (((continuous_id.div_const 100).add ((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).div_const 200)).congr fun t ↦
        (dyn_integral_entries t).2.2.2.1.symm).continuousOn
    have hc12 : ContinuousOn (fun t ↦ C t 1 2) (Set.Icc (1 : ℝ) 10) :=
      (((continuous_const.sub ((continuous_const.add ((continuous_const.mul continuous_id).div_const
        10)).mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const
        10)))).div_const 121).congr fun t ↦ (dyn_integral_entries t).2.2.2.2.1.symm).continuousOn
    have hc22 : ContinuousOn (fun t ↦ C t 2 2) (Set.Icc (1 : ℝ) 10) :=
      (((continuous_id.div_const 100).add (continuous_const.mul (continuous_const.sub
        (((continuous_const.add (continuous_id.div_const 5)).add
          ((continuous_pow 2).div_const 50)).mul (Real.continuous_exp.comp
          (continuous_neg.div_const 5)))))).congr fun t ↦
        (dyn_integral_entries t).2.2.2.2.2.symm).continuousOn
    have hρ01 : ContinuousOn (fun t ↦ corrCoeff (C t) 0 1) (Set.Icc (1 : ℝ) 10) := by
      rw [show (fun t ↦ corrCoeff (C t) 0 1) = fun t ↦ C t 0 1 / Real.sqrt (C t 0 0 * C t 1 1) from
        funext fun t ↦ corrCoeff_apply (C t) 0 1]
      exact hc01.div (hc00.mul hc11).sqrt fun t ht ↦ (Real.sqrt_pos.mpr
        (mul_pos (hdiag_pos (by linarith [ht.1])).1 (hdiag_pos (by linarith [ht.1])).2.1)).ne'
    have hρ02 : ContinuousOn (fun t ↦ corrCoeff (C t) 0 2) (Set.Icc (1 : ℝ) 10) := by
      rw [show (fun t ↦ corrCoeff (C t) 0 2) = fun t ↦ C t 0 2 / Real.sqrt (C t 0 0 * C t 2 2) from
        funext fun t ↦ corrCoeff_apply (C t) 0 2]
      exact hc02.div (hc00.mul hc22).sqrt fun t ht ↦ (Real.sqrt_pos.mpr
        (mul_pos (hdiag_pos (by linarith [ht.1])).1 (hdiag_pos (by linarith [ht.1])).2.2)).ne'
    have hρ12 : ContinuousOn (fun t ↦ corrCoeff (C t) 1 2) (Set.Icc (1 : ℝ) 10) := by
      rw [show (fun t ↦ corrCoeff (C t) 1 2) = fun t ↦ C t 1 2 / Real.sqrt (C t 1 1 * C t 2 2) from
        funext fun t ↦ corrCoeff_apply (C t) 1 2]
      exact hc12.div (hc11.mul hc22).sqrt fun t ht ↦ (Real.sqrt_pos.mpr
        (mul_pos (hdiag_pos (by linarith [ht.1])).2.1 (hdiag_pos (by linarith [ht.1])).2.2)).ne'
    rw [show Ω = fun t ↦ (1 / 2 : ℝ) * (Real.log
        ((1 + 2 * corrCoeff (C t) 0 1 * corrCoeff (C t) 0 2 * corrCoeff (C t) 1 2 -
            corrCoeff (C t) 0 1 ^ 2 - corrCoeff (C t) 0 2 ^ 2 - corrCoeff (C t) 1 2 ^ 2) /
          ((1 - corrCoeff (C t) 0 1 ^ 2) * (1 - corrCoeff (C t) 0 2 ^ 2) *
            (1 - corrCoeff (C t) 1 2 ^ 2))) / Real.log 2) from
      funext fun t ↦ by dsimp only [Ω]; rw [gaussianOInfoCorr_def, Real.logb]]
    refine continuousOn_const.mul (ContinuousOn.div_const (ContinuousOn.log (ContinuousOn.div
      (((((continuousOn_const.add (((continuousOn_const.mul hρ01).mul hρ02).mul hρ12)).sub
        (hρ01.pow 2)).sub (hρ02.pow 2)).sub (hρ12.pow 2)))
      (((continuousOn_const.sub (hρ01.pow 2)).mul (continuousOn_const.sub (hρ02.pow 2))).mul
        (continuousOn_const.sub (hρ12.pow 2))) fun t ht ↦ by
          obtain ⟨hd01, hd02, hd12⟩ := hden_pos (t := t) (by linarith [ht.1])
          exact (mul_pos (mul_pos hd01 hd02) hd12).ne') fun t ht ↦ ?_) _)
    have hnum := hgstar_pos t (by linarith [ht.1]); rw [corrPosDefFunctional_apply] at hnum
    obtain ⟨hd01, hd02, hd12⟩ := hden_pos (t := t) (by linarith [ht.1])
    exact (div_pos hnum (mul_pos (mul_pos hd01 hd02) hd12)).ne'
  obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 10) hcont
    ⟨hΩ10.le, hΩ1.le⟩
  refine ⟨hgstar_pos, hΩ1, hΩ10, t,
    ⟨lt_of_le_of_ne ht_mem.1 ?_, lt_of_le_of_ne ht_mem.2 ?_⟩, ht_zero⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

end Papers.arxiv_2602_15256
