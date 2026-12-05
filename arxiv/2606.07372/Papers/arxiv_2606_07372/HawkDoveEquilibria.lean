module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Argasinski, Manjyot Singh Bedi,
   Mark Broom, "Nullclines, Subnullclines and the Asymptotic and Transient Attractors in
   Eco-Evolutionary Dynamics", arXiv:2606.07372 (v1), https://arxiv.org/abs/2606.07372v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07372.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Demographic Hawk-Dove Game, Nullclines, and Equilibrium Stability

Formalization of Section 3, Section 3.1, Appendix 1, and Appendix 2 of `arXiv:2606.07372v1` under
standard Lean axioms:

* **Payoff matrices and Appendix 1 replicator derivation**: Explicit net payoff matrix `V - D`,
  individual and average fertility and mortality payoffs for Hawks and Doves, and the ODE
  reduction from the two-strategy demographic replicator system to `(hdFreqRHS, hdDensRHS)`.
* **Nullclines and rest points (Appendix 2)**: Nullcline characterizations for `hdFreqRHS = 0` and
  `hdDensRHS = 0`, the pure-strategy intersection case `Φ = Ψ = 0`, the general quadratic
  equation for interior intersections, and verification that both rest-point branches
  `(hdRestFreqPlus, hdRestDensPlus)` (`\check{q}_d, \check{n}`) and
  `(hdRestFreqMinus, hdRestDensMinus)` (`\hat{q}_d, \hat{n}`) are zeros of `hdVecField`.
* **Jacobian, Appendix 2 erratum, and repaired stability theorems**: Exact `2 × 2` Jacobian
  `hdJacobian` and `C¹` smoothness of `hdVecField`; disproofs of the Appendix 2 sign-flip identity
  and positivity claim (at `F = 1, d = 1, Φ = 0, Ψ = 65/1000, K = 100`) as well as the swapped
  rest-point stability claims; and general repaired theorems proving that `hdRestPlus` is locally
  asymptotically stable (`trace < 0`, `det > 0`) while `hdRestMinus` is an unstable saddle
  (`det < 0`, not Lyapunov stable).

## Source correspondence

- `Subnullclines.tex` (`arXiv:2606.07372v1`):
  - Section 3, Appendix 1.
  - Section 3.1, Appendix 2.

## Formalization Notes

- In Appendix 2 (`\label{stab}` and the unnumbered identity immediately following it),
  `- Ψ / (0.5 F + Φ) * F` is misprinted as `+ Ψ / (0.5 F + Φ) * F`, leading to the erroneous
  conclusion that `\eqref{stab}` is always nonnegative and that `(\hat{q}_d, \hat{n})` is stable
  while `(\check{q}_d, \check{n})` is unstable. The corrected factorization shows that
  `hdFreqRHS` along the density nullcline is strictly positive on `(\hat{q}_d, \check{q}_d)` and
  strictly negative outside `[\hat{q}_d, \check{q}_d]` in `(0, 1)`, so `(\check{q}_d, \check{n})`
  is locally asymptotically stable and `(\hat{q}_d, \hat{n})` is a saddle point.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_07372

open Matrix
open scoped Matrix

/-! ### 1. Payoff Matrix and Appendix 1 Replicator Derivation -/

/-- The Hawk-Dove net payoff matrix `V - D` equals `[[0.5(F - d), F], [0, 0.5 F]]`. -/
theorem hawkDovePayoffDiff_entries (F d : ℝ) :
    hawkDovePayoffDiff F d = Matrix.of ![![(1 / 2 : ℝ) * (F - d), F], ![0, (1 / 2 : ℝ) * F]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hawkDovePayoffDiff_apply]; ring

/-- Hawk fertility payoff `V_h = 0.5 (1 + q_d) F` in terms of Dove frequency `q_d`. -/
theorem hawkDove_hawkFertility (F qd : ℝ) :
    (hawkDoveFertility F).mulVec (strategyVec (1 - qd)) 0 = (1 / 2 : ℝ) * (1 + qd) * F := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, strategyVec_def]
  ring

/-- Dove fertility payoff `V_d = 0.5 q_d F` in terms of Dove frequency `q_d`. -/
theorem hawkDove_doveFertility (F qd : ℝ) :
    (hawkDoveFertility F).mulVec (strategyVec (1 - qd)) 1 = (1 / 2 : ℝ) * qd * F := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, strategyVec_def]
  ring

/-- Average Hawk-Dove fertility payoff `\bar{V} = 0.5 F` (independent of strategy frequency). -/
theorem hawkDove_avgFertility (F qd : ℝ) :
    let q := strategyVec (1 - qd)
    dotProduct q ((hawkDoveFertility F).mulVec q) = (1 / 2 : ℝ) * F := by
  intro q
  simp only [q, dotProduct, Matrix.mulVec, Fin.sum_univ_two, strategyVec_def,
    hawkDoveFertility_zero_zero, hawkDoveFertility_zero_one, hawkDoveFertility_one_zero,
    hawkDoveFertility_one_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Hawk mortality payoff `D_h = (1 - q_d) * (0.5 d)` in terms of Dove frequency `q_d`. -/
theorem hawkDove_hawkMortality (d qd : ℝ) :
    (hawkDoveMortality d).mulVec (strategyVec (1 - qd)) 0 = (1 - qd) * ((1 / 2 : ℝ) * d) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, strategyVec_def]
  ring

/-- Dove mortality payoff `D_d = 0`. -/
theorem hawkDove_doveMortality (d qd : ℝ) :
    (hawkDoveMortality d).mulVec (strategyVec (1 - qd)) 1 = 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, strategyVec_def]

/-- Average Hawk-Dove mortality payoff `\bar{D} = 0.5 d (1 - q_d)^2`. -/
theorem hawkDove_avgMortality (d qd : ℝ) :
    let q := strategyVec (1 - qd)
    dotProduct q ((hawkDoveMortality d).mulVec q) = (1 / 2 : ℝ) * d * (1 - qd) ^ 2 := by
  intro q
  simp only [q, dotProduct, Matrix.mulVec, Fin.sum_univ_two, strategyVec_def,
    hawkDoveMortality_zero_zero, hawkDoveMortality_zero_one, hawkDoveMortality_one_zero,
    hawkDoveMortality_one_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Replicator frequency RHS for strategy 0 (Hawk, frequency `1 - q_d`) equals `-hdFreqRHS`. -/
theorem freqReplicatorRHS_hawkDove (F d K qd n : ℝ) :
    freqReplicatorRHS (hawkDoveFertility F) (hawkDoveMortality d) K (1 - qd) n =
      -hdFreqRHS F d K qd n := by
  rw [freqReplicatorRHS_apply, hdFreqRHS_apply, hawkDove_hawkFertility, hawkDove_avgFertility,
    hawkDove_hawkMortality, hawkDove_avgMortality]
  ring

/-- Replicator density RHS at Hawk frequency `1 - q_d` equals `hdDensRHS`. -/
theorem densReplicatorRHS_hawkDove (F d Φ Ψ K qd n : ℝ) :
    densReplicatorRHS (hawkDoveFertility F) (hawkDoveMortality d) Φ Ψ K (1 - qd) n =
      hdDensRHS F d Φ Ψ K qd n := by
  rw [densReplicatorRHS_apply, hdDensRHS_apply, hawkDove_avgFertility, hawkDove_avgMortality]
  ring

/-- Solutions `(1 - q_d(t), n(t))` of the general two-strategy demographic replicator system yield
solutions `(q_d(t), n(t))` of the Hawk-Dove ODE `(hdFreqRHS, hdDensRHS)`. -/
theorem hasDerivAt_hd_of_replicator {F d Φ Ψ K t : ℝ} {qd n : ℝ → ℝ}
    (hq : HasDerivAt (fun s ↦ 1 - qd s)
      (freqReplicatorRHS (hawkDoveFertility F) (hawkDoveMortality d) K (1 - qd t) (n t)) t)
    (hn : HasDerivAt n
      (densReplicatorRHS (hawkDoveFertility F) (hawkDoveMortality d) Φ Ψ K (1 - qd t) (n t)) t) :
    HasDerivAt qd (hdFreqRHS F d K (qd t) (n t)) t ∧
      HasDerivAt n (hdDensRHS F d Φ Ψ K (qd t) (n t)) t := by
  refine ⟨?_, ?_⟩
  · have hsub : HasDerivAt qd
        (0 - freqReplicatorRHS (hawkDoveFertility F) (hawkDoveMortality d) K
          (1 - qd t) (n t)) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).sub hq).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [Pi.sub_apply]
      exact (sub_sub_cancel 1 (qd s)).symm
    rwa [zero_sub, freqReplicatorRHS_hawkDove, neg_neg] at hsub
  · rwa [densReplicatorRHS_hawkDove] at hn

/-! ### 2. Nullclines and Rest Points (Appendix 2) -/

/-- Zero locus of the Dove frequency RHS `g(q_d, n) = 0` for `d ≠ 0`. -/
theorem hdFreqRHS_eq_zero_iff {F d K qd n : ℝ} (hd : d ≠ 0) :
    hdFreqRHS F d K qd n = 0 ↔ qd = 0 ∨ qd = 1 ∨ qd = hdFreqNullcline F d K n := by
  rw [hdFreqRHS_apply, hdFreqNullcline_apply]
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, h12, false_or, sub_eq_zero]
  constructor
  · rintro ((hq | hq) | hline)
    · exact Or.inl hq
    · exact Or.inr (Or.inl hq.symm)
    · refine Or.inr (Or.inr ?_)
      have h1q : 1 - qd = (1 - n / K) * (F / d) := by
        rw [← mul_div_assoc]
        exact (eq_div_iff hd).mpr hline
      linarith
  · rintro (rfl | rfl | hline)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · refine Or.inr ?_
      have h1q : 1 - qd = (1 - n / K) * (F / d) := by linarith
      rw [h1q, mul_assoc, div_mul_cancel₀ _ hd]

/-- Zero locus of the population density RHS `f(q_d, n) = 0` for `0.5 F + Φ ≠ 0` and `K ≠ 0`. -/
theorem hdDensRHS_eq_zero_iff {F d Φ Ψ K qd n : ℝ}
    (hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0) (hK : K ≠ 0) :
    hdDensRHS F d Φ Ψ K qd n = 0 ↔ n = 0 ∨ n = hdDensNullcline F d Φ Ψ K qd := by
  rw [hdDensRHS_apply, hdDensNullcline_apply, mul_eq_zero, sub_eq_zero]
  refine or_congr_right ?_
  constructor
  · intro h
    have h1 : (1 - n / K) * ((1 / 2 : ℝ) * F + Φ) =
        (1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ := by
      linarith
    have h2 : 1 - n / K =
        ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ) :=
      (eq_div_iff hFΦ).mpr h1
    have h3 : n / K =
        1 - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ) := by
      linarith
    exact (div_eq_iff hK).mp h3
  · intro h
    have h3 : n / K =
        1 - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ) :=
      (div_eq_iff hK).mpr h
    have h2 : 1 - n / K =
        ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ) := by
      linarith
    have h1 : (1 - n / K) * ((1 / 2 : ℝ) * F + Φ) =
        (1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ :=
      (eq_div_iff hFΦ).mp h2
    linarith

/-- Without background vital rates (`Φ = Ψ = 0`), interior nullcline intersections occur only at
the pure strategies `q_d = 0` and `q_d = 1`. -/
theorem hdNullcline_inter_pure_of_phi_psi_zero {F d K qd : ℝ}
    (hF : F ≠ 0) (hd : d ≠ 0) (hK : K ≠ 0) :
    hdFreqNullcline F d K (hdDensNullcline F d 0 0 K qd) = qd ↔ qd * (1 - qd) = 0 := by
  rw [hdFreqNullcline_apply, hdDensNullcline_apply, mul_div_cancel_right₀ _ hK]
  have hval : 1 - (1 - (1 - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + 0) /
      ((1 / 2 : ℝ) * F + 0))) * (F / d) = 1 - (1 - qd) ^ 2 := by
    have hF2 : (1 / 2 : ℝ) * F ≠ 0 := mul_ne_zero (by norm_num) hF
    rw [sub_sub_cancel, add_zero, add_zero]
    field_simp [hF2, hd]
  rw [hval]
  constructor <;> intro h <;> nlinarith

/-- Equivalence between interior nullcline intersection and the Appendix 2 quadratic equation. -/
theorem hdNullcline_inter_iff_quadratic {F d Φ Ψ K qd : ℝ}
    (hd : d ≠ 0) (hK : K ≠ 0) (hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0) :
    hdFreqNullcline F d K (hdDensNullcline F d Φ Ψ K qd) = qd ↔
      (1 / 2 : ℝ) * F * qd ^ 2 + (Φ - (1 / 2 : ℝ) * F) * qd + (F * Ψ / d - Φ) = 0 := by
  rw [hdFreqNullcline_apply, hdDensNullcline_apply, mul_div_cancel_right₀ _ hK]
  have hdiff : 1 - (1 - (1 - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) /
      ((1 / 2 : ℝ) * F + Φ))) * (F / d) - qd =
      -((1 / 2 : ℝ) * F * qd ^ 2 + (Φ - (1 / 2 : ℝ) * F) * qd + (F * Ψ / d - Φ)) /
        ((1 / 2 : ℝ) * F + Φ) := by
    rw [sub_sub_cancel, eq_div_iff hFΦ, sub_mul, sub_mul]
    have hdiv : ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ) *
        (F / d) * ((1 / 2 : ℝ) * F + Φ) =
        ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) * (F / d) := by
      rw [mul_right_comm, div_mul_cancel₀ _ hFΦ]
    rw [hdiv]
    field_simp [hd]
    ring
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff, neg_eq_zero, or_iff_left hFΦ]

/-- Expanded form of the Appendix 2 rest-point discriminant. -/
theorem hdDiscriminant_eq_expanded (F d Φ Ψ : ℝ) :
    hdDiscriminant F d Φ Ψ = (Φ + (1 / 2 : ℝ) * F) ^ 2 - 2 * F ^ 2 * Ψ / d := by
  rw [hdDiscriminant_apply]
  ring

private lemma hdQuadratic_restPlus_eq_zero {F d Φ Ψ : ℝ}
    (hF : F ≠ 0) (hΔ : 0 ≤ hdDiscriminant F d Φ Ψ) :
    let qd := hdRestFreqPlus F d Φ Ψ
    (1 / 2 : ℝ) * F * qd ^ 2 + (Φ - (1 / 2 : ℝ) * F) * qd + (F * Ψ / d - Φ) = 0 := by
  intro qd
  have hsq : Real.sqrt (hdDiscriminant F d Φ Ψ) ^ 2 = hdDiscriminant F d Φ Ψ := Real.sq_sqrt hΔ
  dsimp only [qd]
  rw [hdRestFreqPlus_apply]
  have halg : (1 / 2 : ℝ) * F *
      ((1 / 2 : ℝ) - (Φ - Real.sqrt (hdDiscriminant F d Φ Ψ)) / F) ^ 2 +
      (Φ - (1 / 2 : ℝ) * F) *
        ((1 / 2 : ℝ) - (Φ - Real.sqrt (hdDiscriminant F d Φ Ψ)) / F) +
      (F * Ψ / d - Φ) =
      (Real.sqrt (hdDiscriminant F d Φ Ψ) ^ 2 - hdDiscriminant F d Φ Ψ) / (2 * F) := by
    rw [hdDiscriminant_apply]
    field_simp [hF]
    ring
  rw [halg, hsq, sub_self, zero_div]

private lemma hdQuadratic_restMinus_eq_zero {F d Φ Ψ : ℝ}
    (hF : F ≠ 0) (hΔ : 0 ≤ hdDiscriminant F d Φ Ψ) :
    let qd := hdRestFreqMinus F d Φ Ψ
    (1 / 2 : ℝ) * F * qd ^ 2 + (Φ - (1 / 2 : ℝ) * F) * qd + (F * Ψ / d - Φ) = 0 := by
  intro qd
  have hsq : Real.sqrt (hdDiscriminant F d Φ Ψ) ^ 2 = hdDiscriminant F d Φ Ψ := Real.sq_sqrt hΔ
  dsimp only [qd]
  rw [hdRestFreqMinus_apply]
  have halg : (1 / 2 : ℝ) * F *
      ((1 / 2 : ℝ) - (Φ + Real.sqrt (hdDiscriminant F d Φ Ψ)) / F) ^ 2 +
      (Φ - (1 / 2 : ℝ) * F) *
        ((1 / 2 : ℝ) - (Φ + Real.sqrt (hdDiscriminant F d Φ Ψ)) / F) +
      (F * Ψ / d - Φ) =
      (Real.sqrt (hdDiscriminant F d Φ Ψ) ^ 2 - hdDiscriminant F d Φ Ψ) / (2 * F) := by
    rw [hdDiscriminant_apply]
    field_simp [hF]
    ring
  rw [halg, hsq, sub_self, zero_div]

/-- The rest point `(\check{q}_d, \check{n})` lies on the interior frequency nullcline. -/
theorem hdFreqNullcline_restPlus_eq {F d Φ Ψ K : ℝ}
    (hF : F ≠ 0) (hd : d ≠ 0) (hK : K ≠ 0) (hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0)
    (hΔ : 0 ≤ hdDiscriminant F d Φ Ψ) :
    hdFreqNullcline F d K (hdRestDensPlus F d Φ Ψ K) = hdRestFreqPlus F d Φ Ψ := by
  rw [hdRestDensPlus_apply, hdNullcline_inter_iff_quadratic hd hK hFΦ]
  exact hdQuadratic_restPlus_eq_zero hF hΔ

/-- The rest point `(\hat{q}_d, \hat{n})` lies on the interior frequency nullcline. -/
theorem hdFreqNullcline_restMinus_eq {F d Φ Ψ K : ℝ}
    (hF : F ≠ 0) (hd : d ≠ 0) (hK : K ≠ 0) (hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0)
    (hΔ : 0 ≤ hdDiscriminant F d Φ Ψ) :
    hdFreqNullcline F d K (hdRestDensMinus F d Φ Ψ K) = hdRestFreqMinus F d Φ Ψ := by
  rw [hdRestDensMinus_apply, hdNullcline_inter_iff_quadratic hd hK hFΦ]
  exact hdQuadratic_restMinus_eq_zero hF hΔ

/-- The rest point `(hdRestFreqPlus, hdRestDensPlus)` (`(\check{q}_d, \check{n})`) is an
equilibrium of `hdVecField`. -/
theorem hdVecField_restPlus_eq_zero {F d Φ Ψ K : ℝ}
    (hF : F ≠ 0) (hd : d ≠ 0) (hK : K ≠ 0) (hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0)
    (hΔ : 0 ≤ hdDiscriminant F d Φ Ψ) :
    hdVecField F d Φ Ψ K (hdRestFreqPlus F d Φ Ψ, hdRestDensPlus F d Φ Ψ K) = 0 := by
  rw [hdVecField_apply]
  ext
  · change hdFreqRHS F d K (hdRestFreqPlus F d Φ Ψ) (hdRestDensPlus F d Φ Ψ K) = 0
    rw [hdFreqRHS_eq_zero_iff hd]
    exact Or.inr (Or.inr (hdFreqNullcline_restPlus_eq hF hd hK hFΦ hΔ).symm)
  · change hdDensRHS F d Φ Ψ K (hdRestFreqPlus F d Φ Ψ) (hdRestDensPlus F d Φ Ψ K) = 0
    rw [hdDensRHS_eq_zero_iff hFΦ hK, hdRestDensPlus_apply]
    exact Or.inr rfl

/-- The rest point `(hdRestFreqMinus, hdRestDensMinus)` (`(\hat{q}_d, \hat{n})`) is an
equilibrium of `hdVecField`. -/
theorem hdVecField_restMinus_eq_zero {F d Φ Ψ K : ℝ}
    (hF : F ≠ 0) (hd : d ≠ 0) (hK : K ≠ 0) (hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0)
    (hΔ : 0 ≤ hdDiscriminant F d Φ Ψ) :
    hdVecField F d Φ Ψ K (hdRestFreqMinus F d Φ Ψ, hdRestDensMinus F d Φ Ψ K) = 0 := by
  rw [hdVecField_apply]
  ext
  · change hdFreqRHS F d K (hdRestFreqMinus F d Φ Ψ) (hdRestDensMinus F d Φ Ψ K) = 0
    rw [hdFreqRHS_eq_zero_iff hd]
    exact Or.inr (Or.inr (hdFreqNullcline_restMinus_eq hF hd hK hFΦ hΔ).symm)
  · change hdDensRHS F d Φ Ψ K (hdRestFreqMinus F d Φ Ψ) (hdRestDensMinus F d Φ Ψ K) = 0
    rw [hdDensRHS_eq_zero_iff hFΦ hK, hdRestDensMinus_apply]
    exact Or.inr rfl

/-! ### 3. Jacobian, Smoothness, and Appendix 2 Sign-Flip Counterexamples -/

/-- Explicit `2 × 2` Jacobian matrix of `hdVecField` at `(qd, n)`. -/
@[expose]
def hdJacobian (F d Φ Ψ K qd n : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianMat
    ((1 / 2 : ℝ) * ((1 - 2 * qd) * ((1 - qd) * d - (1 - n / K) * F) - qd * (1 - qd) * d))
    ((1 / 2 : ℝ) * qd * (1 - qd) * (F / K))
    (n * (1 - qd) * d)
    (((1 / 2 : ℝ) * F + Φ) * (1 - 2 * n / K) - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ))

theorem hdJacobian_def (F d Φ Ψ K qd n : ℝ) :
    hdJacobian F d Φ Ψ K qd n =
      jacobianMat
        ((1 / 2 : ℝ) * ((1 - 2 * qd) * ((1 - qd) * d - (1 - n / K) * F) - qd * (1 - qd) * d))
        ((1 / 2 : ℝ) * qd * (1 - qd) * (F / K))
        (n * (1 - qd) * d)
        (((1 / 2 : ℝ) * F + Φ) * (1 - 2 * n / K) - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ)) :=
  rfl

@[simp] theorem hdJacobian_apply_zero_zero (F d Φ Ψ K qd n : ℝ) :
    hdJacobian F d Φ Ψ K qd n 0 0 =
      (1 / 2 : ℝ) * ((1 - 2 * qd) * ((1 - qd) * d - (1 - n / K) * F) - qd * (1 - qd) * d) :=
  rfl

@[simp] theorem hdJacobian_apply_zero_one (F d Φ Ψ K qd n : ℝ) :
    hdJacobian F d Φ Ψ K qd n 0 1 = (1 / 2 : ℝ) * qd * (1 - qd) * (F / K) :=
  rfl

@[simp] theorem hdJacobian_apply_one_zero (F d Φ Ψ K qd n : ℝ) :
    hdJacobian F d Φ Ψ K qd n 1 0 = n * (1 - qd) * d :=
  rfl

@[simp] theorem hdJacobian_apply_one_one (F d Φ Ψ K qd n : ℝ) :
    hdJacobian F d Φ Ψ K qd n 1 1 =
      ((1 / 2 : ℝ) * F + Φ) * (1 - 2 * n / K) - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) :=
  rfl

/-- Fréchet derivative of `hdVecField` at `(qd, n)` represented by `hdJacobian`. -/
theorem hdVecField_hasFDerivAt (F d Φ Ψ K qd n : ℝ) :
    HasFDerivAt (hdVecField F d Φ Ψ K) (ODE.prodMatrixCLM (hdJacobian F d Φ Ψ K qd n)) (qd, n) := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) fstL (qd, n) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) sndL (qd, n) := hasFDerivAt_snd
  have h1q : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - p.1) (-fstL) (qd, n) := h1.const_sub 1
  have hnK : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - p.2 / K) (-(K⁻¹ • sndL)) (qd, n) :=
    ((h2.const_mul K⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp [div_eq_mul_inv, mul_comm])).const_sub 1
  have hbracketG : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 - p.1) * d - (1 - p.2 / K) * F)
      ((-d) • fstL + (F / K) • sndL) (qd, n) := by
    have ha : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 - p.1) * d) (d • (-fstL)) (qd, n) :=
      (h1q.const_mul d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by dsimp only; ring)
    have hb : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 - p.2 / K) * F) (F • (-(K⁻¹ • sndL))) (qd, n) :=
      (hnK.const_mul F).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by dsimp only; ring)
    refine (ha.sub hb).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [fstL, sndL, div_eq_mul_inv]
    ring
  have hq1q : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 * (1 - p.1))
      (((1 / 2 : ℝ) * (1 - 2 * qd)) • fstL) (qd, n) := by
    refine ((h1.const_mul (1 / 2 : ℝ)).mul h1q).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [fstL]
    ring
  have hg : HasFDerivAt (fun p : ℝ × ℝ ↦ hdFreqRHS F d K p.1 p.2)
      ((hdJacobian F d Φ Ψ K qd n 0 0) • fstL + (hdJacobian F d Φ Ψ K qd n 0 1) • sndL)
      (qd, n) := by
    refine ((hq1q.mul hbracketG).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Pi.mul_apply]; rw [hdFreqRHS_apply])).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [fstL, sndL, hdJacobian_apply_zero_zero, hdJacobian_apply_zero_one]
    ring
  have hbracketF : HasFDerivAt
      (fun p : ℝ × ℝ ↦ ((1 / 2 : ℝ) * F + Φ) * (1 - p.2 / K) -
        ((1 - p.1) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ))
      (((1 - qd) * d) • fstL + (-(((1 / 2 : ℝ) * F + Φ) / K)) • sndL) (qd, n) := by
    have hL := hnK.const_mul ((1 / 2 : ℝ) * F + Φ)
    have hR : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 - p.1) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ)
        (((1 / 2 : ℝ) * d) • ((2 • (1 - qd) ^ (2 - 1)) • (-fstL))) (qd, n) :=
      (((h1q.pow 2).const_mul ((1 / 2 : ℝ) * d)).add
        (hasFDerivAt_const Ψ (qd, n))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by dsimp only [Pi.add_apply]; ring)
      |>.congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp [fstL])
    refine (hL.sub hR).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [fstL, sndL, div_eq_mul_inv]
    ring
  have hf : HasFDerivAt (fun p : ℝ × ℝ ↦ hdDensRHS F d Φ Ψ K p.1 p.2)
      ((hdJacobian F d Φ Ψ K qd n 1 0) • fstL + (hdJacobian F d Φ Ψ K qd n 1 1) • sndL)
      (qd, n) := by
    refine ((h2.mul hbracketF).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Pi.mul_apply]; rw [hdDensRHS_apply])).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [fstL, sndL, hdJacobian_apply_one_zero, hdJacobian_apply_one_one]
    ring
  refine (hg.prodMk hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by rw [hdVecField_apply]) |>.congr_fderiv ?_
  rw [ODE.prodMatrixCLM_def]

/-- `hdVecField` is `C¹` on `ℝ × ℝ`. -/
theorem hdVecField_contDiff (F d Φ Ψ K : ℝ) :
    ContDiff ℝ 1 (hdVecField F d Φ Ψ K) := by
  have hfun : hdVecField F d Φ Ψ K = fun p : ℝ × ℝ ↦
      ((1 / 2 : ℝ) * p.1 * (1 - p.1) * ((1 - p.1) * d - (1 - p.2 / K) * F),
       p.2 * (((1 / 2 : ℝ) * F + Φ) * (1 - p.2 / K) -
         ((1 - p.1) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ))) := by
    funext p
    rw [hdVecField_apply, hdFreqRHS_apply, hdDensRHS_apply]
  rw [hfun]
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * p.1 * (1 - p.1) * ((1 - p.1) * d - (1 - p.2 / K) * F)) :=
    (((contDiff_const.mul h1).mul (contDiff_const.sub h1)).mul
      (((contDiff_const.sub h1).mul contDiff_const).sub
        ((contDiff_const.sub (h2.div_const K)).mul contDiff_const)))
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      p.2 * (((1 / 2 : ℝ) * F + Φ) * (1 - p.2 / K) -
        ((1 - p.1) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ))) :=
    h2.mul ((contDiff_const.mul (contDiff_const.sub (h2.div_const K))).sub
      ((((contDiff_const.sub h1).pow 2).mul contDiff_const).add contDiff_const))
  exact hg.prodMk hf

/-- Disproof of the Appendix 2 unnumbered bracket identity (`Subnullclines.tex`, lines 1213–1216):
the background mortality term `Ψ` enters with `- Ψ / (0.5 F + Φ) * F`, not `+ Ψ / (0.5 F + Φ) * F`,
so the paper's identity fails for all `F > 0`, `Φ ≥ 0`, and `Ψ ≠ 0`. -/
theorem appendix2_bracket_identity_counterexample {F d Φ Ψ qd : ℝ}
    (hF : 0 < F) (hΦ : 0 ≤ Φ) (hΨ : Ψ ≠ 0) :
    ((1 - qd) * d - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ) * F) ≠
      (1 - qd) * d * (1 - (1 - qd) * (((1 / 2 : ℝ) * F) / ((1 / 2 : ℝ) * F + Φ))) +
        Ψ / ((1 / 2 : ℝ) * F + Φ) * F := by
  have hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0 := by linarith
  have h2 : F + Φ * 2 ≠ 0 := by linarith
  intro heq
  have hdiff : 2 * Ψ * F / ((1 / 2 : ℝ) * F + Φ) = 0 := by
    have hsub := congrArg (· - ((1 - qd) * d -
      ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ) * F)) heq
    rw [sub_self] at hsub
    convert hsub.symm using 1
    field_simp [hFΦ, h2]
    ring
  rcases div_eq_zero_iff.mp hdiff with hnum | hden
  · have htwo : (2 : ℝ) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp hnum with h2Ψ | hF0
    · exact hΨ ((mul_eq_zero.mp h2Ψ).resolve_left htwo)
    · exact hF.ne' hF0
  · exact hFΦ hden

/-- Counterexample to the Appendix 2 claim that `\eqref{stab}` is always nonnegative: at the
Section 4.2 vital rates `F = 1, d = 1, Φ = 0, Ψ = 65/1000` with `K = 100` and `q_d = 1/10`,
the density nullcline lies strictly in `(0, K)` (`n = 6`) while `g(q_d, \tilde{n}(q_d)) < 0`. -/
theorem appendix2_stab_not_always_pos :
    let n := hdDensNullcline 1 1 0 (65 / 1000) 100 (1 / 10)
    0 < n ∧ n < 100 ∧ hdFreqRHS 1 1 100 (1 / 10) n < 0 := by
  intro n
  dsimp only [n]
  rw [hdFreqRHS_apply, hdDensNullcline_apply]
  norm_num

/-! ### 4. Repaired Density-Nullcline Sign Identity and General Stability Theorems -/

private lemma hdFreqRHS_on_densNullcline_bracket {F d Φ Ψ K qd : ℝ}
    (hK : K ≠ 0) :
    hdFreqRHS F d K qd (hdDensNullcline F d Φ Ψ K qd) =
      (1 / 2 : ℝ) * qd * (1 - qd) *
        ((1 - qd) * d * (1 - (1 - qd) * (((1 / 2 : ℝ) * F) / ((1 / 2 : ℝ) * F + Φ))) -
          Ψ / ((1 / 2 : ℝ) * F + Φ) * F) := by
  rw [hdFreqRHS_apply, hdDensNullcline_apply, mul_div_cancel_right₀ _ hK, sub_sub_cancel]
  ring

/-- Repaired Appendix 2 formula and exact factorization of `g(q_d, \tilde{n}(q_d))` along the
density nullcline. -/
theorem hdFreqRHS_on_densNullcline_eq {F d Φ Ψ K qd : ℝ}
    (hF : F ≠ 0) (hd : d ≠ 0) (hK : K ≠ 0) (hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0)
    (hΔ : 0 ≤ hdDiscriminant F d Φ Ψ) :
    hdFreqRHS F d K qd (hdDensNullcline F d Φ Ψ K qd) =
        (1 / 2 : ℝ) * qd * (1 - qd) *
          ((1 - qd) * d * (1 - (1 - qd) * (((1 / 2 : ℝ) * F) / ((1 / 2 : ℝ) * F + Φ))) -
            Ψ / ((1 / 2 : ℝ) * F + Φ) * F) ∧
      hdFreqRHS F d K qd (hdDensNullcline F d Φ Ψ K qd) =
        -(1 / 4 : ℝ) * qd * (1 - qd) * (F * d / ((1 / 2 : ℝ) * F + Φ)) *
          (qd - hdRestFreqMinus F d Φ Ψ) * (qd - hdRestFreqPlus F d Φ Ψ) := by
  refine ⟨hdFreqRHS_on_densNullcline_bracket hK, ?_⟩
  rw [hdFreqRHS_on_densNullcline_bracket hK, hdRestFreqMinus_apply, hdRestFreqPlus_apply]
  have hsq : Real.sqrt (hdDiscriminant F d Φ Ψ) ^ 2 = hdDiscriminant F d Φ Ψ := Real.sq_sqrt hΔ
  have hΔ_def : hdDiscriminant F d Φ Ψ = (Φ - (1 / 2 : ℝ) * F) ^ 2 - 2 * F * (F * Ψ / d - Φ) :=
    hdDiscriminant_apply F d Φ Ψ
  have hquad :
      (qd - ((1 / 2 : ℝ) - (Φ + Real.sqrt (hdDiscriminant F d Φ Ψ)) / F)) *
        (qd - ((1 / 2 : ℝ) - (Φ - Real.sqrt (hdDiscriminant F d Φ Ψ)) / F)) =
      qd ^ 2 + (2 * Φ / F - 1) * qd + (2 * Ψ / d - 2 * Φ / F) := by
    have hmul : (qd - ((1 / 2 : ℝ) - (Φ + Real.sqrt (hdDiscriminant F d Φ Ψ)) / F)) *
        (qd - ((1 / 2 : ℝ) - (Φ - Real.sqrt (hdDiscriminant F d Φ Ψ)) / F)) =
        (qd - (1 / 2 : ℝ) + Φ / F) ^ 2 - Real.sqrt (hdDiscriminant F d Φ Ψ) ^ 2 / F ^ 2 := by
      ring
    rw [hmul, hsq, hΔ_def]
    field_simp [hF, hd]
    ring
  rw [mul_assoc (-(1 / 4 : ℝ) * qd * (1 - qd) * (F * d / ((1 / 2 : ℝ) * F + Φ))), hquad]
  refine mul_right_cancel₀ hFΦ ?_
  have hL1 : ((1 / 2 : ℝ) * F / ((1 / 2 : ℝ) * F + Φ)) * ((1 / 2 : ℝ) * F + Φ) =
      (1 / 2 : ℝ) * F := div_mul_cancel₀ _ hFΦ
  have hL2 : Ψ / ((1 / 2 : ℝ) * F + Φ) * F * ((1 / 2 : ℝ) * F + Φ) = Ψ * F := by
    rw [mul_right_comm, div_mul_cancel₀ _ hFΦ]
  have hR1 : F * d / ((1 / 2 : ℝ) * F + Φ) * ((1 / 2 : ℝ) * F + Φ) = F * d :=
    div_mul_cancel₀ _ hFΦ
  calc (1 / 2 : ℝ) * qd * (1 - qd) *
        ((1 - qd) * d * (1 - (1 - qd) * (((1 / 2 : ℝ) * F) / ((1 / 2 : ℝ) * F + Φ))) -
          Ψ / ((1 / 2 : ℝ) * F + Φ) * F) * ((1 / 2 : ℝ) * F + Φ)
      = (1 / 2 : ℝ) * qd * (1 - qd) *
          ((1 - qd) * d * (((1 / 2 : ℝ) * F + Φ) -
            (1 - qd) * ((1 / 2 : ℝ) * F / ((1 / 2 : ℝ) * F + Φ) * ((1 / 2 : ℝ) * F + Φ))) -
            Ψ / ((1 / 2 : ℝ) * F + Φ) * F * ((1 / 2 : ℝ) * F + Φ)) := by ring
    _ = (1 / 2 : ℝ) * qd * (1 - qd) *
          ((1 - qd) * d * (((1 / 2 : ℝ) * F + Φ) - (1 - qd) * ((1 / 2 : ℝ) * F)) -
            Ψ * F) := by rw [hL1, hL2]
    _ = -(1 / 4 : ℝ) * qd * (1 - qd) * (F * d) *
          (qd ^ 2 + (2 * Φ / F - 1) * qd + (2 * Ψ / d - 2 * Φ / F)) := by
        field_simp [hF, hd]; ring
    _ = -(1 / 4 : ℝ) * qd * (1 - qd) * (F * d / ((1 / 2 : ℝ) * F + Φ) * ((1 / 2 : ℝ) * F + Φ)) *
          (qd ^ 2 + (2 * Φ / F - 1) * qd + (2 * Ψ / d - 2 * Φ / F)) := by rw [hR1]
    _ = -(1 / 4 : ℝ) * qd * (1 - qd) * (F * d / ((1 / 2 : ℝ) * F + Φ)) *
          (qd ^ 2 + (2 * Φ / F - 1) * qd + (2 * Ψ / d - 2 * Φ / F)) *
          ((1 / 2 : ℝ) * F + Φ) := by ring

/-- Along the positive density nullcline for `q_d ∈ (0, 1)`, `g(q_d, \tilde{n}(q_d)) > 0` holds
precisely on `(\hat{q}_d, \check{q}_d)`. -/
theorem hdFreqRHS_on_densNullcline_pos_iff {F d Φ Ψ K qd : ℝ}
    (hF : 0 < F) (hd : 0 < d) (hK : 0 < K) (hΦ : 0 ≤ Φ)
    (hΔ : 0 < hdDiscriminant F d Φ Ψ) (hqd : qd ∈ Set.Ioo 0 1) :
    0 < hdFreqRHS F d K qd (hdDensNullcline F d Φ Ψ K qd) ↔
      hdRestFreqMinus F d Φ Ψ < qd ∧ qd < hdRestFreqPlus F d Φ Ψ := by
  have hFΦ : 0 < (1 / 2 : ℝ) * F + Φ := by linarith
  rw [(hdFreqRHS_on_densNullcline_eq hF.ne' hd.ne' hK.ne' hFΦ.ne' hΔ.le).2]
  have hpref : 0 < (1 / 4 : ℝ) * qd * (1 - qd) * (F * d / ((1 / 2 : ℝ) * F + Φ)) := by
    have hq0 : 0 < qd := hqd.1
    have hq1 : 0 < 1 - qd := sub_pos.mpr hqd.2
    positivity
  have hord : hdRestFreqMinus F d Φ Ψ < hdRestFreqPlus F d Φ Ψ := by
    rw [hdRestFreqMinus_apply, hdRestFreqPlus_apply]
    have hs : 0 < Real.sqrt (hdDiscriminant F d Φ Ψ) := Real.sqrt_pos.mpr hΔ
    have hdiv : 0 < 2 * Real.sqrt (hdDiscriminant F d Φ Ψ) / F := by positivity
    linarith [show (1 / 2 : ℝ) - (Φ - Real.sqrt (hdDiscriminant F d Φ Ψ)) / F -
        ((1 / 2 : ℝ) - (Φ + Real.sqrt (hdDiscriminant F d Φ Ψ)) / F) =
        2 * Real.sqrt (hdDiscriminant F d Φ Ψ) / F by ring]
  have hsplit : -(1 / 4 : ℝ) * qd * (1 - qd) * (F * d / ((1 / 2 : ℝ) * F + Φ)) *
      (qd - hdRestFreqMinus F d Φ Ψ) * (qd - hdRestFreqPlus F d Φ Ψ) =
      -((1 / 4 : ℝ) * qd * (1 - qd) * (F * d / ((1 / 2 : ℝ) * F + Φ)) *
        ((qd - hdRestFreqMinus F d Φ Ψ) * (qd - hdRestFreqPlus F d Φ Ψ))) := by
    ring
  rw [hsplit, neg_pos]
  constructor
  · intro hmul
    have hneg : (qd - hdRestFreqMinus F d Φ Ψ) * (qd - hdRestFreqPlus F d Φ Ψ) < 0 := by
      nlinarith
    rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨hm, hp⟩
    exact mul_neg_of_pos_of_neg hpref (mul_neg_of_pos_of_neg (sub_pos.mpr hm) (sub_neg.mpr hp))

private lemma hdJacobian_at_nullcline_inter {F d Φ Ψ K qd n : ℝ}
    (hd : d ≠ 0) (hK : K ≠ 0) (hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0)
    (hq : hdFreqNullcline F d K n = qd) (hn : n = hdDensNullcline F d Φ Ψ K qd) :
    let J := hdJacobian F d Φ Ψ K qd n
    J 0 0 = -(1 / 2 : ℝ) * qd * (1 - qd) * d ∧
      J 0 1 = (1 / 2 : ℝ) * qd * (1 - qd) * (F / K) ∧
      J 1 0 = n * (1 - qd) * d ∧
      J 1 1 = -n * ((1 / 2 : ℝ) * F + Φ) / K := by
  have hq0 : (1 - qd) * d - (1 - n / K) * F = 0 := by
    rw [hdFreqNullcline_apply] at hq
    rw [← hq, sub_sub_cancel, mul_assoc, div_mul_cancel₀ _ hd, sub_self]
  have hn0 : ((1 / 2 : ℝ) * F + Φ) * (1 - n / K) -
      ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) = 0 := by
    rw [hn, hdDensNullcline_apply, mul_div_cancel_right₀ _ hK, sub_sub_cancel,
      mul_div_cancel₀ _ hFΦ, sub_self]
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp only [hdJacobian_apply_zero_zero, hq0]
    ring
  · simp only [hdJacobian_apply_one_one]
    rw [show ((1 / 2 : ℝ) * F + Φ) * (1 - 2 * n / K) -
        ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) =
        (((1 / 2 : ℝ) * F + Φ) * (1 - n / K) -
          ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ)) - n * ((1 / 2 : ℝ) * F + Φ) / K by ring,
      hn0, zero_sub]
    ring

/-- Negative Jacobian trace at `(hdRestFreqPlus, hdRestDensPlus)`. -/
theorem hdJacobian_restPlus_trace_neg {F d Φ Ψ K : ℝ}
    (hF : 0 < F) (hd : 0 < d) (hK : 0 < K) (hΦ : 0 ≤ Φ) (hΔ : 0 ≤ hdDiscriminant F d Φ Ψ)
    (hq0 : 0 < hdRestFreqPlus F d Φ Ψ) (hq1 : hdRestFreqPlus F d Φ Ψ < 1)
    (hn0 : 0 < hdRestDensPlus F d Φ Ψ K) :
    (hdJacobian F d Φ Ψ K (hdRestFreqPlus F d Φ Ψ) (hdRestDensPlus F d Φ Ψ K)).trace < 0 := by
  have hFΦ : 0 < (1 / 2 : ℝ) * F + Φ := by linarith
  obtain ⟨h00, _, _, h11⟩ := hdJacobian_at_nullcline_inter hd.ne' hK.ne' hFΦ.ne'
    (hdFreqNullcline_restPlus_eq hF.ne' hd.ne' hK.ne' hFΦ.ne' hΔ)
    (hdRestDensPlus_apply F d Φ Ψ K)
  rw [Matrix.trace_fin_two, h00, h11]
  have hq1' : 0 < 1 - hdRestFreqPlus F d Φ Ψ := sub_pos.mpr hq1
  rw [show -(1 / 2 : ℝ) * hdRestFreqPlus F d Φ Ψ * (1 - hdRestFreqPlus F d Φ Ψ) * d +
      -hdRestDensPlus F d Φ Ψ K * ((1 / 2 : ℝ) * F + Φ) / K =
      -((1 / 2 : ℝ) * hdRestFreqPlus F d Φ Ψ * (1 - hdRestFreqPlus F d Φ Ψ) * d +
        hdRestDensPlus F d Φ Ψ K * ((1 / 2 : ℝ) * F + Φ) / K) by ring, neg_lt_zero]
  positivity

/-- Positive Jacobian determinant at `(hdRestFreqPlus, hdRestDensPlus)`. -/
theorem hdJacobian_restPlus_det_pos {F d Φ Ψ K : ℝ}
    (hF : 0 < F) (hd : 0 < d) (hK : 0 < K) (hΦ : 0 ≤ Φ) (hΔ : 0 < hdDiscriminant F d Φ Ψ)
    (hq0 : 0 < hdRestFreqPlus F d Φ Ψ) (hq1 : hdRestFreqPlus F d Φ Ψ < 1)
    (hn0 : 0 < hdRestDensPlus F d Φ Ψ K) :
    0 < (hdJacobian F d Φ Ψ K (hdRestFreqPlus F d Φ Ψ) (hdRestDensPlus F d Φ Ψ K)).det := by
  have hFΦ : 0 < (1 / 2 : ℝ) * F + Φ := by linarith
  obtain ⟨h00, h01, h10, h11⟩ := hdJacobian_at_nullcline_inter hd.ne' hK.ne' hFΦ.ne'
    (hdFreqNullcline_restPlus_eq hF.ne' hd.ne' hK.ne' hFΦ.ne' hΔ.le)
    (hdRestDensPlus_apply F d Φ Ψ K)
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  have hq1' : 0 < 1 - hdRestFreqPlus F d Φ Ψ := sub_pos.mpr hq1
  have hs : 0 < Real.sqrt (hdDiscriminant F d Φ Ψ) := Real.sqrt_pos.mpr hΔ
  have hfac : (1 / 2 : ℝ) * F + Φ - (1 - hdRestFreqPlus F d Φ Ψ) * F =
      Real.sqrt (hdDiscriminant F d Φ Ψ) := by
    rw [hdRestFreqPlus_apply]
    field_simp [hF.ne']
    ring
  have hdet :
      -(1 / 2 : ℝ) * hdRestFreqPlus F d Φ Ψ * (1 - hdRestFreqPlus F d Φ Ψ) * d *
          (-hdRestDensPlus F d Φ Ψ K * ((1 / 2 : ℝ) * F + Φ) / K) -
        (1 / 2 : ℝ) * hdRestFreqPlus F d Φ Ψ * (1 - hdRestFreqPlus F d Φ Ψ) * (F / K) *
          (hdRestDensPlus F d Φ Ψ K * (1 - hdRestFreqPlus F d Φ Ψ) * d) =
      (1 / 2 : ℝ) * hdRestFreqPlus F d Φ Ψ * (1 - hdRestFreqPlus F d Φ Ψ) *
        hdRestDensPlus F d Φ Ψ K * d / K *
        ((1 / 2 : ℝ) * F + Φ - (1 - hdRestFreqPlus F d Φ Ψ) * F) := by
    ring
  rw [hdet, hfac]
  positivity

/-- Repaired stability theorem: whenever `(hdRestFreqPlus, hdRestDensPlus)` lies in the interior
`(0, 1) × (0, ∞)` and `Δ > 0`, it is locally asymptotically stable. -/
theorem hdRestPlus_locallyAsymptoticallyStable {F d Φ Ψ K : ℝ}
    (hF : 0 < F) (hd : 0 < d) (hK : 0 < K) (hΦ : 0 ≤ Φ) (hΔ : 0 < hdDiscriminant F d Φ Ψ)
    (hq0 : 0 < hdRestFreqPlus F d Φ Ψ) (hq1 : hdRestFreqPlus F d Φ Ψ < 1)
    (hn0 : 0 < hdRestDensPlus F d Φ Ψ K) :
    ODE.IsLocallyAsymptoticallyStable (hdVecField F d Φ Ψ K)
      (hdRestFreqPlus F d Φ Ψ, hdRestDensPlus F d Φ Ψ K) :=
  have hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0 := by linarith
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (hdVecField_restPlus_eq_zero hF.ne' hd.ne' hK.ne' hFΦ hΔ.le)
    (hdVecField_hasFDerivAt F d Φ Ψ K _ _)
    (hdJacobian_restPlus_trace_neg hF hd hK hΦ hΔ.le hq0 hq1 hn0)
    (hdJacobian_restPlus_det_pos hF hd hK hΦ hΔ hq0 hq1 hn0)

/-- Negative Jacobian determinant at `(hdRestFreqMinus, hdRestDensMinus)`. -/
theorem hdJacobian_restMinus_det_neg {F d Φ Ψ K : ℝ}
    (hF : 0 < F) (hd : 0 < d) (hK : 0 < K) (hΦ : 0 ≤ Φ) (hΔ : 0 < hdDiscriminant F d Φ Ψ)
    (hq0 : 0 < hdRestFreqMinus F d Φ Ψ) (hq1 : hdRestFreqMinus F d Φ Ψ < 1)
    (hn0 : 0 < hdRestDensMinus F d Φ Ψ K) :
    (hdJacobian F d Φ Ψ K (hdRestFreqMinus F d Φ Ψ) (hdRestDensMinus F d Φ Ψ K)).det < 0 := by
  have hFΦ : 0 < (1 / 2 : ℝ) * F + Φ := by linarith
  obtain ⟨h00, h01, h10, h11⟩ := hdJacobian_at_nullcline_inter hd.ne' hK.ne' hFΦ.ne'
    (hdFreqNullcline_restMinus_eq hF.ne' hd.ne' hK.ne' hFΦ.ne' hΔ.le)
    (hdRestDensMinus_apply F d Φ Ψ K)
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  have hq1' : 0 < 1 - hdRestFreqMinus F d Φ Ψ := sub_pos.mpr hq1
  have hs : 0 < Real.sqrt (hdDiscriminant F d Φ Ψ) := Real.sqrt_pos.mpr hΔ
  have hfac : (1 / 2 : ℝ) * F + Φ - (1 - hdRestFreqMinus F d Φ Ψ) * F =
      -Real.sqrt (hdDiscriminant F d Φ Ψ) := by
    rw [hdRestFreqMinus_apply]
    field_simp [hF.ne']
    ring
  have hdet :
      -(1 / 2 : ℝ) * hdRestFreqMinus F d Φ Ψ * (1 - hdRestFreqMinus F d Φ Ψ) * d *
          (-hdRestDensMinus F d Φ Ψ K * ((1 / 2 : ℝ) * F + Φ) / K) -
        (1 / 2 : ℝ) * hdRestFreqMinus F d Φ Ψ * (1 - hdRestFreqMinus F d Φ Ψ) * (F / K) *
          (hdRestDensMinus F d Φ Ψ K * (1 - hdRestFreqMinus F d Φ Ψ) * d) =
      -((1 / 2 : ℝ) * hdRestFreqMinus F d Φ Ψ * (1 - hdRestFreqMinus F d Φ Ψ) *
        hdRestDensMinus F d Φ Ψ K * d / K *
        (-((1 / 2 : ℝ) * F + Φ - (1 - hdRestFreqMinus F d Φ Ψ) * F))) := by
    ring
  rw [hdet, hfac, neg_neg, neg_lt_zero]
  positivity

/-- Repaired instability theorem: whenever `(hdRestFreqMinus, hdRestDensMinus)` lies in the
interior `(0, 1) × (0, ∞)` and `Δ > 0`, it is a saddle point and not Lyapunov stable. -/
theorem hdRestMinus_not_lyapunovStable {F d Φ Ψ K : ℝ}
    (hF : 0 < F) (hd : 0 < d) (hK : 0 < K) (hΦ : 0 ≤ Φ) (hΔ : 0 < hdDiscriminant F d Φ Ψ)
    (hq0 : 0 < hdRestFreqMinus F d Φ Ψ) (hq1 : hdRestFreqMinus F d Φ Ψ < 1)
    (hn0 : 0 < hdRestDensMinus F d Φ Ψ K) :
    ¬ ODE.IsLyapunovStable (hdVecField F d Φ Ψ K)
      (hdRestFreqMinus F d Φ Ψ, hdRestDensMinus F d Φ Ψ K) :=
  have hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0 := by linarith
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (hdVecField_restMinus_eq_zero hF.ne' hd.ne' hK.ne' hFΦ hΔ.le)
    (hdVecField_contDiff F d Φ Ψ K).contDiffAt
    (hdVecField_hasFDerivAt F d Φ Ψ K _ _)
    (hdJacobian_restMinus_det_neg hF hd hK hΦ hΔ hq0 hq1 hn0)

private lemma fig9_discriminant_eq :
    hdDiscriminant 1 1 0 (65 / 1000) = 3 / 25 := by
  rw [hdDiscriminant_apply]
  norm_num

private lemma fig9_sqrt_lt_half :
    Real.sqrt (hdDiscriminant 1 1 0 (65 / 1000)) < 1 / 2 := by
  rw [fig9_discriminant_eq]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Counterexample refuting the Appendix 2 stability claim for `(\hat{q}_d, \hat{n})` at the
Section 4.2 vital rates `F = 1, d = 1, Φ = 0, Ψ = 65/1000` with `K = 100`. -/
theorem hat_restPoint_unstable_counterexample :
    ¬ ODE.IsLyapunovStable (hdVecField 1 1 0 (65 / 1000) 100)
      (hdRestFreqMinus 1 1 0 (65 / 1000), hdRestDensMinus 1 1 0 (65 / 1000) 100) := by
  have hΔ : 0 < hdDiscriminant 1 1 0 (65 / 1000) := by rw [fig9_discriminant_eq]; norm_num
  have hs0 : 0 < Real.sqrt (hdDiscriminant 1 1 0 (65 / 1000)) := Real.sqrt_pos.mpr hΔ
  have hslt : Real.sqrt (hdDiscriminant 1 1 0 (65 / 1000)) < 1 / 2 := fig9_sqrt_lt_half
  have hq0 : 0 < hdRestFreqMinus 1 1 0 (65 / 1000) := by
    rw [hdRestFreqMinus_apply]; linarith
  have hq1 : hdRestFreqMinus 1 1 0 (65 / 1000) < 1 := by
    rw [hdRestFreqMinus_apply]; linarith
  have hn0 : 0 < hdRestDensMinus 1 1 0 (65 / 1000) 100 := by
    have heq := hdFreqNullcline_restMinus_eq (F := 1) (d := 1) (Φ := 0) (Ψ := 65 / 1000) (K := 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hΔ.le
    rw [hdFreqNullcline_apply] at heq
    linarith [show hdRestDensMinus 1 1 0 (65 / 1000) 100 / 100 =
        hdRestFreqMinus 1 1 0 (65 / 1000) by linarith]
  exact hdRestMinus_not_lyapunovStable (by norm_num) (by norm_num) (by norm_num) le_rfl hΔ
    hq0 hq1 hn0

/-- Counterexample refuting the Section 3.1 / Appendix 2 instability claim for
`(\check{q}_d, \check{n})` at `F = 1, d = 1, Φ = 0, Ψ = 65/1000, K = 100`. -/
theorem check_restPoint_stable_counterexample :
    ODE.IsLocallyAsymptoticallyStable (hdVecField 1 1 0 (65 / 1000) 100)
      (hdRestFreqPlus 1 1 0 (65 / 1000), hdRestDensPlus 1 1 0 (65 / 1000) 100) := by
  have hΔ : 0 < hdDiscriminant 1 1 0 (65 / 1000) := by rw [fig9_discriminant_eq]; norm_num
  have hs0 : 0 < Real.sqrt (hdDiscriminant 1 1 0 (65 / 1000)) := Real.sqrt_pos.mpr hΔ
  have hslt : Real.sqrt (hdDiscriminant 1 1 0 (65 / 1000)) < 1 / 2 := fig9_sqrt_lt_half
  have hq0 : 0 < hdRestFreqPlus 1 1 0 (65 / 1000) := by
    rw [hdRestFreqPlus_apply]; linarith
  have hq1 : hdRestFreqPlus 1 1 0 (65 / 1000) < 1 := by
    rw [hdRestFreqPlus_apply]; linarith
  have hn0 : 0 < hdRestDensPlus 1 1 0 (65 / 1000) 100 := by
    have heq := hdFreqNullcline_restPlus_eq (F := 1) (d := 1) (Φ := 0) (Ψ := 65 / 1000) (K := 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hΔ.le
    rw [hdFreqNullcline_apply] at heq
    linarith [show hdRestDensPlus 1 1 0 (65 / 1000) 100 / 100 =
        hdRestFreqPlus 1 1 0 (65 / 1000) by linarith]
  exact hdRestPlus_locallyAsymptoticallyStable (by norm_num) (by norm_num) (by norm_num) le_rfl hΔ
    hq0 hq1 hn0

end Papers.arxiv_2606_07372
