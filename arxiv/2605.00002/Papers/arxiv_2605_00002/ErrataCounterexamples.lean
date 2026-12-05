module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Vajahat Karim Khan, Vijendra Kumar Varshney, and Md. Kalimuddin
Ahmad, "Fixed-Time Convergence of Time-Varying Neurodynamic Systems for Mixed
Variational Inequalities", arXiv:2605.00002 (v1),
https://arxiv.org/abs/2605.00002. Original paper copyright (c) 2026 Vajahat Karim
Khan, Vijendra Kumar Varshney, and Md. Kalimuddin Ahmad, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_00002.Applications
public import Papers.arxiv_2605_00002.Examples

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Formalization Notes Counterexamples for `arXiv:2605.00002v1`

Formal counterexamples on canonical Hilbert and Euclidean carriers satisfying all assumptions of
`arXiv:2605.00002v1` demonstrating the six source discrepancies documented in
`README.md#formalization-notes`:

* **E1 (`erratum_thmFT_robust_counterexample`)**: Theorem `\ref{thmFT-robust}` (`main.tex:576–609`)
  claims fixed-time convergence under `min {u₁ / Λ^(1 - ρ₁), u₂ + u₃ * ‖φ(w)‖^ρ₂} > q`, omitting
  the `(1 - Ξ)` and `(1 - Ξ)^ρ₂` factors and using the unguarded `u₃ * ‖φ(w)‖^ρ₂` term. On `H = ℝ`
  with `Ω = Set.univ`, `Ψ = 0`, `Υ = id`, `μ = 1/100`, `ρ₁ = 1/2`, `ρ₂ = 3/2`, `u₁ = 200`, `u₂ = 1`,
  `u₃ = 1`, `q = 17/20`, and `D(w) = (17/20) w`, all stated conditions of `\ref{thmFT-robust}`
  hold while a nonzero constant equilibrium `w(t) = w_eq ≥ 10⁴` solves `\eqref{OD3-D}` without
  converging to `0`.
* **E2 (`erratum_thmFT_step_counterexample`, `erratum_croFT_upper_N2_counterexample`)**: the
  intermediate inequality in `main.tex:468` fails for large residuals, and the resulting upper
  endpoint `N₂ = 2^p₂ (1 - Ξ)^ρ₂ (β₂ + β₃ ‖φ(w(0))‖^ρ₂)` in Corollary `\ref{croFT}`
  (`main.tex:529–531`) yields a settling-time bound strictly smaller than the exact hitting time of
  a smooth `FXT-PDM` trajectory.
* **E3 (`erratum_cop_lemma_nonconvex_counterexample`)**: the Section 4.1 COP lemma
  (`main.tex:740–767`) omits convexity of `h`; `h(w) = -Real.cos w` at `w* = Real.pi` is an
  equilibrium of `\eqref{ODfpgdm}` without minimizing `h`.
* **E4 (`erratum_mop_lemma_counterexample`)**: Lemma `\ref{MOPlemm}` (`main.tex:799–814`) states
  `w* ∈ Sol(Υ, Ω)` iff `min_w sup_y M(w, y) = max_y inf_w M(w, y) = 0`, omitting `w*` on the
  right-hand side; on `H = ℝ`, `Ω = Icc (-1) 1`, `Ψ = 0`, `Υ = id`, the minimax and maximin both
  equal `0` while `w* = 1 ∉ Sol(id, Icc (-1) 1)`.
* **E5 (`erratum_example1_mu_counterexample`)**: in Section 5, Example 1 (`main.tex:897`), the
  parameter `μ = 0.5` violates Assumption `(A3)` (`μ * L^2 < 2 * ζ`) for every valid `(ζ, L)` of
  `Papers.arxiv_2605_00002.ex1Upsilon` on `Papers.arxiv_2605_00002.ex1Constraint`.
* **E6 (`erratum_remark1_uniqueness_counterexample`, `erratum_lemE25_off_domain_counterexample`)**:
  Remark 1 (`main.tex:190`) attributes uniqueness to `(A2)` instead of `(A1)`, and Lemma
  `\ref{lemE2.5}` (`main.tex:300`) assumes `(A2)` only on `Ω` while asserting bounds for all
  `w ∈ ℝ^l`.
-/

@[expose] public section

open Filter MeasureTheory PaperLib Set Topology
open scoped ENNReal NNReal RealInnerProductSpace intervalIntegral

namespace Papers.arxiv_2605_00002

/-! ### Helper Lemmas on `ℝ` -/

section RealHelpers

private lemma convex_epigraph_zero_real :
    Convex ℝ {p : ℝ × ℝ | (0 : ℝ → EReal) p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb _
  simp only [mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

private lemma mviProx_univ_zero (μ v : ℝ) (hμ : 0 < μ) :
    mviProx (Set.univ : Set ℝ) (0 : ℝ → EReal) μ v = v := by
  symm
  refine (eq_mviProx_iff isClosed_univ convex_univ (fun _ ↦ EReal.zero_ne_bot)
    ⟨0, mem_univ 0, EReal.zero_ne_top⟩ convex_epigraph_zero_real
    continuous_const.lowerSemicontinuous hμ).mpr ⟨mem_univ v, EReal.zero_ne_top, fun y _ ↦ ?_⟩
  simp

private lemma mviResidual_univ_zero_id (μ w : ℝ) (hμ : 0 < μ) :
    mviResidual (Set.univ : Set ℝ) (0 : ℝ → EReal) id μ w = μ * w := by
  rw [mviResidual_def, mviOperator_def, id_eq, smul_eq_mul,
    mviProx_univ_zero μ (w - μ * w) hμ]
  ring

private lemma isVariationalInequalitySol_univ_id_zero :
    GameTheory.IsVariationalInequalitySol (Set.univ : Set ℝ) id 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨mem_univ 0, fun y _ ↦ ?_⟩
  simp

private lemma isMixedVariationalInequalitySol_univ_id_zero :
    IsMixedVariationalInequalitySol (Set.univ : Set ℝ) id (0 : ℝ → EReal) 0 :=
  isMixedVariationalInequalitySol_zero_iff.mpr isVariationalInequalitySol_univ_id_zero

private lemma id_isPsiStronglyPseudomonotone_univ :
    IsPsiStronglyPseudomonotoneOn (Set.univ : Set ℝ) 1 id (0 : ℝ → EReal) :=
  isPsiStronglyPseudomonotoneOn_of_isStronglyMonotoneOperatorOn (fun _ ↦ EReal.zero_ne_bot)
    (GameTheory.isStronglyMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ by
      simp)

private lemma id_lipschitz_univ : ∀ x y : ℝ, ‖id x - id y‖ ≤ 1 * ‖x - y‖ := by
  intro x y
  simp

end RealHelpers

/-! ### E1: Counterexample to Un-repaired `thmFT-robust` (`main.tex:576–609`) -/

section ErratumE1

/-- **E1 (`thmFT-robust`, `main.tex:576–609`)**: on `H = ℝ` with `Ω = Set.univ`, `Ψ = 0`, `Υ = id`,
`ζ = 1`, `L = 1`, `μ = 1/100`, `ρ₁ = 1/2`, `ρ₂ = 3/2`, constant gains `u₁ = 200`, `u₂ = 1`,
`u₃ = 1`, `q = 17/20`, and disturbance `D(w) = (17/20) w`, all standing hypotheses `(A1)–(A3)`,
`(A*)`, the paper's un-repaired dominance inequality `min {u₁ / Λ^(1 - ρ₁), u₂ + u₃ ‖φ‖^ρ₂} > q`,
and the divergent-integral hypotheses hold, yet a nonzero constant equilibrium `w(t) = w_eq ≥ 10⁴`
solves `\eqref{OD3-D}` without converging to `w* = 0`. -/
theorem erratum_thmFT_robust_counterexample :
    let Ω : Set ℝ := Set.univ
    let Ψ : ℝ → EReal := 0
    let Υ : ℝ → ℝ := id
    let μ : ℝ := 1 / 100
    let ζ : ℝ := 1
    let L : ℝ := 1
    let ρ₁ : ℝ := 1 / 2
    let ρ₂ : ℝ := 3 / 2
    let u₁ : ℝ → ℝ := fun _ ↦ 200
    let u₂ : ℝ → ℝ := fun _ ↦ 1
    let u₃ : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ := 17 / 20
    let D : ℝ → ℝ := fun w ↦ (17 / 20) * w
    let Ξ := xiModulus μ ζ L
    let Λ := lambdaModulus μ ζ L
    let p₁ := (1 + ρ₁) / 2
    let p₂ := (1 + ρ₂) / 2
    let Θ₁ := (2 : ℝ) ^ p₁
    let Θ₂ := (2 : ℝ) ^ p₂ * (1 - Ξ) ^ ρ₂
    IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ ∧
      (∀ x y : ℝ, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖) ∧
      μ * L ^ 2 < 2 * ζ ∧
      IsMixedVariationalInequalitySol Ω Υ Ψ 0 ∧
      (∀ x : ℝ, ‖D x‖ ≤ q * ‖x - 0‖) ∧
      (∀ t : ℝ, ∀ w : ℝ,
        q < min (u₁ t / Λ ^ (1 - ρ₁))
          (u₂ t + u₃ t * ‖mviResidual Ω Ψ Υ μ w‖ ^ ρ₂)) ∧
      (ENNReal.ofReal (1 / (Θ₂ * (p₂ - 1))) < ODE.improperWeight 0 u₂) ∧
      (ENNReal.ofReal (ODE.cumulativeWeight 0
          (fun s ↦ (1 - Ξ) * u₁ s / Λ ^ (1 - ρ₁) - q)
          (ODE.cumulativeWeightInv 0 (fun s ↦ u₂ s - q) (1 / (Θ₂ * (p₂ - 1)))) +
          1 / (Θ₁ * (1 - p₁))) <
        ODE.improperWeight 0 (fun s ↦ (1 - Ξ) * u₁ s / Λ ^ (1 - ρ₁) - q)) ∧
      (∃ w : ℝ → ℝ, ContinuousOn w (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt w (tvpnmDisturbedField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ D t (w t)) (Ici t) t) ∧
        ∀ t ≥ (0 : ℝ), (10 ^ 4 : ℝ) ≤ w t ∧ w t ≠ 0) := by
  dsimp only
  have hμ : (0 : ℝ) < 1 / 100 := by norm_num
  have hA3 : (1 / 100 : ℝ) * 1 ^ 2 < 2 * 1 := by norm_num
  set Ξ := xiModulus (1 / 100) 1 1
  set Λ := lambdaModulus (1 / 100) 1 1
  have hΛ_eq : Λ = 400 / 399 := by
    dsimp only [Λ]
    rw [lambdaModulus_def]
    norm_num
  have hΛ_sqrt : Λ ^ (1 - (1 / 2 : ℝ)) = Real.sqrt (400 / 399) := by
    rw [hΛ_eq, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hΛ_sqrt_lt : Real.sqrt (400 / 399) < 101 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hΞ_rad : 1 + 2 * (1 / 100 : ℝ) * 1 - (1 / 100 : ℝ) ^ 2 * 1 ^ 2 = 10199 / 10000 := by
    norm_num
  have hΞ_eq : Ξ = 100 / Real.sqrt 10199 := by
    dsimp only [Ξ]
    rw [xiModulus_def, hΞ_rad, Real.sqrt_div (by norm_num),
      show Real.sqrt 10000 = 100 by rw [show (10000 : ℝ) = 100 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)], one_div_div]
  have hsqrt10199_gt : (10099 / 100 : ℝ) < Real.sqrt 10199 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hΞ_lt : Ξ < 10000 / 10099 := by
    rw [hΞ_eq, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    calc (100 : ℝ) = (10000 / 10099) * (10099 / 100) := by ring
      _ < (10000 / 10099) * Real.sqrt 10199 :=
          mul_lt_mul_of_pos_left hsqrt10199_gt (by norm_num)
  have h1Ξ_gt : (99 / 10099 : ℝ) < 1 - Ξ := by linarith
  have hnet_gt : (17 / 20 : ℝ) < (1 - Ξ) * 200 / Λ ^ (1 - (1 / 2 : ℝ)) := by
    have hnum : (99 / 10099 : ℝ) * 200 < (1 - Ξ) * 200 := by linarith
    have hratio : (99 / 10099 : ℝ) * 200 / (101 / 100) <
        (1 - Ξ) * 200 / Λ ^ (1 - (1 / 2 : ℝ)) := by
      calc (99 / 10099 : ℝ) * 200 / (101 / 100)
          < ((1 - Ξ) * 200) / (101 / 100) := div_lt_div_of_pos_right hnum (by norm_num)
        _ < ((1 - Ξ) * 200) / Λ ^ (1 - (1 / 2 : ℝ)) := by
              rw [hΛ_sqrt]
              exact div_lt_div_of_pos_left (by linarith) (Real.sqrt_pos.mpr (by norm_num))
                hΛ_sqrt_lt
    have hcmp : (17 / 20 : ℝ) < (99 / 10099 : ℝ) * 200 / (101 / 100) := by norm_num
    linarith
  have hnet_const_pos : 0 < (1 - Ξ) * 200 / Λ ^ (1 - (1 / 2 : ℝ)) - 17 / 20 := by linarith
  refine ⟨id_isPsiStronglyPseudomonotone_univ, id_lipschitz_univ, hA3,
    isMixedVariationalInequalitySol_univ_id_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [Real.norm_eq_abs]
  · intro t w
    refine lt_min ?_ ?_
    · rw [hΛ_sqrt]
      calc (17 / 20 : ℝ) < 200 / (101 / 100) := by norm_num
        _ < 200 / Real.sqrt (400 / 399) :=
            div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hΛ_sqrt_lt
    · have hnn : 0 ≤ ‖mviResidual (Set.univ : Set ℝ) 0 id (1 / 100) w‖ ^ (3 / 2 : ℝ) :=
        Real.rpow_nonneg (norm_nonneg _) _
      linarith
  · rw [ODE.improperWeight_const one_pos]
    exact ENNReal.ofReal_lt_top
  · rw [ODE.improperWeight_const hnet_const_pos]
    exact ENNReal.ofReal_lt_top
  · let f : ℝ → ℝ := fun x ↦
      (17 / 20) * x - 20 * Real.sqrt x - (1 / 1000) * x ^ (3 / 2 : ℝ) - 1
    have hf_cont : ContinuousOn f (Icc (10 ^ 4) (10 ^ 6)) := by
      refine Continuous.continuousOn ?_
      refine (((continuous_const.mul continuous_id).sub
        (continuous_const.mul continuous_id.sqrt)).sub
        (continuous_const.mul
          (continuous_id.rpow_const (p := (3 / 2 : ℝ)) fun _ ↦ Or.inr (by norm_num)))).sub
        continuous_const
    have hf_lo : 0 < f (10 ^ 4) := by
      change 0 < (17 / 20 : ℝ) * 10 ^ 4 - 20 * Real.sqrt (10 ^ 4) -
        (1 / 1000) * (10 ^ 4 : ℝ) ^ (3 / 2 : ℝ) - 1
      have hsqrt : Real.sqrt (10 ^ 4 : ℝ) = 100 := by
        rw [show (10 ^ 4 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hpow : (10 ^ 4 : ℝ) ^ (3 / 2 : ℝ) = 10 ^ 6 := by
        rw [show (10 ^ 4 : ℝ) = (10 ^ 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hsqrt, hpow]
      norm_num
    have hf_hi : f (10 ^ 6) < 0 := by
      change (17 / 20 : ℝ) * 10 ^ 6 - 20 * Real.sqrt (10 ^ 6) -
        (1 / 1000) * (10 ^ 6 : ℝ) ^ (3 / 2 : ℝ) - 1 < 0
      have hsqrt : Real.sqrt (10 ^ 6 : ℝ) = 1000 := by
        rw [show (10 ^ 6 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hpow : (10 ^ 6 : ℝ) ^ (3 / 2 : ℝ) = 10 ^ 9 := by
        rw [show (10 ^ 6 : ℝ) = (10 ^ 3) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hsqrt, hpow]
      norm_num
    obtain ⟨w_eq, hw_icc, hw_zero⟩ := intermediate_value_Icc' (by norm_num : (10 ^ 4 : ℝ) ≤ 10 ^ 6)
      hf_cont ⟨hf_hi.le, hf_lo.le⟩
    have hw_pos : 0 < w_eq := lt_of_lt_of_le (by norm_num) hw_icc.1
    have hres_eq : mviResidual (Set.univ : Set ℝ) 0 id (1 / 100) w_eq = w_eq / 100 := by
      rw [mviResidual_univ_zero_id (1 / 100) w_eq hμ]
      ring
    have hres_ne : mviResidual (Set.univ : Set ℝ) 0 id (1 / 100) w_eq ≠ 0 := by
      rw [hres_eq]
      exact (div_pos hw_pos (by norm_num)).ne'
    have hnorm_res : ‖mviResidual (Set.univ : Set ℝ) 0 id (1 / 100) w_eq‖ = w_eq / 100 := by
      rw [hres_eq, Real.norm_of_nonneg (div_pos hw_pos (by norm_num)).le]
    have hfield_eq : ∀ t : ℝ,
        tvpnmDisturbedField (Set.univ : Set ℝ) 0 id (1 / 100) (1 / 2) (3 / 2)
          (fun _ ↦ 200) (fun _ ↦ 1) (fun _ ↦ 1) (fun w ↦ (17 / 20) * w) t w_eq = 0 := by
      intro t
      rw [tvpnmDisturbedField_def, tvpnmField_of_mviResidual_ne_zero hres_ne]
      rw [hnorm_res, hres_eq]
      have h1 : (w_eq / 100) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt w_eq / 10 := by
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          Real.sqrt_div hw_pos.le, show Real.sqrt 100 = 10 by
            rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have h2 : (w_eq / 100) ^ (1 - (3 / 2 : ℝ)) = 10 / Real.sqrt w_eq := by
        rw [show (1 - (3 / 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (div_pos hw_pos (by norm_num)).le, ← Real.sqrt_eq_rpow,
          Real.sqrt_div hw_pos.le, show Real.sqrt 100 = 10 by
            rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], inv_div]
      have hpow_15 : (w_eq / 100) ^ (1 / 2 : ℝ) * (w_eq / 100) = w_eq ^ (3 / 2 : ℝ) / 1000 := by
        calc (w_eq / 100) ^ (1 / 2 : ℝ) * (w_eq / 100)
            = (w_eq / 100) ^ (1 / 2 : ℝ) * (w_eq / 100) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (w_eq / 100) ^ ((1 / 2 : ℝ) + 1) :=
              (Real.rpow_add (div_pos hw_pos (by norm_num)) _ _).symm
          _ = w_eq ^ (3 / 2 : ℝ) / 100 ^ (3 / 2 : ℝ) := by
              rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
                Real.div_rpow hw_pos.le (by norm_num)]
          _ = w_eq ^ (3 / 2 : ℝ) / 1000 := by
              rw [show (100 : ℝ) ^ (3 / 2 : ℝ) = 1000 by
                rw [show (100 : ℝ) = 10 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                norm_num]
      have hsqrt_ne : Real.sqrt w_eq ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
      have h2_term : (1 : ℝ) / (w_eq / 100) ^ (1 - (3 / 2 : ℝ)) * (w_eq / 100) =
          w_eq ^ (3 / 2 : ℝ) / 1000 := by
        rw [h2, div_div_eq_mul_div, one_mul]
        calc Real.sqrt w_eq / 10 * (w_eq / 100)
            = (Real.sqrt w_eq / 10) * (w_eq / 100) := by ring
          _ = (w_eq / 100) ^ (1 / 2 : ℝ) * (w_eq / 100) := by
              rw [← Real.sqrt_eq_rpow, Real.sqrt_div hw_pos.le,
                show Real.sqrt 100 = 10 by
                  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          _ = w_eq ^ (3 / 2 : ℝ) / 1000 := hpow_15
      have h1_term : (200 : ℝ) / (w_eq / 100) ^ (1 - (1 / 2 : ℝ)) * (w_eq / 100) =
          20 * Real.sqrt w_eq := by
        rw [h1]
        have hsq : Real.sqrt w_eq * Real.sqrt w_eq = w_eq := Real.mul_self_sqrt hw_pos.le
        field_simp [hsqrt_ne]
        nlinarith [hsq]
      have h3_term : (1 : ℝ) / (w_eq / 100) * (w_eq / 100) = 1 :=
        div_mul_cancel₀ _ (div_pos hw_pos (by norm_num)).ne'
      simp only [smul_eq_mul]
      calc -(200 / (w_eq / 100) ^ (1 - (1 / 2 : ℝ))) * (w_eq / 100) -
            1 / (w_eq / 100) ^ (1 - (3 / 2 : ℝ)) * (w_eq / 100) -
            1 / (w_eq / 100) * (w_eq / 100) + 17 / 20 * w_eq
          = -(200 / (w_eq / 100) ^ (1 - (1 / 2 : ℝ)) * (w_eq / 100)) -
              1 / (w_eq / 100) ^ (1 - (3 / 2 : ℝ)) * (w_eq / 100) -
              1 / (w_eq / 100) * (w_eq / 100) + 17 / 20 * w_eq := by ring
        _ = -(20 * Real.sqrt w_eq) - w_eq ^ (3 / 2 : ℝ) / 1000 - 1 + 17 / 20 * w_eq := by
              rw [h1_term, h2_term, h3_term]
        _ = f w_eq := by dsimp only [f]; ring
        _ = 0 := hw_zero
    refine ⟨fun _ ↦ w_eq, continuousOn_const, fun t _ ↦ ?_, fun _ _ ↦ ⟨hw_icc.1, hw_pos.ne'⟩⟩
    rw [hfield_eq t]
    exact (hasDerivAt_const t w_eq).hasDerivWithinAt

end ErratumE1

/-! ### E2: Counterexamples to `thmFT` Step (`main.tex:468`) and `croFT` Upper `N₂`
(`main.tex:529–531`) -/

section ErratumE2

/-- **E2a (`thmFT` proof step, `main.tex:468`)**: on `H = ℝ`, `Ω = Set.univ`, `Ψ = 0`, `Υ = id`,
`μ = ζ = L = 1`, `ρ₁ = 1/2`, `ρ₂ = 2`, `u₁ = u₂ = 0`, `u₃ = 1`, `w* = 0`, at `w = 10` the actual
Lyapunov derivative `-(1 - Ξ) u₃ ‖w - w*‖^2 / ‖φ(w)‖` is strictly larger (less negative) than the
bound `-(1 - Ξ)^ρ₂ u₃ ‖φ(w)‖^ρ₂ ‖w - w*‖^(1 + ρ₂)` asserted in `main.tex:468`. -/
theorem erratum_thmFT_step_counterexample :
    -(1 - xiModulus 1 1 1) ^ (2 : ℝ) *
        (1 * ‖mviResidual (Set.univ : Set ℝ) 0 id 1 10‖ ^ (2 : ℝ)) *
        ‖(10 : ℝ) - 0‖ ^ (1 + (2 : ℝ)) <
      -(1 - xiModulus 1 1 1) * 1 *
        (‖(10 : ℝ) - 0‖ ^ 2 / ‖mviResidual (Set.univ : Set ℝ) 0 id 1 10‖) := by
  have hres : mviResidual (Set.univ : Set ℝ) 0 id 1 10 = 10 := by
    rw [mviResidual_univ_zero_id 1 10 one_pos, one_mul]
  have h1Ξ : 0 < 1 - xiModulus 1 1 1 := sub_pos.mpr (xiModulus_lt_one one_pos (by norm_num))
  have hΞ_eq : xiModulus 1 1 1 = 1 / Real.sqrt 2 := by
    rw [xiModulus_def]
    norm_num
  have hsqrt2 : (13 / 10 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hΞ_lt : xiModulus 1 1 1 < 10 / 13 := by
    rw [hΞ_eq, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith
  have h1Ξ_gt : (3 / 13 : ℝ) < 1 - xiModulus 1 1 1 := by linarith
  have hrhs : -(1 - xiModulus 1 1 1) * 1 * (‖(10 : ℝ) - 0‖ ^ 2 / ‖(10 : ℝ)‖) =
      -(1 - xiModulus 1 1 1) * 10 := by
    simp only [sub_zero, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), mul_one]
    ring
  have hlhs : -(1 - xiModulus 1 1 1) ^ (2 : ℝ) * (1 * ‖(10 : ℝ)‖ ^ (2 : ℝ)) *
      ‖(10 : ℝ) - 0‖ ^ (1 + (2 : ℝ)) = -(1 - xiModulus 1 1 1) ^ 2 * 10 ^ 5 := by
    simp only [sub_zero, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_two,
      one_mul, show (1 + (2 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hres, hlhs, hrhs]
  nlinarith

/-- **E2b (`croFT` upper `N₂` endpoint, `main.tex:529–531`)**: on `H = ℝ`, `Ω = Set.univ`,
`Υ = id`, `μ = ζ = L = 1`, `ρ₁ = 1/2`, `ρ₂ = 2`, `β₁ = 1000`, `β₂ = 10⁻¹⁰`, `β₃ = 1000`, with
initial state `w(0) = 10⁴`, all assumptions of Corollary `\ref{croFT}` hold and an explicit
continuous `FXT-PDM` trajectory `w : ℝ → ℝ` solves `\eqref{seqODE2}` while staying strictly positive
(`w t ≠ 0`) past the claimed upper-endpoint settling-time bound
`1 / (N₁ (1 - p₁)) + 1 / (N₂_hi (p₂ - 1)) < 0.02`. -/
theorem erratum_croFT_upper_N2_counterexample :
    let Ω : Set ℝ := Set.univ
    let Υ : ℝ → ℝ := id
    let μ : ℝ := 1
    let ζ : ℝ := 1
    let L : ℝ := 1
    let ρ₁ : ℝ := 1 / 2
    let ρ₂ : ℝ := 2
    let β₁ : ℝ := 1000
    let β₂ : ℝ := 1e-10
    let β₃ : ℝ := 1000
    let w₀ : ℝ := 10 ^ 4
    let Ξ := xiModulus μ ζ L
    let p₁ := (1 + ρ₁) / 2
    let p₂ := (1 + ρ₂) / 2
    let N₁ := (2 : ℝ) ^ p₁ * β₁ * (1 - Ξ) * ((4 * ζ - μ * L ^ 2) / (4 * ζ)) ^ (1 - ρ₁)
    let N₂_hi := (2 : ℝ) ^ p₂ * (1 - Ξ) ^ ρ₂ *
      (β₂ + β₃ * ‖fxtPdmResidual Ω ⟨0, mem_univ 0⟩ isClosed_univ.isComplete convex_univ Υ μ w₀‖ ^
        ρ₂)
    IsPsiStronglyPseudomonotoneOn Ω ζ Υ (0 : ℝ → EReal) ∧
      (∀ x y : ℝ, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖) ∧
      μ * L ^ 2 < 2 * ζ ∧
      GameTheory.IsVariationalInequalitySol Ω Υ 0 ∧
      ∃ w : ℝ → ℝ, w 0 = w₀ ∧ ContinuousOn w (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), w t ≠ 0 →
          HasDerivWithinAt w
            (fxtPdmField Ω ⟨0, mem_univ 0⟩ isClosed_univ.isComplete convex_univ Υ μ ρ₁ ρ₂
              β₁ β₂ β₃ (w t)) (Ici t) t) ∧
        ∃ t : ℝ, 1 / (N₁ * (1 - p₁)) + 1 / (N₂_hi * (p₂ - 1)) < t ∧ w t ≠ 0 := by
  dsimp only
  refine ⟨id_isPsiStronglyPseudomonotone_univ, id_lipschitz_univ, by norm_num,
    isVariationalInequalitySol_univ_id_zero, ?_⟩
  let g : ℝ → ℝ := fun s ↦ 1 / (1000 * Real.sqrt s + 1e-10 * s ^ 2 + 1000)
  let F : ℝ → ℝ := fun u ↦ ∫ s in u..(10 ^ 4 : ℝ), g s
  have hg_cont : Continuous g := by
    refine continuous_const.div ?_ fun s ↦ ?_
    · refine ((continuous_const.mul continuous_id.sqrt).add
        (continuous_const.mul (continuous_pow 2))).add continuous_const
    · positivity [Real.sqrt_nonneg s, sq_nonneg s]
  have hg_pos : ∀ s : ℝ, 0 < g s := fun s ↦ by
    dsimp only [g]
    positivity [Real.sqrt_nonneg s, sq_nonneg s]
  have hg_ge_inv : ∀ s ∈ Icc (0 : ℝ) (10 ^ 4), 1 / 120000 ≤ g s := fun s hs ↦ by
    dsimp only [g]
    have hsqrt_le : Real.sqrt s ≤ 100 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith [hs.2]⟩
    have hsq_le : s ^ 2 ≤ 10 ^ 8 := by nlinarith [hs.1, hs.2]
    have hden : 1000 * Real.sqrt s + 1e-10 * s ^ 2 + 1000 ≤ 120000 := by linarith
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity [Real.sqrt_nonneg s, sq_nonneg s])
      hden
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (-g u) u := fun u ↦ by
    have hneg : HasDerivAt (fun x ↦ ∫ s in (10 ^ 4 : ℝ)..x, g s) (g u) u :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
        (hg_cont.stronglyMeasurableAtFilter volume _) hg_cont.continuousAt
    have hfun : F = fun x ↦ -∫ s in (10 ^ 4 : ℝ)..x, g s := by
      ext x
      exact intervalIntegral.integral_symm (10 ^ 4) x
    rw [hfun]
    exact hneg.neg
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF_deriv x).continuousAt
  have hF_anti : StrictAnti F := by
    intro a b hab
    rw [← sub_pos]
    calc F a - F b
        = (∫ s in a..b, g s) + (∫ s in b..(10 ^ 4), g s) - ∫ s in b..(10 ^ 4), g s := by
            rw [intervalIntegral.integral_add_adjacent_intervals
              (hg_cont.intervalIntegrable a b) (hg_cont.intervalIntegrable b (10 ^ 4))]
      _ = ∫ s in a..b, g s := by ring
      _ > 0 := intervalIntegral.integral_pos hab hg_cont.continuousOn
            (fun s _ ↦ (hg_pos s).le) ⟨a, left_mem_Icc.mpr hab.le, hg_pos a⟩
  have hF_w0 : F (10 ^ 4) = 0 := intervalIntegral.integral_same
  set Thit := F 0
  have hThit_ge : (1 / 12 : ℝ) ≤ Thit := by
    have hint : ∫ s in (0 : ℝ)..(10 ^ 4 : ℝ), (1 / 120000 : ℝ) ≤ F 0 :=
      intervalIntegral.integral_mono_on (by norm_num)
        continuousOn_const.intervalIntegrable (hg_cont.intervalIntegrable _ _) hg_ge_inv
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    linarith
  have hF_bij : ∀ t ∈ Icc (0 : ℝ) Thit, ∃! u, u ∈ Icc (0 : ℝ) (10 ^ 4 : ℝ) ∧ F u = t := by
    intro t ht
    obtain ⟨u, hu, hut⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 10 ^ 4)
      hF_cont.continuousOn (by rwa [hF_w0])
    exact ⟨u, ⟨hu, hut⟩, fun v ⟨_, hvt⟩ ↦ hF_anti.injective (hvt.trans hut.symm)⟩
  let invF : ℝ → ℝ := fun t ↦ Classical.epsilon (fun u ↦ u ∈ Icc 0 (10 ^ 4) ∧ F u = t)
  let w : ℝ → ℝ := fun t ↦ if t ≤ Thit then invF t else 0
  have hinv_spec : ∀ t ∈ Icc (0 : ℝ) Thit, invF t ∈ Icc (0 : ℝ) (10 ^ 4 : ℝ) ∧ F (invF t) = t :=
    fun t ht ↦ Classical.epsilon_spec (hF_bij t ht).exists
  have hw_0 : w 0 = 10 ^ 4 := by
    have h0_mem : (0 : ℝ) ∈ Icc 0 Thit := ⟨le_rfl, by linarith⟩
    have hinv0 := hinv_spec 0 h0_mem
    have heq : invF 0 = 10 ^ 4 := hF_anti.injective (hinv0.2.trans hF_w0.symm)
    have hle0 : (0 : ℝ) ≤ Thit := by linarith
    simp only [w, hle0, ↓reduceIte, heq]
  have hw_Thit : invF Thit = 0 := by
    have hT_mem : Thit ∈ Icc (0 : ℝ) Thit := ⟨by linarith, le_rfl⟩
    exact hF_anti.injective (hinv_spec Thit hT_mem).2
  have hinv_anti : ∀ a b, 0 ≤ a → a < b → b ≤ Thit → invF b < invF a := by
    intro a b ha hab hb
    by_contra hle
    push Not at hle
    have hF_le := hF_anti.antitone hle
    rw [(hinv_spec a ⟨ha, hab.le.trans hb⟩).2, (hinv_spec b ⟨ha.trans hab.le, hb⟩).2] at hF_le
    linarith
  have hinv_lip : ∀ a ∈ Icc (0 : ℝ) Thit, ∀ b ∈ Icc (0 : ℝ) Thit,
      |invF a - invF b| ≤ 120000 * |a - b| := by
    intro a ha b hb
    have ha_icc := (hinv_spec a ha).1
    have hb_icc := (hinv_spec b hb).1
    rcases le_total (invF a) (invF b) with hab | hab
    · have hmono : (1 / 120000 : ℝ) * (invF b - invF a) ≤ F (invF a) - F (invF b) := by
        have hint : ∫ s in invF a..invF b, (1 / 120000 : ℝ) ≤ ∫ s in invF a..invF b, g s :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (hg_cont.intervalIntegrable _ _) fun s hs ↦ hg_ge_inv s
              ⟨ha_icc.1.trans hs.1, hs.2.trans hb_icc.2⟩
        have hdiff : F (invF a) - F (invF b) = ∫ s in invF a..invF b, g s := by
          dsimp only [F]
          have hs : (∫ s in invF a..invF b, g s) + ∫ s in invF b..10 ^ 4, g s =
              ∫ s in invF a..10 ^ 4, g s :=
            intervalIntegral.integral_add_adjacent_intervals
              (hg_cont.intervalIntegrable (invF a) (invF b))
              (hg_cont.intervalIntegrable (invF b) (10 ^ 4))
          linarith
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint
        linarith
      rw [(hinv_spec a ha).2, (hinv_spec b hb).2] at hmono
      rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      have hab_abs : a - b ≤ |a - b| := le_abs_self (a - b)
      have hmul : invF b - invF a ≤ 120000 * (a - b) := by linarith
      have hle_abs : 120000 * (a - b) ≤ 120000 * |a - b| := by linarith
      exact hmul.trans hle_abs
    · have hmono : (1 / 120000 : ℝ) * (invF a - invF b) ≤ F (invF b) - F (invF a) := by
        have hint : ∫ s in invF b..invF a, (1 / 120000 : ℝ) ≤ ∫ s in invF b..invF a, g s :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (hg_cont.intervalIntegrable _ _) fun s hs ↦ hg_ge_inv s
              ⟨hb_icc.1.trans hs.1, hs.2.trans ha_icc.2⟩
        have hdiff : F (invF b) - F (invF a) = ∫ s in invF b..invF a, g s := by
          dsimp only [F]
          have hs : (∫ s in invF b..invF a, g s) + ∫ s in invF a..10 ^ 4, g s =
              ∫ s in invF b..10 ^ 4, g s :=
            intervalIntegral.integral_add_adjacent_intervals
              (hg_cont.intervalIntegrable (invF b) (invF a))
              (hg_cont.intervalIntegrable (invF a) (10 ^ 4))
          linarith
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint
        linarith
      rw [(hinv_spec a ha).2, (hinv_spec b hb).2] at hmono
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      have hba_abs : b - a ≤ |a - b| := by
        rw [← neg_sub a b]
        exact neg_le_abs (a - b)
      have hmul : invF a - invF b ≤ 120000 * (b - a) := by linarith
      have hle_abs : 120000 * (b - a) ≤ 120000 * |a - b| := by linarith
      exact hmul.trans hle_abs
  have hw_cont : ContinuousOn w (Ici 0) := by
    have hinv_cont : ContinuousOn invF (Icc 0 Thit) := by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      refine ⟨ε / 120000, by positivity, fun s hs hst ↦ ?_⟩
      rw [Real.dist_eq] at hst ⊢
      have hle := hinv_lip s hs t ht
      nlinarith
    have hpiece : ContinuousOn w (Icc 0 Thit) :=
      hinv_cont.congr fun t ht ↦ by dsimp only [w]; split_ifs <;> [rfl; linarith [ht.2]]
    have hpiece2 : ContinuousOn w (Ici Thit) := by
      have hconst : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici Thit) := continuousOn_const
      refine hconst.congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
      · dsimp only [w]; split_ifs <;> [exact hw_Thit; rfl]
      · dsimp only [w]; split_ifs with hle <;> [linarith; rfl]
    have hcomb := hpiece.union_of_isClosed hpiece2 isClosed_Icc isClosed_Ici
    have hunion : Icc (0 : ℝ) Thit ∪ Ici Thit = Ici 0 := by
      ext t
      simp only [mem_union, mem_Icc, mem_Ici]
      constructor
      · rintro (⟨h0, _⟩ | hT)
        · exact h0
        · linarith
      · intro h0
        rcases le_or_gt t Thit with hle | hlt
        · exact Or.inl ⟨h0, hle⟩
        · exact Or.inr hlt.le
    rwa [hunion] at hcomb
  have hw_deriv : ∀ t ∈ Ici (0 : ℝ), w t ≠ 0 →
      HasDerivWithinAt w
        (fxtPdmField (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete convex_univ id 1
          (1 / 2) 2 1000 1e-10 1000 (w t)) (Ici t) t := by
    intro t ht hw_ne
    have ht_lt : t < Thit := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hw_ne
          (by dsimp only [w]; split_ifs with hle <;> [exact hw_Thit; exact absurd le_rfl hle])
      · exact hw_ne (by dsimp only [w]; split_ifs with hle <;> [linarith; rfl])
    have hw_eq_inv : w t = invF t := by dsimp only [w]; split_ifs with hle <;> [rfl; linarith]
    have hwt_pos : 0 < w t := by
      have hmem := (hinv_spec t ⟨ht, ht_lt.le⟩).1
      rw [← hw_eq_inv] at hmem
      exact lt_of_le_of_ne hmem.1 (Ne.symm hw_ne)
    have hres_eq : fxtPdmResidual (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
        convex_univ id 1 (w t) = w t := by
      rw [fxtPdmResidual_eq_mviResidual_zero ⟨0, mem_univ 0⟩ isClosed_univ convex_univ one_pos,
        mviResidual_univ_zero_id 1 (w t) one_pos, one_mul]
    have hres_ne : fxtPdmResidual (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
        convex_univ id 1 (w t) ≠ 0 := by
      rw [hres_eq]
      exact hw_ne
    have hfield_eq : fxtPdmField (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
        convex_univ id 1 (1 / 2) 2 1000 1e-10 1000 (w t) = -(1 / g (w t)) := by
      rw [show fxtPdmField (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
          convex_univ id 1 (1 / 2) 2 1000 1e-10 1000 (w t) = _ from
        fxtPdmField_def _ _ _ _ _ _ _ _ _ _ _ _]
      have hite :
          (if fxtPdmResidual (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
              convex_univ id 1 (w t) = 0 then (0 : ℝ) else
            -(1000 / ‖fxtPdmResidual (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
                convex_univ id 1 (w t)‖ ^ (1 - (1 / 2 : ℝ))) •
                fxtPdmResidual (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
                  convex_univ id 1 (w t) -
              (1e-10 / ‖fxtPdmResidual (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
                convex_univ id 1 (w t)‖ ^ (1 - (2 : ℝ))) •
                fxtPdmResidual (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
                  convex_univ id 1 (w t) -
              (1000 / ‖fxtPdmResidual (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
                convex_univ id 1 (w t)‖) •
                fxtPdmResidual (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
                  convex_univ id 1 (w t)) =
            -(1000 / ‖w t‖ ^ (1 - (1 / 2 : ℝ))) • w t -
              (1e-10 / ‖w t‖ ^ (1 - (2 : ℝ))) • w t - (1000 / ‖w t‖) • w t := by
        split_ifs with h0
        · exact absurd h0 hres_ne
        · rw [hres_eq]
      rw [hite, Real.norm_of_nonneg hwt_pos.le]
      have h1 : (w t) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt (w t) := by
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      have h2 : (w t) ^ (1 - (2 : ℝ)) = (w t)⁻¹ := by
        rw [show (1 - (2 : ℝ)) = -(1 : ℝ) by norm_num, Real.rpow_neg hwt_pos.le, Real.rpow_one]
      have hsqrt_ne : Real.sqrt (w t) ≠ 0 := (Real.sqrt_pos.mpr hwt_pos).ne'
      have hsq : Real.sqrt (w t) * Real.sqrt (w t) = w t := Real.mul_self_sqrt hwt_pos.le
      dsimp only [g]
      rw [h1, h2]
      simp only [smul_eq_mul, one_div, inv_inv]
      field_simp [hsqrt_ne, hwt_pos.ne']
      nlinarith [hsq]
    rw [hfield_eq, hasDerivWithinAt_iff_tendsto_slope]
    have hslope_F : Tendsto (fun u ↦ slope F (invF t) u) (𝓝[≠] (invF t)) (𝓝 (-g (invF t))) :=
      hasDerivAt_iff_tendsto_slope.mp (hF_deriv (invF t))
    have hcomp_F : Tendsto (fun s ↦ slope F (invF t) (w s)) (𝓝[Ioi t] t) (𝓝 (-g (invF t))) := by
      refine hslope_F.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hw_t : ContinuousWithinAt w (Ioi t) t := (hw_cont t ht).mono (Ioi_subset_Ici ht)
        change Tendsto w (𝓝[Ioi t] t) (𝓝 (invF t))
        rwa [← hw_eq_inv]
      · filter_upwards [Ioo_mem_nhdsGT ht_lt] with s hs
        have hws : w s = invF s := by dsimp only [w]; split_ifs with hle <;> [rfl; linarith [hs.2]]
        rw [mem_compl_singleton_iff, hws]
        exact (hinv_anti t s ht hs.1 hs.2.le).ne
    have hinv_slope : Tendsto (fun s ↦ (slope F (invF t) (w s))⁻¹) (𝓝[Ioi t] t)
        (𝓝 ((-g (invF t))⁻¹)) :=
      hcomp_F.inv₀ (neg_ne_zero.mpr (hg_pos (invF t)).ne')
    have hslope_eq : (fun s ↦ (slope F (invF t) (w s))⁻¹) =ᶠ[𝓝[Ioi t] t] slope w t := by
      filter_upwards [Ioo_mem_nhdsGT ht_lt] with s hs
      have hws : w s = invF s := by dsimp only [w]; split_ifs with hle <;> [rfl; linarith [hs.2]]
      have hFs : F (w s) = s := by
        rw [hws]
        exact (hinv_spec s ⟨ht.trans hs.1.le, hs.2.le⟩).2
      have hFt : F (w t) = t := by
        rw [hw_eq_inv]
        exact (hinv_spec t ⟨ht, ht_lt.le⟩).2
      rw [slope_def_field, slope_def_field, inv_div, ← hw_eq_inv, hFs, hFt]
    have hlim : Tendsto (slope w t) (𝓝[Ioi t] t) (𝓝 (-(1 / g (w t)))) := by
      have heq_lim : (-g (invF t))⁻¹ = -(1 / g (w t)) := by
        rw [hw_eq_inv, one_div, inv_neg]
      rw [← heq_lim]
      exact hinv_slope.congr' hslope_eq
    have heq_nhds : 𝓝[Ici t \ {t}] t = 𝓝[Ioi t] t := by
      rw [show Ici t \ {t} = Ioi t by ext x; simp [lt_iff_le_and_ne]]
    rwa [heq_nhds]
  refine ⟨w, hw_0, hw_cont, fun t ht hne ↦ hw_deriv t ht hne, 1 / 20, ?_, ?_⟩
  · have hΞ_eq : xiModulus 1 1 1 = 1 / Real.sqrt 2 := by
      rw [xiModulus_def]
      norm_num
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsqrt2_gt : (13 / 10 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have h1Ξ_gt : (3 / 13 : ℝ) < 1 - xiModulus 1 1 1 := by
      rw [hΞ_eq]
      have hlt : 1 / Real.sqrt 2 < 10 / 13 := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        nlinarith
      linarith
    have hres_w0 :
        ‖fxtPdmResidual (Set.univ : Set ℝ) ⟨0, mem_univ 0⟩ isClosed_univ.isComplete
          convex_univ id 1 (10 ^ 4)‖ = 10 ^ 4 := by
      rw [fxtPdmResidual_eq_mviResidual_zero ⟨0, mem_univ 0⟩ isClosed_univ convex_univ one_pos,
        mviResidual_univ_zero_id 1 (10 ^ 4) one_pos, one_mul,
        Real.norm_of_nonneg (by norm_num)]
    have hN₁_gt : (200 : ℝ) < (2 : ℝ) ^ ((1 + (1 / 2 : ℝ)) / 2) * 1000 *
        (1 - xiModulus 1 1 1) * ((4 * 1 - 1 * 1 ^ 2) / (4 * 1)) ^ (1 - (1 / 2 : ℝ)) := by
      have h2gt : (13 / 10 : ℝ) < (2 : ℝ) ^ ((1 + (1 / 2 : ℝ)) / 2) :=
        calc (13 / 10 : ℝ) < Real.sqrt 2 := hsqrt2_gt
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
        _ < (2 : ℝ) ^ ((1 + (1 / 2 : ℝ)) / 2) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
      have hpow_eq : ((4 * 1 - 1 * 1 ^ 2 : ℝ) / (4 * 1)) ^ (1 - (1 / 2 : ℝ)) =
          Real.sqrt 3 / 2 := by
        rw [show ((4 * 1 - 1 * 1 ^ 2 : ℝ) / (4 * 1)) = 3 / 4 by norm_num,
          show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have hbase_gt : (190 : ℝ) < 1000 * (1 - xiModulus 1 1 1) * (Real.sqrt 3 / 2) := by
        nlinarith
      rw [hpow_eq]
      have hprod := mul_lt_mul h2gt hbase_gt.le (by norm_num) (by positivity)
      linarith [show (2 : ℝ) ^ ((1 + (1 / 2 : ℝ)) / 2) * 1000 * (1 - xiModulus 1 1 1) *
        (Real.sqrt 3 / 2) = (2 : ℝ) ^ ((1 + (1 / 2 : ℝ)) / 2) *
        (1000 * (1 - xiModulus 1 1 1) * (Real.sqrt 3 / 2)) by ring]
    have hN₂_gt : (10 ^ 6 : ℝ) < (2 : ℝ) ^ ((1 + (2 : ℝ)) / 2) *
        (1 - xiModulus 1 1 1) ^ (2 : ℝ) * (1e-10 + 1000 * (10 ^ 4 : ℝ) ^ (2 : ℝ)) := by
      have h2gt : (2 : ℝ) < (2 : ℝ) ^ ((1 + (2 : ℝ)) / 2) :=
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ < (2 : ℝ) ^ ((1 + (2 : ℝ)) / 2) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
      have hsq_gt : (9 / 169 : ℝ) < (1 - xiModulus 1 1 1) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      have hhuge : (10 ^ 11 : ℝ) < 1e-10 + 1000 * (10 ^ 4 : ℝ) ^ (2 : ℝ) := by norm_num
      have hprod1 : (1 / 10 : ℝ) < (2 : ℝ) ^ ((1 + (2 : ℝ)) / 2) *
          (1 - xiModulus 1 1 1) ^ (2 : ℝ) := by
        have hm := mul_lt_mul h2gt hsq_gt.le (by norm_num) (by positivity)
        linarith
      have hm2 := mul_lt_mul hprod1 hhuge.le (by norm_num) (by positivity)
      linarith
    rw [hres_w0]
    have ht1 : 1 / ((2 : ℝ) ^ ((1 + (1 / 2 : ℝ)) / 2) * 1000 * (1 - xiModulus 1 1 1) *
        ((4 * 1 - 1 * 1 ^ 2) / (4 * 1)) ^ (1 - (1 / 2 : ℝ)) * (1 - (1 + (1 / 2 : ℝ)) / 2)) <
        1 / 50 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have ht2 : 1 / ((2 : ℝ) ^ ((1 + (2 : ℝ)) / 2) * (1 - xiModulus 1 1 1) ^ (2 : ℝ) *
        (1e-10 + 1000 * (10 ^ 4 : ℝ) ^ (2 : ℝ)) * ((1 + (2 : ℝ)) / 2 - 1)) < 1 / 1000 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  · have hmem : (1 / 20 : ℝ) ∈ Icc 0 Thit := ⟨by norm_num, by linarith⟩
    have hlt : (1 / 20 : ℝ) < Thit := by linarith
    have hw_val : w (1 / 20) = invF (1 / 20) := by
      dsimp only [w]
      split_ifs with hle
      · rfl
      · linarith
    rw [hw_val]
    intro heq
    have hF_eq : F (invF (1 / 20)) = 1 / 20 := (hinv_spec (1 / 20) hmem).2
    rw [heq] at hF_eq
    linarith

end ErratumE2

/-! ### E3: Section 4.1 COP Lemma Nonconvex Counterexample (`main.tex:740–767`) -/

section ErratumE3

/-- **E3 (Section 4.1 COP Lemma, `main.tex:740–767`)**: `h(w) = -Real.cos w` with `Ψ = 0` on
`H = ℝ` has Lipschitz gradient `gradH w = Real.sin w`, and `w* = Real.pi` is an equilibrium of
`TV-PGDM` `\eqref{ODfpgdm}` (`tvPgdmField = 0`) even though `h 0 = -1 < 1 = h Real.pi`. -/
theorem erratum_cop_lemma_nonconvex_counterexample :
    let h : ℝ → ℝ := fun w ↦ -Real.cos w
    let gradH : ℝ → ℝ := Real.sin
    let Ψ : ℝ → EReal := 0
    (∀ w : ℝ, HasFDerivAt h (innerSL ℝ (gradH w)) w) ∧
      (∀ x y : ℝ, ‖gradH x - gradH y‖ ≤ 1 * ‖x - y‖) ∧
      tvPgdmField Ψ gradH 1 (1 / 2) 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 Real.pi = 0 ∧
      TauCeti.erealCompositeObj h Ψ 0 < TauCeti.erealCompositeObj h Ψ Real.pi := by
  dsimp only
  refine ⟨fun w ↦ ?_, fun x y ↦ ?_, ?_, ?_⟩
  · have hderiv : HasDerivAt (fun x : ℝ ↦ -Real.cos x) (Real.sin w) w := by
      have hneg := (Real.hasDerivAt_cos w).neg
      exact hneg.congr_deriv (by ring)
    have hmatch : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.sin w) =
        innerSL ℝ (Real.sin w) := by
      ext
      simp [innerSL_apply_apply]
    exact hmatch ▸ hderiv.hasFDerivAt
  · simpa [Real.norm_eq_abs, abs_sub_comm] using Real.abs_sin_sub_sin_le x y
  · rw [tvPgdmField_def, tvpnmField_of_mviResidual_eq_zero]
    rw [mviResidual_def, mviOperator_def, Real.sin_pi, smul_zero, sub_zero,
      mviProx_univ_zero 1 Real.pi one_pos, sub_self]
  · simp only [TauCeti.erealCompositeObj_def, Pi.zero_apply, add_zero, Real.cos_zero,
      Real.cos_pi, EReal.coe_lt_coe_iff]
    norm_num

end ErratumE3

/-! ### E4: Section 4.2 `MOPlemm` Counterexample (`main.tex:799–814`) -/

section ErratumE4

/-- **E4 (`MOPlemm`, `main.tex:799–814`)**: on `H = ℝ`, `Ω = Icc (-1) 1`, `Ψ = 0`, `Υ = id`,
`Υ` is `1`-strongly monotone (hence `(A1*)`) and continuous, and
`⨅ w ∈ Ω, ⨆ y ∈ Ω, mopKernel id 0 w y = ⨆ y ∈ Ω, ⨅ w ∈ Ω, mopKernel id 0 w y = 0`, yet
`w* = 1 ∉ Sol(id, Icc (-1) 1)` since `⟪id 1, 0 - 1⟫ = -1 < 0`. -/
theorem erratum_mop_lemma_counterexample :
    let Ω : Set ℝ := Icc (-1) 1
    let Υ : ℝ → ℝ := id
    let Ψ : ℝ → EReal := 0
    let wStar : ℝ := 1
    IsPsiStronglyPseudomonotoneOn Ω 1 Υ Ψ ∧
      ContinuousOn Υ Ω ∧
      (⨅ w ∈ Ω, ⨆ y ∈ Ω, mopKernel Υ Ψ w y) = 0 ∧
      (⨆ y ∈ Ω, ⨅ w ∈ Ω, mopKernel Υ Ψ w y) = 0 ∧
      ¬ IsMixedVariationalInequalitySol Ω Υ Ψ wStar := by
  dsimp only
  have hA1 : IsPsiStronglyPseudomonotoneOn (Icc (-1 : ℝ) 1) 1 id (0 : ℝ → EReal) :=
    fun w _ y _ hw_top hle ↦
      id_isPsiStronglyPseudomonotone_univ w (mem_univ w) y (mem_univ y) hw_top hle
  have hsol0 : IsMixedVariationalInequalitySol (Icc (-1 : ℝ) 1) id (0 : ℝ → EReal) 0 := by
    rw [isMixedVariationalInequalitySol_zero_iff, GameTheory.isVariationalInequalitySol_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun y _ ↦ ?_⟩
    simp
  have hconv_zero : Convex ℝ {p : ℝ × ℝ | (0 : ℝ → EReal) p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_zero_real
  obtain ⟨_, _, hminimax, hmaximin⟩ := mop_saddle_value_eq_zero (convex_Icc (-1) 1)
    (fun _ ↦ EReal.zero_ne_bot) ⟨0, ⟨by norm_num, by norm_num⟩, EReal.zero_ne_top⟩ hconv_zero
    continuousOn_id (hA1.isPsiPseudomonotoneOn zero_le_one) hsol0
  refine ⟨hA1, continuousOn_id, hminimax, hmaximin, fun hsol1 ↦ ?_⟩
  have h0 := hsol1.2.2.2 0 ⟨by norm_num, by norm_num⟩
  simp only [Pi.zero_apply, id_eq, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_one, one_pow, zero_add] at h0
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
  norm_num at h0

end ErratumE4

/-! ### E5: Section 5 Example 1 Step-Size `μ = 0.5` Counterexample (`main.tex:897`) -/

section ErratumE5

/-- **E5 (Section 5, Example 1, `main.tex:897`)**: for `Papers.arxiv_2605_00002.ex1Upsilon` on
`Papers.arxiv_2605_00002.ex1Constraint`, any valid `(ζ, L)` satisfying `(A1)` at `w* = ex1WStar`
with
`0 < ζ` and `(A2)` on `ex1Constraint` with `0 ≤ L` necessarily satisfies `ζ < 2` and
`3 + √3 ≤ L`, whence `2 * ζ < (1 / 2) * L ^ 2` — contradicting `(A3)` at the paper's `μ = 0.5`. -/
theorem erratum_example1_mu_counterexample :
    ∀ {ζ L : ℝ}, 0 < ζ → 0 ≤ L →
      IsPsiStronglyPseudomonotoneOn ex1Constraint ζ ex1Upsilon
        (0 : EuclideanSpace ℝ (Fin 5) → EReal) →
      (∀ x ∈ ex1Constraint, ∀ y ∈ ex1Constraint, ‖ex1Upsilon x - ex1Upsilon y‖ ≤ L * ‖x - y‖) →
      2 * ζ ≤ (1 / 2 : ℝ) * L ^ 2 := by
  intro ζ L hζ hL hA1 hA2
  let x₁ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 0, 2, 0, 1]
  let y₁ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, Real.sqrt 3, 0, Real.sqrt 3, 0]
  have hx₁ : x₁ ∈ ex1Constraint := by
    intro i; fin_cases i <;> simp [x₁]
  have hy₁ : y₁ ∈ ex1Constraint := by
    intro i; fin_cases i <;> simp [y₁]
  have hnorm_xy_sq : ‖x₁ - y₁‖ ^ 2 = 12 := by
    have heq : ‖x₁ - y₁‖ ^ 2 = ∑ i : Fin 5, (x₁ i - y₁ i) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (x₁ - y₁)
    rw [heq, Fin.sum_univ_five]
    simp only [x₁, y₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, sub_zero, zero_sub, neg_sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hnorm_xy_pos : 0 < ‖x₁ - y₁‖ := by
    rw [norm_pos_iff]
    intro h0
    have : ‖x₁ - y₁‖ ^ 2 = 0 := by rw [h0]; norm_num
    linarith
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hB_xy : ex1B x₁ - ex1B y₁ = (3 + Real.sqrt 3) • (x₁ - y₁) := by
    rw [ex1B_eq_mulVec, ex1B_eq_mulVec]
    ext i
    fin_cases i <;> simp [ex1Matrix_def, x₁, y₁] <;> ring_nf <;> linarith [hs3]
  have harctan_nn : 0 ≤ ⟪ex1ArctanVec x₁ - ex1ArctanVec y₁, x₁ - y₁⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply, ex1ArctanVec_def]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases le_total (x₁ i) (y₁ i) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.arctan_mono hle))
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.arctan_mono hle))
  have hinner_ge : (3 + Real.sqrt 3) * ‖x₁ - y₁‖ ^ 2 ≤
      ⟪ex1Upsilon x₁ - ex1Upsilon y₁, x₁ - y₁⟫ := by
    have hdiff : ex1Upsilon x₁ - ex1Upsilon y₁ =
        (ex1ArctanVec x₁ - ex1ArctanVec y₁) + (ex1B x₁ - ex1B y₁) := by
      rw [ex1Upsilon_def, ex1Upsilon_def]
      abel
    rw [hdiff, inner_add_left, hB_xy, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hcs_le : ⟪ex1Upsilon x₁ - ex1Upsilon y₁, x₁ - y₁⟫ ≤
      ‖ex1Upsilon x₁ - ex1Upsilon y₁‖ * ‖x₁ - y₁‖ := real_inner_le_norm _ _
  have hL_ge : 3 + Real.sqrt 3 ≤ L := by
    have hlip1 := hA2 x₁ hx₁ y₁ hy₁
    have hmul : (3 + Real.sqrt 3) * ‖x₁ - y₁‖ ^ 2 ≤ L * ‖x₁ - y₁‖ ^ 2 := by
      nlinarith [norm_nonneg (x₁ - y₁)]
    have hsq_pos : 0 < ‖x₁ - y₁‖ ^ 2 := by rw [hnorm_xy_sq]; norm_num
    exact le_of_mul_le_mul_right hmul hsq_pos
  let v : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, Real.sqrt 3, 2, Real.sqrt 3, 1]
  let y₂ : EuclideanSpace ℝ (Fin 5) := ex1WStar + (100 : ℝ) • v
  have hy₂ : y₂ ∈ ex1Constraint := by
    intro i
    have hsqrt_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have h0 : y₂ 0 = 1 + 100 * 1 := rfl
    have h1 : y₂ 1 = 14 / 5 + 100 * Real.sqrt 3 := rfl
    have h2 : y₂ 2 = 1 / 2 + 100 * 2 := rfl
    have h3 : y₂ 3 = 0 + 100 * Real.sqrt 3 := rfl
    have h4 : y₂ 4 = 3 / 2 + 100 * 1 := rfl
    fin_cases i <;> dsimp <;> linarith
  have hnorm_v_sq : ‖v‖ ^ 2 = 12 := by
    have heq : ‖v‖ ^ 2 = ∑ i : Fin 5, (v i) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq v
    rw [heq, Fin.sum_univ_five]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hdiff_w : y₂ - ex1WStar = (100 : ℝ) • v := by simp [y₂]
  have hnorm_diff_sq : ‖ex1WStar - y₂‖ ^ 2 = 120000 := by
    rw [norm_sub_rev, hdiff_w, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num), hnorm_v_sq]
    norm_num
  have hsol_ineq : (0 : EReal) ≤ 0 + ((⟪ex1Upsilon ex1WStar, y₂ - ex1WStar⟫ : ℝ) : EReal) := by
    simp [ex1Upsilon_wStar_eq_zero]
  have hA1_y₂ := hA1 ex1WStar ex1WStar_mem y₂ hy₂ EReal.zero_ne_top hsol_ineq
  simp only [Pi.zero_apply, zero_add, EReal.coe_le_coe_iff] at hA1_y₂
  have hB_v : ex1B y₂ - ex1B ex1WStar = (100 : ℝ) • ((3 - Real.sqrt 3) • v) := by
    rw [ex1B_eq_mulVec, ex1B_eq_mulVec]
    ext i
    fin_cases i <;> simp [ex1Matrix_def, y₂, ex1WStar_def, v] <;> ring_nf <;> linarith [hs3]
  have harc_bd : ‖ex1ArctanVec y₂ - ex1ArctanVec ex1WStar‖ ≤ 5 * Real.pi := by
    have hsum : ∑ i : Fin 5, (Real.arctan (y₂ i) - Real.arctan (ex1WStar i)) ^ 2 ≤
        5 * Real.pi ^ 2 := by
      have hcoord : ∀ i : Fin 5,
          (Real.arctan (y₂ i) - Real.arctan (ex1WStar i)) ^ 2 ≤ Real.pi ^ 2 := fun i ↦ by
        have ha_hi := (Real.arctan_lt_pi_div_two (y₂ i)).le
        have ha_lo := (Real.neg_pi_div_two_lt_arctan (y₂ i)).le
        have hb_hi := (Real.arctan_lt_pi_div_two (ex1WStar i)).le
        have hb_lo := (Real.neg_pi_div_two_lt_arctan (ex1WStar i)).le
        have ha : |Real.arctan (y₂ i)| ≤ Real.pi / 2 := abs_le.mpr ⟨ha_lo, ha_hi⟩
        have hb : |Real.arctan (ex1WStar i)| ≤ Real.pi / 2 := abs_le.mpr ⟨hb_lo, hb_hi⟩
        have hab : |Real.arctan (y₂ i) - Real.arctan (ex1WStar i)| ≤ Real.pi := by
          calc |Real.arctan (y₂ i) - Real.arctan (ex1WStar i)|
              ≤ |Real.arctan (y₂ i)| + |Real.arctan (ex1WStar i)| := abs_sub _ _
            _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add ha hb
            _ = Real.pi := by ring
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      calc ∑ i : Fin 5, (Real.arctan (y₂ i) - Real.arctan (ex1WStar i)) ^ 2
          ≤ ∑ _i : Fin 5, Real.pi ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = 5 * Real.pi ^ 2 := by simp
    have hnorm_sq : ‖ex1ArctanVec y₂ - ex1ArctanVec ex1WStar‖ ^ 2 ≤ (5 * Real.pi) ^ 2 := by
      have heq : ‖ex1ArctanVec y₂ - ex1ArctanVec ex1WStar‖ ^ 2 =
          ∑ i : Fin 5, (Real.arctan (y₂ i) - Real.arctan (ex1WStar i)) ^ 2 := by
        simpa [ex1ArctanVec_def, Real.norm_eq_abs, sq_abs] using
          EuclideanSpace.norm_sq_eq (ex1ArctanVec y₂ - ex1ArctanVec ex1WStar)
      rw [heq]
      have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
      nlinarith
    exact (abs_le_of_sq_le_sq' hnorm_sq (by positivity [Real.pi_pos])).2
  have hUps_eq : ex1Upsilon y₂ =
      (ex1ArctanVec y₂ - ex1ArctanVec ex1WStar) + (ex1B y₂ - ex1B ex1WStar) := by
    have h0 := ex1Upsilon_wStar_eq_zero
    rw [ex1Upsilon_def] at h0 ⊢
    calc ex1ArctanVec y₂ + ex1B y₂ + ex1P
        = (ex1ArctanVec y₂ + ex1B y₂ + ex1P) - (ex1ArctanVec ex1WStar + ex1B ex1WStar + ex1P) := by
            rw [h0, sub_zero]
      _ = (ex1ArctanVec y₂ - ex1ArctanVec ex1WStar) + (ex1B y₂ - ex1B ex1WStar) := by abel
  have hnorm_v_lt : ‖v‖ < 4 := by
    have hsq : ‖v‖ ^ 2 < 4 ^ 2 := by rw [hnorm_v_sq]; norm_num
    nlinarith [norm_nonneg v]
  have hinner_y₂ : ⟪ex1Upsilon y₂, y₂ - ex1WStar⟫ ≤ 500 * 4 * 4 + 120000 * (3 - Real.sqrt 3) := by
    rw [hUps_eq, hdiff_w, inner_add_left, hB_v]
    have h1 : ⟪ex1ArctanVec y₂ - ex1ArctanVec ex1WStar, (100 : ℝ) • v⟫ ≤ 500 * 4 * 4 := by
      calc ⟪ex1ArctanVec y₂ - ex1ArctanVec ex1WStar, (100 : ℝ) • v⟫
          ≤ ‖ex1ArctanVec y₂ - ex1ArctanVec ex1WStar‖ * ‖(100 : ℝ) • v‖ := real_inner_le_norm _ _
        _ ≤ (5 * Real.pi) * (100 * 4) := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            gcongr
        _ ≤ (5 * 4) * (100 * 4) := by
            gcongr
            exact Real.pi_lt_four.le
        _ = 500 * 4 * 4 := by ring
    have h2 : ⟪(100 : ℝ) • ((3 - Real.sqrt 3) • v), (100 : ℝ) • v⟫ =
        120000 * (3 - Real.sqrt 3) := by
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hnorm_v_sq]
      ring
    linarith
  have hζ_lt : ζ < 2 := by
    have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hbound : ζ * 120000 ≤ 8000 + 120000 * (3 - Real.sqrt 3) := by
      nlinarith [hA1_y₂, hnorm_diff_sq, hinner_y₂]
    linarith
  have hL_sq : (22 : ℝ) < L ^ 2 := by
    have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    nlinarith
  linarith

end ErratumE5

/-! ### E6: Remark 1 `(A2)` Typo (`main.tex:190`) and Lemma `lemE2.5` Off-Domain (`main.tex:300`) -/

section ErratumE6

/-- **E6a (Remark 1, `main.tex:190`)**: Remark 1 claims `(A2)` guarantees uniqueness of solutions
of `MVIP(Υ, Ω, Ψ)`, whereas the `1`-Lipschitz constant operator `Υ = 0` on `Ω = Set.univ`, `Ψ = 0`
admits both `0` and `1` as solutions. -/
theorem erratum_remark1_uniqueness_counterexample :
    (∀ x y : ℝ, ‖(0 : ℝ → ℝ) x - (0 : ℝ → ℝ) y‖ ≤ 1 * ‖x - y‖) ∧
      IsMixedVariationalInequalitySol (Set.univ : Set ℝ) 0 (0 : ℝ → EReal) 0 ∧
      IsMixedVariationalInequalitySol (Set.univ : Set ℝ) 0 (0 : ℝ → EReal) 1 ∧
      (0 : ℝ) ≠ 1 := by
  refine ⟨fun x y ↦ by simp, ?_, ?_, zero_ne_one⟩
  · rw [isMixedVariationalInequalitySol_zero_iff, GameTheory.isVariationalInequalitySol_iff]
    exact ⟨mem_univ 0, fun y _ ↦ by simp⟩
  · rw [isMixedVariationalInequalitySol_zero_iff, GameTheory.isVariationalInequalitySol_iff]
    exact ⟨mem_univ 1, fun y _ ↦ by simp⟩

/-- **E6b (Lemma `\ref{lemE2.5}`, `main.tex:300`)**: when `(A2)` holds only on `Ω = Icc 0 1`
(not on all of `H = ℝ`), the off-domain point `w = 101 / 100` violates Lemma `\ref{lemE2.5}` (i),
(iii), and (iv) for `Υ w = if w ≤ 1 then w else -1`, `Ψ = 0`, `μ = ζ = L = 1`, `w* = 0`. -/
theorem erratum_lemE25_off_domain_counterexample :
    let Ω : Set ℝ := Icc 0 1
    let Ψ : ℝ → EReal := 0
    let Υ : ℝ → ℝ := fun w ↦ if w ≤ 1 then w else -1
    let μ : ℝ := 1
    let ζ : ℝ := 1
    let L : ℝ := 1
    let Ξ := xiModulus μ ζ L
    let w : ℝ := 101 / 100
    IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖) ∧
      μ * L ^ 2 < 2 * ζ ∧
      IsMixedVariationalInequalitySol Ω Υ Ψ 0 ∧
      Ξ * ‖w - 0‖ < ‖mviOperator Ω Ψ Υ μ w - 0‖ ∧
      ⟪w - 0, mviResidual Ω Ψ Υ μ w⟫ < (1 - Ξ) * ‖w - 0‖ ^ 2 ∧
      ‖mviResidual Ω Ψ Υ μ w‖ < (1 - Ξ) * ‖w - 0‖ := by
  dsimp only
  set Ω : Set ℝ := Icc (0 : ℝ) 1
  let Υ : ℝ → ℝ := fun w ↦ if w ≤ 1 then w else -1
  set w : ℝ := 101 / 100
  have hA1 : IsPsiStronglyPseudomonotoneOn Ω 1 Υ (0 : ℝ → EReal) := by
    refine isPsiStronglyPseudomonotoneOn_of_isStronglyMonotoneOperatorOn
      (fun _ ↦ EReal.zero_ne_bot) (GameTheory.isStronglyMonotoneOperatorOn_iff.mpr ?_)
    intro x hx y hy
    have hx1 : x ≤ 1 := hx.2
    have hy1 : y ≤ 1 := hy.2
    simp [Υ, hx1, hy1]
  have hA2_on : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖Υ x - Υ y‖ ≤ 1 * ‖x - y‖ := fun x hx y hy ↦ by
    simp [Υ, hx.2, hy.2]
  have hsol : IsMixedVariationalInequalitySol Ω Υ (0 : ℝ → EReal) 0 := by
    rw [isMixedVariationalInequalitySol_zero_iff, GameTheory.isVariationalInequalitySol_iff]
    refine ⟨⟨le_rfl, zero_le_one⟩, fun y hy ↦ ?_⟩
    simp [Υ]
  have hprox : mviOperator Ω (0 : ℝ → EReal) Υ 1 w = 1 := by
    rw [mviOperator_def, mviProx_zero_eq_hilbertProjection ⟨0, left_mem_Icc.mpr zero_le_one⟩
      isClosed_Icc (convex_Icc 0 1) one_pos]
    have hval : w - (1 : ℝ) • Υ w = 201 / 100 := by
      have hnot : ¬ w ≤ 1 := by norm_num [w]
      dsimp only [Υ, w]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      norm_num
    rw [hval]
    refine ((GameTheory.eq_hilbertProjection_iff ⟨0, left_mem_Icc.mpr zero_le_one⟩
      isClosed_Icc.isComplete (convex_Icc 0 1)).mpr
      ⟨⟨zero_le_one, le_rfl⟩, fun y hy ↦ ?_⟩).symm
    have hy1 : y ≤ 1 := hy.2
    rw [real_inner_eq_re_inner ℝ, RCLike.re_to_real, RCLike.inner_apply, conj_trivial]
    nlinarith
  have hres : mviResidual Ω (0 : ℝ → EReal) Υ 1 w = 1 / 100 := by
    rw [mviResidual_def, hprox]
    norm_num [w]
  have hΞ_eq : xiModulus 1 1 1 = 1 / Real.sqrt 2 := by
    rw [xiModulus_def]
    norm_num
  have hsqrt2 : (13 / 10 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hΞ_lt : xiModulus 1 1 1 < 10 / 13 := by
    rw [hΞ_eq, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith
  have hΞ_gt : (2 / 3 : ℝ) < xiModulus 1 1 1 := by
    rw [hΞ_eq, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  have hnorm_H : ‖mviOperator Ω (0 : ℝ → EReal) Υ 1 w - 0‖ = 1 := by
    rw [hprox, sub_zero, norm_one]
  have hnorm_w : ‖w - 0‖ = 101 / 100 := by
    rw [sub_zero, Real.norm_of_nonneg (by norm_num [w])]
  have hnorm_res : ‖mviResidual Ω (0 : ℝ → EReal) Υ 1 w‖ = 1 / 100 := by
    rw [hres, Real.norm_of_nonneg (by norm_num)]
  refine ⟨hA1, hA2_on, by norm_num, hsol, ?_, ?_, ?_⟩
  · rw [hnorm_H, hnorm_w]
    nlinarith
  · rw [hres, sub_zero, real_inner_eq_re_inner ℝ, RCLike.re_to_real,
      RCLike.inner_apply, conj_trivial]
    simp only [w, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 101 / 100)]
    nlinarith
  · rw [hnorm_res, hnorm_w]
    nlinarith

end ErratumE6

end Papers.arxiv_2605_00002
