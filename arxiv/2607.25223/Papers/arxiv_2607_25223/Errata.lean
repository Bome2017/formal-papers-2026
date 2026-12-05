module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Frank Allgöwer, "Event-Triggered Discrete-Time Multivariable
   Extremum Seeking Systems", arXiv:2607.25223, https://arxiv.org/abs/2607.25223. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.DiscreteAveraging
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2607_25223.EventTrigger
public import Papers.arxiv_2607_25223.GradientSystem

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases

/-!
# Formalization Notes Counterexamples and Sharp Repairs

Self-contained Lean 4 counterexamples on genuine carriers satisfying all standing paper
assumptions, paired with sharp repairs, for the six verified errata in
`TAC2026ROKA_v1.tex` (`arXiv:2607.25223v1`).

## Main declarations
1. Assumption 1 (`assumption_w`, `eq:omega_iNotIn`): `erratum1_assumption1_unsatisfiable`,
   `erratum1_source_full_unsatisfiable`, `erratum1_repaired_witness`.
2. Perturbation `δ_i[k]` (`eq:Delta_i_20250222_1`):
   `erratum2_perturbation_sign_counterexample`.
3. Difference equations (`eq:hatG_20260313_4`, `eq:hatG_20260318_1`, `eq:f1_20260321_1`):
   `erratum3_difference_equation_counterexample`.
4. Assumption 2 Lyapunov equations (`assumption_lyapunovEq`, `eq:LyapEq_1`--`eq:LyapEq_2`,
   `eq:lyapfunc_1`): `erratum4_both_schurStable`, `erratum4_asymmetric_lyap_unsatisfiable`,
   `erratum4_lyapEq1_wrong_order_counterexample`.
5. Appendix A Basic Averaging Theorem (`corpuschristi2`): `erratum5_nonperiodic_not_linear_bound`.
6. Appendix B (`lem:A`, `lem:C`) and Theorem 1 (`thm:NETESC_2`):
   `erratum6a_dither_not_fixed_period`, `erratum6b_nonExpansive_false`,
   `erratum6c_first_trigger_at_one`, `erratum6c_first_trigger_at_one_with_schur`.

## Formalization Notes
1. `assumption_w` (`eq:omega_iNotIn`, `TAC2026ROKA_v1.tex:124-130`): unguarded index quantifiers
   make `ω'_i ≠ ω'_j` and `ω'_i ≠ (ω'_j + ω'_k)/2` unsatisfiable for all `n ≥ 1`; repaired in
   `IsNonResonantFreq` (`GradientSystem.lean`) with `i ≠ j`, `j ≠ k`, `ω'_i ≠ 0`.
2. `eq:Delta_i_20250222_1` (`TAC2026ROKA_v1.tex:165-169`): prints `-(1/4)` instead of `+(1/4)` on
   the `sin((ω_i - ω_j + ω_l) h k)` sum; repaired in `perturbationVec` (`GradientSystem.lean`).
3. `eq:hatG_20260313_4`, `eq:hatG_20260318_1`, `eq:f1_20260321_1` (`TAC2026ROKA_v1.tex:224-227`,
   `266-273`, `329-336`): print `M̃[k] θ̃[k]` (ill-typed for `n ≥ 2` and wrong even at `n = 1`
   whenever `2 sin(ω h) / a ≠ 2 H* sin²(ω h)`) in place of `ΔH̃*[k] θ̃[k]`; repaired in
   `gradEst_step_eq`, `gradEst_step_closedLoop`, and `frozenField1`.
4. `assumption_lyapunovEq` and `eq:lyapfunc_1` (`TAC2026ROKA_v1.tex:378-391`, `452-453`):
   (a) `eq:LyapEq_2` (`(I - h H* K)ᵀ P' (I - h K H*) - P' = -Q`) is asymmetric and has no
   symmetric (hence no positive definite) solution `P'` for generic `H* > 0`, `K > 0`;
   (b) `eq:LyapEq_1` solves the Stein equation for `I - h K H*`, whereas `eq:lyapfunc_1` applies
   it to `Ĝ_av[k + 1] = (I - h H* K) Ĝ_av[k] - h H* K e_av[k]`, violating the quadratic drop.
5. Appendix A `corpuschristi2` (`TAC2026ROKA_v1.tex:996-1006`): claims `Ψ(ε) b_T ≤ O(ε)` without
   periodicity or bounded partial sums; `invSqrtStepField` satisfies `(A1)`-`(A4)` and uniform
   averaging to `0` yet grows like `Ω(√ε)` on `[0, ⌊1/ε⌋]`.
6. Appendix B `lem:A(i)`, `lem:C` and `thm:NETESC_2` (`TAC2026ROKA_v1.tex:115`, `344`, `430`,
   `1050`, `1096`):
   (a) `S_i[k] = a_i sin(ω_i h k)` has no integer period `p ≠ 0` when `ω_i h / (2π) ∉ ℚ`;
   (b) `I - h H* K` need not satisfy `‖I - h H* K‖ ≤ 1` for small `h > 0` even when Schur stable;
   (c) starting at `θ̃[0] = 0` (`θ̂[0] = θ*`) with `0 < h < π / 7` triggers at `k₁ = 1`, giving
   `k₁ - k₀ = 1 < 2`.
-/

@[expose] public section

namespace Papers.arxiv_2607_25223

open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix

section Helpers

private lemma fin1_ne_zero (x : Fin 1 → ℝ) (hx : x ≠ 0) : x 0 ≠ 0 := by
  intro h0
  exact hx (funext fun i ↦ by fin_cases i; exact h0)

private lemma posDef_fin1 {c : ℝ} (hc : 0 < c) : (!![c] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl))
    fun x hx ↦ ?_
  have h0 := fin1_ne_zero x hx
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr h0
  nlinarith

private lemma posDef_fin1_exact {M : Matrix (Fin 1) (Fin 1) ℝ} (hpos : 0 < M 0 0) : M.PosDef := by
  have heq : M = !![M 0 0] := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [heq]; exact posDef_fin1 hpos

private lemma fin2_ne_zero (x : Fin 2 → ℝ) (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra h; push Not at h
  exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])

private lemma posDef_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm)
    (hPos : ∀ x : Fin 2 → ℝ, x ≠ 0 →
      0 < M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x hx ↦ ?_
  have hdot : star x ⬝ᵥ M *ᵥ x =
      M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue]
    have h10 : M 1 0 = M 0 1 := (congr_fun (congr_fun hSymm.eq 1) 0).symm
    rw [h10]; ring
  rw [hdot]; exact hPos x hx

private lemma posDef_fin2_of_entries {a b d : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * d) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  have hsymm : (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine posDef_fin2 hsymm fun x hx ↦ ?_
  change 0 < a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2
  have hprod : a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) =
      (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by ring
  have hnum_pos : 0 < (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by
    rcases fin2_ne_zero x hx with h0 | h1
    · by_cases hx1 : x 1 = 0
      · simp only [hx1, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' h0)
      · have h1sq : 0 < (a * d - b ^ 2) * x 1 ^ 2 :=
          mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hx1)
        linarith [sq_nonneg (a * x 0 + b * x 1)]
    · have h1sq : 0 < (a * d - b ^ 2) * x 1 ^ 2 :=
        mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero h1)
      linarith [sq_nonneg (a * x 0 + b * x 1)]
  nlinarith

private lemma posDef_diag_fin2 {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) :
    (Matrix.diagonal ![d₀, d₁] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  have heq : (Matrix.diagonal ![d₀, d₁] : Matrix (Fin 2) (Fin 2) ℝ) = !![d₀, 0; 0, d₁] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [heq]
  exact posDef_fin2_of_entries hd₀ (by nlinarith)

private lemma isNonResonantFreq_one : IsNonResonantFreq (![1] : Fin 1 → ℝ) := by
  simp only [isNonResonantFreq_iff]
  refine ⟨fun i ↦ by fin_cases i; norm_num,
    fun i j hij ↦ by fin_cases i; fin_cases j; exact (hij rfl).elim,
    fun i j k hjk ↦ by fin_cases i; fin_cases j; fin_cases k; exact (hjk rfl).elim,
    fun i j k ↦ by fin_cases i; fin_cases j; fin_cases k; norm_num,
    fun i k l ↦ by fin_cases i; fin_cases k; fin_cases l; norm_num⟩

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma toEuclideanCLM_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A v =
      WithLp.toLp 2 ![A 0 0 * v 0 + A 0 1 * v 1, A 1 0 * v 0 + A 1 1 * v 1] := by
  ext i
  have h := congr_fun (Matrix.ofLp_toEuclideanCLM A v) i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢

end Helpers

/-! ### Erratum 1: Unguarded Assumption 1 index quantifiers -/

section Erratum1

/-- The unguarded frequency distinctness condition from the source text is unsatisfiable for every
dimension `n ≥ 1` (since taking `i = j` yields `ω' i ≠ ω' i`). -/
theorem erratum1_assumption1_unsatisfiable {n : ℕ} (hn : 0 < n) (ω' : Fin n → ℝ) :
    ¬ (∀ i j : Fin n, ω' i ≠ ω' j) :=
  source_assumption1_unsatisfiable hn ω'

/-- The full unguarded conjunction of non-resonance inequalities in the source text is
unsatisfiable for every dimension `n ≥ 1`. -/
theorem erratum1_source_full_unsatisfiable {n : ℕ} (hn : 0 < n) (ω' : Fin n → ℝ) :
    ¬ ((∀ i j : Fin n, ω' i ≠ ω' j) ∧
      (∀ i j k : Fin n, ω' i ≠ (ω' j + ω' k) / 2) ∧
      (∀ i j k : Fin n, ω' i ≠ ω' j + 2 * ω' k) ∧
      (∀ i k l : Fin n, ω' i ≠ ω' k + ω' l ∧ ω' i ≠ ω' k - ω' l)) :=
  fun h ↦ source_assumption1_unsatisfiable hn ω' h.1

/-- The repaired non-resonance predicate `IsNonResonantFreq` (which enforces `i ≠ j`, `j ≠ k`, and
`ω' i ≠ 0`) is inhabited on the two-dimensional probing vector `![7, 5]`. -/
theorem erratum1_repaired_witness : IsNonResonantFreq (![7, 5] : Fin 2 → ℝ) :=
  isNonResonantFreq_seven_five

end Erratum1

/-! ### Erratum 2: Perturbation vector `δ_i[k]` sign -/

section Erratum2

/-- At `n = 1`, `H* = !![1]` (positive definite), `a = ![1]`, `ω = ![1]` (non-resonant), and
`h = π / 2`, all standing assumptions hold, the repaired expansion `perturbationVec` matches
`gradEst` identically, and the source formula with `-(1/4)` on the `sin((ω_i - ω_j + ω_l) h k)`
sum yields a strictly wrong value at `k = 1`. -/
theorem erratum2_perturbation_sign_counterexample :
    let a : Fin 1 → ℝ := ![1]
    let ω : Fin 1 → ℝ := ![1]
    let HStar : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let h : ℝ := Real.pi / 2
    let k : ℤ := 1
    HStar.PosDef ∧ (∀ i, a i ≠ 0) ∧ IsNonResonantFreq ω ∧ 0 < h ∧ (∀ i, ω i * h < Real.pi) ∧
      gradEst a ω h (quadMap 0 HStar 0 (0 + ditherVec a ω h k)) k 0 =
        perturbationVec 0 HStar a ω h k 0 ∧
      gradEst a ω h (quadMap 0 HStar 0 (0 + ditherVec a ω h k)) k 0 ≠
        2 * (0 : ℝ) / a 0 * Real.sin (ω 0 * h * k) +
          (1 / 4 : ℝ) * ∑ j, ∑ l,
            HStar j l * (a j * a l / a 0) * Real.sin ((ω 0 + ω j - ω l) * h * k) -
          (1 / 4 : ℝ) * ∑ j, ∑ l,
            HStar j l * (a j * a l / a 0) * Real.sin ((ω 0 - ω j + ω l) * h * k) -
          (1 / 4 : ℝ) * ∑ j, ∑ l,
            HStar j l * (a j * a l / a 0) * Real.sin ((ω 0 + ω j + ω l) * h * k) -
          (1 / 4 : ℝ) * ∑ j, ∑ l,
            HStar j l * (a j * a l / a 0) * Real.sin ((ω 0 - ω j - ω l) * h * k) := by
  intro a ω HStar h k
  have hH : HStar.PosDef := posDef_fin1 one_pos
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by fin_cases i; norm_num [a]
  have hlt : ∀ i, ω i * h < Real.pi := fun i ↦ by
    fin_cases i
    change (1 : ℝ) * (Real.pi / 2) < Real.pi
    linarith [Real.pi_pos]
  have hexp : gradEst a ω h (quadMap 0 HStar 0 (0 + ditherVec a ω h k)) k 0 =
      perturbationVec 0 HStar a ω h k 0 := by
    have hfull := gradEst_apply_eq_expansion 0 hH.isHermitian.isSymm 0 0 ha ω h k 0
    simpa only [sub_self, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
      PiLp.zero_apply, Finset.sum_const_zero, zero_add] using hfull
  have hMat : HStar = Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hce := perturbationVec_source_sign_counterexample
  dsimp only at hce
  refine ⟨hH, ha, isNonResonantFreq_one, half_pos Real.pi_pos, hlt, hexp, ?_⟩
  rw [hMat]
  simpa only [mul_zero, zero_div, zero_mul, zero_add] using hce

end Erratum2

/-! ### Erratum 3: Difference equations (`M̃[k] θ̃[k]` vs `ΔH̃*[k] θ̃[k]`) -/

section Erratum3

/-- At `n = 1` with `Q* = 0`, `H* = !![1]` (positive definite), `K = !![0.1]` (positive definite),
`θ* = 0`, `a = ![1]`, `ω = ![1]`, `h = π / 6`, `σ = 0.5`, `α = 2`, and `θ̃[0] = ![1]`:
all standing assumptions (including Schur stability of `1 - h H* K` and `1 - h K H*`) hold,
the closed-loop input at `k = 0` is `u[0] = 0`, the repaired `gradEst_step_eq` with
`deltaHessianDiff H* a ω h 0` holds identically (`G[1] = ![9 / 8]`), and substituting the
printed `(demodDiff a ω h 0 0) • θ̃[0]` term yields the strictly wrong value `![13 / 8]` in the
open-loop difference equation, the closed-loop difference equation, and the frozen vector field. -/
theorem erratum3_difference_equation_counterexample :
    let QStar : ℝ := 0
    let HStar : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let K : Matrix (Fin 1) (Fin 1) ℝ := !![0.1]
    let thetaStar : EuclideanSpace ℝ (Fin 1) := 0
    let a : Fin 1 → ℝ := ![1]
    let ω : Fin 1 → ℝ := ![1]
    let h : ℝ := Real.pi / 6
    let σ : ℝ := 0.5
    let α : ℝ := 2
    let thetaTilde0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let thetaTilde : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ thetaTilde0
    let u : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let G := fun j : ℤ ↦
      gradEst a ω h (quadMap QStar HStar thetaStar (thetaStar + thetaTilde j + ditherVec a ω h j)) j
    let printedOpenStep :=
      G 0 + ((1 / 2 : ℝ) * (WithLp.ofLp (thetaTilde 0) ⬝ᵥ HStar *ᵥ
        WithLp.ofLp (thetaTilde 0))) • demodDiff a ω h 0 + ((h ^ 2 / 2 : ℝ) *
        (WithLp.ofLp (u 0) ⬝ᵥ HStar *ᵥ WithLp.ofLp (u 0))) •
        (demodVec a ω h 0 + demodDiff a ω h 0) + (h * (WithLp.ofLp (thetaTilde 0) ⬝ᵥ HStar *ᵥ
        WithLp.ofLp (u 0))) • (demodVec a ω h 0 + demodDiff a ω h 0) +
        (demodDiff a ω h 0 0) • thetaTilde 0 +
        h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar + deltaHessian HStar a ω h 0 +
          deltaHessianDiff HStar a ω h 0) (u 0) + perturbationDiff QStar HStar a ω h 0
    HStar.PosDef ∧ K.PosDef ∧ (∀ i, a i ≠ 0) ∧ IsNonResonantFreq ω ∧ 0 < h ∧
      (∀ i, ω i * h < Real.pi) ∧
      (1 - h • (HStar * K)).IsSchurStable ∧ (1 - h • (K * HStar)).IsSchurStable ∧
      etControl QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = 0 ∧
      G 1 = WithLp.toLp 2 ![9 / 8] ∧
      G (0 + 1) = G 0 + ((1 / 2 : ℝ) * (WithLp.ofLp (thetaTilde 0) ⬝ᵥ HStar *ᵥ
        WithLp.ofLp (thetaTilde 0))) • demodDiff a ω h 0 + ((h ^ 2 / 2 : ℝ) *
        (WithLp.ofLp (u 0) ⬝ᵥ HStar *ᵥ WithLp.ofLp (u 0))) •
        (demodVec a ω h 0 + demodDiff a ω h 0) + (h * (WithLp.ofLp (thetaTilde 0) ⬝ᵥ HStar *ᵥ
        WithLp.ofLp (u 0))) • (demodVec a ω h 0 + demodDiff a ω h 0) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaHessianDiff HStar a ω h 0) (thetaTilde 0) +
        h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar + deltaHessian HStar a ω h 0 +
          deltaHessianDiff HStar a ω h 0) (u 0) + perturbationDiff QStar HStar a ω h 0 ∧
      G 1 ≠ printedOpenStep ∧
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 1 ≠ printedOpenStep ∧
      (1 / h : ℝ) • printedOpenStep ≠
        frozenField1 QStar HStar K a ω 0
          (etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 0) h
          (etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 0) := by
  intro QStar HStar K thetaStar a ω h σ α thetaTilde0 thetaTilde u G printedOpenStep
  have hH : HStar.PosDef := posDef_fin1 one_pos
  have hK : K.PosDef := posDef_fin1 (by norm_num)
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by fin_cases i; norm_num [a]
  have hh : 0 < h := by positivity [Real.pi_pos]
  have hlt : ∀ i, ω i * h < Real.pi := fun i ↦ by
    fin_cases i
    change (1 : ℝ) * (Real.pi / 6) < Real.pi
    linarith [Real.pi_pos]
  have hschur : (1 - h • (HStar * K)).IsSchurStable := by
    rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
    refine ⟨1, _, Matrix.PosDef.one, ?_, rfl⟩
    let A := 1 - h • (HStar * K)
    refine posDef_fin1_exact ?_
    have hA00 : A 0 0 = 1 - (Real.pi / 6) * 0.1 := by
      simp [A, HStar, K, h]
    have hstein : Matrix.steinLinearMap A 1 0 0 = 1 - (A 0 0) ^ 2 := by
      simp only [Matrix.steinLinearMap_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
      ring
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    rw [hstein, hA00]; nlinarith
  have hschur' : (1 - h • (K * HStar)).IsSchurStable := by
    have hmul : K * HStar = HStar * K := by
      ext i j; fin_cases i; fin_cases j; simp [HStar, K, mul_comm]
    rwa [hmul]
  have het0 : etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = 0 := by
    ext i; fin_cases i; simp [etGradEst_apply, gradEst_apply, ω]
  have hctrl0 : etControl QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = 0 := by
    simp [etControl_apply, etHeldGrad_zero, het0]
  have het_tt1 : etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 1 = thetaTilde0 := by
    rw [etThetaTilde_succ, etThetaTilde_zero, etHeldGrad_zero, het0, map_zero, smul_zero, sub_zero]
  have hG0 : G 0 = 0 := by
    ext i; fin_cases i; simp [G, gradEst_apply, ω]
  have hsin1 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hd1 : ditherVec a ω h 1 = WithLp.toLp 2 ![1 / 2] := by
    ext i; fin_cases i
    simp [ditherVec_apply, a, ω, h, hsin1]
  have hG1 : G 1 = WithLp.toLp 2 ![9 / 8] := by
    ext i; fin_cases i
    rw [show G 1 = gradEst a ω h
      (quadMap QStar HStar thetaStar (thetaStar + thetaTilde 1 + ditherVec a ω h 1)) 1 from rfl]
    rw [hd1]
    simp [gradEst_apply, quadMap_apply, thetaStar, thetaTilde, thetaTilde0, HStar, a, ω, h,
      dotProduct, Matrix.mulVec, hsin1]
    norm_num
  have hetG1 :
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 1 = WithLp.toLp 2 ![9 / 8] := by
    rw [← hG1]; ext i; fin_cases i
    simp only [etGradEst_apply, het_tt1, G, thetaTilde]
    rfl
  have hrep := gradEst_step_eq QStar hH.isHermitian.isSymm thetaStar ha ω h thetaTilde u 0
    (by simp [thetaTilde, u])
  have hdemod0 : demodVec a ω h 0 = 0 := by
    ext i; fin_cases i; simp [demodVec_apply, ω]
  have hdemod1 : demodVec a ω h 1 = WithLp.toLp 2 ![1] := by
    ext i; fin_cases i
    simp [demodVec_apply, a, ω, h, hsin1]
  have hddiff : demodDiff a ω h 0 = WithLp.toLp 2 ![1] := by
    rw [demodDiff_def, zero_add, hdemod0, hdemod1, sub_zero]
  have hp0 : perturbationVec QStar HStar a ω h 0 = 0 := by
    ext i; fin_cases i; simp [perturbationVec_apply, QStar, ω]
  have hp1 : perturbationVec QStar HStar a ω h 1 = WithLp.toLp 2 ![1 / 8] := by
    ext i; fin_cases i
    change perturbationVec QStar HStar a ω h 1 0 = 1 / 8
    simp only [perturbationVec_apply, QStar, HStar, a, ω, h, Fin.isValue, Int.cast_one,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, mul_zero,
      zero_div, zero_mul, zero_add, one_mul, mul_one, hsin1]
    rw [show (1 + 1 + 1 : ℝ) * (Real.pi / 6) = Real.pi / 2 by ring,
      show (1 - 1 - 1 : ℝ) * (Real.pi / 6) = -(Real.pi / 6) by ring,
      Real.sin_pi_div_two, Real.sin_neg, hsin1]
    norm_num
  have hpdiff : perturbationDiff QStar HStar a ω h 0 = WithLp.toLp 2 ![1 / 8] := by
    rw [perturbationDiff_def, zero_add, hp0, hp1, sub_zero]
  have hprinted : printedOpenStep = WithLp.toLp 2 ![13 / 8] := by
    dsimp only [printedOpenStep]
    rw [hG0, hddiff, hpdiff]
    ext i; fin_cases i
    simp only [u, thetaTilde, thetaTilde0, HStar, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
      Fin.isValue, Matrix.cons_val_zero, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply,
      map_zero, smul_zero, add_zero, zero_add, mul_zero, smul_eq_mul, one_mul]
    norm_num
  have hne : G 1 ≠ printedOpenStep := by
    rw [hG1, hprinted]; intro heq
    have hv := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq; norm_num at hv
  have hne_cl : etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 1 ≠ printedOpenStep := by
    rwa [hetG1, ← hG1]
  have hstep_aug : etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 1 -
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0 =
      h • frozenField1 QStar HStar K a ω 0
        (etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 0) h
        (etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 0) := by
    have haug := etAugState_step_eq QStar hH.isHermitian.isSymm K thetaStar ha ω hh.ne' σ α
      thetaTilde0 0
    have hfst := congr_arg (fun x : AugState 1 ↦ x.fst) haug
    simp only [WithLp.add_fst, WithLp.smul_fst, etAugState_fst, frozenField_fst, Nat.cast_zero]
      at hfst
    rw [hfst]; abel
  have hne_field : (1 / h : ℝ) • printedOpenStep ≠
      frozenField1 QStar HStar K a ω 0
        (etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 0) h
        (etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 0) := by
    intro heq
    have hmul := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ h • v) heq
    rw [smul_smul, mul_one_div_cancel hh.ne', one_smul, ← hstep_aug, het0, sub_zero] at hmul
    exact hne_cl hmul.symm
  exact ⟨hH, hK, ha, isNonResonantFreq_one, hh, hlt, hschur, hschur', hctrl0, hG1, hrep, hne,
    hne_cl, hne_field⟩

end Erratum3

/-! ### Erratum 4: Assumption 2 Lyapunov equations and quadratic drop -/

section Erratum4

/-- For `H* = !![2, 1; 1, 2]`, `K = diag(1, 2)`, `Q = I₂`, and `h = 0.1`, `H*`, `K`, and `Q` are
all positive definite, and both `I - h H* K` and `I - h K H*` are Schur stable. -/
theorem erratum4_both_schurStable :
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let h : ℝ := 0.1
    HStar.PosDef ∧ K.PosDef ∧ Q.PosDef ∧
      (1 - h • (HStar * K)).IsSchurStable ∧ (1 - h • (K * HStar)).IsSchurStable := by
  intro HStar K Q h
  have hH : HStar.PosDef := posDef_fin2_of_entries (by norm_num) (by norm_num)
  have hH_symm : HStar.IsSymm := hH.isHermitian.isSymm
  have hK : K.PosDef := posDef_diag_fin2 (by norm_num) (by norm_num)
  have hK_symm : K.IsSymm := hK.isHermitian.isSymm
  have hA1 : (1 - h • (K * HStar)).IsSchurStable := by
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    have hP₀ : P₀.PosDef := posDef_fin2_of_entries (by norm_num) (by norm_num)
    have hQ₀_eq : Matrix.steinLinearMap (1 - h • (K * HStar)) P₀ =
        !![(0.68 : ℝ), 0.28; 0.28, 0.62] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.steinLinearMap_apply, HStar, K, h, P₀, Matrix.mul_apply,
          Fin.sum_univ_two] <;> norm_num
    have hQ₀ : (Matrix.steinLinearMap (1 - h • (K * HStar)) P₀).PosDef := by
      rw [hQ₀_eq]; exact posDef_fin2_of_entries (by norm_num) (by norm_num)
    exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨P₀, _, hP₀, hQ₀, rfl⟩
  have hA2_eq : 1 - h • (HStar * K) = (1 - h • (K * HStar))ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
      hH_symm.eq, hK_symm.eq]
  have hA2 : (1 - h • (HStar * K)).IsSchurStable := by
    rw [hA2_eq]; exact hA1.transpose
  exact ⟨hH, hK, Matrix.PosDef.one, hA2, hA1⟩

/-- The asymmetric Lyapunov equation `(I - h H* K)ᵀ P' (I - h K H*) - P' = -Q` admits no
symmetric (hence no positive definite) solution `P'` for `H* = !![2, 1; 1, 2]`,
`K = diag(1, 2)`, `Q = I₂`, and `h = 0.1`. -/
theorem erratum4_asymmetric_lyap_unsatisfiable :
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let h : ℝ := 0.1
    (¬ ∃ P' : Matrix (Fin 2) (Fin 2) ℝ, P'.IsSymm ∧
      (1 - h • (HStar * K))ᵀ * P' * (1 - h • (K * HStar)) - P' = -Q) ∧
    (¬ ∃ P' : Matrix (Fin 2) (Fin 2) ℝ, P'.PosDef ∧
      (1 - h • (HStar * K))ᵀ * P' * (1 - h • (K * HStar)) - P' = -Q) := by
  intro HStar K Q h
  have hnoSymm : ¬ ∃ P' : Matrix (Fin 2) (Fin 2) ℝ, P'.IsSymm ∧
      (1 - h • (HStar * K))ᵀ * P' * (1 - h • (K * HStar)) - P' = -Q := by
    rintro ⟨P', hSymm, hEq⟩
    have h10 : P' 1 0 = P' 0 1 := (congr_fun (congr_fun hSymm.eq 1) 0).symm
    have e00 := congr_fun (congr_fun hEq 0) 0
    have e01 := congr_fun (congr_fun hEq 0) 1
    have e10 := congr_fun (congr_fun hEq 1) 0
    have e11 := congr_fun (congr_fun hEq 1) 1
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Fin.sum_univ_two, Fin.isValue, HStar, K, Q, h,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, h10] at e00 e01 e10 e11
    norm_num at e00 e01 e10 e11
    linarith
  exact ⟨hnoSymm, fun ⟨P', hPos, hEq⟩ ↦ hnoSymm ⟨P', hPos.isHermitian.isSymm, hEq⟩⟩

/-- For `H* = !![2, 1; 1, 2]`, `K = diag(1, 2)`, `Q = I₂`, and `h = 0.1`, the unique positive
definite solution `P` of `steinLinearMap (1 - h • (K * H*)) P = Q` fails the quadratic Lyapunov
drop identity under the actual gradient update `g₁ = (1 - h • (H* * K)) g₀` at `g₀ = ![1, 0]`,
and this mismatch occurs at step `k = 0` along the average trajectory `avgGradEst`. -/
theorem erratum4_lyapEq1_wrong_order_counterexample :
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let h : ℝ := 0.1
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧
      Matrix.steinLinearMap (1 - h • (K * HStar)) P = Q ∧
      (∀ P₀ : Matrix (Fin 2) (Fin 2) ℝ,
        Matrix.steinLinearMap (1 - h • (K * HStar)) P₀ = Q →
          ∃ g₀ : EuclideanSpace ℝ (Fin 2),
            let g₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - h • (HStar * K)) g₀
            (∃ thetaTilde0 : EuclideanSpace ℝ (Fin 2),
              avgGradEst HStar K h 0.5 1 thetaTilde0 0 = g₀ ∧
              avgGradEst HStar K h 0.5 1 thetaTilde0 1 = g₁ ∧
              avgError HStar K h 0.5 1 thetaTilde0 0 = 0) ∧
            ⟪g₁, Matrix.toEuclideanCLM (𝕜 := ℝ) P₀ g₁⟫_ℝ -
              ⟪g₀, Matrix.toEuclideanCLM (𝕜 := ℝ) P₀ g₀⟫_ℝ ≠
              -⟪g₀, Matrix.toEuclideanCLM (𝕜 := ℝ) Q g₀⟫_ℝ) := by
  intro HStar K Q h
  have hA1 : (1 - h • (K * HStar)).IsSchurStable := erratum4_both_schurStable.2.2.2.2
  let Pex : Matrix (Fin 2) (Fin 2) ℝ := (1 / 891 : ℝ) • !![3500, -950; -950, 1625]
  have hPex_pos : Pex.PosDef :=
    (posDef_fin2_of_entries (a := 3500) (b := -950) (d := 1625) (by norm_num) (by norm_num)).smul
      (by norm_num)
  have hPex_eq : Matrix.steinLinearMap (1 - h • (K * HStar)) Pex = Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.steinLinearMap_apply, HStar, K, Q, h, Pex, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num
  refine ⟨Pex, hPex_pos, hPex_eq, fun P₀ hP₀ ↦ ?_⟩
  have hP₀_eq : P₀ = Pex := by
    rw [hA1.eq_steinSeries_of_steinLinearMap_eq hP₀,
      hA1.eq_steinSeries_of_steinLinearMap_eq hPex_eq]
  let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let g₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - h • (HStar * K)) g₀
  refine ⟨g₀, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![2 / 3, -1 / 3], ?_, ?_, avgError_zero _ _ _ _ _ _⟩
    · rw [avgGradEst_zero, toEuclideanCLM_fin2]
      ext i; fin_cases i <;> simp [g₀, HStar] <;> norm_num
    · rw [avgGradEst_succ_eq_closedLoop, avgError_zero, map_zero, smul_zero, sub_zero,
        avgGradEst_zero]
      have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) HStar (WithLp.toLp 2 ![2 / 3, -1 / 3]) = g₀ := by
        rw [toEuclideanCLM_fin2]
        ext i; fin_cases i <;> simp [g₀, HStar] <;> norm_num
      rw [h0]
  · rw [hP₀_eq, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
      Matrix.inner_toEuclideanCLM]
    have hg₁ : g₁ = WithLp.toLp 2 ![0.8, -0.1] := by
      dsimp only [g₁]
      rw [toEuclideanCLM_fin2]
      ext i; fin_cases i <;>
        simp [g₀, HStar, K, h, Matrix.vecMul, dotProduct, Matrix.diagonal_apply]; norm_num
    rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - h • (HStar * K)) g₀ =
      WithLp.toLp 2 ![0.8, -0.1] from hg₁]
    simp only [g₀, Q, Pex, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    norm_num

end Erratum4

/-! ### Erratum 5: Non-periodic averaging `O(ε)` linear bound counterexample -/

section Erratum5

/-- The scalar forcing `invSqrtStepField k x ε = (k + 1)⁻¹/²` satisfies `(A1)`-`(A4)` and uniform
averaging to `0` on `closedBall 0 1`, with equilibrium trajectory `0 ∈ closedBall 0 (1 / 2)`, yet
violates any `O(ε)` linear closeness bound on `[0, ⌊1 / ε⌋]`. -/
theorem erratum5_nonperiodic_not_linear_bound :
    (∀ k, ∀ x₁ ∈ Metric.closedBall (0 : ℝ) 1, ∀ x₂ ∈ Metric.closedBall (0 : ℝ) 1,
      ∀ ε ∈ Set.Ioc 0 (1 : ℝ),
        ‖Dynamics.invSqrtStepField k x₁ ε - Dynamics.invSqrtStepField k x₂ ε‖ ≤
          0 * ‖x₁ - x₂‖) ∧
    (∀ k, ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
      ∀ ε₁ ∈ Set.Ioc 0 (1 : ℝ), ∀ ε₂ ∈ Set.Ioc 0 (1 : ℝ),
        ‖Dynamics.invSqrtStepField k x ε₁ - Dynamics.invSqrtStepField k x ε₂‖ ≤
          0 * |ε₁ - ε₂| * ‖x‖) ∧
    (∀ k, ∀ x ∈ Metric.closedBall (0 : ℝ) 1, ∀ ε ∈ Set.Ioc 0 (1 : ℝ),
      ‖Dynamics.invSqrtStepField k x ε - (Real.sqrt ((k : ℝ) + 1))⁻¹‖ ≤
        0 * ε * (1 + ‖x‖)) ∧
    (∀ x₁ ∈ Metric.closedBall (0 : ℝ) 1, ∀ x₂ ∈ Metric.closedBall (0 : ℝ) 1,
      ‖(0 : ℝ) - 0‖ ≤ 0 * ‖x₁ - x₂‖) ∧
    (∀ δ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ s N : ℕ, N₀ ≤ N →
      ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
        ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.Ico s (s + N),
          ((Real.sqrt ((k : ℝ) + 1))⁻¹ - (0 : ℝ))‖ ≤ δ) ∧
    (∀ ε : ℝ, ∀ k : ℕ,
      Dynamics.avgEulerOrbit (fun _ : ℝ ↦ 0) ε 0 k ∈ Metric.closedBall (0 : ℝ) (1 / 2)) ∧
    ¬ ∃ εT > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 εT, ∀ k : ℕ, (k : ℝ) ≤ 1 / ε →
      ‖Dynamics.eulerOrbit Dynamics.invSqrtStepField ε 0 k -
        Dynamics.avgEulerOrbit (fun _ : ℝ ↦ 0) ε 0 k‖ ≤ C * ε := by
  obtain ⟨h1, h2, h3, h4⟩ := Dynamics.invSqrtStepField_satisfies_averaging
  refine ⟨h1, fun k x _ ε₁ _ ε₂ _ ↦ by
      simp only [Dynamics.invSqrtStepField_apply, sub_self, norm_zero, zero_mul, le_refl],
    h2, h3, h4, ?_, Dynamics.not_linear_bound_invSqrtStep⟩
  intro ε k
  rw [Dynamics.avgEulerOrbit_const_of_eq_zero rfl ε k]
  exact Metric.mem_closedBall_self (by norm_num)

end Erratum5

/-! ### Erratum 6: Dither periodicity, non-expansivity, and first trigger at `k₁ = 1` -/

section Erratum6

private lemma sin_sub_sin_eq (x y : ℝ) :
    Real.sin x - Real.sin y = 2 * Real.cos ((x + y) / 2) * Real.sin ((x - y) / 2) := by
  have hx : (x + y) / 2 + (x - y) / 2 = x := by ring
  have hy : (x + y) / 2 - (x - y) / 2 = y := by ring
  have hid : Real.sin ((x + y) / 2 + (x - y) / 2) - Real.sin ((x + y) / 2 - (x - y) / 2) =
      2 * Real.cos ((x + y) / 2) * Real.sin ((x - y) / 2) := by
    rw [Real.sin_add, Real.sin_sub]; ring
  simpa only [hx, hy] using hid

/-- For `ω = ![1]` (non-resonant), `a = ![1]`, and `h = 0.1`, all frequency and non-aliasing
assumptions hold, yet `ditherVec a ω h (k + 1) ≠ ditherVec a ω h k` for every `k : ℤ` and
`ditherVec a ω h` has no nonzero integer period `p` (since `0.1 / (2π) ∉ ℚ`). -/
theorem erratum6a_dither_not_fixed_period :
    let a : Fin 1 → ℝ := ![1]
    let ω : Fin 1 → ℝ := ![1]
    let h : ℝ := 0.1
    (∀ i, a i ≠ 0) ∧ IsNonResonantFreq ω ∧ 0 < h ∧ (∀ i, ω i * h < Real.pi) ∧
      (∀ k : ℤ, ditherVec a ω h (k + 1) ≠ ditherVec a ω h k) ∧
      (∀ p : ℤ, p ≠ 0 → ditherVec a ω h (0 + p) ≠ ditherVec a ω h 0) ∧
      (∀ p : ℕ, 0 < p → ¬ ∀ k : ℤ, ditherVec a ω h (k + (p : ℤ)) = ditherVec a ω h k) := by
  intro a ω h
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by fin_cases i; norm_num [a]
  have hh : 0 < h := by norm_num [h]
  have hlt : ∀ i, ω i * h < Real.pi := fun i ↦ by
    fin_cases i
    change (1 : ℝ) * 0.1 < Real.pi
    linarith [Real.pi_gt_three]
  have hstep : ∀ k : ℤ, ditherVec a ω h (k + 1) ≠ ditherVec a ω h k := by
    intro k heq
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp only [ditherVec_apply, a, ω, h, Matrix.cons_val_zero, one_mul, Int.cast_add,
      Int.cast_one] at hc
    have hsub : Real.sin (0.1 * ((k : ℝ) + 1)) - Real.sin (0.1 * (k : ℝ)) = 0 := sub_eq_zero.mpr hc
    rw [sin_sub_sin_eq] at hsub
    have hsin_pos : 0 < Real.sin ((0.1 * ((k : ℝ) + 1) - 0.1 * (k : ℝ)) / 2) := by
      rw [show (0.1 * ((k : ℝ) + 1) - 0.1 * (k : ℝ)) / 2 = 0.05 by ring]
      exact Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    rcases mul_eq_zero.mp hsub with hcos | hsin
    · rcases mul_eq_zero.mp hcos with h2 | hcos0
      · norm_num at h2
      · obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hcos0
        have hm2 : (2 * (m : ℝ) + 1) ≠ 0 := by
          exact_mod_cast (by omega : 2 * m + 1 ≠ 0)
        refine irrational_pi ⟨(2 * k + 1 : ℚ) / (10 * (2 * m + 1)), ?_⟩
        push_cast
        have hmul : (0.1 * ((k : ℝ) + 1) + 0.1 * (k : ℝ)) / 2 =
            (2 * (k : ℝ) + 1) / 20 := by ring
        rw [hmul] at hm
        field_simp [hm2]
        linarith
    · exact hsin_pos.ne' hsin
  have hno_per_int : ∀ p : ℤ, p ≠ 0 → ditherVec a ω h (0 + p) ≠ ditherVec a ω h 0 := by
    intro p hp heq
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp only [ditherVec_apply, a, ω, h, Matrix.cons_val_zero, zero_add, Int.cast_zero, mul_zero,
      Real.sin_zero, one_mul] at hc
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hc
    have hm_ne : m ≠ 0 := by
      intro hm0; subst hm0
      have hp0 : (p : ℝ) = 0 := by linarith
      exact hp (by exact_mod_cast hp0)
    have hm_ne_r : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
    refine irrational_pi ⟨(p : ℚ) / (10 * m), ?_⟩
    push_cast
    field_simp [hm_ne_r]
    linarith
  have hno_per_nat : ∀ p : ℕ, 0 < p →
      ¬ ∀ k : ℤ, ditherVec a ω h (k + (p : ℤ)) = ditherVec a ω h k :=
    fun p hp hper ↦ hno_per_int p (Int.natCast_ne_zero.mpr hp.ne') (hper 0)
  exact ⟨ha, isNonResonantFreq_one, hh, hlt, hstep, hno_per_int, hno_per_nat⟩

/-- For `H* = !![2, 2; 2, 3]` and `K = diag(10, 1)`, `H*` and `K` are positive definite and both
`1 - h • (H* * K)` and `1 - h • (K * H*)` are Schur stable for every `h ∈ (0, 2 / 23)`, yet
`1 < ‖1 - h • (H* * K)‖` for every `h > 0`, refuting non-expansivity. -/
theorem erratum6b_nonExpansive_false :
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![2, 2; 2, 3]
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
    HStar.PosDef ∧ K.PosDef ∧
      (∀ h ∈ Set.Ioo (0 : ℝ) (2 / 23 : ℝ),
        (1 - h • (HStar * K)).IsSchurStable ∧ (1 - h • (K * HStar)).IsSchurStable) ∧
      (∀ h : ℝ, 0 < h → 1 < ‖1 - h • (HStar * K)‖) := by
  intro HStar K
  have hH : HStar.PosDef := posDef_fin2_of_entries (by norm_num) (by norm_num)
  have hH_symm : HStar.IsSymm := hH.isHermitian.isSymm
  have hK : K.PosDef := posDef_diag_fin2 (by norm_num) (by norm_num)
  have hK_symm : K.IsSymm := hK.isHermitian.isSymm
  have hHK : HStar * K = !![(20 : ℝ), 2; 20, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [HStar, K] <;> norm_num
  have hschur : ∀ h ∈ Set.Ioo (0 : ℝ) (2 / 23 : ℝ),
      (1 - h • (HStar * K)).IsSchurStable ∧ (1 - h • (K * HStar)).IsSchurStable := by
    intro h hh
    have hQ_symm : (Matrix.steinLinearMap (1 - h • (HStar * K)) K).IsSymm :=
      Matrix.isSymm_steinLinearMap _ hK_symm
    have hQ : (Matrix.steinLinearMap (1 - h • (HStar * K)) K).PosDef :=
      posDef_fin2 hQ_symm fun x hx ↦ by
        have hy_pos : 0 < 2 * (10 * x 0 + x 1) ^ 2 + x 1 ^ 2 := by
          rcases fin2_ne_zero x hx with h0 | h1
          · have : 10 * x 0 + x 1 ≠ 0 ∨ x 1 ≠ 0 := by
              by_contra hcon; push Not at hcon
              have : x 0 = 0 := by linarith [hcon.1, hcon.2]
              exact h0 this
            rcases this with h0' | h1' <;> positivity
          · positivity
        have h00 : Matrix.steinLinearMap (1 - h • (HStar * K)) K 0 0 =
            400 * h - 4400 * h ^ 2 := by
          rw [hHK]
          simp [Matrix.steinLinearMap_apply, K, Matrix.mul_apply, Fin.sum_univ_two]
          ring
        have h01 : Matrix.steinLinearMap (1 - h • (HStar * K)) K 0 1 =
            40 * h - 460 * h ^ 2 := by
          rw [hHK]
          simp [Matrix.steinLinearMap_apply, K, Matrix.mul_apply, Fin.sum_univ_two]
          ring
        have h11 : Matrix.steinLinearMap (1 - h • (HStar * K)) K 1 1 =
            6 * h - 49 * h ^ 2 := by
          rw [hHK]
          simp [Matrix.steinLinearMap_apply, K, Matrix.mul_apply, Fin.sum_univ_two]
          ring
        rw [h00, h01, h11]
        have hid : (400 * h - 4400 * h ^ 2) * x 0 ^ 2 +
              2 * (40 * h - 460 * h ^ 2) * x 0 * x 1 + (6 * h - 49 * h ^ 2) * x 1 ^ 2 =
            h * (2 - 23 * h) * (2 * (10 * x 0 + x 1) ^ 2 + x 1 ^ 2) +
              h ^ 2 * (2 * (10 * x 0) ^ 2 + 20 * x 1 ^ 2) := by ring
        rw [hid]
        have h23 : 0 < h * (2 - 23 * h) := mul_pos hh.1 (by linarith [hh.2])
        have ht1 : 0 < h * (2 - 23 * h) * (2 * (10 * x 0 + x 1) ^ 2 + x 1 ^ 2) :=
          mul_pos h23 hy_pos
        have ht2 : 0 ≤ h ^ 2 * (2 * (10 * x 0) ^ 2 + 20 * x 1 ^ 2) := by positivity
        linarith
    have hA : (1 - h • (HStar * K)).IsSchurStable :=
      Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨K, _, hK, hQ, rfl⟩
    have hAt : 1 - h • (K * HStar) = (1 - h • (HStar * K))ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
        hH_symm.eq, hK_symm.eq]
    exact ⟨hA, hAt ▸ hA.transpose⟩
  have hnorm : ∀ h : ℝ, 0 < h → 1 < ‖1 - h • (HStar * K)‖ := by
    intro h hh
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -4]
    have hu_sq : ‖u‖ ^ 2 = 17 := by
      rw [norm_sq_fin2]; simp [u]; norm_num
    have hAu : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - h • (HStar * K)) u =
        WithLp.toLp 2 ![1 - 12 * h, -4 - 8 * h] := by
      rw [hHK, toEuclideanCLM_fin2]
      ext i; fin_cases i <;> simp [u] <;> ring
    have hAu_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - h • (HStar * K)) u‖ ^ 2 =
        17 + 40 * h + 208 * h ^ 2 := by
      rw [hAu, norm_sq_fin2]; simp; ring
    have hlt_sq : ‖u‖ ^ 2 <
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - h • (HStar * K)) u‖ ^ 2 := by
      rw [hu_sq, hAu_sq]; nlinarith [sq_nonneg h]
    have hlt_norm : ‖u‖ < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - h • (HStar * K)) u‖ := by
      by_contra! hle
      have hle_sq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      linarith
    have hop := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - h • (HStar * K))) u
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hop
    have hmul : 1 * ‖u‖ < ‖1 - h • (HStar * K)‖ * ‖u‖ := by
      rw [one_mul]; exact hlt_norm.trans_le hop
    exact lt_of_mul_lt_mul_right hmul (norm_nonneg u)
  exact ⟨hH, hK, hschur, hnorm⟩

/-- On the simulation parameter choices (`Q* = 100`, `H* = !![100, 30; 30, 20]`,
`K = (0.05 : ℝ) • 1`, `θ* = ![2, 4]`, `a = ![0.1, 0.1]`, `ω = ![7, 5]`, `σ = 0.8`, `α = 1.70`)
starting at the average equilibrium `θ̃[0] = 0` (`θ̂[0] = θ*`), for every `h > 0` with `7 * h < π`,
`etGradEst ... 0 = 0`, `etGradEst ... 1 ≠ 0`, `etTriggered ... 1 = true`, and
`etNextTrigger? ... 0 = some 1`, yielding inter-event gap `k₁ - k₀ = 1 < 2`. -/
theorem erratum6c_first_trigger_at_one {h : ℝ} (hh0 : 0 < h) (hh_pi : 7 * h < Real.pi) :
    let QStar : ℝ := 100
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![100, 30; 30, 20]
    let K : Matrix (Fin 2) (Fin 2) ℝ := (0.05 : ℝ) • 1
    let thetaStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 4]
    let a : Fin 2 → ℝ := ![0.1, 0.1]
    let ω : Fin 2 → ℝ := ![7, 5]
    let σ : ℝ := 0.8
    let α : ℝ := 1.70
    let thetaTilde0 : EuclideanSpace ℝ (Fin 2) := 0
    HStar.PosDef ∧ K.PosDef ∧ (∀ i, a i ≠ 0) ∧ IsNonResonantFreq ω ∧
      (∀ i, ω i * h < Real.pi) ∧ 0 < σ ∧ σ < 1 ∧ 0 < α ∧
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = 0 ∧
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 1 ≠ 0 ∧
      etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 1 = true ∧
      etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = some 1 := by
  intro QStar HStar K thetaStar a ω σ α thetaTilde0
  have hH : HStar.PosDef := posDef_fin2_of_entries (by norm_num) (by norm_num)
  have hK : K.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [a]
  have hlt : ∀ i, ω i * h < Real.pi := fun i ↦ by
    fin_cases i
    · change (7 : ℝ) * h < Real.pi; exact hh_pi
    · change (5 : ℝ) * h < Real.pi; linarith
  have hg0 : etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = 0 := by
    ext i; fin_cases i <;> simp [etGradEst_apply, gradEst_apply, ω]
  have htt1 : etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 1 = 0 := by
    rw [etThetaTilde_succ, etThetaTilde_zero, etHeldGrad_zero, hg0, map_zero, smul_zero, sub_zero]
  have hg1_pos : 0 < etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 1 0 := by
    rw [etGradEst_apply, gradEst_apply, htt1, add_zero, quadMap_apply]
    simp only [Nat.cast_one, Fin.isValue, a, ω, Matrix.cons_val_zero, add_sub_cancel_left]
    set d := WithLp.ofLp (ditherVec ![0.1, 0.1] ![7, 5] h 1)
    have hquad : 0 ≤ d ⬝ᵥ HStar *ᵥ d := by
      simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg d
    have hy : 0 < QStar + (1 / 2 : ℝ) * (d ⬝ᵥ HStar *ᵥ d) := by
      dsimp only [QStar]; linarith
    have hsin : 0 < Real.sin (7 * h * (1 : ℤ)) := by
      rw [Int.cast_one, mul_one]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) hh_pi
    exact mul_pos hy (div_pos (mul_pos two_pos hsin) (by norm_num))
  have hg1_ne : etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 1 ≠ 0 := by
    intro h0
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [PiLp.zero_apply] at hc
    exact hg1_pos.ne' hc
  have htrig1 : etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 1 = true := by
    rw [etTriggered_succ_iff, etHeldGrad_zero, hg0, zero_sub, norm_neg]
    have hnorm_pos : 0 < ‖etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 1‖ :=
      norm_pos_iff.mpr hg1_ne
    have hsqrt_lt : Real.sqrt σ < α := by
      have hsq : σ < α ^ 2 := by dsimp only [σ, α]; norm_num
      have hs := Real.sqrt_lt_sqrt (by dsimp only [σ]; norm_num) hsq
      rwa [Real.sqrt_sq (by dsimp only [α]; norm_num)] at hs
    nlinarith
  have hnext : etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = some 1 := by
    cases hm : etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 0 with
    | none =>
      have hmem : 1 ∈ etTriggerSet QStar HStar K thetaStar a ω h σ α thetaTilde0 0 := by
        refine ⟨one_pos, ?_⟩
        simpa [etTriggered_succ_iff, etHeldGrad_zero] using htrig1
      exact absurd ⟨1, hmem⟩
        ((etNextTrigger?_eq_none_iff QStar HStar K thetaStar a ω h σ α thetaTilde0
          (etHeldGrad_zero QStar HStar K thetaStar a ω h σ α thetaTilde0)).mp hm)
    | some m =>
      obtain ⟨hm0, _, hno⟩ :=
        etNextTrigger?_some_spec QStar HStar K thetaStar a ω h σ α thetaTilde0 hm
      have hm1 : m = 1 := by
        by_contra hne
        have hlt : 1 < m := by omega
        exact Bool.false_ne_true ((hno 1 one_pos hlt).symm.trans htrig1)
      rw [hm1]
  exact ⟨hH, hK, ha, isNonResonantFreq_seven_five, hlt, by norm_num, by norm_num, by norm_num,
    hg0, hg1_ne, htrig1, hnext⟩

/-- For every step size `h ∈ (0, 4 / 11)` (such as `h = 0.01`), the parameter choice of
`erratum6c_first_trigger_at_one` additionally satisfies Schur stability of both `1 - h • (H* * K)`
and `1 - h • (K * H*)`, while still triggering at `k₁ = 1`. -/
theorem erratum6c_first_trigger_at_one_with_schur {h : ℝ} (hh0 : 0 < h) (hh_lt : h < 4 / 11) :
    let QStar : ℝ := 100
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![100, 30; 30, 20]
    let K : Matrix (Fin 2) (Fin 2) ℝ := (0.05 : ℝ) • 1
    let thetaStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 4]
    let a : Fin 2 → ℝ := ![0.1, 0.1]
    let ω : Fin 2 → ℝ := ![7, 5]
    let σ : ℝ := 0.8
    let α : ℝ := 1.70
    let thetaTilde0 : EuclideanSpace ℝ (Fin 2) := 0
    (1 - h • (HStar * K)).IsSchurStable ∧ (1 - h • (K * HStar)).IsSchurStable ∧
      etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = some 1 := by
  intro QStar HStar K thetaStar a ω σ α thetaTilde0
  have hh_pi : 7 * h < Real.pi := by linarith [Real.pi_gt_three]
  have hQ_symm : (Matrix.steinLinearMap (1 - h • (K * HStar)) 1).IsSymm :=
    Matrix.isSymm_steinLinearMap _ Matrix.isSymm_one
  have hQ : (Matrix.steinLinearMap (1 - h • (K * HStar)) 1).PosDef :=
    posDef_fin2 hQ_symm fun x hx ↦ by
      have hxH : 0 < (10 * x 0 + 3 * x 1) ^ 2 + 11 * x 1 ^ 2 := by
        rcases fin2_ne_zero x hx with h0 | h1
        · have : 10 * x 0 + 3 * x 1 ≠ 0 ∨ x 1 ≠ 0 := by
            by_contra hcon; push Not at hcon
            have : x 0 = 0 := by linarith [hcon.1, hcon.2]
            exact h0 this
          rcases this with h0' | h1' <;> positivity
        · positivity
      have h00 : Matrix.steinLinearMap (1 - h • (K * HStar)) 1 0 0 =
          10 * h - (109 / 4 : ℝ) * h ^ 2 := by
        simp [Matrix.steinLinearMap_apply, HStar, K, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      have h01 : Matrix.steinLinearMap (1 - h • (K * HStar)) 1 0 1 =
          3 * h - 9 * h ^ 2 := by
        simp [Matrix.steinLinearMap_apply, HStar, K, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      have h11 : Matrix.steinLinearMap (1 - h • (K * HStar)) 1 1 1 =
          2 * h - (13 / 4 : ℝ) * h ^ 2 := by
        simp [Matrix.steinLinearMap_apply, HStar, K, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [h00, h01, h11]
      have hid : (10 * h - (109 / 4 : ℝ) * h ^ 2) * x 0 ^ 2 +
            2 * (3 * h - 9 * h ^ 2) * x 0 * x 1 + (2 * h - (13 / 4 : ℝ) * h ^ 2) * x 1 ^ 2 =
          0.0025 * h * (40 - 110 * h) * ((10 * x 0 + 3 * x 1) ^ 2 + 11 * x 1 ^ 2) +
            0.0025 * h ^ 2 * (100 * (x 0 - 3 * x 1) ^ 2) := by ring
      rw [hid]
      have hc1 : 0 < 0.0025 * h * (40 - 110 * h) :=
        mul_pos (mul_pos (by norm_num) hh0) (by linarith)
      have ht1 : 0 < 0.0025 * h * (40 - 110 * h) * ((10 * x 0 + 3 * x 1) ^ 2 + 11 * x 1 ^ 2) :=
        mul_pos hc1 hxH
      have ht2 : 0 ≤ 0.0025 * h ^ 2 * (100 * (x 0 - 3 * x 1) ^ 2) := by positivity
      linarith
  have hA1 : (1 - h • (K * HStar)).IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨1, _, Matrix.PosDef.one, hQ, rfl⟩
  have hcomm : K * HStar = HStar * K := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, HStar]
  have hA2 : (1 - h • (HStar * K)).IsSchurStable := by rwa [← hcomm]
  exact ⟨hA2, hA1, (erratum6c_first_trigger_at_one hh0 hh_pi).2.2.2.2.2.2.2.2.2.2.2⟩

end Erratum6

end Papers.arxiv_2607_25223
