module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Gonzalez, "Commutative
   Factorization of Nonlinear Second-Order Differential Equations: Theory and Applications",
   arXiv:2609.06932 (v1), https://arxiv.org/abs/2609.06932. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06932.Defs
public import Papers.arxiv_2609_06932.EmdenOscillator
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Hypergeometric Form `eq18` of the Generalized Emden Oscillator (`arXiv:2609.06932v1`, Sec. 4.3)

Formalizes the hypergeometric closed form `\label{eq18}` (lines 401–406 of
`CommutativeFactorizationTheory1.tex`) in Section 4.3 of Gabriel Gonzalez, *"Commutative
Factorization of Nonlinear Second-Order Differential Equations: Theory and Applications"*
(`arXiv:2609.06932v1`, 2026) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Hypergeometric derivative identity**: for all `N ≥ 1` and `|u| < 1`,
   $\frac{d}{du}\bigl[u^N \, _2F_1(1/2, N; N+1; u)\bigr] = \frac{N u^{N-1}}{\sqrt{1 - u}}$,
   proved via `hasDerivAt_ordinaryHypergeometric`, `hasSum_ordinaryHypergeometric`, and
   `Real.ordinaryHypergeometric_euler_transform`.
2. **Half-period identity and validity on `sin > 0`**: `emdenEq18FixedExp` satisfies `eq16` and
   `IsGeneralizedEmdenSolOn` (`eq15`) on `{t | 0 < sin(ω(t + δ)) ∧ ...}` and equals a shifted
   `emdenGlobalSol` on both `sin > 0` and (with opposite `k`) `sin < 0`.
3. **Erratum 1 (`eq18` denominator exponent `2l + 1`)**: at `l = 1, m = 0, ω = 1, k = 1, δ = 0,
   λ = 10` on `Ioo 0 (π / 2)`, literal `emdenEq18Literal` (with exponent `2l + 1`) fails both
   `eq16` and `eq15` (`emdenEq18Literal_counterexample`).
4. **Erratum 2 (`eq18` sign reversal on `sin < 0` and cusp at `sin = 0`)**: `emdenEq18FixedExp`
   solves the `-k` equation on `sin < 0` (failing both `eq16` and `eq15` for `k = 1`,
   `emdenEq18FixedExp_sin_neg_counterexample`), and at `l = 1, m = 0, δ = 0` has an explicit
   `|sin(ω t)|` cusp, failing differentiability at `t = 0` whenever `k ≠ 0` and `ω ≠ 0`
   (`not_differentiableAt_emdenHypergeomBracket_zero`,
   `not_differentiableAt_emdenEq18FixedExp_zero`).
5. **Sharp global repair**: `emdenEq18Signed` inserts the sign of `sin(ω(t + δ))` around the
   half-period integral shift and coincides everywhere on `ℝ` with `emdenGlobalSol`
   (`emdenEq18Signed_eq_emdenGlobalSol`), inheriting global `2π/ω`-periodicity and smoothness.

## Main declarations

* `Papers.arxiv_2609_06932.hasDerivAt_pow_mul_ordinaryHypergeometric`
* `Papers.arxiv_2609_06932.emdenHypergeomTerm`,
  `Papers.arxiv_2609_06932.emdenHypergeomBracket`,
  `Papers.arxiv_2609_06932.emdenEq18Literal`,
  `Papers.arxiv_2609_06932.emdenEq18FixedExp`,
  `Papers.arxiv_2609_06932.emdenEq18Signed`
* `Papers.arxiv_2609_06932.hasDerivAt_emdenHypergeomBracket_pos`,
  `Papers.arxiv_2609_06932.hasDerivAt_emdenHypergeomBracket_neg`
* `Papers.arxiv_2609_06932.emdenEq18FixedExp_eq_emdenGlobalSol_of_sin_pos`,
  `Papers.arxiv_2609_06932.isGeneralizedEmdenSolOn_emdenEq18FixedExp_pos`
* `Papers.arxiv_2609_06932.emdenEq18Literal_counterexample`,
  `Papers.arxiv_2609_06932.emdenEq18FixedExp_sin_neg_counterexample`,
  `Papers.arxiv_2609_06932.not_differentiableAt_emdenHypergeomBracket_zero`,
  `Papers.arxiv_2609_06932.not_differentiableAt_emdenEq18FixedExp_zero`
* `Papers.arxiv_2609_06932.emdenEq18Signed_eq_emdenGlobalSol`,
  `Papers.arxiv_2609_06932.isGeneralizedEmdenSol_emdenEq18Signed_zero`
-/

public section

namespace Papers.arxiv_2609_06932

open Filter MeasureTheory Topology

/-! ### 1. Hypergeometric Derivative Identity on `|u| < 1` -/

section HypergeometricIdentity

/-- Hypergeometric building block `G_N(u) = u^N * ₂F₁(1/2, N; N+1; u)` appearing in `eq18`. -/
noncomputable def emdenHypergeomTerm (N : ℕ) (u : ℝ) : ℝ :=
  u ^ N * ordinaryHypergeometric (1 / 2 : ℝ) (N : ℝ) ((N : ℝ) + 1) u

/-- Defining equality for `emdenHypergeomTerm`. -/
theorem emdenHypergeomTerm_def (N : ℕ) :
    emdenHypergeomTerm N =
      fun u ↦ u ^ N * ordinaryHypergeometric (1 / 2 : ℝ) (N : ℝ) ((N : ℝ) + 1) u := by rfl

/-- Pointwise evaluation formula for `emdenHypergeomTerm`. -/
@[simp, grind =]
theorem emdenHypergeomTerm_apply (N : ℕ) (u : ℝ) :
    emdenHypergeomTerm N u =
      u ^ N * ordinaryHypergeometric (1 / 2 : ℝ) (N : ℝ) ((N : ℝ) + 1) u := by rfl

private lemma ordinaryHypergeometric_one_half_one_one {u : ℝ} (hu : |u| < 1) :
    ordinaryHypergeometric (1 / 2 : ℝ) 1 1 u = 1 / Real.sqrt (1 - u) := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have htr := Real.ordinaryHypergeometric_euler_transform (1 / 2 : ℝ) 1 hc hu
  have hzero : ordinaryHypergeometric ((1 : ℝ) - 1 / 2) ((1 : ℝ) - 1) 1 u = 1 := by
    rw [sub_self, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
    rw [tsum_eq_single (0 : ℕ) fun n hn ↦ ?_]
    · simp
    · have hp : (ascPochhammer ℝ n).eval (0 : ℝ) = 0 :=
        (ascPochhammer_eval_eq_zero_iff n (0 : ℝ)).2 ⟨0, Nat.pos_of_ne_zero hn, by simp⟩
      simp [hp]
  have h1u : 0 < 1 - u := sub_pos.mpr (abs_lt.mp hu).2
  rw [htr, hzero, mul_one, show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg h1u.le, Real.sqrt_eq_rpow, inv_eq_one_div]

private lemma ascPochhammer_nat_add_ratio (N n : ℕ) :
    ((ascPochhammer ℝ n).eval ((N : ℝ) + 1))⁻¹ * (ascPochhammer ℝ n).eval (N : ℝ) =
      (N : ℝ) / ((N : ℝ) + (n : ℝ)) ∨ N = 0 := by
  by_cases hN : N = 0
  · exact Or.inr hN
  · refine Or.inl ?_
    have hmul : (N : ℝ) * (ascPochhammer ℝ n).eval ((N : ℝ) + 1) =
        ((N : ℝ) + (n : ℝ)) * (ascPochhammer ℝ n).eval (N : ℝ) := by
      have h1 : (ascPochhammer ℝ (n + 1)).eval (N : ℝ) =
          (N : ℝ) * (ascPochhammer ℝ n).eval ((N : ℝ) + 1) := by
        have hx : (Polynomial.X + 1 : Polynomial ℝ) =
            (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hx,
          ascPochhammer_eval_comp]
        simp
      have h2 : (ascPochhammer ℝ (n + 1)).eval (N : ℝ) =
          (ascPochhammer ℝ n).eval (N : ℝ) * ((N : ℝ) + (n : ℝ)) := by
        rw [ascPochhammer_succ_eval]
      linarith
    have hN1 : (ascPochhammer ℝ n).eval ((N : ℝ) + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩
      linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k]
    have hNn : (N : ℝ) + (n : ℝ) ≠ 0 := by
      have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    field_simp [hN1, hNn]
    linarith

private lemma ascPochhammer_eval_one_nat (m : ℕ) :
    (ascPochhammer ℝ m).eval (1 : ℝ) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma coeff_combination_eq (N : ℕ) (hN : 1 ≤ N) (u : ℝ) (n : ℕ) :
    (N : ℝ) * ordinaryHypergeometricCoefficient (1 / 2 : ℝ) N ((N : ℝ) + 1) (n + 1) *
        u ^ (n + 1) +
      ((1 / 2 : ℝ) * N / ((N : ℝ) + 1) *
        ordinaryHypergeometricCoefficient (3 / 2 : ℝ) ((N : ℝ) + 1) ((N : ℝ) + 2) n *
        u ^ (n + 1)) =
      (N : ℝ) * ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 1 (n + 1) * u ^ (n + 1) := by
  have hN0 : N ≠ 0 := by omega
  have hrat1 : ((ascPochhammer ℝ (n + 1)).eval ((N : ℝ) + 1))⁻¹ *
      (ascPochhammer ℝ (n + 1)).eval (N : ℝ) = (N : ℝ) / ((N : ℝ) + ((n + 1 : ℕ) : ℝ)) :=
    (ascPochhammer_nat_add_ratio N (n + 1)).resolve_right hN0
  have hrat2 : ((ascPochhammer ℝ n).eval (((N + 1 : ℕ) : ℝ) + 1))⁻¹ *
      (ascPochhammer ℝ n).eval ((N + 1 : ℕ) : ℝ) =
      ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) + (n : ℝ)) :=
    (ascPochhammer_nat_add_ratio (N + 1) n).resolve_right (Nat.succ_ne_zero N)
  have hp_half : (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) =
      (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
    have hx : (Polynomial.X + 1 : Polynomial ℝ) =
        (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hx,
      ascPochhammer_eval_comp]
    norm_num
  have hp_one := ascPochhammer_eval_one_nat (n + 1)
  have hNn : (N : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  simp only [ordinaryHypergeometricCoefficient]
  rw [show ((N : ℝ) + 2 : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  have h1 : (((n + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ (n + 1)).eval (N : ℝ) *
      ((ascPochhammer ℝ (n + 1)).eval ((N : ℝ) + 1))⁻¹) =
      ((n + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) *
        ((N : ℝ) / ((N : ℝ) + ((n + 1 : ℕ) : ℝ))) := by
    rw [← hrat1]; ring
  have h2 : ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (3 / 2 : ℝ) *
      (ascPochhammer ℝ n).eval ((N : ℝ) + 1) *
      ((ascPochhammer ℝ n).eval (((N + 1 : ℕ) : ℝ) + 1))⁻¹) =
      (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (3 / 2 : ℝ) *
        (((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) + (n : ℝ))) := by
    rw [← Nat.cast_add_one N, ← hrat2]; ring
  have h3 : (((n + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ (n + 1)).eval (1 : ℝ) *
      ((ascPochhammer ℝ (n + 1)).eval (1 : ℝ))⁻¹) =
      ((n + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) := by
    rw [hp_one]; field_simp [hfac]
  rw [h1, h2, h3, hp_half, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp [hN1, hNn, hn1, hfacn]
  ring

/-- **Hypergeometric derivative identity**: for all `N ≥ 1` and `|u| < 1`,
$\frac{d}{du}\bigl[u^N \, _2F_1(1/2, N; N+1; u)\bigr] = \frac{N u^{N-1}}{\sqrt{1 - u}}$. -/
theorem hasDerivAt_pow_mul_ordinaryHypergeometric {N : ℕ} (hN : 1 ≤ N) {u : ℝ}
    (hu : |u| < 1) :
    HasDerivAt (emdenHypergeomTerm N) (N * u ^ (N - 1) / Real.sqrt (1 - u)) u := by
  have hc : ∀ n : ℕ, ((N : ℝ) + 1) + n ≠ 0 := fun n ↦ by positivity
  have hu_norm : ‖u‖ < 1 := by simpa [Real.norm_eq_abs] using hu
  have hF := hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (N : ℝ) hc hu_norm
  have hpow := hasDerivAt_pow N u
  have hprod := (hpow.fun_mul hF).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ (emdenHypergeomTerm_apply N v).symm)
  refine hprod.congr_deriv ?_
  have hsum1 := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (N : ℝ) ((N : ℝ) + 1) hu_norm
  have hsum2 := hasSum_ordinaryHypergeometric (3 / 2 : ℝ) ((N : ℝ) + 1) ((N : ℝ) + 2) hu_norm
  have hsum_ref := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 : ℝ) (1 : ℝ) hu_norm
  let f₁ : ℕ → ℝ := fun n ↦
    (N : ℝ) * ordinaryHypergeometricCoefficient (1 / 2 : ℝ) N ((N : ℝ) + 1) n * u ^ n
  let f₂ : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else
      (1 / 2 : ℝ) * N / ((N : ℝ) + 1) *
        ordinaryHypergeometricCoefficient (3 / 2 : ℝ) ((N : ℝ) + 1) ((N : ℝ) + 2) (n - 1) * u ^ n
  let f₃ : ℕ → ℝ := fun n ↦
    (N : ℝ) * ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 1 n * u ^ n
  have hf1 : HasSum f₁ ((N : ℝ) * ordinaryHypergeometric (1 / 2 : ℝ) N ((N : ℝ) + 1) u) :=
    (hsum1.mul_left (N : ℝ)).congr_fun fun n ↦ by dsimp only [f₁]; ring
  have hf2 : HasSum f₂ (u * ((1 / 2 : ℝ) * N / ((N : ℝ) + 1) *
      ordinaryHypergeometric (3 / 2 : ℝ) ((N : ℝ) + 1) ((N : ℝ) + 2) u)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, f₂, ↓reduceIte, sub_zero,
      Nat.add_one_ne_zero, Nat.add_sub_cancel]
    exact ((hsum2.mul_left ((1 / 2 : ℝ) * N / ((N : ℝ) + 1))).mul_left u).congr_fun fun m ↦ by
      rw [pow_succ]; ring
  have hf3 : HasSum f₃ ((N : ℝ) * ordinaryHypergeometric (1 / 2 : ℝ) 1 1 u) :=
    (hsum_ref.mul_left (N : ℝ)).congr_fun fun n ↦ by dsimp only [f₃]; ring
  have hcomb : ∀ n : ℕ, f₁ n + f₂ n = f₃ n := fun n ↦ by
    cases n with
    | zero =>
      simp only [f₁, f₂, f₃, ordinaryHypergeometricCoefficient, Nat.factorial_zero, Nat.cast_one,
        inv_one, ascPochhammer_zero, Polynomial.eval_one, mul_one, pow_zero, ↓reduceIte, add_zero]
    | succ m =>
      simp only [f₁, f₂, f₃, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact coeff_combination_eq N hN u m
  have hsum_eq :
      (N : ℝ) * ordinaryHypergeometric (1 / 2 : ℝ) N ((N : ℝ) + 1) u +
        u * ((1 / 2 : ℝ) * N / ((N : ℝ) + 1) *
          ordinaryHypergeometric (3 / 2 : ℝ) ((N : ℝ) + 1) ((N : ℝ) + 2) u) =
        (N : ℝ) * ordinaryHypergeometric (1 / 2 : ℝ) 1 1 u :=
    ((hf1.add hf2).congr_fun fun n ↦ (hcomb n).symm).unique hf3
  rw [ordinaryHypergeometric_one_half_one_one hu] at hsum_eq
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show ((N : ℝ) + 1) + 1 = (N : ℝ) + 2 by ring]
  rw [show u ^ N = u ^ (N - 1) * u by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_add, pow_one]]
  linear_combination u ^ (N - 1) * hsum_eq

end HypergeometricIdentity

/-! ### 2. Definitions and Sign-Sensitive Derivatives for `eq18` -/

section Eq18DefinitionsAndDerivatives

/-- Hypergeometric denominator bracket in `eq18`:
$\lambda - \frac{k(2l + 1)}{2N\omega} \cos^{2N}(\omega(t + \delta)) \,
_2F_1\!\left(\frac{1}{2}, N; N+1; \cos^2(\omega(t + \delta))\right)$. -/
noncomputable def emdenHypergeomBracket (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) : ℝ :=
  lam - k * (2 * (l : ℝ) + 1) / (2 * (emdenN l m : ℝ) * ω) *
    emdenHypergeomTerm (emdenN l m) (Real.cos (ω * (t + δ)) ^ 2)

/-- Defining equality for `emdenHypergeomBracket`. -/
theorem emdenHypergeomBracket_def (k ω δ lam : ℝ) (l m : ℕ) :
    emdenHypergeomBracket k ω δ lam l m = fun t ↦
      lam - k * (2 * (l : ℝ) + 1) / (2 * (emdenN l m : ℝ) * ω) *
        emdenHypergeomTerm (emdenN l m) (Real.cos (ω * (t + δ)) ^ 2) := by rfl

/-- Pointwise evaluation formula for `emdenHypergeomBracket`. -/
@[simp, grind =]
theorem emdenHypergeomBracket_apply (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) :
    emdenHypergeomBracket k ω δ lam l m t =
      lam - k * (2 * (l : ℝ) + 1) / (2 * (emdenN l m : ℝ) * ω) *
        emdenHypergeomTerm (emdenN l m) (Real.cos (ω * (t + δ)) ^ 2) := by rfl

/-- Literal `eq18` formula from `CommutativeFactorizationTheory1.tex:403` (exponent `2l + 1`). -/
noncomputable def emdenEq18Literal (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) : ℝ :=
  Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
    (emdenHypergeomBracket k ω δ lam l m t) ^ (2 * l + 1)

/-- Defining equality for `emdenEq18Literal`. -/
theorem emdenEq18Literal_def (k ω δ lam : ℝ) (l m : ℕ) :
    emdenEq18Literal k ω δ lam l m = fun t ↦
      Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
        (emdenHypergeomBracket k ω δ lam l m t) ^ (2 * l + 1) := by rfl

/-- Pointwise evaluation formula for `emdenEq18Literal`. -/
@[simp, grind =]
theorem emdenEq18Literal_apply (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) :
    emdenEq18Literal k ω δ lam l m t =
      Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
        (emdenHypergeomBracket k ω δ lam l m t) ^ (2 * l + 1) := by rfl

/-- Reciprocal-exponent form of `eq18` (exponent `1 / (2l + 1)` instead of `2l + 1`). -/
noncomputable def emdenEq18FixedExp (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) : ℝ :=
  Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
    (emdenHypergeomBracket k ω δ lam l m t) ^ (1 / (2 * (l : ℝ) + 1))

/-- Defining equality for `emdenEq18FixedExp`. -/
theorem emdenEq18FixedExp_def (k ω δ lam : ℝ) (l m : ℕ) :
    emdenEq18FixedExp k ω δ lam l m = fun t ↦
      Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
        (emdenHypergeomBracket k ω δ lam l m t) ^ (1 / (2 * (l : ℝ) + 1)) := by rfl

/-- Pointwise evaluation formula for `emdenEq18FixedExp`. -/
@[simp, grind =]
theorem emdenEq18FixedExp_apply (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) :
    emdenEq18FixedExp k ω δ lam l m t =
      Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
        (emdenHypergeomBracket k ω δ lam l m t) ^ (1 / (2 * (l : ℝ) + 1)) := by rfl

private lemma hasDerivAt_emdenHypergeomTerm_cosSq (N : ℕ) (hN : 1 ≤ N) (ω δ t : ℝ)
    (hsin : Real.sin (ω * (t + δ)) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ emdenHypergeomTerm N (Real.cos (ω * (s + δ)) ^ 2))
      (-2 * (N : ℝ) * ω * Real.cos (ω * (t + δ)) ^ (2 * N - 1) *
        (Real.sin (ω * (t + δ)) / |Real.sin (ω * (t + δ))|)) t := by
  have hcos_sq_lt : |Real.cos (ω * (t + δ)) ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _), Real.cos_sq']
    nlinarith [sq_pos_of_ne_zero hsin]
  have hG := hasDerivAt_pow_mul_ordinaryHypergeometric hN hcos_sq_lt
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * (s + δ)))
      (-ω * Real.sin (ω * (t + δ))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * (s + δ)) ω t :=
      (((hasDerivAt_id t).add_const δ).const_mul ω).congr_deriv (by ring)
    exact hlin.cos.congr_deriv (by ring)
  have hinner : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * (s + δ)) ^ 2)
      (2 * Real.cos (ω * (t + δ)) * (-ω * Real.sin (ω * (t + δ)))) t := by
    simpa [pow_one] using hcos.fun_pow 2
  refine (hG.comp t hinner).congr_deriv ?_
  have hsqrt : Real.sqrt (1 - Real.cos (ω * (t + δ)) ^ 2) = |Real.sin (ω * (t + δ))| := by
    rw [Real.cos_sq', show 1 - (1 - Real.sin (ω * (t + δ)) ^ 2) = Real.sin (ω * (t + δ)) ^ 2 by
      ring, Real.sqrt_sq_eq_abs]
  have hpow_eq : (Real.cos (ω * (t + δ)) ^ 2) ^ (N - 1) * Real.cos (ω * (t + δ)) =
      Real.cos (ω * (t + δ)) ^ (2 * N - 1) := by
    rw [← pow_mul, show 2 * (N - 1) = 2 * N - 2 by omega,
      show Real.cos (ω * (t + δ)) ^ (2 * N - 2) * Real.cos (ω * (t + δ)) =
        Real.cos (ω * (t + δ)) ^ (2 * N - 2 + 1) by rw [pow_succ],
      show 2 * N - 2 + 1 = 2 * N - 1 by omega]
  have habs_ne : |Real.sin (ω * (t + δ))| ≠ 0 := abs_ne_zero.mpr hsin
  rw [hsqrt, ← hpow_eq]
  field_simp [habs_ne]

private lemma hasDerivAt_emdenHypergeomBracket_sgn {k ω δ lam : ℝ} {l m : ℕ} {t : ℝ}
    (hω : ω ≠ 0) (hsin : Real.sin (ω * (t + δ)) ≠ 0) :
    HasDerivAt (emdenHypergeomBracket k ω δ lam l m)
      (k * (2 * (l : ℝ) + 1) * Real.cos (ω * (t + δ)) ^ (2 * emdenN l m - 1) *
        (Real.sin (ω * (t + δ)) / |Real.sin (ω * (t + δ))|)) t := by
  have hN : (emdenN l m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := emdenN_pos l m; omega)
  have hd := ((hasDerivAt_emdenHypergeomTerm_cosSq (emdenN l m) (emdenN_pos l m) ω δ t
    hsin).const_mul (k * (2 * (l : ℝ) + 1) / (2 * (emdenN l m : ℝ) * ω))).const_sub lam
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    (emdenHypergeomBracket_apply k ω δ lam l m s).symm)).congr_deriv ?_
  field_simp [hN, hω]

/-- Derivative of `emdenHypergeomBracket` when `sin(ω(t + δ)) > 0`: agrees with
`+k(2l + 1) cos^{2N-1}(ω(t + δ))`. -/
theorem hasDerivAt_emdenHypergeomBracket_pos {k ω δ lam : ℝ} {l m : ℕ} {t : ℝ}
    (hω : ω ≠ 0) (hsin : 0 < Real.sin (ω * (t + δ))) :
    HasDerivAt (emdenHypergeomBracket k ω δ lam l m)
      (k * (2 * (l : ℝ) + 1) * Real.cos (ω * (t + δ)) ^ (2 * emdenN l m - 1)) t := by
  refine (hasDerivAt_emdenHypergeomBracket_sgn hω hsin.ne').congr_deriv ?_
  rw [abs_of_pos hsin, div_self hsin.ne', mul_one]

/-- Derivative of `emdenHypergeomBracket` when `sin(ω(t + δ)) < 0`: picks up a minus sign,
giving `-k(2l + 1) cos^{2N-1}(ω(t + δ))`. -/
theorem hasDerivAt_emdenHypergeomBracket_neg {k ω δ lam : ℝ} {l m : ℕ} {t : ℝ}
    (hω : ω ≠ 0) (hsin : Real.sin (ω * (t + δ)) < 0) :
    HasDerivAt (emdenHypergeomBracket k ω δ lam l m)
      (-k * (2 * (l : ℝ) + 1) * Real.cos (ω * (t + δ)) ^ (2 * emdenN l m - 1)) t := by
  refine (hasDerivAt_emdenHypergeomBracket_sgn hω hsin.ne).congr_deriv ?_
  rw [abs_of_neg hsin, div_neg_eq_neg_div, div_self hsin.ne]
  ring

end Eq18DefinitionsAndDerivatives

/-! ### 3. Exact Half-Period Identity Relating `eq18` and `emdenGlobalSol` -/

section HalfPeriodBridge

private lemma hasDerivAt_hypergeom_plus_global (N : ℕ) (hN : 1 ≤ N) {θ : ℝ}
    (hsin : 0 < Real.sin θ) :
    HasDerivAt (fun s : ℝ ↦
        2 * (N : ℝ) * emdenGlobalIntegral N s + emdenHypergeomTerm N (Real.cos s ^ 2)) 0 θ := by
  have hI := (hasDerivAt_emdenGlobalIntegral N θ).const_mul (2 * (N : ℝ))
  have hG : HasDerivAt (fun s : ℝ ↦ emdenHypergeomTerm N (Real.cos s ^ 2))
      (-2 * (N : ℝ) * 1 * Real.cos (1 * (θ + 0)) ^ (2 * N - 1) *
        (Real.sin (1 * (θ + 0)) / |Real.sin (1 * (θ + 0))|)) θ := by
    simpa [one_mul, add_zero] using hasDerivAt_emdenHypergeomTerm_cosSq N hN 1 0 θ (by
      simpa using hsin.ne')
  refine (hI.fun_add hG).congr_deriv ?_
  simp only [add_zero, one_mul, mul_one, abs_of_pos hsin, div_self hsin.ne']
  ring

private lemma emdenGlobalIntegral_neg (N : ℕ) (θ : ℝ) :
    emdenGlobalIntegral N (-θ) = -emdenGlobalIntegral N θ := by
  rw [emdenGlobalIntegral_apply, emdenGlobalIntegral_apply]
  have h := intervalIntegral.integral_comp_neg (a := -θ) (b := 0)
    (fun s : ℝ ↦ Real.cos s ^ (2 * N - 1))
  simp only [neg_neg, neg_zero, Real.cos_neg] at h
  rw [intervalIntegral.integral_symm 0 (-θ)] at h
  linarith

/-- Half-period conservation law on `0 < sin θ`: for all `N ≥ 1` and `θ` with `0 < sin θ`,
`2 * N * emdenGlobalIntegral N θ + emdenHypergeomTerm N (cos θ ^ 2) = 2 * N * I_N(π/2)`. -/
theorem two_mul_globalIntegral_add_hypergeomTerm_of_sin_pos {N : ℕ} (hN : 1 ≤ N) {θ : ℝ}
    (hsin : 0 < Real.sin θ) :
    2 * (N : ℝ) * emdenGlobalIntegral N θ + emdenHypergeomTerm N (Real.cos θ ^ 2) =
      2 * (N : ℝ) * emdenGlobalIntegral N (Real.pi / 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ_eq : θ = θ₀ + (k : ℤ) • (2 * Real.pi) := by
    dsimp only [θ₀]; rw [zsmul_eq_mul]; ring
  have hper_I : emdenGlobalIntegral N θ = emdenGlobalIntegral N θ₀ := by
    conv_lhs => rw [hθ_eq]
    exact (periodic_emdenGlobalIntegral hN).zsmul k θ₀
  have hcos_eq : Real.cos θ = Real.cos θ₀ := by
    conv_lhs => rw [hθ_eq]
    exact Real.cos_periodic.zsmul k θ₀
  have hsin_eq : Real.sin θ = Real.sin θ₀ := by
    conv_lhs => rw [hθ_eq]
    exact Real.sin_periodic.zsmul k θ₀
  have h0_le : 0 ≤ θ₀ := by
    dsimp only [θ₀, k]; nlinarith [(le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))]
  have h_lt : θ₀ < 2 * Real.pi := by
    dsimp only [θ₀, k]
    nlinarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]
  have hsin₀ : 0 < Real.sin θ₀ := hsin_eq ▸ hsin
  have hθ₀_pos : 0 < θ₀ := lt_of_le_of_ne h0_le fun h0 ↦ by
    rw [← h0, Real.sin_zero] at hsin₀; exact lt_irrefl _ hsin₀
  have hθ₀_pi : θ₀ < Real.pi := by
    by_contra hpi; push Not at hpi
    rcases eq_or_lt_of_le hpi with hpi_eq | hgt
    · rw [← hpi_eq, Real.sin_pi] at hsin₀; exact lt_irrefl 0 hsin₀
    · have hpos : 0 < Real.sin (θ₀ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith)
      have hsin_neg : Real.sin θ₀ = -Real.sin (θ₀ - Real.pi) := by
        have := Real.sin_add_pi (θ₀ - Real.pi)
        rw [sub_add_cancel] at this
        exact this
      linarith
  let F : ℝ → ℝ := fun s ↦
    2 * (N : ℝ) * emdenGlobalIntegral N s + emdenHypergeomTerm N (Real.cos s ^ 2)
  have hder : ∀ s ∈ Set.uIcc θ₀ (Real.pi / 2), HasDerivAt F 0 s := fun s hs ↦ by
    have hmin : 0 < min θ₀ (Real.pi / 2) := lt_min hθ₀_pos (by positivity)
    have hmax : max θ₀ (Real.pi / 2) < Real.pi := max_lt hθ₀_pi (by linarith [Real.pi_pos])
    rw [Set.mem_uIcc] at hs
    have hs_pos : 0 < s := by
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [min_le_left θ₀ (Real.pi / 2),
        min_le_right θ₀ (Real.pi / 2)]
    have hs_pi : s < Real.pi := by
      rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [le_max_left θ₀ (Real.pi / 2),
        le_max_right θ₀ (Real.pi / 2)]
    exact hasDerivAt_hypergeom_plus_global N hN (Real.sin_pos_of_pos_of_lt_pi hs_pos hs_pi)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have hF_const : F θ₀ = F (Real.pi / 2) := by linarith
  dsimp only [F] at hF_const
  have hG0 : emdenHypergeomTerm N (Real.cos (Real.pi / 2) ^ 2) = 0 := by
    rw [Real.cos_pi_div_two, zero_pow two_ne_zero, emdenHypergeomTerm_apply,
      zero_pow (by omega : N ≠ 0), zero_mul]
  rw [hG0, add_zero] at hF_const
  rw [hper_I, hcos_eq]; exact hF_const

/-- Half-period conservation law on `sin θ < 0`: for all `N ≥ 1` and `θ` with `sin θ < 0`,
`2 * N * emdenGlobalIntegral N θ - emdenHypergeomTerm N (cos θ ^ 2) = -2 * N * I_N(π/2)`. -/
theorem two_mul_globalIntegral_sub_hypergeomTerm_of_sin_neg {N : ℕ} (hN : 1 ≤ N) {θ : ℝ}
    (hsin : Real.sin θ < 0) :
    2 * (N : ℝ) * emdenGlobalIntegral N θ - emdenHypergeomTerm N (Real.cos θ ^ 2) =
      -(2 * (N : ℝ) * emdenGlobalIntegral N (Real.pi / 2)) := by
  have hpos : 0 < Real.sin (-θ) := by rw [Real.sin_neg]; linarith
  have h := two_mul_globalIntegral_add_hypergeomTerm_of_sin_pos hN hpos
  rw [Real.cos_neg, emdenGlobalIntegral_neg] at h
  linarith

/-- On `0 < sin(ω(t + δ))`, `emdenHypergeomBracket` equals `emdenGlobalBracket` with constant shift
`lam - k * (2l + 1) / ω * I_N(π / 2)`. -/
theorem emdenHypergeomBracket_eq_emdenGlobalBracket_of_sin_pos
    {k ω δ lam : ℝ} {l m : ℕ} {t : ℝ} (hω : ω ≠ 0)
    (hsin : 0 < Real.sin (ω * (t + δ))) :
    emdenHypergeomBracket k ω δ lam l m t =
      emdenGlobalBracket k ω δ
        (lam - k * (2 * (l : ℝ) + 1) / ω *
          emdenGlobalIntegral (emdenN l m) (Real.pi / 2)) l m t := by
  have hN : (emdenN l m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := emdenN_pos l m; omega)
  have hcon := two_mul_globalIntegral_add_hypergeomTerm_of_sin_pos (emdenN_pos l m) hsin
  rw [emdenHypergeomBracket_apply, emdenGlobalBracket_apply]
  have hG : emdenHypergeomTerm (emdenN l m) (Real.cos (ω * (t + δ)) ^ 2) =
      2 * (emdenN l m : ℝ) * emdenGlobalIntegral (emdenN l m) (Real.pi / 2) -
        2 * (emdenN l m : ℝ) * emdenGlobalIntegral (emdenN l m) (ω * (t + δ)) := by linarith
  rw [hG]; field_simp [hN, hω]; ring

/-- On `sin(ω(t + δ)) < 0`, `emdenHypergeomBracket` equals the `(-k)`-bracket with constant shift
`lam - k * (2l + 1) / ω * I_N(π / 2)`. -/
theorem emdenHypergeomBracket_eq_neg_k_emdenGlobalBracket_of_sin_neg
    {k ω δ lam : ℝ} {l m : ℕ} {t : ℝ} (hω : ω ≠ 0)
    (hsin : Real.sin (ω * (t + δ)) < 0) :
    emdenHypergeomBracket k ω δ lam l m t =
      emdenGlobalBracket (-k) ω δ
        (lam - k * (2 * (l : ℝ) + 1) / ω *
          emdenGlobalIntegral (emdenN l m) (Real.pi / 2)) l m t := by
  have hN : (emdenN l m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := emdenN_pos l m; omega)
  have hcon := two_mul_globalIntegral_sub_hypergeomTerm_of_sin_neg (emdenN_pos l m) hsin
  rw [emdenHypergeomBracket_apply, emdenGlobalBracket_apply]
  have hG : emdenHypergeomTerm (emdenN l m) (Real.cos (ω * (t + δ)) ^ 2) =
      2 * (emdenN l m : ℝ) * emdenGlobalIntegral (emdenN l m) (Real.pi / 2) +
        2 * (emdenN l m : ℝ) * emdenGlobalIntegral (emdenN l m) (ω * (t + δ)) := by linarith
  rw [hG]; field_simp [hN, hω]; ring

/-- On `0 < sin(ω(t + δ))`, `emdenEq18FixedExp` coincides with the shifted global solution
`emdenGlobalSol`. -/
theorem emdenEq18FixedExp_eq_emdenGlobalSol_of_sin_pos
    {k ω δ lam : ℝ} {l m : ℕ} {t : ℝ} (hω : ω ≠ 0)
    (hsin : 0 < Real.sin (ω * (t + δ))) :
    emdenEq18FixedExp k ω δ lam l m t =
      emdenGlobalSol k ω δ
        (lam - k * (2 * (l : ℝ) + 1) / ω *
          emdenGlobalIntegral (emdenN l m) (Real.pi / 2)) l m t := by
  rw [emdenEq18FixedExp_apply, emdenGlobalSol_apply,
    emdenHypergeomBracket_eq_emdenGlobalBracket_of_sin_pos hω hsin]

/-- Validity of `emdenEq18FixedExp` on the positive-sine locus: solves `eq16` and `eq15`
(`IsGeneralizedEmdenSolOn`) on `{t | 0 < sin(ω(t + δ)) ∧ cos(ω(t + δ)) ≠ 0 ∧ 0 < bracket t}`. -/
theorem isGeneralizedEmdenSolOn_emdenEq18FixedExp_pos
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {l m : ℕ} {S : Set ℝ}
    (hmC₂ : 1 / (1 - C₂) = 2 * (m : ℝ) + 1)
    (hΔ : 0 < 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2)
    (hsin : ∀ t ∈ S, 0 < Real.sin (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)))
    (hcos : ∀ t ∈ S, Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) ≠ 0)
    (hden : ∀ t ∈ S, 0 < emdenHypergeomBracket k (emdenOmega C₀ C₁ C₂ c₁) δ lam l m t) :
    IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ (2 * l + 1) S
      (emdenEq18FixedExp k (emdenOmega C₀ C₁ C₂ c₁) δ lam l m) := by
  let ω := emdenOmega C₀ C₁ C₂ c₁
  have hω : ω ≠ 0 := by
    dsimp only [ω]; rw [emdenOmega_apply]; exact div_ne_zero (Real.sqrt_pos.mpr hΔ).ne' two_ne_zero
  let lam' : ℝ := lam - k * (2 * (l : ℝ) + 1) / ω *
    emdenGlobalIntegral (emdenN l m) (Real.pi / 2)
  have hden' : ∀ t ∈ S, 0 < emdenGlobalBracket k ω δ lam' l m t := fun t ht ↦ by
    dsimp only [ω, lam']
    rw [← emdenHypergeomBracket_eq_emdenGlobalBracket_of_sin_pos hω (hsin t ht)]
    exact hden t ht
  have heq : Set.EqOn (emdenGlobalSol k ω δ lam' l m)
      (emdenEq18FixedExp k ω δ lam l m) S := fun t ht ↦
    (emdenEq18FixedExp_eq_emdenGlobalSol_of_sin_pos hω (hsin t ht)).symm
  have hsol := isGeneralizedEmdenSolOn_emdenGlobalSol hmC₂ hΔ hcos hden'
  rw [isGeneralizedEmdenSolOn_iff] at hsol ⊢
  rcases hsol with ⟨x', hx, hx'⟩
  refine ⟨x', fun t ht ↦ (hx t ht).congr heq.symm (heq ht).symm, fun t ht ↦ ?_⟩
  rcases hx' t ht with ⟨hguard, hder⟩
  refine ⟨by rw [← heq ht]; exact hguard, hder.congr_deriv ?_⟩
  rw [heq ht]

end HalfPeriodBridge

/-! ### 4. Closed Form for `N = 2` (`l = 1, m = 0`) and Both `eq18` Errata -/

section Eq18Errata

private lemma half_poch_succ (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) =
      ((n : ℝ) + 1 / 2) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
  rw [ascPochhammer_succ_eval]; ring

private lemma half_coeff_sq_le (n : ℕ) :
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ)) ^ 2 ≤
      1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    have hm1 : 0 < (2 * (m : ℝ) + 1) := by positivity
    have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hstep : ((m + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (m + 1)).eval (1 / 2 : ℝ) =
        ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) *
          ((m.factorial : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) := by
      rw [hfac, half_poch_succ]
      have hmn : (m : ℝ) + 1 ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      field_simp [hmn, hmf]
    rw [hstep, mul_pow]
    have hineq : ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2 * (1 / (2 * (m : ℝ) + 1)) ≤
        1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans hineq

private lemma tendsto_half_coeff_zero :
    Tendsto (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (2 * ε ^ 2))
  refine ⟨K, fun n hn ↦ ?_⟩
  have hsq : ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ)) ^ 2 < ε ^ 2 := by
    have hn_le : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : 1 / (2 * (n : ℝ) + 1) < ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < 2 * (K : ℝ) * ε ^ 2 := by
        have hk := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε ^ 2)).mp hK
        linarith
      nlinarith [sq_pos_of_pos hε]
    exact (half_coeff_sq_le n).trans_lt h2
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact abs_lt_of_sq_lt_sq' hsq hε.le

private lemma ordinaryHypergeometric_half_two_three_one :
    ordinaryHypergeometric (1 / 2 : ℝ) 2 3 (1 : ℝ) = (8 / 3 : ℝ) := by
  let c : ℕ → ℝ := fun n ↦ (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ)
  let S : ℕ → ℝ := fun n ↦ 4 / 3 * c n * (3 * (n : ℝ) + 2) / ((n : ℝ) + 1)
  have hc_nonneg : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by
    dsimp only [c]
    have hp : 0 ≤ (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
      clear * -
      induction n with
      | zero => simp
      | succ m ih => rw [ascPochhammer_succ_eval]; positivity
    positivity
  have hS_nonneg : ∀ n : ℕ, 0 ≤ S n := fun n ↦ by
    dsimp only [S]; have := hc_nonneg n; positivity
  have hterm : ∀ n : ℕ,
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 2 3 n * (1 : ℝ) ^ n = S n - S (n + 1) := by
    intro n
    have hcoeff : ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 2 3 n * (1 : ℝ) ^ n =
        c n * (2 / ((n : ℝ) + 2)) := by
      have hrat := (ascPochhammer_nat_add_ratio 2 n).resolve_right (by norm_num)
      simp only [ordinaryHypergeometricCoefficient, one_pow, mul_one, c]
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
      rw [mul_assoc _ ((ascPochhammer ℝ n).eval ((2 : ℕ) : ℝ)),
        mul_comm ((ascPochhammer ℝ n).eval ((2 : ℕ) : ℝ)), hrat]
      ring
    have hc_succ : c (n + 1) = (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) * c n := by
      dsimp only [c]; rw [Nat.factorial_succ, Nat.cast_mul, half_poch_succ]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hfac, hn1]
    rw [hcoeff]
    dsimp only [S]
    rw [hc_succ]
    push_cast
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]
    ring
  have hsum_partial : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 2 3 n * (1 : ℝ) ^ n =
        8 / 3 - S M := by
    intro M
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_range_sub' S M]
    have hS0 : S 0 = 8 / 3 := by dsimp only [S, c]; norm_num
    rw [hS0]
  have hS_lim : Tendsto S atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, |S n| ≤ 4 * |c n| := fun n ↦ by
      dsimp only [S]
      have hnn : 0 ≤ (3 * (n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
      have hle : (3 * (n : ℝ) + 2) / ((n : ℝ) + 1) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      rw [show 4 / 3 * c n * (3 * (n : ℝ) + 2) / ((n : ℝ) + 1) =
          (4 / 3 * ((3 * (n : ℝ) + 2) / ((n : ℝ) + 1))) * c n by ring, abs_mul,
        abs_of_nonneg (mul_nonneg (by norm_num) hnn)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ by
      simpa [Real.norm_eq_abs] using hbound n) ?_
    simpa [c] using (tendsto_half_coeff_zero.abs.const_mul 4)
  have hlim : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M,
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 2 3 n * (1 : ℝ) ^ n) atTop (𝓝 (8 / 3)) := by
    simp_rw [hsum_partial]
    simpa using (tendsto_const_nhds (x := (8 / 3 : ℝ))).sub hS_lim
  have hnonneg : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 2 3 n * (1 : ℝ) ^ n :=
    fun n ↦ by
      simp only [ordinaryHypergeometricCoefficient, one_pow, mul_one]
      have h1 : 0 ≤ (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
        clear * -
        induction n with
        | zero => simp
        | succ m ih => rw [ascPochhammer_succ_eval]; positivity
      have h2 : 0 ≤ (ascPochhammer ℝ n).eval (2 : ℝ) := by
        clear * -
        induction n with
        | zero => simp
        | succ m ih => rw [ascPochhammer_succ_eval]; positivity
      have h3 : 0 < (ascPochhammer ℝ n).eval (3 : ℝ) := by
        clear * -
        induction n with
        | zero => simp
        | succ m ih => rw [ascPochhammer_succ_eval]; positivity
      positivity
  have hle : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 2 3 n * (1 : ℝ) ^ n ≤
        8 / 3 := fun M ↦ by
    rw [hsum_partial M]; linarith [hS_nonneg M]
  have hsumm : Summable fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 2 3 n * (1 : ℝ) ^ n :=
    summable_of_sum_range_le hnonneg hle
  have htsum : ∑' n : ℕ,
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 2 3 n * (1 : ℝ) ^ n = 8 / 3 :=
    tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hlim
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  refine htsum.symm ▸ (tsum_congr fun n ↦ ?_).symm
  simp only [ordinaryHypergeometricCoefficient, mul_assoc]

private lemma globalIntegral_two (θ : ℝ) :
    emdenGlobalIntegral 2 θ = Real.sin θ - Real.sin θ ^ 3 / 3 := by
  have hder1 : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ Real.sin x - Real.sin x ^ 3 / 3)
      (Real.cos s ^ 3) s := fun s ↦ by
    have hs := Real.hasDerivAt_sin s
    have hpow := (hs.fun_pow 3).div_const 3
    refine (hs.fun_sub hpow).congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq s
    linear_combination -Real.cos s * hsc
  rw [emdenGlobalIntegral_apply]
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
    (fun s _ ↦ hder1 s) ((Real.continuous_cos.pow _).intervalIntegrable 0 θ)
  simp [show (2 * 2 - 1 : ℕ) = 3 by rfl] at heq ⊢

/-- Closed form of `emdenHypergeomTerm 2 (cos θ ^ 2)` valid for EVERY `θ : ℝ` (including
zeros of `sin θ`): `8 / 3 - 4 / 3 * (2 + cos θ ^ 2) * |sin θ|`. -/
theorem emdenHypergeomTerm_two_cosSq (θ : ℝ) :
    emdenHypergeomTerm 2 (Real.cos θ ^ 2) =
      8 / 3 - 4 / 3 * (2 + Real.cos θ ^ 2) * |Real.sin θ| := by
  have hpi2 : emdenGlobalIntegral 2 (Real.pi / 2) = 2 / 3 := by
    rw [globalIntegral_two, Real.sin_pi_div_two]; norm_num
  have halg : ∀ s : ℝ, 2 * 2 * (Real.sin s - Real.sin s ^ 3 / 3) =
      4 / 3 * (2 + Real.cos s ^ 2) * Real.sin s := fun s ↦ by
    linear_combination -4 / 3 * Real.sin s * Real.sin_sq_add_cos_sq s
  rcases lt_trichotomy (Real.sin θ) 0 with hneg | hzero | hpos
  · have h := two_mul_globalIntegral_sub_hypergeomTerm_of_sin_neg (N := 2) (by norm_num) hneg
    rw [hpi2] at h
    rw [globalIntegral_two] at h
    rw [abs_of_neg hneg]
    linear_combination (halg θ) - h
  · have hcos_sq : Real.cos θ ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq θ; rw [hzero] at this; linarith
    rw [hzero, abs_zero, mul_zero, sub_zero, hcos_sq, emdenHypergeomTerm_apply, one_pow, one_mul]
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num]
    exact ordinaryHypergeometric_half_two_three_one
  · have h := two_mul_globalIntegral_add_hypergeomTerm_of_sin_pos (N := 2) (by norm_num) hpos
    rw [hpi2] at h
    rw [globalIntegral_two] at h
    rw [abs_of_pos hpos]
    linear_combination h - (halg θ)

/-- Exact formula for `emdenHypergeomBracket k ω 0 lam 1 0 t` valid globally on `ℝ`:
`lam - 2 * k / ω + k / ω * (2 + cos(ω * t) ^ 2) * |sin(ω * t)|`. -/
theorem emdenHypergeomBracket_one_zero_eq (k ω lam t : ℝ) (hω : ω ≠ 0) :
    emdenHypergeomBracket k ω 0 lam 1 0 t =
      lam - 2 * k / ω + k / ω * (2 + Real.cos (ω * t) ^ 2) * |Real.sin (ω * t)| := by
  rw [emdenHypergeomBracket_apply, emdenN_apply, add_zero, emdenHypergeomTerm_two_cosSq]
  push_cast; field_simp [hω]; ring

/-- **Erratum 1 (`eq18` exponent `2l + 1`)**: at `l = 1, m = 0, ω = 1, k = 1, δ = 0, λ = 10` on
`S = Ioo 0 (π / 2)` (where `sin > 0` and `cos > 0`), `emdenEq18Literal` has positive bracket and
positive values everywhere on `S`, yet fails BOTH the Bernoulli equation (`eq16`) and the Emden
equation `IsGeneralizedEmdenSolOn` (`eq15`) at `t = π / 4`. -/
theorem emdenEq18Literal_counterexample :
    let S : Set ℝ := Set.Ioo 0 (Real.pi / 2)
    let x := emdenEq18Literal 1 1 0 10 1 0
    (∀ t ∈ S, 0 < emdenHypergeomBracket 1 1 0 10 1 0 t) ∧
    (∀ t ∈ S, 0 < x t) ∧
    ¬ (HasDerivWithinAt x (-Real.tan (Real.pi / 4) * x (Real.pi / 4) -
        1 * x (Real.pi / 4) ^ 4) S (Real.pi / 4)) ∧
    ¬ IsGeneralizedEmdenSolOn 1 (-1) 0 0 0 3 S x := by
  intro S x
  have hB_eq : ∀ t : ℝ, emdenHypergeomBracket 1 1 0 10 1 0 t =
      8 + (2 + Real.cos t ^ 2) * |Real.sin t| := fun t ↦ by
    rw [emdenHypergeomBracket_one_zero_eq 1 1 10 t one_ne_zero]; norm_num
  have hB_gt : ∀ t : ℝ, 8 ≤ emdenHypergeomBracket 1 1 0 10 1 0 t := fun t ↦ by
    rw [hB_eq]
    have h1 : 0 ≤ (2 + Real.cos t ^ 2) * |Real.sin t| := by positivity
    linarith
  have hB_pos : ∀ t ∈ S, 0 < emdenHypergeomBracket 1 1 0 10 1 0 t := fun t _ ↦ by
    linarith [hB_gt t]
  have hx_pos : ∀ t ∈ S, 0 < x t := fun t ht ↦ by
    dsimp only [x]; rw [emdenEq18Literal_apply]
    simp only [add_zero, one_mul, mul_zero, zero_add, pow_one]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
      (pow_pos (by simpa [add_zero, one_mul] using hB_pos t ht) _)
  let B : ℝ → ℝ := emdenHypergeomBracket 1 1 0 10 1 0
  let p : ℝ := Real.pi / 4
  have hpS : p ∈ S := ⟨by dsimp only [p]; positivity, by dsimp only [p]; linarith [Real.pi_pos]⟩
  have hB_der_on : ∀ t ∈ S, HasDerivAt B (3 * Real.cos t ^ 3) t := fun t ht ↦ by
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hd := hasDerivAt_emdenHypergeomBracket_pos (l := 1) (m := 0) (k := 1) (δ := 0)
      (lam := 10) one_ne_zero (by simpa [add_zero, one_mul] using hsin)
    rw [emdenN_apply, add_zero, one_mul] at hd
    refine hd.congr_deriv ?_
    norm_num
  let x' : ℝ → ℝ := fun t ↦ -Real.sin t / B t ^ 3 - 9 * Real.cos t ^ 4 / B t ^ 4
  have hx_der_on : ∀ t ∈ S, HasDerivAt x (x' t) t := fun t ht ↦ by
    have hBne : B t ≠ 0 := (hB_pos t ht).ne'
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos s ^ 1) (-Real.sin t) t := by
      simpa [pow_one] using Real.hasDerivAt_cos t
    have hd : HasDerivAt (fun s : ℝ ↦ B s ^ 3) (3 * B t ^ 2 * (3 * Real.cos t ^ 3)) t := by
      simpa using (hB_der_on t ht).fun_pow 3
    refine ((hc.div hd (pow_ne_zero 3 hBne)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [x]; rw [emdenEq18Literal_apply]; simp [B]
    · dsimp only [x']; field_simp [hBne]; ring
  have hp_cos : Real.cos p = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hp_sin : Real.sin p = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp_B_val : B p = 8 + 5 / 4 * Real.sqrt 2 := by
    change emdenHypergeomBracket 1 1 0 10 1 0 p = _
    rw [hB_eq, hp_cos, hp_sin, abs_of_pos (by positivity)]
    have hcs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by linear_combination 1 / 4 * hsq2
    rw [hcs]; ring
  have hp_B_gt9 : 9 < B p := by
    have hsq : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [hp_B_val]; linarith
  have hnot_eq16 : ¬ HasDerivWithinAt x (-Real.tan p * x p - 1 * x p ^ 4) S p := by
    intro hder
    have hnhds : S ∈ 𝓝 p := isOpen_Ioo.mem_nhds hpS
    have heq := (hder.hasDerivAt hnhds).unique (hx_der_on p hpS)
    have hBne : B p ≠ 0 := (hB_pos p hpS).ne'
    have hx_val : x p = Real.cos p / B p ^ 3 := by
      dsimp only [x]; rw [emdenEq18Literal_apply]; simp [B]
    have hdiff : -Real.tan p * x p - 1 * x p ^ 4 = x' p := heq
    rw [hx_val, Real.tan_eq_sin_div_cos, hp_cos, hp_sin] at hdiff
    dsimp only [x'] at hdiff
    rw [hp_cos, hp_sin] at hdiff
    have halg : 9 * B p ^ 8 = 1 := by
      have hne0 : (Real.sqrt 2 / 2) ≠ 0 := by positivity
      field_simp [hBne, hne0] at hdiff
      have hdiff' : (9 * B p ^ 8 - 1) * Real.sqrt 2 ^ 3 = 0 := by
        linear_combination hdiff
      rcases mul_eq_zero.mp hdiff' with h0 | h0
      · linarith
      · exfalso; have hpos : 0 < Real.sqrt 2 ^ 3 := by positivity
        exact hpos.ne' h0
    nlinarith [pow_pos (by linarith : (0 : ℝ) < B p) 8,
      pow_le_pow_left₀ (by norm_num) hp_B_gt9.le 8]
  have hnot_eq15 : ¬ IsGeneralizedEmdenSolOn 1 (-1) 0 0 0 3 S x := by
    intro hsol
    rw [isGeneralizedEmdenSolOn_iff] at hsol
    rcases hsol with ⟨y', hy, hy'⟩
    have hnhds : S ∈ 𝓝 p := isOpen_Ioo.mem_nhds hpS
    have hyeq : y' =ᶠ[𝓝 p] x' := Filter.Eventually.mono hnhds fun s hs ↦
      ((hy s hs).hasDerivAt (isOpen_Ioo.mem_nhds hs)).unique (hx_der_on s hs)
    have hder_y := (hy' p hpS).2.hasDerivAt hnhds
    rw [hyeq.eq_of_nhds] at hder_y
    have hBne : B p ≠ 0 := (hB_pos p hpS).ne'
    have hB_t := hB_der_on p hpS
    have hcos_t := Real.hasDerivAt_cos p
    have hsin_t := Real.hasDerivAt_sin p
    have hterm1 : HasDerivAt (fun s ↦ -Real.sin s / B s ^ 3)
        ((-Real.cos p * B p ^ 3 - (-Real.sin p) * (3 * B p ^ 2 * (3 * Real.cos p ^ 3))) /
          (B p ^ 3) ^ 2) p :=
      (hsin_t.fun_neg).div (hB_t.fun_pow 3) (pow_ne_zero 3 hBne)
    have hcos4 : HasDerivAt (fun s ↦ 9 * Real.cos s ^ 4)
        (9 * (4 * Real.cos p ^ 3 * (-Real.sin p))) p := by
      have h := ((hcos_t.fun_pow 4).const_mul 9)
      refine h.congr_deriv ?_; push_cast; ring
    have hterm2 : HasDerivAt (fun s ↦ 9 * Real.cos s ^ 4 / B s ^ 4)
        (((9 * (4 * Real.cos p ^ 3 * (-Real.sin p))) * B p ^ 4 -
            9 * Real.cos p ^ 4 * (4 * B p ^ 3 * (3 * Real.cos p ^ 3))) / (B p ^ 4) ^ 2) p :=
      hcos4.div (hB_t.fun_pow 4) (pow_ne_zero 4 hBne)
    let d₂ : ℝ := -Real.cos p / B p ^ 3 +
      45 * Real.cos p ^ 3 * Real.sin p / B p ^ 4 + 108 * Real.cos p ^ 7 / B p ^ 5
    have hder_x' : HasDerivAt x' d₂ p := by
      refine (hterm1.fun_sub hterm2).congr_deriv ?_
      dsimp only [d₂]; field_simp [hBne]; ring
    have heq2 := hder_x'.unique (hder_y.congr_of_eventuallyEq hyeq.symm)
    have hx_val : x p = Real.cos p / B p ^ 3 := by
      dsimp only [x]; rw [emdenEq18Literal_apply]; simp [B]
    have hsub : d₂ + x p = -5 * x p ^ 3 * x' p - x p ^ 7 := by
      have h1 : (4 * ((0 : ℝ) - 1) * (-1) - (0 - 2 * 0) ^ 2) / (4 * (0 - 1)) = -1 := by norm_num
      have h2 : (1 : ℝ) * (2 * ((0 : ℝ) - 1) - ((3 : ℕ) : ℝ)) = -5 := by norm_num
      rw [heq2, h1, h2]
      simp only [zero_div, zero_mul, add_zero, one_pow, one_mul, sub_zero, Nat.reduceMul,
        Nat.reduceAdd]
      ring
    have hBpos : 0 < B p := by linarith
    have hc4 : Real.cos p ^ 3 * Real.sin p = 1 / 4 := by
      rw [hp_cos, hp_sin]; linear_combination (Real.sqrt 2 ^ 2 + 2) / 16 * hsq2
    have h_lhs : 45 / 4 / B p ^ 4 < d₂ + x p := by
      have hsum_alg : d₂ + x p = 45 / 4 / B p ^ 4 + 108 * Real.cos p ^ 7 / B p ^ 5 := by
        dsimp only [d₂]
        rw [show 45 * Real.cos p ^ 3 * Real.sin p = 45 * (Real.cos p ^ 3 * Real.sin p) by ring,
          hc4, hx_val]
        ring
      have hpos7 : 0 < 108 * Real.cos p ^ 7 / B p ^ 5 := by
        rw [hp_cos]; positivity
      linarith
    have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hc_le : Real.cos p < 1 := by rw [hp_cos]; linarith
    have hs_le : Real.sin p < 1 := by rw [hp_sin]; linarith
    have hx_pos_p : 0 < x p := hx_pos p hpS
    have hx_lt : x p < 1 / B p ^ 3 := by
      rw [hx_val]; exact div_lt_div_of_pos_right hc_le (pow_pos hBpos 3)
    have hx'_neg_eq : -x' p = Real.sin p / B p ^ 3 + 9 * Real.cos p ^ 4 / B p ^ 4 := by
      dsimp only [x']; ring
    have hx'_neg : 0 < -x' p := by
      rw [hx'_neg_eq, hp_cos, hp_sin]; positivity
    have hx'_bound : -x' p < 2 / B p ^ 3 := by
      rw [hx'_neg_eq]
      have h1 : Real.sin p / B p ^ 3 < 1 / B p ^ 3 :=
        div_lt_div_of_pos_right hs_le (pow_pos hBpos 3)
      have h2 : 9 * Real.cos p ^ 4 / B p ^ 4 < 1 / B p ^ 3 := by
        have hc4_lt : 9 * Real.cos p ^ 4 < B p := by
          rw [hp_cos]
          have : (Real.sqrt 2 / 2) ^ 4 = 1 / 4 := by
            linear_combination (Real.sqrt 2 ^ 2 + 2) / 16 * hsq2
          linarith
        calc 9 * Real.cos p ^ 4 / B p ^ 4 < B p / B p ^ 4 :=
              div_lt_div_of_pos_right hc4_lt (pow_pos hBpos 4)
          _ = 1 / B p ^ 3 := by field_simp [hBne]
      have hsum : Real.sin p / B p ^ 3 + 9 * Real.cos p ^ 4 / B p ^ 4 <
          1 / B p ^ 3 + 1 / B p ^ 3 := add_lt_add h1 h2
      linarith [show (1 / B p ^ 3 + 1 / B p ^ 3 : ℝ) = 2 / B p ^ 3 by ring]
    have hx3_lt : x p ^ 3 < 1 / B p ^ 9 := by
      calc x p ^ 3 < (1 / B p ^ 3) ^ 3 := pow_lt_pow_left₀ hx_lt hx_pos_p.le (by norm_num)
        _ = 1 / B p ^ 9 := by rw [div_pow, one_pow, ← pow_mul]
    have h_rhs : -5 * x p ^ 3 * x' p - x p ^ 7 < 10 / B p ^ 12 := by
      have h5 : -5 * x p ^ 3 * x' p = 5 * (x p ^ 3 * (-x' p)) := by ring
      have hprod : x p ^ 3 * (-x' p) < (1 / B p ^ 9) * (2 / B p ^ 3) :=
        mul_lt_mul hx3_lt hx'_bound.le hx'_neg (by positivity)
      have h7 : 0 < x p ^ 7 := pow_pos hx_pos_p 7
      have h12 : 5 * ((1 / B p ^ 9) * (2 / B p ^ 3)) = 10 / B p ^ 12 := by
        rw [div_mul_div_comm, one_mul, ← pow_add]; ring
      linarith
    have hB8 : (1 : ℝ) < B p ^ 8 := one_lt_pow₀ (by linarith) (by norm_num)
    have hcomp : 10 / B p ^ 12 < 45 / 4 / B p ^ 4 := by
      rw [div_lt_div_iff₀ (pow_pos hBpos 12) (pow_pos hBpos 4)]
      have hB4 : 0 < B p ^ 4 := pow_pos hBpos 4
      nlinarith [show B p ^ 12 = B p ^ 4 * B p ^ 8 by rw [← pow_add]]
    linarith
  exact ⟨hB_pos, hx_pos, hnot_eq16, hnot_eq15⟩

/-- **Erratum 2a (`eq18` sign reversal on `sin < 0`)**: at `l = 1, m = 0, ω = 1, k = 1, δ = 0,
λ = 10` on `S = Ioo (-(π / 2)) 0`, `emdenEq18FixedExp` has strictly positive bracket and values
on `S`, solves the WRONG-SIGN equation `eq16` / `eq15` with `k = -1`, and consequently fails BOTH
`eq16` and `IsGeneralizedEmdenSolOn` (`eq15`) for `k = 1` at `t = -(π / 4)`. -/
theorem emdenEq18FixedExp_sin_neg_counterexample :
    let S : Set ℝ := Set.Ioo (-(Real.pi / 2)) 0
    let x := emdenEq18FixedExp 1 1 0 10 1 0
    (∀ t ∈ S, 0 < emdenHypergeomBracket 1 1 0 10 1 0 t) ∧
    (∀ t ∈ S, 0 < x t) ∧
    IsGeneralizedEmdenSolOn (-1) (-1) 0 0 0 3 S x ∧
    ¬ (HasDerivWithinAt x (-Real.tan (-(Real.pi / 4)) * x (-(Real.pi / 4)) -
        1 * x (-(Real.pi / 4)) ^ 4) S (-(Real.pi / 4))) ∧
    ¬ IsGeneralizedEmdenSolOn 1 (-1) 0 0 0 3 S x := by
  intro S x
  have hB_eq : ∀ t : ℝ, emdenHypergeomBracket 1 1 0 10 1 0 t =
      8 + (2 + Real.cos t ^ 2) * |Real.sin t| := fun t ↦ by
    rw [emdenHypergeomBracket_one_zero_eq 1 1 10 t one_ne_zero]; norm_num
  have hB_pos : ∀ t ∈ S, 0 < emdenHypergeomBracket 1 1 0 10 1 0 t := fun t _ ↦ by
    rw [hB_eq]; positivity
  have hx_pos : ∀ t ∈ S, 0 < x t := fun t ht ↦ by
    dsimp only [x]; rw [emdenEq18FixedExp_apply]
    simp only [add_zero, one_mul, mul_zero, zero_add, pow_one]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩)
      (Real.rpow_pos_of_pos (by simpa [add_zero, one_mul] using hB_pos t ht) _)
  let lam' : ℝ := 10 - (1 : ℝ) * (2 * (1 : ℝ) + 1) / 1 *
    emdenGlobalIntegral (emdenN 1 0) (Real.pi / 2)
  have hsin_neg : ∀ t ∈ S, Real.sin (1 * (t + 0)) < 0 := fun t ht ↦ by
    rw [add_zero, one_mul, ← neg_neg t, Real.sin_neg]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2])
      (by linarith [ht.1, Real.pi_pos]))
  have hheq : Set.EqOn x (emdenGlobalSol (-1) 1 0 lam' 1 0) S := fun t ht ↦ by
    dsimp only [x, lam']
    rw [emdenEq18FixedExp_apply, emdenGlobalSol_apply,
      emdenHypergeomBracket_eq_neg_k_emdenGlobalBracket_of_sin_neg one_ne_zero (hsin_neg t ht)]
    norm_num
  have hden_glob : ∀ t ∈ S, 0 < emdenGlobalBracket (-1) 1 0 lam' 1 0 t := fun t ht ↦ by
    have h := hB_pos t ht
    rw [emdenHypergeomBracket_eq_neg_k_emdenGlobalBracket_of_sin_neg one_ne_zero
      (hsin_neg t ht)] at h
    simpa [lam'] using h
  have hω_val : emdenOmega (-1) 0 0 0 = 1 := by
    rw [emdenOmega_apply, show (4 : ℝ) * ((0 : ℝ) - 1) * (-1) - (0 - 2 * 0) ^ 2 = 2 ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hcos_ne : ∀ t ∈ S, Real.cos (emdenOmega (-1) 0 0 0 * (t + 0)) ≠ 0 := fun t ht ↦ by
    rw [hω_val, add_zero, one_mul]
    exact (Real.cos_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩).ne'
  have hsol_neg1 : IsGeneralizedEmdenSolOn (-1) (-1) 0 0 0 3 S x := by
    have hglob := isGeneralizedEmdenSolOn_emdenGlobalSol (k := -1) (C₀ := -1) (C₁ := 0) (C₂ := 0)
      (c₁ := 0) (δ := 0) (lam := lam') (l := 1) (m := 0) (S := S) (by norm_num) (by norm_num)
      hcos_ne fun t ht ↦ by rw [hω_val]; exact hden_glob t ht
    rw [hω_val] at hglob
    rw [isGeneralizedEmdenSolOn_iff] at hglob ⊢
    rcases hglob with ⟨y', hy, hy'⟩
    refine ⟨y', fun t ht ↦ (hy t ht).congr hheq (hheq ht), fun t ht ↦ ?_⟩
    rcases hy' t ht with ⟨hguard, hder⟩
    refine ⟨Or.inl rfl, hder.congr_deriv ?_⟩
    rw [hheq ht]
  have hder_neg1 : ∀ t ∈ S, HasDerivWithinAt x
      (-Real.tan t * x t + 1 * x t ^ 4) S t := fun t ht ↦ by
    have hglob_eq16 := emdenGlobalSol_sol_eq16 (k := -1) (C₀ := -1) (C₁ := 0) (C₂ := 0) (c₁ := 0)
      (δ := 0) (lam := lam') (l := 1) (m := 0) (S := S) (by rw [hω_val]; exact one_ne_zero)
      (by norm_num) hcos_ne fun t ht ↦ by rw [hω_val]; exact hden_glob t ht
    have ht16 := (hglob_eq16 t ht).2
    rw [hω_val, add_zero, one_mul] at ht16
    have hcoeff : Real.sqrt (4 * ((0 : ℝ) - 1) * -1 - (0 - 2 * 0) ^ 2) / (2 * (0 - 1)) = -1 := by
      rw [show (4 : ℝ) * ((0 : ℝ) - 1) * -1 - (0 - 2 * 0) ^ 2 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hcoeff] at ht16
    refine (ht16.congr hheq (hheq ht)).congr_deriv ?_
    rw [hheq ht]; ring
  let p : ℝ := -(Real.pi / 4)
  have hpS : p ∈ S := ⟨by dsimp only [p]; linarith [Real.pi_pos],
    by dsimp only [p]; linarith [Real.pi_pos]⟩
  have hnhds : S ∈ 𝓝 p := isOpen_Ioo.mem_nhds hpS
  have hnot_eq16 : ¬ HasDerivWithinAt x (-Real.tan p * x p - 1 * x p ^ 4) S p := by
    intro hder
    have heq := (hder.hasDerivAt hnhds).unique ((hder_neg1 p hpS).hasDerivAt hnhds)
    have hxp : 0 < x p := hx_pos p hpS
    have h4 : x p ^ 4 = 0 := by linarith
    exact (pow_pos hxp 4).ne' h4
  have hnot_eq15 : ¬ IsGeneralizedEmdenSolOn 1 (-1) 0 0 0 3 S x := by
    intro hsol_pos1
    rw [isGeneralizedEmdenSolOn_iff] at hsol_pos1
    rcases hsol_pos1 with ⟨z', hz, hz'⟩
    have hx' : ∀ t ∈ S, HasDerivAt x (-Real.tan t * x t + 1 * x t ^ 4) t := fun t ht ↦
      (hder_neg1 t ht).hasDerivAt (isOpen_Ioo.mem_nhds ht)
    have hder_pos := (hz' p hpS).2.hasDerivAt hnhds
    have hz_val : z' p = -Real.tan p * x p + 1 * x p ^ 4 :=
      ((hz p hpS).hasDerivAt hnhds).unique (hx' p hpS)
    have hsol_m1 := hsol_neg1
    rw [isGeneralizedEmdenSolOn_iff] at hsol_m1
    rcases hsol_m1 with ⟨w', hw, hw'⟩
    have hweq : w' =ᶠ[𝓝 p] z' := Filter.Eventually.mono hnhds fun s hs ↦
      ((hw s hs).hasDerivAt (isOpen_Ioo.mem_nhds hs)).unique
        ((hz s hs).hasDerivAt (isOpen_Ioo.mem_nhds hs))
    have hder_neg := (hw' p hpS).2.hasDerivAt hnhds
    rw [hweq.eq_of_nhds] at hder_neg
    have heq2 := hder_pos.unique (hder_neg.congr_of_eventuallyEq hweq.symm)
    simp only [zero_div, zero_mul, add_zero, one_pow, one_mul, sub_zero, Nat.reduceMul,
      Nat.reduceAdd] at heq2
    have h1 : (4 * ((0 : ℝ) - 1) * (-1) - (0 - 2 * 0) ^ 2) / (4 * (0 - 1)) = -1 := by norm_num
    rw [h1] at heq2
    have heq_alg : 10 * x p ^ 3 * z' p = 0 := by
      have hc : (2 * ((0 : ℝ) - 1) - (3 : ℝ)) = -5 := by norm_num
      have hz2 : (-1 : ℝ) * (2 * ((0 : ℝ) - 1) - (3 : ℝ)) = 5 := by norm_num
      nlinarith [heq2, hc, hz2]
    have hxp : 0 < x p := hx_pos p hpS
    have hzp_pos : 0 < z' p := by
      rw [hz_val]; dsimp only [p]
      rw [Real.tan_neg, Real.tan_pi_div_four]
      nlinarith [pow_pos hxp 4]
    exact (mul_pos (mul_pos (by norm_num) (pow_pos hxp 3)) hzp_pos).ne' heq_alg
  exact ⟨hB_pos, hx_pos, hsol_neg1, hnot_eq16, hnot_eq15⟩

/-- **Erratum 2b (`eq18` non-differentiability cusp at `sin = 0`)**: for `l = 1, m = 0, δ = 0`,
`k ≠ 0`, and `ω ≠ 0`, `emdenHypergeomBracket k ω 0 lam 1 0` is even with a `|sin(ω t)|` cusp at
`t = 0`, so it is NOT differentiable at `t = 0`. -/
theorem not_differentiableAt_emdenHypergeomBracket_zero
    {k ω lam : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0) :
    ¬ DifferentiableAt ℝ (emdenHypergeomBracket k ω 0 lam 1 0) 0 := by
  intro hdiff
  let B : ℝ → ℝ := emdenHypergeomBracket k ω 0 lam 1 0
  have heven : ∀ t : ℝ, B (-t) = B t := fun t ↦ by
    dsimp only [B]
    rw [emdenHypergeomBracket_one_zero_eq k ω lam (-t) hω,
      emdenHypergeomBracket_one_zero_eq k ω lam t hω]
    simp [mul_neg, Real.cos_neg, Real.sin_neg, abs_neg]
  have hd0 : HasDerivAt B (deriv B 0) 0 := hdiff.hasDerivAt
  have hd0_neg : HasDerivAt B (-deriv B 0) 0 := by
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).fun_neg
    have hcomp := (by simpa [neg_zero] using hd0 : HasDerivAt B (deriv B 0) (-0)).comp (0 : ℝ) hneg
    have hev : B =ᶠ[𝓝 0] (fun s ↦ B (-s)) := Filter.Eventually.of_forall fun s ↦ (heven s).symm
    simpa [neg_zero, mul_neg, mul_one] using hcomp.congr_of_eventuallyEq hev
  have hderiv_zero : deriv B 0 = 0 := by
    have := hd0.unique hd0_neg
    linarith
  have hd_zero : HasDerivAt B 0 0 := by rwa [hderiv_zero] at hd0
  have hslope0 : Tendsto (fun t : ℝ ↦ (B t - B 0) / t) (𝓝[>] 0) (𝓝 0) := by
    simpa [sub_zero, div_eq_inv_mul] using hd_zero.tendsto_slope_zero_right
  have hB0 : B 0 = lam - 2 * k / ω := by
    dsimp only [B]; rw [emdenHypergeomBracket_one_zero_eq k ω lam 0 hω]; simp
  have hsin_der : HasDerivAt (fun s : ℝ ↦ Real.sin (|ω| * s)) |ω| 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ |ω| * s) |ω| 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul |ω|
    exact ((Real.hasDerivAt_sin (|ω| * 0)).comp 0 hlin).congr_deriv (by simp)
  have hsin_slope : Tendsto (fun t : ℝ ↦ Real.sin (|ω| * t) / t) (𝓝[>] 0) (𝓝 |ω|) := by
    simpa [mul_zero, Real.sin_zero, sub_zero, div_eq_inv_mul] using
      hsin_der.tendsto_slope_zero_right
  have hcos_lim : Tendsto (fun t : ℝ ↦ k / ω * (2 + Real.cos (ω * t) ^ 2)) (𝓝[>] 0)
      (𝓝 (k / ω * 3)) := by
    have hcont : Continuous (fun t : ℝ ↦ k / ω * (2 + Real.cos (ω * t) ^ 2)) := by fun_prop
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [mul_zero, Real.cos_zero, show (2 : ℝ) + 1 = 3 by norm_num] using h0
  have hslope_eq : (fun t : ℝ ↦ (B t - B 0) / t) =ᶠ[𝓝[>] 0]
      (fun t : ℝ ↦ (k / ω * (2 + Real.cos (ω * t) ^ 2)) * (Real.sin (|ω| * t) / t)) := by
    have hIoo : Set.Ioo (0 : ℝ) (Real.pi / |ω|) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (div_pos Real.pi_pos (abs_pos.mpr hω))
    filter_upwards [hIoo] with t ht
    have hsin_pos : 0 < Real.sin (|ω| * t) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos (abs_pos.mpr hω) ht.1) ((lt_div_iff₀' (abs_pos.mpr hω)).mp ht.2)
    have habs_sin : |Real.sin (ω * t)| = Real.sin (|ω| * t) := by
      rcases le_or_gt 0 ω with hpos | hneg
      · rw [abs_of_nonneg hpos] at hsin_pos ⊢; exact abs_of_pos hsin_pos
      · rw [abs_of_neg hneg] at hsin_pos ⊢
        rw [show ω * t = -(-ω * t) by ring, Real.sin_neg, abs_neg, abs_of_pos hsin_pos]
    rw [show B t = emdenHypergeomBracket k ω 0 lam 1 0 t from rfl, hB0,
      emdenHypergeomBracket_one_zero_eq k ω lam t hω, habs_sin]
    ring
  have hslope_lim : Tendsto (fun t : ℝ ↦ (B t - B 0) / t) (𝓝[>] 0)
      (𝓝 (k / ω * 3 * |ω|)) :=
    (hcos_lim.mul hsin_slope).congr' hslope_eq.symm
  have hnonzero : k / ω * 3 * |ω| ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hk hω) (by norm_num)) (abs_ne_zero.mpr hω)
  exact hnonzero (tendsto_nhds_unique hslope_lim hslope0)

/-- **Erratum 2b (`eq18` solution non-differentiability cusp at `sin = 0`)**: whenever `k ≠ 0`,
`ω ≠ 0`, and `0 < lam - 2 * k / ω`, `emdenEq18FixedExp k ω 0 lam 1 0` is also NOT differentiable
at `t = 0`. -/
theorem not_differentiableAt_emdenEq18FixedExp_zero
    {k ω lam : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0) (hlam : 0 < lam - 2 * k / ω) :
    ¬ DifferentiableAt ℝ (emdenEq18FixedExp k ω 0 lam 1 0) 0 := by
  intro hdiff
  let B : ℝ → ℝ := emdenHypergeomBracket k ω 0 lam 1 0
  let x : ℝ → ℝ := emdenEq18FixedExp k ω 0 lam 1 0
  have hB0 : B 0 = lam - 2 * k / ω := by
    dsimp only [B]; rw [emdenHypergeomBracket_one_zero_eq k ω lam 0 hω]; simp
  have hB0_pos : 0 < B 0 := hB0.symm ▸ hlam
  have hB_cont : Continuous B := by
    have hfun : B = fun t ↦ lam - 2 * k / ω + k / ω * (2 + Real.cos (ω * t) ^ 2) *
        |Real.sin (ω * t)| := funext fun t ↦ emdenHypergeomBracket_one_zero_eq k ω lam t hω
    rw [hfun]; fun_prop
  have hB_pos_nhd : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < B t :=
    hB_cont.continuousAt.eventually (lt_mem_nhds hB0_pos)
  have hcos_nhd : ∀ᶠ t in 𝓝 (0 : ℝ), Real.cos (ω * t) ≠ 0 := by
    have hcont : Continuous (fun t : ℝ ↦ Real.cos (ω * t)) := by fun_prop
    exact hcont.continuousAt.eventually_ne (by simp)
  have hx_ne : x 0 ≠ 0 := by
    dsimp only [x]; rw [emdenEq18FixedExp_apply, add_zero, mul_zero, Real.cos_zero, one_pow]
    exact div_ne_zero one_ne_zero (Real.rpow_pos_of_pos hB0_pos _).ne'
  have hB_ev : (fun t ↦ (Real.cos (ω * t) / x t) ^ 3) =ᶠ[𝓝 (0 : ℝ)] B := by
    filter_upwards [hB_pos_nhd, hcos_nhd] with t ht hct
    have hBt_ne : B t ^ (1 / (2 * (1 : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have hxt_eq : x t = Real.cos (ω * t) / B t ^ (1 / (2 * (1 : ℝ) + 1)) := by
      dsimp only [x]; rw [emdenEq18FixedExp_apply]; simp [B]
    rw [hxt_eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hct]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hcos_diff : DifferentiableAt ℝ (fun t ↦ Real.cos (ω * t)) 0 := by fun_prop
  have hB_diff : DifferentiableAt ℝ B 0 :=
    ((hcos_diff.div hdiff hx_ne).pow 3).congr_of_eventuallyEq hB_ev.symm
  exact not_differentiableAt_emdenHypergeomBracket_zero hk hω hB_diff

end Eq18Errata

/-! ### 5. Sharp Signed Hypergeometric Repair (`emdenEq18Signed`) -/

section SharpRepair

/-- Signed hypergeometric bracket repairing `eq18` across all `sin` sign changes by inserting
`sgn(sin(ω(t + δ)))` around the half-period constant `I_N(π / 2)`. -/
noncomputable def emdenEq18SignedBracket (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) : ℝ :=
  lam + (if 0 < Real.sin (ω * (t + δ)) then (1 : ℝ)
      else if Real.sin (ω * (t + δ)) < 0 then -1 else 0) *
    (k * (2 * (l : ℝ) + 1) / (2 * (emdenN l m : ℝ) * ω)) *
    (2 * (emdenN l m : ℝ) * emdenGlobalIntegral (emdenN l m) (Real.pi / 2) -
      emdenHypergeomTerm (emdenN l m) (Real.cos (ω * (t + δ)) ^ 2))

/-- Defining equality for `emdenEq18SignedBracket`. -/
theorem emdenEq18SignedBracket_def (k ω δ lam : ℝ) (l m : ℕ) :
    emdenEq18SignedBracket k ω δ lam l m = fun t ↦
      lam + (if 0 < Real.sin (ω * (t + δ)) then (1 : ℝ)
          else if Real.sin (ω * (t + δ)) < 0 then -1 else 0) *
        (k * (2 * (l : ℝ) + 1) / (2 * (emdenN l m : ℝ) * ω)) *
        (2 * (emdenN l m : ℝ) * emdenGlobalIntegral (emdenN l m) (Real.pi / 2) -
          emdenHypergeomTerm (emdenN l m) (Real.cos (ω * (t + δ)) ^ 2)) := by rfl

/-- Pointwise evaluation formula for `emdenEq18SignedBracket`. -/
@[simp, grind =]
theorem emdenEq18SignedBracket_apply (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) :
    emdenEq18SignedBracket k ω δ lam l m t =
      lam + (if 0 < Real.sin (ω * (t + δ)) then (1 : ℝ)
          else if Real.sin (ω * (t + δ)) < 0 then -1 else 0) *
        (k * (2 * (l : ℝ) + 1) / (2 * (emdenN l m : ℝ) * ω)) *
        (2 * (emdenN l m : ℝ) * emdenGlobalIntegral (emdenN l m) (Real.pi / 2) -
          emdenHypergeomTerm (emdenN l m) (Real.cos (ω * (t + δ)) ^ 2)) := by rfl

/-- Globally smooth, `2π / ω`-periodic signed hypergeometric solution repairing both `eq18`
errata across all of `ℝ` for every `l, m : ℕ`. -/
noncomputable def emdenEq18Signed (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) : ℝ :=
  Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
    (emdenEq18SignedBracket k ω δ lam l m t) ^ (1 / (2 * (l : ℝ) + 1))

/-- Defining equality for `emdenEq18Signed`. -/
theorem emdenEq18Signed_def (k ω δ lam : ℝ) (l m : ℕ) :
    emdenEq18Signed k ω δ lam l m = fun t ↦
      Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
        (emdenEq18SignedBracket k ω δ lam l m t) ^ (1 / (2 * (l : ℝ) + 1)) := by rfl

/-- Pointwise evaluation formula for `emdenEq18Signed`. -/
@[simp, grind =]
theorem emdenEq18Signed_apply (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) :
    emdenEq18Signed k ω δ lam l m t =
      Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
        (emdenEq18SignedBracket k ω δ lam l m t) ^ (1 / (2 * (l : ℝ) + 1)) := by rfl

private lemma emdenGlobalIntegral_pi (N : ℕ) (hN : 1 ≤ N) :
    emdenGlobalIntegral N Real.pi = 0 := by
  have hcomp := intervalIntegral.integral_comp_add_right (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun s : ℝ ↦ Real.cos s ^ (2 * N - 1)) (Real.pi / 2)
  have hshift : (-(Real.pi / 2) + Real.pi / 2 = 0) ∧ (Real.pi / 2 + Real.pi / 2 = Real.pi) := by
    constructor <;> ring
  rw [hshift.1, hshift.2] at hcomp
  have hodd : (fun s : ℝ ↦ Real.cos (s + Real.pi / 2) ^ (2 * N - 1)) =
      fun s ↦ -(Real.sin s ^ (2 * N - 1)) := by
    ext s
    rcases (⟨N - 1, by omega⟩ : ∃ k : ℕ, 2 * N - 1 = 2 * k + 1) with ⟨k, hk⟩
    rw [Real.cos_add_pi_div_two, hk, neg_pow, pow_add, pow_one,
      show (-1 : ℝ) ^ (2 * k) = 1 by simp [pow_mul]]
    ring
  rw [emdenGlobalIntegral_apply, ← hcomp, hodd, intervalIntegral.integral_neg]
  have hneg := intervalIntegral.integral_comp_neg (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun s : ℝ ↦ Real.sin s ^ (2 * N - 1))
  have hodd2 : (fun s : ℝ ↦ Real.sin (-s) ^ (2 * N - 1)) =
      fun s ↦ -(Real.sin s ^ (2 * N - 1)) := by
    ext s
    rcases (⟨N - 1, by omega⟩ : ∃ k : ℕ, 2 * N - 1 = 2 * k + 1) with ⟨k, hk⟩
    rw [Real.sin_neg, hk, neg_pow, pow_add, pow_one,
      show (-1 : ℝ) ^ (2 * k) = 1 by simp [pow_mul]]
    ring
  rw [neg_neg, hodd2, intervalIntegral.integral_neg] at hneg
  linarith

private lemma emdenGlobalIntegral_eq_zero_of_sin_eq_zero {N : ℕ} (hN : 1 ≤ N) {θ : ℝ}
    (hsin : Real.sin θ = 0) : emdenGlobalIntegral N θ = 0 := by
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨k, rfl⟩
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hθ : (k : ℝ) * Real.pi = 0 + (m : ℤ) • (2 * Real.pi) := by
      rw [hm, zsmul_eq_mul]; push_cast; ring
    rw [hθ, (periodic_emdenGlobalIntegral hN).zsmul m 0, emdenGlobalIntegral_zero]
  · have hθ : (k : ℝ) * Real.pi = Real.pi + (m : ℤ) • (2 * Real.pi) := by
      rw [hm, zsmul_eq_mul]; push_cast; ring
    rw [hθ, (periodic_emdenGlobalIntegral hN).zsmul m Real.pi, emdenGlobalIntegral_pi N hN]

/-- **Sharp global equivalence**: for every `t : ℝ` and every `(l, m : ℕ)` (with `ω ≠ 0`),
`emdenEq18SignedBracket` equals `emdenGlobalBracket`. -/
theorem emdenEq18SignedBracket_eq_emdenGlobalBracket (k ω δ lam : ℝ) (l m : ℕ) (hω : ω ≠ 0)
    (t : ℝ) :
    emdenEq18SignedBracket k ω δ lam l m t = emdenGlobalBracket k ω δ lam l m t := by
  have hN : (emdenN l m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := emdenN_pos l m; omega)
  set θ := ω * (t + δ)
  rw [emdenEq18SignedBracket_apply, emdenGlobalBracket_apply]
  rcases lt_trichotomy (Real.sin θ) 0 with hneg | hzero | hpos
  · have hnot : ¬ (0 < Real.sin θ) := not_lt.mpr hneg.le
    have hcon := two_mul_globalIntegral_sub_hypergeomTerm_of_sin_neg (emdenN_pos l m) hneg
    have hite : (if 0 < Real.sin θ then (1 : ℝ) else if Real.sin θ < 0 then -1 else 0) = -1 := by
      simp [hnot, hneg]
    rw [hite,
      show 2 * (emdenN l m : ℝ) * emdenGlobalIntegral (emdenN l m) (Real.pi / 2) -
          emdenHypergeomTerm (emdenN l m) (Real.cos θ ^ 2) =
        -(2 * (emdenN l m : ℝ) * emdenGlobalIntegral (emdenN l m) θ) by linarith]
    field_simp [hN, hω]; ring
  · have hI0 := emdenGlobalIntegral_eq_zero_of_sin_eq_zero (emdenN_pos l m) hzero
    dsimp only [θ] at hzero hI0
    have hite : (if 0 < Real.sin (ω * (t + δ)) then (1 : ℝ)
        else if Real.sin (ω * (t + δ)) < 0 then -1 else 0) = 0 := by
      rw [hzero]; norm_num
    rw [hite, zero_mul, zero_mul, add_zero, hI0, mul_zero, add_zero]
  · have hcon := two_mul_globalIntegral_add_hypergeomTerm_of_sin_pos (emdenN_pos l m) hpos
    have hite : (if 0 < Real.sin θ then (1 : ℝ) else if Real.sin θ < 0 then -1 else 0) = 1 := by
      simp [hpos]
    rw [hite,
      show 2 * (emdenN l m : ℝ) * emdenGlobalIntegral (emdenN l m) (Real.pi / 2) -
          emdenHypergeomTerm (emdenN l m) (Real.cos θ ^ 2) =
        2 * (emdenN l m : ℝ) * emdenGlobalIntegral (emdenN l m) θ by linarith]
    field_simp [hN, hω]; ring

/-- **Sharp global equivalence**: `emdenEq18Signed` equals `emdenGlobalSol` at every `t : ℝ`. -/
theorem emdenEq18Signed_eq_emdenGlobalSol (k ω δ lam : ℝ) (l m : ℕ) (hω : ω ≠ 0) (t : ℝ) :
    emdenEq18Signed k ω δ lam l m t = emdenGlobalSol k ω δ lam l m t := by
  rw [emdenEq18Signed_apply, emdenGlobalSol_apply,
    emdenEq18SignedBracket_eq_emdenGlobalBracket k ω δ lam l m hω t]

/-- Global `m = 0` (`C₂ = 0`) smooth `2π / ω`-periodic ODE verification for the repaired
hypergeometric solution `emdenEq18Signed`. -/
theorem isGeneralizedEmdenSol_emdenEq18Signed_zero
    {k C₀ C₁ c₁ δ lam : ℝ} {l : ℕ}
    (hΔ : 0 < 4 * ((0 : ℝ) - 1) * C₀ - (C₁ - 2 * c₁) ^ 2)
    (hden : ∀ t : ℝ, 0 < emdenGlobalBracket k (emdenOmega C₀ C₁ 0 c₁) δ lam l 0 t) :
    let ω := emdenOmega C₀ C₁ 0 c₁
    Function.Periodic (emdenEq18Signed k ω δ lam l 0) (2 * Real.pi / ω) ∧
    Differentiable ℝ (emdenEq18Signed k ω δ lam l 0) ∧
    IsGeneralizedEmdenSolOn k C₀ C₁ 0 c₁ (2 * l + 1) Set.univ
      (emdenEq18Signed k ω δ lam l 0) := by
  intro ω
  have hω : ω ≠ 0 := by
    dsimp only [ω]; rw [emdenOmega_apply]; exact div_ne_zero (Real.sqrt_pos.mpr hΔ).ne' two_ne_zero
  have heq : emdenEq18Signed k ω δ lam l 0 = emdenGlobalSol k ω δ lam l 0 :=
    funext (emdenEq18Signed_eq_emdenGlobalSol k ω δ lam l 0 hω)
  rw [heq]
  exact ⟨periodic_emdenGlobalSol k ω δ lam l 0 hω,
    differentiable_emdenGlobalSol hω hden,
    isGeneralizedEmdenSol_emdenGlobalSol_zero hΔ hden⟩

/-- Repaired hypergeometric verification of the Figure 2 family for
`ω = 1, k = 1, δ = 0, λ = 400, m = 2, l ∈ {1..5}`. -/
theorem emdenEq18Signed_fig2_sol {l : ℕ} (hl1 : 1 ≤ l) (hl5 : l ≤ 5) :
    (∀ t : ℝ, 0 < emdenEq18SignedBracket 1 1 0 400 l 2 t) ∧
    Function.Periodic (emdenEq18Signed 1 1 0 400 l 2) (2 * Real.pi) ∧
    Differentiable ℝ (emdenEq18Signed 1 1 0 400 l 2) ∧
    IsGeneralizedEmdenSolOn 1 (-5) 0 (4 / 5) 0 (2 * l + 1) {t : ℝ | Real.cos t ≠ 0}
      (emdenEq18Signed 1 1 0 400 l 2) := by
  have heq_b : ∀ t : ℝ, emdenEq18SignedBracket 1 1 0 400 l 2 t =
      emdenGlobalBracket 1 1 0 400 l 2 t :=
    emdenEq18SignedBracket_eq_emdenGlobalBracket 1 1 0 400 l 2 one_ne_zero
  have heq_s : emdenEq18Signed 1 1 0 400 l 2 = emdenGlobalSol 1 1 0 400 l 2 :=
    funext (emdenEq18Signed_eq_emdenGlobalSol 1 1 0 400 l 2 one_ne_zero)
  have hfig := emdenFig2_sol hl1 hl5
  refine ⟨fun t ↦ ?_, ?_, ?_, ?_⟩
  · rw [heq_b t]; exact hfig.1 t
  · rw [heq_s]; exact hfig.2.1
  · rw [heq_s]; exact hfig.2.2.1
  · rw [heq_s]; exact hfig.2.2.2

end SharpRepair

end Papers.arxiv_2609_06932
