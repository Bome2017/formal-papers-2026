module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stephan, "Sharpness characterizes Hill
   functions", arXiv:2606.11426 (v1), https://arxiv.org/abs/2606.11426v1. Original paper
   copyright (c) 2026 Marc Stephan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sharpness Basics: Semi-Log Sharpness, Rational Responses, and Hill Functions

Formalization of Sections 1–2, Example 2.2, and Remark 3.7 of Marc Stephan,
*Sharpness characterizes Hill functions* (`arXiv:2606.11426v1`), together with calculus and
asymptotic infrastructure for rational input-output responses.

## Main declarations

- **Semi-log sharpness, chain rule, base-10 log derivative, and scale invariance**:
  `semiLogDeriv`, `absSharpness`, `posSharpness`, `negSharpness`,
  `semiLogDeriv_congr_Ioi`, `absSharpness_congr_Ioi`, `posSharpness_congr_Ioi`,
  `negSharpness_congr_Ioi`, `deriv_comp_exp`, `deriv_comp_exp_log`,
  `deriv_comp_ten_rpow_logb`, `semiLogDeriv_comp_mul_left`,
  `absSharpness_comp_mul_left`, `posSharpness_comp_mul_left`,
  `Papers.arxiv_2606_11426.negSharpness_comp_mul_left`.
- **Polynomial and rational input-output response carriers**:
  `polyOfCoeffs`, `eval_polyOfCoeffs`, `natDegree_polyOfCoeffs_le`,
  `coeff_polyOfCoeffs`, `polyOfCoeffs_eq_zero_iff`, `rationalResponse`,
  `eval_polyOfCoeffs_pos_of_pos`, `hasDerivAt_rationalResponse`,
  `differentiableAt_rationalResponse`, `semiLogDeriv_rationalResponse_eq`,
  `Papers.arxiv_2606_11426.tendsto_semiLogDeriv_rationalResponse_nhdsWithin_zero`,
  `Papers.arxiv_2606_11426.tendsto_semiLogDeriv_rationalResponse_atTop`,
  `Papers.arxiv_2606_11426.exists_abs_semiLogDeriv_eq_absSharpness_of_pos`,
  `Papers.arxiv_2606_11426.exists_semiLogDeriv_eq_posSharpness_of_pos`,
  `Papers.arxiv_2606_11426.exists_semiLogDeriv_eq_negSharpness_of_neg`.
- **Hill functions and negative Hill functions**:
  `hillFunction`, `normHillFunction`, `negHillFunction`,
  `hillFunction_eq_rationalResponse`, `negHillFunction_eq_rationalResponse`,
  `hasDerivAt_hillFunction`, `hasDerivAt_negHillFunction`,
  `semiLogDeriv_hillFunction`, `semiLogDeriv_negHillFunction`,
  `semiLogDeriv_hillFunction_self`, `semiLogDeriv_negHillFunction_self`,
  `semiLogDeriv_hillFunction_le`, `semiLogDeriv_hillFunction_eq_iff`,
  `neg_div_le_semiLogDeriv_negHillFunction`, `semiLogDeriv_negHillFunction_eq_iff`.
- **Martinez-Corral position, steepness, and Hill-function asymptotics**:
  `halfLevel`, `halfMaxPos`, `normalizedResponse`, `steepnessOn`,
  `steepnessPosOn`, `halfLevel_hillFunction`, `halfMaxPos_hillFunction`,
  `normalizedResponse_hillFunction`, `steepnessOn_Ioi_hillFunction`,
  `steepnessOn_Ici_hillFunction`, `steepnessPosOn_Ici_hillFunction`,
  `steepnessPosOn_Ioi_hillFunction`, `absSharpness_hillFunction`,
  `absSharpness_normHillFunction`, `absSharpness_negHillFunction`,
  `tendsto_hillSteepnessPos_atTop`, `hillSteepnessPos_mul_hillSteepness_sub`,
  `Papers.arxiv_2606_11426.tendsto_hillSteepnessPos_mul_hillSteepness_sub`.

## Source correspondence

- Section 1 (Introduction, Eq. (1.1)):
  `hillFunction`, `polyOfCoeffs`, `rationalResponse`.
- Section 2 (Sharpness of input-output responses):
  - Definition 2.1: `absSharpness`, `posSharpness`, `negSharpness`.
  - Semi-log scale invariance: `deriv_comp_exp`, `deriv_comp_exp_log`,
    `semiLogDeriv_comp_mul_left`, `absSharpness_comp_mul_left`,
    `posSharpness_comp_mul_left`, `negSharpness_comp_mul_left`.
  - Martinez-Corral position/steepness & Example 2.2: `halfLevel`, `halfMaxPos`,
    `normalizedResponse`, `steepnessOn`, `steepnessPosOn`, and the
    `hillFunction` evaluations and asymptotics.
- Section 3 (Hill functions as the universal Hopfield barrier):
  - Negative Hill functions & Remark 3.7 ($\log_{10}$-scale steepness):
    `Papers.arxiv_2606_11426.negHillFunction`, `Papers.arxiv_2606_11426.deriv_comp_ten_rpow_logb`.
-/

@[expose] public section

open Filter Set
open scoped Topology Polynomial

namespace Papers.arxiv_2606_11426

/-! ### Sharpness Measures, Chain Rule, Base-10 & Scale Invariance -/

section SharpnessMeasures

/-- The semi-log derivative `x * deriv r x` of a real-valued function `r` at `x`. -/
noncomputable def semiLogDeriv (r : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv r x

/-- Definitional expansion of `Real.semiLogDeriv`. -/
theorem semiLogDeriv_def (r : ℝ → ℝ) (x : ℝ) : semiLogDeriv r x = x * deriv r x := rfl

@[simp]
theorem semiLogDeriv_const (c x : ℝ) : semiLogDeriv (fun _ ↦ c) x = 0 := by simp [semiLogDeriv_def]

@[simp]
theorem semiLogDeriv_neg (r : ℝ → ℝ) (x : ℝ) :
    semiLogDeriv (fun y ↦ -r y) x = -semiLogDeriv r x := by
  simp [semiLogDeriv_def, deriv.fun_neg]

/-- Scalar multiplication law for `Real.semiLogDeriv`. -/
theorem semiLogDeriv_const_mul (c : ℝ) (r : ℝ → ℝ) (x : ℝ) :
    semiLogDeriv (fun y ↦ c * r y) x = c * semiLogDeriv r x := by
  simp only [semiLogDeriv_def, deriv_const_mul_field]; ring

/-- Congruence of `Real.semiLogDeriv` on `(0, ∞)` for functions agreeing on `(0, ∞)`. -/
theorem semiLogDeriv_congr_Ioi {r₁ r₂ : ℝ → ℝ} (h : Set.EqOn r₁ r₂ (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) : semiLogDeriv r₁ x = semiLogDeriv r₂ x := by
  rw [semiLogDeriv_def, semiLogDeriv_def, h.deriv isOpen_Ioi hx]

/-- The absolute sharpness `sup_{x > 0} |x * r'(x)|` of `r` on `(0, ∞)`. -/
noncomputable def absSharpness (r : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |semiLogDeriv r x|) '' Set.Ioi 0)

/-- Definitional expansion of `Real.absSharpness`. -/
theorem absSharpness_def (r : ℝ → ℝ) :
    absSharpness r = sSup ((fun x ↦ |semiLogDeriv r x|) '' Set.Ioi 0) := rfl

/-- The positive sharpness `sup_{x > 0} x * r'(x)` of `r` on `(0, ∞)`. -/
noncomputable def posSharpness (r : ℝ → ℝ) : ℝ := sSup (semiLogDeriv r '' Set.Ioi 0)

/-- Definitional expansion of `Real.posSharpness`. -/
theorem posSharpness_def (r : ℝ → ℝ) : posSharpness r = sSup (semiLogDeriv r '' Set.Ioi 0) := rfl

/-- The negative sharpness `inf_{x > 0} x * r'(x)` of `r` on `(0, ∞)`. -/
noncomputable def negSharpness (r : ℝ → ℝ) : ℝ := sInf (semiLogDeriv r '' Set.Ioi 0)

/-- Definitional expansion of `Real.negSharpness`. -/
theorem negSharpness_def (r : ℝ → ℝ) : negSharpness r = sInf (semiLogDeriv r '' Set.Ioi 0) := rfl

/-- `Real.absSharpness` is always nonnegative. -/
theorem absSharpness_nonneg (r : ℝ → ℝ) : 0 ≤ absSharpness r :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

private lemma image_semiLogDeriv_congr_Ioi {r₁ r₂ : ℝ → ℝ} (h : Set.EqOn r₁ r₂ (Set.Ioi 0)) :
    semiLogDeriv r₁ '' Set.Ioi 0 = semiLogDeriv r₂ '' Set.Ioi 0 := by
  ext y; constructor <;> rintro ⟨x, hx, rfl⟩
  · exact ⟨x, hx, (semiLogDeriv_congr_Ioi h hx).symm⟩
  · exact ⟨x, hx, semiLogDeriv_congr_Ioi h hx⟩

/-- Congruence of `Real.absSharpness` for functions agreeing on `(0, ∞)`. -/
theorem absSharpness_congr_Ioi {r₁ r₂ : ℝ → ℝ} (h : Set.EqOn r₁ r₂ (Set.Ioi 0)) :
    absSharpness r₁ = absSharpness r₂ := by
  rw [absSharpness_def, absSharpness_def,
    ← Set.image_image abs (semiLogDeriv r₁), ← Set.image_image abs (semiLogDeriv r₂),
    image_semiLogDeriv_congr_Ioi h]

/-- Congruence of `Real.posSharpness` for functions agreeing on `(0, ∞)`. -/
theorem posSharpness_congr_Ioi {r₁ r₂ : ℝ → ℝ} (h : Set.EqOn r₁ r₂ (Set.Ioi 0)) :
    posSharpness r₁ = posSharpness r₂ := by
  rw [posSharpness_def, posSharpness_def, image_semiLogDeriv_congr_Ioi h]

/-- Congruence of `Real.negSharpness` for functions agreeing on `(0, ∞)`. -/
theorem negSharpness_congr_Ioi {r₁ r₂ : ℝ → ℝ} (h : Set.EqOn r₁ r₂ (Set.Ioi 0)) :
    negSharpness r₁ = negSharpness r₂ := by
  rw [negSharpness_def, negSharpness_def, image_semiLogDeriv_congr_Ioi h]

/-- Pointwise upper bound on `|semiLogDeriv r x|` by `absSharpness r` when bounded above. -/
theorem abs_semiLogDeriv_le_absSharpness {r : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |semiLogDeriv r x|) '' Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) : |semiLogDeriv r x| ≤ absSharpness r :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper bound criterion for `Real.absSharpness`. -/
theorem absSharpness_le {r : ℝ → ℝ} {M : ℝ} (hM : ∀ x > 0, |semiLogDeriv r x| ≤ M) :
    absSharpness r ≤ M :=
  csSup_le ⟨|semiLogDeriv r 1|, ⟨1, zero_lt_one, rfl⟩⟩ fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hM x hx

/-- Lower bound on `Real.absSharpness` from a witness on `(0, ∞)` when bounded above. -/
theorem le_absSharpness {r : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |semiLogDeriv r x|) '' Set.Ioi 0))
    {c x : ℝ} (hx : 0 < x) (hc : c ≤ |semiLogDeriv r x|) : c ≤ absSharpness r :=
  hc.trans (abs_semiLogDeriv_le_absSharpness hbdd hx)

/-- Pointwise upper bound on `semiLogDeriv r x` by `posSharpness r` when bounded above. -/
theorem semiLogDeriv_le_posSharpness {r : ℝ → ℝ}
    (hbdd : BddAbove (semiLogDeriv r '' Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    semiLogDeriv r x ≤ posSharpness r :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper bound criterion for `Real.posSharpness`. -/
theorem posSharpness_le {r : ℝ → ℝ} {M : ℝ} (hM : ∀ x > 0, semiLogDeriv r x ≤ M) :
    posSharpness r ≤ M :=
  csSup_le ⟨semiLogDeriv r 1, ⟨1, zero_lt_one, rfl⟩⟩ fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hM x hx

/-- Lower bound on `Real.posSharpness` from a witness on `(0, ∞)` when bounded above. -/
theorem le_posSharpness {r : ℝ → ℝ}
    (hbdd : BddAbove (semiLogDeriv r '' Set.Ioi 0))
    {c x : ℝ} (hx : 0 < x) (hc : c ≤ semiLogDeriv r x) : c ≤ posSharpness r :=
  hc.trans (semiLogDeriv_le_posSharpness hbdd hx)

/-- Pointwise lower bound on `semiLogDeriv r x` by `negSharpness r` when bounded below. -/
theorem negSharpness_le_semiLogDeriv {r : ℝ → ℝ}
    (hbdd : BddBelow (semiLogDeriv r '' Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    negSharpness r ≤ semiLogDeriv r x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Lower bound criterion for `Real.negSharpness`. -/
theorem le_negSharpness {r : ℝ → ℝ} {m : ℝ} (hm : ∀ x > 0, m ≤ semiLogDeriv r x) :
    m ≤ negSharpness r :=
  le_csInf ⟨semiLogDeriv r 1, ⟨1, zero_lt_one, rfl⟩⟩ fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hm x hx

/-- Upper bound on `Real.negSharpness` from a witness on `(0, ∞)` when bounded below. -/
theorem negSharpness_le {r : ℝ → ℝ}
    (hbdd : BddBelow (semiLogDeriv r '' Set.Ioi 0))
    {c x : ℝ} (hx : 0 < x) (hc : semiLogDeriv r x ≤ c) : negSharpness r ≤ c :=
  (negSharpness_le_semiLogDeriv hbdd hx).trans hc

/-- Negating a response swaps positive and negative sharpness:
`posSharpness (-r) = -negSharpness r`. -/
theorem posSharpness_neg (r : ℝ → ℝ) :
    posSharpness (fun y ↦ -r y) = -negSharpness r := by
  rw [posSharpness_def, negSharpness_def, ← Real.sSup_neg]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_neg, semiLogDeriv_neg]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ (neg_neg _).symm⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩

/-- Negating a response swaps negative and positive sharpness:
`negSharpness (-r) = -posSharpness r`. -/
theorem negSharpness_neg (r : ℝ → ℝ) :
    negSharpness (fun y ↦ -r y) = -posSharpness r := by
  have h := posSharpness_neg (fun y ↦ -r y); simp only [neg_neg] at h; linarith

/-- Absolute sharpness is invariant under negation `r ↦ -r`. -/
theorem absSharpness_neg (r : ℝ → ℝ) : absSharpness (fun y ↦ -r y) = absSharpness r := by
  simp [absSharpness_def]

/-- Semi-log chain rule: `d/dz (r (exp z)) = exp z * r'(exp z) = semiLogDeriv r (exp z)`. -/
theorem deriv_comp_exp (r : ℝ → ℝ) (z : ℝ) :
    deriv (fun t ↦ r (Real.exp t)) z = semiLogDeriv r (Real.exp z) := by
  rw [semiLogDeriv_def]
  by_cases hr : DifferentiableAt ℝ r (Real.exp z)
  · simpa [Function.comp_def, mul_comm] using (hr.hasDerivAt.comp z (Real.hasDerivAt_exp z)).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ r (Real.exp t)) z := by
      intro hd; apply hr; rw [← Real.log_exp z] at hd
      exact (hd.comp (Real.exp z) (Real.differentiableAt_log
        (Real.exp_pos z).ne')).congr_of_eventuallyEq
          (eventually_of_mem (Ioi_mem_nhds (Real.exp_pos z)) fun u hu ↦ by simp [Real.exp_log hu])
    rw [deriv_zero_of_not_differentiableAt hr, deriv_zero_of_not_differentiableAt hnd, mul_zero]

/-- Semi-log chain rule evaluated at `z = log x` for `x > 0`. -/
theorem deriv_comp_exp_log (r : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun z ↦ r (Real.exp z)) (Real.log x) = semiLogDeriv r x := by
  rw [deriv_comp_exp, Real.exp_log hx]

/-- Base-10 semi-log chain rule:
`d/dy (r (10 ^ y))` at `y = log₁₀ x` equals `log 10 * semiLogDeriv r x` for `x > 0`. -/
theorem deriv_comp_ten_rpow_logb (r : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun y : ℝ ↦ r ((10 : ℝ) ^ y)) (Real.logb 10 x) = Real.log 10 * semiLogDeriv r x := by
  have hfn : (fun y : ℝ ↦ r ((10 : ℝ) ^ y)) =
      fun y : ℝ ↦ (fun t ↦ r (Real.exp t)) (Real.log 10 * y) := by
    ext y; rw [Real.rpow_def_of_pos (by positivity)]
  have hlog10 : Real.log 10 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by positivity) (by norm_num)
  rw [hfn, deriv_comp_mul_left (f := fun t ↦ r (Real.exp t)), smul_eq_mul, Real.logb,
    mul_div_cancel₀ _ hlog10, deriv_comp_exp_log r hx]

/-- Scale invariance of `Real.semiLogDeriv` under multiplicative rescaling `x ↦ c * x`. -/
theorem semiLogDeriv_comp_mul_left (c : ℝ) (r : ℝ → ℝ) (x : ℝ) :
    semiLogDeriv (fun y ↦ r (c * y)) x = semiLogDeriv r (c * x) := by
  rw [semiLogDeriv_def, semiLogDeriv_def, deriv_comp_mul_left, smul_eq_mul]; ring

private lemma image_semiLogDeriv_comp_mul_left {c : ℝ} (hc : 0 < c) (r : ℝ → ℝ) :
    (fun x ↦ semiLogDeriv (fun y ↦ r (c * y)) x) '' Set.Ioi 0 =
      semiLogDeriv r '' Set.Ioi 0 := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨c * x, mul_pos hc hx, (semiLogDeriv_comp_mul_left c r x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x / c, div_pos hx hc, ?_⟩
    dsimp only; rw [semiLogDeriv_comp_mul_left, mul_div_cancel₀ _ hc.ne']

/-- Scale invariance of `Real.absSharpness` under `x ↦ c * x` for `c > 0`. -/
theorem absSharpness_comp_mul_left {c : ℝ} (hc : 0 < c) (r : ℝ → ℝ) :
    absSharpness (fun y ↦ r (c * y)) = absSharpness r := by
  rw [absSharpness_def, absSharpness_def,
    ← Set.image_image abs (fun x ↦ semiLogDeriv (fun y ↦ r (c * y)) x),
    ← Set.image_image abs (semiLogDeriv r), image_semiLogDeriv_comp_mul_left hc r]

/-- Scale invariance of `Real.posSharpness` under `x ↦ c * x` for `c > 0`. -/
theorem posSharpness_comp_mul_left {c : ℝ} (hc : 0 < c) (r : ℝ → ℝ) :
    posSharpness (fun y ↦ r (c * y)) = posSharpness r := by
  rw [posSharpness_def, posSharpness_def, image_semiLogDeriv_comp_mul_left hc r]

/-- Scale invariance of `Real.negSharpness` under `x ↦ c * x` for `c > 0`. -/
theorem negSharpness_comp_mul_left {c : ℝ} (hc : 0 < c) (r : ℝ → ℝ) :
    negSharpness (fun y ↦ r (c * y)) = negSharpness r := by
  rw [negSharpness_def, negSharpness_def, image_semiLogDeriv_comp_mul_left hc r]

end SharpnessMeasures

/-! ### Polynomial and Rational Response Carriers -/

section RationalResponses

/-- Real polynomial `∑ i, c i * X ^ i` constructed from `c : Fin (n + 1) → ℝ`. -/
noncomputable def polyOfCoeffs {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

/-- Definitional expansion of `Real.polyOfCoeffs`. -/
theorem polyOfCoeffs_def {n : ℕ} (c : Fin (n + 1) → ℝ) :
    polyOfCoeffs c = ∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) := rfl

@[simp, grind =]
theorem eval_polyOfCoeffs {n : ℕ} (c : Fin (n + 1) → ℝ) (x : ℝ) :
    (polyOfCoeffs c).eval x = ∑ i : Fin (n + 1), c i * x ^ (i : ℕ) := by
  rw [polyOfCoeffs_def, ← Polynomial.coe_evalRingHom, map_sum]; simp

@[simp, grind =]
theorem coeff_polyOfCoeffs {n : ℕ} (c : Fin (n + 1) → ℝ) (k : ℕ) :
    (polyOfCoeffs c).coeff k = if hk : k < n + 1 then c ⟨k, hk⟩ else 0 := by
  rw [polyOfCoeffs_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
    · intro hm; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin (n + 1))) hm
  · exact Finset.sum_eq_zero fun j _ ↦ by
      have hne : k ≠ (j : ℕ) := fun h ↦ hk (h ▸ j.isLt); simp [hne]

theorem coeff_polyOfCoeffs_fin {n : ℕ} (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (polyOfCoeffs c).coeff (i : ℕ) = c i := by simp [i.isLt]

/-- Degree bound `(polyOfCoeffs c).natDegree ≤ n`. -/
theorem natDegree_polyOfCoeffs_le {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (polyOfCoeffs c).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ hk ↦ by simp [Nat.not_lt_of_ge hk]

@[simp, grind =]
theorem polyOfCoeffs_zero {n : ℕ} : polyOfCoeffs (0 : Fin (n + 1) → ℝ) = 0 := by
  simp [polyOfCoeffs_def]

/-- Injectivity of `Real.polyOfCoeffs` on `Fin (n + 1) → ℝ`. -/
theorem polyOfCoeffs_inj {n : ℕ} : Function.Injective (@polyOfCoeffs n) := by
  intro _ _ h; ext i; simpa [i.isLt] using congrArg (fun p : ℝ[X] ↦ p.coeff (i : ℕ)) h

@[simp, grind =]
theorem polyOfCoeffs_eq_zero_iff {n : ℕ} (c : Fin (n + 1) → ℝ) :
    polyOfCoeffs c = 0 ↔ c = 0 := by
  rw [← @polyOfCoeffs_zero n]; exact polyOfCoeffs_inj.eq_iff

theorem polyOfCoeffs_eq_zero_iff_forall {n : ℕ} (c : Fin (n + 1) → ℝ) :
    polyOfCoeffs c = 0 ↔ ∀ i, c i = 0 := by
  rw [polyOfCoeffs_eq_zero_iff, funext_iff]; rfl

/-- Nonnegativity of `(polyOfCoeffs β).eval x` for `0 ≤ β` and `0 ≤ x`. -/
theorem eval_polyOfCoeffs_nonneg_of_nonneg {n : ℕ} {β : Fin (n + 1) → ℝ}
    (hβ : ∀ i, 0 ≤ β i) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (polyOfCoeffs β).eval x := by
  rw [eval_polyOfCoeffs]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ i) (pow_nonneg hx _)

/-- Strict positivity of `(polyOfCoeffs β).eval x` for `x > 0` when `0 ≤ β` and `β ≠ 0`. -/
theorem eval_polyOfCoeffs_pos_of_pos {n : ℕ} {β : Fin (n + 1) → ℝ}
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) {x : ℝ} (hx : 0 < x) :
    0 < (polyOfCoeffs β).eval x := by
  obtain ⟨i₀, hi₀⟩ := hβ_ne
  rw [eval_polyOfCoeffs]
  have hterm : 0 < β i₀ * x ^ (i₀ : ℕ) :=
    mul_pos (lt_of_le_of_ne (hβ_nonneg i₀) hi₀.symm) (pow_pos hx _)
  exact hterm.trans_le (Finset.single_le_sum
    (fun i _ ↦ mul_nonneg (hβ_nonneg i) (pow_nonneg hx.le _)) (Finset.mem_univ i₀))

private lemma mul_eval_derivative_polyOfCoeffs {n : ℕ} (c : Fin (n + 1) → ℝ) (x : ℝ) :
    x * (polyOfCoeffs c).derivative.eval x = ∑ i : Fin (n + 1), (i : ℝ) * c i * x ^ (i : ℕ) := by
  rw [polyOfCoeffs_def, Polynomial.derivative_sum, ← Polynomial.coe_evalRingHom, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X_pow]
  cases hi : (i : ℕ) with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ']; ring

/-- Rational input-output response `(polyOfCoeffs α).eval x / (polyOfCoeffs β).eval x`. -/
noncomputable def rationalResponse {n : ℕ} (α β : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  (polyOfCoeffs α).eval x / (polyOfCoeffs β).eval x

/-- Definitional expansion of `Real.rationalResponse`. -/
theorem rationalResponse_def {n : ℕ} (α β : Fin (n + 1) → ℝ) (x : ℝ) :
    rationalResponse α β x = (polyOfCoeffs α).eval x / (polyOfCoeffs β).eval x := rfl

/-- Negating numerator coefficients negates `Real.rationalResponse`. -/
theorem rationalResponse_neg_left {n : ℕ} (α β : Fin (n + 1) → ℝ) (x : ℝ) :
    rationalResponse (-α) β x = -rationalResponse α β x := by
  simp [rationalResponse_def, Finset.sum_neg_distrib, neg_div]

/-- Derivative of `Real.rationalResponse α β` at any point where the denominator is nonzero. -/
theorem hasDerivAt_rationalResponse {n : ℕ} (α β : Fin (n + 1) → ℝ) {x : ℝ}
    (hβx : (polyOfCoeffs β).eval x ≠ 0) :
    HasDerivAt (rationalResponse α β)
      (((polyOfCoeffs α).derivative.eval x * (polyOfCoeffs β).eval x -
        (polyOfCoeffs α).eval x * (polyOfCoeffs β).derivative.eval x) /
        ((polyOfCoeffs β).eval x) ^ 2) x :=
  (Polynomial.hasDerivAt _ x).fun_div (Polynomial.hasDerivAt _ x) hβx

/-- Differentiability of `Real.rationalResponse α β` where the denominator is nonzero. -/
theorem differentiableAt_rationalResponse {n : ℕ} (α β : Fin (n + 1) → ℝ) {x : ℝ}
    (hβx : (polyOfCoeffs β).eval x ≠ 0) : DifferentiableAt ℝ (rationalResponse α β) x :=
  (hasDerivAt_rationalResponse α β hβx).differentiableAt

/-- Explicit formula for `semiLogDeriv (rationalResponse α β) x` when
`(polyOfCoeffs β).eval x ≠ 0`. -/
theorem semiLogDeriv_rationalResponse_eq {n : ℕ} (α β : Fin (n + 1) → ℝ) {x : ℝ}
    (hβx : (polyOfCoeffs β).eval x ≠ 0) :
    semiLogDeriv (rationalResponse α β) x =
      ((∑ i : Fin (n + 1), (i : ℝ) * α i * x ^ (i : ℕ)) * (polyOfCoeffs β).eval x -
        (polyOfCoeffs α).eval x * (∑ i : Fin (n + 1), (i : ℝ) * β i * x ^ (i : ℕ))) /
        ((polyOfCoeffs β).eval x) ^ 2 := by
  rw [semiLogDeriv_def, (hasDerivAt_rationalResponse α β hβx).deriv, mul_div_assoc', mul_sub,
    ← mul_assoc, ← mul_assoc, mul_eval_derivative_polyOfCoeffs α x,
    mul_comm x ((polyOfCoeffs α).eval x), mul_assoc ((polyOfCoeffs α).eval x) x _,
    mul_eval_derivative_polyOfCoeffs β x]

/-- Semi-log derivative formula for `Real.rationalResponse α β` on `(0, ∞)` when `0 ≤ β` and
`β ≠ 0`. -/
theorem semiLogDeriv_rationalResponse_eq_of_pos {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) {x : ℝ} (hx : 0 < x) :
    semiLogDeriv (rationalResponse α β) x =
      ((∑ i : Fin (n + 1), (i : ℝ) * α i * x ^ (i : ℕ)) * (polyOfCoeffs β).eval x -
        (polyOfCoeffs α).eval x * (∑ i : Fin (n + 1), (i : ℝ) * β i * x ^ (i : ℕ))) /
        ((polyOfCoeffs β).eval x) ^ 2 :=
  semiLogDeriv_rationalResponse_eq α β (eval_polyOfCoeffs_pos_of_pos hβ_nonneg hβ_ne hx).ne'

/-- Continuity of `semiLogDeriv (rationalResponse α β)` on `(0, ∞)` under `0 ≤ β`, `β ≠ 0`. -/
theorem continuousOn_semiLogDeriv_rationalResponse_Ioi {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) :
    ContinuousOn (semiLogDeriv (rationalResponse α β)) (Set.Ioi 0) := by
  refine ContinuousOn.congr (ContinuousOn.div ?_ ((Polynomial.continuousOn _).pow 2) fun x hx ↦
    pow_ne_zero 2 (eval_polyOfCoeffs_pos_of_pos hβ_nonneg hβ_ne hx).ne') fun x hx ↦
      semiLogDeriv_rationalResponse_eq α β (eval_polyOfCoeffs_pos_of_pos hβ_nonneg hβ_ne hx).ne'
  exact ((continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul (continuous_pow _)).continuousOn.mul (Polynomial.continuousOn _)).sub
    ((Polynomial.continuousOn _).mul (continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul (continuous_pow _)).continuousOn)

/-- As `x → 0⁺`, `semiLogDeriv (rationalResponse α β) x → 0` when `0 ≤ β`, `β ≠ 0`, and
`β i = 0 → α i = 0`. -/
theorem tendsto_semiLogDeriv_rationalResponse_nhdsWithin_zero {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0) :
    Tendsto (semiLogDeriv (rationalResponse α β)) (𝓝[>] 0) (𝓝 0) := by
  let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ β i ≠ 0
  have hI_ne : I.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hβ_ne; exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  let k₀ : Fin (n + 1) := I.min' hI_ne
  have hk₀_mem : k₀ ∈ I := I.min'_mem hI_ne
  let P₀ : ℝ → ℝ := fun x ↦ ∑ i ∈ I, α i * x ^ ((i : ℕ) - (k₀ : ℕ))
  let Q₀ : ℝ → ℝ := fun x ↦ ∑ i ∈ I, β i * x ^ ((i : ℕ) - (k₀ : ℕ))
  let P₁ : ℝ → ℝ := fun x ↦ ∑ i ∈ I, (i : ℝ) * α i * x ^ ((i : ℕ) - (k₀ : ℕ))
  let Q₁ : ℝ → ℝ := fun x ↦ ∑ i ∈ I, (i : ℝ) * β i * x ^ ((i : ℕ) - (k₀ : ℕ))
  have hfactor : ∀ (c : Fin (n + 1) → ℝ) (_ : ∀ i, β i = 0 → c i = 0) (x : ℝ),
      ∑ i : Fin (n + 1), c i * x ^ (i : ℕ) =
        x ^ (k₀ : ℕ) * ∑ i ∈ I, c i * x ^ ((i : ℕ) - (k₀ : ℕ)) := fun c hc x ↦ by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.filter_subset (fun i ↦ β i ≠ 0) Finset.univ)
      fun i _ hiI ↦ by
        simp [hc i (by_contra fun hne ↦ hiI (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩))]]
    exact Finset.sum_congr rfl fun i hiI ↦ by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (I.min'_le i hiI)]
  have h_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      semiLogDeriv (rationalResponse α β) x = (P₁ x * Q₀ x - P₀ x * Q₁ x) / (Q₀ x) ^ 2 := by
    intro x hx
    rw [semiLogDeriv_rationalResponse_eq α β (eval_polyOfCoeffs_pos_of_pos hβ_nonneg hβ_ne hx).ne',
      eval_polyOfCoeffs, eval_polyOfCoeffs, hfactor α hαβ x, hfactor β (fun _ h ↦ h) x]
    have hP₁ : ∑ i : Fin (n + 1), (i : ℝ) * α i * x ^ (i : ℕ) = x ^ (k₀ : ℕ) * P₁ x := by
      simpa only [← mul_assoc] using
        hfactor (fun i ↦ (i : ℝ) * α i) (fun i hi ↦ by simp [hαβ i hi]) x
    have hQ₁ : ∑ i : Fin (n + 1), (i : ℝ) * β i * x ^ (i : ℕ) = x ^ (k₀ : ℕ) * Q₁ x := by
      simpa only [← mul_assoc] using hfactor (fun i ↦ (i : ℝ) * β i) (fun i hi ↦ by simp [hi]) x
    rw [hP₁, hQ₁]
    change (x ^ (k₀ : ℕ) * P₁ x * (x ^ (k₀ : ℕ) * Q₀ x) -
      x ^ (k₀ : ℕ) * P₀ x * (x ^ (k₀ : ℕ) * Q₁ x)) / (x ^ (k₀ : ℕ) * Q₀ x) ^ 2 = _
    have hxk : (x ^ (k₀ : ℕ)) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ hx.ne')
    calc
      (x ^ (k₀ : ℕ) * P₁ x * (x ^ (k₀ : ℕ) * Q₀ x) -
          x ^ (k₀ : ℕ) * P₀ x * (x ^ (k₀ : ℕ) * Q₁ x)) / (x ^ (k₀ : ℕ) * Q₀ x) ^ 2
        = ((x ^ (k₀ : ℕ)) ^ 2 * (P₁ x * Q₀ x - P₀ x * Q₁ x)) /
            ((x ^ (k₀ : ℕ)) ^ 2 * (Q₀ x) ^ 2) := by ring
      _ = (P₁ x * Q₀ x - P₀ x * Q₁ x) / (Q₀ x) ^ 2 := mul_div_mul_left _ _ hxk
  have h_eval0 : ∀ c : Fin (n + 1) → ℝ,
      (∑ i ∈ I, c i * (0 : ℝ) ^ ((i : ℕ) - (k₀ : ℕ))) = c k₀ := fun c ↦ by
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro i hiI hne
      simp [zero_pow fun hz ↦
        hne (Fin.ext (le_antisymm (Nat.sub_eq_zero_iff_le.1 hz) (I.min'_le i hiI)))]
    · exact fun hm ↦ absurd hk₀_mem hm
  have hcont : ContinuousAt (fun x ↦ (P₁ x * Q₀ x - P₀ x * Q₁ x) / (Q₀ x) ^ 2) 0 := by
    have hsum : ∀ c : Fin (n + 1) → ℝ,
        ContinuousAt (fun x : ℝ ↦ ∑ i ∈ I, c i * x ^ ((i : ℕ) - (k₀ : ℕ))) 0 := fun _ ↦
      (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_pow _)).continuousAt
    refine ContinuousAt.div (((hsum _).mul (hsum _)).sub ((hsum _).mul (hsum _)))
      ((hsum _).pow 2) ?_
    change Q₀ 0 ^ 2 ≠ 0
    rw [show Q₀ 0 = β k₀ from h_eval0 β]
    exact pow_ne_zero 2 (Finset.mem_filter.1 hk₀_mem).2
  have hval0 : (P₁ 0 * Q₀ 0 - P₀ 0 * Q₁ 0) / (Q₀ 0) ^ 2 = 0 := by
    have hp1 : P₁ 0 = (k₀ : ℝ) * α k₀ := by
      simpa [P₁, mul_assoc] using h_eval0 fun i ↦ (i : ℝ) * α i
    have hq1 : Q₁ 0 = (k₀ : ℝ) * β k₀ := by
      simpa [Q₁, mul_assoc] using h_eval0 fun i ↦ (i : ℝ) * β i
    rw [show P₀ 0 = α k₀ from h_eval0 α, show Q₀ 0 = β k₀ from h_eval0 β, hp1, hq1]; ring_nf
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [hval0] at hlim
  exact hlim.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ (h_eq x hx).symm)

private lemma sum_rev_inv_pow {n : ℕ} (c : Fin (n + 1) → ℝ) {x : ℝ} (hx : x ≠ 0) :
    ∑ i : Fin (n + 1), c (Fin.rev i) * (x⁻¹) ^ (i : ℕ) =
      (x⁻¹) ^ n * ∑ i : Fin (n + 1), c i * x ^ (i : ℕ) := by
  let e := Function.Involutive.toPerm (Fin.rev : Fin (n + 1) → Fin (n + 1)) Fin.rev_involutive
  have h1 : ∑ i : Fin (n + 1), c (Fin.rev i) * (x⁻¹) ^ (i : ℕ) =
      ∑ i : Fin (n + 1), c i * (x⁻¹) ^ (Fin.rev i : ℕ) :=
    Fintype.sum_equiv e _ _ fun i ↦ by simp [e, Fin.rev_rev]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.isLt
  have hir : (Fin.rev i : ℕ) = n - (i : ℕ) := by rw [Fin.val_rev]; omega
  have hpow : (x⁻¹) ^ (n - (i : ℕ)) = (x⁻¹) ^ n * x ^ (i : ℕ) := calc
    (x⁻¹) ^ (n - (i : ℕ))
      = (x⁻¹) ^ (n - (i : ℕ)) * ((x⁻¹) ^ (i : ℕ) * x ^ (i : ℕ)) := by
          rw [← mul_pow, inv_mul_cancel₀ hx, one_pow, mul_one]
    _ = ((x⁻¹) ^ (n - (i : ℕ)) * (x⁻¹) ^ (i : ℕ)) * x ^ (i : ℕ) := by ring
    _ = (x⁻¹) ^ n * x ^ (i : ℕ) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hir, hpow]; ring

private lemma sum_rev_weighted_inv_pow {n : ℕ} (c : Fin (n + 1) → ℝ) {x : ℝ} (hx : x ≠ 0) :
    ∑ i : Fin (n + 1), (i : ℝ) * c (Fin.rev i) * (x⁻¹) ^ (i : ℕ) =
      (n : ℝ) * (x⁻¹) ^ n * ∑ i : Fin (n + 1), c i * x ^ (i : ℕ) -
        (x⁻¹) ^ n * ∑ i : Fin (n + 1), (i : ℝ) * c i * x ^ (i : ℕ) := by
  let e := Function.Involutive.toPerm (Fin.rev : Fin (n + 1) → Fin (n + 1)) Fin.rev_involutive
  have h1 : ∑ i : Fin (n + 1), (i : ℝ) * c (Fin.rev i) * (x⁻¹) ^ (i : ℕ) =
      ∑ i : Fin (n + 1), ((Fin.rev i : ℕ) : ℝ) * c i * (x⁻¹) ^ (Fin.rev i : ℕ) :=
    Fintype.sum_equiv e _ _ fun i ↦ by simp [e, Fin.rev_rev]
  have hA : ∑ i : Fin (n + 1), (n : ℝ) * c i * (x⁻¹) ^ (Fin.rev i : ℕ) =
      (n : ℝ) * ((x⁻¹) ^ n * ∑ i : Fin (n + 1), c i * x ^ (i : ℕ)) := by
    have he : ∑ i : Fin (n + 1), (n : ℝ) * c i * (x⁻¹) ^ (Fin.rev i : ℕ) =
        (n : ℝ) * ∑ i : Fin (n + 1), c (Fin.rev i) * (x⁻¹) ^ (i : ℕ) := by
      rw [Finset.mul_sum]; exact Fintype.sum_equiv e _ _ fun j ↦ by simp [e, Fin.rev_rev, mul_assoc]
    rw [he, sum_rev_inv_pow c hx]
  have hB : ∑ i : Fin (n + 1), (i : ℝ) * c i * (x⁻¹) ^ (Fin.rev i : ℕ) =
      (x⁻¹) ^ n * ∑ i : Fin (n + 1), (i : ℝ) * c i * x ^ (i : ℕ) := by
    have he : ∑ i : Fin (n + 1), (i : ℝ) * c i * (x⁻¹) ^ (Fin.rev i : ℕ) =
        ∑ i : Fin (n + 1), ((Fin.rev i : ℕ) : ℝ) * c (Fin.rev i) * (x⁻¹) ^ (i : ℕ) :=
      Fintype.sum_equiv e _ _ fun j ↦ by simp [e, Fin.rev_rev]
    rw [he]; simpa [mul_assoc] using sum_rev_inv_pow (fun i : Fin (n + 1) ↦ (i : ℝ) * c i) hx
  have hL : ∀ i : Fin (n + 1), ((Fin.rev i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := fun i ↦ by
    have hir : (Fin.rev i : ℕ) = n - (i : ℕ) := by rw [Fin.val_rev]; omega
    rw [hir, Nat.cast_sub (Nat.lt_succ_iff.1 i.isLt)]
  rw [h1]; simp_rw [hL, sub_mul, Finset.sum_sub_distrib]; rw [hA, hB]; ring

/-- As `x → +∞`, `semiLogDeriv (rationalResponse α β) x → 0` when `0 ≤ β`, `β ≠ 0`, and
`β i = 0 → α i = 0`. -/
theorem tendsto_semiLogDeriv_rationalResponse_atTop {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0) :
    Tendsto (semiLogDeriv (rationalResponse α β)) atTop (𝓝 0) := by
  let α' : Fin (n + 1) → ℝ := fun i ↦ α (Fin.rev i)
  let β' : Fin (n + 1) → ℝ := fun i ↦ β (Fin.rev i)
  have hβ'_ne : ∃ i, β' i ≠ 0 := let ⟨i₀, hi₀⟩ := hβ_ne; ⟨Fin.rev i₀, by simpa [β'] using hi₀⟩
  have hlim_neg : Tendsto (fun x : ℝ ↦ -semiLogDeriv (rationalResponse α' β') x⁻¹)
      atTop (𝓝 0) := by
    have h := ((tendsto_semiLogDeriv_rationalResponse_nhdsWithin_zero α' β'
      (fun i ↦ hβ_nonneg _) hβ'_ne (fun i hi ↦ hαβ _ hi)).comp
        tendsto_inv_atTop_nhdsGT_zero).neg
    rwa [neg_zero] at h
  refine hlim_neg.congr' (eventuallyEq_of_mem (Ioi_mem_atTop 0) fun x hx ↦ ?_)
  have hDx := (eval_polyOfCoeffs_pos_of_pos hβ_nonneg hβ_ne hx).ne'
  have hDx' := (eval_polyOfCoeffs_pos_of_pos (fun i ↦ hβ_nonneg _) hβ'_ne (inv_pos.2 hx)).ne'
  rw [semiLogDeriv_rationalResponse_eq α β hDx, semiLogDeriv_rationalResponse_eq α' β' hDx']
  simp only [eval_polyOfCoeffs] at hDx ⊢
  rw [sum_rev_inv_pow α hx.ne', sum_rev_inv_pow β hx.ne',
    sum_rev_weighted_inv_pow α hx.ne', sum_rev_weighted_inv_pow β hx.ne']
  have hxn : (1 / x) ^ n ≠ 0 := pow_ne_zero n (one_div_ne_zero hx.ne')
  field_simp; ring

private lemma bddAbove_image_Ioi_of_tendsto_zero {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Ioi 0))
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 0)) (hinf : Tendsto g atTop (𝓝 0)) :
    BddAbove (g '' Set.Ioi 0) := by
  obtain ⟨a, ha_pos, ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h0 (Iio_mem_nhds zero_lt_one))
  obtain ⟨b0, hb0⟩ := eventually_atTop.1 (hinf (Iio_mem_nhds zero_lt_one))
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
    (hcont.mono fun _ hx ↦ ha_pos.trans_le hx.1)).bddAbove
  refine ⟨max C 1, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ ?_⟩
  by_cases hxa : x < a
  · exact (ha ⟨hx, hxa⟩).le.trans (le_max_right C 1)
  · by_cases hxb : max a b0 < x
    · exact (hb0 x ((le_max_right a b0).trans hxb.le)).le.trans (le_max_right C 1)
    · exact (hC ⟨x, ⟨not_lt.1 hxa, not_lt.1 hxb⟩, rfl⟩).trans (le_max_left C 1)

private lemma exists_eq_sSup_Ioi_of_pos {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Ioi 0))
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 0)) (hinf : Tendsto g atTop (𝓝 0))
    (hpos : 0 < sSup (g '' Set.Ioi 0)) : ∃ x > 0, g x = sSup (g '' Set.Ioi 0) := by
  obtain ⟨a, ha_pos, ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h0 (Iio_mem_nhds (half_pos hpos)))
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hinf (Iio_mem_nhds (half_pos hpos)))
  have hne : (g '' Set.Ioi 0).Nonempty := ⟨g 1, 1, zero_lt_one, rfl⟩
  have hbdd := bddAbove_image_Ioi_of_tendsto_zero hcont h0 hinf
  obtain ⟨_, ⟨x₀, hx₀_pos, rfl⟩, hx₀⟩ := exists_lt_of_lt_csSup hne (half_lt_self hpos)
  have hx₀a : a ≤ x₀ := by_contra fun h ↦ (hx₀.trans (ha ⟨hx₀_pos, not_le.1 h⟩)).false
  have hx₀b : x₀ ≤ b := by_contra fun h ↦ (hx₀.trans (hb x₀ (not_le.1 h).le)).false
  obtain ⟨xm, hxm_mem, hxm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x₀, hx₀a, hx₀b⟩
    (hcont.mono fun _ hx ↦ ha_pos.trans_le hx.1)
  have hM2_lt_xm : sSup (g '' Set.Ioi 0) / 2 < g xm := hx₀.trans_le (hxm_max ⟨hx₀a, hx₀b⟩)
  refine ⟨xm, ha_pos.trans_le hxm_mem.1, le_antisymm
    (le_csSup hbdd ⟨xm, ha_pos.trans_le hxm_mem.1, rfl⟩)
    (csSup_le hne fun _ ⟨x, hx, hy⟩ ↦ hy ▸ ?_)⟩
  by_cases hxa : x < a
  · exact (ha ⟨hx, hxa⟩).le.trans hM2_lt_xm.le
  · by_cases hxb : b < x
    · exact (hb x hxb.le).le.trans hM2_lt_xm.le
    · exact hxm_max ⟨not_lt.1 hxa, not_lt.1 hxb⟩

/-- Boundedness above of `|semiLogDeriv (rationalResponse α β)|` on `(0, ∞)`. -/
theorem bddAbove_abs_semiLogDeriv_rationalResponse {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0) :
    BddAbove ((fun x ↦ |semiLogDeriv (rationalResponse α β) x|) '' Set.Ioi 0) :=
  bddAbove_image_Ioi_of_tendsto_zero
    (continuousOn_semiLogDeriv_rationalResponse_Ioi α β hβ_nonneg hβ_ne).abs
    (by simpa only [abs_zero] using
      (tendsto_semiLogDeriv_rationalResponse_nhdsWithin_zero α β hβ_nonneg hβ_ne hαβ).abs)
    (by simpa only [abs_zero] using
      (tendsto_semiLogDeriv_rationalResponse_atTop α β hβ_nonneg hβ_ne hαβ).abs)

/-- Boundedness above of `semiLogDeriv (rationalResponse α β)` on `(0, ∞)`. -/
theorem bddAbove_semiLogDeriv_rationalResponse {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0) :
    BddAbove (semiLogDeriv (rationalResponse α β) '' Set.Ioi 0) :=
  bddAbove_image_Ioi_of_tendsto_zero
    (continuousOn_semiLogDeriv_rationalResponse_Ioi α β hβ_nonneg hβ_ne)
    (tendsto_semiLogDeriv_rationalResponse_nhdsWithin_zero α β hβ_nonneg hβ_ne hαβ)
    (tendsto_semiLogDeriv_rationalResponse_atTop α β hβ_nonneg hβ_ne hαβ)

/-- Boundedness below of `semiLogDeriv (rationalResponse α β)` on `(0, ∞)`. -/
theorem bddBelow_semiLogDeriv_rationalResponse {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0) :
    BddBelow (semiLogDeriv (rationalResponse α β) '' Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := bddAbove_abs_semiLogDeriv_rationalResponse α β hβ_nonneg hβ_ne hαβ
  exact ⟨-C, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ neg_le_of_abs_le (hC ⟨x, hx, rfl⟩)⟩

/-- Attainment of positive `Real.absSharpness` by a rational input-output response on `(0, ∞)`. -/
theorem exists_abs_semiLogDeriv_eq_absSharpness_of_pos {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    (hpos : 0 < absSharpness (rationalResponse α β)) :
    ∃ x > 0, |semiLogDeriv (rationalResponse α β) x| = absSharpness (rationalResponse α β) :=
  exists_eq_sSup_Ioi_of_pos
    (continuousOn_semiLogDeriv_rationalResponse_Ioi α β hβ_nonneg hβ_ne).abs
    (by simpa only [abs_zero] using
      (tendsto_semiLogDeriv_rationalResponse_nhdsWithin_zero α β hβ_nonneg hβ_ne hαβ).abs)
    (by simpa only [abs_zero] using
      (tendsto_semiLogDeriv_rationalResponse_atTop α β hβ_nonneg hβ_ne hαβ).abs)
    hpos

/-- Attainment of positive `Real.posSharpness` by a rational input-output response on `(0, ∞)`. -/
theorem exists_semiLogDeriv_eq_posSharpness_of_pos {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    (hpos : 0 < posSharpness (rationalResponse α β)) :
    ∃ x > 0, semiLogDeriv (rationalResponse α β) x = posSharpness (rationalResponse α β) :=
  exists_eq_sSup_Ioi_of_pos
    (continuousOn_semiLogDeriv_rationalResponse_Ioi α β hβ_nonneg hβ_ne)
    (tendsto_semiLogDeriv_rationalResponse_nhdsWithin_zero α β hβ_nonneg hβ_ne hαβ)
    (tendsto_semiLogDeriv_rationalResponse_atTop α β hβ_nonneg hβ_ne hαβ)
    hpos

/-- Attainment of negative `Real.negSharpness` by a rational input-output response on `(0, ∞)`. -/
theorem exists_semiLogDeriv_eq_negSharpness_of_neg {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    (hneg : negSharpness (rationalResponse α β) < 0) :
    ∃ x > 0, semiLogDeriv (rationalResponse α β) x = negSharpness (rationalResponse α β) := by
  have hcongr : Set.EqOn (rationalResponse (-α) β) (fun y ↦ -rationalResponse α β y) (Set.Ioi 0) :=
    fun y _ ↦ rationalResponse_neg_left α β y
  have hpos : 0 < posSharpness (rationalResponse (-α) β) := by
    rw [posSharpness_congr_Ioi hcongr, posSharpness_neg]; linarith
  obtain ⟨x, hx, hxeq⟩ := exists_semiLogDeriv_eq_posSharpness_of_pos
    hβ_nonneg hβ_ne (fun i hi ↦ by simp [hαβ i hi]) hpos
  rw [semiLogDeriv_congr_Ioi hcongr hx, semiLogDeriv_neg,
    posSharpness_congr_Ioi hcongr, posSharpness_neg] at hxeq
  exact ⟨x, hx, by linarith⟩

end RationalResponses

/-! ### Hill Functions and Negative Hill Functions -/

section HillFunctions

/-- The Hill function `H_{K,n}(x) = x ^ n / (K ^ n + x ^ n)`. -/
noncomputable def hillFunction (K : ℝ) (n : ℕ) (x : ℝ) : ℝ := x ^ n / (K ^ n + x ^ n)

/-- Definitional expansion of `Real.hillFunction`. -/
theorem hillFunction_def (K : ℝ) (n : ℕ) (x : ℝ) :
    hillFunction K n x = x ^ n / (K ^ n + x ^ n) := rfl

/-- The normalized Hill function `H_n(x) = H_{1,n}(x) = x ^ n / (1 + x ^ n)`. -/
noncomputable def normHillFunction (n : ℕ) (x : ℝ) : ℝ := hillFunction 1 n x

/-- Definitional expansion of `Real.normHillFunction`. -/
theorem normHillFunction_def (n : ℕ) (x : ℝ) :
    normHillFunction n x = hillFunction 1 n x := rfl

/-- Division form `x ^ n / (1 + x ^ n)` of `Real.normHillFunction`. -/
theorem normHillFunction_eq_div (n : ℕ) (x : ℝ) :
    normHillFunction n x = x ^ n / (1 + x ^ n) := by
  simp [normHillFunction_def, hillFunction_def]

/-- The negative Hill function `K ^ n / (K ^ n + x ^ n)`. -/
noncomputable def negHillFunction (K : ℝ) (n : ℕ) (x : ℝ) : ℝ := K ^ n / (K ^ n + x ^ n)

/-- Definitional expansion of `Real.negHillFunction`. -/
theorem negHillFunction_def (K : ℝ) (n : ℕ) (x : ℝ) :
    negHillFunction K n x = K ^ n / (K ^ n + x ^ n) := rfl

@[simp, grind =]
theorem hillFunction_zero_deg (K x : ℝ) : hillFunction K 0 x = 1 / 2 := by
  simp [hillFunction_def]; norm_num

@[simp, grind =]
theorem normHillFunction_zero_deg (x : ℝ) : normHillFunction 0 x = 1 / 2 := by
  simp [normHillFunction_def]

@[simp, grind =]
theorem negHillFunction_zero_deg (K x : ℝ) : negHillFunction K 0 x = 1 / 2 := by
  simp [negHillFunction_def]; norm_num

@[simp, grind =]
theorem hillFunction_zero_right (K : ℝ) {n : ℕ} (hn : n ≠ 0) : hillFunction K n 0 = 0 := by
  simp [hillFunction_def, zero_pow hn]

@[simp, grind =]
theorem normHillFunction_zero {n : ℕ} (hn : n ≠ 0) : normHillFunction n 0 = 0 := by
  simp [normHillFunction_def, hn]

@[simp, grind =]
theorem negHillFunction_zero_right {K : ℝ} (hK : K ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    negHillFunction K n 0 = 1 := by
  simp [negHillFunction_def, zero_pow hn, pow_ne_zero n hK]

@[simp, grind =]
theorem hillFunction_self {K : ℝ} (hK : K ≠ 0) (n : ℕ) : hillFunction K n K = 1 / 2 := by
  have hKn : K ^ n ≠ 0 := pow_ne_zero n hK
  rw [hillFunction_def, ← two_mul]; field_simp

@[simp, grind =]
theorem normHillFunction_one (n : ℕ) : normHillFunction n 1 = 1 / 2 := by
  simp [normHillFunction_def]

@[simp, grind =]
theorem negHillFunction_self {K : ℝ} (hK : K ≠ 0) (n : ℕ) : negHillFunction K n K = 1 / 2 := by
  have hKn : K ^ n ≠ 0 := pow_ne_zero n hK
  rw [negHillFunction_def, ← two_mul]; field_simp

/-- Sum of positive and negative Hill functions equals `1` on `[0, ∞)` when `K > 0`. -/
theorem hillFunction_add_negHillFunction {K : ℝ} (hK : 0 < K) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    hillFunction K n x + negHillFunction K n x = 1 := by
  have hdenom : K ^ n + x ^ n ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos hK n) (pow_nonneg hx n)).ne'
  rw [hillFunction_def, negHillFunction_def, ← add_div, add_comm (x ^ n), div_self hdenom]

/-- Complement identity `negHillFunction K n x = 1 - hillFunction K n x` for `K > 0`, `x ≥ 0`. -/
theorem negHillFunction_eq_one_sub_hillFunction {K : ℝ} (hK : 0 < K) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : negHillFunction K n x = 1 - hillFunction K n x := by
  linarith [hillFunction_add_negHillFunction hK n hx]

/-- Nonnegativity of `Real.hillFunction` for `K ≥ 0` and `x ≥ 0`. -/
theorem hillFunction_nonneg {K : ℝ} (hK : 0 ≤ K) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ hillFunction K n x :=
  div_nonneg (pow_nonneg hx n) (add_nonneg (pow_nonneg hK n) (pow_nonneg hx n))

/-- Upper bound `hillFunction K n x ≤ 1` for `K ≥ 0` and `x ≥ 0`. -/
theorem hillFunction_le_one {K : ℝ} (hK : 0 ≤ K) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    hillFunction K n x ≤ 1 := by
  rw [hillFunction_def]
  by_cases hd : K ^ n + x ^ n = 0
  · simp [hd]
  · rw [div_le_one (lt_of_le_of_ne (add_nonneg (pow_nonneg hK n) (pow_nonneg hx n)) (Ne.symm hd))]
    exact le_add_of_nonneg_left (pow_nonneg hK n)

/-- Rescaling identity `hillFunction K n (K * y) = normHillFunction n y` for `K ≠ 0`. -/
theorem hillFunction_mul_left {K : ℝ} (hK : K ≠ 0) (n : ℕ) (y : ℝ) :
    hillFunction K n (K * y) = normHillFunction n y := by
  rw [hillFunction_def, normHillFunction_eq_div, mul_pow]
  have hKn : K ^ n ≠ 0 := pow_ne_zero n hK; field_simp

private lemma eval_polyOfCoeffs_hillDenom {n : ℕ} (hn : 0 < n) (a b x : ℝ) :
    (polyOfCoeffs fun i : Fin (n + 1) ↦ if i = 0 then a else if i = Fin.last n then b else 0).eval
      x = a + b * x ^ n := by
  have h0_ne : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦
    hn.ne' (by simpa [Fin.val_zero, Fin.val_last] using (congrArg Fin.val h).symm)
  rw [eval_polyOfCoeffs]
  have hsplit : (∑ i : Fin (n + 1),
      (if i = 0 then a else if i = Fin.last n then b else 0) * x ^ (i : ℕ)) =
      (∑ i : Fin (n + 1), (if i = 0 then a * x ^ (i : ℕ) else 0)) +
        ∑ i : Fin (n + 1), (if i = Fin.last n then b * x ^ (i : ℕ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne i 0 with rfl | h0
    · simp [h0_ne]
    · rcases eq_or_ne i (Fin.last n) with rfl | hn' <;> [simp [h0]; simp [h0, hn']]
  rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp

/-- Representation of `hillFunction K n` as a `rationalResponse` with `0 ≤ α i ≤ β i`. -/
theorem hillFunction_eq_rationalResponse {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    ∃ α β : Fin (n + 1) → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≤ β i) ∧ (∃ i, β i ≠ 0) ∧
        ∀ x, hillFunction K n x = rationalResponse α β x := by
  let α : Fin (n + 1) → ℝ := fun i ↦ if i = Fin.last n then 1 else 0
  let β : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then K ^ n else if i = Fin.last n then 1 else 0
  have h0_ne : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦
    hn.ne' (by simpa [Fin.val_zero, Fin.val_last] using (congrArg Fin.val h).symm)
  refine ⟨α, β, fun i ↦ by dsimp [α]; split_ifs <;> linarith, fun i ↦ ?_,
    ⟨0, by simp [β, (pow_pos hK n).ne']⟩, fun x ↦ ?_⟩
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp only [α, β, ↓reduceIte, h0_ne, (pow_pos hK n).le]
    · rcases eq_or_ne i (Fin.last n) with rfl | hin
      · simp only [α, β, ↓reduceIte, hi0, le_rfl]
      · simp only [α, β, hi0, hin, ↓reduceIte, le_rfl]
  · rw [rationalResponse_def, hillFunction_def, eval_polyOfCoeffs_hillDenom hn, eval_polyOfCoeffs]
    simp [α, ite_mul, Finset.sum_ite_eq']

/-- Representation of `negHillFunction K n` as a `rationalResponse` with `0 ≤ α i ≤ β i`. -/
theorem negHillFunction_eq_rationalResponse {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    ∃ α β : Fin (n + 1) → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≤ β i) ∧ (∃ i, β i ≠ 0) ∧
        ∀ x, negHillFunction K n x = rationalResponse α β x := by
  let α : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then K ^ n else 0
  let β : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then K ^ n else if i = Fin.last n then 1 else 0
  refine ⟨α, β, fun i ↦ by dsimp [α]; split_ifs <;> positivity,
    fun i ↦ ?_, ⟨0, by simp [β, (pow_pos hK n).ne']⟩, fun x ↦ ?_⟩
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp only [α, β, ↓reduceIte, le_rfl]
    · rcases eq_or_ne i (Fin.last n) with rfl | hin
      · simp only [α, β, ↓reduceIte, hi0, zero_le_one]
      · simp only [α, β, hi0, hin, ↓reduceIte, le_rfl]
  · rw [rationalResponse_def, negHillFunction_def, eval_polyOfCoeffs_hillDenom hn,
      eval_polyOfCoeffs]
    simp [α, ite_mul, Finset.sum_ite_eq']

/-- Derivative of `hillFunction K n` at any `x` with `K ^ n + x ^ n ≠ 0`. -/
theorem hasDerivAt_hillFunction {K : ℝ} {n : ℕ} {x : ℝ} (hdenom : K ^ n + x ^ n ≠ 0) :
    HasDerivAt (hillFunction K n)
      ((n : ℝ) * K ^ n * x ^ (n - 1) / (K ^ n + x ^ n) ^ 2) x := by
  change HasDerivAt (fun y ↦ y ^ n / (K ^ n + y ^ n)) _ x
  have hpow := hasDerivAt_pow n x
  have hdiv := hpow.fun_div ((hasDerivAt_const x (K ^ n)).fun_add hpow) hdenom
  simp only [zero_add] at hdiv; exact hdiv.congr_deriv (by ring)

/-- Derivative of `normHillFunction n` at any `x` with `1 + x ^ n ≠ 0`. -/
theorem hasDerivAt_normHillFunction {n : ℕ} {x : ℝ} (hdenom : 1 + x ^ n ≠ 0) :
    HasDerivAt (normHillFunction n) ((n : ℝ) * x ^ (n - 1) / (1 + x ^ n) ^ 2) x := by
  change HasDerivAt (fun y ↦ hillFunction 1 n y) _ x
  simpa only [one_pow, mul_one] using
    hasDerivAt_hillFunction (K := 1) (n := n) (x := x) (by simpa using hdenom)

/-- Derivative of `negHillFunction K n` at any `x` with `K ^ n + x ^ n ≠ 0`. -/
theorem hasDerivAt_negHillFunction {K : ℝ} {n : ℕ} {x : ℝ} (hdenom : K ^ n + x ^ n ≠ 0) :
    HasDerivAt (negHillFunction K n)
      (-(n : ℝ) * K ^ n * x ^ (n - 1) / (K ^ n + x ^ n) ^ 2) x := by
  change HasDerivAt (fun y ↦ K ^ n / (K ^ n + y ^ n)) _ x
  have hpow := hasDerivAt_pow n x
  have hdiv := (hasDerivAt_const x (K ^ n)).fun_div ((hasDerivAt_const x (K ^ n)).fun_add hpow)
    hdenom
  simp only [zero_add, zero_mul, zero_sub] at hdiv; exact hdiv.congr_deriv (by ring)

/-- Semi-log derivative of `hillFunction K n` when `K ^ n + x ^ n ≠ 0`. -/
theorem semiLogDeriv_hillFunction {K : ℝ} {n : ℕ} {x : ℝ} (hdenom : K ^ n + x ^ n ≠ 0) :
    semiLogDeriv (hillFunction K n) x = (n : ℝ) * K ^ n * x ^ n / (K ^ n + x ^ n) ^ 2 := by
  rw [semiLogDeriv_def, (hasDerivAt_hillFunction hdenom).deriv]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [mul_div_assoc', pow_succ']; ring

/-- Semi-log derivative of `negHillFunction K n` when `K ^ n + x ^ n ≠ 0`. -/
theorem semiLogDeriv_negHillFunction {K : ℝ} {n : ℕ} {x : ℝ} (hdenom : K ^ n + x ^ n ≠ 0) :
    semiLogDeriv (negHillFunction K n) x = -(n : ℝ) * K ^ n * x ^ n / (K ^ n + x ^ n) ^ 2 := by
  rw [semiLogDeriv_def, (hasDerivAt_negHillFunction hdenom).deriv]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [mul_div_assoc', pow_succ']; ring

/-- Nonnegativity of `semiLogDeriv (hillFunction K n) x` for `K > 0` and `x ≥ 0`. -/
theorem semiLogDeriv_hillFunction_nonneg {K : ℝ} (hK : 0 < K) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ semiLogDeriv (hillFunction K n) x := by
  rw [semiLogDeriv_hillFunction (add_pos_of_pos_of_nonneg (pow_pos hK n) (pow_nonneg hx n)).ne']
  positivity

/-- Value `semiLogDeriv (hillFunction K n) K = n / 4` at `x = K > 0`. -/
theorem semiLogDeriv_hillFunction_self {K : ℝ} (hK : 0 < K) (n : ℕ) :
    semiLogDeriv (hillFunction K n) K = (n : ℝ) / 4 := by
  have hKn : K ^ n ≠ 0 := (pow_pos hK n).ne'
  rw [semiLogDeriv_hillFunction (by positivity)]; field_simp; ring

/-- Value `semiLogDeriv (negHillFunction K n) K = -n / 4` at `x = K > 0`. -/
theorem semiLogDeriv_negHillFunction_self {K : ℝ} (hK : 0 < K) (n : ℕ) :
    semiLogDeriv (negHillFunction K n) K = -(n : ℝ) / 4 := by
  have hKn : K ^ n ≠ 0 := (pow_pos hK n).ne'
  rw [semiLogDeriv_negHillFunction (by positivity)]; field_simp; ring

/-- Upper bound `semiLogDeriv (hillFunction K n) x ≤ n / 4` for `K > 0` and `x ≥ 0`. -/
theorem semiLogDeriv_hillFunction_le {K : ℝ} (hK : 0 < K) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    semiLogDeriv (hillFunction K n) x ≤ (n : ℝ) / 4 := by
  have hdenom : 0 < K ^ n + x ^ n := add_pos_of_pos_of_nonneg (pow_pos hK n) (pow_nonneg hx n)
  rw [semiLogDeriv_hillFunction hdenom.ne', div_le_div_iff₀ (pow_pos hdenom 2) (by norm_num)]
  have hle : 4 * (K ^ n * x ^ n) ≤ (K ^ n + x ^ n) ^ 2 := by linarith [sq_nonneg (K ^ n - x ^ n)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma eq_of_nat_mul_four_pow_eq {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x)
    {n : ℕ} (hn : 0 < n) (heq : (n : ℝ) * K ^ n * x ^ n * 4 = (n : ℝ) * (K ^ n + x ^ n) ^ 2) :
    x = K := by
  have h4 : (K ^ n - x ^ n) ^ 2 = 0 :=
    (mul_eq_zero.1 (by linarith : (n : ℝ) * (K ^ n - x ^ n) ^ 2 = 0)).resolve_left
      (Nat.cast_pos.2 hn).ne'
  exact (pow_left_inj₀ hx hK.le hn.ne').1 (by linarith [sq_eq_zero_iff.1 h4])

/-- Equality `semiLogDeriv (hillFunction K n) x = n / 4` holds on `[0, ∞)` iff `x = K`
(for `K > 0` and `n > 0`). -/
theorem semiLogDeriv_hillFunction_eq_iff {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : 0 ≤ x) : semiLogDeriv (hillFunction K n) x = (n : ℝ) / 4 ↔ x = K := by
  have hdenom : 0 < K ^ n + x ^ n := add_pos_of_pos_of_nonneg (pow_pos hK n) (pow_nonneg hx n)
  rw [semiLogDeriv_hillFunction hdenom.ne', div_eq_div_iff (pow_pos hdenom 2).ne' (by norm_num)]
  exact ⟨eq_of_nat_mul_four_pow_eq hK hx hn, fun h ↦ by subst h; ring⟩

/-- Lower bound `-(n : ℝ) / 4 ≤ semiLogDeriv (negHillFunction K n) x` for `K > 0` and `x ≥ 0`. -/
theorem neg_div_le_semiLogDeriv_negHillFunction {K : ℝ} (hK : 0 < K) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : -(n : ℝ) / 4 ≤ semiLogDeriv (negHillFunction K n) x := by
  have hdenom : 0 < K ^ n + x ^ n := add_pos_of_pos_of_nonneg (pow_pos hK n) (pow_nonneg hx n)
  rw [semiLogDeriv_negHillFunction hdenom.ne', div_le_div_iff₀ (by norm_num) (pow_pos hdenom 2)]
  have hle : 4 * (K ^ n * x ^ n) ≤ (K ^ n + x ^ n) ^ 2 := by linarith [sq_nonneg (K ^ n - x ^ n)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Equality `semiLogDeriv (negHillFunction K n) x = -n / 4` holds on `[0, ∞)` iff `x = K`
(for `K > 0` and `n > 0`). -/
theorem semiLogDeriv_negHillFunction_eq_iff {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : 0 ≤ x) : semiLogDeriv (negHillFunction K n) x = -(n : ℝ) / 4 ↔ x = K := by
  have hdenom : 0 < K ^ n + x ^ n := add_pos_of_pos_of_nonneg (pow_pos hK n) (pow_nonneg hx n)
  rw [semiLogDeriv_negHillFunction hdenom.ne',
    div_eq_div_iff (pow_pos hdenom 2).ne' (by norm_num)]
  exact ⟨fun heq ↦ eq_of_nat_mul_four_pow_eq hK hx hn (by linarith), fun h ↦ by subst h; ring⟩

end HillFunctions

/-! ### Martinez-Corral Position, Steepness, and Hill-Function Evaluations -/

section MartinezCorral

/-- Halfway output level `(inf_{x > 0} r(x) + sup_{x > 0} r(x)) / 2`. -/
noncomputable def halfLevel (r : ℝ → ℝ) : ℝ :=
  (sInf (r '' Set.Ioi 0) + sSup (r '' Set.Ioi 0)) / 2

/-- Definitional expansion of `Real.halfLevel`. -/
theorem halfLevel_def (r : ℝ → ℝ) :
    halfLevel r = (sInf (r '' Set.Ioi 0) + sSup (r '' Set.Ioi 0)) / 2 := rfl

/-- Half-maximal input position `x_{0.5} = inf {x > 0 | r(x) = halfLevel r}`. -/
noncomputable def halfMaxPos (r : ℝ → ℝ) : ℝ := sInf {x : ℝ | 0 < x ∧ r x = halfLevel r}

/-- Definitional expansion of `Real.halfMaxPos`. -/
theorem halfMaxPos_def (r : ℝ → ℝ) :
    halfMaxPos r = sInf {x : ℝ | 0 < x ∧ r x = halfLevel r} := rfl

/-- Normalized response `q(y) = r (halfMaxPos r * y)`. -/
noncomputable def normalizedResponse (r : ℝ → ℝ) (y : ℝ) : ℝ := r (halfMaxPos r * y)

/-- Definitional expansion of `Real.normalizedResponse`. -/
theorem normalizedResponse_def (r : ℝ → ℝ) (y : ℝ) :
    normalizedResponse r y = r (halfMaxPos r * y) := rfl

/-- Martinez-Corral steepness `s(r) = sup_{y ∈ s} |q'(y)|` on a domain `s : Set ℝ`. -/
noncomputable def steepnessOn (s : Set ℝ) (r : ℝ → ℝ) : ℝ :=
  sSup ((fun y ↦ |deriv (normalizedResponse r) y|) '' s)

/-- Definitional expansion of `Real.steepnessOn`. -/
theorem steepnessOn_def (s : Set ℝ) (r : ℝ → ℝ) :
    steepnessOn s r = sSup ((fun y ↦ |deriv (normalizedResponse r) y|) '' s) := rfl

/-- Martinez-Corral first occurring steepness position `p(r) = inf {y ∈ s | |q'(y)| = s(r)}`. -/
noncomputable def steepnessPosOn (s : Set ℝ) (r : ℝ → ℝ) : ℝ :=
  sInf {y ∈ s | |deriv (normalizedResponse r) y| = steepnessOn s r}

/-- Definitional expansion of `Real.steepnessPosOn`. -/
theorem steepnessPosOn_def (s : Set ℝ) (r : ℝ → ℝ) :
    steepnessPosOn s r = sInf {y ∈ s | |deriv (normalizedResponse r) y| = steepnessOn s r} := rfl

private lemma sInf_hillFunction_Ioi {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    sInf (hillFunction K n '' Set.Ioi 0) = 0 := by
  have hne : (hillFunction K n '' Set.Ioi 0).Nonempty := ⟨hillFunction K n 1, 1, zero_lt_one, rfl⟩
  have hbdd : BddBelow (hillFunction K n '' Set.Ioi 0) :=
    ⟨0, fun _ ⟨_, hx, hy⟩ ↦ hy ▸ hillFunction_nonneg hK.le n hx.le⟩
  refine le_antisymm ?_ (le_csInf hne fun _ ⟨_, hx, hy⟩ ↦ hy ▸ hillFunction_nonneg hK.le n hx.le)
  rw [Real.sInf_le_iff hbdd hne]
  intro ε hε
  have hcont : ContinuousAt (hillFunction K n) 0 := by
    rw [show hillFunction K n = fun x ↦ x ^ n / (K ^ n + x ^ n) from funext (hillFunction_def K n)]
    exact (continuousAt_id.pow n).div (continuousAt_const.add (continuousAt_id.pow n))
      (by simp [zero_pow hn.ne', pow_ne_zero n hK.ne'])
  have hlim : Tendsto (hillFunction K n) (𝓝[>] 0) (𝓝 0) := by
    simpa [hillFunction_zero_right K hn.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨a, ha_pos, ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hlim (Iio_mem_nhds hε))
  exact ⟨hillFunction K n (a / 2), ⟨a / 2, half_pos ha_pos, rfl⟩,
    (zero_add ε).symm ▸ ha ⟨half_pos ha_pos, half_lt_self ha_pos⟩⟩

private lemma sSup_hillFunction_Ioi {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    sSup (hillFunction K n '' Set.Ioi 0) = 1 := by
  have hne : (hillFunction K n '' Set.Ioi 0).Nonempty := ⟨hillFunction K n 1, 1, zero_lt_one, rfl⟩
  have hbdd : BddAbove (hillFunction K n '' Set.Ioi 0) :=
    ⟨1, fun _ ⟨_, hx, hy⟩ ↦ hy ▸ hillFunction_le_one hK.le n hx.le⟩
  refine le_antisymm (csSup_le hne fun _ ⟨_, hx, hy⟩ ↦ hy ▸ hillFunction_le_one hK.le n hx.le) ?_
  rw [Real.le_sSup_iff hbdd hne]
  intro ε hε
  have hlim_pow : Tendsto (fun x : ℝ ↦ (K / x) ^ n) atTop (𝓝 0) := by
    simpa [zero_pow hn.ne'] using (tendsto_const_nhds (x := K)).div_atTop tendsto_id |>.pow n
  have hlim : Tendsto (hillFunction K n) atTop (𝓝 1) := by
    have hq : Tendsto (fun x : ℝ ↦ (1 : ℝ) / ((K / x) ^ n + 1)) atTop (𝓝 ((1 : ℝ) / (0 + 1))) :=
      tendsto_const_nhds.div (hlim_pow.add tendsto_const_nhds) (by norm_num)
    rw [zero_add, div_one] at hq
    refine hq.congr' (eventuallyEq_of_mem (Ioi_mem_atTop 0) fun x hx ↦ ?_)
    have hxn : x ^ n ≠ 0 := (pow_pos hx n).ne'
    rw [hillFunction_def, div_pow]; field_simp
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hlim (Ioi_mem_nhds (add_lt_of_neg_right 1 hε)))
  exact ⟨hillFunction K n (max b 1), ⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right b 1), rfl⟩,
    hb (max b 1) (le_max_left b 1)⟩

/-- Halfway output level `halfLevel (hillFunction K n) = 1 / 2` for `K > 0` and `n > 0`. -/
theorem halfLevel_hillFunction {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    halfLevel (hillFunction K n) = 1 / 2 := by
  rw [halfLevel_def, sInf_hillFunction_Ioi hK hn, sSup_hillFunction_Ioi hK hn]; norm_num

/-- Half-maximal input position `halfMaxPos (hillFunction K n) = K` for `K > 0` and `n > 0`. -/
theorem halfMaxPos_hillFunction {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    halfMaxPos (hillFunction K n) = K := by
  rw [halfMaxPos_def, halfLevel_hillFunction hK hn]
  have hset : {x : ℝ | 0 < x ∧ hillFunction K n x = 1 / 2} = {K} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, heq⟩
      have hdenom : 0 < K ^ n + x ^ n := add_pos (pow_pos hK n) (pow_pos hx n)
      rw [hillFunction_def, div_eq_div_iff hdenom.ne' (by norm_num)] at heq
      exact (pow_left_inj₀ hx.le hK.le hn.ne').1 (by linarith)
    · rintro rfl; exact ⟨hK, hillFunction_self hK.ne' n⟩
  rw [hset, csInf_singleton]

/-- Normalized response `normalizedResponse (hillFunction K n) = normHillFunction n`
for `K > 0` and `n > 0`. -/
theorem normalizedResponse_hillFunction {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    normalizedResponse (hillFunction K n) = normHillFunction n := by
  ext y
  rw [normalizedResponse_def, halfMaxPos_hillFunction hK hn, hillFunction_mul_left hK.ne' n y]

/-- Pointwise evaluation of `normalizedResponse (hillFunction K n)` for `K > 0` and `n > 0`. -/
theorem normalizedResponse_hillFunction_apply {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (y : ℝ) : normalizedResponse (hillFunction K n) y = normHillFunction n y := by
  rw [normalizedResponse_hillFunction hK hn]

private lemma abs_deriv_normHillFunction_eq {n : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    |deriv (normHillFunction n) y| = (n : ℝ) * y ^ (n - 1) / (1 + y ^ n) ^ 2 := by
  have hdenom : 0 < 1 + y ^ n := add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hy n)
  rw [(hasDerivAt_normHillFunction hdenom.ne').deriv]
  exact abs_of_nonneg (by positivity)

private lemma normHillDeriv_eq_mul_amgm_sq {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    let w₁ := ((n : ℝ) + 1) / (2 * (n : ℝ))
    let w₂ := ((n : ℝ) - 1) / (2 * (n : ℝ))
    let u := ((n : ℝ) + 1) / ((n : ℝ) - 1) * y ^ n
    let S := ((n - 1 : ℝ) ^ ((n - 1 : ℝ) / n) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / n)) / (4 * n)
    (n : ℝ) * y ^ (n - 1) / (1 + y ^ n) ^ 2 = S * (u ^ w₂ / (w₁ + w₂ * u)) ^ 2 := by
  intro w₁ w₂ u S
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.2 hn; linarith
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have harith : w₁ + w₂ * u = ((n : ℝ) + 1) / (2 * (n : ℝ)) * (1 + y ^ n) := by
    dsimp [w₁, w₂, u]; field_simp
  have hgeom : (u ^ w₂) ^ 2 =
      (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ (((n : ℝ) - 1) / (n : ℝ)) * y ^ (n - 1) := by
    have hw₂2 : w₂ * 2 = ((n : ℝ) - 1) / (n : ℝ) := by dsimp [w₂]; field_simp
    rw [← Real.rpow_natCast (u ^ w₂) 2, ← Real.rpow_mul (by positivity), Nat.cast_two, hw₂2]
    dsimp [u]
    rw [Real.mul_rpow (by positivity) (pow_nonneg hy n), ← Real.rpow_natCast y n,
      ← Real.rpow_mul hy, mul_div_cancel₀ _ hn_pos.ne', ← Nat.cast_pred (by omega : 0 < n),
      Real.rpow_natCast]
  have hdiv_rpow : (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ (((n : ℝ) - 1) / (n : ℝ)) =
      ((n : ℝ) + 1) ^ (((n : ℝ) - 1) / (n : ℝ)) /
        ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
    Real.div_rpow hnp1_pos.le hn1_pos.le _
  have hnp1_pow : ((n : ℝ) + 1) ^ 2 =
      ((n : ℝ) + 1) ^ (((n : ℝ) - 1) / (n : ℝ)) *
        ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / (n : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hnp1_pos]; congr 1; field_simp; ring
  rw [div_pow, harith, hgeom, hdiv_rpow]; dsimp [S]
  have h1 : ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / (n : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hn1_pos _).ne'
  have h2 : ((n : ℝ) + 1) ^ (((n : ℝ) - 1) / (n : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hnp1_pos _).ne'
  have h3 : (1 + y ^ n) ^ 2 ≠ 0 := by positivity
  field_simp; rw [hnp1_pow]; ring

private lemma steepness_bound_and_eq_ge_two {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    (n : ℝ) * y ^ (n - 1) / (1 + y ^ n) ^ 2 ≤
        ((n - 1 : ℝ) ^ ((n - 1 : ℝ) / n) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / n)) / (4 * n) ∧
      ((n : ℝ) * y ^ (n - 1) / (1 + y ^ n) ^ 2 =
          ((n - 1 : ℝ) ^ ((n - 1 : ℝ) / n) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / n)) / (4 * n) ↔
        y = ((n - 1 : ℝ) / (n + 1 : ℝ)) ^ (1 / (n : ℝ))) := by
  let w₁ := ((n : ℝ) + 1) / (2 * (n : ℝ))
  let w₂ := ((n : ℝ) - 1) / (2 * (n : ℝ))
  let u := ((n : ℝ) + 1) / ((n : ℝ) - 1) * y ^ n
  let S := ((n - 1 : ℝ) ^ ((n - 1 : ℝ) / n) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / n)) / (4 * n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.2 hn; linarith
  have hw₁ : 0 < w₁ := by positivity
  have hw₂ : 0 < w₂ := by positivity
  have hw : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp; ring
  have hu_nonneg : 0 ≤ u := by positivity
  have hden_pos : 0 < w₁ + w₂ * u := add_pos_of_pos_of_nonneg hw₁ (mul_nonneg hw₂.le hu_nonneg)
  have hamgm : u ^ w₂ ≤ w₁ + w₂ * u := by
    simpa [Real.one_rpow] using
      Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le zero_le_one hu_nonneg hw
  have hS_pos : 0 < S :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hn1_pos _)
      (Real.rpow_pos_of_pos (by positivity) _)) (by positivity)
  have hratio_sq_le : (u ^ w₂ / (w₁ + w₂ * u)) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_nonneg (Real.rpow_nonneg hu_nonneg _) hden_pos.le)
      ((div_le_one hden_pos).2 hamgm)
  rw [normHillDeriv_eq_mul_amgm_sq hn hy]
  refine ⟨mul_le_of_le_one_right hS_pos.le hratio_sq_le, ?_⟩
  have hne_neg : u ^ w₂ / (w₁ + w₂ * u) ≠ -1 := by
    linarith [div_nonneg (Real.rpow_nonneg hu_nonneg w₂) hden_pos.le]
  rw [mul_eq_left₀ hS_pos.ne', sq_eq_one_iff, or_iff_left hne_neg, div_eq_one_iff_eq hden_pos.ne']
  have heq_iff := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos
    hw₁ hw₂ zero_le_one hu_nonneg hw
  simp only [Real.one_rpow, one_mul, mul_one] at heq_iff
  rw [heq_iff, eq_comm]; dsimp [u]
  rcases hy.eq_or_lt with rfl | hy_pos
  · have hrhs_pos : 0 < ((n - 1 : ℝ) / (n + 1 : ℝ)) ^ (1 / (n : ℝ)) :=
      Real.rpow_pos_of_pos (div_pos hn1_pos (by positivity)) _
    simp only [zero_pow (by omega : n ≠ 0), mul_zero, zero_ne_one, false_iff]
    exact hrhs_pos.ne
  · rw [← eq_div_iff (pow_pos hy_pos n).ne', one_div, ← inv_inj, inv_div, inv_inv, eq_comm]
    exact ⟨fun h ↦ by rw [← h, ← Real.rpow_natCast y n, ← Real.rpow_mul hy,
      mul_one_div_cancel hn_pos.ne', Real.rpow_one],
      fun h ↦ by subst h; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]⟩

private lemma normHill_one_abs_deriv_le {y : ℝ} (hy : 0 ≤ y) :
    |deriv (normHillFunction 1) y| ≤ 1 := by
  rw [abs_deriv_normHillFunction_eq hy]
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one, pow_one]
  exact div_le_one_of_le₀ (by nlinarith) (by positivity)

private lemma steepness_target_one :
    ((↑(1 : ℕ) - 1 : ℝ) ^ ((↑(1 : ℕ) - 1 : ℝ) / ↑(1 : ℕ)) *
      (↑(1 : ℕ) + 1 : ℝ) ^ ((↑(1 : ℕ) + 1 : ℝ) / ↑(1 : ℕ))) / (4 * ↑(1 : ℕ)) = 1 := by
  norm_num

private lemma steepnessOn_hillFunction_ge_two {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 2 ≤ n)
    {s : Set ℝ} (hs : s ⊆ Set.Ici 0)
    (hp : ((n - 1 : ℝ) / (n + 1 : ℝ)) ^ (1 / (n : ℝ)) ∈ s) :
    steepnessOn s (hillFunction K n) =
      ((n - 1 : ℝ) ^ ((n - 1 : ℝ) / n) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / n)) / (4 * n) := by
  rw [steepnessOn_def, normalizedResponse_hillFunction hK (by omega)]
  let S := ((n - 1 : ℝ) ^ ((n - 1 : ℝ) / n) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / n)) / (4 * n)
  have hmem : S ∈ (fun y ↦ |deriv (normHillFunction n) y|) '' s :=
    ⟨_, hp, by
      dsimp only; rw [abs_deriv_normHillFunction_eq (hs hp)]
      exact (steepness_bound_and_eq_ge_two hn (hs hp)).2.2 rfl⟩
  have hle : ∀ y ∈ s, |deriv (normHillFunction n) y| ≤ S := fun y hy ↦ by
    rw [abs_deriv_normHillFunction_eq (hs hy)]
    exact (steepness_bound_and_eq_ge_two hn (hs hy)).1
  exact le_antisymm (csSup_le ⟨S, hmem⟩ fun _ ⟨y, hy, hz⟩ ↦ hz ▸ hle y hy)
    (le_csSup ⟨S, fun _ ⟨y, hy, hz⟩ ↦ hz ▸ hle y hy⟩ hmem)

private lemma steepnessPosOn_hillFunction_ge_two {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 2 ≤ n)
    {s : Set ℝ} (hs : s ⊆ Set.Ici 0)
    (hp : ((n - 1 : ℝ) / (n + 1 : ℝ)) ^ (1 / (n : ℝ)) ∈ s) :
    steepnessPosOn s (hillFunction K n) = ((n - 1 : ℝ) / (n + 1 : ℝ)) ^ (1 / (n : ℝ)) := by
  rw [steepnessPosOn_def, steepnessOn_hillFunction_ge_two hK hn hs hp,
    normalizedResponse_hillFunction hK (by omega)]
  let p := ((n - 1 : ℝ) / (n + 1 : ℝ)) ^ (1 / (n : ℝ))
  have hset : {y ∈ s | |deriv (normHillFunction n) y| =
      ((n - 1 : ℝ) ^ ((n - 1 : ℝ) / n) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / n)) / (4 * n)} = {p} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hy, heq⟩ ↦ ?_, ?_⟩
    · rw [abs_deriv_normHillFunction_eq (hs hy)] at heq
      exact (steepness_bound_and_eq_ge_two hn (hs hy)).2.1 heq
    · rintro rfl
      exact ⟨hp, by
        rw [abs_deriv_normHillFunction_eq (hs hp)]
        exact (steepness_bound_and_eq_ge_two hn (hs hp)).2.2 rfl⟩
  rw [hset, csInf_singleton]

/-- Martinez-Corral steepness of `hillFunction K n` on `[0, ∞)` for `K > 0` and `n > 0`. -/
theorem steepnessOn_Ici_hillFunction {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    steepnessOn (Set.Ici 0) (hillFunction K n) =
      ((n - 1 : ℝ) ^ ((n - 1 : ℝ) / n) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / n)) / (4 * n) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [steepnessOn_def, normalizedResponse_hillFunction hK hn, steepness_target_one]
    have hmem : (1 : ℝ) ∈ (fun y ↦ |deriv (normHillFunction 1) y|) '' Set.Ici 0 :=
      ⟨0, le_rfl, by dsimp only; rw [abs_deriv_normHillFunction_eq le_rfl]; norm_num⟩
    exact le_antisymm
      (csSup_le ⟨1, hmem⟩ fun _ ⟨y, hy, hz⟩ ↦ hz ▸ normHill_one_abs_deriv_le hy)
      (le_csSup ⟨1, fun _ ⟨y, hy, hz⟩ ↦ hz ▸ normHill_one_abs_deriv_le hy⟩ hmem)
  · have hn2 : 2 ≤ n := by omega
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.2 hn2; linarith
    exact steepnessOn_hillFunction_ge_two hK hn2 Subset.rfl
      (Real.rpow_nonneg (div_nonneg hn1_pos.le (by positivity)) _)

/-- Martinez-Corral steepness of `hillFunction K n` on `(0, ∞)` for `K > 0` and `n > 0`. -/
theorem steepnessOn_Ioi_hillFunction {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    steepnessOn (Set.Ioi 0) (hillFunction K n) =
      ((n - 1 : ℝ) ^ ((n - 1 : ℝ) / n) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / n)) / (4 * n) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [steepnessOn_def, normalizedResponse_hillFunction hK hn, steepness_target_one]
    have hne : ((fun y ↦ |deriv (normHillFunction 1) y|) '' Set.Ioi 0).Nonempty :=
      ⟨|deriv (normHillFunction 1) 1|, 1, zero_lt_one, rfl⟩
    have hbdd : BddAbove ((fun y ↦ |deriv (normHillFunction 1) y|) '' Set.Ioi 0) :=
      ⟨1, fun _ ⟨y, hy, hz⟩ ↦ hz ▸ normHill_one_abs_deriv_le hy.le⟩
    refine le_antisymm (csSup_le hne fun _ ⟨y, hy, hz⟩ ↦ hz ▸ normHill_one_abs_deriv_le hy.le) ?_
    rw [Real.le_sSup_iff hbdd hne]
    intro ε hε
    have hlim : Tendsto (fun y : ℝ ↦ (1 : ℝ) / (1 + y) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun y : ℝ ↦ (1 : ℝ) / (1 + y) ^ 2) 0 :=
        continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨a, ha_pos, ha⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 (hlim (Ioi_mem_nhds (add_lt_of_neg_right 1 hε)))
    refine ⟨|deriv (normHillFunction 1) (a / 2)|, ⟨a / 2, half_pos ha_pos, rfl⟩, ?_⟩
    rw [abs_deriv_normHillFunction_eq (half_pos ha_pos).le]
    simpa using ha ⟨half_pos ha_pos, half_lt_self ha_pos⟩
  · have hn2 : 2 ≤ n := by omega
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.2 hn2; linarith
    exact steepnessOn_hillFunction_ge_two hK hn2 (fun _ hy ↦ hy.le)
      (Real.rpow_pos_of_pos (div_pos hn1_pos (by positivity)) _)

/-- Martinez-Corral steepness position of `hillFunction K n` on `[0, ∞)` for `K > 0` and
`n > 0`. -/
theorem steepnessPosOn_Ici_hillFunction {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    steepnessPosOn (Set.Ici 0) (hillFunction K n) =
      ((n - 1 : ℝ) / (n + 1 : ℝ)) ^ (1 / (n : ℝ)) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [steepnessPosOn_def, steepnessOn_Ici_hillFunction hK hn,
      normalizedResponse_hillFunction hK hn, steepness_target_one]
    norm_num only
    have hset : {y ∈ Set.Ici (0 : ℝ) | |deriv (normHillFunction 1) y| = 1} = {0} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_singleton_iff]
      refine ⟨fun ⟨hy, heq⟩ ↦ ?_, ?_⟩
      · rw [abs_deriv_normHillFunction_eq hy] at heq
        simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one, pow_one] at heq
        rw [div_eq_one_iff_eq (by positivity)] at heq; nlinarith [hy]
      · rintro rfl; exact ⟨le_rfl, by rw [abs_deriv_normHillFunction_eq le_rfl]; norm_num⟩
    rw [hset, csInf_singleton]
  · have hn2 : 2 ≤ n := by omega
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.2 hn2; linarith
    exact steepnessPosOn_hillFunction_ge_two hK hn2 Subset.rfl
      (Real.rpow_nonneg (div_nonneg hn1_pos.le (by positivity)) _)

/-- Martinez-Corral steepness position of `hillFunction K n` on `(0, ∞)` for `K > 0` and
`n ≥ 2`. -/
theorem steepnessPosOn_Ioi_hillFunction {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 2 ≤ n) :
    steepnessPosOn (Set.Ioi 0) (hillFunction K n) =
      ((n - 1 : ℝ) / (n + 1 : ℝ)) ^ (1 / (n : ℝ)) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.2 hn; linarith
  exact steepnessPosOn_hillFunction_ge_two hK hn (fun _ hy ↦ hy.le)
    (Real.rpow_pos_of_pos (div_pos hn1_pos (by positivity)) _)

/-- Absolute sharpness `absSharpness (hillFunction K n) = n / 4` for `K > 0`. -/
theorem absSharpness_hillFunction {K : ℝ} (hK : 0 < K) (n : ℕ) :
    absSharpness (hillFunction K n) = (n : ℝ) / 4 := by
  have hle : ∀ x > 0, |semiLogDeriv (hillFunction K n) x| ≤ (n : ℝ) / 4 := fun x hx ↦ by
    rw [abs_of_nonneg (semiLogDeriv_hillFunction_nonneg hK n hx.le)]
    exact semiLogDeriv_hillFunction_le hK n hx.le
  have hbdd : BddAbove ((fun x ↦ |semiLogDeriv (hillFunction K n) x|) '' Set.Ioi 0) :=
    ⟨(n : ℝ) / 4, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hle x hx⟩
  refine le_antisymm (absSharpness_le hle) (le_absSharpness hbdd hK ?_)
  rw [semiLogDeriv_hillFunction_self hK n, abs_of_nonneg (by positivity)]

/-- Absolute sharpness `absSharpness (normHillFunction n) = n / 4`. -/
theorem absSharpness_normHillFunction (n : ℕ) :
    absSharpness (normHillFunction n) = (n : ℝ) / 4 := by
  rw [absSharpness_congr_Ioi fun x _ ↦ normHillFunction_def n x,
    absSharpness_hillFunction zero_lt_one n]

/-- Absolute sharpness `absSharpness (negHillFunction K n) = n / 4` for `K > 0`. -/
theorem absSharpness_negHillFunction {K : ℝ} (hK : 0 < K) (n : ℕ) :
    absSharpness (negHillFunction K n) = (n : ℝ) / 4 := by
  have hsemi : ∀ x > 0, |semiLogDeriv (negHillFunction K n) x| =
      |semiLogDeriv (hillFunction K n) x| := fun x hx ↦ by
    have hdenom : 0 < K ^ n + x ^ n := add_pos (pow_pos hK n) (pow_pos hx n)
    rw [semiLogDeriv_negHillFunction hdenom.ne', semiLogDeriv_hillFunction hdenom.ne',
      show -(n : ℝ) * K ^ n * x ^ n / (K ^ n + x ^ n) ^ 2 =
        -((n : ℝ) * K ^ n * x ^ n / (K ^ n + x ^ n) ^ 2) by ring, abs_neg]
  have himg : (fun x ↦ |semiLogDeriv (negHillFunction K n) x|) '' Set.Ioi 0 =
      (fun x ↦ |semiLogDeriv (hillFunction K n) x|) '' Set.Ioi 0 := by
    ext y; constructor <;> rintro ⟨x, hx, rfl⟩
    · exact ⟨x, hx, (hsemi x hx).symm⟩
    · exact ⟨x, hx, hsemi x hx⟩
  rw [absSharpness_def, himg, ← absSharpness_def, absSharpness_hillFunction hK n]

/-- Asymptotic convergence of the Martinez-Corral steepness position
`steepnessPosOn (Set.Ici 0) (hillFunction K n) → 1` as `n → ∞` for `K > 0`. -/
theorem tendsto_hillSteepnessPos_atTop {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ steepnessPosOn (Set.Ici 0) (hillFunction K n)) atTop (𝓝 1) := by
  have hlim_third : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 3) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ ((1 : ℝ) / 3) ^ t) 0 :=
      Real.continuousAt_const_rpow (by norm_num)
    simpa only [Function.comp_def, Real.rpow_zero] using
      hcont.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_third tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [steepnessPosOn_Ici_hillFunction hK (by omega)]
    refine Real.rpow_le_rpow (by norm_num) ?_ (by positivity)
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.2 hn
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [steepnessPosOn_Ici_hillFunction hK (by omega)]
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.2 hn
    refine Real.rpow_le_one (div_nonneg (by linarith) (by positivity)) ?_ (by positivity)
    rw [div_le_one (by positivity)]; linarith

/-- Exact identity `p(H_{K,n}) * s(H_{K,n}) - n / 4 = (n ^ 2 - 1) / (4 * n) - n / 4` for the
Martinez-Corral steepness position and steepness of `hillFunction K n` on `[0, ∞)` (`K > 0`,
`n > 0`). -/
theorem hillSteepnessPos_mul_hillSteepness_sub {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    steepnessPosOn (Set.Ici 0) (hillFunction K n) *
      steepnessOn (Set.Ici 0) (hillFunction K n) - (n : ℝ) / 4 =
      ((n : ℝ) ^ 2 - 1) / (4 * (n : ℝ)) - (n : ℝ) / 4 := by
  rw [steepnessPosOn_Ici_hillFunction hK hn, steepnessOn_Ici_hillFunction hK hn]
  rcases eq_or_ne n 1 with rfl | hn1
  · norm_num
  · have hn2 : 2 ≤ n := by omega
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.2 hn2; linarith
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.div_rpow hn1_pos.le hnp1_pos.le]
    have hm : ((n : ℝ) - 1) ^ (1 / (n : ℝ)) * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / (n : ℝ)) =
        (n : ℝ) - 1 := by
      rw [← Real.rpow_add hn1_pos, show 1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) = 1 by
        field_simp; ring, Real.rpow_one]
    have hp : ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / (n : ℝ)) / ((n : ℝ) + 1) ^ (1 / (n : ℝ)) =
        (n : ℝ) + 1 := by
      rw [← Real.rpow_sub hnp1_pos, show ((n : ℝ) + 1) / (n : ℝ) - 1 / (n : ℝ) = 1 by
        field_simp; ring, Real.rpow_one]
    calc
      (((n : ℝ) - 1) ^ (1 / (n : ℝ)) / ((n : ℝ) + 1) ^ (1 / (n : ℝ))) *
          ((((n : ℝ) - 1) ^ (((n : ℝ) - 1) / (n : ℝ)) *
            ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / (n : ℝ))) / (4 * (n : ℝ))) - (n : ℝ) / 4
        = ((((n : ℝ) - 1) ^ (1 / (n : ℝ)) * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / (n : ℝ))) *
            (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / (n : ℝ)) /
              ((n : ℝ) + 1) ^ (1 / (n : ℝ)))) / (4 * (n : ℝ)) - (n : ℝ) / 4 := by ring
      _ = ((n : ℝ) - 1) * ((n : ℝ) + 1) / (4 * (n : ℝ)) - (n : ℝ) / 4 := by rw [hm, hp]
      _ = ((n : ℝ) ^ 2 - 1) / (4 * (n : ℝ)) - (n : ℝ) / 4 := by ring

/-- Asymptotic convergence `p(H_{K,n}) * s(H_{K,n}) - n / 4 → 0` as `n → ∞` for the
Martinez-Corral steepness position and steepness of `hillFunction K n` on `[0, ∞)`
(`K > 0`). -/
theorem tendsto_hillSteepnessPos_mul_hillSteepness_sub {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦
      steepnessPosOn (Set.Ici 0) (hillFunction K n) *
        steepnessOn (Set.Ici 0) (hillFunction K n) - (n : ℝ) / 4) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ -(1 : ℝ) / (4 * (n : ℝ))) atTop (𝓝 0) := by
    simpa [neg_div, div_eq_mul_inv, mul_comm] using
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul (-1 / 4 : ℝ))
  refine hlim.congr' (eventuallyEq_of_mem (eventually_ge_atTop 1) fun n hn ↦ ?_)
  rw [hillSteepnessPos_mul_hillSteepness_sub hK hn]
  have hnr : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  field_simp; ring

end MartinezCorral

end Papers.arxiv_2606_11426
