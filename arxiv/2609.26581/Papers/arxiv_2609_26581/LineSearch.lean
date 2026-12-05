module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   TaeHo Yoon, Sayantan Choudhury, Ezra Greenberg, Nicolas Loizou, "Polyak-Type Extragradient
   Methods for Monotone Root-Finding Problems", arXiv:2609.26581,
   https://arxiv.org/abs/2609.26581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_26581.PolyakEG

/-!
# Parameter-Free Backtracking Line Search (`PolyakEG-LS`)

Formalization of Algorithm 2 (`PolyakEG-LS`), its single-parameter ($\lambda_{-1}^1 = 0$)
backtracking specialization, finite termination and critical-condition guarantees, uniform
operator-call bounds for $(L_0, L_1)$-Lipschitz and $L$-Lipschitz operators, and
$O(\log(1 / \varepsilon))$ call-complexity and convergence bounds for $(L, \nu)$-Hölder operators.

## Main declarations

- **Algorithm 2 (`PolyakEG-LS`) & single-parameter variant**: `polyakEGLSGammaVal`,
  `polyakEGLSBacktrackStep`, `polyakEGLSBacktrackIter`, `PolyakEGLSTerminatesAt`,
  `polyakEGLSFindCalls`, `polyakEGLSTraj`, `polyakEGLSIter`, `polyakEGLSCalls`,
  `polyakEGLSLambda0`, `polyakEGLSLambda1`, `polyakEGLSToggle`, `polyakEGLSGamma`,
  `polyakEGLSTotalCalls`, `PolyakEGLSHolderTerminatesAt`, `polyakEGLSHolderFindCalls`,
  `polyakEGLSHolderTraj`, `polyakEGLSHolderIter`, `polyakEGLSHolderCalls`,
  `polyakEGLSHolderLambda0`, `polyakEGLSHolderGamma`, `polyakEGLSHolderTotalCalls`.
- **Termination & critical condition**: `polyakEGLSBacktrackStep_false_bounds`,
  `polyakEGLSBacktrackStep_true_bounds`, `polyakEGLS_terminatesAt_of_isL0L1Lipschitz`,
  `polyakEGLS_terminatesAt_of_lipschitzWith`, `polyakEGLS_terminatesAt_of_holderWith`,
  `polyakEGLSHolder_terminatesAt_of_holderWith`, `polyakEGLS_satisfiesCriticalCond_of_*`,
  `polyakEGLSHolder_satisfiesCriticalCond_of_holderWith`.
- **$(L_0, L_1)$-Lipschitz & $L$-Lipschitz bounds**: `polyakEGLSCallExp`, `polyakEGLSCallBound`,
  `polyakEGLSCallExp_cast_eq_max_zero_ceil`, `polyakEGLSCallBound_zero_right`,
  `polyakEGLS_totalCalls_le_of_isL0L1Lipschitz`, `polyakEGLS_lambda0_le_of_isL0L1Lipschitz`,
  `polyakEGLS_lambda1_le_of_isL0L1Lipschitz`, `polyakEGLS_totalCalls_le_of_lipschitzWith`,
  `polyakEGLS_lambda0_le_of_lipschitzWith`, `polyakEGLS_gamma_ge_of_lipschitzWith`,
  `polyakEGLS_l0l1_monotone_rate`, `polyakEGLS_lipschitz_monotone_rate`,
  `polyakEGLS_lipschitz_strongMonotone_rate`.
- **$(L, \nu)$-Hölder bounds**: `polyakEGLSHolder_lambda0_le`, `polyakEGLSHolder_gamma_ge`,
  `polyakEGLSHolder_totalCalls_le`, `polyakEGLSHolder_totalCalls_le_linear_log`,
  `polyakEGLSHolder_monotone_rate_sharp`, `polyakEGLSHolder_monotone_rate`,
  `polyakEGLS_holder_lambda0_le`, `polyakEGLS_holder_gamma_ge`,
  `polyakEGLS_holder_totalCalls_le`, `polyakEGLS_holder_monotone_rate`.

## Source correspondence

Anchored to `arxiv_final.tex` (`arXiv:2609.26581`):
- Section 3.1.1: Algorithm 2 & $\lambda_{-1}^1 = 0$
  backtracking definitions and trajectory accessors.
- Section 3.1.2 (`\label{prop:gamma-critical-condition-sufficient}`, 4th bullet): finite
  termination and critical-condition theorems under $(L_0, L_1)$-Lipschitz, $L$-Lipschitz, and
  $(L, \nu)$-Hölder regularity.
- Section 3.2.2 (`\label{theorem:L0L1-linesearch-deterministic}`(a)–(b)): uniform call/parameter
  bounds, Hölder step-size
  and $O(\log(1 / \varepsilon))$ call bounds, and combined convergence rates.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2609_26581

/-! ### 1. Algorithm 2 (`PolyakEG-LS`) and Single-Parameter Backtracking -/

section AlgorithmDefs

/-- Line-search step-size $\gamma = \nu_A / (\lambda^0 + \lambda^1 g)$ for `g = ‖F x‖`. -/
noncomputable def polyakEGLSGammaVal (νA lam0 lam1 g : ℝ) : ℝ := νA / (lam0 + lam1 * g)

theorem polyakEGLSGammaVal_def (νA lam0 lam1 g : ℝ) :
    polyakEGLSGammaVal νA lam0 lam1 g = νA / (lam0 + lam1 * g) := rfl

@[simp, grind =] theorem polyakEGLSGammaVal_apply (νA lam0 lam1 g : ℝ) :
    polyakEGLSGammaVal νA lam0 lam1 g = νA / (lam0 + lam1 * g) := rfl

/-- Positivity of `polyakEGLSGammaVal` when `0 < νA`, `0 < lam0`, `0 ≤ lam1`, `0 ≤ g`. -/
theorem polyakEGLSGammaVal_pos {νA lam0 lam1 g : ℝ} (hνA : 0 < νA) (hlam0 : 0 < lam0)
    (hlam1 : 0 ≤ lam1) (hg : 0 ≤ g) : 0 < polyakEGLSGammaVal νA lam0 lam1 g := by
  rw [polyakEGLSGammaVal_apply]; positivity

/-- Single while-loop rejection update of `PolyakEG-LS` on `(lam0, lam1, toggle)`. -/
noncomputable def polyakEGLSBacktrackStep (β g : ℝ) (st : ℝ × ℝ × Bool) : ℝ × ℝ × Bool :=
  if !st.2.2 then (st.1 * (β - st.1 / (st.1 + st.2.1 * g)), st.2.1, true)
  else (st.1, st.2.1 * (β - st.2.1 * g / (st.1 + st.2.1 * g)), false)

theorem polyakEGLSBacktrackStep_def (β g : ℝ) (st : ℝ × ℝ × Bool) :
    polyakEGLSBacktrackStep β g st =
      if !st.2.2 then (st.1 * (β - st.1 / (st.1 + st.2.1 * g)), st.2.1, true)
      else (st.1, st.2.1 * (β - st.2.1 * g / (st.1 + st.2.1 * g)), false) := rfl

@[simp, grind =] theorem polyakEGLSBacktrackStep_false (β g lam0 lam1 : ℝ) :
    polyakEGLSBacktrackStep β g (lam0, lam1, false) =
      (lam0 * (β - lam0 / (lam0 + lam1 * g)), lam1, true) := rfl

@[simp, grind =] theorem polyakEGLSBacktrackStep_true (β g lam0 lam1 : ℝ) :
    polyakEGLSBacktrackStep β g (lam0, lam1, true) =
      (lam0, lam1 * (β - lam1 * g / (lam0 + lam1 * g)), false) := rfl

/-- `m`-fold iteration of `polyakEGLSBacktrackStep β g`. -/
noncomputable def polyakEGLSBacktrackIter (β g : ℝ) (st : ℝ × ℝ × Bool) : ℕ → ℝ × ℝ × Bool
  | 0 => st
  | m + 1 => polyakEGLSBacktrackStep β g (polyakEGLSBacktrackIter β g st m)

@[simp, grind =] theorem polyakEGLSBacktrackIter_zero (β g : ℝ) (st : ℝ × ℝ × Bool) :
    polyakEGLSBacktrackIter β g st 0 = st := rfl

@[simp, grind =] theorem polyakEGLSBacktrackIter_succ (β g : ℝ) (st : ℝ × ℝ × Bool) (m : ℕ) :
    polyakEGLSBacktrackIter β g st (m + 1) =
      polyakEGLSBacktrackStep β g (polyakEGLSBacktrackIter β g st m) := rfl

/-- Growth bounds for `toggle = false`: `(β - 1) * lam0 ≤ lam0' ≤ β * lam0`. -/
theorem polyakEGLSBacktrackStep_false_bounds {β g lam0 lam1 : ℝ} (hlam0 : 0 < lam0)
    (hlam1 : 0 ≤ lam1) (hg : 0 ≤ g) :
    (β - 1) * lam0 ≤ (polyakEGLSBacktrackStep β g (lam0, lam1, false)).1 ∧
      (polyakEGLSBacktrackStep β g (lam0, lam1, false)).1 ≤ β * lam0 := by
  have hd : 0 < lam0 + lam1 * g := by positivity
  have h0 : 0 ≤ lam0 / (lam0 + lam1 * g) := div_nonneg hlam0.le hd.le
  have h1 : lam0 / (lam0 + lam1 * g) ≤ 1 := (div_le_one hd).mpr (by nlinarith)
  rw [polyakEGLSBacktrackStep_false]; exact ⟨by nlinarith, by nlinarith⟩

/-- Growth bounds for `toggle = true`: `(β - 1) * lam1 ≤ lam1' ≤ β * lam1`. -/
theorem polyakEGLSBacktrackStep_true_bounds {β g lam0 lam1 : ℝ} (hlam0 : 0 < lam0)
    (hlam1 : 0 ≤ lam1) (hg : 0 ≤ g) :
    (β - 1) * lam1 ≤ (polyakEGLSBacktrackStep β g (lam0, lam1, true)).2.1 ∧
      (polyakEGLSBacktrackStep β g (lam0, lam1, true)).2.1 ≤ β * lam1 := by
  have hd : 0 < lam0 + lam1 * g := by positivity
  have h0 : 0 ≤ lam1 * g / (lam0 + lam1 * g) := div_nonneg (mul_nonneg hlam1 hg) hd.le
  have h1 : lam1 * g / (lam0 + lam1 * g) ≤ 1 := (div_le_one hd).mpr (by linarith)
  rw [polyakEGLSBacktrackStep_true]; exact ⟨by nlinarith, by nlinarith⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (F : E → E) (β A νA lam0 lam1 : ℝ) (x₀ : E)

/-- Termination predicate for the `PolyakEG-LS` while loop at `x` from `(lam0, lam1, toggle)`. -/
def PolyakEGLSTerminatesAt (x : E) (st : ℝ × ℝ × Bool) : Prop :=
  ∃ m : ℕ, SatisfiesCriticalCond F A
    (polyakEGLSGammaVal νA (polyakEGLSBacktrackIter β ‖F x‖ st m).1
      (polyakEGLSBacktrackIter β ‖F x‖ st m).2.1 ‖F x‖) x

theorem polyakEGLSTerminatesAt_def (x : E) (st : ℝ × ℝ × Bool) :
    PolyakEGLSTerminatesAt F β A νA x st = (∃ m : ℕ, SatisfiesCriticalCond F A
      (polyakEGLSGammaVal νA (polyakEGLSBacktrackIter β ‖F x‖ st m).1
        (polyakEGLSBacktrackIter β ‖F x‖ st m).2.1 ‖F x‖) x) := rfl

@[simp, grind =] theorem polyakEGLSTerminatesAt_iff {F : E → E} {β A νA : ℝ} {x : E}
    {st : ℝ × ℝ × Bool} :
    PolyakEGLSTerminatesAt F β A νA x st ↔ ∃ m : ℕ, SatisfiesCriticalCond F A
      (polyakEGLSGammaVal νA (polyakEGLSBacktrackIter β ‖F x‖ st m).1
        (polyakEGLSBacktrackIter β ‖F x‖ st m).2.1 ‖F x‖) x := Iff.rfl

/-- Number of `PolyakEG-LS` while-loop rejections at `x` via `Nat.find` (fallback `0`). -/
noncomputable def polyakEGLSFindCalls (x : E) (st : ℝ × ℝ × Bool) : ℕ :=
  have := Classical.propDecidable (PolyakEGLSTerminatesAt F β A νA x st)
  if h : PolyakEGLSTerminatesAt F β A νA x st then @Nat.find _ (Classical.decPred _) h else 0

/-- Under `PolyakEGLSTerminatesAt`, `polyakEGLSFindCalls` satisfies `SatisfiesCriticalCond`. -/
theorem polyakEGLSFindCalls_spec {F : E → E} {β A νA : ℝ} {x : E} {st : ℝ × ℝ × Bool}
    (h : PolyakEGLSTerminatesAt F β A νA x st) :
    SatisfiesCriticalCond F A (polyakEGLSGammaVal νA
      (polyakEGLSBacktrackIter β ‖F x‖ st (polyakEGLSFindCalls F β A νA x st)).1
      (polyakEGLSBacktrackIter β ‖F x‖ st (polyakEGLSFindCalls F β A νA x st)).2.1 ‖F x‖) x := by
  dsimp only [polyakEGLSFindCalls]; split_ifs; exact @Nat.find_spec _ (Classical.decPred _) h

/-- Minimality of `polyakEGLSFindCalls`: earlier trials fail `SatisfiesCriticalCond`. -/
theorem polyakEGLSFindCalls_min {F : E → E} {β A νA : ℝ} {x : E} {st : ℝ × ℝ × Bool} {j : ℕ}
    (hj : j < polyakEGLSFindCalls F β A νA x st) :
    ¬ SatisfiesCriticalCond F A (polyakEGLSGammaVal νA
      (polyakEGLSBacktrackIter β ‖F x‖ st j).1
      (polyakEGLSBacktrackIter β ‖F x‖ st j).2.1 ‖F x‖) x := by
  dsimp only [polyakEGLSFindCalls] at hj; split_ifs at hj with h'
  · exact @Nat.find_min _ (Classical.decPred _) h' j hj
  · exact absurd hj (Nat.not_lt_zero j)

/-- Upper bound on `polyakEGLSFindCalls` from any trial count `m` satisfying the critical cond. -/
theorem polyakEGLSFindCalls_le {F : E → E} {β A νA : ℝ} {x : E} {st : ℝ × ℝ × Bool} {m : ℕ}
    (hm : SatisfiesCriticalCond F A (polyakEGLSGammaVal νA
      (polyakEGLSBacktrackIter β ‖F x‖ st m).1
      (polyakEGLSBacktrackIter β ‖F x‖ st m).2.1 ‖F x‖) x) :
    polyakEGLSFindCalls F β A νA x st ≤ m := by
  have h : PolyakEGLSTerminatesAt F β A νA x st := ⟨m, hm⟩
  dsimp only [polyakEGLSFindCalls]; split_ifs; exact @Nat.find_min' _ (Classical.decPred _) h m hm

/-- Pre-iteration trajectory `(x_k, λ_{k-1}^0, λ_{k-1}^1, toggle_{k-1}, callsBefore_k)` of
`PolyakEG-LS`. -/
noncomputable def polyakEGLSTraj : ℕ → E × ℝ × ℝ × Bool × ℕ
  | 0 => (x₀, lam0, lam1, false, 0)
  | k + 1 =>
      let (x, l0, l1, tog, tot) := polyakEGLSTraj k
      let c := have := Classical.propDecidable (F x = 0)
        if F x = 0 then 0 else polyakEGLSFindCalls F β A νA x (l0, l1, tog)
      let (l0', l1', tog') := polyakEGLSBacktrackIter β ‖F x‖ (l0, l1, tog) c
      let x' := have := Classical.propDecidable (F x = 0)
        if F x = 0 then x else polyakEGStep F (polyakEGLSGammaVal νA l0' l1' ‖F x‖) x
      (x', l0', l1', tog', tot + c)

/-- Iterate $x_k$ of `PolyakEG-LS`. -/
noncomputable def polyakEGLSIter (k : ℕ) : E :=
  (polyakEGLSTraj F β A νA lam0 lam1 x₀ k).1

/-- Number of while-loop calls at iteration `k` of `PolyakEG-LS`. -/
noncomputable def polyakEGLSCalls (k : ℕ) : ℕ :=
  let (x, l0, l1, tog, _) := polyakEGLSTraj F β A νA lam0 lam1 x₀ k
  have := Classical.propDecidable (F x = 0)
  if F x = 0 then 0 else polyakEGLSFindCalls F β A νA x (l0, l1, tog)

/-- Accepted parameter $\lambda_k^0$ at iteration `k` of `PolyakEG-LS`. -/
noncomputable def polyakEGLSLambda0 (k : ℕ) : ℝ :=
  (polyakEGLSTraj F β A νA lam0 lam1 x₀ (k + 1)).2.1

/-- Accepted parameter $\lambda_k^1$ at iteration `k` of `PolyakEG-LS`. -/
noncomputable def polyakEGLSLambda1 (k : ℕ) : ℝ :=
  (polyakEGLSTraj F β A νA lam0 lam1 x₀ (k + 1)).2.2.1

/-- Toggle state after iteration `k` of `PolyakEG-LS`. -/
noncomputable def polyakEGLSToggle (k : ℕ) : Bool :=
  (polyakEGLSTraj F β A νA lam0 lam1 x₀ (k + 1)).2.2.2.1

/-- Accepted step-size $\gamma_k = \nu_A / (\lambda_k^0 + \lambda_k^1 \|F(x_k)\|)$. -/
noncomputable def polyakEGLSGamma (k : ℕ) : ℝ :=
  polyakEGLSGammaVal νA (polyakEGLSLambda0 F β A νA lam0 lam1 x₀ k)
    (polyakEGLSLambda1 F β A νA lam0 lam1 x₀ k) ‖F (polyakEGLSIter F β A νA lam0 lam1 x₀ k)‖

/-- Cumulative while-loop calls through iteration `k` (inclusive) of `PolyakEG-LS`. -/
noncomputable def polyakEGLSTotalCalls (k : ℕ) : ℕ :=
  (polyakEGLSTraj F β A νA lam0 lam1 x₀ (k + 1)).2.2.2.2

@[simp, grind =] theorem polyakEGLSIter_zero :
    polyakEGLSIter F β A νA lam0 lam1 x₀ 0 = x₀ := rfl

theorem polyakEGLSGamma_eq (k : ℕ) :
    polyakEGLSGamma F β A νA lam0 lam1 x₀ k =
      polyakEGLSGammaVal νA (polyakEGLSLambda0 F β A νA lam0 lam1 x₀ k)
        (polyakEGLSLambda1 F β A νA lam0 lam1 x₀ k)
        ‖F (polyakEGLSIter F β A νA lam0 lam1 x₀ k)‖ := rfl

/-- Zero-residual early return makes zero while-loop calls in `PolyakEG-LS`. -/
theorem polyakEGLSCalls_of_eq_zero {F : E → E} {β A νA lam0 lam1 : ℝ} {x₀ : E} {k : ℕ}
    (h0 : F (polyakEGLSIter F β A νA lam0 lam1 x₀ k) = 0) :
    polyakEGLSCalls F β A νA lam0 lam1 x₀ k = 0 := by
  dsimp only [polyakEGLSCalls, polyakEGLSIter] at h0 ⊢; simp [h0]

@[simp, grind =] theorem polyakEGLSIter_succ (k : ℕ) :
    polyakEGLSIter F β A νA lam0 lam1 x₀ (k + 1) =
      polyakEGStep F (polyakEGLSGamma F β A νA lam0 lam1 x₀ k)
        (polyakEGLSIter F β A νA lam0 lam1 x₀ k) := by
  dsimp only [polyakEGLSIter, polyakEGLSGamma, polyakEGLSLambda0, polyakEGLSLambda1, polyakEGLSTraj]
  split_ifs with h0
  · simp [polyakEGStep_apply, extrapPoint_apply, h0]
  · rfl

/-- Zero-residual stationarity `x_{k+1} = x_k` of `PolyakEG-LS`. -/
theorem polyakEGLSIter_succ_of_eq_zero {F : E → E} {β A νA lam0 lam1 : ℝ} {x₀ : E} {k : ℕ}
    (h0 : F (polyakEGLSIter F β A νA lam0 lam1 x₀ k) = 0) :
    polyakEGLSIter F β A νA lam0 lam1 x₀ (k + 1) = polyakEGLSIter F β A νA lam0 lam1 x₀ k := by
  simp [polyakEGLSIter_succ, polyakEGStep_apply, extrapPoint_apply, h0]

/-- Identification of `polyakEGLSIter` with `polyakEGIter` along `polyakEGLSGamma`. -/
theorem polyakEGLSIter_eq_polyakEGIter (k : ℕ) :
    polyakEGLSIter F β A νA lam0 lam1 x₀ k =
      polyakEGIter F (polyakEGLSGamma F β A νA lam0 lam1 x₀) x₀ k := by
  induction k with | zero => rfl | succ k ih => rw [polyakEGLSIter_succ, polyakEGIter_succ, ih]

@[simp, grind =] theorem polyakEGLSTotalCalls_zero :
    polyakEGLSTotalCalls F β A νA lam0 lam1 x₀ 0 = polyakEGLSCalls F β A νA lam0 lam1 x₀ 0 :=
  Nat.zero_add _

@[simp, grind =] theorem polyakEGLSTotalCalls_succ (k : ℕ) :
    polyakEGLSTotalCalls F β A νA lam0 lam1 x₀ (k + 1) =
      polyakEGLSTotalCalls F β A νA lam0 lam1 x₀ k +
        polyakEGLSCalls F β A νA lam0 lam1 x₀ (k + 1) := rfl

/-- Exact sum formula for `polyakEGLSTotalCalls`. -/
theorem polyakEGLSTotalCalls_eq_sum (k : ℕ) :
    polyakEGLSTotalCalls F β A νA lam0 lam1 x₀ k =
      ∑ j ∈ Finset.range (k + 1), polyakEGLSCalls F β A νA lam0 lam1 x₀ j := by
  induction k with
  | zero => simp
  | succ k ih => rw [polyakEGLSTotalCalls_succ, ih, ← sum_range_succ]

/-! #### Single-Parameter ($\lambda_{-1}^1 = 0$, `toggle = 1` Ignored) Backtracking Variant -/

/-- Termination predicate for single-parameter ($\lambda_{-1}^1 = 0$, `toggle = 1` skipped)
backtracking, multiplying $\lambda^0$ by $\beta - 1$ at each rejection. -/
def PolyakEGLSHolderTerminatesAt (x : E) (l0 : ℝ) : Prop :=
  ∃ m : ℕ, SatisfiesCriticalCond F A (νA / ((β - 1) ^ m * l0)) x

theorem polyakEGLSHolderTerminatesAt_def (x : E) (l0 : ℝ) :
    PolyakEGLSHolderTerminatesAt F β A νA x l0 =
      (∃ m : ℕ, SatisfiesCriticalCond F A (νA / ((β - 1) ^ m * l0)) x) := rfl

@[simp, grind =] theorem polyakEGLSHolderTerminatesAt_iff {F : E → E} {β A νA : ℝ} {x : E}
    {l0 : ℝ} : PolyakEGLSHolderTerminatesAt F β A νA x l0 ↔
      ∃ m : ℕ, SatisfiesCriticalCond F A (νA / ((β - 1) ^ m * l0)) x := Iff.rfl

/-- Rejection count in the single-parameter ($\lambda_{-1}^1 = 0$) backtracking loop. -/
noncomputable def polyakEGLSHolderFindCalls (x : E) (l0 : ℝ) : ℕ :=
  have := Classical.propDecidable (PolyakEGLSHolderTerminatesAt F β A νA x l0)
  if h : PolyakEGLSHolderTerminatesAt F β A νA x l0 then
    @Nat.find _ (Classical.decPred _) h else 0

/-- Specification of `polyakEGLSHolderFindCalls`. -/
theorem polyakEGLSHolderFindCalls_spec {F : E → E} {β A νA : ℝ} {x : E} {l0 : ℝ}
    (h : PolyakEGLSHolderTerminatesAt F β A νA x l0) :
    SatisfiesCriticalCond F A
      (νA / ((β - 1) ^ polyakEGLSHolderFindCalls F β A νA x l0 * l0)) x := by
  dsimp only [polyakEGLSHolderFindCalls]; split_ifs; exact @Nat.find_spec _ (Classical.decPred _) h

/-- Minimality of `polyakEGLSHolderFindCalls`. -/
theorem polyakEGLSHolderFindCalls_min {F : E → E} {β A νA : ℝ} {x : E} {l0 : ℝ} {j : ℕ}
    (hj : j < polyakEGLSHolderFindCalls F β A νA x l0) :
    ¬ SatisfiesCriticalCond F A (νA / ((β - 1) ^ j * l0)) x := by
  dsimp only [polyakEGLSHolderFindCalls] at hj; split_ifs at hj with h'
  · exact @Nat.find_min _ (Classical.decPred _) h' j hj
  · exact absurd hj (Nat.not_lt_zero j)

/-- Pre-iteration trajectory `(x_k, λ_{k-1}^0, callsBefore_k)` of the single-parameter variant. -/
noncomputable def polyakEGLSHolderTraj : ℕ → E × ℝ × ℕ
  | 0 => (x₀, lam0, 0)
  | k + 1 =>
      let (x, l0, tot) := polyakEGLSHolderTraj k
      let c := have := Classical.propDecidable (F x = 0)
        if F x = 0 then 0 else polyakEGLSHolderFindCalls F β A νA x l0
      let l0' := (β - 1) ^ c * l0
      let x' := have := Classical.propDecidable (F x = 0)
        if F x = 0 then x else polyakEGStep F (νA / l0') x
      (x', l0', tot + c)

/-- Iterate $x_k$ of the single-parameter ($\lambda_{-1}^1 = 0$) `PolyakEG-LS` variant. -/
noncomputable def polyakEGLSHolderIter (k : ℕ) : E :=
  (polyakEGLSHolderTraj F β A νA lam0 x₀ k).1

/-- While-loop calls at iteration `k` of the single-parameter variant. -/
noncomputable def polyakEGLSHolderCalls (k : ℕ) : ℕ :=
  let (x, l0, _) := polyakEGLSHolderTraj F β A νA lam0 x₀ k
  have := Classical.propDecidable (F x = 0)
  if F x = 0 then 0 else polyakEGLSHolderFindCalls F β A νA x l0

/-- Accepted $\lambda_k^0$ at iteration `k` of the single-parameter variant. -/
noncomputable def polyakEGLSHolderLambda0 (k : ℕ) : ℝ :=
  (polyakEGLSHolderTraj F β A νA lam0 x₀ (k + 1)).2.1

/-- Accepted step-size $\gamma_k = \nu_A / \lambda_k^0$ of the single-parameter variant. -/
noncomputable def polyakEGLSHolderGamma (k : ℕ) : ℝ :=
  νA / polyakEGLSHolderLambda0 F β A νA lam0 x₀ k

/-- Cumulative while-loop calls through iteration `k` of the single-parameter variant. -/
noncomputable def polyakEGLSHolderTotalCalls (k : ℕ) : ℕ :=
  (polyakEGLSHolderTraj F β A νA lam0 x₀ (k + 1)).2.2

@[simp, grind =] theorem polyakEGLSHolderIter_zero :
    polyakEGLSHolderIter F β A νA lam0 x₀ 0 = x₀ := rfl

theorem polyakEGLSHolderGamma_eq (k : ℕ) :
    polyakEGLSHolderGamma F β A νA lam0 x₀ k =
      νA / polyakEGLSHolderLambda0 F β A νA lam0 x₀ k := rfl

/-- Zero-residual early return makes zero calls in the single-parameter variant. -/
theorem polyakEGLSHolderCalls_of_eq_zero {F : E → E} {β A νA lam0 : ℝ} {x₀ : E} {k : ℕ}
    (h0 : F (polyakEGLSHolderIter F β A νA lam0 x₀ k) = 0) :
    polyakEGLSHolderCalls F β A νA lam0 x₀ k = 0 := by
  dsimp only [polyakEGLSHolderCalls, polyakEGLSHolderIter] at h0 ⊢; simp [h0]

@[simp, grind =] theorem polyakEGLSHolderIter_succ (k : ℕ) :
    polyakEGLSHolderIter F β A νA lam0 x₀ (k + 1) =
      polyakEGStep F (polyakEGLSHolderGamma F β A νA lam0 x₀ k)
        (polyakEGLSHolderIter F β A νA lam0 x₀ k) := by
  dsimp only [polyakEGLSHolderIter, polyakEGLSHolderGamma, polyakEGLSHolderLambda0,
    polyakEGLSHolderTraj]
  split_ifs with h0
  · simp [polyakEGStep_apply, extrapPoint_apply, h0]
  · rfl

/-- Zero-residual stationarity `x_{k+1} = x_k` of the single-parameter variant. -/
theorem polyakEGLSHolderIter_succ_of_eq_zero {F : E → E} {β A νA lam0 : ℝ} {x₀ : E} {k : ℕ}
    (h0 : F (polyakEGLSHolderIter F β A νA lam0 x₀ k) = 0) :
    polyakEGLSHolderIter F β A νA lam0 x₀ (k + 1) = polyakEGLSHolderIter F β A νA lam0 x₀ k := by
  simp [polyakEGLSHolderIter_succ, polyakEGStep_apply, extrapPoint_apply, h0]

/-- Identification of `polyakEGLSHolderIter` with `polyakEGIter`. -/
theorem polyakEGLSHolderIter_eq_polyakEGIter (k : ℕ) :
    polyakEGLSHolderIter F β A νA lam0 x₀ k =
      polyakEGIter F (polyakEGLSHolderGamma F β A νA lam0 x₀) x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [polyakEGLSHolderIter_succ, polyakEGIter_succ, ih]

@[simp, grind =] theorem polyakEGLSHolderTotalCalls_zero :
    polyakEGLSHolderTotalCalls F β A νA lam0 x₀ 0 =
      polyakEGLSHolderCalls F β A νA lam0 x₀ 0 := Nat.zero_add _

@[simp, grind =] theorem polyakEGLSHolderTotalCalls_succ (k : ℕ) :
    polyakEGLSHolderTotalCalls F β A νA lam0 x₀ (k + 1) =
      polyakEGLSHolderTotalCalls F β A νA lam0 x₀ k +
        polyakEGLSHolderCalls F β A νA lam0 x₀ (k + 1) := rfl

/-- Exact sum formula for `polyakEGLSHolderTotalCalls`. -/
theorem polyakEGLSHolderTotalCalls_eq_sum (k : ℕ) :
    polyakEGLSHolderTotalCalls F β A νA lam0 x₀ k =
      ∑ j ∈ Finset.range (k + 1), polyakEGLSHolderCalls F β A νA lam0 x₀ j := by
  induction k with
  | zero => simp
  | succ k ih => rw [polyakEGLSHolderTotalCalls_succ, ih, ← sum_range_succ]

private lemma polyakEGLSHolderTraj_lambda0_eq (k : ℕ) :
    (polyakEGLSHolderTraj F β A νA lam0 x₀ k).2.1 =
      (β - 1) ^ (polyakEGLSHolderTraj F β A νA lam0 x₀ k).2.2 * lam0 := by
  induction k with
  | zero => simp [polyakEGLSHolderTraj]
  | succ k ih => dsimp only [polyakEGLSHolderTraj]; rw [ih, ← mul_assoc, ← pow_add, add_comm]

/-- Exact geometric formula `λ_k^0 = (β - 1) ^ totalCalls_k * lam0`. -/
theorem polyakEGLSHolderLambda0_eq_pow_mul (k : ℕ) :
    polyakEGLSHolderLambda0 F β A νA lam0 x₀ k =
      (β - 1) ^ polyakEGLSHolderTotalCalls F β A νA lam0 x₀ k * lam0 :=
  polyakEGLSHolderTraj_lambda0_eq F β A νA lam0 x₀ (k + 1)

/-- Positivity of `polyakEGLSHolderGamma` when `2 < β`, `0 < νA`, `0 < lam0`. -/
theorem polyakEGLSHolderGamma_pos {F : E → E} {β A νA lam0 : ℝ} {x₀ : E}
    (hβ : 2 < β) (hνA : 0 < νA) (hlam0 : 0 < lam0) (k : ℕ) :
    0 < polyakEGLSHolderGamma F β A νA lam0 x₀ k := by
  rw [polyakEGLSHolderGamma_eq, polyakEGLSHolderLambda0_eq_pow_mul]
  have hβ1 : 0 < β - 1 := by linarith
  positivity

end AlgorithmDefs

/-! ### 2. Backtracking Invariants and Finite Termination -/

section InvariantsAndTermination

private lemma backtrackIter_inv {β g lam0Init lam1Init l0 l1 : ℝ} {tog : Bool} {t : ℕ}
    (hβ : 2 < β) (hg : 0 ≤ g) (hlam0 : 0 < lam0Init) (hlam1 : 0 ≤ lam1Init)
    (htog : tog = decide (t % 2 = 1))
    (hl0 : (β - 1) ^ ((t + 1) / 2) * lam0Init ≤ l0 ∧ l0 ≤ β ^ ((t + 1) / 2) * lam0Init)
    (hl1 : (β - 1) ^ (t / 2) * lam1Init ≤ l1 ∧ l1 ≤ β ^ (t / 2) * lam1Init) (m : ℕ) :
    let st' := polyakEGLSBacktrackIter β g (l0, l1, tog) m
    st'.2.2 = decide ((t + m) % 2 = 1) ∧
      ((β - 1) ^ ((t + m + 1) / 2) * lam0Init ≤ st'.1 ∧
        st'.1 ≤ β ^ ((t + m + 1) / 2) * lam0Init) ∧
      ((β - 1) ^ ((t + m) / 2) * lam1Init ≤ st'.2.1 ∧
        st'.2.1 ≤ β ^ ((t + m) / 2) * lam1Init) := by
  have hβ1 : 1 < β - 1 := by linarith
  have hβ0 : 0 < β := by linarith
  induction m with
  | zero => simpa using ⟨htog, hl0, hl1⟩
  | succ m ih =>
      rcases ih with ⟨ht', hl0', hl1'⟩
      have hs0 : 0 < (polyakEGLSBacktrackIter β g (l0, l1, tog) m).1 :=
        lt_of_lt_of_le (by positivity) hl0'.1
      have hs1 : 0 ≤ (polyakEGLSBacktrackIter β g (l0, l1, tog) m).2.1 :=
        le_trans (by positivity) hl1'.1
      rw [polyakEGLSBacktrackIter_succ]
      generalize polyakEGLSBacktrackIter β g (l0, l1, tog) m = s at ht' hl0' hl1' hs0 hs1 ⊢
      rcases s with ⟨a, b, tg⟩; dsimp only at ht' hl0' hl1' hs0 hs1 ⊢
      cases tg
      · have hmod : (t + m) % 2 = 0 := by
          have := ht'.symm; simp only [decide_eq_false_iff_not] at this; omega
        have hb := polyakEGLSBacktrackStep_false_bounds (β := β) hs0 hs1 hg
        refine ⟨by simp [show (t + (m + 1)) % 2 = 1 by omega], ⟨?_, ?_⟩, ?_⟩
        · rw [show (t + (m + 1) + 1) / 2 = (t + m + 1) / 2 + 1 by omega, pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left hl0'.1 (by linarith)).trans hb.1
        · rw [show (t + (m + 1) + 1) / 2 = (t + m + 1) / 2 + 1 by omega, pow_succ', mul_assoc]
          exact hb.2.trans (mul_le_mul_of_nonneg_left hl0'.2 hβ0.le)
        · rw [show (t + (m + 1)) / 2 = (t + m) / 2 by omega, polyakEGLSBacktrackStep_false]
          exact hl1'
      · have hmod : (t + m) % 2 = 1 := of_decide_eq_true ht'.symm
        have hb := polyakEGLSBacktrackStep_true_bounds (β := β) hs0 hs1 hg
        refine ⟨by simp [show (t + (m + 1)) % 2 = 0 by omega], ?_, ⟨?_, ?_⟩⟩
        · rw [show (t + (m + 1) + 1) / 2 = (t + m + 1) / 2 by omega, polyakEGLSBacktrackStep_true]
          exact hl0'
        · rw [show (t + (m + 1)) / 2 = (t + m) / 2 + 1 by omega, pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left hl1'.1 (by linarith)).trans hb.1
        · rw [show (t + (m + 1)) / 2 = (t + m) / 2 + 1 by omega, pow_succ', mul_assoc]
          exact hb.2.trans (mul_le_mul_of_nonneg_left hl1'.2 hβ0.le)

private lemma backtrackIter_two_mul_ge {β g l0 l1 : ℝ} {tog : Bool}
    (hβ : 2 < β) (hg : 0 ≤ g) (hl0 : 0 < l0) (hl1 : 0 ≤ l1) (m : ℕ) :
    let st' := polyakEGLSBacktrackIter β g (l0, l1, tog) (2 * m)
    (β - 1) ^ m * l0 ≤ st'.1 ∧ (β - 1) ^ m * l1 ≤ st'.2.1 := by
  have hβ1 : 0 < β - 1 := by linarith
  cases tog
  · have h := backtrackIter_inv (t := 0) (lam0Init := l0) (lam1Init := l1) (l0 := l0) (l1 := l1)
      hβ hg hl0 hl1 rfl (by simp) (by simp) (2 * m)
    exact ⟨by simpa [show (2 * m + 1) / 2 = m by omega] using h.2.1.1,
      by simpa [Nat.mul_div_right _ zero_lt_two] using h.2.2.1⟩
  · have h := backtrackIter_inv (t := 1) (lam0Init := l0 / (β - 1)) (lam1Init := l1) (l0 := l0)
      (l1 := l1) hβ hg (div_pos hl0 hβ1) hl1 rfl
      ⟨by rw [show (1 + 1) / 2 = 1 by omega, pow_one, mul_div_cancel₀ _ hβ1.ne'],
        by rw [show (1 + 1) / 2 = 1 by omega, pow_one, mul_div_assoc']
           exact (le_div_iff₀ hβ1).mpr (by nlinarith)⟩
      (by simp) (2 * m)
    refine ⟨?_, by simpa [show (1 + 2 * m) / 2 = m by omega] using h.2.2.1⟩
    have h0 := h.2.1.1
    rwa [show (1 + 2 * m + 1) / 2 = m + 1 by omega, pow_succ, mul_assoc,
      mul_div_cancel₀ _ hβ1.ne'] at h0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma polyakEGLSTraj_inv (F : E → E) (A νA : ℝ) {β lam0 lam1 : ℝ} (x₀ : E)
    (hβ : 2 < β) (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1) (k : ℕ) :
    let st := polyakEGLSTraj F β A νA lam0 lam1 x₀ k
    st.2.2.2.1 = decide (st.2.2.2.2 % 2 = 1) ∧
      ((β - 1) ^ ((st.2.2.2.2 + 1) / 2) * lam0 ≤ st.2.1 ∧
        st.2.1 ≤ β ^ ((st.2.2.2.2 + 1) / 2) * lam0) ∧
      ((β - 1) ^ (st.2.2.2.2 / 2) * lam1 ≤ st.2.2.1 ∧
        st.2.2.1 ≤ β ^ (st.2.2.2.2 / 2) * lam1) := by
  induction k with
  | zero => simp [polyakEGLSTraj]
  | succ k ih =>
      rcases ih with ⟨ht, hl0, hl1⟩
      exact backtrackIter_inv hβ (norm_nonneg _) hlam0 hlam1 ht hl0 hl1 _

/-- Strict positivity of `polyakEGLSLambda0` when `2 < β`, `0 < lam0`, `0 ≤ lam1`. -/
theorem polyakEGLSLambda0_pos {F : E → E} {β A νA lam0 lam1 : ℝ} (x₀ : E)
    (hβ : 2 < β) (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1) (k : ℕ) :
    0 < polyakEGLSLambda0 F β A νA lam0 lam1 x₀ k := by
  have hβ1 : 0 < β - 1 := by linarith
  exact lt_of_lt_of_le (by positivity)
    (polyakEGLSTraj_inv F A νA x₀ hβ hlam0 hlam1 (k + 1)).2.1.1

/-- Nonnegativity of `polyakEGLSLambda1` when `2 < β`, `0 < lam0`, `0 ≤ lam1`. -/
theorem polyakEGLSLambda1_nonneg {F : E → E} {β A νA lam0 lam1 : ℝ} (x₀ : E)
    (hβ : 2 < β) (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1) (k : ℕ) :
    0 ≤ polyakEGLSLambda1 F β A νA lam0 lam1 x₀ k := by
  have hβ1 : 0 < β - 1 := by linarith
  exact le_trans (by positivity)
    (polyakEGLSTraj_inv F A νA x₀ hβ hlam0 hlam1 (k + 1)).2.2.1

/-- Strict positivity of `polyakEGLSGamma` when `2 < β`, `0 < νA`, `0 < lam0`, `0 ≤ lam1`. -/
theorem polyakEGLSGamma_pos {F : E → E} {β A νA lam0 lam1 : ℝ} (x₀ : E)
    (hβ : 2 < β) (hνA : 0 < νA) (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1) (k : ℕ) :
    0 < polyakEGLSGamma F β A νA lam0 lam1 x₀ k :=
  polyakEGLSGammaVal_pos hνA (polyakEGLSLambda0_pos x₀ hβ hlam0 hlam1 k)
    (polyakEGLSLambda1_nonneg x₀ hβ hlam0 hlam1 k) (norm_nonneg _)

/-- Per-parameter call exponent: `0` if `L ≤ lamInit`, else `⌈log (L / lamInit) / log (β - 1)⌉`. -/
noncomputable def polyakEGLSCallExp (β L lamInit : ℝ) : ℕ :=
  have := Classical.propDecidable (L ≤ lamInit)
  if L ≤ lamInit then 0 else Int.toNat ⌈Real.log (L / lamInit) / Real.log (β - 1)⌉

/-- Uniform total while-loop call bound `N = 2 * max (m₀, m₁)` for $(L_0, L_1)$-Lipschitz
operators. -/
noncomputable def polyakEGLSCallBound (β L₀ L₁ lam0 lam1 : ℝ) : ℕ :=
  2 * max (polyakEGLSCallExp β L₀ lam0) (polyakEGLSCallExp β L₁ lam1)

theorem polyakEGLSCallBound_def (β L₀ L₁ lam0 lam1 : ℝ) :
    polyakEGLSCallBound β L₀ L₁ lam0 lam1 =
      2 * max (polyakEGLSCallExp β L₀ lam0) (polyakEGLSCallExp β L₁ lam1) := rfl

/-- Equality `(polyakEGLSCallExp β L lamInit : ℤ) = max 0 ⌈log (L / lamInit) / log (β - 1)⌉` for
`0 < L`, `0 < lamInit`, `2 < β`. -/
theorem polyakEGLSCallExp_cast_eq_max_zero_ceil {β L lamInit : ℝ}
    (hβ : 2 < β) (hL : 0 < L) (hlam : 0 < lamInit) :
    (polyakEGLSCallExp β L lamInit : ℤ) =
      max 0 ⌈Real.log (L / lamInit) / Real.log (β - 1)⌉ := by
  have hlogβ : 0 < Real.log (β - 1) := Real.log_pos (by linarith)
  dsimp only [polyakEGLSCallExp]; split_ifs with hle
  · have hc : ⌈Real.log (L / lamInit) / Real.log (β - 1)⌉ ≤ 0 := Int.ceil_le.mpr (by
      simpa using div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (div_pos hL hlam).le ((div_le_one hlam).mpr hle)) hlogβ.le)
    simp [max_eq_left hc]
  · have hc : 0 ≤ ⌈Real.log (L / lamInit) / Real.log (β - 1)⌉ :=
      (Int.ceil_pos.mpr
        (div_pos (Real.log_pos ((one_lt_div hlam).mpr (lt_of_not_ge hle))) hlogβ)).le
    rw [Int.toNat_of_nonneg hc, max_eq_right hc]

/-- When `L₁ = 0` and `0 ≤ lam1`, `polyakEGLSCallBound` drops the second term. -/
theorem polyakEGLSCallBound_zero_right {β L₀ lam0 lam1 : ℝ} (hlam1 : 0 ≤ lam1) :
    polyakEGLSCallBound β L₀ 0 lam0 lam1 = 2 * polyakEGLSCallExp β L₀ lam0 := by
  have h0 : polyakEGLSCallExp β 0 lam1 = 0 := by dsimp only [polyakEGLSCallExp]; simp [hlam1]
  simp [polyakEGLSCallBound_def, h0]

private lemma le_pow_mul_of_ge_callExp {β L lamInit : ℝ} {m : ℕ} (hβ : 2 < β) (hlam : 0 ≤ lamInit)
    (hpos : 0 < L → 0 < lamInit) (hm : polyakEGLSCallExp β L lamInit ≤ m) :
    L ≤ (β - 1) ^ m * lamInit := by
  have hβ1 : 1 < β - 1 := by linarith
  by_cases hle : L ≤ lamInit
  · exact hle.trans (le_mul_of_one_le_left hlam (one_le_pow₀ hβ1.le))
  · have hL_pos : 0 < L := lt_of_le_of_lt hlam (lt_of_not_ge hle)
    have hlam_pos : 0 < lamInit := hpos hL_pos
    have hlogβ : 0 < Real.log (β - 1) := Real.log_pos hβ1
    have hceil : Real.log (L / lamInit) / Real.log (β - 1) ≤ (m : ℝ) := by
      have hm_int : (polyakEGLSCallExp β L lamInit : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
      rw [polyakEGLSCallExp_cast_eq_max_zero_ceil hβ hL_pos hlam_pos] at hm_int
      exact (Int.le_ceil _).trans (by exact_mod_cast (le_max_right 0 _).trans hm_int)
    exact (div_le_iff₀ hlam_pos).mp <| calc
      L / lamInit = Real.exp (Real.log (L / lamInit)) :=
        (Real.exp_log (div_pos hL_pos hlam_pos)).symm
      _ ≤ Real.exp ((m : ℝ) * Real.log (β - 1)) :=
        Real.exp_le_exp.mpr ((div_le_iff₀ hlogβ).mp hceil)
      _ = (β - 1) ^ m := by rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) m)]

private lemma satisfiesCriticalCond_zero (F : E → E) (A γ : ℝ) {x : E} (h0 : F x = 0) :
    SatisfiesCriticalCond F A γ x := by simp [satisfiesCriticalCond_iff, h0]

private lemma exists_pow_mul_ge {r a B : ℝ} (hr : 1 < r) (ha : 0 < a) :
    ∃ m : ℕ, B ≤ r ^ m * a := by
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop (B / a))
  exact ⟨m, (div_le_iff₀ ha).mp (hm m le_rfl)⟩

/-- Pointwise finite termination of `PolyakEG-LS` for `(L₀, L₁)`-Lipschitz operators. -/
theorem polyakEGLS_terminatesAt_of_isL0L1Lipschitz {F : E → E} {L₀ L₁ β A νA l0 l1 : ℝ}
    {tog : Bool} (x : E) (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hβ : 2 < β)
    (hνA : 0 < νA) (hνA_le : νA * Real.exp νA ≤ A) (hl0 : 0 < l0) (hl1 : 0 ≤ l1)
    (hl1_pos : 0 < L₁ → 0 < l1) : PolyakEGLSTerminatesAt F β A νA x (l0, l1, tog) := by
  set m := max (polyakEGLSCallExp β L₀ l0) (polyakEGLSCallExp β L₁ l1)
  have hinv := backtrackIter_two_mul_ge (tog := tog) hβ (norm_nonneg (F x)) hl0 hl1 m
  have hβ1 : 0 < β - 1 := by linarith
  have h0 : 0 < (polyakEGLSBacktrackIter β ‖F x‖ (l0, l1, tog) (2 * m)).1 :=
    lt_of_lt_of_le (by positivity) hinv.1
  have h1 : 0 ≤ (polyakEGLSBacktrackIter β ‖F x‖ (l0, l1, tog) (2 * m)).2.1 :=
    le_trans (by positivity) hinv.2
  exact ⟨2 * m, satisfiesCriticalCond_of_isL0L1Lipschitz
    (hF.mono ((le_pow_mul_of_ge_callExp hβ hl0.le (fun _ ↦ hl0) (le_max_left _ _)).trans hinv.1)
      ((le_pow_mul_of_ge_callExp hβ hl1 hl1_pos (le_max_right _ _)).trans hinv.2))
    h0.le h1 (by positivity) hνA_le (polyakEGLSGammaVal_pos hνA h0 h1 (norm_nonneg _)) le_rfl⟩

/-- Pointwise finite termination of `PolyakEG-LS` for `LipschitzWith L F` operators. -/
theorem polyakEGLS_terminatesAt_of_lipschitzWith {F : E → E} {L : ℝ≥0} {β A νA l0 l1 : ℝ}
    {tog : Bool} (x : E) (hF : LipschitzWith L F) (hβ : 2 < β) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (hl0 : 0 < l0) (hl1 : 0 ≤ l1) :
    PolyakEGLSTerminatesAt F β A νA x (l0, l1, tog) :=
  polyakEGLS_terminatesAt_of_isL0L1Lipschitz x
    (MonotoneEquation.isL0L1Lipschitz_of_lipschitzWith hF le_rfl)
    hβ hνA hνA_le hl0 hl1 (fun h ↦ absurd h (lt_irrefl 0))

private lemma holder_threshold_mul_eq {A L ν r : ℝ} (hA : 0 < A) (hL : 0 < L) (hr : 0 < r) :
    ((L / A) ^ (1 / ν) * r ^ (-(1 - ν) / ν)) * ((A / L) ^ (1 / ν) * r ^ ((1 - ν) / ν)) = 1 := by
  have h1 : (L / A) ^ (1 / ν) * (A / L) ^ (1 / ν) = 1 := by
    rw [← Real.mul_rpow (div_pos hL hA).le (div_pos hA hL).le,
      show (L / A) * (A / L) = 1 by field_simp [hA.ne', hL.ne'], Real.one_rpow]
  have h2 : r ^ (-(1 - ν) / ν) * r ^ ((1 - ν) / ν) = 1 := by
    rw [← Real.rpow_add hr, show -(1 - ν) / ν + (1 - ν) / ν = 0 by ring, Real.rpow_zero]
  linear_combination h1 * (r ^ (-(1 - ν) / ν) * r ^ ((1 - ν) / ν)) + h2

private lemma satisfiesCriticalCond_of_holderWith_lambda0 {F : E → E} {L ν : ℝ≥0}
    {A νA l0 l1 : ℝ} {x : E} (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν : 0 < (ν : ℝ))
    (hA : 0 < A) (hνA : 0 < νA) (hx : F x ≠ 0) (hl0 : 0 < l0) (hl1 : 0 ≤ l1)
    (hge : νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ‖F x‖ ^ (-(1 - (ν : ℝ)) / (ν : ℝ)) ≤ l0) :
    SatisfiesCriticalCond F A (polyakEGLSGammaVal νA l0 l1 ‖F x‖) x := by
  have hFx : 0 < ‖F x‖ := norm_pos_iff.mpr hx
  have hden : 0 < l0 + l1 * ‖F x‖ := by positivity
  refine satisfiesCriticalCond_of_holderWith hF hL hν hA hx
    (polyakEGLSGammaVal_pos hνA hl0 hl1 hFx.le) ?_
  rw [polyakEGLSGammaVal_apply, div_le_iff₀ hden]
  have hmul : νA ≤ ((A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ‖F x‖ ^ ((1 - (ν : ℝ)) / (ν : ℝ))) * l0 := by
    calc νA = (νA * (((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ‖F x‖ ^ (-(1 - (ν : ℝ)) / (ν : ℝ)))) *
          ((A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ‖F x‖ ^ ((1 - (ν : ℝ)) / (ν : ℝ))) := by
            rw [mul_assoc, holder_threshold_mul_eq (ν := (ν : ℝ)) hA hL hFx, mul_one]
      _ ≤ l0 * ((A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ‖F x‖ ^ ((1 - (ν : ℝ)) / (ν : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := mul_comm _ _
  exact hmul.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hl1 hFx.le))
    (by positivity))

/-- Pointwise finite termination of `PolyakEG-LS` for `(L, ν)`-Hölder operators. -/
theorem polyakEGLS_terminatesAt_of_holderWith {F : E → E} {L ν : ℝ≥0} {β A νA l0 l1 : ℝ}
    {tog : Bool} (x : E) (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν : 0 < (ν : ℝ))
    (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hl0 : 0 < l0) (hl1 : 0 ≤ l1) :
    PolyakEGLSTerminatesAt F β A νA x (l0, l1, tog) := by
  by_cases h0 : F x = 0
  · exact ⟨0, satisfiesCriticalCond_zero F A _ h0⟩
  · obtain ⟨m, hm⟩ := exists_pow_mul_ge (r := β - 1) (a := l0)
      (B := νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ‖F x‖ ^ (-(1 - (ν : ℝ)) / (ν : ℝ)))
      (by linarith) hl0
    have hinv := backtrackIter_two_mul_ge (tog := tog) hβ (norm_nonneg (F x)) hl0 hl1 m
    have hβ1 : 0 < β - 1 := by linarith
    exact ⟨2 * m, satisfiesCriticalCond_of_holderWith_lambda0 hF hL hν hA hνA h0
      (lt_of_lt_of_le (by positivity) hinv.1) (le_trans (by positivity) hinv.2) (hm.trans hinv.1)⟩

/-- Pointwise finite termination of the single-parameter ($\lambda_{-1}^1 = 0$) variant for
`(L, ν)`-Hölder operators. -/
theorem polyakEGLSHolder_terminatesAt_of_holderWith {F : E → E} {L ν : ℝ≥0} {β A νA l0 : ℝ}
    (x : E) (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν : 0 < (ν : ℝ)) (hβ : 2 < β)
    (hA : 0 < A) (hνA : 0 < νA) (hl0 : 0 < l0) : PolyakEGLSHolderTerminatesAt F β A νA x l0 := by
  by_cases h0 : F x = 0
  · exact ⟨0, satisfiesCriticalCond_zero F A _ h0⟩
  · obtain ⟨m, hm⟩ := exists_pow_mul_ge (r := β - 1) (a := l0)
      (B := νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ‖F x‖ ^ (-(1 - (ν : ℝ)) / (ν : ℝ)))
      (by linarith) hl0
    have hβ1 : 0 < β - 1 := by linarith
    exact ⟨m, by simpa only [polyakEGLSGammaVal_apply, zero_mul, add_zero] using
      satisfiesCriticalCond_of_holderWith_lambda0 hF hL hν hA hνA h0 (by positivity) le_rfl hm⟩

private lemma polyakEGLS_satisfiesCriticalCond_of_terminatesAt {F : E → E} {β A νA lam0 lam1 : ℝ}
    {x₀ : E} {k : ℕ}
    (hterm : let st := polyakEGLSTraj F β A νA lam0 lam1 x₀ k
      PolyakEGLSTerminatesAt F β A νA st.1 (st.2.1, st.2.2.1, st.2.2.2.1)) :
    SatisfiesCriticalCond F A
      (polyakEGLSGamma F β A νA lam0 lam1 x₀ k) (polyakEGLSIter F β A νA lam0 lam1 x₀ k) := by
  by_cases h0 : F (polyakEGLSIter F β A νA lam0 lam1 x₀ k) = 0
  · exact satisfiesCriticalCond_zero F A _ h0
  · have hspec := polyakEGLSFindCalls_spec hterm
    dsimp only [polyakEGLSGamma, polyakEGLSLambda0, polyakEGLSLambda1, polyakEGLSIter,
      polyakEGLSTraj] at h0 hspec ⊢
    simpa [h0] using hspec

/-- Sufficient critical condition for `PolyakEG-LS` on $(L_0, L_1)$-Lipschitz operators. -/
theorem polyakEGLS_satisfiesCriticalCond_of_isL0L1Lipschitz {F : E → E} {L₀ L₁ β A νA lam0 lam1 : ℝ}
    (x₀ : E) (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hβ : 2 < β) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1)
    (hlam1_pos : 0 < L₁ → 0 < lam1) (k : ℕ) :
    SatisfiesCriticalCond F A
      (polyakEGLSGamma F β A νA lam0 lam1 x₀ k) (polyakEGLSIter F β A νA lam0 lam1 x₀ k) := by
  obtain ⟨_, hl0, hl1⟩ := polyakEGLSTraj_inv F A νA x₀ hβ hlam0 hlam1 k
  have hβ1 : 0 < β - 1 := by linarith
  exact polyakEGLS_satisfiesCriticalCond_of_terminatesAt <|
    polyakEGLS_terminatesAt_of_isL0L1Lipschitz _ hF hβ hνA hνA_le
      (lt_of_lt_of_le (by positivity) hl0.1) (le_trans (by positivity) hl1.1)
      (fun hL₁ ↦ lt_of_lt_of_le (mul_pos (pow_pos hβ1 _) (hlam1_pos hL₁)) hl1.1)

/-- Sufficient critical condition for `PolyakEG-LS` on $L$-Lipschitz operators. -/
theorem polyakEGLS_satisfiesCriticalCond_of_lipschitzWith {F : E → E} {L : ℝ≥0}
    {β A νA lam0 lam1 : ℝ} (x₀ : E) (hF : LipschitzWith L F) (hβ : 2 < β) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1) (k : ℕ) :
    SatisfiesCriticalCond F A
      (polyakEGLSGamma F β A νA lam0 lam1 x₀ k) (polyakEGLSIter F β A νA lam0 lam1 x₀ k) :=
  polyakEGLS_satisfiesCriticalCond_of_isL0L1Lipschitz x₀
    (MonotoneEquation.isL0L1Lipschitz_of_lipschitzWith hF le_rfl)
    hβ hνA hνA_le hlam0 hlam1 (fun h ↦ absurd h (lt_irrefl 0)) k

/-- Sufficient critical condition for `PolyakEG-LS` on $(L, \nu)$-Hölder operators. -/
theorem polyakEGLS_satisfiesCriticalCond_of_holderWith {F : E → E} {L ν : ℝ≥0}
    {β A νA lam0 lam1 : ℝ} (x₀ : E) (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν : 0 < (ν : ℝ))
    (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1) (k : ℕ) :
    SatisfiesCriticalCond F A
      (polyakEGLSGamma F β A νA lam0 lam1 x₀ k) (polyakEGLSIter F β A νA lam0 lam1 x₀ k) := by
  obtain ⟨_, hl0, hl1⟩ := polyakEGLSTraj_inv F A νA x₀ hβ hlam0 hlam1 k
  have hβ1 : 0 < β - 1 := by linarith
  exact polyakEGLS_satisfiesCriticalCond_of_terminatesAt <|
    polyakEGLS_terminatesAt_of_holderWith _ hF hL hν hβ hA hνA
      (lt_of_lt_of_le (by positivity) hl0.1) (le_trans (by positivity) hl1.1)

/-- Sufficient critical condition for the single-parameter ($\lambda_{-1}^1 = 0$) backtracking
variant on $(L, \nu)$-Hölder operators. -/
theorem polyakEGLSHolder_satisfiesCriticalCond_of_holderWith {F : E → E} {L ν : ℝ≥0}
    {β A νA lam0 : ℝ} (x₀ : E) (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν : 0 < (ν : ℝ))
    (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hlam0 : 0 < lam0) (k : ℕ) :
    SatisfiesCriticalCond F A
      (polyakEGLSHolderGamma F β A νA lam0 x₀ k) (polyakEGLSHolderIter F β A νA lam0 x₀ k) := by
  by_cases h0 : F (polyakEGLSHolderIter F β A νA lam0 x₀ k) = 0
  · exact satisfiesCriticalCond_zero F A _ h0
  · have hβ1 : 0 < β - 1 := by linarith
    have hl0 : 0 < (polyakEGLSHolderTraj F β A νA lam0 x₀ k).2.1 := by
      rw [polyakEGLSHolderTraj_lambda0_eq]; positivity
    have hspec := polyakEGLSHolderFindCalls_spec (polyakEGLSHolder_terminatesAt_of_holderWith
      (polyakEGLSHolderTraj F β A νA lam0 x₀ k).1 hF hL hν hβ hA hνA hl0)
    dsimp only [polyakEGLSHolderGamma, polyakEGLSHolderLambda0, polyakEGLSHolderIter,
      polyakEGLSHolderTraj] at h0 hspec ⊢
    simpa [h0] using hspec

end InvariantsAndTermination

/-! ### 3. $(L_0, L_1)$-Lipschitz and $L$-Lipschitz Complexity & Convergence -/

section L0L1AndLipschitzBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniform total while-loop call bound `polyakEGLSTotalCalls ≤ polyakEGLSCallBound` for
$(L_0, L_1)$-Lipschitz operators. -/
theorem polyakEGLS_totalCalls_le_of_isL0L1Lipschitz {F : E → E} {L₀ L₁ β A νA lam0 lam1 : ℝ}
    (x₀ : E) (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hβ : 2 < β) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1)
    (hlam1_pos : 0 < L₁ → 0 < lam1) (K : ℕ) :
    polyakEGLSTotalCalls F β A νA lam0 lam1 x₀ K ≤ polyakEGLSCallBound β L₀ L₁ lam0 lam1 := by
  set N := polyakEGLSCallBound β L₀ L₁ lam0 lam1
  set m := max (polyakEGLSCallExp β L₀ lam0) (polyakEGLSCallExp β L₁ lam1)
  suffices ∀ n : ℕ, (polyakEGLSTraj F β A νA lam0 lam1 x₀ n).2.2.2.2 ≤ N from this (K + 1)
  intro n; induction n with
  | zero => exact Nat.zero_le N
  | succ j htot =>
      set st := polyakEGLSTraj F β A νA lam0 lam1 x₀ j
      set r := N - st.2.2.2.2
      have htr : st.2.2.2.2 + r = 2 * m := Nat.add_sub_of_le htot
      obtain ⟨htog, hl0, hl1⟩ := polyakEGLSTraj_inv F A νA x₀ hβ hlam0 hlam1 j
      have hinv_r := backtrackIter_inv hβ (norm_nonneg (F st.1)) hlam0 hlam1 htog hl0 hl1 r
      set stR := polyakEGLSBacktrackIter β ‖F st.1‖ (st.2.1, st.2.2.1, st.2.2.2.1) r
      have hβ1 : 0 < β - 1 := by linarith
      have h0 : 0 < stR.1 := lt_of_lt_of_le (by positivity) hinv_r.2.1.1
      have h1 : 0 ≤ stR.2.1 := le_trans (by positivity) hinv_r.2.2.1
      have hfind := polyakEGLSFindCalls_le <| satisfiesCriticalCond_of_isL0L1Lipschitz
        (hF.mono ((le_pow_mul_of_ge_callExp hβ hlam0.le (fun _ ↦ hlam0) (le_max_left _ _)).trans
            ((show (st.2.2.2.2 + r + 1) / 2 = m by omega) ▸ hinv_r.2.1.1))
          ((le_pow_mul_of_ge_callExp hβ hlam1 hlam1_pos (le_max_right _ _)).trans
            ((show (st.2.2.2.2 + r) / 2 = m by omega) ▸ hinv_r.2.2.1)))
        h0.le h1 (by positivity) hνA_le (polyakEGLSGammaVal_pos hνA h0 h1 (norm_nonneg _)) le_rfl
      have hc : polyakEGLSCalls F β A νA lam0 lam1 x₀ j ≤ r := by
        dsimp only [polyakEGLSCalls]; split_ifs
        · exact Nat.zero_le r
        · exact hfind
      change st.2.2.2.2 + polyakEGLSCalls F β A νA lam0 lam1 x₀ j ≤ N; omega

/-- Uniform $\lambda_k^0$ upper bound `λ_k^0 ≤ β ^ (N / 2) * lam0` for $(L_0, L_1)$-Lipschitz
operators. -/
theorem polyakEGLS_lambda0_le_of_isL0L1Lipschitz {F : E → E} {L₀ L₁ β A νA lam0 lam1 : ℝ}
    (x₀ : E) (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hβ : 2 < β) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1)
    (hlam1_pos : 0 < L₁ → 0 < lam1) (k : ℕ) :
    polyakEGLSLambda0 F β A νA lam0 lam1 x₀ k ≤
      β ^ (polyakEGLSCallBound β L₀ L₁ lam0 lam1 / 2) * lam0 := by
  have htot := polyakEGLS_totalCalls_le_of_isL0L1Lipschitz
    x₀ hF hβ hνA hνA_le hlam0 hlam1 hlam1_pos k
  have hexp : (polyakEGLSTotalCalls F β A νA lam0 lam1 x₀ k + 1) / 2 ≤
      polyakEGLSCallBound β L₀ L₁ lam0 lam1 / 2 := by rw [polyakEGLSCallBound_def] at htot ⊢; omega
  exact (polyakEGLSTraj_inv F A νA x₀ hβ hlam0 hlam1 (k + 1)).2.1.2.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hexp) hlam0.le)

/-- Uniform $\lambda_k^1$ upper bound `λ_k^1 ≤ β ^ (N / 2) * lam1` for $(L_0, L_1)$-Lipschitz
operators. -/
theorem polyakEGLS_lambda1_le_of_isL0L1Lipschitz {F : E → E} {L₀ L₁ β A νA lam0 lam1 : ℝ}
    (x₀ : E) (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hβ : 2 < β) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1)
    (hlam1_pos : 0 < L₁ → 0 < lam1) (k : ℕ) :
    polyakEGLSLambda1 F β A νA lam0 lam1 x₀ k ≤
      β ^ (polyakEGLSCallBound β L₀ L₁ lam0 lam1 / 2) * lam1 := by
  have htot := polyakEGLS_totalCalls_le_of_isL0L1Lipschitz
    x₀ hF hβ hνA hνA_le hlam0 hlam1 hlam1_pos k
  exact (polyakEGLSTraj_inv F A νA x₀ hβ hlam0 hlam1 (k + 1)).2.2.2.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.div_le_div_right htot)) hlam1)

/-- Uniform total call bound for $L$-Lipschitz operators with $\lambda_{-1}^1 = 0$. -/
theorem polyakEGLS_totalCalls_le_of_lipschitzWith {F : E → E} {L : ℝ≥0} {β A νA lam0 : ℝ}
    (x₀ : E) (hF : LipschitzWith L F) (hβ : 2 < β) (hνA : 0 < νA) (hνA_le : νA * Real.exp νA ≤ A)
    (hlam0 : 0 < lam0) (K : ℕ) :
    polyakEGLSTotalCalls F β A νA lam0 0 x₀ K ≤ 2 * polyakEGLSCallExp β (L : ℝ) lam0 := by
  rw [← polyakEGLSCallBound_zero_right (lam1 := 0) le_rfl]
  exact polyakEGLS_totalCalls_le_of_isL0L1Lipschitz x₀
    (MonotoneEquation.isL0L1Lipschitz_of_lipschitzWith hF le_rfl)
    hβ hνA hνA_le hlam0 le_rfl (fun h ↦ absurd h (lt_irrefl 0)) K

/-- Uniform $\lambda_k^0$ upper bound for $L$-Lipschitz operators with $\lambda_{-1}^1 = 0$. -/
theorem polyakEGLS_lambda0_le_of_lipschitzWith {F : E → E} {L : ℝ≥0} {β A νA lam0 : ℝ}
    (x₀ : E) (hF : LipschitzWith L F) (hβ : 2 < β) (hνA : 0 < νA) (hνA_le : νA * Real.exp νA ≤ A)
    (hlam0 : 0 < lam0) (k : ℕ) :
    polyakEGLSLambda0 F β A νA lam0 0 x₀ k ≤ β ^ polyakEGLSCallExp β (L : ℝ) lam0 * lam0 := by
  have h := polyakEGLS_lambda0_le_of_isL0L1Lipschitz x₀
    (MonotoneEquation.isL0L1Lipschitz_of_lipschitzWith hF le_rfl)
    hβ hνA hνA_le hlam0 le_rfl (fun h ↦ absurd h (lt_irrefl 0)) k
  rwa [polyakEGLSCallBound_zero_right le_rfl, Nat.mul_div_right _ zero_lt_two] at h

/-- When $\lambda_{-1}^1 = 0$, `polyakEGLSLambda1` remains identically `0`. -/
theorem polyakEGLSLambda1_eq_zero_of_zero {F : E → E} {β A νA lam0 : ℝ} (x₀ : E)
    (hβ : 2 < β) (hlam0 : 0 < lam0) (k : ℕ) :
    polyakEGLSLambda1 F β A νA lam0 0 x₀ k = 0 := by
  have hinv := (polyakEGLSTraj_inv F A νA x₀ hβ hlam0 le_rfl (k + 1)).2.2
  dsimp only [polyakEGLSLambda1]; linarith [hinv.1, hinv.2]

/-- Uniform step-size lower bound for $L$-Lipschitz operators with $\lambda_{-1}^1 = 0$. -/
theorem polyakEGLS_gamma_ge_of_lipschitzWith {F : E → E} {L : ℝ≥0} {β A νA lam0 : ℝ}
    (x₀ : E) (hF : LipschitzWith L F) (hβ : 2 < β) (hνA : 0 < νA) (hνA_le : νA * Real.exp νA ≤ A)
    (hlam0 : 0 < lam0) (k : ℕ) :
    νA / (β ^ polyakEGLSCallExp β (L : ℝ) lam0 * lam0) ≤ polyakEGLSGamma F β A νA lam0 0 x₀ k := by
  rw [polyakEGLSGamma_eq, polyakEGLSGammaVal_apply, polyakEGLSLambda1_eq_zero_of_zero x₀ hβ hlam0 k,
    zero_mul, add_zero]
  exact div_le_div_of_nonneg_left hνA.le (polyakEGLSLambda0_pos x₀ hβ hlam0 le_rfl k)
    (polyakEGLS_lambda0_le_of_lipschitzWith x₀ hF hβ hνA hνA_le hlam0 k)

/-- Monotone $(L_0, L_1)$-Lipschitz convergence bound of `PolyakEG-LS` using the uniform
parameter upper bounds `lamBar0 = β ^ (N / 2) * lam0` and `lamBar1 = β ^ (N / 2) * lam1`. -/
theorem polyakEGLS_l0l1_monotone_rate {F : E → E} {L₀ L₁ β A νA lam0 lam1 : ℝ} {x₀ xStar : E}
    (hmono : IsMonotoneOperator F) (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F)
    (hxStar : F xStar = 0) (hβ : 2 < β) (hA0 : 0 < A) (hA1 : A < 1) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1)
    (hlam1_pos : 0 < L₁ → 0 < lam1) (K : ℕ) :
    let lamBar0 := β ^ (polyakEGLSCallBound β L₀ L₁ lam0 lam1 / 2) * lam0
    let lamBar1 := β ^ (polyakEGLSCallBound β L₀ L₁ lam0 lam1 / 2) * lam1
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ νA ^ 2 * ‖F (polyakEGLSIter F β A νA lam0 lam1 x₀ k)‖ ^ 2 /
          (lamBar0 + lamBar1 * ‖F (polyakEGLSIter F β A νA lam0 lam1 x₀ k)‖) ^ 2) ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
  intro lamBar0 lamBar1
  have hlamBar0 : 0 < lamBar0 := by dsimp only [lamBar0]; positivity
  have hlamBar1 : 0 ≤ lamBar1 := by dsimp only [lamBar1]; positivity
  refine (Finset.le_inf' Finset.nonempty_range_add_one _ fun k hk ↦ ?_).trans
    (polyakEG_min_iter_residual_sq_le (x₀ := x₀) (γ := polyakEGLSGamma F β A νA lam0 lam1 x₀)
      hmono hxStar hA0 hA1 K (fun k _ ↦ polyakEGLSGamma_pos x₀ hβ hνA hlam0 hlam1 k)
      (fun k _ ↦ by
        rw [← polyakEGLSIter_eq_polyakEGIter]
        exact polyakEGLS_satisfiesCriticalCond_of_isL0L1Lipschitz
          x₀ hF hβ hνA hνA_le hlam0 hlam1 hlam1_pos k))
  set r := ‖F (polyakEGLSIter F β A νA lam0 lam1 x₀ k)‖
  have hr : 0 ≤ r := norm_nonneg _
  have hγ_ge : νA / (lamBar0 + lamBar1 * r) ≤ polyakEGLSGamma F β A νA lam0 lam1 x₀ k := by
    have hl0p := polyakEGLSLambda0_pos (F := F) (A := A) (νA := νA) x₀ hβ hlam0 hlam1 k
    have hl1n := polyakEGLSLambda1_nonneg (F := F) (A := A) (νA := νA) x₀ hβ hlam0 hlam1 k
    rw [polyakEGLSGamma_eq, polyakEGLSGammaVal_apply]
    exact div_le_div_of_nonneg_left hνA.le (by positivity) (add_le_add
      (polyakEGLS_lambda0_le_of_isL0L1Lipschitz x₀ hF hβ hνA hνA_le hlam0 hlam1 hlam1_pos k)
      (mul_le_mul_of_nonneg_right
        (polyakEGLS_lambda1_le_of_isL0L1Lipschitz x₀ hF hβ hνA hνA_le hlam0 hlam1 hlam1_pos k) hr))
  rw [← polyakEGLSIter_eq_polyakEGIter]
  refine (Finset.inf'_le _ hk).trans ?_
  rw [show νA ^ 2 * r ^ 2 / (lamBar0 + lamBar1 * r) ^ 2 =
      (νA / (lamBar0 + lamBar1 * r)) ^ 2 * r ^ 2 by rw [div_pow, div_mul_eq_mul_div]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hγ_ge 2) (sq_nonneg r)

/-- Monotone $L$-Lipschitz $O(1 / (K + 1))$ convergence rate of `PolyakEG-LS`
($\lambda_{-1}^1 = 0$). -/
theorem polyakEGLS_lipschitz_monotone_rate {F : E → E} {L : ℝ≥0} {β A νA lam0 : ℝ} {x₀ xStar : E}
    (hmono : IsMonotoneOperator F) (hF : LipschitzWith L F) (hxStar : F xStar = 0)
    (hβ : 2 < β) (hA0 : 0 < A) (hA1 : A < 1) (hνA : 0 < νA) (hνA_le : νA * Real.exp νA ≤ A)
    (hlam0 : 0 < lam0) (K : ℕ) :
    let lamBar := β ^ polyakEGLSCallExp β (L : ℝ) lam0 * lam0
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ ‖F (polyakEGLSIter F β A νA lam0 0 x₀ k)‖ ^ 2) ≤
      lamBar ^ 2 * (1 + A) * ‖x₀ - xStar‖ ^ 2 / (νA ^ 2 * (1 - A) * ((K : ℝ) + 1)) := by
  intro lamBar
  have hlamBar : 0 < lamBar := by dsimp only [lamBar]; positivity
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hbase := polyakEGLS_l0l1_monotone_rate (x₀ := x₀) hmono
    (MonotoneEquation.isL0L1Lipschitz_of_lipschitzWith hF le_rfl)
    hxStar hβ hA0 hA1 hνA hνA_le hlam0 le_rfl (fun h ↦ absurd h (lt_irrefl 0)) K
  have hinf_le : (νA / lamBar) ^ 2 *
      (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ ‖F (polyakEGLSIter F β A νA lam0 0 x₀ k)‖ ^ 2) ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
    refine (Finset.le_inf' Finset.nonempty_range_add_one _ fun k hk ↦ ?_).trans hbase
    have hcb : polyakEGLSCallBound β (L : ℝ) 0 lam0 0 / 2 = polyakEGLSCallExp β (L : ℝ) lam0 := by
      rw [polyakEGLSCallBound_zero_right le_rfl, Nat.mul_div_right _ zero_lt_two]
    rw [hcb, mul_zero, zero_mul, add_zero, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun j ↦ ‖F (polyakEGLSIter F β A νA lam0 0 x₀ j)‖ ^ 2) hk) (sq_nonneg νA))
      (sq_nonneg _)
  calc _ = (lamBar / νA) ^ 2 * ((νA / lamBar) ^ 2 *
        (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one _) := by
          field_simp [hνA.ne', hlamBar.ne']
    _ ≤ (lamBar / νA) ^ 2 * ((1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hinf_le (sq_nonneg _)
    _ = _ := by field_simp [hνA.ne', hlamBar.ne', h1mA.ne', hK.ne']

/-- Strongly monotone $L$-Lipschitz linear rate of `PolyakEG-LS` ($\lambda_{-1}^1 = 0$). -/
theorem polyakEGLS_lipschitz_strongMonotone_rate {F : E → E} {L : ℝ≥0} {μ β A νA lam0 : ℝ}
    {x₀ xStar : E} (hstrong : IsStronglyMonotoneOperator μ F) (hμ : 0 < μ) (hF : LipschitzWith L F)
    (hxStar : F xStar = 0) (hβ : 2 < β) (hA0 : 0 < A) (hA1 : A < 1) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (hlam0 : 0 < lam0) (k : ℕ) :
    let lamBar := β ^ polyakEGLSCallExp β (L : ℝ) lam0 * lam0
    ‖polyakEGLSIter F β A νA lam0 0 x₀ (k + 1) - xStar‖ ^ 2 ≤
      (1 - 2 * (1 - A) * νA * μ / ((1 + A) ^ 2 * lamBar)) ^ (k + 1) * ‖x₀ - xStar‖ ^ 2 := by
  intro lamBar
  have hlamBar : 0 < lamBar := by dsimp only [lamBar]; positivity
  have h1A : 0 < 1 + A := by linarith
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  set r := 1 - 2 * (1 - A) * νA * μ / ((1 + A) ^ 2 * lamBar)
  have hstep : ∀ j : ℕ, ‖polyakEGLSIter F β A νA lam0 0 x₀ (j + 1) - xStar‖ ^ 2 ≤
      r * ‖polyakEGLSIter F β A νA lam0 0 x₀ j - xStar‖ ^ 2 := fun j ↦ by
    rw [polyakEGLSIter_succ]
    have h1 := polyakEG_strongMonotone_step_le hstrong hμ hxStar hA0 hA1
      (polyakEGLSGamma_pos x₀ hβ hνA hlam0 le_rfl j)
      (polyakEGLS_satisfiesCriticalCond_of_lipschitzWith x₀ hF hβ hνA hνA_le hlam0 le_rfl j)
    have hmul : 2 * (1 - A) * νA * μ / ((1 + A) ^ 2 * lamBar) ≤
        2 * (1 - A) * polyakEGLSGamma F β A νA lam0 0 x₀ j * μ / (1 + A) ^ 2 := by
      rw [show 2 * (1 - A) * νA * μ / ((1 + A) ^ 2 * lamBar) =
          2 * (1 - A) * (νA / lamBar) * μ / (1 + A) ^ 2 by field_simp [h1A.ne', hlamBar.ne']]
      gcongr; exact polyakEGLS_gamma_ge_of_lipschitzWith x₀ hF hβ hνA hνA_le hlam0 j
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hr : ∀ j : ℕ, polyakEGLSIter F β A νA lam0 0 x₀ j ≠ xStar → 0 ≤ r := fun j hne ↦
    nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (hstep j))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  suffices ∀ n : ℕ, ‖polyakEGLSIter F β A νA lam0 0 x₀ n - xStar‖ ^ 2 ≤ r ^ n * ‖x₀ - xStar‖ ^ 2
    from this (k + 1)
  intro n; induction n with
  | zero => simp
  | succ n ih =>
      by_cases hxn : polyakEGLSIter F β A νA lam0 0 x₀ n = xStar
      · rw [polyakEGLSIter_succ_of_eq_zero (hxn ▸ hxStar), hxn, sub_self, norm_zero,
          zero_pow two_ne_zero]
        by_cases hx0 : x₀ = xStar
        · rw [hx0, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
        · exact mul_nonneg (pow_nonneg (hr 0 hx0) _) (sq_nonneg _)
      · exact (hstep n).trans ((mul_le_mul_of_nonneg_left ih (hr n hxn)).trans_eq (by ring))

end L0L1AndLipschitzBounds

/-! ### 4. $(L, \nu)$-Hölder Complexity and Convergence -/

section HolderBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma rpow_neg_one_sub_div_le {ν ε r : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hε : 0 < ε) (hr : ε < r) : r ^ (-(1 - ν) / ν) ≤ ε ^ (-(1 - ν) / ν) := by
  have h1 := Real.rpow_le_rpow hε.le hr.le (div_pos (sub_pos.mpr hν1) hν0).le
  rw [show -(1 - ν) / ν = -((1 - ν) / ν) by ring, Real.rpow_neg (hε.trans hr).le,
    Real.rpow_neg hε.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hε _) h1

private lemma gamma_ge_of_lambda0_le_max {L ν : ℝ≥0} {β A νA lam0 ε l0 : ℝ}
    (hL : 0 < (L : ℝ)) (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hε : 0 < ε) (hl0_pos : 0 < l0)
    (hle : l0 ≤ max lam0
      ((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ)))) :
    min ((1 / (β - 1)) * (A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ε ^ ((1 - (ν : ℝ)) / (ν : ℝ)))
        (νA / lam0) ≤ νA / l0 := by
  have hβ1 : 0 < β - 1 := by linarith
  rcases le_max_iff.mp hle with h1 | h2
  · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hνA.le hl0_pos h1)
  · refine (min_le_left _ _).trans ?_
    have hd : 0 < (β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) *
        ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ)) := by positivity
    have heq : (1 / (β - 1)) * (A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ε ^ ((1 - (ν : ℝ)) / (ν : ℝ)) =
        νA / ((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) *
          ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ))) := by
      rw [eq_div_iff hd.ne']
      calc _ = ((β - 1) / (β - 1)) * νA *
            ((((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ))) *
              ((A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ε ^ ((1 - (ν : ℝ)) / (ν : ℝ)))) := by ring
        _ = νA := by rw [div_self hβ1.ne', holder_threshold_mul_eq hA hL hε]; ring
    exact heq ▸ div_le_div_of_nonneg_left hνA.le hl0_pos h2

private lemma nat_le_log_div_of_pow_mul_le_max {β lam0 X : ℝ} {n : ℕ}
    (hβ : 2 < β) (hlam0 : 0 < lam0) (h : (β - 1) ^ n * lam0 ≤ max lam0 X) :
    (n : ℝ) ≤ Real.log (max 1 (X / lam0)) / Real.log (β - 1) := by
  have hpow : (β - 1) ^ n ≤ max 1 (X / lam0) := by
    rcases le_max_iff.mp h with h1 | h2
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right ((le_div_iff₀ hlam0).mpr h2)
  have hlog := Real.log_le_log (pow_pos (by linarith) n) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by linarith))).mpr hlog

private lemma holder_rejected_mul_le_max {F : E → E} {L ν : ℝ≥0} {β A νA lam0 ε lPrev : ℝ} {x : E}
    (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν0 : 0 < (ν : ℝ)) (hν1 : (ν : ℝ) < 1)
    (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hε : 0 < ε) (hx : ε < ‖F x‖) (hl : 0 < lPrev)
    (hfail : ¬ SatisfiesCriticalCond F A (νA / lPrev) x) :
    (β - 1) * lPrev ≤ max lam0
      ((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ))) := by
  have hβ1 : 0 < β - 1 := by linarith
  have hne : F x ≠ 0 := norm_pos_iff.mp (hε.trans hx)
  have hlt : lPrev < νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ‖F x‖ ^ (-(1 - (ν : ℝ)) / (ν : ℝ)) := by
    by_contra hge; push Not at hge
    exact hfail (by simpa only [polyakEGLSGammaVal_apply, zero_mul, add_zero] using
      satisfiesCriticalCond_of_holderWith_lambda0 hF hL hν0 hA hνA hne hl le_rfl hge)
  exact (mul_le_mul_of_nonneg_left (hlt.le.trans (mul_le_mul_of_nonneg_left
    (rpow_neg_one_sub_div_le hν0 hν1 hε hx) (by positivity))) hβ1.le).trans
    ((by ring : (β - 1) * (νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) *
      ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ))) = _).trans_le (le_max_right _ _))

/-- Upper bound on $\lambda_k^0$ for the single-parameter ($\lambda_{-1}^1 = 0$) backtracking
variant on $(L, \nu)$-Hölder operators while $\varepsilon < \|F(x_j)\|$. -/
theorem polyakEGLSHolder_lambda0_le {F : E → E} {L ν : ℝ≥0} {β A νA lam0 ε : ℝ} {x₀ : E}
    (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν0 : 0 < (ν : ℝ)) (hν1 : (ν : ℝ) < 1)
    (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hlam0 : 0 < lam0) (hε : 0 < ε) (k : ℕ)
    (heps : ∀ j ≤ k, ε < ‖F (polyakEGLSHolderIter F β A νA lam0 x₀ j)‖) :
    polyakEGLSHolderLambda0 F β A νA lam0 x₀ k ≤
      max lam0
        ((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ))) := by
  have hβ1 : 0 < β - 1 := by linarith
  suffices ∀ j ≤ k + 1, (polyakEGLSHolderTraj F β A νA lam0 x₀ j).2.1 ≤
      max lam0 ((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ)))
    from this (k + 1) le_rfl
  intro j hj; induction j with
  | zero => exact le_max_left _ _
  | succ j ih =>
      have hFj_gt := heps j (Nat.le_of_succ_le_succ hj)
      have hFj_ne : F (polyakEGLSHolderTraj F β A νA lam0 x₀ j).1 ≠ 0 :=
        norm_pos_iff.mp (hε.trans hFj_gt)
      set st := polyakEGLSHolderTraj F β A νA lam0 x₀ j
      set c := polyakEGLSHolderFindCalls F β A νA st.1 st.2.1
      have hnext : (polyakEGLSHolderTraj F β A νA lam0 x₀ (j + 1)).2.1 =
          (β - 1) ^ c * st.2.1 := by dsimp only [polyakEGLSHolderTraj]; simp [hFj_ne, st, c]
      rw [hnext]
      cases hc : c with
      | zero => simpa using ih (Nat.le_of_succ_le hj)
      | succ m =>
          have hst_pos : 0 < st.2.1 := by rw [polyakEGLSHolderTraj_lambda0_eq]; positivity
          rw [pow_succ', mul_assoc]
          exact holder_rejected_mul_le_max hF hL hν0 hν1 hβ hA hνA hε hFj_gt (by positivity)
            (polyakEGLSHolderFindCalls_min (F := F) (β := β) (A := A) (νA := νA)
              (x := st.1) (l0 := st.2.1) (j := m) (by omega))

/-- Step-size lower bound for the single-parameter ($\lambda_{-1}^1 = 0$) backtracking variant on
$(L, \nu)$-Hölder operators while $\varepsilon < \|F(x_j)\|$. -/
theorem polyakEGLSHolder_gamma_ge {F : E → E} {L ν : ℝ≥0} {β A νA lam0 ε : ℝ} {x₀ : E}
    (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν0 : 0 < (ν : ℝ)) (hν1 : (ν : ℝ) < 1)
    (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hlam0 : 0 < lam0) (hε : 0 < ε) (k : ℕ)
    (heps : ∀ j ≤ k, ε < ‖F (polyakEGLSHolderIter F β A νA lam0 x₀ j)‖) :
    min ((1 / (β - 1)) * (A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ε ^ ((1 - (ν : ℝ)) / (ν : ℝ)))
        (νA / lam0) ≤ polyakEGLSHolderGamma F β A νA lam0 x₀ k := by
  have hβ1 : 0 < β - 1 := by linarith
  have hl0_pos : 0 < polyakEGLSHolderLambda0 F β A νA lam0 x₀ k := by
    rw [polyakEGLSHolderLambda0_eq_pow_mul]; positivity
  exact gamma_ge_of_lambda0_le_max hL hβ hA hνA hε hl0_pos
    (polyakEGLSHolder_lambda0_le hF hL hν0 hν1 hβ hA hνA hlam0 hε k heps)

/-- Logarithmic while-loop call bound for the single-parameter ($\lambda_{-1}^1 = 0$) backtracking
variant on $(L, \nu)$-Hölder operators. -/
theorem polyakEGLSHolder_totalCalls_le {F : E → E} {L ν : ℝ≥0} {β A νA lam0 ε : ℝ} {x₀ : E}
    (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν0 : 0 < (ν : ℝ)) (hν1 : (ν : ℝ) < 1)
    (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hlam0 : 0 < lam0) (hε : 0 < ε) (k : ℕ)
    (heps : ∀ j ≤ k, ε < ‖F (polyakEGLSHolderIter F β A νA lam0 x₀ j)‖) :
    (polyakEGLSHolderTotalCalls F β A νA lam0 x₀ k : ℝ) ≤
      Real.log (max 1 (((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) *
        ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ))) / lam0)) / Real.log (β - 1) := by
  have hlam := polyakEGLSHolder_lambda0_le hF hL hν0 hν1 hβ hA hνA hlam0 hε k heps
  rw [polyakEGLSHolderLambda0_eq_pow_mul] at hlam
  exact nat_le_log_div_of_pow_mul_le_max hβ hlam0 hlam

/-- Explicit $O(\log(1 / \varepsilon))$ call-count bound `[C + ((1 - ν) / (ν * log (β - 1))) *
log (1 / ε)]_+` for the single-parameter ($\lambda_{-1}^1 = 0$) backtracking variant. -/
theorem polyakEGLSHolder_totalCalls_le_linear_log {F : E → E} {L ν : ℝ≥0} {β A νA lam0 ε : ℝ}
    {x₀ : E} (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν0 : 0 < (ν : ℝ)) (hν1 : (ν : ℝ) < 1)
    (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hlam0 : 0 < lam0) (hε : 0 < ε) (k : ℕ)
    (heps : ∀ j ≤ k, ε < ‖F (polyakEGLSHolderIter F β A νA lam0 x₀ j)‖) :
    let C := Real.log (((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ))) / lam0) / Real.log (β - 1)
    (polyakEGLSHolderTotalCalls F β A νA lam0 x₀ k : ℝ) ≤
      max 0 (C + ((1 - (ν : ℝ)) / ((ν : ℝ) * Real.log (β - 1))) * Real.log (1 / ε)) := by
  intro C
  have hβ1 : 1 < β - 1 := by linarith
  have hlogβ : 0 < Real.log (β - 1) := Real.log_pos hβ1
  set P := ((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ))) / lam0
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  set Q := P * ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ))
  have hlogQ : Real.log Q / Real.log (β - 1) =
      C + ((1 - (ν : ℝ)) / ((ν : ℝ) * Real.log (β - 1))) * Real.log (1 / ε) := by
    have hlog_eps : Real.log (ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ))) =
        ((1 - (ν : ℝ)) / (ν : ℝ)) * Real.log (1 / ε) := by
      rw [Real.log_rpow hε, Real.log_div one_ne_zero hε.ne', Real.log_one, zero_sub]; ring
    rw [show Q = P * ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ)) from rfl,
      Real.log_mul hP_pos.ne' (Real.rpow_pos_of_pos hε _).ne', hlog_eps, add_div]
    dsimp only [C, P]; field_simp [hν0.ne', hlogβ.ne']
  have hmax : Real.log (max 1 Q) / Real.log (β - 1) = max 0 (Real.log Q / Real.log (β - 1)) := by
    rcases le_total 1 Q with h1Q | hQ1
    · rw [max_eq_right h1Q, max_eq_right (div_nonneg (Real.log_nonneg h1Q) hlogβ.le)]
    · rw [max_eq_left hQ1, Real.log_one, zero_div,
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by positivity) hQ1) hlogβ.le)]
  have hbound := polyakEGLSHolder_totalCalls_le hF hL hν0 hν1 hβ hA hνA hlam0 hε k heps
  rwa [show ((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) *
      ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ))) / lam0 = Q by dsimp only [Q, P]; ring,
    hmax, hlogQ] at hbound

private lemma holder_monotone_rate_from_gamma_ge {F : E → E} {L ν : ℝ≥0} {γ : ℕ → ℝ}
    {β A νA lam0 ε : ℝ} {x₀ xStar : E} (hmono : IsMonotoneOperator F) (hL : 0 < (L : ℝ))
    (hν0 : 0 < (ν : ℝ)) (hxStar : F xStar = 0) (hβ : 2 < β) (hA0 : 0 < A) (hA1 : A < 1)
    (hνA : 0 < νA) (hlam0 : 0 < lam0) (hε : 0 < ε) (K : ℕ) (hγ_pos : ∀ k ≤ K, 0 < γ k)
    (hcrit : ∀ k ≤ K, SatisfiesCriticalCond F A (γ k) (polyakEGIter F γ x₀ k))
    (heps : ∀ k ≤ K, ε < ‖F (polyakEGIter F γ x₀ k)‖)
    (hγ_ge : ∀ k ≤ K,
      min ((1 / (β - 1)) * (A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ε ^ ((1 - (ν : ℝ)) / (ν : ℝ)))
          (νA / lam0) ≤ γ k) :
    min (((A * ε / (L : ℝ)) ^ (1 / (ν : ℝ)) / (β - 1)) ^ 2) ((νA * ε / lam0) ^ 2) ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
  have hβ1 : 0 < β - 1 := by linarith
  refine (Finset.le_inf' Finset.nonempty_range_add_one _ fun k hk ↦ ?_).trans
    (polyakEG_min_iter_residual_sq_le hmono hxStar hA0 hA1 K hγ_pos hcrit)
  have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmul : min ((1 / (β - 1)) * (A / (L : ℝ)) ^ (1 / (ν : ℝ)) *
      ε ^ ((1 - (ν : ℝ)) / (ν : ℝ))) (νA / lam0) * ε ≤ γ k * ‖F (polyakEGIter F γ x₀ k)‖ :=
    (mul_le_mul_of_nonneg_right (hγ_ge k hkK) hε.le).trans
      (mul_le_mul_of_nonneg_left (heps k hkK).le (hγ_pos k hkK).le)
  have hrpow : (A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ε ^ ((1 - (ν : ℝ)) / (ν : ℝ)) * ε =
      (A * ε / (L : ℝ)) ^ (1 / (ν : ℝ)) := by
    calc _ = (A / (L : ℝ)) ^ (1 / (ν : ℝ)) * (ε ^ ((1 - (ν : ℝ)) / (ν : ℝ)) * ε ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
      _ = (A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ε ^ (1 / (ν : ℝ)) := by
            rw [← Real.rpow_add hε, show (1 - (ν : ℝ)) / (ν : ℝ) + 1 = 1 / (ν : ℝ) by
              field_simp [hν0.ne']; ring]
      _ = _ := by rw [← Real.mul_rpow (div_pos hA0 hL).le hε.le, div_mul_eq_mul_div]
  rw [min_mul_of_nonneg _ _ hε.le,
    show (1 / (β - 1)) * (A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ε ^ ((1 - (ν : ℝ)) / (ν : ℝ)) * ε =
      (A * ε / (L : ℝ)) ^ (1 / (ν : ℝ)) / (β - 1) by
        rw [mul_assoc, mul_assoc, ← mul_assoc ((A / (L : ℝ)) ^ (1 / (ν : ℝ))), hrpow]; ring,
    show (νA / lam0) * ε = νA * ε / lam0 by ring] at hmul
  rw [← mul_pow]
  rcases le_total ((A * ε / (L : ℝ)) ^ (1 / (ν : ℝ)) / (β - 1)) (νA * ε / lam0) with hle | hle
  · rw [min_eq_left hle] at hmul
    exact (min_le_left _ _).trans (pow_le_pow_left₀ (by positivity) hmul 2)
  · rw [min_eq_right hle] at hmul
    exact (min_le_right _ _).trans (pow_le_pow_left₀ (by positivity) hmul 2)

private lemma holder_rate_branch_le {L ν : ℝ≥0} {β A νA ε : ℝ} (hL : 0 < (L : ℝ))
    (hβ : 2 < β) (hA0 : 0 < A) (hA1 : A ≤ 1) (hνA : 0 < νA) (hνA_le : νA * Real.exp νA ≤ A)
    (hε : 0 < ε) :
    (νA * (A * ε / (L : ℝ)) ^ (1 / (ν : ℝ)) / (β - 1)) ^ 2 ≤
      ((A * ε / (L : ℝ)) ^ (1 / (ν : ℝ)) / (β - 1)) ^ 2 := by
  have hβ1 : 0 < β - 1 := by linarith
  have hνA1 : νA ≤ 1 := by nlinarith [Real.one_le_exp hνA.le]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hνA1) hβ1.le) 2

/-- Sharp monotone $(L, \nu)$-Hölder complexity inequality (without the extra $\nu_A < 1$ factor
in the first branch) for the single-parameter ($\lambda_{-1}^1 = 0$) variant. -/
theorem polyakEGLSHolder_monotone_rate_sharp {F : E → E} {L ν : ℝ≥0} {β A νA lam0 ε : ℝ}
    {x₀ xStar : E} (hmono : IsMonotoneOperator F) (hF : HolderWith L ν F) (hL : 0 < (L : ℝ))
    (hν0 : 0 < (ν : ℝ)) (hν1 : (ν : ℝ) < 1) (hxStar : F xStar = 0) (hβ : 2 < β) (hA0 : 0 < A)
    (hA1 : A < 1) (hνA : 0 < νA) (hlam0 : 0 < lam0) (hε : 0 < ε) (K : ℕ)
    (heps : ∀ k ≤ K, ε < ‖F (polyakEGLSHolderIter F β A νA lam0 x₀ k)‖) :
    min (((A * ε / (L : ℝ)) ^ (1 / (ν : ℝ)) / (β - 1)) ^ 2) ((νA * ε / lam0) ^ 2) ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) :=
  holder_monotone_rate_from_gamma_ge hmono hL hν0 hxStar hβ hA0 hA1 hνA hlam0 hε K
    (fun k _ ↦ polyakEGLSHolderGamma_pos hβ hνA hlam0 k)
    (fun k _ ↦ by
      rw [← polyakEGLSHolderIter_eq_polyakEGIter]
      exact polyakEGLSHolder_satisfiesCriticalCond_of_holderWith x₀ hF hL hν0 hβ hA0 hνA hlam0 k)
    (fun k hk ↦ by rw [← polyakEGLSHolderIter_eq_polyakEGIter]; exact heps k hk)
    (fun k hk ↦ polyakEGLSHolder_gamma_ge hF hL hν0 hν1 hβ hA0 hνA hlam0 hε k
      (fun j hj ↦ heps j (hj.trans hk)))

/-- Monotone $(L, \nu)$-Hölder complexity inequality with $\nu_A$ factor for the single-parameter
($\lambda_{-1}^1 = 0$) backtracking variant. -/
theorem polyakEGLSHolder_monotone_rate {F : E → E} {L ν : ℝ≥0} {β A νA lam0 ε : ℝ} {x₀ xStar : E}
    (hmono : IsMonotoneOperator F) (hF : HolderWith L ν F) (hL : 0 < (L : ℝ))
    (hν0 : 0 < (ν : ℝ)) (hν1 : (ν : ℝ) < 1) (hxStar : F xStar = 0) (hβ : 2 < β) (hA0 : 0 < A)
    (hA1 : A < 1) (hνA : 0 < νA) (hνA_le : νA * Real.exp νA ≤ A) (hlam0 : 0 < lam0) (hε : 0 < ε)
    (K : ℕ) (heps : ∀ k ≤ K, ε < ‖F (polyakEGLSHolderIter F β A νA lam0 x₀ k)‖) :
    min ((νA * (A * ε / (L : ℝ)) ^ (1 / (ν : ℝ)) / (β - 1)) ^ 2) ((νA * ε / lam0) ^ 2) ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) :=
  (min_le_min_right _ (holder_rate_branch_le (ν := ν) hL hβ hA0 hA1.le hνA hνA_le hε)).trans
    (polyakEGLSHolder_monotone_rate_sharp hmono hF hL hν0 hν1 hxStar hβ hA0 hA1 hνA hlam0 hε K heps)

/-! #### Alternating-Toggle `PolyakEG-LS` ($\lambda_{-1}^1 = 0$) Verification -/

/-- Upper bound on $\lambda_k^0$ for alternating-toggle `PolyakEG-LS` with $\lambda_{-1}^1 = 0$
on $(L, \nu)$-Hölder operators while $\varepsilon < \|F(x_j)\|$. -/
theorem polyakEGLS_holder_lambda0_le {F : E → E} {L ν : ℝ≥0} {β A νA lam0 ε : ℝ} {x₀ : E}
    (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν0 : 0 < (ν : ℝ)) (hν1 : (ν : ℝ) < 1)
    (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hlam0 : 0 < lam0) (hε : 0 < ε) (k : ℕ)
    (heps : ∀ j ≤ k, ε < ‖F (polyakEGLSIter F β A νA lam0 0 x₀ j)‖) :
    polyakEGLSLambda0 F β A νA lam0 0 x₀ k ≤
      max lam0
        ((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ))) := by
  have hβ1 : 1 < β - 1 := by linarith
  suffices ∀ j ≤ k + 1, (polyakEGLSTraj F β A νA lam0 0 x₀ j).2.1 ≤
      max lam0 ((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) * ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ)))
    from this (k + 1) le_rfl
  intro j hj; induction j with
  | zero => exact le_max_left _ _
  | succ j ih =>
      have hFj_gt := heps j (Nat.le_of_succ_le_succ hj)
      have hFj_ne : F (polyakEGLSTraj F β A νA lam0 0 x₀ j).1 ≠ 0 :=
        norm_pos_iff.mp (hε.trans hFj_gt)
      set st := polyakEGLSTraj F β A νA lam0 0 x₀ j
      obtain ⟨htog, hl0_inv, hl1_inv⟩ := polyakEGLSTraj_inv F A νA x₀ hβ hlam0 le_rfl j
      set c := polyakEGLSFindCalls F β A νA st.1 (st.2.1, st.2.2.1, st.2.2.2.1)
      have hnext : (polyakEGLSTraj F β A νA lam0 0 x₀ (j + 1)).2.1 =
          (polyakEGLSBacktrackIter β ‖F st.1‖ (st.2.1, st.2.2.1, st.2.2.2.1) c).1 := by
        dsimp only [polyakEGLSTraj]; simp [hFj_ne, st, c]
      rw [hnext]
      cases hc : c with
      | zero => simpa using ih (Nat.le_of_succ_le hj)
      | succ m =>
          have hmin := polyakEGLSFindCalls_min (F := F) (β := β) (A := A) (νA := νA)
            (x := st.1) (st := (st.2.1, st.2.2.1, st.2.2.2.1)) (j := m) (by omega)
          set stM := polyakEGLSBacktrackIter β ‖F st.1‖ (st.2.1, st.2.2.1, st.2.2.2.1) m
          have hinvM := backtrackIter_inv hβ (norm_nonneg (F st.1)) hlam0 le_rfl
            htog hl0_inv hl1_inv m
          have hstM0 : 0 < stM.1 := lt_of_lt_of_le (by positivity) hinvM.2.1.1
          have hstM1 : stM.2.1 = 0 := by linarith [hinvM.2.2.1, hinvM.2.2.2]
          have hfail : ¬ SatisfiesCriticalCond F A (νA / stM.1) st.1 := by
            simpa only [polyakEGLSGammaVal_apply, hstM1, zero_mul, add_zero] using hmin
          have hstep_le : (polyakEGLSBacktrackStep β ‖F st.1‖ stM).1 ≤ (β - 1) * stM.1 := by
            rcases stM with ⟨l0m, l1m, togm⟩; dsimp only at hstM0 hstM1
            cases togm
            · rw [polyakEGLSBacktrackStep_false, hstM1, zero_mul, add_zero, div_self hstM0.ne']
              linarith
            · rw [polyakEGLSBacktrackStep_true]; nlinarith
          rw [polyakEGLSBacktrackIter_succ]
          exact hstep_le.trans
            (holder_rejected_mul_le_max hF hL hν0 hν1 hβ hA hνA hε hFj_gt hstM0 hfail)

/-- Step-size lower bound for alternating-toggle `PolyakEG-LS` with $\lambda_{-1}^1 = 0$ on
$(L, \nu)$-Hölder operators while $\varepsilon < \|F(x_j)\|$. -/
theorem polyakEGLS_holder_gamma_ge {F : E → E} {L ν : ℝ≥0} {β A νA lam0 ε : ℝ} {x₀ : E}
    (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν0 : 0 < (ν : ℝ)) (hν1 : (ν : ℝ) < 1)
    (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hlam0 : 0 < lam0) (hε : 0 < ε) (k : ℕ)
    (heps : ∀ j ≤ k, ε < ‖F (polyakEGLSIter F β A νA lam0 0 x₀ j)‖) :
    min ((1 / (β - 1)) * (A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ε ^ ((1 - (ν : ℝ)) / (ν : ℝ)))
        (νA / lam0) ≤ polyakEGLSGamma F β A νA lam0 0 x₀ k := by
  rw [polyakEGLSGamma_eq, polyakEGLSGammaVal_apply, polyakEGLSLambda1_eq_zero_of_zero x₀ hβ hlam0 k,
    zero_mul, add_zero]
  exact gamma_ge_of_lambda0_le_max hL hβ hA hνA hε (polyakEGLSLambda0_pos x₀ hβ hlam0 le_rfl k)
    (polyakEGLS_holder_lambda0_le hF hL hν0 hν1 hβ hA hνA hlam0 hε k heps)

/-- Logarithmic while-loop call bound for alternating-toggle `PolyakEG-LS` with
$\lambda_{-1}^1 = 0$ on $(L, \nu)$-Hölder operators. -/
theorem polyakEGLS_holder_totalCalls_le {F : E → E} {L ν : ℝ≥0} {β A νA lam0 ε : ℝ} {x₀ : E}
    (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν0 : 0 < (ν : ℝ)) (hν1 : (ν : ℝ) < 1)
    (hβ : 2 < β) (hA : 0 < A) (hνA : 0 < νA) (hlam0 : 0 < lam0) (hε : 0 < ε) (k : ℕ)
    (heps : ∀ j ≤ k, ε < ‖F (polyakEGLSIter F β A νA lam0 0 x₀ j)‖) :
    (polyakEGLSTotalCalls F β A νA lam0 0 x₀ k : ℝ) ≤
      2 * (Real.log (max 1 (((β - 1) * νA * ((L : ℝ) / A) ^ (1 / (ν : ℝ)) *
        ε ^ (-(1 - (ν : ℝ)) / (ν : ℝ))) / lam0)) / Real.log (β - 1)) := by
  set T := polyakEGLSTotalCalls F β A νA lam0 0 x₀ k
  have hhalf := nat_le_log_div_of_pow_mul_le_max hβ hlam0
    ((polyakEGLSTraj_inv F A νA x₀ hβ hlam0 le_rfl (k + 1)).2.1.1.trans
      (polyakEGLS_holder_lambda0_le hF hL hν0 hν1 hβ hA hνA hlam0 hε k heps))
  have hT_le : (T : ℝ) ≤ 2 * (((T + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : T ≤ 2 * ((T + 1) / 2))
  exact hT_le.trans (mul_le_mul_of_nonneg_left hhalf zero_le_two)

/-- Monotone $(L, \nu)$-Hölder complexity inequality for alternating-toggle `PolyakEG-LS` with
$\lambda_{-1}^1 = 0$. -/
theorem polyakEGLS_holder_monotone_rate {F : E → E} {L ν : ℝ≥0} {β A νA lam0 ε : ℝ} {x₀ xStar : E}
    (hmono : IsMonotoneOperator F) (hF : HolderWith L ν F) (hL : 0 < (L : ℝ))
    (hν0 : 0 < (ν : ℝ)) (hν1 : (ν : ℝ) < 1) (hxStar : F xStar = 0) (hβ : 2 < β) (hA0 : 0 < A)
    (hA1 : A < 1) (hνA : 0 < νA) (hνA_le : νA * Real.exp νA ≤ A) (hlam0 : 0 < lam0) (hε : 0 < ε)
    (K : ℕ) (heps : ∀ k ≤ K, ε < ‖F (polyakEGLSIter F β A νA lam0 0 x₀ k)‖) :
    min ((νA * (A * ε / (L : ℝ)) ^ (1 / (ν : ℝ)) / (β - 1)) ^ 2) ((νA * ε / lam0) ^ 2) ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) :=
  (min_le_min_right _ (holder_rate_branch_le (ν := ν) hL hβ hA0 hA1.le hνA hνA_le hε)).trans <|
    holder_monotone_rate_from_gamma_ge hmono hL hν0 hxStar hβ hA0 hA1 hνA hlam0 hε K
      (fun k _ ↦ polyakEGLSGamma_pos x₀ hβ hνA hlam0 le_rfl k)
      (fun k _ ↦ by
        rw [← polyakEGLSIter_eq_polyakEGIter]
        exact polyakEGLS_satisfiesCriticalCond_of_holderWith x₀ hF hL hν0 hβ hA0 hνA hlam0 le_rfl k)
      (fun k hk ↦ by rw [← polyakEGLSIter_eq_polyakEGIter]; exact heps k hk)
      (fun k hk ↦ polyakEGLS_holder_gamma_ge hF hL hν0 hν1 hβ hA0 hνA hlam0 hε k
        (fun j hj ↦ heps j (hj.trans hk)))

end HolderBounds

end Papers.arxiv_2609_26581
