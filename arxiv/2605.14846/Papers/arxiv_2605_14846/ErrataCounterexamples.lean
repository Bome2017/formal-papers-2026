module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxiao Chen, Mark Cannon, "Successive
   convex optimization for transformer encoder model predictive control", arXiv:2605.14846,
   https://arxiv.org/abs/2605.14846v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14846.Stationarity

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Counterexample for Algorithm 1 Convergence vs. Stationarity (`root.tex`)

Provides a concrete Lean 4 counterexample documenting the remaining convergence-vs-stationarity
discrepancy in `arXiv:2605.14846v2` (`root.tex`, documented in
`Papers/arxiv_2605_14846/README.md` under `## Formalization Notes`):

- **Abstract, Section 5.4, and Section 6 (`\label{sec:converge}`, `root.tex` lines 51, 686, and
  816)**: the authors claim that Algorithm 1 converges to a locally optimal solution of the tracking
  control problem. In fact, `Stationarity.lean` establishes convergence of cluster points to
  first-order stationary points (`∇F(U*) = 0`), not necessarily local minimizers: starting at a
  strict local maximizer `U⁰ = 0` of the nonconvex TFE-MPC cost produces a constant Algorithm 1
  trajectory `Uᵏ = 0` whose convex majorizer has `fderiv = 0` and global minimum at `u = 0`,
  whereas `u = 0` is not a local minimizer of `F`.

## Main declarations

- `Papers.arxiv_2605_14846.siluDiffWeights`, `Papers.arxiv_2605_14846.xpSilu`,
  `Papers.arxiv_2605_14846.siluBranch`, `Papers.arxiv_2605_14846.siluDiffWeights_predict`,
  `Papers.arxiv_2605_14846.siluYRef`, `Papers.arxiv_2605_14846.siluLam`,
  `Papers.arxiv_2605_14846.isMinOn_siluSubproblem_singletonIterate`,
  `Papers.arxiv_2605_14846.siluConstTrajectory`,
  `Papers.arxiv_2605_14846.errata_stationary_not_localMin`: concrete `TfeWeights 2 1 1` instance
  and constant Algorithm 1 `CcpTrajectory` fixed at `u = 0`, where both `mpcCost` and the tight
  convex majorizer have `fderiv = 0` (with global majorizer minimum at `u = 0`), yet `u = 0` is not
  a local minimizer of `mpcCost`.

## Source correspondence

- `arXiv:2605.14846v2`, `root.tex` lines 51 (abstract), 686 (Section 5.4), and 816 (Section 6).

## Formalization Notes

None (this module formalizes the counterexample documented under `## Formalization Notes` in
`Papers/arxiv_2605_14846/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2605_14846

open Finset Filter Matrix Topology
open scoped InnerProductSpace

section ErrataCounterexamples

/-- Symmetric `TfeWeights 2 1 1` instance producing a smooth even predictor `Y(-u) = Y(u)` whose
tracking objective `F(u) = (Y(u) - Y(0) - 1)² + λ u²` has a strict local maximizer at `u = 0`. -/
def siluDiffWeights : TfeWeights 2 1 1 where
  em1 := ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, 0⟩
  em2 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
  attn :=
    ⟨⟨Matrix.of fun _ _ ↦ 1, 0⟩, ⟨Matrix.of fun _ _ ↦ 1, 0⟩, ⟨Matrix.of fun _ _ ↦ 1, 0⟩⟩
  wL1 := fun _ ↦ 1
  bL1 := 0
  readout2 := ⟨Matrix.of fun _ j ↦ ![1, -1, 0] j, 0⟩

/-- Past window `Xp ∈ ℝ^{2 × 2}` with opposite signs in the two rows. -/
def xpSilu : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else -1) else 0

/-- Rational exponential branch `(e - e⁻¹ + t eᵗ) / (e + e⁻¹ + eᵗ)`. -/
noncomputable def siluBranch (t : ℝ) : ℝ :=
  (Real.exp 1 - Real.exp (-1) + t * Real.exp t) / (Real.exp 1 + Real.exp (-1) + Real.exp t)

/-- Closed-form forward prediction of `siluDiffWeights` on `xpSilu`:
`tfePredict siluDiffWeights xpSilu u 0 = 2 + siluBranch (u 0) + siluBranch (-u 0)`. -/
theorem siluDiffWeights_predict (u : Vec 1) :
    tfePredict siluDiffWeights xpSilu u 0 = 2 + siluBranch (u 0) + siluBranch (-(u 0)) := by
  have hwEm1 : siluDiffWeights.wEm1 = Matrix.of fun _ j ↦ if j = 0 then 1 else 0 := rfl
  have hbEm1 : siluDiffWeights.bEm1 = 0 := rfl
  have hwEm2 : siluDiffWeights.wEm2 = Matrix.of fun _ _ ↦ 1 := rfl
  have hbEm2 : siluDiffWeights.bEm2 = 0 := rfl
  have hwQ : siluDiffWeights.wQ = Matrix.of fun _ _ ↦ 1 := rfl
  have hbQ : siluDiffWeights.bQ = 0 := rfl
  have hwK : siluDiffWeights.wK = Matrix.of fun _ _ ↦ 1 := rfl
  have hbK : siluDiffWeights.bK = 0 := rfl
  have hwV : siluDiffWeights.wV = Matrix.of fun _ _ ↦ 1 := rfl
  have hbV : siluDiffWeights.bV = 0 := rfl
  have hwL1 : siluDiffWeights.wL1 = fun _ ↦ 1 := rfl
  have hbL1 : siluDiffWeights.bL1 = 0 := rfl
  have hwL2 : siluDiffWeights.wL2 = Matrix.of fun _ j ↦ ![1, -1, 0] j := rfl
  have hbL2 : siluDiffWeights.bL2 = 0 := rfl
  have hz : ∀ r : Fin (2 + 1),
      embedZ1 siluDiffWeights xpSilu u r 0 = ![1, -1, u 0] r := by
    intro r
    fin_cases r
    · exact (embedZ1_castAdd siluDiffWeights xpSilu u 0 0).trans
        (by rw [hwEm1, hbEm1]; simp [xpSilu, Matrix.mul_apply])
    · exact (embedZ1_castAdd siluDiffWeights xpSilu u 1 0).trans
        (by rw [hwEm1, hbEm1]; simp [xpSilu, Matrix.mul_apply])
    · exact (embedZ1_natAdd siluDiffWeights xpSilu u 0 0).trans
        (by rw [hwEm2, hbEm2]; simp)
  have hp : ∀ i j : Fin (2 + 1),
      attnLogits siluDiffWeights (embedZ1 siluDiffWeights xpSilu u) i j =
        ![1, -1, u 0] i * ![1, -1, u 0] j := by
    intro i j
    rw [attnLogits_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, queryRow_apply, keyRow_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    simp_rw [hz]
    rw [hwQ, hbQ, hwK, hbK]
    simp only [Matrix.of_apply, Pi.zero_apply, add_zero, mul_one]
    ring
  have hv : valueCol siluDiffWeights (embedZ1 siluDiffWeights xpSilu u) 0 =
      WithLp.toLp 2 (fun r : Fin (2 + 1) ↦ ![1, -1, u 0] r) := by
    ext r
    simp only [valueCol_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp_rw [hz]
    rw [hwV, hbV]
    simp
  have hv2 : (![1, -1, u 0] : Fin 3 → ℝ) 2 = u 0 := rfl
  have hd0 : 0 < Real.exp 1 + Real.exp (-1) + Real.exp (u 0) := by positivity
  have hd1 : 0 < Real.exp 1 + Real.exp (-1) + Real.exp (-(u 0)) := by positivity
  have hsum3 : ∀ f : Fin (2 + 1) → ℝ, ∑ x : Fin (2 + 1), f x = f 0 + f 1 + f 2 :=
    fun f ↦ Fin.sum_univ_three f
  have hr0 :
      attnOutput siluDiffWeights
        (rowSoftmax (attnLogits siluDiffWeights (embedZ1 siluDiffWeights xpSilu u)))
        (embedZ1 siluDiffWeights xpSilu u) 0 0 = siluBranch (u 0) := by
    rw [attnOutput_apply, hv, PiLp.inner_apply, hsum3]
    simp only [RCLike.inner_apply, conj_trivial, matRow_apply, rowSoftmax_apply,
      Finset.softmax_apply, hp, hsum3, Matrix.cons_val_zero, Matrix.cons_val_one, hv2, one_mul,
      neg_mul, siluBranch]
    field_simp [hd0.ne']
    ring
  have hr1 :
      attnOutput siluDiffWeights
        (rowSoftmax (attnLogits siluDiffWeights (embedZ1 siluDiffWeights xpSilu u)))
        (embedZ1 siluDiffWeights xpSilu u) 1 0 = -siluBranch (-(u 0)) := by
    rw [attnOutput_apply, hv, PiLp.inner_apply, hsum3]
    simp only [RCLike.inner_apply, conj_trivial, matRow_apply, rowSoftmax_apply,
      Finset.softmax_apply, hp, hsum3, Matrix.cons_val_zero, Matrix.cons_val_one, hv2, one_mul,
      neg_mul, neg_neg, siluBranch]
    have hden : Real.exp (-1) + Real.exp 1 + Real.exp (-(u 0)) =
        Real.exp 1 + Real.exp (-1) + Real.exp (-(u 0)) := by ring
    rw [hden]
    field_simp [hd1.ne']
    ring
  have hv2_zero : (![1, -1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have hY : readoutY siluDiffWeights (embedZ1 siluDiffWeights xpSilu u)
      (scaledAttnScore siluDiffWeights (embedZ1 siluDiffWeights xpSilu u)) 0 =
      (embedZ1 siluDiffWeights xpSilu u 0 0 +
        scaledAttnScore siluDiffWeights (embedZ1 siluDiffWeights xpSilu u) 0 0) -
      (embedZ1 siluDiffWeights xpSilu u 1 0 +
        scaledAttnScore siluDiffWeights (embedZ1 siluDiffWeights xpSilu u) 1 0) := by
    rw [readoutY_def, hwL2, hbL2, hwL1, hbL1]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      Pi.zero_apply, add_zero, mul_one]
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv2_zero]
    ring
  rw [tfePredict_def, hY, scaledAttnScore_def, Nat.cast_one, Real.sqrt_one, inv_one, one_smul,
    hz 0, hz 1, hr0, hr1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma siluBranch_symm_sub_two_zero (t : ℝ) :
    let a := Real.exp 1 + Real.exp (-1)
    let b := Real.exp 1 - Real.exp (-1)
    let s := a + 1
    siluBranch t + siluBranch (-t) - 2 * siluBranch 0 =
      (s * a * (t * (Real.exp t - Real.exp (-t))) -
        (a - 1) * b * (Real.exp t + Real.exp (-t) - 2)) /
      (s * (s ^ 2 + a * (Real.exp t + Real.exp (-t) - 2))) := by
  intro a b s
  have hs_pos : 0 < s := by positivity
  have hdt : 0 < a + Real.exp t := by positivity
  have hdn : 0 < a + Real.exp (-t) := by positivity
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod : (a + Real.exp t) * (a + Real.exp (-t)) =
      s ^ 2 + a * (Real.exp t + Real.exp (-t) - 2) := by
    dsimp only [s]
    linear_combination hexp
  have hprod_pos : 0 < s ^ 2 + a * (Real.exp t + Real.exp (-t) - 2) := by
    rw [← hprod]
    positivity
  have hsb0 : siluBranch 0 = b / s := by
    simp only [siluBranch, zero_mul, add_zero, Real.exp_zero, a, b, s]
  rw [siluBranch, siluBranch, hsb0]
  change (b + t * Real.exp t) / (a + Real.exp t) +
      (b + -t * Real.exp (-t)) / (a + Real.exp (-t)) - 2 * (b / s) = _
  have h1 : (b + t * Real.exp t) / (a + Real.exp t) +
      (b + -t * Real.exp (-t)) / (a + Real.exp (-t)) =
      ((b + t * Real.exp t) * (a + Real.exp (-t)) +
        (b + -t * Real.exp (-t)) * (a + Real.exp t)) /
        (s ^ 2 + a * (Real.exp t + Real.exp (-t) - 2)) := by
    rw [← hprod, div_add_div _ _ hdt.ne' hdn.ne']
    congr 1
    ring
  rw [h1, mul_div_assoc', div_sub_div _ _ hprod_pos.ne' hs_pos.ne']
  congr 1
  · dsimp only [s, a, b]
    ring
  · ring

private lemma exp_sub_exp_neg_mul_ge {t : ℝ} :
    2 * t ^ 2 ≤ t * (Real.exp t - Real.exp (-t)) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 2 * x ^ 2 ≤ x * (Real.exp x - Real.exp (-x)) := by
    intro x hx
    have h6 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have hs := Real.sum_le_exp_of_nonneg hx 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one] at hs
      linarith
    have h7 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
      have hp : 0 < 1 + x + x ^ 2 / 2 := by positivity
      have hm := mul_le_mul_of_nonneg_left h6 (Real.exp_nonneg (-x))
      rw [mul_comm (Real.exp (-x)) (Real.exp x), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero] at hm
      have hdiv : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := (le_div_iff₀ hp).mpr (by linarith)
      have hrat : 1 / (1 + x + x ^ 2 / 2) ≤ 1 - x + x ^ 2 / 2 := by
        rw [div_le_iff₀ hp]
        nlinarith [sq_nonneg (x ^ 2)]
      exact hdiv.trans hrat
    have hdiff : 2 * x ≤ Real.exp x - Real.exp (-x) := by linarith
    nlinarith
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have h := hnonneg (-t) (neg_nonneg.mpr ht)
    simp only [neg_sq, neg_neg] at h
    linarith

private lemma exp_add_exp_neg_sub_two_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    Real.exp t + Real.exp (-t) - 2 ≤ 4 * t ^ 2 := by
  have ht1 : t ≤ 1 / 2 := (abs_le.mp ht).2
  have ht2 : -t ≤ 1 / 2 := by linarith [(abs_le.mp ht).1]
  have h1 : Real.exp t ≤ 1 + t + 2 * t ^ 2 := by
    have hneg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hpos : 0 < 1 - t := by linarith
    have hinv : Real.exp t ≤ 1 / (1 - t) := by
      rw [le_div_iff₀ hpos]
      have hm := mul_le_mul_of_nonneg_left hneg (Real.exp_nonneg t)
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have hrat : 1 / (1 - t) ≤ 1 + t + 2 * t ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg t]
    exact hinv.trans hrat
  have h2 : Real.exp (-t) ≤ 1 + (-t) + 2 * (-t) ^ 2 := by
    have hneg : 1 - (-t) ≤ Real.exp (-(-t)) := by linarith [Real.add_one_le_exp (-(-t))]
    have hpos : 0 < 1 - (-t) := by linarith
    have hinv : Real.exp (-t) ≤ 1 / (1 - (-t)) := by
      rw [le_div_iff₀ hpos]
      have hm := mul_le_mul_of_nonneg_left hneg (Real.exp_nonneg (-t))
      have hexp : Real.exp (-t) * Real.exp (-(-t)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have hrat : 1 / (1 - (-t)) ≤ 1 + (-t) + 2 * (-t) ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg t]
    exact hinv.trans hrat
  linarith [show (-t) ^ 2 = t ^ 2 by ring]

private lemma siluBranch_symm_bounds {t : ℝ} (ht : |t| ≤ 1 / 2) :
    (1 / 50 : ℝ) * t ^ 2 ≤ siluBranch t + siluBranch (-t) - 2 * siluBranch 0 ∧
      siluBranch t + siluBranch (-t) - 2 * siluBranch 0 ≤ 1 := by
  set a := Real.exp 1 + Real.exp (-1)
  set b := Real.exp 1 - Real.exp (-1)
  set s := a + 1
  have hexp_inv : 1 / 3 < Real.exp (-1) ∧ Real.exp (-1) < 2 / 5 := by
    have he1 := Real.exp_one_gt_d9
    have he2 := Real.exp_one_lt_d9
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact ⟨by nlinarith, by nlinarith⟩
  have ha : 3 < a ∧ a < 32 / 10 := by
    have he1 := Real.exp_one_gt_d9
    have he2 := Real.exp_one_lt_d9
    dsimp only [a]
    exact ⟨by linarith, by linarith⟩
  have hb : 2 < b ∧ b < 24 / 10 := by
    have he1 := Real.exp_one_gt_d9
    have he2 := Real.exp_one_lt_d9
    dsimp only [b]
    exact ⟨by linarith, by linarith⟩
  have hexp_ge : 2 * t ^ 2 ≤ t * (Real.exp t - Real.exp (-t)) := exp_sub_exp_neg_mul_ge
  have hexp_le : Real.exp t + Real.exp (-t) - 2 ≤ 4 * t ^ 2 := exp_add_exp_neg_sub_two_le ht
  have hexp_nn : 0 ≤ Real.exp t + Real.exp (-t) - 2 := by
    linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have ha_pos : 0 < a := by linarith
  have hnum_ge : 2 * t ^ 2 ≤
      s * a * (t * (Real.exp t - Real.exp (-t))) -
        (a - 1) * b * (Real.exp t + Real.exp (-t) - 2) := by
    have h1 : s * a * (2 * t ^ 2) ≤ s * a * (t * (Real.exp t - Real.exp (-t))) :=
      mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    have h2 : (a - 1) * b * (Real.exp t + Real.exp (-t) - 2) ≤ (a - 1) * b * (4 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_le (by
        have : 0 < a - 1 := by linarith
        have : 0 < b := by linarith
        positivity)
    have hcoeff : 2 ≤ 2 * (s * a) - 4 * ((a - 1) * b) := by
      dsimp only [s]
      nlinarith
    nlinarith [sq_nonneg t]
  have hden_pos : 0 < s * (s ^ 2 + a * (Real.exp t + Real.exp (-t) - 2)) := by positivity
  have hden_le : s * (s ^ 2 + a * (Real.exp t + Real.exp (-t) - 2)) ≤ 100 := by
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ht]
    dsimp only [s]
    nlinarith
  rw [siluBranch_symm_sub_two_zero t]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden_pos]
    nlinarith [sq_nonneg t]
  · rw [div_le_one hden_pos]
    have hdiff_le : t * (Real.exp t - Real.exp (-t)) ≤ 2 := by
      have ht_half : t ≤ 1 / 2 := (abs_le.mp ht).2
      have ht_neg : -1 / 2 ≤ t := by linarith [(abs_le.mp ht).1]
      have he1 : Real.exp t ≤ 3 := by
        linarith [Real.exp_one_lt_d9, Real.exp_le_exp.mpr (by linarith : t ≤ 1)]
      have he2 : Real.exp (-t) ≤ 3 := by
        linarith [Real.exp_one_lt_d9, Real.exp_le_exp.mpr (by linarith : -t ≤ 1)]
      have he1_nn : 0 ≤ Real.exp t := Real.exp_nonneg _
      have he2_nn : 0 ≤ Real.exp (-t) := Real.exp_nonneg _
      nlinarith
    have hsub_nn : 0 ≤ (a - 1) * b * (Real.exp t + Real.exp (-t) - 2) := by
      have : 0 < a - 1 := by linarith
      have : 0 < b := by linarith
      positivity
    dsimp only [s]
    nlinarith

private lemma ccpSubCost_tightIterate_self {w p d_k : ℕ} (θ : TfeWeights w p d_k)
    (Xp : Matrix (Fin w) (Fin 2) ℝ) (yRef : Vec p) (uPrev lam : ℝ) (uStar : Vec p) :
    ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp uStar uStar) =
      mpcCost θ Xp yRef uPrev lam uStar := by
  refine le_antisymm ?_ ?_
  · have hle := ccpSubCost_tightIterate_le (yRef := yRef) (uPrev := uPrev) (lam := lam)
      (singletonIterate_feasible θ Xp uStar)
    simpa only [ccpU_singletonIterate, ccpSubCost_singletonIterate] using hle
  · simpa only [ccpU_tightIterate] using
      (tightIterate_feasible θ Xp uStar uStar).mpcCost_le_ccpSubCost (yRef := yRef)
        (uPrev := uPrev) (lam := lam)

private lemma convexOn_univ_ccpSubCost_tightIterate {w p d_k : ℕ} (θ : TfeWeights w p d_k)
    (Xp : Matrix (Fin w) (Fin 2) ℝ) (yRef : Vec p) (uPrev : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (uStar : Vec p) :
    ConvexOn ℝ Set.univ
      (fun u : Vec p ↦ ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp uStar u)) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  have hd₁ := tightIterate_feasible θ Xp uStar u₁
  have hd₂ := tightIterate_feasible θ Xp uStar u₂
  have hd_comb := convex_isCcpFeasible θ Xp uStar hd₁ hd₂ ha hb hab
  have htight := ccpSubCost_tightIterate_le (yRef := yRef) (uPrev := uPrev) (lam := lam) hd_comb
  have hcu : ccpU (a • tightIterate θ Xp uStar u₁ + b • tightIterate θ Xp uStar u₂) =
      a • u₁ + b • u₂ := rfl
  rw [hcu] at htight
  have hsc := ccpSubCost_convex_strong (yRef := yRef) (uPrev := uPrev) (lam := lam)
    hd₁ hd₂ ha hb hab
  have hpen : 0 ≤ lam * a * b *
      ‖deltaU uPrev (ccpU (tightIterate θ Xp uStar u₁)) -
        deltaU uPrev (ccpU (tightIterate θ Xp uStar u₂))‖ ^ 2 := by positivity
  simp only [smul_eq_mul]
  exact htight.trans (by linarith)

private lemma hasFDerivAt_ccpSubCost_tightIterate_self {w p d_k : ℕ} (θ : TfeWeights w p d_k)
    (Xp : Matrix (Fin w) (Fin 2) ℝ) (yRef : Vec p) (uPrev lam : ℝ) {uStar : Vec p}
    (hdiff : DifferentiableAt ℝ (mpcCost θ Xp yRef uPrev lam) uStar) :
    HasFDerivAt (fun u : Vec p ↦ ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp uStar u))
      (fderiv ℝ (mpcCost θ Xp yRef uPrev lam) uStar) uStar := by
  set F : Vec p → ℝ := mpcCost θ Xp yRef uPrev lam
  set g : Vec p → ℝ := fun u ↦ ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp uStar u)
  set h : Vec p → ℝ := fun u ↦ g u - F u
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_ccpSubCost_tightIterate_sub_mpcCost_le_sq θ Xp yRef uPrev lam uStar
  have hh_star : h uStar = 0 := by
    dsimp only [h, g, F]
    rw [ccpSubCost_tightIterate_self, sub_self]
  have hh_nonneg : ∀ u : Vec p, 0 ≤ h u := fun u ↦
    sub_nonneg.mpr (tightIterate_feasible θ Xp uStar u).mpcCost_le_ccpSubCost
  have hh_deriv : HasFDerivAt h (0 : Vec p →L[ℝ] ℝ) uStar := by
    rw [hasFDerivAt_iff_tendsto]
    have hupper : Tendsto (fun u : Vec p ↦ C * ‖u - uStar‖) (nhds uStar) (nhds 0) := by
      have hcont : Continuous (fun u : Vec p ↦ C * ‖u - uStar‖) :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      simpa only [sub_self, norm_zero, mul_zero] using hcont.tendsto uStar
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun u ↦ by positivity) ?_
    filter_upwards [Metric.ball_mem_nhds uStar zero_lt_one] with u hu
    simp only [hh_star, sub_zero, zero_apply, Real.norm_eq_abs, abs_of_nonneg (hh_nonneg u)]
    by_cases hn : ‖u - uStar‖ = 0
    · simp [hn]
    · have hn_pos : 0 < ‖u - uStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      calc
        ‖u - uStar‖⁻¹ * h u ≤ ‖u - uStar‖⁻¹ * (C * ‖u - uStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hC u hu) (inv_nonneg.mpr hn_pos.le)
        _ = C * ‖u - uStar‖ := by field_simp [hn]
  have hsum : F + h = g := by
    ext u; dsimp only [Pi.add_apply, h]; ring
  simpa only [hsum, add_zero] using hdiff.hasFDerivAt.add hh_deriv

private lemma isMinOn_univ_of_convexOn_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {uStar : E} (hg_cvx : ConvexOn ℝ Set.univ g)
    (hg_deriv : HasFDerivAt g (0 : E →L[ℝ] ℝ) uStar) :
    IsMinOn g Set.univ uStar := by
  rw [isMinOn_iff]
  intro u _
  by_cases hu : u = uStar
  · subst hu; exact le_rfl
  · have hn_pos : 0 < ‖u - uStar‖ := norm_sub_pos_iff.mpr hu
    let γ : ℝ → E := fun t ↦ uStar + t • (u - uStar)
    have hγ_tendsto : Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds uStar) := by
      have hcont : Continuous γ :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0 : γ 0 = uStar := by simp [γ]
      rw [← h0]
      exact hcont.continuousWithinAt.tendsto
    have hlim :
        Tendsto (fun t : ℝ ↦
          ‖γ t - uStar‖⁻¹ * ‖g (γ t) - g uStar - (0 : E →L[ℝ] ℝ) (γ t - uStar)‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (hasFDerivAt_iff_tendsto.mp hg_deriv).comp hγ_tendsto
    have hle : (g uStar - g u) / ‖u - uStar‖ ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : γ t = (1 - t) • uStar + t • u := by
        dsimp only [γ]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hcvx := hg_cvx.2 (Set.mem_univ uStar) (Set.mem_univ u)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [← hcomb] at hcvx
      simp only [smul_eq_mul] at hcvx
      have hdiff : g uStar - g (γ t) ≤ |g (γ t) - g uStar| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      have hstep : t * (g uStar - g u) ≤ |g (γ t) - g uStar| := by linarith
      have hnorm_γ : ‖γ t - uStar‖ = t * ‖u - uStar‖ := by
        dsimp only [γ]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      simp only [zero_apply, sub_zero, Real.norm_eq_abs, hnorm_γ]
      have ht_ne : t ≠ 0 := ht.1.ne'
      have hn_ne : ‖u - uStar‖ ≠ 0 := hn_pos.ne'
      calc
        (g uStar - g u) / ‖u - uStar‖
          = (t * ‖u - uStar‖)⁻¹ * (t * (g uStar - g u)) := by field_simp [ht_ne, hn_ne]
        _ ≤ (t * ‖u - uStar‖)⁻¹ * |g (γ t) - g uStar| :=
          mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (mul_nonneg ht.1.le hn_pos.le))
    have hnum_le : g uStar - g u ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_right hle hn_pos.le
      rwa [div_mul_cancel₀ _ hn_pos.ne', zero_mul] at hm
    exact sub_nonpos.mp hnum_le

/-- Reference output `yRef = ![Y(0) + 1]` for the symmetric `siluDiffWeights` counterexample. -/
noncomputable def siluYRef : Vec 1 :=
  WithLp.toLp 2 (fun _ ↦ tfePredict siluDiffWeights xpSilu 0 0 + 1)

/-- Control penalty weight `λ = 1 / 500 > 0` for the `siluDiffWeights` counterexample. -/
noncomputable def siluLam : ℝ := 1 / 500

private lemma siluMpcCost_fderiv_zero_and_not_localMin :
    DifferentiableAt ℝ (mpcCost siluDiffWeights xpSilu siluYRef 0 siluLam) 0 ∧
      fderiv ℝ (mpcCost siluDiffWeights xpSilu siluYRef 0 siluLam) 0 = 0 ∧
      ¬ IsLocalMin (mpcCost siluDiffWeights xpSilu siluYRef 0 siluLam) 0 := by
  set F : Vec 1 → ℝ := mpcCost siluDiffWeights xpSilu siluYRef 0 siluLam
  have hF_eval : ∀ u : Vec 1,
      F u = (siluBranch (u 0) + siluBranch (-(u 0)) - 2 * siluBranch 0 - 1) ^ 2 +
        siluLam * (u 0) ^ 2 := by
    intro u
    dsimp only [F]
    rw [mpcCost_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton]
    simp only [PiLp.sub_apply, siluDiffWeights_predict, siluYRef, PiLp.zero_apply, neg_zero,
      Real.norm_eq_abs, sq_abs]
    have hdu : deltaU 0 u 0 = u 0 := by
      rw [deltaU_def]
      simp
    rw [hdu]
    ring
  have hF_even : ∀ u : Vec 1, F (-u) = F u := by
    intro u
    rw [hF_eval (-u), hF_eval u]
    simp only [PiLp.neg_apply, neg_neg, neg_sq]
    ring
  have hF_diff : DifferentiableAt ℝ F 0 := by
    have hsb_diff : Differentiable ℝ siluBranch := by
      unfold siluBranch
      refine Differentiable.div ?_ ?_ (fun x ↦ by positivity)
      · exact (differentiable_const _).add (differentiable_id.mul Real.differentiable_exp)
      · exact (differentiable_const _).add Real.differentiable_exp
    have hcoord : Differentiable ℝ (fun u : Vec 1 ↦ u 0) :=
      (EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).differentiable
    have hfun : F = fun u : Vec 1 ↦
        (siluBranch (u 0) + siluBranch (-(u 0)) - 2 * siluBranch 0 - 1) ^ 2 +
          siluLam * (u 0) ^ 2 :=
      funext hF_eval
    rw [hfun]
    refine Differentiable.differentiableAt ?_
    refine (((((hsb_diff.comp hcoord).add (hsb_diff.comp hcoord.neg)).sub
      (differentiable_const _)).sub (differentiable_const _)).pow 2).add ?_
    exact (differentiable_const _).mul (hcoord.pow 2)
  refine ⟨hF_diff, ?_, ?_⟩
  · have hd0 : HasFDerivAt F (fderiv ℝ F 0) 0 := hF_diff.hasFDerivAt
    have hd0' : HasFDerivAt F (fderiv ℝ F 0) (-(0 : Vec 1)) := by
      simpa only [neg_zero] using hd0
    have hd_neg : HasFDerivAt (fun u : Vec 1 ↦ F (-u))
        ((fderiv ℝ F 0).comp (-(ContinuousLinearMap.id ℝ (Vec 1)))) 0 :=
      hd0'.comp (0 : Vec 1) ((hasFDerivAt_id (0 : Vec 1)).neg)
    have heq_fn : (fun u : Vec 1 ↦ F (-u)) = F := funext hF_even
    rw [heq_fn] at hd_neg
    have hclm := hd0.unique hd_neg
    ext v
    have hv := DFunLike.congr_fun hclm v
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
      map_neg] at hv
    rw [zero_apply]
    linarith only [hv]
  · intro hloc
    dsimp only [IsLocalMin, IsMinFilter] at hloc
    rw [Filter.eventually_iff_exists_mem] at hloc
    obtain ⟨U, hU_mem, hU_min⟩ := hloc
    rw [Metric.mem_nhds_iff] at hU_mem
    obtain ⟨δ, hδ_pos, hball⟩ := hU_mem
    let t : ℝ := min (1 / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
    have ht_le_half : |t| ≤ 1 / 2 := by
      rw [abs_of_pos ht_pos]
      exact min_le_left _ _
    let u : Vec 1 := WithLp.toLp 2 (fun _ ↦ t)
    have hu_mem : u ∈ Metric.ball (0 : Vec 1) δ := by
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq ht_pos.le]
      dsimp only [u, t]
      linarith only [min_le_right (1 / 2) (δ / 2), hδ_pos]
    have hle : F 0 ≤ F u := hU_min u (hball hu_mem)
    have hF0 : F 0 = 1 := by
      rw [hF_eval 0]
      simp only [PiLp.zero_apply, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero]
      ring
    obtain ⟨hφ_ge, hφ_le_one⟩ := siluBranch_symm_bounds ht_le_half
    set φ := siluBranch t + siluBranch (-t) - 2 * siluBranch 0
    have hφ_pos : 0 < φ := by nlinarith [sq_pos_of_pos ht_pos]
    have hFu : F u = (1 - φ) ^ 2 + siluLam * t ^ 2 := by
      rw [hF_eval u]
      have hu0 : u 0 = t := rfl
      rw [hu0]
      dsimp only [φ]
      ring
    rw [hF0, hFu] at hle
    dsimp only [siluLam] at hle
    nlinarith [sq_pos_of_pos ht_pos]

/-- At `uLin = 0`, `singletonIterate siluDiffWeights xpSilu 0` globally minimizes the Algorithm 1
convex subproblem objective on `{d | IsCcpFeasible siluDiffWeights xpSilu 0 d}`. -/
theorem isMinOn_siluSubproblem_singletonIterate :
    IsMinOn (ccpSubCost siluDiffWeights xpSilu siluYRef 0 siluLam)
      {d | IsCcpFeasible siluDiffWeights xpSilu 0 d}
      (singletonIterate siluDiffWeights xpSilu 0) := by
  obtain ⟨hdiff, hfderiv, _⟩ := siluMpcCost_fderiv_zero_and_not_localMin
  have hlam_nn : 0 ≤ siluLam := by norm_num [siluLam]
  have hg_cvx := convexOn_univ_ccpSubCost_tightIterate siluDiffWeights xpSilu siluYRef 0 hlam_nn 0
  have hg_deriv : HasFDerivAt
      (fun u : Vec 1 ↦
        ccpSubCost siluDiffWeights xpSilu siluYRef 0 siluLam
          (tightIterate siluDiffWeights xpSilu 0 u)) (0 : Vec 1 →L[ℝ] ℝ) 0 := by
    simpa only [hfderiv] using
      hasFDerivAt_ccpSubCost_tightIterate_self siluDiffWeights xpSilu siluYRef 0 siluLam hdiff
  have hg_min := isMinOn_univ_of_convexOn_hasFDerivAt_zero hg_cvx hg_deriv
  intro d hd
  have h0 : ccpSubCost siluDiffWeights xpSilu siluYRef 0 siluLam
      (singletonIterate siluDiffWeights xpSilu 0) =
      ccpSubCost siluDiffWeights xpSilu siluYRef 0 siluLam
        (tightIterate siluDiffWeights xpSilu 0 0) := by
    rw [ccpSubCost_singletonIterate, ccpSubCost_tightIterate_self]
  rw [h0]
  exact (hg_min (Set.mem_univ (ccpU d))).trans
    (ccpSubCost_tightIterate_le (yRef := siluYRef) (uPrev := 0) (lam := siluLam) hd)

/-- Constant Algorithm 1 execution trajectory `Uᵏ = 0` on `siluDiffWeights`, `xpSilu`, `siluYRef`,
and `siluLam = 1 / 500`, witnessing that Algorithm 1 can converge immediately to a non-minimizing
first-order stationary point of `mpcCost`. -/
noncomputable def siluConstTrajectory :
    CcpTrajectory siluDiffWeights xpSilu siluYRef 0 siluLam where
  uSeq _ := 0
  dSeq _ := singletonIterate siluDiffWeights xpSilu 0
  feasible _ := singletonIterate_feasible siluDiffWeights xpSilu 0
  isMin _ := isMinOn_siluSubproblem_singletonIterate
  u_succ _ := (ccpU_singletonIterate siluDiffWeights xpSilu 0).symm

@[simp]
lemma siluConstTrajectory_uSeq (k : ℕ) : siluConstTrajectory.uSeq k = 0 := rfl

/-- **Convergence vs. stationarity (abstract, Section 5.4, and Section 6 `\label{sec:converge}`,
`root.tex` lines 51, 686, and 816)**: for `siluDiffWeights` on `xpSilu` with `yRef = ![Y(0) + 1]`
and `lam = 1 / 500 > 0`, `u = 0` is a first-order stationary point (`fderiv ℝ (mpcCost ...) 0 = 0`)
whose tight-simplex convex majorizer `u ↦ ccpSubCost ... (tightIterate ... 0 u)` has `fderiv = 0`
and global minimum at `u = 0`, so `siluConstTrajectory` (and indeed **every** Algorithm 1
`CcpTrajectory` initialized at `u₀ = 0`) satisfies `∀ k, traj.uSeq k = 0` and converges to `0`,
even though `0` is **not** a local minimizer (`¬ IsLocalMin (mpcCost ...) 0`). -/
theorem errata_stationary_not_localMin :
    let y0 := tfePredict siluDiffWeights xpSilu 0 0
    let yRef : Vec 1 := WithLp.toLp 2 (fun _ ↦ y0 + 1)
    let lam : ℝ := 1 / 500
    fderiv ℝ (mpcCost siluDiffWeights xpSilu yRef 0 lam) 0 = 0 ∧
      fderiv ℝ (fun u ↦ ccpSubCost siluDiffWeights xpSilu yRef 0 lam
        (tightIterate siluDiffWeights xpSilu 0 u)) 0 = 0 ∧
      IsMinOn (fun u ↦ ccpSubCost siluDiffWeights xpSilu yRef 0 lam
        (tightIterate siluDiffWeights xpSilu 0 u)) Set.univ 0 ∧
      (∃ traj : CcpTrajectory siluDiffWeights xpSilu yRef 0 lam,
        (∀ k, traj.uSeq k = 0) ∧ Tendsto traj.uSeq atTop (nhds 0)) ∧
      (∀ traj : CcpTrajectory siluDiffWeights xpSilu yRef 0 lam,
        traj.uSeq 0 = 0 → ∀ k, traj.uSeq k = 0) ∧
      ¬ IsLocalMin (mpcCost siluDiffWeights xpSilu yRef 0 lam) 0 := by
  change fderiv ℝ (mpcCost siluDiffWeights xpSilu siluYRef 0 siluLam) 0 = 0 ∧
    fderiv ℝ (fun u ↦ ccpSubCost siluDiffWeights xpSilu siluYRef 0 siluLam
      (tightIterate siluDiffWeights xpSilu 0 u)) 0 = 0 ∧
    IsMinOn (fun u ↦ ccpSubCost siluDiffWeights xpSilu siluYRef 0 siluLam
      (tightIterate siluDiffWeights xpSilu 0 u)) Set.univ 0 ∧
    (∃ traj : CcpTrajectory siluDiffWeights xpSilu siluYRef 0 siluLam,
      (∀ k, traj.uSeq k = 0) ∧ Tendsto traj.uSeq atTop (nhds 0)) ∧
    (∀ traj : CcpTrajectory siluDiffWeights xpSilu siluYRef 0 siluLam,
      traj.uSeq 0 = 0 → ∀ k, traj.uSeq k = 0) ∧
    ¬ IsLocalMin (mpcCost siluDiffWeights xpSilu siluYRef 0 siluLam) 0
  obtain ⟨hdiff, hfderiv, hnot_loc⟩ := siluMpcCost_fderiv_zero_and_not_localMin
  have hlam_pos : 0 < siluLam := by norm_num [siluLam]
  have hg_cvx :=
    convexOn_univ_ccpSubCost_tightIterate siluDiffWeights xpSilu siluYRef 0 hlam_pos.le 0
  have hg_deriv : HasFDerivAt
      (fun u : Vec 1 ↦
        ccpSubCost siluDiffWeights xpSilu siluYRef 0 siluLam
          (tightIterate siluDiffWeights xpSilu 0 u)) (0 : Vec 1 →L[ℝ] ℝ) 0 := by
    simpa only [hfderiv] using
      hasFDerivAt_ccpSubCost_tightIterate_self siluDiffWeights xpSilu siluYRef 0 siluLam hdiff
  have hg_min := isMinOn_univ_of_convexOn_hasFDerivAt_zero hg_cvx hg_deriv
  refine ⟨hfderiv, hg_deriv.fderiv, hg_min,
    ⟨siluConstTrajectory, siluConstTrajectory_uSeq, tendsto_const_nhds⟩, ?_, hnot_loc⟩
  intro traj hu0 k
  induction k with
  | zero => exact hu0
  | succ k ih =>
    have hfeas : IsCcpFeasible siluDiffWeights xpSilu 0 (traj.dSeq k) := ih ▸ traj.feasible k
    have hmin : IsMinOn (ccpSubCost siluDiffWeights xpSilu siluYRef 0 siluLam)
        {d | IsCcpFeasible siluDiffWeights xpSilu 0 d} (traj.dSeq k) := ih ▸ traj.isMin k
    have hsc := lam_norm_deltaU_sub_sq_le_of_isMinOn hmin hfeas
      (singletonIterate_feasible siluDiffWeights xpSilu 0)
    have hle0 : ccpSubCost siluDiffWeights xpSilu siluYRef 0 siluLam
        (singletonIterate siluDiffWeights xpSilu 0) ≤
        ccpSubCost siluDiffWeights xpSilu siluYRef 0 siluLam (traj.dSeq k) :=
      isMinOn_siluSubproblem_singletonIterate hfeas
    rw [ccpU_singletonIterate, ← traj.u_succ k] at hsc
    have hdu_sq : ‖deltaU 0 0 - deltaU 0 (traj.uSeq (k + 1))‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖deltaU 0 0 - deltaU 0 (traj.uSeq (k + 1))‖]
    have hcoer := deltaU_coercive_sq 0 (0 : Vec 1) (traj.uSeq (k + 1))
    have hnorm_sq : ‖(0 : Vec 1) - traj.uSeq (k + 1)‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖(0 : Vec 1) - traj.uSeq (k + 1)‖]
    have hnorm0 : ‖traj.uSeq (k + 1)‖ = 0 := by
      rw [zero_sub, norm_neg] at hnorm_sq
      nlinarith [norm_nonneg (traj.uSeq (k + 1))]
    exact norm_eq_zero.mp hnorm0

end ErrataCounterexamples

end Papers.arxiv_2605_14846
