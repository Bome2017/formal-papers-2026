module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Haomin Bai, Zechao Li,
   "Last-Iterate Convergence of Clipped SGD with Linear Decay", arXiv:2610.18555 (v1),
   https://arxiv.org/abs/2610.18555v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Definitions, Clipping, Proximal Operators, Algorithms, and Potential Sequences

Core definitions for the formalization of Wei Jiang, Haomin Bai, and Zechao Li,
*Last-Iterate Convergence of Clipped SGD with Linear Decay* (`arXiv:2610.18555v1`):

* **Vector clipping (`clip`)**: Euclidean closed-ball projection
  `TauCeti.projClosedBall 0 lam g = g * min 1 (lam / ‖g‖)` onto `Metric.closedBall 0 lam`
  (Section 2, eq. `\label{eq:problem}`–Algorithm `\label{alg:clip}`), with measurability,
  norm bounds, and global `1`-Lipschitz nonexpansiveness.
* **Proximal operator (`prox`)**: wrapper around `VariationalAnalysis.proximalOp` for proper,
  convex, lower-semicontinuous extended-real regularizers `r : E → EReal`, specializing to the
  identity when `r = 0` (Section 3, eq. `\label{eq:nonsmoothupdate}`).
* **Clipped SGD iterations**:
  - `linearDecayStepSize`: linearly decaying step size `η_k = η * (T - k) / T` (`0 ≤ k < T`).
  - `clippedSgdIter`: smooth unconstrained clipped SGD (Algorithm `\label{alg:clip}`).
  - `proxClippedSgdIter`: proximal clipped SGD for nonsmooth composite objectives
    (eq. `\label{eq:nonsmoothupdate}`).
  - `shiftedProxClippedSgdIter`: anchor-shifted proximal clipped SGD for smooth composite
    objectives (eq. `\label{eq:compositeupdate}`).
  - `corruptedClippedSgdIter`: adversarially corrupted clipped SGD (Section 4,
    eq. `\label{eq:corruptmodel}`).
* **Last-iterate comparison potential (`stepSuffixSum`, `weight`, `anchorSeq`, `potential`,
  `coeffVec`)**: the sequence `(S_t, v_t, z_t, P_t, A_t)` from Appendix A.2
  (eq. `\label{eq:potential}`).

## Main declarations

* `Papers.arxiv_2610_18555.clip`, `Papers.arxiv_2610_18555.prox`,
  `Papers.arxiv_2610_18555.linearDecayStepSize`
* `Papers.arxiv_2610_18555.clippedSgdIter`, `Papers.arxiv_2610_18555.proxClippedSgdIter`,
  `Papers.arxiv_2610_18555.shiftedProxClippedSgdIter`,
  `Papers.arxiv_2610_18555.corruptedClippedSgdIter`
* `Papers.arxiv_2610_18555.bregmanHalfSq`, `Papers.arxiv_2610_18555.stepSuffixSum`,
  `Papers.arxiv_2610_18555.weight`, `Papers.arxiv_2610_18555.anchorSeq`,
  `Papers.arxiv_2610_18555.potential`, `Papers.arxiv_2610_18555.coeffVec`

## Source correspondence

* Section 2: `clip`, `linearDecayStepSize`, `clippedSgdIter`.
* Section 3.1: `prox`, `proxClippedSgdIter`.
* Section 3.2: `shiftedProxClippedSgdIter` (using
  `ProbabilityTheory.empiricalFrechetMedianSet` for `\label{eq:anchor}`).
* Section 4: `corruptedClippedSgdIter`.
* Appendix A.2: `bregmanHalfSq`, `stepSuffixSum`, `weight`, `anchorSeq`,
  `potential`, `coeffVec`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_18555

/-! ### 1. Gradient Clipping Operator -/

section Clipping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Euclidean norm-clipping operator `clip(g, lam)` projecting `g` onto `Metric.closedBall 0 lam`.
For `0 ≤ lam`, `clip g lam = g` when `‖g‖ ≤ lam` and `(lam / ‖g‖) • g` when `lam < ‖g‖`. -/
@[expose] def clip (g : E) (lam : ℝ) : E :=
  TauCeti.projClosedBall (0 : E) lam g

/-- Definitional unfolding of `clip`. -/
theorem clip_def (g : E) (lam : ℝ) :
    clip g lam = TauCeti.projClosedBall (0 : E) lam g := rfl

/-- Clipping `0` at any threshold `lam` returns `0`. -/
@[simp, grind =]
theorem clip_zero (lam : ℝ) : clip (0 : E) lam = 0 :=
  TauCeti.projClosedBall_center (0 : E) lam

/-- Clipping at threshold `0` returns `0`. -/
@[simp, grind =]
theorem clip_zero_radius (g : E) : clip g 0 = 0 :=
  TauCeti.projClosedBall_zero_radius (0 : E) g

/-- When `‖g‖ ≤ lam`, `clip g lam = g`. -/
theorem clip_of_norm_le {g : E} {lam : ℝ} (h : ‖g‖ ≤ lam) : clip g lam = g :=
  TauCeti.projClosedBall_of_norm_sub_le (by simpa using h)

/-- When `lam < ‖g‖`, `clip g lam = (lam / ‖g‖) • g`. -/
theorem clip_of_lt_norm {g : E} {lam : ℝ} (h : lam < ‖g‖) :
    clip g lam = (lam / ‖g‖) • g := by
  rw [clip_def]
  simpa using TauCeti.projClosedBall_of_lt_norm_sub (c := (0 : E)) (by simpa using h)

/-- For `0 ≤ lam`, `‖clip g lam‖ ≤ lam`. -/
theorem norm_clip_le {g : E} {lam : ℝ} (hlam : 0 ≤ lam) : ‖clip g lam‖ ≤ lam := by
  rw [clip_def]
  simpa using TauCeti.norm_projClosedBall_sub_le (c := (0 : E)) hlam g

/-- `clip g lam = min 1 (lam / ‖g‖) • g`. -/
theorem clip_eq_min_smul (g : E) (lam : ℝ) :
    clip g lam = min 1 (lam / ‖g‖) • g := by
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hpos : 0 < ‖g‖ := norm_pos_iff.2 hg0
    by_cases hle : ‖g‖ ≤ lam
    · have h1 : 1 ≤ lam / ‖g‖ := (one_le_div hpos).2 hle
      rw [clip_of_norm_le hle, min_eq_left h1, one_smul]
    · have hlt : lam < ‖g‖ := not_le.1 hle
      have h1 : lam / ‖g‖ ≤ 1 := (div_le_one hpos).2 hlt.le
      rw [clip_of_lt_norm hlt, min_eq_right h1]

/-- Measurability of `g ↦ clip g lam` for every Borel space `E`. -/
theorem measurable_clip [MeasurableSpace E] [BorelSpace E] (lam : ℝ) :
    Measurable (fun g : E ↦ clip g lam) :=
  TauCeti.measurable_projClosedBall (0 : E) lam

/-- Continuity of `g ↦ clip g lam` for `0 ≤ lam`. -/
theorem continuous_clip {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (fun g : E ↦ clip g lam) :=
  TauCeti.continuous_projClosedBall (0 : E) hlam

end Clipping

section ClippingInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global `1`-Lipschitz nonexpansiveness of `clip · lam` on a real inner product space
for `0 ≤ lam`: `‖clip g₁ lam - clip g₂ lam‖ ≤ ‖g₁ - g₂‖`. -/
theorem norm_clip_sub_clip_le {lam : ℝ} (hlam : 0 ≤ lam) (g₁ g₂ : E) :
    ‖clip g₁ lam - clip g₂ lam‖ ≤ ‖g₁ - g₂‖ :=
  TauCeti.norm_projClosedBall_sub_projClosedBall_le (0 : E) hlam g₁ g₂

end ClippingInnerProduct

/-! ### 2. Proximal Operator and Zero-Regularizer Specialization -/

section ProximalDef

variable {E : Type*} [PseudoEMetricSpace E]

/-- Proximal operator `prox_{α r}(y) = argmin_{u ∈ E} {r u + ‖u - y‖^2 / (2 α)}` for `α : ℝ`
and extended-real regularizer `r : E → EReal`. -/
@[expose] def prox (r : E → EReal) (α : ℝ) (y : E) : E :=
  VariationalAnalysis.proximalOp r (Real.toNNReal α) y

/-- Definitional unfolding of `prox`. -/
theorem prox_def (r : E → EReal) (α : ℝ) (y : E) :
    prox r α y = VariationalAnalysis.proximalOp r (Real.toNNReal α) y := rfl

end ProximalDef

section ProximalHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- When `r = 0` (`fun _ ↦ (0 : EReal)`), `prox 0 α y = y` for every `0 < α`. -/
@[simp, grind =]
theorem prox_zero_reg {α : ℝ} (hα : 0 < α) (y : E) :
    prox (fun _ : E ↦ (0 : EReal)) α y = y := by
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have hprop : VariationalAnalysis.IsProperPotential (fun _ : E ↦ (0 : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
  have hconv : Convex ℝ {q : E × ℝ | ((0 : ℝ) : EReal) ≤ q.2} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hx hy ⊢
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hlsc : LowerSemicontinuous (fun _ : E ↦ (0 : EReal)) := lowerSemicontinuous_const
  symm
  rw [prox_def, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hconv hlsc hτ]
  simp [TauCeti.mem_subdifferential_iff]

/-- Euler–Lagrange subgradient inclusion `α⁻¹ • (y - prox r α y) ∈ ∂ r (prox r α y)` for `0 < α`. -/
theorem smul_sub_prox_mem_subdiff {r : E → EReal}
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2})
    (hr_lsc : LowerSemicontinuous r) {α : ℝ} (hα : 0 < α) (y : E) :
    α⁻¹ • (y - prox r α y) ∈ TauCeti.subdifferential (innerₗ E) r (prox r α y) := by
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have hcoe : ((Real.toNNReal α : ℝ≥0) : ℝ) = α := Real.coe_toNNReal α hα.le
  simpa only [prox_def, hcoe] using
    VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hr_prop hr_conv hr_lsc hτ y

/-- For `0 < α`, `prox r α y` lies in the effective domain `{u | r u ≠ ⊤}` of `r`. -/
theorem prox_ne_top {r : E → EReal}
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2})
    (hr_lsc : LowerSemicontinuous r) {α : ℝ} (hα : 0 < α) (y : E) :
    r (prox r α y) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ E)
    (smul_sub_prox_mem_subdiff hr_prop hr_conv hr_lsc hα y)

/-- Nonexpansiveness of `prox r α`: `‖prox r α a - prox r α b‖ ≤ ‖a - b‖` for `0 < α`. -/
theorem norm_prox_sub_prox_le {r : E → EReal}
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2})
    (hr_lsc : LowerSemicontinuous r) {α : ℝ} (hα : 0 < α) (a b : E) :
    ‖prox r α a - prox r α b‖ ≤ ‖a - b‖ := by
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have hlip := VariationalAnalysis.lipschitzWith_one_proximalOp hr_prop hr_conv hr_lsc hτ
  simpa only [prox_def, NNReal.coe_one, one_mul, dist_eq_norm] using hlip.dist_le_mul a b

/-- Fixed-point characterization of global minimizers: if
`IsMinOn (erealCompositeObj f r) univ xStar` and `HasFDerivAt f (innerSL ℝ gStar) xStar`, then
`-gStar ∈ ∂ r xStar` and `prox r α (xStar - α • gStar) = xStar` for every `0 < α`. -/
theorem prox_sub_smul_eq_self_of_isMinOn {f : E → ℝ} {r : E → EReal} {gStar xStar : E}
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2})
    (hr_lsc : LowerSemicontinuous r)
    (hmin : IsMinOn (TauCeti.erealCompositeObj f r) univ xStar)
    (hf : HasFDerivAt f (innerSL ℝ gStar) xStar)
    {α : ℝ} (hα : 0 < α) :
    prox r α (xStar - α • gStar) = xStar := by
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have hcoe : ((Real.toNNReal α : ℝ≥0) : ℝ) = α := Real.coe_toNNReal α hα.le
  obtain ⟨z₀, hz₀⟩ := hr_prop.exists_ne_top
  have hxStar_top : r xStar ≠ ⊤ := by
    intro htop
    have hle := hmin (mem_univ z₀)
    simp only [TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top, top_le_iff] at hle
    exact EReal.add_ne_top (EReal.coe_ne_top (f z₀)) hz₀ hle
  have hsub : -gStar ∈ TauCeti.subdifferential (innerₗ E) r xStar := by
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
      hr_prop.ne_bot hxStar_top).2 fun z hz ↦ ?_
    rw [innerₗ_apply_apply, inner_neg_right]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hderiv : HasDerivAt (fun t : ℝ ↦ f (xStar + t • (z - xStar)))
        (⟪gStar, z - xStar⟫_ℝ) 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • (z - xStar)) (z - xStar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - xStar)).const_add xStar
      have hf0 : HasFDerivAt f (innerSL ℝ gStar) (xStar + (0 : ℝ) • (z - xStar)) := by
        simpa using hf
      simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.1 hderiv.tendsto_slope_zero (ε / 2) (half_pos hε)
    set t : ℝ := min (1 / 2) (δ / 2)
    have ht01 : 0 < t ∧ t < 1 :=
      ⟨lt_min (by norm_num) (half_pos hδ), (min_le_left _ _).trans_lt (by norm_num)⟩
    have ht := hball ht01.1.ne' (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht01.1]
      linarith [min_le_right (1 / 2 : ℝ) (δ / 2)])
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_eq_one_div,
      one_div_mul_eq_div, Real.dist_eq, abs_lt] at ht
    have ht_lin : f (xStar + t • (z - xStar)) - f xStar - t * ⟪gStar, z - xStar⟫_ℝ <
        t * (ε / 2) := by
      have hdiv : (f (xStar + t • (z - xStar)) - f xStar) / t < ⟪gStar, z - xStar⟫_ℝ + ε / 2 := by
        linarith [ht.2]
      have hmul := (div_lt_iff₀ ht01.1).1 hdiv
      linarith
    set w : E := (1 - t) • xStar + t • z
    have hw : w = xStar + t • (z - xStar) := by dsimp only [w]; module
    have hcomb := TauCeti.le_coe_of_convex_epigraph hr_conv hxStar_top hz
      (sub_nonneg.2 ht01.2.le) ht01.1.le (sub_add_cancel 1 t)
    have hw_top : r w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
    have hr_comb : (r w).toReal ≤ (1 - t) * (r xStar).toReal + t * (r z).toReal := by
      rw [← EReal.coe_toReal hw_top (hr_prop.ne_bot w), EReal.coe_le_coe_iff] at hcomb
      exact hcomb
    have hmin_w := hmin (mem_univ w)
    simp only [TauCeti.erealCompositeObj_def, Set.mem_ofPred_eq] at hmin_w
    rw [← EReal.coe_toReal hxStar_top (hr_prop.ne_bot xStar),
      ← EReal.coe_toReal hw_top (hr_prop.ne_bot w),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_w
    rw [hw] at hmin_w hr_comb
    have hcomm : ⟪z - xStar, gStar⟫_ℝ = ⟪gStar, z - xStar⟫_ℝ := real_inner_comm _ _
    have h1 : t * ((r xStar).toReal - ⟪z - xStar, gStar⟫_ℝ) < t * ((r z).toReal + ε) := by
      nlinarith [ht01.1]
    exact lt_of_mul_lt_mul_left h1 ht01.1.le
  symm
  rw [prox_def, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hr_prop hr_conv hr_lsc hτ,
    hcoe]
  have heq : α⁻¹ • (xStar - α • gStar - xStar) = -gStar := by
    rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  rwa [heq]

end ProximalHilbert

/-! ### 3. Linearly Decaying Step Sizes and Clipped SGD Iterations -/

section StepSize

/-- Linearly decaying learning-rate schedule `η_k = η * (T - k) / T` (`0`-indexed `k = 0, ..., T-1`,
corresponding to `t = k + 1 ∈ {1, ..., T}` in 1-based notation). -/
@[expose] def linearDecayStepSize (η : ℝ) (T k : ℕ) : ℝ :=
  η * ((T - k : ℕ) : ℝ) / (T : ℝ)

/-- Definitional unfolding of `linearDecayStepSize`. -/
theorem linearDecayStepSize_def (η : ℝ) (T k : ℕ) :
    linearDecayStepSize η T k = η * ((T - k : ℕ) : ℝ) / (T : ℝ) := rfl

/-- Positivity of `linearDecayStepSize η T k` for `0 < η` and `k < T`. -/
theorem linearDecayStepSize_pos {η : ℝ} (hη : 0 < η) {T k : ℕ} (hk : k < T) :
    0 < linearDecayStepSize η T k := by
  rw [linearDecayStepSize_def]
  have hTk : 0 < ((T - k : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hk)
  have hT : 0 < (T : ℝ) := Nat.cast_pos.2 (Nat.zero_lt_of_lt hk)
  positivity

/-- Upper bound `linearDecayStepSize η T k ≤ η` for `0 ≤ η`. -/
theorem linearDecayStepSize_le {η : ℝ} (hη : 0 ≤ η) (T k : ℕ) :
    linearDecayStepSize η T k ≤ η := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp [linearDecayStepSize_def, hη]
  · rw [linearDecayStepSize_def, div_le_iff₀ (Nat.cast_pos.2 hTpos)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.sub_le T k)) hη

/-- Final step size `linearDecayStepSize η T (T - 1) = η / T` for `1 ≤ T`. -/
theorem linearDecayStepSize_last (η : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    linearDecayStepSize η T (T - 1) = η / (T : ℝ) := by
  rw [linearDecayStepSize_def, Nat.sub_sub_self hT, Nat.cast_one, mul_one]

end StepSize

section Algorithms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth unconstrained clipped SGD sequence `x_0, x_1, ..., x_T` (Algorithm `\label{alg:clip}`),
where `x_0 = x₁` and `x_{k+1} = x_k - η_k • clip (g k) lam`. -/
@[expose] def clippedSgdIter (x₁ : E) (g : ℕ → E) (η lam : ℝ) (T : ℕ) : ℕ → E
  | 0 => x₁
  | k + 1 => clippedSgdIter x₁ g η lam T k - linearDecayStepSize η T k • clip (g k) lam

@[simp, grind =]
theorem clippedSgdIter_zero (x₁ : E) (g : ℕ → E) (η lam : ℝ) (T : ℕ) :
    clippedSgdIter x₁ g η lam T 0 = x₁ := rfl

@[simp, grind =]
theorem clippedSgdIter_succ (x₁ : E) (g : ℕ → E) (η lam : ℝ) (T k : ℕ) :
    clippedSgdIter x₁ g η lam T (k + 1) =
      clippedSgdIter x₁ g η lam T k - linearDecayStepSize η T k • clip (g k) lam := rfl

/-- Proximal clipped SGD sequence `x_0, x_1, ..., x_T` for nonsmooth composite objectives
(eq. `\label{eq:nonsmoothupdate}`): `x_{k+1} = prox r η_k (x_k - η_k • clip (g k) lam)`. -/
@[expose] def proxClippedSgdIter (r : E → EReal) (x₁ : E) (g : ℕ → E) (η lam : ℝ) (T : ℕ) : ℕ → E
  | 0 => x₁
  | k + 1 =>
    prox r (linearDecayStepSize η T k)
      (proxClippedSgdIter r x₁ g η lam T k - linearDecayStepSize η T k • clip (g k) lam)

@[simp, grind =]
theorem proxClippedSgdIter_zero (r : E → EReal) (x₁ : E) (g : ℕ → E) (η lam : ℝ) (T : ℕ) :
    proxClippedSgdIter r x₁ g η lam T 0 = x₁ := rfl

@[simp, grind =]
theorem proxClippedSgdIter_succ (r : E → EReal) (x₁ : E) (g : ℕ → E) (η lam : ℝ) (T k : ℕ) :
    proxClippedSgdIter r x₁ g η lam T (k + 1) =
      prox r (linearDecayStepSize η T k)
        (proxClippedSgdIter r x₁ g η lam T k - linearDecayStepSize η T k • clip (g k) lam) := rfl

/-- Anchor-shifted proximal clipped SGD sequence `x_0, x_1, ..., x_T` for smooth composite
objectives (eq. `\label{eq:compositeupdate}`):
`x_{k+1} = prox r η_k (x_k - η_k • (c + clip (g k - c) lam))`. -/
@[expose] def shiftedProxClippedSgdIter (r : E → EReal) (x₁ c : E) (g : ℕ → E) (η lam : ℝ) (T : ℕ) :
    ℕ → E
  | 0 => x₁
  | k + 1 =>
    prox r (linearDecayStepSize η T k)
      (shiftedProxClippedSgdIter r x₁ c g η lam T k -
        linearDecayStepSize η T k • (c + clip (g k - c) lam))

@[simp, grind =]
theorem shiftedProxClippedSgdIter_zero (r : E → EReal) (x₁ c : E) (g : ℕ → E) (η lam : ℝ) (T : ℕ) :
    shiftedProxClippedSgdIter r x₁ c g η lam T 0 = x₁ := rfl

@[simp, grind =]
theorem shiftedProxClippedSgdIter_succ (r : E → EReal) (x₁ c : E) (g : ℕ → E) (η lam : ℝ)
    (T k : ℕ) :
    shiftedProxClippedSgdIter r x₁ c g η lam T (k + 1) =
      prox r (linearDecayStepSize η T k)
        (shiftedProxClippedSgdIter r x₁ c g η lam T k -
          linearDecayStepSize η T k • (c + clip (g k - c) lam)) := rfl

/-- Adversarially corrupted clipped SGD sequence (Section 4, eq. `\label{eq:corruptmodel}`),
identical to `clippedSgdIter` fed the observed potentially corrupted sequence `gTilde`. -/
abbrev corruptedClippedSgdIter (x₁ : E) (gTilde : ℕ → E) (η lam : ℝ) (T : ℕ) : ℕ → E :=
  clippedSgdIter x₁ gTilde η lam T

theorem corruptedClippedSgdIter_def (x₁ : E) (gTilde : ℕ → E) (η lam : ℝ) (T : ℕ) :
    corruptedClippedSgdIter x₁ gTilde η lam T = clippedSgdIter x₁ gTilde η lam T := rfl

theorem corruptedClippedSgdIter_zero (x₁ : E) (gTilde : ℕ → E) (η lam : ℝ) (T : ℕ) :
    corruptedClippedSgdIter x₁ gTilde η lam T 0 = x₁ := rfl

theorem corruptedClippedSgdIter_succ (x₁ : E) (gTilde : ℕ → E) (η lam : ℝ) (T k : ℕ) :
    corruptedClippedSgdIter x₁ gTilde η lam T (k + 1) =
      corruptedClippedSgdIter x₁ gTilde η lam T k -
        linearDecayStepSize η T k • clip (gTilde k) lam := rfl

end Algorithms

/-! ### 4. Last-Iterate Comparison Potential Sequence (Appendix A.2) -/

section BregmanHalfSq

variable {E : Type*} [NormedAddCommGroup E]

/-- Half-squared Euclidean distance `D(u, x) = ‖u - x‖^2 / 2` (Appendix A, line 288). -/
@[expose] def bregmanHalfSq (u x : E) : ℝ :=
  ‖u - x‖ ^ 2 / 2

/-- Definitional unfolding of `bregmanHalfSq`. -/
theorem bregmanHalfSq_def (u x : E) : bregmanHalfSq u x = ‖u - x‖ ^ 2 / 2 := rfl

/-- Nonnegativity of `bregmanHalfSq`. -/
theorem bregmanHalfSq_nonneg (u x : E) : 0 ≤ bregmanHalfSq u x :=
  div_nonneg (sq_nonneg _) zero_le_two

end BregmanHalfSq

section PotentialSequence

/-- Step-size suffix sum `S_t = ∑_{j = t}^{T - 1} η j` (`0`-indexed `t`, so `S_0 = ∑_{j < T} η j`,
`S_{T - 1} = η (T - 1)`, and `S_t = 0` for `t ≥ T`; eq. `\label{eq:potential}`). -/
@[expose] def stepSuffixSum (η : ℕ → ℝ) (T t : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico t T, η j

theorem stepSuffixSum_def (η : ℕ → ℝ) (T t : ℕ) :
    stepSuffixSum η T t = ∑ j ∈ Finset.Ico t T, η j := rfl

/-- Weight sequence `v_t` (`0`-indexed `t`, where `v_0 = η (T - 1) / S_0` and
`v_t = η (T - 1) / S_{t - 1}` for `1 ≤ t ≤ T`; matches `v_0 = v_1` and
`v_s = η_T / S_s` in eq. `\label{eq:potential}`). -/
@[expose] def weight (η : ℕ → ℝ) (T : ℕ) : ℕ → ℝ
  | 0 => η (T - 1) / stepSuffixSum η T 0
  | s + 1 => η (T - 1) / stepSuffixSum η T s

@[simp, grind =]
theorem weight_zero (η : ℕ → ℝ) (T : ℕ) :
    weight η T 0 = η (T - 1) / stepSuffixSum η T 0 := rfl

@[simp, grind =]
theorem weight_succ (η : ℕ → ℝ) (T s : ℕ) :
    weight η T (s + 1) = η (T - 1) / stepSuffixSum η T s := rfl

/-- Reference anchor sequence `z_0 = xStar`,
`z_{s+1} = (v_s / v_{s+1}) • z_s + (1 - v_s / v_{s+1}) • x s`
(`0`-indexed `s`, matching `z_t` for `t = s + 1` in eq. `\label{eq:potential}`). -/
@[expose] def anchorSeq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ℕ → ℝ) (x : ℕ → E) (xStar : E) : ℕ → E
  | 0 => xStar
  | s + 1 =>
    (v s / v (s + 1)) • anchorSeq v x xStar s + (1 - v s / v (s + 1)) • x s

@[simp, grind =]
theorem anchorSeq_zero {E : Type*} (v : ℕ → ℝ) (x : ℕ → E) (xStar : E)
    [AddCommGroup E] [Module ℝ E] :
    anchorSeq v x xStar 0 = xStar := rfl

@[simp, grind =]
theorem anchorSeq_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ℕ → ℝ) (x : ℕ → E) (xStar : E) (s : ℕ) :
    anchorSeq v x xStar (s + 1) =
      (v s / v (s + 1)) • anchorSeq v x xStar s + (1 - v s / v (s + 1)) • x s := rfl

/-- Potential sequence `P_0 = v_0 * D(xStar, x 0)` and
`P_{s+1} = v_{s+1} * D(z_{s+1}, x (s + 1))` (matching `P_0` and `P_t` for `t = s + 1` in
eq. `\label{eq:potential}`). -/
@[expose] def potential {E : Type*} [NormedAddCommGroup E]
    (v : ℕ → ℝ) (z x : ℕ → E) : ℕ → ℝ
  | 0 => v 0 * bregmanHalfSq (z 0) (x 0)
  | s + 1 => v (s + 1) * bregmanHalfSq (z (s + 1)) (x (s + 1))

@[simp, grind =]
theorem potential_zero {E : Type*} [NormedAddCommGroup E]
    (v : ℕ → ℝ) (z x : ℕ → E) :
    potential v z x 0 = v 0 * bregmanHalfSq (z 0) (x 0) := rfl

@[simp, grind =]
theorem potential_succ {E : Type*} [NormedAddCommGroup E]
    (v : ℕ → ℝ) (z x : ℕ → E) (s : ℕ) :
    potential v z x (s + 1) = v (s + 1) * bregmanHalfSq (z (s + 1)) (x (s + 1)) := rfl

theorem potential_eq {E : Type*} [NormedAddCommGroup E]
    (v : ℕ → ℝ) (z x : ℕ → E) (k : ℕ) :
    potential v z x k = v k * bregmanHalfSq (z k) (x k) := by
  cases k <;> rfl

/-- Coefficient vector `A_k = η k * v k • (z k - x k)` (`0`-indexed `k`, matching
`A_t = η_t v_{t-1} (z_{t-1} - x_t)` for `t = k + 1` in Lemma `\label{lem:prefix}`). -/
@[expose] def coeffVec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η v : ℕ → ℝ) (z x : ℕ → E) (k : ℕ) : E :=
  (η k * v k) • (z k - x k)

theorem coeffVec_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η v : ℕ → ℝ) (z x : ℕ → E) (k : ℕ) :
    coeffVec η v z x k = (η k * v k) • (z k - x k) := rfl

end PotentialSequence

end Papers.arxiv_2610_18555
