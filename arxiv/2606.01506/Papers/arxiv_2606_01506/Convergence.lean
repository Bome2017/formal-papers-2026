module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "An arc-search BFGS algorithm
   for unconstrained nonlinear optimization problems", arXiv:2606.01506,
   https://arxiv.org/abs/2606.01506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01506.ArcWolfeAndMatrix
public import PaperLib.Optimization.FirstOrder.BFGSConvergence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Global and Superlinear Convergence of the Arc-Search BFGS Method

Section 3 convergence analysis and 2D intended-domain joint non-vacuity witness for the
arc-search BFGS method (`arXiv:2606.01506v1`, `arcBFGS.tex:701-840`), under standard Lean axioms.

## Main declarations

* **Modified Zoutendijk theorem & vanishing gradient**: `arcStep_norm_sub_le`,
  `mul_norm_le_iff_le_div`, `arcStep_norm_sub_le_two_mul`, `arc_zoutendijk_step_le`,
  `mem_sublevelSet_of_arcWolfe`, `arc_zoutendijk_summable_of_bddBelow_sublevel`,
  `arc_zoutendijk_summable`, `IsArcBFGSRun.summable_cosSearchAngle_sq_mul_norm_grad_sq`,
  `IsArcBFGSRun.summable_cosSearchAngle_sq_of_adjustedDDot`,
  `tendsto_grad_zero_of_cosSearchAngle_ge`, `tendsto_subseq_grad_zero_of_cosSearchAngle_ge`.
* **Nocedal–Wright subsequence angle bounds**: `cosStepAngle_eq_cosSearchAngle_of_dDot_zero`,
  `IsArcBFGSRun.exists_subseq_cosStepAngle_pos`, `IsArcBFGSRun.exists_subseq_cosSearchAngle_pos`.
* **Global & superlinear convergence**: `summable_step_of_isLittleO_rpow`,
  `exists_tendsto_of_step_isLittleO_rpow`, `IsArcBFGSRun.eventually_classical_bfgs_of_tendsto`,
  `IsArcBFGSRun.converges_to_stationary_of_step_isLittleO`,
  `IsArcBFGSRun.global_and_superlinear_convergence`, `exists_arcBFGSRun_superlinear_fin2`.

## Source correspondence

Read against `arcBFGS.tex` (`arXiv:2606.01506v1`):
* Theorem `\ref{Zoutendijk}` (`arcBFGS.tex:707-753`): `arc_zoutendijk_step_le`,
  `arc_zoutendijk_summable_of_bddBelow_sublevel`, `arc_zoutendijk_summable`,
  `IsArcBFGSRun.summable_cosSearchAngle_sq_mul_norm_grad_sq`,
  `IsArcBFGSRun.summable_cosSearchAngle_sq_of_adjustedDDot`.
* Remark `\ref{dfdxgx}` (`arcBFGS.tex:755-758`): `tendsto_grad_zero_of_cosSearchAngle_ge`,
  `tendsto_subseq_grad_zero_of_cosSearchAngle_ge`.
* Theorem `\ref{nocedal}` & Remark (`arcBFGS.tex:762-779`):
  `cosStepAngle_eq_cosSearchAngle_of_dDot_zero`, `IsArcBFGSRun.exists_subseq_cosStepAngle_pos`,
  `IsArcBFGSRun.exists_subseq_cosSearchAngle_pos`.
* Global & superlinear convergence theorem (`arcBFGS.tex:783-840`):
  `summable_step_of_isLittleO_rpow`, `exists_tendsto_of_step_isLittleO_rpow`,
  `IsArcBFGSRun.eventually_classical_bfgs_of_tendsto`,
  `IsArcBFGSRun.converges_to_stationary_of_step_isLittleO`,
  `IsArcBFGSRun.global_and_superlinear_convergence`, and joint witness
  `exists_arcBFGSRun_superlinear_fin2`.

## Formalization Notes

* Theorem `\ref{nocedal}` (`arcBFGS.tex:762-775`) bounds `cosStepAngle` unconditionally
  (`IsArcBFGSRun.exists_subseq_cosStepAngle_pos`) and `cosSearchAngle` when `r.dDot =ᶠ 0`
  (`IsArcBFGSRun.exists_subseq_cosSearchAngle_pos`).
* The superlinear convergence theorem (`arcBFGS.tex:783-840`) requires `sin (r.α k) → 1` since
  eventually `γ k = 0` and `dDot (k + 1) = 0` yield `s^{k+1} = sin (α_{k+1}) d^{k+1}`.
-/

public section

open Asymptotics Filter Matrix Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2606_01506

/-! ### 1. Modified (Arc-Search) Zoutendijk Theorem and Vanishing-Gradient Corollaries -/

section ArcZoutendijk
variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ} {M_set : Set (EuclideanSpace ℝ ι)}

/-- Upper bound `‖arcStep x d dDot α - x‖ ≤ α * (‖d‖ + α * ‖dDot‖)` for `0 ≤ α`. -/
theorem arcStep_norm_sub_le {x d dDot : EuclideanSpace ℝ ι} {α : ℝ} (hα : 0 ≤ α) :
    ‖arcStep x d dDot α - x‖ ≤ α * (‖d‖ + α * ‖dDot‖) := by
  have hcos_nn : 0 ≤ 1 - Real.cos α := sub_nonneg.mpr (Real.cos_le_one α)
  have hsin_le : |Real.sin α| ≤ α := Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hα)
  rw [arcStep_sub_self]
  calc ‖Real.sin α • d - (1 - Real.cos α) • dDot‖
      ≤ ‖Real.sin α • d‖ + ‖(1 - Real.cos α) • dDot‖ := norm_sub_le _ _
    _ = |Real.sin α| * ‖d‖ + (1 - Real.cos α) * ‖dDot‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hcos_nn]
    _ ≤ α * ‖d‖ + α ^ 2 * ‖dDot‖ := add_le_add
        (mul_le_mul_of_nonneg_right hsin_le (norm_nonneg d))
        (mul_le_mul_of_nonneg_right (one_sub_cos_le_sq α) (norm_nonneg dDot))
    _ = α * (‖d‖ + α * ‖dDot‖) := by ring

/-- Equivalence between `dDot ≠ 0 → α ≤ ‖d‖ / ‖dDot‖` and `α * ‖dDot‖ ≤ ‖d‖`. -/
theorem mul_norm_le_iff_le_div {E : Type*} [NormedAddCommGroup E] (d dDot : E) (α : ℝ) :
    (dDot ≠ 0 → α ≤ ‖d‖ / ‖dDot‖) ↔ α * ‖dDot‖ ≤ ‖d‖ := by
  by_cases h0 : dDot = 0 <;> simp [h0, norm_nonneg d, le_div_iff₀, norm_pos_iff]

/-- Linear step-norm bound `‖arcStep x d dDot α - x‖ ≤ 2 * α * ‖d‖` under `α * ‖dDot‖ ≤ ‖d‖`. -/
theorem arcStep_norm_sub_le_two_mul {x d dDot : EuclideanSpace ℝ ι} {α : ℝ}
    (hα : 0 ≤ α) (hα_small : α * ‖dDot‖ ≤ ‖d‖) : ‖arcStep x d dDot α - x‖ ≤ 2 * α * ‖d‖ := by
  linarith [arcStep_norm_sub_le (x := x) (d := d) (dDot := dDot) hα,
    mul_le_mul_of_nonneg_left hα_small hα]

/-- Single-step objective decrease for an arc-search Wolfe step under `L`-Lipschitz gradient. -/
theorem arc_zoutendijk_step_le {x d dDot : EuclideanSpace ℝ ι} {σ₁ σ₂ α L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : σ₂ < 1) (hL : 0 < L) (hd : IsDescentDirection f x d)
    (hw : SatisfiesArcWolfe f x d dDot σ₁ σ₂ α) (hα_small : α * ‖dDot‖ ≤ ‖d‖)
    (hlip : ‖∇ f (arcStep x d dDot α) - ∇ f x‖ ≤ L * ‖arcStep x d dDot α - x‖) :
    f (arcStep x d dDot α) ≤
      f x - (σ₁ * (1 - σ₂) / (2 * L)) * (cosSearchAngle f x d) ^ 2 * ‖∇ f x‖ ^ 2 := by
  obtain ⟨hα, harm, _⟩ := (satisfiesArcWolfe_iff f x d dDot σ₁ σ₂ α).mp hw
  have hdesc : ⟪∇ f x, d⟫_ℝ < 0 := (isDescentDirection_iff f x d).mp hd
  have hcurv := (inner_grad_sub_pos_of_wolfe hw hσ₂ hd).1
  have hdn_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd.ne_zero
  have hinner_le : ⟪∇ f (arcStep x d dDot α) - ∇ f x, d⟫_ℝ ≤ 2 * α * L * ‖d‖ ^ 2 :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (hlip.trans
      (mul_le_mul_of_nonneg_left (arcStep_norm_sub_le_two_mul hα.le hα_small) hL.le))
      hdn_pos.le).trans_eq (by ring))
  have hα_low : (1 - σ₂) * (-⟪∇ f x, d⟫_ℝ) / (2 * L * ‖d‖ ^ 2) ≤ α := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h1 := mul_le_mul_of_nonneg_left hα_low (mul_pos hσ₁ (neg_pos.mpr hdesc)).le
  have h2 : σ₁ * (-⟪∇ f x, d⟫_ℝ) * ((1 - σ₂) * (-⟪∇ f x, d⟫_ℝ) / (2 * L * ‖d‖ ^ 2)) =
      (σ₁ * (1 - σ₂) / (2 * L)) * (⟪∇ f x, d⟫_ℝ ^ 2 / ‖d‖ ^ 2) := by
    field_simp [hL.ne', hdn_pos.ne']
  have hprod_eq : (σ₁ * (1 - σ₂) / (2 * L)) * (cosSearchAngle f x d) ^ 2 * ‖∇ f x‖ ^ 2 =
      (σ₁ * (1 - σ₂) / (2 * L)) * (⟪∇ f x, d⟫_ℝ ^ 2 / ‖d‖ ^ 2) := by
    rw [mul_assoc, cosSearchAngle_sq_mul_norm_grad_sq hd.grad_ne_zero hd.ne_zero]
  linarith

/-- Strict objective decrease and sublevel invariance along an arc-search Wolfe sequence. -/
theorem mem_sublevelSet_of_arcWolfe {x d dDot : ℕ → EuclideanSpace ℝ ι} {α : ℕ → ℝ} {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hd : ∀ k, IsDescentDirection f (x k) (d k))
    (hx : ∀ k, x (k + 1) = arcStep (x k) (d k) (dDot k) (α k))
    (hw : ∀ k, SatisfiesArcWolfe f (x k) (d k) (dDot k) σ₁ σ₂ (α k)) :
    (∀ k, f (x (k + 1)) < f (x k)) ∧ ∀ k, x k ∈ Optimization.sublevelSet f (x 0) := by
  have hdec : ∀ k, f (x (k + 1)) < f (x k) := fun k ↦ by
    obtain ⟨hα, harm, _⟩ := (satisfiesArcWolfe_iff f (x k) (d k) (dDot k) σ₁ σ₂ (α k)).mp (hw k)
    have hneg := mul_neg_of_pos_of_neg (mul_pos hσ₁ hα) ((isDescentDirection_iff _ _ _).mp (hd k))
    rw [hx k]; linarith
  refine ⟨hdec, fun k ↦ (Optimization.mem_sublevelSet_iff f (x 0) (x k)).mpr ?_⟩
  induction k with | zero => exact le_rfl | succ k ih => exact (hdec k).le.trans ih

/-- Modified Zoutendijk summability under lower boundedness on the initial sublevel set. -/
theorem arc_zoutendijk_summable_of_bddBelow_sublevel {x d dDot : ℕ → EuclideanSpace ℝ ι}
    {α : ℕ → ℝ} {σ₁ σ₂ L : ℝ} (hbdd : BddBelow (f '' Optimization.sublevelSet f (x 0)))
    (hsub : Optimization.sublevelSet f (x 0) ⊆ M_set) (hL : 0 < L)
    (hlip : ∀ u ∈ M_set, ∀ v ∈ M_set, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) (hσ₁ : 0 < σ₁) (hσ₂ : σ₂ < 1)
    (hd : ∀ k, IsDescentDirection f (x k) (d k))
    (hx : ∀ k, x (k + 1) = arcStep (x k) (d k) (dDot k) (α k))
    (hw : ∀ k, SatisfiesArcWolfe f (x k) (d k) (dDot k) σ₁ σ₂ (α k))
    (hα_small : ∀ k, α k * ‖dDot k‖ ≤ ‖d k‖) :
    Summable (fun k ↦ (cosSearchAngle f (x k) (d k)) ^ 2 * ‖∇ f (x k)‖ ^ 2) := by
  have hmem := (mem_sublevelSet_of_arcWolfe hσ₁ hd hx hw).2
  obtain ⟨B, hB⟩ := hbdd; set C : ℝ := σ₁ * (1 - σ₂) / (2 * L)
  have hC_pos : 0 < C := div_pos (mul_pos hσ₁ (sub_pos.mpr hσ₂)) (by positivity)
  have hstep : ∀ k, C * ((cosSearchAngle f (x k) (d k)) ^ 2 * ‖∇ f (x k)‖ ^ 2) ≤
      f (x k) - f (x (k + 1)) := fun k ↦ by
    have hlip_k : ‖∇ f (arcStep (x k) (d k) (dDot k) (α k)) - ∇ f (x k)‖ ≤
        L * ‖arcStep (x k) (d k) (dDot k) (α k) - x k‖ := by
      rw [← hx k]; exact hlip (x (k + 1)) (hsub (hmem (k + 1))) (x k) (hsub (hmem k))
    have h := arc_zoutendijk_step_le hσ₁ hσ₂ hL (hd k) (hw k) (hα_small k) hlip_k
    rw [← hx k] at h; dsimp only [C]; linarith
  refine summable_of_sum_range_le (c := (f (x 0) - B) / C)
    (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun N ↦ ?_
  have hsum : C * ∑ k ∈ Finset.range N,
      (cosSearchAngle f (x k) (d k)) ^ 2 * ‖∇ f (x k)‖ ^ 2 ≤ f (x 0) - f (x N) := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq
      (Finset.sum_range_sub' (fun k ↦ f (x k)) N)
  rw [le_div_iff₀ hC_pos, mul_comm]; linarith [show B ≤ f (x N) from hB ⟨x N, hmem N, rfl⟩]

/-- **Modified (arc-search) Zoutendijk theorem** under global lower boundedness of `f`. -/
theorem arc_zoutendijk_summable {x d dDot : ℕ → EuclideanSpace ℝ ι} {α : ℕ → ℝ} {σ₁ σ₂ L : ℝ}
    (hbdd : BddBelow (range f)) (hsub : Optimization.sublevelSet f (x 0) ⊆ M_set) (hL : 0 < L)
    (hlip : ∀ u ∈ M_set, ∀ v ∈ M_set, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) (hσ₁ : 0 < σ₁) (hσ₂ : σ₂ < 1)
    (hd : ∀ k, IsDescentDirection f (x k) (d k))
    (hx : ∀ k, x (k + 1) = arcStep (x k) (d k) (dDot k) (α k))
    (hw : ∀ k, SatisfiesArcWolfe f (x k) (d k) (dDot k) σ₁ σ₂ (α k))
    (hα_small : ∀ k, α k * ‖dDot k‖ ≤ ‖d k‖) :
    Summable (fun k ↦ (cosSearchAngle f (x k) (d k)) ^ 2 * ‖∇ f (x k)‖ ^ 2) :=
  arc_zoutendijk_summable_of_bddBelow_sublevel (hbdd.mono (Set.image_subset_range f _))
    hsub hL hlip hσ₁ hσ₂ hd hx hw hα_small

/-- Specialization of `arc_zoutendijk_summable` to `(r : IsArcBFGSRun f)`. -/
theorem IsArcBFGSRun.summable_cosSearchAngle_sq_mul_norm_grad_sq [DecidableEq ι]
    (r : IsArcBFGSRun f) {L : ℝ} (hbdd : BddBelow (range f))
    (hsub : Optimization.sublevelSet f r.x₀ ⊆ M_set) (hL : 0 < L)
    (hlip : ∀ u ∈ M_set, ∀ v ∈ M_set, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hα_small : ∀ k, r.α k * ‖r.dDot k‖ ≤ ‖r.d k‖) :
    Summable (fun k ↦ (cosSearchAngle f (r.x k) (r.d k)) ^ 2 * ‖∇ f (r.x k)‖ ^ 2) :=
  arc_zoutendijk_summable hbdd (by rwa [r.x_zero]) hL hlip r.hσ.1 r.hσ.2.2
    r.isDescentDirection r.x_succ r.wolfe hα_small

/-- Zoutendijk summability for `IsArcBFGSRun` under `adjustedDDot` and `r.α k ≤ 1 / 10`. -/
theorem IsArcBFGSRun.summable_cosSearchAngle_sq_of_adjustedDDot [DecidableEq ι]
    (r : IsArcBFGSRun f) {L : ℝ} {rawDDot : ℕ → EuclideanSpace ℝ ι} (hbdd : BddBelow (range f))
    (hsub : Optimization.sublevelSet f r.x₀ ⊆ M_set) (hL : 0 < L)
    (hlip : ∀ u ∈ M_set, ∀ v ∈ M_set, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hdDot : ∀ k, r.dDot (k + 1) = adjustedDDot (r.γ k) (r.d (k + 1)) (rawDDot k))
    (hα_le : ∀ k, r.α k ≤ 1 / 10) :
    Summable (fun k ↦ (cosSearchAngle f (r.x k) (r.d k)) ^ 2 * ‖∇ f (r.x k)‖ ^ 2) := by
  refine r.summable_cosSearchAngle_sq_mul_norm_grad_sq hbdd hsub hL hlip fun k ↦ ?_
  rcases k with _ | k; · rw [r.dDot_zero, norm_zero, mul_zero]; exact norm_nonneg _
  · have hbd : ‖r.dDot (k + 1)‖ ≤ 10 * ‖r.d (k + 1)‖ := by
      rw [hdDot k]; exact norm_adjustedDDot_le _ _ _
    linarith [mul_le_mul (hα_le (k + 1)) hbd (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10)]

/-- Global gradient convergence `∇ f (x k) → 0` when `cosSearchAngle ≥ δ > 0` for all `k`. -/
theorem tendsto_grad_zero_of_cosSearchAngle_ge {x d : ℕ → EuclideanSpace ℝ ι} {δ : ℝ}
    (hsumm : Summable (fun k ↦ (cosSearchAngle f (x k) (d k)) ^ 2 * ‖∇ f (x k)‖ ^ 2))
    (hδ : 0 < δ) (hcos : ∀ k, δ ≤ cosSearchAngle f (x k) (d k)) :
    Tendsto (fun k ↦ ∇ f (x k)) atTop (nhds 0) := by
  have hsumm_g : Summable (fun k ↦ δ ^ 2 * ‖∇ f (x k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (hcos k) 2) (sq_nonneg _)) hsumm
  have hdiv := hsumm_g.tendsto_atTop_zero.div_const (δ ^ 2); rw [zero_div] at hdiv
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (hdiv.congr fun k ↦ mul_div_cancel_left₀ _ (pow_ne_zero 2 hδ.ne'))
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _))

/-- Subsequence gradient convergence and guarded `Filter.liminf` vanishing. -/
theorem tendsto_subseq_grad_zero_of_cosSearchAngle_ge {x d : ℕ → EuclideanSpace ℝ ι}
    {φ : ℕ → ℕ} {δ : ℝ}
    (hsumm : Summable (fun k ↦ (cosSearchAngle f (x k) (d k)) ^ 2 * ‖∇ f (x k)‖ ^ 2))
    (hφ : StrictMono φ) (hδ : 0 < δ) (hcos : ∀ j, δ ≤ cosSearchAngle f (x (φ j)) (d (φ j))) :
    Tendsto (fun j ↦ ‖∇ f (x (φ j))‖) atTop (nhds 0) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖∇ f (x k)‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖∇ f (x k)‖) ∧
      liminf (fun k ↦ ‖∇ f (x k)‖) atTop = 0 := by
  have htend_norm := tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_grad_zero_of_cosSearchAngle_ge (hsumm.comp_injective hφ.injective) hδ hcos)
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖∇ f (x k)‖) :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ norm_nonneg (∇ f (x k)))⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖∇ f (x k)‖) :=
    ⟨0, fun a ha ↦ ge_of_tendsto htend_norm
      (hφ.tendsto_atTop.eventually (by simpa [eventually_map] using ha))⟩
  have hge0 := le_liminf_of_le hcobdd (Filter.Eventually.of_forall fun k ↦ norm_nonneg (∇ f (x k)))
  refine ⟨htend_norm, hbdd, hcobdd, le_antisymm ?_ hge0⟩
  rw [liminf_le_iff' hcobdd hbdd]; intro y hy
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (htend_norm.eventually (Iic_mem_nhds hy))
  exact frequently_atTop.mpr fun N ↦
    ⟨φ (max N J), (le_max_left N J).trans (hφ.id_le _), hJ (max N J) (le_max_right _ _)⟩

end ArcZoutendijk

/-! ### 2. Nocedal–Wright Subsequence Angle Theorem -/

section SubseqAngle
private lemma norm_sq_eq_ofLp_dotProduct {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
private lemma inner_eq_ofLp_dotProduct {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}

/-- Equality of `cosStepAngle` and `cosSearchAngle` when `dDot = 0` and `d = -(Einv *ᵥ ∇ f x)`. -/
theorem cosStepAngle_eq_cosSearchAngle_of_dDot_zero {x d : EuclideanSpace ℝ ι}
    {Einv : Matrix ι ι ℝ} {α : ℝ} (hEinv : Einv.PosDef)
    (hd : d = WithLp.toLp 2 (-(Einv *ᵥ (∇ f x).ofLp))) (hs : arcStep x d 0 α - x ≠ 0) :
    cosStepAngle Einv⁻¹ (arcStep x d 0 α - x).ofLp = cosSearchAngle f x d := by
  have hs_vec : arcStep x d 0 α - x = Real.sin α • d := by
    rw [arcStep_sub_self, smul_zero, sub_zero]
  have hsin_ne : Real.sin α ≠ 0 := fun h0 ↦ hs (by rw [hs_vec, h0, zero_smul])
  set E : Matrix ι ι ℝ := Einv⁻¹; set s : ι → ℝ := (arcStep x d 0 α - x).ofLp
  have hs_lp : s = Real.sin α • d.ofLp := by
    change (arcStep x d 0 α - x).ofLp = _; rw [hs_vec]; rfl
  have hEEinv := nonsing_inv_mul Einv (isUnit_iff_ne_zero.mpr hEinv.det_pos.ne')
  have hEs : E *ᵥ s = -(Real.sin α • (∇ f x).ofLp) := by
    rw [hs_lp, mulVec_smul, congrArg WithLp.ofLp hd, mulVec_neg, mulVec_mulVec, hEEinv,
      one_mulVec, smul_neg]
  have hnum : s ⬝ᵥ (E *ᵥ s) = (Real.sin α) ^ 2 * (-⟪∇ f x, d⟫_ℝ) := by
    rw [hEs, hs_lp, dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      inner_eq_ofLp_dotProduct, dotProduct_comm d.ofLp]; ring
  have hss : Real.sqrt (s ⬝ᵥ s) = |Real.sin α| * ‖d‖ := by
    rw [show s ⬝ᵥ s = (Real.sin α) ^ 2 * ‖d‖ ^ 2 by
      rw [hs_lp, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        norm_sq_eq_ofLp_dotProduct]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)]
  have hEE : Real.sqrt ((E *ᵥ s) ⬝ᵥ (E *ᵥ s)) = |Real.sin α| * ‖∇ f x‖ := by
    rw [show (E *ᵥ s) ⬝ᵥ (E *ᵥ s) = (Real.sin α) ^ 2 * ‖∇ f x‖ ^ 2 by
      rw [hEs, neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, norm_sq_eq_ofLp_dotProduct]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)]
  rw [cosStepAngle_def, cosSearchAngle_def, hnum, hss, hEE,
    show (|Real.sin α| * ‖d‖) * (|Real.sin α| * ‖∇ f x‖) =
      |Real.sin α| ^ 2 * (‖∇ f x‖ * ‖d‖) by ring, sq_abs]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hsin_ne)

/-- **Nocedal–Wright subsequence step-angle theorem** for `IsArcBFGSRun`. -/
theorem IsArcBFGSRun.exists_subseq_cosStepAngle_pos (r : IsArcBFGSRun f) :
    ∃ δ > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, δ ≤ cosStepAngle (r.Einv (φ k))⁻¹ (r.x (φ k + 1) - r.x (φ k)).ofLp := by
  let s : ℕ → ι → ℝ := fun k ↦ (r.x (k + 1) - r.x k).ofLp
  let z : ℕ → ι → ℝ := fun k ↦ secantVecZ (r.γ k) (s k) ((∇ f (r.x (k + 1)) - ∇ f (r.x k)).ofLp)
  have hs_ne : ∀ k, s k ≠ 0 := fun k h0 ↦
    r.x_succ_ne k (sub_eq_zero.mp (by ext i; exact congr_fun h0 i))
  have hsb := fun k ↦ (satisfiesSecantBounds_iff r.m r.M (s k) (z k)).mp (r.step_secantBounds k)
  obtain ⟨δ, hδ, φ, hφ, hcos⟩ := Optimization.bfgs_subseq_cos_pos (B := fun k ↦ (r.Einv k)⁻¹)
    (s := s) (y := z) r.hm (r.posDef_E 0) r.inv_Einv_succ hs_ne (fun k ↦ (hsb k).1)
    fun k ↦ (hsb k).2
  exact ⟨δ, hδ, φ, hφ, fun k ↦ by rw [cosStepAngle_def]; exact hcos k⟩

/-- Subsequence positivity of `cosSearchAngle` when `r.dDot k = 0` eventually. -/
theorem IsArcBFGSRun.exists_subseq_cosSearchAngle_pos (r : IsArcBFGSRun f)
    (hdDot : ∀ᶠ k in atTop, r.dDot k = 0) :
    ∃ δ > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, δ ≤ cosSearchAngle f (r.x (φ k)) (r.d (φ k)) := by
  obtain ⟨δ, hδ, ψ, hψ, hcos⟩ := r.exists_subseq_cosStepAngle_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdDot; let φ : ℕ → ℕ := fun k ↦ ψ (k + N)
  refine ⟨δ, hδ, φ, hψ.comp (strictMono_id.add_const N), fun k ↦ ?_⟩
  have hd0 : r.dDot (φ k) = 0 := hN (φ k) ((Nat.le_add_left N k).trans (hψ.id_le (k + N)))
  have hs_eq : r.x (φ k + 1) - r.x (φ k) =
      arcStep (r.x (φ k)) (r.d (φ k)) 0 (r.α (φ k)) - r.x (φ k) := by rw [r.x_succ (φ k), hd0]
  have hs_ne : arcStep (r.x (φ k)) (r.d (φ k)) 0 (r.α (φ k)) - r.x (φ k) ≠ 0 := by
    rw [← hs_eq]; exact sub_ne_zero.mpr (r.x_succ_ne (φ k))
  have heq := cosStepAngle_eq_cosSearchAngle_of_dDot_zero (r.posDef_Einv (φ k))
    (r.d_eq (φ k)) hs_ne
  have hk := hcos (k + N)
  change δ ≤ cosStepAngle (r.Einv (φ k))⁻¹ (r.x (φ k + 1) - r.x (φ k)).ofLp at hk
  rwa [hs_eq, heq] at hk

end SubseqAngle

/-! ### 3. Global and Superlinear Convergence of the Arc-Search BFGS Method -/

section SuperlinearConvergence

/-- Rapid step decay `‖s^k‖ =o[atTop] (1 / k^(1 + ε))` (`ε > 0`) implies step summability. -/
theorem summable_step_of_isLittleO_rpow {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    {ε : ℝ} (hε : 0 < ε)
    (ho : (fun k : ℕ ↦ ‖x (k + 1) - x k‖) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (1 + ε))) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ho.bound zero_lt_one)
  rw [← summable_nat_add_iff K]
  have hrpow : Summable (fun j : ℕ ↦ 1 / ((j + K : ℕ) : ℝ) ^ (1 + ε)) :=
    (summable_nat_add_iff K).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + ε))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hrpow
  have hj := hK (j + K) (Nat.le_add_left K j)
  have hdiv_nn : 0 ≤ 1 / ((j + K : ℕ) : ℝ) ^ (1 + ε) :=
    div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  simpa only [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hdiv_nn, one_mul] using hj

/-- Rapid step decay `‖s^k‖ =o[atTop] (1 / k^(1 + ε))` (`ε > 0`) implies iterate convergence. -/
theorem exists_tendsto_of_step_isLittleO_rpow {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {x : ℕ → E} {ε : ℝ} (hε : 0 < ε)
    (ho : (fun k : ℕ ↦ ‖x (k + 1) - x k‖) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (1 + ε))) :
    ∃ xBar : E, Tendsto x atTop (nhds xBar) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    ((summable_step_of_isLittleO_rpow hε ho).congr fun _ ↦ by rw [dist_comm, dist_eq_norm]))

private lemma exists_ball_subset_and_sub_le {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {M_set : Set (EuclideanSpace ℝ ι)} {xBar : EuclideanSpace ℝ ι} {δ : ℝ}
    (hM_open : IsOpen M_set) (hf : ContDiffOn ℝ 2 f M_set) (hxBar_M : xBar ∈ M_set) (hδ : 0 < δ) :
    ∃ rad > 0, Metric.ball xBar rad ⊆ M_set ∧ ∀ z ∈ Metric.ball xBar rad, f z - f xBar ≤ δ := by
  have hcont : ContinuousAt f xBar := (hf.contDiffAt (hM_open.mem_nhds hxBar_M)).continuousAt
  obtain ⟨rad, hrad, hball⟩ := Metric.eventually_nhds_iff_ball.mp (Filter.Eventually.and
    (hM_open.mem_nhds hxBar_M)
    ((hcont.sub (continuousAt_const (y := f xBar))).eventually (Iio_mem_nhds (by simpa using hδ))))
  exact ⟨rad, hrad, fun z hz ↦ (hball z hz).1, fun z hz ↦ (hball z hz).2.le⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
  {M_set : Set (EuclideanSpace ℝ ι)}

private lemma local_strict_and_isolated_min_of_hessian_pos {xBar : EuclideanSpace ℝ ι} {m : ℝ}
    (hf : ContDiffAt ℝ 2 f xBar) (hgrad : ∇ f xBar = 0) (hm : 0 < m)
    (hcurv : ∀ v : ι → ℝ, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Optimization.hessianMatrix f xBar *ᵥ v)) :
    IsLocalMin f xBar ∧ Optimization.IsStrictLocalMinOn f univ xBar ∧
      Optimization.IsIsolatedLocalMinOn f univ xBar := by
  let P : Optimization.NonlinearProgram (EuclideanSpace ℝ ι) Empty Empty :=
    { obj := f, eqCon := isEmptyElim, ineqCon := isEmptyElim }
  have hfeas_eq : P.feasibleSet = univ := by
    ext z; simp [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff]
  have hfderiv0 : fderiv ℝ f xBar = 0 := by
    ext v; change fderiv ℝ f xBar v = 0
    have hinner : fderiv ℝ f xBar v = ⟪∇ f xBar, v⟫_ℝ := by
      change fderiv ℝ f xBar v = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (∇ f xBar) v
      simp [gradient]
    rw [hinner, hgrad, inner_zero_left]
  have hkkt := (P.isKKTPoint_iff xBar isEmptyElim isEmptyElim).mpr
    ⟨(P.isFeasible_iff xBar).mpr ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, isEmptyElim,
      by simp [P, hfderiv0]⟩
  have hsc := (P.hasStrictComplementarity_iff xBar isEmptyElim).mpr isEmptyElim
  have hlicq : P.HasLICQ xBar := (P.hasLICQ_iff xBar).mpr (Fintype.linearIndependent_iff.mpr
    fun _ _ i ↦ Sum.rec isEmptyElim (fun j ↦ isEmptyElim j.1) i)
  have hpd : ∀ p : ι → ℝ, WithLp.toLp 2 p ∈ P.activeKernel xBar → p ≠ 0 →
      0 < p ⬝ᵥ (P.lagrangianHessianMatrix xBar isEmptyElim isEmptyElim *ᵥ p) := fun p _ hp ↦ by
    rw [P.lagrangianHessianMatrix_eq_sub isEmptyElim isEmptyElim hf isEmptyElim isEmptyElim]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
    simpa [P] using (mul_pos hm (Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (p j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)).trans_le (hcurv p)
  have hstr : Optimization.IsStrictLocalMinOn f univ xBar := by
    simpa only [P, hfeas_eq] using
      P.isStrictLocalMinOn_of_ssosc_matrix hf isEmptyElim isEmptyElim hkkt hsc hpd
  have hiso : Optimization.IsIsolatedLocalMinOn f univ xBar := by
    simpa only [P, hfeas_eq] using
      P.isIsolatedLocalMinOn_of_ssosc_matrix hf isEmptyElim isEmptyElim hlicq hkkt hsc hpd
  exact ⟨isLocalMinOn_univ_iff.mp hstr.isLocalMinOn, hstr, hiso⟩

/-- **Eventual reduction of arc-search BFGS to classical BFGS** when `r.x → xBar ∈ M_set`. -/
theorem IsArcBFGSRun.eventually_classical_bfgs_of_tendsto (r : IsArcBFGSRun f)
    {xBar : EuclideanSpace ℝ ι} {δ : ℝ} (hM_open : IsOpen M_set) (hf : ContDiffOn ℝ 2 f M_set)
    (hxBar_M : xBar ∈ M_set) (hδ : 0 < δ)
    (hA2 : ∀ z, f z - f xBar ≤ δ → ∀ v : ι → ℝ,
      r.m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ∧
        v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ≤ r.M * (v ⬝ᵥ v))
    (htend : Tendsto r.x atTop (nhds xBar)) :
    ∀ᶠ k in atTop,
      SatisfiesSecantBounds r.m r.M (r.x (k + 1) - r.x k).ofLp
        (∇ f (r.x (k + 1)) - ∇ f (r.x k)).ofLp ∧ r.γ k = 0 ∧ r.dDot (k + 1) = 0 ∧
      r.x (k + 2) = r.x (k + 1) + Real.sin (r.α (k + 1)) • r.d (k + 1) ∧
      (r.Einv (k + 2))⁻¹ = Optimization.bfgsUpdate (r.Einv (k + 1))⁻¹
        (r.x (k + 2) - r.x (k + 1)).ofLp (∇ f (r.x (k + 2)) - ∇ f (r.x (k + 1))).ofLp := by
  obtain ⟨rad, hrad, hball_M, hball_δ⟩ := exists_ball_subset_and_sub_le hM_open hf hxBar_M hδ
  have hmem_ball := htend.eventually (Metric.ball_mem_nhds xBar hrad)
  have hsecant_ev : ∀ᶠ k in atTop, SatisfiesSecantBounds r.m r.M (r.x (k + 1) - r.x k).ofLp
      (∇ f (r.x (k + 1)) - ∇ f (r.x k)).ofLp ∧ r.γ k = 0 := by
    filter_upwards [hmem_ball, (tendsto_add_atTop_nat 1).eventually hmem_ball] with k hxk hxk1
    have hseg_ball := (convex_ball xBar rad).segment_subset hxk hxk1
    have hseg_arc : segment ℝ (r.x k) (arcStep (r.x k) (r.d k) (r.dDot k) (r.α k)) ⊆ M_set := by
      rw [← r.x_succ k]; exact hseg_ball.trans hball_M
    have hbd_seg : ∀ z ∈ segment ℝ (r.x k) (arcStep (r.x k) (r.d k) (r.dDot k) (r.α k)),
        ∀ v : ι → ℝ, r.m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ∧
          v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ≤ r.M * (v ⬝ᵥ v) := fun z hz v ↦ by
      rw [← r.x_succ k] at hz; exact hA2 z (hball_δ z (hseg_ball hz)) v
    set s := (r.x (k + 1) - r.x k).ofLp; set y := (∇ f (r.x (k + 1)) - ∇ f (r.x k)).ofLp
    set Hbar := Optimization.hessianMatrixAverage f (r.x k) (r.x (k + 1) - r.x k)
    have hy_eq := Optimization.gradient_sub_gradient_eq_integral_hessianMatrix_sub hM_open hf
      (hseg_ball.trans hball_M)
    have hHbar_bd : ∀ v : ι → ℝ,
        r.m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Hbar *ᵥ v) ∧ v ⬝ᵥ (Hbar *ᵥ v) ≤ r.M * (v ⬝ᵥ v) := fun v ↦ by
      have h := arcStep_hessianMatrixAverage_bounds hM_open hf hseg_arc hbd_seg v
      rwa [← r.x_succ k] at h
    have hHbar_pd : Hbar.PosDef := by
      have h := arcStep_hessianMatrixAverage_posDef hM_open hf hseg_arc r.hm
        fun z hz v ↦ (hbd_seg z hz v).1
      rwa [← r.x_succ k] at h
    have hy_Hbar : y = Hbar *ᵥ s := hy_eq
    have hup : y ⬝ᵥ y ≤ r.M * (y ⬝ᵥ s) := by
      rw [hy_Hbar, dotProduct_comm (Hbar *ᵥ s) s]
      exact Optimization.dotProduct_mulVec_self_sq_le_of_posSemidef hHbar_pd.posSemidef
        (fun v ↦ (hHbar_bd v).2) s
    have hsb := (satisfiesSecantBounds_iff r.m r.M s y).mpr
      ⟨by rw [hy_Hbar, dotProduct_comm (Hbar *ᵥ s) s]; exact (hHbar_bd s).1, hup⟩
    exact ⟨hsb, r.gamma_zero_of_secant k hsb⟩
  filter_upwards [hsecant_ev, (tendsto_add_atTop_nat 1).eventually hsecant_ev]
    with k ⟨hsb, hγk⟩ ⟨_, hγk1⟩
  have hdDot1 : r.dDot (k + 1) = 0 := r.dDot_succ_of_gamma_zero k hγk
  have hx2 : r.x (k + 2) = r.x (k + 1) + Real.sin (r.α (k + 1)) • r.d (k + 1) := by
    rw [r.x_succ (k + 1), arcStep_def, hdDot1, smul_zero, sub_zero]
  have h := r.inv_Einv_succ (k + 1); change (r.Einv (k + 2))⁻¹ = _ at h
  rw [hγk1, secantVecZ_zero] at h; exact ⟨hsb, hγk, hdDot1, hx2, h⟩

private lemma converges_to_stationary_of_tendsto (r : IsArcBFGSRun f)
    {xBar : EuclideanSpace ℝ ι} {L δ : ℝ} (hf_cont : Continuous f) (hbdd : BddBelow (range f))
    (hM_open : IsOpen M_set) (hsub : Optimization.sublevelSet f r.x₀ ⊆ M_set)
    (hf : ContDiffOn ℝ 2 f M_set) (hL : 0 < L)
    (hlip : ∀ u ∈ M_set, ∀ v ∈ M_set, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) (hδ : 0 < δ)
    (hA2 : ∀ z, f z - f xBar ≤ δ → ∀ v : ι → ℝ,
      r.m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ∧
        v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ≤ r.M * (v ⬝ᵥ v))
    (htend : Tendsto r.x atTop (nhds xBar)) :
    xBar ∈ M_set ∧ ∇ f xBar = 0 ∧ IsLocalMin f xBar ∧
      Optimization.IsStrictLocalMinOn f univ xBar ∧ Optimization.IsIsolatedLocalMinOn f univ xBar ∧
      Tendsto (fun k ↦ ∇ f (r.x k)) atTop (nhds 0) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖∇ f (r.x k)‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖∇ f (r.x k)‖) ∧
      liminf (fun k ↦ ‖∇ f (r.x k)‖) atTop = 0 ∧
      (∀ᶠ k in atTop, r.γ k = 0 ∧ r.dDot (k + 1) = 0) := by
  have hmem_sub : ∀ k, r.x k ∈ Optimization.sublevelSet f r.x₀ := by
    have h := (mem_sublevelSet_of_arcWolfe r.hσ.1 r.isDescentDirection r.x_succ r.wolfe).2
    rwa [r.x_zero] at h
  have hxBar_M := hsub ((Optimization.mem_sublevelSet_iff f r.x₀ xBar).mpr
    (le_of_tendsto ((hf_cont.tendsto xBar).comp htend) (Filter.Eventually.of_forall fun k ↦
      (Optimization.mem_sublevelSet_iff f r.x₀ (r.x k)).mp (hmem_sub k))))
  have hγ_dDot : ∀ᶠ k in atTop, r.γ k = 0 ∧ r.dDot (k + 1) = 0 :=
    (r.eventually_classical_bfgs_of_tendsto hM_open hf hxBar_M hδ hA2 htend).mono
      fun _ hk ↦ ⟨hk.2.1, hk.2.2.1⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hγ_dDot; let K : ℕ := K₀ + 1
  have hdDot_tail : ∀ j, r.dDot (j + K) = 0 := fun j ↦ by
    simpa only [K, add_assoc] using (hK₀ (j + K₀) (Nat.le_add_left K₀ j)).2
  have hdDot_ev : ∀ᶠ k in atTop, r.dDot k = 0 := eventually_atTop.mpr
    ⟨K, fun k hk ↦ by have h := hdDot_tail (k - K); rwa [Nat.sub_add_cancel hk] at h⟩
  have hsub_K : Optimization.sublevelSet f (r.x (0 + K)) ⊆ M_set := fun z hz ↦
    hsub ((Optimization.mem_sublevelSet_iff f r.x₀ z).mpr
      (((Optimization.mem_sublevelSet_iff f _ z).mp hz).trans
        ((Optimization.mem_sublevelSet_iff f r.x₀ (r.x (0 + K))).mp (hmem_sub (0 + K)))))
  have hsumm_tail := arc_zoutendijk_summable (x := fun j ↦ r.x (j + K)) (d := fun j ↦ r.d (j + K))
    (dDot := fun j ↦ r.dDot (j + K)) (α := fun j ↦ r.α (j + K)) hbdd hsub_K hL hlip
    r.hσ.1 r.hσ.2.2 (fun j ↦ r.isDescentDirection (j + K))
    (fun j ↦ by simpa only [add_right_comm j 1 K] using r.x_succ (j + K))
    (fun j ↦ r.wolfe (j + K)) fun j ↦ by
      rw [hdDot_tail j, norm_zero, mul_zero]; exact norm_nonneg _
  have hsumm := (summable_nat_add_iff K
    (f := fun k ↦ (cosSearchAngle f (r.x k) (r.d k)) ^ 2 * ‖∇ f (r.x k)‖ ^ 2)).mp hsumm_tail
  obtain ⟨δ_cos, hδ_cos, φ, hφ, hcos⟩ := r.exists_subseq_cosSearchAngle_pos hdDot_ev
  obtain ⟨htend_sub, hbdd_u, hcobdd_u, hliminf⟩ :=
    tendsto_subseq_grad_zero_of_cosSearchAngle_ge hsumm hφ hδ_cos hcos
  have hx_zero : Tendsto (fun k ↦ L * ‖r.x k - xBar‖) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr htend)).const_mul L
  have hgrad_lim : Tendsto (fun k ↦ ∇ f (r.x k)) atTop (nhds (∇ f xBar)) :=
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx_zero
        (fun _ ↦ norm_nonneg _) fun k ↦ hlip (r.x k) (hsub (hmem_sub k)) xBar hxBar_M))
  have hgrad_zero : ∇ f xBar = 0 := norm_eq_zero.mp
    (tendsto_nhds_unique ((hgrad_lim.comp hφ.tendsto_atTop).norm) htend_sub)
  obtain ⟨hloc, hstrict, hiso⟩ := local_strict_and_isolated_min_of_hessian_pos
    (hf.contDiffAt (hM_open.mem_nhds hxBar_M)) hgrad_zero r.hm
    fun v ↦ (hA2 xBar (by linarith) v).1
  exact ⟨hxBar_M, hgrad_zero, hloc, hstrict, hiso, by rwa [hgrad_zero] at hgrad_lim,
    hbdd_u, hcobdd_u, hliminf, hγ_dDot⟩

/-- **Global convergence to an isolated minimizer** under `‖s^k‖ =o[atTop] (1 / k^(1 + ε))`. -/
theorem IsArcBFGSRun.converges_to_stationary_of_step_isLittleO (r : IsArcBFGSRun f)
    {L δ ε : ℝ} (hf_cont : Continuous f) (hbdd : BddBelow (range f)) (hM_open : IsOpen M_set)
    (hsub : Optimization.sublevelSet f r.x₀ ⊆ M_set) (hf : ContDiffOn ℝ 2 f M_set) (hL : 0 < L)
    (hlip : ∀ u ∈ M_set, ∀ v ∈ M_set, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) (hε : 0 < ε)
    (ho : (fun k : ℕ ↦ ‖r.x (k + 1) - r.x k‖) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (1 + ε)))
    (hδ : 0 < δ)
    (hA2 : ∀ xBar, Tendsto r.x atTop (nhds xBar) → ∀ z, f z - f xBar ≤ δ →
      ∀ v : ι → ℝ, r.m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ∧
        v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ≤ r.M * (v ⬝ᵥ v)) :
    ∃ xBar ∈ M_set, Tendsto r.x atTop (nhds xBar) ∧ ∇ f xBar = 0 ∧ IsLocalMin f xBar ∧
      Optimization.IsStrictLocalMinOn f univ xBar ∧ Optimization.IsIsolatedLocalMinOn f univ xBar ∧
      Tendsto (fun k ↦ ∇ f (r.x k)) atTop (nhds 0) ∧ liminf (fun k ↦ ‖∇ f (r.x k)‖) atTop = 0 ∧
      (∀ᶠ k in atTop, r.γ k = 0 ∧ r.dDot (k + 1) = 0) := by
  obtain ⟨xBar, htend⟩ := exists_tendsto_of_step_isLittleO_rpow hε ho
  obtain ⟨hxM, hg0, hloc, hstr, hiso, hglim, _, _, hliminf, hγ⟩ :=
    converges_to_stationary_of_tendsto r hf_cont hbdd hM_open hsub hf hL hlip hδ
      (hA2 xBar htend) htend
  exact ⟨xBar, hxM, htend, hg0, hloc, hstr, hiso, hglim, hliminf, hγ⟩

/-- **Global and $q$-superlinear convergence of the arc-search BFGS algorithm** under error
summability `∑ k, ‖r.x k - xBar‖ < ∞` and asymptotic unit arc-step `Real.sin (r.α k) → 1`. -/
theorem IsArcBFGSRun.global_and_superlinear_convergence (r : IsArcBFGSRun f)
    {xBar : EuclideanSpace ℝ ι} {L δ : ℝ} (hf_cont : Continuous f) (hbdd : BddBelow (range f))
    (hM_open : IsOpen M_set) (hsub : Optimization.sublevelSet f r.x₀ ⊆ M_set)
    (hf : ContDiffOn ℝ 2 f M_set) (hL : 0 < L)
    (hlip : ∀ u ∈ M_set, ∀ v ∈ M_set, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) (hδ : 0 < δ)
    (hA2 : ∀ z, f z - f xBar ≤ δ → ∀ v : ι → ℝ,
      r.m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ∧
        v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ≤ r.M * (v ⬝ᵥ v))
    (hA3 : ∀ z, f z - f xBar ≤ δ → ∀ v : ι → ℝ,
      ‖WithLp.toLp 2 ((Optimization.hessianMatrix f z -
          Optimization.hessianMatrix f xBar) *ᵥ v)‖ ≤ L * ‖z - xBar‖ * ‖WithLp.toLp 2 v‖)
    (hA4 : Summable (fun k ↦ ‖r.x k - xBar‖))
    (hsin : Tendsto (fun k ↦ Real.sin (r.α k)) atTop (nhds 1)) :
    (IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖∇ f (r.x k)‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖∇ f (r.x k)‖) ∧
      liminf (fun k ↦ ‖∇ f (r.x k)‖) atTop = 0 ∧ Tendsto (fun k ↦ ∇ f (r.x k)) atTop (nhds 0)) ∧
    (Tendsto r.x atTop (nhds xBar) ∧ ∇ f xBar = 0 ∧ IsLocalMin f xBar ∧
      Optimization.IsStrictLocalMinOn f univ xBar ∧ Optimization.IsIsolatedLocalMinOn f univ xBar) ∧
    (∀ᶠ k in atTop, r.γ k = 0 ∧ r.dDot (k + 1) = 0) ∧
    ((∀ η > 0, ∀ᶠ k in atTop, ‖r.x (k + 1) - xBar‖ ≤ η * ‖r.x k - xBar‖) ∧
      Tendsto (fun k ↦ ‖r.x (k + 1) - xBar‖ / ‖r.x k - xBar‖) atTop (nhds 0)) := by
  have htend := tendsto_sub_nhds_zero_iff.mp
    (tendsto_zero_iff_norm_tendsto_zero.mpr hA4.tendsto_atTop_zero)
  obtain ⟨hxBar_M, hgrad0, hloc, hstrict, hiso, hgrad_lim, hbdd_u, hcobdd_u, hliminf, hγ_ev⟩ :=
    converges_to_stationary_of_tendsto r hf_cont hbdd hM_open hsub hf hL hlip hδ hA2 htend
  obtain ⟨rad, hrad, hball_M, hball_δ⟩ := exists_ball_subset_and_sub_le hM_open hf hxBar_M hδ
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (r.eventually_classical_bfgs_of_tendsto hM_open hf hxBar_M hδ hA2 htend)
  let K₁ : ℕ := K₀ + 1; let x' : ℕ → EuclideanSpace ℝ ι := fun k ↦ r.x (k + K₁)
  let B' : ℕ → Matrix ι ι ℝ := fun k ↦ (r.Einv (k + K₁))⁻¹
  let β' : ℕ → ℝ := fun k ↦ Real.sin (r.α (k + K₁))
  have hk_ge : ∀ k, K₀ ≤ k + K₁ := fun k ↦ (Nat.le_succ K₀).trans (Nat.le_add_left K₁ k)
  have hBsucc' : ∀ k, B' (k + 1) = Optimization.bfgsUpdate (B' k)
      ((x' (k + 1) - x' k).ofLp) ((∇ f (x' (k + 1)) - ∇ f (x' k)).ofLp) := fun k ↦ by
    dsimp only [B', x']; rw [show k + 1 + K₁ = k + K₁ + 1 by ring, r.inv_Einv_succ (k + K₁),
      (hK₀ (k + K₁) (hk_ge k)).2.1, secantVecZ_zero]
  have hs' : ∀ k, x' (k + 1) ≠ x' k := fun k ↦ by
    dsimp only [x']; rw [show k + 1 + K₁ = k + K₁ + 1 by ring]; exact r.x_succ_ne (k + K₁)
  have hys' : ∀ k,
      0 < (∇ f (x' (k + 1)) - ∇ f (x' k)).ofLp ⬝ᵥ (x' (k + 1) - x' k).ofLp := fun k ↦ by
    have hsb := (satisfiesSecantBounds_iff r.m r.M ((r.x (k + K₁ + 1) - r.x (k + K₁)).ofLp)
      ((∇ f (r.x (k + K₁ + 1)) - ∇ f (r.x (k + K₁))).ofLp)).mp (hK₀ (k + K₁) (hk_ge k)).1
    have hne : (r.x (k + K₁ + 1) - r.x (k + K₁)).ofLp ≠ 0 := fun h0 ↦
      r.x_succ_ne (k + K₁) (sub_eq_zero.mp (by ext i; exact congr_fun h0 i))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    simpa only [x', show k + 1 + K₁ = k + K₁ + 1 by ring] using
      (mul_pos r.hm (Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)).trans_le hsb.1
  have hstep' : ∀ k, B' k *ᵥ (x' (k + 1) - x' k).ofLp = -(β' k • (∇ f (x' k)).ofLp) := fun k ↦ by
    have hdDot0 : r.dDot (k + K₁) = 0 := by
      simpa only [K₁, add_assoc] using (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.2.1
    have hx_eq : x' (k + 1) - x' k = β' k • r.d (k + K₁) := by
      dsimp only [x', β']; rw [show k + 1 + K₁ = k + K₁ + 1 by ring, r.x_succ (k + K₁),
        arcStep_sub_self, hdDot0, smul_zero, sub_zero]
    have hs_lp : (x' (k + 1) - x' k).ofLp = β' k • (r.d (k + K₁)).ofLp := by rw [hx_eq]; rfl
    have hinv := nonsing_inv_mul (r.Einv (k + K₁))
      (isUnit_iff_ne_zero.mpr (r.posDef_Einv (k + K₁)).det_pos.ne')
    rw [hs_lp, mulVec_smul, congrArg WithLp.ofLp (r.d_eq (k + K₁)), mulVec_neg,
      mulVec_mulVec, hinv, one_mulVec, smul_neg]
  have hsuper' := Optimization.bfgs_superlinear_of_summable_sub (x := x') (B := B') (β := β')
    hrad hM_open hball_M hf hgrad0 r.hm (fun z hz v ↦ (hA2 z (hball_δ z hz) v).1) hL.le
    (fun z hz v ↦ hA3 z (hball_δ z hz) v) (by simpa only [B', zero_add] using r.posDef_E K₁)
    hBsucc' hs' hys' ((summable_nat_add_iff K₁).mpr hA4) hstep'
    (hsin.comp (tendsto_add_atTop_nat K₁))
  have hrate : ∀ η > 0, ∀ᶠ k in atTop, ‖r.x (k + 1) - xBar‖ ≤ η * ‖r.x k - xBar‖ := by
    intro η hη; obtain ⟨N, hN⟩ := eventually_atTop.mp (hsuper'.1 η hη)
    refine eventually_atTop.mpr ⟨N + K₁, fun k hk ↦ ?_⟩
    have h := hN (k - K₁) (Nat.le_sub_of_add_le hk); dsimp only [x'] at h
    rwa [show k - K₁ + K₁ = k by omega, show k - K₁ + 1 + K₁ = k + 1 by omega] at h
  have hquot : Tendsto (fun k ↦ ‖r.x (k + 1) - xBar‖ / ‖r.x k - xBar‖) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat K₁).mp (hsuper'.2.congr fun k ↦ by
      dsimp only [x']; rw [show k + 1 + K₁ = k + K₁ + 1 by ring])
  exact ⟨⟨hbdd_u, hcobdd_u, hliminf, hgrad_lim⟩,
    ⟨htend, hgrad0, hloc, hstrict, hiso⟩, hγ_ev, ⟨hrate, hquot⟩⟩

end SuperlinearConvergence

/-! ### 4. Intended-Domain 2D Joint Non-Vacuity Witness -/

section WitnessFin2
private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev projFin2 (i : Fin 2) : StrongDual ℝ R2 :=
  EuclideanSpace.proj (𝕜 := ℝ) i
private noncomputable def witnessRatio : ℕ → ℝ | 0 => 1 / 4 | j + 1 => (1 / 2 : ℝ) ^ (j + 2)
private noncomputable def witnessScale : ℕ → ℝ | 0 => 1 | k + 1 => witnessRatio k * witnessScale k

private lemma grad_three_fourths_norm_sq :
    let f : R2 → ℝ := fun z ↦ (3 / 4 : ℝ) * ‖z‖ ^ 2
    ContDiff ℝ 2 f ∧ (∀ z : R2, ∇ f z = (3 / 2 : ℝ) • z) ∧
      (∀ z : R2, Optimization.hessianMatrix f z =
        (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let f : R2 → ℝ := fun z ↦ (3 / 4 : ℝ) * ‖z‖ ^ 2
  have hf_eq : f = fun z : R2 ↦ (3 / 4 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2) := by
    ext z; dsimp only [f]; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [sq_abs]
  have hcd : ContDiff ℝ 2 f := hf_eq ▸ contDiff_const.mul
    (((projFin2 0).contDiff.pow 2).add ((projFin2 1).contDiff.pow 2))
  have hsq : ∀ (i : Fin 2) (z : R2),
      HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * z i) • projFin2 i) z := fun i z ↦ by
    simpa [pow_one, mul_comm] using ((projFin2 i).hasFDerivAt (x := z)).pow 2
  have hfd : ∀ z : R2,
      fderiv ℝ f z = ((3 / 2 : ℝ) * z 0) • projFin2 0 + ((3 / 2 : ℝ) * z 1) • projFin2 1 :=
    fun z ↦ by
      rw [hf_eq]; convert ((hsq 0 z).add (hsq 1 z)).const_mul (3 / 4 : ℝ) |>.fderiv using 1
      ext v; simp [projFin2]; ring
  have hgrad : ∀ z : R2, ∇ f z = (3 / 2 : ℝ) • z := fun z ↦ by
    ext j
    have h1 : (∇ f z).ofLp j = ⟪∇ f z, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      symm; simpa using EuclideanSpace.inner_single_right j (1 : ℝ) (∇ f z)
    have h2 : ⟪∇ f z, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ)) := by
      change InnerProductSpace.toDual ℝ R2 (∇ f z) (EuclideanSpace.single j (1 : ℝ)) = _
      simp [gradient]
    rw [h1, h2, hfd z]; fin_cases j <;> simp [projFin2]
  have hfd2 : ∀ z : R2, fderiv ℝ (fderiv ℝ f) z =
      ((3 / 2 : ℝ) • projFin2 0).smulRight (projFin2 0) +
        ((3 / 2 : ℝ) • projFin2 1).smulRight (projFin2 1) := fun z ↦ by
    rw [funext hfd]
    exact ((((projFin2 0).hasFDerivAt (x := z)).const_mul (3 / 2 : ℝ)).smul_const (projFin2 0)
      |>.add ((((projFin2 1).hasFDerivAt (x := z)).const_mul (3 / 2 : ℝ)).smul_const
        (projFin2 1))).fderiv
  refine ⟨hcd, hgrad, fun z ↦ ?_⟩
  ext j k; rw [Optimization.hessianMatrix_apply, hfd2 z]
  fin_cases j <;> fin_cases k <;> norm_num [projFin2]

/-- **Concrete 2D intended-domain joint non-vacuity witness** on `EuclideanSpace ℝ (Fin 2)` with
`f z = (3 / 4) * ‖z‖ ^ 2`, `x₀ = ![1, 1]`, `r.Einv 1 ≠ r.Einv 0`, Zoutendijk summability, rapid
step decay `‖s^k‖ =o[atTop] (1 / k^2)`, and $q$-superlinear convergence to `0`. -/
theorem exists_arcBFGSRun_superlinear_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (3 / 4 : ℝ) * ‖z‖ ^ 2
    ∃ r : IsArcBFGSRun f, r.x₀ = WithLp.toLp 2 ![1, 1] ∧ r.Einv 1 ≠ r.Einv 0 ∧
      (∀ k, r.α k * ‖r.dDot k‖ ≤ ‖r.d k‖) ∧
      ((fun k : ℕ ↦ ‖r.x (k + 1) - r.x k‖) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (1 + (1 : ℝ)))) ∧
      Summable (fun k ↦ ‖r.x k - 0‖) ∧ Tendsto (fun k ↦ Real.sin (r.α k)) atTop (nhds 1) ∧
      Summable (fun k ↦ (cosSearchAngle f (r.x k) (r.d k)) ^ 2 * ‖∇ f (r.x k)‖ ^ 2) ∧
      Tendsto (fun k ↦ ∇ f (r.x k)) atTop (nhds 0) ∧
      Tendsto (fun k ↦ ‖r.x (k + 1) - 0‖ / ‖r.x k - 0‖) atTop (nhds 0) := by
  let f : R2 → ℝ := fun z ↦ (3 / 4 : ℝ) * ‖z‖ ^ 2
  obtain ⟨hcd, hgrad, hHess⟩ := grad_three_fourths_norm_sq
  let x₀ : R2 := WithLp.toLp 2 ![1, 1]; let x : ℕ → R2 := fun k ↦ witnessScale k • x₀
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5 / 6, -1 / 6], ![-1 / 6, 5 / 6]]
  let α : ℕ → ℝ := fun | 0 => Real.pi / 6 | j + 1 => Real.arcsin (1 - (1 / 2 : ℝ) ^ (j + 2))
  let Einv : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then 1 else B₁
  let d : ℕ → R2 := fun k ↦ WithLp.toLp 2 (-(Einv k *ᵥ (∇ f (x k)).ofLp))
  let cd : ℕ → ℝ := fun k ↦ if k = 0 then 3 / 2 else 1
  have hx₀_sq : ‖x₀‖ ^ 2 = 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [x₀]
  have hq_pos : ∀ k, 0 < witnessRatio k := by
    rintro (_ | j) <;> (dsimp [witnessRatio]; positivity)
  have hq_le : ∀ k, witnessRatio k ≤ 1 / 4 := by
    rintro (_ | j); · norm_num [witnessRatio]
    · dsimp only [witnessRatio]; rw [show j + 2 = 2 + j by ring, pow_add]
      nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := j)]
  have hc_pos : ∀ k, 0 < witnessScale k := fun k ↦ by
    induction k with | zero => norm_num [witnessScale] | succ k ih => exact mul_pos (hq_pos k) ih
  have hc_le : ∀ k, witnessScale k ≤ (1 / 4 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num [witnessScale]
    | succ k ih => rw [pow_succ']; exact mul_le_mul (hq_le k) ih (hc_pos k).le (by norm_num)
  have hB₁_u : B₁ *ᵥ (![1, 1] : Fin 2 → ℝ) = (2 / 3 : ℝ) • (![1, 1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> norm_num [B₁, mulVec, dotProduct, Fin.sum_univ_two]
  have hd_cd : ∀ k, d k = (-cd k) • x k := by
    rintro (_ | j)
    · ext i; dsimp only [d, cd, Einv, x, witnessScale]; rw [hgrad]
      fin_cases i <;> norm_num [x₀, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i
      have hgk : (∇ f (x (j + 1))).ofLp =
          ((3 / 2 : ℝ) * witnessScale (j + 1)) • (![1, 1] : Fin 2 → ℝ) := by
        rw [hgrad]; ext l; dsimp only [x, x₀]; simp [mul_assoc]
      dsimp only [d, cd, Einv]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [hgk, mulVec_smul, hB₁_u, smul_smul]; dsimp only [x, x₀]; fin_cases i <;> simp <;> ring
  have hsin_α : Real.sin (α 0) = 1 / 2 ∧
      ∀ j, Real.sin (α (j + 1)) = 1 - (1 / 2 : ℝ) ^ (j + 2) :=
    ⟨Real.sin_pi_div_six, fun j ↦ Real.sin_arcsin
      (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := j + 2)])
      (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 2)])⟩
  have hx_q : ∀ k, x (k + 1) = witnessRatio k • x k := fun k ↦ by
    ext i; dsimp only [x, witnessScale]; simp [mul_assoc]
  have hx_succ : ∀ k, x (k + 1) = arcStep (x k) (d k) 0 (α k) := fun k ↦ by
    rw [hx_q k, arcStep_def, smul_zero, sub_zero, hd_cd k]
    rcases k with _ | j; · rw [hsin_α.1]; ext i; dsimp only [witnessRatio, cd]; simp; ring
    · rw [hsin_α.2 j]; ext i; dsimp only [witnessRatio, cd]
      simp only [Nat.succ_ne_zero, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hgrad_ne : ∀ k, ∇ f (x k) ≠ 0 := fun k h0 ↦ by
    rw [hgrad] at h0; rcases smul_eq_zero.mp h0 with h | hx0; · norm_num at h
    · rcases smul_eq_zero.mp hx0 with hc0 | hu0; · exact (hc_pos k).ne' hc0
      · have := congr_fun (congrArg WithLp.ofLp hu0) 0; norm_num [x₀] at this
  have hwolfe : ∀ k, SatisfiesArcWolfe f (x k) (d k) 0 (1 / 20) (1 / 2) (α k) := fun k ↦ by
    rw [satisfiesArcWolfe_iff, ← hx_succ k]
    have hα_bd : 0 < α k ∧ α k * cd k ≤ 2 ∧ 1 ≤ cd k := by
      rcases k with _ | j
      · dsimp only [α, cd]; simp only [↓reduceIte]
        exact ⟨by positivity, by linarith [Real.pi_lt_four], by norm_num⟩
      · have hq := hq_le (j + 1); dsimp only [witnessRatio] at hq
        have hlt := Real.arcsin_lt_pi_div_two.mpr
          (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 2)] :
            1 - (1 / 2 : ℝ) ^ (j + 2) < 1)
        dsimp only [α, cd]; simp only [Nat.succ_ne_zero, ↓reduceIte, mul_one]
        exact ⟨Real.arcsin_pos.mpr (by linarith), by linarith [Real.pi_lt_four], le_rfl⟩
    have hxk_sq : 0 < ‖x k‖ ^ 2 := by
      dsimp only [x]; rw [norm_smul, Real.norm_of_nonneg (hc_pos k).le, mul_pow, hx₀_sq]
      nlinarith [sq_pos_of_pos (hc_pos k)]
    have hin0 : ⟪∇ f (x k), d k⟫_ℝ = -(3 / 2 : ℝ) * cd k * ‖x k‖ ^ 2 := by
      rw [hgrad, hd_cd k, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]; ring
    have hin1 : ⟪d k, ∇ f (x (k + 1))⟫_ℝ = -(3 / 2 : ℝ) * cd k * witnessRatio k * ‖x k‖ ^ 2 := by
      rw [hd_cd k, hgrad, hx_q k, inner_smul_left, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq]; simp only [conj_trivial]; ring
    have hfk1 : f (x (k + 1)) = (3 / 4 : ℝ) * (witnessRatio k) ^ 2 * ‖x k‖ ^ 2 := by
      dsimp only [f]; rw [hx_q k, norm_smul, Real.norm_of_nonneg (hq_pos k).le, mul_pow]; ring
    have hcd_x : 0 ≤ cd k * ‖x k‖ ^ 2 := mul_nonneg (by linarith [hα_bd.2.2]) hxk_sq.le
    refine ⟨hα_bd.1, ?_, by rw [hin0, hin1]; nlinarith [hq_le k, hcd_x]⟩
    change f (x (k + 1)) ≤ (3 / 4 : ℝ) * ‖x k‖ ^ 2 + _; rw [hfk1, hin0]
    nlinarith [show (witnessRatio k) ^ 2 ≤ 1 / 16 by nlinarith [hq_pos k, hq_le k], hα_bd.2.1]
  have hy_step : ∀ k, (∇ f (x (k + 1)) - ∇ f (x k)).ofLp =
      (3 / 2 : ℝ) • (x (k + 1) - x k).ofLp := fun k ↦ by
    change (∇ f (x (k + 1))).ofLp - (∇ f (x k)).ofLp = _; rw [hgrad, hgrad]; ext i; simp [mul_sub]
  have hsecant : ∀ k, SatisfiesSecantBounds (1 / 2) 2 ((x (k + 1) - x k).ofLp)
      ((∇ f (x (k + 1)) - ∇ f (x k)).ofLp) := fun k ↦ by
    have hss : 0 ≤ (x (k + 1) - x k).ofLp ⬝ᵥ (x (k + 1) - x k).ofLp :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((x (k + 1) - x k).ofLp i)
    simp only [satisfiesSecantBounds_iff, hy_step k, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]; exact ⟨by linarith, by linarith⟩
  have hEinv_succ : ∀ k,
      let s := (x (k + 1) - x k).ofLp; let y := (∇ f (x (k + 1)) - ∇ f (x k)).ofLp
      Einv (k + 1) = Optimization.bfgsInvUpdate (Einv k) s (secantVecZ 0 s y) := fun k ↦ by
    dsimp only; rw [secantVecZ_zero]; set a : ℝ := witnessScale (k + 1) - witnessScale k
    have ha_ne : a ≠ 0 := sub_ne_zero.mpr (by dsimp [witnessScale]; nlinarith [hq_le k, hc_pos k])
    have hs_eq : (x (k + 1) - x k).ofLp = a • (![1, 1] : Fin 2 → ℝ) := by
      ext i; dsimp only [x, x₀, a]; fin_cases i <;> simp
    rw [show (∇ f (x (k + 1)) - ∇ f (x k)).ofLp = ((3 / 2 : ℝ) * a) • (![1, 1] : Fin 2 → ℝ) by
      rw [hy_step k, hs_eq, smul_smul], hs_eq]
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_ne
    rcases k with _ | k <;>
      { ext i j; dsimp only [Einv]; simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [Optimization.bfgsInvUpdate_apply]
        fin_cases i <;> fin_cases j <;>
          { simp [B₁, Matrix.one_apply, dotProduct, mulVec, vecMul, Fin.sum_univ_two,
              Pi.smul_apply]; field_simp [ha_ne, ha2]; ring } }
  let r : IsArcBFGSRun f :=
    { m := 1 / 2, M := 2, σ₁ := 1 / 20, σ₂ := 1 / 2, hm := by norm_num, hm1 := by norm_num,
      h1M := by norm_num, hσ := ⟨by norm_num, by norm_num, by norm_num⟩, x₀ := x₀, x := x, d := d,
      dDot := fun _ ↦ 0, Einv := Einv, α := α, γ := fun _ ↦ 0,
      x_zero := by dsimp only [x, witnessScale]; exact one_smul ℝ x₀,
      Einv_zero := rfl, dDot_zero := rfl, grad_ne_zero := hgrad_ne, d_eq := fun _ ↦ rfl,
      wolfe := hwolfe, x_succ := hx_succ,
      gamma_in_range := fun k ↦ (inGammaRange_iff_Icc_of_satisfiesSecantBounds (by norm_num)
        (hsecant k)).mpr ⟨le_rfl, zero_le_one⟩,
      gamma_zero_of_secant := fun _ _ ↦ rfl, Einv_succ := hEinv_succ,
      dDot_succ_of_gamma_zero := fun _ _ ↦ rfl }
  have hEinv_ne : r.Einv 1 ≠ r.Einv 0 := fun heq ↦ by
    have h00 := congr_fun (congr_fun heq 0) 0; dsimp only [r, Einv, B₁] at h00; norm_num at h00
  have hα_small : ∀ k, r.α k * ‖r.dDot k‖ ≤ ‖r.d k‖ := fun k ↦ by
    dsimp only [r]; rw [norm_zero, mul_zero]; exact norm_nonneg _
  have hx_norm_le : ∀ k, ‖r.x k - 0‖ ≤ (1 / 4 : ℝ) ^ k * ‖x₀‖ := fun k ↦ by
    dsimp only [r, x]; rw [sub_zero, norm_smul, Real.norm_of_nonneg (hc_pos k).le]
    exact mul_le_mul_of_nonneg_right (hc_le k) (norm_nonneg x₀)
  have hsumm_x : Summable (fun k ↦ ‖r.x k - 0‖) := Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hx_norm_le
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖x₀‖)
  have ho_step : (fun k : ℕ ↦ ‖r.x (k + 1) - r.x k‖) =o[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ (1 + (1 : ℝ))) := by
    rw [isLittleO_iff_tendsto']
    · have hgeom : Tendsto
          (fun k : ℕ ↦ (2 * ‖x₀‖) * ((k : ℝ) ^ 2 * (1 / 4 : ℝ) ^ k)) atTop (nhds 0) := by
        simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one 2
          (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul (2 * ‖x₀‖)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
        (Filter.Eventually.of_forall fun k ↦ div_nonneg (norm_nonneg _)
          (div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg k) _))) ?_
      filter_upwards [eventually_ge_atTop 1] with k _
      have hrpow_eq : (k : ℝ) ^ (1 + (1 : ℝ)) = (k : ℝ) ^ (2 : ℕ) := by
        rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h1 : ‖r.x (k + 1)‖ ≤ (1 / 4 : ℝ) ^ k * ‖x₀‖ := by
        have h := hx_norm_le (k + 1); rw [sub_zero, pow_succ] at h
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k, norm_nonneg x₀]
      have hstep_le : ‖r.x (k + 1) - r.x k‖ ≤ 2 * ‖x₀‖ * (1 / 4 : ℝ) ^ k := by
        have h0 := hx_norm_le k; rw [sub_zero] at h0; linarith [norm_sub_le (r.x (k + 1)) (r.x k)]
      rw [hrpow_eq, div_div_eq_mul_div, div_one]
      exact (mul_le_mul_of_nonneg_right hstep_le (sq_nonneg _)).trans_eq (by ring)
    · filter_upwards [eventually_ge_atTop 1] with k hk hdiv0
      exact absurd hdiv0 (one_div_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).ne')
  have hsin_lim : Tendsto (fun k ↦ Real.sin (r.α k)) atTop (nhds 1) := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat 2)
    dsimp only [Function.comp_def] at hpow
    have hlim : Tendsto (fun j : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (j + 2)) atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hpow
    exact hlim.congr fun j ↦ (hsin_α.2 j).symm
  have hbdd : BddBelow (range f) := ⟨0, by rintro _ ⟨z, rfl⟩; dsimp only [f]; positivity⟩
  have hlip : ∀ u ∈ (univ : Set R2), ∀ v ∈ (univ : Set R2),
      ‖∇ f u - ∇ f v‖ ≤ (3 / 2 : ℝ) * ‖u - v‖ := fun u _ v _ ↦ by
    rw [hgrad u, hgrad v, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hA2 : ∀ z : R2, f z - f 0 ≤ 1 → ∀ v : Fin 2 → ℝ,
      r.m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ∧
        v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ≤ r.M * (v ⬝ᵥ v) := fun z _ v ↦ by
    rw [hHess z, Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    dsimp only [r]; exact ⟨by linarith, by linarith⟩
  have hA3 : ∀ z : R2, f z - f 0 ≤ 1 → ∀ v : Fin 2 → ℝ,
      ‖WithLp.toLp 2 ((Optimization.hessianMatrix f z - Optimization.hessianMatrix f 0) *ᵥ v)‖ ≤
        (3 / 2 : ℝ) * ‖z - 0‖ * ‖WithLp.toLp 2 v‖ := fun z _ v ↦ by
    rw [hHess z, hHess 0, sub_self, Matrix.zero_mulVec]
    change ‖(0 : R2)‖ ≤ _; rw [norm_zero]; positivity
  have hmain := r.global_and_superlinear_convergence (M_set := univ) (xBar := 0) (L := 3 / 2)
    (δ := 1) hcd.continuous hbdd isOpen_univ (subset_univ _) hcd.contDiffOn (by norm_num) hlip
    zero_lt_one hA2 hA3 hsumm_x hsin_lim
  have hzou := r.summable_cosSearchAngle_sq_mul_norm_grad_sq hbdd (subset_univ _)
    (by norm_num) hlip hα_small
  exact ⟨r, rfl, hEinv_ne, hα_small, ho_step, hsumm_x, hsin_lim, hzou, hmain.1.2.2.2,
    hmain.2.2.2.2⟩

end WitnessFin2

end Papers.arxiv_2606_01506
