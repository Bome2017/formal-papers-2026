module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theophilus Amaefuna, Hitesh Vaidya,
   Anshuman Chhabra, Ankur Mali, "Curvature-Weighted Capacity Allocation: A Minimum Description
   Length Framework for Layer-Adaptive Large Language Model Optimization", arXiv:2603.00910
   (v3), https://arxiv.org/abs/2603.00910. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2603_00910.CapacityAllocation
public import TauCeti.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Transfer Stability Under Score Drift

Formalization in Lean with standard Lean axioms of Appendix C (`\label{sec:transfer}`, lines
1591–1784 of `camera_ready.tex`) for abstract convex transfer stability and the logarithmic
capacity allocation program of:

* Theophilus Amaefuna, Hitesh Vaidya, Anshuman Chhabra, Ankur Mali,
  *Curvature-Weighted Capacity Allocation: A Minimum Description Length Framework for
  Layer-Adaptive Large Language Model Optimization*, arXiv:2603.00910 (v3).

## Main declarations

* `transferRegret` (`_def`, `_self`, `_nonneg`): transfer regret $\mathrm{Regret}_{A \to B}$.
* `inner_gradient_sub_nonneg_of_isMinOn`, `strongMonoOn_gradient_of_strongConvexOn`,
  `descent_lemma_of_lipschitzOn_grad`: constrained variational optimality on convex sets,
  gradient strong monotonicity from `StrongConvexOn`, and the quadratic descent lemma.
* `minimizer_drift_le`, `minimizer_drift_of_kkt`, `transfer_regret_le_sharp`,
  `transfer_regret_of_kkt_sharp`, `transfer_regret_le`, `transfer_regret_of_kkt`,
  `transfer_regret_interior_le`, `euclidean_norm_sub_sq_le_sum_sq`,
  `transfer_regret_le_of_coord_bound`, `transfer_regret_sharp_le_of_coord_bound`:
  minimizer drift sensitivity, sharp $L_{xq}^2 / (2\sigma)$ and condition-number
  $L_x L_{xq}^2 / (2\sigma^2)$ regret bounds on convex sets via variational optimality and
  KKT normal-cone conditions (interior and boundary validity), explicit two-step interior proof,
  and coordinate-wise drift bounds on `EuclideanSpace ℝ (Fin K)`.
* `convex_euclideanBox`, `strongConvexOn_euclidean_sum_of_coord`,
  `hasGradientAt_sum_comp_coord`, `euclidean_norm_sub_le_mul_of_coord`,
  `abs_rpow_sub_le_of_mem_Icc_of_pos`, `abs_rpow_sub_le_of_mem_Icc`, `regret_sharp_coeff_id`,
  `regret_cond_coeff_id`, `scoreBox` (`_def`, `mem_scoreBox_iff`, `convex_scoreBox`,
  `normQualityScore_mem_scoreBox`), `scoreSimplex` (`_def`, `mem_scoreSimplex_iff`,
  `convex_scoreSimplex`, `scoreSimplex_subset_scoreBox`, `normQualityScore_mem_scoreSimplex`,
  `smoothedQualityScore_mem_scoreSimplex`): Euclidean coordinate helpers, power-map Lipschitz
  bounds on $[q_{\min}, 1]$ for arbitrary $p > 0$, positive normalized score hypercube
  $[q_{\min}, 1]^K$, and lower-bounded score simplex $\Delta_K(q_{\min})$.
* `allocBox`, `allocBoundedFeasibleSet`, `gradLogAllocObj`, `hasGradientAt_logAllocObj`,
  `logAllocObj_strongConvexModulus_pos`, `strongConvexOn_logAllocObj_box`,
  `strongConvexOn_logAllocObj_feasible`, `lipschitzOn_grad_logAllocObj`,
  `lipschitzOnWith_grad_logAllocObj`, `score_grad_lipschitz_logAllocObj_of_nonneg`,
  `score_grad_lipschitz_logAllocObj_of_pos`, `score_grad_lipschitz_logAllocObj`,
  `alloc_transfer_regret_sharp_le`, `alloc_transfer_regret_sharp_le_of_one_le`,
  `alloc_transfer_regret_le`, `alloc_transfer_regret_waterfill_le`,
  `alloc_transfer_regret_simplex_le`: regularity ($\sigma = \gamma q_{\min}^\beta / (1 +
  E_{\max})^2$, $L_x = \gamma$, $L_{xq} = \gamma \beta \max\{1, q_{\min}^{\beta - 1}\}$ for
  $\beta \ge 0$) and sharp $L_{xq}^2 / (2\sigma)$ transfer regret bounds for logarithmic capacity
  allocation over `scoreBox` and `scoreSimplex`.

## Source correspondence (`camera_ready.tex`)

* Appendix C: `transferRegret`,
  `transferRegret_def`, `transferRegret_self`, `transferRegret_nonneg`.
* Appendix C (Regularity domain $\Delta_K(q_{\min})$): `scoreSimplex`, `scoreSimplex_def`,
  `mem_scoreSimplex_iff`, `convex_scoreSimplex`, `scoreSimplex_subset_scoreBox`,
  `normQualityScore_mem_scoreSimplex`, `smoothedQualityScore_mem_scoreSimplex`.
* Appendix C: `transfer_regret_le_sharp`,
  `transfer_regret_sharp_le_of_coord_bound`, `transfer_regret_le`, `transfer_regret_interior_le`,
  `transfer_regret_le_of_coord_bound`.
* Appendix C (Interpretation and boundary validity): `inner_gradient_sub_nonneg_of_isMinOn`,
  `minimizer_drift_le`, `minimizer_drift_of_kkt`, `transfer_regret_of_kkt_sharp`,
  `transfer_regret_of_kkt`, `transfer_regret_le_sharp`, `transfer_regret_le`.
* Appendix C (Concrete allocation program regularity and sharp transfer bounds):
  `strongConvexOn_logAllocObj_box`, `strongConvexOn_logAllocObj_feasible`,
  `lipschitzOn_grad_logAllocObj`, `lipschitzOnWith_grad_logAllocObj`,
  `score_grad_lipschitz_logAllocObj_of_nonneg`, `score_grad_lipschitz_logAllocObj_of_pos`,
  `score_grad_lipschitz_logAllocObj`, `alloc_transfer_regret_sharp_le`,
  `alloc_transfer_regret_sharp_le_of_one_le`, `alloc_transfer_regret_le`,
  `alloc_transfer_regret_waterfill_le`, `alloc_transfer_regret_simplex_le`.

## Formalization notes

* In `camera_ready.tex` (v3, Appendix C), the main transfer-regret
  theorem proves the sharp $L_{xq}^2 / (2\sigma)$ bound directly from strong convexity and
  variational optimality across interior and boundary solutions, avoiding the extra condition
  factor $L_x / \sigma$. Accordingly, `alloc_transfer_regret_sharp_le`,
  `alloc_transfer_regret_le`, `alloc_transfer_regret_waterfill_le`, and
  `alloc_transfer_regret_simplex_le` state the sharp $L_{xq}^2 / (2\sigma)$ bound for all
  $\beta \ge 0$ (using $L_{xq} = \gamma \beta \max\{1, q_{\min}^{\beta - 1}\}$, which vanishes
  at $\beta = 0$ since $q_k^0 = 1$ makes the gradient independent of $q$), while the abstract
  condition-number bounds `transfer_regret_le`, `transfer_regret_of_kkt`, and
  `transfer_regret_interior_le` remain available as general corollaries.
* The quadratic pruning transfer stability results and two-layer boundary transfer benchmarks
  live in `Papers.arxiv_2603_00910.PruningTransferStability`.
-/

public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2603_00910

section AbstractTransferStability

/-- Transfer regret `J (xHat qA) qB - J (xHat qB) qB` when deploying `xHat qA` on task `qB`. -/
@[expose] def transferRegret {E Q : Type*} (J : E → Q → ℝ) (xHat : Q → E) (qA qB : Q) : ℝ :=
  J (xHat qA) qB - J (xHat qB) qB

@[grind =]
theorem transferRegret_def {E Q : Type*} (J : E → Q → ℝ) (xHat : Q → E) (qA qB : Q) :
    transferRegret J xHat qA qB = J (xHat qA) qB - J (xHat qB) qB := rfl

theorem transferRegret_self {E Q : Type*} (J : E → Q → ℝ) (xHat : Q → E) (q : Q) :
    transferRegret J xHat q q = 0 := sub_self _

theorem transferRegret_nonneg {E Q : Type*} {J : E → Q → ℝ} {xHat : Q → E} {X : Set E}
    {qA qB : Q} (hxA : xHat qA ∈ X) (hminB : IsMinOn (fun x ↦ J x qB) X (xHat qB)) :
    0 ≤ transferRegret J xHat qA qB := sub_nonneg.mpr (hminB hxA)

/-- First-order variational optimality condition for a constrained minimizer `x` of `f` over a
convex set `X` in a real Hilbert space: `0 ≤ ⟪g, y - x⟫` for every `y ∈ X`. -/
theorem inner_gradient_sub_nonneg_of_isMinOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} (hX : Convex ℝ X) {f : E → ℝ} {g x y : E}
    (hx : x ∈ X) (hy : y ∈ X) (hmin : IsMinOn f X x) (hg : HasGradientAt f g x) :
    0 ≤ ⟪g, y - x⟫ := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hx0 : x + (0 : ℝ) • (y - x) = x := by simp
  have hcomp : HasDerivAt φ ⟪g, y - x⟫ 0 := by
    change HasDerivAt (f ∘ fun t : ℝ ↦ x + t • (y - x)) ⟪g, y - x⟫ 0
    simpa [InnerProductSpace.toDual_apply_apply] using
      (hx0 ▸ hg.hasFDerivAt).comp_hasDerivAt 0 hline
  have htend : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪g, y - x⟫) :=
    (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsGT_le_nhdsNE 0)
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ slope φ 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field, sub_zero]
    have hz : x + t • (y - x) ∈ X := hX.add_smul_sub_mem hx hy (Ioo_subset_Icc_self ht)
    have hle : φ 0 ≤ φ t := by simpa [φ] using hmin hz
    exact div_nonneg (sub_nonneg.mpr hle) ht.1.le
  exact ge_of_tendsto htend hnonneg

/-- Strong monotonicity of gradients on a convex set: if `f` is `σ`-strongly convex on `X`
and has gradients `gx` at `x ∈ X` and `gy` at `y ∈ X`, then
`σ * ‖x - y‖ ^ 2 ≤ ⟪gx - gy, x - y⟫`. -/
theorem strongMonoOn_gradient_of_strongConvexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {σ : ℝ} {f : E → ℝ} {gx gy x y : E}
    (hf : StrongConvexOn X σ f) (hx : x ∈ X) (hy : y ∈ X)
    (hgx : HasGradientAt f gx x) (hgy : HasGradientAt f gy y) :
    σ * ‖x - y‖ ^ 2 ≤ ⟪gx - gy, x - y⟫ := by
  have h1 := hf.add_add_le_of_hasFDerivWithinAt hx hy hgx.hasFDerivAt.hasFDerivWithinAt
  have h2 := hf.add_add_le_of_hasFDerivWithinAt hy hx hgy.hasFDerivAt.hasFDerivWithinAt
  simp only [InnerProductSpace.toDual_apply_apply] at h1 h2
  have hnorm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  have hsub : y - x = -(x - y) := (neg_sub x y).symm
  rw [hnorm, hsub, inner_neg_right] at h1
  have hinner : ⟪gx - gy, x - y⟫ = ⟪gx, x - y⟫ - ⟪gy, x - y⟫ :=
    inner_sub_left gx gy (x - y)
  linarith

/-- Quadratic descent lemma on a convex set `X`: if `f` has gradient `g z` at every `z ∈ X`
and `g` is `L_x`-Lipschitz on `X`, then for all `x, y ∈ X`,
`f y ≤ f x + ⟪g x, y - x⟫ + (L_x / 2) * ‖y - x‖ ^ 2`. -/
theorem descent_lemma_of_lipschitzOn_grad {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} (hX : Convex ℝ X) {f : E → ℝ} {g : E → E} {L_x : ℝ} {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) (hg : ∀ z ∈ X, HasGradientAt f (g z) z)
    (hLip : ∀ u ∈ X, ∀ v ∈ X, ‖g u - g v‖ ≤ L_x * ‖u - v‖) :
    f y ≤ f x + ⟪g x, y - x⟫ + (L_x / 2) * ‖y - x‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦
    (L_x / 2) * ‖y - x‖ ^ 2 * t ^ 2 - f (x + t • (y - x)) + t * ⟪g x, y - x⟫
  let ψ' : ℝ → ℝ := fun t ↦
    L_x * ‖y - x‖ ^ 2 * t - ⟪g (x + t • (y - x)), y - x⟫ + ⟪g x, y - x⟫
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hz : x + t • (y - x) ∈ X := hX.add_smul_sub_mem hx hy ht
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hf_t : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
        ⟪g (x + t • (y - x)), y - x⟫ t := by
      change HasDerivAt (f ∘ fun s : ℝ ↦ x + s • (y - x)) ⟪g (x + t • (y - x)), y - x⟫ t
      simpa [InnerProductSpace.toDual_apply_apply] using
        (hg (x + t • (y - x)) hz).hasFDerivAt.comp_hasDerivAt t hline
    have hq_t : HasDerivAt (fun s : ℝ ↦ (L_x / 2) * ‖y - x‖ ^ 2 * s ^ 2)
        ((L_x / 2) * ‖y - x‖ ^ 2 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul ((L_x / 2) * ‖y - x‖ ^ 2))
    have hl_t : HasDerivAt (fun s : ℝ ↦ s * ⟪g x, y - x⟫) ⟪g x, y - x⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, y - x⟫
    convert (hq_t.sub hf_t).add hl_t using 1
    simp only [ψ']
    ring
  have hcont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hderiv_int : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt ψ (ψ' t) (interior (Set.Icc (0 : ℝ) 1)) t :=
    fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ ψ' t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hz : x + t • (y - x) ∈ X := hX.add_smul_sub_mem hx hy ht_icc
    have hcs : ⟪g (x + t • (y - x)) - g x, y - x⟫ ≤
        ‖g (x + t • (y - x)) - g x‖ * ‖y - x‖ :=
      real_inner_le_norm _ _
    have hlip_z : ‖g (x + t • (y - x)) - g x‖ ≤ L_x * ‖(x + t • (y - x)) - x‖ :=
      hLip (x + t • (y - x)) hz x hx
    have hzx : ‖(x + t • (y - x)) - x‖ = t * ‖y - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_icc.1]
    have hmul : ‖g (x + t • (y - x)) - g x‖ * ‖y - x‖ ≤ L_x * ‖y - x‖ ^ 2 * t := by
      calc
        ‖g (x + t • (y - x)) - g x‖ * ‖y - x‖
            ≤ (L_x * ‖(x + t • (y - x)) - x‖) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right hlip_z (norm_nonneg _)
        _ = L_x * ‖y - x‖ ^ 2 * t := by rw [hzx]; ring
    have hinner : ⟪g (x + t • (y - x)) - g x, y - x⟫ =
        ⟪g (x + t • (y - x)), y - x⟫ - ⟪g x, y - x⟫ :=
      inner_sub_left _ _ _
    simp only [ψ']
    linarith
  have hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont hderiv_int hnonneg
  have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [ψ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_smul,
    add_zero, one_pow, mul_one, one_smul, add_sub_cancel] at h01
  linarith

private lemma inner_nonneg_of_kkt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g x y μ : E} (hkkt : g + μ = 0) (hcone : ⟪μ, y - x⟫ ≤ 0) :
    0 ≤ ⟪g, y - x⟫ := by
  have hg : g = -μ := eq_neg_of_add_eq_zero_left hkkt
  rw [hg, inner_neg_left]
  linarith

private lemma minimizer_drift_of_variational {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Q]
    {X : Set E} {σ L_xq : ℝ} (hσ : 0 < σ) (hLxq : 0 ≤ L_xq)
    {J : E → Q → ℝ} {g : E → Q → E} {qA qB : Q} {xA xB : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxA_B : HasGradientAt (fun x ↦ J x qB) (g xA qB) xA)
    (hgxB_B : HasGradientAt (fun x ↦ J x qB) (g xB qB) xB)
    (hviA : 0 ≤ ⟪g xA qA, xB - xA⟫)
    (hviB : 0 ≤ ⟪g xB qB, xA - xB⟫)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖) :
    ‖xA - xB‖ ≤ (L_xq / σ) * ‖qA - qB‖ := by
  rcases eq_or_ne xA xB with rfl | hne
  · rw [sub_self, norm_zero]
    exact mul_nonneg (div_nonneg hLxq hσ.le) (norm_nonneg _)
  · have hpos : 0 < ‖xA - xB‖ := norm_sub_pos_iff.mpr hne
    have hsmono := strongMonoOn_gradient_of_strongConvexOn hscB hxA hxB hgxA_B hgxB_B
    have hviA' : ⟪g xA qA, xA - xB⟫ ≤ 0 := by
      have hneg : xB - xA = -(xA - xB) := (neg_sub xA xB).symm
      rw [hneg, inner_neg_right] at hviA
      linarith
    have hsplit : ⟪g xA qB - g xB qB, xA - xB⟫ =
        ⟪g xA qB - g xA qA, xA - xB⟫ + ⟪g xA qA, xA - xB⟫ - ⟪g xB qB, xA - xB⟫ := by
      simp only [inner_sub_left]
      ring
    have hcs : ⟪g xA qB - g xA qA, xA - xB⟫ ≤ ‖g xA qB - g xA qA‖ * ‖xA - xB‖ :=
      real_inner_le_norm _ _
    have hq_mul : ‖g xA qB - g xA qA‖ * ‖xA - xB‖ ≤ (L_xq * ‖qA - qB‖) * ‖xA - xB‖ :=
      mul_le_mul_of_nonneg_right hLip_q (norm_nonneg _)
    have hquad : σ * ‖xA - xB‖ ^ 2 ≤ (L_xq * ‖qA - qB‖) * ‖xA - xB‖ := by
      linarith
    have hlin : σ * ‖xA - xB‖ ≤ L_xq * ‖qA - qB‖ := by
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
    linarith

/-- Minimizer drift sensitivity under score drift: for constrained minimizers `xA, xB` on a
convex set `X` (interior or boundary), `‖xA - xB‖ ≤ (L_xq / σ) * ‖qA - qB‖`. -/
theorem minimizer_drift_le {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Q]
    {X : Set E} (hX : Convex ℝ X) {σ L_xq : ℝ} (hσ : 0 < σ) (hLxq : 0 ≤ L_xq)
    {J : E → Q → ℝ} {g : E → Q → E} {qA qB : Q} {xA xB : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxA_A : HasGradientAt (fun x ↦ J x qA) (g xA qA) xA)
    (hgxA_B : HasGradientAt (fun x ↦ J x qB) (g xA qB) xA)
    (hgxB_B : HasGradientAt (fun x ↦ J x qB) (g xB qB) xB)
    (hminA : IsMinOn (fun x ↦ J x qA) X xA)
    (hminB : IsMinOn (fun x ↦ J x qB) X xB)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖) :
    ‖xA - xB‖ ≤ (L_xq / σ) * ‖qA - qB‖ :=
  minimizer_drift_of_variational hσ hLxq hxA hxB hscB hgxA_B hgxB_B
    (inner_gradient_sub_nonneg_of_isMinOn hX hxA hxB hminA hgxA_A)
    (inner_gradient_sub_nonneg_of_isMinOn hX hxB hxA hminB hgxB_B) hLip_q

/-- Minimizer drift sensitivity under KKT normal-cone optimality (Appendix C boundary validity):
if `g xA qA + μA = 0` with `⟪μA, xB - xA⟫ ≤ 0` and `g xB qB + μB = 0` with `⟪μB, xA - xB⟫ ≤ 0`,
then `‖xA - xB‖ ≤ (L_xq / σ) * ‖qA - qB‖`. -/
theorem minimizer_drift_of_kkt {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Q]
    {X : Set E} {σ L_xq : ℝ} (hσ : 0 < σ) (hLxq : 0 ≤ L_xq)
    {J : E → Q → ℝ} {g : E → Q → E} {qA qB : Q} {xA xB μA μB : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxA_B : HasGradientAt (fun x ↦ J x qB) (g xA qB) xA)
    (hgxB_B : HasGradientAt (fun x ↦ J x qB) (g xB qB) xB)
    (hkktA : g xA qA + μA = 0) (hconeA : ⟪μA, xB - xA⟫ ≤ 0)
    (hkktB : g xB qB + μB = 0) (hconeB : ⟪μB, xA - xB⟫ ≤ 0)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖) :
    ‖xA - xB‖ ≤ (L_xq / σ) * ‖qA - qB‖ :=
  minimizer_drift_of_variational hσ hLxq hxA hxB hscB hgxA_B hgxB_B
    (inner_nonneg_of_kkt hkktA hconeA) (inner_nonneg_of_kkt hkktB hconeB) hLip_q

private lemma transfer_regret_sharp_of_variational {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Q]
    {X : Set E} {σ L_xq : ℝ} (hσ : 0 < σ)
    {J : E → Q → ℝ} {g : E → Q → E} {qA qB : Q} {xA xB : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxA_B : HasGradientAt (fun x ↦ J x qB) (g xA qB) xA)
    (hviA : 0 ≤ ⟪g xA qA, xB - xA⟫)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖) :
    J xA qB - J xB qB ≤ (L_xq ^ 2 / (2 * σ)) * ‖qA - qB‖ ^ 2 := by
  have hsc := hscB.add_add_le_of_hasFDerivWithinAt hxA hxB hgxA_B.hasFDerivAt.hasFDerivWithinAt
  simp only [InnerProductSpace.toDual_apply_apply] at hsc
  have hnorm : ‖xB - xA‖ = ‖xA - xB‖ := norm_sub_rev xB xA
  have hsub : xB - xA = -(xA - xB) := (neg_sub xA xB).symm
  rw [hnorm, hsub, inner_neg_right] at hsc
  rw [hsub, inner_neg_right] at hviA
  have hsplit : ⟪g xA qB, xA - xB⟫ =
      ⟪g xA qB - g xA qA, xA - xB⟫ + ⟪g xA qA, xA - xB⟫ := by
    rw [inner_sub_left]
    ring
  have hcs : ⟪g xA qB - g xA qA, xA - xB⟫ ≤ ‖g xA qB - g xA qA‖ * ‖xA - xB‖ :=
    real_inner_le_norm _ _
  have hq_mul : ‖g xA qB - g xA qA‖ * ‖xA - xB‖ ≤ (L_xq * ‖qA - qB‖) * ‖xA - xB‖ :=
    mul_le_mul_of_nonneg_right hLip_q (norm_nonneg _)
  have hquad : J xA qB - J xB qB ≤
      (L_xq * ‖qA - qB‖) * ‖xA - xB‖ - (σ / 2) * ‖xA - xB‖ ^ 2 := by
    linarith
  set a : ℝ := L_xq * ‖qA - qB‖
  set r : ℝ := ‖xA - xB‖
  have hsq : 0 ≤ (σ / 2) * (r - a / σ) ^ 2 := by positivity
  have hid : a ^ 2 / (2 * σ) - (a * r - (σ / 2) * r ^ 2) = (σ / 2) * (r - a / σ) ^ 2 := by
    field_simp [hσ.ne']
    ring
  have ha2 : a ^ 2 / (2 * σ) = (L_xq ^ 2 / (2 * σ)) * ‖qA - qB‖ ^ 2 := by
    simp only [a]
    ring
  linarith

/-- Sharp transfer regret bound valid on any convex feasible set `X` (interior or boundary):
`J xA qB - J xB qB ≤ (L_xq ^ 2 / (2 * σ)) * ‖qA - qB‖ ^ 2`. -/
theorem transfer_regret_le_sharp {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Q]
    {X : Set E} (hX : Convex ℝ X) {σ L_xq : ℝ} (hσ : 0 < σ)
    {J : E → Q → ℝ} {g : E → Q → E} {qA qB : Q} {xA xB : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxA_A : HasGradientAt (fun x ↦ J x qA) (g xA qA) xA)
    (hgxA_B : HasGradientAt (fun x ↦ J x qB) (g xA qB) xA)
    (hminA : IsMinOn (fun x ↦ J x qA) X xA)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖) :
    J xA qB - J xB qB ≤ (L_xq ^ 2 / (2 * σ)) * ‖qA - qB‖ ^ 2 :=
  transfer_regret_sharp_of_variational hσ hxA hxB hscB hgxA_B
    (inner_gradient_sub_nonneg_of_isMinOn hX hxA hxB hminA hgxA_A) hLip_q

/-- Sharp transfer regret bound under KKT normal-cone optimality (Appendix C boundary validity):
if `g xA qA + μA = 0` with `⟪μA, xB - xA⟫ ≤ 0`, then
`J xA qB - J xB qB ≤ (L_xq ^ 2 / (2 * σ)) * ‖qA - qB‖ ^ 2`. -/
theorem transfer_regret_of_kkt_sharp {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Q]
    {X : Set E} {σ L_xq : ℝ} (hσ : 0 < σ)
    {J : E → Q → ℝ} {g : E → Q → E} {qA qB : Q} {xA xB μA : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxA_B : HasGradientAt (fun x ↦ J x qB) (g xA qB) xA)
    (hkktA : g xA qA + μA = 0) (hconeA : ⟪μA, xB - xA⟫ ≤ 0)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖) :
    J xA qB - J xB qB ≤ (L_xq ^ 2 / (2 * σ)) * ‖qA - qB‖ ^ 2 :=
  transfer_regret_sharp_of_variational hσ hxA hxB hscB hgxA_B
    (inner_nonneg_of_kkt hkktA hconeA) hLip_q

private lemma transfer_regret_of_variational {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Q]
    {X : Set E} {σ L_x L_xq : ℝ} (hσ : 0 < σ) (hLx : 0 ≤ L_x)
    {J : E → Q → ℝ} {g : E → Q → E} {qA qB : Q} {xA xB : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxA_B : HasGradientAt (fun x ↦ J x qB) (g xA qB) xA)
    (hgxB_B : HasGradientAt (fun x ↦ J x qB) (g xB qB) xB)
    (hviA : 0 ≤ ⟪g xA qA, xB - xA⟫)
    (hLip_x : ∀ x ∈ X, ∀ y ∈ X, ‖g x qB - g y qB‖ ≤ L_x * ‖x - y‖)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖) :
    J xA qB - J xB qB ≤ (L_x * L_xq ^ 2 / (2 * σ ^ 2)) * ‖qA - qB‖ ^ 2 := by
  rcases eq_or_ne xA xB with rfl | hne
  · rw [sub_self]
    positivity
  · have hsharp := transfer_regret_sharp_of_variational hσ hxA hxB hscB hgxA_B hviA hLip_q
    have hsmono := strongMonoOn_gradient_of_strongConvexOn hscB hxA hxB hgxA_B hgxB_B
    have hcs : ⟪g xA qB - g xB qB, xA - xB⟫ ≤ ‖g xA qB - g xB qB‖ * ‖xA - xB‖ :=
      real_inner_le_norm _ _
    have hlip : ‖g xA qB - g xB qB‖ * ‖xA - xB‖ ≤ (L_x * ‖xA - xB‖) * ‖xA - xB‖ :=
      mul_le_mul_of_nonneg_right (hLip_x xA hxA xB hxB) (norm_nonneg _)
    have hpos_sq : 0 < ‖xA - xB‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    have hσ_le : σ ≤ L_x := by
      have h1 : σ * ‖xA - xB‖ ^ 2 ≤ L_x * ‖xA - xB‖ ^ 2 := by linarith
      exact le_of_mul_le_mul_right h1 hpos_sq
    have hcoeff : L_xq ^ 2 / (2 * σ) ≤ L_x * L_xq ^ 2 / (2 * σ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : σ * (2 * σ * L_xq ^ 2) ≤ L_x * (2 * σ * L_xq ^ 2) :=
        mul_le_mul_of_nonneg_right hσ_le (by positivity)
      linarith
    exact hsharp.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

/-- Condition-number transfer regret bound valid on any convex feasible set `X` (interior or
boundary): `J xA qB - J xB qB ≤ (L_x * L_xq ^ 2 / (2 * σ ^ 2)) * ‖qA - qB‖ ^ 2`. -/
theorem transfer_regret_le {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Q]
    {X : Set E} (hX : Convex ℝ X) {σ L_x L_xq : ℝ} (hσ : 0 < σ) (hLx : 0 ≤ L_x)
    {J : E → Q → ℝ} {g : E → Q → E} {qA qB : Q} {xA xB : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxA_A : HasGradientAt (fun x ↦ J x qA) (g xA qA) xA)
    (hgxA_B : HasGradientAt (fun x ↦ J x qB) (g xA qB) xA)
    (hgxB_B : HasGradientAt (fun x ↦ J x qB) (g xB qB) xB)
    (hminA : IsMinOn (fun x ↦ J x qA) X xA)
    (hLip_x : ∀ x ∈ X, ∀ y ∈ X, ‖g x qB - g y qB‖ ≤ L_x * ‖x - y‖)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖) :
    J xA qB - J xB qB ≤ (L_x * L_xq ^ 2 / (2 * σ ^ 2)) * ‖qA - qB‖ ^ 2 :=
  transfer_regret_of_variational hσ hLx hxA hxB hscB hgxA_B hgxB_B
    (inner_gradient_sub_nonneg_of_isMinOn hX hxA hxB hminA hgxA_A) hLip_x hLip_q

/-- Condition-number transfer regret bound under KKT normal-cone optimality (Appendix C boundary
validity): if `g xA qA + μA = 0` with `⟪μA, xB - xA⟫ ≤ 0`, then
`J xA qB - J xB qB ≤ (L_x * L_xq ^ 2 / (2 * σ ^ 2)) * ‖qA - qB‖ ^ 2`. -/
theorem transfer_regret_of_kkt {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Q]
    {X : Set E} {σ L_x L_xq : ℝ} (hσ : 0 < σ) (hLx : 0 ≤ L_x)
    {J : E → Q → ℝ} {g : E → Q → E} {qA qB : Q} {xA xB μA : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxA_B : HasGradientAt (fun x ↦ J x qB) (g xA qB) xA)
    (hgxB_B : HasGradientAt (fun x ↦ J x qB) (g xB qB) xB)
    (hkktA : g xA qA + μA = 0) (hconeA : ⟪μA, xB - xA⟫ ≤ 0)
    (hLip_x : ∀ x ∈ X, ∀ y ∈ X, ‖g x qB - g y qB‖ ≤ L_x * ‖x - y‖)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖) :
    J xA qB - J xB qB ≤ (L_x * L_xq ^ 2 / (2 * σ ^ 2)) * ‖qA - qB‖ ^ 2 :=
  transfer_regret_of_variational hσ hLx hxA hxB hscB hgxA_B hgxB_B
    (inner_nonneg_of_kkt hkktA hconeA) hLip_x hLip_q

/-- Two-step interior stationary-point transfer regret bound combining the quadratic descent
lemma with minimizer drift sensitivity when `g xA qA = 0` and `g xB qB = 0`. -/
theorem transfer_regret_interior_le {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Q]
    {X : Set E} (hX : Convex ℝ X) {σ L_x L_xq : ℝ} (hσ : 0 < σ) (hLx : 0 ≤ L_x) (hLxq : 0 ≤ L_xq)
    {J : E → Q → ℝ} {g : E → Q → E} {qA qB : Q} {xA xB : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxB : ∀ x ∈ X, HasGradientAt (fun x ↦ J x qB) (g x qB) x)
    (hstatA : g xA qA = 0) (hstatB : g xB qB = 0)
    (hLip_x : ∀ x ∈ X, ∀ y ∈ X, ‖g x qB - g y qB‖ ≤ L_x * ‖x - y‖)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖) :
    J xA qB - J xB qB ≤ (L_x * L_xq ^ 2 / (2 * σ ^ 2)) * ‖qA - qB‖ ^ 2 := by
  have hviA : 0 ≤ ⟪g xA qA, xB - xA⟫ := by simp [hstatA]
  have hviB : 0 ≤ ⟪g xB qB, xA - xB⟫ := by simp [hstatB]
  have hdrift := minimizer_drift_of_variational hσ hLxq hxA hxB hscB (hgxB xA hxA) (hgxB xB hxB)
    hviA hviB hLip_q
  have hdesc := descent_lemma_of_lipschitzOn_grad hX hxB hxA hgxB hLip_x
  rw [hstatB, inner_zero_left, add_zero] at hdesc
  have hsq_drift : ‖xA - xB‖ ^ 2 ≤ ((L_xq / σ) * ‖qA - qB‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdrift 2
  have hreg : J xA qB - J xB qB ≤ (L_x / 2) * ((L_xq / σ) * ‖qA - qB‖) ^ 2 := by
    have hmul : (L_x / 2) * ‖xA - xB‖ ^ 2 ≤ (L_x / 2) * ((L_xq / σ) * ‖qA - qB‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_drift (by positivity)
    linarith
  have hid : (L_x / 2) * ((L_xq / σ) * ‖qA - qB‖) ^ 2 =
      (L_x * L_xq ^ 2 / (2 * σ ^ 2)) * ‖qA - qB‖ ^ 2 := by
    ring
  rwa [hid] at hreg

/-- Coordinate-wise bound on squared Euclidean norm in `EuclideanSpace ℝ (Fin K)`. -/
theorem euclidean_norm_sub_sq_le_sum_sq {K : ℕ} {qA qB : EuclideanSpace ℝ (Fin K)} {δ : Fin K → ℝ}
    (hδ : ∀ k, |qA k - qB k| ≤ δ k) :
    ‖qA - qB‖ ^ 2 ≤ ∑ k, δ k ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← sq_abs ((qA - qB).ofLp k)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hδ k) 2

/-- Condition-number transfer regret bound under coordinate-wise score drift bounds
`|qA k - qB k| ≤ δ k`. -/
theorem transfer_regret_le_of_coord_bound {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} (hX : Convex ℝ X) {σ L_x L_xq : ℝ} (hσ : 0 < σ) (hLx : 0 ≤ L_x)
    {J : E → EuclideanSpace ℝ (Fin K) → ℝ} {g : E → EuclideanSpace ℝ (Fin K) → E}
    {qA qB : EuclideanSpace ℝ (Fin K)} {δ : Fin K → ℝ} {xA xB : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxA_A : HasGradientAt (fun x ↦ J x qA) (g xA qA) xA)
    (hgxA_B : HasGradientAt (fun x ↦ J x qB) (g xA qB) xA)
    (hgxB_B : HasGradientAt (fun x ↦ J x qB) (g xB qB) xB)
    (hminA : IsMinOn (fun x ↦ J x qA) X xA)
    (hLip_x : ∀ x ∈ X, ∀ y ∈ X, ‖g x qB - g y qB‖ ≤ L_x * ‖x - y‖)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖)
    (hδ : ∀ k, |qA k - qB k| ≤ δ k) :
    J xA qB - J xB qB ≤ (L_x * L_xq ^ 2 / (2 * σ ^ 2)) * ∑ k, δ k ^ 2 := by
  have hreg := transfer_regret_le hX hσ hLx hxA hxB hscB hgxA_A hgxA_B hgxB_B hminA hLip_x hLip_q
  have hnorm := euclidean_norm_sub_sq_le_sum_sq hδ
  have hcoeff : 0 ≤ L_x * L_xq ^ 2 / (2 * σ ^ 2) := by positivity
  exact hreg.trans (mul_le_mul_of_nonneg_left hnorm hcoeff)

/-- Sharp transfer regret bound under coordinate-wise score drift bounds `|qA k - qB k| ≤ δ k`. -/
theorem transfer_regret_sharp_le_of_coord_bound {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} (hX : Convex ℝ X) {σ L_xq : ℝ} (hσ : 0 < σ)
    {J : E → EuclideanSpace ℝ (Fin K) → ℝ} {g : E → EuclideanSpace ℝ (Fin K) → E}
    {qA qB : EuclideanSpace ℝ (Fin K)} {δ : Fin K → ℝ} {xA xB : E}
    (hxA : xA ∈ X) (hxB : xB ∈ X)
    (hscB : StrongConvexOn X σ (fun x ↦ J x qB))
    (hgxA_A : HasGradientAt (fun x ↦ J x qA) (g xA qA) xA)
    (hgxA_B : HasGradientAt (fun x ↦ J x qB) (g xA qB) xA)
    (hminA : IsMinOn (fun x ↦ J x qA) X xA)
    (hLip_q : ‖g xA qB - g xA qA‖ ≤ L_xq * ‖qA - qB‖)
    (hδ : ∀ k, |qA k - qB k| ≤ δ k) :
    J xA qB - J xB qB ≤ (L_xq ^ 2 / (2 * σ)) * ∑ k, δ k ^ 2 := by
  have hreg := transfer_regret_le_sharp hX hσ hxA hxB hscB hgxA_A hgxA_B hminA hLip_q
  have hnorm := euclidean_norm_sub_sq_le_sum_sq hδ
  have hcoeff : 0 ≤ L_xq ^ 2 / (2 * σ) := by positivity
  exact hreg.trans (mul_le_mul_of_nonneg_left hnorm hcoeff)

end AbstractTransferStability

section EuclideanHelpers

/-- Convexity of a coordinate-wise product box `{x : EuclideanSpace ℝ (Fin K) | ∀ k, x k ∈ S}`
for a convex set `S : Set ℝ`. -/
theorem convex_euclideanBox {K : ℕ} {S : Set ℝ} (hS : Convex ℝ S) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin K) | ∀ k, x k ∈ S} := by
  intro x hx y hy a b ha hb hab k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact hS (hx k) (hy k) ha hb hab

/-- Coordinate-wise `m`-strong convexity of separable sums `∑ k, f k (x k)` on a Euclidean box. -/
theorem strongConvexOn_euclidean_sum_of_coord {K : ℕ} {S : Set ℝ} (hS : Convex ℝ S)
    {m : ℝ} {f : Fin K → ℝ → ℝ} (hf : ∀ k, StrongConvexOn S m (f k)) :
    StrongConvexOn {x : EuclideanSpace ℝ (Fin K) | ∀ k, x k ∈ S} m
      (fun x ↦ ∑ k, f k (x k)) := by
  refine ⟨convex_euclideanBox hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk := (hf k).2 (hx k) (hy k) ha hb hab
  simpa only [smul_eq_mul, Real.norm_eq_abs, sq_abs] using hk

/-- Euclidean gradient of a separable sum `∑ k, f k (x k)` from coordinate derivatives. -/
theorem hasGradientAt_sum_comp_coord {K : ℕ} {f : Fin K → ℝ → ℝ} {d : Fin K → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin K)} (hf : ∀ k, HasDerivAt (f k) (d k) (x₀ k)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin K) ↦ ∑ k, f k (x k))
      (WithLp.toLp 2 d) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let pk : Fin K → EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ :=
    fun k ↦ PiLp.proj 2 (fun _ : Fin K ↦ ℝ) k
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin K) ↦ f k (x k)) ((d k) • pk k) x₀ :=
    fun k _ ↦ (hf k).comp_hasFDerivAt x₀ (pk k).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum hterm
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K)) (WithLp.toLp 2 d) =
      ∑ k : Fin K, (d k) • pk k := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, mul_comm, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, pk, PiLp.proj_apply]
  rwa [hdual]

/-- Coordinate-wise Lipschitz comparison in Euclidean norm on `EuclideanSpace ℝ (Fin K)`. -/
theorem euclidean_norm_sub_le_mul_of_coord {K : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {u v a b : EuclideanSpace ℝ (Fin K)} (hcoord : ∀ k, |u k - v k| ≤ C * |a k - b k|) :
    ‖u - v‖ ≤ C * ‖a - b‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (u - v)), ← Real.sqrt_sq (mul_nonneg hC (norm_nonneg (a - b)))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← sq_abs ((u - v).ofLp k), ← sq_abs ((a - b).ofLp k), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2

private lemma abs_rpow_sub_le_of_mem_Icc_of_pos_aux {q_min p u v : ℝ}
    (hq_min : 0 < q_min) (hp : 0 < p) (hu : q_min ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    v ^ p - u ^ p ≤ (p * max 1 (q_min ^ (p - 1))) * (v - u) := by
  set M : ℝ := p * max 1 (q_min ^ (p - 1))
  let f : ℝ → ℝ := fun t ↦ M * t - t ^ p
  let f' : ℝ → ℝ := fun t ↦ M - p * t ^ (p - 1)
  have hderiv : ∀ t ∈ Set.Icc u v, HasDerivAt f (f' t) t := by
    intro t ht
    have ht_pos : 0 < t := hq_min.trans_le (hu.trans ht.1)
    have hpow := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht_pos.ne')
    have hlin : HasDerivAt (fun s : ℝ ↦ M * s) M t := by
      simpa using (hasDerivAt_id t).const_mul M
    exact hlin.sub hpow
  have hcont : ContinuousOn f (Set.Icc u v) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hderiv_int : ∀ t ∈ interior (Set.Icc u v),
      HasDerivWithinAt f (f' t) (interior (Set.Icc u v)) t :=
    fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Icc u v), 0 ≤ f' t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc u v := interior_subset ht
    have ht_ge : q_min ≤ t := hu.trans ht_icc.1
    have ht_pos : 0 < t := hq_min.trans_le ht_ge
    have ht_le : t ≤ 1 := ht_icc.2.trans hv
    have hpow_le : t ^ (p - 1) ≤ max 1 (q_min ^ (p - 1)) := by
      rcases le_total 1 p with hp1 | hp1
      · exact (Real.rpow_le_one ht_pos.le ht_le (sub_nonneg.mpr hp1)).trans (le_max_left _ _)
      · have hle_q : t ^ (p - 1) ≤ q_min ^ (p - 1) :=
          Real.rpow_le_rpow_of_nonpos hq_min ht_ge (sub_nonpos.mpr hp1)
        exact hle_q.trans (le_max_right _ _)
    have hmul_le : p * t ^ (p - 1) ≤ M :=
      mul_le_mul_of_nonneg_left hpow_le hp.le
    simp only [f']
    linarith
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v) hcont hderiv_int hnonneg
  have hle := hmono (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  simp only [f] at hle
  linarith

/-- Lipschitz bound for `t ↦ t ^ p` on `[q_min, 1]` for arbitrary `0 < p` and `0 < q_min`:
`|u ^ p - v ^ p| ≤ (p * max 1 (q_min ^ (p - 1))) * |u - v|`. -/
theorem abs_rpow_sub_le_of_mem_Icc_of_pos {q_min p u v : ℝ}
    (hq_min : 0 < q_min) (hp : 0 < p)
    (hu : u ∈ Set.Icc q_min 1) (hv : v ∈ Set.Icc q_min 1) :
    |u ^ p - v ^ p| ≤ (p * max 1 (q_min ^ (p - 1))) * |u - v| := by
  rcases le_total u v with huv | hvu
  · have hpow : u ^ p ≤ v ^ p := Real.rpow_le_rpow (hq_min.le.trans hu.1) huv hp.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpow),
      abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact abs_rpow_sub_le_of_mem_Icc_of_pos_aux hq_min hp hu.1 hv.2 huv
  · have hpow : v ^ p ≤ u ^ p := Real.rpow_le_rpow (hq_min.le.trans hv.1) hvu hp.le
    rw [abs_of_nonneg (sub_nonneg.mpr hpow), abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact abs_rpow_sub_le_of_mem_Icc_of_pos_aux hq_min hp hv.1 hu.2 hvu

/-- Lipschitz bound for `t ↦ t ^ p` on `[q_min, 1]` when `1 ≤ p`:
`|u ^ p - v ^ p| ≤ p * |u - v|`. -/
theorem abs_rpow_sub_le_of_mem_Icc {q_min p u v : ℝ}
    (hq_min : 0 < q_min) (hp : 1 ≤ p)
    (hu : u ∈ Set.Icc q_min 1) (hv : v ∈ Set.Icc q_min 1) :
    |u ^ p - v ^ p| ≤ p * |u - v| := by
  have hp_pos : 0 < p := by linarith
  have hq_le_one : q_min ≤ 1 := hu.1.trans hu.2
  have hpow_le : q_min ^ (p - 1) ≤ 1 := Real.rpow_le_one hq_min.le hq_le_one (by linarith)
  have hmax : max 1 (q_min ^ (p - 1)) = 1 := max_eq_left hpow_le
  have h := abs_rpow_sub_le_of_mem_Icc_of_pos hq_min hp_pos hu hv
  rwa [hmax, mul_one] at h

/-- Algebraic simplification identity for sharp transfer regret coefficients. -/
theorem regret_sharp_coeff_id {A B P E : ℝ} (hA : A ≠ 0) :
    (A * B) ^ 2 / (2 * (A * P / E ^ 2)) = A * B ^ 2 * E ^ 2 / (2 * P) := by
  have h1 : (A * B) ^ 2 / (2 * (A * P / E ^ 2)) =
      (A * (A * B ^ 2 * E ^ 2)) / (A * (2 * P)) := by
    rw [mul_div_assoc', div_div_eq_mul_div]
    ring
  rw [h1, mul_div_mul_left _ _ hA]

/-- Algebraic simplification identity for condition-number transfer regret coefficients. -/
theorem regret_cond_coeff_id {A B P E : ℝ} (hA : A ≠ 0) :
    A * (A * B) ^ 2 / (2 * (A * P / E ^ 2) ^ 2) = A * B ^ 2 * E ^ 4 / (2 * P ^ 2) := by
  have h1 : A * (A * B) ^ 2 / (2 * (A * P / E ^ 2) ^ 2) =
      (A ^ 2 * (A * B ^ 2 * E ^ 4)) / (A ^ 2 * (2 * P ^ 2)) := by
    rw [div_pow, mul_div_assoc', div_div_eq_mul_div]
    ring
  rw [h1, mul_div_mul_left _ _ (pow_ne_zero 2 hA)]

/-- Box `{q | ∀ k, q k ∈ [q_min, 1]}` of bounded normalized layer quality scores. -/
@[expose] def scoreBox (K : ℕ) (q_min : ℝ) : Set (EuclideanSpace ℝ (Fin K)) :=
  {q | ∀ k, q k ∈ Set.Icc q_min 1}

theorem scoreBox_def (K : ℕ) (q_min : ℝ) :
    scoreBox K q_min = {q : EuclideanSpace ℝ (Fin K) | ∀ k, q k ∈ Set.Icc q_min 1} := rfl

@[grind =]
theorem mem_scoreBox_iff {K : ℕ} {q_min : ℝ} {q : EuclideanSpace ℝ (Fin K)} :
    q ∈ scoreBox K q_min ↔ ∀ k, q k ∈ Set.Icc q_min 1 := Iff.rfl

theorem convex_scoreBox (K : ℕ) (q_min : ℝ) : Convex ℝ (scoreBox K q_min) :=
  convex_euclideanBox (convex_Icc q_min 1)

/-- Normalized curvature scores `normQualityScore ζSq` belong to
`scoreBox K (ζ_min / (K * ζ_max))` whenever `0 < ζ_min ≤ ζSq k ≤ ζ_max`. -/
theorem normQualityScore_mem_scoreBox {K : ℕ} [NeZero K] {ζSq : Fin K → ℝ} {ζ_min ζ_max : ℝ}
    (hmin : 0 < ζ_min) (hle_min : ∀ k, ζ_min ≤ ζSq k) (hle_max : ∀ k, ζSq k ≤ ζ_max) :
    WithLp.toLp 2 (normQualityScore ζSq) ∈ scoreBox K (ζ_min / (K * ζ_max)) := by
  intro k
  have hζ_nonneg : ∀ j, 0 ≤ ζSq j := fun j ↦ hmin.le.trans (hle_min j)
  have hmax_pos : 0 < ζ_max := hmin.trans_le ((hle_min k).trans (hle_max k))
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hsum_le : ∑ j : Fin K, ζSq j ≤ K * ζ_max := by
    calc
      ∑ j : Fin K, ζSq j ≤ ∑ _j : Fin K, ζ_max := Finset.sum_le_sum fun j _ ↦ hle_max j
      _ = K * ζ_max := by simp
  have hsum_pos : 0 < ∑ j : Fin K, ζSq j :=
    lt_of_lt_of_le (hmin.trans_le (hle_min k))
      (Finset.single_le_sum (fun j _ ↦ hζ_nonneg j) (Finset.mem_univ k))
  refine ⟨?_, normQualityScore_le_one hζ_nonneg k⟩
  change ζ_min / (↑K * ζ_max) ≤ normQualityScore ζSq k
  rw [normQualityScore_def]
  exact div_le_div₀ (hζ_nonneg k) (hle_min k) hsum_pos hsum_le

/-- Lower-bounded normalized quality score simplex
$\Delta_K(q_{\min}) = \{q \in \mathbb{R}^K : (\forall k,\, q_{\min} \le q_k) \wedge
\sum_k q_k = 1\}$. -/
@[expose] def scoreSimplex (K : ℕ) (q_min : ℝ) : Set (EuclideanSpace ℝ (Fin K)) :=
  {q | (∀ k, q_min ≤ q k) ∧ ∑ k, q k = 1}

theorem scoreSimplex_def (K : ℕ) (q_min : ℝ) :
    scoreSimplex K q_min =
      {q : EuclideanSpace ℝ (Fin K) | (∀ k, q_min ≤ q k) ∧ ∑ k, q k = 1} := rfl

@[grind =]
theorem mem_scoreSimplex_iff {K : ℕ} {q_min : ℝ} {q : EuclideanSpace ℝ (Fin K)} :
    q ∈ scoreSimplex K q_min ↔ (∀ k, q_min ≤ q k) ∧ ∑ k, q k = 1 := Iff.rfl

theorem convex_scoreSimplex (K : ℕ) (q_min : ℝ) : Convex ℝ (scoreSimplex K q_min) := by
  intro x hx y hy a b ha hb hab
  rw [mem_scoreSimplex_iff] at hx hy ⊢
  refine ⟨fun k ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact convex_Ici q_min (hx.1 k) (hy.1 k) ha hb hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one]
    exact hab

/-- Whenever `0 ≤ q_min`, the lower-bounded simplex `scoreSimplex K q_min` is contained in the
score box `scoreBox K q_min`. -/
theorem scoreSimplex_subset_scoreBox {K : ℕ} {q_min : ℝ} (hq_min : 0 ≤ q_min) :
    scoreSimplex K q_min ⊆ scoreBox K q_min := by
  intro q hq k
  rw [mem_scoreSimplex_iff] at hq
  exact ⟨hq.1 k, (Finset.single_le_sum (fun j _ ↦ hq_min.trans (hq.1 j))
    (Finset.mem_univ k)).trans_eq hq.2⟩

/-- Normalized curvature scores `normQualityScore ζSq` belong to
`scoreSimplex K (ζ_min / (K * ζ_max))` whenever `0 < ζ_min ≤ ζSq k ≤ ζ_max`. -/
theorem normQualityScore_mem_scoreSimplex {K : ℕ} [NeZero K] {ζSq : Fin K → ℝ}
    {ζ_min ζ_max : ℝ} (hmin : 0 < ζ_min) (hle_min : ∀ k, ζ_min ≤ ζSq k)
    (hle_max : ∀ k, ζSq k ≤ ζ_max) :
    WithLp.toLp 2 (normQualityScore ζSq) ∈ scoreSimplex K (ζ_min / (K * ζ_max)) := by
  have hbox := normQualityScore_mem_scoreBox hmin hle_min hle_max
  have hζ : ∀ j, 0 ≤ ζSq j := fun j ↦ hmin.le.trans (hle_min j)
  have hsum_pos : 0 < ∑ j : Fin K, ζSq j :=
    lt_of_lt_of_le (hmin.trans_le (hle_min 0))
      (Finset.single_le_sum (fun j _ ↦ hζ j) (Finset.mem_univ 0))
  exact ⟨fun k ↦ (hbox k).1, sum_normQualityScore_eq_one hsum_pos.ne'⟩

/-- Smoothed quality scores `smoothedQualityScore ζSq ε_q` belong to
`scoreSimplex K (ε_q / (∑ j, ζSq j + K * ε_q))` whenever `K ≠ 0`, `∀ j, 0 ≤ ζSq j`, and
`0 < ε_q`. -/
theorem smoothedQualityScore_mem_scoreSimplex {K : ℕ} [NeZero K] {ζSq : Fin K → ℝ} {ε_q : ℝ}
    (hζ : ∀ j, 0 ≤ ζSq j) (hε : 0 < ε_q) :
    WithLp.toLp 2 (smoothedQualityScore ζSq ε_q) ∈
      scoreSimplex K (ε_q / (∑ j, ζSq j + (K : ℝ) * ε_q)) :=
  ⟨fun k ↦ smoothedQualityScore_ge_div hζ hε k, sum_smoothedQualityScore_eq_one hζ hε⟩

end EuclideanHelpers

section AllocationTransferStability

/-- Box-bounded nonnegative allocation hypercube
`{e : EuclideanSpace ℝ (Fin K) | ∀ k, e k ∈ Set.Icc 0 E_max}`. -/
@[expose] def allocBox (K : ℕ) (E_max : ℝ) : Set (EuclideanSpace ℝ (Fin K)) :=
  {e | ∀ k, e k ∈ Set.Icc 0 E_max}

theorem allocBox_def (K : ℕ) (E_max : ℝ) :
    allocBox K E_max = {e : EuclideanSpace ℝ (Fin K) | ∀ k, e k ∈ Set.Icc 0 E_max} := rfl

@[grind =]
theorem mem_allocBox_iff {K : ℕ} {E_max : ℝ} {e : EuclideanSpace ℝ (Fin K)} :
    e ∈ allocBox K E_max ↔ ∀ k, e k ∈ Set.Icc 0 E_max := Iff.rfl

theorem convex_allocBox (K : ℕ) (E_max : ℝ) : Convex ℝ (allocBox K E_max) :=
  convex_euclideanBox (convex_Icc 0 E_max)

/-- Box-bounded budget-constrained capacity allocation feasible set
`{e : EuclideanSpace ℝ (Fin K) | (∀ k, e k ∈ Set.Icc 0 E_max) ∧ ∑ k, c k * e k ≤ B}`. -/
@[expose] def allocBoundedFeasibleSet {K : ℕ} (c : Fin K → ℝ) (B E_max : ℝ) :
    Set (EuclideanSpace ℝ (Fin K)) :=
  {e | (∀ k, e k ∈ Set.Icc 0 E_max) ∧ ∑ k, c k * e k ≤ B}

theorem allocBoundedFeasibleSet_def {K : ℕ} (c : Fin K → ℝ) (B E_max : ℝ) :
    allocBoundedFeasibleSet c B E_max =
      {e : EuclideanSpace ℝ (Fin K) | (∀ k, e k ∈ Set.Icc 0 E_max) ∧ ∑ k, c k * e k ≤ B} := rfl

@[grind =]
theorem mem_allocBoundedFeasibleSet_iff {K : ℕ} {c : Fin K → ℝ} {B E_max : ℝ}
    {e : EuclideanSpace ℝ (Fin K)} :
    e ∈ allocBoundedFeasibleSet c B E_max ↔
      (∀ k, e k ∈ Set.Icc 0 E_max) ∧ ∑ k, c k * e k ≤ B := Iff.rfl

theorem allocBoundedFeasibleSet_subset_allocBox {K : ℕ} (c : Fin K → ℝ) (B E_max : ℝ) :
    allocBoundedFeasibleSet c B E_max ⊆ allocBox K E_max := fun _ he ↦ he.1

theorem allocBoundedFeasibleSet_subset_allocEuclideanFeasibleSet {K : ℕ} (c : Fin K → ℝ)
    (B E_max : ℝ) :
    allocBoundedFeasibleSet c B E_max ⊆ allocEuclideanFeasibleSet c B :=
  fun _ he ↦ ⟨fun k ↦ (he.1 k).1, he.2⟩

theorem convex_allocBoundedFeasibleSet {K : ℕ} (c : Fin K → ℝ) (B E_max : ℝ) :
    Convex ℝ (allocBoundedFeasibleSet c B E_max) := by
  intro x hx y hy a b ha hb hab
  rw [mem_allocBoundedFeasibleSet_iff] at hx hy ⊢
  refine ⟨convex_allocBox K E_max hx.1 hy.1 ha hb hab, ?_⟩
  have hconv := convex_allocEuclideanFeasibleSet c B
    (allocBoundedFeasibleSet_subset_allocEuclideanFeasibleSet c B E_max hx)
    (allocBoundedFeasibleSet_subset_allocEuclideanFeasibleSet c B E_max hy) ha hb hab
  exact (mem_allocEuclideanFeasibleSet_iff.mp hconv).2

/-- When all layer costs satisfy `0 < c_min ≤ c k`, `allocEuclideanFeasibleSet c B` coincides
with `allocBoundedFeasibleSet c B (B / c_min)`. -/
theorem allocEuclideanFeasibleSet_eq_allocBoundedFeasibleSet {K : ℕ} {c : Fin K → ℝ}
    {B c_min : ℝ} (hc_min : 0 < c_min) (hc : ∀ k, c_min ≤ c k) :
    allocEuclideanFeasibleSet c B = allocBoundedFeasibleSet c B (B / c_min) := by
  ext e
  rw [mem_allocEuclideanFeasibleSet_iff, mem_allocBoundedFeasibleSet_iff]
  refine ⟨fun ⟨he0, hsum⟩ ↦ ⟨fun k ↦ ⟨he0 k, ?_⟩, hsum⟩, fun ⟨he, hsum⟩ ↦ ⟨fun k ↦ (he k).1, hsum⟩⟩
  rw [le_div_iff₀ hc_min, mul_comm]
  have hc_pos : ∀ j, 0 < c j := fun j ↦ hc_min.trans_le (hc j)
  have h1 : c_min * e k ≤ c k * e k := mul_le_mul_of_nonneg_right (hc k) (he0 k)
  have h2 : c k * e k ≤ ∑ j, c j * e j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hc_pos j).le (he0 j)) (Finset.mem_univ k)
  exact h1.trans (h2.trans hsum)

/-- Euclidean gradient of `logAllocObj q c α γ β`: coordinate `k` is
$\alpha c_k - \gamma q_k^\beta / (1 + e_k)$. -/
@[expose] noncomputable def gradLogAllocObj {K : ℕ} (q c : Fin K → ℝ) (α γ β : ℝ)
    (e : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k ↦ α * c k - γ * q k ^ β / (1 + e k)

theorem gradLogAllocObj_def {K : ℕ} (q c : Fin K → ℝ) (α γ β : ℝ)
    (e : EuclideanSpace ℝ (Fin K)) :
    gradLogAllocObj q c α γ β e = WithLp.toLp 2 fun k ↦ α * c k - γ * q k ^ β / (1 + e k) := rfl

@[grind =]
theorem gradLogAllocObj_apply {K : ℕ} (q c : Fin K → ℝ) (α γ β : ℝ)
    (e : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    gradLogAllocObj q c α γ β e k = α * c k - γ * q k ^ β / (1 + e k) := rfl

/-- `gradLogAllocObj q c α γ β e₀` is the gradient of `logAllocObj q c α γ β` at any
`e₀ : EuclideanSpace ℝ (Fin K)` satisfying `∀ k, -1 < e₀ k` (in particular, all nonnegative
allocations). -/
theorem hasGradientAt_logAllocObj {K : ℕ} (q c : Fin K → ℝ) (α γ β : ℝ)
    {e₀ : EuclideanSpace ℝ (Fin K)} (he₀ : ∀ k, -1 < e₀ k) :
    HasGradientAt (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj q c α γ β e)
      (gradLogAllocObj q c α γ β e₀) e₀ := by
  have hfun : (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj q c α γ β e) =
      fun e ↦ ∑ k, (α * c k * e k - γ * q k ^ β * Real.log (1 + e k)) := by
    ext e
    exact logAllocObj_def q c α γ β e
  rw [hfun, gradLogAllocObj_def]
  refine hasGradientAt_sum_comp_coord
    (f := fun k t ↦ α * c k * t - γ * q k ^ β * Real.log (1 + t)) fun k ↦ ?_
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 (e₀ k) := by
    simpa using (hasDerivAt_id (e₀ k)).const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + e₀ k)) (e₀ k) := by
    simpa only [one_div] using h1.log (by linarith [he₀ k])
  have hlin : HasDerivAt (fun t : ℝ ↦ α * c k * t) (α * c k) (e₀ k) := by
    simpa using (hasDerivAt_id (e₀ k)).const_mul (α * c k)
  convert hlin.sub (hlog.const_mul (γ * q k ^ β)) using 1
  ring

private lemma strongConvexOn_neg_log_one_add_Icc {E_max : ℝ} (hE : 0 ≤ E_max) :
    StrongConvexOn (Set.Icc (0 : ℝ) E_max) (1 / (1 + E_max) ^ 2)
      (fun x : ℝ ↦ -Real.log (1 + x)) := by
  rw [strongConvexOn_iff_convex]
  set m : ℝ := 1 / (1 + E_max) ^ 2
  let g : ℝ → ℝ := fun x ↦ -Real.log (1 + x) - m / 2 * x ^ 2
  let g' : ℝ → ℝ := fun x ↦ -1 / (1 + x) - m * x
  have hg_eq : (fun x : ℝ ↦ -Real.log (1 + x) - m / 2 * ‖x‖ ^ 2) = g := by
    ext x
    simp [g, Real.norm_eq_abs, sq_abs]
  rw [hg_eq]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) E_max, HasDerivAt g (g' x) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa only [one_div] using h1.log h1x
    have hquad : HasDerivAt (fun t : ℝ ↦ m / 2 * t ^ 2) (m / 2 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (m / 2)
    convert hlog.neg.sub hquad using 1
    simp only [g']
    ring
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) E_max) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hderiv_int : ∀ x ∈ interior (Set.Icc (0 : ℝ) E_max),
      HasDerivWithinAt g (g' x) (interior (Set.Icc (0 : ℝ) E_max)) x :=
    fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt
  have hg'_mono : MonotoneOn (deriv g) (interior (Set.Icc (0 : ℝ) E_max)) := by
    intro x hx y hy hxy
    have hx_icc : x ∈ Set.Icc (0 : ℝ) E_max := interior_subset hx
    have hy_icc : y ∈ Set.Icc (0 : ℝ) E_max := interior_subset hy
    rw [(hderiv x hx_icc).deriv, (hderiv y hy_icc).deriv]
    have h1x_pos : 0 < 1 + x := by linarith [hx_icc.1]
    have h1y_pos : 0 < 1 + y := by linarith [hy_icc.1]
    have hprod_pos : 0 < (1 + x) * (1 + y) := mul_pos h1x_pos h1y_pos
    have hprod_le : (1 + x) * (1 + y) ≤ (1 + E_max) ^ 2 := by
      have h1 : 1 + x ≤ 1 + E_max := by linarith [hx_icc.2]
      have h2 : 1 + y ≤ 1 + E_max := by linarith [hy_icc.2]
      nlinarith
    have hm_le : m ≤ 1 / ((1 + x) * (1 + y)) :=
      one_div_le_one_div_of_le hprod_pos hprod_le
    have hdiff_div : -1 / (1 + y) - -1 / (1 + x) = (y - x) / ((1 + x) * (1 + y)) := by
      field_simp [h1x_pos.ne', h1y_pos.ne']
      ring
    have hmul_le : (y - x) * m ≤ (y - x) * (1 / ((1 + x) * (1 + y))) :=
      mul_le_mul_of_nonneg_left hm_le (sub_nonneg.mpr hxy)
    have hdiv_eq : (y - x) / ((1 + x) * (1 + y)) = (y - x) * (1 / ((1 + x) * (1 + y))) :=
      div_eq_mul_one_div _ _
    simp only [g']
    linarith
  exact hg'_mono.convexOn_of_deriv (convex_Icc 0 E_max) hcont
    (fun x hx ↦ (hderiv_int x hx).differentiableWithinAt)

private lemma strongConvexOn_allocCoord {w₀ w₁ E_max : ℝ} (hE : 0 ≤ E_max) (hw₁ : 0 ≤ w₁) :
    StrongConvexOn (Set.Icc (0 : ℝ) E_max) (w₁ / (1 + E_max) ^ 2)
      (fun x : ℝ ↦ w₀ * x - w₁ * Real.log (1 + x)) := by
  have hlog := strongConvexOn_neg_log_one_add_Icc hE
  refine ⟨convex_Icc 0 E_max, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hlog.2 hx hy ha hb hab
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h1 ⊢
  have hmul := mul_le_mul_of_nonneg_left h1 hw₁
  have hlin : w₀ * (a * x + b * y) = a * (w₀ * x) + b * (w₀ * y) := by ring
  have hmod : a * b * (w₁ / (1 + E_max) ^ 2 / 2 * (x - y) ^ 2) =
      w₁ * (a * b * (1 / (1 + E_max) ^ 2 / 2 * (x - y) ^ 2)) := by
    ring
  linarith

/-- Positivity of the strong convexity modulus `γ * q_min ^ β / (1 + E_max) ^ 2` for
`logAllocObj` on `allocBox K E_max`. -/
theorem logAllocObj_strongConvexModulus_pos {γ β q_min E_max : ℝ}
    (hq_min : 0 < q_min) (hE : 0 ≤ E_max) (hγ : 0 < γ) :
    0 < γ * q_min ^ β / (1 + E_max) ^ 2 := by
  have hpow : 0 < q_min ^ β := Real.rpow_pos_of_pos hq_min β
  positivity

/-- Strong convexity of `logAllocObj q c α γ β` on `allocBox K E_max` with modulus
`σ = γ * q_min ^ β / (1 + E_max) ^ 2` for all `0 ≤ β`. -/
theorem strongConvexOn_logAllocObj_box {K : ℕ} {q c : Fin K → ℝ} {α γ β q_min E_max : ℝ}
    (hq_min : 0 < q_min) (hE : 0 ≤ E_max) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hq : ∀ k, q k ∈ Set.Icc q_min 1) :
    StrongConvexOn (allocBox K E_max) (γ * q_min ^ β / (1 + E_max) ^ 2)
      (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj q c α γ β e) := by
  have hfun : (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj q c α γ β e) =
      fun e ↦ ∑ k, (α * c k * e k - γ * q k ^ β * Real.log (1 + e k)) := by
    ext e
    exact logAllocObj_def q c α γ β e
  rw [hfun, allocBox_def]
  refine strongConvexOn_euclidean_sum_of_coord (convex_Icc 0 E_max)
    (f := fun k t ↦ α * c k * t - γ * q k ^ β * Real.log (1 + t)) fun k ↦ ?_
  have hqk_pos : 0 < q k := hq_min.trans_le (hq k).1
  have hw₁ : 0 ≤ γ * q k ^ β := mul_nonneg hγ.le (Real.rpow_pos_of_pos hqk_pos β).le
  have hcoord := strongConvexOn_allocCoord (w₀ := α * c k) hE hw₁
  have hpow_le : q_min ^ β ≤ q k ^ β := Real.rpow_le_rpow hq_min.le (hq k).1 hβ
  have hmod_le : γ * q_min ^ β / (1 + E_max) ^ 2 ≤ γ * q k ^ β / (1 + E_max) ^ 2 := by
    gcongr
  exact hcoord.mono hmod_le

/-- Strong convexity of `logAllocObj q c α γ β` on `allocBoundedFeasibleSet c B E_max` with
modulus `σ = γ * q_min ^ β / (1 + E_max) ^ 2` for all `0 ≤ β`. -/
theorem strongConvexOn_logAllocObj_feasible {K : ℕ} {q c : Fin K → ℝ} {α γ β B q_min E_max : ℝ}
    (hq_min : 0 < q_min) (hE : 0 ≤ E_max) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hq : ∀ k, q k ∈ Set.Icc q_min 1) :
    StrongConvexOn (allocBoundedFeasibleSet c B E_max) (γ * q_min ^ β / (1 + E_max) ^ 2)
      (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj q c α γ β e) :=
  ⟨convex_allocBoundedFeasibleSet c B E_max, fun _ hx _ hy _ _ ha hb hab ↦
    (strongConvexOn_logAllocObj_box hq_min hE hβ hγ hq).2
      (allocBoundedFeasibleSet_subset_allocBox c B E_max hx)
      (allocBoundedFeasibleSet_subset_allocBox c B E_max hy) ha hb hab⟩

/-- Gradient Lipschitz bound (`L_x = γ`) for `gradLogAllocObj q c α γ β` on nonnegative
allocations for all `0 ≤ β`. -/
theorem lipschitzOn_grad_logAllocObj {K : ℕ} {q c : Fin K → ℝ} {α γ β q_min : ℝ}
    (hq_min : 0 < q_min) (hβ : 0 ≤ β) (hγ : 0 < γ) (hq : ∀ k, q k ∈ Set.Icc q_min 1)
    {e₁ e₂ : EuclideanSpace ℝ (Fin K)} (he₁ : ∀ k, 0 ≤ e₁ k) (he₂ : ∀ k, 0 ≤ e₂ k) :
    ‖gradLogAllocObj q c α γ β e₁ - gradLogAllocObj q c α γ β e₂‖ ≤ γ * ‖e₁ - e₂‖ := by
  refine euclidean_norm_sub_le_mul_of_coord hγ.le fun k ↦ ?_
  simp only [gradLogAllocObj_apply]
  have h1e₁ : 1 ≤ 1 + e₁ k := by linarith [he₁ k]
  have h1e₂ : 1 ≤ 1 + e₂ k := by linarith [he₂ k]
  have h1e₁_pos : 0 < 1 + e₁ k := by linarith
  have h1e₂_pos : 0 < 1 + e₂ k := by linarith
  have hdiff : (α * c k - γ * q k ^ β / (1 + e₁ k)) - (α * c k - γ * q k ^ β / (1 + e₂ k)) =
      (γ * q k ^ β / ((1 + e₁ k) * (1 + e₂ k))) * (e₁ k - e₂ k) := by
    field_simp [h1e₁_pos.ne', h1e₂_pos.ne']
    ring
  have hqk_pos : 0 < q k := hq_min.trans_le (hq k).1
  have hpow_le : q k ^ β ≤ 1 := Real.rpow_le_one hqk_pos.le (hq k).2 hβ
  have hden_ge : 1 ≤ (1 + e₁ k) * (1 + e₂ k) := one_le_mul_of_one_le_of_one_le h1e₁ h1e₂
  have hcoeff_nonneg : 0 ≤ γ * q k ^ β / ((1 + e₁ k) * (1 + e₂ k)) := by positivity
  have hcoeff_le : γ * q k ^ β / ((1 + e₁ k) * (1 + e₂ k)) ≤ γ := by
    calc
      γ * q k ^ β / ((1 + e₁ k) * (1 + e₂ k))
          ≤ γ * q k ^ β / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden_ge
      _ = γ * q k ^ β := div_one _
      _ ≤ γ * 1 := mul_le_mul_of_nonneg_left hpow_le hγ.le
      _ = γ := mul_one _
  rw [hdiff, abs_mul, abs_of_nonneg hcoeff_nonneg]
  exact mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)

/-- `LipschitzOnWith` formulation of `lipschitzOn_grad_logAllocObj` on `allocBox K E_max`. -/
theorem lipschitzOnWith_grad_logAllocObj {K : ℕ} {q c : Fin K → ℝ} {α γ β q_min E_max : ℝ}
    (hq_min : 0 < q_min) (hβ : 0 ≤ β) (hγ : 0 < γ) (hq : ∀ k, q k ∈ Set.Icc q_min 1) :
    LipschitzOnWith γ.toNNReal (gradLogAllocObj q c α γ β) (allocBox K E_max) := by
  refine LipschitzOnWith.of_dist_le_mul fun e₁ he₁ e₂ he₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal γ hγ.le]
  exact lipschitzOn_grad_logAllocObj hq_min hβ hγ hq
    (fun k ↦ (he₁ k).1) (fun k ↦ (he₂ k).1)

/-- Score-gradient Lipschitz bound (`L_xq = γ * β * max 1 (q_min ^ (β - 1))`) for
`gradLogAllocObj` over `scoreBox K q_min` for arbitrary `0 < β` and `0 ≤ e k`. -/
theorem score_grad_lipschitz_logAllocObj_of_pos {K : ℕ} {c : Fin K → ℝ} {α γ β q_min : ℝ}
    (hq_min : 0 < q_min) (hβ : 0 < β) (hγ : 0 < γ)
    {e : EuclideanSpace ℝ (Fin K)} (he : ∀ k, 0 ≤ e k)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) :
    ‖gradLogAllocObj qA c α γ β e - gradLogAllocObj qB c α γ β e‖ ≤
      (γ * β * max 1 (q_min ^ (β - 1))) * ‖qA - qB‖ := by
  have hL : 0 ≤ γ * β * max 1 (q_min ^ (β - 1)) := by positivity
  refine euclidean_norm_sub_le_mul_of_coord hL fun k ↦ ?_
  simp only [gradLogAllocObj_apply]
  have h1e : 1 ≤ 1 + e k := by linarith [he k]
  have hdiff : (α * c k - γ * qA k ^ β / (1 + e k)) - (α * c k - γ * qB k ^ β / (1 + e k)) =
      -(γ / (1 + e k)) * (qA k ^ β - qB k ^ β) := by
    ring
  have hfrac_le : γ / (1 + e k) ≤ γ := div_le_self hγ.le h1e
  have hpow_diff : |qA k ^ β - qB k ^ β| ≤ (β * max 1 (q_min ^ (β - 1))) * |qA k - qB k| :=
    abs_rpow_sub_le_of_mem_Icc_of_pos hq_min hβ (hqA k) (hqB k)
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hγ.le (by linarith))]
  calc
    (γ / (1 + e k)) * |qA k ^ β - qB k ^ β|
        ≤ γ * ((β * max 1 (q_min ^ (β - 1))) * |qA k - qB k|) :=
          mul_le_mul hfrac_le hpow_diff (abs_nonneg _) hγ.le
    _ = (γ * β * max 1 (q_min ^ (β - 1))) * |qA k - qB k| := by ring

/-- Score-gradient Lipschitz bound (`L_xq = γ * β * max 1 (q_min ^ (β - 1))`) for
`gradLogAllocObj` over `scoreBox K q_min` for all `0 ≤ β` and `0 ≤ e k`. -/
theorem score_grad_lipschitz_logAllocObj_of_nonneg {K : ℕ} {c : Fin K → ℝ} {α γ β q_min : ℝ}
    (hq_min : 0 < q_min) (hβ : 0 ≤ β) (hγ : 0 < γ)
    {e : EuclideanSpace ℝ (Fin K)} (he : ∀ k, 0 ≤ e k)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) :
    ‖gradLogAllocObj qA c α γ β e - gradLogAllocObj qB c α γ β e‖ ≤
      (γ * β * max 1 (q_min ^ (β - 1))) * ‖qA - qB‖ := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hgrad : gradLogAllocObj qA c α γ 0 e = gradLogAllocObj qB c α γ 0 e := by
      simp only [gradLogAllocObj_def, Real.rpow_zero]
    rw [hgrad, sub_self, norm_zero, mul_zero, zero_mul, zero_mul]
  · exact score_grad_lipschitz_logAllocObj_of_pos hq_min hβ_pos hγ he hqA hqB

/-- Score-gradient Lipschitz bound (`L_xq = γ * β`) for `gradLogAllocObj` over `scoreBox K q_min`
when `1 ≤ β` and `0 ≤ e k` for all `k`. -/
theorem score_grad_lipschitz_logAllocObj {K : ℕ} {c : Fin K → ℝ} {α γ β q_min : ℝ}
    (hq_min : 0 < q_min) (hβ : 1 ≤ β) (hγ : 0 < γ)
    {e : EuclideanSpace ℝ (Fin K)} (he : ∀ k, 0 ≤ e k)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) :
    ‖gradLogAllocObj qA c α γ β e - gradLogAllocObj qB c α γ β e‖ ≤ (γ * β) * ‖qA - qB‖ := by
  have hγβ : 0 ≤ γ * β := mul_nonneg hγ.le (by linarith)
  refine euclidean_norm_sub_le_mul_of_coord hγβ fun k ↦ ?_
  simp only [gradLogAllocObj_apply]
  have h1e : 1 ≤ 1 + e k := by linarith [he k]
  have hdiff : (α * c k - γ * qA k ^ β / (1 + e k)) - (α * c k - γ * qB k ^ β / (1 + e k)) =
      -(γ / (1 + e k)) * (qA k ^ β - qB k ^ β) := by
    ring
  have hfrac_le : γ / (1 + e k) ≤ γ := div_le_self hγ.le h1e
  have hpow_diff : |qA k ^ β - qB k ^ β| ≤ β * |qA k - qB k| :=
    abs_rpow_sub_le_of_mem_Icc hq_min hβ (hqA k) (hqB k)
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hγ.le (by linarith))]
  calc
    (γ / (1 + e k)) * |qA k ^ β - qB k ^ β|
        ≤ γ * (β * |qA k - qB k|) :=
          mul_le_mul hfrac_le hpow_diff (abs_nonneg _) hγ.le
    _ = (γ * β) * |qA k - qB k| := by ring

/-- Sharp `L_xq^2 / (2σ)` transfer regret bound for `logAllocObj` over
`allocBoundedFeasibleSet c B E_max` and `scoreBox K q_min` for all `0 ≤ β`. -/
theorem alloc_transfer_regret_sharp_le {K : ℕ} {c : Fin K → ℝ} {α γ β B q_min E_max : ℝ}
    (hq_min : 0 < q_min) (hE : 0 ≤ E_max) (hβ : 0 ≤ β) (hγ : 0 < γ)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) {eA eB : EuclideanSpace ℝ (Fin K)}
    (heA : eA ∈ allocBoundedFeasibleSet c B E_max)
    (heB : eB ∈ allocBoundedFeasibleSet c B E_max)
    (hminA : IsMinOn (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj qA c α γ β e)
      (allocBoundedFeasibleSet c B E_max) eA) :
    logAllocObj qB c α γ β eA - logAllocObj qB c α γ β eB ≤
      (γ * (β * max 1 (q_min ^ (β - 1))) ^ 2 * (1 + E_max) ^ 2 / (2 * q_min ^ β)) *
        ‖qA - qB‖ ^ 2 := by
  have hσ : 0 < γ * q_min ^ β / (1 + E_max) ^ 2 :=
    logAllocObj_strongConvexModulus_pos hq_min hE hγ
  have hscB := strongConvexOn_logAllocObj_feasible (c := c) (α := α) (B := B)
    hq_min hE hβ hγ hqB
  have hgA := hasGradientAt_logAllocObj qA c α γ β (e₀ := eA) fun k ↦ by linarith [(heA.1 k).1]
  have hgB := hasGradientAt_logAllocObj qB c α γ β (e₀ := eA) fun k ↦ by linarith [(heA.1 k).1]
  have hLip_q := score_grad_lipschitz_logAllocObj_of_nonneg (c := c) (α := α) hq_min hβ hγ
    (fun k ↦ (heA.1 k).1) hqB hqA
  rw [norm_sub_rev qB qA, mul_assoc γ β (max 1 (q_min ^ (β - 1)))] at hLip_q
  have hreg := transfer_regret_le_sharp
    (J := fun e q : EuclideanSpace ℝ (Fin K) ↦ logAllocObj q c α γ β e)
    (g := fun e q : EuclideanSpace ℝ (Fin K) ↦ gradLogAllocObj q c α γ β e)
    (convex_allocBoundedFeasibleSet c B E_max) hσ heA heB hscB hgA hgB hminA hLip_q
  rw [regret_sharp_coeff_id hγ.ne'] at hreg
  exact hreg

/-- Simplified sharp `L_xq^2 / (2σ)` transfer regret bound for `logAllocObj` when `1 ≤ β`. -/
theorem alloc_transfer_regret_sharp_le_of_one_le {K : ℕ} {c : Fin K → ℝ}
    {α γ β B q_min E_max : ℝ}
    (hq_min : 0 < q_min) (hE : 0 ≤ E_max) (hβ : 1 ≤ β) (hγ : 0 < γ)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) {eA eB : EuclideanSpace ℝ (Fin K)}
    (heA : eA ∈ allocBoundedFeasibleSet c B E_max)
    (heB : eB ∈ allocBoundedFeasibleSet c B E_max)
    (hminA : IsMinOn (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj qA c α γ β e)
      (allocBoundedFeasibleSet c B E_max) eA) :
    logAllocObj qB c α γ β eA - logAllocObj qB c α γ β eB ≤
      (γ * β ^ 2 * (1 + E_max) ^ 2 / (2 * q_min ^ β)) * ‖qA - qB‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h1 : logAllocObj qB c α γ β eA = 0 := by simp [logAllocObj_def]
    have h2 : logAllocObj qB c α γ β eB = 0 := by simp [logAllocObj_def]
    have h3 : ‖qA - qB‖ = 0 := by
      rw [← sq_eq_zero_iff, EuclideanSpace.real_norm_sq_eq]
      simp
    rw [h1, h2, h3]
    norm_num
  · have hq_le_one : q_min ≤ 1 := by
      have hk := hqA ⟨0, hK⟩
      exact hk.1.trans hk.2
    have hpow_le : q_min ^ (β - 1) ≤ 1 :=
      Real.rpow_le_one hq_min.le hq_le_one (sub_nonneg.mpr hβ)
    have hmax : max 1 (q_min ^ (β - 1)) = 1 := max_eq_left hpow_le
    have h := alloc_transfer_regret_sharp_le hq_min hE (zero_le_one.trans hβ) hγ
      hqA hqB heA heB hminA
    rwa [hmax, mul_one] at h

/-- Sharp `L_xq^2 / (2σ)` transfer regret bound (`camera_ready.tex:1658-1661, 1682-1686`) for
`logAllocObj` over `allocBoundedFeasibleSet c B E_max` and `scoreBox K q_min` for all
`0 ≤ β`. -/
theorem alloc_transfer_regret_le {K : ℕ} {c : Fin K → ℝ} {α γ β B q_min E_max : ℝ}
    (hq_min : 0 < q_min) (hE : 0 ≤ E_max) (hβ : 0 ≤ β) (hγ : 0 < γ)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) {eA eB : EuclideanSpace ℝ (Fin K)}
    (heA : eA ∈ allocBoundedFeasibleSet c B E_max)
    (heB : eB ∈ allocBoundedFeasibleSet c B E_max)
    (hminA : IsMinOn (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj qA c α γ β e)
      (allocBoundedFeasibleSet c B E_max) eA) :
    logAllocObj qB c α γ β eA - logAllocObj qB c α γ β eB ≤
      (γ * (β * max 1 (q_min ^ (β - 1))) ^ 2 * (1 + E_max) ^ 2 / (2 * q_min ^ β)) *
        ‖qA - qB‖ ^ 2 :=
  alloc_transfer_regret_sharp_le hq_min hE hβ hγ hqA hqB heA heB hminA

/-- End-to-end closed-form sharp transfer regret theorem for `logAllocObj`: under positive costs
`0 < c_min ≤ c k`, `0 < α`, `0 < γ`, `0 ≤ β`, `0 < B`, `0 < q_min`, and
`qA, qB ∈ scoreBox K q_min`, the unique water-filling minimizers exist in
`allocEuclideanFeasibleSet c B` and satisfy the sharp `L_xq^2 / (2σ)` quadratic regret bound
with $E_{\max} = B / c_{\min}$. -/
theorem alloc_transfer_regret_waterfill_le {K : ℕ} {c : Fin K → ℝ} {α γ β B q_min c_min : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 ≤ β) (hc_min : 0 < c_min) (hc : ∀ k, c_min ≤ c k)
    (hB : 0 < B) (hq_min : 0 < q_min)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreBox K q_min)
    (hqB : qB ∈ scoreBox K q_min) :
    ∃ eA eB : EuclideanSpace ℝ (Fin K),
      eA ∈ allocEuclideanFeasibleSet c B ∧
      eB ∈ allocEuclideanFeasibleSet c B ∧
      IsMinOn (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj qA c α γ β e)
        (allocEuclideanFeasibleSet c B) eA ∧
      IsMinOn (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj qB c α γ β e)
        (allocEuclideanFeasibleSet c B) eB ∧
      0 ≤ logAllocObj qB c α γ β eA - logAllocObj qB c α γ β eB ∧
      logAllocObj qB c α γ β eA - logAllocObj qB c α γ β eB ≤
        (γ * (β * max 1 (q_min ^ (β - 1))) ^ 2 * (1 + B / c_min) ^ 2 / (2 * q_min ^ β)) *
          ‖qA - qB‖ ^ 2 := by
  have hc_pos : ∀ k, 0 < c k := fun k ↦ hc_min.trans_le (hc k)
  obtain ⟨lamA, _, _, heA_mem, heA_min, _, _, _⟩ :=
    alloc_closed_form_theorem (q := qA) (β := β) hα hγ hc_pos
      (fun k ↦ hq_min.le.trans (hqA k).1) hB
  obtain ⟨lamB, _, _, heB_mem, heB_min, _, _, _⟩ :=
    alloc_closed_form_theorem (q := qB) (β := β) hα hγ hc_pos
      (fun k ↦ hq_min.le.trans (hqB k).1) hB
  set eA : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (allocWaterfill qA c α γ β lamA)
  set eB : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (allocWaterfill qB c α γ β lamB)
  have heA_euc : eA ∈ allocEuclideanFeasibleSet c B :=
    toLp_mem_allocEuclideanFeasibleSet_iff.mpr heA_mem
  have heB_euc : eB ∈ allocEuclideanFeasibleSet c B :=
    toLp_mem_allocEuclideanFeasibleSet_iff.mpr heB_mem
  have heA_min_euc : IsMinOn (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj qA c α γ β e)
      (allocEuclideanFeasibleSet c B) eA := fun e he ↦ heA_min he
  have heB_min_euc : IsMinOn (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj qB c α γ β e)
      (allocEuclideanFeasibleSet c B) eB := fun e he ↦ heB_min he
  have heq : allocEuclideanFeasibleSet c B = allocBoundedFeasibleSet c B (B / c_min) :=
    allocEuclideanFeasibleSet_eq_allocBoundedFeasibleSet hc_min hc
  have heA_bdd : eA ∈ allocBoundedFeasibleSet c B (B / c_min) := heq ▸ heA_euc
  have heB_bdd : eB ∈ allocBoundedFeasibleSet c B (B / c_min) := heq ▸ heB_euc
  have heA_min_bdd : IsMinOn (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj qA c α γ β e)
      (allocBoundedFeasibleSet c B (B / c_min)) eA := heq ▸ heA_min_euc
  have hreg := alloc_transfer_regret_sharp_le hq_min (div_nonneg hB.le hc_min.le) hβ hγ
    hqA hqB heA_bdd heB_bdd heA_min_bdd
  exact ⟨eA, eB, heA_euc, heB_euc, heA_min_euc, heB_min_euc,
    sub_nonneg.mpr (heB_min_euc heA_euc), hreg⟩

/-- End-to-end closed-form sharp transfer regret theorem for `logAllocObj` over the
lower-bounded score simplex `scoreSimplex K q_min` ($\Delta_K(q_{\min})$,
`camera_ready.tex:1643-1645, 1677-1693`). -/
theorem alloc_transfer_regret_simplex_le {K : ℕ} {c : Fin K → ℝ} {α γ β B q_min c_min : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 ≤ β) (hc_min : 0 < c_min) (hc : ∀ k, c_min ≤ c k)
    (hB : 0 < B) (hq_min : 0 < q_min)
    {qA qB : EuclideanSpace ℝ (Fin K)} (hqA : qA ∈ scoreSimplex K q_min)
    (hqB : qB ∈ scoreSimplex K q_min) :
    ∃ eA eB : EuclideanSpace ℝ (Fin K),
      eA ∈ allocEuclideanFeasibleSet c B ∧
      eB ∈ allocEuclideanFeasibleSet c B ∧
      IsMinOn (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj qA c α γ β e)
        (allocEuclideanFeasibleSet c B) eA ∧
      IsMinOn (fun e : EuclideanSpace ℝ (Fin K) ↦ logAllocObj qB c α γ β e)
        (allocEuclideanFeasibleSet c B) eB ∧
      0 ≤ logAllocObj qB c α γ β eA - logAllocObj qB c α γ β eB ∧
      logAllocObj qB c α γ β eA - logAllocObj qB c α γ β eB ≤
        (γ * (β * max 1 (q_min ^ (β - 1))) ^ 2 * (1 + B / c_min) ^ 2 / (2 * q_min ^ β)) *
          ‖qA - qB‖ ^ 2 :=
  alloc_transfer_regret_waterfill_le hα hγ hβ hc_min hc hB hq_min
    (scoreSimplex_subset_scoreBox hq_min.le hqA)
    (scoreSimplex_subset_scoreBox hq_min.le hqB)

end AllocationTransferStability

end Papers.arxiv_2603_00910
