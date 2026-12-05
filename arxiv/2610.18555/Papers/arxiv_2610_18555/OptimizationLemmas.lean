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

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Papers.arxiv_2610_18555.Defs

/-!
# Smoothness, Proximal Step, and Last-Iterate Comparison Lemmas (Appendix A.1–A.2)

Deterministic optimization and potential-sequence lemmas for
*Last-Iterate Convergence of Clipped SGD with Linear Decay* (`arXiv:2610.18555v1`),
Appendix A.1 and
Appendix A.2:

* **Lemma 1**: `strong_smooth_lower_bound` and `grad_cocoercive` for convex
  `L`-smooth objectives on a real inner product space.
* **Lemma 2**: `prox_step_smooth` (`α ≤ 1 / (2 L)`) and
  `prox_step_nonsmooth` (`G`-Lipschitz `f`, arbitrary `α > 0`) one-step proximal descent bounds.
* **Lemma 3**: `prox_radius_recursion` distance-to-minimizer recursion
  for `0 < α ≤ 1 / L` on composite objectives `f + r`.
* **Lemma 4**: `prefix_comparison` telescoping comparison inequality for
  the potential sequence `(S_t, v_t, z_t, P_t, A_t)`.
* **Lemma 5**: `linear_decay_weights` exact closed-form formulas and
  upper bounds for the linearly decaying schedule `η_k = η * (T - k) / T`.

## Main declarations

* `Papers.arxiv_2610_18555.strong_smooth_lower_bound`,
  `Papers.arxiv_2610_18555.grad_cocoercive`
* `Papers.arxiv_2610_18555.prox_step_smooth`,
  `Papers.arxiv_2610_18555.prox_step_nonsmooth`
* `Papers.arxiv_2610_18555.prox_radius_recursion`
* `Papers.arxiv_2610_18555.prefix_comparison`
* `Papers.arxiv_2610_18555.linear_decay_weights`

## Source correspondence

* Appendix A.1: `strong_smooth_lower_bound`, `grad_cocoercive`.
* Appendix A.1: `prox_step_smooth`, `prox_step_nonsmooth`.
* Appendix A.1: `prox_radius_recursion`.
* Appendix A.2: `prefix_comparison`.
* Appendix A.2: `linear_decay_weights`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_18555

/-! ### 1. Lemma 1: Smoothness Coercivity and Co-coercivity -/

section SmoothCocoercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 1, eq. (294)**: If `f` is convex and `L`-smooth (`0 < L`), then
`f y + ⟪gradF y, x - y⟫_ℝ + ‖gradF x - gradF y‖ ^ 2 / (2 * L) ≤ f x` for all `x, y : E`. -/
theorem strong_smooth_lower_bound {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hL : 0 < L) (x y : E) :
    f y + ⟪gradF y, x - y⟫_ℝ + ‖gradF x - gradF y‖ ^ 2 / (2 * L) ≤ f x := by
  have h := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf_conv hf_smooth.hasFDerivAt
    hf_smooth.apply_le_add_inner_add_div_norm_sq y x
  have hdiv : 1 / (2 * L) * ‖gradF x - gradF y‖ ^ 2 = ‖gradF x - gradF y‖ ^ 2 / (2 * L) := by ring
  linarith

/-- **Lemma 1, eq. (296) (Baillon–Haddad co-coercivity)**: If `f` is convex and `L`-smooth
(`0 < L`), then `‖gradF x - gradF y‖ ^ 2 / L ≤ ⟪gradF x - gradF y, x - y⟫_ℝ` for all `x, y : E`. -/
theorem grad_cocoercive {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hL : 0 < L) (x y : E) :
    ‖gradF x - gradF y‖ ^ 2 / L ≤ ⟪gradF x - gradF y, x - y⟫_ℝ := by
  have h1 := strong_smooth_lower_bound hf_conv hf_smooth hL x y
  have h2 := strong_smooth_lower_bound hf_conv hf_smooth hL y x
  rw [norm_sub_rev (gradF y) (gradF x)] at h2
  have hin : ⟪gradF y, x - y⟫_ℝ + ⟪gradF x, y - x⟫_ℝ = -⟪gradF x - gradF y, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  have hdiv : ‖gradF x - gradF y‖ ^ 2 / (2 * L) + ‖gradF x - gradF y‖ ^ 2 / (2 * L) =
      ‖gradF x - gradF y‖ ^ 2 / L := by ring
  linarith

end SmoothCocoercivity

/-! ### 2. Lemma 2: One-Step Proximal Descent Inequalities -/

section ProxStepLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Three-point proximal inequality: for
`x⁺ = prox r α (x - α • (h + e))` (`0 < α`) and `u` with `r u ≠ ⊤`,
`α * ((r x⁺).toReal - (r u).toReal + ⟪h + e, x⁺ - u⟫_ℝ) ≤ D(u, x) - D(u, x⁺) - ‖x⁺ - x‖ ^ 2 / 2`. -/
private lemma prox_threepoint_bound {r : E → EReal}
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2})
    (hr_lsc : LowerSemicontinuous r)
    {α : ℝ} (hα : 0 < α) (x h e u : E) (hu : r u ≠ ⊤) :
    let xPlus := prox r α (x - α • (h + e))
    α * ((r xPlus).toReal - (r u).toReal + ⟪h + e, xPlus - u⟫_ℝ) ≤
      bregmanHalfSq u x - bregmanHalfSq u xPlus - ‖xPlus - x‖ ^ 2 / 2 := by
  intro xPlus
  have hsub := smul_sub_prox_mem_subdiff hr_prop hr_conv hr_lsc hα (x - α • (h + e))
  change α⁻¹ • (x - α • (h + e) - xPlus) ∈ TauCeti.subdifferential (innerₗ E) r xPlus at hsub
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub hu
  rw [innerₗ_apply_apply, real_inner_smul_right] at hineq
  have hvec : x - α • (h + e) - xPlus = (x - xPlus) - α • (h + e) := by abel
  rw [hvec, inner_sub_right, real_inner_smul_right] at hineq
  have hmul : α * ((r xPlus).toReal + α⁻¹ * (⟪u - xPlus, x - xPlus⟫_ℝ - α * ⟪u - xPlus, h + e⟫_ℝ)) ≤
      α * (r u).toReal := mul_le_mul_of_nonneg_left hineq hα.le
  have hcancel : α * (α⁻¹ * (⟪u - xPlus, x - xPlus⟫_ℝ - α * ⟪u - xPlus, h + e⟫_ℝ)) =
      ⟪u - xPlus, x - xPlus⟫_ℝ - α * ⟪u - xPlus, h + e⟫_ℝ := by
    rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  rw [mul_add, hcancel] at hmul
  have hsq : ‖u - x‖ ^ 2 = ‖xPlus - x‖ ^ 2 + ‖u - xPlus‖ ^ 2 - 2 * ⟪u - xPlus, x - xPlus⟫_ℝ := by
    have h1 := norm_sub_sq_real (u - xPlus) (x - xPlus)
    have hdiff : (u - xPlus) - (x - xPlus) = u - x := by abel
    rw [hdiff, norm_sub_rev x xPlus] at h1
    linarith
  have hcomm : ⟪u - xPlus, h + e⟫_ℝ = -⟪h + e, xPlus - u⟫_ℝ := by
    rw [real_inner_comm, show u - xPlus = -(xPlus - u) by abel, inner_neg_right]
  rw [hcomm] at hmul
  simp only [bregmanHalfSq_def]
  ring_nf at hmul ⊢
  linarith

/-- **Lemma 2, smooth case**: For convex `L`-smooth `f` (`0 < L`),
proper convex lsc `r`, `0 < α ≤ 1 / (2 * L)`, and `x⁺ = prox r α (x - α • (gradF x + e))`,
`α * ((f x⁺ + (r x⁺).toReal) - (f u + (r u).toReal)) ≤`
`D(u, x) - D(u, x⁺) + α * ⟪e, u - x⟫_ℝ + α ^ 2 * ‖e‖ ^ 2` for every `u` with `r u ≠ ⊤`. -/
theorem prox_step_smooth {L : ℝ} {f : E → ℝ} {gradF : E → E} {r : E → EReal}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2})
    (hr_lsc : LowerSemicontinuous r)
    (hL : 0 < L) {α : ℝ} (hα : 0 < α) (hαL : α ≤ 1 / (2 * L)) (x e u : E) (hu : r u ≠ ⊤) :
    let xPlus := prox r α (x - α • (gradF x + e))
    α * ((f xPlus + (r xPlus).toReal) - (f u + (r u).toReal)) ≤
      bregmanHalfSq u x - bregmanHalfSq u xPlus + α * ⟪e, u - x⟫_ℝ + α ^ 2 * ‖e‖ ^ 2 := by
  intro xPlus
  have h3 := prox_threepoint_bound hr_prop hr_conv hr_lsc hα x (gradF x) e u hu
  dsimp only at h3
  have hs1 : f xPlus - f x ≤ ⟪gradF x, xPlus - x⟫_ℝ + L / 2 * ‖xPlus - x‖ ^ 2 := by
    linarith [hf_smooth.apply_le_add_inner_add_div_norm_sq x xPlus]
  have hs2 : f x - f u ≤ ⟪gradF x, x - u⟫_ℝ := by
    have hconv := hf_conv.add_inner_le_of_hasFDerivAt (hf_smooth.hasFDerivAt x) u
    have hneg : ⟪gradF x, u - x⟫_ℝ = -⟪gradF x, x - u⟫_ℝ := by
      rw [show u - x = -(x - u) by abel, inner_neg_right]
    linarith
  have hf_diff : f xPlus - f u ≤ ⟪gradF x, xPlus - u⟫_ℝ + L / 2 * ‖xPlus - x‖ ^ 2 := by
    have hin : ⟪gradF x, xPlus - x⟫_ℝ + ⟪gradF x, x - u⟫_ℝ = ⟪gradF x, xPlus - u⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    linarith
  have hmul_f : α * (f xPlus - f u) ≤
      α * ⟪gradF x, xPlus - u⟫_ℝ + α * (L / 2 * ‖xPlus - x‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hf_diff hα.le
    linarith
  have hinner_split : ⟪gradF x + e, xPlus - u⟫_ℝ =
      ⟪gradF x, xPlus - u⟫_ℝ + ⟪e, xPlus - x⟫_ℝ - ⟪e, u - x⟫_ℝ := by
    rw [inner_add_left]
    have h1 : ⟪e, xPlus - u⟫_ℝ = ⟪e, xPlus - x⟫_ℝ - ⟪e, u - x⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1
      abel
    linarith
  have hL_quad : α * (L / 2 * ‖xPlus - x‖ ^ 2) - ‖xPlus - x‖ ^ 2 / 2 ≤
      -(1 / 4 : ℝ) * ‖xPlus - x‖ ^ 2 := by
    have hLα : α * (2 * L) ≤ 1 := (le_div_iff₀ (by positivity)).1 hαL
    nlinarith [sq_nonneg ‖xPlus - x‖]
  have hcs : -α * ⟪e, xPlus - x⟫_ℝ ≤ α * ‖e‖ * ‖xPlus - x‖ := by
    have h1 : -⟪e, xPlus - x⟫_ℝ ≤ ‖e‖ * ‖xPlus - x‖ := by
      linarith [neg_abs_le ⟪e, xPlus - x⟫_ℝ, abs_real_inner_le_norm e (xPlus - x)]
    nlinarith [hα.le]
  have hcomp_sq : 0 ≤ (‖xPlus - x‖ / 2 - α * ‖e‖) ^ 2 := sq_nonneg _
  nlinarith

omit [CompleteSpace E] in
/-- Subgradient norm bound for `G`-Lipschitz functions (`0 ≤ G`):
if `h ∈ ∂ f x` and `LipschitzWith (Real.toNNReal G) f`, then `‖h‖ ≤ G`. -/
theorem norm_subgrad_le_of_lipschitz {G : ℝ} {f : E → ℝ} {x h : E}
    (hG : 0 ≤ G) (hf_lip : LipschitzWith (Real.toNNReal G) f)
    (hh : h ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) :
    ‖h‖ ≤ G := by
  by_cases hh0 : h = 0
  · simp [hh0, hG]
  · have hpos : 0 < ‖h‖ := norm_pos_iff.2 hh0
    rw [TauCeti.mem_subdifferential_coe_iff] at hh
    set y : E := x + (1 / ‖h‖) • h
    have hsub := hh y
    rw [innerₗ_apply_apply] at hsub
    have hyx : y - x = (1 / ‖h‖) • h := by dsimp only [y]; abel
    rw [hyx, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      div_mul_cancel₀ _ hpos.ne', one_mul] at hsub
    have hlip := hf_lip.dist_le_mul y x
    rw [Real.coe_toNNReal G hG, Real.dist_eq, dist_eq_norm, hyx, norm_smul,
      Real.norm_of_nonneg (by positivity), one_div_mul_cancel hpos.ne', mul_one] at hlip
    linarith [le_abs_self (f y - f x)]

/-- **Lemma 2, nonsmooth case**: For convex `G`-Lipschitz `f`
(`0 ≤ G`), proper convex lsc `r`, `h ∈ ∂ f x`, `0 < α`, and `x⁺ = prox r α (x - α • (h + e))`,
`α * ((f x⁺ + (r x⁺).toReal) - (f u + (r u).toReal)) ≤`
`D(u, x) - D(u, x⁺) + α * ⟪e, u - x⟫_ℝ + α ^ 2 * (‖e‖ ^ 2 + 4 * G ^ 2)`
for every `u` with `r u ≠ ⊤`. -/
theorem prox_step_nonsmooth {G : ℝ} {f : E → ℝ} {r : E → EReal}
    (hf_lip : LipschitzWith (Real.toNNReal G) f)
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2})
    (hr_lsc : LowerSemicontinuous r)
    (hG : 0 ≤ G) {α : ℝ} (hα : 0 < α) (x h e u : E)
    (hh : h ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x)
    (hu : r u ≠ ⊤) :
    let xPlus := prox r α (x - α • (h + e))
    α * ((f xPlus + (r xPlus).toReal) - (f u + (r u).toReal)) ≤
      bregmanHalfSq u x - bregmanHalfSq u xPlus + α * ⟪e, u - x⟫_ℝ +
        α ^ 2 * (‖e‖ ^ 2 + 4 * G ^ 2) := by
  intro xPlus
  have h3 := prox_threepoint_bound hr_prop hr_conv hr_lsc hα x h e u hu
  dsimp only at h3
  have hh_norm : ‖h‖ ≤ G := norm_subgrad_le_of_lipschitz hG hf_lip hh
  have hh_mem := hh
  rw [TauCeti.mem_subdifferential_coe_iff] at hh_mem
  have hfu : f x - f u ≤ ⟪h, x - u⟫_ℝ := by
    have h1 := hh_mem u
    rw [innerₗ_apply_apply] at h1
    have hcomm : ⟪u - x, h⟫_ℝ = -⟪h, x - u⟫_ℝ := by
      rw [real_inner_comm, show u - x = -(x - u) by abel, inner_neg_right]
    linarith
  have hfx : f xPlus - f x ≤ G * ‖xPlus - x‖ := by
    have hlip := hf_lip.dist_le_mul xPlus x
    rw [Real.coe_toNNReal G hG, Real.dist_eq, dist_eq_norm] at hlip
    exact (le_abs_self _).trans hlip
  have hhx : ⟪h, x - xPlus⟫_ℝ ≤ G * ‖xPlus - x‖ := by
    have h1 : ⟪h, x - xPlus⟫_ℝ ≤ ‖h‖ * ‖x - xPlus‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm h (x - xPlus))
    rw [norm_sub_rev x xPlus] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hh_norm (norm_nonneg _))
  have hf_diff : f xPlus - f u ≤ ⟪h, xPlus - u⟫_ℝ + 2 * G * ‖xPlus - x‖ := by
    have hin : ⟪h, xPlus - u⟫_ℝ + ⟪h, x - xPlus⟫_ℝ = ⟪h, x - u⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel']
    linarith
  have hmul_f : α * (f xPlus - f u) ≤
      α * ⟪h, xPlus - u⟫_ℝ + 2 * α * G * ‖xPlus - x‖ := by
    have h1 := mul_le_mul_of_nonneg_left hf_diff hα.le
    linarith
  have hinner_split : ⟪h + e, xPlus - u⟫_ℝ =
      ⟪h, xPlus - u⟫_ℝ + ⟪e, xPlus - x⟫_ℝ - ⟪e, u - x⟫_ℝ := by
    rw [inner_add_left]
    have h1 : ⟪e, xPlus - u⟫_ℝ = ⟪e, xPlus - x⟫_ℝ - ⟪e, u - x⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1
      abel
    linarith
  have hcs : -α * ⟪e, xPlus - x⟫_ℝ ≤ α * ‖e‖ * ‖xPlus - x‖ := by
    have h1 : -⟪e, xPlus - x⟫_ℝ ≤ ‖e‖ * ‖xPlus - x‖ := by
      linarith [neg_abs_le ⟪e, xPlus - x⟫_ℝ, abs_real_inner_le_norm e (xPlus - x)]
    nlinarith [hα.le]
  have hcomp_sq : 0 ≤ (‖xPlus - x‖ - α * (‖e‖ + 2 * G)) ^ 2 / 2 :=
    div_nonneg (sq_nonneg _) zero_le_two
  have hamgm : (‖e‖ + 2 * G) ^ 2 ≤ 2 * ‖e‖ ^ 2 + 8 * G ^ 2 := by
    nlinarith [sq_nonneg (‖e‖ - 2 * G)]
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
  nlinarith

end ProxStepLemmas

/-! ### 3. Lemma 3: Distance-to-Minimizer Recursion -/

section RadiusRecursion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Lemma 3**: Under convexity and `L`-smoothness (`0 < L`) of
`f` and proper convex lsc `r`, for `x⁺ = prox r α (x - α • (gradF x + e))` with `0 < α ≤ 1 / L`
and global minimizer `xStar` of `f + r`,
`‖x⁺ - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - 2 * α * ⟪e, x - xStar⟫_ℝ + 2 * α ^ 2 * ‖e‖ ^ 2`. -/
theorem prox_radius_recursion {L : ℝ} {f : E → ℝ} {gradF : E → E} {r : E → EReal}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2})
    (hr_lsc : LowerSemicontinuous r)
    {xStar : E} (hmin : IsMinOn (TauCeti.erealCompositeObj f r) univ xStar)
    (hL : 0 < L) {α : ℝ} (hα : 0 < α) (hαL : α ≤ 1 / L) (x e : E) :
    let xPlus := prox r α (x - α • (gradF x + e))
    ‖xPlus - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪e, x - xStar⟫_ℝ + 2 * α ^ 2 * ‖e‖ ^ 2 := by
  intro xPlus
  have hfix : prox r α (xStar - α • gradF xStar) = xStar :=
    prox_sub_smul_eq_self_of_isMinOn hr_prop hr_conv hr_lsc hmin (hf_smooth.hasFDerivAt xStar) hα
  have hnonexp : ‖xPlus - xStar‖ ≤
      ‖(x - α • (gradF x + e)) - (xStar - α • gradF xStar)‖ := by
    conv_lhs => rw [← hfix]
    exact norm_prox_sub_prox_le hr_prop hr_conv hr_lsc hα _ _
  have hsq1 : ‖xPlus - xStar‖ ^ 2 ≤
      ‖(x - xStar) - α • ((gradF x - gradF xStar) + e)‖ ^ 2 := by
    have hvec : (x - α • (gradF x + e)) - (xStar - α • gradF xStar) =
        (x - xStar) - α • ((gradF x - gradF xStar) + e) := by module
    rw [← hvec]
    exact pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
  have hexp : ‖(x - xStar) - α • ((gradF x - gradF xStar) + e)‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪gradF x - gradF xStar, x - xStar⟫_ℝ -
        2 * α * ⟪e, x - xStar⟫_ℝ + α ^ 2 * ‖(gradF x - gradF xStar) + e‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - xStar), inner_add_right,
      real_inner_comm (x - xStar) e, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
    ring
  have hnorm_add : ‖(gradF x - gradF xStar) + e‖ ^ 2 ≤
      2 * ‖gradF x - gradF xStar‖ ^ 2 + 2 * ‖e‖ ^ 2 := by
    have htri : ‖(gradF x - gradF xStar) + e‖ ≤ ‖gradF x - gradF xStar‖ + ‖e‖ :=
      norm_add_le _ _
    have h2 : ‖(gradF x - gradF xStar) + e‖ ^ 2 ≤ (‖gradF x - gradF xStar‖ + ‖e‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖gradF x - gradF xStar‖ - ‖e‖)]
  have hcoco := grad_cocoercive hf_conv hf_smooth hL x xStar
  have hαL' : α * L ≤ 1 := (le_div_iff₀ hL).1 hαL
  have hdiff_nonpos : 2 * α * (α - 1 / L) * ‖gradF x - gradF xStar‖ ^ 2 ≤ 0 := by
    have h1 : α - 1 / L ≤ 0 := sub_nonpos.2 hαL
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1) (sq_nonneg _)
  have hcoco_mul : -(2 * α * ⟪gradF x - gradF xStar, x - xStar⟫_ℝ) ≤
      -(2 * α / L) * ‖gradF x - gradF xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcoco (show 0 ≤ 2 * α by positivity)
    have h2 : 2 * α * (‖gradF x - gradF xStar‖ ^ 2 / L) =
        2 * α / L * ‖gradF x - gradF xStar‖ ^ 2 := by ring
    linarith
  have hident : -(2 * α / L) * ‖gradF x - gradF xStar‖ ^ 2 +
      2 * α ^ 2 * ‖gradF x - gradF xStar‖ ^ 2 =
      2 * α * (α - 1 / L) * ‖gradF x - gradF xStar‖ ^ 2 := by
    field_simp [hL.ne']
    ring
  nlinarith [sq_nonneg α]

end RadiusRecursion

/-! ### 4. Lemma 4: Prefix Comparison Inequality -/

section PrefixComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step difference `stepSuffixSum η T m - stepSuffixSum η T (m + 1) = η m` for `m < T`. -/
private lemma stepSuffixSum_sub_succ (η : ℕ → ℝ) {T m : ℕ} (hm : m < T) :
    stepSuffixSum η T m - stepSuffixSum η T (m + 1) = η m := by
  have h1 : ∑ j ∈ Finset.Ico m T, η j =
      (∑ j ∈ Finset.Ico m (m + 1), η j) + ∑ j ∈ Finset.Ico (m + 1) T, η j :=
    (Finset.sum_Ico_consecutive η (Nat.le_succ m) hm).symm
  rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
  rw [stepSuffixSum_def, stepSuffixSum_def]
  linarith

/-- Positivity and monotonicity of `stepSuffixSum` and `weight` when `0 < η k` for `k < T`. -/
lemma weight_pos_and_mono {η : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (hη : ∀ k < T, 0 < η k) :
    (∀ k < T, 0 < stepSuffixSum η T k) ∧
      (∀ k ≤ T, 0 < weight η T k) ∧
      (∀ k < T, weight η T k ≤ weight η T (k + 1)) := by
  have hS_pos : ∀ k < T, 0 < stepSuffixSum η T k := fun k hk ↦
    Finset.sum_pos (fun j hj ↦ hη j (Finset.mem_Ico.1 hj).2) ⟨k, Finset.mem_Ico.2 ⟨le_rfl, hk⟩⟩
  have hη_last : 0 < η (T - 1) := hη (T - 1) (Nat.sub_lt hT Nat.one_pos)
  have hw_pos : ∀ k ≤ T, 0 < weight η T k := by
    intro k hk
    cases k with
    | zero =>
      rw [weight_zero]
      exact div_pos hη_last (hS_pos 0 hT)
    | succ m =>
      rw [weight_succ]
      exact div_pos hη_last (hS_pos m (Nat.lt_of_succ_le hk))
  have hw_mono : ∀ k < T, weight η T k ≤ weight η T (k + 1) := by
    intro k hk
    cases k with
    | zero =>
      rw [weight_zero, weight_succ]
    | succ m =>
      rw [weight_succ, weight_succ]
      have hS_step : stepSuffixSum η T (m + 1) ≤ stepSuffixSum η T m := by
        linarith [stepSuffixSum_sub_succ η (Nat.lt_of_succ_lt hk),
          hη m (Nat.lt_of_succ_lt hk)]
      exact div_le_div_of_nonneg_left hη_last.le (hS_pos (m + 1) hk) hS_step
  exact ⟨hS_pos, hw_pos, hw_mono⟩

/-- If `D` is convex, `xStar ∈ D`, and `x k ∈ D` for all `k ≤ T`, then `anchorSeq v x xStar s ∈ D`
for all `s ≤ T`. -/
lemma anchorSeq_mem_of_convex {D : Set E} (hD : Convex ℝ D) {v : ℕ → ℝ} {x : ℕ → E} {xStar : E}
    {T : ℕ} (hv_pos : ∀ k ≤ T, 0 < v k) (hv_mono : ∀ k < T, v k ≤ v (k + 1))
    (hxStar : xStar ∈ D) (hx : ∀ k ≤ T, x k ∈ D) :
    ∀ s ≤ T, anchorSeq v x xStar s ∈ D := by
  intro s hs
  induction s with
  | zero => exact hxStar
  | succ m ih =>
    rw [anchorSeq_succ]
    have hmT : m < T := Nat.lt_of_succ_le hs
    have ha : 0 ≤ v m / v (m + 1) :=
      div_nonneg (hv_pos m hmT.le).le (hv_pos (m + 1) hs).le
    have hb : 0 ≤ 1 - v m / v (m + 1) :=
      sub_nonneg.2 ((div_le_one (hv_pos (m + 1) hs)).2 (hv_mono m hmT))
    exact hD (ih hmT.le) (hx m hmT.le) ha hb (add_sub_cancel _ _)

/-- **Lemma 4**: Let `F : E → ℝ` be convex on a convex set `D` containing
`xStar` and `x 0, ..., x T`, with `Δ k := F (x k) - F xStar ≥ 0` for `k ≤ T`. If for every
`k < T` and `u ∈ D`,
`η k * (F (x (k + 1)) - F u) ≤ D(u, x k) - D(u, x (k + 1)) + η k * ⟪e k, u - x k⟫_ℝ + ρ k`
with `0 ≤ ρ k`, then for every `s` with `1 ≤ s ≤ T`,
`P s + η (s - 1) * v s * Δ s + S_s * ∑_{j=1}^{s-1} (v (j + 1) - v j) * Δ j ≤`
`P 0 + ∑_{k < s} v (k + 1) * ρ k + ∑_{k < s} ⟪e k, A k⟫_ℝ`,
and every term on the left-hand side is nonnegative. -/
theorem prefix_comparison {D : Set E} (hD : Convex ℝ D) {F : E → ℝ} (hF_conv : ConvexOn ℝ D F)
    {η : ℕ → ℝ} {e : ℕ → E} {ρ : ℕ → ℝ} {x : ℕ → E} {xStar : E} {T : ℕ}
    (hT : 1 ≤ T) (hη : ∀ k < T, 0 < η k)
    (hxStar : xStar ∈ D) (hx : ∀ k ≤ T, x k ∈ D)
    (hmin : ∀ k ≤ T, F xStar ≤ F (x k))
    (hstep : ∀ k < T, ∀ u ∈ D,
      η k * (F (x (k + 1)) - F u) ≤
        bregmanHalfSq u (x k) - bregmanHalfSq u (x (k + 1)) +
          η k * ⟪e k, u - x k⟫_ℝ + ρ k) :
    let v := weight η T
    let z := anchorSeq v x xStar
    let P := potential v z x
    let Δ := fun k ↦ F (x k) - F xStar
    ∀ s : ℕ, 1 ≤ s → s ≤ T →
      0 ≤ P s ∧
      0 ≤ η (s - 1) * v s * Δ s ∧
      0 ≤ stepSuffixSum η T s * ∑ j ∈ Finset.Ico 1 s, (v (j + 1) - v j) * Δ j ∧
      P s + η (s - 1) * v s * Δ s +
        stepSuffixSum η T s * ∑ j ∈ Finset.Ico 1 s, (v (j + 1) - v j) * Δ j ≤
        P 0 + ∑ k ∈ Finset.range s, v (k + 1) * ρ k +
          ∑ k ∈ Finset.range s, ⟪e k, coeffVec η v z x k⟫_ℝ := by
  intro v z P Δ s hs1 hsT
  obtain ⟨_, hv_pos, hv_mono⟩ := weight_pos_and_mono hT hη
  have hz_mem : ∀ k ≤ T, z k ∈ D :=
    anchorSeq_mem_of_convex hD hv_pos hv_mono hxStar hx
  have hP_nonneg : 0 ≤ P s := by
    dsimp only [P]
    rw [potential_eq]
    exact mul_nonneg (hv_pos s hsT).le (bregmanHalfSq_nonneg _ _)
  have hΔ_last_nonneg : 0 ≤ η (s - 1) * v s * Δ s :=
    mul_nonneg (mul_nonneg (hη (s - 1) (by omega)).le
      (hv_pos s hsT).le) (sub_nonneg.2 (hmin s hsT))
  have hS_nonneg : 0 ≤ stepSuffixSum η T s :=
    Finset.sum_nonneg fun j hj ↦ (hη j (Finset.mem_Ico.1 hj).2).le
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Ico 1 s, (v (j + 1) - v j) * Δ j :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (sub_nonneg.2 (hv_mono j (Nat.lt_of_lt_of_le (Finset.mem_Ico.1 hj).2 hsT)))
        (sub_nonneg.2 (hmin j (Nat.le_of_lt (Nat.lt_of_lt_of_le (Finset.mem_Ico.1 hj).2 hsT))))
  refine ⟨hP_nonneg, hΔ_last_nonneg, mul_nonneg hS_nonneg hsum_nonneg, ?_⟩
  have hz_conv : ∀ k ≤ T, v k * F (z k) ≤
      v 0 * F xStar + ∑ j ∈ Finset.range k, (v (j + 1) - v j) * F (x j) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [z]
      rw [anchorSeq_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    | succ m ih =>
      have hmT : m < T := Nat.lt_of_succ_le hk
      have hvm1 : v (m + 1) ≠ 0 := (hv_pos (m + 1) hk).ne'
      have ha : 0 ≤ v m / v (m + 1) := div_nonneg (hv_pos m hmT.le).le (hv_pos (m + 1) hk).le
      have hb : 0 ≤ 1 - v m / v (m + 1) :=
        sub_nonneg.2 ((div_le_one (hv_pos (m + 1) hk)).2 (hv_mono m hmT))
      have hFz : F (z (m + 1)) ≤ (v m / v (m + 1)) * F (z m) +
          (1 - v m / v (m + 1)) * F (x m) := by
        dsimp only [z]
        rw [anchorSeq_succ]
        simpa only [smul_eq_mul] using
          hF_conv.2 (hz_mem m hmT.le) (hx m hmT.le) ha hb (add_sub_cancel _ _)
      have hmul := mul_le_mul_of_nonneg_left hFz (hv_pos (m + 1) hk).le
      have hc1 : weight η T (m + 1) * (v m / v (m + 1) * F (z m)) = v m * F (z m) := by
        change v (m + 1) * (v m / v (m + 1) * F (z m)) = v m * F (z m)
        field_simp [hvm1]
      have hc2 : weight η T (m + 1) * ((1 - v m / v (m + 1)) * F (x m)) =
          (v (m + 1) - v m) * F (x m) := by
        change v (m + 1) * ((1 - v m / v (m + 1)) * F (x m)) = (v (m + 1) - v m) * F (x m)
        field_simp [hvm1]
      rw [mul_add, hc1, hc2] at hmul
      rw [Finset.sum_range_succ]
      change weight η T (m + 1) * F (z (m + 1)) ≤ _
      linarith [ih hmT.le]
  have hv_tel : ∀ k, v 0 + ∑ j ∈ Finset.range k, (v (j + 1) - v j) = v k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith
  have hF_gap : ∀ k < T, v (k + 1) * Δ (k + 1) -
      ∑ j ∈ Finset.range (k + 1), (v (j + 1) - v j) * Δ j ≤
      v (k + 1) * (F (x (k + 1)) - F (z (k + 1))) := by
    intro k hk
    have hsum_Δ : ∑ j ∈ Finset.range (k + 1), (v (j + 1) - v j) * Δ j =
        (∑ j ∈ Finset.range (k + 1), (v (j + 1) - v j) * F (x j)) -
          (v (k + 1) - v 0) * F xStar := by
      have h1 : ∑ j ∈ Finset.range (k + 1), (v (j + 1) - v j) * Δ j =
          (∑ j ∈ Finset.range (k + 1), (v (j + 1) - v j) * F (x j)) -
            (∑ j ∈ Finset.range (k + 1), (v (j + 1) - v j)) * F xStar := by
        simp only [Δ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h2 : (∑ j ∈ Finset.range (k + 1), (v (j + 1) - v j)) * F xStar =
          (v (k + 1) - v 0) * F xStar := by
        congr 1
        linarith [hv_tel (k + 1)]
      linarith
    have hcz := hz_conv (k + 1) hk
    dsimp only [Δ]
    linarith
  have honestep : ∀ k < T,
      P (k + 1) + η k * (v (k + 1) * Δ (k + 1) -
        ∑ j ∈ Finset.range (k + 1), (v (j + 1) - v j) * Δ j) ≤
      P k + v (k + 1) * ρ k + ⟪e k, coeffVec η v z x k⟫_ℝ := by
    intro k hk
    have hkT : k + 1 ≤ T := hk
    have hvm1 : v (k + 1) ≠ 0 := (hv_pos (k + 1) hkT).ne'
    have hzs : z (k + 1) - x k = (v k / v (k + 1)) • (z k - x k) := by
      dsimp only [z]
      rw [anchorSeq_succ]
      module
    have hPD : v (k + 1) * bregmanHalfSq (z (k + 1)) (x k) ≤ P k := by
      rw [bregmanHalfSq_def, hzs, norm_smul, Real.norm_of_nonneg
        (div_nonneg (hv_pos k hk.le).le (hv_pos (k + 1) hkT).le), mul_pow]
      have heq : v (k + 1) * ((v k / v (k + 1)) ^ 2 * ‖z k - x k‖ ^ 2 / 2) =
          (v k / v (k + 1)) * (v k * bregmanHalfSq (z k) (x k)) := by
        rw [bregmanHalfSq_def]
        field_simp [hvm1]
      have hPk : v k * bregmanHalfSq (z k) (x k) = P k := (potential_eq v z x k).symm
      rw [heq, hPk]
      exact mul_le_of_le_one_left
        (by rw [← hPk]; exact mul_nonneg (hv_pos k hk.le).le (bregmanHalfSq_nonneg _ _))
        ((div_le_one (hv_pos (k + 1) hkT)).2 (hv_mono k hk))
    have hA : η k * (v (k + 1) * ⟪e k, z (k + 1) - x k⟫_ℝ) =
        ⟪e k, coeffVec η v z x k⟫_ℝ := by
      rw [hzs, real_inner_smul_right, coeffVec_def, real_inner_smul_right]
      field_simp [hvm1]
    have hs := mul_le_mul_of_nonneg_left (hstep k hk (z (k + 1)) (hz_mem (k + 1) hkT))
      (hv_pos (k + 1) hkT).le
    have hfg := mul_le_mul_of_nonneg_left (hF_gap k hk) (hη k hk).le
    have hP_succ : v (k + 1) * bregmanHalfSq (z (k + 1)) (x (k + 1)) = P (k + 1) :=
      (potential_succ v z x k).symm
    linarith
  have hsum_step : P s + ∑ k ∈ Finset.range s, η k * v (k + 1) * Δ (k + 1) -
      ∑ k ∈ Finset.range s, η k * ∑ j ∈ Finset.range (k + 1), (v (j + 1) - v j) * Δ j ≤
      P 0 + ∑ k ∈ Finset.range s, v (k + 1) * ρ k +
        ∑ k ∈ Finset.range s, ⟪e k, coeffVec η v z x k⟫_ℝ := by
    have htel : ∑ k ∈ Finset.range s, (P (k + 1) - P k) = P s - P 0 :=
      Finset.sum_range_sub P s
    have htel' := Finset.sum_sub_distrib (f := fun k ↦ P (k + 1)) (g := P) (s := Finset.range s)
    have hsum_all := Finset.sum_le_sum fun k (hk : k ∈ Finset.range s) ↦
      honestep k (Nat.lt_of_lt_of_le (Finset.mem_range.1 hk) hsT)
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mul_assoc] at hsum_all
    linarith
  have hsum1 : ∑ k ∈ Finset.range s, η k * v (k + 1) * Δ (k + 1) =
      η (s - 1) * v s * Δ s + ∑ j ∈ Finset.Ico 1 s, η (j - 1) * v j * Δ j := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hs1)
    rw [Finset.sum_range_succ, Nat.succ_sub_one]
    have hshift : ∑ k ∈ Finset.range m, η k * v (k + 1) * Δ (k + 1) =
        ∑ j ∈ Finset.Ico 1 (m + 1), η (j - 1) * v j * Δ j := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Ico]
        omega
      · intro k₁ _ k₂ _ h
        omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro k _
        simp
    rw [hshift, add_comm]
  have hsum2 : ∑ k ∈ Finset.range s, η k * ∑ j ∈ Finset.range (k + 1), (v (j + 1) - v j) * Δ j =
      ∑ j ∈ Finset.Ico 1 s, (v (j + 1) - v j) *
        (stepSuffixSum η T j - stepSuffixSum η T s) * Δ j := by
    have hswap : ∑ k ∈ Finset.range s, η k * ∑ j ∈ Finset.range (k + 1), (v (j + 1) - v j) * Δ j =
        ∑ j ∈ Finset.range s, (v (j + 1) - v j) * (∑ k ∈ Finset.Ico j s, η k) * Δ j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
        omega
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; cases h; rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
        rcases hq with ⟨hq1, hq2, hq3⟩
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · intro p _
        dsimp only
        ring
    rw [hswap]
    have hzero : (v 1 - v 0) * (∑ k ∈ Finset.Ico 0 s, η k) * Δ 0 = 0 := by
      have hv01 : v 1 = v 0 := by
        change weight η T 1 = weight η T 0
        rw [weight_succ, weight_zero]
      simp [hv01]
    have hsplit : ∑ j ∈ Finset.range s, (v (j + 1) - v j) * (∑ k ∈ Finset.Ico j s, η k) * Δ j =
        (v 1 - v 0) * (∑ k ∈ Finset.Ico 0 s, η k) * Δ 0 +
          ∑ j ∈ Finset.Ico 1 s, (v (j + 1) - v j) * (∑ k ∈ Finset.Ico j s, η k) * Δ j := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hs1]
    rw [hsplit, hzero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjs : j ≤ s := (Finset.mem_Ico.1 hj).2.le
    have hIco : ∑ k ∈ Finset.Ico j T, η k =
        (∑ k ∈ Finset.Ico j s, η k) + ∑ k ∈ Finset.Ico s T, η k :=
      (Finset.sum_Ico_consecutive η hjs hsT).symm
    have hSdiff : ∑ k ∈ Finset.Ico j s, η k = stepSuffixSum η T j - stepSuffixSum η T s := by
      rw [stepSuffixSum_def, stepSuffixSum_def]
      linarith
    rw [hSdiff]
  have hterm_id : ∀ j ∈ Finset.Ico 1 s,
      η (j - 1) * v j * Δ j -
        (v (j + 1) - v j) * (stepSuffixSum η T j - stepSuffixSum η T s) * Δ j =
      stepSuffixSum η T s * ((v (j + 1) - v j) * Δ j) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    have hmT : m + 1 < T := Nat.lt_of_lt_of_le (Finset.mem_Ico.1 hj).2 hsT
    have hS_diff : stepSuffixSum η T m - stepSuffixSum η T (m + 1) = η m :=
      stepSuffixSum_sub_succ η (Nat.lt_of_succ_lt hmT)
    have hSm_pos : stepSuffixSum η T m ≠ 0 :=
      ((weight_pos_and_mono hT hη).1 m (Nat.lt_of_succ_lt hmT)).ne'
    have hSm1_pos : stepSuffixSum η T (m + 1) ≠ 0 :=
      ((weight_pos_and_mono hT hη).1 (m + 1) hmT).ne'
    have hv_rel : η m * v (m + 1) = stepSuffixSum η T (m + 1) * (v (m + 2) - v (m + 1)) := by
      dsimp only [v]
      rw [weight_succ, weight_succ]
      have h1 : η m = stepSuffixSum η T m - stepSuffixSum η T (m + 1) := hS_diff.symm
      rw [h1]
      field_simp [hSm_pos, hSm1_pos]
    calc η m * v (m + 1) * Δ (m + 1) -
          (v (m + 2) - v (m + 1)) * (stepSuffixSum η T (m + 1) - stepSuffixSum η T s) * Δ (m + 1)
        = (η m * v (m + 1) - (v (m + 2) - v (m + 1)) *
            (stepSuffixSum η T (m + 1) - stepSuffixSum η T s)) * Δ (m + 1) := by ring
      _ = (stepSuffixSum η T (m + 1) * (v (m + 2) - v (m + 1)) -
            (v (m + 2) - v (m + 1)) * (stepSuffixSum η T (m + 1) - stepSuffixSum η T s)) *
            Δ (m + 1) := by rw [hv_rel]
      _ = stepSuffixSum η T s * ((v (m + 2) - v (m + 1)) * Δ (m + 1)) := by ring
  have hdiff_sum :
      (∑ j ∈ Finset.Ico 1 s, η (j - 1) * v j * Δ j) -
        (∑ j ∈ Finset.Ico 1 s,
          (v (j + 1) - v j) * (stepSuffixSum η T j - stepSuffixSum η T s) * Δ j) =
      stepSuffixSum η T s * ∑ j ∈ Finset.Ico 1 s, (v (j + 1) - v j) * Δ j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm_id
  linarith

end PrefixComparison

/-! ### 5. Lemma 5: Weights for the Linearly Decaying Schedule -/

section LinearDecayWeights

/-- Helper sum identity:
`∑ j ∈ Finset.Ico k T, ((T - j : ℕ) : ℝ) = ((T - k) * (T - k + 1) : ℕ) / 2`. -/
private lemma sum_Ico_sub_eq (T k : ℕ) :
    (∑ j ∈ Finset.Ico k T, ((T - j : ℕ) : ℝ)) =
      (((T - k) * (T - k + 1) : ℕ) : ℝ) / 2 := by
  have hnat : 2 * ∑ j ∈ Finset.Ico k T, (T - j) = (T - k) * (T - k + 1) := by
    have hbij : ∑ j ∈ Finset.Ico k T, (T - j) = ∑ i ∈ Finset.range (T - k), (i + 1) := by
      refine Finset.sum_bij (fun j _ ↦ T - j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact Finset.mem_range.2 (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        exact ⟨T - 1 - i, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        omega
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have htri := Finset.sum_range_id_mul_two (T - k)
    rcases Nat.eq_zero_or_pos (T - k) with h0 | hpos
    · simp [h0]
    · have hsub : T - k - 1 + 1 = T - k := Nat.sub_add_cancel hpos
      nlinarith
  have hcast : (2 : ℝ) * ∑ j ∈ Finset.Ico k T, ((T - j : ℕ) : ℝ) =
      (((T - k) * (T - k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Lemma 5**: For `η_k = linearDecayStepSize η T k` with `0 < η` and
`1 ≤ T`, the potential quantities satisfy:
1. `v (k + 1) = 2 / ((T - k) * (T - k + 1))` for `k < T`, `v T = 1`, `η (T - 1) = η / T`,
2. `P 0 ≤ R ^ 2 / T ^ 2` when `‖x 0 - xStar‖ ≤ R`,
3. `2 * η_k ^ 2 * v (k + 1) ≤ 4 * η ^ 2 / T ^ 2` for `k < T`,
4. `η_k * √(v k) ≤ √2 * η / T` for `k < T`. -/
theorem linear_decay_weights {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η R : ℝ} {T : ℕ} {x : ℕ → E} {xStar : E}
    (hη : 0 < η) (hT : 1 ≤ T) (hx0 : ‖x 0 - xStar‖ ≤ R) :
    let step := linearDecayStepSize η T
    let v := weight step T
    let z := anchorSeq v x xStar
    let P := potential v z x
    (∀ k < T, v (k + 1) = 2 / (((T - k) * (T - k + 1) : ℕ) : ℝ)) ∧
    v T = 1 ∧
    step (T - 1) = η / (T : ℝ) ∧
    P 0 ≤ R ^ 2 / (T : ℝ) ^ 2 ∧
    (∀ k < T, 2 * step k ^ 2 * v (k + 1) ≤ 4 * η ^ 2 / (T : ℝ) ^ 2) ∧
    (∀ k < T, step k * Real.sqrt (v k) ≤ Real.sqrt 2 * η / (T : ℝ)) := by
  intro step v z P
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hS_eq : ∀ k ≤ T, stepSuffixSum step T k =
      η * (((T - k) * (T - k + 1) : ℕ) : ℝ) / (2 * (T : ℝ)) := by
    intro k _
    rw [stepSuffixSum_def]
    dsimp only [step]
    have hsum : ∑ j ∈ Finset.Ico k T, linearDecayStepSize η T j =
        (η / (T : ℝ)) * ∑ j ∈ Finset.Ico k T, ((T - j : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [linearDecayStepSize_def]
      ring
    rw [hsum, sum_Ico_sub_eq T k]
    ring
  have hv_eq : ∀ k < T, v (k + 1) = 2 / (((T - k) * (T - k + 1) : ℕ) : ℝ) := by
    intro k hk
    have hTk : 0 < (((T - k) * (T - k + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.mul_pos (Nat.sub_pos_of_lt hk) (Nat.succ_pos _))
    dsimp only [v]
    rw [weight_succ, show step (T - 1) = η / (T : ℝ) from linearDecayStepSize_last η hT,
      hS_eq k hk.le]
    field_simp [hη.ne', hT_pos.ne', hTk.ne']
  have hvT : v T = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hT)
    rw [hv_eq m (Nat.lt_succ_self m), show m + 1 - m = 1 by omega]
    norm_num
  have hstep_last : step (T - 1) = η / (T : ℝ) := linearDecayStepSize_last η hT
  have hP0 : P 0 ≤ R ^ 2 / (T : ℝ) ^ 2 := by
    have hv0 : v 0 = 2 / ((T * (T + 1) : ℕ) : ℝ) := by
      have h1 := hv_eq 0 hT
      simp only [Nat.sub_zero] at h1
      dsimp only [v] at h1 ⊢
      rw [weight_succ] at h1
      rw [weight_zero, h1]
    dsimp only [P, z]
    rw [potential_zero, hv0, bregmanHalfSq_def, anchorSeq_zero]
    have hnorm : ‖xStar - x 0‖ ^ 2 ≤ R ^ 2 := by
      rw [norm_sub_rev]
      exact pow_le_pow_left₀ (norm_nonneg _) hx0 2
    have hTT1 : ((T * (T + 1) : ℕ) : ℝ) = (T : ℝ) * ((T : ℝ) + 1) := by push_cast; ring
    rw [hTT1]
    have h1 : 2 / ((T : ℝ) * ((T : ℝ) + 1)) * (‖xStar - x 0‖ ^ 2 / 2) ≤
        2 / ((T : ℝ) * ((T : ℝ) + 1)) * (R ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 2 / ((T : ℝ) * ((T : ℝ) + 1)) * (R ^ 2 / 2) =
        R ^ 2 / ((T : ℝ) * ((T : ℝ) + 1)) := by field_simp [hT_pos.ne']
    have h3 : R ^ 2 / ((T : ℝ) * ((T : ℝ) + 1)) ≤ R ^ 2 / (T : ℝ) ^ 2 := by
      calc R ^ 2 / ((T : ℝ) * ((T : ℝ) + 1))
          ≤ R ^ 2 / ((T : ℝ) * (T : ℝ)) :=
            div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) (by nlinarith)
        _ = R ^ 2 / (T : ℝ) ^ 2 := by ring
    linarith
  have hquad : ∀ k < T, 2 * step k ^ 2 * v (k + 1) ≤ 4 * η ^ 2 / (T : ℝ) ^ 2 := by
    intro k hk
    rw [hv_eq k hk]
    dsimp only [step]
    rw [linearDecayStepSize_def]
    set a : ℝ := ((T - k : ℕ) : ℝ)
    have ha_pos : 0 < a := Nat.cast_pos.2 (Nat.sub_pos_of_lt hk)
    have hcast : (((T - k) * (T - k + 1) : ℕ) : ℝ) = a * (a + 1) := by
      dsimp only [a]; push_cast; ring
    rw [hcast]
    have heq : 2 * (η * a / (T : ℝ)) ^ 2 * (2 / (a * (a + 1))) =
        (4 * η ^ 2 / (T : ℝ) ^ 2) * (a / (a + 1)) := by
      field_simp [hT_pos.ne', ha_pos.ne']
      ring
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  have hsqrt : ∀ k < T, step k * Real.sqrt (v k) ≤ Real.sqrt 2 * η / (T : ℝ) := by
    intro k hk
    have hstep_pos : 0 < step k := linearDecayStepSize_pos hη hk
    have hstep_le : ∀ j < T, 0 < step j := fun j hj ↦ linearDecayStepSize_pos hη hj
    obtain ⟨_, hv_pos, hv_mono⟩ := weight_pos_and_mono hT hstep_le
    have hvk_le : Real.sqrt (v k) ≤ Real.sqrt (v (k + 1)) := Real.sqrt_le_sqrt (hv_mono k hk)
    have hsq_le : (step k * Real.sqrt (v (k + 1))) ^ 2 ≤ (Real.sqrt 2 * η / (T : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hv_pos (k + 1) hk).le, div_pow, mul_pow,
        Real.sq_sqrt zero_le_two]
      have hq : 2 * step k ^ 2 * weight step T (k + 1) ≤ 4 * η ^ 2 / (T : ℝ) ^ 2 := hquad k hk
      have hassoc : 2 * step k ^ 2 * weight step T (k + 1) =
          2 * (step k ^ 2 * weight step T (k + 1)) := by ring
      have hfour : 4 * η ^ 2 / (T : ℝ) ^ 2 = 2 * (2 * η ^ 2 / (T : ℝ) ^ 2) := by ring
      linarith
    have hnonneg_rhs : 0 ≤ Real.sqrt 2 * η / (T : ℝ) := by positivity
    have hprod_le : step k * Real.sqrt (v (k + 1)) ≤ Real.sqrt 2 * η / (T : ℝ) := by
      nlinarith [mul_nonneg hstep_pos.le (Real.sqrt_nonneg (v (k + 1)))]
    exact (mul_le_mul_of_nonneg_left hvk_le hstep_pos.le).trans hprod_le
  exact ⟨hv_eq, hvT, hstep_last, hP0, hquad, hsqrt⟩

end LinearDecayWeights

end Papers.arxiv_2610_18555
