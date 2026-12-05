module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, "A Refined Parameter Condition
   in the Lyapunov Analysis of IGAHD", arXiv:2608.28088, https://arxiv.org/abs/2608.28088.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2608_28088.LyapunovAnalysis

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Velocity Estimates, Strengthened Rates, and Weak Convergence for IGAHD when $\alpha > 3$

Trajectory boundedness, velocity decay rate $\lVert x_{k+1} - x_k \rVert = O(k^{-1})$, weighted
squared-velocity summability $\sum_{k=1}^\infty k \lVert x_k - x_{k-1} \rVert^2 < \infty$,
strengthened $o(k^{-2})$ objective residual and $o(k^{-1})$ velocity rates, anchor distance
convergence, and Hilbert-space Opial weak convergence $(x_k) \rightharpoonup \bar{x} \in X^\star$
when $\alpha > 3$ under the refined parameter condition
$0 < \beta L\sqrt{s} < 1 + \sqrt{1 + sL(1 - sL)}$, under standard Lean axioms, following Samir
Adly, *A Refined Parameter Condition in the Lyapunov Analysis of IGAHD* (`arXiv:2608.28088`).

## Main declarations

* `Papers.arxiv_2608_28088.igahdX_isBounded_range`: uniform boundedness of the IGAHD iterates
  `(igahdX f α s β x₀ x₁)` for $\alpha \ge 3$ under the refined parameter condition.
* `Papers.arxiv_2608_28088.igahdX_succ_sub_isBigO`: velocity decay
  $\lVert x_{k+1} - x_k \rVert = O(k^{-1})$ for $\alpha \ge 3$ under the refined parameter
  condition.
* `Papers.arxiv_2608_28088.summable_mul_norm_igahdX_sub_sq`: weighted squared-velocity
  summability $\sum_{k=0}^\infty (k + 1)\lVert x_{k+1} - x_k \rVert^2 < \infty$ for $\alpha > 3$.
* `Papers.arxiv_2608_28088.igahd_objective_isLittleO_of_gt_three`: strengthened objective
  residual rate $f(x_k) - f^\star = o(k^{-2})$ for $\alpha > 3$ under the refined parameter
  condition.
* `Papers.arxiv_2608_28088.igahdX_succ_sub_isLittleO_of_gt_three`: strengthened velocity decay
  rate $\lVert x_{k+1} - x_k \rVert = o(k^{-1})$ for $\alpha > 3$ under the refined parameter
  condition.
* `Papers.arxiv_2608_28088.exists_tendsto_norm_igahdX_sub_of_mem_argminSet`: convergence of
  $(\lVert x_k - x^\star \rVert)$ for every global minimizer `xStar ∈ argminSet f` when
  $\alpha > 3$.
* `Papers.arxiv_2608_28088.igahd_weak_convergence`: weak convergence of `(igahdX f α s β x₀ x₁)`
  to a global minimizer `xBar ∈ argminSet f` in any real Hilbert space when $\alpha > 3$ under the
  refined parameter condition.
* `Papers.arxiv_2608_28088.halfNormSq_weak_convergence_witness`: concrete non-vacuity witness on
  any real Hilbert space verifying `summable_mul_norm_igahdX_sub_sq`,
  `igahd_objective_isLittleO_of_gt_three`, `igahdX_succ_sub_isLittleO_of_gt_three`, and
  `igahd_weak_convergence` with limit `0` strictly beyond the original parameter threshold.

## Source correspondence

From `refined_parameter_condition_igahd.tex`:

* Boundedness, velocity estimates, and strengthened little-$o$ rates for $\alpha > 3$:
  `igahdX_isBounded_range`, `igahdX_succ_sub_isBigO`, `summable_mul_norm_igahdX_sub_sq`,
  `igahd_objective_isLittleO_of_gt_three`, `igahdX_succ_sub_isLittleO_of_gt_three`.
* Opial anchor distance convergence and weak convergence to $X^\star$:
  `exists_tendsto_norm_igahdX_sub_of_mem_argminSet`, `igahd_weak_convergence`.
* Concrete Hilbert-space witness: `halfNormSq_weak_convergence_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2608_28088

section VelocityAndWeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma summable_one_div_sq_succ :
    Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) ^ 2)) := by
  have hinv : Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    have hhas : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have htel : ∀ N : ℕ,
            ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
              1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [htel]
        have h0 : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      · intro k
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
    refine hhas.summable.congr fun k ↦ ?_
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  have hshift : Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + 2) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hinv
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [← summable_nat_add_iff 1]
  refine hshift.congr fun k ↦ ?_
  push_cast; ring

private lemma sum_range_sub_telescope (u : ℕ → ℝ) (K N : ℕ) :
    ∑ j ∈ Finset.range N, (u (K + j) - u (K + j + 1)) = u K - u (K + N) := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; ring

private lemma sum_range_add_le_tsum {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hu : Summable u)
    (K N : ℕ) : ∑ j ∈ Finset.range N, u (K + j) ≤ ∑' k : ℕ, u k := by
  have hshift : Summable (fun j : ℕ ↦ u (K + j)) :=
    ((summable_nat_add_iff K).mpr hu).congr fun j ↦ by rw [Nat.add_comm]
  calc ∑ j ∈ Finset.range N, u (K + j)
      ≤ ∑' j : ℕ, u (K + j) := hshift.sum_le_tsum _ fun _ _ ↦ hu_nn _
    _ = ∑' j : ℕ, u (j + K) := by congr 1; ext j; rw [Nat.add_comm]
    _ ≤ ∑ j ∈ Finset.range K, u j + ∑' j : ℕ, u (j + K) :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ hu_nn _)
    _ = ∑' k : ℕ, u k := Summable.sum_add_tsum_nat_add K hu

private lemma igahdAnchor_bounded_and_mul_grad_bounded {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {xStar : H} (hx : xStar ∈ argminSet f) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    (∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ k : ℕ, ‖igahdAnchor f xStar α s β x₀ x₁ k‖ ≤ Mv) ∧
      (∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ k : ℕ, (k : ℝ) * ‖gradient f (igahdX f α s β x₀ x₁ k)‖ ≤ Mg) := by
  have hmain := igahd_refined_convergence hf_conv hf_diff hL hf_lip hx hα hs_pos hs_le hβ_pos
    hcond x₀ x₁
  obtain ⟨k₀, -, hanti⟩ := hmain.1
  let E := igahdEnergy f xStar α s β x₀ x₁
  let Emax : ℝ := ∑ j ∈ Finset.range (k₀ + 1), E j
  have hE_nonneg : ∀ k : ℕ, 0 ≤ E k := fun k ↦ igahdEnergy_nonneg hx hs_pos x₀ x₁ k
  have hE_bound : ∀ k : ℕ, E k ≤ Emax := by
    intro k
    by_cases hk : k ≤ k₀
    · exact Finset.single_le_sum (fun j _ ↦ hE_nonneg j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · have hk₀_le : k₀ ≤ k := le_of_not_ge hk
      have h1 : E k ≤ E k₀ := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk₀_le) hk₀_le
      have h2 : E k₀ ≤ Emax := Finset.single_le_sum (fun j _ ↦ hE_nonneg j)
        (Finset.mem_range.mpr (Nat.lt_succ_self k₀))
      exact h1.trans h2
  let Mv : ℝ := √(2 * s * Emax)
  have hv_bound : ∀ k : ℕ, ‖igahdAnchor f xStar α s β x₀ x₁ k‖ ≤ Mv := by
    intro k
    have hEk := hE_bound k
    have hpot : 0 ≤ igahdTau α k ^ 2 * (f (igahdX f α s β x₀ x₁ k) - minVal f) :=
      mul_nonneg (sq_nonneg _) (sub_minVal_nonneg ⟨xStar, hx⟩ _)
    have hkin : 1 / (2 * s) * ‖igahdAnchor f xStar α s β x₀ x₁ k‖ ^ 2 ≤ Emax := by
      have hEd := hEk
      dsimp only [E] at hEd
      rw [igahdEnergy_def] at hEd
      linarith only [hEd, hpot]
    have hsq : ‖igahdAnchor f xStar α s β x₀ x₁ k‖ ^ 2 ≤ 2 * s * Emax := by
      have hmul := mul_le_mul_of_nonneg_left hkin (by positivity : 0 ≤ 2 * s)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * s ≠ 0), one_mul] at hmul
    rw [← Real.sqrt_sq (norm_nonneg (igahdAnchor f xStar α s β x₀ x₁ k))]
    exact Real.sqrt_le_sqrt hsq
  have hsumX := hmain.2.2.1.1
  let Sg : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 *
    ‖gradient f (igahdX f α s β x₀ x₁ (j + 1))‖ ^ 2
  have hg_bound : ∀ k : ℕ, (k : ℝ) * ‖gradient f (igahdX f α s β x₀ x₁ k)‖ ≤ √Sg := by
    intro k
    cases k with
    | zero => simp [Real.sqrt_nonneg]
    | succ m =>
      have hle : (((m + 1 : ℕ) : ℝ) *
          ‖gradient f (igahdX f α s β x₀ x₁ (m + 1))‖) ^ 2 ≤ Sg := by
        dsimp only [Sg]
        rw [mul_pow]
        exact hsumX.le_tsum m (fun _ _ ↦ by positivity)
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ) *
        ‖gradient f (igahdX f α s β x₀ x₁ (m + 1))‖)]
      exact Real.sqrt_le_sqrt hle
  exact ⟨⟨Mv, Real.sqrt_nonneg _, hv_bound⟩, ⟨√Sg, Real.sqrt_nonneg _, hg_bound⟩⟩

private lemma igahdX_sub_bound_of_mem_argminSet {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {xStar : H} (hx : xStar ∈ argminSet f) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ, ‖igahdX f α s β x₀ x₁ k - xStar‖ ≤ R := by
  obtain ⟨⟨Mv, _, hv_bound⟩, ⟨Mg, _, hg_bound⟩⟩ :=
    igahdAnchor_bounded_and_mul_grad_bounded hf_conv hf_diff hL hf_lip hx hα hs_pos hs_le
      hβ_pos hcond x₀ x₁
  let x := igahdX f α s β x₀ x₁
  let g := fun k : ℕ ↦ gradient f (x k)
  let p := fun k : ℕ ↦ x k - xStar
  let v := igahdAnchor f xStar α s β x₀ x₁
  have hα1 : 0 < α - 1 := by linarith only [hα]
  have hrel : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) - 1) • p k - ((k : ℝ) - α) • p (k - 1) =
        (α - 1) • v k - (((k : ℝ) - 1) * β * √s) • g (k - 1) := by
    intro k _
    have hv_eq : v k = p (k - 1) + (((k : ℝ) - 1) / (α - 1)) •
        (p k - p (k - 1) + (β * √s) • g (k - 1)) := by
      dsimp only [v, p, x, g]
      rw [igahdAnchor_def, igahdTau_def, sub_sub_sub_cancel_right]
    rw [hv_eq, smul_add, smul_smul, mul_div_cancel₀ _ hα1.ne', smul_add, smul_sub, smul_smul]
    module
  let Mw : ℝ := (α - 1) * Mv + β * √s * Mg
  have hw_bound : ∀ k : ℕ, 1 ≤ k →
      ‖(α - 1) • v k - (((k : ℝ) - 1) * β * √s) • g (k - 1)‖ ≤ Mw := by
    intro k hk
    have hnorm1 : ‖(α - 1) • v k‖ ≤ (α - 1) * Mv := by
      rw [norm_smul, Real.norm_of_nonneg hα1.le]
      exact mul_le_mul_of_nonneg_left (hv_bound k) hα1.le
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_pred hk
    have hnorm2 : ‖(((k : ℝ) - 1) * β * √s) • g (k - 1)‖ ≤ β * √s * Mg := by
      rw [← hk_cast, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (((k - 1 : ℕ) : ℝ) * β * √s) * ‖g (k - 1)‖
          = β * √s * (((k - 1 : ℕ) : ℝ) * ‖g (k - 1)‖) := by ring
        _ ≤ β * √s * Mg := mul_le_mul_of_nonneg_left (hg_bound (k - 1)) (by positivity)
    exact (norm_sub_le _ _).trans (add_le_add hnorm1 hnorm2)
  let K₁ : ℕ := Nat.ceil α + 1
  have hK₁_gt_α : α < (K₁ : ℝ) := by
    dsimp [K₁]; push_cast; linarith only [Nat.le_ceil α]
  let R₀ : ℝ := max ‖p (K₁ - 1)‖ (Mw / (α - 1))
  have hR₀_nn : 0 ≤ R₀ := le_max_of_le_left (norm_nonneg _)
  have htail_bound : ∀ k ≥ K₁ - 1, ‖p k‖ ≤ R₀ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ m hm ih =>
      have hm1 : K₁ ≤ m + 1 := by omega
      have hk1 : 1 ≤ m + 1 := by omega
      have hk_gt_α : α < ((m + 1 : ℕ) : ℝ) := hK₁_gt_α.trans_le (Nat.cast_le.mpr hm1)
      have hk_sub_1_pos : 0 < ((m + 1 : ℕ) : ℝ) - 1 := by linarith only [hα, hk_gt_α]
      have hk_sub_α_pos : 0 < ((m + 1 : ℕ) : ℝ) - α := sub_pos.mpr hk_gt_α
      have hvec := hrel (m + 1) hk1
      rw [Nat.add_sub_cancel] at hvec
      have hw : ‖(α - 1) • v (m + 1) -
          ((((m + 1 : ℕ) : ℝ) - 1) * β * √s) • g m‖ ≤ Mw := by
        simpa only [Nat.add_sub_cancel] using hw_bound (m + 1) hk1
      have hnorm_lhs : (((m + 1 : ℕ) : ℝ) - 1) * ‖p (m + 1)‖ ≤
          ‖((m + 1 : ℕ) : ℝ) - α‖ * ‖p m‖ + Mw := by
        have hstep : (((m + 1 : ℕ) : ℝ) - 1) • p (m + 1) =
            (((m + 1 : ℕ) : ℝ) - α) • p m +
              ((α - 1) • v (m + 1) - ((((m + 1 : ℕ) : ℝ) - 1) * β * √s) • g m) := by
          rw [← hvec]; abel
        have hn := congrArg norm hstep
        rw [norm_smul, Real.norm_of_nonneg hk_sub_1_pos.le] at hn
        rw [hn]
        calc ‖((((m + 1 : ℕ) : ℝ) - α) • p m) +
              ((α - 1) • v (m + 1) - ((((m + 1 : ℕ) : ℝ) - 1) * β * √s) • g m)‖
            ≤ ‖(((m + 1 : ℕ) : ℝ) - α) • p m‖ +
                ‖(α - 1) • v (m + 1) - ((((m + 1 : ℕ) : ℝ) - 1) * β * √s) • g m‖ :=
              norm_add_le _ _
          _ ≤ ‖((m + 1 : ℕ) : ℝ) - α‖ * ‖p m‖ + Mw := by
              rw [norm_smul]
              exact add_le_add le_rfl hw
      rw [Real.norm_of_nonneg hk_sub_α_pos.le] at hnorm_lhs
      have hMw_le : Mw ≤ (α - 1) * R₀ :=
        ((div_le_iff₀ hα1).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
      have hmul_le : (((m + 1 : ℕ) : ℝ) - 1) * ‖p (m + 1)‖ ≤
          (((m + 1 : ℕ) : ℝ) - 1) * R₀ := by
        calc (((m + 1 : ℕ) : ℝ) - 1) * ‖p (m + 1)‖
            ≤ (((m + 1 : ℕ) : ℝ) - α) * ‖p m‖ + Mw := hnorm_lhs
          _ ≤ (((m + 1 : ℕ) : ℝ) - α) * R₀ + (α - 1) * R₀ :=
              add_le_add (mul_le_mul_of_nonneg_left ih hk_sub_α_pos.le) hMw_le
          _ = (((m + 1 : ℕ) : ℝ) - 1) * R₀ := by ring
      exact le_of_mul_le_mul_left hmul_le hk_sub_1_pos
  let R : ℝ := max R₀ (∑ j ∈ Finset.range K₁, ‖p j‖)
  refine ⟨R, le_max_of_le_left hR₀_nn, fun k ↦ ?_⟩
  by_cases hk : k < K₁
  · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (p j))
      (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
  · exact (htail_bound k (by omega)).trans (le_max_left _ _)

/-- Uniform boundedness of the IGAHD trajectory `(igahdX f α s β x₀ x₁)` for $\alpha \ge 3$ under
the refined parameter condition $0 < \beta L\sqrt{s} < 1 + \sqrt{1 + sL(1 - sL)}$. -/
theorem igahdX_isBounded_range {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    Bornology.IsBounded (Set.range (igahdX f α s β x₀ x₁)) := by
  obtain ⟨xStar, hx⟩ := hmin
  obtain ⟨R, _, hR⟩ := igahdX_sub_bound_of_mem_argminSet hf_conv hf_diff hL hf_lip hx hα hs_pos
    hs_le hβ_pos hcond x₀ x₁
  rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
  refine ⟨‖xStar‖ + R, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖igahdX f α s β x₀ x₁ k‖
      = ‖(igahdX f α s β x₀ x₁ k - xStar) + xStar‖ := by rw [sub_add_cancel]
    _ ≤ ‖igahdX f α s β x₀ x₁ k - xStar‖ + ‖xStar‖ := norm_add_le _ _
    _ ≤ ‖xStar‖ + R := by linarith only [hR k]

/-- Velocity decay $\lVert x_{k+1} - x_k \rVert = O(k^{-1})$ for IGAHD when $\alpha \ge 3$ under
the refined parameter condition. -/
theorem igahdX_succ_sub_isBigO {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    (fun k : ℕ ↦ ‖igahdX f α s β x₀ x₁ (k + 1) - igahdX f α s β x₀ x₁ k‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  obtain ⟨xStar, hx⟩ := hmin
  obtain ⟨⟨Mv, _, hv_bound⟩, ⟨Mg, _, hg_bound⟩⟩ :=
    igahdAnchor_bounded_and_mul_grad_bounded hf_conv hf_diff hL hf_lip hx hα hs_pos hs_le
      hβ_pos hcond x₀ x₁
  obtain ⟨R, _, hR⟩ := igahdX_sub_bound_of_mem_argminSet hf_conv hf_diff hL hf_lip hx hα hs_pos
    hs_le hβ_pos hcond x₀ x₁
  let x := igahdX f α s β x₀ x₁
  let g := fun k : ℕ ↦ gradient f (x k)
  let v := igahdAnchor f xStar α s β x₀ x₁
  have hα1 : 0 < α - 1 := by linarith only [hα]
  let C : ℝ := (α - 1) * (Mv + R) + β * √s * Mg
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hvec : (k : ℝ) • (x (k + 1) - x k) =
      (α - 1) • (v (k + 1) - (x k - xStar)) - ((k : ℝ) * β * √s) • g k := by
    have hv_eq : v (k + 1) = x k - xStar + ((k : ℝ) / (α - 1)) •
        (x (k + 1) - x k + (β * √s) • g k) := by
      dsimp only [v, x, g]
      rw [igahdAnchor_def, igahdTau_succ, Nat.add_sub_cancel]
    rw [hv_eq, add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hα1.ne', smul_add, smul_smul]
    module
  have hnorm_k : (k : ℝ) * ‖x (k + 1) - x k‖ ≤ C := by
    have hn := congrArg norm hvec
    rw [norm_smul, Real.norm_of_nonneg hk_pos.le] at hn
    rw [hn]
    have h1 : ‖(α - 1) • (v (k + 1) - (x k - xStar))‖ ≤ (α - 1) * (Mv + R) := by
      rw [norm_smul, Real.norm_of_nonneg hα1.le]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hv_bound (k + 1)) (hR k))) hα1.le
    have h2 : ‖((k : ℝ) * β * √s) • g k‖ ≤ β * √s * Mg := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((k : ℝ) * β * √s) * ‖g k‖ = β * √s * ((k : ℝ) * ‖g k‖) := by ring
        _ ≤ β * √s * Mg := mul_le_mul_of_nonneg_left (hg_bound k) (by positivity)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
  exact (le_mul_inv_iff₀ hk_pos).mpr (by simpa only [mul_comm (k : ℝ)] using hnorm_k)

private noncomputable def igahdStepDiff (f : H → ℝ) (α s β : ℝ) (x₀ x₁ : H) (m : ℕ) : H :=
  igahdX f α s β x₀ x₁ m - igahdX f α s β x₀ x₁ (m - 1)

private noncomputable def igahdVelZ (f : H → ℝ) (α s β : ℝ) (x₀ x₁ : H) (m : ℕ) : H :=
  ((m : ℝ) - 1) • (igahdStepDiff f α s β x₀ x₁ m +
    (β * √s) • gradient f (igahdX f α s β x₀ x₁ (m - 1)))

private noncomputable def igahdVelPhi (f : H → ℝ) (α s β : ℝ) (x₀ x₁ : H) (m : ℕ) : ℝ :=
  ‖igahdVelZ f α s β x₀ x₁ m‖ ^ 2 + 2 * s * (m : ℝ) ^ 2 * (f (igahdX f α s β x₀ x₁ m) - minVal f)

private noncomputable def igahdVelRem (f : H → ℝ) (α s β : ℝ) (x₀ x₁ : H) (m : ℕ) : ℝ :=
  4 * s * ((m + 1 : ℕ) : ℝ) * (f (igahdX f α s β x₀ x₁ (m + 1)) - minVal f) +
    (s ^ 2 + s * β * √s) * ((m : ℝ) ^ 2 * ‖gradient f (igahdY f α s β x₀ x₁ m)‖ ^ 2) +
    (s * β * √s) * ((m : ℝ) ^ 2 * ‖gradient f (igahdX f α s β x₀ x₁ m)‖ ^ 2) +
    2 * (α - 1) * β ^ 2 * s *
      (((m - 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdX f α s β x₀ x₁ (m - 1))‖ ^ 2)

private lemma igahdY_sub_igahdX {f : H → ℝ} {α s β : ℝ} (x₀ x₁ : H) (k : ℕ) :
    igahdY f α s β x₀ x₁ k - igahdX f α s β x₀ x₁ k =
      (1 - α / (k : ℝ)) • igahdStepDiff f α s β x₀ x₁ k -
        (β * √s) • gradient f (igahdX f α s β x₀ x₁ k) +
        ((1 - 1 / (k : ℝ)) * β * √s) • gradient f (igahdX f α s β x₀ x₁ (k - 1)) := by
  rw [igahdStepDiff, igahdY_eq, igahdInertialCoeff_def,
    show (β * √s / (k : ℝ)) = (1 / (k : ℝ)) * (β * √s) by ring]
  module

private lemma igahd_velocity_identity {f : H → ℝ} {α s β : ℝ} (x₀ x₁ : H) {k : ℕ} (hk : 1 ≤ k) :
    (igahdVelZ f α s β x₀ x₁ (k + 1) - igahdVelZ f α s β x₀ x₁ k =
        -(s * (k : ℝ)) • gradient f (igahdY f α s β x₀ x₁ k) -
          (α - 1) • igahdStepDiff f α s β x₀ x₁ k) ∧
      (igahdVelZ f α s β x₀ x₁ k =
        (k : ℝ) • (igahdY f α s β x₀ x₁ k - igahdX f α s β x₀ x₁ k) +
          (α - 1) • igahdStepDiff f α s β x₀ x₁ k +
          ((k : ℝ) * β * √s) • gradient f (igahdX f α s β x₀ x₁ k)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  have hy_sub := igahdY_sub_igahdX (f := f) (α := α) (s := s) (β := β) x₀ x₁ k
  have hzk1 : igahdVelZ f α s β x₀ x₁ (k + 1) =
      (k : ℝ) • (igahdY f α s β x₀ x₁ k - igahdX f α s β x₀ x₁ k -
        s • gradient f (igahdY f α s β x₀ x₁ k) +
        (β * √s) • gradient f (igahdX f α s β x₀ x₁ k)) := by
    rw [igahdVelZ, igahdStepDiff, Nat.add_sub_cancel, Nat.cast_add_one, add_sub_cancel_right,
      igahdX_succ_of_one_le hk]
    module
  have hk_hy : (k : ℝ) • (igahdY f α s β x₀ x₁ k - igahdX f α s β x₀ x₁ k) =
      ((k : ℝ) - α) • igahdStepDiff f α s β x₀ x₁ k -
        ((k : ℝ) * β * √s) • gradient f (igahdX f α s β x₀ x₁ k) +
        (((k : ℝ) - 1) * β * √s) • gradient f (igahdX f α s β x₀ x₁ (k - 1)) := by
    rw [hy_sub, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
    have hc1 : (k : ℝ) * (1 - α / (k : ℝ)) = (k : ℝ) - α := by field_simp [hk_ne]
    have hc2 : (k : ℝ) * (β * √s) = (k : ℝ) * β * √s := (mul_assoc _ _ _).symm
    have hc3 : (k : ℝ) * ((1 - 1 / (k : ℝ)) * β * √s) = ((k : ℝ) - 1) * β * √s := by
      field_simp [hk_ne]
    rw [hc1, hc2, hc3]
  have hzk_eq : igahdVelZ f α s β x₀ x₁ k =
      ((k : ℝ) - 1) • igahdStepDiff f α s β x₀ x₁ k +
        (((k : ℝ) - 1) * β * √s) • gradient f (igahdX f α s β x₀ x₁ (k - 1)) := by
    rw [igahdVelZ, smul_add, smul_smul, mul_assoc]
  constructor
  · rw [hzk1, smul_add, smul_sub, hk_hy, smul_smul, hzk_eq]
    module
  · rw [hk_hy, hzk_eq]
    module

private lemma igahd_velocity_lyapunov_step {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 < α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β) (x₀ x₁ : H) {k : ℕ}
    (hk : 2 * Nat.ceil α + 4 ≤ k) :
    (α - 1) * (k : ℝ) * ‖igahdStepDiff f α s β x₀ x₁ k‖ ^ 2 ≤
      igahdVelPhi f α s β x₀ x₁ k - igahdVelPhi f α s β x₀ x₁ (k + 1) +
        igahdVelRem f α s β x₀ x₁ k := by
  let x := igahdX f α s β x₀ x₁
  let y := igahdY f α s β x₀ x₁
  let g := fun m : ℕ ↦ gradient f (x m)
  let Y := fun m : ℕ ↦ gradient f (y m)
  let Δ := igahdStepDiff f α s β x₀ x₁
  let z := igahdVelZ f α s β x₀ x₁
  let Φ := igahdVelPhi f α s β x₀ x₁
  let r := igahdVelRem f α s β x₀ x₁
  have hα1 : 0 < α - 1 := by linarith only [hα]
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hk_ge_2a2 : 2 * α + 2 ≤ (k : ℝ) := by
    have hk' : (2 * Nat.ceil α + 4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith only [hk', Nat.le_ceil α]
  obtain ⟨hz_diff, hz_alt⟩ := igahd_velocity_identity (f := f) (α := α) (s := s) (β := β)
    x₀ x₁ hk1
  change z (k + 1) - z k = -(s * (k : ℝ)) • Y k - (α - 1) • Δ k at hz_diff
  change z k = (k : ℝ) • (y k - x k) + (α - 1) • Δ k + ((k : ℝ) * β * √s) • g k at hz_alt
  have hnorm_diff : ‖z (k + 1)‖ ^ 2 - ‖z k‖ ^ 2 =
      2 * ⟪z (k + 1) - z k, z k⟫ + ‖z (k + 1) - z k‖ ^ 2 := by
    have hsub := norm_add_sq_real (z k) (z (k + 1) - z k)
    rw [add_sub_cancel, real_inner_comm (z (k + 1) - z k) (z k)] at hsub
    linarith only [hsub]
  have hzk_orig : z k = ((k : ℝ) - 1) • Δ k + (((k : ℝ) - 1) * β * √s) • g (k - 1) := by
    dsimp only [z, igahdVelZ, Δ, g, x]; rw [smul_add, smul_smul, mul_assoc]
  have hterm1 : 2 * ⟪-(s * (k : ℝ)) • Y k, z k⟫ =
      2 * s * (k : ℝ) ^ 2 * ⟪Y k, x k - y k⟫ -
        2 * s * (k : ℝ) * (α - 1) * ⟪Y k, Δ k⟫ -
        2 * s * (k : ℝ) ^ 2 * (β * √s) * ⟪Y k, g k⟫ := by
    rw [hz_alt, inner_smul_left, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_smul_right]
    have hxy_sub : x k - y k = -(y k - x k) := (neg_sub _ _).symm
    rw [hxy_sub, inner_neg_right]
    simp only [RCLike.conj_to_real]
    ring
  have hterm2 : 2 * ⟪-(α - 1) • Δ k, z k⟫ =
      -2 * (α - 1) * ((k : ℝ) - 1) * ‖Δ k‖ ^ 2 -
        2 * (α - 1) * ((k : ℝ) - 1) * (β * √s) * ⟪Δ k, g (k - 1)⟫ := by
    rw [hzk_orig, inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    ring
  have hterm3 : ‖z (k + 1) - z k‖ ^ 2 =
      s ^ 2 * (k : ℝ) ^ 2 * ‖Y k‖ ^ 2 + 2 * s * (k : ℝ) * (α - 1) * ⟪Y k, Δ k⟫ +
        (α - 1) ^ 2 * ‖Δ k‖ ^ 2 := by
    rw [hz_diff, sub_eq_add_neg, neg_smul, norm_add_sq_real, norm_neg, norm_neg, norm_smul,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s * (k : ℝ)),
      Real.norm_of_nonneg hα1.le, inner_neg_left, inner_neg_right, neg_neg,
      inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  have hcross : 2 * ⟪z (k + 1) - z k, z k⟫ =
      2 * ⟪-(s * (k : ℝ)) • Y k, z k⟫ + 2 * ⟪-(α - 1) • Δ k, z k⟫ := by
    rw [hz_diff, sub_eq_add_neg, ← neg_smul, inner_add_left]
    ring
  have hzn_exp : ‖z (k + 1)‖ ^ 2 - ‖z k‖ ^ 2 =
      2 * s * (k : ℝ) ^ 2 * ⟪Y k, x k - y k⟫ -
        (α - 1) * (2 * (k : ℝ) - α - 1) * ‖Δ k‖ ^ 2 +
        s ^ 2 * (k : ℝ) ^ 2 * ‖Y k‖ ^ 2 -
        2 * s * (k : ℝ) ^ 2 * (β * √s) * ⟪Y k, g k⟫ -
        2 * (α - 1) * ((k : ℝ) - 1) * (β * √s) * ⟪Δ k, g (k - 1)⟫ := by
    rw [hnorm_diff, hcross, hterm1, hterm2, hterm3]
    ring
  have hstep_f : f (x (k + 1)) ≤ f (x k) + ⟪Y k, y k - x k⟫ -
      igahdCoeffA s (igahdQ s L) * ‖Y k‖ ^ 2 - igahdCoeffB L * ‖g k - Y k‖ ^ 2 := by
    have href := gradient_step_refined_le (s := s) hf_conv hf_diff hL hf_lip (x k) (y k)
    rwa [← igahdX_succ_of_one_le hk1] at href
  have ha_nn : 0 ≤ igahdCoeffA s (igahdQ s L) :=
    (by positivity : 0 ≤ s / 2).trans (half_le_igahdCoeffA hL hs_pos hs_le)
  have hb_nn : 0 ≤ igahdCoeffB L := by rw [igahdCoeffB_def]; positivity
  have hinner_xy : ⟪Y k, x k - y k⟫ ≤ (f (x k) - minVal f) - (f (x (k + 1)) - minVal f) := by
    have hsub : ⟪Y k, x k - y k⟫ = -⟪Y k, y k - x k⟫ := by rw [← inner_neg_right, neg_sub]
    linarith only [hstep_f, hsub, mul_nonneg ha_nn (sq_nonneg ‖Y k‖),
      mul_nonneg hb_nn (sq_nonneg ‖g k - Y k‖)]
  have h2sk_bound : 2 * s * (k : ℝ) ^ 2 * ⟪Y k, x k - y k⟫ ≤
      2 * s * (k : ℝ) ^ 2 * (f (x k) - minVal f) -
        2 * s * ((k : ℝ) + 1) ^ 2 * (f (x (k + 1)) - minVal f) +
        4 * s * ((k + 1 : ℕ) : ℝ) * (f (x (k + 1)) - minVal f) := by
    have hmul := mul_le_mul_of_nonneg_left hinner_xy (by positivity : 0 ≤ 2 * s * (k : ℝ) ^ 2)
    have hf_nn : 0 ≤ f (x (k + 1)) - minVal f := sub_minVal_nonneg hmin _
    have hid_sq : 2 * s * (k : ℝ) ^ 2 * ((f (x k) - minVal f) - (f (x (k + 1)) - minVal f)) =
        2 * s * (k : ℝ) ^ 2 * (f (x k) - minVal f) -
          2 * s * ((k : ℝ) + 1) ^ 2 * (f (x (k + 1)) - minVal f) +
          2 * s * (2 * (k : ℝ) + 1) * (f (x (k + 1)) - minVal f) := by ring
    have hquad_le : 2 * s * (2 * (k : ℝ) + 1) * (f (x (k + 1)) - minVal f) ≤
        4 * s * ((k + 1 : ℕ) : ℝ) * (f (x (k + 1)) - minVal f) := by
      refine mul_le_mul_of_nonneg_right ?_ hf_nn
      push_cast; linarith only [hs_pos]
    linarith only [hmul, hid_sq, hquad_le]
  have ham_yg : -(2 * ⟪Y k, g k⟫) ≤ ‖Y k‖ ^ 2 + ‖g k‖ ^ 2 := by
    have h0 : 0 ≤ ‖Y k + g k‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at h0
    linarith only [h0]
  have hYg_bound : -(2 * s * (k : ℝ) ^ 2 * (β * √s) * ⟪Y k, g k⟫) ≤
      (s * β * √s) * ((k : ℝ) ^ 2 * ‖Y k‖ ^ 2) + (s * β * √s) * ((k : ℝ) ^ 2 * ‖g k‖ ^ 2) := by
    calc -(2 * s * (k : ℝ) ^ 2 * (β * √s) * ⟪Y k, g k⟫)
        = (s * (k : ℝ) ^ 2 * (β * √s)) * (-(2 * ⟪Y k, g k⟫)) := by ring
      _ ≤ (s * (k : ℝ) ^ 2 * (β * √s)) * (‖Y k‖ ^ 2 + ‖g k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ham_yg (by positivity)
      _ = (s * β * √s) * ((k : ℝ) ^ 2 * ‖Y k‖ ^ 2) +
            (s * β * √s) * ((k : ℝ) ^ 2 * ‖g k‖ ^ 2) := by ring
  have ham_dg : -(2 * (β * √s) * ⟪Δ k, g (k - 1)⟫) ≤
      1 / 2 * ‖Δ k‖ ^ 2 + 2 * β ^ 2 * s * ‖g (k - 1)‖ ^ 2 := by
    have h0 : 0 ≤ ‖Δ k + (2 * β * √s) • g (k - 1)‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), inner_smul_right] at h0
    have hsq : (2 * β * √s) ^ 2 = 4 * β ^ 2 * s := by
      calc (2 * β * √s) ^ 2 = 4 * β ^ 2 * (√s * √s) := by ring
        _ = 4 * β ^ 2 * s := by rw [Real.mul_self_sqrt hs_pos.le]
    rw [mul_pow, hsq] at h0
    have h0_eq : 2 * ((2 * β * √s) * ⟪Δ k, g (k - 1)⟫) =
        4 * (β * √s) * ⟪Δ k, g (k - 1)⟫ := by ring
    linarith only [h0, h0_eq]
  have hk_sub_1_nn : 0 ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith only [this]
  have hdg_bound : -(2 * (α - 1) * ((k : ℝ) - 1) * (β * √s) * ⟪Δ k, g (k - 1)⟫) ≤
      1 / 2 * (α - 1) * ((k : ℝ) - 1) * ‖Δ k‖ ^ 2 +
        2 * (α - 1) * ((k : ℝ) - 1) * β ^ 2 * s * ‖g (k - 1)‖ ^ 2 := by
    calc -(2 * (α - 1) * ((k : ℝ) - 1) * (β * √s) * ⟪Δ k, g (k - 1)⟫)
        = ((α - 1) * ((k : ℝ) - 1)) * (-(2 * (β * √s) * ⟪Δ k, g (k - 1)⟫)) := by ring
      _ ≤ ((α - 1) * ((k : ℝ) - 1)) *
            (1 / 2 * ‖Δ k‖ ^ 2 + 2 * β ^ 2 * s * ‖g (k - 1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ham_dg (mul_nonneg hα1.le hk_sub_1_nn)
      _ = 1 / 2 * (α - 1) * ((k : ℝ) - 1) * ‖Δ k‖ ^ 2 +
            2 * (α - 1) * ((k : ℝ) - 1) * β ^ 2 * s * ‖g (k - 1)‖ ^ 2 := by ring
  have hk_cast_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_pred hk1
  have hkm1_le_sq : (k : ℝ) - 1 ≤ ((k - 1 : ℕ) : ℝ) ^ 2 := by
    rw [← hk_cast_sub]
    exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ k - 1)) two_ne_zero
  have hg_km1_le : 2 * (α - 1) * ((k : ℝ) - 1) * β ^ 2 * s * ‖g (k - 1)‖ ^ 2 ≤
      2 * (α - 1) * β ^ 2 * s * (((k - 1 : ℕ) : ℝ) ^ 2 * ‖g (k - 1)‖ ^ 2) := by
    calc 2 * (α - 1) * ((k : ℝ) - 1) * β ^ 2 * s * ‖g (k - 1)‖ ^ 2
        = ((k : ℝ) - 1) * (2 * (α - 1) * β ^ 2 * s * ‖g (k - 1)‖ ^ 2) := by ring
      _ ≤ ((k - 1 : ℕ) : ℝ) ^ 2 * (2 * (α - 1) * β ^ 2 * s * ‖g (k - 1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hkm1_le_sq (by positivity)
      _ = 2 * (α - 1) * β ^ 2 * s * (((k - 1 : ℕ) : ℝ) ^ 2 * ‖g (k - 1)‖ ^ 2) := by ring
  have hΦ_diff : Φ (k + 1) - Φ k =
      (‖z (k + 1)‖ ^ 2 - ‖z k‖ ^ 2) +
        2 * s * ((k : ℝ) + 1) ^ 2 * (f (x (k + 1)) - minVal f) -
        2 * s * (k : ℝ) ^ 2 * (f (x k) - minVal f) := by
    dsimp only [Φ, igahdVelPhi, z, x]; push_cast; ring
  have hk_sub_gap : 0 ≤ (k : ℝ) - 2 * α - 1 := by linarith only [hk_ge_2a2]
  have hΔ_coeff : (α - 1) * (k : ℝ) ≤
      (α - 1) * (2 * (k : ℝ) - α - 1) - 1 / 2 * (α - 1) * ((k : ℝ) - 1) := by
    have hgap : 0 ≤ 1 / 2 * (α - 1) * ((k : ℝ) - 2 * α - 1) := by positivity
    linarith only [hgap]
  have hΔ_le : (α - 1) * (k : ℝ) * ‖Δ k‖ ^ 2 ≤
      (α - 1) * (2 * (k : ℝ) - α - 1) * ‖Δ k‖ ^ 2 -
        1 / 2 * (α - 1) * ((k : ℝ) - 1) * ‖Δ k‖ ^ 2 := by
    calc (α - 1) * (k : ℝ) * ‖Δ k‖ ^ 2
        ≤ ((α - 1) * (2 * (k : ℝ) - α - 1) - 1 / 2 * (α - 1) * ((k : ℝ) - 1)) * ‖Δ k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hΔ_coeff (sq_nonneg _)
      _ = (α - 1) * (2 * (k : ℝ) - α - 1) * ‖Δ k‖ ^ 2 -
            1 / 2 * (α - 1) * ((k : ℝ) - 1) * ‖Δ k‖ ^ 2 := by ring
  have hr_eq : r k = 4 * s * ((k + 1 : ℕ) : ℝ) * (f (x (k + 1)) - minVal f) +
      s ^ 2 * (k : ℝ) ^ 2 * ‖Y k‖ ^ 2 + (s * β * √s) * ((k : ℝ) ^ 2 * ‖Y k‖ ^ 2) +
      (s * β * √s) * ((k : ℝ) ^ 2 * ‖g k‖ ^ 2) +
      2 * (α - 1) * β ^ 2 * s * (((k - 1 : ℕ) : ℝ) ^ 2 * ‖g (k - 1)‖ ^ 2) := by
    dsimp only [r, igahdVelRem, x, y, g, Y]; ring
  change (α - 1) * (k : ℝ) * ‖Δ k‖ ^ 2 ≤ Φ k - Φ (k + 1) + r k
  linarith only [hΦ_diff, hzn_exp, h2sk_bound, hYg_bound, hdg_bound, hg_km1_le, hΔ_le, hr_eq]

private lemma igahd_velocity_lyapunov_rem_summable {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 < α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    Summable (igahdVelRem f α s β x₀ x₁) := by
  obtain ⟨xStar, hx⟩ := hmin
  have hmain := igahd_refined_convergence hf_conv hf_diff hL hf_lip hx hα.le hs_pos hs_le
    hβ_pos hcond x₀ x₁
  have hsum_obj := summable_mul_sub_minVal hf_conv hf_diff hL hf_lip ⟨xStar, hx⟩ hα hs_pos
    hs_le hβ_pos hcond x₀ x₁
  have h1 : Summable (fun k : ℕ ↦
      4 * s * ((k + 1 : ℕ) : ℝ) * (f (igahdX f α s β x₀ x₁ (k + 1)) - minVal f)) :=
    (hsum_obj.mul_left (4 * s)).congr fun k ↦ by ring
  have hsY : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradient f (igahdY f α s β x₀ x₁ k)‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hmain.2.2.1.2
  have h2 := hsY.mul_left (s ^ 2 + s * β * √s)
  have hs_gx_full : Summable (fun k : ℕ ↦
      (k : ℝ) ^ 2 * ‖gradient f (igahdX f α s β x₀ x₁ k)‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hmain.2.2.1.1
  have h3 := hs_gx_full.mul_left (s * β * √s)
  have h4 : Summable (fun k : ℕ ↦ 2 * (α - 1) * β ^ 2 * s *
      (((k - 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdX f α s β x₀ x₁ (k - 1))‖ ^ 2)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_sub_cancel] using hs_gx_full.mul_left (2 * (α - 1) * β ^ 2 * s)
  exact (((h1.add h2).add h3).add h4).congr fun _ ↦ rfl

private lemma igahdVelPhi_nonneg {f : H → ℝ} (hmin : (argminSet f).Nonempty)
    (α : ℝ) {s : ℝ} (hs_pos : 0 < s) (β : ℝ) (x₀ x₁ : H) (m : ℕ) :
    0 ≤ igahdVelPhi f α s β x₀ x₁ m := by
  have : 0 ≤ f (igahdX f α s β x₀ x₁ m) - minVal f := sub_minVal_nonneg hmin _
  rw [igahdVelPhi]; positivity

private lemma igahdVelRem_nonneg {f : H → ℝ} (hmin : (argminSet f).Nonempty)
    {α s β : ℝ} (hα : 3 < α) (hs_pos : 0 < s) (hβ_pos : 0 < β) (x₀ x₁ : H) (m : ℕ) :
    0 ≤ igahdVelRem f α s β x₀ x₁ m := by
  have : 0 ≤ f (igahdX f α s β x₀ x₁ (m + 1)) - minVal f := sub_minVal_nonneg hmin _
  have : 0 ≤ α - 1 := by linarith only [hα]
  rw [igahdVelRem]; positivity

/-- Weighted squared-velocity summability $\sum_{k=0}^\infty (k + 1)\lVert x_{k+1} - x_k \rVert^2 <
\infty$ for IGAHD when $\alpha > 3$ under the refined parameter condition. -/
theorem summable_mul_norm_igahdX_sub_sq {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 < α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) * ‖igahdX f α s β x₀ x₁ (k + 1) - igahdX f α s β x₀ x₁ k‖ ^ 2) := by
  let Δ := igahdStepDiff f α s β x₀ x₁
  let Φ := igahdVelPhi f α s β x₀ x₁
  let r := igahdVelRem f α s β x₀ x₁
  let K₂ : ℕ := 2 * Nat.ceil α + 4
  have hα1 : 0 < α - 1 := by linarith only [hα]
  have hr_summable : Summable r :=
    igahd_velocity_lyapunov_rem_summable hf_conv hf_diff hL hf_lip hmin hα hs_pos hs_le
      hβ_pos hcond x₀ x₁
  have hΔ_tail_summable : Summable (fun j : ℕ ↦ ((K₂ + j : ℕ) : ℝ) * ‖Δ (K₂ + j)‖ ^ 2) := by
    refine summable_of_sum_range_le (fun j ↦ by positivity)
      (c := (Φ K₂ + ∑' k : ℕ, r k) / (α - 1)) fun N ↦ ?_
    have htel : ∑ j ∈ Finset.range N, (α - 1) * ((K₂ + j : ℕ) : ℝ) * ‖Δ (K₂ + j)‖ ^ 2 ≤
        Φ K₂ + ∑' k : ℕ, r k := by
      have hsub : ∀ j ∈ Finset.range N,
          (α - 1) * ((K₂ + j : ℕ) : ℝ) * ‖Δ (K₂ + j)‖ ^ 2 ≤
            (Φ (K₂ + j) - Φ (K₂ + j + 1)) + r (K₂ + j) := fun j _ ↦
        igahd_velocity_lyapunov_step hf_conv hf_diff hL hf_lip hmin hα hs_pos hs_le
          hβ_pos x₀ x₁ (Nat.le_add_right K₂ j)
      have hsum_le := Finset.sum_le_sum hsub
      rw [Finset.sum_add_distrib, sum_range_sub_telescope Φ K₂ N] at hsum_le
      have hr_le := sum_range_add_le_tsum
        (igahdVelRem_nonneg hmin hα hs_pos hβ_pos x₀ x₁) hr_summable K₂ N
      linarith only [hsum_le, hr_le, igahdVelPhi_nonneg hmin α hs_pos β x₀ x₁ (K₂ + N)]
    have hfactor : ∑ j ∈ Finset.range N, (α - 1) * ((K₂ + j : ℕ) : ℝ) * ‖Δ (K₂ + j)‖ ^ 2 =
        (α - 1) * ∑ j ∈ Finset.range N, ((K₂ + j : ℕ) : ℝ) * ‖Δ (K₂ + j)‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor] at htel
    exact (le_div_iff₀' hα1).mpr htel
  have hΔ_summable : Summable (fun k : ℕ ↦ (k : ℝ) * ‖Δ k‖ ^ 2) := by
    rw [← summable_nat_add_iff K₂]
    exact hΔ_tail_summable.congr fun j ↦ by rw [Nat.add_comm]
  have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖Δ (k + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr hΔ_summable
  refine hshift.congr fun k ↦ ?_
  dsimp only [Δ, igahdStepDiff]; rw [Nat.add_sub_cancel]

private lemma tendsto_of_summable_succ_sub_posPart {h : ℕ → ℝ} (hh : ∀ k : ℕ, 0 ≤ h k)
    (hs : Summable (fun k : ℕ ↦ max (h (k + 1) - h k) 0)) :
    ∃ l : ℝ, 0 ≤ l ∧ Tendsto h atTop (𝓝 l) := by
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, max (h (j + 1) - h j) 0
  let T : ℕ → ℝ := fun k ↦ h k - S k
  have hT_anti : Antitone T := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [T, S]
    rw [Finset.sum_range_succ]
    linarith only [le_max_left (h (k + 1) - h k) 0]
  have hT_bdd : BddBelow (Set.range T) := by
    refine ⟨-(∑' j : ℕ, max (h (j + 1) - h j) 0), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hS_le : S k ≤ ∑' j : ℕ, max (h (j + 1) - h j) 0 :=
      hs.sum_le_tsum (Finset.range k) fun _ _ ↦ le_max_right _ _
    dsimp only [T]
    linarith only [hS_le, hh k]
  have hT_lim : Tendsto T atTop (𝓝 (⨅ k : ℕ, T k)) := tendsto_atTop_ciInf hT_anti hT_bdd
  have hS_lim : Tendsto S atTop (𝓝 (∑' j : ℕ, max (h (j + 1) - h j) 0)) :=
    hs.hasSum.tendsto_sum_nat
  have hh_lim : Tendsto h atTop (𝓝 ((⨅ k : ℕ, T k) + ∑' j : ℕ, max (h (j + 1) - h j) 0)) :=
    (hT_lim.add hS_lim).congr fun k ↦ by dsimp only [T, S]; ring
  exact ⟨(⨅ k : ℕ, T k) + ∑' j : ℕ, max (h (j + 1) - h j) 0, ge_of_tendsto' hh_lim hh, hh_lim⟩

private lemma not_summable_one_div_succ :
    ¬ Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) := by
  intro hu
  let u : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)
  let P : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, u k
  have hP_lim : Tendsto P atTop (𝓝 (∑' k : ℕ, u k)) := hu.hasSum.tendsto_sum_nat
  have h2N : Tendsto (fun N : ℕ ↦ N + N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩
  have hdiff_lim : Tendsto (fun N : ℕ ↦ P (N + N) - P N) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_def] using (hP_lim.comp h2N).sub hP_lim
  have hhalf_le : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ≤ P (N + N) - P N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hadd : P (N + N) - P N = ∑ j ∈ Finset.range N, u (N + j) := by
      dsimp only [P]; rw [Finset.sum_range_add]; ring
    rw [hadd]
    have hterm : ∀ j ∈ Finset.range N, 1 / (2 * (N : ℝ)) ≤ u (N + j) := fun j hj ↦ by
      have hj_lt : j < N := Finset.mem_range.mp hj
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : N + j + 1 ≤ 2 * N))
    calc (1 / 2 : ℝ) = ∑ _j ∈ Finset.range N, (1 / (2 * (N : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne']
      _ ≤ ∑ j ∈ Finset.range N, u (N + j) := Finset.sum_le_sum hterm
  linarith only [ge_of_tendsto hdiff_lim hhalf_le]

private lemma igahd_velocity_lyapunov_tendsto_zero {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 < α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    Tendsto (igahdVelPhi f α s β x₀ x₁) atTop (𝓝 0) := by
  let x := igahdX f α s β x₀ x₁
  let g := fun m : ℕ ↦ gradient f (x m)
  let Φ := igahdVelPhi f α s β x₀ x₁
  let K₂ : ℕ := 2 * Nat.ceil α + 4
  have hα1_nn : 0 ≤ α - 1 := by linarith only [hα]
  have hΦ_nn := igahdVelPhi_nonneg hmin α hs_pos β x₀ x₁
  have hr_summable := igahd_velocity_lyapunov_rem_summable hf_conv hf_diff hL hf_lip hmin hα
    hs_pos hs_le hβ_pos hcond x₀ x₁
  have hΦ_posPart : Summable (fun k : ℕ ↦ max (Φ (k + 1) - Φ k) 0) := by
    rw [← summable_nat_add_iff K₂]
    refine Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _) (fun j ↦ ?_)
      ((summable_nat_add_iff K₂).mpr hr_summable)
    have hstep := igahd_velocity_lyapunov_step hf_conv hf_diff hL hf_lip hmin hα hs_pos hs_le
      hβ_pos x₀ x₁ (Nat.le_add_left K₂ j)
    have hΔ_nn : 0 ≤ (α - 1) * ((j + K₂ : ℕ) : ℝ) *
        ‖igahdStepDiff f α s β x₀ x₁ (j + K₂)‖ ^ 2 := by positivity
    exact max_le (by dsimp only [Φ]; linarith only [hstep, hΔ_nn])
      (igahdVelRem_nonneg hmin hα hs_pos hβ_pos x₀ x₁ (j + K₂))
  obtain ⟨LΦ, hLΦ_nn, hΦ_lim⟩ := tendsto_of_summable_succ_sub_posPart hΦ_nn hΦ_posPart
  have hsum_vel := summable_mul_norm_igahdX_sub_sq hf_conv hf_diff hL hf_lip hmin hα hs_pos
    hs_le hβ_pos hcond x₀ x₁
  have hs_gx_full : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖g k‖ ^ 2) :=
    (summable_nat_add_iff 1).mp (igahd_gradient_sq_summable hf_conv hf_diff hL hf_lip hmin
      hα.le hs_pos hs_le hβ_pos hcond x₀ x₁).1
  have hsum_obj := summable_mul_sub_minVal hf_conv hf_diff hL hf_lip hmin hα hs_pos hs_le
    hβ_pos hcond x₀ x₁
  have hdiv_sum : Summable (fun k : ℕ ↦ Φ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (hΦ_nn (k + 1)) (Nat.cast_nonneg _)) (fun k ↦ ?_)
      (((hsum_vel.mul_left 2).add (hs_gx_full.mul_left (2 * β ^ 2 * s))).add
        (hsum_obj.mul_left (2 * s)))
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hk1_pos]
    have hz_succ : igahdVelZ f α s β x₀ x₁ (k + 1) =
        (k : ℝ) • ((x (k + 1) - x k) + (β * √s) • g k) := by
      dsimp only [igahdVelZ, igahdStepDiff, x, g]
      rw [Nat.add_sub_cancel, Nat.cast_add_one, add_sub_cancel_right]
    have hpara : ‖(x (k + 1) - x k) + (β * √s) • g k‖ ^ 2 ≤
        2 * ‖x (k + 1) - x k‖ ^ 2 + 2 * β ^ 2 * s * ‖g k‖ ^ 2 := by
      have hadd := norm_add_sq_real (x (k + 1) - x k) ((β * √s) • g k)
      have hsub := norm_sub_sq_real (x (k + 1) - x k) ((β * √s) • g k)
      have hgn : ‖(β * √s) • g k‖ ^ 2 = β ^ 2 * s * ‖g k‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        calc (β * √s) ^ 2 * ‖g k‖ ^ 2 = β ^ 2 * (√s * √s) * ‖g k‖ ^ 2 := by ring
          _ = β ^ 2 * s * ‖g k‖ ^ 2 := by rw [Real.mul_self_sqrt hs_pos.le]
      linarith only [hadd, hsub, sq_nonneg ‖(x (k + 1) - x k) - (β * √s) • g k‖, hgn]
    have hz_sq : ‖igahdVelZ f α s β x₀ x₁ (k + 1)‖ ^ 2 ≤
        2 * (k : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 + 2 * β ^ 2 * s * (k : ℝ) ^ 2 * ‖g k‖ ^ 2 := by
      rw [hz_succ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), mul_pow]
      exact (mul_le_mul_of_nonneg_left hpara (sq_nonneg _)).trans_eq (by ring)
    have hk_sq_le : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr (Nat.le_succ k)) 2
    have h1 : 2 * (k : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 ≤
        2 * ((k + 1 : ℕ) : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
      calc 2 * (k : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2
          = (k : ℝ) ^ 2 * (2 * ‖x (k + 1) - x k‖ ^ 2) := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (2 * ‖x (k + 1) - x k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hk_sq_le (by positivity)
        _ = 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by ring
    have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h2 : 2 * β ^ 2 * s * ((k : ℝ) ^ 2 * ‖g k‖ ^ 2) ≤
        ((k + 1 : ℕ) : ℝ) * (2 * β ^ 2 * s * ((k : ℝ) ^ 2 * ‖g k‖ ^ 2)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1_ge
        (by positivity : 0 ≤ 2 * β ^ 2 * s * ((k : ℝ) ^ 2 * ‖g k‖ ^ 2))
    have h2_assoc : 2 * β ^ 2 * s * (k : ℝ) ^ 2 * ‖g k‖ ^ 2 =
        2 * β ^ 2 * s * ((k : ℝ) ^ 2 * ‖g k‖ ^ 2) := by ring
    have hrhs_eq : (2 * (((k + 1 : ℕ) : ℝ) * ‖x (k + 1) - x k‖ ^ 2) +
        2 * β ^ 2 * s * ((k : ℝ) ^ 2 * ‖g k‖ ^ 2) +
        2 * s * (((k + 1 : ℕ) : ℝ) * (f (x (k + 1)) - minVal f))) * ((k + 1 : ℕ) : ℝ) =
        2 * ((k + 1 : ℕ) : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 +
          ((k + 1 : ℕ) : ℝ) * (2 * β ^ 2 * s * ((k : ℝ) ^ 2 * ‖g k‖ ^ 2)) +
          2 * s * ((k + 1 : ℕ) : ℝ) ^ 2 * (f (x (k + 1)) - minVal f) := by ring
    dsimp only [Φ, igahdVelPhi, x]
    linarith only [hz_sq, h1, h2, h2_assoc, hrhs_eq]
  have hLΦ_zero : LΦ = 0 := by
    by_contra hne
    have hpos : 0 < LΦ := lt_of_le_of_ne hLΦ_nn (Ne.symm hne)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      ((tendsto_order.mp (hΦ_lim.comp (tendsto_add_atTop_nat 1))).1 (LΦ / 2) (half_lt_self hpos))
    have hharm_tail : Summable (fun j : ℕ ↦ 1 / ((j + K₀ + 1 : ℕ) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
        (((summable_nat_add_iff K₀).mpr hdiv_sum).mul_left (2 / LΦ))
      have hlt := hK₀ (j + K₀) (Nat.le_add_left K₀ j)
      have hj_pos : (0 : ℝ) < ((j + K₀ + 1 : ℕ) : ℝ) := by positivity
      calc 1 / ((j + K₀ + 1 : ℕ) : ℝ)
          = (2 / LΦ) * ((LΦ / 2) / ((j + K₀ + 1 : ℕ) : ℝ)) := by field_simp [hpos.ne', hj_pos.ne']
        _ ≤ (2 / LΦ) * (Φ (j + K₀ + 1) / ((j + K₀ + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlt.le hj_pos.le) (by positivity)
    exact not_summable_one_div_succ ((summable_nat_add_iff K₀).mp hharm_tail)
  simpa only [hLΦ_zero] using hΦ_lim

/-- Strengthened accelerated objective residual rate $f(x_k) - f^\star = o(k^{-2})$ for IGAHD when
$\alpha > 3$ under the refined parameter condition. -/
theorem igahd_objective_isLittleO_of_gt_three {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 < α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    (fun k : ℕ ↦ f (igahdX f α s β x₀ x₁ k) - minVal f) =o[atTop]
      (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
  let x := igahdX f α s β x₀ x₁
  have hΦ0 := igahd_velocity_lyapunov_tendsto_zero hf_conv hf_diff hL hf_lip hmin hα hs_pos
    hs_le hβ_pos hcond x₀ x₁
  have h2s_lim : Tendsto (fun k : ℕ ↦ 2 * s * (k : ℝ) ^ 2 * (f (x k) - minVal f))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΦ0
      (fun k ↦ by have : 0 ≤ f (x k) - minVal f := sub_minVal_nonneg hmin _; positivity)
      (fun k ↦ by dsimp only [igahdVelPhi, x]; exact le_add_of_nonneg_left (sq_nonneg _))
  have hk2_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (f (x k) - minVal f)) atTop (𝓝 0) := by
    have hm := h2s_lim.const_mul (2 * s)⁻¹
    rw [mul_zero] at hm
    refine hm.congr fun k ↦ ?_
    have hs_ne : 2 * s ≠ 0 := by positivity
    field_simp [hs_ne]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop 1, hk2_lim.eventually (gt_mem_nhds hc)] with k hk1 hlt
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hf_nn : 0 ≤ f (x k) - minVal f := sub_minVal_nonneg hmin _
  rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg (inv_nonneg.mpr hk2_pos.le)]
  exact (le_mul_inv_iff₀ hk2_pos).mpr (by rw [mul_comm]; exact hlt.le)

/-- Strengthened velocity decay rate $\lVert x_{k+1} - x_k \rVert = o(k^{-1})$ for IGAHD when
$\alpha > 3$ under the refined parameter condition. -/
theorem igahdX_succ_sub_isLittleO_of_gt_three {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 < α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    (fun k : ℕ ↦ ‖igahdX f α s β x₀ x₁ (k + 1) - igahdX f α s β x₀ x₁ k‖) =o[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  let x := igahdX f α s β x₀ x₁
  let z := igahdVelZ f α s β x₀ x₁
  have hΦ_succ0 := (igahd_velocity_lyapunov_tendsto_zero hf_conv hf_diff hL hf_lip hmin hα
    hs_pos hs_le hβ_pos hcond x₀ x₁).comp (tendsto_add_atTop_nat 1)
  have hz_sq0 : Tendsto (fun k : ℕ ↦ ‖z (k + 1)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΦ_succ0 (fun _ ↦ sq_nonneg _)
      (fun k ↦ by
        have : 0 ≤ f (x (k + 1)) - minVal f := sub_minVal_nonneg hmin _
        dsimp only [Function.comp_def, igahdVelPhi, z, x]
        exact le_add_of_nonneg_right (by positivity))
  have hz0 : Tendsto (fun k : ℕ ↦ ‖z (k + 1)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hz_sq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hs_gx_full : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradient f (x k)‖ ^ 2) :=
    (summable_nat_add_iff 1).mp (igahd_gradient_sq_summable hf_conv hf_diff hL hf_lip hmin
      hα.le hs_pos hs_le hβ_pos hcond x₀ x₁).1
  have hkg0 : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖gradient f (x k)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hs_gx_full.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    change √((k : ℝ) ^ 2 * ‖gradient f (x k)‖ ^ 2) = (k : ℝ) * ‖gradient f (x k)‖
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have hupper0 : Tendsto (fun k : ℕ ↦ ‖z (k + 1)‖ + β * √s * ((k : ℝ) * ‖gradient f (x k)‖))
      atTop (𝓝 0) := by simpa using hz0.add (hkg0.const_mul (β * √s))
  have hk_vel0 : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper0
      (fun _ ↦ by positivity) fun k ↦ ?_
    have hvec : (k : ℝ) • (x (k + 1) - x k) =
        z (k + 1) - ((k : ℝ) * (β * √s)) • gradient f (x k) := by
      dsimp only [z, igahdVelZ, igahdStepDiff, x]
      rw [Nat.add_sub_cancel, Nat.cast_add_one, add_sub_cancel_right, smul_add, smul_smul,
        add_sub_cancel_right]
    have hn := congrArg norm hvec
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)] at hn; rw [hn]
    have hgn : ‖((k : ℝ) * (β * √s)) • gradient f (x k)‖ =
        β * √s * ((k : ℝ) * ‖gradient f (x k)‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    exact (norm_sub_le _ _).trans (by rw [hgn])
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop 1, hk_vel0.eventually (gt_mem_nhds hc)] with k hk1 hlt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
  exact (le_mul_inv_iff₀ hk_pos).mpr (by rw [mul_comm]; exact hlt.le)

private lemma igahd_anchor_u_step {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {xStar : H} (hx : xStar ∈ argminSet f) {α s β R : ℝ}
    (hα : 3 < α) (hs_pos : 0 < s) (hβ_pos : 0 < β) (x₀ x₁ : H)
    (hR : ∀ k : ℕ, ‖igahdX f α s β x₀ x₁ k - xStar‖ ≤ R) {k : ℕ} (hk : 1 ≤ k) :
    let x := igahdX f α s β x₀ x₁
    let y := igahdY f α s β x₀ x₁
    let g := fun m : ℕ ↦ gradient f (x m)
    let Y := fun m : ℕ ↦ gradient f (y m)
    let Δ := fun m : ℕ ↦ x m - x (m - 1)
    let p := fun m : ℕ ↦ x m - xStar
    let h : ℕ → ℝ := fun m ↦ 1 / 2 * ‖p m‖ ^ 2
    let δ : ℕ → ℝ := fun m ↦ h m - h (m - 1)
    let u : ℕ → ℝ := fun m ↦ δ m + β * √s * ⟪g (m - 1), p (m - 1)⟫
    let r' : ℕ → ℝ := fun m ↦
      1 / 2 * ‖Δ (m + 1)‖ ^ 2 + 1 / 2 * ‖Δ m‖ ^ 2 +
        α * β * √s * ‖g (m - 1)‖ * ‖Δ m‖ +
        ((α - 1) / (m : ℝ)) * β * √s * R * ‖g (m - 1)‖ +
        s * ‖Y m‖ * (α * ‖Δ m‖ + β * √s * ‖g m‖ + β * √s * ‖g (m - 1)‖)
    u (k + 1) ≤ (1 - α / (k : ℝ)) * u k + r' k := by
  intro x y g Y Δ p h δ u r'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  have hα_pos : 0 < α := by linarith only [hα]
  have hα1_nn : 0 ≤ α - 1 := by linarith only [hα]
  have hδ_succ : ⟪x (k + 1) - x k, p k⟫ = δ (k + 1) - 1 / 2 * ‖x (k + 1) - x k‖ ^ 2 := by
    have hadd : p (k + 1) = p k + (x (k + 1) - x k) := by dsimp only [p]; abel
    have hnorm := norm_add_sq_real (p k) (x (k + 1) - x k)
    rw [← hadd, real_inner_comm (x (k + 1) - x k) (p k)] at hnorm
    dsimp only [δ, h]; rw [Nat.add_sub_cancel]; linarith only [hnorm]
  have hδ_curr : ⟪Δ k, p k⟫ = δ k + 1 / 2 * ‖Δ k‖ ^ 2 := by
    have hsub : p (k - 1) = p k - Δ k := by dsimp only [p, Δ]; abel
    have hnorm := norm_sub_sq_real (p k) (Δ k)
    rw [← hsub, real_inner_comm (Δ k) (p k)] at hnorm
    dsimp only [δ, h]; linarith only [hnorm]
  have hy_sub : y k - x k =
      (1 - α / (k : ℝ)) • Δ k - (β * √s) • g k + ((1 - 1 / (k : ℝ)) * β * √s) • g (k - 1) :=
    igahdY_sub_igahdX (f := f) (α := α) (s := s) (β := β) x₀ x₁ k
  have hstep_vec : x (k + 1) - x k + (β * √s) • g k =
      (1 - α / (k : ℝ)) • Δ k + ((1 - α / (k : ℝ)) * β * √s) • g (k - 1) +
        (((α - 1) / (k : ℝ)) * β * √s) • g (k - 1) - s • Y k := by
    have hx1 : x (k + 1) = y k - s • Y k := igahdX_succ_of_one_le hk
    have hcoeff : (1 - 1 / (k : ℝ)) * β * √s =
        (1 - α / (k : ℝ)) * β * √s + ((α - 1) / (k : ℝ)) * β * √s := by
      field_simp [hk_ne]; ring
    calc x (k + 1) - x k + (β * √s) • g k
        = (y k - x k) - s • Y k + (β * √s) • g k := by rw [hx1]; abel
      _ = (1 - α / (k : ℝ)) • Δ k + ((1 - 1 / (k : ℝ)) * β * √s) • g (k - 1) - s • Y k := by
          rw [hy_sub]; module
      _ = (1 - α / (k : ℝ)) • Δ k + ((1 - α / (k : ℝ)) * β * √s) • g (k - 1) +
            (((α - 1) / (k : ℝ)) * β * √s) • g (k - 1) - s • Y k := by
          rw [hcoeff]; module
  have hinner_id : u (k + 1) - 1 / 2 * ‖Δ (k + 1)‖ ^ 2 =
      (1 - α / (k : ℝ)) * u k + (1 - α / (k : ℝ)) * (1 / 2 * ‖Δ k‖ ^ 2) +
        (1 - α / (k : ℝ)) * (β * √s * ⟪g (k - 1), Δ k⟫) +
        ((α - 1) / (k : ℝ)) * β * √s * ⟪g (k - 1), p k⟫ -
        s * ⟪Y k, y k - xStar⟫ + s * ⟪Y k, y k - x k⟫ := by
    have hlhs : ⟪x (k + 1) - x k + (β * √s) • g k, p k⟫ =
        u (k + 1) - 1 / 2 * ‖Δ (k + 1)‖ ^ 2 := by
      rw [inner_add_left, inner_smul_left, hδ_succ]
      simp only [u, Δ, Nat.add_sub_cancel, RCLike.conj_to_real]
      ring
    have hrhs_in := congrArg (fun v : H ↦ ⟪v, p k⟫) hstep_vec
    rw [hlhs, inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, hδ_curr] at hrhs_in
    simp only [RCLike.conj_to_real] at hrhs_in
    have hp_gp : ⟪g (k - 1), p k⟫ = ⟪g (k - 1), p (k - 1)⟫ + ⟪g (k - 1), Δ k⟫ := by
      rw [show p k = p (k - 1) + Δ k by dsimp only [p, Δ]; abel, inner_add_right]
    have hp_Yp : ⟪Y k, p k⟫ = ⟪Y k, y k - xStar⟫ - ⟪Y k, y k - x k⟫ := by
      rw [show p k = (y k - xStar) - (y k - x k) by dsimp only [p]; abel, inner_sub_right]
    rw [hrhs_in]
    dsimp only [u]
    rw [hp_gp, hp_Yp]
    ring
  have hconv_y : 0 ≤ ⟪Y k, y k - xStar⟫ := by
    have htan : f (y k) + ⟪Y k, xStar - y k⟫ ≤ f xStar :=
      (PaperLib.Optimization.FirstOrder.convexOn_iff_tangent_le_of_hasGradientAt convex_univ
        (fun z _ ↦ (hf_diff z).hasGradientAt)).mp hf_conv (y k) trivial xStar trivial
    have hmin_y : f xStar ≤ f (y k) := mem_argminSet_iff.mp hx (y k)
    have hneg : ⟪Y k, xStar - y k⟫ = -⟪Y k, y k - xStar⟫ := by rw [← inner_neg_right, neg_sub]
    linarith only [htan, hmin_y, hneg]
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hak_le : 1 - α / (k : ℝ) ≤ 1 := by linarith only [div_pos hα_pos hk_pos]
  have h_abs_ak : |1 - α / (k : ℝ)| ≤ α := abs_le.mpr ⟨by
    have hdiv : α / (k : ℝ) ≤ α := div_le_self hα_pos.le hk_ge_one
    linarith only [hdiv], by linarith only [hak_le, hα]⟩
  have h1_term : (1 - α / (k : ℝ)) * (1 / 2 * ‖Δ k‖ ^ 2) ≤ 1 / 2 * ‖Δ k‖ ^ 2 :=
    mul_le_of_le_one_left (by positivity) hak_le
  have h2_term : (1 - α / (k : ℝ)) * (β * √s * ⟪g (k - 1), Δ k⟫) ≤
      α * β * √s * ‖g (k - 1)‖ * ‖Δ k‖ := by
    have ha1 : |(1 - α / (k : ℝ)) * (β * √s * ⟪g (k - 1), Δ k⟫)| ≤
        α * β * √s * ‖g (k - 1)‖ * ‖Δ k‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ_pos.le, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |1 - α / (k : ℝ)| * (β * √s * |⟪g (k - 1), Δ k⟫|)
          ≤ α * (β * √s * (‖g (k - 1)‖ * ‖Δ k‖)) :=
            mul_le_mul h_abs_ak (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
              (by positivity)) (by positivity) hα_pos.le
        _ = α * β * √s * ‖g (k - 1)‖ * ‖Δ k‖ := by ring
    exact (le_abs_self _).trans ha1
  have h3_term : ((α - 1) / (k : ℝ)) * β * √s * ⟪g (k - 1), p k⟫ ≤
      ((α - 1) / (k : ℝ)) * β * √s * R * ‖g (k - 1)‖ := by
    have hc : 0 ≤ ((α - 1) / (k : ℝ)) * β * √s := by positivity
    have hin : ⟪g (k - 1), p k⟫ ≤ ‖g (k - 1)‖ * R :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hR k) (norm_nonneg _))
    calc ((α - 1) / (k : ℝ)) * β * √s * ⟪g (k - 1), p k⟫
        ≤ ((α - 1) / (k : ℝ)) * β * √s * (‖g (k - 1)‖ * R) :=
          mul_le_mul_of_nonneg_left hin hc
      _ = ((α - 1) / (k : ℝ)) * β * √s * R * ‖g (k - 1)‖ := by ring
  have hyx_norm : ‖y k - x k‖ ≤ α * ‖Δ k‖ + β * √s * ‖g k‖ + β * √s * ‖g (k - 1)‖ := by
    rw [hy_sub]
    have htri : ‖(1 - α / (k : ℝ)) • Δ k - (β * √s) • g k +
        ((1 - 1 / (k : ℝ)) * β * √s) • g (k - 1)‖ ≤
        ‖(1 - α / (k : ℝ)) • Δ k‖ + ‖(β * √s) • g k‖ +
          ‖((1 - 1 / (k : ℝ)) * β * √s) • g (k - 1)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h1k_nn : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr ((div_le_one hk_pos).mpr hk_ge_one)
    have h1k_le : (1 - 1 / (k : ℝ)) * β * √s ≤ β * √s := by
      have hsub1 : 1 - 1 / (k : ℝ) ≤ 1 := by linarith only [div_pos one_pos hk_pos]
      simpa only [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hsub1 (by positivity : 0 ≤ β * √s)
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at htri
    exact htri.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right h_abs_ak (norm_nonneg _)) le_rfl)
      (mul_le_mul_of_nonneg_right h1k_le (norm_nonneg _)))
  have hs_y : -(s * ⟪Y k, y k - xStar⟫) ≤ 0 := by linarith only [mul_nonneg hs_pos.le hconv_y]
  have hs_xy : s * ⟪Y k, y k - x k⟫ ≤
      s * ‖Y k‖ * (α * ‖Δ k‖ + β * √s * ‖g k‖ + β * √s * ‖g (k - 1)‖) := by
    calc s * ⟪Y k, y k - x k⟫
        ≤ s * (‖Y k‖ * ‖y k - x k‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hs_pos.le
      _ = s * ‖Y k‖ * ‖y k - x k‖ := (mul_assoc _ _ _).symm
      _ ≤ s * ‖Y k‖ * (α * ‖Δ k‖ + β * √s * ‖g k‖ + β * √s * ‖g (k - 1)‖) :=
          mul_le_mul_of_nonneg_left hyx_norm (by positivity)
  dsimp only [r']
  linarith only [hinner_id, h1_term, h2_term, h3_term, hs_y, hs_xy]

private lemma summable_posPart_of_damping_rec {α : ℝ} (hα : 3 < α) {u r' : ℕ → ℝ}
    (hr'_nn : ∀ k : ℕ, 0 ≤ r' k)
    (hrec : ∀ k : ℕ, 1 ≤ k → u (k + 1) ≤ (1 - α / (k : ℝ)) * u k + r' k)
    (hr'_mul : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r' (k + 1))) :
    Summable (fun k : ℕ ↦ max (u k) 0) := by
  let posPart : ℕ → ℝ := fun k ↦ max (u k) 0
  let K₃ : ℕ := Nat.ceil α + 1
  have hK₃_ge : 1 ≤ K₃ := Nat.le_add_left 1 _
  have hα_le_K₃ : α ≤ (K₃ : ℝ) := by
    dsimp [K₃]; push_cast; linarith only [Nat.le_ceil α]
  have hpos_step : ∀ k ≥ K₃,
      (α - 1) * posPart k ≤
        (k : ℝ) * posPart k - ((k : ℝ) + 1) * posPart (k + 1) + ((k : ℝ) + 1) * r' k := by
    intro k hk
    have hk1 : 1 ≤ k := hK₃_ge.trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hak_nn : 0 ≤ 1 - α / (k : ℝ) :=
      sub_nonneg.mpr ((div_le_one hk_pos).mpr (hα_le_K₃.trans (Nat.cast_le.mpr hk)))
    have huk1 : u (k + 1) ≤ (1 - α / (k : ℝ)) * posPart k + r' k :=
      (hrec k hk1).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hak_nn) le_rfl)
    have hpos_k1 : posPart (k + 1) ≤ (1 - α / (k : ℝ)) * posPart k + r' k :=
      max_le huk1 (add_nonneg (mul_nonneg hak_nn (le_max_right _ _)) (hr'_nn k))
    have hmul := mul_le_mul_of_nonneg_left hpos_k1 (by positivity : 0 ≤ (k : ℝ) + 1)
    rw [mul_add, ← mul_assoc] at hmul
    have hcoeff : ((k : ℝ) + 1) * (1 - α / (k : ℝ)) ≤ (k : ℝ) - (α - 1) := by
      have hid : ((k : ℝ) + 1) * (1 - α / (k : ℝ)) =
          (k : ℝ) - (α - 1) - α / (k : ℝ) := by field_simp [hk_ne]; ring
      linarith only [hid, div_pos (by linarith only [hα] : 0 < α) hk_pos]
    have hcoeff_mul := mul_le_mul_of_nonneg_right hcoeff (le_max_right (u k) 0)
    rw [sub_mul] at hcoeff_mul
    linarith only [hmul, hcoeff_mul]
  have hα1 : 0 < α - 1 := by linarith only [hα]
  let w : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) * r' (m + 1)
  have hw_nn : ∀ m : ℕ, 0 ≤ w m := fun m ↦ mul_nonneg (by positivity) (hr'_nn (m + 1))
  let Sr : ℝ := 2 * ∑' m : ℕ, w m
  have hpos_tail : Summable (fun j : ℕ ↦ posPart (K₃ + j)) := by
    refine summable_of_sum_range_le (fun j ↦ le_max_right _ _)
      (c := ((K₃ : ℝ) * posPart K₃ + Sr) / (α - 1)) fun N ↦ ?_
    have htel : ∑ j ∈ Finset.range N, (α - 1) * posPart (K₃ + j) ≤
        (K₃ : ℝ) * posPart K₃ + Sr := by
      have hsub : ∀ j ∈ Finset.range N,
          (α - 1) * posPart (K₃ + j) ≤
            (((K₃ + j : ℕ) : ℝ) * posPart (K₃ + j) -
              ((K₃ + j + 1 : ℕ) : ℝ) * posPart (K₃ + j + 1)) +
              2 * w ((K₃ - 1) + j) := fun j _ ↦ by
        have hstep := hpos_step (K₃ + j) (Nat.le_add_right K₃ j)
        have hk_ge_one : (1 : ℝ) ≤ ((K₃ + j : ℕ) : ℝ) := by
          have : 1 ≤ K₃ + j := hK₃_ge.trans (Nat.le_add_right K₃ j)
          exact_mod_cast this
        have hid : K₃ + j = (K₃ - 1) + j + 1 := by omega
        have hw_eq : w ((K₃ - 1) + j) = ((K₃ + j : ℕ) : ℝ) * r' (K₃ + j) := by
          dsimp only [w]; rw [← hid]
        have hr_le : (((K₃ + j : ℕ) : ℝ) + 1) * r' (K₃ + j) ≤ 2 * w ((K₃ - 1) + j) := by
          rw [hw_eq]
          have h1 : (((K₃ + j : ℕ) : ℝ) + 1) ≤ 2 * ((K₃ + j : ℕ) : ℝ) := by
            linarith only [hk_ge_one]
          exact (mul_le_mul_of_nonneg_right h1 (hr'_nn (K₃ + j))).trans_eq (mul_assoc _ _ _)
        have hcast : ((K₃ + j + 1 : ℕ) : ℝ) = ((K₃ + j : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith only [hstep, hr_le]
      have hsum_le := Finset.sum_le_sum hsub
      rw [Finset.sum_add_distrib,
        sum_range_sub_telescope (fun m ↦ (m : ℝ) * posPart m) K₃ N] at hsum_le
      have hw2 : ∑ j ∈ Finset.range N, 2 * w ((K₃ - 1) + j) ≤ Sr := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_range_add_le_tsum hw_nn hr'_mul (K₃ - 1) N) zero_le_two
      have hkn_nn : 0 ≤ ((K₃ + N : ℕ) : ℝ) * posPart (K₃ + N) :=
        mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
      linarith only [hsum_le, hw2, hkn_nn]
    have hfactor : ∑ j ∈ Finset.range N, (α - 1) * posPart (K₃ + j) =
        (α - 1) * ∑ j ∈ Finset.range N, posPart (K₃ + j) := by
      rw [Finset.mul_sum]
    rw [hfactor] at htel
    exact (le_div_iff₀' hα1).mpr htel
  rw [← summable_nat_add_iff K₃]
  exact hpos_tail.congr fun j ↦ by rw [Nat.add_comm]

/-- Anchor distance convergence: for $\alpha > 3$ under the refined parameter condition, the
distance sequence $(\lVert x_k - x^\star \rVert)$ converges for every global minimizer
`xStar ∈ argminSet f`. -/
theorem exists_tendsto_norm_igahdX_sub_of_mem_argminSet {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {xStar : H} (hx : xStar ∈ argminSet f) {α s β : ℝ} (hα : 3 < α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun k : ℕ ↦ ‖igahdX f α s β x₀ x₁ k - xStar‖) atTop (𝓝 l) := by
  have hmain := igahd_refined_convergence hf_conv hf_diff hL hf_lip hx hα.le hs_pos hs_le
    hβ_pos hcond x₀ x₁
  have hsum_vel := summable_mul_norm_igahdX_sub_sq hf_conv hf_diff hL hf_lip ⟨xStar, hx⟩ hα
    hs_pos hs_le hβ_pos hcond x₀ x₁
  have hsum_gx := hmain.2.2.1.1
  have hsum_gy := hmain.2.2.1.2
  obtain ⟨R, _, hR⟩ := igahdX_sub_bound_of_mem_argminSet hf_conv hf_diff hL hf_lip hx hα.le
    hs_pos hs_le hβ_pos hcond x₀ x₁
  let x := igahdX f α s β x₀ x₁
  let y := igahdY f α s β x₀ x₁
  let g := fun m : ℕ ↦ gradient f (x m)
  let Y := fun m : ℕ ↦ gradient f (y m)
  let Δ := fun m : ℕ ↦ x m - x (m - 1)
  let p := fun m : ℕ ↦ x m - xStar
  let h : ℕ → ℝ := fun m ↦ 1 / 2 * ‖p m‖ ^ 2
  let δ : ℕ → ℝ := fun m ↦ h m - h (m - 1)
  let u : ℕ → ℝ := fun m ↦ δ m + β * √s * ⟪g (m - 1), p (m - 1)⟫
  let r' : ℕ → ℝ := fun m ↦
    1 / 2 * ‖Δ (m + 1)‖ ^ 2 + 1 / 2 * ‖Δ m‖ ^ 2 +
      α * β * √s * ‖g (m - 1)‖ * ‖Δ m‖ +
      ((α - 1) / (m : ℝ)) * β * √s * R * ‖g (m - 1)‖ +
      s * ‖Y m‖ * (α * ‖Δ m‖ + β * √s * ‖g m‖ + β * √s * ‖g (m - 1)‖)
  have hα_pos : 0 < α := by linarith only [hα]
  have hα1_nn : 0 ≤ α - 1 := by linarith only [hα]
  have hr'_nn : ∀ k : ℕ, 0 ≤ r' k := fun k ↦ by dsimp only [r']; positivity
  have hrec : ∀ k : ℕ, 1 ≤ k → u (k + 1) ≤ (1 - α / (k : ℝ)) * u k + r' k := fun k hk ↦
    igahd_anchor_u_step hf_conv hf_diff hx hα hs_pos hβ_pos x₀ x₁ hR hk
  have hsum_gk_norm : Summable (fun k : ℕ ↦ ‖g k‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_one_div_sq_succ.add hsum_gx).mul_left (1 / 2))
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h0 : 0 ≤ (1 / ((m : ℝ) + 1) - ((m + 1 : ℕ) : ℝ) * ‖g (m + 1)‖) ^ 2 := sq_nonneg _
    have hexp : (1 / ((m : ℝ) + 1) - ((m + 1 : ℕ) : ℝ) * ‖g (m + 1)‖) ^ 2 =
        1 / (((m : ℝ) + 1) ^ 2) - 2 * ‖g (m + 1)‖ +
          ((m + 1 : ℕ) : ℝ) ^ 2 * ‖g (m + 1)‖ ^ 2 := by
      push_cast; field_simp [hm_ne]; ring
    linarith only [h0, hexp]
  have hr'_mul_summable : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r' (k + 1)) := by
    have h_amgm : ∀ c a b : ℝ, 0 ≤ c → c * a * b ≤ 1 / 2 * (c * a ^ 2 + c * b ^ 2) :=
      fun c a b hc ↦ by
        have hsq := mul_nonneg hc (sq_nonneg (a - b))
        have hid : c * (a - b) ^ 2 = (c * a ^ 2 + c * b ^ 2) - 2 * (c * a * b) := by ring
        linarith only [hsq, hid]
    have hvel0 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖Δ (k + 1)‖ ^ 2) :=
      hsum_vel.congr fun k ↦ by dsimp only [Δ]; rw [Nat.add_sub_cancel]
    have hvel1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖Δ ((k + 1) + 1)‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((summable_nat_add_iff 1).mpr hvel0)
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)
    have hgx_shift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖g k‖ ^ 2) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (hsum_gx.mul_left 2)
      have hm_le : ((m + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith only
      exact (mul_le_mul_of_nonneg_right hm_le (sq_nonneg ‖g (m + 1)‖)).trans_eq (mul_assoc _ _ _)
    have hgx_lin : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖g (k + 1)‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_gx
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 :=
        le_self_pow₀ (by exact_mod_cast (Nat.succ_pos k)) two_ne_zero
      exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg ‖g (k + 1)‖)
    have hgy_lin : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖Y (k + 1)‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_gy
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 :=
        le_self_pow₀ (by exact_mod_cast (Nat.succ_pos k)) two_ne_zero
      exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg ‖Y (k + 1)‖)
    have hcross_gΔ : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖g k‖ * ‖Δ (k + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ h_amgm _ _ _ (by positivity))
        ((hgx_shift.add hvel0).mul_left (1 / 2))
    have hcross_YΔ : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖Y (k + 1)‖ * ‖Δ (k + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ h_amgm _ _ _ (by positivity))
        ((hgy_lin.add hvel0).mul_left (1 / 2))
    have hcross_Yg1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖Y (k + 1)‖ * ‖g (k + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ h_amgm _ _ _ (by positivity))
        ((hgy_lin.add hgx_lin).mul_left (1 / 2))
    have hcross_Yg0 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖Y (k + 1)‖ * ‖g k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ h_amgm _ _ _ (by positivity))
        ((hgy_lin.add hgx_shift).mul_left (1 / 2))
    have hg_term : Summable (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) * (((α - 1) / ((k + 1 : ℕ) : ℝ)) * β * √s * R * ‖g k‖)) := by
      refine (hsum_gk_norm.mul_left ((α - 1) * β * √s * R)).congr fun k ↦ ?_
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk_ne]
    have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 2 * ‖Δ ((k + 1) + 1)‖ ^ 2)) :=
      (hvel1.mul_left (1 / 2)).congr fun k ↦ by ring
    have h2 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 2 * ‖Δ (k + 1)‖ ^ 2)) :=
      (hvel0.mul_left (1 / 2)).congr fun k ↦ by ring
    have h3 : Summable (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) * (α * β * √s * ‖g k‖ * ‖Δ (k + 1)‖)) :=
      (hcross_gΔ.mul_left (α * β * √s)).congr fun k ↦ by ring
    have h4 : Summable (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) * (s * α * ‖Y (k + 1)‖ * ‖Δ (k + 1)‖)) :=
      (hcross_YΔ.mul_left (s * α)).congr fun k ↦ by ring
    have h5 : Summable (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) * (s * β * √s * ‖Y (k + 1)‖ * ‖g (k + 1)‖)) :=
      (hcross_Yg1.mul_left (s * β * √s)).congr fun k ↦ by ring
    have h6 : Summable (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) * (s * β * √s * ‖Y (k + 1)‖ * ‖g k‖)) :=
      (hcross_Yg0.mul_left (s * β * √s)).congr fun k ↦ by ring
    refine ((((((h1.add h2).add h3).add hg_term).add h4).add h5).add h6).congr fun k ↦ ?_
    dsimp only [r']; rw [Nat.add_sub_cancel]; ring
  have hpos_summable := summable_posPart_of_damping_rec hα hr'_nn hrec hr'_mul_summable
  have hδ_posPart_summable : Summable (fun k : ℕ ↦ max (h (k + 1) - h k) 0) := by
    have hpos_shift : Summable (fun k : ℕ ↦ max (u (k + 1)) 0) :=
      (summable_nat_add_iff 1).mpr hpos_summable
    refine Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _) (fun k ↦ max_le ?_ (by positivity))
      (hpos_shift.add (hsum_gk_norm.mul_left (β * √s * R)))
    have hδ_eq : h (k + 1) - h k = u (k + 1) - β * √s * ⟪g k, p k⟫ := by
      dsimp only [u, δ]; rw [Nat.add_sub_cancel]; ring
    have hin : -(β * √s * ⟪g k, p k⟫) ≤ β * √s * R * ‖g k‖ := by
      have habs : |β * √s * ⟪g k, p k⟫| ≤ β * √s * R * ‖g k‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hβ_pos.le, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc β * √s * |⟪g k, p k⟫|
            ≤ β * √s * (‖g k‖ * ‖p k‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
          _ ≤ β * √s * (‖g k‖ * R) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hR k) (norm_nonneg _))
                (by positivity)
          _ = β * √s * R * ‖g k‖ := by ring
      exact (neg_le_abs _).trans habs
    linarith only [hδ_eq, hin, le_max_left (u (k + 1)) 0]
  obtain ⟨l, _, hl_lim⟩ :=
    tendsto_of_summable_succ_sub_posPart (fun k ↦ by dsimp only [h]; positivity)
      hδ_posPart_summable
  refine ⟨√(2 * l), Real.sqrt_nonneg _, ?_⟩
  have hsqrt : Tendsto (fun k : ℕ ↦ √(2 * h k)) atTop (𝓝 (√(2 * l))) :=
    (Real.continuous_sqrt.tendsto (2 * l)).comp (hl_lim.const_mul 2)
  refine hsqrt.congr fun k ↦ ?_
  dsimp only [h, p]
  rw [show 2 * (1 / 2 * ‖x k - xStar‖ ^ 2) = ‖x k - xStar‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg _)]

private lemma opial_tendsto_toWeakSpace {C : Set H} {x : ℕ → H}
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hcluster : ∀ z : H,
      MapClusterPt (toWeakSpace ℝ H z) atTop (fun k : ℕ ↦ toWeakSpace ℝ H (x k)) → z ∈ C)
    (hnorm_lim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖x k - z‖) atTop (𝓝 l)) :
    ∃ xBar ∈ C,
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : H) |>.mp hx_bdd
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := H)
  let K : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' Metric.closedBall (0 : H) R
  have hK : IsCompact K := TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : H) R
  have hmem_K : ∀ k : ℕ, toWeakSpace ℝ H (x k) ∈ K := fun k ↦
    ⟨x k, hR (Set.mem_range_self k), rfl⟩
  have hmap_le : Filter.map (fun k : ℕ ↦ toWeakSpace ℝ H (x k)) atTop ≤ Filter.principal K :=
    Filter.tendsto_principal.mpr (Eventually.of_forall hmem_K)
  obtain ⟨w₀, hw₀K, hw₀_cl⟩ := hK.exists_clusterPt hmap_le
  let xBar : H := (toWeakSpace ℝ H).symm w₀
  have hxBar_eq : toWeakSpace ℝ H xBar = w₀ := (toWeakSpace ℝ H).apply_symm_apply w₀
  have hxBar_mem : xBar ∈ C := hcluster xBar (hxBar_eq ▸ hw₀_cl)
  refine ⟨xBar, hxBar_mem, hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem_K) ?_⟩
  intro w _ hw_cl
  let z : H := (toWeakSpace ℝ H).symm w
  have hz_eq : toWeakSpace ℝ H z = w := (toWeakSpace ℝ H).apply_symm_apply w
  have hz_mem : z ∈ C := hcluster z (hz_eq ▸ hw_cl)
  obtain ⟨l₁, hl₁⟩ := hnorm_lim xBar hxBar_mem
  obtain ⟨l₂, hl₂⟩ := hnorm_lim z hz_mem
  have hdiff : Tendsto (fun k : ℕ ↦ ‖x k - xBar‖ ^ 2 - ‖x k - z‖ ^ 2) atTop
      (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid : ∀ u : H, ‖u - xBar‖ ^ 2 - ‖u - z‖ ^ 2 =
      ‖xBar‖ ^ 2 - ‖z‖ ^ 2 + 2 * ⟪z - xBar, u⟫ := fun u ↦ by
    rw [norm_sub_sq_real u xBar, norm_sub_sq_real u z, inner_sub_left, real_inner_comm z u,
      real_inner_comm xBar u]
    ring
  let c : ℝ := ((l₁ ^ 2 - l₂ ^ 2) - (‖xBar‖ ^ 2 - ‖z‖ ^ 2)) / 2
  have hinner_lim : Tendsto (fun k : ℕ ↦ ⟪z - xBar, x k⟫) atTop (𝓝 c) := by
    have hsub := (hdiff.sub_const (‖xBar‖ ^ 2 - ‖z‖ ^ 2)).div_const 2
    exact hsub.congr fun k ↦ by rw [hid (x k)]; ring
  let φ : WeakSpace ℝ H → ℝ := fun u ↦ (innerSL ℝ (z - xBar)) ((toWeakSpace ℝ H).symm u)
  have hφ_cont : Continuous φ :=
    WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (z - xBar))
  have hφ_val : ∀ u : H, φ (toWeakSpace ℝ H u) = ⟪z - xBar, u⟫ := fun u ↦ by
    simp [φ, inner_sub_left]
  have hφ_eval : ∀ v : WeakSpace ℝ H,
      ClusterPt v (Filter.map (fun k : ℕ ↦ toWeakSpace ℝ H (x k)) atTop) → φ v = c :=
    fun v hv_cl ↦ by
      have hcl_im : ClusterPt (φ v) (Filter.map (fun k : ℕ ↦ ⟪z - xBar, x k⟫) atTop) := by
        simpa only [Filter.map_map, Function.comp_def, hφ_val] using
          hv_cl.map hφ_cont.continuousAt tendsto_map
      exact eq_of_nhds_neBot (hcl_im.neBot.mono (inf_le_inf_left _ hinner_lim))
  have hz_inner : ⟪z - xBar, z⟫ = c := by simpa [← hz_eq, hφ_val] using hφ_eval w hw_cl
  have hxBar_inner : ⟪z - xBar, xBar⟫ = c := by simpa [← hxBar_eq, hφ_val] using hφ_eval w₀ hw₀_cl
  have hzero : ⟪z - xBar, z - xBar⟫ = 0 := by rw [inner_sub_right, hz_inner, hxBar_inner, sub_self]
  have hz_eq_xBar : z = xBar := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  rw [← hz_eq, hz_eq_xBar]

/-- **Weak convergence of IGAHD for $\alpha > 3$ under the refined parameter condition**: in any
real Hilbert space $H$, if $f$ is convex and Fréchet differentiable with $L$-Lipschitz gradient,
`argminSet f` is nonempty, $\alpha > 3$, $0 < s \le 1 / L$, $\beta > 0$, and
$0 < \beta L \sqrt{s} < 1 + \sqrt{1 + sL(1 - sL)}$, then `(igahdX f α s β x₀ x₁)` converges weakly
in `WeakSpace ℝ H` to a global minimizer `xBar ∈ argminSet f`. -/
theorem igahd_weak_convergence {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 < α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    ∃ xBar ∈ argminSet f,
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (igahdX f α s β x₀ x₁ k))
        atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  let x := igahdX f α s β x₀ x₁
  have hbdd := igahdX_isBounded_range hf_conv hf_diff hL hf_lip hmin hα.le hs_pos hs_le
    hβ_pos hcond x₀ x₁
  have hobj_O := igahd_objective_isBigO hf_conv hf_diff hL hf_lip hmin hα.le hs_pos hs_le
    hβ_pos hcond x₀ x₁
  have hinv_sq_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hf_tendsto : Tendsto (fun k : ℕ ↦ f (x k)) atTop (𝓝 (minVal f)) := by
    have h0 : Tendsto (fun k : ℕ ↦ f (x k) - minVal f) atTop (𝓝 0) :=
      hobj_O.trans_tendsto hinv_sq_zero
    simpa using h0.add_const (minVal f)
  have hg_lsc : LowerSemicontinuous (fun u : WeakSpace ℝ H ↦ f ((toWeakSpace ℝ H).symm u)) :=
    hf_conv.quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
      hf_diff.continuous.lowerSemicontinuous
  have hcluster : ∀ z : H,
      MapClusterPt (toWeakSpace ℝ H z) atTop (fun k : ℕ ↦ toWeakSpace ℝ H (x k)) →
        z ∈ argminSet f := by
    intro z hz_cl
    rw [mem_argminSet_iff_eq_minVal hmin]
    refine le_antisymm ?_ (minVal_le hmin z)
    by_contra! hlt
    let m : ℝ := (minVal f + f z) / 2
    have hm_gt : minVal f < m := by dsimp [m]; linarith only [hlt]
    have hm_lt : m < f ((toWeakSpace ℝ H).symm (toWeakSpace ℝ H z)) := by
      simpa [m] using (by linarith only [hlt] : (minVal f + f z) / 2 < f z)
    have hmem_nhds : {u : WeakSpace ℝ H | m < f ((toWeakSpace ℝ H).symm u)} ∈
        𝓝 (toWeakSpace ℝ H z) :=
      hg_lsc.isOpen_preimage m |>.mem_nhds hm_lt
    have hfreq : ∃ᶠ k in atTop, m < f (x k) := by
      have hfreq_weak : ∃ᶠ k in atTop,
          toWeakSpace ℝ H (x k) ∈ {u : WeakSpace ℝ H | m < f ((toWeakSpace ℝ H).symm u)} :=
        (clusterPt_iff_frequently.mp hz_cl) _ hmem_nhds
      exact hfreq_weak.mono fun k hk ↦ by simpa using hk
    have hev_lt : ∀ᶠ k in atTop, f (x k) < m := (tendsto_order.mp hf_tendsto).2 m hm_gt
    exact absurd (hfreq.and_eventually hev_lt).exists fun ⟨k, hk1, hk2⟩ ↦ lt_asymm hk1 hk2
  have hnorm_lim : ∀ xStar ∈ argminSet f,
      ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (𝓝 l) := fun xStar hx ↦ by
    obtain ⟨l, _, hl⟩ := exists_tendsto_norm_igahdX_sub_of_mem_argminSet hf_conv hf_diff hL hf_lip
      hx hα hs_pos hs_le hβ_pos hcond x₀ x₁
    exact ⟨l, hl⟩
  exact opial_tendsto_toWeakSpace hbdd hcluster hnorm_lim

/-- Concrete non-vacuity witness on any real Hilbert space $H$ for $\alpha = 4 > 3$,
$f(x) = \frac{1}{2}\lVert x \rVert^2$ ($L = 1$), $s = 1/4$, and $\beta = 2$ (where $\beta <
2\sqrt{s} = 1$ fails): weighted velocity summability $\sum (k + 1)\lVert x_{k+1} - x_k \rVert^2 <
\infty$, strengthened $o(k^{-2})$ objective and $o(k^{-1})$ velocity rates, and weak convergence
`(igahdX (halfNormSq (H := H)) 4 (1 / 4) 2 x₀ x₁) ⇀ 0` all hold. -/
theorem halfNormSq_weak_convergence_witness (x₀ x₁ : H) :
    ¬((2 : ℝ) < 2 * √(1 / 4 : ℝ)) ∧
      Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
        ‖igahdX (halfNormSq (H := H)) 4 (1 / 4) 2 x₀ x₁ (k + 1) -
          igahdX (halfNormSq (H := H)) 4 (1 / 4) 2 x₀ x₁ k‖ ^ 2) ∧
      ((fun k : ℕ ↦ halfNormSq (igahdX (halfNormSq (H := H)) 4 (1 / 4) 2 x₀ x₁ k)) =o[atTop]
        (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹)) ∧
      ((fun k : ℕ ↦ ‖igahdX (halfNormSq (H := H)) 4 (1 / 4) 2 x₀ x₁ (k + 1) -
          igahdX (halfNormSq (H := H)) 4 (1 / 4) 2 x₀ x₁ k‖) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹)) ∧
      Tendsto (fun k : ℕ ↦
        toWeakSpace ℝ H (igahdX (halfNormSq (H := H)) 4 (1 / 4) 2 x₀ x₁ k))
        atTop (𝓝 (toWeakSpace ℝ H (0 : H))) := by
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcond : igahdDelta 2 1 (1 / 4) < 1 + √(igahdCq (igahdQ (1 / 4) 1)) := by
    have hδ : igahdDelta 2 1 (1 / 4) = 1 := by rw [igahdDelta_def, hsqrt]; norm_num
    linarith [hδ, two_le_one_add_sqrt_igahdCq (q := igahdQ (1 / 4) 1)
      (by rw [igahdQ_def]; norm_num) (by rw [igahdQ_def]; norm_num)]
  have hlip : ∀ u v : H, ‖gradient (halfNormSq (H := H)) u - gradient (halfNormSq (H := H)) v‖ ≤
      (1 : ℝ) * ‖u - v‖ := fun u v ↦ by simp
  have hmin : (argminSet (halfNormSq (H := H))).Nonempty := ⟨0, zero_mem_argminSet_halfNormSq⟩
  have hmin0 : minVal (halfNormSq (H := H)) = 0 := by
    rw [minVal_eq_of_mem_argminSet zero_mem_argminSet_halfNormSq, halfNormSq_def, norm_zero]; simp
  have hvel := summable_mul_norm_igahdX_sub_sq convexOn_halfNormSq differentiable_halfNormSq
    zero_lt_one hlip hmin (by norm_num : (3 : ℝ) < 4) (by norm_num) (by norm_num) (by norm_num)
    hcond x₀ x₁
  have hobj_o := igahd_objective_isLittleO_of_gt_three convexOn_halfNormSq
    differentiable_halfNormSq zero_lt_one hlip hmin (by norm_num : (3 : ℝ) < 4)
    (by norm_num) (by norm_num) (by norm_num) hcond x₀ x₁
  rw [hmin0] at hobj_o; simp only [sub_zero] at hobj_o
  have hvel_o := igahdX_succ_sub_isLittleO_of_gt_three convexOn_halfNormSq
    differentiable_halfNormSq zero_lt_one hlip hmin (by norm_num : (3 : ℝ) < 4)
    (by norm_num) (by norm_num) (by norm_num) hcond x₀ x₁
  obtain ⟨xBar, hxBar_min, hxBar_tendsto⟩ :=
    igahd_weak_convergence convexOn_halfNormSq differentiable_halfNormSq zero_lt_one hlip
      hmin (by norm_num : (3 : ℝ) < 4) (by norm_num) (by norm_num) (by norm_num) hcond x₀ x₁
  have hxBar_zero : xBar = 0 := by
    have hval := (mem_argminSet_iff_eq_minVal hmin).mp hxBar_min
    rw [hmin0, halfNormSq_def] at hval
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hval]))
  exact ⟨by rw [hsqrt]; norm_num, hvel, hobj_o, hvel_o, hxBar_zero ▸ hxBar_tendsto⟩

end VelocityAndWeakConvergence

end Papers.arxiv_2608_28088
