module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Calvo, Juan I. Montijano, Luis Rández, "On the order of Runge Kutta methods reusing last
stage", arXiv:2607.06788, https://arxiv.org/abs/2607.06788. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherSeries
public import Papers.arxiv_2607_06788.OrderConditions

/-!
# Analytic Composed-Method and RKRLS Local-Order Theory

Analytic local-order equivalence for standard composed Runge–Kutta methods (`IsAnalyticLocalOrder`
on `T.composedTableau n` for all `p : ℕ` and `1 ≤ n`), the analytic RKRLS local-order predicate
`ButcherTableau.IsRKRLSAnalyticLocalOrder`, its equivalence with algebraic `IsRKRLSOrder`, two-step
analytic sufficiency criteria (`p = 2, 3, 4`), Banach-space local Lipschitz regularity of elementary
differentials, and non-vacuity analytic order witnesses on canonical tableaus.

## Main declarations

- `ButcherTableau.isOrderOne_of_isOrder_rkrlsComposedTableau`,
  `ButcherTableau.rkrlsComposedTableau_one_isOrder_iff`,
  `ButcherTableau.norm_elemDiff_sub_le_of_bound`.
- `ButcherTableau.IsAnalyticLocalOrder.composedTableau`,
  `ButcherTableau.IsAnalyticLocalOrder.of_composedTableau`,
  `ButcherTableau.isAnalyticLocalOrder_composedTableau_iff`.
- `ButcherTableau.IsRKRLSAnalyticLocalOrder`, `ButcherTableau.isRKRLSAnalyticLocalOrder_def`,
  `ButcherTableau.isRKRLSAnalyticLocalOrder_iff`,
  `ButcherTableau.IsRKRLSAnalyticLocalOrder.mono`,
  `ButcherTableau.IsRKRLSAnalyticLocalOrder.isAnalyticLocalOrder_rkrlsComposedTableau`,
  `ButcherTableau.isRKRLSAnalyticLocalOrder_zero_iff`,
  `ButcherTableau.isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder`,
  `ButcherTableau.isRKRLSAnalyticLocalOrder_two_of_two`,
  `ButcherTableau.isRKRLSAnalyticLocalOrder_three_of_two_three`,
  `ButcherTableau.isRKRLSAnalyticLocalOrder_four_of_three_four`.
- `heunTableau_isRKRLSAnalyticLocalOrder_two`, `not_heunTableau_isRKRLSAnalyticLocalOrder_three`,
  `classicRK4Tableau_isRKRLSAnalyticLocalOrder_three`,
  `not_classicRK4Tableau_isRKRLSAnalyticLocalOrder_four`.

## Source correspondence

- `RK_ReusedStageV4.tex` (§2.1, lines 280–629):
  - Standard composed local-order equivalence (lines 314–317):
    `IsAnalyticLocalOrder.composedTableau`, `IsAnalyticLocalOrder.of_composedTableau`,
    `isAnalyticLocalOrder_composedTableau_iff`.
  - `\label{def1}` (lines 370–373): `IsRKRLSAnalyticLocalOrder`,
    `isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder`.
  - Two-step remark (lines 625–629): `isRKRLSAnalyticLocalOrder_two_of_two`,
    `isRKRLSAnalyticLocalOrder_three_of_two_three`,
    `isRKRLSAnalyticLocalOrder_four_of_three_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06788

open _root_.ButcherTree _root_.ButcherTableau
open scoped ContDiff

namespace ButcherTableau

section AnalyticHelpers

private lemma pos_stages_of_isOrder_one {s : ℕ} {T : ButcherTableau s} (h1 : T.IsOrder 1) :
    0 < s := by
  by_contra hs
  have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
  subst hs0
  have hsum := isOrderOne_iff.mp ((isOrder_one_iff_isOrderOne T).mp h1)
  simp at hsum

/-- If `1 ≤ n` and `(rkrlsComposedTableau T n).IsOrder 1`, then `T.IsOrder 1` and `0 < s`. -/
theorem isOrderOne_of_isOrder_rkrlsComposedTableau {s : ℕ} {T : ButcherTableau s} {n : ℕ}
    (hn : 1 ≤ n) (h1 : (rkrlsComposedTableau T n).IsOrder 1) : T.IsOrder 1 ∧ 0 < s := by
  have hsum : (∑ i : Fin (n * s), (rkrlsComposedTableau T n).weights i) = 1 :=
    isOrderOne_iff.mp ((isOrder_one_iff_isOrderOne _).mp h1)
  have hsum' : (∑ i : Fin (n * s), T.weights i.modNat / n) = 1 := by
    simpa only [rkrlsComposedTableau_weights_apply] using hsum
  have h1C : (composedTableau T n).IsOrder 1 := by
    rw [isOrder_one_iff_isOrderOne, isOrderOne_iff]
    simpa only [composedTableau_weights_apply] using hsum'
  have h1T : T.IsOrder 1 := (isOrder_one_composedTableau_iff hn).mp h1C
  exact ⟨h1T, pos_stages_of_isOrder_one h1T⟩

private lemma elemWeight_rkrlsComposedTableau_one {s : ℕ} (T : ButcherTableau s) :
    ∀ (τ : ButcherTree) (i : Fin (1 * s)),
      (rkrlsComposedTableau T 1).elemWeight τ i = T.elemWeight τ i.modNat
  | .node cs, i => by
    rw [elemWeight_node, elemWeight_node]
    congr 1
    refine List.map_congr_left fun c _ ↦ ?_
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hid : i.divNat = (0 : Fin 1) := Subsingleton.elim _ _
    have hjd : (finProdFinEquiv ((0 : Fin 1), j)).divNat = (0 : Fin 1) := Subsingleton.elim _ _
    have hjm : (finProdFinEquiv ((0 : Fin 1), j)).modNat = j :=
      (Prod.ext_iff.mp (finProdFinEquiv.left_inv (0, j))).2
    rw [rkrlsComposedTableau_matrix_apply, hid, hjd, hjm]
    simp [elemWeight_rkrlsComposedTableau_one T c, hjm]

/-- `rkrlsComposedTableau T 1` satisfies `IsOrder p` if and only if `T` satisfies `IsOrder p`. -/
theorem rkrlsComposedTableau_one_isOrder_iff {s : ℕ} (T : ButcherTableau s) (p : ℕ) :
    (rkrlsComposedTableau T 1).IsOrder p ↔ T.IsOrder p := by
  have htw : ∀ τ : ButcherTree, (rkrlsComposedTableau T 1).treeWeight τ = T.treeWeight τ :=
    fun τ ↦ by
      rw [treeWeight_apply, treeWeight_apply, ← Equiv.sum_comp finProdFinEquiv,
        Fintype.sum_prod_type, Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjm : (finProdFinEquiv ((0 : Fin 1), j)).modNat = j :=
        (Prod.ext_iff.mp (finProdFinEquiv.left_inv (0, j))).2
      rw [rkrlsComposedTableau_weights_apply, hjm, Nat.cast_one, div_one,
        elemWeight_rkrlsComposedTableau_one, hjm]
  simp only [isOrder_iff, htw]

private lemma norm_explicitStep_sub_self_sub_le {s : ℕ} (T : ButcherTableau s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) {h : ℝ}
    (hh : |h| ≤ h₀) (u v : E) :
    ‖(T.explicitStep f h u - u) - (T.explicitStep f h v - v)‖ ≤
      |h| * (T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1)) * ‖u - v‖ := by
  rw [explicitStep_eq_add_smul, explicitStep_eq_add_smul, add_sub_cancel_left,
    add_sub_cancel_left, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs]
  have hRn := T.rowSumNorm_nonneg
  have hTL : 0 ≤ T.rowSumNorm * L := mul_nonneg hRn hL
  have hα_nn : 0 ≤ 1 + |h| * T.rowSumNorm * L :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (abs_nonneg h) hRn) hL)
  have hα_le : 1 + |h| * T.rowSumNorm * L ≤ 1 + h₀ * T.rowSumNorm * L := by
    rw [mul_assoc |h|, mul_assoc h₀]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hTL)
  have h1 : 1 ≤ 1 + h₀ * T.rowSumNorm * L := by linarith [mul_nonneg hh₀ hTL]
  have hsum : ‖∑ i : Fin s, (T.weights i • f (T.explicitStages f h u i) -
        T.weights i • f (T.explicitStages f h v i))‖ ≤
      T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1) * ‖u - v‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc ∑ i : Fin s, |T.weights i| *
            ‖f (T.explicitStages f h u i) - f (T.explicitStages f h v i)‖
        ≤ ∑ i : Fin s, |T.weights i| *
            (L * ((1 + h₀ * T.rowSumNorm * L) ^ (s - 1) * ‖u - v‖)) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
          refine (T.norm_explicitStages_sub_le hL hf h u v i).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (pow_le_pow_left₀ hα_nn hα_le i.1).trans
            (pow_le_pow_right₀ h1 (Nat.le_pred_of_lt i.2))
      _ = T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1) * ‖u - v‖ := by
          rw [← Finset.sum_mul, weightNorm_def]; ring
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)).trans_eq (by ring)

private lemma norm_explicitStep_sub_le {s : ℕ} (T : ButcherTableau s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) {h : ℝ}
    (hh : |h| ≤ h₀) (u v : E) :
    ‖T.explicitStep f h u - T.explicitStep f h v‖ ≤
      (1 + |h| * (T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1))) * ‖u - v‖ := by
  have hsp : T.explicitStep f h u - T.explicitStep f h v =
      (u - v) + ((T.explicitStep f h u - u) - (T.explicitStep f h v - v)) := by abel
  have htri := hsp ▸ norm_add_le (u - v) ((T.explicitStep f h u - u) - (T.explicitStep f h v - v))
  linarith [norm_explicitStep_sub_self_sub_le T hL hf hh₀ hh u v]

private lemma length_le_sum_order : ∀ cs : List ButcherTree, cs.length ≤ (cs.map order).sum
  | [] => by simp
  | c :: cs => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := order_pos c
    have := length_le_sum_order cs
    omega

private lemma norm_elemDiff_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {y : E} {N : ℕ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ m ≤ N, ‖iteratedFDeriv ℝ m f y‖ ≤ M) :
    ∀ τ : ButcherTree, τ.order ≤ N + 1 → ‖elemDiff f τ y‖ ≤ M ^ τ.order
  | .node cs, hord => by
    rw [elemDiff_node, order_node]
    have hsum_le : (cs.map order).sum ≤ N := by rw [order_node] at hord; omega
    refine ((iteratedFDeriv ℝ cs.length f y).le_opNorm _).trans ?_
    have hprod : (∏ i : Fin cs.length, ‖elemDiff f cs[i] y‖) ≤
        ∏ i : Fin cs.length, M ^ cs[i].order :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        norm_elemDiff_le_of_bound hM_nn hM cs[i] (((List.le_sum_of_mem
          (List.mem_map_of_mem (List.getElem_mem i.isLt))).trans hsum_le).trans (Nat.le_succ N))
    have hpow : (∏ i : Fin cs.length, M ^ cs[i].order) = M ^ (cs.map order).sum := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [← List.sum_ofFn]
      simp [List.ofFn_getElem_eq_map]
    exact (mul_le_mul (hM cs.length ((length_le_sum_order cs).trans hsum_le)) hprod
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM_nn).trans_eq (by rw [hpow, pow_add, pow_one])
termination_by τ => sizeOf τ
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  have hspec : sizeOf (ButcherTree.node cs) = 1 + sizeOf cs := by simp
  simp only [Fin.getElem_fin] at *; omega

/-- Uniform Lipschitz bound on `ButcherTree.elemDiff f τ` over `Metric.closedBall x₀ R` in any
real normed space `E`, assuming `ContDiff ℝ (N + 1) f` and uniform derivative bounds up to `N + 1`
on `Metric.closedBall x₀ R`. -/
theorem norm_elemDiff_sub_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {N : ℕ} (hf_cd : ContDiff ℝ (N + 1) f) {x₀ : E} {R M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ m ≤ N + 1, ∀ z ∈ Metric.closedBall x₀ R, ‖iteratedFDeriv ℝ m f z‖ ≤ M) :
    ∀ τ : ButcherTree, τ.order ≤ N + 1 → ∃ L ≥ 0,
      ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
        ‖elemDiff f τ u - elemDiff f τ v‖ ≤ L * ‖u - v‖
  | .node cs, hord => by
    have hsum_le : (cs.map order).sum ≤ N := by rw [order_node] at hord; omega
    have hm : cs.length ≤ N := (length_le_sum_order cs).trans hsum_le
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ cs.length f) :=
      hf_cd.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_of_le hm)
    have hlip_deriv : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
        ‖iteratedFDeriv ℝ cs.length f u - iteratedFDeriv ℝ cs.length f v‖ ≤ M * ‖u - v‖ :=
      fun u hu v hv ↦ (convex_closedBall x₀ R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hdiff z) (fun z hz ↦ by
          rw [norm_fderiv_iteratedFDeriv]
          exact hM (cs.length + 1) (Nat.succ_le_succ hm) z hz) hv hu
    have hsub : ∀ i : Fin cs.length, ∃ L ≥ 0,
        ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
          ‖elemDiff f cs[i] u - elemDiff f cs[i] v‖ ≤ L * ‖u - v‖ := fun i ↦
      norm_elemDiff_sub_le_of_bound hf_cd hM_nn hM cs[i]
        (((List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem i.isLt))).trans
          hsum_le).trans (Nat.le_succ N))
    choose Ls hLs_nn hLs using hsub
    let B : ℝ := max M 1
    have hB1 : 1 ≤ B := le_max_right _ _
    have hBM : M ≤ B := le_max_left _ _
    have hbd_child : ∀ z ∈ Metric.closedBall x₀ R, ∀ i : Fin cs.length,
        ‖elemDiff f cs[i] z‖ ≤ B ^ (N + 1) := fun z hz i ↦ by
      have hc_le : cs[i].order ≤ N + 1 :=
        ((List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem i.isLt))).trans
          hsum_le).trans (Nat.le_succ N)
      refine (norm_elemDiff_le_of_bound hM_nn (fun m hm' ↦
        hM m (hm'.trans (Nat.le_succ N)) z hz) cs[i] hc_le).trans ?_
      exact (pow_le_pow_left₀ hM_nn hBM _).trans (pow_le_pow_right₀ hB1 hc_le)
    let Lsum : ℝ := ∑ i : Fin cs.length, Ls i
    have hLsum_nn : 0 ≤ Lsum := Finset.sum_nonneg fun i _ ↦ hLs_nn i
    refine ⟨M * (B ^ (N + 1)) ^ cs.length +
        M * cs.length * (B ^ (N + 1)) ^ (cs.length - 1) * Lsum, by positivity,
      fun u hu v hv ↦ ?_⟩
    let gu : Fin cs.length → E := fun i ↦ elemDiff f cs[i] u
    let gv : Fin cs.length → E := fun i ↦ elemDiff f cs[i] v
    have hgu : ‖gu‖ ≤ B ^ (N + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).mpr (hbd_child u hu)
    have hgv : ‖gv‖ ≤ B ^ (N + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).mpr (hbd_child v hv)
    have hgdiff : ‖gu - gv‖ ≤ Lsum * ‖u - v‖ :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg hLsum_nn (norm_nonneg _))).mpr fun i ↦
        (hLs i u hu v hv).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ hLs_nn j) (Finset.mem_univ i)) (norm_nonneg _))
    have hsp : elemDiff f (.node cs) u - elemDiff f (.node cs) v =
        (iteratedFDeriv ℝ cs.length f u - iteratedFDeriv ℝ cs.length f v) gu +
          (iteratedFDeriv ℝ cs.length f v gu - iteratedFDeriv ℝ cs.length f v gv) := by
      rw [elemDiff_node, elemDiff_node]
      change iteratedFDeriv ℝ cs.length f u gu - iteratedFDeriv ℝ cs.length f v gv = _
      rw [sub_apply]
      abel
    have h1 : ‖(iteratedFDeriv ℝ cs.length f u - iteratedFDeriv ℝ cs.length f v) gu‖ ≤
        M * (B ^ (N + 1)) ^ cs.length * ‖u - v‖ := by
      refine ((iteratedFDeriv ℝ cs.length f u - iteratedFDeriv ℝ cs.length f v).le_opNorm gu).trans
        ?_
      have hprod : (∏ i : Fin cs.length, ‖gu i‖) ≤ (B ^ (N + 1)) ^ cs.length := by
        calc ∏ i : Fin cs.length, ‖gu i‖ ≤ ∏ _i : Fin cs.length, B ^ (N + 1) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hbd_child u hu i
          _ = (B ^ (N + 1)) ^ cs.length := by simp
      exact (mul_le_mul (hlip_deriv u hu v hv) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (mul_nonneg hM_nn (norm_nonneg _))).trans_eq (by ring)
    have h2 : ‖iteratedFDeriv ℝ cs.length f v gu - iteratedFDeriv ℝ cs.length f v gv‖ ≤
        M * cs.length * (B ^ (N + 1)) ^ (cs.length - 1) * Lsum * ‖u - v‖ := by
      refine ((iteratedFDeriv ℝ cs.length f v).norm_image_sub_le gu gv).trans ?_
      simp only [Fintype.card_fin]
      have hm_le : ‖iteratedFDeriv ℝ cs.length f v‖ ≤ M :=
        hM cs.length (hm.trans (Nat.le_succ N)) v hv
      have hmax : max ‖gu‖ ‖gv‖ ≤ B ^ (N + 1) := max_le hgu hgv
      calc ‖iteratedFDeriv ℝ cs.length f v‖ * (cs.length : ℝ) *
              (max ‖gu‖ ‖gv‖) ^ (cs.length - 1) * ‖gu - gv‖
          ≤ M * (cs.length : ℝ) * (B ^ (N + 1)) ^ (cs.length - 1) * (Lsum * ‖u - v‖) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg _))
              (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax _) (by positivity)
              (by positivity)) hgdiff (norm_nonneg _) (by positivity)
        _ = M * cs.length * (B ^ (N + 1)) ^ (cs.length - 1) * Lsum * ‖u - v‖ := by ring
    exact (hsp ▸ norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
termination_by τ => sizeOf τ
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  have hspec : sizeOf (ButcherTree.node cs) = 1 + sizeOf cs := by simp
  simp only [Fin.getElem_fin] at *; omega

/-- Uniform Lipschitz bound on arbitrary weighted B-series sums `y + ∑ τ ∈ treesUpToOrder p, ...`
over `Metric.closedBall x₀ R` in any real normed space `E`. -/
theorem bSeriesSum_lipschitzOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : ButcherTree → ℝ) {f : E → E} {p : ℕ} (hf_cd : ContDiff ℝ (p + 1) f)
    {x₀ : E} {R M h₀ : ℝ} (hM_nn : 0 ≤ M) (hh₀ : 0 ≤ h₀)
    (hM : ∀ m ≤ p + 1, ∀ z ∈ Metric.closedBall x₀ R, ‖iteratedFDeriv ℝ m f z‖ ≤ M) :
    ∃ L ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
        ‖(u + ∑ τ ∈ treesUpToOrder p, (coeff τ * h ^ τ.order) • elemDiff f τ u) -
          (v + ∑ τ ∈ treesUpToOrder p, (coeff τ * h ^ τ.order) • elemDiff f τ v)‖ ≤
          L * ‖u - v‖ := by
  classical
  have heach : ∀ τ ∈ treesUpToOrder p, ∃ L ≥ 0,
      ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
        ‖elemDiff f τ u - elemDiff f τ v‖ ≤ L * ‖u - v‖ := fun τ hτ ↦
    norm_elemDiff_sub_le_of_bound hf_cd hM_nn hM τ
      ((mem_treesUpToOrder_iff.mp hτ).trans (Nat.le_succ p))
  choose Ls hLs_nn hLs using fun τ : {t // t ∈ treesUpToOrder p} ↦ heach τ.1 τ.2
  let L_sum : ℝ := ∑ τ : {t // t ∈ treesUpToOrder p}, |coeff τ.1| * h₀ ^ τ.1.order * Ls τ
  refine ⟨1 + L_sum, add_nonneg zero_le_one (Finset.sum_nonneg fun τ _ ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hh₀ _)) (hLs_nn τ)), fun h hh u hu v hv ↦ ?_⟩
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hsum_le : ‖∑ τ ∈ treesUpToOrder p,
        ((coeff τ * h ^ τ.order) • elemDiff f τ u -
          (coeff τ * h ^ τ.order) • elemDiff f τ v)‖ ≤ L_sum * ‖u - v‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_attach (treesUpToOrder p) (fun τ ↦
      ‖(coeff τ * h ^ τ.order) • elemDiff f τ u - (coeff τ * h ^ τ.order) • elemDiff f τ v‖)]
    dsimp only [L_sum]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
    have hc_le : |coeff τ.1| * |h| ^ τ.1.order ≤ |coeff τ.1| * h₀ ^ τ.1.order :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg h) hh _) (abs_nonneg _)
    exact (mul_le_mul hc_le (hLs τ u hu v hv) (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (pow_nonneg hh₀ _))).trans_eq (by ring)
  exact (norm_add_le _ _).trans (by linarith)

/-- Pointwise local uniform bound on `iteratedFDeriv ℝ m f` (`m ≤ n`) on a closed ball around
`y₀` in any real normed space `E`. -/
theorem exists_local_bound_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {n : ℕ} (hf : ContDiff ℝ n f) (y₀ : E) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ m ≤ n, ∀ z ∈ Metric.closedBall y₀ δ,
      ‖iteratedFDeriv ℝ m f z‖ ≤ M := by
  have hs : ∀ m : ℕ, m ≤ n → ∃ δ > 0, ∃ M ≥ 0, ∀ z ∈ Metric.closedBall y₀ δ,
      ‖iteratedFDeriv ℝ m f z‖ ≤ M := fun m hm ↦ by
    obtain ⟨δ, hδ, hδ_le⟩ := Metric.continuousAt_iff.mp
      ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm)).continuousAt.norm) 1 zero_lt_one
    refine ⟨δ / 2, half_pos hδ, ‖iteratedFDeriv ℝ m f y₀‖ + 1, by positivity, fun z hz ↦ ?_⟩
    have hd := hδ_le ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hδ))
    rw [Real.dist_eq, abs_lt] at hd; linarith
  choose δs hδs Ms hMs_nn hMs_bd using fun m : Fin (n + 1) ↦ hs m.1 (Nat.lt_succ_iff.mp m.2)
  let δ : ℝ := (Finset.univ.image δs).min' ⟨δs 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨δ, (Finset.lt_min'_iff _ _).mpr fun r hr ↦
      by rcases Finset.mem_image.mp hr with ⟨m, _, rfl⟩; exact hδs m,
    ∑ m : Fin (n + 1), Ms m, Finset.sum_nonneg fun m _ ↦ hMs_nn m, fun m hm z hz ↦ ?_⟩
  let mf : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  exact (hMs_bd mf z (Metric.closedBall_subset_closedBall
    (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ mf))) hz)).trans
    (Finset.single_le_sum (fun i _ ↦ hMs_nn i) (Finset.mem_univ mf))

/-- Compact-neighborhood uniform bound on `iteratedFDeriv ℝ m f` (`m ≤ n`) over a nonempty compact
subset `S` of any real normed space `E`. -/
theorem exists_local_bound_iteratedFDeriv_on_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {n : ℕ} (hf : ContDiff ℝ n f) {S : Set E}
    (hS : IsCompact S) (hSne : S.Nonempty) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ x ∈ S, ∀ m ≤ n, ∀ z ∈ Metric.closedBall x δ,
      ‖iteratedFDeriv ℝ m f z‖ ≤ M := by
  classical
  have hpt : ∀ x : E, ∃ δ > 0, ∃ M ≥ 0, ∀ m ≤ n, ∀ z ∈ Metric.closedBall x δ,
      ‖iteratedFDeriv ℝ m f z‖ ≤ M := fun x ↦ exists_local_bound_iteratedFDeriv hf x
  choose δx hδx Mx hMx_nn hMx using hpt
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun x : S ↦ Metric.ball x.1 (δx x.1 / 2))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hδx x))⟩
  have hFne : F.Nonempty := by
    by_contra hFe
    rw [Finset.not_nonempty_iff_eq_empty] at hFe
    obtain ⟨x₀, hx₀⟩ := hSne
    have hx' := hF hx₀
    simp [hFe] at hx'
  let δ : ℝ := F.inf' hFne (fun x ↦ δx x.1 / 2)
  let M : ℝ := F.sup' hFne (fun x ↦ Mx x.1)
  refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun x _ ↦ half_pos (hδx x.1), M,
    (hMx_nn hFne.choose.1).trans (Finset.le_sup' (fun x : S ↦ Mx x.1) hFne.choose_spec),
    fun y hy m hm z hz ↦ ?_⟩
  have hy' := hF hy
  simp only [Set.mem_iUnion] at hy'
  obtain ⟨x, hxF, hyx⟩ := hy'
  have hzx : z ∈ Metric.closedBall x.1 (δx x.1) := by
    rw [Metric.mem_closedBall] at hz ⊢
    rw [Metric.mem_ball] at hyx
    have hδ_le : δ ≤ δx x.1 / 2 := Finset.inf'_le (fun w : S ↦ δx w.1 / 2) hxF
    exact (dist_triangle z y x.1).trans (by linarith)
  exact (hMx x.1 m hm z hzx).trans (Finset.le_sup' (fun w : S ↦ Mx w.1) hxF)

/-- Right-hand monotonicity of `gronwallEnvelope Λ` for `0 ≤ Λ`. -/
theorem gronwallEnvelope_mono_right {Λ t₁ t₂ : ℝ} (hΛ : 0 ≤ Λ) (h : t₁ ≤ t₂) :
    gronwallEnvelope Λ t₁ ≤ gronwallEnvelope Λ t₂ := by
  rcases hΛ.eq_or_lt with rfl | hΛp
  · simpa using h
  · rw [gronwallEnvelope_of_ne_zero hΛp.ne', gronwallEnvelope_of_ne_zero hΛp.ne']
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hΛ)) 1) hΛ

/-- Stage deviation bound `‖T.explicitStages f h y i - y‖` for globally `K`-Lipschitz `f`. -/
theorem explicitStages_sub_self_le_of_lipschitz {s : ℕ} (T : ButcherTableau s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {y : E} (hfy : ‖f y‖ ≤ M₀)
    {h₀ h : ℝ} (hh₀ : 0 ≤ h₀) (hh : |h| ≤ h₀) (i : Fin s) :
    ‖T.explicitStages f h y i - y‖ ≤ |h| * (T.rowSumNorm * M₀) *
      (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ i.1 := by
  have hRn := T.rowSumNorm_nonneg
  have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
  let α : ℝ := h₀ * T.rowSumNorm * (K : ℝ)
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg hh₀ hRn) hKn
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      ‖T.explicitStages f h y m - y‖ ≤ |h| * (T.rowSumNorm * M₀) * (1 + α) ^ m.1 from
    hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
    · rw [explicitStages_apply]
      have hz : (∑ j : Fin s, if j.1 < m.1 then T.matrix m j •
          f (T.explicitStages f h y j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
      rw [hz, smul_zero, add_sub_cancel_left, norm_zero, hm0, pow_zero, mul_one]; positivity
    · rw [explicitStages_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hterm : ∀ j : Fin s, ‖if j.1 < m.1 then
            T.matrix m j • f (T.explicitStages f h y j) else 0‖ ≤
          |T.matrix m j| * (M₀ + (K : ℝ) * (|h| * (T.rowSumNorm * M₀) * (1 + α) ^ (m.1 - 1))) :=
        fun j ↦ by
          by_cases hj : j.1 < m.1
          · rw [ite_eq_left hj, norm_smul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hfl : ‖f (T.explicitStages f h y j)‖ ≤
                ‖f y‖ + (K : ℝ) * ‖T.explicitStages f h y j - y‖ := by
              have hsp : f (T.explicitStages f h y j) =
                  f y + (f (T.explicitStages f h y j) - f y) := by abel
              have hfd : ‖f (T.explicitStages f h y j) - f y‖ ≤
                  (K : ℝ) * ‖T.explicitStages f h y j - y‖ := by
                simpa [dist_eq_norm] using hf.dist_le_mul _ _
              exact (hsp ▸ norm_add_le _ _).trans (add_le_add le_rfl hfd)
            have hpow : (1 + α) ^ j.1 ≤ (1 + α) ^ (m.1 - 1) :=
              pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt hj)
            have hij := ih j.1 (hm ▸ hj) j rfl
            calc ‖f (T.explicitStages f h y j)‖
                ≤ M₀ + (K : ℝ) * (|h| * (T.rowSumNorm * M₀) * (1 + α) ^ j.1) :=
                  hfl.trans (add_le_add hfy (mul_le_mul_of_nonneg_left hij hKn))
              _ ≤ M₀ + (K : ℝ) * (|h| * (T.rowSumNorm * M₀) * (1 + α) ^ (m.1 - 1)) :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow
                    (by positivity)) hKn)
          · rw [ite_eq_right hj, norm_zero]; positivity
      have hsum : ‖∑ j : Fin s, if j.1 < m.1 then T.matrix m j •
            f (T.explicitStages f h y j) else 0‖ ≤
          T.rowSumNorm * (M₀ + (K : ℝ) * (|h| * (T.rowSumNorm * M₀) * (1 + α) ^ (m.1 - 1))) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans (by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm m) (by positivity)))
      have hm_succ : (1 + α) ^ m.1 = (1 + α) ^ (m.1 - 1) * (1 + α) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      have hmul : M₀ ≤ M₀ * (1 + α) ^ (m.1 - 1) :=
        le_mul_of_one_le_right hM₀ (one_le_pow₀ (by linarith))
      have hmul' : |h| * (T.rowSumNorm * M₀) ≤ |h| * (T.rowSumNorm * M₀) * (1 + α) ^ (m.1 - 1) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul hRn) (abs_nonneg h)).trans_eq
          (by ring)
      have h2 : |h| * T.rowSumNorm * (K : ℝ) * (|h| * (T.rowSumNorm * M₀) * (1 + α) ^ (m.1 - 1)) ≤
          α * (|h| * (T.rowSumNorm * M₀) * (1 + α) ^ (m.1 - 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh hRn) hKn) (by positivity)
      calc |h| * ‖∑ j : Fin s, if j.1 < m.1 then
              T.matrix m j • f (T.explicitStages f h y j) else 0‖
          ≤ |h| * (T.rowSumNorm * (M₀ + (K : ℝ) * (|h| * (T.rowSumNorm * M₀) *
              (1 + α) ^ (m.1 - 1)))) := mul_le_mul_of_nonneg_left hsum (abs_nonneg h)
        _ = |h| * (T.rowSumNorm * M₀) + |h| * T.rowSumNorm * (K : ℝ) *
              (|h| * (T.rowSumNorm * M₀) * (1 + α) ^ (m.1 - 1)) := by ring
        _ ≤ |h| * (T.rowSumNorm * M₀) * (1 + α) ^ (m.1 - 1) +
              α * (|h| * (T.rowSumNorm * M₀) * (1 + α) ^ (m.1 - 1)) := add_le_add hmul' h2
        _ = |h| * (T.rowSumNorm * M₀) * (1 + α) ^ m.1 := by rw [hm_succ]; ring

/-- Product-space Lipschitz stability `(1 + h * Λ)` of `rkrlsStep T f h` on `E × E` for
`h ∈ Set.Ioc 0 h₀`. -/
theorem norm_rkrlsStep_sub_le {s : ℕ} (T : ButcherTableau s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) {h₀ h : ℝ} (hh : h ∈ Set.Ioc 0 h₀) (p₁ p₂ : E × E) :
    let Λ : ℝ := max T.weightNorm T.rowSumNorm * (K : ℝ) *
      (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
    ‖rkrlsStep T f h p₁ - rkrlsStep T f h p₂‖ ≤ (1 + h * Λ) * ‖p₁ - p₂‖ := by
  intro Λ
  have hRn := T.rowSumNorm_nonneg
  have hWn := T.weightNorm_nonneg
  have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
  have hh_nn : 0 ≤ h := hh.1.le
  have hh₀_nn : 0 ≤ h₀ := hh_nn.trans hh.2
  have hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ by
    simpa [dist_eq_norm] using hf.dist_le_mul u v
  have h1 := norm_rkrlsStep_fst_sub_le T K.coe_nonneg hf_lip h p₁ p₂
  have h2 := norm_rkrlsStep_snd_sub_le T K.coe_nonneg hf_lip h p₁ p₂
  have hpow : (1 + |h| * T.rowSumNorm * (K : ℝ)) ^ (s - 1) ≤
      (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) := by
    rw [abs_of_pos hh.1]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right hh.2 (mul_nonneg hRn hKn)]) _
  have hpow_nn : 0 ≤ (1 + h * T.rowSumNorm * (K : ℝ)) ^ (s - 1) := by positivity
  have hpow₀_nn : 0 ≤ (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) := by positivity
  have hfac1 : 1 + |h| * T.weightNorm * (K : ℝ) * (1 + |h| * T.rowSumNorm * (K : ℝ)) ^ (s - 1) ≤
      1 + h * Λ := by
    rw [abs_of_pos hh.1]
    have hm : h * T.weightNorm * (K : ℝ) * (1 + h * T.rowSumNorm * (K : ℝ)) ^ (s - 1) ≤
        h * Λ := by
      dsimp only [Λ]
      calc h * T.weightNorm * (K : ℝ) * (1 + h * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
          ≤ h * max T.weightNorm T.rowSumNorm * (K : ℝ) *
              (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (le_max_left _ _) hh_nn) hKn) (by rwa [abs_of_pos hh.1] at hpow)
              hpow_nn (by positivity)
        _ = h * (max T.weightNorm T.rowSumNorm * (K : ℝ) *
              (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1)) := by ring
    linarith
  have hfac2 : 1 + |h| * T.rowSumNorm * (K : ℝ) * (1 + |h| * T.rowSumNorm * (K : ℝ)) ^ (s - 1) ≤
      1 + h * Λ := by
    rw [abs_of_pos hh.1]
    have hm : h * T.rowSumNorm * (K : ℝ) * (1 + h * T.rowSumNorm * (K : ℝ)) ^ (s - 1) ≤
        h * Λ := by
      dsimp only [Λ]
      calc h * T.rowSumNorm * (K : ℝ) * (1 + h * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
          ≤ h * max T.weightNorm T.rowSumNorm * (K : ℝ) *
              (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (le_max_right _ _) hh_nn) hKn) (by rwa [abs_of_pos hh.1] at hpow)
              hpow_nn (by positivity)
        _ = h * (max T.weightNorm T.rowSumNorm * (K : ℝ) *
              (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1)) := by ring
    linarith
  rw [Prod.norm_def]
  exact max_le (h1.trans (mul_le_mul_of_nonneg_right hfac1 (norm_nonneg _)))
    (h2.trans (mul_le_mul_of_nonneg_right hfac2 (norm_nonneg _)))

end AnalyticHelpers

/-! ### Standard Composed-Method Local-Order Equivalence -/

section ComposedAnalyticOrder

private lemma explicitStep_iterate_sub_flow_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {s : ℕ} (T : ButcherTableau s) (hT : T.IsExplicit) {p : ℕ} (hord : T.IsOrder p)
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ (p + 1) f)
    (y₀ : E) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C ≥ 0, ∀ H : ℝ, |H| ≤ 1 →
      ‖(T.explicitStep f (H / n))^[n] y₀ - TauCeti.flowOfLipschitz f hf H y₀‖ ≤
        C * |H| ^ (p + 1) := by
  let y : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz f hf t y₀
  have hy_cont : Continuous y := (TauCeti.flowOfLipschitz f hf).continuous continuous_id
    continuous_const
  obtain ⟨M_r, hM_r⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hy_cont.sub continuous_const).norm.continuousOn
  let R : ℝ := max M_r 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hy_mem : ∀ t ∈ Set.Icc (-1 : ℝ) 1, y t ∈ Metric.closedBall y₀ R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hmt : ‖y t - y₀‖ ≤ M_r := by
      simpa only [Real.norm_eq_abs, abs_norm, Pi.sub_apply] using hM_r t ht
    exact hmt.trans (le_max_left _ _)
  obtain ⟨C_loc, hCloc_nn, hC_loc⟩ :=
    T.exists_norm_explicitStep_sub_flowOfLipschitz_le_of_isOrder hT hord hf hf_cd y₀ hR_nn
      zero_lt_one
  have hWn := T.weightNorm_nonneg
  have hRn := T.rowSumNorm_nonneg
  have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
  let Λ : ℝ := T.weightNorm * (K : ℝ) * (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  let M_step : ℝ := 1 + Λ
  have hM_nn : 0 ≤ M_step := by dsimp only [M_step]; positivity
  have hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ by
    simpa [dist_eq_norm] using hf.dist_le_mul u v
  have hind : ∀ m ≤ n, ∀ h : ℝ, (n : ℝ) * |h| ≤ 1 →
      ‖(T.explicitStep f h)^[m] y₀ - y (m * h)‖ ≤
        C_loc * |h| ^ (p + 1) * ∑ j ∈ Finset.range m, M_step ^ j := by
    intro m
    induction m with
    | zero => intro _ _ _; simp [y]
    | succ m ih =>
      intro hmn h hh
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hh1 : |h| ≤ 1 := le_trans (le_mul_of_one_le_left (abs_nonneg h) hn1) hh
      have hmh_le : |((m : ℝ) * h)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_succ_le hmn))
          (abs_nonneg h)).trans hh
      have hmh_mem : (m : ℝ) * h ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hmh_le
      have hy_eq : y (((m : ℕ) + 1 : ℕ) * h) = TauCeti.flowOfLipschitz f hf h (y (m * h)) := by
        dsimp only [y]
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((m : ℝ) * h) h, Flow.map_add]
      have hstab := norm_explicitStep_sub_le T K.coe_nonneg hf_lip zero_le_one hh1
        ((T.explicitStep f h)^[m] y₀) (y (m * h))
      have hstep_le : (1 + |h| * Λ) ≤ M_step := by
        dsimp only [M_step, Λ]
        linarith [mul_le_mul_of_nonneg_right hh1 hΛ_nn]
      have hstab' : ‖T.explicitStep f h ((T.explicitStep f h)^[m] y₀) -
          T.explicitStep f h (y (m * h))‖ ≤ M_step * ‖(T.explicitStep f h)^[m] y₀ - y (m * h)‖ :=
        hstab.trans (mul_le_mul_of_nonneg_right hstep_le (norm_nonneg _))
      have hloc := hC_loc (y (m * h)) (hy_mem _ hmh_mem) h hh1
      have hsp : (T.explicitStep f h)^[m + 1] y₀ - y (((m + 1 : ℕ) : ℝ) * h) =
          (T.explicitStep f h ((T.explicitStep f h)^[m] y₀) - T.explicitStep f h (y (m * h))) +
            (T.explicitStep f h (y (m * h)) - TauCeti.flowOfLipschitz f hf h (y (m * h))) := by
        rw [Function.iterate_succ_apply', hy_eq]; abel
      calc ‖(T.explicitStep f h)^[m + 1] y₀ - y (((m + 1 : ℕ) : ℝ) * h)‖
          ≤ ‖T.explicitStep f h ((T.explicitStep f h)^[m] y₀) -
              T.explicitStep f h (y (m * h))‖ +
            ‖T.explicitStep f h (y (m * h)) - TauCeti.flowOfLipschitz f hf h (y (m * h))‖ :=
              hsp ▸ norm_add_le _ _
        _ ≤ M_step * (C_loc * |h| ^ (p + 1) * ∑ j ∈ Finset.range m, M_step ^ j) +
              C_loc * |h| ^ (p + 1) :=
            add_le_add (hstab'.trans (mul_le_mul_of_nonneg_left
              (ih (Nat.le_of_succ_le hmn) h hh) hM_nn)) hloc
        _ = C_loc * |h| ^ (p + 1) * ∑ j ∈ Finset.range (m + 1), M_step ^ j := by
            rw [Finset.sum_range_succ']; simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]; ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, M_step ^ j :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hM_nn _
  refine ⟨C_loc * (∑ j ∈ Finset.range n, M_step ^ j) / (n : ℝ) ^ (p + 1), by positivity,
    fun H hH ↦ ?_⟩
  have hnh_le : (n : ℝ) * |H / n| ≤ 1 := by
    rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n), mul_div_cancel₀ _ hn0]
    exact hH
  have hbd := hind n le_rfl (H / n) hnh_le
  rw [mul_div_cancel₀ _ hn0] at hbd
  refine hbd.trans_eq ?_
  rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n), div_pow]
  ring

/-- **Forward composed-method local order**: if `T` is explicit and has analytic local order `p`,
then `composedTableau T n` has analytic local order `p` for every `1 ≤ n`. -/
theorem IsAnalyticLocalOrder.composedTableau {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    {n p : ℕ} (hn : 1 ≤ n) (hord : T.IsAnalyticLocalOrder p) :
    (composedTableau T n).IsAnalyticLocalOrder p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ((isOrder_zero_iff _).mpr trivial).isAnalyticLocalOrder (isExplicit_composedTableau hT n)
  · have hTord : T.IsOrder p := hord.isOrder hT
    have hs : 0 < s := pos_stages_of_isOrder_one (hTord.mono hp)
    intro d f K hf hf_cd y₀
    obtain ⟨C, hC_nn, hbd⟩ := explicitStep_iterate_sub_flow_le T hT hTord hf
      (hf_cd.of_le (by exact_mod_cast le_top)) y₀ hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨C, hC_nn, 1, zero_lt_one, fun H hH ↦ ?_⟩
    have hH' := hbd H hH
    rwa [← explicitStep_composedTableau_eq_iterate hT hs hn f (H / n) y₀,
      mul_div_cancel₀ _ hn0] at hH'

private lemma of_composedTableau_step {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    (hs : 0 < s) {n k : ℕ} (hn : 1 ≤ n) (hk : T.IsOrder k)
    (hcomp : (composedTableau T n).IsAnalyticLocalOrder (k + 1)) :
    T.IsAnalyticLocalOrder (k + 1) := by
  intro d f K hf hf_cd y₀
  have hf_lip : ∀ u v : EuclideanSpace ℝ (Fin d), ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ :=
    fun u v ↦ by simpa [dist_eq_norm] using hf.dist_le_mul u v
  let φ := TauCeti.flowOfLipschitz f hf
  let y : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ φ t y₀
  have hy_cont : Continuous y := (TauCeti.flowOfLipschitz f hf).continuous continuous_id
    continuous_const
  obtain ⟨M_r, hM_r⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hy_cont.sub continuous_const).norm.continuousOn
  let R : ℝ := max M_r 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hy_mem : ∀ t ∈ Set.Icc (-1 : ℝ) 1, y t ∈ Metric.closedBall y₀ R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hmt : ‖y t - y₀‖ ≤ M_r := by
      simpa only [Real.norm_eq_abs, abs_norm, Pi.sub_apply] using hM_r t ht
    exact hmt.trans (le_max_left _ _)
  let Δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
    ∑ τ ∈ (treesOfOrder (k + 1)).toFinset,
      (τ.ordCoeff * (T.treeWeight τ - 1 / (τ.density : ℝ))) • elemDiff f τ z
  have hB_eq : ∀ h z, T.bSeriesStepSum f (k + 1) h z - exactBSeriesSum f (k + 1) h z =
      h ^ (k + 1) • Δ z := fun h z ↦ by
    rw [bSeriesStepSum_apply, exactBSeriesSum_apply, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    have hkill : ∀ τ ∈ treesUpToOrder (k + 1),
        (τ.ordCoeff * T.treeWeight τ * h ^ τ.order) • elemDiff f τ z -
          (τ.ordCoeff / (τ.density : ℝ) * h ^ τ.order) • elemDiff f τ z =
        if τ.order = k + 1 then
          h ^ (k + 1) • ((τ.ordCoeff * (T.treeWeight τ - 1 / (τ.density : ℝ))) • elemDiff f τ z)
        else 0 := fun τ hτ ↦ by
      rcases Nat.lt_or_eq_of_le (mem_treesUpToOrder_iff.mp hτ) with hlt | heq
      · rw [ite_eq_right hlt.ne, hk.treeWeight_eq (Nat.lt_succ_iff.mp hlt), mul_one_div, sub_self]
      · rw [ite_eq_left heq, heq, ← sub_smul, smul_smul]; congr 1; ring
    rw [Finset.sum_congr rfl hkill, ← Finset.sum_filter, Finset.smul_sum]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext τ
    simp only [Finset.mem_filter, mem_treesUpToOrder_iff, List.mem_toFinset, mem_treesOfOrder_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨le_of_eq h, h⟩⟩
  have hcd : ContDiff ℝ ((k + 1 : ℕ) + 1 : ℕ) f := hf_cd.of_le (by simp)
  obtain ⟨C_rk, hCrk_nn, hC_rk⟩ :=
    T.exists_norm_explicitStep_sub_bSeriesStepSum_le hT hcd y₀ (R := R) zero_le_one
  obtain ⟨C_fl, hCfl_nn, hC_fl⟩ :=
    ButcherTree.exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le hf hcd y₀ hR_nn zero_lt_one
  let C_rem : ℝ := C_rk + C_fl
  have hCrem_nn : 0 ≤ C_rem := add_nonneg hCrk_nn hCfl_nn
  have hlocal : ∀ z ∈ Metric.closedBall y₀ R, ∀ h : ℝ, |h| ≤ 1 →
      ‖T.explicitStep f h z - (φ h z + h ^ (k + 1) • Δ z)‖ ≤ C_rem * |h| ^ (k + 2) :=
    fun z hz h hh ↦ by
      have hsp : T.explicitStep f h z - (φ h z + h ^ (k + 1) • Δ z) =
          (T.explicitStep f h z - T.bSeriesStepSum f (k + 1) h z) -
            (φ h z - exactBSeriesSum f (k + 1) h z) := by
        rw [← hB_eq h z]; abel
      rw [hsp]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hC_rk z hz h hh) (hC_fl z hz h hh)).trans_eq (by dsimp only [C_rem]; ring))
  obtain ⟨M_f, hM_f⟩ := (isCompact_closedBall y₀ R).exists_bound_of_continuousOn
    (hf_cd.continuous.norm).continuousOn
  have hM_f_nn : 0 ≤ M_f := (norm_nonneg (f y₀)).trans
    (by simpa only [Real.norm_eq_abs, abs_norm] using hM_f y₀ (Metric.mem_closedBall_self hR_nn))
  have hm_bd : ∀ m ≤ k + 2, ∃ M ≥ 0, ∀ z ∈ Metric.closedBall y₀ R, ‖iteratedFDeriv ℝ m f z‖ ≤ M :=
    fun m _ ↦ by
      obtain ⟨M, hM⟩ := (isCompact_closedBall y₀ R).exists_bound_of_continuousOn
        ((hf_cd.continuous_iteratedFDeriv (by simp)).norm).continuousOn
      exact ⟨max M 0, le_max_right _ _, fun z hz ↦
        (by simpa only [Real.norm_eq_abs, abs_norm] using hM z hz : ‖_‖ ≤ M).trans
          (le_max_left _ _)⟩
  choose Ms hMs_nn hMs using fun m : Fin (k + 3) ↦ hm_bd m.1 (Nat.lt_succ_iff.mp m.2)
  let M_der : ℝ := ∑ m : Fin (k + 3), Ms m
  have hMder_nn : 0 ≤ M_der := Finset.sum_nonneg fun m _ ↦ hMs_nn m
  have hMder : ∀ m ≤ k + 2, ∀ z ∈ Metric.closedBall y₀ R, ‖iteratedFDeriv ℝ m f z‖ ≤ M_der :=
    fun m hm z hz ↦ (hMs ⟨m, Nat.lt_succ_of_le hm⟩ z hz).trans
      (Finset.single_le_sum (fun i _ ↦ hMs_nn i) (Finset.mem_univ _))
  have hΔ_lip_each : ∀ τ ∈ (treesOfOrder (k + 1)).toFinset, ∃ L ≥ 0,
      ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
        ‖elemDiff f τ u - elemDiff f τ v‖ ≤ L * ‖u - v‖ := fun τ hτ ↦
    norm_elemDiff_sub_le_of_bound hcd hMder_nn hMder τ
      ((le_of_eq (mem_treesOfOrder_iff.mp (List.mem_toFinset.mp hτ))).trans (Nat.le_succ (k + 1)))
  have hΔ_lip : ∃ L_Δ ≥ 0, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖Δ u - Δ v‖ ≤ L_Δ * ‖u - v‖ := by
    choose Ls hLs_nn hLs using
      fun τ : {t // t ∈ (treesOfOrder (k + 1)).toFinset} ↦ hΔ_lip_each τ.1 τ.2
    let L_Δ : ℝ := ∑ τ : {t // t ∈ (treesOfOrder (k + 1)).toFinset},
      |τ.1.ordCoeff * (T.treeWeight τ.1 - 1 / (τ.1.density : ℝ))| * Ls τ
    refine ⟨L_Δ, Finset.sum_nonneg fun τ _ ↦ mul_nonneg (abs_nonneg _) (hLs_nn τ),
      fun u hu v hv ↦ ?_⟩
    dsimp only [Δ, L_Δ]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_attach (treesOfOrder (k + 1)).toFinset (fun τ ↦
      ‖(τ.ordCoeff * (T.treeWeight τ - 1 / (τ.density : ℝ))) • elemDiff f τ u -
        (τ.ordCoeff * (T.treeWeight τ - 1 / (τ.density : ℝ))) • elemDiff f τ v‖),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLs τ u hu v hv) (abs_nonneg _)
  obtain ⟨L_Δ, hLΔ_nn, hLΔ⟩ := hΔ_lip
  have hWn := T.weightNorm_nonneg
  have hRn := T.rowSumNorm_nonneg
  have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
  let Λ : ℝ := T.weightNorm * (K : ℝ) * (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hflow_drift : ∀ m ≤ n, ∀ h : ℝ, (n : ℝ) * |h| ≤ 1 →
      ‖y (m * h) - y₀‖ ≤ (n : ℝ) * M_f * |h| := fun m hm h hh ↦ by
    have hmh_le : |(m : ℝ) * h| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (abs_nonneg h)).trans hh
    dsimp only [y]
    rw [TauCeti.flowOfLipschitz_eq_add_integral hf y₀ ((m : ℝ) * h), add_sub_cancel_left]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_f) fun τ hτ ↦ ?_).trans ?_
    · have hτ_abs : |τ| ≤ 1 := by
        rcases le_total 0 ((m : ℝ) * h) with h0 | h0
        · rw [Set.uIoc_of_le h0] at hτ
          rw [abs_of_pos hτ.1]
          exact hτ.2.trans (le_trans (le_abs_self _) hmh_le)
        · rw [Set.uIoc_of_ge h0] at hτ
          rw [abs_of_nonpos hτ.2]
          exact (neg_le_neg hτ.1.le).trans (le_trans (neg_le_abs _) hmh_le)
      have hτ_mem := hy_mem τ (abs_le.mp hτ_abs)
      simpa only [Real.norm_eq_abs, abs_norm] using hM_f (φ τ y₀) hτ_mem
    · calc M_f * |(m : ℝ) * h - 0|
          = M_f * ((m : ℝ) * |h|) := by
            rw [sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        _ ≤ M_f * ((n : ℝ) * |h|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (by exact_mod_cast hm) (abs_nonneg h)) hM_f_nn
        _ = (n : ℝ) * M_f * |h| := by ring
  have hind : ∀ m ≤ n, ∃ A ≥ 0, ∀ h : ℝ, (n : ℝ) * |h| ≤ 1 →
      ‖(T.explicitStep f h)^[m] y₀ - (y (m * h) + (m : ℝ) • h ^ (k + 1) • Δ y₀)‖ ≤
        A * |h| ^ (k + 2) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, le_rfl, fun _ _ ↦ by simp [y]⟩
    | succ m ih =>
      intro hmn
      obtain ⟨Am, hAm_nn, hAm⟩ := ih (Nat.le_of_succ_le hmn)
      refine ⟨Λ * (Am + (m : ℝ) * ‖Δ y₀‖) + Am + C_rem + L_Δ * (n : ℝ) * M_f, by positivity,
        fun h hh ↦ ?_⟩
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hh1 : |h| ≤ 1 := le_trans (le_mul_of_one_le_left (abs_nonneg h) hn1) hh
      have hmh_le : |((m : ℝ) * h)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_succ_le hmn))
          (abs_nonneg h)).trans hh
      have hmh_mem : y ((m : ℝ) * h) ∈ Metric.closedBall y₀ R := hy_mem _ (abs_le.mp hmh_le)
      let u := (T.explicitStep f h)^[m] y₀
      let v := y ((m : ℝ) * h)
      have huv_eq : u - v = (u - (v + (m : ℝ) • h ^ (k + 1) • Δ y₀)) +
          (m : ℝ) • h ^ (k + 1) • Δ y₀ := by abel
      have huv : ‖u - v‖ ≤ (Am + (m : ℝ) * ‖Δ y₀‖) * |h| ^ (k + 1) := by
        have h1 : ‖u - (v + (m : ℝ) • h ^ (k + 1) • Δ y₀)‖ ≤ Am * |h| ^ (k + 1) :=
          (hAm h hh).trans (mul_le_mul_of_nonneg_left (by
            rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg h) _) hh1) hAm_nn)
        have h2 : ‖(m : ℝ) • h ^ (k + 1) • Δ y₀‖ = (m : ℝ) * ‖Δ y₀‖ * |h| ^ (k + 1) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m),
            Real.norm_eq_abs, abs_pow]
          ring
        exact (huv_eq ▸ norm_add_le _ _).trans (by linarith)
      have hinc : ‖(T.explicitStep f h u - u) - (T.explicitStep f h v - v)‖ ≤
          Λ * (Am + (m : ℝ) * ‖Δ y₀‖) * |h| ^ (k + 2) := by
        have hst :=
          (norm_explicitStep_sub_self_sub_le T K.coe_nonneg hf_lip zero_le_one hh1 u v).trans
            (mul_le_mul_of_nonneg_left huv (mul_nonneg (abs_nonneg h) hΛ_nn))
        exact hst.trans_eq (by dsimp only [Λ]; rw [pow_succ]; ring)
      have hΔ_diff : ‖h ^ (k + 1) • Δ v - h ^ (k + 1) • Δ y₀‖ ≤
          L_Δ * (n : ℝ) * M_f * |h| ^ (k + 2) := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_pow]
        have h1 := (hLΔ v hmh_mem y₀ (Metric.mem_closedBall_self hR_nn)).trans
          (mul_le_mul_of_nonneg_left (hflow_drift m (Nat.le_of_succ_le hmn) h hh) hLΔ_nn)
        exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg h) _)).trans_eq
          (by rw [pow_succ]; ring)
      have hy_succ : y (((m + 1 : ℕ) : ℝ) * h) = φ h v := by
        dsimp only [y, v]
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((m : ℝ) * h) h, Flow.map_add]
      have hsp : (T.explicitStep f h)^[m + 1] y₀ -
            (y (((m + 1 : ℕ) : ℝ) * h) + ((m + 1 : ℕ) : ℝ) • h ^ (k + 1) • Δ y₀) =
          ((T.explicitStep f h u - u) - (T.explicitStep f h v - v)) +
            (u - (v + (m : ℝ) • h ^ (k + 1) • Δ y₀)) +
            (T.explicitStep f h v - (φ h v + h ^ (k + 1) • Δ v)) +
            (h ^ (k + 1) • Δ v - h ^ (k + 1) • Δ y₀) := by
        rw [Function.iterate_succ_apply', hy_succ, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        dsimp only [u, v]
        abel
      have htri := hsp ▸ (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      have hsum4 := add_le_add (add_le_add (add_le_add hinc (hAm h hh))
        (hlocal v hmh_mem h hh1)) hΔ_diff
      exact (htri.trans hsum4).trans_eq (by ring)
  obtain ⟨An, hAn_nn, hAn⟩ := hind n le_rfl
  obtain ⟨C_comp, hCc_nn, h_comp, hhcomp_pos, hCcomp⟩ := hcomp d f K hf hf_cd y₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let h₀ : ℝ := min (1 / (n : ℝ)) (h_comp / (n : ℝ))
  have hh₀_pos : 0 < h₀ := lt_min (div_pos zero_lt_one hn_pos) (div_pos hhcomp_pos hn_pos)
  refine ⟨C_rem + (An + C_comp * (n : ℝ) ^ (k + 2)) / (n : ℝ), by positivity, h₀, hh₀_pos,
    fun h hh ↦ ?_⟩
  have hnh1 : (n : ℝ) * |h| ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hn_pos).mp (hh.trans (min_le_left _ _))
  have hnH : |(n : ℝ) * h| ≤ h_comp := by
    rw [abs_mul, abs_of_pos hn_pos, mul_comm]
    exact (le_div_iff₀ hn_pos).mp (hh.trans (min_le_right _ _))
  have hh1 : |h| ≤ 1 := le_trans (le_mul_of_one_le_left (abs_nonneg h) (by exact_mod_cast hn)) hnh1
  have h_nstep : ‖(T.explicitStep f h)^[n] y₀ - y ((n : ℝ) * h)‖ ≤
      C_comp * (n : ℝ) ^ (k + 2) * |h| ^ (k + 2) := by
    have hbd := hCcomp ((n : ℝ) * h) hnH
    rw [explicitStep_composedTableau_eq_iterate hT hs hn f h y₀] at hbd
    refine hbd.trans ?_
    rw [abs_mul, abs_of_pos hn_pos, mul_pow]
    exact le_of_eq (by ring)
  have h_diff_Δ : ‖(n : ℝ) • h ^ (k + 1) • Δ y₀‖ ≤ (An + C_comp * (n : ℝ) ^ (k + 2)) *
      |h| ^ (k + 2) := by
    have hsp : (n : ℝ) • h ^ (k + 1) • Δ y₀ =
        ((T.explicitStep f h)^[n] y₀ - y ((n : ℝ) * h)) -
          ((T.explicitStep f h)^[n] y₀ - (y ((n : ℝ) * h) + (n : ℝ) • h ^ (k + 1) • Δ y₀)) := by
      abel
    exact (hsp ▸ norm_sub_le _ _).trans ((add_le_add h_nstep (hAn h hnh1)).trans_eq (by ring))
  have h_Δ1 : ‖h ^ (k + 1) • Δ y₀‖ ≤
      ((An + C_comp * (n : ℝ) ^ (k + 2)) / (n : ℝ)) * |h| ^ (k + 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos] at h_diff_Δ
    rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
    exact h_diff_Δ.trans_eq' (by ring)
  have hsp0 : T.explicitStep f h y₀ - φ h y₀ =
      (T.explicitStep f h y₀ - (φ h y₀ + h ^ (k + 1) • Δ y₀)) + h ^ (k + 1) • Δ y₀ := by abel
  exact (hsp0 ▸ norm_add_le _ _).trans ((add_le_add
    (hlocal y₀ (Metric.mem_closedBall_self hR_nn) h hh1) h_Δ1).trans_eq (by ring))

/-- **Converse composed-method local order**: if `T` is explicit, `1 ≤ n`, and
`composedTableau T n` has analytic local order `p`, then `T` has analytic local order `p`. -/
theorem IsAnalyticLocalOrder.of_composedTableau {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    {n p : ℕ} (hn : 1 ≤ n) (hord : (ButcherTableau.composedTableau T n).IsAnalyticLocalOrder p) :
    T.IsAnalyticLocalOrder p := by
  suffices hrec : ∀ k ≤ p, T.IsAnalyticLocalOrder k from hrec p le_rfl
  intro k
  induction k with
  | zero => intro _; exact ((isOrder_zero_iff T).mpr trivial).isAnalyticLocalOrder hT
  | succ k ih =>
    intro hkp
    have hk_ana := ih (Nat.le_of_succ_le hkp)
    have hk_ord : T.IsOrder k := hk_ana.isOrder hT
    have hcomp1 : (ButcherTableau.composedTableau T n).IsOrder 1 :=
      (hord.mono hkp |>.mono (by omega : 1 ≤ k + 1)).isOrder (isExplicit_composedTableau hT n)
    have h1T : T.IsOrder 1 := (isOrder_one_composedTableau_iff hn).mp hcomp1
    exact of_composedTableau_step hT (pos_stages_of_isOrder_one h1T) hn hk_ord
      (hord.mono hkp)

/-- Equivalence of analytic local order `p` between `composedTableau T n` (`1 ≤ n`) and `T` for
every explicit Butcher tableau `T` and arbitrary `p : ℕ`. -/
theorem isAnalyticLocalOrder_composedTableau_iff {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsExplicit) {n p : ℕ} (hn : 1 ≤ n) :
    (composedTableau T n).IsAnalyticLocalOrder p ↔ T.IsAnalyticLocalOrder p :=
  ⟨fun h ↦ IsAnalyticLocalOrder.of_composedTableau hT hn h,
    fun h ↦ IsAnalyticLocalOrder.composedTableau hT hn h⟩

end ComposedAnalyticOrder

/-! ### Analytic RKRLS Local Order and Two-Step Criteria -/

section RKRLSAnalyticLocalOrder
variable {s : ℕ}

/-- A Butcher tableau `T` has analytic RKRLS local order `p` if every `n`-step composed RKRLS
tableau `rkrlsComposedTableau T n` (`2 ≤ n`) has analytic local order `p`. -/
def IsRKRLSAnalyticLocalOrder (T : ButcherTableau s) (p : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → (rkrlsComposedTableau T n).IsAnalyticLocalOrder p

/-- Definitional unfolding of `ButcherTableau.IsRKRLSAnalyticLocalOrder`. -/
lemma isRKRLSAnalyticLocalOrder_def (T : ButcherTableau s) (p : ℕ) :
    IsRKRLSAnalyticLocalOrder T p =
      (∀ n : ℕ, 2 ≤ n → (rkrlsComposedTableau T n).IsAnalyticLocalOrder p) := rfl

/-- Characterization of `ButcherTableau.IsRKRLSAnalyticLocalOrder`. -/
@[simp, grind =] lemma isRKRLSAnalyticLocalOrder_iff {T : ButcherTableau s} {p : ℕ} :
    IsRKRLSAnalyticLocalOrder T p ↔
      ∀ n : ℕ, 2 ≤ n → (rkrlsComposedTableau T n).IsAnalyticLocalOrder p := Iff.rfl

/-- Downward monotonicity of `ButcherTableau.IsRKRLSAnalyticLocalOrder`. -/
theorem IsRKRLSAnalyticLocalOrder.mono {T : ButcherTableau s} {p q : ℕ}
    (h : IsRKRLSAnalyticLocalOrder T q) (hpq : p ≤ q) : IsRKRLSAnalyticLocalOrder T p :=
  fun n hn ↦ (h n hn).mono hpq

/-- Extracting `(rkrlsComposedTableau T n).IsAnalyticLocalOrder p` for `2 ≤ n`. -/
theorem IsRKRLSAnalyticLocalOrder.isAnalyticLocalOrder_rkrlsComposedTableau
    {T : ButcherTableau s} {p : ℕ} (h : IsRKRLSAnalyticLocalOrder T p) {n : ℕ} (hn : 2 ≤ n) :
    (rkrlsComposedTableau T n).IsAnalyticLocalOrder p := h n hn

/-- Equivalence between analytic RKRLS local order `p` and algebraic RKRLS order `p` for
explicit tableaus. -/
theorem isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder {T : ButcherTableau s} (hT : T.IsExplicit)
    (p : ℕ) : IsRKRLSAnalyticLocalOrder T p ↔ IsRKRLSOrder T p := by
  rw [isRKRLSAnalyticLocalOrder_iff, isRKRLSOrder_iff]
  exact forall₂_congr fun n _ ↦
    isAnalyticLocalOrder_iff_isOrder (isExplicit_rkrlsComposedTableau hT n) p

/-- Analytic RKRLS local order `0` holds unconditionally for every explicit Butcher tableau. -/
theorem isRKRLSAnalyticLocalOrder_zero_iff {T : ButcherTableau s} (hT : T.IsExplicit) :
    IsRKRLSAnalyticLocalOrder T 0 ↔ True := by
  rw [isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder hT, isRKRLSOrder_zero_iff]

/-- Two-step (`n = 2`) analytic sufficiency for RKRLS local order `2`. -/
theorem isRKRLSAnalyticLocalOrder_two_of_two [NeZero s] {T : ButcherTableau s}
    (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (h2 : (rkrlsComposedTableau T 2).IsAnalyticLocalOrder 2) :
    IsRKRLSAnalyticLocalOrder T 2 := by
  rw [isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder hT]
  exact isRKRLSOrder_two_of_rkrlsComposed_two hnc hcs
    ((isAnalyticLocalOrder_iff_isOrder (isExplicit_rkrlsComposedTableau hT 2) 2).mp h2)

/-- Two-step (`n = 2, 3`) analytic sufficiency for RKRLS local order `3`. -/
theorem isRKRLSAnalyticLocalOrder_three_of_two_three [NeZero s] {T : ButcherTableau s}
    (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (h2 : (rkrlsComposedTableau T 2).IsAnalyticLocalOrder 3)
    (h3 : (rkrlsComposedTableau T 3).IsAnalyticLocalOrder 3) :
    IsRKRLSAnalyticLocalOrder T 3 := by
  rw [isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder hT]
  exact isRKRLSOrder_three_of_rkrlsComposed_two_three hnc hcs
    ((isAnalyticLocalOrder_iff_isOrder (isExplicit_rkrlsComposedTableau hT 2) 3).mp h2)
    ((isAnalyticLocalOrder_iff_isOrder (isExplicit_rkrlsComposedTableau hT 3) 3).mp h3)

/-- Two-step (`n = 3, 4`) analytic sufficiency for RKRLS local order `4`. -/
theorem isRKRLSAnalyticLocalOrder_four_of_three_four [NeZero s] {T : ButcherTableau s}
    (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (h3 : (rkrlsComposedTableau T 3).IsAnalyticLocalOrder 4)
    (h4 : (rkrlsComposedTableau T 4).IsAnalyticLocalOrder 4) :
    IsRKRLSAnalyticLocalOrder T 4 := by
  rw [isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder hT]
  exact isRKRLSOrder_four_of_rkrlsComposed_three_four hnc hcs
    ((isAnalyticLocalOrder_iff_isOrder (isExplicit_rkrlsComposedTableau hT 3) 4).mp h3)
    ((isAnalyticLocalOrder_iff_isOrder (isExplicit_rkrlsComposedTableau hT 4) 4).mp h4)

end RKRLSAnalyticLocalOrder
end ButcherTableau

/-! ### Analytic RKRLS Order Witnesses -/

section AnalyticOrderWitnesses
open ButcherTableau

/-- The classical 2-stage explicit Heun tableau has analytic RKRLS local order `2`. -/
theorem heunTableau_isRKRLSAnalyticLocalOrder_two : IsRKRLSAnalyticLocalOrder heunTableau 2 :=
  (isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder heunTableau_isExplicit 2).mpr
    heunTableau_isRKRLSOrder_two

/-- The classical 2-stage explicit Heun tableau does not have analytic RKRLS local order `3`. -/
theorem not_heunTableau_isRKRLSAnalyticLocalOrder_three :
    ¬ IsRKRLSAnalyticLocalOrder heunTableau 3 := by
  rw [isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder heunTableau_isExplicit]
  exact not_heunTableau_isRKRLSOrder_three

/-- The classical 4-stage RK4 tableau has analytic RKRLS local order `3`. -/
theorem classicRK4Tableau_isRKRLSAnalyticLocalOrder_three :
    IsRKRLSAnalyticLocalOrder classicRK4Tableau 3 :=
  (isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder classicRK4Tableau_isExplicit 3).mpr
    classicRK4Tableau_isRKRLSOrder_three

/-- The classical 4-stage RK4 tableau does not have analytic RKRLS local order `4`. -/
theorem not_classicRK4Tableau_isRKRLSAnalyticLocalOrder_four :
    ¬ IsRKRLSAnalyticLocalOrder classicRK4Tableau 4 := by
  rw [isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder classicRK4Tableau_isExplicit]
  exact not_classicRK4Tableau_isRKRLSOrder_four

end AnalyticOrderWitnesses

end Papers.arxiv_2607_06788
