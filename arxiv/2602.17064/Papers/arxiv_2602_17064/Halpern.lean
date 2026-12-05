module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Bai, Yantao Li, Jian Yu, and
   Jingwei Liang, "Formalization of Two Fixed-Point Algorithms in Hilbert Spaces",
   arXiv:2602.17064 (v1, 2026-02-19), https://arxiv.org/abs/2602.17064v1. Original paper
   copyright (c) 2026 Yifan Bai, Yantao Li, Jian Yu, and Jingwei Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized and generalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2602_17064.Iterations
public import Papers.arxiv_2602_17064.Nonexpansive

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Strong Convergence of Halpern Iteration in Hilbert Spaces

This module formalizes Section 4.2 of Yifan Bai, Yantao Li, Jian Yu, and Jingwei Liang,
*Formalization of Two Fixed-Point Algorithms in Hilbert Spaces* (`arXiv:2602.17064v1`,
https://arxiv.org/abs/2602.17064v1) on general real Hilbert spaces without imposing separability or
redundant domain-invariance hypotheses, using standard Lean axioms:

- Scalar convergence and exponential-tail estimates (`tendsto_zero_of_le_one_sub_mul_add`,
  `le_add_mul_exp_neg_sum_of_le_one_sub_mul_add`) generalizing Xu's sequence inequality.
- Existence and uniqueness of the metric projection onto `Function.fixedPoints T ∩ D`
  (`exists_proj_fixedPoints_inter`, `eq_of_norm_eq_iInf_fixedPoints_inter`).
- Case 1 (`x₀ = u`) and general-anchor estimates for `halpernIterate`: uniform norm bounds,
  asymptotic regularity (`x (n + 1) - x n → 0`, `T (x (n + 1)) - T (x n) → 0`,
  `x n - T (x n) → 0`), the limsup angle bound `Filter.limsup s Filter.atTop ≤ 0` via
  Banach–Alaoglu weak sequential cluster points (`WeakTopology`), the quadratic Step-4
  exponential tail bound, and strong convergence `halpernIterate T u α u → p`.
- Case 2 (`x₀` general in `D`) and main convergence theorems (`halpern_convergence_iterate`,
  `halpern_convergence`) combining Case 1 with trajectory synchronization
  (`tendsto_sub_halpernIterate_zero` from `Iterations`), relaxing `α n ∈ (0, 1)` to `[0, 1]` and
  omitting `[SeparableSpace H]`.
- Concrete non-anchor (`x₀ ≠ u`) joint-satisfiability example `halpern_neg_lp_closedBall` on the
  closed unit ball of `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

- `tendsto_zero_of_le_one_sub_mul_add`, `le_add_mul_exp_neg_sum_of_le_one_sub_mul_add`
- `exists_proj_fixedPoints_inter`, `eq_of_norm_eq_iInf_fixedPoints_inter`
- `norm_halpernIterate_sub_le_max_of_mem_fixedPoints`, `exists_norm_le_halpernIterate`
- `halpernIterate_succ_succ_sub_succ`, `norm_halpernIterate_succ_succ_sub_le`,
  `tendsto_halpernIterate_succ_sub_zero`, `tendsto_apply_halpernIterate_succ_sub_zero`,
  `tendsto_halpernIterate_sub_apply_zero`
- `limsup_inner_halpernIterate_sub_le_zero`
- `norm_halpernIterate_succ_sub_sq_eq`, `norm_halpernIterate_succ_sub_sq_le`,
  `halpernIterate_anchor_step4_bound`, `tendsto_halpernIterate_anchor`
- `halpern_convergence_iterate`, `halpern_convergence`
- `halpernNegLp`, `halpernNegLp_def`, `halpernNegLp_x₀`, `halpernNegLp_u`, `halpernNegLp_α`,
  `halpern_neg_lp_closedBall`

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.17064v1`), Section 4.2
(`\label{sec:halpern}`, lines 781–876):
- Assumption `\label{ass:Halpern}` (lines 787–795): encoded by the weight hypotheses on
  `α : ℕ → ℝ` (generalized to `Set.Icc (0 : ℝ) 1`).
- Projection characterization (lines 818–826): `exists_proj_fixedPoints_inter`,
  `eq_of_norm_eq_iInf_fixedPoints_inter`.
- Case 1, Step 1 (lines 830–833): `norm_halpernIterate_sub_le_max_of_mem_fixedPoints`,
  `exists_norm_le_halpernIterate`.
- Case 1, Step 2 (lines 834–841): `halpernIterate_succ_succ_sub_succ`,
  `norm_halpernIterate_succ_succ_sub_le`, `tendsto_halpernIterate_succ_sub_zero`,
  `tendsto_apply_halpernIterate_succ_sub_zero`, `tendsto_halpernIterate_sub_apply_zero`.
- Case 1, Step 3 (lines 842–849): `limsup_inner_halpernIterate_sub_le_zero` (proved without
  `[SeparableSpace H]`).
- Case 1, Step 4 (lines 850–863): `norm_halpernIterate_succ_sub_sq_eq`,
  `norm_halpernIterate_succ_sub_sq_le`, `halpernIterate_anchor_step4_bound`,
  `tendsto_halpernIterate_anchor`.
- Case 2 and Theorem `\label{thm:halpern}` (lines 801–817 and 867–873):
  `halpern_convergence_iterate`, `halpern_convergence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17064

open Filter InnerProductSpace Optimization Set Topology
open scoped InnerProductSpace

/-! ### Scalar Xu Convergence and Exponential Tail Lemmas -/

section ScalarEstimates

private lemma prod_one_sub_le_exp_neg_sum_finset {α : ℕ → ℝ} (s : Finset ℕ)
    (hα : ∀ k ∈ s, α k ≤ 1) :
    ∏ k ∈ s, (1 - α k) ≤ Real.exp (-∑ k ∈ s, α k) := by
  calc ∏ k ∈ s, (1 - α k)
      ≤ ∏ k ∈ s, Real.exp (-α k) := by
        gcongr with k
        · intro k hk
          exact sub_nonneg.mpr (hα k hk)
        · linarith [Real.add_one_le_exp (-α k)]
    _ = Real.exp (∑ k ∈ s, -α k) := (Real.exp_sum s (fun k ↦ -α k)).symm
    _ = Real.exp (-∑ k ∈ s, α k) := by rw [Finset.sum_neg_distrib]

private lemma scalar_rec_Ico_bound {s α γ : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hγ0 : ∀ n, 0 ≤ γ n) (hrec : ∀ n, s (n + 1) ≤ (1 - α n) * s n + γ n) (m : ℕ) :
    ∀ k ≥ m, s k ≤ (∏ j ∈ Finset.Ico m k, (1 - α j)) * s m + ∑ j ∈ Finset.Ico m k, γ j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    calc s (k + 1)
        ≤ (1 - α k) * s k + γ k := hrec k
      _ ≤ (1 - α k) *
            ((∏ j ∈ Finset.Ico m k, (1 - α j)) * s m + ∑ j ∈ Finset.Ico m k, γ j) + γ k := by
          gcongr
          exact sub_nonneg.mpr (hα k).2
      _ = (∏ j ∈ Finset.Ico m k, (1 - α j)) * (1 - α k) * s m +
            (1 - α k) * (∑ j ∈ Finset.Ico m k, γ j) + γ k := by ring
      _ ≤ (∏ j ∈ Finset.Ico m (k + 1), (1 - α j)) * s m +
            1 * (∑ j ∈ Finset.Ico m k, γ j) + γ k := by
          rw [Finset.prod_Ico_succ_top hmk]
          gcongr
          · exact Finset.sum_nonneg fun j _ ↦ hγ0 j
          · linarith [(hα k).1]
      _ = (∏ j ∈ Finset.Ico m (k + 1), (1 - α j)) * s m + ∑ j ∈ Finset.Ico m (k + 1), γ j := by
          rw [one_mul, add_assoc, Finset.sum_Ico_succ_top hmk]

/-- Xu's scalar convergence lemma: if $0 \le s_n$, $\alpha_n \in [0, 1]$,
$\sum_{k=0}^\infty \alpha_k = +\infty$, $\gamma_n \ge 0$ is summable, and
$s_{n+1} \le (1 - \alpha_n) s_n + \gamma_n$ for all $n$, then $s_n \to 0$. -/
theorem tendsto_zero_of_le_one_sub_mul_add {s α γ : ℕ → ℝ}
    (hs : ∀ n, 0 ≤ s n) (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) Filter.atTop Filter.atTop)
    (hγ0 : ∀ n, 0 ≤ γ n) (hγ_sum : Summable γ)
    (hrec : ∀ n, s (n + 1) ≤ (1 - α n) * s n + γ n) :
    Filter.Tendsto s Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_tend :
      Filter.Tendsto (fun m ↦ ∑' j, γ j - ∑ j ∈ Finset.range m, γ j) Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := ∑' j, γ j)).sub hγ_sum.hasSum.tendsto_sum_nat
    rwa [sub_self] at h
  have htail_ev :
      ∀ᶠ m in Filter.atTop, ∑' j, γ j - ∑ j ∈ Finset.range m, γ j < ε / 2 :=
    (tendsto_order.1 htail_tend).2 (ε / 2) (half_pos hε)
  obtain ⟨m, hm_tail⟩ := htail_ev.exists
  have hexp_tend :
      Filter.Tendsto
        (fun k ↦ s m * Real.exp (-(∑ j ∈ Finset.range k, α j - ∑ j ∈ Finset.range m, α j)))
        Filter.atTop (nhds 0) := by
    have hsub :
        Filter.Tendsto (fun k ↦ ∑ j ∈ Finset.range k, α j - ∑ j ∈ Finset.range m, α j)
          Filter.atTop Filter.atTop := by
      simpa only [sub_eq_add_neg] using
        Filter.tendsto_atTop_add_const_right Filter.atTop (-∑ j ∈ Finset.range m, α j) hα_div
    have hexp := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsub)
    simpa only [Function.comp_def, mul_zero] using hexp.const_mul (s m)
  have hexp_ev :
      ∀ᶠ k in Filter.atTop,
        s m * Real.exp (-(∑ j ∈ Finset.range k, α j - ∑ j ∈ Finset.range m, α j)) < ε / 2 :=
    (tendsto_order.1 hexp_tend).2 (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (Filter.eventually_ge_atTop m |>.and hexp_ev).exists_forall_of_atTop
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hmk, hk_exp⟩ := hN k hk
  have hIco_γ : ∑ j ∈ Finset.Ico m k, γ j ≤ ∑' j, γ j - ∑ j ∈ Finset.range m, γ j := by
    have hsplit := Finset.sum_range_add_sum_Ico γ hmk
    have hle := hγ_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hγ0 j
    linarith
  have hIco_α : ∑ j ∈ Finset.Ico m k, α j =
      ∑ j ∈ Finset.range k, α j - ∑ j ∈ Finset.range m, α j := by
    linarith [Finset.sum_range_add_sum_Ico α hmk]
  have hprod : (∏ j ∈ Finset.Ico m k, (1 - α j)) * s m ≤
      s m * Real.exp (-(∑ j ∈ Finset.range k, α j - ∑ j ∈ Finset.range m, α j)) := by
    rw [mul_comm _ (s m), ← hIco_α]
    exact mul_le_mul_of_nonneg_left
      (prod_one_sub_le_exp_neg_sum_finset _ fun j _ ↦ (hα j).2) (hs m)
  have hbound := scalar_rec_Ico_bound hα hγ0 hrec m k hmk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs k)]
  linarith

private lemma scalar_rec_Icc_bound {s α : ℕ → ℝ} {C : ℝ} {m : ℕ}
    (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hrec : ∀ n ≥ m, s (n + 1) ≤ (1 - α n) * s n + α n * C) :
    ∀ n ≥ m,
      s (n + 1) ≤
        (1 - ∏ k ∈ Finset.Icc m n, (1 - α k)) * C + (∏ k ∈ Finset.Icc m n, (1 - α k)) * s m := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.prod_singleton]
    linarith [hrec m le_rfl]
  | succ n hmn ih =>
    have hmn1 : m ≤ n + 1 := Nat.le_succ_of_le hmn
    calc s (n + 1 + 1)
        ≤ (1 - α (n + 1)) * s (n + 1) + α (n + 1) * C := hrec (n + 1) hmn1
      _ ≤ (1 - α (n + 1)) *
            ((1 - ∏ k ∈ Finset.Icc m n, (1 - α k)) * C +
              (∏ k ∈ Finset.Icc m n, (1 - α k)) * s m) +
            α (n + 1) * C := by
          gcongr
          exact sub_nonneg.mpr (hα (n + 1)).2
      _ = (1 - (∏ k ∈ Finset.Icc m n, (1 - α k)) * (1 - α (n + 1))) * C +
            ((∏ k ∈ Finset.Icc m n, (1 - α k)) * (1 - α (n + 1))) * s m := by ring
      _ = (1 - ∏ k ∈ Finset.Icc m (n + 1), (1 - α k)) * C +
            (∏ k ∈ Finset.Icc m (n + 1), (1 - α k)) * s m := by
          rw [Finset.prod_Icc_succ_top hmn1]

/-- Exponential tail bound for affine convex-combination recurrences: if $s_n \ge 0$,
$\alpha_n \in [0, 1]$, $C \ge 0$, and $s_{n+1} \le (1 - \alpha_n) s_n + \alpha_n C$ for all
$n \ge m$, then $s_{n+1} \le C + s_m \exp(-\sum_{k=m}^n \alpha_k)$ for all $n \ge m$. -/
theorem le_add_mul_exp_neg_sum_of_le_one_sub_mul_add {s α : ℕ → ℝ} {C : ℝ} {m : ℕ}
    (hs : ∀ n, 0 ≤ s n) (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hrec : ∀ n ≥ m, s (n + 1) ≤ (1 - α n) * s n + α n * C) :
    ∀ n ≥ m, s (n + 1) ≤ C + s m * Real.exp (-∑ k ∈ Finset.Icc m n, α k) := by
  intro n hmn
  have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.Icc m n, (1 - α k) :=
    Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hα k).2
  have hC_term : (1 - ∏ k ∈ Finset.Icc m n, (1 - α k)) * C ≤ C := by
    calc (1 - ∏ k ∈ Finset.Icc m n, (1 - α k)) * C
        ≤ 1 * C := mul_le_mul_of_nonneg_right (sub_le_self 1 hprod_nonneg) hC
      _ = C := one_mul C
  have hexp_term :
      (∏ k ∈ Finset.Icc m n, (1 - α k)) * s m ≤
        s m * Real.exp (-∑ k ∈ Finset.Icc m n, α k) := by
    rw [mul_comm _ (s m)]
    exact mul_le_mul_of_nonneg_left
      (prod_one_sub_le_exp_neg_sum_finset _ fun k _ ↦ (hα k).2) (hs m)
  exact (scalar_rec_Icc_bound hα hrec n hmn).trans (add_le_add hC_term hexp_term)

end ScalarEstimates

/-! ### Projection onto the Fixed-Point Set -/

section FixedPointProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Existence and variational characterization of the Hilbert projection onto
$\mathrm{Fix}(T) \cap D$ for a nonexpansive operator $T$ on a closed convex subset $D$ of a real
Hilbert space $H$. -/
theorem exists_proj_fixedPoints_inter [CompleteSpace H] {D : Set H} (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) {T : H → H} (hT : IsNonexpansiveOn D T)
    (hfix : (Function.fixedPoints T ∩ D).Nonempty) (u : H) :
    ∃ p ∈ Function.fixedPoints T ∩ D,
      ‖u - p‖ = ⨅ w : ↥(Function.fixedPoints T ∩ D), ‖u - w‖ ∧
        ∀ w ∈ Function.fixedPoints T ∩ D, ⟪u - p, w - p⟫_ℝ ≤ 0 := by
  have hT_qne : Optimization.IsQuasiNonexpansiveOn D T :=
    isQuasiNonexpansiveOn_of_lipschitzOnWith_one (lipschitzOnWith_one_iff_isNonexpansiveOn.mpr hT)
  obtain ⟨hC_closed, hC_conv⟩ :=
    isQuasiNonexpansiveOn_isClosed_and_convex_fixedPoints_inter hD_closed hD_conv hT_qne
  obtain ⟨p, hp, hp_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hfix hC_closed.isComplete hC_conv u
  exact ⟨p, hp, hp_min, (norm_eq_iInf_iff_real_inner_le_zero hC_conv hp).mp hp_min⟩

/-- Uniqueness of the distance minimizer onto $\mathrm{Fix}(T) \cap D$ for a subset-nonexpansive
operator $T$ on a closed convex subset $D$. -/
theorem eq_of_norm_eq_iInf_fixedPoints_inter {D : Set H} (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) {T : H → H} (hT : IsNonexpansiveOn D T) {u p q : H}
    (hp : p ∈ Function.fixedPoints T ∩ D) (hq : q ∈ Function.fixedPoints T ∩ D)
    (hp_min : ‖u - p‖ = ⨅ w : ↥(Function.fixedPoints T ∩ D), ‖u - w‖)
    (hq_min : ‖u - q‖ = ⨅ w : ↥(Function.fixedPoints T ∩ D), ‖u - w‖) :
    p = q := by
  have hT_qne : Optimization.IsQuasiNonexpansiveOn D T :=
    isQuasiNonexpansiveOn_of_lipschitzOnWith_one (lipschitzOnWith_one_iff_isNonexpansiveOn.mpr hT)
  have hC_conv : Convex ℝ (Function.fixedPoints T ∩ D) :=
    (isQuasiNonexpansiveOn_isClosed_and_convex_fixedPoints_inter hD_closed hD_conv hT_qne).2
  have hpq : ⟪u - p, q - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_conv hp).mp hp_min q hq
  have hqp : ⟪u - q, p - q⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_conv hq).mp hq_min p hp
  have hsq : ‖q - p‖ ^ 2 ≤ 0 := by
    have hid : ⟪q - p, q - p⟫_ℝ = ⟪u - p, q - p⟫_ℝ + ⟪u - q, p - q⟫_ℝ := by
      have h1 : (u - p) - (u - q) = q - p := by abel
      have h2 : p - q = -(q - p) := by abel
      rw [h2, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, h1]
    rw [← real_inner_self_eq_norm_sq, hid]
    linarith
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (q - p)]))).symm

end FixedPointProjection

/-! ### Steps 1 and 2: Uniform Bounds and Asymptotic Regularity -/

section IterateBoundsAndRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Step 1 (distance bound)**: for any $p \in \mathrm{Fix}(T) \cap D$, the Halpern iterates
satisfy $\|x_n - p\| \le \max(\|x_0 - p\|, \|u - p\|)$ for all $n \in \mathbb{N}$. -/
theorem norm_halpernIterate_sub_le_max_of_mem_fixedPoints {D : Set E} (hD_conv : Convex ℝ D)
    {T : E → E} (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T) {u : E} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) {x₀ : E} (hx₀ : x₀ ∈ D)
    {p : E} (hp : p ∈ Function.fixedPoints T ∩ D) (n : ℕ) :
    ‖halpernIterate T u α x₀ n - p‖ ≤ max ‖x₀ - p‖ ‖u - p‖ := by
  induction n with
  | zero =>
    rw [halpernIterate_zero]
    exact le_max_left _ _
  | succ k ih =>
    let R : ℝ := max ‖x₀ - p‖ ‖u - p‖
    have hx_mem : halpernIterate T u α x₀ k ∈ D :=
      halpernIterate_mem hD_conv hT_maps hu hα hx₀ k
    have hsplit : halpernIterate T u α x₀ (k + 1) - p =
        α k • (u - p) + (1 - α k) • (T (halpernIterate T u α x₀ k) - p) := by
      rw [halpernIterate_succ, smul_sub, smul_sub]
      calc α k • u + (1 - α k) • T (halpernIterate T u α x₀ k) - p
          = α k • u + (1 - α k) • T (halpernIterate T u α x₀ k) -
              (α k + (1 - α k)) • p := by rw [add_sub_cancel, one_smul]
        _ = (α k • u - α k • p) +
              ((1 - α k) • T (halpernIterate T u α x₀ k) - (1 - α k) • p) := by
            rw [add_smul]; abel
    have hT_le : ‖T (halpernIterate T u α x₀ k) - p‖ ≤ R := by
      have hfix_p : T p = p := hp.1.eq
      calc ‖T (halpernIterate T u α x₀ k) - p‖
          = ‖T (halpernIterate T u α x₀ k) - T p‖ := by rw [hfix_p]
        _ ≤ ‖halpernIterate T u α x₀ k - p‖ := hT hx_mem hp.2
        _ ≤ R := ih
    calc ‖halpernIterate T u α x₀ (k + 1) - p‖
        ≤ ‖α k • (u - p)‖ + ‖(1 - α k) • (T (halpernIterate T u α x₀ k) - p)‖ := by
          rw [hsplit]
          exact norm_add_le _ _
      _ = α k * ‖u - p‖ + (1 - α k) * ‖T (halpernIterate T u α x₀ k) - p‖ := by
          rw [norm_smul_of_nonneg (hα k).1, norm_smul_of_nonneg (sub_nonneg.mpr (hα k).2)]
      _ ≤ α k * R + (1 - α k) * R :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (hα k).1)
            (mul_le_mul_of_nonneg_left hT_le (sub_nonneg.mpr (hα k).2))
      _ = R := by ring

/-- **Step 1 (uniform norm bounds)**: whenever $\mathrm{Fix}(T) \cap D$ is nonempty and
$x_0, u \in D$, the sequences $\{x_n\}$, $\{T x_n\}$, $\{u - T x_n\}$, and $\{x_{n+1} - T x_n\}$
are uniformly bounded in norm. -/
theorem exists_norm_le_halpernIterate {D : Set E} (hD_conv : Convex ℝ D) {T : E → E}
    (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T)
    (hfix : (Function.fixedPoints T ∩ D).Nonempty) {u : E} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) {x₀ : E} (hx₀ : x₀ ∈ D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      ‖halpernIterate T u α x₀ n‖ ≤ M ∧
      ‖T (halpernIterate T u α x₀ n)‖ ≤ M ∧
      ‖u - T (halpernIterate T u α x₀ n)‖ ≤ M ∧
      ‖halpernIterate T u α x₀ (n + 1) - T (halpernIterate T u α x₀ n)‖ ≤ M := by
  obtain ⟨p, hp⟩ := hfix
  let R : ℝ := max ‖x₀ - p‖ ‖u - p‖
  let M : ℝ := ‖u‖ + R + ‖p‖
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, hM0, fun n ↦ ?_⟩
  have hx_mem : halpernIterate T u α x₀ n ∈ D :=
    halpernIterate_mem hD_conv hT_maps hu hα hx₀ n
  have hxp : ‖halpernIterate T u α x₀ n - p‖ ≤ R :=
    norm_halpernIterate_sub_le_max_of_mem_fixedPoints hD_conv hT_maps hT hu hα hx₀ hp n
  have hTxp : ‖T (halpernIterate T u α x₀ n) - p‖ ≤ R := by
    calc ‖T (halpernIterate T u α x₀ n) - p‖
        = ‖T (halpernIterate T u α x₀ n) - T p‖ := by rw [hp.1.eq]
      _ ≤ ‖halpernIterate T u α x₀ n - p‖ := hT hx_mem hp.2
      _ ≤ R := hxp
  have hx : ‖halpernIterate T u α x₀ n‖ ≤ M := by
    calc ‖halpernIterate T u α x₀ n‖
        = ‖(halpernIterate T u α x₀ n - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖halpernIterate T u α x₀ n - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ R + ‖p‖ := by gcongr
      _ ≤ M := by linarith [norm_nonneg u]
  have hTx : ‖T (halpernIterate T u α x₀ n)‖ ≤ M := by
    calc ‖T (halpernIterate T u α x₀ n)‖
        = ‖(T (halpernIterate T u α x₀ n) - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖T (halpernIterate T u α x₀ n) - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ R + ‖p‖ := by gcongr
      _ ≤ M := by linarith [norm_nonneg u]
  have huTx : ‖u - T (halpernIterate T u α x₀ n)‖ ≤ M := by
    calc ‖u - T (halpernIterate T u α x₀ n)‖
        ≤ ‖u‖ + ‖T (halpernIterate T u α x₀ n)‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + (R + ‖p‖) := by
          gcongr
          calc ‖T (halpernIterate T u α x₀ n)‖
              = ‖(T (halpernIterate T u α x₀ n) - p) + p‖ := by rw [sub_add_cancel]
            _ ≤ ‖T (halpernIterate T u α x₀ n) - p‖ + ‖p‖ := norm_add_le _ _
            _ ≤ R + ‖p‖ := by gcongr
      _ = M := by ring
  have hdiff : ‖halpernIterate T u α x₀ (n + 1) - T (halpernIterate T u α x₀ n)‖ ≤ M := by
    have hEq :
        halpernIterate T u α x₀ (n + 1) - T (halpernIterate T u α x₀ n) =
          α n • (u - T (halpernIterate T u α x₀ n)) := by
      rw [halpernIterate_succ, sub_smul, one_smul, smul_sub]
      abel
    rw [hEq, norm_smul_of_nonneg (hα n).1]
    calc α n * ‖u - T (halpernIterate T u α x₀ n)‖
        ≤ 1 * M := mul_le_mul (hα n).2 huTx (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  exact ⟨hx, hTx, huTx, hdiff⟩

/-- Difference identity between consecutive Halpern increments:
$x_{n+2} - x_{n+1} = (\alpha_{n+1} - \alpha_n)(u - T x_{n+1}) +
(1 - \alpha_n)(T x_{n+1} - T x_n)$. -/
theorem halpernIterate_succ_succ_sub_succ (T : E → E) (u : E) (α : ℕ → ℝ) (x₀ : E) (n : ℕ) :
    halpernIterate T u α x₀ (n + 2) - halpernIterate T u α x₀ (n + 1) =
      (α (n + 1) - α n) • (u - T (halpernIterate T u α x₀ (n + 1))) +
        (1 - α n) • (T (halpernIterate T u α x₀ (n + 1)) - T (halpernIterate T u α x₀ n)) := by
  rw [halpernIterate_succ, halpernIterate_succ]
  module

/-- **Step 2 (increment norm recurrence)**:
$\|x_{n+2} - x_{n+1}\| \le (1 - \alpha_n)\|x_{n+1} - x_n\| + |\alpha_{n+1} - \alpha_n| M$. -/
theorem norm_halpernIterate_succ_succ_sub_le {D : Set E} (hD_conv : Convex ℝ D) {T : E → E}
    (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T) {u : E} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) {x₀ : E} (hx₀ : x₀ ∈ D)
    {M : ℝ} (hM : ∀ n, ‖u - T (halpernIterate T u α x₀ n)‖ ≤ M) (n : ℕ) :
    ‖halpernIterate T u α x₀ (n + 2) - halpernIterate T u α x₀ (n + 1)‖ ≤
      (1 - α n) * ‖halpernIterate T u α x₀ (n + 1) - halpernIterate T u α x₀ n‖ +
        |α (n + 1) - α n| * M := by
  have hx_n : halpernIterate T u α x₀ n ∈ D := halpernIterate_mem hD_conv hT_maps hu hα hx₀ n
  have hx_succ : halpernIterate T u α x₀ (n + 1) ∈ D :=
    halpernIterate_mem hD_conv hT_maps hu hα hx₀ (n + 1)
  rw [halpernIterate_succ_succ_sub_succ]
  calc ‖(α (n + 1) - α n) • (u - T (halpernIterate T u α x₀ (n + 1))) +
          (1 - α n) • (T (halpernIterate T u α x₀ (n + 1)) - T (halpernIterate T u α x₀ n))‖
      ≤ ‖(α (n + 1) - α n) • (u - T (halpernIterate T u α x₀ (n + 1)))‖ +
          ‖(1 - α n) • (T (halpernIterate T u α x₀ (n + 1)) - T (halpernIterate T u α x₀ n))‖ :=
        norm_add_le _ _
    _ = |α (n + 1) - α n| * ‖u - T (halpernIterate T u α x₀ (n + 1))‖ +
          (1 - α n) * ‖T (halpernIterate T u α x₀ (n + 1)) - T (halpernIterate T u α x₀ n)‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_smul_of_nonneg (sub_nonneg.mpr (hα n).2)]
    _ ≤ |α (n + 1) - α n| * M +
          (1 - α n) * ‖halpernIterate T u α x₀ (n + 1) - halpernIterate T u α x₀ n‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hM (n + 1)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hT hx_succ hx_n) (sub_nonneg.mpr (hα n).2))
    _ = (1 - α n) * ‖halpernIterate T u α x₀ (n + 1) - halpernIterate T u α x₀ n‖ +
          |α (n + 1) - α n| * M := by ring

/-- **Step 2 (asymptotic regularity of iterates)**: $x_{n+1} - x_n \to 0$ as $n \to \infty$. -/
theorem tendsto_halpernIterate_succ_sub_zero {D : Set E} (hD_conv : Convex ℝ D) {T : E → E}
    (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T)
    (hfix : (Function.fixedPoints T ∩ D).Nonempty) {u : E} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα1 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hα3 : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) Filter.atTop Filter.atTop)
    (hα4 : Summable (fun n ↦ |α (n + 1) - α n|)) {x₀ : E} (hx₀ : x₀ ∈ D) :
    Filter.Tendsto
      (fun n ↦ halpernIterate T u α x₀ (n + 1) - halpernIterate T u α x₀ n)
      Filter.atTop (nhds 0) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_halpernIterate hD_conv hT_maps hT hfix hu hα1 hx₀
  have hnorm :
      Filter.Tendsto
        (fun n ↦ ‖halpernIterate T u α x₀ (n + 1) - halpernIterate T u α x₀ n‖)
        Filter.atTop (nhds 0) :=
    tendsto_zero_of_le_one_sub_mul_add (fun _ ↦ norm_nonneg _) hα1 hα3
      (fun n ↦ mul_nonneg (abs_nonneg _) hM0) (hα4.mul_right M)
      (norm_halpernIterate_succ_succ_sub_le hD_conv hT_maps hT hu hα1 hx₀ fun n ↦ (hM n).2.2.1)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- **Step 2 (image increment convergence)**: $T x_{n+1} - T x_n \to 0$ as $n \to \infty$. -/
theorem tendsto_apply_halpernIterate_succ_sub_zero {D : Set E} (hD_conv : Convex ℝ D) {T : E → E}
    (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T)
    (hfix : (Function.fixedPoints T ∩ D).Nonempty) {u : E} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα1 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hα3 : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) Filter.atTop Filter.atTop)
    (hα4 : Summable (fun n ↦ |α (n + 1) - α n|)) {x₀ : E} (hx₀ : x₀ ∈ D) :
    Filter.Tendsto
      (fun n ↦ T (halpernIterate T u α x₀ (n + 1)) - T (halpernIterate T u α x₀ n))
      Filter.atTop (nhds 0) := by
  have hdiff := tendsto_halpernIterate_succ_sub_zero hD_conv hT_maps hT hfix hu hα1 hα3 hα4 hx₀
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [norm_zero] using hdiff.norm)
  exact hT (halpernIterate_mem hD_conv hT_maps hu hα1 hx₀ (n + 1))
    (halpernIterate_mem hD_conv hT_maps hu hα1 hx₀ n)

/-- **Step 2 (residual convergence)**: $x_n - T x_n \to 0$ as $n \to \infty$. -/
theorem tendsto_halpernIterate_sub_apply_zero {D : Set E} (hD_conv : Convex ℝ D) {T : E → E}
    (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T)
    (hfix : (Function.fixedPoints T ∩ D).Nonempty) {u : E} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα1 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hα2 : Filter.Tendsto α Filter.atTop (nhds 0))
    (hα3 : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) Filter.atTop Filter.atTop)
    (hα4 : Summable (fun n ↦ |α (n + 1) - α n|)) {x₀ : E} (hx₀ : x₀ ∈ D) :
    Filter.Tendsto
      (fun n ↦ halpernIterate T u α x₀ n - T (halpernIterate T u α x₀ n))
      Filter.atTop (nhds 0) := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_halpernIterate hD_conv hT_maps hT hfix hu hα1 hx₀
  have hstep :
      Filter.Tendsto
        (fun n ↦ halpernIterate T u α x₀ (n + 1) - T (halpernIterate T u α x₀ n))
        Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun n ↦ α n * M) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hα2.mul_const M
    refine squeeze_zero_norm (fun n ↦ ?_) hmul
    have hEq :
        halpernIterate T u α x₀ (n + 1) - T (halpernIterate T u α x₀ n) =
          α n • (u - T (halpernIterate T u α x₀ n)) := by
      rw [halpernIterate_succ, sub_smul, one_smul, smul_sub]
      abel
    rw [hEq, norm_smul_of_nonneg (hα1 n).1]
    exact mul_le_mul_of_nonneg_left (hM n).2.2.1 (hα1 n).1
  have hdiff := tendsto_halpernIterate_succ_sub_zero hD_conv hT_maps hT hfix hu hα1 hα3 hα4 hx₀
  have hsub := hstep.sub hdiff
  rw [sub_self] at hsub
  refine hsub.congr fun n ↦ ?_
  abel

end IterateBoundsAndRegularity

/-! ### Steps 3 and 4: Angle Limsup Estimate and Case 1 Convergence (`x₀ = u`) -/

section AnchorCase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isBoundedUnder_inner_halpernIterate {D : Set H} (hD_conv : Convex ℝ D)
    {T : H → H} (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T) {u : H} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) {p : H}
    (hp : p ∈ Function.fixedPoints T ∩ D) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n ↦ ⟪T (halpernIterate T u α u n) - p, u - p⟫_ℝ) ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun n ↦ ⟪T (halpernIterate T u α u n) - p, u - p⟫_ℝ) := by
  let s : ℕ → ℝ := fun n ↦ ⟪T (halpernIterate T u α u n) - p, u - p⟫_ℝ
  have hs_abs : ∀ n, |s n| ≤ ‖u - p‖ * ‖u - p‖ := fun n ↦ by
    have hx_mem : halpernIterate T u α u n ∈ D := halpernIterate_mem hD_conv hT_maps hu hα hu n
    have hxp : ‖halpernIterate T u α u n - p‖ ≤ ‖u - p‖ := by
      simpa only [max_self] using
        norm_halpernIterate_sub_le_max_of_mem_fixedPoints hD_conv hT_maps hT hu hα hu hp n
    have hTxp : ‖T (halpernIterate T u α u n) - p‖ ≤ ‖u - p‖ := by
      calc ‖T (halpernIterate T u α u n) - p‖
          = ‖T (halpernIterate T u α u n) - T p‖ := by rw [hp.1.eq]
        _ ≤ ‖halpernIterate T u α u n - p‖ := hT hx_mem hp.2
        _ ≤ ‖u - p‖ := hxp
    calc |s n| ≤ ‖T (halpernIterate T u α u n) - p‖ * ‖u - p‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u - p‖ * ‖u - p‖ := mul_le_mul_of_nonneg_right hTxp (norm_nonneg _)
  have hle : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop s :=
    ⟨‖u - p‖ * ‖u - p‖, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
      (abs_le.mp (hs_abs n)).2)⟩
  have hge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop s :=
    ⟨-(‖u - p‖ * ‖u - p‖), Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
      (abs_le.mp (hs_abs n)).1)⟩
  exact ⟨hle, hge.isCobounded_flip⟩

/-- **Step 3 (angle limsup bound)**: for the Case 1 trajectory $x_n$ starting at $x_0 = u$ and
$p = P_{\mathrm{Fix}(T) \cap D}(u)$,
$$\limsup_{n \to \infty} \langle T x_n - p, u - p \rangle \le 0,$$
proved without any separability assumption on the real Hilbert space $H$. -/
theorem limsup_inner_halpernIterate_sub_le_zero [CompleteSpace H] {D : Set H}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {T : H → H} (hT_maps : Set.MapsTo T D D)
    (hT : IsNonexpansiveOn D T) {u : H} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα1 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hα2 : Filter.Tendsto α Filter.atTop (nhds 0))
    (hα3 : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) Filter.atTop Filter.atTop)
    (hα4 : Summable (fun n ↦ |α (n + 1) - α n|))
    {p : H} (hp : p ∈ Function.fixedPoints T ∩ D)
    (hp_proj : ‖u - p‖ = ⨅ w : ↥(Function.fixedPoints T ∩ D), ‖u - w‖) :
    Filter.limsup (fun n ↦ ⟪T (halpernIterate T u α u n) - p, u - p⟫_ℝ) Filter.atTop ≤ 0 := by
  let x : ℕ → H := halpernIterate T u α u
  let s : ℕ → ℝ := fun n ↦ ⟪T (x n) - p, u - p⟫_ℝ
  obtain ⟨hb, hc⟩ := isBoundedUnder_inner_halpernIterate hD_conv hT_maps hT hu hα1 hp
  obtain ⟨ψ, hψ_lim, hψ_top⟩ := exists_seq_tendsto_limsup hc hb
  obtain ⟨φ, hφ_mono, hk_mono⟩ := strictMono_subseq_of_tendsto_atTop hψ_top
  let k : ℕ → ℕ := ψ ∘ φ
  have hk_lim :
      Filter.Tendsto (fun m ↦ s (k m)) Filter.atTop (nhds (Filter.limsup s Filter.atTop)) :=
    hψ_lim.comp hφ_mono.tendsto_atTop
  obtain ⟨M, _, hM⟩ := exists_norm_le_halpernIterate hD_conv hT_maps hT ⟨p, hp⟩ hu hα1 hu
  obtain ⟨w, hw_cluster⟩ :=
    exists_mem_weakSeqClusterSet_of_exists_norm_le (x := fun m ↦ x (k m))
      ⟨M, fun m ↦ (hM (k m)).1⟩
  obtain ⟨τ, hτ_mono, hw_weak⟩ := mem_weakSeqClusterSet_iff_tendstoWeakly.mp hw_cluster
  let ℓ : ℕ → ℕ := k ∘ τ
  have hℓ_mono : StrictMono ℓ := hk_mono.comp hτ_mono
  have hres :=
    tendsto_halpernIterate_sub_apply_zero hD_conv hT_maps hT ⟨p, hp⟩ hu hα1 hα2 hα3 hα4 hu
  have hres_sub : Filter.Tendsto (fun m ↦ x (ℓ m) - T (x (ℓ m))) Filter.atTop (nhds 0) :=
    hres.comp hℓ_mono.tendsto_atTop
  have hT_lip : LipschitzOnWith 1 T D := lipschitzOnWith_one_iff_isNonexpansiveOn.mpr hT
  have hw_mem : w ∈ Function.fixedPoints T ∩ D :=
    weakLimit_mem_fixedPoints_inter_of_isClosed_convex hD_closed hD_conv hT_lip
      (fun m ↦ halpernIterate_mem hD_conv hT_maps hu hα1 hu (ℓ m)) hw_weak hres_sub
  have hw_inner_x :
      Filter.Tendsto (fun m ↦ ⟪x (ℓ m) - p, u - p⟫_ℝ) Filter.atTop (nhds ⟪w - p, u - p⟫_ℝ) := by
    have h1 := (hw_weak.tendsto_inner_left (u - p)).sub (tendsto_const_nhds (x := ⟪p, u - p⟫_ℝ))
    rw [← inner_sub_left] at h1
    refine h1.congr fun m ↦ ?_
    exact (inner_sub_left (x (ℓ m)) p (u - p)).symm
  have hw_inner_res :
      Filter.Tendsto (fun m ↦ ⟪x (ℓ m) - T (x (ℓ m)), u - p⟫_ℝ) Filter.atTop (nhds 0) := by
    have h1 := hres_sub.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u - p))
    rwa [inner_zero_left] at h1
  have hs_lim1 : Filter.Tendsto (fun m ↦ s (ℓ m)) Filter.atTop (nhds ⟪w - p, u - p⟫_ℝ) := by
    have hsub := hw_inner_x.sub hw_inner_res
    rw [sub_zero] at hsub
    refine hsub.congr fun m ↦ ?_
    change ⟪x (ℓ m) - p, u - p⟫_ℝ - ⟪x (ℓ m) - T (x (ℓ m)), u - p⟫_ℝ =
      ⟪T (x (ℓ m)) - p, u - p⟫_ℝ
    rw [← inner_sub_left]
    have hvec : (x (ℓ m) - p) - (x (ℓ m) - T (x (ℓ m))) = T (x (ℓ m)) - p := by abel
    rw [hvec]
  have hs_lim2 :
      Filter.Tendsto (fun m ↦ s (ℓ m)) Filter.atTop (nhds (Filter.limsup s Filter.atTop)) :=
    hk_lim.comp hτ_mono.tendsto_atTop
  have hlimsup_eq : Filter.limsup s Filter.atTop = ⟪w - p, u - p⟫_ℝ :=
    tendsto_nhds_unique hs_lim2 hs_lim1
  have hT_qne : Optimization.IsQuasiNonexpansiveOn D T :=
    isQuasiNonexpansiveOn_of_lipschitzOnWith_one hT_lip
  have hC_conv : Convex ℝ (Function.fixedPoints T ∩ D) :=
    (isQuasiNonexpansiveOn_isClosed_and_convex_fixedPoints_inter hD_closed hD_conv hT_qne).2
  have hproj_ineq : ⟪u - p, w - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_conv hp).mp hp_proj w hw_mem
  rw [hlimsup_eq, real_inner_comm]
  exact hproj_ineq

/-- Exact quadratic expansion for the squared distance of $x_{n+1}$ to $p$:
$\|x_{n+1} - p\|^2 = (1 - \alpha_n)^2 \|T x_n - p\|^2 +
2 \alpha_n (1 - \alpha_n) \langle T x_n - p, u - p \rangle + \alpha_n^2 \|u - p\|^2$. -/
theorem norm_halpernIterate_succ_sub_sq_eq (T : H → H) (u : H) (α : ℕ → ℝ) (x₀ p : H) (n : ℕ) :
    ‖halpernIterate T u α x₀ (n + 1) - p‖ ^ 2 =
      (1 - α n) ^ 2 * ‖T (halpernIterate T u α x₀ n) - p‖ ^ 2 +
        2 * α n * (1 - α n) * ⟪T (halpernIterate T u α x₀ n) - p, u - p⟫_ℝ +
          α n ^ 2 * ‖u - p‖ ^ 2 := by
  have hsplit : halpernIterate T u α x₀ (n + 1) - p =
      (1 - α n) • (T (halpernIterate T u α x₀ n) - p) + α n • (u - p) := by
    rw [halpernIterate_succ, smul_sub, smul_sub]
    calc α n • u + (1 - α n) • T (halpernIterate T u α x₀ n) - p
        = α n • u + (1 - α n) • T (halpernIterate T u α x₀ n) - ((1 - α n) + α n) • p := by
          rw [sub_add_cancel, one_smul]
      _ = ((1 - α n) • T (halpernIterate T u α x₀ n) - (1 - α n) • p) + (α n • u - α n • p) := by
          rw [add_smul]; abel
  rw [hsplit, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Step 4 (single-step squared-norm inequality)**:
$$\|x_{n+1} - p\|^2 \le (1 - \alpha_n)\|x_n - p\|^2 +
\alpha_n \bigl(2 (1 - \alpha_n)\langle T x_n - p, u - p\rangle + \alpha_n \|u - p\|^2\bigr).$$ -/
theorem norm_halpernIterate_succ_sub_sq_le {D : Set H} (hD_conv : Convex ℝ D) {T : H → H}
    (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T) {u : H} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) {x₀ : H} (hx₀ : x₀ ∈ D)
    {p : H} (hp : p ∈ Function.fixedPoints T ∩ D) (n : ℕ) :
    ‖halpernIterate T u α x₀ (n + 1) - p‖ ^ 2 ≤
      (1 - α n) * ‖halpernIterate T u α x₀ n - p‖ ^ 2 +
        α n * (2 * (1 - α n) * ⟪T (halpernIterate T u α x₀ n) - p, u - p⟫_ℝ +
          α n * ‖u - p‖ ^ 2) := by
  have hx_mem : halpernIterate T u α x₀ n ∈ D := halpernIterate_mem hD_conv hT_maps hu hα hx₀ n
  have h1_nonneg : 0 ≤ 1 - α n := sub_nonneg.mpr (hα n).2
  have h1_le : 1 - α n ≤ 1 := sub_le_self 1 (hα n).1
  have hT_sq : ‖T (halpernIterate T u α x₀ n) - p‖ ^ 2 ≤ ‖halpernIterate T u α x₀ n - p‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖T (halpernIterate T u α x₀ n) - p‖
        = ‖T (halpernIterate T u α x₀ n) - T p‖ := by rw [hp.1.eq]
      _ ≤ ‖halpernIterate T u α x₀ n - p‖ := hT hx_mem hp.2
  have hsq_le : (1 - α n) ^ 2 ≤ 1 - α n := by
    rw [sq]
    exact mul_le_of_le_one_right h1_nonneg h1_le
  rw [norm_halpernIterate_succ_sub_sq_eq]
  calc (1 - α n) ^ 2 * ‖T (halpernIterate T u α x₀ n) - p‖ ^ 2 +
          2 * α n * (1 - α n) * ⟪T (halpernIterate T u α x₀ n) - p, u - p⟫_ℝ +
          α n ^ 2 * ‖u - p‖ ^ 2
      ≤ (1 - α n) * ‖halpernIterate T u α x₀ n - p‖ ^ 2 +
          2 * α n * (1 - α n) * ⟪T (halpernIterate T u α x₀ n) - p, u - p⟫_ℝ +
          α n ^ 2 * ‖u - p‖ ^ 2 := by
        gcongr
    _ = (1 - α n) * ‖halpernIterate T u α x₀ n - p‖ ^ 2 +
          α n * (2 * (1 - α n) * ⟪T (halpernIterate T u α x₀ n) - p, u - p⟫_ℝ +
            α n * ‖u - p‖ ^ 2) := by ring

/-- **Step 4 (exponential tail bound for $x_0 = u$)**: for every $\varepsilon > 0$, there exists
$m \in \mathbb{N}$ such that for all $n \ge m$,
$$\|x_{n+1} - p\|^2 \le 3 \varepsilon + \|x_m - p\|^2 \exp\Bigl(-\sum_{k=m}^n \alpha_k\Bigr).$$ -/
theorem halpernIterate_anchor_step4_bound [CompleteSpace H] {D : Set H} (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) {T : H → H} (hT_maps : Set.MapsTo T D D)
    (hT : IsNonexpansiveOn D T) {u : H} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα1 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hα2 : Filter.Tendsto α Filter.atTop (nhds 0))
    (hα3 : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) Filter.atTop Filter.atTop)
    (hα4 : Summable (fun n ↦ |α (n + 1) - α n|))
    {p : H} (hp : p ∈ Function.fixedPoints T ∩ D)
    (hp_proj : ‖u - p‖ = ⨅ w : ↥(Function.fixedPoints T ∩ D), ‖u - w‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m,
      ‖halpernIterate T u α u (n + 1) - p‖ ^ 2 ≤
        3 * ε +
          ‖halpernIterate T u α u m - p‖ ^ 2 * Real.exp (-∑ k ∈ Finset.Icc m n, α k) := by
  have hlim := limsup_inner_halpernIterate_sub_le_zero hD_closed hD_conv hT_maps hT hu hα1 hα2 hα3
    hα4 hp hp_proj
  have hbdd := (isBoundedUnder_inner_halpernIterate hD_conv hT_maps hT hu hα1 hp).1
  have hev1 : ∀ᶠ n in Filter.atTop,
      ⟪T (halpernIterate T u α u n) - p, u - p⟫_ℝ < ε :=
    Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hε) hbdd
  have hev2 : ∀ᶠ n in Filter.atTop, α n * ‖u - p‖ ^ 2 < ε := by
    have hmul : Filter.Tendsto (fun n ↦ α n * ‖u - p‖ ^ 2) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hα2.mul_const (‖u - p‖ ^ 2)
    exact (tendsto_order.1 hmul).2 ε hε
  obtain ⟨m, hm⟩ := (hev1.and hev2).exists_forall_of_atTop
  have h3ε : 0 ≤ 3 * ε := by positivity
  refine ⟨m, ?_⟩
  refine le_add_mul_exp_neg_sum_of_le_one_sub_mul_add
    (s := fun k ↦ ‖halpernIterate T u α u k - p‖ ^ 2) (m := m) (C := 3 * ε)
    (fun _ ↦ sq_nonneg _) hα1 h3ε fun n hn ↦ ?_
  obtain ⟨hinner_lt, hnorm_lt⟩ := hm n hn
  have h1_nonneg : 0 ≤ 1 - α n := sub_nonneg.mpr (hα1 n).2
  have h1_le : 1 - α n ≤ 1 := sub_le_self 1 (hα1 n).1
  have hC_step :
      2 * (1 - α n) * ⟪T (halpernIterate T u α u n) - p, u - p⟫_ℝ + α n * ‖u - p‖ ^ 2 ≤
        3 * ε := by
    have h1 : 2 * (1 - α n) * ⟪T (halpernIterate T u α u n) - p, u - p⟫_ℝ ≤ 2 * ε := by
      calc 2 * (1 - α n) * ⟪T (halpernIterate T u α u n) - p, u - p⟫_ℝ
          ≤ 2 * (1 - α n) * ε := mul_le_mul_of_nonneg_left hinner_lt.le (by positivity)
        _ ≤ 2 * 1 * ε := by gcongr
        _ = 2 * ε := by ring
    linarith
  calc ‖halpernIterate T u α u (n + 1) - p‖ ^ 2
      ≤ (1 - α n) * ‖halpernIterate T u α u n - p‖ ^ 2 +
          α n * (2 * (1 - α n) * ⟪T (halpernIterate T u α u n) - p, u - p⟫_ℝ +
            α n * ‖u - p‖ ^ 2) :=
        norm_halpernIterate_succ_sub_sq_le hD_conv hT_maps hT hu hα1 hu hp n
    _ ≤ (1 - α n) * ‖halpernIterate T u α u n - p‖ ^ 2 + α n * (3 * ε) := by
        gcongr
        exact (hα1 n).1

/-- **Case 1 convergence ($x_0 = u$)**: the Halpern sequence `halpernIterate T u α u` converges
strongly to the projection $p = P_{\mathrm{Fix}(T) \cap D}(u)$. -/
theorem tendsto_halpernIterate_anchor [CompleteSpace H] {D : Set H} (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) {T : H → H} (hT_maps : Set.MapsTo T D D)
    (hT : IsNonexpansiveOn D T) {u : H} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα1 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hα2 : Filter.Tendsto α Filter.atTop (nhds 0))
    (hα3 : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) Filter.atTop Filter.atTop)
    (hα4 : Summable (fun n ↦ |α (n + 1) - α n|))
    {p : H} (hp : p ∈ Function.fixedPoints T ∩ D)
    (hp_proj : ‖u - p‖ = ⨅ w : ↥(Function.fixedPoints T ∩ D), ‖u - w‖) :
    Filter.Tendsto (halpernIterate T u α u) Filter.atTop (nhds p) := by
  have hsq_tend :
      Filter.Tendsto (fun k ↦ ‖halpernIterate T u α u k - p‖ ^ 2) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let ε : ℝ := δ / 4
    have hε : 0 < ε := by positivity
    obtain ⟨m, hm⟩ :=
      halpernIterate_anchor_step4_bound hD_closed hD_conv hT_maps hT hu hα1 hα2 hα3 hα4
        hp hp_proj hε
    have hexp_tend :
        Filter.Tendsto
          (fun n ↦
            ‖halpernIterate T u α u m - p‖ ^ 2 *
              Real.exp (-(∑ k ∈ Finset.range (n + 1), α k - ∑ k ∈ Finset.range m, α k)))
          Filter.atTop (nhds 0) := by
      have hsucc : Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), α k)
          Filter.atTop Filter.atTop := hα3.comp (Filter.tendsto_add_atTop_nat 1)
      have hsub :
          Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), α k - ∑ k ∈ Finset.range m, α k)
            Filter.atTop Filter.atTop := by
        simpa only [sub_eq_add_neg] using
          Filter.tendsto_atTop_add_const_right Filter.atTop (-∑ k ∈ Finset.range m, α k) hsucc
      have hexp := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsub)
      simpa only [Function.comp_def, mul_zero] using
        hexp.const_mul (‖halpernIterate T u α u m - p‖ ^ 2)
    have hexp_ev :
        ∀ᶠ n in Filter.atTop,
          ‖halpernIterate T u α u m - p‖ ^ 2 *
            Real.exp (-(∑ k ∈ Finset.range (n + 1), α k - ∑ k ∈ Finset.range m, α k)) < ε :=
      (tendsto_order.1 hexp_tend).2 ε hε
    obtain ⟨N, hN⟩ := (Filter.eventually_ge_atTop m |>.and hexp_ev).exists_forall_of_atTop
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    cases k with
    | zero => omega
    | succ n =>
      have hnN : N ≤ n := Nat.succ_le_succ_iff.mp hk
      obtain ⟨hmn, hn_exp⟩ := hN n hnN
      have hIcc : ∑ j ∈ Finset.Icc m n, α j =
          ∑ j ∈ Finset.range (n + 1), α j - ∑ j ∈ Finset.range m, α j := by
        have hsplit := Finset.sum_range_add_sum_Ico α (show m ≤ n + 1 by omega)
        rw [Finset.Ico_add_one_right_eq_Icc] at hsplit
        linarith
      have hbound := hm n hmn
      rw [hIcc] at hbound
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      have h4ε : 4 * ε = δ := by dsimp only [ε]; ring
      linarith
  have hnorm_tend :
      Filter.Tendsto (fun k ↦ ‖halpernIterate T u α u k - p‖) Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend

end AnchorCase

/-! ### Case 2 and Main Convergence Theorems -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Main theorem (functional iteration form)**: for any closed convex
subset $D \subseteq H$, nonexpansive self-map $T : D \to D$ with $\mathrm{Fix}(T) \cap D$
nonempty, anchor $u \in D$, initial point $x_0 \in D$, and weights $\alpha_n \in [0, 1]$
satisfying $\alpha_n \to 0$, $\sum \alpha_n = +\infty$, and
$\sum |\alpha_{n+1} - \alpha_n| < +\infty$, the Halpern sequence `halpernIterate T u α x₀`
converges strongly to the unique point $p = P_{\mathrm{Fix}(T) \cap D}(u)$. -/
theorem halpern_convergence_iterate {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {T : H → H} (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T)
    (hfix : (Function.fixedPoints T ∩ D).Nonempty) {u : H} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα1 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hα2 : Filter.Tendsto α Filter.atTop (nhds 0))
    (hα3 : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) Filter.atTop Filter.atTop)
    (hα4 : Summable (fun n ↦ |α (n + 1) - α n|)) {x₀ : H} (hx₀ : x₀ ∈ D) :
    ∃! p : H,
      p ∈ Function.fixedPoints T ∩ D ∧
        Filter.Tendsto (halpernIterate T u α x₀) Filter.atTop (nhds p) ∧
        ‖u - p‖ = ⨅ w : ↥(Function.fixedPoints T ∩ D), ‖u - w‖ := by
  obtain ⟨p, hp, hp_proj, _⟩ := exists_proj_fixedPoints_inter hD_closed hD_conv hT hfix u
  have hp_lim : Filter.Tendsto (halpernIterate T u α x₀) Filter.atTop (nhds p) := by
    have hanchor : Filter.Tendsto (halpernIterate T u α u) Filter.atTop (nhds p) :=
      tendsto_halpernIterate_anchor hD_closed hD_conv hT_maps hT hu hα1 hα2 hα3 hα4 hp hp_proj
    have hT_lip : LipschitzOnWith 1 T D := lipschitzOnWith_one_iff_isNonexpansiveOn.mpr hT
    have hsync :
        Filter.Tendsto (fun n ↦ halpernIterate T u α x₀ n - halpernIterate T u α u n)
          Filter.atTop (nhds 0) :=
      tendsto_sub_halpernIterate_zero hD_conv hT_maps hT_lip hu hα1 hα3 hx₀ hu
    have hadd := hsync.add hanchor
    rw [zero_add] at hadd
    exact hadd.congr fun n ↦ sub_add_cancel _ _
  refine ⟨p, ⟨hp, hp_lim, hp_proj⟩, fun q ⟨_, hq_lim, _⟩ ↦ ?_⟩
  exact tendsto_nhds_unique hq_lim hp_lim

/-- **Main theorem**: convergence of a bundled `alg : Halpern T`
trajectory to the unique projection $p = P_{\mathrm{Fix}(T) \cap D}(u)$ in an arbitrary real
Hilbert space $H$ under $\alpha_n \in [0, 1]$, $\alpha_n \to 0$, $\sum \alpha_n = +\infty$, and
$\sum |\alpha_{n+1} - \alpha_n| < +\infty$. -/
theorem halpern_convergence {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {T : H → H} (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T)
    (hfix : (Function.fixedPoints T ∩ D).Nonempty) (alg : Halpern T)
    (hx₀ : alg.x₀ ∈ D) (hu : alg.u ∈ D)
    (hα1 : ∀ n, alg.α n ∈ Set.Icc (0 : ℝ) 1)
    (hα2 : Filter.Tendsto alg.α Filter.atTop (nhds 0))
    (hα3 : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, alg.α k) Filter.atTop Filter.atTop)
    (hα4 : Summable (fun n ↦ |alg.α (n + 1) - alg.α n|)) :
    ∃! p : H,
      p ∈ Function.fixedPoints T ∩ D ∧
        Filter.Tendsto alg.x Filter.atTop (nhds p) ∧
        ‖alg.u - p‖ = ⨅ w : ↥(Function.fixedPoints T ∩ D), ‖alg.u - w‖ := by
  rw [alg.x_eq_halpernIterate]
  exact halpern_convergence_iterate hD_closed hD_conv hT_maps hT hfix hu hα1 hα2 hα3 hα4 hx₀

end MainTheorems

/-! ### Concrete Non-Anchor Joint-Satisfiability Example on `ℓ²(ℕ, ℝ)` -/

section ConcreteExample

/-- Concrete non-anchor (`x₀ ≠ u`) `Halpern` trajectory on `lp (fun _ : ℕ ↦ ℝ) 2` for the
nonexpansive reflection $T(x) = -x$, with $u = e_0$, $x_0 = -e_0$, and
$\alpha_k = 1 / (k + 2)$. -/
@[expose]
noncomputable def halpernNegLp :
    Halpern (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -x) where
  x₀ := -(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)
  u := (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)
  x := halpernIterate (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -x)
    (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)
    (fun k ↦ 1 / ((k : ℝ) + 2))
    (-(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2))
  α := fun k ↦ 1 / ((k : ℝ) + 2)
  initial_value := halpernIterate_zero _ _ _ _
  update := halpernIterate_succ _ _ _ _

/-- Definitional equality for `halpernNegLp`. -/
theorem halpernNegLp_def :
    halpernNegLp =
      Halpern.mk
        (-(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2))
        (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)
        (halpernIterate (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -x)
          (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)
          (fun k ↦ 1 / ((k : ℝ) + 2))
          (-(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)))
        (fun k ↦ 1 / ((k : ℝ) + 2))
        (halpernIterate_zero _ _ _ _)
        (halpernIterate_succ _ _ _ _) :=
  rfl

/-- Initial point of `halpernNegLp`. -/
@[simp]
theorem halpernNegLp_x₀ :
    halpernNegLp.x₀ = -(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) :=
  rfl

/-- Anchor point of `halpernNegLp`. -/
@[simp]
theorem halpernNegLp_u :
    halpernNegLp.u = (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) :=
  rfl

/-- Weight sequence of `halpernNegLp`. -/
@[simp]
theorem halpernNegLp_α (k : ℕ) :
    halpernNegLp.α k = 1 / ((k : ℝ) + 2) :=
  rfl

/-- Trajectory formula of `halpernNegLp`. -/
@[simp]
theorem halpernNegLp_x :
    halpernNegLp.x =
      halpernIterate (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -x)
        (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)
        (fun k ↦ 1 / ((k : ℝ) + 2))
        (-(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) :=
  rfl

/-- Joint satisfiability of all hypotheses of `halpern_convergence` on the infinite-dimensional
Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` with $D = \overline{B}(0, 1)$, $T(x) = -x$, $u = e_0$,
$x_0 = -e_0 \ne u$ (Case 2), and $\alpha_k = 1 / (k + 2)$, together with convergence
`halpernNegLp.x → 0`. -/
theorem halpern_neg_lp_closedBall :
    halpernNegLp.x₀ ≠ halpernNegLp.u ∧
      halpernNegLp.x₀ ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∧
      halpernNegLp.u ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∧
      (∀ n, halpernNegLp.α n ∈ Set.Icc (0 : ℝ) 1) ∧
      Filter.Tendsto halpernNegLp.α Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, halpernNegLp.α k)
        Filter.atTop Filter.atTop ∧
      Summable (fun n ↦ |halpernNegLp.α (n + 1) - halpernNegLp.α n|) ∧
      Filter.Tendsto halpernNegLp.x Filter.atTop (nhds 0) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let D : Set H := Metric.closedBall 0 1
  let T : H → H := fun x ↦ -x
  let u : H := lp.single 2 0 (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := norm_lp_single_one 0
  have hne : halpernNegLp.x₀ ≠ halpernNegLp.u := by
    intro h
    rw [halpernNegLp_x₀, halpernNegLp_u] at h
    have h1 : (-u : H) = u := h
    have h2u : (2 : ℝ) • u = 0 := by
      rw [two_smul, ← sub_neg_eq_add, h1, sub_self]
    have hu0 : u = 0 := (smul_eq_zero.mp h2u).resolve_left two_ne_zero
    have hcontra : (1 : ℝ) = 0 := by rw [← hu_norm, hu0, norm_zero]
    exact one_ne_zero hcontra
  have hx₀ : halpernNegLp.x₀ ∈ D := by
    rw [halpernNegLp_x₀]
    change -u ∈ Metric.closedBall (0 : H) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hu_norm]
  have hu : halpernNegLp.u ∈ D := by
    rw [halpernNegLp_u]
    change u ∈ Metric.closedBall (0 : H) 1
    rw [Metric.mem_closedBall, dist_zero_right, hu_norm]
  have hα1 : ∀ n, halpernNegLp.α n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    simp only [halpernNegLp_α, Set.mem_Icc]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    constructor
    · positivity
    · exact div_le_one_of_le₀ hn (by positivity)
  have hα2 : Filter.Tendsto halpernNegLp.α Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))
        Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    refine h.congr fun n ↦ ?_
    simp only [halpernNegLp_α, Nat.cast_add, Nat.cast_one]
    ring
  have hα3 :
      Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, halpernNegLp.α k)
        Filter.atTop Filter.atTop := by
    rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg]
    · intro hsum
      have hsum' : Summable (fun n ↦ halpernNegLp.α n) := hsum
      have hshift : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) := by
        simpa only [halpernNegLp_α] using hsum'
      have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
        refine hshift.congr fun n ↦ ?_
        push_cast
        rfl
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp hnat)
    · exact fun k ↦ (hα1 k).1
  have hα4 : Summable (fun n ↦ |halpernNegLp.α (n + 1) - halpernNegLp.α n|) := by
    have habs :
        (fun n ↦ |halpernNegLp.α (n + 1) - halpernNegLp.α n|) =
          fun n ↦ halpernNegLp.α n - halpernNegLp.α (n + 1) := by
      ext n
      have hle : halpernNegLp.α (n + 1) ≤ halpernNegLp.α n := by
        simp only [halpernNegLp_α, Nat.cast_add, Nat.cast_one]
        gcongr
        linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    rw [habs]
    refine summable_of_sum_range_le (c := halpernNegLp.α 0) (fun n ↦ ?_) fun N ↦ ?_
    · simp only [halpernNegLp_α, Nat.cast_add, Nat.cast_one, sub_nonneg]
      gcongr
      linarith
    · rw [Finset.sum_range_sub']
      linarith [(hα1 N).1]
  have hD_closed : IsClosed D := Metric.isClosed_closedBall
  have hD_conv : Convex ℝ D := convex_closedBall (0 : H) 1
  have hT_maps : Set.MapsTo T D D := fun x hx ↦ by
    change -x ∈ Metric.closedBall (0 : H) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
    simpa only [D, Metric.mem_closedBall, dist_zero_right] using hx
  have hT : IsNonexpansiveOn D T := fun x _ y _ ↦ by
    change ‖-x - (-y)‖ ≤ ‖x - y‖
    have hsub : -x - (-y) = -(x - y) := by abel
    rw [hsub, norm_neg]
  have h0_mem : (0 : H) ∈ Function.fixedPoints T ∩ D := by
    refine ⟨?_, Metric.mem_closedBall_self zero_le_one⟩
    change -(0 : H) = 0
    exact neg_zero
  obtain ⟨p, ⟨⟨hp_fix, _⟩, hp_lim, _⟩, _⟩ :=
    halpern_convergence hD_closed hD_conv hT_maps hT ⟨0, h0_mem⟩ halpernNegLp
      hx₀ hu hα1 hα2 hα3 hα4
  have hp0 : p = 0 := by
    have hneg : (-p : H) = p := hp_fix
    have h2p : (2 : ℝ) • p = 0 := by
      rw [two_smul, ← sub_neg_eq_add, hneg, sub_self]
    exact (smul_eq_zero.mp h2p).resolve_left two_ne_zero
  rw [hp0] at hp_lim
  exact ⟨hne, hx₀, hu, hα1, hα2, hα3, hα4, hp_lim⟩

end ConcreteExample

end Papers.arxiv_2602_17064
