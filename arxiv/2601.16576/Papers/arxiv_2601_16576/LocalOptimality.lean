module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Geremew, V. S. T. Long,
   N. M. Nam, and A. Solano-Herrera, "Solving Regularized Multifacility Location
   Problems with Unknown Number of Centers via Difference-of-Convex Optimization",
   arXiv:2601.16576 (v1), https://arxiv.org/abs/2601.16576. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2601_16576/README.md. -/

public import Papers.arxiv_2601_16576.Defs

import Mathlib.Analysis.Convex.Extrema

/-!
# Local Optimal Solutions and Necessary Optimality Conditions

Local stability of nearest-center and cluster assignments under row-wise perturbations, convex
component subproblems and first-order necessary conditions for local optimal solutions of the
regularized gauge multifacility location problem, and one-dimensional counterexamples showing
non-sufficiency of componentwise optimality and strict inclusion of global minimizers in local
minimizers.

## Main declarations

* Nearest-center stability:
  `Papers.arxiv_2601_16576.card_nearestCenterIndices_eq_one_iff_subsingleton`,
  `Papers.arxiv_2601_16576.clusterIndexSet_eq_of_nearestCenterIndices_eq`,
  `Papers.arxiv_2601_16576.attractiveSet_eq_of_nearestCenterIndices_eq`,
  `Papers.arxiv_2601_16576.exists_ball_nearestCenterIndices_eq`.
* Componentwise convex subproblems and local optimality:
  `Papers.arxiv_2601_16576.localSubproblemObjective`,
  `Papers.arxiv_2601_16576.localSubproblemObjective_zero_lam`,
  `Papers.arxiv_2601_16576.convexOn_univ_localSubproblemObjective`,
  `Papers.arxiv_2601_16576.isMinOn_localSubproblemObjective_of_localMin`,
  `Papers.arxiv_2601_16576.localSubproblemObjective_self_le`,
  `Papers.arxiv_2601_16576.IsStrictLocalMin`,
  `Papers.arxiv_2601_16576.IsStrictLocalMin.isLocalMin`.
* Non-optimality benchmark (`\lambda = 1 / 2`, two demand points):
  `Papers.arxiv_2601_16576.ex214Data`, `Papers.arxiv_2601_16576.ex214Xbar`,
  `Papers.arxiv_2601_16576.objective_ex214Xbar`,
  `Papers.arxiv_2601_16576.card_nearestCenterIndices_ex214Xbar`,
  `Papers.arxiv_2601_16576.argmin_localSubproblemObjective_ex214_zero`,
  `Papers.arxiv_2601_16576.argmin_localSubproblemObjective_ex214_one`,
  `Papers.arxiv_2601_16576.objective_ex214_perturb`,
  `Papers.arxiv_2601_16576.objective_ex214_perturb_lt`,
  `Papers.arxiv_2601_16576.not_mem_localMinimizerSet_ex214Xbar`.
* Strict local vs global minimizers (`0 < \lambda < 1 / 6`, three demand points):
  `Papers.arxiv_2601_16576.ex215Data`, `Papers.arxiv_2601_16576.ex215Xbar`,
  `Papers.arxiv_2601_16576.ex215X0`,
  `Papers.arxiv_2601_16576.clusterIndexSet_ex215Xbar_zero`,
  `Papers.arxiv_2601_16576.clusterIndexSet_ex215Xbar_one`,
  `Papers.arxiv_2601_16576.objective_ex215Xbar`,
  `Papers.arxiv_2601_16576.objective_ex215X0`,
  `Papers.arxiv_2601_16576.isStrictLocalMin_objective_ex215Xbar`,
  `Papers.arxiv_2601_16576.mem_localMinimizerSet_ex215Xbar`,
  `Papers.arxiv_2601_16576.objective_ex215X0_lt_objective_ex215Xbar_iff`,
  `Papers.arxiv_2601_16576.objective_ex215X0_lt_objective_ex215Xbar`,
  `Papers.arxiv_2601_16576.not_mem_globalMinimizerSet_ex215Xbar`,
  `Papers.arxiv_2601_16576.globalMinimizerSet_ssubset_localMinimizerSet_ex215`.

## Source correspondence

* `\label{lem:Li-stable}`:
  `Papers.arxiv_2601_16576.card_nearestCenterIndices_eq_one_iff_subsingleton`,
  `Papers.arxiv_2601_16576.exists_ball_nearestCenterIndices_eq`,
  `Papers.arxiv_2601_16576.clusterIndexSet_eq_of_nearestCenterIndices_eq`,
  `Papers.arxiv_2601_16576.attractiveSet_eq_of_nearestCenterIndices_eq`.
* `\label{thm:local}`, `\label{eq:phi-ell}`:
  `Papers.arxiv_2601_16576.localSubproblemObjective`,
  `Papers.arxiv_2601_16576.localSubproblemObjective_zero_lam`,
  `Papers.arxiv_2601_16576.convexOn_univ_localSubproblemObjective`,
  `Papers.arxiv_2601_16576.isMinOn_localSubproblemObjective_of_localMin`,
  `Papers.arxiv_2601_16576.localSubproblemObjective_self_le`.
* `\label{ex:local-thm-lambda-1/2}`: `Papers.arxiv_2601_16576.ex214Data`,
  `Papers.arxiv_2601_16576.ex214Xbar`, `Papers.arxiv_2601_16576.objective_ex214Xbar`,
  `Papers.arxiv_2601_16576.card_nearestCenterIndices_ex214Xbar`,
  `Papers.arxiv_2601_16576.argmin_localSubproblemObjective_ex214_zero`,
  `Papers.arxiv_2601_16576.argmin_localSubproblemObjective_ex214_one`,
  `Papers.arxiv_2601_16576.objective_ex214_perturb`,
  `Papers.arxiv_2601_16576.objective_ex214_perturb_lt`,
  `Papers.arxiv_2601_16576.not_mem_localMinimizerSet_ex214Xbar`.
* `\label{ex:local-lambda>0}`: `Papers.arxiv_2601_16576.ex215Data`,
  `Papers.arxiv_2601_16576.ex215Xbar`, `Papers.arxiv_2601_16576.ex215X0`,
  `Papers.arxiv_2601_16576.clusterIndexSet_ex215Xbar_zero`,
  `Papers.arxiv_2601_16576.clusterIndexSet_ex215Xbar_one`,
  `Papers.arxiv_2601_16576.isStrictLocalMin_objective_ex215Xbar`,
  `Papers.arxiv_2601_16576.mem_localMinimizerSet_ex215Xbar`,
  `Papers.arxiv_2601_16576.objective_ex215Xbar`,
  `Papers.arxiv_2601_16576.objective_ex215X0`,
  `Papers.arxiv_2601_16576.objective_ex215X0_lt_objective_ex215Xbar_iff`,
  `Papers.arxiv_2601_16576.objective_ex215X0_lt_objective_ex215Xbar`,
  `Papers.arxiv_2601_16576.not_mem_globalMinimizerSet_ex215Xbar`,
  `Papers.arxiv_2601_16576.globalMinimizerSet_ssubset_localMinimizerSet_ex215`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_16576

open Set Filter
open scoped InnerProductSpace Pointwise Topology

/-! ### 1. Local stability of nearest-center and cluster assignments -/

section Stability
variable {n k d : ℕ} [NeZero k]

/-- For each demand index `i`, `nearestCenterIndices F A Xbar i` has cardinality `1` if and only if
its underlying set is a subsingleton. -/
theorem card_nearestCenterIndices_eq_one_iff_subsingleton
    (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (Xbar : EuclideanMatrix k d) (i : Fin n) :
    (nearestCenterIndices F A Xbar i).card = 1 ↔
      (nearestCenterIndices F A Xbar i : Set (Fin k)).Subsingleton := by
  have hpos : 1 ≤ (nearestCenterIndices F A Xbar i).card :=
    Finset.one_le_card.mpr (nonempty_nearestCenterIndices F A Xbar i)
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (Finset.card_le_one.mpr fun a ha b hb ↦ h ha hb) hpos⟩
  obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.mp h
  rw [hℓ, Finset.coe_singleton]; exact Set.subsingleton_singleton

/-- Equality of all nearest-center index sets implies equality of all cluster index sets. -/
theorem clusterIndexSet_eq_of_nearestCenterIndices_eq
    {F : Set (EuclideanSpace ℝ (Fin d))} {A : EuclideanMatrix n d}
    {X Xbar : EuclideanMatrix k d}
    (hL : ∀ i : Fin n, nearestCenterIndices F A X i = nearestCenterIndices F A Xbar i)
    (ℓ : Fin k) :
    clusterIndexSet F A X ℓ = clusterIndexSet F A Xbar ℓ := by
  ext i; rw [mem_clusterIndexSet_iff_mem_nearestCenterIndices,
    mem_clusterIndexSet_iff_mem_nearestCenterIndices, hL i]

/-- Equality of all nearest-center index sets implies equality of all attractive demand sets. -/
theorem attractiveSet_eq_of_nearestCenterIndices_eq
    {F : Set (EuclideanSpace ℝ (Fin d))} {A : EuclideanMatrix n d}
    {X Xbar : EuclideanMatrix k d}
    (hL : ∀ i : Fin n, nearestCenterIndices F A X i = nearestCenterIndices F A Xbar i)
    (ℓ : Fin k) :
    attractiveSet F A X ℓ = attractiveSet F A Xbar ℓ := by
  rw [← image_coe_clusterIndexSet_eq_attractiveSet, ← image_coe_clusterIndexSet_eq_attractiveSet,
    clusterIndexSet_eq_of_nearestCenterIndices_eq hL ℓ]

/-- When every demand point has a unique nearest center at `Xbar`, all nearest-center index sets,
cluster index sets, and attractive demand sets are locally constant on a row-wise Euclidean ball
around `Xbar`. -/
theorem exists_ball_nearestCenterIndices_eq {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFconv : Convex ℝ F) (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F)
    (A : EuclideanMatrix n d) (Xbar : EuclideanMatrix k d)
    (hSingle : ∀ i : Fin n, (nearestCenterIndices F A Xbar i).card = 1) :
    ∃ ε > 0, ∀ X : EuclideanMatrix k d, (∀ ℓ : Fin k, ‖X ℓ - Xbar ℓ‖ < ε) →
      (∀ i : Fin n, nearestCenterIndices F A X i = nearestCenterIndices F A Xbar i) ∧
      (∀ ℓ : Fin k, clusterIndexSet F A X ℓ = clusterIndexSet F A Xbar ℓ ∧
        attractiveSet F A X ℓ = attractiveSet F A Xbar ℓ) := by
  classical
  set L : ℝ := setMaxNorm (polarSet F)
  have hL_nn : 0 ≤ L := setMaxNorm_nonneg (nonempty_polarSet F)
  have hden_pos : 0 < 2 * (L + 1) := by linarith
  let gap : Fin n × Fin k → ℝ := fun p ↦
    (gauge F (Xbar p.2 - A p.1) -
      Finset.univ.inf' Finset.univ_nonempty (fun r : Fin k ↦ gauge F (Xbar r - A p.1))) /
      (2 * (L + 1))
  let P : Finset (Fin n × Fin k) :=
    Finset.univ.filter (fun p : Fin n × Fin k ↦ p.2 ∉ nearestCenterIndices F A Xbar p.1)
  let S : Finset ℝ := insert 1 (P.image gap)
  have hSne : S.Nonempty := Finset.insert_nonempty 1 (P.image gap)
  let ε : ℝ := S.min' hSne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]; intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzP
    · exact zero_lt_one
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hzP
      have hp_not : p.2 ∉ nearestCenterIndices F A Xbar p.1 := (Finset.mem_filter.mp hp).2
      rw [mem_nearestCenterIndices_iff, apply_mem_attractiveSet_iff] at hp_not
      have hle := Finset.inf'_le (fun r : Fin k ↦ gauge F (Xbar r - A p.1)) (Finset.mem_univ p.2)
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hp_not))) hden_pos
  refine ⟨ε, hε_pos, fun X hX ↦ ?_⟩
  have hL_eq : ∀ i : Fin n, nearestCenterIndices F A X i = nearestCenterIndices F A Xbar i := by
    intro i
    obtain ⟨ℓ₀, hℓ₀⟩ := Finset.card_eq_one.mp (hSingle i)
    have hℓ₀_mem : ℓ₀ ∈ nearestCenterIndices F A Xbar i := hℓ₀ ▸ Finset.mem_singleton_self ℓ₀
    have hmin₀ : gauge F (Xbar ℓ₀ - A i) =
        Finset.univ.inf' Finset.univ_nonempty (fun r : Fin k ↦ gauge F (Xbar r - A i)) :=
      apply_mem_attractiveSet_iff.mp (mem_nearestCenterIndices_iff.mp hℓ₀_mem)
    have hlip : ∀ s : Fin k, |gauge F (X s - A i) - gauge F (Xbar s - A i)| < (L + 1) * ε := by
      intro s
      have hb := abs_gauge_sub_gauge_le_polarNorm hFconv hF0 (X s - A i) (Xbar s - A i)
      rw [sub_sub_sub_cancel_right] at hb
      nlinarith [hX s, norm_nonneg (X s - Xbar s)]
    have hstrict : ∀ r : Fin k, r ≠ ℓ₀ → gauge F (X ℓ₀ - A i) < gauge F (X r - A i) := by
      intro r hr
      have hr_not : r ∉ nearestCenterIndices F A Xbar i := by
        rw [hℓ₀, Finset.mem_singleton]; exact hr
      have hε_le : ε ≤ gap (i, r) := Finset.min'_le S (gap (i, r))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gap
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, r), hr_not⟩)))
      have h1 := (le_div_iff₀ hden_pos).mp hε_le
      linarith [(abs_lt.mp (hlip ℓ₀)).2, (abs_lt.mp (hlip r)).1]
    have hinfX : Finset.univ.inf' Finset.univ_nonempty (fun r : Fin k ↦ gauge F (X r - A i)) =
        gauge F (X ℓ₀ - A i) := by
      refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ ℓ₀)) (Finset.le_inf' _ _ fun r _ ↦ ?_)
      rcases eq_or_ne r ℓ₀ with rfl | hr
      · exact le_rfl
      · exact (hstrict r hr).le
    rw [hℓ₀]; ext r
    rw [mem_nearestCenterIndices_iff, apply_mem_attractiveSet_iff, hinfX, Finset.mem_singleton]
    exact ⟨fun heq ↦ by_contra fun hr ↦ (hstrict r hr).ne' heq, fun hr ↦ hr ▸ rfl⟩
  exact ⟨hL_eq, fun ℓ ↦ ⟨clusterIndexSet_eq_of_nearestCenterIndices_eq hL_eq ℓ,
    attractiveSet_eq_of_nearestCenterIndices_eq hL_eq ℓ⟩⟩

end Stability

/-! ### 2. Componentwise convex subproblems and necessary local optimality condition -/

section RowUpdate
variable {k d : ℕ}

private noncomputable def updateRow (Xbar : EuclideanMatrix k d) (ℓ : Fin k)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanMatrix k d :=
  WithLp.toLp 2 (fun r ↦ if r = ℓ then x else Xbar r)

private lemma updateRow_self (Xbar : EuclideanMatrix k d) (ℓ : Fin k)
    (x : EuclideanSpace ℝ (Fin d)) : updateRow Xbar ℓ x ℓ = x := by simp [updateRow]

private lemma updateRow_ne (Xbar : EuclideanMatrix k d) {ℓ r : Fin k}
    (x : EuclideanSpace ℝ (Fin d)) (hr : r ≠ ℓ) : updateRow Xbar ℓ x r = Xbar r := by
  simp [updateRow, hr]

private lemma convex_combo_sub_const {c x y : EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hab : a + b = 1) : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
  calc (a • x + b • y) - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
    _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel

private lemma gauge_sub_combo_le {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFconv : Convex ℝ F) (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F)
    (c x y : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    gauge F ((a • x + b • y) - c) ≤ a * gauge F (x - c) + b * gauge F (y - c) := by
  rw [convex_combo_sub_const hab]
  exact (gauge_add_le_add hFconv hF0 _ _).trans_eq
    (by rw [gauge_smul_nonneg ha, gauge_smul_nonneg hb])

private lemma norm_sub_sq_combo_le (c x y : EuclideanSpace ℝ (Fin d)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(a • x + b • y) - c‖ ^ 2 ≤ a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 := by
  have htri : ‖(a • x + b • y) - c‖ ≤ a * ‖x - c‖ + b * ‖y - c‖ := by
    rw [convex_combo_sub_const hab]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  calc ‖(a • x + b • y) - c‖ ^ 2
      ≤ (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ = a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        subst hb'; ring
    _ ≤ a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x - c‖ - ‖y - c‖))]

end RowUpdate

section LocalSubproblem
variable {n k d : ℕ} [NeZero k]

/-- Componentwise convex objective `\phi_\ell(x)` associated with center index `ℓ` at `Xbar`,
combining gauge distances to `clusterIndexSet F A Xbar ℓ` with quadratic coupling to the remaining
centers of `Xbar`. -/
noncomputable def localSubproblemObjective (F : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (A : EuclideanMatrix n d) (Xbar : EuclideanMatrix k d) (ℓ : Fin k)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ clusterIndexSet F A Xbar ℓ, gauge F (x - A i) +
    (lam * (n : ℝ) / 2) * ∑ j ∈ Finset.univ.erase ℓ, ‖x - Xbar j‖ ^ 2

theorem localSubproblemObjective_def (F : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (A : EuclideanMatrix n d) (Xbar : EuclideanMatrix k d) (ℓ : Fin k)
    (x : EuclideanSpace ℝ (Fin d)) :
    localSubproblemObjective F lam A Xbar ℓ x =
      ∑ i ∈ clusterIndexSet F A Xbar ℓ, gauge F (x - A i) +
        (lam * (n : ℝ) / 2) * ∑ j ∈ Finset.univ.erase ℓ, ‖x - Xbar j‖ ^ 2 := by rfl

@[simp, grind =] theorem localSubproblemObjective_zero_lam
    (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (Xbar : EuclideanMatrix k d) (ℓ : Fin k) (x : EuclideanSpace ℝ (Fin d)) :
    localSubproblemObjective F 0 A Xbar ℓ x =
      ∑ i ∈ clusterIndexSet F A Xbar ℓ, gauge F (x - A i) := by
  simp [localSubproblemObjective_def]

/-- For convex `F` with `0 ∈ interior F` and `0 ≤ lam`, `localSubproblemObjective F lam A Xbar ℓ`
is convex on `Set.univ`. -/
theorem convexOn_univ_localSubproblemObjective {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFconv : Convex ℝ F) (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F)
    {lam : ℝ} (hlam : 0 ≤ lam) (A : EuclideanMatrix n d) (Xbar : EuclideanMatrix k d)
    (ℓ : Fin k) :
    ConvexOn ℝ Set.univ (localSubproblemObjective F lam A Xbar ℓ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [localSubproblemObjective_def, smul_eq_mul]
  have hsum1 : ∑ i ∈ clusterIndexSet F A Xbar ℓ, gauge F ((a • x + b • y) - A i) ≤
      a * ∑ i ∈ clusterIndexSet F A Xbar ℓ, gauge F (x - A i) +
        b * ∑ i ∈ clusterIndexSet F A Xbar ℓ, gauge F (y - A i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ gauge_sub_combo_le hFconv hF0 (A i) x y ha hb hab
  have hsum2 : ∑ j ∈ Finset.univ.erase ℓ, ‖(a • x + b • y) - Xbar j‖ ^ 2 ≤
      a * ∑ j ∈ Finset.univ.erase ℓ, ‖x - Xbar j‖ ^ 2 +
        b * ∑ j ∈ Finset.univ.erase ℓ, ‖y - Xbar j‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ norm_sub_sq_combo_le (Xbar j) x y ha hb hab
  have hc : 0 ≤ lam * (n : ℝ) / 2 := by positivity
  nlinarith

private lemma objective_updateRow_sub_eq (F : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (A : EuclideanMatrix n d) (Xbar : EuclideanMatrix k d) (ℓ : Fin k)
    (x : EuclideanSpace ℝ (Fin d))
    (hL : ∀ i : Fin n,
      nearestCenterIndices F A (updateRow Xbar ℓ x) i = nearestCenterIndices F A Xbar i) :
    objective F lam A (updateRow Xbar ℓ x) - objective F lam A Xbar =
      localSubproblemObjective F lam A Xbar ℓ x -
        localSubproblemObjective F lam A Xbar ℓ (Xbar ℓ) := by
  set Xhat := updateRow Xbar ℓ x
  have hD : dataFidelity F A Xhat - dataFidelity F A Xbar =
      ∑ i ∈ clusterIndexSet F A Xbar ℓ, gauge F (x - A i) -
        ∑ i ∈ clusterIndexSet F A Xbar ℓ, gauge F (Xbar ℓ - A i) := by
    rw [dataFidelity_def, dataFidelity_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.subset_univ (clusterIndexSet F A Xbar ℓ))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hℓ_bar : ℓ ∈ nearestCenterIndices F A Xbar i :=
        mem_clusterIndexSet_iff_mem_nearestCenterIndices.mp hi
      have hℓ_hat : ℓ ∈ nearestCenterIndices F A Xhat i := (hL i).symm ▸ hℓ_bar
      have hbar_eq := (apply_mem_attractiveSet_iff.mp (mem_nearestCenterIndices_iff.mp hℓ_bar)).symm
      have hhat_eq := (apply_mem_attractiveSet_iff.mp (mem_nearestCenterIndices_iff.mp hℓ_hat)).symm
      rw [hbar_eq, hhat_eq, updateRow_self]
    · intro i _ hi_not
      obtain ⟨r, hr_bar⟩ := nonempty_nearestCenterIndices F A Xbar i
      have hr_ne : r ≠ ℓ := fun h ↦
        hi_not (mem_clusterIndexSet_iff_mem_nearestCenterIndices.mpr (h ▸ hr_bar))
      have hr_hat : r ∈ nearestCenterIndices F A Xhat i := (hL i).symm ▸ hr_bar
      have hbar_eq := (apply_mem_attractiveSet_iff.mp (mem_nearestCenterIndices_iff.mp hr_bar)).symm
      have hhat_eq := (apply_mem_attractiveSet_iff.mp (mem_nearestCenterIndices_iff.mp hr_hat)).symm
      rw [hbar_eq, hhat_eq, updateRow_ne Xbar x hr_ne, sub_self]
  have hC : fusionPenalty lam n Xhat - fusionPenalty lam n Xbar =
      (lam * (n : ℝ) / 2) * ∑ j ∈ Finset.univ.erase ℓ, ‖x - Xbar j‖ ^ 2 -
        (lam * (n : ℝ) / 2) * ∑ j ∈ Finset.univ.erase ℓ, ‖Xbar ℓ - Xbar j‖ ^ 2 := by
    rw [fusionPenalty_eq_add_erase lam n Xhat ℓ, fusionPenalty_eq_add_erase lam n Xbar ℓ]
    have h1 : ∑ j ∈ Finset.univ.erase ℓ, ‖Xhat ℓ - Xhat j‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase ℓ, ‖x - Xbar j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [updateRow_self, updateRow_ne Xbar x (Finset.ne_of_mem_erase hj)]
    have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ p.1 ≠ ℓ ∧ p.2 ≠ ℓ),
          ‖Xhat p.1 - Xhat p.2‖ ^ 2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ p.1 ≠ ℓ ∧ p.2 ≠ ℓ),
          ‖Xbar p.1 - Xbar p.2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases (Finset.mem_filter.mp hp).2 with ⟨_, hp1, hp2⟩
      rw [updateRow_ne Xbar x hp1, updateRow_ne Xbar x hp2]
    rw [h1, h2]; ring
  rw [objective_def, objective_def, localSubproblemObjective_def, localSubproblemObjective_def]
  linarith

/-- Necessary condition for local optimality: if every demand point has a unique nearest center at
`Xbar` and `Xbar ∈ localMinimizerSet F lam k A` for `0 ≤ lam`, then each row `Xbar ℓ` is a global
minimizer of `localSubproblemObjective F lam A Xbar ℓ` on `ℝ^d`. -/
theorem isMinOn_localSubproblemObjective_of_localMin
    {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFconv : Convex ℝ F) (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F)
    {lam : ℝ} (hlam : 0 ≤ lam) {A : EuclideanMatrix n d} {Xbar : EuclideanMatrix k d}
    (hSingle : ∀ i : Fin n, (nearestCenterIndices F A Xbar i).card = 1)
    (hLoc : Xbar ∈ localMinimizerSet F lam k A) (ℓ : Fin k) :
    IsMinOn (localSubproblemObjective F lam A Xbar ℓ) Set.univ (Xbar ℓ) := by
  obtain ⟨ε, hε, hStab⟩ := exists_ball_nearestCenterIndices_eq hFconv hF0 A Xbar hSingle
  obtain ⟨δ, hδ, hMin⟩ := mem_localMinimizerSet_iff.mp hLoc
  have hloc_phi : IsLocalMin (localSubproblemObjective F lam A Xbar ℓ) (Xbar ℓ) := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨min ε δ, lt_min hε hδ, fun {x} hx ↦ ?_⟩
    rw [dist_eq_norm] at hx
    have hrow_ε : ∀ r : Fin k, ‖updateRow Xbar ℓ x r - Xbar r‖ < ε := by
      intro r
      rcases eq_or_ne r ℓ with rfl | hr
      · rw [updateRow_self]; exact hx.trans_le (min_le_left ε δ)
      · rw [updateRow_ne Xbar x hr, sub_self, norm_zero]; exact hε
    have hrow_δ : ∀ r : Fin k, ‖updateRow Xbar ℓ x r - Xbar r‖ < δ := by
      intro r
      rcases eq_or_ne r ℓ with rfl | hr
      · rw [updateRow_self]; exact hx.trans_le (min_le_right ε δ)
      · rw [updateRow_ne Xbar x hr, sub_self, norm_zero]; exact hδ
    have hdiff := objective_updateRow_sub_eq F lam A Xbar ℓ x (hStab _ hrow_ε).1
    have hle := hMin (updateRow Xbar ℓ x) hrow_δ
    linarith
  exact isMinOn_univ_iff.mpr (IsMinOn.of_isLocalMin_of_convex_univ hloc_phi
    (convexOn_univ_localSubproblemObjective hFconv hF0 hlam A Xbar ℓ))

/-- Pointwise form of the necessary local optimality condition: under unique nearest-center
assignments and `Xbar ∈ localMinimizerSet F lam k A`, `Xbar ℓ` minimizes
`localSubproblemObjective F lam A Xbar ℓ` over all `x : EuclideanSpace ℝ (Fin d)`. -/
theorem localSubproblemObjective_self_le {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFconv : Convex ℝ F) (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F)
    {lam : ℝ} (hlam : 0 ≤ lam) {A : EuclideanMatrix n d} {Xbar : EuclideanMatrix k d}
    (hSingle : ∀ i : Fin n, (nearestCenterIndices F A Xbar i).card = 1)
    (hLoc : Xbar ∈ localMinimizerSet F lam k A) (ℓ : Fin k)
    (x : EuclideanSpace ℝ (Fin d)) :
    localSubproblemObjective F lam A Xbar ℓ (Xbar ℓ) ≤
      localSubproblemObjective F lam A Xbar ℓ x :=
  isMinOn_localSubproblemObjective_of_localMin hFconv hF0 hlam hSingle hLoc ℓ (mem_univ x)

end LocalSubproblem

/-! ### 3. Strict local minimizers and one-dimensional two-center reduction helpers -/

section StrictLocalMin

/-- Strict local minimizer predicate: `f a < f x` for all `x ≠ a` in a neighborhood of `a`. -/
def IsStrictLocalMin {α β : Type*} [TopologicalSpace α] [LT β] (f : α → β) (a : α) : Prop :=
  ∀ᶠ x in 𝓝[≠] a, f a < f x

theorem isStrictLocalMin_def {α β : Type*} [TopologicalSpace α] [LT β] (f : α → β) (a : α) :
    IsStrictLocalMin f a = (∀ᶠ x in 𝓝[≠] a, f a < f x) := by rfl
@[simp, grind =] theorem isStrictLocalMin_iff {α β : Type*} [TopologicalSpace α] [LT β]
    {f : α → β} {a : α} :
    IsStrictLocalMin f a ↔ ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x := by
  simp [isStrictLocalMin_def, eventually_nhdsWithin_iff]

/-- Every strict local minimizer is a local minimizer (`IsLocalMin`). -/
theorem IsStrictLocalMin.isLocalMin {α β : Type*} [TopologicalSpace α] [Preorder β]
    {f : α → β} {a : α} (h : IsStrictLocalMin f a) : IsLocalMin f a :=
  (isStrictLocalMin_iff.mp h).mono fun x hx ↦ by
    rcases eq_or_ne x a with rfl | hne
    · exact le_rfl
    · exact (hx hne).le

end StrictLocalMin

section OneDimHelpers

private lemma norm_fin1_eq_abs (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [← vec1Equiv.apply_symm_apply u, vec1Equiv_symm_apply, norm_vec1Equiv, vec1Equiv_apply]

private lemma gauge_unitInterval1D_eq_abs (u : EuclideanSpace ℝ (Fin 1)) :
    gauge unitInterval1D u = |u 0| := by
  rw [← vec1Equiv.apply_symm_apply u, vec1Equiv_symm_apply, gauge_unitInterval1D_vec1,
    vec1Equiv_apply]

private lemma inf_fin2_eq_min (g : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty g = min (g 0) (g 1) :=
  le_antisymm (le_min (Finset.inf'_le _ (Finset.mem_univ 0))
    (Finset.inf'_le _ (Finset.mem_univ 1)))
    (Finset.le_inf' _ _
      (Fin.forall_fin_two.mpr ⟨fun _ ↦ min_le_left _ _, fun _ ↦ min_le_right _ _⟩))

private lemma filter_lt_fin2 :
    Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> decide

private lemma fusionPenalty_fin2_1d (lam : ℝ) (n : ℕ) (X : EuclideanMatrix 2 1) :
    fusionPenalty lam n X = (lam * (n : ℝ) / 2) * (X 0 0 - X 1 0) ^ 2 := by
  rw [fusionPenalty_def, filter_lt_fin2, Finset.sum_singleton, norm_fin1_eq_abs]
  simp only [PiLp.sub_apply, sq_abs]

private lemma erase_fin2_zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by
  ext j; fin_cases j <;> decide
private lemma erase_fin2_one : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by
  ext j; fin_cases j <;> decide

end OneDimHelpers

/-! ### 4. Necessity counterexample at `\lambda = 1 / 2` -/

section Example214

/-- Two-point one-dimensional demand configuration `A = (0, 2)`. -/
noncomputable def ex214Data : EuclideanMatrix 2 1 := mat1 ![0, 2]
theorem ex214Data_def : ex214Data = mat1 ![0, 2] := by rfl

/-- Candidate two-center configuration `Xbar = (0, 2)`. -/
noncomputable def ex214Xbar : EuclideanMatrix 2 1 := mat1 ![0, 2]
theorem ex214Xbar_def : ex214Xbar = mat1 ![0, 2] := by rfl

@[simp] private lemma ex214Data_zero : ex214Data 0 0 = 0 := by simp [ex214Data]
@[simp] private lemma ex214Data_one : ex214Data 1 0 = 2 := by simp [ex214Data]
@[simp] private lemma ex214Xbar_zero : ex214Xbar 0 0 = 0 := by simp [ex214Xbar]
@[simp] private lemma ex214Xbar_one : ex214Xbar 1 0 = 2 := by simp [ex214Xbar]

/-- At `Xbar = (0, 2)` and `lam = 1 / 2`, the objective value on `A = (0, 2)` equals `2`. -/
theorem objective_ex214Xbar :
    objective unitInterval1D (1 / 2) ex214Data ex214Xbar = 2 := by
  rw [objective_def, dataFidelity_def, fusionPenalty_fin2_1d, Fin.sum_univ_two,
    inf_fin2_eq_min, inf_fin2_eq_min]
  simp only [gauge_unitInterval1D_eq_abs, PiLp.sub_apply, ex214Data_zero, ex214Data_one,
    ex214Xbar_zero, ex214Xbar_one]
  norm_num

private lemma nearestCenterIndices_ex214Xbar_zero :
    nearestCenterIndices unitInterval1D ex214Data ex214Xbar 0 = {0} := by
  ext ℓ; rw [mem_nearestCenterIndices_iff, apply_mem_attractiveSet_iff, inf_fin2_eq_min,
    Finset.mem_singleton]
  revert ℓ; rw [Fin.forall_fin_two]
  simp only [gauge_unitInterval1D_eq_abs, PiLp.sub_apply, ex214Data_zero, ex214Xbar_zero,
    ex214Xbar_one]; norm_num

private lemma nearestCenterIndices_ex214Xbar_one :
    nearestCenterIndices unitInterval1D ex214Data ex214Xbar 1 = {1} := by
  ext ℓ; rw [mem_nearestCenterIndices_iff, apply_mem_attractiveSet_iff, inf_fin2_eq_min,
    Finset.mem_singleton]
  revert ℓ; rw [Fin.forall_fin_two]
  simp only [gauge_unitInterval1D_eq_abs, PiLp.sub_apply, ex214Data_one, ex214Xbar_zero,
    ex214Xbar_one]; norm_num

/-- Every demand point of `ex214Data` has a unique nearest center in `ex214Xbar`. -/
theorem card_nearestCenterIndices_ex214Xbar (i : Fin 2) :
    (nearestCenterIndices unitInterval1D ex214Data ex214Xbar i).card = 1 := by
  revert i; exact Fin.forall_fin_two.mpr
    ⟨by rw [nearestCenterIndices_ex214Xbar_zero]; rfl,
      by rw [nearestCenterIndices_ex214Xbar_one]; rfl⟩

private lemma clusterIndexSet_ex214Xbar_zero :
    clusterIndexSet unitInterval1D ex214Data ex214Xbar 0 = {0} := by
  ext i; rw [mem_clusterIndexSet_iff_mem_nearestCenterIndices, Finset.mem_singleton]
  revert i; rw [Fin.forall_fin_two, nearestCenterIndices_ex214Xbar_zero,
    nearestCenterIndices_ex214Xbar_one]; decide

private lemma clusterIndexSet_ex214Xbar_one :
    clusterIndexSet unitInterval1D ex214Data ex214Xbar 1 = {1} := by
  ext i; rw [mem_clusterIndexSet_iff_mem_nearestCenterIndices, Finset.mem_singleton]
  revert i; rw [Fin.forall_fin_two, nearestCenterIndices_ex214Xbar_zero,
    nearestCenterIndices_ex214Xbar_one]; decide

private lemma localSubproblemObjective_ex214_zero_eq (x : EuclideanSpace ℝ (Fin 1)) :
    localSubproblemObjective unitInterval1D (1 / 2) ex214Data ex214Xbar 0 x =
      |x 0| + (1 / 2) * (x 0 - 2) ^ 2 := by
  rw [localSubproblemObjective_def, clusterIndexSet_ex214Xbar_zero, erase_fin2_zero,
    Finset.sum_singleton, Finset.sum_singleton, gauge_unitInterval1D_eq_abs, norm_fin1_eq_abs]
  simp only [PiLp.sub_apply, ex214Data_zero, ex214Xbar_one, sub_zero, sq_abs, Nat.cast_ofNat]
  ring

private lemma localSubproblemObjective_ex214_one_eq (x : EuclideanSpace ℝ (Fin 1)) :
    localSubproblemObjective unitInterval1D (1 / 2) ex214Data ex214Xbar 1 x =
      |x 0 - 2| + (1 / 2) * (x 0) ^ 2 := by
  rw [localSubproblemObjective_def, clusterIndexSet_ex214Xbar_one, erase_fin2_one,
    Finset.sum_singleton, Finset.sum_singleton, gauge_unitInterval1D_eq_abs, norm_fin1_eq_abs]
  simp only [PiLp.sub_apply, ex214Data_one, ex214Xbar_zero, sub_zero, sq_abs, Nat.cast_ofNat]
  ring

/-- The global minimizer set of the first component subproblem `\phi_0` at `ex214Xbar` is the
singleton `{vec1Equiv 1}` (whereas `ex214Xbar 0 = vec1Equiv 0`). -/
theorem argmin_localSubproblemObjective_ex214_zero :
    {x : EuclideanSpace ℝ (Fin 1) |
      IsMinOn (localSubproblemObjective unitInterval1D (1 / 2) ex214Data ex214Xbar 0)
        Set.univ x} = {vec1Equiv 1} := by
  have hval1 : localSubproblemObjective unitInterval1D (1 / 2) ex214Data ex214Xbar 0
      (vec1Equiv 1) = 3 / 2 := by
    rw [localSubproblemObjective_ex214_zero_eq, vec1Equiv_apply]; norm_num
  have hge : ∀ y : EuclideanSpace ℝ (Fin 1),
      (3 / 2 : ℝ) ≤ localSubproblemObjective unitInterval1D (1 / 2) ex214Data ex214Xbar 0 y := by
    intro y; rw [localSubproblemObjective_ex214_zero_eq]
    rcases le_or_gt 0 (y 0) with hy | hy
    · rw [abs_of_nonneg hy]; nlinarith [sq_nonneg (y 0 - 1)]
    · rw [abs_of_neg hy]; nlinarith [sq_nonneg (y 0)]
  ext x; simp only [mem_ofPred_eq, isMinOn_univ_iff, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ fun y ↦ hval1.trans_le (hge y)⟩
  have hle := (hx (vec1Equiv 1)).trans_eq hval1
  rw [localSubproblemObjective_ex214_zero_eq] at hle
  have hx1 : x 0 = 1 := by
    rcases le_or_gt 0 (x 0) with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hle; nlinarith [sq_nonneg (x 0 - 1)]
    · rw [abs_of_neg hx0] at hle; exfalso; nlinarith [sq_nonneg (x 0)]
  ext i; rw [Fin.eq_zero i, hx1, vec1Equiv_apply]

/-- The global minimizer set of the second component subproblem `\phi_1` at `ex214Xbar` is the
singleton `{vec1Equiv 1}` (whereas `ex214Xbar 1 = vec1Equiv 2`). -/
theorem argmin_localSubproblemObjective_ex214_one :
    {x : EuclideanSpace ℝ (Fin 1) |
      IsMinOn (localSubproblemObjective unitInterval1D (1 / 2) ex214Data ex214Xbar 1)
        Set.univ x} = {vec1Equiv 1} := by
  have hval1 : localSubproblemObjective unitInterval1D (1 / 2) ex214Data ex214Xbar 1
      (vec1Equiv 1) = 3 / 2 := by
    rw [localSubproblemObjective_ex214_one_eq, vec1Equiv_apply]; norm_num
  have hge : ∀ y : EuclideanSpace ℝ (Fin 1),
      (3 / 2 : ℝ) ≤ localSubproblemObjective unitInterval1D (1 / 2) ex214Data ex214Xbar 1 y := by
    intro y; rw [localSubproblemObjective_ex214_one_eq]
    rcases le_or_gt (y 0) 2 with hy | hy
    · rw [abs_of_nonpos (by linarith)]; nlinarith [sq_nonneg (y 0 - 1)]
    · rw [abs_of_pos (by linarith)]; nlinarith [sq_nonneg (y 0 - 2)]
  ext x; simp only [mem_ofPred_eq, isMinOn_univ_iff, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ fun y ↦ hval1.trans_le (hge y)⟩
  have hle := (hx (vec1Equiv 1)).trans_eq hval1
  rw [localSubproblemObjective_ex214_one_eq] at hle
  have hx1 : x 0 = 1 := by
    rcases le_or_gt (x 0) 2 with hx2 | hx2
    · rw [abs_of_nonpos (by linarith)] at hle; nlinarith [sq_nonneg (x 0 - 1)]
    · rw [abs_of_pos (by linarith)] at hle; exfalso; nlinarith [sq_nonneg (x 0 - 2)]
  ext i; rw [Fin.eq_zero i, hx1, vec1Equiv_apply]

/-- Perturbing the first center of `ex214Xbar` to `t ∈ (0, 1)` yields objective value
`2 - t + (1 / 2) * t ^ 2`. -/
theorem objective_ex214_perturb {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    objective unitInterval1D (1 / 2) ex214Data (mat1 ![t, 2]) = 2 - t + (1 / 2) * t ^ 2 := by
  rcases ht with ⟨ht0, ht1⟩
  rw [objective_def, dataFidelity_def, fusionPenalty_fin2_1d, Fin.sum_univ_two,
    inf_fin2_eq_min, inf_fin2_eq_min]
  simp only [gauge_unitInterval1D_eq_abs, PiLp.sub_apply, ex214Data_zero, ex214Data_one,
    mat1_apply, vec1Equiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.cast_ofNat]
  have hmin1 : min |t - 0| |(2 : ℝ) - 0| = t := by
    rw [sub_zero, sub_zero, abs_of_pos ht0, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      min_eq_left (by linarith)]
  have hmin2 : min |t - 2| |(2 : ℝ) - 2| = 0 := by
    rw [sub_self, abs_zero, min_eq_right (abs_nonneg _)]
  rw [hmin1, hmin2]
  ring

/-- Every perturbed configuration `mat1 ![t, 2]` with `t ∈ (0, 1)` has strictly smaller objective
value than `ex214Xbar`. -/
theorem objective_ex214_perturb_lt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    objective unitInterval1D (1 / 2) ex214Data (mat1 ![t, 2]) <
      objective unitInterval1D (1 / 2) ex214Data ex214Xbar := by
  rcases ht with ⟨ht0, ht1⟩
  rw [objective_ex214_perturb ⟨ht0, ht1⟩, objective_ex214Xbar]
  nlinarith

/-- Despite having singleton nearest-center sets, `ex214Xbar = (0, 2)` is not a local minimizer
when `lam = 1 / 2`. -/
theorem not_mem_localMinimizerSet_ex214Xbar :
    ex214Xbar ∉ localMinimizerSet unitInterval1D (1 / 2) 2 ex214Data := by
  intro hLoc
  have hmin : ex214Xbar 0 ∈ {x : EuclideanSpace ℝ (Fin 1) |
      IsMinOn (localSubproblemObjective unitInterval1D (1 / 2) ex214Data ex214Xbar 0)
        Set.univ x} :=
    isMinOn_localSubproblemObjective_of_localMin convex_unitInterval1D
      zero_mem_interior_unitInterval1D (by norm_num) card_nearestCenterIndices_ex214Xbar hLoc 0
  rw [argmin_localSubproblemObjective_ex214_zero, mem_singleton_iff] at hmin
  have h01 : ex214Xbar 0 0 = (vec1Equiv 1) 0 := congrArg (fun v ↦ v 0) hmin
  rw [ex214Xbar_zero, vec1Equiv_apply] at h01
  norm_num at h01

end Example214

/-! ### 5. Strict inclusion of global minimizers in local minimizers (`0 < \lambda < 1 / 6`) -/

section Example215

/-- Three-point one-dimensional demand configuration `A = (0, 3, 4)`. -/
noncomputable def ex215Data : EuclideanMatrix 3 1 := mat1 ![0, 3, 4]
theorem ex215Data_def : ex215Data = mat1 ![0, 3, 4] := by rfl

/-- Candidate two-center configuration `Xbar = (3, 4)`, which is a strict local minimizer for
`0 < lam < 1 / 3`. -/
noncomputable def ex215Xbar : EuclideanMatrix 2 1 := mat1 ![3, 4]
theorem ex215Xbar_def : ex215Xbar = mat1 ![3, 4] := by rfl

/-- Competing two-center configuration `X_0 = (0, 3)`, which beats `Xbar` globally for
`lam < 1 / 6`. -/
noncomputable def ex215X0 : EuclideanMatrix 2 1 := mat1 ![0, 3]
theorem ex215X0_def : ex215X0 = mat1 ![0, 3] := by rfl

@[simp] private lemma ex215Data_zero : ex215Data 0 0 = 0 := by simp [ex215Data]
@[simp] private lemma ex215Data_one : ex215Data 1 0 = 3 := by simp [ex215Data]
@[simp] private lemma ex215Data_two : ex215Data 2 0 = 4 := by simp [ex215Data]
@[simp] private lemma ex215Xbar_zero : ex215Xbar 0 0 = 3 := by simp [ex215Xbar]
@[simp] private lemma ex215Xbar_one : ex215Xbar 1 0 = 4 := by simp [ex215Xbar]
@[simp] private lemma ex215X0_zero : ex215X0 0 0 = 0 := by simp [ex215X0]
@[simp] private lemma ex215X0_one : ex215X0 1 0 = 3 := by simp [ex215X0]

/-- At `ex215Xbar = (3, 4)`, the first cluster index set `I_0(Xbar)` equals `{0, 1}`. -/
theorem clusterIndexSet_ex215Xbar_zero :
    clusterIndexSet unitInterval1D ex215Data ex215Xbar 0 = {0, 1} := by
  ext i; rw [mem_clusterIndexSet_iff, apply_mem_attractiveSet_iff, inf_fin2_eq_min]
  revert i; rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, gauge_unitInterval1D_eq_abs,
    PiLp.sub_apply, ex215Data_zero, ex215Data_one, ex215Data_two, ex215Xbar_zero, ex215Xbar_one,
    Finset.mem_insert, Finset.mem_singleton]; norm_num

/-- At `ex215Xbar = (3, 4)`, the second cluster index set `I_1(Xbar)` equals `{2}`. -/
theorem clusterIndexSet_ex215Xbar_one :
    clusterIndexSet unitInterval1D ex215Data ex215Xbar 1 = {2} := by
  ext i; rw [mem_clusterIndexSet_iff, apply_mem_attractiveSet_iff, inf_fin2_eq_min]
  revert i; rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, gauge_unitInterval1D_eq_abs,
    PiLp.sub_apply, ex215Data_zero, ex215Data_one, ex215Data_two, ex215Xbar_zero, ex215Xbar_one,
    Finset.mem_singleton]; norm_num

/-- Objective value at `ex215Xbar = (3, 4)`: `f(3, 4) = 3 + 3 * lam / 2`. -/
theorem objective_ex215Xbar (lam : ℝ) :
    objective unitInterval1D lam ex215Data ex215Xbar = 3 + 3 * lam / 2 := by
  rw [objective_def, dataFidelity_def, fusionPenalty_fin2_1d, Fin.sum_univ_three,
    inf_fin2_eq_min, inf_fin2_eq_min, inf_fin2_eq_min]
  simp only [gauge_unitInterval1D_eq_abs, PiLp.sub_apply, ex215Data_zero, ex215Data_one,
    ex215Data_two, ex215Xbar_zero, ex215Xbar_one, Nat.cast_ofNat]
  norm_num; ring

/-- Objective value at `ex215X0 = (0, 3)`: `f(0, 3) = 1 + 27 * lam / 2`. -/
theorem objective_ex215X0 (lam : ℝ) :
    objective unitInterval1D lam ex215Data ex215X0 = 1 + 27 * lam / 2 := by
  rw [objective_def, dataFidelity_def, fusionPenalty_fin2_1d, Fin.sum_univ_three,
    inf_fin2_eq_min, inf_fin2_eq_min, inf_fin2_eq_min]
  simp only [gauge_unitInterval1D_eq_abs, PiLp.sub_apply, ex215Data_zero, ex215Data_one,
    ex215Data_two, ex215X0_zero, ex215X0_one, Nat.cast_ofNat]
  norm_num; ring

private lemma objective_ex215_near_Xbar (lam : ℝ) {X : EuclideanMatrix 2 1}
    (h0 : |X 0 0 - 3| < 1 / 4) (h1 : |X 1 0 - 4| < 1 / 4) :
    objective unitInterval1D lam ex215Data X =
      (3 + (X 0 0 - 3)) + |X 0 0 - 3| + |X 1 0 - 4| +
        (3 * lam / 2) * (-1 + (X 0 0 - 3) - (X 1 0 - 4)) ^ 2 := by
  have hb0 := abs_lt.mp h0
  have hb1 := abs_lt.mp h1
  rw [objective_def, dataFidelity_def, fusionPenalty_fin2_1d, Fin.sum_univ_three,
    inf_fin2_eq_min, inf_fin2_eq_min, inf_fin2_eq_min]
  simp only [gauge_unitInterval1D_eq_abs, PiLp.sub_apply, ex215Data_zero, ex215Data_one,
    ex215Data_two, Nat.cast_ofNat]
  have hm0 : min |X 0 0 - 0| |X 1 0 - 0| = 3 + (X 0 0 - 3) := by
    rw [sub_zero, sub_zero, abs_of_pos (by linarith), abs_of_pos (by linarith),
      min_eq_left (by linarith)]
    ring
  have hm1 : min |X 0 0 - 3| |X 1 0 - 3| = |X 0 0 - 3| := by
    rw [abs_of_pos (show 0 < X 1 0 - 3 by linarith), min_eq_left (by linarith)]
  have hm2 : min |X 0 0 - 4| |X 1 0 - 4| = |X 1 0 - 4| := by
    rw [abs_of_neg (show X 0 0 - 4 < 0 by linarith), min_eq_right (by linarith)]
  rw [hm0, hm1, hm2]; ring

/-- For `0 < lam < 1 / 3`, `ex215Xbar = (3, 4)` is a strict local minimizer of the three-point
one-dimensional objective `objective unitInterval1D lam ex215Data`. -/
theorem isStrictLocalMin_objective_ex215Xbar {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 3) :
    IsStrictLocalMin (objective unitInterval1D lam ex215Data) ex215Xbar := by
  rw [isStrictLocalMin_iff, Metric.eventually_nhds_iff]
  refine ⟨1 / 4, by norm_num, fun {X} hX hne ↦ ?_⟩
  rw [dist_eq_norm] at hX
  have hrow0 : |X 0 0 - 3| < 1 / 4 := by
    have hr := (norm_row_le_norm (X - ex215Xbar) 0).trans_lt hX
    rw [PiLp.sub_apply, norm_fin1_eq_abs] at hr
    simpa only [PiLp.sub_apply, ex215Xbar_zero] using hr
  have hrow1 : |X 1 0 - 4| < 1 / 4 := by
    have hr := (norm_row_le_norm (X - ex215Xbar) 1).trans_lt hX
    rw [PiLp.sub_apply, norm_fin1_eq_abs] at hr
    simpa only [PiLp.sub_apply, ex215Xbar_one] using hr
  set δ₁ : ℝ := X 0 0 - 3
  set δ₂ : ℝ := X 1 0 - 4
  have hδ_ne : δ₁ ≠ 0 ∨ δ₂ ≠ 0 := by
    by_contra hnot; push Not at hnot; apply hne
    ext ℓ j; rw [Fin.eq_zero j]; revert ℓ
    exact Fin.forall_fin_two.mpr
      ⟨by rw [ex215Xbar_zero]; linarith [hnot.1], by rw [ex215Xbar_one]; linarith [hnot.2]⟩
  have hdiff : objective unitInterval1D lam ex215Data X -
      objective unitInterval1D lam ex215Data ex215Xbar =
      (1 - 3 * lam) * δ₁ + 3 * lam * δ₂ + |δ₁| + |δ₂| + (3 * lam / 2) * (δ₁ - δ₂) ^ 2 := by
    rw [objective_ex215_near_Xbar lam hrow0 hrow1, objective_ex215Xbar]; ring
  have hlow : 3 * lam * |δ₁| + (1 - 3 * lam) * |δ₂| ≤
      objective unitInterval1D lam ex215Data X -
        objective unitInterval1D lam ex215Data ex215Xbar := by
    have hq : 0 ≤ (3 * lam / 2) * (δ₁ - δ₂) ^ 2 := by positivity
    nlinarith [neg_abs_le δ₁, neg_abs_le δ₂]
  have hpos : 0 < 3 * lam * |δ₁| + (1 - 3 * lam) * |δ₂| := by
    rcases hδ_ne with h1 | h2
    · nlinarith [abs_pos.mpr h1, abs_nonneg δ₂]
    · nlinarith [abs_nonneg δ₁, abs_pos.mpr h2]
  linarith

/-- For `0 < lam < 1 / 3`, `ex215Xbar = (3, 4)` belongs to `localMinimizerSet`. -/
theorem mem_localMinimizerSet_ex215Xbar {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 3) :
    ex215Xbar ∈ localMinimizerSet unitInterval1D lam 2 ex215Data :=
  mem_localMinimizerSet_iff_isLocalMin.mpr
    (isStrictLocalMin_objective_ex215Xbar hlam0 hlam1).isLocalMin

/-- Exact threshold comparison: `f(0, 3) < f(3, 4)` holds if and only if `lam < 1 / 6`. -/
theorem objective_ex215X0_lt_objective_ex215Xbar_iff {lam : ℝ} :
    objective unitInterval1D lam ex215Data ex215X0 <
      objective unitInterval1D lam ex215Data ex215Xbar ↔ lam < 1 / 6 := by
  rw [objective_ex215X0, objective_ex215Xbar]
  constructor <;> intro h <;> linarith

/-- For `lam < 1 / 6`, `ex215X0 = (0, 3)` achieves a strictly smaller objective value than
`ex215Xbar = (3, 4)`. -/
theorem objective_ex215X0_lt_objective_ex215Xbar {lam : ℝ} (hlam : lam < 1 / 6) :
    objective unitInterval1D lam ex215Data ex215X0 <
      objective unitInterval1D lam ex215Data ex215Xbar :=
  objective_ex215X0_lt_objective_ex215Xbar_iff.mpr hlam

/-- For `0 ≤ lam < 1 / 6`, `ex215Xbar = (3, 4)` is not a global minimizer. -/
theorem not_mem_globalMinimizerSet_ex215Xbar {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 6) :
    ex215Xbar ∉ globalMinimizerSet unitInterval1D lam 2 ex215Data := by
  intro hGlob
  have hle := (mem_globalMinimizerSet_iff_forall_le hlam0).mp hGlob ex215X0
  exact (objective_ex215X0_lt_objective_ex215Xbar hlam1).not_ge hle

/-- For `0 < lam < 1 / 6`, the set of global optimal solutions is strictly contained in the set of
local optimal solutions (`S ⊂ S_loc`). -/
theorem globalMinimizerSet_ssubset_localMinimizerSet_ex215 {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 6) :
    globalMinimizerSet unitInterval1D lam 2 ex215Data ⊂
      localMinimizerSet unitInterval1D lam 2 ex215Data :=
  ⟨globalMinimizerSet_subset_localMinimizerSet unitInterval1D hlam0.le 2 ex215Data,
    fun hsub ↦ not_mem_globalMinimizerSet_ex215Xbar hlam0.le hlam1
      (hsub (mem_localMinimizerSet_ex215Xbar hlam0 (by linarith)))⟩

end Example215

end Papers.arxiv_2601_16576
