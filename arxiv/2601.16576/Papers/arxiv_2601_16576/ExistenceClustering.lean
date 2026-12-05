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

/-!
# Existence of Global Minimizers, Benchmarks, and Duplicate-Center Clustering

Coercivity, compactness of sublevel sets, existence and compactness of the global optimal solution
set, one-dimensional benchmarks illustrating both non-coercivity at `\lambda = 0` and exact global
minimization at `\lambda = 1`, and duplicate-center grouping and effective-cluster bounds.

## Main declarations

* Coercivity and global minimizers:
  `Papers.arxiv_2601_16576.tendsto_objective_cobounded_atTop`,
  `Papers.arxiv_2601_16576.isBounded_sublevel_objective`,
  `Papers.arxiv_2601_16576.isCompact_sublevel_objective`,
  `Papers.arxiv_2601_16576.nonempty_globalMinimizerSet`,
  `Papers.arxiv_2601_16576.isCompact_globalMinimizerSet`,
  `Papers.arxiv_2601_16576.globalMinimizerSet_nonempty_and_isCompact`.
* Non-coercivity at `\lambda = 0`: `Papers.arxiv_2601_16576.ex24Data`,
  `Papers.arxiv_2601_16576.ex24Seq`, `Papers.arxiv_2601_16576.norm_ex24Seq`,
  `Papers.arxiv_2601_16576.tendsto_norm_ex24Seq_atTop`,
  `Papers.arxiv_2601_16576.objective_ex24Seq`,
  `Papers.arxiv_2601_16576.not_tendsto_objective_ex24_cobounded`.
* Three-center benchmark at `\lambda = 1`:
  `Papers.arxiv_2601_16576.objective_ex25_ordered`,
  `Papers.arxiv_2601_16576.optimalValue_ex25`,
  `Papers.arxiv_2601_16576.mem_globalMinimizerSet_ex25_iff`,
  `Papers.arxiv_2601_16576.mem_globalMinimizerSet_ex25_and_ordered_iff`,
  `Papers.arxiv_2601_16576.erratum1_ex25_permuted_minimizer`,
  `Papers.arxiv_2601_16576.optimalValue_ex25_lam_zero`,
  `Papers.arxiv_2601_16576.mem_globalMinimizerSet_ex25_lam_zero`.
* Duplicate-center grouping and effective clusters:
  `Papers.arxiv_2601_16576.centerClass`,
  `Papers.arxiv_2601_16576.groupedAttractiveSet`,
  `Papers.arxiv_2601_16576.effectiveClusterIndices`,
  `Papers.arxiv_2601_16576.iUnion_groupedAttractiveSet_eq_demandSet`,
  `Papers.arxiv_2601_16576.exists_mem_groupedAttractiveSet`,
  `Papers.arxiv_2601_16576.erratum2Data`,
  `Papers.arxiv_2601_16576.erratum2Centers`,
  `Papers.arxiv_2601_16576.erratum2_prop27_counterexample`,
  `Papers.arxiv_2601_16576.effectiveNaturalIndices`,
  `Papers.arxiv_2601_16576.biUnion_effectiveNaturalIndices_eq_demandSet`,
  `Papers.arxiv_2601_16576.card_effectiveNaturalIndices_le_min`,
  `Papers.arxiv_2601_16576.effectiveNaturalIndices_partition_and_card_le_min`,
  `Papers.arxiv_2601_16576.card_effectiveClusterIndices_le_min_of_disjoint`,
  `Papers.arxiv_2601_16576.ex28Centers`, `Papers.arxiv_2601_16576.ex28Distinct`,
  `Papers.arxiv_2601_16576.injective_ex28Distinct`,
  `Papers.arxiv_2601_16576.groupedAttractiveSet_ex28_zero`,
  `Papers.arxiv_2601_16576.range_ex28Distinct_eq_range_ex28Centers`,
  `Papers.arxiv_2601_16576.groupedAttractiveSet_ex28_one`,
  `Papers.arxiv_2601_16576.card_effectiveClusterIndices_ex28`.

## Source correspondence

* `\label{thm1}`, `\label{eq1}`:
  `Papers.arxiv_2601_16576.tendsto_objective_cobounded_atTop`,
  `Papers.arxiv_2601_16576.nonempty_globalMinimizerSet`,
  `Papers.arxiv_2601_16576.isCompact_globalMinimizerSet`,
  `Papers.arxiv_2601_16576.globalMinimizerSet_nonempty_and_isCompact`.
* Non-coercivity example at `\lambda = 0`: `Papers.arxiv_2601_16576.ex24Data`,
  `Papers.arxiv_2601_16576.ex24Seq`, `Papers.arxiv_2601_16576.objective_ex24Seq`,
  `Papers.arxiv_2601_16576.not_tendsto_objective_ex24_cobounded`.
* `\label{ex:lambda1-k3}`, `\label{eq:ex-k3-f}`:
  `Papers.arxiv_2601_16576.objective_ex25_ordered`,
  `Papers.arxiv_2601_16576.optimalValue_ex25`,
  `Papers.arxiv_2601_16576.mem_globalMinimizerSet_ex25_and_ordered_iff`,
  `Papers.arxiv_2601_16576.mem_globalMinimizerSet_ex25_iff`,
  `Papers.arxiv_2601_16576.optimalValue_ex25_lam_zero`,
  `Papers.arxiv_2601_16576.mem_globalMinimizerSet_ex25_lam_zero`.
* `\label{prop:natural-weaker}`: `Papers.arxiv_2601_16576.centerClass`,
  `Papers.arxiv_2601_16576.groupedAttractiveSet`,
  `Papers.arxiv_2601_16576.effectiveClusterIndices`,
  `Papers.arxiv_2601_16576.iUnion_groupedAttractiveSet_eq_demandSet`,
  `Papers.arxiv_2601_16576.exists_mem_groupedAttractiveSet`,
  `Papers.arxiv_2601_16576.effectiveNaturalIndices`,
  `Papers.arxiv_2601_16576.effectiveNaturalIndices_partition_and_card_le_min`,
  `Papers.arxiv_2601_16576.card_effectiveClusterIndices_le_min_of_disjoint`.
* `\label{ex2:lambda1-k3}`: `Papers.arxiv_2601_16576.ex28Centers`,
  `Papers.arxiv_2601_16576.ex28Distinct`,
  `Papers.arxiv_2601_16576.groupedAttractiveSet_ex28_zero`,
  `Papers.arxiv_2601_16576.groupedAttractiveSet_ex28_one`,
  `Papers.arxiv_2601_16576.card_effectiveClusterIndices_ex28`.

## Formalization Notes

* In `\label{ex:lambda1-k3}` (`arXiv:2601.16576v1`), Step 5 describes the global minimizer set `S`
  only by the ordered segment `0 ≤ x₁ ≤ 2/3, x₂ = x₁ + 1/6, x₃ = x₁ + 1/3`, omitting the `S₃`
  coordinate permutations introduced by Step 1's without-loss-of-generality ordering assumption.
  Witnessed by `Papers.arxiv_2601_16576.erratum1_ex25_permuted_minimizer` and characterized
  completely by `Papers.arxiv_2601_16576.mem_globalMinimizerSet_ex25_iff`.
* In `\label{prop:natural-weaker}` part (ii) (`arXiv:2601.16576v1`), the grouped attractive sets
  `A_s(X) = ⋃_{ℓ ∈ C_s} A_ℓ(X)` need not be pairwise disjoint when distinct centers tie for a
  demand point, so the effective-cluster bound `|J| ≤ min {k, n}` can fail without tie-breaking.
  Witnessed by `Papers.arxiv_2601_16576.erratum2_prop27_counterexample`; repaired both for
  tie-broken natural clusters (`Papers.arxiv_2601_16576.card_effectiveNaturalIndices_le_min`)
  and under pairwise disjointness
  (`Papers.arxiv_2601_16576.card_effectiveClusterIndices_le_min_of_disjoint`).
-/

public section

namespace Papers.arxiv_2601_16576

open Set Filter
open scoped Topology

/-! ### 1. Coercivity, sublevel compactness, and global minimizers -/

section CoercivityAndGlobalMinimizers

private lemma fusionPenalty_ge_pair {k d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ)
    (X : EuclideanMatrix k d) {s t : Fin k} (hst : s ≠ t) :
    (lam * (n : ℝ) / 2) * ‖X s - X t‖ ^ 2 ≤ fusionPenalty lam n X := by
  rw [fusionPenalty_eq_add_erase lam n X s]
  have ht : t ∈ (Finset.univ : Finset (Fin k)).erase s :=
    Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
  rw [← Finset.add_sum_erase _ _ ht, mul_add]
  have h1 : 0 ≤ (lam * (n : ℝ) / 2) *
      ∑ j ∈ ((Finset.univ : Finset (Fin k)).erase s).erase t, ‖X s - X j‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (lam * (n : ℝ) / 2) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ p.1 ≠ s ∧ p.2 ≠ s),
        ‖X p.1 - X p.2‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private lemma norm_le_of_objective_le {n k d : ℕ} [NeZero n] [NeZero k] [NeZero d]
    {F : Set (EuclideanSpace ℝ (Fin d))} (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {lam : ℝ} (hlam : 0 < lam)
    (A : EuclideanMatrix n d) (M : ℝ) :
    ∃ R : ℝ, ∀ X : EuclideanMatrix k d, objective F lam A X ≤ M → ‖X‖ ≤ R := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_neZero n⟩
  let ℓ₀ : Fin k := ⟨0, Nat.pos_of_neZero k⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  let D : ℝ := Real.sqrt (2 * max M 0 / (lam * (n : ℝ)))
  have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
  have hF_pos : 0 < setMaxNorm F := setMaxNorm_pos hFc.isBounded hF0
  let B : ℝ := setMaxNorm F * max M 0 + ‖A i₀‖ + D
  refine ⟨Real.sqrt (k : ℝ) * (B + D), fun X hX ↦ ?_⟩
  have hXM : objective F lam A X ≤ max M 0 := hX.trans (le_max_left M 0)
  have hfus : fusionPenalty lam n X ≤ max M 0 := by
    rw [objective_def] at hXM; linarith [dataFidelity_nonneg F A X]
  have hdata : dataFidelity F A X ≤ max M 0 := by
    rw [objective_def] at hXM; linarith [fusionPenalty_nonneg hlam.le n X]
  have hpair : ∀ s t : Fin k, ‖X s - X t‖ ≤ D := fun s t ↦ by
    rcases eq_or_ne s t with rfl | hne
    · simp [hD_nonneg]
    · have hle := (fusionPenalty_ge_pair hlam.le n X hne).trans hfus
      have hsq : ‖X s - X t‖ ^ 2 ≤ 2 * max M 0 / (lam * (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity : 0 < lam * (n : ℝ))]; linarith
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hmin_le : Finset.univ.inf' Finset.univ_nonempty
      (fun ℓ : Fin k ↦ gauge F (X ℓ - A i₀)) ≤ max M 0 := by
    rw [dataFidelity_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hdata
    have hrem : 0 ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)).erase i₀,
        Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - A i)) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ gauge_nonneg _
    linarith
  obtain ⟨ℓ₁, _, hℓ₁⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - A i₀))
  have hnorm_diff : ‖X ℓ₁ - A i₀‖ ≤ setMaxNorm F * max M 0 :=
    (norm_le_setMaxNorm_mul_gauge hFc hFconv hF0 (X ℓ₁ - A i₀)).trans
      (mul_le_mul_of_nonneg_left (hℓ₁.symm ▸ hmin_le) hF_pos.le)
  have htri₁ : ‖X ℓ₁‖ ≤ ‖X ℓ₁ - A i₀‖ + ‖A i₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (X ℓ₁ - A i₀) (A i₀)
  have htri₀ : ‖X ℓ₀‖ ≤ ‖X ℓ₀ - X ℓ₁‖ + ‖X ℓ₁‖ := by
    simpa only [sub_add_cancel] using norm_add_le (X ℓ₀ - X ℓ₁) (X ℓ₁)
  have hnorm_ℓ₀ : ‖X ℓ₀‖ ≤ B := by linarith [hpair ℓ₀ ℓ₁]
  have hrow : ∀ ℓ : Fin k, ‖X ℓ‖ ≤ B + D := fun ℓ ↦ by
    have htri : ‖X ℓ‖ ≤ ‖X ℓ - X ℓ₀‖ + ‖X ℓ₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (X ℓ - X ℓ₀) (X ℓ₀)
    linarith [hpair ℓ ℓ₀]
  have hBD : 0 ≤ B + D := by linarith [norm_nonneg (X ℓ₀)]
  have hsq : ‖X‖ ^ 2 ≤ (Real.sqrt (k : ℝ) * (B + D)) ^ 2 := by
    rw [norm_sq_euclideanMatrix, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun ℓ : Fin k ↦ ‖X ℓ‖ ^ 2) ((B + D) ^ 2)
        fun ℓ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow ℓ) 2
  have hnn : 0 ≤ Real.sqrt (k : ℝ) * (B + D) := mul_nonneg (Real.sqrt_nonneg _) hBD
  nlinarith [sq_nonneg (‖X‖ - Real.sqrt (k : ℝ) * (B + D)), norm_nonneg X]

section SublevelAndMinimizers
variable {n k d : ℕ} [NeZero n] [NeZero k] {F : Set (EuclideanSpace ℝ (Fin d))} {lam : ℝ}

/-- Every sublevel set `{X | objective F lam A X ≤ c}` is bounded for compact convex `F` with
`0 ∈ interior F` and `0 < lam`. -/
theorem isBounded_sublevel_objective (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (hlam : 0 < lam)
    (A : EuclideanMatrix n d) (c : ℝ) :
    Bornology.IsBounded {X : EuclideanMatrix k d | objective F lam A X ≤ c} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (Set.toFinite {X : EuclideanMatrix k 0 | objective F lam A X ≤ c}).isBounded
  · let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
    obtain ⟨R, hR⟩ := norm_le_of_objective_le (k := k) hFc hFconv hF0 hlam A c
    exact (Metric.isBounded_closedBall (x := (0 : EuclideanMatrix k d)) (r := R)).subset
      fun X hX ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hR X hX

/-- Coercivity of `objective F lam A`: `objective F lam A X → +∞` as `‖X‖ → +∞` when `F` is
compact and convex with `0 ∈ interior F` and `0 < lam`. -/
theorem tendsto_objective_cobounded_atTop (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (hlam : 0 < lam)
    (A : EuclideanMatrix n d) :
    Filter.Tendsto (objective F lam A (k := k))
      (Bornology.cobounded (EuclideanMatrix k d)) Filter.atTop := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Bornology.cobounded_eq_bot (EuclideanMatrix k 0)]; exact tendsto_bot
  · let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
    rw [Filter.tendsto_atTop]; intro M
    obtain ⟨R, hR⟩ := norm_le_of_objective_le (k := k) hFc hFconv hF0 hlam A M
    refine (eventually_cobounded_le_norm (E := EuclideanMatrix k d) (R + 1)).mono fun X hXR ↦ ?_
    by_contra hlt; push Not at hlt; linarith [hR X hlt.le]

/-- Every sublevel set `{X | objective F lam A X ≤ c}` is compact for compact convex `F` with
`0 ∈ interior F` and `0 < lam`. -/
theorem isCompact_sublevel_objective (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (hlam : 0 < lam)
    (A : EuclideanMatrix n d) (c : ℝ) :
    IsCompact {X : EuclideanMatrix k d | objective F lam A X ≤ c} :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_objective hFconv hF0 lam A) continuous_const)
    (isBounded_sublevel_objective hFc hFconv hF0 hlam A c)

/-- Existence of global optimal solutions: `globalMinimizerSet F lam k A` is nonempty when `F` is
compact and convex with `0 ∈ interior F` and `0 < lam`. -/
theorem nonempty_globalMinimizerSet (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (hlam : 0 < lam)
    (A : EuclideanMatrix n d) : (globalMinimizerSet F lam k A).Nonempty := by
  let c : ℝ := objective F lam A (0 : EuclideanMatrix k d)
  have h0S : (0 : EuclideanMatrix k d) ∈ {X | objective F lam A X ≤ c} :=
    Set.mem_ofPred_eq.mpr le_rfl
  obtain ⟨Xstar, _, hmin⟩ := (isCompact_sublevel_objective hFc hFconv hF0 hlam A c).exists_isMinOn
    ⟨0, h0S⟩ (continuous_objective hFconv hF0 lam A).continuousOn
  refine ⟨Xstar, (mem_globalMinimizerSet_iff_forall_le hlam.le).mpr fun Y ↦ ?_⟩
  by_cases hY : objective F lam A Y ≤ c
  · exact hmin hY
  · exact (hmin h0S).trans (not_le.mp hY).le

/-- Compactness of the global optimal solution set `globalMinimizerSet F lam k A` when `F` is
compact and convex with `0 ∈ interior F` and `0 < lam`. -/
theorem isCompact_globalMinimizerSet (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (hlam : 0 < lam)
    (A : EuclideanMatrix n d) : IsCompact (globalMinimizerSet F lam k A) := by
  have heq : globalMinimizerSet F lam k A =
      {X : EuclideanMatrix k d | objective F lam A X ≤ optimalValue F lam k A} := by
    ext X; rw [mem_globalMinimizerSet_iff, Set.mem_ofPred_eq, le_antisymm_iff,
      and_iff_left (optimalValue_le_objective F hlam.le A X)]
  exact heq ▸ isCompact_sublevel_objective hFc hFconv hF0 hlam A (optimalValue F lam k A)

/-- The global optimal solution set `globalMinimizerSet F lam k A` is nonempty and compact when
`F` is compact and convex with `0 ∈ interior F` and `0 < lam`. -/
theorem globalMinimizerSet_nonempty_and_isCompact (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (hlam : 0 < lam)
    (A : EuclideanMatrix n d) :
    (globalMinimizerSet F lam k A).Nonempty ∧ IsCompact (globalMinimizerSet F lam k A) :=
  ⟨nonempty_globalMinimizerSet hFc hFconv hF0 hlam A,
    isCompact_globalMinimizerSet hFc hFconv hF0 hlam A⟩

end SublevelAndMinimizers
end CoercivityAndGlobalMinimizers

/-! ### 2. One-dimensional finite-index helpers and non-coercivity at `λ = 0` -/

section Helpers1D

private lemma inf'_fin2_eq {f : Fin 2 → ℝ} :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) :=
  le_antisymm
    (le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1)))
    (Finset.le_inf' _ _ (Fin.forall_fin_two.mpr
      ⟨fun _ ↦ min_le_left _ _, fun _ ↦ min_le_right _ _⟩))

private lemma inf'_fin3_eq {f : Fin 3 → ℝ} :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (min (f 1) (f 2)) :=
  le_antisymm
    (le_min (Finset.inf'_le _ (Finset.mem_univ 0))
      (le_min (Finset.inf'_le _ (Finset.mem_univ 1)) (Finset.inf'_le _ (Finset.mem_univ 2))))
    (Finset.le_inf' _ _ (Fin.forall_fin_succ.mpr ⟨fun _ ↦ min_le_left _ _, Fin.forall_fin_two.mpr
      ⟨fun _ ↦ (min_le_right _ _).trans (min_le_left _ _),
       fun _ ↦ (min_le_right _ _).trans (min_le_right _ _)⟩⟩))

private lemma injective_mat1_of_lt {k : ℕ} {v : Fin k → ℝ}
    (hv : ∀ i j : Fin k, i < j → v i < v j) : Function.Injective (mat1 v) := by
  intro i j hij
  have heq : v i = v j := by
    simpa only [mat1_apply, vec1Equiv_apply] using
      congr_arg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · linarith [hv i j hlt]
  · rfl
  · linarith [hv j i hgt]

private lemma injective_mat1_two {a b : ℝ} (hab : a < b) : Function.Injective (mat1 ![a, b]) :=
  injective_mat1_of_lt <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ (lt_irrefl _ h).elim, fun _ ↦ hab⟩,
     Fin.forall_fin_two.mpr ⟨fun h ↦ (Nat.not_lt_zero _ h).elim, fun h ↦ (lt_irrefl _ h).elim⟩⟩

private lemma injective_mat1_three {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Function.Injective (mat1 ![a, b, c]) :=
  injective_mat1_of_lt <| Fin.forall_fin_succ.mpr
    ⟨Fin.forall_fin_succ.mpr ⟨fun h ↦ (lt_irrefl _ h).elim,
      Fin.forall_fin_two.mpr ⟨fun _ ↦ hab, fun _ ↦ hab.trans hbc⟩⟩,
     Fin.forall_fin_two.mpr
       ⟨Fin.forall_fin_succ.mpr ⟨fun h ↦ (Nat.not_lt_zero _ h).elim,
          Fin.forall_fin_two.mpr ⟨fun h ↦ (lt_irrefl _ h).elim, fun _ ↦ hbc⟩⟩,
        Fin.forall_fin_succ.mpr ⟨fun h ↦ (Nat.not_lt_zero _ h).elim,
          Fin.forall_fin_two.mpr
            ⟨fun h ↦ absurd (Fin.succ_lt_succ_iff.mp h) (by decide),
             fun h ↦ (lt_irrefl _ h).elim⟩⟩⟩⟩

end Helpers1D

section Example24

/-- Two-point one-dimensional dataset `a₁ = 0, a₂ = 1`. -/
noncomputable def ex24Data : EuclideanMatrix 2 1 := mat1 ![0, 1]
theorem ex24Data_def : ex24Data = mat1 ![0, 1] := by rfl

/-- Diverging sequence `X_m = (0, m)` of two centers in one dimension. -/
noncomputable def ex24Seq (m : ℕ) : EuclideanMatrix 2 1 := mat1 ![0, (m : ℝ)]
theorem ex24Seq_def (m : ℕ) : ex24Seq m = mat1 ![0, (m : ℝ)] := by rfl

/-- The Frobenius norm of `ex24Seq m` equals `m`. -/
theorem norm_ex24Seq (m : ℕ) : ‖ex24Seq m‖ = (m : ℝ) := by
  have hsq : ‖ex24Seq m‖ ^ 2 = (m : ℝ) ^ 2 := by
    rw [ex24Seq_def, norm_sq_mat1, Fin.sum_univ_two]; norm_num
  nlinarith [sq_nonneg (‖ex24Seq m‖ - (m : ℝ)), norm_nonneg (ex24Seq m), Nat.cast_nonneg (α := ℝ) m]

/-- The norms `‖ex24Seq m‖` diverge to `+∞` as `m → ∞`. -/
theorem tendsto_norm_ex24Seq_atTop :
    Filter.Tendsto (fun m : ℕ ↦ ‖ex24Seq m‖) Filter.atTop Filter.atTop := by
  simpa only [norm_ex24Seq] using tendsto_natCast_atTop_atTop

/-- For `m ≥ 2`, the unregularized (`λ = 0`) objective at `ex24Seq m` is identically `1`. -/
theorem objective_ex24Seq {m : ℕ} (hm : 2 ≤ m) :
    objective unitInterval1D 0 ex24Data (ex24Seq m) = 1 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [objective_def, fusionPenalty_zero_left, add_zero, dataFidelity_def, Fin.sum_univ_two,
    inf'_fin2_eq, inf'_fin2_eq]
  simp only [ex24Seq_def, ex24Data_def, mat1_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← map_sub, gauge_unitInterval1D_vec1]
  have h0 : min |(0 : ℝ) - 0| |(m : ℝ) - 0| = 0 := by
    rw [sub_zero, sub_zero, abs_zero, abs_of_nonneg (by linarith)]; exact min_eq_left (by linarith)
  have h1 : min |(0 : ℝ) - 1| |(m : ℝ) - 1| = 1 := by
    rw [show |(0 : ℝ) - 1| = 1 by norm_num, abs_of_nonneg (by linarith)]
    exact min_eq_left (by linarith)
  linarith

/-- At `λ = 0`, `objective unitInterval1D 0 ex24Data` is not coercive on `EuclideanMatrix 2 1`. -/
theorem not_tendsto_objective_ex24_cobounded :
    ¬ Filter.Tendsto (objective unitInterval1D 0 ex24Data (k := 2))
      (Bornology.cobounded (EuclideanMatrix 2 1)) Filter.atTop := by
  intro hcoerc
  have hseq_cob : Filter.Tendsto ex24Seq Filter.atTop
      (Bornology.cobounded (EuclideanMatrix 2 1)) :=
    tendsto_norm_atTop_iff_cobounded.mp tendsto_norm_ex24Seq_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp (hcoerc.comp hseq_cob) 2)
  have hge := hN (max N 2) (le_max_left N 2)
  dsimp only [Function.comp_apply] at hge
  rw [objective_ex24Seq (le_max_right N 2)] at hge; linarith

end Example24

/-! ### 3. Three-center one-dimensional benchmark at `λ = 1` -/

section Example25

private lemma objective_ex25_formula (x₁ x₂ x₃ : ℝ) :
    objective unitInterval1D 1 ex24Data (mat1 ![x₁, x₂, x₃]) =
      min |x₁| (min |x₂| |x₃|) + min |x₁ - 1| (min |x₂ - 1| |x₃ - 1|) +
      ((x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₂ - x₃) ^ 2) := by
  rw [objective_def, dataFidelity_def, fusionPenalty_def, Fin.sum_univ_two]
  have hdata : (Finset.univ.inf' Finset.univ_nonempty
      (fun ℓ : Fin 3 ↦ gauge unitInterval1D (mat1 ![x₁, x₂, x₃] ℓ - ex24Data 0)) +
      Finset.univ.inf' Finset.univ_nonempty
      (fun ℓ : Fin 3 ↦ gauge unitInterval1D (mat1 ![x₁, x₂, x₃] ℓ - ex24Data 1))) =
      min |x₁| (min |x₂| |x₃|) + min |x₁ - 1| (min |x₂ - 1| |x₃ - 1|) := by
    rw [inf'_fin3_eq, inf'_fin3_eq]
    simp only [ex24Data_def, mat1_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← map_sub, gauge_unitInterval1D_vec1, sub_zero]
  have hfilter : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  have hfus : ((1 : ℝ) * (2 : ℕ) / 2) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2),
        ‖mat1 ![x₁, x₂, x₃] p.1 - mat1 ![x₁, x₂, x₃] p.2‖ ^ 2 =
      (x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₂ - x₃) ^ 2 := by
    rw [hfilter, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [mat1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← map_sub, norm_vec1Equiv, sq_abs]; norm_num; ring
  rw [hdata, hfus]

private lemma objective_ex25_perm (X : EuclideanMatrix 3 1) (σ : Equiv.Perm (Fin 3)) :
    objective unitInterval1D 1 ex24Data (mat1 (fun ℓ ↦ (X (σ ℓ)) 0)) =
      objective unitInterval1D 1 ex24Data X := by
  have hrow : ∀ s : Fin 3, mat1 (fun t ↦ (X (σ t)) 0) s = X (σ s) := fun s ↦ by
    ext j; rw [mat1_apply, vec1Equiv_apply, Fin.eq_zero j]
  have hdata : dataFidelity unitInterval1D ex24Data (mat1 (fun ℓ ↦ (X (σ ℓ)) 0)) =
      dataFidelity unitInterval1D ex24Data X := by
    rw [dataFidelity_def, dataFidelity_def]
    refine Finset.sum_congr rfl fun i _ ↦ le_antisymm ?_ ?_
    · refine Finset.le_inf' Finset.univ_nonempty _ fun ℓ _ ↦ ?_
      exact (Finset.inf'_le (f := fun r : Fin 3 ↦
        gauge unitInterval1D (mat1 (fun s ↦ (X (σ s)) 0) r - ex24Data i))
        (Finset.mem_univ (σ.symm ℓ))).trans_eq (by rw [hrow, Equiv.apply_symm_apply])
    · refine Finset.le_inf' Finset.univ_nonempty _ fun ℓ _ ↦ ?_
      exact (Finset.inf'_le (f := fun r : Fin 3 ↦ gauge unitInterval1D (X r - ex24Data i))
        (Finset.mem_univ (σ ℓ))).trans_eq (by rw [hrow])
  have hfus : fusionPenalty 1 2 (mat1 (fun ℓ ↦ (X (σ ℓ)) 0)) = fusionPenalty 1 2 X := by
    rw [fusionPenalty_eq_quarter_sum_ne, fusionPenalty_eq_quarter_sum_ne]; congr 1
    refine Finset.sum_equiv (Equiv.prodCongr σ σ) (fun p ↦ ?_) (fun p _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact σ.injective.ne_iff.symm
    · change ‖mat1 (fun s ↦ (X (σ s)) 0) p.1 - mat1 (fun s ↦ (X (σ s)) 0) p.2‖ ^ 2 =
        ‖X (σ p.1) - X (σ p.2)‖ ^ 2
      rw [hrow, hrow]
  rw [objective_def, objective_def, hdata, hfus]

/-- Explicit polynomial formula for the three-center one-dimensional objective on ordered centers
in `[0, 1]`. -/
theorem objective_ex25_ordered {x₁ x₂ x₃ : ℝ} (h0 : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃)
    (h3 : x₃ ≤ 1) :
    objective unitInterval1D 1 ex24Data (mat1 ![x₁, x₂, x₃]) =
      x₁ + (1 - x₃) + ((x₂ - x₁) ^ 2 + (x₃ - x₁) ^ 2 + (x₃ - x₂) ^ 2) := by
  rw [objective_ex25_formula]
  have ha : min |x₁| (min |x₂| |x₃|) = x₁ := by
    rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h12),
      abs_of_nonneg (h0.trans (h12.trans h23)), min_eq_left h23, min_eq_left h12]
  have hb : min |x₁ - 1| (min |x₂ - 1| |x₃ - 1|) = 1 - x₃ := by
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    have h23' : min (-(x₂ - 1)) (-(x₃ - 1)) = -(x₃ - 1) := min_eq_right (by linarith)
    rw [h23', min_eq_right (by linarith)]; ring
  rw [ha, hb]; ring

private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)
private lemma clamp01_mono : Monotone clamp01 := fun _ _ h ↦ max_le_max_left 0 (min_le_min_left 1 h)
private lemma clamp01_eq_zero {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 :=
  max_eq_left ((min_le_right 1 x).trans hx)
private lemma clamp01_eq_one {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  rw [clamp01, min_eq_left hx, max_eq_right zero_le_one]
private lemma clamp01_eq_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : clamp01 x = x := by
  rw [clamp01, min_eq_right hx1, max_eq_right hx0]

private lemma eq_of_clamp01_eq {x c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (h : clamp01 x = c) :
    x = c := by
  rcases le_total x 0 with hx0 | hx0
  · linarith [clamp01_eq_zero hx0]
  · rcases le_total 1 x with hx1 | hx1
    · linarith [clamp01_eq_one hx1]
    · rwa [clamp01_eq_self hx0 hx1] at h

private lemma abs_clamp01_le (x : ℝ) : |clamp01 x| ≤ |x| := by
  rcases le_total x 0 with hx0 | hx0
  · rw [clamp01_eq_zero hx0, abs_zero]; exact abs_nonneg x
  · rcases le_total x 1 with hx1 | hx1
    · rw [clamp01_eq_self hx0 hx1]
    · rw [clamp01_eq_one hx1, abs_one, abs_of_nonneg hx0]; exact hx1

private lemma abs_clamp01_sub_one_le (x : ℝ) : |clamp01 x - 1| ≤ |x - 1| := by
  rcases le_total x 0 with hx0 | hx0
  · rw [clamp01_eq_zero hx0, zero_sub, abs_neg, abs_one, abs_of_nonpos (by linarith)]; linarith
  · rcases le_total x 1 with hx1 | hx1
    · rw [clamp01_eq_self hx0 hx1]
    · rw [clamp01_eq_one hx1, sub_self, abs_zero]; exact abs_nonneg _

private lemma sq_clamp01_sub_le (a b : ℝ) : (clamp01 a - clamp01 b) ^ 2 ≤ (a - b) ^ 2 := by
  have hsub : ∀ {u v : ℝ}, u ≤ v → clamp01 v - clamp01 u ≤ v - u := fun {u v} huv ↦ by
    rcases le_total v 0 with hv0 | hv0
    · rw [clamp01_eq_zero hv0, clamp01_eq_zero (huv.trans hv0)]; linarith
    · rcases le_total 1 u with hu1 | hu1
      · rw [clamp01_eq_one (hu1.trans huv), clamp01_eq_one hu1]; linarith
      · linarith [show clamp01 v ≤ v from max_le hv0 (min_le_right 1 v),
          show u ≤ clamp01 u by rw [clamp01, min_eq_right hu1]; exact le_max_right 0 u]
  rcases le_total a b with hab | hba
  · nlinarith [sub_nonneg.mpr (clamp01_mono hab), hsub hab]
  · nlinarith [sub_nonneg.mpr (clamp01_mono hba), hsub hba]

private lemma ex25_ordered_lower_bound {x₁ x₂ x₃ : ℝ} (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) :
    5 / 6 ≤ objective unitInterval1D 1 ex24Data (mat1 ![x₁, x₂, x₃]) ∧
      (objective unitInterval1D 1 ex24Data (mat1 ![x₁, x₂, x₃]) = 5 / 6 ↔
        0 ≤ x₁ ∧ x₁ ≤ 2 / 3 ∧ x₂ = x₁ + 1 / 6 ∧ x₃ = x₁ + 1 / 3) := by
  have hclamped : ∀ y₁ y₂ y₃ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ y₃ → y₃ ≤ 1 →
      5 / 6 ≤ objective unitInterval1D 1 ex24Data (mat1 ![y₁, y₂, y₃]) ∧
        (objective unitInterval1D 1 ex24Data (mat1 ![y₁, y₂, y₃]) = 5 / 6 ↔
          y₂ = y₁ + 1 / 6 ∧ y₃ = y₁ + 1 / 3) := by
    intro y₁ y₂ y₃ hy0 hy12 hy23 hy3; rw [objective_ex25_ordered hy0 hy12 hy23 hy3]
    set u := y₂ - y₁; set v := y₃ - y₂
    have hquad : y₁ + (1 - y₃) + ((y₂ - y₁) ^ 2 + (y₃ - y₁) ^ 2 + (y₃ - y₂) ^ 2) - 5 / 6 =
        (u - 1 / 6) ^ 2 + (v - 1 / 6) ^ 2 + (u + v - 1 / 3) ^ 2 := by simp only [u, v]; ring
    refine ⟨by linarith [sq_nonneg (u - 1 / 6), sq_nonneg (v - 1 / 6),
      sq_nonneg (u + v - 1 / 3)], ⟨fun heq ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩⟩
    · have hu : u = 1 / 6 := by
        nlinarith [sq_nonneg (u - 1 / 6), sq_nonneg (v - 1 / 6), sq_nonneg (u + v - 1 / 3)]
      have hv : v = 1 / 6 := by
        nlinarith [sq_nonneg (u - 1 / 6), sq_nonneg (v - 1 / 6), sq_nonneg (u + v - 1 / 3)]
      exact ⟨by linarith, by linarith⟩
    · have hu : u = 1 / 6 := by simp only [u]; linarith
      have hv : v = 1 / 6 := by simp only [v]; linarith
      linarith [show (u - 1 / 6) ^ 2 + (v - 1 / 6) ^ 2 + (u + v - 1 / 3) ^ 2 = 0 by
        rw [hu, hv]; norm_num]
  have hm0 : min |clamp01 x₁| (min |clamp01 x₂| |clamp01 x₃|) ≤ min |x₁| (min |x₂| |x₃|) :=
    min_le_min (abs_clamp01_le x₁) (min_le_min (abs_clamp01_le x₂) (abs_clamp01_le x₃))
  have hm1 : min |clamp01 x₁ - 1| (min |clamp01 x₂ - 1| |clamp01 x₃ - 1|) ≤
      min |x₁ - 1| (min |x₂ - 1| |x₃ - 1|) :=
    min_le_min (abs_clamp01_sub_one_le x₁)
      (min_le_min (abs_clamp01_sub_one_le x₂) (abs_clamp01_sub_one_le x₃))
  have hf_le : objective unitInterval1D 1 ex24Data (mat1 ![clamp01 x₁, clamp01 x₂, clamp01 x₃]) ≤
      objective unitInterval1D 1 ex24Data (mat1 ![x₁, x₂, x₃]) := by
    rw [objective_ex25_formula, objective_ex25_formula]
    linarith [sq_clamp01_sub_le x₁ x₂, sq_clamp01_sub_le x₁ x₃, sq_clamp01_sub_le x₂ x₃]
  obtain ⟨h56, h56_iff⟩ := hclamped (clamp01 x₁) (clamp01 x₂) (clamp01 x₃)
    (le_max_left 0 _) (clamp01_mono h12) (clamp01_mono h23) (max_le zero_le_one (min_le_left 1 _))
  refine ⟨h56.trans hf_le, ⟨fun heq ↦ ?_, fun ⟨hx0, hx23, hx2, hx3⟩ ↦
    (hclamped x₁ x₂ x₃ hx0 (by linarith) (by linarith) (by linarith)).2.mpr ⟨hx2, hx3⟩⟩⟩
  have hy_eq : objective unitInterval1D 1 ex24Data
      (mat1 ![clamp01 x₁, clamp01 x₂, clamp01 x₃]) = 5 / 6 := le_antisymm (hf_le.trans heq.le) h56
  obtain ⟨hy2, hy3_eq⟩ := h56_iff.mp hy_eq
  have hx1_nonneg : 0 ≤ x₁ := by
    by_contra hlt; push Not at hlt
    have hy1_zero : clamp01 x₁ = 0 := clamp01_eq_zero hlt.le
    have hy2_val : clamp01 x₂ = 1 / 6 := by linarith
    have hx2_eq : x₂ = 1 / 6 := eq_of_clamp01_eq (by norm_num) (by norm_num) hy2_val
    have hstrict : (clamp01 x₁ - clamp01 x₂) ^ 2 < (x₁ - x₂) ^ 2 := by
      rw [hy1_zero, hy2_val, hx2_eq]; nlinarith
    rw [objective_ex25_formula] at heq; rw [objective_ex25_formula] at hy_eq
    linarith [sq_clamp01_sub_le x₁ x₃, sq_clamp01_sub_le x₂ x₃]
  have hx3_le : x₃ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hy3_one : clamp01 x₃ = 1 := clamp01_eq_one hgt.le
    have hy2_val : clamp01 x₂ = 5 / 6 := by linarith
    have hx2_eq : x₂ = 5 / 6 := eq_of_clamp01_eq (by norm_num) (by norm_num) hy2_val
    have hstrict : (clamp01 x₂ - clamp01 x₃) ^ 2 < (x₂ - x₃) ^ 2 := by
      rw [hy3_one, hy2_val, hx2_eq]; nlinarith
    rw [objective_ex25_formula] at heq; rw [objective_ex25_formula] at hy_eq
    linarith [sq_clamp01_sub_le x₁ x₂, sq_clamp01_sub_le x₁ x₃]
  rw [clamp01_eq_self hx1_nonneg (h12.trans (h23.trans hx3_le)),
    clamp01_eq_self (hx1_nonneg.trans h12) (h23.trans hx3_le)] at hy2
  rw [clamp01_eq_self hx1_nonneg (h12.trans (h23.trans hx3_le)),
    clamp01_eq_self (hx1_nonneg.trans (h12.trans h23)) hx3_le] at hy3_eq
  exact ⟨hx1_nonneg, by linarith, hy2, hy3_eq⟩

private lemma perm_fin3_of_le (X : EuclideanMatrix 3 1) (σ : Equiv.Perm (Fin 3))
    {i j l : Fin 3} (h0 : σ 0 = i) (h1 : σ 1 = j) (h2 : σ 2 = l)
    (hij : (X i) 0 ≤ (X j) 0) (hjl : (X j) 0 ≤ (X l) 0) :
    ∃ τ : Equiv.Perm (Fin 3), (X (τ 0)) 0 ≤ (X (τ 1)) 0 ∧ (X (τ 1)) 0 ≤ (X (τ 2)) 0 :=
  ⟨σ, by rwa [h0, h1], by rwa [h1, h2]⟩

private lemma exists_perm_ordered_fin3 (X : EuclideanMatrix 3 1) :
    ∃ σ : Equiv.Perm (Fin 3), (X (σ 0)) 0 ≤ (X (σ 1)) 0 ∧ (X (σ 1)) 0 ≤ (X (σ 2)) 0 := by
  rcases le_total ((X 0) 0) ((X 1) 0) with hab | hba
  · rcases le_total ((X 1) 0) ((X 2) 0) with hbc | hcb
    · exact ⟨Equiv.refl _, hab, hbc⟩
    · rcases le_total ((X 0) 0) ((X 2) 0) with hac | hca
      · exact perm_fin3_of_le X (Equiv.swap 1 2) (by decide) (by decide) (by decide) hac hcb
      · exact perm_fin3_of_le X (Equiv.swap 0 2 * Equiv.swap 1 2)
          (by decide) (by decide) (by decide) hca hab
  · rcases le_total ((X 0) 0) ((X 2) 0) with hac | hca
    · exact perm_fin3_of_le X (Equiv.swap 0 1) (by decide) (by decide) (by decide) hba hac
    · rcases le_total ((X 1) 0) ((X 2) 0) with hbc | hcb
      · exact perm_fin3_of_le X (Equiv.swap 0 1 * Equiv.swap 1 2)
          (by decide) (by decide) (by decide) hbc hca
      · exact perm_fin3_of_le X (Equiv.swap 0 2) (by decide) (by decide) (by decide) hcb hba

private lemma mat1_fin3_eq_vec (v : Fin 3 → ℝ) : mat1 v = mat1 ![v 0, v 1, v 2] := by
  ext ℓ j; revert ℓ
  exact Fin.forall_fin_succ.mpr ⟨by simp, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩

/-- The optimal value of the three-center one-dimensional problem with `λ = 1` is `5 / 6`. -/
theorem optimalValue_ex25 : optimalValue unitInterval1D 1 3 ex24Data = 5 / 6 := by
  refine le_antisymm ?_ ?_
  · have hval : objective unitInterval1D 1 ex24Data (mat1 ![0, 1 / 6, 1 / 3]) = 5 / 6 := by
      rw [objective_ex25_ordered (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    exact (optimalValue_le_objective unitInterval1D zero_le_one ex24Data
      (mat1 ![0, 1 / 6, 1 / 3])).trans_eq hval
  · rw [le_optimalValue_iff unitInterval1D zero_le_one ex24Data]; intro X
    obtain ⟨σ, h01, h12⟩ := exists_perm_ordered_fin3 X
    rw [← objective_ex25_perm X σ, mat1_fin3_eq_vec]; exact (ex25_ordered_lower_bound h01 h12).1

/-- Ordered-sector characterization of global minimizers in the three-center `λ = 1` benchmark. -/
theorem mem_globalMinimizerSet_ex25_and_ordered_iff (x₁ x₂ x₃ : ℝ) :
    (mat1 ![x₁, x₂, x₃] ∈ globalMinimizerSet unitInterval1D 1 3 ex24Data ∧
      x₁ ≤ x₂ ∧ x₂ ≤ x₃) ↔
    (0 ≤ x₁ ∧ x₁ ≤ 2 / 3 ∧ x₂ = x₁ + 1 / 6 ∧ x₃ = x₁ + 1 / 3) := by
  rw [mem_globalMinimizerSet_iff, optimalValue_ex25]
  refine ⟨fun ⟨heq, h12, h23⟩ ↦ (ex25_ordered_lower_bound h12 h23).2.mp heq, ?_⟩
  rintro ⟨h0, h23, hx2, hx3⟩
  exact ⟨(ex25_ordered_lower_bound (by linarith) (by linarith)).2.mpr ⟨h0, h23, hx2, hx3⟩,
    by linarith, by linarith⟩

/-- Complete permutation-invariant characterization of the global minimizer set in the
three-center `λ = 1` benchmark. -/
theorem mem_globalMinimizerSet_ex25_iff (X : EuclideanMatrix 3 1) :
    X ∈ globalMinimizerSet unitInterval1D 1 3 ex24Data ↔
      ∃ σ : Equiv.Perm (Fin 3),
        0 ≤ (X (σ 0)) 0 ∧ (X (σ 0)) 0 ≤ 2 / 3 ∧
        (X (σ 1)) 0 = (X (σ 0)) 0 + 1 / 6 ∧ (X (σ 2)) 0 = (X (σ 0)) 0 + 1 / 3 := by
  constructor
  · intro hX
    obtain ⟨σ, h01, h12⟩ := exists_perm_ordered_fin3 X
    rw [mem_globalMinimizerSet_iff, optimalValue_ex25, ← objective_ex25_perm X σ,
      mat1_fin3_eq_vec] at hX
    exact ⟨σ, (ex25_ordered_lower_bound h01 h12).2.mp hX⟩
  · rintro ⟨σ, h0, h23, h1, h2⟩
    rw [mem_globalMinimizerSet_iff, optimalValue_ex25, ← objective_ex25_perm X σ, mat1_fin3_eq_vec]
    exact (ex25_ordered_lower_bound (by linarith) (by linarith)).2.mpr ⟨h0, h23, h1, h2⟩

/-- Witness that the global minimizer set of the three-center `λ = 1` benchmark contains
non-increasing permutations outside the ordered segment. -/
theorem erratum1_ex25_permuted_minimizer :
    Function.Injective ex24Data ∧
      mat1 ![1 / 3, 1 / 6, 0] ∈ globalMinimizerSet unitInterval1D 1 3 ex24Data ∧
      (mat1 ![1 / 3, 1 / 6, 0] 1) 0 ≠ (mat1 ![1 / 3, 1 / 6, 0] 0) 0 + 1 / 6 := by
  refine ⟨ex24Data_def ▸ injective_mat1_two (by norm_num), ?_, ?_⟩
  · rw [mem_globalMinimizerSet_ex25_iff]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    have hs0 : σ 0 = 2 := by decide
    have hs1 : σ 1 = 1 := by decide
    have hs2 : σ 2 = 0 := by decide
    refine ⟨σ, ?_, ?_, ?_, ?_⟩
    · rw [hs0]; simp only [mat1_apply, vec1Equiv_apply, Matrix.cons_val]; norm_num
    · rw [hs0]; simp only [mat1_apply, vec1Equiv_apply, Matrix.cons_val]; norm_num
    · rw [hs1, hs0]
      simp only [mat1_apply, vec1Equiv_apply, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · rw [hs2, hs0]
      simp only [mat1_apply, vec1Equiv_apply, Matrix.cons_val_zero, Matrix.cons_val]; norm_num
  · simp only [mat1_apply, vec1Equiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private lemma objective_ex25_lam_zero_apply (x₁ x₂ x₃ : ℝ) :
    objective unitInterval1D 0 ex24Data (mat1 ![x₁, x₂, x₃]) =
      min |x₁| (min |x₂| |x₃|) + min |x₁ - 1| (min |x₂ - 1| |x₃ - 1|) := by
  rw [objective_def, fusionPenalty_zero_left, add_zero, dataFidelity_def, Fin.sum_univ_two,
    inf'_fin3_eq, inf'_fin3_eq]
  simp only [ex24Data_def, mat1_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← map_sub, gauge_unitInterval1D_vec1, sub_zero]

/-- At `λ = 0`, the optimal value of the three-center one-dimensional problem is `0`. -/
theorem optimalValue_ex25_lam_zero : optimalValue unitInterval1D 0 3 ex24Data = 0 := by
  refine le_antisymm ?_ (optimalValue_nonneg unitInterval1D le_rfl 3 ex24Data)
  have hval : objective unitInterval1D 0 ex24Data (mat1 ![0, 0, 1]) = 0 := by
    rw [objective_ex25_lam_zero_apply]; norm_num
  exact (optimalValue_le_objective unitInterval1D le_rfl ex24Data (mat1 ![0, 0, 1])).trans_eq hval

/-- Both `(0, 0, 1)` and `(0, 1, 1)` are global minimizers when `λ = 0`. -/
theorem mem_globalMinimizerSet_ex25_lam_zero :
    mat1 ![0, 0, 1] ∈ globalMinimizerSet unitInterval1D 0 3 ex24Data ∧
      mat1 ![0, 1, 1] ∈ globalMinimizerSet unitInterval1D 0 3 ex24Data := by
  rw [mem_globalMinimizerSet_iff, mem_globalMinimizerSet_iff, optimalValue_ex25_lam_zero,
    objective_ex25_lam_zero_apply, objective_ex25_lam_zero_apply]; norm_num

end Example25

/-! ### 4. Duplicate-center grouping, tie-breaking, and effective-cluster bounds -/

section DuplicateCenterClustering
variable {n k q d : ℕ}

/-- Index class `C_s = {ℓ : Fin k | X ℓ = xHat s}` of centers occupying distinct location `s`. -/
def centerClass (xHat : EuclideanMatrix q d) (X : EuclideanMatrix k d) (s : Fin q) : Set (Fin k) :=
  {ℓ : Fin k | X ℓ = xHat s}

theorem centerClass_def (xHat : EuclideanMatrix q d) (X : EuclideanMatrix k d) (s : Fin q) :
    centerClass xHat X s = {ℓ : Fin k | X ℓ = xHat s} := by rfl
@[simp, grind =] theorem mem_centerClass_iff {xHat : EuclideanMatrix q d}
    {X : EuclideanMatrix k d} {s : Fin q} {ℓ : Fin k} :
    ℓ ∈ centerClass xHat X s ↔ X ℓ = xHat s := by rfl

section GroupedClusters
variable [NeZero k]

/-- Grouped attractive set `A_s(X) = ⋃_{ℓ ∈ C_s} A_ℓ(X)` for distinct center location `xHat s`. -/
def groupedAttractiveSet (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (xHat : EuclideanMatrix q d) (X : EuclideanMatrix k d) (s : Fin q) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ ℓ ∈ centerClass xHat X s, attractiveSet F A X ℓ

theorem groupedAttractiveSet_def (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (xHat : EuclideanMatrix q d) (X : EuclideanMatrix k d) (s : Fin q) :
    groupedAttractiveSet F A xHat X s = ⋃ ℓ ∈ centerClass xHat X s, attractiveSet F A X ℓ := by rfl

/-- Membership characterization of `groupedAttractiveSet F A xHat X s`. -/
theorem mem_groupedAttractiveSet_iff {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {xHat : EuclideanMatrix q d} {X : EuclideanMatrix k d}
    {s : Fin q} {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ groupedAttractiveSet F A xHat X s ↔
      ∃ ℓ : Fin k, X ℓ = xHat s ∧ a ∈ attractiveSet F A X ℓ := by
  simp only [groupedAttractiveSet, Set.mem_iUnion, mem_centerClass_iff, exists_prop]

/-- Finite set `J = {s : Fin q | (groupedAttractiveSet F A xHat X s).Nonempty}` of effective
grouped-attractive cluster indices. -/
noncomputable def effectiveClusterIndices (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (xHat : EuclideanMatrix q d) (X : EuclideanMatrix k d) :
    Finset (Fin q) := by
  classical exact Finset.univ.filter (fun s : Fin q ↦ (groupedAttractiveSet F A xHat X s).Nonempty)

theorem effectiveClusterIndices_def (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (xHat : EuclideanMatrix q d) (X : EuclideanMatrix k d) :
    (effectiveClusterIndices F A xHat X : Set (Fin q)) =
      {s : Fin q | (groupedAttractiveSet F A xHat X s).Nonempty} := by
  classical ext s; simp [effectiveClusterIndices]
@[simp, grind =] theorem mem_effectiveClusterIndices_iff {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {xHat : EuclideanMatrix q d} {X : EuclideanMatrix k d} {s : Fin q} :
    s ∈ effectiveClusterIndices F A xHat X ↔ (groupedAttractiveSet F A xHat X s).Nonempty := by
  classical simp [effectiveClusterIndices]

/-- Every demand point `A i` belongs to `groupedAttractiveSet F A xHat X s` for some `s` when
`Set.range xHat = Set.range X`. -/
theorem exists_mem_groupedAttractiveSet {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {xHat : EuclideanMatrix q d} {X : EuclideanMatrix k d}
    (hrange : Set.range xHat = Set.range X) (i : Fin n) :
    ∃ s : Fin q, A i ∈ groupedAttractiveSet F A xHat X s := by
  obtain ⟨ℓ, hℓ⟩ := nonempty_nearestCenterIndices F A X i
  obtain ⟨s, hs⟩ : X ℓ ∈ Set.range xHat := hrange.symm ▸ Set.mem_range_self ℓ
  exact ⟨s, mem_groupedAttractiveSet_iff.mpr ⟨ℓ, hs.symm, mem_nearestCenterIndices_iff.mp hℓ⟩⟩

/-- The union of `groupedAttractiveSet F A xHat X s` over all `s : Fin q` equals `demandSet A`
when `Set.range xHat = Set.range X`. -/
theorem iUnion_groupedAttractiveSet_eq_demandSet {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {xHat : EuclideanMatrix q d} {X : EuclideanMatrix k d}
    (hrange : Set.range xHat = Set.range X) :
    (⋃ s : Fin q, groupedAttractiveSet F A xHat X s) = demandSet A := by
  ext a; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨_, ha⟩ ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨_, _, hℓ⟩ := mem_groupedAttractiveSet_iff.mp ha; exact (mem_attractiveSet_iff.mp hℓ).1
  · obtain ⟨i, rfl⟩ := mem_demandSet_iff.mp ha; exact exists_mem_groupedAttractiveSet hrange i

end GroupedClusters

/-- Two-point dataset `{0, 10}` witnessing failure of disjointness and `|J| ≤ min {k, n}` for
untied grouped attractive sets. -/
noncomputable def erratum2Data : EuclideanMatrix 2 1 := mat1 ![0, 10]
theorem erratum2Data_def : erratum2Data = mat1 ![0, 10] := by rfl

/-- Three distinct centers `{-1, 1, 10}` tying at demand point `0` in `erratum2Data`. -/
noncomputable def erratum2Centers : EuclideanMatrix 3 1 := mat1 ![-1, 1, 10]
theorem erratum2Centers_def : erratum2Centers = mat1 ![-1, 1, 10] := by rfl

/-- Counterexample showing that without tie-breaking, grouped attractive sets of distinct centers
need not be pairwise disjoint and the number of nonempty grouped attractive sets can exceed
`min k n`. -/
theorem erratum2_prop27_counterexample :
    Function.Injective erratum2Data ∧ Function.Injective erratum2Centers ∧
      Set.range erratum2Centers = Set.range erratum2Centers ∧
      ¬ Pairwise (Function.onFun Disjoint
        (groupedAttractiveSet unitInterval1D erratum2Data erratum2Centers erratum2Centers)) ∧
      (effectiveClusterIndices unitInterval1D erratum2Data erratum2Centers erratum2Centers).card =
        3 ∧
      ¬ (effectiveClusterIndices unitInterval1D erratum2Data erratum2Centers erratum2Centers).card ≤
        min 3 2 := by
  have hmem : ∀ (i : Fin 2) (s : Fin 3),
      |(![-1, 1, 10] : Fin 3 → ℝ) s - (![0, 10] : Fin 2 → ℝ) i| =
        min |(-1 : ℝ) - (![0, 10] : Fin 2 → ℝ) i|
          (min |(1 : ℝ) - (![0, 10] : Fin 2 → ℝ) i|
            |(10 : ℝ) - (![0, 10] : Fin 2 → ℝ) i|) →
      erratum2Data i ∈
        groupedAttractiveSet unitInterval1D erratum2Data erratum2Centers erratum2Centers s := by
    intro i s h
    refine mem_groupedAttractiveSet_iff.mpr ⟨s, rfl, apply_mem_attractiveSet_iff.mpr ?_⟩
    rw [inf'_fin3_eq]
    simpa only [erratum2Centers_def, erratum2Data_def, mat1_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← map_sub, gauge_unitInterval1D_vec1] using h
  have h0_mem0 := hmem 0 0 (by simp only [Matrix.cons_val_zero]; norm_num)
  have h0_mem1 := hmem 0 1 (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have h1_mem2 := hmem 1 2 (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  have hnot_disj : ¬ Pairwise (Function.onFun Disjoint
      (groupedAttractiveSet unitInterval1D erratum2Data erratum2Centers erratum2Centers)) :=
    fun hpair ↦ Set.disjoint_left.mp (hpair (by decide : (0 : Fin 3) ≠ 1)) h0_mem0 h0_mem1
  have hJ_univ : effectiveClusterIndices unitInterval1D erratum2Data erratum2Centers
      erratum2Centers = Finset.univ := by
    ext s; simp only [mem_effectiveClusterIndices_iff, Finset.mem_univ, iff_true]; revert s
    exact Fin.forall_fin_succ.mpr ⟨⟨erratum2Data 0, h0_mem0⟩,
      Fin.forall_fin_two.mpr ⟨⟨erratum2Data 0, h0_mem1⟩, ⟨erratum2Data 1, h1_mem2⟩⟩⟩
  have hcard : (effectiveClusterIndices unitInterval1D erratum2Data erratum2Centers
      erratum2Centers).card = 3 := by rw [hJ_univ, Finset.card_univ, Fintype.card_fin]
  refine ⟨erratum2Data_def ▸ injective_mat1_two (by norm_num),
    erratum2Centers_def ▸ injective_mat1_three (by norm_num) (by norm_num), rfl, hnot_disj,
    hcard, ?_⟩
  rw [hcard]; omega

section NaturalClusters
variable [NeZero q]

/-- Finite set of indices `s : Fin q` whose tie-broken natural cluster `naturalCluster F A xHat s`
is nonempty. -/
noncomputable def effectiveNaturalIndices (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (xHat : EuclideanMatrix q d) : Finset (Fin q) := by
  classical exact Finset.univ.filter (fun s : Fin q ↦ (naturalCluster F A xHat s).Nonempty)

theorem effectiveNaturalIndices_def (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (xHat : EuclideanMatrix q d) :
    (effectiveNaturalIndices F A xHat : Set (Fin q)) =
      {s : Fin q | (naturalCluster F A xHat s).Nonempty} := by
  classical ext s; simp [effectiveNaturalIndices]
@[simp, grind =] theorem mem_effectiveNaturalIndices_iff {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {xHat : EuclideanMatrix q d} {s : Fin q} :
    s ∈ effectiveNaturalIndices F A xHat ↔ (naturalCluster F A xHat s).Nonempty := by
  classical simp [effectiveNaturalIndices]

/-- The nonempty tie-broken natural clusters on `xHat` cover `demandSet A`. -/
theorem biUnion_effectiveNaturalIndices_eq_demandSet (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (xHat : EuclideanMatrix q d) :
    (⋃ s ∈ effectiveNaturalIndices F A xHat, naturalCluster F A xHat s) = demandSet A := by
  rw [← iUnion_naturalCluster_eq_demandSet F A xHat]
  ext a; simp only [Set.mem_iUnion, mem_effectiveNaturalIndices_iff, exists_prop]
  exact ⟨fun ⟨s, _, ha⟩ ↦ ⟨s, ha⟩, fun ⟨s, ha⟩ ↦ ⟨s, ⟨a, ha⟩, ha⟩⟩

end NaturalClusters

private lemma card_le_of_injective_range_eq {xHat : EuclideanMatrix q d}
    {X : EuclideanMatrix k d} (hxHat : Function.Injective xHat)
    (hrange : Set.range xHat = Set.range X) : q ≤ k := by
  have hex : ∀ s : Fin q, ∃ ℓ : Fin k, X ℓ = xHat s := fun s ↦ by
    rw [← Set.mem_range, ← hrange]; exact Set.mem_range_self s
  choose f hf using hex
  have hfinj : Function.Injective f := fun s₁ s₂ h ↦
    hxHat ((hf s₁).symm.trans ((congr_arg X h).trans (hf s₂)))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hfinj

private lemma card_finset_le_n_of_pairwise_disjoint
    {A : EuclideanMatrix n d} {C : Fin q → Set (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ s : Fin q, C s ⊆ demandSet A) (hdisj : Pairwise (Function.onFun Disjoint C))
    (J : Finset (Fin q)) (hne : ∀ s ∈ J, (C s).Nonempty) : J.card ≤ n := by
  have hex : ∀ s : J, ∃ i : Fin n, A i ∈ C s.1 := fun s ↦ by
    obtain ⟨a, ha⟩ := hne s.1 s.2
    obtain ⟨i, rfl⟩ := mem_demandSet_iff.mp (hsub s.1 ha)
    exact ⟨i, ha⟩
  choose g hg using hex
  have hginj : Function.Injective g := fun s₁ s₂ h ↦ by
    by_contra hne_s
    exact Set.disjoint_left.mp (hdisj fun heq ↦ hne_s (Subtype.ext heq)) (hg s₁) (h ▸ hg s₂)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hginj

/-- For distinct centers `xHat` with `Set.range xHat = Set.range X`, the number of nonempty
tie-broken natural clusters satisfies `|effectiveNaturalIndices F A xHat| ≤ min k n`. -/
theorem card_effectiveNaturalIndices_le_min [NeZero q] (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) {xHat : EuclideanMatrix q d} {X : EuclideanMatrix k d}
    (hxHat : Function.Injective xHat) (hrange : Set.range xHat = Set.range X) :
    (effectiveNaturalIndices F A xHat).card ≤ min k n :=
  le_min
    ((Finset.card_le_univ _).trans
      (by simpa only [Fintype.card_fin] using card_le_of_injective_range_eq hxHat hrange))
    (card_finset_le_n_of_pairwise_disjoint
      (fun _ _ ha ↦ (mem_attractiveSet_iff.mp (mem_naturalCluster_iff.mp ha).1).1)
      (pairwise_disjoint_naturalCluster F A xHat) (effectiveNaturalIndices F A xHat)
      (fun _ hs ↦ mem_effectiveNaturalIndices_iff.mp hs))

/-- Tie-broken natural clustering on distinct centers `xHat` with `Set.range xHat = Set.range X`
partitions `demandSet A` into at most `min k n` nonempty clusters. -/
theorem effectiveNaturalIndices_partition_and_card_le_min [NeZero q]
    (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    {xHat : EuclideanMatrix q d} {X : EuclideanMatrix k d}
    (hxHat : Function.Injective xHat) (hrange : Set.range xHat = Set.range X) :
    (⋃ s ∈ effectiveNaturalIndices F A xHat, naturalCluster F A xHat s) = demandSet A ∧
      Pairwise (Function.onFun Disjoint (naturalCluster F A xHat)) ∧
      (effectiveNaturalIndices F A xHat).card ≤ min k n :=
  ⟨biUnion_effectiveNaturalIndices_eq_demandSet F A xHat,
    pairwise_disjoint_naturalCluster F A xHat,
    card_effectiveNaturalIndices_le_min F A hxHat hrange⟩

section DisjointGroupedClusters
variable [NeZero k] [NeZero q]

private lemma inf'_gauge_range_eq (F : Set (EuclideanSpace ℝ (Fin d)))
    {xHat : EuclideanMatrix q d} {X : EuclideanMatrix k d}
    (hrange : Set.range xHat = Set.range X) (a : EuclideanSpace ℝ (Fin d)) :
    Finset.univ.inf' Finset.univ_nonempty (fun r : Fin q ↦ gauge F (xHat r - a)) =
      Finset.univ.inf' Finset.univ_nonempty (fun r : Fin k ↦ gauge F (X r - a)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun ℓ _ ↦ ?_
    obtain ⟨s, hs⟩ : X ℓ ∈ Set.range xHat := hrange.symm ▸ Set.mem_range_self ℓ
    exact (Finset.inf'_le (f := fun r : Fin q ↦ gauge F (xHat r - a))
      (Finset.mem_univ s)).trans_eq (by rw [hs])
  · refine Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_
    obtain ⟨ℓ, hℓ⟩ : xHat s ∈ Set.range X := hrange ▸ Set.mem_range_self s
    exact (Finset.inf'_le (f := fun r : Fin k ↦ gauge F (X r - a))
      (Finset.mem_univ ℓ)).trans_eq (by rw [hℓ])

private lemma groupedAttractiveSet_eq_attractiveSet_xHat (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) {xHat : EuclideanMatrix q d} {X : EuclideanMatrix k d}
    (hrange : Set.range xHat = Set.range X) (s : Fin q) :
    groupedAttractiveSet F A xHat X s = attractiveSet F A xHat s := by
  ext a; rw [mem_groupedAttractiveSet_iff, mem_attractiveSet_iff]
  constructor
  · rintro ⟨ℓ, hℓ_eq, ha⟩
    rw [mem_attractiveSet_iff] at ha
    exact ⟨ha.1, by rw [← hℓ_eq, ha.2, inf'_gauge_range_eq F hrange a]⟩
  · rintro ⟨ha_mem, ha_eq⟩
    obtain ⟨ℓ, hℓ⟩ : xHat s ∈ Set.range X := hrange ▸ Set.mem_range_self s
    exact ⟨ℓ, hℓ, mem_attractiveSet_iff.mpr
      ⟨ha_mem, by rw [hℓ, ha_eq, inf'_gauge_range_eq F hrange a]⟩⟩

/-- When the grouped attractive sets `groupedAttractiveSet F A xHat X s` are pairwise disjoint,
they coincide with `naturalCluster F A xHat s`, their nonempty members cover `demandSet A`, and
the number of effective clusters satisfies `|effectiveClusterIndices F A xHat X| ≤ min k n`. -/
theorem card_effectiveClusterIndices_le_min_of_disjoint
    (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    {xHat : EuclideanMatrix q d} {X : EuclideanMatrix k d}
    (hxHat : Function.Injective xHat) (hrange : Set.range xHat = Set.range X)
    (hdisj : Pairwise (Function.onFun Disjoint (groupedAttractiveSet F A xHat X))) :
    (∀ s : Fin q, groupedAttractiveSet F A xHat X s = naturalCluster F A xHat s) ∧
      (⋃ s ∈ effectiveClusterIndices F A xHat X, groupedAttractiveSet F A xHat X s) =
        demandSet A ∧
      (effectiveClusterIndices F A xHat X).card ≤ min k n := by
  have heq : ∀ s : Fin q, groupedAttractiveSet F A xHat X s = naturalCluster F A xHat s := by
    intro s; ext a
    rw [mem_naturalCluster_iff, groupedAttractiveSet_eq_attractiveSet_xHat F A hrange s]
    refine ⟨fun ha ↦ ⟨ha, fun t ht hat ↦ ?_⟩, fun ha ↦ ha.1⟩
    have hd : Disjoint (groupedAttractiveSet F A xHat X t)
        (groupedAttractiveSet F A xHat X s) := hdisj ht.ne
    rw [groupedAttractiveSet_eq_attractiveSet_xHat F A hrange t,
      groupedAttractiveSet_eq_attractiveSet_xHat F A hrange s] at hd
    exact Set.disjoint_left.mp hd hat ha
  have hJ : effectiveClusterIndices F A xHat X = effectiveNaturalIndices F A xHat := by
    ext s; simp only [mem_effectiveClusterIndices_iff, mem_effectiveNaturalIndices_iff, heq s]
  refine ⟨heq, ?_, ?_⟩
  · simp_rw [hJ, heq]; exact biUnion_effectiveNaturalIndices_eq_demandSet F A xHat
  · rw [hJ]; exact card_effectiveNaturalIndices_le_min F A hxHat hrange

end DisjointGroupedClusters

/-! ### 5. Duplicated-center clustering benchmark `(0, 1/2, 1/2)` -/

section Example28

/-- Three-center configuration `(0, 1/2, 1/2)` with a duplicated center. -/
noncomputable def ex28Centers : EuclideanMatrix 3 1 := mat1 ![0, 1 / 2, 1 / 2]
theorem ex28Centers_def : ex28Centers = mat1 ![0, 1 / 2, 1 / 2] := by rfl

/-- Distinct center locations `(0, 1/2)` associated with `ex28Centers`. -/
noncomputable def ex28Distinct : EuclideanMatrix 2 1 := mat1 ![0, 1 / 2]
theorem ex28Distinct_def : ex28Distinct = mat1 ![0, 1 / 2] := by rfl

/-- The two representative centers in `ex28Distinct` are distinct. -/
theorem injective_ex28Distinct : Function.Injective ex28Distinct :=
  ex28Distinct_def ▸ injective_mat1_two (by norm_num)

/-- `ex28Distinct` and `ex28Centers` have the same set of center locations. -/
theorem range_ex28Distinct_eq_range_ex28Centers :
    Set.range ex28Distinct = Set.range ex28Centers := by
  ext v; simp only [Set.mem_range]
  constructor
  · rintro ⟨s, rfl⟩; revert s
    exact Fin.forall_fin_two.mpr ⟨⟨0, by simp [ex28Distinct_def, ex28Centers_def]⟩,
      ⟨1, by simp [ex28Distinct_def, ex28Centers_def]⟩⟩
  · rintro ⟨ℓ, rfl⟩; revert ℓ
    exact Fin.forall_fin_succ.mpr ⟨⟨0, by simp [ex28Distinct_def, ex28Centers_def]⟩,
      Fin.forall_fin_two.mpr ⟨⟨1, by simp [ex28Distinct_def, ex28Centers_def]⟩,
        ⟨1, by simp [ex28Distinct_def, ex28Centers_def]⟩⟩⟩

private lemma ex28_inf_zero :
    Finset.univ.inf' Finset.univ_nonempty
      (fun r : Fin 2 ↦ gauge unitInterval1D (ex28Distinct r - vec1Equiv 0)) = 0 := by
  rw [inf'_fin2_eq]; simp only [ex28Distinct_def, mat1_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← map_sub, gauge_unitInterval1D_vec1]; norm_num

private lemma ex28_inf_one :
    Finset.univ.inf' Finset.univ_nonempty
      (fun r : Fin 2 ↦ gauge unitInterval1D (ex28Distinct r - vec1Equiv 1)) = 1 / 2 := by
  rw [inf'_fin2_eq]; simp only [ex28Distinct_def, mat1_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← map_sub, gauge_unitInterval1D_vec1]; norm_num

/-- Grouped attractive set of the first distinct location `0` in `ex28Centers`. -/
theorem groupedAttractiveSet_ex28_zero :
    groupedAttractiveSet unitInterval1D ex24Data ex28Distinct ex28Centers 0 = {vec1Equiv 0} := by
  rw [groupedAttractiveSet_eq_attractiveSet_xHat unitInterval1D ex24Data
    range_ex28Distinct_eq_range_ex28Centers 0]
  ext a; simp only [mem_attractiveSet_iff, mem_demandSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, rfl⟩, hi⟩; revert i
    refine Fin.forall_fin_two.mpr ⟨fun _ ↦ by simp [ex24Data_def], fun hi ↦ ?_⟩
    have ha1 : ex24Data 1 = vec1Equiv 1 := by simp [ex24Data_def]
    rw [ha1, ex28_inf_one] at hi
    simp only [ex28Distinct_def, mat1_apply, Matrix.cons_val_zero, ← map_sub,
      gauge_unitInterval1D_vec1] at hi; norm_num at hi
  · rintro rfl; refine ⟨⟨0, by simp [ex24Data_def]⟩, ?_⟩
    rw [ex28_inf_zero]; simp only [ex28Distinct_def, mat1_apply, Matrix.cons_val_zero,
      ← map_sub, gauge_unitInterval1D_vec1]; norm_num

/-- Grouped attractive set of the duplicated second location `1 / 2` in `ex28Centers`. -/
theorem groupedAttractiveSet_ex28_one :
    groupedAttractiveSet unitInterval1D ex24Data ex28Distinct ex28Centers 1 = {vec1Equiv 1} := by
  rw [groupedAttractiveSet_eq_attractiveSet_xHat unitInterval1D ex24Data
    range_ex28Distinct_eq_range_ex28Centers 1]
  ext a; simp only [mem_attractiveSet_iff, mem_demandSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, rfl⟩, hi⟩; revert i
    refine Fin.forall_fin_two.mpr ⟨fun hi ↦ ?_, fun _ ↦ by simp [ex24Data_def]⟩
    have ha0 : ex24Data 0 = vec1Equiv 0 := by simp [ex24Data_def]
    rw [ha0, ex28_inf_zero] at hi
    simp only [ex28Distinct_def, mat1_apply, Matrix.cons_val_one, ← map_sub,
      gauge_unitInterval1D_vec1] at hi; norm_num at hi
  · rintro rfl; refine ⟨⟨1, by simp [ex24Data_def]⟩, ?_⟩
    rw [ex28_inf_one]; simp only [ex28Distinct_def, mat1_apply, Matrix.cons_val_one,
      ← map_sub, gauge_unitInterval1D_vec1]; norm_num

/-- The configuration `ex28Centers` induces `2` effective clusters on `ex24Data`. -/
theorem card_effectiveClusterIndices_ex28 :
    (effectiveClusterIndices unitInterval1D ex24Data ex28Distinct ex28Centers).card = 2 := by
  have hJ : effectiveClusterIndices unitInterval1D ex24Data ex28Distinct ex28Centers =
      Finset.univ := by
    ext s; simp only [mem_effectiveClusterIndices_iff, Finset.mem_univ, iff_true]; revert s
    exact Fin.forall_fin_two.mpr
      ⟨by rw [groupedAttractiveSet_ex28_zero]; exact Set.singleton_nonempty _,
       by rw [groupedAttractiveSet_ex28_one]; exact Set.singleton_nonempty _⟩
  rw [hJ, Finset.card_univ, Fintype.card_fin]

end Example28
end DuplicateCenterClustering

end Papers.arxiv_2601_16576
