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

public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2601_16576.Defs

/-!
# Stability of the Optimal Value Function and Global Optimal Solution Mapping

Quantitative Frobenius-norm Lipschitz estimates and Berge upper hemicontinuity under data
perturbations for the regularized Minkowski-gauge multifacility location problem
(`arXiv:2601.16576v1`).

## Main declarations

* Data-fidelity Lipschitz and joint continuity:
  `Papers.arxiv_2601_16576.abs_dataFidelity_sub_le`,
  `Papers.arxiv_2601_16576.lipschitzWith_dataFidelity_data`,
  `Papers.arxiv_2601_16576.continuous_uncurry_dataFidelity`,
  `Papers.arxiv_2601_16576.continuous_uncurry_objective`.
* Optimal value function Lipschitz stability:
  `Papers.arxiv_2601_16576.abs_optimalValue_sub_le`,
  `Papers.arxiv_2601_16576.lipschitzWith_optimalValue`,
  `Papers.arxiv_2601_16576.continuous_optimalValue`.
* Berge upper hemicontinuity (`UpperHemicontinuousAt`, `UpperHemicontinuous`) of `S`:
  `Papers.arxiv_2601_16576.upperHemicontinuousAt_iff_exists_open`,
  `Papers.arxiv_2601_16576.upperHemicontinuousAt_globalMinimizerSet`,
  `Papers.arxiv_2601_16576.upperHemicontinuous_globalMinimizerSet`.

## Source correspondence

* `\label{lem:Lip-D}`: `Papers.arxiv_2601_16576.abs_dataFidelity_sub_le`,
  `Papers.arxiv_2601_16576.lipschitzWith_dataFidelity_data`.
* `\label{thm:Lip-vk}`: `Papers.arxiv_2601_16576.abs_optimalValue_sub_le`,
  `Papers.arxiv_2601_16576.lipschitzWith_optimalValue`,
  `Papers.arxiv_2601_16576.continuous_optimalValue`.
* `\label{def:usc-neighborhood}` and the upper semicontinuity theorem for `S`:
  `Papers.arxiv_2601_16576.upperHemicontinuousAt_iff_exists_open`,
  `Papers.arxiv_2601_16576.upperHemicontinuousAt_globalMinimizerSet`,
  `Papers.arxiv_2601_16576.upperHemicontinuous_globalMinimizerSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_16576

open Set Filter
open scoped InnerProductSpace Pointwise Topology NNReal

/-! ### 1. Lipschitz continuity in the data matrix and joint continuity -/

section DataFidelityStability
variable {n k d : ℕ}

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hsq : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra! hlt
  linarith [pow_lt_pow_left₀ hlt hb two_ne_zero]

private lemma sum_norm_row_le_sqrt_mul_norm (M : EuclideanMatrix n d) :
    ∑ i : Fin n, ‖M i‖ ≤ Real.sqrt (n : ℝ) * ‖M‖ := by
  refine le_of_sq_le_sq_of_nonneg ?_ (by positivity)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n ↦ (1 : ℝ)) (fun i : Fin n ↦ ‖M i‖)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← norm_sq_euclideanMatrix, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using hcs

section NonemptyCenters
variable [NeZero k] {F : Set (EuclideanSpace ℝ (Fin d))}

private lemma inf'_gauge_sub_le (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F)
    (X : EuclideanMatrix k d) (a b : EuclideanSpace ℝ (Fin d)) :
    Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - a)) -
      Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - b)) ≤
      setMaxNorm (polarSet F) * ‖a - b‖ := by
  obtain ⟨ℓ₀, _, hℓ₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - b))
  have hle : Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - a)) ≤
      gauge F (X ℓ₀ - a) := Finset.inf'_le _ (Finset.mem_univ ℓ₀)
  have hlip := abs_gauge_sub_gauge_le_polarNorm hFconv hF0 (X ℓ₀ - a) (X ℓ₀ - b)
  rw [sub_sub_sub_cancel_left, norm_sub_rev] at hlip
  linarith [le_abs_self (gauge F (X ℓ₀ - a) - gauge F (X ℓ₀ - b))]

private lemma abs_inf'_gauge_sub_le (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F)
    (X : EuclideanMatrix k d) (a b : EuclideanSpace ℝ (Fin d)) :
    |Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - a)) -
      Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - b))| ≤
      setMaxNorm (polarSet F) * ‖a - b‖ := by
  rw [abs_sub_le_iff]
  refine ⟨inf'_gauge_sub_le hFconv hF0 X a b, ?_⟩
  simpa only [norm_sub_rev b a] using inf'_gauge_sub_le hFconv hF0 X b a

/-- Global Frobenius-norm Lipschitz bound on `A ↦ dataFidelity F A X` for convex `F` containing the
origin in its interior, with constant `setMaxNorm (polarSet F) * √n` independent of `X`. -/
theorem abs_dataFidelity_sub_le (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F)
    (X : EuclideanMatrix k d) (A B : EuclideanMatrix n d) :
    |dataFidelity F A X - dataFidelity F B X| ≤
      setMaxNorm (polarSet F) * Real.sqrt (n : ℝ) * ‖A - B‖ := by
  calc |dataFidelity F A X - dataFidelity F B X|
      = |∑ i : Fin n,
          (Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - A i)) -
            Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - B i)))| := by
        rw [dataFidelity_def, dataFidelity_def, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n,
          |Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - A i)) -
            Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - B i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, setMaxNorm (polarSet F) * ‖(A - B) i‖ :=
        Finset.sum_le_sum fun i _ ↦ abs_inf'_gauge_sub_le hFconv hF0 X (A i) (B i)
    _ = setMaxNorm (polarSet F) * ∑ i : Fin n, ‖(A - B) i‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ setMaxNorm (polarSet F) * (Real.sqrt (n : ℝ) * ‖A - B‖) :=
        mul_le_mul_of_nonneg_left (sum_norm_row_le_sqrt_mul_norm (A - B))
          (setMaxNorm_nonneg (nonempty_polarSet F))
    _ = setMaxNorm (polarSet F) * Real.sqrt (n : ℝ) * ‖A - B‖ := (mul_assoc _ _ _).symm

/-- `LipschitzWith` formulation of `abs_dataFidelity_sub_le` in the data matrix `A`. -/
theorem lipschitzWith_dataFidelity_data (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (X : EuclideanMatrix k d) :
    LipschitzWith (Real.toNNReal (setMaxNorm (polarSet F) * Real.sqrt (n : ℝ)))
      (fun A : EuclideanMatrix n d ↦ dataFidelity F A X) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    have hnn : 0 ≤ setMaxNorm (polarSet F) * Real.sqrt (n : ℝ) :=
      mul_nonneg (setMaxNorm_nonneg (nonempty_polarSet F)) (Real.sqrt_nonneg _)
    rw [Real.coe_toNNReal _ hnn, Real.dist_eq, dist_eq_norm]
    exact abs_dataFidelity_sub_le hFconv hF0 X A B

/-- Joint continuity of `(A, X) ↦ dataFidelity F A X` for convex `F` with `0 ∈ interior F`. -/
theorem continuous_uncurry_dataFidelity (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) :
    Continuous (Function.uncurry (dataFidelity F (n := n) (k := k))) := by
  have hg := continuous_gauge hFconv hF0
  have heq : Function.uncurry (dataFidelity F (n := n) (k := k)) =
      fun p : EuclideanMatrix n d × EuclideanMatrix k d ↦
        ∑ i : Fin n, Finset.univ.inf' Finset.univ_nonempty
          (fun ℓ : Fin k ↦ gauge F (p.2 ℓ - p.1 i)) := by
    ext ⟨A, X⟩; exact dataFidelity_def F A X
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦ Continuous.finset_inf'_apply Finset.univ_nonempty
    fun ℓ _ ↦ hg.comp (((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd).sub
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst))

/-- Joint continuity of `(A, X) ↦ objective F lam A X` for convex `F` with `0 ∈ interior F`. -/
theorem continuous_uncurry_objective (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (lam : ℝ) :
    Continuous (Function.uncurry (objective F lam (n := n) (k := k))) := by
  have heq : Function.uncurry (objective F lam (n := n) (k := k)) =
      fun p : EuclideanMatrix n d × EuclideanMatrix k d ↦
        Function.uncurry (dataFidelity F (n := n) (k := k)) p + fusionPenalty lam n p.2 := by
    ext ⟨A, X⟩; exact objective_def F lam A X
  rw [heq]
  exact (continuous_uncurry_dataFidelity hFconv hF0).add
    ((continuous_fusionPenalty lam n).comp continuous_snd)

end NonemptyCenters
end DataFidelityStability

/-! ### 2. Global Lipschitz continuity of the optimal value function -/

section OptimalValueStability
variable {n k d : ℕ} [NeZero k] {F : Set (EuclideanSpace ℝ (Fin d))}

private lemma objective_sub_objective_data (lam : ℝ)
    (A B : EuclideanMatrix n d) (X : EuclideanMatrix k d) :
    objective F lam A X - objective F lam B X = dataFidelity F A X - dataFidelity F B X := by
  rw [objective_def, objective_def, add_sub_add_right_eq_sub]

private lemma optimalValue_sub_le (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {lam : ℝ} (hlam : 0 ≤ lam)
    (A B : EuclideanMatrix n d) :
    optimalValue F lam k B - optimalValue F lam k A ≤
      setMaxNorm (polarSet F) * Real.sqrt (n : ℝ) * ‖B - A‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : sInf (Set.range (objective F lam A (k := k))) < optimalValue F lam k A + ε := by
    rw [← optimalValue_def]; linarith
  obtain ⟨_, ⟨Xε, rfl⟩, hXε⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  have hVB : optimalValue F lam k B ≤ objective F lam B Xε :=
    optimalValue_le_objective F hlam B Xε
  have hdiff : objective F lam B Xε - objective F lam A Xε ≤
      setMaxNorm (polarSet F) * Real.sqrt (n : ℝ) * ‖B - A‖ := by
    rw [objective_sub_objective_data]
    exact (le_abs_self _).trans (abs_dataFidelity_sub_le hFconv hF0 Xε B A)
  linarith

/-- Global Frobenius-norm Lipschitz estimate for `optimalValue F lam k` when `F` is convex with
`0 ∈ interior F` and `0 ≤ lam`. -/
theorem abs_optimalValue_sub_le (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {lam : ℝ} (hlam : 0 ≤ lam)
    (A B : EuclideanMatrix n d) :
    |optimalValue F lam k A - optimalValue F lam k B| ≤
      setMaxNorm (polarSet F) * Real.sqrt (n : ℝ) * ‖A - B‖ := by
  rw [abs_sub_le_iff]
  refine ⟨optimalValue_sub_le hFconv hF0 hlam B A, ?_⟩
  simpa only [norm_sub_rev B A] using optimalValue_sub_le hFconv hF0 hlam A B

/-- `LipschitzWith` formulation of `abs_optimalValue_sub_le` for `optimalValue F lam k`. -/
theorem lipschitzWith_optimalValue (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {lam : ℝ} (hlam : 0 ≤ lam) :
    LipschitzWith (Real.toNNReal (setMaxNorm (polarSet F) * Real.sqrt (n : ℝ)))
      (optimalValue F lam k (n := n)) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    have hnn : 0 ≤ setMaxNorm (polarSet F) * Real.sqrt (n : ℝ) :=
      mul_nonneg (setMaxNorm_nonneg (nonempty_polarSet F)) (Real.sqrt_nonneg _)
    rw [Real.coe_toNNReal _ hnn, Real.dist_eq, dist_eq_norm]
    exact abs_optimalValue_sub_le hFconv hF0 hlam A B

/-- Continuity of `optimalValue F lam k` for convex `F` with `0 ∈ interior F` and `0 ≤ lam`. -/
theorem continuous_optimalValue (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (optimalValue F lam k (n := n)) :=
  (lipschitzWith_optimalValue hFconv hF0 hlam).continuous

end OptimalValueStability

/-! ### 3. Berge upper hemicontinuity of the global optimal solution mapping -/

section UpperSemicontinuity

/-- Open-neighborhood characterization of `UpperHemicontinuousAt G a₀` (Berge upper
semicontinuity): for every open set `U` containing `G a₀`, there exists an open neighborhood `V`
of `a₀` such that `G a ⊆ U` for all `a ∈ V`. -/
theorem upperHemicontinuousAt_iff_exists_open {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {G : α → Set β} {a₀ : α} :
    UpperHemicontinuousAt G a₀ ↔
      ∀ U : Set β, IsOpen U → G a₀ ⊆ U → ∃ V : Set α, IsOpen V ∧ a₀ ∈ V ∧ ∀ a ∈ V, G a ⊆ U := by
  rw [upperHemicontinuousAt_iff]
  constructor
  · intro h U hU hsub
    obtain ⟨V, hV_sub, hV_open, ha₀⟩ := mem_nhds_iff.mp (h U (hU.mem_nhdsSet.mpr hsub))
    exact ⟨V, hV_open, ha₀, fun a ha ↦ hU.mem_nhdsSet.mp (hV_sub ha)⟩
  · intro h t ht
    obtain ⟨V, hV_open, ha₀, hV⟩ := h (interior t) isOpen_interior
      (subset_interior_iff_mem_nhdsSet.mpr ht)
    exact mem_nhds_iff.mpr ⟨V, fun a ha ↦ subset_interior_iff_mem_nhdsSet.mp (hV a ha),
      hV_open, ha₀⟩

section SolutionMapping
variable {n k d : ℕ} [NeZero n] [NeZero k] {F : Set (EuclideanSpace ℝ (Fin d))}

private lemma isBounded_sublevel_objective (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {lam : ℝ} (hlam : 0 < lam)
    (Abar : EuclideanMatrix n d) (M : ℝ) :
    Bornology.IsBounded {X : EuclideanMatrix k d | objective F lam Abar X ≤ M} := by
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  set c : ℝ := lam * (n : ℝ) / 2
  have hc_pos : 0 < c := by positivity
  have hF_nn : 0 ≤ setMaxNorm F := setMaxNorm_nonneg ⟨0, interior_subset hF0⟩
  set B : ℝ := setMaxNorm F * M' + ‖Abar‖ + Real.sqrt (M' / c)
  have hB_nn : 0 ≤ B := by positivity
  set R : ℝ := Real.sqrt (k : ℝ) * B
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanMatrix k d)) (r := R)).subset
    fun X hX ↦ ?_
  have hobj : dataFidelity F Abar X + fusionPenalty lam n X ≤ M' := by
    rw [← objective_def]; exact hX.trans (le_max_left M 0)
  have hD : dataFidelity F Abar X ≤ M' := by linarith [fusionPenalty_nonneg hlam.le n X]
  have hC : fusionPenalty lam n X ≤ M' := by linarith [dataFidelity_nonneg F Abar X]
  let i₀ : Fin n := ⟨0, Nat.pos_of_neZero n⟩
  have hinf_le : Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - Abar i₀)) ≤
      M' := by
    have hsingle : Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - Abar i₀)) ≤
        ∑ i : Fin n,
          Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - Abar i)) :=
      Finset.single_le_sum
        (f := fun i : Fin n ↦
          Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - Abar i)))
        (fun _ _ ↦ Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ gauge_nonneg _)
        (Finset.mem_univ i₀)
    exact hsingle.trans (dataFidelity_def F Abar X ▸ hD)
  obtain ⟨ℓ₀, _, hℓ₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - Abar i₀))
  have hg_ℓ₀ : gauge F (X ℓ₀ - Abar i₀) ≤ M' := hℓ₀ ▸ hinf_le
  have hsub_ℓ₀ : ‖X ℓ₀ - Abar i₀‖ ≤ setMaxNorm F * M' :=
    (norm_le_setMaxNorm_mul_gauge hFc hFconv hF0 (X ℓ₀ - Abar i₀)).trans
      (mul_le_mul_of_nonneg_left hg_ℓ₀ hF_nn)
  have hnorm_ℓ₀ : ‖X ℓ₀‖ ≤ setMaxNorm F * M' + ‖Abar‖ := by
    calc ‖X ℓ₀‖ = ‖(X ℓ₀ - Abar i₀) + Abar i₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖X ℓ₀ - Abar i₀‖ + ‖Abar i₀‖ := norm_add_le _ _
      _ ≤ setMaxNorm F * M' + ‖Abar‖ := add_le_add hsub_ℓ₀ (norm_row_le_norm Abar i₀)
  have hrow : ∀ r : Fin k, ‖X r‖ ≤ B := by
    intro r
    have hgap : ‖X r - X ℓ₀‖ ≤ Real.sqrt (M' / c) := by
      rcases eq_or_ne r ℓ₀ with rfl | hr
      · rw [sub_self, norm_zero]; exact Real.sqrt_nonneg _
      · refine Real.le_sqrt_of_sq_le ((le_div_iff₀' hc_pos).mpr ?_)
        have hsingle : ‖X ℓ₀ - X r‖ ^ 2 ≤ ∑ j ∈ Finset.univ.erase ℓ₀, ‖X ℓ₀ - X j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin k ↦ ‖X ℓ₀ - X j‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
        have hrem_nn : 0 ≤ (lam * (n : ℝ) / 2) * ∑ p ∈ Finset.univ.filter
            (fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ p.1 ≠ ℓ₀ ∧ p.2 ≠ ℓ₀), ‖X p.1 - X p.2‖ ^ 2 :=
          mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        calc c * ‖X r - X ℓ₀‖ ^ 2
            = (lam * (n : ℝ) / 2) * ‖X ℓ₀ - X r‖ ^ 2 := by rw [norm_sub_rev]
          _ ≤ (lam * (n : ℝ) / 2) * ∑ j ∈ Finset.univ.erase ℓ₀, ‖X ℓ₀ - X j‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsingle hc_pos.le
          _ ≤ fusionPenalty lam n X := by
              rw [fusionPenalty_eq_add_erase lam n X ℓ₀]; exact le_add_of_nonneg_right hrem_nn
          _ ≤ M' := hC
    calc ‖X r‖ = ‖X ℓ₀ + (X r - X ℓ₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖X ℓ₀‖ + ‖X r - X ℓ₀‖ := norm_add_le _ _
      _ ≤ B := add_le_add hnorm_ℓ₀ hgap
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq_of_nonneg ?_ (by positivity)
  calc ‖X‖ ^ 2 = ∑ r : Fin k, ‖X r‖ ^ 2 := norm_sq_euclideanMatrix X
    _ ≤ ∑ _ : Fin k, B ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow r) 2
    _ = R ^ 2 := by
        simp [R, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]

end SolutionMapping

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hm1_pos), one_div_lt hm1_pos hε]
  exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)

private lemma isCompact_closedBall_euclideanMatrix {k d : ℕ} (x : EuclideanMatrix k d) (r : ℝ) :
    IsCompact (Metric.closedBall x r) :=
  isCompact_closedBall x r

section GlobalMinimizerUSC
variable {n k d : ℕ} [NeZero k] {F : Set (EuclideanSpace ℝ (Fin d))}

private lemma objective_le_of_mem_globalMinimizerSet (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {lam : ℝ} (hlam : 0 ≤ lam)
    {A Abar : EuclideanMatrix n d} {X : EuclideanMatrix k d}
    (hX : X ∈ globalMinimizerSet F lam k A) (hA : ‖A - Abar‖ ≤ 1) :
    objective F lam Abar X ≤
      optimalValue F lam k Abar + 2 * (setMaxNorm (polarSet F) * Real.sqrt (n : ℝ)) := by
  let L : ℝ := setMaxNorm (polarSet F) * Real.sqrt (n : ℝ)
  have hL_nn : 0 ≤ L :=
    mul_nonneg (setMaxNorm_nonneg (nonempty_polarSet F)) (Real.sqrt_nonneg _)
  have hD : objective F lam Abar X - objective F lam A X ≤ L := by
    rw [objective_sub_objective_data]
    calc dataFidelity F Abar X - dataFidelity F A X
        ≤ |dataFidelity F Abar X - dataFidelity F A X| := le_abs_self _
      _ ≤ L * ‖Abar - A‖ := abs_dataFidelity_sub_le hFconv hF0 X Abar A
      _ = L * ‖A - Abar‖ := by rw [norm_sub_rev]
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hA hL_nn
      _ = L := mul_one L
  have hV : optimalValue F lam k A - optimalValue F lam k Abar ≤ L := by
    calc optimalValue F lam k A - optimalValue F lam k Abar
        ≤ |optimalValue F lam k A - optimalValue F lam k Abar| := le_abs_self _
      _ ≤ L * ‖A - Abar‖ := abs_optimalValue_sub_le hFconv hF0 hlam A Abar
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hA hL_nn
      _ = L := mul_one L
  have heq : objective F lam A X = optimalValue F lam k A := mem_globalMinimizerSet_iff.mp hX
  calc objective F lam Abar X
      = (objective F lam Abar X - objective F lam A X) +
          (optimalValue F lam k A - optimalValue F lam k Abar) + optimalValue F lam k Abar := by
        rw [heq]; ring
    _ ≤ L + L + optimalValue F lam k Abar := add_le_add (add_le_add hD hV) le_rfl
    _ = optimalValue F lam k Abar + 2 * L := by ring

variable [NeZero n]

/-- Pointwise Berge upper hemicontinuity of `globalMinimizerSet F lam k` at `Abar` for compact
convex `F` with `0 ∈ interior F`, `[NeZero n]`, `[NeZero k]`, and `0 < lam`. -/
theorem upperHemicontinuousAt_globalMinimizerSet (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {lam : ℝ} (hlam : 0 < lam)
    (Abar : EuclideanMatrix n d) :
    UpperHemicontinuousAt (globalMinimizerSet F lam k (n := n)) Abar := by
  rw [upperHemicontinuousAt_iff_exists_open]
  intro U hU hsub
  by_contra hnot
  have hseq_ex : ∀ m : ℕ, ∃ p : EuclideanMatrix n d × EuclideanMatrix k d,
      dist p.1 Abar < 1 / ((m : ℝ) + 1) ∧ p.2 ∈ globalMinimizerSet F lam k p.1 ∧ p.2 ∉ U := by
    intro m
    have hr_pos : 0 < 1 / ((m : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos m)
    have hball : ¬ ∀ A ∈ Metric.ball Abar (1 / ((m : ℝ) + 1)), globalMinimizerSet F lam k A ⊆ U :=
      fun hall ↦ hnot ⟨Metric.ball Abar (1 / ((m : ℝ) + 1)), Metric.isOpen_ball,
        Metric.mem_ball_self hr_pos, hall⟩
    obtain ⟨A, hA_not⟩ := not_forall.mp hball
    obtain ⟨hA_mem, hnot_sub⟩ := Classical.not_imp.mp hA_not
    obtain ⟨X, hX_min, hX_notU⟩ := Set.not_subset.mp hnot_sub
    exact ⟨(A, X), Metric.mem_ball.mp hA_mem, hX_min, hX_notU⟩
  obtain ⟨AX, hAX⟩ := Classical.axiomOfChoice hseq_ex
  have hA_tendsto : Tendsto (fun m ↦ (AX m).1) atTop (𝓝 Abar) :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ((hAX m).1).le) tendsto_inv_nat_add_one
  let M : ℝ := optimalValue F lam k Abar + 2 * (setMaxNorm (polarSet F) * Real.sqrt (n : ℝ))
  have hX_sublevel : ∀ m : ℕ, objective F lam Abar (AX m).2 ≤ M := by
    intro m
    have hnorm_le_one : ‖(AX m).1 - Abar‖ ≤ 1 := by
      rw [← dist_eq_norm]
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg m))
          (Nat.cast_add_one_pos m).le
      exact ((hAX m).1).le.trans h1
    exact objective_le_of_mem_globalMinimizerSet hFconv hF0 hlam.le (hAX m).2.1 hnorm_le_one
  obtain ⟨R, hR⟩ :=
    (isBounded_sublevel_objective (k := k) hFc hFconv hF0 hlam Abar M).subset_closedBall 0
  have hX_ball : ∀ m : ℕ, (AX m).2 ∈ Metric.closedBall (0 : EuclideanMatrix k d) R :=
    fun m ↦ hR (hX_sublevel m)
  obtain ⟨Xbar, _, φ, hφ_mono, hX_subseq⟩ :=
    (isCompact_closedBall_euclideanMatrix 0 R).tendsto_subseq hX_ball
  have hXbar_notU : Xbar ∉ U :=
    hU.isClosed_compl.mem_of_tendsto hX_subseq (Eventually.of_forall fun m ↦ (hAX (φ m)).2.2)
  have hA_subseq : Tendsto (fun m ↦ (AX (φ m)).1) atTop (𝓝 Abar) :=
    hA_tendsto.comp hφ_mono.tendsto_atTop
  have hobj_tendsto :
      Tendsto (fun m ↦ objective F lam (AX (φ m)).1 (AX (φ m)).2) atTop
        (𝓝 (objective F lam Abar Xbar)) :=
    ((continuous_uncurry_objective hFconv hF0 lam).tendsto (Abar, Xbar)).comp
      (hA_subseq.prodMk_nhds hX_subseq)
  have hval_tendsto :
      Tendsto (fun m ↦ optimalValue F lam k (AX (φ m)).1) atTop
        (𝓝 (optimalValue F lam k Abar)) :=
    ((continuous_optimalValue hFconv hF0 hlam.le).tendsto Abar).comp hA_subseq
  have hobj_eq_val :
      (fun m ↦ objective F lam (AX (φ m)).1 (AX (φ m)).2) =
        fun m ↦ optimalValue F lam k (AX (φ m)).1 :=
    funext fun m ↦ mem_globalMinimizerSet_iff.mp (hAX (φ m)).2.1
  rw [hobj_eq_val] at hobj_tendsto
  have hXbar_min : Xbar ∈ globalMinimizerSet F lam k Abar :=
    mem_globalMinimizerSet_iff.mpr (tendsto_nhds_unique hobj_tendsto hval_tendsto)
  exact hXbar_notU (hsub hXbar_min)

/-- Global Berge upper hemicontinuity of `globalMinimizerSet F lam k` on `EuclideanMatrix n d` for
compact convex `F` with `0 ∈ interior F`, `[NeZero n]`, `[NeZero k]`, and `0 < lam`. -/
theorem upperHemicontinuous_globalMinimizerSet (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {lam : ℝ} (hlam : 0 < lam) :
    UpperHemicontinuous (globalMinimizerSet F lam k (n := n)) :=
  upperHemicontinuous_iff.mpr fun Abar ↦
    upperHemicontinuousAt_globalMinimizerSet hFc hFconv hF0 hlam Abar

end GlobalMinimizerUSC
end UpperSemicontinuity

end Papers.arxiv_2601_16576
