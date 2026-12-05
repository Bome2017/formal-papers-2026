module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Rick Manzanares, Jay-Anne Bulauan, "A
   Probabilistic Interpretation of the Ball Mapper Graph", arXiv:2608.11397 (v1),
   https://arxiv.org/abs/2608.11397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11397.RelationalComparison
public import Papers.arxiv_2608_11397.PerturbationStability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Ball Mapper: Maximal Diagonal Couplings and Fused Transport Stability

Synthesizes the relational fused Gromov–Wasserstein comparison of Section 3.2 with the perturbation
stability theory of Section 3.3 of Manzanares and Bulauan, *A Probabilistic Interpretation of the
Ball Mapper Graph* (`arXiv:2608.11397v1`).

## Main declarations

- **Common-cover norm bridges and maximal diagonal coupling** (Section 3.2):
  `ProbBallMapperGraph.commonVertexL1Dist_eq_vecL1Dist`,
  `ProbBallMapperGraph.commonOverlapFrobeniusDist_eq_matrixFrobeniusDist`,
  `sharedMass`, `one_sub_sharedMass_eq_half_vecL1Dist`, `maximalDiagonalCoupling`,
  `maximalDiagonalCoupling_diag`, `sum_offDiag_maximalDiagonalCoupling`,
  `maximalDiagonalCoupling_self`.
- **Common-cover FGW upper bound** (Sections 3.2–3.3):
  `alignedFeatureGap`, `crossFeatureDiam`, `alignedRelationGap`, `crossRelationDiam`,
  `fgwDiscrepancy_one_le_of_commonCover`.
- **Pushforward sample integration and sampled graph constructor** (Section 3.3):
  `FinProbMeasure.sum_map_singleton`, `ProbBallMapperGraph.ofSample`,
  `ProbBallMapperGraph.ofSample_vertexWeight`, `ProbBallMapperGraph.ofSample_softOverlap`.
- **Fixed-cover and recomputed-cover FGW stability** (Section 3.3):
  `fixedCover_fgwDiscrepancy_stability`, `activeIndexSet_eq_of_notMem_shifted_boundaryBand`,
  `recomputedRadial_vertexL1_stability`, `recomputedRadial_fgwDiscrepancy_stability`,
  `exists_recomputedRadial_fgw_stability_witness`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2608.11397v1`), Section 3.2
(`main.tex` lines 727–732, couplings concentrating mass on corresponding vertices) and Section 3.3
(`main.tex` lines 773–810, fixed-cover and recomputed-cover quantitative stability estimates for
$\mathrm{FGW}_{1, \eta}(\mathsf{G}_X, \mathsf{G}_{X'})$ under Lipschitz regularity of
membership rules, vertex features, and relation functions).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2608_11397

/-! ### 1. Common-Cover Metric Bridges and Maximal Diagonal Couplings -/

section MaximalDiagonalCoupling

namespace ProbBallMapperGraph

variable {X₁ X₂ V : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
  [Fintype X₁] [Fintype X₂] [Fintype V]

/-- `commonVertexL1Dist` agrees identically with `vecL1Dist` on vertex weight vectors. -/
theorem commonVertexL1Dist_eq_vecL1Dist
    (G₁ : ProbBallMapperGraph X₁ V) (G₂ : ProbBallMapperGraph X₂ V) :
    G₁.commonVertexL1Dist G₂ = vecL1Dist G₁.vertexWeight G₂.vertexWeight := by
  rw [commonVertexL1Dist_def, vecL1Dist_def]

/-- `commonOverlapFrobeniusDist` agrees identically with `matrixFrobeniusDist` on soft overlap
matrices. -/
theorem commonOverlapFrobeniusDist_eq_matrixFrobeniusDist
    (G₁ : ProbBallMapperGraph X₁ V) (G₂ : ProbBallMapperGraph X₂ V) :
    G₁.commonOverlapFrobeniusDist G₂ =
      matrixFrobeniusDist G₁.softOverlap G₂.softOverlap := by
  rw [commonOverlapFrobeniusDist_def, matrixFrobeniusDist_def]

end ProbBallMapperGraph

variable {V : Type*} [Fintype V]

/-- Total shared diagonal mass $\sum_{i \in V} \min(\mu_1(\{i\}), \mu_2(\{i\}))$ between two finite
probability measures on $V$. -/
def sharedMass (μ₁ μ₂ : FinProbMeasure V) : ℝ :=
  ∑ i : V, min (μ₁ {i}) (μ₂ {i})

/-- Unfolding formula for `sharedMass`. -/
lemma sharedMass_def (μ₁ μ₂ : FinProbMeasure V) :
    sharedMass μ₁ μ₂ = ∑ i : V, min (μ₁ {i}) (μ₂ {i}) := by
  unfold sharedMass; rfl

/-- Nonnegativity of `sharedMass`. -/
lemma sharedMass_nonneg (μ₁ μ₂ : FinProbMeasure V) : 0 ≤ sharedMass μ₁ μ₂ := by
  rw [sharedMass_def]
  exact Finset.sum_nonneg fun i _ ↦ le_min (μ₁.nonneg {i}) (μ₂.nonneg {i})

/-- Upper bound `sharedMass μ₁ μ₂ ≤ 1`. -/
lemma sharedMass_le_one (μ₁ μ₂ : FinProbMeasure V) : sharedMass μ₁ μ₂ ≤ 1 := by
  rw [sharedMass_def]
  calc ∑ i : V, min (μ₁ {i}) (μ₂ {i})
      ≤ ∑ i : V, μ₁ {i} := Finset.sum_le_sum fun i _ ↦ min_le_left _ _
    _ = 1 := μ₁.sum_singleton_univ

/-- Exact identity $1 - \sum_i \min(\mu_1(\{i\}), \mu_2(\{i\})) = \frac{1}{2} \|\mu_1 - \mu_2\|_1$.
-/
theorem one_sub_sharedMass_eq_half_vecL1Dist (μ₁ μ₂ : FinProbMeasure V) :
    1 - sharedMass μ₁ μ₂ =
      (1 / 2) * vecL1Dist (fun i ↦ μ₁ {i}) (fun i ↦ μ₂ {i}) := by
  have hpt : ∀ a b : ℝ, a + b - 2 * min a b = |a - b| := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsum : ∑ i : V, (μ₁ {i} + μ₂ {i} - 2 * min (μ₁ {i}) (μ₂ {i})) =
      vecL1Dist (fun i ↦ μ₁ {i}) (fun i ↦ μ₂ {i}) := by
    rw [vecL1Dist_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hpt (μ₁ {i}) (μ₂ {i})
  have hexp : ∑ i : V, (μ₁ {i} + μ₂ {i} - 2 * min (μ₁ {i}) (μ₂ {i})) =
      (∑ i : V, μ₁ {i}) + (∑ i : V, μ₂ {i}) - 2 * sharedMass μ₁ μ₂ := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sharedMass_def]
  rw [hexp, μ₁.sum_singleton_univ, μ₂.sum_singleton_univ] at hsum
  linarith

private lemma singleton_eq_of_sharedMass_eq_one {μ₁ μ₂ : FinProbMeasure V}
    (h : sharedMass μ₁ μ₂ = 1) (i : V) : μ₁ {i} = μ₂ {i} := by
  have h0 : vecL1Dist (fun j ↦ μ₁ {j}) (fun j ↦ μ₂ {j}) = 0 := by
    linarith [one_sub_sharedMass_eq_half_vecL1Dist μ₁ μ₂]
  have hle : |μ₁ {i} - μ₂ {i}| ≤ vecL1Dist (fun j ↦ μ₁ {j}) (fun j ↦ μ₂ {j}) := by
    rw [vecL1Dist_apply]
    exact Finset.single_le_sum (f := fun j ↦ |μ₁ {j} - μ₂ {j}|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hle.trans_eq h0) (abs_nonneg _)))

/-- Maximal diagonal coupling $\pi \in \Gamma(\mu_1, \mu_2)$ placing mass $\min(\mu_1(i), \mu_2(i))$
on each aligned pair $(i, i)$ and distributing any residual total-variation mass proportionally off
the diagonal (`main.tex` Section 3.2). -/
noncomputable def maximalDiagonalCoupling [DecidableEq V]
    (μ₁ μ₂ : FinProbMeasure V) : FinProbCoupling μ₁ μ₂ where
  entry i k :=
    (if i = k then min (μ₁ {i}) (μ₂ {i}) else 0) +
      if sharedMass μ₁ μ₂ = 1 then 0
      else (μ₁ {i} - min (μ₁ {i}) (μ₂ {i})) * (μ₂ {k} - min (μ₁ {k}) (μ₂ {k})) /
        (1 - sharedMass μ₁ μ₂)
  nonneg' i k := by
    refine add_nonneg ?_ ?_
    · split_ifs
      · exact le_min (μ₁.nonneg {i}) (μ₂.nonneg {i})
      · exact le_rfl
    · split_ifs with h1
      · exact le_rfl
      · have hpos : 0 < 1 - sharedMass μ₁ μ₂ :=
          lt_of_le_of_ne (sub_nonneg.mpr (sharedMass_le_one μ₁ μ₂))
            (fun h0 ↦ h1 (by linarith))
        exact div_nonneg
          (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _)))
          hpos.le
  row_sum' i := by
    rw [Finset.sum_add_distrib]
    have hdiag : (∑ k : V, if i = k then min (μ₁ {i}) (μ₂ {i}) else 0) =
        min (μ₁ {i}) (μ₂ {i}) := by simp
    rw [hdiag]
    split_ifs with h1
    · rw [Finset.sum_const_zero, add_zero, singleton_eq_of_sharedMass_eq_one h1 i, min_self]
    · have hne : 1 - sharedMass μ₁ μ₂ ≠ 0 := fun h0 ↦ h1 (by linarith)
      have hrem : (∑ k : V, (μ₂ {k} - min (μ₁ {k}) (μ₂ {k}))) = 1 - sharedMass μ₁ μ₂ := by
        rw [Finset.sum_sub_distrib, μ₂.sum_singleton_univ, ← sharedMass_def]
      have hpull : (∑ k : V,
          (μ₁ {i} - min (μ₁ {i}) (μ₂ {i})) * (μ₂ {k} - min (μ₁ {k}) (μ₂ {k})) /
            (1 - sharedMass μ₁ μ₂)) =
          (μ₁ {i} - min (μ₁ {i}) (μ₂ {i})) *
            (∑ k : V, (μ₂ {k} - min (μ₁ {k}) (μ₂ {k}))) / (1 - sharedMass μ₁ μ₂) := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      rw [hpull, hrem, mul_div_cancel_right₀ _ hne]; ring
  col_sum' k := by
    rw [Finset.sum_add_distrib]
    have hdiag : (∑ i : V, if i = k then min (μ₁ {i}) (μ₂ {i}) else 0) =
        min (μ₁ {k}) (μ₂ {k}) := by simp
    rw [hdiag]
    split_ifs with h1
    · rw [Finset.sum_const_zero, add_zero, ← singleton_eq_of_sharedMass_eq_one h1 k, min_self]
    · have hne : 1 - sharedMass μ₁ μ₂ ≠ 0 := fun h0 ↦ h1 (by linarith)
      have hrem : (∑ i : V, (μ₁ {i} - min (μ₁ {i}) (μ₂ {i}))) = 1 - sharedMass μ₁ μ₂ := by
        rw [Finset.sum_sub_distrib, μ₁.sum_singleton_univ, ← sharedMass_def]
      have hpull : (∑ i : V,
          (μ₁ {i} - min (μ₁ {i}) (μ₂ {i})) * (μ₂ {k} - min (μ₁ {k}) (μ₂ {k})) /
            (1 - sharedMass μ₁ μ₂)) =
          (∑ i : V, (μ₁ {i} - min (μ₁ {i}) (μ₂ {i}))) *
            (μ₂ {k} - min (μ₁ {k}) (μ₂ {k})) / (1 - sharedMass μ₁ μ₂) := by
        rw [← Finset.sum_div, ← Finset.sum_mul]
      rw [hpull, hrem, mul_div_cancel_left₀ _ hne]; ring

/-- Diagonal evaluation `maximalDiagonalCoupling μ₁ μ₂ i i = min (μ₁ {i}) (μ₂ {i})`. -/
theorem maximalDiagonalCoupling_diag [DecidableEq V]
    (μ₁ μ₂ : FinProbMeasure V) (i : V) :
    maximalDiagonalCoupling μ₁ μ₂ i i = min (μ₁ {i}) (μ₂ {i}) := by
  unfold maximalDiagonalCoupling
  simp only [↓reduceIte]
  have hprod : (μ₁ {i} - min (μ₁ {i}) (μ₂ {i})) * (μ₂ {i} - min (μ₁ {i}) (μ₂ {i})) = 0 := by
    rcases le_total (μ₁ {i}) (μ₂ {i}) with h | h
    · rw [min_eq_left h, sub_self, zero_mul]
    · rw [min_eq_right h, sub_self, mul_zero]
  split_ifs
  · ring
  · rw [hprod, zero_div, add_zero]

/-- Exact off-diagonal mass identity: the total mass placed off the diagonal by
`maximalDiagonalCoupling μ₁ μ₂` equals $\frac{1}{2} \|\mu_1 - \mu_2\|_1$. -/
theorem sum_offDiag_maximalDiagonalCoupling [DecidableEq V] (μ₁ μ₂ : FinProbMeasure V) :
    (∑ i : V, ∑ k ∈ Finset.univ.erase i, maximalDiagonalCoupling μ₁ μ₂ i k) =
      (1 / 2) * vecL1Dist (fun i ↦ μ₁ {i}) (fun i ↦ μ₂ {i}) := by
  have hrow : ∀ i : V, ∑ k ∈ Finset.univ.erase i, maximalDiagonalCoupling μ₁ μ₂ i k =
      μ₁ {i} - min (μ₁ {i}) (μ₂ {i}) := fun i ↦ by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun k ↦ maximalDiagonalCoupling μ₁ μ₂ i k) (Finset.mem_univ i)
    rw [(maximalDiagonalCoupling μ₁ μ₂).row_sum i, maximalDiagonalCoupling_diag] at hadd
    linarith
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, μ₁.sum_singleton_univ, ← sharedMass_def,
    one_sub_sharedMass_eq_half_vecL1Dist]

/-- When $\mu_1 = \mu_2$, `maximalDiagonalCoupling` coincides with `identityCoupling`. -/
theorem maximalDiagonalCoupling_self [DecidableEq V] (μ : FinProbMeasure V) :
    maximalDiagonalCoupling μ μ = FinProbCoupling.identityCoupling μ := by
  have hsh : sharedMass μ μ = 1 := by
    simp only [sharedMass_def, min_self]
    exact μ.sum_singleton_univ
  refine FinProbCoupling.ext_apply_iff.mpr fun i k ↦ ?_
  unfold maximalDiagonalCoupling
  simp only [hsh, ↓reduceIte, add_zero, min_self, FinProbCoupling.identityCoupling_apply]

end MaximalDiagonalCoupling

/-! ### 2. Common-Cover FGW Upper Bound -/

section CommonCoverFGWBound

variable {X₁ X₂ V Φ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
  [Fintype X₁] [Fintype X₂] [Fintype V] [PseudoMetricSpace Φ]

/-- Maximum aligned feature distance $\max_{i \in V} d(\phi_1(i), \phi_2(i))$. -/
noncomputable def alignedFeatureGap [Nonempty V] (φ₁ φ₂ : V → Φ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ dist (φ₁ i) (φ₂ i)

/-- Unfolding formula for `alignedFeatureGap`. -/
lemma alignedFeatureGap_def [Nonempty V] (φ₁ φ₂ : V → Φ) :
    alignedFeatureGap φ₁ φ₂ =
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ dist (φ₁ i) (φ₂ i) := by
  unfold alignedFeatureGap; rfl

/-- Cross-graph feature diameter $\max_{i, k \in V} d(\phi_1(i), \phi_2(k))$. -/
noncomputable def crossFeatureDiam [Nonempty V] (φ₁ φ₂ : V → Φ) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup'
    (Finset.univ_nonempty.product Finset.univ_nonempty) fun p : V × V ↦ dist (φ₁ p.1) (φ₂ p.2)

/-- Unfolding formula for `crossFeatureDiam`. -/
lemma crossFeatureDiam_def [Nonempty V] (φ₁ φ₂ : V → Φ) :
    crossFeatureDiam φ₁ φ₂ =
      (Finset.univ ×ˢ Finset.univ).sup'
        (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p : V × V ↦ dist (φ₁ p.1) (φ₂ p.2) := by
  unfold crossFeatureDiam; rfl

/-- Maximum aligned relation discrepancy $\max_{i, k \in V} |R_1(i, k) - R_2(i, k)|$. -/
noncomputable def alignedRelationGap [Nonempty V] (R₁ R₂ : V → V → ℝ) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup'
    (Finset.univ_nonempty.product Finset.univ_nonempty) fun p : V × V ↦ |R₁ p.1 p.2 - R₂ p.1 p.2|

/-- Unfolding formula for `alignedRelationGap`. -/
lemma alignedRelationGap_def [Nonempty V] (R₁ R₂ : V → V → ℝ) :
    alignedRelationGap R₁ R₂ =
      (Finset.univ ×ˢ Finset.univ).sup'
        (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p : V × V ↦ |R₁ p.1 p.2 - R₂ p.1 p.2| := by
  unfold alignedRelationGap; rfl

/-- Cross-graph relation diameter $\max_{i, k, j, \ell \in V} |R_1(i, k) - R_2(j, \ell)|$. -/
noncomputable def crossRelationDiam [Nonempty V] (R₁ R₂ : V → V → ℝ) : ℝ :=
  ((Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ)).sup'
    ((Finset.univ_nonempty.product Finset.univ_nonempty).product
      (Finset.univ_nonempty.product Finset.univ_nonempty))
    fun q : (V × V) × (V × V) ↦ |R₁ q.1.1 q.1.2 - R₂ q.2.1 q.2.2|

/-- Unfolding formula for `crossRelationDiam`. -/
lemma crossRelationDiam_def [Nonempty V] (R₁ R₂ : V → V → ℝ) :
    crossRelationDiam R₁ R₂ =
      ((Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ)).sup'
        ((Finset.univ_nonempty.product Finset.univ_nonempty).product
          (Finset.univ_nonempty.product Finset.univ_nonempty))
        fun q : (V × V) × (V × V) ↦ |R₁ q.1.1 q.1.2 - R₂ q.2.1 q.2.2| := by
  unfold crossRelationDiam; rfl

/-- Nonnegativity of `crossFeatureDiam`. -/
lemma crossFeatureDiam_nonneg [Nonempty V] (φ₁ φ₂ : V → Φ) : 0 ≤ crossFeatureDiam φ₁ φ₂ := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  rw [crossFeatureDiam_def]
  exact dist_nonneg.trans (Finset.le_sup' (f := fun p : V × V ↦ dist (φ₁ p.1) (φ₂ p.2))
    (b := (i₀, i₀)) (Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ i₀⟩))

/-- Nonnegativity of `crossRelationDiam`. -/
lemma crossRelationDiam_nonneg [Nonempty V] (R₁ R₂ : V → V → ℝ) : 0 ≤ crossRelationDiam R₁ R₂ := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  rw [crossRelationDiam_def]
  exact (abs_nonneg _).trans (Finset.le_sup'
    (f := fun q : (V × V) × (V × V) ↦ |R₁ q.1.1 q.1.2 - R₂ q.2.1 q.2.2|)
    (b := ((i₀, i₀), (i₀, i₀)))
    (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ i₀⟩,
      Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ i₀⟩⟩))

private lemma sum_ite_ne_eq_erase [DecidableEq V] (f : V → ℝ) (i : V) :
    (∑ j : V, if i = j then 0 else f j) = ∑ j ∈ Finset.univ.erase i, f j := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then 0 else f j) (Finset.mem_univ i)]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦
    ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_erase.mp hj).1 h.symm)

/-- Common-cover quantitative upper bound on $\mathrm{FGW}_{1, \eta}(\mathsf{G}_1,
\mathsf{G}_2)$ obtained by evaluating `fgwCost` on `maximalDiagonalCoupling`. -/
theorem fgwDiscrepancy_one_le_of_commonCover
    {η : ℝ} (hη : η ∈ Set.Icc 0 1)
    (φ₁ φ₂ : V → Φ) (R₁ R₂ : V → V → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V) (G₂ : ProbBallMapperGraph X₂ V) :
    have : Nonempty V := G₁.nonemptyVertex
    fgwDiscrepancy 1 η φ₁ φ₂ R₁ R₂ G₁ G₂ ≤
      (1 - η) * (alignedFeatureGap φ₁ φ₂ +
          (crossFeatureDiam φ₁ φ₂ / 2) * G₁.commonVertexL1Dist G₂) +
        η * (alignedRelationGap R₁ R₂ +
          crossRelationDiam R₁ R₂ * G₁.commonVertexL1Dist G₂) := by
  have : Nonempty V := G₁.nonemptyVertex
  classical
  let π : GraphCoupling G₁ G₂ := maximalDiagonalCoupling G₁.vertexDist G₂.vertexDist
  have hl1 : vecL1Dist (fun i ↦ G₁.vertexDist {i}) (fun i ↦ G₂.vertexDist {i}) =
      G₁.commonVertexL1Dist G₂ := by
    rw [G₁.commonVertexL1Dist_eq_vecL1Dist G₂, vecL1Dist_apply, vecL1Dist_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [G₁.vertexWeight_apply, G₂.vertexWeight_apply]
  have hoff : (∑ i : V, ∑ j ∈ Finset.univ.erase i, π i j) =
      (1 / 2) * G₁.commonVertexL1Dist G₂ := by
    rw [sum_offDiag_maximalDiagonalCoupling, hl1]
  have hdiag_sum : ∑ i : V, π i i ≤ 1 := by
    calc ∑ i : V, π i i
        ≤ ∑ i : V, ∑ j : V, π i j := Finset.sum_le_sum fun i _ ↦
          Finset.single_le_sum (fun j _ ↦ π.nonneg i j) (Finset.mem_univ i)
      _ = 1 := π.sum_eq_one
  have hgap_φ : ∀ i : V, dist (φ₁ i) (φ₂ i) ≤ alignedFeatureGap φ₁ φ₂ := fun i ↦ by
    rw [alignedFeatureGap_def]
    exact Finset.le_sup' (f := fun i' : V ↦ dist (φ₁ i') (φ₂ i')) (Finset.mem_univ i)
  have hdiam_φ : ∀ i j : V, dist (φ₁ i) (φ₂ j) ≤ crossFeatureDiam φ₁ φ₂ := fun i j ↦ by
    rw [crossFeatureDiam_def]
    exact Finset.le_sup' (f := fun p : V × V ↦ dist (φ₁ p.1) (φ₂ p.2))
      (b := (i, j)) (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
  have hgap_φ_nn : 0 ≤ alignedFeatureGap φ₁ φ₂ := by
    obtain ⟨i₀⟩ := ‹Nonempty V›; exact dist_nonneg.trans (hgap_φ i₀)
  have hfeat : featureTransportCost (fun u v : Φ ↦ dist u v ^ (1 : ℝ)) φ₁ φ₂ π ≤
      alignedFeatureGap φ₁ φ₂ + (crossFeatureDiam φ₁ φ₂ / 2) * G₁.commonVertexL1Dist G₂ := by
    rw [featureTransportCost_def]
    have hsplit : (∑ i : V, ∑ j : V, dist (φ₁ i) (φ₂ j) ^ (1 : ℝ) * π i j) =
        (∑ i : V, dist (φ₁ i) (φ₂ i) * π i i) +
          ∑ i : V, ∑ j ∈ Finset.univ.erase i, dist (φ₁ i) (φ₂ j) * π i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Real.rpow_one]
      exact (Finset.add_sum_erase Finset.univ
        (fun j ↦ dist (φ₁ i) (φ₂ j) * π i j) (Finset.mem_univ i)).symm
    rw [hsplit]
    have h1 : ∑ i : V, dist (φ₁ i) (φ₂ i) * π i i ≤ alignedFeatureGap φ₁ φ₂ := by
      calc ∑ i : V, dist (φ₁ i) (φ₂ i) * π i i
          ≤ ∑ i : V, alignedFeatureGap φ₁ φ₂ * π i i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hgap_φ i) (π.nonneg i i)
        _ = alignedFeatureGap φ₁ φ₂ * ∑ i : V, π i i := (Finset.mul_sum _ _ _).symm
        _ ≤ alignedFeatureGap φ₁ φ₂ * 1 := mul_le_mul_of_nonneg_left hdiag_sum hgap_φ_nn
        _ = alignedFeatureGap φ₁ φ₂ := mul_one _
    have h2 : ∑ i : V, ∑ j ∈ Finset.univ.erase i, dist (φ₁ i) (φ₂ j) * π i j ≤
        (crossFeatureDiam φ₁ φ₂ / 2) * G₁.commonVertexL1Dist G₂ := by
      calc ∑ i : V, ∑ j ∈ Finset.univ.erase i, dist (φ₁ i) (φ₂ j) * π i j
          ≤ ∑ i : V, ∑ j ∈ Finset.univ.erase i, crossFeatureDiam φ₁ φ₂ * π i j :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hdiam_φ i j) (π.nonneg i j)
        _ = crossFeatureDiam φ₁ φ₂ * ∑ i : V, ∑ j ∈ Finset.univ.erase i, π i j := by
            simp_rw [← Finset.mul_sum]
        _ = (crossFeatureDiam φ₁ φ₂ / 2) * G₁.commonVertexL1Dist G₂ := by rw [hoff]; ring
    exact add_le_add h1 h2
  have hgap_R : ∀ i k : V, |R₁ i k - R₂ i k| ≤ alignedRelationGap R₁ R₂ := fun i k ↦ by
    rw [alignedRelationGap_def]
    exact Finset.le_sup' (f := fun p : V × V ↦ |R₁ p.1 p.2 - R₂ p.1 p.2|)
      (b := (i, k)) (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ k⟩)
  have hdiam_R : ∀ i k j l : V, |R₁ i k - R₂ j l| ≤ crossRelationDiam R₁ R₂ := fun i k j l ↦ by
    rw [crossRelationDiam_def]
    exact Finset.le_sup' (f := fun q : (V × V) × (V × V) ↦ |R₁ q.1.1 q.1.2 - R₂ q.2.1 q.2.2|)
      (b := ((i, k), (j, l)))
      (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ k⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ l⟩⟩)
  have hgap_R_nn : 0 ≤ alignedRelationGap R₁ R₂ := by
    obtain ⟨i₀⟩ := ‹Nonempty V›; exact (abs_nonneg _).trans (hgap_R i₀ i₀)
  have hdiam_R_nn : 0 ≤ crossRelationDiam R₁ R₂ := crossRelationDiam_nonneg R₁ R₂
  have hstruct : structuralCost 1 R₁ R₂ π ≤
      alignedRelationGap R₁ R₂ + crossRelationDiam R₁ R₂ * G₁.commonVertexL1Dist G₂ := by
    rw [structuralCost_def]
    have hpt : ∀ i k j l : V,
        |R₁ i k - R₂ j l| ^ (1 : ℝ) * π i j * π k l ≤
          (if i = j ∧ k = l then alignedRelationGap R₁ R₂ * (π i j * π k l) else 0) +
            (if i = j then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l)) +
            (if k = l then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l)) := fun i k j l ↦ by
      rw [Real.rpow_one, mul_assoc]
      have hw : 0 ≤ π i j * π k l := mul_nonneg (π.nonneg i j) (π.nonneg k l)
      by_cases hij : i = j <;> by_cases hkl : k = l
      · subst hij; subst hkl; simp only [and_self, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_right (hgap_R i k) hw
      · subst hij; simp only [hkl, and_false, ↓reduceIte, zero_add]
        exact mul_le_mul_of_nonneg_right (hdiam_R i k i l) hw
      · subst hkl; simp only [hij, false_and, ↓reduceIte, zero_add, add_zero]
        exact mul_le_mul_of_nonneg_right (hdiam_R i k j k) hw
      · simp only [hij, hkl, false_and, ↓reduceIte, zero_add]
        linarith [mul_le_mul_of_nonneg_right (hdiam_R i k j l) hw, mul_nonneg hdiam_R_nn hw]
    have hterm1 : (∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V,
        if i = j ∧ k = l then alignedRelationGap R₁ R₂ * (π i j * π k l) else 0) ≤
        alignedRelationGap R₁ R₂ := by
      have heq : (∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V,
          if i = j ∧ k = l then alignedRelationGap R₁ R₂ * (π i j * π k l) else 0) =
          alignedRelationGap R₁ R₂ * ((∑ i : V, π i i) * (∑ k : V, π k k)) := by
        have hinner : ∀ i k : V, (∑ j : V, ∑ l : V,
            if i = j ∧ k = l then alignedRelationGap R₁ R₂ * (π i j * π k l) else 0) =
            alignedRelationGap R₁ R₂ * (π i i * π k k) := fun i k ↦ by
          simp_rw [ite_and]; simp
        simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [heq]
      have hprod_le : (∑ i : V, π i i) * (∑ k : V, π k k) ≤ 1 := by
        calc (∑ i : V, π i i) * (∑ k : V, π k k)
            ≤ 1 * 1 := mul_le_mul hdiag_sum hdiag_sum
              (Finset.sum_nonneg fun k _ ↦ π.nonneg k k) zero_le_one
          _ = 1 := mul_one 1
      linarith [mul_le_mul_of_nonneg_left hprod_le hgap_R_nn]
    have hterm2 : (∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V,
        if i = j then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l)) =
        (crossRelationDiam R₁ R₂ / 2) * G₁.commonVertexL1Dist G₂ := by
      have hinner : ∀ i k : V, (∑ j : V, ∑ l : V,
          if i = j then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l)) =
          G₁.vertexDist {k} * (crossRelationDiam R₁ R₂ * ∑ j ∈ Finset.univ.erase i, π i j) :=
        fun i k ↦ by
          have hj : ∀ j : V, (∑ l : V,
              if i = j then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l)) =
              if i = j then 0 else (crossRelationDiam R₁ R₂ * π i j) * G₁.vertexDist {k} :=
            fun j ↦ by
              split_ifs
              · simp
              · simp_rw [← mul_assoc, ← Finset.mul_sum, π.row_sum k]
          simp_rw [hj, sum_ite_ne_eq_erase, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      simp_rw [hinner, ← Finset.sum_mul, G₁.vertexDist.sum_singleton_univ, one_mul,
        ← Finset.mul_sum, hoff]
      ring
    have hterm3 : (∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V,
        if k = l then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l)) =
        (crossRelationDiam R₁ R₂ / 2) * G₁.commonVertexL1Dist G₂ := by
      have hinner : ∀ i k : V, (∑ j : V, ∑ l : V,
          if k = l then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l)) =
          G₁.vertexDist {i} * (crossRelationDiam R₁ R₂ * ∑ l ∈ Finset.univ.erase k, π k l) :=
        fun i k ↦ by
          have hj : ∀ j : V, (∑ l : V,
              if k = l then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l)) =
              π i j * (crossRelationDiam R₁ R₂ * ∑ l ∈ Finset.univ.erase k, π k l) := fun j ↦ by
            rw [sum_ite_ne_eq_erase]
            simp_rw [← mul_assoc, mul_comm (crossRelationDiam R₁ R₂) (π i j), mul_assoc,
              ← Finset.mul_sum]
          simp_rw [hj, ← Finset.sum_mul, π.row_sum i]
      simp_rw [hinner, ← Finset.mul_sum]
      rw [← Finset.sum_mul, G₁.vertexDist.sum_singleton_univ, one_mul, hoff]
      ring
    calc ∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V, |R₁ i k - R₂ j l| ^ (1 : ℝ) * π i j * π k l
        ≤ ∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V,
            ((if i = j ∧ k = l then alignedRelationGap R₁ R₂ * (π i j * π k l) else 0) +
              (if i = j then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l)) +
              (if k = l then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l))) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hpt i k j l
      _ = (∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V,
            if i = j ∧ k = l then alignedRelationGap R₁ R₂ * (π i j * π k l) else 0) +
          (∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V,
            if i = j then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l)) +
          (∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V,
            if k = l then 0 else crossRelationDiam R₁ R₂ * (π i j * π k l)) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ alignedRelationGap R₁ R₂ + crossRelationDiam R₁ R₂ * G₁.commonVertexL1Dist G₂ := by
          rw [hterm2, hterm3]; linarith
  have hpow_le : fgwDiscrepancyPow 1 η (fun u v : Φ ↦ dist u v ^ (1 : ℝ)) φ₁ φ₂ R₁ R₂ G₁ G₂ ≤
      (1 - η) * (alignedFeatureGap φ₁ φ₂ +
          (crossFeatureDiam φ₁ φ₂ / 2) * G₁.commonVertexL1Dist G₂) +
        η * (alignedRelationGap R₁ R₂ +
          crossRelationDiam R₁ R₂ * G₁.commonVertexL1Dist G₂) := by
    refine (fgwDiscrepancyPow_le 1 η _ φ₁ φ₂ R₁ R₂ π).trans ?_
    rw [fgwCost_def]
    exact add_le_add (mul_le_mul_of_nonneg_left hfeat (sub_nonneg.mpr hη.2))
      (mul_le_mul_of_nonneg_left hstruct hη.1)
  rw [fgwDiscrepancy_def, one_div_one, Real.rpow_one]
  exact hpow_le

end CommonCoverFGWBound

/-! ### 3. Pushforward Sample Integration and Sampled Ball Mapper Graphs -/

section SampledGraphConstructor

/-- Change-of-variables formula $\sum_{u \in X} f(u) (x_* \mu)(\{u\}) = \sum_{\ell \in L} f(x_\ell)
\mu(\{\ell\})$. -/
theorem FinProbMeasure.sum_map_singleton {L X : Type*} [Fintype L] [Fintype X]
    (x : L → X) (μ : FinProbMeasure L) (f : X → ℝ) :
    ∑ u : X, f u * (μ.map x) {u} = ∑ l : L, f (x l) * μ {l} := by
  classical
  have hsing : ∀ u : X, (μ.map x) {u} = ∑ l ∈ Finset.univ.filter (fun l ↦ x l = u), μ {l} :=
    fun u ↦ by
      rw [FinProbMeasure.map_apply]
      simp only [Finset.mem_singleton]
      exact μ.eq_sum_singleton _
  simp_rw [hsing, Finset.mul_sum]
  have hcongr : (∑ u : X, ∑ l ∈ Finset.univ with x l = u, f u * μ {l}) =
      ∑ u : X, ∑ l ∈ Finset.univ with x l = u, f (x l) * μ {l} :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun l hl ↦ by
      rw [(Finset.mem_filter.mp hl).2]
  rw [hcongr, Finset.sum_fiberwise_of_maps_to (fun l _ ↦ Finset.mem_univ (x l))]

namespace ProbBallMapperGraph

variable {L X V : Type*} [PseudoMetricSpace X] [Fintype X] [Fintype V] [Fintype L]

/-- Probabilistic Ball Mapper graph built on $X$ from an indexed finite sample $x : L \to X$ with
sample distribution $\mu$. -/
noncomputable def ofSample (ε : ℝ) (hε : 0 < ε) (c : V → X) (hc : IsLandmarkFamily ε c)
    (κ : X → FinProbMeasure V) (hsub : IsSubordinate c ε κ)
    (μ : FinProbMeasure L) (x : L → X) : ProbBallMapperGraph X V :=
  ⟨ε, hε, c, hc, μ.map x, κ, hsub⟩

/-- Unfolding formula for `ProbBallMapperGraph.ofSample`. -/
lemma ofSample_def (ε : ℝ) (hε : 0 < ε) (c : V → X) (hc : IsLandmarkFamily ε c)
    (κ : X → FinProbMeasure V) (hsub : IsSubordinate c ε κ)
    (μ : FinProbMeasure L) (x : L → X) :
    ofSample ε hε c hc κ hsub μ x = ⟨ε, hε, c, hc, μ.map x, κ, hsub⟩ := by
  unfold ofSample; rfl

/-- The landmark map of `ofSample` is `c`. -/
@[simp]
lemma ofSample_landmark (ε : ℝ) (hε : 0 < ε) (c : V → X) (hc : IsLandmarkFamily ε c)
    (κ : X → FinProbMeasure V) (hsub : IsSubordinate c ε κ)
    (μ : FinProbMeasure L) (x : L → X) :
    (ofSample ε hε c hc κ hsub μ x).landmark = c := by
  rw [ofSample_def]

/-- The vertex weight vector of `ofSample` coincides with `sampledVertexWeight μ κ x`. -/
@[simp]
theorem ofSample_vertexWeight (ε : ℝ) (hε : 0 < ε) (c : V → X) (hc : IsLandmarkFamily ε c)
    (κ : X → FinProbMeasure V) (hsub : IsSubordinate c ε κ)
    (μ : FinProbMeasure L) (x : L → X) :
    (ofSample ε hε c hc κ hsub μ x).vertexWeight = sampledVertexWeight μ κ x := by
  ext i
  rw [vertexWeight_eq_sum, sampledVertexWeight_apply, ofSample_def]
  exact μ.sum_map_singleton x fun u ↦ κ u {i}

/-- The soft overlap matrix of `ofSample` coincides with `sampledSoftOverlap μ κ x`. -/
@[simp]
theorem ofSample_softOverlap (ε : ℝ) (hε : 0 < ε) (c : V → X) (hc : IsLandmarkFamily ε c)
    (κ : X → FinProbMeasure V) (hsub : IsSubordinate c ε κ)
    (μ : FinProbMeasure L) (x : L → X) :
    (ofSample ε hε c hc κ hsub μ x).softOverlap = sampledSoftOverlap μ κ x := by
  ext i k
  rw [softOverlap_apply, sampledSoftOverlap_apply, ofSample_def]
  exact μ.sum_map_singleton x fun u ↦ κ u {i} * κ u {k}

end ProbBallMapperGraph

end SampledGraphConstructor

/-! ### 4. Fixed-Cover and Recomputed-Cover FGW Perturbation Stability -/

section FusedStabilityBounds

/-- Fixed-cover quantitative $\mathrm{FGW}_{1, \eta}$ perturbation stability: for two
probabilistic Ball Mapper graphs fitted on the same fixed landmark cover $(c, \varepsilon)$ from
$\delta$-perturbed datasets $x, x' : L \to X$ under a regionwise $L_\kappa$-Lipschitz subordinate
kernel $\kappa$, comparing ambient landmarks and soft-overlap matrices yields
$\mathrm{FGW}_{1, \eta}(\mathsf{G}_X, \mathsf{G}_{X'}) \le C_1 \delta + C_2 b_\delta$. -/
theorem fixedCover_fgwDiscrepancy_stability {L X V : Type*}
    [PseudoMetricSpace X] [Fintype X] [Fintype V] [Fintype L]
    {ε δ Lκ η : ℝ} (hε : 0 < ε) (hLκ : 0 ≤ Lκ) (hη : η ∈ Set.Icc 0 1)
    (c : V → X) (hc : IsLandmarkFamily ε c)
    {κ : X → FinProbMeasure V} (hsub : IsSubordinate c ε κ)
    (hLip : IsRegionwiseLipschitz c ε Lκ κ)
    (μ : FinProbMeasure L) {x x' : L → X} (hpert : IsDeltaPerturbation δ x x') :
    let G₁ := ProbBallMapperGraph.ofSample ε hε c hc κ hsub μ x
    let G₂ := ProbBallMapperGraph.ofSample ε hε c hc κ hsub μ x'
    have : Nonempty V := G₁.nonemptyVertex
    fgwDiscrepancy 1 η G₁.landmark G₂.landmark
      (fun i k ↦ G₁.softOverlap i k) (fun i k ↦ G₂.softOverlap i k) G₁ G₂ ≤
      ((1 - η) * (crossFeatureDiam c c / 2) * Lκ + 3 * η * Lκ) * δ +
        ((1 - η) * crossFeatureDiam c c + 6 * η) * boundaryMass c ε δ μ x := by
  intro G₁ G₂
  have : Nonempty V := G₁.nonemptyVertex
  let R₁ : V → V → ℝ := fun i k ↦ G₁.softOverlap i k
  let R₂ : V → V → ℝ := fun i k ↦ G₂.softOverlap i k
  have hc₁ : G₁.landmark = c := ProbBallMapperGraph.ofSample_landmark ε hε c hc κ hsub μ x
  have hc₂ : G₂.landmark = c := ProbBallMapperGraph.ofSample_landmark ε hε c hc κ hsub μ x'
  have hQ₁ : G₁.softOverlap = sampledSoftOverlap μ κ x :=
    ProbBallMapperGraph.ofSample_softOverlap ε hε c hc κ hsub μ x
  have hQ₂ : G₂.softOverlap = sampledSoftOverlap μ κ x' :=
    ProbBallMapperGraph.ofSample_softOverlap ε hε c hc κ hsub μ x'
  have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη.2
  have hdiam_nn : 0 ≤ crossFeatureDiam c c := crossFeatureDiam_nonneg c c
  have hgap_φ : alignedFeatureGap G₁.landmark G₂.landmark = 0 := by
    rw [hc₁, hc₂]
    have hle : alignedFeatureGap c c ≤ 0 := by
      rw [alignedFeatureGap_def, Finset.sup'_le_iff]
      intro i _; simp
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hge : 0 ≤ alignedFeatureGap c c := by
      rw [alignedFeatureGap_def]
      exact dist_nonneg.trans
        (Finset.le_sup' (f := fun i : V ↦ dist (c i) (c i)) (Finset.mem_univ i₀))
    exact le_antisymm hle hge
  have hgap_R : alignedRelationGap R₁ R₂ ≤
      matrixFrobeniusDist (sampledSoftOverlap μ κ x) (sampledSoftOverlap μ κ x') := by
    rw [alignedRelationGap_def, Finset.sup'_le_iff]
    rintro ⟨i, k⟩ _
    dsimp only [R₁, R₂]
    rw [hQ₁, hQ₂, matrixFrobeniusDist_apply, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hrow : (sampledSoftOverlap μ κ x i k - sampledSoftOverlap μ κ x' i k) ^ 2 ≤
        ∑ k' : V, (sampledSoftOverlap μ κ x i k' - sampledSoftOverlap μ κ x' i k') ^ 2 :=
      Finset.single_le_sum
        (f := fun k' ↦ (sampledSoftOverlap μ κ x i k' - sampledSoftOverlap μ κ x' i k') ^ 2)
        (fun k' _ ↦ sq_nonneg _) (Finset.mem_univ k)
    exact hrow.trans (Finset.single_le_sum
      (f := fun i' ↦ ∑ k' : V,
        (sampledSoftOverlap μ κ x i' k' - sampledSoftOverlap μ κ x' i' k') ^ 2)
      (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hdiam_R : crossRelationDiam R₁ R₂ ≤ 1 := by
    rw [crossRelationDiam_def, Finset.sup'_le_iff]
    rintro ⟨⟨i, k⟩, ⟨j, l⟩⟩ _
    exact abs_le.mpr ⟨by linarith [G₁.softOverlap_nonneg i k, G₂.softOverlap_le_one j l],
      by linarith [G₁.softOverlap_le_one i k, G₂.softOverlap_nonneg j l]⟩
  have hl1 : G₁.commonVertexL1Dist G₂ ≤ Lκ * δ + 2 * boundaryMass c ε δ μ x := by
    rw [G₁.commonVertexL1Dist_eq_vecL1Dist G₂,
      ProbBallMapperGraph.ofSample_vertexWeight ε hε c hc κ hsub μ x,
      ProbBallMapperGraph.ofSample_vertexWeight ε hε c hc κ hsub μ x']
    exact sampledVertexWeight_l1_stability μ hLip hLκ hpert
  have hl1_nn : 0 ≤ G₁.commonVertexL1Dist G₂ := G₁.commonVertexL1Dist_nonneg G₂
  have hfrob : matrixFrobeniusDist (sampledSoftOverlap μ κ x) (sampledSoftOverlap μ κ x') ≤
      2 * Lκ * δ + 4 * boundaryMass c ε δ μ x :=
    sampledSoftOverlap_frobenius_stability μ hLip hLκ hpert
  have hbase := fgwDiscrepancy_one_le_of_commonCover hη G₁.landmark G₂.landmark R₁ R₂ G₁ G₂
  have hfeat_term : alignedFeatureGap G₁.landmark G₂.landmark +
      (crossFeatureDiam G₁.landmark G₂.landmark / 2) * G₁.commonVertexL1Dist G₂ ≤
      (crossFeatureDiam c c / 2) * (Lκ * δ + 2 * boundaryMass c ε δ μ x) := by
    rw [hgap_φ, hc₁, hc₂, zero_add]
    exact mul_le_mul_of_nonneg_left hl1 (by linarith)
  have hrel_term : alignedRelationGap R₁ R₂ +
      crossRelationDiam R₁ R₂ * G₁.commonVertexL1Dist G₂ ≤
      (2 * Lκ * δ + 4 * boundaryMass c ε δ μ x) + (Lκ * δ + 2 * boundaryMass c ε δ μ x) := by
    have hmul : crossRelationDiam R₁ R₂ * G₁.commonVertexL1Dist G₂ ≤
        1 * (Lκ * δ + 2 * boundaryMass c ε δ μ x) :=
      (mul_le_mul_of_nonneg_right hdiam_R hl1_nn).trans (by linarith)
    linarith [hgap_R.trans hfrob]
  calc fgwDiscrepancy 1 η G₁.landmark G₂.landmark R₁ R₂ G₁ G₂
      ≤ (1 - η) * ((crossFeatureDiam c c / 2) * (Lκ * δ + 2 * boundaryMass c ε δ μ x)) +
          η * ((2 * Lκ * δ + 4 * boundaryMass c ε δ μ x) +
            (Lκ * δ + 2 * boundaryMass c ε δ μ x)) :=
        hbase.trans (add_le_add (mul_le_mul_of_nonneg_left hfeat_term h1m)
          (mul_le_mul_of_nonneg_left hrel_term hη.1))
    _ = ((1 - η) * (crossFeatureDiam c c / 2) * Lκ + 3 * η * Lκ) * δ +
          ((1 - η) * crossFeatureDiam c c + 6 * η) * boundaryMass c ε δ μ x := by ring

/-- Support invariance across a simultaneous point perturbation $d(p, p') \le \delta$ and landmark
perturbation $\max_i d(c_1(i), c_2(i)) \le r$: if $p \notin B_{\delta + r}(c_1, \varepsilon)$, then
`activeIndexSet c₁ ε p = activeIndexSet c₂ ε p'`. -/
theorem activeIndexSet_eq_of_notMem_shifted_boundaryBand {V M : Type*}
    [PseudoMetricSpace M] [Fintype V] [Nonempty V]
    {c₁ c₂ : V → M} {ε δ r : ℝ} {p p' : M}
    (hp : p ∉ boundaryBand c₁ ε (δ + r))
    (hpp' : dist p p' ≤ δ) (hc : ∀ i : V, dist (c₁ i) (c₂ i) ≤ r) :
    activeIndexSet c₁ ε p = activeIndexSet c₂ ε p' := by
  ext i
  rw [mem_activeIndexSet_iff_dist, mem_activeIndexSet_iff_dist]
  have hgt : δ + r < |dist p (c₁ i) - ε| := by
    rw [mem_boundaryBand_iff] at hp; push Not at hp; exact hp i
  have hshift : |dist (c₁ i) p - dist (c₂ i) p'| ≤ δ + r := by
    have h1 : dist (c₁ i) p ≤ dist (c₁ i) (c₂ i) + (dist (c₂ i) p' + dist p' p) :=
      (dist_triangle (c₁ i) (c₂ i) p).trans
        (add_le_add le_rfl (dist_triangle (c₂ i) p' p))
    have h2 : dist (c₂ i) p' ≤ dist (c₂ i) (c₁ i) + (dist (c₁ i) p + dist p p') :=
      (dist_triangle (c₂ i) (c₁ i) p').trans
        (add_le_add le_rfl (dist_triangle (c₁ i) p p'))
    rw [dist_comm p' p] at h1
    rw [dist_comm (c₂ i) (c₁ i)] at h2
    exact abs_le.mpr ⟨by linarith [hc i], by linarith [hc i]⟩
  rw [dist_comm p (c₁ i)] at hgt
  rcases lt_or_ge (dist (c₁ i) p) ε with hlt | hge
  · have hgap : δ + r < ε - dist (c₁ i) p := by rwa [abs_of_neg (by linarith), neg_sub] at hgt
    exact ⟨fun _ ↦ by linarith [(abs_le.mp hshift).1], fun _ ↦ hlt⟩
  · have hgap : δ + r < dist (c₁ i) p - ε := by rwa [abs_of_nonneg (by linarith)] at hgt
    exact ⟨fun h ↦ False.elim (by linarith),
      fun h ↦ False.elim (by linarith [(abs_le.mp hshift).2])⟩

/-- Vertex distribution $\ell^1$ stability across recomputed localized radial-basis covers whose
landmarks shift pointwise by at most $r$:
$\|\nu_1 - \nu_2\|_1 \le L_\kappa \delta + 2 b_{\delta + r} + L_\kappa r$. -/
theorem recomputedRadial_vertexL1_stability {L V M : Type*}
    [PseudoMetricSpace M] [Fintype L] [Fintype V] [Nonempty V]
    {c₁ c₂ : V → M} {ε δ r Lρ m : ℝ}
    (hcov₁ : IsCover (coverBall c₁ ε)) (hcov₂ : IsCover (coverBall c₂ ε))
    {ρ : ℝ → ℝ} (hρ0 : ∀ s, 0 ≤ s → 0 ≤ ρ s) (hρ1 : ∀ s, 0 ≤ s → s < ε → 0 < ρ s)
    (hLρ : 0 ≤ Lρ) (hm : 0 < m)
    (hLip : ∀ r₁ r₂, 0 ≤ r₁ → r₁ < ε → 0 ≤ r₂ → r₂ < ε → |ρ r₁ - ρ r₂| ≤ Lρ * |r₁ - r₂|)
    (hlow : ∀ s, 0 ≤ s → s < ε → m ≤ ρ s)
    (μ : FinProbMeasure L) {x x' : L → M} (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (hpert : IsDeltaPerturbation δ x x') (hc : ∀ i : V, dist (c₁ i) (c₂ i) ≤ r) :
    let κ₁ := radialKernel c₁ ε hcov₁ ρ hρ0 hρ1
    let κ₂ := radialKernel c₂ ε hcov₂ ρ hρ0 hρ1
    let Lκ := 2 * (Fintype.card V : ℝ) * Lρ / m
    vecL1Dist (sampledVertexWeight μ κ₁ x) (sampledVertexWeight μ κ₂ x') ≤
      Lκ * δ + 2 * boundaryMass c₁ ε (δ + r) μ x + Lκ * r := by
  classical
  intro κ₁ κ₂ Lκ
  have hLκ : 0 ≤ Lκ := by positivity
  set B := sampleBoundaryBand c₁ ε (δ + r) x
  have hpt_out : ∀ l : L, l ∉ B →
      vecL1Dist (membershipVec κ₁ (x l)) (membershipVec κ₂ (x' l)) ≤ Lκ * (δ + r) := by
    intro l hl
    have hnotB : x l ∉ boundaryBand c₁ ε (δ + r) :=
      mem_sampleBoundaryBand_iff_mem_boundaryBand.not.mp hl
    have hI : activeIndexSet c₁ ε (x l) = activeIndexSet c₂ ε (x' l) :=
      activeIndexSet_eq_of_notMem_shifted_boundaryBand hnotB
        (isDeltaPerturbation_iff.mp hpert l) hc
    have hsum_I : vecL1Dist (membershipVec κ₁ (x l)) (membershipVec κ₂ (x' l)) =
        ∑ i ∈ activeIndexSet c₁ ε (x l),
          |ρ (dist (x l) (c₁ i)) / (∑ j ∈ activeIndexSet c₁ ε (x l), ρ (dist (x l) (c₁ j))) -
            ρ (dist (x' l) (c₂ i)) /
              (∑ j ∈ activeIndexSet c₁ ε (x l), ρ (dist (x' l) (c₂ j)))| := by
      rw [vecL1Dist_apply, ← Finset.sum_subset (Finset.subset_univ (activeIndexSet c₁ ε (x l)))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [membershipVec_apply, membershipVec_apply,
          radialKernel_singleton, radialKernel_singleton]
        simp only [hi, ↓reduceIte, ← hI]
      · intro i _ hi
        have hi' : i ∉ activeIndexSet c₂ ε (x' l) := hI ▸ hi
        rw [membershipVec_apply, membershipVec_apply,
          radialKernel_singleton, radialKernel_singleton]
        simp only [hi, hi', ↓reduceIte, sub_self, abs_zero]
    obtain ⟨j₀, hj₀⟩ := activeIndexSet_nonempty_of_isCover hcov₁ (x l)
    have hj₀_lt : dist (x l) (c₁ j₀) < ε := by
      rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp hj₀
    have hZ₁ : m ≤ ∑ j ∈ activeIndexSet c₁ ε (x l), ρ (dist (x l) (c₁ j)) :=
      (hlow _ dist_nonneg hj₀_lt).trans
        (Finset.single_le_sum (fun _ _ ↦ hρ0 _ dist_nonneg) hj₀)
    have hj₀'_lt : dist (x' l) (c₂ j₀) < ε := by
      rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp (hI ▸ hj₀)
    have hZ₂ : 0 < ∑ j ∈ activeIndexSet c₁ ε (x l), ρ (dist (x' l) (c₂ j)) :=
      (hm.trans_le (hlow _ dist_nonneg hj₀'_lt)).trans_le
        (Finset.single_le_sum (fun _ _ ↦ hρ0 _ dist_nonneg) hj₀)
    rw [hsum_I]
    calc ∑ i ∈ activeIndexSet c₁ ε (x l),
          |ρ (dist (x l) (c₁ i)) / (∑ j ∈ activeIndexSet c₁ ε (x l), ρ (dist (x l) (c₁ j))) -
            ρ (dist (x' l) (c₂ i)) / (∑ j ∈ activeIndexSet c₁ ε (x l), ρ (dist (x' l) (c₂ j)))|
        ≤ (2 / m) * ∑ i ∈ activeIndexSet c₁ ε (x l),
            |ρ (dist (x l) (c₁ i)) - ρ (dist (x' l) (c₂ i))| :=
          sum_abs_normalized_sub_le _ hm (fun _ _ ↦ hρ0 _ dist_nonneg) hZ₁ hZ₂
      _ ≤ (2 / m) * ∑ _i ∈ activeIndexSet c₁ ε (x l), (Lρ * (δ + r)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
          have hi₁ : dist (x l) (c₁ i) < ε := by
            rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp hi
          have hi₂ : dist (x' l) (c₂ i) < ε := by
            rw [dist_comm]; exact mem_activeIndexSet_iff_dist.mp (hI ▸ hi)
          have hdist_diff : |dist (x l) (c₁ i) - dist (x' l) (c₂ i)| ≤ δ + r := by
            have h1 : dist (x l) (c₁ i) ≤
                dist (x l) (x' l) + (dist (x' l) (c₂ i) + dist (c₂ i) (c₁ i)) :=
              (dist_triangle (x l) (x' l) (c₁ i)).trans
                (add_le_add le_rfl (dist_triangle (x' l) (c₂ i) (c₁ i)))
            have h2 : dist (x' l) (c₂ i) ≤
                dist (x' l) (x l) + (dist (x l) (c₁ i) + dist (c₁ i) (c₂ i)) :=
              (dist_triangle (x' l) (x l) (c₂ i)).trans
                (add_le_add le_rfl (dist_triangle (x l) (c₁ i) (c₂ i)))
            rw [dist_comm (c₂ i) (c₁ i)] at h1
            rw [dist_comm (x' l) (x l)] at h2
            exact abs_le.mpr ⟨by linarith [isDeltaPerturbation_iff.mp hpert l, hc i],
              by linarith [isDeltaPerturbation_iff.mp hpert l, hc i]⟩
          exact (hLip _ _ dist_nonneg hi₁ dist_nonneg hi₂).trans
            (mul_le_mul_of_nonneg_left hdist_diff hLρ)
      _ = (2 * ((activeIndexSet c₁ ε (x l)).card : ℝ) * Lρ / m) * (δ + r) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Lκ * (δ + r) := by
          have hcard : ((activeIndexSet c₁ ε (x l)).card : ℝ) ≤ Fintype.card V :=
            Nat.cast_le.mpr (Finset.card_le_univ _)
          have hmul : 2 * ((activeIndexSet c₁ ε (x l)).card : ℝ) * Lρ ≤
              2 * (Fintype.card V : ℝ) * Lρ :=
            mul_le_mul_of_nonneg_right (by linarith) hLρ
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul hm.le)
            (add_nonneg hδ hr)
  have hsum_le : vecL1Dist (sampledVertexWeight μ κ₁ x) (sampledVertexWeight μ κ₂ x') ≤
      ∑ l : L, vecL1Dist (membershipVec κ₁ (x l)) (membershipVec κ₂ (x' l)) * μ {l} := by
    rw [vecL1Dist_apply]
    calc ∑ i : V, |sampledVertexWeight μ κ₁ x i - sampledVertexWeight μ κ₂ x' i|
        = ∑ i : V, |∑ l : L, (membershipVec κ₁ (x l) i - membershipVec κ₂ (x' l) i) * μ {l}| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sampledVertexWeight_eq_sum_membershipVec, sampledVertexWeight_eq_sum_membershipVec,
            ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : V, ∑ l : L, |membershipVec κ₁ (x l) i - membershipVec κ₂ (x' l) i| * μ {l} :=
          Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun l _ ↦ by rw [abs_mul, abs_of_nonneg (μ.nonneg {l})])
      _ = ∑ l : L, vecL1Dist (membershipVec κ₁ (x l)) (membershipVec κ₂ (x' l)) * μ {l} := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_mul, vecL1Dist_apply]
  have hsumB : ∑ l ∈ B, μ {l} = boundaryMass c₁ ε (δ + r) μ x := by
    rw [boundaryMass_def, μ.eq_sum_singleton]
  have hsumBc_le : ∑ l ∈ Bᶜ, μ {l} ≤ 1 := by
    calc ∑ l ∈ Bᶜ, μ {l}
        ≤ ∑ l : L, μ {l} := Finset.sum_le_univ_sum_of_nonneg fun l ↦ μ.nonneg {l}
      _ = 1 := μ.sum_singleton_univ
  calc vecL1Dist (sampledVertexWeight μ κ₁ x) (sampledVertexWeight μ κ₂ x')
      ≤ (∑ l ∈ B, vecL1Dist (membershipVec κ₁ (x l)) (membershipVec κ₂ (x' l)) * μ {l}) +
          (∑ l ∈ Bᶜ, vecL1Dist (membershipVec κ₁ (x l)) (membershipVec κ₂ (x' l)) * μ {l}) := by
        rw [Finset.sum_add_sum_compl]; exact hsum_le
    _ ≤ (∑ l ∈ B, 2 * μ {l}) + (∑ l ∈ Bᶜ, (Lκ * (δ + r)) * μ {l}) :=
        add_le_add
          (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
            (vecL1Dist_membershipVec_le_two κ₁ κ₂ (x l) (x' l)) (μ.nonneg {l}))
          (Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_right
            (hpt_out l (Finset.mem_compl.mp hl)) (μ.nonneg {l}))
    _ = 2 * boundaryMass c₁ ε (δ + r) μ x + (Lκ * (δ + r)) * ∑ l ∈ Bᶜ, μ {l} := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hsumB]
    _ ≤ 2 * boundaryMass c₁ ε (δ + r) μ x + (Lκ * (δ + r)) * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsumBc_le (by positivity))
    _ = Lκ * δ + 2 * boundaryMass c₁ ε (δ + r) μ x + Lκ * r := by ring

/-- Quantitative recomputed-cover $\mathrm{FGW}_{1, \eta}$ stability under Lipschitz
regularity of the radial profile $\rho$, vertex feature map $\psi : X \to \Phi$, and pairwise
landmark relation $\omega : X \times X \to \mathbb{R}$ (`main.tex` Section 3.3, lines 806–810):
$\mathrm{FGW}_{1, \eta}(\mathsf{G}_1, \mathsf{G}_2) \le C_1 \delta + C_2 b_{\delta + r} +
C_3 r$, alongside $d_{\mathrm{Haus}}(N_1, N_2) \le r$. -/
theorem recomputedRadial_fgwDiscrepancy_stability {L X V Φ : Type*}
    [PseudoMetricSpace X] [Fintype X] [Fintype V] [Fintype L] [PseudoMetricSpace Φ]
    {ε δ r Lρ m η : ℝ} {Kφ KR : ℝ≥0}
    (hε : 0 < ε) (hLρ : 0 ≤ Lρ) (hm : 0 < m) (hη : η ∈ Set.Icc 0 1)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (c₁ c₂ : V → X) (hc₁ : IsLandmarkFamily ε c₁) (hc₂ : IsLandmarkFamily ε c₂)
    {ρ : ℝ → ℝ} (hρ0 : ∀ s, 0 ≤ s → 0 ≤ ρ s) (hρ1 : ∀ s, 0 ≤ s → s < ε → 0 < ρ s)
    (hLip : ∀ r₁ r₂, 0 ≤ r₁ → r₁ < ε → 0 ≤ r₂ → r₂ < ε → |ρ r₁ - ρ r₂| ≤ Lρ * |r₁ - r₂|)
    (hlow : ∀ s, 0 ≤ s → s < ε → m ≤ ρ s)
    {ψ : X → Φ} (hψ : LipschitzWith Kφ ψ)
    {ω : X × X → ℝ} (hω : LipschitzWith KR ω)
    (μ : FinProbMeasure L) {x x' : L → X}
    (hpert : IsDeltaPerturbation δ x x') (hc : ∀ i : V, dist (c₁ i) (c₂ i) ≤ r) :
    let κ₁ := radialKernel c₁ ε hc₁.isCover ρ hρ0 hρ1
    let κ₂ := radialKernel c₂ ε hc₂.isCover ρ hρ0 hρ1
    let G₁ := ProbBallMapperGraph.ofSample ε hε c₁ hc₁ κ₁
      (isSubordinate_radialKernel c₁ ε hc₁.isCover ρ hρ0 hρ1) μ x
    let G₂ := ProbBallMapperGraph.ofSample ε hε c₂ hc₂ κ₂
      (isSubordinate_radialKernel c₂ ε hc₂.isCover ρ hρ0 hρ1) μ x'
    let φ₁ := ψ ∘ c₁
    let φ₂ := ψ ∘ c₂
    let R₁ : V → V → ℝ := fun i k ↦ ω (c₁ i, c₁ k)
    let R₂ : V → V → ℝ := fun i k ↦ ω (c₂ i, c₂ k)
    let Lκ := 2 * (Fintype.card V : ℝ) * Lρ / m
    have : Nonempty V := G₁.nonemptyVertex
    let Mdist := (1 - η) * (crossFeatureDiam φ₁ φ₂ / 2) + η * crossRelationDiam R₁ R₂
    landmarkHausdorffShift G₁ id G₂ id ≤ r ∧
      fgwDiscrepancy 1 η φ₁ φ₂ R₁ R₂ G₁ G₂ ≤
        (Mdist * Lκ) * δ + (2 * Mdist) * boundaryMass c₁ ε (δ + r) μ x +
          ((1 - η) * Kφ + η * KR + Mdist * Lκ) * r := by
  intro κ₁ κ₂ G₁ G₂ φ₁ φ₂ R₁ R₂ Lκ hV Mdist
  have : Nonempty V := hV
  have hsub₁ := isSubordinate_radialKernel c₁ ε hc₁.isCover ρ hρ0 hρ1
  have hsub₂ := isSubordinate_radialKernel c₂ ε hc₂.isCover ρ hρ0 hρ1
  have hcG₁ : G₁.landmark = c₁ := ProbBallMapperGraph.ofSample_landmark ε hε c₁ hc₁ κ₁ hsub₁ μ x
  have hcG₂ : G₂.landmark = c₂ := ProbBallMapperGraph.ofSample_landmark ε hε c₂ hc₂ κ₂ hsub₂ μ x'
  refine ⟨landmarkHausdorffShift_le_of_pointwise G₁ id G₂ id hr fun i ↦ by
    simpa [hcG₁, hcG₂] using hc i, ?_⟩
  have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη.2
  have hMdist_nn : 0 ≤ Mdist := add_nonneg
    (mul_nonneg h1m (div_nonneg (crossFeatureDiam_nonneg φ₁ φ₂) zero_le_two))
    (mul_nonneg hη.1 (crossRelationDiam_nonneg R₁ R₂))
  have hgap_φ : alignedFeatureGap φ₁ φ₂ ≤ Kφ * r := by
    rw [alignedFeatureGap_def, Finset.sup'_le_iff]
    intro i _
    exact (hψ.dist_le_mul (c₁ i) (c₂ i)).trans (mul_le_mul_of_nonneg_left (hc i) Kφ.coe_nonneg)
  have hgap_R : alignedRelationGap R₁ R₂ ≤ KR * r := by
    rw [alignedRelationGap_def, Finset.sup'_le_iff]
    rintro ⟨i, k⟩ _
    have hprod_dist : dist (c₁ i, c₁ k) (c₂ i, c₂ k) ≤ r := max_le (hc i) (hc k)
    rw [← Real.dist_eq]
    exact (hω.dist_le_mul (c₁ i, c₁ k) (c₂ i, c₂ k)).trans
      (mul_le_mul_of_nonneg_left hprod_dist KR.coe_nonneg)
  have hl1 : G₁.commonVertexL1Dist G₂ ≤
      Lκ * δ + 2 * boundaryMass c₁ ε (δ + r) μ x + Lκ * r := by
    rw [G₁.commonVertexL1Dist_eq_vecL1Dist G₂,
      ProbBallMapperGraph.ofSample_vertexWeight ε hε c₁ hc₁ κ₁ hsub₁ μ x,
      ProbBallMapperGraph.ofSample_vertexWeight ε hε c₂ hc₂ κ₂ hsub₂ μ x']
    exact recomputedRadial_vertexL1_stability hc₁.isCover hc₂.isCover hρ0 hρ1 hLρ hm hLip hlow
      μ hδ hr hpert hc
  have hbase := fgwDiscrepancy_one_le_of_commonCover hη φ₁ φ₂ R₁ R₂ G₁ G₂
  have hlin : (1 - η) * (alignedFeatureGap φ₁ φ₂ +
        (crossFeatureDiam φ₁ φ₂ / 2) * G₁.commonVertexL1Dist G₂) +
      η * (alignedRelationGap R₁ R₂ +
        crossRelationDiam R₁ R₂ * G₁.commonVertexL1Dist G₂) =
      (1 - η) * alignedFeatureGap φ₁ φ₂ + η * alignedRelationGap R₁ R₂ +
        Mdist * G₁.commonVertexL1Dist G₂ := by ring
  calc fgwDiscrepancy 1 η φ₁ φ₂ R₁ R₂ G₁ G₂
      ≤ (1 - η) * alignedFeatureGap φ₁ φ₂ + η * alignedRelationGap R₁ R₂ +
          Mdist * G₁.commonVertexL1Dist G₂ := hbase.trans_eq hlin
    _ ≤ (1 - η) * (Kφ * r) + η * (KR * r) +
          Mdist * (Lκ * δ + 2 * boundaryMass c₁ ε (δ + r) μ x + Lκ * r) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgap_φ h1m)
            (mul_le_mul_of_nonneg_left hgap_R hη.1))
          (mul_le_mul_of_nonneg_left hl1 hMdist_nn)
    _ = (Mdist * Lκ) * δ + (2 * Mdist) * boundaryMass c₁ ε (δ + r) μ x +
          ((1 - η) * Kφ + η * KR + Mdist * Lκ) * r := by ring

private noncomputable def FourPointAmbient : Finset ℝ := {0, 1 / 8, 3 / 2, 13 / 8}

private abbrev RecomputedSpace : Type := FourPointAmbient

private noncomputable def recomputedLandmarks₁ : Fin 2 → RecomputedSpace
  | ⟨0, _⟩ => ⟨0, by simp [FourPointAmbient]⟩
  | ⟨1, _⟩ => ⟨3 / 2, by simp [FourPointAmbient]⟩

private noncomputable def recomputedLandmarks₂ : Fin 2 → RecomputedSpace
  | ⟨0, _⟩ => ⟨1 / 8, by simp [FourPointAmbient]⟩
  | ⟨1, _⟩ => ⟨13 / 8, by simp [FourPointAmbient]⟩

private lemma isLandmarkFamily_recomputed₁ : IsLandmarkFamily 1 recomputedLandmarks₁ := by
  refine ⟨fun i j hij ↦ ?_, fun y ↦ ?_, fun n₁ hn₁ n₂ hn₂ hne ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | rfl | (have hv := congrArg Subtype.val hij; norm_num [recomputedLandmarks₁] at hv)
  · rcases y with ⟨r, hr⟩
    simp only [FourPointAmbient, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨recomputedLandmarks₁ 0, ⟨0, rfl⟩, by
        rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₁]⟩
    · exact ⟨recomputedLandmarks₁ 0, ⟨0, rfl⟩, by
        rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₁]⟩
    · exact ⟨recomputedLandmarks₁ 1, ⟨1, rfl⟩, by
        rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₁]⟩
    · exact ⟨recomputedLandmarks₁ 1, ⟨1, rfl⟩, by
        rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₁]⟩
  · rcases hn₁ with ⟨i, rfl⟩; rcases hn₂ with ⟨j, rfl⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₁]
    · rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₁]
    · exact False.elim (hne rfl)

private lemma isLandmarkFamily_recomputed₂ : IsLandmarkFamily 1 recomputedLandmarks₂ := by
  refine ⟨fun i j hij ↦ ?_, fun y ↦ ?_, fun n₁ hn₁ n₂ hn₂ hne ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | rfl | (have hv := congrArg Subtype.val hij; norm_num [recomputedLandmarks₂] at hv)
  · rcases y with ⟨r, hr⟩
    simp only [FourPointAmbient, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨recomputedLandmarks₂ 0, ⟨0, rfl⟩, by
        rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₂]⟩
    · exact ⟨recomputedLandmarks₂ 0, ⟨0, rfl⟩, by
        rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₂]⟩
    · exact ⟨recomputedLandmarks₂ 1, ⟨1, rfl⟩, by
        rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₂]⟩
    · exact ⟨recomputedLandmarks₂ 1, ⟨1, rfl⟩, by
        rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₂]⟩
  · rcases hn₁ with ⟨i, rfl⟩; rcases hn₂ with ⟨j, rfl⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₂]
    · rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₂]
    · exact False.elim (hne rfl)

/-- Non-vacuity witness for `recomputedRadial_fgwDiscrepancy_stability`: two distinct Gaussian
radial-basis Ball Mapper graphs with strictly shifted landmark sets ($d_{\mathrm{Haus}}(N_1, N_2) =
1/8 > 0$), $\delta = 1/8 > 0$, and zero boundary mass $b_{\delta + r} = 0$ jointly satisfy all
hypotheses of `recomputedRadial_fgwDiscrepancy_stability`. -/
theorem exists_recomputedRadial_fgw_stability_witness :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X)
      (c₁ c₂ : Fin 2 → X) (hc₁ : IsLandmarkFamily 1 c₁) (hc₂ : IsLandmarkFamily 1 c₂)
      (x x' : Fin 2 → X),
      c₁ ≠ c₂ ∧ x ≠ x' ∧
      IsDeltaPerturbation (1 / 8) x x' ∧
      (∀ i : Fin 2, dist (c₁ i) (c₂ i) ≤ 1 / 8) ∧
      boundaryMass c₁ 1 (1 / 8 + 1 / 8) (empiricalMeasure (Fin 2)) x = 0 ∧
      let G₁ := ProbBallMapperGraph.ofSample 1 zero_lt_one c₁ hc₁
        (gaussianKernel c₁ 1 hc₁.isCover 1) (isSubordinate_gaussianKernel c₁ 1 hc₁.isCover 1)
        (empiricalMeasure (Fin 2)) x
      let G₂ := ProbBallMapperGraph.ofSample 1 zero_lt_one c₂ hc₂
        (gaussianKernel c₂ 1 hc₂.isCover 1) (isSubordinate_gaussianKernel c₂ 1 hc₂.isCover 1)
        (empiricalMeasure (Fin 2)) x'
      landmarkHausdorffShift G₁ id G₂ id = 1 / 8 := by
  refine ⟨RecomputedSpace, inferInstance, inferInstance,
    recomputedLandmarks₁, recomputedLandmarks₂,
    isLandmarkFamily_recomputed₁, isLandmarkFamily_recomputed₂,
    recomputedLandmarks₁, recomputedLandmarks₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hv := congrArg (fun f ↦ (f 0 : ℝ)) h
    norm_num [recomputedLandmarks₁, recomputedLandmarks₂] at hv
  · intro h
    have hv := congrArg (fun f ↦ (f 0 : ℝ)) h
    norm_num [recomputedLandmarks₁, recomputedLandmarks₂] at hv
  · rw [isDeltaPerturbation_iff]; intro l; fin_cases l <;>
      · rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₁, recomputedLandmarks₂]
  · intro i; fin_cases i <;>
      · rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₁, recomputedLandmarks₂]
  · have hemp : sampleBoundaryBand recomputedLandmarks₁ 1 (1 / 8 + 1 / 8)
        recomputedLandmarks₁ = ∅ := by
      ext l; simp only [mem_sampleBoundaryBand_iff, Finset.notMem_empty, iff_false]
      rintro ⟨i, hi⟩; fin_cases l <;> fin_cases i <;>
        · rw [Subtype.dist_eq, Real.dist_eq] at hi; norm_num [recomputedLandmarks₁] at hi
    rw [boundaryMass_def, hemp, FinProbMeasure.empty]
  · intro G₁ G₂
    have hsub₁ := isSubordinate_gaussianKernel recomputedLandmarks₁ 1
      isLandmarkFamily_recomputed₁.isCover 1
    have hsub₂ := isSubordinate_gaussianKernel recomputedLandmarks₂ 1
      isLandmarkFamily_recomputed₂.isCover 1
    have hcG₁ : G₁.landmark = recomputedLandmarks₁ :=
      ProbBallMapperGraph.ofSample_landmark 1 zero_lt_one recomputedLandmarks₁
        isLandmarkFamily_recomputed₁ _ hsub₁ (empiricalMeasure (Fin 2)) recomputedLandmarks₁
    have hcG₂ : G₂.landmark = recomputedLandmarks₂ :=
      ProbBallMapperGraph.ofSample_landmark 1 zero_lt_one recomputedLandmarks₂
        isLandmarkFamily_recomputed₂ _ hsub₂ (empiricalMeasure (Fin 2)) recomputedLandmarks₂
    refine le_antisymm (landmarkHausdorffShift_le_of_pointwise G₁ id G₂ id (by norm_num) fun i ↦ by
      rw [id_eq, id_eq, hcG₁, hcG₂]
      fin_cases i <;>
        · rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₁, recomputedLandmarks₂])
      ?_
    rw [landmarkHausdorffShift_eq_max_sup_inf]
    have hge : (1 / 8 : ℝ) ≤ Finset.univ.inf' G₂.univ_nonempty fun j : Fin 2 ↦
        dist (G₁.landmark 0) (G₂.landmark j) := by
      rw [Finset.le_inf'_iff]; intro j _; rw [hcG₁, hcG₂]; fin_cases j <;>
        · rw [Subtype.dist_eq, Real.dist_eq]; norm_num [recomputedLandmarks₁, recomputedLandmarks₂]
    exact (hge.trans (Finset.le_sup' (f := fun i : Fin 2 ↦
      Finset.univ.inf' G₂.univ_nonempty fun j : Fin 2 ↦
        dist (G₁.landmark i) (G₂.landmark j)) (Finset.mem_univ 0))).trans (le_max_left _ _)

end FusedStabilityBounds

end Papers.arxiv_2608_11397
