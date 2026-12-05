module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Triloki Nath, Manohar Choudhary, Ram K.
   Pandey, "A Generalized $(k,m)$ Heron Problem:Optimality Conditions and Algorithm",
   arXiv:2601.11555, https://arxiv.org/abs/2601.11555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import PaperLib.Optimization.Conic.DistanceProjection

/-!
# Definitions for the Generalized `(k, m)`-Heron Problem

Core decision-space, objective, feasibility, and `k = 1` reduction definitions for
*A Generalized `(k, m)` Heron Problem: Optimality Conditions and Algorithm* (`arXiv:2601.11555`,
Nath, Choudhary, and Pandey):

1. **Decision space `HeronVec n k m`**: `PiLp 2` Hilbert space over `Fin k ⊕ Fin m` of
   `EuclideanSpace ℝ (Fin n)` vectors, with block accessors `xPart`, `yPart`, constructor
   `mkHeronVec`, `norm_sq_heronVec`, and `inner_heronVec`.
2. **Interaction cost objective `heronObjective`**: pairwise Euclidean distance sum
   `∑ i : Fin k, ∑ j : Fin m, ‖xPart Z i - yPart Z j‖`, together with nonnegativity, global
   convexity, explicit Lipschitz bound `Real.sqrt (k * m * (m + k))`, and continuity.
3. **Feasible product set and solutions**: `heronFactorSet`, `heronFeasibleSet`, closedness,
   convexity, coordinatewise `Optimization.metricProj` and `Optimization.normalCone` splitting,
   and `IsHeronSolution`.
4. **Reduced generalized Heron formulation (`k = 1`)**: `heronReducedObjective`, convexity,
   continuity, and equivalence between `IsHeronSolution` for `k = 1` and minimizing
   `heronReducedObjective`.

## Main declarations

- `Papers.arxiv_2601_11555.HeronVec`, `Papers.arxiv_2601_11555.xPart`,
  `Papers.arxiv_2601_11555.yPart`, `Papers.arxiv_2601_11555.mkHeronVec`,
  `Papers.arxiv_2601_11555.heronVec_eq_iff`, `Papers.arxiv_2601_11555.norm_sq_heronVec`,
  `Papers.arxiv_2601_11555.inner_heronVec`.
- `Papers.arxiv_2601_11555.heronObjective`, `Papers.arxiv_2601_11555.heronObjective_nonneg`,
  `Papers.arxiv_2601_11555.convexOn_heronObjective`,
  `Papers.arxiv_2601_11555.lipschitzWith_heronObjective`,
  `Papers.arxiv_2601_11555.continuous_heronObjective`.
- `Papers.arxiv_2601_11555.heronFactorSet`, `Papers.arxiv_2601_11555.heronFeasibleSet`,
  `Papers.arxiv_2601_11555.metricProj_heronFeasibleSet_xPart`,
  `Papers.arxiv_2601_11555.metricProj_heronFeasibleSet_yPart`,
  `Papers.arxiv_2601_11555.normalCone_heronFeasibleSet_iff`,
  `Papers.arxiv_2601_11555.IsHeronSolution`.
- `Papers.arxiv_2601_11555.heronReducedObjective`,
  `Papers.arxiv_2601_11555.convexOn_heronReducedObjective`,
  `Papers.arxiv_2601_11555.heronReducedObjective_le_heronObjective_one`,
  `Papers.arxiv_2601_11555.heronObjective_one_metricProj_eq`,
  `Papers.arxiv_2601_11555.isMinOn_heronReducedObjective_iff`,
  `Papers.arxiv_2601_11555.isHeronSolution_one_iff`.

## Source correspondence

Formalizes Section 1.1 (`eq:objective`, `eq:(k,m)HeronProblem`), Section 1.2 (`eq:genHeron`),
Section 3 product feasible set `A` and normal-cone decomposition, and the objective Lipschitz
constant from Section 4 (`arXiv:2601.11555`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_11555

open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Decision space and block accessors -/

section DecisionSpace

/-- Joint decision space `(x₁, ..., xₖ, y₁, ..., yₘ)` in `(ℝⁿ)^(k + m)` equipped with the
Euclidean `L²` Hilbert structure. -/
abbrev HeronVec (n k m : ℕ) := PiLp 2 (fun _ : Fin k ⊕ Fin m ↦ EuclideanSpace ℝ (Fin n))

/-- Extract the `i`-th feasible-set decision vector `xᵢ` from `Z : HeronVec n k m`. -/
def xPart {n k m : ℕ} (Z : HeronVec n k m) (i : Fin k) : EuclideanSpace ℝ (Fin n) :=
  Z (Sum.inl i)

/-- Definitional unfolding of `xPart`. -/
theorem xPart_def {n k m : ℕ} (Z : HeronVec n k m) (i : Fin k) :
    xPart Z i = Z (Sum.inl i) := rfl

/-- Extract the `j`-th target-set decision vector `yⱼ` from `Z : HeronVec n k m`. -/
def yPart {n k m : ℕ} (Z : HeronVec n k m) (j : Fin m) : EuclideanSpace ℝ (Fin n) :=
  Z (Sum.inr j)

/-- Definitional unfolding of `yPart`. -/
theorem yPart_def {n k m : ℕ} (Z : HeronVec n k m) (j : Fin m) :
    yPart Z j = Z (Sum.inr j) := rfl

/-- Construct a `HeronVec n k m` from families `x : Fin k → ℝⁿ` and `y : Fin m → ℝⁿ`. -/
def mkHeronVec {n k m : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n))
    (y : Fin m → EuclideanSpace ℝ (Fin n)) : HeronVec n k m :=
  WithLp.toLp 2 (Sum.elim x y)

/-- Definitional unfolding of `mkHeronVec`. -/
theorem mkHeronVec_def {n k m : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n))
    (y : Fin m → EuclideanSpace ℝ (Fin n)) :
    mkHeronVec x y = WithLp.toLp 2 (Sum.elim x y) := rfl

/-- Evaluating `xPart` on `mkHeronVec x y` recovers `x`. -/
@[simp, grind =] theorem xPart_mkHeronVec {n k m : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin k) : xPart (mkHeronVec x y) i = x i := rfl

/-- Evaluating `yPart` on `mkHeronVec x y` recovers `y`. -/
@[simp, grind =] theorem yPart_mkHeronVec {n k m : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (j : Fin m) : yPart (mkHeronVec x y) j = y j := rfl

/-- Reassembling `xPart Z` and `yPart Z` recovers `Z`. -/
@[simp, grind =] theorem mkHeronVec_xPart_yPart {n k m : ℕ} (Z : HeronVec n k m) :
    mkHeronVec (xPart Z) (yPart Z) = Z := by
  ext idx; rcases idx with i | j <;> rfl

/-- Componentwise equality characterization for `HeronVec n k m`. -/
theorem heronVec_eq_iff {n k m : ℕ} {Z W : HeronVec n k m} :
    Z = W ↔ (∀ i : Fin k, xPart Z i = xPart W i) ∧ (∀ j : Fin m, yPart Z j = yPart W j) := by
  refine ⟨fun h ↦ ⟨fun i ↦ congrArg (fun V ↦ xPart V i) h,
      fun j ↦ congrArg (fun V ↦ yPart V j) h⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  apply PiLp.ext; intro idx; rcases idx with i | j
  · exact hx i
  · exact hy j

@[simp] theorem xPart_zero {n k m : ℕ} (i : Fin k) :
    xPart (0 : HeronVec n k m) i = 0 := rfl

@[simp] theorem yPart_zero {n k m : ℕ} (j : Fin m) :
    yPart (0 : HeronVec n k m) j = 0 := rfl

@[simp] theorem xPart_add {n k m : ℕ} (Z W : HeronVec n k m) (i : Fin k) :
    xPart (Z + W) i = xPart Z i + xPart W i := rfl

@[simp] theorem yPart_add {n k m : ℕ} (Z W : HeronVec n k m) (j : Fin m) :
    yPart (Z + W) j = yPart Z j + yPart W j := rfl

@[simp] theorem xPart_sub {n k m : ℕ} (Z W : HeronVec n k m) (i : Fin k) :
    xPart (Z - W) i = xPart Z i - xPart W i := rfl

@[simp] theorem yPart_sub {n k m : ℕ} (Z W : HeronVec n k m) (j : Fin m) :
    yPart (Z - W) j = yPart Z j - yPart W j := rfl

@[simp] theorem xPart_neg {n k m : ℕ} (Z : HeronVec n k m) (i : Fin k) :
    xPart (-Z) i = -xPart Z i := rfl

@[simp] theorem yPart_neg {n k m : ℕ} (Z : HeronVec n k m) (j : Fin m) :
    yPart (-Z) j = -yPart Z j := rfl

@[simp] theorem xPart_smul {n k m : ℕ} (a : ℝ) (Z : HeronVec n k m) (i : Fin k) :
    xPart (a • Z) i = a • xPart Z i := rfl

@[simp] theorem yPart_smul {n k m : ℕ} (a : ℝ) (Z : HeronVec n k m) (j : Fin m) :
    yPart (a • Z) j = a • yPart Z j := rfl

/-- Continuity of the `i`-th `x`-block projection on `HeronVec n k m`. -/
theorem continuous_xPart {n k m : ℕ} (i : Fin k) :
    Continuous (fun Z : HeronVec n k m ↦ xPart Z i) :=
  PiLp.continuous_apply 2 _ (Sum.inl i)

/-- Continuity of the `j`-th `y`-block projection on `HeronVec n k m`. -/
theorem continuous_yPart {n k m : ℕ} (j : Fin m) :
    Continuous (fun Z : HeronVec n k m ↦ yPart Z j) :=
  PiLp.continuous_apply 2 _ (Sum.inr j)

/-- Squared Euclidean norm decomposition on `HeronVec n k m`. -/
theorem norm_sq_heronVec {n k m : ℕ} (Z : HeronVec n k m) :
    ‖Z‖ ^ 2 = (∑ i : Fin k, ‖xPart Z i‖ ^ 2) + ∑ j : Fin m, ‖yPart Z j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]; rfl

/-- Euclidean inner product decomposition on `HeronVec n k m`. -/
theorem inner_heronVec {n k m : ℕ} (Z W : HeronVec n k m) :
    ⟪Z, W⟫_ℝ =
      (∑ i : Fin k, ⟪xPart Z i, xPart W i⟫_ℝ) + ∑ j : Fin m, ⟪yPart Z j, yPart W j⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]; rfl

end DecisionSpace

/-! ### 2. Generalized `(k, m)`-Heron objective -/

section Objective

/-- Interaction cost objective for the generalized `(k, m)`-Heron problem:
`∑ i : Fin k, ∑ j : Fin m, ‖xPart Z i - yPart Z j‖`. -/
noncomputable def heronObjective {n : ℕ} (k m : ℕ) (Z : HeronVec n k m) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin m, ‖xPart Z i - yPart Z j‖

/-- Definitional unfolding of `heronObjective`. -/
theorem heronObjective_def {n : ℕ} (k m : ℕ) (Z : HeronVec n k m) :
    heronObjective k m Z = ∑ i : Fin k, ∑ j : Fin m, ‖xPart Z i - yPart Z j‖ := rfl

/-- Evaluating `heronObjective` on `mkHeronVec x y`. -/
@[simp, grind =] theorem heronObjective_mkHeronVec {n k m : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin n)) :
    heronObjective k m (mkHeronVec x y) = ∑ i : Fin k, ∑ j : Fin m, ‖x i - y j‖ := rfl

/-- The generalized `(k, m)`-Heron objective is everywhere nonnegative. -/
theorem heronObjective_nonneg {n : ℕ} (k m : ℕ) (Z : HeronVec n k m) :
    0 ≤ heronObjective k m Z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The generalized `(k, m)`-Heron objective is globally convex on `HeronVec n k m`. -/
theorem convexOn_heronObjective {n : ℕ} (k m : ℕ) :
    ConvexOn ℝ Set.univ (heronObjective (n := n) k m) := by
  refine ⟨convex_univ, fun Z _ W _ a b ha hb hab ↦ ?_⟩
  simp only [heronObjective_def, smul_eq_mul, xPart_add, xPart_smul, yPart_add, yPart_smul]
  have hterm : ∀ (i : Fin k) (j : Fin m),
      ‖(a • xPart Z i + b • xPart W i) - (a • yPart Z j + b • yPart W j)‖ ≤
        a * ‖xPart Z i - yPart Z j‖ + b * ‖xPart W i - yPart W j‖ := fun i j ↦ by
    rw [show (a • xPart Z i + b • xPart W i) - (a • yPart Z j + b • yPart W j) =
        a • (xPart Z i - yPart Z j) + b • (xPart W i - yPart W j) by
      rw [smul_sub, smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc
    ∑ i : Fin k, ∑ j : Fin m, ‖(a • xPart Z i + b • xPart W i) - (a • yPart Z j + b • yPart W j)‖
      ≤ ∑ i : Fin k, ∑ j : Fin m,
          (a * ‖xPart Z i - yPart Z j‖ + b * ‖xPart W i - yPart W j‖) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = a * (∑ i : Fin k, ∑ j : Fin m, ‖xPart Z i - yPart Z j‖) +
          b * (∑ i : Fin k, ∑ j : Fin m, ‖xPart W i - yPart W j‖) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Global Lipschitz continuity of `heronObjective k m` with constant
`Real.sqrt (k * m * (m + k))`. -/
theorem lipschitzWith_heronObjective {n : ℕ} (k m : ℕ) :
    LipschitzWith ⟨Real.sqrt (k * m * (m + k)), Real.sqrt_nonneg _⟩
      (heronObjective (n := n) k m) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun Z W ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have hdiff : |heronObjective k m Z - heronObjective k m W| ≤
      ∑ i : Fin k, ∑ j : Fin m, (‖xPart Z i - xPart W i‖ + ‖yPart Z j - yPart W j‖) := by
    simp only [heronObjective_def, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show (xPart Z i - yPart Z j) - (xPart W i - yPart W j) =
        (xPart Z i - xPart W i) - (yPart Z j - yPart W j) by abel]
    exact norm_sub_le _ _
  let w : Fin k ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ (m : ℝ)) (fun _ ↦ (k : ℝ))
  let d : Fin k ⊕ Fin m → ℝ := fun idx ↦ ‖(Z - W) idx‖
  have hsum_eq :
      ∑ i : Fin k, ∑ j : Fin m, (‖xPart Z i - xPart W i‖ + ‖yPart Z j - yPart W j‖) =
        ∑ idx : Fin k ⊕ Fin m, w idx * d idx := by
    rw [Fintype.sum_sum_type]
    have hx : (∑ i : Fin k, ∑ _ : Fin m, ‖xPart Z i - xPart W i‖) =
        ∑ i : Fin k, w (Sum.inl i) * d (Sum.inl i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp [w, d, Finset.sum_const, nsmul_eq_mul, xPart_def]
    have hy : (∑ _ : Fin k, ∑ j : Fin m, ‖yPart Z j - yPart W j‖) =
        ∑ j : Fin m, w (Sum.inr j) * d (Sum.inr j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [w, d, Finset.sum_const, nsmul_eq_mul, yPart_def]
    simp only [Finset.sum_add_distrib, hx, hy]
  have hw_sq : (∑ idx : Fin k ⊕ Fin m, (w idx) ^ 2) = (k : ℝ) * m * (m + k) := by
    rw [Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hd_sq : (∑ idx : Fin k ⊕ Fin m, (d idx) ^ 2) = ‖Z - W‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w d
  rw [hw_sq, hd_sq] at hcs
  have hcs_sqrt : ∑ idx : Fin k ⊕ Fin m, w idx * d idx ≤ Real.sqrt (k * m * (m + k)) * ‖Z - W‖ := by
    have hrhs_nonneg : 0 ≤ Real.sqrt (k * m * (m + k)) * ‖Z - W‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    refine (le_of_sq_le_sq ?_ hrhs_nonneg)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcs
  exact hdiff.trans (hsum_eq ▸ hcs_sqrt)

/-- Global continuity of `heronObjective k m`. -/
theorem continuous_heronObjective {n : ℕ} (k m : ℕ) :
    Continuous (heronObjective (n := n) k m) :=
  (lipschitzWith_heronObjective k m).continuous

end Objective

/-! ### 3. Feasible product set and optimal solutions -/

section FeasibleAndSolutions

/-- Combined factor family `Fin k ⊕ Fin m → Set (ℝⁿ)` placing `S` on `Sum.inl` and `C` on
`Sum.inr`. -/
def heronFactorSet {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    Fin k ⊕ Fin m → Set (EuclideanSpace ℝ (Fin n)) :=
  Sum.elim S C

/-- Definitional unfolding of `heronFactorSet`. -/
theorem heronFactorSet_def {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    heronFactorSet S C = Sum.elim S C := rfl

@[simp, grind =] theorem heronFactorSet_inl {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) (i : Fin k) :
    heronFactorSet S C (Sum.inl i) = S i := rfl

@[simp, grind =] theorem heronFactorSet_inr {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) (j : Fin m) :
    heronFactorSet S C (Sum.inr j) = C j := rfl

/-- Cartesian product feasible region `A = S₁ × ⋯ × Sₖ × C₁ × ⋯ × Cₘ` in `HeronVec n k m`. -/
def heronFeasibleSet {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) : Set (HeronVec n k m) :=
  Optimization.productSet (heronFactorSet S C)

/-- Definitional unfolding of `heronFeasibleSet`. -/
theorem heronFeasibleSet_def {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    heronFeasibleSet S C = Optimization.productSet (heronFactorSet S C) := rfl

/-- Membership characterization for `heronFeasibleSet`. -/
@[simp, grind =] theorem mem_heronFeasibleSet_iff {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))} {Z : HeronVec n k m} :
    Z ∈ heronFeasibleSet S C ↔
      (∀ i : Fin k, xPart Z i ∈ S i) ∧ (∀ j : Fin m, yPart Z j ∈ C j) := by
  rw [heronFeasibleSet_def, Optimization.mem_productSet_iff, Sum.forall]; rfl

/-- Nonemptiness characterization for `heronFeasibleSet`. -/
theorem nonempty_heronFeasibleSet_iff {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))} :
    (heronFeasibleSet S C).Nonempty ↔
      (∀ i : Fin k, (S i).Nonempty) ∧ (∀ j : Fin m, (C j).Nonempty) := by
  rw [heronFeasibleSet_def, Optimization.nonempty_productSet_iff, Sum.forall]; rfl

/-- Closedness of `heronFeasibleSet S C` when all factor sets `S i` and `C j` are closed. -/
theorem isClosed_heronFeasibleSet {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ i : Fin k, IsClosed (S i)) (hC : ∀ j : Fin m, IsClosed (C j)) :
    IsClosed (heronFeasibleSet S C) :=
  Optimization.isClosed_productSet (Sum.rec hS hC)

/-- Convexity of `heronFeasibleSet S C` when all factor sets `S i` and `C j` are convex. -/
theorem convex_heronFeasibleSet {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ i : Fin k, Convex ℝ (S i)) (hC : ∀ j : Fin m, Convex ℝ (C j)) :
    Convex ℝ (heronFeasibleSet S C) :=
  Optimization.convex_productSet (Sum.rec hS hC)

/-- `x`-block splitting of `Optimization.metricProj` onto `heronFeasibleSet S C`. -/
theorem metricProj_heronFeasibleSet_xPart {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : ∀ i : Fin k, (S i).Nonempty) (hS_cl : ∀ i : Fin k, IsClosed (S i))
    (hS_cv : ∀ i : Fin k, Convex ℝ (S i))
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (Z : HeronVec n k m) (i : Fin k) :
    xPart (Optimization.metricProj (heronFeasibleSet S C) Z) i =
      Optimization.metricProj (S i) (xPart Z i) := by
  rw [heronFeasibleSet_def, xPart_def]
  exact Optimization.metricProj_productSet (Ω := heronFactorSet S C) (Sum.rec hS_ne hC_ne)
    (Sum.rec hS_cl hC_cl) (Sum.rec hS_cv hC_cv) Z (Sum.inl i)

/-- `y`-block splitting of `Optimization.metricProj` onto `heronFeasibleSet S C`. -/
theorem metricProj_heronFeasibleSet_yPart {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : ∀ i : Fin k, (S i).Nonempty) (hS_cl : ∀ i : Fin k, IsClosed (S i))
    (hS_cv : ∀ i : Fin k, Convex ℝ (S i))
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (Z : HeronVec n k m) (j : Fin m) :
    yPart (Optimization.metricProj (heronFeasibleSet S C) Z) j =
      Optimization.metricProj (C j) (yPart Z j) := by
  rw [heronFeasibleSet_def, yPart_def]
  exact Optimization.metricProj_productSet (Ω := heronFactorSet S C) (Sum.rec hS_ne hC_ne)
    (Sum.rec hS_cl hC_cl) (Sum.rec hS_cv hC_cv) Z (Sum.inr j)

/-- Blockwise characterization of the normal cone `Optimization.normalCone` to
`heronFeasibleSet S C`. -/
theorem normalCone_heronFeasibleSet_iff {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))} {Z V : HeronVec n k m} :
    V ∈ Optimization.normalCone (heronFeasibleSet S C) Z ↔
      (∀ i : Fin k, xPart V i ∈ Optimization.normalCone (S i) (xPart Z i)) ∧
        (∀ j : Fin m, yPart V j ∈ Optimization.normalCone (C j) (yPart Z j)) := by
  rw [heronFeasibleSet_def, Optimization.normalCone_productSet, Optimization.mem_productSet_iff,
    Sum.forall]
  rfl

/-- Optimality predicate for the generalized `(k, m)`-Heron problem: `Z` is feasible and minimizes
`heronObjective k m` on `heronFeasibleSet S C`. -/
def IsHeronSolution {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) (Z : HeronVec n k m) : Prop :=
  Z ∈ heronFeasibleSet S C ∧ IsMinOn (heronObjective k m) (heronFeasibleSet S C) Z

/-- Definitional unfolding of `IsHeronSolution`. -/
theorem isHeronSolution_def {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) (Z : HeronVec n k m) :
    IsHeronSolution S C Z =
      (Z ∈ heronFeasibleSet S C ∧ IsMinOn (heronObjective k m) (heronFeasibleSet S C) Z) := rfl

/-- Characterization of `IsHeronSolution` as feasibility together with `IsMinOn`. -/
theorem isHeronSolution_iff {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))} {Z : HeronVec n k m} :
    IsHeronSolution S C Z ↔
      Z ∈ heronFeasibleSet S C ∧ IsMinOn (heronObjective k m) (heronFeasibleSet S C) Z :=
  Iff.rfl

end FeasibleAndSolutions

/-! ### 4. Reduction to the generalized Heron problem for `k = 1` -/

section GeneralizedHeronReduction

/-- Distance-sum objective `∑ j : Fin m, Metric.infDist x (C j)` for the generalized Heron
problem (`k = 1`). -/
noncomputable def heronReducedObjective {n m : ℕ}
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin m, Metric.infDist x (C j)

/-- Definitional unfolding of `heronReducedObjective`. -/
theorem heronReducedObjective_def {n m : ℕ}
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    heronReducedObjective C x = ∑ j : Fin m, Metric.infDist x (C j) := rfl

/-- The generalized Heron objective `heronReducedObjective C x` is nonnegative. -/
theorem heronReducedObjective_nonneg {n m : ℕ}
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ heronReducedObjective C x :=
  Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg

private lemma convexOn_infDist_pt {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {A : Set H} (hA : Convex ℝ A) : ConvexOn ℝ Set.univ (fun x : H ↦ Metric.infDist x A) := by
  by_cases hne : A.Nonempty
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u, huA, hxu⟩ := (Metric.infDist_lt_iff hne).mp
      (lt_add_of_pos_right (Metric.infDist x A) (half_pos hε))
    obtain ⟨v, hvA, hyv⟩ := (Metric.infDist_lt_iff hne).mp
      (lt_add_of_pos_right (Metric.infDist y A) (half_pos hε))
    calc
      Metric.infDist (a • x + b • y) A
        ≤ dist (a • x + b • y) (a • u + b • v) :=
          Metric.infDist_le_dist_of_mem (hA huA hvA ha hb hab)
      _ = ‖a • (x - u) + b • (y - v)‖ := by
          rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
      _ ≤ ‖a • (x - u)‖ + ‖b • (y - v)‖ := norm_add_le _ _
      _ = a * dist x u + b * dist y v := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            ← dist_eq_norm, ← dist_eq_norm]
      _ ≤ a * (Metric.infDist x A + ε / 2) + b * (Metric.infDist y A + ε / 2) := by
          gcongr
      _ = a * Metric.infDist x A + b * Metric.infDist y A + ε / 2 := by
          linear_combination (ε / 2) * hab
      _ ≤ a * Metric.infDist x A + b * Metric.infDist y A + ε := by linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simpa [Metric.infDist_empty] using convexOn_const (0 : ℝ) convex_univ

/-- When every target set `C j` is convex, `heronReducedObjective C` is globally convex. -/
theorem convexOn_heronReducedObjective {n m : ℕ}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))} (hC : ∀ j : Fin m, Convex ℝ (C j)) :
    ConvexOn ℝ Set.univ (heronReducedObjective C) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [heronReducedObjective_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa [smul_eq_mul] using (convexOn_infDist_pt (hC j)).2 (Set.mem_univ x) (Set.mem_univ y)
    ha hb hab

/-- Global continuity of `heronReducedObjective C`. -/
theorem continuous_heronReducedObjective {n m : ℕ}
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) : Continuous (heronReducedObjective C) :=
  continuous_finsetSum Finset.univ fun j _ ↦ Metric.continuous_infDist_pt (C j)

/-- For `k = 1`, `heronReducedObjective C x₀` is a lower bound for
`heronObjective 1 m (mkHeronVec (fun _ ↦ x₀) y)` whenever `y j ∈ C j` for every `j`. -/
theorem heronReducedObjective_le_heronObjective_one {n m : ℕ}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n))
    {y : Fin m → EuclideanSpace ℝ (Fin n)} (hy : ∀ j : Fin m, y j ∈ C j) :
    heronReducedObjective C x₀ ≤ heronObjective 1 m (mkHeronVec (fun _ ↦ x₀) y) := by
  rw [heronReducedObjective_def, heronObjective_mkHeronVec, Fin.sum_univ_one]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (hy j)

/-- For `k = 1`, evaluating `heronObjective 1 m` at `x₀` paired with the metric projections onto
nonempty closed convex target sets `C j` recovers `heronReducedObjective C x₀`. -/
theorem heronObjective_one_metricProj_eq {n m : ℕ}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_cv : ∀ j : Fin m, Convex ℝ (C j)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    heronObjective 1 m
        (mkHeronVec (fun _ ↦ x₀) (fun j ↦ Optimization.metricProj (C j) x₀)) =
      heronReducedObjective C x₀ := by
  rw [heronObjective_mkHeronVec, Fin.sum_univ_one, heronReducedObjective_def]
  exact Finset.sum_congr rfl fun j _ ↦
    Optimization.norm_sub_metricProj_eq_infDist (hC_ne j) (hC_cl j) (hC_cv j) x₀

/-- Equivalence between minimizing the generalized Heron objective `heronReducedObjective C` over
`S₁` and solving the `(1, m)`-Heron problem at `x₀` paired with metric projections onto `C j`. -/
theorem isMinOn_heronReducedObjective_iff {n m : ℕ}
    {S₁ : Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_cv : ∀ j : Fin m, Convex ℝ (C j)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    x₀ ∈ S₁ ∧ IsMinOn (heronReducedObjective C) S₁ x₀ ↔
      IsHeronSolution (fun _ : Fin 1 ↦ S₁) C
        (mkHeronVec (fun _ ↦ x₀) (fun j ↦ Optimization.metricProj (C j) x₀)) := by
  let S : Fin 1 → Set (EuclideanSpace ℝ (Fin n)) := fun _ ↦ S₁
  let Z₀ : HeronVec n 1 m :=
    mkHeronVec (fun _ ↦ x₀) (fun j ↦ Optimization.metricProj (C j) x₀)
  have hZ₀_mem : Z₀ ∈ heronFeasibleSet S C ↔ x₀ ∈ S₁ := by
    rw [mem_heronFeasibleSet_iff]
    refine ⟨fun h ↦ h.1 0, fun hx₀ ↦ ⟨fun _ ↦ hx₀, fun j ↦
      Optimization.metricProj_mem (hC_ne j) (hC_cl j) (hC_cv j) x₀⟩⟩
  have hZ₀_val : heronObjective 1 m Z₀ = heronReducedObjective C x₀ :=
    heronObjective_one_metricProj_eq hC_ne hC_cl hC_cv x₀
  refine ⟨fun ⟨hx₀, hmin⟩ ↦ ⟨hZ₀_mem.mpr hx₀, fun W hW ↦ ?_⟩, fun ⟨hmem, hmin⟩ ↦ ?_⟩
  · rw [mem_heronFeasibleSet_iff] at hW
    have hW_eq : W = mkHeronVec (fun _ ↦ xPart W 0) (yPart W) := by
      rw [heronVec_eq_iff]
      exact ⟨fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
    calc
      heronObjective 1 m Z₀
        = heronReducedObjective C x₀ := hZ₀_val
      _ ≤ heronReducedObjective C (xPart W 0) := hmin (hW.1 0)
      _ ≤ heronObjective 1 m (mkHeronVec (fun _ ↦ xPart W 0) (yPart W)) :=
          heronReducedObjective_le_heronObjective_one (xPart W 0) hW.2
      _ = heronObjective 1 m W := by rw [← hW_eq]
  · refine ⟨hZ₀_mem.mp hmem, fun x hx ↦ ?_⟩
    let W : HeronVec n 1 m :=
      mkHeronVec (fun _ ↦ x) (fun j ↦ Optimization.metricProj (C j) x)
    have hW_mem : W ∈ heronFeasibleSet S C := by
      rw [mem_heronFeasibleSet_iff]
      exact ⟨fun _ ↦ hx, fun j ↦ Optimization.metricProj_mem (hC_ne j) (hC_cl j) (hC_cv j) x⟩
    have hle : heronObjective 1 m Z₀ ≤ heronObjective 1 m W := hmin hW_mem
    dsimp only [W] at hle
    rwa [hZ₀_val, heronObjective_one_metricProj_eq hC_ne hC_cl hC_cv x] at hle

/-- Full characterization of optimal solutions to the `(1, m)`-Heron problem: an arbitrary
`Z : HeronVec n 1 m` solves the `(1, m)`-Heron problem over nonempty closed convex target sets
`C j` iff `xPart Z 0 ∈ S₁` minimizes `heronReducedObjective C` over `S₁` and every target
component `yPart Z j` equals the unique Euclidean projection
`Optimization.metricProj (C j) (xPart Z 0)`. -/
theorem isHeronSolution_one_iff {n m : ℕ}
    {S₁ : Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_cv : ∀ j : Fin m, Convex ℝ (C j)) (Z : HeronVec n 1 m) :
    IsHeronSolution (fun _ : Fin 1 ↦ S₁) C Z ↔
      xPart Z 0 ∈ S₁ ∧ IsMinOn (heronReducedObjective C) S₁ (xPart Z 0) ∧
        ∀ j : Fin m, yPart Z j = Optimization.metricProj (C j) (xPart Z 0) := by
  let x₀ : EuclideanSpace ℝ (Fin n) := xPart Z 0
  let p : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ Optimization.metricProj (C j) x₀
  let W₀ : HeronVec n 1 m := mkHeronVec (fun _ ↦ x₀) p
  refine ⟨fun hZ ↦ ?_, fun ⟨hx₀, hmin, hy_eq⟩ ↦ ?_⟩
  · have hZ_mem : Z ∈ heronFeasibleSet (fun _ : Fin 1 ↦ S₁) C := hZ.1
    have hZ_min :
        IsMinOn (heronObjective 1 m) (heronFeasibleSet (fun _ : Fin 1 ↦ S₁) C) Z := hZ.2
    rw [mem_heronFeasibleSet_iff] at hZ_mem
    rcases hZ_mem with ⟨hx, hy⟩
    have hx₀ : x₀ ∈ S₁ := hx 0
    have hW₀_mem : W₀ ∈ heronFeasibleSet (fun _ : Fin 1 ↦ S₁) C := by
      rw [mem_heronFeasibleSet_iff]
      exact ⟨fun _ ↦ hx₀, fun j ↦ Optimization.metricProj_mem (hC_ne j) (hC_cl j) (hC_cv j) x₀⟩
    have hobj_le : heronObjective 1 m Z ≤ heronReducedObjective C x₀ :=
      (hZ_min hW₀_mem).trans_eq (heronObjective_one_metricProj_eq hC_ne hC_cl hC_cv x₀)
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        Metric.infDist x₀ (C j) ≤ ‖x₀ - yPart Z j‖ := fun j _ ↦ by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (hy j)
    have hsum_ge : ∑ j : Fin m, ‖x₀ - yPart Z j‖ ≤ ∑ j : Fin m, Metric.infDist x₀ (C j) := by
      rw [← heronReducedObjective_def]
      have hobjZ : heronObjective 1 m Z = ∑ j : Fin m, ‖x₀ - yPart Z j‖ := by
        rw [heronObjective_def, Fin.sum_univ_one]
      exact hobjZ ▸ hobj_le
    have hdist_eq : ∀ j : Fin m, Metric.infDist x₀ (C j) = ‖x₀ - yPart Z j‖ :=
      fun j ↦ (Finset.sum_eq_sum_iff_of_le hle).mp
        (le_antisymm (Finset.sum_le_sum hle) hsum_ge) j (Finset.mem_univ j)
    have hy_eq : ∀ j : Fin m, yPart Z j = p j := fun j ↦ by
      have hnorm_eq : ‖x₀ - yPart Z j‖ = ‖x₀ - p j‖ :=
        (hdist_eq j).symm.trans
          (Optimization.norm_sub_metricProj_eq_infDist (hC_ne j) (hC_cl j) (hC_cv j) x₀).symm
      have hvi : ⟪x₀ - p j, yPart Z j - p j⟫_ℝ ≤ 0 :=
        Optimization.inner_sub_metricProj_le_zero (hC_ne j) (hC_cl j) (hC_cv j) x₀ (hy j)
      have hid : x₀ - yPart Z j = (x₀ - p j) - (yPart Z j - p j) := by abel
      have hsq_eq : ‖x₀ - yPart Z j‖ ^ 2 = ‖x₀ - p j‖ ^ 2 := by rw [hnorm_eq]
      rw [hid, norm_sub_sq_real (x₀ - p j) (yPart Z j - p j)] at hsq_eq
      have hsq_zero : ‖yPart Z j - p j‖ ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
    have hZ_eq : Z = W₀ := by
      rw [heronVec_eq_iff]
      exact ⟨fun i ↦ by fin_cases i; rfl, hy_eq⟩
    have hZ_W₀ : IsHeronSolution (fun _ : Fin 1 ↦ S₁) C W₀ := hZ_eq ▸ hZ
    have hmin : x₀ ∈ S₁ ∧ IsMinOn (heronReducedObjective C) S₁ x₀ :=
      (isMinOn_heronReducedObjective_iff hC_ne hC_cl hC_cv x₀).mpr hZ_W₀
    exact ⟨hmin.1, hmin.2, hy_eq⟩
  · have hZ_eq : Z = W₀ := by
      rw [heronVec_eq_iff]
      exact ⟨fun i ↦ by fin_cases i; rfl, hy_eq⟩
    rw [hZ_eq]
    exact (isMinOn_heronReducedObjective_iff hC_ne hC_cl hC_cv x₀).mp ⟨hx₀, hmin⟩

end GeneralizedHeronReduction

end Papers.arxiv_2601_11555
