module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedvig Borgen Reiersrud, Clara Bertinelli
   Salucci, Riccardo De Bin, Alessandra Rosalba Brazzale, "Likelihood-Based Confidence Curves
   for Bounded Parameters", arXiv:2610.28235 (v1), https://arxiv.org/abs/2610.28235v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28235.BivariateModel

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bivariate Normal Model with Two Bounded Dimensions: Branches, Table 1, and CDF Split

Formalization of Section 3.2.3 (`Both dimensions bounded`,
Table 1, and Eq. `eq:2bounded-total-cdf`) of Reiersrud–Bertinelli Salucci–De Bin–Brazzale
(*Likelihood-Based Confidence Curves for Bounded Parameters*, `arXiv:2610.28235v1`), working
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `branchInterior`, `branchEdge1`, `branchEdge2`, `branchCorner`: the four projection branches
  `C_I, C_{E_1}, C_{E_2}, C_0` partitioning `EuclideanSpace ℝ (Fin 2)`, their measurability,
  pairwise disjointness, exhaustive union, and `(U, V)`, `(U', V')`, and `W` characterizations.
* `mleTwoBounded`, `mleTwoBounded_mem`, `mleTwoBounded_le`, `mleTwoBounded_eq_iff`,
  `mleTwoBounded_optimal`: constrained MLE on `[0, ∞) × [0, ∞)` and its unique global optimality.
* `qTwoBounded`, `qTwoBounded_nonneg`: likelihood ratio statistic on `[0, ∞) × [0, ∞)` and all
  four Table 1 branch formulas.
* `branchProbI`, `branchProbE1`, `branchProbE2`, `branchProb0`, `cdf_qTwoBounded_eq_branch_sum`,
  `swapCoord2`: branchwise CDF contributions, total CDF split, and coordinate-swap symmetry.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_28235

open MeasureTheory ProbabilityTheory TauCeti.Probability Matrix Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. The Four Projection Branches, Coordinate Swap, and Characterizations -/

/-- Interior projection branch `C_I = {x | 0 < x₀ ∧ 0 < x₁}` for `[0, ∞) × [0, ∞)`. -/
def branchInterior : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 0 < x 1}

theorem branchInterior_def :
    branchInterior = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1} := by rfl

@[simp] theorem mem_branchInterior_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ branchInterior ↔ 0 < x 0 ∧ 0 < x 1 := by rfl

/-- First boundary-face projection branch `C_{E_1} = {x | x₀ ≤ 0 ∧ 0 < b x₀ + c x₁}`. -/
def branchEdge1 (σ₁ σ₂ ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ≤ 0 ∧ 0 < precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1}

theorem branchEdge1_def : branchEdge1 = fun σ₁ σ₂ ρ : ℝ ↦
    {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ≤ 0 ∧ 0 < precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1} := by rfl

@[simp] theorem mem_branchEdge1_iff (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ branchEdge1 σ₁ σ₂ ρ ↔
      x 0 ≤ 0 ∧ 0 < precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 := by rfl

/-- Second boundary-face projection branch `C_{E_2} = {x | x₁ ≤ 0 ∧ 0 < a x₀ + b x₁}`. -/
def branchEdge2 (σ₁ σ₂ ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 ≤ 0 ∧ 0 < precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1}

theorem branchEdge2_def : branchEdge2 = fun σ₁ σ₂ ρ : ℝ ↦
    {x : EuclideanSpace ℝ (Fin 2) |
      x 1 ≤ 0 ∧ 0 < precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1} := by rfl

@[simp] theorem mem_branchEdge2_iff (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ branchEdge2 σ₁ σ₂ ρ ↔
      x 1 ≤ 0 ∧ 0 < precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 := by rfl

/-- Origin corner projection branch `C_0 = {x | b x₀ + c x₁ ≤ 0 ∧ a x₀ + b x₁ ≤ 0}`. -/
def branchCorner (σ₁ σ₂ ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 ≤ 0 ∧
    precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 ≤ 0}

theorem branchCorner_def : branchCorner = fun σ₁ σ₂ ρ : ℝ ↦
    {x : EuclideanSpace ℝ (Fin 2) | precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 ≤ 0 ∧
      precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 ≤ 0} := by rfl

@[simp] theorem mem_branchCorner_iff (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ branchCorner σ₁ σ₂ ρ ↔
      precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 ≤ 0 ∧
        precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 ≤ 0 := by rfl

private lemma continuous_coord (i : Fin 2) : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma measurable_coord (i : Fin 2) : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x i :=
  (continuous_coord i).measurable

@[measurability]
theorem measurableSet_branchInterior : MeasurableSet branchInterior :=
  (measurableSet_lt measurable_const (measurable_coord 0)).inter
    (measurableSet_lt measurable_const (measurable_coord 1))

@[measurability]
theorem measurableSet_branchEdge1 (σ₁ σ₂ ρ : ℝ) : MeasurableSet (branchEdge1 σ₁ σ₂ ρ) :=
  (measurableSet_le (measurable_coord 0) measurable_const).inter (measurableSet_lt measurable_const
    ((measurable_const.mul (measurable_coord 0)).add (measurable_const.mul (measurable_coord 1))))

@[measurability]
theorem measurableSet_branchEdge2 (σ₁ σ₂ ρ : ℝ) : MeasurableSet (branchEdge2 σ₁ σ₂ ρ) :=
  (measurableSet_le (measurable_coord 1) measurable_const).inter (measurableSet_lt measurable_const
    ((measurable_const.mul (measurable_coord 0)).add (measurable_const.mul (measurable_coord 1))))

@[measurability]
theorem measurableSet_branchCorner (σ₁ σ₂ ρ : ℝ) : MeasurableSet (branchCorner σ₁ σ₂ ρ) :=
  (measurableSet_le ((measurable_const.mul (measurable_coord 0)).add
    (measurable_const.mul (measurable_coord 1))) measurable_const).inter
  (measurableSet_le ((measurable_const.mul (measurable_coord 0)).add
    (measurable_const.mul (measurable_coord 1))) measurable_const)

/-- Coordinate swap `(x₀, x₁) ↦ (x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def swapCoord2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, x 0]

theorem swapCoord2_def :
    swapCoord2 = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 1, x 0] := by rfl

theorem swapCoord2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    swapCoord2 x = WithLp.toLp 2 ![x 1, x 0] := by rfl

@[simp] theorem swapCoord2_zero_coord (x : EuclideanSpace ℝ (Fin 2)) : swapCoord2 x 0 = x 1 := by
  rfl

@[simp] theorem swapCoord2_one_coord (x : EuclideanSpace ℝ (Fin 2)) : swapCoord2 x 1 = x 0 := by
  rfl

@[simp] theorem swapCoord2_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    swapCoord2 (swapCoord2 x) = x := by ext i; fin_cases i <;> simp

@[continuity, fun_prop]
theorem continuous_swapCoord2 : Continuous swapCoord2 :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_coord 1, continuous_coord 0]

@[fun_prop]
theorem measurable_swapCoord2 : Measurable swapCoord2 := continuous_swapCoord2.measurable

theorem precA_swap (σ₁ σ₂ ρ : ℝ) : precA σ₂ σ₁ ρ = precC σ₁ σ₂ ρ := by rw [precA_apply, precC_apply]

theorem precB_swap (σ₁ σ₂ ρ : ℝ) : precB σ₂ σ₁ ρ = precB σ₁ σ₂ ρ := by
  rw [precB_apply, precB_apply]; ring

theorem precC_swap (σ₁ σ₂ ρ : ℝ) : precC σ₂ σ₁ ρ = precA σ₁ σ₂ ρ := by rw [precC_apply, precA_apply]

theorem mahalanobisForm_bivarCov_swap {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (z : EuclideanSpace ℝ (Fin 2)) :
    mahalanobisForm (bivarCov σ₂ σ₁ ρ) (swapCoord2 z) =
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) z := by
  rw [mahalanobisForm_bivarCov_eq hσ₂ hσ₁ hρ, mahalanobisForm_bivarCov_eq hσ₁ hσ₂ hρ,
    swapCoord2_zero_coord, swapCoord2_one_coord, precA_swap σ₁ σ₂ ρ, precB_swap σ₁ σ₂ ρ,
    precC_swap σ₁ σ₂ ρ]; ring

theorem swapCoord2_mem_branchInterior_iff (x : EuclideanSpace ℝ (Fin 2)) :
    swapCoord2 x ∈ branchInterior ↔ x ∈ branchInterior := by
  simp only [mem_branchInterior_iff, swapCoord2_zero_coord, swapCoord2_one_coord, and_comm]

theorem swapCoord2_mem_branchEdge1_iff (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    swapCoord2 x ∈ branchEdge1 σ₂ σ₁ ρ ↔ x ∈ branchEdge2 σ₁ σ₂ ρ := by
  rw [mem_branchEdge1_iff, mem_branchEdge2_iff, swapCoord2_zero_coord, swapCoord2_one_coord,
    precB_swap, precC_swap]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

theorem swapCoord2_mem_branchEdge2_iff (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    swapCoord2 x ∈ branchEdge2 σ₂ σ₁ ρ ↔ x ∈ branchEdge1 σ₁ σ₂ ρ := by
  calc swapCoord2 x ∈ branchEdge2 σ₂ σ₁ ρ
    _ ↔ swapCoord2 (swapCoord2 x) ∈ branchEdge1 σ₁ σ₂ ρ :=
        (swapCoord2_mem_branchEdge1_iff σ₂ σ₁ ρ (swapCoord2 x)).symm
    _ ↔ x ∈ branchEdge1 σ₁ σ₂ ρ := by rw [swapCoord2_involutive]

theorem swapCoord2_mem_branchCorner_iff (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    swapCoord2 x ∈ branchCorner σ₂ σ₁ ρ ↔ x ∈ branchCorner σ₁ σ₂ ρ := by
  rw [mem_branchCorner_iff, mem_branchCorner_iff, swapCoord2_zero_coord, swapCoord2_one_coord,
    precA_swap σ₁ σ₂ ρ, precB_swap σ₁ σ₂ ρ, precC_swap σ₁ σ₂ ρ]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem disjoint_branchInterior_branchEdge1 (σ₁ σ₂ ρ : ℝ) :
    Disjoint branchInterior (branchEdge1 σ₁ σ₂ ρ) :=
  Set.disjoint_left.mpr fun _ hxI hx1 ↦ not_lt_of_ge hx1.1 hxI.1

theorem disjoint_branchInterior_branchEdge2 (σ₁ σ₂ ρ : ℝ) :
    Disjoint branchInterior (branchEdge2 σ₁ σ₂ ρ) :=
  Set.disjoint_left.mpr fun _ hxI hx2 ↦ not_lt_of_ge hx2.1 hxI.2

theorem disjoint_branchInterior_branchCorner {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) : Disjoint branchInterior (branchCorner σ₁ σ₂ ρ) := by
  refine Set.disjoint_left.mpr fun x ⟨hx0, hx1⟩ ⟨hbc, hab⟩ ↦ ?_
  have ha := precA_pos σ₂ hσ₁ hρ; have hc := precC_pos σ₁ hσ₂ hρ
  have hdet := precDet_pos hσ₁ hσ₂ hρ
  by_cases hb : 0 ≤ precB σ₁ σ₂ ρ
  · have := mul_nonneg hb hx0.le; have := mul_pos hc hx1; linarith
  · have := mul_nonpos_of_nonneg_of_nonpos ha.le hbc
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ -precB σ₁ σ₂ ρ) hab
    have := mul_pos hdet hx1
    have : precA σ₁ σ₂ ρ * (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1) +
        (-precB σ₁ σ₂ ρ) * (precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1) =
        (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) * x 1 := by ring
    linarith

theorem disjoint_branchEdge1_branchEdge2 {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) : Disjoint (branchEdge1 σ₁ σ₂ ρ) (branchEdge2 σ₁ σ₂ ρ) := by
  refine Set.disjoint_left.mpr fun x ⟨hx0, hbc⟩ ⟨hx1, hab⟩ ↦ ?_
  have ha := precA_pos σ₂ hσ₁ hρ; have hc := precC_pos σ₁ hσ₂ hρ
  have hdet := precDet_pos hσ₁ hσ₂ hρ
  by_cases hb : 0 ≤ precB σ₁ σ₂ ρ
  · have := mul_nonpos_of_nonneg_of_nonpos hb hx0; have := mul_nonpos_of_nonneg_of_nonpos hc.le hx1
    linarith
  · have := mul_pos ha hbc; have := mul_pos (by linarith : 0 < -precB σ₁ σ₂ ρ) hab
    have := mul_nonpos_of_nonneg_of_nonpos hdet.le hx1
    have : precA σ₁ σ₂ ρ * (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1) +
        (-precB σ₁ σ₂ ρ) * (precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1) =
        (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) * x 1 := by ring
    linarith

theorem disjoint_branchEdge1_branchCorner (σ₁ σ₂ ρ : ℝ) :
    Disjoint (branchEdge1 σ₁ σ₂ ρ) (branchCorner σ₁ σ₂ ρ) :=
  Set.disjoint_left.mpr fun _ hx1 hx0 ↦ not_lt_of_ge hx0.1 hx1.2

theorem disjoint_branchEdge2_branchCorner (σ₁ σ₂ ρ : ℝ) :
    Disjoint (branchEdge2 σ₁ σ₂ ρ) (branchCorner σ₁ σ₂ ρ) :=
  Set.disjoint_left.mpr fun _ hx2 hx0 ↦ not_lt_of_ge hx0.2 hx2.2

/-- Exhaustive partition of `EuclideanSpace ℝ (Fin 2)` by `C_I, C_{E_1}, C_{E_2}, C_0`. -/
theorem union_twoBoundedBranches {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    branchInterior ∪ branchEdge1 σ₁ σ₂ ρ ∪ branchEdge2 σ₁ σ₂ ρ ∪ branchCorner σ₁ σ₂ ρ =
      Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, mem_branchInterior_iff,
    mem_branchEdge1_iff, mem_branchEdge2_iff, mem_branchCorner_iff]
  have ha := precA_pos σ₂ hσ₁ hρ; have hc := precC_pos σ₁ hσ₂ hρ
  have hdet := precDet_pos hσ₁ hσ₂ hρ
  by_cases hI : 0 < x 0 ∧ 0 < x 1; · exact Or.inl (Or.inl (Or.inl hI))
  by_cases h1 : x 0 ≤ 0 ∧ 0 < precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1
  · exact Or.inl (Or.inl (Or.inr h1))
  by_cases h2 : x 1 ≤ 0 ∧ 0 < precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1; · exact Or.inl (Or.inr h2)
  refine Or.inr ⟨?_, ?_⟩
  · by_contra hbc_gt; push Not at hbc_gt
    have hx0 : 0 < x 0 := by by_contra h; exact h1 ⟨not_lt.mp h, hbc_gt⟩
    have hx1 : x 1 ≤ 0 := by by_contra h; exact hI ⟨hx0, not_le.mp h⟩
    refine h2 ⟨hx1, ?_⟩
    by_cases hb : 0 ≤ precB σ₁ σ₂ ρ
    · have := add_pos_of_pos_of_nonneg (mul_pos hdet hx0) (mul_nonneg hb hbc_gt.le)
      have : precC σ₁ σ₂ ρ * (precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1) =
          (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) * x 0 +
            precB σ₁ σ₂ ρ * (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1) := by ring
      exact (mul_pos_iff_of_pos_left hc).mp (by linarith)
    · have := mul_pos ha hx0
      have := mul_nonneg (by linarith : 0 ≤ -precB σ₁ σ₂ ρ) (by linarith : 0 ≤ -x 1); linarith
  · by_contra hab_gt; push Not at hab_gt
    have hx1 : 0 < x 1 := by by_contra h; exact h2 ⟨not_lt.mp h, hab_gt⟩
    have hx0 : x 0 ≤ 0 := by by_contra h; exact hI ⟨not_le.mp h, hx1⟩
    refine h1 ⟨hx0, ?_⟩
    by_cases hb : 0 ≤ precB σ₁ σ₂ ρ
    · have := add_pos_of_pos_of_nonneg (mul_pos hdet hx1) (mul_nonneg hb hab_gt.le)
      have : precA σ₁ σ₂ ρ * (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1) =
          (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) * x 1 +
            precB σ₁ σ₂ ρ * (precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1) := by ring
      exact (mul_pos_iff_of_pos_left ha).mp (by linarith)
    · have := mul_pos hc hx1
      have := mul_nonneg (by linarith : 0 ≤ -precB σ₁ σ₂ ρ) (by linarith : 0 ≤ -x 0); linarith

/-- Standardized second coordinate `V' = (x₁ - μ₁) / σ₂` for `C_{E_2}`. -/
def coordV' (σ₂ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 1 - μ 1) / σ₂

theorem coordV'_def :
    coordV' = fun (σ₂ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) ↦ (x 1 - μ 1) / σ₂ := by rfl

@[simp] theorem coordV'_apply (σ₂ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) :
    coordV' σ₂ μ x = (x 1 - μ 1) / σ₂ := by rfl

/-- Orthogonal standardized coordinate `U' = (a x₀ + b x₁ - (a μ₀ + b μ₁)) / √a` for `C_{E_2}`. -/
def coordU' (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 -
    (precA σ₁ σ₂ ρ * μ 0 + precB σ₁ σ₂ ρ * μ 1)) / √(precA σ₁ σ₂ ρ)

theorem coordU'_def : coordU' = fun (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) ↦
    (precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 -
      (precA σ₁ σ₂ ρ * μ 0 + precB σ₁ σ₂ ρ * μ 1)) / √(precA σ₁ σ₂ ρ) := by rfl

@[simp] theorem coordU'_apply (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) :
    coordU' σ₁ σ₂ ρ μ x = (precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 -
      (precA σ₁ σ₂ ρ * μ 0 + precB σ₁ σ₂ ρ * μ 1)) / √(precA σ₁ σ₂ ρ) := by rfl

/-- Precision-transformed residual `W = Σ⁻¹ (x - μ)` used in the corner branch `C_0`. -/
def precW (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (bivarPrec σ₁ σ₂ ρ).toEuclideanLin (x - μ)

theorem precW_def : precW = fun (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) ↦
    (bivarPrec σ₁ σ₂ ρ).toEuclideanLin (x - μ) := by rfl

@[simp] theorem precW_apply (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) :
    precW σ₁ σ₂ ρ μ x = (bivarPrec σ₁ σ₂ ρ).toEuclideanLin (x - μ) := by rfl

/-- Precision-transformed mean `λ = Σ⁻¹ μ` used in the corner branch `C_0`. -/
def precLambda (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (bivarPrec σ₁ σ₂ ρ).toEuclideanLin μ

theorem precLambda_def : precLambda = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) ↦
    (bivarPrec σ₁ σ₂ ρ).toEuclideanLin μ := by rfl

@[simp] theorem precLambda_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    precLambda σ₁ σ₂ ρ μ = (bivarPrec σ₁ σ₂ ρ).toEuclideanLin μ := by rfl

/-- Characterization of `x ∈ branchEdge1 σ₁ σ₂ ρ` in `(U, V)` coordinates. -/
theorem mem_branchEdge1_iff_coordUV {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ branchEdge1 σ₁ σ₂ ρ ↔ (coordV σ₁ μ x ≤ -(μ 0 / σ₁)) ∧
      (-((precB σ₁ σ₂ ρ * μ 0 + precC σ₁ σ₂ ρ * μ 1) / √(precC σ₁ σ₂ ρ)) <
        coordU σ₁ σ₂ ρ μ x) := by
  have hsqrt : 0 < √(precC σ₁ σ₂ ρ) := Real.sqrt_pos.mpr (precC_pos σ₁ hσ₂ hρ)
  rw [mem_branchEdge1_iff, coordV_apply, coordU_apply, ← neg_div, ← neg_div,
    div_le_div_iff_of_pos_right hσ₁, div_lt_div_iff_of_pos_right hsqrt]
  exact ⟨fun ⟨hx0, hbc⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hv, hu⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Characterization of `x ∈ branchEdge2 σ₁ σ₂ ρ` in `(U', V')` coordinates. -/
theorem mem_branchEdge2_iff_coordUV' {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ branchEdge2 σ₁ σ₂ ρ ↔ (coordV' σ₂ μ x ≤ -(μ 1 / σ₂)) ∧
      (-((precA σ₁ σ₂ ρ * μ 0 + precB σ₁ σ₂ ρ * μ 1) / √(precA σ₁ σ₂ ρ)) <
        coordU' σ₁ σ₂ ρ μ x) := by
  rw [← swapCoord2_mem_branchEdge1_iff σ₁ σ₂ ρ x,
    mem_branchEdge1_iff_coordUV hσ₂ hσ₁ hρ (swapCoord2 μ) (swapCoord2 x),
    coordV_apply, coordV'_apply, coordU_apply, coordU'_apply, swapCoord2_zero_coord x,
    swapCoord2_one_coord x, swapCoord2_zero_coord μ, swapCoord2_one_coord μ,
    precB_swap σ₁ σ₂ ρ, precC_swap σ₁ σ₂ ρ]
  exact ⟨fun ⟨hv, hu⟩ ↦ ⟨hv, by convert hu using 3 <;> ring⟩,
    fun ⟨hv, hu⟩ ↦ ⟨hv, by convert hu using 3 <;> ring⟩⟩

/-- Characterization of `x ∈ branchCorner σ₁ σ₂ ρ` via `W = Σ⁻¹(x - μ)` and `λ = Σ⁻¹ μ`. -/
theorem mem_branchCorner_iff_precW (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ branchCorner σ₁ σ₂ ρ ↔
      precW σ₁ σ₂ ρ μ x 0 ≤ -precLambda σ₁ σ₂ ρ μ 0 ∧
        precW σ₁ σ₂ ρ μ x 1 ≤ -precLambda σ₁ σ₂ ρ μ 1 := by
  rw [mem_branchCorner_iff]
  have h0 : precW σ₁ σ₂ ρ μ x 0 + precLambda σ₁ σ₂ ρ μ 0 =
      precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 := by
    simp only [precW_apply, precLambda_apply, PiLp.sub_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, bivarPrec_apply, Fin.isValue, one_ne_zero,
      ↓reduceIte]; ring
  have h1 : precW σ₁ σ₂ ρ μ x 1 + precLambda σ₁ σ₂ ρ μ 1 =
      precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 := by
    simp only [precW_apply, precLambda_apply, PiLp.sub_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, bivarPrec_apply, Fin.isValue, one_ne_zero,
      ↓reduceIte]; ring
  exact ⟨fun ⟨hbc, hab⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hw0, hw1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-! ### 2. Constrained MLE on `[0, ∞) × [0, ∞)` and Global Optimality -/

/-- Constrained maximum likelihood estimator on `[0, ∞) × [0, ∞)`. -/
def mleTwoBounded (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if 0 < x 0 ∧ 0 < x 1 then x
  else if x 0 ≤ 0 ∧ 0 < precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 then
    WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0]
  else if x 1 ≤ 0 ∧ 0 < precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 then
    WithLp.toLp 2 ![x 0 + (precB σ₁ σ₂ ρ / precA σ₁ σ₂ ρ) * x 1, 0]
  else 0

theorem mleTwoBounded_def : mleTwoBounded = fun (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
    if 0 < x 0 ∧ 0 < x 1 then x
    else if x 0 ≤ 0 ∧ 0 < precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 then
      WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0]
    else if x 1 ≤ 0 ∧ 0 < precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 then
      WithLp.toLp 2 ![x 0 + (precB σ₁ σ₂ ρ / precA σ₁ σ₂ ρ) * x 1, 0]
    else 0 := by rfl

@[simp] theorem mleTwoBounded_apply (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mleTwoBounded σ₁ σ₂ ρ x = if 0 < x 0 ∧ 0 < x 1 then x
    else if x 0 ≤ 0 ∧ 0 < precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 then
      WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0]
    else if x 1 ≤ 0 ∧ 0 < precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 then
      WithLp.toLp 2 ![x 0 + (precB σ₁ σ₂ ρ / precA σ₁ σ₂ ρ) * x 1, 0]
    else 0 := by rfl

theorem mleTwoBounded_of_mem_branchInterior (σ₁ σ₂ ρ : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ branchInterior) : mleTwoBounded σ₁ σ₂ ρ x = x := by
  rw [mem_branchInterior_iff] at hx
  rw [mleTwoBounded_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem mleTwoBounded_of_mem_branchEdge1 (σ₁ σ₂ ρ : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ branchEdge1 σ₁ σ₂ ρ) :
    mleTwoBounded σ₁ σ₂ ρ x =
      WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0] := by
  have hnI : x ∉ branchInterior :=
    Set.disjoint_right.mp (disjoint_branchInterior_branchEdge1 σ₁ σ₂ ρ) hx
  rw [mem_branchInterior_iff] at hnI; rw [mem_branchEdge1_iff] at hx
  rw [mleTwoBounded_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnI,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem mleTwoBounded_of_mem_branchEdge2 {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ branchEdge2 σ₁ σ₂ ρ) :
    mleTwoBounded σ₁ σ₂ ρ x =
      WithLp.toLp 2 ![x 0 + (precB σ₁ σ₂ ρ / precA σ₁ σ₂ ρ) * x 1, 0] := by
  have hnI : x ∉ branchInterior :=
    Set.disjoint_right.mp (disjoint_branchInterior_branchEdge2 σ₁ σ₂ ρ) hx
  have hn1 : x ∉ branchEdge1 σ₁ σ₂ ρ :=
    Set.disjoint_right.mp (disjoint_branchEdge1_branchEdge2 hσ₁ hσ₂ hρ) hx
  rw [mem_branchInterior_iff] at hnI; rw [mem_branchEdge1_iff] at hn1
  rw [mem_branchEdge2_iff] at hx
  rw [mleTwoBounded_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnI,
    ite_eq_right_iff.mpr fun h ↦ absurd h hn1, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem mleTwoBounded_of_mem_branchCorner {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ branchCorner σ₁ σ₂ ρ) :
    mleTwoBounded σ₁ σ₂ ρ x = 0 := by
  have hnI : x ∉ branchInterior :=
    Set.disjoint_right.mp (disjoint_branchInterior_branchCorner hσ₁ hσ₂ hρ) hx
  have hn1 : x ∉ branchEdge1 σ₁ σ₂ ρ :=
    Set.disjoint_right.mp (disjoint_branchEdge1_branchCorner σ₁ σ₂ ρ) hx
  have hn2 : x ∉ branchEdge2 σ₁ σ₂ ρ :=
    Set.disjoint_right.mp (disjoint_branchEdge2_branchCorner σ₁ σ₂ ρ) hx
  rw [mem_branchInterior_iff] at hnI; rw [mem_branchEdge1_iff] at hn1
  rw [mem_branchEdge2_iff] at hn2
  rw [mleTwoBounded_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnI,
    ite_eq_right_iff.mpr fun h ↦ absurd h hn1, ite_eq_right_iff.mpr fun h ↦ absurd h hn2]

theorem mleTwoBounded_swap {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mleTwoBounded σ₂ σ₁ ρ (swapCoord2 x) = swapCoord2 (mleTwoBounded σ₁ σ₂ ρ x) := by
  have huniv : x ∈ branchInterior ∪ branchEdge1 σ₁ σ₂ ρ ∪ branchEdge2 σ₁ σ₂ ρ ∪
      branchCorner σ₁ σ₂ ρ := by rw [union_twoBoundedBranches hσ₁ hσ₂ hρ]; exact Set.mem_univ x
  rcases huniv with ((hxI | hx1) | hx2) | hx0
  · rw [mleTwoBounded_of_mem_branchInterior σ₂ σ₁ ρ ((swapCoord2_mem_branchInterior_iff x).mpr hxI),
      mleTwoBounded_of_mem_branchInterior σ₁ σ₂ ρ hxI]
  · rw [mleTwoBounded_of_mem_branchEdge2 hσ₂ hσ₁ hρ
        ((swapCoord2_mem_branchEdge2_iff σ₁ σ₂ ρ x).mpr hx1),
      mleTwoBounded_of_mem_branchEdge1 σ₁ σ₂ ρ hx1, precB_swap, precA_swap]
    ext i; fin_cases i <;> simp
  · rw [mleTwoBounded_of_mem_branchEdge1 σ₂ σ₁ ρ
        ((swapCoord2_mem_branchEdge1_iff σ₁ σ₂ ρ x).mpr hx2),
      mleTwoBounded_of_mem_branchEdge2 hσ₁ hσ₂ hρ hx2, precB_swap, precC_swap]
    ext i; fin_cases i <;> simp
  · rw [mleTwoBounded_of_mem_branchCorner hσ₂ hσ₁ hρ
        ((swapCoord2_mem_branchCorner_iff σ₁ σ₂ ρ x).mpr hx0),
      mleTwoBounded_of_mem_branchCorner hσ₁ hσ₂ hρ hx0]
    ext i; fin_cases i <;> simp

/-- Feasibility of `mleTwoBounded`: both coordinates lie in `[0, ∞)`. -/
theorem mleTwoBounded_mem {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ mleTwoBounded σ₁ σ₂ ρ x 0 ∧ 0 ≤ mleTwoBounded σ₁ σ₂ ρ x 1 := by
  have ha := precA_pos σ₂ hσ₁ hρ; have hc := precC_pos σ₁ hσ₂ hρ
  have huniv : x ∈ branchInterior ∪ branchEdge1 σ₁ σ₂ ρ ∪ branchEdge2 σ₁ σ₂ ρ ∪
      branchCorner σ₁ σ₂ ρ := by rw [union_twoBoundedBranches hσ₁ hσ₂ hρ]; exact Set.mem_univ x
  rcases huniv with ((hxI | hx1) | hx2) | hx0
  · rw [mleTwoBounded_of_mem_branchInterior σ₁ σ₂ ρ hxI]; exact ⟨hxI.1.le, hxI.2.le⟩
  · rw [mleTwoBounded_of_mem_branchEdge1 σ₁ σ₂ ρ hx1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, le_refl,
      true_and]
    have hrew : x 1 + precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ * x 0 =
        (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1) / precC σ₁ σ₂ ρ := by
      field_simp [hc.ne']; ring
    rw [hrew]; exact (div_pos hx1.2 hc).le
  · rw [mleTwoBounded_of_mem_branchEdge2 hσ₁ hσ₂ hρ hx2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, le_refl,
      and_true]
    have hrew : x 0 + precB σ₁ σ₂ ρ / precA σ₁ σ₂ ρ * x 1 =
        (precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1) / precA σ₁ σ₂ ρ := by field_simp [ha.ne']
    rw [hrew]; exact (div_pos hx2.2 ha).le
  · rw [mleTwoBounded_of_mem_branchCorner hσ₁ hσ₂ hρ hx0]; simp

theorem mleTwoBounded_of_nonneg {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    mleTwoBounded σ₁ σ₂ ρ x = x := by
  have ha := precA_pos σ₂ hσ₁ hρ; have hc := precC_pos σ₁ hσ₂ hρ
  rcases eq_or_lt_of_le hx0 with h0 | h0_pos
  · rcases eq_or_lt_of_le hx1 with h1 | h1_pos
    · rw [mleTwoBounded_of_mem_branchCorner hσ₁ hσ₂ hρ
        (by rw [mem_branchCorner_iff]; simp [← h0, ← h1])]
      ext i; fin_cases i <;> simp [← h0, ← h1]
    · have hx1m : x ∈ branchEdge1 σ₁ σ₂ ρ := by
        rw [mem_branchEdge1_iff, ← h0, mul_zero, zero_add]; exact ⟨le_rfl, mul_pos hc h1_pos⟩
      rw [mleTwoBounded_of_mem_branchEdge1 σ₁ σ₂ ρ hx1m]; ext i; fin_cases i <;> simp [← h0]
  · rcases eq_or_lt_of_le hx1 with h1 | h1_pos
    · have hx2m : x ∈ branchEdge2 σ₁ σ₂ ρ := by
        rw [mem_branchEdge2_iff, ← h1, mul_zero, add_zero]; exact ⟨le_rfl, mul_pos ha h0_pos⟩
      rw [mleTwoBounded_of_mem_branchEdge2 hσ₁ hσ₂ hρ hx2m]; ext i; fin_cases i <;> simp [← h1]
    · exact mleTwoBounded_of_mem_branchInterior σ₁ σ₂ ρ ⟨h0_pos, h1_pos⟩

private lemma mahalanobisForm_bivarCov_sub_decomp {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (x u m : EuclideanSpace ℝ (Fin 2)) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - m) - mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - u) =
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) (u - m) +
        2 * ((precA σ₁ σ₂ ρ * (x 0 - u 0) + precB σ₁ σ₂ ρ * (x 1 - u 1)) * (u 0 - m 0) +
          (precB σ₁ σ₂ ρ * (x 0 - u 0) + precC σ₁ σ₂ ρ * (x 1 - u 1)) * (u 1 - m 1)) := by
  repeat rw [mahalanobisForm_bivarCov_eq hσ₁ hσ₂ hρ]
  have hx0 : (x - m) 0 = x 0 - m 0 := rfl; have hx1 : (x - m) 1 = x 1 - m 1 := rfl
  have hy0 : (x - u) 0 = x 0 - u 0 := rfl; have hy1 : (x - u) 1 = x 1 - u 1 := rfl
  have hz0 : (u - m) 0 = u 0 - m 0 := rfl; have hz1 : (u - m) 1 = u 1 - m 1 := rfl
  rw [hx0, hx1, hy0, hy1, hz0, hz1]; ring

private lemma mleTwoBounded_kkt_inner_nonneg {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (x : EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2)}
    (hm0 : 0 ≤ m 0) (hm1 : 0 ≤ m 1) :
    0 ≤ (precA σ₁ σ₂ ρ * (x 0 - mleTwoBounded σ₁ σ₂ ρ x 0) +
          precB σ₁ σ₂ ρ * (x 1 - mleTwoBounded σ₁ σ₂ ρ x 1)) *
        (mleTwoBounded σ₁ σ₂ ρ x 0 - m 0) +
      (precB σ₁ σ₂ ρ * (x 0 - mleTwoBounded σ₁ σ₂ ρ x 0) +
          precC σ₁ σ₂ ρ * (x 1 - mleTwoBounded σ₁ σ₂ ρ x 1)) *
        (mleTwoBounded σ₁ σ₂ ρ x 1 - m 1) := by
  have ha := precA_pos σ₂ hσ₁ hρ; have hc := precC_pos σ₁ hσ₂ hρ
  have hdet := precDet_pos hσ₁ hσ₂ hρ
  have huniv : x ∈ branchInterior ∪ branchEdge1 σ₁ σ₂ ρ ∪ branchEdge2 σ₁ σ₂ ρ ∪
      branchCorner σ₁ σ₂ ρ := by rw [union_twoBoundedBranches hσ₁ hσ₂ hρ]; exact Set.mem_univ x
  rcases huniv with ((hxI | hx1) | hx2) | hx0
  · rw [mleTwoBounded_of_mem_branchInterior σ₁ σ₂ ρ hxI]; simp
  · rw [mleTwoBounded_of_mem_branchEdge1 σ₁ σ₂ ρ hx1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
      zero_sub]
    have hg1 : precB σ₁ σ₂ ρ * x 0 +
        precC σ₁ σ₂ ρ * (x 1 - (x 1 + precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ * x 0)) = 0 := by
      field_simp [hc.ne']; ring
    have hg0 : precA σ₁ σ₂ ρ * x 0 +
        precB σ₁ σ₂ ρ * (x 1 - (x 1 + precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ * x 0)) =
        (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) / precC σ₁ σ₂ ρ * x 0 := by
      field_simp [hc.ne']; ring
    rw [hg1, zero_mul, add_zero, hg0]
    have := mul_nonpos_of_nonneg_of_nonpos (div_pos hdet hc).le hx1.1
    have := mul_nonneg (by linarith : 0 ≤ -((precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ -
      (precB σ₁ σ₂ ρ) ^ 2) / precC σ₁ σ₂ ρ * x 0)) hm0
    linarith
  · rw [mleTwoBounded_of_mem_branchEdge2 hσ₁ hσ₂ hρ hx2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
      zero_sub]
    have hg0 : precA σ₁ σ₂ ρ * (x 0 - (x 0 + precB σ₁ σ₂ ρ / precA σ₁ σ₂ ρ * x 1)) +
        precB σ₁ σ₂ ρ * x 1 = 0 := by
      field_simp [ha.ne']; ring
    have hg1 : precB σ₁ σ₂ ρ * (x 0 - (x 0 + precB σ₁ σ₂ ρ / precA σ₁ σ₂ ρ * x 1)) +
        precC σ₁ σ₂ ρ * x 1 =
        (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) / precA σ₁ σ₂ ρ * x 1 := by
      field_simp [ha.ne']; ring
    rw [hg0, zero_mul, zero_add, hg1]
    have := mul_nonpos_of_nonneg_of_nonpos (div_pos hdet ha).le hx2.1
    have := mul_nonneg (by linarith : 0 ≤ -((precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ -
      (precB σ₁ σ₂ ρ) ^ 2) / precA σ₁ σ₂ ρ * x 1)) hm1
    linarith
  · rw [mleTwoBounded_of_mem_branchCorner hσ₁ hσ₂ hρ hx0]
    simp only [PiLp.zero_apply, sub_zero, zero_sub]
    have := mul_nonneg (by linarith [hx0.2] : 0 ≤ -(precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1)) hm0
    have := mul_nonneg (by linarith [hx0.1] : 0 ≤ -(precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1)) hm1
    linarith

/-- Constrained quadratic optimality inequality for `mleTwoBounded` on `[0, ∞) × [0, ∞)`. -/
theorem mleTwoBounded_le {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (x : EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2)} (hm0 : 0 ≤ m 0)
    (hm1 : 0 ≤ m 1) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleTwoBounded σ₁ σ₂ ρ x) ≤
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - m) := by
  have := mahalanobisForm_bivarCov_sub_decomp hσ₁ hσ₂ hρ x (mleTwoBounded σ₁ σ₂ ρ x) m
  have := mahalanobisForm_nonneg (bivarCov_posDef hσ₁ hσ₂ hρ) (mleTwoBounded σ₁ σ₂ ρ x - m)
  have := mleTwoBounded_kkt_inner_nonneg hσ₁ hσ₂ hρ x hm0 hm1
  linarith

/-- Uniqueness of the constrained Mahalanobis minimizer `mleTwoBounded` on `[0, ∞) × [0, ∞)`. -/
theorem mleTwoBounded_eq_iff {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (x : EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2)} (hm0 : 0 ≤ m 0)
    (hm1 : 0 ≤ m 1) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - m) =
        mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleTwoBounded σ₁ σ₂ ρ x) ↔
      m = mleTwoBounded σ₁ σ₂ ρ x := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpos := bivarCov_posDef hσ₁ hσ₂ hρ
  have := mahalanobisForm_bivarCov_sub_decomp hσ₁ hσ₂ hρ x (mleTwoBounded σ₁ σ₂ ρ x) m
  have := mahalanobisForm_nonneg hpos (mleTwoBounded σ₁ σ₂ ρ x - m)
  have := mleTwoBounded_kkt_inner_nonneg hσ₁ hσ₂ hρ x hm0 hm1
  exact (sub_eq_zero.mp ((mahalanobisForm_eq_zero_iff hpos _).mp (by linarith))).symm

/-- Global constrained optimality and uniqueness of `mleTwoBounded` on `[0, ∞) × [0, ∞)`. -/
theorem mleTwoBounded_optimal {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (x : EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2)} (hm0 : 0 ≤ m 0)
    (hm1 : 0 ≤ m 1) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleTwoBounded σ₁ σ₂ ρ x) ≤
        mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - m) ∧
      (mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - m) =
          mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleTwoBounded σ₁ σ₂ ρ x) ↔
        m = mleTwoBounded σ₁ σ₂ ρ x) :=
  ⟨mleTwoBounded_le hσ₁ hσ₂ hρ x hm0 hm1, mleTwoBounded_eq_iff hσ₁ hσ₂ hρ x hm0 hm1⟩

private lemma preimage_inter_eq_of_eqOn {α β : Type*} {f g : α → β} {F : Set α}
    (hfg : ∀ x ∈ F, f x = g x) (s : Set β) : f ⁻¹' s ∩ F = g ⁻¹' s ∩ F := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]
  exact ⟨fun ⟨hxs, hx⟩ ↦ ⟨by rwa [hfg x hx] at hxs, hx⟩,
    fun ⟨hxs, hx⟩ ↦ ⟨by rwa [hfg x hx], hx⟩⟩

private lemma mleTwoBounded_eq_proj1_of_closed {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≤ 0)
    (hbc : 0 ≤ precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1) :
    mleTwoBounded σ₁ σ₂ ρ x =
      WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0] := by
  have hc := precC_pos σ₁ hσ₂ hρ; have hdet := precDet_pos hσ₁ hσ₂ hρ
  rcases eq_or_lt_of_le hbc with hbc0 | hbc_pos
  · have hab_le : precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1 ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hdet.le hx0
      have hid : precC σ₁ σ₂ ρ * (precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1) =
          (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) * x 0 +
            precB σ₁ σ₂ ρ * (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1) := by ring
      rw [← hbc0, mul_zero, add_zero] at hid
      exact nonpos_of_mul_nonpos_right (by linarith) hc
    rw [mleTwoBounded_of_mem_branchCorner hσ₁ hσ₂ hρ ⟨hbc0.symm.le, hab_le⟩]
    ext i; fin_cases i
    · simp
    · have hrew : x 1 + precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ * x 0 =
          (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1) / precC σ₁ σ₂ ρ := by
        field_simp [hc.ne']; ring
      change (0 : ℝ) = x 1 + precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ * x 0
      rw [hrew, ← hbc0, zero_div]
  · exact mleTwoBounded_of_mem_branchEdge1 σ₁ σ₂ ρ ⟨hx0, hbc_pos⟩

@[continuity, fun_prop]
theorem continuous_mleTwoBounded {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    Continuous (mleTwoBounded σ₁ σ₂ ρ) := by
  let FI : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  let FE1 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ≤ 0 ∧ 0 ≤ precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1}
  let FE2 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 1 ≤ 0 ∧ 0 ≤ precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1}
  let g1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0]
  let g2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 ![x 0 + (precB σ₁ σ₂ ρ / precA σ₁ σ₂ ρ) * x 1, 0]
  have hlin_closed : ∀ a b : ℝ, IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ a * x 0 + b * x 1} :=
    fun a b ↦ isClosed_le continuous_const
      ((continuous_const.mul (continuous_coord 0)).add (continuous_const.mul (continuous_coord 1)))
  have hFI_closed : IsClosed FI := (isClosed_le continuous_const (continuous_coord 0)).inter
    (isClosed_le continuous_const (continuous_coord 1))
  have hFE1_closed : IsClosed FE1 := (isClosed_le (continuous_coord 0) continuous_const).inter
    (hlin_closed (precB σ₁ σ₂ ρ) (precC σ₁ σ₂ ρ))
  have hFE2_closed : IsClosed FE2 := (isClosed_le (continuous_coord 1) continuous_const).inter
    (hlin_closed (precA σ₁ σ₂ ρ) (precB σ₁ σ₂ ρ))
  have hF0_closed : IsClosed (branchCorner σ₁ σ₂ ρ) :=
    (isClosed_le ((continuous_const.mul (continuous_coord 0)).add
      (continuous_const.mul (continuous_coord 1))) continuous_const).inter
    (isClosed_le ((continuous_const.mul (continuous_coord 0)).add
      (continuous_const.mul (continuous_coord 1))) continuous_const)
  have hg1_cont : Continuous g1 := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_const,
      (continuous_coord 1).add (continuous_const.mul (continuous_coord 0))]
  have hg2_cont : Continuous g2 := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i; exacts [(continuous_coord 0).add (continuous_const.mul (continuous_coord 1)),
      continuous_const]
  have heq_FE2 : ∀ x ∈ FE2, mleTwoBounded σ₁ σ₂ ρ x = g2 x := by
    rintro x ⟨hx1, hab⟩
    have hbc' : 0 ≤ precB σ₂ σ₁ ρ * swapCoord2 x 0 + precC σ₂ σ₁ ρ * swapCoord2 x 1 := by
      rw [swapCoord2_zero_coord x, swapCoord2_one_coord x, precB_swap σ₁ σ₂ ρ,
        precC_swap σ₁ σ₂ ρ]; linarith
    have hsw : mleTwoBounded σ₂ σ₁ ρ (swapCoord2 x) =
        WithLp.toLp 2 ![0, x 0 + (precB σ₂ σ₁ ρ / precC σ₂ σ₁ ρ) * x 1] :=
      mleTwoBounded_eq_proj1_of_closed hσ₂ hσ₁ hρ hx1 hbc'
    calc mleTwoBounded σ₁ σ₂ ρ x
      _ = swapCoord2 (mleTwoBounded σ₂ σ₁ ρ (swapCoord2 x)) := by
          rw [mleTwoBounded_swap hσ₁ hσ₂ hρ, swapCoord2_involutive]
      _ = g2 x := by
          rw [hsw, precB_swap σ₁ σ₂ ρ, precC_swap σ₁ σ₂ ρ]; ext i; fin_cases i <;> simp [g2]
  have huniv_closed : FI ∪ FE1 ∪ FE2 ∪ branchCorner σ₁ σ₂ ρ = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
    have hx : x ∈ branchInterior ∪ branchEdge1 σ₁ σ₂ ρ ∪ branchEdge2 σ₁ σ₂ ρ ∪
        branchCorner σ₁ σ₂ ρ := by rw [union_twoBoundedBranches hσ₁ hσ₂ hρ]; exact Set.mem_univ x
    rcases hx with ((hxI | hx1) | hx2) | hx0
    · exact Or.inl (Or.inl (Or.inl ⟨hxI.1.le, hxI.2.le⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hx1.1, hx1.2.le⟩))
    · exact Or.inl (Or.inr ⟨hx2.1, hx2.2.le⟩)
    · exact Or.inr hx0
  refine continuous_iff_isClosed.mpr fun s hs ↦ ?_
  have hpre : mleTwoBounded σ₁ σ₂ ρ ⁻¹' s =
      (mleTwoBounded σ₁ σ₂ ρ ⁻¹' s ∩ FI) ∪ (mleTwoBounded σ₁ σ₂ ρ ⁻¹' s ∩ FE1) ∪
        (mleTwoBounded σ₁ σ₂ ρ ⁻¹' s ∩ FE2) ∪
        (mleTwoBounded σ₁ σ₂ ρ ⁻¹' s ∩ branchCorner σ₁ σ₂ ρ) := by
    rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left,
      ← Set.inter_union_distrib_left, huniv_closed, Set.inter_univ]
  rw [hpre,
    preimage_inter_eq_of_eqOn (F := FI) (fun x hx ↦ mleTwoBounded_of_nonneg hσ₁ hσ₂ hρ hx.1 hx.2) s,
    preimage_inter_eq_of_eqOn (F := FE1)
      (fun _ hx ↦ mleTwoBounded_eq_proj1_of_closed hσ₁ hσ₂ hρ hx.1 hx.2) s,
    preimage_inter_eq_of_eqOn heq_FE2 s,
    preimage_inter_eq_of_eqOn (fun _ hx ↦ mleTwoBounded_of_mem_branchCorner hσ₁ hσ₂ hρ hx) s]
  exact (((hs.inter hFI_closed).union ((hs.preimage hg1_cont).inter hFE1_closed)).union
    ((hs.preimage hg2_cont).inter hFE2_closed)).union
    ((hs.preimage continuous_const).inter hF0_closed)

@[fun_prop]
theorem measurable_mleTwoBounded {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    Measurable (mleTwoBounded σ₁ σ₂ ρ) :=
  (continuous_mleTwoBounded hσ₁ hσ₂ hρ).measurable

/-! ### 3. Two-Bounded Likelihood Ratio Statistic and Table 1 Formulas -/

/-- Likelihood ratio statistic `q(μ; x)` for `μ ∈ [0, ∞) × [0, ∞)`. -/
def qTwoBounded (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) -
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleTwoBounded σ₁ σ₂ ρ x)

theorem qTwoBounded_def : qTwoBounded = fun (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) ↦
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) -
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleTwoBounded σ₁ σ₂ ρ x) := by rfl

@[simp] theorem qTwoBounded_apply (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) :
    qTwoBounded σ₁ σ₂ ρ μ x = mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) -
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleTwoBounded σ₁ σ₂ ρ x) := by rfl

theorem qTwoBounded_nonneg {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ0 : 0 ≤ μ 0) (hμ1 : 0 ≤ μ 1)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ qTwoBounded σ₁ σ₂ ρ μ x :=
  sub_nonneg.mpr (mleTwoBounded_le hσ₁ hσ₂ hρ x hμ0 hμ1)

@[continuity, fun_prop]
theorem continuous_qTwoBounded {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ : EuclideanSpace ℝ (Fin 2)) : Continuous (qTwoBounded σ₁ σ₂ ρ μ) := by
  rw [show qTwoBounded σ₁ σ₂ ρ μ = fun x ↦
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) -
        mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleTwoBounded σ₁ σ₂ ρ x) from
    funext (qTwoBounded_apply σ₁ σ₂ ρ μ)]
  have hm : Continuous (mahalanobisForm (bivarCov σ₁ σ₂ ρ)) := Continuous.inner continuous_id
    (bivarCov σ₁ σ₂ ρ)⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
  exact (hm.comp (continuous_id.sub continuous_const)).sub
    (hm.comp (continuous_id.sub (continuous_mleTwoBounded hσ₁ hσ₂ hρ)))

@[fun_prop]
theorem measurable_qTwoBounded {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ : EuclideanSpace ℝ (Fin 2)) : Measurable (qTwoBounded σ₁ σ₂ ρ μ) :=
  (continuous_qTwoBounded hσ₁ hσ₂ hρ μ).measurable

theorem qTwoBounded_swap {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ x : EuclideanSpace ℝ (Fin 2)) :
    qTwoBounded σ₂ σ₁ ρ (swapCoord2 μ) (swapCoord2 x) = qTwoBounded σ₁ σ₂ ρ μ x := by
  have hsub1 : swapCoord2 x - swapCoord2 μ = swapCoord2 (x - μ) := by
    ext i; fin_cases i <;> simp
  have hsub2 : swapCoord2 x - mleTwoBounded σ₂ σ₁ ρ (swapCoord2 x) =
      swapCoord2 (x - mleTwoBounded σ₁ σ₂ ρ x) := by
    rw [mleTwoBounded_swap hσ₁ hσ₂ hρ]; ext i; fin_cases i <;> simp
  rw [qTwoBounded_apply, qTwoBounded_apply, hsub1, hsub2,
    mahalanobisForm_bivarCov_swap hσ₁ hσ₂ hρ (x - μ),
    mahalanobisForm_bivarCov_swap hσ₁ hσ₂ hρ (x - mleTwoBounded σ₁ σ₂ ρ x)]

/-- Table 1 formula on `C_I`: `q_I(μ; x) = (x - μ)ᵀ Σ⁻¹ (x - μ)`. -/
theorem qTwoBounded_eq_of_mem_branchInterior (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ branchInterior) :
    qTwoBounded σ₁ σ₂ ρ μ x = mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) := by
  rw [qTwoBounded_apply, mleTwoBounded_of_mem_branchInterior σ₁ σ₂ ρ hx, sub_self,
    mahalanobisForm_zero, sub_zero]

/-- Table 1 formula on `C_{E_1}`: `q_{E_1}(μ; x) = (x - μ)ᵀ Σ⁻¹ (x - μ) - x₀² (a c - b²) / c`. -/
theorem qTwoBounded_eq_of_mem_branchEdge1 {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ branchEdge1 σ₁ σ₂ ρ) :
    qTwoBounded σ₁ σ₂ ρ μ x = mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) -
      (x 0) ^ 2 * (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) / precC σ₁ σ₂ ρ := by
  rw [qTwoBounded_apply, mleTwoBounded_of_mem_branchEdge1 σ₁ σ₂ ρ hx,
    mahalanobisForm_bivarCov_complete_sq hσ₁ hσ₂ hρ
      (x - WithLp.toLp 2 ![0, x 1 + precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ * x 0]),
    mul_div_assoc, precDet_div_precC hσ₁ hσ₂ hρ]
  have h0 : (x - WithLp.toLp 2 ![0, x 1 + precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ * x 0]) 0 = x 0 := by simp
  have h1 : (x - WithLp.toLp 2 ![0, x 1 + precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ * x 0]) 1 =
      -(precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0 := by simp
  rw [h0, h1]; ring

/-- `(U, V)` coordinate formula on `C_{E_1}`: `q_{E_1}(μ; x) = U² - δ² - 2 δ V`. -/
theorem qTwoBounded_eq_coordUV_of_mem_branchEdge1 {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ branchEdge1 σ₁ σ₂ ρ) :
    qTwoBounded σ₁ σ₂ ρ μ x =
      (coordU σ₁ σ₂ ρ μ x) ^ 2 - (μ 0 / σ₁) ^ 2 - 2 * (μ 0 / σ₁) * coordV σ₁ μ x := by
  rw [qTwoBounded_eq_of_mem_branchEdge1 hσ₁ hσ₂ hρ μ hx,
    mahalanobisForm_sub_eq_sq_coordU_add_sq_coordV hσ₁ hσ₂ hρ,
    mul_div_assoc, precDet_div_precC hσ₁ hσ₂ hρ, coordV_apply]
  field_simp [hσ₁.ne']; ring

/-- Table 1 formula on `C_{E_2}`: `q_{E_2}(μ; x) = (x - μ)ᵀ Σ⁻¹ (x - μ) - x₁² (a c - b²) / a`. -/
theorem qTwoBounded_eq_of_mem_branchEdge2 {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ branchEdge2 σ₁ σ₂ ρ) :
    qTwoBounded σ₁ σ₂ ρ μ x = mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) -
      (x 1) ^ 2 * (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) / precA σ₁ σ₂ ρ := by
  have hx' := (swapCoord2_mem_branchEdge1_iff σ₁ σ₂ ρ x).mpr hx
  have hsub : swapCoord2 x - swapCoord2 μ = swapCoord2 (x - μ) := by ext i; fin_cases i <;> simp
  rw [← qTwoBounded_swap hσ₁ hσ₂ hρ, qTwoBounded_eq_of_mem_branchEdge1 hσ₂ hσ₁ hρ _ hx', hsub,
    mahalanobisForm_bivarCov_swap hσ₁ hσ₂ hρ, swapCoord2_zero_coord, precA_swap σ₁ σ₂ ρ,
    precB_swap σ₁ σ₂ ρ, precC_swap σ₁ σ₂ ρ]
  ring

/-- `(U', V')` coordinate formula on `C_{E_2}`: `q_{E_2}(μ; x) = U'² - δ'² - 2 δ' V'`. -/
theorem qTwoBounded_eq_coordUV'_of_mem_branchEdge2 {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ branchEdge2 σ₁ σ₂ ρ) :
    qTwoBounded σ₁ σ₂ ρ μ x =
      (coordU' σ₁ σ₂ ρ μ x) ^ 2 - (μ 1 / σ₂) ^ 2 - 2 * (μ 1 / σ₂) * coordV' σ₂ μ x := by
  have hx' := (swapCoord2_mem_branchEdge1_iff σ₁ σ₂ ρ x).mpr hx
  rw [← qTwoBounded_swap hσ₁ hσ₂ hρ, qTwoBounded_eq_coordUV_of_mem_branchEdge1 hσ₂ hσ₁ hρ _ hx',
    coordU_apply, coordU'_apply, coordV_apply, coordV'_apply, swapCoord2_zero_coord,
    swapCoord2_one_coord, swapCoord2_zero_coord, swapCoord2_one_coord, precB_swap σ₁ σ₂ ρ,
    precC_swap σ₁ σ₂ ρ]
  ring

/-- Table 1 formula on `C_0`: `q_0(μ; x) = (x - μ)ᵀ Σ⁻¹ (x - μ) - xᵀ Σ⁻¹ x`. -/
theorem qTwoBounded_eq_of_mem_branchCorner {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ branchCorner σ₁ σ₂ ρ) :
    qTwoBounded σ₁ σ₂ ρ μ x =
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) - mahalanobisForm (bivarCov σ₁ σ₂ ρ) x := by
  rw [qTwoBounded_apply, mleTwoBounded_of_mem_branchCorner hσ₁ hσ₂ hρ hx, sub_zero]

/-- `W = Σ⁻¹(x - μ)` formula on `C_0`: `q_0(μ; x) = -2 ⟨μ, W⟩ - μᵀ Σ⁻¹ μ`. -/
theorem qTwoBounded_eq_precW_of_mem_branchCorner {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ branchCorner σ₁ σ₂ ρ) :
    qTwoBounded σ₁ σ₂ ρ μ x =
      -2 * ⟪μ, precW σ₁ σ₂ ρ μ x⟫ - mahalanobisForm (bivarCov σ₁ σ₂ ρ) μ := by
  rw [qTwoBounded_eq_of_mem_branchCorner hσ₁ hσ₂ hρ μ hx,
    mahalanobisForm_bivarCov_eq hσ₁ hσ₂ hρ (x - μ),
    mahalanobisForm_bivarCov_eq hσ₁ hσ₂ hρ x, mahalanobisForm_bivarCov_eq hσ₁ hσ₂ hρ μ]
  have hx0 : (x - μ) 0 = x 0 - μ 0 := rfl; have hx1 : (x - μ) 1 = x 1 - μ 1 := rfl
  have hinner : ⟪μ, precW σ₁ σ₂ ρ μ x⟫ =
      μ 0 * (precA σ₁ σ₂ ρ * (x 0 - μ 0) + precB σ₁ σ₂ ρ * (x 1 - μ 1)) +
        μ 1 * (precB σ₁ σ₂ ρ * (x 0 - μ 0) + precC σ₁ σ₂ ρ * (x 1 - μ 1)) := by
    simp only [precW_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bivarPrec_apply,
      Fin.isValue, one_ne_zero, ↓reduceIte]; ring
  rw [hx0, hx1, hinner]; ring

/-! ### 4. Branchwise CDF Decomposition and Measure-Level Swap Symmetry -/

/-- Interior branch contribution `I_I(t; μ) = Pr_μ{q(μ; X) ≤ t, X ∈ C_I}`. -/
def branchProbI (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
    {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchInterior}

theorem branchProbI_def : branchProbI = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
    (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
      {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchInterior} := by rfl

@[simp] theorem branchProbI_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    branchProbI σ₁ σ₂ ρ μ t = (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
      {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchInterior} := by rfl

/-- First edge branch contribution `I_{E_1}(t; μ) = Pr_μ{q(μ; X) ≤ t, X ∈ C_{E_1}}`. -/
def branchProbE1 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
    {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchEdge1 σ₁ σ₂ ρ}

theorem branchProbE1_def : branchProbE1 = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
    (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
      {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchEdge1 σ₁ σ₂ ρ} := by rfl

@[simp] theorem branchProbE1_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    branchProbE1 σ₁ σ₂ ρ μ t = (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
      {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchEdge1 σ₁ σ₂ ρ} := by rfl

/-- Second edge branch contribution `I_{E_2}(t; μ) = Pr_μ{q(μ; X) ≤ t, X ∈ C_{E_2}}`. -/
def branchProbE2 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
    {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchEdge2 σ₁ σ₂ ρ}

theorem branchProbE2_def : branchProbE2 = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
    (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
      {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchEdge2 σ₁ σ₂ ρ} := by rfl

@[simp] theorem branchProbE2_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    branchProbE2 σ₁ σ₂ ρ μ t = (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
      {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchEdge2 σ₁ σ₂ ρ} := by rfl

/-- Corner branch contribution `I_0(t; μ) = Pr_μ{q(μ; X) ≤ t, X ∈ C_0}`. -/
def branchProb0 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
    {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchCorner σ₁ σ₂ ρ}

theorem branchProb0_def : branchProb0 = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
    (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
      {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchCorner σ₁ σ₂ ρ} := by rfl

@[simp] theorem branchProb0_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    branchProb0 σ₁ σ₂ ρ μ t = (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
      {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchCorner σ₁ σ₂ ρ} := by rfl

private lemma measureReal_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (P.map f).real s = P.real (f ⁻¹' s) := by
  rw [measureReal_def, Measure.map_apply hf hs, measureReal_def]

/-- Total CDF decomposition (Eq. `eq:2bounded-total-cdf`):
`F_q(t; μ) = I_I(t; μ) + I_{E_1}(t; μ) + I_{E_2}(t; μ) + I_0(t; μ)`. -/
theorem cdf_qTwoBounded_eq_branch_sum {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cdf ((multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).map (qTwoBounded σ₁ σ₂ ρ μ)) t =
      branchProbI σ₁ σ₂ ρ μ t + branchProbE1 σ₁ σ₂ ρ μ t +
        branchProbE2 σ₁ σ₂ ρ μ t + branchProb0 σ₁ σ₂ ρ μ t := by
  let P := multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (measurable_qTwoBounded hσ₁ hσ₂ hρ μ) measurable_const
  have hcdf : cdf (P.map (qTwoBounded σ₁ σ₂ ρ μ)) t = P.real S := by
    rw [cdf_eq_real, measureReal_map P (measurable_qTwoBounded hσ₁ hσ₂ hρ μ) measurableSet_Iic]; rfl
  have hsplit : S =
      (S ∩ branchInterior) ∪ (S ∩ branchEdge1 σ₁ σ₂ ρ) ∪
        (S ∩ branchEdge2 σ₁ σ₂ ρ) ∪ (S ∩ branchCorner σ₁ σ₂ ρ) := by
    rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left,
      ← Set.inter_union_distrib_left, union_twoBoundedBranches hσ₁ hσ₂ hρ, Set.inter_univ]
  have hd1 : Disjoint (S ∩ branchInterior) (S ∩ branchEdge1 σ₁ σ₂ ρ) :=
    (disjoint_branchInterior_branchEdge1 σ₁ σ₂ ρ).mono Set.inter_subset_right
      Set.inter_subset_right
  have hd2 : Disjoint ((S ∩ branchInterior) ∪ (S ∩ branchEdge1 σ₁ σ₂ ρ))
      (S ∩ branchEdge2 σ₁ σ₂ ρ) :=
    Disjoint.union_left
      ((disjoint_branchInterior_branchEdge2 σ₁ σ₂ ρ).mono Set.inter_subset_right
        Set.inter_subset_right)
      ((disjoint_branchEdge1_branchEdge2 hσ₁ hσ₂ hρ).mono Set.inter_subset_right
        Set.inter_subset_right)
  have hd3 : Disjoint ((S ∩ branchInterior) ∪ (S ∩ branchEdge1 σ₁ σ₂ ρ) ∪
      (S ∩ branchEdge2 σ₁ σ₂ ρ)) (S ∩ branchCorner σ₁ σ₂ ρ) :=
    Disjoint.union_left
      (Disjoint.union_left
        ((disjoint_branchInterior_branchCorner hσ₁ hσ₂ hρ).mono Set.inter_subset_right
          Set.inter_subset_right)
        ((disjoint_branchEdge1_branchCorner σ₁ σ₂ ρ).mono Set.inter_subset_right
          Set.inter_subset_right))
      ((disjoint_branchEdge2_branchCorner σ₁ σ₂ ρ).mono Set.inter_subset_right
        Set.inter_subset_right)
  rw [hcdf, hsplit,
    measureReal_union hd3 (hS_meas.inter (measurableSet_branchCorner σ₁ σ₂ ρ)),
    measureReal_union hd2 (hS_meas.inter (measurableSet_branchEdge2 σ₁ σ₂ ρ)),
    measureReal_union hd1 (hS_meas.inter (measurableSet_branchEdge1 σ₁ σ₂ ρ))]
  rfl

private def swapMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma swapMat2_toEuclideanLin (x : EuclideanSpace ℝ (Fin 2)) :
    swapMat2.toEuclideanLin x = swapCoord2 x := by
  ext i; fin_cases i <;>
    simp [swapMat2, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma swapMat2_mul_bivarCov_mul_transpose (σ₁ σ₂ ρ : ℝ) :
    swapMat2 * bivarCov σ₁ σ₂ ρ * swapMat2ᵀ = bivarCov σ₂ σ₁ ρ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapMat2, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

/-- Coordinate swap transports `N₂(μ, bivarCov σ₁ σ₂ ρ)` to `N₂(swapCoord2 μ, bivarCov σ₂ σ₁ ρ)`. -/
theorem map_swapCoord2_multivariateGaussian {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) :
    (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).map swapCoord2 =
      multivariateGaussian (swapCoord2 μ) (bivarCov σ₂ σ₁ ρ) := by
  have hfn : swapCoord2 = fun x ↦ swapMat2.toEuclideanLin x + 0 :=
    funext fun x ↦ by rw [swapMat2_toEuclideanLin, add_zero]
  conv_lhs => rw [hfn]
  rw [map_affine_multivariateGaussian μ (bivarCov_posDef hσ₁ hσ₂ hρ).posSemidef swapMat2 0,
    swapMat2_mul_bivarCov_mul_transpose, swapMat2_toEuclideanLin, add_zero]

private lemma branchProb_swap_aux {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hC₂ : MeasurableSet C₂) (hswap : ∀ x, swapCoord2 x ∈ C₂ ↔ x ∈ C₁) :
    (multivariateGaussian (swapCoord2 μ) (bivarCov σ₂ σ₁ ρ)).real
        {x | qTwoBounded σ₂ σ₁ ρ (swapCoord2 μ) x ≤ t ∧ x ∈ C₂} =
      (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real
        {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ C₁} := by
  have hm : MeasurableSet {x | qTwoBounded σ₂ σ₁ ρ (swapCoord2 μ) x ≤ t ∧ x ∈ C₂} :=
    (measurableSet_le (measurable_qTwoBounded hσ₂ hσ₁ hρ (swapCoord2 μ)) measurable_const).inter hC₂
  rw [← map_swapCoord2_multivariateGaussian hσ₁ hσ₂ hρ μ,
    measureReal_map _ measurable_swapCoord2 hm]
  congr 1; ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, qTwoBounded_swap hσ₁ hσ₂ hρ, hswap]

theorem branchProbI_swap {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    branchProbI σ₂ σ₁ ρ (swapCoord2 μ) t = branchProbI σ₁ σ₂ ρ μ t :=
  branchProb_swap_aux hσ₁ hσ₂ hρ μ t measurableSet_branchInterior swapCoord2_mem_branchInterior_iff

/-- Coordinate-swap symmetry relating `branchProbE1` and `branchProbE2`. -/
theorem branchProbE1_swap {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    branchProbE1 σ₂ σ₁ ρ (swapCoord2 μ) t = branchProbE2 σ₁ σ₂ ρ μ t :=
  branchProb_swap_aux hσ₁ hσ₂ hρ μ t (measurableSet_branchEdge1 σ₂ σ₁ ρ)
    (swapCoord2_mem_branchEdge1_iff σ₁ σ₂ ρ)

/-- Coordinate-swap symmetry relating `branchProbE2` and `branchProbE1`. -/
theorem branchProbE2_swap {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    branchProbE2 σ₂ σ₁ ρ (swapCoord2 μ) t = branchProbE1 σ₁ σ₂ ρ μ t := by
  have h := branchProbE1_swap hσ₂ hσ₁ hρ (swapCoord2 μ) t
  rw [swapCoord2_involutive] at h
  exact h.symm

theorem branchProb0_swap {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    branchProb0 σ₂ σ₁ ρ (swapCoord2 μ) t = branchProb0 σ₁ σ₂ ρ μ t :=
  branchProb_swap_aux hσ₁ hσ₂ hρ μ t (measurableSet_branchCorner σ₂ σ₁ ρ)
    (swapCoord2_mem_branchCorner_iff σ₁ σ₂ ρ)

end Papers.arxiv_2610_28235
