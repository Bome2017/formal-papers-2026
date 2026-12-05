module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.AistleitnerBound
public import PaperLib.NumberTheory.Discrepancy.ChenLowerBound
public import PaperLib.NumberTheory.Discrepancy.MeasureDiscrepancy
public import PaperLib.NumberTheory.Discrepancy.SchmidtLowerBound
public import PaperLib.Probability.Permuton.Basic
public import PaperLib.Probability.Permuton.Empirical

public import Mathlib.Data.Fin.Tuple.Sort

import TauCeti.MeasureTheory.Measure.Real

/-!
# Core Definitions and Discrepancy Preliminaries for Permuton Approximation

This module formalizes the foundational definitions and discrepancy-theory preliminaries for
optimal rectangular-discrepancy approximation of permutons:

1. **Planar rectangular distance and star discrepancy (`rectDist`, `starDist`)**:
   closed-rectangle sup-distance `rectDist` and corner-anchored star discrepancy `starDist` on
   `[0, 1]^2`, bridged directly to `NumberTheory.Discrepancy.measureRectDiscrepancy` and
   `measureStarDiscrepancy`, including nonnegativity, symmetry, triangle inequality, `≤ 1` bounds,
   metric separation on permutons (`rectDist_eq_zero_iff`), and maximum attainment
   (`exists_rect_eq_rectDist`).
2. **Permutation approximation errors (`permApproxError`, `PermFamily`, `relaxedPermApproxError`)**:
   the minimax approximation error $D_n(\mu) = \min_{\pi \in \Sym(n)} d_\square(\mu, \widehat{\pi})$
   and the relaxed family $\Perm(\pi)$ and error $D_n'(\mu)$ placing rescaled copies of arbitrary
   permutons in each base square of $\pi$.
3. **Point-set measures and induced permutations (`pointConfigMeasure`, `pointMultisetMeasure`,
   `permPointConfig`, `permPointMeasure`, `IsGenericPointConfig`, `xOrderPerm`, `yOrderPerm`,
   `inducedPermOfPoints`)**: empirical point-set measures, 1-indexed permutation point sets
   $\{(i/n, \pi(i)/n) : i \in [n]\}$, generic configurations, coordinate-sorting permutations, and
   exact evaluation of the 5-point benchmark example $\pi(P) = 53124$.
4. **Discrepancy-theory preliminaries**: the $4$-factor inclusion–exclusion equivalence between
   `starDist` and `rectDist`, Halton/Hammersley upper bound `halton_starDist_le`, Schmidt lower
   bound `schmidt_starDist_ge`, Aistleitner–Bilyk–Nikolov upper bound `aistleitner_starDist_le`,
   and Chen's absolutely continuous lower bound `chen_starDist_gt`.

## Main declarations

* `Papers.«arxiv-2605.02298».unitSquare`, `Papers.«arxiv-2605.02298».unitSquareMeasure`,
  `Papers.«arxiv-2605.02298».rectDist`, `Papers.«arxiv-2605.02298».starDist`,
  `Papers.«arxiv-2605.02298».exists_rect_eq_rectDist`,
  `Papers.«arxiv-2605.02298».rectDist_eq_zero_iff`.
* `Papers.«arxiv-2605.02298».permApproxError`, `Papers.«arxiv-2605.02298».PermFamily`,
  `Papers.«arxiv-2605.02298».relaxedPermApproxError`.
* `Papers.«arxiv-2605.02298».pointConfigMeasure`,
  `Papers.«arxiv-2605.02298».pointMultisetMeasure`,
  `Papers.«arxiv-2605.02298».permPointConfig`, `Papers.«arxiv-2605.02298».permPointMeasure`,
  `Papers.«arxiv-2605.02298».IsGenericPointConfig`, `Papers.«arxiv-2605.02298».xOrderPerm`,
  `Papers.«arxiv-2605.02298».yOrderPerm`, `Papers.«arxiv-2605.02298».inducedPermOfPoints`,
  `Papers.«arxiv-2605.02298».fig3InducedPerm_eq`.
* `Papers.«arxiv-2605.02298».starDist_le_rectDist`,
  `Papers.«arxiv-2605.02298».rectDist_le_four_mul_starDist`,
  `Papers.«arxiv-2605.02298».halton_starDist_le`,
  `Papers.«arxiv-2605.02298».schmidt_starDist_ge`,
  `Papers.«arxiv-2605.02298».aistleitner_starDist_le`,
  `Papers.«arxiv-2605.02298».chen_starDist_gt`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_02298

/-! ### 1. Planar Rectangular Distance and Star Discrepancy -/

/-- The closed planar unit square `[0, 1] × [0, 1]`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_unitSquare {p : ℝ × ℝ} :
    p ∈ unitSquare ↔ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- `unitSquare` is Borel measurable. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Planar Lebesgue probability measure `λ` on `[0, 1]^2`. -/
def unitSquareMeasure : Measure (ℝ × ℝ) :=
  ProbabilityTheory.unitUniformMeasure.prod ProbabilityTheory.unitUniformMeasure

/-- Definitional unfolding of `unitSquareMeasure`. -/
theorem unitSquareMeasure_def :
    unitSquareMeasure =
      ProbabilityTheory.unitUniformMeasure.prod ProbabilityTheory.unitUniformMeasure := rfl

/-- `unitSquareMeasure` coincides with `ProbabilityTheory.Permuton.indep.toMeasure`. -/
@[simp, grind =]
theorem unitSquareMeasure_eq_indep :
    unitSquareMeasure = ProbabilityTheory.Permuton.indep.toMeasure := by
  rw [unitSquareMeasure_def, ProbabilityTheory.Permuton.indep_def]

/-- `unitSquareMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUnitSquareMeasure : IsProbabilityMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_eq_indep]
  infer_instance

/-- `unitSquareMeasure` is a permuton (`IsPermuton`). -/
theorem isPermuton_unitSquareMeasure : ProbabilityTheory.IsPermuton unitSquareMeasure := by
  rw [unitSquareMeasure_eq_indep]
  exact ProbabilityTheory.Permuton.indep.isPermuton

/-- `unitSquareMeasure` assigns zero measure to `unitSquareᶜ`. -/
theorem unitSquareMeasure_compl_unitSquare : unitSquareMeasure unitSquareᶜ = 0 :=
  isPermuton_unitSquareMeasure.measure_compl_Icc_prod_Icc

/-- Closed-rectangle distance `d_□(μ, ν) = sup_{R = [a,b] × [c,d] ⊆ [0,1]^2} |μ(R) - ν(R)|`. -/
def rectDist (μ ν : Measure (ℝ × ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
    ∃ c ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ Set.Icc (0 : ℝ) 1,
      a ≤ b ∧ c ≤ d ∧ r = |μ.real (Set.Icc a b ×ˢ Set.Icc c d) -
        ν.real (Set.Icc a b ×ˢ Set.Icc c d)|}

/-- Definitional unfolding of `rectDist`. -/
theorem rectDist_def (μ ν : Measure (ℝ × ℝ)) :
    rectDist μ ν =
      sSup {r : ℝ | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
        ∃ c ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ Set.Icc (0 : ℝ) 1,
          a ≤ b ∧ c ≤ d ∧ r = |μ.real (Set.Icc a b ×ˢ Set.Icc c d) -
            ν.real (Set.Icc a b ×ˢ Set.Icc c d)|} := rfl

/-- Corner-anchored planar star discrepancy
`d_□*(μ, ν) = sup_{x, y ∈ [0, 1]} |μ([0, x] × [0, y]) - ν([0, x] × [0, y])|`. -/
def starDist (μ ν : Measure (ℝ × ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
    r = |μ.real (Set.Icc 0 x ×ˢ Set.Icc 0 y) - ν.real (Set.Icc 0 x ×ˢ Set.Icc 0 y)|}

/-- Definitional unfolding of `starDist`. -/
theorem starDist_def (μ ν : Measure (ℝ × ℝ)) :
    starDist μ ν =
      sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
        r = |μ.real (Set.Icc 0 x ×ˢ Set.Icc 0 y) -
          ν.real (Set.Icc 0 x ×ˢ Set.Icc 0 y)|} := rfl

/-- Bridge identifying `rectDist μ ν` with `measureRectDiscrepancy` on `Fin 2 → ℝ` along
`MeasurableEquiv.finTwoArrow.symm`. -/
theorem rectDist_eq_measureRectDiscrepancy (μ ν : Measure (ℝ × ℝ)) :
    rectDist μ ν =
      NumberTheory.Discrepancy.measureRectDiscrepancy
        (μ.map MeasurableEquiv.finTwoArrow.symm)
        (ν.map MeasurableEquiv.finTwoArrow.symm) := by
  rw [rectDist_def, NumberTheory.Discrepancy.measureRectDiscrepancy_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, rfl⟩
    refine ⟨![a, c], ⟨Fin.forall_fin_two.mpr ⟨ha.1, hc.1⟩, Fin.forall_fin_two.mpr ⟨ha.2, hc.2⟩⟩,
      ![b, d], ⟨Fin.forall_fin_two.mpr ⟨hb.1, hd.1⟩, Fin.forall_fin_two.mpr ⟨hb.2, hd.2⟩⟩,
      Fin.forall_fin_two.mpr ⟨hab, hcd⟩, ?_⟩
    rw [NumberTheory.Discrepancy.map_finTwoArrow_symm_real_Icc,
      NumberTheory.Discrepancy.map_finTwoArrow_symm_real_Icc]
    simp
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨x 0, ⟨hx.1 0, hx.2 0⟩, y 0, ⟨hy.1 0, hy.2 0⟩,
      x 1, ⟨hx.1 1, hx.2 1⟩, y 1, ⟨hy.1 1, hy.2 1⟩, hxy 0, hxy 1, ?_⟩
    rw [NumberTheory.Discrepancy.map_finTwoArrow_symm_real_Icc,
      NumberTheory.Discrepancy.map_finTwoArrow_symm_real_Icc]

/-- Bridge identifying `starDist μ ν` with `measureStarDiscrepancy` on `Fin 2 → ℝ` along
`MeasurableEquiv.finTwoArrow.symm`. -/
theorem starDist_eq_measureStarDiscrepancy (μ ν : Measure (ℝ × ℝ)) :
    starDist μ ν =
      NumberTheory.Discrepancy.measureStarDiscrepancy
        (μ.map MeasurableEquiv.finTwoArrow.symm)
        (ν.map MeasurableEquiv.finTwoArrow.symm) := by
  rw [starDist_def, NumberTheory.Discrepancy.measureStarDiscrepancy_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨![x, y], ⟨Fin.forall_fin_two.mpr ⟨hx.1, hy.1⟩, Fin.forall_fin_two.mpr ⟨hx.2, hy.2⟩⟩,
      ?_⟩
    rw [NumberTheory.Discrepancy.map_finTwoArrow_symm_real_Icc,
      NumberTheory.Discrepancy.map_finTwoArrow_symm_real_Icc]
    simp
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t 0, ⟨ht.1 0, ht.2 0⟩, t 1, ⟨ht.1 1, ht.2 1⟩, ?_⟩
    rw [NumberTheory.Discrepancy.map_finTwoArrow_symm_real_Icc,
      NumberTheory.Discrepancy.map_finTwoArrow_symm_real_Icc]
    simp

/-- Nonnegativity of `rectDist`. -/
theorem rectDist_nonneg (μ ν : Measure (ℝ × ℝ)) : 0 ≤ rectDist μ ν := by
  rw [rectDist_eq_measureRectDiscrepancy]
  exact NumberTheory.Discrepancy.measureRectDiscrepancy_nonneg _ _

/-- Nonnegativity of `starDist`. -/
theorem starDist_nonneg (μ ν : Measure (ℝ × ℝ)) : 0 ≤ starDist μ ν := by
  rw [starDist_eq_measureStarDiscrepancy]
  exact NumberTheory.Discrepancy.measureStarDiscrepancy_nonneg _ _

/-- Self-distance vanishes for `rectDist`. -/
@[simp, grind =]
theorem rectDist_self (μ : Measure (ℝ × ℝ)) : rectDist μ μ = 0 := by
  rw [rectDist_eq_measureRectDiscrepancy,
    NumberTheory.Discrepancy.measureRectDiscrepancy_self]

/-- Self-distance vanishes for `starDist`. -/
@[simp, grind =]
theorem starDist_self (μ : Measure (ℝ × ℝ)) : starDist μ μ = 0 := by
  rw [starDist_eq_measureStarDiscrepancy,
    NumberTheory.Discrepancy.measureStarDiscrepancy_self]

/-- Symmetry of `rectDist`. -/
theorem rectDist_comm (μ ν : Measure (ℝ × ℝ)) : rectDist μ ν = rectDist ν μ := by
  rw [rectDist_eq_measureRectDiscrepancy, rectDist_eq_measureRectDiscrepancy,
    NumberTheory.Discrepancy.measureRectDiscrepancy_comm]

/-- Symmetry of `starDist`. -/
theorem starDist_comm (μ ν : Measure (ℝ × ℝ)) : starDist μ ν = starDist ν μ := by
  rw [starDist_eq_measureStarDiscrepancy, starDist_eq_measureStarDiscrepancy,
    NumberTheory.Discrepancy.measureStarDiscrepancy_comm]

private lemma isFiniteMeasure_map_finTwoArrow_symm (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.map MeasurableEquiv.finTwoArrow.symm) :=
  ⟨by rw [Measure.map_apply MeasurableEquiv.finTwoArrow.symm.measurable MeasurableSet.univ,
    Set.preimage_univ]; exact measure_lt_top μ _⟩

private lemma isProbabilityMeasure_map_finTwoArrow_symm (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map MeasurableEquiv.finTwoArrow.symm) :=
  ⟨by rw [Measure.map_apply MeasurableEquiv.finTwoArrow.symm.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Triangle inequality for `rectDist` on finite measures. -/
theorem rectDist_triangle (μ ν ρ : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    rectDist μ ρ ≤ rectDist μ ν + rectDist ν ρ := by
  have h1 := isFiniteMeasure_map_finTwoArrow_symm μ
  have h2 := isFiniteMeasure_map_finTwoArrow_symm ν
  have h3 := isFiniteMeasure_map_finTwoArrow_symm ρ
  simp_rw [rectDist_eq_measureRectDiscrepancy]
  exact NumberTheory.Discrepancy.measureRectDiscrepancy_triangle _ _ _

/-- Triangle inequality for `starDist` on finite measures. -/
theorem starDist_triangle (μ ν ρ : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    starDist μ ρ ≤ starDist μ ν + starDist ν ρ := by
  have h1 := isFiniteMeasure_map_finTwoArrow_symm μ
  have h2 := isFiniteMeasure_map_finTwoArrow_symm ν
  have h3 := isFiniteMeasure_map_finTwoArrow_symm ρ
  simp_rw [starDist_eq_measureStarDiscrepancy]
  exact NumberTheory.Discrepancy.measureStarDiscrepancy_triangle _ _ _

/-- For probability measures `μ` and `ν`, `rectDist μ ν ≤ 1`. -/
theorem rectDist_le_one (μ ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : rectDist μ ν ≤ 1 := by
  have h1 := isProbabilityMeasure_map_finTwoArrow_symm μ
  have h2 := isProbabilityMeasure_map_finTwoArrow_symm ν
  rw [rectDist_eq_measureRectDiscrepancy]
  exact NumberTheory.Discrepancy.measureRectDiscrepancy_le_one _ _

/-- For probability measures `μ` and `ν`, `starDist μ ν ≤ 1`. -/
theorem starDist_le_one (μ ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : starDist μ ν ≤ 1 := by
  have h1 := isProbabilityMeasure_map_finTwoArrow_symm μ
  have h2 := isProbabilityMeasure_map_finTwoArrow_symm ν
  rw [starDist_eq_measureStarDiscrepancy]
  exact NumberTheory.Discrepancy.measureStarDiscrepancy_le_one _ _

/-- Pointwise closed-rectangle discrepancy bound by `rectDist`. -/
theorem abs_measureReal_rect_sub_le_rectDist (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b c d : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hab : a ≤ b) (hcd : c ≤ d) :
    |μ.real (Set.Icc a b ×ˢ Set.Icc c d) - ν.real (Set.Icc a b ×ˢ Set.Icc c d)| ≤
      rectDist μ ν := by
  have h1 := isFiniteMeasure_map_finTwoArrow_symm μ
  have h2 := isFiniteMeasure_map_finTwoArrow_symm ν
  rw [rectDist_eq_measureRectDiscrepancy]
  exact NumberTheory.Discrepancy.abs_planar_measureReal_Icc_prod_sub_le ha hb hc hd hab hcd

/-- Pointwise anchored closed-rectangle discrepancy bound by `starDist`. -/
theorem abs_measureReal_Icc_zero_sub_le_starDist (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |μ.real (Set.Icc 0 x ×ˢ Set.Icc 0 y) - ν.real (Set.Icc 0 x ×ˢ Set.Icc 0 y)| ≤
      starDist μ ν := by
  have h1 := isFiniteMeasure_map_finTwoArrow_symm μ
  have h2 := isFiniteMeasure_map_finTwoArrow_symm ν
  rw [starDist_eq_measureStarDiscrepancy]
  let t : Fin 2 → ℝ := ![x, y]
  have ht : t ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    ⟨Fin.forall_fin_two.mpr ⟨hx.1, hy.1⟩, Fin.forall_fin_two.mpr ⟨hx.2, hy.2⟩⟩
  have h := NumberTheory.Discrepancy.abs_measureReal_Icc_zero_sub_le_measureStarDiscrepancy
    (μ.map MeasurableEquiv.finTwoArrow.symm) (ν.map MeasurableEquiv.finTwoArrow.symm) ht
  rw [NumberTheory.Discrepancy.map_finTwoArrow_symm_real_Icc,
    NumberTheory.Discrepancy.map_finTwoArrow_symm_real_Icc] at h
  simpa [t] using h

private lemma abs_permuton_rect_sub_le (μ : ProbabilityTheory.Permuton)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1)
    (hc₁ : c₁ ∈ Set.Icc (0 : ℝ) 1) (hd₁ : d₁ ∈ Set.Icc (0 : ℝ) 1)
    (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    (hc₂ : c₂ ∈ Set.Icc (0 : ℝ) 1) (hd₂ : d₂ ∈ Set.Icc (0 : ℝ) 1) :
    |μ.toMeasure.real (Set.Icc a₁ b₁ ×ˢ Set.Icc c₁ d₁) -
        μ.toMeasure.real (Set.Icc a₂ b₂ ×ˢ Set.Icc c₂ d₂)| ≤
      |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂| := by
  let R₁ := Set.Icc a₁ b₁ ×ˢ Set.Icc c₁ d₁
  let R₂ := Set.Icc a₂ b₂ ×ˢ Set.Icc c₂ d₂
  have hsymm :
      |μ.toMeasure.real R₁ - μ.toMeasure.real R₂| ≤ μ.toMeasure.real (symmDiff R₁ R₂) := by
    have h1 : μ.toMeasure.real R₁ - μ.toMeasure.real R₂ ≤ μ.toMeasure.real (R₁ \ R₂) := by
      have hsub := measureReal_mono (μ := μ.toMeasure)
        (fun x hx ↦ (em (x ∈ R₂)).elim Or.inl fun hnx ↦ Or.inr ⟨hx, hnx⟩ :
          R₁ ⊆ R₂ ∪ (R₁ \ R₂))
      have hunion := measureReal_union_le (μ := μ.toMeasure) R₂ (R₁ \ R₂)
      linarith
    have h2 : μ.toMeasure.real R₂ - μ.toMeasure.real R₁ ≤ μ.toMeasure.real (R₂ \ R₁) := by
      have hsub := measureReal_mono (μ := μ.toMeasure)
        (fun x hx ↦ (em (x ∈ R₁)).elim Or.inl fun hnx ↦ Or.inr ⟨hx, hnx⟩ :
          R₂ ⊆ R₁ ∪ (R₂ \ R₁))
      have hunion := measureReal_union_le (μ := μ.toMeasure) R₁ (R₂ \ R₁)
      linarith
    have hm_sdiff1 : μ.toMeasure.real (R₁ \ R₂) ≤ μ.toMeasure.real (symmDiff R₁ R₂) :=
      measureReal_mono Set.subset_union_left
    have hm_sdiff2 : μ.toMeasure.real (R₂ \ R₁) ≤ μ.toMeasure.real (symmDiff R₁ R₂) :=
      measureReal_mono Set.subset_union_right
    exact abs_sub_le_iff.mpr ⟨h1.trans hm_sdiff1, h2.trans hm_sdiff2⟩
  let A_lo := Set.Icc (min a₁ a₂) (max a₁ a₂) ×ˢ Set.Icc (0 : ℝ) 1
  let A_hi := Set.Icc (min b₁ b₂) (max b₁ b₂) ×ˢ Set.Icc (0 : ℝ) 1
  let B_lo := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (min c₁ c₂) (max c₁ c₂)
  let B_hi := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (min d₁ d₂) (max d₁ d₂)
  have hnull_sd : μ.toMeasure (symmDiff R₁ R₂ \ ((A_lo ∪ A_hi) ∪ (B_lo ∪ B_hi))) = 0 := by
    refine measure_mono_null (t := unitSquareᶜ) (fun p ⟨hsd, hn⟩ ↦ fun hp ↦ hn ?_)
      μ.isPermuton.measure_compl_Icc_prod_Icc
    have hx_diff : ∀ {u₁ v₁ u₂ v₂ t : ℝ},
        ((t ∈ Set.Icc u₁ v₁ ∧ t ∉ Set.Icc u₂ v₂) ∨
          (t ∈ Set.Icc u₂ v₂ ∧ t ∉ Set.Icc u₁ v₁)) →
        t ∈ Set.Icc (min u₁ u₂) (max u₁ u₂) ∪ Set.Icc (min v₁ v₂) (max v₁ v₂) := by
      intro u₁ v₁ u₂ v₂ t hxor
      rcases hxor with ⟨⟨h1, h2⟩, hnot⟩ | ⟨⟨h1, h2⟩, hnot⟩
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt | hlt
        · exact Or.inl ⟨min_le_of_left_le h1, le_max_of_le_right hlt.le⟩
        · exact Or.inr ⟨min_le_of_right_le hlt.le, le_max_of_le_left h2⟩
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt | hlt
        · exact Or.inl ⟨min_le_of_right_le h1, le_max_of_le_left hlt.le⟩
        · exact Or.inr ⟨min_le_of_left_le hlt.le, le_max_of_le_right h2⟩
    rcases hsd with ⟨⟨h1x, h1y⟩, h2⟩ | ⟨⟨h2x, h2y⟩, h1⟩
    · rw [Set.mem_prod, not_and_or] at h2
      rcases h2 with hnx | hny
      · rcases hx_diff (Or.inl ⟨h1x, hnx⟩) with hx | hx
        · exact Or.inl (Or.inl ⟨hx, hp.2⟩)
        · exact Or.inl (Or.inr ⟨hx, hp.2⟩)
      · rcases hx_diff (Or.inl ⟨h1y, hny⟩) with hy | hy
        · exact Or.inr (Or.inl ⟨hp.1, hy⟩)
        · exact Or.inr (Or.inr ⟨hp.1, hy⟩)
    · rw [Set.mem_prod, not_and_or] at h1
      rcases h1 with hnx | hny
      · rcases hx_diff (Or.inr ⟨h2x, hnx⟩) with hx | hx
        · exact Or.inl (Or.inl ⟨hx, hp.2⟩)
        · exact Or.inl (Or.inr ⟨hx, hp.2⟩)
      · rcases hx_diff (Or.inr ⟨h2y, hny⟩) with hy | hy
        · exact Or.inr (Or.inl ⟨hp.1, hy⟩)
        · exact Or.inr (Or.inr ⟨hp.1, hy⟩)
  have hmono : μ.toMeasure.real (symmDiff R₁ R₂) ≤
      μ.toMeasure.real ((A_lo ∪ A_hi) ∪ (B_lo ∪ B_hi)) := by
    have hsub := measureReal_mono (μ := μ.toMeasure)
      (fun x hx ↦ (em (x ∈ (A_lo ∪ A_hi) ∪ (B_lo ∪ B_hi))).elim Or.inl fun hnx ↦
        Or.inr ⟨hx, hnx⟩ : symmDiff R₁ R₂ ⊆
          ((A_lo ∪ A_hi) ∪ (B_lo ∪ B_hi)) ∪ (symmDiff R₁ R₂ \ ((A_lo ∪ A_hi) ∪ (B_lo ∪ B_hi))))
    have hunion := measureReal_union_le (μ := μ.toMeasure)
      ((A_lo ∪ A_hi) ∪ (B_lo ∪ B_hi)) (symmDiff R₁ R₂ \ ((A_lo ∪ A_hi) ∪ (B_lo ∪ B_hi)))
    have hzero : μ.toMeasure.real (symmDiff R₁ R₂ \ ((A_lo ∪ A_hi) ∪ (B_lo ∪ B_hi))) = 0 := by
      rw [measureReal_def, hnull_sd, ENNReal.toReal_zero]
    linarith
  have hstrip1 : μ.toMeasure.real A_lo = |a₁ - a₂| := by
    rw [μ.isPermuton.measureReal_Icc_prod_Icc_fst (le_min ha₁.1 ha₂.1) min_le_max
      (max_le ha₁.2 ha₂.2), max_sub_min_eq_abs, abs_sub_comm]
  have hstrip2 : μ.toMeasure.real A_hi = |b₁ - b₂| := by
    rw [μ.isPermuton.measureReal_Icc_prod_Icc_fst (le_min hb₁.1 hb₂.1) min_le_max
      (max_le hb₁.2 hb₂.2), max_sub_min_eq_abs, abs_sub_comm]
  have hstrip3 : μ.toMeasure.real B_lo = |c₁ - c₂| := by
    rw [μ.isPermuton.measureReal_Icc_prod_Icc_snd (le_min hc₁.1 hc₂.1) min_le_max
      (max_le hc₁.2 hc₂.2), max_sub_min_eq_abs, abs_sub_comm]
  have hstrip4 : μ.toMeasure.real B_hi = |d₁ - d₂| := by
    rw [μ.isPermuton.measureReal_Icc_prod_Icc_snd (le_min hd₁.1 hd₂.1) min_le_max
      (max_le hd₁.2 hd₂.2), max_sub_min_eq_abs, abs_sub_comm]
  calc |μ.toMeasure.real R₁ - μ.toMeasure.real R₂|
      ≤ μ.toMeasure.real (symmDiff R₁ R₂) := hsymm
    _ ≤ μ.toMeasure.real ((A_lo ∪ A_hi) ∪ (B_lo ∪ B_hi)) := hmono
    _ ≤ μ.toMeasure.real (A_lo ∪ A_hi) + μ.toMeasure.real (B_lo ∪ B_hi) :=
        measureReal_union_le _ _
    _ ≤ (μ.toMeasure.real A_lo + μ.toMeasure.real A_hi) +
          (μ.toMeasure.real B_lo + μ.toMeasure.real B_hi) :=
        add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    _ = |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂| := by
        rw [hstrip1, hstrip2, hstrip3, hstrip4]; ring

/-- **Maximum attainment for permutons**: for any two permutons `μ, ν`, there exists a closed
subrectangle `[a, b] × [c, d] ⊆ [0, 1]^2` attaining `rectDist μ.toMeasure ν.toMeasure`. -/
theorem exists_rect_eq_rectDist (μ ν : ProbabilityTheory.Permuton) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
      ∃ c ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ Set.Icc (0 : ℝ) 1,
        a ≤ b ∧ c ≤ d ∧
        |μ.toMeasure.real (Set.Icc a b ×ˢ Set.Icc c d) -
          ν.toMeasure.real (Set.Icc a b ×ˢ Set.Icc c d)| =
          rectDist μ.toMeasure ν.toMeasure := by
  let K : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | q.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.1.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      q.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      q.1.1 ≤ q.1.2 ∧ q.2.1 ≤ q.2.2}
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
    |μ.toMeasure.real (Set.Icc q.1.1 q.1.2 ×ˢ Set.Icc q.2.1 q.2.2) -
      ν.toMeasure.real (Set.Icc q.1.1 q.1.2 ×ˢ Set.Icc q.2.1 q.2.2)|
  have hK_ne : K.Nonempty :=
    ⟨((0, 0), (0, 0)), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one,
      left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one, le_rfl, le_rfl⟩⟩
  have hK_comp : IsCompact K := by
    let B : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    have hB : IsCompact B :=
      (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
    have hclosed : IsClosed
        {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.1 ≤ q.1.2 ∧ q.2.1 ≤ q.2.2} :=
      (isClosed_le (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst)).inter
        (isClosed_le (continuous_fst.comp continuous_snd)
          (continuous_snd.comp continuous_snd))
    have hK_eq : K = B ∩ {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.1 ≤ q.1.2 ∧ q.2.1 ≤ q.2.2} := by
      ext q
      simp only [K, B, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, h3, h4, h12, h34⟩ ↦ ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h12, h34⟩⟩,
        fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h12, h34⟩⟩ ↦ ⟨h1, h2, h3, h4, h12, h34⟩⟩
    rw [hK_eq]
    exact hB.inter_right hclosed
  have hf_cont : ContinuousOn f K := by
    rw [Metric.continuousOn_iff]
    intro q₁ hq₁ ε hε
    refine ⟨ε / 8, by positivity, fun q₂ hq₂ hdist ↦ ?_⟩
    have hdist' : dist q₁ q₂ < ε / 8 := dist_comm q₁ q₂ ▸ hdist
    have h1 := abs_permuton_rect_sub_le μ hq₁.1 hq₁.2.1 hq₁.2.2.1 hq₁.2.2.2.1
      hq₂.1 hq₂.2.1 hq₂.2.2.1 hq₂.2.2.2.1
    have h2 := abs_permuton_rect_sub_le ν hq₁.1 hq₁.2.1 hq₁.2.2.1 hq₁.2.2.2.1
      hq₂.1 hq₂.2.1 hq₂.2.2.1 hq₂.2.2.2.1
    have hd1 : dist q₁.1 q₂.1 < ε / 8 := by
      rw [Prod.dist_eq] at hdist'; exact (max_lt_iff.mp hdist').1
    have hd2 : dist q₁.2 q₂.2 < ε / 8 := by
      rw [Prod.dist_eq] at hdist'; exact (max_lt_iff.mp hdist').2
    have hda : |q₁.1.1 - q₂.1.1| < ε / 8 := by
      rw [Prod.dist_eq, Real.dist_eq] at hd1; exact (max_lt_iff.mp hd1).1
    have hdb : |q₁.1.2 - q₂.1.2| < ε / 8 := by
      rw [Prod.dist_eq, Real.dist_eq] at hd1; exact (max_lt_iff.mp hd1).2
    have hdc : |q₁.2.1 - q₂.2.1| < ε / 8 := by
      rw [Prod.dist_eq, Real.dist_eq] at hd2; exact (max_lt_iff.mp hd2).1
    have hdd : |q₁.2.2 - q₂.2.2| < ε / 8 := by
      rw [Prod.dist_eq, Real.dist_eq] at hd2; exact (max_lt_iff.mp hd2).2
    rw [Real.dist_eq]
    dsimp [f]
    calc abs (abs (μ.toMeasure.real (Set.Icc q₂.1.1 q₂.1.2 ×ˢ Set.Icc q₂.2.1 q₂.2.2) -
            ν.toMeasure.real (Set.Icc q₂.1.1 q₂.1.2 ×ˢ Set.Icc q₂.2.1 q₂.2.2)) -
          abs (μ.toMeasure.real (Set.Icc q₁.1.1 q₁.1.2 ×ˢ Set.Icc q₁.2.1 q₁.2.2) -
            ν.toMeasure.real (Set.Icc q₁.1.1 q₁.1.2 ×ˢ Set.Icc q₁.2.1 q₁.2.2)))
        ≤ |(μ.toMeasure.real (Set.Icc q₂.1.1 q₂.1.2 ×ˢ Set.Icc q₂.2.1 q₂.2.2) -
              ν.toMeasure.real (Set.Icc q₂.1.1 q₂.1.2 ×ˢ Set.Icc q₂.2.1 q₂.2.2)) -
            (μ.toMeasure.real (Set.Icc q₁.1.1 q₁.1.2 ×ˢ Set.Icc q₁.2.1 q₁.2.2) -
              ν.toMeasure.real (Set.Icc q₁.1.1 q₁.1.2 ×ˢ Set.Icc q₁.2.1 q₁.2.2))| :=
          abs_abs_sub_abs_le _ _
      _ ≤ |μ.toMeasure.real (Set.Icc q₁.1.1 q₁.1.2 ×ˢ Set.Icc q₁.2.1 q₁.2.2) -
              μ.toMeasure.real (Set.Icc q₂.1.1 q₂.1.2 ×ˢ Set.Icc q₂.2.1 q₂.2.2)| +
            |ν.toMeasure.real (Set.Icc q₁.1.1 q₁.1.2 ×ˢ Set.Icc q₁.2.1 q₁.2.2) -
              ν.toMeasure.real (Set.Icc q₂.1.1 q₂.1.2 ×ˢ Set.Icc q₂.2.1 q₂.2.2)| := by
          rw [show (μ.toMeasure.real (Set.Icc q₂.1.1 q₂.1.2 ×ˢ Set.Icc q₂.2.1 q₂.2.2) -
                ν.toMeasure.real (Set.Icc q₂.1.1 q₂.1.2 ×ˢ Set.Icc q₂.2.1 q₂.2.2)) -
              (μ.toMeasure.real (Set.Icc q₁.1.1 q₁.1.2 ×ˢ Set.Icc q₁.2.1 q₁.2.2) -
                ν.toMeasure.real (Set.Icc q₁.1.1 q₁.1.2 ×ˢ Set.Icc q₁.2.1 q₁.2.2)) =
              -(μ.toMeasure.real (Set.Icc q₁.1.1 q₁.1.2 ×ˢ Set.Icc q₁.2.1 q₁.2.2) -
                μ.toMeasure.real (Set.Icc q₂.1.1 q₂.1.2 ×ˢ Set.Icc q₂.2.1 q₂.2.2)) +
              (ν.toMeasure.real (Set.Icc q₁.1.1 q₁.1.2 ×ˢ Set.Icc q₁.2.1 q₁.2.2) -
                ν.toMeasure.real (Set.Icc q₂.1.1 q₂.1.2 ×ˢ Set.Icc q₂.2.1 q₂.2.2)) by ring]
          exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ < ε := by linarith
  obtain ⟨q, hqK, hq_max⟩ := hK_comp.exists_isMaxOn hK_ne hf_cont
  refine ⟨q.1.1, hqK.1, q.1.2, hqK.2.1, q.2.1, hqK.2.2.1, q.2.2, hqK.2.2.2.1,
    hqK.2.2.2.2.1, hqK.2.2.2.2.2, le_antisymm ?_ ?_⟩
  · exact abs_measureReal_rect_sub_le_rectDist μ.toMeasure ν.toMeasure
      hqK.1 hqK.2.1 hqK.2.2.1 hqK.2.2.2.1 hqK.2.2.2.2.1 hqK.2.2.2.2.2
  · rw [rectDist_def]
    refine csSup_le ⟨f q, q.1.1, hqK.1, q.1.2, hqK.2.1, q.2.1, hqK.2.2.1, q.2.2, hqK.2.2.2.1,
      hqK.2.2.2.2.1, hqK.2.2.2.2.2, rfl⟩ ?_
    rintro _ ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, rfl⟩
    have hq' : ((a, b), (c, d)) ∈ K := ⟨ha, hb, hc, hd, hab, hcd⟩
    exact hq_max hq'

/-- `rectDist` separates permutons: `rectDist μ.toMeasure ν.toMeasure = 0 ↔ μ = ν`. -/
@[simp, grind =]
theorem rectDist_eq_zero_iff (μ ν : ProbabilityTheory.Permuton) :
    rectDist μ.toMeasure ν.toMeasure = 0 ↔ μ = ν := by
  constructor
  · intro h0
    refine ProbabilityTheory.Permuton.ext (ProbabilityTheory.eq_of_jointCdf_eq fun x y ↦ ?_)
    have hclamp (ρ : ProbabilityTheory.Permuton) :
        ProbabilityTheory.jointCdf ρ.toMeasure x y =
          if x < 0 ∨ y < 0 then 0
          else ρ.toMeasure.real (Set.Icc 0 (min x 1) ×ˢ Set.Icc 0 (min y 1)) := by
      rw [ProbabilityTheory.jointCdf_def]
      split_ifs with hxy
      · rcases hxy with hx0 | hy0
        · have hnull : ρ.toMeasure (Set.Iic x ×ˢ Set.Iic y) = 0 := by
            refine measure_mono_null (t := unitSquareᶜ) (fun p hp ↦ ?_)
              ρ.isPermuton.measure_compl_Icc_prod_Icc
            intro hmem
            have hp1 : p.1 ≤ x := hp.1
            have hm1 : 0 ≤ p.1 := hmem.1.1
            linarith
          rw [measureReal_def, hnull, ENNReal.toReal_zero]
        · have hnull : ρ.toMeasure (Set.Iic x ×ˢ Set.Iic y) = 0 := by
            refine measure_mono_null (t := unitSquareᶜ) (fun p hp ↦ ?_)
              ρ.isPermuton.measure_compl_Icc_prod_Icc
            intro hmem
            have hp2 : p.2 ≤ y := hp.2
            have hm2 : 0 ≤ p.2 := hmem.2.1
            linarith
          rw [measureReal_def, hnull, ENNReal.toReal_zero]
      · push Not at hxy
        refine measureReal_congr ?_
        filter_upwards [ρ.ae_mem_Icc] with p hp
        simp only [Set.mem_prod, Set.mem_Iic, Set.mem_Icc, le_min_iff]
        exact ⟨fun ⟨hpx, hpy⟩ ↦ ⟨⟨hp.1.1, hpx, hp.1.2⟩, ⟨hp.2.1, hpy, hp.2.2⟩⟩,
          fun ⟨⟨_, hpx, _⟩, ⟨_, hpy, _⟩⟩ ↦ ⟨hpx, hpy⟩⟩
    rw [hclamp μ, hclamp ν]
    split_ifs with hxy
    · rfl
    · push Not at hxy
      have hsub : |μ.toMeasure.real (Set.Icc 0 (min x 1) ×ˢ Set.Icc 0 (min y 1)) -
          ν.toMeasure.real (Set.Icc 0 (min x 1) ×ˢ Set.Icc 0 (min y 1))| ≤
          rectDist μ.toMeasure ν.toMeasure :=
        abs_measureReal_rect_sub_le_rectDist μ.toMeasure ν.toMeasure
          (left_mem_Icc.mpr zero_le_one) ⟨le_min hxy.1 zero_le_one, min_le_right x 1⟩
          (left_mem_Icc.mpr zero_le_one) ⟨le_min hxy.2 zero_le_one, min_le_right y 1⟩
          (le_min hxy.1 zero_le_one) (le_min hxy.2 zero_le_one)
      rw [h0] at hsub
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hsub)
  · rintro rfl
    exact rectDist_self μ.toMeasure

/-! ### 2. Permutation Approximation Error `D_n(μ)` and Section 1.2 Relaxed Error `D_n'(μ)` -/

/-- Optimal rectangular-discrepancy approximation error of a permuton `μ` by permutations of
length `n` (`n ≥ 1`): `D_n(μ) = min_{π ∈ Sym(n)} d_□(μ, π̂)`. -/
def permApproxError (n : ℕ) [NeZero n] (μ : ProbabilityTheory.Permuton) : ℝ :=
  (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦
      rectDist μ.toMeasure (ProbabilityTheory.empiricalPermuton π).toMeasure).min'
    (Finset.univ_nonempty.image _)

/-- Definitional unfolding of `permApproxError`. -/
theorem permApproxError_def (n : ℕ) [NeZero n] (μ : ProbabilityTheory.Permuton) :
    permApproxError n μ =
      (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦
          rectDist μ.toMeasure (ProbabilityTheory.empiricalPermuton π).toMeasure).min'
        (Finset.univ_nonempty.image _) := rfl

/-- Upper bound on `permApproxError n μ` from any specific permutation `π : Equiv.Perm (Fin n)`. -/
theorem permApproxError_le {n : ℕ} [NeZero n] (μ : ProbabilityTheory.Permuton)
    (π : Equiv.Perm (Fin n)) :
    permApproxError n μ ≤
      rectDist μ.toMeasure (ProbabilityTheory.empiricalPermuton π).toMeasure :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ π))

/-- Attainment of `permApproxError n μ` by an optimal permutation `π : Equiv.Perm (Fin n)`. -/
theorem exists_perm_eq_permApproxError (n : ℕ) [NeZero n] (μ : ProbabilityTheory.Permuton) :
    ∃ π : Equiv.Perm (Fin n),
      rectDist μ.toMeasure (ProbabilityTheory.empiricalPermuton π).toMeasure =
        permApproxError n μ := by
  have hmem := Finset.min'_mem (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦
      rectDist μ.toMeasure (ProbabilityTheory.empiricalPermuton π).toMeasure)
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hmem with ⟨π, _, hπ⟩
  exact ⟨π, hπ⟩

/-- Nonnegativity of `permApproxError`. -/
theorem permApproxError_nonneg (n : ℕ) [NeZero n] (μ : ProbabilityTheory.Permuton) :
    0 ≤ permApproxError n μ := by
  obtain ⟨π, hπ⟩ := exists_perm_eq_permApproxError n μ
  rw [← hπ]
  exact rectDist_nonneg _ _

/-- Universal upper bound `permApproxError n μ ≤ 1`. -/
theorem permApproxError_le_one (n : ℕ) [NeZero n] (μ : ProbabilityTheory.Permuton) :
    permApproxError n μ ≤ 1 :=
  (permApproxError_le μ (1 : Equiv.Perm (Fin n))).trans (rectDist_le_one _ _)

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private def cellMap (n : ℕ) (i j : Fin n) (p : ℝ × ℝ) : ℝ × ℝ :=
  (((i : ℝ) + p.1) / (n : ℝ), ((j : ℝ) + p.2) / (n : ℝ))

/-- Rescaled permuton measure obtained by placing copies of `ν i` into the base squares
`(i, π i)` of `π : Equiv.Perm (Fin n)` with weight `(n : ℝ)⁻¹`. -/
def rescaledPermMeasure {n : ℕ} (π : Equiv.Perm (Fin n))
    (ν : Fin n → ProbabilityTheory.Permuton) : Measure (ℝ × ℝ) :=
  ∑ i : Fin n,
    ENNReal.ofReal (n : ℝ)⁻¹ •
      (ν i).toMeasure.map (fun p : ℝ × ℝ ↦
        (((i : ℝ) + p.1) / (n : ℝ), (((π i : ℕ) : ℝ) + p.2) / (n : ℝ)))

/-- Definitional unfolding of `rescaledPermMeasure`. -/
theorem rescaledPermMeasure_def {n : ℕ} (π : Equiv.Perm (Fin n))
    (ν : Fin n → ProbabilityTheory.Permuton) :
    rescaledPermMeasure π ν =
      ∑ i : Fin n,
        ENNReal.ofReal (n : ℝ)⁻¹ •
          (ν i).toMeasure.map (fun p : ℝ × ℝ ↦
            (((i : ℝ) + p.1) / (n : ℝ), (((π i : ℕ) : ℝ) + p.2) / (n : ℝ))) := rfl

private lemma sum_cellCoord_unitUniformMeasure (n : ℕ) [NeZero n] :
    (∑ i : Fin n,
      ENNReal.ofReal (n : ℝ)⁻¹ •
        ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ))) =
      ProbabilityTheory.unitUniformMeasure := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let μ := ∑ i : Fin n,
    ENNReal.ofReal (n : ℝ)⁻¹ •
      ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ))
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [finset_sum_measure_apply]
    have hterm : ∀ i : Fin n,
        (ENNReal.ofReal (n : ℝ)⁻¹ •
          ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)))
          Set.univ = ENNReal.ofReal (n : ℝ)⁻¹ := fun i ↦ by
      rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ,
        Set.preimage_univ, measure_univ, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hn_pos.le, mul_inv_cancel₀ hm_ne,
      ENNReal.ofReal_one]⟩
  refine Measure.ext_of_Iic μ ProbabilityTheory.unitUniformMeasure fun x ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  rw [measureReal_def, finset_sum_measure_apply]
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (ENNReal.ofReal (n : ℝ)⁻¹ •
        ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)))
        (Set.Iic x) ≠ ⊤ := fun i _ ↦ by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
        (by
          rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]
          exact ENNReal.one_lt_top)).ne
  rw [ENNReal.toReal_sum hfin, ProbabilityTheory.measureReal_Iic_unitUniformMeasure]
  have hterm : ∀ i : Fin n,
      ((ENNReal.ofReal (n : ℝ)⁻¹ •
        ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)))
        (Set.Iic x)).toReal =
        (n : ℝ)⁻¹ * (ProbabilityTheory.cellCoverage n i (Set.projIcc 0 1 zero_le_one x) : ℝ) :=
    fun i ↦ by
      rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        Measure.map_apply (by fun_prop) measurableSet_Iic]
      have hpre : (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)) ⁻¹' Set.Iic x =
          Set.Iic ((n : ℝ) * x - (i : ℝ)) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Iic, div_le_iff₀ hn_pos]
        constructor <;> intro h <;> linarith
      rw [hpre, ← measureReal_def, ProbabilityTheory.measureReal_Iic_unitUniformMeasure,
        ProbabilityTheory.coe_cellCoverage]
      congr 1
      rcases le_or_gt x 0 with hx0 | hx0
      · rw [Set.projIcc_of_le_left zero_le_one hx0]
        change max 0 (min ((n : ℝ) * x - (i : ℝ)) 1) =
          (Set.projIcc 0 1 zero_le_one ((n : ℝ) * (0 : ℝ) - (i : ℝ)) : ℝ)
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
        have hnx : (n : ℝ) * x - (i : ℝ) ≤ 0 := by nlinarith
        rw [min_eq_left (hnx.trans zero_le_one), max_eq_left hnx,
          Set.projIcc_of_le_left zero_le_one (by linarith)]
      · rcases le_or_gt x 1 with hx1 | hx1
        · rw [Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1⟩]
          change max 0 (min ((n : ℝ) * x - i) 1) =
            (Set.projIcc 0 1 zero_le_one ((n : ℝ) * x - i) : ℝ)
          rw [Set.coe_projIcc, min_comm]
        · rw [Set.projIcc_of_right_le zero_le_one hx1.le]
          change max 0 (min ((n : ℝ) * x - (i : ℝ)) 1) =
            (Set.projIcc 0 1 zero_le_one ((n : ℝ) * (1 : ℝ) - (i : ℝ)) : ℝ)
          have hi_lt : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
          have h1 : 1 ≤ (n : ℝ) - (i : ℝ) := by linarith
          have hnx : 1 ≤ (n : ℝ) * x - (i : ℝ) := by nlinarith
          rw [min_eq_right hnx, max_eq_right zero_le_one,
            Set.projIcc_of_right_le zero_le_one (by linarith)]
  simp_rw [hterm, ← Finset.mul_sum, ProbabilityTheory.inv_mul_sum_cellCoverage, Set.coe_projIcc,
    min_comm]

/-- Every rescaled permuton measure `rescaledPermMeasure π ν` is a permuton (`IsPermuton`). -/
theorem isPermuton_rescaledPermMeasure {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n))
    (ν : Fin n → ProbabilityTheory.Permuton) :
    ProbabilityTheory.IsPermuton (rescaledPermMeasure π ν) := by
  rw [ProbabilityTheory.isPermuton_iff]
  have hfst : (rescaledPermMeasure π ν).fst =
      ∑ i : Fin n,
        ENNReal.ofReal (n : ℝ)⁻¹ •
          ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)) := by
    ext s hs
    rw [Measure.fst, Measure.map_apply measurable_fst hs, rescaledPermMeasure_def,
      finset_sum_measure_apply, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (by fun_prop) (hs.preimage measurable_fst),
      Measure.map_apply (by fun_prop) hs]
    congr 1
    have hpre : (fun p : ℝ × ℝ ↦
        (((i : ℝ) + p.1) / (n : ℝ), (((π i : ℕ) : ℝ) + p.2) / (n : ℝ))) ⁻¹' (Prod.fst ⁻¹' s) =
        Prod.fst ⁻¹' ((fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)) ⁻¹' s) := by
      ext p; rfl
    rw [hpre, ← Measure.map_apply measurable_fst (hs.preimage (by fun_prop))]
    change (ν i).toMeasure.fst ((fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)) ⁻¹' s) = _
    rw [(ν i).fst_toMeasure]
  have hsnd : (rescaledPermMeasure π ν).snd =
      ∑ i : Fin n,
        ENNReal.ofReal (n : ℝ)⁻¹ •
          ProbabilityTheory.unitUniformMeasure.map
            (fun u : ℝ ↦ (((π i : ℕ) : ℝ) + u) / (n : ℝ)) := by
    ext s hs
    rw [Measure.snd, Measure.map_apply measurable_snd hs, rescaledPermMeasure_def,
      finset_sum_measure_apply, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (by fun_prop) (hs.preimage measurable_snd),
      Measure.map_apply (by fun_prop) hs]
    congr 1
    have hpre : (fun p : ℝ × ℝ ↦
        (((i : ℝ) + p.1) / (n : ℝ), (((π i : ℕ) : ℝ) + p.2) / (n : ℝ))) ⁻¹' (Prod.snd ⁻¹' s) =
        Prod.snd ⁻¹' ((fun u : ℝ ↦ (((π i : ℕ) : ℝ) + u) / (n : ℝ)) ⁻¹' s) := by
      ext p; rfl
    rw [hpre, ← Measure.map_apply measurable_snd (hs.preimage (by fun_prop))]
    change (ν i).toMeasure.snd ((fun u : ℝ ↦ (((π i : ℕ) : ℝ) + u) / (n : ℝ)) ⁻¹' s) = _
    rw [(ν i).snd_toMeasure]
  rw [hfst, hsnd, sum_cellCoord_unitUniformMeasure,
    Equiv.sum_comp π (fun j : Fin n ↦
      ENNReal.ofReal (n : ℝ)⁻¹ •
        ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((j : ℝ) + u) / (n : ℝ))),
    sum_cellCoord_unitUniformMeasure]
  exact ⟨rfl, rfl⟩

/-- Bundled rescaled permuton associated with `π : Equiv.Perm (Fin n)` and local permutons `ν`. -/
def rescaledPermuton {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n))
    (ν : Fin n → ProbabilityTheory.Permuton) : ProbabilityTheory.Permuton where
  toMeasure := rescaledPermMeasure π ν
  isPermuton' := isPermuton_rescaledPermMeasure π ν

/-- Definitional unfolding of `rescaledPermuton`. -/
@[simp, grind =]
theorem toMeasure_rescaledPermuton {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n))
    (ν : Fin n → ProbabilityTheory.Permuton) :
    (rescaledPermuton π ν).toMeasure = rescaledPermMeasure π ν := rfl

/-- Section 1.2 family `Perm(π)` of permutons formed by placing `(n : ℝ)⁻¹`-weighted affine copies
of arbitrary permutons `ν : Fin n → Permuton` into the `n` base squares of `π`. -/
def PermFamily {n : ℕ} (π : Equiv.Perm (Fin n)) : Set ProbabilityTheory.Permuton :=
  {μ : ProbabilityTheory.Permuton |
    ∃ ν : Fin n → ProbabilityTheory.Permuton, μ.toMeasure = rescaledPermMeasure π ν}

/-- Definitional unfolding of `PermFamily`. -/
theorem permFamily_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    PermFamily π =
      {μ : ProbabilityTheory.Permuton |
        ∃ ν : Fin n → ProbabilityTheory.Permuton, μ.toMeasure = rescaledPermMeasure π ν} := rfl

/-- Membership characterization for `PermFamily`. -/
@[simp, grind =]
theorem mem_permFamily {n : ℕ} {π : Equiv.Perm (Fin n)}
    {μ : ProbabilityTheory.Permuton} :
    μ ∈ PermFamily π ↔
      ∃ ν : Fin n → ProbabilityTheory.Permuton, μ.toMeasure = rescaledPermMeasure π ν := Iff.rfl

/-- Every `rescaledPermuton π ν` belongs to `PermFamily π`. -/
theorem rescaledPermuton_mem_permFamily {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n))
    (ν : Fin n → ProbabilityTheory.Permuton) :
    rescaledPermuton π ν ∈ PermFamily π := ⟨ν, rfl⟩

private lemma map_cellMap_prod_unitUniform {n : ℕ} [NeZero n] (i j : Fin n) :
    ENNReal.ofReal (n : ℝ)⁻¹ •
      (ProbabilityTheory.unitUniformMeasure.prod ProbabilityTheory.unitUniformMeasure).map
        (cellMap n i j) =
      ENNReal.ofReal (n : ℝ) • volume.restrict (ProbabilityTheory.empiricalCell n i j) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hcell_eq : cellMap n i j =
      Prod.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)) (fun v : ℝ ↦ ((j : ℝ) + v) / (n : ℝ)) := rfl
  have hmap1 : ∀ k : Fin n,
      ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((k : ℝ) + u) / (n : ℝ)) =
        ENNReal.ofReal (n : ℝ) •
          volume.restrict (Set.Icc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))) := by
    intro k
    have hinv : (fun u : ℝ ↦ ((k : ℝ) + u) / (n : ℝ)) =
        fun u ↦ (n : ℝ)⁻¹ * u + (k : ℝ) / (n : ℝ) := by
      ext u; field_simp [hm_ne]; ring
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, ProbabilityTheory.unitUniformMeasure_def,
      Measure.restrict_apply (hs.preimage (by fun_prop)), smul_apply, smul_eq_mul,
      Measure.restrict_apply hs]
    have hpre : (fun u : ℝ ↦ ((k : ℝ) + u) / (n : ℝ)) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
        (fun u : ℝ ↦ ((k : ℝ) + u) / (n : ℝ)) ⁻¹'
          (s ∩ Set.Icc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, and_congr_right_iff]
      intro _
      rw [le_div_iff₀ hn_pos, div_le_iff₀ hn_pos]
      constructor
      · intro ⟨h0, h1⟩
        exact ⟨by nlinarith [div_mul_cancel₀ (k : ℝ) hm_ne],
          by nlinarith [div_mul_cancel₀ ((k : ℝ) + 1) hm_ne]⟩
      · intro ⟨h0, h1⟩
        rw [div_mul_cancel₀ _ hm_ne] at h0 h1
        exact ⟨by linarith, by linarith⟩
    rw [hpre, ← Measure.map_apply (by fun_prop) (hs.inter measurableSet_Icc), hinv,
      TauCeti.map_volume_mul_add (inv_ne_zero hm_ne) ((k : ℝ) / (n : ℝ)), inv_inv,
      abs_of_pos hn_pos, smul_apply, smul_eq_mul]
  rw [hcell_eq, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hmap1 i, hmap1 j,
    Measure.prod_smul_left, Measure.prod_smul_right,
    ProbabilityTheory.empiricalCell_def,
    Measure.prod_restrict (Set.Icc ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ)))
      (Set.Icc ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ))),
    ← Measure.volume_eq_prod, smul_smul, smul_smul, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp [hm_ne]

/-- The standard empirical permuton `empiricalPermuton π` belongs to `PermFamily π`, realized by
taking every local permuton to be `Permuton.indep`. -/
theorem empiricalPermuton_mem_permFamily {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    ProbabilityTheory.empiricalPermuton π ∈ PermFamily π := by
  refine ⟨fun _ ↦ ProbabilityTheory.Permuton.indep, ?_⟩
  rw [ProbabilityTheory.toMeasure_empiricalPermuton,
    ProbabilityTheory.empiricalPermutonMeasure_def, rescaledPermMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.Permuton.indep_def]
  exact (map_cellMap_prod_unitUniform i (π i)).symm

private lemma rescaledPermMeasure_refl_id (n : ℕ) [NeZero n] :
    rescaledPermMeasure (Equiv.refl (Fin n)) (fun _ ↦ ProbabilityTheory.Permuton.id) =
      ProbabilityTheory.Permuton.id.toMeasure := by
  rw [rescaledPermMeasure_def, ProbabilityTheory.Permuton.id_def]
  have hterm : ∀ i : Fin n,
      ENNReal.ofReal (n : ℝ)⁻¹ •
        (ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ (u, u))).map
          (fun p : ℝ × ℝ ↦
            (((i : ℝ) + p.1) / (n : ℝ), (((Equiv.refl (Fin n) i : ℕ) : ℝ) + p.2) / (n : ℝ))) =
        (ENNReal.ofReal (n : ℝ)⁻¹ •
          ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ))).map
            (fun x : ℝ ↦ (x, x)) := fun i ↦ by
    have hm1 : Measurable (fun u : ℝ ↦ (u, u)) := by fun_prop
    have hm2 : Measurable (fun p : ℝ × ℝ ↦
        (((i : ℝ) + p.1) / (n : ℝ), (((Equiv.refl (Fin n) i : ℕ) : ℝ) + p.2) / (n : ℝ))) := by
      fun_prop
    have hm3 : Measurable (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)) := by fun_prop
    have hm4 : Measurable (fun x : ℝ ↦ (x, x)) := by fun_prop
    ext s hs
    rw [smul_apply, Measure.map_apply hm2 hs, Measure.map_apply hm1 (hs.preimage hm2),
      Measure.map_apply hm4 hs, smul_apply, Measure.map_apply hm3 (hs.preimage hm4)]
    rfl
  ext s hs
  rw [finset_sum_measure_apply, Finset.sum_congr rfl (fun i _ ↦ congrArg (fun m ↦ m s) (hterm i)),
    Measure.map_apply (by fun_prop) hs]
  have hsum := sum_cellCoord_unitUniformMeasure n
  have hterm_app : ∀ i : Fin n,
      ((ENNReal.ofReal (n : ℝ)⁻¹ •
        ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ))).map
          (fun x : ℝ ↦ (x, x))) s =
        (ENNReal.ofReal (n : ℝ)⁻¹ •
          ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)))
          ((fun x : ℝ ↦ (x, x)) ⁻¹' s) := fun i ↦
    Measure.map_apply (by fun_prop) hs
  simp_rw [hterm_app, ← finset_sum_measure_apply, hsum]

/-- `Permuton.id` belongs to `PermFamily (Equiv.refl (Fin n))` for every `n ≥ 1`. -/
theorem id_mem_permFamily_refl (n : ℕ) [NeZero n] :
    ProbabilityTheory.Permuton.id ∈ PermFamily (Equiv.refl (Fin n)) :=
  ⟨fun _ ↦ ProbabilityTheory.Permuton.id, (rescaledPermMeasure_refl_id n).symm⟩

private lemma rescaledPermMeasure_revPerm_antiId (n : ℕ) [NeZero n] :
    rescaledPermMeasure (Fin.revPerm : Equiv.Perm (Fin n))
        (fun _ ↦ ProbabilityTheory.Permuton.antiId) =
      ProbabilityTheory.Permuton.antiId.toMeasure := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [rescaledPermMeasure_def, ProbabilityTheory.Permuton.antiId_def]
  have hterm : ∀ i : Fin n,
      ENNReal.ofReal (n : ℝ)⁻¹ •
        (ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ (u, 1 - u))).map
          (fun p : ℝ × ℝ ↦
            (((i : ℝ) + p.1) / (n : ℝ), (((Fin.revPerm i : ℕ) : ℝ) + p.2) / (n : ℝ))) =
        (ENNReal.ofReal (n : ℝ)⁻¹ •
          ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ))).map
            (fun x : ℝ ↦ (x, 1 - x)) := fun i ↦ by
    have hi_le : (i : ℕ) + 1 ≤ n := Nat.succ_le_of_lt i.isLt
    have hrev : ((Fin.revPerm i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) - 1 := by
      change ((i.rev : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) - 1
      rw [Fin.val_rev, Nat.cast_sub hi_le, Nat.cast_add, Nat.cast_one]
      ring
    have hm1 : Measurable (fun u : ℝ ↦ (u, 1 - u)) := by fun_prop
    have hm2 : Measurable (fun p : ℝ × ℝ ↦
        (((i : ℝ) + p.1) / (n : ℝ), (((Fin.revPerm i : ℕ) : ℝ) + p.2) / (n : ℝ))) := by
      fun_prop
    have hm3 : Measurable (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)) := by fun_prop
    have hm4 : Measurable (fun x : ℝ ↦ (x, 1 - x)) := by fun_prop
    have hfun : (fun p : ℝ × ℝ ↦
        (((i : ℝ) + p.1) / (n : ℝ), (((Fin.revPerm i : ℕ) : ℝ) + p.2) / (n : ℝ))) ∘
        (fun u : ℝ ↦ (u, 1 - u)) =
        (fun x : ℝ ↦ (x, 1 - x)) ∘ (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)) := by
      ext u
      · rfl
      · simp only [Function.comp_apply]
        rw [hrev]
        field_simp [hm_ne]
        ring
    ext s hs
    rw [smul_apply, Measure.map_apply hm2 hs, Measure.map_apply hm1 (hs.preimage hm2),
      Measure.map_apply hm4 hs, smul_apply, Measure.map_apply hm3 (hs.preimage hm4)]
    have hpre : (fun u : ℝ ↦ (u, 1 - u)) ⁻¹'
          ((fun p : ℝ × ℝ ↦
            (((i : ℝ) + p.1) / (n : ℝ), (((Fin.revPerm i : ℕ) : ℝ) + p.2) / (n : ℝ))) ⁻¹' s) =
        (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)) ⁻¹' ((fun x : ℝ ↦ (x, 1 - x)) ⁻¹' s) := by
      rw [← Set.preimage_comp, ← Set.preimage_comp, hfun]
    rw [hpre]
  ext s hs
  rw [finset_sum_measure_apply, Finset.sum_congr rfl (fun i _ ↦ congrArg (fun m ↦ m s) (hterm i)),
    Measure.map_apply (by fun_prop) hs]
  have hsum := sum_cellCoord_unitUniformMeasure n
  have hterm_app : ∀ i : Fin n,
      ((ENNReal.ofReal (n : ℝ)⁻¹ •
        ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ))).map
          (fun x : ℝ ↦ (x, 1 - x))) s =
        (ENNReal.ofReal (n : ℝ)⁻¹ •
          ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ ((i : ℝ) + u) / (n : ℝ)))
          ((fun x : ℝ ↦ (x, 1 - x)) ⁻¹' s) := fun i ↦
    Measure.map_apply (by fun_prop) hs
  simp_rw [hterm_app, ← finset_sum_measure_apply, hsum]

/-- `Permuton.antiId` belongs to `PermFamily Fin.revPerm` for every `n ≥ 1`. -/
theorem antiId_mem_permFamily_revPerm (n : ℕ) [NeZero n] :
    ProbabilityTheory.Permuton.antiId ∈ PermFamily (Fin.revPerm : Equiv.Perm (Fin n)) :=
  ⟨fun _ ↦ ProbabilityTheory.Permuton.antiId, (rescaledPermMeasure_revPerm_antiId n).symm⟩

/-- Section 1.2 relaxed approximation error
`D_n'(μ) = min_{π ∈ Sym(n)} inf_{ν ∈ Perm(π)} d_□(μ, ν)`. -/
def relaxedPermApproxError (n : ℕ) (μ : ProbabilityTheory.Permuton) : ℝ :=
  (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦
      sInf ((fun ν : ProbabilityTheory.Permuton ↦ rectDist μ.toMeasure ν.toMeasure) ''
        PermFamily π)).min' (Finset.univ_nonempty.image _)

/-- Definitional unfolding of `relaxedPermApproxError`. -/
theorem relaxedPermApproxError_def (n : ℕ) (μ : ProbabilityTheory.Permuton) :
    relaxedPermApproxError n μ =
      (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦
          sInf ((fun ν : ProbabilityTheory.Permuton ↦ rectDist μ.toMeasure ν.toMeasure) ''
            PermFamily π)).min' (Finset.univ_nonempty.image _) := rfl

/-- Nonnegativity of `relaxedPermApproxError`. -/
theorem relaxedPermApproxError_nonneg (n : ℕ) (μ : ProbabilityTheory.Permuton) :
    0 ≤ relaxedPermApproxError n μ := by
  rw [relaxedPermApproxError_def]
  refine Finset.le_min' _ _ _ ?_
  rintro _ hmem
  rcases Finset.mem_image.mp hmem with ⟨π, _, rfl⟩
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ν, _, rfl⟩
  exact rectDist_nonneg _ _

/-- `relaxedPermApproxError n μ ≤ rectDist μ.toMeasure ν.toMeasure` for any `ν ∈ PermFamily π`. -/
theorem relaxedPermApproxError_le_of_mem {n : ℕ} (μ : ProbabilityTheory.Permuton)
    {π : Equiv.Perm (Fin n)} {ν : ProbabilityTheory.Permuton} (hν : ν ∈ PermFamily π) :
    relaxedPermApproxError n μ ≤ rectDist μ.toMeasure ν.toMeasure := by
  have hmin : relaxedPermApproxError n μ ≤
      sInf ((fun ρ : ProbabilityTheory.Permuton ↦ rectDist μ.toMeasure ρ.toMeasure) ''
        PermFamily π) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ π))
  have hbdd : BddBelow
      ((fun ρ : ProbabilityTheory.Permuton ↦ rectDist μ.toMeasure ρ.toMeasure) ''
        PermFamily π) :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ rectDist_nonneg _ _⟩
  exact hmin.trans (csInf_le hbdd ⟨ν, hν, rfl⟩)

/-- `relaxedPermApproxError n μ ≤ permApproxError n μ`. -/
theorem relaxedPermApproxError_le_permApproxError (n : ℕ) [NeZero n]
    (μ : ProbabilityTheory.Permuton) :
    relaxedPermApproxError n μ ≤ permApproxError n μ := by
  obtain ⟨π, hπ⟩ := exists_perm_eq_permApproxError n μ
  rw [← hπ]
  exact relaxedPermApproxError_le_of_mem μ (empiricalPermuton_mem_permFamily π)

/-- `relaxedPermApproxError n Permuton.id = 0` for every `n ≥ 1`. -/
@[simp]
theorem relaxedPermApproxError_id (n : ℕ) [NeZero n] :
    relaxedPermApproxError n ProbabilityTheory.Permuton.id = 0 := by
  refine le_antisymm ?_ (relaxedPermApproxError_nonneg n _)
  calc relaxedPermApproxError n ProbabilityTheory.Permuton.id
      ≤ rectDist ProbabilityTheory.Permuton.id.toMeasure ProbabilityTheory.Permuton.id.toMeasure :=
        relaxedPermApproxError_le_of_mem _ (id_mem_permFamily_refl n)
    _ = 0 := rectDist_self _

/-- `relaxedPermApproxError n Permuton.antiId = 0` for every `n ≥ 1`. -/
@[simp]
theorem relaxedPermApproxError_antiId (n : ℕ) [NeZero n] :
    relaxedPermApproxError n ProbabilityTheory.Permuton.antiId = 0 := by
  refine le_antisymm ?_ (relaxedPermApproxError_nonneg n _)
  calc relaxedPermApproxError n ProbabilityTheory.Permuton.antiId
      ≤ rectDist ProbabilityTheory.Permuton.antiId.toMeasure
          ProbabilityTheory.Permuton.antiId.toMeasure :=
        relaxedPermApproxError_le_of_mem _ (antiId_mem_permFamily_revPerm n)
    _ = 0 := rectDist_self _

/-! ### 3. Point Multisets, Permutation Point Measures, and Induced Permutations -/

/-- Normalized empirical point-configuration measure `μ_P = (1/|P|) ∑ δ_p` for `P : Fin n → ℝ × ℝ`.
-/
def pointConfigMeasure {n : ℕ} (P : Fin n → ℝ × ℝ) : Measure (ℝ × ℝ) :=
  NumberTheory.Discrepancy.empiricalPointMeasure P

/-- Definitional unfolding of `pointConfigMeasure`. -/
theorem pointConfigMeasure_def {n : ℕ} (P : Fin n → ℝ × ℝ) :
    pointConfigMeasure P = NumberTheory.Discrepancy.empiricalPointMeasure P := rfl

/-- `pointConfigMeasure P` is a probability measure whenever `n ≠ 0`. -/
instance instIsProbabilityMeasurePointConfigMeasure {n : ℕ} [NeZero n] (P : Fin n → ℝ × ℝ) :
    IsProbabilityMeasure (pointConfigMeasure P) :=
  NumberTheory.Discrepancy.instIsProbabilityMeasureEmpiricalPointMeasure P

/-- Evaluation of `pointConfigMeasure P` on a measurable set `s`. -/
@[simp, grind =]
theorem pointConfigMeasure_real_apply {n : ℕ} (P : Fin n → ℝ × ℝ)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    [DecidablePred fun k : Fin n ↦ P k ∈ s] :
    (pointConfigMeasure P).real s =
      ((Finset.univ.filter fun k ↦ P k ∈ s).card : ℝ) / (n : ℝ) :=
  NumberTheory.Discrepancy.empiricalPointMeasure_real_apply P hs

/-- Normalized empirical measure `μ_P = (1/|P|) ∑_{p ∈ P} δ_p` for a finite multiset
`P : Multiset (ℝ × ℝ)`. -/
def pointMultisetMeasure (P : Multiset (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (P.card : ℝ≥0∞)⁻¹ • (P.map Measure.dirac).sum

/-- Definitional unfolding of `pointMultisetMeasure`. -/
theorem pointMultisetMeasure_def (P : Multiset (ℝ × ℝ)) :
    pointMultisetMeasure P = (P.card : ℝ≥0∞)⁻¹ • (P.map Measure.dirac).sum := rfl

/-- Exact identification between `pointMultisetMeasure (List.ofFn P)` and
`pointConfigMeasure P`. -/
@[simp, grind =]
theorem pointMultisetMeasure_ofFn {n : ℕ} (P : Fin n → ℝ × ℝ) :
    pointMultisetMeasure (List.ofFn P : Multiset (ℝ × ℝ)) = pointConfigMeasure P := by
  rw [pointMultisetMeasure_def, pointConfigMeasure_def,
    NumberTheory.Discrepancy.empiricalPointMeasure_def]
  change ((List.ofFn P).length : ℝ≥0∞)⁻¹ • ((List.ofFn P).map Measure.dirac).sum = _
  rw [List.length_ofFn, List.map_ofFn, Fin.sum_univ_def]
  congr 1
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 ↦ ?_)
  simp

/-- 1-indexed permutation point configuration `{(i/n, π(i)/n) : i ∈ [n]}` in `[0, 1]^2`. -/
def permPointConfig {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℝ × ℝ :=
  (((i : ℝ) + 1) / (n : ℝ), (((π i : ℕ) : ℝ) + 1) / (n : ℝ))

/-- Definitional unfolding of `permPointConfig`. -/
theorem permPointConfig_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    permPointConfig π i =
      (((i : ℝ) + 1) / (n : ℝ), (((π i : ℕ) : ℝ) + 1) / (n : ℝ)) := rfl

/-- Every point of `permPointConfig π` lies in `unitSquare` for `n ≥ 1`. -/
theorem permPointConfig_mem_unitSquare {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) (i : Fin n) :
    permPointConfig π i ∈ unitSquare := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hi_le : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hpi_le : ((π i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (π i).isLt
  refine ⟨⟨div_nonneg (by positivity) hn_pos.le, (div_le_one hn_pos).mpr hi_le⟩,
    ⟨div_nonneg (by positivity) hn_pos.le, (div_le_one hn_pos).mpr hpi_le⟩⟩

/-- Normalized empirical measure `μ_π` supported on `{(i/n, π(i)/n) : i ∈ [n]}`. -/
def permPointMeasure {n : ℕ} (π : Equiv.Perm (Fin n)) : Measure (ℝ × ℝ) :=
  pointConfigMeasure (permPointConfig π)

/-- Definitional unfolding of `permPointMeasure`. -/
theorem permPointMeasure_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permPointMeasure π = pointConfigMeasure (permPointConfig π) := rfl

/-- `permPointMeasure π` is a probability measure whenever `n ≠ 0`. -/
instance instIsProbabilityMeasurePermPointMeasure {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    IsProbabilityMeasure (permPointMeasure π) := by
  rw [permPointMeasure_def]
  infer_instance

/-- `permPointMeasure π` assigns zero measure to `unitSquareᶜ`. -/
@[simp]
theorem permPointMeasure_compl_unitSquare {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    permPointMeasure π unitSquareᶜ = 0 :=
  NumberTheory.Discrepancy.empiricalPointMeasure_compl_eq_zero measurableSet_unitSquare
    (permPointConfig_mem_unitSquare π)

/-- A finite point configuration `P : Fin n → ℝ × ℝ` is **generic** when both its first and
second coordinates are pairwise distinct. -/
def IsGenericPointConfig {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective (fun i ↦ (P i).1) ∧ Function.Injective (fun i ↦ (P i).2)

/-- Definitional unfolding of `IsGenericPointConfig`. -/
theorem isGenericPointConfig_def {n : ℕ} (P : Fin n → ℝ × ℝ) :
    IsGenericPointConfig P ↔
      Function.Injective (fun i ↦ (P i).1) ∧ Function.Injective (fun i ↦ (P i).2) := Iff.rfl

/-- Bridge to `ProbabilityTheory.IsDistinctCoords`. -/
theorem isGenericPointConfig_iff_isDistinctCoords {n : ℕ} (P : Fin n → ℝ × ℝ) :
    IsGenericPointConfig P ↔ ProbabilityTheory.IsDistinctCoords P := by
  rw [isGenericPointConfig_def, ProbabilityTheory.isDistinctCoords_def]

/-- Permutation sorting `Fin n` stably by nondecreasing first coordinate `(P i).1`. -/
def xOrderPerm {n : ℕ} (P : Fin n → ℝ × ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i ↦ (P i).1)

/-- Definitional unfolding of `xOrderPerm`. -/
theorem xOrderPerm_def {n : ℕ} (P : Fin n → ℝ × ℝ) :
    xOrderPerm P = Tuple.sort (fun i ↦ (P i).1) := rfl

/-- Sorting by `xOrderPerm P` puts first coordinates in nondecreasing order. -/
theorem monotone_fst_comp_xOrderPerm {n : ℕ} (P : Fin n → ℝ × ℝ) :
    Monotone (fun i ↦ (P (xOrderPerm P i)).1) :=
  Tuple.monotone_sort (fun i ↦ (P i).1)

/-- If `i < j`, then `(P (xOrderPerm P i)).1 ≤ (P (xOrderPerm P j)).1`. -/
theorem fst_xOrderPerm_le {n : ℕ} (P : Fin n → ℝ × ℝ) {i j : Fin n} (hij : i < j) :
    (P (xOrderPerm P i)).1 ≤ (P (xOrderPerm P j)).1 :=
  monotone_fst_comp_xOrderPerm P hij.le

/-- When `P` has injective first coordinates, `i ↦ (P (xOrderPerm P i)).1` is strictly increasing.
-/
theorem strictMono_fst_comp_xOrderPerm {n : ℕ} {P : Fin n → ℝ × ℝ}
    (hP : Function.Injective (fun i ↦ (P i).1)) :
    StrictMono (fun i ↦ (P (xOrderPerm P i)).1) :=
  (monotone_fst_comp_xOrderPerm P).strictMono_of_injective
    (hP.comp (xOrderPerm P).injective)

/-- Permutation sorting `Fin n` stably by nondecreasing second coordinate `(P i).2`. -/
def yOrderPerm {n : ℕ} (P : Fin n → ℝ × ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i ↦ (P i).2)

/-- Definitional unfolding of `yOrderPerm`. -/
theorem yOrderPerm_def {n : ℕ} (P : Fin n → ℝ × ℝ) :
    yOrderPerm P = Tuple.sort (fun i ↦ (P i).2) := rfl

/-- Sorting by `yOrderPerm P` puts second coordinates in nondecreasing order. -/
theorem monotone_snd_comp_yOrderPerm {n : ℕ} (P : Fin n → ℝ × ℝ) :
    Monotone (fun i ↦ (P (yOrderPerm P i)).2) :=
  Tuple.monotone_sort (fun i ↦ (P i).2)

/-- When `P` has injective second coordinates, `i ↦ (P (yOrderPerm P i)).2` is strictly increasing.
-/
theorem strictMono_snd_comp_yOrderPerm {n : ℕ} {P : Fin n → ℝ × ℝ}
    (hP : Function.Injective (fun i ↦ (P i).2)) :
    StrictMono (fun i ↦ (P (yOrderPerm P i)).2) :=
  (monotone_snd_comp_yOrderPerm P).strictMono_of_injective
    (hP.comp (yOrderPerm P).injective)

/-- Induced permutation `π(P) ∈ Sym(n)` of a finite point configuration `P : Fin n → ℝ × ℝ`,
obtained by ordering points left-to-right via `τ = xOrderPerm P` and reading the vertical height
rank `(yOrderPerm (P ∘ τ))⁻¹`. -/
def inducedPermOfPoints {n : ℕ} (P : Fin n → ℝ × ℝ) : Equiv.Perm (Fin n) :=
  (yOrderPerm (P ∘ xOrderPerm P))⁻¹

/-- Definitional unfolding of `inducedPermOfPoints`. -/
theorem inducedPermOfPoints_def {n : ℕ} (P : Fin n → ℝ × ℝ) :
    inducedPermOfPoints P = (yOrderPerm (P ∘ xOrderPerm P))⁻¹ := rfl

/-- Strict vertical order implies strict order under `inducedPermOfPoints P`. -/
theorem inducedPermOfPoints_lt_of_snd_lt {n : ℕ} (P : Fin n → ℝ × ℝ) {j₁ j₂ : Fin n}
    (hlt : (P (xOrderPerm P j₁)).2 < (P (xOrderPerm P j₂)).2) :
    inducedPermOfPoints P j₁ < inducedPermOfPoints P j₂ := by
  let σ := yOrderPerm (P ∘ xOrderPerm P)
  have hmono : Monotone (fun k ↦ (P (xOrderPerm P (σ k))).2) :=
    monotone_snd_comp_yOrderPerm (P ∘ xOrderPerm P)
  by_contra hnot
  push Not at hnot
  have hle := hmono hnot
  change (P (xOrderPerm P (σ (σ.symm j₂)))).2 ≤
    (P (xOrderPerm P (σ (σ.symm j₁)))).2 at hle
  rw [σ.apply_symm_apply, σ.apply_symm_apply] at hle
  exact hlt.not_ge hle

/-- `inducedPermOfPoints P` preserves nondecreasing vertical order. -/
theorem snd_le_of_inducedPermOfPoints_lt {n : ℕ} (P : Fin n → ℝ × ℝ) {j₁ j₂ : Fin n}
    (hlt : inducedPermOfPoints P j₁ < inducedPermOfPoints P j₂) :
    (P (xOrderPerm P j₁)).2 ≤ (P (xOrderPerm P j₂)).2 := by
  let σ := yOrderPerm (P ∘ xOrderPerm P)
  have hmono : Monotone (fun k ↦ (P (xOrderPerm P (σ k))).2) :=
    monotone_snd_comp_yOrderPerm (P ∘ xOrderPerm P)
  have hle := hmono hlt.le
  change (P (xOrderPerm P (σ (σ.symm j₁)))).2 ≤
    (P (xOrderPerm P (σ (σ.symm j₂)))).2 at hle
  rwa [σ.apply_symm_apply, σ.apply_symm_apply] at hle

/-- If `P` has injective second coordinates, `inducedPermOfPoints P` strictly matches vertical
heights after sorting by `xOrderPerm P`. -/
theorem inducedPermOfPoints_lt_iff_snd_lt {n : ℕ} {P : Fin n → ℝ × ℝ}
    (hPy : Function.Injective (fun i ↦ (P i).2)) (j₁ j₂ : Fin n) :
    inducedPermOfPoints P j₁ < inducedPermOfPoints P j₂ ↔
      (P (xOrderPerm P j₁)).2 < (P (xOrderPerm P j₂)).2 := by
  constructor
  · intro hlt
    exact lt_of_le_of_ne (snd_le_of_inducedPermOfPoints_lt P hlt) fun heq ↦
      hlt.ne (congrArg _ ((xOrderPerm P).injective (hPy heq)))
  · exact inducedPermOfPoints_lt_of_snd_lt P

/-- On generic point configurations (`n > 0`), `inducedPermOfPoints P` agrees with
`(inducedPatternPerm hn P).perm` up to `PatternPerm.sizeEquiv`. -/
theorem inducedPermOfPoints_eq_inducedPatternPerm {n : ℕ} (hn : 0 < n) {P : Fin n → ℝ × ℝ}
    (hP : IsGenericPointConfig P) :
    ∀ i : Fin n,
      (inducedPermOfPoints P i : ℕ) =
        (ProbabilityTheory.inducedPatternPerm hn P).perm
          (i.cast (ProbabilityTheory.size_inducedPatternPerm hn P).symm) := by
  intro i
  let πPat := ProbabilityTheory.inducedPatternPerm hn P
  have hsz : πPat.size = n := ProbabilityTheory.size_inducedPatternPerm hn P
  have hx : ProbabilityTheory.IsDistinctCoords P :=
    (isGenericPointConfig_iff_isDistinctCoords P).mp hP
  obtain ⟨τ, hτ_mono, hiso⟩ :=
    (ProbabilityTheory.inducedPatternPerm_eq_iff_of_isDistinctCoords hn hx hsz).mp rfl
  have hτ_eq : τ = xOrderPerm P := by
    refine Equiv.ext fun k ↦ ?_
    have hsm : StrictMono (fun r : Fin n ↦ (xOrderPerm P).symm (τ r)) := fun a b hab ↦ by
      rw [← (strictMono_fst_comp_xOrderPerm hP.1).lt_iff_lt, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hτ_mono hab
    have hid := congrFun hsm.eq_id k
    exact ((xOrderPerm P).eq_symm_apply.mp hid.symm).symm
  subst hτ_eq
  let σ' : Fin n → Fin n :=
    fun r ↦ (πPat.perm (r.cast hsz.symm)).cast hsz
  have hσ'_inj : Function.Injective σ' := fun a b hab ↦ by
    have hv : ((πPat.perm (a.cast hsz.symm)).cast hsz : ℕ) =
        ((πPat.perm (b.cast hsz.symm)).cast hsz : ℕ) := congrArg Fin.val hab
    have h1 : πPat.perm (a.cast hsz.symm) = πPat.perm (b.cast hsz.symm) := by
      apply Fin.ext
      simpa using hv
    have h2 : a.cast hsz.symm = b.cast hsz.symm := πPat.perm.injective h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  let σPerm : Equiv.Perm (Fin n) := Equiv.ofBijective σ'
    ((Finite.injective_iff_bijective).mp hσ'_inj)
  have hlt_iff : ∀ a b : Fin n, σPerm a < σPerm b ↔
      inducedPermOfPoints P a < inducedPermOfPoints P b := fun a b ↦ by
    have ha : (σPerm a : ℕ) = (πPat.perm (a.cast hsz.symm) : ℕ) := rfl
    have hb : (σPerm b : ℕ) = (πPat.perm (b.cast hsz.symm) : ℕ) := rfl
    change (σPerm a : ℕ) < (σPerm b : ℕ) ↔ _
    rw [ha, hb, ← Fin.lt_def, hiso a b, ← inducedPermOfPoints_lt_iff_snd_lt hP.2]
  have hmono_equiv : ∀ (e₁ e₂ : Equiv.Perm (Fin n)),
      (∀ a b, e₁ a < e₁ b ↔ e₂ a < e₂ b) → e₁ = e₂ := by
    intro e₁ e₂ hiff
    have hsm : StrictMono (fun k ↦ e₂ (e₁.symm k)) := fun a b hab ↦ by
      rw [← hiff, e₁.apply_symm_apply, e₁.apply_symm_apply]
      exact hab
    ext a
    have hid := congrFun hsm.eq_id (e₁ a)
    simpa [Equiv.symm_apply_apply] using congrArg Fin.val hid.symm
  have heq := hmono_equiv σPerm (inducedPermOfPoints P) hlt_iff
  exact congrArg Fin.val (congrArg (fun e : Equiv.Perm (Fin n) ↦ e i) heq.symm)

/-- 5-point configuration `P` from Figure 3: `(0.13, 0.885), (0.47, 0.48), (0.52, 0.11),
(0.72, 0.34), (0.93, 0.5)`. -/
def fig3Points : Fin 5 → ℝ × ℝ :=
  ![(0.13, 0.885), (0.47, 0.48), (0.52, 0.11), (0.72, 0.34), (0.93, 0.5)]

/-- Exact evaluation of `inducedPermOfPoints fig3Points`: the heights `0.885, 0.48, 0.11, 0.34,
0.5` yield the 0-indexed permutation `![4, 2, 0, 1, 3]` (1-indexed `53124`). -/
theorem fig3InducedPerm_eq :
    ∀ i : Fin 5, (inducedPermOfPoints fig3Points i : ℕ) = ![4, 2, 0, 1, 3] i := by
  have hx_mono : StrictMono (fun i : Fin 5 ↦ (fig3Points i).1) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | norm_num [fig3Points]
  have hx_id : xOrderPerm fig3Points = Equiv.refl (Fin 5) := by
    rw [xOrderPerm_def, Tuple.sort_eq_refl_iff_monotone]
    exact hx_mono.monotone
  have htarget_mono : Monotone (fun k : Fin 5 ↦ (fig3Points (![2, 3, 1, 4, 0] k)).2) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | norm_num [fig3Points]
  have hy_inj : Function.Injective (fun i : Fin 5 ↦ (fig3Points i).2) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | norm_num [fig3Points] at hab
  let τ : Equiv.Perm (Fin 5) :=
    { toFun := ![2, 3, 1, 4, 0]
      invFun := ![4, 2, 0, 1, 3]
      left_inv := by decide
      right_inv := by decide }
  have hy_eq : yOrderPerm (fig3Points ∘ xOrderPerm fig3Points) = τ := by
    rw [hx_id, Equiv.coe_refl, Function.comp_id, yOrderPerm_def]
    symm
    rw [Tuple.eq_sort_iff]
    refine ⟨htarget_mono, fun i j hij h ↦ ?_⟩
    have : i = j := τ.injective (hy_inj h)
    subst this
    exact le_rfl
  intro i
  rw [inducedPermOfPoints_def, hy_eq]
  fin_cases i <;> decide

/-! ### 4. Section 2 Preliminaries (Lemma 2.1 and Theorems 2.2–2.5) -/

/-- **Lemma 2.1 (lower bound)**: `starDist μ ν ≤ rectDist μ ν` for finite Borel measures on
`ℝ × ℝ`. -/
theorem starDist_le_rectDist (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    starDist μ ν ≤ rectDist μ ν := by
  have h1 := isFiniteMeasure_map_finTwoArrow_symm μ
  have h2 := isFiniteMeasure_map_finTwoArrow_symm ν
  rw [starDist_eq_measureStarDiscrepancy, rectDist_eq_measureRectDiscrepancy]
  exact NumberTheory.Discrepancy.measureStarDiscrepancy_le_measureRectDiscrepancy _ _

/-- **Lemma 2.1 (upper bound)**: `rectDist μ ν ≤ 4 * starDist μ ν` for finite Borel measures on
`ℝ × ℝ` (in particular, for all probability measures on `[0, 1]^2`). -/
theorem rectDist_le_four_mul_starDist (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    rectDist μ ν ≤ 4 * starDist μ ν := by
  have h1 := isFiniteMeasure_map_finTwoArrow_symm μ
  have h2 := isFiniteMeasure_map_finTwoArrow_symm ν
  rw [rectDist_eq_measureRectDiscrepancy, starDist_eq_measureStarDiscrepancy]
  have h := NumberTheory.Discrepancy.measureRectDiscrepancy_le_two_pow_mul_star
    (μ.map MeasurableEquiv.finTwoArrow.symm) (ν.map MeasurableEquiv.finTwoArrow.symm)
  norm_num at h
  have hmap (ρ : Measure (ℝ × ℝ)) :
      Measure.map (fun p : ℝ × ℝ ↦ Fin.cons p.1 (Fin.cons p.2 0)) ρ =
        Measure.map (MeasurableEquiv.finTwoArrow.symm) ρ := by
    congr 1
    ext p i
    fin_cases i <;> rfl
  rwa [hmap μ, hmap ν] at h

/-- **Theorem 2.2 (Halton/Hammersley 2D upper bound)**: there exists `C > 0` such that for all
`n ≥ 2`, some `n`-point configuration `P` in `unitSquare` achieves
`starDist (pointConfigMeasure P) unitSquareMeasure ≤ C * Real.log n / n`. -/
theorem halton_starDist_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ P : Fin n → ℝ × ℝ,
        (∀ i, P i ∈ unitSquare) ∧
        starDist (pointConfigMeasure P) unitSquareMeasure ≤
          C * Real.log (n : ℝ) / (n : ℝ) := by
  obtain ⟨C, hC, hham⟩ :=
    NumberTheory.Discrepancy.exists_measureStarDiscrepancy_unitCubeMeasure_two_le
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  obtain ⟨Q, hQ_mem, hQ_disc⟩ := hham n hn
  let P : Fin n → ℝ × ℝ := MeasurableEquiv.finTwoArrow ∘ Q
  have hP_mem (i : Fin n) : P i ∈ unitSquare := ⟨⟨(hQ_mem i).1 0, (hQ_mem i).2 0⟩,
    ⟨(hQ_mem i).1 1, (hQ_mem i).2 1⟩⟩
  have hpull : (pointConfigMeasure P).map MeasurableEquiv.finTwoArrow.symm =
      NumberTheory.Discrepancy.empiricalPointMeasure Q := by
    rw [pointConfigMeasure_def,
      NumberTheory.Discrepancy.empiricalPointMeasure_map P
        MeasurableEquiv.finTwoArrow.symm.measurable]
    congr 1
    ext k i
    exact congrFun (MeasurableEquiv.finTwoArrow.symm_apply_apply (Q k)) i
  refine ⟨P, hP_mem, ?_⟩
  rw [starDist_eq_measureStarDiscrepancy, hpull, unitSquareMeasure_def,
    NumberTheory.Discrepancy.map_finTwoArrow_symm_prod_unitUniformMeasure]
  exact hQ_disc

/-- **Theorem 2.2 (all-`n ≥ 1` variant)**: `∃ C > 0, ∀ n ≥ 1, ∃ P ⊂ [0,1]^2` with
`starDist (pointConfigMeasure P) unitSquareMeasure ≤ C * (1 + Real.log n) / n`. -/
theorem halton_starDist_le_all_nat :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ P : Fin n → ℝ × ℝ,
        (∀ i, P i ∈ unitSquare) ∧
        starDist (pointConfigMeasure P) unitSquareMeasure ≤
          C * (1 + Real.log (n : ℝ)) / (n : ℝ) := by
  obtain ⟨C₀, hC₀, hhalton⟩ := halton_starDist_le
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨fun _ ↦ (0, 0), fun _ ↦ ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    rw [Nat.cast_one, Real.log_one, add_zero, mul_one, div_one]
    exact (starDist_le_one _ _).trans (le_max_right C₀ 1)
  · obtain ⟨P, hP_mem, hP_disc⟩ := hhalton n hn2
    refine ⟨P, hP_mem, hP_disc.trans ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    calc C₀ * Real.log (n : ℝ)
        ≤ max C₀ 1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn
      _ ≤ max C₀ 1 * (1 + Real.log (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (by linarith) ?_
          exact le_trans zero_le_one (le_max_right C₀ 1)

/-- **Theorem 2.3 (Schmidt's 2D lower bound)**: there exists `c > 0` such that for every `n ≥ 1`
and every `P : Fin n → ℝ × ℝ`,
`c * Real.log n / n ≤ starDist (pointConfigMeasure P) unitSquareMeasure`. -/
theorem schmidt_starDist_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ P : Fin n → ℝ × ℝ,
      c * Real.log (n : ℝ) / (n : ℝ) ≤ starDist (pointConfigMeasure P) unitSquareMeasure := by
  obtain ⟨c, hc, hsch⟩ := NumberTheory.Discrepancy.schmidt_lower_bound_measureStarDiscrepancy_two
  refine ⟨c, hc, fun n hn P ↦ ?_⟩
  rw [starDist_eq_measureStarDiscrepancy, pointConfigMeasure_def,
    NumberTheory.Discrepancy.empiricalPointMeasure_map P
      MeasurableEquiv.finTwoArrow.symm.measurable,
    unitSquareMeasure_def,
    NumberTheory.Discrepancy.map_finTwoArrow_symm_prod_unitUniformMeasure]
  exact hsch n hn (MeasurableEquiv.finTwoArrow.symm ∘ P)

/-- **Theorem 2.4 (Aistleitner–Bilyk–Nikolov 2D non-uniform upper bound)**: there exists `C > 0`
such that for every Borel probability measure `μ` supported on `unitSquare` and every `n ≥ 2`,
some `n`-point configuration `P` in `unitSquare` achieves
`starDist (pointConfigMeasure P) μ ≤ C * (Real.log n) ^ (3/2) / n`. -/
theorem aistleitner_starDist_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ],
      μ unitSquareᶜ = 0 → ∀ n : ℕ, 2 ≤ n →
        ∃ P : Fin n → ℝ × ℝ,
          (∀ i, P i ∈ unitSquare) ∧
          starDist (pointConfigMeasure P) μ ≤
            C * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) := by
  obtain ⟨C, hC, habn⟩ := NumberTheory.Discrepancy.exists_measureStarDiscrepancy_two_le
  refine ⟨C, hC, fun μ _ hμ n hn ↦ ?_⟩
  let μ' : Measure (Fin 2 → ℝ) := μ.map MeasurableEquiv.finTwoArrow.symm
  have _ : IsProbabilityMeasure μ' := isProbabilityMeasure_map_finTwoArrow_symm μ
  have hμ'_supp : μ' (Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ = 0 :=
    NumberTheory.Discrepancy.map_finTwoArrow_symm_compl_Icc hμ
  obtain ⟨Q, hQ_mem, hQ_disc⟩ := habn μ' hμ'_supp n hn
  let P : Fin n → ℝ × ℝ := MeasurableEquiv.finTwoArrow ∘ Q
  have hP_mem (i : Fin n) : P i ∈ unitSquare := ⟨⟨(hQ_mem i).1 0, (hQ_mem i).2 0⟩,
    ⟨(hQ_mem i).1 1, (hQ_mem i).2 1⟩⟩
  have hpull : (pointConfigMeasure P).map MeasurableEquiv.finTwoArrow.symm =
      NumberTheory.Discrepancy.empiricalPointMeasure Q := by
    rw [pointConfigMeasure_def,
      NumberTheory.Discrepancy.empiricalPointMeasure_map P
        MeasurableEquiv.finTwoArrow.symm.measurable]
    congr 1
    ext k i
    exact congrFun (MeasurableEquiv.finTwoArrow.symm_apply_apply (Q k)) i
  refine ⟨P, hP_mem, ?_⟩
  rw [starDist_eq_measureStarDiscrepancy, hpull]
  exact hQ_disc

/-- **Theorem 2.5 (Chen's 2D absolutely continuous lower bound)**: for every Borel probability
measure `μ` supported on `unitSquare` with `μ ≪ volume`, there exists `c > 0` such that for every
`n ≥ 1` and every `P : Fin n → ℝ × ℝ`,
`c * Real.sqrt (Real.log n) / n < starDist (pointConfigMeasure P) μ`. -/
theorem chen_starDist_gt (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hsupp : μ unitSquareᶜ = 0) (hac : μ ≪ volume) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ P : Fin n → ℝ × ℝ,
      c * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) < starDist (pointConfigMeasure P) μ := by
  let μ' : Measure (Fin 2 → ℝ) := μ.map MeasurableEquiv.finTwoArrow.symm
  have _ : IsProbabilityMeasure μ' := isProbabilityMeasure_map_finTwoArrow_symm μ
  have hμ'_supp : μ' (Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ = 0 :=
    NumberTheory.Discrepancy.map_finTwoArrow_symm_compl_Icc hsupp
  have hvol : (volume : Measure (ℝ × ℝ)).map MeasurableEquiv.finTwoArrow.symm =
      (volume : Measure (Fin 2 → ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (MeasureTheory.measurePreserving_finTwoArrow (volume : Measure ℝ)).symm.map_eq
  have hμ'_ac : μ' ≪ (volume : Measure (Fin 2 → ℝ)) := by
    rw [← hvol]
    exact hac.map MeasurableEquiv.finTwoArrow.symm.measurable
  obtain ⟨c, hc, hchen⟩ :=
    NumberTheory.Discrepancy.chen_lower_bound_measureStarDiscrepancy_two_lt μ' hμ'_supp hμ'_ac
  refine ⟨c, hc, fun n hn P ↦ ?_⟩
  rw [starDist_eq_measureStarDiscrepancy, pointConfigMeasure_def,
    NumberTheory.Discrepancy.empiricalPointMeasure_map P
      MeasurableEquiv.finTwoArrow.symm.measurable]
  exact hchen n hn (MeasurableEquiv.finTwoArrow.symm ∘ P)

end Papers.arxiv_2605_02298
