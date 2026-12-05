module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Tomaž Košir,
Blaž Mojškerc, and Matjaž Omladič, "The relation between non-exchangeability and radial
asymmetry of copulas", arXiv:2610.16631 (v1), https://arxiv.org/abs/2610.16631.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_16631.Bounds
public import Papers.arxiv_2610_16631.Shuffles

/-!
# Boundary Realizations and Exact Joint Range of Copula Asymmetry Measures

This module completes the determination of the non-exchangeability of the boundary-edge shuffle
families `copulaBC`, `copulaCD`, and `copulaEF`, establishes copula realizations for all four outer
boundary segments `ℬ𝒞`, `𝒞𝒟`, `𝒟ℰ`, and `ℰℱ` and hence for the entire non-convex hexagon `𝒜ℬ𝒞𝒟ℰℱ`
(`asymmetryHexagon`), and proves the exact equality `copulaAsymmetrySet = asymmetryHexagon`
characterizing the set of all pairs `(μ_R(C), μ_T(C))` of radial asymmetry and non-exchangeability
attained by bivariate copulas, together with conditional range projections and planar measure
corollaries.

## Main declarations

* `Papers.arxiv_2610_16631.nonExchangeability_copulaBC1`,
  `Papers.arxiv_2610_16631.nonExchangeability_copulaBC_eq`,
  `Papers.arxiv_2610_16631.exists_copula_of_mem_segment_BC`: exact non-exchangeability `1 / 6` of
  `C₁` and `t / 6` of `C_t`, and realization of every point on segment `ℬ𝒞`.
* `Papers.arxiv_2610_16631.nonExchangeability_copulaCD`,
  `Papers.arxiv_2610_16631.exists_copula_of_mem_segment_CD`: exact non-exchangeability `1 / 2 - r`
  of `D_r` for `r ∈ [3 / 10, 1 / 3]`, and realization of every point on segment `𝒞𝒟`.
* `Papers.arxiv_2610_16631.nonExchangeability_copulaEF`,
  `Papers.arxiv_2610_16631.exists_copula_of_mem_segment_EF`: exact non-exchangeability
  `(1 + r) / 4` of `F_r` for `r ∈ [0, 1 / 3]`, and realization of every point on segment `ℰℱ`.
* `Papers.arxiv_2610_16631.exists_copula_of_mem_asymmetryHexagon`,
  `Papers.arxiv_2610_16631.asymmetryHexagon_subset_copulaAsymmetrySet`: realization of every point
  of `asymmetryHexagon` by a bivariate copula, yielding `asymmetryHexagon ⊆ copulaAsymmetrySet`.
* `Papers.arxiv_2610_16631.copulaAsymmetrySet_eq_asymmetryHexagon`,
  `Papers.arxiv_2610_16631.setOf_copula_radialAsymmetry_nonExchangeability_eq`,
  `Papers.arxiv_2610_16631.exists_copula_with_asymmetries_iff`: the joint locus `Ω_{R, T}` of
  radial asymmetry and non-exchangeability equals `asymmetryHexagon`, characterized by its exact
  system of linear inequalities.
* `Papers.arxiv_2610_16631.setOf_nonExchangeability_of_radialAsymmetry_le`,
  `Papers.arxiv_2610_16631.setOf_nonExchangeability_of_radialAsymmetry_ge`,
  `Papers.arxiv_2610_16631.setOf_radialAsymmetry_of_nonExchangeability`,
  `Papers.arxiv_2610_16631.not_convex_copulaAsymmetrySet`,
  `Papers.arxiv_2610_16631.measurableSet_copulaAsymmetrySet`,
  `Papers.arxiv_2610_16631.volume_copulaAsymmetrySet`,
  `Papers.arxiv_2610_16631.volume_copulaAsymmetrySet_eq_ratio`: conditional slices of `μ_T(C)`
  given `μ_R(C)` and vice versa, non-convexity, Borel measurability, and planar area `17 / 180`
  (`85%` of `[0, 1 / 3]²`) for `copulaAsymmetrySet`.

## Source correspondence

Corresponds to Sections 3, 5, and 6 of `arXiv:2610.16631v1`:
* Proposition 5.1: `Papers.arxiv_2610_16631.nonExchangeability_copulaBC1`,
  `Papers.arxiv_2610_16631.nonExchangeability_copulaBC_eq`,
  `Papers.arxiv_2610_16631.exists_copula_of_mem_segment_BC`.
* Proposition 5.2: `Papers.arxiv_2610_16631.nonExchangeability_copulaCD`,
  `Papers.arxiv_2610_16631.exists_copula_of_mem_segment_CD`.
* Proposition 5.4: `Papers.arxiv_2610_16631.nonExchangeability_copulaEF`,
  `Papers.arxiv_2610_16631.exists_copula_of_mem_segment_EF`.
* Theorem 5.6: `Papers.arxiv_2610_16631.exists_copula_of_mem_asymmetryHexagon`,
  `Papers.arxiv_2610_16631.asymmetryHexagon_subset_copulaAsymmetrySet`.
* Theorem 3.1: `Papers.arxiv_2610_16631.copulaAsymmetrySet_eq_asymmetryHexagon`,
  `Papers.arxiv_2610_16631.setOf_copula_radialAsymmetry_nonExchangeability_eq`,
  `Papers.arxiv_2610_16631.exists_copula_with_asymmetries_iff`.
* Section 6: `Papers.arxiv_2610_16631.setOf_nonExchangeability_of_radialAsymmetry_le`,
  `Papers.arxiv_2610_16631.setOf_nonExchangeability_of_radialAsymmetry_ge`,
  `Papers.arxiv_2610_16631.setOf_radialAsymmetry_of_nonExchangeability`,
  `Papers.arxiv_2610_16631.not_convex_copulaAsymmetrySet`,
  `Papers.arxiv_2610_16631.measurableSet_copulaAsymmetrySet`,
  `Papers.arxiv_2610_16631.volume_copulaAsymmetrySet`,
  `Papers.arxiv_2610_16631.volume_copulaAsymmetrySet_eq_ratio`.
-/

public section

noncomputable section

open ProbabilityTheory

namespace Papers.arxiv_2610_16631

/-! ### 1. Realization of Boundary Edge `ℬ𝒞` -/

/-- The `3`-piece shuffle copula `copulaBC1` has non-exchangeability `1 / 6`. -/
@[simp] theorem nonExchangeability_copulaBC1 : copulaBC1.nonExchangeability = 1 / 6 := by
  refine le_antisymm ?_ one_sixth_le_nonExchangeability_copulaBC1
  have hle := nonExchangeability_le_half_sub_radialAsymmetry_of_mem_triangle1 copulaBC1
    (by rw [radialAsymmetry_copulaBC1]; norm_num)
    (by rw [radialAsymmetry_copulaBC1]; exact one_third_mem_asymmetryTriangle1)
    (by rw [radialAsymmetry_copulaBC1]; exact abs_sub_survival_copulaBC1_one_third)
  rw [radialAsymmetry_copulaBC1] at hle
  linarith

/-- For every `t ∈ [0, 1]`, the convex mixture copula `copulaBC t` has non-exchangeability
`(t : ℝ) / 6`. -/
@[simp] theorem nonExchangeability_copulaBC_eq (t : unitInterval) :
    (copulaBC t).nonExchangeability = (t : ℝ) / 6 := by
  rw [nonExchangeability_copulaBC, nonExchangeability_copulaBC1]
  ring

/-- **Realization of boundary edge `ℬ𝒞`**: every point `P` on the line segment joining
`ℬ(1 / 3, 0)` and `𝒞(1 / 3, 1 / 6)` is attained as `(μ_R(C), μ_T(C))` for some bivariate copula
`C`. -/
theorem exists_copula_of_mem_segment_BC {P : ℝ × ℝ} (hP : P ∈ segment ℝ hexVertexB hexVertexC) :
    ∃ C : Copula, (C.radialAsymmetry, C.nonExchangeability) = P := by
  rcases hP with ⟨a, b, ha, hb, hab, rfl⟩
  let t : unitInterval := ⟨b, hb, by linarith⟩
  refine ⟨copulaBC t, ?_⟩
  rw [radialAsymmetry_copulaBC, nonExchangeability_copulaBC_eq]
  ext <;> simp only [t, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    hexVertexB_fst, hexVertexB_snd, hexVertexC_fst, hexVertexC_snd] <;> linarith

/-! ### 2. Realization of Boundary Edge `𝒞𝒟` -/

/-- Every shuffle copula `copulaCD r hr` (`r ∈ [3 / 10, 1 / 3]`) has non-exchangeability
`1 / 2 - r`. -/
@[simp] theorem nonExchangeability_copulaCD {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    (copulaCD r hr).nonExchangeability = 1 / 2 - r := by
  refine le_antisymm ?_ (half_sub_le_nonExchangeability_copulaCD hr)
  have hle := nonExchangeability_le_half_sub_radialAsymmetry_of_mem_triangle1 (copulaCD r hr)
    (by rw [radialAsymmetry_copulaCD]; linarith [hr.1])
    (by rw [radialAsymmetry_copulaCD]; exact diag_mem_asymmetryTriangle1_of_mem_Icc hr)
    (by rw [radialAsymmetry_copulaCD]; exact abs_sub_survival_copulaCD_diag hr)
  rwa [radialAsymmetry_copulaCD] at hle

/-- **Realization of boundary edge `𝒞𝒟`**: every point `P` on the line segment joining
`𝒞(1 / 3, 1 / 6)` and `𝒟(3 / 10, 1 / 5)` is attained as `(μ_R(C), μ_T(C))` for some bivariate
copula `C`. -/
theorem exists_copula_of_mem_segment_CD {P : ℝ × ℝ} (hP : P ∈ segment ℝ hexVertexC hexVertexD) :
    ∃ C : Copula, (C.radialAsymmetry, C.nonExchangeability) = P := by
  rcases hP with ⟨a, b, ha, hb, hab, rfl⟩
  have hr : a * (1 / 3) + b * (3 / 10) ∈ Set.Icc (3 / 10) (1 / 3) := ⟨by linarith, by linarith⟩
  refine ⟨copulaCD (a * (1 / 3) + b * (3 / 10)) hr, ?_⟩
  rw [radialAsymmetry_copulaCD, nonExchangeability_copulaCD]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    hexVertexC_fst, hexVertexC_snd, hexVertexD_fst, hexVertexD_snd]
  linarith

/-! ### 3. Realization of Boundary Edge `ℰℱ` -/

/-- Every shuffle copula `copulaEF r hr` (`r ∈ [0, 1 / 3]`) has non-exchangeability
`(1 + r) / 4`. -/
@[simp] theorem nonExchangeability_copulaEF {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    (copulaEF r hr).nonExchangeability = (1 + r) / 4 := by
  refine le_antisymm ?_ (one_add_div_four_le_nonExchangeability_copulaEF hr)
  have hle := nonExchangeability_le_quarter_radialAsymmetry_add_quarter (copulaEF r hr)
  rw [radialAsymmetry_copulaEF] at hle
  linarith

/-- **Realization of boundary edge `ℰℱ`**: every point `P` on the line segment joining
`ℰ(1 / 3, 1 / 3)` and `ℱ(0, 1 / 4)` is attained as `(μ_R(C), μ_T(C))` for some bivariate copula
`C`. -/
theorem exists_copula_of_mem_segment_EF {P : ℝ × ℝ} (hP : P ∈ segment ℝ hexVertexE hexVertexF) :
    ∃ C : Copula, (C.radialAsymmetry, C.nonExchangeability) = P := by
  rcases hP with ⟨a, b, ha, hb, hab, rfl⟩
  have hr : a * (1 / 3) ∈ Set.Icc 0 (1 / 3) := ⟨by linarith, by linarith⟩
  refine ⟨copulaEF (a * (1 / 3)) hr, ?_⟩
  rw [radialAsymmetry_copulaEF, nonExchangeability_copulaEF]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    hexVertexE_fst, hexVertexE_snd, hexVertexF_fst, hexVertexF_snd] <;> linarith

/-! ### 4. Full Hexagon Realization and Main Characterization of `Ω_{R, T}` -/

/-- Every point `P` in the non-convex hexagon `asymmetryHexagon` is attained as
`(μ_R(C), μ_T(C))` for some bivariate copula `C`. -/
theorem exists_copula_of_mem_asymmetryHexagon {P : ℝ × ℝ} (hP : P ∈ asymmetryHexagon) :
    ∃ C : Copula, (C.radialAsymmetry, C.nonExchangeability) = P := by
  obtain ⟨T, hT, t, rfl⟩ := exists_smul_mem_outerEdges_of_mem_asymmetryHexagon hP
  have ⟨C, hC⟩ : ∃ C : Copula, (C.radialAsymmetry, C.nonExchangeability) = T := by
    rcases hT with (((hBC | hCD) | hDE) | hEF)
    · exact exists_copula_of_mem_segment_BC hBC
    · exact exists_copula_of_mem_segment_CD hCD
    · exact exists_copula_of_mem_segment_DE hDE
    · exact exists_copula_of_mem_segment_EF hEF
  exact exists_copula_smul C hC t

/-- The non-convex hexagon `asymmetryHexagon` is contained in the joint asymmetry locus
`copulaAsymmetrySet`. -/
theorem asymmetryHexagon_subset_copulaAsymmetrySet : asymmetryHexagon ⊆ copulaAsymmetrySet :=
  fun _ hP ↦ mem_copulaAsymmetrySet_iff.mpr (exists_copula_of_mem_asymmetryHexagon hP)

/-- **Joint range of radial asymmetry and non-exchangeability**: the locus `copulaAsymmetrySet` of
all pairs `(μ_R(C), μ_T(C))` attained by bivariate copulas equals the non-convex hexagon
`asymmetryHexagon` with vertices `𝒜(0, 0)`, `ℬ(1 / 3, 0)`, `𝒞(1 / 3, 1 / 6)`, `𝒟(3 / 10, 1 / 5)`,
`ℰ(1 / 3, 1 / 3)`, and `ℱ(0, 1 / 4)`. -/
theorem copulaAsymmetrySet_eq_asymmetryHexagon : copulaAsymmetrySet = asymmetryHexagon :=
  Set.Subset.antisymm copulaAsymmetrySet_subset_asymmetryHexagon
    asymmetryHexagon_subset_copulaAsymmetrySet

/-- Set-comprehension form of the exact joint range of radial asymmetry and non-exchangeability:
`{P : ℝ × ℝ | ∃ C : Copula, (C.radialAsymmetry, C.nonExchangeability) = P} = asymmetryHexagon`. -/
theorem setOf_copula_radialAsymmetry_nonExchangeability_eq :
    {P : ℝ × ℝ | ∃ C : Copula, (C.radialAsymmetry, C.nonExchangeability) = P} =
      asymmetryHexagon := by
  ext P
  rw [Set.mem_ofPred_eq, ← mem_copulaAsymmetrySet_iff, copulaAsymmetrySet_eq_asymmetryHexagon]

/-- Necessary and sufficient linear inequalities for `(r, t) ∈ ℝ × ℝ` to be simultaneously
realized as `(μ_R(C), μ_T(C))` for some bivariate copula `C`. -/
theorem exists_copula_with_asymmetries_iff {r t : ℝ} :
    (∃ C : Copula, C.radialAsymmetry = r ∧ C.nonExchangeability = t) ↔
      0 ≤ r ∧ r ≤ 1 / 3 ∧ 0 ≤ t ∧ t ≤ 1 / 4 * r + 1 / 4 ∧
        (t ≤ 1 / 2 - r ∨ 4 * r - 1 ≤ t) := by
  have hprod : (∃ C : Copula, C.radialAsymmetry = r ∧ C.nonExchangeability = t) ↔
      (r, t) ∈ copulaAsymmetrySet := by
    simp only [mem_copulaAsymmetrySet_iff, Prod.ext_iff]
  rw [hprod, copulaAsymmetrySet_eq_asymmetryHexagon, mem_asymmetryHexagon_iff]

/-! ### 5. Conditional Range Slices and Geometric Corollaries for `Ω_{R, T}` -/

/-- For a prescribed radial asymmetry `r ∈ [0, 3 / 10]`, the attainable values of the
non-exchangeability `μ_T(C)` form the single closed interval `[0, 1 / 4 * r + 1 / 4]`. -/
theorem setOf_nonExchangeability_of_radialAsymmetry_le {r : ℝ}
    (hr : r ∈ Set.Icc 0 (3 / 10)) :
    {t : ℝ | ∃ C : Copula, C.radialAsymmetry = r ∧ C.nonExchangeability = t} =
      Set.Icc 0 (1 / 4 * r + 1 / 4) := by
  ext t
  simp only [Set.mem_ofPred_eq, exists_copula_with_asymmetries_iff, Set.mem_Icc]
  constructor
  · rintro ⟨_, _, ht0, ht1, _⟩
    exact ⟨ht0, ht1⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨hr.1, by linarith [hr.2], ht0, ht1, ?_⟩
    rcases le_or_gt t (1 / 2 - r) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith [hr.2])

/-- For a prescribed radial asymmetry `r ∈ [3 / 10, 1 / 3]`, the attainable values of the
non-exchangeability `μ_T(C)` form the union `[0, 1 / 2 - r] ∪ [4 * r - 1, 1 / 4 * r + 1 / 4]`
(which splits into two disjoint closed intervals whenever `3 / 10 < r`). -/
theorem setOf_nonExchangeability_of_radialAsymmetry_ge {r : ℝ}
    (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    {t : ℝ | ∃ C : Copula, C.radialAsymmetry = r ∧ C.nonExchangeability = t} =
      Set.Icc 0 (1 / 2 - r) ∪ Set.Icc (4 * r - 1) (1 / 4 * r + 1 / 4) := by
  ext t
  simp only [Set.mem_ofPred_eq, exists_copula_with_asymmetries_iff, Set.mem_union, Set.mem_Icc]
  constructor
  · rintro ⟨_, _, ht0, ht1, hnotch | hnotch⟩
    · exact Or.inl ⟨ht0, hnotch⟩
    · exact Or.inr ⟨hnotch, ht1⟩
  · rintro (⟨ht0, ht1⟩ | ⟨ht0, ht1⟩)
    · exact ⟨by linarith [hr.1], hr.2, ht0, by linarith [hr.1], Or.inl ht1⟩
    · exact ⟨by linarith [hr.1], hr.2, by linarith [hr.1], ht1, Or.inr ht0⟩

/-- For a prescribed non-exchangeability `t ∈ [0, 1 / 3]`, the attainable values of the radial
asymmetry `μ_R(C)` form the closed interval
`[max 0 (4 * t - 1), min (1 / 3) (max (1 / 2 - t) ((t + 1) / 4))]`. -/
theorem setOf_radialAsymmetry_of_nonExchangeability {t : ℝ}
    (ht : t ∈ Set.Icc 0 (1 / 3)) :
    {r : ℝ | ∃ C : Copula, C.radialAsymmetry = r ∧ C.nonExchangeability = t} =
      Set.Icc (max 0 (4 * t - 1)) (min (1 / 3) (max (1 / 2 - t) ((t + 1) / 4))) := by
  ext r
  simp only [Set.mem_ofPred_eq, exists_copula_with_asymmetries_iff, Set.mem_Icc, max_le_iff,
    le_min_iff, le_max_iff]
  constructor
  · rintro ⟨hr0, hr1, _, htr, hnotch | hnotch⟩
    · exact ⟨⟨hr0, by linarith⟩, hr1, Or.inl (by linarith)⟩
    · exact ⟨⟨hr0, by linarith⟩, hr1, Or.inr (by linarith)⟩
  · rintro ⟨⟨hr0, htr⟩, hr1, hnotch | hnotch⟩
    · exact ⟨hr0, hr1, ht.1, by linarith, Or.inl (by linarith)⟩
    · exact ⟨hr0, hr1, ht.1, by linarith, Or.inr (by linarith)⟩

/-- The joint asymmetry locus `copulaAsymmetrySet` of all bivariate copulas is not convex. -/
theorem not_convex_copulaAsymmetrySet : ¬ Convex ℝ copulaAsymmetrySet := by
  rw [copulaAsymmetrySet_eq_asymmetryHexagon]
  exact not_convex_asymmetryHexagon

/-- The joint asymmetry locus `copulaAsymmetrySet` is Borel-measurable in `ℝ × ℝ`. -/
theorem measurableSet_copulaAsymmetrySet : MeasurableSet copulaAsymmetrySet := by
  rw [copulaAsymmetrySet_eq_asymmetryHexagon]
  exact measurableSet_asymmetryHexagon

/-- The planar Lebesgue area of `copulaAsymmetrySet` equals `17 / 180`. -/
theorem volume_copulaAsymmetrySet : MeasureTheory.volume copulaAsymmetrySet = 17 / 180 := by
  rw [copulaAsymmetrySet_eq_asymmetryHexagon]
  exact volume_asymmetryHexagon

/-- The planar Lebesgue area of `copulaAsymmetrySet` equals `85%` of the bounding square
`[0, 1 / 3] × [0, 1 / 3]`. -/
theorem volume_copulaAsymmetrySet_eq_ratio :
    MeasureTheory.volume copulaAsymmetrySet =
      (85 / 100 : ENNReal) *
        MeasureTheory.volume (Set.Icc (0 : ℝ) (1 / 3) ×ˢ Set.Icc (0 : ℝ) (1 / 3)) := by
  rw [copulaAsymmetrySet_eq_asymmetryHexagon]
  exact volume_asymmetryHexagon_eq_ratio

end Papers.arxiv_2610_16631
