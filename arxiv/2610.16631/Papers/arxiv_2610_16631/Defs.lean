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

public import PaperLib.Probability.Copula.Asymmetry

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Joint Asymmetry Locus, Non-Convex Hexagon, and Attainment Triangles for Bivariate Copulas

This module defines the geometric objects and preliminary attainment lemmas for the joint range of
radial asymmetry and non-exchangeability of bivariate copulas:
* the joint asymmetry locus `Ω_{R, T} = {(μ_R(C), μ_T(C)) : C : Copula}` (`copulaAsymmetrySet`);
* the non-convex hexagon `𝒜ℬ𝒞𝒟ℰℱ` (`asymmetryHexagon`) with vertices `𝒜(0, 0)`, `ℬ(1/3, 0)`,
  `𝒞(1/3, 1/6)`, `𝒟(3/10, 1/5)`, `ℰ(1/3, 1/3)`, and `ℱ(0, 1/4)`, its exact half-plane system,
  boundary segments, star-shaped outer-edge decomposition, non-convexity across the open segment
  `𝒞ℰ`, and planar Lebesgue area `17 / 180` (`85%` of `[0, 1 / 3]²`);
* the four attainment triangles `Δ_r¹, Δ_r², Δ_r³, Δ_r⁴` in `unitInterval × unitInterval`
  (`asymmetryTriangle1`–`asymmetryTriangle4`), their central-reflection and transposition
  symmetries, pairwise disjointness for `1 / 4 < r`, localization of points attaining `μ_T(C)` or
  `μ_R(C)`, and the elementary midpoint bound for `min(u + α, β - u)`.

## Main declarations

* `Papers.arxiv_2610_16631.copulaAsymmetrySet`,
  `Papers.arxiv_2610_16631.mem_copulaAsymmetrySet_iff`,
  `Papers.arxiv_2610_16631.copulaAsymmetrySet_subset_Icc`: joint radial-asymmetry and
  non-exchangeability locus `Ω_{R, T}` and its inclusion in `[0, 1 / 3] × [0, 1 / 3]`.
* `Papers.arxiv_2610_16631.hexVertexA`–`Papers.arxiv_2610_16631.hexVertexF`,
  `Papers.arxiv_2610_16631.asymmetryHexagon`, `Papers.arxiv_2610_16631.mem_asymmetryHexagon_iff`:
  the six hexagon vertices, the four-triangle union definition of `𝒜ℬ𝒞𝒟ℰℱ`, and its
  linear-inequality characterization.
* `Papers.arxiv_2610_16631.exists_smul_mem_outerEdges_of_mem_asymmetryHexagon`,
  `Papers.arxiv_2610_16631.not_convex_asymmetryHexagon`,
  `Papers.arxiv_2610_16631.disjoint_asymmetryHexagon_openSegment_CE`,
  `Papers.arxiv_2610_16631.measurableSet_asymmetryHexagon`,
  `Papers.arxiv_2610_16631.volume_asymmetryHexagon`,
  `Papers.arxiv_2610_16631.volume_asymmetryHexagon_eq_ratio`: radial outer-edge parameterization,
  non-convexity and notch exclusion, Borel measurability, and exact planar area `17 / 180`.
* `Papers.arxiv_2610_16631.asymmetryTriangle1`–`Papers.arxiv_2610_16631.asymmetryTriangle4`,
  `Papers.arxiv_2610_16631.pairwise_disjoint_asymmetryTriangle`,
  `Papers.arxiv_2610_16631.mem_asymmetryTriangle_of_le_abs_sub_swap`,
  `Papers.arxiv_2610_16631.mem_asymmetryTriangle_of_abs_sub_swap_eq`,
  `Papers.arxiv_2610_16631.mem_asymmetryTriangle_of_le_abs_sub_survival`,
  `Papers.arxiv_2610_16631.mem_asymmetryTriangle_of_abs_sub_survival_eq`,
  `Papers.arxiv_2610_16631.min_add_sub_le_avg`: attainment triangles on `[0, 1]²`, localization of
  asymmetry-attaining points, and the linear min-average inequality.

## Source correspondence

Corresponds to `arXiv:2610.16631v1`:
* Sections 1 and 3, Theorem 3.1:
  `Papers.arxiv_2610_16631.copulaAsymmetrySet`,
  `Papers.arxiv_2610_16631.copulaAsymmetrySet_subset_Icc`,
  `Papers.arxiv_2610_16631.hexVertexA`–`Papers.arxiv_2610_16631.hexVertexF`,
  `Papers.arxiv_2610_16631.asymmetryHexagon`, `Papers.arxiv_2610_16631.mem_asymmetryHexagon_iff`,
  `Papers.arxiv_2610_16631.exists_smul_mem_outerEdges_of_mem_asymmetryHexagon`,
  `Papers.arxiv_2610_16631.not_convex_asymmetryHexagon`,
  `Papers.arxiv_2610_16631.disjoint_asymmetryHexagon_openSegment_CE`.
* Lemma 3.2:
  `Papers.arxiv_2610_16631.asymmetryTriangle1`–`Papers.arxiv_2610_16631.asymmetryTriangle4`,
  `Papers.arxiv_2610_16631.pairwise_disjoint_asymmetryTriangle`,
  `Papers.arxiv_2610_16631.mem_asymmetryTriangle_of_le_abs_sub_swap`,
  `Papers.arxiv_2610_16631.mem_asymmetryTriangle_of_abs_sub_swap_eq`,
  `Papers.arxiv_2610_16631.mem_asymmetryTriangle_of_le_abs_sub_survival`,
  `Papers.arxiv_2610_16631.mem_asymmetryTriangle_of_abs_sub_survival_eq`.
* Lemma 3.3: `Papers.arxiv_2610_16631.min_add_sub_le_avg`.
* Section 6: `Papers.arxiv_2610_16631.volume_asymmetryHexagon`,
  `Papers.arxiv_2610_16631.volume_asymmetryHexagon_eq_ratio`.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_16631

/-! ### 1. Joint Asymmetry Locus `Ω_{R, T}` -/

/-- The **joint asymmetry locus** `Ω_{R, T} = {(μ_R(C), μ_T(C)) : C : Copula}` of all pairs of
radial asymmetry and non-exchangeability attained by bivariate copulas. -/
def copulaAsymmetrySet : Set (ℝ × ℝ) :=
  Set.range fun C : Copula ↦ (C.radialAsymmetry, C.nonExchangeability)

/-- Definitional equation for `copulaAsymmetrySet` as the range of `C ↦ (μ_R(C), μ_T(C))`. -/
theorem copulaAsymmetrySet_def :
    copulaAsymmetrySet = Set.range fun C : Copula ↦ (C.radialAsymmetry, C.nonExchangeability) :=
  (rfl)

@[simp, grind =] theorem mem_copulaAsymmetrySet_iff {P : ℝ × ℝ} :
    P ∈ copulaAsymmetrySet ↔ ∃ C : Copula, (C.radialAsymmetry, C.nonExchangeability) = P :=
  Iff.rfl

/-- Every pair `(μ_R(C), μ_T(C))` belongs to `copulaAsymmetrySet`. -/
theorem apply_mem_copulaAsymmetrySet (C : Copula) :
    (C.radialAsymmetry, C.nonExchangeability) ∈ copulaAsymmetrySet :=
  ⟨C, rfl⟩

/-- Every point of `copulaAsymmetrySet` lies in the square `[0, 1 / 3] × [0, 1 / 3]`. -/
theorem copulaAsymmetrySet_subset_Icc :
    copulaAsymmetrySet ⊆ Set.Icc (0 : ℝ) (1 / 3) ×ˢ Set.Icc (0 : ℝ) (1 / 3) := by
  rintro _ ⟨C, rfl⟩
  exact ⟨C.radialAsymmetry_mem_Icc, C.nonExchangeability_mem_Icc⟩

/-! ### 2. Non-Convex Hexagon `𝒜ℬ𝒞𝒟ℰℱ` and Geometric API -/

/-- Vertex `𝒜 = (0, 0)` of the asymmetry hexagon. -/
def hexVertexA : ℝ × ℝ := (0, 0)

/-- Vertex `ℬ = (1 / 3, 0)` of the asymmetry hexagon. -/
def hexVertexB : ℝ × ℝ := (1 / 3, 0)

/-- Vertex `𝒞 = (1 / 3, 1 / 6)` of the asymmetry hexagon. -/
def hexVertexC : ℝ × ℝ := (1 / 3, 1 / 6)

/-- Vertex `𝒟 = (3 / 10, 1 / 5)` of the asymmetry hexagon. -/
def hexVertexD : ℝ × ℝ := (3 / 10, 1 / 5)

/-- Vertex `ℰ = (1 / 3, 1 / 3)` of the asymmetry hexagon. -/
def hexVertexE : ℝ × ℝ := (1 / 3, 1 / 3)

/-- Vertex `ℱ = (0, 1 / 4)` of the asymmetry hexagon. -/
def hexVertexF : ℝ × ℝ := (0, 1 / 4)

/-- Definitional coordinates `(0, 0)` of vertex `hexVertexA`. -/
theorem hexVertexA_def : hexVertexA = (0, 0) := (rfl)

/-- Definitional coordinates `(1 / 3, 0)` of vertex `hexVertexB`. -/
theorem hexVertexB_def : hexVertexB = (1 / 3, 0) := (rfl)

/-- Definitional coordinates `(1 / 3, 1 / 6)` of vertex `hexVertexC`. -/
theorem hexVertexC_def : hexVertexC = (1 / 3, 1 / 6) := (rfl)

/-- Definitional coordinates `(3 / 10, 1 / 5)` of vertex `hexVertexD`. -/
theorem hexVertexD_def : hexVertexD = (3 / 10, 1 / 5) := (rfl)

/-- Definitional coordinates `(1 / 3, 1 / 3)` of vertex `hexVertexE`. -/
theorem hexVertexE_def : hexVertexE = (1 / 3, 1 / 3) := (rfl)

/-- Definitional coordinates `(0, 1 / 4)` of vertex `hexVertexF`. -/
theorem hexVertexF_def : hexVertexF = (0, 1 / 4) := (rfl)

@[simp, grind =] theorem hexVertexA_fst : hexVertexA.1 = 0 := (rfl)
@[simp, grind =] theorem hexVertexA_snd : hexVertexA.2 = 0 := (rfl)
@[simp, grind =] theorem hexVertexB_fst : hexVertexB.1 = 1 / 3 := (rfl)
@[simp, grind =] theorem hexVertexB_snd : hexVertexB.2 = 0 := (rfl)
@[simp, grind =] theorem hexVertexC_fst : hexVertexC.1 = 1 / 3 := (rfl)
@[simp, grind =] theorem hexVertexC_snd : hexVertexC.2 = 1 / 6 := (rfl)
@[simp, grind =] theorem hexVertexD_fst : hexVertexD.1 = 3 / 10 := (rfl)
@[simp, grind =] theorem hexVertexD_snd : hexVertexD.2 = 1 / 5 := (rfl)
@[simp, grind =] theorem hexVertexE_fst : hexVertexE.1 = 1 / 3 := (rfl)
@[simp, grind =] theorem hexVertexE_snd : hexVertexE.2 = 1 / 3 := (rfl)
@[simp, grind =] theorem hexVertexF_fst : hexVertexF.1 = 0 := (rfl)
@[simp, grind =] theorem hexVertexF_snd : hexVertexF.2 = 1 / 4 := (rfl)

/-- The **non-convex asymmetry hexagon** `𝒜ℬ𝒞𝒟ℰℱ ⊆ ℝ × ℝ`, defined geometrically as the union of
the four planar triangles `𝒜ℬ𝒞`, `𝒜𝒞𝒟`, `𝒜𝒟ℰ`, and `𝒜ℰℱ` sharing apex `𝒜 = (0, 0)`. -/
def asymmetryHexagon : Set (ℝ × ℝ) :=
  convexHull ℝ {hexVertexA, hexVertexB, hexVertexC} ∪
    convexHull ℝ {hexVertexA, hexVertexC, hexVertexD} ∪
    convexHull ℝ {hexVertexA, hexVertexD, hexVertexE} ∪
    convexHull ℝ {hexVertexA, hexVertexE, hexVertexF}

/-- Definitional equation for `asymmetryHexagon` as the union of four convex-hull triangles. -/
theorem asymmetryHexagon_def :
    asymmetryHexagon =
      convexHull ℝ {hexVertexA, hexVertexB, hexVertexC} ∪
        convexHull ℝ {hexVertexA, hexVertexC, hexVertexD} ∪
        convexHull ℝ {hexVertexA, hexVertexD, hexVertexE} ∪
        convexHull ℝ {hexVertexA, hexVertexE, hexVertexF} := (rfl)

private lemma mem_convexHull_zero_pair_iff {v₁ v₂ x : ℝ × ℝ} :
    x ∈ convexHull ℝ {(0, 0), v₁, v₂} ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ x = a • v₁ + b • v₂ := by
  constructor
  · refine fun hx ↦ convexHull_min
      (t := {z : ℝ × ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ z = a • v₁ + b • v₂}) ?_ ?_ hx
    · rintro y (rfl | rfl | rfl)
      · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
    · rintro x₁ ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ x₂ ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ p q hp hq hpq
      refine ⟨p * a₁ + q * a₂, p * b₁ + q * b₂, by positivity, by positivity, ?_, ?_⟩
      · nlinarith
      · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ {(0, 0), v₁, v₂} :=
      subset_convexHull ℝ _ (by simp)
    have hv₁ : v₁ ∈ convexHull ℝ {(0, 0), v₁, v₂} := subset_convexHull ℝ _ (by simp)
    have hv₂ : v₂ ∈ convexHull ℝ {(0, 0), v₁, v₂} := subset_convexHull ℝ _ (by simp)
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hsum | hsum
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha0, hb0, zero_smul, zero_smul, add_zero]
      exact h0
    · have hy : (a / (a + b)) • v₁ + (b / (a + b)) • v₂ ∈ convexHull ℝ {(0, 0), v₁, v₂} :=
        convex_convexHull ℝ _ hv₁ hv₂ (div_nonneg ha hsum.le) (div_nonneg hb hsum.le)
          (by rw [← add_div, div_self hsum.ne'])
      have hx : (1 - (a + b)) • ((0 : ℝ), (0 : ℝ)) +
          (a + b) • ((a / (a + b)) • v₁ + (b / (a + b)) • v₂) ∈
          convexHull ℝ {(0, 0), v₁, v₂} :=
        convex_convexHull ℝ _ h0 hy (sub_nonneg.mpr hab) hsum.le (sub_add_cancel 1 (a + b))
      have heq : (1 - (a + b)) • ((0 : ℝ), (0 : ℝ)) +
          (a + b) • ((a / (a + b)) • v₁ + (b / (a + b)) • v₂) = a • v₁ + b • v₂ := by
        have hne : a + b ≠ 0 := hsum.ne'
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, mul_zero, zero_add] <;> field_simp
      rwa [heq] at hx

/-- Exact linear-inequality characterization of membership in `asymmetryHexagon`. -/
theorem mem_asymmetryHexagon_iff {P : ℝ × ℝ} :
    P ∈ asymmetryHexagon ↔
      0 ≤ P.1 ∧ P.1 ≤ 1 / 3 ∧ 0 ≤ P.2 ∧ P.2 ≤ 1 / 4 * P.1 + 1 / 4 ∧
        (P.2 ≤ 1 / 2 - P.1 ∨ 4 * P.1 - 1 ≤ P.2) := by
  rw [asymmetryHexagon_def, hexVertexA_def]
  simp only [Set.mem_union, mem_convexHull_zero_pair_iff]
  constructor
  · rintro (((⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩) |
        ⟨a, b, ha, hb, hab, rfl⟩) | ⟨a, b, ha, hb, hab, rfl⟩)
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        hexVertexB_fst, hexVertexB_snd, hexVertexC_fst, hexVertexC_snd]
      exact ⟨by linarith, by linarith, by linarith, by linarith, Or.inl (by linarith)⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        hexVertexC_fst, hexVertexC_snd, hexVertexD_fst, hexVertexD_snd]
      exact ⟨by linarith, by linarith, by linarith, by linarith, Or.inl (by linarith)⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        hexVertexD_fst, hexVertexD_snd, hexVertexE_fst, hexVertexE_snd]
      exact ⟨by linarith, by linarith, by linarith, by linarith, Or.inr (by linarith)⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        hexVertexE_fst, hexVertexE_snd, hexVertexF_fst, hexVertexF_snd]
      exact ⟨by linarith, by linarith, by linarith, by linarith, Or.inr (by linarith)⟩
  · rintro ⟨hx0, hx1, hy0, hy1, hnotch⟩
    rcases le_total P.2 (P.1 / 2) with h1 | h1
    · refine Or.inl (Or.inl (Or.inl ⟨3 * P.1 - 6 * P.2, 6 * P.2, by linarith, by linarith,
          by linarith, ?_⟩))
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        hexVertexB_fst, hexVertexB_snd, hexVertexC_fst, hexVertexC_snd] <;> ring
    · rcases le_total P.2 (2 / 3 * P.1) with h2 | h2
      · have hsum : P.1 + P.2 ≤ 1 / 2 := by
          rcases hnotch with hn | hn <;> linarith
        refine Or.inl (Or.inl (Or.inr ⟨12 * P.1 - 18 * P.2, 20 * P.2 - 10 * P.1, by linarith,
            by linarith, by linarith, ?_⟩))
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          hexVertexC_fst, hexVertexC_snd, hexVertexD_fst, hexVertexD_snd] <;> ring
      · rcases le_total P.2 P.1 with h3 | h3
        · have hlow : 4 * P.1 - 1 ≤ P.2 := by
            rcases hnotch with hn | hn <;> linarith
          refine Or.inl (Or.inr ⟨10 * P.1 - 10 * P.2, 9 * P.2 - 6 * P.1, by linarith,
              by linarith, by linarith, ?_⟩)
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            hexVertexD_fst, hexVertexD_snd, hexVertexE_fst, hexVertexE_snd] <;> ring
        · refine Or.inr ⟨3 * P.1, 4 * P.2 - 4 * P.1, by linarith, by linarith, by linarith, ?_⟩
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            hexVertexE_fst, hexVertexE_snd, hexVertexF_fst, hexVertexF_snd] <;> ring

/-- Vertex `𝒜` belongs to `asymmetryHexagon`. -/
theorem hexVertexA_mem_asymmetryHexagon : hexVertexA ∈ asymmetryHexagon := by
  rw [mem_asymmetryHexagon_iff]; norm_num [hexVertexA_def]

/-- Vertex `ℬ` belongs to `asymmetryHexagon`. -/
theorem hexVertexB_mem_asymmetryHexagon : hexVertexB ∈ asymmetryHexagon := by
  rw [mem_asymmetryHexagon_iff]; norm_num [hexVertexB_def]

/-- Vertex `𝒞` belongs to `asymmetryHexagon`. -/
theorem hexVertexC_mem_asymmetryHexagon : hexVertexC ∈ asymmetryHexagon := by
  rw [mem_asymmetryHexagon_iff]; norm_num [hexVertexC_def]

/-- Vertex `𝒟` belongs to `asymmetryHexagon`. -/
theorem hexVertexD_mem_asymmetryHexagon : hexVertexD ∈ asymmetryHexagon := by
  rw [mem_asymmetryHexagon_iff]; norm_num [hexVertexD_def]

/-- Vertex `ℰ` belongs to `asymmetryHexagon`. -/
theorem hexVertexE_mem_asymmetryHexagon : hexVertexE ∈ asymmetryHexagon := by
  rw [mem_asymmetryHexagon_iff]; norm_num [hexVertexE_def]

/-- Vertex `ℱ` belongs to `asymmetryHexagon`. -/
theorem hexVertexF_mem_asymmetryHexagon : hexVertexF ∈ asymmetryHexagon := by
  rw [mem_asymmetryHexagon_iff]; norm_num [hexVertexF_def]

/-- Boundary edge `𝒜ℬ` is contained in `asymmetryHexagon`. -/
theorem segment_AB_subset_asymmetryHexagon : segment ℝ hexVertexA hexVertexB ⊆ asymmetryHexagon :=
  ((convex_convexHull ℝ {hexVertexA, hexVertexB, hexVertexC}).segment_subset
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))).trans
    (((Set.subset_union_left).trans Set.subset_union_left).trans Set.subset_union_left)

/-- Boundary edge `ℬ𝒞` is contained in `asymmetryHexagon`. -/
theorem segment_BC_subset_asymmetryHexagon : segment ℝ hexVertexB hexVertexC ⊆ asymmetryHexagon :=
  ((convex_convexHull ℝ {hexVertexA, hexVertexB, hexVertexC}).segment_subset
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))).trans
    (((Set.subset_union_left).trans Set.subset_union_left).trans Set.subset_union_left)

/-- Boundary edge `𝒞𝒟` is contained in `asymmetryHexagon`. -/
theorem segment_CD_subset_asymmetryHexagon : segment ℝ hexVertexC hexVertexD ⊆ asymmetryHexagon :=
  ((convex_convexHull ℝ {hexVertexA, hexVertexC, hexVertexD}).segment_subset
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))).trans
    (((Set.subset_union_right).trans Set.subset_union_left).trans Set.subset_union_left)

/-- Boundary edge `𝒟ℰ` is contained in `asymmetryHexagon`. -/
theorem segment_DE_subset_asymmetryHexagon : segment ℝ hexVertexD hexVertexE ⊆ asymmetryHexagon :=
  ((convex_convexHull ℝ {hexVertexA, hexVertexD, hexVertexE}).segment_subset
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))).trans
    ((Set.subset_union_right).trans Set.subset_union_left)

/-- Boundary edge `ℰℱ` is contained in `asymmetryHexagon`. -/
theorem segment_EF_subset_asymmetryHexagon : segment ℝ hexVertexE hexVertexF ⊆ asymmetryHexagon :=
  ((convex_convexHull ℝ {hexVertexA, hexVertexE, hexVertexF}).segment_subset
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))).trans
    Set.subset_union_right

/-- Boundary edge `ℱ𝒜` is contained in `asymmetryHexagon`. -/
theorem segment_FA_subset_asymmetryHexagon : segment ℝ hexVertexF hexVertexA ⊆ asymmetryHexagon :=
  ((convex_convexHull ℝ {hexVertexA, hexVertexE, hexVertexF}).segment_subset
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))).trans
    Set.subset_union_right

/-- The asymmetry hexagon `𝒜ℬ𝒞𝒟ℰℱ` is contained in `[0, 1 / 3] × [0, 1 / 3]`. -/
theorem asymmetryHexagon_subset_Icc :
    asymmetryHexagon ⊆ Set.Icc (0 : ℝ) (1 / 3) ×ˢ Set.Icc (0 : ℝ) (1 / 3) := by
  intro P hP
  rcases mem_asymmetryHexagon_iff.mp hP with ⟨hx0, hx1, hy0, hy1, _⟩
  exact ⟨⟨hx0, hx1⟩, ⟨hy0, by linarith⟩⟩

private lemma exists_smul_mem_segment_of_mem_convexHull_zero {v₁ v₂ P : ℝ × ℝ}
    (hP : P ∈ convexHull ℝ {(0, 0), v₁, v₂}) :
    ∃ T ∈ segment ℝ v₁ v₂, ∃ t : unitInterval, P = (t : ℝ) • T := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_convexHull_zero_pair_iff.mp hP
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hsum | hsum
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    exact ⟨v₁, left_mem_segment ℝ v₁ v₂, 0, by simp [ha0, hb0]⟩
  · refine ⟨(a / (a + b)) • v₁ + (b / (a + b)) • v₂,
      ⟨a / (a + b), b / (a + b), div_nonneg ha hsum.le, div_nonneg hb hsum.le,
        by rw [← add_div, div_self hsum.ne'], rfl⟩,
      ⟨a + b, hsum.le, hab⟩, ?_⟩
    have hne : a + b ≠ 0 := hsum.ne'
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> field_simp

/-- Every point of `asymmetryHexagon` is a `[0, 1]`-scalar multiple of a point on the union of the
four outer edges `ℬ𝒞 ∪ 𝒞𝒟 ∪ 𝒟ℰ ∪ ℰℱ`. -/
theorem exists_smul_mem_outerEdges_of_mem_asymmetryHexagon {P : ℝ × ℝ}
    (hP : P ∈ asymmetryHexagon) :
    ∃ T ∈ segment ℝ hexVertexB hexVertexC ∪ segment ℝ hexVertexC hexVertexD ∪
      segment ℝ hexVertexD hexVertexE ∪ segment ℝ hexVertexE hexVertexF,
      ∃ t : unitInterval, P = (t : ℝ) • T := by
  rw [asymmetryHexagon_def, hexVertexA_def] at hP
  rcases hP with (((h | h) | h) | h)
  · obtain ⟨T, hT, t, ht⟩ := exists_smul_mem_segment_of_mem_convexHull_zero h
    exact ⟨T, Or.inl (Or.inl (Or.inl hT)), t, ht⟩
  · obtain ⟨T, hT, t, ht⟩ := exists_smul_mem_segment_of_mem_convexHull_zero h
    exact ⟨T, Or.inl (Or.inl (Or.inr hT)), t, ht⟩
  · obtain ⟨T, hT, t, ht⟩ := exists_smul_mem_segment_of_mem_convexHull_zero h
    exact ⟨T, Or.inl (Or.inr hT), t, ht⟩
  · obtain ⟨T, hT, t, ht⟩ := exists_smul_mem_segment_of_mem_convexHull_zero h
    exact ⟨T, Or.inr hT, t, ht⟩

/-- The asymmetry hexagon is disjoint from the open line segment joining `𝒞(1 / 3, 1 / 6)` and
`ℰ(1 / 3, 1 / 3)`. -/
theorem disjoint_asymmetryHexagon_openSegment_CE :
    Disjoint asymmetryHexagon (openSegment ℝ hexVertexC hexVertexE) := by
  rw [Set.disjoint_left]
  rintro P hP ⟨a, b, ha, hb, hab, rfl⟩
  rcases mem_asymmetryHexagon_iff.mp hP with ⟨_, _, _, _, hnotch⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    hexVertexC_fst, hexVertexC_snd, hexVertexE_fst, hexVertexE_snd] at hnotch
  rcases hnotch with hn | hn <;> linarith

/-- The asymmetry hexagon `𝒜ℬ𝒞𝒟ℰℱ` is not convex. -/
theorem not_convex_asymmetryHexagon : ¬ Convex ℝ asymmetryHexagon := by
  intro hconv
  have hsub : openSegment ℝ hexVertexC hexVertexE ⊆ asymmetryHexagon :=
    (openSegment_subset_segment ℝ hexVertexC hexVertexE).trans
      (hconv.segment_subset hexVertexC_mem_asymmetryHexagon hexVertexE_mem_asymmetryHexagon)
  have hmid : ((1 / 3 : ℝ), (1 / 4 : ℝ)) ∈ openSegment ℝ hexVertexC hexVertexE :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        hexVertexC_fst, hexVertexC_snd, hexVertexE_fst, hexVertexE_snd] <;> norm_num⟩
  exact Set.disjoint_left.mp disjoint_asymmetryHexagon_openSegment_CE (hsub hmid) hmid

private def outerTrapezoid : Set (ℝ × ℝ) :=
  {P | 0 ≤ P.1 ∧ P.1 ≤ 1 / 3 ∧ 0 ≤ P.2 ∧ P.2 ≤ 1 / 4 * P.1 + 1 / 4}

private def hexagonNotch : Set (ℝ × ℝ) :=
  {P | 3 / 10 < P.1 ∧ P.1 ≤ 1 / 3 ∧ 1 / 2 - P.1 < P.2 ∧ P.2 < 4 * P.1 - 1}

/-- The asymmetry hexagon `𝒜ℬ𝒞𝒟ℰℱ` is Borel-measurable in `ℝ × ℝ`. -/
theorem measurableSet_asymmetryHexagon : MeasurableSet asymmetryHexagon := by
  have heq : asymmetryHexagon =
      {P : ℝ × ℝ | 0 ≤ P.1} ∩ {P | P.1 ≤ 1 / 3} ∩ {P | 0 ≤ P.2} ∩
        {P | P.2 ≤ 1 / 4 * P.1 + 1 / 4} ∩
        ({P | P.2 ≤ 1 / 2 - P.1} ∪ {P | 4 * P.1 - 1 ≤ P.2}) := by
    ext P; simp only [mem_asymmetryHexagon_iff, Set.mem_inter_iff, Set.mem_union,
      Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  exact (((((isClosed_le continuous_const continuous_fst).measurableSet.inter
    (isClosed_le continuous_fst continuous_const).measurableSet).inter
    (isClosed_le continuous_const continuous_snd).measurableSet).inter
    (isClosed_le continuous_snd
      ((continuous_const.mul continuous_fst).add continuous_const)).measurableSet).inter
    ((isClosed_le continuous_snd (continuous_const.sub continuous_fst)).measurableSet.union
      (isClosed_le ((continuous_const.mul continuous_fst).sub continuous_const)
        continuous_snd).measurableSet))

private lemma measurableSet_hexagonNotch : MeasurableSet hexagonNotch := by
  have heq : hexagonNotch =
      {P : ℝ × ℝ | 3 / 10 < P.1} ∩ {P | P.1 ≤ 1 / 3} ∩
        {P | 1 / 2 - P.1 < P.2} ∩ {P | P.2 < 4 * P.1 - 1} := by
    ext P; simp only [hexagonNotch, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  exact ((((isOpen_lt continuous_const continuous_fst).measurableSet.inter
    (isClosed_le continuous_fst continuous_const).measurableSet).inter
    (isOpen_lt (continuous_const.sub continuous_fst) continuous_snd).measurableSet).inter
    (isOpen_lt continuous_snd
      ((continuous_const.mul continuous_fst).sub continuous_const)).measurableSet)

private lemma measurableSet_outerTrapezoid : MeasurableSet outerTrapezoid := by
  have heq : outerTrapezoid =
      {P : ℝ × ℝ | 0 ≤ P.1} ∩ {P | P.1 ≤ 1 / 3} ∩ {P | 0 ≤ P.2} ∩
        {P | P.2 ≤ 1 / 4 * P.1 + 1 / 4} := by
    ext P; simp only [outerTrapezoid, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  exact ((((isClosed_le continuous_const continuous_fst).measurableSet.inter
    (isClosed_le continuous_fst continuous_const).measurableSet).inter
    (isClosed_le continuous_const continuous_snd).measurableSet).inter
    (isClosed_le continuous_snd
      ((continuous_const.mul continuous_fst).add continuous_const)).measurableSet)

private lemma disjoint_asymmetryHexagon_hexagonNotch : Disjoint asymmetryHexagon hexagonNotch := by
  rw [Set.disjoint_left]
  rintro P hP ⟨_, _, h1, h2⟩
  rcases (mem_asymmetryHexagon_iff.mp hP).2.2.2.2 with hn | hn <;> linarith

private lemma asymmetryHexagon_union_hexagonNotch :
    asymmetryHexagon ∪ hexagonNotch = outerTrapezoid := by
  ext P
  simp only [Set.mem_union, mem_asymmetryHexagon_iff, hexagonNotch, outerTrapezoid,
    Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hx0, hx1, hy0, hy1, _⟩ | ⟨hx0, hx1, hy0, hy1⟩)
    · exact ⟨hx0, hx1, hy0, hy1⟩
    · exact ⟨by linarith, hx1, by linarith, by linarith⟩
  · rintro ⟨hx0, hx1, hy0, hy1⟩
    rcases le_or_gt P.2 (1 / 2 - P.1) with h1 | h1
    · exact Or.inl ⟨hx0, hx1, hy0, hy1, Or.inl h1⟩
    · rcases le_or_gt (4 * P.1 - 1) P.2 with h2 | h2
      · exact Or.inl ⟨hx0, hx1, hy0, hy1, Or.inr h2⟩
      · exact Or.inr ⟨by linarith, hx1, h1, h2⟩

private lemma volume_outerTrapezoid :
    MeasureTheory.volume outerTrapezoid = ENNReal.ofReal (7 / 72) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_outerTrapezoid]
  have hfib : (fun x : ℝ ↦ MeasureTheory.volume (Prod.mk x ⁻¹' outerTrapezoid)) =
      (Set.Icc (0 : ℝ) (1 / 3)).indicator (fun x ↦ ENNReal.ofReal (1 / 4 * x + 1 / 4)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) (1 / 3)
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' outerTrapezoid = Set.Icc 0 (1 / 4 * x + 1 / 4) := by
        ext y
        simp only [Set.mem_preimage, outerTrapezoid, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hx.1, hx.2, h.1, h.2⟩⟩
      rw [hpre, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' outerTrapezoid = ∅ := by
        ext y; simp only [Set.mem_preimage, outerTrapezoid, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        intro h; exact hx ⟨h.1, h.2.1⟩
      rw [hpre, measure_empty]
  rw [hfib, lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun x : ℝ ↦ 1 / 4 * x + 1 / 4) (Set.Icc 0 (1 / 3)) :=
    ((continuous_const.mul continuous_id).add continuous_const).integrableOn_Icc
  have hnn : 0 ≤ᶠ[ae (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (1 / 3)))]
      fun x : ℝ ↦ 1 / 4 * x + 1 / 4 :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
      change (0 : ℝ) ≤ 1 / 4 * x + 1 / 4
      linarith [hx.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  congr 1
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 / 4 * x).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]; norm_num

private lemma volume_hexagonNotch :
    MeasureTheory.volume hexagonNotch = ENNReal.ofReal (1 / 360) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_hexagonNotch]
  have hfib : (fun x : ℝ ↦ MeasureTheory.volume (Prod.mk x ⁻¹' hexagonNotch)) =
      (Set.Ioc (3 / 10 : ℝ) (1 / 3)).indicator (fun x ↦ ENNReal.ofReal (5 * x - 3 / 2)) := by
    ext x
    by_cases hx : x ∈ Set.Ioc (3 / 10 : ℝ) (1 / 3)
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' hexagonNotch = Set.Ioo (1 / 2 - x) (4 * x - 1) := by
        ext y
        simp only [Set.mem_preimage, hexagonNotch, Set.mem_ofPred_eq, Set.mem_Ioo]
        exact ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hx.1, hx.2, h.1, h.2⟩⟩
      rw [hpre, Real.volume_Ioo]
      congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' hexagonNotch = ∅ := by
        ext y; simp only [Set.mem_preimage, hexagonNotch, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        intro h; exact hx ⟨h.1, h.2.1⟩
      rw [hpre, measure_empty]
  rw [hfib, lintegral_indicator measurableSet_Ioc]
  have hint : IntegrableOn (fun x : ℝ ↦ 5 * x - 3 / 2) (Set.Ioc (3 / 10) (1 / 3)) :=
    ((continuous_const.mul continuous_id).sub continuous_const).integrableOn_Ioc
  have hnn : 0 ≤ᶠ[ae (MeasureTheory.volume.restrict (Set.Ioc (3 / 10 : ℝ) (1 / 3)))]
      fun x : ℝ ↦ 5 * x - 3 / 2 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
      change (0 : ℝ) ≤ 5 * x - 3 / 2
      linarith [hx.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le (by norm_num : (3 / 10 : ℝ) ≤ 1 / 3)]
  congr 1
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ ↦ 5 * x).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]; norm_num

/-- The planar Lebesgue area of `asymmetryHexagon` equals `17 / 180`. -/
theorem volume_asymmetryHexagon : MeasureTheory.volume asymmetryHexagon = 17 / 180 := by
  have hunion : MeasureTheory.volume asymmetryHexagon + MeasureTheory.volume hexagonNotch =
      MeasureTheory.volume outerTrapezoid := by
    rw [← measure_union disjoint_asymmetryHexagon_hexagonNotch measurableSet_hexagonNotch,
      asymmetryHexagon_union_hexagonNotch]
  rw [volume_hexagonNotch, volume_outerTrapezoid] at hunion
  have hgoal : ENNReal.ofReal (17 / 180) + ENNReal.ofReal (1 / 360) = ENNReal.ofReal (7 / 72) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; norm_num
  have heq : MeasureTheory.volume asymmetryHexagon = ENNReal.ofReal (17 / 180) :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hunion.trans hgoal.symm)
  rw [heq, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

/-- The planar Lebesgue area of `asymmetryHexagon` equals `85%` of the bounding square
`[0, 1 / 3] × [0, 1 / 3]`. -/
theorem volume_asymmetryHexagon_eq_ratio :
    MeasureTheory.volume asymmetryHexagon =
      (85 / 100 : ENNReal) *
        MeasureTheory.volume (Set.Icc (0 : ℝ) (1 / 3) ×ˢ Set.Icc (0 : ℝ) (1 / 3)) := by
  rw [volume_asymmetryHexagon, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
  have h17 : (17 / 180 : ENNReal) = ENNReal.ofReal (17 / 180) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have h85 : (85 / 100 : ENNReal) = ENNReal.ofReal (85 / 100) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [h17, h85, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; norm_num

/-! ### 3. Attainment Triangles `Δ_r¹`–`Δ_r⁴` and Preliminary Bounds -/

/-- Lower-left attainment triangle
`Δ_r¹ = {(u, v) ∈ [0, 1]² : r ≤ u, r ≤ v, u + v ≤ 1 - r}`. -/
def asymmetryTriangle1 (r : ℝ) : Set (unitInterval × unitInterval) :=
  {p | r ≤ p.1 ∧ r ≤ p.2 ∧ (p.1 : ℝ) + p.2 ≤ 1 - r}

/-- Upper-left attainment triangle
`Δ_r² = {(u, v) ∈ [0, 1]² : r ≤ u, v ≤ 1 - r, r ≤ v - u}`. -/
def asymmetryTriangle2 (r : ℝ) : Set (unitInterval × unitInterval) :=
  {p | r ≤ p.1 ∧ (p.2 : ℝ) ≤ 1 - r ∧ r ≤ (p.2 : ℝ) - p.1}

/-- Upper-right attainment triangle
`Δ_r³ = {(u, v) ∈ [0, 1]² : u ≤ 1 - r, v ≤ 1 - r, 1 + r ≤ u + v}`. -/
def asymmetryTriangle3 (r : ℝ) : Set (unitInterval × unitInterval) :=
  {p | (p.1 : ℝ) ≤ 1 - r ∧ (p.2 : ℝ) ≤ 1 - r ∧ 1 + r ≤ (p.1 : ℝ) + p.2}

/-- Lower-right attainment triangle
`Δ_r⁴ = {(u, v) ∈ [0, 1]² : u ≤ 1 - r, r ≤ v, r ≤ u - v}`. -/
def asymmetryTriangle4 (r : ℝ) : Set (unitInterval × unitInterval) :=
  {p | (p.1 : ℝ) ≤ 1 - r ∧ r ≤ p.2 ∧ r ≤ (p.1 : ℝ) - p.2}

/-- Definitional formula for the lower-left attainment triangle `asymmetryTriangle1 r`. -/
theorem asymmetryTriangle1_def (r : ℝ) :
    asymmetryTriangle1 r = {p | r ≤ p.1 ∧ r ≤ p.2 ∧ (p.1 : ℝ) + p.2 ≤ 1 - r} := (rfl)

/-- Definitional formula for the upper-left attainment triangle `asymmetryTriangle2 r`. -/
theorem asymmetryTriangle2_def (r : ℝ) :
    asymmetryTriangle2 r = {p | r ≤ p.1 ∧ (p.2 : ℝ) ≤ 1 - r ∧ r ≤ (p.2 : ℝ) - p.1} := (rfl)

/-- Definitional formula for the upper-right attainment triangle `asymmetryTriangle3 r`. -/
theorem asymmetryTriangle3_def (r : ℝ) :
    asymmetryTriangle3 r = {p | (p.1 : ℝ) ≤ 1 - r ∧ (p.2 : ℝ) ≤ 1 - r ∧ 1 + r ≤ (p.1 : ℝ) + p.2} :=
  (rfl)

/-- Definitional formula for the lower-right attainment triangle `asymmetryTriangle4 r`. -/
theorem asymmetryTriangle4_def (r : ℝ) :
    asymmetryTriangle4 r = {p | (p.1 : ℝ) ≤ 1 - r ∧ r ≤ p.2 ∧ r ≤ (p.1 : ℝ) - p.2} := (rfl)

@[simp, grind =] theorem mem_asymmetryTriangle1_iff {r : ℝ} {p : unitInterval × unitInterval} :
    p ∈ asymmetryTriangle1 r ↔ r ≤ p.1 ∧ r ≤ p.2 ∧ (p.1 : ℝ) + p.2 ≤ 1 - r := Iff.rfl

@[simp, grind =] theorem mem_asymmetryTriangle2_iff {r : ℝ} {p : unitInterval × unitInterval} :
    p ∈ asymmetryTriangle2 r ↔ r ≤ p.1 ∧ (p.2 : ℝ) ≤ 1 - r ∧ r ≤ (p.2 : ℝ) - p.1 := Iff.rfl

@[simp, grind =] theorem mem_asymmetryTriangle3_iff {r : ℝ} {p : unitInterval × unitInterval} :
    p ∈ asymmetryTriangle3 r ↔
      (p.1 : ℝ) ≤ 1 - r ∧ (p.2 : ℝ) ≤ 1 - r ∧ 1 + r ≤ (p.1 : ℝ) + p.2 := Iff.rfl

@[simp, grind =] theorem mem_asymmetryTriangle4_iff {r : ℝ} {p : unitInterval × unitInterval} :
    p ∈ asymmetryTriangle4 r ↔ (p.1 : ℝ) ≤ 1 - r ∧ r ≤ p.2 ∧ r ≤ (p.1 : ℝ) - p.2 := Iff.rfl

/-- Central reflection `(u, v) ↦ (1 - u, 1 - v)` interchanges `Δ_r¹` and `Δ_r³`. -/
theorem symm_mem_asymmetryTriangle1_iff {r : ℝ} {u v : unitInterval} :
    (unitInterval.symm u, unitInterval.symm v) ∈ asymmetryTriangle1 r ↔
      (u, v) ∈ asymmetryTriangle3 r := by
  simp only [mem_asymmetryTriangle1_iff, mem_asymmetryTriangle3_iff, unitInterval.coe_symm_eq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Central reflection `(u, v) ↦ (1 - u, 1 - v)` interchanges `Δ_r³` and `Δ_r¹`. -/
theorem symm_mem_asymmetryTriangle3_iff {r : ℝ} {u v : unitInterval} :
    (unitInterval.symm u, unitInterval.symm v) ∈ asymmetryTriangle3 r ↔
      (u, v) ∈ asymmetryTriangle1 r := by
  rw [← symm_mem_asymmetryTriangle1_iff, unitInterval.symm_symm, unitInterval.symm_symm]

/-- Central reflection `(u, v) ↦ (1 - u, 1 - v)` interchanges `Δ_r²` and `Δ_r⁴`. -/
theorem symm_mem_asymmetryTriangle2_iff {r : ℝ} {u v : unitInterval} :
    (unitInterval.symm u, unitInterval.symm v) ∈ asymmetryTriangle2 r ↔
      (u, v) ∈ asymmetryTriangle4 r := by
  simp only [mem_asymmetryTriangle2_iff, mem_asymmetryTriangle4_iff, unitInterval.coe_symm_eq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Central reflection `(u, v) ↦ (1 - u, 1 - v)` interchanges `Δ_r⁴` and `Δ_r²`. -/
theorem symm_mem_asymmetryTriangle4_iff {r : ℝ} {u v : unitInterval} :
    (unitInterval.symm u, unitInterval.symm v) ∈ asymmetryTriangle4 r ↔
      (u, v) ∈ asymmetryTriangle2 r := by
  rw [← symm_mem_asymmetryTriangle2_iff, unitInterval.symm_symm, unitInterval.symm_symm]

/-- Coordinate swap `(u, v) ↦ (v, u)` interchanges `Δ_r²` and `Δ_r⁴`. -/
theorem swap_mem_asymmetryTriangle2_iff {r : ℝ} {u v : unitInterval} :
    (v, u) ∈ asymmetryTriangle2 r ↔ (u, v) ∈ asymmetryTriangle4 r := by
  simp only [mem_asymmetryTriangle2_iff, mem_asymmetryTriangle4_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, h3⟩

/-- For `1 / 4 < r`, the four attainment triangles `Δ_r¹, Δ_r², Δ_r³, Δ_r⁴` are pairwise
disjoint. -/
theorem pairwise_disjoint_asymmetryTriangle {r : ℝ} (hr : 1 / 4 < r) :
    Pairwise (Disjoint on ![asymmetryTriangle1 r, asymmetryTriangle2 r,
      asymmetryTriangle3 r, asymmetryTriangle4 r]) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro p hp₁ hp₂
  fin_cases i <;> fin_cases j <;> try exact hij rfl
  all_goals
    dsimp [asymmetryTriangle1, asymmetryTriangle2, asymmetryTriangle3, asymmetryTriangle4]
      at hp₁ hp₂
    linarith

/-- Any point `(u, v) ∈ [0, 1]²` where `|C(u, v) - Cᵀ(u, v)| ≥ t` belongs to `Δ_t² ∪ Δ_t⁴`. -/
theorem mem_asymmetryTriangle_of_le_abs_sub_swap {C : Copula} {t : ℝ} {u v : unitInterval}
    (huv : t ≤ |C u v - C.swap u v|) :
    (u, v) ∈ asymmetryTriangle2 t ∪ asymmetryTriangle4 t := by
  rw [Copula.swap_apply] at huv
  have hle := huv.trans (abs_sub_swap_le_maxNonExchangeabilityFun C u v)
  rw [maxNonExchangeabilityFun_eq, le_min_iff, le_min_iff, le_min_iff, le_min_iff] at hle
  rcases hle with ⟨⟨⟨htu, htv⟩, ⟨htu1, htv1⟩⟩, htdiff⟩
  rcases le_total (u : ℝ) v with hord | hord
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hord)] at htdiff
    exact Or.inl ⟨htu, by linarith, htdiff⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hord)] at htdiff
    exact Or.inr ⟨by linarith, htv, htdiff⟩

/-- Any point `(u, v) ∈ [0, 1]²` attaining `|C(u, v) - Cᵀ(u, v)| = μ_T(C)` lies in
`Δ_{μ_T(C)}² ∪ Δ_{μ_T(C)}⁴`. -/
theorem mem_asymmetryTriangle_of_abs_sub_swap_eq (C : Copula) {u v : unitInterval}
    (huv : |C u v - C.swap u v| = C.nonExchangeability) :
    (u, v) ∈ asymmetryTriangle2 C.nonExchangeability ∪
      asymmetryTriangle4 C.nonExchangeability :=
  mem_asymmetryTriangle_of_le_abs_sub_swap huv.ge

/-- Any point `(u, v) ∈ [0, 1]²` where `|C(u, v) - Ĉ(u, v)| ≥ r` belongs to
`Δ_r¹ ∪ Δ_r² ∪ Δ_r³ ∪ Δ_r⁴`. -/
theorem mem_asymmetryTriangle_of_le_abs_sub_survival {C : Copula} {r : ℝ} {u v : unitInterval}
    (huv : r ≤ |C u v - C.survival u v|) :
    (u, v) ∈ asymmetryTriangle1 r ∪ asymmetryTriangle2 r ∪
      asymmetryTriangle3 r ∪ asymmetryTriangle4 r := by
  have hle := huv.trans (abs_sub_survival_le_maxRadialAsymmetryFun C u v)
  rw [maxRadialAsymmetryFun_eq, le_min_iff, le_min_iff, le_min_iff, le_min_iff, le_max_iff] at hle
  rcases hle with ⟨⟨⟨hru, hrv⟩, ⟨hru1, hrv1⟩⟩, hrdiff | hrsum⟩
  · rcases le_total (u : ℝ) v with hord | hord
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hord)] at hrdiff
      exact Or.inl (Or.inl (Or.inr ⟨hru, by linarith, hrdiff⟩))
    · rw [abs_of_nonneg (sub_nonneg.mpr hord)] at hrdiff
      exact Or.inr ⟨by linarith, hrv, hrdiff⟩
  · rcases le_total ((u : ℝ) + v - 1) 0 with hsum | hsum
    · rw [abs_of_nonpos hsum] at hrsum
      exact Or.inl (Or.inl (Or.inl ⟨hru, hrv, by linarith⟩))
    · rw [abs_of_nonneg hsum] at hrsum
      exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)

/-- Any point `(u, v) ∈ [0, 1]²` attaining `|C(u, v) - Ĉ(u, v)| = μ_R(C)` lies in
`Δ_{μ_R(C)}¹ ∪ Δ_{μ_R(C)}² ∪ Δ_{μ_R(C)}³ ∪ Δ_{μ_R(C)}⁴`. -/
theorem mem_asymmetryTriangle_of_abs_sub_survival_eq (C : Copula) {u v : unitInterval}
    (huv : |C u v - C.survival u v| = C.radialAsymmetry) :
    (u, v) ∈ asymmetryTriangle1 C.radialAsymmetry ∪
      asymmetryTriangle2 C.radialAsymmetry ∪
      asymmetryTriangle3 C.radialAsymmetry ∪
      asymmetryTriangle4 C.radialAsymmetry :=
  mem_asymmetryTriangle_of_le_abs_sub_survival huv.ge

/-- For all `u, α, β ∈ ℝ`, the minimum of `u + α` and `β - u` is at most `(α + β) / 2`. -/
theorem min_add_sub_le_avg (u α β : ℝ) : min (u + α) (β - u) ≤ (α + β) / 2 := by
  linarith [min_le_left (u + α) (β - u), min_le_right (u + α) (β - u)]

end Papers.arxiv_2610_16631
