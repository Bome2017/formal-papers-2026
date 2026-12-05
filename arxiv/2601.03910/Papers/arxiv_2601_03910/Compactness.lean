module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Conti, Patrizio Frosini, Nicola
   Quercioli, "An Algebraic Representation Theorem for Linear GENEOs in Machine Learning",
   arXiv:2601.03910 (v3), https://arxiv.org/abs/2601.03910. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03910.OrbitBasis
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Data.Fintype.BigOperators

/-!
# Compactness and Convexity of the Space of Linear GENEOs

Formalization of Theorem 6.3 and the unit-sphere metric Remark 6.4 from Section 6 of
Francesco Conti, Patrizio Frosini, and Nicola Quercioli, *An Algebraic Representation Theorem for
Linear GENEOs in Machine Learning* (`arXiv:2601.03910v3`):

1. **Continuous linear map `geneoCLM` and Lipschitz bound**:
   `geneoCLM μ : (X → ℝ) →L[ℝ] (Y → ℝ)` and `norm_geneoCLM_sub_le`
   (`‖geneoCLM μ₁ - geneoCLM μ₂‖ ≤ ∑ h, |μ₁ {h} - μ₂ {h}|`).
2. **Compactness, convexity, and convex hull (Theorem 6.3)**:
   `linearGENEOSet T`, unconditional `linearGENEOSet_isCompact` and `linearGENEOSet_convex`, the
   measure-unit-ball image identity `geneoCLM_image_permutantMeasureUnitBall_eq`, symmetric
   $\ell^1$-ball identity `l1_ball_eq_convexHull_pm`, and polytope characterization
   `linearGENEOSet_eq_convexHull` under `IsTransitiveOnTarget T` and `[Nonempty (Y → X)]`.
3. **Unit-sphere metric remark (Remark 6.4)**: `opNorm_eq_sSup_unitSphere`,
   `dist_eq_sSup_unitSphere`, and `mapsTo_unitSphere_closedBall`.

## Main declarations

- `Papers.arxiv_2601_03910.geneoCLM`, `Papers.arxiv_2601_03910.geneoCLM_apply`,
  `Papers.arxiv_2601_03910.geneoCLM_add`, `Papers.arxiv_2601_03910.geneoCLM_smul`,
  `Papers.arxiv_2601_03910.geneoCLM_sum`, `Papers.arxiv_2601_03910.norm_geneoCLM_le`,
  `Papers.arxiv_2601_03910.norm_geneoCLM_sub_le`
- `Papers.arxiv_2601_03910.linearGENEOSet`,
  `Papers.arxiv_2601_03910.mem_linearGENEOSet_iff`,
  `Papers.arxiv_2601_03910.linearGENEOSet_isCompact`,
  `Papers.arxiv_2601_03910.linearGENEOSet_convex`,
  `Papers.arxiv_2601_03910.orbitGeneratorSet`,
  `Papers.arxiv_2601_03910.l1_ball_eq_convexHull_pm`,
  `Papers.arxiv_2601_03910.geneoCLM_image_permutantMeasureUnitBall_eq`,
  `Papers.arxiv_2601_03910.linearGENEOSet_eq_convexHull`
- `Papers.arxiv_2601_03910.opNorm_eq_sSup_unitSphere`,
  `Papers.arxiv_2601_03910.dist_eq_sSup_unitSphere`,
  `Papers.arxiv_2601_03910.mapsTo_unitSphere_closedBall`

## Source correspondence

- `main_arxiv.tex` (`arXiv:2601.03910v3`), Section 6:
  - Theorem 6.3: `Papers.arxiv_2601_03910.norm_geneoCLM_sub_le`,
    `Papers.arxiv_2601_03910.linearGENEOSet_isCompact`,
    `Papers.arxiv_2601_03910.linearGENEOSet_convex`,
    `Papers.arxiv_2601_03910.geneoCLM_image_permutantMeasureUnitBall_eq`,
    `Papers.arxiv_2601_03910.l1_ball_eq_convexHull_pm`,
    `Papers.arxiv_2601_03910.linearGENEOSet_eq_convexHull`.
  - Remark 6.4 (unit-sphere metric):
    `Papers.arxiv_2601_03910.opNorm_eq_sSup_unitSphere`,
    `Papers.arxiv_2601_03910.dist_eq_sSup_unitSphere`,
    `Papers.arxiv_2601_03910.mapsTo_unitSphere_closedBall`.
-/

@[expose] public section

namespace Papers.arxiv_2601_03910

open Finset Function MeasureTheory

/-! ### 1. Continuous linear operators `geneoCLM` and Theorem 6.3 -/

section CompactnessAndConvexity

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}

/-- Continuous linear map `(X → ℝ) →L[ℝ] (Y → ℝ)` induced by a finite signed measure `μ` on
`Y → X`. -/
noncomputable def geneoCLM (μ : @SignedMeasure (Y → X) ⊤) : (X → ℝ) →L[ℝ] (Y → ℝ) where
  toFun φ :=
    let _ : DecidableEq Y := Classical.decEq Y
    geneoOfMeasure μ φ
  map_add' φ₁ φ₂ := by
    let _ : DecidableEq Y := Classical.decEq Y
    exact (geneoOfMeasure_isLinearMap μ).map_add φ₁ φ₂
  map_smul' c φ := by
    let _ : DecidableEq Y := Classical.decEq Y
    exact (geneoOfMeasure_isLinearMap μ).map_smul c φ
  cont := by
    let _ : DecidableEq Y := Classical.decEq Y
    let L : (X → ℝ) →ₗ[ℝ] (Y → ℝ) := (geneoOfMeasure_isLinearMap μ).mk' (geneoOfMeasure μ)
    exact AddMonoidHomClass.continuous_of_bound L (∑ h : Y → X, |μ {h}|)
      (fun φ ↦ norm_geneoOfMeasure_le μ φ)

@[simp]
theorem geneoCLM_apply [DecidableEq Y] (μ : @SignedMeasure (Y → X) ⊤) (φ : X → ℝ) :
    geneoCLM μ φ = geneoOfMeasure μ φ := by
  ext y
  change (let _ : DecidableEq Y := Classical.decEq Y; geneoOfMeasure μ φ y) =
    geneoOfMeasure μ φ y
  simp only [geneoOfMeasure_apply]
  rw [congrArg (@Finset.univ (Y → X)) (Subsingleton.elim _ _)]

/-- Additivity of `geneoCLM` in the signed measure `μ`. -/
theorem geneoCLM_add (μ₁ μ₂ : @SignedMeasure (Y → X) ⊤) :
    geneoCLM (μ₁ + μ₂) = geneoCLM μ₁ + geneoCLM μ₂ := by
  classical
  ext φ y
  simp only [add_apply, Pi.add_apply, geneoCLM_apply, geneoOfMeasure_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  ring

/-- Scalar homogeneity of `geneoCLM` in the signed measure `μ`. -/
theorem geneoCLM_smul (c : ℝ) (μ : @SignedMeasure (Y → X) ⊤) :
    geneoCLM (c • μ) = c • geneoCLM μ := by
  classical
  ext φ y
  simp only [smul_apply, Pi.smul_apply, smul_eq_mul, geneoCLM_apply,
    geneoOfMeasure_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  ring

/-- Finite-sum linearity of `geneoCLM` in the signed measure. -/
theorem geneoCLM_sum {ι : Type*} (t : Finset ι) (f : ι → @SignedMeasure (Y → X) ⊤) :
    geneoCLM (∑ i ∈ t, f i) = ∑ i ∈ t, geneoCLM (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    ext φ y
    simp only [Finset.sum_empty, zero_apply, Pi.zero_apply, geneoCLM_apply,
      geneoOfMeasure_apply, mul_zero, Finset.sum_const_zero]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, geneoCLM_add, ih, Finset.sum_insert hi]

/-- Operator norm bound `‖geneoCLM μ‖ ≤ ∑ h, |μ {h}|`. -/
theorem norm_geneoCLM_le [DecidableEq Y] (μ : @SignedMeasure (Y → X) ⊤) :
    ‖geneoCLM μ‖ ≤ ∑ h : Y → X, |μ {h}| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
  intro φ
  rw [geneoCLM_apply]
  exact norm_geneoOfMeasure_le μ φ

/-- Continuity / Lipschitz bound `‖geneoCLM μ₁ - geneoCLM μ₂‖ ≤ ∑ h, |μ₁ {h} - μ₂ {h}|`. -/
theorem norm_geneoCLM_sub_le [DecidableEq Y] (μ₁ μ₂ : @SignedMeasure (Y → X) ⊤) :
    ‖geneoCLM μ₁ - geneoCLM μ₂‖ ≤ ∑ h : Y → X, |μ₁ {h} - μ₂ {h}| := by
  have hsub : geneoCLM μ₁ - geneoCLM μ₂ = geneoCLM (μ₁ - μ₂) := by
    ext φ y
    simp only [sub_apply, Pi.sub_apply, geneoCLM_apply, geneoOfMeasure_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    change φ (h y) * μ₁ {h} - φ (h y) * μ₂ {h} = φ (h y) * (μ₁ {h} - μ₂ {h})
    ring
  rw [hsub]
  refine (norm_geneoCLM_le (μ₁ - μ₂)).trans_eq ?_
  refine Finset.sum_congr rfl fun h _ ↦ rfl

/-- The space $\mathcal{F}^T_{\mathrm{lin}}$ of all linear GENEOs `(F, T)` viewed in the normed
space `(X → ℝ) →L[ℝ] (Y → ℝ)` equipped with the operator norm. -/
def linearGENEOSet (T : G →* K) : Set ((X → ℝ) →L[ℝ] (Y → ℝ)) :=
  {F | IsLinearGENEO T F}

@[simp]
theorem mem_linearGENEOSet_iff (T : G →* K) (F : (X → ℝ) →L[ℝ] (Y → ℝ)) :
    F ∈ linearGENEOSet T ↔ IsLinearGENEO T F :=
  Iff.rfl

/-- `linearGENEOSet T` is contained in the closed unit ball of `(X → ℝ) →L[ℝ] (Y → ℝ)`. -/
theorem linearGENEOSet_subset_closedBall (T : G →* K) :
    linearGENEOSet T ⊆ Metric.closedBall (0 : (X → ℝ) →L[ℝ] (Y → ℝ)) 1 := by
  intro F hF
  rw [Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound F zero_le_one fun φ ↦ ?_
  rw [one_mul]
  exact (isNonExpansive_iff_norm_le_of_isLinearMap F.toLinearMap.isLinear).mp
    (mem_linearGENEOSet_iff T F |>.mp hF).2 φ

/-- `linearGENEOSet T` is closed in `(X → ℝ) →L[ℝ] (Y → ℝ)`. -/
theorem linearGENEOSet_isClosed (T : G →* K) :
    IsClosed (linearGENEOSet T) := by
  have heq : linearGENEOSet T =
      (⋂ (φ : X → ℝ) (g : G),
        {F : (X → ℝ) →L[ℝ] (Y → ℝ) | F (φ ∘ (g : Equiv.Perm X)) = F φ ∘ (T g : Equiv.Perm Y)}) ∩
      Metric.closedBall (0 : (X → ℝ) →L[ℝ] (Y → ℝ)) 1 := by
    ext F
    simp only [mem_linearGENEOSet_iff, isLinearGENEO_iff, isLinearGEO_iff, isGroupEquivariant_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      ContinuousLinearMap.opNorm_le_iff zero_le_one, one_mul]
    have hlin : IsLinearMap ℝ (⇑F) := ⟨F.map_add, F.map_smul⟩
    rw [isNonExpansive_iff_norm_le_of_isLinearMap hlin]
    exact ⟨fun ⟨⟨_, hEq⟩, hne⟩ ↦ ⟨hEq, hne⟩, fun ⟨hEq, hne⟩ ↦ ⟨⟨hlin, hEq⟩, hne⟩⟩
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun φ ↦ isClosed_iInter fun g ↦ ?_)
    Metric.isClosed_closedBall
  have hc1 : Continuous (fun F : (X → ℝ) →L[ℝ] (Y → ℝ) ↦ F (φ ∘ (g : Equiv.Perm X))) :=
    (ContinuousLinearMap.apply ℝ (Y → ℝ) (φ ∘ (g : Equiv.Perm X))).continuous
  have hc2 : Continuous (fun F : (X → ℝ) →L[ℝ] (Y → ℝ) ↦ F φ ∘ (T g : Equiv.Perm Y)) :=
    continuous_pi fun y ↦
      ((ContinuousLinearMap.proj ((T g : Equiv.Perm Y) y)).comp
        (ContinuousLinearMap.apply ℝ (Y → ℝ) φ)).continuous
  exact isClosed_eq hc1 hc2

/-- `linearGENEOSet T` is compact in `(X → ℝ) →L[ℝ] (Y → ℝ)` for every homomorphism `T : G →* K`.
-/
theorem linearGENEOSet_isCompact (T : G →* K) :
    IsCompact (linearGENEOSet T) :=
  (isCompact_closedBall (0 : (X → ℝ) →L[ℝ] (Y → ℝ)) 1).of_isClosed_subset
    (linearGENEOSet_isClosed T) (linearGENEOSet_subset_closedBall T)

/-- `linearGENEOSet T` is convex in `(X → ℝ) →L[ℝ] (Y → ℝ)` for every homomorphism `T : G →* K`.
-/
theorem linearGENEOSet_convex (T : G →* K) :
    Convex ℝ (linearGENEOSet T) := by
  intro F₁ hF₁ F₂ hF₂ a b ha hb hab
  rw [mem_linearGENEOSet_iff, isLinearGENEO_iff, isLinearGEO_iff]
  have h1 := (mem_linearGENEOSet_iff T F₁).mp hF₁
  have h2 := (mem_linearGENEOSet_iff T F₂).mp hF₂
  have hlin : IsLinearMap ℝ (⇑(a • F₁ + b • F₂)) :=
    ⟨(a • F₁ + b • F₂).map_add, (a • F₁ + b • F₂).map_smul⟩
  refine ⟨⟨hlin, fun φ g ↦ ?_⟩, ?_⟩
  · ext y
    simp only [add_apply, smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    have hg1 := congr_fun (h1.1.2 φ g) y
    have hg2 := congr_fun (h2.1.2 φ g) y
    simp only [Function.comp_apply] at hg1 hg2
    rw [hg1, hg2]
  · rw [isNonExpansive_iff_norm_le_of_isLinearMap hlin]
    intro φ
    have hlin1 : IsLinearMap ℝ (⇑F₁) := ⟨F₁.map_add, F₁.map_smul⟩
    have hlin2 : IsLinearMap ℝ (⇑F₂) := ⟨F₂.map_add, F₂.map_smul⟩
    have hn1 := (isNonExpansive_iff_norm_le_of_isLinearMap hlin1).mp h1.2 φ
    have hn2 := (isNonExpansive_iff_norm_le_of_isLinearMap hlin2).mp h2.2 φ
    calc
      ‖(a • F₁ + b • F₂) φ‖
        = ‖a • F₁ φ + b • F₂ φ‖ := rfl
      _ ≤ ‖a • F₁ φ‖ + ‖b • F₂ φ‖ := norm_add_le _ _
      _ = a * ‖F₁ φ‖ + b * ‖F₂ φ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * ‖φ‖ + b * ‖φ‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hn1 ha) (mul_le_mul_of_nonneg_left hn2 hb)
      _ = ‖φ‖ := by rw [← add_mul, hab, one_mul]

/-- The image of the $\ell^1$ unit ball of generalized $T$-permutant measures under `geneoCLM`
coincides with `linearGENEOSet T` when `T(G)` acts transitively on `Y`. -/
theorem geneoCLM_image_permutantMeasureUnitBall_eq [DecidableEq Y] {T : G →* K}
    (htrans : IsTransitiveOnTarget T) :
    geneoCLM '' {μ : @SignedMeasure (Y → X) ⊤ |
      IsTPermutantMeasure T μ ∧ ∑ h : Y → X, |μ {h}| ≤ 1} = linearGENEOSet T := by
  ext F
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_linearGENEOSet_iff,
    isLinearGENEO_iff_exists_permutantMeasure htrans (⇑F)]
  constructor
  · rintro ⟨μ, ⟨hμ, hnorm⟩, rfl⟩
    exact ⟨μ, hμ, fun φ ↦ (geneoCLM_apply μ φ), hnorm⟩
  · rintro ⟨μ, hμ, hEq, hnorm⟩
    refine ⟨μ, ⟨hμ, hnorm⟩, ?_⟩
    ext φ y
    rw [geneoCLM_apply, ← hEq φ]

/-- The symmetric set of normalized orbit-indicator generators
`{ ± |o|⁻¹ • F_{ν_o} | o : PermutantOrbit T }`. -/
noncomputable def orbitGeneratorSet (T : G →* K) : Set ((X → ℝ) →L[ℝ] (Y → ℝ)) :=
  { ((orbitCard T o : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o)) | o : PermutantOrbit T } ∪
    { -((orbitCard T o : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o)) | o : PermutantOrbit T }

/-- Every positive normalized orbit generator belongs to `linearGENEOSet T`. -/
theorem orbitGenerator_mem_linearGENEOSet (T : G →* K) (o : PermutantOrbit T) :
    ((orbitCard T o : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o)) ∈ linearGENEOSet T := by
  classical
  let μ := (orbitCard T o : ℝ)⁻¹ • orbitIndicatorMeasure T o
  have hμ : IsTPermutantMeasure T μ :=
    (permutantMeasureSubmodule T).smul_mem _ (isTPermutantMeasure_orbitIndicatorMeasure T o)
  have hnorm : ∑ h : Y → X, |μ {h}| ≤ 1 := by
    have hcard_pos : (0 : ℝ) < (orbitCard T o : ℝ) := Nat.cast_pos.mpr (orbitCard_pos T o)
    calc
      ∑ h : Y → X, |μ {h}|
        = ∑ h : Y → X, (orbitCard T o : ℝ)⁻¹ * |orbitIndicatorMeasure T o {h}| := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [show μ {h} = (orbitCard T o : ℝ)⁻¹ * orbitIndicatorMeasure T o {h} from rfl,
            abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
      _ = (orbitCard T o : ℝ)⁻¹ * ∑ h : Y → X, |orbitIndicatorMeasure T o {h}| :=
          (Finset.mul_sum _ _ _).symm
      _ = (orbitCard T o : ℝ)⁻¹ * (orbitCard T o : ℝ) := by
          rw [sum_abs_orbitIndicatorMeasure T o]
      _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
      _ ≤ 1 := le_rfl
  rw [mem_linearGENEOSet_iff]
  have heq : ⇑((orbitCard T o : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o)) =
      geneoOfMeasure μ := by
    ext φ y
    rw [← geneoCLM_smul, geneoCLM_apply]
  rw [heq]
  exact geneoOfMeasure_isLinearGENEO hμ hnorm

/-- Every element of `orbitGeneratorSet T` belongs to `linearGENEOSet T`. -/
theorem orbitGeneratorSet_subset_linearGENEOSet (T : G →* K) :
    orbitGeneratorSet T ⊆ linearGENEOSet T := by
  rintro F (⟨o, rfl⟩ | ⟨o, rfl⟩)
  · exact orbitGenerator_mem_linearGENEOSet T o
  · have hpos := (mem_linearGENEOSet_iff T _).mp (orbitGenerator_mem_linearGENEOSet T o)
    let G₁ := (orbitCard T o : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o)
    let G₀ := -G₁
    change G₀ ∈ linearGENEOSet T
    have hlinG : IsLinearMap ℝ (⇑G₀) := ⟨G₀.map_add, G₀.map_smul⟩
    have hlinP : IsLinearMap ℝ (⇑G₁) := ⟨G₁.map_add, G₁.map_smul⟩
    rw [mem_linearGENEOSet_iff, isLinearGENEO_iff, isLinearGEO_iff]
    refine ⟨⟨hlinG, fun φ g ↦ ?_⟩, ?_⟩
    · ext y
      have hg := congr_fun (hpos.1.2 φ g) y
      simp only [G₀, G₁, neg_apply, Pi.neg_apply, Function.comp_apply] at hg ⊢
      rw [hg]
    · rw [isNonExpansive_iff_norm_le_of_isLinearMap hlinG]
      intro φ
      have hn := (isNonExpansive_iff_norm_le_of_isLinearMap hlinP).mp hpos.2 φ
      simpa [G₀, G₁, neg_apply, norm_neg] using hn

/-- Symmetric $\ell^1$-ball equals convex hull of `{± v i}` in any real vector space over a
nonempty finite index type `ι`. -/
theorem l1_ball_eq_convexHull_pm {ι E : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup E] [Module ℝ E] (v : ι → E) :
    {x : E | ∃ c : ι → ℝ, ∑ i : ι, |c i| ≤ 1 ∧ x = ∑ i : ι, c i • v i} =
      convexHull ℝ (Set.range v ∪ Set.range (-v)) := by
  classical
  let S : Set E := Set.range v ∪ Set.range (-v)
  let C : Set E := {x : E | ∃ c : ι → ℝ, ∑ i : ι, |c i| ≤ 1 ∧ x = ∑ i : ι, c i • v i}
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro x ⟨c, hc_le, rfl⟩
    let a₀ : ι → ℝ := fun i ↦ max (c i) 0
    let b₀ : ι → ℝ := fun i ↦ max (-c i) 0
    have ha₀_nn : ∀ i, 0 ≤ a₀ i := fun i ↦ le_max_right _ _
    have hb₀_nn : ∀ i, 0 ≤ b₀ i := fun i ↦ le_max_right _ _
    have hsplit : ∀ i, a₀ i - b₀ i = c i := fun i ↦ by
      simp only [a₀, b₀]
      rcases le_total (c i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have habs : ∀ i, a₀ i + b₀ i = |c i| := fun i ↦ by
      simp only [a₀, b₀]
      rcases le_total (c i) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    let r : ℝ := 1 - ∑ i : ι, |c i|
    have hr_nn : 0 ≤ r := sub_nonneg.mpr hc_le
    let n : ℝ := (Fintype.card ι : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    let δ : ℝ := r / (2 * n)
    have hδ_nn : 0 ≤ δ := div_nonneg hr_nn (by positivity)
    let a : ι → ℝ := fun i ↦ a₀ i + δ
    let b : ι → ℝ := fun i ↦ b₀ i + δ
    let w : ι ⊕ ι → ℝ := Sum.elim a b
    let z : ι ⊕ ι → E := Sum.elim v (-v)
    refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
    · rintro (i | i)
      · exact add_nonneg (ha₀_nn i) hδ_nn
      · exact add_nonneg (hb₀_nn i) hδ_nn
    · calc
        ∑ j : ι ⊕ ι, w j = (∑ i : ι, a i) + ∑ i : ι, b i := Fintype.sum_sum_type _
        _ = ∑ i : ι, (a i + b i) := (Finset.sum_add_distrib).symm
        _ = ∑ i : ι, (|c i| + 2 * δ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [a, b, ← habs i]
            ring
        _ = (∑ i : ι, |c i|) + ∑ _i : ι, (2 * δ) := Finset.sum_add_distrib
        _ = (∑ i : ι, |c i|) + n * (2 * (r / (2 * n))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ = 1 := by
            have hn_ne : n ≠ 0 := hn_pos.ne'
            dsimp [r]
            field_simp [hn_ne]
            ring
    · rintro (i | i)
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · calc
        ∑ j : ι ⊕ ι, w j • z j
          = (∑ i : ι, a i • v i) + ∑ i : ι, b i • (-v i) := Fintype.sum_sum_type _
        _ = ∑ i : ι, (a i • v i + b i • (-v i)) := (Finset.sum_add_distrib).symm
        _ = ∑ i : ι, c i • v i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
            have hdiff : a i - b i = c i := by
              dsimp [a, b]
              linarith [hsplit i]
            rw [hdiff]
  · rintro x (⟨i₀, rfl⟩ | ⟨i₀, rfl⟩)
    · refine ⟨fun i ↦ if i = i₀ then 1 else 0, ?_, ?_⟩
      · simp_rw [apply_ite abs]
        simp
      · simp
    · refine ⟨fun i ↦ if i = i₀ then -1 else 0, ?_, ?_⟩
      · simp_rw [apply_ite abs]
        simp
      · simp [Pi.neg_apply]
  · rintro x₁ ⟨c₁, hc₁, rfl⟩ x₂ ⟨c₂, hc₂, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a * c₁ i + b * c₂ i, ?_, ?_⟩
    · calc
        ∑ i : ι, |a * c₁ i + b * c₂ i|
          ≤ ∑ i : ι, (|a * c₁ i| + |b * c₂ i|) :=
            Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
        _ = a * (∑ i : ι, |c₁ i|) + b * ∑ i : ι, |c₂ i| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
              (Finset.sum_congr rfl fun i _ ↦ ?_)
            · rw [abs_mul, abs_of_nonneg ha]
            · rw [abs_mul, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hc₁ ha) (mul_le_mul_of_nonneg_left hc₂ hb)
        _ = 1 := by linarith
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, add_smul]

/-- When `T(G)` acts transitively on `Y` and `Y → X` is nonempty, `linearGENEOSet T` coincides with
the convex hull of `orbitGeneratorSet T`. -/
theorem linearGENEOSet_eq_convexHull {T : G →* K} (htrans : IsTransitiveOnTarget T)
    [Nonempty (Y → X)] :
    linearGENEOSet T = convexHull ℝ (orbitGeneratorSet T) := by
  classical
  let v : PermutantOrbit T → ((X → ℝ) →L[ℝ] (Y → ℝ)) :=
    fun o ↦ (orbitCard T o : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o)
  have hgen : orbitGeneratorSet T = Set.range v ∪ Set.range (-v) := by
    ext F
    simp only [orbitGeneratorSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_range, Pi.neg_apply, v]
  rw [hgen, ← l1_ball_eq_convexHull_pm v]
  ext F
  rw [mem_linearGENEOSet_iff, isLinearGENEO_iff_exists_orbitIndicator_sum htrans (⇑F),
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, hnorm⟩
    refine ⟨fun o ↦ a o * (orbitCard T o : ℝ), ?_, ?_⟩
    · calc
        ∑ o : PermutantOrbit T, |a o * (orbitCard T o : ℝ)|
          = ∑ o : PermutantOrbit T, |a o| * (orbitCard T o : ℝ) := by
            refine Finset.sum_congr rfl fun o _ ↦ ?_
            have hnn : (0 : ℝ) ≤ (orbitCard T o : ℝ) := Nat.cast_nonneg _
            rw [abs_mul, abs_of_nonneg hnn]
        _ ≤ 1 := hnorm
    · ext φ y
      rw [ha φ]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, geneoCLM_apply, v]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      have hcard_ne : (orbitCard T o : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (orbitCard_pos T o).ne'
      calc
        a o * geneoOfMeasure (orbitIndicatorMeasure T o) φ y
          = (orbitCard T o : ℝ)⁻¹ * (orbitCard T o : ℝ) * a o *
              geneoOfMeasure (orbitIndicatorMeasure T o) φ y := by
            rw [inv_mul_cancel₀ hcard_ne, one_mul]
        _ = a o * (orbitCard T o : ℝ) *
              ((orbitCard T o : ℝ)⁻¹ * geneoOfMeasure (orbitIndicatorMeasure T o) φ y) := by ring
  · rintro ⟨c, hc_le, rfl⟩
    refine ⟨fun o ↦ c o * (orbitCard T o : ℝ)⁻¹, fun φ ↦ ?_, ?_⟩
    · ext y
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, geneoCLM_apply, v]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      ring
    · calc
        ∑ o : PermutantOrbit T, |c o * (orbitCard T o : ℝ)⁻¹| * (orbitCard T o : ℝ)
          = ∑ o : PermutantOrbit T, |c o| := by
            refine Finset.sum_congr rfl fun o _ ↦ ?_
            have hcard_pos : (0 : ℝ) < (orbitCard T o : ℝ) :=
              Nat.cast_pos.mpr (orbitCard_pos T o)
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le), mul_assoc,
              inv_mul_cancel₀ hcard_pos.ne', mul_one]
        _ ≤ 1 := hc_le

/-- The operator norm of `F : (X → ℝ) →L[ℝ] (Y → ℝ)` equals
`sSup ((fun φ ↦ ‖F φ‖) '' Metric.sphere 0 1)`. -/
theorem opNorm_eq_sSup_unitSphere (F : (X → ℝ) →L[ℝ] (Y → ℝ)) :
    ‖F‖ = sSup ((fun φ ↦ ‖F φ‖) '' Metric.sphere (0 : X → ℝ) 1) :=
  (ContinuousLinearMap.sSup_sphere_eq_norm F).symm

/-- The operator-norm distance between `F₁, F₂ : (X → ℝ) →L[ℝ] (Y → ℝ)` coincides with the uniform
supremum distance on `Metric.sphere (0 : X → ℝ) 1`. -/
theorem dist_eq_sSup_unitSphere (F₁ F₂ : (X → ℝ) →L[ℝ] (Y → ℝ)) :
    dist F₁ F₂ = sSup ((fun φ ↦ dist (F₁ φ) (F₂ φ)) '' Metric.sphere (0 : X → ℝ) 1) := by
  rw [dist_eq_norm, opNorm_eq_sSup_unitSphere (F₁ - F₂)]
  simp only [sub_apply, dist_eq_norm]

/-- Every `F ∈ linearGENEOSet T` maps the unit sphere `Metric.sphere (0 : X → ℝ) 1` into the
closed unit ball `Metric.closedBall (0 : Y → ℝ) 1`. -/
theorem mapsTo_unitSphere_closedBall {T : G →* K} {F : (X → ℝ) →L[ℝ] (Y → ℝ)}
    (hF : F ∈ linearGENEOSet T) :
    Set.MapsTo F (Metric.sphere (0 : X → ℝ) 1) (Metric.closedBall (0 : Y → ℝ) 1) := by
  intro φ hφ
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_sphere, dist_zero_right] at hφ
  have hlin : IsLinearMap ℝ (⇑F) := ⟨F.map_add, F.map_smul⟩
  have hne := (isNonExpansive_iff_norm_le_of_isLinearMap hlin).mp
    ((mem_linearGENEOSet_iff T F).mp hF).2 φ
  linarith

end CompactnessAndConvexity

end Papers.arxiv_2601_03910
