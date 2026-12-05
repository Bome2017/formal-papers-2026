module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Papers.arxiv_2608_14915.UltraValuations

import Mathlib.Analysis.MeanInequalities
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp
import TauCeti.CategoryTheory.Abelian.Images

/-!
# Norms on Abelian Categories

This module formalizes Section 4 of Agerberg–Chachólski–Kapatsori
(`arXiv:2608.14915v1`), developing norms and noise systems on abelian categories, their canonical
equivalence, homogeneous valuations, reconstruction of norms from push-out/pull-back non-expansive
and composition sub-additive valuations, the lattice of valuations with fixed norm and
`α`-combinations (including `L^p` examples), ultra norms, and preservation of epimorphisms by
`t`-shifts.

## Main declarations

- `Papers.arxiv_2608_14915.AbelianNorm`, `Papers.arxiv_2608_14915.NoiseSystem`,
  `Papers.arxiv_2608_14915.abelianNormEquivNoiseSystem`: norms and noise systems on an abelian
  category `M`, isomorphism invariance of norms, and the canonical bijection
  `AbelianNorm M ≃ NoiseSystem M`.
- `Papers.arxiv_2608_14915.AbelianNorm.toValuation`,
  `Papers.arxiv_2608_14915.IsHomogeneousValuation`,
  `Papers.arxiv_2608_14915.AbelianNorm.toValuation_injective`: homogeneous valuations associated
  with norms, uniqueness of the associated norm (`N X = ω (0 : 0 ⟶ X)`), and verification of
  push-out/pull-back non-expansiveness, composition sub-additivity, and monotonicity.
- `Papers.arxiv_2608_14915.normOfValuation`,
  `Papers.arxiv_2608_14915.Valuation.map_eq_normOfValuation_cokernel_of_mono`,
  `Papers.arxiv_2608_14915.Valuation.map_eq_normOfValuation_kernel_of_epi`,
  `Papers.arxiv_2608_14915.Valuation.normOfValuation_bounds`,
  `Papers.arxiv_2608_14915.Valuation.dist_normOfValuation_bounds`: reconstruction of a norm
  `N_ω` from a push-out/pull-back non-expansive, composition sub-additive valuation `ω` and the
  sandwich bounds `max (N_ω ker) (N_ω coker) ≤ ω ≤ N_ω ker + N_ω coker ≤ 2 * ω` and
  `d_ω ≤ d_{N_ω} ≤ 2 * d_ω`.
- `Papers.arxiv_2608_14915.FixedNormValuation`,
  `Papers.arxiv_2608_14915.Valuation.sSup`,
  `Papers.arxiv_2608_14915.maxNormValuation`, `Papers.arxiv_2608_14915.IsAlphaCombinationFun`,
  `Papers.arxiv_2608_14915.alphaValuation`, `Papers.arxiv_2608_14915.lpAlpha`,
  `Papers.arxiv_2608_14915.lpValuation`: complete lattice of valuations with fixed norm `N`,
  general `α`-combinations, and the `L^p` family for `p ≥ 1`.
- `Papers.arxiv_2608_14915.AbelianNorm.IsUltra`,
  `Papers.arxiv_2608_14915.AbelianNorm.biprod_mono_le_max_iff_map_biprod_eq_max`: ultra norms and
  characterization via `N (X ⊞ Y) = max (N X) (N Y)`.
- `Papers.arxiv_2608_14915.Valuation.isUltra_iff_normOfValuation_isUltra`,
  `Papers.arxiv_2608_14915.Valuation.tShiftObjIsoNormOfValuation`,
  `Papers.arxiv_2608_14915.Valuation.epi_tShiftMap_of_epi`: equivalence of ultra property for `ω`
  and `N_ω`, coinciding `t`-shifts, and preservation of epimorphisms by `t`-shifts.
- `Papers.arxiv_2608_14915.discreteNorm`, `Papers.arxiv_2608_14915.discreteNorm_isUltra`:
  non-vacuity witness exhibiting an ultra norm on any abelian category.

## Source correspondence

* Source file: `arxiv.tex` (`arXiv:2608.14915v1`):
  - `\label{adfsghdfgjh}`: `AbelianNorm`, `AbelianNorm.map_eq_of_iso`, `NoiseSystem`,
    `abelianNormEquivNoiseSystem`.
  - `\label{adgfadfhfg}`: `AbelianNorm.toValuation`, `IsHomogeneousValuation`,
    `AbelianNorm.toValuation_zero_left`, `AbelianNorm.toValuation_injective`.
  - `\label{asgsdfh}`: `AbelianNorm.toValuation_isPushoutNonExpansive`,
    `AbelianNorm.toValuation_isPullbackNonExpansive`,
    `AbelianNorm.toValuation_isCompSubadditive`, `AbelianNorm.toValuation_isMonotone`.
  - `\label{adsgdsjgk}`: `normOfValuation`,
    `Valuation.map_eq_normOfValuation_cokernel_of_mono`,
    `Valuation.map_eq_normOfValuation_kernel_of_epi`, `Valuation.normOfValuation_bounds`,
    `Valuation.dist_normOfValuation_bounds`.
  - Section 4.5 (lines 986–1006): `Valuation.sSup`, `FixedNormValuation`,
    `maxNormValuation`, `IsAlphaCombinationFun`, `alphaValuation`, `lpAlpha`,
    `isAlphaCombinationFun_lpAlpha`, `lpValuation`.
  - `\label{dlntbuzxwq}`: `AbelianNorm.IsUltra`,
    `AbelianNorm.biprod_mono_le_max_iff_map_biprod_eq_max`.
  - `\label{asdfdfghdfhsfgh}`: `Valuation.isUltra_iff_normOfValuation_isUltra`,
    `Valuation.tShiftObjIsoNormOfValuation`, `Valuation.epi_tShiftMap_of_epi`.

## Formalization Notes

* In `arxiv.tex` (`arXiv:2608.14915v1`, Section 4.5, line 998), the
  sub-additivity condition on `α : [0, ∞)^2 → [0, ∞)` is written with swapped second-pair
  indices as `α (x₁ + x₂, y₁ + y₂) ≤ α (x₁, x₂) + α (y₁, y₂)` (and labeled `(3)` a second time
  instead of `(4)`). For `p > 1`, `α (x, y) = (x^p + y^p)^(1/p)` fails this literal inequality
  (see `lpAlpha_two_not_literal_subadd` at `(x₁, x₂, y₁, y₂) = (1, 1, 0, 0)` where `2 > √2`).
  The intended condition used in `IsAlphaCombinationFun` and in the proof of composition
  sub-additivity of `alphaValuation` is `α (x₁ + x₂) (y₁ + y₂) ≤ α x₁ y₁ + α x₂ y₂`.
-/

@[expose] public section

open scoped NNReal ENNReal

noncomputable section

namespace Papers.arxiv_2608_14915

open CategoryTheory Limits ZeroObject

universe v u

section NormsAndNoise

/-- A norm on an abelian category `M`: a function `M → [0, ∞]` vanishing
at `0` and satisfying `max (N X) (N Z) ≤ N Y ≤ N X + N Z` for every short exact sequence
`0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`. -/
@[ext]
structure AbelianNorm (M : Type u) [Category.{v} M] [Abelian M] where
  /-- Underlying object weight function. -/
  toFun : M → ℝ≥0∞
  /-- Property (1): the zero object has norm `0`. -/
  map_zero : toFun 0 = 0
  /-- Property (2a): subobjects and quotients in a short exact sequence have norm at most the
  middle object. -/
  max_le_of_shortExact :
    ∀ {S : ShortComplex M}, S.ShortExact → max (toFun S.X₁) (toFun S.X₃) ≤ toFun S.X₂
  /-- Property (2b): the middle object in a short exact sequence has norm at most the sum of
  the outer objects. -/
  le_add_of_shortExact :
    ∀ {S : ShortComplex M}, S.ShortExact → toFun S.X₂ ≤ toFun S.X₁ + toFun S.X₃

namespace AbelianNorm

variable {M : Type u} [Category.{v} M] [Abelian M]

/-- Coercion from an `AbelianNorm` to its object function `M → ℝ≥0∞`. -/
instance instCoeFun : CoeFun (AbelianNorm M) (fun _ ↦ M → ℝ≥0∞) where
  coe N := N.toFun

lemma le_of_mono (N : AbelianNorm M) {X Y : M} (f : X ⟶ Y) [Mono f] : N X ≤ N Y := by
  let S : ShortComplex M := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel f
      mono_f := inferInstance
      epi_g := inferInstance }
  exact le_trans (le_max_left _ _) (N.max_le_of_shortExact hS)

lemma le_of_epi (N : AbelianNorm M) {Y Z : M} (g : Y ⟶ Z) [Epi g] : N Z ≤ N Y := by
  let S : ShortComplex M := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_kernel g
      mono_f := inferInstance
      epi_g := inferInstance }
  exact le_trans (le_max_right _ _) (N.max_le_of_shortExact hS)

/-- Iso-invariance of norms: isomorphic objects have equal norm. -/
theorem map_eq_of_iso (N : AbelianNorm M) {X Y : M} (e : X ≅ Y) : N X = N Y :=
  le_antisymm (N.le_of_mono e.hom) (N.le_of_epi e.hom)

@[simp]
lemma map_eq_zero_of_isZero (N : AbelianNorm M) {X : M} (hX : IsZero X) : N X = 0 := by
  rw [N.map_eq_of_iso (hX.isoZero), N.map_zero]

end AbelianNorm

/-- A noise system on an abelian category `M`: a right-continuous
increasing family `{𝒮_t}_{t ∈ [0, ∞)}` of collections of objects containing `0`, closed under
subobjects, quotients, and extensions. -/
@[ext]
structure NoiseSystem (M : Type u) [Category.{v} M] [Abelian M] where
  /-- Collections of objects at scale `t : ℝ≥0`. -/
  sets : ℝ≥0 → Set M
  /-- Property (1): `0 ∈ 𝒮_t` for every `t`. -/
  zero_mem : ∀ t : ℝ≥0, (0 : M) ∈ sets t
  /-- Property (2): `𝒮_s ⊆ 𝒮_t` for `s ≤ t`. -/
  mono_sets : ∀ {s t : ℝ≥0}, s ≤ t → sets s ⊆ sets t
  /-- Property (3a): for every short exact sequence `0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`, `Y ∈ 𝒮_t` implies
  `X ∈ 𝒮_t` and `Z ∈ 𝒮_t`. -/
  sub_and_quot_mem : ∀ {S : ShortComplex M} {t : ℝ≥0},
    S.ShortExact → S.X₂ ∈ sets t → S.X₁ ∈ sets t ∧ S.X₃ ∈ sets t
  /-- Property (3b): for every short exact sequence `0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`, `X ∈ 𝒮_t` and
  `Z ∈ 𝒮_s` imply `Y ∈ 𝒮_{t + s}`. -/
  ext_mem : ∀ {S : ShortComplex M} {t s : ℝ≥0},
    S.ShortExact → S.X₁ ∈ sets t → S.X₃ ∈ sets s → S.X₂ ∈ sets (t + s)
  /-- Property (4): right-continuity `𝒮_t = ⋂ s > t, 𝒮_s`. -/
  right_cont : ∀ t : ℝ≥0, sets t = ⋂ s ∈ Set.Ioi t, sets s

private lemma ennreal_le_coe_of_forall_gt {a : ℝ≥0∞} {t : ℝ≥0}
    (h : ∀ s : ℝ≥0, t < s → a ≤ (s : ℝ≥0∞)) : a ≤ (t : ℝ≥0∞) := by
  by_contra hlt
  rw [not_le] at hlt
  by_cases ha : a = ⊤
  · have htop : (⊤ : ℝ≥0∞) ≤ ((t + 1 : ℝ≥0) : ℝ≥0∞) := by
      simpa [ha] using h (t + 1) (lt_add_of_pos_right t zero_lt_one)
    exact ENNReal.coe_ne_top (top_le_iff.mp htop)
  · have hta : t < a.toNNReal := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal ha]
      exact hlt
    obtain ⟨s, hts, hsa⟩ := exists_between hta
    have hs := h s hts
    rw [← ENNReal.coe_toNNReal ha, ENNReal.coe_le_coe] at hs
    exact (lt_of_le_of_lt hs hsa).false

section

variable {M : Type u} [Category.{v} M] [Abelian M]

/-- Noise system associated with a norm `N`. -/
def AbelianNorm.toNoiseSystem (N : AbelianNorm M) : NoiseSystem M where
  sets t := { X : M | N X ≤ (t : ℝ≥0∞) }
  zero_mem t := by simp [N.map_zero]
  mono_sets hst X hX := le_trans hX (ENNReal.coe_le_coe.mpr hst)
  sub_and_quot_mem := fun {S t} hS hX₂ ↦
    have hmax := le_trans (N.max_le_of_shortExact hS) hX₂
    ⟨le_trans (le_max_left _ _) hmax, le_trans (le_max_right _ _) hmax⟩
  ext_mem := fun {S t s} hS hX₁ hX₃ ↦ by
    calc
      N S.X₂ ≤ N S.X₁ + N S.X₃ := N.le_add_of_shortExact hS
      _ ≤ _ := add_le_add hX₁ hX₃
  right_cont t := by
    ext X
    constructor
    · intro hX
      simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_ofPred_eq]
      intro s hs
      exact le_trans hX (ENNReal.coe_le_coe.mpr hs.le)
    · intro hX
      simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_ofPred_eq] at hX
      exact ennreal_le_coe_of_forall_gt hX

@[simp]
lemma AbelianNorm.mem_toNoiseSystem_sets (N : AbelianNorm M) (t : ℝ≥0) (X : M) :
    X ∈ N.toNoiseSystem.sets t ↔ N X ≤ (t : ℝ≥0∞) := Iff.rfl

lemma NoiseSystem.sInf_le_coe_iff (𝒮 : NoiseSystem M) (X : M) (t : ℝ≥0) :
    sInf (ENNReal.ofNNReal '' { r : ℝ≥0 | X ∈ 𝒮.sets r }) ≤ (t : ℝ≥0∞) ↔ X ∈ 𝒮.sets t := by
  constructor
  · intro hinf
    rw [𝒮.right_cont t]
    simp only [Set.mem_iInter, Set.mem_Ioi]
    intro s hts
    have hnot : ¬ ((s : ℝ≥0∞) ≤ sInf (ENNReal.ofNNReal '' { r : ℝ≥0 | X ∈ 𝒮.sets r })) :=
      fun hs ↦ not_le_of_gt (ENNReal.coe_lt_coe.mpr hts) (le_trans hs hinf)
    rw [le_sInf_iff] at hnot
    push Not at hnot
    obtain ⟨_, ⟨r, hr, rfl⟩, hrs⟩ := hnot
    exact 𝒮.mono_sets (ENNReal.coe_lt_coe.mp hrs).le hr
  · intro hXt
    exact sInf_le ⟨t, hXt, rfl⟩

/-- Norm associated with a noise system `𝒮`. -/
def NoiseSystem.toAbelianNorm (𝒮 : NoiseSystem M) : AbelianNorm M where
  toFun X := sInf (ENNReal.ofNNReal '' { r : ℝ≥0 | X ∈ 𝒮.sets r })
  map_zero := le_antisymm ((𝒮.sInf_le_coe_iff 0 0).mpr (𝒮.zero_mem 0)) zero_le
  max_le_of_shortExact := fun {S} hS ↦ by
    refine max_le ?_ ?_
    · refine le_of_not_gt fun hlt ↦ ?_
      by_cases h2 : sInf (ENNReal.ofNNReal '' { r : ℝ≥0 | S.X₂ ∈ 𝒮.sets r }) = ⊤
      · simp [h2] at hlt
      · set f2 := sInf (ENNReal.ofNNReal '' { r : ℝ≥0 | S.X₂ ∈ 𝒮.sets r })
        have hmem2 : S.X₂ ∈ 𝒮.sets f2.toNNReal :=
          (𝒮.sInf_le_coe_iff S.X₂ _).mp (by rw [ENNReal.coe_toNNReal h2])
        have hle1 : sInf (ENNReal.ofNNReal '' { r : ℝ≥0 | S.X₁ ∈ 𝒮.sets r }) ≤
            (f2.toNNReal : ℝ≥0∞) :=
          (𝒮.sInf_le_coe_iff S.X₁ _).mpr (𝒮.sub_and_quot_mem hS hmem2).1
        rw [ENNReal.coe_toNNReal h2] at hle1
        exact (lt_of_le_of_lt hle1 hlt).false
    · refine le_of_not_gt fun hlt ↦ ?_
      by_cases h2 : sInf (ENNReal.ofNNReal '' { r : ℝ≥0 | S.X₂ ∈ 𝒮.sets r }) = ⊤
      · simp [h2] at hlt
      · set f2 := sInf (ENNReal.ofNNReal '' { r : ℝ≥0 | S.X₂ ∈ 𝒮.sets r })
        have hmem2 : S.X₂ ∈ 𝒮.sets f2.toNNReal :=
          (𝒮.sInf_le_coe_iff S.X₂ _).mp (by rw [ENNReal.coe_toNNReal h2])
        have hle3 : sInf (ENNReal.ofNNReal '' { r : ℝ≥0 | S.X₃ ∈ 𝒮.sets r }) ≤
            (f2.toNNReal : ℝ≥0∞) :=
          (𝒮.sInf_le_coe_iff S.X₃ _).mpr (𝒮.sub_and_quot_mem hS hmem2).2
        rw [ENNReal.coe_toNNReal h2] at hle3
        exact (lt_of_le_of_lt hle3 hlt).false
  le_add_of_shortExact := fun {S} hS ↦ by
    set f1 := sInf (ENNReal.ofNNReal '' { r : ℝ≥0 | S.X₁ ∈ 𝒮.sets r })
    set f3 := sInf (ENNReal.ofNNReal '' { r : ℝ≥0 | S.X₃ ∈ 𝒮.sets r })
    by_cases h1 : f1 = ⊤
    · simp [h1]
    · by_cases h3 : f3 = ⊤
      · simp [h3]
      · have hmem1 : S.X₁ ∈ 𝒮.sets f1.toNNReal :=
          (𝒮.sInf_le_coe_iff S.X₁ _).mp (by rw [ENNReal.coe_toNNReal h1])
        have hmem3 : S.X₃ ∈ 𝒮.sets f3.toNNReal :=
          (𝒮.sInf_le_coe_iff S.X₃ _).mp (by rw [ENNReal.coe_toNNReal h3])
        have hle2 := (𝒮.sInf_le_coe_iff S.X₂ _).mpr (𝒮.ext_mem hS hmem1 hmem3)
        simpa [ENNReal.coe_toNNReal h1, ENNReal.coe_toNNReal h3] using hle2

lemma NoiseSystem.toAbelianNorm_le_coe_iff (𝒮 : NoiseSystem M) (X : M) (t : ℝ≥0) :
    𝒮.toAbelianNorm X ≤ (t : ℝ≥0∞) ↔ X ∈ 𝒮.sets t :=
  𝒮.sInf_le_coe_iff X t

end

/-- Canonical equivalence between norms and noise systems on an abelian category `M`. -/
def abelianNormEquivNoiseSystem (M : Type u) [Category.{v} M] [Abelian M] :
    AbelianNorm M ≃ NoiseSystem M where
  toFun := AbelianNorm.toNoiseSystem
  invFun := NoiseSystem.toAbelianNorm
  left_inv N := by
    ext X
    refine le_antisymm ?_ ?_
    · refine le_of_not_gt fun hlt ↦ ?_
      by_cases hN : N X = ⊤
      · simp [hN] at hlt
      · have hmem : X ∈ N.toNoiseSystem.sets (N X).toNNReal := by
          simp [ENNReal.coe_toNNReal hN]
        have hle := (N.toNoiseSystem.toAbelianNorm_le_coe_iff X (N X).toNNReal).mpr hmem
        rw [ENNReal.coe_toNNReal hN] at hle
        exact (lt_of_le_of_lt hle hlt).false
    · refine le_sInf ?_
      rintro _ ⟨r, hr, rfl⟩
      exact hr
  right_inv 𝒮 := by
    ext t X
    simp [NoiseSystem.toAbelianNorm_le_coe_iff]

end NormsAndNoise

section Homogeneous

variable {M : Type u} [Category.{v} M] [Abelian M]

/-- The homogeneous valuation associated with a norm `N`, defined by
`N f := N (kernel f) + N (cokernel f)`. -/
def AbelianNorm.toValuation (N : AbelianNorm M) : Valuation M where
  toFun f := N (kernel f) + N (cokernel f)
  map_iso f hf := by
    have := hf
    have hk : IsZero (kernel f) := KernelFork.IsLimit.isZero_of_mono (limit.isLimit _)
    have hc : IsZero (cokernel f) := CokernelCofork.IsColimit.isZero_of_epi (colimit.isColimit _)
    simp [hk, hc]
  map_zero_symm X Y := by
    have hkXY : N (kernel (0 : X ⟶ Y)) = N X := N.map_eq_of_iso kernelZeroIsoSource
    have hcXY : N (cokernel (0 : X ⟶ Y)) = N Y := N.map_eq_of_iso cokernelZeroIsoTarget
    have hkYX : N (kernel (0 : Y ⟶ X)) = N Y := N.map_eq_of_iso kernelZeroIsoSource
    have hcYX : N (cokernel (0 : Y ⟶ X)) = N X := N.map_eq_of_iso cokernelZeroIsoTarget
    rw [hkXY, hcXY, hkYX, hcYX, add_comm]

@[simp]
lemma AbelianNorm.toValuation_apply (N : AbelianNorm M) {X Y : M} (f : X ⟶ Y) :
    N.toValuation f = N (kernel f) + N (cokernel f) := rfl

/-- A valuation is homogeneous if it is associated with a norm. -/
def IsHomogeneousValuation (ω : Valuation M) : Prop :=
  ∃ N : AbelianNorm M, ω = N.toValuation

/-- Value of the homogeneous valuation `N.toValuation` on `0 ⟶ X`. -/
theorem AbelianNorm.toValuation_zero_left (N : AbelianNorm M) (X : M) :
    N.toValuation (0 : (0 : M) ⟶ X) = N X := by
  have hk : N (kernel (0 : (0 : M) ⟶ X)) = 0 := by
    rw [N.map_eq_of_iso kernelZeroIsoSource, N.map_zero]
  have hc : N (cokernel (0 : (0 : M) ⟶ X)) = N X :=
    N.map_eq_of_iso cokernelZeroIsoTarget
  simp [hk, hc]

/-- Uniqueness of the norm associated with a homogeneous valuation. -/
theorem AbelianNorm.toValuation_injective :
    Function.Injective (AbelianNorm.toValuation (M := M)) := by
  intro N₁ N₂ h
  ext X
  have hX := congrArg (fun ω : Valuation M ↦ ω (0 : (0 : M) ⟶ X)) h
  rw [N₁.toValuation_zero_left, N₂.toValuation_zero_left] at hX
  exact hX

private lemma isIso_cokernel_map_of_isPushout {X₀ X₁ Y₀ Y₁ : M} {f : X₀ ⟶ X₁} {v₀ : X₀ ⟶ Y₀}
    {v₁ : X₁ ⟶ Y₁} {g : Y₀ ⟶ Y₁} (sq : IsPushout f v₀ v₁ g) :
    IsIso (cokernel.map f g v₀ v₁ sq.w) := by
  let d : Y₁ ⟶ cokernel f := sq.desc (cokernel.π f) 0 (by simp)
  have hd_g : g ≫ d = 0 := sq.inr_desc (cokernel.π f) 0 (by simp)
  let invC : cokernel g ⟶ cokernel f := cokernel.desc g d hd_g
  refine ⟨invC, ?_, ?_⟩
  · refine (cancel_epi (cokernel.π f)).1 ?_
    simp [invC, d]
  · refine (cancel_epi (cokernel.π g)).1 ?_
    refine sq.hom_ext ?_ ?_
    · simp [invC, d]
    · simp only [invC, cokernel.π_desc_assoc, Category.comp_id]
      rw [← Category.assoc, hd_g, zero_comp, cokernel.condition]

private lemma isIso_kernel_map_of_isPullback {X₀ X₁ Y₀ Y₁ : M} {f : X₀ ⟶ X₁} {v₀ : X₀ ⟶ Y₀}
    {v₁ : X₁ ⟶ Y₁} {g : Y₀ ⟶ Y₁} (sq : IsPullback f v₀ v₁ g) :
    IsIso (kernel.map f g v₀ v₁ sq.w) := by
  let l : kernel g ⟶ X₀ := sq.lift 0 (kernel.ι g) (by simp)
  have hl_f : l ≫ f = 0 := sq.lift_fst 0 (kernel.ι g) (by simp)
  let invK : kernel g ⟶ kernel f := kernel.lift f l hl_f
  refine ⟨invK, ?_, ?_⟩
  · refine (cancel_mono (kernel.ι f)).1 ?_
    refine sq.hom_ext ?_ ?_
    · simp [invK, hl_f]
    · simp [invK, l]
  · refine (cancel_mono (kernel.ι g)).1 ?_
    simp [invK, l]

private lemma kernel_comp_norm_le (N : AbelianNorm M) {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    N (kernel (f ≫ g)) ≤ N (kernel f) + N (kernel g) := by
  let k₁ : kernel f ⟶ kernel (f ≫ g) := kernel.map f (f ≫ g) (𝟙 X) g (by simp)
  let f' : kernel (f ≫ g) ⟶ kernel g := kernel.map (f ≫ g) g f (𝟙 Z) (by simp)
  have hk₁f' : k₁ ≫ f' = 0 := by
    ext
    simp [k₁, f']
  have hex : (ShortComplex.mk k₁ f' hk₁f').Exact :=
    (kernelCokernelCompSequence_exact f g).exact' 0 1 2
  let e : kernel (f ≫ g) ⟶ Abelian.image f' := Abelian.factorThruImage f'
  let m : Abelian.image f' ⟶ kernel g := Abelian.image.ι f'
  have hzero : k₁ ≫ e = 0 := by
    refine (cancel_mono m).1 ?_
    rw [Category.assoc, Abelian.image.fac, zero_comp]
    exact hk₁f'
  let S₁ : ShortComplex M := ShortComplex.mk k₁ e hzero
  let S₂ : ShortComplex M := ShortComplex.mk k₁ f' hk₁f'
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := m
      comm₂₃ := by simp [S₁, S₂, e, m] }
  have hS₁ : S₁.ShortExact :=
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hex
      mono_f := inferInstance
      epi_g := inferInstance }
  calc
    N (kernel (f ≫ g)) ≤ N (kernel f) + N (Abelian.image f') := N.le_add_of_shortExact hS₁
    _ ≤ N (kernel f) + N (kernel g) := add_le_add le_rfl (N.le_of_mono m)

private lemma cokernel_comp_norm_le (N : AbelianNorm M) {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    N (cokernel (f ≫ g)) ≤ N (cokernel f) + N (cokernel g) := by
  let g' : cokernel f ⟶ cokernel (f ≫ g) := cokernel.map f (f ≫ g) (𝟙 X) g (by simp)
  let c₂ : cokernel (f ≫ g) ⟶ cokernel g := cokernel.map (f ≫ g) g f (𝟙 Z) (by simp)
  have hex :
      (ShortComplex.mk g' c₂
        ((kernelCokernelCompSequence_exact f g).toIsComplex.zero' 3 4 5)).Exact :=
    (kernelCokernelCompSequence_exact f g).exact' 3 4 5
  let e : cokernel f ⟶ Abelian.image g' := Abelian.factorThruImage g'
  let m : Abelian.image g' ⟶ cokernel (f ≫ g) := Abelian.image.ι g'
  have hzero : m ≫ c₂ = 0 :=
    Abelian.image_ι_comp_eq_zero ((kernelCokernelCompSequence_exact f g).toIsComplex.zero' 3 4 5)
  let S₁ : ShortComplex M := ShortComplex.mk m c₂ hzero
  have hS₁ : S₁.ShortExact :=
    { exact := (ShortComplex.exact_iff_exact_image_ι _).mp hex
      mono_f := inferInstance
      epi_g := inferInstance }
  calc
    N (cokernel (f ≫ g)) ≤ N (Abelian.image g') + N (cokernel g) := N.le_add_of_shortExact hS₁
    _ ≤ N (cokernel f) + N (cokernel g) := add_le_add (N.le_of_epi e) le_rfl

private lemma isPushoutNonExpansive_of_ker_coker (N : AbelianNorm M)
    (F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    (hmono : ∀ {a₁ b₁ a₂ b₂ : ℝ≥0∞}, a₁ ≤ b₁ → a₂ ≤ b₂ → F a₁ a₂ ≤ F b₁ b₂)
    (ω : Valuation M) (hω : ∀ {X Y : M} (f : X ⟶ Y), ω f = F (N (kernel f)) (N (cokernel f))) :
    ω.IsPushoutNonExpansive := by
  intro X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
  have _ := Abelian.epi_kernel_map_of_isPushout sq
  have _ := isIso_cokernel_map_of_isPushout sq
  have hk : N (kernel g) ≤ N (kernel f) := N.le_of_epi (kernel.map f g v₀ v₁ sq.w)
  have hc : N (cokernel g) = N (cokernel f) :=
    (N.map_eq_of_iso (asIso (cokernel.map f g v₀ v₁ sq.w))).symm
  rw [hω g, hω f]
  exact hmono hk hc.le

private lemma isPullbackNonExpansive_of_ker_coker (N : AbelianNorm M)
    (F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    (hmono : ∀ {a₁ b₁ a₂ b₂ : ℝ≥0∞}, a₁ ≤ b₁ → a₂ ≤ b₂ → F a₁ a₂ ≤ F b₁ b₂)
    (ω : Valuation M) (hω : ∀ {X Y : M} (f : X ⟶ Y), ω f = F (N (kernel f)) (N (cokernel f))) :
    ω.IsPullbackNonExpansive := by
  intro X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
  have _ := Abelian.mono_cokernel_map_of_isPullback sq
  have _ := isIso_kernel_map_of_isPullback sq
  have hk : N (kernel f) = N (kernel g) := N.map_eq_of_iso (asIso (kernel.map f g v₀ v₁ sq.w))
  have hc : N (cokernel f) ≤ N (cokernel g) := N.le_of_mono (cokernel.map f g v₀ v₁ sq.w)
  rw [hω f, hω g]
  exact hmono hk.le hc

/-- Proposition: every homogeneous valuation is push-out non-expansive. -/
theorem AbelianNorm.toValuation_isPushoutNonExpansive (N : AbelianNorm M) :
    N.toValuation.IsPushoutNonExpansive :=
  isPushoutNonExpansive_of_ker_coker N (· + ·) (fun ha hb ↦ add_le_add ha hb) N.toValuation
    (fun _ ↦ rfl)

/-- Proposition: every homogeneous valuation is pull-back non-expansive. -/
theorem AbelianNorm.toValuation_isPullbackNonExpansive (N : AbelianNorm M) :
    N.toValuation.IsPullbackNonExpansive :=
  isPullbackNonExpansive_of_ker_coker N (· + ·) (fun ha hb ↦ add_le_add ha hb) N.toValuation
    (fun _ ↦ rfl)

/-- Proposition: every homogeneous valuation is composition sub-additive. -/
theorem AbelianNorm.toValuation_isCompSubadditive (N : AbelianNorm M) :
    N.toValuation.IsCompSubadditive := by
  intro X Y Z f g
  calc
    N (kernel (f ≫ g)) + N (cokernel (f ≫ g)) ≤
        (N (kernel f) + N (kernel g)) + (N (cokernel f) + N (cokernel g)) :=
      add_le_add (kernel_comp_norm_le N f g) (cokernel_comp_norm_le N f g)
    _ = (N (kernel f) + N (cokernel f)) + (N (kernel g) + N (cokernel g)) := by ac_rfl

/-- Proposition: every homogeneous valuation is monotone. -/
theorem AbelianNorm.toValuation_isMonotone (N : AbelianNorm M) :
    N.toValuation.IsMonotone := by
  intro X Y Z f g hfg
  rcases hfg with hf | hg
  · have : Epi f := hf
    let k₁ : kernel f ⟶ kernel (f ≫ g) := kernel.map f (f ≫ g) (𝟙 X) g (by simp)
    let f' : kernel (f ≫ g) ⟶ kernel g := kernel.map (f ≫ g) g f (𝟙 Z) (by simp)
    have hδ : kernelCokernelCompSequence.δ f g = 0 := by
      rw [kernelCokernelCompSequence.δ_fac, cokernel.π_of_epi f, comp_zero, neg_zero]
    have hepi : Epi f' := by
      have hf'δ : f' ≫ kernelCokernelCompSequence.δ f g = 0 := by
        rw [hδ, comp_zero]
      exact (ShortComplex.exact_iff_epi (ShortComplex.mk f' _ hf'δ) (by simp [hδ])).mp
        ((kernelCokernelCompSequence_exact f g).exact' 1 2 3)
    have hS : (ShortComplex.mk k₁ f'
        ((kernelCokernelCompSequence_exact f g).toIsComplex.zero' 0 1 2)).ShortExact :=
      { exact := (kernelCokernelCompSequence_exact f g).exact' 0 1 2
        mono_f := inferInstance
        epi_g := hepi }
    have hk : max (N (kernel f)) (N (kernel g)) ≤ N (kernel (f ≫ g)) :=
      N.max_le_of_shortExact hS
    have hc_f : N (cokernel f) = 0 :=
      N.map_eq_zero_of_isZero (CokernelCofork.IsColimit.isZero_of_epi (colimit.isColimit _))
    have hc_fg : N (cokernel (f ≫ g)) = N (cokernel g) :=
      N.map_eq_of_iso (cokernelEpiComp f g)
    refine max_le ?_ ?_
    · calc
        N.toValuation f = N (kernel f) := by simp [hc_f]
        _ ≤ N (kernel (f ≫ g)) := le_trans (le_max_left _ _) hk
        _ ≤ N.toValuation (f ≫ g) := le_self_add
    · calc
        N.toValuation g = N (kernel g) + N (cokernel (f ≫ g)) := by
          rw [AbelianNorm.toValuation_apply, hc_fg]
        _ ≤ N (kernel (f ≫ g)) + N (cokernel (f ≫ g)) :=
          add_le_add (le_trans (le_max_right _ _) hk) le_rfl
  · have : Mono g := hg
    have hS := TauCeti.shortExact_cokernel_comp f g
    have hc : max (N (cokernel f)) (N (cokernel g)) ≤ N (cokernel (f ≫ g)) :=
      N.max_le_of_shortExact hS
    have hk_g : N (kernel g) = 0 :=
      N.map_eq_zero_of_isZero (KernelFork.IsLimit.isZero_of_mono (limit.isLimit _))
    have hk_fg : N (kernel (f ≫ g)) = N (kernel f) :=
      N.map_eq_of_iso (kernelCompMono f g)
    refine max_le ?_ ?_
    · calc
        N.toValuation f = N (kernel (f ≫ g)) + N (cokernel f) := by
          rw [AbelianNorm.toValuation_apply, hk_fg]
        _ ≤ N (kernel (f ≫ g)) + N (cokernel (f ≫ g)) :=
          add_le_add le_rfl (le_trans (le_max_left _ _) hc)
    · calc
        N.toValuation g = N (cokernel g) := by simp [hk_g]
        _ ≤ N (cokernel (f ≫ g)) := le_trans (le_max_right _ _) hc
        _ ≤ N.toValuation (f ≫ g) := le_add_self

end Homogeneous

section Prop44

variable {M : Type u} [Category.{v} M] [Abelian M]

private lemma isPullback_zero_right_of_isKernel {B C : M} {g : B ⟶ C}
    (c : KernelFork g) (hk : IsLimit c) :
    IsPullback c.ι (0 : c.pt ⟶ 0) g (0 : (0 : M) ⟶ C) := by
  refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ hk.lift (KernelFork.ofι s.fst (by simpa using s.condition)))
    (fun s ↦ by simp)
    (fun s ↦ (isZero_zero M).eq_of_tgt _ _)
    (fun s m hm _ ↦ Fork.IsLimit.hom_ext hk (by
      rw [hm]
      exact (hk.fac (KernelFork.ofι s.fst (by simpa using s.condition)) .zero).symm)))

private lemma isPushout_zero_right_of_isCokernel {A B : M} {f : A ⟶ B}
    (c : CokernelCofork f) (hc : IsColimit c) :
    IsPushout f (0 : A ⟶ 0) c.π (0 : (0 : M) ⟶ c.pt) := by
  refine IsPushout.of_isColimit' ⟨by simp⟩ (PushoutCocone.IsColimit.mk _
    (fun s ↦ hc.desc (CokernelCofork.ofπ s.inl (by simpa using s.condition)))
    (fun s ↦ by simp)
    (fun s ↦ (isZero_zero M).eq_of_src _ _)
    (fun s m hm _ ↦ Cofork.IsColimit.hom_ext hc (by
      rw [hm]
      exact (hc.fac (CokernelCofork.ofπ s.inl (by simpa using s.condition)) .one).symm)))

private lemma isPullback_zero_left_of_isKernel {X Y : M} {f : X ⟶ Y}
    (c : KernelFork f) (hk : IsLimit c) :
    IsPullback (0 : c.pt ⟶ 0) c.ι (0 : (0 : M) ⟶ Y) f := by
  refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ hk.lift (KernelFork.ofι s.snd (by simpa using s.condition.symm)))
    (fun s ↦ (isZero_zero M).eq_of_tgt _ _)
    (fun s ↦ by simp)
    (fun s m _ hm ↦ Fork.IsLimit.hom_ext hk (by
      rw [hm]
      exact (hk.fac (KernelFork.ofι s.snd (by simpa using s.condition.symm)) .zero).symm)))

private lemma isPushout_zero_left_of_isCokernel {K X : M} {i : K ⟶ X}
    (c : CokernelCofork i) (hc : IsColimit c) :
    IsPushout (0 : K ⟶ 0) i (0 : (0 : M) ⟶ c.pt) c.π := by
  refine IsPushout.of_isColimit' ⟨by simp⟩ (PushoutCocone.IsColimit.mk _
    (fun s ↦ hc.desc (CokernelCofork.ofπ s.inr (by simpa using s.condition.symm)))
    (fun s ↦ (isZero_zero M).eq_of_src _ _)
    (fun s ↦ by simp)
    (fun s m _ hm ↦ Cofork.IsColimit.hom_ext hc (by
      rw [hm]
      exact (hc.fac (CokernelCofork.ofπ s.inr (by simpa using s.condition.symm)) .one).symm)))

/-- The norm `N_ω(X) = ω (0 : 0 ⟶ X)` induced by a push-out and pull-back non-expansive,
composition sub-additive valuation `ω` (`\label{adsgdsjgk}` part 1). -/
def normOfValuation (ω : Valuation M) (hpo : ω.IsPushoutNonExpansive)
    (hpb : ω.IsPullbackNonExpansive) (hcs : ω.IsCompSubadditive) : AbelianNorm M where
  toFun X := ω (0 : (0 : M) ⟶ X)
  map_zero := ω.map_zero_zero
  max_le_of_shortExact := fun {S} hS ↦ by
    have _ := hS.mono_f
    have _ := hS.epi_g
    have hsq1 : IsPullback (0 : (0 : M) ⟶ 0) (0 : (0 : M) ⟶ S.X₁) (0 : (0 : M) ⟶ S.X₂) S.f := by
      refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ 0)
        (fun s ↦ (isZero_zero M).eq_of_tgt _ _) (fun s ↦ (cancel_mono S.f).1 ?_)
        (fun s m _ _ ↦ (isZero_zero M).eq_of_tgt _ _))
      simpa using PullbackCone.condition s
    have hsq3 : IsPushout S.g (0 : S.X₂ ⟶ 0) (0 : S.X₃ ⟶ 0) (0 : (0 : M) ⟶ 0) := by
      refine IsPushout.of_isColimit' ⟨by simp⟩ (PushoutCocone.IsColimit.mk _ (fun s ↦ 0)
        (fun s ↦ (cancel_epi S.g).1 ?_) (fun s ↦ (isZero_zero M).eq_of_src _ _)
        (fun s m _ _ ↦ (isZero_zero M).eq_of_src _ _))
      simpa using (PushoutCocone.condition s).symm
    have h1 : ω (0 : (0 : M) ⟶ S.X₁) ≤ ω (0 : (0 : M) ⟶ S.X₂) := hpb.le_of_isPullback_left hsq1
    have h3 : ω (0 : (0 : M) ⟶ S.X₃) ≤ ω (0 : (0 : M) ⟶ S.X₂) := by
      rw [ω.map_zero_symm 0 S.X₃, ω.map_zero_symm 0 S.X₂]
      exact hpo.le_of_isPushout_right hsq3
    exact max_le h1 h3
  le_add_of_shortExact := fun {S} hS ↦ by
    have _ := hS.mono_f
    have hsq2 : IsPullback S.f (0 : S.X₁ ⟶ 0) S.g (0 : (0 : M) ⟶ S.X₃) :=
      isPullback_zero_right_of_isKernel _ hS.fIsKernel
    have hf : ω S.f ≤ ω (0 : (0 : M) ⟶ S.X₃) := hpb hsq2
    calc
      ω (0 : (0 : M) ⟶ S.X₂) = ω ((0 : (0 : M) ⟶ S.X₁) ≫ S.f) := by simp
      _ ≤ ω (0 : (0 : M) ⟶ S.X₁) + ω S.f := hcs _ _
      _ ≤ ω (0 : (0 : M) ⟶ S.X₁) + ω (0 : (0 : M) ⟶ S.X₃) := add_le_add le_rfl hf

@[simp]
lemma normOfValuation_apply (ω : Valuation M) (hpo : ω.IsPushoutNonExpansive)
    (hpb : ω.IsPullbackNonExpansive) (hcs : ω.IsCompSubadditive) (X : M) :
    normOfValuation ω hpo hpb hcs X = ω (0 : (0 : M) ⟶ X) := rfl

/-- Proposition (`\label{adsgdsjgk}` part 2): for a monomorphism `f`, `ω f = N_ω (cokernel f)`. -/
theorem Valuation.map_eq_normOfValuation_cokernel_of_mono (ω : Valuation M)
    (hpo : ω.IsPushoutNonExpansive) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) {X Y : M} (f : X ⟶ Y) [Mono f] :
    ω f = normOfValuation ω hpo hpb hcs (cokernel f) := by
  have hk := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f)
  have hsqPB : IsPullback f (0 : X ⟶ 0) (cokernel.π f) (0 : (0 : M) ⟶ cokernel f) :=
    isPullback_zero_right_of_isKernel _ hk
  have hsqPO : IsPushout f (0 : X ⟶ 0) (cokernel.π f) (0 : (0 : M) ⟶ cokernel f) :=
    isPushout_zero_right_of_isCokernel _ (colimit.isColimit _)
  exact le_antisymm (hpb hsqPB) (hpo hsqPO)

/-- Proposition (`\label{adsgdsjgk}` part 3): for an epimorphism `f`, `ω f = N_ω (kernel f)`. -/
theorem Valuation.map_eq_normOfValuation_kernel_of_epi (ω : Valuation M)
    (hpo : ω.IsPushoutNonExpansive) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) {X Y : M} (f : X ⟶ Y) [Epi f] :
    ω f = normOfValuation ω hpo hpb hcs (kernel f) := by
  have hc := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f)
  have hsqPB : IsPullback (0 : kernel f ⟶ 0) (kernel.ι f) (0 : (0 : M) ⟶ Y) f :=
    isPullback_zero_left_of_isKernel _ (limit.isLimit _)
  have hsqPO : IsPushout (0 : kernel f ⟶ 0) (kernel.ι f) (0 : (0 : M) ⟶ Y) f :=
    isPushout_zero_left_of_isCokernel _ hc
  rw [normOfValuation_apply, ω.map_zero_symm 0 (kernel f)]
  exact le_antisymm (hpo hsqPO) (hpb hsqPB)

/-- Proposition (`\label{adsgdsjgk}` part 4): two-sided sandwich bounds for `ω f` in terms of
`N_ω (kernel f)` and `N_ω (cokernel f)`. -/
theorem Valuation.normOfValuation_bounds (ω : Valuation M)
    (hpo : ω.IsPushoutNonExpansive) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) {X Y : M} (f : X ⟶ Y) :
    let N := normOfValuation ω hpo hpb hcs
    max (N (kernel f)) (N (cokernel f)) ≤ ω f ∧
      ω f ≤ N (kernel f) + N (cokernel f) ∧
      N (kernel f) + N (cokernel f) ≤ 2 * ω f := by
  dsimp only
  let N := normOfValuation ω hpo hpb hcs
  have hk : N (kernel f) ≤ ω f := by
    have hsqPB : IsPullback (0 : kernel f ⟶ 0) (kernel.ι f) (0 : (0 : M) ⟶ Y) f :=
      isPullback_zero_left_of_isKernel _ (limit.isLimit _)
    rw [show N (kernel f) = ω (0 : kernel f ⟶ 0) from ω.map_zero_symm 0 (kernel f)]
    exact hpb hsqPB
  have hc : N (cokernel f) ≤ ω f := by
    have hsqPO : IsPushout f (0 : X ⟶ 0) (cokernel.π f) (0 : (0 : M) ⟶ cokernel f) :=
      isPushout_zero_right_of_isCokernel _ (colimit.isColimit _)
    exact hpo hsqPO
  have hmid : ω f ≤ N (kernel f) + N (cokernel f) := by
    let e := Abelian.factorThruImage f
    let m := Abelian.image.ι f
    have he : ω e = N (kernel f) := by
      rw [ω.map_eq_normOfValuation_kernel_of_epi hpo hpb hcs e]
      exact N.map_eq_of_iso (TauCeti.Abelian.kernelFactorThruImage f)
    have hm : ω m = N (cokernel f) := by
      rw [ω.map_eq_normOfValuation_cokernel_of_mono hpo hpb hcs m]
      have hcoc : IsColimit (CokernelCofork.ofπ (cokernel.π f)
          (show m ≫ cokernel.π f = 0 by simp [m])) :=
        Abelian.epiIsCokernelOfKernel _ (limit.isLimit _)
      exact N.map_eq_of_iso (hcoc.coconePointUniqueUpToIso (cokernelIsCokernel m)).symm
    calc
      ω f = ω (e ≫ m) := by simp [e, m]
      _ ≤ ω e + ω m := hcs e m
      _ = N (kernel f) + N (cokernel f) := by rw [he, hm]
  have h2 : N (kernel f) + N (cokernel f) ≤ 2 * ω f := by
    rw [two_mul]
    exact add_le_add hk hc
  exact ⟨max_le hk hc, hmid, h2⟩

/-- Proposition (`\label{adsgdsjgk}` part 5): `d_ω ≤ d_{N_ω} ≤ 2 * d_ω`. -/
theorem Valuation.dist_normOfValuation_bounds (ω : Valuation M)
    (hpo : ω.IsPushoutNonExpansive) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) (X Y : M) :
    let N := normOfValuation ω hpo hpb hcs
    ω.dist X Y ≤ N.toValuation.dist X Y ∧ N.toValuation.dist X Y ≤ 2 * ω.dist X Y := by
  dsimp only
  let N := normOfValuation ω hpo hpb hcs
  exact ⟨Valuation.dist_le_of_le (fun f ↦ (ω.normOfValuation_bounds hpo hpb hcs f).2.1) X Y,
    Valuation.dist_le_mul_of_le (by norm_num) (by norm_num)
      (fun f ↦ (ω.normOfValuation_bounds hpo hpb hcs f).2.2) X Y⟩

end Prop44

section LatticeAndAlpha

variable {M : Type u} [Category.{v} M] [Abelian M]

/-- Pointwise order on valuations (avoiding bare implicit binders at the head of `LE`). -/
def Valuation.LE (ω₁ ω₂ : Valuation M) : Prop :=
  ∀ {X Y : M} (f : X ⟶ Y), ω₁ f ≤ ω₂ f

instance instPartialOrderValuation : PartialOrder (Valuation M) where
  le := Valuation.LE
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ _ _ f := le_trans (h₁₂ f) (h₂₃ f)
  le_antisymm _ _ h₁₂ h₂₁ :=
    Valuation.ext (funext fun X ↦ funext fun Y ↦ funext fun f ↦ le_antisymm (h₁₂ f) (h₂₁ f))

/-- Pointwise supremum of a set of valuations (`Section 4.5`). -/
def Valuation.sSup (T : Set (Valuation M)) : Valuation M where
  toFun f := ⨆ ω ∈ T, ω f
  map_iso f hf := by
    have := hf
    simp [Valuation.map_of_isIso]
  map_zero_symm X Y := by
    congr 1
    ext ω
    congr 1
    ext _
    exact ω.map_zero_symm X Y

lemma Valuation.sSup_apply (T : Set (Valuation M)) {X Y : M} (f : X ⟶ Y) :
    Valuation.sSup T f = ⨆ ω ∈ T, ω f := rfl

lemma isPushoutNonExpansive_sSup {T : Set (Valuation M)}
    (hT : ∀ ω ∈ T, ω.IsPushoutNonExpansive) :
    (Valuation.sSup T).IsPushoutNonExpansive := by
  intro X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
  refine iSup₂_le fun ω hω ↦ ?_
  exact le_trans (hT ω hω sq) (le_iSup₂ (f := fun ω _ ↦ ω f) ω hω)

lemma isPullbackNonExpansive_sSup {T : Set (Valuation M)}
    (hT : ∀ ω ∈ T, ω.IsPullbackNonExpansive) :
    (Valuation.sSup T).IsPullbackNonExpansive := by
  intro X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
  refine iSup₂_le fun ω hω ↦ ?_
  exact le_trans (hT ω hω sq) (le_iSup₂ (f := fun ω _ ↦ ω g) ω hω)

lemma isCompSubadditive_sSup {T : Set (Valuation M)}
    (hT : ∀ ω ∈ T, ω.IsCompSubadditive) :
    (Valuation.sSup T).IsCompSubadditive := by
  intro X Y Z f g
  refine iSup₂_le fun ω hω ↦ ?_
  exact le_trans (hT ω hω f g)
    (add_le_add (le_iSup₂ (f := fun ω _ ↦ ω f) ω hω) (le_iSup₂ (f := fun ω _ ↦ ω g) ω hω))

lemma normOfValuation_sSup {T : Set (Valuation M)} (hne : T.Nonempty)
    (N : AbelianNorm M) (hN : ∀ ω ∈ T, ∀ X : M, ω (0 : (0 : M) ⟶ X) = N X) (X : M) :
    Valuation.sSup T (0 : (0 : M) ⟶ X) = N X := by
  obtain ⟨ω₀, hω₀⟩ := hne
  refine le_antisymm (iSup₂_le fun ω hω ↦ (hN ω hω X).le) ?_
  exact le_trans (hN ω₀ hω₀ X).ge (le_iSup₂ (f := fun ω _ ↦ ω (0 : (0 : M) ⟶ X)) ω₀ hω₀)

/-- Global minimum valuation `f ↦ max (N (kernel f)) (N (cokernel f))` with fixed norm `N`
(`Section 4.5`). -/
def maxNormValuation (N : AbelianNorm M) : Valuation M where
  toFun f := max (N (kernel f)) (N (cokernel f))
  map_iso f hf := by
    have := hf
    have hk : IsZero (kernel f) := KernelFork.IsLimit.isZero_of_mono (limit.isLimit _)
    have hc : IsZero (cokernel f) := CokernelCofork.IsColimit.isZero_of_epi (colimit.isColimit _)
    simp [hk, hc]
  map_zero_symm X Y := by
    have hkXY : N (kernel (0 : X ⟶ Y)) = N X := N.map_eq_of_iso kernelZeroIsoSource
    have hcXY : N (cokernel (0 : X ⟶ Y)) = N Y := N.map_eq_of_iso cokernelZeroIsoTarget
    have hkYX : N (kernel (0 : Y ⟶ X)) = N Y := N.map_eq_of_iso kernelZeroIsoSource
    have hcYX : N (cokernel (0 : Y ⟶ X)) = N X := N.map_eq_of_iso cokernelZeroIsoTarget
    rw [hkXY, hcXY, hkYX, hcYX, max_comm]

@[simp]
lemma maxNormValuation_apply (N : AbelianNorm M) {X Y : M} (f : X ⟶ Y) :
    maxNormValuation N f = max (N (kernel f)) (N (cokernel f)) := rfl

/-- Properties of a combination function `α : [0, ∞)^2 → [0, ∞)` (`Section 4.5`, with the
intended sub-additivity `α (x₁ + x₂) (y₁ + y₂) ≤ α x₁ y₁ + α x₂ y₂`). -/
structure IsAlphaCombinationFun (α : ℝ≥0 → ℝ≥0 → ℝ≥0) : Prop where
  /-- Symmetry: `α x y = α y x`. -/
  symm : ∀ x y : ℝ≥0, α x y = α y x
  /-- Boundary normalization: `α x 0 = x`. -/
  map_zero_right : ∀ x : ℝ≥0, α x 0 = x
  /-- Monotonicity in both arguments. -/
  mono : ∀ {x₁ y₁ x₂ y₂ : ℝ≥0}, x₁ ≤ y₁ → x₂ ≤ y₂ → α x₁ x₂ ≤ α y₁ y₂
  /-- Sub-additivity: `α (x₁ + x₂) (y₁ + y₂) ≤ α x₁ y₁ + α x₂ y₂`. -/
  subadd : ∀ x₁ x₂ y₁ y₂ : ℝ≥0, α (x₁ + x₂) (y₁ + y₂) ≤ α x₁ y₁ + α x₂ y₂

/-- Extended-nonnegative combination `α(a, b)` returning `⊤` whenever `a = ⊤` or `b = ⊤`. -/
def alphaENNReal (α : ℝ≥0 → ℝ≥0 → ℝ≥0) (a b : ℝ≥0∞) : ℝ≥0∞ :=
  by classical exact if a = ⊤ ∨ b = ⊤ then ⊤ else (α a.toNNReal b.toNNReal : ℝ≥0∞)

@[simp]
lemma alphaENNReal_top_left (α : ℝ≥0 → ℝ≥0 → ℝ≥0) (b : ℝ≥0∞) : alphaENNReal α ⊤ b = ⊤ := by
  classical
  simp [alphaENNReal]

@[simp]
lemma alphaENNReal_top_right (α : ℝ≥0 → ℝ≥0 → ℝ≥0) (a : ℝ≥0∞) : alphaENNReal α a ⊤ = ⊤ := by
  classical
  simp [alphaENNReal]

@[simp]
lemma alphaENNReal_coe (α : ℝ≥0 → ℝ≥0 → ℝ≥0) (x y : ℝ≥0) :
    alphaENNReal α (x : ℝ≥0∞) (y : ℝ≥0∞) = (α x y : ℝ≥0∞) := by
  classical
  simp [alphaENNReal]

private lemma alphaENNReal_mono {α : ℝ≥0 → ℝ≥0 → ℝ≥0} (hα : IsAlphaCombinationFun α)
    {a₁ b₁ a₂ b₂ : ℝ≥0∞} (ha : a₁ ≤ b₁) (hb : a₂ ≤ b₂) :
    alphaENNReal α a₁ a₂ ≤ alphaENNReal α b₁ b₂ := by
  induction b₁ using ENNReal.recTopCoe with
  | top => simp
  | coe y₁ =>
    induction b₂ using ENNReal.recTopCoe with
    | top => simp
    | coe y₂ =>
      induction a₁ using ENNReal.recTopCoe with
      | top => exact False.elim (not_le_of_gt ENNReal.coe_lt_top ha)
      | coe x₁ =>
        induction a₂ using ENNReal.recTopCoe with
        | top => exact False.elim (not_le_of_gt ENNReal.coe_lt_top hb)
        | coe x₂ =>
          simp only [alphaENNReal_coe, ENNReal.coe_le_coe]
          exact hα.mono (ENNReal.coe_le_coe.mp ha) (ENNReal.coe_le_coe.mp hb)

private lemma alphaENNReal_subadd {α : ℝ≥0 → ℝ≥0 → ℝ≥0} (hα : IsAlphaCombinationFun α)
    (a₁ a₂ b₁ b₂ : ℝ≥0∞) :
    alphaENNReal α (a₁ + a₂) (b₁ + b₂) ≤ alphaENNReal α a₁ b₁ + alphaENNReal α a₂ b₂ := by
  induction a₁ using ENNReal.recTopCoe with
  | top => simp
  | coe x₁ =>
    induction a₂ using ENNReal.recTopCoe with
    | top => simp
    | coe x₂ =>
      induction b₁ using ENNReal.recTopCoe with
      | top => simp
      | coe y₁ =>
        induction b₂ using ENNReal.recTopCoe with
        | top => simp
        | coe y₂ =>
          simpa [← ENNReal.coe_add] using ENNReal.coe_le_coe.mpr (hα.subadd x₁ x₂ y₁ y₂)

/-- Valuation induced by a norm `N` and an `α`-combination function (`Section 4.5`). -/
def alphaValuation (N : AbelianNorm M) (α : ℝ≥0 → ℝ≥0 → ℝ≥0) (hα : IsAlphaCombinationFun α) :
    Valuation M where
  toFun f := alphaENNReal α (N (kernel f)) (N (cokernel f))
  map_iso f hf := by
    have := hf
    have hk : IsZero (kernel f) := KernelFork.IsLimit.isZero_of_mono (limit.isLimit _)
    have hc : IsZero (cokernel f) := CokernelCofork.IsColimit.isZero_of_epi (colimit.isColimit _)
    rw [N.map_eq_zero_of_isZero hk, N.map_eq_zero_of_isZero hc, ← ENNReal.coe_zero,
      alphaENNReal_coe, hα.map_zero_right 0]
  map_zero_symm X Y := by
    have hkXY : N (kernel (0 : X ⟶ Y)) = N X := N.map_eq_of_iso kernelZeroIsoSource
    have hcXY : N (cokernel (0 : X ⟶ Y)) = N Y := N.map_eq_of_iso cokernelZeroIsoTarget
    have hkYX : N (kernel (0 : Y ⟶ X)) = N Y := N.map_eq_of_iso kernelZeroIsoSource
    have hcYX : N (cokernel (0 : Y ⟶ X)) = N X := N.map_eq_of_iso cokernelZeroIsoTarget
    rw [hkXY, hcXY, hkYX, hcYX]
    induction N X using ENNReal.recTopCoe with
    | top => simp
    | coe x =>
      induction N Y using ENNReal.recTopCoe with
      | top => simp
      | coe y => simp [hα.symm x y]

@[simp]
lemma alphaValuation_apply (N : AbelianNorm M) (α : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (hα : IsAlphaCombinationFun α) {X Y : M} (f : X ⟶ Y) :
    alphaValuation N α hα f = alphaENNReal α (N (kernel f)) (N (cokernel f)) := rfl

/-- `alphaValuation` is push-out non-expansive (`Section 4.5`). -/
theorem alphaValuation_isPushoutNonExpansive (N : AbelianNorm M) (α : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (hα : IsAlphaCombinationFun α) : (alphaValuation N α hα).IsPushoutNonExpansive :=
  isPushoutNonExpansive_of_ker_coker N (alphaENNReal α)
    (fun ha hb ↦ alphaENNReal_mono hα ha hb) (alphaValuation N α hα) (fun _ ↦ rfl)

/-- `alphaValuation` is pull-back non-expansive (`Section 4.5`). -/
theorem alphaValuation_isPullbackNonExpansive (N : AbelianNorm M) (α : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (hα : IsAlphaCombinationFun α) : (alphaValuation N α hα).IsPullbackNonExpansive :=
  isPullbackNonExpansive_of_ker_coker N (alphaENNReal α)
    (fun ha hb ↦ alphaENNReal_mono hα ha hb) (alphaValuation N α hα) (fun _ ↦ rfl)

/-- `alphaValuation` is composition sub-additive (`Section 4.5`). -/
theorem alphaValuation_isCompSubadditive (N : AbelianNorm M) (α : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (hα : IsAlphaCombinationFun α) : (alphaValuation N α hα).IsCompSubadditive := by
  intro X Y Z f g
  exact le_trans
    (alphaENNReal_mono hα (kernel_comp_norm_le N f g) (cokernel_comp_norm_le N f g))
    (alphaENNReal_subadd hα _ _ _ _)

/-- The norm recovered from `alphaValuation` equals `N` (`Section 4.5`). -/
theorem alphaValuation_zero_left (N : AbelianNorm M) (α : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (hα : IsAlphaCombinationFun α) (X : M) :
    alphaValuation N α hα (0 : (0 : M) ⟶ X) = N X := by
  have hk : N (kernel (0 : (0 : M) ⟶ X)) = 0 := by
    rw [N.map_eq_of_iso kernelZeroIsoSource, N.map_zero]
  have hc : N (cokernel (0 : (0 : M) ⟶ X)) = N X := N.map_eq_of_iso cokernelZeroIsoTarget
  rw [alphaValuation_apply, hk, hc]
  induction N X using ENNReal.recTopCoe with
  | top => simp
  | coe x =>
    rw [← ENNReal.coe_zero, alphaENNReal_coe, hα.symm 0 x, hα.map_zero_right x]

/-- `maxNormValuation` is push-out non-expansive (`Section 4.5`). -/
theorem maxNormValuation_isPushoutNonExpansive (N : AbelianNorm M) :
    (maxNormValuation N).IsPushoutNonExpansive :=
  isPushoutNonExpansive_of_ker_coker N max (fun ha hb ↦ max_le_max ha hb) (maxNormValuation N)
    (fun _ ↦ rfl)

/-- `maxNormValuation` is pull-back non-expansive (`Section 4.5`). -/
theorem maxNormValuation_isPullbackNonExpansive (N : AbelianNorm M) :
    (maxNormValuation N).IsPullbackNonExpansive :=
  isPullbackNonExpansive_of_ker_coker N max (fun ha hb ↦ max_le_max ha hb) (maxNormValuation N)
    (fun _ ↦ rfl)

/-- `maxNormValuation` is composition sub-additive (`Section 4.5`). -/
theorem maxNormValuation_isCompSubadditive (N : AbelianNorm M) :
    (maxNormValuation N).IsCompSubadditive := by
  intro X Y Z f g
  refine max_le ?_ ?_
  · exact le_trans (kernel_comp_norm_le N f g) (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (cokernel_comp_norm_le N f g) (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- The norm recovered from `maxNormValuation` equals `N` (`Section 4.5`). -/
theorem maxNormValuation_zero_left (N : AbelianNorm M) (X : M) :
    maxNormValuation N (0 : (0 : M) ⟶ X) = N X := by
  have hk : N (kernel (0 : (0 : M) ⟶ X)) = 0 := by
    rw [N.map_eq_of_iso kernelZeroIsoSource, N.map_zero]
  have hc : N (cokernel (0 : (0 : M) ⟶ X)) = N X := N.map_eq_of_iso cokernelZeroIsoTarget
  simp [hk, hc]

/-- The collection of push-out/pull-back non-expansive, composition sub-additive valuations with
fixed norm `N` (`Section 4.5`). -/
@[ext]
structure FixedNormValuation (N : AbelianNorm M) where
  /-- Underlying valuation. -/
  val : Valuation M
  /-- Push-out non-expansiveness. -/
  isPushoutNonExpansive : val.IsPushoutNonExpansive
  /-- Pull-back non-expansiveness. -/
  isPullbackNonExpansive : val.IsPullbackNonExpansive
  /-- Composition sub-additivity. -/
  isCompSubadditive : val.IsCompSubadditive
  /-- Agreement with `N` on `0 ⟶ X`. -/
  norm_eq : ∀ X : M, val (0 : (0 : M) ⟶ X) = N X

namespace FixedNormValuation

variable {N : AbelianNorm M}

/-- Pointwise partial order on `FixedNormValuation N`. -/
instance instPartialOrder : PartialOrder (FixedNormValuation N) where
  le ω₁ ω₂ := ω₁.val ≤ ω₂.val
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ _ _ f := le_trans (h₁₂ f) (h₂₃ f)
  le_antisymm ω₁ ω₂ h₁₂ h₂₁ := FixedNormValuation.ext (le_antisymm (a := ω₁.val) h₁₂ h₂₁)

private lemma le_iff (ω₁ ω₂ : FixedNormValuation N) : ω₁ ≤ ω₂ ↔ ω₁.val ≤ ω₂.val :=
  Iff.rfl

/-- Global minimum element `f ↦ max (N (kernel f)) (N (cokernel f))` (`Section 4.5`). -/
def botEl (N : AbelianNorm M) : FixedNormValuation N where
  val := maxNormValuation N
  isPushoutNonExpansive := maxNormValuation_isPushoutNonExpansive N
  isPullbackNonExpansive := maxNormValuation_isPullbackNonExpansive N
  isCompSubadditive := maxNormValuation_isCompSubadditive N
  norm_eq := maxNormValuation_zero_left N

/-- Global maximum element `N.toValuation` (`Section 4.5`). -/
def topEl (N : AbelianNorm M) : FixedNormValuation N where
  val := N.toValuation
  isPushoutNonExpansive := N.toValuation_isPushoutNonExpansive
  isPullbackNonExpansive := N.toValuation_isPullbackNonExpansive
  isCompSubadditive := N.toValuation_isCompSubadditive
  norm_eq := N.toValuation_zero_left

lemma botEl_le (ω : FixedNormValuation N) : botEl N ≤ ω := by
  rw [le_iff]
  intro X Y f
  have hb := ω.val.normOfValuation_bounds ω.isPushoutNonExpansive ω.isPullbackNonExpansive
    ω.isCompSubadditive f
  have hN : normOfValuation ω.val ω.isPushoutNonExpansive ω.isPullbackNonExpansive
      ω.isCompSubadditive = N := by
    ext Z
    exact ω.norm_eq Z
  rw [hN] at hb
  exact hb.1

lemma le_topEl (ω : FixedNormValuation N) : ω ≤ topEl N := by
  rw [le_iff]
  intro X Y f
  have hb := ω.val.normOfValuation_bounds ω.isPushoutNonExpansive ω.isPullbackNonExpansive
    ω.isCompSubadditive f
  have hN : normOfValuation ω.val ω.isPushoutNonExpansive ω.isPullbackNonExpansive
      ω.isCompSubadditive = N := by
    ext Z
    exact ω.norm_eq Z
  rw [hN] at hb
  exact hb.2.1

/-- `SupSet` instance on `FixedNormValuation N` using pointwise `sSup` on nonempty sets and
`botEl N` on `∅`. -/
instance instSupSet : SupSet (FixedNormValuation N) where
  sSup T := by
    classical
    exact if hT : T.Nonempty then
      { val := Valuation.sSup (FixedNormValuation.val '' T)
        isPushoutNonExpansive := isPushoutNonExpansive_sSup (by
          rintro _ ⟨ω, _, rfl⟩
          exact ω.isPushoutNonExpansive)
        isPullbackNonExpansive := isPullbackNonExpansive_sSup (by
          rintro _ ⟨ω, _, rfl⟩
          exact ω.isPullbackNonExpansive)
        isCompSubadditive := isCompSubadditive_sSup (by
          rintro _ ⟨ω, _, rfl⟩
          exact ω.isCompSubadditive)
        norm_eq := normOfValuation_sSup (hT.image FixedNormValuation.val) N (by
          rintro _ ⟨ω, _, rfl⟩
          exact ω.norm_eq) }
    else botEl N

lemma le_sSup_el {T : Set (FixedNormValuation N)} {ω : FixedNormValuation N}
    (hω : ω ∈ T) : ω ≤ sSup T := by
  classical
  have hne : T.Nonempty := ⟨ω, hω⟩
  rw [le_iff]
  intro X Y f
  dsimp only [sSup]
  split_ifs
  change ω.val f ≤ (Valuation.sSup (FixedNormValuation.val '' T)) f
  rw [Valuation.sSup_apply]
  exact le_iSup₂ (f := fun v (_ : v ∈ FixedNormValuation.val '' T) ↦ v f) ω.val ⟨ω, hω, rfl⟩

lemma sSup_el_le {T : Set (FixedNormValuation N)} {ω : FixedNormValuation N}
    (hω : ω ∈ upperBounds T) : sSup T ≤ ω := by
  classical
  rw [le_iff]
  intro X Y f
  dsimp only [sSup]
  split_ifs with hne
  · change (Valuation.sSup (FixedNormValuation.val '' T)) f ≤ ω.val f
    rw [Valuation.sSup_apply]
    refine iSup₂_le ?_
    rintro _ ⟨ω', hω', rfl⟩
    exact hω hω' f
  · exact botEl_le ω f

/-- Complete lattice structure on `FixedNormValuation N` (`Section 4.5`). -/
instance instCompleteLattice : CompleteLattice (FixedNormValuation N) :=
  completeLatticeOfSup (FixedNormValuation N) fun _ ↦
    ⟨fun _ h ↦ le_sSup_el h, fun _ h ↦ sSup_el_le h⟩

end FixedNormValuation

/-- The `L^p` combination function `α_p(x, y) = (x^p + y^p)^(1/p)` (`Section 4.5`). -/
def lpAlpha (p : ℝ) (x y : ℝ≥0) : ℝ≥0 :=
  (x ^ p + y ^ p) ^ (1 / p)

theorem isAlphaCombinationFun_lpAlpha {p : ℝ} (hp : 1 ≤ p) :
    IsAlphaCombinationFun (lpAlpha p) where
  symm x y := by simp [lpAlpha, add_comm]
  map_zero_right x := by
    have hp0 : p ≠ 0 := by linarith
    simp only [lpAlpha, NNReal.zero_rpow hp0, add_zero, ← NNReal.rpow_mul,
      mul_one_div_cancel hp0, NNReal.rpow_one]
  mono {x₁ y₁ x₂ y₂} hx hy := by
    have hp0 : 0 ≤ p := by linarith
    have hp1 : 0 ≤ 1 / p := by positivity
    refine NNReal.rpow_le_rpow (add_le_add (NNReal.rpow_le_rpow hx hp0)
      (NNReal.rpow_le_rpow hy hp0)) hp1
  subadd x₁ x₂ y₁ y₂ := by
    have h := NNReal.Lp_add_le (s := Finset.univ) ![x₁, y₁] ![x₂, y₂] hp
    simpa [lpAlpha, Fin.sum_univ_two] using h

/-- The `L^p` valuation associated with a norm `N` for `p ≥ 1` (`Section 4.5`). -/
def lpValuation (N : AbelianNorm M) (p : ℝ) (hp : 1 ≤ p) : Valuation M :=
  alphaValuation N (lpAlpha p) (isAlphaCombinationFun_lpAlpha hp)

/-- Witness for the source erratum on `arxiv.tex` line 998: `lpAlpha 2` fails the literal
swapped inequality `α (x₁ + x₂, y₁ + y₂) ≤ α (x₁, x₂) + α (y₁, y₂)` at `(1, 1, 0, 0)`. -/
theorem lpAlpha_two_not_literal_subadd :
    ¬ (lpAlpha 2 (1 + 1) (0 + 0) ≤ lpAlpha 2 1 1 + lpAlpha 2 0 0) := by
  intro h
  have h1 : lpAlpha 2 (1 + 1) (0 + 0) = 2 := by
    norm_num [lpAlpha]
  have h2 : lpAlpha 2 0 0 = 0 := by
    norm_num [lpAlpha]
  have h3' : lpAlpha 2 (1 + 1) (0 + 0) ≤ lpAlpha 2 1 1 := by
    simpa [h2] using h
  have h4' : (2 : ℝ≥0) ≤ ((2 : ℝ≥0) ^ ((1 : ℝ) / 2)) := by
    rw [h1] at h3'
    simpa [lpAlpha, one_add_one_eq_two] using h3'
  have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    exact_mod_cast h4'
  have hsq : ((2 : ℝ) ^ 2) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by nlinarith
  have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

end LatticeAndAlpha

section UltraNorms

variable {M : Type u} [Category.{v} M] [Abelian M]

/-- An ultra norm on an abelian category `M`: a norm whose associated
homogeneous valuation is ultra. -/
def AbelianNorm.IsUltra (N : AbelianNorm M) : Prop :=
  N.toValuation.IsUltra

private def cokernel_biprod_map_iso {X₀ X₁ Y₀ Y₁ : M} (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) :
    cokernel (biprod.map f g) ≅ cokernel f ⊞ cokernel g := by
  let π : X₁ ⊞ Y₁ ⟶ cokernel f ⊞ cokernel g := biprod.map (cokernel.π f) (cokernel.π g)
  have hcond : biprod.map f g ≫ π = 0 := by
    apply biprod.hom_ext' <;> simp [π]
  have hcolim : IsColimit (CokernelCofork.ofπ π hcond) := by
    refine CokernelCofork.IsColimit.ofπ _ _
      (fun k hk ↦ biprod.desc
        (cokernel.desc f (biprod.inl ≫ k) (by
          rw [← Category.assoc, ← biprod.inl_map, Category.assoc, hk, comp_zero]))
        (cokernel.desc g (biprod.inr ≫ k) (by
          rw [← Category.assoc, ← biprod.inr_map, Category.assoc, hk, comp_zero])))
      (fun k hk ↦ by
        apply biprod.hom_ext' <;> simp [π])
      (fun k hk m hm ↦ by
        refine (cancel_epi π).1 ?_
        rw [hm]
        apply biprod.hom_ext' <;> simp [π])
  exact (colimit.isColimit _).coconePointUniqueUpToIso hcolim

/-- Characterization: `N.toValuation.IsBiprodMonoLeMax` holds if and only
if `N (X ⊞ Y) = max (N X) (N Y)` for all objects `X` and `Y`. -/
theorem AbelianNorm.biprod_mono_le_max_iff_map_biprod_eq_max (N : AbelianNorm M) :
    N.toValuation.IsBiprodMonoLeMax ↔ ∀ X Y : M, N (X ⊞ Y) = max (N X) (N Y) := by
  constructor
  · intro h X Y
    have hsplit := (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact
    have hge : max (N X) (N Y) ≤ N (X ⊞ Y) := N.max_le_of_shortExact hsplit
    have hm1 : Mono (0 : (0 : M) ⟶ X) := inferInstance
    have hm2 : Mono (0 : (0 : M) ⟶ Y) := inferInstance
    have hle0 := h (0 : (0 : M) ⟶ X) (0 : (0 : M) ⟶ Y) hm1 hm2
    have hk : N (kernel (biprod.map (0 : (0 : M) ⟶ X) (0 : (0 : M) ⟶ Y))) = 0 := by
      have hk0 : IsZero (kernel (biprod.map (0 : (0 : M) ⟶ X) (0 : (0 : M) ⟶ Y))) :=
        KernelFork.IsLimit.isZero_of_mono (limit.isLimit _)
      exact N.map_eq_zero_of_isZero hk0
    have hc : N (cokernel (biprod.map (0 : (0 : M) ⟶ X) (0 : (0 : M) ⟶ Y))) = N (X ⊞ Y) := by
      rw [N.map_eq_of_iso (cokernel_biprod_map_iso _ _)]
      have hX : cokernel (0 : (0 : M) ⟶ X) ≅ X := cokernelZeroIsoTarget
      have hY : cokernel (0 : (0 : M) ⟶ Y) ≅ Y := cokernelZeroIsoTarget
      exact N.map_eq_of_iso (biprod.mapIso hX hY)
    have hle : N (X ⊞ Y) ≤ max (N X) (N Y) := by
      rw [AbelianNorm.toValuation_apply, AbelianNorm.toValuation_zero_left,
        AbelianNorm.toValuation_zero_left, hk, zero_add, hc] at hle0
      exact hle0
    exact le_antisymm hle hge
  · intro h X₀ X₁ Y₀ Y₁ f g hf hg
    have _ := hf
    have _ := hg
    have _ : Mono (biprod.map f g) := biprod.map_mono f g
    have hkf : N (kernel f) = 0 :=
      N.map_eq_zero_of_isZero (KernelFork.IsLimit.isZero_of_mono (limit.isLimit _))
    have hkg : N (kernel g) = 0 :=
      N.map_eq_zero_of_isZero (KernelFork.IsLimit.isZero_of_mono (limit.isLimit _))
    have hkfg : N (kernel (biprod.map f g)) = 0 :=
      N.map_eq_zero_of_isZero (KernelFork.IsLimit.isZero_of_mono (limit.isLimit _))
    have hcfg : N (cokernel (biprod.map f g)) = max (N (cokernel f)) (N (cokernel g)) := by
      rw [N.map_eq_of_iso (cokernel_biprod_map_iso f g), h]
    simp [hkf, hkg, hkfg, hcfg]

lemma isTMinimal_iff_normOfValuation (ω : Valuation M)
    (hpo : ω.IsPushoutNonExpansive) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) (t : ℝ≥0) {A X : M} (f : A ⟶ X) :
    ω.IsTMinimal t f ↔ (normOfValuation ω hpo hpb hcs).toValuation.IsTMinimal t f := by
  have heq : ∀ {B Y : M} (m : B ⟶ Y), Mono m →
      ω m = (normOfValuation ω hpo hpb hcs).toValuation m := by
    intro B Y m hm
    have hk : normOfValuation ω hpo hpb hcs (kernel m) = 0 :=
      (normOfValuation ω hpo hpb hcs).map_eq_zero_of_isZero
        (KernelFork.IsLimit.isZero_of_mono (limit.isLimit _))
    rw [ω.map_eq_normOfValuation_cokernel_of_mono hpo hpb hcs m, AbelianNorm.toValuation_apply, hk,
      zero_add]
  constructor
  · intro h
    refine ⟨h.mono, ?_, fun {B} g u hg hgu hu ↦ h.isIso_of_comp g u hg ?_ hu⟩
    · rw [← heq f h.mono]
      exact h.val_le
    · rw [heq g hg]
      exact hgu
  · intro h
    refine ⟨h.mono, ?_, fun {B} g u hg hgu hu ↦ h.isIso_of_comp g u hg ?_ hu⟩
    · rw [heq f h.mono]
      exact h.val_le
    · rw [← heq g hg]
      exact hgu

private lemma isBiprodMonoLeMax_iff_normOfValuation (ω : Valuation M)
    (hpo : ω.IsPushoutNonExpansive) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) :
    ω.IsBiprodMonoLeMax ↔ (normOfValuation ω hpo hpb hcs).toValuation.IsBiprodMonoLeMax := by
  have heq : ∀ {B Y : M} (m : B ⟶ Y), Mono m →
      ω m = (normOfValuation ω hpo hpb hcs).toValuation m := by
    intro B Y m hm
    have hk : normOfValuation ω hpo hpb hcs (kernel m) = 0 :=
      (normOfValuation ω hpo hpb hcs).map_eq_zero_of_isZero
        (KernelFork.IsLimit.isZero_of_mono (limit.isLimit _))
    rw [ω.map_eq_normOfValuation_cokernel_of_mono hpo hpb hcs m, AbelianNorm.toValuation_apply, hk,
      zero_add]
  constructor
  · intro h X₀ X₁ Y₀ Y₁ f g hf hg
    have _ := hf
    have _ := hg
    have hfg : Mono (biprod.map f g) := biprod.map_mono f g
    rw [← heq f hf, ← heq g hg, ← heq (biprod.map f g) hfg]
    exact h f g hf hg
  · intro h X₀ X₁ Y₀ Y₁ f g hf hg
    have _ := hf
    have _ := hg
    have hfg : Mono (biprod.map f g) := biprod.map_mono f g
    rw [heq f hf, heq g hg, heq (biprod.map f g) hfg]
    exact h f g hf hg

/-- Proposition (`\label{asdfdfghdfhsfgh}` part 1a): `ω` is ultra if and only if `N_ω` is ultra. -/
theorem Valuation.isUltra_iff_normOfValuation_isUltra (ω : Valuation M)
    (hpo : ω.IsPushoutNonExpansive) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) :
    ω.IsUltra ↔ (normOfValuation ω hpo hpb hcs).IsUltra := by
  let N := normOfValuation ω hpo hpb hcs
  constructor
  · intro h
    refine ⟨N.toValuation_isPullbackNonExpansive,
      (isBiprodMonoLeMax_iff_normOfValuation ω hpo hpb hcs).mp h.biprod_mono_le_max,
      fun t X ↦ ?_⟩
    obtain ⟨A, f, hf⟩ := h.exists_tMinimal t X
    exact ⟨A, f, (isTMinimal_iff_normOfValuation ω hpo hpb hcs t f).mp hf⟩
  · intro h
    refine ⟨hpb,
      (isBiprodMonoLeMax_iff_normOfValuation ω hpo hpb hcs).mpr h.biprod_mono_le_max,
      fun t X ↦ ?_⟩
    obtain ⟨A, f, hf⟩ := h.exists_tMinimal t X
    exact ⟨A, f, (isTMinimal_iff_normOfValuation ω hpo hpb hcs t f).mpr hf⟩

/-- Proposition (`\label{asdfdfghdfhsfgh}` part 1b): the `t`-shift with respect to `ω` coincides
with the `t`-shift with respect to `N_ω` up to canonical unique isomorphism commuting with `T`. -/
def Valuation.tShiftObjIsoNormOfValuation (ω : Valuation M)
    (hpo : ω.IsPushoutNonExpansive) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) (hω : ω.IsUltra) (X : M) (t : ℝ≥0) :
    ω.tShiftObj hω X t ≅
      (normOfValuation ω hpo hpb hcs).toValuation.tShiftObj
        ((ω.isUltra_iff_normOfValuation_isUltra hpo hpb hcs).mp hω) X t := by
  let N := normOfValuation ω hpo hpb hcs
  let hN : N.IsUltra := (ω.isUltra_iff_normOfValuation_isUltra hpo hpb hcs).mp hω
  have hm1 : N.toValuation.IsTMinimal t (ω.tShiftHom hω X t) :=
    (isTMinimal_iff_normOfValuation ω hpo hpb hcs t _).mp (ω.tShiftHom_isTMinimal hω X t)
  have hm2 : N.toValuation.IsTMinimal t (N.toValuation.tShiftHom hN X t) :=
    N.toValuation.tShiftHom_isTMinimal hN X t
  have huniq := Valuation.existsUnique_iso_of_isTMinimal N.toValuation
    N.toValuation_isPullbackNonExpansive hN.biprod_mono_le_max hm1 hm2
  have _ : IsIso huniq.choose := huniq.choose_spec.1.1
  exact asIso huniq.choose

/-- The canonical isomorphism `tShiftObjIsoNormOfValuation` commutes with the shift
inclusions (`\label{asdfdfghdfhsfgh}` part 1b). -/
@[reassoc (attr := simp)]
theorem Valuation.tShiftObjIsoNormOfValuation_hom_comp (ω : Valuation M)
    (hpo : ω.IsPushoutNonExpansive) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) (hω : ω.IsUltra) (X : M) (t : ℝ≥0) :
    (ω.tShiftObjIsoNormOfValuation hpo hpb hcs hω X t).hom ≫
      (normOfValuation ω hpo hpb hcs).toValuation.tShiftHom
        ((ω.isUltra_iff_normOfValuation_isUltra hpo hpb hcs).mp hω) X t =
      ω.tShiftHom hω X t := by
  let N := normOfValuation ω hpo hpb hcs
  let hN : N.IsUltra := (ω.isUltra_iff_normOfValuation_isUltra hpo hpb hcs).mp hω
  have hm1 : N.toValuation.IsTMinimal t (ω.tShiftHom hω X t) :=
    (isTMinimal_iff_normOfValuation ω hpo hpb hcs t _).mp (ω.tShiftHom_isTMinimal hω X t)
  have hm2 : N.toValuation.IsTMinimal t (N.toValuation.tShiftHom hN X t) :=
    N.toValuation.tShiftHom_isTMinimal hN X t
  have huniq := Valuation.existsUnique_iso_of_isTMinimal N.toValuation
    N.toValuation_isPullbackNonExpansive hN.biprod_mono_le_max hm1 hm2
  exact huniq.choose_spec.1.2

/-- Proposition (`\label{asdfdfghdfhsfgh}` part 2): if `ω` is push-out/pull-back non-expansive,
composition sub-additive, and ultra, then `f[t]` is an epimorphism whenever `f` is. -/
theorem Valuation.epi_tShiftMap_of_epi (ω : Valuation M)
    (hpo : ω.IsPushoutNonExpansive) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) (hω : ω.IsUltra) {X Y : M} (f : X ⟶ Y) [hf : Epi f]
    (t : ℝ≥0) : Epi (ω.tShiftMap hω f t) := by
  let N := normOfValuation ω hpo hpb hcs
  let g := ω.tShiftHom hω X t ≫ f
  let I := Abelian.image g
  let e : ω.tShiftObj hω X t ⟶ I := Abelian.factorThruImage g
  let m : I ⟶ Y := Abelian.image.ι g
  have hmMono : Mono m := inferInstance
  have heEpi : Epi e := inferInstance
  have hsq : ω.tShiftHom hω X t ≫ f = e ≫ m := by simp [g, e, m]
  let cmap : cokernel (ω.tShiftHom hω X t) ⟶ cokernel m :=
    cokernel.map (ω.tShiftHom hω X t) m e f hsq
  have hcmapEpi : Epi cmap := by
    have hcomp : cokernel.π (ω.tShiftHom hω X t) ≫ cmap = f ≫ cokernel.π m := by
      simp [cmap]
    have _ : Epi (f ≫ cokernel.π m) := epi_comp f (cokernel.π m)
    exact epi_of_epi_fac hcomp
  have hmVal : ω m ≤ t := by
    rw [ω.map_eq_normOfValuation_cokernel_of_mono hpo hpb hcs m]
    calc
      N (cokernel m) ≤ N (cokernel (ω.tShiftHom hω X t)) := N.le_of_epi cmap
      _ = ω (ω.tShiftHom hω X t) :=
        (ω.map_eq_normOfValuation_cokernel_of_mono hpo hpb hcs (ω.tShiftHom hω X t)).symm
      _ ≤ t := ω.tShiftHom_val_le hω X t
  obtain ⟨h, hh, _⟩ := Valuation.existsUnique_hom_of_isTMinimal ω hω.pullback_non_exp
    hω.biprod_mono_le_max (ω.tShiftHom_isTMinimal hω Y t) hmMono hmVal
  have hhMono : Mono h := mono_of_mono_fac hh
  have hf_comp_h : ω.tShiftMap hω f t ≫ h = e := by
    refine (cancel_mono m).1 ?_
    calc
      (ω.tShiftMap hω f t ≫ h) ≫ m = ω.tShiftMap hω f t ≫ h ≫ m := Category.assoc _ _ _
      _ = ω.tShiftMap hω f t ≫ ω.tShiftHom hω Y t := by rw [hh]
      _ = ω.tShiftHom hω X t ≫ f := ω.tShiftMap_comp_tShiftHom hω f t
      _ = e ≫ m := hsq
  have hhEpi : Epi h := epi_of_epi_fac hf_comp_h
  have _ : IsIso h := isIso_of_mono_of_epi h
  have hfac : ω.tShiftMap hω f t = e ≫ inv h := by
    rw [← hf_comp_h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hfac]
  exact epi_comp e (inv h)

end UltraNorms

/-- The discrete norm on an abelian category `M`, assigning `0` to zero objects and `1` to
nonzero objects (non-vacuity witness for ultra norms and ultra valuations). -/
def discreteNorm (M : Type u) [Category.{v} M] [Abelian M] : AbelianNorm M where
  toFun X := by classical exact if IsZero X then 0 else 1
  map_zero := by classical simp [isZero_zero M]
  max_le_of_shortExact := fun {S} hS ↦ by
    classical
    have _ := hS.mono_f
    have _ := hS.epi_g
    by_cases hY : IsZero S.X₂
    · have hX₁ : IsZero S.X₁ := by
        rw [IsZero.iff_id_eq_zero]
        exact (cancel_mono S.f).1 (hY.eq_of_tgt _ _)
      have hX₃ : IsZero S.X₃ := by
        rw [IsZero.iff_id_eq_zero]
        exact (cancel_epi S.g).1 (hY.eq_of_src _ _)
      simp [hY, hX₁, hX₃]
    · simp only [hY, ↓reduceIte]
      refine max_le ?_ ?_ <;> split_ifs <;> simp
  le_add_of_shortExact := fun {S} hS ↦ by
    classical
    by_cases hY : IsZero S.X₂
    · simp [hY]
    · simp only [hY, ↓reduceIte]
      by_cases h1 : IsZero S.X₁
      · by_cases h3 : IsZero S.X₃
        · have hf : IsIso S.f := hS.isIso_f_iff.mpr h3
          have hY' : IsZero S.X₂ := h1.of_iso (asIso S.f).symm
          exact False.elim (hY hY')
        · simp [h1, h3]
      · simp [h1]

/-- The discrete norm on any abelian category `M` is an ultra norm. -/
theorem discreteNorm_isUltra (M : Type u) [Category.{v} M] [Abelian M] :
    (discreteNorm M).IsUltra := by
  classical
  refine ⟨(discreteNorm M).toValuation_isPullbackNonExpansive, ?_, fun t X ↦ ?_⟩
  · refine (discreteNorm M).biprod_mono_le_max_iff_map_biprod_eq_max.mpr fun X Y ↦ ?_
    change (if IsZero (X ⊞ Y) then 0 else 1) =
      max (if IsZero X then 0 else 1) (if IsZero Y then 0 else 1)
    rw [biprod_isZero_iff]
    by_cases hX : IsZero X <;> by_cases hY : IsZero Y <;> simp [hX, hY]
  · by_cases ht : t < 1
    · refine ⟨X, 𝟙 X, ⟨inferInstance, ?_, fun {B} g h hg hgt hhg ↦ ?_⟩⟩
      · rw [Valuation.map_id]
        exact zero_le
      · have hct : discreteNorm M (cokernel g) ≤ (t : ℝ≥0∞) := by
          have hk : discreteNorm M (kernel g) = 0 :=
            (discreteNorm M).map_eq_zero_of_isZero
              (KernelFork.IsLimit.isZero_of_mono (limit.isLimit _))
          simpa [AbelianNorm.toValuation_apply, hk] using hgt
        have hc0 : IsZero (cokernel g) := by
          by_contra hnz
          have h1 : (1 : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by
            simpa [discreteNorm, hnz] using hct
          have h1' : (1 : ℝ≥0) ≤ t := ENNReal.coe_le_coe.mp h1
          exact (not_le_of_gt ht h1')
        have hπ : cokernel.π g = 0 := hc0.eq_of_tgt _ _
        have hepi : Epi g := Abelian.epi_of_cokernel_π_eq_zero g hπ
        have hiso : IsIso g := isIso_of_mono_of_epi g
        rw [Category.comp_id] at hhg
        rwa [hhg]
    · have ht1 : (1 : ℝ≥0) ≤ t := le_of_not_gt ht
      refine ⟨0, (0 : (0 : M) ⟶ X),
        ((discreteNorm M).toValuation.isTMinimal_zero_iff t X).mpr ?_⟩
      rw [(discreteNorm M).toValuation_zero_left]
      have hN1 : discreteNorm M X ≤ 1 := by
        change (if IsZero X then (0 : ℝ≥0∞) else 1) ≤ 1
        split_ifs <;> simp
      exact le_trans hN1 (ENNReal.coe_le_coe.mpr ht1)

end Papers.arxiv_2608_14915

end
