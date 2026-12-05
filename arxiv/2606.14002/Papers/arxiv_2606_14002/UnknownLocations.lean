module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, R. N. Mohapatra,
   Jen-Chih Yao, "The structure of optimal dual frames for probabilistic erasures under
   Hilbert--Schmidt norm", arXiv:2606.14002, https://arxiv.org/abs/2606.14002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shankhadeep Mondal, R. N. Mohapatra, and Jen-Chih Yao, "The structure of optimal dual frames for
probabilistic erasures under Hilbert--Schmidt norm", arXiv:2606.14002 (v1),
https://arxiv.org/abs/2606.14002. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_14002/README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Spark
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2606_14002.Preliminaries

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Recovery of Probabilistically Erased Frame Coefficients at Unknown Locations

Unknown-location recovery of probabilistically erased finite-frame coefficients from Section 4 of
Mondal--Mohapatra--Yao (`arXiv:2606.14002v1`), including ordered coordinate projections and
restricted analysis operators, positive-probability survival sets, probabilistic almost robustness,
subspace range characterizations, generic nonzero rescaling of full-spark frames, and subspace
nullspace testing for probability-one survival-set identification.

## Main declarations

* Restricted analysis & survival sets: `Papers.arxiv_2606_14002.coordProjOfCard`,
  `Papers.arxiv_2606_14002.restrictedAnalysis`, `Papers.arxiv_2606_14002.survivalSet`,
  `Papers.arxiv_2606_14002.posSurvivalSets`, `Papers.arxiv_2606_14002.IsProbAlmostRobust`,
  `Papers.arxiv_2606_14002.volume_iUnion_properSubmodules_eq_zero`.
* Geometric characterization & counterexample:
  `Papers.arxiv_2606_14002.isProbAlmostRobust_iff_not_range_le`,
  `Papers.arxiv_2606_14002.isProbAlmostRobust_iff_pairwise_range_ne_of_injective`,
  `Papers.arxiv_2606_14002.counterexampleFourTwoFrame`,
  `Papers.arxiv_2606_14002.isFrame_counterexampleFourTwoFrame`,
  `Papers.arxiv_2606_14002.pairwise_range_ne_counterexampleFourTwoFrame`,
  `Papers.arxiv_2606_14002.range_lt_counterexampleFourTwoFrame`,
  `Papers.arxiv_2606_14002.not_isProbAlmostRobust_counterexampleFourTwoFrame`.
* Rescaling counterexamples & full-spark generic scaling:
  `Papers.arxiv_2606_14002.not_isProbAlmostRobust_smul_counterexampleFourTwoFrame`,
  `Papers.arxiv_2606_14002.counterexampleFourThreeSpanningFrame`,
  `Papers.arxiv_2606_14002.isFrame_counterexampleFourThreeSpanningFrame`,
  `Papers.arxiv_2606_14002.span_image_eq_top_counterexampleFourThreeSpanningFrame`,
  `Papers.arxiv_2606_14002.not_isProbAlmostRobust_smul_counterexampleFourThreeSpanningFrame`,
  `Papers.arxiv_2606_14002.IsFullSparkFamily`,
  `Papers.arxiv_2606_14002.isFullSparkFamily_iff_isFullSpark`,
  `Papers.arxiv_2606_14002.exists_nonzero_scaling_isProbAlmostRobust`,
  `Papers.arxiv_2606_14002.ae_scaling_isProbAlmostRobust`,
  `Papers.arxiv_2606_14002.ae_scaling_isProbAlmostRobust_real`,
  `Papers.arxiv_2606_14002.ae_scaling_isProbAlmostRobust_complex`,
  `Papers.arxiv_2606_14002.fullSparkFourTwoFrame`.
* Nullspace testing & probability-one identification:
  `Papers.arxiv_2606_14002.orthogonalTestMap`, `Papers.arxiv_2606_14002.ker_orthogonalTestMap`,
  `Papers.arxiv_2606_14002.exists_properSubspaces_identification`,
  `Papers.arxiv_2606_14002.ae_identification_of_absolutelyContinuous`,
  `Papers.arxiv_2606_14002.prob_one_identification`,
  `Papers.arxiv_2606_14002.prob_one_identification_of_card_eq`.

## Source correspondence

Corresponds to Section 4 (`\label{sec:unknown_locations_prob}`, lines 850--1017) of
`arXiv:2606.14002v1`:
* Restricted analysis maps & survival sets (lines 859--878):
  `Papers.arxiv_2606_14002.coordProjOfCard`, `Papers.arxiv_2606_14002.restrictedAnalysis`,
  `Papers.arxiv_2606_14002.survivalSet`, `Papers.arxiv_2606_14002.posSurvivalSets`.
* `\label{def:prob_almost_robust}`: `Papers.arxiv_2606_14002.IsProbAlmostRobust`,
  `Papers.arxiv_2606_14002.volume_iUnion_properSubmodules_eq_zero`.
* `\label{thm:prob_robust_characterization}`:
  `Papers.arxiv_2606_14002.isProbAlmostRobust_iff_not_range_le`,
  `Papers.arxiv_2606_14002.isProbAlmostRobust_iff_pairwise_range_ne_of_injective`.
* `\label{thm:prob_scaling}`: `Papers.arxiv_2606_14002.IsFullSparkFamily`,
  `Papers.arxiv_2606_14002.exists_nonzero_scaling_isProbAlmostRobust`,
  `Papers.arxiv_2606_14002.ae_scaling_isProbAlmostRobust`.
* `\label{thm:prob_identification}`:
  `Papers.arxiv_2606_14002.exists_properSubspaces_identification`,
  `Papers.arxiv_2606_14002.ae_identification_of_absolutelyContinuous`,
  `Papers.arxiv_2606_14002.prob_one_identification`,
  `Papers.arxiv_2606_14002.prob_one_identification_of_card_eq`.

## Formalization Notes

* In `\label{thm:prob_robust_characterization}` (`arXiv:2606.14002v1`, lines 894--930), pairwise
  non-equality `range T_I ≠ range T_J` does not suffice when one restricted analysis range is
  strictly contained in another (`Papers.arxiv_2606_14002.counterexampleFourTwoFrame`,
  `Papers.arxiv_2606_14002.pairwise_range_ne_counterexampleFourTwoFrame`,
  `Papers.arxiv_2606_14002.range_lt_counterexampleFourTwoFrame`,
  `Papers.arxiv_2606_14002.not_isProbAlmostRobust_counterexampleFourTwoFrame`); the exact
  geometric condition is pairwise non-inclusion `¬ (range T_I ≤ range T_J)`
  (`Papers.arxiv_2606_14002.isProbAlmostRobust_iff_not_range_le`), which coincides with pairwise
  non-equality when every `T_I` is injective
  (`Papers.arxiv_2606_14002.isProbAlmostRobust_iff_pairwise_range_ne_of_injective`).
* In `\label{thm:prob_scaling}` (`arXiv:2606.14002v1`, lines 937--960), excess `N = n + k` with
  `m < k` alone (and even spanning of every `(N - m)`-element subfamily) does not ensure a nonzero
  rescaling achieves probabilistic almost robustness
  (`Papers.arxiv_2606_14002.not_isProbAlmostRobust_smul_counterexampleFourTwoFrame`,
  `Papers.arxiv_2606_14002.not_isProbAlmostRobust_smul_counterexampleFourThreeSpanningFrame`);
  assuming full spark (`Papers.arxiv_2606_14002.IsFullSparkFamily`) yields both algebraic
  existence and Lebesgue-a.e. generic scaling
  (`Papers.arxiv_2606_14002.exists_nonzero_scaling_isProbAlmostRobust`,
  `Papers.arxiv_2606_14002.ae_scaling_isProbAlmostRobust`).
-/

@[expose] public section

namespace Papers.arxiv_2606_14002

noncomputable section

open FiniteFrame MeasureTheory Module
open scoped InnerProductSpace

/-! ### Restricted Analysis Operators, Survival Sets, and Probabilistic Almost Robustness -/

section RestrictedAnalysis
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [LinearOrder ι]
variable (𝕜) in
/-- Ordered coordinate projection along `I.orderEmbOfFin hI` for `I : Finset ι` of size `r`. -/
def coordProjOfCard (I : Finset ι) {r : ℕ} (hI : I.card = r) :
    EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 (Fin r) where
  toFun c := WithLp.toLp 2 fun j ↦ c (I.orderEmbOfFin hI j)
  map_add' _ _ := PiLp.ext fun _ ↦ rfl
  map_smul' _ _ := PiLp.ext fun _ ↦ rfl
variable (𝕜) in
/-- Definitional equation for `Papers.arxiv_2606_14002.coordProjOfCard`. -/
theorem coordProjOfCard_def (I : Finset ι) {r : ℕ} (hI : I.card = r) (c : EuclideanSpace 𝕜 ι) :
    coordProjOfCard 𝕜 I hI c = WithLp.toLp 2 fun j ↦ c (I.orderEmbOfFin hI j) := rfl
@[simp, grind =]
theorem coordProjOfCard_apply (I : Finset ι) {r : ℕ} (hI : I.card = r) (c : EuclideanSpace 𝕜 ι)
    (j : Fin r) : coordProjOfCard 𝕜 I hI c j = c (I.orderEmbOfFin hI j) := rfl
variable (𝕜) in
/-- Restricted analysis map `T_I = P_I ∘ T_F` sending `f` to `(⟪F i_j, f⟫_𝕜)_{j : Fin r}`. -/
def restrictedAnalysis (F : ι → E) (I : Finset ι) {r : ℕ} (hI : I.card = r) :
    E →ₗ[𝕜] EuclideanSpace 𝕜 (Fin r) := coordProjOfCard 𝕜 I hI ∘ₗ TauCeti.analysisMap 𝕜 F
variable (𝕜) in
/-- Definitional equation for `Papers.arxiv_2606_14002.restrictedAnalysis`. -/
theorem restrictedAnalysis_def (F : ι → E) (I : Finset ι) {r : ℕ} (hI : I.card = r) :
    restrictedAnalysis 𝕜 F I hI = coordProjOfCard 𝕜 I hI ∘ₗ TauCeti.analysisMap 𝕜 F := rfl
@[simp, grind =]
theorem restrictedAnalysis_apply (F : ι → E) (I : Finset ι) {r : ℕ} (hI : I.card = r) (f : E)
    (j : Fin r) : restrictedAnalysis 𝕜 F I hI f j = ⟪F (I.orderEmbOfFin hI j), f⟫_𝕜 := by
  simp [restrictedAnalysis_def]
/-- Membership in `ker (restrictedAnalysis 𝕜 F I hI)` is orthogonality to `F i` for all `i ∈ I`. -/
theorem mem_ker_restrictedAnalysis_iff (F : ι → E) (I : Finset ι) {r : ℕ} (hI : I.card = r)
    (f : E) : f ∈ LinearMap.ker (restrictedAnalysis 𝕜 F I hI) ↔ ∀ i ∈ I, ⟪F i, f⟫_𝕜 = 0 := by
  rw [LinearMap.mem_ker, PiLp.ext_iff]; simp only [restrictedAnalysis_apply, PiLp.zero_apply]
  refine ⟨fun h i hi ↦ ?_, fun h j ↦ h (I.orderEmbOfFin hI j) (I.orderEmbOfFin_mem hI j)⟩
  have hmem : i ∈ Set.range (I.orderEmbOfFin hI) := by rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨j, rfl⟩ := hmem; exact h j
/-- `restrictedAnalysis 𝕜 F I hI` is injective iff `F '' I` spans `E`. -/
theorem injective_restrictedAnalysis_iff_span_image_eq_top (F : ι → E)
    (I : Finset ι) {r : ℕ} (hI : I.card = r) :
    Function.Injective (restrictedAnalysis 𝕜 F I hI) ↔ Submodule.span 𝕜 (F '' (I : Set ι)) = ⊤ := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  set W : Submodule 𝕜 E := Submodule.span 𝕜 (F '' (I : Set ι))
  have hker : ∀ f : E, f ∈ LinearMap.ker (restrictedAnalysis 𝕜 F I hI) ↔ f ∈ Wᗮ := fun f ↦ by
    rw [mem_ker_restrictedAnalysis_iff, Submodule.mem_orthogonal]
    refine ⟨fun h w hw ↦ Submodule.span_induction (p := fun u _ ↦ ⟪u, f⟫_𝕜 = 0) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw,
      fun h i hi ↦ h (F i) (Submodule.subset_span ⟨i, hi, rfl⟩)⟩
    rintro _ ⟨i, hi, rfl⟩; exact h i hi
  simp_rw [hker]; rw [← Submodule.eq_bot_iff, Submodule.orthogonal_eq_bot_iff]
end RestrictedAnalysis

section SurvivalSets
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The survival index set `I = Λᶜ` complementary to an erasure set `Λ : Finset ι`. -/
def survivalSet (Λ : Finset ι) : Finset ι := Λᶜ
/-- Definitional equation for `Papers.arxiv_2606_14002.survivalSet`. -/
theorem survivalSet_def (Λ : Finset ι) : survivalSet Λ = Λᶜ := rfl
@[simp, grind =]
theorem mem_survivalSet_iff {Λ : Finset ι} {i : ι} : i ∈ survivalSet Λ ↔ i ∉ Λ := Finset.mem_compl
@[simp]
theorem compl_survivalSet (Λ : Finset ι) : (survivalSet Λ)ᶜ = Λ := compl_compl Λ
@[simp, grind =]
theorem card_survivalSet (Λ : Finset ι) : (survivalSet Λ).card = Fintype.card ι - Λ.card :=
  Finset.card_compl Λ
/-- Survival sets `I` of size `card ι - m` with positive erasure probability `P Iᶜ ≠ 0`. -/
def posSurvivalSets (P : PMF (Finset ι)) (m : ℕ) : Finset (Finset ι) :=
  Finset.univ.filter fun I ↦ I.card = Fintype.card ι - m ∧ P Iᶜ ≠ 0
/-- Definitional equation for `Papers.arxiv_2606_14002.posSurvivalSets`. -/
theorem posSurvivalSets_def (P : PMF (Finset ι)) (m : ℕ) :
    posSurvivalSets P m = Finset.univ.filter fun I ↦ I.card = Fintype.card ι - m ∧ P Iᶜ ≠ 0 := rfl
@[simp, grind =]
theorem mem_posSurvivalSets_iff {P : PMF (Finset ι)} {m : ℕ} {I : Finset ι} :
    I ∈ posSurvivalSets P m ↔ I.card = Fintype.card ι - m ∧ P Iᶜ ≠ 0 := by
  simp [posSurvivalSets_def]
/-- Every survival set in `posSurvivalSets P m` has cardinality `Fintype.card ι - m`. -/
theorem card_of_mem_posSurvivalSets (P : PMF (Finset ι)) (m : ℕ) :
    ∀ I ∈ posSurvivalSets P m, I.card = Fintype.card ι - m :=
  fun _ hI ↦ (mem_posSurvivalSets_iff.mp hI).1
/-- Every survival set in `posSurvivalSets P m` has positive erasure probability `P Iᶜ ≠ 0`. -/
theorem apply_compl_ne_zero_of_mem_posSurvivalSets (P : PMF (Finset ι)) {m : ℕ} {I : Finset ι}
    (hI : I ∈ posSurvivalSets P m) : P Iᶜ ≠ 0 := (mem_posSurvivalSets_iff.mp hI).2
/-- If `Λ` is in the support of `P` and `Λ.card = m`, then `survivalSet Λ ∈ posSurvivalSets P m`. -/
theorem survivalSet_mem_posSurvivalSets_of_card {P : PMF (Finset ι)} {m : ℕ} {Λ : Finset ι}
    (hΛ : Λ ∈ P.support) (hcard : Λ.card = m) : survivalSet Λ ∈ posSurvivalSets P m :=
  mem_posSurvivalSets_iff.mpr ⟨by rw [card_survivalSet, hcard],
    by rw [compl_survivalSet]; exact (PMF.mem_support_iff P Λ).mp hΛ⟩
end SurvivalSets

section ProbAlmostRobust
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
/-- Any finite union of proper `𝕜`-subspaces of finite-dimensional `E` has Haar measure zero. -/
theorem volume_iUnion_properSubmodules_eq_zero [FiniteDimensional 𝕜 E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (@volume E _)] (H₀ : Finset (Submodule 𝕜 E))
    (hproper : ∀ W ∈ H₀, W < ⊤) : volume (⋃ W ∈ H₀, (W : Set E)) = 0 := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ 𝕜 E
  refine (measure_biUnion_null_iff H₀.countable_toSet).mpr fun W hW ↦ ?_
  have hne : W.restrictScalars ℝ ≠ ⊤ := fun htop ↦ (hproper W hW).ne <|
    eq_top_iff.mpr fun x _ ↦ show x ∈ W.restrictScalars ℝ by rw [htop]; trivial
  exact Measure.addHaar_submodule (volume : Measure E) (W.restrictScalars ℝ) hne

section OrderedFintype
variable [Fintype ι] [LinearOrder ι]
variable (𝕜) in
/-- Probabilistic almost robustness: outside a finite union of proper subspaces of `E`,
`restrictedAnalysis 𝕜 F I _ f` avoids `range (restrictedAnalysis 𝕜 F J _)` for all `I ≠ J`. -/
def IsProbAlmostRobust (F : ι → E) (m : ℕ) (ℐₘ : Finset (Finset ι))
    (hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m) : Prop :=
  ∃ H₀ : Finset (Submodule 𝕜 E), (∀ W ∈ H₀, W < ⊤) ∧ ∀ f : E, (∀ W ∈ H₀, f ∉ W) →
    ∀ I (hI : I ∈ ℐₘ) J (hJ : J ∈ ℐₘ), I ≠ J → restrictedAnalysis 𝕜 F I (hcard I hI) f ∉
      LinearMap.range (restrictedAnalysis 𝕜 F J (hcard J hJ))
variable (𝕜) in
/-- Definitional equation for `Papers.arxiv_2606_14002.IsProbAlmostRobust`. -/
theorem isProbAlmostRobust_def (F : ι → E) (m : ℕ) (ℐₘ : Finset (Finset ι))
    (hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m) :
    IsProbAlmostRobust 𝕜 F m ℐₘ hcard = (∃ H₀ : Finset (Submodule 𝕜 E), (∀ W ∈ H₀, W < ⊤) ∧
      ∀ f : E, (∀ W ∈ H₀, f ∉ W) → ∀ I (hI : I ∈ ℐₘ) J (hJ : J ∈ ℐₘ), I ≠ J →
        restrictedAnalysis 𝕜 F I (hcard I hI) f ∉
          LinearMap.range (restrictedAnalysis 𝕜 F J (hcard J hJ))) := rfl
@[simp, grind =]
theorem isProbAlmostRobust_iff {F : ι → E} {m : ℕ} {ℐₘ : Finset (Finset ι)}
    {hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m} :
    IsProbAlmostRobust 𝕜 F m ℐₘ hcard ↔ ∃ H₀ : Finset (Submodule 𝕜 E), (∀ W ∈ H₀, W < ⊤) ∧
      ∀ f : E, (∀ W ∈ H₀, f ∉ W) → ∀ I (hI : I ∈ ℐₘ) J (hJ : J ∈ ℐₘ), I ≠ J →
        restrictedAnalysis 𝕜 F I (hcard I hI) f ∉
          LinearMap.range (restrictedAnalysis 𝕜 F J (hcard J hJ)) := Iff.rfl
private lemma exists_forall_notMem_of_lt_top (H₀ : Finset (Submodule 𝕜 E))
    (hproper : ∀ W ∈ H₀, W < ⊤) : ∃ f : E, ∀ W ∈ H₀, f ∉ W := by
  classical
  induction H₀ using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons W₀ s hW₀ ih =>
    obtain ⟨x, hx⟩ := ih fun W hW ↦ hproper W (Finset.mem_cons_of_mem hW)
    by_cases hx₀ : x ∈ W₀
    · have hlt₀ : W₀ < ⊤ := hproper W₀ (Finset.mem_cons_self W₀ s)
      obtain ⟨y, hy₀⟩ : ∃ y : E, y ∉ W₀ := by
        by_contra hall; push Not at hall; exact hlt₀.ne (eq_top_iff.mpr fun z _ ↦ hall z)
      let scalar (c : ℕ) : 𝕜 := ((c + 1 : ℕ) : 𝕜)
      let step (c : ℕ) : E := x + scalar c • y
      have hstep_not_W₀ (c : ℕ) : step c ∉ W₀ := fun hmem ↦ by
        have hcy : scalar c • y ∈ W₀ := by
          have := W₀.sub_mem hmem hx₀; rwa [add_sub_cancel_left] at this
        have hc_ne : scalar c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c)
        have hy_mem := W₀.smul_mem (scalar c)⁻¹ hcy
        rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hy_mem; exact hy₀ hy_mem
      have hstep_uniq (W : Submodule 𝕜 E) (hW : W ∈ s) {c₁ c₂ : ℕ}
          (h₁ : step c₁ ∈ W) (h₂ : step c₂ ∈ W) : c₁ = c₂ := by
        by_contra hne
        have hdiff : (scalar c₁ - scalar c₂) • y ∈ W := by
          have hsub := W.sub_mem h₁ h₂; rwa [add_sub_add_left_eq_sub, ← sub_smul] at hsub
        have hc_ne : scalar c₁ - scalar c₂ ≠ 0 :=
          sub_ne_zero.mpr (Nat.cast_injective.ne (Nat.succ_injective.ne hne))
        have hyW := W.smul_mem (scalar c₁ - scalar c₂)⁻¹ hdiff
        rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hyW
        have hxW := W.sub_mem h₁ (W.smul_mem (scalar c₁) hyW)
        rw [add_sub_cancel_right] at hxW; exact hx W hW hxW
      let bad (W : Submodule 𝕜 E) : Finset ℕ :=
        if h : ∃ c : ℕ, step c ∈ W then {Classical.choose h} else ∅
      let N : ℕ := (s.biUnion bad).sup id + 1
      refine ⟨step N, fun W hW ↦ ?_⟩
      rcases Finset.mem_cons.mp hW with rfl | hWs
      · exact hstep_not_W₀ N
      · intro hNW; have hex : ∃ c : ℕ, step c ∈ W := ⟨N, hNW⟩
        have hN_eq : N = Classical.choose hex := hstep_uniq W hWs hNW (Classical.choose_spec hex)
        have hmem_bad : N ∈ s.biUnion bad :=
          Finset.mem_biUnion.mpr ⟨W, hWs, by rw [hN_eq]; simp [bad, hex]⟩
        have hle : N ≤ (s.biUnion bad).sup id := Finset.le_sup (f := id) hmem_bad; omega
    · exact ⟨x, fun W hW ↦ (Finset.mem_cons.mp hW).elim (fun h ↦ h ▸ hx₀) (hx W)⟩
/-- `IsProbAlmostRobust` holds iff no distinct survival ranges satisfy `range T_I ≤ range T_J`. -/
theorem isProbAlmostRobust_iff_not_range_le {F : ι → E} {m : ℕ} {ℐₘ : Finset (Finset ι)}
    {hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m} :
    IsProbAlmostRobust 𝕜 F m ℐₘ hcard ↔ ∀ I (hI : I ∈ ℐₘ) J (hJ : J ∈ ℐₘ), I ≠ J →
      ¬ (LinearMap.range (restrictedAnalysis 𝕜 F I (hcard I hI)) ≤
        LinearMap.range (restrictedAnalysis 𝕜 F J (hcard J hJ))) := by
  classical
  refine ⟨fun ⟨H₀, hproper, hident⟩ I hI J hJ hIJ hle ↦ ?_, fun hnotle ↦ ?_⟩
  · obtain ⟨f, hf⟩ := exists_forall_notMem_of_lt_top H₀ hproper
    exact hident f hf I hI J hJ hIJ (hle (LinearMap.mem_range_self _ f))
  · let pairs : Finset ({I // I ∈ ℐₘ} × {J // J ∈ ℐₘ}) :=
      (ℐₘ.attach ×ˢ ℐₘ.attach).filter fun p ↦ p.1.1 ≠ p.2.1
    let subOf (p : {I // I ∈ ℐₘ} × {J // J ∈ ℐₘ}) : Submodule 𝕜 E :=
      (LinearMap.range (restrictedAnalysis 𝕜 F p.2.1 (hcard p.2.1 p.2.2))).comap
        (restrictedAnalysis 𝕜 F p.1.1 (hcard p.1.1 p.1.2))
    refine ⟨pairs.image subOf, fun W hW ↦ ?_, fun f hf I hI J hJ hIJ hmem ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hW; rw [lt_top_iff_ne_top]; intro htop
      refine hnotle p.1.1 p.1.2 p.2.1 p.2.2 (Finset.mem_filter.mp hp).2 ?_
      rintro _ ⟨f, rfl⟩; exact Submodule.mem_comap.mp (htop ▸ Submodule.mem_top : f ∈ subOf p)
    · exact hf (subOf (⟨I, hI⟩, ⟨J, hJ⟩))
        (Finset.mem_image_of_mem subOf (by simp [pairs, hIJ])) hmem
/-- When every `restrictedAnalysis 𝕜 F I _` is injective, `IsProbAlmostRobust` is equivalent to
pairwise non-equality of ranges. -/
theorem isProbAlmostRobust_iff_pairwise_range_ne_of_injective {F : ι → E} {m : ℕ}
    {ℐₘ : Finset (Finset ι)} {hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m}
    (hinj : ∀ I (hI : I ∈ ℐₘ), Function.Injective (restrictedAnalysis 𝕜 F I (hcard I hI))) :
    IsProbAlmostRobust 𝕜 F m ℐₘ hcard ↔ ∀ I (hI : I ∈ ℐₘ) J (hJ : J ∈ ℐₘ), I ≠ J →
      LinearMap.range (restrictedAnalysis 𝕜 F I (hcard I hI)) ≠
        LinearMap.range (restrictedAnalysis 𝕜 F J (hcard J hJ)) := by
  rw [isProbAlmostRobust_iff_not_range_le]
  refine forall₅_congr fun I hI J hJ _ ↦ ⟨fun hnotle heq ↦ hnotle heq.le, fun hne hle ↦ hne ?_⟩
  let eI := LinearEquiv.ofInjective (restrictedAnalysis 𝕜 F I (hcard I hI)) (hinj I hI)
  let eJ := LinearEquiv.ofInjective (restrictedAnalysis 𝕜 F J (hcard J hJ)) (hinj J hJ)
  exact Submodule.eq_of_le_of_finrank_eq hle (eI.symm.trans eJ).finrank_eq
end OrderedFintype
end ProbAlmostRobust

/-! ### Counterexamples to Pairwise Range Non-Equality and Non-Full-Spark Rescaling -/

section Counterexamples
/-- Four-vector frame `[e₀, 2 • e₀, 3 • e₀, e₁]` in `EuclideanSpace ℝ (Fin 2)` with pairwise
distinct `3`-element survival ranges satisfying `range T_{0,1,2} < range T_{0,1,3}`. -/
def counterexampleFourTwoFrame : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1 | 1 => EuclideanSpace.single 0 2
  | 2 => EuclideanSpace.single 0 3 | 3 => EuclideanSpace.single 1 1
/-- Definitional equation for `Papers.arxiv_2606_14002.counterexampleFourTwoFrame`. -/
theorem counterexampleFourTwoFrame_def (i : Fin 4) :
    counterexampleFourTwoFrame i = match i with
      | 0 => EuclideanSpace.single 0 1 | 1 => EuclideanSpace.single 0 2
      | 2 => EuclideanSpace.single 0 3 | 3 => EuclideanSpace.single 1 1 := by fin_cases i <;> rfl
/-- Every subset in `Finset.univ.powersetCard 3` on `Fin 4` has size `Fintype.card (Fin 4) - 1`. -/
theorem card_mem_powersetCard_three_fin_four :
    ∀ I ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 4))),
      I.card = Fintype.card (Fin 4) - 1 := fun _ hI ↦ (Finset.mem_powersetCard.mp hI).2
private lemma inner_counterexampleFourTwoFrame (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪counterexampleFourTwoFrame i, x⟫_ℝ = match i with
      | 0 => x 0 | 1 => 2 * x 0 | 2 => 3 * x 0 | 3 => x 1 := by
  fin_cases i <;> simp [counterexampleFourTwoFrame, PiLp.inner_apply, PiLp.single_apply, mul_comm]
/-- `counterexampleFourTwoFrame` is a frame for `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_counterexampleFourTwoFrame : IsFrame ℝ counterexampleFourTwoFrame := by
  refine ⟨1, 14, zero_lt_one, by norm_num, fun x ↦ ?_⟩
  have hsum : ∑ i : Fin 4, ‖⟪counterexampleFourTwoFrame i, x⟫_ℝ‖ ^ 2 =
      14 * (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [Fin.sum_univ_four]; simp only [inner_counterexampleFourTwoFrame, Real.norm_eq_abs, sq_abs]
    ring
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [hsum, hnorm]; exact ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [sq_nonneg (x 1)]⟩
private lemma fin_three_cases {r : ℕ} (hr : r = 3) (j : Fin r) :
    j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ := by
  rcases j with ⟨val, hlt⟩; have : val = 0 ∨ val = 1 ∨ val = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp
private lemma orderEmbOfFin_vals_of_card_eq {S : Finset (Fin 4)} {r : ℕ} (hS : S.card = r)
    (hr : r = 3) {a b c : Fin 4} (hab : a < b) (hbc : b < c) (hSeq : S = {a, b, c}) :
    S.orderEmbOfFin hS ⟨0, by omega⟩ = a ∧ S.orderEmbOfFin hS ⟨1, by omega⟩ = b ∧
      S.orderEmbOfFin hS ⟨2, by omega⟩ = c := by
  have hlt01 : (S.orderEmbOfFin hS ⟨0, by omega⟩).val < (S.orderEmbOfFin hS ⟨1, by omega⟩).val :=
    Fin.lt_def.mp ((S.orderEmbOfFin hS).strictMono (by simp [Fin.lt_def]))
  have hlt12 : (S.orderEmbOfFin hS ⟨1, by omega⟩).val < (S.orderEmbOfFin hS ⟨2, by omega⟩).val :=
    Fin.lt_def.mp ((S.orderEmbOfFin hS).strictMono (by simp [Fin.lt_def]))
  have hm0 : S.orderEmbOfFin hS ⟨0, by omega⟩ ∈ ({a, b, c} : Finset (Fin 4)) :=
    hSeq ▸ S.orderEmbOfFin_mem hS _
  have hm1 : S.orderEmbOfFin hS ⟨1, by omega⟩ ∈ ({a, b, c} : Finset (Fin 4)) :=
    hSeq ▸ S.orderEmbOfFin_mem hS _
  have hm2 : S.orderEmbOfFin hS ⟨2, by omega⟩ ∈ ({a, b, c} : Finset (Fin 4)) :=
    hSeq ▸ S.orderEmbOfFin_mem hS _
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm0 hm1 hm2 ⊢
  have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbc; refine ⟨?_, ?_, ?_⟩ <;> omega
private lemma coords_counterexampleFourTwoFrame (f : EuclideanSpace ℝ (Fin 2)) :
    let h := card_mem_powersetCard_three_fin_four
    let hr : Fintype.card (Fin 4) - 1 = 3 := by simp
    let j₀ : Fin (Fintype.card (Fin 4) - 1) := ⟨0, by omega⟩
    let j₁ : Fin (Fintype.card (Fin 4) - 1) := ⟨1, by omega⟩
    let j₂ : Fin (Fintype.card (Fin 4) - 1) := ⟨2, by omega⟩
    let r012 := restrictedAnalysis ℝ counterexampleFourTwoFrame {0, 1, 2} (h _ (by decide)) f
    let r013 := restrictedAnalysis ℝ counterexampleFourTwoFrame {0, 1, 3} (h _ (by decide)) f
    let r023 := restrictedAnalysis ℝ counterexampleFourTwoFrame {0, 2, 3} (h _ (by decide)) f
    let r123 := restrictedAnalysis ℝ counterexampleFourTwoFrame {1, 2, 3} (h _ (by decide)) f
    (r012 j₀ = f 0 ∧ r012 j₁ = 2 * f 0 ∧ r012 j₂ = 3 * f 0) ∧
    (r013 j₀ = f 0 ∧ r013 j₁ = 2 * f 0 ∧ r013 j₂ = f 1) ∧
    (r023 j₀ = f 0 ∧ r023 j₁ = 3 * f 0 ∧ r023 j₂ = f 1) ∧
    (r123 j₀ = 2 * f 0 ∧ r123 j₁ = 3 * f 0 ∧ r123 j₂ = f 1) := by
  have hr : Fintype.card (Fin 4) - 1 = 3 := by simp
  have hv012 := orderEmbOfFin_vals_of_card_eq
    (card_mem_powersetCard_three_fin_four {0, 1, 2} (by decide)) hr (by decide) (by decide) rfl
  have hv013 := orderEmbOfFin_vals_of_card_eq
    (card_mem_powersetCard_three_fin_four {0, 1, 3} (by decide)) hr (by decide) (by decide) rfl
  have hv023 := orderEmbOfFin_vals_of_card_eq
    (card_mem_powersetCard_three_fin_four {0, 2, 3} (by decide)) hr (by decide) (by decide) rfl
  have hv123 := orderEmbOfFin_vals_of_card_eq
    (card_mem_powersetCard_three_fin_four {1, 2, 3} (by decide)) hr (by decide) (by decide) rfl
  dsimp only; simp [restrictedAnalysis_apply, hv012.1, hv012.2.1, hv012.2.2, hv013.1, hv013.2.1,
    hv013.2.2, hv023.1, hv023.2.1, hv023.2.2, hv123.1, hv123.2.1, hv123.2.2,
    inner_counterexampleFourTwoFrame]
/-- All distinct `3`-element survival sets in `Fin 4` yield distinct restricted analysis ranges for
`counterexampleFourTwoFrame`. -/
theorem pairwise_range_ne_counterexampleFourTwoFrame :
    ∀ I (hI : I ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 4))))
      J (hJ : J ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 4)))), I ≠ J →
        LinearMap.range (restrictedAnalysis ℝ counterexampleFourTwoFrame I
          (card_mem_powersetCard_three_fin_four I hI)) ≠
        LinearMap.range (restrictedAnalysis ℝ counterexampleFourTwoFrame J
          (card_mem_powersetCard_three_fin_four J hJ)) := by
  have hmem_cases (S : Finset (Fin 4)) (hS : S ∈ Finset.univ.powersetCard 3) :
      S = {0, 1, 2} ∨ S = {0, 1, 3} ∨ S = {0, 2, 3} ∨ S = {1, 2, 3} := by revert S hS; decide
  have hr : Fintype.card (Fin 4) - 1 = 3 := by simp
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he1 : e₁ 0 = 0 ∧ e₁ 1 = 1 := ⟨by simp [e₁], by simp [e₁]⟩
  have he0 : e₀ 0 = 1 := by simp [e₀]
  have hc_e1 := coords_counterexampleFourTwoFrame e₁
  have hc_e0 := coords_counterexampleFourTwoFrame e₀
  let R (S : Finset (Fin 4)) (hS : S ∈ Finset.univ.powersetCard 3) :=
    restrictedAnalysis ℝ counterexampleFourTwoFrame S (card_mem_powersetCard_three_fin_four S hS)
  have h013_012 : R {0, 1, 3} (by decide) e₁ ∉ LinearMap.range (R {0, 1, 2} (by decide)) := by
    rintro ⟨f, hf⟩; have hcf := coords_counterexampleFourTwoFrame f
    linarith [congrArg (· ⟨0, by omega⟩) hf, congrArg (· ⟨2, by omega⟩) hf,
      hcf.1.1, hcf.1.2.2, hc_e1.2.1.1, hc_e1.2.1.2.2, he1.1, he1.2]
  have h023_012 : R {0, 2, 3} (by decide) e₁ ∉ LinearMap.range (R {0, 1, 2} (by decide)) := by
    rintro ⟨f, hf⟩; have hcf := coords_counterexampleFourTwoFrame f
    linarith [congrArg (· ⟨0, by omega⟩) hf, congrArg (· ⟨2, by omega⟩) hf,
      hcf.1.1, hcf.1.2.2, hc_e1.2.2.1.1, hc_e1.2.2.1.2.2, he1.1, he1.2]
  have h123_012 : R {1, 2, 3} (by decide) e₁ ∉ LinearMap.range (R {0, 1, 2} (by decide)) := by
    rintro ⟨f, hf⟩; have hcf := coords_counterexampleFourTwoFrame f
    linarith [congrArg (· ⟨0, by omega⟩) hf, congrArg (· ⟨2, by omega⟩) hf,
      hcf.1.1, hcf.1.2.2, hc_e1.2.2.2.1, hc_e1.2.2.2.2.2, he1.1, he1.2]
  have h013_023 : R {0, 1, 3} (by decide) e₀ ∉ LinearMap.range (R {0, 2, 3} (by decide)) := by
    rintro ⟨f, hf⟩; have hcf := coords_counterexampleFourTwoFrame f
    linarith [congrArg (· ⟨0, by omega⟩) hf, congrArg (· ⟨1, by omega⟩) hf,
      hcf.2.2.1.1, hcf.2.2.1.2.1, hc_e0.2.1.1, hc_e0.2.1.2.1, he0]
  have h013_123 : R {0, 1, 3} (by decide) e₀ ∉ LinearMap.range (R {1, 2, 3} (by decide)) := by
    rintro ⟨f, hf⟩; have hcf := coords_counterexampleFourTwoFrame f
    linarith [congrArg (· ⟨0, by omega⟩) hf, congrArg (· ⟨1, by omega⟩) hf,
      hcf.2.2.2.1, hcf.2.2.2.2.1, hc_e0.2.1.1, hc_e0.2.1.2.1, he0]
  have h023_123 : R {0, 2, 3} (by decide) e₀ ∉ LinearMap.range (R {1, 2, 3} (by decide)) := by
    rintro ⟨f, hf⟩; have hcf := coords_counterexampleFourTwoFrame f
    linarith [congrArg (· ⟨0, by omega⟩) hf, congrArg (· ⟨1, by omega⟩) hf,
      hcf.2.2.2.1, hcf.2.2.2.2.1, hc_e0.2.2.1.1, hc_e0.2.2.1.2.1, he0]
  intro I hI J hJ hIJ heq
  rcases hmem_cases I hI with rfl | rfl | rfl | rfl <;>
    rcases hmem_cases J hJ with rfl | rfl | rfl | rfl <;>
    first | exact hIJ rfl
          | exact h013_012 (heq ▸ LinearMap.mem_range_self _ e₁)
          | exact h023_012 (heq ▸ LinearMap.mem_range_self _ e₁)
          | exact h123_012 (heq ▸ LinearMap.mem_range_self _ e₁)
          | exact h013_023 (heq ▸ LinearMap.mem_range_self _ e₀)
          | exact h013_123 (heq ▸ LinearMap.mem_range_self _ e₀)
          | exact h023_123 (heq ▸ LinearMap.mem_range_self _ e₀)
/-- Under any nonzero scaling `s`, `{0, 1, 2}` has range contained in that of `{0, 1, 3}`. -/
theorem range_le_smul_counterexampleFourTwoFrame {s : Fin 4 → ℝ} (hs : ∀ i, s i ≠ 0) :
    LinearMap.range (restrictedAnalysis ℝ (fun i ↦ s i • counterexampleFourTwoFrame i) {0, 1, 2}
      (card_mem_powersetCard_three_fin_four {0, 1, 2} (by decide))) ≤
    LinearMap.range (restrictedAnalysis ℝ (fun i ↦ s i • counterexampleFourTwoFrame i) {0, 1, 3}
      (card_mem_powersetCard_three_fin_four {0, 1, 3} (by decide))) := by
  have hr : Fintype.card (Fin 4) - 1 = 3 := by simp
  have hv012 := orderEmbOfFin_vals_of_card_eq
    (card_mem_powersetCard_three_fin_four {0, 1, 2} (by decide)) hr (by decide) (by decide) rfl
  have hv013 := orderEmbOfFin_vals_of_card_eq
    (card_mem_powersetCard_three_fin_four {0, 1, 3} (by decide)) hr (by decide) (by decide) rfl
  rintro _ ⟨f, rfl⟩
  let g : EuclideanSpace ℝ (Fin 2) :=
    f 0 • EuclideanSpace.single 0 1 + ((s 2 * (3 * f 0)) / s 3) • EuclideanSpace.single 1 1
  have hg : g 0 = f 0 ∧ g 1 = (s 2 * (3 * f 0)) / s 3 := ⟨by simp [g], by simp [g]⟩
  refine ⟨g, PiLp.ext fun j ↦ ?_⟩
  simp only [restrictedAnalysis_apply, inner_smul_left, conj_trivial]
  rcases fin_three_cases hr j with rfl | rfl | rfl
  · rw [hv013.1, hv012.1]; simp [inner_counterexampleFourTwoFrame, hg.1]
  · rw [hv013.2.1, hv012.2.1]; simp [inner_counterexampleFourTwoFrame, hg.1]
  · rw [hv013.2.2, hv012.2.2]; simp only [inner_counterexampleFourTwoFrame, hg.2]; field_simp [hs 3]
/-- For `counterexampleFourTwoFrame`, `range T_{0,1,2}` is strictly contained in `range T_{0,1,3}`.
-/
theorem range_lt_counterexampleFourTwoFrame :
    LinearMap.range (restrictedAnalysis ℝ counterexampleFourTwoFrame {0, 1, 2}
      (card_mem_powersetCard_three_fin_four {0, 1, 2} (by decide))) <
    LinearMap.range (restrictedAnalysis ℝ counterexampleFourTwoFrame {0, 1, 3}
      (card_mem_powersetCard_three_fin_four {0, 1, 3} (by decide))) :=
  lt_of_le_of_ne
    (by simpa [one_smul] using range_le_smul_counterexampleFourTwoFrame (s := fun _ ↦ 1) (by simp))
    (pairwise_range_ne_counterexampleFourTwoFrame {0, 1, 2} (by decide) {0, 1, 3} (by decide)
      (by decide))
/-- `counterexampleFourTwoFrame` is not probabilistically almost robust for `1` erasure. -/
theorem not_isProbAlmostRobust_counterexampleFourTwoFrame :
    ¬ IsProbAlmostRobust ℝ counterexampleFourTwoFrame 1 (Finset.univ.powersetCard 3)
      card_mem_powersetCard_three_fin_four := by
  rw [isProbAlmostRobust_iff_not_range_le]; push Not
  exact ⟨{0, 1, 2}, by decide, {0, 1, 3}, by decide, by decide,
    range_lt_counterexampleFourTwoFrame.le⟩
/-- No nonzero scaling of `counterexampleFourTwoFrame` is probabilistically almost robust. -/
theorem not_isProbAlmostRobust_smul_counterexampleFourTwoFrame {s : Fin 4 → ℝ}
    (hs : ∀ i, s i ≠ 0) :
    ¬ IsProbAlmostRobust ℝ (fun i ↦ s i • counterexampleFourTwoFrame i) 1
      (Finset.univ.powersetCard 3) card_mem_powersetCard_three_fin_four := by
  rw [isProbAlmostRobust_iff_not_range_le]; push Not
  exact ⟨{0, 1, 2}, by decide, {0, 1, 3}, by decide, by decide,
    range_le_smul_counterexampleFourTwoFrame hs⟩
/-- Four-vector frame `[e₀, e₀, e₁, e₁]` in `ℝ²` where every `3`-element subfamily spans `ℝ²`
(`k = 2, m = 1 < 2`), yet no nonzero rescaling is probabilistically almost robust. -/
def counterexampleFourThreeSpanningFrame : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1 | 1 => EuclideanSpace.single 0 1
  | 2 => EuclideanSpace.single 1 1 | 3 => EuclideanSpace.single 1 1
/-- Definitional equation for `Papers.arxiv_2606_14002.counterexampleFourThreeSpanningFrame`. -/
theorem counterexampleFourThreeSpanningFrame_def (i : Fin 4) :
    counterexampleFourThreeSpanningFrame i = match i with
      | 0 => EuclideanSpace.single 0 1 | 1 => EuclideanSpace.single 0 1
      | 2 => EuclideanSpace.single 1 1 | 3 => EuclideanSpace.single 1 1 := by fin_cases i <;> rfl
private lemma inner_counterexampleFourThreeSpanningFrame (i : Fin 4)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪counterexampleFourThreeSpanningFrame i, x⟫_ℝ = match i with
      | 0 => x 0 | 1 => x 0 | 2 => x 1 | 3 => x 1 := by
  fin_cases i <;> simp [counterexampleFourThreeSpanningFrame, PiLp.inner_apply, PiLp.single_apply]
/-- `counterexampleFourThreeSpanningFrame` is a frame for `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_counterexampleFourThreeSpanningFrame :
    IsFrame ℝ counterexampleFourThreeSpanningFrame := by
  refine IsTight.isFrame (A := 2) ⟨by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [inner_counterexampleFourThreeSpanningFrame, Real.norm_eq_abs, sq_abs]; ring
/-- Every `3`-element subfamily of `counterexampleFourThreeSpanningFrame` spans `ℝ²`. -/
theorem span_image_eq_top_counterexampleFourThreeSpanningFrame :
    ∀ I ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 4))),
      Submodule.span ℝ (counterexampleFourThreeSpanningFrame '' (I : Set (Fin 4))) = ⊤ := by
  have hmem_cases (I : Finset (Fin 4)) (hI : I ∈ Finset.univ.powersetCard 3) :
      (0 ∈ I ∨ 1 ∈ I) ∧ (2 ∈ I ∨ 3 ∈ I) := by revert I hI; decide
  intro I hI; obtain ⟨h01, h23⟩ := hmem_cases I hI
  have he0 : EuclideanSpace.single 0 (1 : ℝ) ∈
      Submodule.span ℝ (counterexampleFourThreeSpanningFrame '' (I : Set (Fin 4))) :=
    h01.elim (fun h ↦ Submodule.subset_span ⟨0, h, rfl⟩)
      (fun h ↦ Submodule.subset_span ⟨1, h, rfl⟩)
  have he1 : EuclideanSpace.single 1 (1 : ℝ) ∈
      Submodule.span ℝ (counterexampleFourThreeSpanningFrame '' (I : Set (Fin 4))) :=
    h23.elim (fun h ↦ Submodule.subset_span ⟨2, h, rfl⟩)
      (fun h ↦ Submodule.subset_span ⟨3, h, rfl⟩)
  rw [eq_top_iff]; intro x _
  have hx : x = x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  rw [hx]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
/-- No nonzero scaling of `counterexampleFourThreeSpanningFrame` is probabilistically almost robust
for `1` erasure, because `{0, 2, 3}` and `{1, 2, 3}` yield identical restricted analysis ranges. -/
theorem not_isProbAlmostRobust_smul_counterexampleFourThreeSpanningFrame {s : Fin 4 → ℝ}
    (hs : ∀ i, s i ≠ 0) :
    ¬ IsProbAlmostRobust ℝ (fun i ↦ s i • counterexampleFourThreeSpanningFrame i) 1
      (Finset.univ.powersetCard 3) card_mem_powersetCard_three_fin_four := by
  rw [isProbAlmostRobust_iff_not_range_le]; push Not
  refine ⟨{0, 2, 3}, by decide, {1, 2, 3}, by decide, by decide, ?_⟩
  have hr : Fintype.card (Fin 4) - 1 = 3 := by simp
  have hv023 := orderEmbOfFin_vals_of_card_eq
    (card_mem_powersetCard_three_fin_four {0, 2, 3} (by decide)) hr (by decide) (by decide) rfl
  have hv123 := orderEmbOfFin_vals_of_card_eq
    (card_mem_powersetCard_three_fin_four {1, 2, 3} (by decide)) hr (by decide) (by decide) rfl
  rintro _ ⟨f, rfl⟩
  let g : EuclideanSpace ℝ (Fin 2) :=
    ((s 0 * f 0) / s 1) • EuclideanSpace.single 0 1 + f 1 • EuclideanSpace.single 1 1
  have hg : g 0 = (s 0 * f 0) / s 1 ∧ g 1 = f 1 := ⟨by simp [g], by simp [g]⟩
  refine ⟨g, PiLp.ext fun j ↦ ?_⟩
  simp only [restrictedAnalysis_apply, inner_smul_left, conj_trivial]
  rcases fin_three_cases hr j with rfl | rfl | rfl
  · rw [hv123.1, hv023.1]; simp only [inner_counterexampleFourThreeSpanningFrame, hg.1]
    field_simp [hs 1]
  · rw [hv123.2.1, hv023.2.1]; simp [inner_counterexampleFourThreeSpanningFrame, hg.2]
  · rw [hv123.2.2, hv023.2.2]; simp [inner_counterexampleFourThreeSpanningFrame, hg.2]
end Counterexamples

/-! ### Full-Spark Frame Families and Generic Nonzero Rescaling -/
section MvPolynomialConjHelpers
variable {𝕜 ι : Type*} [RCLike 𝕜]
private lemma eval_starRingEnd_eq (P : MvPolynomial ι 𝕜) (s : ι → 𝕜) :
    MvPolynomial.eval (fun i ↦ starRingEnd 𝕜 (s i)) P =
      starRingEnd 𝕜 (MvPolynomial.eval s (MvPolynomial.map (starRingEnd 𝕜) P)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => simp [hp]
private lemma map_starRingEnd_ne_zero {P : MvPolynomial ι 𝕜} (hP : P ≠ 0) :
    MvPolynomial.map (starRingEnd 𝕜) P ≠ 0 := fun h0 ↦ hP <| by
  have hinv := congrArg (MvPolynomial.map (starRingEnd 𝕜)) h0
  rw [MvPolynomial.map_map, map_zero] at hinv
  have hid : (starRingEnd 𝕜).comp (starRingEnd 𝕜) = RingHom.id 𝕜 :=
    RingHom.ext fun z ↦ RCLike.conj_conj z
  rwa [hid, MvPolynomial.map_id] at hinv
end MvPolynomialConjHelpers
section FullSparkScaling
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
/-- Nonzero pointwise scalar multiplication preserves `FiniteFrame.IsFrame`. -/
theorem isFrame_smul_of_ne_zero {F : ι → E} (hF : IsFrame 𝕜 F) {s : ι → 𝕜}
    (hs : ∀ i, s i ≠ 0) : IsFrame 𝕜 (fun i ↦ s i • F i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim (fun i ↦ s i • F i) F]; exact hF
  · obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨A, B, hA, hAB, hbound⟩ := hF
    let fSq (i : ι) : ℝ := ‖s i‖ ^ 2
    let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty fSq
    let cMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fSq
    have hcMin_pos : 0 < cMin :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hs i))
    have hcMin_le_cMax : cMin ≤ cMax :=
      (Finset.inf'_le fSq (Finset.mem_univ i₀)).trans (Finset.le_sup' fSq (Finset.mem_univ i₀))
    have hterm (x : E) (i : ι) : ‖⟪s i • F i, x⟫_𝕜‖ ^ 2 = fSq i * ‖⟪F i, x⟫_𝕜‖ ^ 2 := by
      rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]
    have hlo (x : E) : cMin * A * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪s i • F i, x⟫_𝕜‖ ^ 2 :=
      calc cMin * A * ‖x‖ ^ 2 ≤ cMin * ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbound x).1 hcMin_pos.le
        _ = ∑ i, cMin * ‖⟪F i, x⟫_𝕜‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i, ‖⟪s i • F i, x⟫_𝕜‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [hterm]; exact mul_le_mul_of_nonneg_right
              (Finset.inf'_le fSq (Finset.mem_univ i)) (sq_nonneg _)
    have hhi (x : E) : ∑ i, ‖⟪s i • F i, x⟫_𝕜‖ ^ 2 ≤ cMax * B * ‖x‖ ^ 2 :=
      calc ∑ i, ‖⟪s i • F i, x⟫_𝕜‖ ^ 2
          ≤ ∑ i, cMax * ‖⟪F i, x⟫_𝕜‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [hterm]
            exact mul_le_mul_of_nonneg_right (Finset.le_sup' fSq (Finset.mem_univ i)) (sq_nonneg _)
        _ = cMax * ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ cMax * B * ‖x‖ ^ 2 := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hbound x).2 (hcMin_pos.le.trans hcMin_le_cMax)
    exact ⟨cMin * A, cMax * B, mul_pos hcMin_pos hA,
      mul_le_mul hcMin_le_cMax hAB hA.le (hcMin_pos.le.trans hcMin_le_cMax), fun x ↦ ⟨hlo x, hhi x⟩⟩
variable (𝕜) in
/-- A family `F : ι → E` is full spark if `card ι > finrank 𝕜 E` and every `finrank 𝕜 E`-subset is
linearly independent. -/
def IsFullSparkFamily (F : ι → E) : Prop :=
  Fintype.card ι > finrank 𝕜 E ∧
    ∀ s : Finset ι, s.card = finrank 𝕜 E → LinearIndependent 𝕜 (fun i : s ↦ F i.1)
variable (𝕜) in
/-- Definitional equation for `Papers.arxiv_2606_14002.IsFullSparkFamily`. -/
theorem isFullSparkFamily_def (F : ι → E) :
    IsFullSparkFamily 𝕜 F = (Fintype.card ι > finrank 𝕜 E ∧
      ∀ s : Finset ι, s.card = finrank 𝕜 E → LinearIndependent 𝕜 (fun i : s ↦ F i.1)) := rfl
@[simp, grind =]
theorem isFullSparkFamily_iff {F : ι → E} :
    IsFullSparkFamily 𝕜 F ↔ Fintype.card ι > finrank 𝕜 E ∧
      ∀ s : Finset ι, s.card = finrank 𝕜 E → LinearIndependent 𝕜 (fun i : s ↦ F i.1) := Iff.rfl
/-- `IsFullSparkFamily 𝕜 F` iff `finrank 𝕜 E < card ι` and all subsets of size `≤ finrank 𝕜 E` are
linearly independent. -/
theorem isFullSparkFamily_iff_forall_card_le {F : ι → E} :
    IsFullSparkFamily 𝕜 F ↔ finrank 𝕜 E < Fintype.card ι ∧
      ∀ s : Finset ι, s.card ≤ finrank 𝕜 E → LinearIndependent 𝕜 (fun i : s ↦ F i.1) := by
  classical
  rw [isFullSparkFamily_iff]
  refine and_congr_right fun hcard ↦ ⟨fun h s hs ↦ ?_, fun h s hs ↦ h s hs.le⟩
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa using hcard.le)
  exact (h t ht).comp (Set.inclusion hst) (Set.inclusion_injective hst)
/-- Equivalence between `IsFullSparkFamily 𝕜 F` and `Matrix.IsFullSpark` of the coordinate matrix in
any orthonormal basis `b`. -/
theorem isFullSparkFamily_iff_isFullSpark {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ 𝕜 E) {F : ι → E} :
    IsFullSparkFamily 𝕜 F ↔ Matrix.IsFullSpark (Matrix.of fun p i ↦ b.repr (F i) p) := by
  set Φ : Matrix κ ι 𝕜 := Matrix.of fun p i ↦ b.repr (F i) p
  have hdim : finrank 𝕜 E = Fintype.card κ := finrank_eq_card_basis b.toBasis
  have hcol (s : Finset ι) :
      ¬ Matrix.IsLinearlyDependentSubfamily Φ s ↔ LinearIndependent 𝕜 (fun i : s ↦ F i.1) := by
    rw [Matrix.isLinearlyDependentSubfamily_iff, not_not]
    have hfeq : (fun i : s ↦ Matrix.frameCol Φ i.1) =
        b.repr.toLinearEquiv.toLinearMap ∘ fun i : s ↦ F i.1 := funext fun _ ↦ PiLp.ext fun _ ↦ rfl
    rw [hfeq, b.repr.toLinearEquiv.toLinearMap.linearIndependent_iff b.repr.toLinearEquiv.ker]
  by_cases hlt : Fintype.card κ < Fintype.card ι
  · rw [isFullSparkFamily_iff_forall_card_le, Matrix.isFullSpark_iff_forall_card_le hlt, hdim]
    simp only [hlt, true_and, hcol]
  · refine iff_of_false (fun h ↦ hlt (hdim ▸ h.1)) (fun h ↦ hlt h.card_lt)
private lemma exists_inner_basis_ne_zero {F : ι → E} (hn : 0 < finrank 𝕜 E)
    (hspark : IsFullSparkFamily 𝕜 F) (b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) (i₀ : ι) :
    ∃ q₀ : Fin (finrank 𝕜 E), ⟪F i₀, b q₀⟫_𝕜 ≠ 0 := by
  have hli := (isFullSparkFamily_iff_forall_card_le.mp hspark).2 {i₀}
    (by rw [Finset.card_singleton]; exact hn)
  have hFi₀ : F i₀ ≠ 0 := hli.ne_zero ⟨i₀, Finset.mem_singleton_self i₀⟩
  by_contra hall; push Not at hall; refine hFi₀ ?_
  rw [← b.sum_repr' (F i₀)]; refine Finset.sum_eq_zero fun q _ ↦ ?_
  have hbq : ⟪b q, F i₀⟫_𝕜 = 0 := inner_eq_zero_symm.mp (hall q); simp [hbq]
section GenericScaling
variable [FiniteDimensional 𝕜 E]
private lemma det_inner_basis_ne_zero {F : ι → E} (hspark : IsFullSparkFamily 𝕜 F)
    (b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) (γ : Fin (finrank 𝕜 E) ↪ ι) :
    (Matrix.of fun u q : Fin (finrank 𝕜 E) ↦ ⟪F (γ u), b q⟫_𝕜).det ≠ 0 := by
  classical
  intro hdet; obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : E := b.repr.symm (WithLp.toLp 2 v)
  have hx_sum : x = ∑ q : Fin (finrank 𝕜 E), v q • b q := by
    simpa [x] using (b.sum_repr_symm (WithLp.toLp 2 v)).symm
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv_ne <| funext fun q ↦ by
    simpa [x] using congrArg (fun y ↦ b.repr y q) hx0
  have horth (u : Fin (finrank 𝕜 E)) : ⟪F (γ u), x⟫_𝕜 = 0 := by
    have hu := congrFun hv_mul u
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hu
    simpa [hx_sum, inner_sum, inner_smul_right, mul_comm] using hu
  let S : Finset ι := Finset.univ.map γ
  have hScard : S.card = finrank 𝕜 E := by simp [S]
  have hli : LinearIndependent 𝕜 (fun s : S ↦ F s.1) := hspark.2 S hScard
  let W : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun s : S ↦ F s.1)
  have hW_top : W = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hli, Fintype.card_coe, hScard]
  have hxx : ⟪x, x⟫_𝕜 = 0 := Submodule.span_induction (p := fun w _ ↦ ⟪w, x⟫_𝕜 = 0)
    (by rintro _ ⟨⟨i, hi⟩, rfl⟩; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hi; exact horth u)
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) (hW_top ▸ Submodule.mem_top)
  exact hx_ne (inner_self_eq_zero.mp hxx)

variable [LinearOrder ι]
private lemma exists_mvPolynomial_range_not_le {F : ι → E} {m k : ℕ}
    {ℐₘ : Finset (Finset ι)} {hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m}
    (hn : 0 < finrank 𝕜 E) (hspark : IsFullSparkFamily 𝕜 F)
    (hk : finrank 𝕜 E + k = Fintype.card ι) (hm : m < k)
    {I J : Finset ι} (hI : I ∈ ℐₘ) (hJ : J ∈ ℐₘ) (hIJ : I ≠ J) :
    ∃ Q : MvPolynomial ι 𝕜, Q ≠ 0 ∧ ∀ s : ι → 𝕜,
      LinearMap.range (restrictedAnalysis 𝕜 (fun i ↦ s i • F i) I (hcard I hI)) ≤
        LinearMap.range (restrictedAnalysis 𝕜 (fun i ↦ s i • F i) J (hcard J hJ)) →
      MvPolynomial.eval s Q = 0 := by
  classical
  set n := finrank 𝕜 E; set r := Fintype.card ι - m; have hnr : n + 1 ≤ r := by omega
  let b : OrthonormalBasis (Fin n) 𝕜 E := stdOrthonormalBasis 𝕜 E
  let α : Fin r ↪o ι := I.orderEmbOfFin (hcard I hI)
  let β : Fin r ↪o ι := J.orderEmbOfFin (hcard J hJ)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin r, α p₀ ≠ β p₀ := by
    by_contra hall; push Not at hall; refine hIJ (Finset.ext fun i ↦ ?_)
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← Finset.range_orderEmbOfFin I (hcard I hI),
      ← Finset.range_orderEmbOfFin J (hcard J hJ), show (α : Fin r → ι) = β from funext hall]
  have herase_card : n ≤ (Finset.univ.erase p₀ : Finset (Fin r)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq herase_card
  let eT : Fin n ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hTcard])
  let δ (u : Fin n) : Fin r := (eT u).1
  have hδ_inj : Function.Injective δ := fun _ _ h ↦ eT.injective (Subtype.ext h)
  have hδ_ne (u : Fin n) : δ u ≠ p₀ := (Finset.mem_erase.mp (hTsub (eT u).2)).1
  obtain ⟨q₀, hq₀⟩ := exists_inner_basis_ne_zero hn hspark b (α p₀)
  let rowIdx : Fin (n + 1) → Fin r := Fin.cases p₀ δ
  let PM : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial ι 𝕜) :=
    Matrix.of fun w ↦ Fin.cases
      (MvPolynomial.C ⟪F (α (rowIdx w)), b q₀⟫_𝕜 * MvPolynomial.X (α (rowIdx w)))
      (fun q ↦ MvPolynomial.C ⟪F (β (rowIdx w)), b q⟫_𝕜 * MvPolynomial.X (β (rowIdx w)))
  let P : MvPolynomial ι 𝕜 := PM.det
  have hP_ne : P ≠ 0 := fun hP0 ↦ by
    let x : ι → 𝕜 := fun i ↦ if i = β p₀ then 0 else 1
    have heval0 : MvPolynomial.eval x P = 0 := by rw [hP0, map_zero]
    let M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := (MvPolynomial.eval x).mapMatrix PM
    have hdet_eq : MvPolynomial.eval x P = M₀.det := RingHom.map_det (MvPolynomial.eval x) PM
    rw [hdet_eq, Matrix.det_succ_row_zero, Fin.sum_univ_succ] at heval0
    have hrow0_succ (q : Fin n) : M₀ 0 q.succ = 0 := by simp [M₀, PM, rowIdx, x]
    have hsum0 : ∑ q : Fin n, (-1) ^ (q.succ : ℕ) * M₀ 0 q.succ *
        (M₀.submatrix Fin.succ q.succ.succAbove).det = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by rw [hrow0_succ q, mul_zero, zero_mul]
    rw [hsum0, add_zero] at heval0
    have hM00 : M₀ 0 0 = ⟪F (α p₀), b q₀⟫_𝕜 := by simp [M₀, PM, rowIdx, x, hp₀]
    have hsub : M₀.submatrix Fin.succ (Fin.succAbove 0) =
        Matrix.of fun u q : Fin n ↦ ⟪F (β (δ u)), b q⟫_𝕜 := by
      ext u q; have hβne : β (δ u) ≠ β p₀ := β.injective.ne (hδ_ne u)
      simp [M₀, PM, rowIdx, x, hβne]
    rw [Fin.val_zero, pow_zero, one_mul, hM00, hsub] at heval0
    exact mul_ne_zero hq₀ (det_inner_basis_ne_zero hspark b ⟨_, β.injective.comp hδ_inj⟩) heval0
  refine ⟨MvPolynomial.map (starRingEnd 𝕜) P, map_starRingEnd_ne_zero hP_ne, fun s hle ↦ ?_⟩
  obtain ⟨g, hg⟩ := hle (LinearMap.mem_range_self _ (b q₀))
  let t : ι → 𝕜 := fun i ↦ starRingEnd 𝕜 (s i)
  let Ms : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := PM.map (MvPolynomial.eval t)
  let c : Fin n → 𝕜 := fun q ↦ ⟪b q, g⟫_𝕜
  let v : Fin (n + 1) → 𝕜 := Fin.cases (-1) c
  have hv_ne : v ≠ 0 := fun hv0 ↦ by have := congrFun hv0 0; simp [v] at this
  have hmul : Ms.mulVec v = 0 := funext fun w ↦ by
    have hw := congrArg (fun y : EuclideanSpace 𝕜 (Fin r) ↦ y (rowIdx w)) hg
    simp only [restrictedAnalysis_apply, inner_smul_left] at hw
    rw [(b.sum_repr' g).symm, inner_sum] at hw
    have hw' : ∑ q : Fin n, ⟪F (β (rowIdx w)), b q⟫_𝕜 * t (β (rowIdx w)) * c q =
        ⟪F (α (rowIdx w)), b q₀⟫_𝕜 * t (α (rowIdx w)) :=
      calc ∑ q : Fin n, ⟪F (β (rowIdx w)), b q⟫_𝕜 * t (β (rowIdx w)) * c q
          = t (β (rowIdx w)) * ∑ q : Fin n, ⟪F (β (rowIdx w)), c q • b q⟫_𝕜 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [inner_smul_right]; ring
        _ = ⟪F (α (rowIdx w)), b q₀⟫_𝕜 * t (α (rowIdx w)) := by
            change starRingEnd 𝕜 (s (β (rowIdx w))) * _ = _ * starRingEnd 𝕜 (s (α (rowIdx w)))
            rw [hw, mul_comm]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Ms, PM, v, Fin.cases_zero,
      Fin.cases_succ, Matrix.map_apply, Matrix.of_apply, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, mul_neg, mul_one, Pi.zero_apply]
    rw [hw', neg_add_cancel]
  have hdet0 : Ms.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩
  have heval_t : MvPolynomial.eval t P = 0 := by
    rw [RingHom.map_det (MvPolynomial.eval t) PM]; exact hdet0
  rw [eval_starRingEnd_eq P s] at heval_t; simpa using congrArg (starRingEnd 𝕜) heval_t

private lemma exists_master_scaling_mvPolynomial {F : ι → E} {m k : ℕ}
    {ℐₘ : Finset (Finset ι)} {hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m}
    (hn : 0 < finrank 𝕜 E) (hF : IsFrame 𝕜 F) (hspark : IsFullSparkFamily 𝕜 F)
    (hk : finrank 𝕜 E + k = Fintype.card ι) (hm : m < k) :
    ∃ Q : MvPolynomial ι 𝕜, Q ≠ 0 ∧ ∀ s : ι → 𝕜, MvPolynomial.eval s Q ≠ 0 →
      (∀ i, s i ≠ 0) ∧ IsFrame 𝕜 (fun i ↦ s i • F i) ∧
        IsProbAlmostRobust 𝕜 (fun i ↦ s i • F i) m ℐₘ hcard := by
  classical
  let pairs : Finset ({I // I ∈ ℐₘ} × {J // J ∈ ℐₘ}) :=
    (ℐₘ.attach ×ˢ ℐₘ.attach).filter fun p ↦ p.1.1 ≠ p.2.1
  have hex (p : {p // p ∈ pairs}) : ∃ Q : MvPolynomial ι 𝕜, Q ≠ 0 ∧ ∀ s : ι → 𝕜,
      LinearMap.range (restrictedAnalysis 𝕜 (fun i ↦ s i • F i) p.1.1.1 (hcard _ p.1.1.2)) ≤
        LinearMap.range (restrictedAnalysis 𝕜 (fun i ↦ s i • F i) p.1.2.1 (hcard _ p.1.2.2)) →
      MvPolynomial.eval s Q = 0 :=
    exists_mvPolynomial_range_not_le hn hspark hk hm p.1.1.2 p.1.2.2 (Finset.mem_filter.mp p.2).2
  let Qpair (p : {p // p ∈ pairs}) : MvPolynomial ι 𝕜 := Classical.choose (hex p)
  have hQpair (p : {p // p ∈ pairs}) := Classical.choose_spec (hex p)
  let Qall : MvPolynomial ι 𝕜 := (∏ i : ι, MvPolynomial.X i) * ∏ p : {p // p ∈ pairs}, Qpair p
  have hQall_ne : Qall ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero i)
    (Finset.prod_ne_zero_iff.mpr fun p _ ↦ (hQpair p).1)
  refine ⟨Qall, hQall_ne, fun s hs_ne ↦ ?_⟩
  simp only [Qall, map_mul, map_prod, MvPolynomial.eval_X] at hs_ne
  have hs_nz : ∀ i, s i ≠ 0 := fun i hi ↦ hs_ne <| by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
  refine ⟨hs_nz, isFrame_smul_of_ne_zero hF hs_nz, isProbAlmostRobust_iff_not_range_le.mpr ?_⟩
  intro I hI J hJ hIJ hle
  let p₀ : {p // p ∈ pairs} := ⟨(⟨I, hI⟩, ⟨J, hJ⟩), by simp [pairs, hIJ]⟩
  exact hs_ne (by rw [Finset.prod_eq_zero (Finset.mem_univ p₀) ((hQpair p₀).2 s hle), mul_zero])

/-- For any full-spark frame `F` in positive dimension with excess `k` and `m < k`, there exist
nonzero scalars `s` making `fun i ↦ s i • F i` a probabilistically almost robust frame. -/
theorem exists_nonzero_scaling_isProbAlmostRobust {F : ι → E} {m k : ℕ}
    {ℐₘ : Finset (Finset ι)} {hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m}
    (hn : 0 < finrank 𝕜 E) (hF : IsFrame 𝕜 F) (hspark : IsFullSparkFamily 𝕜 F)
    (hk : finrank 𝕜 E + k = Fintype.card ι) (hm : m < k) :
    ∃ s : ι → 𝕜, (∀ i, s i ≠ 0) ∧ IsFrame 𝕜 (fun i ↦ s i • F i) ∧
      IsProbAlmostRobust 𝕜 (fun i ↦ s i • F i) m ℐₘ hcard := by
  obtain ⟨Q, hQ_ne, hQ_imp⟩ := exists_master_scaling_mvPolynomial hn hF hspark hk hm
  obtain ⟨s, hs⟩ : ∃ s : ι → 𝕜, MvPolynomial.eval s Q ≠ 0 := by
    by_contra hall; push Not at hall; exact hQ_ne (MvPolynomial.funext fun s ↦ by simp [hall s])
  exact ⟨s, hQ_imp s hs⟩
/-- Under atomless product volume on `ι → 𝕜`, almost every scaling `s` has nonzero coordinates and
makes `fun i ↦ s i • F i` a probabilistically almost robust frame. -/
theorem ae_scaling_isProbAlmostRobust [MeasureSpace 𝕜] [MeasurableSingletonClass 𝕜]
    [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [SigmaFinite (@volume 𝕜 _)]
    [NullSingletonClass (@volume 𝕜 _)] {F : ι → E} {m k : ℕ}
    {ℐₘ : Finset (Finset ι)} {hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m}
    (hn : 0 < finrank 𝕜 E) (hF : IsFrame 𝕜 F) (hspark : IsFullSparkFamily 𝕜 F)
    (hk : finrank 𝕜 E + k = Fintype.card ι) (hm : m < k) :
    ∀ᵐ s : ι → 𝕜 ∂volume, (∀ i, s i ≠ 0) ∧ IsFrame 𝕜 (fun i ↦ s i • F i) ∧
      IsProbAlmostRobust 𝕜 (fun i ↦ s i • F i) m ℐₘ hcard := by
  obtain ⟨Q, hQ_ne, hQ_imp⟩ := exists_master_scaling_mvPolynomial hn hF hspark hk hm
  filter_upwards [compl_mem_ae_iff.mpr (MvPolynomial.volume_setOfPred_eval_eq_zero Q hQ_ne)] with s
  exact hQ_imp s
end GenericScaling
end FullSparkScaling

section ConcreteGenericScaling
/-- Lebesgue-almost-everywhere generic rescaling over `ℝ` for full-spark real frames. -/
theorem ae_scaling_isProbAlmostRobust_real {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [LinearOrder ι]
    {F : ι → E} {m k : ℕ} {ℐₘ : Finset (Finset ι)}
    {hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m}
    (hn : 0 < finrank ℝ E) (hF : IsFrame ℝ F) (hspark : IsFullSparkFamily ℝ F)
    (hk : finrank ℝ E + k = Fintype.card ι) (hm : m < k) :
    ∀ᵐ s : ι → ℝ ∂volume, (∀ i, s i ≠ 0) ∧ IsFrame ℝ (fun i ↦ s i • F i) ∧
      IsProbAlmostRobust ℝ (fun i ↦ s i • F i) m ℐₘ hcard :=
  ae_scaling_isProbAlmostRobust hn hF hspark hk hm
/-- Lebesgue-almost-everywhere generic rescaling over `ℂ` for full-spark complex frames. -/
theorem ae_scaling_isProbAlmostRobust_complex {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] [LinearOrder ι]
    {F : ι → E} {m k : ℕ} {ℐₘ : Finset (Finset ι)}
    {hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m}
    (hn : 0 < finrank ℂ E) (hF : IsFrame ℂ F) (hspark : IsFullSparkFamily ℂ F)
    (hk : finrank ℂ E + k = Fintype.card ι) (hm : m < k) :
    ∀ᵐ s : ι → ℂ ∂volume, (∀ i, s i ≠ 0) ∧ IsFrame ℂ (fun i ↦ s i • F i) ∧
      IsProbAlmostRobust ℂ (fun i ↦ s i • F i) m ℐₘ hcard :=
  ae_scaling_isProbAlmostRobust hn hF hspark hk hm
/-- Concrete `4`-vector full-spark frame `[e₀, e₁, e₀ + e₁, e₀ + 2 • e₁]` in `ℝ²`. -/
def fullSparkFourTwoFrame : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1 | 1 => EuclideanSpace.single 1 1
  | 2 => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  | 3 => EuclideanSpace.single 0 1 + 2 • EuclideanSpace.single 1 1
/-- Definitional equation for `Papers.arxiv_2606_14002.fullSparkFourTwoFrame`. -/
theorem fullSparkFourTwoFrame_def (i : Fin 4) :
    fullSparkFourTwoFrame i = match i with
      | 0 => EuclideanSpace.single 0 1 | 1 => EuclideanSpace.single 1 1
      | 2 => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
      | 3 => EuclideanSpace.single 0 1 + 2 • EuclideanSpace.single 1 1 := by fin_cases i <;> rfl
private lemma inner_fullSparkFourTwoFrame (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪fullSparkFourTwoFrame i, x⟫_ℝ = match i with
      | 0 => x 0 | 1 => x 1 | 2 => x 0 + x 1 | 3 => x 0 + 2 * x 1 := by
  fin_cases i <;>
    simp [fullSparkFourTwoFrame, inner_add_left, PiLp.inner_apply, PiLp.single_apply, mul_comm]
/-- `fullSparkFourTwoFrame` is a frame and a full-spark family in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_and_isFullSparkFamily_fullSparkFourTwoFrame :
    IsFrame ℝ fullSparkFourTwoFrame ∧ IsFullSparkFamily ℝ fullSparkFourTwoFrame := by
  refine ⟨⟨1, 8, zero_lt_one, by norm_num, fun x ↦ ?_⟩, ?_⟩
  · have hsum : ∑ i : Fin 4, ‖⟪fullSparkFourTwoFrame i, x⟫_ℝ‖ ^ 2 =
        (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 + (x 0 + 2 * x 1) ^ 2 := by
      rw [Fin.sum_univ_four]; simp only [inner_fullSparkFourTwoFrame, Real.norm_eq_abs, sq_abs]
    have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsum, hnorm]
    exact ⟨by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + 2 * x 1)],
      by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (2 * x 0 - x 1)]⟩
  · rw [isFullSparkFamily_iff_isFullSpark (EuclideanSpace.basisFun (Fin 2) ℝ)]
    refine (Matrix.isFullSpark_iff_forall_det_submatrix_ne_zero (by decide)).mpr fun cols ↦ ?_
    have hne : cols 0 ≠ cols 1 := cols.injective.ne (by decide)
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, EuclideanSpace.basisFun_repr]
    revert hne; generalize cols 0 = a; generalize cols 1 = b
    fin_cases a <;> fin_cases b <;>
      simp [fullSparkFourTwoFrame, PiLp.add_apply, PiLp.smul_apply] <;> norm_num
end ConcreteGenericScaling

/-! ### Subspace Nullspace Testing and Probability-One Survival Identification -/

section Identification
variable {𝕜 E W ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι]
section OrthogonalTest
variable (𝕜) in
/-- Orthogonal projection onto `(range (restrictedAnalysis 𝕜 F J hJ))ᗮ` in `𝕜^r`. -/
def orthogonalTestMap (F : ι → E) (J : Finset ι) {r : ℕ} (hJ : J.card = r) :
    EuclideanSpace 𝕜 (Fin r) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin r) :=
  (Submodule.starProjection (LinearMap.range (restrictedAnalysis 𝕜 F J hJ))ᗮ).toLinearMap
variable (𝕜) in
/-- Definitional equation for `Papers.arxiv_2606_14002.orthogonalTestMap`. -/
theorem orthogonalTestMap_def (F : ι → E) (J : Finset ι) {r : ℕ} (hJ : J.card = r) :
    orthogonalTestMap 𝕜 F J hJ =
      (Submodule.starProjection (LinearMap.range (restrictedAnalysis 𝕜 F J hJ))ᗮ).toLinearMap := rfl
/-- The kernel of `orthogonalTestMap 𝕜 F J hJ` equals `range (restrictedAnalysis 𝕜 F J hJ)`. -/
@[simp]
theorem ker_orthogonalTestMap (F : ι → E) (J : Finset ι) {r : ℕ} (hJ : J.card = r) :
    LinearMap.ker (orthogonalTestMap 𝕜 F J hJ) =
      LinearMap.range (restrictedAnalysis 𝕜 F J hJ) := by
  ext x; rw [orthogonalTestMap_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
end OrthogonalTest

section NullspaceTest
variable [Fintype ι] [NormedAddCommGroup W] [Module 𝕜 W]
/-- Outside a finite union of proper subspaces of `E`, `x = restrictedAnalysis 𝕜 F I _ f` satisfies
`‖M I hI x‖ = 0` and `0 < ‖M J hJ x‖` for all `J ∈ ℐₘ` with `J ≠ I`. -/
theorem exists_properSubspaces_identification {F : ι → E} {m : ℕ} {ℐₘ : Finset (Finset ι)}
    {hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m}
    (hrob : IsProbAlmostRobust 𝕜 F m ℐₘ hcard) {I : Finset ι} (hI : I ∈ ℐₘ)
    (M : ∀ J ∈ ℐₘ, EuclideanSpace 𝕜 (Fin (Fintype.card ι - m)) →ₗ[𝕜] W)
    (hker : ∀ J (hJ : J ∈ ℐₘ),
      LinearMap.ker (M J hJ) = LinearMap.range (restrictedAnalysis 𝕜 F J (hcard J hJ))) :
    ∃ H₀ : Finset (Submodule 𝕜 E), (∀ U ∈ H₀, U < ⊤) ∧ ∀ f : E, f ∉ (⋃ U ∈ H₀, (U : Set E)) →
      ‖M I hI (restrictedAnalysis 𝕜 F I (hcard I hI) f)‖ = 0 ∧
        ∀ J (hJ : J ∈ ℐₘ), J ≠ I → 0 < ‖M J hJ (restrictedAnalysis 𝕜 F I (hcard I hI) f)‖ := by
  obtain ⟨H₀, hproper, hident⟩ := hrob; refine ⟨H₀, hproper, fun f hf ↦ ?_⟩
  have hf_all : ∀ U ∈ H₀, f ∉ U := fun U hU hmem ↦ hf (Set.mem_biUnion hU hmem)
  have hxI : M I hI (restrictedAnalysis 𝕜 F I (hcard I hI) f) = 0 :=
    LinearMap.mem_ker.mp (by rw [hker I hI]; exact LinearMap.mem_range_self _ f)
  refine ⟨by rw [hxI, norm_zero], fun J hJ hJI ↦ norm_pos_iff.mpr fun h0 ↦ ?_⟩
  exact hident f hf_all I hI J hJ hJI.symm (by rw [← hker J hJ]; exact LinearMap.mem_ker.mpr h0)
/-- Almost-everywhere survival-set identification for any signal measure `μ ≪ volume` on `E`. -/
theorem ae_identification_of_absolutelyContinuous [FiniteDimensional 𝕜 E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (@volume E _)] {F : ι → E} {m : ℕ}
    {ℐₘ : Finset (Finset ι)} {hcard : ∀ I ∈ ℐₘ, I.card = Fintype.card ι - m}
    (hrob : IsProbAlmostRobust 𝕜 F m ℐₘ hcard) {I : Finset ι} (hI : I ∈ ℐₘ)
    (M : ∀ J ∈ ℐₘ, EuclideanSpace 𝕜 (Fin (Fintype.card ι - m)) →ₗ[𝕜] W)
    (hker : ∀ J (hJ : J ∈ ℐₘ),
      LinearMap.ker (M J hJ) = LinearMap.range (restrictedAnalysis 𝕜 F J (hcard J hJ)))
    {μ : Measure E} (hμ : μ ≪ volume) :
    ∀ᵐ f ∂μ, ‖M I hI (restrictedAnalysis 𝕜 F I (hcard I hI) f)‖ = 0 ∧
      ∀ J (hJ : J ∈ ℐₘ), J ≠ I → 0 < ‖M J hJ (restrictedAnalysis 𝕜 F I (hcard I hI) f)‖ := by
  obtain ⟨H₀, hproper, hident⟩ := exists_properSubspaces_identification hrob hI M hker
  filter_upwards [compl_mem_ae_iff.mpr
    (hμ (volume_iUnion_properSubmodules_eq_zero H₀ hproper))] with f hf using hident f hf
/-- With `(P.toMeasure.prod μ)`-probability `1`, `survivalSet Λ` is the unique minimizer of the
residual norm `‖M J hJ x‖` over `posSurvivalSets P m`. -/
theorem prob_one_identification [FiniteDimensional 𝕜 E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (@volume E _)] {F : ι → E} {m : ℕ} (P : PMF (Finset ι))
    (hsupp : ∀ Λ ∈ P.support, survivalSet Λ ∈ posSurvivalSets P m)
    (hrob : IsProbAlmostRobust 𝕜 F m (posSurvivalSets P m) (card_of_mem_posSurvivalSets P m))
    (M : ∀ J ∈ posSurvivalSets P m, EuclideanSpace 𝕜 (Fin (Fintype.card ι - m)) →ₗ[𝕜] W)
    (hker : ∀ J (hJ : J ∈ posSurvivalSets P m), LinearMap.ker (M J hJ) =
      LinearMap.range (restrictedAnalysis 𝕜 F J (card_of_mem_posSurvivalSets P m J hJ)))
    {μ : Measure E} (hμ : μ ≪ volume) [IsProbabilityMeasure μ] :
    (P.toMeasure.prod μ)
      {p : Finset ι × E | ∃ hI : survivalSet p.1 ∈ posSurvivalSets P m,
        ∀ J (hJ : J ∈ posSurvivalSets P m),
          (∀ J' (hJ' : J' ∈ posSurvivalSets P m),
            ‖M J hJ (restrictedAnalysis 𝕜 F (survivalSet p.1)
              (card_of_mem_posSurvivalSets P m _ hI) p.2)‖ ≤
            ‖M J' hJ' (restrictedAnalysis 𝕜 F (survivalSet p.1)
              (card_of_mem_posSurvivalSets P m _ hI) p.2)‖) ↔ J = survivalSet p.1} = 1 := by
  obtain ⟨H₀, hproper, hident⟩ := hrob
  let A : Set (Finset ι) := {Λ | survivalSet Λ ∈ posSurvivalSets P m}
  let Nset : Set E := ⋃ U ∈ H₀, (U : Set E)
  have hPA : P.toMeasure A = 1 :=
    (P.toMeasure_apply_eq_one_iff (Set.toFinite A).measurableSet).mpr hsupp
  have hN_meas : MeasurableSet Nset := by
    let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    have _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ 𝕜 E
    exact Finset.measurableSet_biUnion H₀ fun U _ ↦
      (Submodule.isClosed_of_finiteDimensional (U.restrictScalars ℝ)).measurableSet
  have hμB : μ Nsetᶜ = 1 :=
    (prob_compl_eq_one_iff hN_meas).mpr (hμ (volume_iUnion_properSubmodules_eq_zero H₀ hproper))
  have hprod_one : (P.toMeasure.prod μ) (A ×ˢ Nsetᶜ) = 1 := by
    rw [Measure.prod_prod, hPA, hμB, mul_one]
  refine le_antisymm prob_le_one (hprod_one ▸ measure_mono ?_)
  rintro ⟨Λ, f⟩ ⟨hI, hfB⟩; refine ⟨hI, fun J hJ ↦ ?_⟩
  set I := survivalSet Λ
  set x := restrictedAnalysis 𝕜 F I (card_of_mem_posSurvivalSets P m I hI) f
  have hf_all : ∀ U ∈ H₀, f ∉ U := fun U hU hmem ↦ hfB (Set.mem_biUnion hU hmem)
  have hxI : ‖M I hI x‖ = 0 := by
    rw [LinearMap.mem_ker.mp (by rw [hker I hI]; exact LinearMap.mem_range_self _ f), norm_zero]
  refine ⟨fun hmin ↦ by_contra fun hJI ↦ ?_, ?_⟩
  · have hle0 : ‖M J hJ x‖ ≤ 0 := hxI ▸ hmin I hI
    exact hident f hf_all I hI J hJ (Ne.symm hJI) (by
      rw [← hker J hJ]
      exact LinearMap.mem_ker.mpr (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))))
  · rintro rfl J' _; have hJ : ‖M I hJ x‖ = 0 := hxI; rw [hJ]; exact norm_nonneg _
/-- Specialization of `prob_one_identification` when `P` is supported on `m`-element erasures. -/
theorem prob_one_identification_of_card_eq [FiniteDimensional 𝕜 E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (@volume E _)] {F : ι → E} {m : ℕ} (P : PMF (Finset ι))
    (hsupp : ∀ Λ ∈ P.support, Λ.card = m)
    (hrob : IsProbAlmostRobust 𝕜 F m (posSurvivalSets P m) (card_of_mem_posSurvivalSets P m))
    (M : ∀ J ∈ posSurvivalSets P m, EuclideanSpace 𝕜 (Fin (Fintype.card ι - m)) →ₗ[𝕜] W)
    (hker : ∀ J (hJ : J ∈ posSurvivalSets P m), LinearMap.ker (M J hJ) =
      LinearMap.range (restrictedAnalysis 𝕜 F J (card_of_mem_posSurvivalSets P m J hJ)))
    {μ : Measure E} (hμ : μ ≪ volume) [IsProbabilityMeasure μ] :
    (P.toMeasure.prod μ) {p : Finset ι × E | ∃ hI : survivalSet p.1 ∈ posSurvivalSets P m,
      ∀ J (hJ : J ∈ posSurvivalSets P m), (∀ J' (hJ' : J' ∈ posSurvivalSets P m),
        ‖M J hJ (restrictedAnalysis 𝕜 F (survivalSet p.1)
          (card_of_mem_posSurvivalSets P m _ hI) p.2)‖ ≤
        ‖M J' hJ' (restrictedAnalysis 𝕜 F (survivalSet p.1)
          (card_of_mem_posSurvivalSets P m _ hI) p.2)‖) ↔ J = survivalSet p.1} = 1 :=
  prob_one_identification P (fun _ hΛ ↦ survivalSet_mem_posSurvivalSets_of_card hΛ (hsupp _ hΛ))
    hrob M hker hμ
end NullspaceTest
end Identification

end

end Papers.arxiv_2606_14002
