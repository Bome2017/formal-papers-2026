module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.FiniteExt
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Core Definitions for Subadditivity of Mutual $f$-Information

Core definitions and finite-alphabet API for *On the Subadditivity of Mutual $f$-Information*
(`arXiv:2610.21231v1`), built on canonical `InformationTheory.fDiv`,
`InformationTheory.fDivMax`, `InformationTheory.mutualInfo`, `PMF.prod`, and
`ProbabilityTheory.CondIndepFun`.

## Main declarations

* `Papers.arxiv_2610_21231.mutualFInfo`, `Papers.arxiv_2610_21231.mutualFInfoRV`:
  mutual $f$-information $\widetilde{I}_f(\rho) = D_f(\rho \Vert \rho_1 \otimes \rho_2)$ and
  $\widetilde{I}_f(X; Y)$ for random variables, agreeing with Shannon mutual information when
  $f(x) = x \log x$.
* `Papers.arxiv_2610_21231.IsMarkovChain`: three-variable Markov chain condition
  $Y \to X \to Z$, proved equivalent on finite alphabets in any standard Borel space to
  `ProbabilityTheory.CondIndepFun`.
* `Papers.arxiv_2610_21231.IsSubadditiveFGenerator`: subadditivity of $\widetilde{I}_f$ under
  conditionally independent observations over finite alphabets.
* `Papers.arxiv_2610_21231.TClassGamma`, `Papers.arxiv_2610_21231.TClassGammaNeg`:
  second-order differential classes $\mathcal{T}_\gamma$ and $\mathcal{T}_\gamma^-$.
* `Papers.arxiv_2610_21231.fDivDomain`, `Papers.arxiv_2610_21231.IsAdmissiblePair`,
  `Papers.arxiv_2610_21231.variationalGFDiv`, `Papers.arxiv_2610_21231.variationalGFInfo`,
  `Papers.arxiv_2610_21231.IsDivergenceSubadditive`,
  `Papers.arxiv_2610_21231.IsInfoSubadditive`:
  variational $(G, f)$-divergence, variational $(G, f)$-information, and their subadditivity
  predicates.

## Source correspondence

* `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`):
  `\label{sub_I_def}`, `\label{th:convex:G}`.

## Formalization Notes

None.
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

section MutualFInfo

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Mutual $f$-information of a joint measure `ρ` on `α × β`, defined as the Csiszár
$f$-divergence `InformationTheory.fDiv f ρ (ρ.fst.prod ρ.snd)`. -/
noncomputable def mutualFInfo (f : ℝ → ℝ) (ρ : Measure (α × β)) : ℝ≥0∞ :=
  InformationTheory.fDiv f ρ (ρ.fst.prod ρ.snd)

/-- Definitional unfolding of `mutualFInfo`. -/
theorem mutualFInfo_def (f : ℝ → ℝ) (ρ : Measure (α × β)) :
    mutualFInfo f ρ = InformationTheory.fDiv f ρ (ρ.fst.prod ρ.snd) := by rfl

/-- Mutual $f$-information of random variables `X : Ω → α` and `Y : Ω → β` under `P`. -/
noncomputable def mutualFInfoRV (f : ℝ → ℝ) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    ℝ≥0∞ :=
  mutualFInfo f (P.map fun ω ↦ (X ω, Y ω))

/-- Definitional unfolding of `mutualFInfoRV`. -/
theorem mutualFInfoRV_def (f : ℝ → ℝ) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualFInfoRV f X Y P = mutualFInfo f (P.map fun ω ↦ (X ω, Y ω)) := by rfl

/-- When `f t = t * Real.log t`, `mutualFInfo f` coincides with Shannon mutual information. -/
@[simp]
theorem mutualFInfo_mul_log (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    mutualFInfo (fun t : ℝ ↦ t * Real.log t) ρ = InformationTheory.mutualInfo ρ := by
  rw [mutualFInfo_def, InformationTheory.mutualInfo_def, InformationTheory.fDiv_mul_log]

/-- When `f t = t * Real.log t`, `mutualFInfoRV f` coincides with Shannon mutual information. -/
@[simp]
theorem mutualFInfoRV_mul_log (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualFInfoRV (fun t : ℝ ↦ t * Real.log t) X Y P = InformationTheory.mutualInfoRV X Y P := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance
  rw [mutualFInfoRV_def, InformationTheory.mutualInfoRV_def, mutualFInfo_mul_log]

/-- Mutual $f$-information vanishes on product probability measures when `f 1 = 0`. -/
@[simp]
theorem mutualFInfo_prod {f : ℝ → ℝ} (hf1 : f 1 = 0) (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mutualFInfo f (μ.prod ν) = 0 := by
  rw [mutualFInfo_def, Measure.fst_prod, Measure.snd_prod, InformationTheory.fDiv_self hf1]

end MutualFInfo

section MarkovChain

variable {Ω α β γ : Type*} [MeasurableSpace Ω]

/-- Three-variable Markov chain condition `Y → X → Z` under `P`, expressing conditional
factorization on finite-alphabet preimages:
`P (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) * P (X ⁻¹' {x}) =
  P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) * P (X ⁻¹' {x} ∩ Z ⁻¹' {z})`. -/
def IsMarkovChain (P : Measure Ω) (Y : Ω → β) (X : Ω → α) (Z : Ω → γ) : Prop :=
  ∀ (x : α) (y : β) (z : γ),
    P (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) * P (X ⁻¹' {x}) =
      P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) * P (X ⁻¹' {x} ∩ Z ⁻¹' {z})

/-- Definitional unfolding of `IsMarkovChain`. -/
theorem isMarkovChain_def (P : Measure Ω) (Y : Ω → β) (X : Ω → α) (Z : Ω → γ) :
    IsMarkovChain P Y X Z =
      ∀ (x : α) (y : β) (z : γ),
        P (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) * P (X ⁻¹' {x}) =
          P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) * P (X ⁻¹' {x} ∩ Z ⁻¹' {z}) := by rfl

/-- Unfolding `IsMarkovChain` as an equivalence. -/
theorem isMarkovChain_iff (P : Measure Ω) (Y : Ω → β) (X : Ω → α) (Z : Ω → γ) :
    IsMarkovChain P Y X Z ↔
      ∀ (x : α) (y : β) (z : γ),
        P (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) * P (X ⁻¹' {x}) =
          P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) * P (X ⁻¹' {x} ∩ Z ⁻¹' {z}) := by rfl

/-- Symmetry of the Markov chain relation `Y → X → Z` in `Y` and `Z`. -/
theorem IsMarkovChain.symm {P : Measure Ω} {Y : Ω → β} {X : Ω → α} {Z : Ω → γ}
    (h : IsMarkovChain P Y X Z) : IsMarkovChain P Z X Y := by
  intro x z y
  have h' := h x y z
  rw [show X ⁻¹' {x} ∩ Z ⁻¹' {z} ∩ Y ⁻¹' {y} = X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z} by
    ext ω; simp only [Set.mem_inter_iff]; tauto]
  rw [h', mul_comm]

/-- Real-valued Markov factorization characterization for finite measures. -/
theorem isMarkovChain_iff_measureReal {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → β} {X : Ω → α} {Z : Ω → γ} :
    IsMarkovChain P Y X Z ↔
      ∀ (x : α) (y : β) (z : γ),
        P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) * P.real (X ⁻¹' {x}) =
          P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) * P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) := by
  simp only [isMarkovChain_iff, Measure.real]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have h' := congrArg ENNReal.toReal (h x y z)
    simpa [ENNReal.toReal_mul] using h'
  · have h' := h x y z
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul] at h'
    exact (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))
      (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))).mp h'

private noncomputable def condProbFun (P : Measure Ω) (X : Ω → α) [Fintype α]
    (B : Set Ω) (ω : Ω) : ℝ :=
  ∑ x : α, (X ⁻¹' {x}).indicator (fun _ ↦ P.real (X ⁻¹' {x} ∩ B) / P.real (X ⁻¹' {x})) ω

private lemma condProbFun_apply [Fintype α] (P : Measure Ω) (X : Ω → α)
    (B : Set Ω) (ω : Ω) :
    condProbFun P X B ω = P.real (X ⁻¹' {X ω} ∩ B) / P.real (X ⁻¹' {X ω}) := by
  classical
  unfold condProbFun
  rw [Finset.sum_eq_single (X ω)]
  · simp [Set.indicator]
  · intro x _ hx
    simp [Set.indicator, Ne.symm hx]
  · intro hmem
    exact absurd (Finset.mem_univ (X ω)) hmem

private lemma stronglyMeasurable_condProbFun [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) (X : Ω → α) (B : Set Ω) :
    StronglyMeasurable[MeasurableSpace.comap X inferInstance] (condProbFun P X B) := by
  refine Measurable.stronglyMeasurable (mα := MeasurableSpace.comap X inferInstance) ?_
  refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  have hx : MeasurableSet[MeasurableSpace.comap X inferInstance] (X ⁻¹' {x}) :=
    ⟨{x}, measurableSet_singleton x, rfl⟩
  exact measurable_const.indicator hx

private lemma condExp_ae_eq_condProbFun [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α}
    (hX : Measurable X) {B : Set Ω} (hB : MeasurableSet B) :
    P⟦B | MeasurableSpace.comap X inferInstance⟧ =ᵐ[P] condProbFun P X B := by
  classical
  have hm' : MeasurableSpace.comap X inferInstance ≤ ‹MeasurableSpace Ω› := hX.comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (condProbFun P X B) :=
    stronglyMeasurable_condProbFun P X B
  have hbound : ∀ ω : Ω, ‖condProbFun P X B ω‖ ≤ 1 := by
    intro ω
    rw [condProbFun_apply, Real.norm_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)]
    by_cases hx : P.real (X ⁻¹' {X ω}) = 0
    · simp [hx]
    · exact (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hx))).mpr
        (measureReal_mono Set.inter_subset_left)
  have hint : Integrable (condProbFun P X B) P :=
    Integrable.of_bound (hsm.mono hm').aestronglyMeasurable 1 (Eventually.of_forall hbound)
  have hint1 : Integrable (B.indicator (fun _ : Ω ↦ (1 : ℝ))) P :=
    (integrableOn_const (hs := measure_ne_top P B)).integrable_indicator hB
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hint1
    (fun s _ _ ↦ hint.integrableOn) (fun s hs _ ↦ ?_) hsm.aestronglyMeasurable).symm
  obtain ⟨T, -, rfl⟩ := hs
  let S : Finset α := Finset.univ.filter (· ∈ T)
  have hdisj : (S : Set α).PairwiseDisjoint (fun x : α ↦ X ⁻¹' {x}) := fun x _ y _ hxy ↦
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hxy (h₁.symm.trans h₂)
  have hmeas_fib : ∀ x ∈ S, MeasurableSet (X ⁻¹' {x}) :=
    fun x _ ↦ hX (measurableSet_singleton x)
  have hunion : X ⁻¹' T = ⋃ x ∈ S, X ⁻¹' {x} := by
    ext ω
    simp [S]
  rw [hunion, integral_biUnion_finset S hmeas_fib hdisj (fun _ _ ↦ hint.integrableOn)]
  have hfib_int : ∀ x : α,
      ∫ ω in X ⁻¹' {x}, condProbFun P X B ω ∂P = P.real (X ⁻¹' {x} ∩ B) := by
    intro x
    have hcon : Set.EqOn (condProbFun P X B)
        (fun _ ↦ P.real (X ⁻¹' {x} ∩ B) / P.real (X ⁻¹' {x})) (X ⁻¹' {x}) := by
      intro ω hω
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
      rw [condProbFun_apply, hω]
    rw [setIntegral_congr_fun (hX (measurableSet_singleton x)) hcon, setIntegral_const,
      smul_eq_mul]
    by_cases hx : P.real (X ⁻¹' {x}) = 0
    · rw [hx, zero_mul]
      exact (measureReal_mono_null Set.inter_subset_left hx).symm
    · exact mul_div_cancel₀ _ hx
  simp_rw [hfib_int]
  have hpart : B ∩ ⋃ x ∈ S, X ⁻¹' {x} = ⋃ x ∈ S, X ⁻¹' {x} ∩ B := by
    ext ω
    simp [and_comm]
  have hdisjB : (S : Set α).PairwiseDisjoint (fun x : α ↦ X ⁻¹' {x} ∩ B) := fun x hx y hy hxy ↦
    (hdisj hx hy hxy).mono Set.inter_subset_left Set.inter_subset_left
  have hmeasB : ∀ x ∈ S, MeasurableSet (X ⁻¹' {x} ∩ B) :=
    fun x hx ↦ (hmeas_fib x hx).inter hB
  rw [setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one,
    Set.inter_comm (⋃ x ∈ S, X ⁻¹' {x}) B, hpart,
    measureReal_biUnion_finset hdisjB hmeasB (fun _ _ ↦ measure_ne_top P _)]

/-- **Equivalence with Mathlib's `ProbabilityTheory.CondIndepFun`**: on a standard Borel space
`Ω`, finite-alphabet random variables `Y, Z` satisfy `IsMarkovChain P Y X Z` if and only if
`Y ⟂ᵢ[X, hX; P] Z`. -/
theorem isMarkovChain_iff_condIndepFun [StandardBorelSpace Ω]
    [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → β} {X : Ω → α} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    IsMarkovChain P Y X Z ↔ Y ⟂ᵢ[X, hX; P] Z := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  let _ : Fintype γ := Fintype.ofFinite γ
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hY hZ]
  constructor
  · intro h s t hs ht
    have hLHS := condExp_ae_eq_condProbFun (P := P) hX ((hY hs).inter (hZ ht))
    have hYae := condExp_ae_eq_condProbFun (P := P) hX (hY hs)
    have hZae := condExp_ae_eq_condProbFun (P := P) hX (hZ ht)
    filter_upwards [hLHS, hYae, hZae] with ω hL hYa hZa
    rw [hL, hYa, hZa, condProbFun_apply, condProbFun_apply, condProbFun_apply]
    set x := X ω
    by_cases hx : P.real (X ⁻¹' {x}) = 0
    · simp [hx]
    · have hreal := isMarkovChain_iff_measureReal.mp h
      let S : Finset β := Finset.univ.filter (· ∈ s)
      let T : Finset γ := Finset.univ.filter (· ∈ t)
      have hsubY : X ⁻¹' {x} ∩ Y ⁻¹' s = ⋃ y ∈ S, X ⁻¹' {x} ∩ Y ⁻¹' {y} := by
        ext ω'; simp [S]
      have hsubZ : X ⁻¹' {x} ∩ Z ⁻¹' t = ⋃ z ∈ T, X ⁻¹' {x} ∩ Z ⁻¹' {z} := by
        ext ω'; simp [T]
      have hsubYZ : X ⁻¹' {x} ∩ (Y ⁻¹' s ∩ Z ⁻¹' t) =
          ⋃ p ∈ S ×ˢ T, X ⁻¹' {x} ∩ Y ⁻¹' {p.1} ∩ Z ⁻¹' {p.2} := by
        ext ω'; simp [S, T, and_assoc]
      have hdY : (S : Set β).PairwiseDisjoint (fun y ↦ X ⁻¹' {x} ∩ Y ⁻¹' {y}) :=
        fun y₁ _ y₂ _ hy ↦ Set.disjoint_left.mpr fun ω' h₁ h₂ ↦ hy (h₁.2.symm.trans h₂.2)
      have hdZ : (T : Set γ).PairwiseDisjoint (fun z ↦ X ⁻¹' {x} ∩ Z ⁻¹' {z}) :=
        fun z₁ _ z₂ _ hz ↦ Set.disjoint_left.mpr fun ω' h₁ h₂ ↦ hz (h₁.2.symm.trans h₂.2)
      have hdYZ : ((S ×ˢ T : Finset (β × γ)) : Set (β × γ)).PairwiseDisjoint
          (fun p ↦ X ⁻¹' {x} ∩ Y ⁻¹' {p.1} ∩ Z ⁻¹' {p.2}) :=
        fun p₁ _ p₂ _ hp ↦ Set.disjoint_left.mpr fun ω' h₁ h₂ ↦ hp
          (Prod.ext (h₁.1.2.symm.trans h₂.1.2) (h₁.2.symm.trans h₂.2))
      have hmY : ∀ y ∈ S, MeasurableSet (X ⁻¹' {x} ∩ Y ⁻¹' {y}) :=
        fun y _ ↦ (hX (measurableSet_singleton x)).inter (hY (measurableSet_singleton y))
      have hmZ : ∀ z ∈ T, MeasurableSet (X ⁻¹' {x} ∩ Z ⁻¹' {z}) :=
        fun z _ ↦ (hX (measurableSet_singleton x)).inter (hZ (measurableSet_singleton z))
      have hmYZ : ∀ p ∈ S ×ˢ T, MeasurableSet (X ⁻¹' {x} ∩ Y ⁻¹' {p.1} ∩ Z ⁻¹' {p.2}) :=
        fun p _ ↦ ((hX (measurableSet_singleton x)).inter
          (hY (measurableSet_singleton p.1))).inter (hZ (measurableSet_singleton p.2))
      rw [hsubY, hsubZ, hsubYZ,
        measureReal_biUnion_finset hdY hmY (fun _ _ ↦ measure_ne_top P _),
        measureReal_biUnion_finset hdZ hmZ (fun _ _ ↦ measure_ne_top P _),
        measureReal_biUnion_finset hdYZ hmYZ (fun _ _ ↦ measure_ne_top P _),
        Finset.sum_product, Finset.sum_div, Finset.sum_div, Finset.sum_div,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hxyz := hreal x y z
      dsimp only
      field_simp [hx]
      linarith
  · intro h
    refine isMarkovChain_iff_measureReal.mpr fun x y z ↦ ?_
    by_cases hx : P.real (X ⁻¹' {x}) = 0
    · have hx1 : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) = 0 :=
        measureReal_mono_null (Set.inter_subset_left.trans Set.inter_subset_left) hx
      have hx2 : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0 :=
        measureReal_mono_null Set.inter_subset_left hx
      simp [hx, hx1, hx2]
    · have hae := h {y} {z} (measurableSet_singleton y) (measurableSet_singleton z)
      have hLHS := condExp_ae_eq_condProbFun (P := P) hX
        ((hY (measurableSet_singleton y)).inter (hZ (measurableSet_singleton z)))
      have hYae := condExp_ae_eq_condProbFun (P := P) hX (hY (measurableSet_singleton y))
      have hZae := condExp_ae_eq_condProbFun (P := P) hX (hZ (measurableSet_singleton z))
      have hcomb : ∀ᵐ ω ∂P,
          condProbFun P X (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ω =
            condProbFun P X (Y ⁻¹' {y}) ω * condProbFun P X (Z ⁻¹' {z}) ω := by
        filter_upwards [hae, hLHS, hYae, hZae] with ω h₁ h₂ h₃ h₄
        rw [← h₂, ← h₃, ← h₄]
        exact h₁
      have hpos : 0 < P (X ⁻¹' {x}) :=
        pos_iff_ne_zero.mpr fun hzero ↦ hx (by simp [Measure.real, hzero])
      have hex : ∃ ω ∈ X ⁻¹' {x},
          condProbFun P X (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ω =
            condProbFun P X (Y ⁻¹' {y}) ω * condProbFun P X (Z ⁻¹' {z}) ω := by
        by_contra! hnot
        have hsub : X ⁻¹' {x} ⊆ {ω | ¬ (condProbFun P X (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ω =
            condProbFun P X (Y ⁻¹' {y}) ω * condProbFun P X (Z ⁻¹' {z}) ω)} :=
          fun ω hω ↦ hnot ω hω
        have hzero : P (X ⁻¹' {x}) = 0 := measure_mono_null hsub (ae_iff.mp hcomb)
        exact hpos.ne' hzero
      obtain ⟨ω₀, hω₀, heq⟩ := hex
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hω₀
      rw [condProbFun_apply, condProbFun_apply, condProbFun_apply, hω₀] at heq
      rw [show X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) = X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z} by
        ext ω; simp only [Set.mem_inter_iff]; tauto] at heq
      field_simp [hx] at heq
      linarith

end MarkovChain

section SubadditivityAndVariational

/-- Subadditivity of mutual $f$-information: `f` is convex on `(0, ∞)` with
`f 1 = 0`, and for every probability space `(Ω, P)` and measurable finite-alphabet random
variables `X, Y, Z` forming a Markov chain `Y → X → Z`,
`mutualFInfoRV f X (fun ω ↦ (Y ω, Z ω)) P ≤ mutualFInfoRV f X Y P + mutualFInfoRV f X Z P`. -/
def IsSubadditiveFGenerator (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧
    ∀ {Ω α β γ : Type u} [MeasurableSpace Ω] [Finite α] [Finite β] [Finite γ]
      [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
      [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
      Measurable X → Measurable Y → Measurable Z →
        IsMarkovChain P Y X Z →
          mutualFInfoRV f X (fun ω ↦ (Y ω, Z ω)) P ≤
            mutualFInfoRV f X Y P + mutualFInfoRV f X Z P

/-- Definitional unfolding of `IsSubadditiveFGenerator`. -/
theorem isSubadditiveFGenerator_def (f : ℝ → ℝ) :
    IsSubadditiveFGenerator.{u} f =
      (ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧
        ∀ {Ω α β γ : Type u} [MeasurableSpace Ω] [Finite α] [Finite β] [Finite γ]
          [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
          [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
          (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
          Measurable X → Measurable Y → Measurable Z →
            IsMarkovChain P Y X Z →
              mutualFInfoRV f X (fun ω ↦ (Y ω, Z ω)) P ≤
                mutualFInfoRV f X Y P + mutualFInfoRV f X Z P) := by rfl

/-- Equivalence characterization of `IsSubadditiveFGenerator`. -/
theorem isSubadditiveFGenerator_iff (f : ℝ → ℝ) :
    IsSubadditiveFGenerator.{u} f ↔
      ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧
        ∀ {Ω α β γ : Type u} [MeasurableSpace Ω] [Finite α] [Finite β] [Finite γ]
          [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
          [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
          (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
          Measurable X → Measurable Y → Measurable Z →
            IsMarkovChain P Y X Z →
              mutualFInfoRV f X (fun ω ↦ (Y ω, Z ω)) P ≤
                mutualFInfoRV f X Y P + mutualFInfoRV f X Z P := by rfl

/-- Convexity of a subadditive $f$-divergence generator on `(0, ∞)`. -/
theorem IsSubadditiveFGenerator.convexOn {f : ℝ → ℝ} (hf : IsSubadditiveFGenerator.{u} f) :
    ConvexOn ℝ (Set.Ioi 0) f := hf.1

/-- Normalization `f 1 = 0` of a subadditive $f$-divergence generator. -/
theorem IsSubadditiveFGenerator.map_one {f : ℝ → ℝ} (hf : IsSubadditiveFGenerator.{u} f) :
    f 1 = 0 := hf.2.1

/-- Application of subadditivity of mutual $f$-information to a Markov chain `Y → X → Z`. -/
theorem IsSubadditiveFGenerator.le {f : ℝ → ℝ} (hf : IsSubadditiveFGenerator.{u} f)
    {Ω α β γ : Type u} [MeasurableSpace Ω] [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hmk : IsMarkovChain P Y X Z) :
    mutualFInfoRV f X (fun ω ↦ (Y ω, Z ω)) P ≤ mutualFInfoRV f X Y P + mutualFInfoRV f X Z P :=
  hf.2.2 P X Y Z hX hY hZ hmk

/-- Second-order differential class $\mathcal{T}_\gamma$ of $C^2$ nonnegative functions on
`[0, ∞)` satisfying `x^2 g''(x) - γ g(α) g(x / α) ≤ 0` for all `x, α > 0`. -/
def TClassGamma (γ : ℝ) : Set (ℝ → ℝ) :=
  {g : ℝ → ℝ | ContDiffOn ℝ 2 g (Set.Ioi 0) ∧ (∀ x ≥ 0, 0 ≤ g x) ∧
    ∀ x > 0, ∀ α > 0, x ^ 2 * deriv (deriv g) x - γ * g α * g (x / α) ≤ 0}

/-- Definitional unfolding of `TClassGamma`. -/
theorem tClassGamma_def (γ : ℝ) :
    TClassGamma γ =
      {g : ℝ → ℝ | ContDiffOn ℝ 2 g (Set.Ioi 0) ∧ (∀ x ≥ 0, 0 ≤ g x) ∧
        ∀ x > 0, ∀ α > 0, x ^ 2 * deriv (deriv g) x - γ * g α * g (x / α) ≤ 0} := by rfl

/-- Membership characterization of `TClassGamma`. -/
@[simp]
theorem mem_tClassGamma_iff {γ : ℝ} {g : ℝ → ℝ} :
    g ∈ TClassGamma γ ↔ ContDiffOn ℝ 2 g (Set.Ioi 0) ∧ (∀ x ≥ 0, 0 ≤ g x) ∧
      ∀ x > 0, ∀ α > 0, x ^ 2 * deriv (deriv g) x - γ * g α * g (x / α) ≤ 0 := by rfl

/-- Second-order differential class $\mathcal{T}_\gamma^-$ of $C^2$ nonnegative functions on
`[0, ∞)` satisfying `x^2 g''(x) + γ g(α) g(x / α) ≤ 0` for all `x, α > 0`. -/
def TClassGammaNeg (γ : ℝ) : Set (ℝ → ℝ) :=
  {g : ℝ → ℝ | ContDiffOn ℝ 2 g (Set.Ioi 0) ∧ (∀ x ≥ 0, 0 ≤ g x) ∧
    ∀ x > 0, ∀ α > 0, x ^ 2 * deriv (deriv g) x + γ * g α * g (x / α) ≤ 0}

/-- Definitional unfolding of `TClassGammaNeg`. -/
theorem tClassGammaNeg_def (γ : ℝ) :
    TClassGammaNeg γ =
      {g : ℝ → ℝ | ContDiffOn ℝ 2 g (Set.Ioi 0) ∧ (∀ x ≥ 0, 0 ≤ g x) ∧
        ∀ x > 0, ∀ α > 0, x ^ 2 * deriv (deriv g) x + γ * g α * g (x / α) ≤ 0} := by rfl

/-- Membership characterization of `TClassGammaNeg`. -/
@[simp]
theorem mem_tClassGammaNeg_iff {γ : ℝ} {g : ℝ → ℝ} :
    g ∈ TClassGammaNeg γ ↔ ContDiffOn ℝ 2 g (Set.Ioi 0) ∧ (∀ x ≥ 0, 0 ≤ g x) ∧
      ∀ x > 0, ∀ α > 0, x ^ 2 * deriv (deriv g) x + γ * g α * g (x / α) ≤ 0 := by rfl

/-- Real interval `[0, fDivMax f)` guarded against `fDivMax f = ⊤` totalization. -/
def fDivDomain (f : ℝ → ℝ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < InformationTheory.fDivMax f}

/-- Definitional unfolding of `fDivDomain`. -/
theorem fDivDomain_def (f : ℝ → ℝ) :
    fDivDomain f = {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < InformationTheory.fDivMax f} := by rfl

/-- Membership characterization of `fDivDomain`. -/
@[simp]
theorem mem_fDivDomain_iff {f : ℝ → ℝ} {x : ℝ} :
    x ∈ fDivDomain f ↔ 0 ≤ x ∧ ENNReal.ofReal x < InformationTheory.fDivMax f := by rfl

/-- Admissibility of `(G, f)`: `f` is convex on `[0, ∞)` with
`f 1 = 0`, `G 0 = 0`, and `G` is nondecreasing and nonnegative on `[0, fDivMax f)`. -/
def IsAdmissiblePair (G f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ G 0 = 0 ∧
    MonotoneOn G (fDivDomain f) ∧ ∀ x ∈ fDivDomain f, 0 ≤ G x

/-- Definitional unfolding of `IsAdmissiblePair`. -/
theorem isAdmissiblePair_def (G f : ℝ → ℝ) :
    IsAdmissiblePair G f =
      (ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ G 0 = 0 ∧
        MonotoneOn G (fDivDomain f) ∧ ∀ x ∈ fDivDomain f, 0 ≤ G x) := by rfl

/-- Equivalence characterization of `IsAdmissiblePair`. -/
theorem isAdmissiblePair_iff (G f : ℝ → ℝ) :
    IsAdmissiblePair G f ↔
      ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ G 0 = 0 ∧
        MonotoneOn G (fDivDomain f) ∧ ∀ x ∈ fDivDomain f, 0 ≤ G x := by rfl

/-- Convexity of `f` on `[0, ∞)` for an admissible pair `(G, f)`. -/
theorem IsAdmissiblePair.convexOn {G f : ℝ → ℝ} (h : IsAdmissiblePair G f) :
    ConvexOn ℝ (Set.Ici 0) f := h.1

/-- Normalization `f 1 = 0` for an admissible pair `(G, f)`. -/
theorem IsAdmissiblePair.map_one {G f : ℝ → ℝ} (h : IsAdmissiblePair G f) :
    f 1 = 0 := h.2.1

/-- Normalization `G 0 = 0` for an admissible pair `(G, f)`. -/
theorem IsAdmissiblePair.map_zero {G f : ℝ → ℝ} (h : IsAdmissiblePair G f) :
    G 0 = 0 := h.2.2.1

/-- Monotonicity of `G` on `fDivDomain f` for an admissible pair `(G, f)`. -/
theorem IsAdmissiblePair.monotoneOn {G f : ℝ → ℝ} (h : IsAdmissiblePair G f) :
    MonotoneOn G (fDivDomain f) := h.2.2.2.1

/-- Nonnegativity of `G` on `fDivDomain f` for an admissible pair `(G, f)`. -/
theorem IsAdmissiblePair.nonneg {G f : ℝ → ℝ} (h : IsAdmissiblePair G f)
    {x : ℝ} (hx : x ∈ fDivDomain f) : 0 ≤ G x := h.2.2.2.2 x hx

/-- Variational $(G, f)$-divergence $\mathcal{D}_{G,f}(p \Vert q) = G(D_f(p \Vert q))$ of two
probability mass functions `p, q : PMF α`. -/
noncomputable def variationalGFDiv {α : Type*} [MeasurableSpace α]
    (G f : ℝ → ℝ) (p q : PMF α) : ℝ :=
  G (InformationTheory.fDiv f p.toMeasure q.toMeasure).toReal

/-- Definitional unfolding of `variationalGFDiv`. -/
theorem variationalGFDiv_def {α : Type*} [MeasurableSpace α]
    (G f : ℝ → ℝ) (p q : PMF α) :
    variationalGFDiv G f p q = G (InformationTheory.fDiv f p.toMeasure q.toMeasure).toReal := by rfl

private lemma condLawPMF_sum {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (x : α) (hx : P (X ⁻¹' {x}) ≠ 0) :
    ∑ y : β, P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) * (P (X ⁻¹' {x}))⁻¹ = 1 := by
  classical
  have hpart : (∑ y : β, P (X ⁻¹' {x} ∩ Y ⁻¹' {y})) = P (X ⁻¹' {x}) := by
    rw [← measure_biUnion_finset
      (fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (by
        have hy₁ : Y ω = y₁ := h₁.2
        have hy₂ : Y ω = y₂ := h₂.2
        exact hy₁.symm.trans hy₂))
      (fun y _ ↦ (hX (measurableSet_singleton x)).inter (hY (measurableSet_singleton y)))]
    congr 1
    ext ω
    simp
  rw [← Finset.sum_mul, hpart, ENNReal.mul_inv_cancel hx (measure_ne_top P _)]

/-- Conditional probability mass function $p_{Y \mid X = x}$ on a finite alphabet `β` when
`P (X ⁻¹' {x}) ≠ 0`. -/
noncomputable def condLawPMF {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (x : α) (hx : P (X ⁻¹' {x}) ≠ 0) : PMF β :=
  PMF.ofFintype (fun y ↦ P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) * (P (X ⁻¹' {x}))⁻¹)
    (condLawPMF_sum P X Y hX hY x hx)

/-- Pointwise evaluation of `condLawPMF`. -/
@[simp]
theorem condLawPMF_apply {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (x : α) (hx : P (X ⁻¹' {x}) ≠ 0) (y : β) :
    condLawPMF P X Y hX hY x hx y = P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) * (P (X ⁻¹' {x}))⁻¹ := by rfl

/-- Variational $(G, f)$-mutual information $I_{G,f}(X; Y) = \inf_{q_Y} \sum_x p_X(x)
\mathcal{D}_{G,f}(p_{Y \mid X=x} \Vert q_Y)$, minimized over output distributions `q_Y : PMF β`
dominating the marginal of `Y`. -/
noncomputable def variationalGFInfo {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (G f : ℝ → ℝ) (P : Measure Ω)
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    [IsFiniteMeasure P] : ℝ :=
  sInf {v : ℝ | ∃ q : PMF β, (∀ y : β, P (Y ⁻¹' {y}) ≠ 0 → q y ≠ 0) ∧
    v = ∑ x : α, if hx : P (X ⁻¹' {x}) = 0 then 0 else
      (P (X ⁻¹' {x})).toReal * variationalGFDiv G f (condLawPMF P X Y hX hY x hx) q}

/-- Definitional unfolding of `variationalGFInfo`. -/
theorem variationalGFInfo_def {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (G f : ℝ → ℝ) (P : Measure Ω)
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    [IsFiniteMeasure P] :
    variationalGFInfo G f P X Y hX hY =
      sInf {v : ℝ | ∃ q : PMF β, (∀ y : β, P (Y ⁻¹' {y}) ≠ 0 → q y ≠ 0) ∧
        v = ∑ x : α, if hx : P (X ⁻¹' {x}) = 0 then 0 else
          (P (X ⁻¹' {x})).toReal * variationalGFDiv G f (condLawPMF P X Y hX hY x hx) q} := by
  rfl

/-- Divergence-subadditivity of an admissible pair `(G, f)`: for all
finite-alphabet distributions `qY ≪ rY` and `qZ ≪ rZ`,
`variationalGFDiv G f (qY.prod qZ) (rY.prod rZ) ≤ variationalGFDiv G f qY rY +
  variationalGFDiv G f qZ rZ`. -/
def IsDivergenceSubadditive (G f : ℝ → ℝ) : Prop :=
  IsAdmissiblePair G f ∧
    ∀ {α β : Type u} [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSpace β]
      [MeasurableSingletonClass α] [MeasurableSingletonClass β]
      (qY rY : PMF α) (qZ rZ : PMF β),
      (∀ y, rY y = 0 → qY y = 0) → (∀ z, rZ z = 0 → qZ z = 0) →
        variationalGFDiv G f (qY.prod qZ) (rY.prod rZ) ≤
          variationalGFDiv G f qY rY + variationalGFDiv G f qZ rZ

/-- Definitional unfolding of `IsDivergenceSubadditive`. -/
theorem isDivergenceSubadditive_def (G f : ℝ → ℝ) :
    IsDivergenceSubadditive.{u} G f =
      (IsAdmissiblePair G f ∧
        ∀ {α β : Type u} [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSpace β]
          [MeasurableSingletonClass α] [MeasurableSingletonClass β]
          (qY rY : PMF α) (qZ rZ : PMF β),
          (∀ y, rY y = 0 → qY y = 0) → (∀ z, rZ z = 0 → qZ z = 0) →
            variationalGFDiv G f (qY.prod qZ) (rY.prod rZ) ≤
              variationalGFDiv G f qY rY + variationalGFDiv G f qZ rZ) := by rfl

/-- Equivalence characterization of `IsDivergenceSubadditive`. -/
theorem isDivergenceSubadditive_iff (G f : ℝ → ℝ) :
    IsDivergenceSubadditive.{u} G f ↔
      IsAdmissiblePair G f ∧
        ∀ {α β : Type u} [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSpace β]
          [MeasurableSingletonClass α] [MeasurableSingletonClass β]
          (qY rY : PMF α) (qZ rZ : PMF β),
          (∀ y, rY y = 0 → qY y = 0) → (∀ z, rZ z = 0 → qZ z = 0) →
            variationalGFDiv G f (qY.prod qZ) (rY.prod rZ) ≤
              variationalGFDiv G f qY rY + variationalGFDiv G f qZ rZ := by rfl

/-- Admissibility extracted from `IsDivergenceSubadditive`. -/
theorem IsDivergenceSubadditive.isAdmissiblePair {G f : ℝ → ℝ}
    (h : IsDivergenceSubadditive.{u} G f) : IsAdmissiblePair G f := h.1

/-- Product divergence subadditivity inequality extracted from `IsDivergenceSubadditive`. -/
theorem IsDivergenceSubadditive.le {G f : ℝ → ℝ} (h : IsDivergenceSubadditive.{u} G f)
    {α β : Type u} [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (qY rY : PMF α) (qZ rZ : PMF β)
    (hY : ∀ y, rY y = 0 → qY y = 0) (hZ : ∀ z, rZ z = 0 → qZ z = 0) :
    variationalGFDiv G f (qY.prod qZ) (rY.prod rZ) ≤
      variationalGFDiv G f qY rY + variationalGFDiv G f qZ rZ :=
  h.2 qY rY qZ rZ hY hZ

/-- Information-subadditivity of an admissible pair `(G, f)`: for all
finite-alphabet random variables `Y → X → Z`,
`I_{G,f}(X; Y, Z) ≤ I_{G,f}(X; Y) + I_{G,f}(X; Z)`. -/
def IsInfoSubadditive (G f : ℝ → ℝ) : Prop :=
  IsAdmissiblePair G f ∧
    ∀ {Ω α β γ : Type u} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
      [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
      [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
      (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z),
      IsMarkovChain P Y X Z →
        variationalGFInfo G f P X (fun ω ↦ (Y ω, Z ω)) hX (hY.prodMk hZ) ≤
          variationalGFInfo G f P X Y hX hY + variationalGFInfo G f P X Z hX hZ

/-- Definitional unfolding of `IsInfoSubadditive`. -/
theorem isInfoSubadditive_def (G f : ℝ → ℝ) :
    IsInfoSubadditive.{u} G f =
      (IsAdmissiblePair G f ∧
        ∀ {Ω α β γ : Type u} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
          [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
          [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
          (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
          (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z),
          IsMarkovChain P Y X Z →
            variationalGFInfo G f P X (fun ω ↦ (Y ω, Z ω)) hX (hY.prodMk hZ) ≤
              variationalGFInfo G f P X Y hX hY + variationalGFInfo G f P X Z hX hZ) := by rfl

/-- Equivalence characterization of `IsInfoSubadditive`. -/
theorem isInfoSubadditive_iff (G f : ℝ → ℝ) :
    IsInfoSubadditive.{u} G f ↔
      IsAdmissiblePair G f ∧
        ∀ {Ω α β γ : Type u} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
          [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
          [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
          (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
          (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z),
          IsMarkovChain P Y X Z →
            variationalGFInfo G f P X (fun ω ↦ (Y ω, Z ω)) hX (hY.prodMk hZ) ≤
              variationalGFInfo G f P X Y hX hY + variationalGFInfo G f P X Z hX hZ := by rfl

/-- Admissibility extracted from `IsInfoSubadditive`. -/
theorem IsInfoSubadditive.isAdmissiblePair {G f : ℝ → ℝ}
    (h : IsInfoSubadditive.{u} G f) : IsAdmissiblePair G f := h.1

/-- Information subadditivity inequality extracted from `IsInfoSubadditive`. -/
theorem IsInfoSubadditive.le {G f : ℝ → ℝ} (h : IsInfoSubadditive.{u} G f)
    {Ω α β γ : Type u} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hmk : IsMarkovChain P Y X Z) :
    variationalGFInfo G f P X (fun ω ↦ (Y ω, Z ω)) hX (hY.prodMk hZ) ≤
      variationalGFInfo G f P X Y hX hY + variationalGFInfo G f P X Z hX hZ :=
  h.2 P X Y Z hX hY hZ hmk

end SubadditivityAndVariational

section FinitePMFAPI

/-- Product `PMF.prod p q` corresponds under `PMF.toMeasure` to the product measure
`p.toMeasure.prod q.toMeasure`. -/
theorem toMeasure_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [Countable α] [Countable β]
    (p : PMF α) (q : PMF β) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [PMF.toMeasure_apply_singleton (p.prod q) z (measurableSet_singleton z), PMF.prod_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton p z.1 (measurableSet_singleton z.1),
    PMF.toMeasure_apply_singleton q z.2 (measurableSet_singleton z.2)]

/-- For `f` convex on `[0, ∞)`, `fDivAtZero f ≤ (f 0 : EReal)`. -/
theorem fDivAtZero_le_of_convexOn_Ici {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) :
    InformationTheory.fDivAtZero f ≤ (f 0 : EReal) := by
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f := hf.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have ht := InformationTheory.tendsto_fDivAtZero hf_ioi
  have hc : Continuous (fun t : ℝ ↦ (1 - t) * f 0 + t * f 1) := by fun_prop
  have ht_rhs : Tendsto (fun t : ℝ ↦ (((1 - t) * f 0 + t * f 1 : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (((1 - (0 : ℝ)) * f 0 + 0 * f 1 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      ((hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
  rw [show (1 - (0 : ℝ)) * f 0 + 0 * f 1 = f 0 by ring] at ht_rhs
  refine le_of_tendsto_of_tendsto ht ht_rhs (eventually_nhdsWithin_iff.mpr ?_)
  refine Eventually.mono (Iio_mem_nhds zero_lt_one) fun t ht1 ht0 ↦ EReal.coe_le_coe_iff.mpr ?_
  have h := hf.2 (by simp : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
    (sub_nonneg.mpr (le_of_lt ht1)) (le_of_lt ht0) (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  linarith

/-- For `f` convex on `[0, ∞)`, the right-hand limit `fDivAtZero f` is finite (`≠ ⊤` and
`≠ ⊥`). -/
theorem fDivAtZero_ne_top_of_convexOn_Ici {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) :
    InformationTheory.fDivAtZero f ≠ ⊤ := by
  intro htop
  have hle := fDivAtZero_le_of_convexOn_Ici hf
  rw [htop] at hle
  simp at hle

/-- On a finite measurable singleton space, if `fDivMax f = 0` and `f` is convex on `(0, ∞)` with
`f 1 = 0`, then `fDiv f μ ν = 0` whenever `μ ≪ ν`. -/
theorem fDiv_eq_zero_of_fDivMax_eq_zero {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (h0 : InformationTheory.fDivMax f = 0)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    InformationTheory.fDiv f μ ν = 0 :=
  le_antisymm ((InformationTheory.fDiv_le_fDivMax hf hf1 hμν).trans_eq h0) zero_le

/-- Helper converting pointwise `q x = 0 → p x = 0` for `PMF`s on a finite discrete space into
`p.toMeasure ≪ q.toMeasure`. -/
theorem pmf_absolutelyContinuous_of_zero {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hpq : ∀ x : α, q x = 0 → p x = 0) :
    p.toMeasure ≪ q.toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hqx : q.toMeasure {x} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
  rw [PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)] at hqx
  rw [PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)]
  exact hpq x hqx

/-- On a finite measurable singleton space, `fDiv f p.toMeasure q.toMeasure < ⊤` whenever `f` is
convex on `[0, ∞)` with `f 1 = 0` and `∀ x, q x = 0 → p x = 0`. -/
theorem fDiv_PMF_lt_top_of_convexOn_Ici {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {p q : PMF α} (hpq : ∀ x : α, q x = 0 → p x = 0) :
    InformationTheory.fDiv f p.toMeasure q.toMeasure < ⊤ := by
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f := hf.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hac := pmf_absolutelyContinuous_of_zero hpq
  by_cases h0 : InformationTheory.fDivMax f = 0
  · rw [fDiv_eq_zero_of_fDivMax_eq_zero hf_ioi hf1 h0 hac]
    exact ENNReal.zero_lt_top
  · exact (InformationTheory.fDiv_lt_fDivMax_of_pos hf_ioi hf1
      (fDivAtZero_ne_top_of_convexOn_Ici hf) (pos_iff_ne_zero.mpr h0) hac).trans_le le_top

/-- Whenever `0 < fDivMax f`, `0 ∈ fDivDomain f`. -/
theorem zero_mem_fDivDomain_of_pos {f : ℝ → ℝ} (hpos : 0 < InformationTheory.fDivMax f) :
    0 ∈ fDivDomain f := by
  simpa [fDivDomain_def] using hpos

/-- For `f` convex on `[0, ∞)` with `f 1 = 0` and `0 < fDivMax f`,
`(fDiv f p.toMeasure q.toMeasure).toReal ∈ fDivDomain f` whenever `∀ x, q x = 0 → p x = 0`. -/
theorem toReal_fDiv_PMF_mem_fDivDomain {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hpos : 0 < InformationTheory.fDivMax f) {p q : PMF α} (hpq : ∀ x : α, q x = 0 → p x = 0) :
    (InformationTheory.fDiv f p.toMeasure q.toMeasure).toReal ∈ fDivDomain f := by
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f := hf.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hlt := InformationTheory.fDiv_lt_fDivMax_of_pos hf_ioi hf1
    (fDivAtZero_ne_top_of_convexOn_Ici hf) hpos (pmf_absolutelyContinuous_of_zero hpq)
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [ENNReal.ofReal_toReal (ne_top_of_lt hlt)]
  exact hlt

/-- Finite-alphabet summation formula for `fDiv` of any `f` convex on `[0, ∞)` with `f 1 = 0`,
evaluated at `0` using the right-hand limit `(fDivAtZero f).toReal` (no continuity at `0`
required). -/
theorem fDiv_PMF_eq_ofReal_sum_atZero {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (p q : PMF α) (hpq : ∀ x : α, q x = 0 → p x = 0) :
    (InformationTheory.fDiv f p.toMeasure q.toMeasure).toReal =
      ∑ x : α, if q x = 0 then 0 else
        if p x = 0 then (q x).toReal * (InformationTheory.fDivAtZero f).toReal
        else (q x).toReal * f ((p x).toReal / (q x).toReal) := by
  classical
  set f₀ : ℝ := (InformationTheory.fDivAtZero f).toReal
  let fExt : ℝ → ℝ := fun t ↦ if t = 0 then f₀ else f t
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f := hf.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hf₀_ne_top := fDivAtZero_ne_top_of_convexOn_Ici hf
  have hf₀_ne_bot := InformationTheory.fDivAtZero_ne_bot hf_ioi
  have hf₀_eq : InformationTheory.fDivAtZero f = (f₀ : EReal) :=
    (EReal.coe_toReal hf₀_ne_top hf₀_ne_bot).symm
  have ht0_f : Tendsto f (𝓝[>] 0) (𝓝 f₀) :=
    EReal.tendsto_coe.mp (hf₀_eq ▸ InformationTheory.tendsto_fDivAtZero hf_ioi)
  have hfExt_cvx : ConvexOn ℝ (Set.Ioi 0) fExt := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hy0 : y ≠ 0 := ne_of_gt hy
    have hxy0 : a * x + b * y ≠ 0 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]; exact hy0
      · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb (le_of_lt hy)))
    simp only [smul_eq_mul, fExt, ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hy0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hxy0]
    exact hf.2 (Set.Ioi_subset_Ici le_rfl hx) (Set.Ioi_subset_Ici le_rfl hy) ha hb hab
  have hfExt_1 : fExt 1 = 0 := by simp [fExt, hf1]
  have hfExt_cont0 : ContinuousWithinAt fExt (Set.Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hdist⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht0_f ε hε
    refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa [fExt, dist_self] using hε
    · simp only [fExt, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt ht_pos), ↓reduceIte]
      exact hdist ht_pos htd
  have hfDiv_eq : InformationTheory.fDiv f p.toMeasure q.toMeasure =
      InformationTheory.fDiv fExt p.toMeasure q.toMeasure := by
    have hac := pmf_absolutelyContinuous_of_zero hpq
    rw [InformationTheory.fDiv_of_ac f hac, InformationTheory.fDiv_of_ac fExt hac]
    have hsub_eq : InformationTheory.fDivSubgrad f = InformationTheory.fDivSubgrad fExt := by
      rw [InformationTheory.fDivSubgrad_def, InformationTheory.fDivSubgrad_def]
      congr 1
      refine Set.image_congr fun t ht ↦ ?_
      have ht0 : t ≠ 0 := ne_of_gt ht.1
      simp [fExt, ht0, hf1]
    refine lintegral_congr fun x ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := (p.toMeasure.rnDeriv q.toMeasure x))) with
      hr0 | hr_pos
    · rw [← hr0, InformationTheory.fDivIntegrand_def, InformationTheory.fDivIntegrand_def,
        InformationTheory.fDivShifted_of_nonpos _ _ le_rfl,
        InformationTheory.fDivShifted_of_nonpos _ _ le_rfl, hsub_eq]
      exact iSup_congr fun s ↦ by simp [fExt, ne_of_gt s.2.1]
    · rw [InformationTheory.fDivIntegrand_def, InformationTheory.fDivIntegrand_def,
        InformationTheory.fDivShifted_of_pos _ _ hr_pos,
        InformationTheory.fDivShifted_of_pos _ _ hr_pos, hsub_eq]
      simp [fExt, ne_of_gt hr_pos]
  rw [hfDiv_eq, InformationTheory.fDiv_PMF_eq_ofReal_sum hfExt_cvx hfExt_1 hfExt_cont0 p q hpq]
  have hsum_eq :
      (∑ x : α, if q x = 0 then 0 else (q x).toReal * fExt ((p x).toReal / (q x).toReal)) =
      ∑ x : α, if q x = 0 then 0 else
        if p x = 0 then (q x).toReal * f₀ else (q x).toReal * f ((p x).toReal / (q x).toReal) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hqx hpx
    · rfl
    · simp [fExt, hpx]
    · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      simp [fExt, (div_pos hp_pos hq_pos).ne']
  have hsum_nn : 0 ≤ ∑ x : α, if q x = 0 then 0 else
      (q x).toReal * fExt ((p x).toReal / (q x).toReal) := by
    set a := InformationTheory.fDivSubgrad fExt
    have ha : ∀ t > 0, a * (t - 1) ≤ fExt t :=
      fun t ht ↦ InformationTheory.fDivSubgrad_spec hfExt_cvx hfExt_1 ht
    have h0_nn : 0 ≤ fExt 0 + a := by
      have hc : ContinuousAt (fun t : ℝ ↦ a * (t - 1)) 0 := by fun_prop
      have ht0 : Tendsto fExt (𝓝[>] 0) (𝓝 (fExt 0)) :=
        hfExt_cont0.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have htend : Tendsto (fun t : ℝ ↦ fExt t - a * (t - 1)) (𝓝[>] 0) (𝓝 (fExt 0 + a)) := by
        simpa using ht0.sub (hc.tendsto.mono_left nhdsWithin_le_nhds)
      exact ge_of_tendsto htend
        (eventually_nhdsWithin_of_forall fun t ht ↦ sub_nonneg.mpr (ha t ht))
    have hdiff_nn : 0 ≤ ∑ x : α, if q x = 0 then 0 else
        (q x).toReal * (fExt ((p x).toReal / (q x).toReal) -
          a * ((p x).toReal / (q x).toReal - 1)) := by
      refine Finset.sum_nonneg fun x _ ↦ ?_
      split_ifs with hqx
      · exact le_rfl
      · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        by_cases hpx : p x = 0
        · rw [hpx, ENNReal.toReal_zero, zero_div]
          simpa using mul_nonneg hq_pos.le h0_nn
        · have hr_pos : 0 < (p x).toReal / (q x).toReal :=
            div_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x)) hq_pos
          exact mul_nonneg hq_pos.le (sub_nonneg.mpr (ha _ hr_pos))
    have hshift :
        (∑ x : α, if q x = 0 then 0 else (q x).toReal * (fExt ((p x).toReal / (q x).toReal) -
          a * ((p x).toReal / (q x).toReal - 1))) =
        ∑ x : α, if q x = 0 then 0 else (q x).toReal * fExt ((p x).toReal / (q x).toReal) := by
      have hterm : ∀ x : α,
          (if q x = 0 then 0 else (q x).toReal * (fExt ((p x).toReal / (q x).toReal) -
            a * ((p x).toReal / (q x).toReal - 1))) =
          (if q x = 0 then 0 else (q x).toReal * fExt ((p x).toReal / (q x).toReal)) -
            a * ((p x).toReal - (q x).toReal) := by
        intro x
        split_ifs with hqx
        · simp [hqx, hpq x hqx]
        · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
          field_simp [hq_pos.ne']
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, p.sum_toReal_eq_one, q.sum_toReal_eq_one, sub_self, mul_zero,
        sub_zero]
    linarith
  rw [ENNReal.toReal_ofReal hsum_nn, hsum_eq]

/-- For an admissible pair `(G, f)` and `q x = 0 → p x = 0`, `variationalGFDiv G f p q ≥ 0`. -/
theorem variationalGFDiv_nonneg {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {G f : ℝ → ℝ} (hGf : IsAdmissiblePair G f)
    {p q : PMF α} (hpq : ∀ x : α, q x = 0 → p x = 0) :
    0 ≤ variationalGFDiv G f p q := by
  rw [variationalGFDiv_def]
  by_cases h0 : InformationTheory.fDivMax f = 0
  · have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f :=
      hGf.convexOn.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
    rw [fDiv_eq_zero_of_fDivMax_eq_zero hf_ioi hGf.map_one h0
        (pmf_absolutelyContinuous_of_zero hpq),
      ENNReal.toReal_zero, hGf.map_zero]
  · exact hGf.nonneg (toReal_fDiv_PMF_mem_fDivDomain hGf.convexOn hGf.map_one
      (pos_iff_ne_zero.mpr h0) hpq)

/-- Monotonicity of `variationalGFDiv` in `fDiv` for an admissible pair `(G, f)`. -/
theorem variationalGFDiv_mono {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {G f : ℝ → ℝ} (hGf : IsAdmissiblePair G f)
    {p₁ q₁ : PMF α} {p₂ q₂ : PMF β}
    (hpq₁ : ∀ x, q₁ x = 0 → p₁ x = 0) (hpq₂ : ∀ y, q₂ y = 0 → p₂ y = 0)
    (hle : InformationTheory.fDiv f p₁.toMeasure q₁.toMeasure ≤
      InformationTheory.fDiv f p₂.toMeasure q₂.toMeasure) :
    variationalGFDiv G f p₁ q₁ ≤ variationalGFDiv G f p₂ q₂ := by
  rw [variationalGFDiv_def, variationalGFDiv_def]
  by_cases h0 : InformationTheory.fDivMax f = 0
  · have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f :=
      hGf.convexOn.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
    rw [fDiv_eq_zero_of_fDivMax_eq_zero hf_ioi hGf.map_one h0
        (pmf_absolutelyContinuous_of_zero hpq₁),
      fDiv_eq_zero_of_fDivMax_eq_zero hf_ioi hGf.map_one h0
        (pmf_absolutelyContinuous_of_zero hpq₂)]
  · have hpos : 0 < InformationTheory.fDivMax f := pos_iff_ne_zero.mpr h0
    refine hGf.monotoneOn
      (toReal_fDiv_PMF_mem_fDivDomain hGf.convexOn hGf.map_one hpos hpq₁)
      (toReal_fDiv_PMF_mem_fDivDomain hGf.convexOn hGf.map_one hpos hpq₂) ?_
    exact ENNReal.toReal_mono
      (fDiv_PMF_lt_top_of_convexOn_Ici hGf.convexOn hGf.map_one hpq₂).ne hle

/-- Upper bound on `variationalGFInfo`: evaluating the objective at any dominating output
distribution `q : PMF β` gives an upper bound on `variationalGFInfo G f P X Y hX hY`. -/
theorem variationalGFInfo_le_sum {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {G f : ℝ → ℝ} (hGf : IsAdmissiblePair G f)
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (q : PMF β) (hq : ∀ y : β, P (Y ⁻¹' {y}) ≠ 0 → q y ≠ 0) :
    variationalGFInfo G f P X Y hX hY ≤
      ∑ x : α, if hx : P (X ⁻¹' {x}) = 0 then 0 else
        (P (X ⁻¹' {x})).toReal * variationalGFDiv G f (condLawPMF P X Y hX hY x hx) q := by
  rw [variationalGFInfo_def]
  refine csInf_le ?_ ⟨q, hq, rfl⟩
  refine ⟨0, ?_⟩
  rintro v ⟨q', hq', rfl⟩
  refine Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs with hx
  · exact le_rfl
  · refine mul_nonneg ENNReal.toReal_nonneg (variationalGFDiv_nonneg hGf fun y hy ↦ ?_)
    have hpy : P (Y ⁻¹' {y}) = 0 := by
      by_contra hne
      exact (hq' y hne) hy
    have hinter : P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0 :=
      measure_mono_null Set.inter_subset_right hpy
    simp [condLawPMF_apply, hinter]

/-- Nonnegativity of `variationalGFInfo` for any admissible pair `(G, f)`. -/
theorem variationalGFInfo_nonneg {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {G f : ℝ → ℝ} (hGf : IsAdmissiblePair G f)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y) :
    0 ≤ variationalGFInfo G f P X Y hX hY := by
  rw [variationalGFInfo_def]
  have hne : {v : ℝ | ∃ q : PMF β, (∀ y : β, P (Y ⁻¹' {y}) ≠ 0 → q y ≠ 0) ∧
      v = ∑ x : α, if hx : P (X ⁻¹' {x}) = 0 then 0 else
        (P (X ⁻¹' {x})).toReal *
          variationalGFDiv G f (condLawPMF P X Y hX hY x hx) q}.Nonempty := by
    let q₀ : PMF β := (P.map Y).toPMF
    refine ⟨_, ⟨q₀, fun y hy ↦ ?_, rfl⟩⟩
    rwa [Measure.toPMF_apply, Measure.map_apply hY (measurableSet_singleton y)]
  refine le_csInf hne ?_
  rintro v ⟨q', hq', rfl⟩
  refine Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs with hx
  · exact le_rfl
  · refine mul_nonneg ENNReal.toReal_nonneg (variationalGFDiv_nonneg hGf fun y hy ↦ ?_)
    have hpy : P (Y ⁻¹' {y}) = 0 := by
      by_contra hne'
      exact (hq' y hne') hy
    have hinter : P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0 :=
      measure_mono_null Set.inter_subset_right hpy
    simp [condLawPMF_apply, hinter]

/-- Given `ε > 0`, there exists a dominating output distribution `q : PMF β` within `ε` of
`variationalGFInfo G f P X Y hX hY`. -/
theorem exists_lt_of_variationalGFInfo_lt {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {G f : ℝ → ℝ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : PMF β, (∀ y : β, P (Y ⁻¹' {y}) ≠ 0 → q y ≠ 0) ∧
      (∑ x : α, if hx : P (X ⁻¹' {x}) = 0 then 0 else
        (P (X ⁻¹' {x})).toReal * variationalGFDiv G f (condLawPMF P X Y hX hY x hx) q) <
        variationalGFInfo G f P X Y hX hY + ε := by
  let q₀ : PMF β := (P.map Y).toPMF
  have hne : {v : ℝ | ∃ q : PMF β, (∀ y : β, P (Y ⁻¹' {y}) ≠ 0 → q y ≠ 0) ∧
      v = ∑ x : α, if hx : P (X ⁻¹' {x}) = 0 then 0 else
        (P (X ⁻¹' {x})).toReal *
          variationalGFDiv G f (condLawPMF P X Y hX hY x hx) q}.Nonempty := by
    refine ⟨_, ⟨q₀, fun y hy ↦ ?_, rfl⟩⟩
    rwa [Measure.toPMF_apply, Measure.map_apply hY (measurableSet_singleton y)]
  obtain ⟨v, ⟨q, hq, rfl⟩, hv⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (variationalGFInfo G f P X Y hX hY) hε)
  exact ⟨q, hq, hv⟩

end FinitePMFAPI

end Papers.arxiv_2610_21231
