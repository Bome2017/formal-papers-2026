module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Simnacher, Georg Keilbar, Benjamin
   König, Christoph Lippert, Sonja Greven, "Embedded Conditional Independence Tests for Large
   Language Model Generated Text with an Application to German Parliament Speeches",
   arXiv:2609.00946 (v1), https://arxiv.org/abs/2609.00946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00946.Disintegration
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Disintegration of Conditional Mean Independence

Disintegration lemmas for conditional mean independence `𝔼[B | A, C, W] = 𝔼[B | C, W]` under a
regular conditional distribution `κ : Kernel 𝒲 E` given an arbitrary `(𝒲, 𝒢)`-valued random
variable `W`, using the jointly measurable martingale-limit conditional expectation version from
`Papers.arxiv_2609_00946.Disintegration`.

## Main declarations

* `Papers.arxiv_2609_00946.CondExpProjMeanNullSet`,
  `Papers.arxiv_2609_00946.CondExpMeanNullSet`,
  `Papers.arxiv_2609_00946.CondExpMeanSampleNullSet`: conditional mean independence null classes
  on product and sample spaces.
* `Papers.arxiv_2609_00946.measurableSet_condExpMeanNullSet`,
  `Papers.arxiv_2609_00946.disintMeanNull`: measurability and disintegration equivalence for
  vector-valued variables in `EuclideanSpace ℝ (Fin d)` (Lemma 18).
* `Papers.arxiv_2609_00946.measurableSet_condExpMeanSampleNullSet`,
  `Papers.arxiv_2609_00946.disintMeanNull_sample`: sample-level specializations on
  `Fin n → E_A × EuclideanSpace ℝ (Fin K) × E_C`.

## Source correspondence

* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Lemma 18 (`\label{lem:disint-mean}`, L1106-1162):
  disintegration of conditional mean independence.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2609_00946

section MeanDisintegration

/-- Null class of probability measures `μ` on `E` under which the `F`-valued integrable variable
`pB` has equal conditional expectations given `(pA, pC)` and given `pC`. -/
def CondExpProjMeanNullSet {E E_A E_C F : Type*} [MeasurableSpace E]
    [mA : MeasurableSpace E_A] [mC : MeasurableSpace E_C]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (pA : E → E_A) (pB : E → F) (pC : E → E_C) : Set (Measure E) :=
  {μ | IsProbabilityMeasure μ ∧ Integrable pB μ ∧
    μ[pB | mA.comap pA ⊔ mC.comap pC] =ᵐ[μ] μ[pB | mC.comap pC]}

@[simp]
theorem mem_condExpProjMeanNullSet_iff {E E_A E_C F : Type*} [MeasurableSpace E]
    [mA : MeasurableSpace E_A] [mC : MeasurableSpace E_C]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {pA : E → E_A} {pB : E → F} {pC : E → E_C} {μ : Measure E} :
    μ ∈ CondExpProjMeanNullSet pA pB pC ↔
      IsProbabilityMeasure μ ∧ Integrable pB μ ∧
        μ[pB | mA.comap pA ⊔ mC.comap pC] =ᵐ[μ] μ[pB | mC.comap pC] :=
  Iff.rfl

/-- Null class $\mathcal{P}_0^{\mathrm{mean}}$ on $E_A \times E_B \times E_C$ with vector-valued
projection `evalB : E_B → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def CondExpMeanNullSet (E_A E_B E_C : Type*) (d : ℕ)
    [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C]
    (evalB : E_B → EuclideanSpace ℝ (Fin d)) : Set (Measure (E_A × E_B × E_C)) :=
  CondExpProjMeanNullSet Prod.fst (fun v : E_A × E_B × E_C ↦ evalB v.2.1)
    (fun v : E_A × E_B × E_C ↦ v.2.2)

@[simp]
theorem mem_condExpMeanNullSet_iff {E_A E_B E_C : Type*} {d : ℕ}
    [mA : MeasurableSpace E_A] [MeasurableSpace E_B] [mC : MeasurableSpace E_C]
    {evalB : E_B → EuclideanSpace ℝ (Fin d)} {μ : Measure (E_A × E_B × E_C)} :
    μ ∈ CondExpMeanNullSet E_A E_B E_C d evalB ↔
      IsProbabilityMeasure μ ∧ Integrable (fun v : E_A × E_B × E_C ↦ evalB v.2.1) μ ∧
        μ[fun v : E_A × E_B × E_C ↦ evalB v.2.1 |
            mA.comap Prod.fst ⊔ mC.comap fun v : E_A × E_B × E_C ↦ v.2.2] =ᵐ[μ]
          μ[fun v : E_A × E_B × E_C ↦ evalB v.2.1 |
            mC.comap fun v : E_A × E_B × E_C ↦ v.2.2] :=
  Iff.rfl

/-- Sample-level mean null class requiring integrability and conditional mean equality across all
`n` coordinates `i : Fin n` of a sample space `Fin n → (E_A × F × E_C)`. -/
def CondExpMeanSampleNullSet (n : ℕ) (E_A F E_C : Type*)
    [mA : MeasurableSpace E_A] [MeasurableSpace F] [mC : MeasurableSpace E_C]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Set (Measure (Fin n → E_A × F × E_C)) :=
  {μ | IsProbabilityMeasure μ ∧
    (∀ i : Fin n, Integrable (fun s : Fin n → E_A × F × E_C ↦ (s i).2.1) μ) ∧
    (∀ i : Fin n,
      μ[fun s : Fin n → E_A × F × E_C ↦ (s i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → E_A)).comap (fun s i ↦ (s i).1) ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun s i ↦ (s i).2.2)]
        =ᵐ[μ]
      μ[fun s : Fin n → E_A × F × E_C ↦ (s i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun s i ↦ (s i).2.2)])}

@[simp]
theorem mem_condExpMeanSampleNullSet_iff {n : ℕ} {E_A F E_C : Type*}
    [mA : MeasurableSpace E_A] [MeasurableSpace F] [mC : MeasurableSpace E_C]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (Fin n → E_A × F × E_C)} :
    μ ∈ CondExpMeanSampleNullSet n E_A F E_C ↔
      IsProbabilityMeasure μ ∧
      (∀ i : Fin n, Integrable (fun s : Fin n → E_A × F × E_C ↦ (s i).2.1) μ) ∧
      (∀ i : Fin n,
        μ[fun s : Fin n → E_A × F × E_C ↦ (s i).2.1 |
            (MeasurableSpace.pi : MeasurableSpace (Fin n → E_A)).comap (fun s i ↦ (s i).1) ⊔
              (MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun s i ↦ (s i).2.2)]
          =ᵐ[μ]
        μ[fun s : Fin n → E_A × F × E_C ↦ (s i).2.1 |
            (MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun s i ↦ (s i).2.2)]) :=
  Iff.rfl

private noncomputable def condExpMeanDiffSet {𝒲 E E_A E_C : Type*} [MeasurableSpace 𝒲]
    [MeasurableSpace E] [MeasurableSpace E_A] [MeasurableSpace E_C]
    [MeasurableSpace.CountablyGenerated E_A] [MeasurableSpace.CountablyGenerated E_C]
    (κ : Kernel 𝒲 E) (pA : E → E_A) (pB : E → ℝ) (pC : E → E_C) : Set (𝒲 × E) :=
  let pAC : E → E_A × E_C := fun e ↦ (pA e, pC e)
  {p | Function.uncurry (condExpKernelVersion κ pAC pB) (p.1, pAC p.2) ≠
    Function.uncurry (condExpKernelVersion κ pC pB) (p.1, pC p.2)}

private lemma measurableSet_condExpMeanDiffSet
    {𝒲 E E_A E_C : Type*} [MeasurableSpace 𝒲] [MeasurableSpace E]
    [MeasurableSpace E_A] [MeasurableSpace E_C]
    [MeasurableSpace.CountablyGenerated E_A] [MeasurableSpace.CountablyGenerated E_C]
    (κ : Kernel 𝒲 E) {pA : E → E_A} {pB : E → ℝ} {pC : E → E_C}
    (hpA : Measurable pA) (hpB : Measurable pB) (hpC : Measurable pC) :
    MeasurableSet (condExpMeanDiffSet κ pA pB pC) := by
  let pAC : E → E_A × E_C := fun e ↦ (pA e, pC e)
  have hpAC : Measurable pAC := hpA.prodMk hpC
  have hL : Measurable fun p : 𝒲 × E ↦
      Function.uncurry (condExpKernelVersion κ pAC pB) (p.1, pAC p.2) :=
    (measurable_uncurry_condExpKernelVersion κ hpAC hpB).comp
      (measurable_fst.prodMk (hpAC.comp measurable_snd))
  have hR : Measurable fun p : 𝒲 × E ↦
      Function.uncurry (condExpKernelVersion κ pC pB) (p.1, pC p.2) :=
    (measurable_uncurry_condExpKernelVersion κ hpC hpB).comp
      (measurable_fst.prodMk (hpC.comp measurable_snd))
  exact (measurableSet_eq_fun hL hR).compl

private lemma mem_condExpProjMeanNullSet_iff_condExpMeanDiffSet
    {𝒲 E E_A E_C : Type*} [MeasurableSpace 𝒲] [MeasurableSpace E]
    [mA : MeasurableSpace E_A] [mC : MeasurableSpace E_C]
    [MeasurableSpace.CountablyGenerated E_A] [MeasurableSpace.CountablyGenerated E_C]
    (κ : Kernel 𝒲 E) [IsMarkovKernel κ] {pA : E → E_A} {pB : E → ℝ} {pC : E → E_C}
    (hpA : Measurable pA) (hpC : Measurable pC) (w : 𝒲) :
    κ w ∈ CondExpProjMeanNullSet pA pB pC ↔
      Integrable pB (κ w) ∧ κ w {v | (w, v) ∈ condExpMeanDiffSet κ pA pB pC} = 0 := by
  let pAC : E → E_A × E_C := fun e ↦ (pA e, pC e)
  have hpAC : Measurable pAC := hpA.prodMk hpC
  have h_comapAC : (inferInstance : MeasurableSpace (E_A × E_C)).comap pAC =
      mA.comap pA ⊔ mC.comap pC :=
    MeasurableSpace.comap_prodMk pA pC
  rw [mem_condExpProjMeanNullSet_iff]
  have hw_prob : IsProbabilityMeasure (κ w) := inferInstance
  rw [and_iff_right hw_prob]
  constructor
  · rintro ⟨hw_int, h_eq⟩
    refine ⟨hw_int, ?_⟩
    have h1 := condExp_ae_eq_condExpKernelVersion κ hpAC w hw_int
    have h2 := condExp_ae_eq_condExpKernelVersion κ hpC w hw_int
    rw [h_comapAC] at h1
    change (κ w) {v | ¬ Function.uncurry (condExpKernelVersion κ pAC pB) (w, pAC v) =
      Function.uncurry (condExpKernelVersion κ pC pB) (w, pC v)} = 0
    rw [← ae_iff]
    filter_upwards [h_eq, h1, h2] with v hv hv1 hv2
    change condExpKernelVersion κ pAC pB w (pAC v) = condExpKernelVersion κ pC pB w (pC v)
    rw [← hv1, ← hv2]; exact hv
  · rintro ⟨hw_int, hN0⟩
    refine ⟨hw_int, ?_⟩
    change (κ w) {v | ¬ Function.uncurry (condExpKernelVersion κ pAC pB) (w, pAC v) =
      Function.uncurry (condExpKernelVersion κ pC pB) (w, pC v)} = 0 at hN0
    rw [← ae_iff] at hN0
    have h1 := condExp_ae_eq_condExpKernelVersion κ hpAC w hw_int
    have h2 := condExp_ae_eq_condExpKernelVersion κ hpC w hw_int
    rw [h_comapAC] at h1
    filter_upwards [hN0, h1, h2] with v hv hv1 hv2
    have hv' : condExpKernelVersion κ pAC pB w (pAC v) =
        condExpKernelVersion κ pC pB w (pC v) := hv
    have heq1 : (κ w)[pB | mA.comap pA ⊔ mC.comap pC] v =
        condExpKernelVersion κ pAC pB w (pAC v) := hv1
    have heq2 : (κ w)[pB | mC.comap pC] v = condExpKernelVersion κ pC pB w (pC v) := hv2
    rw [heq1, heq2, hv']

private theorem disintMeanNull_real_of_proj
    {Ω 𝒲 E E_A E_C : Type*} [MeasurableSpace Ω] [m𝒲 : MeasurableSpace 𝒲]
    [mE : MeasurableSpace E] [mA : MeasurableSpace E_A] [mC : MeasurableSpace E_C]
    [MeasurableSpace.CountablyGenerated E_A] [MeasurableSpace.CountablyGenerated E_C]
    {pA : E → E_A} {pB : E → ℝ} {pC : E → E_C}
    (hpA : Measurable pA) (hpB : Measurable pB) (hpC : Measurable pC)
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → E} {W : Ω → 𝒲}
    {κ : Kernel 𝒲 E} [IsMarkovKernel κ]
    (hV : Measurable V) (hW : Measurable W) (hκ : HasCondDistrib V W κ P)
    (hB_int : Integrable (fun ω ↦ pB (V ω)) P) :
    P[fun ω ↦ pB (V ω) |
        (mA.comap (pA ∘ V) ⊔ mC.comap (pC ∘ V)) ⊔ m𝒲.comap W] =ᵐ[P]
      P[fun ω ↦ pB (V ω) | mC.comap (pC ∘ V) ⊔ m𝒲.comap W] ↔
      ∀ᵐ w ∂(P.map W), κ w ∈ CondExpProjMeanNullSet pA pB pC := by
  let pAC : E → E_A × E_C := fun e ↦ (pA e, pC e)
  have hpAC : Measurable pAC := hpA.prodMk hpC
  let N := condExpMeanDiffSet κ pA pB pC
  have hN_meas : MeasurableSet N := measurableSet_condExpMeanDiffSet κ hpA hpB hpC
  have hm_eq : (mA.comap (pA ∘ V) ⊔ mC.comap (pC ∘ V)) ⊔ m𝒲.comap W =
      (inferInstance : MeasurableSpace (E_A × E_C)).comap (pAC ∘ V) ⊔ m𝒲.comap W := by
    have hsub : mA.comap (pA ∘ V) ⊔ mC.comap (pC ∘ V) =
        (inferInstance : MeasurableSpace (E_A × E_C)).comap (pAC ∘ V) :=
      (MeasurableSpace.comap_prodMk (pA ∘ V) (pC ∘ V)).symm
    rw [hsub]
  have h1 := condExp_hasCondDistrib_ae_eq_condExpKernelVersion hpAC hV hW hκ hpB hB_int
  have h2 := condExp_hasCondDistrib_ae_eq_condExpKernelVersion hpC hV hW hκ hpB hB_int
  rw [← hm_eq] at h1
  have h_map : P.map (fun ω ↦ (W ω, V ω)) = (P.map W) ⊗ₘ κ := hκ.map_eq
  have h_prod_int : Integrable (fun p : 𝒲 × E ↦ pB p.2) ((P.map W) ⊗ₘ κ) := by
    rw [← h_map]
    exact (integrable_map_measure (hpB.comp measurable_snd).aestronglyMeasurable
      (hW.prodMk hV).aemeasurable).mpr hB_int
  have h_ae_int : ∀ᵐ w ∂(P.map W), Integrable pB (κ w) :=
    ((Measure.integrable_compProd_iff (hpB.comp measurable_snd).aestronglyMeasurable).mp
      h_prod_int).1
  have h_N_iff : P {ω | (W ω, V ω) ∈ N} = 0 ↔
      ∀ᵐ w ∂(P.map W), κ w {v | (w, v) ∈ N} = 0 := by
    change P ((fun ω ↦ (W ω, V ω)) ⁻¹' N) = 0 ↔
      ∀ᵐ w ∂(P.map W), κ w (Prod.mk w ⁻¹' N) = 0
    rw [← Measure.map_apply (hW.prodMk hV) hN_meas, h_map, Measure.compProd_apply hN_meas,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN_meas)]
    rfl
  have hP_iff_N :
      (P[fun ω ↦ pB (V ω) | (mA.comap (pA ∘ V) ⊔ mC.comap (pC ∘ V)) ⊔ m𝒲.comap W] =ᵐ[P]
        P[fun ω ↦ pB (V ω) | mC.comap (pC ∘ V) ⊔ m𝒲.comap W]) ↔
        P {ω | (W ω, V ω) ∈ N} = 0 := by
    constructor
    · intro h_eq
      change P {ω | ¬ Function.uncurry (condExpKernelVersion κ pAC pB) (W ω, pAC (V ω)) =
        Function.uncurry (condExpKernelVersion κ pC pB) (W ω, pC (V ω))} = 0
      rw [← ae_iff]
      filter_upwards [h_eq, h1, h2] with ω hω hω1 hω2
      change condExpKernelVersion κ pAC pB (W ω) (pAC (V ω)) =
        condExpKernelVersion κ pC pB (W ω) (pC (V ω))
      rw [← hω1, ← hω2]; exact hω
    · intro hN0
      change P {ω | ¬ Function.uncurry (condExpKernelVersion κ pAC pB) (W ω, pAC (V ω)) =
        Function.uncurry (condExpKernelVersion κ pC pB) (W ω, pC (V ω))} = 0 at hN0
      rw [← ae_iff] at hN0
      filter_upwards [hN0, h1, h2] with ω hω hω1 hω2
      have hω' : condExpKernelVersion κ pAC pB (W ω) (pAC (V ω)) =
          condExpKernelVersion κ pC pB (W ω) (pC (V ω)) := hω
      have heq1 : P[fun ω ↦ pB (V ω) |
          (mA.comap (pA ∘ V) ⊔ mC.comap (pC ∘ V)) ⊔ m𝒲.comap W] ω =
          condExpKernelVersion κ pAC pB (W ω) (pAC (V ω)) := hω1
      have heq2 : P[fun ω ↦ pB (V ω) | mC.comap (pC ∘ V) ⊔ m𝒲.comap W] ω =
          condExpKernelVersion κ pC pB (W ω) (pC (V ω)) := hω2
      rw [heq1, heq2, hω']
  rw [hP_iff_N, h_N_iff]
  constructor
  · intro hN_ae
    filter_upwards [hN_ae, h_ae_int] with w hwN hwint
    exact (mem_condExpProjMeanNullSet_iff_condExpMeanDiffSet κ hpA hpC w).mpr ⟨hwint, hwN⟩
  · intro hκ_ae
    filter_upwards [hκ_ae] with w hw
    exact ((mem_condExpProjMeanNullSet_iff_condExpMeanDiffSet κ hpA hpC w).mp hw).2

private lemma condExp_eq_iff_forall_clm_eq {Ω F G ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [Finite ι] (ℓ : ι → F →L[ℝ] G) (hℓ : ∀ x : F, (∀ i, ℓ i x = 0) → x = 0)
    {g : Ω → F} (hg : Integrable g μ) (m₁ m₂ : MeasurableSpace Ω) :
    μ[g | m₁] =ᵐ[μ] μ[g | m₂] ↔
      ∀ i : ι, μ[fun ω ↦ ℓ i (g ω) | m₁] =ᵐ[μ] μ[fun ω ↦ ℓ i (g ω) | m₂] := by
  constructor
  · intro h i
    have h1 := ContinuousLinearMap.comp_condExp_comm (m := m₁) hg (ℓ i)
    have h2 := ContinuousLinearMap.comp_condExp_comm (m := m₂) hg (ℓ i)
    refine h1.symm.trans (EventuallyEq.trans ?_ h2)
    filter_upwards [h] with ω hω
    simp [hω]
  · intro h
    have h_all : ∀ᵐ ω ∂μ, ∀ i : ι, (ℓ i) (μ[g | m₁] ω) = (ℓ i) (μ[g | m₂] ω) := by
      rw [ae_all_iff]
      intro i
      have h1 := ContinuousLinearMap.comp_condExp_comm (m := m₁) hg (ℓ i)
      have h2 := ContinuousLinearMap.comp_condExp_comm (m := m₂) hg (ℓ i)
      filter_upwards [h i, h1, h2] with ω hω hω1 hω2
      have hω' : μ[⇑(ℓ i) ∘ g | m₁] ω = μ[⇑(ℓ i) ∘ g | m₂] ω := hω
      change ((ℓ i) ∘ μ[g | m₁]) ω = ((ℓ i) ∘ μ[g | m₂]) ω
      rw [hω1, hω2, hω']
    filter_upwards [h_all] with ω hω
    have hdiff : ∀ i : ι, ℓ i (μ[g | m₁] ω - μ[g | m₂] ω) = 0 := fun i ↦ by
      rw [map_sub, sub_eq_zero]; exact hω i
    exact sub_eq_zero.mp (hℓ _ hdiff)

/-- Measurability of `{w : 𝒲 | κ w ∈ CondExpProjMeanNullSet pA pB pC}` for any normed Banach
target `F` admitting a finite separating family of continuous linear functionals. -/
theorem measurableSet_condExpProjMeanNullSet_of_separating
    {𝒲 E E_A E_C F ι : Type*} [MeasurableSpace 𝒲] [MeasurableSpace E]
    [mA : MeasurableSpace E_A] [mC : MeasurableSpace E_C]
    [MeasurableSpace.CountablyGenerated E_A] [MeasurableSpace.CountablyGenerated E_C]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [Finite ι] (ℓ : ι → F →L[ℝ] ℝ) (hℓ : ∀ x : F, (∀ i, ℓ i x = 0) → x = 0)
    {pA : E → E_A} {pB : E → F} {pC : E → E_C}
    (hpA : Measurable pA) (hpB : Measurable pB) (hpC : Measurable pC)
    (κ : Kernel 𝒲 E) [IsMarkovKernel κ] :
    MeasurableSet {w : 𝒲 | κ w ∈ CondExpProjMeanNullSet pA pB pC} := by
  have : Countable ι := Finite.to_countable
  let N : ι → Set (𝒲 × E) := fun i ↦ condExpMeanDiffSet κ pA (fun e ↦ ℓ i (pB e)) pC
  have hN_meas : ∀ i : ι, MeasurableSet (N i) := fun i ↦
    measurableSet_condExpMeanDiffSet κ hpA ((ℓ i).continuous.measurable.comp hpB) hpC
  have h_eq : {w : 𝒲 | κ w ∈ CondExpProjMeanNullSet pA pB pC} =
      {w : 𝒲 | Integrable pB (κ w)} ∩
        ⋂ i : ι, {w : 𝒲 | κ w {v | (w, v) ∈ N i} = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      mem_condExpProjMeanNullSet_iff]
    have hw_prob : IsProbabilityMeasure (κ w) := inferInstance
    rw [and_iff_right hw_prob]
    constructor
    · rintro ⟨hw_int, h_ce⟩
      refine ⟨hw_int, fun i ↦ ?_⟩
      have hi : κ w ∈ CondExpProjMeanNullSet pA (fun e ↦ ℓ i (pB e)) pC :=
        ⟨hw_prob, (ℓ i).integrable_comp hw_int,
          (condExp_eq_iff_forall_clm_eq ℓ hℓ hw_int _ _).mp h_ce i⟩
      exact ((mem_condExpProjMeanNullSet_iff_condExpMeanDiffSet κ hpA hpC w).mp hi).2
    · rintro ⟨hw_int, hNi⟩
      refine ⟨hw_int, (condExp_eq_iff_forall_clm_eq ℓ hℓ hw_int _ _).mpr fun i ↦ ?_⟩
      exact ((mem_condExpProjMeanNullSet_iff_condExpMeanDiffSet κ hpA hpC w).mpr
        ⟨(ℓ i).integrable_comp hw_int, hNi i⟩).2.2
  rw [h_eq]
  refine (ProbabilityTheory.measurableSet_integrable hpB.stronglyMeasurable).inter ?_
  exact MeasurableSet.iInter fun i ↦
    (Kernel.measurable_kernel_prodMk_left (hN_meas i)) (measurableSet_singleton 0)

/-- Projection-general disintegration of conditional mean independence for any normed Banach
target `F` admitting a finite separating family of continuous linear functionals. -/
theorem disintMeanNull_of_separating
    {Ω 𝒲 E E_A E_C F ι : Type*} [MeasurableSpace Ω] [m𝒲 : MeasurableSpace 𝒲]
    [MeasurableSpace E] [mA : MeasurableSpace E_A] [mC : MeasurableSpace E_C]
    [MeasurableSpace.CountablyGenerated E_A] [MeasurableSpace.CountablyGenerated E_C]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [Finite ι] (ℓ : ι → F →L[ℝ] ℝ) (hℓ : ∀ x : F, (∀ i, ℓ i x = 0) → x = 0)
    {pA : E → E_A} {pB : E → F} {pC : E → E_C}
    (hpA : Measurable pA) (hpB : Measurable pB) (hpC : Measurable pC)
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → E} {W : Ω → 𝒲}
    {κ : Kernel 𝒲 E} [IsMarkovKernel κ]
    (hV : Measurable V) (hW : Measurable W) (hκ : HasCondDistrib V W κ P)
    (hB_int : Integrable (fun ω ↦ pB (V ω)) P) :
    P[fun ω ↦ pB (V ω) |
        (mA.comap (pA ∘ V) ⊔ mC.comap (pC ∘ V)) ⊔ m𝒲.comap W] =ᵐ[P]
      P[fun ω ↦ pB (V ω) | mC.comap (pC ∘ V) ⊔ m𝒲.comap W] ↔
      ∀ᵐ w ∂(P.map W), κ w ∈ CondExpProjMeanNullSet pA pB pC := by
  have : Countable ι := Finite.to_countable
  have h_prod_int : Integrable (fun p : 𝒲 × E ↦ pB p.2) ((P.map W) ⊗ₘ κ) := by
    rw [← hκ.map_eq]
    exact (integrable_map_measure (hpB.comp measurable_snd).aestronglyMeasurable
      (hW.prodMk hV).aemeasurable).mpr hB_int
  have h_ae_int : ∀ᵐ w ∂(P.map W), Integrable pB (κ w) :=
    ((Measure.integrable_compProd_iff (hpB.comp measurable_snd).aestronglyMeasurable).mp
      h_prod_int).1
  have h_coord : ∀ i : ι,
      P[fun ω ↦ ℓ i (pB (V ω)) |
          (mA.comap (pA ∘ V) ⊔ mC.comap (pC ∘ V)) ⊔ m𝒲.comap W] =ᵐ[P]
        P[fun ω ↦ ℓ i (pB (V ω)) | mC.comap (pC ∘ V) ⊔ m𝒲.comap W] ↔
        ∀ᵐ w ∂(P.map W), κ w ∈ CondExpProjMeanNullSet pA (fun e ↦ ℓ i (pB e)) pC := fun i ↦
    disintMeanNull_real_of_proj hpA ((ℓ i).continuous.measurable.comp hpB) hpC
      hV hW hκ ((ℓ i).integrable_comp hB_int)
  rw [condExp_eq_iff_forall_clm_eq ℓ hℓ hB_int]
  simp_rw [h_coord, ← ae_all_iff]
  constructor
  · intro h_all
    filter_upwards [h_all, h_ae_int] with w hw hw_int
    have hw_prob : IsProbabilityMeasure (κ w) := inferInstance
    refine ⟨hw_prob, hw_int, (condExp_eq_iff_forall_clm_eq ℓ hℓ hw_int _ _).mpr fun i ↦ ?_⟩
    exact (hw i).2.2
  · intro h_κ
    filter_upwards [h_κ] with w hw i
    rcases hw with ⟨hw_prob, hw_int, h_ce⟩
    refine ⟨hw_prob, (ℓ i).integrable_comp hw_int, ?_⟩
    exact (condExp_eq_iff_forall_clm_eq ℓ hℓ hw_int _ _).mp h_ce i

/-- **Lemma 18 (`lem:disint-mean`, measurability)**: for standard Borel spaces `E_A, E_C` and
measurable space `E_B` with measurable `evalB : E_B → EuclideanSpace ℝ (Fin d)` and arbitrary
`(𝒲, 𝒢)`, `{w : 𝒲 | κ w ∈ CondExpMeanNullSet E_A E_B E_C d evalB}` is measurable in `𝒲`. -/
theorem measurableSet_condExpMeanNullSet
    {𝒲 E_A E_B E_C : Type*} {d : ℕ} [MeasurableSpace 𝒲]
    [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C]
    [StandardBorelSpace E_A] [StandardBorelSpace E_C]
    {evalB : E_B → EuclideanSpace ℝ (Fin d)} (heval : Measurable evalB)
    (κ : Kernel 𝒲 (E_A × E_B × E_C)) [IsMarkovKernel κ] :
    MeasurableSet {w : 𝒲 | κ w ∈ CondExpMeanNullSet E_A E_B E_C d evalB} := by
  refine measurableSet_condExpProjMeanNullSet_of_separating
    (ℓ := fun k : Fin d ↦ (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (fun x hx ↦ by ext k; exact hx k)
    measurable_fst (heval.comp (measurable_fst.comp measurable_snd))
    (measurable_snd.comp measurable_snd) κ

/-- **Lemma 18 (`lem:disint-mean`, disintegration)**: for standard Borel spaces `E_A, E_C`,
measurable space `E_B`, measurable `evalB : E_B → EuclideanSpace ℝ (Fin d)`, and arbitrary
`(𝒲, 𝒢)`, if `κ` is a regular conditional distribution of `V = (A, B, C)` given `W` with
`𝔼‖evalB (B(V))‖ < ∞`, then `𝔼[evalB(B(V)) | A, C, W] = 𝔼[evalB(B(V)) | C, W]` a.s. iff
`κ w ∈ CondExpMeanNullSet E_A E_B E_C d evalB` for `(P.map W)`-a.e. `w`. -/
theorem disintMeanNull
    {Ω 𝒲 E_A E_B E_C : Type*} {d : ℕ} [MeasurableSpace Ω] [m𝒲 : MeasurableSpace 𝒲]
    [mA : MeasurableSpace E_A] [MeasurableSpace E_B] [mC : MeasurableSpace E_C]
    [StandardBorelSpace E_A] [StandardBorelSpace E_C]
    {evalB : E_B → EuclideanSpace ℝ (Fin d)} (heval : Measurable evalB)
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → E_A × E_B × E_C} {W : Ω → 𝒲}
    {κ : Kernel 𝒲 (E_A × E_B × E_C)} [IsMarkovKernel κ]
    (hV : Measurable V) (hW : Measurable W) (hκ : HasCondDistrib V W κ P)
    (hB_int : Integrable (fun ω ↦ evalB (V ω).2.1) P) :
    P[fun ω ↦ evalB (V ω).2.1 |
        (mA.comap (fun ω ↦ (V ω).1) ⊔ mC.comap (fun ω ↦ (V ω).2.2)) ⊔ m𝒲.comap W] =ᵐ[P]
      P[fun ω ↦ evalB (V ω).2.1 | mC.comap (fun ω ↦ (V ω).2.2) ⊔ m𝒲.comap W] ↔
      ∀ᵐ w ∂(P.map W), κ w ∈ CondExpMeanNullSet E_A E_B E_C d evalB :=
  disintMeanNull_of_separating
    (ℓ := fun k : Fin d ↦ (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (fun x hx ↦ by ext k; exact hx k)
    measurable_fst (heval.comp (measurable_fst.comp measurable_snd))
    (measurable_snd.comp measurable_snd) hV hW hκ hB_int

/-- Scalar (`d = 1`) specialization of `measurableSet_condExpMeanNullSet` for real-valued `B`. -/
theorem measurableSet_condExpMeanNullSet_real
    {𝒲 E_A E_B E_C : Type*} [MeasurableSpace 𝒲]
    [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C]
    [StandardBorelSpace E_A] [StandardBorelSpace E_C]
    {evalB : E_B → ℝ} (heval : Measurable evalB)
    (κ : Kernel 𝒲 (E_A × E_B × E_C)) [IsMarkovKernel κ] :
    MeasurableSet {w : 𝒲 | κ w ∈ CondExpProjMeanNullSet Prod.fst
      (fun v : E_A × E_B × E_C ↦ evalB v.2.1) (fun v : E_A × E_B × E_C ↦ v.2.2)} :=
  measurableSet_condExpProjMeanNullSet_of_separating
    (ℓ := fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ)
    (fun _ h ↦ h ())
    measurable_fst (heval.comp (measurable_fst.comp measurable_snd))
    (measurable_snd.comp measurable_snd) κ

/-- Scalar (`d = 1`) specialization of `disintMeanNull` for real-valued `B`. -/
theorem disintMeanNull_real
    {Ω 𝒲 E_A E_B E_C : Type*} [MeasurableSpace Ω] [m𝒲 : MeasurableSpace 𝒲]
    [mA : MeasurableSpace E_A] [MeasurableSpace E_B] [mC : MeasurableSpace E_C]
    [StandardBorelSpace E_A] [StandardBorelSpace E_C]
    {evalB : E_B → ℝ} (heval : Measurable evalB)
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → E_A × E_B × E_C} {W : Ω → 𝒲}
    {κ : Kernel 𝒲 (E_A × E_B × E_C)} [IsMarkovKernel κ]
    (hV : Measurable V) (hW : Measurable W) (hκ : HasCondDistrib V W κ P)
    (hB_int : Integrable (fun ω ↦ evalB (V ω).2.1) P) :
    P[fun ω ↦ evalB (V ω).2.1 |
        (mA.comap (fun ω ↦ (V ω).1) ⊔ mC.comap (fun ω ↦ (V ω).2.2)) ⊔ m𝒲.comap W] =ᵐ[P]
      P[fun ω ↦ evalB (V ω).2.1 | mC.comap (fun ω ↦ (V ω).2.2) ⊔ m𝒲.comap W] ↔
      ∀ᵐ w ∂(P.map W), κ w ∈ CondExpProjMeanNullSet Prod.fst
        (fun v : E_A × E_B × E_C ↦ evalB v.2.1) (fun v : E_A × E_B × E_C ↦ v.2.2) :=
  disintMeanNull_of_separating
    (ℓ := fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ)
    (fun _ h ↦ h ())
    measurable_fst (heval.comp (measurable_fst.comp measurable_snd))
    (measurable_snd.comp measurable_snd) hV hW hκ hB_int

private lemma condExpSampleNullSet_eq_projMeanNullSet {n : ℕ} {E_A F E_C : Type*}
    [mA : MeasurableSpace E_A] [MeasurableSpace F] [mC : MeasurableSpace E_C]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CondExpMeanSampleNullSet n E_A F E_C =
      CondExpProjMeanNullSet
        (fun s : Fin n → E_A × F × E_C ↦ fun i ↦ (s i).1)
        (fun s : Fin n → E_A × F × E_C ↦ fun i ↦ (s i).2.1)
        (fun s : Fin n → E_A × F × E_C ↦ fun i ↦ (s i).2.2) := by
  ext μ
  simp only [mem_condExpMeanSampleNullSet_iff, mem_condExpProjMeanNullSet_iff]
  refine and_congr_right fun _ ↦ ?_
  have h_int_iff :
      (∀ i : Fin n, Integrable (fun s : Fin n → E_A × F × E_C ↦ (s i).2.1) μ) ↔
        Integrable (fun s : Fin n → E_A × F × E_C ↦ fun i ↦ (s i).2.1) μ :=
    (integrable_pi_iff).symm
  constructor
  · rintro ⟨h_int, h_ce⟩
    have h_int_pi : Integrable (fun s : Fin n → E_A × F × E_C ↦ fun i ↦ (s i).2.1) μ :=
      h_int_iff.mp h_int
    refine ⟨h_int_pi, ?_⟩
    have h_ce_iff := condExp_eq_iff_forall_clm_eq
      (μ := μ)
      (ℓ := fun i : Fin n ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ F) i))
      (fun _ hx ↦ funext fun i ↦ hx i) h_int_pi
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_A)).comap (fun s i ↦ (s i).1) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun s i ↦ (s i).2.2))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun s i ↦ (s i).2.2))
    simpa [ContinuousLinearMap.proj_apply] using h_ce_iff.mpr h_ce
  · rintro ⟨h_int_pi, h_ce⟩
    refine ⟨h_int_iff.mpr h_int_pi, ?_⟩
    have h_ce_iff := condExp_eq_iff_forall_clm_eq
      (μ := μ)
      (ℓ := fun i : Fin n ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ F) i))
      (fun _ hx ↦ funext fun i ↦ hx i) h_int_pi
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_A)).comap (fun s i ↦ (s i).1) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun s i ↦ (s i).2.2))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun s i ↦ (s i).2.2))
    simpa [ContinuousLinearMap.proj_apply] using h_ce_iff.mp h_ce

/-- Measurability of the sample-level conditional mean null locus
`{w | κ w ∈ CondExpMeanSampleNullSet}` for `F = EuclideanSpace ℝ (Fin K)` and `(𝒲, 𝒢)`. -/
theorem measurableSet_condExpMeanSampleNullSet
    {n K : ℕ} {𝒲 E_A E_C : Type*} [MeasurableSpace 𝒲]
    [mA : MeasurableSpace E_A] [mC : MeasurableSpace E_C]
    [StandardBorelSpace E_A] [StandardBorelSpace E_C]
    (κ : Kernel 𝒲 (Fin n → E_A × EuclideanSpace ℝ (Fin K) × E_C)) [IsMarkovKernel κ] :
    MeasurableSet
      {w : 𝒲 | κ w ∈ CondExpMeanSampleNullSet n E_A (EuclideanSpace ℝ (Fin K)) E_C} := by
  rw [condExpSampleNullSet_eq_projMeanNullSet]
  let ℓ : Fin n × Fin K → (Fin n → EuclideanSpace ℝ (Fin K)) →L[ℝ] ℝ :=
    fun p ↦ (EuclideanSpace.proj p.2).comp (ContinuousLinearMap.proj p.1)
  have hℓ : ∀ x : Fin n → EuclideanSpace ℝ (Fin K), (∀ p, ℓ p x = 0) → x = 0 := by
    intro x hx; ext i k; exact hx (i, k)
  exact measurableSet_condExpProjMeanNullSet_of_separating ℓ hℓ
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp measurable_snd).comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i ↦
      (measurable_snd.comp measurable_snd).comp (measurable_pi_apply i))
    κ

/-- Sample-level disintegration of conditional mean independence (`lem:disint-mean` on
`Fin n → E_A × EuclideanSpace ℝ (Fin K) × E_C`): coordinatewise conditional mean equality
given `(A^n, C^n, W)` vs `(C^n, W)` holds a.s. iff `κ w ∈ CondExpMeanSampleNullSet` for
`(P.map W)`-a.e. `w`. -/
theorem disintMeanNull_sample
    {n K : ℕ} {Ω 𝒲 E_A E_C : Type*} [MeasurableSpace Ω] [m𝒲 : MeasurableSpace 𝒲]
    [mA : MeasurableSpace E_A] [mC : MeasurableSpace E_C]
    [StandardBorelSpace E_A] [StandardBorelSpace E_C]
    {P : Measure Ω} [IsFiniteMeasure P]
    {V : Ω → Fin n → E_A × EuclideanSpace ℝ (Fin K) × E_C} {W : Ω → 𝒲}
    {κ : Kernel 𝒲 (Fin n → E_A × EuclideanSpace ℝ (Fin K) × E_C)} [IsMarkovKernel κ]
    (hV : Measurable V) (hW : Measurable W) (hκ : HasCondDistrib V W κ P)
    (hB_int : ∀ i : Fin n, Integrable (fun ω ↦ (V ω i).2.1) P) :
    (∀ i : Fin n,
      P[fun ω ↦ (V ω i).2.1 |
          ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_A)).comap (fun ω i ↦ (V ω i).1) ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun ω i ↦ (V ω i).2.2)) ⊔
            m𝒲.comap W] =ᵐ[P]
      P[fun ω ↦ (V ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun ω i ↦ (V ω i).2.2) ⊔
            m𝒲.comap W]) ↔
      ∀ᵐ w ∂(P.map W),
        κ w ∈ CondExpMeanSampleNullSet n E_A (EuclideanSpace ℝ (Fin K)) E_C := by
  rw [condExpSampleNullSet_eq_projMeanNullSet]
  have hB_pi_int : Integrable (fun ω i ↦ (V ω i).2.1) P := integrable_pi_iff.mpr hB_int
  have h_coord_iff := condExp_eq_iff_forall_clm_eq
    (μ := P)
    (ℓ := fun i : Fin n ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ EuclideanSpace ℝ (Fin K)) i))
    (fun _ hx ↦ funext fun i ↦ hx i) hB_pi_int
    (((MeasurableSpace.pi : MeasurableSpace (Fin n → E_A)).comap (fun ω i ↦ (V ω i).1) ⊔
      (MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun ω i ↦ (V ω i).2.2)) ⊔
      m𝒲.comap W)
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun ω i ↦ (V ω i).2.2) ⊔
      m𝒲.comap W)
  simp only [ContinuousLinearMap.proj_apply] at h_coord_iff
  rw [← h_coord_iff]
  exact disintMeanNull_of_separating
    (ℓ := fun p : Fin n × Fin K ↦
      ((EuclideanSpace.proj p.2).comp (ContinuousLinearMap.proj p.1) :
        (Fin n → EuclideanSpace ℝ (Fin K)) →L[ℝ] ℝ))
    (fun x hx ↦ by ext i k; exact hx (i, k))
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp measurable_snd).comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i ↦
      (measurable_snd.comp measurable_snd).comp (measurable_pi_apply i))
    hV hW hκ hB_pi_int

end MeanDisintegration

end Papers.arxiv_2609_00946
