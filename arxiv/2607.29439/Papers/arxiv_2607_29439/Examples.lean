module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Daniel Stiebel, "When does
   admission control reduce congestion? A stochastic ordering approach", arXiv:2607.29439,
   https://arxiv.org/abs/2607.29439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29439.Model
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Primitive Model Realizations, Balking Non-Independence, and Natural-Coupling Regimes

Concrete probability-space realizations and sample-path comparison regimes for `arXiv:2607.29439`
under standard Lean axioms: independent-primitive and canonical product-space constructors for
`BaselineModel` and `ControlledModel` (including exogenous randomization and Lewis–Shedler
thinning), non-independence of potential service times when balking customers are included,
pathwise dominance of the natural coupling under state-independent joining, and explicit sample-path
overtaking under state-dependent joining.

## Main declarations

- `BaselineModel.ofIndepPrimitives`, `BaselineModel.canonicalOfArrivalLaw`,
  `BaselineModel.map_arrival_canonicalOfArrivalLaw`.
- `exists_baselineModel_not_indepFun_service`.
- `ControlledModel.ofIndepPolicy`, `ControlledModel.ofExogenousRandomization`,
  `ControlledModel.toBaselineModel_ofExogenousRandomization_const_true_eq`,
  `thinningDecision`, `ControlledModel.ofThinning`, `ControlledModel.canonicalOfPolicy`,
  `ControlledModel.map_arrival_canonicalOfPolicy`,
  `hasSameArrivalLaw_canonicalOfArrivalLaw_canonicalOfPolicy`.
- `workloadPath_ctrl_le_baseline_of_stateIndep`, `workload_le_ae_of_naturalCoupling`,
  `isEffectivePolicy_of_naturalCoupling`.
- `exists_samplePath_overtaking_under_stateDepJoining`.

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439`):
- Remark 3 (`SyS.tex`, lines 576–579): `exists_baselineModel_not_indepFun_service`.
- Example 1 (, `SyS.tex`, lines 587–595):
  `BaselineModel.ofIndepPrimitives`, `BaselineModel.canonicalOfArrivalLaw`.
- Example 2 (, `SyS.tex`, lines 707–727, and Lewis–Shedler thinning in
  lines 947–963): `ControlledModel.ofIndepPolicy`, `ControlledModel.ofExogenousRandomization`,
  `ControlledModel.toBaselineModel_ofExogenousRandomization_const_true_eq`, `thinningDecision`,
  `ControlledModel.ofThinning`, `ControlledModel.canonicalOfPolicy`.
- Section 3.2 natural coupling under state-independent joining (`SyS.tex`, lines 774–835):
  `workloadPath_ctrl_le_baseline_of_stateIndep`, `workload_le_ae_of_naturalCoupling`,
  `isEffectivePolicy_of_naturalCoupling`.
- Section 3.3 failure of pathwise dominance under state-dependent joining (,
  `SyS.tex`, lines 838–908): `exists_samplePath_overtaking_under_stateDepJoining`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Internal Independence & Conditional-Kernel Helpers -/

private lemma comap_le_comap_of_measurable {Ω α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : Ω → α} {Q : Ω → β} {g : β → α} (hg : Measurable g)
    (hfg : ∀ ω, f ω = g (Q ω)) :
    MeasurableSpace.comap f inferInstance ≤ MeasurableSpace.comap Q inferInstance := by
  rw [show f = g ∘ Q from funext hfg, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

private lemma ae_fst_of_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (ν : Measure β) [IsProbabilityMeasure ν] {p : α → Prop}
    (hp : MeasurableSet {a | p a}) (h : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ ω ∂μ.prod ν, p ω.1 := by
  rw [ae_iff]
  have hpre : {ω : α × β | ¬ p ω.1} = Prod.fst ⁻¹' {a | p a}ᶜ := rfl
  rw [hpre, ← Measure.map_apply measurable_fst hp.compl]
  change (μ.prod ν).fst {a | p a}ᶜ = 0
  rw [Measure.fst_prod]
  exact ae_iff.mp h

private lemma map_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.snd = ν := by
  have hswap : ν.prod μ = (μ.prod ν).map Prod.swap := Measure.prod_swap.symm
  have hfst : (ν.prod μ).map Prod.fst = ν := Measure.fst_prod
  rwa [hswap, Measure.map_map measurable_fst measurable_swap] at hfst

private lemma prod_assoc_symm_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β)
    [IsProbabilityMeasure ν] (ρ : Measure γ) [IsProbabilityMeasure ρ] :
    (μ.prod (ν.prod ρ)).map (fun p : α × β × γ ↦ ((p.1, p.2.1), p.2.2)) =
      (μ.prod ν).prod ρ := by
  let f : α × β × γ → (α × β) × γ := fun p ↦ ((p.1, p.2.1), p.2.2)
  have hf : Measurable f := by fun_prop
  refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
  rw [Measure.map_apply hf (hU.prod hV), Measure.prod_apply (hf (hU.prod hV))]
  have hslice : ∀ a : α, Prod.mk a ⁻¹' (f ⁻¹' (U ×ˢ V)) = (Prod.mk a ⁻¹' U) ×ˢ V := fun _ ↦ rfl
  simp_rw [hslice, Measure.prod_prod]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hU), Measure.prod_apply hU]

private lemma indepFun_prod_of_indepFun {Ω α β γ₁ γ₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β}
    {f₁ : β → γ₁} {f₂ : β → γ₂} (hA : Measurable A) (hB : Measurable B)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hAB : IndepFun A B P) (hf : IndepFun (f₁ ∘ B) (f₂ ∘ B) P) :
    IndepFun (fun ω ↦ (A ω, f₁ (B ω))) (f₂ ∘ B) P := by
  have hPA : IsProbabilityMeasure (P.map A) :=
    Measure.isProbabilityMeasure_map_iff hA.aemeasurable |>.mpr inferInstance
  have hPB : IsProbabilityMeasure (P.map B) :=
    Measure.isProbabilityMeasure_map_iff hB.aemeasurable |>.mpr inferInstance
  have hPf₁ : IsProbabilityMeasure (P.map (f₁ ∘ B)) :=
    Measure.isProbabilityMeasure_map_iff (hf₁.comp hB).aemeasurable |>.mpr inferInstance
  have hPf₂ : IsProbabilityMeasure (P.map (f₂ ∘ B)) :=
    Measure.isProbabilityMeasure_map_iff (hf₂.comp hB).aemeasurable |>.mpr inferInstance
  have hAB_eq : P.map (fun ω ↦ (A ω, B ω)) = (P.map A).prod (P.map B) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp hAB
  have hf_eq : (P.map B).map (fun b ↦ (f₁ b, f₂ b)) = (P.map (f₁ ∘ B)).prod (P.map (f₂ ∘ B)) := by
    rw [Measure.map_map (hf₁.prodMk hf₂) hB]
    exact (indepFun_iff_map_prod_eq_prod_map_map (hf₁.comp hB).aemeasurable
      (hf₂.comp hB).aemeasurable).mp hf
  have hmap1 : P.map (fun ω ↦ (A ω, f₁ (B ω), f₂ (B ω))) =
      (P.map A).prod ((P.map (f₁ ∘ B)).prod (P.map (f₂ ∘ B))) := by
    calc P.map (Prod.map id (fun b ↦ (f₁ b, f₂ b)) ∘ fun ω ↦ (A ω, B ω))
        = (P.map (fun ω ↦ (A ω, B ω))).map (Prod.map id (fun b ↦ (f₁ b, f₂ b))) :=
          (Measure.map_map (measurable_id.prodMap (hf₁.prodMk hf₂)) (hA.prodMk hB)).symm
      _ = ((P.map A).map id).prod ((P.map B).map (fun b ↦ (f₁ b, f₂ b))) := by
          rw [hAB_eq, Measure.map_prod_map _ _ measurable_id (hf₁.prodMk hf₂)]
      _ = (P.map A).prod ((P.map (f₁ ∘ B)).prod (P.map (f₂ ∘ B))) := by
          rw [Measure.map_id, hf_eq]
  have htr : Measurable (fun p : α × γ₁ × γ₂ ↦ ((p.1, p.2.1), p.2.2)) := by fun_prop
  have h123 : Measurable (fun ω ↦ (A ω, f₁ (B ω), f₂ (B ω))) :=
    hA.prodMk ((hf₁.comp hB).prodMk (hf₂.comp hB))
  have hmap2 : P.map (fun ω ↦ ((A ω, f₁ (B ω)), f₂ (B ω))) =
      ((P.map A).prod (P.map (f₁ ∘ B))).prod (P.map (f₂ ∘ B)) := by
    calc P.map ((fun p : α × γ₁ × γ₂ ↦ ((p.1, p.2.1), p.2.2)) ∘ fun ω ↦ (A ω, f₁ (B ω), f₂ (B ω)))
        = (P.map (fun ω ↦ (A ω, f₁ (B ω), f₂ (B ω)))).map
            (fun p : α × γ₁ × γ₂ ↦ ((p.1, p.2.1), p.2.2)) :=
          (Measure.map_map htr h123).symm
      _ = ((P.map A).prod (P.map (f₁ ∘ B))).prod (P.map (f₂ ∘ B)) := by
          rw [hmap1]
          exact prod_assoc_symm_map (P.map A) (P.map (f₁ ∘ B)) (P.map (f₂ ∘ B))
  have hfst_eq : P.map (fun ω ↦ (A ω, (f₁ ∘ B) ω)) = (P.map A).prod (P.map (f₁ ∘ B)) := by
    calc P.map (Prod.fst ∘ fun ω ↦ ((A ω, f₁ (B ω)), f₂ (B ω)))
        = (P.map (fun ω ↦ ((A ω, f₁ (B ω)), f₂ (B ω)))).map Prod.fst :=
          (Measure.map_map measurable_fst (htr.comp h123)).symm
      _ = (P.map A).prod (P.map (f₁ ∘ B)) := by rw [hmap2]; exact Measure.fst_prod
  change IndepFun (fun ω ↦ (A ω, (f₁ ∘ B) ω)) (f₂ ∘ B) P
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk (hf₁.comp hB)).aemeasurable
    (hf₂.comp hB).aemeasurable, hfst_eq]
  exact hmap2

private lemma indepFun_swap_of_three {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hA_BC : IndepFun A (fun ω ↦ (B ω, C ω)) P) (hBC : IndepFun B C P) :
    IndepFun (fun ω ↦ (A ω, B ω)) C P ∧ IndepFun (fun ω ↦ (A ω, C ω)) B P :=
  ⟨indepFun_prod_of_indepFun (B := fun ω ↦ (B ω, C ω)) (f₁ := Prod.fst) (f₂ := Prod.snd)
      hA (hB.prodMk hC) measurable_fst measurable_snd hA_BC hBC,
    indepFun_prod_of_indepFun (B := fun ω ↦ (B ω, C ω)) (f₁ := Prod.snd) (f₂ := Prod.fst)
      hA (hB.prodMk hC) measurable_snd measurable_fst hA_BC hBC.symm⟩

private lemma hasLaw_and_prefix_indep_of_infinitePi {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → α} (hX : ∀ n, Measurable (X n))
    (hlaw : HasLaw (fun ω n ↦ X n ω) (Measure.infinitePi fun _ : ℕ ↦ μ) P) :
    (∀ n, HasLaw (X n) μ P) ∧
      ∀ n, IndepFun (fun ω (j : Fin n) ↦ X j.1 ω) (X n) P := by
  have hcoord : ∀ n, HasLaw (X n) ((fun _ : ℕ ↦ μ) n) P := fun n ↦ by
    refine ⟨(hX n).aemeasurable, ?_⟩
    calc P.map ((fun u : ℕ → α ↦ u n) ∘ fun ω k ↦ X k ω)
        = (P.map (fun ω k ↦ X k ω)).map (fun u : ℕ → α ↦ u n) :=
          (Measure.map_map (measurable_pi_apply n) (measurable_pi_iff.mpr hX)).symm
      _ = μ := by
          rw [hlaw.map_eq]
          exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) n
  have hiIndep : iIndepFun X P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hcoord (measurable_pi_iff.mpr hX).aemeasurable).mpr hlaw
  exact ⟨hcoord, fun n ↦ ProbabilityTheory.iIndepFun.indepFun_prefix hiIndep hX n⟩

private lemma measure_inter_eq_mul_of_indepFun_hasLaw {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {Q : Ω → α} {Z : Ω → β}
    {μ : Measure β} (hZ : Measurable Z) (hindep : IndepFun Q Z P) (hlaw : HasLaw Z μ P)
    {m : MeasurableSpace Ω} (hm : m ≤ MeasurableSpace.comap Q inferInstance)
    {E : Set Ω} (hE : MeasurableSet[m] E) {B : Set β} (hB : MeasurableSet B) :
    P (E ∩ Z ⁻¹' B) = P E * μ B := by
  rw [hindep.meas_inter (hm E hE) ⟨B, hB, rfl⟩, ← Measure.map_apply hZ hB, hlaw.map_eq]

private lemma measure_inter_snd_eq_setLIntegral_of_indepFun_compProd
    {Ω α YType : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace YType]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Measure YType} [IsProbabilityMeasure H]
    {Ψ : ProbabilityTheory.Kernel YType ℝ} [IsMarkovKernel Ψ]
    {Q : Ω → α} {Y : Ω → YType} {S : Ω → ℝ}
    (hQ : Measurable Q) (hY : Measurable Y) (hS : Measurable S)
    (hindep : IndepFun Q (fun ω ↦ (Y ω, S ω)) P)
    (hlaw : HasLaw (fun ω ↦ (Y ω, S ω)) (H.compProd Ψ) P)
    {m : MeasurableSpace Ω}
    (hm : m ≤ MeasurableSpace.comap (fun ω ↦ (Q ω, Y ω)) inferInstance)
    {E : Set Ω} (hE : MeasurableSet[m] E) {B : Set ℝ} (hB : MeasurableSet B) :
    P (E ∩ S ⁻¹' B) = ∫⁻ ω in E, Ψ (Y ω) B ∂P := by
  rcases hm E hE with ⟨A, hA_meas, rfl⟩
  clear hm hE m
  have hE_meas : MeasurableSet ((fun ω ↦ (Q ω, Y ω)) ⁻¹' A) := hA_meas.preimage (hQ.prodMk hY)
  let Φ_map : Ω → α × (YType × ℝ) := fun ω ↦ (Q ω, (Y ω, S ω))
  have hΦ_meas : Measurable Φ_map := hQ.prodMk (hY.prodMk hS)
  have hPQ : IsProbabilityMeasure (P.map Q) :=
    Measure.isProbabilityMeasure_map_iff hQ.aemeasurable |>.mpr inferInstance
  have hΦ_law : P.map Φ_map = (P.map Q).prod (H.compProd Ψ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hQ.aemeasurable (hY.prodMk hS).aemeasurable).mp
      hindep, hlaw.map_eq]
  let S_AB : Set (α × (YType × ℝ)) := {p | (p.1, p.2.1) ∈ A ∧ p.2.2 ∈ B}
  let S_A : Set (α × (YType × ℝ)) := {p | (p.1, p.2.1) ∈ A}
  have hSAB_meas : MeasurableSet S_AB :=
    (hA_meas.preimage (by fun_prop)).inter (hB.preimage (by fun_prop))
  have hSA_meas : MeasurableSet S_A := hA_meas.preimage (by fun_prop)
  have hpre_AB : (fun ω ↦ (Q ω, Y ω)) ⁻¹' A ∩ S ⁻¹' B = Φ_map ⁻¹' S_AB := rfl
  rw [hpre_AB, ← Measure.map_apply hΦ_meas hSAB_meas, hΦ_law, ← lintegral_indicator_one hSAB_meas,
    lintegral_prod _ (by fun_prop)]
  have hinner : ∀ q : α,
      (∫⁻ ys : YType × ℝ, S_AB.indicator 1 (q, ys) ∂H.compProd Ψ) =
        ∫⁻ ys : YType × ℝ, S_A.indicator (fun p ↦ Ψ p.2.1 B) (q, ys) ∂H.compProd Ψ := fun q ↦ by
    have hf1 : Measurable
        (fun ys : YType × ℝ ↦ S_AB.indicator (1 : α × (YType × ℝ) → ℝ≥0∞) (q, ys)) :=
      (Measurable.indicator (measurable_const : Measurable (1 : α × (YType × ℝ) → ℝ≥0∞))
        hSAB_meas).comp (measurable_const.prodMk measurable_id)
    have hf2 : Measurable
        (fun ys : YType × ℝ ↦ S_A.indicator (fun p ↦ Ψ p.2.1 B) (q, ys)) :=
      (Measurable.indicator ((Kernel.measurable_coe Ψ hB).comp (by fun_prop)) hSA_meas).comp
        (measurable_const.prodMk measurable_id)
    rw [Measure.lintegral_compProd hf1, Measure.lintegral_compProd hf2]
    refine lintegral_congr fun y ↦ ?_
    by_cases hqy : (q, y) ∈ A
    · have h1 : (fun s : ℝ ↦ S_AB.indicator (1 : α × (YType × ℝ) → ℝ≥0∞) (q, (y, s))) =
          B.indicator 1 := by
        ext s; by_cases hs : s ∈ B <;> simp [S_AB, hqy, hs]
      have h2 : (fun s : ℝ ↦ S_A.indicator (fun p ↦ Ψ p.2.1 B) (q, (y, s))) =
          fun _ ↦ Ψ y B := by ext s; simp [S_A, hqy]
      rw [h1, h2, lintegral_indicator_one hB, lintegral_const, measure_univ, mul_one]
    · have h1 : (fun s : ℝ ↦ S_AB.indicator (1 : α × (YType × ℝ) → ℝ≥0∞) (q, (y, s))) = 0 := by
        ext s; simp [S_AB, hqy]
      have h2 : (fun s : ℝ ↦ S_A.indicator (fun p ↦ Ψ p.2.1 B) (q, (y, s))) = 0 := by
        ext s; simp [S_A, hqy]
      rw [h1, h2]
  simp_rw [hinner]
  have hg_meas : Measurable (S_A.indicator fun p : α × (YType × ℝ) ↦ Ψ p.2.1 B) :=
    Measurable.indicator ((Kernel.measurable_coe Ψ hB).comp (by fun_prop)) hSA_meas
  rw [← lintegral_prod _ hg_meas.aemeasurable, ← hΦ_law, lintegral_map hg_meas hΦ_meas,
    ← lintegral_indicator hE_meas]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : (Q ω, Y ω) ∈ A <;> simp [S_A, Φ_map, hω]

/-! ### Part 1: Independent-Primitive & Canonical `BaselineModel` Constructors -/

namespace BaselineModel

section OfIndepPrimitives

variable {Ω : Type*} [MeasurableSpace Ω]
  {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
  {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
  (P : Measure Ω) [hP : IsProbabilityMeasure P]
  [hH : IsProbabilityMeasure H] [hΨ : IsMarkovKernel Ψ] (hx : 0 < x)
  (hΨ_pos : ∀ y : YType, Ψ y (Set.Iic 0) = 0) (hΦ : Measurable (Function.uncurry Φ))
  (T : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → YType) (S : ℕ → Ω → ℝ)
  (hT_meas : ∀ n, Measurable (T n)) (hY_meas : ∀ n, Measurable (Y n))
  (hS_meas : ∀ n, Measurable (S n))
  (hT_valid : ∀ᵐ ω ∂P, IsValidArrivalSeq (fun n ↦ T n ω))
  (h_indep : IndepFun (fun ω n ↦ (Y n ω, S n ω)) (fun ω n ↦ T n ω) P)
  (h_law : HasLaw (fun ω n ↦ (Y n ω, S n ω))
    (Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ) P)

/-- Construct a `BaselineModel` on any probability space `(Ω, P)` carrying a valid arrival sequence
`T` independent of an i.i.d. type-and-service sequence `(Y_n, S_n)` with common joint law
`H.compProd Ψ`. -/
noncomputable def ofIndepPrimitives : BaselineModel Ω YType H Ψ Φ x where
  P := P
  isProb := hP
  hx := hx
  hH := hH
  hΨ := hΨ
  hΨ_pos := hΨ_pos
  hΦ := hΦ
  T := T
  Y := Y
  S := S
  hT_meas := hT_meas
  hY_meas := hY_meas
  hS_meas := hS_meas
  hT_valid := hT_valid
  hA1 := fun n E hE B hB ↦ by
    have hYS_meas : ∀ k, Measurable (fun ω ↦ (Y k ω, S k ω)) :=
      fun k ↦ (hY_meas k).prodMk (hS_meas k)
    rcases hasLaw_and_prefix_indep_of_infinitePi hYS_meas h_law with ⟨hYS_coord, hYS_pref⟩
    let Q : Ω → (ℕ → ℝ≥0) × (Fin n → YType × ℝ) :=
      fun ω ↦ (fun k ↦ T k ω, fun j ↦ (Y j.1 ω, S j.1 ω))
    have hQ_indep : IndepFun Q (fun ω ↦ (Y n ω, S n ω)) P :=
      indepFun_prod_of_indepFun (measurable_pi_iff.mpr hT_meas)
        (measurable_pi_iff.mpr hYS_meas)
        (measurable_pi_iff.mpr fun j : Fin n ↦ measurable_pi_apply j.1)
        (measurable_pi_apply n) h_indep.symm (hYS_pref n)
    have hY_law : HasLaw (Y n) H P :=
      (⟨measurable_fst.aemeasurable, Measure.fst_compProd H Ψ⟩ :
        HasLaw Prod.fst H (H.compProd Ψ)).comp (hYS_coord n)
    have hm : baselineTypePastSigma T Y S n ≤ MeasurableSpace.comap Q inferInstance := by
      rw [baselineTypePastSigma_def]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [arrivalSigma_eq_comap_pi]
        exact comap_le_comap_of_measurable (g := Prod.fst) measurable_fst fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun q : (ℕ → ℝ≥0) × (Fin n → YType × ℝ) ↦ (q.2 j).2) (by fun_prop) fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun q : (ℕ → ℝ≥0) × (Fin n → YType × ℝ) ↦ (q.2 j).1) (by fun_prop) fun _ ↦ rfl
    exact measure_inter_eq_mul_of_indepFun_hasLaw (hY_meas n)
      (hQ_indep.comp measurable_id measurable_fst) hY_law hm hE hB
  hA3 := fun n E hE B hB ↦ by
    have hYS_meas : ∀ k, Measurable (fun ω ↦ (Y k ω, S k ω)) :=
      fun k ↦ (hY_meas k).prodMk (hS_meas k)
    rcases hasLaw_and_prefix_indep_of_infinitePi hYS_meas h_law with ⟨hYS_coord, hYS_pref⟩
    let Q : Ω → (ℕ → ℝ≥0) × (Fin n → YType × ℝ) :=
      fun ω ↦ (fun k ↦ T k ω, fun j ↦ (Y j.1 ω, S j.1 ω))
    have hQ_meas : Measurable Q :=
      (measurable_pi_iff.mpr hT_meas).prodMk (measurable_pi_iff.mpr fun j ↦ hYS_meas j.1)
    have hQ_indep : IndepFun Q (fun ω ↦ (Y n ω, S n ω)) P :=
      indepFun_prod_of_indepFun (measurable_pi_iff.mpr hT_meas)
        (measurable_pi_iff.mpr hYS_meas)
        (measurable_pi_iff.mpr fun j : Fin n ↦ measurable_pi_apply j.1)
        (measurable_pi_apply n) h_indep.symm (hYS_pref n)
    have hm : baselineServicePastSigma x Φ T Y S n ≤
        MeasurableSpace.comap (fun ω ↦ (Q ω, Y n ω)) inferInstance := by
      refine (baselineServicePastSigma_le_past x hΦ T Y S n).trans (sup_le (sup_le ?_ ?_) ?_)
      · rw [arrivalSigma_eq_comap_pi]
        exact comap_le_comap_of_measurable (g := fun p ↦ p.1.1) (by fun_prop) fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun p : ((ℕ → ℝ≥0) × (Fin n → YType × ℝ)) × YType ↦ (p.1.2 j).2)
          (by fun_prop) fun _ ↦ rfl
      · refine iSup_le fun j ↦ ?_
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hlt | heq
        · exact comap_le_comap_of_measurable
            (g := fun p : ((ℕ → ℝ≥0) × (Fin n → YType × ℝ)) × YType ↦ (p.1.2 ⟨j.1, hlt⟩).1)
            (by fun_prop) fun _ ↦ rfl
        · rw [heq]
          exact comap_le_comap_of_measurable (g := Prod.snd) measurable_snd fun _ ↦ rfl
    exact measure_inter_snd_eq_setLIntegral_of_indepFun_compProd hQ_meas (hY_meas n) (hS_meas n)
      hQ_indep (hYS_coord n) hm hE hB

@[simp] theorem ofIndepPrimitives_P :
    (ofIndepPrimitives P hx hΨ_pos hΦ T Y S hT_meas hY_meas hS_meas hT_valid h_indep h_law).P =
      P := by rfl

@[simp] theorem ofIndepPrimitives_T :
    (ofIndepPrimitives P hx hΨ_pos hΦ T Y S hT_meas hY_meas hS_meas hT_valid h_indep h_law).T =
      T := by rfl

@[simp] theorem ofIndepPrimitives_Y :
    (ofIndepPrimitives P hx hΨ_pos hΦ T Y S hT_meas hY_meas hS_meas hT_valid h_indep h_law).Y =
      Y := by rfl

@[simp] theorem ofIndepPrimitives_S :
    (ofIndepPrimitives P hx hΨ_pos hΦ T Y S hT_meas hY_meas hS_meas hT_valid h_indep h_law).S =
      S := by rfl

end OfIndepPrimitives

section Canonical

variable {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
  {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
  (μ_T : Measure (ℕ → ℝ≥0)) [IsProbabilityMeasure μ_T]
  [IsProbabilityMeasure H] [IsMarkovKernel Ψ] (hx : 0 < x)
  (hΨ_pos : ∀ y : YType, Ψ y (Set.Iic 0) = 0) (hΦ : Measurable (Function.uncurry Φ))
  (hμ_valid : ∀ᵐ τ ∂μ_T, IsValidArrivalSeq τ)

/-- Canonical product-space `BaselineModel` on `(ℕ → ℝ≥0) × (ℕ → YType × ℝ)` equipped with
`μ_T.prod (Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ)` for any arrival law `μ_T` concentrated on
`IsValidArrivalSeq`. -/
noncomputable def canonicalOfArrivalLaw :
    BaselineModel ((ℕ → ℝ≥0) × (ℕ → YType × ℝ)) YType H Ψ Φ x :=
  ofIndepPrimitives
    (μ_T.prod (Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ)) hx hΨ_pos hΦ
    (fun n ω ↦ ω.1 n) (fun n ω ↦ (ω.2 n).1) (fun n ω ↦ (ω.2 n).2)
    (fun n ↦ (measurable_pi_apply n).comp measurable_fst)
    (fun n ↦ measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd))
    (fun n ↦ measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd))
    (ae_fst_of_prod _ measurableSet_isValidArrivalSeq hμ_valid)
    (indepFun_prod measurable_id measurable_id).symm
    ⟨measurable_snd.aemeasurable, map_snd_prod μ_T _⟩

@[simp] theorem canonicalOfArrivalLaw_P :
    (canonicalOfArrivalLaw (H := H) (Ψ := Ψ) (Φ := Φ) (x := x)
      μ_T hx hΨ_pos hΦ hμ_valid).P =
      μ_T.prod (Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ) := by
  unfold canonicalOfArrivalLaw; simp

@[simp] theorem canonicalOfArrivalLaw_T (n : ℕ) (ω : (ℕ → ℝ≥0) × (ℕ → YType × ℝ)) :
    (canonicalOfArrivalLaw (H := H) (Ψ := Ψ) (Φ := Φ) (x := x)
      μ_T hx hΨ_pos hΦ hμ_valid).T n ω = ω.1 n := by
  unfold canonicalOfArrivalLaw; simp

@[simp] theorem canonicalOfArrivalLaw_Y (n : ℕ) (ω : (ℕ → ℝ≥0) × (ℕ → YType × ℝ)) :
    (canonicalOfArrivalLaw (H := H) (Ψ := Ψ) (Φ := Φ) (x := x)
      μ_T hx hΨ_pos hΦ hμ_valid).Y n ω = (ω.2 n).1 := by
  unfold canonicalOfArrivalLaw; simp

@[simp] theorem canonicalOfArrivalLaw_S (n : ℕ) (ω : (ℕ → ℝ≥0) × (ℕ → YType × ℝ)) :
    (canonicalOfArrivalLaw (H := H) (Ψ := Ψ) (Φ := Φ) (x := x)
      μ_T hx hΨ_pos hΦ hμ_valid).S n ω = (ω.2 n).2 := by
  unfold canonicalOfArrivalLaw; simp

/-- The arrival-epoch sequence of `canonicalOfArrivalLaw` has marginal distribution `μ_T`. -/
theorem map_arrival_canonicalOfArrivalLaw :
    let B := canonicalOfArrivalLaw (H := H) (Ψ := Ψ) (Φ := Φ) (x := x) μ_T hx hΨ_pos hΦ hμ_valid
    B.P.map (fun ω n ↦ B.T n ω) = μ_T := by
  dsimp only
  rw [canonicalOfArrivalLaw_P]
  simp only [canonicalOfArrivalLaw_T]
  exact Measure.fst_prod

end Canonical

end BaselineModel

/-! ### Part 2: Balking Service Non-Independence Witness -/

private lemma isValidArrivalSeq_natAddOne : IsValidArrivalSeq (fun n : ℕ ↦ (n : ℝ≥0) + 1) := by
  rw [isValidArrivalSeq_iff]
  refine ⟨fun n ↦ by positivity, strictMono_nat_of_lt_succ fun n ↦ ?_,
    tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
  · exact_mod_cast (by omega : n + 1 < n + 1 + 1)
  · rcases exists_nat_ge b with ⟨M, hM⟩
    exact ⟨M, fun n hn ↦ hM.trans ((Nat.cast_le.mpr hn).trans le_self_add)⟩

/-- Concrete witness showing that the baseline queueing assumptions together with a type-independent
service kernel do not force the full sequence of potential service requirements (including balking
customers) to be independent: when customer `0` balks (`Y_0 = false`), reusing `S_1 = S_0` while
drawing a fresh `S_1` when customer `0` joins (`Y_0 = true`) yields a valid `BaselineModel` with
`¬ IndepFun (B.S 0) (B.S 1) B.P`. -/
theorem exists_baselineModel_not_indepFun_service :
    let H : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    let Ψ : ProbabilityTheory.Kernel Bool ℝ :=
      ProbabilityTheory.Kernel.const Bool
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (B : BaselineModel Ω Bool H Ψ (fun y _ ↦ y) 2),
      IsTypeIndepKernel Ψ ∧
      (∀ n ω, B.T n ω = (n : ℝ≥0) + 1) ∧
      (∀ ω, B.Y 0 ω = false → B.joinDec 0 ω = false ∧ B.S 1 ω = B.S 0 ω) ∧
      ¬ ProbabilityTheory.IndepFun (B.S 0) (B.S 1) B.P := by
  let H : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  let Ψ₀ : Measure ℝ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  let Ψ : ProbabilityTheory.Kernel Bool ℝ := ProbabilityTheory.Kernel.const Bool Ψ₀
  let Φ : Bool → ℝ≥0 → Bool := fun y _ ↦ y
  have hH_prob : IsProbabilityMeasure H := ⟨by simp [H, ENNReal.inv_two_add_inv_two]⟩
  have hΨ₀_prob : IsProbabilityMeasure Ψ₀ := ⟨by simp [Ψ₀, ENNReal.inv_two_add_inv_two]⟩
  have hΨ_markov : IsMarkovKernel Ψ := inferInstance
  have hΨ_pos : ∀ y : Bool, Ψ y (Set.Iic 0) = 0 := fun _ ↦ by
    have h1 : (1 : ℝ) ∉ Set.Iic (0 : ℝ) := by simp
    have h2 : (2 : ℝ) ∉ Set.Iic (0 : ℝ) := by simp
    simp [Ψ, Ψ₀, Measure.dirac_apply' _ measurableSet_Iic, h1, h2]
  have hΦ_meas : Measurable (Function.uncurry Φ) := measurable_fst
  let μY : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ H
  let μS : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Ψ₀
  let Ω := (ℕ → Bool) × (ℕ → ℝ)
  let P : Measure Ω := μY.prod μS
  let T : ℕ → Ω → ℝ≥0 := fun n _ ↦ (n : ℝ≥0) + 1
  let Y : ℕ → Ω → Bool := fun n ω ↦ ω.1 n
  let S : ℕ → Ω → ℝ
    | 0, ω => ω.2 0
    | 1, ω => if ω.1 0 = true then ω.2 1 else ω.2 0
    | n + 2, ω => ω.2 (n + 2)
  have hT_meas : ∀ n, Measurable (T n) := fun _ ↦ measurable_const
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hSraw_meas : ∀ n, Measurable (fun ω : Ω ↦ ω.2 n) :=
    fun n ↦ (measurable_pi_apply n).comp measurable_snd
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦ by
    cases n with
    | zero => exact hSraw_meas 0
    | succ m =>
      cases m with
      | zero =>
        exact Measurable.ite ((MeasurableSet.singleton true).preimage (hY_meas 0))
          (hSraw_meas 1) (hSraw_meas 0)
      | succ k => exact hSraw_meas (k + 2)
  have hYS_indep : IndepFun (Prod.fst : Ω → ℕ → Bool) Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have hY_law_all : HasLaw (fun ω : Ω ↦ fun n ↦ ω.1 n) μY P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hS_law_all : HasLaw (fun ω : Ω ↦ fun n ↦ ω.2 n) μS P :=
    ⟨measurable_snd.aemeasurable, map_snd_prod μY μS⟩
  rcases hasLaw_and_prefix_indep_of_infinitePi hY_meas hY_law_all with ⟨hY_coord, hY_pref⟩
  rcases hasLaw_and_prefix_indep_of_infinitePi hSraw_meas hS_law_all with ⟨hSraw_coord, hSraw_pref⟩
  have hA1 : ∀ (n : ℕ) ⦃E : Set Ω⦄, MeasurableSet[baselineTypePastSigma T Y S n] E →
      ∀ ⦃B : Set Bool⦄, MeasurableSet B → P (E ∩ Y n ⁻¹' B) = P E * H B := by
    intro n E hE B hB
    let Q : Ω → (ℕ → ℝ) × (Fin n → Bool) := fun ω ↦ (ω.2, fun j ↦ ω.1 j.1)
    have hQ_indep : IndepFun Q (Y n) P :=
      indepFun_prod_of_indepFun measurable_snd measurable_fst
        (measurable_pi_iff.mpr fun j : Fin n ↦ measurable_pi_apply j.1)
        (measurable_pi_apply n) hYS_indep.symm (hY_pref n)
    have hm : baselineTypePastSigma T Y S n ≤ MeasurableSpace.comap Q inferInstance := by
      rw [baselineTypePastSigma_def]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [arrivalSigma_def]
        exact iSup_le fun k ↦ comap_le_comap_of_measurable
          (g := fun _ ↦ (k : ℝ≥0) + 1) measurable_const fun _ ↦ rfl
      · refine iSup_le fun j ↦ ?_
        rcases j with ⟨j, hj⟩
        cases j with
        | zero =>
          exact comap_le_comap_of_measurable
            (g := fun q : (ℕ → ℝ) × (Fin n → Bool) ↦ q.1 0) (by fun_prop) fun _ ↦ rfl
        | succ m =>
          cases m with
          | zero =>
            have h0 : 0 < n := Nat.zero_lt_of_lt hj
            have hg : Measurable (fun q : (ℕ → ℝ) × (Fin n → Bool) ↦
                if q.2 ⟨0, h0⟩ = true then q.1 1 else q.1 0) :=
              Measurable.ite ((MeasurableSet.singleton true).preimage (by fun_prop))
                (by fun_prop) (by fun_prop)
            exact comap_le_comap_of_measurable hg fun _ ↦ rfl
          | succ k =>
            exact comap_le_comap_of_measurable
              (g := fun q : (ℕ → ℝ) × (Fin n → Bool) ↦ q.1 (k + 2)) (by fun_prop) fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun q : (ℕ → ℝ) × (Fin n → Bool) ↦ q.2 j) (by fun_prop) fun _ ↦ rfl
    exact measure_inter_eq_mul_of_indepFun_hasLaw (hY_meas n) hQ_indep (hY_coord n) hm hE hB
  have hA3 : ∀ (n : ℕ) ⦃E : Set Ω⦄, MeasurableSet[baselineServicePastSigma 2 Φ T Y S n] E →
      ∀ ⦃B : Set ℝ⦄, MeasurableSet B → P (E ∩ S n ⁻¹' B) = ∫⁻ ω in E, Ψ (Y n ω) B ∂P := by
    intro n E hE B hB
    have hE_meas : MeasurableSet E :=
      baselineServicePastSigma_le 2 hΦ_meas hT_meas hY_meas hS_meas n E hE
    have hrhs : (∫⁻ ω in E, Ψ (Y n ω) B ∂P) = P E * Ψ₀ B := by simp [Ψ, mul_comm]
    rw [hrhs]
    cases n with
    | zero =>
      have hm0 : baselineServicePastSigma 2 Φ T Y S 0 ≤
          MeasurableSpace.comap (Prod.fst : Ω → ℕ → Bool) inferInstance := by
        refine (baselineServicePastSigma_le_past 2 hΦ_meas T Y S 0).trans
          (sup_le (sup_le ?_ ?_) ?_)
        · rw [arrivalSigma_def]
          exact iSup_le fun k ↦ comap_le_comap_of_measurable
            (g := fun _ ↦ (k : ℝ≥0) + 1) measurable_const fun _ ↦ rfl
        · exact iSup_le fun j ↦ j.elim0
        · exact iSup_le fun j ↦ comap_le_comap_of_measurable
            (g := fun yb : ℕ → Bool ↦ yb j.1) (measurable_pi_apply j.1) fun _ ↦ rfl
      exact measure_inter_eq_mul_of_indepFun_hasLaw (hS_meas 0)
        (hYS_indep.comp measurable_id (measurable_pi_apply 0)) (hSraw_coord 0) hm0 hE hB
    | succ m =>
      cases m with
      | zero =>
        let G : Ω → ℝ × Bool × Bool :=
          fun ω ↦ (if ω.1 0 = true then max (ω.2 0) 0 else 0, ω.1 0, ω.1 1)
        have hm1 : baselineServicePastSigma 2 Φ T Y S 1 ≤
            MeasurableSpace.comap G inferInstance := by
          rw [baselineServicePastSigma_def]
          refine sup_le (sup_le ?_ ?_) ?_
          · rw [arrivalSigma_def]
            exact iSup_le fun k ↦ comap_le_comap_of_measurable
              (g := fun _ ↦ (k : ℝ≥0) + 1) measurable_const fun _ ↦ rfl
          · have hmap_meas : Measurable (fun g : ℝ × Bool × Bool ↦
                truncatedWorkloadFromPrefix 2 1
                  (fun k ↦ (k : ℝ≥0) + 1, fun _ : Fin 1 ↦ g.1)) :=
              (measurable_truncatedWorkloadFromPrefix 2 1).comp
                (measurable_const.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_fst))
            refine comap_le_comap_of_measurable hmap_meas fun ω ↦
              (truncateBefore_workloadPath_eq_truncatedWorkloadFromPrefix 2 (fun k ↦ T k ω)
                (baselineJumpRec_nonneg 2 Φ (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω))
                1).trans ?_
            congr 2; ext ⟨k, hk⟩
            obtain rfl : k = 0 := by omega
            rw [baselineJumpRec_apply, baselineJoinRec_eq]
          · refine iSup_le fun j ↦ ?_
            rcases j with ⟨j, hj⟩
            obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
            · exact comap_le_comap_of_measurable
                (g := fun g : ℝ × Bool × Bool ↦ g.2.1) (by fun_prop) fun _ ↦ rfl
            · exact comap_le_comap_of_measurable
                (g := fun g : ℝ × Bool × Bool ↦ g.2.2) (by fun_prop) fun _ ↦ rfl
        rcases hm1 E hE with ⟨A, hA_meas, rfl⟩
        let E_t : Set Ω := {ω | (max (ω.2 0) 0, true, ω.1 1) ∈ A ∧ ω.1 0 = true}
        let E_f : Set Ω := {ω | (0, false, ω.1 1) ∈ A ∧ ω.1 0 = false}
        have hEt_eq : G ⁻¹' A ∩ {ω | ω.1 0 = true} = E_t := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, G, E_t]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [h2] using h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by simpa [h2] using h1, h2⟩⟩
        have hEf_eq : G ⁻¹' A ∩ {ω | ω.1 0 = false} = E_f := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, G, E_f]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [h2] using h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by simpa [h2] using h1, h2⟩⟩
        have hdisj_E : Disjoint E_t E_f := Set.disjoint_left.mpr fun _ ht hf ↦
          Bool.false_ne_true (hf.2.symm.trans ht.2)
        have hEf_meas : MeasurableSet E_f := by
          rw [← hEf_eq]
          exact hE_meas.inter ((MeasurableSet.singleton false).preimage (hY_meas 0))
        have hE_union : G ⁻¹' A = E_t ∪ E_f := by
          ext ω; rw [← hEt_eq, ← hEf_eq]; cases h0 : ω.1 0 <;> simp [h0]
        have hInter_union : G ⁻¹' A ∩ S 1 ⁻¹' B =
            (E_t ∩ (fun ω : Ω ↦ ω.2 1) ⁻¹' B) ∪ (E_f ∩ (fun ω : Ω ↦ ω.2 0) ⁻¹' B) := by
          ext ω; rw [hE_union]; cases h0 : ω.1 0 <;> simp [S, E_t, E_f, h0]
        have hdisj_inter : Disjoint (E_t ∩ (fun ω : Ω ↦ ω.2 1) ⁻¹' B)
            (E_f ∩ (fun ω : Ω ↦ ω.2 0) ⁻¹' B) :=
          hdisj_E.mono Set.inter_subset_left Set.inter_subset_left
        let Qt : Ω → (ℕ → Bool) × (Fin 1 → ℝ) := fun ω ↦ (ω.1, fun j ↦ ω.2 j.1)
        have hQt_indep : IndepFun Qt (fun ω : Ω ↦ ω.2 1) P :=
          indepFun_prod_of_indepFun measurable_fst measurable_snd
            (measurable_pi_iff.mpr fun j : Fin 1 ↦ measurable_pi_apply j.1)
            (measurable_pi_apply 1) hYS_indep (hSraw_pref 1)
        have hEt_comap : MeasurableSet[MeasurableSpace.comap Qt inferInstance] E_t :=
          ⟨{q : (ℕ → Bool) × (Fin 1 → ℝ) |
              (max (q.2 ⟨0, Nat.zero_lt_one⟩) 0, true, q.1 1) ∈ A ∧ q.1 0 = true},
            (hA_meas.preimage (by fun_prop)).inter
              ((MeasurableSet.singleton true).preimage (by fun_prop)), rfl⟩
        have hEf_comap : MeasurableSet[MeasurableSpace.comap (Prod.fst : Ω → ℕ → Bool)
            inferInstance] E_f :=
          ⟨{yb : ℕ → Bool | ((0 : ℝ), false, yb 1) ∈ A ∧ yb 0 = false},
            (hA_meas.preimage (by fun_prop)).inter
              ((MeasurableSet.singleton false).preimage (by fun_prop)), rfl⟩
        have hPt : P (E_t ∩ (fun ω : Ω ↦ ω.2 1) ⁻¹' B) = P E_t * Ψ₀ B :=
          measure_inter_eq_mul_of_indepFun_hasLaw (hSraw_meas 1) hQt_indep (hSraw_coord 1)
            le_rfl hEt_comap hB
        have hPf : P (E_f ∩ (fun ω : Ω ↦ ω.2 0) ⁻¹' B) = P E_f * Ψ₀ B :=
          measure_inter_eq_mul_of_indepFun_hasLaw (hSraw_meas 0)
            (hYS_indep.comp measurable_id (measurable_pi_apply 0)) (hSraw_coord 0)
            le_rfl hEf_comap hB
        rw [hInter_union, measure_union hdisj_inter (hEf_meas.inter (hB.preimage (hSraw_meas 0))),
          hPt, hPf, ← add_mul, ← measure_union hdisj_E hEf_meas, ← hE_union]
      | succ k =>
        let Qk : Ω → (ℕ → Bool) × (Fin (k + 2) → ℝ) := fun ω ↦ (ω.1, fun j ↦ ω.2 j.1)
        have hQk_indep : IndepFun Qk (S (k + 2)) P :=
          indepFun_prod_of_indepFun measurable_fst measurable_snd
            (measurable_pi_iff.mpr fun j : Fin (k + 2) ↦ measurable_pi_apply j.1)
            (measurable_pi_apply (k + 2)) hYS_indep (hSraw_pref (k + 2))
        have hmk : baselineServicePastSigma 2 Φ T Y S (k + 2) ≤
            MeasurableSpace.comap Qk inferInstance := by
          refine (baselineServicePastSigma_le_past 2 hΦ_meas T Y S (k + 2)).trans
            (sup_le (sup_le ?_ ?_) ?_)
          · rw [arrivalSigma_def]
            exact iSup_le fun i ↦ comap_le_comap_of_measurable
              (g := fun _ ↦ (i : ℝ≥0) + 1) measurable_const fun _ ↦ rfl
          · refine iSup_le fun j ↦ ?_
            rcases j with ⟨j, hj⟩
            cases j with
            | zero =>
              exact comap_le_comap_of_measurable
                (g := fun q : (ℕ → Bool) × (Fin (k + 2) → ℝ) ↦ q.2 ⟨0, by omega⟩)
                (by fun_prop) fun _ ↦ rfl
            | succ r =>
              cases r with
              | zero =>
                have hg : Measurable (fun q : (ℕ → Bool) × (Fin (k + 2) → ℝ) ↦
                    if q.1 0 = true then q.2 ⟨1, by omega⟩ else q.2 ⟨0, by omega⟩) :=
                  Measurable.ite ((MeasurableSet.singleton true).preimage (by fun_prop))
                    (by fun_prop) (by fun_prop)
                exact comap_le_comap_of_measurable hg fun _ ↦ rfl
              | succ l =>
                exact comap_le_comap_of_measurable
                  (g := fun q : (ℕ → Bool) × (Fin (k + 2) → ℝ) ↦ q.2 ⟨l + 2, hj⟩)
                  (by fun_prop) fun _ ↦ rfl
          · exact iSup_le fun j ↦ comap_le_comap_of_measurable
              (g := fun q : (ℕ → Bool) × (Fin (k + 2) → ℝ) ↦ q.1 j.1) (by fun_prop) fun _ ↦ rfl
        exact measure_inter_eq_mul_of_indepFun_hasLaw (hS_meas (k + 2)) hQk_indep
          (hSraw_coord (k + 2)) hmk hE hB
  let B_model : BaselineModel Ω Bool H Ψ Φ 2 :=
    { P := P
      isProb := inferInstance
      hx := zero_lt_two
      hH := hH_prob
      hΨ := hΨ_markov
      hΨ_pos := hΨ_pos
      hΦ := hΦ_meas
      T := T
      Y := Y
      S := S
      hT_meas := hT_meas
      hY_meas := hY_meas
      hS_meas := hS_meas
      hT_valid := Filter.Eventually.of_forall fun _ ↦ isValidArrivalSeq_natAddOne
      hA1 := hA1
      hA3 := hA3 }
  refine ⟨Ω, inferInstance, B_model, ?_, fun _ _ ↦ rfl, fun ω hy0 ↦ ?_, ?_⟩
  · exact isTypeIndepKernel_iff.mpr ⟨Ψ₀, fun _ ↦ rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [BaselineModel.joinDec_apply, baselineJoinRec_eq]
      exact hy0
    · change (if ω.1 0 = true then ω.2 1 else ω.2 0) = ω.2 0
      change ω.1 0 = false at hy0
      simp [hy0]
  · intro hind
    have hΨ₀_1 : Ψ₀ {1} = 2⁻¹ := by simp [Ψ₀]
    have hΨ₀_2 : Ψ₀ {2} = 2⁻¹ := by simp [Ψ₀]
    have hH_true : H {true} = 2⁻¹ := by
      simp [H, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    have hPS0 : P (S 0 ⁻¹' {1}) = 2⁻¹ := by
      rw [← Measure.map_apply (hS_meas 0) (MeasurableSet.singleton 1), (hSraw_coord 0).map_eq,
        hΨ₀_1]
    have hPS1 : P (S 1 ⁻¹' {2}) = 2⁻¹ := by
      rw [← Measure.map_apply (hS_meas 1) (MeasurableSet.singleton 2),
        (B_model.hasLaw_S 1).map_eq, Measure.bind_apply (MeasurableSet.singleton 2)
          Ψ.aemeasurable, show (fun y : Bool ↦ Ψ y {2}) = fun _ ↦ (2⁻¹ : ℝ≥0∞) from
          funext fun _ ↦ hΨ₀_2, lintegral_const, measure_univ, mul_one]
    have hY_cyl : μY ((fun yb : ℕ → Bool ↦ yb 0) ⁻¹' {true}) = 2⁻¹ := by
      rw [← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton true),
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ H) 0, hH_true]
    have hS_cyl : μS (Set.pi ({0, 1} : Finset ℕ)
        (fun i ↦ if i = 0 then {(1 : ℝ)} else {(2 : ℝ)})) = 2⁻¹ * 2⁻¹ := by
      rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ Ψ₀)
        fun i _ ↦ by by_cases hi : i = 0 <;> simp [hi]]
      simp [hΨ₀_1, hΨ₀_2]
    have hprod_val : P (S 0 ⁻¹' {(1 : ℝ)} ∩ S 1 ⁻¹' {(2 : ℝ)}) = 2⁻¹ * (2⁻¹ * 2⁻¹) := by
      have hp : S 0 ⁻¹' {(1 : ℝ)} ∩ S 1 ⁻¹' {(2 : ℝ)} =
          ((fun yb : ℕ → Bool ↦ yb 0) ⁻¹' {true}) ×ˢ
            Set.pi ({0, 1} : Finset ℕ) (fun i ↦ if i = 0 then {(1 : ℝ)} else {(2 : ℝ)}) := by
        ext ⟨yb, sb⟩
        change (S 0 (yb, sb) = 1 ∧ S 1 (yb, sb) = 2) ↔
          yb 0 = true ∧ ∀ i ∈ ({0, 1} : Finset ℕ), sb i ∈ if i = 0 then {(1 : ℝ)} else {(2 : ℝ)}
        cases h0 : yb 0
        · refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by simp at h⟩
          have hs1 : S 1 (yb, sb) = sb 0 := by simp [S, h0]
          have hs0 : S 0 (yb, sb) = sb 0 := rfl
          linarith
        · simp [S, h0]
      rw [hp, Measure.prod_prod, hY_cyl, hS_cyl]
    have hind_eq : P (S 0 ⁻¹' {(1 : ℝ)} ∩ S 1 ⁻¹' {(2 : ℝ)}) =
        P (S 0 ⁻¹' {(1 : ℝ)}) * P (S 1 ⁻¹' {(2 : ℝ)}) :=
      hind.meas_inter ⟨{1}, MeasurableSet.singleton 1, rfl⟩ ⟨{2}, MeasurableSet.singleton 2, rfl⟩
    rw [hprod_val, hPS0, hPS1] at hind_eq
    have htoR := congrArg ENNReal.toReal hind_eq
    norm_num at htoR

/-! ### Part 3: Independent-Primitive, Thinning & Canonical `ControlledModel` Constructors -/

/-- Exogenous Lewis–Shedler thinning admission rule `decide (z ≤ lam t / rateBound)`. -/
noncomputable def thinningDecision (rateBound : ℝ) (lam : ℝ≥0 → ℝ) (t : ℝ≥0) (z : ℝ) : Bool :=
  decide (z ≤ lam t / rateBound)

theorem thinningDecision_def (rateBound : ℝ) (lam : ℝ≥0 → ℝ) :
    thinningDecision rateBound lam = fun t z ↦ decide (z ≤ lam t / rateBound) := by rfl

@[simp, grind =] theorem thinningDecision_apply (rateBound : ℝ) (lam : ℝ≥0 → ℝ) (t : ℝ≥0)
    (z : ℝ) : thinningDecision rateBound lam t z = decide (z ≤ lam t / rateBound) := by rfl

/-- Joint Borel measurability of `thinningDecision rateBound lam` for Borel-measurable `lam`. -/
@[fun_prop] theorem measurable_uncurry_thinningDecision (rateBound : ℝ) {lam : ℝ≥0 → ℝ}
    (hlam : Measurable lam) : Measurable (Function.uncurry (thinningDecision rateBound lam)) := by
  have hset : MeasurableSet {p : ℝ≥0 × ℝ | p.2 ≤ lam p.1 / rateBound} :=
    measurableSet_le measurable_snd ((hlam.comp measurable_fst).div measurable_const)
  have heq : Function.uncurry (thinningDecision rateBound lam) =
      {p : ℝ≥0 × ℝ | p.2 ≤ lam p.1 / rateBound}.piecewise (fun _ ↦ true) (fun _ ↦ false) := by
    ext p; by_cases hp : p.2 ≤ lam p.1 / rateBound <;> simp [Function.uncurry, hp]
  rw [heq]
  exact Measurable.piecewise hset measurable_const measurable_const

namespace ControlledModel

section OfIndepPolicy

variable {Ω' : Type*} [MeasurableSpace Ω']
  {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
  {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
  (P : Measure Ω') [hP : IsProbabilityMeasure P]
  [hH : IsProbabilityMeasure H] [hΨ : IsMarkovKernel Ψ] (hx : 0 < x)
  (hΨ_pos : ∀ y : YType, Ψ y (Set.Iic 0) = 0) (hΦ : Measurable (Function.uncurry Φ))
  (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (hg : ∀ n, Measurable (g n))
  (T : ℕ → Ω' → ℝ≥0) (Y : ℕ → Ω' → YType) (S Z : ℕ → Ω' → ℝ)
  (hT_meas : ∀ n, Measurable (T n)) (hY_meas : ∀ n, Measurable (Y n))
  (hS_meas : ∀ n, Measurable (S n)) (hZ_meas : ∀ n, Measurable (Z n))
  (hT_valid : ∀ᵐ ω ∂P, IsValidArrivalSeq (fun n ↦ T n ω))
  (h_indep_T : IndepFun (fun ω n ↦ T n ω)
    (fun ω ↦ (fun n ↦ (Y n ω, S n ω), fun n ↦ Z n ω)) P)
  (h_indep_YS_Z : IndepFun (fun ω n ↦ (Y n ω, S n ω)) (fun ω n ↦ Z n ω) P)
  (h_law_YS : HasLaw (fun ω n ↦ (Y n ω, S n ω))
    (Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ) P)
  (h_law_Z : HasLaw (fun ω n ↦ Z n ω)
    (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) P)

/-- Construct a `ControlledModel` on any probability space `(Ω', P)` carrying mutually independent
valid arrival epochs `T`, i.i.d. `(Y_n, S_n)` pairs of law `H.compProd Ψ`, and i.i.d.
`Uniform(0, 1)` randomization variables `Z_n`, driven by any sequence of Borel-measurable policy
functions `g_n`. -/
noncomputable def ofIndepPolicy : ControlledModel Ω' YType H Ψ Φ x where
  P := P
  isProb := hP
  hx := hx
  hH := hH
  hΨ := hΨ
  hΨ_pos := hΨ_pos
  hΦ := hΦ
  T := T
  Y := Y
  S := S
  Z := Z
  J := fun n ω ↦ ctrlPolicyAdmRec x Φ g (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω)
    (fun k ↦ Z k ω) n
  hT_meas := hT_meas
  hY_meas := hY_meas
  hS_meas := hS_meas
  hZ_meas := hZ_meas
  hJ_meas := fun n ↦ measurable_ctrlPolicyAdmRec_of_prefix x hΦ hg hT_meas
    (fun k _ ↦ hY_meas k) (fun k _ ↦ hS_meas k) (fun k _ ↦ hZ_meas k)
  hT_valid := hT_valid
  hA1 := fun n E hE B hB ↦ by
    have hYS_meas : ∀ k, Measurable (fun ω ↦ (Y k ω, S k ω)) :=
      fun k ↦ (hY_meas k).prodMk (hS_meas k)
    have hT_all : Measurable (fun ω k ↦ T k ω) := measurable_pi_iff.mpr hT_meas
    have hYS_all : Measurable (fun ω k ↦ (Y k ω, S k ω)) := measurable_pi_iff.mpr hYS_meas
    have hZ_all : Measurable (fun ω k ↦ Z k ω) := measurable_pi_iff.mpr hZ_meas
    have h_three := indepFun_swap_of_three hT_all hYS_all hZ_all h_indep_T h_indep_YS_Z
    rcases hasLaw_and_prefix_indep_of_infinitePi hYS_meas h_law_YS with ⟨hYS_coord, hYS_pref⟩
    let Q : Ω' → ((ℕ → ℝ≥0) × (ℕ → ℝ)) × (Fin n → YType × ℝ) :=
      fun ω ↦ ((fun k ↦ T k ω, fun k ↦ Z k ω), fun j ↦ (Y j.1 ω, S j.1 ω))
    have hQ_indep : IndepFun Q (fun ω ↦ (Y n ω, S n ω)) P :=
      indepFun_prod_of_indepFun (hT_all.prodMk hZ_all) hYS_all
        (measurable_pi_iff.mpr fun j : Fin n ↦ measurable_pi_apply j.1)
        (measurable_pi_apply n) h_three.2 (hYS_pref n)
    have hY_law : HasLaw (Y n) H P :=
      (⟨measurable_fst.aemeasurable, Measure.fst_compProd H Ψ⟩ :
        HasLaw Prod.fst H (H.compProd Ψ)).comp (hYS_coord n)
    have hm : ctrlTypePastSigma T Y S Z n ≤ MeasurableSpace.comap Q inferInstance := by
      rw [ctrlTypePastSigma_def]
      refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
      · rw [arrivalSigma_eq_comap_pi]
        exact comap_le_comap_of_measurable (g := fun q ↦ q.1.1) (by fun_prop) fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun q : ((ℕ → ℝ≥0) × (ℕ → ℝ)) × (Fin n → YType × ℝ) ↦ (q.2 j).2)
          (by fun_prop) fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun q : ((ℕ → ℝ≥0) × (ℕ → ℝ)) × (Fin n → YType × ℝ) ↦ (q.2 j).1)
          (by fun_prop) fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun q : ((ℕ → ℝ≥0) × (ℕ → ℝ)) × (Fin n → YType × ℝ) ↦ q.1.2 j.1)
          (by fun_prop) fun _ ↦ rfl
    exact measure_inter_eq_mul_of_indepFun_hasLaw (hY_meas n)
      (hQ_indep.comp measurable_id measurable_fst) hY_law hm hE hB
  hA3 := fun n E hE B hB ↦ by
    have hYS_meas : ∀ k, Measurable (fun ω ↦ (Y k ω, S k ω)) :=
      fun k ↦ (hY_meas k).prodMk (hS_meas k)
    have hT_all : Measurable (fun ω k ↦ T k ω) := measurable_pi_iff.mpr hT_meas
    have hYS_all : Measurable (fun ω k ↦ (Y k ω, S k ω)) := measurable_pi_iff.mpr hYS_meas
    have hZ_all : Measurable (fun ω k ↦ Z k ω) := measurable_pi_iff.mpr hZ_meas
    have h_three := indepFun_swap_of_three hT_all hYS_all hZ_all h_indep_T h_indep_YS_Z
    rcases hasLaw_and_prefix_indep_of_infinitePi hYS_meas h_law_YS with ⟨hYS_coord, hYS_pref⟩
    let Q : Ω' → ((ℕ → ℝ≥0) × (ℕ → ℝ)) × (Fin n → YType × ℝ) :=
      fun ω ↦ ((fun k ↦ T k ω, fun k ↦ Z k ω), fun j ↦ (Y j.1 ω, S j.1 ω))
    have hQ_meas : Measurable Q :=
      (hT_all.prodMk hZ_all).prodMk (measurable_pi_iff.mpr fun j ↦ hYS_meas j.1)
    have hQ_indep : IndepFun Q (fun ω ↦ (Y n ω, S n ω)) P :=
      indepFun_prod_of_indepFun (hT_all.prodMk hZ_all) hYS_all
        (measurable_pi_iff.mpr fun j : Fin n ↦ measurable_pi_apply j.1)
        (measurable_pi_apply n) h_three.2 (hYS_pref n)
    have hm : ctrlServicePastSigma x Φ T Y S
        (fun m ω ↦ ctrlPolicyAdmRec x Φ g (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω)
          (fun k ↦ Z k ω) m) Z n ≤
        MeasurableSpace.comap (fun ω ↦ (Q ω, Y n ω)) inferInstance := by
      refine (ctrlServicePastSigma_le_past_of_policy x hΦ hg T Y S _ Z n
        fun _ _ _ ↦ rfl).trans (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_)
      · rw [arrivalSigma_eq_comap_pi]
        exact comap_le_comap_of_measurable (g := fun p ↦ p.1.1.1) (by fun_prop) fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun p : (((ℕ → ℝ≥0) × (ℕ → ℝ)) × (Fin n → YType × ℝ)) × YType ↦ (p.1.2 j).2)
          (by fun_prop) fun _ ↦ rfl
      · refine iSup_le fun j ↦ ?_
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hlt | heq
        · exact comap_le_comap_of_measurable
            (g := fun p : (((ℕ → ℝ≥0) × (ℕ → ℝ)) × (Fin n → YType × ℝ)) × YType ↦
              (p.1.2 ⟨j.1, hlt⟩).1) (by fun_prop) fun _ ↦ rfl
        · rw [heq]
          exact comap_le_comap_of_measurable (g := Prod.snd) measurable_snd fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun p : (((ℕ → ℝ≥0) × (ℕ → ℝ)) × (Fin n → YType × ℝ)) × YType ↦ p.1.1.2 j.1)
          (by fun_prop) fun _ ↦ rfl
    exact measure_inter_snd_eq_setLIntegral_of_indepFun_compProd hQ_meas (hY_meas n) (hS_meas n)
      hQ_indep (hYS_coord n) hm hE hB
  hA4 := fun n E hE B hB ↦ by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
    have hYS_meas : ∀ k, Measurable (fun ω ↦ (Y k ω, S k ω)) :=
      fun k ↦ (hY_meas k).prodMk (hS_meas k)
    have hT_all : Measurable (fun ω k ↦ T k ω) := measurable_pi_iff.mpr hT_meas
    have hYS_all : Measurable (fun ω k ↦ (Y k ω, S k ω)) := measurable_pi_iff.mpr hYS_meas
    have hZ_all : Measurable (fun ω k ↦ Z k ω) := measurable_pi_iff.mpr hZ_meas
    have h_three := indepFun_swap_of_three hT_all hYS_all hZ_all h_indep_T h_indep_YS_Z
    rcases hasLaw_and_prefix_indep_of_infinitePi hZ_meas h_law_Z with ⟨hZ_coord, hZ_pref⟩
    let Q : Ω' → ((ℕ → ℝ≥0) × (ℕ → YType × ℝ)) × (Fin n → ℝ) :=
      fun ω ↦ ((fun k ↦ T k ω, fun k ↦ (Y k ω, S k ω)), fun j ↦ Z j.1 ω)
    have hQ_indep : IndepFun Q (Z n) P :=
      indepFun_prod_of_indepFun (hT_all.prodMk hYS_all) hZ_all
        (measurable_pi_iff.mpr fun j : Fin n ↦ measurable_pi_apply j.1)
        (measurable_pi_apply n) h_three.1 (hZ_pref n)
    have hm : ctrlRandPastSigma x Φ T Y S
        (fun m ω ↦ ctrlPolicyAdmRec x Φ g (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω)
          (fun k ↦ Z k ω) m) Z n ≤
        MeasurableSpace.comap Q inferInstance := by
      refine (ctrlRandPastSigma_le_past_of_policy x hΦ hg T Y S _ Z n
        fun _ _ _ ↦ rfl).trans (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_)
      · rw [arrivalSigma_eq_comap_pi]
        exact comap_le_comap_of_measurable (g := fun q ↦ q.1.1) (by fun_prop) fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun q : ((ℕ → ℝ≥0) × (ℕ → YType × ℝ)) × (Fin n → ℝ) ↦ (q.1.2 j.1).2)
          (by fun_prop) fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun q : ((ℕ → ℝ≥0) × (ℕ → YType × ℝ)) × (Fin n → ℝ) ↦ (q.1.2 j.1).1)
          (by fun_prop) fun _ ↦ rfl
      · exact iSup_le fun j ↦ comap_le_comap_of_measurable
          (g := fun q : ((ℕ → ℝ≥0) × (ℕ → YType × ℝ)) × (Fin n → ℝ) ↦ q.2 j)
          (by fun_prop) fun _ ↦ rfl
    exact measure_inter_eq_mul_of_indepFun_hasLaw (hZ_meas n) hQ_indep (hZ_coord n) hm hE hB
  hA5 := fun n ↦ measurable_ctrlPolicySigma_of_eq_policyFun x Φ T Y S _ Z n (hg n) fun ω ↦
    ctrlPolicyAdmRec_eq x Φ g (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω)
      (fun k ↦ Z k ω) n

@[simp] theorem ofIndepPolicy_P :
    (ofIndepPolicy P hx hΨ_pos hΦ g hg T Y S Z hT_meas hY_meas hS_meas hZ_meas hT_valid
      h_indep_T h_indep_YS_Z h_law_YS h_law_Z).P = P := by rfl

@[simp] theorem ofIndepPolicy_T :
    (ofIndepPolicy P hx hΨ_pos hΦ g hg T Y S Z hT_meas hY_meas hS_meas hZ_meas hT_valid
      h_indep_T h_indep_YS_Z h_law_YS h_law_Z).T = T := by rfl

@[simp] theorem ofIndepPolicy_Y :
    (ofIndepPolicy P hx hΨ_pos hΦ g hg T Y S Z hT_meas hY_meas hS_meas hZ_meas hT_valid
      h_indep_T h_indep_YS_Z h_law_YS h_law_Z).Y = Y := by rfl

@[simp] theorem ofIndepPolicy_S :
    (ofIndepPolicy P hx hΨ_pos hΦ g hg T Y S Z hT_meas hY_meas hS_meas hZ_meas hT_valid
      h_indep_T h_indep_YS_Z h_law_YS h_law_Z).S = S := by rfl

@[simp] theorem ofIndepPolicy_Z :
    (ofIndepPolicy P hx hΨ_pos hΦ g hg T Y S Z hT_meas hY_meas hS_meas hZ_meas hT_valid
      h_indep_T h_indep_YS_Z h_law_YS h_law_Z).Z = Z := by rfl

@[simp] theorem ofIndepPolicy_J (n : ℕ) (ω : Ω') :
    (ofIndepPolicy P hx hΨ_pos hΦ g hg T Y S Z hT_meas hY_meas hS_meas hZ_meas hT_valid
      h_indep_T h_indep_YS_Z h_law_YS h_law_Z).J n ω =
      ctrlPolicyAdmRec x Φ g (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω)
        (fun k ↦ Z k ω) n := by rfl

end OfIndepPolicy

section ExogenousAndThinning

variable {Ω' : Type*} [MeasurableSpace Ω']
  {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
  {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
  (P : Measure Ω') [IsProbabilityMeasure P]
  [IsProbabilityMeasure H] [IsMarkovKernel Ψ] (hx : 0 < x)
  (hΨ_pos : ∀ y : YType, Ψ y (Set.Iic 0) = 0) (hΦ : Measurable (Function.uncurry Φ))
  (ψ : ℕ → ℝ≥0 → ℝ → Bool) (hψ : ∀ n, Measurable (Function.uncurry (ψ n)))
  (T : ℕ → Ω' → ℝ≥0) (Y : ℕ → Ω' → YType) (S Z : ℕ → Ω' → ℝ)
  (hT_meas : ∀ n, Measurable (T n)) (hY_meas : ∀ n, Measurable (Y n))
  (hS_meas : ∀ n, Measurable (S n)) (hZ_meas : ∀ n, Measurable (Z n))
  (hT_valid : ∀ᵐ ω ∂P, IsValidArrivalSeq (fun n ↦ T n ω))
  (h_indep_T : IndepFun (fun ω n ↦ T n ω)
    (fun ω ↦ (fun n ↦ (Y n ω, S n ω), fun n ↦ Z n ω)) P)
  (h_indep_YS_Z : IndepFun (fun ω n ↦ (Y n ω, S n ω)) (fun ω n ↦ Z n ω) P)
  (h_law_YS : HasLaw (fun ω n ↦ (Y n ω, S n ω))
    (Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ) P)
  (h_law_Z : HasLaw (fun ω n ↦ Z n ω)
    (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) P)

/-- Specialization of `ofIndepPolicy` to exogenous randomization policies where the dispatcher's
decision at epoch `n` depends only on the arrival time `T n` and randomization variable `Z n` via
`ψ n (T n ω) (Z n ω)`. -/
noncomputable def ofExogenousRandomization : ControlledModel Ω' YType H Ψ Φ x :=
  ofIndepPolicy P hx hΨ_pos hΦ (fun n p ↦ Function.uncurry (ψ n) (p.1 n, p.2.2))
    (fun n ↦ (hψ n).comp (((measurable_pi_apply n).comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))
    T Y S Z hT_meas hY_meas hS_meas hZ_meas hT_valid h_indep_T h_indep_YS_Z h_law_YS h_law_Z

@[simp] theorem ofExogenousRandomization_P :
    (ofExogenousRandomization P hx hΨ_pos hΦ ψ hψ T Y S Z hT_meas hY_meas hS_meas hZ_meas
      hT_valid h_indep_T h_indep_YS_Z h_law_YS h_law_Z).P = P := by
  unfold ofExogenousRandomization; simp

@[simp] theorem ofExogenousRandomization_T :
    (ofExogenousRandomization P hx hΨ_pos hΦ ψ hψ T Y S Z hT_meas hY_meas hS_meas hZ_meas
      hT_valid h_indep_T h_indep_YS_Z h_law_YS h_law_Z).T = T := by
  unfold ofExogenousRandomization; simp

@[simp] theorem ofExogenousRandomization_Y :
    (ofExogenousRandomization P hx hΨ_pos hΦ ψ hψ T Y S Z hT_meas hY_meas hS_meas hZ_meas
      hT_valid h_indep_T h_indep_YS_Z h_law_YS h_law_Z).Y = Y := by
  unfold ofExogenousRandomization; simp

@[simp] theorem ofExogenousRandomization_S :
    (ofExogenousRandomization P hx hΨ_pos hΦ ψ hψ T Y S Z hT_meas hY_meas hS_meas hZ_meas
      hT_valid h_indep_T h_indep_YS_Z h_law_YS h_law_Z).S = S := by
  unfold ofExogenousRandomization; simp

@[simp] theorem ofExogenousRandomization_Z :
    (ofExogenousRandomization P hx hΨ_pos hΦ ψ hψ T Y S Z hT_meas hY_meas hS_meas hZ_meas
      hT_valid h_indep_T h_indep_YS_Z h_law_YS h_law_Z).Z = Z := by
  unfold ofExogenousRandomization; simp

/-- Under `ofExogenousRandomization`, the admission decision at index `n` equals
`ψ n (T n ω) (Z n ω)` everywhere. -/
@[simp] theorem ofExogenousRandomization_J (n : ℕ) (ω : Ω') :
    (ofExogenousRandomization P hx hΨ_pos hΦ ψ hψ T Y S Z hT_meas hY_meas hS_meas hZ_meas
      hT_valid h_indep_T h_indep_YS_Z h_law_YS h_law_Z).J n ω = ψ n (T n ω) (Z n ω) := by
  unfold ofExogenousRandomization
  rw [ofIndepPolicy_J, ctrlPolicyAdmRec_eq]
  rfl

/-- Setting `ψ _ _ _ = true` in `ofExogenousRandomization` recovers
`BaselineModel.ofIndepPrimitives` exactly via `toBaselineModel_of_admitAll`. -/
theorem toBaselineModel_ofExogenousRandomization_const_true_eq :
    let C := ofExogenousRandomization (H := H) (Ψ := Ψ) (Φ := Φ) (x := x) P hx hΨ_pos hΦ
      (fun _ _ _ ↦ true) (fun _ ↦ measurable_const) T Y S Z hT_meas hY_meas hS_meas hZ_meas
      hT_valid h_indep_T h_indep_YS_Z h_law_YS h_law_Z
    C.toBaselineModel_of_admitAll (fun n ω ↦ ofExogenousRandomization_J P hx hΨ_pos hΦ
      (fun _ _ _ ↦ true) (fun _ ↦ measurable_const) T Y S Z hT_meas hY_meas hS_meas hZ_meas
      hT_valid h_indep_T h_indep_YS_Z h_law_YS h_law_Z n ω) =
      BaselineModel.ofIndepPrimitives P hx hΨ_pos hΦ T Y S hT_meas hY_meas hS_meas hT_valid
        (h_indep_T.comp measurable_id measurable_fst).symm h_law_YS := by
  ext <;> simp [ofExogenousRandomization, ofIndepPolicy, BaselineModel.ofIndepPrimitives]

/-- Specialization of `ofExogenousRandomization` to Lewis–Shedler Poisson thinning with rate
function `lam` bounded by `rateBound`, admitting arrival `n` iff `Z n ω ≤ lam (T n ω) / rateBound`.
-/
noncomputable def ofThinning (rateBound : ℝ) {lam : ℝ≥0 → ℝ} (hlam : Measurable lam) :
    ControlledModel Ω' YType H Ψ Φ x :=
  ofExogenousRandomization P hx hΨ_pos hΦ (fun _ ↦ thinningDecision rateBound lam)
    (fun _ ↦ measurable_uncurry_thinningDecision rateBound hlam) T Y S Z hT_meas hY_meas hS_meas
    hZ_meas hT_valid h_indep_T h_indep_YS_Z h_law_YS h_law_Z

@[simp] theorem ofThinning_J (rateBound : ℝ) {lam : ℝ≥0 → ℝ} (hlam : Measurable lam) (n : ℕ)
    (ω : Ω') :
    (ofThinning P hx hΨ_pos hΦ T Y S Z hT_meas hY_meas hS_meas hZ_meas hT_valid
      h_indep_T h_indep_YS_Z h_law_YS h_law_Z rateBound hlam).J n ω =
      decide (Z n ω ≤ lam (T n ω) / rateBound) := by
  unfold ofThinning
  simp

end ExogenousAndThinning

section Canonical

variable {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
  {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
  (μ_T : Measure (ℕ → ℝ≥0)) [IsProbabilityMeasure μ_T]
  [IsProbabilityMeasure H] [IsMarkovKernel Ψ] (hx : 0 < x)
  (hΨ_pos : ∀ y : YType, Ψ y (Set.Iic 0) = 0) (hΦ : Measurable (Function.uncurry Φ))
  (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (hg : ∀ n, Measurable (g n))
  (hμ_valid : ∀ᵐ τ ∂μ_T, IsValidArrivalSeq τ)

/-- Canonical product-space `ControlledModel` on `(ℕ → ℝ≥0) × (ℕ → YType × ℝ) × (ℕ → ℝ)` equipped
with `μ_T.prod ((Measure.infinitePi fun _ ↦ H.compProd Ψ).prod (Measure.infinitePi fun _ ↦ unif))`
for any valid arrival law `μ_T` and Borel-measurable admission policy `g`. -/
noncomputable def canonicalOfPolicy :
    ControlledModel ((ℕ → ℝ≥0) × (ℕ → YType × ℝ) × (ℕ → ℝ)) YType H Ψ Φ x :=
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let μ_YS := Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ
  let μ_Z := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  have hlaw_snd : HasLaw (Prod.snd : (ℕ → ℝ≥0) × (ℕ → YType × ℝ) × (ℕ → ℝ) → _)
      (μ_YS.prod μ_Z) (μ_T.prod (μ_YS.prod μ_Z)) :=
    ⟨measurable_snd.aemeasurable, map_snd_prod μ_T (μ_YS.prod μ_Z)⟩
  ofIndepPolicy (μ_T.prod (μ_YS.prod μ_Z)) hx hΨ_pos hΦ g hg
    (fun n ω ↦ ω.1 n) (fun n ω ↦ (ω.2.1 n).1) (fun n ω ↦ (ω.2.1 n).2) (fun n ω ↦ ω.2.2 n)
    (fun n ↦ (measurable_pi_apply n).comp measurable_fst)
    (fun n ↦ measurable_fst.comp
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)))
    (fun n ↦ measurable_snd.comp
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)))
    (fun n ↦ (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
    (ae_fst_of_prod _ measurableSet_isValidArrivalSeq hμ_valid)
    (indepFun_prod measurable_id measurable_id)
    (by
      rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
      have hcomp : (fun ω : (ℕ → ℝ≥0) × (ℕ → YType × ℝ) × (ℕ → ℝ) ↦
          (fun n ↦ ((ω.2.1 n).1, (ω.2.1 n).2), fun n ↦ ω.2.2 n)) = Prod.snd := rfl
      have hfst' : ((μ_T.prod (μ_YS.prod μ_Z)).map (fun ω n ↦ ((ω.2.1 n).1, (ω.2.1 n).2))) =
          μ_YS :=
        ((⟨measurable_fst.aemeasurable, Measure.fst_prod⟩ :
          HasLaw Prod.fst μ_YS (μ_YS.prod μ_Z)).comp hlaw_snd).map_eq
      have hsnd' : ((μ_T.prod (μ_YS.prod μ_Z)).map (fun ω n ↦ ω.2.2 n)) = μ_Z :=
        ((⟨measurable_snd.aemeasurable, map_snd_prod μ_YS μ_Z⟩ :
          HasLaw Prod.snd μ_Z (μ_YS.prod μ_Z)).comp hlaw_snd).map_eq
      rw [hcomp, hlaw_snd.map_eq, hfst', hsnd'])
    ((⟨measurable_fst.aemeasurable, Measure.fst_prod⟩ :
      HasLaw Prod.fst μ_YS (μ_YS.prod μ_Z)).comp hlaw_snd)
    ((⟨measurable_snd.aemeasurable, map_snd_prod μ_YS μ_Z⟩ :
      HasLaw Prod.snd μ_Z (μ_YS.prod μ_Z)).comp hlaw_snd)

@[simp] theorem canonicalOfPolicy_P :
    (canonicalOfPolicy (H := H) (Ψ := Ψ) (Φ := Φ) (x := x) μ_T hx hΨ_pos hΦ g hg hμ_valid).P =
      μ_T.prod ((Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)) := by
  unfold canonicalOfPolicy; simp

@[simp] theorem canonicalOfPolicy_T (n : ℕ)
    (ω : (ℕ → ℝ≥0) × (ℕ → YType × ℝ) × (ℕ → ℝ)) :
    (canonicalOfPolicy (H := H) (Ψ := Ψ) (Φ := Φ) (x := x)
      μ_T hx hΨ_pos hΦ g hg hμ_valid).T n ω = ω.1 n := by
  unfold canonicalOfPolicy; simp

@[simp] theorem canonicalOfPolicy_Y (n : ℕ)
    (ω : (ℕ → ℝ≥0) × (ℕ → YType × ℝ) × (ℕ → ℝ)) :
    (canonicalOfPolicy (H := H) (Ψ := Ψ) (Φ := Φ) (x := x)
      μ_T hx hΨ_pos hΦ g hg hμ_valid).Y n ω = (ω.2.1 n).1 := by
  unfold canonicalOfPolicy; simp

@[simp] theorem canonicalOfPolicy_S (n : ℕ)
    (ω : (ℕ → ℝ≥0) × (ℕ → YType × ℝ) × (ℕ → ℝ)) :
    (canonicalOfPolicy (H := H) (Ψ := Ψ) (Φ := Φ) (x := x)
      μ_T hx hΨ_pos hΦ g hg hμ_valid).S n ω = (ω.2.1 n).2 := by
  unfold canonicalOfPolicy; simp

@[simp] theorem canonicalOfPolicy_Z (n : ℕ)
    (ω : (ℕ → ℝ≥0) × (ℕ → YType × ℝ) × (ℕ → ℝ)) :
    (canonicalOfPolicy (H := H) (Ψ := Ψ) (Φ := Φ) (x := x)
      μ_T hx hΨ_pos hΦ g hg hμ_valid).Z n ω = ω.2.2 n := by
  unfold canonicalOfPolicy; simp

@[simp] theorem canonicalOfPolicy_J (n : ℕ)
    (ω : (ℕ → ℝ≥0) × (ℕ → YType × ℝ) × (ℕ → ℝ)) :
    (canonicalOfPolicy (H := H) (Ψ := Ψ) (Φ := Φ) (x := x)
      μ_T hx hΨ_pos hΦ g hg hμ_valid).J n ω =
      ctrlPolicyAdmRec x Φ g ω.1 (fun k ↦ (ω.2.1 k).1) (fun k ↦ (ω.2.1 k).2) ω.2.2 n := by
  unfold canonicalOfPolicy; simp

/-- The arrival-epoch sequence of `canonicalOfPolicy` has marginal distribution `μ_T`. -/
theorem map_arrival_canonicalOfPolicy :
    let C := canonicalOfPolicy (H := H) (Ψ := Ψ) (Φ := Φ) (x := x) μ_T hx hΨ_pos hΦ g hg hμ_valid
    C.P.map (fun ω n ↦ C.T n ω) = μ_T := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  dsimp only
  rw [canonicalOfPolicy_P]
  simp only [canonicalOfPolicy_T]
  change (μ_T.prod ((Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ).prod
    (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1))).fst = μ_T
  exact Measure.fst_prod

end Canonical

end ControlledModel

/-- `BaselineModel.canonicalOfArrivalLaw` and `ControlledModel.canonicalOfPolicy` built from the
same arrival law `μ_T` satisfy `HasSameArrivalLaw`. -/
theorem hasSameArrivalLaw_canonicalOfArrivalLaw_canonicalOfPolicy
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} [IsProbabilityMeasure H]
    {Ψ : ProbabilityTheory.Kernel YType ℝ} [IsMarkovKernel Ψ]
    {Φ : YType → ℝ≥0 → Bool} {x : ℝ} (μ_T : Measure (ℕ → ℝ≥0)) [IsProbabilityMeasure μ_T]
    (hx : 0 < x) (hΨ_pos : ∀ y : YType, Ψ y (Set.Iic 0) = 0)
    (hΦ : Measurable (Function.uncurry Φ))
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (hg : ∀ n, Measurable (g n))
    (hμ_valid : ∀ᵐ τ ∂μ_T, IsValidArrivalSeq τ) :
    HasSameArrivalLaw
      (BaselineModel.canonicalOfArrivalLaw (H := H) (Ψ := Ψ) (Φ := Φ) (x := x)
        μ_T hx hΨ_pos hΦ hμ_valid)
      (ControlledModel.canonicalOfPolicy (H := H) (Ψ := Ψ) (Φ := Φ) (x := x)
        μ_T hx hΨ_pos hΦ g hg hμ_valid) := by
  rw [hasSameArrivalLaw_iff, ControlledModel.map_arrival_canonicalOfPolicy,
    BaselineModel.map_arrival_canonicalOfArrivalLaw]

/-! ### Part 4: Natural Coupling under State-Independent Joining -/

/-- When the joining rule `Φ` depends only on the customer type (`∀ y w, Φ y w = φ y`), any
admission sequence `j` yields controlled jumps dominated by the baseline jumps on identical
primitives, and hence deterministic pathwise dominance in `SkorokhodSpace ℝ`. -/
theorem workloadPath_ctrl_le_baseline_of_stateIndep {YType : Type*} {x : ℝ} (hx : 0 ≤ x)
    {Φ : YType → ℝ≥0 → Bool} (hΦ_indep : ∃ φ : YType → Bool, ∀ y w, Φ y w = φ y)
    {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) (y : ℕ → YType) (s : ℕ → ℝ) (j : ℕ → Bool) :
    workloadPath x τ (ctrlJumpRec x Φ τ y s j) ≤
      workloadPath x τ (baselineJumpRec x Φ τ y s) := by
  rcases hΦ_indep with ⟨φ, hφ⟩
  refine workloadPath_le_of_jump_le hx hτ (ctrlJumpRec_nonneg x Φ τ y s j) fun n ↦ ?_
  have hjoin : ctrlJoinRec x Φ τ y s j n = baselineJoinRec x Φ τ y s n := by
    rw [ctrlJoinRec_eq, baselineJoinRec_eq, hφ, hφ]
  rw [ctrlJumpRec_apply, baselineJumpRec_apply, hjoin]
  cases baselineJoinRec x Φ τ y s n <;> cases j n <;> simp

/-- Under the natural coupling (`C.T = B.T`, `C.Y = B.Y`, `C.S = B.S`) on a common measurable space
and a state-independent joining rule `Φ`, the controlled workload path is almost surely dominated
pointwise by the baseline workload path in `SkorokhodSpace ℝ`. -/
theorem workload_le_ae_of_naturalCoupling {Ω YType : Type*} [MeasurableSpace Ω]
    [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
    {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) (C : ControlledModel Ω YType H Ψ Φ x)
    (hT : C.T = B.T) (hY : C.Y = B.Y) (hS : C.S = B.S)
    (hΦ_indep : ∃ φ : YType → Bool, ∀ y w, Φ y w = φ y) :
    ∀ᵐ ω ∂B.P, C.workload ω ≤ B.workload ω := by
  refine B.hT_valid.mono fun ω hτ ↦ ?_
  rw [ControlledModel.workload_apply, BaselineModel.workload_apply]
  have hTω : (fun k ↦ C.T k ω) = fun k ↦ B.T k ω := by rw [hT]
  have hjumpC : (fun k ↦ C.jump k ω) =
      ctrlJumpRec x Φ (fun k ↦ B.T k ω) (fun k ↦ B.Y k ω) (fun k ↦ B.S k ω)
        (fun k ↦ C.J k ω) := by
    ext k; rw [ControlledModel.jump_def, hT, hY, hS]
  have hjumpB : (fun k ↦ B.jump k ω) =
      baselineJumpRec x Φ (fun k ↦ B.T k ω) (fun k ↦ B.Y k ω) (fun k ↦ B.S k ω) := by
    ext k; rw [BaselineModel.jump_def]
  rw [hTω, hjumpC, hjumpB]
  exact workloadPath_ctrl_le_baseline_of_stateIndep B.hx.le hΦ_indep hτ _ _ _

/-- Under the natural coupling on a common probability space (`C.P = B.P`, `C.T = B.T`,
`C.Y = B.Y`, `C.S = B.S`) and a state-independent joining rule `Φ`, every admission policy is
effective in the usual stochastic order on `SkorokhodSpace ℝ`. -/
theorem isEffectivePolicy_of_naturalCoupling {Ω YType : Type*} [MeasurableSpace Ω]
    [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
    {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) (C : ControlledModel Ω YType H Ψ Φ x)
    (hP : C.P = B.P) (hT : C.T = B.T) (hY : C.Y = B.Y) (hS : C.S = B.S)
    (hΦ_indep : ∃ φ : YType → Bool, ∀ y w, Φ y w = φ y) :
    IsEffectivePolicy B C := by
  rw [isEffectivePolicy_iff, hP]
  exact stochasticLe_map_of_ae_le C.measurable_workload B.measurable_workload
    (workload_le_ae_of_naturalCoupling B C hT hY hS hΦ_indep)

/-! ### Part 5: Failure of Sample-Path Dominance under State-Dependent Joining -/

/-- Explicit deterministic sample-path witness showing that under the impatient state-dependent
joining rule `Φ y w = decide ((w : ℝ) ≤ y)`, rejecting an arriving customer can lower the
controlled pre-arrival workload at the next arrival epoch enough to induce an impatient customer to
join the controlled queue while balking from the baseline queue, causing the controlled workload to
strictly overtake the baseline workload. -/
theorem exists_samplePath_overtaking_under_stateDepJoining :
    let Φ : ℝ → ℝ≥0 → Bool := fun y w ↦ decide ((w : ℝ) ≤ y)
    ∃ (x : ℝ) (τ : ℕ → ℝ≥0) (y : ℕ → ℝ) (s : ℕ → ℝ) (j : ℕ → Bool),
      0 < x ∧
      IsValidArrivalSeq τ ∧
      (∀ n, 0 < s n) ∧
      let W_B := workloadPath x τ (baselineJumpRec x Φ τ y s)
      let W_C := workloadPath x τ (ctrlJumpRec x Φ τ y s j)
      W_B.leftLim (τ 0) = W_C.leftLim (τ 0) ∧
      j 0 = false ∧
      baselineJoinRec x Φ τ y s 0 = true ∧
      W_C (τ 0) < W_B (τ 0) ∧
      W_C.leftLim (τ 1) < W_B.leftLim (τ 1) ∧
      j 1 = true ∧
      ctrlJoinRec x Φ τ y s j 1 = true ∧
      baselineJoinRec x Φ τ y s 1 = false ∧
      W_B (τ 1) < W_C (τ 1) ∧
      ¬ W_C ≤ W_B := by
  let Φ : ℝ → ℝ≥0 → Bool := fun y w ↦ decide ((w : ℝ) ≤ y)
  let x : ℝ := 2
  let τ : ℕ → ℝ≥0 := fun n ↦ (n : ℝ≥0) + 1
  let y : ℕ → ℝ := fun _ ↦ 1
  let s : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 5
  let j : ℕ → Bool := fun n ↦ decide (n ≠ 0)
  have hx : (0 : ℝ) < x := zero_lt_two
  have hτ : IsValidArrivalSeq τ := isValidArrivalSeq_natAddOne
  have hs_pos : ∀ n, 0 < s n := fun n ↦ by by_cases hn : n = 0 <;> simp [s, hn]
  let u_B := baselineJumpRec x Φ τ y s
  let u_C := ctrlJumpRec x Φ τ y s j
  have huB_nn : ∀ n, 0 ≤ u_B n := baselineJumpRec_nonneg x Φ τ y s
  have huC_nn : ∀ n, 0 ≤ u_C n := ctrlJumpRec_nonneg x Φ τ y s j
  have hpreB0 : preJumpWorkload x τ u_B 0 = 1 := by norm_num [x, τ]
  have hpreC0 : preJumpWorkload x τ u_C 0 = 1 := by norm_num [x, τ]
  have hjoinB0 : baselineJoinRec x Φ τ y s 0 = true := by
    rw [baselineJoinRec_eq]
    change decide ((Real.toNNReal (preJumpWorkload x τ u_B 0) : ℝ) ≤ 1) = true
    rw [hpreB0]; norm_num
  have huB0 : u_B 0 = 2 := by
    change baselineJumpRec x Φ τ y s 0 = 2
    rw [baselineJumpRec_apply, hjoinB0]; simp [s]
  have hj0 : j 0 = false := by simp [j]
  have huC0 : u_C 0 = 0 := by
    change ctrlJumpRec x Φ τ y s j 0 = 0
    rw [ctrlJumpRec_apply, hj0]; simp
  have hpostB0 : postJumpWorkload x τ u_B 0 = 3 := by
    rw [postJumpWorkload_apply, hpreB0, huB0]; norm_num
  have hpostC0 : postJumpWorkload x τ u_C 0 = 1 := by
    rw [postJumpWorkload_apply, hpreC0, huC0]; norm_num
  have hpreB1 : preJumpWorkload x τ u_B 1 = 2 := by
    rw [preJumpWorkload_succ, hpreB0, huB0]; norm_num [τ]
  have hpreC1 : preJumpWorkload x τ u_C 1 = 0 := by
    rw [preJumpWorkload_succ, hpreC0, huC0]; norm_num [τ]
  have hj1 : j 1 = true := by simp [j]
  have hjoinC1 : ctrlJoinRec x Φ τ y s j 1 = true := by
    rw [ctrlJoinRec_eq]
    change decide ((Real.toNNReal (preJumpWorkload x τ u_C 1) : ℝ) ≤ 1) = true
    rw [hpreC1]; norm_num
  have hjoinB1 : baselineJoinRec x Φ τ y s 1 = false := by
    rw [baselineJoinRec_eq]
    change decide ((Real.toNNReal (preJumpWorkload x τ u_B 1) : ℝ) ≤ 1) = false
    rw [hpreB1]; norm_num
  have huC1 : u_C 1 = 5 := by
    change ctrlJumpRec x Φ τ y s j 1 = 5
    rw [ctrlJumpRec_apply, hjoinC1, hj1]; simp [s]
  have huB1 : u_B 1 = 0 := by
    change baselineJumpRec x Φ τ y s 1 = 0
    rw [baselineJumpRec_apply, hjoinB1]; simp
  have hpostC1 : postJumpWorkload x τ u_C 1 = 5 := by
    rw [postJumpWorkload_apply, hpreC1, huC1]; norm_num
  have hpostB1 : postJumpWorkload x τ u_B 1 = 2 := by
    rw [postJumpWorkload_apply, hpreB1, huB1]; norm_num
  refine ⟨x, τ, y, s, j, hx, hτ, hs_pos, ?_, hj0, hjoinB0, ?_, ?_, hj1, hjoinC1, hjoinB1, ?_, ?_⟩
  · rw [leftLim_workloadPath_at_arrival hx.le hτ huB_nn 0,
      leftLim_workloadPath_at_arrival hx.le hτ huC_nn 0, hpreB0, hpreC0]
  · rw [workloadPath_at_arrival hx.le hτ huC_nn 0,
      workloadPath_at_arrival hx.le hτ huB_nn 0, hpostC0, hpostB0]
    norm_num
  · rw [leftLim_workloadPath_at_arrival hx.le hτ huC_nn 1,
      leftLim_workloadPath_at_arrival hx.le hτ huB_nn 1, hpreC1, hpreB1]
    norm_num
  · rw [workloadPath_at_arrival hx.le hτ huB_nn 1,
      workloadPath_at_arrival hx.le hτ huC_nn 1, hpostB1, hpostC1]
    norm_num
  · intro hle
    have h1 := SkorokhodSpace.le_def.mp hle (τ 1)
    rw [workloadPath_at_arrival hx.le hτ huC_nn 1,
      workloadPath_at_arrival hx.le hτ huB_nn 1, hpostC1, hpostB1] at h1
    linarith

end Papers.arxiv_2607_29439
