module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Jaron Skovsted Gundersen,
   Richard Heusdens, Qiongxiu Li, "When Is Distributed Nonlinear Aggregation Private? Optimality
   and Information-Theoretical Bounds", arXiv:2601.13001 (v1), https://arxiv.org/abs/2601.13001.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2601_13001.PDMMObservation

/-!
# Privacy Decomposition and Ideal-World Analysis for PDMM Median Consensus

This module formalizes Section V-A (Theorem 2 and Section V-A3) of Wenrui Yu,
Jaron Skovsted Gundersen, Richard Heusdens, and Qiongxiu Li,
"When Is Distributed Nonlinear Aggregation Private? Optimality and Information-Theoretical Bounds"
(`arXiv:2601.13001v1`), establishing the four-regime mutual-information decomposition and
conditional upper bounds for PDMM median consensus together with ideal-world achievability under
prior side-information separation.

## Main declarations

* `Papers.«arxiv-2601.13001».medAboveSet`, `Papers.«arxiv-2601.13001».medBelowSet`,
  `Papers.«arxiv-2601.13001».medAboveInd`, `Papers.«arxiv-2601.13001».medBelowInd`,
  `Papers.«arxiv-2601.13001».medAbove_disjoint_medBelow`,
  `Papers.«arxiv-2601.13001».prob_medAbove_and_medBelow_eq_zero`: upper and lower active trajectory
  regimes $\mathcal{V}_{p1}, \mathcal{V}_{p2}$, Boolean indicators $(Y_i, Y'_i)$, and mutual
  exclusivity $P(Y_i = 1, Y'_i = 1) = 0$.
* `Papers.«arxiv-2601.13001».NoMedBoundaryHit`, `Papers.«arxiv-2601.13001».medReducedObs`,
  `Papers.«arxiv-2601.13001».exists_measurable_pdmmObs_of_medReducedObs`,
  `Papers.«arxiv-2601.13001».exists_measurable_medInd_of_pdmmObs`: Lusin Borel reconstruction of
  median regime indicators and reduced observations.
* `Papers.«arxiv-2601.13001».thm_med_l1_decomposition`,
  `Papers.«arxiv-2601.13001».thm_med_l1_window_bound`,
  `Papers.«arxiv-2601.13001».thm_med_l1_active_bounds`,
  `Papers.«arxiv-2601.13001».thm_med_l1_active_bounds_of_const_init`: Theorem 2 regime
  decomposition, sensitive-window self-information bound, and active-regime conditional bounds.
* `Papers.«arxiv-2601.13001».med_ideal_privacy_upper_bound`,
  `Papers.«arxiv-2601.13001».med_ideal_privacy_upper_bound_pdmmMedProtocol`: ideal-world upper
  bound for PDMM median consensus when non-median nodes remain outside the sensitive window.

## Source correspondence

From `main_with_app.tex` (`arXiv:2601.13001v1`):

* `\label{thm.med_l1}` (Section V-A2, Theorem 2): `medAboveSet`, `medBelowSet`, `medAboveInd`,
  `medBelowInd`, `medAbove_disjoint_medBelow`, `prob_medAbove_and_medBelow_eq_zero`,
  `thm_med_l1_decomposition`, `thm_med_l1_window_bound`, `thm_med_l1_active_bounds`,
  `thm_med_l1_active_bounds_of_const_init`.
* `\label{ss.med_sys}` (Section V-A3): `med_ideal_privacy_upper_bound`,
  `med_ideal_privacy_upper_bound_pdmmMedProtocol`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_13001

section InfoTheoryHelpers

variable {Ω α β β₁ β₂ γ δ : Type*}
  [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace γ] [MeasurableSpace δ]

private lemma measurable_decide_set {P : α → Prop} [DecidablePred P]
    (hP : MeasurableSet {a : α | P a}) : Measurable (fun a : α ↦ decide (P a)) := by
  have heq : (fun a : α ↦ decide (P a)) = fun a ↦ if P a then true else false := by
    funext a; by_cases ha : P a <;> simp [ha]
  rw [heq]; exact Measurable.ite hP measurable_const measurable_const

private lemma measurable_bool_ite (b : α → Bool) (hb : Measurable b) {f g : α → β}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ if b a then f a else g a) :=
  Measurable.ite (p := fun a ↦ b a = true) (measurableSet_eq_fun hb measurable_const) hf hg

private lemma measurable_comp_snd {h : β → γ} (hh : Measurable h) :
    Measurable (fun p : α × β ↦ h p.2) := hh.comp measurable_snd

private lemma measurable_comp_prodMk {h : β₁ × β₂ → γ} (hh : Measurable h)
    {f : α → β₁} (hf : Measurable f) {g : α → β₂} (hg : Measurable g) :
    Measurable (fun a ↦ h (f a, g a)) := hh.comp (hf.prodMk hg)

private lemma measurable_forall_lt_ind {Q : Type*} [MeasurableSpace Q] (T : ℕ)
    (ind : Q → Bool) (f g : Q → Fin (T + 1) → ℝ)
    (hf : ∀ t : Fin (T + 1), Measurable (fun p ↦ f p t))
    (hg : ∀ t : Fin (T + 1), Measurable (fun p ↦ g p t))
    (hiff : ∀ p, ind p = true ↔ ∀ t : Fin (T + 1), f p t < g p t) :
    Measurable ind := by
  have heq : ind = fun p ↦ @decide (∀ t : Fin (T + 1), f p t < g p t)
      (Classical.propDecidable _) := by
    funext p; by_cases h : ∀ t : Fin (T + 1), f p t < g p t
    · simp [(hiff p).mpr h, h]
    · have hf_ind : ind p = false := by
        cases hb : ind p
        · rfl
        · exact absurd ((hiff p).mp hb) h
      simp [hf_ind, h]
  rw [heq]
  exact @measurable_decide_set Q _ _ (fun _ ↦ Classical.propDecidable _) (by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun t ↦ measurableSet_lt (hf t) (hg t))

private lemma mutualInfoRV_eq_of_one_sided_ae
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {g : β → γ} (hg : Measurable g)
    (hZ : Z =ᵐ[P] g ∘ Y) : mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P = mutualInfoRV X Y P := by
  refine kernelMutualInfoRV_eq_of_comp_ae hX hY measurable_id (measurable_id.prodMk hg)
    measurable_id measurable_fst .rfl ?_ .rfl .rfl
  filter_upwards [hZ] with ω hω; exact Prod.ext rfl hω.symm

private lemma mutualInfoRV_le_of_comp_ae
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hX : AEMeasurable X Q) (hY : AEMeasurable Y Q) {f : β → γ} (hf : Measurable f)
    (hZ : Z =ᵐ[Q] f ∘ Y) : mutualInfoRV X Z Q ≤ mutualInfoRV X Y Q := by
  rw [kernelMutualInfoRV_congr_ae .rfl hZ]; exact mutualInfoRV_comp_le hX hY measurable_id hf

private lemma condMutualInfoRV_eq_zero_of_indepFun_comp
    {X : Ω → α} {Z₀ : Ω → β} {S : Ω → γ} {W : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hSB_α : StandardBorelSpace α) [Nonempty α] (hSB_β : StandardBorelSpace β) [Nonempty β]
    (hZ₀ : AEMeasurable Z₀ P) (hS : AEMeasurable S P) (hindep : IndepFun Z₀ S P)
    {fX : γ → α} (hfX : Measurable fX) (hX_eq : X =ᵐ[P] fX ∘ S)
    {fW : γ → δ} (hfW : Measurable fW) (hW_eq : W =ᵐ[P] fW ∘ S) :
    kernelCondMutualInfoRV X Z₀ W P = 0 := by
  have : StandardBorelSpace α := hSB_α
  have : StandardBorelSpace β := hSB_β
  rw [kernelCondMutualInfoRV_congr_ae hX_eq .rfl hW_eq]
  exact kernelCondMutualInfoRV_eq_zero_of_indepFun_prod
    (hfX.comp_aemeasurable hS) hZ₀ (hfW.comp_aemeasurable hS)
    (hindep.comp measurable_id (hfX.prodMk hfW))

private lemma ext_prod_prod_local {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ ν : Measure (X × (Y × Z))} [IsFiniteMeasure μ]
    (h : ∀ {A : Set X} {B : Set Y} {C : Set Z},
      MeasurableSet A → MeasurableSet B → MeasurableSet C →
      μ (A ×ˢ (B ×ˢ C)) = ν (A ×ˢ (B ×ˢ C))) : μ = ν := by
  refine Measure.ext_prod fun {A} {S} hA hS ↦ ?_
  have h1 : ∀ {T : Set (Y × Z)}, MeasurableSet T →
      ∀ ρ : Measure (X × (Y × Z)), ρ (A ×ˢ T) = (ρ.restrict (A ×ˢ univ)).snd T :=
    fun {T} hT ρ ↦ by
      rw [Measure.snd_apply hT, Measure.restrict_apply (measurable_snd hT)]
      congr 1; ext ⟨x, y, z⟩; simp [and_comm]
  rw [h1 hS μ, h1 hS ν]
  have hprod : (μ.restrict (A ×ˢ univ)).snd = (ν.restrict (A ×ˢ univ)).snd :=
    Measure.ext_prod fun {B} {C} hB hC ↦ by
      rw [← h1 (hB.prod hC) μ, ← h1 (hB.prod hC) ν]; exact h hA hB hC
  exact congrFun (congrArg _ hprod) S

private lemma condMutualInfoRV_comp_le_fiber
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β₁] [Nonempty β₁]
    [StandardBorelSpace β₂] [Nonempty β₂]
    (X : Ω → α) (Y₁ : Ω → β₁) (Z : Ω → γ) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hX : AEMeasurable X Q) (hY₁ : AEMeasurable Y₁ Q) (hZ : AEMeasurable Z Q)
    (g : β₁ × γ → β₂) (hg : Measurable g) :
    kernelCondMutualInfoRV X (fun ω ↦ g (Y₁ ω, Z ω)) Z Q ≤ kernelCondMutualInfoRV X Y₁ Z Q := by
  let Y₂ : Ω → β₂ := fun ω ↦ g (Y₁ ω, Z ω)
  have hY₂ : AEMeasurable Y₂ Q := hg.comp_aemeasurable (hY₁.prodMk hZ)
  let μ₁ : Measure (γ × (α × β₁)) := Q.map fun ω ↦ (Z ω, (X ω, Y₁ ω))
  let μ₂ : Measure (γ × (α × β₂)) := Q.map fun ω ↦ (Z ω, (X ω, Y₂ ω))
  have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map Q _
  have hfst : μ₂.fst = μ₁.fst := by
    rw [Measure.fst_map_prodMk₀ hZ (hX.prodMk hY₂), Measure.fst_map_prodMk₀ hZ (hX.prodMk hY₁)]
  let κ₁ : Kernel γ (α × β₁) := μ₁.condKernel
  let φ : γ × (α × β₁) → α × β₂ := fun q ↦ (q.2.1, g (q.2.2, q.1))
  have hφ : Measurable φ := (measurable_fst.comp measurable_snd).prodMk
    (hg.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  let η : Kernel γ (α × β₂) := (Kernel.deterministic φ hφ) ∘ₖ (Kernel.id ×ₖ κ₁)
  have hdis : μ₂ = μ₂.fst ⊗ₘ η := by
    refine ext_prod_prod_local fun {C} {A} {B} hC hA hB ↦ ?_
    rw [Measure.compProd_apply_prod hC (hA.prod hB), hfst]
    have hkern : ∀ z : γ, η z (A ×ˢ B) = κ₁ z {p : α × β₁ | p.1 ∈ A ∧ g (p.2, z) ∈ B} := by
      intro z; rw [Kernel.comp_apply' _ _ z (hA.prod hB)]
      have hprod : (Kernel.id ×ₖ κ₁) z = (Measure.dirac z).prod (κ₁ z) := by
        rw [Kernel.prod_apply, Kernel.id_apply]
      have hmin : Measurable (fun x : γ ↦
          ∫⁻ y : α × β₁, Kernel.deterministic φ hφ (x, y) (A ×ˢ B) ∂κ₁ z) :=
        (Kernel.measurable_coe _ (hA.prod hB)).lintegral_kernel_prod_right'
          (κ := Kernel.const γ (κ₁ z))
      rw [hprod, lintegral_prod _ (Kernel.measurable_coe _ (hA.prod hB)).aemeasurable,
        lintegral_dirac' z hmin]
      have hset : (fun y : α × β₁ ↦ Kernel.deterministic φ hφ (z, y) (A ×ˢ B)) =
          ((Prod.fst ⁻¹' A) ∩ ((fun y : α × β₁ ↦ (y.2, z)) ⁻¹' (g ⁻¹' B))).indicator 1 := by
        ext ⟨x, y⟩; rw [Kernel.deterministic_apply' _ _ (hA.prod hB)]
        by_cases hmem : x ∈ A ∧ g (y, z) ∈ B <;> simp [φ, hmem]
      rw [hset, lintegral_indicator ((hA.preimage measurable_fst).inter
        ((hB.preimage hg).preimage (measurable_snd.prodMk measurable_const)))]
      simp only [Pi.one_apply, setLIntegral_one]; rfl
    have hmeas_set : MeasurableSet
        {q : γ × (α × β₁) | q.1 ∈ C ∧ q.2.1 ∈ A ∧ g (q.2.2, q.1) ∈ B} :=
      (hC.preimage measurable_fst).inter
        (((hA.preimage measurable_fst).preimage measurable_snd).inter
          ((hB.preimage hg).preimage
            ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
    have hμ₁_dis : μ₁.fst ⊗ₘ μ₁.condKernel = μ₁ :=
      (Q.map fun ω ↦ (Z ω, (X ω, Y₁ ω))).disintegrate _
    have hslice : ∫⁻ z in C, η z (A ×ˢ B) ∂μ₁.fst =
        μ₁ {q : γ × (α × β₁) | q.1 ∈ C ∧ q.2.1 ∈ A ∧ g (q.2.2, q.1) ∈ B} := by
      nth_rw 2 [← hμ₁_dis]; rw [Measure.compProd_apply hmeas_set, ← lintegral_indicator hC]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ C
      · simp only [Set.indicator_of_mem hz, hkern z]
        have hsub : {p : α × β₁ | p.1 ∈ A ∧ g (p.2, z) ∈ B} =
            Prod.mk z ⁻¹' {q : γ × (α × β₁) | q.1 ∈ C ∧ q.2.1 ∈ A ∧ g (q.2.2, q.1) ∈ B} := by
          ext ⟨x, y⟩; simp [hz]
        exact congrArg (κ₁ z) hsub
      · simp only [Set.indicator_of_notMem hz]
        have hemp : Prod.mk z ⁻¹'
            {q : γ × (α × β₁) | q.1 ∈ C ∧ q.2.1 ∈ A ∧ g (q.2.2, q.1) ∈ B} = ∅ := by
          ext ⟨x, y⟩; simp [hz]
        rw [hemp, measure_empty]
    rw [hslice, Measure.map_apply_of_aemeasurable (hZ.prodMk (hX.prodMk hY₁)) hmeas_set,
      Measure.map_apply_of_aemeasurable (hZ.prodMk (hX.prodMk hY₂)) (hC.prod (hA.prod hB))]
    congr 1
  have hae : ∀ᵐ z ∂μ₁.fst,
      (κ₁ z).map (Prod.map id (fun y : β₁ ↦ g (y, z))) = μ₂.condKernel z := by
    filter_upwards [hfst ▸ ProbabilityTheory.eq_condKernel_of_measure_eq_compProd η hdis] with z hz
    rw [← hz]; dsimp only [η]; rw [Kernel.comp_apply]
    have hprod : (Kernel.id ×ₖ κ₁) z = (Measure.dirac z).prod (κ₁ z) := by
      rw [Kernel.prod_apply, Kernel.id_apply]
    let ψ : α × β₁ → α × β₂ := Prod.map id (fun y : β₁ ↦ g (y, z))
    have hψ : Measurable ψ :=
      measurable_id.prodMap (hg.comp (measurable_id.prodMk measurable_const))
    rw [hprod]; refine Measure.ext fun s hs ↦ ?_
    have hmin_s : Measurable (fun x : γ ↦
        ∫⁻ y : α × β₁, Kernel.deterministic φ hφ (x, y) s ∂κ₁ z) :=
      (Kernel.measurable_coe _ hs).lintegral_kernel_prod_right' (κ := Kernel.const γ (κ₁ z))
    rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable, Measure.map_apply hψ hs,
      lintegral_prod _ (Kernel.measurable_coe _ hs).aemeasurable, lintegral_dirac' z hmin_s]
    have hind : (fun y : α × β₁ ↦ Kernel.deterministic φ hφ (z, y) s) = (ψ ⁻¹' s).indicator 1 := by
      ext ⟨x, y⟩; rw [Kernel.deterministic_apply' _ _ hs]
      by_cases hmem : (x, g (y, z)) ∈ s <;> simp [φ, ψ, hmem]
    rw [hind, lintegral_indicator (hψ hs)]; simp
  rw [kernelCondMutualInfoRV_def, kernelCondMutualInfoRV_def, hfst]
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with z hz; rw [← hz]
  exact mutualInfo_map_prodMap_le (κ₁ z) measurable_id
    (hg.comp (measurable_id.prodMk measurable_const))

private lemma condMutualInfoRV_eq_of_fiber_equiv_ae
    (X : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (Z : Ω → γ) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hSB_α : StandardBorelSpace α) [Nonempty α]
    (hSB_β₁ : StandardBorelSpace β₁) [Nonempty β₁]
    (hSB_β₂ : StandardBorelSpace β₂) [Nonempty β₂]
    (hX : AEMeasurable X Q) (hY₁ : AEMeasurable Y₁ Q) (hY₂ : AEMeasurable Y₂ Q)
    (hZ : AEMeasurable Z Q)
    {g : β₁ × γ → β₂} (hg : Measurable g) (hY₂_eq : ∀ᵐ ω ∂Q, Y₂ ω = g (Y₁ ω, Z ω))
    {f : β₂ × γ → β₁} (hf : Measurable f) (hY₁_eq : ∀ᵐ ω ∂Q, Y₁ ω = f (Y₂ ω, Z ω)) :
    kernelCondMutualInfoRV X Y₁ Z Q = kernelCondMutualInfoRV X Y₂ Z Q := by
  have : StandardBorelSpace α := hSB_α
  have : StandardBorelSpace β₁ := hSB_β₁
  have : StandardBorelSpace β₂ := hSB_β₂
  refine le_antisymm ?_ ?_
  · rw [kernelCondMutualInfoRV_congr_ae .rfl hY₁_eq .rfl]
    exact condMutualInfoRV_comp_le_fiber X Y₂ Z Q hX hY₂ hZ f hf
  · rw [kernelCondMutualInfoRV_congr_ae .rfl hY₂_eq .rfl]
    exact condMutualInfoRV_comp_le_fiber X Y₁ Z Q hX hY₁ hZ g hg


private lemma mi_decomp_of_ae_indicator
    (X : Ω → α) (O : Ω → β) (Y : Ω → Bool) (P : Measure Ω) [IsProbabilityMeasure P]
    (hSB_α : StandardBorelSpace α) [Nonempty α]
    (hSB_β : StandardBorelSpace β) (hNE_β : Nonempty β)
    (hX : AEMeasurable X P) (hO : AEMeasurable O P) (hY : AEMeasurable Y P)
    {g : β → Bool} (hg : Measurable g) (hY_ae : Y =ᵐ[P] g ∘ O) :
    mutualInfoRV X O P =
      mutualInfoRV X Y P +
        P {ω | Y ω = false} * mutualInfoRV X O (P[|{ω | Y ω = false}]) +
        P {ω | Y ω = true} * mutualInfoRV X O (P[|{ω | Y ω = true}]) := by
  have : StandardBorelSpace α := hSB_α
  have : StandardBorelSpace β := hSB_β
  rw [← mutualInfoRV_eq_of_one_sided_ae hX hO hg hY_ae,
    kernelMutualInfoRV_prod_right_eq_add_sum_cond X O Y P hX hO hY, Fintype.sum_bool]
  have h1 : Y ⁻¹' {true} = {ω | Y ω = true} := rfl
  have h0 : Y ⁻¹' {false} = {ω | Y ω = false} := rfl
  rw [h1, h0]; abel

private lemma mi_decomp_of_ae_indicator_pair
    (X : Ω → α) (O : Ω → β) (Y : Ω → Bool) (Y' : Ω → Bool) (P : Measure Ω)
    [IsProbabilityMeasure P]
    (hSB_α : StandardBorelSpace α) [Nonempty α]
    (hSB_β : StandardBorelSpace β) (hNE_β : Nonempty β)
    (hX : AEMeasurable X P) (hO : AEMeasurable O P)
    (hY : AEMeasurable Y P) (hY' : AEMeasurable Y' P)
    {g : β → Bool × Bool} (hg : Measurable g) (hYY_ae : (fun ω ↦ (Y ω, Y' ω)) =ᵐ[P] g ∘ O)
    (hdisj : P {ω | Y ω = true ∧ Y' ω = true} = 0) :
    mutualInfoRV X O P =
      mutualInfoRV X (fun ω ↦ (Y ω, Y' ω)) P +
        P {ω | Y ω = false ∧ Y' ω = false} *
          mutualInfoRV X O (P[|{ω | Y ω = false ∧ Y' ω = false}]) +
        P {ω | Y ω = true ∧ Y' ω = false} *
          mutualInfoRV X O (P[|{ω | Y ω = true ∧ Y' ω = false}]) +
        P {ω | Y ω = false ∧ Y' ω = true} *
          mutualInfoRV X O (P[|{ω | Y ω = false ∧ Y' ω = true}]) := by
  have : StandardBorelSpace α := hSB_α
  have : StandardBorelSpace β := hSB_β
  have hpre_tt : (fun ω ↦ (Y ω, Y' ω)) ⁻¹' {(true, true)} =
      {ω | Y ω = true ∧ Y' ω = true} := by ext ω; simp
  have hpre_eq : ∀ b₁ b₂ : Bool,
      (fun ω ↦ (Y ω, Y' ω)) ⁻¹' {(b₁, b₂)} = {ω | Y ω = b₁ ∧ Y' ω = b₂} := by
    intro b₁ b₂; ext ω; simp
  rw [← mutualInfoRV_eq_of_one_sided_ae hX hO hg hYY_ae,
    kernelMutualInfoRV_prod_right_eq_add_sum_cond X O (fun ω ↦ (Y ω, Y' ω)) P hX hO (hY.prodMk hY'),
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    hpre_tt, hdisj, zero_mul, zero_add]
  simp_rw [hpre_eq]; abel


private lemma mi_le_add_cmi_of_ae_factor
    (X : Ω → α) (O : Ω → β₁) (Z₀ : Ω → γ) (W : Ω → β₂)
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hSB_α : StandardBorelSpace α) [Nonempty α]
    (hSB_β₁ : StandardBorelSpace β₁)
    (hSB_β₂ : StandardBorelSpace β₂)
    (hSB_γ : StandardBorelSpace γ) (hNE_γ : Nonempty γ)
    (hX : AEMeasurable X Q) (hZ₀ : AEMeasurable Z₀ Q) (hW : AEMeasurable W Q)
    {f : β₂ × γ → β₁} (hf : Measurable f) (hf_ae : ∀ᵐ ω ∂Q, f (W ω, Z₀ ω) = O ω) :
    mutualInfoRV X O Q ≤ mutualInfoRV X W Q + kernelCondMutualInfoRV X Z₀ W Q := by
  have : StandardBorelSpace α := hSB_α
  have : StandardBorelSpace β₁ := hSB_β₁
  have : StandardBorelSpace β₂ := hSB_β₂
  have : StandardBorelSpace γ := hSB_γ
  calc
    mutualInfoRV X O Q ≤ mutualInfoRV X (fun ω ↦ (Z₀ ω, W ω)) Q :=
      mutualInfoRV_le_of_comp_ae hX (hZ₀.prodMk hW)
        (hf.comp (measurable_snd.prodMk measurable_fst)) (hf_ae.mono fun ω hω ↦ hω.symm)
    _ = mutualInfoRV X W Q + kernelCondMutualInfoRV X Z₀ W Q :=
      kernelMutualInfoRV_prod_right X Z₀ W Q hX hZ₀ hW

end InfoTheoryHelpers

section PDMMHelpers

variable {V : Type*} [Fintype V]

private lemma standardBorelSpace_pdmmObs (G : SimpleGraph V) [DecidableRel G.Adj]
    (V_c : Finset V) (T : ℕ) :
    StandardBorelSpace ((V_c → ℝ) × (Fin (T + 1) → V → ℝ) ×
      (∀ u : V, G.neighborFinset u → ℝ)) := by
  let _ : Countable V := Finite.to_countable
  let _ : ∀ u : V, Countable (G.neighborFinset u) := fun _ ↦ Subtype.countable
  infer_instance

private lemma standardBorelSpace_neighborFn (G : SimpleGraph V) [DecidableRel G.Adj] :
    StandardBorelSpace (∀ u : V, G.neighborFinset u → ℝ) := by
  let _ : Countable V := Finite.to_countable
  let _ : ∀ u : V, Countable (G.neighborFinset u) := fun _ ↦ Subtype.countable
  infer_instance


private lemma measurable_nodeMedian_local [Nonempty V] :
    Measurable (nodeMedian : (V → ℝ) → ℝ) := by
  let _ : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  have heq : (nodeMedian : (V → ℝ) → ℝ) = fun s ↦
      ProbabilityTheory.centralSampleMedian (s ∘ (Fintype.equivFin V).symm) :=
    funext fun s ↦ nodeMedian_def s
  rw [heq]
  exact ProbabilityTheory.measurable_centralSampleMedian.comp
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply ((Fintype.equivFin V).symm k))


private lemma measurable_pdmmMaxThreshold_fn (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) : Measurable (pdmmMaxThreshold G a c i) :=
  (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j))).div_const (c * G.degree i)

private lemma measurable_pdmmMinThreshold_fn (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) : Measurable (pdmmMinThreshold G a c i) :=
  (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j))).div_const (c * G.degree i)

private lemma measurable_pdmmMaxXUpdate_fn (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) :
    Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ pdmmMaxXUpdate G a c i q.1 q.2) :=
  ((measurable_pdmmMaxThreshold_fn G a c i).comp measurable_snd).max measurable_fst

private lemma measurable_pdmmMedXUpdate_fn (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) :
    Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ pdmmMedXUpdate G a c i q.1 q.2) :=
  Measurable.ite
    (measurableSet_lt measurable_fst ((measurable_pdmmMaxThreshold_fn G a c i).comp measurable_snd))
    ((measurable_pdmmMaxThreshold_fn G a c i).comp measurable_snd)
    (Measurable.ite
      (measurableSet_lt
        ((measurable_pdmmMinThreshold_fn G a c i).comp measurable_snd) measurable_fst)
      ((measurable_pdmmMinThreshold_fn G a c i).comp measurable_snd) measurable_fst)


end PDMMHelpers

section MedLeakageDecomposition

variable {V : Type*} [Fintype V]

/-- Upper active regime node set
$\mathcal{V}_{p1} = \{i \in \mathcal{V} \mid \forall t,\ u_{1,i}^{(t)} > s_i\}$
for median consensus. -/
noncomputable def medAboveSet (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) : Finset V := by
  classical exact Finset.univ.filter fun i : V ↦
    ∀ t : Fin (T + 1), s i < pdmmMedLowerThreshold G a c i ((pdmmMedTrajectory G a c s z₀ t.1).2 i)

/-- Membership characterization of `medAboveSet`. -/
lemma mem_medAboveSet_iff (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) :
    i ∈ medAboveSet G a c T s z₀ ↔ ∀ t : Fin (T + 1),
      s i < pdmmMedLowerThreshold G a c i ((pdmmMedTrajectory G a c s z₀ t.1).2 i) := by
  classical simp [medAboveSet]

/-- Lower active regime node set
$\mathcal{V}_{p2} = \{i \in \mathcal{V} \mid \forall t,\ u_{2,i}^{(t)} < s_i\}$
for median consensus. -/
noncomputable def medBelowSet (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) : Finset V := by
  classical exact Finset.univ.filter fun i : V ↦
    ∀ t : Fin (T + 1), pdmmMedUpperThreshold G a c i ((pdmmMedTrajectory G a c s z₀ t.1).2 i) < s i

/-- Membership characterization of `medBelowSet`. -/
lemma mem_medBelowSet_iff (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) :
    i ∈ medBelowSet G a c T s z₀ ↔ ∀ t : Fin (T + 1),
      pdmmMedUpperThreshold G a c i ((pdmmMedTrajectory G a c s z₀ t.1).2 i) < s i := by
  classical simp [medBelowSet]

/-- Boolean indicator $Y_i = \mathbb{I}_{\{i \in \mathcal{V}_{p1}\}}$ of membership in
`medAboveSet`. -/
noncomputable def medAboveInd (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) : Bool := by
  classical exact decide (i ∈ medAboveSet G a c T s z₀)

/-- `medAboveInd` equals `true` iff node `i` belongs to `medAboveSet`. -/
lemma medAboveInd_eq_true_iff (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) :
    medAboveInd G a c T s z₀ i = true ↔ i ∈ medAboveSet G a c T s z₀ := by
  classical simp [medAboveInd]

/-- `medAboveInd` equals `false` iff node `i` does not belong to `medAboveSet`. -/
lemma medAboveInd_eq_false_iff (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) :
    medAboveInd G a c T s z₀ i = false ↔ i ∉ medAboveSet G a c T s z₀ := by
  classical simp [medAboveInd]

/-- Boolean indicator $Y'_i = \mathbb{I}_{\{i \in \mathcal{V}_{p2}\}}$ of membership in
`medBelowSet`. -/
noncomputable def medBelowInd (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) : Bool := by
  classical exact decide (i ∈ medBelowSet G a c T s z₀)

/-- `medBelowInd` equals `true` iff node `i` belongs to `medBelowSet`. -/
lemma medBelowInd_eq_true_iff (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) :
    medBelowInd G a c T s z₀ i = true ↔ i ∈ medBelowSet G a c T s z₀ := by
  classical simp [medBelowInd]

/-- `medBelowInd` equals `false` iff node `i` does not belong to `medBelowSet`. -/
lemma medBelowInd_eq_false_iff (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) :
    medBelowInd G a c T s z₀ i = false ↔ i ∉ medBelowSet G a c T s z₀ := by
  classical simp [medBelowInd]

/-- Disjointness of $\mathcal{V}_{p1}$ and $\mathcal{V}_{p2}$ when `0 < c` and
`∀ i, 0 < G.degree i`. -/
theorem medAbove_disjoint_medBelow (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ)
    {c : ℝ} (hc : 0 < c) (hdeg : ∀ i : V, 0 < G.degree i) (T : ℕ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    Disjoint (medAboveSet G a c T s z₀) (medBelowSet G a c T s z₀) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  have h1 := (mem_medAboveSet_iff G a c T s z₀ i).mp hi1 ⟨0, Nat.zero_lt_succ T⟩
  have h2 := (mem_medBelowSet_iff G a c T s z₀ i).mp hi2 ⟨0, Nat.zero_lt_succ T⟩
  have hlt := pdmmMedLowerThreshold_lt_upper G a hc (hdeg i)
    ((pdmmMedTrajectory G a c s z₀ 0).2 i)
  linarith

/-- Consequently, $P(Y_i = 1, Y'_i = 1) = 0$ whenever `0 < c` and `∀ i, 0 < G.degree i`. -/
theorem prob_medAbove_and_medBelow_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) {c : ℝ} (hc : 0 < c) (hdeg : ∀ i : V, 0 < G.degree i) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → V → ℝ) (Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ) (i : V) :
    P {ω | medAboveInd G a c T (S ω) (Z₀ ω) i = true ∧
      medBelowInd G a c T (S ω) (Z₀ ω) i = true} = 0 := by
  have hemp : {ω | medAboveInd G a c T (S ω) (Z₀ ω) i = true ∧
      medBelowInd G a c T (S ω) (Z₀ ω) i = true} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact Finset.disjoint_left.mp (medAbove_disjoint_medBelow G a hc hdeg T (S ω) (Z₀ ω))
      ((medAboveInd_eq_true_iff G a c T (S ω) (Z₀ ω) i).mp h1)
      ((medBelowInd_eq_true_iff G a c T (S ω) (Z₀ ω) i).mp h2)
  rw [hemp, measure_empty]

/-- Non-degeneracy condition asserting no node's input lands on either median threshold boundary. -/
def NoMedBoundaryHit (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) : Prop :=
  ∀ (i : V) (t : Fin (T + 1)),
    pdmmMedLowerThreshold G a c i ((pdmmMedTrajectory G a c s z₀ t.1).2 i) ≠ s i ∧
      pdmmMedUpperThreshold G a c i ((pdmmMedTrajectory G a c s z₀ t.1).2 i) ≠ s i

/-- Unfolding lemma for `NoMedBoundaryHit`. -/
lemma noMedBoundaryHit_def (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    NoMedBoundaryHit G a c T s z₀ ↔ ∀ (i : V) (t : Fin (T + 1)),
      pdmmMedLowerThreshold G a c i ((pdmmMedTrajectory G a c s z₀ t.1).2 i) ≠ s i ∧
        pdmmMedUpperThreshold G a c i ((pdmmMedTrajectory G a c s z₀ t.1).2 i) ≠ s i := Iff.rfl

/-- Reduced active-regime observation $W_{\mathrm{med}}$ for median consensus. -/
noncomputable def medReducedObs (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (V_c : Finset V) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    (V → ℝ) × (V → Bool × Bool) := by
  classical exact ((fun j : V ↦
      if j ∈ V_c ∨ (¬ medAboveInd G a c T s z₀ j ∧ ¬ medBelowInd G a c T s z₀ j)
      then s j else 0),
    fun j : V ↦ (medAboveInd G a c T s z₀ j, medBelowInd G a c T s z₀ j))

private lemma medReducedObs_fst_of_mem_corrupt (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (T : ℕ) {V_c : Finset V} {j : V} (hj : j ∈ V_c)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    (medReducedObs G a c T V_c s z₀).1 j = s j := by classical simp [medReducedObs, hj]

private lemma medReducedObs_fst_of_not_mem_corrupt (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (T : ℕ) {V_c : Finset V} {j : V} (hj : j ∉ V_c)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    (medReducedObs G a c T V_c s z₀).1 j =
      if medAboveInd G a c T s z₀ j then 0
      else if medBelowInd G a c T s z₀ j then 0 else s j := by
  classical dsimp only [medReducedObs]
  by_cases ha : medAboveInd G a c T s z₀ j = true <;>
    by_cases hb : medBelowInd G a c T s z₀ j = true <;> simp [hj, ha, hb]

private lemma medReducedObs_snd (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (V_c : Finset V) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    (medReducedObs G a c T V_c s z₀).2 =
      fun j : V ↦ (medAboveInd G a c T s z₀ j, medBelowInd G a c T s z₀ j) := rfl

attribute [irreducible] medAboveSet medBelowSet medAboveInd medBelowInd medReducedObs

private lemma measurable_pdmmMedThreshold_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) (t : ℕ) :
    Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
        pdmmMedLowerThreshold G a c i ((pdmmMedTrajectory G a c p.1 p.2 t).2 i)) ∧
      Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
        pdmmMedUpperThreshold G a c i ((pdmmMedTrajectory G a c p.1 p.2 t).2 i)) := by
  have hz : Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      (pdmmMedTrajectory G a c p.1 p.2 t).2 i) :=
    (measurable_pi_apply i).comp
      (measurable_snd.comp ((measurable_pi_apply t).comp (measurable_pdmmMedTrajectory G a c)))
  exact ⟨(measurable_pdmmMaxThreshold_fn G a c i).comp hz,
    (measurable_pdmmMinThreshold_fn G a c i).comp hz⟩

/-- Borel measurability of `medAboveInd G a c T · · i` in `(s, z₀)`. -/
theorem measurable_medAboveInd (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (i : V) :
    Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      medAboveInd G a c T p.1 p.2 i) :=
  measurable_forall_lt_ind T _ (fun p _ ↦ p.1 i)
    (fun p t ↦ pdmmMedLowerThreshold G a c i ((pdmmMedTrajectory G a c p.1 p.2 t.1).2 i))
    (fun _ ↦ (measurable_pi_apply i).comp measurable_fst)
    (fun t ↦ (measurable_pdmmMedThreshold_step G a c i t.1).1)
    (fun p ↦ (medAboveInd_eq_true_iff G a c T p.1 p.2 i).trans
      (mem_medAboveSet_iff G a c T p.1 p.2 i))

/-- Borel measurability of `medBelowInd G a c T · · i` in `(s, z₀)`. -/
theorem measurable_medBelowInd (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (i : V) :
    Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      medBelowInd G a c T p.1 p.2 i) :=
  measurable_forall_lt_ind T _
    (fun p t ↦ pdmmMedUpperThreshold G a c i ((pdmmMedTrajectory G a c p.1 p.2 t.1).2 i))
    (fun p _ ↦ p.1 i)
    (fun t ↦ (measurable_pdmmMedThreshold_step G a c i t.1).2)
    (fun _ ↦ (measurable_pi_apply i).comp measurable_fst)
    (fun p ↦ (medBelowInd_eq_true_iff G a c T p.1 p.2 i).trans
      (mem_medBelowSet_iff G a c T p.1 p.2 i))

/-- Borel measurability of `medReducedObs G a c T V_c` in `(s, z₀)`. -/
theorem measurable_medReducedObs (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (V_c : Finset V) :
    Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      medReducedObs G a c T V_c p.1 p.2) := by
  have heq : (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      medReducedObs G a c T V_c p.1 p.2) =
      fun p ↦ ((fun j ↦ (medReducedObs G a c T V_c p.1 p.2).1 j),
        (fun j ↦ (medAboveInd G a c T p.1 p.2 j, medBelowInd G a c T p.1 p.2 j))) :=
    funext fun p ↦ Prod.ext rfl (medReducedObs_snd G a c T V_c p.1 p.2)
  rw [heq]
  refine (measurable_pi_iff.mpr fun j ↦ ?_).prodMk
    (measurable_pi_iff.mpr fun j ↦
      (measurable_medAboveInd G a c T j).prodMk (measurable_medBelowInd G a c T j))
  by_cases hj : j ∈ V_c
  · simp_rw [medReducedObs_fst_of_mem_corrupt G a c T hj]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp_rw [medReducedObs_fst_of_not_mem_corrupt G a c T hj]
    exact measurable_bool_ite
      (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦ medAboveInd G a c T p.1 p.2 j)
      (measurable_medAboveInd G a c T j) measurable_const
      (measurable_bool_ite
        (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦ medBelowInd G a c T p.1 p.2 j)
        (measurable_medBelowInd G a c T j)
        measurable_const ((measurable_pi_apply j).comp measurable_fst))

/-- The non-boundary-hit event `NoMedBoundaryHit` is Borel measurable in `(s, z₀)`. -/
theorem measurableSet_noMedBoundaryHit (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ)
    (c : ℝ) (T : ℕ) :
    MeasurableSet {p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) |
      NoMedBoundaryHit G a c T p.1 p.2} := by
  let _ : Countable V := Finite.to_countable
  have heq : {p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) |
      NoMedBoundaryHit G a c T p.1 p.2} = ⋂ i : V, ⋂ t : Fin (T + 1),
        ({p | pdmmMedLowerThreshold G a c i ((pdmmMedTrajectory G a c p.1 p.2 t.1).2 i) ≠ p.1 i} ∩
          {p | pdmmMedUpperThreshold G a c i
            ((pdmmMedTrajectory G a c p.1 p.2 t.1).2 i) ≠ p.1 i}) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter, NoMedBoundaryHit, Set.mem_inter_iff]
  rw [heq]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun t ↦
    (measurableSet_eq_fun (measurable_pdmmMedThreshold_step G a c i t.1).1
        ((measurable_pi_apply i).comp measurable_fst)).compl.inter
      (measurableSet_eq_fun (measurable_pdmmMedThreshold_step G a c i t.1).2
        ((measurable_pi_apply i).comp measurable_fst)).compl

/-- Forward Borel reconstruction for median consensus: when `0 < c` and `∀ i, 0 < G.degree i`,
`pdmmObs` of `pdmmMedTrajectory` is everywhere a Borel-measurable function of
`(medReducedObs, z₀)`. -/
theorem exists_measurable_pdmmObs_of_medReducedObs
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ i : V, 0 < G.degree i) (T : ℕ) (V_c : Finset V) :
    ∃ f : ((V → ℝ) × (V → Bool × Bool)) × (∀ i : V, G.neighborFinset i → ℝ) →
        (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ),
      Measurable f ∧ ∀ (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ),
        f (medReducedObs G a c T V_c s z₀, z₀) =
          pdmmObs G V_c T s z₀ (fun t ↦ (pdmmMedTrajectory G a c s z₀ t.1).1) := by
  let W := (V → ℝ) × (V → Bool × Bool)
  refine exists_measurable_pdmmObs_of_masked G a c (pdmmMedXUpdate G a c) T V_c
    (medReducedObs G a c T V_c) Prod.fst measurable_fst
    (fun w j z_in ↦ if (w.2 j).1 then pdmmMedLowerThreshold G a c j z_in
      else if (w.2 j).2 then pdmmMedUpperThreshold G a c j z_in
      else pdmmMedXUpdate G a c j (w.1 j) z_in)
    (fun j ↦ measurable_bool_ite (fun q : W × (G.neighborFinset j → ℝ) ↦ (q.1.2 j).1)
      (measurable_fst.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
      (measurable_comp_snd (measurable_pdmmMaxThreshold_fn G a c j))
      (measurable_bool_ite (fun q : W × (G.neighborFinset j → ℝ) ↦ (q.1.2 j).2)
        (measurable_snd.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
        (measurable_comp_snd (measurable_pdmmMinThreshold_fn G a c j))
        (measurable_comp_prodMk (measurable_pdmmMedXUpdate_fn G a c j)
          ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)) measurable_snd)))
    (fun s z₀ j ↦ medReducedObs_fst_of_mem_corrupt G a c T j.2 s z₀)
    (fun s z₀ t ht j ↦ ?_)
  rw [medReducedObs_snd]
  have hx : (pdmmMedTrajectory G a c s z₀ t).1 j =
      pdmmMedXUpdate G a c j (s j) ((pdmmMedTrajectory G a c s z₀ t).2 j) :=
    pdmmTrajectory_fst G a c (pdmmMedXUpdate G a c) s z₀ t j
  have hlu := pdmmMedLowerThreshold_lt_upper G a hc (hdeg j)
    ((pdmmMedTrajectory G a c s z₀ t).2 j)
  by_cases h1 : medAboveInd G a c T s z₀ j = true
  · simp only [h1, ↓reduceIte]
    have hlt := (mem_medAboveSet_iff G a c T s z₀ j).mp
      ((medAboveInd_eq_true_iff G a c T s z₀ j).mp h1) ⟨t, Nat.lt_succ_of_le ht⟩
    rw [pdmmMedXUpdate_eq_clamp G a c j (s j) _ (le_of_lt hlu),
      min_eq_right (le_trans (le_of_lt hlt) (le_of_lt hlu)), max_eq_left (le_of_lt hlt)] at hx
    exact hx.symm
  · have hf1 : medAboveInd G a c T s z₀ j = false := Bool.eq_false_iff.mpr h1
    simp only [hf1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : medBelowInd G a c T s z₀ j = true
    · simp only [h2, ↓reduceIte]
      have hgt := (mem_medBelowSet_iff G a c T s z₀ j).mp
        ((medBelowInd_eq_true_iff G a c T s z₀ j).mp h2) ⟨t, Nat.lt_succ_of_le ht⟩
      rw [pdmmMedXUpdate_eq_clamp G a c j (s j) _ (le_of_lt hlu),
        min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hlu)] at hx
      exact hx.symm
    · have hf2 : medBelowInd G a c T s z₀ j = false := Bool.eq_false_iff.mpr h2
      simp only [hf2, Bool.false_eq_true, ↓reduceIte]
      by_cases hj : j ∈ V_c
      · rw [medReducedObs_fst_of_mem_corrupt G a c T hj]; exact hx.symm
      · rw [medReducedObs_fst_of_not_mem_corrupt G a c T hj]
        simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte]; exact hx.symm

/-- Indicator extraction for median consensus: when `0 < c` and `∀ i, 0 < G.degree i`, under
`NoMedBoundaryHit`, `(medAboveInd, medBelowInd)` is a Borel-measurable function of `pdmmObs`. -/
theorem exists_measurable_medInd_of_pdmmObs
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ i : V, 0 < G.degree i) (T : ℕ) (V_c : Finset V) :
    ∃ g : (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) →
        (V → Bool × Bool),
      Measurable g ∧ ∀ (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ),
        NoMedBoundaryHit G a c T s z₀ →
          g (pdmmObs G V_c T s z₀ (fun t ↦ (pdmmMedTrajectory G a c s z₀ t.1).1)) =
            fun j : V ↦ (medAboveInd G a c T s z₀ j, medBelowInd G a c T s z₀ j) := by
  let Obs := (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ)
  let u₁Rec : Obs → Fin (T + 1) → V → ℝ := fun obs t j ↦
    pdmmMedLowerThreshold G a c j (pdmmDualRec G a c T V_c obs t j)
  let u₂Rec : Obs → Fin (T + 1) → V → ℝ := fun obs t j ↦
    pdmmMedUpperThreshold G a c j (pdmmDualRec G a c T V_c obs t j)
  let g₁ : Obs → V → Bool := fun obs j ↦
    @decide (∀ t : Fin (T + 1), obs.2.1 t j = u₁Rec obs t j) (Classical.propDecidable _)
  let g₂ : Obs → V → Bool := fun obs j ↦
    @decide (∀ t : Fin (T + 1), obs.2.1 t j = u₂Rec obs t j) (Classical.propDecidable _)
  have hxProj : ∀ (t : Fin (T + 1)) (j : V), Measurable (fun obs : Obs ↦ obs.2.1 t j) :=
    fun t j ↦ (measurable_pi_apply j).comp
      ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd))
  have hg₁ : Measurable g₁ := measurable_trajEqIndicator T u₁Rec (fun obs t j ↦ obs.2.1 t j)
    (fun t j ↦ (measurable_pdmmMaxThreshold_fn G a c j).comp
      ((measurable_pi_apply j).comp (measurable_pdmmDualRec G a c T V_c t))) hxProj
  have hg₂ : Measurable g₂ := measurable_trajEqIndicator T u₂Rec (fun obs t j ↦ obs.2.1 t j)
    (fun t j ↦ (measurable_pdmmMinThreshold_fn G a c j).comp
      ((measurable_pi_apply j).comp (measurable_pdmmDualRec G a c T V_c t))) hxProj
  refine ⟨fun obs j ↦ (g₁ obs j, g₂ obs j), measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp hg₁).prodMk ((measurable_pi_apply j).comp hg₂),
    fun s z₀ hnobnd ↦ ?_⟩
  let obs := pdmmObs G V_c T s z₀ (fun t ↦ (pdmmMedTrajectory G a c s z₀ t.1).1)
  have hobs21 : obs.2.1 = fun t : Fin (T + 1) ↦ (pdmmMedTrajectory G a c s z₀ t.1).1 := by
    dsimp only [obs]; rw [pdmmObs_def]
  have hu₁_eq : ∀ (t : Fin (T + 1)) (j : V),
      u₁Rec obs t j = pdmmMedLowerThreshold G a c j ((pdmmMedTrajectory G a c s z₀ t.1).2 j) := by
    intro t j; dsimp only [u₁Rec, obs]; rw [pdmmDualRec_def, pdmmObs_def]
    exact congrArg (fun z ↦ pdmmMedLowerThreshold G a c j (z j))
      (dualFromPrimal_eq_pdmmTrajectory G a c (pdmmMedXUpdate G a c) s z₀ t.1)
  have hu₂_eq : ∀ (t : Fin (T + 1)) (j : V),
      u₂Rec obs t j = pdmmMedUpperThreshold G a c j ((pdmmMedTrajectory G a c s z₀ t.1).2 j) := by
    intro t j; dsimp only [u₂Rec, obs]; rw [pdmmDualRec_def, pdmmObs_def]
    exact congrArg (fun z ↦ pdmmMedUpperThreshold G a c j (z j))
      (dualFromPrimal_eq_pdmmTrajectory G a c (pdmmMedXUpdate G a c) s z₀ t.1)
  funext j; dsimp only [g₁, g₂]
  have h1_iff : (∀ t : Fin (T + 1), obs.2.1 t j = u₁Rec obs t j) ↔
      j ∈ medAboveSet G a c T s z₀ := by
    rw [mem_medAboveSet_iff]; simp only [hu₁_eq, hobs21]
    refine ⟨fun hall t ↦ ?_, fun hall t ↦ ?_⟩
    · have hlu := pdmmMedLowerThreshold_lt_upper G a hc (hdeg j)
        ((pdmmMedTrajectory G a c s z₀ t.1).2 j)
      have hx : (pdmmMedTrajectory G a c s z₀ t.1).1 j =
          pdmmMedLowerThreshold G a c j ((pdmmMedTrajectory G a c s z₀ t.1).2 j) := hall t
      have hstep : (pdmmMedTrajectory G a c s z₀ t.1).1 j =
          pdmmMedXUpdate G a c j (s j) ((pdmmMedTrajectory G a c s z₀ t.1).2 j) :=
        pdmmTrajectory_fst G a c (pdmmMedXUpdate G a c) s z₀ t.1 j
      rw [pdmmMedXUpdate_eq_clamp G a c j (s j) _ (le_of_lt hlu)] at hstep
      have hmax := max_eq_left_iff.mp (hstep.symm.trans hx)
      have hsle : s j ≤ pdmmMedLowerThreshold G a c j ((pdmmMedTrajectory G a c s z₀ t.1).2 j) := by
        by_contra hlt; push Not at hlt; linarith [lt_min hlu hlt]
      exact lt_of_le_of_ne hsle (hnobnd j t).1.symm
    · have hlu := pdmmMedLowerThreshold_lt_upper G a hc (hdeg j)
        ((pdmmMedTrajectory G a c s z₀ t.1).2 j)
      have hstep : (pdmmMedTrajectory G a c s z₀ t.1).1 j =
          pdmmMedXUpdate G a c j (s j) ((pdmmMedTrajectory G a c s z₀ t.1).2 j) :=
        pdmmTrajectory_fst G a c (pdmmMedXUpdate G a c) s z₀ t.1 j
      rw [pdmmMedXUpdate_eq_clamp G a c j (s j) _ (le_of_lt hlu),
        min_eq_right (le_trans (le_of_lt (hall t)) (le_of_lt hlu)),
        max_eq_left (le_of_lt (hall t))] at hstep
      exact hstep
  have h2_iff : (∀ t : Fin (T + 1), obs.2.1 t j = u₂Rec obs t j) ↔
      j ∈ medBelowSet G a c T s z₀ := by
    rw [mem_medBelowSet_iff]; simp only [hu₂_eq, hobs21]
    refine ⟨fun hall t ↦ ?_, fun hall t ↦ ?_⟩
    · have hlu := pdmmMedLowerThreshold_lt_upper G a hc (hdeg j)
        ((pdmmMedTrajectory G a c s z₀ t.1).2 j)
      have hx : (pdmmMedTrajectory G a c s z₀ t.1).1 j =
          pdmmMedUpperThreshold G a c j ((pdmmMedTrajectory G a c s z₀ t.1).2 j) := hall t
      have hstep : (pdmmMedTrajectory G a c s z₀ t.1).1 j =
          pdmmMedXUpdate G a c j (s j) ((pdmmMedTrajectory G a c s z₀ t.1).2 j) :=
        pdmmTrajectory_fst G a c (pdmmMedXUpdate G a c) s z₀ t.1 j
      rw [pdmmMedXUpdate_eq_clamp G a c j (s j) _ (le_of_lt hlu)] at hstep
      have hmin : min (pdmmMedUpperThreshold G a c j ((pdmmMedTrajectory G a c s z₀ t.1).2 j))
          (s j) = pdmmMedUpperThreshold G a c j ((pdmmMedTrajectory G a c s z₀ t.1).2 j) := by
        by_contra hne
        have hlt := lt_of_le_of_ne (min_le_left _ _) hne
        linarith [max_lt hlu hlt, hstep.symm.trans hx]
      exact lt_of_le_of_ne (min_eq_left_iff.mp hmin) (hnobnd j t).2
    · have hlu := pdmmMedLowerThreshold_lt_upper G a hc (hdeg j)
        ((pdmmMedTrajectory G a c s z₀ t.1).2 j)
      have hstep : (pdmmMedTrajectory G a c s z₀ t.1).1 j =
          pdmmMedXUpdate G a c j (s j) ((pdmmMedTrajectory G a c s z₀ t.1).2 j) :=
        pdmmTrajectory_fst G a c (pdmmMedXUpdate G a c) s z₀ t.1 j
      rw [pdmmMedXUpdate_eq_clamp G a c j (s j) _ (le_of_lt hlu),
        min_eq_left (le_of_lt (hall t)), max_eq_right (le_of_lt hlu)] at hstep
      exact hstep
  refine Prod.ext ?_ ?_
  · by_cases hm : j ∈ medAboveSet G a c T s z₀
    · rw [@decide_eq_true _ (Classical.propDecidable _) (h1_iff.mpr hm),
        (medAboveInd_eq_true_iff G a c T s z₀ j).mpr hm]
    · rw [@decide_eq_false _ (Classical.propDecidable _) (mt h1_iff.mp hm),
        (medAboveInd_eq_false_iff G a c T s z₀ j).mpr hm]
  · by_cases hm : j ∈ medBelowSet G a c T s z₀
    · rw [@decide_eq_true _ (Classical.propDecidable _) (h2_iff.mpr hm),
        (medBelowInd_eq_true_iff G a c T s z₀ j).mpr hm]
    · rw [@decide_eq_false _ (Classical.propDecidable _) (mt h2_iff.mp hm),
        (medBelowInd_eq_false_iff G a c T s z₀ j).mpr hm]

/-- **Theorem 2 (Four-term trajectory-regime decomposition for median consensus)**: when `0 < c`,
`∀ i, 0 < G.degree i`, and `NoMedBoundaryHit` holds almost surely, $I(S_i; \mathcal{O})$ decomposes
into $I(S_i; Y_i, Y'_i)$ plus the three weighted conditional mutual informations over
$(Y_i, Y'_i) \in \{(0, 0), (1, 0), (0, 1)\}$ (the $(1, 1)$ event having probability zero). -/
theorem thm_med_l1_decomposition
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ i : V, 0 < G.degree i) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hae : ∀ᵐ ω ∂P, NoMedBoundaryHit G a c T (S ω) (Z₀ ω)) (i : V) :
    let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMedTrajectory G a c (S ω) (Z₀ ω) t.1).1)
    let Y := fun j ω ↦ medAboveInd G a c T (S ω) (Z₀ ω) j
    let Y' := fun j ω ↦ medBelowInd G a c T (S ω) (Z₀ ω) j
    mutualInfoRV (fun ω ↦ S ω i) O P =
      mutualInfoRV (fun ω ↦ S ω i) (fun ω ↦ (Y i ω, Y' i ω)) P +
        P {ω | Y i ω = false ∧ Y' i ω = false} *
          mutualInfoRV (fun ω ↦ S ω i) O (P[|{ω | Y i ω = false ∧ Y' i ω = false}]) +
        P {ω | Y i ω = true ∧ Y' i ω = false} *
          mutualInfoRV (fun ω ↦ S ω i) O (P[|{ω | Y i ω = true ∧ Y' i ω = false}]) +
        P {ω | Y i ω = false ∧ Y' i ω = true} *
          mutualInfoRV (fun ω ↦ S ω i) O (P[|{ω | Y i ω = false ∧ Y' i ω = true}]) := by
  intro O Y Y'
  obtain ⟨g, hg_meas, hg_eq⟩ := exists_measurable_medInd_of_pdmmObs G a hc hdeg T V_c
  have hg_i : Measurable (fun obs ↦ g obs i) := (measurable_pi_apply i).comp hg_meas
  have hO_meas : AEMeasurable O P :=
    aemeasurable_pdmmObs_traj G a c (pdmmMedXUpdate G a c)
      (measurable_pdmmMedXUpdate_fn G a c) V_c T P hS hZ₀
  have hY_meas : AEMeasurable (Y i) P :=
    (measurable_medAboveInd G a c T i).comp_aemeasurable (hS.prodMk hZ₀)
  have hY'_meas : AEMeasurable (Y' i) P :=
    (measurable_medBelowInd G a c T i).comp_aemeasurable (hS.prodMk hZ₀)
  refine mi_decomp_of_ae_indicator_pair (fun ω ↦ S ω i) O (Y i) (Y' i) P
    (inferInstance : StandardBorelSpace ℝ) (standardBorelSpace_pdmmObs G V_c T)
    ⟨(fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0)⟩
    ((measurable_pi_apply i).comp_aemeasurable hS) hO_meas hY_meas hY'_meas hg_i ?_
    (prob_medAbove_and_medBelow_eq_zero G a hc hdeg T P S Z₀ i)
  filter_upwards [hae] with ω hω
  dsimp only [Function.comp_apply, O]; rw [hg_eq (S ω) (Z₀ ω) hω]

/-- **Theorem 2, window-entry bound**: on $(Y_i, Y'_i) = (0, 0)$, the adversarial leakage is
bounded by the conditional self-information $I(S_i; S_i \mid Y_i = 0, Y'_i = 0)$. -/
theorem thm_med_l1_window_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P) (i : V)
    (hP00 : P {ω | medAboveInd G a c T (S ω) (Z₀ ω) i = false ∧
      medBelowInd G a c T (S ω) (Z₀ ω) i = false} ≠ 0) :
    let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMedTrajectory G a c (S ω) (Z₀ ω) t.1).1)
    let E₀₀ : Set Ω := {ω | medAboveInd G a c T (S ω) (Z₀ ω) i = false ∧
      medBelowInd G a c T (S ω) (Z₀ ω) i = false}
    mutualInfoRV (fun ω ↦ S ω i) O (P[|E₀₀]) ≤
      mutualInfoRV (fun ω ↦ S ω i) (fun ω ↦ S ω i) (P[|E₀₀]) := by
  intro O E₀₀
  have : IsProbabilityMeasure (P[|E₀₀]) := cond_isProbabilityMeasure hP00
  exact kernelMutualInfoRV_le_self (fun ω ↦ S ω i) O (P[|E₀₀])
    ((measurable_pi_apply i).comp_aemeasurable (hS.mono_ac cond_absolutelyContinuous))
    (aemeasurable_pdmmObs_traj G a c (pdmmMedXUpdate G a c)
      (measurable_pdmmMedXUpdate_fn G a c) V_c T (P[|E₀₀])
      (hS.mono_ac cond_absolutelyContinuous) (hZ₀.mono_ac cond_absolutelyContinuous))

private lemma thm_med_l1_event_active_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ i : V, 0 < G.degree i) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P) (i : V)
    {E : Set Ω} (hPE : P E ≠ 0) :
    let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMedTrajectory G a c (S ω) (Z₀ ω) t.1).1)
    let W_med := fun ω ↦ medReducedObs G a c T V_c (S ω) (Z₀ ω)
    mutualInfoRV (fun ω ↦ S ω i) O (P[|E]) ≤
      mutualInfoRV (fun ω ↦ S ω i) W_med (P[|E]) +
        kernelCondMutualInfoRV (fun ω ↦ S ω i) Z₀ W_med (P[|E]) := by
  intro O W_med
  have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure hPE
  obtain ⟨f, hf_meas, hf_eq⟩ := exists_measurable_pdmmObs_of_medReducedObs G a hc hdeg T V_c
  exact mi_le_add_cmi_of_ae_factor (fun ω ↦ S ω i) O Z₀ W_med (P[|E])
    (inferInstance : StandardBorelSpace ℝ)
    (standardBorelSpace_pdmmObs G V_c T)
    inferInstance (standardBorelSpace_neighborFn G) ⟨fun _ _ ↦ 0⟩
    ((measurable_pi_apply i).comp_aemeasurable (hS.mono_ac cond_absolutelyContinuous))
    (hZ₀.mono_ac cond_absolutelyContinuous)
    ((measurable_medReducedObs G a c T V_c).comp_aemeasurable
      ((hS.prodMk hZ₀).mono_ac cond_absolutelyContinuous))
    hf_meas (ae_of_all (P[|E]) fun ω ↦ hf_eq (S ω) (Z₀ ω))

/-- **Theorem 2, active-regime bounds**: on both active events $(Y_i, Y'_i) = (1, 0)$ and
$(Y_i, Y'_i) = (0, 1)$, the conditional leakage is bounded by
$I(S_i; W_{\mathrm{med}} \mid E) + I(S_i; Z^{(0)} \mid W_{\mathrm{med}}, E)$. -/
theorem thm_med_l1_active_bounds
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ i : V, 0 < G.degree i) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P) (i : V) :
    let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMedTrajectory G a c (S ω) (Z₀ ω) t.1).1)
    let W_med := fun ω ↦ medReducedObs G a c T V_c (S ω) (Z₀ ω)
    let E₁₀ : Set Ω := {ω | medAboveInd G a c T (S ω) (Z₀ ω) i = true ∧
      medBelowInd G a c T (S ω) (Z₀ ω) i = false}
    let E₀₁ : Set Ω := {ω | medAboveInd G a c T (S ω) (Z₀ ω) i = false ∧
      medBelowInd G a c T (S ω) (Z₀ ω) i = true}
    (P E₁₀ ≠ 0 →
      mutualInfoRV (fun ω ↦ S ω i) O (P[|E₁₀]) ≤
        mutualInfoRV (fun ω ↦ S ω i) W_med (P[|E₁₀]) +
          kernelCondMutualInfoRV (fun ω ↦ S ω i) Z₀ W_med (P[|E₁₀])) ∧
    (P E₀₁ ≠ 0 →
      mutualInfoRV (fun ω ↦ S ω i) O (P[|E₀₁]) ≤
        mutualInfoRV (fun ω ↦ S ω i) W_med (P[|E₀₁]) +
          kernelCondMutualInfoRV (fun ω ↦ S ω i) Z₀ W_med (P[|E₀₁])) :=
  ⟨fun hP10 ↦ thm_med_l1_event_active_bound G a hc hdeg T V_c P hS hZ₀ i hP10,
   fun hP01 ↦ thm_med_l1_event_active_bound G a hc hdeg T V_c P hS hZ₀ i hP01⟩

/-- Corollary of `thm_med_l1_active_bounds` under deterministic initialization `Z₀`: the collider
term vanishes and both active-regime bounds simplify to
$I(S_i; \mathcal{O} \mid E) \le I(S_i; W_{\mathrm{med}} \mid E)$. -/
theorem thm_med_l1_active_bounds_of_const_init
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ i : V, 0 < G.degree i) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hZ₀_const : ∃ z₀_c, ∀ᵐ ω ∂P, Z₀ ω = z₀_c) (i : V) :
    let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMedTrajectory G a c (S ω) (Z₀ ω) t.1).1)
    let W_med := fun ω ↦ medReducedObs G a c T V_c (S ω) (Z₀ ω)
    let E₁₀ : Set Ω := {ω | medAboveInd G a c T (S ω) (Z₀ ω) i = true ∧
      medBelowInd G a c T (S ω) (Z₀ ω) i = false}
    let E₀₁ : Set Ω := {ω | medAboveInd G a c T (S ω) (Z₀ ω) i = false ∧
      medBelowInd G a c T (S ω) (Z₀ ω) i = true}
    (P E₁₀ ≠ 0 →
      mutualInfoRV (fun ω ↦ S ω i) O (P[|E₁₀]) ≤
        mutualInfoRV (fun ω ↦ S ω i) W_med (P[|E₁₀])) ∧
    (P E₀₁ ≠ 0 →
      mutualInfoRV (fun ω ↦ S ω i) O (P[|E₀₁]) ≤
        mutualInfoRV (fun ω ↦ S ω i) W_med (P[|E₀₁])) := by
  intro O W_med E₁₀ E₀₁
  obtain ⟨z₀_c, hz₀⟩ := hZ₀_const
  obtain ⟨h10, h01⟩ := thm_med_l1_active_bounds G a hc hdeg T V_c P hS hZ₀ i
  refine ⟨fun hP10 ↦ ?_, fun hP01 ↦ ?_⟩
  · have : IsProbabilityMeasure (P[|E₁₀]) := cond_isProbabilityMeasure hP10
    have h := h10 hP10
    rwa [kernelCondMutualInfoRV_eq_zero_of_const_middle (fun ω ↦ S ω i) W_med (P[|E₁₀])
      ⟨z₀_c, cond_absolutelyContinuous.ae_eq hz₀⟩, add_zero] at h
  · have : IsProbabilityMeasure (P[|E₀₁]) := cond_isProbabilityMeasure hP01
    have h := h01 hP01
    rwa [kernelCondMutualInfoRV_eq_zero_of_const_middle (fun ω ↦ S ω i) W_med (P[|E₀₁])
      ⟨z₀_c, cond_absolutelyContinuous.ae_eq hz₀⟩, add_zero] at h

end MedLeakageDecomposition

section MedIdealAchievability

variable {V : Type*} [Fintype V] [Nonempty V]

private lemma exists_idealMed_to_reduced (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V) :
    ∃ φ : ℝ × (V_c → ℝ) × (V → Bool × Bool) → (V → ℝ) × (V → Bool × Bool),
      Measurable φ ∧
      ∀ (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ),
        (∀ j : V,
          (j ∈ medAboveSet G a c T s z₀ ↔ s j < nodeMedian s) ∧
          (j ∈ medBelowSet G a c T s z₀ ↔ nodeMedian s < s j)) →
        φ (nodeMedian s, (fun j : V_c ↦ s j.1),
          (fun j : V ↦ (@decide (s j ≤ nodeMedian s) (Classical.propDecidable _),
            @decide (nodeMedian s ≤ s j) (Classical.propDecidable _)))) =
          medReducedObs G a c T V_c s z₀ := by
  classical
  let IdealMed := ℝ × (V_c → ℝ) × (V → Bool × Bool)
  let ReducedMed := (V → ℝ) × (V → Bool × Bool)
  let φ : IdealMed → ReducedMed := fun idl ↦
    ((fun j : V ↦ if hj : j ∈ V_c then idl.2.1 ⟨j, hj⟩
        else if (idl.2.2 j).1 && (idl.2.2 j).2 then idl.1 else 0),
     fun j : V ↦ ((idl.2.2 j).1 && !(idl.2.2 j).2, !(idl.2.2 j).1 && (idl.2.2 j).2))
  have hφ : Measurable φ := by
    refine (measurable_pi_iff.mpr fun j ↦ ?_).prodMk
      (measurable_pi_iff.mpr fun j ↦
        (Measurable.of_discrete (f := fun b : Bool × Bool ↦ (b.1 && !b.2, !b.1 && b.2))).comp
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
    by_cases hj : j ∈ V_c
    · simp only [hj, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, hj⟩ : V_c)).comp (measurable_fst.comp measurable_snd)
    · simp only [hj, ↓reduceDIte]
      exact measurable_bool_ite (fun idl : IdealMed ↦ (idl.2.2 j).1 && (idl.2.2 j).2)
        ((Measurable.of_discrete (f := fun b : Bool × Bool ↦ b.1 && b.2)).comp
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
        measurable_fst measurable_const
  refine ⟨φ, hφ, fun s z₀ hsides ↦ ?_⟩
  have hind1 : ∀ j : V, medAboveInd G a c T s z₀ j =
      (@decide (s j ≤ nodeMedian s) (Classical.propDecidable _) &&
        !@decide (nodeMedian s ≤ s j) (Classical.propDecidable _)) := fun j ↦ by
    rcases lt_trichotomy (s j) (nodeMedian s) with hlt | heq | hgt
    · simp [(medAboveInd_eq_true_iff G a c T s z₀ j).mpr ((hsides j).1.mpr hlt),
        le_of_lt hlt, not_le.mpr hlt]
    · simp [(medAboveInd_eq_false_iff G a c T s z₀ j).mpr
        (fun hm ↦ lt_irrefl _ (heq ▸ (hsides j).1.mp hm)), heq]
    · simp [(medAboveInd_eq_false_iff G a c T s z₀ j).mpr
        (fun hm ↦ lt_asymm hgt ((hsides j).1.mp hm)), not_le.mpr hgt]
  have hind2 : ∀ j : V, medBelowInd G a c T s z₀ j =
      (!@decide (s j ≤ nodeMedian s) (Classical.propDecidable _) &&
        @decide (nodeMedian s ≤ s j) (Classical.propDecidable _)) := fun j ↦ by
    rcases lt_trichotomy (s j) (nodeMedian s) with hlt | heq | hgt
    · simp [(medBelowInd_eq_false_iff G a c T s z₀ j).mpr
        (fun hm ↦ lt_asymm hlt ((hsides j).2.mp hm)), not_le.mpr hlt]
    · simp [(medBelowInd_eq_false_iff G a c T s z₀ j).mpr
        (fun hm ↦ lt_irrefl _ (heq ▸ (hsides j).2.mp hm)), heq]
    · simp [(medBelowInd_eq_true_iff G a c T s z₀ j).mpr ((hsides j).2.mpr hgt),
        not_le.mpr hgt, le_of_lt hgt]
  dsimp only [φ]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦
    (Prod.ext (hind1 j).symm (hind2 j).symm).trans
      (congrFun (medReducedObs_snd G a c T V_c s z₀).symm j))
  by_cases hj : j ∈ V_c
  · simp [hj, medReducedObs_fst_of_mem_corrupt G a c T hj]
  · simp only [hj, ↓reduceDIte]
    rw [medReducedObs_fst_of_not_mem_corrupt G a c T hj]
    rcases lt_trichotomy (s j) (nodeMedian s) with hlt | heq | hgt
    · simp [not_le.mpr hlt, (medAboveInd_eq_true_iff G a c T s z₀ j).mpr ((hsides j).1.mpr hlt)]
    · have h1 : medAboveInd G a c T s z₀ j = false := (medAboveInd_eq_false_iff G a c T s z₀ j).mpr
        (fun hm ↦ lt_irrefl _ (heq ▸ (hsides j).1.mp hm))
      have h2 : medBelowInd G a c T s z₀ j = false := (medBelowInd_eq_false_iff G a c T s z₀ j).mpr
        (fun hm ↦ lt_irrefl _ (heq ▸ (hsides j).2.mp hm))
      simp [heq, h1, h2]
    · have h1 : medAboveInd G a c T s z₀ j = false := (medAboveInd_eq_false_iff G a c T s z₀ j).mpr
        (fun hm ↦ lt_asymm hgt ((hsides j).1.mp hm))
      simp [not_le.mpr hgt, h1,
        (medBelowInd_eq_true_iff G a c T s z₀ j).mpr ((hsides j).2.mpr hgt)]

/-- **Median ideal-world privacy achievability (Section 5.1.3)**: when `0 < c`,
`∀ i, 0 < G.degree i`, `Z₀` is independent of `S`, and almost surely $\mathcal{V}_{p1}$ and
$\mathcal{V}_{p2}$ separate inputs strictly below and strictly above `nodeMedian (S ω)`, the
adversary's mutual-information leakage is bounded above by the ideal-world benchmark. -/
theorem med_ideal_privacy_upper_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ i : V, 0 < G.degree i) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hindep : IndepFun Z₀ S P)
    (hae_sides : ∀ᵐ ω ∂P,
      ∀ j : V,
        (j ∈ medAboveSet G a c T (S ω) (Z₀ ω) ↔ S ω j < nodeMedian (S ω)) ∧
        (j ∈ medBelowSet G a c T (S ω) (Z₀ ω) ↔ nodeMedian (S ω) < S ω j))
    (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
          (fun t ↦ (pdmmMedTrajectory G a c (S ω) (Z₀ ω) t.1).1)) P ≤
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ (nodeMedian (S ω), (fun j : V_c ↦ S ω j.1),
          (fun j : V ↦ (@decide (S ω j ≤ nodeMedian (S ω)) (Classical.propDecidable _),
            @decide (nodeMedian (S ω) ≤ S ω j) (Classical.propDecidable _))))) P := by
  let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
    (fun t ↦ (pdmmMedTrajectory G a c (S ω) (Z₀ ω) t.1).1)
  let W_med := fun ω ↦ medReducedObs G a c T V_c (S ω) (Z₀ ω)
  let IdealMedFn : (V → ℝ) → ℝ × (V_c → ℝ) × (V → Bool × Bool) := fun s ↦
    (nodeMedian s, (fun j : V_c ↦ s j.1),
      (fun j : V ↦ (@decide (s j ≤ nodeMedian s) (Classical.propDecidable _),
        @decide (nodeMedian s ≤ s j) (Classical.propDecidable _))))
  have hIdeal_meas : Measurable IdealMedFn := measurable_nodeMedian_local.prodMk
    ((measurable_pi_iff.mpr fun j : V_c ↦ measurable_pi_apply j.1).prodMk
      (measurable_pi_iff.mpr fun j ↦
        (@measurable_decide_set (V → ℝ) _ (fun s ↦ s j ≤ nodeMedian s)
          (fun _ ↦ Classical.propDecidable _)
          (measurableSet_le (measurable_pi_apply j) measurable_nodeMedian_local)).prodMk
          (@measurable_decide_set (V → ℝ) _ (fun s ↦ nodeMedian s ≤ s j)
            (fun _ ↦ Classical.propDecidable _)
            (measurableSet_le measurable_nodeMedian_local (measurable_pi_apply j)))))
  obtain ⟨f, hf_meas, hf_eq⟩ := exists_measurable_pdmmObs_of_medReducedObs G a hc hdeg T V_c
  obtain ⟨φ, hφ_meas, hφ_eq⟩ := exists_idealMed_to_reduced G a c T V_c
  have hSi : AEMeasurable (fun ω ↦ S ω i) P := (measurable_pi_apply i).comp_aemeasurable hS
  have hW_meas : AEMeasurable W_med P :=
    (measurable_medReducedObs G a c T V_c).comp_aemeasurable (hS.prodMk hZ₀)
  have hW_ae : W_med =ᵐ[P] (φ ∘ IdealMedFn) ∘ S := by
    filter_upwards [hae_sides] with ω hsides; exact (hφ_eq (S ω) (Z₀ ω) hsides).symm
  have hcmi_zero : kernelCondMutualInfoRV (fun ω ↦ S ω i) Z₀ W_med P = 0 :=
    condMutualInfoRV_eq_zero_of_indepFun_comp
      (inferInstance : StandardBorelSpace ℝ) (standardBorelSpace_neighborFn G)
      hZ₀ hS hindep (measurable_pi_apply i) .rfl (hφ_meas.comp hIdeal_meas) hW_ae
  calc
    mutualInfoRV (fun ω ↦ S ω i) O P ≤
        mutualInfoRV (fun ω ↦ S ω i) W_med P + kernelCondMutualInfoRV (fun ω ↦ S ω i) Z₀ W_med P :=
      mi_le_add_cmi_of_ae_factor (fun ω ↦ S ω i) O Z₀ W_med P
        (inferInstance : StandardBorelSpace ℝ)
        (standardBorelSpace_pdmmObs G V_c T)
        inferInstance (standardBorelSpace_neighborFn G) ⟨fun _ _ ↦ 0⟩
        hSi hZ₀ hW_meas hf_meas (ae_of_all P fun ω ↦ hf_eq (S ω) (Z₀ ω))
    _ = mutualInfoRV (fun ω ↦ S ω i) W_med P := by rw [hcmi_zero, add_zero]
    _ ≤ mutualInfoRV (fun ω ↦ S ω i) (fun ω ↦ IdealMedFn (S ω)) P :=
      mutualInfoRV_le_of_comp_ae hSi (hIdeal_meas.comp_aemeasurable hS) hφ_meas hW_ae

/-- Protocol-level corollary of `med_ideal_privacy_upper_bound` for
`adversaryObs (pdmmMedProtocol G a c T)`. -/
theorem med_ideal_privacy_upper_bound_pdmmMedProtocol
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ i : V, 0 < G.degree i) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hindep : IndepFun Z₀ S P)
    (hae_sides : ∀ᵐ ω ∂P,
      ∀ j : V,
        (j ∈ medAboveSet G a c T (S ω) (Z₀ ω) ↔ S ω j < nodeMedian (S ω)) ∧
        (j ∈ medBelowSet G a c T (S ω) (Z₀ ω) ↔ nodeMedian (S ω) < S ω j))
    (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs (pdmmMedProtocol G a c T) V_c (S ω) (Z₀ ω)) P ≤
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ (nodeMedian (S ω), (fun j : V_c ↦ S ω j.1),
          (fun j : V ↦ (@decide (S ω j ≤ nodeMedian (S ω)) (Classical.propDecidable _),
            @decide (nodeMedian (S ω) ≤ S ω j) (Classical.propDecidable _))))) P := by
  rw [mutualInfoRV_adversaryObs_pdmmMedProtocol G a c hdeg V_c T P hS hZ₀ i]
  exact med_ideal_privacy_upper_bound G a hc hdeg T V_c P hS hZ₀ hindep hae_sides i

end MedIdealAchievability


end Papers.arxiv_2601_13001
