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
# Privacy Decomposition and Ideal-World Optimality for PDMM Maximum Consensus

This module formalizes Sections IV-A2–IV-A3 and Appendices C and D of Wenrui Yu,
Jaron Skovsted Gundersen, Richard Heusdens, and Qiongxiu Li,
"When Is Distributed Nonlinear Aggregation Private? Optimality and Information-Theoretical Bounds"
(`arXiv:2601.13001v1`), establishing the trajectory-regime mutual-information decomposition
(Theorem 1, eqs. (12)–(14)) and ideal-world achievability and two-sided optimality (Lemma 1) for
PDMM maximum consensus.

## Main declarations

* `Papers.«arxiv-2601.13001».maxActiveSet`, `Papers.«arxiv-2601.13001».maxActiveInd`,
  `Papers.«arxiv-2601.13001».NoMaxBoundaryHit`, `Papers.«arxiv-2601.13001».maxReducedObs`:
  active threshold-exceeding node set $\mathcal{V}_p$, Boolean regime indicators $Y_i$, boundary
  non-degeneracy predicate, and reduced active-regime observation.
* `Papers.«arxiv-2601.13001».exists_measurable_pdmmObs_of_maxReducedObs`,
  `Papers.«arxiv-2601.13001».exists_measurable_maxReducedObs_of_pdmmObs`: Lusin Borel
  equivalence between the full PDMM observation and the reduced active-regime summary.
* `Papers.«arxiv-2601.13001».thm_max_prime_decomposition`,
  `Papers.«arxiv-2601.13001».thm_max_prime_inactive`,
  `Papers.«arxiv-2601.13001».thm_max_prime_active_exact`,
  `Papers.«arxiv-2601.13001».thm_max_prime_active_of_const_init`,
  `Papers.«arxiv-2601.13001».thm_max_prime_active_cond_init`: Theorem 1 regime decomposition,
  inactive-regime full disclosure, and active-regime conditional mutual information identities.
* `Papers.«arxiv-2601.13001».not_mem_maxActiveSet_of_output_eq_nodeMax`,
  `Papers.«arxiv-2601.13001».mem_maxActiveSet_iff_ne_nodeMax`,
  `Papers.«arxiv-2601.13001».lemma_1_ideal_privacy_achievability`,
  `Papers.«arxiv-2601.13001».lemma_1_pdmmMaxProtocol`,
  `Papers.«arxiv-2601.13001».lemma_1_of_non_maximizer_active`,
  `Papers.«arxiv-2601.13001».pdmmMax_two_sided_optimality`,
  `Papers.«arxiv-2601.13001».pdmmMax_le_floodingMax_leakage`: Lemma 1 achievability of the
  ideal-world lower bound, two-sided matching of Proposition 1, and dominance over flooding.

## Source correspondence

From `main_with_app.tex` (`arXiv:2601.13001v1`):

* `\label{thm.max_prime}`, eqs. (12)–(14), and `\label{app:max_prime}` (Section IV-A2 &
  Appendix C): `maxActiveSet`, `maxActiveInd`, `thm_max_prime_decomposition`,
  `thm_max_prime_inactive`, `thm_max_prime_active_exact`, `thm_max_prime_active_of_const_init`,
  `thm_max_prime_active_cond_init`.
* `\label{lm.1}` and `\label{app:lm}` (Section IV-A3 & Appendix D):
  `lemma_1_ideal_privacy_achievability`, `lemma_1_pdmmMaxProtocol`,
  `lemma_1_of_non_maximizer_active`, `pdmmMax_two_sided_optimality`,
  `pdmmMax_le_floodingMax_leakage`.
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

private lemma mutualInfoRV_eq_self_of_comp_local
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hSB_β : StandardBorelSpace β) (hNE_β : Nonempty β)
    (hY : AEMeasurable Y P) {f : β → α} (hf : Measurable f) (hcomp : f ∘ Y =ᵐ[P] X) :
    mutualInfoRV X Y P = mutualInfoRV X X P := by
  have : StandardBorelSpace β := hSB_β
  exact kernelMutualInfoRV_eq_self_of_comp hY hf hcomp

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

private lemma mi_eq_prod_of_ae_equiv
    (X : Ω → α) (O : Ω → β₁) (Z₀ : Ω → γ) (W : Ω → β₂)
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hSB_α : StandardBorelSpace α) [Nonempty α]
    (hSB_β₁ : StandardBorelSpace β₁) (hNE_β₁ : Nonempty β₁)
    (hSB_β₂ : StandardBorelSpace β₂) [Nonempty β₂]
    (hSB_γ : StandardBorelSpace γ) (hNE_γ : Nonempty γ)
    (hX : AEMeasurable X Q) (hO : AEMeasurable O Q)
    (hZ₀ : AEMeasurable Z₀ Q) (hW : AEMeasurable W Q)
    {f : β₂ × γ → β₁} (hf : Measurable f) (hf_ae : ∀ᵐ ω ∂Q, f (W ω, Z₀ ω) = O ω)
    {g : β₁ → β₂ × γ} (hg : Measurable g) (hg_ae : ∀ᵐ ω ∂Q, g (O ω) = (W ω, Z₀ ω)) :
    mutualInfoRV X O Q = mutualInfoRV X W Q + kernelCondMutualInfoRV X Z₀ W Q ∧
      kernelCondMutualInfoRV X O Z₀ Q = kernelCondMutualInfoRV X W Z₀ Q := by
  have : StandardBorelSpace α := hSB_α
  have : StandardBorelSpace β₁ := hSB_β₁
  have : StandardBorelSpace β₂ := hSB_β₂
  have : StandardBorelSpace γ := hSB_γ
  refine ⟨?_, condMutualInfoRV_eq_of_fiber_equiv_ae X O W Z₀ Q hSB_α hSB_β₁ hSB_β₂ hX hO hW hZ₀
    (measurable_fst.comp (hg.comp measurable_fst))
    (hg_ae.mono fun ω hω ↦ by dsimp only [Function.comp_apply]; rw [hω]) hf
    (hf_ae.mono fun ω hω ↦ hω.symm)⟩
  have h_eq : mutualInfoRV X O Q = mutualInfoRV X (fun ω ↦ (Z₀ ω, W ω)) Q := by
    refine (kernelMutualInfoRV_eq_of_comp_ae hX hO measurable_id
      ((measurable_snd.comp hg).prodMk (measurable_fst.comp hg)) measurable_id
      (hf.comp (measurable_snd.prodMk measurable_fst)) .rfl ?_ .rfl ?_).symm
    · filter_upwards [hg_ae] with ω hω; dsimp only [Function.comp_apply]; rw [hω]
    · filter_upwards [hf_ae] with ω hω; exact hω
  rw [h_eq, kernelMutualInfoRV_prod_right X Z₀ W Q hX hZ₀ hW]

private lemma mi_eq_ideal_of_ae_retract
    {S_t Id_t : Type*} [MeasurableSpace S_t] [MeasurableSpace Id_t]
    (X : Ω → α) (Z₀ : Ω → γ) (S : Ω → S_t) (W : Ω → β) (P : Measure Ω)
    [IsProbabilityMeasure P]
    (hSB_α : StandardBorelSpace α) [Nonempty α]
    (hSB_γ : StandardBorelSpace γ) (hNE_γ : Nonempty γ)
    (hX : AEMeasurable X P) (hZ₀ : AEMeasurable Z₀ P) (hS : AEMeasurable S P)
    (hindep : IndepFun Z₀ S P)
    {fX : S_t → α} (hfX : Measurable fX) (hX_ae : X =ᵐ[P] fX ∘ S)
    {Idl : S_t → Id_t} (hIdl : Measurable Idl)
    {φ : Id_t → β} (hφ : Measurable φ) (hW_ae : W =ᵐ[P] (φ ∘ Idl) ∘ S)
    {ψ : β → Id_t} (hψ : Measurable ψ) (hψ_ae : ∀ᵐ ω ∂P, ψ (W ω) = Idl (S ω)) :
    mutualInfoRV X W P = mutualInfoRV X (Idl ∘ S) P ∧ kernelCondMutualInfoRV X Z₀ W P = 0 :=
  ⟨kernelMutualInfoRV_eq_of_comp_ae hX (hIdl.comp_aemeasurable hS) measurable_id hφ
      measurable_id hψ .rfl hW_ae.symm .rfl hψ_ae,
   condMutualInfoRV_eq_zero_of_indepFun_comp hSB_α hSB_γ hZ₀ hS hindep hfX hX_ae
     (hφ.comp hIdl) hW_ae⟩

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

private lemma measurable_nodeMax_local [Nonempty V] : Measurable (nodeMax : (V → ℝ) → ℝ) := by
  have heq : (nodeMax : (V → ℝ) → ℝ) =
      Finset.sup' (Finset.univ : Finset V) Finset.univ_nonempty fun i (s : V → ℝ) ↦ s i := by
    funext s; rw [nodeMax_def, Finset.sup'_apply]
  rw [heq]
  exact Finset.measurable_sup' (s := (Finset.univ : Finset V)) Finset.univ_nonempty
    (f := fun i (s : V → ℝ) ↦ s i) fun i _ ↦ measurable_pi_apply i

private lemma measurable_pdmmMaxThreshold_fn (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) : Measurable (pdmmMaxThreshold G a c i) :=
  (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j))).div_const (c * G.degree i)

private lemma measurable_pdmmMaxXUpdate_fn (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) :
    Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ pdmmMaxXUpdate G a c i q.1 q.2) :=
  ((measurable_pdmmMaxThreshold_fn G a c i).comp measurable_snd).max measurable_fst

end PDMMHelpers

section MaxLeakageDecomposition

variable {V : Type*} [Fintype V]

/-- Active threshold-exceeding node set
$\mathcal{V}_p = \{i \in \mathcal{V} \mid \forall t,\ u_i^{(t)} > s_i\}$. -/
noncomputable def maxActiveSet (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) : Finset V := by
  classical exact Finset.univ.filter fun i : V ↦
    ∀ t : Fin (T + 1), s i < pdmmMaxThreshold G a c i ((pdmmMaxTrajectory G a c s z₀ t.1).2 i)

/-- Membership characterization of `maxActiveSet`. -/
lemma mem_maxActiveSet_iff (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) :
    i ∈ maxActiveSet G a c T s z₀ ↔ ∀ t : Fin (T + 1),
      s i < pdmmMaxThreshold G a c i ((pdmmMaxTrajectory G a c s z₀ t.1).2 i) := by
  classical simp [maxActiveSet]

/-- Boolean indicator $Y_i = \mathbb{I}_{\{i \in \mathcal{V}_p\}}$ of membership in
`maxActiveSet`. -/
noncomputable def maxActiveInd (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) : Bool := by
  classical exact decide (i ∈ maxActiveSet G a c T s z₀)

/-- `maxActiveInd` equals `true` iff node `i` belongs to `maxActiveSet`. -/
lemma maxActiveInd_eq_true_iff (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) :
    maxActiveInd G a c T s z₀ i = true ↔ i ∈ maxActiveSet G a c T s z₀ := by
  classical simp [maxActiveInd]

/-- `maxActiveInd` equals `false` iff node `i` does not belong to `maxActiveSet`. -/
lemma maxActiveInd_eq_false_iff (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) :
    maxActiveInd G a c T s z₀ i = false ↔ i ∉ maxActiveSet G a c T s z₀ := by
  classical simp [maxActiveInd]

/-- Non-degeneracy condition asserting no node's maximum threshold equals its private input. -/
def NoMaxBoundaryHit (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) : Prop :=
  ∀ (i : V) (t : Fin (T + 1)),
    pdmmMaxThreshold G a c i ((pdmmMaxTrajectory G a c s z₀ t.1).2 i) ≠ s i

/-- Unfolding lemma for `NoMaxBoundaryHit`. -/
lemma noMaxBoundaryHit_def (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    NoMaxBoundaryHit G a c T s z₀ ↔ ∀ (i : V) (t : Fin (T + 1)),
      pdmmMaxThreshold G a c i ((pdmmMaxTrajectory G a c s z₀ t.1).2 i) ≠ s i := Iff.rfl

/-- Reduced active-regime observation
$W = (\{S_j\}_{j \in \mathcal{V}_c \cup (\mathcal{V} \setminus \mathcal{V}_p)}, \{Y_j\})$
for maximum consensus. -/
noncomputable def maxReducedObs (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (V_c : Finset V) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    (V → ℝ) × (V → Bool) := by
  classical exact ((fun j : V ↦ if j ∈ V_c ∨ ¬ maxActiveInd G a c T s z₀ j then s j else 0),
    maxActiveInd G a c T s z₀)

private lemma maxReducedObs_fst_of_mem_corrupt (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (T : ℕ) {V_c : Finset V} {j : V} (hj : j ∈ V_c)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    (maxReducedObs G a c T V_c s z₀).1 j = s j := by classical simp [maxReducedObs, hj]

private lemma maxReducedObs_fst_of_not_mem_corrupt (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (T : ℕ) {V_c : Finset V} {j : V} (hj : j ∉ V_c)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    (maxReducedObs G a c T V_c s z₀).1 j = if maxActiveInd G a c T s z₀ j then 0 else s j := by
  classical dsimp only [maxReducedObs]
  by_cases ha : maxActiveInd G a c T s z₀ j = true <;> simp [hj, ha]

private lemma maxReducedObs_snd (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (V_c : Finset V) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    (maxReducedObs G a c T V_c s z₀).2 = maxActiveInd G a c T s z₀ := rfl

attribute [irreducible] maxActiveSet maxActiveInd maxReducedObs

private lemma measurable_pdmmMaxThreshold_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) (t : ℕ) :
    Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      pdmmMaxThreshold G a c i ((pdmmMaxTrajectory G a c p.1 p.2 t).2 i)) :=
  (measurable_pdmmMaxThreshold_fn G a c i).comp ((measurable_pi_apply i).comp
    (measurable_snd.comp ((measurable_pi_apply t).comp (measurable_pdmmMaxTrajectory G a c))))

private lemma aemeasurable_pdmmMaxTrajObs (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (V_c : Finset V) (T : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) {S : Ω → V → ℝ} (hS : AEMeasurable S Q)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ Q) :
    AEMeasurable (fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMaxTrajectory G a c (S ω) (Z₀ ω) t.1).1)) Q :=
  aemeasurable_pdmmObs_traj G a c (pdmmMaxXUpdate G a c)
    (measurable_pdmmMaxXUpdate_fn G a c) V_c T Q hS hZ₀

/-- Borel measurability of `maxActiveInd G a c T · · i` in `(s, z₀)`. -/
theorem measurable_maxActiveInd (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (i : V) :
    Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      maxActiveInd G a c T p.1 p.2 i) :=
  measurable_forall_lt_ind T _ (fun p _ ↦ p.1 i)
    (fun p t ↦ pdmmMaxThreshold G a c i ((pdmmMaxTrajectory G a c p.1 p.2 t.1).2 i))
    (fun _ ↦ (measurable_pi_apply i).comp measurable_fst)
    (fun t ↦ measurable_pdmmMaxThreshold_step G a c i t.1)
    (fun p ↦ (maxActiveInd_eq_true_iff G a c T p.1 p.2 i).trans
      (mem_maxActiveSet_iff G a c T p.1 p.2 i))

/-- Borel measurability of `maxReducedObs G a c T V_c` in `(s, z₀)`. -/
theorem measurable_maxReducedObs (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (T : ℕ) (V_c : Finset V) :
    Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      maxReducedObs G a c T V_c p.1 p.2) := by
  have heq : (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      maxReducedObs G a c T V_c p.1 p.2) =
      fun p ↦ ((fun j ↦ (maxReducedObs G a c T V_c p.1 p.2).1 j),
        (fun j ↦ maxActiveInd G a c T p.1 p.2 j)) :=
    funext fun p ↦ Prod.ext rfl (maxReducedObs_snd G a c T V_c p.1 p.2)
  rw [heq]
  refine (measurable_pi_iff.mpr fun j ↦ ?_).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_maxActiveInd G a c T j)
  by_cases hj : j ∈ V_c
  · simp_rw [maxReducedObs_fst_of_mem_corrupt G a c T hj]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp_rw [maxReducedObs_fst_of_not_mem_corrupt G a c T hj]
    exact measurable_bool_ite
      (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦ maxActiveInd G a c T p.1 p.2 j)
      (measurable_maxActiveInd G a c T j)
      measurable_const ((measurable_pi_apply j).comp measurable_fst)

/-- The non-boundary-hit event `NoMaxBoundaryHit` is Borel measurable in `(s, z₀)`. -/
theorem measurableSet_noMaxBoundaryHit (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ)
    (c : ℝ) (T : ℕ) :
    MeasurableSet {p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) |
      NoMaxBoundaryHit G a c T p.1 p.2} := by
  let _ : Countable V := Finite.to_countable
  have heq : {p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) |
      NoMaxBoundaryHit G a c T p.1 p.2} = ⋂ i : V, ⋂ t : Fin (T + 1),
        {p | pdmmMaxThreshold G a c i ((pdmmMaxTrajectory G a c p.1 p.2 t.1).2 i) ≠ p.1 i} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter, NoMaxBoundaryHit]
  rw [heq]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun t ↦
    (measurableSet_eq_fun (measurable_pdmmMaxThreshold_step G a c i t.1)
      ((measurable_pi_apply i).comp measurable_fst)).compl

/-- Forward Borel reconstruction: `pdmmObs` of `pdmmMaxTrajectory` is a Borel-measurable
function of `(maxReducedObs, z₀)`. -/
theorem exists_measurable_pdmmObs_of_maxReducedObs
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V) :
    ∃ f : ((V → ℝ) × (V → Bool)) × (∀ i : V, G.neighborFinset i → ℝ) →
        (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ),
      Measurable f ∧ ∀ (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ),
        f (maxReducedObs G a c T V_c s z₀, z₀) =
          pdmmObs G V_c T s z₀ (fun t ↦ (pdmmMaxTrajectory G a c s z₀ t.1).1) := by
  let W := (V → ℝ) × (V → Bool)
  refine exists_measurable_pdmmObs_of_masked G a c (pdmmMaxXUpdate G a c) T V_c
    (maxReducedObs G a c T V_c) Prod.fst measurable_fst
    (fun w j z_in ↦ if w.2 j then pdmmMaxThreshold G a c j z_in
      else pdmmMaxXUpdate G a c j (w.1 j) z_in)
    (fun j ↦ measurable_bool_ite (fun q : W × (G.neighborFinset j → ℝ) ↦ q.1.2 j)
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
      (measurable_comp_snd (measurable_pdmmMaxThreshold_fn G a c j))
      (measurable_comp_prodMk (measurable_pdmmMaxXUpdate_fn G a c j)
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)) measurable_snd))
    (fun s z₀ j ↦ maxReducedObs_fst_of_mem_corrupt G a c T j.2 s z₀)
    (fun s z₀ t ht j ↦ ?_)
  rw [maxReducedObs_snd]
  have hx := pdmmTrajectory_fst G a c (pdmmMaxXUpdate G a c) s z₀ t j
  by_cases hact : maxActiveInd G a c T s z₀ j = true
  · simp only [hact, ↓reduceIte]
    have hlt := (mem_maxActiveSet_iff G a c T s z₀ j).mp
      ((maxActiveInd_eq_true_iff G a c T s z₀ j).mp hact) ⟨t, Nat.lt_succ_of_le ht⟩
    exact (max_eq_left (le_of_lt hlt)).symm.trans hx.symm
  · have hfalse : maxActiveInd G a c T s z₀ j = false := Bool.eq_false_iff.mpr hact
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j ∈ V_c
    · rw [maxReducedObs_fst_of_mem_corrupt G a c T hj]; exact hx.symm
    · rw [maxReducedObs_fst_of_not_mem_corrupt G a c T hj]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]; exact hx.symm

private noncomputable def recoverFromMismatch : (k : ℕ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ
  | 0, _, _ => 0
  | k + 1, x, u =>
    @ite ℝ (x ⟨k, Nat.lt_succ_self k⟩ = u ⟨k, Nat.lt_succ_self k⟩) (Classical.propDecidable _)
      (recoverFromMismatch k (fun τ ↦ x τ.castSucc) (fun τ ↦ u τ.castSucc))
      (x ⟨k, Nat.lt_succ_self k⟩)

private lemma measurable_recoverFromMismatch :
    ∀ k : ℕ, Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ recoverFromMismatch k p.1 p.2)
  | 0 => measurable_const
  | k + 1 => by
    have hx : Measurable (fun p : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦
        p.1 ⟨k, Nat.lt_succ_self k⟩) :=
      (measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))).comp measurable_fst
    have hu : Measurable (fun p : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦
        p.2 ⟨k, Nat.lt_succ_self k⟩) :=
      (measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))).comp measurable_snd
    exact Measurable.ite (p := fun p : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦
        p.1 ⟨k, Nat.lt_succ_self k⟩ = p.2 ⟨k, Nat.lt_succ_self k⟩)
      (measurableSet_eq_fun hx hu)
      (measurable_comp_prodMk (measurable_recoverFromMismatch k)
        (measurable_pi_iff.mpr fun τ : Fin k ↦
          (measurable_pi_apply τ.castSucc).comp measurable_fst)
        (measurable_pi_iff.mpr fun τ : Fin k ↦
          (measurable_pi_apply τ.castSucc).comp measurable_snd))
      hx

private lemma recoverFromMismatch_eq_of_max (s_j : ℝ) :
    ∀ (k : ℕ) (x u : Fin k → ℝ),
      (∀ t : Fin k, x t = max (u t) s_j) → (∃ t : Fin k, x t ≠ u t) →
      recoverFromMismatch k x u = s_j
  | 0, _, _, _, ⟨t, _⟩ => Fin.elim0 t
  | k + 1, x, u, hmax, ⟨t, ht⟩ => by
    rw [recoverFromMismatch]
    by_cases hlast : x ⟨k, Nat.lt_succ_self k⟩ = u ⟨k, Nat.lt_succ_self k⟩
    · simp only [hlast, ↓reduceIte]
      have ht_lt : t.1 < k := by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp t.2) with hlt | heq
        · exact hlt
        · exfalso; apply ht
          have hteq : t = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq; rw [hteq, hlast]
      exact recoverFromMismatch_eq_of_max s_j k (fun τ ↦ x τ.castSucc) (fun τ ↦ u τ.castSucc)
        (fun τ ↦ hmax τ.castSucc) ⟨⟨t.1, ht_lt⟩, ht⟩
    · simp only [hlast, ↓reduceIte]
      have hm := hmax ⟨k, Nat.lt_succ_self k⟩
      rcases le_total (u ⟨k, Nat.lt_succ_self k⟩) s_j with hle | hle
      · rw [hm, max_eq_right hle]
      · exfalso; apply hlast; rw [hm, max_eq_left hle]

/-- Backward Borel reconstruction: under `NoMaxBoundaryHit`, `(maxReducedObs, z₀)` is a
Borel-measurable function of `pdmmObs`. -/
theorem exists_measurable_maxReducedObs_of_pdmmObs
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V) :
    ∃ g : (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) →
        ((V → ℝ) × (V → Bool)) × (∀ i : V, G.neighborFinset i → ℝ),
      Measurable g ∧ ∀ (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ),
        NoMaxBoundaryHit G a c T s z₀ →
          g (pdmmObs G V_c T s z₀ (fun t ↦ (pdmmMaxTrajectory G a c s z₀ t.1).1)) =
            (maxReducedObs G a c T V_c s z₀, z₀) := by
  classical
  let Obs := (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ)
  let uRec : Obs → Fin (T + 1) → V → ℝ := fun obs t j ↦
    pdmmMaxThreshold G a c j (pdmmDualRec G a c T V_c obs t j)
  let yRec : Obs → V → Bool := fun obs j ↦
    @decide (∀ t : Fin (T + 1), obs.2.1 t j = uRec obs t j) (Classical.propDecidable _)
  let sRec : Obs → V → ℝ := fun obs j ↦
    if hj : j ∈ V_c then obs.1 ⟨j, hj⟩
    else if yRec obs j then 0
    else recoverFromMismatch (T + 1) (fun t ↦ obs.2.1 t j) (fun t ↦ uRec obs t j)
  have huRec : ∀ (t : Fin (T + 1)) (j : V), Measurable (fun obs : Obs ↦ uRec obs t j) := fun t j ↦
    (measurable_pdmmMaxThreshold_fn G a c j).comp
      ((measurable_pi_apply j).comp (measurable_pdmmDualRec G a c T V_c t))
  have hyRec : Measurable yRec := measurable_trajEqIndicator T uRec (fun obs t j ↦ obs.2.1 t j)
    huRec (fun t j ↦ (measurable_pi_apply j).comp
      ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)))
  have hsRec : Measurable sRec := by
    refine measurable_pi_iff.mpr fun j ↦ ?_; dsimp only [sRec]
    by_cases hj : j ∈ V_c
    · simp only [hj, ↓reduceDIte]; exact (measurable_pi_apply (⟨j, hj⟩ : V_c)).comp measurable_fst
    · simp only [hj, ↓reduceDIte]
      exact measurable_bool_ite (fun obs : Obs ↦ yRec obs j)
        ((measurable_pi_apply j).comp hyRec) measurable_const
        (measurable_comp_prodMk (measurable_recoverFromMismatch (T + 1))
          (measurable_pi_iff.mpr fun t : Fin (T + 1) ↦ (measurable_pi_apply j).comp
            ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)))
          (measurable_pi_iff.mpr fun t : Fin (T + 1) ↦ huRec t j))
  refine ⟨fun obs ↦ ((sRec obs, yRec obs), obs.2.2),
    (hsRec.prodMk hyRec).prodMk (measurable_snd.comp measurable_snd), fun s z₀ hnobnd ↦ ?_⟩
  let obs := pdmmObs G V_c T s z₀ (fun t ↦ (pdmmMaxTrajectory G a c s z₀ t.1).1)
  have hobs21 : obs.2.1 = fun t : Fin (T + 1) ↦ (pdmmMaxTrajectory G a c s z₀ t.1).1 := by
    dsimp only [obs]; rw [pdmmObs_def]
  have hu_eq : ∀ (t : Fin (T + 1)) (j : V),
      uRec obs t j = pdmmMaxThreshold G a c j ((pdmmMaxTrajectory G a c s z₀ t.1).2 j) := by
    intro t j; dsimp only [uRec, obs]; rw [pdmmDualRec_def, pdmmObs_def]
    exact congrArg (fun z ↦ pdmmMaxThreshold G a c j (z j))
      (dualFromPrimal_eq_pdmmTrajectory G a c (pdmmMaxXUpdate G a c) s z₀ t.1)
  have hy_eq : yRec obs = maxActiveInd G a c T s z₀ := by
    funext j; dsimp only [yRec]
    have hiff : (∀ t : Fin (T + 1), obs.2.1 t j = uRec obs t j) ↔
        j ∈ maxActiveSet G a c T s z₀ := by
      rw [mem_maxActiveSet_iff]; simp only [hu_eq, hobs21]
      refine ⟨fun hall t ↦ ?_, fun hall t ↦ ?_⟩
      · have hx : (pdmmMaxTrajectory G a c s z₀ t.1).1 j =
            pdmmMaxThreshold G a c j ((pdmmMaxTrajectory G a c s z₀ t.1).2 j) := hall t
        have hstep := pdmmTrajectory_fst G a c (pdmmMaxXUpdate G a c) s z₀ t.1 j
        exact lt_of_le_of_ne (max_eq_left_iff.mp (hstep.symm.trans hx)) (hnobnd j t).symm
      · exact (pdmmTrajectory_fst G a c (pdmmMaxXUpdate G a c) s z₀ t.1 j).trans
          (max_eq_left (le_of_lt (hall t)))
    by_cases hmem : j ∈ maxActiveSet G a c T s z₀
    · rw [@decide_eq_true _ (Classical.propDecidable _) (hiff.mpr hmem),
        (maxActiveInd_eq_true_iff G a c T s z₀ j).mpr hmem]
    · rw [@decide_eq_false _ (Classical.propDecidable _) (mt hiff.mp hmem),
        (maxActiveInd_eq_false_iff G a c T s z₀ j).mpr hmem]
  have hs_eq : sRec obs = (maxReducedObs G a c T V_c s z₀).1 := by
    funext j; dsimp only [sRec]
    by_cases hj : j ∈ V_c
    · simp only [hj, ↓reduceDIte, maxReducedObs_fst_of_mem_corrupt G a c T hj, obs]
      rw [pdmmObs_def]
    · simp only [hj, ↓reduceDIte]
      rw [maxReducedObs_fst_of_not_mem_corrupt G a c T hj, ← hy_eq]
      by_cases hy : yRec obs j = true
      · simp [hy]
      · have hf : yRec obs j = false := Bool.eq_false_iff.mpr hy
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hnot_all : ¬ ∀ t : Fin (T + 1), obs.2.1 t j = uRec obs t j := by
          intro hall; apply hy; dsimp only [yRec]
          exact @decide_eq_true _ (Classical.propDecidable _) hall
        push Not at hnot_all
        refine recoverFromMismatch_eq_of_max (s j) (T + 1)
          (fun t ↦ obs.2.1 t j) (fun t ↦ uRec obs t j) (fun t ↦ ?_) hnot_all
        rw [hu_eq, hobs21]; exact pdmmTrajectory_fst G a c (pdmmMaxXUpdate G a c) s z₀ t.1 j
  have hobs22 : obs.2.2 = z₀ := by dsimp only [obs]; rw [pdmmObs_def]
  exact Prod.ext (Prod.ext hs_eq (hy_eq.trans (maxReducedObs_snd G a c T V_c s z₀).symm)) hobs22

/-- **Theorem 1, eq. (13) (Trajectory-regime mutual-information decomposition)**: under
almost-sure non-boundary-hit `NoMaxBoundaryHit`, the PDMM maximum-consensus leakage decomposes as
$I(S_i; \mathcal{O}) = I(S_i; Y_i) + P(Y_i = 0) I(S_i; \mathcal{O} \mid Y_i = 0) +
P(Y_i = 1) I(S_i; \mathcal{O} \mid Y_i = 1)$. -/
theorem thm_max_prime_decomposition
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hae : ∀ᵐ ω ∂P, NoMaxBoundaryHit G a c T (S ω) (Z₀ ω)) (i : V) :
    let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMaxTrajectory G a c (S ω) (Z₀ ω) t.1).1)
    let Y := fun j ω ↦ maxActiveInd G a c T (S ω) (Z₀ ω) j
    mutualInfoRV (fun ω ↦ S ω i) O P =
      mutualInfoRV (fun ω ↦ S ω i) (Y i) P +
        P {ω | Y i ω = false} * mutualInfoRV (fun ω ↦ S ω i) O (P[|{ω | Y i ω = false}]) +
        P {ω | Y i ω = true} * mutualInfoRV (fun ω ↦ S ω i) O (P[|{ω | Y i ω = true}]) := by
  intro O Y
  obtain ⟨g, hg_meas, hg_eq⟩ := exists_measurable_maxReducedObs_of_pdmmObs G a c T V_c
  have hg_i : Measurable (fun obs ↦ (g obs).1.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp (measurable_fst.comp hg_meas))
  have hO_meas : AEMeasurable O P := aemeasurable_pdmmMaxTrajObs G a c V_c T P hS hZ₀
  have hY_meas : AEMeasurable (Y i) P :=
    (measurable_maxActiveInd G a c T i).comp_aemeasurable (hS.prodMk hZ₀)
  refine mi_decomp_of_ae_indicator (fun ω ↦ S ω i) O (Y i) P
    (inferInstance : StandardBorelSpace ℝ) (standardBorelSpace_pdmmObs G V_c T)
    ⟨(fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0)⟩
    ((measurable_pi_apply i).comp_aemeasurable hS) hO_meas hY_meas hg_i ?_
  filter_upwards [hae] with ω hω
  dsimp only [Function.comp_apply, O, Y]
  rw [hg_eq (S ω) (Z₀ ω) hω, maxReducedObs_snd]

/-- **Theorem 1, eq. (14a) (Inactive regime)**: on the event $Y_i = 0$, the adversary learns $S_i$
up to full self-information $I(S_i; \mathcal{O} \mid Y_i = 0) = I(S_i; S_i \mid Y_i = 0)$. -/
theorem thm_max_prime_inactive
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hae : ∀ᵐ ω ∂P, NoMaxBoundaryHit G a c T (S ω) (Z₀ ω)) (i : V)
    (hP0 : P {ω | maxActiveInd G a c T (S ω) (Z₀ ω) i = false} ≠ 0) :
    let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMaxTrajectory G a c (S ω) (Z₀ ω) t.1).1)
    let E₀ : Set Ω := {ω | maxActiveInd G a c T (S ω) (Z₀ ω) i = false}
    mutualInfoRV (fun ω ↦ S ω i) O (P[|E₀]) =
      mutualInfoRV (fun ω ↦ S ω i) (fun ω ↦ S ω i) (P[|E₀]) := by
  intro O E₀
  have : IsProbabilityMeasure (P[|E₀]) := cond_isProbabilityMeasure hP0
  obtain ⟨g, hg_meas, hg_eq⟩ := exists_measurable_maxReducedObs_of_pdmmObs G a c T V_c
  have hE₀ : NullMeasurableSet E₀ P :=
    ((measurable_maxActiveInd G a c T i).comp_aemeasurable (hS.prodMk hZ₀)).nullMeasurable
      (measurableSet_singleton false)
  have hae_E₀ : ∀ᵐ ω ∂(P[|E₀]), ω ∈ E₀ := by
    rw [ae_iff, ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    have hsub : {ω | ω ∉ E₀} = E₀ᶜ := rfl
    rw [hsub, Measure.restrict_apply₀' hE₀, compl_inter_self, measure_empty, mul_zero]
  have hg_i : Measurable (fun obs ↦ (g obs).1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp hg_meas))
  refine mutualInfoRV_eq_self_of_comp_local (fun ω ↦ S ω i) O (P[|E₀])
    (standardBorelSpace_pdmmObs G V_c T) ⟨(fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0)⟩
    (aemeasurable_pdmmMaxTrajObs G a c V_c T (P[|E₀])
      (hS.mono_ac cond_absolutelyContinuous) (hZ₀.mono_ac cond_absolutelyContinuous)) hg_i ?_
  filter_upwards [cond_absolutelyContinuous hae, hae_E₀] with ω hnobnd hmem
  dsimp only [Function.comp_apply, O]; rw [hg_eq (S ω) (Z₀ ω) hnobnd]
  by_cases hi : i ∈ V_c
  · exact maxReducedObs_fst_of_mem_corrupt G a c T hi (S ω) (Z₀ ω)
  · rw [maxReducedObs_fst_of_not_mem_corrupt G a c T hi]
    have hm : maxActiveInd G a c T (S ω) (Z₀ ω) i = false := hmem
    simp [hm]

private lemma thm_max_prime_active_pair
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hae : ∀ᵐ ω ∂P, NoMaxBoundaryHit G a c T (S ω) (Z₀ ω)) (i : V)
    (hP1 : P {ω | maxActiveInd G a c T (S ω) (Z₀ ω) i = true} ≠ 0) :
    let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMaxTrajectory G a c (S ω) (Z₀ ω) t.1).1)
    let W := fun ω ↦ maxReducedObs G a c T V_c (S ω) (Z₀ ω)
    let E₁ : Set Ω := {ω | maxActiveInd G a c T (S ω) (Z₀ ω) i = true}
    mutualInfoRV (fun ω ↦ S ω i) O (P[|E₁]) =
        mutualInfoRV (fun ω ↦ S ω i) W (P[|E₁]) +
          kernelCondMutualInfoRV (fun ω ↦ S ω i) Z₀ W (P[|E₁]) ∧
      kernelCondMutualInfoRV (fun ω ↦ S ω i) O Z₀ (P[|E₁]) =
        kernelCondMutualInfoRV (fun ω ↦ S ω i) W Z₀ (P[|E₁]) := by
  intro O W E₁
  have : IsProbabilityMeasure (P[|E₁]) := cond_isProbabilityMeasure hP1
  obtain ⟨f, hf_meas, hf_eq⟩ := exists_measurable_pdmmObs_of_maxReducedObs G a c T V_c
  obtain ⟨g, hg_meas, hg_eq⟩ := exists_measurable_maxReducedObs_of_pdmmObs G a c T V_c
  exact mi_eq_prod_of_ae_equiv (fun ω ↦ S ω i) O Z₀ W (P[|E₁])
    (inferInstance : StandardBorelSpace ℝ)
    (standardBorelSpace_pdmmObs G V_c T) ⟨(fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0)⟩
    inferInstance (standardBorelSpace_neighborFn G) ⟨fun _ _ ↦ 0⟩
    ((measurable_pi_apply i).comp_aemeasurable (hS.mono_ac cond_absolutelyContinuous))
    (aemeasurable_pdmmMaxTrajObs G a c V_c T (P[|E₁])
      (hS.mono_ac cond_absolutelyContinuous) (hZ₀.mono_ac cond_absolutelyContinuous))
    (hZ₀.mono_ac cond_absolutelyContinuous)
    ((measurable_maxReducedObs G a c T V_c).comp_aemeasurable
      ((hS.prodMk hZ₀).mono_ac cond_absolutelyContinuous))
    hf_meas (ae_of_all (P[|E₁]) fun ω ↦ hf_eq (S ω) (Z₀ ω)) hg_meas
    (by filter_upwards [cond_absolutelyContinuous hae] with ω hω; exact hg_eq (S ω) (Z₀ ω) hω)

/-- **Theorem 1, eq. (14b) (Exact active-regime identity with collider term)**: on $Y_i = 1$,
$I(S_i; \mathcal{O} \mid Y_i = 1) = I(S_i; W \mid Y_i = 1) + I(S_i; Z^{(0)} \mid W, Y_i = 1)$. -/
theorem thm_max_prime_active_exact
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hae : ∀ᵐ ω ∂P, NoMaxBoundaryHit G a c T (S ω) (Z₀ ω)) (i : V)
    (hP1 : P {ω | maxActiveInd G a c T (S ω) (Z₀ ω) i = true} ≠ 0) :
    let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMaxTrajectory G a c (S ω) (Z₀ ω) t.1).1)
    let W := fun ω ↦ maxReducedObs G a c T V_c (S ω) (Z₀ ω)
    let E₁ : Set Ω := {ω | maxActiveInd G a c T (S ω) (Z₀ ω) i = true}
    mutualInfoRV (fun ω ↦ S ω i) O (P[|E₁]) =
      mutualInfoRV (fun ω ↦ S ω i) W (P[|E₁]) +
        kernelCondMutualInfoRV (fun ω ↦ S ω i) Z₀ W (P[|E₁]) :=
  (thm_max_prime_active_pair G a c T V_c P hS hZ₀ hae i hP1).1

/-- **Theorem 1, eq. (14b) under deterministic initialization**: when `Z₀` is `P`-almost surely
constant, the collider term vanishes and eq. (14b) holds with exact equality. -/
theorem thm_max_prime_active_of_const_init
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hZ₀_const : ∃ z₀_c, ∀ᵐ ω ∂P, Z₀ ω = z₀_c)
    (hae : ∀ᵐ ω ∂P, NoMaxBoundaryHit G a c T (S ω) (Z₀ ω)) (i : V)
    (hP1 : P {ω | maxActiveInd G a c T (S ω) (Z₀ ω) i = true} ≠ 0) :
    let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMaxTrajectory G a c (S ω) (Z₀ ω) t.1).1)
    let W := fun ω ↦ maxReducedObs G a c T V_c (S ω) (Z₀ ω)
    let E₁ : Set Ω := {ω | maxActiveInd G a c T (S ω) (Z₀ ω) i = true}
    mutualInfoRV (fun ω ↦ S ω i) O (P[|E₁]) = mutualInfoRV (fun ω ↦ S ω i) W (P[|E₁]) := by
  intro O W E₁
  rw [thm_max_prime_active_exact G a c T V_c P hS hZ₀ hae i hP1]
  obtain ⟨z₀_c, hz₀⟩ := hZ₀_const
  rw [kernelCondMutualInfoRV_eq_zero_of_const_middle (fun ω ↦ S ω i) W (P[|E₁])
    ⟨z₀_c, cond_absolutelyContinuous.ae_eq hz₀⟩, add_zero]

/-- **Theorem 1, eq. (14b) conditioned on `Z₀`**: conditioning on `Z₀` eliminates the collider
dependence on `E₁ = {Y_i = 1}` for any random initialization `Z₀`. -/
theorem thm_max_prime_active_cond_init
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hae : ∀ᵐ ω ∂P, NoMaxBoundaryHit G a c T (S ω) (Z₀ ω)) (i : V)
    (hP1 : P {ω | maxActiveInd G a c T (S ω) (Z₀ ω) i = true} ≠ 0) :
    let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t ↦ (pdmmMaxTrajectory G a c (S ω) (Z₀ ω) t.1).1)
    let W := fun ω ↦ maxReducedObs G a c T V_c (S ω) (Z₀ ω)
    let E₁ : Set Ω := {ω | maxActiveInd G a c T (S ω) (Z₀ ω) i = true}
    kernelCondMutualInfoRV (fun ω ↦ S ω i) O Z₀ (P[|E₁]) =
      kernelCondMutualInfoRV (fun ω ↦ S ω i) W Z₀ (P[|E₁]) :=
  (thm_max_prime_active_pair G a c T V_c P hS hZ₀ hae i hP1).2

end MaxLeakageDecomposition

section MaxIdealAchievability

variable {V : Type*} [Fintype V] [Nonempty V]

/-- If a maximizer node `j` (`s j = nodeMax s`) attains `nodeMax s` at some round `t : Fin (T + 1)`,
then `j` cannot stay strictly in `maxActiveSet`. -/
theorem not_mem_maxActiveSet_of_output_eq_nodeMax
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (j : V) (t : Fin (T + 1))
    (hsj : s j = nodeMax s) (hout : (pdmmMaxTrajectory G a c s z₀ t.1).1 j = nodeMax s) :
    j ∉ maxActiveSet G a c T s z₀ := by
  intro hmem
  have hlt := (mem_maxActiveSet_iff G a c T s z₀ j).mp hmem t
  have hx : (pdmmMaxTrajectory G a c s z₀ t.1).1 j =
      pdmmMaxXUpdate G a c j (s j) ((pdmmMaxTrajectory G a c s z₀ t.1).2 j) :=
    pdmmTrajectory_fst G a c (pdmmMaxXUpdate G a c) s z₀ t.1 j
  have hle := (pdmmMaxXUpdate_eq_self_iff G a c j (s j)
    ((pdmmMaxTrajectory G a c s z₀ t.1).2 j)).mp (hx.symm.trans (hout.trans hsj.symm))
  linarith

/-- Whenever all non-maximizer nodes remain in `maxActiveSet` and all maximizer nodes attain
`nodeMax s` at round `T`, membership in `maxActiveSet` characterizes `s j ≠ nodeMax s`. -/
theorem mem_maxActiveSet_iff_ne_nodeMax
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ)
    (hnonmax : ∀ j : V, s j ≠ nodeMax s → j ∈ maxActiveSet G a c T s z₀)
    (hmax : ∀ j : V, s j = nodeMax s → (pdmmMaxTrajectory G a c s z₀ T).1 j = nodeMax s)
    (j : V) :
    j ∈ maxActiveSet G a c T s z₀ ↔ s j ≠ nodeMax s :=
  ⟨fun hmem hsj ↦
    not_mem_maxActiveSet_of_output_eq_nodeMax G a c T s z₀ j (Fin.last T) hsj (hmax j hsj) hmem,
   hnonmax j⟩

omit [Fintype V] [Nonempty V] in
private def recoverMaxFromMasked : List V → (V → ℝ) × (V → Bool) → ℝ
  | [], _ => 0
  | j :: rest, w => if !w.2 j then w.1 j else recoverMaxFromMasked rest w

omit [Fintype V] [Nonempty V] in
private lemma measurable_recoverMaxFromMasked :
    ∀ l : List V, Measurable (recoverMaxFromMasked l)
  | [] => measurable_const
  | j :: rest => measurable_bool_ite (fun w : (V → ℝ) × (V → Bool) ↦ !w.2 j)
      ((Measurable.of_discrete (f := fun b : Bool ↦ !b)).comp
        ((measurable_pi_apply j).comp measurable_snd))
      ((measurable_pi_apply j).comp measurable_fst) (measurable_recoverMaxFromMasked rest)

omit [Fintype V] [Nonempty V] in
private lemma recoverMaxFromMasked_eq (m : ℝ) :
    ∀ (l : List V) (w : (V → ℝ) × (V → Bool)),
      (∃ j ∈ l, w.2 j = false) → (∀ j ∈ l, w.2 j = false → w.1 j = m) →
      recoverMaxFromMasked l w = m
  | [], _, ⟨_, hmem, _⟩, _ => absurd hmem List.not_mem_nil
  | j :: rest, w, ⟨k, hk, hkf⟩, hall => by
    dsimp only [recoverMaxFromMasked]
    cases hbj : w.2 j
    · simp only [Bool.not_false, ↓reduceIte]; exact hall j (List.mem_cons_self ..) hbj
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hk_rest : k ∈ rest := by
        rcases List.mem_cons.mp hk with rfl | hrest
        · rw [hbj] at hkf; cases hkf
        · exact hrest
      exact recoverMaxFromMasked_eq m rest w ⟨k, hk_rest, hkf⟩
        (fun u hu huf ↦ hall u (List.mem_cons_of_mem j hu) huf)

private lemma exists_idealMax_reduced_equiv (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V) :
    ∃ (φ : ℝ × (V_c → ℝ) × (V → Bool) → (V → ℝ) × (V → Bool))
      (ψ : (V → ℝ) × (V → Bool) → ℝ × (V_c → ℝ) × (V → Bool)),
      Measurable φ ∧ Measurable ψ ∧
      ∀ (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ),
        (∀ j : V, j ∈ maxActiveSet G a c T s z₀ ↔ s j ≠ nodeMax s) →
        φ (nodeMax s, (fun j : V_c ↦ s j.1),
          (fun j : V ↦ @decide (s j = nodeMax s) (Classical.propDecidable _))) =
            maxReducedObs G a c T V_c s z₀ ∧
        ψ (maxReducedObs G a c T V_c s z₀) =
          (nodeMax s, (fun j : V_c ↦ s j.1),
            (fun j : V ↦ @decide (s j = nodeMax s) (Classical.propDecidable _))) := by
  classical
  let Ideal := ℝ × (V_c → ℝ) × (V → Bool)
  let Reduced := (V → ℝ) × (V → Bool)
  let φ : Ideal → Reduced := fun idl ↦
    ((fun j : V ↦ if hj : j ∈ V_c then idl.2.1 ⟨j, hj⟩
        else if idl.2.2 j then idl.1 else 0),
     fun j : V ↦ !(idl.2.2 j))
  let ψ : Reduced → Ideal := fun w ↦
    (recoverMaxFromMasked (Finset.univ : Finset V).toList w,
     fun j : V_c ↦ w.1 j.1, fun j : V ↦ !(w.2 j))
  have hφ : Measurable φ := by
    refine (measurable_pi_iff.mpr fun j ↦ ?_).prodMk
      (measurable_pi_iff.mpr fun j ↦ (Measurable.of_discrete (f := fun b : Bool ↦ !b)).comp
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
    by_cases hj : j ∈ V_c
    · simp only [hj, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, hj⟩ : V_c)).comp (measurable_fst.comp measurable_snd)
    · simp only [hj, ↓reduceDIte]
      exact measurable_bool_ite (fun idl : Ideal ↦ idl.2.2 j)
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
        measurable_fst measurable_const
  have hψ : Measurable ψ :=
    (measurable_recoverMaxFromMasked (Finset.univ : Finset V).toList).prodMk
      ((measurable_pi_iff.mpr fun j : V_c ↦ (measurable_pi_apply j.1).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun j ↦ (Measurable.of_discrete (f := fun b : Bool ↦ !b)).comp
          ((measurable_pi_apply j).comp measurable_snd)))
  refine ⟨φ, ψ, hφ, hψ, fun s z₀ hact ↦ ?_⟩
  have hind : ∀ j : V, maxActiveInd G a c T s z₀ j =
      !(@decide (s j = nodeMax s) (Classical.propDecidable _)) := fun j ↦ by
    by_cases hsj : s j = nodeMax s
    · simp [(maxActiveInd_eq_false_iff G a c T s z₀ j).mpr (fun hm ↦ (hact j).mp hm hsj), hsj]
    · simp [(maxActiveInd_eq_true_iff G a c T s z₀ j).mpr ((hact j).mpr hsj), hsj]
  have hφ_eq : φ (nodeMax s, (fun j : V_c ↦ s j.1),
      (fun j : V ↦ @decide (s j = nodeMax s) (Classical.propDecidable _))) =
      maxReducedObs G a c T V_c s z₀ := by
    dsimp only [φ]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ (hind j).symm.trans
      (congrFun (maxReducedObs_snd G a c T V_c s z₀).symm j))
    by_cases hj : j ∈ V_c
    · simp [hj, maxReducedObs_fst_of_mem_corrupt G a c T hj]
    · simp only [hj, ↓reduceDIte]
      rw [maxReducedObs_fst_of_not_mem_corrupt G a c T hj]
      by_cases hsj : s j = nodeMax s <;> simp [hind j, hsj]
  refine ⟨hφ_eq, ?_⟩
  dsimp only [ψ]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
  have hj₀_f : (maxReducedObs G a c T V_c s z₀).2 j₀ = false := by
    rw [maxReducedObs_snd, hind j₀, nodeMax_def, hj₀]; simp
  have hrec : recoverMaxFromMasked (Finset.univ : Finset V).toList
      (maxReducedObs G a c T V_c s z₀) = nodeMax s := by
    refine recoverMaxFromMasked_eq (nodeMax s) (Finset.univ : Finset V).toList
      (maxReducedObs G a c T V_c s z₀)
      ⟨j₀, Finset.mem_toList.mpr (Finset.mem_univ j₀), hj₀_f⟩ (fun j _ hjf ↦ ?_)
    rw [maxReducedObs_snd, hind j, Bool.not_eq_false', decide_eq_true_eq] at hjf
    by_cases hj : j ∈ V_c
    · rw [maxReducedObs_fst_of_mem_corrupt G a c T hj, hjf]
    · rw [maxReducedObs_fst_of_not_mem_corrupt G a c T hj]; simp [hind j, hjf]
  refine Prod.ext hrec (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
  · exact maxReducedObs_fst_of_mem_corrupt G a c T j.2 s z₀
  · rw [maxReducedObs_snd]; simp [hind j]

private lemma idealMax_reduced_mi_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hindep : IndepFun Z₀ S P)
    (hae_active : ∀ᵐ ω ∂P,
      ∀ j : V, j ∈ maxActiveSet G a c T (S ω) (Z₀ ω) ↔ S ω j ≠ nodeMax (S ω)) (i : V) :
    let W := fun ω ↦ maxReducedObs G a c T V_c (S ω) (Z₀ ω)
    mutualInfoRV (fun ω ↦ S ω i) W P =
        mutualInfoRV (fun ω ↦ S ω i)
          (fun ω ↦ (nodeMax (S ω), (fun j : V_c ↦ S ω j.1),
            (fun j : V ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _)))) P ∧
      kernelCondMutualInfoRV (fun ω ↦ S ω i) Z₀ W P = 0 := by
  intro W
  let IdealFn : (V → ℝ) → ℝ × (V_c → ℝ) × (V → Bool) := fun s ↦
    (nodeMax s, (fun j : V_c ↦ s j.1),
      (fun j : V ↦ @decide (s j = nodeMax s) (Classical.propDecidable _)))
  have hIdeal_meas : Measurable IdealFn := measurable_nodeMax_local.prodMk
    ((measurable_pi_iff.mpr fun j : V_c ↦ measurable_pi_apply j.1).prodMk
      (measurable_pi_iff.mpr fun j ↦ @measurable_decide_set (V → ℝ) _
        (fun s ↦ s j = nodeMax s) (fun _ ↦ Classical.propDecidable _)
        (measurableSet_eq_fun (measurable_pi_apply j) measurable_nodeMax_local)))
  obtain ⟨φ, ψ, hφ_meas, hψ_meas, hφψ_eq⟩ := exists_idealMax_reduced_equiv G a c T V_c
  exact mi_eq_ideal_of_ae_retract (fun ω ↦ S ω i) Z₀ S W P
    (inferInstance : StandardBorelSpace ℝ) (standardBorelSpace_neighborFn G) ⟨fun _ _ ↦ 0⟩
    ((measurable_pi_apply i).comp_aemeasurable hS) hZ₀ hS hindep
    (measurable_pi_apply i) .rfl hIdeal_meas hφ_meas
    (hae_active.mono fun ω hact ↦ (hφψ_eq (S ω) (Z₀ ω) hact).1.symm)
    hψ_meas (hae_active.mono fun ω hact ↦ (hφψ_eq (S ω) (Z₀ ω) hact).2)

/-- **Lemma 1 (Achievability of the ideal-world privacy bound for maximum consensus)**:
when initial dual variables `Z₀` are independent of private inputs `S`, boundary hits occur with
probability zero, and almost surely `j ∈ maxActiveSet ↔ S ω j ≠ nodeMax (S ω)`, the PDMM
maximum-consensus protocol attains the exact ideal-world privacy leakage for every node `i : V`. -/
theorem lemma_1_ideal_privacy_achievability
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hindep : IndepFun Z₀ S P)
    (hae_hit : ∀ᵐ ω ∂P, NoMaxBoundaryHit G a c T (S ω) (Z₀ ω))
    (hae_active : ∀ᵐ ω ∂P,
      ∀ j : V, j ∈ maxActiveSet G a c T (S ω) (Z₀ ω) ↔ S ω j ≠ nodeMax (S ω))
    (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
          (fun t ↦ (pdmmMaxTrajectory G a c (S ω) (Z₀ ω) t.1).1)) P =
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ (nodeMax (S ω), (fun j : V_c ↦ S ω j.1),
          (fun j : V ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _)))) P := by
  let O := fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
    (fun t ↦ (pdmmMaxTrajectory G a c (S ω) (Z₀ ω) t.1).1)
  let W := fun ω ↦ maxReducedObs G a c T V_c (S ω) (Z₀ ω)
  obtain ⟨f, hf_meas, hf_eq⟩ := exists_measurable_pdmmObs_of_maxReducedObs G a c T V_c
  obtain ⟨g, hg_meas, hg_eq⟩ := exists_measurable_maxReducedObs_of_pdmmObs G a c T V_c
  obtain ⟨hO_eq, _⟩ := mi_eq_prod_of_ae_equiv (fun ω ↦ S ω i) O Z₀ W P
    (inferInstance : StandardBorelSpace ℝ)
    (standardBorelSpace_pdmmObs G V_c T) ⟨(fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0)⟩
    inferInstance (standardBorelSpace_neighborFn G) ⟨fun _ _ ↦ 0⟩
    ((measurable_pi_apply i).comp_aemeasurable hS)
    (aemeasurable_pdmmMaxTrajObs G a c V_c T P hS hZ₀) hZ₀
    ((measurable_maxReducedObs G a c T V_c).comp_aemeasurable (hS.prodMk hZ₀))
    hf_meas (ae_of_all P fun ω ↦ hf_eq (S ω) (Z₀ ω)) hg_meas
    (hae_hit.mono fun ω hω ↦ hg_eq (S ω) (Z₀ ω) hω)
  obtain ⟨hW_Ideal, hcmi_zero⟩ := idealMax_reduced_mi_eq G a c T V_c P hS hZ₀ hindep hae_active i
  rw [hO_eq, hcmi_zero, add_zero, hW_Ideal]

/-- Protocol-level corollary of Lemma 1 for `adversaryObs (pdmmMaxProtocol G a c T)` on any
graph with no isolated vertices (`∀ i, 0 < G.degree i`). -/
theorem lemma_1_pdmmMaxProtocol
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ)
    (hdeg : ∀ i : V, 0 < G.degree i) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hindep : IndepFun Z₀ S P)
    (hae_hit : ∀ᵐ ω ∂P, NoMaxBoundaryHit G a c T (S ω) (Z₀ ω))
    (hae_active : ∀ᵐ ω ∂P,
      ∀ j : V, j ∈ maxActiveSet G a c T (S ω) (Z₀ ω) ↔ S ω j ≠ nodeMax (S ω))
    (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs (pdmmMaxProtocol G a c T) V_c (S ω) (Z₀ ω)) P =
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ (nodeMax (S ω), (fun j : V_c ↦ S ω j.1),
          (fun j : V ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _)))) P := by
  rw [mutualInfoRV_adversaryObs_pdmmMaxProtocol G a c hdeg V_c T P hS hZ₀ i]
  exact lemma_1_ideal_privacy_achievability G a c T V_c P hS hZ₀ hindep hae_hit hae_active i

/-- **Appendix D derivation of Lemma 1**: for any node `i` with $P(Y_i = 1) = 1$, applying the
regime decomposition `thm_max_prime_decomposition` and active-branch identity yields the exact
ideal-world leakage benchmark. -/
theorem lemma_1_of_non_maximizer_active
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → V → ℝ} (hS : AEMeasurable S P)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ P)
    (hindep : IndepFun Z₀ S P)
    (hae_hit : ∀ᵐ ω ∂P, NoMaxBoundaryHit G a c T (S ω) (Z₀ ω))
    (hae_active : ∀ᵐ ω ∂P,
      ∀ j : V, j ∈ maxActiveSet G a c T (S ω) (Z₀ ω) ↔ S ω j ≠ nodeMax (S ω))
    (i : V) (hYi : P {ω | maxActiveInd G a c T (S ω) (Z₀ ω) i = true} = 1) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
          (fun t ↦ (pdmmMaxTrajectory G a c (S ω) (Z₀ ω) t.1).1)) P =
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ (nodeMax (S ω), (fun j : V_c ↦ S ω j.1),
          (fun j : V ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _)))) P := by
  let Y := fun j ω ↦ maxActiveInd G a c T (S ω) (Z₀ ω) j
  let E₁ : Set Ω := {ω | Y i ω = true}
  have hE₁ : NullMeasurableSet E₁ P :=
    ((measurable_maxActiveInd G a c T i).comp_aemeasurable (hS.prodMk hZ₀)).nullMeasurable
      (measurableSet_singleton true)
  have hcompl : P (E₁ᶜ) = 0 := by
    rw [measure_compl₀ hE₁ (measure_ne_top P E₁), measure_univ, hYi, tsub_self]
  have hE₀_zero : P {ω | Y i ω = false} = 0 := by
    have heq : {ω | Y i ω = false} = E₁ᶜ := by ext ω; simp [E₁]
    rw [heq, hcompl]
  have hcond_eq : P[|E₁] = P := by
    rw [ProbabilityTheory.cond, hYi, inv_one, one_smul,
      Measure.restrict_congr_set (ae_eq_univ.mpr hcompl), Measure.restrict_univ]
  have hP1 : P E₁ ≠ 0 := by rw [hYi]; exact one_ne_zero
  obtain ⟨hW_Ideal, hcmi_zero⟩ := idealMax_reduced_mi_eq G a c T V_c P hS hZ₀ hindep hae_active i
  have hSi : AEMeasurable (fun ω ↦ S ω i) P := (measurable_pi_apply i).comp_aemeasurable hS
  have hY_const : Y i =ᵐ[P] fun _ ↦ true := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hcompl
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, E₁] at hω ⊢
    exact hω
  have hYi_zero : mutualInfoRV (fun ω ↦ S ω i) (Y i) P = 0 := by
    rw [kernelMutualInfoRV_congr_ae .rfl hY_const,
      mutualInfoRV_eq_zero_iff_indepFun hSi aemeasurable_const]
    exact indepFun_const_right (fun ω ↦ S ω i) true
  have hdecomp := thm_max_prime_decomposition G a c T V_c P hS hZ₀ hae_hit i
  have hact_eq := thm_max_prime_active_exact G a c T V_c P hS hZ₀ hae_hit i hP1
  dsimp only [Y, E₁] at hYi_zero hE₀_zero hcond_eq hdecomp hact_eq
  rw [hdecomp, hYi_zero, zero_add, hE₀_zero, zero_mul, zero_add, hYi, one_mul,
    hact_eq, hcond_eq, hcmi_zero, add_zero, hW_Ideal]

/-- **Two-sided information-theoretic optimality of PDMM maximum consensus**: under the Lemma 1
achievability regime, `pdmmMaxProtocol` achieves the exact ideal-world privacy lower bound of
Proposition 1 (`max_consensus_unavoidable_leakage`), matching or improving upon any exact
maximum-consensus protocol `P_exact` on standard Borel spaces. -/
theorem pdmmMax_two_sided_optimality
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (T : ℕ)
    (hdeg : ∀ i : V, 0 < G.degree i) (V_c : Finset V) (hVc : V_c.Nonempty)
    {Msg : Type*} [MeasurableSpace Msg] [StandardBorelSpace Msg]
    {Rand : V → Type*} [∀ u, MeasurableSpace (Rand u)] [∀ u, StandardBorelSpace (Rand u)]
    {T_ex : ℕ} (P_exact : DistributedProtocol V G Msg Rand T_ex)
    (hcomp : ∀ (s : V → ℝ) (r : ∀ u, Rand u) (j : V), finalOutput P_exact s r j = nodeMax s)
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {S : Ω → V → ℝ} (hS : Measurable S)
    {Z₀ : Ω → ∀ u : V, G.neighborFinset u → ℝ} (hZ₀ : Measurable Z₀)
    {R_exact : Ω → ∀ u, Rand u} (hR_exact : Measurable R_exact)
    (hindep : IndepFun Z₀ S P_prob)
    (hae_uniq : ∀ᵐ ω ∂P_prob, UniqueMaximizer (S ω))
    (hae_hit : ∀ᵐ ω ∂P_prob, NoMaxBoundaryHit G a c T (S ω) (Z₀ ω))
    (hae_active : ∀ᵐ ω ∂P_prob,
      ∀ j : V, j ∈ maxActiveSet G a c T (S ω) (Z₀ ω) ↔ S ω j ≠ nodeMax (S ω))
    (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs (pdmmMaxProtocol G a c T) V_c (S ω) (Z₀ ω)) P_prob =
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ (nodeMax (S ω), (fun j : V_c ↦ S ω j.1),
          (fun j : V ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _)))) P_prob ∧
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ (nodeMax (S ω), (fun j : V_c ↦ S ω j.1),
          (fun j : V ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _)))) P_prob ≤
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs P_exact V_c (S ω) (R_exact ω)) P_prob :=
  ⟨lemma_1_pdmmMaxProtocol G a c T hdeg V_c P_prob hS.aemeasurable hZ₀.aemeasurable
      hindep hae_hit hae_active i,
   max_consensus_unavoidable_leakage P_exact hcomp V_c hVc P_prob hS hR_exact hae_uniq i⟩

/-- Concrete instantiation of `pdmmMax_two_sided_optimality` comparing `pdmmMaxProtocol` against
the exact finite-time flooding maximum-consensus protocol `floodingMaxProtocol G` on any connected
graph `G` with `Nontrivial V`. -/
theorem pdmmMax_le_floodingMax_leakage [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V) (hVc : V_c.Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {S : Ω → V → ℝ} (hS : Measurable S)
    {Z₀ : Ω → ∀ u : V, G.neighborFinset u → ℝ} (hZ₀ : Measurable Z₀)
    (hindep : IndepFun Z₀ S P_prob)
    (hae_uniq : ∀ᵐ ω ∂P_prob, UniqueMaximizer (S ω))
    (hae_hit : ∀ᵐ ω ∂P_prob, NoMaxBoundaryHit G a c T (S ω) (Z₀ ω))
    (hae_active : ∀ᵐ ω ∂P_prob,
      ∀ j : V, j ∈ maxActiveSet G a c T (S ω) (Z₀ ω) ↔ S ω j ≠ nodeMax (S ω))
    (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs (pdmmMaxProtocol G a c T) V_c (S ω) (Z₀ ω)) P_prob ≤
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs (floodingMaxProtocol G) V_c (S ω) (fun _ ↦ ())) P_prob := by
  have hdeg : ∀ u : V, 0 < G.degree u := fun u ↦ by
    obtain ⟨w, hw⟩ := exists_ne u
    obtain ⟨z, hz⟩ := (hconn u w).nonempty_neighborSet_left hw.symm
    exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset u z).mpr hz⟩
  have h := pdmmMax_two_sided_optimality G a c T hdeg V_c hVc (floodingMaxProtocol G)
    (finalOutput_floodingMaxProtocol G hconn) P_prob hS hZ₀
    (R_exact := fun _ _ ↦ ()) measurable_const
    hindep hae_uniq hae_hit hae_active i
  exact h.1.trans_le h.2

end MaxIdealAchievability


end Papers.arxiv_2601_13001
