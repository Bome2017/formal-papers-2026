module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769, https://arxiv.org/abs/2606.06769v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06769.InductiveDomination

import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Complete-Class Characterizations of E-Processes and E-Variables

This module removes the auxiliary assumptions `𝒳_{Φ, S} = X` and `S` Borel via restriction to
the effective domain `𝒳_{Φ, S}` and the relatively open core `ropenCore Phi S` (`lemma:ropen`),
proving the main sequential complete-class theorem (`isSeqEProcess_iff_exists_seqAffineEProcess`,
`thm:eprocess_maj`) and the single-step complete-class characterization
(`isSingleEVar_iff_exists_singleAffineEVar`, `prop:evar`), together with a non-trivial bounded-mean
non-vacuity witness on `[-1, 1]`.

## Main declarations

- `Papers.arxiv_2606_06769.isSeqEProcess_iff_exists_seqAffineEProcess`: every nonnegative Borel
  process `E` is an e-process for `ℋ_{Φ, S}^∞` if and only if it is pointwise majorized everywhere
  on `X^t` (`t ≥ 0`) by a predictable affine product process in `ℰ_{Λ_{Φ, S}}^∞`
  (`thm:eprocess_maj`).
- `Papers.arxiv_2606_06769.isSingleEVar_iff_exists_singleAffineEVar`: every Borel function
  `E : X → [0, ∞]` is an e-variable for `ℋ_{Φ, S}` if and only if it is pointwise majorized
  everywhere on `X` by an affine e-variable in `ℰ_{Λ_{Φ, S}}` (`prop:evar`).
- `Papers.arxiv_2606_06769.boundedMean_completeClass_witness`: concrete non-vacuity and
  non-affinity witness on `Set.Icc (-1 : ℝ) 1` with mean constraint `S = {0}`.

## Source correspondence

Read against `main.tex` (`arXiv:2606.06769v2`):
- Section 3 (`prop:evar`): `isSingleEVar_iff_exists_singleAffineEVar`.
- Section 4 (`thm:eprocess_maj`): `isSeqEProcess_iff_exists_seqAffineEProcess`.
- Section 2 (`Setting`) & Section 3 (`Proof sketch`): `boundedMean_completeClass_witness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2606_06769

/-! ### Restriction to Effective Domain `𝒳_{Φ, S}` and `ropenCore Phi S` -/

section SubspaceReduction

private def seqDomMeasEquiv {X : Type*} [MeasurableSpace X] (D : Set X) (t : ℕ) :
    (Fin t → D) ≃ᵐ seqDom D t where
  toFun y := ⟨fun i ↦ (y i).1, mem_seqDom_iff.mpr fun i ↦ (y i).2⟩
  invFun z := fun i ↦ ⟨z.1 i, mem_seqDom_iff.mp z.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (Measurable.of_eval fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)).subtype_mk
  measurable_invFun := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_subtype_coe).subtype_mk

private lemma measurableEmbedding_seqMap {X : Type*} [MeasurableSpace X] {D : Set X}
    (hD : MeasurableSet D) (t : ℕ) :
    MeasurableEmbedding (fun y : Fin t → D ↦ fun i ↦ (y i).1) := by
  have hcoe : MeasurableEmbedding (Subtype.val : seqDom D t → Fin t → X) :=
    MeasurableEmbedding.subtype_coe (measurableSet_seqDom hD t)
  have heq : (fun y : Fin t → D ↦ fun i ↦ (y i).1) = Subtype.val ∘ seqDomMeasEquiv D t := rfl
  rw [heq]
  exact hcoe.comp (seqDomMeasEquiv D t).measurableEmbedding

private lemma measurable_dite_seqDom {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {D : Set X} (hD : MeasurableSet D) (t : ℕ)
    {g : (Fin t → D) → Z} (hg : Measurable g) (z₀ : Z) :
    let _ := Classical.propDecidable
    Measurable fun y : Fin t → X ↦
      if hy : y ∈ seqDom D t then g (fun i ↦ ⟨y i, mem_seqDom_iff.mp hy i⟩) else z₀ := by
  classical
  let mapD : (Fin t → D) → (Fin t → X) := fun y i ↦ (y i).1
  have hEmb := measurableEmbedding_seqMap hD t
  let f : (Fin t → X) → Z :=
    fun y ↦ if hy : y ∈ seqDom D t then g (fun i ↦ ⟨y i, mem_seqDom_iff.mp hy i⟩) else z₀
  change Measurable f
  intro s hs
  have hpre : f ⁻¹' s = (mapD '' (g ⁻¹' s)) ∪ ((seqDom D t)ᶜ ∩ {y : Fin t → X | z₀ ∈ s}) := by
    ext y
    by_cases hy : y ∈ seqDom D t
    · simp only [f, Set.mem_preimage, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
        Set.mem_inter_iff, Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
      constructor
      · intro h; exact ⟨fun i ↦ ⟨y i, mem_seqDom_iff.mp hy i⟩, h, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact hz
    · simp only [f, Set.mem_preimage, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
        Set.mem_inter_iff, Set.mem_compl_iff, not_false_eq_true, true_and]
      refine ⟨fun h ↦ Or.inr h, ?_⟩
      rintro (⟨z, -, rfl⟩ | h)
      · exact absurd (mem_seqDom_iff.mpr fun i ↦ (z i).2) hy
      · exact h
  rw [hpre]
  exact (hEmb.measurableSet_image.mpr (hg hs)).union
    ((measurableSet_seqDom hD t).compl.inter (MeasurableSet.const _))

private lemma singleHyp_subtype_effDomain_of_singleHyp {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty) :
    let X_eff := effDomain Phi S
    let Phi_eff : X_eff → Fin m → ℝ := fun x ↦ Phi x.1
    let S' := ropenCore Phi S
    ∀ {P₀ : Measure X}, P₀ ∈ singleHyp Phi S' →
      ∃ P ∈ singleHyp Phi_eff S', P.map Subtype.val = P₀ ∧ ∀ x : X_eff, P {x} = P₀ {x.1} := by
  intro X_eff Phi_eff S' P₀ hP₀
  have hS'_conv : Convex ℝ S' := convex_ropenCore Phi hS_conv
  have heff_meas : MeasurableSet X_eff := measurableSet_effDomain hPhi hS_conv
  have hEmb : MeasurableEmbedding (Subtype.val : X_eff → X) :=
    MeasurableEmbedding.subtype_coe heff_meas
  have hP₀_compl : P₀ X_effᶜ = 0 := by
    rw [show X_eff = effDomain Phi S' from (effDomain_ropenCore hPhi hS_conv hne).symm]
    exact measure_effDomain_compl_eq_zero hPhi hS'_conv hP₀
  have hrange_ae : ∀ᵐ x ∂P₀, x ∈ Set.range (Subtype.val : X_eff → X) := by
    rw [Subtype.range_coe_subtype]; exact ae_iff.mpr hP₀_compl
  obtain ⟨hP₀_prob, hP₀_int, hP₀_S'⟩ := mem_singleHyp_iff.mp hP₀
  let P : Measure X_eff := P₀.comap Subtype.val
  have hP_prob : IsProbabilityMeasure P := hEmb.isProbabilityMeasure_comap hrange_ae
  have hmap : P.map Subtype.val = P₀ := by
    rw [map_comap_subtype_coe heff_meas]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hP₀_compl)
  have hP_int : Integrable Phi_eff P := by
    change Integrable (Phi ∘ Subtype.val) P
    rw [← hEmb.integrable_map_iff, hmap]; exact hP₀_int
  have hP_mean : ∫ x : X_eff, Phi_eff x ∂P = ∫ x, Phi x ∂P₀ := by
    rw [← hEmb.integral_map Phi, hmap]
  have hP_hyp : P ∈ singleHyp Phi_eff S' :=
    mem_singleHyp_iff.mpr ⟨hP_prob, hP_int, hP_mean.symm ▸ hP₀_S'⟩
  refine ⟨P, hP_hyp, hmap, fun x ↦ ?_⟩
  rw [← hmap, Measure.map_apply hEmb.measurable (measurableSet_singleton x.1)]
  congr 1; ext y; simp [Subtype.ext_iff]

private lemma effDomain_subtype_effDomain_eq_univ {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty) :
    let X_eff := effDomain Phi S
    let Phi_eff : X_eff → Fin m → ℝ := fun x ↦ Phi x.1
    let S' := ropenCore Phi S
    (singleHyp Phi_eff S').Nonempty ∧ effDomain Phi_eff S' = Set.univ := by
  intro X_eff Phi_eff S'
  obtain ⟨P₀, hP₀⟩ := singleHyp_ropenCore_nonempty hPhi hS_conv hne
  obtain ⟨P, hP, -⟩ := singleHyp_subtype_effDomain_of_singleHyp hPhi hS_conv hne hP₀
  refine ⟨⟨P, hP⟩, Set.eq_univ_of_forall fun x ↦ ?_⟩
  have hx' : x.1 ∈ effDomain Phi S' := (effDomain_ropenCore hPhi hS_conv hne).symm ▸ x.2
  obtain ⟨Q₀, hQ₀, hQ₀_pos⟩ := mem_effDomain_iff.mp hx'
  obtain ⟨Q, hQ, -, hQ_sing⟩ := singleHyp_subtype_effDomain_of_singleHyp hPhi hS_conv hne hQ₀
  exact mem_effDomain_iff.mpr ⟨Q, hQ, hQ_sing x ▸ hQ₀_pos⟩

private lemma supportFun_subtype_effDomain {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    let X_eff := effDomain Phi S
    let Phi_eff : X_eff → Fin m → ℝ := fun x ↦ Phi x.1
    let S' := ropenCore Phi S
    supportFun Phi_eff S' = supportFun Phi S := by
  intro X_eff Phi_eff S'
  have heff := (effDomain_subtype_effDomain_eq_univ hPhi hS_conv hne).2
  have himg : Phi_eff '' effDomain Phi_eff S' = Phi '' effDomain Phi S := by
    rw [heff, Set.image_univ]; ext y; simp [Phi_eff, X_eff]
  rw [← supportFun_ropenCore hPhi hS_conv hne]
  funext lam
  rw [supportFun_apply, supportFun_apply, himg, effDomain_ropenCore hPhi hS_conv hne]

private lemma affineParamSet_subtype_effDomain {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    let X_eff := effDomain Phi S
    let Phi_eff : X_eff → Fin m → ℝ := fun x ↦ Phi x.1
    let S' := ropenCore Phi S
    affineParamSet Phi_eff S' = affineParamSet Phi S := by
  intro X_eff Phi_eff S'
  have heff := (effDomain_subtype_effDomain_eq_univ hPhi hS_conv hne).2
  have hsup := supportFun_subtype_effDomain hPhi hS_conv hne
  ext lam
  simp_rw [mem_affineParamSet_iff]
  dsimp only [Phi_eff, S'] at heff hsup ⊢
  rw [heff, hsup]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩ (Set.mem_univ _), fun h x _ ↦ h x.1 x.2⟩

private lemma singleAffineEVar_subtype_effDomain {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty)
    (lam : Fin m → ℝ) (x : effDomain Phi S) :
    singleAffineEVar (fun y : effDomain Phi S ↦ Phi y.1) (ropenCore Phi S) lam x =
      singleAffineEVar Phi S lam x.1 := by
  classical
  have heff := (effDomain_subtype_effDomain_eq_univ hPhi hS_conv hne).2
  have hsup := congrFun (supportFun_subtype_effDomain hPhi hS_conv hne) lam
  have hx1 : x ∈ effDomain (fun y : effDomain Phi S ↦ Phi y.1) (ropenCore Phi S) := by
    rw [heff]; exact Set.mem_univ x
  rw [singleAffineEVar_def, singleAffineEVar_def]
  simp only [hx1, x.2, ↓reduceIte, hsup]
  split_ifs <;> rfl

private lemma map_condHyp_subtype_effDomain_subset {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) :
    let X_eff := effDomain Phi S
    let Phi_eff : X_eff → Fin m → ℝ := fun x ↦ Phi x.1
    let S' := ropenCore Phi S
    let ιSeq : (ℕ → X_eff) → (ℕ → X) := fun η n ↦ (η n).1
    ∀ Q ∈ condHyp Phi_eff S', Q.map ιSeq ∈ condHyp Phi S := by
  intro X_eff Phi_eff S' ιSeq Q hQ
  classical
  refine condHyp_ropenCore_subset Phi S ?_
  have heff_meas : MeasurableSet X_eff := measurableSet_effDomain hPhi hS_conv
  have hS'_meas : MeasurableSet S' := measurableSet_ropenCore Phi S
  have hι_meas : Measurable ιSeq :=
    Measurable.of_eval fun n ↦ measurable_subtype_coe.comp (measurable_pi_apply n)
  obtain ⟨hQ_prob, hQ_step⟩ := mem_condHyp_iff.mp hQ
  have hmap_prob : IsProbabilityMeasure (Q.map ιSeq) :=
    (Measure.isProbabilityMeasure_map_iff hι_meas.aemeasurable).mpr hQ_prob
  refine mem_condHyp_iff.mpr ⟨hmap_prob, fun t ↦ ?_⟩
  obtain ⟨hQt_int, hQt_ae⟩ := hQ_step t
  have hPhi_comp : (fun ω : ℕ → X ↦ Phi (ω t)) ∘ ιSeq = fun η ↦ Phi_eff (η t) := rfl
  have hmap_int : Integrable (fun ω ↦ Phi (ω t)) (Q.map ιSeq) :=
    (integrable_map_measure (hPhi.comp (measurable_pi_apply t)).aestronglyMeasurable
      hι_meas.aemeasurable).mpr (hPhi_comp ▸ hQt_int)
  refine ⟨hmap_int, ?_⟩
  let g_eff : (ℕ → X_eff) → Fin m → ℝ := Q[fun η' ↦ Phi_eff (η' t) | seqFiltration X_eff t]
  have hg_strong : StronglyMeasurable[MeasurableSpace.pi.comap (seqPrefix t)] g_eff := by
    rw [← seqFiltration_apply]; exact stronglyMeasurable_condExp
  obtain ⟨h, hh_sm, hh_eq⟩ := hg_strong.exists_eq_measurable_comp
  let h_X : (Fin t → X) → Fin m → ℝ :=
    fun y ↦ if hy : y ∈ seqDom X_eff t then h (fun i ↦ ⟨y i, mem_seqDom_iff.mp hy i⟩) else 0
  have hh_X_meas : Measurable h_X :=
    measurable_dite_seqDom heff_meas t hh_sm.measurable 0
  let g_X : (ℕ → X) → Fin m → ℝ := h_X ∘ seqPrefix t
  have hg_X_strong : StronglyMeasurable[seqFiltration X t] g_X := by
    rw [seqFiltration_apply]
    exact hh_X_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hg_X_meas : Measurable g_X := hh_X_meas.comp (measurable_seqPrefix t)
  have hg_comp (η : ℕ → X_eff) : g_X (ιSeq η) = g_eff η := by
    have hdom : seqPrefix t (ιSeq η) ∈ seqDom X_eff t :=
      mem_seqDom_iff.mpr fun i ↦ by rw [seqPrefix_apply]; exact (η i.1).2
    have harg : (fun i : Fin t ↦ (⟨seqPrefix t (ιSeq η) i, mem_seqDom_iff.mp hdom i⟩ : X_eff)) =
        seqPrefix t η := funext fun i ↦ Subtype.ext (by simp [seqPrefix_apply, ιSeq])
    simp only [g_X, Function.comp_apply, h_X, hdom, ↓reduceDIte, harg]
    exact (congrFun hh_eq η).symm
  have hg_X_int : Integrable g_X (Q.map ιSeq) := by
    refine (integrable_map_measure hg_X_meas.aestronglyMeasurable hι_meas.aemeasurable).mpr ?_
    have hcomp : g_X ∘ ιSeq = g_eff := funext hg_comp
    rw [hcomp]
    exact integrable_condExp
  have hcond_eq : g_X =ᵐ[Q.map ιSeq] (Q.map ιSeq)[fun ω' ↦ Phi (ω' t) | seqFiltration X t] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq ((seqFiltration X).le t) hmap_int
      (fun _ _ _ ↦ hg_X_int.integrableOn) (fun A hA _ ↦ ?_) hg_X_strong.aestronglyMeasurable
    have hA_meas : MeasurableSet A := (seqFiltration X).le t A hA
    rw [seqFiltration_apply] at hA
    obtain ⟨C, hC_meas, rfl⟩ := hA
    have hpre_A : ιSeq ⁻¹' (seqPrefix t ⁻¹' C) =
        seqPrefix t ⁻¹' ((fun y : Fin t → X_eff ↦ fun i ↦ (y i).1) ⁻¹' C) := by
      ext η; simp [seqPrefix_def, ιSeq]
    have hpre_filt : MeasurableSet[seqFiltration X_eff t] (ιSeq ⁻¹' (seqPrefix t ⁻¹' C)) := by
      rw [hpre_A, seqFiltration_apply]
      refine ⟨_, hC_meas.preimage (Measurable.of_eval fun i ↦
        measurable_subtype_coe.comp (measurable_pi_apply i)), rfl⟩
    have hmap1 :=
      setIntegral_map (μ := Q) hA_meas hg_X_meas.aestronglyMeasurable hι_meas.aemeasurable
    have hmap2 := setIntegral_map (μ := Q) (f := fun ω : ℕ → X ↦ Phi (ω t)) hA_meas
      (hPhi.comp (measurable_pi_apply t)).aestronglyMeasurable hι_meas.aemeasurable
    rw [hmap1, hmap2]
    simp_rw [hg_comp]
    exact setIntegral_condExp ((seqFiltration X_eff).le t) hQt_int hpre_filt
  have hae_g_X : ∀ᵐ ω ∂(Q.map ιSeq), g_X ω ∈ S' := by
    refine ae_iff.mpr ?_
    change (Q.map ιSeq) (g_X ⁻¹' S')ᶜ = 0
    rw [Measure.map_apply hι_meas (hS'_meas.preimage hg_X_meas).compl]
    have hcomp_set : ιSeq ⁻¹' (g_X ⁻¹' S')ᶜ = (g_eff ⁻¹' S')ᶜ := by
      ext η
      simp [hg_comp]
    rw [hcomp_set]
    exact ae_iff.mp hQt_ae
  exact hae_g_X.mp (hcond_eq.mono fun ω hω hgS ↦ hω ▸ hgS)

private lemma lift_boundedStoppingTime_effDomain {X : Type*} [MeasurableSpace X]
    (D : Set X) (hD : MeasurableSet D) (x₀ : D)
    {τ_eff : (ℕ → D) → WithTop ℕ} (hτ_bd : IsBoundedStoppingTime τ_eff) :
    ∃ τ : (ℕ → X) → WithTop ℕ,
      IsBoundedStoppingTime τ ∧ ∀ η : ℕ → D, τ (fun n ↦ (η n).1) = τ_eff η := by
  classical
  obtain ⟨hτ_stop, T, hτ_le⟩ := isBoundedStoppingTime_iff.mp hτ_bd
  have hA_ex : ∀ s : ℕ, ∃ A : Set (Fin s → D), MeasurableSet A ∧
      seqPrefix s ⁻¹' A = {η : ℕ → D | τ_eff η ≤ (s : WithTop ℕ)} := fun s ↦ by
    have hs := hτ_stop.measurableSet_le s
    rw [seqFiltration_apply] at hs
    exact hs
  choose A hA_meas hA_eq using hA_ex
  let S_set (s : ℕ) : Set (Fin s → X) :=
    ((fun y : Fin s → D ↦ fun i ↦ (y i).1) '' A s) ∪ (seqDom D s)ᶜ
  have hS_meas (s : ℕ) : MeasurableSet (S_set s) :=
    ((measurableEmbedding_seqMap hD s).measurableSet_image.mpr (hA_meas s)).union
      (measurableSet_seqDom hD s).compl
  have hex (ω : ℕ → X) : ∃ s : ℕ, seqPrefix s ω ∈ S_set s := by
    refine ⟨T, ?_⟩
    by_cases hy : seqPrefix T ω ∈ seqDom D T
    · left
      let y : Fin T → D :=
        fun i ↦ ⟨ω i.1, by simpa [seqPrefix_apply] using mem_seqDom_iff.mp hy i⟩
      let η : ℕ → D := seqPrepend T y (fun _ ↦ x₀)
      have hy_A : y ∈ A T := by
        have hmem : η ∈ seqPrefix T ⁻¹' A T := by
          rw [hA_eq T]; exact hτ_le η
        simpa [η] using hmem
      exact ⟨y, hy_A, by ext i; simp [y, seqPrefix_apply]⟩
    · exact Or.inr hy
  let τ : (ℕ → X) → WithTop ℕ := fun ω ↦ ((Nat.find (hex ω) : ℕ) : WithTop ℕ)
  have hτ_le' (ω : ℕ → X) : τ ω ≤ (T : WithTop ℕ) := by
    by_cases hy : seqPrefix T ω ∈ seqDom D T
    · exact Nat.cast_le.mpr (Nat.find_le (Or.inl (by
        let y : Fin T → D :=
          fun i ↦ ⟨ω i.1, by simpa [seqPrefix_apply] using mem_seqDom_iff.mp hy i⟩
        let η : ℕ → D := seqPrepend T y (fun _ ↦ x₀)
        have hmem : η ∈ seqPrefix T ⁻¹' A T := by rw [hA_eq T]; exact hτ_le η
        exact ⟨y, by simpa [η] using hmem, by ext i; simp [y, seqPrefix_apply]⟩)))
    · exact Nat.cast_le.mpr (Nat.find_le (Or.inr hy))
  have hτ_stop' : IsStoppingTime (seqFiltration X) τ := fun t ↦ by
    have hpre : {ω : ℕ → X | τ ω ≤ (t : WithTop ℕ)} =
        ⋃ s : Fin (t + 1), seqPrefix s.1 ⁻¹' S_set s.1 := by
      ext ω
      simp only [Set.mem_ofPred_eq, τ, Nat.cast_le, Nat.find_le_iff, Set.mem_iUnion,
        Set.mem_preimage]
      exact ⟨fun ⟨s, hs, hS⟩ ↦ ⟨⟨s, Nat.lt_succ_of_le hs⟩, hS⟩,
        fun ⟨s, hS⟩ ↦ ⟨s.1, Nat.lt_succ_iff.mp s.isLt, hS⟩⟩
    change MeasurableSet[seqFiltration X t] {ω : ℕ → X | τ ω ≤ (t : WithTop ℕ)}
    rw [hpre]
    refine MeasurableSet.iUnion fun s ↦
      (seqFiltration X).mono (Nat.lt_succ_iff.mp s.isLt) _ ?_
    rw [seqFiltration_apply]
    exact ⟨S_set s.1, hS_meas s.1, rfl⟩
  refine ⟨τ, isBoundedStoppingTime_iff.mpr ⟨hτ_stop', T, hτ_le'⟩, fun η ↦ ?_⟩
  have hiff (s : ℕ) : seqPrefix s (fun n ↦ (η n).1) ∈ S_set s ↔ τ_eff η ≤ (s : WithTop ℕ) := by
    have hdom : seqPrefix s (fun n ↦ (η n).1) ∈ seqDom D s :=
      mem_seqDom_iff.mpr fun i ↦ by rw [seqPrefix_apply]; exact (η i.1).2
    have hmem_iff : seqPrefix s (fun n ↦ (η n).1) ∈
        ((fun y : Fin s → D ↦ fun i ↦ (y i).1) '' A s) ↔ seqPrefix s η ∈ A s := by
      constructor
      · rintro ⟨y, hyA, hy_eq⟩
        have hy_eq' : y = seqPrefix s η :=
          (measurableEmbedding_seqMap hD s).injective
            (by ext i; simpa [seqPrefix_apply] using congrFun hy_eq i)
        rwa [← hy_eq']
      · intro h; exact ⟨seqPrefix s η, h, by ext i; simp [seqPrefix_apply]⟩
    have hmem_U : seqPrefix s η ∈ A s ↔ τ_eff η ≤ (s : WithTop ℕ) := by
      have := Set.ext_iff.mp (hA_eq s) η
      simpa [Set.mem_preimage] using this
    simp only [S_set, Set.mem_union, Set.mem_compl_iff, hdom, not_true_eq_false, or_false]
    exact hmem_iff.trans hmem_U
  cases hη : τ_eff η with
  | top => exact absurd (hη ▸ hτ_le η) (by simp)
  | coe k =>
    have hfind : Nat.find (hex (fun n ↦ (η n).1)) = k := by
      refine le_antisymm (Nat.find_le ((hiff k).mpr (by simp [hη]))) ?_
      by_contra! hlt
      have hk := (hiff _).mp (Nat.find_spec (hex (fun n ↦ (η n).1)))
      have hk' : k ≤ Nat.find (hex (fun n ↦ (η n).1)) := by
        rw [hη] at hk
        simpa using hk
      omega
    simp [τ, hfind]

private lemma isSeqEProcess_restrict_effDomain {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty)
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} (hE : IsSeqEProcess (condHyp Phi S) E) :
    let X_eff := effDomain Phi S
    let Phi_eff : X_eff → Fin m → ℝ := fun x ↦ Phi x.1
    let S' := ropenCore Phi S
    let E_eff : (t : ℕ) → (Fin t → X_eff) → ℝ≥0∞ := fun t y ↦ E t (fun i ↦ (y i).1)
    IsSeqEProcess (condHyp Phi_eff S') E_eff := by
  intro X_eff Phi_eff S' E_eff
  have heff_meas : MeasurableSet X_eff := measurableSet_effDomain hPhi hS_conv
  obtain ⟨x₀, hx₀⟩ := nonempty_effDomain_of_singleHyp_nonempty hPhi hne
  refine isSeqEProcess_iff.mpr ⟨isNonnegProcess_iff.mpr fun t ↦ ?_,
    fun y₀ ↦ (isSeqEProcess_iff.mp hE).2.1 _, ?_⟩
  · exact ((isNonnegProcess_iff.mp (isSeqEProcess_iff.mp hE).1) t).comp
      (Measurable.of_eval fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i))
  · intro Q hQ τ_eff hτ_eff
    obtain ⟨τ, hτ_bd, hτ_eq⟩ :=
      lift_boundedStoppingTime_effDomain X_eff heff_meas ⟨x₀, hx₀⟩ hτ_eff
    let ιSeq : (ℕ → X_eff) → (ℕ → X) := fun η n ↦ (η n).1
    have hι_meas : Measurable ιSeq :=
      Measurable.of_eval fun n ↦ measurable_subtype_coe.comp (measurable_pi_apply n)
    have hmap_mem : Q.map ιSeq ∈ condHyp Phi S :=
      map_condHyp_subtype_effDomain_subset hPhi hS_conv Q hQ
    have heval (η : ℕ → X_eff) : evalProcessAt E_eff τ_eff η = evalProcessAt E τ (ιSeq η) := by
      have hτ_eq' := hτ_eq η
      cases hη : τ_eff η with
      | top => rw [evalProcessAt_top hη, evalProcessAt_top (hτ_eq'.trans hη)]
      | coe s =>
        rw [evalProcessAt_coe hη, evalProcessAt_coe (hτ_eq'.trans hη)]
        dsimp only [E_eff]; congr 1; ext i; simp [seqPrefix_apply]
    have heval_meas :=
      measurable_evalProcessAt (isSeqEProcess_iff.mp hE).1 (isBoundedStoppingTime_iff.mp hτ_bd).1
    calc ∫⁻ η, evalProcessAt E_eff τ_eff η ∂Q
        = ∫⁻ η, evalProcessAt E τ (ιSeq η) ∂Q := lintegral_congr heval
      _ = ∫⁻ ω, evalProcessAt E τ ω ∂(Q.map ιSeq) := (lintegral_map heval_meas hι_meas).symm
      _ ≤ 1 := (isSeqEProcess_iff.mp hE).2.2 (Q.map ιSeq) hmap_mem τ hτ_bd

end SubspaceReduction

/-! ### Main Complete-Class Theorems (`thm:eprocess_maj` and `prop:evar`) -/

section MainTheorems

private lemma exists_seqAffineParam_dominates_of_nonempty {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty)
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} (hE : IsSeqEProcess (condHyp Phi S) E) :
    ∃ lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ),
      IsSeqAffineParam Phi S lam ∧
        ∀ (t : ℕ) (x : Fin t → X), E t x ≤ seqAffineProcess Phi S lam t x := by
  let X_eff := effDomain Phi S
  let Phi_eff : X_eff → Fin m → ℝ := fun x ↦ Phi x.1
  let S' := ropenCore Phi S
  let E_eff : (t : ℕ) → (Fin t → X_eff) → ℝ≥0∞ := fun t y ↦ E t (fun i ↦ (y i).1)
  have heff_meas : MeasurableSet X_eff := measurableSet_effDomain hPhi hS_conv
  have : StandardBorelSpace X_eff := heff_meas.standardBorel
  have hPhi_eff : Measurable Phi_eff := hPhi.comp measurable_subtype_coe
  have hS'_meas : MeasurableSet S' := measurableSet_ropenCore Phi S
  have hS'_conv : Convex ℝ S' := convex_ropenCore Phi hS_conv
  obtain ⟨hne_eff, heff_univ⟩ := effDomain_subtype_effDomain_eq_univ hPhi hS_conv hne
  have hE_eff : IsSeqEProcess (condHyp Phi_eff S') E_eff :=
    isSeqEProcess_restrict_effDomain hPhi hS_conv hne hE
  obtain ⟨lam_eff, hlam_eff_param, hlam_eff_dom⟩ :=
    exists_seqAffineParam_dominates_of_effDomain_eq_univ hPhi_eff hS'_meas hS'_conv
      hne_eff heff_univ hE_eff
  classical
  let lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ) := fun t x ↦
    if hx : x ∈ seqDom X_eff t then lam_eff t (fun i ↦ ⟨x i, mem_seqDom_iff.mp hx i⟩) else 0
  have hlam_param : IsSeqAffineParam Phi S lam := by
    refine isSeqAffineParam_iff.mpr fun t ↦ ⟨?_, fun x hx ↦ ?_⟩
    · exact measurable_dite_seqDom heff_meas t ((isSeqAffineParam_iff.mp hlam_eff_param t).1) 0
    · dsimp only [lam]
      split_ifs with hx'
      · rw [← affineParamSet_subtype_effDomain hPhi hS_conv hne]
        exact (isSeqAffineParam_iff.mp hlam_eff_param t).2 _ (mem_seqDom_iff.mpr fun i ↦ by
          change (⟨x i, _⟩ : X_eff) ∈ effDomain Phi_eff S'
          rw [heff_univ]
          exact Set.mem_univ _)
      · exact absurd hx hx'
  have hproc_eq : ∀ (t : ℕ) (x : Fin t → X) (hx : x ∈ seqDom X_eff t),
      seqAffineProcess Phi S lam t x =
        seqAffineProcess Phi_eff S' lam_eff t (fun i ↦ ⟨x i, mem_seqDom_iff.mp hx i⟩) := by
    intro t
    induction t with
    | zero => intro _ _; simp
    | succ t ih =>
      intro x hx
      have hprev_dom : (fun i : Fin t ↦ x i.castSucc) ∈ seqDom (effDomain Phi S) t :=
        mem_seqDom_iff.mpr fun i ↦ mem_seqDom_iff.mp hx i.castSucc
      have ih_prev := ih (fun i ↦ x i.castSucc) hprev_dom
      have hprev_Xeff : (fun i : Fin t ↦ x i.castSucc) ∈ seqDom X_eff t := hprev_dom
      have hlam_eq : lam t (fun i ↦ x i.castSucc) =
          lam_eff t (fun i ↦ ⟨x i.castSucc, mem_seqDom_iff.mp hprev_dom i⟩) := by
        simp only [lam, hprev_Xeff, ↓reduceDIte]
      have hprev_eff_dom : (fun i : Fin t ↦
          (⟨x i.castSucc, mem_seqDom_iff.mp hx i.castSucc⟩ : X_eff)) ∈
          seqDom (effDomain Phi_eff S') t :=
        mem_seqDom_iff.mpr fun i ↦ by rw [heff_univ]; exact Set.mem_univ _
      rw [seqAffineProcess_succ, seqAffineProcess_succ]
      simp only [hprev_dom, ↓reduceIte, ih_prev, hlam_eq, hprev_eff_dom]
      congr 1
      exact (singleAffineEVar_subtype_effDomain hPhi hS_conv hne _ ⟨x (Fin.last t),
        mem_seqDom_iff.mp hx (Fin.last t)⟩).symm
  refine ⟨lam, hlam_param, fun t x ↦ ?_⟩
  by_cases hx : x ∈ seqDom X_eff t
  · rw [hproc_eq t x hx]
    exact hlam_eff_dom t (fun i ↦ ⟨x i, mem_seqDom_iff.mp hx i⟩)
  · rw [seqAffineProcess_of_notMem_seqDom hx]
    exact le_top

/-- **Sequential complete-class theorem** (`thm:eprocess_maj`): a nonnegative Borel process `E`
is an e-process for `ℋ_{Φ, S}^∞` if and only if it is pointwise majorized everywhere on
`X^t` (`t ≥ 0`) by a predictable affine product process in `ℰ_{Λ_{Φ, S}}^∞`. -/
theorem isSeqEProcess_iff_exists_seqAffineEProcess {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} (hE_meas : IsNonnegProcess E) :
    IsSeqEProcess (condHyp Phi S) E ↔
      ∃ hatE ∈ seqAffineEProcessClass Phi S, ∀ (t : ℕ) (x : Fin t → X), E t x ≤ hatE t x := by
  constructor
  · intro hE
    by_cases hne : (singleHyp Phi S).Nonempty
    · obtain ⟨lam, hlam, hdom⟩ := exists_seqAffineParam_dominates_of_nonempty hPhi hS_conv hne hE
      exact ⟨seqAffineProcess Phi S lam,
        mem_seqAffineEProcessClass_iff.mpr ⟨lam, hlam, rfl⟩, hdom⟩
    · have hemp : effDomain Phi S = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
        let ⟨P, hP, _⟩ := mem_effDomain_iff.mp hx; hne ⟨P, hP⟩
      let lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ) := fun _ _ ↦ 0
      refine ⟨seqAffineProcess Phi S lam, mem_seqAffineEProcessClass_iff.mpr ⟨lam,
        isSeqAffineParam_iff.mpr fun t ↦ ⟨measurable_const, fun _ _ ↦
          zero_mem_affineParamSet Phi S⟩, rfl⟩, fun t x ↦ ?_⟩
      cases t with
      | zero => rw [seqAffineProcess_zero]; exact (isSeqEProcess_iff.mp hE).2.1 x
      | succ k =>
        have hnot : x ∉ seqDom (effDomain Phi S) (k + 1) := fun h ↦ by
          have hx0 := mem_seqDom_iff.mp h ⟨0, Nat.succ_pos k⟩
          rw [hemp] at hx0
          exact hx0
        rw [seqAffineProcess_of_notMem_seqDom hnot]; exact le_top
  · rintro ⟨hatE, hhat, hdom⟩
    obtain ⟨lam, hlam, rfl⟩ := mem_seqAffineEProcessClass_iff.mp hhat
    have hhat_eproc := isSeqEProcess_seqAffineProcess hPhi hS_conv hlam
    refine isSeqEProcess_iff.mpr ⟨hE_meas, fun x₀ ↦
      (hdom 0 x₀).trans ((isSeqEProcess_iff.mp hhat_eproc).2.1 x₀), fun P hP τ hτ ↦ ?_⟩
    have hle : ∀ ω : ℕ → X, evalProcessAt E τ ω ≤
        evalProcessAt (seqAffineProcess Phi S lam) τ ω := fun ω ↦ by
      cases hτω : τ ω with
      | top => rw [evalProcessAt_top hτω, evalProcessAt_top hτω]
      | coe t => rw [evalProcessAt_coe hτω, evalProcessAt_coe hτω]; exact hdom t (seqPrefix t ω)
    exact (lintegral_mono hle).trans ((isSeqEProcess_iff.mp hhat_eproc).2.2 P hP τ hτ)

/-- **Single-step complete-class theorem** (`prop:evar`): a Borel function `E : X → [0, ∞]` is an
e-variable for `ℋ_{Φ, S}` if and only if it is pointwise majorized everywhere on `X` by an affine
e-variable in `ℰ_{Λ_{Φ, S}}`. -/
theorem isSingleEVar_iff_exists_singleAffineEVar {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    {E : X → ℝ≥0∞} (hE_meas : Measurable E) :
    IsSingleEVar (singleHyp Phi S) E ↔
      ∃ hatE ∈ singleAffineEVarClass Phi S, ∀ x : X, E x ≤ hatE x := by
  constructor
  · intro hE
    let Etilde : (t : ℕ) → (Fin t → X) → ℝ≥0∞
      | 0, _ => 1
      | _ + 1, x => E (x 0)
    have hEtilde_meas : IsNonnegProcess Etilde := isNonnegProcess_iff.mpr fun t ↦ by
      cases t with
      | zero => exact measurable_const
      | succ k => exact hE_meas.comp (measurable_pi_apply 0)
    have hEtilde_eproc : IsSeqEProcess (condHyp Phi S) Etilde := by
      refine isSeqEProcess_iff.mpr ⟨hEtilde_meas, fun _ ↦ le_rfl, fun P hP τ hτ ↦ ?_⟩
      have : IsProbabilityMeasure P := (mem_condHyp_iff.mp hP).1
      obtain ⟨hτ_stop, T, hτ_le⟩ := isBoundedStoppingTime_iff.mp hτ
      have h0_meas : MeasurableSet[seqFiltration X 0] {ω : ℕ → X | τ ω = ((0 : ℕ) : WithTop ℕ)} :=
        hτ_stop.measurableSet_eq_of_countable 0
      rw [seqFiltration_zero] at h0_meas
      rcases MeasurableSpace.measurableSet_bot_iff.mp h0_meas with h0_empty | h0_univ
      · have heval (ω : ℕ → X) : evalProcessAt Etilde τ ω = E (ω 0) := by
          cases hτω : τ ω with
          | top => exact absurd (hτω ▸ hτ_le ω) (by simp)
          | coe s =>
            cases s with
            | zero =>
              have hmem : ω ∈ ({ω' : ℕ → X | τ ω' = ((0 : ℕ) : WithTop ℕ)} : Set (ℕ → X)) := hτω
              rw [h0_empty] at hmem
              exact False.elim hmem
            | succ k =>
              rw [evalProcessAt_coe hτω]
              simp [Etilde, seqPrefix_apply]
        rw [lintegral_congr heval, ← lintegral_map hE_meas (measurable_pi_apply 0)]
        exact (isSingleEVar_iff.mp hE).2 _ (map_eval_zero_mem_singleHyp_of_mem_condHyp hPhi hP)
      · have heval (ω : ℕ → X) : evalProcessAt Etilde τ ω = 1 := by
          have hmem : ω ∈ ({ω' : ℕ → X | τ ω' = ((0 : ℕ) : WithTop ℕ)} : Set (ℕ → X)) :=
            h0_univ.symm ▸ Set.mem_univ ω
          exact evalProcessAt_coe hmem
        simp [heval]
    obtain ⟨hatE_seq, hhat_seq, hdom_seq⟩ :=
      (isSeqEProcess_iff_exists_seqAffineEProcess hPhi hS_conv hEtilde_meas).mp hEtilde_eproc
    obtain ⟨lam, hlam, rfl⟩ := mem_seqAffineEProcessClass_iff.mp hhat_seq
    have hlam0 : lam 0 Fin.elim0 ∈ affineParamSet Phi S :=
      (isSeqAffineParam_iff.mp hlam 0).2 Fin.elim0 (by simp)
    refine ⟨singleAffineEVar Phi S (lam 0 Fin.elim0),
      mem_singleAffineEVarClass_iff.mpr ⟨lam 0 Fin.elim0, hlam0, rfl⟩, fun x ↦ ?_⟩
    have h1 := hdom_seq 1 (fun _ ↦ x)
    have hprev_eq : (fun i : Fin 0 ↦ (fun _ : Fin 1 ↦ x) i.castSucc) = Fin.elim0 :=
      Subsingleton.elim _ _
    rw [seqAffineProcess_succ] at h1
    simp only [seqDom_zero, Set.mem_univ, ↓reduceIte, hprev_eq, seqAffineProcess_zero,
      mulTop_one_left] at h1
    exact h1
  · rintro ⟨hatE, hhat, hdom⟩
    obtain ⟨lam, hlam, rfl⟩ := mem_singleAffineEVarClass_iff.mp hhat
    have hhat_evar := isSingleEVar_singleAffineEVar hPhi hS_conv hlam
    refine isSingleEVar_iff.mpr ⟨hE_meas, fun P hP ↦ ?_⟩
    exact (lintegral_mono hdom).trans ((isSingleEVar_iff.mp hhat_evar).2 P hP)

end MainTheorems

/-! ### Bounded-Mean Non-Vacuity and Complete-Class Witness -/

section Witnesses

/-- Non-vacuity and non-affinity witness on `X = [-1, 1]`, `Φ(x) = x`, and `S = {0}`:
both `ℋ_{Φ, S}` and `ℋ_{Φ, S}^∞` are nonempty, the nonlinear statistic `E(x) = (1 + x)^2 / 2`
is a single-step e-variable and generates a genuine sequential e-process, and Theorems
`isSingleEVar_iff_exists_singleAffineEVar` (`prop:evar`) and
`isSeqEProcess_iff_exists_seqAffineEProcess` (`thm:eprocess_maj`) produce affine and predictable
affine dominators. -/
theorem boundedMean_completeClass_witness :
    let X := Set.Icc (-1 : ℝ) 1
    let Phi : X → Fin 1 → ℝ := fun x _ ↦ x.1
    let S : Set (Fin 1 → ℝ) := {0}
    let E : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + x.1) ^ 2 / 2)
    (singleHyp Phi S).Nonempty ∧
      (condHyp Phi S).Nonempty ∧
      E ∉ singleAffineEVarClass Phi S ∧
      IsSingleEVar (singleHyp Phi S) E ∧
      (∃ hatE ∈ singleAffineEVarClass Phi S, ∀ x : X, E x ≤ hatE x) := by
  intro X Phi S E
  have hPhi : Measurable Phi := measurable_pi_iff.mpr fun _ ↦ measurable_subtype_coe
  have hS_conv : Convex ℝ S := convex_singleton 0
  let xm : X := ⟨-1, by norm_num, by norm_num⟩
  let x0 : X := ⟨0, by norm_num, by norm_num⟩
  let xp : X := ⟨1, by norm_num, by norm_num⟩
  let P₀ : Measure X := (1 / 2 : ℝ≥0∞) • Measure.dirac xm + (1 / 2 : ℝ≥0∞) • Measure.dirac xp
  have hP₀_prob : IsProbabilityMeasure P₀ := ⟨by
    simp [P₀, ENNReal.inv_two_add_inv_two]⟩
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hP₀_int : Integrable Phi P₀ := by
    have hsm : StronglyMeasurable Phi := hPhi.stronglyMeasurable
    exact ((integrable_dirac' hsm (by simp)).smul_measure hhalf_ne).add_measure
      ((integrable_dirac' hsm (by simp)).smul_measure hhalf_ne)
  have hP₀_mean : ∫ x, Phi x ∂P₀ = 0 := by
    have hm1 : ENNReal.toReal (1 / 2 : ℝ≥0∞) = 1 / 2 := by norm_num
    rw [integral_add_measure
      ((integrable_dirac' hPhi.stronglyMeasurable (by simp)).smul_measure hhalf_ne)
      ((integrable_dirac' hPhi.stronglyMeasurable (by simp)).smul_measure hhalf_ne),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hPhi.stronglyMeasurable,
      integral_dirac' _ _ hPhi.stronglyMeasurable, hm1]
    ext i; simp [Phi, xm, xp]
  have hP₀_hyp : P₀ ∈ singleHyp Phi S := mem_singleHyp_iff.mpr ⟨hP₀_prob, hP₀_int, hP₀_mean⟩
  have hne : (singleHyp Phi S).Nonempty := ⟨P₀, hP₀_hyp⟩
  have hcond_ne : (condHyp Phi S).Nonempty := condHyp_nonempty_of_singleHyp hPhi hne
  have hE_meas : Measurable E := ENNReal.measurable_ofReal.comp
    (((measurable_const.add measurable_subtype_coe).pow_const 2).div_const 2)
  have hE_le_aff (x : X) : E x ≤ ENNReal.ofReal (1 + x.1) := ENNReal.ofReal_le_ofReal (by
    have h1 := x.2.1; have h2 := x.2.2; nlinarith [sq_nonneg x.1])
  have hE_evar : IsSingleEVar (singleHyp Phi S) E := by
    refine isSingleEVar_iff.mpr ⟨hE_meas, fun P hP ↦ ?_⟩
    obtain ⟨hP_prob, hP_int, hP_S⟩ := mem_singleHyp_iff.mp hP
    have hP_mean0 : ∫ x, x.1 ∂P = 0 := by
      have h0 : (∫ x, Phi x ∂P) 0 = 0 := congrFun (Set.mem_singleton_iff.mp hP_S) 0
      have hev :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).integral_comp_comm
          hP_int
      simpa [Phi] using hev.trans h0
    have hX1_int : Integrable (fun x : X ↦ x.1) P :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).integrable_comp hP_int
    have hlin_int : Integrable (fun x : X ↦ 1 + x.1) P := (integrable_const 1).add hX1_int
    have hlin_nonneg : 0 ≤ᵐ[P] fun x : X ↦ 1 + x.1 :=
      Eventually.of_forall fun x ↦ by dsimp; linarith [x.2.1]
    calc ∫⁻ x, E x ∂P ≤ ∫⁻ x, ENNReal.ofReal (1 + x.1) ∂P := lintegral_mono hE_le_aff
      _ = ENNReal.ofReal (∫ x, 1 + x.1 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hlin_int hlin_nonneg).symm
      _ = 1 := by
          rw [integral_add (integrable_const 1) hX1_int,
            integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
            mul_one, hP_mean0, add_zero, ENNReal.ofReal_one]
  have hE_not_aff : E ∉ singleAffineEVarClass Phi S := by
    intro hmem
    obtain ⟨lam, -, hEq⟩ := mem_singleAffineEVarClass_iff.mp hmem
    let xh : X := ⟨1 / 2, by norm_num, by norm_num⟩
    have htwo_three : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have hone_three : (1 / 3 : ℝ≥0∞) ≠ ⊤ := by norm_num
    let P₁ : Measure X := (2 / 3 : ℝ≥0∞) • Measure.dirac xh + (1 / 3 : ℝ≥0∞) • Measure.dirac xm
    have hP₁_prob : IsProbabilityMeasure P₁ := ⟨by
      simp only [P₁, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num)⟩
    have hP₁_int : Integrable Phi P₁ := by
      have hsm : StronglyMeasurable Phi := hPhi.stronglyMeasurable
      exact ((integrable_dirac' hsm (by simp)).smul_measure htwo_three).add_measure
        ((integrable_dirac' hsm (by simp)).smul_measure hone_three)
    have hP₁_mean : ∫ x, Phi x ∂P₁ = 0 := by
      have hm23 : ENNReal.toReal (2 / 3 : ℝ≥0∞) = 2 / 3 := by simp
      have hm13 : ENNReal.toReal (1 / 3 : ℝ≥0∞) = 1 / 3 := by simp
      rw [integral_add_measure
        ((integrable_dirac' hPhi.stronglyMeasurable (by simp)).smul_measure htwo_three)
        ((integrable_dirac' hPhi.stronglyMeasurable (by simp)).smul_measure hone_three),
        integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ hPhi.stronglyMeasurable,
        integral_dirac' _ _ hPhi.stronglyMeasurable, hm23, hm13]
      ext i; simp [Phi, xh, xm]; norm_num
    have hP₁_hyp : P₁ ∈ singleHyp Phi S := mem_singleHyp_iff.mpr ⟨hP₁_prob, hP₁_int, hP₁_mean⟩
    have hbot : supportFun Phi S lam ≠ ⊥ := by
      have hle : ((lam ⬝ᵥ Phi x0 : ℝ) : EReal) ≤ supportFun Phi S lam := by
        rw [supportFun_apply]
        refine le_biSup (fun y ↦ ((lam ⬝ᵥ y : ℝ) : EReal)) ⟨rfl, subset_affineSpan ℝ _ ?_⟩
        refine ⟨x0, mem_effDomain_iff.mpr ⟨Measure.dirac x0, mem_singleHyp_iff.mpr
          ⟨inferInstance, integrable_dirac' hPhi.stronglyMeasurable (by simp),
            by rw [integral_dirac' _ _ hPhi.stronglyMeasurable]; ext i; rfl⟩,
          by simp⟩, rfl⟩
      intro hb; rw [hb] at hle; exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
    have hxh := congrFun hEq xh
    have hx0 := congrFun hEq x0
    have hxp := congrFun hEq xp
    have hh_eff : xh ∈ effDomain Phi S := mem_effDomain_iff.mpr ⟨P₁, hP₁_hyp, by
      have h23 : (0 : ℝ≥0∞) < 2 / 3 := ENNReal.div_pos (by norm_num) (by norm_num)
      exact lt_of_lt_of_le h23 (by simp [P₁])⟩
    have hx0_eff : x0 ∈ effDomain Phi S := mem_effDomain_iff.mpr ⟨Measure.dirac x0,
      mem_singleHyp_iff.mpr ⟨inferInstance, integrable_dirac' hPhi.stronglyMeasurable (by simp),
        by rw [integral_dirac' _ _ hPhi.stronglyMeasurable]; ext i; rfl⟩, by simp⟩
    have hp_eff : xp ∈ effDomain Phi S := mem_effDomain_iff.mpr ⟨P₀, hP₀_hyp, by
      simp [P₀, xm, xp]⟩
    have htop : supportFun Phi S lam ≠ ⊤ := by
      intro ht
      rw [singleAffineEVar_def] at hx0
      simp [hx0_eff, ht, E, x0] at hx0
    rw [singleAffineEVar_of_mem_of_ne hh_eff hbot htop] at hxh
    rw [singleAffineEVar_of_mem_of_ne hx0_eff hbot htop] at hx0
    rw [singleAffineEVar_of_mem_of_ne hp_eff hbot htop] at hxp
    have hxh_val : E xh = ENNReal.ofReal (9 / 8) := by simp [E, xh]; norm_num
    have hx0_val : E x0 = ENNReal.ofReal (1 / 2) := by simp [E, x0]
    have hxp_val : E xp = ENNReal.ofReal 2 := by simp [E, xp]; norm_num
    rw [hxh_val] at hxh; rw [hx0_val] at hx0; rw [hxp_val] at hxp
    have h1 := congrArg ENNReal.toReal hxh
    have h2 := congrArg ENNReal.toReal hx0
    have h3 := congrArg ENNReal.toReal hxp
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at h1 h2 h3
    have h1' : 1 + lam ⬝ᵥ Phi xh - (supportFun Phi S lam).toReal = 9 / 8 := by
      have hge0 : 0 ≤ 1 + lam ⬝ᵥ Phi xh - (supportFun Phi S lam).toReal := by
        by_contra! hneg
        rw [ENNReal.ofReal_of_nonpos hneg.le, ENNReal.toReal_zero] at h1; norm_num at h1
      rwa [ENNReal.toReal_ofReal hge0, eq_comm] at h1
    have h2' : 1 + lam ⬝ᵥ Phi x0 - (supportFun Phi S lam).toReal = 1 / 2 := by
      have hge0 : 0 ≤ 1 + lam ⬝ᵥ Phi x0 - (supportFun Phi S lam).toReal := by
        by_contra! hneg
        rw [ENNReal.ofReal_of_nonpos hneg.le, ENNReal.toReal_zero] at h2; norm_num at h2
      rwa [ENNReal.toReal_ofReal hge0, eq_comm] at h2
    have h3' : 1 + lam ⬝ᵥ Phi xp - (supportFun Phi S lam).toReal = 2 := by
      have hge0 : 0 ≤ 1 + lam ⬝ᵥ Phi xp - (supportFun Phi S lam).toReal := by
        by_contra! hneg
        rw [ENNReal.ofReal_of_nonpos hneg.le, ENNReal.toReal_zero] at h3; norm_num at h3
      rwa [ENNReal.toReal_ofReal hge0, eq_comm] at h3
    simp only [Phi, xh, x0, xp, dotProduct, Fin.sum_univ_one] at h1' h2' h3'
    linarith
  exact ⟨hne, hcond_ne, hE_not_aff, hE_evar,
    (isSingleEVar_iff_exists_singleAffineEVar hPhi hS_conv hE_meas).mp hE_evar⟩

end Witnesses

end Papers.arxiv_2606_06769
