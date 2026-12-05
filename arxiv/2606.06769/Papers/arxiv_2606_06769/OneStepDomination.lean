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

public import Papers.arxiv_2606_06769.EffectiveDomain

import PaperLib.Analysis.Convex.ProperSeparation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Convex.Intrinsic

/-!
# One-Step Affine Domination for Sequential E-Processes

This module proves the one-step affine domination theorem (`exists_affineParam_dominates_one`,
corresponding to `lemma:dom` in `arXiv:2606.06769`) together with one-step product gluing
(`prodSingleCond`, `prodSingleCond_mem_condHyp`) and shifted expectation bounds needed both here
and in the inductive construction of dominating predictable affine e-processes.

## Main declarations

- `Papers.arxiv_2606_06769.condHyp_nonempty_of_singleHyp`: nonemptiness of `ℋ_{Φ, S}^∞`.
- `Papers.arxiv_2606_06769.prodSingleCond`,
  `Papers.arxiv_2606_06769.prodSingleCond_mem_condHyp`: one-step product gluing
  `P ⊗ Q ∈ ℋ_{Φ, S}^∞`.
- `Papers.arxiv_2606_06769.mul_lintegral_shift_le_of_le`,
  `Papers.arxiv_2606_06769.singleton_mul_lintegral_shift_le_one`,
  `Papers.arxiv_2606_06769.lintegral_shift_le_inv_singleton`,
  `Papers.arxiv_2606_06769.lintegral_shift_lt_top_of_mem_effDomain`: bounds on `E_Q[E^x_τ]`.
- `Papers.arxiv_2606_06769.exists_affineParam_dominates_one`: one-step domination (`lemma:dom`).

## Source correspondence

Appendix D and Section 4
of `main.tex` (`arXiv:2606.06769v2`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_06769

/-! ### Path, Filtration, and Product-Measure Gluing Helpers -/

section ProductGluing

private lemma nonempty_of_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] : Nonempty X := by
  by_contra h; rw [not_nonempty_iff] at h
  simpa [Set.univ_eq_empty_iff.mpr h] using (measure_univ (μ := P))

private lemma seqPrefix_seqTail_one {X : Type*} (s : ℕ) :
    (seqPrefix (X := X) s) ∘ (seqTail 1) = Fin.tail ∘ (seqPrefix (X := X) (s + 1)) := by
  ext ω i; simp [seqPrefix_apply, seqTail_apply, Fin.tail, Nat.add_comm]

private lemma seqPrefix_succ_seqCons {X : Type*} (s : ℕ) (x : X) (η : ℕ → X) :
    seqPrefix (s + 1) (seqCons x η) = Fin.cons x (seqPrefix s η) := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [seqPrefix_apply]

private lemma seqPrefix_add_one_seqCons {X : Type*} (t : ℕ) (x : X) (η : ℕ → X) :
    seqPrefix (1 + t) (seqCons x η) = Fin.append (fun _ : Fin 1 ↦ x) (seqPrefix t η) := by
  ext i
  refine Fin.addCases (fun j ↦ by simp [Fin.eq_zero j])
    (fun k ↦ by simp [seqPrefix_apply, Nat.add_comm]) i

private lemma measurable_seqTail_filtration {X : Type*} [MeasurableSpace X] (s : ℕ) :
    @Measurable (ℕ → X) (ℕ → X) (seqFiltration X (s + 1)) (seqFiltration X s) (seqTail 1) := by
  rw [seqFiltration_apply, seqFiltration_apply]; refine Measurable.of_comap_le ?_
  rw [MeasurableSpace.comap_comp, seqPrefix_seqTail_one, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ).comap_le)

private lemma measurableSet_preimage_seqCons_filtration {X : Type*} [MeasurableSpace X]
    {s : ℕ} {A : Set (ℕ → X)} (hA : MeasurableSet[seqFiltration X (s + 1)] A) (x : X) :
    MeasurableSet[seqFiltration X s] ((seqCons x) ⁻¹' A) := by
  rw [seqFiltration_apply] at hA ⊢; obtain ⟨B, hB, rfl⟩ := hA
  let f : (Fin s → X) → (Fin (s + 1) → X) := fun y ↦ Fin.cons x y
  have hf_meas : Measurable f := measurable_pi_iff.mpr fun i ↦
    Fin.cases measurable_const (fun j ↦ by simpa [f] using measurable_pi_apply j) i
  have hpre : (seqCons x) ⁻¹' ((seqPrefix (s + 1)) ⁻¹' B) = (seqPrefix s) ⁻¹' (f ⁻¹' B) := by
    ext η; simp [f, seqPrefix_succ_seqCons]
  rw [hpre]; exact ⟨f ⁻¹' B, hB.preimage hf_meas, rfl⟩

private lemma infinitePi_const_mem_condHyp {X : Type*} [MeasurableSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    {P : Measure X} (hP : P ∈ singleHyp Phi S) :
    Measure.infinitePi (fun _ : ℕ ↦ P) ∈ condHyp Phi S := by
  obtain ⟨hP_prob, hP_int, hP_S⟩ := mem_singleHyp_iff.mp hP
  let μ : Measure (ℕ → X) := Measure.infinitePi (fun _ : ℕ ↦ P)
  refine mem_condHyp_iff.mpr ⟨inferInstance, fun t ↦ ?_⟩
  have hmap : μ.map (fun ω ↦ ω t) = P := Measure.infinitePi_map_eval (fun _ ↦ P) t
  have hint_t : Integrable (fun ω ↦ Phi (ω t)) μ :=
    (integrable_map_measure hPhi.aestronglyMeasurable
      (measurable_pi_apply t).aemeasurable).mp (hmap ▸ hP_int)
  refine ⟨hint_t, ?_⟩
  let mC : ℕ → MeasurableSpace (ℕ → X) := fun n ↦
    MeasurableSpace.comap (fun ω : ℕ → X ↦ ω n) inferInstance
  have hmC_le : ∀ n, mC n ≤ (MeasurableSpace.pi : MeasurableSpace (ℕ → X)) := fun n ↦
    (measurable_pi_apply n).comap_le
  have h_iIndep := (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ P)
    (X := fun _ (x : X) ↦ x) (fun _ ↦ measurable_id)).iIndep
  let mPhi : MeasurableSpace (ℕ → X) :=
    MeasurableSpace.comap (fun ω : ℕ → X ↦ Phi (ω t)) inferInstance
  have hmPhi_le : mPhi ≤ ⨆ n ∈ ({t} : Set ℕ), mC n := by
    have hle_t : mPhi ≤ mC t := by
      change MeasurableSpace.comap (Phi ∘ fun ω : ℕ → X ↦ ω t) inferInstance ≤ mC t
      rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hPhi.comap_le
    exact hle_t.trans (le_biSup mC (Set.mem_singleton t))
  have hfilt_le : seqFiltration X t ≤ ⨆ n ∈ Set.Iio t, mC n := by
    rw [seqFiltration_apply]
    change MeasurableSpace.comap (seqPrefix t) (⨆ i : Fin t,
        MeasurableSpace.comap (fun y : Fin t → X ↦ y i) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]; refine iSup_le fun i ↦ ?_; rw [MeasurableSpace.comap_comp]
    rw [show (fun y : Fin t → X ↦ y i) ∘ seqPrefix t = fun ω : ℕ → X ↦ ω i.1 from
      by ext ω; simp [seqPrefix_apply]]
    exact le_biSup mC (Set.mem_Iio.mpr i.isLt)
  have h_indep := ProbabilityTheory.indep_of_indep_of_le
    (ProbabilityTheory.indep_iSup_of_disjoint hmC_le h_iIndep
      (Set.disjoint_singleton_left.mpr (lt_irrefl t))) hmPhi_le hfilt_le
  have hf_meas : StronglyMeasurable[mPhi] (fun ω : ℕ → X ↦ Phi (ω t)) :=
    (@Measurable.of_comap_le (ℕ → X) (Fin m → ℝ) mPhi inferInstance _ le_rfl).stronglyMeasurable
  have hcond := condExp_indep_eq
    (hmPhi_le.trans (iSup₂_le fun n _ ↦ hmC_le n)) ((seqFiltration X).le t) hf_meas h_indep
  have hmean : ∫ ω, Phi (ω t) ∂μ = ∫ x, Phi x ∂P := by
    rw [← hmap, integral_map (measurable_pi_apply t).aemeasurable hPhi.aestronglyMeasurable]
  exact hcond.mono fun ω hω ↦ by rw [hω, hmean]; exact hP_S

/-- If `ℋ_{Φ, S}` is nonempty, then `ℋ_{Φ, S}^∞` is also nonempty. -/
theorem condHyp_nonempty_of_singleHyp {X : Type*} [MeasurableSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (hne : (singleHyp Phi S).Nonempty) : (condHyp Phi S).Nonempty :=
  let ⟨_, hP⟩ := hne; ⟨_, infinitePi_const_mem_condHyp hPhi hP⟩

/-- One-step product measure `P ⊗ Q` on `ℕ → X` obtained by drawing `ω 0` from `P` and the
shifted tail `seqTail 1 ω` independently from `Q`. -/
noncomputable def prodSingleCond {X : Type*} [MeasurableSpace X]
    (P : Measure X) (Q : Measure (ℕ → X)) : Measure (ℕ → X) :=
  (P.prod Q).map (fun p : X × (ℕ → X) ↦ seqCons p.1 p.2)

theorem prodSingleCond_def {X : Type*} [MeasurableSpace X]
    (P : Measure X) (Q : Measure (ℕ → X)) :
    prodSingleCond P Q = (P.prod Q).map (fun p : X × (ℕ → X) ↦ seqCons p.1 p.2) := by rfl

theorem isProbabilityMeasure_prodSingleCond {X : Type*} [MeasurableSpace X]
    (P : Measure X) (Q : Measure (ℕ → X))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (prodSingleCond P Q) := by
  rw [prodSingleCond_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_seqCons.aemeasurable).mpr inferInstance

@[simp]
theorem map_eval_zero_prodSingleCond {X : Type*} [MeasurableSpace X]
    (P : Measure X) (Q : Measure (ℕ → X)) [IsProbabilityMeasure Q] :
    (prodSingleCond P Q).map (fun ω ↦ ω 0) = P := by
  rw [prodSingleCond_def, Measure.map_map (measurable_pi_apply 0) measurable_seqCons,
    show ((fun ω : ℕ → X ↦ ω 0) ∘ fun p : X × (ℕ → X) ↦ seqCons p.1 p.2) = Prod.fst from
      by ext p; simp,
    Measure.map_fst_prod, measure_univ, one_smul]

@[simp]
theorem map_seqTail_one_prodSingleCond {X : Type*} [MeasurableSpace X]
    (P : Measure X) (Q : Measure (ℕ → X)) [IsProbabilityMeasure P] [SFinite Q] :
    (prodSingleCond P Q).map (seqTail 1) = Q := by
  rw [prodSingleCond_def, Measure.map_map (measurable_seqTail 1) measurable_seqCons,
    show (seqTail 1 ∘ fun p : X × (ℕ → X) ↦ seqCons p.1 p.2) = Prod.snd from
      by ext p n; simp [seqTail_apply, Nat.add_comm],
    Measure.map_snd_prod, measure_univ, one_smul]

theorem lintegral_prodSingleCond {X : Type*} [MeasurableSpace X]
    (P : Measure X) (Q : Measure (ℕ → X)) [SFinite Q]
    {f : (ℕ → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂prodSingleCond P Q = ∫⁻ x, ∫⁻ η, f (seqCons x η) ∂Q ∂P := by
  rw [prodSingleCond_def, lintegral_map hf measurable_seqCons]
  exact lintegral_prod (fun p : X × (ℕ → X) ↦ f (seqCons p.1 p.2))
    (hf.comp measurable_seqCons).aemeasurable

/-- For `P ∈ ℋ_{Φ, S}` and `Q ∈ ℋ_{Φ, S}^∞`, the one-step product law `P ⊗ Q` belongs to
`ℋ_{Φ, S}^∞`. -/
theorem prodSingleCond_mem_condHyp {X : Type*} [MeasurableSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    {P : Measure X} (hP : P ∈ singleHyp Phi S)
    {Q : Measure (ℕ → X)} (hQ : Q ∈ condHyp Phi S) :
    prodSingleCond P Q ∈ condHyp Phi S := by
  obtain ⟨hP_prob, hP_int, hP_S⟩ := mem_singleHyp_iff.mp hP
  obtain ⟨hQ_prob, hQ_step⟩ := mem_condHyp_iff.mp hQ
  let μ : Measure (ℕ → X) := prodSingleCond P Q
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_prodSingleCond P Q
  refine mem_condHyp_iff.mpr ⟨hμ_prob, fun t ↦ ?_⟩
  cases t with
  | zero =>
    have hmap0 : μ.map (fun ω ↦ ω 0) = P := map_eval_zero_prodSingleCond P Q
    have hmean0 : ∫ ω, Phi (ω 0) ∂μ = ∫ x, Phi x ∂P := by
      rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable hPhi.aestronglyMeasurable]
    refine ⟨(integrable_map_measure hPhi.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp (by rw [hmap0]; exact hP_int),
      Eventually.of_forall fun ω ↦ by
        rw [seqFiltration_zero, condExp_bot']; simpa [measureReal_def] using hmean0.symm ▸ hP_S⟩
  | succ s =>
    obtain ⟨hQs_int, hQs_ae⟩ := hQ_step s
    have hmap1 : μ.map (seqTail 1) = Q := map_seqTail_one_prodSingleCond P Q
    have hms1 : Measurable (fun ω : ℕ → X ↦ Phi (ω (s + 1))) :=
      hPhi.comp (measurable_pi_apply (s + 1))
    have hint_s : Integrable (fun ω ↦ Phi (ω (s + 1))) μ := by
      rw [show (fun ω : ℕ → X ↦ Phi (ω (s + 1))) = (fun η : ℕ → X ↦ Phi (η s)) ∘ seqTail 1 from
        by ext ω; simp [seqTail_apply, Nat.add_comm]]
      exact (integrable_map_measure (hPhi.comp (measurable_pi_apply s)).aestronglyMeasurable
        (measurable_seqTail 1).aemeasurable).mp (hmap1 ▸ hQs_int)
    refine ⟨hint_s, ?_⟩
    let hQ_ce : (ℕ → X) → (Fin m → ℝ) := Q[fun η' ↦ Phi (η' s) | seqFiltration X s]
    let g : (ℕ → X) → (Fin m → ℝ) := fun ω ↦ hQ_ce (seqTail 1 ω)
    have hg_sm : StronglyMeasurable[seqFiltration X (s + 1)] g :=
      stronglyMeasurable_condExp.comp_measurable (measurable_seqTail_filtration s)
    have hg_sm_amb : StronglyMeasurable g := hg_sm.mono ((seqFiltration X).le (s + 1))
    have hce_int : Integrable hQ_ce (μ.map (seqTail 1)) := by rw [hmap1]; exact integrable_condExp
    have hg_int : Integrable g μ := show Integrable (hQ_ce ∘ seqTail 1) μ from
      (integrable_map_measure (stronglyMeasurable_condExp.mono ((seqFiltration X).le s)
        ).aestronglyMeasurable (measurable_seqTail 1).aemeasurable).mp hce_int
    have hg_eq : g =ᵐ[μ] μ[fun ω' ↦ Phi (ω' (s + 1)) | seqFiltration X (s + 1)] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq ((seqFiltration X).le (s + 1)) hint_s
        (fun _ _ _ ↦ hg_int.integrableOn) (fun A hA _ ↦ ?_) hg_sm.aestronglyMeasurable
      have hA_meas : MeasurableSet A := (seqFiltration X).le (s + 1) A hA
      let F_g : X × (ℕ → X) → (Fin m → ℝ) :=
        ((fun p : X × (ℕ → X) ↦ seqCons p.1 p.2) ⁻¹' A).indicator (fun p ↦ hQ_ce p.2)
      let F_f : X × (ℕ → X) → (Fin m → ℝ) :=
        ((fun p : X × (ℕ → X) ↦ seqCons p.1 p.2) ⁻¹' A).indicator (fun p ↦ Phi (p.2 s))
      have hFg_int : Integrable F_g (P.prod Q) :=
        (integrable_condExp.comp_snd P).indicator (hA_meas.preimage measurable_seqCons)
      have hFf_int : Integrable F_f (P.prod Q) :=
        (hQs_int.comp_snd P).indicator (hA_meas.preimage measurable_seqCons)
      have hLHS : ∫ ω in A, g ω ∂μ = ∫ p, F_g p ∂(P.prod Q) := by
        dsimp only [μ]
        rw [prodSingleCond_def, setIntegral_map hA_meas hg_sm_amb.aestronglyMeasurable
          measurable_seqCons.aemeasurable,
          ← integral_indicator (hA_meas.preimage measurable_seqCons)]
        congr 1; funext p; simp [F_g, g]
      have hRHS : ∫ ω in A, Phi (ω (s + 1)) ∂μ = ∫ p, F_f p ∂(P.prod Q) := by
        dsimp only [μ]
        rw [prodSingleCond_def, setIntegral_map hA_meas hms1.aestronglyMeasurable
          measurable_seqCons.aemeasurable,
          ← integral_indicator (hA_meas.preimage measurable_seqCons)]
        congr 1; funext p; simp [F_f]
      rw [hLHS, hRHS, integral_prod _ hFg_int, integral_prod _ hFf_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hAx_filt := measurableSet_preimage_seqCons_filtration hA x
      have hAx_meas : MeasurableSet ((seqCons x) ⁻¹' A) := (seqFiltration X).le s _ hAx_filt
      dsimp only
      rw [show (fun η : ℕ → X ↦ F_g (x, η)) = ((seqCons x) ⁻¹' A).indicator hQ_ce from
          by funext η; by_cases h : seqCons x η ∈ A <;> simp [F_g, h],
        show (fun η : ℕ → X ↦ F_f (x, η)) =
          ((seqCons x) ⁻¹' A).indicator (fun η ↦ Phi (η s)) from
          by funext η; by_cases h : seqCons x η ∈ A <;> simp [F_f, h],
        integral_indicator hAx_meas, integral_indicator hAx_meas]
      exact setIntegral_condExp ((seqFiltration X).le s) hQs_int hAx_filt
    have h_ae_g : ∀ᵐ ω ∂μ, g ω ∈ S := by
      obtain ⟨N, hsub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hQs_ae)
      have hpre_zero : μ ((seqTail 1) ⁻¹' N) = 0 := by
        rw [← Measure.map_apply (measurable_seqTail 1) hN_meas, hmap1, hN_zero]
      exact ae_iff.mpr (measure_mono_null
        (fun ω (hω : g ω ∉ S) ↦ show seqTail 1 ω ∈ N from hsub (show seqTail 1 ω ∈ _ from hω))
        hpre_zero)
    exact h_ae_g.mp (hg_eq.mono fun ω hω hgS ↦ hω ▸ hgS)

end ProductGluing

/-! ### Branching Stopping Times, Shifted Bounds, and Finite Mixtures -/

section BranchingAndMixtures

private noncomputable def branchStop {X : Type*} {k : ℕ}
    (x : Fin k → X) (τ : Fin k → (ℕ → X) → WithTop ℕ) (ω : ℕ → X) : WithTop ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ i, ω 0 = x i then 1 + τ (Classical.choose h) (seqTail 1 ω) else 1

private lemma branchStop_seqCons {X : Type*} {k : ℕ} {x : Fin k → X}
    (hx : Function.Injective x) (τ : Fin k → (ℕ → X) → WithTop ℕ)
    (i : Fin k) (η : ℕ → X) :
    branchStop x τ (seqCons (x i) η) = 1 + τ i η := by
  classical
  dsimp only [branchStop]; split_ifs with h
  · have hch_eq : x (Classical.choose h) = x i := by simpa using (Classical.choose_spec h).symm
    rw [hx hch_eq, seqTail_one_seqCons]
  · exact absurd ⟨i, by simp⟩ h

private lemma isBoundedStoppingTime_branchStop {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {k : ℕ} {x : Fin k → X} (hx : Function.Injective x)
    {τ : Fin k → (ℕ → X) → WithTop ℕ} (hτ : ∀ i, IsBoundedStoppingTime (τ i)) :
    IsBoundedStoppingTime (branchStop x τ) := by
  classical
  have hstop : ∀ i, IsStoppingTime (seqFiltration X) (τ i) := fun i ↦
    (isBoundedStoppingTime_iff.mp (hτ i)).1
  choose T_bound hT_bound using fun i ↦ (isBoundedStoppingTime_iff.mp (hτ i)).2
  refine isBoundedStoppingTime_iff.mpr ⟨?_, 1 + Finset.univ.sup T_bound, fun ω ↦ ?_⟩
  · rintro (_ | n)
    · have hemp : {ω : ℕ → X | branchStop x τ ω ≤ WithTop.some 0} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        dsimp only [branchStop]; split_ifs with h
        · exact fun hle ↦ absurd (le_trans (le_add_of_nonneg_right bot_le) hle) (by decide)
        · exact fun hle ↦ absurd hle (by decide)
      exact MeasurableSet.congr (@MeasurableSet.empty _ (seqFiltration X 0)) hemp.symm
    · have heq_set : {ω : ℕ → X | branchStop x τ ω ≤ WithTop.some (n + 1)} =
          (⋂ i : Fin k, {ω | ω 0 ≠ x i}) ∪
            ⋃ i : Fin k, {ω | ω 0 = x i} ∩ (seqTail 1) ⁻¹' {η | τ i η ≤ WithTop.some n} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter, Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_preimage]
        dsimp only [branchStop]; split_ifs with h
        · have hch_eq : ω 0 = x (Classical.choose h) := Classical.choose_spec h
          have hle_iff : 1 + τ (Classical.choose h) (seqTail 1 ω) ≤ WithTop.some (n + 1) ↔
              τ (Classical.choose h) (seqTail 1 ω) ≤ WithTop.some n := by
            cases τ (Classical.choose h) (seqTail 1 ω) with
            | top => simp
            | coe a =>
              rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
              omega
          rw [hle_iff]
          exact ⟨fun hle ↦ Or.inr ⟨Classical.choose h, hch_eq, hle⟩, by
            rintro (hne | ⟨i, hi, hle⟩); · exact absurd hch_eq (hne _)
            · rwa [hx (hch_eq.symm.trans hi)]⟩
        · have hne : ∀ i, ω 0 ≠ x i := fun i hi ↦ h ⟨i, hi⟩
          simp [hne]
      have hmeas_eq : ∀ i : Fin k,
          MeasurableSet[seqFiltration X (n + 1)] {ω : ℕ → X | ω 0 = x i} := fun i ↦ by
        refine (seqFiltration X).mono (Nat.succ_pos n) _ ?_; rw [seqFiltration_apply]
        exact ⟨{y : Fin 1 → X | y 0 = x i},
          (measurableSet_singleton (x i)).preimage (measurable_pi_apply 0),
          by ext ω; simp [seqPrefix_apply]⟩
      exact MeasurableSet.congr (MeasurableSet.union
        (MeasurableSet.iInter fun i ↦ (hmeas_eq i).compl)
        (MeasurableSet.iUnion fun i ↦ (hmeas_eq i).inter
          ((hstop i n).preimage (measurable_seqTail_filtration n)))) heq_set.symm
  · dsimp only [branchStop]; split_ifs with h
    · calc 1 + τ (Classical.choose h) (seqTail 1 ω)
          ≤ 1 + ((Finset.univ.sup T_bound : ℕ) : WithTop ℕ) :=
            add_le_add le_rfl ((hT_bound (Classical.choose h) (seqTail 1 ω)).trans
              (WithTop.coe_le_coe.mpr (Finset.le_sup (f := T_bound) (Finset.mem_univ _))))
        _ = ((1 + Finset.univ.sup T_bound : ℕ) : WithTop ℕ) := by norm_cast
    · exact WithTop.coe_le_coe.mpr (Nat.le_add_right 1 _)

private lemma evalProcessAt_branchStop_seqCons {X : Type*}
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} {k : ℕ} {x : Fin k → X} (hx : Function.Injective x)
    (τ : Fin k → (ℕ → X) → WithTop ℕ) (i : Fin k) (η : ℕ → X) :
    evalProcessAt E (branchStop x τ) (seqCons (x i) η) =
      evalProcessAt (shiftProcess E (fun _ : Fin 1 ↦ x i)) (τ i) η := by
  cases hτ : τ i η with
  | top =>
    have htop : branchStop x τ (seqCons (x i) η) = ⊤ := by rw [branchStop_seqCons hx, hτ]; simp
    rw [evalProcessAt_top htop, evalProcessAt_top hτ]
  | coe t =>
    have hcoe : branchStop x τ (seqCons (x i) η) = ((1 + t : ℕ) : WithTop ℕ) := by
      rw [branchStop_seqCons hx, hτ]; norm_cast
    rw [evalProcessAt_coe hcoe, evalProcessAt_coe hτ,
      shiftProcess_apply, seqPrefix_add_one_seqCons]

/-- Bound on `P {x} * E_Q[F^x_τ]` from a uniform bound on `E_{Q'}[F_{τ'}]` over `ℋ_{Φ, S}^∞`. -/
theorem mul_lintegral_shift_le_of_le {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} {F : (t : ℕ) → (Fin t → X) → ℝ≥0∞} (hF : IsNonnegProcess F)
    {bound : ℝ≥0∞}
    (hbound : ∀ Q' ∈ condHyp Phi S, ∀ τ' : (ℕ → X) → WithTop ℕ,
      IsBoundedStoppingTime τ' → ∫⁻ ω, evalProcessAt F τ' ω ∂Q' ≤ bound)
    {P : Measure X} (hP : P ∈ singleHyp Phi S) (x : X)
    {Q : Measure (ℕ → X)} (hQ : Q ∈ condHyp Phi S)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsBoundedStoppingTime τ) :
    P {x} * ∫⁻ η, evalProcessAt (shiftProcess F (fun _ : Fin 1 ↦ x)) τ η ∂Q ≤ bound := by
  have hP_prob : IsProbabilityMeasure P := (mem_singleHyp_iff.mp hP).1
  have hQ_prob : IsProbabilityMeasure Q := (mem_condHyp_iff.mp hQ).1
  let x₀ : Fin 1 → X := fun _ ↦ x; let τ₀ : Fin 1 → (ℕ → X) → WithTop ℕ := fun _ ↦ τ
  have hx₀_inj : Function.Injective x₀ := fun a b _ ↦ Subsingleton.elim a b
  let τ_x : (ℕ → X) → WithTop ℕ := branchStop x₀ τ₀
  have hτ_x : IsBoundedStoppingTime τ_x := isBoundedStoppingTime_branchStop hx₀_inj (fun _ ↦ hτ)
  have heval_meas : Measurable (evalProcessAt F τ_x) :=
    measurable_evalProcessAt hF (isBoundedStoppingTime_iff.mp hτ_x).1
  have hLHS : P {x} * ∫⁻ η, evalProcessAt (shiftProcess F (fun _ : Fin 1 ↦ x)) τ η ∂Q ≤
      ∫⁻ ω, evalProcessAt F τ_x ω ∂prodSingleCond P Q := by
    rw [lintegral_prodSingleCond P Q heval_meas]
    calc P {x} * ∫⁻ η, evalProcessAt (shiftProcess F (fun _ : Fin 1 ↦ x)) τ η ∂Q
        = P {x} * ∫⁻ η, evalProcessAt F τ_x (seqCons x η) ∂Q := by
          congr 1
          exact lintegral_congr fun η ↦ (evalProcessAt_branchStop_seqCons hx₀_inj τ₀ 0 η).symm
      _ = ∫⁻ a in ({x} : Set X), ∫⁻ η, evalProcessAt F τ_x (seqCons a η) ∂Q ∂P := by
          rw [Measure.restrict_singleton, lintegral_smul_measure,
            MeasureTheory.lintegral_dirac x, smul_eq_mul]
      _ ≤ ∫⁻ a, ∫⁻ η, evalProcessAt F τ_x (seqCons a η) ∂Q ∂P := setLIntegral_le_lintegral _ _
  exact hLHS.trans (hbound (prodSingleCond P Q) (prodSingleCond_mem_condHyp hPhi hP hQ) τ_x hτ_x)

/-- For an e-process `E`, `P ∈ ℋ_{Φ, S}`, and `Q ∈ ℋ_{Φ, S}^∞`, `P {x} * E_Q[E^x_τ] ≤ 1`. -/
theorem singleton_mul_lintegral_shift_le_one {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞}
    (hE : IsSeqEProcess (condHyp Phi S) E)
    {P : Measure X} (hP : P ∈ singleHyp Phi S) (x : X)
    {Q : Measure (ℕ → X)} (hQ : Q ∈ condHyp Phi S)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsBoundedStoppingTime τ) :
    P {x} * ∫⁻ η, evalProcessAt (shiftProcess E (fun _ : Fin 1 ↦ x)) τ η ∂Q ≤ 1 :=
  mul_lintegral_shift_le_of_le hPhi (isSeqEProcess_iff.mp hE).1
    (isSeqEProcess_iff.mp hE).2.2 hP x hQ hτ

/-- Inverse singleton bound: `E_Q[E^x_τ] ≤ (P {x})⁻¹` for `P ∈ ℋ_{Φ, S}`, `Q ∈ ℋ_{Φ, S}^∞`. -/
theorem lintegral_shift_le_inv_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞}
    (hE : IsSeqEProcess (condHyp Phi S) E)
    {P : Measure X} (hP : P ∈ singleHyp Phi S) (x : X)
    {Q : Measure (ℕ → X)} (hQ : Q ∈ condHyp Phi S)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsBoundedStoppingTime τ) :
    ∫⁻ η, evalProcessAt (shiftProcess E (fun _ : Fin 1 ↦ x)) τ η ∂Q ≤ (P {x})⁻¹ := by
  have hmul := singleton_mul_lintegral_shift_le_one hPhi hE hP x hQ hτ
  rw [ENNReal.le_inv_iff_mul_le]; rwa [mul_comm]

/-- Finiteness: for `x ∈ 𝒳_{Φ, S}`, `Q ∈ ℋ_{Φ, S}^∞`, and bounded `τ`, `E_Q[E^x_τ] < ⊤`. -/
theorem lintegral_shift_lt_top_of_mem_effDomain {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞}
    (hE : IsSeqEProcess (condHyp Phi S) E)
    {x : X} (hx : x ∈ effDomain Phi S)
    {Q : Measure (ℕ → X)} (hQ : Q ∈ condHyp Phi S)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsBoundedStoppingTime τ) :
    ∫⁻ η, evalProcessAt (shiftProcess E (fun _ : Fin 1 ↦ x)) τ η ∂Q < ⊤ := by
  obtain ⟨P, hP, hPx⟩ := mem_effDomain_iff.mp hx
  exact (lintegral_shift_le_inv_singleton hPhi hE hP x hQ hτ).trans_lt
    (ENNReal.inv_lt_top.mpr hPx)

private noncomputable def mixCondMeasure {X : Type*} [MeasurableSpace X] {k : ℕ}
    (w : Fin k → ℝ) (x : Fin k → X) (Q : Fin k → Measure (ℕ → X)) : Measure (ℕ → X) :=
  ∑ i : Fin k, ENNReal.ofReal (w i) • (Q i).map (seqCons (x i))

private lemma mixCondMeasure_univ {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ} (w : Fin k → ℝ), (∀ i, 0 ≤ w i) → ∀ (x : Fin k → X)
      (Q : Fin k → Measure (ℕ → X)), (∀ i, IsProbabilityMeasure (Q i)) →
      mixCondMeasure w x Q Set.univ = ENNReal.ofReal (∑ i, w i)
  | 0, _, _, _, _, _ => by simp [mixCondMeasure]
  | k + 1, w, hw, x, Q, hQ => by
    have hmap : ((Q (Fin.last k)).map (seqCons (x (Fin.last k)))) Set.univ = 1 := by
      have := hQ (Fin.last k)
      simp [Measure.map_apply (measurable_seqCons_const _) MeasurableSet.univ]
    have ih := mixCondMeasure_univ (fun i ↦ w i.castSucc) (fun i ↦ hw i.castSucc)
      (fun i ↦ x i.castSucc) (fun i ↦ Q i.castSucc) (fun i ↦ hQ i.castSucc)
    dsimp only [mixCondMeasure] at ih ⊢
    rw [Fin.sum_univ_castSucc, add_apply, smul_apply, smul_eq_mul, hmap, mul_one, ih,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ hw i.castSucc) (hw (Fin.last k)),
      Fin.sum_univ_castSucc]

private lemma integrable_finSum_measure {X : Type*} [MeasurableSpace X] {E : Type*}
    [NormedAddCommGroup E] {f : (ℕ → X) → E} :
    ∀ {k : ℕ} (w : Fin k → ℝ) (μ : Fin k → Measure (ℕ → X)),
      (∀ i, Integrable f (μ i)) → Integrable f (∑ i : Fin k, ENNReal.ofReal (w i) • μ i)
  | 0, _, _, _ => by simp
  | k + 1, w, μ, hμ => by
    rw [Fin.sum_univ_castSucc]
    exact (integrable_finSum_measure (fun i ↦ w i.castSucc) (fun i ↦ μ i.castSucc)
      (fun i ↦ hμ i.castSucc)).add_measure
      ((hμ (Fin.last k)).smul_measure ENNReal.ofReal_lt_top.ne)

private lemma integral_finSum_measure {X : Type*} [MeasurableSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ℕ → X) → E} :
    ∀ {k : ℕ} (w : Fin k → ℝ), (∀ i, 0 ≤ w i) → ∀ (μ : Fin k → Measure (ℕ → X)),
      (∀ i, Integrable f (μ i)) →
      ∫ ω, f ω ∂(∑ i : Fin k, ENNReal.ofReal (w i) • μ i) = ∑ i : Fin k, w i • ∫ ω, f ω ∂(μ i)
  | 0, _, _, _, _ => by simp
  | k + 1, w, hw, μ, hμ => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, integral_add_measure
      (integrable_finSum_measure (fun i ↦ w i.castSucc) (fun i ↦ μ i.castSucc)
        (fun i ↦ hμ i.castSucc))
      ((hμ (Fin.last k)).smul_measure ENNReal.ofReal_lt_top.ne),
      integral_smul_measure, ENNReal.toReal_ofReal (hw (Fin.last k)),
      integral_finSum_measure (fun i ↦ w i.castSucc) (fun i ↦ hw i.castSucc)
        (fun i ↦ μ i.castSucc) (fun i ↦ hμ i.castSucc)]

private lemma lintegral_finSum_measure {X : Type*} [MeasurableSpace X] (f : (ℕ → X) → ℝ≥0∞) :
    ∀ {k : ℕ} (w : Fin k → ℝ) (μ : Fin k → Measure (ℕ → X)),
      ∫⁻ ω, f ω ∂(∑ i : Fin k, ENNReal.ofReal (w i) • μ i) =
        ∑ i : Fin k, ENNReal.ofReal (w i) * ∫⁻ ω, f ω ∂(μ i)
  | 0, _, _ => by simp
  | k + 1, w, μ => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, lintegral_add_measure,
      lintegral_smul_measure, smul_eq_mul,
      lintegral_finSum_measure f (fun i ↦ w i.castSucc) (fun i ↦ μ i.castSucc)]

private lemma ae_finSum_measure {X : Type*} [MeasurableSpace X] {p : (ℕ → X) → Prop} :
    ∀ {k : ℕ} (w : Fin k → ℝ) (μ : Fin k → Measure (ℕ → X)),
      (∀ i, ∀ᵐ ω ∂(μ i), p ω) → ∀ᵐ ω ∂(∑ i : Fin k, ENNReal.ofReal (w i) • μ i), p ω
  | 0, _, _, _ => by simp
  | k + 1, w, μ, hp => by
    rw [Fin.sum_univ_castSucc, ae_add_measure_iff]
    exact ⟨ae_finSum_measure (fun i ↦ w i.castSucc) (fun i ↦ μ i.castSucc)
      (fun i ↦ hp i.castSucc), ae_iff.mpr (by simp [ae_iff.mp (hp (Fin.last k))])⟩

private lemma mixCondMeasure_mem_condHyp {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} {k : ℕ} {w : Fin k → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) {x : Fin k → X} (hx : Function.Injective x)
    (hmean_S : (∑ i, w i • Phi (x i)) ∈ S)
    {Q : Fin k → Measure (ℕ → X)} (hQ : ∀ i, Q i ∈ condHyp Phi S) :
    mixCondMeasure w x Q ∈ condHyp Phi S := by
  have hQ_prob : ∀ i, IsProbabilityMeasure (Q i) := fun i ↦ (mem_condHyp_iff.mp (hQ i)).1
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hμ_prob : IsProbabilityMeasure (mixCondMeasure w x Q) :=
    ⟨by rw [mixCondMeasure_univ w hw_nonneg x Q hQ_prob, hw_sum, ENNReal.ofReal_one]⟩
  let μ := mixCondMeasure w x Q
  let ν : Fin k → Measure (ℕ → X) := fun i ↦ (Q i).map (seqCons (x i))
  refine mem_condHyp_iff.mpr ⟨hμ_prob, fun t ↦ ?_⟩
  cases t with
  | zero =>
    have hm0 : Measurable (fun ω : ℕ → X ↦ Phi (ω 0)) := hPhi.comp (measurable_pi_apply (0 : ℕ))
    have hmap_int : ∀ i : Fin k, Integrable (fun ω ↦ Phi (ω 0)) (ν i) := fun i ↦ by
      have := hQ_prob i
      refine (integrable_map_measure hm0.aestronglyMeasurable
        (measurable_seqCons_const (x i)).aemeasurable).mpr ?_
      rw [show (fun ω : ℕ → X ↦ Phi (ω 0)) ∘ seqCons (x i) = fun _ ↦ Phi (x i) from
        by ext η; simp]; exact integrable_const (μ := Q i) (Phi (x i))
    have hmean0 : ∫ ω, Phi (ω 0) ∂μ = ∑ i, w i • Phi (x i) := by
      dsimp only [μ, mixCondMeasure]; rw [integral_finSum_measure w hw_nonneg ν hmap_int]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; have := hQ_prob i
      rw [integral_map (measurable_seqCons_const (x i)).aemeasurable hm0.aestronglyMeasurable]
      simp [integral_const, measureReal_def]
    exact ⟨integrable_finSum_measure w ν hmap_int, Eventually.of_forall fun ω ↦ by
      rw [seqFiltration_zero, condExp_bot']; simpa [measureReal_def] using hmean0.symm ▸ hmean_S⟩
  | succ s =>
    have hQs_int : ∀ i, Integrable (fun η ↦ Phi (η s)) (Q i) := fun i ↦
      ((mem_condHyp_iff.mp (hQ i)).2 s).1
    have hQs_ae : ∀ i, ∀ᵐ η ∂(Q i), (Q i)[fun η' ↦ Phi (η' s) | seqFiltration X s] η ∈ S :=
      fun i ↦ ((mem_condHyp_iff.mp (hQ i)).2 s).2
    have hms1 : Measurable (fun ω : ℕ → X ↦ Phi (ω (s + 1))) :=
      hPhi.comp (measurable_pi_apply (s + 1))
    have hmap_int : ∀ i, Integrable (fun ω ↦ Phi (ω (s + 1))) (ν i) := fun i ↦ by
      refine (integrable_map_measure hms1.aestronglyMeasurable
        (measurable_seqCons_const (x i)).aemeasurable).mpr ?_
      rw [show (fun ω : ℕ → X ↦ Phi (ω (s + 1))) ∘ seqCons (x i) = fun η ↦ Phi (η s) from
        by ext η; simp]; exact hQs_int i
    refine ⟨integrable_finSum_measure w ν hmap_int, ?_⟩
    let hce : Fin k → (ℕ → X) → (Fin m → ℝ) := fun i ↦
      (Q i)[fun η' ↦ Phi (η' s) | seqFiltration X s]
    let atom : Fin k → Set (ℕ → X) := fun i ↦ {ω | ω 0 = x i}
    have hatom_filt : ∀ i, MeasurableSet[seqFiltration X (s + 1)] (atom i) := fun i ↦ by
      refine (seqFiltration X).mono (Nat.succ_pos s) _ ?_; rw [seqFiltration_apply]
      exact ⟨{y : Fin 1 → X | y 0 = x i},
        (measurableSet_singleton (x i)).preimage (measurable_pi_apply 0),
        by ext ω; simp [atom, seqPrefix_apply]⟩
    let g : (ℕ → X) → (Fin m → ℝ) := fun ω ↦
      ∑ i : Fin k, (atom i).indicator (fun ω' ↦ hce i (seqTail 1 ω')) ω
    have hg_sm : StronglyMeasurable[seqFiltration X (s + 1)] g := by
      rw [show g = ∑ i : Fin k, (atom i).indicator (fun ω' ↦ hce i (seqTail 1 ω')) from
        by ext ω; simp [g]]
      exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        (stronglyMeasurable_condExp.comp_measurable
          (measurable_seqTail_filtration s)).indicator (hatom_filt i)
    have hg_comp_eq : ∀ j (η : ℕ → X), g (seqCons (x j) η) = hce j η := fun j η ↦ by
      dsimp only [g]; rw [Finset.sum_eq_single j]
      · simp [Set.indicator_of_mem (show seqCons (x j) η ∈ atom j by simp [atom])]
      · intro i _ hij
        exact Set.indicator_of_notMem (fun hm ↦
          hij (hx ((by simpa [atom] using hm) : x j = x i).symm)) _
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    have hg_map_int : ∀ i, Integrable g (ν i) := fun i ↦ by
      refine (integrable_map_measure
        (hg_sm.mono ((seqFiltration X).le (s + 1))).aestronglyMeasurable
        (measurable_seqCons_const (x i)).aemeasurable).mpr ?_
      rw [show g ∘ seqCons (x i) = hce i from funext (hg_comp_eq i)]; exact integrable_condExp
    have hg_eq : g =ᵐ[μ] μ[fun ω' ↦ Phi (ω' (s + 1)) | seqFiltration X (s + 1)] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq ((seqFiltration X).le (s + 1))
        (integrable_finSum_measure w ν hmap_int)
        (fun _ _ _ ↦ (integrable_finSum_measure w ν hg_map_int).integrableOn)
        (fun A hA _ ↦ ?_) hg_sm.aestronglyMeasurable
      have hA_meas : MeasurableSet A := (seqFiltration X).le (s + 1) A hA
      rw [show ∫ ω in A, g ω ∂μ = ∑ i : Fin k, w i • ∫ ω in A, g ω ∂(ν i) from by
          simp_rw [← integral_indicator hA_meas]
          exact integral_finSum_measure w hw_nonneg ν fun i ↦ (hg_map_int i).indicator hA_meas,
        show ∫ ω in A, Phi (ω (s + 1)) ∂μ =
            ∑ i : Fin k, w i • ∫ ω in A, Phi (ω (s + 1)) ∂(ν i) from by
          simp_rw [← integral_indicator hA_meas]
          exact integral_finSum_measure w hw_nonneg ν fun i ↦ (hmap_int i).indicator hA_meas]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i • ·) ?_
      have hAi_filt := measurableSet_preimage_seqCons_filtration hA (x i)
      rw [setIntegral_map hA_meas (hg_sm.mono ((seqFiltration X).le (s + 1))).aestronglyMeasurable
          (measurable_seqCons_const (x i)).aemeasurable,
        setIntegral_map hA_meas hms1.aestronglyMeasurable
          (measurable_seqCons_const (x i)).aemeasurable,
        show (fun η ↦ g (seqCons (x i) η)) = hce i from funext (hg_comp_eq i),
        show (fun η ↦ Phi ((seqCons (x i) η) (s + 1))) = fun η ↦ Phi (η s) from by ext η; simp]
      exact setIntegral_condExp ((seqFiltration X).le s) (hQs_int i) hAi_filt
    have h_ae_g : ∀ᵐ ω ∂μ, g ω ∈ S := by
      refine ae_finSum_measure w ν fun i ↦ ?_
      obtain ⟨N, hsub, hN_meas, hN_zero⟩ :=
        exists_measurable_superset_of_null (ae_iff.mp (hQs_ae i))
      let N' : Set (ℕ → X) := (atom i)ᶜ ∪ (seqTail 1) ⁻¹' N
      have hN'_meas : MeasurableSet N' :=
        ((seqFiltration X).le (s + 1) _ (hatom_filt i)).compl.union
          (hN_meas.preimage (measurable_seqTail 1))
      have hN'_zero : ν i N' = 0 := by
        rw [Measure.map_apply (measurable_seqCons_const (x i)) hN'_meas]
        rwa [show (seqCons (x i)) ⁻¹' N' = N from by ext η; simp [N', atom]]
      have hsub' : {ω : ℕ → X | g ω ∉ S} ⊆ N' := fun ω hω ↦ by
        by_cases hmem : ω ∈ atom i
        · right
          have hgω : g ω = hce i (seqTail 1 ω) := by
            conv_lhs => rw [← seqCons_head_tail ω, show ω 0 = x i from hmem]
            exact hg_comp_eq i (seqTail 1 ω)
          exact hsub (show seqTail 1 ω ∈ _ from by change hce i (seqTail 1 ω) ∉ S; rwa [← hgω])
        · exact Or.inl hmem
      exact ae_iff.mpr (measure_mono_null hsub' hN'_zero)
    exact h_ae_g.mp (hg_eq.mono fun ω hω hgS ↦ hω ▸ hgS)

private lemma lintegral_evalProcessAt_branchStop_mix {X : Type*} [MeasurableSpace X]
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} (hE : IsNonnegProcess E)
    {k : ℕ} (w : Fin k → ℝ) {x : Fin k → X} (hx : Function.Injective x)
    (Q : Fin k → Measure (ℕ → X))
    {τ : Fin k → (ℕ → X) → WithTop ℕ} (hτ : ∀ i, IsBoundedStoppingTime (τ i))
    [MeasurableSingletonClass X] :
    ∫⁻ ω, evalProcessAt E (branchStop x τ) ω ∂mixCondMeasure w x Q =
      ∑ i : Fin k, ENNReal.ofReal (w i) *
        ∫⁻ η, evalProcessAt (shiftProcess E (fun _ : Fin 1 ↦ x i)) (τ i) η ∂(Q i) := by
  have heval_meas : Measurable (evalProcessAt E (branchStop x τ)) :=
    measurable_evalProcessAt hE
      (isBoundedStoppingTime_iff.mp (isBoundedStoppingTime_branchStop hx hτ)).1
  dsimp only [mixCondMeasure]; rw [lintegral_finSum_measure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_map heval_meas (measurable_seqCons_const (x i))]
  congr 1; exact lintegral_congr fun η ↦ evalProcessAt_branchStop_seqCons hx τ i η

end BranchingAndMixtures

/-! ### One-Step Affine Domination (`lemma:dom`) -/

section OneStepDomination

private lemma sum_fiber_eq {X M : Type*} [DecidableEq X] [AddCommMonoid M] {k : ℕ}
    (x₀ : Fin k → X) (f : Fin k → M) :
    let s := Finset.univ.image x₀; let e := s.equivFin.symm
    ∑ i : Fin s.card, ∑ j ∈ Finset.univ.filter (fun j ↦ x₀ j = (e i).1), f j =
      ∑ j : Fin k, f j := by
  intro s e
  rw [Fintype.sum_equiv e (fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ x₀ j = (e i).1), f j)
      (fun a : s ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ x₀ j = a.1), f j) (fun _ ↦ rfl),
    Finset.sum_coe_sort s (fun a ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ x₀ j = a), f j),
    Finset.sum_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_image_of_mem x₀ (Finset.mem_univ j)) f]

private lemma ofReal_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add_right ih _)

private lemma dotProduct_snoc {m : ℕ} (v : Fin (m + 1) → ℝ) (y : Fin m → ℝ) (r : ℝ) :
    v ⬝ᵥ Fin.snoc y r = (Fin.init v) ⬝ᵥ y + v (Fin.last m) * r := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_def]

private lemma eq_zero_of_dotProduct_self_eq_zero {m : ℕ} {a : Fin m → ℝ}
    (ha : a ⬝ᵥ a = 0) : a = 0 := by
  ext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp
    ha i (Finset.mem_univ i))

/-- **One-step domination lemma** (`lemma:dom`): when `ℋ_{Φ, S}` is nonempty and `𝒳_{Φ, S} = X`,
any sequential e-process `E` for `ℋ_{Φ, S}^∞` is dominated at level `1` by a single-step affine
e-variable `e_λ` with `λ ∈ Λ_{Φ, S}`. -/
theorem exists_affineParam_dominates_one
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty)
    (heff : effDomain Phi S = Set.univ)
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} (hE : IsSeqEProcess (condHyp Phi S) E) :
    ∃ lam ∈ affineParamSet Phi S, DominatesAtLevel Phi S E (fun _ _ ↦ lam) 1 := by
  classical
  obtain ⟨P₀, hP₀⟩ := hne
  have hne' : (singleHyp Phi S).Nonempty := ⟨P₀, hP₀⟩
  obtain ⟨hP₀_prob, hP₀_int, hP₀_S⟩ := mem_singleHyp_iff.mp hP₀
  obtain ⟨x_any⟩ := nonempty_of_isProbabilityMeasure P₀
  obtain ⟨Q_any, hQ_any⟩ := condHyp_nonempty_of_singleHyp hPhi hne'
  let C : Set (Fin m → ℝ) := convexHull ℝ (Set.range Phi)
  let y₀ : Fin m → ℝ := ∫ x, Phi x ∂P₀
  have hy₀_C : y₀ ∈ C := integral_mem_convexHull_range hPhi hP₀_int
  have hy₀_aff : y₀ ∈ (affineSpan ℝ C : Set (Fin m → ℝ)) := subset_affineSpan ℝ C hy₀_C
  let U : Set ((Fin m → ℝ) × ℝ) := (S ∩ (affineSpan ℝ C : Set (Fin m → ℝ))) ×ˢ Set.Ioi 1
  let V : Set ((Fin m → ℝ) × ℝ) := {p | ∃ (x : X) (Q : Measure (ℕ → X))
    (τ : (ℕ → X) → WithTop ℕ), Q ∈ condHyp Phi S ∧ IsBoundedStoppingTime τ ∧ p.1 = Phi x ∧
      ENNReal.ofReal p.2 ≤ ∫⁻ ω, evalProcessAt (shiftProcess E (fun _ : Fin 1 ↦ x)) τ ω ∂Q}
  let K : Set ((Fin m → ℝ) × ℝ) := convexHull ℝ V
  have hU_conv : Convex ℝ U := (hS.inter (affineSpan ℝ C).convex).prod (convex_Ioi 1)
  have hU_ne : U.Nonempty := ⟨(y₀, 2), ⟨hP₀_S, hy₀_aff⟩, by simp⟩
  have hV_mem_zero : ∀ x : X, (Phi x, (0 : ℝ)) ∈ V := fun x ↦
    ⟨x, Q_any, fun _ ↦ (0 : WithTop ℕ), hQ_any, isBoundedStoppingTime_const 0, rfl, by simp⟩
  have hV_down : ∀ y r₁ r₂, (y, r₁) ∈ V → r₂ ≤ r₁ → (y, r₂) ∈ V := by
    rintro y r₁ r₂ ⟨x, Q, τ, hQ, hτ, hy, hr₁⟩ hr₂
    exact ⟨x, Q, τ, hQ, hτ, hy, (ENNReal.ofReal_le_ofReal hr₂).trans hr₁⟩
  have hK_disj : K ∩ U = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨y, z⟩ ⟨hyz_K, hy_U, hz_Ioi⟩
    have hz_gt : 1 < z := Set.mem_Ioi.mp hz_Ioi
    obtain ⟨k, w₀, p₀, _, _, hp₀_V, hw₀_pos, hw₀_sum, hw₀_comb⟩ :=
      Convex.mem_convexHull_fin_of_downwardClosed hV_down hyz_K
    choose x₀ Q₀ τ₀ hQ₀ hτ₀ hp₀_eq hp₀_le using fun j ↦ hp₀_V j
    let s_pts : Finset X := Finset.univ.image x₀
    let e_pts : Fin s_pts.card ≃ s_pts := s_pts.equivFin.symm
    let x : Fin s_pts.card → X := fun i ↦ (e_pts i).1
    have hx_inj : Function.Injective x := Subtype.val_injective.comp e_pts.injective
    let fiber : Fin s_pts.card → Finset (Fin k) := fun i ↦ Finset.univ.filter (fun j ↦ x₀ j = x i)
    have hfiber_ne : ∀ i, (fiber i).Nonempty := fun i ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (e_pts i).2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let w : Fin s_pts.card → ℝ := fun i ↦ ∑ j ∈ fiber i, w₀ j
    have hw_pos : ∀ i, 0 < w i := fun i ↦ Finset.sum_pos (fun j _ ↦ hw₀_pos j) (hfiber_ne i)
    have hw_sum : ∑ i, w i = 1 := (sum_fiber_eq x₀ w₀).trans hw₀_sum
    have hmean_y : ∑ i, w i • Phi (x i) = y := by
      have h_phi : ∑ j : Fin k, w₀ j • Phi (x₀ j) = y := by
        convert (by simpa [Prod.fst_sum] using congrArg Prod.fst hw₀_comb :
          ∑ j : Fin k, w₀ j • (p₀ j).1 = y) using 2 with j
        rw [hp₀_eq j]
      have h1 : ∀ i, w i • Phi (x i) = ∑ j ∈ fiber i, w₀ j • Phi (x₀ j) := fun i ↦ by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      simp_rw [h1]; exact (sum_fiber_eq x₀ (fun j ↦ w₀ j • Phi (x₀ j))).trans h_phi
    let r₀ : Fin k → ℝ := fun j ↦ (p₀ j).2
    choose j_max hj_max_mem hj_max_ge using fun i ↦ (fiber i).exists_max_image r₀ (hfiber_ne i)
    let Q : Fin s_pts.card → Measure (ℕ → X) := fun i ↦ Q₀ (j_max i)
    let τ : Fin s_pts.card → (ℕ → X) → WithTop ℕ := fun i ↦ τ₀ (j_max i)
    have hz_le : z ≤ ∑ i, w i * r₀ (j_max i) := by
      have h_snd : ∑ j : Fin k, w₀ j * r₀ j = z := by
        simpa [r₀, Prod.snd_sum, smul_eq_mul] using congrArg Prod.snd hw₀_comb
      rw [← h_snd, ← sum_fiber_eq x₀ (fun j ↦ w₀ j * r₀ j)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc ∑ j ∈ fiber i, w₀ j * r₀ j ≤ ∑ j ∈ fiber i, w₀ j * r₀ (j_max i) :=
            Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left (hj_max_ge i j hj) (hw₀_pos j).le
        _ = w i * r₀ (j_max i) := by rw [← Finset.sum_mul]
    have hE_le : ∫⁻ ω, evalProcessAt E (branchStop x τ) ω ∂mixCondMeasure w x Q ≤ 1 :=
      (isSeqEProcess_iff.mp hE).2.2 _ (mixCondMeasure_mem_condHyp hPhi hw_pos hw_sum hx_inj
        (hmean_y.symm ▸ hy_U.1) (fun i ↦ hQ₀ (j_max i)))
        (branchStop x τ) (isBoundedStoppingTime_branchStop hx_inj (fun i ↦ hτ₀ (j_max i)))
    have h_mix_eval := lintegral_evalProcessAt_branchStop_mix (isSeqEProcess_iff.mp hE).1
      w hx_inj Q (fun i ↦ hτ₀ (j_max i))
    have h_ofReal_z : ENNReal.ofReal z ≤ 1 := calc
      ENNReal.ofReal z ≤ ENNReal.ofReal (∑ i, w i * r₀ (j_max i)) :=
          ENNReal.ofReal_le_ofReal hz_le
      _ ≤ ∑ i, ENNReal.ofReal (w i * r₀ (j_max i)) := ofReal_finset_sum_le Finset.univ _
      _ = ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal (r₀ (j_max i)) :=
          Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hw_pos i).le
      _ ≤ ∑ i, ENNReal.ofReal (w i) *
          ∫⁻ η, evalProcessAt (shiftProcess E (fun _ : Fin 1 ↦ x i)) (τ i) η ∂(Q i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_; gcongr
          have hx_eq : x₀ (j_max i) = x i := (Finset.mem_filter.mp (hj_max_mem i)).2
          simpa [hx_eq, Q, τ, r₀] using hp₀_le (j_max i)
      _ = ∫⁻ ω, evalProcessAt E (branchStop x τ) ω ∂mixCondMeasure w x Q := h_mix_eval.symm
      _ ≤ 1 := hE_le
    exact absurd ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hz_gt |>.trans_le
      (by simpa using h_ofReal_z)) (lt_irrefl _)
  let e : ((Fin m → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun v ↦ (Fin.init v, v (Fin.last m))
      map_add' := fun p q ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c p ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      left_inv := fun ⟨y, r⟩ ↦ by ext <;> simp, right_inv := fun v ↦ Fin.snoc_init_self v }
  have hdisj' : Disjoint (intrinsicInterior ℝ (e '' K)) (intrinsicInterior ℝ (e '' U)) := by
    rw [Set.disjoint_left]; intro p hpK hpU
    obtain ⟨q₁, hq₁, rfl⟩ := intrinsicInterior_subset hpK
    obtain ⟨q₂, hq₂, hq_eq⟩ := intrinsicInterior_subset hpU
    have hmem : q₁ ∈ K ∩ U := ⟨hq₁, (e.injective hq_eq.symm) ▸ hq₂⟩
    rw [hK_disj] at hmem; exact hmem
  let W : Submodule ℝ (Fin (m + 1) → ℝ) :=
    { carrier := {v | Fin.init v ∈ vectorSpan ℝ C}
      zero_mem' := Submodule.zero_mem (vectorSpan ℝ C)
      add_mem' := fun hu hv ↦ Submodule.add_mem (vectorSpan ℝ C) hu hv
      smul_mem' := fun c _ hv ↦ Submodule.smul_mem (vectorSpan ℝ C) c hv }
  let p₀' : Fin (m + 1) → ℝ := e (y₀, 0)
  have hK_sub_C : K ⊆ C ×ˢ Set.univ := convexHull_min
    (by rintro ⟨y, r⟩ ⟨x, _, _, _, _, rfl, _⟩; exact ⟨subset_convexHull ℝ _ ⟨x, rfl⟩, trivial⟩)
    ((convex_convexHull ℝ (Set.range Phi)).prod convex_univ)
  have hK'_W : ∀ p' ∈ e '' K, p' - p₀' ∈ W := by
    rintro _ ⟨⟨y, r⟩, hyK, rfl⟩
    change Fin.init (e (y, r) - e (y₀, 0)) ∈ vectorSpan ℝ C
    rw [show Fin.init (e (y, r) - e (y₀, 0)) = y - y₀ from by ext i; simp [e, Fin.init_def]]
    exact vsub_mem_vectorSpan ℝ (hK_sub_C hyK).1 hy₀_C
  have hU'_W : ∀ p' ∈ e '' U, p' - p₀' ∈ W := by
    rintro _ ⟨⟨y', r'⟩, ⟨⟨_, hy'_aff⟩, _⟩, rfl⟩
    change Fin.init (e (y', r') - e (y₀, 0)) ∈ vectorSpan ℝ C
    rw [show Fin.init (e (y', r') - e (y₀, 0)) = y' - y₀ from by ext i; simp [e, Fin.init_def],
      ← direction_affineSpan ℝ C]
    exact AffineSubspace.vsub_mem_direction hy'_aff hy₀_aff
  obtain ⟨v, c, hv_W, hv_ne, hv_K', hv_U', _⟩ :=
    Convex.exists_pi_dotProduct_properlySep ((convex_convexHull ℝ V).linear_image e.toLinearMap)
      (hU_conv.linear_image e.toLinearMap)
      (Set.Nonempty.image e ⟨(Phi x_any, 0), subset_convexHull ℝ V (hV_mem_zero x_any)⟩)
      (hU_ne.image e) hdisj' p₀' W hK'_W hU'_W
  let a : Fin m → ℝ := Fin.init v; let b : ℝ := v (Fin.last m)
  have h_sep_K : ∀ y r, (y, r) ∈ K → a ⬝ᵥ y + b * r ≤ c := fun y r hyK ↦ by
    simpa [e, dotProduct_snoc, a, b] using hv_K' (e (y, r)) ⟨(y, r), hyK, rfl⟩
  have h_sep_U : ∀ y' r', (y', r') ∈ U → c ≤ a ⬝ᵥ y' + b * r' := fun y' r' hy'U ↦ by
    simpa [e, dotProduct_snoc, a, b] using hv_U' (e (y', r')) ⟨(y', r'), hy'U, rfl⟩
  have hb_nonneg : 0 ≤ b := by
    by_contra! hb_neg; let z' : ℝ := max 2 ((c - a ⬝ᵥ y₀ - 1) / b)
    have hle := h_sep_U y₀ z' ⟨⟨hP₀_S, hy₀_aff⟩,
      Set.mem_Ioi.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))⟩
    have hbz : b * z' ≤ b * ((c - a ⬝ᵥ y₀ - 1) / b) :=
      mul_le_mul_of_nonpos_left (le_max_right _ _) hb_neg.le
    rw [mul_div_cancel₀ _ hb_neg.ne] at hbz; linarith
  have hb_pos : 0 < b := by
    refine hb_nonneg.lt_of_ne' fun hb0 ↦ ?_
    have ha_ne : a ≠ 0 := fun ha0 ↦ hv_ne (by
      ext i; exact Fin.lastCases hb0 (fun j ↦ congrFun ha0 j) i)
    obtain ⟨y_star, hy_star_S, hy_star_int⟩ :=
      effDomain_eq_univ_imp_inter_intrinsicInterior_nonempty hPhi hS hne' heff
    have hy_star_C : y_star ∈ C := intrinsicInterior_subset hy_star_int
    have hc_le : c ≤ a ⬝ᵥ y_star := by
      simpa [hb0] using h_sep_U y_star 2 ⟨⟨hy_star_S, subset_affineSpan ℝ C hy_star_C⟩, by simp⟩
    have hC_le : ∀ y ∈ C, a ⬝ᵥ y ≤ a ⬝ᵥ y_star := by
      have hconv_hs : Convex ℝ {y : Fin m → ℝ | a ⬝ᵥ y ≤ c} := fun y₁ hy₁ y₂ hy₂ t₁ t₂ _ _ hs ↦ by
        simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hy₁ hy₂ ⊢
        calc t₁ * (a ⬝ᵥ y₁) + t₂ * (a ⬝ᵥ y₂) ≤ t₁ * c + t₂ * c := by gcongr
          _ = c := by rw [← add_mul, hs, one_mul]
      refine fun y hyC ↦ (convexHull_min ?_ hconv_hs hyC).trans hc_le
      rintro _ ⟨x, rfl⟩
      simpa [hb0] using h_sep_K (Phi x) 0 (subset_convexHull ℝ V (hV_mem_zero x))
    have hC_eq : ∀ y ∈ C, a ⬝ᵥ y = a ⬝ᵥ y_star := fun y hyC ↦ by
      refine le_antisymm (hC_le y hyC) ?_
      have hdir : y_star - y ∈ (affineSpan ℝ C).direction := by
        rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hy_star_C hyC
      obtain ⟨ε, hεC, hεpos⟩ := ((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior
        hy_star_int hdir).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi 0))).exists
      have hle := hC_le (y_star + ε • (y_star - y)) hεC
      replace hεpos : 0 < ε := mem_Ioi.mp hεpos
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul] at hle; nlinarith
    have ha_dot : a ⬝ᵥ a = 0 := by
      have hmem : a ∈ vectorSpan ℝ C := hv_W
      rw [vectorSpan_def] at hmem
      refine Submodule.span_induction (p := fun u _ ↦ a ⬝ᵥ u = 0) (fun _ h ↦ by
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := h
        simp [vsub_eq_sub, dotProduct_sub, hC_eq y₁ hy₁, hC_eq y₂ hy₂])
        (by simp) (fun _ _ _ _ hu hv ↦ by simp [dotProduct_add, hu, hv])
        (fun c _ _ hu ↦ by simp [dotProduct_smul, hu]) hmem
    exact ha_ne (eq_zero_of_dotProduct_self_eq_zero ha_dot)
  let lam : Fin m → ℝ := (-b⁻¹) • a
  have ha_eq : a = (-b) • lam := by
    dsimp only [lam]; rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hb_pos.ne', one_smul]
  have hK_bound : ∀ y r, (y, r) ∈ K → r - lam ⬝ᵥ y ≤ c / b := fun y r hyK ↦ by
    have h := h_sep_K y r hyK; rw [ha_eq, smul_dotProduct, smul_eq_mul] at h
    exact (le_div_iff₀ hb_pos).mpr (by linarith)
  have hU_bound : ∀ y' ∈ S ∩ (affineSpan ℝ C : Set (Fin m → ℝ)), lam ⬝ᵥ y' ≤ 1 - c / b := by
    intro y' hy'; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := h_sep_U y' (1 + ε) ⟨hy', Set.mem_Ioi.mpr (by linarith)⟩
    rw [ha_eq, smul_dotProduct, smul_eq_mul] at h
    have hmul : b * (lam ⬝ᵥ y') ≤ b * (1 - c / b + ε) := by
      rw [mul_add, mul_sub, mul_div_cancel₀ _ hb_pos.ne']; linarith
    exact le_of_mul_le_mul_left hmul hb_pos
  have hsup_le : supportFun Phi S lam ≤ ((1 - c / b : ℝ) : EReal) := by
    rw [supportFun_apply, heff, Set.image_univ, ← affineSpan_convexHull (Set.range Phi)]
    exact iSup₂_le fun y' hy' ↦ EReal.coe_le_coe_iff.mpr (hU_bound y' hy')
  have hsup_ne_top : supportFun Phi S lam ≠ ⊤ := fun ht ↦ by
    rw [ht] at hsup_le; exact EReal.coe_ne_top _ (top_le_iff.mp hsup_le)
  have hsup_ne_bot : supportFun Phi S lam ≠ ⊥ := by
    have hle : ((lam ⬝ᵥ y₀ : ℝ) : EReal) ≤ supportFun Phi S lam := by
      rw [supportFun_apply, heff, Set.image_univ, ← affineSpan_convexHull (Set.range Phi)]
      exact le_biSup (fun y ↦ ((lam ⬝ᵥ y : ℝ) : EReal)) ⟨hP₀_S, hy₀_aff⟩
    intro hb; rw [hb] at hle; exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
  let σ : ℝ := (supportFun Phi S lam).toReal
  have hσ_le : σ ≤ 1 - c / b := EReal.coe_le_coe_iff.mp
    (by rwa [EReal.coe_toReal hsup_ne_top hsup_ne_bot])
  have hlam_mem : lam ∈ affineParamSet Phi S := mem_affineParamSet_iff.mpr fun x _ ↦ by
    have h0 := hK_bound (Phi x) 0 (subset_convexHull ℝ V (hV_mem_zero x))
    exact hsup_le.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  refine ⟨lam, hlam_mem, dominatesAtLevel_iff.mpr
    ⟨fun _ _ ↦ ⟨measurable_const, fun _ _ ↦ hlam_mem⟩, fun t ht1 ht2 x Q hQ τ hτ ↦ ?_⟩⟩
  obtain rfl : t = 1 := by omega
  let x₀ : X := x 0
  have hx_eq : x = fun _ : Fin 1 ↦ x₀ := by ext i; rw [Fin.eq_zero i]
  have hx₀_eff : x₀ ∈ effDomain Phi S := by simp [heff]
  let I : ℝ≥0∞ := ∫⁻ η, evalProcessAt (shiftProcess E x) τ η ∂Q
  have hI_lt : I < ⊤ := by
    dsimp only [I]; rw [hx_eq]
    exact lintegral_shift_lt_top_of_mem_effDomain hPhi hE hx₀_eff hQ hτ
  have hI_eq : ENNReal.ofReal I.toReal = I := ENNReal.ofReal_toReal hI_lt.ne
  have hI_real_le := hK_bound (Phi x₀) I.toReal
    (subset_convexHull ℝ V ⟨x₀, Q, τ, hQ, hτ, rfl, by rw [hI_eq, ← hx_eq]⟩)
  have h_val_eq : seqAffineProcess Phi S (fun _ _ ↦ lam) 1 x =
      ENNReal.ofReal (1 + lam ⬝ᵥ Phi x₀ - σ) := by
    rw [seqAffineProcess_succ]
    simp only [show (fun i : Fin 0 ↦ x i.castSucc) ∈ seqDom (effDomain Phi S) 0 by simp,
      ↓reduceIte, seqAffineProcess_zero, mulTop_one_left, Fin.last_zero]
    exact singleAffineEVar_of_mem_of_ne hx₀_eff hsup_ne_bot hsup_ne_top
  change I ≤ seqAffineProcess Phi S (fun _ _ ↦ lam) 1 x
  rw [h_val_eq, ← hI_eq]; exact ENNReal.ofReal_le_ofReal (by linarith)

end OneStepDomination

end Papers.arxiv_2606_06769
