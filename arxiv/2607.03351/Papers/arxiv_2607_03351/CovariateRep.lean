module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03351.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Efficient Covariate Representations

Formalizes Section 3 and Appendix A.1 of *Outcome-adapted Automatic Debiased Machine
Learning* (`arXiv:2607.03351v1`), using only standard Lean axioms.

## Main declarations

- `IsPermissibleRep`, `IsPermissibleMap`: permissible representations
  $Z = h(X)$ with reduced operator $M_h(\eta) \circ h = M(\eta \circ h)$.
- `pushMeasure`, `pushModel`, `gammaRep`, `alphaRep`, `repFunctional`, `asymptoticVarRep`:
  pushforward model, reduced regression $\gamma_{h,P}$, reduced Riesz representer $\alpha_{h,P}$,
  functional $\psi_h(P)$, and asymptotic variance $V_{h,P}$.
- `prop_rep_functional_operator`, `prop_rep_functional_rieszRep`, `prop_rep_functional_eq`:
  Proposition 2.
- `thm_delete_overadjust`: Theorem 1, proving
  $V_P - V_{h,P} = \mathbb{E}_P[\mathrm{Var}_P(\alpha_P(X) \mid Z)\mathrm{Var}_P(Y \mid Z)] \ge 0$.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2607_03351

section PermissibleRep

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- Permissible covariate representation: `h : 𝒳 → 𝒵` is measurable,
`Mh` preserves measurability, and `Mh η (h x) = M (η ∘ h) x` for all measurable `η : 𝒵 → ℝ`
and `x : 𝒳`. -/
def IsPermissibleRep (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (h : 𝒳 → 𝒵)
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) : Prop :=
  Measurable h ∧ (∀ η : 𝒵 → ℝ, Measurable η → Measurable (Mh η)) ∧
    ∀ η : 𝒵 → ℝ, Measurable η → ∀ x : 𝒳, Mh η (h x) = M (η ∘ h) x

theorem isPermissibleRep_def (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (h : 𝒳 → 𝒵) (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) :
    IsPermissibleRep M h Mh = (Measurable h ∧ (∀ η : 𝒵 → ℝ, Measurable η → Measurable (Mh η)) ∧
      ∀ η : 𝒵 → ℝ, Measurable η → ∀ x : 𝒳, Mh η (h x) = M (η ∘ h) x) := by rfl

@[simp, grind =]
theorem isPermissibleRep_iff {M : (𝒳 → ℝ) → (𝒳 → ℝ)} {h : 𝒳 → 𝒵} {Mh : (𝒵 → ℝ) → (𝒵 → ℝ)} :
    IsPermissibleRep M h Mh ↔ Measurable h ∧ (∀ η : 𝒵 → ℝ, Measurable η → Measurable (Mh η)) ∧
      ∀ η : 𝒵 → ℝ, Measurable η → ∀ x : 𝒳, Mh η (h x) = M (η ∘ h) x := by rfl

theorem IsPermissibleRep.measurable_h {M : (𝒳 → ℝ) → (𝒳 → ℝ)} {h : 𝒳 → 𝒵}
    {Mh : (𝒵 → ℝ) → (𝒵 → ℝ)} (hr : IsPermissibleRep M h Mh) : Measurable h := hr.1

theorem IsPermissibleRep.measurable_map {M : (𝒳 → ℝ) → (𝒳 → ℝ)} {h : 𝒳 → 𝒵}
    {Mh : (𝒵 → ℝ) → (𝒵 → ℝ)} (hr : IsPermissibleRep M h Mh) {η : 𝒵 → ℝ}
    (hη : Measurable η) : Measurable (Mh η) := hr.2.1 η hη

theorem IsPermissibleRep.comp_apply {M : (𝒳 → ℝ) → (𝒳 → ℝ)} {h : 𝒳 → 𝒵}
    {Mh : (𝒵 → ℝ) → (𝒵 → ℝ)} (hr : IsPermissibleRep M h Mh) {η : 𝒵 → ℝ}
    (hη : Measurable η) (x : 𝒳) : Mh η (h x) = M (η ∘ h) x := hr.2.2 η hη x

/-- A covariate map `h : 𝒳 → 𝒵` is permissible for `M` if there exists a reduced operator `Mh`
satisfying `IsPermissibleRep M h Mh`. -/
def IsPermissibleMap (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (h : 𝒳 → 𝒵) : Prop := ∃ Mh, IsPermissibleRep M h Mh

theorem isPermissibleMap_def (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (h : 𝒳 → 𝒵) :
    IsPermissibleMap M h = ∃ Mh, IsPermissibleRep M h Mh := by rfl

theorem isPermissibleMap_iff {M : (𝒳 → ℝ) → (𝒳 → ℝ)} {h : 𝒳 → 𝒵} :
    IsPermissibleMap M h ↔ ∃ Mh, IsPermissibleRep M h Mh := by rfl

end PermissibleRep

private abbrev mFst (𝒳 : Type*) [MeasurableSpace 𝒳] : MeasurableSpace (𝒳 × ℝ) :=
  ‹MeasurableSpace 𝒳›.comap Prod.fst

section PushforwardModel

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- Pushforward joint law of `(h X, Y)` under `P : Measure (𝒳 × ℝ)`. -/
def pushMeasure (h : 𝒳 → 𝒵) (P : Measure (𝒳 × ℝ)) : Measure (𝒵 × ℝ) := P.map (Prod.map h id)

theorem pushMeasure_def (h : 𝒳 → 𝒵) (P : Measure (𝒳 × ℝ)) :
    pushMeasure h P = P.map (Prod.map h id) := by rfl

instance instIsFiniteMeasurePushMeasure (h : 𝒳 → 𝒵) (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P] :
    IsFiniteMeasure (pushMeasure h P) := Measure.isFiniteMeasure_map P (Prod.map h id)

instance instIsProbabilityMeasurePushMeasure (h : 𝒳 → 𝒵) (P : Measure (𝒳 × ℝ))
    [IsProbabilityMeasure P] : IsProbabilityMeasure (pushMeasure h P) := by
  rw [pushMeasure_def]; infer_instance

theorem isProbabilityMeasure_pushMeasure {h : 𝒳 → 𝒵} (_ : Measurable h)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] :
    IsProbabilityMeasure (pushMeasure h P) := inferInstance

theorem marginalX_pushMeasure {h : 𝒳 → 𝒵} (hh : Measurable h) (P : Measure (𝒳 × ℝ)) :
    marginalX (pushMeasure h P) = (marginalX P).map h := by
  rw [marginalX_def, pushMeasure_def, marginalX_def,
    Measure.map_map measurable_fst (hh.prodMap measurable_id),
    Measure.map_map hh measurable_fst]; rfl

theorem memLp_snd_pushMeasure {h : 𝒳 → 𝒵} (hh : Measurable h) {P : Measure (𝒳 × ℝ)}
    (hY : MemLp Prod.snd 2 P) : MemLp Prod.snd 2 (pushMeasure h P) :=
  (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
    (hh.prodMap measurable_id).aemeasurable).mpr hY

theorem pushMeasure_mem_l2OutcomeModel {h : 𝒳 → 𝒵} (hh : Measurable h)
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ l2OutcomeModel 𝒳) : pushMeasure h P ∈ l2OutcomeModel 𝒵 := by
  have : IsProbabilityMeasure P := hP.1; exact ⟨inferInstance, memLp_snd_pushMeasure hh hP.2⟩

theorem integral_pushMeasure {h : 𝒳 → 𝒵} (hh : Measurable h) {P : Measure (𝒳 × ℝ)}
    {f : 𝒵 × ℝ → ℝ} (hf : AEStronglyMeasurable f (pushMeasure h P)) :
    ∫ q : 𝒵 × ℝ, f q ∂(pushMeasure h P) = ∫ p : 𝒳 × ℝ, f (h p.1, p.2) ∂P := by
  rw [pushMeasure_def, integral_map (hh.prodMap measurable_id).aemeasurable hf]; rfl

theorem integral_pushMeasure_fst {h : 𝒳 → 𝒵} (hh : Measurable h) {P : Measure (𝒳 × ℝ)}
    {f : 𝒵 → ℝ} (hf : Measurable f) :
    ∫ q : 𝒵 × ℝ, f q.1 ∂(pushMeasure h P) = ∫ p : 𝒳 × ℝ, f (h p.1) ∂P :=
  integral_pushMeasure hh (f := fun q : 𝒵 × ℝ ↦ f q.1) (hf.comp measurable_fst).aestronglyMeasurable

theorem integral_marginalX_pushMeasure {h : 𝒳 → 𝒵} (hh : Measurable h) (P : Measure (𝒳 × ℝ))
    {η : 𝒵 → ℝ} (hη : AEStronglyMeasurable η (marginalX (pushMeasure h P))) :
    ∫ z : 𝒵, η z ∂(marginalX (pushMeasure h P)) = ∫ x : 𝒳, η (h x) ∂(marginalX P) := by
  rw [marginalX_pushMeasure hh P] at hη ⊢; exact integral_map hh.aemeasurable hη

theorem memLp_marginalX_pushMeasure_iff {h : 𝒳 → 𝒵} (hh : Measurable h)
    {P : Measure (𝒳 × ℝ)} {η : 𝒵 → ℝ} {p : ℝ≥0∞}
    (hη : AEStronglyMeasurable η (marginalX (pushMeasure h P))) :
    MemLp η p (marginalX (pushMeasure h P)) ↔ MemLp (η ∘ h) p (marginalX P) := by
  rw [marginalX_pushMeasure hh P] at hη ⊢; exact memLp_map_measure_iff hη hh.aemeasurable

private lemma memLp_comp_fst {P : Measure (𝒳 × ℝ)} {f : 𝒳 → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 (marginalX P)) : MemLp (fun p : 𝒳 × ℝ ↦ f p.1) 2 P :=
  (memLp_map_measure_iff hfm.aestronglyMeasurable measurable_fst.aemeasurable).mp
    (by rwa [← marginalX_def])

/-- Pushforward statistical model $\{P_{(h(X), Y)} : P \in \mathcal{P}\}$. -/
def pushModel (h : 𝒳 → 𝒵) (calP : Set (Measure (𝒳 × ℝ))) : Set (Measure (𝒵 × ℝ)) :=
  pushMeasure h '' calP

theorem pushModel_def (h : 𝒳 → 𝒵) (calP : Set (Measure (𝒳 × ℝ))) :
    pushModel h calP = pushMeasure h '' calP := by rfl

@[simp, grind =]
theorem mem_pushModel_iff {h : 𝒳 → 𝒵} {calP : Set (Measure (𝒳 × ℝ))} {Q : Measure (𝒵 × ℝ)} :
    Q ∈ pushModel h calP ↔ ∃ P ∈ calP, pushMeasure h P = Q := by rfl

theorem pushMeasure_mem_pushModel {h : 𝒳 → 𝒵} {calP : Set (Measure (𝒳 × ℝ))}
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) : pushMeasure h P ∈ pushModel h calP := ⟨P, hP, rfl⟩

/-- Reduced outcome regression $\gamma_{h,P}(z) = \mathbb{E}_P[Y \mid h(X) = z]$. -/
def gammaRep (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P] (h : 𝒳 → 𝒵) : 𝒵 → ℝ :=
  regressionFn (pushMeasure h P)

theorem gammaRep_def (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P] (h : 𝒳 → 𝒵) :
    gammaRep P h = regressionFn (pushMeasure h P) := by rfl

@[fun_prop]
theorem measurable_gammaRep (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P] (h : 𝒳 → 𝒵) :
    Measurable (gammaRep P h) := by rw [gammaRep_def]; exact measurable_regressionFn _

private abbrev mCov (h : 𝒳 → 𝒵) : MeasurableSpace (𝒳 × ℝ) :=
  ‹MeasurableSpace 𝒵›.comap (fun p : 𝒳 × ℝ ↦ h p.1)

private lemma mCov_le_mFst {h : 𝒳 → 𝒵} (hh : Measurable h) : mCov h ≤ mFst 𝒳 := by
  change ‹MeasurableSpace 𝒵›.comap (h ∘ Prod.fst) ≤ ‹MeasurableSpace 𝒳›.comap Prod.fst
  rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hh.comap_le

private lemma mFst_le_prod : mFst 𝒳 ≤ Prod.instMeasurableSpace := measurable_fst.comap_le

private lemma mCov_le_prod {h : 𝒳 → 𝒵} (hh : Measurable h) :
    mCov h ≤ Prod.instMeasurableSpace := (mCov_le_mFst hh).trans mFst_le_prod

private lemma condExp_comap_ae_eq_regressionFn {P : Measure (𝒳 × ℝ)} [IsFiniteMeasure P]
    {h : 𝒳 → 𝒵} (hh : Measurable h) {f : 𝒳 × ℝ → ℝ} (hfm : Measurable f)
    (hf_int : Integrable f P) : P[f | mCov h] =ᵐ[P]
      fun p : 𝒳 × ℝ ↦ regressionFn (P.map (fun p : 𝒳 × ℝ ↦ (h p.1, f p))) (h p.1) := by
  let φ : 𝒳 × ℝ → 𝒵 × ℝ := fun p ↦ (h p.1, f p)
  have hφm : Measurable φ := (hh.comp measurable_fst).prodMk hfm
  have : IsFiniteMeasure (P.map φ) := Measure.isFiniteMeasure_map P φ
  have hQ_int : Integrable Prod.snd (P.map φ) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable hφm.aemeasurable).mpr hf_int
  have hce_Q := condExp_snd_ae_eq_regressionFn (P.map φ) hQ_int
  have hg_m : Measurable (fun q : 𝒵 × ℝ ↦ regressionFn (P.map φ) q.1) :=
    (measurable_regressionFn (P.map φ)).comp measurable_fst
  have hg_P : Integrable (fun p : 𝒳 × ℝ ↦ regressionFn (P.map φ) (h p.1)) P :=
    (integrable_map_measure hg_m.aestronglyMeasurable hφm.aemeasurable).mp
      (integrable_condExp.congr hce_Q)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (mCov_le_prod hh) hf_int
    (fun _ _ _ ↦ hg_P.integrableOn) (fun s ⟨t, ht, hs⟩ _ ↦ ?_) ((measurable_regressionFn
      (P.map φ)).stronglyMeasurable.comp_measurable (comap_measurable _)).aestronglyMeasurable).symm
  subst hs
  rw [show (fun p : 𝒳 × ℝ ↦ h p.1) ⁻¹' t = φ ⁻¹' (Prod.fst ⁻¹' t) from rfl,
    ← setIntegral_map (f := fun q : 𝒵 × ℝ ↦ regressionFn (P.map φ) q.1) (measurable_fst ht)
      hg_m.aestronglyMeasurable hφm.aemeasurable,
    ← setIntegral_map (f := Prod.snd) (measurable_fst ht) measurable_snd.aestronglyMeasurable
      hφm.aemeasurable, setIntegral_congr_ae (measurable_fst ht) (hce_Q.symm.mono fun _ hx _ ↦ hx),
    setIntegral_condExp measurable_fst.comap_le hQ_int ⟨t, ht, rfl⟩]

theorem condExp_snd_ae_eq_gammaRep {P : Measure (𝒳 × ℝ)} [IsFiniteMeasure P]
    {h : 𝒳 → 𝒵} (hh : Measurable h) (hY : Integrable Prod.snd P) :
    P[Prod.snd | ‹MeasurableSpace 𝒵›.comap (fun p : 𝒳 × ℝ ↦ h p.1)] =ᵐ[P]
      fun p : 𝒳 × ℝ ↦ gammaRep P h (h p.1) := by
  simpa only [gammaRep_def, show P.map (fun p : 𝒳 × ℝ ↦ (h p.1, p.2)) = pushMeasure h P from rfl]
    using condExp_comap_ae_eq_regressionFn hh measurable_snd hY

theorem memLp_gammaRep {P : Measure (𝒳 × ℝ)} [IsFiniteMeasure P] {h : 𝒳 → 𝒵}
    (hh : Measurable h) (hY : MemLp Prod.snd 2 P) :
    MemLp (gammaRep P h) 2 (marginalX (pushMeasure h P)) :=
  memLp_regressionFn (memLp_snd_pushMeasure hh hY)

/-- Reduced Riesz representer $\alpha_{h,P}(z) = \mathbb{E}_P[\alpha_P(X) \mid h(X) = z]$. -/
def alphaRep {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [IsAutoDMLOperator calP M]
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P) (h : 𝒳 → 𝒵) :
    𝒵 → ℝ :=
  regressionFn (P.map (fun p : 𝒳 × ℝ ↦ (h p.1, rieszRep M hP hprob p.1)))

theorem alphaRep_def {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) (h : 𝒳 → 𝒵) : alphaRep M hP hprob h =
      regressionFn (P.map (fun p : 𝒳 × ℝ ↦ (h p.1, rieszRep M hP hprob p.1))) := by rfl

@[fun_prop]
theorem measurable_alphaRep {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) (h : 𝒳 → 𝒵) : Measurable (alphaRep M hP hprob h) := by
  rw [alphaRep_def]; exact measurable_regressionFn _

theorem condExp_rieszRep_ae_eq_alphaRep {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) {h : 𝒳 → 𝒵} (hh : Measurable h) :
    P[fun p : 𝒳 × ℝ ↦ rieszRep M hP hprob p.1 |
        ‹MeasurableSpace 𝒵›.comap (fun p : 𝒳 × ℝ ↦ h p.1)] =ᵐ[P]
      fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1) := by
  have hα_lp := memLp_comp_fst (measurable_rieszRep M hP hprob) (memLp_rieszRep M hP hprob)
  have h1 := condExp_comap_ae_eq_regressionFn hh (f := fun p : 𝒳 × ℝ ↦ rieszRep M hP hprob p.1)
    ((measurable_rieszRep M hP hprob).comp measurable_fst) (hα_lp.integrable one_le_two)
  filter_upwards [h1] with p hp; rw [hp, alphaRep_def]

theorem memLp_alphaRep {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) (h : 𝒳 → 𝒵) (hh : Measurable h) :
    MemLp (alphaRep M hP hprob h) 2 (marginalX (pushMeasure h P)) := by
  have hα_lp := memLp_comp_fst (measurable_rieszRep M hP hprob) (memLp_rieszRep M hP hprob)
  have hce_lp := (hα_lp.condExp one_le_two).ae_eq (condExp_rieszRep_ae_eq_alphaRep M hP hprob hh)
  refine (memLp_marginalX_pushMeasure_iff hh
    (measurable_alphaRep M hP hprob h).aestronglyMeasurable).mpr ?_
  rw [marginalX_def]
  exact (memLp_map_measure_iff ((measurable_alphaRep M hP hprob h).comp hh).aestronglyMeasurable
    measurable_fst.aemeasurable).mpr hce_lp

/-- Reduced AutoDML functional $\psi_h(P) = \mathbb{E}_P[m_h(h(X), \gamma_{h,P})]$. -/
def repFunctional (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) (P : Measure (𝒳 × ℝ))
    [IsFiniteMeasure P] : ℝ := autoDMLFunctional Mh (pushMeasure h P)

theorem repFunctional_def (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) (P : Measure (𝒳 × ℝ))
    [IsFiniteMeasure P] : repFunctional Mh h P = autoDMLFunctional Mh (pushMeasure h P) := by rfl

/-- Asymptotic variance $V_{h,P} = \mathbb{E}_P[\varphi_h(h(X), Y, \gamma_{h,P}, \alpha_{h,P},
\psi_h(P))^2]$ of the AutoDML estimator on the covariate representation $Z = h(X)$. -/
def asymptoticVarRep {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) [IsAutoDMLOperator calP M]
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P) : ℝ :=
  ∫ p : 𝒳 × ℝ, (estimatingFn Mh (gammaRep P h) (alphaRep M hP hprob h) (repFunctional Mh h P)
    (h p.1, p.2)) ^ 2 ∂P

theorem asymptoticVarRep_def {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) [IsAutoDMLOperator calP M]
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P) :
    asymptoticVarRep M Mh h hP hprob = ∫ p : 𝒳 × ℝ, (estimatingFn Mh (gammaRep P h)
      (alphaRep M hP hprob h) (repFunctional Mh h P) (h p.1, p.2)) ^ 2 ∂P := by rfl

theorem asymptoticVarRep_nonneg {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) [IsAutoDMLOperator calP M]
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P) :
    0 ≤ asymptoticVarRep M Mh h hP hprob := by
  rw [asymptoticVarRep_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

end PushforwardModel

section RepFunctionalProps

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- **Proposition 2, part 1**: if `M` is an AutoDML operator on
`calP` and `h` induces a permissible representation with `Mh`, then `Mh` is an AutoDML operator
on `pushModel h calP`. -/
theorem prop_rep_functional_operator {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) [hM : IsAutoDMLOperator calP M]
    (hrep : IsPermissibleRep M h Mh) : IsAutoDMLOperator (pushModel h calP) Mh where
  measurable_map η hη := hrep.measurable_map hη
  add_ae Q hQ η₁ η₂ h₁m h₁ h₂m h₂ := by
    rcases (mem_pushModel_iff).mp hQ with ⟨P, hP, rfl⟩
    have hh := hrep.measurable_h
    have hadd := hM.add_ae P hP (η₁ ∘ h) (η₂ ∘ h) (h₁m.comp hh)
      ((memLp_marginalX_pushMeasure_iff hh h₁m.aestronglyMeasurable).mp h₁) (h₂m.comp hh)
      ((memLp_marginalX_pushMeasure_iff hh h₂m.aestronglyMeasurable).mp h₂)
    rw [marginalX_pushMeasure hh P]
    refine (ae_map_iff hh.aemeasurable (measurableSet_eq_fun (hrep.measurable_map (h₁m.add h₂m))
      ((hrep.measurable_map h₁m).add (hrep.measurable_map h₂m)))).mpr ?_
    filter_upwards [hadd] with x hx; simp only [Pi.add_apply] at hx ⊢
    rw [hrep.comp_apply (h₁m.add h₂m), hrep.comp_apply h₁m, hrep.comp_apply h₂m]; exact hx
  smul_ae Q hQ a η hηm hη := by
    rcases (mem_pushModel_iff).mp hQ with ⟨P, hP, rfl⟩
    have hh := hrep.measurable_h
    have hsm := hM.smul_ae P hP a (η ∘ h) (hηm.comp hh)
      ((memLp_marginalX_pushMeasure_iff hh hηm.aestronglyMeasurable).mp hη)
    rw [marginalX_pushMeasure hh P]
    refine (ae_map_iff hh.aemeasurable (measurableSet_eq_fun
      (hrep.measurable_map (hηm.const_smul a)) ((hrep.measurable_map hηm).const_smul a))).mpr ?_
    filter_upwards [hsm] with x hx; simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [hrep.comp_apply (hηm.const_smul a), hrep.comp_apply hηm]; exact hx
  exists_msq_bound Q hQ := by
    rcases (mem_pushModel_iff).mp hQ with ⟨P, hP, rfl⟩
    have hh := hrep.measurable_h
    obtain ⟨κ, hκ0, hκ⟩ := hM.exists_msq_bound P hP
    refine ⟨κ, hκ0, fun η hηm hη ↦ ?_⟩
    obtain ⟨_, hM_le⟩ := hκ (η ∘ h) (hηm.comp hh)
      ((memLp_marginalX_pushMeasure_iff hh hηm.aestronglyMeasurable).mp hη)
    have hMh_comp : Mh η ∘ h = M (η ∘ h) := funext fun x ↦ hrep.comp_apply hηm x
    refine ⟨(memLp_marginalX_pushMeasure_iff hh
        (hrep.measurable_map hηm).aestronglyMeasurable).mpr (by rwa [hMh_comp]), ?_⟩
    rw [integral_marginalX_pushMeasure hh P ((hrep.measurable_map hηm).pow_const
      2).aestronglyMeasurable, integral_marginalX_pushMeasure hh P
      (hηm.pow_const 2).aestronglyMeasurable]
    simpa only [Function.comp_apply, hrep.comp_apply hηm] using hM_le

/-- `alphaRep` satisfies the $L^2(P_Z)$ Riesz representation identity for `Mh`. -/
theorem alphaRep_riesz_identity {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) [hM : IsAutoDMLOperator calP M]
    (hrep : IsPermissibleRep M h Mh) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) {η : 𝒵 → ℝ} (hηm : Measurable η)
    (hη : MemLp η 2 (marginalX (pushMeasure h P))) :
    ∫ q : 𝒵 × ℝ, Mh η q.1 ∂(pushMeasure h P) =
      ∫ q : 𝒵 × ℝ, alphaRep M hP hprob h q.1 * η q.1 ∂(pushMeasure h P) := by
  have hh := hrep.measurable_h
  have hη' := (memLp_marginalX_pushMeasure_iff hh hηm.aestronglyMeasurable).mp hη
  have hLHS : ∫ q : 𝒵 × ℝ, Mh η q.1 ∂(pushMeasure h P) = ∫ p : 𝒳 × ℝ, M (η ∘ h) p.1 ∂P := by
    rw [integral_pushMeasure_fst hh (hrep.measurable_map hηm)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ hrep.comp_apply hηm p.1)
  have hRHS : ∫ q : 𝒵 × ℝ, alphaRep M hP hprob h q.1 * η q.1 ∂(pushMeasure h P) =
      ∫ p : 𝒳 × ℝ, alphaRep M hP hprob h (h p.1) * η (h p.1) ∂P :=
    integral_pushMeasure_fst hh (f := fun z ↦ alphaRep M hP hprob h z * η z)
      ((measurable_alphaRep M hP hprob h).mul hηm)
  rw [hLHS, hRHS, rieszRep_spec M hP hprob (hηm.comp hh) hη']
  have hα_lp := memLp_comp_fst (measurable_rieszRep M hP hprob) (memLp_rieszRep M hP hprob)
  have hηP_lp : MemLp (fun p : 𝒳 × ℝ ↦ η (h p.1)) 2 P := memLp_comp_fst (hηm.comp hh) hη'
  have h0 := integral_mul_sub_condExp_eq_zero (mCov_le_prod hh) hα_lp hηP_lp
    ((hηm.stronglyMeasurable.comp_measurable (comap_measurable _)).aestronglyMeasurable)
  have hαh_lp : MemLp (fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1)) 2 P :=
    (hα_lp.condExp one_le_two).ae_eq (condExp_rieszRep_ae_eq_alphaRep M hP hprob hh)
  have hsub_int := integral_sub (hα_lp.integrable_mul hηP_lp) (hαh_lp.integrable_mul hηP_lp)
  have hae : (fun p : 𝒳 × ℝ ↦ rieszRep M hP hprob p.1 * η (h p.1) -
      alphaRep M hP hprob h (h p.1) * η (h p.1)) =ᵐ[P] fun p ↦ η (h p.1) *
      (rieszRep M hP hprob p.1 - P[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1 | mCov h] p) :=
    (condExp_rieszRep_ae_eq_alphaRep M hP hprob hh).mono fun p hp ↦ by
      dsimp only at hp ⊢; rw [← hp]; ring
  have hsub := (integral_congr_ae hae).trans h0
  dsimp only [Pi.mul_apply, Function.comp_apply] at hsub_int ⊢; linarith

/-- **Proposition 2, part 2**: the Riesz representer of `Mh`
under `pushMeasure h P` agrees $P_Z$-a.e. with `alphaRep M hP hprob h`. -/
theorem prop_rep_functional_rieszRep {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) [hM : IsAutoDMLOperator calP M]
    (hrep : IsPermissibleRep M h Mh) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hY : P ∈ l2OutcomeModel 𝒳) [IsAutoDMLOperator (pushModel h calP) Mh]
    (hPZ : pushMeasure h P ∈ pushModel h calP)
    (hprobZ : IsProbabilityMeasure (pushMeasure h P)) :
    rieszRep Mh hPZ hprobZ =ᵐ[marginalX (pushMeasure h P)] alphaRep M hP hY.1 h :=
  (rieszRep_ae_eq_of_spec Mh hPZ (pushMeasure_mem_l2OutcomeModel hrep.measurable_h hY)
    (measurable_alphaRep M hP hY.1 h) (memLp_alphaRep M hP hY.1 h hrep.measurable_h)
    fun _ hηm hη ↦ alphaRep_riesz_identity M Mh h hrep hP hY.1 hηm hη).symm

theorem asymptoticVarRep_eq_asymptoticVar {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵)
    [hM : IsAutoDMLOperator calP M] (hrep : IsPermissibleRep M h Mh)
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hY : P ∈ l2OutcomeModel 𝒳)
    [IsAutoDMLOperator (pushModel h calP) Mh] (hPZ : pushMeasure h P ∈ pushModel h calP)
    (hprobZ : IsProbabilityMeasure (pushMeasure h P)) :
    asymptoticVarRep M Mh h hP hY.1 = asymptoticVar Mh hPZ hprobZ := by
  have : IsProbabilityMeasure P := hY.1
  rw [asymptoticVarRep_def, asymptoticVar_def]
  have hφ_m : AEStronglyMeasurable (fun q : 𝒵 × ℝ ↦
      (estimatingFn Mh (gammaRep P h) (alphaRep M hP hY.1 h) (repFunctional Mh h P) q) ^ 2)
      (pushMeasure h P) :=
    ((((hrep.measurable_map (measurable_gammaRep P h)).comp measurable_fst).add
      (((measurable_alphaRep M hP hY.1 h).comp measurable_fst).mul (measurable_snd.sub
        ((measurable_gammaRep P h).comp measurable_fst)))).sub measurable_const).pow_const
      2 |>.aestronglyMeasurable
  rw [← integral_pushMeasure hrep.measurable_h hφ_m]
  refine integral_congr_ae ?_
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
    (prop_rep_functional_rieszRep M Mh h hrep hP hY hPZ hprobZ)] with ⟨z, y⟩ hq
  simp only [estimatingFn_apply] at hq ⊢; rw [gammaRep_def, repFunctional_def, ← hq]

/-- **Proposition 2, part 3**: if either `γ_{h,P}(h(X)) = γ_P(X)`
a.s. or `α_{h,P}(h(X)) = α_P(X)` a.s., then `ψ_h(P) = ψ(P)`. -/
theorem prop_rep_functional_eq {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) [hM : IsAutoDMLOperator calP M]
    (hrep : IsPermissibleRep M h Mh) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    [hprob : IsProbabilityMeasure P] (hY : MemLp Prod.snd 2 P)
    (heq : (fun p : 𝒳 × ℝ ↦ gammaRep P h (h p.1)) =ᵐ[P] (fun p ↦ regressionFn P p.1) ∨
      (fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1)) =ᵐ[P]
        (fun p ↦ rieszRep M hP hprob p.1)) :
    repFunctional Mh h P = autoDMLFunctional M P := by
  have hh := hrep.measurable_h
  have hγh_lp := memLp_gammaRep hh hY
  have hγhc_lp :=
    (memLp_marginalX_pushMeasure_iff hh (measurable_gammaRep P h).aestronglyMeasurable).mp hγh_lp
  rcases heq with hγ | hα
  · have hγ_x : gammaRep P h ∘ h =ᵐ[marginalX P] regressionFn P := by
      rw [marginalX_def]
      exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun
        ((measurable_gammaRep P h).comp hh) (measurable_regressionFn P))).mpr hγ
    have hM_ae := hM.ae_eq_congr hP ((measurable_gammaRep P h).comp hh) hγhc_lp
      (measurable_regressionFn P) (memLp_regressionFn hY) hγ_x
    rw [repFunctional_def, autoDMLFunctional_def, ← gammaRep_def,
      integral_pushMeasure_fst hh (hrep.measurable_map (measurable_gammaRep P h)),
      autoDMLFunctional_def, integral_congr_ae (Filter.Eventually.of_forall fun p : 𝒳 × ℝ ↦
        hrep.comp_apply (measurable_gammaRep P h) p.1)]
    exact integral_congr_ae (ae_of_ae_map measurable_fst.aemeasurable hM_ae)
  · have h1 : repFunctional Mh h P =
        ∫ p : 𝒳 × ℝ, alphaRep M hP hprob h (h p.1) * gammaRep P h (h p.1) ∂P := by
      rw [repFunctional_def, autoDMLFunctional_def, ← gammaRep_def,
        alphaRep_riesz_identity M Mh h hrep hP hprob (measurable_gammaRep P h) hγh_lp,
        integral_pushMeasure_fst hh (f := fun z ↦ alphaRep M hP hprob h z * gammaRep P h z)
          ((measurable_alphaRep M hP hprob h).mul (measurable_gammaRep P h))]
    have hαh_lp := memLp_comp_fst ((measurable_alphaRep M hP hprob h).comp hh)
      ((memLp_marginalX_pushMeasure_iff hh
        (measurable_alphaRep M hP hprob h).aestronglyMeasurable).mp
        (memLp_alphaRep M hP hprob h hh))
    have hγhp_lp := memLp_comp_fst ((measurable_gammaRep P h).comp hh) hγhc_lp
    have hae_sub : (fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1) * p.2 -
        alphaRep M hP hprob h (h p.1) * gammaRep P h (h p.1)) =ᵐ[P] fun p ↦
        alphaRep M hP hprob h (h p.1) * (p.2 - P[Prod.snd | mCov h] p) :=
      (condExp_snd_ae_eq_gammaRep hh (hY.integrable one_le_two)).mono fun p hp ↦ by
        dsimp only at hp ⊢; rw [hp]; ring
    have hsub := (integral_congr_ae hae_sub).trans (integral_mul_sub_condExp_eq_zero
      (mCov_le_prod hh) hY hαh_lp ((measurable_alphaRep M hP hprob h).stronglyMeasurable
        |>.comp_measurable (comap_measurable _)).aestronglyMeasurable)
    have hsub_int := integral_sub (hαh_lp.integrable_mul hY) (hαh_lp.integrable_mul hγhp_lp)
    have h3 : ∫ p : 𝒳 × ℝ, alphaRep M hP hprob h (h p.1) * p.2 ∂P =
        ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 * p.2 ∂P :=
      integral_congr_ae (hα.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
    have hα_lp := memLp_comp_fst (measurable_rieszRep M hP hprob) (memLp_rieszRep M hP hprob)
    have h4_int := integral_sub (hα_lp.integrable_mul hY)
      (hα_lp.integrable_mul (memLp_comp_fst (measurable_regressionFn P) (memLp_regressionFn hY)))
    have h4' : ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 * p.2 -
        rieszRep M hP hprob p.1 * regressionFn P p.1 ∂P = 0 := by
      simpa only [mul_sub] using integral_mul_sub_regressionFn_eq_zero hY
        (measurable_rieszRep M hP hprob) (memLp_rieszRep M hP hprob)
    dsimp only [Pi.mul_apply, Function.comp_apply] at hsub_int h4_int
    rw [h1, show ∫ p : 𝒳 × ℝ, alphaRep M hP hprob h (h p.1) * gammaRep P h (h p.1) ∂P =
      ∫ p : 𝒳 × ℝ, alphaRep M hP hprob h (h p.1) * p.2 ∂P by linarith, h3,
      show ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 * p.2 ∂P =
        ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 * regressionFn P p.1 ∂P by linarith,
      ← (prop_existence_of_riesz_rep M hP hprob hY).2]

end RepFunctionalProps

section OutcomeAdaptedTheorem

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

private lemma condVar_ae_eq_condExp_sq_sub_sq {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (P : Measure[m₀] Ω) [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    Var[f; P | m] =ᵐ[P] P[fun ω ↦ f ω ^ 2 | m] - P[f | m] ^ 2 := by
  have h1 := condCov_ae_eq_condExp_mul_sub_mul_condExp hm hf hf
  have hsq : f * f = fun ω ↦ f ω ^ 2 := funext fun ω ↦ by rw [Pi.mul_apply, sq]
  rw [condCov_self, hsq] at h1
  filter_upwards [h1] with ω hω; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at hω ⊢
  rw [hω, ← sq]

private lemma condVar_nonneg_ae {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (f : Ω → ℝ) : ∀ᵐ ω ∂P, 0 ≤ Var[f; P | m] ω :=
  (condVar_nonneg m f P).mono fun _ h ↦ h

private lemma condExp_mFst_mul_res_sq {h : 𝒳 → 𝒵} {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hY : MemLp Prod.snd 2 P)
    (hvar : Var[Prod.snd; P | mCov h] =ᵐ[P] Var[Prod.snd; P | mFst 𝒳])
    {G : 𝒳 × ℝ → ℝ} (hG : StronglyMeasurable[mFst 𝒳] G)
    (hGR : Integrable (fun p : 𝒳 × ℝ ↦ G p * (p.2 - regressionFn P p.1) ^ 2) P) :
    P[fun p : 𝒳 × ℝ ↦ G p * (p.2 - regressionFn P p.1) ^ 2 | mFst 𝒳] =ᵐ[P]
      fun p ↦ G p * Var[Prod.snd; P | mCov h] p := by
  have hres_sq : Integrable (fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) ^ 2) P :=
    (hY.sub (memLp_comp_fst (measurable_regressionFn P) (memLp_regressionFn hY))).integrable_sq
  have hv_eq : Var[Prod.snd; P | mFst 𝒳] =ᵐ[P]
      P[fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) ^ 2 | mFst 𝒳] := by
    rw [condVar]
    exact condExp_congr_ae ((condExp_snd_ae_eq_regressionFn P (hY.integrable one_le_two)).mono
      fun _ hp ↦ by simp only [Pi.pow_apply, Pi.sub_apply] at hp ⊢; rw [hp])
  have hmul : (fun p : 𝒳 × ℝ ↦ G p * (p.2 - regressionFn P p.1) ^ 2) =
      G * fun p ↦ (p.2 - regressionFn P p.1) ^ 2 := rfl
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := mFst 𝒳) hG
    (by simpa only [hmul] using hGR) hres_sq
  filter_upwards [hpull, hv_eq, hvar] with p hp hv1 hv2
  simp only [Pi.mul_apply] at hp; rw [hmul, hp, ← hv1, hv2]

private lemma integral_mFst_mul_res_sq {h : 𝒳 → 𝒵} {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hY : MemLp Prod.snd 2 P)
    (hvar : Var[Prod.snd; P | mCov h] =ᵐ[P] Var[Prod.snd; P | mFst 𝒳])
    {G : 𝒳 × ℝ → ℝ} (hG : StronglyMeasurable[mFst 𝒳] G)
    (hGR : Integrable (fun p : 𝒳 × ℝ ↦ G p * (p.2 - regressionFn P p.1) ^ 2) P) :
    ∫ p : 𝒳 × ℝ, G p * (p.2 - regressionFn P p.1) ^ 2 ∂P =
      ∫ p : 𝒳 × ℝ, G p * Var[Prod.snd; P | mCov h] p ∂P :=
  (integral_condExp mFst_le_prod).symm.trans (integral_congr_ae
    (condExp_mFst_mul_res_sq hY hvar hG hGR))

private lemma condExp_sq_mul_condVar_identities {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (h : 𝒳 → 𝒵) [IsAutoDMLOperator calP M]
    (hh : Measurable h) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) [hprob : IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦ rieszRep M hP hprob p.1 * (p.2 - regressionFn P p.1)) 2 P)
    (hvar : Var[Prod.snd; P | mCov h] =ᵐ[P] Var[Prod.snd; P | mFst 𝒳]) :
    (P[fun p : 𝒳 × ℝ ↦ rieszRep M hP hprob p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2 |
        mCov h] =ᵐ[P] fun p ↦ P[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1 ^ 2 | mCov h] p *
          Var[Prod.snd; P | mCov h] p) ∧
      Integrable (fun p : 𝒳 × ℝ ↦ P[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1 | mCov h] p ^ 2 *
        Var[Prod.snd; P | mCov h] p) P ∧
      Integrable (fun p : 𝒳 × ℝ ↦ Var[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1; P | mCov h] p *
        Var[Prod.snd; P | mCov h] p) P ∧
      (Var[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1; P | mCov h] =ᵐ[P]
        P[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1 ^ 2 | mCov h] -
          P[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1 | mCov h] ^ 2) := by
  have hA_lp := memLp_comp_fst (measurable_rieszRep M hP hprob) (memLp_rieszRep M hP hprob)
  have hceX := condExp_mFst_mul_res_sq (G := fun p : 𝒳 × ℝ ↦ rieszRep M hP hprob p.1 ^ 2)
    hY hvar (((measurable_rieszRep M hP hprob).pow_const 2).stronglyMeasurable.comp_measurable
      (comap_measurable Prod.fst))
    (hprod.integrable_sq.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring))
  have hceZ : P[fun p : 𝒳 × ℝ ↦ rieszRep M hP hprob p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2 |
      mCov h] =ᵐ[P] fun p ↦ P[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1 ^ 2 | mCov h] p *
        Var[Prod.snd; P | mCov h] p := by
    have hmul : (fun p : 𝒳 × ℝ ↦ rieszRep M hP hprob p.1 ^ 2 * Var[Prod.snd; P | mCov h] p) =
        (fun p ↦ rieszRep M hP hprob p.1 ^ 2) * Var[Prod.snd; P | mCov h] := rfl
    have hpull := condExp_mul_of_stronglyMeasurable_right (m := mCov h)
      (stronglyMeasurable_condVar (m := mCov h) (X := Prod.snd) (μ := P))
      (by simpa only [hmul] using integrable_condExp.congr hceX) hA_lp.integrable_sq
    have htow := (condExp_condExp_of_le (μ := P) (f := fun p : 𝒳 × ℝ ↦ rieszRep M hP hprob p.1 ^ 2
      * (p.2 - regressionFn P p.1) ^ 2) (mCov_le_mFst hh) mFst_le_prod).symm
    filter_upwards [htow, condExp_congr_ae (m := mCov h) hceX, hpull] with p ht hc hp
    simp only [Pi.mul_apply] at hp; rw [ht, hc, hmul, hp]
  have hV_m : Measurable Var[Prod.snd; P | mCov h] :=
    (stronglyMeasurable_condVar.mono (mCov_le_prod hh)).measurable
  have hce_int : Integrable P[fun p : 𝒳 × ℝ ↦ rieszRep M hP hprob p.1 ^ 2 *
      (p.2 - regressionFn P p.1) ^ 2 | mCov h] P := integrable_condExp
  have hsplit := condVar_ae_eq_condExp_sq_sub_sq (mCov_le_prod hh) P hA_lp
  refine ⟨hceZ, hce_int.mono_nonneg (((stronglyMeasurable_condExp.mono
      (mCov_le_prod hh)).measurable.pow_const 2).mul hV_m).aestronglyMeasurable
      ((condVar_nonneg_ae P Prod.snd).mono fun _ hv ↦ mul_nonneg (sq_nonneg _) hv) ?_,
    hce_int.mono_nonneg ((stronglyMeasurable_condVar.mono (mCov_le_prod hh)).measurable.mul
      hV_m).aestronglyMeasurable ((condVar_nonneg_ae P (fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob
      q.1)).mp ((condVar_nonneg_ae P Prod.snd).mono fun _ h2 h1 ↦ mul_nonneg h1 h2)) ?_, hsplit⟩
  · filter_upwards [hceZ, hsplit, condVar_nonneg_ae P (fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1),
      condVar_nonneg_ae P Prod.snd] with p hz hs _ hv
    simp only [Pi.sub_apply, Pi.pow_apply] at hs; rw [hz]; exact mul_le_mul_of_nonneg_right
      (by linarith) hv
  · filter_upwards [hceZ, hsplit, condVar_nonneg_ae P Prod.snd] with p hz hs hv
    simp only [Pi.sub_apply, Pi.pow_apply] at hs; rw [hz]; exact mul_le_mul_of_nonneg_right
      (by linarith [sq_nonneg (P[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1 | mCov h] p)]) hv

private lemma memLp_alphaRep_mul_sub_gammaRep {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (h : 𝒳 → 𝒵) [IsAutoDMLOperator calP M]
    (hh : Measurable h) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) [hprob : IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P)
    (hgamma : (fun p : 𝒳 × ℝ ↦ gammaRep P h (h p.1)) =ᵐ[P] fun p ↦ regressionFn P p.1)
    (hint : Integrable (fun p : 𝒳 × ℝ ↦
      P[fun q ↦ rieszRep M hP hprob q.1 | mCov h] p ^ 2 * Var[Prod.snd; P | mCov h] p) P)
    (hvar : Var[Prod.snd; P | mCov h] =ᵐ[P] Var[Prod.snd; P | mFst 𝒳]) :
    MemLp (fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1) * (p.2 - gammaRep P h (h p.1))) 2 P := by
  let EA : 𝒳 × ℝ → ℝ := P[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1 | mCov h]
  have hR_m : Measurable (fun p : 𝒳 × ℝ ↦ p.2 - regressionFn P p.1) :=
    measurable_snd.sub ((measurable_regressionFn P).comp measurable_fst)
  have hR_lp : MemLp (fun p : 𝒳 × ℝ ↦ p.2 - regressionFn P p.1) 2 P :=
    hY.sub (memLp_comp_fst (measurable_regressionFn P) (memLp_regressionFn hY))
  have hEA_sm : StronglyMeasurable[mCov h] EA := stronglyMeasurable_condExp
  have hEA_m : Measurable EA := (hEA_sm.mono (mCov_le_prod hh)).measurable
  let B : ℕ → 𝒳 × ℝ → ℝ := fun N p ↦ min (EA p ^ 2) (N : ℝ)
  have hBN_m : ∀ N : ℕ, Measurable (B N) := fun N ↦ (hEA_m.pow_const 2).min measurable_const
  have hBN_int : ∀ N : ℕ, Integrable (fun p ↦ B N p * (p.2 - regressionFn P p.1) ^ 2) P :=
    fun N ↦ hR_lp.integrable_sq.bdd_mul (c := (N : ℝ)) (hBN_m N).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ (Real.norm_of_nonneg (le_min (sq_nonneg _)
        (Nat.cast_nonneg N))).trans_le (min_le_right _ _))
  let F : 𝒳 × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (EA p ^ 2 * (p.2 - regressionFn P p.1) ^ 2)
  let fN : ℕ → 𝒳 × ℝ → ℝ≥0∞ := fun N p ↦ ENNReal.ofReal (B N p * (p.2 - regressionFn P p.1) ^ 2)
  have hle_top : ∫⁻ p, F p ∂P ≤
      ENNReal.ofReal (∫ p : 𝒳 × ℝ, EA p ^ 2 * Var[Prod.snd; P | mCov h] p ∂P) := by
    refine le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone (f := fN) (F := F)
      (fun N ↦ (ENNReal.continuous_ofReal.measurable.comp ((hBN_m N).mul
        (hR_m.pow_const 2))).aemeasurable) (Filter.Eventually.of_forall fun _ _ _ hij ↦
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_min_left _
          (Nat.cast_le.mpr hij)) (sq_nonneg _))) (Filter.Eventually.of_forall fun p ↦ by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge (EA p ^ 2)
        exact tendsto_const_nhds.congr' ((eventually_ge_atTop N₀).mono fun N hN ↦ by
          simp only [fN, F, B, min_eq_left (hN₀.trans (Nat.cast_le.mpr hN))])))
      (Filter.Eventually.of_forall fun N ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hBN_int N) (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg N)) (sq_nonneg _)),
      integral_mFst_mul_res_sq hY hvar (((hEA_sm.measurable.pow_const 2).min
        measurable_const).stronglyMeasurable.mono (mCov_le_mFst hh)) (hBN_int N)]
    exact ENNReal.ofReal_le_ofReal (integral_mono_ae (hint.mono_nonneg ((hBN_m N).mul
      (stronglyMeasurable_condVar.mono (mCov_le_prod hh)).measurable).aestronglyMeasurable
      ((condVar_nonneg_ae P Prod.snd).mono fun _ hv ↦ mul_nonneg (le_min (sq_nonneg _)
        (Nat.cast_nonneg N)) hv) ((condVar_nonneg_ae P Prod.snd).mono fun _ hv ↦
        mul_le_mul_of_nonneg_right (min_le_left _ _) hv)) hint ((condVar_nonneg_ae P Prod.snd).mono
      fun _ hv ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) hv))
  have hsq_int : Integrable (fun p : 𝒳 × ℝ ↦ (EA p * (p.2 - regressionFn P p.1)) ^ 2) P := by
    refine ⟨((hEA_m.mul hR_m).pow_const 2).aestronglyMeasurable, ?_⟩
    have heq : (fun p : 𝒳 × ℝ ↦ ‖(EA p * (p.2 - regressionFn P p.1)) ^ 2‖ₑ) = F := by
      ext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]; congr 1; ring
    change ∫⁻ p, ‖(EA p * (p.2 - regressionFn P p.1)) ^ 2‖ₑ ∂P < ⊤
    rw [heq]; exact lt_of_le_of_lt hle_top ENNReal.ofReal_lt_top
  refine ((memLp_two_iff_integrable_sq (hEA_m.mul hR_m).aestronglyMeasurable).mpr hsq_int).ae_eq ?_
  filter_upwards [condExp_rieszRep_ae_eq_alphaRep M hP hprob hh, hgamma] with p hp hgp
  dsimp only [EA, Pi.mul_apply]; rw [hp, hgp]

private lemma asymptoticVarRep_eq_variance_add_of_gamma {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵)
    [hM : IsAutoDMLOperator calP M] (hrep : IsPermissibleRep M h Mh)
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) [hprob : IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P)
    (hgamma : (fun p : 𝒳 × ℝ ↦ gammaRep P h (h p.1)) =ᵐ[P] fun p ↦ regressionFn P p.1)
    (hrep_prod :
      MemLp (fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1) * (p.2 - gammaRep P h (h p.1))) 2 P) :
    asymptoticVarRep M Mh h hP hprob = Var[fun p : 𝒳 × ℝ ↦ M (regressionFn P) p.1; P] +
      ∫ p : 𝒳 × ℝ, alphaRep M hP hprob h (h p.1) ^ 2 * (p.2 - gammaRep P h (h p.1)) ^ 2 ∂P := by
  have hh := hrep.measurable_h
  let g : 𝒳 × ℝ → ℝ := fun p ↦ M (regressionFn P) p.1 - autoDMLFunctional M P
  let r : 𝒳 × ℝ → ℝ := fun p ↦ alphaRep M hP hprob h (h p.1) * (p.2 - gammaRep P h (h p.1))
  have hγ_x : gammaRep P h ∘ h =ᵐ[marginalX P] regressionFn P := (ae_map_iff
    measurable_fst.aemeasurable (measurableSet_eq_fun ((measurable_gammaRep P h).comp hh)
      (measurable_regressionFn P))).mpr hgamma
  have hM_ae := hM.ae_eq_congr hP ((measurable_gammaRep P h).comp hh)
    ((memLp_marginalX_pushMeasure_iff hh (measurable_gammaRep P h).aestronglyMeasurable).mp
      (memLp_gammaRep hh hY)) (measurable_regressionFn P) (memLp_regressionFn hY) hγ_x
  have hMγ_lp := memLp_comp_fst (hM.measurable_map _ (measurable_regressionFn P))
    (hM.memLp_apply hP (measurable_regressionFn P) (memLp_regressionFn hY))
  have hg_lp : MemLp g 2 P := hMγ_lp.sub (memLp_const _)
  have hr_lp : MemLp r 2 P := hrep_prod
  have hφ_ae : (fun p : 𝒳 × ℝ ↦ estimatingFn Mh (gammaRep P h) (alphaRep M hP hprob h)
      (repFunctional Mh h P) (h p.1, p.2)) =ᵐ[P] fun p ↦ g p + r p := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hM_ae] with p hp
    simp only [estimatingFn_apply, g, r]; rw [hrep.comp_apply (measurable_gammaRep P h), hp,
      prop_rep_functional_eq M Mh h hrep hP hY (Or.inl hgamma)]; ring
  have hcross : ∫ p : 𝒳 × ℝ, g p * r p ∂P = 0 := by
    have hae : (fun p ↦ g p * r p) =ᵐ[P] fun p ↦ (g p * alphaRep M hP hprob h (h p.1)) *
        (p.2 - regressionFn P p.1) :=
      hgamma.mono fun p hp ↦ by dsimp only [g, r] at hp ⊢; rw [hp]; ring
    exact (integral_congr_ae hae).trans (integral_mul_sub_regressionFn_eq_zero_of_integrable hY
      (((hM.measurable_map _ (measurable_regressionFn P)).sub measurable_const).mul
        ((measurable_alphaRep M hP hprob h).comp hh)) ((hg_lp.integrable_mul hr_lp).congr hae))
  have hsq_ae : (fun p : 𝒳 × ℝ ↦ (estimatingFn Mh (gammaRep P h) (alphaRep M hP hprob h)
      (repFunctional Mh h P) (h p.1, p.2)) ^ 2) =ᵐ[P]
      fun p ↦ g p ^ 2 + (2 * (g p * r p) + r p ^ 2) :=
    hφ_ae.mono fun _ hp ↦ by dsimp only at hp ⊢; rw [hp]; ring
  have ha1 := integral_add hg_lp.integrable_sq
    (((hg_lp.integrable_mul hr_lp).const_mul 2).add hr_lp.integrable_sq)
  have ha2 := integral_add ((hg_lp.integrable_mul hr_lp).const_mul 2) hr_lp.integrable_sq
  dsimp only [Pi.add_apply, Pi.mul_apply] at ha1 ha2
  rw [asymptoticVarRep_def, integral_congr_ae hsq_ae, ha1, ha2, integral_const_mul, hcross,
    mul_zero, zero_add, variance_eq_integral hMγ_lp.aemeasurable]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [r]; ring))

/-- **Theorem 1**: if $Z = h(X)$ is permissible and satisfies
$\gamma_{h,P}(Z) = \gamma_P(X)$ and $\mathrm{Var}_P(Y \mid Z) = \mathrm{Var}_P(Y \mid X)$, then
$V_{h,P} < \infty$, the variance reduction integrand is integrable, and
$V_P - V_{h,P} = \mathbb{E}_P[\mathrm{Var}_P(\alpha_P(X) \mid Z)\mathrm{Var}_P(Y \mid Z)] \ge 0$. -/
theorem thm_delete_overadjust {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) [hM : IsAutoDMLOperator calP M]
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) [hprob : IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P) (hrep : IsPermissibleRep M h Mh)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦ rieszRep M hP hprob p.1 * (p.2 - regressionFn P p.1)) 2 P)
    (hgamma : (fun p : 𝒳 × ℝ ↦ gammaRep P h (h p.1)) =ᵐ[P] fun p ↦ regressionFn P p.1)
    (hvar : Var[Prod.snd; P | ‹MeasurableSpace 𝒵›.comap (fun p : 𝒳 × ℝ ↦ h p.1)] =ᵐ[P]
      Var[Prod.snd; P | ‹MeasurableSpace 𝒳›.comap Prod.fst]) :
    MemLp (fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1) * (p.2 - gammaRep P h (h p.1))) 2 P ∧
    Integrable (fun p : 𝒳 × ℝ ↦
      Var[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1; P |
          ‹MeasurableSpace 𝒵›.comap (fun q : 𝒳 × ℝ ↦ h q.1)] p *
        Var[Prod.snd; P | ‹MeasurableSpace 𝒵›.comap (fun q : 𝒳 × ℝ ↦ h q.1)] p) P ∧
    asymptoticVar M hP hprob - asymptoticVarRep M Mh h hP hprob =
      ∫ p : 𝒳 × ℝ,
        Var[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1; P |
            ‹MeasurableSpace 𝒵›.comap (fun q : 𝒳 × ℝ ↦ h q.1)] p *
          Var[Prod.snd; P | ‹MeasurableSpace 𝒵›.comap (fun q : 𝒳 × ℝ ↦ h q.1)] p ∂P ∧
    0 ≤ asymptoticVar M hP hprob - asymptoticVarRep M Mh h hP hprob := by
  have hh := hrep.measurable_h
  obtain ⟨hceZ, hint_sqV, hint_VV, hsplit⟩ :=
    condExp_sq_mul_condVar_identities M h hh hP hY hprod hvar
  have hrep_prod := memLp_alphaRep_mul_sub_gammaRep M h hh hP hY hgamma hint_sqV hvar
  have heq_diff : asymptoticVar M hP hprob - asymptoticVarRep M Mh h hP hprob =
      ∫ p : 𝒳 × ℝ, Var[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1; P | mCov h] p *
        Var[Prod.snd; P | mCov h] p ∂P := by
    have hV12 := asymptoticVar_eq_variance_add M hP hY hprod
    have hVh := asymptoticVarRep_eq_variance_add_of_gamma M Mh h hrep hP hY hgamma hrep_prod
    have hV_term : ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 ^ 2 * Var[Prod.snd; P | mFst 𝒳] p ∂P =
        ∫ p : 𝒳 × ℝ, P[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1 ^ 2 | mCov h] p *
          Var[Prod.snd; P | mCov h] p ∂P := by
      rw [show ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 ^ 2 * Var[Prod.snd; P | mFst 𝒳] p ∂P =
        ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2 ∂P by
        linarith [hV12.1, hV12.2], ← integral_condExp (mCov_le_prod hh)]
      exact integral_congr_ae hceZ
    have hae_sq : (fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1) ^ 2 *
        (p.2 - gammaRep P h (h p.1)) ^ 2) =ᵐ[P]
        fun p ↦ alphaRep M hP hprob h (h p.1) ^ 2 * (p.2 - regressionFn P p.1) ^ 2 :=
      hgamma.mono fun _ hp ↦ by dsimp only at hp ⊢; rw [hp]
    have hVh_term : ∫ p : 𝒳 × ℝ, alphaRep M hP hprob h (h p.1) ^ 2 *
        (p.2 - gammaRep P h (h p.1)) ^ 2 ∂P =
        ∫ p : 𝒳 × ℝ, P[fun q : 𝒳 × ℝ ↦ rieszRep M hP hprob q.1 | mCov h] p ^ 2 *
          Var[Prod.snd; P | mCov h] p ∂P := by
      rw [integral_congr_ae hae_sq, integral_mFst_mul_res_sq
        (G := fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1) ^ 2) hY hvar
        ((((measurable_alphaRep M hP hprob h).comp hh).pow_const 2).stronglyMeasurable
          |>.comp_measurable (comap_measurable Prod.fst)) ((hrep_prod.integrable_sq.congr
          (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)).congr hae_sq)]
      exact integral_congr_ae ((condExp_rieszRep_ae_eq_alphaRep M hP hprob hh).mono fun _ hc ↦ by
        dsimp only at hc ⊢; rw [hc])
    rw [hV12.2, hVh, hV_term, hVh_term, add_sub_add_left_eq_sub,
      ← integral_sub (integrable_condExp.congr hceZ) hint_sqV]
    exact integral_congr_ae (hsplit.mono fun _ hp ↦ by
      simp only [Pi.sub_apply, Pi.pow_apply] at hp; dsimp only; rw [hp]; ring)
  exact ⟨hrep_prod, hint_VV, heq_diff, heq_diff ▸ integral_nonneg_of_ae ((condVar_nonneg_ae P _).mp
    ((condVar_nonneg_ae P Prod.snd).mono fun _ h2 h1 ↦ mul_nonneg h1 h2))⟩

end OutcomeAdaptedTheorem

end Papers.arxiv_2607_03351
