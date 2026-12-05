module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22047.PolicySensitivity

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Expectation Representation of Fixed-Policy Value Function

Formalization of the expectation identity $V_\theta^{\pi^*}(x_1, \eta_1) =
\mathbb{E}_{\mathbb{P}_\theta}[W^{\pi^*}(x_1, \eta_1)]$ (line 1361) of Johannes Milz,
Alexander Shapiro, and Enlu Zhou, *Stochastic Optimal Control with Side Information and Bayesian
Learning* (`arXiv:2602.22047v2`).

## Main declarations

* `Papers.arxiv_2602_22047.policyValue_eq_integral_discountedReturn`: representation
  $V_\theta^\pi(x_1, \eta_1) = \mathbb{E}_{\mathbb{P}_\theta}[W^\pi(x_1, \eta_1)]$.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* Line 1361: `policyValue_eq_integral_discountedReturn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047

section PolicyDifferentiability

variable {dX dU dXi dTheta : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

omit [Fintype H] [DecidableEq H] in
private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {g : ι → α → E} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, g i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

omit [Fintype H] [DecidableEq H] in
private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {g : ι → α → E} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∫ a, ∑ i ∈ s, g i a ∂μ) = ∑ i ∈ s, ∫ a, g i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int := hg a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, g i x) μ :=
      integrable_finset_sum' s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

omit [Fintype H] [DecidableEq H] in
private lemma measurable_nextState_comp {α : Type*} [MeasurableSpace α]
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    {gx : α → X} (hgx : Measurable gx)
    {gu : α → U} (hgu : Measurable gu)
    {gξ : α → EuclideanSpace ℝ (Fin dXi)} (hgξ : Measurable gξ) :
    Measurable (fun a ↦ nextState (Xi := Xi) F hF (gx a) (gu a) (gξ a)) := by
  classical
  have heq : (fun a ↦ nextState (Xi := Xi) F hF (gx a) (gu a) (gξ a)) =
      fun a ↦ if hξ : gξ a ∈ Xi then
        ⟨F (gx a).1 (gu a).1 (gξ a), hF _ (gx a).2 _ (gu a).2 _ hξ⟩ else gx a := by
    ext a; simp only [nextState_def]
  rw [heq]
  have hp : MeasurableSet {a | gξ a ∈ Xi} := hgξ hXi
  have hm_sub : Measurable (fun a ↦ (⟨if gξ a ∈ Xi then F (gx a).1 (gu a).1 (gξ a) else (gx a).1,
      by
        split_ifs with hξ
        · exact hF _ (gx a).2 _ (gu a).2 _ hξ
        · exact (gx a).2⟩ : X)) :=
    (Measurable.ite hp
      (hF_joint.comp ((measurable_subtype_coe.comp hgx).prodMk
        ((measurable_subtype_coe.comp hgu).prodMk hgξ)))
      (measurable_subtype_coe.comp hgx)).subtype_mk
  have hfun : (fun a ↦ (⟨if gξ a ∈ Xi then F (gx a).1 (gu a).1 (gξ a) else (gx a).1,
      by
        split_ifs with hξ
        · exact hF _ (gx a).2 _ (gu a).2 _ hξ
        · exact (gx a).2⟩ : X)) =
      fun a ↦ if hξ : gξ a ∈ Xi then
        ⟨F (gx a).1 (gu a).1 (gξ a), hF _ (gx a).2 _ (gu a).2 _ hξ⟩ else gx a := by
    ext a
    split_ifs <;> rfl
  rwa [← hfun]

omit [Fintype H] [DecidableEq H] in
private lemma measurable_finiteClosedLoopState
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    (x₁ : X) {T : ℕ} (eta : Fin T → H) :
    ∀ (t : ℕ) (ht : t ≤ T),
      Measurable fun xi : Fin T → EuclideanSpace ℝ (Fin dXi) ↦
        finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta t ht
  | 0, _ => by
      simp only [finiteClosedLoopState_zero]
      exact measurable_const
  | t + 1, ht => by
    have ht' : t < T := Nat.lt_of_succ_le ht
    have ih := measurable_finiteClosedLoopState F hF hF_joint hXi pi hpi_meas x₁ eta t ht'.le
    have hu : Measurable fun xi : Fin T → EuclideanSpace ℝ (Fin dXi) ↦
        pi (finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta t ht'.le) (eta ⟨t, ht'⟩) :=
      ((hpi_meas (eta ⟨t, ht'⟩)).comp ih).subtype_mk
    simp only [finiteClosedLoopState_succ]
    exact measurable_nextState_comp F hF hF_joint hXi ih hu (measurable_pi_apply (⟨t, ht'⟩ : Fin T))

omit [Fintype H] [DecidableEq H] in
private lemma measurable_finiteClosedLoopState_joint
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    {T : ℕ} (eta : Fin T → H) :
    ∀ (k : ℕ) (hk : k ≤ T),
      Measurable (fun p : X × (Fin T → EuclideanSpace ℝ (Fin dXi)) ↦
        finiteClosedLoopState (Xi := Xi) F hF pi p.1 p.2 eta k hk)
  | 0, _ => by
      simp only [finiteClosedLoopState_zero]
      exact measurable_fst
  | k + 1, hk => by
    have hk' : k < T := Nat.lt_of_succ_le hk
    have ih := measurable_finiteClosedLoopState_joint F hF hF_joint hXi pi hpi_meas eta k hk'.le
    have hu : Measurable (fun p : X × (Fin T → EuclideanSpace ℝ (Fin dXi)) ↦
        pi (finiteClosedLoopState (Xi := Xi) F hF pi p.1 p.2 eta k hk'.le) (eta ⟨k, hk'⟩)) :=
      ((hpi_meas (eta ⟨k, hk'⟩)).comp ih).subtype_mk
    simp only [finiteClosedLoopState_succ]
    exact measurable_nextState_comp F hF hF_joint hXi ih hu
      ((measurable_pi_apply (⟨k, hk'⟩ : Fin T)).comp measurable_snd)

omit [Fintype H] [DecidableEq H] in
private lemma measurable_finiteStageCost
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    (x₁ : X) {T : ℕ} (eta : Fin T → H) (t : Fin T) :
    Measurable fun xi : Fin T → EuclideanSpace ℝ (Fin dXi) ↦
      let xt := finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta t.1 t.2.le
      c xt.1 (pi xt (eta t)).1 (xi t) := by
  have hx := measurable_finiteClosedLoopState F hF hF_joint hXi pi hpi_meas x₁ eta t.1 t.2.le
  have hu : Measurable fun xi : Fin T → EuclideanSpace ℝ (Fin dXi) ↦
      (pi (finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta t.1 t.2.le) (eta t)).1 :=
    (hpi_meas (eta t)).comp hx
  exact hc_joint.comp ((measurable_subtype_coe.comp hx).prodMk (hu.prodMk (measurable_pi_apply t)))

omit [Fintype H] [DecidableEq H] in
private lemma measurable_closedLoopState
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    (x₁ : X) [MeasurableSpace H] [MeasurableSingletonClass H] [Finite H] :
    ∀ t : ℕ, Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      closedLoopState (Xi := Xi) F hF pi x₁ ω t
  | 0 => by
      simp only [closedLoopState_zero]
      exact measurable_const
  | t + 1 => by
    have ih := measurable_closedLoopState F hF hF_joint hXi pi hpi_meas x₁ t
    have h_pi_pair : Measurable (fun p : X × H ↦ (pi p.1 p.2).1) := by
      have : Fintype H := Fintype.ofFinite H
      have : DecidableEq H := Classical.decEq H
      have heq : (fun p : X × H ↦ (pi p.1 p.2).1) =
          fun p ↦ ∑ h : H, if p.2 = h then (pi p.1 h).1 else 0 := by
        ext p; simp
      rw [heq]
      refine Finset.measurable_sum _ fun h _ ↦ Measurable.ite
        ((measurable_snd (measurableSet_singleton h)))
        ((hpi_meas h).comp measurable_fst) measurable_const
    have h_xt_eta : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        (closedLoopState (Xi := Xi) F hF pi x₁ ω t, (ω t).2) :=
      ih.prodMk (measurable_snd.comp (measurable_pi_apply t))
    have hu : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        pi (closedLoopState (Xi := Xi) F hF pi x₁ ω t) (ω t).2 :=
      (h_pi_pair.comp h_xt_eta).subtype_mk
    simp only [closedLoopState_succ]
    exact measurable_nextState_comp F hF hF_joint hXi ih hu
      (measurable_fst.comp (measurable_pi_apply t))

private lemma isProbabilityMeasure_paramProcessLaw
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (eta₁ : H) :
    let _ : MeasurableSpace H := ⊤
    IsProbabilityMeasure (paramProcessLaw Xi f hw eta₁ θ) := by
  let _ : MeasurableSpace H := ⊤
  have instMSC : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have instMK : IsMarkovKernel (contextKernel hw) := by
    rw [contextKernel_def]; infer_instance
  have hqθ : IsCondDensity Xi (fun h ξ ↦ f h θ ξ) :=
    ⟨fun h ↦ hf.1 h θ, fun h ξ ↦ hf.2.1 h θ ξ, fun h ↦ hf.2.2 h θ hθ⟩
  have instPM : ∀ idx : H × ℕ,
      IsProbabilityMeasure (condRandMeasure Xi (fun h ξ ↦ f h θ ξ) idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hqθ idx.1
  generalize hP_H : markovChainLaw (Measure.dirac eta₁) (contextKernel hw) = P_H
  generalize hP_grid : Measure.infinitePi
    (fun idx : H × ℕ ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) idx.1) = P_grid
  have instPH : IsProbabilityMeasure P_H := by rw [← hP_H]; infer_instance
  have instPG : IsProbabilityMeasure P_grid := by rw [← hP_grid]; infer_instance
  have hlaw_eq : paramProcessLaw Xi f hw eta₁ θ = (P_H.prod P_grid).map realizePath := by
    rw [← hP_H, ← hP_grid]; rfl
  have instAEM : AEMeasurable (realizePath (dXi := dXi) (H := H)) (P_H.prod P_grid) :=
    measurable_realizePath.aemeasurable
  rw [hlaw_eq]
  infer_instance

private def stageExpect
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (pi : X → H → U) (θ : EuclideanSpace ℝ (Fin dTheta))
    (t : ℕ) (x : X) (h : H) : ℝ :=
  let _ : MeasurableSpace H := ⊤
  ∫ ω, (let xt := closedLoopState (Xi := Xi) F hF pi x ω t;
    c xt.1 (pi xt (ω t).2).1 (ω t).1) ∂(paramProcessLaw Xi f hw h θ)

private lemma integral_discountedReturn_eq_tsum
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (x₁ : X) (eta₁ : H) :
    let _ : MeasurableSpace H := ⊤
    (∫ ω, discountedReturn (Xi := Xi) c F hF pi γ x₁ ω
      ∂(paramProcessLaw Xi f hw eta₁ θ)) =
    ∑' t : ℕ, γ ^ t * stageExpect c F hF varpi hw f pi θ t x₁ eta₁ := by
  let _ : MeasurableSpace H := ⊤
  have instMSC : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have instProb := isProbabilityMeasure_paramProcessLaw varpi hw hf hθ eta₁
  let term : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → ℝ := fun t ω ↦
    γ ^ t *
      let xt := closedLoopState (Xi := Xi) F hF pi x₁ ω t
      c xt.1 (pi xt (ω t).2).1 (ω t).1
  have hterm_meas : ∀ t : ℕ, Measurable (term t) := by
    intro t
    have hx := measurable_closedLoopState F hF hF_joint hXi pi hpi_meas x₁ t
    have h_pi_pair : Measurable (fun p : X × H ↦ (pi p.1 p.2).1) := by
      have heq : (fun p : X × H ↦ (pi p.1 p.2).1) =
          fun p ↦ ∑ h : H, if p.2 = h then (pi p.1 h).1 else 0 := by
        ext p; simp
      rw [heq]
      refine Finset.measurable_sum _ fun h _ ↦ Measurable.ite
        ((measurable_snd (measurableSet_singleton h)))
        ((hpi_meas h).comp measurable_fst) measurable_const
    have h_xt_eta : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        (closedLoopState (Xi := Xi) F hF pi x₁ ω t, (ω t).2) :=
      hx.prodMk (measurable_snd.comp (measurable_pi_apply t))
    exact measurable_const.mul (hc_joint.comp
      ((measurable_subtype_coe.comp hx).prodMk
        ((h_pi_pair.comp h_xt_eta).prodMk (measurable_fst.comp (measurable_pi_apply t)))))
  have hae_xi := ae_mem_Xi_paramProcessLaw hXi varpi hw hf hθ eta₁
  have hterm_bdd : ∀ t : ℕ, ∀ᵐ ω ∂(paramProcessLaw Xi f hw eta₁ θ),
      ‖term t ω‖ ≤ γ ^ t * max C 0 := by
    intro t
    filter_upwards [hae_xi] with ω hω
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
    have hc_le := (hC _ (closedLoopState (Xi := Xi) F hF pi x₁ ω t).2
      _ (pi (closedLoopState (Xi := Xi) F hF pi x₁ ω t) (ω t).2).2
      (ω t).1 (hω t)).trans (le_max_left C 0)
    exact mul_le_mul_of_nonneg_left hc_le (pow_nonneg hγ₀ t)
  have h_sum_lint : (∑' t : ℕ,
      ∫⁻ ω, ‖term t ω‖ₑ ∂(paramProcessLaw Xi f hw eta₁ θ)) ≠ ⊤ := by
    have h_le : (∑' t : ℕ, ∫⁻ ω, ‖term t ω‖ₑ ∂(paramProcessLaw Xi f hw eta₁ θ)) ≤
        ∑' t : ℕ, ENNReal.ofReal (γ ^ t * max C 0) := by
      refine tsum_le_tsum fun t ↦ ?_
      calc
        (∫⁻ ω, ‖term t ω‖ₑ ∂(paramProcessLaw Xi f hw eta₁ θ))
          ≤ ∫⁻ _, ENNReal.ofReal (γ ^ t * max C 0) ∂(paramProcessLaw Xi f hw eta₁ θ) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hterm_bdd t] with ω hω
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hω
        _ = ENNReal.ofReal (γ ^ t * max C 0) := by simp
    have h_fin : (∑' t : ℕ, ENNReal.ofReal (γ ^ t * max C 0)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) (le_max_right C 0))
        ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (max C 0))]
      exact ENNReal.ofReal_lt_top
    exact (h_le.trans_lt h_fin).ne
  have h_eq : (∫ ω, discountedReturn (Xi := Xi) c F hF pi γ x₁ ω
      ∂(paramProcessLaw Xi f hw eta₁ θ)) =
      ∑' t : ℕ, ∫ ω, term t ω ∂(paramProcessLaw Xi f hw eta₁ θ) := by
    change (∫ ω, ∑' t : ℕ, term t ω ∂(paramProcessLaw Xi f hw eta₁ θ)) =
      ∑' t : ℕ, ∫ ω, term t ω ∂(paramProcessLaw Xi f hw eta₁ θ)
    exact integral_tsum (fun t ↦ (hterm_meas t).aestronglyMeasurable) h_sum_lint
  rw [h_eq]
  refine tsum_congr fun t ↦ ?_
  exact integral_const_mul (γ ^ t) _

private lemma abs_stageExpect_le
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {C : ℝ} (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : X → H → U) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (t : ℕ) (x : X) (h : H) :
    |stageExpect c F hF varpi hw f pi θ t x h| ≤ max C 0 := by
  let _ : MeasurableSpace H := ⊤
  have _ := isProbabilityMeasure_paramProcessLaw varpi hw hf hθ h
  have hae := ae_mem_Xi_paramProcessLaw hXi varpi hw hf hθ h
  dsimp only [stageExpect]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (integrable_const (max C 0)) ?_).trans (by simp))
  filter_upwards [hae] with ω hω
  exact (hC _ (closedLoopState (Xi := Xi) F hF pi x ω t).2
    _ (pi (closedLoopState (Xi := Xi) F hF pi x ω t) (ω t).2).2
    (ω t).1 (hω t)).trans (le_max_left C 0)

private lemma stageExpect_eq_finiteHorizon
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {C : ℝ} (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (t : ℕ) (x : X) (h : H) :
    stageExpect c F hF varpi hw f pi θ t x h =
      ∑ eta : Fin (t + 1) → H,
        contextCylinderWeight varpi h t eta *
          ∫ xi, (∏ s : Fin (t + 1), f (eta s) θ (xi s)) *
            (let xt := finiteClosedLoopState (Xi := Xi) F hF pi x xi eta t (Nat.le_succ t);
              c xt.1 (pi xt (eta ⟨t, Nat.lt_succ_self t⟩)).1 (xi ⟨t, Nat.lt_succ_self t⟩))
            ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi) := by
  let _ : MeasurableSpace H := ⊤
  have h_eq_fn : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      let xt := closedLoopState (Xi := Xi) F hF pi x ω t;
      c xt.1 (pi xt (ω t).2).1 (ω t).1) =
      fun ω ↦
        (let xt := finiteClosedLoopState (Xi := Xi) F hF pi x
          (fun i : Fin (t + 1) ↦ (ω i.1).1) (fun i : Fin (t + 1) ↦ (ω i.1).2) t
          (Nat.le_succ t);
        c xt.1 (pi xt (ω t).2).1 (ω t).1) := by
    ext ω
    dsimp only
    rw [closedLoopState_eq_finite (Xi := Xi) F hF pi x (t + 1) ω t (Nat.le_succ t)]
  dsimp only [stageExpect]
  rw [h_eq_fn]
  simpa [smul_eq_mul] using integral_finiteHorizon_paramProcessLaw hXi hf hw h hθ t
    (fun xi eta ↦
      (let xt := finiteClosedLoopState (Xi := Xi) F hF pi x xi eta t (Nat.le_succ t);
      c xt.1 (pi xt (eta ⟨t, Nat.lt_succ_self t⟩)).1 (xi ⟨t, Nat.lt_succ_self t⟩)))
    (fun eta ↦ measurable_finiteStageCost c hc_joint F hF hF_joint hXi pi hpi_meas x eta
      ⟨t, Nat.lt_succ_self t⟩)
    ⟨max C 0, fun xi eta hxi ↦ by
      rw [Real.norm_eq_abs]
      exact (hC _
        (finiteClosedLoopState (Xi := Xi) F hF pi x xi eta t (Nat.le_succ t)).2
        _ (pi _ _).2 _ (hxi ⟨t, Nat.lt_succ_self t⟩)).trans (le_max_left C 0)⟩

private lemma measurable_stageExpect
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {C : ℝ} (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (t : ℕ) (h : H) :
    Measurable fun x : X ↦ stageExpect c F hF varpi hw f pi θ t x h := by
  have _ : SigmaFinite (Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi) := inferInstance
  have heq : (fun x : X ↦ stageExpect c F hF varpi hw f pi θ t x h) =
      fun x ↦ ∑ eta : Fin (t + 1) → H,
        contextCylinderWeight varpi h t eta *
          ∫ xi, (∏ s : Fin (t + 1), f (eta s) θ (xi s)) *
            (let xt := finiteClosedLoopState (Xi := Xi) F hF pi x xi eta t (Nat.le_succ t);
              c xt.1 (pi xt (eta ⟨t, Nat.lt_succ_self t⟩)).1 (xi ⟨t, Nat.lt_succ_self t⟩))
            ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi) :=
    funext fun x ↦ stageExpect_eq_finiteHorizon c hc_joint F hF hF_joint hXi varpi hw hf
      hC pi hpi_meas hθ t x h
  rw [heq]
  refine Finset.measurable_sum _ fun eta _ ↦ measurable_const.mul ?_
  have h_prod_m : Measurable (fun p : X × (Fin (t + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
      ∏ s : Fin (t + 1), f (eta s) θ (p.2 s)) :=
    Finset.measurable_prod _ fun s _ ↦
      (hf.1 (eta s) θ).comp ((measurable_pi_apply s).comp measurable_snd)
  have hx := measurable_finiteClosedLoopState_joint F hF hF_joint hXi pi hpi_meas eta t
    (Nat.le_succ t)
  have hu : Measurable (fun p : X × (Fin (t + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
      (pi (finiteClosedLoopState (Xi := Xi) F hF pi p.1 p.2 eta t (Nat.le_succ t))
        (eta ⟨t, Nat.lt_succ_self t⟩)).1) :=
    (hpi_meas (eta ⟨t, Nat.lt_succ_self t⟩)).comp hx
  have h_arg : Measurable (fun p : X × (Fin (t + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
      ((finiteClosedLoopState (Xi := Xi) F hF pi p.1 p.2 eta t (Nat.le_succ t)).1,
       ((pi (finiteClosedLoopState (Xi := Xi) F hF pi p.1 p.2 eta t (Nat.le_succ t))
         (eta ⟨t, Nat.lt_succ_self t⟩)).1,
        p.2 ⟨t, Nat.lt_succ_self t⟩))) :=
    (measurable_subtype_coe.comp hx).prodMk
      (hu.prodMk
        ((measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))).comp measurable_snd))
  exact (h_prod_m.mul (hc_joint.comp h_arg)).stronglyMeasurable.integral_prod_right'.measurable

private lemma stageExpect_zero
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {C : ℝ} (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (x : X) (h : H) :
    stageExpect c F hF varpi hw f pi θ 0 x h = ∫ ξ₀ in Xi, c x (pi x h) ξ₀ * f h θ ξ₀ := by
  have h_dens_int : Integrable (fun ξ ↦ f h θ ξ) (volume.restrict Xi) :=
    integrable_of_integral_eq_one (hf.2.2 h θ hθ)
  rw [stageExpect_eq_finiteHorizon c hc_joint F hF hF_joint hXi varpi hw hf
    hC pi hpi_meas hθ 0 x h]
  have h_only : ∀ eta : Fin (0 + 1) → H,
      contextCylinderWeight varpi h 0 eta *
        ∫ xi, (∏ s : Fin (0 + 1), f (eta s) θ (xi s)) *
          (let xt := finiteClosedLoopState (Xi := Xi) F hF pi x xi eta 0 (Nat.zero_le (0 + 1));
            c xt.1 (pi xt (eta ⟨0, Nat.lt_succ_self 0⟩)).1 (xi ⟨0, Nat.lt_succ_self 0⟩))
          ∂(Measure.pi fun _ : Fin (0 + 1) ↦ volume.restrict Xi) =
      if eta = fun _ : Fin (0 + 1) ↦ h then ∫ ξ₀ in Xi, c x (pi x h) ξ₀ * f h θ ξ₀ else 0 := by
    intro eta
    by_cases heta : eta = fun _ : Fin (0 + 1) ↦ h
    · rw [heta]
      simp only [contextCylinderWeight_def, ↓reduceIte, Finset.univ_eq_empty, Finset.prod_empty,
        one_mul, finiteClosedLoopState_zero]
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 1 ↦ volume.restrict Xi) 0
      rw [← hmp.symm.integral_comp'
        (g := fun xi : Fin (0 + 1) → EuclideanSpace ℝ (Fin dXi) ↦
          (∏ s : Fin (0 + 1), f h θ (xi s)) * c x.1 (pi x h).1 (xi ⟨0, Nat.lt_succ_self 0⟩))]
      rw [integral_prod _ (by
        have h_id : (fun p : EuclideanSpace ℝ (Fin dXi) ×
            (Fin 0 → EuclideanSpace ℝ (Fin dXi)) ↦
            (∏ s : Fin (0 + 1), f h θ ((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm p s)) *
            c x.1 (pi x h).1 ((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm p ⟨0, Nat.lt_succ_self 0⟩)) =
            fun p ↦ f h θ p.1 * c x.1 (pi x h).1 p.1 := by
          ext p
          simp
        rw [h_id]
        have h_bd : Integrable (fun ξ₀ ↦ f h θ ξ₀ * c x (pi x h) ξ₀) (volume.restrict Xi) := by
          refine ((h_dens_int).mul_const (max C 0)).mono'
            ((hf.1 h θ).aestronglyMeasurable.mul (hc_meas x (pi x h)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem hXi] with ξ₀ hξ₀
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.2.1 h θ ξ₀)]
          exact mul_le_mul_of_nonneg_left
            ((hC x.1 x.2 (pi x h).1 (pi x h).2 ξ₀ hξ₀).trans (le_max_left C 0))
            (hf.2.1 h θ ξ₀)
        exact h_bd.comp_fst (ν := Measure.pi fun _ : Fin 0 ↦ volume.restrict Xi))]
      rw [Measure.pi_of_empty]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, mul_comm]
    · have h0 : eta 0 ≠ h := fun h0 ↦ heta (funext fun i : Fin (0 + 1) ↦ by fin_cases i; exact h0)
      simp only [heta, ↓reduceIte, contextCylinderWeight_def, h0, zero_mul]
  simp only [h_only, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [Fintype H] [DecidableEq H] in
private lemma integrable_pi_density
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta) :
    ∀ (k : ℕ) (η'' : Fin k → H),
      Integrable (fun ξ : Fin k → EuclideanSpace ℝ (Fin dXi) ↦ ∏ r : Fin k, f (η'' r) θ (ξ r))
        (Measure.pi fun _ : Fin k ↦ volume.restrict Xi)
  | 0, _ => by simp
  | k + 1, η'' => by
    have hmpk := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ volume.restrict Xi) 0
    rw [← hmpk.symm.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm.measurableEmbedding]
    have h_sp : (fun p : EuclideanSpace ℝ (Fin dXi) × (Fin k → EuclideanSpace ℝ (Fin dXi)) ↦
        ∏ r : Fin (k + 1), f (η'' r) θ
          ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm p r)) =
        fun p ↦ f (η'' 0) θ p.1 * ∏ j : Fin k, f (η'' j.succ) θ (p.2 j) := by
      ext p; rw [Fin.prod_univ_succ]; simp
    dsimp only [Function.comp_def]; rw [h_sp]
    exact (integrable_of_integral_eq_one (hf.2.2 (η'' 0) θ hθ)).mul_prod
      (integrable_pi_density hf hθ k fun j ↦ η'' j.succ)

omit [Fintype H] [DecidableEq H] in
private lemma integral_pi_density_eq_one
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta) :
    ∀ (k : ℕ) (η'' : Fin k → H),
      (∫ ξ : Fin k → EuclideanSpace ℝ (Fin dXi), ∏ r : Fin k, f (η'' r) θ (ξ r)
        ∂(Measure.pi fun _ : Fin k ↦ volume.restrict Xi)) = 1
  | 0, _ => by
      rw [Measure.pi_of_empty]
      simp
  | k + 1, η'' => by
    have hmpk := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ volume.restrict Xi) 0
    rw [← hmpk.symm.integral_comp']
    have h_sp : (fun p : EuclideanSpace ℝ (Fin dXi) × (Fin k → EuclideanSpace ℝ (Fin dXi)) ↦
        ∏ r : Fin (k + 1), f (η'' r) θ
          ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm p r)) =
        fun p ↦ f (η'' 0) θ p.1 * ∏ j : Fin k, f (η'' j.succ) θ (p.2 j) := by
      ext p; rw [Fin.prod_univ_succ]; simp
    have h_int_p := (integrable_of_integral_eq_one (hf.2.2 (η'' 0) θ hθ)).mul_prod
      (integrable_pi_density hf hθ k fun j ↦ η'' j.succ)
    rw [h_sp, integral_prod _ h_int_p]
    simp_rw [integral_const_mul, integral_mul_const, hf.2.2 _ θ hθ,
      integral_pi_density_eq_one hf hθ k _, mul_one]

private lemma stageExpect_succ
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {C : ℝ} (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (t : ℕ) (x : X) (h : H) :
    stageExpect c F hF varpi hw f pi θ (t + 1) x h =
      ∫ ξ₀ in Xi,
        (∑ h' : H, varpi h h' *
          stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h') *
          f h θ ξ₀ := by
  let _ : MeasurableSpace H := ⊤
  have h_dens_int : Integrable (fun ξ ↦ f h θ ξ) (volume.restrict Xi) :=
    integrable_of_integral_eq_one (hf.2.2 h θ hθ)
  rw [stageExpect_eq_finiteHorizon c hc_joint F hF hF_joint hXi varpi hw hf hC pi hpi_meas hθ
    (t + 1) x h]
  let eH := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 2) ↦ H) 0).toEquiv.symm
  rw [← Equiv.sum_comp eH
    (fun eta : Fin (t + 2) → H ↦
      contextCylinderWeight varpi h (t + 1) eta *
        ∫ xi, (∏ s : Fin (t + 2), f (eta s) θ (xi s)) *
          (let xt := finiteClosedLoopState (Xi := Xi) F hF pi x xi eta (t + 1)
              (Nat.le_succ (t + 1));
            c xt.1 (pi xt (eta ⟨t + 1, Nat.lt_succ_self (t + 1)⟩)).1
              (xi ⟨t + 1, Nat.lt_succ_self (t + 1)⟩))
          ∂(Measure.pi fun _ : Fin (t + 2) ↦ volume.restrict Xi))]
  rw [Fintype.sum_prod_type]
  have h_only_h0 : ∀ h₀ : H,
      (∑ eta' : Fin (t + 1) → H,
        contextCylinderWeight varpi h (t + 1) (eH (h₀, eta')) *
          ∫ xi, (∏ s : Fin (t + 2), f (eH (h₀, eta') s) θ (xi s)) *
            (let xt := finiteClosedLoopState (Xi := Xi) F hF pi x xi (eH (h₀, eta')) (t + 1)
                (Nat.le_succ (t + 1));
              c xt.1 (pi xt (eH (h₀, eta') ⟨t + 1, Nat.lt_succ_self (t + 1)⟩)).1
                (xi ⟨t + 1, Nat.lt_succ_self (t + 1)⟩))
            ∂(Measure.pi fun _ : Fin (t + 2) ↦ volume.restrict Xi)) =
      if h₀ = h then
        ∑ eta' : Fin (t + 1) → H,
          varpi h (eta' 0) * contextCylinderWeight varpi (eta' 0) t eta' *
            ∫ ξ₀ in Xi, f h θ ξ₀ *
              ∫ xi_rest, (∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r)) *
                (let xt := finiteClosedLoopState (Xi := Xi) F hF pi
                    (nextState (Xi := Xi) F hF x (pi x h) ξ₀) xi_rest eta' t (Nat.le_succ t);
                  c xt.1 (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).1
                    (xi_rest ⟨t, Nat.lt_succ_self t⟩))
                ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi)
      else 0 := by
    intro h₀
    by_cases hh₀ : h₀ = h
    · rw [hh₀]
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun eta' _ ↦ ?_
      have hw_split : contextCylinderWeight varpi h (t + 1) (eH (h, eta')) =
          varpi h (eta' 0) * contextCylinderWeight varpi (eta' 0) t eta' := by
        simp [contextCylinderWeight_def, eH, Fin.prod_univ_succ]
      rw [hw_split]
      congr 1
      let eXi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 2) ↦ EuclideanSpace ℝ (Fin dXi)) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (t + 2) ↦ volume.restrict Xi) 0
      rw [← hmp.symm.integral_comp']
      have heH_succ : ∀ m : Fin (t + 1), eH (h, eta') m.succ = eta' m := fun m ↦ by
        dsimp only [eH]
        simp
      have hstate_shift : ∀ (ξ₀ : EuclideanSpace ℝ (Fin dXi))
          (xi_rest : Fin (t + 1) → EuclideanSpace ℝ (Fin dXi)) (k : ℕ) (hk : k ≤ t + 1),
          finiteClosedLoopState (Xi := Xi) F hF pi x (eXi.symm (ξ₀, xi_rest)) (eH (h, eta'))
            (k + 1) (Nat.succ_le_succ hk) =
          finiteClosedLoopState (Xi := Xi) F hF pi
            (nextState (Xi := Xi) F hF x (pi x h) ξ₀) xi_rest eta' k hk := by
        intro ξ₀ xi_rest k
        induction k with
        | zero => intro _; simp [finiteClosedLoopState_zero, finiteClosedLoopState_succ, eXi, eH]
        | succ k ih =>
          intro hk
          have hk' : k < t + 1 := Nat.lt_of_succ_le hk
          conv_lhs => rw [finiteClosedLoopState_succ]
          conv_rhs => rw [finiteClosedLoopState_succ]
          rw [ih hk'.le]
          have hidx : (⟨k + 1, Nat.succ_lt_succ hk'⟩ : Fin (t + 2)) =
              (⟨k, hk'⟩ : Fin (t + 1)).succ := rfl
          dsimp only [eXi]
          simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply, Fin.insertNth_zero, hidx, Fin.cons_succ, cast_eq,
            heH_succ]
      have h_int_prod : Integrable (fun p : EuclideanSpace ℝ (Fin dXi) ×
          (Fin (t + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
          (∏ s : Fin (t + 2), f (eH (h, eta') s) θ (eXi.symm p s)) *
            (let xt := finiteClosedLoopState (Xi := Xi) F hF pi x (eXi.symm p)
                (eH (h, eta')) (t + 1) (Nat.le_succ (t + 1));
              c xt.1 (pi xt (eH (h, eta') ⟨t + 1, Nat.lt_succ_self (t + 1)⟩)).1
                (eXi.symm p ⟨t + 1, Nat.lt_succ_self (t + 1)⟩)))
          ((volume.restrict Xi).prod (Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi)) := by
        have h_pm := h_dens_int.mul_prod (integrable_pi_density hf hθ (t + 1) eta')
        have h_meas_f : Measurable (fun p : EuclideanSpace ℝ (Fin dXi) ×
            (Fin (t + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
            (∏ s : Fin (t + 2), f (eH (h, eta') s) θ (eXi.symm p s)) *
              (let xt := finiteClosedLoopState (Xi := Xi) F hF pi x (eXi.symm p)
                  (eH (h, eta')) (t + 1) (Nat.le_succ (t + 1));
                c xt.1 (pi xt (eH (h, eta') ⟨t + 1, Nat.lt_succ_self (t + 1)⟩)).1
                  (eXi.symm p ⟨t + 1, Nat.lt_succ_self (t + 1)⟩))) :=
          (Finset.measurable_prod _ fun s _ ↦
            (hf.1 _ θ).comp ((measurable_pi_apply s).comp eXi.symm.measurable)).mul
            ((measurable_finiteStageCost c hc_joint F hF hF_joint hXi pi hpi_meas x
              (eH (h, eta')) ⟨t + 1, Nat.lt_succ_self (t + 1)⟩).comp eXi.symm.measurable)
        refine (h_pm.mul_const (max C 0)).mono' h_meas_f.aestronglyMeasurable ?_
        have hae_pi2 : ∀ᵐ p ∂((volume.restrict Xi).prod
            (Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi)),
            ∀ s : Fin (t + 2), eXi.symm p s ∈ Xi := by
          have hae_pi : ∀ᵐ xi ∂(Measure.pi fun _ : Fin (t + 2) ↦ volume.restrict Xi),
              xi ∈ Set.univ.pi (fun _ : Fin (t + 2) ↦ Xi) := by
            rw [ae_iff]
            have h_compl : {a : Fin (t + 2) → EuclideanSpace ℝ (Fin dXi) |
                a ∉ Set.univ.pi (fun _ : Fin (t + 2) ↦ Xi)} =
                ⋃ s : Fin (t + 2), {xi | xi s ∉ Xi} := by
              ext xi; simp
            rw [h_compl]
            refine measure_iUnion_null fun s ↦ ?_
            let S : Fin (t + 2) → Set (EuclideanSpace ℝ (Fin dXi)) :=
              fun r ↦ if r = s then Xiᶜ else Set.univ
            have h_eq_pi : {xi : Fin (t + 2) → EuclideanSpace ℝ (Fin dXi) | xi s ∉ Xi} =
                Set.univ.pi S := by
              ext xi; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, S]
              exact ⟨fun hs r ↦ by
                by_cases hrs : r = s
                · subst hrs; simp [hs]
                · simp [hrs],
                fun hall ↦ by simpa using hall s⟩
            rw [h_eq_pi, Measure.pi_pi]
            exact Finset.prod_eq_zero (Finset.mem_univ s)
              (by simp [S, Measure.restrict_apply hXi.compl])
          have h_meas_set : MeasurableSet (Set.univ.pi (fun _ : Fin (t + 2) ↦ Xi)) :=
            MeasurableSet.univ_pi fun _ ↦ hXi
          have h_pre : {a | eXi.symm a ∉ Set.univ.pi (fun _ : Fin (t + 2) ↦ Xi)} =
              eXi.symm ⁻¹' (Set.univ.pi (fun _ : Fin (t + 2) ↦ Xi))ᶜ := rfl
          have h_null : (Measure.pi fun _ : Fin (t + 2) ↦ volume.restrict Xi)
              (Set.univ.pi (fun _ : Fin (t + 2) ↦ Xi))ᶜ = 0 := by
            rw [Set.compl_def, ← ae_iff]; exact hae_pi
          have hae_mem : ∀ᵐ p ∂((volume.restrict Xi).prod
              (Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi)),
              eXi.symm p ∈ Set.univ.pi (fun _ : Fin (t + 2) ↦ Xi) :=
            ae_iff.mpr (by
              rw [h_pre,
                hmp.symm.measure_preimage h_meas_set.compl.nullMeasurableSet, h_null])
          filter_upwards [hae_mem] with p hp s
          exact hp s trivial
        filter_upwards [hae_pi2] with p hp
        have h_prod_eq : (∏ s : Fin (t + 2), f (eH (h, eta') s) θ (eXi.symm p s)) =
            f h θ p.1 * ∏ r : Fin (t + 1), f (eta' r) θ (p.2 r) := by
          rw [Fin.prod_univ_succ]; simp [eH, eXi]
        rw [Real.norm_eq_abs, abs_mul, h_prod_eq,
          abs_of_nonneg (mul_nonneg (hf.2.1 _ _ _) (Finset.prod_nonneg fun r _ ↦ hf.2.1 _ _ _))]
        let xt := finiteClosedLoopState (Xi := Xi) F hF pi x (eXi.symm p)
          (eH (h, eta')) (t + 1) (Nat.le_succ (t + 1))
        exact mul_le_mul_of_nonneg_left
          ((hC xt.1 xt.2 (pi xt (eH (h, eta') ⟨t + 1, Nat.lt_succ_self (t + 1)⟩)).1
            (pi xt (eH (h, eta') ⟨t + 1, Nat.lt_succ_self (t + 1)⟩)).2
            (eXi.symm p ⟨t + 1, Nat.lt_succ_self (t + 1)⟩)
            (hp ⟨t + 1, Nat.lt_succ_self (t + 1)⟩)).trans (le_max_left C 0))
          (mul_nonneg (hf.2.1 _ _ _) (Finset.prod_nonneg fun r _ ↦ hf.2.1 _ _ _))
      rw [integral_prod _ h_int_prod]
      refine setIntegral_congr_fun hXi fun ξ₀ _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun xi_rest ↦ ?_)
      dsimp only
      have h_prod_eq : (∏ s : Fin (t + 2), f (eH (h, eta') s) θ (eXi.symm (ξ₀, xi_rest) s)) =
          f h θ ξ₀ * ∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r) := by
        rw [Fin.prod_univ_succ]; simp [eH, eXi]
      have hidx_t : (⟨t + 1, Nat.lt_succ_self (t + 1)⟩ : Fin (t + 2)) =
          (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).succ := rfl
      rw [h_prod_eq, hstate_shift ξ₀ xi_rest t (Nat.le_succ t), mul_assoc]
      dsimp only [eXi]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_zero, hidx_t, Fin.cons_succ, cast_eq,
        heH_succ]
    · simp [contextCylinderWeight_def, eH, hh₀]
  simp_rw [h_only_h0]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h_int_swap : (∑ eta' : Fin (t + 1) → H,
      varpi h (eta' 0) * contextCylinderWeight varpi (eta' 0) t eta' *
        ∫ ξ₀ in Xi, f h θ ξ₀ *
          ∫ xi_rest, (∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r)) *
            (let xt := finiteClosedLoopState (Xi := Xi) F hF pi
                (nextState (Xi := Xi) F hF x (pi x h) ξ₀) xi_rest eta' t (Nat.le_succ t);
              c xt.1 (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).1
                (xi_rest ⟨t, Nat.lt_succ_self t⟩))
            ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi)) =
      ∫ ξ₀ in Xi, ∑ eta' : Fin (t + 1) → H,
        varpi h (eta' 0) * contextCylinderWeight varpi (eta' 0) t eta' *
          (f h θ ξ₀ *
            ∫ xi_rest, (∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r)) *
              (let xt := finiteClosedLoopState (Xi := Xi) F hF pi
                  (nextState (Xi := Xi) F hF x (pi x h) ξ₀) xi_rest eta' t (Nat.le_succ t);
                c xt.1 (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).1
                  (xi_rest ⟨t, Nat.lt_succ_self t⟩))
              ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi)) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finset_sum']
    · intro eta' _
      have _ : SigmaFinite (Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi) := inferInstance
      have h_inner_m : Measurable (fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
          ∫ xi_rest, (∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r)) *
            (let xt := finiteClosedLoopState (Xi := Xi) F hF pi
                (nextState (Xi := Xi) F hF x (pi x h) ξ₀) xi_rest eta' t (Nat.le_succ t);
              c xt.1 (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).1
                (xi_rest ⟨t, Nat.lt_succ_self t⟩))
            ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi)) := by
        have h_nx : Measurable fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
            nextState (Xi := Xi) F hF x (pi x h) ξ₀ :=
          measurable_nextState_comp F hF hF_joint hXi measurable_const measurable_const
            measurable_id
        have h_st : ∀ (k : ℕ) (hk : k ≤ t + 1),
            Measurable (fun p : EuclideanSpace ℝ (Fin dXi) ×
              (Fin (t + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
              finiteClosedLoopState (Xi := Xi) F hF pi
                (nextState (Xi := Xi) F hF x (pi x h) p.1) p.2 eta' k hk) := by
          intro k
          induction k with
          | zero =>
              intro _
              simp only [finiteClosedLoopState_zero]
              exact h_nx.comp measurable_fst
          | succ k ih =>
              intro hk
              have hk' : k < t + 1 := Nat.lt_of_succ_le hk
              have ih' := ih hk'.le
              have hu : Measurable (fun p : EuclideanSpace ℝ (Fin dXi) ×
                  (Fin (t + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
                  pi (finiteClosedLoopState (Xi := Xi) F hF pi
                    (nextState (Xi := Xi) F hF x (pi x h) p.1) p.2 eta' k hk'.le)
                    (eta' ⟨k, hk'⟩)) :=
                ((hpi_meas (eta' ⟨k, hk'⟩)).comp ih').subtype_mk
              simp only [finiteClosedLoopState_succ]
              exact measurable_nextState_comp F hF hF_joint hXi ih' hu
                ((measurable_pi_apply (⟨k, hk'⟩ : Fin (t + 1))).comp measurable_snd)
        have hx := h_st t (Nat.le_succ t)
        have hu : Measurable (fun p : EuclideanSpace ℝ (Fin dXi) ×
            (Fin (t + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
            (pi (finiteClosedLoopState (Xi := Xi) F hF pi
              (nextState (Xi := Xi) F hF x (pi x h) p.1) p.2 eta' t (Nat.le_succ t))
              (eta' ⟨t, Nat.lt_succ_self t⟩)).1) :=
          (hpi_meas (eta' ⟨t, Nat.lt_succ_self t⟩)).comp hx
        have h_arg : Measurable (fun p : EuclideanSpace ℝ (Fin dXi) ×
            (Fin (t + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
            ((finiteClosedLoopState (Xi := Xi) F hF pi
              (nextState (Xi := Xi) F hF x (pi x h) p.1) p.2 eta' t (Nat.le_succ t)).1,
             ((pi (finiteClosedLoopState (Xi := Xi) F hF pi
               (nextState (Xi := Xi) F hF x (pi x h) p.1) p.2 eta' t (Nat.le_succ t))
               (eta' ⟨t, Nat.lt_succ_self t⟩)).1,
              p.2 ⟨t, Nat.lt_succ_self t⟩))) :=
          (measurable_subtype_coe.comp hx).prodMk
            (hu.prodMk
              ((measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))).comp measurable_snd))
        exact ((Finset.measurable_prod _ fun r _ ↦
          (hf.1 _ θ).comp ((measurable_pi_apply r).comp measurable_snd)).mul
          (hc_joint.comp h_arg)).stronglyMeasurable.integral_prod_right'.measurable
      have h_m_eta : Measurable (fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
          ∫ xi_rest,
            varpi h (eta' 0) * contextCylinderWeight varpi (eta' 0) t eta' *
              (f h θ ξ₀ *
                ((∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r)) *
                  (let xt := finiteClosedLoopState (Xi := Xi) F hF pi
                      (nextState (Xi := Xi) F hF x (pi x h) ξ₀) xi_rest eta' t (Nat.le_succ t);
                    c xt.1 (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).1
                      (xi_rest ⟨t, Nat.lt_succ_self t⟩))))
            ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi)) := by
        simp_rw [integral_const_mul]
        exact measurable_const.mul ((hf.1 h θ).mul h_inner_m)
      refine ((h_dens_int.mul_const
        (|varpi h (eta' 0) * contextCylinderWeight varpi (eta' 0) t eta'| * max C 0)).mono'
        h_m_eta.aestronglyMeasurable ?_)
      filter_upwards [ae_restrict_mem hXi] with ξ₀ _
      have h_inner_abs : |∫ xi_rest, (∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r)) *
          (let xt := finiteClosedLoopState (Xi := Xi) F hF pi
              (nextState (Xi := Xi) F hF x (pi x h) ξ₀) xi_rest eta' t (Nat.le_succ t);
            c xt.1 (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).1
              (xi_rest ⟨t, Nat.lt_succ_self t⟩))
          ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi)| ≤ max C 0 := by
        have hae_r : ∀ᵐ xi_rest ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi),
            ∀ r : Fin (t + 1), xi_rest r ∈ Xi := by
          rw [ae_all_iff]; intro r; rw [ae_iff]
          let S : Fin (t + 1) → Set (EuclideanSpace ℝ (Fin dXi)) :=
            fun q ↦ if q = r then Xiᶜ else Set.univ
          have h_eq_pi : {xi_rest : Fin (t + 1) → EuclideanSpace ℝ (Fin dXi) |
              ¬ xi_rest r ∈ Xi} = Set.univ.pi S := by
            ext xi_rest
            simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, S]
            exact ⟨fun hr q ↦ by
              by_cases hqr : q = r
              · subst hqr; simp [hr]
              · simp [hqr],
              fun hall ↦ by simpa using hall r⟩
          rw [h_eq_pi, Measure.pi_pi]
          exact Finset.prod_eq_zero (Finset.mem_univ r)
            (by simp [S, Measure.restrict_apply hXi.compl])
        refine abs_integral_le_integral_abs.trans ?_
        simp_rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ hf.2.1 _ _ _)]
        refine (integral_mono_of_nonneg
          (g := fun xi_rest : Fin (t + 1) → EuclideanSpace ℝ (Fin dXi) ↦
            (∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r)) * max C 0)
          (ae_of_all _ fun xi_rest ↦ mul_nonneg
            (Finset.prod_nonneg fun r _ ↦ hf.2.1 _ _ _) (abs_nonneg _))
          ((integrable_pi_density hf hθ (t + 1) eta').mul_const (max C 0))
          (by
            filter_upwards [hae_r] with xi_rest hr
            let xt := finiteClosedLoopState (Xi := Xi) F hF pi
              (nextState (Xi := Xi) F hF x (pi x h) ξ₀)
              xi_rest eta' t (Nat.le_succ t)
            exact mul_le_mul_of_nonneg_left
              ((hC xt.1 xt.2 (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).1
                (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).2
                (xi_rest ⟨t, Nat.lt_succ_self t⟩) (hr ⟨t, Nat.lt_succ_self t⟩)).trans
                (le_max_left C 0))
              (Finset.prod_nonneg fun r _ ↦ hf.2.1 _ _ _))).trans ?_
        rw [integral_mul_const, integral_pi_density_eq_one hf hθ (t + 1) eta', one_mul]
      rw [Real.norm_eq_abs, integral_const_mul, integral_const_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hf.2.1 h θ ξ₀)]
      calc
        |varpi h (eta' 0)| * |contextCylinderWeight varpi (eta' 0) t eta'| *
            (f h θ ξ₀ * |∫ xi_rest, _ ∂_|)
          ≤ |varpi h (eta' 0)| * |contextCylinderWeight varpi (eta' 0) t eta'| *
              (f h θ ξ₀ * max C 0) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h_inner_abs (hf.2.1 h θ ξ₀))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = f h θ ξ₀ * (|varpi h (eta' 0)| * |contextCylinderWeight varpi (eta' 0) t eta'| *
              max C 0) := by ring
  rw [h_int_swap]
  refine setIntegral_congr_fun hXi fun ξ₀ _ ↦ ?_
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun eta' : Fin (t + 1) → H ↦ eta' 0),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  have h_grp : (∑ eta' ∈ Finset.univ.filter (fun eta' : Fin (t + 1) → H ↦ eta' 0 = h'),
      varpi h (eta' 0) * contextCylinderWeight varpi (eta' 0) t eta' *
        (f h θ ξ₀ *
          ∫ xi_rest, (∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r)) *
            (let xt := finiteClosedLoopState (Xi := Xi) F hF pi
                (nextState (Xi := Xi) F hF x (pi x h) ξ₀) xi_rest eta' t (Nat.le_succ t);
              c xt.1 (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).1
                (xi_rest ⟨t, Nat.lt_succ_self t⟩))
            ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi))) =
      varpi h h' *
        (∑ eta' : Fin (t + 1) → H,
          contextCylinderWeight varpi h' t eta' *
            ∫ xi_rest, (∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r)) *
              (let xt := finiteClosedLoopState (Xi := Xi) F hF pi
                  (nextState (Xi := Xi) F hF x (pi x h) ξ₀) xi_rest eta' t (Nat.le_succ t);
                c xt.1 (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).1
                  (xi_rest ⟨t, Nat.lt_succ_self t⟩))
              ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi)) * f h θ ξ₀ := by
    have h_all : (∑ eta' : Fin (t + 1) → H,
        contextCylinderWeight varpi h' t eta' *
          ∫ xi_rest, (∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r)) *
            (let xt := finiteClosedLoopState (Xi := Xi) F hF pi
                (nextState (Xi := Xi) F hF x (pi x h) ξ₀) xi_rest eta' t (Nat.le_succ t);
              c xt.1 (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).1
                (xi_rest ⟨t, Nat.lt_succ_self t⟩))
            ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi)) =
        ∑ eta' ∈ Finset.univ.filter (fun eta' : Fin (t + 1) → H ↦ eta' 0 = h'),
          contextCylinderWeight varpi h' t eta' *
            ∫ xi_rest, (∏ r : Fin (t + 1), f (eta' r) θ (xi_rest r)) *
              (let xt := finiteClosedLoopState (Xi := Xi) F hF pi
                  (nextState (Xi := Xi) F hF x (pi x h) ξ₀) xi_rest eta' t (Nat.le_succ t);
                c xt.1 (pi xt (eta' ⟨t, Nat.lt_succ_self t⟩)).1
                  (xi_rest ⟨t, Nat.lt_succ_self t⟩))
              ∂(Measure.pi fun _ : Fin (t + 1) ↦ volume.restrict Xi) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun eta' _ ↦ ?_
      by_cases h0 : eta' 0 = h' <;> simp [contextCylinderWeight_def, h0]
    rw [h_all, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun eta' heta' ↦ ?_
    have h0 : eta' 0 = h' := by simpa using (Finset.mem_filter.mp heta').2
    rw [h0]; ring
  rw [h_grp, ← stageExpect_eq_finiteHorizon c hc_joint F hF hF_joint hXi varpi hw hf
    hC pi hpi_meas hθ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h']

omit [Fintype H] [DecidableEq H] in
private lemma tsum_finset_sum' {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ}
    (hg : ∀ i ∈ s, Summable (g i)) :
    (∑' t : ℕ, ∑ i ∈ s, g i t) = ∑ i ∈ s, ∑' t : ℕ, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_s := hg a (Finset.mem_insert_self a s)
    have hs_s : Summable (fun t : ℕ ↦ ∑ i ∈ s, g i t) :=
      summable_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [ha_s.tsum_add hs_s, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma tsum_stageExpect_succ
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (x : X) (h : H) :
    (∑' t : ℕ, γ ^ t * stageExpect c F hF varpi hw f pi θ (t + 1) x h) =
      ∫ ξ₀ in Xi,
        (∑ h' : H, varpi h h' *
          ∑' t : ℕ, γ ^ t *
            stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h') *
          f h θ ξ₀ := by
  have h_dens_int : Integrable (fun ξ ↦ f h θ ξ) (volume.restrict Xi) :=
    integrable_of_integral_eq_one (hf.2.2 h θ hθ)
  have h_se_le := abs_stageExpect_le c F hF hXi varpi hw hf hC pi hθ
  simp_rw [stageExpect_succ c hc_joint F hF hF_joint hXi varpi hw hf hC pi hpi_meas hθ _ x h]
  have h_pull : (∑' t : ℕ, γ ^ t * ∫ ξ₀ in Xi,
      (∑ h' : H, varpi h h' *
        stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h') *
        f h θ ξ₀) =
      ∑' t : ℕ, ∫ ξ₀ in Xi, γ ^ t *
        ((∑ h' : H, varpi h h' *
          stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h') *
          f h θ ξ₀) :=
    tsum_congr fun t ↦ (integral_const_mul (γ ^ t) _).symm
  rw [h_pull, ← integral_tsum]
  · refine setIntegral_congr_fun hXi fun ξ₀ _ ↦ ?_
    have h_summ_h' : ∀ h' : H, Summable fun t : ℕ ↦
        varpi h h' *
          stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h' *
          γ ^ t := by
      intro h'
      refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (h_se_le t _ h') (abs_nonneg _)) (pow_nonneg hγ₀ t))
        ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (|varpi h h'| * max C 0))).of_norm
    have h_rw : (fun t : ℕ ↦ γ ^ t *
        ((∑ h' : H, varpi h h' *
          stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h') *
          f h θ ξ₀)) =
        fun t ↦ (∑ h' : H, varpi h h' *
          stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h' *
          γ ^ t) * f h θ ξ₀ := by
      ext t
      have h1 : (∑ h' : H, varpi h h' *
          stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h') *
          γ ^ t =
          ∑ h' : H, varpi h h' *
            stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h' *
            γ ^ t :=
        Finset.sum_mul Finset.univ _ (γ ^ t)
      calc
        γ ^ t * ((∑ h' : H, varpi h h' *
            stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h') *
            f h θ ξ₀)
          = ((∑ h' : H, varpi h h' *
              stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h') *
              γ ^ t) * f h θ ξ₀ := by ring
        _ = (∑ h' : H, varpi h h' *
              stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h' *
              γ ^ t) * f h θ ξ₀ := by rw [h1]
    rw [h_rw, tsum_mul_right, tsum_finset_sum' _ (fun h' _ ↦ h_summ_h' h')]
    congr 1
    refine Finset.sum_congr rfl fun h' _ ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun t ↦ by ring
  · intro t
    have h_nx : Measurable fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
        nextState (Xi := Xi) F hF x (pi x h) ξ₀ :=
      measurable_nextState_comp F hF hF_joint hXi measurable_const measurable_const measurable_id
    exact (measurable_const.mul ((Finset.measurable_sum _ fun h' _ ↦
      measurable_const.mul
        ((measurable_stageExpect c hc_joint F hF hF_joint hXi varpi hw hf hC pi hpi_meas hθ
          t h').comp h_nx)).mul (hf.1 h θ))).aestronglyMeasurable
  · have h_le_xi : (∑' t : ℕ, ∫⁻ ξ₀, ‖γ ^ t *
        ((∑ h' : H, varpi h h' *
          stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h') *
          f h θ ξ₀)‖ₑ ∂(volume.restrict Xi)) ≤
        ∑' t : ℕ, ENNReal.ofReal (γ ^ t * max C 0) := by
      refine tsum_le_tsum fun t ↦ ?_
      have h_pt_t : (∫⁻ ξ₀, ‖γ ^ t *
          ((∑ h' : H, varpi h h' *
            stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h') *
            f h θ ξ₀)‖ₑ ∂(volume.restrict Xi)) ≤
          ∫⁻ ξ₀, ENNReal.ofReal (γ ^ t * max C 0 * f h θ ξ₀) ∂(volume.restrict Xi) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hXi] with ξ₀ _
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t),
          abs_of_nonneg (hf.2.1 h θ ξ₀)]
        have h_sum_le : |∑ h' : H, varpi h h' *
            stageExpect c F hF varpi hw f pi θ t (nextState (Xi := Xi) F hF x (pi x h) ξ₀) h'| ≤
            max C 0 := by
          calc
            |∑ h' : H, varpi h h' * stageExpect c F hF varpi hw f pi θ t _ h'|
              ≤ ∑ h' : H, |varpi h h' * stageExpect c F hF varpi hw f pi θ t _ h'| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ h' : H, varpi h h' * max C 0 := by
                refine Finset.sum_le_sum fun h' _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (hw.1 h h')]
                exact mul_le_mul_of_nonneg_left (h_se_le t _ h') (hw.1 h h')
            _ = (∑ h' : H, varpi h h') * max C 0 := (Finset.sum_mul _ _ _).symm
            _ = max C 0 := by rw [hw.2 h, one_mul]
        calc
          γ ^ t * (|∑ h' : H, varpi h h' * stageExpect c F hF varpi hw f pi θ t _ h'| * f h θ ξ₀)
            ≤ γ ^ t * (max C 0 * f h θ ξ₀) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h_sum_le (hf.2.1 h θ ξ₀)) (pow_nonneg hγ₀ t)
          _ = γ ^ t * max C 0 * f h θ ξ₀ := by ring
      refine h_pt_t.trans_eq ?_
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((h_dens_int).const_mul (γ ^ t * max C 0))
        (ae_of_all _ fun ξ₀ ↦ mul_nonneg
          (mul_nonneg (pow_nonneg hγ₀ t) (le_max_right C 0)) (hf.2.1 h θ ξ₀)),
        integral_const_mul, hf.2.2 h θ hθ, mul_one]
    have h_fin_xi : (∑' t : ℕ, ENNReal.ofReal (γ ^ t * max C 0)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) (le_max_right C 0))
        ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (max C 0))]
      exact ENNReal.ofReal_lt_top
    exact (h_le_xi.trans_lt h_fin_xi).ne

/-- Value-function expectation representation $V_\theta^\pi(x_1, \eta_1) =
\mathbb{E}_{\mathbb{P}_\theta}[W^\pi(x_1, \eta_1)]$ (line 1071). -/
theorem policyValue_eq_integral_discountedReturn
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (pi x h))
    (x₁ : X) (eta₁ : H) :
    let _ : MeasurableSpace H := ⊤
    (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
      pi hθ hpol_meas).1 (DiscreteSpace.mk (x₁, eta₁)) =
    ∫ ω, discountedReturn (Xi := Xi) c F hF pi γ x₁ ω
      ∂(paramProcessLaw Xi f hw eta₁ θ) := by
  let _ : MeasurableSpace H := ⊤
  have h_se_le := abs_stageExpect_le c F hF hXi varpi hw hf hC pi hθ
  have h_dens_int : ∀ h' : H, Integrable (fun ξ ↦ f h' θ ξ) (volume.restrict Xi) :=
    fun h' ↦ integrable_of_integral_eq_one (hf.2.2 h' θ hθ)
  let W_fn : X × H → ℝ := fun xh ↦
    ∫ ω, discountedReturn (Xi := Xi) c F hF pi γ xh.1 ω
      ∂(paramProcessLaw Xi f hw xh.2 θ)
  have hW_tsum : ∀ x h, W_fn (x, h) = ∑' t : ℕ, γ ^ t * stageExpect c F hF varpi hw f pi θ t x h :=
    fun x h ↦ integral_discountedReturn_eq_tsum c hc_joint F hF hF_joint hXi varpi hw hf
      γ C hγ₀ hγ₁ hC pi hpi_meas hθ x h
  have hW_bdd : ∀ xh : X × H, |W_fn xh| ≤ max C 0 / (1 - γ) := by
    intro ⟨x, h⟩
    rw [hW_tsum x h]
    have h_summ : Summable fun t : ℕ ↦ γ ^ t * max C 0 :=
      (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (max C 0)
    have h_summ_abs : Summable fun t : ℕ ↦ γ ^ t * |stageExpect c F hF varpi hw f pi θ t x h| :=
      Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) (abs_nonneg _))
        (fun t ↦ mul_le_mul_of_nonneg_left (h_se_le t x h) (pow_nonneg hγ₀ t)) h_summ
    have h_norm := norm_tsum_le_tsum_norm (f := fun t : ℕ ↦
      γ ^ t * stageExpect c F hF varpi hw f pi θ t x h)
      (h_summ_abs.congr fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)])
    simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ _)] at h_norm
    refine h_norm.trans ((h_summ_abs.tsum_mono h_summ
      fun t ↦ mul_le_mul_of_nonneg_left (h_se_le t x h) (pow_nonneg hγ₀ t)).trans ?_)
    rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_mul_inv, mul_comm]
  have hW_meas : ∀ h : H, Measurable fun x : X ↦ W_fn (x, h) := by
    intro h
    have heq : (fun x : X ↦ W_fn (x, h)) =
        fun x ↦ ∑' t : ℕ, γ ^ t * stageExpect c F hF varpi hw f pi θ t x h :=
      funext fun x ↦ hW_tsum x h
    rw [heq]
    exact Measurable.tsum fun t ↦
      measurable_const.mul
        (measurable_stageExpect c hc_joint F hF hF_joint hXi varpi hw hf hC pi hpi_meas hθ t h)
  let W : BoundedContextFun X H :=
    mkBoundedContext W_fn (C := max C 0 / (1 - γ)) hW_bdd hW_meas
  have hW_fp : Function.IsFixedPt
      (policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC pi hθ hpol_meas) W := by
    ext d
    rw [policyBellmanOp_apply, bellmanActionVal_def]
    change bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ W
      d.as.1 d.as.2 (pi d.as.1 d.as.2) = W_fn d.as
    rw [bellmanActionVal_def]
    set x := d.as.1
    set h := d.as.2
    have h_summ : Summable fun t : ℕ ↦ γ ^ t * stageExpect c F hF varpi hw f pi θ t x h :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
          exact mul_le_mul_of_nonneg_left (h_se_le t x h) (pow_nonneg hγ₀ t))
        ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (max C 0))).of_norm
    dsimp only [W]
    simp only [stageContinuation_def, mkBoundedContext_apply]
    rw [hW_tsum x h, h_summ.tsum_eq_zero_add, pow_zero, one_mul,
      stageExpect_zero c hc_joint F hF hF_joint hXi varpi hw hf hC hc_meas pi hpi_meas hθ x h]
    simp_rw [pow_succ', mul_assoc]
    rw [tsum_mul_left,
      tsum_stageExpect_succ c hc_joint F hF hF_joint hXi varpi hw hf γ C hγ₀ hγ₁ hC
        pi hpi_meas hθ x h]
    simp_rw [← hW_tsum]
    rw [← integral_const_mul, ← integral_add]
    · refine setIntegral_congr_fun hXi fun ξ₀ _ ↦ ?_
      ring
    · refine ((h_dens_int h).const_mul (max C 0)).mono'
        ((hc_meas x (pi x h)).aestronglyMeasurable.mul (hf.1 h θ).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hXi] with ξ₀ hξ₀
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.2.1 h θ ξ₀)]
      exact mul_le_mul_of_nonneg_right
        ((hC x.1 x.2 (pi x h).1 (pi x h).2 ξ₀ hξ₀).trans (le_max_left C 0)) (hf.2.1 h θ ξ₀)
    · have h_nx : Measurable fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
          nextState (Xi := Xi) F hF x (pi x h) ξ₀ :=
        measurable_nextState_comp F hF hF_joint hXi measurable_const measurable_const measurable_id
      have h_m_term : Measurable fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
          γ * ((∑ h' : H, varpi h h' * W_fn (nextState (Xi := Xi) F hF x (pi x h) ξ₀, h')) *
            f h θ ξ₀) :=
        measurable_const.mul ((Finset.measurable_sum Finset.univ fun h' _ ↦
          measurable_const.mul ((hW_meas h').comp h_nx)).mul (hf.1 h θ))
      refine ((h_dens_int h).mul_const (γ * (max C 0 / (1 - γ)))).mono'
        h_m_term.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hXi] with ξ₀ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hγ₀, abs_of_nonneg (hf.2.1 h θ ξ₀)]
      have h_sum_w : |∑ h' : H, varpi h h' * W_fn (nextState (Xi := Xi) F hF x (pi x h) ξ₀, h')| ≤
          max C 0 / (1 - γ) := by
        calc
          |∑ h' : H, varpi h h' * W_fn _|
            ≤ ∑ h' : H, |varpi h h' * W_fn _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ h' : H, varpi h h' * (max C 0 / (1 - γ)) := by
              refine Finset.sum_le_sum fun h' _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hw.1 h h')]
              exact mul_le_mul_of_nonneg_left (hW_bdd _) (hw.1 h h')
          _ = max C 0 / (1 - γ) := by rw [← Finset.sum_mul, hw.2 h, one_mul]
      calc
        γ * (|∑ h' : H, varpi h h' * W_fn _| * f h θ ξ₀)
          ≤ γ * ((max C 0 / (1 - γ)) * f h θ ξ₀) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h_sum_w (hf.2.1 h θ ξ₀)) hγ₀
        _ = f h θ ξ₀ * (γ * (max C 0 / (1 - γ))) := by ring
  have hcontr := contractingWith_policyBellmanOp
    c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ hpol_meas
  have hdist_le : dist W
      (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ hpol_meas) ≤
      γ * dist W
        (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ hpol_meas) := by
    conv_lhs =>
      rw [← hW_fp, ← policyBellmanOp_policyValue
        c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ hpol_meas]
    exact hcontr.dist_le_mul W _
  have hnn : 0 ≤ dist W
      (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ hpol_meas) :=
    dist_nonneg
  have hWeq : W =
      policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ hpol_meas :=
    dist_eq_zero.mp (by nlinarith)
  rw [← hWeq]
  rfl

end PolicyDifferentiability

end Papers.arxiv_2602_22047
