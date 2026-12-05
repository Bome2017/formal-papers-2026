module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongseok Namkoong, "Local Sensitivity Under
   Transport Restrictions", arXiv:2606.04276, https://arxiv.org/abs/2606.04276. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04276.CausalGradient
public import Papers.arxiv_2606_04276.InductiveBias

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Unobserved Confounding Subspace, Overlap Equivalence, and Worst-Case Confounder

This module formalizes the core unobserved confounding results of Subsection 3.2 (`sec:confounding`)
of `causal.tex` under standard Lean axioms:

1. **Confounding velocity class and treated sub-probability measure (`eq:conf-class`)**:
   `confoundingSubspace P₀` collects $L^2(P_0)$ velocity fields $(0, v_y)$ supported on the
   treated $\{A = 1\}$, `treatedSubMeasure P₀` is the treated restriction $P_0^{(1)} =
   P_0|_{\{A = 1\}}$, `confoundingSubspace_eq_treated_energy` verifies the budget identity
   $\|v\|_{L^2(P_0)}^2 = \mathbb{E}_{P_0}[A v_y^2] = \|v_y\|_{L^2(P_0^{(1)})}^2$, and
   `confoundingSubspaceLinearEquiv` establishes the isometric isomorphism
   $\mathcal{T}_{\mathrm{conf}} \simeq L^2(P_0^{(1)})$.
2. **First-order confounding effect (`eq:conf-change`) and worst-case confounder
   (`eq:conf-worst`)**: `condExp_trtInd_mul_eq_propensity_mul_condExp_treated` proves the
   treated-arm Bayes identity $\mathbb{E}_{P_0}[A f \mid X] = \pi_0(X)\mathbb{E}_{P_0^{(1)}}[f
   \mid X]$, `pairing_causalEIFGradLp_confounding` proves the propensity-cancelling chain
   $\langle \nabla \psi, v \rangle_{L^2(P_0)} = \mathbb{E}_{P_0}[(A/\pi_0) v_y] =
   \mathbb{E}_{P_0}[\mathbb{E}_{P_0^{(1)}}[v_y \mid X]]$, while
   `localSensitivity_confoundingSubspace_sq` and `localSensitivity_confoundingSubspace_attained`
   prove $\mathsf{S}(\theta; \mathcal{T}_{\mathrm{conf}}) = \sqrt{\mathbb{E}_{P_0}[1/\pi_0]}$
   attained uniquely (up to positive scaling) by $v_y^\star \propto 1/\pi_0$ on $\{A = 1\}$.

Overlap heterogeneity amplification (`eq:conf-amp`), structural outcome rigidity
(`eq:conf-rigid`), and variance-vs-confounding decoupling are formalized downstream in
`Papers/arxiv_2606_04276/ConfoundingRigidity.lean`.

## Main declarations

- `Papers.arxiv_2606_04276.confoundingSubspace`,
  `Papers.arxiv_2606_04276.treatedSubMeasure`,
  `Papers.arxiv_2606_04276.isClosed_confoundingSubspace`,
  `Papers.arxiv_2606_04276.confoundingSubspace_eq_treated_energy`,
  `Papers.arxiv_2606_04276.confoundingSubspaceLinearEquiv`.
- `Papers.arxiv_2606_04276.condExp_trtInd_mul_eq_propensity_mul_condExp_treated`,
  `Papers.arxiv_2606_04276.pairing_causalEIFGradLp_confounding`,
  `Papers.arxiv_2606_04276.worstConfounderLp`,
  `Papers.arxiv_2606_04276.localSensitivity_confoundingSubspace_sq`,
  `Papers.arxiv_2606_04276.localSensitivity_confoundingSubspace_attained`.

## Source correspondence

Source: `causal.tex`.

- `\label{sec:confounding}`, `\label{eq:conf-class}`: `confoundingSubspace`,
  `treatedSubMeasure`, `isClosed_confoundingSubspace`, `confoundingSubspace_eq_treated_energy`,
  `confoundingSubspaceLinearEquiv`.
- `\label{eq:conf-change}`: `condExp_trtInd_mul_eq_propensity_mul_condExp_treated`,
  `pairing_causalEIFGradLp_confounding`.
- `\label{eq:conf-worst}`: `worstConfounderLp`, `localSensitivity_confoundingSubspace_sq`,
  `localSensitivity_confoundingSubspace_attained`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal Gradient InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2606_04276

section ConfoundingSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- Treated event
$\{o = (x, a, y) \in E \times \mathrm{Bool} \times \mathbb{R} : a = \mathrm{true}\}$. -/
def treatedSet (E : Type*) : Set (E × Bool × ℝ) := {o | o.2.1 = true}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
/-- Definitional unfolding of `treatedSet`. -/
lemma treatedSet_def (E : Type*) : treatedSet E = {o : E × Bool × ℝ | o.2.1 = true} := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Measurability of `treatedSet E`. -/
theorem measurableSet_treatedSet : MeasurableSet (treatedSet E) :=
  (measurable_fst.comp measurable_snd) (measurableSet_singleton true)

/-- Treated sub-probability measure $P_0^{(1)} = P_0|_{\{A = 1\}}$. -/
def treatedSubMeasure (P₀ : Measure (E × Bool × ℝ)) : Measure (E × Bool × ℝ) :=
  P₀.restrict (treatedSet E)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Definitional unfolding of `treatedSubMeasure`. -/
lemma treatedSubMeasure_def (P₀ : Measure (E × Bool × ℝ)) :
    treatedSubMeasure P₀ = P₀.restrict (treatedSet E) := rfl

instance instIsFiniteMeasureTreatedSubMeasure (P₀ : Measure (E × Bool × ℝ))
    [IsFiniteMeasure P₀] : IsFiniteMeasure (treatedSubMeasure P₀) := by
  rw [treatedSubMeasure_def]
  infer_instance

/-- **Confounding velocity subspace** $\mathcal{T}_{\mathrm{conf}}$ (`eq:conf-class`):
$L^2(P_0)$ velocity fields $v = (0, v_y)$ displacing only the response coordinate $y$ and supported
$P_0$-a.e. on the treated $\{A = 1\}$. -/
def confoundingSubspace (P₀ : Measure (E × Bool × ℝ)) :
    Submodule ℝ (Lp (WithLp 2 (E × ℝ)) 2 P₀) where
  carrier :=
    {v | ∀ᵐ o ∂P₀, (WithLp.ofLp (v o)).1 = 0 ∧ (o.2.1 = false → (WithLp.ofLp (v o)).2 = 0)}
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, Lp.coeFn_add u v] with o ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ hadd
    simp only [hadd, Pi.add_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
    exact ⟨by rw [hu1, hv1, add_zero], fun hfalse ↦ by rw [hu2 hfalse, hv2 hfalse, add_zero]⟩
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (WithLp 2 (E × ℝ)) 2 P₀] with o ho
    change (WithLp.ofLp ((0 : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).1 = 0 ∧
      (o.2.1 = false → (WithLp.ofLp ((0 : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).2 = 0)
    rw [ho]
    simp
  smul_mem' c {v} hv := by
    filter_upwards [hv, Lp.coeFn_smul c v] with o ⟨hv1, hv2⟩ hsm
    change (WithLp.ofLp ((c • v : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).1 = 0 ∧
      (o.2.1 = false → (WithLp.ofLp ((c • v : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).2 = 0)
    rw [hsm, Pi.smul_apply, WithLp.ofLp_smul]
    exact ⟨by change c • (WithLp.ofLp (v o)).1 = 0; rw [hv1, smul_zero],
      fun hfalse ↦ by change c • (WithLp.ofLp (v o)).2 = 0; rw [hv2 hfalse, smul_zero]⟩

omit [CompleteSpace E] in
/-- Definitional unfolding of `confoundingSubspace`. -/
lemma confoundingSubspace_def (P₀ : Measure (E × Bool × ℝ)) :
    (confoundingSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) =
      {v | ∀ᵐ o ∂P₀, (WithLp.ofLp (v o)).1 = 0 ∧ (o.2.1 = false → (WithLp.ofLp (v o)).2 = 0)} :=
  rfl

omit [CompleteSpace E] in
@[simp, grind =]
theorem mem_confoundingSubspace_iff {P₀ : Measure (E × Bool × ℝ)}
    {v : Lp (WithLp 2 (E × ℝ)) 2 P₀} :
    v ∈ confoundingSubspace P₀ ↔
      ∀ᵐ o ∂P₀, (WithLp.ofLp (v o)).1 = 0 ∧ (o.2.1 = false → (WithLp.ofLp (v o)).2 = 0) :=
  Iff.rfl

/-- Pointwise projection of a spatial velocity $(v_x, v_y)$ onto the confounding coordinate space
$\{0\} \times \mathbf{1}_{\{a = 1\}} \mathbb{R}$. -/
def projConfoundingVec (a : Bool) (z : WithLp 2 (E × ℝ)) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (0, if a then (WithLp.ofLp z).2 else 0)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
@[simp]
theorem projConfoundingVec_fst (a : Bool) (z : WithLp 2 (E × ℝ)) :
    (projConfoundingVec a z).fst = 0 := rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
theorem projConfoundingVec_ofLp_fst (a : Bool) (z : WithLp 2 (E × ℝ)) :
    (WithLp.ofLp (projConfoundingVec a z)).1 = 0 := rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
@[simp]
theorem projConfoundingVec_snd (a : Bool) (z : WithLp 2 (E × ℝ)) :
    (projConfoundingVec a z).snd = if a then z.snd else 0 := rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
theorem projConfoundingVec_ofLp_snd (a : Bool) (z : WithLp 2 (E × ℝ)) :
    (WithLp.ofLp (projConfoundingVec a z)).2 = if a then (WithLp.ofLp z).2 else 0 := rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
@[simp]
theorem projConfoundingVec_add (a : Bool) (z w : WithLp 2 (E × ℝ)) :
    projConfoundingVec a (z + w) = projConfoundingVec a z + projConfoundingVec a w := by
  apply WithLp.ofLp_injective
  ext <;> cases a <;> simp [projConfoundingVec]

omit [CompleteSpace E] [MeasurableSpace E] in
@[simp]
theorem projConfoundingVec_smul (a : Bool) (c : ℝ) (z : WithLp 2 (E × ℝ)) :
    projConfoundingVec a (c • z) = c • projConfoundingVec a z := by
  apply WithLp.ofLp_injective
  ext <;> cases a <;> simp [projConfoundingVec]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
theorem norm_projConfoundingVec_le (a : Bool) (z : WithLp 2 (E × ℝ)) :
    ‖projConfoundingVec a z‖ ≤ ‖z‖ := by
  have hsq : ‖projConfoundingVec a z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp (projConfoundingVec a z)).1‖ ^ 2 +
        ‖(WithLp.ofLp (projConfoundingVec a z)).2‖ ^ 2 ≤
      ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2
    rw [projConfoundingVec_ofLp_fst, projConfoundingVec_ofLp_snd, norm_zero,
      zero_pow two_ne_zero, zero_add]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity
    · simp only [↓reduceIte, le_add_iff_nonneg_left]
      exact sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Continuous linear orthogonal projection $P_{\mathrm{conf}} : L^2(P_0) \to L^2(P_0)$ onto
`confoundingSubspace P₀`. -/
def projConfoundingCLM [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ)) :
    Lp (WithLp 2 (E × ℝ)) 2 P₀ →L[ℝ] Lp (WithLp 2 (E × ℝ)) 2 P₀ :=
  let T : Lp (WithLp 2 (E × ℝ)) 2 P₀ → Lp (WithLp 2 (E × ℝ)) 2 P₀ := fun v ↦
    have hmem : MemLp (fun o ↦ projConfoundingVec o.2.1 (v o)) 2 P₀ := by
      refine (Lp.memLp v).of_le_mul (c := (1 : ℝ)) ?_ (Eventually.of_forall fun o ↦ ?_)
      · have hv_meas : Measurable (fun o ↦ WithLp.ofLp (v o)) :=
          (WithLp.measurable_ofLp 2 (E × ℝ)).comp (Lp.stronglyMeasurable v).measurable
        have hite : Measurable (fun o : E × Bool × ℝ ↦
            if o.2.1 then (WithLp.ofLp (v o)).2 else 0) :=
          Measurable.ite measurableSet_treatedSet (measurable_snd.comp hv_meas) measurable_const
        exact ((WithLp.measurable_toLp 2 (E × ℝ)).comp
          (measurable_const.prodMk hite)).aestronglyMeasurable
      · simpa only [one_mul] using norm_projConfoundingVec_le o.2.1 (v o)
    hmem.toLp (fun o ↦ projConfoundingVec o.2.1 (v o))
  have hT_ae (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
      (T v : E × Bool × ℝ → WithLp 2 (E × ℝ)) =ᵐ[P₀]
        fun o ↦ projConfoundingVec o.2.1 (v o) :=
    MemLp.coeFn_toLp _
  let L : Lp (WithLp 2 (E × ℝ)) 2 P₀ →ₗ[ℝ] Lp (WithLp 2 (E × ℝ)) 2 P₀ :=
    { toFun := T
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [hT_ae (u + v), hT_ae u, hT_ae v, Lp.coeFn_add u v,
          Lp.coeFn_add (T u) (T v)] with o huv hu hv hadd1 hadd2
        rw [huv, hadd2, Pi.add_apply, hu, hv, hadd1, Pi.add_apply, projConfoundingVec_add]
      map_smul' := fun c v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [hT_ae (c • v), hT_ae v, Lp.coeFn_smul c v,
          Lp.coeFn_smul c (T v)] with o hcv hv hsm1 hsm2
        simp only [RingHom.id_apply]
        rw [hcv, hsm2, Pi.smul_apply, hv, hsm1, Pi.smul_apply, projConfoundingVec_smul] }
  LinearMap.mkContinuous L 1 (fun v ↦ by
    rw [one_mul]
    have hnorm : eLpNorm (T v) 2 P₀ ≤ eLpNorm v 2 P₀ := by
      calc eLpNorm (T v) 2 P₀
          = eLpNorm (fun o ↦ projConfoundingVec o.2.1 (v o)) 2 P₀ :=
            eLpNorm_congr_ae (hT_ae v)
        _ ≤ eLpNorm (v : E × Bool × ℝ → WithLp 2 (E × ℝ)) 2 P₀ := by
            refine eLpNorm_mono_ae ?_ (Eventually.of_forall fun o ↦
              norm_projConfoundingVec_le o.2.1 (v o))
            have hv_meas : Measurable (fun o ↦ WithLp.ofLp (v o)) :=
              (WithLp.measurable_ofLp 2 (E × ℝ)).comp (Lp.stronglyMeasurable v).measurable
            have hite : Measurable (fun o : E × Bool × ℝ ↦
                if o.2.1 then (WithLp.ofLp (v o)).2 else 0) :=
              Measurable.ite measurableSet_treatedSet (measurable_snd.comp hv_meas) measurable_const
            exact ((WithLp.measurable_toLp 2 (E × ℝ)).comp
              (measurable_const.prodMk hite)).aestronglyMeasurable
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) hnorm)

omit [CompleteSpace E] in
theorem coeFn_projConfoundingCLM [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ))
    (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    (projConfoundingCLM P₀ v : E × Bool × ℝ → WithLp 2 (E × ℝ)) =ᵐ[P₀]
      fun o ↦ projConfoundingVec o.2.1 (v o) := by
  dsimp only [projConfoundingCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

omit [CompleteSpace E] in
theorem projConfoundingCLM_mem [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ))
    (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    projConfoundingCLM P₀ v ∈ confoundingSubspace P₀ := by
  rw [mem_confoundingSubspace_iff]
  filter_upwards [coeFn_projConfoundingCLM P₀ v] with o ho
  rw [ho, projConfoundingVec_ofLp_fst, projConfoundingVec_ofLp_snd]
  exact ⟨rfl, fun hfalse ↦ by simp [hfalse]⟩

omit [CompleteSpace E] in
theorem projConfoundingCLM_eq_self_iff [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ))
    (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    projConfoundingCLM P₀ v = v ↔ v ∈ confoundingSubspace P₀ := by
  rw [mem_confoundingSubspace_iff, Lp.ext_iff]
  constructor
  · intro h
    filter_upwards [h, coeFn_projConfoundingCLM P₀ v] with o ho1 ho2
    have h0 : projConfoundingVec o.2.1 (v o) = v o := ho2.symm.trans ho1
    have h1 : (WithLp.ofLp (projConfoundingVec o.2.1 (v o))).1 = (WithLp.ofLp (v o)).1 :=
      congrArg (fun u ↦ (WithLp.ofLp u).1) h0
    have h2 : (WithLp.ofLp (projConfoundingVec o.2.1 (v o))).2 = (WithLp.ofLp (v o)).2 :=
      congrArg (fun u ↦ (WithLp.ofLp u).2) h0
    refine ⟨h1.symm, fun hfalse ↦ ?_⟩
    simp [hfalse] at h2
    exact h2.symm
  · intro h
    filter_upwards [h, coeFn_projConfoundingCLM P₀ v] with o ⟨ho1, ho2⟩ hp
    refine hp.trans ?_
    apply WithLp.ofLp_injective
    ext
    · exact ho1.symm
    · cases hb : o.2.1
      · change (if false = true then (WithLp.ofLp (v o)).2 else 0) = (WithLp.ofLp (v o)).2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true)]
        exact (ho2 hb).symm
      · change (if true = true then (WithLp.ofLp (v o)).2 else 0) = (WithLp.ofLp (v o)).2
        simp

omit [CompleteSpace E] in
/-- Closedness of `confoundingSubspace P₀` in $L^2(P_0)$. -/
theorem isClosed_confoundingSubspace [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ)) :
    IsClosed (confoundingSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) := by
  have heq : (confoundingSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) =
      {v | projConfoundingCLM P₀ v = v} := by
    ext v
    exact (projConfoundingCLM_eq_self_iff P₀ v).symm
  rw [heq]
  exact isClosed_eq (projConfoundingCLM P₀).continuous continuous_id

instance instCompleteSpaceConfoundingSubspace [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ)) :
    CompleteSpace (confoundingSubspace P₀) :=
  (isClosed_confoundingSubspace P₀).completeSpace_coe

/-- Orthogonal projection onto `confoundingSubspace P₀` equals `projConfoundingCLM P₀`. -/
theorem starProjection_confoundingSubspace [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ))
    (γ : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    (confoundingSubspace P₀).starProjection γ = projConfoundingCLM P₀ γ := by
  refine (confoundingSubspace P₀).eq_starProjection_of_mem_orthogonal
    (projConfoundingCLM_mem P₀ γ) ?_
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [L2.inner_def]
  have hae : (fun o ↦ inner ℝ (w o) ((γ - projConfoundingCLM P₀ γ : Lp _ 2 P₀) o)) =ᵐ[P₀]
      fun _ ↦ 0 := by
    filter_upwards [hw, Lp.coeFn_sub γ (projConfoundingCLM P₀ γ),
      coeFn_projConfoundingCLM P₀ γ] with o ⟨hw1, hw2⟩ hsub hp
    rw [hsub, Pi.sub_apply, hp, real_inner_comm, WithLp.prod_inner_apply]
    change inner ℝ (WithLp.ofLp (γ o - projConfoundingVec o.2.1 (γ o))).1 (WithLp.ofLp (w o)).1 +
        inner ℝ (WithLp.ofLp (γ o - projConfoundingVec o.2.1 (γ o))).2 (WithLp.ofLp (w o)).2 = 0
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, projConfoundingVec_ofLp_fst,
      projConfoundingVec_ofLp_snd, hw1, inner_zero_right, zero_add]
    cases hb : o.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, hw2 hb, inner_zero_right]
    · simp only [↓reduceIte, sub_self, inner_zero_left]
  rw [integral_congr_ae hae, integral_zero]

omit [CompleteSpace E] in
/-- **Confounding budget identity** (`eq:conf-class`): for every $v \in
\mathcal{T}_{\mathrm{conf}}$,
$\|v\|_{L^2(P_0)}^2 = \mathbb{E}_{P_0}[A v_y^2] = \|v_y\|_{L^2(P_0^{(1)})}^2$. -/
theorem confoundingSubspace_eq_treated_energy (P₀ : Measure (E × Bool × ℝ))
    {v : Lp (WithLp 2 (E × ℝ)) 2 P₀} (hv : v ∈ confoundingSubspace P₀) :
    ‖v‖ ^ 2 = ∫ o, MeasureTheory.trtInd o * (WithLp.ofLp (v o)).2 ^ 2 ∂P₀ ∧
      ∫ o, MeasureTheory.trtInd o * (WithLp.ofLp (v o)).2 ^ 2 ∂P₀ =
        ∫ o, (WithLp.ofLp (v o)).2 ^ 2 ∂(treatedSubMeasure P₀) := by
  have h1 : ‖v‖ ^ 2 = ∫ o, MeasureTheory.trtInd o * (WithLp.ofLp (v o)).2 ^ 2 ∂P₀ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv] with o ⟨ho1, ho2⟩
    rw [real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp (v o)).1‖ ^ 2 + ‖(WithLp.ofLp (v o)).2‖ ^ 2 = _
    rw [ho1, norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs]
    cases hb : o.2.1
    · simp only [MeasureTheory.trtInd_def, hb, Bool.false_eq_true, ↓reduceIte, zero_mul,
        ho2 hb, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    · simp [MeasureTheory.trtInd_def, hb]
  have h2 : ∫ o, MeasureTheory.trtInd o * (WithLp.ofLp (v o)).2 ^ 2 ∂P₀ =
      ∫ o, (WithLp.ofLp (v o)).2 ^ 2 ∂(treatedSubMeasure P₀) := by
    rw [treatedSubMeasure_def, (integral_indicator measurableSet_treatedSet).symm]
    refine integral_congr_ae (Eventually.of_forall fun o ↦ ?_)
    by_cases ho : o ∈ treatedSet E
    · have ht : o.2.1 = true := ho
      rw [Set.indicator_of_mem ho]
      simp [MeasureTheory.trtInd_def, ht]
    · have hf : o.2.1 ≠ true := ho
      have hf' : o.2.1 = false := Bool.eq_false_iff.mpr hf
      rw [Set.indicator_of_notMem ho]
      simp [MeasureTheory.trtInd_def, hf']
  exact ⟨h1, h2⟩

/-- **Canonical isometric map from treated scalar $L^2(P_0^{(1)})$ into `confoundingSubspace P₀`**:
lifts $f \in L^2(P_0^{(1)})$ to $v_f(o) = (0, \mathbf{1}_{\{a = 1\}} f(o))$. -/
def treatedScalarToConfounding (P₀ : Measure (E × Bool × ℝ))
    (f : Lp ℝ 2 (treatedSubMeasure P₀)) : Lp (WithLp 2 (E × ℝ)) 2 P₀ :=
  have hmem : MemLp (fun o : E × Bool × ℝ ↦
      WithLp.toLp 2 ((0 : E), if o.2.1 = true then (f : E × Bool × ℝ → ℝ) o else 0)) 2 P₀ := by
    have hsm : AEStronglyMeasurable (fun o : E × Bool × ℝ ↦
        if o.2.1 = true then (f : E × Bool × ℝ → ℝ) o else 0) P₀ := by
      have hf_sm : AEStronglyMeasurable (f : E × Bool × ℝ → ℝ) (P₀.restrict (treatedSet E)) :=
        (Lp.aestronglyMeasurable f)
      have hind := (aestronglyMeasurable_indicator_iff measurableSet_treatedSet).mpr hf_sm
      refine hind.congr (Eventually.of_forall fun o ↦ ?_)
      by_cases ho : o ∈ treatedSet E
      · have ht : o.2.1 = true := ho
        rw [Set.indicator_of_mem ho]
        exact (ite_eq_left_iff.mpr (fun h ↦ absurd ht h)).symm
      · have hf : o.2.1 ≠ true := ho
        rw [Set.indicator_of_notMem ho]
        exact (ite_eq_right_iff.mpr (fun h ↦ absurd h hf)).symm
    have hpair : AEStronglyMeasurable (fun o : E × Bool × ℝ ↦
        ((0 : E), if o.2.1 = true then (f : E × Bool × ℝ → ℝ) o else 0)) P₀ :=
      aestronglyMeasurable_const.prodMk hsm
    have hlp_sm : AEStronglyMeasurable (fun o : E × Bool × ℝ ↦
        WithLp.toLp 2 ((0 : E), if o.2.1 = true then (f : E × Bool × ℝ → ℝ) o else 0)) P₀ :=
      (WithLp.prod_continuous_toLp 2 E ℝ).comp_aestronglyMeasurable hpair
    refine (memLp_two_iff_integrable_sq_norm hlp_sm).mpr ?_
    have hsq_eq : (fun o : E × Bool × ℝ ↦
        ‖WithLp.toLp 2 ((0 : E), if o.2.1 = true then (f : E × Bool × ℝ → ℝ) o else 0)‖ ^ 2) =
        (treatedSet E).indicator (fun o ↦ ‖(f : E × Bool × ℝ → ℝ) o‖ ^ 2) := by
      ext o
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : E)‖ ^ 2 + ‖if o.2.1 = true then (f : E × Bool × ℝ → ℝ) o else 0‖ ^ 2 = _
      by_cases ho : o ∈ treatedSet E
      · have ht : o.2.1 = true := ho
        rw [Set.indicator_of_mem ho]
        simp [ht]
      · have hf : o.2.1 ≠ true := ho
        rw [Set.indicator_of_notMem ho]
        simp [hf]
    rw [hsq_eq]
    refine (integrable_indicator_iff measurableSet_treatedSet).mpr ?_
    exact (Lp.memLp f).norm.integrable_sq
  hmem.toLp (fun o : E × Bool × ℝ ↦
    WithLp.toLp 2 ((0 : E), if o.2.1 = true then (f : E × Bool × ℝ → ℝ) o else 0))

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem coeFn_treatedScalarToConfounding (P₀ : Measure (E × Bool × ℝ))
    (f : Lp ℝ 2 (treatedSubMeasure P₀)) :
    (treatedScalarToConfounding P₀ f : E × Bool × ℝ → WithLp 2 (E × ℝ)) =ᵐ[P₀]
      fun o ↦ WithLp.toLp 2 ((0 : E), if o.2.1 = true then (f : E × Bool × ℝ → ℝ) o else 0) := by
  dsimp only [treatedScalarToConfounding]
  exact MemLp.coeFn_toLp _

omit [CompleteSpace E] in
theorem treatedScalarToConfounding_mem (P₀ : Measure (E × Bool × ℝ))
    (f : Lp ℝ 2 (treatedSubMeasure P₀)) :
    treatedScalarToConfounding P₀ f ∈ confoundingSubspace P₀ := by
  rw [mem_confoundingSubspace_iff]
  filter_upwards [coeFn_treatedScalarToConfounding P₀ f] with o ho
  rw [ho]
  exact ⟨rfl, fun hfalse ↦ by simp [hfalse]⟩

omit [CompleteSpace E] in
theorem norm_treatedScalarToConfounding (P₀ : Measure (E × Bool × ℝ))
    (f : Lp ℝ 2 (treatedSubMeasure P₀)) :
    ‖treatedScalarToConfounding P₀ f‖ = ‖f‖ := by
  have hsq : ‖treatedScalarToConfounding P₀ f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun o ↦ inner ℝ ((treatedScalarToConfounding P₀ f : E × Bool × ℝ → _) o)
        ((treatedScalarToConfounding P₀ f : E × Bool × ℝ → _) o)) =ᵐ[P₀]
        (treatedSet E).indicator (fun o ↦ inner ℝ ((f : E × Bool × ℝ → ℝ) o)
          ((f : E × Bool × ℝ → ℝ) o)) := by
      filter_upwards [coeFn_treatedScalarToConfounding P₀ f] with o ho
      rw [ho, real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : E)‖ ^ 2 + ‖if o.2.1 = true then (f : E × Bool × ℝ → ℝ) o else 0‖ ^ 2 = _
      by_cases hmem : o ∈ treatedSet E
      · have ht : o.2.1 = true := hmem
        rw [Set.indicator_of_mem hmem]
        simp [ht]
      · have hf : o.2.1 ≠ true := hmem
        rw [Set.indicator_of_notMem hmem]
        simp [hf]
    rw [integral_congr_ae hae, integral_indicator measurableSet_treatedSet]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Inverse projection from `confoundingSubspace P₀` to `Lp ℝ 2 (treatedSubMeasure P₀)` sending
$(0, v_y)$ to $v_y|_{A = 1}$. -/
def confoundingToTreatedScalar (P₀ : Measure (E × Bool × ℝ))
    (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) : Lp ℝ 2 (treatedSubMeasure P₀) :=
  have hmem : MemLp (fun o : E × Bool × ℝ ↦ (WithLp.ofLp (v o)).2) 2 (treatedSubMeasure P₀) := by
    rw [treatedSubMeasure_def]
    refine ((Lp.memLp v).of_le_mul (c := 1)
      (continuous_snd.comp_aestronglyMeasurable
        ((WithLp.prod_continuous_ofLp 2 E ℝ).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)))
      (Eventually.of_forall fun o ↦ ?_)).restrict (treatedSet E)
    rw [one_mul]
    have hsq : ‖(WithLp.ofLp (v o)).2‖ ^ 2 ≤ ‖v o‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(WithLp.ofLp (v o)).2‖ ^ 2 ≤
        ‖(WithLp.ofLp (v o)).1‖ ^ 2 + ‖(WithLp.ofLp (v o)).2‖ ^ 2
      linarith [sq_nonneg ‖(WithLp.ofLp (v o)).1‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  hmem.toLp (fun o : E × Bool × ℝ ↦ (WithLp.ofLp (v o)).2)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem coeFn_confoundingToTreatedScalar (P₀ : Measure (E × Bool × ℝ))
    (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    (confoundingToTreatedScalar P₀ v : E × Bool × ℝ → ℝ) =ᵐ[treatedSubMeasure P₀]
      fun o ↦ (WithLp.ofLp (v o)).2 := by
  dsimp only [confoundingToTreatedScalar]
  exact MemLp.coeFn_toLp _

omit [CompleteSpace E] in
theorem treatedScalarToConfounding_confoundingToTreatedScalar (P₀ : Measure (E × Bool × ℝ))
    {v : Lp (WithLp 2 (E × ℝ)) 2 P₀} (hv : v ∈ confoundingSubspace P₀) :
    treatedScalarToConfounding P₀ (confoundingToTreatedScalar P₀ v) = v := by
  rw [Lp.ext_iff]
  have hcoe_restrict :
      (confoundingToTreatedScalar P₀ v : E × Bool × ℝ → ℝ) =ᵐ[P₀.restrict (treatedSet E)]
        fun o ↦ (WithLp.ofLp (v o)).2 :=
    coeFn_confoundingToTreatedScalar P₀ v
  have hcoe_ae : ∀ᵐ o ∂P₀, o ∈ treatedSet E →
      (confoundingToTreatedScalar P₀ v : E × Bool × ℝ → ℝ) o = (WithLp.ofLp (v o)).2 :=
    (ae_restrict_iff' measurableSet_treatedSet).mp hcoe_restrict
  filter_upwards [coeFn_treatedScalarToConfounding P₀ (confoundingToTreatedScalar P₀ v),
    hv, hcoe_ae] with o ho ⟨hv1, hv2⟩ htr
  rw [ho]
  apply WithLp.ofLp_injective
  ext
  · exact hv1.symm
  · cases hb : o.2.1
    · change (if false = true then (confoundingToTreatedScalar P₀ v : E × Bool × ℝ → ℝ) o else 0) =
        (WithLp.ofLp (v o)).2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true)]
      exact (hv2 hb).symm
    · change (if true = true then (confoundingToTreatedScalar P₀ v : E × Bool × ℝ → ℝ) o else 0) =
        (WithLp.ofLp (v o)).2
      simp [htr (show o ∈ treatedSet E from hb)]

/-- Linear isometric equivalence between `confoundingSubspace P₀` and
$L^2(P_0^{(1)})$ on the treated sub-probability measure $P_0^{(1)}$. -/
def confoundingSubspaceLinearEquiv (P₀ : Measure (E × Bool × ℝ)) :
    confoundingSubspace P₀ ≃ₗᵢ[ℝ] Lp ℝ 2 (treatedSubMeasure P₀) :=
  let e : confoundingSubspace P₀ ≃ₗ[ℝ] Lp ℝ 2 (treatedSubMeasure P₀) :=
    { toFun := fun v ↦ confoundingToTreatedScalar P₀ v.1
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        have h1 : ∀ᵐ o ∂(treatedSubMeasure P₀),
            (WithLp.ofLp ((u.1 + v.1 : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).2 =
              (WithLp.ofLp (u.1 o)).2 + (WithLp.ofLp (v.1 o)).2 := by
          rw [treatedSubMeasure_def]
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add u.1 v.1)] with o ho
          simp only [ho, Pi.add_apply, WithLp.ofLp_add, Prod.snd_add]
        filter_upwards [coeFn_confoundingToTreatedScalar P₀ (u.1 + v.1),
          coeFn_confoundingToTreatedScalar P₀ u.1,
          coeFn_confoundingToTreatedScalar P₀ v.1, h1,
          Lp.coeFn_add (confoundingToTreatedScalar P₀ u.1)
            (confoundingToTreatedScalar P₀ v.1)] with o huv hu hv hadd1 hadd2
        rw [show (u + v : confoundingSubspace P₀).1 = u.1 + v.1 from Submodule.coe_add u v,
          huv, hadd2, Pi.add_apply, hu, hv, hadd1]
      map_smul' := fun c v ↦ by
        rw [Lp.ext_iff]
        have h1 : ∀ᵐ o ∂(treatedSubMeasure P₀),
            (WithLp.ofLp ((c • v.1 : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).2 =
              c * (WithLp.ofLp (v.1 o)).2 := by
          rw [treatedSubMeasure_def]
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c v.1)] with o ho
          rw [ho, Pi.smul_apply, WithLp.ofLp_smul]; rfl
        filter_upwards [coeFn_confoundingToTreatedScalar P₀ (c • v.1),
          coeFn_confoundingToTreatedScalar P₀ v.1, h1,
          Lp.coeFn_smul c (confoundingToTreatedScalar P₀ v.1)] with o hcv hv hsm1 hsm2
        simp only [RingHom.id_apply]
        rw [show (c • v : confoundingSubspace P₀).1 = c • v.1 from Submodule.coe_smul c v,
          hcv, hsm2, Pi.smul_apply, hv, hsm1, smul_eq_mul]
      invFun := fun f ↦ ⟨treatedScalarToConfounding P₀ f, treatedScalarToConfounding_mem P₀ f⟩
      left_inv := fun v ↦ by
        ext1
        exact treatedScalarToConfounding_confoundingToTreatedScalar P₀ v.2
      right_inv := fun f ↦ by
        rw [Lp.ext_iff]
        have hcoe_ae : ∀ᵐ o ∂P₀, o.2.1 = true →
            (treatedScalarToConfounding P₀ f : E × Bool × ℝ → WithLp 2 (E × ℝ)) o =
              WithLp.toLp 2 ((0 : E), (f : E × Bool × ℝ → ℝ) o) := by
          filter_upwards [coeFn_treatedScalarToConfounding P₀ f] with o ho ht
          rw [ho, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
        have hres : ∀ᵐ o ∂(treatedSubMeasure P₀),
            (WithLp.ofLp ((treatedScalarToConfounding P₀ f : E × Bool × ℝ → _) o)).2 =
              (f : E × Bool × ℝ → ℝ) o := by
          refine (ae_restrict_iff' (μ := P₀) measurableSet_treatedSet).mpr ?_
          filter_upwards [hcoe_ae] with o ho hmem
          rw [ho hmem]
        filter_upwards [coeFn_confoundingToTreatedScalar P₀ (treatedScalarToConfounding P₀ f),
          hres] with o h1 h2
        exact h1.trans h2 }
  e.isometryOfInner (fun u v ↦ by
    change inner ℝ (confoundingToTreatedScalar P₀ u.1) (confoundingToTreatedScalar P₀ v.1) =
      inner ℝ u v
    rw [L2.inner_def, Submodule.coe_inner, L2.inner_def]
    have hae1 : (fun o ↦ inner ℝ ((confoundingToTreatedScalar P₀ u.1 : E × Bool × ℝ → ℝ) o)
        ((confoundingToTreatedScalar P₀ v.1 : E × Bool × ℝ → ℝ) o)) =ᵐ[treatedSubMeasure P₀]
        fun o ↦ (WithLp.ofLp (u.1 o)).2 * (WithLp.ofLp (v.1 o)).2 := by
      filter_upwards [coeFn_confoundingToTreatedScalar P₀ u.1,
        coeFn_confoundingToTreatedScalar P₀ v.1] with o hu hv
      rw [hu, hv, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae1]
    change ∫ o, (WithLp.ofLp (u.1 o)).2 * (WithLp.ofLp (v.1 o)).2 ∂(P₀.restrict (treatedSet E)) = _
    rw [← integral_indicator measurableSet_treatedSet]
    refine integral_congr_ae ?_
    filter_upwards [u.2, v.2] with o ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    rw [WithLp.prod_inner_apply]
    change _ =
      inner ℝ (WithLp.ofLp (u.1 o)).1 (WithLp.ofLp (v.1 o)).1 +
        inner ℝ (WithLp.ofLp (u.1 o)).2 (WithLp.ofLp (v.1 o)).2
    rw [hu1, hv1, inner_zero_left, zero_add]
    by_cases hmem : o ∈ treatedSet E
    · rw [Set.indicator_of_mem hmem, RCLike.inner_apply, conj_trivial, mul_comm]
    · have hfalse : o.2.1 = false := Bool.eq_false_iff.mpr hmem
      rw [Set.indicator_of_notMem hmem, hu2 hfalse, hv2 hfalse, inner_zero_left])

omit [CompleteSpace E] in
/-- Pointwise evaluation of `confoundingSubspaceLinearEquiv`. -/
@[simp, grind =]
theorem confoundingSubspaceLinearEquiv_apply (P₀ : Measure (E × Bool × ℝ))
    (v : confoundingSubspace P₀) :
    confoundingSubspaceLinearEquiv P₀ v = confoundingToTreatedScalar P₀ v.1 := rfl

omit [CompleteSpace E] in
/-- Pointwise evaluation of `(confoundingSubspaceLinearEquiv P₀).symm`. -/
@[simp, grind =]
theorem confoundingSubspaceLinearEquiv_symm_apply (P₀ : Measure (E × Bool × ℝ))
    (f : Lp ℝ 2 (treatedSubMeasure P₀)) :
    (confoundingSubspaceLinearEquiv P₀).symm f =
      ⟨treatedScalarToConfounding P₀ f, treatedScalarToConfounding_mem P₀ f⟩ := rfl

omit [CompleteSpace E] in
/-- Coerced evaluation of `(confoundingSubspaceLinearEquiv P₀).symm` in $L^2(P_0)$. -/
@[simp, grind =]
theorem coe_confoundingSubspaceLinearEquiv_symm_apply (P₀ : Measure (E × Bool × ℝ))
    (f : Lp ℝ 2 (treatedSubMeasure P₀)) :
    ((confoundingSubspaceLinearEquiv P₀).symm f : Lp (WithLp 2 (E × ℝ)) 2 P₀) =
      treatedScalarToConfounding P₀ f := rfl

end ConfoundingSubspace

section TreatedCondExpBayes

variable {E : Type*} [MeasurableSpace E]

omit [MeasurableSpace E] in
private lemma indicator_treatedSet_eq_trtInd_mul (φ : E × Bool × ℝ → ℝ) :
    (treatedSet E).indicator φ = fun o ↦ MeasureTheory.trtInd o * φ o := by
  ext o
  by_cases ho : o ∈ treatedSet E
  · have ht : o.2.1 = true := ho
    rw [Set.indicator_of_mem ho]
    simp [MeasureTheory.trtInd_def, ht]
  · have hf : o.2.1 = false := Bool.eq_false_iff.mpr ho
    rw [Set.indicator_of_notMem ho]
    simp [MeasureTheory.trtInd_def, hf]

private lemma integrable_treatedSubMeasure_iff {P₀ : Measure (E × Bool × ℝ)}
    {φ : E × Bool × ℝ → ℝ} :
    Integrable φ (treatedSubMeasure P₀) ↔
      Integrable (fun o ↦ MeasureTheory.trtInd o * φ o) P₀ := by
  rw [treatedSubMeasure_def, ← IntegrableOn, ← integrable_indicator_iff measurableSet_treatedSet,
    indicator_treatedSet_eq_trtInd_mul]

private lemma setIntegral_treatedSubMeasure_eq_trtInd_mul (P₀ : Measure (E × Bool × ℝ))
    (φ : E × Bool × ℝ → ℝ) {s : Set (E × Bool × ℝ)} (hs : MeasurableSet s) :
    ∫ o in s, φ o ∂(treatedSubMeasure P₀) =
      ∫ o in s, MeasureTheory.trtInd o * φ o ∂P₀ := by
  rw [treatedSubMeasure_def, Measure.restrict_restrict hs, Set.inter_comm,
    ← Measure.restrict_restrict measurableSet_treatedSet,
    ← integral_indicator measurableSet_treatedSet, indicator_treatedSet_eq_trtInd_mul]

private theorem integrable_condExp_treatedSubMeasure {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) (f : E × Bool × ℝ → ℝ) :
    Integrable ((treatedSubMeasure P₀)[f | MeasureTheory.covarSigma E]) P₀ := by
  let g : E × Bool × ℝ → ℝ := (treatedSubMeasure P₀)[f | MeasureTheory.covarSigma E]
  have hg_sm : StronglyMeasurable[MeasureTheory.covarSigma E] g := stronglyMeasurable_condExp
  have hg_trt : Integrable g (treatedSubMeasure P₀) := integrable_condExp
  let gₙ : ℕ → E × Bool × ℝ → ℝ := fun n o ↦ min (n : ℝ) ‖g o‖
  have hgₙ_nn (n : ℕ) (o : E × Bool × ℝ) : 0 ≤ gₙ n o :=
    le_min (Nat.cast_nonneg n) (norm_nonneg (g o))
  have hgₙ_sm (n : ℕ) : StronglyMeasurable[MeasureTheory.covarSigma E] (gₙ n) :=
    continuous_min.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk hg_sm.norm)
  have hgₙ_int (n : ℕ) : Integrable (gₙ n) P₀ := by
    refine Integrable.of_bound ((hgₙ_sm n).mono covarSigma_le_prod).aestronglyMeasurable
      (n : ℝ) (Eventually.of_forall fun o ↦ ?_)
    rw [Real.norm_of_nonneg (hgₙ_nn n o)]
    exact min_le_left (n : ℝ) ‖g o‖
  have hgₙ_bound (n : ℕ) :
      ∫ o, gₙ n o ∂P₀ ≤ η⁻¹ * ∫ o, ‖g o‖ ∂(treatedSubMeasure P₀) := by
    have hgₙA_int : Integrable (fun o ↦ gₙ n o * MeasureTheory.trtInd o) P₀ :=
      (bdd_mul_trtInd (hgₙ_int n)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hce : P₀[fun o ↦ gₙ n o * MeasureTheory.trtInd o | MeasureTheory.covarSigma E] =ᵐ[P₀]
        fun o ↦ π₀ o.1 * gₙ n o := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hgₙ_sm n) hgₙA_int
        (integrable_trtInd_obs P₀), h.condExp_trtInd] with o h₁ h₂
      change P₀[fun o' ↦ gₙ n o' * MeasureTheory.trtInd o' | MeasureTheory.covarSigma E] o =
        gₙ n o * P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] o at h₁
      rw [h₁, h₂, mul_comm]
    have hπgₙ_int : Integrable (fun o ↦ π₀ o.1 * gₙ n o) P₀ :=
      integrable_condExp.congr hce
    have hpull_eq : ∫ o, π₀ o.1 * gₙ n o ∂P₀ = ∫ o, gₙ n o ∂(treatedSubMeasure P₀) := by
      rw [← integral_congr_ae hce, integral_condExp covarSigma_le_prod]
      have hcomm : (fun o ↦ gₙ n o * MeasureTheory.trtInd o) =
          fun o ↦ MeasureTheory.trtInd o * gₙ n o := by
        ext o; exact mul_comm _ _
      rw [hcomm, treatedSubMeasure_def, ← integral_indicator measurableSet_treatedSet,
        indicator_treatedSet_eq_trtInd_mul]
    have hle_trt : ∫ o, gₙ n o ∂(treatedSubMeasure P₀) ≤
        ∫ o, ‖g o‖ ∂(treatedSubMeasure P₀) :=
      integral_mono (integrable_treatedSubMeasure_iff.mpr (bdd_mul_trtInd (hgₙ_int n)))
        hg_trt.norm (fun o ↦ min_le_right (n : ℝ) ‖g o‖)
    have hle_η : η * ∫ o, gₙ n o ∂P₀ ≤ ∫ o, π₀ o.1 * gₙ n o ∂P₀ := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((hgₙ_int n).const_mul η) hπgₙ_int ?_
      filter_upwards [h.ae_overlap] with o ho
      exact mul_le_mul_of_nonneg_right ho (hgₙ_nn n o)
    have hmul : η * ∫ o, gₙ n o ∂P₀ ≤ ∫ o, ‖g o‖ ∂(treatedSubMeasure P₀) :=
      hle_η.trans (hpull_eq.trans_le hle_trt)
    calc ∫ o, gₙ n o ∂P₀
        = η⁻¹ * (η * ∫ o, gₙ n o ∂P₀) := (inv_mul_cancel_left₀ h.overlap_pos.ne' _).symm
      _ ≤ η⁻¹ * ∫ o, ‖g o‖ ∂(treatedSubMeasure P₀) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h.overlap_pos.le)
  refine ⟨(hg_sm.mono covarSigma_le_prod).aestronglyMeasurable, ?_⟩
  change ∫⁻ o, ‖g o‖ₑ ∂P₀ < ⊤
  have hsup (o : E × Bool × ℝ) : ‖g o‖ₑ = ⨆ n : ℕ, ENNReal.ofReal (gₙ n o) := by
    refine le_antisymm ?_ ?_
    · refine le_iSup_of_le ⌈‖g o‖⌉₊ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_min (Nat.le_ceil ‖g o‖) le_rfl)
    · refine iSup_le fun n ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (min_le_right (n : ℝ) ‖g o‖)
  simp_rw [hsup]
  rw [lintegral_iSup' (fun n ↦ (hgₙ_int n).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun o m n hmn ↦
      ENNReal.ofReal_le_ofReal (min_le_min_right ‖g o‖ (Nat.cast_le.mpr hmn)))]
  refine lt_of_le_of_lt
    (b := ENNReal.ofReal (η⁻¹ * ∫ o, ‖g o‖ ∂(treatedSubMeasure P₀)))
    (iSup_le fun n ↦ ?_) ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal (hgₙ_int n) (Eventually.of_forall (hgₙ_nn n))]
  exact ENNReal.ofReal_le_ofReal (hgₙ_bound n)

/-- **Treated-arm Bayes conditional expectation identity**: under strict overlap, the conditional
expectation of a treated-arm observable $A f$ given $X$ under $P_0$ factors as $\pi_0(X)$ times
the conditional expectation of $f$ given $X$ under the treated sub-probability measure
$P_0^{(1)} = P_0|_{\{A = 1\}}$. -/
theorem condExp_trtInd_mul_eq_propensity_mul_condExp_treated {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    {f : E × Bool × ℝ → ℝ} (hf : Integrable (fun o ↦ MeasureTheory.trtInd o * f o) P₀) :
    P₀[fun o' ↦ MeasureTheory.trtInd o' * f o' | MeasureTheory.covarSigma E] =ᵐ[P₀]
      fun o ↦ π₀ o.1 * (treatedSubMeasure P₀)[f | MeasureTheory.covarSigma E] o := by
  have hf_trt : Integrable f (treatedSubMeasure P₀) :=
    integrable_treatedSubMeasure_iff.mpr hf
  let g : E × Bool × ℝ → ℝ := (treatedSubMeasure P₀)[f | MeasureTheory.covarSigma E]
  have hg_sm : StronglyMeasurable[MeasureTheory.covarSigma E] g := stronglyMeasurable_condExp
  have hg_int : Integrable g P₀ := integrable_condExp_treatedSubMeasure h f
  have hgA_int : Integrable (fun o ↦ MeasureTheory.trtInd o * g o) P₀ := bdd_mul_trtInd hg_int
  have hgA_int_comm : Integrable (fun o ↦ g o * MeasureTheory.trtInd o) P₀ :=
    hgA_int.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hce_gA : P₀[fun o' ↦ MeasureTheory.trtInd o' * g o' | MeasureTheory.covarSigma E] =ᵐ[P₀]
      fun o ↦ π₀ o.1 * g o := by
    have hcomm : (fun o' ↦ MeasureTheory.trtInd o' * g o') =
        fun o' ↦ g o' * MeasureTheory.trtInd o' := by
      ext o'; exact mul_comm _ _
    rw [hcomm]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_sm hgA_int_comm
      (integrable_trtInd_obs P₀), h.condExp_trtInd] with o h₁ h₂
    change P₀[fun o' ↦ g o' * MeasureTheory.trtInd o' | MeasureTheory.covarSigma E] o =
      g o * P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] o at h₁
    rw [h₁, h₂, mul_comm]
  have hπg_int : Integrable (fun o ↦ π₀ o.1 * g o) P₀ := integrable_condExp.congr hce_gA
  have hπ_sm : StronglyMeasurable[MeasureTheory.covarSigma E] (fun o : E × Bool × ℝ ↦ π₀ o.1) :=
    (h.measurable_propensity.comp (comap_measurable Prod.fst)).stronglyMeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le_prod hf
    (fun _ _ _ ↦ hπg_int.integrableOn) (fun s hs _ ↦ ?_) (hπ_sm.mul hg_sm).aestronglyMeasurable
  have hs_prod : MeasurableSet s := covarSigma_le_prod s hs
  calc ∫ o in s, π₀ o.1 * g o ∂P₀
      = ∫ o in s, P₀[fun o' ↦ MeasureTheory.trtInd o' * g o' |
          MeasureTheory.covarSigma E] o ∂P₀ :=
        setIntegral_congr_ae hs_prod (hce_gA.symm.mono fun _ hx _ ↦ hx)
    _ = ∫ o in s, MeasureTheory.trtInd o * g o ∂P₀ :=
        setIntegral_condExp covarSigma_le_prod hgA_int hs
    _ = ∫ o in s, g o ∂(treatedSubMeasure P₀) :=
        (setIntegral_treatedSubMeasure_eq_trtInd_mul P₀ g hs_prod).symm
    _ = ∫ o in s, f o ∂(treatedSubMeasure P₀) :=
        setIntegral_condExp covarSigma_le_prod hf_trt hs
    _ = ∫ o in s, MeasureTheory.trtInd o * f o ∂P₀ :=
        setIntegral_treatedSubMeasure_eq_trtInd_mul P₀ f hs_prod

end TreatedCondExpBayes

section ConfoundingSensitivityAndAmplification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [BorelSpace E] in
/-- **First-order confounding effect** (`eq:conf-change`): for every $v = (0, v_y) \in
\mathcal{T}_{\mathrm{conf}}$, pairing against $\nabla\psi$ gives
$\langle \nabla\psi, v \rangle_{L^2(P_0)} = \mathbb{E}_{P_0}[(A/\pi_0) v_y] =
\mathbb{E}_{P_0}[\mathbb{E}_{P_0}[(A/\pi_0) v_y \mid X]]$, and on the treated arm this equals
the covariate average of $\mathbb{E}[v_y \mid X, A = 1]$ via $\mathbb{E}[A v_y \mid X] =
\pi_0(X)\mathbb{E}[v_y \mid X, A = 1]$. -/
theorem pairing_causalEIFGradLp_confounding {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀)
    {v : Lp (WithLp 2 (E × ℝ)) 2 P₀} (hv : v ∈ confoundingSubspace P₀) :
    inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ) v =
      ∫ o, (MeasureTheory.trtInd o / π₀ o.1) * (WithLp.ofLp (v o)).2 ∂P₀ ∧
    ∫ o, (MeasureTheory.trtInd o / π₀ o.1) * (WithLp.ofLp (v o)).2 ∂P₀ =
      ∫ o, (1 / π₀ o.1) * P₀[fun o' ↦ MeasureTheory.trtInd o' * (WithLp.ofLp (v o')).2 |
        MeasureTheory.covarSigma E] o ∂P₀ ∧
    P₀[fun o' ↦ MeasureTheory.trtInd o' * (WithLp.ofLp (v o')).2 |
        MeasureTheory.covarSigma E] =ᵐ[P₀]
      (fun o ↦ π₀ o.1 * (treatedSubMeasure P₀)[fun o' ↦ (WithLp.ofLp (v o')).2 |
        MeasureTheory.covarSigma E] o) ∧
    ∫ o, (MeasureTheory.trtInd o / π₀ o.1) * (WithLp.ofLp (v o)).2 ∂P₀ =
      ∫ o, (treatedSubMeasure P₀)[fun o' ↦ (WithLp.ofLp (v o')).2 |
        MeasureTheory.covarSigma E] o ∂P₀ := by
  have hin_eq : inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ) v =
      ∫ o, (MeasureTheory.trtInd o / π₀ o.1) * (WithLp.ofLp (v o)).2 ∂P₀ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_causalEIFGradLp_snd h hdiff hgradμ hgradπ, hv] with o hsnd ⟨hv1, _⟩
    rw [WithLp.prod_inner_apply]
    change inner ℝ (WithLp.ofLp (causalEIFGradLp h hdiff hgradμ hgradπ o)).1 (WithLp.ofLp (v o)).1 +
        inner ℝ (WithLp.ofLp (causalEIFGradLp h hdiff hgradμ hgradπ o)).2
          (WithLp.ofLp (v o)).2 = _
    rw [hv1, inner_zero_right, zero_add, hsnd, RCLike.inner_apply, conj_trivial, mul_comm]
  have hint_av : Integrable (fun o : E × Bool × ℝ ↦
      MeasureTheory.trtInd o * (WithLp.ofLp (v o)).2) P₀ := by
    have h1 : MemLp (MeasureTheory.trtInd (𝒲 := E)) 2 P₀ :=
      MemLp.of_bound measurable_trtInd_obs.aestronglyMeasurable 1
        (Eventually.of_forall fun o ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.trtInd_nonneg o)]
          exact MeasureTheory.trtInd_le_one o)
    have h2 : MemLp (fun o : E × Bool × ℝ ↦ (WithLp.ofLp (v o)).2) 2 P₀ := by
      refine (Lp.memLp v).of_le_mul (c := 1)
        (continuous_snd.comp_aestronglyMeasurable
          ((WithLp.prod_continuous_ofLp 2 E ℝ).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable v)))
        (Eventually.of_forall fun o ↦ ?_)
      rw [one_mul]
      have hsq : ‖(WithLp.ofLp (v o)).2‖ ^ 2 ≤ ‖v o‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(WithLp.ofLp (v o)).2‖ ^ 2 ≤
          ‖(WithLp.ofLp (v o)).1‖ ^ 2 + ‖(WithLp.ofLp (v o)).2‖ ^ 2
        linarith [sq_nonneg ‖(WithLp.ofLp (v o)).1‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact (L2.integrable_inner (𝕜 := ℝ) h1.toLp h2.toLp).congr (by
      filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with o a b
      rw [RCLike.inner_apply, conj_trivial, a, b, mul_comm])
  have hint_full : Integrable (fun o : E × Bool × ℝ ↦
      (1 / π₀ o.1) * (MeasureTheory.trtInd o * (WithLp.ofLp (v o)).2)) P₀ := by
    refine hint_av.bdd_mul (c := η⁻¹) (measurable_const.div (h.measurable_propensity.comp
      measurable_fst)).aestronglyMeasurable ?_
    filter_upwards [h.ae_overlap] with o ho
    rw [Real.norm_eq_abs, one_div, abs_inv, abs_of_pos (h.overlap_pos.trans_le ho)]
    exact inv_anti₀ h.overlap_pos ho
  have hsm_inv : StronglyMeasurable[MeasureTheory.covarSigma E]
      (fun o : E × Bool × ℝ ↦ 1 / π₀ o.1) :=
    ((measurable_const.div h.measurable_propensity).comp
      (comap_measurable Prod.fst)).stronglyMeasurable
  have hce : P₀[fun o ↦ (1 / π₀ o.1) * (MeasureTheory.trtInd o * (WithLp.ofLp (v o)).2) |
      MeasureTheory.covarSigma E] =ᵐ[P₀]
      fun o ↦ (1 / π₀ o.1) * P₀[fun o' ↦ MeasureTheory.trtInd o' * (WithLp.ofLp (v o')).2 |
        MeasureTheory.covarSigma E] o :=
    condExp_mul_of_stronglyMeasurable_left hsm_inv hint_full hint_av
  have hpull : ∫ o, (MeasureTheory.trtInd o / π₀ o.1) * (WithLp.ofLp (v o)).2 ∂P₀ =
      ∫ o, (1 / π₀ o.1) * P₀[fun o' ↦ MeasureTheory.trtInd o' * (WithLp.ofLp (v o')).2 |
        MeasureTheory.covarSigma E] o ∂P₀ := by
    have heq : (fun o : E × Bool × ℝ ↦ (MeasureTheory.trtInd o / π₀ o.1) *
        (WithLp.ofLp (v o)).2) =
        fun o ↦ (1 / π₀ o.1) * (MeasureTheory.trtInd o * (WithLp.ofLp (v o)).2) := by
      ext o; ring
    rw [heq, ← integral_condExp covarSigma_le_prod, integral_congr_ae hce]
  have hbayes :
      P₀[fun o' ↦ MeasureTheory.trtInd o' * (WithLp.ofLp (v o')).2 |
          MeasureTheory.covarSigma E] =ᵐ[P₀]
        fun o ↦ π₀ o.1 * (treatedSubMeasure P₀)[fun o' ↦ (WithLp.ofLp (v o')).2 |
          MeasureTheory.covarSigma E] o :=
    condExp_trtInd_mul_eq_propensity_mul_condExp_treated h hint_av
  have hcancel : ∫ o, (MeasureTheory.trtInd o / π₀ o.1) * (WithLp.ofLp (v o)).2 ∂P₀ =
      ∫ o, (treatedSubMeasure P₀)[fun o' ↦ (WithLp.ofLp (v o')).2 |
        MeasureTheory.covarSigma E] o ∂P₀ := by
    rw [hpull]
    refine integral_congr_ae ?_
    filter_upwards [hbayes, h.ae_overlap] with o hb ho
    have hne : π₀ o.1 ≠ 0 := (h.overlap_pos.trans_le ho).ne'
    rw [hb, one_div, inv_mul_cancel_left₀ hne]
  exact ⟨hin_eq, hpull, hbayes, hcancel⟩

/-- Worst-case confounding velocity field $v_{\mathrm{conf}}^\star(o) = (0, \mathbf{1}_{\{a = 1\}} /
\pi_0(x))$ in $L^2(P_0)$ (`eq:conf-worst`). -/
def worstConfounderLp {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    Lp (WithLp 2 (E × ℝ)) 2 P₀ :=
  have hm : MemLp (fun o : E × Bool × ℝ ↦
      WithLp.toLp 2 ((0 : E), MeasureTheory.trtInd o / π₀ o.1)) 2 P₀ := by
    have hsm : Measurable (fun o : E × Bool × ℝ ↦
        WithLp.toLp 2 ((0 : E), MeasureTheory.trtInd o / π₀ o.1)) :=
      (WithLp.measurable_toLp 2 (E × ℝ)).comp
        (measurable_const.prodMk (measurable_trtInd_obs.div
          (h.measurable_propensity.comp measurable_fst)))
    refine MemLp.of_bound hsm.aestronglyMeasurable η⁻¹ ?_
    filter_upwards [h.ae_overlap] with o ho
    have hsq : ‖WithLp.toLp 2 ((0 : E), MeasureTheory.trtInd o / π₀ o.1)‖ ^ 2 ≤ η⁻¹ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : E)‖ ^ 2 + ‖MeasureTheory.trtInd o / π₀ o.1‖ ^ 2 ≤ η⁻¹ ^ 2
      rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs]
      have h1 : |MeasureTheory.trtInd o / π₀ o.1| ≤ η⁻¹ := by
        rw [abs_div, abs_of_nonneg (MeasureTheory.trtInd_nonneg o),
          abs_of_pos (h.overlap_pos.trans_le ho), ← one_div]
        exact div_le_div₀ zero_le_one (MeasureTheory.trtInd_le_one o) h.overlap_pos ho
      rw [← sq_abs (MeasureTheory.trtInd o / π₀ o.1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr h.overlap_pos.le)).mp hsq
  hm.toLp (fun o : E × Bool × ℝ ↦ WithLp.toLp 2 ((0 : E), MeasureTheory.trtInd o / π₀ o.1))

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem coeFn_worstConfounderLp {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    (worstConfounderLp h : E × Bool × ℝ → WithLp 2 (E × ℝ)) =ᵐ[P₀]
      fun o ↦ WithLp.toLp 2 ((0 : E), MeasureTheory.trtInd o / π₀ o.1) := by
  dsimp only [worstConfounderLp]
  exact MemLp.coeFn_toLp _

omit [CompleteSpace E] in
theorem worstConfounderLp_mem {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    worstConfounderLp h ∈ confoundingSubspace P₀ := by
  rw [mem_confoundingSubspace_iff]
  filter_upwards [coeFn_worstConfounderLp h] with o ho
  rw [ho]
  exact ⟨rfl, fun hfalse ↦ by simp [MeasureTheory.trtInd_def, hfalse]⟩

theorem starProjection_confoundingSubspace_causalEIFGradLp {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    (confoundingSubspace P₀).starProjection (causalEIFGradLp h hdiff hgradμ hgradπ) =
      worstConfounderLp h := by
  rw [starProjection_confoundingSubspace, Lp.ext_iff]
  filter_upwards [coeFn_projConfoundingCLM P₀ (causalEIFGradLp h hdiff hgradμ hgradπ),
    coeFn_causalEIFGradLp_snd h hdiff hgradμ hgradπ, coeFn_worstConfounderLp h] with o hp hsnd hw
  rw [hp, hw]
  apply WithLp.ofLp_injective
  ext
  · rfl
  · cases hb : o.2.1
    · change (if false = true then (WithLp.ofLp (causalEIFGradLp h hdiff hgradμ hgradπ o)).2
        else 0) = MeasureTheory.trtInd o / π₀ o.1
      simp [MeasureTheory.trtInd_def, hb]
    · change (if true = true then (WithLp.ofLp (causalEIFGradLp h hdiff hgradμ hgradπ o)).2
        else 0) = MeasureTheory.trtInd o / π₀ o.1
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), hsnd]

omit [CompleteSpace E] in
theorem norm_worstConfounderLp_sq {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ‖worstConfounderLp h‖ ^ 2 = ∫ o, 1 / π₀ o.1 ∂P₀ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  let w₃ : E × Bool × ℝ → ℝ := fun o ↦ (π₀ o.1 ^ 2)⁻¹
  have hw₃_sm : StronglyMeasurable[MeasureTheory.covarSigma E] w₃ :=
    (((h.measurable_propensity.pow_const 2).inv).comp
      (comap_measurable Prod.fst)).stronglyMeasurable
  have htrt_int : Integrable (MeasureTheory.trtInd (𝒲 := E)) P₀ := integrable_trtInd_obs P₀
  have hs_ae : (fun o ↦ inner ℝ ((worstConfounderLp h : E × Bool × ℝ → _) o)
      ((worstConfounderLp h : E × Bool × ℝ → _) o)) =ᵐ[P₀] w₃ * MeasureTheory.trtInd := by
    filter_upwards [coeFn_worstConfounderLp h] with o ho
    rw [ho, real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0 : E)‖ ^ 2 + ‖MeasureTheory.trtInd o / π₀ o.1‖ ^ 2 = w₃ o * MeasureTheory.trtInd o
    rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs]
    have htrt_sq : MeasureTheory.trtInd o ^ 2 = MeasureTheory.trtInd o := by
      rw [sq, MeasureTheory.trtInd_mul_self]
    rw [div_pow, htrt_sq]
    simp only [w₃, div_eq_mul_inv, mul_comm]
  have hw₃A_int : Integrable (w₃ * MeasureTheory.trtInd) P₀ := by
    have hint : Integrable (fun o ↦ inner ℝ ((worstConfounderLp h : E × Bool × ℝ → _) o)
        ((worstConfounderLp h : E × Bool × ℝ → _) o)) P₀ :=
      ((Lp.memLp (worstConfounderLp h)).norm.integrable_sq).congr (by
        filter_upwards with o; rw [real_inner_self_eq_norm_sq])
    exact hint.congr hs_ae
  have hce₃ : P₀[w₃ * MeasureTheory.trtInd | MeasureTheory.covarSigma E] =ᵐ[P₀]
      fun o ↦ 1 / π₀ o.1 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hw₃_sm hw₃A_int htrt_int,
      h.condExp_trtInd, h.ae_propensity_ne_zero] with o h₁ h₂ hne
    change P₀[w₃ * MeasureTheory.trtInd | MeasureTheory.covarSigma E] o =
      w₃ o * P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] o at h₁
    rw [h₁, h₂]
    simp only [w₃]
    field_simp [hne]
  rw [integral_congr_ae hs_ae, ← integral_condExp covarSigma_le_prod, integral_congr_ae hce₃]

/-- **Worst-case confounding sensitivity** (`eq:conf-worst`):
$\mathsf{S}(\theta; \mathcal{T}_{\mathrm{conf}})^2 = \mathbb{E}_{P_0}[1/\pi_0]$. -/
theorem localSensitivity_confoundingSubspace_sq {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    localSensitivity (confoundingSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 =
      ∫ o, 1 / π₀ o.1 ∂P₀ := by
  rw [localSensitivity_closedSubmodule_eq_norm_starProjection _ (isClosed_confoundingSubspace P₀),
    starProjection_confoundingSubspace_causalEIFGradLp]
  exact norm_worstConfounderLp_sq h

omit [CompleteSpace E] in
theorem norm_worstConfounderLp_pos {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    0 < ‖worstConfounderLp h‖ := by
  have hsq_pos : 0 < ‖worstConfounderLp h‖ ^ 2 := by
    rw [norm_worstConfounderLp_sq h]
    have hge1 : (1 : ℝ) ≤ ∫ o, 1 / π₀ o.1 ∂P₀ := by
      have h1 : (1 : ℝ) = ∫ _, (1 : ℝ) ∂P₀ := by simp
      calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂P₀ := h1
        _ ≤ ∫ o, 1 / π₀ o.1 ∂P₀ := by
          refine integral_mono_ae (integrable_const 1) h.integrable_inv_propensity ?_
          filter_upwards [h.ae_propensity_pos, h.ae_propensity_le_one] with o hpos hle
          exact (one_le_div hpos).mpr hle
    linarith
  exact (sq_pos_iff.mp hsq_pos |> fun hne ↦ lt_of_le_of_ne (norm_nonneg _) hne.symm)

/-- **Attainment and uniqueness of the worst-case confounder** (`eq:conf-worst`):
$v^\star = ‖v_{\mathrm{conf}}^\star‖^{-1} v_{\mathrm{conf}}^\star \in \mathcal{T}_{\mathrm{conf}}$
has unit norm, achieves $\langle \nabla\psi, v^\star \rangle = \sqrt{\mathbb{E}[1/\pi_0]}$, and
is the unique unit-budget maximizer in $\mathcal{T}_{\mathrm{conf}}$. -/
theorem localSensitivity_confoundingSubspace_attained {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    let vstar : Lp (WithLp 2 (E × ℝ)) 2 P₀ := (‖worstConfounderLp h‖)⁻¹ • worstConfounderLp h
    vstar ∈ confoundingSubspace P₀ ∧
      ‖vstar‖ = 1 ∧
      inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ) vstar =
        localSensitivity (confoundingSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
          (causalEIFGradLp h hdiff hgradμ hgradπ) ∧
      ∀ v ∈ confoundingSubspace P₀, ‖v‖ ≤ 1 →
        inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ) v =
          localSensitivity (confoundingSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
            (causalEIFGradLp h hdiff hgradμ hgradπ) →
        v = vstar := by
  intro vstar
  have hw_pos : 0 < ‖worstConfounderLp h‖ := norm_worstConfounderLp_pos h
  have hv_mem : vstar ∈ confoundingSubspace P₀ :=
    (confoundingSubspace P₀).smul_mem _ (worstConfounderLp_mem h)
  have hv_norm : ‖vstar‖ = 1 := by
    dsimp [vstar]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hproj_eq : (confoundingSubspace P₀).starProjection (causalEIFGradLp h hdiff hgradμ hgradπ) =
      worstConfounderLp h :=
    starProjection_confoundingSubspace_causalEIFGradLp h hdiff hgradμ hgradπ
  have hsens_eq : localSensitivity (confoundingSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
      (causalEIFGradLp h hdiff hgradμ hgradπ) = ‖worstConfounderLp h‖ := by
    rw [localSensitivity_closedSubmodule_eq_norm_starProjection _ (isClosed_confoundingSubspace P₀),
      hproj_eq]
  have hpair_eq : inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ) vstar =
      ‖worstConfounderLp h‖ := by
    have horth : causalEIFGradLp h hdiff hgradμ hgradπ - worstConfounderLp h ∈
        (confoundingSubspace P₀)ᗮ := by
      rw [← hproj_eq]
      exact (confoundingSubspace P₀).sub_starProjection_mem_orthogonal _
    have hin0 : inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ - worstConfounderLp h) vstar =
        0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp horth vstar hv_mem
    rw [inner_sub_left, sub_eq_zero] at hin0
    rw [hin0]
    dsimp [vstar]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hw_pos.ne']
  refine ⟨hv_mem, hv_norm, hpair_eq.trans hsens_eq.symm, ?_⟩
  intro v hv_m hv_n hmax
  have horth : causalEIFGradLp h hdiff hgradμ hgradπ - worstConfounderLp h ∈
      (confoundingSubspace P₀)ᗮ := by
    rw [← hproj_eq]
    exact (confoundingSubspace P₀).sub_starProjection_mem_orthogonal _
  have hin0 : inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ - worstConfounderLp h) v = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp horth v hv_m
  rw [inner_sub_left, sub_eq_zero] at hin0
  have hinner_w : inner ℝ (worstConfounderLp h) v = ‖worstConfounderLp h‖ := by
    rw [← hin0, hmax, hsens_eq]
  have hdiff_norm : ‖v - vstar‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hv_norm, one_pow]
    have hinner_vs : inner ℝ v vstar = 1 := by
      dsimp [vstar]
      rw [inner_smul_right, real_inner_comm, hinner_w, inv_mul_cancel₀ hw_pos.ne']
    have hn2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    linarith
  have h0 : ‖v - vstar‖ = 0 := by nlinarith [sq_nonneg ‖v - vstar‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end ConfoundingSensitivityAndAmplification

end Papers.arxiv_2606_04276
