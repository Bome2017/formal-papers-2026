module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Lin, Magnus Egerstedt, Fabio
   Pasqualetti, "Multi-Agent Flow Matching with Decoupled Generative Guidance", arXiv:2609.38133
   (v1), https://arxiv.org/abs/2609.38133v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2609_38133.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shared-Entangled (SE) Finite-Horizon and Adaptive Guidance

Formalization of shared-entangled (SE) finite-horizon guidance,
explicit $C^2$ conflict-blending adaptive weights, and local QP
feasibility for *Multi-Agent Flow Matching with Decoupled
Generative Guidance* (`arXiv:2609.38133v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_38133.seBarrierVal`, `Papers.arxiv_2609_38133.seZetaAlloc`,
  `Papers.arxiv_2609_38133.seFactorV`, `Papers.arxiv_2609_38133.seFactorZeta`,
  `Papers.arxiv_2609_38133.seFactorZetaTime`,
  `Papers.arxiv_2609_38133.satisfiesSEAllocation_seBarrier`
- `Papers.arxiv_2609_38133.se_finite_horizon`,
  `Papers.arxiv_2609_38133.se_finite_horizon_terminal`,
  `Papers.arxiv_2609_38133.se_finite_horizon_timeVarying`
- `Papers.arxiv_2609_38133.seEll`, `Papers.arxiv_2609_38133.seB`,
  `Papers.arxiv_2609_38133.unitVecOrZero`, `Papers.arxiv_2609_38133.etaAlign`,
  `Papers.arxiv_2609_38133.phiDelta`, `Papers.arxiv_2609_38133.contDiff_two_phiDelta`,
  `Papers.arxiv_2609_38133.effDirOne`, `Papers.arxiv_2609_38133.effDirTwo`,
  `Papers.arxiv_2609_38133.seEffDir`, `Papers.arxiv_2609_38133.adaptiveSEWeights`
- `Papers.arxiv_2609_38133.seQPConstraintSet`, `Papers.arxiv_2609_38133.seAdaptiveZeta`,
  `Papers.arxiv_2609_38133.adaptive_se_guidance_pointwise`,
  `Papers.arxiv_2609_38133.adaptive_se_guidance`
- `Papers.arxiv_2609_38133.seTwoAgentWitness_thm`

## Source correspondence

- `sections/adaptiveDeGG/SE_finite.tex`, `theorem/thm_SE_finite.tex`,
  `results/prof_SE_finite.tex`, `theorem/coro_SE.tex`, and `results/prof_coro_SE.tex`
  (`arXiv:2609.38133v1`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_38133

open MeasureTheory Metric Real Set
open scoped BigOperators InnerProductSpace Matrix Topology

public section

/-! ## 1. Finite-Horizon SE Barrier and Allocation Definitions -/

section BarrierDefs
variable {N d : ℕ} {S : Finset (Fin N)} {C : Type*}
  (q : ℝ → SubState S d → C → ℝ) (β α : ℝ → ℝ)

/-- Time-varying SE barrier $V_a^{\mathrm{SE}}(\tau, w \mid \chi) = q_a^{\mathrm{SE}}(\tau, w \mid
\chi) - \beta_a^{\mathrm{SE}}(\tau)$. -/
def seBarrierVal (τ : ℝ) (w : SubState S d) (χ : C) : ℝ := q τ w χ - β τ

@[simp] theorem seBarrierVal_apply (τ : ℝ) (w : SubState S d) (χ : C) :
    seBarrierVal q β τ w χ = q τ w χ - β τ := by rfl

/-- Weighted SE allocation:
$\zeta_{a,i}^{\mathrm{SE}} = w_{a,i}^{\mathrm{SE}} (\partial_\tau q_a - \dot{\beta}_a +
\alpha_a(q_a - \beta_a))$. -/
noncomputable def seZetaAlloc (wAlloc : Fin N → ℝ) (τ : ℝ) (w : SubState S d) (χ : C)
    (i : Fin N) : ℝ :=
  wAlloc i * (timePartial (fun s u ↦ q s u χ) τ w - derivWithin β (Icc 0 1) τ +
    α (seBarrierVal q β τ w χ))

@[simp] theorem seZetaAlloc_apply (wAlloc : Fin N → ℝ) (τ : ℝ) (w : SubState S d) (χ : C)
    (i : Fin N) :
    seZetaAlloc q β α wAlloc τ w χ i = wAlloc i * (timePartial (fun s u ↦ q s u χ) τ w -
      derivWithin β (Icc 0 1) τ + α (seBarrierVal q β τ w χ)) := by rfl

private noncomputable def singleSubStateCLM (i : S) : AgentState d →L[ℝ] SubState S d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ PiLp.single 2 i v
      map_add' := fun a b ↦ by ext j k; by_cases h : j = i <;> simp [h]
      map_smul' := fun (c : ℝ) a ↦ by ext j k; by_cases h : j = i <;> simp [h] }

private lemma differentiableAt_subState_update {Z : Set (AgentState d)} (hZ : IsOpen Z)
    {q : ℝ → SubState S d → C → ℝ} {χ : C}
    (hq : ContDiffOn ℝ 1 (fun p : ℝ × SubState S d ↦ q p.1 p.2 χ) (Icc 0 1 ×ˢ subDomain S Z))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {w : SubState S d} (hw : w ∈ subDomain S Z) (i : S) :
    DifferentiableAt ℝ (fun x ↦ q τ (subUpdate w i x) χ) (w i) := by
  have heq : subUpdate w i = fun x ↦ (w - singleSubStateCLM i (w i)) + singleSubStateCLM i x := by
    ext x j k; by_cases h : j = i
    · subst h; simp [subUpdate_apply_same, singleSubStateCLM]
    · simp [singleSubStateCLM, h]
  have hdiff : DifferentiableAt ℝ (subUpdate w i) (w i) := by
    rw [heq]; exact (differentiableAt_const _).add (singleSubStateCLM i).differentiableAt
  have h_nhds : {x | (τ, subUpdate w i x) ∈ Icc 0 1 ×ˢ subDomain S Z} ∈ 𝓝 (w i) :=
    Filter.mem_of_superset (hdiff.continuousAt.preimage_mem_nhds
      (by rw [subUpdate_self]; exact (isOpen_subDomain hZ).mem_nhds hw)) fun _ hx ↦ ⟨hτ, hx⟩
  have h_q : DifferentiableWithinAt ℝ (fun p : ℝ × SubState S d ↦ q p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain S Z) (τ, subUpdate w i (w i)) := by
    rw [subUpdate_self]; exact (hq.differentiableOn (by simp)) (τ, w) ⟨hτ, hw⟩
  exact (h_q.comp (w i) ((differentiableAt_const τ).prodMk hdiff).differentiableWithinAt
    (fun _ hx ↦ hx)).differentiableAt h_nhds

/-- Subtracting $\beta(\tau)$ preserves $\nabla_{z_i}(q - \beta) = \nabla_{z_i} q$. -/
theorem subAgentGrad_seBarrierVal {Z : Set (AgentState d)} (hZ : IsOpen Z)
    {q : ℝ → SubState S d → C → ℝ} {β : ℝ → ℝ} {χ : C}
    (hq : ContDiffOn ℝ 1 (fun p : ℝ × SubState S d ↦ q p.1 p.2 χ) (Icc 0 1 ×ˢ subDomain S Z))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {w : SubState S d} (hw : w ∈ subDomain S Z) (i : S) :
    subAgentGrad (fun u ↦ seBarrierVal q β τ u χ) i w = subAgentGrad (fun u ↦ q τ u χ) i w :=
  subAgentGrad_sub_time (fun s u ↦ q s u χ) β τ i w
    (differentiableAt_subState_update hZ hq hτ hw i)

/-- Time partial derivative $\partial_\tau(q - \beta) = \partial_\tau q - \dot{\beta}$. -/
theorem timePartial_seBarrierVal {Z : Set (AgentState d)} {q : ℝ → SubState S d → C → ℝ}
    {β : ℝ → ℝ} {χ : C}
    (hq : ContDiffOn ℝ 1 (fun p : ℝ × SubState S d ↦ q p.1 p.2 χ) (Icc 0 1 ×ˢ subDomain S Z))
    (hβ : ContDiffOn ℝ 1 β (Icc 0 1))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {w : SubState S d} (hw : w ∈ subDomain S Z) :
    timePartial (fun s u ↦ seBarrierVal q β s u χ) τ w =
      timePartial (fun s u ↦ q s u χ) τ w - derivWithin β (Icc 0 1) τ := by
  rw [timePartial_def, timePartial_def]
  have h_q := (hq.differentiableOn (by simp)) (τ, w) ⟨hτ, hw⟩
  have hmap : MapsTo (fun s : ℝ ↦ (s, w)) (Icc 0 1) (Icc 0 1 ×ˢ subDomain S Z) :=
    fun s hs ↦ ⟨hs, hw⟩
  have hq_t : DifferentiableWithinAt ℝ (fun s ↦ q s w χ) (Icc 0 1) τ := by
    simpa [Function.comp_def] using
      h_q.comp τ (differentiableWithinAt_id.prodMk (differentiableWithinAt_const w)) hmap
  exact derivWithin_sub hq_t ((hβ.differentiableOn (by simp)) τ hτ)

/-- Regularity $C^1$ of `seBarrierVal q β` on $[0, 1] \times \mathcal{Z}^S$. -/
theorem contDiffOn_seBarrierVal {Z : Set (AgentState d)} {q : ℝ → SubState S d → C → ℝ}
    {β : ℝ → ℝ} {χ : C}
    (hq : ContDiffOn ℝ 1 (fun p : ℝ × SubState S d ↦ q p.1 p.2 χ) (Icc 0 1 ×ˢ subDomain S Z))
    (hβ : ContDiffOn ℝ 1 β (Icc 0 1)) :
    ContDiffOn ℝ 1 (fun p : ℝ × SubState S d ↦ seBarrierVal q β p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain S Z) :=
  hq.sub (hβ.comp contDiffOn_fst (fun _ hp ↦ hp.1))

end BarrierDefs

section FactorDefs
variable {N d : ℕ} {C A : Type*} [Fintype A] [DecidableEq A] (G : SEFactorGraph N A)
  (q : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ) (β α : A → ℝ → ℝ)

/-- Factor-indexed barrier family $a \mapsto V_a^{\mathrm{SE}}$ on an `SEFactorGraph`. -/
def seFactorV (a : A) (τ : ℝ) (w : SubState (G.incidentAgents a) d) (χ : C) : ℝ :=
  seBarrierVal (q a) (β a) τ w χ

@[simp] theorem seFactorV_apply (a : A) (τ : ℝ) (w : SubState (G.incidentAgents a) d) (χ : C) :
    seFactorV G q β a τ w χ = seBarrierVal (q a) (β a) τ w χ := by rfl

/-- Factor-indexed allocation family with static weights `wAlloc : A → Fin N → ℝ`. -/
noncomputable def seFactorZeta (wAlloc : A → Fin N → ℝ) (a : A) (i : Fin N) (τ : ℝ)
    (z : JointState N d) (χ : C) : ℝ :=
  seZetaAlloc (q a) (β a) (α a) (wAlloc a) τ (subStateRestrict (G.incidentAgents a) z) χ i

@[simp] theorem seFactorZeta_apply (wAlloc : A → Fin N → ℝ) (a : A) (i : Fin N) (τ : ℝ)
    (z : JointState N d) (χ : C) :
    seFactorZeta G q β α wAlloc a i τ z χ = seZetaAlloc (q a) (β a) (α a) (wAlloc a) τ
      (subStateRestrict (G.incidentAgents a) z) χ i := by rfl

/-- Factor-indexed allocation family with time/state-varying weights. -/
noncomputable def seFactorZetaTime (wAlloc : A → ℝ → JointState N d → Fin N → ℝ)
    (a : A) (i : Fin N) (τ : ℝ) (z : JointState N d) (χ : C) : ℝ :=
  seZetaAlloc (q a) (β a) (α a) (wAlloc a τ z) τ (subStateRestrict (G.incidentAgents a) z) χ i

@[simp] theorem seFactorZetaTime_apply (wAlloc : A → ℝ → JointState N d → Fin N → ℝ)
    (a : A) (i : Fin N) (τ : ℝ) (z : JointState N d) (χ : C) :
    seFactorZetaTime G q β α wAlloc a i τ z χ = seZetaAlloc (q a) (β a) (α a) (wAlloc a τ z) τ
      (subStateRestrict (G.incidentAgents a) z) χ i := by rfl

/-- Time- and state-varying SE allocation satisfies `SatisfiesSEAllocation` when
$\sum_i w_{a,i}^{\mathrm{SE}}(\tau, \mathbf{z}) = 1$. -/
theorem satisfiesSEAllocation_seBarrierTime {G : SEFactorGraph N A} {Z : Set (AgentState d)}
    {q : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ} {β α : A → ℝ → ℝ}
    {wAlloc : A → ℝ → JointState N d → Fin N → ℝ} {χ : C} {a : A}
    (hq : ContDiffOn ℝ 1 (fun p : ℝ × SubState (G.incidentAgents a) d ↦ q a p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain (G.incidentAgents a) Z))
    (hβ : ContDiffOn ℝ 1 (β a) (Icc 0 1))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {z : JointState N d} (hz : z ∈ jointDomain N Z)
    (hw_sum : ∑ i ∈ G.incidentAgents a, wAlloc a τ z i = 1) :
    SatisfiesSEAllocation G (seFactorV G q β) α (seFactorZetaTime G q β α wAlloc) χ a τ z := by
  rw [satisfiesSEAllocation_iff]
  have htime := timePartial_seBarrierVal hq hβ hτ
    (subStateRestrict_mem_subDomain (G.incidentAgents a) hz)
  simp only [seFactorZetaTime_apply, seZetaAlloc_apply, seFactorV_apply]
  rw [← Finset.sum_mul, hw_sum, one_mul, ← htime]

/-- Weighted SE allocation satisfies
`SatisfiesSEAllocation` when $\sum_i w_{a,i}^{\mathrm{SE}} = 1$. -/
theorem satisfiesSEAllocation_seBarrier {G : SEFactorGraph N A} {Z : Set (AgentState d)}
    {q : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ} {β α : A → ℝ → ℝ}
    {wAlloc : A → Fin N → ℝ} {χ : C} {a : A}
    (hq : ContDiffOn ℝ 1 (fun p : ℝ × SubState (G.incidentAgents a) d ↦ q a p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain (G.incidentAgents a) Z))
    (hβ : ContDiffOn ℝ 1 (β a) (Icc 0 1))
    (hw_sum : ∑ i ∈ G.incidentAgents a, wAlloc a i = 1)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {z : JointState N d} (hz : z ∈ jointDomain N Z) :
    SatisfiesSEAllocation G (seFactorV G q β) α (seFactorZeta G q β α wAlloc) χ a τ z :=
  satisfiesSEAllocation_seBarrierTime (wAlloc := fun a' _ _ ↦ wAlloc a') hq hβ hτ hz hw_sum

end FactorDefs

/-! ## 2. Finite-Horizon Convergence for SE Guidance -/

section FiniteHorizon
variable {N d : ℕ} {m : Fin N → ℕ} {C A : Type*} [Fintype A] [DecidableEq A]
  {G : SEFactorGraph N A} {Z : Set (AgentState d)}
  {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
  {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
  {α : A → ℝ → ℝ} {χ : C} {u : (i : Fin N) → ℝ → AgentState (m i)} {z : ℝ → JointState N d}
  {a : A}

/-- **General SE barrier invariance** (`results/prof_SE_finite.tex`): any $C^1$ barrier
$V_a^{\mathrm{SE}}$ satisfying `SatisfiesSEAllocation` and `SatisfiesSELocal` for all
$i \in \mathcal{S}_a^{\mathrm{SE}}$ with $V_a^{\mathrm{SE}}(0) \le 0$ stays nonpositive on
$[0, 1]$. -/
theorem se_finite_horizon_of_allocation (hZ : IsOpen Z)
    {V : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ}
    {ζ : A → Fin N → ℝ → JointState N d → C → ℝ}
    (hV : ContDiffOn ℝ 1 (fun p : ℝ × SubState (G.incidentAgents a) d ↦ V a p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain (G.incidentAgents a) Z))
    (hα : ODE.IsExtendedClassKInf (α a))
    (hstart : V a 0 (subStateRestrict (G.incidentAgents a) (z 0)) χ ≤ 0)
    (hz : IsGuidedTrajectory Z fθ g χ u z)
    (halloc : ∀ τ ∈ Icc (0 : ℝ) 1, SatisfiesSEAllocation G V α ζ χ a τ (z τ))
    (hlocal : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : G.incidentAgents a,
      SatisfiesSELocal G fθ g V ζ χ a i τ (z τ) (u i.1 τ)) :
    ∀ τ ∈ Icc (0 : ℝ) 1, V a τ (subStateRestrict (G.incidentAgents a) (z τ)) χ ≤ 0 := by
  obtain ⟨hz_mem, hz_deriv⟩ := isGuidedTrajectory_iff.mp hz
  let w : ℝ → SubState (G.incidentAgents a) d := fun s ↦ subStateRestrict (G.incidentAgents a) (z s)
  have hw_mem : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ subDomain (G.incidentAgents a) Z :=
    fun s hs ↦ subStateRestrict_mem_subDomain (G.incidentAgents a) (hz_mem s hs)
  let phi : ℝ → ℝ := fun s ↦ V a s (w s) χ
  let phi' : ℝ → ℝ := fun s ↦ timePartial (fun t u ↦ V a t u χ) s (w s) +
    ∑ i : G.incidentAgents a, ⟪subAgentGrad (fun u ↦ V a s u χ) i (w s),
      fθ i.1 s (z s) χ + controlAct (g i.1 s (z s) χ) (u i.1 s)⟫_ℝ
  have hphi_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt phi (phi' τ) (Icc 0 1) τ := fun τ hτ ↦
    hasDerivWithinAt_comp_subState hZ (F := fun t u ↦ V a t u χ) hV hτ hw_mem fun i ↦ by
      simpa [w, subStateRestrict_apply] using hz_deriv i.1 τ hτ
  have hineq : ∀ τ ∈ Icc (0 : ℝ) 1, phi' τ + α a (phi τ) ≤ 0 := fun τ hτ ↦ by
    have hsum_local : ∑ i : G.incidentAgents a, (⟪subAgentGrad (fun u ↦ V a τ u χ) i (w τ),
        fθ i.1 τ (z τ) χ + controlAct (g i.1 τ (z τ) χ) (u i.1 τ)⟫_ℝ + ζ a i.1 τ (z τ) χ) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ satisfiesSELocal_iff.mp (hlocal τ hτ i)
    have hsum_split : (∑ i : G.incidentAgents a, (⟪subAgentGrad (fun u ↦ V a τ u χ) i (w τ),
        fθ i.1 τ (z τ) χ + controlAct (g i.1 τ (z τ) χ) (u i.1 τ)⟫_ℝ + ζ a i.1 τ (z τ) χ)) =
        (∑ i : G.incidentAgents a, ⟪subAgentGrad (fun u ↦ V a τ u χ) i (w τ),
          fθ i.1 τ (z τ) χ + controlAct (g i.1 τ (z τ) χ) (u i.1 τ)⟫_ℝ) +
        ∑ i ∈ G.incidentAgents a, ζ a i τ (z τ) χ := by
      rw [Finset.sum_add_distrib]; congr 1
      exact Finset.sum_attach (G.incidentAgents a) fun i ↦ ζ a i τ (z τ) χ
    have ha_eq := satisfiesSEAllocation_iff.mp (halloc τ hτ)
    change ∑ i ∈ G.incidentAgents a, ζ a i τ (z τ) χ =
      timePartial (fun s u ↦ V a s u χ) τ (w τ) + α a (phi τ) at ha_eq
    linarith [hsum_local, hsum_split, ha_eq]
  have hneg_nonneg : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ -phi τ := by
    refine ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc (g := fun s ↦ -phi s)
      (g' := fun s ↦ -phi' s)
      (show ContinuousOn phi (Icc 0 1) from fun τ hτ ↦ (hphi_deriv τ hτ).continuousWithinAt).neg
      (neg_nonneg.mpr hstart) (fun s hs ↦ ?_) fun s hs hneg ↦ ?_
    · have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici s] s := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs.2),
          self_mem_nhdsWithin] with t ht1 ht2; exact ⟨hs.1.trans ht2, ht1.le⟩
      exact (hphi_deriv s (Ico_subset_Icc_self hs)).neg.mono_of_mem_nhdsWithin hnhds
    · have hαpos : 0 < α a (phi s) := hα.pos_of_pos (by linarith)
      linarith [hineq s (Ico_subset_Icc_self hs)]
  intro τ hτ; linarith [hneg_nonneg τ hτ]

section FiniteHorizonQ
variable {q : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ} {β : A → ℝ → ℝ}

/-- **Finite-horizon convergence for SE guidance**. -/
theorem se_finite_horizon (hZ : IsOpen Z) {wAlloc : A → Fin N → ℝ}
    (hq : ContDiffOn ℝ 1 (fun p : ℝ × SubState (G.incidentAgents a) d ↦ q a p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain (G.incidentAgents a) Z))
    (hβ : ContDiffOn ℝ 1 (β a) (Icc 0 1)) (hα : ODE.IsExtendedClassKInf (α a))
    (hw_nonneg : ∀ i ∈ G.incidentAgents a, 0 ≤ wAlloc a i)
    (hw_sum : ∑ i ∈ G.incidentAgents a, wAlloc a i = 1)
    (hstart : q a 0 (subStateRestrict (G.incidentAgents a) (z 0)) χ ≤ β a 0)
    (hz : IsGuidedTrajectory Z fθ g χ u z)
    (hlocal : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : G.incidentAgents a,
      SatisfiesSELocal G fθ g (seFactorV G q β) (seFactorZeta G q β α wAlloc)
        χ a i τ (z τ) (u i.1 τ)) :
    ∀ τ ∈ Icc (0 : ℝ) 1, q a τ (subStateRestrict (G.incidentAgents a) (z τ)) χ ≤ β a τ := by
  have _ := hw_nonneg
  have hres := se_finite_horizon_of_allocation hZ (contDiffOn_seBarrierVal hq hβ) hα
    (by rw [seFactorV_apply, seBarrierVal_apply]; linarith) hz
    (fun τ hτ ↦ satisfiesSEAllocation_seBarrier hq hβ hw_sum hτ
      ((isGuidedTrajectory_iff.mp hz).1 τ hτ)) hlocal
  intro τ hτ; have hle := hres τ hτ; rw [seFactorV_apply, seBarrierVal_apply] at hle; linarith

/-- Terminal satisfaction corollary of `\label{thm:SE_finite_horizon}` when
$\beta_a^{\mathrm{SE}}(1) = 0$. -/
theorem se_finite_horizon_terminal (hZ : IsOpen Z) {wAlloc : A → Fin N → ℝ}
    (hq : ContDiffOn ℝ 1 (fun p : ℝ × SubState (G.incidentAgents a) d ↦ q a p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain (G.incidentAgents a) Z))
    (hβ : ContDiffOn ℝ 1 (β a) (Icc 0 1)) (hα : ODE.IsExtendedClassKInf (α a))
    (hw_nonneg : ∀ i ∈ G.incidentAgents a, 0 ≤ wAlloc a i)
    (hw_sum : ∑ i ∈ G.incidentAgents a, wAlloc a i = 1)
    (hstart : q a 0 (subStateRestrict (G.incidentAgents a) (z 0)) χ ≤ β a 0)
    (hβ_end : β a 1 = 0) (hz : IsGuidedTrajectory Z fθ g χ u z)
    (hlocal : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : G.incidentAgents a,
      SatisfiesSELocal G fθ g (seFactorV G q β) (seFactorZeta G q β α wAlloc)
        χ a i τ (z τ) (u i.1 τ)) :
    q a 1 (subStateRestrict (G.incidentAgents a) (z 1)) χ ≤ 0 := by
  linarith [se_finite_horizon hZ hq hβ hα hw_nonneg hw_sum hstart hz hlocal 1
    ⟨zero_le_one, le_rfl⟩]

/-- Time- and state-varying adaptive-weight version of `\label{thm:SE_finite_horizon}`. -/
theorem se_finite_horizon_timeVarying (hZ : IsOpen Z)
    {wAlloc : A → ℝ → JointState N d → Fin N → ℝ}
    (hq : ContDiffOn ℝ 1 (fun p : ℝ × SubState (G.incidentAgents a) d ↦ q a p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain (G.incidentAgents a) Z))
    (hβ : ContDiffOn ℝ 1 (β a) (Icc 0 1)) (hα : ODE.IsExtendedClassKInf (α a))
    (hw_nonneg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i ∈ G.incidentAgents a, 0 ≤ wAlloc a τ (z τ) i)
    (hw_sum : ∀ τ ∈ Icc (0 : ℝ) 1, ∑ i ∈ G.incidentAgents a, wAlloc a τ (z τ) i = 1)
    (hstart : q a 0 (subStateRestrict (G.incidentAgents a) (z 0)) χ ≤ β a 0)
    (hz : IsGuidedTrajectory Z fθ g χ u z)
    (hlocal : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : G.incidentAgents a,
      SatisfiesSELocal G fθ g (seFactorV G q β) (seFactorZetaTime G q β α wAlloc)
        χ a i τ (z τ) (u i.1 τ)) :
    ∀ τ ∈ Icc (0 : ℝ) 1, q a τ (subStateRestrict (G.incidentAgents a) (z τ)) χ ≤ β a τ := by
  have _ := hw_nonneg
  have hres := se_finite_horizon_of_allocation hZ (contDiffOn_seBarrierVal hq hβ) hα
    (by rw [seFactorV_apply, seBarrierVal_apply]; linarith) hz
    (fun τ hτ ↦ satisfiesSEAllocation_seBarrierTime hq hβ hτ
      ((isGuidedTrajectory_iff.mp hz).1 τ hτ) (hw_sum τ hτ)) hlocal
  intro τ hτ; have hle := hres τ hτ; rw [seFactorV_apply, seBarrierVal_apply] at hle; linarith

end FiniteHorizonQ
end FiniteHorizon

/-! ## 3. Affine SE Constraint Form and Normalized Alignment -/

section AffineSE
variable {N d : ℕ} {m : Fin N → ℕ} {C A : Type*} [Fintype A] [DecidableEq A]
  (G : SEFactorGraph N A)
  (fθ : Fin N → ℝ → JointState N d → C → AgentState d)
  (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
  (q : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ)

/-- Control-effectiveness vector $\ell_{a,i}^{\mathrm{SE}} = g_i^\top \nabla_{z_i} q_a$. -/
noncomputable def seEll (χ : C) (a : A) (i : G.incidentAgents a) (τ : ℝ) (z : JointState N d) :
    AgentState (m i.1) :=
  controlTransposeAct (g i.1 τ z χ)
    (subAgentGrad (fun w ↦ q a τ w χ) i (subStateRestrict (G.incidentAgents a) z))

@[simp] theorem seEll_apply (χ : C) (a : A) (i : G.incidentAgents a) (τ : ℝ) (z : JointState N d) :
    seEll G g q χ a i τ z = controlTransposeAct (g i.1 τ z χ)
      (subAgentGrad (fun w ↦ q a τ w χ) i (subStateRestrict (G.incidentAgents a) z)) := by rfl

/-- Affine offset $b_{a,i}^{\mathrm{SE}} = (\nabla_{z_i} q_a)^\top f_i^\theta +
\zeta_{a,i}^{\mathrm{SE}}$. -/
noncomputable def seB (ζ : A → Fin N → ℝ → JointState N d → C → ℝ)
    (χ : C) (a : A) (i : G.incidentAgents a) (τ : ℝ) (z : JointState N d) : ℝ :=
  ⟪subAgentGrad (fun w ↦ q a τ w χ) i (subStateRestrict (G.incidentAgents a) z),
    fθ i.1 τ z χ⟫_ℝ + ζ a i.1 τ z χ

@[simp] theorem seB_apply (ζ : A → Fin N → ℝ → JointState N d → C → ℝ)
    (χ : C) (a : A) (i : G.incidentAgents a) (τ : ℝ) (z : JointState N d) :
    seB G fθ q ζ χ a i τ z =
      ⟪subAgentGrad (fun w ↦ q a τ w χ) i (subStateRestrict (G.incidentAgents a) z),
        fθ i.1 τ z χ⟫_ℝ + ζ a i.1 τ z χ := by rfl

/-- Equivalence between `SatisfiesSELocal` and $\langle \ell_{a,i}^{\mathrm{SE}}, u_i \rangle +
b_{a,i}^{\mathrm{SE}} \le 0$. -/
theorem satisfiesSELocal_iff_inner_seEll_add_seB {G : SEFactorGraph N A} {Z : Set (AgentState d)}
    (hZ : IsOpen Z) {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {q : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ}
    {β : A → ℝ → ℝ} {ζ : A → Fin N → ℝ → JointState N d → C → ℝ} {χ : C} {a : A}
    (hq : ContDiffOn ℝ 1 (fun p : ℝ × SubState (G.incidentAgents a) d ↦ q a p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain (G.incidentAgents a) Z))
    {i : G.incidentAgents a} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {z : JointState N d} (hz : z ∈ jointDomain N Z) (u_i : AgentState (m i.1)) :
    SatisfiesSELocal G fθ g (seFactorV G q β) ζ χ a i τ z u_i ↔
      ⟪seEll G g q χ a i τ z, u_i⟫_ℝ + seB G fθ q ζ χ a i τ z ≤ 0 := by
  have hgrad := subAgentGrad_seBarrierVal (β := β a) hZ hq hτ
    (subStateRestrict_mem_subDomain (G.incidentAgents a) hz) i
  have hfun : (fun w ↦ seFactorV G q β a τ w χ) = fun w ↦ seBarrierVal (q a) (β a) τ w χ :=
    funext fun w ↦ seFactorV_apply G q β a τ w χ
  rw [satisfiesSELocal_iff, hfun, hgrad, inner_add_right,
    inner_controlAct_eq (g i.1 τ z χ) _ u_i, seEll_apply, seB_apply]
  constructor <;> intro h <;> linarith

end AffineSE

section Alignment
variable {m : ℕ}

/-- Safe unit normalization $\hat{v} = v / \|v\|$ if $v \ne 0$, else $0$. -/
noncomputable def unitVecOrZero (v : AgentState m) : AgentState m :=
  if v = 0 then 0 else (‖v‖⁻¹) • v

theorem unitVecOrZero_def :
    (unitVecOrZero : AgentState m → AgentState m) =
      fun v ↦ if v = 0 then 0 else (‖v‖⁻¹) • v := by rfl

@[simp] theorem unitVecOrZero_zero : unitVecOrZero (0 : AgentState m) = 0 := by
  simp [unitVecOrZero_def]

theorem unitVecOrZero_of_ne_zero {v : AgentState m} (hv : v ≠ 0) :
    unitVecOrZero v = (‖v‖⁻¹) • v := by simp [unitVecOrZero_def, hv]

@[simp] theorem unitVecOrZero_eq_zero_iff {v : AgentState m} : unitVecOrZero v = 0 ↔ v = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [unitVecOrZero_of_ne_zero hv, smul_eq_zero]; simp [hv, norm_eq_zero]

theorem norm_unitVecOrZero_of_ne_zero {v : AgentState m} (hv : v ≠ 0) : ‖unitVecOrZero v‖ = 1 := by
  rw [unitVecOrZero_of_ne_zero hv, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

theorem norm_unitVecOrZero_le_one (v : AgentState m) : ‖unitVecOrZero v‖ ≤ 1 := by
  by_cases hv : v = 0 <;> simp [hv, norm_unitVecOrZero_of_ne_zero]

theorem norm_smul_unitVecOrZero (v : AgentState m) : ‖v‖ • unitVecOrZero v = v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [unitVecOrZero_of_ne_zero hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

theorem inner_self_unitVecOrZero (v : AgentState m) : ⟪v, unitVecOrZero v⟫_ℝ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [unitVecOrZero_of_ne_zero hv, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inv_mul_eq_div, sq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hv)]

/-- Normalized directional alignment $\eta = \langle \hat{\ell}_1, \hat{\ell}_2 \rangle$. -/
noncomputable def etaAlign (l₁ l₂ : AgentState m) : ℝ := ⟪unitVecOrZero l₁, unitVecOrZero l₂⟫_ℝ

theorem etaAlign_def (l₁ l₂ : AgentState m) :
    etaAlign l₁ l₂ = ⟪unitVecOrZero l₁, unitVecOrZero l₂⟫_ℝ := by rfl

theorem etaAlign_comm (l₁ l₂ : AgentState m) : etaAlign l₁ l₂ = etaAlign l₂ l₁ := by
  rw [etaAlign_def, etaAlign_def, real_inner_comm]

@[simp] theorem etaAlign_zero_left (l : AgentState m) : etaAlign 0 l = 0 := by simp [etaAlign_def]

@[simp] theorem etaAlign_zero_right (l : AgentState m) : etaAlign l 0 = 0 := by simp [etaAlign_def]

theorem etaAlign_mem_Icc (l₁ l₂ : AgentState m) : etaAlign l₁ l₂ ∈ Icc (-1) 1 := by
  apply abs_le.mp; rw [etaAlign_def]
  calc |⟪unitVecOrZero l₁, unitVecOrZero l₂⟫_ℝ|
      ≤ ‖unitVecOrZero l₁‖ * ‖unitVecOrZero l₂‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul (norm_unitVecOrZero_le_one l₁) (norm_unitVecOrZero_le_one l₂)
        (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

theorem inner_unitVecOrZero_eq (l₁ l₂ : AgentState m) :
    ⟪l₁, unitVecOrZero l₂⟫_ℝ = ‖l₁‖ * etaAlign l₁ l₂ := by
  conv_lhs => rw [← norm_smul_unitVecOrZero l₁]
  rw [real_inner_smul_left, etaAlign_def]

theorem inner_eq_norm_mul_etaAlign (l₁ l₂ : AgentState m) :
    ⟪l₁, l₂⟫_ℝ = ‖l₁‖ * ‖l₂‖ * etaAlign l₁ l₂ := by
  conv_lhs => rw [← norm_smul_unitVecOrZero l₁, ← norm_smul_unitVecOrZero l₂]
  rw [real_inner_smul_left, real_inner_smul_right, etaAlign_def]; ring

end Alignment

/-! ## 4. Explicit $C^2$ Spline $\phi_\delta$ and Adaptive SE Weights -/

/-- Explicit $C^2$ conflict-blending function $\phi_\delta : \mathbb{R} \to \mathbb{R}$ from
`results/prof_coro_SE.tex`. -/
noncomputable def phiDelta (δ η : ℝ) : ℝ :=
  if η ≤ -δ then η else if δ ≤ η then 0 else δ * (η / δ - 1) ^ 3 * (η / δ + 3) / 16

theorem phiDelta_def (δ η : ℝ) : phiDelta δ η =
    if η ≤ -δ then η else if δ ≤ η then 0 else δ * (η / δ - 1) ^ 3 * (η / δ + 3) / 16 := by rfl

theorem phiDelta_of_le_neg {δ η : ℝ} (hη : η ≤ -δ) : phiDelta δ η = η := by
  rw [phiDelta_def, ite_eq_left_iff.mpr fun h ↦ (h hη).elim]

theorem phiDelta_of_ge {δ η : ℝ} (hδ : 0 < δ) (hη : δ ≤ η) : phiDelta δ η = 0 := by
  rw [phiDelta_def, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_left_iff.mpr fun h ↦ (h hη).elim]

theorem phiDelta_of_abs_lt {δ η : ℝ} (hη : |η| < δ) :
    phiDelta δ η = δ * (η / δ - 1) ^ 3 * (η / δ + 3) / 16 := by
  have hb := abs_lt.mp hη
  rw [phiDelta_def, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_right_iff.mpr fun h ↦ by linarith]

theorem phiDelta_nonpos {δ : ℝ} (hδ : 0 < δ) (η : ℝ) : phiDelta δ η ≤ 0 := by
  rw [phiDelta_def]; split_ifs with h1 h2
  · linarith
  · exact le_rfl
  · push Not at h1 h2
    have hlt : η / δ - 1 < 0 := sub_neg.mpr ((div_lt_one hδ).mpr h2)
    have hgt : 0 < η / δ + 3 := by
      have : -1 < η / δ := (lt_div_iff₀ hδ).mpr (by linarith); linarith
    have hpow : (η / δ - 1) ^ 3 < 0 := (Odd.pow_neg_iff (by decide : Odd 3)).mpr hlt
    exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ hpow) hgt)
      (by norm_num)).le

theorem phiDelta_le_self {δ : ℝ} (hδ : 0 < δ) (η : ℝ) : phiDelta δ η ≤ η := by
  rw [phiDelta_def]; split_ifs with h1 h2
  · exact le_rfl
  · linarith
  · push Not at h1 h2; let u := η / δ
    have hu1 : -1 < u := (lt_div_iff₀ hδ).mpr (by linarith)
    have hu2 : u < 1 := (div_lt_one hδ).mpr h2
    have hpoly : (u - 1) ^ 3 * (u + 3) - 16 * u = (u + 1) ^ 3 * (u - 3) := by ring
    have hle0 : (u + 1) ^ 3 * (u - 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) 3) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (by linarith : (u - 1) ^ 3 * (u + 3) ≤ 16 * u) hδ.le
    have hη_eq : δ * (16 * u) = 16 * η := by dsimp [u]; field_simp [hδ.ne']
    linarith

theorem phiDelta_le_min {δ : ℝ} (hδ : 0 < δ) (η : ℝ) : phiDelta δ η ≤ min η 0 :=
  le_min (phiDelta_le_self hδ η) (phiDelta_nonpos hδ η)

theorem neg_one_le_phiDelta {δ η : ℝ} (hδ : δ ∈ Ioo 0 1) (hη : η ∈ Icc (-1) 1) :
    -1 ≤ phiDelta δ η := by
  rw [phiDelta_def]; split_ifs with h1 h2
  · exact hη.1
  · linarith
  · push Not at h1 h2; let u := η / δ
    have hu1 : -1 < u := (lt_div_iff₀ hδ.1).mpr (by linarith)
    have hu2 : u < 1 := (div_lt_one hδ.1).mpr h2
    have hpoly : (u - 1) ^ 3 * (u + 3) + 16 = (u + 1) * (u ^ 3 - u ^ 2 - 5 * u + 13) := by ring
    have hcub : -1 ≤ u ^ 3 := by
      have hfac : u ^ 3 + 1 = (u + 1) * (u ^ 2 - u + 1) := by ring
      nlinarith [sq_nonneg (u - 1 / 2)]
    have hsq : u ^ 2 ≤ 1 := by nlinarith
    have hge16 : -16 ≤ (u - 1) ^ 3 * (u + 3) := by
      nlinarith [hpoly,
        mul_nonneg (by linarith : 0 ≤ u + 1) (by linarith : 0 ≤ u ^ 3 - u ^ 2 - 5 * u + 13)]
    nlinarith [hδ.1, hδ.2]

theorem phiDelta_mem_Icc {δ η : ℝ} (hδ : δ ∈ Ioo 0 1) (hη : η ∈ Icc (-1) 1) :
    phiDelta δ η ∈ Icc (-1) 0 := ⟨neg_one_le_phiDelta hδ hη, phiDelta_nonpos hδ.1 η⟩

private lemma hasDerivAt_piecewise_Icc {δ : ℝ} (hδ : 0 < δ) {f fl fm fr df : ℝ → ℝ}
    (hfl_eq : ∀ t ≤ -δ, f t = fl t) (hfm_eq : ∀ t, -δ ≤ t → t ≤ δ → f t = fm t)
    (hfr_eq : ∀ t, δ ≤ t → f t = fr t) (hfl_d : ∀ t ≤ -δ, HasDerivAt fl (df t) t)
    (hfm_d : ∀ t, -δ ≤ t → t ≤ δ → HasDerivAt fm (df t) t)
    (hfr_d : ∀ t, δ ≤ t → HasDerivAt fr (df t) t) (η : ℝ) : HasDerivAt f (df η) η := by
  rcases lt_trichotomy η (-δ) with hlt | heq | hgt
  · exact (hfl_d η hlt.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ hfl_eq t ht.le)
  · rw [heq]
    have hleft := ((hfl_d (-δ) le_rfl).hasDerivWithinAt (s := Iic (-δ))).congr
      (fun t ht ↦ hfl_eq t ht) (hfl_eq _ le_rfl)
    have hnhds : Ico (-δ) δ ∈ 𝓝[Ici (-δ)] (-δ) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : -δ < δ)),
        self_mem_nhdsWithin] with t ht1 ht2; exact ⟨ht2, ht1⟩
    have hright := (hfm_d (-δ) le_rfl (by linarith)).hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun t ht ↦ hfm_eq t ht.1 ht.2.le)
      (hfm_eq (-δ) le_rfl (by linarith))
    exact (hleft.union hright).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  · rcases lt_trichotomy η δ with hlt2 | heq2 | hgt2
    · exact (hfm_d η hgt.le hlt2.le).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt hlt2) fun t ht ↦ hfm_eq t ht.1.le ht.2.le)
    · rw [heq2]
      have hnhds : Ioc (-δ) δ ∈ 𝓝[Iic δ] δ := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -δ < δ)),
          self_mem_nhdsWithin] with t ht1 ht2; exact ⟨ht1, ht2⟩
      have hleft := (hfm_d δ (by linarith) le_rfl).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun t ht ↦ hfm_eq t ht.1.le ht.2)
        (hfm_eq δ (by linarith) le_rfl)
      have hright := ((hfr_d δ le_rfl).hasDerivWithinAt (s := Ici δ)).congr
        (fun t ht ↦ hfr_eq t ht) (hfr_eq _ le_rfl)
      exact (hleft.union hright).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
    · exact (hfr_d η hgt2.le).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt2) fun t ht ↦ hfr_eq t ht.le)

/-- Regularity $\phi_\delta \in C^2(\mathbb{R})$ for any $\delta > 0$. -/
theorem contDiff_two_phiDelta {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 2 (phiDelta δ) := by
  let clampU : ℝ → ℝ := fun η ↦ max (-1 : ℝ) (min 1 (η / δ))
  let p0 : ℝ → ℝ := fun x ↦ δ * (x / δ - 1) ^ 3 * (x / δ + 3) / 16
  let p1 : ℝ → ℝ := fun x ↦ (x / δ - 1) ^ 2 * (x / δ + 2) / 4
  let g1 : ℝ → ℝ := fun η ↦ p1 (δ * clampU η)
  let g2 : ℝ → ℝ := fun η ↦ 3 * (clampU η - 1) * (clampU η + 1) / (4 * δ)
  have hclamp_cont : Continuous clampU :=
    continuous_const.max (continuous_const.min (continuous_id.div_const δ))
  have hg2_cont : Continuous g2 := (((continuous_const.mul (hclamp_cont.sub continuous_const)).mul
    (hclamp_cont.add continuous_const))).div_const (4 * δ)
  have hclamp_le : ∀ {t : ℝ}, t ≤ -δ → clampU t = -1 := fun {t} ht ↦ by
    have hdiv : t / δ ≤ -1 := (div_le_iff₀ hδ).mpr (by linarith)
    simp [clampU, min_eq_right (by linarith : t / δ ≤ 1), hdiv]
  have hclamp_ge : ∀ {t : ℝ}, δ ≤ t → clampU t = 1 := fun {t} ht ↦ by
    simp [clampU, min_eq_left ((one_le_div hδ).mpr ht)]
  have hclamp_mid : ∀ {t : ℝ}, -δ ≤ t → t ≤ δ → clampU t = t / δ := fun {t} ht1 ht2 ↦ by
    have h1 : -1 ≤ t / δ := (le_div_iff₀ hδ).mpr (by linarith)
    have h2 : t / δ ≤ 1 := (div_le_iff₀ hδ).mpr (by linarith)
    simp [clampU, min_eq_right h2, max_eq_right h1]
  have hp1_d : ∀ t : ℝ, HasDerivAt p1 (3 * (t / δ - 1) * (t / δ + 1) / (4 * δ)) t := fun t ↦ by
    have hu : HasDerivAt (fun x ↦ x / δ) (1 / δ) t := by
      simpa [one_div] using (hasDerivAt_id t).div_const δ
    have h := (((hu.sub_const 1).mul (hu.sub_const 1)).mul (hu.add_const 2)).div_const 4
    convert h using 1
    · ext x; dsimp [p1]; ring
    · dsimp; field_simp [hδ.ne']; ring
  have hp0_d : ∀ t : ℝ, HasDerivAt p0 (p1 t) t := fun t ↦ by
    have hu : HasDerivAt (fun x ↦ x / δ) (1 / δ) t := by
      simpa [one_div] using (hasDerivAt_id t).div_const δ
    have h := (((((hu.sub_const 1).mul (hu.sub_const 1)).mul (hu.sub_const 1)).const_mul δ).mul
      (hu.add_const 3)).div_const 16
    convert h using 1
    · ext x; dsimp [p0]; ring
    · dsimp [p1]; field_simp [hδ.ne']; ring
  have hg1_deriv : ∀ η : ℝ, HasDerivAt g1 (g2 η) η :=
    hasDerivAt_piecewise_Icc hδ (fl := fun _ ↦ 1) (fm := p1) (fr := fun _ ↦ 0)
      (fun t ht ↦ by simp [g1, p1, hclamp_le ht]; field_simp [hδ.ne']; ring)
      (fun t ht1 ht2 ↦ by simp [g1, hclamp_mid ht1 ht2, mul_div_cancel₀ _ hδ.ne'])
      (fun t ht ↦ by simp [g1, p1, hclamp_ge ht, mul_one, div_self hδ.ne'])
      (fun t ht ↦ by simpa [g2, hclamp_le ht] using hasDerivAt_const t (1 : ℝ))
      (fun t ht1 ht2 ↦ by simpa [g2, hclamp_mid ht1 ht2] using hp1_d t)
      (fun t ht ↦ by simpa [g2, hclamp_ge ht] using hasDerivAt_const t (0 : ℝ))
  have hg1_cd : ContDiff ℝ ((0 : WithTop ℕ∞) + 1) g1 := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun η ↦ (hg1_deriv η).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv g1 = g2 from funext fun η ↦ (hg1_deriv η).deriv]
    exact contDiff_zero.mpr hg2_cont
  have hphi_deriv : ∀ η : ℝ, HasDerivAt (phiDelta δ) (g1 η) η :=
    hasDerivAt_piecewise_Icc hδ (fl := id) (fm := p0) (fr := fun _ ↦ 0)
      (fun t ht ↦ phiDelta_of_le_neg ht)
      (fun t ht1 ht2 ↦ by
        rcases eq_or_lt_of_le ht1 with heq1 | h1
        · rw [← heq1, phiDelta_of_le_neg le_rfl]; dsimp [p0]; field_simp [hδ.ne']; ring
        · rcases eq_or_lt_of_le ht2 with heq2 | h2
          · rw [heq2, phiDelta_of_ge hδ le_rfl]; dsimp [p0]; field_simp [hδ.ne']; ring
          · exact phiDelta_of_abs_lt (abs_lt.mpr ⟨h1, h2⟩))
      (fun t ht ↦ phiDelta_of_ge hδ ht)
      (fun t ht ↦ by
        have h1 : g1 t = 1 := by simp [g1, p1, hclamp_le ht]; field_simp [hδ.ne']; ring
        simpa [h1] using hasDerivAt_id t)
      (fun t ht1 ht2 ↦ by
        have h1 : g1 t = p1 t := by simp [g1, hclamp_mid ht1 ht2, mul_div_cancel₀ _ hδ.ne']
        simpa [h1] using hp0_d t)
      (fun t ht ↦ by
        have h1 : g1 t = 0 := by simp [g1, p1, hclamp_ge ht, mul_one, div_self hδ.ne']
        simpa [h1] using hasDerivAt_const t (0 : ℝ))
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (phiDelta δ)
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun η ↦ (hphi_deriv η).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rwa [show deriv (phiDelta δ) = g1 from funext fun η ↦ (hphi_deriv η).deriv]

section EffDir
variable {m : ℕ}

/-- Effective direction for one active SE factor:
$d_{a,i}^{\mathrm{SE}} = \ell_{a,i}^{\mathrm{SE}}$. -/
def effDirOne (l : AgentState m) : AgentState m := l

@[simp] theorem effDirOne_apply (l : AgentState m) : effDirOne l = l := by rfl

/-- Effective direction for two active SE factors:
$d_{1,i}^{\mathrm{SE}} = \ell_{1,i}^{\mathrm{SE}} - \|\ell_{1,i}^{\mathrm{SE}}\|
\phi_\delta(\eta_i^{\mathrm{SE}}) \hat{\ell}_{2,i}^{\mathrm{SE}}$. -/
noncomputable def effDirTwo (δ : ℝ) (l₁ l₂ : AgentState m) : AgentState m :=
  l₁ - (‖l₁‖ * phiDelta δ (etaAlign l₁ l₂)) • unitVecOrZero l₂

@[simp] theorem effDirTwo_apply (δ : ℝ) (l₁ l₂ : AgentState m) :
    effDirTwo δ l₁ l₂ = l₁ - (‖l₁‖ * phiDelta δ (etaAlign l₁ l₂)) • unitVecOrZero l₂ := by rfl

theorem inner_effDirTwo_cross (δ : ℝ) (l₁ l₂ : AgentState m) :
    ⟪l₂, effDirTwo δ l₁ l₂⟫_ℝ =
      ‖l₁‖ * ‖l₂‖ * (etaAlign l₁ l₂ - phiDelta δ (etaAlign l₁ l₂)) := by
  rw [effDirTwo_apply, inner_sub_right, real_inner_smul_right, inner_self_unitVecOrZero,
    inner_eq_norm_mul_etaAlign, etaAlign_comm l₂ l₁]; ring

theorem inner_effDirTwo_cross_nonneg {δ : ℝ} (hδ : 0 < δ) (l₁ l₂ : AgentState m) :
    0 ≤ ⟪l₂, effDirTwo δ l₁ l₂⟫_ℝ := by
  rw [inner_effDirTwo_cross]
  exact mul_nonneg (mul_nonneg (norm_nonneg l₁) (norm_nonneg l₂))
    (sub_nonneg.mpr (phiDelta_le_self hδ (etaAlign l₁ l₂)))

theorem inner_effDirTwo_self (δ : ℝ) (l₁ l₂ : AgentState m) :
    ⟪l₁, effDirTwo δ l₁ l₂⟫_ℝ =
      ‖l₁‖ ^ 2 * (1 - etaAlign l₁ l₂ * phiDelta δ (etaAlign l₁ l₂)) := by
  rw [effDirTwo_apply, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
    inner_unitVecOrZero_eq]; ring

theorem inner_effDirTwo_self_nonneg {δ : ℝ} (hδ : δ ∈ Ioo 0 1) (l₁ l₂ : AgentState m) :
    0 ≤ ⟪l₁, effDirTwo δ l₁ l₂⟫_ℝ := by
  rw [inner_effDirTwo_self]
  have hη := etaAlign_mem_Icc l₁ l₂; have hφ := phiDelta_mem_Icc hδ hη
  have h1 : |etaAlign l₁ l₂ * phiDelta δ (etaAlign l₁ l₂)| ≤ 1 := by
    rw [abs_mul]
    calc |etaAlign l₁ l₂| * |phiDelta δ (etaAlign l₁ l₂)|
        ≤ 1 * 1 := mul_le_mul (abs_le.mpr hη) (abs_le.mpr ⟨hφ.1, hφ.2.trans zero_le_one⟩)
          (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (abs_le.mp h1).2)

theorem inner_effDirTwo_self_pos {δ : ℝ} (hδ : δ ∈ Ioo 0 1) {l₁ l₂ : AgentState m}
    (hd : effDirTwo δ l₁ l₂ ≠ 0) : 0 < ⟪l₁, effDirTwo δ l₁ l₂⟫_ℝ := by
  have hl1 : l₁ ≠ 0 := fun h0 ↦ hd (by simp [effDirTwo_apply, h0])
  have hη := etaAlign_mem_Icc l₁ l₂; have hφ := phiDelta_mem_Icc hδ hη
  rw [inner_effDirTwo_self]; refine mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hl1)) ?_
  by_cases hl2 : l₂ = 0
  · simp [hl2]
  · rcases lt_or_ge (-1 : ℝ) (etaAlign l₁ l₂) with hgt | hle
    · have hprod : etaAlign l₁ l₂ * phiDelta δ (etaAlign l₁ l₂) < 1 := by
        by_cases hnn : 0 ≤ etaAlign l₁ l₂
        · linarith [mul_nonpos_of_nonneg_of_nonpos hnn hφ.2]
        · push Not at hnn; linarith [mul_le_mul_of_nonpos_left hφ.1 hnn.le]
      linarith
    · have heta_eq : etaAlign l₁ l₂ = -1 := le_antisymm hle hη.1
      have hsum_sq : ‖unitVecOrZero l₁ + unitVecOrZero l₂‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, norm_unitVecOrZero_of_ne_zero hl1,
          norm_unitVecOrZero_of_ne_zero hl2, ← etaAlign_def, heta_eq]; norm_num
      have hu2 : unitVecOrZero l₂ = -unitVecOrZero l₁ := eq_neg_of_add_eq_zero_right
        (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖unitVecOrZero l₁ + unitVecOrZero l₂‖]))
      have hphi_neg1 : phiDelta δ (etaAlign l₁ l₂) = -1 :=
        heta_eq ▸ phiDelta_of_le_neg (by linarith [hδ.2])
      exfalso; apply hd
      rw [effDirTwo_apply, hphi_neg1, hu2]; simp [smul_neg, norm_smul_unitVecOrZero]

/-- Effective guidance direction $d_{a,i}^{\mathrm{SE}}$ for active factor set $S$ at agent $i$. -/
noncomputable def seEffDir {A : Type*} [DecidableEq A] (S : Finset A) (δ : ℝ)
    (l : A → AgentState m) (a : A) : AgentState m :=
  if (S.erase a).card = 1 then ∑ a' ∈ S.erase a, effDirTwo δ (l a) (l a') else effDirOne (l a)

theorem seEffDir_def {A : Type*} [DecidableEq A] (S : Finset A) (δ : ℝ)
    (l : A → AgentState m) (a : A) :
    seEffDir S δ l a = if (S.erase a).card = 1 then
      ∑ a' ∈ S.erase a, effDirTwo δ (l a) (l a') else effDirOne (l a) := by rfl

theorem seEffDir_singleton {A : Type*} [DecidableEq A] (δ : ℝ) (l : A → AgentState m) (a : A) :
    seEffDir {a} δ l a = effDirOne (l a) := by simp [seEffDir_def]

theorem seEffDir_pair_left {A : Type*} [DecidableEq A] (δ : ℝ) (l : A → AgentState m)
    {a₁ a₂ : A} (hne : a₁ ≠ a₂) : seEffDir {a₁, a₂} δ l a₁ = effDirTwo δ (l a₁) (l a₂) := by
  have heq : ({a₁, a₂} : Finset A).erase a₁ = {a₂} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ (h1 h).elim) id, fun h ↦ ⟨h ▸ hne.symm, Or.inr h⟩⟩
  simp [seEffDir_def, heq]

theorem seEffDir_pair_right {A : Type*} [DecidableEq A] (δ : ℝ) (l : A → AgentState m)
    {a₁ a₂ : A} (hne : a₁ ≠ a₂) : seEffDir {a₁, a₂} δ l a₂ = effDirTwo δ (l a₂) (l a₁) := by
  rw [Finset.pair_comm]; exact seEffDir_pair_left δ l hne.symm

end EffDir

section AdaptiveWeights
variable {N : ℕ} {m : Fin N → ℕ} {A : Type*} [Fintype A] [DecidableEq A]
  (G : SEFactorGraph N A) (activeAt : Fin N → Finset A) (δ : ℝ)
  (l : (i : Fin N) → A → AgentState (m i))

/-- Adaptive constraint allocation coefficients:
$w_{a,i}^{\mathrm{SE}} = \|d_{a,i}^{\mathrm{SE}}\|^2 /
\sum_{j \in \mathcal{S}_a^{\mathrm{SE}}} \|d_{a,j}^{\mathrm{SE}}\|^2$. -/
noncomputable def adaptiveSEWeights (a : A) (i : Fin N) : ℝ :=
  ‖seEffDir (activeAt i) δ (l i) a‖ ^ 2 /
    ∑ j ∈ G.incidentAgents a, ‖seEffDir (activeAt j) δ (l j) a‖ ^ 2

theorem adaptiveSEWeights_def (a : A) (i : Fin N) :
    adaptiveSEWeights G activeAt δ l a i = ‖seEffDir (activeAt i) δ (l i) a‖ ^ 2 /
      ∑ j ∈ G.incidentAgents a, ‖seEffDir (activeAt j) δ (l j) a‖ ^ 2 := by rfl

theorem adaptiveSEWeights_nonneg (a : A) (i : Fin N) :
    0 ≤ adaptiveSEWeights G activeAt δ l a i :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem sum_norm_sq_seEffDir_ne_zero_iff (a : A) :
    ∑ j ∈ G.incidentAgents a, ‖seEffDir (activeAt j) δ (l j) a‖ ^ 2 ≠ 0 ↔
      ∃ j ∈ G.incidentAgents a, seEffDir (activeAt j) δ (l j) a ≠ 0 := by
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; push Not; simp

theorem adaptiveSEWeights_sum_eq_one {a : A}
    (hdenom : ∑ j ∈ G.incidentAgents a, ‖seEffDir (activeAt j) δ (l j) a‖ ^ 2 ≠ 0) :
    ∑ i ∈ G.incidentAgents a, adaptiveSEWeights G activeAt δ l a i = 1 := by
  have _hne := G.incidentAgents_nonempty' a
  simp only [adaptiveSEWeights_def]; rw [← Finset.sum_div, div_self hdenom]

end AdaptiveWeights

/-! ## 5. Feasibility and Unique QP Minimization -/

section QPFor
variable {m : ℕ} {A : Type*}

/-- Half-space intersection $\{u_i \in \mathbb{R}^{m_i} : \forall a \in S,\,
\langle \ell_a, u_i \rangle + b_a \le 0\}$. -/
def seQPConstraintSetFor (S : Finset A) (l : A → AgentState m) (b : A → ℝ) : Set (AgentState m) :=
  {u | ∀ a ∈ S, ⟪l a, u⟫_ℝ + b a ≤ 0}

@[simp] theorem mem_seQPConstraintSetFor_iff {S : Finset A} {l : A → AgentState m} {b : A → ℝ}
    {u : AgentState m} : u ∈ seQPConstraintSetFor S l b ↔ ∀ a ∈ S, ⟪l a, u⟫_ℝ + b a ≤ 0 := by rfl

theorem isClosed_seQPConstraintSetFor (S : Finset A) (l : A → AgentState m) (b : A → ℝ) :
    IsClosed (seQPConstraintSetFor S l b) := by
  rw [show seQPConstraintSetFor S l b = ⋂ a ∈ S, {u : AgentState m | ⟪l a, u⟫_ℝ + b a ≤ 0} from
    by ext u; simp]
  exact isClosed_biInter fun a _ ↦
    isClosed_le ((continuous_const.inner continuous_id).add continuous_const) continuous_const

theorem convex_seQPConstraintSetFor (S : Finset A) (l : A → AgentState m) (b : A → ℝ) :
    Convex ℝ (seQPConstraintSetFor S l b) := by
  have heq : seQPConstraintSetFor S l b = ⋂ a ∈ S, {u : AgentState m | ⟪l a, u⟫_ℝ ≤ -b a} := by
    ext u; simp only [mem_seQPConstraintSetFor_iff, mem_iInter, mem_ofPred_eq]
    exact forall₂_congr fun a _ ↦ le_neg_iff_add_nonpos_right.symm
  rw [heq]; refine convex_iInter fun a ↦ convex_iInter fun _ ↦ ?_
  exact convex_halfSpace_le ⟨fun x y ↦ inner_add_right _ _ _,
    fun c x ↦ real_inner_smul_right _ _ _⟩ (-b a)

/-- Explicit feasible witness $u_i = -\sum_{a \in S} \lambda_{a,i} d_{a,i}^{\mathrm{SE}}$ from
`results/prof_coro_SE.tex`. -/
noncomputable def seFeasibleWitness [DecidableEq A] (S : Finset A) (δ : ℝ)
    (l : A → AgentState m) (b : A → ℝ) : AgentState m :=
  - ∑ a ∈ S, (if 0 < b a then b a / ⟪l a, seEffDir S δ l a⟫_ℝ else 0) • seEffDir S δ l a

theorem seFeasibleWitness_def [DecidableEq A] (S : Finset A) (δ : ℝ)
    (l : A → AgentState m) (b : A → ℝ) :
    seFeasibleWitness S δ l b = - ∑ a ∈ S,
      (if 0 < b a then b a / ⟪l a, seEffDir S δ l a⟫_ℝ else 0) • seEffDir S δ l a := by rfl

private lemma inner_seEffDir_self_pos [DecidableEq A] {S : Finset A} (hcard : S.card ≤ 2)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 1) {l : A → AgentState m} {a : A} (ha : a ∈ S)
    (hd : seEffDir S δ l a ≠ 0) : 0 < ⟪l a, seEffDir S δ l a⟫_ℝ := by
  have herase_le : (S.erase a).card ≤ 1 := by have := Finset.card_erase_add_one ha; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp herase_le with h0 | h1
  · have hdir : seEffDir S δ l a = l a := by simp [seEffDir_def, h0]
    rw [hdir, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (hdir ▸ hd))
  · obtain ⟨a', ha'_eq⟩ := Finset.card_eq_one.mp h1
    have hdir : seEffDir S δ l a = effDirTwo δ (l a) (l a') := by simp [seEffDir_def, ha'_eq]
    rw [hdir]; exact inner_effDirTwo_self_pos hδ (hdir ▸ hd)

/-- Core feasibility lemma (`results/prof_coro_SE.tex`): for $|S| \le 2$, `seFeasibleWitness`
lies in `seQPConstraintSetFor S l b` when $d_{a,i}^{\mathrm{SE}} \ne 0$ for $b_a > 0$. -/
theorem seFeasibleWitness_mem_seQPConstraintSetFor [DecidableEq A] {S : Finset A}
    (hcard : S.card ≤ 2) {δ : ℝ} (hδ : δ ∈ Ioo 0 1) {l : A → AgentState m} {b : A → ℝ}
    (hd : ∀ a ∈ S, 0 < b a → seEffDir S δ l a ≠ 0) :
    seFeasibleWitness S δ l b ∈ seQPConstraintSetFor S l b := by
  rw [mem_seQPConstraintSetFor_iff]; intro a ha
  let lam : A → ℝ := fun x ↦ if 0 < b x then b x / ⟪l x, seEffDir S δ l x⟫_ℝ else 0
  have hlam_nn : ∀ x ∈ S, 0 ≤ lam x := fun x hx ↦ by
    dsimp [lam]; split_ifs with hbx
    · exact div_nonneg hbx.le (inner_seEffDir_self_pos hcard hδ hx (hd x hx hbx)).le
    · exact le_rfl
  have hsum_inner : ⟪l a, seFeasibleWitness S δ l b⟫_ℝ = - (lam a * ⟪l a, seEffDir S δ l a⟫_ℝ +
      ∑ x ∈ S.erase a, lam x * ⟪l a, seEffDir S δ l x⟫_ℝ) := by
    rw [seFeasibleWitness_def, inner_neg_right, inner_sum]; simp only [real_inner_smul_right]
    congr 1; exact (Finset.add_sum_erase S (fun x ↦ lam x * ⟪l a, seEffDir S δ l x⟫_ℝ) ha).symm
  have hself_le : - (lam a * ⟪l a, seEffDir S δ l a⟫_ℝ) + b a ≤ 0 := by
    dsimp [lam]; split_ifs with hba
    · rw [div_mul_cancel₀ _ (inner_seEffDir_self_pos hcard hδ ha (hd a ha hba)).ne']; linarith
    · push Not at hba; linarith
  have hother_nn : 0 ≤ ∑ x ∈ S.erase a, lam x * ⟪l a, seEffDir S δ l x⟫_ℝ := by
    have herase_le : (S.erase a).card ≤ 1 := by have := Finset.card_erase_add_one ha; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp herase_le with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    · obtain ⟨a', ha'_eq⟩ := Finset.card_eq_one.mp h1
      have ha'_in : a' ∈ S.erase a := ha'_eq ▸ Finset.mem_singleton_self a'
      have hS_eq : S = {a, a'} := by rw [← Finset.insert_erase ha, ha'_eq]
      have hdir : seEffDir S δ l a' = effDirTwo δ (l a') (l a) :=
        hS_eq ▸ seEffDir_pair_right δ l (Finset.mem_erase.mp ha'_in).1.symm
      rw [ha'_eq, Finset.sum_singleton, hdir]
      exact mul_nonneg (hlam_nn a' (Finset.mem_erase.mp ha'_in).2)
        (inner_effDirTwo_cross_nonneg hδ.1 (l a') (l a))
  linarith

/-- Unique positive-definite quadratic minimization on `seQPConstraintSetFor S l b` when
$|S| \le 2$. -/
theorem existsUnique_quadObj_minimizer_of_card_le_two [DecidableEq A] {S : Finset A}
    (hcard : S.card ≤ 2) {δ : ℝ} (hδ : δ ∈ Ioo 0 1) {l : A → AgentState m} {b : A → ℝ}
    (hd : ∀ a ∈ S, 0 < b a → seEffDir S δ l a ≠ 0)
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) :
    ∃! uStar : AgentState m, uStar ∈ seQPConstraintSetFor S l b ∧
      ∀ u ∈ seQPConstraintSetFor S l b, quadObj H uStar ≤ quadObj H u :=
  existsUnique_quadObj_minimizer hH (isClosed_seQPConstraintSetFor S l b)
    (convex_seQPConstraintSetFor S l b)
    ⟨seFeasibleWitness S δ l b, seFeasibleWitness_mem_seQPConstraintSetFor hcard hδ hd⟩

end QPFor

section QPGraph
variable {N d : ℕ} {m : Fin N → ℕ} {C A : Type*} [Fintype A] [DecidableEq A]

section QPSetDefs
variable (G : SEFactorGraph N A)
  (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
  (fθ : Fin N → ℝ → JointState N d → C → AgentState d)
  (q : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ)
  (ζ : A → Fin N → ℝ → JointState N d → C → ℝ) (χ : C) (τ : ℝ) (z : JointState N d) (i : Fin N)

/-- Feasible set of the local SE quadratic program at agent $i$ over
all incident factors $\mathcal{A}_i^{\mathrm{SE}}$. -/
def seQPConstraintSet : Set (AgentState (m i)) :=
  {u | ∀ a : A, ∀ ha : i ∈ G.incidentAgents a,
    ⟪seEll G g q χ a ⟨i, ha⟩ τ z, u⟫_ℝ + seB G fθ q ζ χ a ⟨i, ha⟩ τ z ≤ 0}

@[simp] theorem mem_seQPConstraintSet_iff {u : AgentState (m i)} :
    u ∈ seQPConstraintSet G g fθ q ζ χ τ z i ↔ ∀ a : A, ∀ ha : i ∈ G.incidentAgents a,
      ⟪seEll G g q χ a ⟨i, ha⟩ τ z, u⟫_ℝ + seB G fθ q ζ χ a ⟨i, ha⟩ τ z ≤ 0 := by rfl

/-- Incident gradient family $\ell_{a,i}^{\mathrm{SE}}$ indexed by `(i : Fin N) (a : A)`. -/
noncomputable def seIncidentEll (a : A) : AgentState (m i) :=
  if ha : i ∈ G.incidentAgents a then seEll G g q χ a ⟨i, ha⟩ τ z else 0

theorem seIncidentEll_def (a : A) : seIncidentEll G g q χ τ z i a =
    if ha : i ∈ G.incidentAgents a then seEll G g q χ a ⟨i, ha⟩ τ z else 0 := by rfl

/-- Incident offset family $b_{a,i}^{\mathrm{SE}}$ indexed by `(i : Fin N) (a : A)`. -/
noncomputable def seIncidentB (a : A) : ℝ :=
  if ha : i ∈ G.incidentAgents a then seB G fθ q ζ χ a ⟨i, ha⟩ τ z else 0

theorem seIncidentB_def (a : A) : seIncidentB G fθ q ζ χ τ z i a =
    if ha : i ∈ G.incidentAgents a then seB G fθ q ζ χ a ⟨i, ha⟩ τ z else 0 := by rfl

theorem seQPConstraintSet_eq_for_incidentFactors :
    seQPConstraintSet G g fθ q ζ χ τ z i = seQPConstraintSetFor (G.incidentFactors i)
      (seIncidentEll G g q χ τ z i) (seIncidentB G fθ q ζ χ τ z i) := by
  ext u
  simp only [mem_seQPConstraintSet_iff, mem_seQPConstraintSetFor_iff, G.mem_incidentFactors_iff]
  exact ⟨fun h a ha ↦ by simpa [seIncidentEll_def, seIncidentB_def, ha] using h a ha,
    fun h a ha ↦ by simpa [seIncidentEll_def, seIncidentB_def, ha] using h a ha⟩

theorem isClosed_seQPConstraintSet : IsClosed (seQPConstraintSet G g fθ q ζ χ τ z i) := by
  rw [seQPConstraintSet_eq_for_incidentFactors]; exact isClosed_seQPConstraintSetFor _ _ _

theorem convex_seQPConstraintSet : Convex ℝ (seQPConstraintSet G g fθ q ζ χ τ z i) := by
  rw [seQPConstraintSet_eq_for_incidentFactors]; exact convex_seQPConstraintSetFor _ _ _

end QPSetDefs

/-- Adaptive allocation family $\zeta_{a,i}^{\mathrm{SE}}$ using `adaptiveSEWeights` for an
active factor map `activeAt`. -/
noncomputable def seAdaptiveZeta (G : SEFactorGraph N A)
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (q : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ)
    (β α : A → ℝ → ℝ) (activeAt : Fin N → Finset A) (δ : ℝ) (χ : C) :
    A → Fin N → ℝ → JointState N d → C → ℝ :=
  seFactorZetaTime G q β α fun a' t' y' ↦
    adaptiveSEWeights G activeAt δ (seIncidentEll G g q χ t' y') a'

@[simp] theorem seAdaptiveZeta_apply (G : SEFactorGraph N A)
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (q : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ)
    (β α : A → ℝ → ℝ) (activeAt : Fin N → Finset A) (δ : ℝ) (χ : C) :
    seAdaptiveZeta G g q β α activeAt δ χ = seFactorZetaTime G q β α fun a' t' y' ↦
      adaptiveSEWeights G activeAt δ (seIncidentEll G g q χ t' y') a' := by rfl

section AdaptiveTheorems
variable {G : SEFactorGraph N A} {Z : Set (AgentState d)}
  {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
  {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
  {q : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ}
  {β α : A → ℝ → ℝ} {χ : C} {δ : ℝ}

/-- Pointwise adaptive SE guidance for an active subset
`activeAt i ⊆ G.incidentFactors i` of cardinality at most 2. -/
theorem adaptive_se_guidance_active_pointwise (hZ : IsOpen Z) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hq : ∀ a : A, ContDiffOn ℝ 1 (fun p : ℝ × SubState (G.incidentAgents a) d ↦ q a p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain (G.incidentAgents a) Z))
    (hβ : ∀ a : A, ContDiffOn ℝ 1 (β a) (Icc 0 1))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {z : JointState N d} (hz : z ∈ jointDomain N Z)
    (activeAt : Fin N → Finset A) {i : Fin N} (hcard : (activeAt i).card ≤ 2)
    (hdenom : ∀ a ∈ activeAt i, ∑ j ∈ G.incidentAgents a,
      ‖seEffDir (activeAt j) δ (seIncidentEll G g q χ τ z j) a‖ ^ 2 ≠ 0)
    (hd : ∀ a ∈ activeAt i,
      0 < seIncidentB G fθ q (seAdaptiveZeta G g q β α activeAt δ χ) χ τ z i a →
      seEffDir (activeAt i) δ (seIncidentEll G g q χ τ z i) a ≠ 0)
    {H : Matrix (Fin (m i)) (Fin (m i)) ℝ} (hH : H.PosDef) :
    let wAlloc := adaptiveSEWeights G activeAt δ (seIncidentEll G g q χ τ z)
    let ζ := seAdaptiveZeta G g q β α activeAt δ χ
    let K := seQPConstraintSetFor (activeAt i) (seIncidentEll G g q χ τ z i)
      (seIncidentB G fθ q ζ χ τ z i)
    (∀ a ∈ activeAt i, (∀ j ∈ G.incidentAgents a, 0 ≤ wAlloc a j) ∧
      ∑ j ∈ G.incidentAgents a, wAlloc a j = 1 ∧
      SatisfiesSEAllocation G (seFactorV G q β) α ζ χ a τ z) ∧
    (∃! uStar : AgentState (m i), uStar ∈ K ∧ ∀ u ∈ K, quadObj H uStar ≤ quadObj H u) ∧
    (∀ u ∈ K, ∀ a ∈ activeAt i, ∀ ha : i ∈ G.incidentAgents a,
      SatisfiesSELocal G fθ g (seFactorV G q β) ζ χ a ⟨i, ha⟩ τ z u) := by
  dsimp only; let lVec := seIncidentEll G g q χ τ z
  refine ⟨fun a ha ↦ ?_, existsUnique_quadObj_minimizer_of_card_le_two hcard hδ hd hH, ?_⟩
  · have hw_sum := adaptiveSEWeights_sum_eq_one G activeAt δ lVec (hdenom a ha)
    exact ⟨fun j _ ↦ adaptiveSEWeights_nonneg G activeAt δ lVec a j, hw_sum,
      satisfiesSEAllocation_seBarrierTime (hq a) (hβ a) hτ hz hw_sum⟩
  · intro u hu a ha_act ha_inc
    have hmem := (mem_seQPConstraintSetFor_iff.mp hu) a ha_act
    rw [seIncidentEll_def, seIncidentB_def, dite_eq_left ha_inc, dite_eq_left ha_inc] at hmem
    rw [satisfiesSELocal_iff_inner_seEll_add_seB hZ (hq a) hτ hz]; exact hmem

/-- **Pointwise adaptive SE guidance**:
under `(G.incidentFactors i).card ≤ 2`, nonzero weight denominators, and $d_{a,i}^{\mathrm{SE}}
\ne 0$ when $b_{a,i}^{\mathrm{SE}} > 0$, adaptive weights satisfy `SatisfiesSEAllocation`,
`\eqref{eqn:SE_local_QP}` admits a unique minimizer for $H_i \succ 0$, and every feasible $u$
satisfies `\eqref{eqn:SE_local}`. -/
theorem adaptive_se_guidance_pointwise (hZ : IsOpen Z) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hq : ∀ a : A, ContDiffOn ℝ 1 (fun p : ℝ × SubState (G.incidentAgents a) d ↦ q a p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain (G.incidentAgents a) Z))
    (hβ : ∀ a : A, ContDiffOn ℝ 1 (β a) (Icc 0 1))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {z : JointState N d} (hz : z ∈ jointDomain N Z)
    {i : Fin N} (hcard : (G.incidentFactors i).card ≤ 2)
    (hdenom : ∀ a ∈ G.incidentFactors i, ∑ j ∈ G.incidentAgents a,
      ‖seEffDir (G.incidentFactors j) δ (seIncidentEll G g q χ τ z j) a‖ ^ 2 ≠ 0)
    (hd : ∀ a ∈ G.incidentFactors i,
      0 < seIncidentB G fθ q (seAdaptiveZeta G g q β α G.incidentFactors δ χ) χ τ z i a →
      seEffDir (G.incidentFactors i) δ (seIncidentEll G g q χ τ z i) a ≠ 0)
    {H : Matrix (Fin (m i)) (Fin (m i)) ℝ} (hH : H.PosDef) :
    let wAlloc := adaptiveSEWeights G G.incidentFactors δ (seIncidentEll G g q χ τ z)
    let ζ := seAdaptiveZeta G g q β α G.incidentFactors δ χ
    let K := seQPConstraintSet G g fθ q ζ χ τ z i
    (∀ a ∈ G.incidentFactors i, (∀ j ∈ G.incidentAgents a, 0 ≤ wAlloc a j) ∧
      ∑ j ∈ G.incidentAgents a, wAlloc a j = 1 ∧
      SatisfiesSEAllocation G (seFactorV G q β) α ζ χ a τ z) ∧
    (∃! uStar : AgentState (m i), uStar ∈ K ∧ ∀ u ∈ K, quadObj H uStar ≤ quadObj H u) ∧
    (∀ u ∈ K, ∀ a : A, ∀ ha : i ∈ G.incidentAgents a,
      SatisfiesSELocal G fθ g (seFactorV G q β) ζ χ a ⟨i, ha⟩ τ z u) := by
  have hact := adaptive_se_guidance_active_pointwise hZ hδ hq hβ hτ hz G.incidentFactors
    hcard hdenom hd hH
  dsimp only at hact ⊢
  refine ⟨hact.1, ?_, ?_⟩
  · rw [seQPConstraintSet_eq_for_incidentFactors]; exact hact.2.1
  · intro u hu a ha; rw [seQPConstraintSet_eq_for_incidentFactors] at hu
    exact hact.2.2 u hu a (G.mem_incidentFactors_iff.mpr ha) ha

/-- **Full-horizon adaptive SE guidance**: along $\mathbf{z} : [0, 1] \to \mathcal{Z}^N$,
adaptive weights satisfy
`SatisfiesSEAllocation` and there exists $u_i(\tau)$ uniquely minimizing `\eqref{eqn:SE_local_QP}`
and satisfying `\eqref{eqn:SE_local}` for all $\tau \in [0, 1]$, agent $i$, and factor $a$. -/
theorem adaptive_se_guidance (hZ : IsOpen Z) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hq : ∀ a : A, ContDiffOn ℝ 1 (fun p : ℝ × SubState (G.incidentAgents a) d ↦ q a p.1 p.2 χ)
      (Icc 0 1 ×ˢ subDomain (G.incidentAgents a) Z))
    (hβ : ∀ a : A, ContDiffOn ℝ 1 (β a) (Icc 0 1))
    {z : ℝ → JointState N d} (hz : ∀ τ ∈ Icc (0 : ℝ) 1, z τ ∈ jointDomain N Z)
    (hcard : ∀ i : Fin N, (G.incidentFactors i).card ≤ 2)
    (hdenom : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a : A, ∑ j ∈ G.incidentAgents a,
      ‖seEffDir (G.incidentFactors j) δ (seIncidentEll G g q χ τ (z τ) j) a‖ ^ 2 ≠ 0)
    (hd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : Fin N, ∀ a ∈ G.incidentFactors i,
      0 < seIncidentB G fθ q (seAdaptiveZeta G g q β α G.incidentFactors δ χ) χ τ (z τ) i a →
      seEffDir (G.incidentFactors i) δ (seIncidentEll G g q χ τ (z τ) i) a ≠ 0)
    {H : (i : Fin N) → Matrix (Fin (m i)) (Fin (m i)) ℝ} (hH : ∀ i : Fin N, (H i).PosDef) :
    let wFull := fun a' t' y' ↦
      adaptiveSEWeights G G.incidentFactors δ (seIncidentEll G g q χ t' y') a'
    let ζ := seAdaptiveZeta G g q β α G.incidentFactors δ χ
    (∀ τ ∈ Icc (0 : ℝ) 1, ∀ a : A, (∀ j ∈ G.incidentAgents a, 0 ≤ wFull a τ (z τ) j) ∧
      ∑ j ∈ G.incidentAgents a, wFull a τ (z τ) j = 1 ∧
      SatisfiesSEAllocation G (seFactorV G q β) α ζ χ a τ (z τ)) ∧
    ∃ u : (i : Fin N) → ℝ → AgentState (m i), ∀ i : Fin N, ∀ τ ∈ Icc (0 : ℝ) 1,
      let K := seQPConstraintSet G g fθ q ζ χ τ (z τ) i
      (u i τ ∈ K ∧ ∀ v ∈ K, quadObj (H i) (u i τ) ≤ quadObj (H i) v) ∧
      (∀ v ∈ K, (∀ w ∈ K, quadObj (H i) v ≤ quadObj (H i) w) → v = u i τ) ∧
      (∀ a : A, ∀ ha : i ∈ G.incidentAgents a,
        SatisfiesSELocal G fθ g (seFactorV G q β) ζ χ a ⟨i, ha⟩ τ (z τ) (u i τ)) := by
  classical
  dsimp only
  let ζ := seAdaptiveZeta G g q β α G.incidentFactors δ χ
  have hex : ∀ (i : Fin N) (τ : ℝ), ∃ u_i : AgentState (m i), τ ∈ Icc (0 : ℝ) 1 →
      (u_i ∈ seQPConstraintSet G g fθ q ζ χ τ (z τ) i ∧
        ∀ v ∈ seQPConstraintSet G g fθ q ζ χ τ (z τ) i, quadObj (H i) u_i ≤ quadObj (H i) v) ∧
      (∀ v ∈ seQPConstraintSet G g fθ q ζ χ τ (z τ) i,
        (∀ w ∈ seQPConstraintSet G g fθ q ζ χ τ (z τ) i,
          quadObj (H i) v ≤ quadObj (H i) w) → v = u_i) ∧
      (∀ a : A, ∀ ha : i ∈ G.incidentAgents a,
        SatisfiesSELocal G fθ g (seFactorV G q β) ζ χ a ⟨i, ha⟩ τ (z τ) u_i) := by
    intro i τ
    by_cases hτ : τ ∈ Icc (0 : ℝ) 1
    · have hpt := adaptive_se_guidance_pointwise hZ hδ hq hβ hτ (hz τ hτ) (hcard i)
        (fun a _ ↦ hdenom τ hτ a) (hd τ hτ i) (hH i)
      obtain ⟨uStar, ⟨hu_mem, hu_min⟩, hu_uniq⟩ := hpt.2.1
      exact ⟨uStar, fun _ ↦ ⟨⟨hu_mem, hu_min⟩, fun v hv hm ↦ hu_uniq v ⟨hv, hm⟩,
        hpt.2.2 uStar hu_mem⟩⟩
    · exact ⟨0, fun h ↦ (hτ h).elim⟩
  refine ⟨fun τ hτ a ↦ ?_, ⟨fun i τ ↦ (hex i τ).choose, fun i τ hτ ↦ (hex i τ).choose_spec hτ⟩⟩
  have hw_s := adaptiveSEWeights_sum_eq_one G G.incidentFactors δ
    (seIncidentEll G g q χ τ (z τ)) (hdenom τ hτ a)
  exact ⟨fun j _ ↦ adaptiveSEWeights_nonneg G G.incidentFactors δ
      (seIncidentEll G g q χ τ (z τ)) a j, hw_s,
    satisfiesSEAllocation_seBarrierTime (hq a) (hβ a) hτ (hz τ hτ) hw_s⟩

end AdaptiveTheorems
end QPGraph

/-! ## 6. Concrete Non-Degenerate Two-Agent Competing-Factor Witness -/

/-- Complete two-agent, two-factor SE graph: $\mathcal{N} = \mathrm{Fin}\,2$,
$\mathcal{A}^{\mathrm{SE}} = \mathrm{Fin}\,2$, all pairs incident. -/
def twoAgentTwoFactorGraph : SEFactorGraph 2 (Fin 2) where
  incidence := Finset.univ
  incidentAgents_nonempty a := ⟨0, by simp⟩

/-- Two-dimensional Euclidean state helper for the concrete witness. -/
def vecTwo (x y : ℝ) : AgentState 2 := WithLp.toLp 2 ![x, y]

/-- Shared requirement functions for the concrete two-agent, two-factor witness. -/
noncomputable def twoAgentWitnessQ (a : Fin 2) (_τ : ℝ)
    (w : SubState (twoAgentTwoFactorGraph.incidentAgents a) 2) (_χ : Unit) : ℝ :=
  1 + ⟪if a = 0 then vecTwo 1 0 else vecTwo (-3 / 5) (4 / 5),
      w ⟨0, by simp [twoAgentTwoFactorGraph]⟩⟫_ℝ +
    ⟪vecTwo 1 0, w ⟨1, by simp [twoAgentTwoFactorGraph]⟩⟫_ℝ

private lemma vecTwo_norm_sq (x y : ℝ) : ‖vecTwo x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [vecTwo, Fin.sum_univ_two]

private lemma vecTwo_inner (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vecTwo x₁ y₁, vecTwo x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply]; simp [vecTwo, Fin.sum_univ_two, mul_comm]

private lemma twoAgentWitnessQ_contDiffOn (a : Fin 2) :
    ContDiffOn ℝ 1 (fun p : ℝ × SubState (twoAgentTwoFactorGraph.incidentAgents a) 2 ↦
      twoAgentWitnessQ a p.1 p.2 ())
      (Icc 0 1 ×ˢ subDomain (twoAgentTwoFactorGraph.incidentAgents a) univ) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : twoAgentTwoFactorGraph.incidentAgents a ↦ AgentState 2)).toContinuousLinearMap
  have hpi (k : twoAgentTwoFactorGraph.incidentAgents a) :
      ContDiff ℝ 1 (fun p : ℝ × SubState (twoAgentTwoFactorGraph.incidentAgents a) 2 ↦ p.2 k) :=
    (((ContinuousLinearMap.proj (R := ℝ) k).comp e).contDiff).comp contDiff_snd
  exact (((contDiff_const (c := (1 : ℝ))).add ((contDiff_const).inner ℝ (hpi _))).add
    ((contDiff_const).inner ℝ (hpi _))).contDiffOn

private lemma witness_subAgentGrad_eq (a : Fin 2) (τ : ℝ)
    (w : SubState (twoAgentTwoFactorGraph.incidentAgents a) 2) (i : Fin 2) :
    subAgentGrad (fun u ↦ twoAgentWitnessQ a τ u ()) ⟨i, by simp [twoAgentTwoFactorGraph]⟩ w =
      if i = 0 then (if a = 0 then vecTwo 1 0 else vecTwo (-3 / 5) (4 / 5))
      else vecTwo 1 0 := by
  let i0 : twoAgentTwoFactorGraph.incidentAgents a := ⟨0, by simp [twoAgentTwoFactorGraph]⟩
  let i1 : twoAgentTwoFactorGraph.incidentAgents a := ⟨1, by simp [twoAgentTwoFactorGraph]⟩
  have hne : i1 ≠ i0 := fun h ↦ absurd (congrArg Subtype.val h) (by simp [i0, i1])
  have grad_inner (v : AgentState 2) (c : ℝ) (x₀ : AgentState 2) :
      gradient (fun x : AgentState 2 ↦ ⟪v, x⟫_ℝ + c) x₀ = v := by
    let L := InnerProductSpace.toDual ℝ (AgentState 2) v
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      simpa [L] using L.hasFDerivAt.add_const c)).gradient
  rcases eq_or_ne i 0 with rfl | hi
  · have hfun : (fun x ↦ twoAgentWitnessQ a τ (subUpdate w i0 x) ()) =
        fun x ↦ ⟪if a = 0 then vecTwo 1 0 else vecTwo (-3 / 5) (4 / 5), x⟫_ℝ +
          (1 + ⟪vecTwo 1 0, w i1⟫_ℝ) := funext fun x ↦ by
      simp only [twoAgentWitnessQ, i0, i1, subUpdate_apply_same, subUpdate_apply_ne w x hne]; ring
    rw [subAgentGrad_def, hfun, grad_inner]; rfl
  · have hi1 : i = 1 := Fin.ext (by omega); subst hi1
    have hfun : (fun x ↦ twoAgentWitnessQ a τ (subUpdate w i1 x) ()) =
        fun x ↦ ⟪vecTwo 1 0, x⟫_ℝ +
          (1 + ⟪if a = 0 then vecTwo 1 0 else vecTwo (-3 / 5) (4 / 5), w i0⟫_ℝ) :=
      funext fun x ↦ by
        simp only [twoAgentWitnessQ, i0, i1, subUpdate_apply_same,
          subUpdate_apply_ne w x hne.symm]; ring
    rw [subAgentGrad_def, hfun, grad_inner]; rfl

private lemma posDef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * xj) = x 0 ^ 2 + x 1 ^ 2 := by
    simp_rw [Matrix.one_apply, star_trivial, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_two]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero]; ring
  rw [hsum]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> simp [h0, h1])
    nlinarith [sq_pos_of_ne_zero h1]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]

/-- **Concrete non-degenerate two-agent, two-factor witness**: for $N = 2$, $d = 2$, competing
alignment $\eta_0^{\mathrm{SE}} = -3/5$ at agent $0$, $\eta_1^{\mathrm{SE}} = 1$ at agent $1$,
$\delta = 1/2$, and $\beta_a(\tau) = 1 - \tau$:
1. naive $u_0 = 0$ fails the SE local constraint at $\tau = 0, \mathbf{z} = 0$;
2. adaptive weights are $(16/41, 25/41)$ summing to $1$;
3. `\label{prop:c2_feasibility}` yields a unique positive-definite QP minimizer;
4. `\label{thm:SE_finite_horizon}` establishes
   $q_a^{\mathrm{SE}}(1, \mathbf{z}_{\mathcal{S}_a}(1) \mid ()) \le 0$. -/
theorem seTwoAgentWitness_thm :
    let G := twoAgentTwoFactorGraph
    let fθ : Fin 2 → ℝ → JointState 2 2 → Unit → AgentState 2 := fun _ _ _ _ ↦ 0
    let g : (i : Fin 2) → ℝ → JointState 2 2 → Unit → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ _ _ _ ↦ 1
    let β : Fin 2 → ℝ → ℝ := fun _ τ ↦ 1 - τ
    let α : Fin 2 → ℝ → ℝ := fun _ r ↦ r
    let δ : ℝ := 1 / 2
    let lVec0 := seIncidentEll G g twoAgentWitnessQ () 0 0
    let w0 := adaptiveSEWeights G G.incidentFactors δ lVec0
    let ζ0 := seAdaptiveZeta G g twoAgentWitnessQ β α G.incidentFactors δ ()
    let K0 := seQPConstraintSet G g fθ twoAgentWitnessQ ζ0 () 0 0 0
    etaAlign (lVec0 0 0) (lVec0 0 1) = -3 / 5 ∧ etaAlign (lVec0 1 0) (lVec0 1 1) = 1 ∧
    (0 : AgentState 2) ∉ K0 ∧
    (w0 0 0 = 16 / 41 ∧ w0 0 1 = 25 / 41 ∧ w0 0 0 + w0 0 1 = 1) ∧
    (∃! uStar : AgentState 2, uStar ∈ K0 ∧
      ∀ u ∈ K0, quadObj (1 : Matrix (Fin 2) (Fin 2) ℝ) uStar ≤ quadObj 1 u) ∧
    (∀ a : Fin 2, twoAgentWitnessQ a 1 (subStateRestrict (G.incidentAgents a)
      ((fun τ : ℝ ↦ (WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then τ • vecTwo (-1) (-2) else τ • vecTwo (-1) 0 : JointState 2 2)) 1))
      () ≤ 0) := by
  dsimp only
  let G := twoAgentTwoFactorGraph
  let fθ : Fin 2 → ℝ → JointState 2 2 → Unit → AgentState 2 := fun _ _ _ _ ↦ 0
  let g : (i : Fin 2) → ℝ → JointState 2 2 → Unit → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ _ _ ↦ 1
  let β : Fin 2 → ℝ → ℝ := fun _ τ ↦ 1 - τ
  let α : Fin 2 → ℝ → ℝ := fun _ r ↦ r
  let δ : ℝ := 1 / 2
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hβ_cd : ∀ a : Fin 2, ContDiffOn ℝ 1 (β a) (Icc 0 1) := fun _ ↦
    (contDiff_const.sub contDiff_id).contDiffOn
  have hβ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, derivWithin (fun t : ℝ ↦ 1 - t) (Icc 0 1) τ = -1 := by
    intro τ hτ
    have hd : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Icc 0 1) τ := by
      simpa using (hasDerivWithinAt_id τ (Icc 0 1)).const_sub (1 : ℝ)
    exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
  have hctlT : ∀ v : AgentState 2, controlTransposeAct (1 : Matrix (Fin 2) (Fin 2) ℝ) v = v :=
    fun v ↦ by rw [controlTransposeAct_def, Matrix.transpose_one]; ext i; simp
  have hinc_mem : ∀ (i a : Fin 2), i ∈ G.incidentAgents a := fun _ _ ↦ by
    simp [G, twoAgentTwoFactorGraph]
  have hell_val : ∀ (a : Fin 2) (i : G.incidentAgents a) (t : ℝ) (y : JointState 2 2),
      seEll G g twoAgentWitnessQ () a i t y =
        if i.1 = 0 then (if a = 0 then vecTwo 1 0 else vecTwo (-3 / 5) (4 / 5))
        else vecTwo 1 0 := fun a ⟨_, _⟩ t y ↦ by
    rw [seEll_apply]; dsimp only [g]; rw [hctlT, witness_subAgentGrad_eq]
  have hl_eval : ∀ (t : ℝ) (y : JointState 2 2),
      seIncidentEll G g twoAgentWitnessQ () t y 0 0 = vecTwo 1 0 ∧
      seIncidentEll G g twoAgentWitnessQ () t y 0 1 = vecTwo (-3 / 5) (4 / 5) ∧
      seIncidentEll G g twoAgentWitnessQ () t y 1 0 = vecTwo 1 0 ∧
      seIncidentEll G g twoAgentWitnessQ () t y 1 1 = vecTwo 1 0 := fun t y ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [seIncidentEll_def, dite_eq_left (hinc_mem _ _), hell_val]; simp
  have hn10 : ‖vecTwo 1 0‖ = 1 := by
    have h := vecTwo_norm_sq 1 0; nlinarith [norm_nonneg (vecTwo 1 0)]
  have hn345 : ‖vecTwo (-3 / 5) (4 / 5)‖ = 1 := by
    have h := vecTwo_norm_sq (-3 / 5) (4 / 5); nlinarith [norm_nonneg (vecTwo (-3 / 5) (4 / 5))]
  have hne10 : vecTwo 1 0 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn10; norm_num at hn10
  have hne345 : vecTwo (-3 / 5) (4 / 5) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hn345; norm_num at hn345
  have hη0_val : etaAlign (vecTwo 1 0) (vecTwo (-3 / 5) (4 / 5)) = -3 / 5 := by
    rw [etaAlign_def, unitVecOrZero_of_ne_zero hne10, unitVecOrZero_of_ne_zero hne345,
      hn10, hn345]; simp only [inv_one, one_smul, vecTwo_inner]; norm_num
  have hη1_val : etaAlign (vecTwo 1 0) (vecTwo 1 0) = 1 := by
    rw [etaAlign_def, unitVecOrZero_of_ne_zero hne10, hn10]
    simp only [inv_one, one_smul, vecTwo_inner]; norm_num
  have hfac_univ : ∀ i : Fin 2, G.incidentFactors i = {0, 1} := fun _ ↦ by
    ext a; fin_cases a <;> simp [G, twoAgentTwoFactorGraph]
  have hag_univ : ∀ a : Fin 2, G.incidentAgents a = {0, 1} := fun _ ↦ by
    ext i; fin_cases i <;> simp [G, twoAgentTwoFactorGraph]
  have hd_norms : ∀ t y,
      ‖seEffDir (G.incidentFactors 0) δ (seIncidentEll G g twoAgentWitnessQ () t y 0) 0‖ ^ 2 =
        16 / 25 ∧
      ‖seEffDir (G.incidentFactors 0) δ (seIncidentEll G g twoAgentWitnessQ () t y 0) 1‖ ^ 2 =
        16 / 25 ∧
      ‖seEffDir (G.incidentFactors 1) δ (seIncidentEll G g twoAgentWitnessQ () t y 1) 0‖ ^ 2 = 1 ∧
      ‖seEffDir (G.incidentFactors 1) δ (seIncidentEll G g twoAgentWitnessQ () t y 1) 1‖ ^ 2 =
        1 := fun t y ↦ by
    obtain ⟨hl00, hl01, hl10, hl11⟩ := hl_eval t y
    rw [hfac_univ 0, hfac_univ 1, seEffDir_pair_left _ _ (by decide),
      seEffDir_pair_right _ _ (by decide), seEffDir_pair_left _ _ (by decide),
      seEffDir_pair_right _ _ (by decide), hl00, hl01, hl10, hl11]
    have hphi0 : phiDelta δ (-3 / 5) = -3 / 5 := phiDelta_of_le_neg (by dsimp [δ]; norm_num)
    have hphi1 : phiDelta δ 1 = 0 := phiDelta_of_ge hδ.1 (by dsimp [δ]; norm_num)
    have hd00 : effDirTwo δ (vecTwo 1 0) (vecTwo (-3 / 5) (4 / 5)) =
        vecTwo (16 / 25) (12 / 25) := by
      rw [effDirTwo_apply, hn10, hη0_val, hphi0, unitVecOrZero_of_ne_zero hne345, hn345]
      ext k; fin_cases k <;> simp [vecTwo] <;> norm_num
    have hd01 : effDirTwo δ (vecTwo (-3 / 5) (4 / 5)) (vecTwo 1 0) = vecTwo 0 (4 / 5) := by
      rw [effDirTwo_apply, hn345, etaAlign_comm, hη0_val, hphi0,
        unitVecOrZero_of_ne_zero hne10, hn10]
      ext k; fin_cases k <;> simp [vecTwo]
    have hd10 : effDirTwo δ (vecTwo 1 0) (vecTwo 1 0) = vecTwo 1 0 := by
      rw [effDirTwo_apply, hn10, hη1_val, hphi1]; simp
    exact ⟨by rw [hd00, vecTwo_norm_sq]; norm_num, by rw [hd01, vecTwo_norm_sq]; norm_num,
      by rw [hd10, vecTwo_norm_sq]; norm_num, by rw [hd10, vecTwo_norm_sq]; norm_num⟩
  have hw0_vals :
      adaptiveSEWeights G G.incidentFactors δ (seIncidentEll G g twoAgentWitnessQ () 0 0) 0 0 =
        16 / 41 ∧
      adaptiveSEWeights G G.incidentFactors δ (seIncidentEll G g twoAgentWitnessQ () 0 0) 0 1 =
        25 / 41 := by
    obtain ⟨hn00, _, hn10, _⟩ := hd_norms 0 0
    have hsum : ∑ j ∈ G.incidentAgents 0, ‖seEffDir (G.incidentFactors j) δ
        (seIncidentEll G g twoAgentWitnessQ () 0 0 j) 0‖ ^ 2 = 41 / 25 := by
      rw [hag_univ 0, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hn00, hn10]; norm_num
    simp only [adaptiveSEWeights_def, hsum, hn00, hn10]; constructor <;> norm_num
  obtain ⟨hl00, hl01, hl10, hl11⟩ := hl_eval 0 0
  let ζ0 := seAdaptiveZeta G g twoAgentWitnessQ β α G.incidentFactors δ ()
  have hnot_mem : (0 : AgentState 2) ∉ seQPConstraintSet G g fθ twoAgentWitnessQ ζ0 () 0 0 0 := by
    intro hmem; rw [mem_seQPConstraintSet_iff] at hmem
    have h0 := hmem 0 (hinc_mem 0 0)
    simp only [inner_zero_right, zero_add, seB_apply, fθ] at h0
    have htp : timePartial (fun s u ↦ twoAgentWitnessQ 0 s u ()) 0
        (subStateRestrict (G.incidentAgents 0) 0) = 0 := by simp [twoAgentWitnessQ]
    have hQ0 : twoAgentWitnessQ 0 0 (subStateRestrict (G.incidentAgents 0) 0) () = 1 := by
      simp [twoAgentWitnessQ]
    have hζ00 : ζ0 0 0 0 0 () = 16 / 41 := by
      dsimp only [ζ0]; rw [seAdaptiveZeta_apply, seFactorZetaTime_apply, seZetaAlloc_apply,
        hw0_vals.1, htp, hβ_deriv 0 ⟨le_rfl, zero_le_one⟩, seBarrierVal_apply, hQ0]
      dsimp [β, α]; norm_num
    linarith [h0, hζ00]
  have hqp : ∃! uStar : AgentState 2,
      uStar ∈ seQPConstraintSet G g fθ twoAgentWitnessQ ζ0 () 0 0 0 ∧
      ∀ u ∈ seQPConstraintSet G g fθ twoAgentWitnessQ ζ0 () 0 0 0,
        quadObj (1 : Matrix (Fin 2) (Fin 2) ℝ) uStar ≤ quadObj 1 u := by
    have hdenom0 : ∀ a ∈ G.incidentFactors 0, ∑ j ∈ G.incidentAgents a,
        ‖seEffDir (G.incidentFactors j) δ
          (seIncidentEll G g twoAgentWitnessQ () 0 0 j) a‖ ^ 2 ≠ 0 := by
      intro a _; obtain ⟨hn00, hn01, hn10, hn11⟩ := hd_norms 0 0
      rcases eq_or_ne a 0 with rfl | ha
      · rw [hag_univ 0, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hn00, hn10]; norm_num
      · have ha1 : a = 1 := Fin.ext (by omega); subst ha1
        rw [hag_univ 1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hn01, hn11]; norm_num
    have hd0 : ∀ a ∈ G.incidentFactors 0,
        0 < seIncidentB G fθ twoAgentWitnessQ ζ0 () 0 0 0 a →
        seEffDir (G.incidentFactors 0) δ (seIncidentEll G g twoAgentWitnessQ () 0 0 0) a ≠ 0 := by
      intro a _ _ hzero; obtain ⟨hn00, hn01, _, _⟩ := hd_norms 0 0
      rcases eq_or_ne a 0 with rfl | ha
      · rw [hzero, norm_zero] at hn00; norm_num at hn00
      · have ha1 : a = 1 := Fin.ext (by omega); subst ha1
        rw [hzero, norm_zero] at hn01; norm_num at hn01
    exact (adaptive_se_guidance_pointwise isOpen_univ hδ twoAgentWitnessQ_contDiffOn hβ_cd
      ⟨le_rfl, zero_le_one⟩ (mem_jointDomain_iff.mpr fun _ ↦ mem_univ _)
      (by rw [hfac_univ 0]; decide) hdenom0 hd0 posDef_one_fin2).2.1
  let uTraj : (i : Fin 2) → ℝ → AgentState 2 :=
    fun i _ ↦ if i = 0 then vecTwo (-1) (-2) else vecTwo (-1) 0
  let zTraj : ℝ → JointState 2 2 := fun τ ↦ WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then τ • vecTwo (-1) (-2) else τ • vecTwo (-1) 0
  have htraj : ∀ a : Fin 2,
      twoAgentWitnessQ a 1 (subStateRestrict (G.incidentAgents a) (zTraj 1)) () ≤ 0 := by
    intro a; let wTraj : Fin 2 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 16 / 41 else 25 / 41
    have hw_nn : ∀ i ∈ G.incidentAgents a, 0 ≤ wTraj a i := fun i _ ↦ by
      fin_cases i; all_goals { dsimp [wTraj]; norm_num }
    have hw_s : ∑ i ∈ G.incidentAgents a, wTraj a i = 1 := by
      rw [hag_univ a, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; dsimp [wTraj]; norm_num
    have hstart : twoAgentWitnessQ a 0 (subStateRestrict (G.incidentAgents a) (zTraj 0)) () ≤
        β a 0 := by
      have hz0 : zTraj 0 = 0 := by ext i k; fin_cases i <;> simp [zTraj]
      rw [hz0]; fin_cases a <;> simp [twoAgentWitnessQ, β]
    have hz_guided : IsGuidedTrajectory univ fθ g () uTraj zTraj := by
      rw [isGuidedTrajectory_iff]
      refine ⟨fun _ _ ↦ mem_jointDomain_iff.mpr fun _ ↦ mem_univ _, fun i τ _ ↦ ?_⟩
      have hcoord : (fun s ↦ zTraj s i) = fun s ↦ s • uTraj i τ := funext fun s ↦ by
        fin_cases i <;> simp [zTraj, uTraj]
      have hact : fθ i τ (zTraj τ) () + controlAct (g i τ (zTraj τ) ()) (uTraj i τ) =
          uTraj i τ := by
        have hid : controlAct (1 : Matrix (Fin 2) (Fin 2) ℝ) (uTraj i τ) = uTraj i τ := by
          rw [controlAct_def]; ext k; simp
        simp [fθ, g, hid]
      rw [hcoord, hact]; simpa using (hasDerivWithinAt_id τ (Icc 0 1)).smul_const (uTraj i τ)
    have hlocal : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : G.incidentAgents a,
        SatisfiesSELocal G fθ g (seFactorV G twoAgentWitnessQ β)
          (seFactorZeta G twoAgentWitnessQ β α wTraj) () a i τ (zTraj τ) (uTraj i.1 τ) := by
      intro τ hτ i
      rw [satisfiesSELocal_iff_inner_seEll_add_seB isOpen_univ (twoAgentWitnessQ_contDiffOn a) hτ
        (mem_jointDomain_iff.mpr fun _ ↦ mem_univ _)]
      have hwQ_val : twoAgentWitnessQ a τ (subStateRestrict (G.incidentAgents a) (zTraj τ)) () =
          1 - 2 * τ := by
        fin_cases a <;> simp [twoAgentWitnessQ, zTraj, subStateRestrict_apply,
          real_inner_smul_right, vecTwo_inner] <;> ring
      have htp : timePartial (fun s u ↦ twoAgentWitnessQ a s u ()) τ
          (subStateRestrict (G.incidentAgents a) (zTraj τ)) = 0 := by simp [twoAgentWitnessQ]
      have hζ_val : seFactorZeta G twoAgentWitnessQ β α wTraj a i.1 τ (zTraj τ) () =
          wTraj a i.1 * (1 - τ) := by
        rw [seFactorZeta_apply, seZetaAlloc_apply, htp, hβ_deriv τ hτ,
          seBarrierVal_apply, hwQ_val]; dsimp [β, α]; ring
      have hinner_val : ⟪seEll G g twoAgentWitnessQ () a i τ (zTraj τ), uTraj i.1 τ⟫_ℝ = -1 := by
        rw [hell_val]; rcases i with ⟨i_val, _⟩
        fin_cases i_val <;> fin_cases a <;> simp [uTraj, vecTwo_inner]; norm_num
      rw [seB_apply, hζ_val, hinner_val]; simp only [fθ, inner_zero_right, zero_add]
      have hw_le1 : wTraj a i.1 ≤ 1 := by
        rcases i with ⟨i_val, _⟩; fin_cases i_val; all_goals { dsimp [wTraj]; norm_num }
      nlinarith [hτ.1, hτ.2, hw_nn i.1 i.2]
    exact se_finite_horizon_terminal isOpen_univ (twoAgentWitnessQ_contDiffOn a) (hβ_cd a)
      ODE.isExtendedClassKInf_id hw_nn hw_s hstart (sub_self (1 : ℝ)) hz_guided hlocal
  exact ⟨by rw [hl00, hl01, hη0_val], by rw [hl10, hl11, hη1_val], hnot_mem,
    ⟨hw0_vals.1, hw0_vals.2, by rw [hw0_vals.1, hw0_vals.2]; norm_num⟩, hqp, htraj⟩

end

end Papers.arxiv_2609_38133
