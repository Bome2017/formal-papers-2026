module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Pasechnyuk-Vilensky,
   "Order-Sensitive Sequential Interventions on Ideal Lattices", arXiv:2604.26472,
   https://arxiv.org/abs/2604.26472. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26472.StateSpace
public import Papers.arxiv_2604_26472.Diamonds
public import Papers.arxiv_2604_26472.Curvature
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Longitudinal Causal Model, Assumptions C1–C4, and Observational Invariance

Formalizes the longitudinal causal model setup, assumptions **C1**--**C4**, reduced-state Markov
sufficiency, and observational-law invariance lemmas from Section 6 (`\label{sec:causal}`) of
Dmitry Pasechnyuk-Vilensky, *Order-Sensitive Sequential Interventions on Ideal Lattices*
(`arXiv:2604.26472`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Prefix laws and non-identifiability (`\label{prop:nonid-main}`) follow in
`Papers.«arxiv-2604.26472».CausalPaths`, and identification (`\label{thm:gformula-main}`,
`\label{thm:support-separation-main}`, `\label{cor:policy-main}`) follows in
`Papers.«arxiv-2604.26472».CausalIdentification`.

## Main declarations

- `Traj`, `trajHead`, `trajLast`, `trajActions`, `trajAux`, `stepKernel`: trajectory histories
  $(Z_0, A_0, \dots, Z_b)$ and one-step controlled/idle transition kernel.
- `LongitudinalCausalModel`, `QValue`, `trajPotReg`, `localOrderEffect`, `causalReferenceScore`,
  `reachableOrderEffect`, `obsLaw`, `obsEndKey`, `obsOutcomeReg`, `trajOutcomeReg`,
  `gFormulaValue`, `optimalBoundedPaths`: longitudinal causal model, conditional values, trajectory
  regressions, local/reachable order effects, observational law, $g$-formula functional, and
  finite-horizon optimal path set.
- `IsConsistent`, `HasReducedStateIgnorability`, `IsMarkovReducedState`,
  `pathInducedStateKernel`, `pathInducedStateLaw`, `pathCondStateSubLaw`, `pathCondProb`,
  `IsSupportedPath`, `IsTwoSidedSupportedDiamond`, `IsReachableTwoSidedSupportedDiamond`,
  `IsDiamondReachableWithin`, `HasAdditiveStructuralMean`, `structuralEdgeField`: assumptions
  **C1**--**C4**, reachability, and reduced-state Markov sufficiency.
- `propensity_ae_eq_of_obsLaw_eq`, `obsOutcomeReg_ae_eq_of_obsLaw_eq`,
  `compProd_stepKernel_eq_of_obsLaw_eq`, `stepKernel_ae_eq_of_obsLaw_eq`: observational-law
  invariance lemmas.

## Source correspondence

- `nipsreal.tex`:
  - Section `\label{sec:causal}` (`\label{eq:initial-state-conditional-value}`,
    `\label{eq:reduced-state-ignorability}`, `\label{eq:path-induced-state-law}`,
    `\label{eq:path-support}`, `\label{eq:local-order-effect}`,
    `\label{eq:statewise-additive-mean}`).

-/

public section

namespace Papers.arxiv_2604_26472

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Scoped Measurability Instances and Trajectory Histories -/

section Trajectories

/-- Discrete measurable space `⊤` on `LowerSet S`, scoped to this paper's namespace. -/
scoped instance instMeasurableSpaceLowerSet {S : Type*} [LE S] :
    MeasurableSpace (LowerSet S) := ⊤

/-- Discrete measurable space on `Option S` induced from `[DiscreteMeasurableSpace S]`, scoped
to this paper's namespace. -/
scoped instance instDiscreteMeasurableSpaceOption {S : Type*} [MeasurableSpace S]
    [DiscreteMeasurableSpace S] : DiscreteMeasurableSpace (Option S) where
  forall_measurableSet U := by
    refine ⟨(Equiv.optionEquivSumPUnit.{0} S).symm ⁻¹' U, ?_, by ext x; simp⟩
    rw [measurableSet_sum_iff]
    exact ⟨DiscreteMeasurableSpace.forall_measurableSet _, MeasurableSpace.measurableSet_top⟩

/-- Recursive trajectory type `(Z_0, A_0, Z_1, ..., A_{b-1}, Z_b)` up to stage `b`. -/
@[expose, reducible]
def Traj (S 𝒳 : Type*) [LE S] : ℕ → Type _
  | 0 => LowerSet S × 𝒳
  | b + 1 => (Traj S 𝒳 b × Option S) × (LowerSet S × 𝒳)

/-- Product measurable space on `Traj S 𝒳 b` for every stage `b : ℕ`, scoped to this paper. -/
scoped instance instMeasurableSpaceTraj (S 𝒳 : Type*) [LE S] [MeasurableSpace S]
    [MeasurableSpace 𝒳] : ∀ b : ℕ, MeasurableSpace (Traj S 𝒳 b)
  | 0 => Prod.instMeasurableSpace
  | b + 1 => @Prod.instMeasurableSpace _ _
      (@Prod.instMeasurableSpace _ _ (instMeasurableSpaceTraj S 𝒳 b) Option.instMeasurableSpace)
      Prod.instMeasurableSpace

variable {S 𝒳 : Type*} [LE S]

/-- Initial reduced state `Z_0` extracted from `t : Traj S 𝒳 b`. -/
@[expose]
def trajHead : ∀ {b : ℕ}, Traj S 𝒳 b → LowerSet S × 𝒳
  | 0, z => z
  | _ + 1, t => trajHead t.1.1

/-- Terminal reduced state `Z_b` extracted from `t : Traj S 𝒳 b`. -/
@[expose]
def trajLast : ∀ {b : ℕ}, Traj S 𝒳 b → LowerSet S × 𝒳
  | 0, z => z
  | _ + 1, t => t.2

/-- Action sequence `Fin b → Option S` extracted from `t : Traj S 𝒳 b`. -/
@[expose]
def trajActions : ∀ {b : ℕ}, Traj S 𝒳 b → Fin b → Option S
  | 0, _ => Fin.elim0
  | _ + 1, t => Fin.snoc (trajActions t.1.1) t.1.2

@[simp, grind =] lemma trajHead_zero (z : Traj S 𝒳 0) : trajHead z = z := rfl
@[simp, grind =] lemma trajHead_succ {b : ℕ} (t : Traj S 𝒳 (b + 1)) :
    trajHead t = trajHead t.1.1 := rfl
@[simp, grind =] lemma trajLast_zero (z : Traj S 𝒳 0) : trajLast z = z := rfl
@[simp, grind =] lemma trajLast_succ {b : ℕ} (t : Traj S 𝒳 (b + 1)) : trajLast t = t.2 := rfl
@[simp, grind =] lemma trajActions_succ_castSucc {b : ℕ} (t : Traj S 𝒳 (b + 1)) (k : Fin b) :
    trajActions t (Fin.castSucc k) = trajActions t.1.1 k := Fin.snoc_castSucc _ _ _
@[simp, grind =] lemma trajActions_succ_last {b : ℕ} (t : Traj S 𝒳 (b + 1)) :
    trajActions t (Fin.last b) = t.1.2 := Fin.snoc_last _ _

section MeasTraj
variable [MeasurableSpace S] [MeasurableSpace 𝒳]

lemma measurable_trajHead : ∀ {b : ℕ}, Measurable (trajHead (S := S) (𝒳 := 𝒳) (b := b))
  | 0 => measurable_id
  | _ + 1 => measurable_trajHead.comp (measurable_fst.comp measurable_fst)

lemma measurable_trajLast : ∀ {b : ℕ}, Measurable (trajLast (S := S) (𝒳 := 𝒳) (b := b))
  | 0 => measurable_id
  | _ + 1 => measurable_snd

lemma measurable_trajActions : ∀ {b : ℕ}, Measurable (trajActions (S := S) (𝒳 := 𝒳) (b := b))
  | 0 => measurable_pi_iff.mpr fun k ↦ Fin.elim0 k
  | b + 1 => by
      rw [measurable_pi_iff]; intro k
      induction k using Fin.lastCases with
      | last =>
          simp_rw [trajActions_succ_last]
          exact (@measurable_snd (Traj S 𝒳 b) (Option S) (instMeasurableSpaceTraj S 𝒳 b)
            Option.instMeasurableSpace).comp
            (@measurable_fst (Traj S 𝒳 b × Option S) (LowerSet S × 𝒳) _ _)
      | cast j =>
          simp_rw [trajActions_succ_castSucc]
          exact ((measurable_trajActions (b := b)).eval).comp
            ((@measurable_fst (Traj S 𝒳 b) (Option S) (instMeasurableSpaceTraj S 𝒳 b)
              Option.instMeasurableSpace).comp
              (@measurable_fst (Traj S 𝒳 b × Option S) (LowerSet S × 𝒳) _ _))

end MeasTraj

/-- Auxiliary recursive trajectory map `trajAux Z A b ω` built from `Z` and `A`. -/
@[expose]
def trajAux {Ω : Type*} (Z : ℕ → Ω → LowerSet S × 𝒳) (A : ℕ → Ω → Option S) :
    (b : ℕ) → Ω → Traj S 𝒳 b
  | 0, ω => Z 0 ω
  | b + 1, ω => ((trajAux Z A b ω, A b ω), Z (b + 1) ω)

lemma measurable_trajAux {Ω : Type*} [MeasurableSpace S] [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {Z : ℕ → Ω → LowerSet S × 𝒳} {A : ℕ → Ω → Option S}
    (hZ : ∀ b, Measurable (Z b)) (hA : ∀ b, Measurable (A b)) :
    ∀ b : ℕ, Measurable (trajAux Z A b)
  | 0 => hZ 0
  | b + 1 => ((measurable_trajAux hZ hA b).prodMk (hA b)).prodMk (hZ (b + 1))

@[simp, grind =] lemma trajHead_trajAux {Ω : Type*} (Z : ℕ → Ω → LowerSet S × 𝒳)
    (A : ℕ → Ω → Option S) (ω : Ω) : ∀ b : ℕ, trajHead (trajAux Z A b ω) = Z 0 ω
  | 0 => rfl
  | b + 1 => trajHead_trajAux Z A ω b

@[simp, grind =] lemma trajLast_trajAux {Ω : Type*} (Z : ℕ → Ω → LowerSet S × 𝒳)
    (A : ℕ → Ω → Option S) (b : ℕ) (ω : Ω) : trajLast (trajAux Z A b ω) = Z b ω := by
  cases b <;> rfl

@[simp, grind =] lemma trajActions_trajAux {Ω : Type*} (Z : ℕ → Ω → LowerSet S × 𝒳)
    (A : ℕ → Ω → Option S) (ω : Ω) :
    ∀ {b : ℕ} (k : Fin b), trajActions (trajAux Z A b ω) k = A k.1 ω
  | 0, k => Fin.elim0 k
  | b + 1, k => by
      induction k using Fin.lastCases with
      | last => simp [trajAux, trajActions]
      | cast j => simp [trajAux, trajActions, trajActions_trajAux Z A ω j]

section StepKernel
variable [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳]
  (transKernel : Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
  (idleKernel : Kernel (LowerSet S × 𝒳) (LowerSet S × 𝒳))

/-- Combined one-step transition kernel dispatching between `transKernel` on `some a` and
`idleKernel` on `none`. -/
@[expose]
noncomputable def stepKernel : Kernel ((LowerSet S × 𝒳) × Option S) (LowerSet S × 𝒳) where
  toFun p := match p.2 with | none => idleKernel p.1 | some a => transKernel (p.1, a)
  measurable' := by
    rw [Measure.measurable_measure]; intro U hU
    refine measurable_from_prod_countable_left fun y ↦ ?_
    cases y with
    | none => exact idleKernel.measurable_coe hU
    | some a => exact (transKernel.measurable_coe hU).comp (measurable_id.prodMk measurable_const)

lemma stepKernel_apply_none (z : LowerSet S × 𝒳) :
    stepKernel transKernel idleKernel (z, none) = idleKernel z := rfl
lemma stepKernel_apply_some (z : LowerSet S × 𝒳) (a : S) :
    stepKernel transKernel idleKernel (z, some a) = transKernel (z, a) := rfl

instance isMarkovKernel_stepKernel [IsMarkovKernel transKernel] [IsMarkovKernel idleKernel] :
    IsMarkovKernel (stepKernel transKernel idleKernel) where
  isProbabilityMeasure p := by
    rcases p with ⟨z, oa⟩; cases oa with
    | none => rw [stepKernel_apply_none]; infer_instance
    | some a => rw [stepKernel_apply_some]; infer_instance

end StepKernel

end Trajectories

/-! ### Action-Sliced Transition Kernels and Path-Induced State Laws -/

section StateKernels

variable {S 𝒳 : Type*} [PartialOrder S] [MeasurableSpace S] [MeasurableSpace 𝒳]

/-- Action-sliced controlled transition kernel `z ↦ κ (z, a)`. -/
@[expose]
noncomputable def sliceActionKernel (κ : Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    (a : S) : Kernel (LowerSet S × 𝒳) (LowerSet S × 𝒳) :=
  κ.comap (fun z ↦ (z, a)) (measurable_id.prodMk measurable_const)

lemma sliceActionKernel_def (κ : Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳)) (a : S) :
    sliceActionKernel κ a = κ.comap (fun z ↦ (z, a)) (measurable_id.prodMk measurable_const) :=
  rfl

lemma sliceActionKernel_apply (κ : Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    (a : S) (z : LowerSet S × 𝒳) : sliceActionKernel κ a z = κ (z, a) := by
  rw [sliceActionKernel_def, Kernel.comap_apply]

instance isMarkovKernel_sliceActionKernel
    (κ : Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳)) [IsMarkovKernel κ] (a : S) :
    IsMarkovKernel (sliceActionKernel κ a) := by
  dsimp [sliceActionKernel]; infer_instance

variable (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
  {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)

/-- Intervention-induced transition kernel from initial state `z₀` to stage `b` along `γ`. -/
@[expose]
noncomputable def pathInducedStateKernel : ℕ → Kernel (LowerSet S × 𝒳) (LowerSet S × 𝒳)
  | 0 => Kernel.id
  | b + 1 => if hb : b < γ.length then
        sliceActionKernel (transKernel b) (γ.actions[b]'(γ.length_def ▸ hb)) ∘ₖ
          pathInducedStateKernel b
      else pathInducedStateKernel b

lemma pathInducedStateKernel_zero :
    pathInducedStateKernel transKernel γ 0 = Kernel.id := rfl

lemma pathInducedStateKernel_succ_of_lt {b : ℕ} (hb : b < γ.length) :
    pathInducedStateKernel transKernel γ (b + 1) =
      sliceActionKernel (transKernel b) (γ.actions[b]'(γ.length_def ▸ hb)) ∘ₖ
        pathInducedStateKernel transKernel γ b := by
  dsimp [pathInducedStateKernel]; rw [dite_eq_left hb]

instance isMarkovKernel_pathInducedStateKernel [∀ b, IsMarkovKernel (transKernel b)] :
    ∀ b : ℕ, IsMarkovKernel (pathInducedStateKernel transKernel γ b)
  | 0 => by rw [pathInducedStateKernel_zero]; infer_instance
  | b + 1 => by
      dsimp [pathInducedStateKernel]; split_ifs
      · have := isMarkovKernel_pathInducedStateKernel b; infer_instance
      · exact isMarkovKernel_pathInducedStateKernel b

/-- Intervention-induced state law $p_b^\gamma(\cdot \mid z_0)$ at stage `b`. -/
@[expose]
noncomputable def pathInducedStateLaw (z₀ : LowerSet S × 𝒳) (b : ℕ) :
    Measure (LowerSet S × 𝒳) :=
  pathInducedStateKernel transKernel γ b z₀

lemma pathInducedStateLaw_def (z₀ : LowerSet S × 𝒳) (b : ℕ) :
    pathInducedStateLaw transKernel γ z₀ b = pathInducedStateKernel transKernel γ b z₀ := rfl

lemma pathInducedStateLaw_zero (z₀ : LowerSet S × 𝒳) :
    pathInducedStateLaw transKernel γ z₀ 0 = Measure.dirac z₀ := rfl

lemma pathInducedStateLaw_succ_of_lt (z₀ : LowerSet S × 𝒳) {b : ℕ} (hb : b < γ.length) :
    pathInducedStateLaw transKernel γ z₀ (b + 1) =
      sliceActionKernel (transKernel b) (γ.actions[b]'(γ.length_def ▸ hb)) ∘ₘ
        pathInducedStateLaw transKernel γ z₀ b := by
  rw [pathInducedStateLaw_def, pathInducedStateKernel_succ_of_lt transKernel γ hb,
    Kernel.comp_apply, pathInducedStateLaw_def]

instance isProbabilityMeasure_pathInducedStateLaw [∀ b, IsMarkovKernel (transKernel b)]
    (z₀ : LowerSet S × 𝒳) (b : ℕ) :
    IsProbabilityMeasure (pathInducedStateLaw transKernel γ z₀ b) := by
  dsimp [pathInducedStateLaw]; infer_instance

end StateKernels

/-! ### Longitudinal Causal Models, Conditional Values, and Assumptions C1–C4 -/

section CausalModel

/-- Longitudinal causal model on `LowerSet S × 𝒳` with probability space `(Ω, P)`, processes
`(Z, A)`, observed terminal rewards `R_obs`, counterfactual rewards `R_pot`, and propensity and
transition Markov kernels. -/
structure LongitudinalCausalModel (S 𝒳 : Type*) [PartialOrder S] [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳] where
  /-- Sample space. -/
  Ω : Type*
  [mΩ : MeasurableSpace Ω]
  [stdΩ : StandardBorelSpace Ω]
  /-- Underlying probability measure `P` on `Ω`. -/
  P : Measure Ω
  [isProb : IsProbabilityMeasure P]
  /-- Reduced state process `Z_b = (I_b, X_b)`. -/
  Z : ℕ → Ω → LowerSet S × 𝒳
  measurable_Z : ∀ b : ℕ, Measurable (Z b)
  /-- Action process `A_b` taking values in `Option S`. -/
  A : ℕ → Ω → Option S
  measurable_A : ∀ b : ℕ, Measurable (A b)
  /-- Observed terminal reward `R_obs L` after `L` steps. -/
  R_obs : ℕ → Ω → ℝ
  measurable_R_obs : ∀ L : ℕ, Measurable (R_obs L)
  integrable_R_obs : ∀ L : ℕ, Integrable (R_obs L) P
  /-- Counterfactual reward `R^γ` under admissible path `γ`. -/
  R_pot : ∀ {I J : LowerSet S}, AdmissiblePath I J → Ω → ℝ
  measurable_R_pot : ∀ {I J : LowerSet S} (γ : AdmissiblePath I J), Measurable (R_pot γ)
  integrable_R_pot : ∀ {I J : LowerSet S} (γ : AdmissiblePath I J), Integrable (R_pot γ) P
  /-- Observational propensity kernel `Pr(A_b ∈ · | Z_b = z)`. -/
  propensity : ℕ → Kernel (LowerSet S × 𝒳) (Option S)
  isMarkov_propensity : ∀ b : ℕ, IsMarkovKernel (propensity b)
  /-- Controlled transition kernel `p(z_{b+1} | z_b, a_b)`. -/
  transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳)
  isMarkov_transKernel : ∀ b : ℕ, IsMarkovKernel (transKernel b)
  /-- Idle transition kernel when `A_b = none`. -/
  idleKernel : ℕ → Kernel (LowerSet S × 𝒳) (LowerSet S × 𝒳)
  isMarkov_idleKernel : ∀ b : ℕ, IsMarkovKernel (idleKernel b)
  /-- Trajectory-action disintegration via `propensity b`. -/
  propensity_disintegration : ∀ b : ℕ,
    P.map (fun ω ↦ (trajAux Z A b ω, A b ω)) =
      P.map (trajAux Z A b) ⊗ₘ (propensity b).comap trajLast measurable_trajLast
  /-- One-step trajectory state transition disintegration via `stepKernel`. -/
  trans_disintegration : ∀ b : ℕ,
    P.map (fun ω ↦ ((trajAux Z A b ω, A b ω), Z (b + 1) ω)) =
      P.map (fun ω ↦ (trajAux Z A b ω, A b ω)) ⊗ₘ
        (stepKernel (transKernel b) (idleKernel b)).comap
          (Prod.map trajLast id) (measurable_trajLast.prodMap measurable_id)

attribute [scoped instance] LongitudinalCausalModel.mΩ LongitudinalCausalModel.stdΩ
  LongitudinalCausalModel.isProb LongitudinalCausalModel.isMarkov_propensity
  LongitudinalCausalModel.isMarkov_transKernel LongitudinalCausalModel.isMarkov_idleKernel

section ModelAPI

variable {S 𝒳 : Type*} [PartialOrder S] [Fintype S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳]

private noncomputable def condExpFactor {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) (key : Ω → β) (f : Ω → ℝ) : β → ℝ :=
  Classical.choose (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (μ := μ) (m := MeasurableSpace.comap key inferInstance) (f := f)))

private lemma condExpFactor_stronglyMeasurable {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] (μ : Measure Ω) (key : Ω → β) (f : Ω → ℝ) :
    StronglyMeasurable (condExpFactor μ key f) :=
  (Classical.choose_spec (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (μ := μ)
      (m := MeasurableSpace.comap key inferInstance) (f := f)))).1

private lemma condExpFactor_comp_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) (key : Ω → β) (f : Ω → ℝ) :
    condExpFactor μ key f ∘ key = μ[f | MeasurableSpace.comap key inferInstance] :=
  (Classical.choose_spec (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (μ := μ) (m := MeasurableSpace.comap key inferInstance)
      (f := f)))).2.symm

private lemma condExpFactor_integrable_map {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {μ : Measure Ω} {key : Ω → β} (hk : Measurable key) (f : Ω → ℝ) :
    Integrable (condExpFactor μ key f) (μ.map key) := by
  refine (integrable_map_measure (condExpFactor_stronglyMeasurable μ key f).aestronglyMeasurable
    hk.aemeasurable).mpr ?_
  rw [condExpFactor_comp_eq]; exact integrable_condExp

/-- Trajectory map `M.traj b ω` up to stage `b`. -/
@[expose]
def LongitudinalCausalModel.traj (M : LongitudinalCausalModel S 𝒳) (b : ℕ) (ω : M.Ω) :
    Traj S 𝒳 b := trajAux M.Z M.A b ω

lemma LongitudinalCausalModel.traj_def (M : LongitudinalCausalModel S 𝒳) (b : ℕ) (ω : M.Ω) :
    M.traj b ω = trajAux M.Z M.A b ω := rfl

@[simp, grind =] lemma LongitudinalCausalModel.traj_zero (M : LongitudinalCausalModel S 𝒳)
    (ω : M.Ω) : M.traj 0 ω = M.Z 0 ω := rfl

@[simp, grind =] lemma LongitudinalCausalModel.traj_succ (M : LongitudinalCausalModel S 𝒳)
    (b : ℕ) (ω : M.Ω) : M.traj (b + 1) ω = ((M.traj b ω, M.A b ω), M.Z (b + 1) ω) := rfl

lemma LongitudinalCausalModel.measurable_traj (M : LongitudinalCausalModel S 𝒳) (b : ℕ) :
    Measurable (M.traj b) := measurable_trajAux M.measurable_Z M.measurable_A b

@[simp, grind =] lemma LongitudinalCausalModel.trajHead_traj (M : LongitudinalCausalModel S 𝒳)
    (b : ℕ) (ω : M.Ω) : trajHead (M.traj b ω) = M.Z 0 ω := trajHead_trajAux M.Z M.A ω b

@[simp, grind =] lemma LongitudinalCausalModel.trajLast_traj (M : LongitudinalCausalModel S 𝒳)
    (b : ℕ) (ω : M.Ω) : trajLast (M.traj b ω) = M.Z b ω := trajLast_trajAux M.Z M.A b ω

@[simp, grind =] lemma LongitudinalCausalModel.trajActions_traj (M : LongitudinalCausalModel S 𝒳)
    {b : ℕ} (k : Fin b) (ω : M.Ω) : trajActions (M.traj b ω) k = M.A k.1 ω :=
  trajActions_trajAux M.Z M.A ω k

/-- Pushing `propensity_disintegration` forward along `trajLast`. -/
theorem LongitudinalCausalModel.propensity_pair_disintegration (M : LongitudinalCausalModel S 𝒳)
    (b : ℕ) : M.P.map (fun ω ↦ (M.Z b ω, M.A b ω)) = M.P.map (M.Z b) ⊗ₘ M.propensity b := by
  have h := congrArg (Measure.map (Prod.map trajLast id)) (M.propensity_disintegration b)
  rw [Measure.map_map (measurable_trajLast.prodMap measurable_id)
      ((measurable_trajAux M.measurable_Z M.measurable_A b).prodMk (M.measurable_A b)),
    Measure.map_prodMap_compProd_comap _ _ measurable_trajLast,
    Measure.map_map measurable_trajLast (measurable_trajAux M.measurable_Z M.measurable_A b)] at h
  simpa only [Function.comp_def, Prod.map_apply, id_eq, trajLast_trajAux] using h

/-- Pushing `trans_disintegration` forward along `trajLast`. -/
theorem LongitudinalCausalModel.trans_pair_disintegration (M : LongitudinalCausalModel S 𝒳)
    (b : ℕ) :
    M.P.map (fun ω ↦ ((M.Z b ω, M.A b ω), M.Z (b + 1) ω)) =
      M.P.map (fun ω ↦ (M.Z b ω, M.A b ω)) ⊗ₘ stepKernel (M.transKernel b) (M.idleKernel b) := by
  have hmf : Measurable (Prod.map (trajLast (S := S) (𝒳 := 𝒳) (b := b))
      (id : Option S → Option S)) := measurable_trajLast.prodMap measurable_id
  have hm_pair : Measurable fun ω ↦ (trajAux M.Z M.A b ω, M.A b ω) :=
    (M.measurable_traj b).prodMk (M.measurable_A b)
  have h := congrArg (Measure.map (Prod.map (Prod.map trajLast id) id)) (M.trans_disintegration b)
  rw [Measure.map_map (hmf.prodMap measurable_id) (hm_pair.prodMk (M.measurable_Z (b + 1))),
    Measure.map_prodMap_compProd_comap _ _ hmf, Measure.map_map hmf hm_pair] at h
  simpa only [Function.comp_def, Prod.map_apply, id_eq, trajLast_trajAux] using h

/-- Initial-state conditional value $Q_z(\gamma) = \mathbb{E}[R^\gamma \mid Z_0 = z]$. -/
noncomputable def LongitudinalCausalModel.QValue (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) : LowerSet S × 𝒳 → ℝ :=
  condExpFactor M.P (M.Z 0) (M.R_pot γ)

lemma LongitudinalCausalModel.QValue_stronglyMeasurable (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) : StronglyMeasurable (M.QValue γ) :=
  condExpFactor_stronglyMeasurable M.P (M.Z 0) (M.R_pot γ)

@[fun_prop] lemma LongitudinalCausalModel.QValue_measurable (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) : Measurable (M.QValue γ) :=
  (M.QValue_stronglyMeasurable γ).measurable

lemma LongitudinalCausalModel.QValue_comp_eq_condExp (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) :
    M.QValue γ ∘ M.Z 0 = M.P[M.R_pot γ | MeasurableSpace.comap (M.Z 0) inferInstance] :=
  condExpFactor_comp_eq M.P (M.Z 0) (M.R_pot γ)

lemma LongitudinalCausalModel.QValue_integrable_map (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) : Integrable (M.QValue γ) (M.P.map (M.Z 0)) :=
  condExpFactor_integrable_map (M.measurable_Z 0) (M.R_pot γ)

/-- Set-integral identity characterizing `QValue` over measurable sets `U`. -/
theorem LongitudinalCausalModel.setIntegral_QValue_eq (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) :
    ∫ z in U, M.QValue γ z ∂(M.P.map (M.Z 0)) = ∫ ω in M.Z 0 ⁻¹' U, M.R_pot γ ω ∂M.P := by
  rw [setIntegral_map hU (M.QValue_stronglyMeasurable γ).aestronglyMeasurable
    (M.measurable_Z 0).aemeasurable]
  have hcomp := M.QValue_comp_eq_condExp γ
  calc ∫ ω in M.Z 0 ⁻¹' U, M.QValue γ (M.Z 0 ω) ∂M.P
      = ∫ ω in M.Z 0 ⁻¹' U,
          M.P[M.R_pot γ | MeasurableSpace.comap (M.Z 0) inferInstance] ω ∂M.P := by
          simp_rw [show ∀ ω, M.QValue γ (M.Z 0 ω) = _ from fun ω ↦ congrFun hcomp ω]
    _ = ∫ ω in M.Z 0 ⁻¹' U, M.R_pot γ ω ∂M.P :=
          setIntegral_condExp (M.measurable_Z 0).comap_le (M.integrable_R_pot γ) ⟨U, hU, rfl⟩

/-- On any positive-mass atom `{z}`, `QValue γ z` equals the set average on `Z 0 ⁻¹' {z}`. -/
theorem LongitudinalCausalModel.QValue_eq_setAverage_of_pos [MeasurableSingletonClass 𝒳]
    (M : LongitudinalCausalModel S 𝒳) {I J : LowerSet S} (γ : AdmissiblePath I J)
    {z : LowerSet S × 𝒳} (hz : (M.P.map (M.Z 0)) {z} ≠ 0) :
    M.QValue γ z = ⨍ ω in M.Z 0 ⁻¹' {z}, M.R_pot γ ω ∂M.P := by
  have hzm : MeasurableSet ({z} : Set (LowerSet S × 𝒳)) := measurableSet_singleton z
  have hset := M.setIntegral_QValue_eq γ hzm; rw [integral_singleton, smul_eq_mul] at hset
  have hmass : M.P.real (M.Z 0 ⁻¹' {z}) = (M.P.map (M.Z 0)).real {z} := by
    rw [Measure.real, Measure.real, Measure.map_apply (M.measurable_Z 0) hzm]
  have hpos : (M.P.map (M.Z 0)).real {z} ≠ 0 := by
    rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hz, measure_ne_top _ _⟩
  rw [setAverage_eq, smul_eq_mul, hmass, ← hset, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- Local order effect $\kappa_z(d) := Q_z(d^{\mathrm{upper}}) - Q_z(d^{\mathrm{lower}})$. -/
@[expose]
noncomputable def localOrderEffect (M : LongitudinalCausalModel S 𝒳) {τ : LinearExt S}
    (z : LowerSet S × 𝒳) (d : Diamond τ) : ℝ :=
  M.QValue d.upperPath z - M.QValue d.lowerPath z

lemma localOrderEffect_def (M : LongitudinalCausalModel S 𝒳) {τ : LinearExt S}
    (z : LowerSet S × 𝒳) (d : Diamond τ) :
    localOrderEffect M z d = M.QValue d.upperPath z - M.QValue d.lowerPath z := rfl

/-- **C1 (Consistency):** when initial ideal matches `I` and actions follow `γ`,
`R_obs γ.length` equals `R_pot γ`. -/
@[expose]
def IsConsistent (M : LongitudinalCausalModel S 𝒳) : Prop :=
  ∀ {I J : LowerSet S} (γ : AdmissiblePath I J) (ω : M.Ω),
    (M.Z 0 ω).1 = I → (∀ k : Fin γ.length, M.A k.1 ω = some γ.actions[k]) →
    M.R_obs γ.length ω = M.R_pot γ ω

@[simp, grind =] lemma isConsistent_iff (M : LongitudinalCausalModel S 𝒳) :
    IsConsistent M ↔
      ∀ {I J : LowerSet S} (γ : AdmissiblePath I J) (ω : M.Ω),
        (M.Z 0 ω).1 = I → (∀ k : Fin γ.length, M.A k.1 ω = some γ.actions[k]) →
        M.R_obs γ.length ω = M.R_pot γ ω := Iff.rfl

/-- **C2 (Reduced-state sequential ignorability):** `A_b` is conditionally independent of `R^γ`
given `Z_b`. -/
@[expose]
def HasReducedStateIgnorability (M : LongitudinalCausalModel S 𝒳) : Prop :=
  ∀ (b : ℕ) {I J : LowerSet S} (γ : AdmissiblePath I J),
    M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] M.R_pot γ

@[simp, grind =] lemma hasReducedStateIgnorability_iff (M : LongitudinalCausalModel S 𝒳) :
    HasReducedStateIgnorability M ↔
      ∀ (b : ℕ) {I J : LowerSet S} (γ : AdmissiblePath I J),
        M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] M.R_pot γ := Iff.rfl

/-- Standing reduced-state Markov sufficiency. -/
structure IsMarkovReducedState (M : LongitudinalCausalModel S 𝒳) : Prop where
  /-- Conditional independence of `A_b` from `(traj b, R^γ)` given `Z_b`. -/
  condIndep_traj : ∀ (b : ℕ) {I J : LowerSet S} (γ : AdmissiblePath I J),
    M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] (fun ω ↦ (M.traj b ω, M.R_pot γ ω))
  /-- Reduced-state sufficiency of `(Z_L, A_{<L}, Z_0)` for `R_obs L`. -/
  condExp_R_obs_eq : ∀ L : ℕ,
    M.P[M.R_obs L | MeasurableSpace.comap
      (fun ω ↦ (M.Z L ω, fun k : Fin L ↦ M.A k.1 ω, M.Z 0 ω)) inferInstance] =ᵐ[M.P]
    M.P[M.R_obs L | MeasurableSpace.comap
      (fun ω ↦ (M.traj L ω, fun k : Fin L ↦ M.A k.1 ω)) inferInstance]

/-- Standing reduced-state Markov sufficiency implies **C2**. -/
theorem IsMarkovReducedState.hasReducedStateIgnorability {M : LongitudinalCausalModel S 𝒳}
    (h : IsMarkovReducedState M) : HasReducedStateIgnorability M := fun b _ _ γ ↦
  (h.condIndep_traj b γ).comp measurable_id measurable_snd

/-- Stage-`b` observational sub-probability state measure induced by `z₀` along `γ`. -/
@[expose]
noncomputable def pathCondStateSubLaw (M : LongitudinalCausalModel S 𝒳)
    (z₀ : LowerSet S × 𝒳) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    ℕ → Measure (LowerSet S × 𝒳)
  | 0 => Measure.dirac z₀
  | b + 1 => if hb : b < γ.length then
        sliceActionKernel (M.transKernel b) (γ.actions[b]'(γ.length_def ▸ hb)) ∘ₘ
          ((pathCondStateSubLaw M z₀ γ b).withDensity
            (fun z ↦ M.propensity b z {some (γ.actions[b]'(γ.length_def ▸ hb))}))
      else pathCondStateSubLaw M z₀ γ b

lemma pathCondStateSubLaw_zero (M : LongitudinalCausalModel S 𝒳) (z₀ : LowerSet S × 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    pathCondStateSubLaw M z₀ γ 0 = Measure.dirac z₀ := rfl

lemma pathCondStateSubLaw_succ_of_lt (M : LongitudinalCausalModel S 𝒳) (z₀ : LowerSet S × 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {b : ℕ} (hb : b < γ.length) :
    pathCondStateSubLaw M z₀ γ (b + 1) =
      sliceActionKernel (M.transKernel b) (γ.actions[b]'(γ.length_def ▸ hb)) ∘ₘ
        ((pathCondStateSubLaw M z₀ γ b).withDensity
          (fun z ↦ M.propensity b z {some (γ.actions[b]'(γ.length_def ▸ hb))})) := by
  dsimp [pathCondStateSubLaw]; rw [dite_eq_left hb]

/-- Conditional probability $\Pr(\gamma \mid Z_0 = z_0)$ under `propensity` and `transKernel`. -/
@[expose]
noncomputable def pathCondProb (M : LongitudinalCausalModel S 𝒳) (z₀ : LowerSet S × 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) : ℝ :=
  (pathCondStateSubLaw M z₀ γ γ.length Set.univ).toReal

lemma pathCondProb_def (M : LongitudinalCausalModel S 𝒳) (z₀ : LowerSet S × 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    pathCondProb M z₀ γ = (pathCondStateSubLaw M z₀ γ γ.length Set.univ).toReal := rfl

/-- **C3 (Supported paths):** `z₀.1 = I₀` and `Pr(A_b = a_b | Z_b = z_b) > 0`
`pathInducedStateLaw`-a.e. for all `b < γ.length`. -/
@[expose]
def IsSupportedPath (M : LongitudinalCausalModel S 𝒳) (z₀ : LowerSet S × 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) : Prop :=
  z₀.1 = I₀ ∧ ∀ (b : ℕ) (hb : b < γ.length),
    ∀ᵐ z ∂(pathInducedStateLaw M.transKernel γ z₀ b),
      0 < (M.propensity b z {some (γ.actions[b]'(γ.length_def ▸ hb))}).toReal

@[simp, grind =] lemma isSupportedPath_iff (M : LongitudinalCausalModel S 𝒳)
    (z₀ : LowerSet S × 𝒳) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    IsSupportedPath M z₀ γ ↔
      z₀.1 = I₀ ∧ ∀ (b : ℕ) (hb : b < γ.length),
        ∀ᵐ z ∂(pathInducedStateLaw M.transKernel γ z₀ b),
          0 < (M.propensity b z {some (γ.actions[b]'(γ.length_def ▸ hb))}).toReal := Iff.rfl

lemma IsSupportedPath.pos_ennreal {M : LongitudinalCausalModel S 𝒳} {z₀ : LowerSet S × 𝒳}
    {I₀ J : LowerSet S} {γ : AdmissiblePath I₀ J} (h : IsSupportedPath M z₀ γ)
    {b : ℕ} (hb : b < γ.length) :
    ∀ᵐ z ∂(pathInducedStateLaw M.transKernel γ z₀ b),
      0 < M.propensity b z {some (γ.actions[b]'(γ.length_def ▸ hb))} := by
  filter_upwards [h.2 b hb] with z hz; exact (ENNReal.toReal_pos_iff.mp hz).1

/-- A diamond `d` is two-sided supported at `z` when both boundary paths are supported at `z`. -/
@[expose]
def IsTwoSidedSupportedDiamond (M : LongitudinalCausalModel S 𝒳) {τ : LinearExt S}
    (z : LowerSet S × 𝒳) (d : Diamond τ) : Prop :=
  z.1 = d.base ∧ IsSupportedPath M z d.lowerPath ∧ IsSupportedPath M z d.upperPath

@[simp, grind =] lemma isTwoSidedSupportedDiamond_iff (M : LongitudinalCausalModel S 𝒳)
    {τ : LinearExt S} (z : LowerSet S × 𝒳) (d : Diamond τ) :
    IsTwoSidedSupportedDiamond M z d ↔
      z.1 = d.base ∧ IsSupportedPath M z d.lowerPath ∧ IsSupportedPath M z d.upperPath := Iff.rfl

/-- A diamond `d` is reachable two-sided supported from `z` when some prefix `α` from `z.1` to
`d.base` makes both `α.append d.lowerPath` and `α.append d.upperPath` supported at `z`. -/
@[expose]
def IsReachableTwoSidedSupportedDiamond (M : LongitudinalCausalModel S 𝒳) {τ : LinearExt S}
    (z : LowerSet S × 𝒳) (d : Diamond τ) : Prop :=
  ∃ α : AdmissiblePath z.1 d.base,
    IsSupportedPath M z (α.append d.lowerPath) ∧ IsSupportedPath M z (α.append d.upperPath)

lemma isReachableTwoSidedSupportedDiamond_iff (M : LongitudinalCausalModel S 𝒳)
    {τ : LinearExt S} (z : LowerSet S × 𝒳) (d : Diamond τ) :
    IsReachableTwoSidedSupportedDiamond M z d ↔
      ∃ α : AdmissiblePath z.1 d.base,
        IsSupportedPath M z (α.append d.lowerPath) ∧
          IsSupportedPath M z (α.append d.upperPath) := Iff.rfl

lemma IsTwoSidedSupportedDiamond.to_reachable {M : LongitudinalCausalModel S 𝒳}
    {τ : LinearExt S} {z : LowerSet S × 𝒳} {d : Diamond τ}
    (h : IsTwoSidedSupportedDiamond M z d) : IsReachableTwoSidedSupportedDiamond M z d := by
  rcases h with ⟨hz, hlow, hup⟩; rcases z with ⟨I, x⟩; dsimp only at hz; subst hz
  exact ⟨AdmissiblePath.nil d.base, by simpa using hlow, by simpa using hup⟩

/-- **C4 (Statewise additive structural mean):** for each `z`, some `g : EdgeField S` represents
`M.QValue γ z = pathValuation g γ` for all admissible paths `γ` from `z.1`. -/
@[expose]
def HasAdditiveStructuralMean (M : LongitudinalCausalModel S 𝒳) : Prop :=
  ∀ z : LowerSet S × 𝒳, ∃ g : EdgeField S,
    ∀ {J : LowerSet S} (γ : AdmissiblePath z.1 J), M.QValue γ z = pathValuation g γ

lemma hasAdditiveStructuralMean_iff (M : LongitudinalCausalModel S 𝒳) :
    HasAdditiveStructuralMean M ↔
      ∀ z : LowerSet S × 𝒳, ∃ g : EdgeField S,
        ∀ {J : LowerSet S} (γ : AdmissiblePath z.1 J), M.QValue γ z = pathValuation g γ :=
  Iff.rfl

/-- Chosen statewise edge field `g_z` witnessing `HasAdditiveStructuralMean M`. -/
noncomputable def structuralEdgeField (M : LongitudinalCausalModel S 𝒳)
    (h : HasAdditiveStructuralMean M) (z : LowerSet S × 𝒳) : EdgeField S := Classical.choose (h z)

lemma structuralEdgeField_spec (M : LongitudinalCausalModel S 𝒳)
    (h : HasAdditiveStructuralMean M) (z : LowerSet S × 𝒳)
    {J : LowerSet S} (γ : AdmissiblePath z.1 J) :
    M.QValue γ z = pathValuation (structuralEdgeField M h z) γ :=
  Classical.choose_spec (h z) γ

/-- Under **C4**, `QValue (AdmissiblePath.nil z.1) z = 0`. -/
lemma HasAdditiveStructuralMean.QValue_nil {M : LongitudinalCausalModel S 𝒳}
    (h : HasAdditiveStructuralMean M) (z : LowerSet S × 𝒳) :
    M.QValue (AdmissiblePath.nil z.1) z = 0 := by
  rw [structuralEdgeField_spec M h z (AdmissiblePath.nil z.1), pathValuation_nil]

/-- Under **C4**, at `z.1 = d.base`, `localOrderEffect M z d = diamondCurvature g_z d`. -/
lemma HasAdditiveStructuralMean.localOrderEffect_eq_diamondCurvature
    {M : LongitudinalCausalModel S 𝒳} (h : HasAdditiveStructuralMean M)
    {τ : LinearExt S} {z : LowerSet S × 𝒳} {d : Diamond τ} (hz : z.1 = d.base) :
    localOrderEffect M z d = diamondCurvature (structuralEdgeField M h z) d := by
  rcases z with ⟨I, x⟩; dsimp only at hz; subst hz
  rw [localOrderEffect_def, structuralEdgeField_spec M h (d.base, x) d.upperPath,
    structuralEdgeField_spec M h (d.base, x) d.lowerPath, diamondCurvature_eq_pathValuation_sub]

/-- Causal reference-path score $\Phi_z^\rho(I, J) := Q_z(\rho_{I,J})$ at state `z` (`z.1 ≤ J`). -/
@[expose]
noncomputable def causalReferenceScore (M : LongitudinalCausalModel S 𝒳) (τ : LinearExt S)
    (z : LowerSet S × 𝒳) (J : LowerSet S) (hIJ : z.1 ≤ J) : ℝ :=
  M.QValue (referencePath τ z.1 J hIJ) z

lemma causalReferenceScore_def (M : LongitudinalCausalModel S 𝒳) (τ : LinearExt S)
    (z : LowerSet S × 𝒳) (J : LowerSet S) (hIJ : z.1 ≤ J) :
    causalReferenceScore M τ z J hIJ = M.QValue (referencePath τ z.1 J hIJ) z := rfl

lemma HasAdditiveStructuralMean.causalReferenceScore_eq_referenceScore
    {M : LongitudinalCausalModel S 𝒳} (h : HasAdditiveStructuralMean M) (τ : LinearExt S)
    (z : LowerSet S × 𝒳) (J : LowerSet S) (hIJ : z.1 ≤ J) :
    causalReferenceScore M τ z J hIJ =
      referenceScore τ (structuralEdgeField M h z) z.1 J hIJ := by
  rw [causalReferenceScore_def, structuralEdgeField_spec M h z (referencePath τ z.1 J hIJ),
    referenceScore_def]

/-- Reachable local order effect $\kappa_z(d)$ for a diamond `d` reachable from `z.1`
(`z.1 ≤ d.base`), evaluated via the canonical prefix `referencePath τ z.1 d.base hle`. -/
@[expose]
noncomputable def reachableOrderEffect (M : LongitudinalCausalModel S 𝒳) (τ : LinearExt S)
    (z : LowerSet S × 𝒳) (d : Diamond τ) (hle : z.1 ≤ d.base) : ℝ :=
  M.QValue ((referencePath τ z.1 d.base hle).append d.upperPath) z -
    M.QValue ((referencePath τ z.1 d.base hle).append d.lowerPath) z

lemma reachableOrderEffect_def (M : LongitudinalCausalModel S 𝒳) (τ : LinearExt S)
    (z : LowerSet S × 𝒳) (d : Diamond τ) (hle : z.1 ≤ d.base) :
    reachableOrderEffect M τ z d hle =
      M.QValue ((referencePath τ z.1 d.base hle).append d.upperPath) z -
        M.QValue ((referencePath τ z.1 d.base hle).append d.lowerPath) z := rfl

/-- When `z.1 = d.base`, `reachableOrderEffect` coincides with `localOrderEffect`. -/
lemma reachableOrderEffect_of_base_eq (M : LongitudinalCausalModel S 𝒳) (τ : LinearExt S)
    (z : LowerSet S × 𝒳) (d : Diamond τ) (hz : z.1 = d.base) :
    reachableOrderEffect M τ z d hz.le = localOrderEffect M z d := by
  rcases z with ⟨I, x⟩; dsimp only at hz; subst hz
  simp [reachableOrderEffect_def, localOrderEffect_def]

/-- Under **C4**, `reachableOrderEffect` equals `diamondCurvature (structuralEdgeField M h z) d`
and coincides with `QValue (α.append d.upperPath) z - QValue (α.append d.lowerPath) z` for every
prefix `α : AdmissiblePath z.1 d.base`. -/
lemma HasAdditiveStructuralMean.reachableOrderEffect_eq_diamondCurvature
    {M : LongitudinalCausalModel S 𝒳} (h : HasAdditiveStructuralMean M) (τ : LinearExt S)
    (z : LowerSet S × 𝒳) (d : Diamond τ) (hle : z.1 ≤ d.base) :
    reachableOrderEffect M τ z d hle = diamondCurvature (structuralEdgeField M h z) d := by
  rw [reachableOrderEffect_def,
    structuralEdgeField_spec M h z ((referencePath τ z.1 d.base hle).append d.upperPath),
    structuralEdgeField_spec M h z ((referencePath τ z.1 d.base hle).append d.lowerPath),
    pathValuation_append, pathValuation_append, diamondCurvature_eq_pathValuation_sub]
  ring

lemma HasAdditiveStructuralMean.QValue_append_diamond_sub
    {M : LongitudinalCausalModel S 𝒳} (h : HasAdditiveStructuralMean M) (τ : LinearExt S)
    (z : LowerSet S × 𝒳) (d : Diamond τ) (α : AdmissiblePath z.1 d.base) :
    M.QValue (α.append d.upperPath) z - M.QValue (α.append d.lowerPath) z =
      reachableOrderEffect M τ z d α.le := by
  rw [h.reachableOrderEffect_eq_diamondCurvature τ z d α.le,
    structuralEdgeField_spec M h z (α.append d.upperPath),
    structuralEdgeField_spec M h z (α.append d.lowerPath),
    pathValuation_append, pathValuation_append, diamondCurvature_eq_pathValuation_sub]
  ring

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- A diamond `d` is reachable from `I` within depth `H` if some admissible prefix
`α : AdmissiblePath I d.base` satisfies `α.length + 2 ≤ H`. -/
@[expose]
def IsDiamondReachableWithin (I : LowerSet S) (H : ℕ) {τ : LinearExt S} (d : Diamond τ) : Prop :=
  ∃ α : AdmissiblePath I d.base, α.length + 2 ≤ H

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
@[simp, grind =] lemma isDiamondReachableWithin_iff (I : LowerSet S) (H : ℕ) {τ : LinearExt S}
    (d : Diamond τ) :
    IsDiamondReachableWithin I H d ↔ ∃ α : AdmissiblePath I d.base, α.length + 2 ≤ H := Iff.rfl

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
lemma IsDiamondReachableWithin.base_le {I : LowerSet S} {H : ℕ} {τ : LinearExt S} {d : Diamond τ}
    (hd : IsDiamondReachableWithin I H d) : I ≤ d.base :=
  let ⟨α, _⟩ := hd; α.le

/-- Finite-horizon argmax set $\arg\max_{\gamma \in \Gamma_H(I)} Q_z(\gamma)$ at state `z`. -/
@[expose]
def optimalBoundedPaths (M : LongitudinalCausalModel S 𝒳) (z : LowerSet S × 𝒳) (H : ℕ) :
    Set (AdmissiblePath.BoundedFrom H z.1) :=
  {p | ∀ q : AdmissiblePath.BoundedFrom H z.1, M.QValue q.2.1 z ≤ M.QValue p.2.1 z}

@[simp, grind =] lemma mem_optimalBoundedPaths_iff (M : LongitudinalCausalModel S 𝒳)
    (z : LowerSet S × 𝒳) (H : ℕ) (p : AdmissiblePath.BoundedFrom H z.1) :
    p ∈ optimalBoundedPaths M z H ↔
      ∀ q : AdmissiblePath.BoundedFrom H z.1, M.QValue q.2.1 z ≤ M.QValue p.2.1 z := Iff.rfl

/-- Stage-`b` Doob--Dynkin conditional counterfactual value
$\mathbb{E}[R^\gamma \mid \mathrm{traj}_b]$. -/
noncomputable def LongitudinalCausalModel.trajPotReg (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) (b : ℕ) : Traj S 𝒳 b → ℝ :=
  condExpFactor M.P (M.traj b) (M.R_pot γ)

lemma LongitudinalCausalModel.trajPotReg_zero (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) : M.trajPotReg γ 0 = M.QValue γ := by rfl

lemma LongitudinalCausalModel.trajPotReg_stronglyMeasurable (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) (b : ℕ) :
    StronglyMeasurable (M.trajPotReg γ b) :=
  condExpFactor_stronglyMeasurable M.P (M.traj b) (M.R_pot γ)

@[fun_prop] lemma LongitudinalCausalModel.trajPotReg_measurable (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) (b : ℕ) : Measurable (M.trajPotReg γ b) :=
  (M.trajPotReg_stronglyMeasurable γ b).measurable

lemma LongitudinalCausalModel.trajPotReg_comp_eq_condExp (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) (b : ℕ) :
    M.trajPotReg γ b ∘ M.traj b =
      M.P[M.R_pot γ | MeasurableSpace.comap (M.traj b) inferInstance] :=
  condExpFactor_comp_eq M.P (M.traj b) (M.R_pot γ)

lemma LongitudinalCausalModel.trajPotReg_integrable_map (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) (b : ℕ) :
    Integrable (M.trajPotReg γ b) (M.P.map (M.traj b)) :=
  condExpFactor_integrable_map (M.measurable_traj b) (M.R_pot γ)

theorem LongitudinalCausalModel.setIntegral_trajPotReg_eq (M : LongitudinalCausalModel S 𝒳)
    {I J : LowerSet S} (γ : AdmissiblePath I J) (b : ℕ) {W : Set (Traj S 𝒳 b)}
    (hW : MeasurableSet W) :
    ∫ t in W, M.trajPotReg γ b t ∂(M.P.map (M.traj b)) =
      ∫ ω in M.traj b ⁻¹' W, M.R_pot γ ω ∂M.P := by
  rw [setIntegral_map hW (M.trajPotReg_stronglyMeasurable γ b).aestronglyMeasurable
    (M.measurable_traj b).aemeasurable]
  have hcomp := M.trajPotReg_comp_eq_condExp γ b
  calc ∫ ω in M.traj b ⁻¹' W, M.trajPotReg γ b (M.traj b ω) ∂M.P
      = ∫ ω in M.traj b ⁻¹' W,
          M.P[M.R_pot γ | MeasurableSpace.comap (M.traj b) inferInstance] ω ∂M.P := by
          simp_rw [show ∀ ω, M.trajPotReg γ b (M.traj b ω) = _ from fun ω ↦ congrFun hcomp ω]
    _ = ∫ ω in M.traj b ⁻¹' W, M.R_pot γ ω ∂M.P :=
          setIntegral_condExp (M.measurable_traj b).comap_le (M.integrable_R_pot γ) ⟨W, hW, rfl⟩

/-- Full-trajectory Doob--Dynkin observed outcome regression
$\mathbb{E}[R_{\mathrm{obs}}(L) \mid \mathrm{traj}_L]$. -/
noncomputable def trajOutcomeReg (M : LongitudinalCausalModel S 𝒳) (L : ℕ) :
    Traj S 𝒳 L → ℝ :=
  condExpFactor M.P (M.traj L) (M.R_obs L)

lemma trajOutcomeReg_stronglyMeasurable (M : LongitudinalCausalModel S 𝒳) (L : ℕ) :
    StronglyMeasurable (trajOutcomeReg M L) :=
  condExpFactor_stronglyMeasurable M.P (M.traj L) (M.R_obs L)

@[fun_prop] lemma trajOutcomeReg_measurable (M : LongitudinalCausalModel S 𝒳) (L : ℕ) :
    Measurable (trajOutcomeReg M L) := (trajOutcomeReg_stronglyMeasurable M L).measurable

lemma trajOutcomeReg_comp_eq_condExp (M : LongitudinalCausalModel S 𝒳) (L : ℕ) :
    trajOutcomeReg M L ∘ M.traj L =
      M.P[M.R_obs L | MeasurableSpace.comap (M.traj L) inferInstance] :=
  condExpFactor_comp_eq M.P (M.traj L) (M.R_obs L)

lemma trajOutcomeReg_integrable_map (M : LongitudinalCausalModel S 𝒳) (L : ℕ) :
    Integrable (trajOutcomeReg M L) (M.P.map (M.traj L)) :=
  condExpFactor_integrable_map (M.measurable_traj L) (M.R_obs L)

theorem setIntegral_trajOutcomeReg_eq (M : LongitudinalCausalModel S 𝒳) (L : ℕ)
    {W : Set (Traj S 𝒳 L)} (hW : MeasurableSet W) :
    ∫ t in W, trajOutcomeReg M L t ∂(M.P.map (M.traj L)) =
      ∫ ω in M.traj L ⁻¹' W, M.R_obs L ω ∂M.P := by
  rw [setIntegral_map hW (trajOutcomeReg_stronglyMeasurable M L).aestronglyMeasurable
    (M.measurable_traj L).aemeasurable]
  have hcomp := trajOutcomeReg_comp_eq_condExp M L
  calc ∫ ω in M.traj L ⁻¹' W, trajOutcomeReg M L (M.traj L ω) ∂M.P
      = ∫ ω in M.traj L ⁻¹' W,
          M.P[M.R_obs L | MeasurableSpace.comap (M.traj L) inferInstance] ω ∂M.P := by
          simp_rw [show ∀ ω, trajOutcomeReg M L (M.traj L ω) = _ from fun ω ↦ congrFun hcomp ω]
    _ = ∫ ω in M.traj L ⁻¹' W, M.R_obs L ω ∂M.P :=
          setIntegral_condExp (M.measurable_traj L).comap_le (M.integrable_R_obs L) ⟨W, hW, rfl⟩

/-- Observational law of `M`: pushforward distribution of `(Z, A, R_obs)`. -/
@[expose]
noncomputable def obsLaw (M : LongitudinalCausalModel S 𝒳) :
    Measure ((ℕ → LowerSet S × 𝒳) × (ℕ → Option S) × (ℕ → ℝ)) :=
  M.P.map (fun ω ↦ (fun b ↦ M.Z b ω, fun b ↦ M.A b ω, fun L ↦ M.R_obs L ω))

lemma obsLaw_def (M : LongitudinalCausalModel S 𝒳) :
    obsLaw M = M.P.map (fun ω ↦ (fun b ↦ M.Z b ω, fun b ↦ M.A b ω, fun L ↦ M.R_obs L ω)) := rfl

/-- Observational conditioning key `(Z_L, (A_0, ..., A_{L-1}), Z_0)` at horizon `L`. -/
@[expose]
def obsEndKey (M : LongitudinalCausalModel S 𝒳) (L : ℕ) (ω : M.Ω) :
    (LowerSet S × 𝒳) × (Fin L → Option S) × (LowerSet S × 𝒳) :=
  (M.Z L ω, (fun k : Fin L ↦ M.A k.1 ω), M.Z 0 ω)

@[fun_prop] lemma LongitudinalCausalModel.measurable_obsEndKey
    (M : LongitudinalCausalModel S 𝒳) (L : ℕ) : Measurable (obsEndKey M L) :=
  (M.measurable_Z L).prodMk
    ((measurable_pi_iff.mpr fun k : Fin L ↦ M.measurable_A k.1).prodMk (M.measurable_Z 0))

/-- Measurable Doob--Dynkin regression function representing
$\mathbb{E}[R_{\mathrm{obs}}(L) \mid Z_L, A_0, \dots, A_{L-1}, Z_0]$. -/
noncomputable def obsOutcomeReg (M : LongitudinalCausalModel S 𝒳) (L : ℕ) :
    (LowerSet S × 𝒳) × (Fin L → Option S) × (LowerSet S × 𝒳) → ℝ :=
  condExpFactor M.P (obsEndKey M L) (M.R_obs L)

lemma obsOutcomeReg_stronglyMeasurable (M : LongitudinalCausalModel S 𝒳) (L : ℕ) :
    StronglyMeasurable (obsOutcomeReg M L) :=
  condExpFactor_stronglyMeasurable M.P (obsEndKey M L) (M.R_obs L)

@[fun_prop] lemma obsOutcomeReg_measurable (M : LongitudinalCausalModel S 𝒳) (L : ℕ) :
    Measurable (obsOutcomeReg M L) := (obsOutcomeReg_stronglyMeasurable M L).measurable

lemma obsOutcomeReg_comp_eq_condExp (M : LongitudinalCausalModel S 𝒳) (L : ℕ) :
    obsOutcomeReg M L ∘ obsEndKey M L =
      M.P[M.R_obs L | MeasurableSpace.comap (obsEndKey M L) inferInstance] :=
  condExpFactor_comp_eq M.P (obsEndKey M L) (M.R_obs L)

lemma obsOutcomeReg_integrable_map (M : LongitudinalCausalModel S 𝒳) (L : ℕ) :
    Integrable (obsOutcomeReg M L) (M.P.map (obsEndKey M L)) :=
  condExpFactor_integrable_map (M.measurable_obsEndKey L) (M.R_obs L)

/-- Observational $g$-formula functional evaluated at initial state `z₀` along path `γ`. -/
@[expose]
noncomputable def gFormulaValue (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) (z₀ : LowerSet S × 𝒳) : ℝ :=
  ∫ zL, obsOutcomeReg M γ.length
    (zL, (fun k : Fin γ.length ↦ some (γ.actions[k.1]'(γ.length_def ▸ k.2))), z₀)
    ∂(pathInducedStateLaw M.transKernel γ z₀ γ.length)

lemma gFormulaValue_def (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) (z₀ : LowerSet S × 𝒳) :
    gFormulaValue M γ z₀ =
      ∫ zL, obsOutcomeReg M γ.length
        (zL, (fun k : Fin γ.length ↦ some (γ.actions[k.1]'(γ.length_def ▸ k.2))), z₀)
        ∂(pathInducedStateLaw M.transKernel γ z₀ γ.length) := rfl

end ModelAPI

end CausalModel

/-! ### Observational Law Invariance of Propensity, Outcome Regression, and Transition Kernels -/

section ObservationalIdentification

variable {S 𝒳 : Type*} [PartialOrder S] [Fintype S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳]

private lemma measurable_obsMap (M : LongitudinalCausalModel S 𝒳) :
    Measurable fun ω ↦ (fun b ↦ M.Z b ω, fun b ↦ M.A b ω, fun L ↦ M.R_obs L ω) :=
  (measurable_pi_iff.mpr M.measurable_Z).prodMk
    ((measurable_pi_iff.mpr M.measurable_A).prodMk (measurable_pi_iff.mpr M.measurable_R_obs))

private lemma map_obs_proj {M₁ M₂ : LongitudinalCausalModel S 𝒳} (hobs : obsLaw M₁ = obsLaw M₂)
    {β : Type*} [MeasurableSpace β]
    (proj : (ℕ → LowerSet S × 𝒳) × (ℕ → Option S) × (ℕ → ℝ) → β) (hp : Measurable proj) :
    M₁.P.map (fun ω ↦ proj (fun b ↦ M₁.Z b ω, fun b ↦ M₁.A b ω, fun L ↦ M₁.R_obs L ω)) =
      M₂.P.map (fun ω ↦ proj (fun b ↦ M₂.Z b ω, fun b ↦ M₂.A b ω, fun L ↦ M₂.R_obs L ω)) := by
  have h := congrArg (Measure.map proj) hobs
  simp only [obsLaw, Measure.map_map hp (measurable_obsMap _), Function.comp_def] at h; exact h

lemma map_Z_eq_of_obsLaw_eq {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hobs : obsLaw M₁ = obsLaw M₂) (b : ℕ) : M₁.P.map (M₁.Z b) = M₂.P.map (M₂.Z b) :=
  map_obs_proj hobs (·.1 b) ((measurable_pi_apply b).comp measurable_fst)

lemma map_Z_A_eq_of_obsLaw_eq {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hobs : obsLaw M₁ = obsLaw M₂) (b : ℕ) :
    M₁.P.map (fun ω ↦ (M₁.Z b ω, M₁.A b ω)) = M₂.P.map (fun ω ↦ (M₂.Z b ω, M₂.A b ω)) :=
  map_obs_proj hobs (fun p ↦ (p.1 b, p.2.1 b)) (((measurable_pi_apply b).comp measurable_fst).prodMk
    ((measurable_pi_apply b).comp (measurable_fst.comp measurable_snd)))

lemma map_Z_A_Z_succ_eq_of_obsLaw_eq {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hobs : obsLaw M₁ = obsLaw M₂) (b : ℕ) :
    M₁.P.map (fun ω ↦ ((M₁.Z b ω, M₁.A b ω), M₁.Z (b + 1) ω)) =
      M₂.P.map (fun ω ↦ ((M₂.Z b ω, M₂.A b ω), M₂.Z (b + 1) ω)) :=
  map_obs_proj hobs (fun p ↦ ((p.1 b, p.2.1 b), p.1 (b + 1)))
    ((((measurable_pi_apply b).comp measurable_fst).prodMk
      ((measurable_pi_apply b).comp (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_pi_apply (b + 1)).comp measurable_fst))

/-- Equal observational laws pin down each stage propensity kernel `P.map (Z b)`-a.e. -/
theorem propensity_ae_eq_of_obsLaw_eq {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hobs : obsLaw M₁ = obsLaw M₂) (b : ℕ) :
    M₁.propensity b =ᵐ[M₁.P.map (M₁.Z b)] M₂.propensity b := by
  have hcomp : M₁.P.map (M₁.Z b) ⊗ₘ M₁.propensity b = M₁.P.map (M₁.Z b) ⊗ₘ M₂.propensity b := by
    rw [← M₁.propensity_pair_disintegration b, map_Z_A_eq_of_obsLaw_eq hobs b,
      M₂.propensity_pair_disintegration b, map_Z_eq_of_obsLaw_eq hobs b]
  exact Kernel.ae_eq_of_compProd_eq hcomp

lemma map_obsEndKey_eq_of_obsLaw_eq {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hobs : obsLaw M₁ = obsLaw M₂) (L : ℕ) :
    M₁.P.map (obsEndKey M₁ L) = M₂.P.map (obsEndKey M₂ L) :=
  map_obs_proj hobs (fun p ↦ (p.1 L, (fun k : Fin L ↦ p.2.1 k.1), p.1 0))
    (((measurable_pi_apply L).comp measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun k : Fin L ↦
        (measurable_pi_apply k.1).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply 0).comp measurable_fst)))

private lemma setIntegral_obsOutcomeReg_eq (M : LongitudinalCausalModel S 𝒳) (L : ℕ)
    {B : Set ((LowerSet S × 𝒳) × (Fin L → Option S) × (LowerSet S × 𝒳))} (hB : MeasurableSet B) :
    ∫ y in B, obsOutcomeReg M L y ∂(M.P.map (obsEndKey M L)) =
      ∫ q in B ×ˢ Set.univ, q.2 ∂(M.P.map (fun ω ↦ (obsEndKey M L ω, M.R_obs L ω))) := by
  rw [setIntegral_map hB (obsOutcomeReg_stronglyMeasurable M L).aestronglyMeasurable
    (M.measurable_obsEndKey L).aemeasurable]
  have h1 : ∫ ω in obsEndKey M L ⁻¹' B, obsOutcomeReg M L (obsEndKey M L ω) ∂M.P =
      ∫ ω in obsEndKey M L ⁻¹' B, M.R_obs L ω ∂M.P := by
    have hcomp := obsOutcomeReg_comp_eq_condExp M L
    calc ∫ ω in obsEndKey M L ⁻¹' B, obsOutcomeReg M L (obsEndKey M L ω) ∂M.P
        = ∫ ω in obsEndKey M L ⁻¹' B,
            M.P[M.R_obs L | MeasurableSpace.comap (obsEndKey M L) inferInstance] ω ∂M.P := by
            simp_rw [show ∀ ω, obsOutcomeReg M L (obsEndKey M L ω) = _ from fun ω ↦
              congrFun hcomp ω]
      _ = ∫ ω in obsEndKey M L ⁻¹' B, M.R_obs L ω ∂M.P :=
            setIntegral_condExp (M.measurable_obsEndKey L).comap_le (M.integrable_R_obs L)
              ⟨B, hB, rfl⟩
  rw [h1, setIntegral_map (hB.prod MeasurableSet.univ) measurable_snd.aestronglyMeasurable
    ((M.measurable_obsEndKey L).prodMk (M.measurable_R_obs L)).aemeasurable]
  simp only [Set.prod_univ, Set.preimage_preimage]

/-- Equal observational laws pin down `obsOutcomeReg` a.e. under `P.map (obsEndKey M L)`. -/
theorem obsOutcomeReg_ae_eq_of_obsLaw_eq {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hobs : obsLaw M₁ = obsLaw M₂) (L : ℕ) :
    obsOutcomeReg M₁ L =ᵐ[M₁.P.map (obsEndKey M₁ L)] obsOutcomeReg M₂ L := by
  have hlaw := map_obsEndKey_eq_of_obsLaw_eq hobs L
  have hjoint : M₁.P.map (fun ω ↦ (obsEndKey M₁ L ω, M₁.R_obs L ω)) =
      M₂.P.map (fun ω ↦ (obsEndKey M₂ L ω, M₂.R_obs L ω)) :=
    map_obs_proj hobs (fun p ↦ ((p.1 L, (fun k : Fin L ↦ p.2.1 k.1), p.1 0), p.2.2 L))
      ((((measurable_pi_apply L).comp measurable_fst).prodMk
        ((measurable_pi_iff.mpr fun k : Fin L ↦
          (measurable_pi_apply k.1).comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply 0).comp measurable_fst))).prodMk
        ((measurable_pi_apply L).comp (measurable_snd.comp measurable_snd)))
  have hint₂ : Integrable (obsOutcomeReg M₂ L) (M₁.P.map (obsEndKey M₁ L)) := by
    rw [hlaw]; exact obsOutcomeReg_integrable_map M₂ L
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (obsOutcomeReg_integrable_map M₁ L) hint₂ fun B hB _ ↦ ?_
  rw [setIntegral_obsOutcomeReg_eq M₁ L hB, hlaw, setIntegral_obsOutcomeReg_eq M₂ L hB, hjoint]

/-- Equal observational laws equate the composition-products with `stepKernel`. -/
theorem compProd_stepKernel_eq_of_obsLaw_eq {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hobs : obsLaw M₁ = obsLaw M₂) (b : ℕ) :
    M₁.P.map (fun ω ↦ (M₁.Z b ω, M₁.A b ω)) ⊗ₘ stepKernel (M₁.transKernel b) (M₁.idleKernel b) =
      M₁.P.map (fun ω ↦ (M₁.Z b ω, M₁.A b ω)) ⊗ₘ
        stepKernel (M₂.transKernel b) (M₂.idleKernel b) := by
  rw [← M₁.trans_pair_disintegration b, map_Z_A_Z_succ_eq_of_obsLaw_eq hobs b,
    M₂.trans_pair_disintegration b, map_Z_A_eq_of_obsLaw_eq hobs b]

/-- When `𝒳` is countably generated, equal observational laws pin down `stepKernel` a.e. -/
theorem stepKernel_ae_eq_of_obsLaw_eq [MeasurableSpace.CountablyGenerated 𝒳]
    {M₁ M₂ : LongitudinalCausalModel S 𝒳} (hobs : obsLaw M₁ = obsLaw M₂) (b : ℕ) :
    stepKernel (M₁.transKernel b) (M₁.idleKernel b) =ᵐ[M₁.P.map (fun ω ↦ (M₁.Z b ω, M₁.A b ω))]
      stepKernel (M₂.transKernel b) (M₂.idleKernel b) :=
  Kernel.ae_eq_of_compProd_eq (compProd_stepKernel_eq_of_obsLaw_eq hobs b)

end ObservationalIdentification

end Papers.arxiv_2604_26472
