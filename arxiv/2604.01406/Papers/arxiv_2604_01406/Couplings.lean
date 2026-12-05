module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daran Xu, Amirhossein Taghvaei, "Causal
   Optimal Coupling for Gaussian Input-Output Distributional Data", arXiv:2604.01406 (v1),
   https://arxiv.org/abs/2604.01406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.ConditionalExpectation
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.Probability.Independence.Conditional

/-!
# Causal Couplings and Schrödinger Bridge Reformulation

Formalization of the discrete-time path-space setup, causal coupling constraints, and the
equivalence between the causal Schrödinger bridge problem and entropic causal optimal transport
(ECOT) from Section 1 and Section 3 (Sinkhorn projection constraint sets) of Daran Xu and
Amirhossein Taghvaei, *Causal Optimal Coupling for Gaussian Input-Output Distributional Data*
(arXiv:2604.01406v1).

## Main definitions

* `Papers.«arxiv-2604.01406».PathSpace`, `Papers.«arxiv-2604.01406».JointPathSpace`: discrete-time
  trajectory spaces $\mathbb{R}^T$ and $\mathbb{R}^T \times \mathbb{R}^T$.
* `Papers.«arxiv-2604.01406».prefixVec`, `Papers.«arxiv-2604.01406».suffixVec`,
  `Papers.«arxiv-2604.01406».coordAt`: prefix, suffix, and single-time coordinate projections.
* `Papers.«arxiv-2604.01406».couplings`, `Papers.«arxiv-2604.01406».leftCouplings`,
  `Papers.«arxiv-2604.01406».rightCouplings`: coupling sets $\Pi(\mu,\nu)$, $\Pi(\mu,*)$, and
  $\Pi(*,\nu)$.
* `Papers.«arxiv-2604.01406».IsCausalCoupling`, `Papers.«arxiv-2604.01406».causalCouplings`,
  `Papers.«arxiv-2604.01406».causalLeftCouplings`: the causality constraint
  $(Y_1,\dots,Y_t) \perp (U_{t+1},\dots,U_T) \mid (U_1,\dots,U_t)$ and causal coupling sets
  $\Pi_c(\mu,\nu)$ and $\Pi_c(\mu,*)$.

## Main statements

* `Papers.«arxiv-2604.01406».isCausalCoupling_iff_step`: equivalence between causality on full
  future trajectories and the one-step conditional independence
  $Y_{1:t} \perp U_{t+1} \mid U_{1:t}$ at every time step.
* `Papers.«arxiv-2604.01406».condExp_indicator_futureU_eq_of_isCausalCoupling`: conditional
  expectation of any input-measurable indicator given $(U_{1:t}, Y_{1:t})$ collapses to
  conditioning on $U_{1:t}$.
* `Papers.«arxiv-2604.01406».klDiv_eq_integral_llr_add_klDiv_prod` and
  `Papers.«arxiv-2604.01406».isMinOn_klDiv_iff_isMinOn_cost_add_klDiv`: KL divergence
  decomposition and equivalence of the causal Schrödinger bridge problem with the ECOT problem.

All results are proved under standard Lean axioms.

## Source correspondence

* Section 1 (`eq:causal-constraint`, `problem: SB`, `eq:problem-formulation-2`): causal couplings
  and the Schrödinger bridge to ECOT reformulation.
* Section 3 (`eqn: odd sinkhorn`, `eqn: even sinkhorn`): half-marginal constraint sets
  $\Pi_c(\mu,*)$ and $\Pi(*,\nu)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Papers.arxiv_2604_01406

/-! ### Path spaces and temporal projections -/

/-- Discrete-time trajectory space $\mathbb{R}^T$ with the Euclidean Borel $\sigma$-algebra. -/
abbrev PathSpace (T : ℕ) := EuclideanSpace ℝ (Fin T)

/-- Joint input-output trajectory space $\mathbb{R}^T \times \mathbb{R}^T$. -/
abbrev JointPathSpace (T : ℕ) := PathSpace T × PathSpace T

/-- Projection onto the first `k` coordinates `(x 0, ..., x (k - 1))` of `x : PathSpace T`. -/
def prefixVec {T : ℕ} (k : ℕ) (hk : k ≤ T) (x : PathSpace T) : PathSpace k :=
  WithLp.toLp 2 (fun i : Fin k ↦ x (Fin.castLE hk i))

/-- Defining equation for `prefixVec`. -/
theorem prefixVec_def {T : ℕ} (k : ℕ) (hk : k ≤ T) (x : PathSpace T) :
    prefixVec k hk x = WithLp.toLp 2 (fun i : Fin k ↦ x (Fin.castLE hk i)) := rfl

/-- Coordinate evaluation of `prefixVec`. -/
@[simp, grind =]
theorem prefixVec_apply {T k : ℕ} (hk : k ≤ T) (x : PathSpace T) (i : Fin k) :
    prefixVec k hk x i = x (Fin.castLE hk i) := rfl

/-- Restricting `prefixVec k hk x` to a shorter prefix `j ≤ k` agrees with `prefixVec j`. -/
@[simp, grind =]
theorem prefixVec_prefixVec {T j k : ℕ} (hjk : j ≤ k) (hk : k ≤ T) (x : PathSpace T) :
    prefixVec j hjk (prefixVec k hk x) = prefixVec j (hjk.trans hk) x := by
  ext i; rfl

/-- `prefixVec k hk` is measurable. -/
@[fun_prop]
theorem measurable_prefixVec {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    Measurable (prefixVec (T := T) k hk) :=
  (WithLp.measurable_toLp 2 _).comp <| Measurable.of_eval fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin T ↦ ℝ) (Fin.castLE hk i)).measurable

/-- Projection onto the suffix coordinates `(x k, ..., x (T - 1))` of `x : PathSpace T`. -/
def suffixVec {T : ℕ} (k : ℕ) (hk : k ≤ T) (x : PathSpace T) : PathSpace (T - k) :=
  WithLp.toLp 2 (fun i : Fin (T - k) ↦ x ⟨k + i.val, by omega⟩)

/-- Defining equation for `suffixVec`. -/
theorem suffixVec_def {T : ℕ} (k : ℕ) (hk : k ≤ T) (x : PathSpace T) :
    suffixVec k hk x = WithLp.toLp 2 (fun i : Fin (T - k) ↦ x ⟨k + i.val, by omega⟩) := rfl

/-- Coordinate evaluation of `suffixVec`. -/
@[simp, grind =]
theorem suffixVec_apply {T k : ℕ} (hk : k ≤ T) (x : PathSpace T) (i : Fin (T - k)) :
    suffixVec k hk x i = x ⟨k + i.val, by omega⟩ := rfl

/-- `suffixVec k hk` is measurable. -/
@[fun_prop]
theorem measurable_suffixVec {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    Measurable (suffixVec (T := T) k hk) :=
  (WithLp.measurable_toLp 2 _).comp <| Measurable.of_eval fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin T ↦ ℝ) ⟨k + i.val, by omega⟩).measurable

/-- Evaluation of a trajectory `x : PathSpace T` at time step `t : Fin T`. -/
def coordAt {T : ℕ} (t : Fin T) (x : PathSpace T) : ℝ := x t

/-- Defining equation for `coordAt`. -/
theorem coordAt_def {T : ℕ} (t : Fin T) (x : PathSpace T) : coordAt t x = x t := rfl

/-- Evaluation lemma for `coordAt`. -/
@[simp, grind =]
theorem coordAt_apply {T : ℕ} (t : Fin T) (x : PathSpace T) : coordAt t x = x t := rfl

/-- `coordAt t` is measurable. -/
@[fun_prop]
theorem measurable_coordAt {T : ℕ} (t : Fin T) : Measurable (coordAt t) :=
  (PiLp.continuous_apply 2 (fun _ : Fin T ↦ ℝ) t).measurable

/-! ### Coupling sets -/

/-- Set $\Pi(\mu, \nu)$ of probability couplings with first marginal `μ` and second marginal `ν`. -/
def couplings {T : ℕ} (μ ν : Measure (PathSpace T)) : Set (Measure (JointPathSpace T)) :=
  { π | IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν }

/-- Defining equation for `couplings`. -/
theorem couplings_def {T : ℕ} (μ ν : Measure (PathSpace T)) :
    couplings μ ν = { π | IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν } := rfl

/-- Membership characterization for `couplings`. -/
@[simp, grind =]
theorem mem_couplings_iff {T : ℕ} {μ ν : Measure (PathSpace T)}
    {π : Measure (JointPathSpace T)} :
    π ∈ couplings μ ν ↔ IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν := Iff.rfl

/-- Set $\Pi(\mu, *)$ of probability measures with first marginal `μ`. -/
def leftCouplings {T : ℕ} (μ : Measure (PathSpace T)) : Set (Measure (JointPathSpace T)) :=
  { π | IsProbabilityMeasure π ∧ π.fst = μ }

/-- Defining equation for `leftCouplings`. -/
theorem leftCouplings_def {T : ℕ} (μ : Measure (PathSpace T)) :
    leftCouplings μ = { π | IsProbabilityMeasure π ∧ π.fst = μ } := rfl

/-- Membership characterization for `leftCouplings`. -/
@[simp, grind =]
theorem mem_leftCouplings_iff {T : ℕ} {μ : Measure (PathSpace T)}
    {π : Measure (JointPathSpace T)} :
    π ∈ leftCouplings μ ↔ IsProbabilityMeasure π ∧ π.fst = μ := Iff.rfl

/-- Set $\Pi(*, \nu)$ of probability measures with second marginal `ν`. -/
def rightCouplings {T : ℕ} (ν : Measure (PathSpace T)) : Set (Measure (JointPathSpace T)) :=
  { π | IsProbabilityMeasure π ∧ π.snd = ν }

/-- Defining equation for `rightCouplings`. -/
theorem rightCouplings_def {T : ℕ} (ν : Measure (PathSpace T)) :
    rightCouplings ν = { π | IsProbabilityMeasure π ∧ π.snd = ν } := rfl

/-- Membership characterization for `rightCouplings`. -/
@[simp, grind =]
theorem mem_rightCouplings_iff {T : ℕ} {ν : Measure (PathSpace T)}
    {π : Measure (JointPathSpace T)} :
    π ∈ rightCouplings ν ↔ IsProbabilityMeasure π ∧ π.snd = ν := Iff.rfl

/-- Every coupling in $\Pi(\mu,\nu)$ lies in $\Pi(\mu,*)$. -/
theorem couplings_subset_leftCouplings {T : ℕ} (μ ν : Measure (PathSpace T)) :
    couplings μ ν ⊆ leftCouplings μ := fun _ h ↦ ⟨h.1, h.2.1⟩

/-- Every coupling in $\Pi(\mu,\nu)$ lies in $\Pi(*,\nu)$. -/
theorem couplings_subset_rightCouplings {T : ℕ} (μ ν : Measure (PathSpace T)) :
    couplings μ ν ⊆ rightCouplings ν := fun _ h ↦ ⟨h.1, h.2.2⟩

/-- Product coupling $\mu \otimes \nu$ belongs to $\Pi(\mu,\nu)$ for probability marginals. -/
theorem prod_mem_couplings {T : ℕ} (μ ν : Measure (PathSpace T))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.prod ν ∈ couplings μ ν :=
  ⟨inferInstance, Measure.fst_prod, Measure.snd_prod⟩

/-! ### Causality constraint and causal couplings -/

/-- A probability measure `π` on `JointPathSpace T` is causal if for every cutoff `k ≤ T`,
past outputs $Y_{1:k}$ are conditionally independent of future inputs $U_{k+1:T}$ given
$U_{1:k}$. -/
def IsCausalCoupling {T : ℕ} (π : Measure (JointPathSpace T)) : Prop :=
  ∃ hπ : IsProbabilityMeasure π,
    have := hπ
    ∀ (k : ℕ) (hk : k ≤ T),
      CondIndepFun
        (MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1) inferInstance)
        ((measurable_prefixVec k hk).comp measurable_fst).comap_le
        (fun z : JointPathSpace T ↦ prefixVec k hk z.2)
        (fun z : JointPathSpace T ↦ suffixVec k hk z.1) π

/-- Defining equation for `IsCausalCoupling`. -/
theorem isCausalCoupling_def {T : ℕ} (π : Measure (JointPathSpace T)) :
    IsCausalCoupling π =
      (∃ hπ : IsProbabilityMeasure π,
        have := hπ
        ∀ (k : ℕ) (hk : k ≤ T),
          CondIndepFun
            (MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1)
              inferInstance)
            ((measurable_prefixVec k hk).comp measurable_fst).comap_le
            (fun z : JointPathSpace T ↦ prefixVec k hk z.2)
            (fun z : JointPathSpace T ↦ suffixVec k hk z.1) π) := rfl

/-- Every causal coupling is a probability measure. -/
theorem IsCausalCoupling.isProbabilityMeasure {T : ℕ} {π : Measure (JointPathSpace T)}
    (h : IsCausalCoupling π) : IsProbabilityMeasure π := h.1

/-- Unfolding of `IsCausalCoupling` when `IsProbabilityMeasure π` is already in context. -/
theorem isCausalCoupling_iff {T : ℕ} (π : Measure (JointPathSpace T)) [IsProbabilityMeasure π] :
    IsCausalCoupling π ↔
      ∀ (k : ℕ) (hk : k ≤ T),
        CondIndepFun
          (MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1) inferInstance)
          ((measurable_prefixVec k hk).comp measurable_fst).comap_le
          (fun z : JointPathSpace T ↦ prefixVec k hk z.2)
          (fun z : JointPathSpace T ↦ suffixVec k hk z.1) π :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Set $\Pi_c(\mu, \nu)$ of causal couplings with marginals `μ` and `ν`. -/
def causalCouplings {T : ℕ} (μ ν : Measure (PathSpace T)) : Set (Measure (JointPathSpace T)) :=
  { π | π ∈ couplings μ ν ∧ IsCausalCoupling π }

/-- Defining equation for `causalCouplings`. -/
theorem causalCouplings_def {T : ℕ} (μ ν : Measure (PathSpace T)) :
    causalCouplings μ ν = { π | π ∈ couplings μ ν ∧ IsCausalCoupling π } := rfl

/-- Membership characterization for `causalCouplings`. -/
@[simp, grind =]
theorem mem_causalCouplings_iff {T : ℕ} {μ ν : Measure (PathSpace T)}
    {π : Measure (JointPathSpace T)} :
    π ∈ causalCouplings μ ν ↔ π ∈ couplings μ ν ∧ IsCausalCoupling π := Iff.rfl

/-- Set $\Pi_c(\mu, *)$ of causal couplings with first marginal `μ`. -/
def causalLeftCouplings {T : ℕ} (μ : Measure (PathSpace T)) : Set (Measure (JointPathSpace T)) :=
  { π | π ∈ leftCouplings μ ∧ IsCausalCoupling π }

/-- Defining equation for `causalLeftCouplings`. -/
theorem causalLeftCouplings_def {T : ℕ} (μ : Measure (PathSpace T)) :
    causalLeftCouplings μ = { π | π ∈ leftCouplings μ ∧ IsCausalCoupling π } := rfl

/-- Membership characterization for `causalLeftCouplings`. -/
@[simp, grind =]
theorem mem_causalLeftCouplings_iff {T : ℕ} {μ : Measure (PathSpace T)}
    {π : Measure (JointPathSpace T)} :
    π ∈ causalLeftCouplings μ ↔ π ∈ leftCouplings μ ∧ IsCausalCoupling π := Iff.rfl

/-- Causal couplings $\Pi_c(\mu,\nu)$ form a subset of $\Pi(\mu,\nu)$. -/
theorem causalCouplings_subset_couplings {T : ℕ} (μ ν : Measure (PathSpace T)) :
    causalCouplings μ ν ⊆ couplings μ ν := fun _ h ↦ h.1

/-- Causal couplings $\Pi_c(\mu,\nu)$ form a subset of $\Pi_c(\mu,*)$. -/
theorem causalCouplings_subset_causalLeftCouplings {T : ℕ} (μ ν : Measure (PathSpace T)) :
    causalCouplings μ ν ⊆ causalLeftCouplings μ := fun _ h ↦ ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

/-- The product measure $\mu \otimes \nu$ is a causal coupling. -/
theorem isCausalCoupling_prod {T : ℕ} (μ ν : Measure (PathSpace T))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCausalCoupling (μ.prod ν) := by
  rw [isCausalCoupling_iff]
  intro k hk
  let π : Measure (JointPathSpace T) := μ.prod ν
  let mU : MeasurableSpace (JointPathSpace T) :=
    MeasurableSpace.comap (Prod.fst : JointPathSpace T → PathSpace T) inferInstance
  let mY : MeasurableSpace (JointPathSpace T) :=
    MeasurableSpace.comap (Prod.snd : JointPathSpace T → PathSpace T) inferInstance
  let mYk : MeasurableSpace (JointPathSpace T) :=
    MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.2) inferInstance
  let mUk : MeasurableSpace (JointPathSpace T) :=
    MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1) inferInstance
  let mUkT : MeasurableSpace (JointPathSpace T) :=
    MeasurableSpace.comap (fun z : JointPathSpace T ↦ suffixVec k hk z.1) inferInstance
  have hmYk_le : mYk ≤ mY := by
    change MeasurableSpace.comap (prefixVec k hk ∘ Prod.snd) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_prefixVec k hk).comap_le
  have hmUk_le : mUk ≤ mU := by
    change MeasurableSpace.comap (prefixVec k hk ∘ Prod.fst) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_prefixVec k hk).comap_le
  have hmUkT_le : mUkT ≤ mU := by
    change MeasurableSpace.comap (suffixVec k hk ∘ Prod.fst) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_suffixVec k hk).comap_le
  have hindep_fst_snd : Indep mU mY π := by
    rw [← IndepFun_iff_Indep,
      indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [π]
  have hindep_sup : Indep mYk (mUkT ⊔ mUk) π :=
    indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hindep_fst_snd.symm (sup_le hmUkT_le hmUk_le)) hmYk_le
  have hindep_uk : Indep mYk mUk π :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right hindep_fst_snd.symm hmUk_le) hmYk_le
  rw [condIndepFun_iff_condIndep]
  refine CondIndep.symm ?_
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
    (hmUkT_le.trans measurable_fst.comap_le) (hmUk_le.trans measurable_fst.comap_le)
    (hmYk_le.trans measurable_snd.comap_le) fun H hH ↦ ?_
  have hsm : StronglyMeasurable[mYk] (H.indicator fun _ ↦ (1 : ℝ)) :=
    (stronglyMeasurable_const (b := (1 : ℝ))).indicator hH
  have h1 := condExp_indep_eq (hmYk_le.trans measurable_snd.comap_le)
    (sup_le (hmUkT_le.trans measurable_fst.comap_le) (hmUk_le.trans measurable_fst.comap_le))
    hsm hindep_sup
  have h2 := condExp_indep_eq (hmYk_le.trans measurable_snd.comap_le)
    (hmUk_le.trans measurable_fst.comap_le) hsm hindep_uk
  exact h1.trans h2.symm

/-- The product measure $\mu \otimes \nu$ belongs to $\Pi_c(\mu,\nu)$. -/
theorem prod_mem_causalCouplings {T : ℕ} (μ ν : Measure (PathSpace T))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.prod ν ∈ causalCouplings μ ν :=
  ⟨prod_mem_couplings μ ν, isCausalCoupling_prod μ ν⟩

/-! ### σ-algebra helpers and one-step characterization -/

private lemma comap_prodMk_eq_sup {Ω α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : Ω → α) (g : Ω → β) :
    MeasurableSpace.comap (fun ω ↦ (f ω, g ω)) inferInstance =
      MeasurableSpace.comap f inferInstance ⊔ MeasurableSpace.comap g inferInstance := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · let _ : MeasurableSpace Ω :=
      MeasurableSpace.comap f inferInstance ⊔ MeasurableSpace.comap g inferInstance
    exact ((comap_measurable f).mono le_sup_left le_rfl |>.prodMk
      ((comap_measurable g).mono le_sup_right le_rfl)).comap_le
  · change MeasurableSpace.comap (Prod.fst ∘ fun ω ↦ (f ω, g ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  · change MeasurableSpace.comap (Prod.snd ∘ fun ω ↦ (f ω, g ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le

private abbrev uCoordSigma {T : ℕ} (j : Fin T) : MeasurableSpace (JointPathSpace T) :=
  MeasurableSpace.comap (fun z : JointPathSpace T ↦ z.1 j) inferInstance

private lemma uCoordSigma_le {T : ℕ} (j : Fin T) :
    uCoordSigma j ≤ (inferInstance : MeasurableSpace (JointPathSpace T)) :=
  ((measurable_coordAt j).comp measurable_fst).comap_le

private lemma comap_prefixVec_fst_eq_iSup {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1) inferInstance =
      ⨆ (j : Fin T) (_ : j.val < k), uCoordSigma j := by
  refine le_antisymm ?_ (iSup₂_le fun j hj ↦ ?_)
  · let _ : MeasurableSpace (JointPathSpace T) := ⨆ (j : Fin T) (_ : j.val < k), uCoordSigma j
    have hcoord : ∀ i : Fin k, Measurable (fun z : JointPathSpace T ↦ z.1 (Fin.castLE hk i)) :=
      fun i ↦ (comap_measurable (fun z : JointPathSpace T ↦ z.1 (Fin.castLE hk i))).mono
        ((le_iSup (fun _ : (Fin.castLE hk i).val < k ↦ uCoordSigma (Fin.castLE hk i)) i.isLt).trans
          (le_iSup (fun j : Fin T ↦ ⨆ (_ : j.val < k), uCoordSigma j) (Fin.castLE hk i))) le_rfl
    exact ((WithLp.measurable_toLp 2 (Fin k → ℝ)).comp (Measurable.of_eval hcoord)).comap_le
  · have hcomp : (fun z : JointPathSpace T ↦ z.1 j) =
        coordAt (T := k) ⟨j.val, hj⟩ ∘ (fun z : JointPathSpace T ↦ prefixVec k hk z.1) := rfl
    rw [uCoordSigma, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_coordAt ⟨j.val, hj⟩).comap_le

private lemma comap_suffixVec_fst_eq_iSup {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    MeasurableSpace.comap (fun z : JointPathSpace T ↦ suffixVec k hk z.1) inferInstance =
      ⨆ (j : Fin T) (_ : k ≤ j.val), uCoordSigma j := by
  refine le_antisymm ?_ (iSup₂_le fun j hj ↦ ?_)
  · let _ : MeasurableSpace (JointPathSpace T) := ⨆ (j : Fin T) (_ : k ≤ j.val), uCoordSigma j
    have hcoord : ∀ i : Fin (T - k),
        Measurable (fun z : JointPathSpace T ↦ z.1 ⟨k + i.val, by omega⟩) := fun i ↦
      (comap_measurable (fun z : JointPathSpace T ↦ z.1 ⟨k + i.val, by omega⟩)).mono
        ((le_iSup (fun _ : k ≤ (⟨k + i.val, by omega⟩ : Fin T).val ↦
          uCoordSigma ⟨k + i.val, by omega⟩) (Nat.le_add_right k i.val)).trans
          (le_iSup (fun j : Fin T ↦ ⨆ (_ : k ≤ j.val), uCoordSigma j)
            (⟨k + i.val, by omega⟩ : Fin T))) le_rfl
    exact ((WithLp.measurable_toLp 2 (Fin (T - k) → ℝ)).comp (Measurable.of_eval hcoord)).comap_le
  · have hcomp : (fun z : JointPathSpace T ↦ z.1 j) =
        coordAt (T := T - k) ⟨j.val - k, by omega⟩ ∘
          (fun z : JointPathSpace T ↦ suffixVec k hk z.1) := by
      funext z
      simp only [Function.comp_apply, coordAt_apply, suffixVec_apply]
      exact congrArg z.1 (Fin.ext (Nat.add_sub_cancel' hj)).symm
    rw [uCoordSigma, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_coordAt ⟨j.val - k, by omega⟩).comap_le

private lemma comap_fst_eq_suffix_sup_prefix {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    MeasurableSpace.comap (Prod.fst : JointPathSpace T → PathSpace T) inferInstance =
      MeasurableSpace.comap (fun z : JointPathSpace T ↦ suffixVec k hk z.1) inferInstance ⊔
        MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1) inferInstance := by
  rw [comap_suffixVec_fst_eq_iSup, comap_prefixVec_fst_eq_iSup]
  refine le_antisymm ?_ (sup_le (iSup₂_le fun j _ ↦ ?_) (iSup₂_le fun j _ ↦ ?_))
  · let _ : MeasurableSpace (JointPathSpace T) :=
      (⨆ (j : Fin T) (_ : k ≤ j.val), uCoordSigma j) ⊔
        (⨆ (j : Fin T) (_ : j.val < k), uCoordSigma j)
    have hcoord : ∀ j : Fin T, Measurable (fun z : JointPathSpace T ↦ z.1 j) := fun j ↦ by
      by_cases hj : j.val < k
      · exact (comap_measurable (fun z : JointPathSpace T ↦ z.1 j)).mono
          (le_sup_of_le_right ((le_iSup (fun _ : j.val < k ↦ uCoordSigma j) hj).trans
            (le_iSup (fun j : Fin T ↦ ⨆ (_ : j.val < k), uCoordSigma j) j))) le_rfl
      · exact (comap_measurable (fun z : JointPathSpace T ↦ z.1 j)).mono
          (le_sup_of_le_left ((le_iSup (fun _ : k ≤ j.val ↦ uCoordSigma j) (not_lt.1 hj)).trans
            (le_iSup (fun j : Fin T ↦ ⨆ (_ : k ≤ j.val), uCoordSigma j) j))) le_rfl
    exact ((WithLp.measurable_toLp 2 (Fin T → ℝ)).comp (Measurable.of_eval hcoord)).comap_le
  · change MeasurableSpace.comap (coordAt j ∘ Prod.fst) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_coordAt j).comap_le
  · change MeasurableSpace.comap (coordAt j ∘ Prod.fst) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_coordAt j).comap_le

private abbrev yPrefixSigma {T : ℕ} (k : ℕ) (hk : k ≤ T) : MeasurableSpace (JointPathSpace T) :=
  MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.2) inferInstance

private lemma yPrefixSigma_le {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    yPrefixSigma k hk ≤ (inferInstance : MeasurableSpace (JointPathSpace T)) :=
  ((measurable_prefixVec k hk).comp measurable_snd).comap_le

private abbrev uInterval {T : ℕ} (k m : ℕ) : MeasurableSpace (JointPathSpace T) :=
  ⨆ (j : Fin T) (_ : k ≤ j.val ∧ j.val < m), uCoordSigma j

private lemma uInterval_le {T : ℕ} (k m : ℕ) :
    uInterval k m ≤ (inferInstance : MeasurableSpace (JointPathSpace T)) :=
  iSup₂_le fun j _ ↦ uCoordSigma_le j

/-- **One-step conditional independence characterization of causal couplings.**
A probability measure `π` on `JointPathSpace T` satisfies `IsCausalCoupling π` if and only if
at every time step `t : Fin T`, past outputs $Y_{1:t}$ are conditionally independent of $U_{t+1}$
given past inputs $U_{1:t}$. -/
theorem isCausalCoupling_iff_step {T : ℕ} (π : Measure (JointPathSpace T))
    [IsProbabilityMeasure π] :
    IsCausalCoupling π ↔
      ∀ (t : Fin T),
        CondIndepFun
          (MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.1)
            inferInstance)
          ((measurable_prefixVec t.val t.isLt.le).comp measurable_fst).comap_le
          (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.2)
          (fun z : JointPathSpace T ↦ z.1 t) π := by
  rw [isCausalCoupling_iff]
  refine ⟨fun h t ↦ ?_, fun h k hk ↦ ?_⟩
  · have hcoord : (fun z : JointPathSpace T ↦ z.1 t) =
        coordAt ⟨0, Nat.sub_pos_of_lt t.isLt⟩ ∘
          (fun z : JointPathSpace T ↦ suffixVec t.val t.isLt.le z.1) := by funext z; simp
    rw [hcoord]
    exact (h t.val t.isLt.le).comp measurable_id (measurable_coordAt _)
  · have h_ind : ∀ m, k ≤ m → m ≤ T →
        CondIndep
          (MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1) inferInstance)
          (yPrefixSigma k hk) (uInterval k m)
          ((measurable_prefixVec k hk).comp measurable_fst).comap_le π := by
      intro m hm_ge hm_le
      induction m, hm_ge using Nat.le_induction with
      | base =>
        have hbot : uInterval (T := T) k k = ⊥ :=
          le_antisymm (iSup₂_le fun _ hj ↦ by omega) bot_le
        rw [hbot]
        exact condIndep_bot_right (yPrefixSigma k hk)
      | succ m hm_ge ih =>
        have hm_lt : m < T := Nat.lt_of_succ_le hm_le
        have ih' := ih hm_lt.le
        let t : Fin T := ⟨m, hm_lt⟩
        have ht_step := h t
        rw [condIndepFun_iff_condIndep] at ht_step
        have hmYk_le_m : yPrefixSigma k hk ≤ yPrefixSigma t.val t.isLt.le := by
          have hcomp : (fun z : JointPathSpace T ↦ prefixVec k hk z.2) =
              prefixVec k hm_ge ∘ (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.2) := by
            funext z; exact (prefixVec_prefixVec hm_ge t.isLt.le z.2).symm
          rw [yPrefixSigma, hcomp, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_prefixVec k hm_ge).comap_le
        have hm_step : CondIndep
            (MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.1)
              inferInstance)
            (yPrefixSigma k hk) (uCoordSigma t)
            ((measurable_prefixVec t.val t.isLt.le).comp measurable_fst).comap_le π :=
          condIndep_of_condIndep_of_le_left ht_step hmYk_le_m
        have h_sup_prefix :
            uInterval k m ⊔
              MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1) inferInstance =
            MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.1)
              inferInstance := by
          rw [comap_prefixVec_fst_eq_iSup k hk, comap_prefixVec_fst_eq_iSup t.val t.isLt.le]
          have ht_val : t.val = m := rfl
          refine le_antisymm
            (sup_le
              (iSup₂_le fun j hj ↦
                le_iSup₂ (f := fun j : Fin T ↦ fun _ : j.val < t.val ↦ uCoordSigma j) j (by omega))
              (iSup₂_le fun j hj ↦
                le_iSup₂ (f := fun j : Fin T ↦ fun _ : j.val < t.val ↦ uCoordSigma j) j (by omega)))
            (iSup₂_le fun j hj ↦ ?_)
          by_cases hjk : j.val < k
          · exact le_sup_of_le_right
              (le_iSup₂ (f := fun j : Fin T ↦ fun _ : j.val < k ↦ uCoordSigma j) j hjk)
          · exact le_sup_of_le_left
              (le_iSup₂ (f := fun j : Fin T ↦ fun _ : k ≤ j.val ∧ j.val < m ↦ uCoordSigma j) j
                ⟨not_lt.1 hjk, by omega⟩)
        have h_succ_eq : uInterval k (m + 1) = uCoordSigma t ⊔ uInterval k m := by
          refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (sup_le ?_ ?_)
          · by_cases hjm : j.val = m
            · have hjt : j = t := Fin.ext hjm
              rw [hjt]
              exact le_sup_left
            · exact le_sup_of_le_right
                (le_iSup₂ (f := fun j : Fin T ↦ fun _ : k ≤ j.val ∧ j.val < m ↦ uCoordSigma j) j
                  ⟨hj.1, by omega⟩)
          · exact le_iSup₂
              (f := fun j : Fin T ↦ fun _ : k ≤ j.val ∧ j.val < m + 1 ↦ uCoordSigma j) t
              ⟨hm_ge, Nat.lt_succ_self m⟩
          · exact iSup₂_le fun j hj ↦
              le_iSup₂ (f := fun j : Fin T ↦ fun _ : k ≤ j.val ∧ j.val < m + 1 ↦ uCoordSigma j) j
                ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩
        rw [h_succ_eq]
        refine CondIndep.symm <| TauCeti.Probability.condIndep_of_indicator_condExp_eq
          (sup_le (uCoordSigma_le t) (uInterval_le k m))
          ((measurable_prefixVec k hk).comp measurable_fst).comap_le (yPrefixSigma_le k hk)
          fun H hH ↦ ?_
        have hcomap_fst :
            MeasurableSpace.comap (prefixVec k hk ∘ Prod.fst)
              (WithLp.measurableSpace 2 ((i : Fin k) → (fun _ ↦ ℝ) i)) =
            MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1)
              inferInstance := rfl
        rw [hcomap_fst, sup_assoc, h_sup_prefix]
        have hdrop1 :
            π[H.indicator (fun _ ↦ (1 : ℝ)) |
                uCoordSigma t ⊔
                  MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.1)
                    inferInstance] =ᵐ[π]
              π[H.indicator (fun _ ↦ (1 : ℝ)) |
                  MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.1)
                    inferInstance] :=
          TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
            (uCoordSigma_le t) ((measurable_prefixVec t.val t.isLt.le).comp measurable_fst).comap_le
            (yPrefixSigma_le k hk) hm_step.symm hH
        have hdrop2 :
            π[H.indicator (fun _ ↦ (1 : ℝ)) |
                MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.1)
                  inferInstance] =ᵐ[π]
              π[H.indicator (fun _ ↦ (1 : ℝ)) |
                  MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1)
                    inferInstance] := by
          rw [← h_sup_prefix]
          exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
            (uInterval_le k m) ((measurable_prefixVec k hk).comp measurable_fst).comap_le
            (yPrefixSigma_le k hk) ih'.symm hH
        exact hdrop1.trans hdrop2
    have hT := h_ind T hk le_rfl
    have huT : uInterval k T =
        MeasurableSpace.comap (fun z : JointPathSpace T ↦ suffixVec k hk z.1) inferInstance := by
      rw [comap_suffixVec_fst_eq_iSup k hk]
      exact le_antisymm
        (iSup₂_le fun j hj ↦
          le_iSup₂ (f := fun j : Fin T ↦ fun _ : k ≤ j.val ↦ uCoordSigma j) j hj.1)
        (iSup₂_le fun j hj ↦
          le_iSup₂ (f := fun j : Fin T ↦ fun _ : k ≤ j.val ∧ j.val < T ↦ uCoordSigma j) j
            ⟨hj, j.isLt⟩)
    rw [huT] at hT
    exact (condIndepFun_iff_condIndep _ _ _ _ _).2 hT

/-- Under a causal coupling `π`, for every cutoff `k ≤ T`, past outputs $Y_{1:k}$ are
conditionally independent of the full input path $U_{1:T}$ given $U_{1:k}$. -/
theorem condIndep_prefixY_fst_of_isCausalCoupling {T : ℕ} {π : Measure (JointPathSpace T)}
    (hπ : IsCausalCoupling π) (k : ℕ) (hk : k ≤ T) :
    have := hπ.isProbabilityMeasure
    CondIndep
      (MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1) inferInstance)
      (MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.2) inferInstance)
      (MeasurableSpace.comap (Prod.fst : JointPathSpace T → PathSpace T) inferInstance)
      ((measurable_prefixVec k hk).comp measurable_fst).comap_le π := by
  have := hπ.isProbabilityMeasure
  have hcaus := (condIndepFun_iff_condIndep _ _ _ _ _).1 (((isCausalCoupling_iff π).1 hπ) k hk)
  refine CondIndep.symm <| TauCeti.Probability.condIndep_of_indicator_condExp_eq
    measurable_fst.comap_le ((measurable_prefixVec k hk).comp measurable_fst).comap_le
    ((measurable_prefixVec k hk).comp measurable_snd).comap_le fun F hF ↦ ?_
  rw [comap_fst_eq_suffix_sup_prefix k hk, sup_assoc,
    show MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1) inferInstance ⊔
        MeasurableSpace.comap (prefixVec k hk ∘ Prod.fst) inferInstance =
      MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1) inferInstance from
      sup_idem _]
  exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
    ((measurable_suffixVec k hk).comp measurable_fst).comap_le
    ((measurable_prefixVec k hk).comp measurable_fst).comap_le
    ((measurable_prefixVec k hk).comp measurable_snd).comap_le hcaus.symm hF

/-- **Markov-drop property for causal couplings.** Conditioning any input-measurable indicator
(including any `σ(U_{1:t})`-measurable indicator) on `σ(U_{1:k}, Y_{1:k})` collapses almost
everywhere to conditioning on `σ(U_{1:k})`. -/
theorem condExp_indicator_futureU_eq_of_isCausalCoupling {T : ℕ}
    {π : Measure (JointPathSpace T)} (hπ : IsCausalCoupling π) (k : ℕ) (hk : k ≤ T)
    {H : Set (JointPathSpace T)}
    (hH : MeasurableSet[MeasurableSpace.comap (Prod.fst : JointPathSpace T → PathSpace T)
      inferInstance] H) :
    π[H.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun z : JointPathSpace T ↦ (prefixVec k hk z.1, prefixVec k hk z.2))
          inferInstance]
      =ᵐ[π]
    π[H.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun z : JointPathSpace T ↦ prefixVec k hk z.1) inferInstance] := by
  have := hπ.isProbabilityMeasure
  rw [comap_prodMk_eq_sup, sup_comm]
  exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
    ((measurable_prefixVec k hk).comp measurable_snd).comap_le
    ((measurable_prefixVec k hk).comp measurable_fst).comap_le
    measurable_fst.comap_le (condIndep_prefixY_fst_of_isCausalCoupling hπ k hk) hH

/-! ### Schrödinger bridge to ECOT reformulation -/

/-- For any coupling `π ∈ couplings μ ν`, `φ z.1 + ψ z.2` is `π`-integrable when `φ` is
`μ`-integrable and `ψ` is `ν`-integrable. -/
theorem integrable_add_marginal_of_mem_couplings {T : ℕ} {μ ν : Measure (PathSpace T)}
    {π : Measure (JointPathSpace T)} (hπ : π ∈ couplings μ ν) {φ ψ : PathSpace T → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) :
    Integrable (fun z : JointPathSpace T ↦ φ z.1 + ψ z.2) π := by
  have hfst_map : π.map Prod.fst = μ := hπ.2.1
  have hsnd_map : π.map Prod.snd = ν := hπ.2.2
  have hfst : Integrable (fun z : JointPathSpace T ↦ φ z.1) π :=
    (integrable_map_measure (hfst_map ▸ hφ.aestronglyMeasurable) measurable_fst.aemeasurable).1
      (hfst_map ▸ hφ)
  have hsnd : Integrable (fun z : JointPathSpace T ↦ ψ z.2) π :=
    (integrable_map_measure (hsnd_map ▸ hψ.aestronglyMeasurable) measurable_snd.aemeasurable).1
      (hsnd_map ▸ hψ)
  exact hfst.add hsnd

/-- Marginal expectation invariance: for `π ∈ couplings μ ν`, the integral of `φ z.1 + ψ z.2`
depends only on the marginals `μ` and `ν`. -/
theorem integral_add_marginal_of_mem_couplings {T : ℕ} {μ ν : Measure (PathSpace T)}
    {π : Measure (JointPathSpace T)} (hπ : π ∈ couplings μ ν) {φ ψ : PathSpace T → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) :
    ∫ z : JointPathSpace T, (φ z.1 + ψ z.2) ∂π = (∫ u, φ u ∂μ) + (∫ y, ψ y ∂ν) := by
  have hfst_map : π.map Prod.fst = μ := hπ.2.1
  have hsnd_map : π.map Prod.snd = ν := hπ.2.2
  have hfst : Integrable (fun z : JointPathSpace T ↦ φ z.1) π :=
    (integrable_map_measure (hfst_map ▸ hφ.aestronglyMeasurable) measurable_fst.aemeasurable).1
      (hfst_map ▸ hφ)
  have hsnd : Integrable (fun z : JointPathSpace T ↦ ψ z.2) π :=
    (integrable_map_measure (hsnd_map ▸ hψ.aestronglyMeasurable) measurable_snd.aemeasurable).1
      (hsnd_map ▸ hψ)
  rw [integral_add hfst hsnd]
  have hf : ∫ z : JointPathSpace T, φ z.1 ∂π = ∫ u, φ u ∂μ := by
    rw [← hfst_map, integral_map measurable_fst.aemeasurable (hfst_map ▸ hφ.aestronglyMeasurable)]
  have hs : ∫ z : JointPathSpace T, ψ z.2 ∂π = ∫ y, ψ y ∂ν := by
    rw [← hsnd_map, integral_map measurable_snd.aemeasurable (hsnd_map ▸ hψ.aestronglyMeasurable)]
  rw [hf, hs]

/-- Real-valued KL decomposition along the product marginal measure `μ.prod ν`. -/
theorem toReal_klDiv_eq_integral_llr_add_toReal_klDiv_prod {T : ℕ}
    {μ ν : Measure (PathSpace T)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ π : Measure (JointPathSpace T)} [IsProbabilityMeasure γ]
    (hπ : π ∈ couplings μ ν) (hπP : π ≪ μ.prod ν) (hPγ : μ.prod ν ≪ γ)
    (hllrPγ : Integrable (llr (μ.prod ν) γ) π)
    (hllrπP : Integrable (llr π (μ.prod ν)) π) :
    (klDiv π γ).toReal = (∫ z, llr (μ.prod ν) γ z ∂π) + (klDiv π (μ.prod ν)).toReal := by
  have := hπ.1
  have hπγ : π ≪ γ := hπP.trans hPγ
  have hchain := TauCeti.llr_add_llr hπP hπγ
  have hllrπγ : Integrable (llr π γ) π := (integrable_congr hchain).1 (hllrπP.add hllrPγ)
  rw [InformationTheory.toReal_klDiv hπγ hllrπγ, InformationTheory.toReal_klDiv hπP hllrπP]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [← integral_congr_ae hchain, Pi.add_def, integral_add hllrπP hllrPγ, add_comm]

/-- `ℝ≥0∞`-valued KL decomposition along `μ.prod ν`, placing any negative part of the reference
log-likelihood integral on the left-hand side. -/
theorem klDiv_add_ofReal_neg_eq_ofReal_pos_add_klDiv_prod {T : ℕ}
    {μ ν : Measure (PathSpace T)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ π : Measure (JointPathSpace T)} [IsProbabilityMeasure γ]
    (hπ : π ∈ couplings μ ν) (hπP : π ≪ μ.prod ν) (hPγ : μ.prod ν ≪ γ)
    (hllrPγ : Integrable (llr (μ.prod ν) γ) π)
    (hllrπP : Integrable (llr π (μ.prod ν)) π) :
    klDiv π γ + ENNReal.ofReal (max (-(∫ z, llr (μ.prod ν) γ z ∂π)) 0) =
      ENNReal.ofReal (max (∫ z, llr (μ.prod ν) γ z ∂π) 0) + klDiv π (μ.prod ν) := by
  have := hπ.1
  have hπγ : π ≪ γ := hπP.trans hPγ
  have hllrπγ : Integrable (llr π γ) π :=
    (integrable_congr (TauCeti.llr_add_llr hπP hπγ)).1 (hllrπP.add hllrPγ)
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top hπγ hllrπγ),
    ← ENNReal.ofReal_toReal (klDiv_ne_top hπP hllrπP),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (le_max_right _ _),
    ← ENNReal.ofReal_add (le_max_right _ _) ENNReal.toReal_nonneg]
  congr 1
  rw [toReal_klDiv_eq_integral_llr_add_toReal_klDiv_prod hπ hπP hPγ hllrPγ hllrπP]
  rcases le_total (∫ z, llr (μ.prod ν) γ z ∂π) 0 with hle | hge
  · rw [max_eq_left (neg_nonneg.mpr hle), max_eq_right hle]; ring
  · rw [max_eq_right (neg_nonpos.mpr hge), max_eq_left hge]; ring

/-- `ℝ≥0∞`-valued KL decomposition along `μ.prod ν` when the cross log-likelihood integral is
nonnegative. -/
theorem klDiv_eq_integral_llr_add_klDiv_prod {T : ℕ}
    {μ ν : Measure (PathSpace T)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ π : Measure (JointPathSpace T)} [IsProbabilityMeasure γ]
    (hπ : π ∈ couplings μ ν) (hπP : π ≪ μ.prod ν) (hPγ : μ.prod ν ≪ γ)
    (hllrPγ : Integrable (llr (μ.prod ν) γ) π)
    (hllrπP : Integrable (llr π (μ.prod ν)) π)
    (h_nonneg : 0 ≤ ∫ z, llr (μ.prod ν) γ z ∂π) :
    klDiv π γ = ENNReal.ofReal (∫ z, llr (μ.prod ν) γ z ∂π) + klDiv π (μ.prod ν) := by
  have h := klDiv_add_ofReal_neg_eq_ofReal_pos_add_klDiv_prod hπ hπP hPγ hllrPγ hllrπP
  simpa [h_nonneg, max_eq_right (neg_nonpos.mpr h_nonneg), max_eq_left h_nonneg] using h

/-- Pointwise `ℝ≥0∞`-valued identity relating `klDiv π γ` to expected cost plus
`klDiv π (μ.prod ν)` for every coupling `π ∈ couplings μ ν`. -/
theorem klDiv_add_marginal_eq_lintegral_cost_add_klDiv_prod {T : ℕ}
    {μ ν : Measure (PathSpace T)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ : Measure (JointPathSpace T)} [IsProbabilityMeasure γ]
    {c : JointPathSpace T → ℝ} {φ ψ : PathSpace T → ℝ}
    (hPγ : μ.prod ν ≪ γ) (hγP : γ ≪ μ.prod ν)
    (hllr : llr (μ.prod ν) γ =ᵐ[μ.prod ν] fun z ↦ c z + φ z.1 + ψ z.2)
    (hc_meas : Measurable c) (hc_nonneg : 0 ≤ c)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    {π : Measure (JointPathSpace T)} (hπ : π ∈ couplings μ ν) :
    klDiv π γ + ENNReal.ofReal (max (-(∫ u, φ u ∂μ + ∫ y, ψ y ∂ν)) 0) =
      (∫⁻ z, ENNReal.ofReal (c z) ∂π) + klDiv π (μ.prod ν) +
        ENNReal.ofReal (max (∫ u, φ u ∂μ + ∫ y, ψ y ∂ν) 0) := by
  have := hπ.1
  by_cases hπP : π ≪ μ.prod ν
  swap
  · have hπγ : ¬ π ≪ γ := fun h ↦ hπP (h.trans hγP)
    simp [klDiv_of_not_ac hπγ, klDiv_of_not_ac hπP]
  have hπγ : π ≪ γ := hπP.trans hPγ
  have hφψ_int := integrable_add_marginal_of_mem_couplings hπ hφ hψ
  have hφψ_eq := integral_add_marginal_of_mem_couplings hπ hφ hψ
  have h_decomp : llr π γ =ᵐ[π] fun z ↦ llr π (μ.prod ν) z + c z + (φ z.1 + ψ z.2) := by
    filter_upwards [TauCeti.llr_add_llr hπP hπγ, hπP.ae_le hllr] with z hch hz
    rw [← hch, Pi.add_apply, hz]; ring
  have hiff : Integrable (llr π γ) π ↔ Integrable c π ∧ Integrable (llr π (μ.prod ν)) π := by
    refine ⟨fun hπγ_int ↦ ?_, fun h ↦
      (integrable_congr h_decomp.symm).1 ((h.2.add h.1).add hφψ_int)⟩
    have hπP_int : Integrable (llr π (μ.prod ν)) π := by
      refine TauCeti.integrable_llr_of_ae_le hπP (hπγ_int.sub hφψ_int) ?_
      filter_upwards [h_decomp] with z hz
      have hcz : (0 : ℝ) ≤ c z := hc_nonneg z
      simp only [Pi.sub_apply]; linarith
    refine ⟨?_, hπP_int⟩
    have hc_eq : c =ᵐ[π] fun z ↦ llr π γ z - llr π (μ.prod ν) z - (φ z.1 + ψ z.2) := by
      filter_upwards [h_decomp] with z hz; linarith
    exact (integrable_congr hc_eq).2 ((hπγ_int.sub hπP_int).sub hφψ_int)
  by_cases hfin : Integrable c π ∧ Integrable (llr π (μ.prod ν)) π
  swap
  · rw [klDiv_of_not_integrable (mt hiff.1 hfin), _root_.top_add, eq_comm]
    rcases not_and_or.1 hfin with hci | hPi
    · have htop : ∫⁻ z, ENNReal.ofReal (c z) ∂π = ⊤ := by
        by_contra hne
        exact hci ((lintegral_ofReal_ne_top_iff_integrable
          hc_meas.aestronglyMeasurable (ae_of_all _ hc_nonneg)).1 hne)
      simp [htop]
    · simp [klDiv_of_not_integrable hPi]
  obtain ⟨hc_int, hπP_int⟩ := hfin
  have hπγ_int := hiff.2 ⟨hc_int, hπP_int⟩
  have hP_nonneg := integral_llr_add_sub_measure_univ_nonneg hπP hπP_int
  have hγ_nonneg := integral_llr_add_sub_measure_univ_nonneg hπγ hπγ_int
  simp only [probReal_univ, add_sub_cancel_right] at hP_nonneg hγ_nonneg
  rw [klDiv_of_ac_of_integrable hπγ hπγ_int, klDiv_of_ac_of_integrable hπP hπP_int,
    ← ofReal_integral_eq_lintegral_ofReal hc_int (ae_of_all _ hc_nonneg)]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [← ENNReal.ofReal_add hγ_nonneg (le_max_right _ _),
    ← ENNReal.ofReal_add (integral_nonneg hc_nonneg) hP_nonneg,
    ← ENNReal.ofReal_add (add_nonneg (integral_nonneg hc_nonneg) hP_nonneg) (le_max_right _ _)]
  congr 1
  have hint_γ : ∫ z, llr π γ z ∂π =
      (∫ z, llr π (μ.prod ν) z ∂π) + (∫ z, c z ∂π) + ((∫ u, φ u ∂μ) + (∫ y, ψ y ∂ν)) := by
    rw [integral_congr_ae h_decomp, integral_add (hπP_int.fun_add hc_int) hφψ_int,
      integral_add hπP_int hc_int, hφψ_eq]
  rw [hint_γ]
  set M := (∫ u, φ u ∂μ) + (∫ y, ψ y ∂ν)
  rcases le_total M 0 with hle | hge
  · rw [max_eq_left (neg_nonneg.mpr hle), max_eq_right hle]; ring
  · rw [max_eq_right (neg_nonpos.mpr hge), max_eq_left hge]; ring

/-- **Equivalence of the Causal Schrödinger Bridge and ECOT Problems.**
When $\mathrm{llr}(\mu \otimes \nu, \gamma) = c(u, y) + \varphi(u) + \psi(y)$ with $c \ge 0$
measurable and $\varphi \in L^1(\mu)$, $\psi \in L^1(\nu)$, a causal coupling
$\pi^* \in \Pi_c(\mu, \nu)$ minimizes $D(\pi, \gamma)$ over $\Pi_c(\mu, \nu)$ if and only if it
minimizes $\int c\,d\pi + D(\pi, \mu \otimes \nu)$ over $\Pi_c(\mu, \nu)$. -/
theorem isMinOn_klDiv_iff_isMinOn_cost_add_klDiv {T : ℕ}
    {μ ν : Measure (PathSpace T)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ : Measure (JointPathSpace T)} [IsProbabilityMeasure γ]
    {c : JointPathSpace T → ℝ} {φ ψ : PathSpace T → ℝ}
    (hPγ : μ.prod ν ≪ γ) (hγP : γ ≪ μ.prod ν)
    (hllr : llr (μ.prod ν) γ =ᵐ[μ.prod ν] fun z ↦ c z + φ z.1 + ψ z.2)
    (hc_meas : Measurable c) (hc_nonneg : 0 ≤ c)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    {πs : Measure (JointPathSpace T)} (hπs : πs ∈ causalCouplings μ ν) :
    IsMinOn (fun π ↦ klDiv π γ) (causalCouplings μ ν) πs ↔
      IsMinOn (fun π ↦ (∫⁻ z, ENNReal.ofReal (c z) ∂π) + klDiv π (μ.prod ν))
        (causalCouplings μ ν) πs := by
  let M : ℝ := (∫ u, φ u ∂μ) + (∫ y, ψ y ∂ν)
  have hC1 : ENNReal.ofReal (max (-M) 0) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC2 : ENNReal.ofReal (max M 0) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨fun h π hπ ↦ ?_, fun h π hπ ↦ ?_⟩
  · have hle := (ENNReal.add_le_add_iff_right hC1).2 (h hπ)
    rw [klDiv_add_marginal_eq_lintegral_cost_add_klDiv_prod hPγ hγP hllr hc_meas hc_nonneg
        hφ hψ hπs.1,
      klDiv_add_marginal_eq_lintegral_cost_add_klDiv_prod hPγ hγP hllr hc_meas hc_nonneg
        hφ hψ hπ.1] at hle
    exact (ENNReal.add_le_add_iff_right hC2).1 hle
  · have hle := (ENNReal.add_le_add_iff_right hC2).2 (h hπ)
    rw [← klDiv_add_marginal_eq_lintegral_cost_add_klDiv_prod hPγ hγP hllr hc_meas hc_nonneg
        hφ hψ hπs.1,
      ← klDiv_add_marginal_eq_lintegral_cost_add_klDiv_prod hPγ hγP hllr hc_meas hc_nonneg
        hφ hψ hπ.1] at hle
    exact (ENNReal.add_le_add_iff_right hC1).1 hle

end Papers.arxiv_2604_01406
