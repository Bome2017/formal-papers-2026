module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Dhara, Manish Pandey, Leonard J.
   Schulman, "Cascade Surviving Cores via Local Limits", arXiv:2609.16242,
   https://arxiv.org/abs/2609.16242. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16242.Partitions
public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodProfile.MarkedLocalWeak
public import PaperLib.Probability.FunctionalLimit.PortmanteauInProb
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Local Survival Events, Limiting Probabilities, and Almost-Locality Conditions

Formalization of the local survival events `E_R^P` and `E_R^{P, Q}`, limiting local survival
probabilities `\eta_R`, `\eta`, `\eta_R^Q`, and `\eta^Q`, empirical measure identities, uniform
random root probability `\mathbb{P}(o_n \in \cdot)`, Assumption 2.1 (`assumption-MLWC`),
Conditions 2.3–2.4 (`cond:core`, `cond:giant`), and the small-o in probability notation
`o_{R, n, \mathbb{P}}(1)` of Souvik Dhara, Manish Pandey, and Leonard J. Schulman,
*Cascade Surviving Cores via Local Limits* (`arXiv:2609.16242`), under standard Lean axioms.

## Main declarations

- `localRootEvent`, `survivalEvent`, `jointSurvivalEvent`: lifted local survival events on
  `SimpleGraph.MarkedRootedGraphClass M`, with monotonicity (`survivalEvent_antitone`,
  `jointSurvivalEvent_antitone`).
- `localCountFinset`: filtered vertex finset `\mathcal{N}_Q(X)` and cardinality bound
  `card_localCountFinset_sdiff_le`.
- `survivalProb`, `limSurvivalProb`, `jointSurvivalProb`, `limJointSurvivalProb`: `\eta_R`,
  `\eta`, `\eta_R^Q`, `\eta^Q`, with convergence (`tendsto_survivalProb`,
  `tendsto_jointSurvivalProb`) and empirical measure evaluations
  (`empiricalMarkedMeasure_real_survivalEvent`, `empiricalMarkedMeasure_real_jointSurvivalEvent`).
- `uniformRootProb`, `uniformRootProb_eq_integral_card_div`: uniform root probability and its
  Fubini expectation identity.
- `AssumptionMLWC`, `ConditionCore`, `ConditionGiant`, `ConditionGiant.conditionCore`,
  `conditionCore_iff_integral`, `conditionGiant_iff_integral`, `IsSmallOProb`: main framework
  assumptions and integral characterizations.

## Source correspondence

- `cascades.tex` (lines 277–303), Assumption `assumption-MLWC`:
  `survivalProb`, `limSurvivalProb`, `AssumptionMLWC`.
- `cascades.tex` (lines 316–337), Conditions `cond:core` and
  `cond:giant`: `ConditionCore`, `ConditionGiant`.
- `cascades.tex` (lines 361–373), `\mathcal{N}_Q`, `E_R^{P, Q}`,
  `\eta_R^Q`, `\eta^Q`: `localCountFinset`, `jointSurvivalEvent`, `jointSurvivalProb`,
  `limJointSurvivalProb`.
- `cascades.tex` (lines 538–550): `conditionCore_iff_integral`,
  `conditionGiant_iff_integral`, `IsSmallOProb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_16242

open Filter MeasureTheory PaperLib.SimpleGraph SimpleGraph TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

/-! ### Local survival events and limiting probabilities on marked rooted graph classes -/

section LocalEvents

variable {M : Type u}

/-- Lift an `r'`-local vertex property to the set of marked rooted isomorphism classes whose
root satisfies the property. -/
def localRootEvent (Φ : VertexProperty.{u, 0} M) {r' : ℕ} (hΦ : IsRLocal Φ r') :
    Set (MarkedRootedGraphClass M) :=
  {q | MarkedRootedGraphClass.lift (fun H : MarkedRootedGraph M ↦ Φ H.graph H.mark H.root)
    (fun H₁ H₂ ⟨e⟩ ↦ propext (hΦ.isIsoInvariant H₁.graph H₁.mark H₁.root
      H₂.graph H₂.mark H₂.root e.toIso e.map_root' e.map_mark')) q}

theorem localRootEvent_def (Φ : VertexProperty.{u, 0} M) {r' : ℕ} (hΦ : IsRLocal Φ r') :
    localRootEvent Φ hΦ =
      {q | MarkedRootedGraphClass.lift (fun H : MarkedRootedGraph M ↦ Φ H.graph H.mark H.root)
        (fun H₁ H₂ ⟨e⟩ ↦ propext (hΦ.isIsoInvariant H₁.graph H₁.mark H₁.root
          H₂.graph H₂.mark H₂.root e.toIso e.map_root' e.map_mark')) q} := by
  unfold localRootEvent; rfl

@[simp]
theorem mem_localRootEvent_mk (Φ : VertexProperty.{u, 0} M) {r' : ℕ} (hΦ : IsRLocal Φ r')
    (H : MarkedRootedGraph M) :
    MarkedRootedGraphClass.mk H ∈ localRootEvent Φ hΦ ↔ Φ H.graph H.mark H.root := by
  rw [localRootEvent_def]; exact Iff.rfl

@[simp]
theorem mem_localRootEvent_ofComponent (Φ : VertexProperty.{u, 0} M) {r' : ℕ} (hΦ : IsRLocal Φ r')
    {V : Type} (G : SimpleGraph V) (o : V) (m : V → M)
    (hlf : (G.induce (G.connectedComponentMk o).supp).LocallyFinite) :
    MarkedRootedGraphClass.ofComponent G o m hlf ∈ localRootEvent Φ hΦ ↔ Φ G m o := by
  obtain ⟨H, hH⟩ := MarkedRootedGraphClass.exists_rep (MarkedRootedGraphClass.ofComponent G o m hlf)
  have hlfH : (H.graph.induce (H.graph.connectedComponentMk H.root).supp).LocallyFinite :=
    fun u ↦ @Fintype.ofInjective _ _ (H.locallyFinite u.1)
      (fun w ↦ ⟨w.1.1, w.2⟩)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
  have hball :
      (MarkedRootedGraphClass.ofComponent H.graph H.root H.mark hlfH).BallIso r'
      (MarkedRootedGraphClass.ofComponent G o m hlf) := by
    rw [MarkedRootedGraphClass.ofComponent_mk H.graph H.root H.mark H.connected
      H.locallyFinite hlfH, hH]
  obtain ⟨φ, hroot, hmark⟩ :=
    (MarkedRootedGraphClass.ofComponent_ballIso H.graph G H.root o H.mark m hlfH hlf r').mp hball
  rw [← hH, mem_localRootEvent_mk]
  exact hΦ H.graph H.mark H.root G m o ⟨φ, congrArg Subtype.val hroot, hmark⟩

/-- The `R`-round local survival event `E_R^P = {(G, o, m) : o ∈ V_R(G, m; P)}` on
`MarkedRootedGraphClass M`. -/
def survivalEvent (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) (R : ℕ) :
    Set (MarkedRootedGraphClass M) :=
  localRootEvent ⟨fun {_} G m v ↦ v ∈ cascadeSet P G m R⟩ (finite_round_locality hP R)

theorem survivalEvent_def (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) (R : ℕ) :
    survivalEvent P hP R =
      localRootEvent ⟨fun {_} G m v ↦ v ∈ cascadeSet P G m R⟩ (finite_round_locality hP R) := by
  unfold survivalEvent; rfl

@[simp]
theorem mem_survivalEvent_mk (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) (R : ℕ)
    (H : MarkedRootedGraph M) :
    MarkedRootedGraphClass.mk H ∈ survivalEvent P hP R ↔
      H.root ∈ cascadeSet P H.graph H.mark R := by
  rw [survivalEvent_def]; exact mem_localRootEvent_mk _ _ H

@[simp]
theorem mem_survivalEvent_ofComponent (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r)
    (R : ℕ) {V : Type} (G : SimpleGraph V) (o : V) (m : V → M)
    (hlf : (G.induce (G.connectedComponentMk o).supp).LocallyFinite) :
    MarkedRootedGraphClass.ofComponent G o m hlf ∈ survivalEvent P hP R ↔
      o ∈ cascadeSet P G m R := by
  rw [survivalEvent_def]; exact mem_localRootEvent_ofComponent _ _ G o m hlf

/-- The `R`-round local survival events `E_R^P` decrease with `R`. -/
theorem survivalEvent_antitone (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) :
    Antitone (survivalEvent P hP) := by
  intro R₁ R₂ hR q hq
  refine MarkedRootedGraphClass.ind (p := fun x ↦ x ∈ survivalEvent P hP R₂ →
    x ∈ survivalEvent P hP R₁) (fun H hH ↦ ?_) q hq
  rw [mem_survivalEvent_mk] at hH ⊢
  exact cascadeSet_antitone P H.graph H.mark hR hH

/-- The joint `R`-round survival and `Q`-satisfaction event
`E_R^{P, Q} = {(G, o, m) : o ∈ V_R(G, m; P) ∧ Q(o; G, m)}` on `MarkedRootedGraphClass M`. -/
def jointSurvivalEvent (P Q : VertexProperty.{u, 0} M) {r s : ℕ}
    (hP : IsRLocal P r) (hQ : IsRLocal Q s) (R : ℕ) :
    Set (MarkedRootedGraphClass M) :=
  survivalEvent P hP R ∩ localRootEvent Q hQ

theorem jointSurvivalEvent_def (P Q : VertexProperty.{u, 0} M) {r s : ℕ}
    (hP : IsRLocal P r) (hQ : IsRLocal Q s) (R : ℕ) :
    jointSurvivalEvent P Q hP hQ R = survivalEvent P hP R ∩ localRootEvent Q hQ := by
  unfold jointSurvivalEvent; rfl

@[simp]
theorem mem_jointSurvivalEvent_mk (P Q : VertexProperty.{u, 0} M) {r s : ℕ}
    (hP : IsRLocal P r) (hQ : IsRLocal Q s) (R : ℕ) (H : MarkedRootedGraph M) :
    MarkedRootedGraphClass.mk H ∈ jointSurvivalEvent P Q hP hQ R ↔
      H.root ∈ cascadeSet P H.graph H.mark R ∧ Q H.graph H.mark H.root := by
  rw [jointSurvivalEvent_def]; simp

@[simp]
theorem mem_jointSurvivalEvent_ofComponent (P Q : VertexProperty.{u, 0} M) {r s : ℕ}
    (hP : IsRLocal P r) (hQ : IsRLocal Q s) (R : ℕ) {V : Type}
    (G : SimpleGraph V) (o : V) (m : V → M)
    (hlf : (G.induce (G.connectedComponentMk o).supp).LocallyFinite) :
    MarkedRootedGraphClass.ofComponent G o m hlf ∈ jointSurvivalEvent P Q hP hQ R ↔
      o ∈ cascadeSet P G m R ∧ Q G m o := by
  simp [jointSurvivalEvent_def]

/-- The joint `R`-round survival events `E_R^{P, Q}` decrease with `R`. -/
theorem jointSurvivalEvent_antitone (P Q : VertexProperty.{u, 0} M) {r s : ℕ}
    (hP : IsRLocal P r) (hQ : IsRLocal Q s) :
    Antitone (jointSurvivalEvent P Q hP hQ) :=
  fun _ _ hR ↦ Set.inter_subset_inter_left _ (survivalEvent_antitone P hP hR)

/-- The subset `\mathcal{N}_Q(X)` of vertices in `X` satisfying `Q` in `(G, m)`. -/
noncomputable def localCountFinset {V : Type} (Q : VertexProperty.{u, 0} M)
    (G : SimpleGraph V) (m : V → M) (X : Finset V) : Finset V := by
  classical exact X.filter (fun v ↦ Q G m v)

theorem localCountFinset_def {V : Type} (Q : VertexProperty.{u, 0} M)
    (G : SimpleGraph V) (m : V → M) (X : Finset V) [DecidablePred (fun v ↦ Q G m v)] :
    localCountFinset Q G m X = X.filter (fun v ↦ Q G m v) := by
  classical unfold localCountFinset; congr

@[simp]
theorem mem_localCountFinset {V : Type} (Q : VertexProperty.{u, 0} M)
    (G : SimpleGraph V) (m : V → M) (X : Finset V) (v : V) :
    v ∈ localCountFinset Q G m X ↔ v ∈ X ∧ Q G m v := by
  classical unfold localCountFinset; exact Finset.mem_filter

theorem localCountFinset_subset {V : Type} (Q : VertexProperty.{u, 0} M)
    (G : SimpleGraph V) (m : V → M) (X : Finset V) :
    localCountFinset Q G m X ⊆ X := fun _ hv ↦ ((mem_localCountFinset Q G m X _).mp hv).1

theorem card_localCountFinset_sdiff_le {V : Type} (Q : VertexProperty.{u, 0} M)
    (G : SimpleGraph V) (m : V → M) {X Y : Finset V} (hYX : Y ⊆ X) :
    (localCountFinset Q G m X).card - (localCountFinset Q G m Y).card ≤ X.card - Y.card := by
  classical
  have hsub : localCountFinset Q G m Y ⊆ localCountFinset Q G m X := fun v hv ↦ by
    obtain ⟨hvY, hvQ⟩ := (mem_localCountFinset Q G m Y v).mp hv
    exact (mem_localCountFinset Q G m X v).mpr ⟨hYX hvY, hvQ⟩
  rw [← Finset.card_sdiff_of_subset hsub, ← Finset.card_sdiff_of_subset hYX]
  refine Finset.card_le_card fun v hv ↦ ?_
  rw [Finset.mem_sdiff, mem_localCountFinset, mem_localCountFinset] at hv
  exact Finset.mem_sdiff.mpr ⟨hv.1.1, fun hvY ↦ hv.2 ⟨hvY, hv.1.2⟩⟩

end LocalEvents

section SurvivalProbs

variable {M : Type u} [MetricSpace M]

/-- The `R`-round local survival probability `\eta_R = \mu(o \in V_R(G, m; P))`. -/
noncomputable def survivalProb (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) (R : ℕ) : ℝ :=
  (μ : Measure (MarkedRootedGraphClass M)).real (survivalEvent P hP R)

theorem survivalProb_def (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) (R : ℕ) :
    survivalProb μ P hP R =
      (μ : Measure (MarkedRootedGraphClass M)).real (survivalEvent P hP R) := by
  unfold survivalProb; rfl

/-- The limiting local survival probability `\eta = \inf_{R \ge 0} \eta_R`. -/
noncomputable def limSurvivalProb (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) : ℝ :=
  ⨅ R : ℕ, survivalProb μ P hP R

theorem limSurvivalProb_def (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) :
    limSurvivalProb μ P hP = ⨅ R : ℕ, survivalProb μ P hP R := by
  unfold limSurvivalProb; rfl

/-- The `R`-round joint local survival probability `\eta_R^Q = \mu(E_R^{P, Q})`. -/
noncomputable def jointSurvivalProb (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P Q : VertexProperty.{u, 0} M) {r s : ℕ} (hP : IsRLocal P r) (hQ : IsRLocal Q s)
    (R : ℕ) : ℝ :=
  (μ : Measure (MarkedRootedGraphClass M)).real (jointSurvivalEvent P Q hP hQ R)

theorem jointSurvivalProb_def (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P Q : VertexProperty.{u, 0} M) {r s : ℕ} (hP : IsRLocal P r) (hQ : IsRLocal Q s)
    (R : ℕ) :
    jointSurvivalProb μ P Q hP hQ R =
      (μ : Measure (MarkedRootedGraphClass M)).real (jointSurvivalEvent P Q hP hQ R) := by
  unfold jointSurvivalProb; rfl

/-- The limiting joint local survival probability `\eta^Q = \inf_{R \ge 0} \eta_R^Q`. -/
noncomputable def limJointSurvivalProb (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P Q : VertexProperty.{u, 0} M) {r s : ℕ} (hP : IsRLocal P r) (hQ : IsRLocal Q s) : ℝ :=
  ⨅ R : ℕ, jointSurvivalProb μ P Q hP hQ R

theorem limJointSurvivalProb_def (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P Q : VertexProperty.{u, 0} M) {r s : ℕ} (hP : IsRLocal P r) (hQ : IsRLocal Q s) :
    limJointSurvivalProb μ P Q hP hQ = ⨅ R : ℕ, jointSurvivalProb μ P Q hP hQ R := by
  unfold limJointSurvivalProb; rfl

theorem survivalProb_nonneg (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) (R : ℕ) :
    0 ≤ survivalProb μ P hP R := measureReal_nonneg

theorem survivalProb_le_one (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) (R : ℕ) :
    survivalProb μ P hP R ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem survivalProb_antitone (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) :
    Antitone (survivalProb μ P hP) :=
  fun _ _ hR ↦ measureReal_mono (survivalEvent_antitone P hP hR)

theorem limSurvivalProb_nonneg (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) :
    0 ≤ limSurvivalProb μ P hP := Real.iInf_nonneg fun R ↦ survivalProb_nonneg μ P hP R

theorem limSurvivalProb_le_survivalProb (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) (R : ℕ) :
    limSurvivalProb μ P hP ≤ survivalProb μ P hP R :=
  ciInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ survivalProb_nonneg μ P hP _⟩ R

theorem limSurvivalProb_le_one (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) :
    limSurvivalProb μ P hP ≤ 1 :=
  (limSurvivalProb_le_survivalProb μ P hP 0).trans (survivalProb_le_one μ P hP 0)

/-- `\eta_R \downarrow \eta` as `R \to \infty`. -/
theorem tendsto_survivalProb (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) :
    Tendsto (survivalProb μ P hP) atTop (nhds (limSurvivalProb μ P hP)) :=
  tendsto_atTop_ciInf (survivalProb_antitone μ P hP)
    ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ survivalProb_nonneg μ P hP _⟩

theorem jointSurvivalProb_nonneg (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P Q : VertexProperty.{u, 0} M) {r s : ℕ} (hP : IsRLocal P r) (hQ : IsRLocal Q s)
    (R : ℕ) : 0 ≤ jointSurvivalProb μ P Q hP hQ R := measureReal_nonneg

theorem jointSurvivalProb_le_one (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P Q : VertexProperty.{u, 0} M) {r s : ℕ} (hP : IsRLocal P r) (hQ : IsRLocal Q s)
    (R : ℕ) : jointSurvivalProb μ P Q hP hQ R ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem jointSurvivalProb_antitone (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P Q : VertexProperty.{u, 0} M) {r s : ℕ} (hP : IsRLocal P r) (hQ : IsRLocal Q s) :
    Antitone (jointSurvivalProb μ P Q hP hQ) :=
  fun _ _ hR ↦ measureReal_mono (jointSurvivalEvent_antitone P Q hP hQ hR)

theorem limJointSurvivalProb_nonneg (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P Q : VertexProperty.{u, 0} M) {r s : ℕ} (hP : IsRLocal P r) (hQ : IsRLocal Q s) :
    0 ≤ limJointSurvivalProb μ P Q hP hQ :=
  Real.iInf_nonneg fun R ↦ jointSurvivalProb_nonneg μ P Q hP hQ R

theorem limJointSurvivalProb_le_jointSurvivalProb
    (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P Q : VertexProperty.{u, 0} M) {r s : ℕ} (hP : IsRLocal P r) (hQ : IsRLocal Q s)
    (R : ℕ) : limJointSurvivalProb μ P Q hP hQ ≤ jointSurvivalProb μ P Q hP hQ R :=
  ciInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ jointSurvivalProb_nonneg μ P Q hP hQ _⟩ R

theorem limJointSurvivalProb_le_one (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P Q : VertexProperty.{u, 0} M) {r s : ℕ} (hP : IsRLocal P r) (hQ : IsRLocal Q s) :
    limJointSurvivalProb μ P Q hP hQ ≤ 1 :=
  (limJointSurvivalProb_le_jointSurvivalProb μ P Q hP hQ 0).trans
    (jointSurvivalProb_le_one μ P Q hP hQ 0)

/-- `\eta_R^Q \downarrow \eta^Q` as `R \to \infty`. -/
theorem tendsto_jointSurvivalProb (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P Q : VertexProperty.{u, 0} M) {r s : ℕ} (hP : IsRLocal P r) (hQ : IsRLocal Q s) :
    Tendsto (jointSurvivalProb μ P Q hP hQ) atTop (nhds (limJointSurvivalProb μ P Q hP hQ)) :=
  tendsto_atTop_ciInf (jointSurvivalProb_antitone μ P Q hP hQ)
    ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ jointSurvivalProb_nonneg μ P Q hP hQ _⟩

private lemma empiricalMarkedMeasure_real_ofComponent_iff {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : V → M) (E : Set (MarkedRootedGraphClass M)) (S : Finset V)
    (hiff : ∀ v : V,
      MarkedRootedGraphClass.ofComponent G v m (fun _ ↦ Fintype.ofFinite _) ∈ E ↔ v ∈ S) :
    (empiricalMarkedMeasure G m : Measure (MarkedRootedGraphClass M)).real E =
      (S.card : ℝ) / Fintype.card V := by
  classical
  rw [empiricalMarkedMeasure_real_apply, div_eq_inv_mul]
  congr 1
  have hsum : ∑ v : V, E.indicator (1 : MarkedRootedGraphClass M → ℝ)
      (MarkedRootedGraphClass.ofComponent G v m (fun _ ↦ Fintype.ofFinite _)) =
      ∑ v : V, if v ∈ S then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun v _ ↦ by
      by_cases hv : v ∈ S
      · simp [hv, (hiff v).mpr hv]
      · have hnot : MarkedRootedGraphClass.ofComponent G v m (fun _ ↦ Fintype.ofFinite _) ∉ E :=
          fun h ↦ hv ((hiff v).mp h)
        simp [hv, hnot]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
    nsmul_eq_mul, mul_one]

/-- Evaluating the empirical marked neighborhood measure on `survivalEvent P hP R` yields
`|V_R(G, m; P)| / |V|`. -/
theorem empiricalMarkedMeasure_real_survivalEvent {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : V → M) (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r)
    (R : ℕ) :
    (empiricalMarkedMeasure G m : Measure (MarkedRootedGraphClass M)).real
      (survivalEvent P hP R) = ((cascadeFinset P G m R).card : ℝ) / Fintype.card V :=
  empiricalMarkedMeasure_real_ofComponent_iff G m _ _ fun v ↦
    (mem_survivalEvent_ofComponent P hP R G v m _).trans (mem_cascadeFinset P G m R v).symm

/-- Evaluating the empirical marked neighborhood measure on `jointSurvivalEvent P Q hP hQ R`
yields `|\mathcal{N}_Q(V_R(G, m; P))| / |V|`. -/
theorem empiricalMarkedMeasure_real_jointSurvivalEvent {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : V → M) (P Q : VertexProperty.{u, 0} M) {r s : ℕ}
    (hP : IsRLocal P r) (hQ : IsRLocal Q s) (R : ℕ) :
    (empiricalMarkedMeasure G m : Measure (MarkedRootedGraphClass M)).real
      (jointSurvivalEvent P Q hP hQ R) =
      ((localCountFinset Q G m (cascadeFinset P G m R)).card : ℝ) / Fintype.card V :=
  empiricalMarkedMeasure_real_ofComponent_iff G m _ _ fun v ↦ by
    rw [mem_jointSurvivalEvent_ofComponent, mem_localCountFinset, mem_cascadeFinset]

end SurvivalProbs

/-! ### Uniform random root `o_n`, Assumption 2.1, and Conditions 2.3–2.4 -/

section UniformRootAndConditions

/-- Probability `\mathbb{P}(o_n \in S(\omega))` for a conditionally uniform root `o_n` on a finite
vertex type `V` equipped with its discrete `\sigma`-algebra under `P \otimes \mathrm{Unif}(V)`. -/
noncomputable def uniformRootProb {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (P : Measure Ω) (S : Ω → Set V) : ℝ :=
  let mV : MeasurableSpace V := ⊤
  @Measure.real (Ω × V) (Prod.instMeasurableSpace (m₁ := _) (m₂ := mV))
    (@Measure.prod Ω V _ mV P (@Measure.uniformOfFinset V mV (Finset.univ : Finset V)))
    {p : Ω × V | p.2 ∈ S p.1}

theorem uniformRootProb_def {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (P : Measure Ω) (S : Ω → Set V) :
    uniformRootProb P S =
      @Measure.real (Ω × V) (Prod.instMeasurableSpace (m₁ := _) (m₂ := ⊤))
        (@Measure.prod Ω V _ ⊤ P (@Measure.uniformOfFinset V ⊤ (Finset.univ : Finset V)))
        {p : Ω × V | p.2 ∈ S p.1} := by
  unfold uniformRootProb; rfl

theorem uniformRootProb_nonneg {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (P : Measure Ω) (S : Ω → Set V) :
    0 ≤ uniformRootProb P S := measureReal_nonneg

theorem uniformRootProb_le_one {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → Set V) :
    uniformRootProb P S ≤ 1 := by
  by_cases hV : Nonempty V
  · have : Nonempty V := hV
    let mV : MeasurableSpace V := ⊤
    let μV : @Measure V mV := @Measure.uniformOfFinset V mV (Finset.univ : Finset V)
    have hμV : μV Set.univ = 1 := by
      simp [μV, Measure.uniformOfFinset_apply, ENNReal.div_self]
    have huniv : (@Measure.prod Ω V _ mV P μV) Set.univ = 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, hμV, mul_one]
    rw [uniformRootProb_def]
    have huniv' :
        (@Measure.prod Ω V _ ⊤ P (@Measure.uniformOfFinset V ⊤ Finset.univ)) Set.univ = 1 :=
      huniv
    exact (measureReal_mono (h₂ := huniv' ▸ ENNReal.one_ne_top) (Set.subset_univ _)).trans_eq
      (by simp [Measure.real, huniv'])
  · rw [not_nonempty_iff] at hV
    have hemp : {p : Ω × V | p.2 ∈ S p.1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p _ ↦ hV.false p.2
    rw [uniformRootProb_def, hemp, measureReal_empty]
    exact zero_le_one

theorem uniformRootProb_mono {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (P : Measure Ω) [IsFiniteMeasure P] {S₁ S₂ : Ω → Set V} (hS : ∀ ω, S₁ ω ⊆ S₂ ω) :
    uniformRootProb P S₁ ≤ uniformRootProb P S₂ := by
  by_cases hV : Nonempty V
  · have : Nonempty V := hV
    let mV : MeasurableSpace V := ⊤
    let μV : @Measure V mV := @Measure.uniformOfFinset V mV (Finset.univ : Finset V)
    have hμV : μV Set.univ = 1 := by
      simp [μV, Measure.uniformOfFinset_apply, ENNReal.div_self]
    have hfin : (@Measure.prod Ω V _ mV P μV) {p : Ω × V | p.2 ∈ S₂ p.1} ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _))
      rw [← Set.univ_prod_univ, Measure.prod_prod, hμV, mul_one]
      exact measure_ne_top P Set.univ
    rw [uniformRootProb_def, uniformRootProb_def]
    exact measureReal_mono (h₂ := hfin) fun ⟨ω, _⟩ hv ↦ hS ω hv
  · rw [not_nonempty_iff] at hV
    have hemp₁ : {p : Ω × V | p.2 ∈ S₁ p.1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p _ ↦ hV.false p.2
    have hemp₂ : {p : Ω × V | p.2 ∈ S₂ p.1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p _ ↦ hV.false p.2
    rw [uniformRootProb_def, uniformRootProb_def, hemp₁, hemp₂]

/-- Fubini evaluation `\mathbb{P}(o_n \in S(\omega)) = \mathbb{E}[|S(\omega)| / |V|]`. -/
theorem uniformRootProb_eq_integral_card_div {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    [Nonempty V] (P : Measure Ω) [IsFiniteMeasure P] (S : Ω → Finset V)
    (hS : ∀ v : V, MeasurableSet {ω : Ω | v ∈ S ω}) :
    uniformRootProb P (fun ω ↦ (S ω : Set V)) = ∫ ω, ((S ω).card : ℝ) / Fintype.card V ∂P := by
  classical
  let mV : MeasurableSpace V := ⊤
  let hsingV : @MeasurableSingletonClass V mV := ⟨fun _ ↦ trivial⟩
  let μV : @Measure V mV := @Measure.uniformOfFinset V mV (Finset.univ : Finset V)
  have hunion : {p : Ω × V | p.2 ∈ S p.1} = ⋃ v : V, ({ω : Ω | v ∈ S ω} ×ˢ ({v} : Set V)) := by
    ext ⟨ω, v⟩; simp
  have hdisj : Pairwise fun u v : V ↦
      Disjoint ({ω : Ω | u ∈ S ω} ×ˢ ({u} : Set V)) ({ω : Ω | v ∈ S ω} ×ˢ ({v} : Set V)) := by
    intro u v huv; rw [Set.disjoint_left]; rintro ⟨_, _⟩ ⟨_, h1⟩ ⟨_, h2⟩
    simp only [Set.mem_singleton_iff] at h1 h2; exact huv (h1.symm.trans h2)
  have hmeas_prod : (P.prod μV) {p : Ω × V | p.2 ∈ S p.1} =
      ∑ v : V, P {ω : Ω | v ∈ S ω} * (Fintype.card V : ℝ≥0∞)⁻¹ := by
    rw [hunion, measure_iUnion hdisj fun v ↦ (hS v).prod (measurableSet_singleton v), tsum_fintype]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Measure.prod_prod]
    simp [μV, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ v)]
  have hreal_prod : uniformRootProb P (fun ω ↦ (S ω : Set V)) =
      ∑ v : V, P.real {ω : Ω | v ∈ S ω} * (Fintype.card V : ℝ)⁻¹ := by
    rw [uniformRootProb_def, Measure.real]
    have hset_coe : {p : Ω × V | p.2 ∈ (S p.1 : Set V)} = {p : Ω × V | p.2 ∈ S p.1} := rfl
    rw [hset_coe]
    change ((P.prod μV) {p : Ω × V | p.2 ∈ S p.1}).toReal = _
    rw [hmeas_prod, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun v _ ↦ by simp [Measure.real]
    · exact fun v _ ↦ ENNReal.mul_ne_top (measure_ne_top P _) (ENNReal.inv_ne_top.mpr (by simp))
  have hcard_sum : ∀ ω : Ω, ((S ω).card : ℝ) / Fintype.card V =
      ∑ v : V, ({ω' : Ω | v ∈ S ω'}.indicator (1 : Ω → ℝ) ω) * (Fintype.card V : ℝ)⁻¹ := by
    intro ω; rw [← Finset.sum_mul, div_eq_mul_inv]; congr 1
    have h1 : ∀ v : V, ({ω' : Ω | v ∈ S ω'}.indicator (1 : Ω → ℝ) ω) =
        if v ∈ S ω then 1 else 0 := fun v ↦ by by_cases hv : v ∈ S ω <;> simp [hv]
    simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, nsmul_eq_mul, mul_one]
  have hint_term : ∀ v : V, Integrable
      (fun ω ↦ ({ω' : Ω | v ∈ S ω'}.indicator (1 : Ω → ℝ) ω) * (Fintype.card V : ℝ)⁻¹) P :=
    fun v ↦
      ((integrable_indicator_iff (hS v)).mpr (integrable_const (1 : ℝ)).integrableOn).mul_const _
  have hint_sum : ∀ s : Finset V,
      Integrable (fun ω ↦ ∑ v ∈ s,
        ({ω' : Ω | v ∈ S ω'}.indicator (1 : Ω → ℝ) ω) * (Fintype.card V : ℝ)⁻¹) P ∧
      ∫ ω, ∑ v ∈ s,
        ({ω' : Ω | v ∈ S ω'}.indicator (1 : Ω → ℝ) ω) * (Fintype.card V : ℝ)⁻¹ ∂P =
      ∑ v ∈ s, ∫ ω,
        ({ω' : Ω | v ∈ S ω'}.indicator (1 : Ω → ℝ) ω) * (Fintype.card V : ℝ)⁻¹ ∂P := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have hsum_fn : (fun ω ↦ ∑ v ∈ insert a s,
            ({ω' : Ω | v ∈ S ω'}.indicator (1 : Ω → ℝ) ω) * (Fintype.card V : ℝ)⁻¹) =
            fun ω ↦ ({ω' : Ω | a ∈ S ω'}.indicator (1 : Ω → ℝ) ω) * (Fintype.card V : ℝ)⁻¹ +
              ∑ v ∈ s, ({ω' : Ω | v ∈ S ω'}.indicator (1 : Ω → ℝ) ω) *
                (Fintype.card V : ℝ)⁻¹ := by
          ext ω; exact Finset.sum_insert ha
        rw [hsum_fn, Finset.sum_insert ha]
        exact ⟨(hint_term a).add ih.1, (integral_add (hint_term a) ih.1).trans (by rw [ih.2])⟩
  rw [hreal_prod]; simp_rw [hcard_sum]; rw [(hint_sum Finset.univ).2]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [integral_mul_const, integral_indicator_one (hS v)]

/-- **Assumption 2.1 (`assumption-MLWC`)**: Marked local-weak convergence in probability of
`((G_n, m_n))` to `\mu` together with the `\mu`-continuity condition `\mu(\partial E_R^P) = 0`
for every `R \ge 0`. -/
def AssumptionMLWC {M : Type u} [MetricSpace M]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P_prob : ∀ n, Measure (Ω n))
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, Ω n → SimpleGraph (V n)) (m : ∀ n, Ω n → V n → M)
    (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) : Prop :=
  TendstoWeakInProb P_prob (fun n ω ↦ empiricalMarkedMeasure (G n ω) (m n ω)) μ ∧
  ∀ R : ℕ, MeasurableSet (survivalEvent P hP R) ∧
    (μ : Measure (MarkedRootedGraphClass M)) (frontier (survivalEvent P hP R)) = 0

theorem assumptionMLWC_def {M : Type u} [MetricSpace M]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P_prob : ∀ n, Measure (Ω n))
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, Ω n → SimpleGraph (V n)) (m : ∀ n, Ω n → V n → M)
    (μ : ProbabilityMeasure (MarkedRootedGraphClass M))
    (P : VertexProperty.{u, 0} M) {r : ℕ} (hP : IsRLocal P r) :
    AssumptionMLWC P_prob G m μ P hP ↔
      TendstoWeakInProb P_prob (fun n ω ↦ empiricalMarkedMeasure (G n ω) (m n ω)) μ ∧
      ∀ R : ℕ, MeasurableSet (survivalEvent P hP R) ∧
        (μ : Measure (MarkedRootedGraphClass M)) (frontier (survivalEvent P hP R)) = 0 := by
  unfold AssumptionMLWC; rfl

@[simp]
theorem assumptionMLWC_iff {M : Type u} [MetricSpace M]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)}
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P : VertexProperty.{u, 0} M} {r : ℕ} {hP : IsRLocal P r} :
    AssumptionMLWC P_prob G m μ P hP ↔
      TendstoWeakInProb P_prob (fun n ω ↦ empiricalMarkedMeasure (G n ω) (m n ω)) μ ∧
      ∀ R : ℕ, MeasurableSet (survivalEvent P hP R) ∧
        (μ : Measure (MarkedRootedGraphClass M)) (frontier (survivalEvent P hP R)) = 0 := by
  unfold AssumptionMLWC; rfl

/-- **Condition 2.3 (`cond:core`, Almost-locality for the surviving core)**:
`\lim_{R \to \infty} \limsup_{n \to \infty}
\mathbb{P}(o_n \in V_R(G_n, m_n; P) \setminus \mathcal{CS}_{P, n}) = 0`. -/
def ConditionCore {M : Type u}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P_prob : ∀ n, Measure (Ω n))
    {V : ℕ → Type} [∀ n, Fintype (V n)]
    (G : ∀ n, Ω n → SimpleGraph (V n)) (m : ∀ n, Ω n → V n → M)
    (P : VertexProperty.{u, 0} M) : Prop :=
  Tendsto
    (fun R ↦ Filter.limsup
      (fun n ↦ uniformRootProb (P_prob n)
        (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
          (survivingCoreFinset P (G n ω) (m n ω) : Set (V n))))
      atTop)
    atTop (nhds 0)

theorem conditionCore_def {M : Type u}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P_prob : ∀ n, Measure (Ω n))
    {V : ℕ → Type} [∀ n, Fintype (V n)]
    (G : ∀ n, Ω n → SimpleGraph (V n)) (m : ∀ n, Ω n → V n → M)
    (P : VertexProperty.{u, 0} M) :
    ConditionCore P_prob G m P ↔
      Tendsto
        (fun R ↦ Filter.limsup
          (fun n ↦ uniformRootProb (P_prob n)
            (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
              (survivingCoreFinset P (G n ω) (m n ω) : Set (V n))))
          atTop)
        atTop (nhds 0) := by
  unfold ConditionCore; rfl

/-- **Condition 2.4 (`cond:giant`, Almost-locality for the largest surviving component)**:
`\lim_{R \to \infty} \limsup_{n \to \infty}
\mathbb{P}(o_n \in V_R(G_n, m_n; P) \setminus \mathcal{C}_{P, n, (1)}) = 0`. -/
def ConditionGiant {M : Type u}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P_prob : ∀ n, Measure (Ω n))
    {V : ℕ → Type} [∀ n, Fintype (V n)]
    (G : ∀ n, Ω n → SimpleGraph (V n)) (m : ∀ n, Ω n → V n → M)
    (P : VertexProperty.{u, 0} M) : Prop :=
  Tendsto
    (fun R ↦ Filter.limsup
      (fun n ↦ uniformRootProb (P_prob n)
        (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
          (survivingComponent P (G n ω) (m n ω) 1 : Set (V n))))
      atTop)
    atTop (nhds 0)

theorem conditionGiant_def {M : Type u}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P_prob : ∀ n, Measure (Ω n))
    {V : ℕ → Type} [∀ n, Fintype (V n)]
    (G : ∀ n, Ω n → SimpleGraph (V n)) (m : ∀ n, Ω n → V n → M)
    (P : VertexProperty.{u, 0} M) :
    ConditionGiant P_prob G m P ↔
      Tendsto
        (fun R ↦ Filter.limsup
          (fun n ↦ uniformRootProb (P_prob n)
            (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
              (survivingComponent P (G n ω) (m n ω) 1 : Set (V n))))
          atTop)
        atTop (nhds 0) := by
  unfold ConditionGiant; rfl

/-- Condition 2.4 implies Condition 2.3 because
`\mathcal{C}_{P, n, (1)} \subseteq \mathcal{CS}_{P, n}`. -/
theorem ConditionGiant.conditionCore {M : Type u}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)]
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {P : VertexProperty.{u, 0} M}
    (hgiant : ConditionGiant P_prob G m P) : ConditionCore P_prob G m P := by
  have hle_n : ∀ R n,
      uniformRootProb (P_prob n)
        (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
          (survivingCoreFinset P (G n ω) (m n ω) : Set (V n))) ≤
      uniformRootProb (P_prob n)
        (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
          (survivingComponent P (G n ω) (m n ω) 1 : Set (V n))) := fun R n ↦
    uniformRootProb_mono (P_prob n) fun ω v hv ↦ by
      simp only [Set.mem_sdiff, Finset.mem_coe] at hv ⊢
      exact ⟨hv.1, fun h1 ↦
        hv.2 (survivingComponent_subset_survivingCoreFinset P (G n ω) (m n ω) 1 h1)⟩
  have hle_R : ∀ R,
      Filter.limsup (fun n ↦ uniformRootProb (P_prob n)
        (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
          (survivingCoreFinset P (G n ω) (m n ω) : Set (V n)))) atTop ≤
      Filter.limsup (fun n ↦ uniformRootProb (P_prob n)
        (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
          (survivingComponent P (G n ω) (m n ω) 1 : Set (V n)))) atTop := by
    intro R
    let f₁ : ℕ → ℝ := fun n ↦ uniformRootProb (P_prob n)
      (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
        (survivingCoreFinset P (G n ω) (m n ω) : Set (V n)))
    let f₂ : ℕ → ℝ := fun n ↦ uniformRootProb (P_prob n)
      (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
        (survivingComponent P (G n ω) (m n ω) 1 : Set (V n)))
    exact Filter.limsup_le_limsup (f := (atTop : Filter ℕ)) (u := f₁) (v := f₂)
      (Eventually.of_forall (hle_n R))
      ⟨(0 : ℝ), fun _ ha ↦ by
        obtain ⟨k, hk⟩ := (eventually_map.mp ha).exists
        exact (uniformRootProb_nonneg (P_prob k) _).trans hk⟩
      ⟨(1 : ℝ),
        eventually_map.mpr (Eventually.of_forall fun k ↦ uniformRootProb_le_one (P_prob k) _)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgiant (fun R ↦ ?_) hle_R
  let f₁ : ℕ → ℝ := fun n ↦ uniformRootProb (P_prob n)
    (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
      (survivingCoreFinset P (G n ω) (m n ω) : Set (V n)))
  exact le_limsup_of_frequently_le (f := (atTop : Filter ℕ)) (u := f₁)
    (Frequently.of_forall fun k ↦ uniformRootProb_nonneg (P_prob k) _)
    ⟨(1 : ℝ), eventually_map.mpr (Eventually.of_forall fun k ↦ uniformRootProb_le_one (P_prob k) _)⟩

private lemma condition_iff_integral_of_subset {M : Type u}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {P : VertexProperty.{u, 0} M}
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (B : ∀ n, Ω n → Finset (V n))
    (hB_sub : ∀ n ω R, B n ω ⊆ cascadeFinset P (G n ω) (m n ω) R)
    (hmeas_B : ∀ n (v : V n), MeasurableSet {ω | v ∈ B n ω}) :
    Tendsto
      (fun R ↦ Filter.limsup (fun n ↦ uniformRootProb (P_prob n)
        (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \ (B n ω : Set (V n))))
        atTop)
      atTop (nhds 0) ↔
    Tendsto
      (fun R ↦ Filter.limsup (fun n ↦ ∫ ω,
        (((cascadeFinset P (G n ω) (m n ω) R).card - (B n ω).card : ℕ) : ℝ) / (n : ℝ)
        ∂(P_prob n)) atTop)
      atTop (nhds 0) := by
  classical
  have heq : ∀ R,
      Filter.limsup (fun n ↦ uniformRootProb (P_prob n)
        (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \ (B n ω : Set (V n))))
        atTop =
      Filter.limsup (fun n ↦ ∫ ω,
        (((cascadeFinset P (G n ω) (m n ω) R).card - (B n ω).card : ℕ) : ℝ) / (n : ℝ)
        ∂(P_prob n)) atTop := fun R ↦
    Filter.limsup_congr (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hset : ∀ ω, ((cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \ (B n ω : Set (V n))) =
          ((cascadeFinset P (G n ω) (m n ω) R \ B n ω : Finset (V n)) : Set (V n)) := fun ω ↦ by
        simp [Finset.coe_sdiff]
      simp_rw [hset]
      rw [uniformRootProb_eq_integral_card_div (P_prob n) _ fun v ↦ ?_, hcard n hn]
      · exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only
          rw [Finset.card_sdiff_of_subset (hB_sub n ω R)])
      · have heq_sdiff : {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R \ B n ω} =
            {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R} \ {ω | v ∈ B n ω} := by
          ext ω; simp
        rw [heq_sdiff]
        exact (hmeas_cas n R v).diff (hmeas_B n v)⟩)
  simp only [heq]

/-- Integral characterization of Condition 2.3 when `|V_n| = n` for `n \ge 1`. -/
theorem conditionCore_iff_integral {M : Type u}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {P : VertexProperty.{u, 0} M}
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (hmeas_core : ∀ n (v : V n), MeasurableSet {ω | v ∈ survivingCoreFinset P (G n ω) (m n ω)}) :
    ConditionCore P_prob G m P ↔
      Tendsto
        (fun R ↦ Filter.limsup
          (fun n ↦ ∫ ω,
            (discrepancyCount (corePartition P (G n ω) (m n ω))
              (cascadeFinset P (G n ω) (m n ω) R) : ℝ) / (n : ℝ) ∂(P_prob n))
          atTop)
        atTop (nhds 0) := by
  simp_rw [discrepancyCount_corePartition_eq_sub]
  exact (conditionCore_def P_prob G m P).trans
    (condition_iff_integral_of_subset hcard hmeas_cas _
      (fun n ω R ↦ survivingCoreFinset_subset_cascadeFinset P (G n ω) (m n ω) R) hmeas_core)

/-- Integral characterization of Condition 2.4 when `|V_n| = n` for `n \ge 1`. -/
theorem conditionGiant_iff_integral {M : Type u}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {P : VertexProperty.{u, 0} M}
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (hmeas_comp : ∀ n i (v : V n),
      MeasurableSet {ω | v ∈ survivingComponent P (G n ω) (m n ω) i}) :
    ConditionGiant P_prob G m P ↔
      Tendsto
        (fun R ↦ Filter.limsup
          (fun n ↦ ∫ ω,
            (discrepancyCount (componentPartition P (G n ω) (m n ω))
              (cascadeFinset P (G n ω) (m n ω) R) : ℝ) / (n : ℝ) ∂(P_prob n))
          atTop)
        atTop (nhds 0) := by
  simp_rw [discrepancyCount_componentPartition_eq_sub]
  exact (conditionGiant_def P_prob G m P).trans
    (condition_iff_integral_of_subset hcard hmeas_cas _
      (fun n ω R ↦ survivingComponent_subset_cascadeFinset P (G n ω) (m n ω) 1 R)
      fun n ↦ hmeas_comp n 1)

/-- Two-parameter small-o in probability `\Delta_{R, n} = o_{R, n, \mathbb{P}}(1)`: for every
`\varepsilon > 0`,
`\lim_{R \to \infty} \limsup_{n \to \infty} \mathbb{P}(|\Delta_{R, n}| > \varepsilon) = 0`. -/
def IsSmallOProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P_prob : ∀ n, Measure (Ω n)) (Δ : ℕ → ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto
      (fun R ↦ Filter.limsup (fun n ↦ (P_prob n).real {ω | ε < |Δ R n ω|}) atTop)
      atTop (nhds 0)

theorem isSmallOProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P_prob : ∀ n, Measure (Ω n)) (Δ : ℕ → ∀ n, Ω n → ℝ) :
    IsSmallOProb P_prob Δ ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto
          (fun R ↦ Filter.limsup (fun n ↦ (P_prob n).real {ω | ε < |Δ R n ω|}) atTop)
          atTop (nhds 0) := by
  unfold IsSmallOProb; rfl

end UniformRootAndConditions

end Papers.arxiv_2609_16242
