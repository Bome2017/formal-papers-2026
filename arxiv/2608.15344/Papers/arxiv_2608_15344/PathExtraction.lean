module

public import Mathlib.Probability.Independence.Conditional
public import TauCeti.MeasureTheory.MeasurableSpace.List
public import Papers.arxiv_2608_15344.AlgebraicDecoder
public import Papers.arxiv_2608_15344.Dynamics
public import Papers.arxiv_2608_15344.SkorokhodBorel

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanlin Qu, Peter Glynn, "A Harris recurrent
   continuous-time Markov process without wide-sense regenerative structure", arXiv:2608.15344,
   https://arxiv.org/abs/2608.15344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Wide-Sense Regeneration and Pathwise Vertex/Jump-Time Extraction

This module formalizes Definition 2 (`\label{def:regeneration}`, wide-sense regeneration) and the
pathwise vertex, jump-time, and completed-path extraction maps of Section 6.3
(`\subsection{Measurability in Proposition \ref{prop_rigidity}}`) in Yanlin Qu and Peter Glynn,
*A Harris recurrent continuous-time Markov process without wide-sense regenerative structure*
(`arXiv:2608.15344`), under standard Lean axioms.

## Main declarations

- **Wide-sense regeneration (Definition 2)**: `natSkorokhodFiltration`,
  `natSkorokhodFiltration_def`, `natSkorokhodFiltration_le`, `IsRandomizedStoppingTime`,
  `isRandomizedStoppingTime_def`, `isRandomizedStoppingTime_iff_condExp`,
  `isRandomizedStoppingTime_iff_condIndep`, `IsRandomizedStoppingTime.measurable`,
  `IsWideSenseRegenerative`, `isWideSenseRegenerative_def`.
- **Pathwise vertex, jump-time, and completed-path extraction (Section 6.3)**: `pathStepData`,
  `measurable_pathStepData`, `pathStepData_constructPath`, `pathJumpCount`,
  `measurable_pathJumpCount`, `completedVertexPath`, `measurable_completedVertexPath`,
  `completedVertexPath_constructPath`, `completedVertexPath_props`.

## Source correspondence

- Specification file: `aap-template.tex`
  - `\label{def:regeneration}` (Section 1, Definition 2): `natSkorokhodFiltration`,
    `natSkorokhodFiltration_le`, `IsRandomizedStoppingTime`, `IsWideSenseRegenerative`.
  - `\label{sec_details}` (Section 6.3): `pathStepData`, `measurable_pathStepData`,
    `pathStepData_constructPath`, `pathJumpCount`, `measurable_pathJumpCount`,
    `completedVertexPath`, `measurable_completedVertexPath`, `completedVertexPath_constructPath`,
    `completedVertexPath_props`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15344

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

attribute [local instance] instMetricSpaceStateSpace

/-! ### Definition 2: Wide-Sense Regeneration -/

/-- Raw natural filtration $\mathcal{F}_t^X = \sigma(X(s) : 0 \le s \le t)$ of a càdlàg
process $X$ on a measurable space $\Omega$. -/
@[instance_reducible]
def natSkorokhodFiltration {Ω S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (X : Ω → ProbabilityTheory.SkorokhodSpace S) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s ≤ t, MeasurableSpace.comap (fun ω ↦ X ω s) inferInstance

/-- Unfolding characterization of `natSkorokhodFiltration`. -/
theorem natSkorokhodFiltration_def {Ω S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (X : Ω → ProbabilityTheory.SkorokhodSpace S) (t : ℝ≥0) :
    natSkorokhodFiltration X t =
      ⨆ s ≤ t, MeasurableSpace.comap (fun ω ↦ X ω s) inferInstance := by
  dsimp [natSkorokhodFiltration]

/-- Every $\mathcal{F}_t^X$ is a sub-$\sigma$-algebra of the ambient $\sigma$-algebra on
$\Omega$ whenever $X$ is measurable. -/
theorem natSkorokhodFiltration_le {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {X : Ω → ProbabilityTheory.SkorokhodSpace S} (hX : Measurable X) (t : ℝ≥0) :
    natSkorokhodFiltration X t ≤ mΩ :=
  iSup₂_le fun s _ ↦ measurable_iff_comap_le.mp ((measurable_skorokhod_eval s).comp hX)

/-- A finite $\mathbb{R}_{\ge 0}$-valued random time $R$ on $(\Omega, \mathcal{F}, P)$ is a
randomized stopping time for a càdlàg process $X$ if $R$ is measurable and, for every
$t \ge 0$, $\{R \le t\}$ is conditionally independent of $\sigma(X)$ given
$\mathcal{F}_t^X = \sigma(X(s) : 0 \le s \le t)$. -/
def IsRandomizedStoppingTime {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ProbabilityTheory.SkorokhodSpace S) (hX : Measurable X)
    (R : Ω → ℝ≥0) : Prop :=
  Measurable R ∧
    ∀ (t : ℝ≥0) (A B : Set Ω),
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ R ω ≤ t) inferInstance] A →
      MeasurableSet[MeasurableSpace.comap X inferInstance] B →
      (condExpL1 (natSkorokhodFiltration_le hX t) P ((A ∩ B).indicator fun _ ↦ (1 : ℝ)) :
          Ω → ℝ) =ᵐ[P]
        (condExpL1 (natSkorokhodFiltration_le hX t) P (A.indicator fun _ ↦ (1 : ℝ)) :
          Ω → ℝ) *
        (condExpL1 (natSkorokhodFiltration_le hX t) P (B.indicator fun _ ↦ (1 : ℝ)) :
          Ω → ℝ)

/-- Unfolding characterization of `IsRandomizedStoppingTime`. -/
theorem isRandomizedStoppingTime_def {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ProbabilityTheory.SkorokhodSpace S) (hX : Measurable X)
    (R : Ω → ℝ≥0) :
    IsRandomizedStoppingTime P X hX R ↔
      Measurable R ∧
        ∀ (t : ℝ≥0) (A B : Set Ω),
          MeasurableSet[MeasurableSpace.comap (fun ω ↦ R ω ≤ t) inferInstance] A →
          MeasurableSet[MeasurableSpace.comap X inferInstance] B →
          (condExpL1 (natSkorokhodFiltration_le hX t) P ((A ∩ B).indicator fun _ ↦ (1 : ℝ)) :
              Ω → ℝ) =ᵐ[P]
            (condExpL1 (natSkorokhodFiltration_le hX t) P (A.indicator fun _ ↦ (1 : ℝ)) :
              Ω → ℝ) *
            (condExpL1 (natSkorokhodFiltration_le hX t) P (B.indicator fun _ ↦ (1 : ℝ)) :
              Ω → ℝ) :=
  Iff.rfl

/-- Conditional-expectation characterization of `IsRandomizedStoppingTime` in terms of
`P⟦· | natSkorokhodFiltration X t⟧`. -/
theorem isRandomizedStoppingTime_iff_condExp {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ProbabilityTheory.SkorokhodSpace S) (hX : Measurable X)
    (R : Ω → ℝ≥0) :
    IsRandomizedStoppingTime P X hX R ↔
      Measurable R ∧
        ∀ (t : ℝ≥0) (A B : Set Ω),
          MeasurableSet[MeasurableSpace.comap (fun ω ↦ R ω ≤ t) inferInstance] A →
          MeasurableSet[MeasurableSpace.comap X inferInstance] B →
          P⟦A ∩ B | natSkorokhodFiltration X t⟧ =ᵐ[P]
            P⟦A | natSkorokhodFiltration X t⟧ * P⟦B | natSkorokhodFiltration X t⟧ := by
  refine and_congr_right fun _ ↦ forall₃_congr fun t A B ↦ forall₂_congr fun _ _ ↦ ?_
  have hAB : P⟦A ∩ B | natSkorokhodFiltration X t⟧ =ᵐ[P]
      (condExpL1 (natSkorokhodFiltration_le hX t) P ((A ∩ B).indicator fun _ ↦ (1 : ℝ)) :
        Ω → ℝ) :=
    condExp_ae_eq_condExpL1 (natSkorokhodFiltration_le hX t) _
  have hA : P⟦A | natSkorokhodFiltration X t⟧ =ᵐ[P]
      (condExpL1 (natSkorokhodFiltration_le hX t) P (A.indicator fun _ ↦ (1 : ℝ)) : Ω → ℝ) :=
    condExp_ae_eq_condExpL1 (natSkorokhodFiltration_le hX t) _
  have hB : P⟦B | natSkorokhodFiltration X t⟧ =ᵐ[P]
      (condExpL1 (natSkorokhodFiltration_le hX t) P (B.indicator fun _ ↦ (1 : ℝ)) : Ω → ℝ) :=
    condExp_ae_eq_condExpL1 (natSkorokhodFiltration_le hX t) _
  constructor
  · intro h
    filter_upwards [hAB, hA, hB, h] with ω hab ha hb heq
    simp only [Pi.mul_apply] at heq ⊢
    rw [hab, ha, hb, heq]
  · intro h
    filter_upwards [hAB, hA, hB, h] with ω hab ha hb heq
    simp only [Pi.mul_apply] at heq ⊢
    rw [← hab, ← ha, ← hb]
    exact heq

/-- On a standard Borel space, `IsRandomizedStoppingTime` agrees with Mathlib's kernel-based
`ProbabilityTheory.CondIndep`. -/
theorem isRandomizedStoppingTime_iff_condIndep {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω]
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ProbabilityTheory.SkorokhodSpace S) (hX : Measurable X)
    (R : Ω → ℝ≥0) :
    IsRandomizedStoppingTime P X hX R ↔
      Measurable R ∧
        ∀ t : ℝ≥0,
          ProbabilityTheory.CondIndep
            (natSkorokhodFiltration X t)
            (MeasurableSpace.comap (fun ω ↦ R ω ≤ t) inferInstance)
            (MeasurableSpace.comap X inferInstance)
            (natSkorokhodFiltration_le hX t) P := by
  rw [isRandomizedStoppingTime_iff_condExp]
  refine and_congr_right fun hR ↦ forall_congr' fun t ↦ ?_
  have hRt : Measurable (fun ω ↦ R ω ≤ t) := measurable_to_countable' fun p ↦ by
    by_cases hp : p
    · have heq : (fun ω ↦ R ω ≤ t) ⁻¹' {p} = R ⁻¹' Set.Iic t := by
        ext ω; simp [hp]
      exact heq ▸ hR measurableSet_Iic
    · have heq : (fun ω ↦ R ω ≤ t) ⁻¹' {p} = (R ⁻¹' Set.Iic t)ᶜ := by
        ext ω; simp [hp]
      exact heq ▸ (hR measurableSet_Iic).compl
  rw [ProbabilityTheory.condIndep_iff _ _ _ (natSkorokhodFiltration_le hX t)
    hRt.comap_le hX.comap_le P]

/-- A randomized stopping time is measurable. -/
theorem IsRandomizedStoppingTime.measurable {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ProbabilityTheory.SkorokhodSpace S} {hX : Measurable X}
    {R : Ω → ℝ≥0} (hR : IsRandomizedStoppingTime P X hX R) :
    Measurable R :=
  hR.1

section
universe u

/-- Definition 2: a path law $P_x$ on $D([0, \infty), S)$ is
wide-sense regenerative if there exist a probability space $(\Omega, \mathcal{F}, P)$, a càdlàg
process $X$ with law $P_x$, and randomized stopping times $0 \le R_0 < R_1 < \dots < \infty$ such
that $\Theta_{R_n} X \perp R_n$ and $\Theta_{R_n} X \stackrel{d}{=} \Theta_{R_0} X$ for every
$n \ge 0$. -/
def IsWideSenseRegenerative {S : Type u} [PseudoMetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S]
    (Px : Measure (ProbabilityTheory.SkorokhodSpace S)) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : Ω → ProbabilityTheory.SkorokhodSpace S) (hX : Measurable X)
    (R : ℕ → Ω → ℝ≥0),
    Measure.map X P = Px ∧
    (∀ ω : Ω, StrictMono (fun n : ℕ ↦ R n ω)) ∧
    (∀ n : ℕ, IsRandomizedStoppingTime P X hX (R n)) ∧
    (∀ n : ℕ, ProbabilityTheory.IndepFun (fun ω ↦ shiftSkorokhod (R n ω) (X ω)) (R n) P) ∧
    (∀ n : ℕ,
      Measure.map (fun ω ↦ shiftSkorokhod (R n ω) (X ω)) P =
        Measure.map (fun ω ↦ shiftSkorokhod (R 0 ω) (X ω)) P)

/-- Unfolding characterization of `IsWideSenseRegenerative`. -/
theorem isWideSenseRegenerative_def {S : Type u} [PseudoMetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (Px : Measure (ProbabilityTheory.SkorokhodSpace S)) :
    IsWideSenseRegenerative Px ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : Ω → ProbabilityTheory.SkorokhodSpace S) (hX : Measurable X)
        (R : ℕ → Ω → ℝ≥0),
        Measure.map X P = Px ∧
        (∀ ω : Ω, StrictMono (fun n : ℕ ↦ R n ω)) ∧
        (∀ n : ℕ, IsRandomizedStoppingTime P X hX (R n)) ∧
        (∀ n : ℕ, ProbabilityTheory.IndepFun (fun ω ↦ shiftSkorokhod (R n ω) (X ω)) (R n) P) ∧
        (∀ n : ℕ,
          Measure.map (fun ω ↦ shiftSkorokhod (R n ω) (X ω)) P =
            Measure.map (fun ω ↦ shiftSkorokhod (R 0 ω) (X ω)) P) :=
  Iff.rfl

end

/-! ### Section 6.3: Measurable Extraction of Vertices and Completed Paths -/

/-- Recursive extraction `(J_{n+1}(ω), V_{n+1}(ω))` from a sample path `ω : SkorokhodState`
starting at `x : StateSpace`. -/
noncomputable def pathStepData (x : StateSpace) (ω : SkorokhodState) : ℕ → ℝ × VertexSpace
  | 0 => (remTime x, (ω (Real.toNNReal (remTime x))).1.2)
  | n + 1 =>
    let prev := pathStepData x ω n
    let prevV := if n = 0 then x.1.2 else (pathStepData x ω (n - 1)).2
    let tNext := prev.1 + edgeLen (prevV, prev.2)
    (tNext, (ω (Real.toNNReal tNext)).1.2)

private lemma pathStepData_zero (x : StateSpace) (ω : SkorokhodState) :
    pathStepData x ω 0 = (remTime x, (ω (Real.toNNReal (remTime x))).1.2) := by
  simp [pathStepData]

private lemma pathStepData_succ (x : StateSpace) (ω : SkorokhodState) (n : ℕ) :
    pathStepData x ω (n + 1) =
      ((pathStepData x ω n).1 +
        edgeLen ((if n = 0 then x.1.2 else (pathStepData x ω (n - 1)).2),
          (pathStepData x ω n).2),
        (ω (Real.toNNReal ((pathStepData x ω n).1 +
          edgeLen ((if n = 0 then x.1.2 else (pathStepData x ω (n - 1)).2),
            (pathStepData x ω n).2)))).1.2) := by
  simp [pathStepData]

/-- Borel measurability of `(J_{n+1}(ω), V_{n+1}(ω))` as a function of `ω : SkorokhodState`. -/
theorem measurable_pathStepData (x : StateSpace) (n : ℕ) :
    Measurable (fun ω : SkorokhodState ↦ pathStepData x ω n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have hfn : (fun ω : SkorokhodState ↦ pathStepData x ω 0) =
          fun ω ↦ (remTime x, (ω (Real.toNNReal (remTime x))).1.2) :=
        funext fun ω ↦ pathStepData_zero x ω
      rw [hfn]
      have hm_eval : Measurable
          (fun ω : SkorokhodState ↦ ω (Real.toNNReal (remTime x))) :=
        measurable_skorokhod_eval (Real.toNNReal (remTime x))
      exact measurable_const.prodMk
        ((measurable_snd (α := VertexSpace) (β := VertexSpace)).comp
          ((measurable_fst (α := VertexSpace × VertexSpace) (β := CircleSpace)).comp
            hm_eval))
    | succ m =>
      have hm := ih m (Nat.lt_succ_self m)
      have hprevV : Measurable
          (fun ω : SkorokhodState ↦ if m = 0 then x.1.2 else (pathStepData x ω (m - 1)).2) := by
        cases m with
        | zero => exact measurable_const
        | succ k =>
          exact (measurable_snd (α := ℝ) (β := VertexSpace)).comp (ih k (by omega))
      let timeReal : SkorokhodState → ℝ := fun ω ↦
        (pathStepData x ω m).1 +
          edgeLen ((if m = 0 then x.1.2 else (pathStepData x ω (m - 1)).2),
            (pathStepData x ω m).2)
      have htNext : Measurable timeReal :=
        (measurable_fst.comp hm).add
          (measurable_edgeLen.comp (hprevV.prodMk (measurable_snd.comp hm)))
      have htime : Measurable (fun ω : SkorokhodState ↦ Real.toNNReal (timeReal ω)) :=
        measurable_real_toNNReal.comp htNext
      have hm_eval : Measurable (fun ω : SkorokhodState ↦ ω (Real.toNNReal (timeReal ω))) :=
        measurable_skorokhod_eval_prod.comp (measurable_id.prodMk htime)
      have hfn : (fun ω : SkorokhodState ↦ pathStepData x ω (m + 1)) =
          fun ω ↦ (timeReal ω, (ω (Real.toNNReal (timeReal ω))).1.2) :=
        funext fun ω ↦ pathStepData_succ x ω m
      rw [hfn]
      exact htNext.prodMk
        ((measurable_snd (α := VertexSpace) (β := VertexSpace)).comp
          ((measurable_fst (α := VertexSpace × VertexSpace) (β := CircleSpace)).comp
            hm_eval))

/-- On `constructPath x V`, `pathStepData` recovers
`(jumpTime x V (n + 1), vertexAt x V (n + 1))`. -/
theorem pathStepData_constructPath (x : StateSpace) (V : ℕ → VertexSpace) (n : ℕ) :
    pathStepData x (constructPath x V) n = (jumpTime x V (n + 1), vertexAt x V (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h1 := pathEval_jumpTime_succ x V 0
      rw [jumpTime_one] at h1
      have hcoe : ((Real.toNNReal (remTime x) : ℝ≥0) : ℝ) = remTime x :=
        Real.coe_toNNReal _ (remTime_pos x).le
      have heval : (constructPath x V (Real.toNNReal (remTime x))).1.2 = vertexAt x V 1 := by
        rw [constructPath_apply, hcoe]; exact congrArg (fun s : StateSpace ↦ s.1.2) h1
      rw [pathStepData_zero, jumpTime_one]
      exact Prod.ext rfl heval
    | succ m =>
      have ihm := ih m (Nat.lt_succ_self m)
      have hprevV : (if m = 0 then x.1.2 else (pathStepData x (constructPath x V) (m - 1)).2) =
          vertexAt x V m := by
        cases m with | zero => simp | succ k => simp [ih k (by omega)]
      have htNext : (pathStepData x (constructPath x V) m).1 +
          edgeLen ((if m = 0 then x.1.2 else (pathStepData x (constructPath x V) (m - 1)).2),
            (pathStepData x (constructPath x V) m).2) = jumpTime x V (m + 2) := by
        rw [ihm, hprevV, jumpTime_succ_succ]
      have hnonneg : 0 ≤ jumpTime x V (m + 2) :=
        ((jumpTime_strictMono x V).monotone (Nat.zero_le (m + 2))).trans' (by simp)
      have hcoe : ((Real.toNNReal (jumpTime x V (m + 2)) : ℝ≥0) : ℝ) = jumpTime x V (m + 2) :=
        Real.coe_toNNReal _ hnonneg
      have heval : (constructPath x V (Real.toNNReal (jumpTime x V (m + 2)))).1.2 =
          vertexAt x V (m + 2) := by
        rw [constructPath_apply, hcoe]
        exact congrArg (fun s : StateSpace ↦ s.1.2) (pathEval_jumpTime_succ x V (m + 1))
      rw [pathStepData_succ]
      refine Prod.ext htNext ?_
      rw [htNext]; exact heval

private noncomputable def pathJumpTime (x : StateSpace) (ω : SkorokhodState) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (pathStepData x ω (n - 1)).1

private noncomputable def pathSampledVertex (x : StateSpace) (ω : SkorokhodState) (n : ℕ) :
    VertexSpace :=
  if n = 0 then x.1.2 else (pathStepData x ω (n - 1)).2

private lemma measurable_pathJumpTime (x : StateSpace) (n : ℕ) :
    Measurable (fun ω : SkorokhodState ↦ pathJumpTime x ω n) := by
  cases n with
  | zero => exact measurable_const
  | succ m =>
    exact (measurable_fst (α := ℝ) (β := VertexSpace)).comp (measurable_pathStepData x m)

private lemma measurable_pathSampledVertex (x : StateSpace) (n : ℕ) :
    Measurable (fun ω : SkorokhodState ↦ pathSampledVertex x ω n) := by
  cases n with
  | zero => exact measurable_const
  | succ m =>
    exact (measurable_snd (α := ℝ) (β := VertexSpace)).comp (measurable_pathStepData x m)

private lemma pathJumpTime_constructPath (x : StateSpace) (V : ℕ → VertexSpace) (n : ℕ) :
    pathJumpTime x (constructPath x V) n = jumpTime x V n := by
  cases n with
  | zero => simp [pathJumpTime]
  | succ m => simp [pathJumpTime, pathStepData_constructPath]

private lemma pathSampledVertex_constructPath (x : StateSpace) (V : ℕ → VertexSpace) (n : ℕ) :
    pathSampledVertex x (constructPath x V) n = vertexAt x V n := by
  cases n with
  | zero => simp [pathSampledVertex]
  | succ m => simp [pathSampledVertex, pathStepData_constructPath]

/-- Jump count $N_t(\omega) = \min\{m \ge 0 : t < J_m(\omega)\} - 1$ extracted directly from a
sample path $\omega \in D([0, \infty), \mathcal{S})$ (defaulting to `0` if unbounded). -/
noncomputable def pathJumpCount (x : StateSpace) (ω : SkorokhodState) (t : ℝ≥0) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, (t : ℝ) < pathJumpTime x ω m then Nat.find h - 1 else 0

/-- Joint Borel measurability of `pathJumpCount x`. -/
theorem measurable_pathJumpCount (x : StateSpace) :
    Measurable (fun p : SkorokhodState × ℝ≥0 ↦ pathJumpCount x p.1 p.2) := by
  classical
  let A : ℕ → Set (SkorokhodState × ℝ≥0) :=
    fun m ↦ {p : SkorokhodState × ℝ≥0 | (p.2 : ℝ) < pathJumpTime x p.1 m}
  have hA : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦
    measurableSet_lt (NNReal.continuous_coe.measurable.comp measurable_snd)
      ((measurable_pathJumpTime x m).comp measurable_fst)
  refine measurable_to_countable' fun k ↦ ?_
  cases k with
  | zero =>
    have heq : (fun p : SkorokhodState × ℝ≥0 ↦ pathJumpCount x p.1 p.2) ⁻¹' {0} =
        (⋃ m : ℕ, A m)ᶜ ∪ A 1 := by
      ext p; simp only [mem_preimage, mem_singleton_iff, pathJumpCount, mem_union, mem_compl_iff,
        mem_iUnion, A, mem_ofPred_eq]
      split_ifs with hex
      · simp only [hex, not_true_eq_false, false_or]
        have hpos : 0 < Nat.find hex := by
          by_contra! h0; have hspec := Nat.find_spec hex
          rw [Nat.le_zero.mp h0] at hspec; simp only [pathJumpTime, ↓reduceIte] at hspec
          linarith [NNReal.coe_nonneg p.2]
        exact ⟨fun h ↦ (show Nat.find hex = 1 by omega) ▸ Nat.find_spec hex,
          fun hA1 ↦ by have := Nat.find_min' hex hA1; omega⟩
      · simp [hex]
    rw [heq]; exact (MeasurableSet.iUnion hA).compl.union (hA 1)
  | succ k =>
    have heq : (fun p : SkorokhodState × ℝ≥0 ↦ pathJumpCount x p.1 p.2) ⁻¹' {k + 1} =
        A (k + 2) \ ⋃ j ∈ Finset.range (k + 2), A j := by
      ext p; simp only [mem_preimage, mem_singleton_iff, pathJumpCount, Set.mem_sdiff, A,
        mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
      split_ifs with hex
      · refine ⟨fun hsub ↦ ?_, fun ⟨hk2, hmin⟩ ↦ ?_⟩
        · have hfind : Nat.find hex = k + 2 := by omega
          exact ⟨hfind ▸ Nat.find_spec hex, fun ⟨j, hj, hAj⟩ ↦ Nat.find_min hex (hfind ▸ hj) hAj⟩
        · have hle : Nat.find hex ≤ k + 2 := Nat.find_min' hex hk2
          have hge : k + 2 ≤ Nat.find hex := by
            by_contra! hlt; exact hmin ⟨Nat.find hex, hlt, Nat.find_spec hex⟩
          omega
      · exact ⟨fun h ↦ by simp at h, fun ⟨hk2, _⟩ ↦ absurd ⟨k + 2, hk2⟩ hex⟩
    rw [heq]
    exact (hA (k + 2)).diff
      (Finset.measurableSet_biUnion (Finset.range (k + 2)) fun j _ ↦ hA j)

private lemma pathJumpCount_constructPath (x : StateSpace) (V : ℕ → VertexSpace) (t : ℝ≥0) :
    pathJumpCount x (constructPath x V) t = stepIndex x V (t : ℝ) := by
  classical
  have hex : ∃ m : ℕ, (t : ℝ) < pathJumpTime x (constructPath x V) m := by
    simp only [pathJumpTime_constructPath]; exact exists_lt_jumpTime x V (t : ℝ)
  have hfind : Nat.find hex = Nat.find (exists_lt_jumpTime x V (t : ℝ)) := by
    refine le_antisymm (Nat.find_min' hex ?_) (Nat.find_min' (exists_lt_jumpTime x V (t : ℝ)) ?_)
    · rw [pathJumpTime_constructPath]; exact Nat.find_spec (exists_lt_jumpTime x V (t : ℝ))
    · rw [← pathJumpTime_constructPath]; exact Nat.find_spec hex
  rw [stepIndex_def, pathJumpCount]
  split_ifs
  exact congrArg (· - 1) hfind

/-- Completed vertex path $\Pi_t(\omega) = (V_0(\omega), \dots, V_{N_t(\omega) - 1}(\omega))$
traversed up to time $t \ge 0$, extracted directly from a sample path $\omega$. -/
noncomputable def completedVertexPath (x : StateSpace) (ω : SkorokhodState) (t : ℝ≥0) :
    List VertexSpace :=
  (List.range (pathJumpCount x ω t)).map (fun k ↦ pathSampledVertex x ω k)

/-- Joint Borel measurability of `completedVertexPath x` into `List VertexSpace`. -/
theorem measurable_completedVertexPath (x : StateSpace) :
    Measurable (fun p : SkorokhodState × ℝ≥0 ↦ completedVertexPath x p.1 p.2) := by
  intro S hS
  have heq : (fun p : SkorokhodState × ℝ≥0 ↦ completedVertexPath x p.1 p.2) ⁻¹' S =
      ⋃ n : ℕ, {p : SkorokhodState × ℝ≥0 | pathJumpCount x p.1 p.2 = n} ∩
        ((fun (p : SkorokhodState × ℝ≥0) (i : Fin n) ↦ pathSampledVertex x p.1 i.1) ⁻¹'
          (List.ofFn ⁻¹' S)) := by
    ext p
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    have hcomp : completedVertexPath x p.1 p.2 =
        List.ofFn (fun i : Fin (pathJumpCount x p.1 p.2) ↦ pathSampledVertex x p.1 i.1) := by
      refine List.ext_getElem (by simp [completedVertexPath]) fun k hk1 hk2 ↦ ?_
      simp [completedVertexPath]
    exact ⟨fun hp ↦ ⟨pathJumpCount x p.1 p.2, rfl, by rwa [← hcomp]⟩,
      fun ⟨n, hn, hp⟩ ↦ by subst hn; rwa [hcomp]⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.inter
    ((measurable_pathJumpCount x) (measurableSet_singleton n)) ?_
  have hpi_meas : Measurable
      (fun (p : SkorokhodState × ℝ≥0) (i : Fin n) ↦ pathSampledVertex x p.1 i.1) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pathSampledVertex x i.1).comp measurable_fst
  exact hpi_meas (TauCeti.measurable_list_ofFn hS)

/-- On `constructPath x V`, `completedVertexPath x` recovers
`[vertexAt x V 0, ..., vertexAt x V (stepIndex x V t - 1)]`. -/
theorem completedVertexPath_constructPath (x : StateSpace) (V : ℕ → VertexSpace) (t : ℝ≥0) :
    completedVertexPath x (constructPath x V) t =
      (List.range (stepIndex x V (t : ℝ))).map (fun k ↦ vertexAt x V k) := by
  simp only [completedVertexPath, pathJumpCount_constructPath, pathSampledVertex_constructPath]

private lemma sum_edgeLen_vertexAt (x : StateSpace) (V : ℕ → VertexSpace) (m : ℕ) :
    (∑ i : Fin m, edgeLen (vertexAt x V i.1, vertexAt x V (i.1 + 1))) + remTime x =
      jumpTime x V (m + 1) := by
  induction m with
  | zero => simp [jumpTime_one]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [add_right_comm, ih, jumpTime_succ_succ]

/-- Path-structure invariants of `completedVertexPath x (constructPath x V) t` once at least
two transitions have occurred ($J_2 \le t$). -/
theorem completedVertexPath_props {x : StateSpace} {V : ℕ → VertexSpace} {t : ℝ≥0}
    (hinj : Function.Injective V) (havoid : ∀ k : ℕ, V k ≠ x.1.2)
    (ht2 : jumpTime x V 2 ≤ (t : ℝ)) :
    IsSimplePath (completedVertexPath x (constructPath x V) t) ∧
      (completedVertexPath x (constructPath x V) t)[0]? = some x.1.2 ∧
      (completedVertexPath x (constructPath x V) t).getLast? =
        some (constructPath x V t).1.1 ∧
      pathLength (completedVertexPath x (constructPath x V) t) + remTime x +
        elapsedTime (constructPath x V t) = (t : ℝ) ∧
      ∀ v : VertexSpace, v ∈ (completedVertexPath x (constructPath x V) t).tail →
        ∃ k : ℕ, V k = v := by
  let N := stepIndex x V (t : ℝ)
  have hN2 : 2 ≤ N := by
    have hlt := ht2.trans_lt (lt_jumpTime_stepIndex_succ x V (t : ℝ))
    by_contra! hltN
    have hmon := (jumpTime_strictMono x V).monotone (show N + 1 ≤ 2 by omega); linarith
  have hpi : completedVertexPath x (constructPath x V) t =
      (List.range N).map (fun k ↦ vertexAt x V k) := completedVertexPath_constructPath x V t
  have hv_inj : Function.Injective (vertexAt x V) := by
    intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ k =>
        rw [vertexAt_zero, vertexAt_succ] at hab
        exact absurd hab.symm (havoid k)
    | succ j =>
      cases b with
      | zero =>
        rw [vertexAt_zero, vertexAt_succ] at hab
        exact absurd hab (havoid j)
      | succ k =>
        rw [vertexAt_succ, vertexAt_succ] at hab
        exact congrArg Nat.succ (hinj hab)
  have hnodup : (completedVertexPath x (constructPath x V) t).Nodup := by
    rw [hpi]; exact List.nodup_range.map hv_inj
  have hlen : (completedVertexPath x (constructPath x V) t).length = N := by simp [hpi]
  have hinit : (completedVertexPath x (constructPath x V) t)[0]? = some x.1.2 := by
    have h0 : 0 < N := by omega
    simp [hpi, h0]
  have hne_nil : completedVertexPath x (constructPath x V) t ≠ [] := by
    intro hnil; rw [hnil] at hlen; simp at hlen; omega
  have hlo : jumpTime x V N ≤ (t : ℝ) := jumpTime_stepIndex_le (NNReal.coe_nonneg t)
  have hhi : (t : ℝ) < jumpTime x V (N + 1) := lt_jumpTime_stepIndex_succ x V (t : ℝ)
  have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ N)).symm
  have heval : constructPath x V t =
      ((vertexAt x V (N - 1), vertexAt x V N),
        ((((t : ℝ) - jumpTime x V N) /
          edgeLen (vertexAt x V (N - 1), vertexAt x V N) : ℝ) : CircleSpace)) := by
    rw [constructPath_apply]
    have hlo' : jumpTime x V ((N - 1) + 1) ≤ (t : ℝ) := hN_eq ▸ hlo
    have hhi' : (t : ℝ) < jumpTime x V ((N - 1) + 2) := by
      have hsub : (N - 1) + 2 = N + 1 := by omega
      rwa [hsub]
    simpa [← hN_eq] using pathEval_of_jumpTime hlo' hhi'
  have hlast : (completedVertexPath x (constructPath x V) t).getLast? =
      some (constructPath x V t).1.1 := by
    rw [List.getLast?_eq_some_getLast hne_nil, List.getLast_eq_getElem]
    simp [hpi, heval]
  have hlen_sum : pathLength (completedVertexPath x (constructPath x V) t) + remTime x =
      jumpTime x V N := by
    have hsum : pathLength (completedVertexPath x (constructPath x V) t) =
        ∑ i : Fin (N - 1), edgeLen (vertexAt x V i.1, vertexAt x V (i.1 + 1)) := by
      rw [pathLength_def]
      have hfin_eq : (completedVertexPath x (constructPath x V) t).length - 1 = N - 1 := by
        rw [hlen]
      refine (Equiv.sum_comp (finCongr hfin_eq.symm)
        (fun i : Fin ((completedVertexPath x (constructPath x V) t).length - 1) ↦
          edgeLen ((completedVertexPath x (constructPath x V) t)[i.1]'(by omega),
            (completedVertexPath x (constructPath x V) t)[i.1 + 1]'(by omega)))).symm.trans
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [finCongr_apply, Fin.val_cast, hpi, List.getElem_map, List.getElem_range]
    rw [hsum]; simpa [← hN_eq] using sum_edgeLen_vertexAt x V (N - 1)
  have helapsed : elapsedTime (constructPath x V t) = (t : ℝ) - jumpTime x V N := by
    let e := (vertexAt x V (N - 1), vertexAt x V N)
    let r := ((t : ℝ) - jumpTime x V N) / edgeLen e
    have he_pos : 0 < edgeLen e := zero_lt_one.trans_le (one_le_edgeLen e)
    have hJ_succ : jumpTime x V (N + 1) = jumpTime x V N + edgeLen e := by
      have h1 := jumpTime_succ_succ x V (N - 1)
      have h2 : (N - 1) + 2 = N + 1 := by omega
      rwa [h2, ← hN_eq] at h1
    have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hlo) he_pos.le,
      by rw [div_lt_one he_pos]; linarith⟩
    rw [elapsedTime_def, heval]
    change circleRep (r : CircleSpace) * edgeLen e = (t : ℝ) - jumpTime x V N
    rw [circleRep_coe_of_mem_Ico hr_mem]
    exact div_mul_cancel₀ _ he_pos.ne'
  refine ⟨(isSimplePath_def _).mpr ⟨hne_nil, hnodup⟩, hinit, hlast, by linarith, fun v hv ↦ ?_⟩
  rw [hpi, hN_eq, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map] at hv
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
  exact ⟨k, (vertexAt_succ x V k).symm⟩

end Papers.arxiv_2608_15344
