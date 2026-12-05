module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cotrina, Raúl Fierro, Rubén López,
   "Sequential Stability of the Value Function and the Solution Mapping in Berge's Maximum
   Theorem via Variational Convergence", arXiv:2608.25789, https://arxiv.org/abs/2608.25789.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_25789/README.md.
-/

public import PaperLib.Topology.Hyperspace.CompactLimits
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Variational Convergence Definitions and Preliminaries

Foundational extended-real, Painlevé–Kuratowski set-convergence, hypo- and epi-limit, and
graphical/continuous multifunction-limit definitions and theorems for the sequential stability
analysis of Berge's maximum theorem.

## Main declarations

- `Papers.arxiv_2608_25789.closedUnitBall`, `Papers.arxiv_2608_25789.upperDom`,
  `Papers.arxiv_2608_25789.lowerDom`, `Papers.arxiv_2608_25789.epigraph`,
  `Papers.arxiv_2608_25789.hypograph`, `Papers.arxiv_2608_25789.IsUpperProper`,
  `Papers.arxiv_2608_25789.IsLowerProper`: domains, epigraphs, hypographs, and properness.
- `Papers.arxiv_2608_25789.TendstoPK`, `Papers.arxiv_2608_25789.IsEventuallyBounded`,
  `Papers.arxiv_2608_25789.IsStronglyEventuallyBounded`, `Papers.arxiv_2608_25789.distToSet`,
  `Papers.arxiv_2608_25789.prop_p2`: Painlevé–Kuratowski convergence, eventual boundedness,
  escaping to the horizon, and compactness/neighborhood inclusion of outer set limits.
- `Papers.arxiv_2608_25789.hLiminf`, `Papers.arxiv_2608_25789.hLimsup`,
  `Papers.arxiv_2608_25789.eLiminf`, `Papers.arxiv_2608_25789.eLimsup`,
  `Papers.arxiv_2608_25789.TendstoHypo`, `Papers.arxiv_2608_25789.TendstoEpi`,
  `Papers.arxiv_2608_25789.TendstoCont`: hypo- and epi-limits and variational convergence of
  extended-real functions.
- `Papers.arxiv_2608_25789.domMap`, `Papers.arxiv_2608_25789.graphMap`,
  `Papers.arxiv_2608_25789.IsProperMap`, `Papers.arxiv_2608_25789.IsOsc`,
  `Papers.arxiv_2608_25789.IsIsc`, `Papers.arxiv_2608_25789.IsContinuousMap`,
  `Papers.arxiv_2608_25789.IsKContinuousMap`, `Papers.arxiv_2608_25789.IsLocallyBoundedMap`,
  `Papers.arxiv_2608_25789.IsUniformlyBoundedMap`: multifunction domain, graph, properness,
  semicontinuity, continuity, and boundedness predicates.
- `Papers.arxiv_2608_25789.valueFn`, `Papers.arxiv_2608_25789.solMap`,
  `Papers.arxiv_2608_25789.gLimsup`, `Papers.arxiv_2608_25789.gLiminf`,
  `Papers.arxiv_2608_25789.cLimsup`, `Papers.arxiv_2608_25789.cLiminf`,
  `Papers.arxiv_2608_25789.TendstoGraph`, `Papers.arxiv_2608_25789.TendstoContMap`,
  `Papers.arxiv_2608_25789.IsEnv`, `Papers.arxiv_2608_25789.IsEub`,
  `Papers.arxiv_2608_25789.IsElb`, `Papers.arxiv_2608_25789.IsSelb`: parametric value functions
  and solution mappings, graphical/continuous multifunction limits, and sequential boundedness.

## Source correspondence

- `ArXiv.tex`, Section 2:
  - Lines 141–148 and Remark 2.2 (lines 278–281): `closedUnitBall`, `upperDom`, `lowerDom`,
    `epigraph`, `hypograph`, `IsUpperProper`, `IsLowerProper`, `hypograph_nonempty_iff`,
    `epigraph_nonempty_iff`, `IsUpperProper.mem_hypograph_toReal`,
    `IsLowerProper.mem_epigraph_toReal`.
  - Lines 149–174, Proposition 2.1 (`\label{prop:p2}`, lines 175–196), and Remark 2.1 (lines
    198–206): `TendstoPK`, `IsEventuallyBounded`, `IsStronglyEventuallyBounded`, `distToSet`,
    `seqSetLimsup_eq_empty_iff_forall_smul_closedUnitBall_eq_empty`,
    `seqSetLimsup_eq_empty_iff_tendsto_distToSet_zero_top`, `prop_p2`,
    `tendstoPK_Icc_union_singleton_not_isEventuallyBounded`,
    `const_univ_infDist_lt_not_isEventuallyBounded`.
  - Lines 208–232: `domMap`, `graphMap`, `IsProperMap`, `IsOsc`, `IsIsc`, `IsContinuousMap`,
    `IsKContinuousMap`, `IsLocallyBoundedMap`, `IsUniformlyBoundedMap`, `valueFn`, `solMap`.
  - Definition 2.3 (`\label{def:g-convergence}`, lines 375–453), Definition 2.4, and Remark 2.5:
    `gLimsup`, `gLiminf`, `cLimsup`, `cLiminf`, `TendstoGraph`,
    `TendstoContMap`, `tendstoContMap_iff_cLiminf_eq_and_gLimsup_eq`, `isOsc_of_isClosedGraph`,
    `IsOsc.isClosedValued`, `TendstoGraph.isOsc`, `TendstoGraph.isClosedValued`,
    `TendstoContMap.isOsc`, `TendstoContMap.isClosedValued`, and their characterizations.
  - Definition 2.5 (lines 555–572): `IsEnv`, `IsEub`, `IsElb`, `IsSelb`, `isElb_iff_exists_nhds`,
    `isElb_const_iff_isLocallyBoundedMap`, `isEub_const_iff_isUniformlyBoundedMap`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped Pointwise

namespace Papers.arxiv_2608_25789

/-! ### Part 1: Domains, Epigraph, Hypograph, and Properness -/

/-- The closed unit ball $\mathbb{B}$ centered at the origin in $\mathbb{R}^n$. -/
noncomputable def closedUnitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 1

lemma closedUnitBall_def (n : ℕ) :
    closedUnitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := rfl

@[simp, grind =]
lemma mem_closedUnitBall_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedUnitBall n ↔ ‖x‖ ≤ 1 := by
  simp [closedUnitBall]

lemma smul_closedUnitBall {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ • closedUnitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ := by
  rw [closedUnitBall_def, smul_closedBall ρ (0 : EuclideanSpace ℝ (Fin n)) zero_le_one,
    smul_zero, Real.norm_of_nonneg hρ, mul_one]

/-- The upper domain $\mathrm{dom}_U f = \{x \mid -\infty < f(x)\}$ of an `EReal`-valued
function. -/
def upperDom {X : Type*} (f : X → EReal) : Set X := {x | (⊥ : EReal) < f x}

lemma upperDom_def {X : Type*} (f : X → EReal) : upperDom f = {x | (⊥ : EReal) < f x} := rfl

@[simp, grind =]
lemma mem_upperDom_iff {X : Type*} {f : X → EReal} {x : X} :
    x ∈ upperDom f ↔ (⊥ : EReal) < f x := Iff.rfl

/-- The lower domain $\mathrm{dom}_L f = \{x \mid f(x) < +\infty\}$ of an `EReal`-valued
function. -/
def lowerDom {X : Type*} (f : X → EReal) : Set X := {x | f x < (⊤ : EReal)}

lemma lowerDom_def {X : Type*} (f : X → EReal) : lowerDom f = {x | f x < (⊤ : EReal)} := rfl

@[simp, grind =]
lemma mem_lowerDom_iff {X : Type*} {f : X → EReal} {x : X} :
    x ∈ lowerDom f ↔ f x < (⊤ : EReal) := Iff.rfl

/-- The epigraph $\mathrm{epi}\,f = \{(x, \lambda) \mid f(x) \le \lambda\}$ of an `EReal`-valued
function. -/
def epigraph {X : Type*} (f : X → EReal) : Set (X × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}

lemma epigraph_def {X : Type*} (f : X → EReal) :
    epigraph f = {p | f p.1 ≤ (p.2 : EReal)} := rfl

@[simp, grind =]
lemma mem_epigraph_iff {X : Type*} {f : X → EReal} {p : X × ℝ} :
    p ∈ epigraph f ↔ f p.1 ≤ (p.2 : EReal) := Iff.rfl

/-- The hypograph $\mathrm{hyp}\,f = \{(x, \lambda) \mid \lambda \le f(x)\}$ of an `EReal`-valued
function. -/
def hypograph {X : Type*} (f : X → EReal) : Set (X × ℝ) := {p | (p.2 : EReal) ≤ f p.1}

lemma hypograph_def {X : Type*} (f : X → EReal) :
    hypograph f = {p | (p.2 : EReal) ≤ f p.1} := rfl

@[simp, grind =]
lemma mem_hypograph_iff {X : Type*} {f : X → EReal} {p : X × ℝ} :
    p ∈ hypograph f ↔ (p.2 : EReal) ≤ f p.1 := Iff.rfl

/-- An extended-real function $f$ is upper proper if $f(x) < +\infty$ everywhere and
$\mathrm{dom}_U f$ is nonempty. -/
def IsUpperProper {X : Type*} (f : X → EReal) : Prop :=
  (∀ x, f x < ⊤) ∧ (upperDom f).Nonempty

lemma isUpperProper_def {X : Type*} (f : X → EReal) :
    IsUpperProper f ↔ (∀ x, f x < ⊤) ∧ (upperDom f).Nonempty := Iff.rfl

@[simp, grind =]
lemma isUpperProper_iff {X : Type*} {f : X → EReal} :
    IsUpperProper f ↔ (∀ x, f x < ⊤) ∧ (upperDom f).Nonempty := Iff.rfl

/-- An extended-real function $f$ is lower proper if $-\infty < f(x)$ everywhere and
$\mathrm{dom}_L f$ is nonempty. -/
def IsLowerProper {X : Type*} (f : X → EReal) : Prop :=
  (∀ x, ⊥ < f x) ∧ (lowerDom f).Nonempty

lemma isLowerProper_def {X : Type*} (f : X → EReal) :
    IsLowerProper f ↔ (∀ x, ⊥ < f x) ∧ (lowerDom f).Nonempty := Iff.rfl

@[simp, grind =]
lemma isLowerProper_iff {X : Type*} {f : X → EReal} :
    IsLowerProper f ↔ (∀ x, ⊥ < f x) ∧ (lowerDom f).Nonempty := Iff.rfl

/-- The hypograph of $f$ is nonempty if and only if its upper domain is nonempty. -/
theorem hypograph_nonempty_iff {X : Type*} {f : X → EReal} :
    (hypograph f).Nonempty ↔ (upperDom f).Nonempty := by
  refine ⟨fun ⟨⟨x, r⟩, hxr⟩ ↦ ⟨x, (EReal.bot_lt_coe r).trans_le hxr⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  rcases eq_top_or_lt_top (f x) with htop | hlt
  · exact ⟨(x, 0), by simp [htop]⟩
  · lift f x to ℝ using ⟨hlt.ne, hx.ne'⟩ with r hr
    exact ⟨(x, r), by simp [← hr]⟩

/-- The epigraph of $f$ is nonempty if and only if its lower domain is nonempty. -/
theorem epigraph_nonempty_iff {X : Type*} {f : X → EReal} :
    (epigraph f).Nonempty ↔ (lowerDom f).Nonempty := by
  refine ⟨fun ⟨⟨x, r⟩, hxr⟩ ↦ ⟨x, hxr.trans_lt (EReal.coe_lt_top r)⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  rcases eq_bot_or_bot_lt (f x) with hbot | hgt
  · exact ⟨(x, 0), by simp [hbot]⟩
  · lift f x to ℝ using ⟨hx.ne, hgt.ne'⟩ with r hr
    exact ⟨(x, r), by simp [← hr]⟩

/-- Extended-real inequality characterization via real lower bounds: $a \le b$ if and only if
every real $r \le a$ also satisfies $r \le b$. -/
theorem ereal_le_iff_forall_coe_le {a b : EReal} :
    a ≤ b ↔ ∀ r : ℝ, (r : EReal) ≤ a → (r : EReal) ≤ b := by
  refine ⟨fun hab r hra ↦ hra.trans hab, fun h ↦ ?_⟩
  induction a with
  | bot => exact bot_le
  | coe r => exact h r le_rfl
  | top =>
    by_contra hlt
    push Not at hlt
    rcases eq_bot_or_bot_lt b with rfl | hb
    · exact (EReal.bot_lt_coe 0).not_ge (h 0 le_top)
    · lift b to ℝ using ⟨hlt.ne, hb.ne'⟩ with s
      have := EReal.coe_le_coe_iff.mp (h (s + 1) le_top)
      linarith

private lemma ereal_le_iff_forall_le_coe {a b : EReal} :
    a ≤ b ↔ ∀ r : ℝ, b ≤ (r : EReal) → a ≤ (r : EReal) := by
  refine ⟨fun hab r hbr ↦ hab.trans hbr, fun h ↦ ?_⟩
  induction b with
  | top => exact le_top
  | coe r => exact h r le_rfl
  | bot =>
    by_contra hlt
    push Not at hlt
    rcases eq_top_or_lt_top a with rfl | ha
    · exact (EReal.coe_lt_top 0).not_ge (h 0 bot_le)
    · lift a to ℝ using ⟨ha.ne, hlt.ne'⟩ with s
      have := EReal.coe_le_coe_iff.mp (h (s - 1) bot_le)
      linarith

/-- Pointwise order characterization via hypograph inclusion. -/
theorem hypograph_subset_hypograph_iff {X : Type*} {f g : X → EReal} :
    hypograph f ⊆ hypograph g ↔ f ≤ g := by
  refine ⟨fun h x ↦ ereal_le_iff_forall_coe_le.mpr fun r hr ↦ ?_, fun h p hp ↦ ?_⟩
  · exact @h (x, r) hr
  · exact hp.trans (h p.1)

/-- Pointwise order characterization via epigraph inclusion. -/
theorem epigraph_subset_epigraph_iff {X : Type*} {f g : X → EReal} :
    epigraph g ⊆ epigraph f ↔ f ≤ g := by
  refine ⟨fun h x ↦ ereal_le_iff_forall_le_coe.mpr fun r hr ↦ ?_, fun h p hp ↦ ?_⟩
  · exact @h (x, r) hr
  · exact (h p.1).trans hp

/-- Two extended-real functions have equal hypographs if and only if they are equal. -/
theorem hypograph_inj {X : Type*} {f g : X → EReal} :
    hypograph f = hypograph g ↔ f = g := by
  rw [Subset.antisymm_iff, hypograph_subset_hypograph_iff, hypograph_subset_hypograph_iff,
    le_antisymm_iff]

/-- Two extended-real functions have equal epigraphs if and only if they are equal. -/
theorem epigraph_inj {X : Type*} {f g : X → EReal} :
    epigraph f = epigraph g ↔ f = g := by
  rw [Subset.antisymm_iff, epigraph_subset_epigraph_iff, epigraph_subset_epigraph_iff,
    and_comm, le_antisymm_iff]

/-- If $f$ is upper proper, then $(x, f(x)) \in \mathrm{hyp}\,f$ (via `EReal.toReal`) for every
$x \in \mathrm{dom}_U f$. -/
theorem IsUpperProper.mem_hypograph_toReal {X : Type*} {f : X → EReal}
    (hf : IsUpperProper f) {x : X} (hx : x ∈ upperDom f) :
    (x, (f x).toReal) ∈ hypograph f := by
  rw [mem_hypograph_iff, EReal.coe_toReal (hf.1 x).ne hx.ne']

/-- If $f$ is lower proper, then $(x, f(x)) \in \mathrm{epi}\,f$ (via `EReal.toReal`) for every
$x \in \mathrm{dom}_L f$. -/
theorem IsLowerProper.mem_epigraph_toReal {X : Type*} {f : X → EReal}
    (hf : IsLowerProper f) {x : X} (hx : x ∈ lowerDom f) :
    (x, (f x).toReal) ∈ epigraph f := by
  rw [mem_epigraph_iff, EReal.coe_toReal hx.ne (hf.1 x).ne']

/-! ### Part 2: Painlevé–Kuratowski Set Convergence, Boundedness, and Outer Set Limits -/

/-- Painlevé–Kuratowski convergence $C_k \to S$ of a sequence of subsets in a topological space,
defined by $\limsup_k C_k = S$ and $\liminf_k C_k = S$. -/
def TendstoPK {X : Type*} [TopologicalSpace X] (C : ℕ → Set X) (S : Set X) : Prop :=
  TopologicalSpace.seqSetLimsup C = S ∧ TopologicalSpace.seqSetLiminf C = S

lemma tendstoPK_def {X : Type*} [TopologicalSpace X] (C : ℕ → Set X) (S : Set X) :
    TendstoPK C S ↔
      TopologicalSpace.seqSetLimsup C = S ∧ TopologicalSpace.seqSetLiminf C = S := Iff.rfl

@[simp, grind =]
lemma tendstoPK_iff {X : Type*} [TopologicalSpace X] {C : ℕ → Set X} {S : Set X} :
    TendstoPK C S ↔
      TopologicalSpace.seqSetLimsup C = S ∧ TopologicalSpace.seqSetLiminf C = S := Iff.rfl

/-- Painlevé–Kuratowski convergence $C_k \to S$ holds if and only if
$\limsup_k C_k \subseteq S \subseteq \liminf_k C_k$. -/
theorem tendstoPK_iff_subset {X : Type*} [TopologicalSpace X] {C : ℕ → Set X} {S : Set X} :
    TendstoPK C S ↔
      TopologicalSpace.seqSetLimsup C ⊆ S ∧ S ⊆ TopologicalSpace.seqSetLiminf C := by
  refine ⟨fun ⟨hsup, hinf⟩ ↦ ⟨hsup.subset, hinf.symm.subset⟩, fun ⟨hsup, hinf⟩ ↦ ?_⟩
  have hsub := TopologicalSpace.seqSetLiminf_subset_seqSetLimsup C
  exact ⟨subset_antisymm hsup (hinf.trans hsub), subset_antisymm (hsub.trans hsup) hinf⟩

/-- Painlevé–Kuratowski convergence to the empty set is equivalent to
$\limsup_k C_k = \emptyset$. -/
theorem tendstoPK_empty_iff {X : Type*} [TopologicalSpace X] {C : ℕ → Set X} :
    TendstoPK C ∅ ↔ TopologicalSpace.seqSetLimsup C = ∅ := by
  rw [tendstoPK_iff_subset]
  simp

/-- A sequence of sets $\{C_k\}$ is eventually bounded if $\bigcup_{k \ge N} C_k$ is bounded for
some index $N \in \mathbb{N}$. -/
def IsEventuallyBounded {X : Type*} [Bornology X] (C : ℕ → Set X) : Prop :=
  ∃ N : ℕ, Bornology.IsBounded (⋃ k ≥ N, C k)

lemma isEventuallyBounded_def {X : Type*} [Bornology X] (C : ℕ → Set X) :
    IsEventuallyBounded C ↔ ∃ N : ℕ, Bornology.IsBounded (⋃ k ≥ N, C k) := Iff.rfl

/-- A sequence of sets $\{C_k\}$ is strongly eventually bounded if it is eventually bounded and
every tail union $\bigcup_{k \ge j} C_k$ is nonempty. -/
def IsStronglyEventuallyBounded {X : Type*} [Bornology X] (C : ℕ → Set X) : Prop :=
  IsEventuallyBounded C ∧ ∀ j : ℕ, (⋃ k ≥ j, C k).Nonempty

lemma isStronglyEventuallyBounded_def {X : Type*} [Bornology X] (C : ℕ → Set X) :
    IsStronglyEventuallyBounded C ↔
      IsEventuallyBounded C ∧ ∀ j : ℕ, (⋃ k ≥ j, C k).Nonempty := Iff.rfl

/-- A sequence of sets $\{C_k\}$ is nonempty-valued if $C_k \ne \emptyset$ for every $k$. -/
def IsNonemptyValuedSeq {X : Type*} (C : ℕ → Set X) : Prop :=
  ∀ k : ℕ, (C k).Nonempty

lemma isNonemptyValuedSeq_def {X : Type*} (C : ℕ → Set X) :
    IsNonemptyValuedSeq C ↔ ∀ k : ℕ, (C k).Nonempty := Iff.rfl

/-- A sequence of sets $\{C_k\}$ is eventually nonempty-valued if $C_k \ne \emptyset$ for all
sufficiently large $k$. -/
def IsEventuallyNonemptyValuedSeq {X : Type*} (C : ℕ → Set X) : Prop :=
  ∃ N : ℕ, ∀ k ≥ N, (C k).Nonempty

lemma isEventuallyNonemptyValuedSeq_def {X : Type*} (C : ℕ → Set X) :
    IsEventuallyNonemptyValuedSeq C ↔ ∃ N : ℕ, ∀ k ≥ N, (C k).Nonempty := Iff.rfl

/-- A sequence of sets $\{C_k\}$ is eventually empty-valued if $C_k = \emptyset$ for all
sufficiently large $k$. -/
def IsEventuallyEmptyValuedSeq {X : Type*} (C : ℕ → Set X) : Prop :=
  ∃ N : ℕ, ∀ k ≥ N, C k = ∅

lemma isEventuallyEmptyValuedSeq_def {X : Type*} (C : ℕ → Set X) :
    IsEventuallyEmptyValuedSeq C ↔ ∃ N : ℕ, ∀ k ≥ N, C k = ∅ := Iff.rfl

/-- Every nonempty-valued set sequence is eventually nonempty-valued. -/
theorem IsNonemptyValuedSeq.isEventuallyNonemptyValuedSeq {X : Type*} {C : ℕ → Set X}
    (h : IsNonemptyValuedSeq C) : IsEventuallyNonemptyValuedSeq C :=
  ⟨0, fun k _ ↦ h k⟩

/-- Every eventually nonempty-valued set sequence has nonempty tail unions. -/
theorem IsEventuallyNonemptyValuedSeq.tail_nonempty {X : Type*} {C : ℕ → Set X}
    (h : IsEventuallyNonemptyValuedSeq C) (j : ℕ) : (⋃ k ≥ j, C k).Nonempty := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨x, hx⟩ := hN (max j N) (le_max_right j N)
  exact ⟨x, mem_iUnion₂.mpr ⟨max j N, le_max_left j N, hx⟩⟩

/-- Every eventually bounded and eventually nonempty-valued set sequence is strongly eventually
bounded. -/
theorem IsEventuallyBounded.isStronglyEventuallyBounded {X : Type*} [Bornology X] {C : ℕ → Set X}
    (hb : IsEventuallyBounded C) (hne : IsEventuallyNonemptyValuedSeq C) :
    IsStronglyEventuallyBounded C :=
  ⟨hb, hne.tail_nonempty⟩

/-- Equivalence of non-eventual-emptiness conditions: every tail union is nonempty if and only if
the sequence is not eventually empty-valued. -/
theorem forall_tail_nonempty_iff_not_eventuallyEmpty {X : Type*} {C : ℕ → Set X} :
    (∀ j : ℕ, (⋃ k ≥ j, C k).Nonempty) ↔ ¬ IsEventuallyEmptyValuedSeq C := by
  rw [isEventuallyEmptyValuedSeq_def]
  push Not
  refine ⟨fun h N ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h N
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    exact ⟨k, hk, ⟨x, hxk⟩⟩
  · obtain ⟨k, hk, x, hxk⟩ := h j
    exact ⟨x, mem_iUnion₂.mpr ⟨k, hk, hxk⟩⟩

/-- Equivalence of non-eventual-emptiness conditions: every tail union is nonempty if and only if
there exists a subsequence of nonempty sets. -/
theorem forall_tail_nonempty_iff_exists_subseq_nonempty {X : Type*} {C : ℕ → Set X} :
    (∀ j : ℕ, (⋃ k ≥ j, C k).Nonempty) ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, (C (φ j)).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ, hne⟩ j ↦ ?_⟩
  · have hex : ∀ m : ℕ, ∃ k ≥ m, (C k).Nonempty := fun m ↦ by
      obtain ⟨x, hx⟩ := h m
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
      exact ⟨k, hk, x, hxk⟩
    let φ : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex (prev + 1)).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le (hex (φ j + 1)).choose_spec.1
    have hφ_ne : ∀ j, (C (φ j)).Nonempty := fun j ↦ by
      cases j with
      | zero => exact (hex 0).choose_spec.2
      | succ m => exact (hex (φ m + 1)).choose_spec.2
    exact ⟨φ, hφ_mono, hφ_ne⟩
  · obtain ⟨x, hx⟩ := hne j
    exact ⟨x, mem_iUnion₂.mpr ⟨φ j, hφ.id_le j, hx⟩⟩

/-- Equivalence of non-eventual-emptiness and existence of a nonempty-valued subsequence. -/
theorem not_eventuallyEmpty_iff_exists_subseq_nonempty {X : Type*} {C : ℕ → Set X} :
    ¬ IsEventuallyEmptyValuedSeq C ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, (C (φ j)).Nonempty :=
  forall_tail_nonempty_iff_not_eventuallyEmpty.symm.trans
    forall_tail_nonempty_iff_exists_subseq_nonempty

/-- Extended-real distance $d_C(x) = \inf_{y \in C} d(x, y)$ from a point $x$ to a set $C$, taking
the value $+\infty$ (`⊤`) when $C = \emptyset$. -/
noncomputable def distToSet {X : Type*} [PseudoMetricSpace X] (C : Set X) (x : X) : EReal :=
  ⨅ y ∈ C, (dist x y : EReal)

lemma distToSet_def {X : Type*} [PseudoMetricSpace X] (C : Set X) (x : X) :
    distToSet C x = ⨅ y ∈ C, (dist x y : EReal) := rfl

/-- The extended-real distance to the empty set is $+\infty$ (`⊤`). -/
@[simp, grind =]
theorem distToSet_empty {X : Type*} [PseudoMetricSpace X] (x : X) :
    distToSet (∅ : Set X) x = ⊤ := by
  simp [distToSet]

/-- On a nonempty set $C$, `distToSet C x` agrees with the coerced `Metric.infDist x C`. -/
theorem distToSet_eq_coe_infDist {X : Type*} [PseudoMetricSpace X] {C : Set X}
    (hC : C.Nonempty) (x : X) :
    distToSet C x = (Metric.infDist x C : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
    rcases eq_top_or_lt_top a with rfl | hatop
    · exact le_top
    have habot : ⊥ < a := (EReal.bot_lt_coe _).trans ha
    lift a to ℝ using ⟨hatop.ne, habot.ne'⟩ with r
    rw [EReal.coe_lt_coe_iff, Metric.infDist_lt_iff hC] at ha
    obtain ⟨y, hyC, hyd⟩ := ha
    exact (iInf₂_le y hyC).trans (EReal.coe_le_coe_iff.mpr hyd.le)
  · exact le_iInf₂ fun y hyC ↦ EReal.coe_le_coe_iff.mpr (Metric.infDist_le_dist_of_mem hyC)

private lemma seqSetLimsup_eq_iInter_closure_tail {X : Type*} [TopologicalSpace X]
    (C : ℕ → Set X) :
    TopologicalSpace.seqSetLimsup C = ⋂ j : ℕ, closure (⋃ k ≥ j, C k) := by
  ext x
  rw [TopologicalSpace.mem_seqSetLimsup_iff_isOpen, mem_iInter]
  simp_rw [mem_closure_iff]
  refine ⟨fun hx j U hU hxU ↦ ?_, fun hx U hU hxU ↦ frequently_atTop.mpr fun j ↦ ?_⟩
  · obtain ⟨k, hkj, y, hyU, hyC⟩ := frequently_atTop.mp (hx U hU hxU) j
    exact ⟨y, hyU, mem_iUnion₂.mpr ⟨k, hkj, hyC⟩⟩
  · obtain ⟨y, hyU, hyA⟩ := hx j U hU hxU
    obtain ⟨k, hkj, hyC⟩ := mem_iUnion₂.mp hyA
    exact ⟨k, hkj, y, hyU, hyC⟩

/-- Escaping-to-the-horizon characterization on a proper pseudometric space: $\limsup_k C_k$ is
empty if and only if every closed ball around $x_0$ is eventually disjoint from $C_k$. -/
theorem seqSetLimsup_eq_empty_iff_forall_closedBall_eventually_disjoint
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X] (x₀ : X) {C : ℕ → Set X} :
    TopologicalSpace.seqSetLimsup C = ∅ ↔
      ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ k ≥ N, C k ∩ Metric.closedBall x₀ ρ = ∅ := by
  refine ⟨fun hemp ρ hρ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    let D : ℕ → Set X := fun k ↦ C k ∩ Metric.closedBall x₀ ρ
    have htail : ∀ j : ℕ, (⋃ k ≥ j, D k).Nonempty := fun j ↦ by
      obtain ⟨k, hkj, x, hx⟩ := hnot j
      exact ⟨x, mem_iUnion₂.mpr ⟨k, hkj, hx⟩⟩
    obtain ⟨φ, hφ, hne⟩ := forall_tail_nonempty_iff_exists_subseq_nonempty.mp htail
    choose u hu using hne
    obtain ⟨x, -, ψ, hψ, hut⟩ :=
      (isCompact_closedBall x₀ ρ).tendsto_subseq fun j ↦ (hu j).2
    have hxmem : x ∈ TopologicalSpace.seqSetLimsup C :=
      TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
        ⟨φ ∘ ψ, u ∘ ψ, hφ.comp hψ, hut, fun j ↦ (hu (ψ j)).1⟩
    rw [hemp] at hxmem
    exact hxmem
  · rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨φ, u, hφ, hut, huC⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
    let ρ : ℝ := dist x x₀ + 1
    have hρ : 0 < ρ := by positivity
    obtain ⟨N, hN⟩ := h ρ hρ
    have hev : ∀ᶠ j in atTop, u j ∈ Metric.closedBall x₀ ρ := by
      refine (hut.eventually (Metric.ball_mem_nhds x zero_lt_one)).mono fun j hj ↦ ?_
      rw [Metric.mem_closedBall]
      have hlt : dist (u j) x < 1 := Metric.mem_ball.mp hj
      linarith [dist_triangle (u j) x x₀]
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    let j := max N M
    have hmem : u j ∈ C (φ j) ∩ Metric.closedBall x₀ ρ := ⟨huC j, hM j (le_max_right N M)⟩
    rw [hN (φ j) ((le_max_left N M).trans (hφ.id_le j))] at hmem
    exact hmem

/-- Equivalence of ball-avoidance and divergence of `distToSet` to $+\infty$ around a basepoint
$x_0$ in any pseudometric space. -/
theorem forall_closedBall_eventually_disjoint_iff_tendsto_distToSet_top
    {X : Type*} [PseudoMetricSpace X] (x₀ : X) {C : ℕ → Set X} :
    (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ k ≥ N, C k ∩ Metric.closedBall x₀ ρ = ∅) ↔
      Tendsto (fun k ↦ distToSet (C k) x₀) atTop (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  refine ⟨fun h r ↦ ?_, fun h ρ hρ ↦ ?_⟩
  · let ρ := max (r + 1) 1
    have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N, hN⟩ := h ρ hρ
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hle : (ρ : EReal) ≤ distToSet (C k) x₀ := by
      refine le_iInf₂ fun y hyC ↦ EReal.coe_le_coe_iff.mpr ?_
      by_contra hlt
      push Not at hlt
      have hymem : y ∈ C k ∩ Metric.closedBall x₀ ρ :=
        ⟨hyC, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hlt.le)⟩
      rw [hN k hk] at hymem
      exact hymem
    have hrlt : (r : EReal) < (ρ : EReal) :=
      EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (lt_add_one r) (le_max_left _ _))
    exact hrlt.trans_le hle
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h ρ)
    refine ⟨N, fun k hk ↦ eq_empty_iff_forall_notMem.mpr fun y ⟨hyC, hyB⟩ ↦ ?_⟩
    have hdist : dist x₀ y ≤ ρ := by rw [dist_comm]; exact Metric.mem_closedBall.mp hyB
    have hle : distToSet (C k) x₀ ≤ (ρ : EReal) :=
      (iInf₂_le y hyC).trans (EReal.coe_le_coe_iff.mpr hdist)
    exact (hN k hk).not_ge hle

/-- Escaping-to-the-horizon equivalence on $\mathbb{R}^\ell$: $\limsup_k C_k = \emptyset$ if and
only if every closed ball of radius $\rho > 0$ is eventually disjoint from $C_k$. -/
theorem seqSetLimsup_eq_empty_iff_forall_radius_inter_eq_empty {ℓ : ℕ}
    {C : ℕ → Set (EuclideanSpace ℝ (Fin ℓ))} :
    TopologicalSpace.seqSetLimsup C = ∅ ↔
      ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ k ≥ N, C k ∩ Metric.closedBall 0 ρ = ∅ :=
  seqSetLimsup_eq_empty_iff_forall_closedBall_eventually_disjoint 0

/-- Escaping-to-the-horizon equivalence via $\rho \mathbb{B}$ on $\mathbb{R}^\ell$. -/
theorem seqSetLimsup_eq_empty_iff_forall_smul_closedUnitBall_eq_empty {ℓ : ℕ}
    {C : ℕ → Set (EuclideanSpace ℝ (Fin ℓ))} :
    TopologicalSpace.seqSetLimsup C = ∅ ↔
      ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ k ≥ N, C k ∩ (ρ • closedUnitBall ℓ) = ∅ := by
  rw [seqSetLimsup_eq_empty_iff_forall_radius_inter_eq_empty]
  refine forall_congr' fun ρ ↦ imp_congr_right fun hρ ↦ ?_
  rw [smul_closedUnitBall hρ.le]

/-- Escaping-to-the-horizon equivalence on $\mathbb{R}^\ell$: $\limsup_k C_k = \emptyset$ if and
only if $d_{C_k}(0) \to +\infty$. -/
theorem seqSetLimsup_eq_empty_iff_tendsto_distToSet_zero_top {ℓ : ℕ}
    {C : ℕ → Set (EuclideanSpace ℝ (Fin ℓ))} :
    TopologicalSpace.seqSetLimsup C = ∅ ↔
      Tendsto (fun k ↦ distToSet (C k) 0) atTop (𝓝 ⊤) :=
  seqSetLimsup_eq_empty_iff_forall_radius_inter_eq_empty.trans
    (forall_closedBall_eventually_disjoint_iff_tendsto_distToSet_top 0)

/-- On $\mathbb{R}^\ell$, $\limsup_k C_k$ is nonempty if and only if there exists $\rho > 0$ such
that $\bigcup_{k \ge j} (C_k \cap \rho \mathbb{B})$ is nonempty for every $j \in \mathbb{N}$. -/
theorem seqSetLimsup_nonempty_iff_exists_radius {ℓ : ℕ}
    {C : ℕ → Set (EuclideanSpace ℝ (Fin ℓ))} :
    (TopologicalSpace.seqSetLimsup C).Nonempty ↔
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ j : ℕ, (⋃ k ≥ j, C k ∩ Metric.closedBall 0 ρ).Nonempty := by
  rw [nonempty_iff_ne_empty, Ne, seqSetLimsup_eq_empty_iff_forall_radius_inter_eq_empty]
  push Not
  refine exists_congr fun ρ ↦ and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨k, hkj, x, hx⟩ := h j
    exact ⟨x, mem_iUnion₂.mpr ⟨k, hkj, hx⟩⟩
  · obtain ⟨x, hx⟩ := h N
    obtain ⟨k, hkN, hxk⟩ := mem_iUnion₂.mp hx
    exact ⟨k, hkN, x, hxk⟩

/-- On a proper pseudometric space, if $\{C_k\}$ is strongly eventually bounded, then
$\limsup_k C_k$ is nonempty and compact, and for every $\varepsilon > 0$ a tail union lies in the
open $\varepsilon$-neighborhood $\{x \mid d(x, \limsup_k C_k) < \varepsilon\}$. -/
theorem isCompact_and_nonempty_seqSetLimsup_of_stronglyEventuallyBounded
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X] {C : ℕ → Set X}
    (hC : IsStronglyEventuallyBounded C) :
    ((TopologicalSpace.seqSetLimsup C).Nonempty ∧ IsCompact (TopologicalSpace.seqSetLimsup C)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ⋃ k ≥ N, C k ⊆ {x | Metric.infDist x (TopologicalSpace.seqSetLimsup C) < ε} := by
  obtain ⟨⟨N₀, hB⟩, hne⟩ := hC
  let A : ℕ → Set X := fun j ↦ closure (⋃ k ≥ j, C k)
  have hA_anti : Antitone A := fun i j hij ↦ closure_mono
    (iUnion₂_subset fun k hk ↦ subset_iUnion₂_of_subset k (hij.trans hk) Subset.rfl)
  have hA_closed : ∀ j, IsClosed (A j) := fun _ ↦ isClosed_closure
  have hA_ne : ∀ j, (A j).Nonempty := fun j ↦ (hne j).mono subset_closure
  have hA_comp : IsCompact (A N₀) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hB.closure
  have hseq_comp : IsCompact (A (0 + N₀)) := by simpa using hA_comp
  have hiInter_eq : ⋂ m : ℕ, A (m + N₀) = ⋂ j : ℕ, A j := by
    refine subset_antisymm (subset_iInter fun j ↦ ?_) (subset_iInter fun m ↦ iInter_subset A _)
    intro x hx
    exact hA_anti (Nat.le_add_right j N₀) (mem_iInter.mp hx j)
  have hlim_ne : (TopologicalSpace.seqSetLimsup C).Nonempty := by
    rw [seqSetLimsup_eq_iInter_closure_tail, ← hiInter_eq]
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun m ↦ A (m + N₀)) (fun m ↦ hA_anti (by omega)) (fun m ↦ hA_ne (m + N₀)) hseq_comp
      (fun m ↦ hA_closed (m + N₀))
  have hlim_sub : TopologicalSpace.seqSetLimsup C ⊆ A N₀ := by
    rw [seqSetLimsup_eq_iInter_closure_tail]
    exact iInter_subset A N₀
  have hlim_comp : IsCompact (TopologicalSpace.seqSetLimsup C) :=
    hA_comp.of_isClosed_subset (TopologicalSpace.isClosed_seqSetLimsup C) hlim_sub
  refine ⟨⟨hlim_ne, hlim_comp⟩, fun ε hε ↦ ?_⟩
  let U : Set X := {x | Metric.infDist x (TopologicalSpace.seqSetLimsup C) < ε}
  have hU_open : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hlim_U : TopologicalSpace.seqSetLimsup C ⊆ U := fun x hx ↦ by
    change Metric.infDist x (TopologicalSpace.seqSetLimsup C) < ε
    exact (Metric.infDist_zero_of_mem hx).trans_lt hε
  have hdisj : Disjoint (A N₀ ∩ Uᶜ) (⋂ j : ℕ, A j ∩ Uᶜ) := by
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro x ⟨-, hx⟩
    rw [mem_iInter] at hx
    have hxA : x ∈ ⋂ j : ℕ, A j := mem_iInter.mpr fun j ↦ (hx j).1
    rw [← seqSetLimsup_eq_iInter_closure_tail] at hxA
    exact (hx 0).2 (hlim_U hxA)
  obtain ⟨s, hs⟩ := (hA_comp.inter_right hU_open.isClosed_compl).elim_finite_subfamily_closed
    (fun j ↦ A j ∩ Uᶜ) (fun j ↦ (hA_closed j).inter hU_open.isClosed_compl) hdisj
  let M : ℕ := s.sup id
  let N : ℕ := max N₀ M
  refine ⟨N, fun x hx ↦ ?_⟩
  have hxAN : x ∈ A N := subset_closure hx
  by_contra hxU
  have hxAN0 : x ∈ A N₀ ∩ Uᶜ := ⟨hA_anti (le_max_left N₀ M) hxAN, hxU⟩
  have hxs : x ∈ ⋂ j ∈ s, A j ∩ Uᶜ := mem_iInter₂.mpr fun j hj ↦
    ⟨hA_anti ((Finset.le_sup (f := id) hj).trans (le_max_right N₀ M)) hxAN, hxU⟩
  exact disjoint_left.mp hs hxAN0 hxs

/-- On $\mathbb{R}^\ell$, if $\{C_k\}$ is strongly eventually bounded, then $\limsup_k C_k$ is
nonempty and compact, and for every $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that
$\bigcup_{k \ge N} C_k \subseteq
  \{x \in \mathbb{R}^\ell \mid d(x, \limsup_k C_k) < \varepsilon\}$. -/
theorem prop_p2 {ℓ : ℕ} {C : ℕ → Set (EuclideanSpace ℝ (Fin ℓ))}
    (hC : IsStronglyEventuallyBounded C) :
    ((TopologicalSpace.seqSetLimsup C).Nonempty ∧ IsCompact (TopologicalSpace.seqSetLimsup C)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ⋃ k ≥ N, C k ⊆ {x | Metric.infDist x (TopologicalSpace.seqSetLimsup C) < ε} :=
  isCompact_and_nonempty_seqSetLimsup_of_stronglyEventuallyBounded hC

/-- Sharpness witness showing that a nonempty compact outer limit (and even Painlevé–Kuratowski
convergence to $[0, 1]$) does not imply eventual boundedness: $C_k = [0, 1] \cup \{k\}$. -/
theorem tendstoPK_Icc_union_singleton_not_isEventuallyBounded :
    let C : ℕ → Set ℝ := fun k ↦ Set.Icc 0 1 ∪ {(k : ℝ)}
    TendstoPK C (Set.Icc 0 1) ∧
      (TopologicalSpace.seqSetLimsup C).Nonempty ∧
      IsCompact (TopologicalSpace.seqSetLimsup C) ∧
      ¬ IsEventuallyBounded C := by
  intro C
  have hsub_inf : Set.Icc (0 : ℝ) 1 ⊆ TopologicalSpace.seqSetLiminf C := by
    intro x hx
    rw [← isClosed_Icc.closure_eq, ← TopologicalSpace.seqSetLiminf_const] at hx
    exact TopologicalSpace.seqSetLiminf_mono (Eventually.of_forall fun _ ↦ subset_union_left) hx
  have hsub_sup : TopologicalSpace.seqSetLimsup C ⊆ Set.Icc 0 1 := by
    intro x hx
    obtain ⟨φ, u, hφ, hut, huC⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
    by_contra hxIcc
    have hev_ball : ∀ᶠ j in atTop, u j < |x| + 1 :=
      (hut.eventually (Iio_mem_nhds (by linarith [le_abs_self x]))).mono fun _ hj ↦ hj
    have hev_not_Icc : ∀ᶠ j in atTop, u j ∉ Set.Icc (0 : ℝ) 1 :=
      hut.eventually (isClosed_Icc.isOpen_compl.mem_nhds hxIcc)
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev_ball
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hev_not_Icc
    obtain ⟨K, hK⟩ := exists_nat_gt (|x| + 1)
    let j := max (max M₁ M₂) K
    have hj1 : M₁ ≤ j := (le_max_left M₁ M₂).trans (le_max_left _ K)
    have hj2 : M₂ ≤ j := (le_max_right M₁ M₂).trans (le_max_left _ K)
    have hjK : K ≤ φ j := (le_max_right _ K).trans (hφ.id_le j)
    rcases huC j with hIcc | hu_eq
    · exact hM₂ j hj2 hIcc
    · rw [mem_singleton_iff] at hu_eq
      have hlt := hM₁ j hj1
      have hge : (K : ℝ) ≤ (φ j : ℝ) := Nat.cast_le.mpr hjK
      linarith
  have hPK : TendstoPK C (Set.Icc 0 1) := tendstoPK_iff_subset.mpr ⟨hsub_sup, hsub_inf⟩
  have hnot_eb : ¬ IsEventuallyBounded C := by
    rintro ⟨N, hB⟩
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hB
    obtain ⟨K, hK⟩ := exists_nat_gt (max r N)
    have hNK_real : (N : ℝ) < (K : ℝ) := (le_max_right r (N : ℝ)).trans_lt hK
    have hKN : N ≤ K := le_of_lt (Nat.cast_lt.mp hNK_real)
    have hmem : (K : ℝ) ∈ ⋃ k ≥ N, C k :=
      mem_iUnion₂.mpr ⟨K, hKN, Or.inr (mem_singleton _)⟩
    have hball := Metric.mem_closedBall.mp (hr hmem)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg K)] at hball
    have hKr : r < K := (le_max_left r (N : ℝ)).trans_lt hK
    linarith
  refine ⟨hPK, ?_, ?_, hnot_eb⟩
  · rw [hPK.1]
    exact nonempty_Icc.mpr zero_le_one
  · rw [hPK.1]
    exact isCompact_Icc

/-- Sharpness witness showing that the $\varepsilon$-neighborhood inclusion around $\limsup_k C_k$
does not imply eventual boundedness: $C_k = \mathbb{R}^\ell$ for $\ell \ge 1$. -/
theorem const_univ_infDist_lt_not_isEventuallyBounded {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    let C : ℕ → Set (EuclideanSpace ℝ (Fin ℓ)) := fun _ ↦ Set.univ
    (∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ⋃ k ≥ N, C k ⊆ {x | Metric.infDist x (TopologicalSpace.seqSetLimsup C) < ε}) ∧
      ¬ IsEventuallyBounded C := by
  intro C
  have hsup : TopologicalSpace.seqSetLimsup C = Set.univ := by
    simp [C]
  refine ⟨fun ε hε ↦ ⟨0, fun x _ ↦ ?_⟩, ?_⟩
  · change Metric.infDist x (TopologicalSpace.seqSetLimsup C) < ε
    rw [hsup, Metric.infDist_zero_of_mem (mem_univ x)]
    exact hε
  · rintro ⟨N, hB⟩
    have huniv : (⋃ k ≥ N, C k) = Set.univ :=
      subset_antisymm (subset_univ _) fun x _ ↦ mem_iUnion₂.mpr ⟨N, le_rfl, mem_univ x⟩
    rw [huniv] at hB
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hB
    let i₀ : Fin ℓ := ⟨0, hℓ⟩
    let c : ℝ := max r 0 + 1
    have hc : 0 < c := by positivity
    let e₀ : EuclideanSpace ℝ (Fin ℓ) := EuclideanSpace.single i₀ 1
    have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 i₀
    let v : EuclideanSpace ℝ (Fin ℓ) := c • e₀
    have hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin ℓ)) r := hr (mem_univ v)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le, he₀,
      mul_one] at hv
    linarith [le_max_left r 0]

/-- Extend a sequence along a strictly monotone subsequence index map `φ` to a sequence on all
of `ℕ` with the same limit. -/
theorem extend_subseq_tendsto {X : Type*} [TopologicalSpace X] {x : X}
    {φ : ℕ → ℕ} {u : ℕ → X} (hφ : StrictMono φ) (hu : Tendsto u atTop (𝓝 x)) :
    ∃ xk : ℕ → X, Tendsto xk atTop (𝓝 x) ∧ ∀ j : ℕ, xk (φ j) = u j := by
  have hex : ∀ k : ℕ, ∃ j : ℕ, k ≤ φ j := fun k ↦ ⟨k, hφ.id_le k⟩
  let idx : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  let xk : ℕ → X := fun k ↦ u (idx k)
  have hidx_apply : ∀ j : ℕ, idx (φ j) = j := fun j ↦ by
    apply le_antisymm (Nat.find_min' (hex (φ j)) le_rfl)
    by_contra hlt; push Not at hlt
    exact not_le_of_gt (hφ hlt) (Nat.find_spec (hex (φ j)))
  have hidx_tendsto : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    refine fun j ↦ ⟨φ j + 1, fun k hk ↦ ?_⟩
    cases h : idx k with
    | zero =>
      have hspec : k ≤ φ 0 := h ▸ Nat.find_spec (hex k)
      have hj0 : φ 0 ≤ φ j := hφ.monotone (Nat.zero_le j)
      omega
    | succ m =>
      by_contra hlt; push Not at hlt
      have hmin : φ m < k := by
        have := Nat.find_min (hex k) (show m < idx k by omega)
        omega
      have hspec : k ≤ φ (m + 1) := h ▸ Nat.find_spec (hex k)
      have hle : φ (m + 1) ≤ φ j := hφ.monotone (Nat.le_of_lt hlt)
      omega
  exact ⟨xk, hu.comp hidx_tendsto, fun j ↦ congrArg u (hidx_apply j)⟩

/-! ### Part 3: Multifunctions, Parametric Optimization, and Graphical/Continuous Limits -/

/-- The effective domain $\mathrm{dom}\,\Phi = \{y \mid \Phi(y) \ne \emptyset\}$ of a set-valued
mapping $\Phi : Y \to \mathcal{P}(X)$. -/
def domMap {Y X : Type*} (Φ : Y → Set X) : Set Y := {y | (Φ y).Nonempty}

lemma domMap_def {Y X : Type*} (Φ : Y → Set X) : domMap Φ = {y | (Φ y).Nonempty} := rfl

@[simp, grind =]
lemma mem_domMap_iff {Y X : Type*} {Φ : Y → Set X} {y : Y} :
    y ∈ domMap Φ ↔ (Φ y).Nonempty := Iff.rfl

/-- The graph $\mathrm{gph}\,\Phi = \{(y, x) \mid x \in \Phi(y)\}$ of a set-valued mapping
$\Phi : Y \to \mathcal{P}(X)$. -/
def graphMap {Y X : Type*} (Φ : Y → Set X) : Set (Y × X) := {p | p.2 ∈ Φ p.1}

lemma graphMap_def {Y X : Type*} (Φ : Y → Set X) : graphMap Φ = {p | p.2 ∈ Φ p.1} := rfl

@[simp, grind =]
lemma mem_graphMap_iff {Y X : Type*} {Φ : Y → Set X} {p : Y × X} :
    p ∈ graphMap Φ ↔ p.2 ∈ Φ p.1 := Iff.rfl

/-- Closed-valued multifunction: $\Phi(y)$ is closed for every $y$. -/
def IsClosedValued {Y X : Type*} [TopologicalSpace X] (Φ : Y → Set X) : Prop :=
  ∀ y : Y, IsClosed (Φ y)

lemma isClosedValued_def {Y X : Type*} [TopologicalSpace X] (Φ : Y → Set X) :
    IsClosedValued Φ ↔ ∀ y : Y, IsClosed (Φ y) := Iff.rfl

/-- Compact-valued multifunction: $\Phi(y)$ is compact for every $y$. -/
def IsCompactValued {Y X : Type*} [TopologicalSpace X] (Φ : Y → Set X) : Prop :=
  ∀ y : Y, IsCompact (Φ y)

lemma isCompactValued_def {Y X : Type*} [TopologicalSpace X] (Φ : Y → Set X) :
    IsCompactValued Φ ↔ ∀ y : Y, IsCompact (Φ y) := Iff.rfl

/-- Bounded-valued multifunction: $\Phi(y)$ is bounded for every $y$. -/
def IsBoundedValued {Y X : Type*} [Bornology X] (Φ : Y → Set X) : Prop :=
  ∀ y : Y, Bornology.IsBounded (Φ y)

lemma isBoundedValued_def {Y X : Type*} [Bornology X] (Φ : Y → Set X) :
    IsBoundedValued Φ ↔ ∀ y : Y, Bornology.IsBounded (Φ y) := Iff.rfl

/-- Nonempty-valued multifunction: $\Phi(y) \ne \emptyset$ for every $y$. -/
def IsNonemptyValued {Y X : Type*} (Φ : Y → Set X) : Prop :=
  ∀ y : Y, (Φ y).Nonempty

lemma isNonemptyValued_def {Y X : Type*} (Φ : Y → Set X) :
    IsNonemptyValued Φ ↔ ∀ y : Y, (Φ y).Nonempty := Iff.rfl

/-- Nonempty-bounded-valued multifunction: $\Phi(y)$ is nonempty and bounded for every $y$. -/
def IsNonemptyBoundedValued {Y X : Type*} [Bornology X] (Φ : Y → Set X) : Prop :=
  ∀ y : Y, (Φ y).Nonempty ∧ Bornology.IsBounded (Φ y)

lemma isNonemptyBoundedValued_def {Y X : Type*} [Bornology X] (Φ : Y → Set X) :
    IsNonemptyBoundedValued Φ ↔ ∀ y : Y, (Φ y).Nonempty ∧ Bornology.IsBounded (Φ y) := Iff.rfl

/-- Convex-valued multifunction: $\Phi(y)$ is convex for every $y$. -/
def IsConvexValued {Y X : Type*} [AddCommMonoid X] [Module ℝ X] (Φ : Y → Set X) : Prop :=
  ∀ y : Y, Convex ℝ (Φ y)

lemma isConvexValued_def {Y X : Type*} [AddCommMonoid X] [Module ℝ X] (Φ : Y → Set X) :
    IsConvexValued Φ ↔ ∀ y : Y, Convex ℝ (Φ y) := Iff.rfl

/-- Closedness of a multifunction $\Phi$, i.e. $\mathrm{gph}\,\Phi$ is closed in $Y \times X$. -/
def IsClosedGraph {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (Φ : Y → Set X) :
    Prop :=
  IsClosed (graphMap Φ)

lemma isClosedGraph_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (Φ : Y → Set X) :
    IsClosedGraph Φ ↔ IsClosed (graphMap Φ) := Iff.rfl

/-- Every multifunction with a closed graph is closed-valued. -/
lemma isClosedValued_of_isClosedGraph {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : Y → Set X} (hΦ : IsClosedGraph Φ) : IsClosedValued Φ := fun y ↦
  hΦ.preimage (Continuous.prodMk_right y)

/-- A multifunction $\Phi : Y \to \mathcal{P}(X)$ is proper if its effective domain
$\mathrm{dom}\,\Phi$ is nonempty. -/
def IsProperMap {Y X : Type*} (Φ : Y → Set X) : Prop :=
  (domMap Φ).Nonempty

lemma isProperMap_def {Y X : Type*} (Φ : Y → Set X) :
    IsProperMap Φ ↔ (domMap Φ).Nonempty := Iff.rfl

@[simp, grind =]
lemma isProperMap_iff {Y X : Type*} {Φ : Y → Set X} :
    IsProperMap Φ ↔ (domMap Φ).Nonempty := Iff.rfl

/-- The graph $\mathrm{gph}\,\Phi$ is nonempty if and only if $\Phi$ is proper. -/
theorem graphMap_nonempty_iff_isProperMap {Y X : Type*} {Φ : Y → Set X} :
    (graphMap Φ).Nonempty ↔ IsProperMap Φ :=
  ⟨fun ⟨⟨y, x⟩, hx⟩ ↦ ⟨y, x, hx⟩, fun ⟨y, x, hx⟩ ↦ ⟨(y, x), hx⟩⟩

/-- Outer semicontinuity (osc) of a multifunction $\Phi$: along every convergent sequence
$y^k \to y$, $\limsup_k \Phi(y^k) \subseteq \Phi(y)$. -/
def IsOsc {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (Φ : Y → Set X) : Prop :=
  ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
    TopologicalSpace.seqSetLimsup (fun k ↦ Φ (yk k)) ⊆ Φ y

lemma isOsc_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (Φ : Y → Set X) :
    IsOsc Φ ↔ ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
      TopologicalSpace.seqSetLimsup (fun k ↦ Φ (yk k)) ⊆ Φ y := Iff.rfl

/-- Inner semicontinuity (isc) of a multifunction $\Phi$: along every convergent sequence
$y^k \to y$, $\Phi(y) \subseteq \liminf_k \Phi(y^k)$. -/
def IsIsc {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (Φ : Y → Set X) : Prop :=
  ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
    Φ y ⊆ TopologicalSpace.seqSetLiminf (fun k ↦ Φ (yk k))

lemma isIsc_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (Φ : Y → Set X) :
    IsIsc Φ ↔ ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
      Φ y ⊆ TopologicalSpace.seqSetLiminf (fun k ↦ Φ (yk k)) := Iff.rfl

/-- Sequential continuity (in the Painlevé–Kuratowski sense) of a multifunction $\Phi$, defined
as simultaneous outer and inner semicontinuity. -/
def IsContinuousMap {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : Y → Set X) : Prop :=
  IsOsc Φ ∧ IsIsc Φ

lemma isContinuousMap_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : Y → Set X) :
    IsContinuousMap Φ ↔ IsOsc Φ ∧ IsIsc Φ := Iff.rfl

/-- Kuratowski–Berge continuity ($K$-continuity) of a multifunction $\Phi$, defined as
simultaneous upper and lower hemicontinuity. -/
def IsKContinuousMap {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : Y → Set X) : Prop :=
  UpperHemicontinuous Φ ∧ LowerHemicontinuous Φ

lemma isKContinuousMap_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : Y → Set X) :
    IsKContinuousMap Φ ↔ UpperHemicontinuous Φ ∧ LowerHemicontinuous Φ := Iff.rfl

/-- Local boundedness of a multifunction $\Phi$: every $y \in Y$ admits a neighborhood
$V \in \mathcal{N}(y)$ whose image $\Phi(V) = \bigcup_{z \in V} \Phi(z)$ is bounded. -/
def IsLocallyBoundedMap {Y X : Type*} [TopologicalSpace Y] [Bornology X]
    (Φ : Y → Set X) : Prop :=
  ∀ y : Y, ∃ V ∈ 𝓝 y, Bornology.IsBounded (⋃ z ∈ V, Φ z)

lemma isLocallyBoundedMap_def {Y X : Type*} [TopologicalSpace Y] [Bornology X]
    (Φ : Y → Set X) :
    IsLocallyBoundedMap Φ ↔ ∀ y : Y, ∃ V ∈ 𝓝 y, Bornology.IsBounded (⋃ z ∈ V, Φ z) := Iff.rfl

/-- Uniform boundedness of a multifunction $\Phi$: the total image
$\Phi(Y) = \bigcup_{y \in Y} \Phi(y)$ is bounded. -/
def IsUniformlyBoundedMap {Y X : Type*} [Bornology X] (Φ : Y → Set X) : Prop :=
  Bornology.IsBounded (⋃ y : Y, Φ y)

lemma isUniformlyBoundedMap_def {Y X : Type*} [Bornology X] (Φ : Y → Set X) :
    IsUniformlyBoundedMap Φ ↔ Bornology.IsBounded (⋃ y : Y, Φ y) := Iff.rfl

/-- The parametric value function $v(y) = \sup_{x \in \Phi(y)} u(x, y)$ in $\overline{\mathbb{R}}$,
evaluating to $-\infty$ (`⊥`) when $\Phi(y) = \emptyset$. -/
noncomputable def valueFn {X Y : Type*} (u : X → Y → EReal) (Φ : Y → Set X) (y : Y) : EReal :=
  ⨆ x ∈ Φ y, u x y

lemma valueFn_def {X Y : Type*} (u : X → Y → EReal) (Φ : Y → Set X) (y : Y) :
    valueFn u Φ y = ⨆ x ∈ Φ y, u x y := rfl

/-- When $\Phi(y) = \emptyset$, the value function $v(y)$ equals $-\infty$ (`⊥`). -/
@[simp, grind =]
theorem valueFn_of_eq_empty {X Y : Type*} {u : X → Y → EReal} {Φ : Y → Set X} {y : Y}
    (hy : Φ y = ∅) : valueFn u Φ y = ⊥ := by
  simp [valueFn, hy]

/-- When $y \notin \mathrm{dom}\,\Phi$, $v(y) = -\infty$. -/
theorem valueFn_of_notMem_dom {X Y : Type*} {u : X → Y → EReal} {Φ : Y → Set X} {y : Y}
    (hy : y ∉ domMap Φ) : valueFn u Φ y = ⊥ := by
  rw [mem_domMap_iff, Set.not_nonempty_iff_eq_empty] at hy
  exact valueFn_of_eq_empty hy

/-- For every feasible $x \in \Phi(y)$, $u(x, y) \le v(y)$. -/
theorem le_valueFn {X Y : Type*} {u : X → Y → EReal} {Φ : Y → Set X} {y : Y} {x : X}
    (hx : x ∈ Φ y) : u x y ≤ valueFn u Φ y :=
  le_iSup₂ (f := fun x _ ↦ u x y) x hx

/-- The parametric solution mapping $S(y) = \{x \in \Phi(y) \mid u(x, y) = v(y)\}$. -/
noncomputable def solMap {X Y : Type*} (u : X → Y → EReal) (Φ : Y → Set X) (y : Y) : Set X :=
  {x ∈ Φ y | u x y = valueFn u Φ y}

lemma solMap_def {X Y : Type*} (u : X → Y → EReal) (Φ : Y → Set X) (y : Y) :
    solMap u Φ y = {x ∈ Φ y | u x y = valueFn u Φ y} := rfl

@[simp, grind =]
lemma mem_solMap_iff {X Y : Type*} {u : X → Y → EReal} {Φ : Y → Set X} {y : Y} {x : X} :
    x ∈ solMap u Φ y ↔ x ∈ Φ y ∧ u x y = valueFn u Φ y := Iff.rfl

/-- The solution mapping is a submapping of the feasible mapping: $S(y) \subseteq \Phi(y)$. -/
theorem solMap_subset {X Y : Type*} (u : X → Y → EReal) (Φ : Y → Set X) (y : Y) :
    solMap u Φ y ⊆ Φ y := fun _ hx ↦ hx.1

/-- The outer graphical limit
$(g\text{-}\limsup_k \Phi^k)(y) = \{x \mid (y, x) \in \limsup_k \mathrm{gph}\,\Phi^k\}$. -/
def gLimsup {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (y : Y) : Set X :=
  {x | (y, x) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ graphMap (Φ k))}

lemma gLimsup_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (y : Y) :
    gLimsup Φ y = {x | (y, x) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ graphMap (Φ k))} := rfl

@[simp, grind =]
lemma mem_gLimsup_iff {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : ℕ → Y → Set X} {y : Y} {x : X} :
    x ∈ gLimsup Φ y ↔ (y, x) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ graphMap (Φ k)) := Iff.rfl

/-- The inner graphical limit
$(g\text{-}\liminf_k \Phi^k)(y) = \{x \mid (y, x) \in \liminf_k \mathrm{gph}\,\Phi^k\}$. -/
def gLiminf {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (y : Y) : Set X :=
  {x | (y, x) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ graphMap (Φ k))}

lemma gLiminf_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (y : Y) :
    gLiminf Φ y = {x | (y, x) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ graphMap (Φ k))} := rfl

@[simp, grind =]
lemma mem_gLiminf_iff {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : ℕ → Y → Set X} {y : Y} {x : X} :
    x ∈ gLiminf Φ y ↔ (y, x) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ graphMap (Φ k)) := Iff.rfl

/-- The outer continuous limit
$(c\text{-}\limsup_k \Phi^k)(y) = \bigcup_{y^k \to y} \limsup_k \Phi^k(y^k)$. -/
def cLimsup {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (y : Y) : Set X :=
  {x | ∃ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) ∧
    x ∈ TopologicalSpace.seqSetLimsup (fun k ↦ Φ k (yk k))}

lemma cLimsup_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (y : Y) :
    cLimsup Φ y = {x | ∃ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) ∧
      x ∈ TopologicalSpace.seqSetLimsup (fun k ↦ Φ k (yk k))} := rfl

@[simp, grind =]
lemma mem_cLimsup_iff {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : ℕ → Y → Set X} {y : Y} {x : X} :
    x ∈ cLimsup Φ y ↔ ∃ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) ∧
      x ∈ TopologicalSpace.seqSetLimsup (fun k ↦ Φ k (yk k)) := Iff.rfl

/-- The inner continuous limit
$(c\text{-}\liminf_k \Phi^k)(y) = \bigcap_{y^k \to y} \liminf_k \Phi^k(y^k)$. -/
def cLiminf {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (y : Y) : Set X :=
  {x | ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
    x ∈ TopologicalSpace.seqSetLiminf (fun k ↦ Φ k (yk k))}

lemma cLiminf_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (y : Y) :
    cLiminf Φ y = {x | ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
      x ∈ TopologicalSpace.seqSetLiminf (fun k ↦ Φ k (yk k))} := rfl

@[simp, grind =]
lemma mem_cLiminf_iff {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : ℕ → Y → Set X} {y : Y} {x : X} :
    x ∈ cLiminf Φ y ↔ ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
      x ∈ TopologicalSpace.seqSetLiminf (fun k ↦ Φ k (yk k)) := Iff.rfl

/-- Graphical convergence $\Phi^k \xrightarrow{g} \Phi$, defined by
$g\text{-}\liminf_k \Phi^k = \Phi = g\text{-}\limsup_k \Phi^k$. -/
def TendstoGraph {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (Ψ : Y → Set X) : Prop :=
  (∀ y, gLiminf Φ y = Ψ y) ∧ (∀ y, Ψ y = gLimsup Φ y)

lemma tendstoGraph_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (Ψ : Y → Set X) :
    TendstoGraph Φ Ψ ↔ (∀ y, gLiminf Φ y = Ψ y) ∧ (∀ y, Ψ y = gLimsup Φ y) := Iff.rfl

/-- Continuous convergence of multifunctions $\Phi^k \xrightarrow{c} \Phi$:
for every $y^k \to y$, $\Phi^k(y^k) \to \Phi(y)$ in the Painlevé–Kuratowski sense. -/
def TendstoContMap {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (Ψ : Y → Set X) : Prop :=
  ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
    TendstoPK (fun k ↦ Φ k (yk k)) (Ψ y)

lemma tendstoContMap_def {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (Ψ : Y → Set X) :
    TendstoContMap Φ Ψ ↔
      ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
        TendstoPK (fun k ↦ Φ k (yk k)) (Ψ y) := Iff.rfl

/-- Eventual nonempty-valuedness (env) of $\{\Phi^k\}$: there exists $N \in \mathbb{N}$ such
that $\Phi^k$ is nonempty-valued for every $k \ge N$. -/
def IsEnv {Y X : Type*} (Φ : ℕ → Y → Set X) : Prop :=
  ∃ N : ℕ, ∀ k ≥ N, IsNonemptyValued (Φ k)

lemma isEnv_def {Y X : Type*} (Φ : ℕ → Y → Set X) :
    IsEnv Φ ↔ ∃ N : ℕ, ∀ k ≥ N, IsNonemptyValued (Φ k) := Iff.rfl

/-- Every eventually nonempty-valued multifunction sequence satisfies eventual nonempty-valuedness
along every convergent sequence $y^k \to y$. -/
theorem IsEnv.eventuallyNonempty_comp {Y X : Type*} {Φ : ℕ → Y → Set X} (h : IsEnv Φ)
    (yk : ℕ → Y) : IsEventuallyNonemptyValuedSeq (fun k ↦ Φ k (yk k)) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun k hk ↦ hN k hk (yk k)⟩

/-- Eventual uniform boundedness (eub) of $\{\Phi^k\}$: $\{\Phi^k(Y)\}$ is eventually
bounded. -/
def IsEub {Y X : Type*} [Bornology X] (Φ : ℕ → Y → Set X) : Prop :=
  IsEventuallyBounded (fun k ↦ ⋃ y : Y, Φ k y)

lemma isEub_def {Y X : Type*} [Bornology X] (Φ : ℕ → Y → Set X) :
    IsEub Φ ↔ IsEventuallyBounded (fun k ↦ ⋃ y : Y, Φ k y) := Iff.rfl

/-- Eventual local boundedness (elb) of $\{\Phi^k\}$: for every $y^k \to y$,
$\{\Phi^k(y^k)\}$ is eventually bounded. -/
def IsElb {Y X : Type*} [TopologicalSpace Y] [Bornology X] (Φ : ℕ → Y → Set X) : Prop :=
  ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
    IsEventuallyBounded (fun k ↦ Φ k (yk k))

lemma isElb_def {Y X : Type*} [TopologicalSpace Y] [Bornology X] (Φ : ℕ → Y → Set X) :
    IsElb Φ ↔ ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
      IsEventuallyBounded (fun k ↦ Φ k (yk k)) := Iff.rfl

/-- Strong eventual local boundedness (selb) of $\{\Phi^k\}$: for every $y^k \to y$,
$\{\Phi^k(y^k)\}$ is strongly eventually bounded. -/
def IsSelb {Y X : Type*} [TopologicalSpace Y] [Bornology X] (Φ : ℕ → Y → Set X) : Prop :=
  ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
    IsStronglyEventuallyBounded (fun k ↦ Φ k (yk k))

lemma isSelb_def {Y X : Type*} [TopologicalSpace Y] [Bornology X] (Φ : ℕ → Y → Set X) :
    IsSelb Φ ↔ ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
      IsStronglyEventuallyBounded (fun k ↦ Φ k (yk k)) := Iff.rfl

/-- Every strongly eventually locally bounded multifunction sequence is eventually locally
bounded. -/
theorem IsSelb.isElb {Y X : Type*} [TopologicalSpace Y] [Bornology X]
    {Φ : ℕ → Y → Set X} (h : IsSelb Φ) : IsElb Φ := fun y yk hyk ↦
  (h y yk hyk).1

/-- Every eventually uniformly bounded multifunction sequence is eventually locally bounded. -/
theorem IsEub.isElb {Y X : Type*} [TopologicalSpace Y] [Bornology X]
    {Φ : ℕ → Y → Set X} (h : IsEub Φ) : IsElb Φ := by
  intro y yk _
  obtain ⟨N, hB⟩ := h
  refine ⟨N, hB.subset ?_⟩
  rintro x hx
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨k, hk, mem_iUnion.mpr ⟨yk k, hxk⟩⟩

/-- If $\{\Phi^k\}$ is elb and env, then it is selb. -/
theorem IsElb.isSelb_of_isEnv {Y X : Type*} [TopologicalSpace Y] [Bornology X]
    {Φ : ℕ → Y → Set X} (helb : IsElb Φ) (henv : IsEnv Φ) : IsSelb Φ :=
  fun y yk hyk ↦
    ⟨helb y yk hyk, (henv.eventuallyNonempty_comp yk).tail_nonempty⟩

/-- Neighborhood characterization of eventual local boundedness on first-countable spaces:
`IsElb Φ` iff for every $y$, there is a neighborhood $V \in \mathcal{N}(y)$ such that
$\{\Phi^k(V)\}$ is eventually bounded. -/
theorem isElb_iff_exists_nhds {Y X : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [PseudoMetricSpace X] {Φ : ℕ → Y → Set X} :
    IsElb Φ ↔ ∀ y : Y, ∃ V ∈ 𝓝 y, IsEventuallyBounded (fun k ↦ ⋃ z ∈ V, Φ k z) := by
  refine ⟨fun helb y ↦ ?_, fun h y yk hyk ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨V, hV⟩ := (𝓝 y).exists_antitone_basis
    rcases (univ : Set X).eq_empty_or_nonempty with hempty | ⟨x₀, _⟩
    · refine hnot univ univ_mem ⟨0, Bornology.isBounded_empty.subset fun x _ ↦ ?_⟩
      exfalso; have := hempty.subset (mem_univ x); exact this
    have hstep : ∀ (j : ℕ), ∃ k ≥ j, ∃ z ∈ V j, ∃ x ∈ Φ k z,
        x ∉ Metric.closedBall x₀ (j : ℝ) := fun j ↦ by
      have hnb : ¬ IsEventuallyBounded (fun k ↦ ⋃ z ∈ V j, Φ k z) := hnot (V j) (hV.mem j)
      have hnot_ball : ¬ (⋃ k ≥ j, ⋃ z ∈ V j, Φ k z) ⊆ Metric.closedBall x₀ (j : ℝ) := fun hsub ↦
        hnb ⟨j, Metric.isBounded_closedBall.subset hsub⟩
      rw [not_subset] at hnot_ball
      obtain ⟨x, hx, hnx⟩ := hnot_ball
      obtain ⟨k, hk, hx'⟩ := mem_iUnion₂.mp hx
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx'
      exact ⟨k, hk, z, hz, x, hxz, hnx⟩
    have h0 := hstep 0
    let φ : ℕ → ℕ := Nat.rec h0.choose fun j prev ↦ (hstep (max (j + 1) (prev + 1))).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
      lt_of_lt_of_le (Nat.lt_succ_self (φ j))
        ((le_max_right (j + 1) (φ j + 1)).trans
          (hstep (max (j + 1) (φ j + 1))).choose_spec.1)
    have hpair : ∀ j : ℕ, ∃ z ∈ V j, ∃ x ∈ Φ (φ j) z, x ∉ Metric.closedBall x₀ (j : ℝ) := by
      intro j
      cases j with
      | zero => exact h0.choose_spec.2
      | succ m =>
        obtain ⟨z, hz, x, hxz, hnx⟩ := (hstep (max (m + 1) (φ m + 1))).choose_spec.2
        refine ⟨z, hV.antitone (le_max_left _ _) hz, x, hxz, fun hmem ↦ hnx ?_⟩
        exact Metric.closedBall_subset_closedBall
          (Nat.cast_le.mpr (le_max_left (m + 1) (φ m + 1))) hmem
    choose u hu_mem w hw_mem hw_nb using hpair
    have hu_tendsto : Tendsto u atTop (𝓝 y) :=
      hV.toHasBasis.tendsto_right_iff.mpr fun j _ ↦
        eventually_atTop.mpr ⟨j, fun m hm ↦ hV.antitone hm (hu_mem m)⟩
    obtain ⟨yk, hyk, hyk_sub⟩ := extend_subseq_tendsto hφ_mono hu_tendsto
    obtain ⟨N, hB⟩ := helb y yk hyk
    obtain ⟨R, hR⟩ := hB.subset_closedBall x₀
    obtain ⟨K, hK⟩ := exists_nat_gt R
    let J := max K N
    have hwJ : w J ∈ ⋃ k ≥ N, Φ k (yk k) :=
      mem_iUnion₂.mpr ⟨φ J, (le_max_right K N).trans (hφ_mono.id_le J),
        hyk_sub J ▸ hw_mem J⟩
    have hballJ : w J ∈ Metric.closedBall x₀ R := hR hwJ
    have hballJ' : w J ∈ Metric.closedBall x₀ (J : ℝ) :=
      Metric.closedBall_subset_closedBall
        (le_trans hK.le (Nat.cast_le.mpr (le_max_left K N))) hballJ
    exact hw_nb J hballJ'
  · obtain ⟨V, hV, N₀, hB⟩ := h y
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hyk.eventually hV)
    refine ⟨max N₀ N₁, hB.subset ?_⟩
    rintro x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k, (le_max_left N₀ N₁).trans hk,
      mem_iUnion₂.mpr ⟨yk k, hN₁ k ((le_max_right N₀ N₁).trans hk), hxk⟩⟩

/-- If $\{\Phi^k\}$ is selb, then for every $y^k \to y$, the sequence $\{\Phi^k(y^k)\}$ is
strongly eventually bounded. -/
theorem IsSelb.stronglyEventuallyBounded {Y X : Type*} [TopologicalSpace Y] [Bornology X]
    {Φ : ℕ → Y → Set X} (h : IsSelb Φ) {y : Y} {yk : ℕ → Y} (hyk : Tendsto yk atTop (𝓝 y)) :
    IsStronglyEventuallyBounded (fun k ↦ Φ k (yk k)) := h y yk hyk

/-- For any multifunction sequence,
$c\text{-}\liminf_k \Phi^k \subseteq g\text{-}\liminf_k \Phi^k$. -/
theorem cLiminf_subset_gLiminf {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (y : Y) : cLiminf Φ y ⊆ gLiminf Φ y := by
  intro x hx
  have hx' := hx (fun _ ↦ y) tendsto_const_nhds
  rw [mem_gLiminf_iff, TopologicalSpace.mem_seqSetLiminf_iff]
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  rw [TopologicalSpace.mem_seqSetLiminf_iff] at hx'
  refine (hx' V hV).mono fun k ⟨z, hzV, hzΦ⟩ ↦ ⟨(y, z), hUV ⟨mem_of_mem_nhds hU, hzV⟩, hzΦ⟩

/-- For any multifunction sequence,
$c\text{-}\liminf_k \Phi^k \subseteq c\text{-}\limsup_k \Phi^k$. -/
theorem cLiminf_subset_cLimsup {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (y : Y) : cLiminf Φ y ⊆ cLimsup Φ y := fun _ hx ↦
  ⟨fun _ ↦ y, tendsto_const_nhds,
    TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _ (hx (fun _ ↦ y) tendsto_const_nhds)⟩

/-- For any multifunction sequence,
$g\text{-}\liminf_k \Phi^k \subseteq g\text{-}\limsup_k \Phi^k$. -/
theorem gLiminf_subset_gLimsup {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) (y : Y) : gLiminf Φ y ⊆ gLimsup Φ y := fun _ hx ↦
  TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _ hx

/-- Graphical outer limit set identity:
$\limsup_k \mathrm{gph}\,\Phi^k = \mathrm{gph}(g\text{-}\limsup_k \Phi^k)$. -/
theorem graphMap_seqSetLimsup_eq {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) :
    TopologicalSpace.seqSetLimsup (fun k ↦ graphMap (Φ k)) = graphMap (gLimsup Φ) := by
  ext ⟨y, x⟩
  simp [gLimsup]

/-- Graphical inner limit set identity:
$\liminf_k \mathrm{gph}\,\Phi^k = \mathrm{gph}(g\text{-}\liminf_k \Phi^k)$. -/
theorem graphMap_seqSetLiminf_eq {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (Φ : ℕ → Y → Set X) :
    TopologicalSpace.seqSetLiminf (fun k ↦ graphMap (Φ k)) = graphMap (gLiminf Φ) := by
  ext ⟨y, x⟩
  simp [gLiminf]

/-- Graphical convergence holds if and only if $\mathrm{gph}\,\Phi^k \to \mathrm{gph}\,\Phi$ in
Painlevé–Kuratowski sense. -/
theorem tendstoGraph_iff_tendstoPK_graphMap {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} :
    TendstoGraph Φ Ψ ↔ TendstoPK (fun k ↦ graphMap (Φ k)) (graphMap Ψ) := by
  rw [tendstoGraph_def, tendstoPK_def, graphMap_seqSetLimsup_eq, graphMap_seqSetLiminf_eq]
  refine ⟨fun ⟨hinf, hsup⟩ ↦ ⟨?_, ?_⟩, fun ⟨hsup, hinf⟩ ↦ ⟨?_, ?_⟩⟩
  · ext ⟨y, x⟩; simp [← hsup y]
  · ext ⟨y, x⟩; simp [hinf y]
  · intro y; ext x; exact (congrFun (congrArg (fun S p ↦ p ∈ S) hinf) (y, x)).to_iff
  · intro y; ext x; exact (congrFun (congrArg (fun S p ↦ p ∈ S) hsup) (y, x)).to_iff.symm

/-- First-countable characterization of outer graphical limit:
$x \in (g\text{-}\limsup_k \Phi^k)(y)$ iff there exist $y^j \to y$, $k_j \uparrow \infty$, and
$x^j \in \Phi^{k_j}(y^j)$ with $x^j \to x$. -/
theorem mem_gLimsup_iff_exists_subseq {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X]
    {Φ : ℕ → Y → Set X} {y : Y} {x : X} :
    x ∈ gLimsup Φ y ↔
      ∃ (φ : ℕ → ℕ) (yk : ℕ → Y) (xk : ℕ → X),
        StrictMono φ ∧ Tendsto yk atTop (𝓝 y) ∧ Tendsto xk atTop (𝓝 x) ∧
          ∀ j : ℕ, xk j ∈ Φ (φ j) (yk j) := by
  rw [mem_gLimsup_iff, TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq]
  refine ⟨fun ⟨φ, p, hφ, hp, hpg⟩ ↦ ?_, fun ⟨φ, yk, xk, hφ, hyk, hxk, hmem⟩ ↦ ?_⟩
  · rw [nhds_prod_eq] at hp
    exact ⟨φ, fun j ↦ (p j).1, fun j ↦ (p j).2, hφ, hp.fst, hp.snd, fun j ↦ hpg j⟩
  · refine ⟨φ, fun j ↦ (yk j, xk j), hφ, hyk.prodMk_nhds hxk, fun j ↦ hmem j⟩

/-- First-countable characterization of inner graphical limit:
$x \in (g\text{-}\liminf_k \Phi^k)(y)$ iff there exist $y^k \to y$ and $x^k \to x$ with
$x^k \in \Phi^k(y^k)$ eventually. -/
theorem mem_gLiminf_iff_exists_seq {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X]
    {Φ : ℕ → Y → Set X} {y : Y} {x : X} :
    x ∈ gLiminf Φ y ↔
      ∃ (yk : ℕ → Y) (xk : ℕ → X),
        Tendsto yk atTop (𝓝 y) ∧ Tendsto xk atTop (𝓝 x) ∧ ∀ᶠ k in atTop, xk k ∈ Φ k (yk k) := by
  rw [mem_gLiminf_iff, TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
  refine ⟨fun ⟨p, hp, hpg⟩ ↦ ?_, fun ⟨yk, xk, hyk, hxk, hmem⟩ ↦ ?_⟩
  · rw [nhds_prod_eq] at hp
    exact ⟨fun k ↦ (p k).1, fun k ↦ (p k).2, hp.fst, hp.snd, hpg⟩
  · exact ⟨fun k ↦ (yk k, xk k), hyk.prodMk_nhds hxk, hmem⟩

/-- Every convergent sequence $y^k \to y$ yields
$\limsup_k \Phi^k(y^k) \subseteq (g\text{-}\limsup_k \Phi^k)(y)$ on first-countable spaces. -/
theorem seqSetLimsup_subset_gLimsup {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X]
    (Φ : ℕ → Y → Set X) {y : Y} {yk : ℕ → Y} (hyk : Tendsto yk atTop (𝓝 y)) :
    TopologicalSpace.seqSetLimsup (fun k ↦ Φ k (yk k)) ⊆ gLimsup Φ y := by
  intro x hx
  obtain ⟨φ, xk, hφ, hxk, hxmem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
  exact mem_gLimsup_iff_exists_subseq.mpr
    ⟨φ, fun j ↦ yk (φ j), xk, hφ, hyk.comp hφ.tendsto_atTop, hxk, hxmem⟩

/-- On first-countable spaces, the continuous outer limit equals the graphical outer limit:
$c\text{-}\limsup_k \Phi^k = g\text{-}\limsup_k \Phi^k$. -/
theorem cLimsup_eq_gLimsup {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X]
    (Φ : ℕ → Y → Set X) (y : Y) : cLimsup Φ y = gLimsup Φ y := by
  refine subset_antisymm (fun x ⟨yk, hyk, hx⟩ ↦ seqSetLimsup_subset_gLimsup Φ hyk hx)
    fun x hx ↦ ?_
  obtain ⟨φ, yk, xk, hφ, hyk, hxk, hmem⟩ := mem_gLimsup_iff_exists_subseq.mp hx
  obtain ⟨yk', hyk', hyk_sub⟩ := extend_subseq_tendsto hφ hyk
  refine ⟨yk', hyk', TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
    ⟨φ, xk, hφ, hxk, fun j ↦ ?_⟩⟩
  rw [hyk_sub j]
  exact hmem j

/-- Characterization of $g\text{-}\limsup_k \Phi^k \subseteq \Psi$ via convergent parameter
sequences on first-countable spaces. -/
theorem gLimsup_subset_iff {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} :
    (∀ y, gLimsup Φ y ⊆ Ψ y) ↔
      ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
        TopologicalSpace.seqSetLimsup (fun k ↦ Φ k (yk k)) ⊆ Ψ y := by
  refine ⟨fun h y yk hyk ↦ (seqSetLimsup_subset_gLimsup Φ hyk).trans (h y), fun h y x hx ↦ ?_⟩
  rw [← cLimsup_eq_gLimsup] at hx
  obtain ⟨yk, hyk, hx'⟩ := hx
  exact h y yk hyk hx'

/-- Characterization of $\Psi \subseteq c\text{-}\liminf_k \Phi^k$ via convergent parameter
sequences. -/
theorem subset_cLiminf_iff {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} :
    (∀ y, Ψ y ⊆ cLiminf Φ y) ↔
      ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
        Ψ y ⊆ TopologicalSpace.seqSetLiminf (fun k ↦ Φ k (yk k)) :=
  ⟨fun h y yk hyk _ hx ↦ h y hx yk hyk, fun h y _ hx yk hyk ↦ h y yk hyk hx⟩

/-- Continuous convergence of multifunctions holds iff $\Psi \subseteq c\text{-}\liminf_k \Phi^k$
and $g\text{-}\limsup_k \Phi^k \subseteq \Psi$, or equivalently
$c\text{-}\liminf_k \Phi^k = \Psi = g\text{-}\limsup_k \Phi^k$. -/
theorem tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} :
    TendstoContMap Φ Ψ ↔ (∀ y, Ψ y ⊆ cLiminf Φ y) ∧ (∀ y, gLimsup Φ y ⊆ Ψ y) := by
  rw [tendstoContMap_def, subset_cLiminf_iff, gLimsup_subset_iff]
  refine ⟨fun h ↦ ⟨fun y yk hyk ↦ (tendstoPK_iff_subset.mp (h y yk hyk)).2,
      fun y yk hyk ↦ (tendstoPK_iff_subset.mp (h y yk hyk)).1⟩,
    fun ⟨hinf, hsup⟩ y yk hyk ↦
      tendstoPK_iff_subset.mpr ⟨hsup y yk hyk, hinf y yk hyk⟩⟩

/-- Every continuously convergent multifunction sequence is graphically convergent. -/
theorem TendstoContMap.tendstoGraph {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} (h : TendstoContMap Φ Ψ) :
    TendstoGraph Φ Ψ := by
  obtain ⟨hinf, hsup⟩ := tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp h
  refine ⟨fun y ↦ subset_antisymm ?_ ?_, fun y ↦ subset_antisymm ?_ (hsup y)⟩
  · exact (gLiminf_subset_gLimsup Φ y).trans (hsup y)
  · exact (hinf y).trans (cLiminf_subset_gLiminf Φ y)
  · exact (hinf y).trans ((cLiminf_subset_gLiminf Φ y).trans (gLiminf_subset_gLimsup Φ y))

/-- Under continuous convergence $\Phi^k \xrightarrow{c} \Psi$ on first-countable spaces, the
limit multifunction $\Psi$ is closed-valued and outer semicontinuous. -/
theorem TendstoContMap.isClosedGraph {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} (h : TendstoContMap Φ Ψ) :
    IsClosedGraph Ψ := by
  have hpk := tendstoGraph_iff_tendstoPK_graphMap.mp h.tendstoGraph
  rw [isClosedGraph_def, ← hpk.1]
  exact TopologicalSpace.isClosed_seqSetLimsup _

/-- Under graphical convergence $\Phi^k \xrightarrow{g} \Psi$, the limit multifunction $\Psi$ has
closed graph (hence is outer semicontinuous and closed-valued). -/
theorem TendstoGraph.isClosedGraph {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} (h : TendstoGraph Φ Ψ) :
    IsClosedGraph Ψ := by
  have hpk := tendstoGraph_iff_tendstoPK_graphMap.mp h
  rw [isClosedGraph_def, ← hpk.1]
  exact TopologicalSpace.isClosed_seqSetLimsup _

/-- Characterization of continuous convergence of multifunctions by
$c\text{-}\liminf_k \Phi^k = \Psi = g\text{-}\limsup_k \Phi^k$. -/
theorem tendstoContMap_iff_cLiminf_eq_and_gLimsup_eq
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} :
    TendstoContMap Φ Ψ ↔ (∀ y, cLiminf Φ y = Ψ y) ∧ (∀ y, Ψ y = gLimsup Φ y) := by
  rw [tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset]
  refine ⟨fun ⟨hinf, hsup⟩ ↦ ⟨fun y ↦ subset_antisymm ?_ (hinf y),
      fun y ↦ subset_antisymm ?_ (hsup y)⟩,
    fun ⟨hinf, hsup⟩ ↦ ⟨fun y ↦ (hinf y).symm.subset, fun y ↦ (hsup y).symm.subset⟩⟩
  · exact (cLiminf_subset_gLiminf Φ y).trans ((gLiminf_subset_gLimsup Φ y).trans (hsup y))
  · exact (hinf y).trans ((cLiminf_subset_gLiminf Φ y).trans (gLiminf_subset_gLimsup Φ y))

/-- Every outer semicontinuous multifunction is closed-valued. -/
theorem IsOsc.isClosedValued {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : Y → Set X} (h : IsOsc Φ) : IsClosedValued Φ := fun y ↦ by
  apply isClosed_of_closure_subset
  rw [← TopologicalSpace.seqSetLimsup_const]
  exact h y (fun _ ↦ y) tendsto_const_nhds

/-- Every multifunction with a closed graph is outer semicontinuous. -/
theorem isOsc_of_isClosedGraph {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Ψ : Y → Set X} (h : IsClosedGraph Ψ) : IsOsc Ψ := by
  intro y yk hyk x hx
  rw [TopologicalSpace.mem_seqSetLimsup_iff] at hx
  have hmem : (y, x) ∈ closure (graphMap Ψ) := by
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hyk.eventually hU)
    obtain ⟨k, hk, z, hzV, hzΨ⟩ := frequently_atTop.mp (hx V hV) K
    exact ⟨(yk k, z), hUV ⟨hK k hk, hzV⟩, hzΨ⟩
  rw [h.closure_eq] at hmem
  exact hmem

/-- Under graphical convergence $\Phi^k \xrightarrow{g} \Psi$, the limit multifunction $\Psi$ is
outer semicontinuous. -/
theorem TendstoGraph.isOsc {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} (h : TendstoGraph Φ Ψ) :
    IsOsc Ψ :=
  isOsc_of_isClosedGraph h.isClosedGraph

/-- Under graphical convergence $\Phi^k \xrightarrow{g} \Psi$, the limit multifunction $\Psi$ is
closed-valued. -/
theorem TendstoGraph.isClosedValued {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} (h : TendstoGraph Φ Ψ) :
    IsClosedValued Ψ :=
  h.isOsc.isClosedValued

/-- Under continuous convergence $\Phi^k \xrightarrow{c} \Psi$ on first-countable spaces, the
limit multifunction $\Psi$ is outer semicontinuous. -/
theorem TendstoContMap.isOsc {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} (h : TendstoContMap Φ Ψ) :
    IsOsc Ψ :=
  h.tendstoGraph.isOsc

/-- Under continuous convergence $\Phi^k \xrightarrow{c} \Psi$, the limit multifunction $\Psi$ is
closed-valued. -/
theorem TendstoContMap.isClosedValued {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} (h : TendstoContMap Φ Ψ) :
    IsClosedValued Ψ := fun y ↦ by
  rw [← (h y (fun _ ↦ y) tendsto_const_nhds).1]
  exact TopologicalSpace.isClosed_seqSetLimsup _

/-- Pointwise formula for inner graphical limit on first-countable spaces:
$(g\text{-}\liminf_k \Phi^k)(y) = \bigcup_{y^k \to y} \liminf_k \Phi^k(y^k)$. -/
theorem gLiminf_eq_iUnion {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X]
    (Φ : ℕ → Y → Set X) (y : Y) :
    gLiminf Φ y = ⋃ (yk : ℕ → Y) (_ : Tendsto yk atTop (𝓝 y)),
      TopologicalSpace.seqSetLiminf (fun k ↦ Φ k (yk k)) := by
  ext x
  simp only [mem_iUnion, exists_prop]
  refine ⟨fun hx ↦ ?_, fun ⟨yk, hyk, hx⟩ ↦ ?_⟩
  · obtain ⟨yk, xk, hyk, hxk, hmem⟩ := mem_gLiminf_iff_exists_seq.mp hx
    exact ⟨yk, hyk, TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr ⟨xk, hxk, hmem⟩⟩
  · obtain ⟨xk, hxk, hmem⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hx
    exact mem_gLiminf_iff_exists_seq.mpr ⟨yk, xk, hyk, hxk, hmem⟩

/-- On first-countable spaces, $\Phi$ is outer semicontinuous if and only if
$g\text{-}\limsup_k \Phi \subseteq \Phi$ for the stationary sequence $\Phi^k \equiv \Phi$. -/
theorem isOsc_iff_gLimsup_const {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X] {Φ : Y → Set X} :
    IsOsc Φ ↔ ∀ y : Y, gLimsup (fun _ ↦ Φ) y ⊆ Φ y :=
  gLimsup_subset_iff.symm

/-- A multifunction $\Phi$ is inner semicontinuous if and only if
$\Phi \subseteq c\text{-}\liminf_k \Phi$ for the stationary sequence $\Phi^k \equiv \Phi$. -/
theorem isIsc_iff_subset_cLiminf_const {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Φ : Y → Set X} :
    IsIsc Φ ↔ ∀ y : Y, Φ y ⊆ cLiminf (fun _ ↦ Φ) y :=
  subset_cLiminf_iff.symm

/-- A multifunction $\Phi$ is continuous (both outer and inner semicontinuous) if and only if
the stationary sequence $\Phi^k \equiv \Phi$ converges continuously to $\Phi$. -/
theorem isContinuousMap_iff_tendstoContMap_const {Y X : Type*}
    [TopologicalSpace Y] [TopologicalSpace X] {Φ : Y → Set X} :
    IsContinuousMap Φ ↔ TendstoContMap (fun _ ↦ Φ) Φ := by
  simp only [isContinuousMap_def, isOsc_def, isIsc_def, tendstoContMap_def, tendstoPK_iff_subset]
  exact ⟨fun ⟨ho, hi⟩ y yk hyk ↦ ⟨ho y yk hyk, hi y yk hyk⟩,
    fun h ↦ ⟨fun y yk hyk ↦ (h y yk hyk).1, fun y yk hyk ↦ (h y yk hyk).2⟩⟩

/-- On first-countable parameter spaces and pseudometric target spaces, the stationary sequence
$\Phi^k \equiv \Phi$ is eventually locally bounded if and only if $\Phi$ is locally bounded. -/
theorem isElb_const_iff_isLocallyBoundedMap {Y X : Type*}
    [TopologicalSpace Y] [FirstCountableTopology Y] [PseudoMetricSpace X] {Φ : Y → Set X} :
    IsElb (fun _ ↦ Φ) ↔ IsLocallyBoundedMap Φ := by
  rw [isElb_iff_exists_nhds, isLocallyBoundedMap_def]
  refine forall_congr' fun y ↦ exists_congr fun V ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨N, hB⟩ ↦ hB.subset fun x hx ↦ mem_iUnion₂.mpr ⟨N, le_rfl, hx⟩,
    fun hB ↦ ⟨0, hB.subset (iUnion₂_subset fun _ _ ↦ Subset.rfl)⟩⟩

/-- The stationary sequence $\Phi^k \equiv \Phi$ is eventually uniformly bounded if and only if
$\Phi$ is uniformly bounded. -/
theorem isEub_const_iff_isUniformlyBoundedMap {Y X : Type*} [Bornology X] {Φ : Y → Set X} :
    IsEub (fun _ ↦ Φ) ↔ IsUniformlyBoundedMap Φ := by
  rw [isEub_def, isEventuallyBounded_def, isUniformlyBoundedMap_def]
  exact ⟨fun ⟨N, hB⟩ ↦ hB.subset fun x hx ↦ mem_iUnion₂.mpr ⟨N, le_rfl, hx⟩,
    fun hB ↦ ⟨0, hB.subset (iUnion₂_subset fun _ _ ↦ Subset.rfl)⟩⟩

end Papers.arxiv_2608_25789
