module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziniu Liu, Aiping Li, "Cross-Silo
   De-Anonymization Under Local Differential Privacy: Threat Model, Phase Transition, and
   Coordination Necessity", arXiv:2606.16763 (v1), https://arxiv.org/abs/2606.16763v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Threat Model, Definitions, and Standing Assumptions for Cross-Silo De-Anonymization

Formalizes Section 3, Section 7.2, and
Appendix E of Ziniu Liu and Aiping Li, *Cross-Silo De-Anonymization Under Local
Differential Privacy: Threat Model, Phase Transition, and Coordination Necessity*
(`arXiv:2606.16763v1`).

## Main declarations

- `Papers.arxiv_2606_16763.personRecords`,
  `Papers.arxiv_2606_16763.PersonSiloAdjAt`,
  `Papers.arxiv_2606_16763.PersonSiloAdj`,
  `Papers.arxiv_2606_16763.PersonCrossSiloAdjAt`,
  `Papers.arxiv_2606_16763.PersonCrossSiloAdj`,
  `Papers.arxiv_2606_16763.personSiloAdjAt_iff_other_records_eq`,
  `Papers.arxiv_2606_16763.personCrossSiloAdj_iff_exists_personSiloAdjAt`:
  person-associated record subsets, within-silo person-level adjacency, and person-level
  cross-silo adjacency $\mathbf{D} \sim_{ps} \mathbf{D}'$.
- `Papers.arxiv_2606_16763.IsSiloPersonDP`,
  `Papers.arxiv_2606_16763.IsXSPDP`,
  `Papers.arxiv_2606_16763.isXSPDP_iff_isApproxIndistinguishable`,
  `Papers.arxiv_2606_16763.IsPufferfishCrossSiloDP`,
  `Papers.arxiv_2606_16763.isPufferfishCrossSiloDP_iff_isXSPDP`:
  within-silo person-level $(\varepsilon_i, \delta_i)$-DP, cross-silo person-level
  $(\varepsilon, \delta)$-XSP-DP, equivalence with
  `InformationTheory.IsApproxIndistinguishable`, and the Pufferfish privacy specialization
  (Section 3.2 Remark).
- `Papers.arxiv_2606_16763.pidRedundancy`,
  `Papers.arxiv_2606_16763.pidUniqueLeft`,
  `Papers.arxiv_2606_16763.pidUniqueRight`,
  `Papers.arxiv_2606_16763.pidSynergy`,
  `Papers.arxiv_2606_16763.synergyGapTwo`,
  `Papers.arxiv_2606_16763.synergyGap`,
  `Papers.arxiv_2606_16763.pid_williams_beer_two`,
  `Papers.arxiv_2606_16763.synergyGapTwo_eq_mutualInfo_sub`,
  `Papers.arxiv_2606_16763.leakageOrderParam`,
  `Papers.arxiv_2606_16763.leakageOrderParam_nonneg`,
  `Papers.arxiv_2606_16763.leakageOrderParam_le_one`:
  Williams--Beer 2-source minimum-mutual-information (MMI) Partial Information Decomposition,
  the synergy gap $\Delta_{\mathrm{syn}} = \mathrm{Syn} - \mathrm{Red}$, and the leakage order
  parameter $\Phi_k = I(Z; Y_{1:k}) / H(Z) \in [0, 1]$.
- `Papers.arxiv_2606_16763.SingleRecordSilo`,
  `Papers.arxiv_2606_16763.SingleRecordTuple`,
  `Papers.arxiv_2606_16763.jointProductMechanism`,
  `Papers.arxiv_2606_16763.CondIndepPairGiven`,
  `Papers.arxiv_2606_16763.CondIndepPrefixGiven`,
  `Papers.arxiv_2606_16763.IsUniformPrior`,
  `Papers.arxiv_2606_16763.NonCoordinatedMechanisms`:
  Assumptions 1--4 and non-coordinated mechanisms.
- `Papers.arxiv_2606_16763.rrFlipProb`,
  `Papers.arxiv_2606_16763.rrKeepProb`,
  `Papers.arxiv_2606_16763.rrChannel`,
  `Papers.arxiv_2606_16763.rrSingleSiloMI`,
  `Papers.arxiv_2606_16763.rrCmin`,
  `Papers.arxiv_2606_16763.rrBhattacharyyaDist`,
  `Papers.arxiv_2606_16763.rrBhattacharyyaCoeff`,
  `Papers.arxiv_2606_16763.rrCml`,
  `Papers.arxiv_2606_16763.kStar`,
  `Papers.arxiv_2606_16763.kStarML`:
  binary randomized-response channel $\mathrm{RR}_\varepsilon$ parameters, mutual information
  $I_1(\varepsilon)$, KL capacity $C_{\min}(\varepsilon)$, Bhattacharyya distance $B(\varepsilon)$
  and coefficient $\beta(\varepsilon)$, ML rate $C_{\mathrm{ML}}(\varepsilon)$, and critical silo
  thresholds $k^*$ and $k_{\mathrm{ML}}^*$.

## Source correspondence

From `compositional_privacy_draft.tex` (`arXiv:2606.16763v1`):
- `\label{def:adjacency}` (lines 339--349): `personRecords`, `PersonSiloAdjAt`, `PersonSiloAdj`,
  `PersonCrossSiloAdjAt`, `PersonCrossSiloAdj`, `personSiloAdjAt_iff_other_records_eq`,
  `personCrossSiloAdj_iff_exists_personSiloAdjAt`.
- `\label{def:xsp-dp}` (lines 354--362) and Pufferfish Remark (lines 364--379):
  `IsSiloPersonDP`, `IsXSPDP`, `isXSPDP_iff_isApproxIndistinguishable`,
  `IsPufferfishCrossSiloDP`, `isPufferfishCrossSiloDP_iff_isXSPDP`.
- `\label{def:synergy}` (lines 383--395) and `\label{app:pid}` (lines 1427--1472):
  `pidRedundancy`, `pidUniqueLeft`, `pidUniqueRight`, `pidSynergy`, `synergyGapTwo`,
  `synergyGap`, `pid_williams_beer_two`, `synergyGapTwo_eq_mutualInfo_sub`,
  `pidSynergy_eq_mutualInfo_of_zero`.
- `\label{def:order-param}` (lines 397--404): `leakageOrderParam`, `leakageOrderParam_nonneg`,
  `leakageOrderParam_le_one`.
- `\label{asm:single-record}` (lines 408--411): `SingleRecordSilo`, `SingleRecordTuple`,
  `attrTableToDataset`, `singleRecordSilo_attrTableToDataset`.
- `\label{asm:independence}` (lines 413--417): `jointProductMechanism`.
- `\label{asm:cond-indep}` (lines 419--422): `CondIndepPairGiven`, `CondIndepPrefixGiven`.
- `\label{asm:uniform}` (lines 424--427): `IsUniformPrior`,
  `shannonEntropyRVReal_of_isUniformPrior`.
- `\label{def:non-coordinated}` (lines 799--808): `NonCoordinatedMechanisms`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_16763

/-! ### Section 3.2: Person-level cross-silo adjacency and XSP-DP -/

section AdjacencyAndXSPDP

variable {P R : Type*}

/-- The set of records $D_i(p) = \{r \in D_i \mid \mathrm{owner}(r) = p\}$ in a local dataset
$D_i$ associated with person $p$. -/
def personRecords [DecidableEq P] (owner : R → P) (D : Finset R) (p : P) : Finset R :=
  D.filter fun r ↦ owner r = p

lemma personRecords_def [DecidableEq P] (owner : R → P) (D : Finset R) (p : P) :
    personRecords owner D p = D.filter fun r ↦ owner r = p := by rfl

@[simp, grind =]
lemma mem_personRecords_iff [DecidableEq P] {owner : R → P} {D : Finset R} {p : P} {r : R} :
    r ∈ personRecords owner D p ↔ r ∈ D ∧ owner r = p := by
  rw [personRecords_def, Finset.mem_filter]

@[simp]
lemma personRecords_empty [DecidableEq P] (owner : R → P) (p : P) :
    personRecords owner ∅ p = ∅ := by
  simp [personRecords_def]

/-- Two single-silo datasets $D, D'$ are person-level adjacent at person $p$ if their symmetric
difference is contained in $D(p) \cup D'(p)$:
$D \,\triangle\, D' \subseteq D(p) \cup D'(p)$. -/
def PersonSiloAdjAt [DecidableEq P] [DecidableEq R] (owner : R → P) (p : P)
    (D D' : Finset R) : Prop :=
  symmDiff D D' ⊆ personRecords owner D p ∪ personRecords owner D' p

lemma personSiloAdjAt_def [DecidableEq P] [DecidableEq R] (owner : R → P) (p : P)
    (D D' : Finset R) :
    PersonSiloAdjAt owner p D D' =
      (symmDiff D D' ⊆ personRecords owner D p ∪ personRecords owner D' p) := by rfl

@[simp, grind =]
lemma personSiloAdjAt_iff [DecidableEq P] [DecidableEq R] {owner : R → P} {p : P}
    {D D' : Finset R} :
    PersonSiloAdjAt owner p D D' ↔
      symmDiff D D' ⊆ personRecords owner D p ∪ personRecords owner D' p := by rfl

lemma personSiloAdjAt_refl [DecidableEq P] [DecidableEq R] (owner : R → P) (p : P) (D : Finset R) :
    PersonSiloAdjAt owner p D D := by
  simp [personSiloAdjAt_iff]

lemma PersonSiloAdjAt.symm [DecidableEq P] [DecidableEq R] {owner : R → P} {p : P}
    {D D' : Finset R} (h : PersonSiloAdjAt owner p D D') :
    PersonSiloAdjAt owner p D' D := by
  rw [personSiloAdjAt_iff] at h ⊢
  rw [symmDiff_comm, Finset.union_comm]
  exact h

/-- Equivalence of the symmetric-difference condition $D \,\triangle\, D' \subseteq D(p) \cup D'(p)$
with the statement that all records not associated with person $p$ are identical across $D$ and
$D'$. -/
theorem personSiloAdjAt_iff_other_records_eq [DecidableEq P] [DecidableEq R] {owner : R → P}
    {p : P} {D D' : Finset R} :
    PersonSiloAdjAt owner p D D' ↔ ∀ r : R, owner r ≠ p → (r ∈ D ↔ r ∈ D') := by
  rw [personSiloAdjAt_iff, Finset.subset_iff]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · by_contra hiff
    have hmem : r ∈ symmDiff D D' := by
      rw [Finset.mem_symmDiff]
      tauto
    have hp := h hmem
    rw [Finset.mem_union, mem_personRecords_iff, mem_personRecords_iff] at hp
    rcases hp with ⟨_, h1⟩ | ⟨_, h1⟩ <;> exact hr h1
  · rw [Finset.mem_symmDiff] at hr
    rw [Finset.mem_union, mem_personRecords_iff, mem_personRecords_iff]
    by_cases hp : owner r = p
    · rcases hr with ⟨hD, _⟩ | ⟨hD', _⟩
      · exact Or.inl ⟨hD, hp⟩
      · exact Or.inr ⟨hD', hp⟩
    · have heq := h r hp
      tauto

/-- Two single-silo datasets $D, D'$ are person-level adjacent if there exists a person $p$ such
that $D \,\triangle\, D' \subseteq D(p) \cup D'(p)$. -/
def PersonSiloAdj [DecidableEq P] [DecidableEq R] (owner : R → P) (D D' : Finset R) : Prop :=
  ∃ p : P, PersonSiloAdjAt owner p D D'

lemma personSiloAdj_def [DecidableEq P] [DecidableEq R] (owner : R → P) (D D' : Finset R) :
    PersonSiloAdj owner D D' = ∃ p : P, PersonSiloAdjAt owner p D D' := by rfl

@[simp, grind =]
lemma personSiloAdj_iff [DecidableEq P] [DecidableEq R] {owner : R → P} {D D' : Finset R} :
    PersonSiloAdj owner D D' ↔ ∃ p : P, PersonSiloAdjAt owner p D D' := by rfl

lemma PersonSiloAdj.symm [DecidableEq P] [DecidableEq R] {owner : R → P} {D D' : Finset R}
    (h : PersonSiloAdj owner D D') : PersonSiloAdj owner D' D :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.symm⟩

/-- Two $k$-silo dataset tuples $\mathbf{D}, \mathbf{D}'$ are person-level cross-silo adjacent at
person $p$ if $D_i \,\triangle\, D_i' \subseteq D_i(p) \cup D_i'(p)$ holds in every silo $i$. -/
def PersonCrossSiloAdjAt [DecidableEq P] [DecidableEq R] {k : ℕ} (owner : R → P) (p : P)
    (D D' : Fin k → Finset R) : Prop :=
  ∀ i : Fin k, PersonSiloAdjAt owner p (D i) (D' i)

lemma personCrossSiloAdjAt_def [DecidableEq P] [DecidableEq R] {k : ℕ} (owner : R → P) (p : P)
    (D D' : Fin k → Finset R) :
    PersonCrossSiloAdjAt owner p D D' = ∀ i : Fin k, PersonSiloAdjAt owner p (D i) (D' i) := by rfl

@[simp, grind =]
lemma personCrossSiloAdjAt_iff [DecidableEq P] [DecidableEq R] {k : ℕ} {owner : R → P} {p : P}
    {D D' : Fin k → Finset R} :
    PersonCrossSiloAdjAt owner p D D' ↔ ∀ i : Fin k, PersonSiloAdjAt owner p (D i) (D' i) := by
  rfl

lemma PersonCrossSiloAdjAt.symm [DecidableEq P] [DecidableEq R] {k : ℕ} {owner : R → P} {p : P}
    {D D' : Fin k → Finset R} (h : PersonCrossSiloAdjAt owner p D D') :
    PersonCrossSiloAdjAt owner p D' D :=
  fun i ↦ (h i).symm

/-- **Definition 1 (`\label{def:adjacency}` — Person-level cross-silo adjacency)**:
Two $k$-silo dataset tuples $\mathbf{D}, \mathbf{D}'$ are person-level cross-silo adjacent,
written $\mathbf{D} \sim_{ps} \mathbf{D}'$, if there exists a person $p$ such that for every silo
$i \in [k]$, $D_i \,\triangle\, D_i' \subseteq D_i(p) \cup D_i'(p)$. -/
def PersonCrossSiloAdj [DecidableEq P] [DecidableEq R] {k : ℕ} (owner : R → P)
    (D D' : Fin k → Finset R) : Prop :=
  ∃ p : P, PersonCrossSiloAdjAt owner p D D'

lemma personCrossSiloAdj_def [DecidableEq P] [DecidableEq R] {k : ℕ} (owner : R → P)
    (D D' : Fin k → Finset R) :
    PersonCrossSiloAdj owner D D' = ∃ p : P, PersonCrossSiloAdjAt owner p D D' := by rfl

@[simp, grind =]
lemma personCrossSiloAdj_iff [DecidableEq P] [DecidableEq R] {k : ℕ} {owner : R → P}
    {D D' : Fin k → Finset R} :
    PersonCrossSiloAdj owner D D' ↔ ∃ p : P, PersonCrossSiloAdjAt owner p D D' := by rfl

/-- Unfolding of `PersonCrossSiloAdj` directly into per-silo `PersonSiloAdjAt` conditions. -/
theorem personCrossSiloAdj_iff_exists_personSiloAdjAt [DecidableEq P] [DecidableEq R] {k : ℕ}
    {owner : R → P} {D D' : Fin k → Finset R} :
    PersonCrossSiloAdj owner D D' ↔ ∃ p : P, ∀ i : Fin k, PersonSiloAdjAt owner p (D i) (D' i) := by
  rfl

lemma PersonCrossSiloAdj.symm [DecidableEq P] [DecidableEq R] {k : ℕ} {owner : R → P}
    {D D' : Fin k → Finset R} (h : PersonCrossSiloAdj owner D D') :
    PersonCrossSiloAdj owner D' D :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.symm⟩

lemma PersonCrossSiloAdj.personSiloAdj [DecidableEq P] [DecidableEq R] {k : ℕ} {owner : R → P}
    {D D' : Fin k → Finset R} (h : PersonCrossSiloAdj owner D D') (i : Fin k) :
    PersonSiloAdj owner (D i) (D' i) :=
  let ⟨p, hp⟩ := h
  ⟨p, hp i⟩

/-- **Assumption 1 (`\label{asm:single-record}` — Single-record per silo)**:
A single-silo dataset $D$ satisfies the single-record assumption if $|D(p)| \le 1$ for every
person $p$. -/
def SingleRecordSilo [DecidableEq P] (owner : R → P) (D : Finset R) : Prop :=
  ∀ p : P, (personRecords owner D p).card ≤ 1

lemma singleRecordSilo_def [DecidableEq P] (owner : R → P) (D : Finset R) :
    SingleRecordSilo owner D = ∀ p : P, (personRecords owner D p).card ≤ 1 := by rfl

@[simp, grind =]
lemma singleRecordSilo_iff [DecidableEq P] {owner : R → P} {D : Finset R} :
    SingleRecordSilo owner D ↔ ∀ p : P, (personRecords owner D p).card ≤ 1 := by rfl

lemma singleRecordSilo_empty [DecidableEq P] (owner : R → P) :
    SingleRecordSilo owner ∅ := by
  rw [singleRecordSilo_iff]
  intro p
  simp

/-- **Assumption 1 (`\label{asm:single-record}` — Single-record cross-silo dataset tuple)**:
A $k$-silo dataset tuple $\mathbf{D}$ satisfies the single-record assumption if $|D_i(p)| \le 1$
for every person $p$ and every silo $i \in [k]$. -/
def SingleRecordTuple [DecidableEq P] {k : ℕ} (owner : R → P) (D : Fin k → Finset R) : Prop :=
  ∀ i : Fin k, SingleRecordSilo owner (D i)

lemma singleRecordTuple_def [DecidableEq P] {k : ℕ} (owner : R → P) (D : Fin k → Finset R) :
    SingleRecordTuple owner D = ∀ i : Fin k, SingleRecordSilo owner (D i) := by rfl

@[simp, grind =]
lemma singleRecordTuple_iff [DecidableEq P] {k : ℕ} {owner : R → P} {D : Fin k → Finset R} :
    SingleRecordTuple owner D ↔ ∀ i : Fin k, SingleRecordSilo owner (D i) := by rfl

/-- Canonical embedding of a complete person-attribute assignment $z : P \to A$ into a finite
dataset of pairs $(p, z(p)) \in P \times A$ with record owner projection `Prod.fst`. -/
def attrTableToDataset [Fintype P] [DecidableEq P] {A : Type*} [DecidableEq A]
    (z : P → A) : Finset (P × A) :=
  Finset.univ.image fun p ↦ (p, z p)

lemma attrTableToDataset_def [Fintype P] [DecidableEq P] {A : Type*} [DecidableEq A]
    (z : P → A) :
    attrTableToDataset z = Finset.univ.image fun p ↦ (p, z p) := by rfl

@[simp, grind =]
lemma personRecords_attrTableToDataset [Fintype P] [DecidableEq P] {A : Type*} [DecidableEq A]
    (z : P → A) (p : P) :
    personRecords Prod.fst (attrTableToDataset z) p = {(p, z p)} := by
  ext ⟨p', a⟩
  simp only [mem_personRecords_iff, attrTableToDataset_def, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.mk.injEq, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨q, rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨p', rfl, rfl⟩, rfl⟩

/-- Every complete person-attribute table $z : P \to A$ satisfies the single-record assumption
$|D(p)| = 1 \le 1$ at every person $p$. -/
theorem singleRecordSilo_attrTableToDataset [Fintype P] [DecidableEq P] {A : Type*}
    [DecidableEq A] (z : P → A) :
    SingleRecordSilo Prod.fst (attrTableToDataset z) := by
  rw [singleRecordSilo_iff]
  intro p
  simp

/-- Single-silo person-level $(\varepsilon_i, \delta_i)$-differential privacy on single-record
datasets. -/
def IsSiloPersonDP [DecidableEq P] [DecidableEq R] {Y : Type*} [MeasurableSpace Y]
    (owner : R → P) (M : Finset R → Measure Y) (ε δ : ℝ) : Prop :=
  ∀ ⦃D D' : Finset R⦄, SingleRecordSilo owner D → SingleRecordSilo owner D' →
    PersonSiloAdj owner D D' → ∀ S : Set Y, MeasurableSet S →
      (M D).real S ≤ Real.exp ε * (M D').real S + δ

lemma isSiloPersonDP_def [DecidableEq P] [DecidableEq R] {Y : Type*} [MeasurableSpace Y]
    (owner : R → P) (M : Finset R → Measure Y) (ε δ : ℝ) :
    IsSiloPersonDP owner M ε δ =
      (∀ ⦃D D' : Finset R⦄, SingleRecordSilo owner D → SingleRecordSilo owner D' →
        PersonSiloAdj owner D D' → ∀ S : Set Y, MeasurableSet S →
          (M D).real S ≤ Real.exp ε * (M D').real S + δ) := by rfl

@[simp, grind =]
lemma isSiloPersonDP_iff [DecidableEq P] [DecidableEq R] {Y : Type*} [MeasurableSpace Y]
    {owner : R → P} {M : Finset R → Measure Y} {ε δ : ℝ} :
    IsSiloPersonDP owner M ε δ ↔
      ∀ ⦃D D' : Finset R⦄, SingleRecordSilo owner D → SingleRecordSilo owner D' →
        PersonSiloAdj owner D D' → ∀ S : Set Y, MeasurableSet S →
          (M D).real S ≤ Real.exp ε * (M D').real S + δ := by rfl

/-- Equivalence of `IsSiloPersonDP` with `InformationTheory.IsApproxIndistinguishable` on adjacent
single-record datasets when $M$ outputs finite measures. -/
theorem isSiloPersonDP_iff_isApproxIndistinguishable [DecidableEq P] [DecidableEq R] {Y : Type*}
    [MeasurableSpace Y] {owner : R → P} {M : Finset R → Measure Y}
    (hFin : ∀ D, IsFiniteMeasure (M D)) {ε δ : ℝ} :
    IsSiloPersonDP owner M ε δ ↔
      ∀ ⦃D D' : Finset R⦄, SingleRecordSilo owner D → SingleRecordSilo owner D' →
        PersonSiloAdj owner D D' → IsApproxIndistinguishable ε δ (M D) (M D') := by
  rw [isSiloPersonDP_iff]
  refine ⟨fun h D D' hD hD' hadj ↦ ?_, fun h D D' hD hD' hadj S hS ↦ ?_⟩
  · have _ := hFin D
    have _ := hFin D'
    rw [isApproxIndistinguishable_iff_forall]
    intro S hS
    rw [approxIndistinguishableReal_iff]
    exact ⟨h hD hD' hadj S hS, h hD' hD hadj.symm S hS⟩
  · exact ((h hD hD' hadj).approxIndistinguishableReal hS).1

/-- **Definition 2 (`\label{def:xsp-dp}` — XSP-DP: Cross-Silo Person-level DP)**:
A joint mechanism $\mathcal{M} : (\mathrm{Fin}\,k \to \mathrm{Finset}\,R) \to
\mathrm{Measure}\,(\forall i, Y_i)$ satisfies $(\varepsilon, \delta)$-XSP-DP on single-record
cross-silo dataset tuples if for all person-level cross-silo adjacent pairs
$\mathbf{D} \sim_{ps} \mathbf{D}'$ and all measurable sets $S \subseteq \prod_i Y_i$,
$\Pr[\mathcal{M}(\mathbf{D}) \in S] \le e^\varepsilon \Pr[\mathcal{M}(\mathbf{D}') \in S] + \delta$.
-/
def IsXSPDP [DecidableEq P] [DecidableEq R] {k : ℕ} {Y : Fin k → Type*}
    [∀ i, MeasurableSpace (Y i)] (owner : R → P)
    (calM : (Fin k → Finset R) → Measure (∀ i : Fin k, Y i)) (ε δ : ℝ) : Prop :=
  ∀ ⦃D D' : Fin k → Finset R⦄, SingleRecordTuple owner D → SingleRecordTuple owner D' →
    PersonCrossSiloAdj owner D D' → ∀ S : Set (∀ i : Fin k, Y i), MeasurableSet S →
      (calM D).real S ≤ Real.exp ε * (calM D').real S + δ

lemma isXSPDP_def [DecidableEq P] [DecidableEq R] {k : ℕ} {Y : Fin k → Type*}
    [∀ i, MeasurableSpace (Y i)] (owner : R → P)
    (calM : (Fin k → Finset R) → Measure (∀ i : Fin k, Y i)) (ε δ : ℝ) :
    IsXSPDP owner calM ε δ =
      (∀ ⦃D D' : Fin k → Finset R⦄, SingleRecordTuple owner D → SingleRecordTuple owner D' →
        PersonCrossSiloAdj owner D D' → ∀ S : Set (∀ i : Fin k, Y i), MeasurableSet S →
          (calM D).real S ≤ Real.exp ε * (calM D').real S + δ) := by rfl

@[simp, grind =]
lemma isXSPDP_iff [DecidableEq P] [DecidableEq R] {k : ℕ} {Y : Fin k → Type*}
    [∀ i, MeasurableSpace (Y i)] {owner : R → P}
    {calM : (Fin k → Finset R) → Measure (∀ i : Fin k, Y i)} {ε δ : ℝ} :
    IsXSPDP owner calM ε δ ↔
      ∀ ⦃D D' : Fin k → Finset R⦄, SingleRecordTuple owner D → SingleRecordTuple owner D' →
        PersonCrossSiloAdj owner D D' → ∀ S : Set (∀ i : Fin k, Y i), MeasurableSet S →
          (calM D).real S ≤ Real.exp ε * (calM D').real S + δ := by rfl

/-- Equivalence of `IsXSPDP` with `InformationTheory.IsApproxIndistinguishable` across all
person-level cross-silo adjacent single-record dataset tuples. -/
theorem isXSPDP_iff_isApproxIndistinguishable [DecidableEq P] [DecidableEq R] {k : ℕ}
    {Y : Fin k → Type*} [∀ i, MeasurableSpace (Y i)] {owner : R → P}
    {calM : (Fin k → Finset R) → Measure (∀ i : Fin k, Y i)}
    (hFin : ∀ D, IsFiniteMeasure (calM D)) {ε δ : ℝ} :
    IsXSPDP owner calM ε δ ↔
      ∀ ⦃D D' : Fin k → Finset R⦄, SingleRecordTuple owner D → SingleRecordTuple owner D' →
        PersonCrossSiloAdj owner D D' → IsApproxIndistinguishable ε δ (calM D) (calM D') := by
  rw [isXSPDP_iff]
  refine ⟨fun h D D' hD hD' hadj ↦ ?_, fun h D D' hD hD' hadj S hS ↦ ?_⟩
  · have _ := hFin D
    have _ := hFin D'
    rw [isApproxIndistinguishable_iff_forall]
    intro S hS
    rw [approxIndistinguishableReal_iff]
    exact ⟨h hD hD' hadj S hS, h hD' hD hadj.symm S hS⟩
  · exact ((h hD hD' hadj).approxIndistinguishableReal hS).1

/-- **Remark 1 (Section 3.2, lines 364--379 — Pufferfish specialization)**:
Pufferfish $(\varepsilon, \delta)$-privacy with respect to the discriminative secret-pair class
$\mathcal{S} = \{(s_{p,\mathrm{in}}, s_{p,\mathrm{out}}) : p \in P\}$ over single-record dataset
tuples. -/
def IsPufferfishCrossSiloDP [DecidableEq P] [DecidableEq R] {k : ℕ} {Y : Fin k → Type*}
    [∀ i, MeasurableSpace (Y i)] (owner : R → P)
    (calM : (Fin k → Finset R) → Measure (∀ i : Fin k, Y i)) (ε δ : ℝ) : Prop :=
  ∀ (p : P) ⦃D D' : Fin k → Finset R⦄,
    SingleRecordTuple owner D → SingleRecordTuple owner D' →
    PersonCrossSiloAdjAt owner p D D' → ∀ S : Set (∀ i : Fin k, Y i), MeasurableSet S →
      (calM D).real S ≤ Real.exp ε * (calM D').real S + δ

/-- Equivalence of the Pufferfish specialization (Remark 1, Section 3.2) with
$(\varepsilon, \delta)$-XSP-DP. -/
theorem isPufferfishCrossSiloDP_iff_isXSPDP [DecidableEq P] [DecidableEq R] {k : ℕ}
    {Y : Fin k → Type*} [∀ i, MeasurableSpace (Y i)] {owner : R → P}
    {calM : (Fin k → Finset R) → Measure (∀ i : Fin k, Y i)} {ε δ : ℝ} :
    IsPufferfishCrossSiloDP owner calM ε δ ↔ IsXSPDP owner calM ε δ := by
  rw [isXSPDP_iff]
  exact ⟨fun h _ _ hD hD' ⟨p, hp⟩ S hS ↦ h p hD hD' hp S hS,
   fun h p _ _ hD hD' hp S hS ↦ h hD hD' ⟨p, hp⟩ S hS⟩

/-- **Assumption 2 (`\label{asm:independence}` — Independent non-interactive mechanisms)**:
Given per-silo mechanisms $M_i : \mathrm{Finset}\,R \to \mathrm{Measure}\,(Y_i)$ operating only on
$D_i$, the joint mechanism is the product measure
$\mathcal{M}(\mathbf{D}) = \bigotimes_{i=1}^k M_i(D_i)$. -/
noncomputable def jointProductMechanism {k : ℕ} {Y : Fin k → Type*}
    [∀ i, MeasurableSpace (Y i)] (M : ∀ i : Fin k, Finset R → Measure (Y i))
    (D : Fin k → Finset R) : Measure (∀ i : Fin k, Y i) :=
  Measure.pi fun i ↦ M i (D i)

lemma jointProductMechanism_def {k : ℕ} {Y : Fin k → Type*} [∀ i, MeasurableSpace (Y i)]
    (M : ∀ i : Fin k, Finset R → Measure (Y i)) (D : Fin k → Finset R) :
    jointProductMechanism M D = Measure.pi fun i ↦ M i (D i) := by rfl

@[simp, grind =]
lemma jointProductMechanism_apply {k : ℕ} {Y : Fin k → Type*} [∀ i, MeasurableSpace (Y i)]
    (M : ∀ i : Fin k, Finset R → Measure (Y i)) (D : Fin k → Finset R) :
    jointProductMechanism M D = Measure.pi fun i ↦ M i (D i) := by rfl

instance instIsProbabilityMeasureJointProductMechanism {k : ℕ} {Y : Fin k → Type*}
    [∀ i, MeasurableSpace (Y i)] (M : ∀ i : Fin k, Finset R → Measure (Y i))
    (D : Fin k → Finset R) [∀ i, IsProbabilityMeasure (M i (D i))] :
    IsProbabilityMeasure (jointProductMechanism M D) := by
  rw [jointProductMechanism_def]
  infer_instance

end AdjacencyAndXSPDP

/-! ### Section 3.3 and Appendix E: Williams--Beer PID, Synergy Gap, and Order Parameter -/

section SynergyAndOrderParameter

variable {Ω α β₁ β₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β₁] [MeasurableSpace β₂]

/-- **Minimum mutual information (MMI) redundancy** (`\label{app:pid}`, line 1453):
$\mathrm{Red}(Z; \{Y_1\}, \{Y_2\}) = \min\bigl(I(Z; Y_1), I(Z; Y_2)\bigr)$ (in nats). -/
noncomputable def pidRedundancy (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) : ℝ :=
  min (mutualInfoRV Z Y₁ P).toReal (mutualInfoRV Z Y₂ P).toReal

lemma pidRedundancy_def (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) :
    pidRedundancy Z Y₁ Y₂ P =
      min (mutualInfoRV Z Y₁ P).toReal (mutualInfoRV Z Y₂ P).toReal := by rfl

theorem pidRedundancy_nonneg (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) :
    0 ≤ pidRedundancy Z Y₁ Y₂ P := by
  rw [pidRedundancy_def]
  exact le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **Unique information from source 1** (`\label{app:pid}`, line 1442):
$\mathrm{UI}(Z; \{Y_1\}\setminus\{Y_2\}) = I(Z; Y_1) - \mathrm{Red}(Z; \{Y_1\}, \{Y_2\})$. -/
noncomputable def pidUniqueLeft (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) : ℝ :=
  (mutualInfoRV Z Y₁ P).toReal - pidRedundancy Z Y₁ Y₂ P

lemma pidUniqueLeft_def (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) :
    pidUniqueLeft Z Y₁ Y₂ P = (mutualInfoRV Z Y₁ P).toReal - pidRedundancy Z Y₁ Y₂ P := by rfl

theorem pidUniqueLeft_nonneg (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) :
    0 ≤ pidUniqueLeft Z Y₁ Y₂ P := by
  rw [pidUniqueLeft_def, pidRedundancy_def]
  exact sub_nonneg.mpr (min_le_left _ _)

/-- **Unique information from source 2** (`\label{app:pid}`, line 1443):
$\mathrm{UI}(Z; \{Y_2\}\setminus\{Y_1\}) = I(Z; Y_2) - \mathrm{Red}(Z; \{Y_1\}, \{Y_2\})$. -/
noncomputable def pidUniqueRight (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) : ℝ :=
  (mutualInfoRV Z Y₂ P).toReal - pidRedundancy Z Y₁ Y₂ P

lemma pidUniqueRight_def (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) :
    pidUniqueRight Z Y₁ Y₂ P = (mutualInfoRV Z Y₂ P).toReal - pidRedundancy Z Y₁ Y₂ P := by rfl

theorem pidUniqueRight_nonneg (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) :
    0 ≤ pidUniqueRight Z Y₁ Y₂ P := by
  rw [pidUniqueRight_def, pidRedundancy_def]
  exact sub_nonneg.mpr (min_le_right _ _)

/-- **Synergistic information** (`\label{app:pid}`, line 1444 and Section 5 Remark, line 533):
$\mathrm{Syn}(Z; \{Y_1, Y_2\}) = I(Z; Y_1, Y_2) - I(Z; Y_1) - I(Z; Y_2) +
\mathrm{Red}(Z; \{Y_1\}, \{Y_2\})$. -/
noncomputable def pidSynergy (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) : ℝ :=
  (mutualInfoRV Z (fun ω ↦ (Y₁ ω, Y₂ ω)) P).toReal -
    (mutualInfoRV Z Y₁ P).toReal - (mutualInfoRV Z Y₂ P).toReal + pidRedundancy Z Y₁ Y₂ P

lemma pidSynergy_def (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) :
    pidSynergy Z Y₁ Y₂ P =
      (mutualInfoRV Z (fun ω ↦ (Y₁ ω, Y₂ ω)) P).toReal -
        (mutualInfoRV Z Y₁ P).toReal - (mutualInfoRV Z Y₂ P).toReal +
        pidRedundancy Z Y₁ Y₂ P := by rfl

/-- **Williams--Beer 2-source PID decomposition identity** (`\label{app:pid}`, lines 1440--1444):
$I(Z; Y_1, Y_2) = \mathrm{Red} + \mathrm{UI}_1 + \mathrm{UI}_2 + \mathrm{Syn}$. -/
theorem pid_williams_beer_two (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) :
    (mutualInfoRV Z (fun ω ↦ (Y₁ ω, Y₂ ω)) P).toReal =
      pidRedundancy Z Y₁ Y₂ P + pidUniqueLeft Z Y₁ Y₂ P +
        pidUniqueRight Z Y₁ Y₂ P + pidSynergy Z Y₁ Y₂ P := by
  simp only [pidUniqueLeft_def, pidUniqueRight_def, pidSynergy_def]
  ring

/-- **Definition 3 (`\label{def:synergy}` — Two-source synergy gap)**:
$\Delta_{\mathrm{syn}} = \mathrm{Syn}(Z; \{Y_1, Y_2\}) - \mathrm{Red}(Z; \{Y_1\}, \{Y_2\})$. -/
noncomputable def synergyGapTwo (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) : ℝ :=
  pidSynergy Z Y₁ Y₂ P - pidRedundancy Z Y₁ Y₂ P

lemma synergyGapTwo_def (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) :
    synergyGapTwo Z Y₁ Y₂ P = pidSynergy Z Y₁ Y₂ P - pidRedundancy Z Y₁ Y₂ P := by rfl

/-- In the 2-source Williams--Beer PID, the synergy gap $\Delta_{\mathrm{syn}} = \mathrm{Syn} -
\mathrm{Red}$ equals the interaction information
$I(Z; Y_1, Y_2) - I(Z; Y_1) - I(Z; Y_2)$ (`\label{prop:synergy}`, line 499). -/
theorem synergyGapTwo_eq_mutualInfo_sub (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂)
    (P : Measure Ω) :
    synergyGapTwo Z Y₁ Y₂ P =
      (mutualInfoRV Z (fun ω ↦ (Y₁ ω, Y₂ ω)) P).toReal -
        (mutualInfoRV Z Y₁ P).toReal - (mutualInfoRV Z Y₂ P).toReal := by
  simp only [synergyGapTwo_def, pidSynergy_def]
  ring

/-- **Section 5 Remark (lines 531--536) and Appendix E Remark (lines 1464--1468)**:
When $I(Z; Y_1) = 0$ and $I(Z; Y_2) = 0$, the redundancy vanishes ($\mathrm{Red} = 0$) and the
entire joint mutual information comes from pure synergy:
$\mathrm{Syn} = \Delta_{\mathrm{syn}} = I(Z; Y_1, Y_2)$. -/
theorem pidSynergy_eq_mutualInfo_of_zero {Z : Ω → α} {Y₁ : Ω → β₁} {Y₂ : Ω → β₂} {P : Measure Ω}
    (h1 : (mutualInfoRV Z Y₁ P).toReal = 0) (h2 : (mutualInfoRV Z Y₂ P).toReal = 0) :
    pidRedundancy Z Y₁ Y₂ P = 0 ∧
      pidSynergy Z Y₁ Y₂ P = (mutualInfoRV Z (fun ω ↦ (Y₁ ω, Y₂ ω)) P).toReal ∧
      synergyGapTwo Z Y₁ Y₂ P = (mutualInfoRV Z (fun ω ↦ (Y₁ ω, Y₂ ω)) P).toReal := by
  have hred : pidRedundancy Z Y₁ Y₂ P = 0 := by
    simp [pidRedundancy_def, h1, h2]
  refine ⟨hred, ?_, ?_⟩
  · simp [pidSynergy_def, h1, h2, hred]
  · simp [synergyGapTwo_eq_mutualInfo_sub, h1, h2]

/-- Multi-silo synergy gap $\Delta_{\mathrm{syn}} = I(Z; Y_1, \ldots, Y_k) - \sum_{i=1}^k I(Z; Y_i)$
for $k$ silo observations. -/
noncomputable def synergyGap {k : ℕ} {β : Fin k → Type*} [∀ i, MeasurableSpace (β i)]
    (Z : Ω → α) (Y : ∀ i : Fin k, Ω → β i) (P : Measure Ω) : ℝ :=
  (mutualInfoRV Z (fun ω i ↦ Y i ω) P).toReal - ∑ i : Fin k, (mutualInfoRV Z (Y i) P).toReal

lemma synergyGap_def {k : ℕ} {β : Fin k → Type*} [∀ i, MeasurableSpace (β i)]
    (Z : Ω → α) (Y : ∀ i : Fin k, Ω → β i) (P : Measure Ω) :
    synergyGap Z Y P =
      (mutualInfoRV Z (fun ω i ↦ Y i ω) P).toReal -
        ∑ i : Fin k, (mutualInfoRV Z (Y i) P).toReal := by rfl

/-- **Definition 4 (`\label{def:order-param}` — Leakage order parameter)**:
The leakage order parameter at $k$ silos is
$\Phi_k = \frac{I(Z; Y_1, \ldots, Y_k)}{H(Z)}$. -/
noncomputable def leakageOrderParam [Fintype α] {k : ℕ} {β : Fin k → Type*}
    [∀ i, MeasurableSpace (β i)] (Z : Ω → α) (Y : ∀ i : Fin k, Ω → β i) (P : Measure Ω) : ℝ :=
  (mutualInfoRV Z (fun ω i ↦ Y i ω) P).toReal / shannonEntropyRVReal Z P

lemma leakageOrderParam_def [Fintype α] {k : ℕ} {β : Fin k → Type*}
    [∀ i, MeasurableSpace (β i)] (Z : Ω → α) (Y : ∀ i : Fin k, Ω → β i) (P : Measure Ω) :
    leakageOrderParam Z Y P =
      (mutualInfoRV Z (fun ω i ↦ Y i ω) P).toReal / shannonEntropyRVReal Z P := by rfl

/-- The leakage order parameter $\Phi_k$ is nonnegative (`\label{def:order-param}`, line 400). -/
theorem leakageOrderParam_nonneg [Fintype α] {k : ℕ} {β : Fin k → Type*}
    [∀ i, MeasurableSpace (β i)] {Z : Ω → α} (Y : ∀ i : Fin k, Ω → β i)
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) :
    0 ≤ leakageOrderParam Z Y P := by
  have _ : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  rw [leakageOrderParam_def, shannonEntropyRVReal_def]
  exact div_nonneg ENNReal.toReal_nonneg (shannonEntropyReal_nonneg (P.map Z))

/-- The leakage order parameter $\Phi_k$ is at most $1$ (`\label{def:order-param}`, line 400). -/
theorem leakageOrderParam_le_one [Fintype α] [MeasurableSingletonClass α] {k : ℕ}
    {β : Fin k → Type*} [∀ i, Finite (β i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSingletonClass (β i)] {Z : Ω → α} {Y : ∀ i : Fin k, Ω → β i}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    (hY : ∀ i, AEMeasurable (Y i) P) :
    leakageOrderParam Z Y P ≤ 1 := by
  let _ : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  have _ : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  have hH_nonneg : 0 ≤ shannonEntropyRVReal Z P := by
    rw [shannonEntropyRVReal_def]
    exact shannonEntropyReal_nonneg (P.map Z)
  rw [leakageOrderParam_def]
  by_cases hH : shannonEntropyRVReal Z P ≤ 0
  · have hH0 : shannonEntropyRVReal Z P = 0 := le_antisymm hH hH_nonneg
    rw [hH0, div_zero]
    exact zero_le_one
  · push Not at hH
    rw [div_le_one hH,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ (AEMeasurable.of_eval hY)]
    linarith [condEntropyRVReal_nonneg Z (fun ω i ↦ Y i ω) P]

end SynergyAndOrderParameter

/-! ### Sections 3.4 and 7.2: Conditional Independence, Uniform Prior, and Non-Coordination -/

section AssumptionsAndNonCoordination

variable {Ω α : Type*}

/-- Conditional independence of $U$ and $V$ given $Z$ under probability measure $P$, expressed via
the conditional product factorization
$P(U = u, V = v, Z = z) P(Z = z) = P(U = u, Z = z) P(V = v, Z = z)$
characterizing vanishing conditional mutual information $I(U; V \mid Z) = 0$ in
`InformationTheory.condMutualInfoRVReal_eq_zero_iff`. -/
def CondIndepPairGiven [MeasurableSpace Ω] {X Y : Type*} (U : Ω → X) (V : Ω → Y) (Z : Ω → α)
    (P : Measure Ω) : Prop :=
  ∀ (x : X) (y : Y) (z : α),
    P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ Z ⁻¹' {z})) * P.real (Z ⁻¹' {z}) =
      P.real (U ⁻¹' {x} ∩ Z ⁻¹' {z}) * P.real (V ⁻¹' {y} ∩ Z ⁻¹' {z})

lemma condIndepPairGiven_def [MeasurableSpace Ω] {X Y : Type*} (U : Ω → X) (V : Ω → Y)
    (Z : Ω → α) (P : Measure Ω) :
    CondIndepPairGiven U V Z P =
      (∀ (x : X) (y : Y) (z : α),
        P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ Z ⁻¹' {z})) * P.real (Z ⁻¹' {z}) =
          P.real (U ⁻¹' {x} ∩ Z ⁻¹' {z}) * P.real (V ⁻¹' {y} ∩ Z ⁻¹' {z})) := by rfl

@[simp, grind =]
lemma condIndepPairGiven_iff_condMutualInfoRVReal_eq_zero [MeasurableSpace Ω]
    [MeasurableSpace α] {X Y : Type*} [Fintype X] [Fintype Y]
    [Fintype α] [MeasurableSingletonClass α] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {Z : Ω → α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hZ : AEMeasurable Z P) :
    CondIndepPairGiven U V Z P ↔ condMutualInfoRVReal U V Z P = 0 := by
  rw [condIndepPairGiven_def, condMutualInfoRVReal_eq_zero_iff hU hV hZ]

/-- Prefix tuple $Y_{1:i-1} = (Y_0, \ldots, Y_{i-1})$ of the first $i$ silo observations. -/
def siloPrefix {k : ℕ} {β : Fin k → Type*} (Y : ∀ j : Fin k, Ω → β j) (i : Fin k) (ω : Ω)
    (j : Fin i.val) : β ⟨j.val, j.isLt.trans i.isLt⟩ :=
  Y ⟨j.val, j.isLt.trans i.isLt⟩ ω

lemma siloPrefix_def {k : ℕ} {β : Fin k → Type*} (Y : ∀ j : Fin k, Ω → β j) (i : Fin k) :
    siloPrefix Y i = fun ω (j : Fin i.val) ↦ Y ⟨j.val, j.isLt.trans i.isLt⟩ ω := by rfl

/-- **Assumption 3 (`\label{asm:cond-indep}` — Conditional independence given $Z$)**:
Given the sensitive attribute $Z$, each silo output $Y_i$ is conditionally independent of the
preceding silo outputs $Y_{1:i-1}$ given $Z$. -/
def CondIndepPrefixGiven [MeasurableSpace Ω] {k : ℕ} {β : Fin k → Type*} (Z : Ω → α)
    (Y : ∀ i : Fin k, Ω → β i) (P : Measure Ω) : Prop :=
  ∀ i : Fin k, CondIndepPairGiven (Y i) (siloPrefix Y i) Z P

lemma condIndepPrefixGiven_def [MeasurableSpace Ω] {k : ℕ} {β : Fin k → Type*} (Z : Ω → α)
    (Y : ∀ i : Fin k, Ω → β i) (P : Measure Ω) :
    CondIndepPrefixGiven Z Y P = ∀ i : Fin k, CondIndepPairGiven (Y i) (siloPrefix Y i) Z P := by
  rfl

@[simp, grind =]
lemma condIndepPrefixGiven_iff [MeasurableSpace Ω] {k : ℕ} {β : Fin k → Type*} {Z : Ω → α}
    {Y : ∀ i : Fin k, Ω → β i} {P : Measure Ω} :
    CondIndepPrefixGiven Z Y P ↔ ∀ i : Fin k, CondIndepPairGiven (Y i) (siloPrefix Y i) Z P := by
  rfl

/-- **Assumption 4 (`\label{asm:uniform}` — Uniform prior)**:
The target person's sensitive attribute $Z : \Omega \to \alpha$ is drawn uniformly over $\alpha$,
so $P(Z = z) = 1 / |\alpha|$ for every $z \in \alpha$. -/
def IsUniformPrior [MeasurableSpace Ω] [Fintype α] (Z : Ω → α) (P : Measure Ω) : Prop :=
  ∀ z : α, P.real (Z ⁻¹' {z}) = 1 / (Fintype.card α : ℝ)

lemma isUniformPrior_def [MeasurableSpace Ω] [Fintype α] (Z : Ω → α) (P : Measure Ω) :
    IsUniformPrior Z P = ∀ z : α, P.real (Z ⁻¹' {z}) = 1 / (Fintype.card α : ℝ) := by rfl

@[simp, grind =]
lemma isUniformPrior_iff [MeasurableSpace Ω] [Fintype α] {Z : Ω → α} {P : Measure Ω} :
    IsUniformPrior Z P ↔ ∀ z : α, P.real (Z ⁻¹' {z}) = 1 / (Fintype.card α : ℝ) := by rfl

/-- Under `IsUniformPrior Z P` on a nonempty finite alphabet $\alpha$, the Shannon entropy of $Z$
in nats equals $\ln |\alpha|$. -/
theorem shannonEntropyRVReal_of_isUniformPrior [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype α] [Nonempty α] [MeasurableSingletonClass α] {Z : Ω → α} {P : Measure Ω}
    (hZ : AEMeasurable Z P) (hUnif : IsUniformPrior Z P) :
    shannonEntropyRVReal Z P = Real.log (Fintype.card α : ℝ) := by
  rw [isUniformPrior_iff] at hUnif
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
  have hsing : ∀ z : α, (P.map Z).real {z} = (Fintype.card α : ℝ)⁻¹ := fun z ↦ by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton z),
      ← Measure.real, hUnif z, one_div]
  have hterm : ∀ z : α,
      Real.negMulLog ((P.map Z).real {z}) =
        (Fintype.card α : ℝ)⁻¹ * Real.log (Fintype.card α : ℝ) := fun z ↦ by
    rw [hsing z, Real.negMulLog, Real.log_inv, neg_mul, mul_neg, neg_neg]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcard_pos.ne', one_mul]

/-- **Definition 5 (`\label{def:non-coordinated}` — Non-coordinated mechanisms)**:
A collection of $k$ mechanisms executed on fixed local datasets $D_1, \ldots, D_k$ is
non-coordinated when each silo $i$ computes its response $Y_i = f_i(D_i(Z), R_i)$ locally from
its own dataset $D_i$ (NC1 & NC3) using independent local randomness $R_i \sim \nu_i$ across silos
(NC2), on the joint probability space $\alpha \times \prod_i \Xi_i$ with law
$\mu_Z \otimes \bigotimes_i \nu_i$. -/
structure NonCoordinatedMechanisms (k : ℕ) (α : Type*) (Ξ : Fin k → Type*) (β : Fin k → Type*)
    [MeasurableSpace α] [∀ i, MeasurableSpace (Ξ i)] [∀ i, MeasurableSpace (β i)] where
  /-- Prior distribution of the target identity / sensitive attribute $Z \in \alpha$. -/
  priorMeasure : Measure α
  /-- Per-silo local random-seed distributions $\nu_i$ (NC2: independent across silos). -/
  seedMeasure : ∀ i : Fin k, Measure (Ξ i)
  /-- Per-silo local release function $f_i(z, r_i)$ depending only on silo $i$'s local view of $z$
  and silo $i$'s local random seed $r_i$ (NC1 & NC3). -/
  localRelease : ∀ i : Fin k, α → Ξ i → β i

/-- Joint probability measure $\mu_Z \otimes \bigotimes_{i=1}^k \nu_i$ on
$\alpha \times \prod_i \Xi_i$ induced by a non-coordinated mechanism collection. -/
noncomputable def NonCoordinatedMechanisms.jointMeasure [MeasurableSpace α] {k : ℕ}
    {Ξ : Fin k → Type*} {β : Fin k → Type*} [∀ i, MeasurableSpace (Ξ i)]
    [∀ i, MeasurableSpace (β i)] (nc : NonCoordinatedMechanisms k α Ξ β) :
    Measure (α × (∀ i : Fin k, Ξ i)) :=
  nc.priorMeasure.prod (Measure.pi nc.seedMeasure)

/-- Target variable $Z(\omega) = \omega.1$ on the non-coordinated probability space. -/
def NonCoordinatedMechanisms.targetRV [MeasurableSpace α] {k : ℕ} {Ξ : Fin k → Type*}
    {β : Fin k → Type*} [∀ i, MeasurableSpace (Ξ i)] [∀ i, MeasurableSpace (β i)]
    (_nc : NonCoordinatedMechanisms k α Ξ β) (ω : α × (∀ i : Fin k, Ξ i)) : α :=
  ω.1

/-- Silo $i$'s output random variable $Y_i(\omega) = f_i(\omega.1, \omega.2(i))$ on the
non-coordinated probability space. -/
def NonCoordinatedMechanisms.outputRV [MeasurableSpace α] {k : ℕ} {Ξ : Fin k → Type*}
    {β : Fin k → Type*} [∀ i, MeasurableSpace (Ξ i)] [∀ i, MeasurableSpace (β i)]
    (nc : NonCoordinatedMechanisms k α Ξ β) (i : Fin k) (ω : α × (∀ i : Fin k, Ξ i)) : β i :=
  nc.localRelease i ω.1 (ω.2 i)

end AssumptionsAndNonCoordination

/-! ### Section 6 and Appendix F: Binary Randomized-Response Channel Parameters and Thresholds -/

section RandomizedResponseParameters

/-- Flip probability $q(\varepsilon) = \frac{1}{1 + e^\varepsilon}$ of the binary
randomized-response mechanism $\mathrm{RR}_\varepsilon$ (`\label{prop:synergy}`, line 492;
`\label{lem:cmin-i1}`, line 575). -/
noncomputable def rrFlipProb (ε : ℝ) : ℝ :=
  1 / (1 + Real.exp ε)

lemma rrFlipProb_def (ε : ℝ) : rrFlipProb ε = 1 / (1 + Real.exp ε) := by rfl

/-- Keep (non-flip) probability $p(\varepsilon) = 1 - q(\varepsilon) =
\frac{e^\varepsilon}{1 + e^\varepsilon}$ of $\mathrm{RR}_\varepsilon$. -/
noncomputable def rrKeepProb (ε : ℝ) : ℝ :=
  1 - rrFlipProb ε

lemma rrKeepProb_def (ε : ℝ) : rrKeepProb ε = 1 - rrFlipProb ε := by rfl

@[simp]
lemma rrFlipProb_zero : rrFlipProb 0 = 1 / 2 := by
  rw [rrFlipProb_def, Real.exp_zero]
  norm_num

@[simp]
lemma rrKeepProb_zero : rrKeepProb 0 = 1 / 2 := by
  rw [rrKeepProb_def, rrFlipProb_zero]
  norm_num

theorem rrFlipProb_pos (ε : ℝ) : 0 < rrFlipProb ε := by
  rw [rrFlipProb_def]
  positivity

theorem rrFlipProb_lt_one (ε : ℝ) : rrFlipProb ε < 1 := by
  rw [rrFlipProb_def, div_lt_one (by positivity)]
  linarith [Real.exp_pos ε]

theorem rrFlipProb_nonneg (ε : ℝ) : 0 ≤ rrFlipProb ε :=
  (rrFlipProb_pos ε).le

theorem rrFlipProb_le_one (ε : ℝ) : rrFlipProb ε ≤ 1 :=
  (rrFlipProb_lt_one ε).le

theorem rrFlipProb_lt_half {ε : ℝ} (hε : 0 < ε) : rrFlipProb ε < 1 / 2 := by
  rw [rrFlipProb_def, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [Real.one_lt_exp_iff.mpr hε]

theorem rrKeepProb_eq_exp_div (ε : ℝ) :
    rrKeepProb ε = Real.exp ε / (1 + Real.exp ε) := by
  rw [rrKeepProb_def, rrFlipProb_def]
  have hpos : 0 < 1 + Real.exp ε := by positivity
  field_simp [hpos.ne']
  ring

theorem rrKeepProb_pos (ε : ℝ) : 0 < rrKeepProb ε := by
  rw [rrKeepProb_eq_exp_div]
  positivity

/-- Binary randomized-response discrete channel $\mathrm{RR}_\varepsilon : \mathrm{Bool} \to
\mathrm{PMF}\,\mathrm{Bool}$ with flip probability $q(\varepsilon) = 1 / (1 + e^\varepsilon)$. -/
noncomputable def rrChannel (ε : ℝ) : DiscreteChannel Bool Bool :=
  symChannel Bool (by decide) (rrFlipProb ε) (rrFlipProb_nonneg ε) (rrFlipProb_le_one ε)

lemma rrChannel_def (ε : ℝ) :
    rrChannel ε =
      symChannel Bool (by decide) (rrFlipProb ε) (rrFlipProb_nonneg ε) (rrFlipProb_le_one ε) := by
  rfl

/-- Single-silo mutual information $I_1(\varepsilon) = \ln 2 - H_{\mathrm{b,nats}}(q(\varepsilon))$
(in nats) of the binary randomized-response channel $\mathrm{RR}_\varepsilon$ under a uniform
$\mathrm{Bern}(1/2)$ input (`\label{lem:cmin-i1}`, line 594; `\label{app:calculations}`,
line 1483). -/
noncomputable def rrSingleSiloMI (ε : ℝ) : ℝ :=
  Real.log 2 - Real.binEntropy (rrFlipProb ε)

lemma rrSingleSiloMI_def (ε : ℝ) :
    rrSingleSiloMI ε = Real.log 2 - Real.binEntropy (rrFlipProb ε) := by rfl

@[simp]
lemma rrSingleSiloMI_zero : rrSingleSiloMI 0 = 0 := by
  rw [rrSingleSiloMI_def, rrFlipProb_zero, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
    Real.binEntropy_two_inv, sub_self]

/-- Channel KL divergence capacity $C_{\min}(\varepsilon) = (1 - 2 q(\varepsilon)) \varepsilon$
(in nats) between $\mathrm{RR}_\varepsilon(0)$ and $\mathrm{RR}_\varepsilon(1)$
(`\label{lem:cmin-i1}`, line 576; `\label{app:calculations}`, line 1498). -/
noncomputable def rrCmin (ε : ℝ) : ℝ :=
  (1 - 2 * rrFlipProb ε) * ε

lemma rrCmin_def (ε : ℝ) : rrCmin ε = (1 - 2 * rrFlipProb ε) * ε := by rfl

@[simp]
lemma rrCmin_zero : rrCmin 0 = 0 := by
  simp [rrCmin_def]

/-- Bhattacharyya distance $B(\varepsilon) = \ln \cosh(\varepsilon / 2)$ of the binary
randomized-response channel $\mathrm{RR}_\varepsilon$ (`\label{thm:ml}`, line 683;
`\label{app:ml}`, line 1370). -/
noncomputable def rrBhattacharyyaDist (ε : ℝ) : ℝ :=
  Real.log (Real.cosh (ε / 2))

lemma rrBhattacharyyaDist_def (ε : ℝ) :
    rrBhattacharyyaDist ε = Real.log (Real.cosh (ε / 2)) := by rfl

@[simp]
lemma rrBhattacharyyaDist_zero : rrBhattacharyyaDist 0 = 0 := by
  simp [rrBhattacharyyaDist_def]

/-- Bhattacharyya coefficient $\beta(\varepsilon) = 2 \sqrt{q(\varepsilon)(1 - q(\varepsilon))}$
between $\mathrm{Bern}(q(\varepsilon))$ and $\mathrm{Bern}(1 - q(\varepsilon))$
(`\label{thm:ml}`, line 704; `\label{app:ml}`, line 1368). -/
noncomputable def rrBhattacharyyaCoeff (ε : ℝ) : ℝ :=
  2 * Real.sqrt (rrFlipProb ε * (1 - rrFlipProb ε))

lemma rrBhattacharyyaCoeff_def (ε : ℝ) :
    rrBhattacharyyaCoeff ε = 2 * Real.sqrt (rrFlipProb ε * (1 - rrFlipProb ε)) := by rfl

/-- Maximum-likelihood exponential decay rate
$C_{\mathrm{ML}}(\varepsilon) = -\ln \frac{1 + e^{-B(\varepsilon)}}{2}$ (in nats)
(`\label{lem:cml-i1}`, line 1527). -/
noncomputable def rrCml (ε : ℝ) : ℝ :=
  -Real.log ((1 + Real.exp (-rrBhattacharyyaDist ε)) / 2)

lemma rrCml_def (ε : ℝ) :
    rrCml ε = -Real.log ((1 + Real.exp (-rrBhattacharyyaDist ε)) / 2) := by rfl

@[simp]
lemma rrCml_zero : rrCml 0 = 0 := by
  simp [rrCml_def]

/-- Critical information-theoretic threshold $k^*(n, I_1) = \frac{\ln n}{I_1}$
(`\label{thm:fano}`, line 649; `\label{cor:kstar}`, line 733). -/
noncomputable def kStar (n : ℕ) (I₁ : ℝ) : ℝ :=
  Real.log (n : ℝ) / I₁

lemma kStar_def (n : ℕ) (I₁ : ℝ) : kStar n I₁ = Real.log (n : ℝ) / I₁ := by rfl

/-- Critical maximum-likelihood threshold
$k_{\mathrm{ML}}^*(n, \varepsilon) = \frac{\ln n}{C_{\mathrm{ML}}(\varepsilon)} =
\frac{\ln n}{-\ln \frac{1 + e^{-B(\varepsilon)}}{2}}$
(`\label{thm:ml}`, line 688; `\label{lem:cml-i1}`, line 1533). -/
noncomputable def kStarML (n : ℕ) (ε : ℝ) : ℝ :=
  Real.log (n : ℝ) / rrCml ε

lemma kStarML_def (n : ℕ) (ε : ℝ) : kStarML n ε = Real.log (n : ℝ) / rrCml ε := by rfl

end RandomizedResponseParameters

end Papers.arxiv_2606_16763
