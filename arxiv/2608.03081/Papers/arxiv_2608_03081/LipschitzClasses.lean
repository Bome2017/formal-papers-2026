module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Keslin,
   "A Proof of the Convergence a Lipschitz Upper Confidence Bound",
   arXiv:2608.03081 (V2.tex), https://arxiv.org/abs/2608.03081.
   Original paper copyright (c) 2026 Gregory Keslin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import PaperLib.Analysis.Holder.LipschitzEnvelope.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Acceptable Solution Sets, Lipschitz Function Classes, and Replication Schedules

Formalizes the deterministic function-space and covariate-schedule foundations from Gregory Keslin,
*A Proof of the Convergence a Lipschitz Upper Confidence Bound* (`arXiv:2608.03081`, `V2.tex`):

1. **Acceptable solution sets** (`V2.tex` lines 85–88): global maximizer sets for screening
   (`Papers.arxiv_2608_03081.screeningAcceptableSet`) and threshold sets for feasibility
   (`Papers.arxiv_2608_03081.feasibilityAcceptableSet`).
2. **Lipschitz function classes** (`V2.tex` lines 90, 114, 145, 162, 275): the class of functions
   with Lipschitz constant at most $L$ (`Papers.arxiv_2608_03081.lipschitzClass`), exact Lipschitz
   constant classes (`Papers.arxiv_2608_03081.exactLipschitzClass`), union characterizations,
   feasible Lipschitz classes (`Papers.arxiv_2608_03081.feasibleLipschitzClass`), uniformly
   bounded Lipschitz classes (`Papers.arxiv_2608_03081.boundedLipschitzClass`), Arzelà–Ascoli
   compactness in `X →ᵇ ℝ` (`Papers.arxiv_2608_03081.boundedLipschitzBCF`,
   `Papers.arxiv_2608_03081.isCompact_boundedLipschitzBCF`), finite $\delta$-nets, countable dense
   subsets, the unbounded complement class
   (`Papers.arxiv_2608_03081.unboundedLipschitzComplement`) with compact-diameter coercivity,
   and strict $L^1(\pi)$-separation for non-members under full-support measures
   (`Papers.arxiv_2608_03081.exists_pos_inf_integral_abs_sub_of_notMem_lipschitzClass`).
3. **Uniform Lipschitz integer replication schedules** (`V2.tex` Assumption 3 & Lemma 4,
   line 316): continuity, Borel measurability, pointwise-in-$k$ uniform upper bounds, and divergence
   of the spatial infimum when a single covariate diverges.

## Main declarations

* `Papers.arxiv_2608_03081.screeningAcceptableSet`,
  `Papers.arxiv_2608_03081.mem_screeningAcceptableSet_iff_eq_sSup`,
  `Papers.arxiv_2608_03081.screeningAcceptableSet_nonempty`,
  `Papers.arxiv_2608_03081.feasibilityAcceptableSet`.
* `Papers.arxiv_2608_03081.lipschitzClass`, `Papers.arxiv_2608_03081.exactLipschitzClass`,
  `Papers.arxiv_2608_03081.iUnion_lipschitzClass_Icc`,
  `Papers.arxiv_2608_03081.iUnion_exactLipschitzClass_Icc`,
  `Papers.arxiv_2608_03081.mem_lipschitzClass_lipSeminorm`,
  `Papers.arxiv_2608_03081.lipSeminorm_le_of_mem_lipschitzClass`.
* `Papers.arxiv_2608_03081.feasibleLipschitzClass`,
  `Papers.arxiv_2608_03081.mem_feasibleLipschitzClass_of_mem_feasibilityAcceptableSet`.
* `Papers.arxiv_2608_03081.boundedLipschitzClass`,
  `Papers.arxiv_2608_03081.mem_boundedLipschitzClass_iff_uniformNorm_le`,
  `Papers.arxiv_2608_03081.boundedLipschitzBCF`,
  `Papers.arxiv_2608_03081.isCompact_boundedLipschitzBCF`,
  `Papers.arxiv_2608_03081.exists_finset_net_boundedLipschitzClass`,
  `Papers.arxiv_2608_03081.exists_countable_dense_boundedLipschitzClass`,
  `Papers.arxiv_2608_03081.exists_countable_dense_lipschitzClass`.
* `Papers.arxiv_2608_03081.unboundedLipschitzComplement`,
  `Papers.arxiv_2608_03081.boundedLipschitzClass_union_unboundedLipschitzComplement`,
  `Papers.arxiv_2608_03081.exists_dist_lt_of_compactSpace`,
  `Papers.arxiv_2608_03081.le_abs_sub_of_mem_unboundedLipschitzComplement`,
  `Papers.arxiv_2608_03081.mul_le_abs_sub_of_mem_unboundedLipschitzComplement`,
  `Papers.arxiv_2608_03081.exists_pos_inf_integral_abs_sub_of_notMem_lipschitzClass`.
* `Papers.arxiv_2608_03081.continuous_replicationSchedule`,
  `Papers.arxiv_2608_03081.measurable_replicationSchedule`,
  `Papers.arxiv_2608_03081.exists_bound_replicationSchedule_at`,
  `Papers.arxiv_2608_03081.eventually_le_replicationSchedule`,
  `Papers.arxiv_2608_03081.tendsto_sInf_replicationSchedule_atTop`.

## Source correspondence

Read against `V2.tex`:
* Section 1, lines 85–90: `screeningAcceptableSet`, `feasibilityAcceptableSet`,
  `lipschitzClass`, `exactLipschitzClass`, `feasibleLipschitzClass`.
* Section 2, lines 114, 120: `iUnion_lipschitzClass_Icc`, `iUnion_exactLipschitzClass_Icc`,
  `boundedLipschitzClass`, `exists_pos_inf_integral_abs_sub_of_notMem_lipschitzClass`.
* Section 2, Assumption 3 (line 131): `continuous_replicationSchedule`,
  `measurable_replicationSchedule`, `exists_bound_replicationSchedule_at`.
* Section 2, Lemma `\label{lemma: ulln}` proof (lines 145, 162): `boundedLipschitzBCF`,
  `isCompact_boundedLipschitzBCF`, `exists_finset_net_boundedLipschitzClass`,
  `exists_countable_dense_boundedLipschitzClass`, `exists_countable_dense_lipschitzClass`.
* Section 2, Lemma `\label{lemma: unboundedFiniteN}` proof (lines 275–282, 306):
  `unboundedLipschitzComplement`, `boundedLipschitzClass_union_unboundedLipschitzComplement`,
  `exists_dist_lt_of_compactSpace`, `le_abs_sub_of_mem_unboundedLipschitzComplement`,
  `mul_le_abs_sub_of_mem_unboundedLipschitzComplement`.
* Section 2, Lemma `\label{lemma:infNProb}` proof (line 316):
  `eventually_le_replicationSchedule`, `tendsto_sInf_replicationSchedule_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2608_03081

/-! ### Acceptable Solution Sets -/

section AcceptableSets

/-- The set of acceptable solutions in the screening problem: covariates `x : X` maximizing `μ`. -/
def screeningAcceptableSet {X : Type*} (μ : X → ℝ) : Set X :=
  {x : X | ∀ x' : X, μ x' ≤ μ x}

lemma screeningAcceptableSet_def {X : Type*} (μ : X → ℝ) :
    screeningAcceptableSet μ = {x : X | ∀ x' : X, μ x' ≤ μ x} := rfl

@[simp, grind =]
theorem mem_screeningAcceptableSet_iff {X : Type*} {μ : X → ℝ} {x : X} :
    x ∈ screeningAcceptableSet μ ↔ ∀ x' : X, μ x' ≤ μ x := Iff.rfl

/-- On a nonempty compact space, a continuous mean function `μ` is maximized at `x` if and only
if `μ x = sSup (Set.range μ)`. -/
theorem mem_screeningAcceptableSet_iff_eq_sSup {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {μ : X → ℝ} (hμ : Continuous μ) {x : X} :
    x ∈ screeningAcceptableSet μ ↔ μ x = sSup (Set.range μ) := by
  have hbdd : BddAbove (Set.range μ) := (isCompact_range hμ).bddAbove
  rw [mem_screeningAcceptableSet_iff]
  constructor
  · intro hmax
    exact le_antisymm (le_csSup hbdd (Set.mem_range_self x))
      (csSup_le (Set.range_nonempty μ) (Set.forall_mem_range.mpr hmax))
  · intro heq x'
    rw [heq]
    exact le_csSup hbdd (Set.mem_range_self x')

/-- Every continuous function on a nonempty compact space has a nonempty screening acceptable
set. -/
theorem screeningAcceptableSet_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {μ : X → ℝ} (hμ : Continuous μ) : (screeningAcceptableSet μ).Nonempty := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hμ.continuousOn
  exact ⟨x, fun x' ↦ hx (Set.mem_univ x')⟩

/-- The set of acceptable solutions in the feasibility problem: covariates `x : X` with
`c ≤ μ x`. -/
def feasibilityAcceptableSet {X : Type*} (μ : X → ℝ) (c : ℝ) : Set X :=
  {x : X | c ≤ μ x}

lemma feasibilityAcceptableSet_def {X : Type*} (μ : X → ℝ) (c : ℝ) :
    feasibilityAcceptableSet μ c = {x : X | c ≤ μ x} := rfl

@[simp, grind =]
theorem mem_feasibilityAcceptableSet_iff {X : Type*} {μ : X → ℝ} {c : ℝ} {x : X} :
    x ∈ feasibilityAcceptableSet μ c ↔ c ≤ μ x := Iff.rfl

end AcceptableSets

/-! ### Lipschitz Function Classes -/

section LipschitzClass
open PaperLib
variable {X : Type*} [PseudoMetricSpace X]

/-- The class of real-valued functions on `X` with Lipschitz constant at most `L` (empty when
`L < 0`). -/
def lipschitzClass (L : ℝ) : Set (X → ℝ) :=
  {φ : X → ℝ | 0 ≤ L ∧ ∀ x x' : X, |φ x - φ x'| ≤ L * dist x x'}

lemma lipschitzClass_def (L : ℝ) :
    lipschitzClass (X := X) L =
      {φ : X → ℝ | 0 ≤ L ∧ ∀ x x' : X, |φ x - φ x'| ≤ L * dist x x'} := rfl

@[simp, grind =]
theorem mem_lipschitzClass_iff {L : ℝ} {φ : X → ℝ} :
    φ ∈ lipschitzClass L ↔ 0 ≤ L ∧ ∀ x x' : X, |φ x - φ x'| ≤ L * dist x x' := Iff.rfl

/-- For negative `L`, `lipschitzClass L` is empty. -/
theorem lipschitzClass_of_neg {L : ℝ} (hL : L < 0) : lipschitzClass (X := X) L = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hL.not_ge h.1

/-- Any constant function belongs to `lipschitzClass L` whenever `0 ≤ L`. -/
theorem const_mem_lipschitzClass {L : ℝ} (hL : 0 ≤ L) (c : ℝ) :
    (fun _ : X ↦ c) ∈ lipschitzClass L :=
  ⟨hL, fun x x' ↦ by simpa only [sub_self, abs_zero] using mul_nonneg hL dist_nonneg⟩

/-- The zero function belongs to `lipschitzClass L` whenever `0 ≤ L`. -/
theorem zero_mem_lipschitzClass {L : ℝ} (hL : 0 ≤ L) : (0 : X → ℝ) ∈ lipschitzClass L :=
  const_mem_lipschitzClass hL 0

/-- `lipschitzClass L` is nonempty if and only if `0 ≤ L`. -/
theorem lipschitzClass_nonempty_iff {L : ℝ} : (lipschitzClass (X := X) L).Nonempty ↔ 0 ≤ L :=
  ⟨fun ⟨_, h⟩ ↦ h.1, fun hL ↦ ⟨0, zero_mem_lipschitzClass hL⟩⟩

/-- Monotonicity of `lipschitzClass` in the Lipschitz bound `L`. -/
theorem lipschitzClass_mono {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) :
    lipschitzClass (X := X) L₁ ⊆ lipschitzClass L₂ :=
  fun _ hφ ↦ ⟨hφ.1.trans h, fun x x' ↦
    (hφ.2 x x').trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩

/-- Every element `φ ∈ lipschitzClass L` satisfies Mathlib's `LipschitzWith ⟨L, _⟩ φ`. -/
theorem lipschitzWith_of_mem_lipschitzClass {L : ℝ} {φ : X → ℝ}
    (hφ : φ ∈ lipschitzClass L) : LipschitzWith ⟨L, hφ.1⟩ φ :=
  LipschitzWith.of_dist_le_mul fun x x' ↦ by
    rw [Real.dist_eq]
    exact hφ.2 x x'

/-- Equivalence between `lipschitzClass (K : ℝ)` and `LipschitzWith K` for `K : ℝ≥0`. -/
theorem mem_lipschitzClass_coe_nnreal_iff {K : ℝ≥0} {φ : X → ℝ} :
    φ ∈ lipschitzClass (K : ℝ) ↔ LipschitzWith K φ :=
  ⟨fun h ↦ lipschitzWith_of_mem_lipschitzClass h,
    fun h ↦ ⟨K.coe_nonneg, fun x x' ↦ by simpa only [Real.dist_eq] using h.dist_le_mul x x'⟩⟩

/-- Every function in `lipschitzClass L` is continuous. -/
theorem continuous_of_mem_lipschitzClass {L : ℝ} {φ : X → ℝ} (hφ : φ ∈ lipschitzClass L) :
    Continuous φ :=
  (lipschitzWith_of_mem_lipschitzClass hφ).continuous

/-- Scaling a function in `lipschitzClass L` by `c ≥ 0` yields a function in
`lipschitzClass (c * L)`. -/
theorem smul_mem_lipschitzClass {L c : ℝ} {φ : X → ℝ} (hc : 0 ≤ c)
    (hφ : φ ∈ lipschitzClass L) : (fun x ↦ c * φ x) ∈ lipschitzClass (c * L) := by
  refine ⟨mul_nonneg hc hφ.1, fun x x' ↦ ?_⟩
  calc
    |c * φ x - c * φ x'| = c * |φ x - φ x'| := by rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    _ ≤ c * (L * dist x x') := mul_le_mul_of_nonneg_left (hφ.2 x x') hc
    _ = c * L * dist x x' := by ring

/-- The cumulative union of `lipschitzClass L'` over `L' ∈ [0, L]` equals `lipschitzClass L`. -/
theorem iUnion_lipschitzClass_Icc (L : ℝ) :
    (⋃ L' ∈ Set.Icc (0 : ℝ) L, lipschitzClass (X := X) L') = lipschitzClass L := by
  ext φ
  simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
  constructor
  · rintro ⟨L', ⟨_, hL'L⟩, hφ⟩
    exact lipschitzClass_mono hL'L hφ
  · intro hφ
    exact ⟨L, ⟨hφ.1, le_rfl⟩, hφ⟩

/-- The feasible Lipschitz class `G_L(x)` of functions in `lipschitzClass L` satisfying
`c ≤ φ x`. -/
def feasibleLipschitzClass (L c : ℝ) (x : X) : Set (X → ℝ) :=
  {φ ∈ lipschitzClass L | c ≤ φ x}

lemma feasibleLipschitzClass_def (L c : ℝ) (x : X) :
    feasibleLipschitzClass L c x = {φ ∈ lipschitzClass L | c ≤ φ x} := rfl

@[simp, grind =]
theorem mem_feasibleLipschitzClass_iff {L c : ℝ} {x : X} {φ : X → ℝ} :
    φ ∈ feasibleLipschitzClass L c x ↔ φ ∈ lipschitzClass L ∧ c ≤ φ x := Iff.rfl

/-- Inclusion of `feasibleLipschitzClass L c x` into `lipschitzClass L`. -/
theorem feasibleLipschitzClass_subset_lipschitzClass (L c : ℝ) (x : X) :
    feasibleLipschitzClass L c x ⊆ lipschitzClass L := fun _ h ↦ h.1

/-- If `μ ∈ lipschitzClass L` and `x` is feasible for `μ` at threshold `c`, then `μ` belongs to
`feasibleLipschitzClass L c x`. -/
theorem mem_feasibleLipschitzClass_of_mem_feasibilityAcceptableSet {L c : ℝ} {μ : X → ℝ} {x : X}
    (hμ : μ ∈ lipschitzClass L) (hx : x ∈ feasibilityAcceptableSet μ c) :
    μ ∈ feasibleLipschitzClass L c x :=
  ⟨hμ, hx⟩

/-- The uniformly bounded Lipschitz class of functions in `lipschitzClass L` satisfying
`∀ x, |φ x| ≤ u` (with `0 ≤ u`). -/
def boundedLipschitzClass (L u : ℝ) : Set (X → ℝ) :=
  {φ ∈ lipschitzClass L | 0 ≤ u ∧ ∀ x : X, |φ x| ≤ u}

lemma boundedLipschitzClass_def (L u : ℝ) :
    boundedLipschitzClass (X := X) L u =
      {φ ∈ lipschitzClass L | 0 ≤ u ∧ ∀ x : X, |φ x| ≤ u} := rfl

@[simp, grind =]
theorem mem_boundedLipschitzClass_iff {L u : ℝ} {φ : X → ℝ} :
    φ ∈ boundedLipschitzClass L u ↔ φ ∈ lipschitzClass L ∧ 0 ≤ u ∧ ∀ x : X, |φ x| ≤ u :=
  Iff.rfl

/-- Inclusion of `boundedLipschitzClass L u` into `lipschitzClass L`. -/
theorem boundedLipschitzClass_subset_lipschitzClass (L u : ℝ) :
    boundedLipschitzClass (X := X) L u ⊆ lipschitzClass L := fun _ h ↦ h.1

/-- The zero function belongs to `boundedLipschitzClass L u` whenever `0 ≤ L` and `0 ≤ u`. -/
theorem zero_mem_boundedLipschitzClass {L u : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) :
    (0 : X → ℝ) ∈ boundedLipschitzClass L u :=
  ⟨zero_mem_lipschitzClass hL, hu, fun _ ↦ by simpa only [Pi.zero_apply, abs_zero] using hu⟩

/-- `boundedLipschitzClass L u` is nonempty if and only if `0 ≤ L` and `0 ≤ u`. -/
theorem boundedLipschitzClass_nonempty_iff {L u : ℝ} :
    (boundedLipschitzClass (X := X) L u).Nonempty ↔ 0 ≤ L ∧ 0 ≤ u :=
  ⟨fun ⟨_, h⟩ ↦ ⟨h.1.1, h.2.1⟩, fun ⟨hL, hu⟩ ↦ ⟨0, zero_mem_boundedLipschitzClass hL hu⟩⟩

/-- On a compact space, `φ ∈ boundedLipschitzClass L u` if and only if `φ ∈ lipschitzClass L` and
`Metric.uniformNorm φ ≤ u`. -/
theorem mem_boundedLipschitzClass_iff_uniformNorm_le [CompactSpace X] {L u : ℝ} {φ : X → ℝ} :
    φ ∈ boundedLipschitzClass L u ↔ φ ∈ lipschitzClass L ∧ Metric.uniformNorm φ ≤ u := by
  rw [mem_boundedLipschitzClass_iff]
  constructor
  · rintro ⟨hφ, hu, hle⟩
    refine ⟨hφ, ?_⟩
    rcases isEmpty_or_nonempty X with hE | hNE
    · rw [Metric.uniformNorm_def, Metric.uniformNormOn_def, Set.univ_eq_empty_iff.mpr hE,
        Set.image_empty, Real.sSup_empty]
      exact hu
    · have hcont : Continuous φ := continuous_of_mem_lipschitzClass hφ
      have hbdd : BddAbove ((fun x ↦ |φ x|) '' Set.univ) :=
        (isCompact_univ.image (continuous_abs.comp hcont)).bddAbove
      rw [← Metric.uniformNormOn_univ]
      exact (Metric.uniformNormOn_le_iff Set.univ_nonempty hbdd).mpr fun x _ ↦ hle x
  · rintro ⟨hφ, hnorm⟩
    refine ⟨hφ, (Metric.uniformNorm_nonneg φ).trans hnorm, fun x ↦ ?_⟩
    have hcont : Continuous φ := continuous_of_mem_lipschitzClass hφ
    have hbdd : BddAbove ((fun y ↦ |φ y|) '' Set.univ) :=
      (isCompact_univ.image (continuous_abs.comp hcont)).bddAbove
    rw [← Metric.uniformNormOn_univ] at hnorm
    exact (Metric.abs_le_uniformNormOn hbdd (Set.mem_univ x)).trans hnorm

end LipschitzClass

section ExactLipschitzClass
open PaperLib
variable {X : Type*} [MetricSpace X]

/-- The class of Lipschitz continuous functions on a metric space `X` with exact Lipschitz
seminorm equal to `L`. -/
def exactLipschitzClass (L : ℝ) : Set (X → ℝ) :=
  {φ : X → ℝ | (∃ K : ℝ≥0, LipschitzWith K φ) ∧ Metric.lipSeminorm φ = L}

lemma exactLipschitzClass_def (L : ℝ) :
    exactLipschitzClass (X := X) L =
      {φ : X → ℝ | (∃ K : ℝ≥0, LipschitzWith K φ) ∧ Metric.lipSeminorm φ = L} := rfl

@[simp, grind =]
theorem mem_exactLipschitzClass_iff {L : ℝ} {φ : X → ℝ} :
    φ ∈ exactLipschitzClass L ↔ (∃ K : ℝ≥0, LipschitzWith K φ) ∧ Metric.lipSeminorm φ = L :=
  Iff.rfl

/-- Every `LipschitzWith K` function belongs to `lipschitzClass (Metric.lipSeminorm φ)`. -/
theorem mem_lipschitzClass_lipSeminorm {K : ℝ≥0} {φ : X → ℝ} (hφ : LipschitzWith K φ) :
    φ ∈ lipschitzClass (Metric.lipSeminorm φ) := by
  obtain ⟨hbdd, hzero, _⟩ := Metric.lipschitzWith_iff_lipSeminorm_le.mp hφ
  have hnn : 0 ≤ Metric.lipSeminorm φ := Metric.lipSeminorm_nonneg φ
  refine ⟨hnn, ?_⟩
  have hle : Metric.lipSeminormOn Set.univ φ ≤ Metric.lipSeminorm φ := by
    rw [Metric.lipSeminormOn_univ]
  exact (Metric.lipSeminormOn_le_iff_real hnn hbdd (fun x _ y _ hd ↦ hzero x y hd)).mp hle
    |> fun h x x' ↦ h x (Set.mem_univ x) x' (Set.mem_univ x')

/-- Every function in `lipschitzClass L` has Lipschitz seminorm at most `L`. -/
theorem lipSeminorm_le_of_mem_lipschitzClass {L : ℝ} {φ : X → ℝ} (hφ : φ ∈ lipschitzClass L) :
    Metric.lipSeminorm φ ≤ L := by
  rw [← Metric.lipSeminormOn_univ]
  exact Metric.lipSeminormOn_le_of_abs_sub_le hφ.1 fun x _ y _ ↦ hφ.2 x y

/-- The cumulative union of exact Lipschitz classes `exactLipschitzClass L'` over `L' ∈ [0, L]`
equals `lipschitzClass L`. -/
theorem iUnion_exactLipschitzClass_Icc (L : ℝ) :
    (⋃ L' ∈ Set.Icc (0 : ℝ) L, exactLipschitzClass (X := X) L') = lipschitzClass L := by
  ext φ
  simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop, mem_exactLipschitzClass_iff]
  constructor
  · rintro ⟨L', ⟨_, hL'L⟩, ⟨⟨K, hK⟩, rfl⟩⟩
    exact lipschitzClass_mono hL'L (mem_lipschitzClass_lipSeminorm hK)
  · intro hφ
    refine ⟨Metric.lipSeminorm φ,
      ⟨Metric.lipSeminorm_nonneg φ, lipSeminorm_le_of_mem_lipschitzClass hφ⟩,
      ⟨⟨⟨L, hφ.1⟩, lipschitzWith_of_mem_lipschitzClass hφ⟩, rfl⟩⟩

end ExactLipschitzClass

/-! ### Arzelà–Ascoli Compactness, Finite Nets, and Countable Dense Subsets -/

section CompactnessAndNets
variable {X : Type*} [PseudoMetricSpace X]

/-- The bounded Lipschitz class `boundedLipschitzClass L u` realized inside `X →ᵇ ℝ`. -/
def boundedLipschitzBCF (L u : ℝ) : Set (X →ᵇ ℝ) :=
  {f : X →ᵇ ℝ | (f : X → ℝ) ∈ boundedLipschitzClass L u}

lemma boundedLipschitzBCF_def (L u : ℝ) :
    boundedLipschitzBCF (X := X) L u =
      {f : X →ᵇ ℝ | (f : X → ℝ) ∈ boundedLipschitzClass L u} := rfl

@[simp, grind =]
theorem mem_boundedLipschitzBCF_iff {L u : ℝ} {f : X →ᵇ ℝ} :
    f ∈ boundedLipschitzBCF L u ↔ (f : X → ℝ) ∈ boundedLipschitzClass L u := Iff.rfl

private lemma exists_mem_boundedLipschitzBCF_coe_eq {L u : ℝ} {φ : X → ℝ}
    (hφ : φ ∈ boundedLipschitzClass L u) :
    ∃ f ∈ boundedLipschitzBCF (X := X) L u, (f : X → ℝ) = φ := by
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨φ, continuous_of_mem_lipschitzClass hφ.1⟩
    (2 * u) (fun x y ↦ ?_), hφ, rfl⟩
  rw [Real.dist_eq]
  exact (abs_sub (φ x) (φ y)).trans (by linarith [hφ.2.2 x, hφ.2.2 y])

/-- `boundedLipschitzBCF L u` is a closed subset of `X →ᵇ ℝ`. -/
theorem isClosed_boundedLipschitzBCF (L u : ℝ) :
    IsClosed (boundedLipschitzBCF (X := X) L u) := by
  by_cases hL : 0 ≤ L
  · by_cases hu : 0 ≤ u
    · have heq : boundedLipschitzBCF (X := X) L u =
          (⋂ (x : X) (x' : X), {f : X →ᵇ ℝ | |f x - f x'| ≤ L * dist x x'}) ∩
            (⋂ (x : X), {f : X →ᵇ ℝ | |f x| ≤ u}) := by
        ext f
        simp only [mem_boundedLipschitzBCF_iff, mem_boundedLipschitzClass_iff,
          mem_lipschitzClass_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨_, h1⟩, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hL, h1⟩, hu, h2⟩⟩
      rw [heq]
      refine IsClosed.inter (isClosed_iInter fun x ↦ isClosed_iInter fun x' ↦ ?_)
        (isClosed_iInter fun x ↦ ?_)
      · exact isClosed_le
          (continuous_abs.comp ((continuous_eval_const x).sub (continuous_eval_const x')))
          continuous_const
      · exact isClosed_le (continuous_abs.comp (continuous_eval_const x)) continuous_const
    · have hempty : boundedLipschitzBCF (X := X) L u = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hf ↦ hu hf.2.1
      rw [hempty]
      exact isClosed_empty
  · have hempty : boundedLipschitzBCF (X := X) L u = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hf ↦ hL hf.1.1
    rw [hempty]
    exact isClosed_empty

/-- By the Arzelà–Ascoli theorem, `boundedLipschitzBCF L u` is compact in `X →ᵇ ℝ` whenever `X` is
compact. -/
theorem isCompact_boundedLipschitzBCF [CompactSpace X] (L u : ℝ) :
    IsCompact (boundedLipschitzBCF (X := X) L u) := by
  by_cases hL : 0 ≤ L
  · by_cases hu : 0 ≤ u
    · refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-u) u) isCompact_Icc
        (boundedLipschitzBCF (X := X) L u) (isClosed_boundedLipschitzBCF L u) ?_ ?_
      · intro f x hf
        exact abs_le.mp (hf.2.2 x)
      · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ L * t) ?_ _ ?_
        · simpa only [mul_zero] using (continuous_const_mul L).tendsto 0
        · intro x y f
          rw [Real.dist_eq]
          exact f.2.1.2 x y
    · have hempty : boundedLipschitzBCF (X := X) L u = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hf ↦ hu hf.2.1
      rw [hempty]
      exact isCompact_empty
  · have hempty : boundedLipschitzBCF (X := X) L u = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hf ↦ hL hf.1.1
    rw [hempty]
    exact isCompact_empty

/-- Existence of a finite uniform `δ`-net inside `boundedLipschitzClass L u` when `X` is compact
and `0 < δ`. -/
theorem exists_finset_net_boundedLipschitzClass [CompactSpace X] (L u : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ G : Finset (X → ℝ), (↑G : Set (X → ℝ)) ⊆ boundedLipschitzClass L u ∧
      ∀ φ ∈ boundedLipschitzClass L u, ∃ g ∈ G, ∀ x : X, |g x - φ x| ≤ δ := by
  classical
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded
      (isCompact_boundedLipschitzBCF (X := X) L u).totallyBounded δ hδ
  refine ⟨ht_fin.toFinset.image (fun g : X →ᵇ ℝ ↦ (g : X → ℝ)), ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    exact ht_sub (ht_fin.mem_toFinset.mp hf)
  · intro φ hφ
    obtain ⟨f, hf_mem, hf_coe⟩ := exists_mem_boundedLipschitzBCF_coe_eq hφ
    have hcov := ht_cov hf_mem
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hcov
    obtain ⟨g, hg_t, hdist⟩ := hcov
    refine ⟨(g : X → ℝ), Finset.mem_image.mpr ⟨g, ht_fin.mem_toFinset.mpr hg_t, rfl⟩, fun x ↦ ?_⟩
    rw [← hf_coe, ← Real.dist_eq, dist_comm (g x) (f x)]
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans hdist.le

/-- Existence of a countable uniformly dense subset of `boundedLipschitzClass L u` when `X` is
compact. -/
theorem exists_countable_dense_boundedLipschitzClass [CompactSpace X] (L u : ℝ) :
    ∃ D : Set (X → ℝ), D.Countable ∧ D ⊆ boundedLipschitzClass L u ∧
      ∀ φ ∈ boundedLipschitzClass L u, ∀ δ > 0, ∃ g ∈ D, ∀ x : X, |g x - φ x| ≤ δ := by
  choose G hG_sub hG_net using fun n : ℕ ↦
    exists_finset_net_boundedLipschitzClass (X := X) L u (Nat.one_div_pos_of_nat (n := n))
  refine ⟨⋃ n : ℕ, (G n : Set (X → ℝ)), Set.countable_iUnion fun n ↦ (G n).countable_toSet,
    Set.iUnion_subset hG_sub, fun φ hφ δ hδ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨g, hgG, hg⟩ := hG_net n φ hφ
  exact ⟨g, Set.mem_iUnion.mpr ⟨n, hgG⟩, fun x ↦ (hg x).trans hn.le⟩

/-- Existence of a countable uniformly dense subset of `lipschitzClass L` when `X` is compact. -/
theorem exists_countable_dense_lipschitzClass [CompactSpace X] (L : ℝ) :
    ∃ D : Set (X → ℝ), D.Countable ∧ D ⊆ lipschitzClass L ∧
      ∀ φ ∈ lipschitzClass L, ∀ δ > 0, ∃ g ∈ D, ∀ x : X, |g x - φ x| ≤ δ := by
  choose D hD_cnt hD_sub hD_dense using
    fun n : ℕ ↦ exists_countable_dense_boundedLipschitzClass (X := X) L (n : ℝ)
  refine ⟨⋃ n : ℕ, D n, Set.countable_iUnion hD_cnt,
    Set.iUnion_subset fun n ↦ (hD_sub n).trans (boundedLipschitzClass_subset_lipschitzClass L n),
    fun φ hφ δ hδ ↦ ?_⟩
  have hcont : Continuous φ := continuous_of_mem_lipschitzClass hφ
  have hbdd : BddAbove (Set.range fun x : X ↦ |φ x|) :=
    (isCompact_range (continuous_abs.comp hcont)).bddAbove
  rcases hbdd with ⟨u, hu⟩
  obtain ⟨n, hn⟩ := exists_nat_ge u
  have hφ_bdd : φ ∈ boundedLipschitzClass L (n : ℝ) :=
    ⟨hφ, Nat.cast_nonneg n, fun x ↦ (hu (Set.mem_range_self x)).trans hn⟩
  obtain ⟨g, hgD, hg⟩ := hD_dense n φ hφ_bdd δ hδ
  exact ⟨g, Set.mem_iUnion.mpr ⟨n, hgD⟩, hg⟩

end CompactnessAndNets

/-! ### Complement Class $Q_\lambda^u$ and Compact-Diameter Coercivity -/

section UnboundedComplement
variable {X : Type*} [PseudoMetricSpace X]

/-- The unbounded complement Lipschitz class
`Q_L^u = lipschitzClass L \ boundedLipschitzClass L u`. -/
def unboundedLipschitzComplement (L u : ℝ) : Set (X → ℝ) :=
  lipschitzClass L \ boundedLipschitzClass L u

lemma unboundedLipschitzComplement_def (L u : ℝ) :
    unboundedLipschitzComplement (X := X) L u =
      lipschitzClass L \ boundedLipschitzClass L u := rfl

@[simp, grind =]
theorem mem_unboundedLipschitzComplement_iff {L u : ℝ} {φ : X → ℝ} :
    φ ∈ unboundedLipschitzComplement L u ↔
      φ ∈ lipschitzClass L ∧ φ ∉ boundedLipschitzClass L u := Iff.rfl

/-- Partition of `lipschitzClass L` into `boundedLipschitzClass L u` and
`unboundedLipschitzComplement L u`. -/
theorem boundedLipschitzClass_union_unboundedLipschitzComplement (L u : ℝ) :
    boundedLipschitzClass (X := X) L u ∪ unboundedLipschitzComplement L u = lipschitzClass L :=
  Set.union_sdiff_cancel (boundedLipschitzClass_subset_lipschitzClass L u)

/-- Any function `φ ∈ unboundedLipschitzComplement L u` with `0 ≤ u` attains `u < |φ x₀|` at some
point `x₀ : X`. -/
theorem exists_lt_abs_of_mem_unboundedLipschitzComplement {L u : ℝ} {φ : X → ℝ} (hu : 0 ≤ u)
    (hφ : φ ∈ unboundedLipschitzComplement L u) : ∃ x₀ : X, u < |φ x₀| := by
  by_contra hnot
  push Not at hnot
  exact hφ.2 ⟨hφ.1, hu, hnot⟩

/-- Every compact pseudometric space has a finite strict diameter upper bound `c > 0`. -/
theorem exists_dist_lt_of_compactSpace [CompactSpace X] :
    ∃ c > 0, ∀ x x' : X, dist x x' < c := by
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp (inferInstance : BoundedSpace X)
  refine ⟨max C 0 + 1, by positivity, fun x x' ↦ ?_⟩
  exact (hC x x').trans_lt ((le_max_left C 0).trans_lt (lt_add_one (max C 0)))

/-- Pointwise lower bound on `|φ x - μ x|` for `φ ∈ unboundedLipschitzComplement L u` when `0 ≤ u`,
`X` has diameter `< c`, and `|μ x| ≤ Δ` everywhere. -/
theorem le_abs_sub_of_mem_unboundedLipschitzComplement {L u c Δ : ℝ} {μ φ : X → ℝ}
    (hu : 0 ≤ u) (hc : ∀ x x' : X, dist x x' < c) (hμ : ∀ x : X, |μ x| ≤ Δ)
    (hφ : φ ∈ unboundedLipschitzComplement L u) : ∀ x : X, u - c * L - Δ ≤ |φ x - μ x| := by
  obtain ⟨x₀, hx₀⟩ := exists_lt_abs_of_mem_unboundedLipschitzComplement hu hφ
  intro x
  have hL : 0 ≤ L := hφ.1.1
  have hφ_lip : |φ x₀ - φ x| ≤ L * dist x₀ x := hφ.1.2 x₀ x
  have hdist : L * dist x₀ x ≤ c * L := by
    rw [mul_comm c L]
    exact mul_le_mul_of_nonneg_left (hc x₀ x).le hL
  have htri1 : |φ x₀| - |φ x| ≤ |φ x₀ - φ x| := abs_sub_abs_le_abs_sub (φ x₀) (φ x)
  have htri2 : |φ x| - |μ x| ≤ |φ x - μ x| := abs_sub_abs_le_abs_sub (φ x) (μ x)
  linarith [hμ x]

/-- Specialization of `le_abs_sub_of_mem_unboundedLipschitzComplement` at `u = (1 + γ) * Δ + L * c`
giving `γ * Δ ≤ |φ x - μ x|` for all `x : X`. -/
theorem mul_le_abs_sub_of_mem_unboundedLipschitzComplement {L c Δ γ : ℝ} {μ φ : X → ℝ}
    (hγ : 0 ≤ γ) (hc : ∀ x x' : X, dist x x' < c) (hμ : ∀ x : X, |μ x| ≤ Δ)
    (hφ : φ ∈ unboundedLipschitzComplement L ((1 + γ) * Δ + L * c)) :
    ∀ x : X, γ * Δ ≤ |φ x - μ x| := by
  intro x
  have hc0 : 0 ≤ c := (dist_nonneg.trans_lt (hc x x)).le
  have hΔ0 : 0 ≤ Δ := (abs_nonneg (μ x)).trans (hμ x)
  have hu : 0 ≤ (1 + γ) * Δ + L * c :=
    add_nonneg (mul_nonneg (by linarith) hΔ0) (mul_nonneg hφ.1.1 hc0)
  have hle := le_abs_sub_of_mem_unboundedLipschitzComplement hu hc hμ hφ x
  linarith

end UnboundedComplement

/-! ### Uniform Lipschitz Integer Replication Schedules -/

section ReplicationSchedule

/-- A uniformly Lipschitz integer-valued replication schedule `n : ℕ → X → ℕ` is continuous at every
design stage `k` (in fact locally constant). -/
theorem continuous_replicationSchedule {X : Type*} [PseudoMetricSpace X] {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x') (k : ℕ) :
    Continuous (n k) := by
  obtain ⟨L_n, hL_n⟩ := hn_lip
  let M : ℝ := max L_n 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right L_n 1)
  refine continuous_discrete_rng.mpr fun m ↦ Metric.isOpen_iff.mpr fun x hx ↦ ?_
  refine ⟨1 / M, by positivity, fun x' hx' ↦ ?_⟩
  rw [Metric.mem_ball] at hx'
  have h1 : (n k x : ℝ) - (n k x' : ℝ) < 1 := by
    have hdist : dist x x' < 1 / M := by rw [dist_comm]; exact hx'
    calc
      (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x' := hL_n k x x'
      _ ≤ M * dist x x' := mul_le_mul_of_nonneg_right (le_max_left L_n 1) dist_nonneg
      _ < M * (1 / M) := mul_lt_mul_of_pos_left hdist hM_pos
      _ = 1 := mul_one_div_cancel hM_pos.ne'
  have h2 : (n k x' : ℝ) - (n k x : ℝ) < 1 := by
    calc
      (n k x' : ℝ) - (n k x : ℝ) ≤ L_n * dist x' x := hL_n k x' x
      _ ≤ M * dist x' x := mul_le_mul_of_nonneg_right (le_max_left L_n 1) dist_nonneg
      _ < M * (1 / M) := mul_lt_mul_of_pos_left hx' hM_pos
      _ = 1 := mul_one_div_cancel hM_pos.ne'
  have heq_nat : n k x' = n k x := by
    have hlt1 : n k x < n k x' + 1 := by
      exact_mod_cast show (n k x : ℝ) < (n k x' : ℝ) + 1 by linarith
    have hlt2 : n k x' < n k x + 1 := by
      exact_mod_cast show (n k x' : ℝ) < (n k x : ℝ) + 1 by linarith
    omega
  change n k x' ∈ ({m} : Set ℕ)
  rw [heq_nat]
  exact hx

/-- A uniformly Lipschitz integer-valued replication schedule `n : ℕ → X → ℕ` on a Borel
pseudometric space is Borel measurable at every stage `k`. -/
theorem measurable_replicationSchedule {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x') (k : ℕ) :
    Measurable (n k) :=
  (continuous_replicationSchedule hn_lip k).measurable

/-- On a compact pseudometric space, a uniformly Lipschitz replication schedule `n k` is bounded
above at every stage `k`. -/
theorem exists_bound_replicationSchedule_at {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x') (k : ℕ) :
    ∃ N_k : ℕ, ∀ x : X, n k x ≤ N_k := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  · obtain ⟨L_n, hL_n⟩ := hn_lip
    obtain ⟨c, hc_pos, hc⟩ := exists_dist_lt_of_compactSpace (X := X)
    obtain ⟨N_k, hN_k⟩ := exists_nat_ge ((n k x₀ : ℝ) + max L_n 0 * c)
    refine ⟨N_k, fun x ↦ ?_⟩
    have hle : (n k x : ℝ) ≤ N_k := by
      calc
        (n k x : ℝ) ≤ (n k x₀ : ℝ) + L_n * dist x x₀ := by linarith [hL_n k x x₀]
        _ ≤ (n k x₀ : ℝ) + max L_n 0 * dist x x₀ := by
          gcongr; exact le_max_left L_n 0
        _ ≤ (n k x₀ : ℝ) + max L_n 0 * c :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc x x₀).le (le_max_right L_n 0))
        _ ≤ (N_k : ℝ) := hN_k
    exact_mod_cast hle

/-- On a compact pseudometric space, if a uniformly Lipschitz replication schedule `n : ℕ → X → ℕ`
diverges at one covariate `x₀`, then for every threshold `M : ℕ`, eventually `M ≤ n k x` uniformly
for all `x : X`. -/
theorem eventually_le_replicationSchedule {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hx₀ : ∃ x₀ : X, Tendsto (fun k ↦ n k x₀) atTop atTop) (M : ℕ) :
    ∀ᶠ k in atTop, ∀ x : X, M ≤ n k x := by
  obtain ⟨L_n, hL_n⟩ := hn_lip
  obtain ⟨x₀, hx₀_lim⟩ := hx₀
  obtain ⟨c, hc_pos, hc⟩ := exists_dist_lt_of_compactSpace (X := X)
  obtain ⟨K, hK⟩ := exists_nat_ge (max L_n 0 * c)
  have hev : ∀ᶠ k in atTop, M + K ≤ n k x₀ := (tendsto_atTop.mp hx₀_lim) (M + K)
  refine hev.mono fun k hk x ↦ ?_
  have hreal : (n k x₀ : ℝ) ≤ (n k x : ℝ) + (K : ℝ) := by
    calc
      (n k x₀ : ℝ) ≤ (n k x : ℝ) + L_n * dist x₀ x := by linarith [hL_n k x₀ x]
      _ ≤ (n k x : ℝ) + max L_n 0 * dist x₀ x := by gcongr; exact le_max_left L_n 0
      _ ≤ (n k x : ℝ) + max L_n 0 * c :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc x₀ x).le (le_max_right L_n 0))
      _ ≤ (n k x : ℝ) + (K : ℝ) := by gcongr
  have hnat : n k x₀ ≤ n k x + K := by exact_mod_cast hreal
  omega

/-- On a compact pseudometric space, if a uniformly Lipschitz replication schedule `n : ℕ → X → ℕ`
diverges at one covariate `x₀`, then the spatial infimum `sInf ((fun x' ↦ n k x') '' Set.univ)`
tends to `Filter.atTop` as `k → ∞`. -/
theorem tendsto_sInf_replicationSchedule_atTop {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hx₀ : ∃ x₀ : X, Tendsto (fun k ↦ n k x₀) atTop atTop) :
    Tendsto (fun k ↦ sInf ((fun x' : X ↦ n k x') '' Set.univ)) atTop atTop := by
  rcases hx₀ with ⟨x₀, hx₀_lim⟩
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [eventually_le_replicationSchedule hn_lip ⟨x₀, hx₀_lim⟩ M] with k hk
  refine le_csInf ⟨n k x₀, x₀, Set.mem_univ x₀, rfl⟩ ?_
  rintro _ ⟨x', -, rfl⟩
  exact hk x'

end ReplicationSchedule

/-! ### Full-Support $L^1(\pi)$-Separation Outside $\overline{M}_\lambda$ -/

section FullSupportSeparation

private lemma integrable_abs_sub_of_continuous {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun x : X ↦ |f x - g x|) π := by
  have hcont : Continuous (fun x : X ↦ |f x - g x|) := continuous_abs.comp (hf.sub hg)
  obtain ⟨M, hM⟩ := (isCompact_range hcont).bddAbove
  refine (integrable_const (max M 0)).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
  exact (hM (Set.mem_range_self x)).trans (le_max_left M 0)

/-- On a compact pseudometric space equipped with a Borel probability measure `π` of full support,
any continuous function `μ ∉ lipschitzClass L` is bounded away from `lipschitzClass L` in
`L^1(π)`: there exists `δ > 0` such that `δ ≤ ∫ x, |φ x - μ x| ∂π` for all `φ ∈ lipschitzClass L`.
-/
theorem exists_pos_inf_integral_abs_sub_of_notMem_lipschitzClass {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {π : Measure X}
    [IsProbabilityMeasure π] [Measure.IsOpenPosMeasure π] {L : ℝ} {μ : X → ℝ}
    (hμ_cont : Continuous μ) (hμ_not : μ ∉ lipschitzClass L) :
    ∃ δ > 0, ∀ φ ∈ lipschitzClass L, δ ≤ ∫ x, |φ x - μ x| ∂π := by
  by_cases hL : 0 ≤ L
  · have hμ_int : Integrable (fun x : X ↦ |μ x|) π := by
      simpa only [sub_zero] using
        integrable_abs_sub_of_continuous (π := π) hμ_cont
          (continuous_const : Continuous fun _ : X ↦ (0 : ℝ))
    obtain ⟨c, hc_pos, hc⟩ := exists_dist_lt_of_compactSpace (X := X)
    set u : ℝ := (∫ x, |μ x| ∂π) + 1 + L * c
    have hu_nonneg : 0 ≤ u := by
      have : 0 ≤ ∫ x, |μ x| ∂π := integral_nonneg fun _ ↦ abs_nonneg _
      positivity
    let F : (X →ᵇ ℝ) → ℝ := fun f ↦ ∫ x, |(f : X → ℝ) x - μ x| ∂π
    have hF_cont : Continuous F := by
      rw [Metric.continuous_iff]
      intro f ε hε
      refine ⟨ε, hε, fun g hfg ↦ ?_⟩
      have hint_f : Integrable (fun x ↦ |(f : X → ℝ) x - μ x|) π :=
        integrable_abs_sub_of_continuous (π := π) f.continuous hμ_cont
      have hint_g : Integrable (fun x ↦ |(g : X → ℝ) x - μ x|) π :=
        integrable_abs_sub_of_continuous (π := π) g.continuous hμ_cont
      have hdiff_int : Integrable (fun x ↦ |(g : X → ℝ) x - μ x| - |(f : X → ℝ) x - μ x|) π :=
        hint_g.sub hint_f
      calc
        dist (F g) (F f) = |F g - F f| := Real.dist_eq _ _
        _ = |∫ x, (|(g : X → ℝ) x - μ x| - |(f : X → ℝ) x - μ x|) ∂π| := by
              rw [← integral_sub hint_g hint_f]
        _ ≤ ∫ x, |(|(g : X → ℝ) x - μ x| - |(f : X → ℝ) x - μ x|)| ∂π :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _ : X, dist g f ∂π := by
              refine integral_mono hdiff_int.abs (integrable_const _) fun x ↦ ?_
              calc
                |(|(g : X → ℝ) x - μ x| - |(f : X → ℝ) x - μ x|)|
                    ≤ |((g : X → ℝ) x - μ x) - ((f : X → ℝ) x - μ x)| :=
                      abs_abs_sub_abs_le_abs_sub _ _
                _ = dist (g x) (f x) := by
                      rw [Real.dist_eq]; congr 1; ring
                _ ≤ dist g f := BoundedContinuousFunction.dist_coe_le_dist x
        _ = dist g f := by
              rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
                one_mul]
        _ < ε := hfg
    have hK_ne : (boundedLipschitzBCF (X := X) L u).Nonempty := by
      obtain ⟨φ₀, hφ₀⟩ := boundedLipschitzClass_nonempty_iff (X := X).mpr ⟨hL, hu_nonneg⟩
      obtain ⟨f₀, hf₀, _⟩ := exists_mem_boundedLipschitzBCF_coe_eq hφ₀
      exact ⟨f₀, hf₀⟩
    obtain ⟨f_min, hf_min_mem, hf_min⟩ :=
      (isCompact_boundedLipschitzBCF (X := X) L u).exists_isMinOn hK_ne hF_cont.continuousOn
    have hF_pos : 0 < F f_min := by
      have hnonneg : 0 ≤ F f_min := integral_nonneg fun _ ↦ abs_nonneg _
      refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
      have hint_min : Integrable (fun x ↦ |(f_min : X → ℝ) x - μ x|) π :=
        integrable_abs_sub_of_continuous (π := π) f_min.continuous hμ_cont
      have hae0 : (fun x ↦ |(f_min : X → ℝ) x - μ x|) =ᵐ[π] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_min).mp h0.symm
      have hae_eq : (f_min : X → ℝ) =ᵐ[π] μ :=
        hae0.mono fun x hx ↦ sub_eq_zero.mp (abs_eq_zero.mp hx)
      have heq : (f_min : X → ℝ) = μ :=
        (f_min.continuous.ae_eq_iff_eq (μ := π) hμ_cont).mp hae_eq
      exact hμ_not (heq ▸ hf_min_mem.1)
    refine ⟨min (F f_min) 1, lt_min hF_pos zero_lt_one, fun φ hφ ↦ ?_⟩
    by_cases hφ_bdd : φ ∈ boundedLipschitzClass L u
    · obtain ⟨f, hf_mem, hf_coe⟩ := exists_mem_boundedLipschitzBCF_coe_eq hφ_bdd
      have hle : F f_min ≤ F f := hf_min hf_mem
      have hFeq : F f = ∫ x, |φ x - μ x| ∂π := by
        simp only [F, hf_coe]
      exact (min_le_left _ _).trans (hle.trans_eq hFeq)
    · have hφ_comp : φ ∈ unboundedLipschitzComplement L u := ⟨hφ, hφ_bdd⟩
      have hφμ_int : Integrable (fun x ↦ |φ x - μ x|) π :=
        integrable_abs_sub_of_continuous (π := π) (continuous_of_mem_lipschitzClass hφ) hμ_cont
      obtain ⟨x₀, hx₀⟩ := exists_lt_abs_of_mem_unboundedLipschitzComplement hu_nonneg hφ_comp
      have hpt : ∀ x : X, u - L * c - |μ x| ≤ |φ x - μ x| := by
        intro x
        have htri1 : |φ x₀| - |φ x| ≤ |φ x₀ - φ x| := abs_sub_abs_le_abs_sub _ _
        have htri2 : |φ x| - |μ x| ≤ |φ x - μ x| := abs_sub_abs_le_abs_sub _ _
        have hlip := hφ.2 x₀ x
        have hdist : L * dist x₀ x ≤ L * c := mul_le_mul_of_nonneg_left (hc x₀ x).le hL
        linarith
      have hsub_int : Integrable (fun x : X ↦ u - L * c - |μ x|) π :=
        (integrable_const _).sub hμ_int
      have hint_le : ∫ x : X, (u - L * c - |μ x|) ∂π ≤ ∫ x, |φ x - μ x| ∂π :=
        integral_mono hsub_int hφμ_int hpt
      have hcalc : ∫ x : X, (u - L * c - |μ x|) ∂π = 1 := by
        rw [integral_sub (integrable_const _) hμ_int, integral_const, smul_eq_mul, Measure.real,
          measure_univ, ENNReal.toReal_one, one_mul]
        dsimp [u]
        ring
      exact (min_le_right _ _).trans (hcalc ▸ hint_le)
  · exact ⟨1, zero_lt_one, fun φ hφ ↦ absurd hφ.1 hL⟩

end FullSupportSeparation

end Papers.arxiv_2608_03081
