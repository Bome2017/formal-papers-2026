module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Amenable.GromovMeanDimension
public import PaperLib.Dynamics.TopologicalEntropy.Metric

import PaperLib.Dynamics.TopologicalEntropy.OpenCover
import Mathlib.Analysis.Subadditive

/-!
# Partition Topological Entropy and Bowen Equivalence

This module formalizes Bowen's spanning-set topological entropy and the modified partition
formulation of topological entropy for self-homeomorphisms on compact metrizable spaces, including
the sharp spanning-partition sandwich, the two-point discrete boundary counterexample, partition
submultiplicativity, Fekete convergence, metric independence, small-scale convergence, and
equivalence with `Dynamics.coverEntropy`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.22643».IsEpsSpanningSet`, `Papers.«arxiv-2602.22643».spanEps`,
  `Papers.«arxiv-2602.22643».IsEpsPartition`, `Papers.«arxiv-2602.22643».partEps`,
  `Papers.«arxiv-2602.22643».partEps_le_spanEps_half`,
  `Papers.«arxiv-2602.22643».spanEps_gt_le_partEps_and_partEps_le_spanEps_half`,
  `Papers.«arxiv-2602.22643».exists_compact_partEps_lt_spanEps`: $\varepsilon$-spanning sets,
  $\varepsilon$-partitions, the sharp spanning-partition sandwich, and the two-point boundary
  counterexample at $\varepsilon = 1$.
- `Papers.«arxiv-2602.22643».partEps_of_isEmpty`,
  `Papers.«arxiv-2602.22643».isCompatibleMetric_discrete_indicator`,
  `Papers.«arxiv-2602.22643».log_natCast_nonneg`,
  `Papers.«arxiv-2602.22643».exists_pos_forall_lt_of_compact_continuous`: shared metric,
  empty-space, and uniform-continuity comparison helpers for downstream modules.
- `Papers.«arxiv-2602.22643».partEps_dynDist_add_le`,
  `Papers.«arxiv-2602.22643».partEps_dynDistFinset_Ico_add_le`,
  `Papers.«arxiv-2602.22643».partScaleEntropy`,
  `Papers.«arxiv-2602.22643».tendsto_log_partEps_dynDist_div_atTop`,
  `Papers.«arxiv-2602.22643».spanScaleEntropy`,
  `Papers.«arxiv-2602.22643».topEntropyHomeo`,
  `Papers.«arxiv-2602.22643».topEntropyHomeo_eq_sSup_partScaleEntropy`,
  `Papers.«arxiv-2602.22643».tendsto_partScaleEntropy_nhdsGT_zero`,
  `Papers.«arxiv-2602.22643».topEntropyHomeo_eq_sSup_spanScaleEntropy`,
  `Papers.«arxiv-2602.22643».tendsto_spanScaleEntropy_nhdsGT_zero`,
  `Papers.«arxiv-2602.22643».toEReal_topEntropyHomeo_eq_coverEntropy`: submultiplicativity, Fekete
  convergence, metric independence, small-scale convergence, and equivalence with
  `Dynamics.coverEntropy`.

## Source correspondence

Corresponds to Sections 3.1 and 3.2 of Lei Jin and Yixiao Qiao, *Topological entropy, mean
dimension, and weakly equivalent flows*, `arXiv:2602.22643v1`:
- Section 3.1 (Bowen's definition): `IsEpsSpanningSet`, `spanEps`, `spanScaleEntropy`,
  `tendsto_spanScaleEntropy_nhdsGT_zero`.
- Section 3.2 (Modified partition approach, `\label{sts}`, `\label{tnm}`): `IsEpsPartition`,
  `partEps`, `partEps_le_spanEps_half`, `spanEps_gt_le_partEps_and_partEps_le_spanEps_half`,
  `exists_compact_partEps_lt_spanEps`, `partEps_dynDist_add_le`,
  `partEps_dynDistFinset_Ico_add_le`, `partScaleEntropy`, `tendsto_log_partEps_dynDist_div_atTop`,
  `topEntropyHomeo`, `topEntropyHomeo_eq_sSup_partScaleEntropy`,
  `tendsto_partScaleEntropy_nhdsGT_zero`, `topEntropyHomeo_eq_sSup_spanScaleEntropy`,
  `toEReal_topEntropyHomeo_eq_coverEntropy`.

## Formalization notes

1. In Section 3.2 (`\label{sts}`), $\mathrm{span}_\varepsilon(X, d)$ uses strict inequality
   $d(a, x) < \varepsilon$ whereas $\mathrm{part}_\varepsilon(X, d)$ uses non-strict inequality
   $d(x, x') \le \varepsilon$. On the two-point discrete space $\mathrm{Bool}$ at
   $\varepsilon = 1$, $\mathrm{span}_1(\mathrm{Bool}, d) = 2$ while
   $\mathrm{part}_1(\mathrm{Bool}, d) = 1$ (`exists_compact_partEps_lt_spanEps`). The sharp
   inequality holds with $\mathrm{span}_{\varepsilon'}(X, d) \le \mathrm{part}_\varepsilon(X, d)$
   for every $\varepsilon' > \varepsilon$ (`spanEps_gt_le_partEps_and_partEps_le_spanEps_half`),
   preserving equality of the $\varepsilon \to 0^+$ topological entropy limits.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ENNReal

namespace Papers.arxiv_2602_22643

universe u v

/-! ### Section 3.1 & 3.2: Spanning sets, partitions, and the spanning-partition sandwich -/

section SpanningAndPartitions

/-- Subset $A \subseteq X$ is an $\varepsilon$-spanning set for $d$ if
$\forall x, \exists a \in A, d(a, x) < \varepsilon$. -/
def IsEpsSpanningSet {X : Type u} (d : X → X → ℝ) (ε : ℝ) (A : Set X) : Prop :=
  ∀ x : X, ∃ a ∈ A, d a x < ε

/-- Definitional formula for `IsEpsSpanningSet`. -/
theorem isEpsSpanningSet_def {X : Type u} (d : X → X → ℝ) (ε : ℝ) (A : Set X) :
    IsEpsSpanningSet d ε A = ∀ x : X, ∃ a ∈ A, d a x < ε := rfl

/-- Equivalence characterization of `IsEpsSpanningSet`. -/
@[simp, grind =] theorem isEpsSpanningSet_iff {X : Type u} {d : X → X → ℝ} {ε : ℝ} {A : Set X} :
    IsEpsSpanningSet d ε A ↔ ∀ x : X, ∃ a ∈ A, d a x < ε := Iff.rfl

/-- Minimum cardinality in $\mathbb{N}$ of a finite $\varepsilon$-spanning set for $(X, d)$. -/
noncomputable def spanEps {X : Type u} (d : X → X → ℝ) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset X, IsEpsSpanningSet d ε (A : Set X) ∧ A.card = k}

/-- Definitional formula for `spanEps`. -/
theorem spanEps_def {X : Type u} (d : X → X → ℝ) (ε : ℝ) :
    spanEps d ε = sInf {k : ℕ | ∃ A : Finset X, IsEpsSpanningSet d ε (A : Set X) ∧ A.card = k} :=
  rfl

/-- A set map $f : X \to B$ is an $\varepsilon$-partition for $d$ if $f(x) = f(x') \implies
d(x, x') \le \varepsilon$. -/
def IsEpsPartition {X : Type u} {B : Type v} (d : X → X → ℝ) (ε : ℝ) (f : X → B) : Prop :=
  ∀ x x' : X, f x = f x' → d x x' ≤ ε

/-- Definitional formula for `IsEpsPartition`. -/
theorem isEpsPartition_def {X : Type u} {B : Type v} (d : X → X → ℝ) (ε : ℝ) (f : X → B) :
    IsEpsPartition d ε f = ∀ x x' : X, f x = f x' → d x x' ≤ ε := rfl

/-- Equivalence characterization of `IsEpsPartition`. -/
@[simp, grind =] theorem isEpsPartition_iff {X : Type u} {B : Type v} {d : X → X → ℝ} {ε : ℝ}
    {f : X → B} : IsEpsPartition d ε f ↔ ∀ x x' : X, f x = f x' → d x x' ≤ ε := Iff.rfl

/-- Minimum target cardinality in $\mathbb{N}$ of a finite $\varepsilon$-partition for
$(X, d)$. -/
noncomputable def partEps {X : Type u} (d : X → X → ℝ) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ f : X → Fin k, IsEpsPartition d ε f}

/-- Definitional formula for `partEps`. -/
theorem partEps_def {X : Type u} (d : X → X → ℝ) (ε : ℝ) :
    partEps d ε = sInf {k : ℕ | ∃ f : X → Fin k, IsEpsPartition d ε f} := rfl

/-- Existence of a finite $\varepsilon$-spanning set on a compact space for $\varepsilon > 0$. -/
theorem exists_finset_isEpsSpanningSet {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset X, IsEpsSpanningSet d ε (A : Set X) := by
  have hBo : ∀ a : X, IsOpen {x : X | d a x < ε} := fun a ↦
    isOpen_lt (hd.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
  obtain ⟨A, hAcov⟩ := isCompact_univ.elim_finite_subcover (fun a ↦ {x : X | d a x < ε}) hBo
    fun x _ ↦ mem_iUnion.mpr ⟨x, by change d x x < ε; rw [hd.dist_self]; exact hε⟩
  exact ⟨A, fun x ↦ let ⟨a, haA, hax⟩ := mem_iUnion₂.mp (hAcov (mem_univ x)); ⟨a, haA, hax⟩⟩

/-- Attainment of `spanEps d ε` on a compact space for $\varepsilon > 0$. -/
theorem exists_finset_isEpsSpanningSet_card_eq {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset X, IsEpsSpanningSet d ε (A : Set X) ∧ A.card = spanEps d ε := by
  obtain ⟨A₀, hA₀⟩ := exists_finset_isEpsSpanningSet hd hε
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ A : Finset X, IsEpsSpanningSet d ε (A : Set X) ∧ A.card = k})
    ⟨A₀.card, A₀, hA₀, rfl⟩

/-- Any finite $\varepsilon$-spanning subset bounds `spanEps d ε`. -/
theorem spanEps_le_card_of_isEpsSpanningSet {X : Type u} {d : X → X → ℝ} {ε : ℝ} {A : Finset X}
    (hA : IsEpsSpanningSet d ε (A : Set X)) : spanEps d ε ≤ A.card := Nat.sInf_le ⟨A, hA, rfl⟩

/-- Positivity `0 < spanEps d ε` on a nonempty compact space for $\varepsilon > 0$. -/
theorem spanEps_pos {X : Type u} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε : ℝ} (hε : 0 < ε) :
    0 < spanEps d ε := by
  obtain ⟨A, hA, hcard⟩ := exists_finset_isEpsSpanningSet_card_eq hd hε
  obtain ⟨a, ha, _⟩ := hA ‹Nonempty X›.some
  exact hcard ▸ Finset.card_pos.mpr ⟨a, ha⟩

/-- Any $\varepsilon$-partition into a finite type $B$ bounds `partEps d ε` by
`Fintype.card B`. -/
theorem partEps_le_card_of_isEpsPartition {X : Type u} {B : Type v} [Fintype B]
    {d : X → X → ℝ} {ε : ℝ} {f : X → B} (hf : IsEpsPartition d ε f) :
    partEps d ε ≤ Fintype.card B := by
  let e := Fintype.equivFin B
  exact Nat.sInf_le ⟨e ∘ f, fun x x' h ↦ hf x x' (e.injective h)⟩

/-- Upper sandwich bound $\mathrm{part}_\varepsilon(X, d) \le \mathrm{span}_{\varepsilon/2}(X, d)$
on compact spaces for $\varepsilon > 0$. -/
theorem partEps_le_spanEps_half {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε : ℝ} (hε : 0 < ε) :
    partEps d ε ≤ spanEps d (ε / 2) := by
  classical
  obtain ⟨A, hA, hcard⟩ := exists_finset_isEpsSpanningSet_card_eq hd (half_pos hε)
  choose g hg_mem hg_lt using hA
  have hf : IsEpsPartition d ε (fun x : X ↦ (⟨g x, hg_mem x⟩ : A)) := fun x x' hxx' ↦ by
    have heq : g x = g x' := congr_arg Subtype.val hxx'
    have h1 : d x (g x) < ε / 2 := by rw [hd.dist_comm]; exact hg_lt x
    have h2 : d (g x) x' < ε / 2 := by rw [heq]; exact hg_lt x'
    linarith [hd.dist_triangle x (g x) x']
  exact (partEps_le_card_of_isEpsPartition hf).trans_eq ((Fintype.card_coe A).trans hcard)

/-- Attainment of `partEps d ε` by $f : X \to \mathrm{Fin}(\mathrm{partEps}\,d\,\varepsilon)$
on a compact space for $\varepsilon > 0$. -/
theorem exists_isEpsPartition_fin_partEps {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : X → Fin (partEps d ε), IsEpsPartition d ε f := by
  obtain ⟨A, hA⟩ := exists_finset_isEpsSpanningSet hd (half_pos hε)
  choose g hg_mem hg_lt using hA
  let e := Fintype.equivFin A
  refine Nat.sInf_mem (s := {k : ℕ | ∃ f : X → Fin k, IsEpsPartition d ε f})
    ⟨Fintype.card A, e ∘ fun x ↦ ⟨g x, hg_mem x⟩, fun x x' h ↦ ?_⟩
  have heq : g x = g x' := congr_arg Subtype.val (e.injective h)
  have h1 : d x (g x) < ε / 2 := by rw [hd.dist_comm]; exact hg_lt x
  have h2 : d (g x) x' < ε / 2 := by rw [heq]; exact hg_lt x'
  linarith [hd.dist_triangle x (g x) x']

/-- Positivity `0 < partEps d ε` on a nonempty compact space for $\varepsilon > 0$. -/
theorem partEps_pos {X : Type u} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε : ℝ} (hε : 0 < ε) :
    0 < partEps d ε := by
  obtain ⟨f, _⟩ := exists_isEpsPartition_fin_partEps hd hε
  exact Fin.pos (f ‹Nonempty X›.some)

/-- On an empty space, `partEps d ε = 0`. -/
theorem partEps_of_isEmpty {X : Type u} [IsEmpty X] (d : X → X → ℝ) (ε : ℝ) :
    partEps d ε = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨IsEmpty.elim ‹IsEmpty X›, fun x ↦ isEmptyElim x⟩)

/-- Lower sandwich bound $\mathrm{span}_{\varepsilon'}(X, d) \le \mathrm{part}_\varepsilon(X, d)$
for $0 < \varepsilon < \varepsilon'$ on compact spaces. -/
theorem spanEps_le_partEps_of_lt {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε ε' : ℝ}
    (hε : 0 < ε) (hε' : ε < ε') : spanEps d ε' ≤ partEps d ε := by
  classical
  obtain ⟨f, hf⟩ := exists_isEpsPartition_fin_partEps hd hε
  let S : Finset (Fin (partEps d ε)) := Finset.univ.filter fun b ↦ ∃ x : X, f x = b
  choose rep hrep using fun b (hb : b ∈ S) ↦ (Finset.mem_filter.mp hb).2
  let A : Finset X := S.attach.image fun b ↦ rep b.1 b.2
  have hspan : IsEpsSpanningSet d ε' (A : Set X) := fun x ↦ by
    have hfx : f x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩
    exact ⟨rep (f x) hfx,
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨f x, hfx⟩, Finset.mem_attach _ _, rfl⟩),
      (hf _ _ (hrep (f x) hfx)).trans_lt hε'⟩
  exact (spanEps_le_card_of_isEpsSpanningSet hspan).trans
    (Finset.card_image_le.trans ((Finset.card_attach).trans_le
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _))))

/-- **Sharp spanning-partition sandwich**: for $0 < \varepsilon < \varepsilon'$,
$\mathrm{span}_{\varepsilon'}(X, d) \le \mathrm{part}_\varepsilon(X, d) \le
\mathrm{span}_{\varepsilon/2}(X, d)$. -/
theorem spanEps_gt_le_partEps_and_partEps_le_spanEps_half {X : Type u} [TopologicalSpace X]
    [CompactSpace X] {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε ε' : ℝ}
    (hε : 0 < ε) (hε' : ε < ε') :
    spanEps d ε' ≤ partEps d ε ∧ partEps d ε ≤ spanEps d (ε / 2) :=
  ⟨spanEps_le_partEps_of_lt hd hε hε', partEps_le_spanEps_half hd hε⟩

/-- Scale antitonicity of `partEps d` on compact spaces for
$0 < \varepsilon_1 \le \varepsilon_2$. -/
theorem partEps_anti {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) : partEps d ε₂ ≤ partEps d ε₁ := by
  obtain ⟨f, hf⟩ := exists_isEpsPartition_fin_partEps hd hε₁
  exact (partEps_le_card_of_isEpsPartition fun x x' h ↦ (hf x x' h).trans hε).trans_eq
    (Fintype.card_fin _)

/-- Scale antitonicity of `spanEps d` on compact spaces for
$0 < \varepsilon_1 \le \varepsilon_2$. -/
theorem spanEps_anti {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) : spanEps d ε₂ ≤ spanEps d ε₁ := by
  obtain ⟨A, hA, hcard⟩ := exists_finset_isEpsSpanningSet_card_eq hd hε₁
  exact (spanEps_le_card_of_isEpsSpanningSet fun x ↦
    let ⟨a, ha, hlt⟩ := hA x; ⟨a, ha, hlt.trans_le hε⟩).trans_eq hcard

/-- Pullback monotonicity of `partEps` along any map $g : X \to Y$ with $d_Y(g x, g x') \le \delta
\implies d_X(x, x') \le \varepsilon$. -/
theorem partEps_le_of_imp_le {X : Type u} {Y : Type v} [TopologicalSpace Y] [CompactSpace Y]
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} (hdY : TopologicalSpace.IsCompatibleMetric dY)
    {ε δ : ℝ} (hδ : 0 < δ) {g : X → Y}
    (himp : ∀ x x' : X, dY (g x) (g x') ≤ δ → dX x x' ≤ ε) :
    partEps dX ε ≤ partEps dY δ := by
  obtain ⟨f, hf⟩ := exists_isEpsPartition_fin_partEps hdY hδ
  exact (partEps_le_card_of_isEpsPartition (f := f ∘ g) fun x x' h ↦
    himp x x' (hf (g x) (g x') h)).trans_eq (Fintype.card_fin _)

/-- The $0$–$1$ indicator distance on a discrete space with decidable equality is a compatible
metric. -/
theorem isCompatibleMetric_discrete_indicator {α : Type u} [TopologicalSpace α]
    [DiscreteTopology α] [DecidableEq α] :
    TopologicalSpace.IsCompatibleMetric (fun x y : α ↦ if x = y then (0 : ℝ) else 1) where
  nonneg _ _ := by split_ifs <;> norm_num
  dist_self _ := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
  eq_of_dist_eq_zero h := by by_contra hne; simp [hne] at h
  isOpen_iff s := by
    simp only [isOpen_discrete, true_iff]
    refine fun x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    obtain rfl : y = x := by by_contra hne; simp [hne] at hy; linarith
    exact hx

/-- On a compact space, if $f, g : X \times X \to \mathbb{R}$ are continuous and $g > 0$
whenever $f \ge \varepsilon$, then $g(x, x') < \delta \implies f(x, x') < \varepsilon$ for some
$\delta > 0$. -/
theorem exists_pos_forall_lt_of_compact_continuous {X : Type u} [TopologicalSpace X]
    [CompactSpace X] {f g : X → X → ℝ}
    (hf : Continuous fun p : X × X ↦ f p.1 p.2)
    (hg : Continuous fun p : X × X ↦ g p.1 p.2) {ε : ℝ}
    (hpos : ∀ x x' : X, ε ≤ f x x' → 0 < g x x') :
    ∃ δ > 0, ∀ x x' : X, g x x' < δ → f x x' < ε := by
  let C : Set (X × X) := {p : X × X | ε ≤ f p.1 p.2}
  have hC : IsCompact C := (isClosed_le continuous_const hf).isCompact
  rcases C.eq_empty_or_nonempty with hC_emp | hC_ne
  · refine ⟨1, zero_lt_one, fun x x' _ ↦ lt_of_not_ge fun hge ↦ ?_⟩
    have hmem : (x, x') ∈ C := hge
    rw [hC_emp] at hmem
    exact hmem.elim
  · obtain ⟨p₀, hp₀, hmin⟩ := hC.exists_isMinOn hC_ne hg.continuousOn
    exact ⟨g p₀.1 p₀.2, hpos p₀.1 p₀.2 hp₀, fun x x' hlt ↦
      lt_of_not_ge fun hge ↦ hlt.not_ge (isMinOn_iff.mp hmin (x, x') hge)⟩

/-- **Boundary counterexample on `Bool` at $\varepsilon = 1$**: under the discrete $0$–$1$ metric,
`partEps d 1 = 1` whereas `spanEps d 1 = 2`, refuting `spanEps d 1 ≤ partEps d 1`. -/
theorem exists_compact_partEps_lt_spanEps :
    let d : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
    TopologicalSpace.IsCompatibleMetric d ∧ partEps d 1 = 1 ∧ spanEps d 1 = 2 ∧
      ¬ (spanEps d 1 ≤ partEps d 1) := by
  dsimp only
  let d : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  have hd : TopologicalSpace.IsCompatibleMetric d := isCompatibleMetric_discrete_indicator
  have hpart : partEps d 1 = 1 := le_antisymm
    ((partEps_le_card_of_isEpsPartition (f := fun _ : Bool ↦ ()) fun _ _ _ ↦ by
      dsimp [d]; split_ifs <;> norm_num).trans_eq Fintype.card_unit)
    (partEps_pos hd zero_lt_one)
  have hspan : spanEps d 1 = 2 := by
    refine le_antisymm ((spanEps_le_card_of_isEpsSpanningSet (A := Finset.univ) fun x ↦
      ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x), by simp [d]⟩).trans_eq (by decide)) ?_
    obtain ⟨A, hA, hcard⟩ := exists_finset_isEpsSpanningSet_card_eq hd zero_lt_one
    have huniv : A = Finset.univ := Finset.ext fun b ↦ ⟨fun _ ↦ Finset.mem_univ b, fun _ ↦ by
      obtain ⟨a, haA, hlt⟩ := hA b
      obtain rfl : a = b := by by_contra hne; simp [d, hne] at hlt
      exact haA⟩
    rw [← hcard, huniv]; decide
  refine ⟨hd, hpart, hspan, ?_⟩; rw [hpart, hspan]; omega

end SpanningAndPartitions

/-! ### Section 3.1 & 3.2: Homeomorphism topological entropy via partitions and spanning sets -/

section HomeoEntropy

/-- **Discrete-time partition submultiplicativity**:
$\mathrm{part}_\varepsilon(X, d^T_{n+m}) \le \mathrm{part}_\varepsilon(X, d^T_n) \cdot
\mathrm{part}_\varepsilon(X, d^T_m)$. -/
theorem partEps_dynDist_add_le {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    partEps (Dynamics.dynDist T d (n + m)) ε ≤
      partEps (Dynamics.dynDist T d n) ε * partEps (Dynamics.dynDist T d m) ε := by
  obtain ⟨fn, hfn⟩ := exists_isEpsPartition_fin_partEps (hd.dynDist hT hn) hε
  obtain ⟨fm, hfm⟩ := exists_isEpsPartition_fin_partEps (hd.dynDist hT hm) hε
  have hg : IsEpsPartition (Dynamics.dynDist T d (n + m)) ε (fun x ↦ (fn x, fm (T^[n] x))) :=
    fun x x' h ↦ by
      rw [Dynamics.dynDist_add_eq_max T d hn hm]
      exact max_le (hfn x x' (congr_arg Prod.fst h))
        (hfm (T^[n] x) (T^[n] x') (congr_arg Prod.snd h))
  exact (partEps_le_card_of_isEpsPartition hg).trans_eq (by simp)

/-- Two-sided `Finset.Ico` form of discrete-time partition submultiplicativity. -/
theorem partEps_dynDistFinset_Ico_add_le {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    partEps (Dynamics.dynDistFinset T d (Finset.Ico 0 ((n + m : ℕ) : ℤ))) ε ≤
      partEps (Dynamics.dynDistFinset T d (Finset.Ico 0 (n : ℤ))) ε *
        partEps (Dynamics.dynDistFinset T d (Finset.Ico 0 (m : ℤ))) ε := by
  rw [Dynamics.dynDistFinset_Ico_zero_eq_dynDist T d (Nat.add_pos_left hn m),
    Dynamics.dynDistFinset_Ico_zero_eq_dynDist T d hn,
    Dynamics.dynDistFinset_Ico_zero_eq_dynDist T d hm]
  exact partEps_dynDist_add_le T.continuous hd hε hn hm

/-- Scale-$\varepsilon$ partition entropy
$\inf_{n \ge 1} \frac{1}{n} \log \mathrm{part}_\varepsilon(X, d^T_n) \in \mathbb{R}$. -/
noncomputable def partScaleEntropy {X : Type u} (T : X → X) (d : X → X → ℝ) (ε : ℝ) : ℝ :=
  sInf ((fun n : ℕ ↦ Real.log (partEps (Dynamics.dynDist T d n) ε : ℝ) / (n : ℝ)) '' Ici 1)

/-- Definitional formula for `partScaleEntropy`. -/
theorem partScaleEntropy_def {X : Type u} (T : X → X) (d : X → X → ℝ) (ε : ℝ) :
    partScaleEntropy T d ε =
      sInf ((fun n : ℕ ↦ Real.log (partEps (Dynamics.dynDist T d n) ε : ℝ) / (n : ℝ)) '' Ici 1) :=
  rfl

/-- Nonnegativity of `Real.log (k : ℝ)` for every natural number $k \in \mathbb{N}$. -/
theorem log_natCast_nonneg (k : ℕ) : 0 ≤ Real.log (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hpos)

/-- Upper bound `partScaleEntropy T d ε ≤ log (partEps (dynDist T d n) ε) / n` for $0 < n$. -/
theorem partScaleEntropy_le_div {X : Type u} (T : X → X) (d : X → X → ℝ) (ε : ℝ)
    {n : ℕ} (hn : 0 < n) :
    partScaleEntropy T d ε ≤ Real.log (partEps (Dynamics.dynDist T d n) ε : ℝ) / (n : ℝ) :=
  csInf_le ⟨0, fun _ ⟨k, _, hk⟩ ↦
    hk ▸ div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg k)⟩ ⟨n, hn, rfl⟩

/-- Nonnegativity of `partScaleEntropy T d ε`. -/
theorem partScaleEntropy_nonneg {X : Type u} (T : X → X) (d : X → X → ℝ) (ε : ℝ) :
    0 ≤ partScaleEntropy T d ε :=
  Real.sInf_nonneg fun _ ⟨k, _, hk⟩ ↦
    hk ▸ div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg k)

/-- **Fekete convergence of discrete partition entropy**:
$\frac{1}{n} \log \mathrm{part}_\varepsilon(X, d^T_n) \to \mathrm{partScaleEntropy}(T, d,
\varepsilon)$ as $n \to \infty$. -/
theorem tendsto_log_partEps_dynDist_div_atTop {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ Real.log (partEps (Dynamics.dynDist T d n) ε : ℝ) / (n : ℝ)) atTop
      (𝓝 (partScaleEntropy T d ε)) := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hzero : ∀ n : ℕ, partEps (Dynamics.dynDist T d n) ε = 0 :=
      fun n ↦ partEps_of_isEmpty _ _
    have hse : partScaleEntropy T d ε = 0 := by
      simp [partScaleEntropy_def, hzero, Nonempty.image_const (nonempty_Ici (a := 1))]
    simp [hzero, hse]
  · let u : ℕ → ℝ := fun n ↦
      if 0 < n then Real.log (partEps (Dynamics.dynDist T d n) ε : ℝ) else 0
    have hu_sub : Subadditive u := fun m n ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [u]
      rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [u]
      simp only [u, hm, hn, Nat.add_pos_left hm n, ↓reduceIte]
      have hpm : 0 < (partEps (Dynamics.dynDist T d m) ε : ℝ) :=
        Nat.cast_pos.mpr (partEps_pos (hd.dynDist hT hm) hε)
      have hpn : 0 < (partEps (Dynamics.dynDist T d n) ε : ℝ) :=
        Nat.cast_pos.mpr (partEps_pos (hd.dynDist hT hn) hε)
      have hpmn : 0 < (partEps (Dynamics.dynDist T d (m + n)) ε : ℝ) :=
        Nat.cast_pos.mpr (partEps_pos (hd.dynDist hT (Nat.add_pos_left hm n)) hε)
      rw [← Real.log_mul hpm.ne' hpn.ne']
      exact Real.log_le_log hpmn (by exact_mod_cast partEps_dynDist_add_le hT hd hε hm hn)
    have hbdd : BddBelow (range fun n : ℕ ↦ u n / (n : ℝ)) := ⟨0, by
      rintro _ ⟨n, rfl⟩; dsimp [u]; split_ifs
      exacts [div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg n), by simp]⟩
    have hlim_eq : hu_sub.lim = partScaleEntropy T d ε := by
      rw [Subadditive.lim, partScaleEntropy_def]; congr 1; ext y; simp only [mem_image, mem_Ici]
      exact ⟨fun ⟨n, hn, hy⟩ ↦ ⟨n, hn, by simpa [u, show 0 < n by omega] using hy⟩,
        fun ⟨n, hn, hy⟩ ↦ ⟨n, hn, by simpa [u, show 0 < n by omega] using hy⟩⟩
    exact (hlim_eq ▸ hu_sub.tendsto_lim hbdd).congr'
      ((eventually_gt_atTop 0).mono fun n hn ↦ by simp [u, hn])

/-- Scale antitonicity of `partScaleEntropy T d` for $0 < \varepsilon_1 \le \varepsilon_2$. -/
theorem partScaleEntropy_anti {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    partScaleEntropy T d ε₂ ≤ partScaleEntropy T d ε₁ := by
  refine le_of_tendsto_of_tendsto
    (tendsto_log_partEps_dynDist_div_atTop hT hd (hε₁.trans_le hε))
    (tendsto_log_partEps_dynDist_div_atTop hT hd hε₁) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rcases isEmpty_or_nonempty X with _ | _
  · simp [partEps_of_isEmpty]
  · exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (partEps_pos (hd.dynDist hT hn) (hε₁.trans_le hε)))
        (by exact_mod_cast partEps_anti (hd.dynDist hT hn) hε₁ hε))
      (Nat.cast_nonneg n)

/-- Scale-$\varepsilon$ upper spanning entropy $\limsup_{n \to \infty} \frac{1}{n} \log
\mathrm{span}_\varepsilon(X, d^T_n) \in \mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def spanScaleEntropy {X : Type u} (T : X → X) (d : X → X → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦
    ENNReal.ofReal (Real.log (spanEps (Dynamics.dynDist T d n) ε : ℝ) / (n : ℝ))) atTop

/-- Definitional formula for `spanScaleEntropy`. -/
theorem spanScaleEntropy_def {X : Type u} (T : X → X) (d : X → X → ℝ) (ε : ℝ) :
    spanScaleEntropy T d ε =
      limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (spanEps (Dynamics.dynDist T d n) ε : ℝ) / (n : ℝ))) atTop := rfl

/-- Scale antitonicity of `spanScaleEntropy T d` for $0 < \varepsilon_1 \le \varepsilon_2$. -/
theorem spanScaleEntropy_anti {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    spanScaleEntropy T d ε₂ ≤ spanScaleEntropy T d ε₁ := by
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
  rcases isEmpty_or_nonempty X with _ | _
  · have h0 : ∀ δ > 0, spanEps (Dynamics.dynDist T d n) δ = 0 := fun δ hδ ↦ by
      obtain ⟨A, _, hcard⟩ := exists_finset_isEpsSpanningSet_card_eq (hd.dynDist hT hn) hδ
      rw [← hcard, Finset.eq_empty_of_isEmpty A, Finset.card_empty]
    rw [h0 ε₂ (hε₁.trans_le hε), h0 ε₁ hε₁]
  · exact Real.log_le_log (Nat.cast_pos.mpr (spanEps_pos (hd.dynDist hT hn) (hε₁.trans_le hε)))
      (by exact_mod_cast spanEps_anti (hd.dynDist hT hn) hε₁ hε)

/-- **Topological entropy of a homeomorphism** via $\varepsilon$-partitions across all compatible
metrics $d$ on $X$ and scales $\varepsilon > 0$. -/
noncomputable def topEntropyHomeo {X : Type u} [TopologicalSpace X] (T : X ≃ₜ X) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ d : X → X → ℝ, TopologicalSpace.IsCompatibleMetric d ∧
    ∃ ε : ℝ, 0 < ε ∧ v = ENNReal.ofReal (partScaleEntropy (⇑T) d ε)}

/-- Definitional formula for `topEntropyHomeo`. -/
theorem topEntropyHomeo_def {X : Type u} [TopologicalSpace X] (T : X ≃ₜ X) :
    topEntropyHomeo T =
      sSup {v : ℝ≥0∞ | ∃ d : X → X → ℝ, TopologicalSpace.IsCompatibleMetric d ∧
        ∃ ε : ℝ, 0 < ε ∧ v = ENNReal.ofReal (partScaleEntropy (⇑T) d ε)} := rfl

private lemma partScaleEntropy_le_of_forall_le {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {d₁ d₂ : X → X → ℝ}
    (hd₁ : TopologicalSpace.IsCompatibleMetric d₁) (hd₂ : TopologicalSpace.IsCompatibleMetric d₂)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (himp : ∀ x x' : X, d₂ x x' ≤ δ → d₁ x x' ≤ ε) :
    partScaleEntropy T d₁ ε ≤ partScaleEntropy T d₂ δ := by
  refine le_of_tendsto_of_tendsto (tendsto_log_partEps_dynDist_div_atTop hT hd₁ hε)
    (tendsto_log_partEps_dynDist_div_atTop hT hd₂ hδ) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rcases isEmpty_or_nonempty X with _ | _
  · simp [partEps_of_isEmpty]
  · refine div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (partEps_pos (hd₁.dynDist hT hn) hε)) ?_)
      (Nat.cast_nonneg n)
    exact_mod_cast partEps_le_of_imp_le (hd₂.dynDist hT hn) hδ (g := id) fun x x' hle ↦
      (Dynamics.dynDist_le_iff hn).mpr fun i hi ↦
        himp _ _ ((Dynamics.dynDist_le_iff hn).mp hle i hi)

/-- **Metric independence of partition topological entropy** on compact spaces. -/
theorem topEntropyHomeo_eq_sSup_partScaleEntropy {X : Type u} [TopologicalSpace X]
    [CompactSpace X] (T : X ≃ₜ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) :
    topEntropyHomeo T =
      sSup ((fun ε : ℝ ↦ ENNReal.ofReal (partScaleEntropy (⇑T) d ε)) '' Ioi 0) := by
  refine le_antisymm (sSup_le ?_) (sSup_le fun _ ⟨ε, hε, h⟩ ↦ h ▸ le_sSup ⟨d, hd, ε, hε, rfl⟩)
  rintro _ ⟨d', hd', ε, hε, rfl⟩
  obtain ⟨δ, hδ, himp⟩ := hd'.exists_pos_forall_lt_of_compact hd hε
  exact (ENNReal.ofReal_le_ofReal
    (partScaleEntropy_le_of_forall_le T.continuous hd' hd hε (half_pos hδ)
      fun x x' h ↦ (himp x x' (h.trans_lt (half_lt_self hδ))).le)).trans
    (le_sSup ⟨δ / 2, half_pos hδ, rfl⟩)

/-- **Small-scale convergence of partition scale entropy** as $\varepsilon \to 0^+$. -/
theorem tendsto_partScaleEntropy_nhdsGT_zero {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) :
    Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (partScaleEntropy (⇑T) d ε))
      (𝓝[>] 0) (𝓝 (topEntropyHomeo T)) := by
  rw [topEntropyHomeo_eq_sSup_partScaleEntropy T hd]
  exact AntitoneOn.tendsto_nhdsGT
    (fun a ha _ _ hab ↦ ENNReal.ofReal_le_ofReal (partScaleEntropy_anti T.continuous hd ha hab))
    (OrderTop.bddAbove _)

/-- Sandwich comparison between `spanScaleEntropy` and `partScaleEntropy` for
$0 < \varepsilon < \varepsilon'$. -/
theorem spanScaleEntropy_le_and_partScaleEntropy_le_half {X : Type u} [TopologicalSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) {d : X → X → ℝ}
    (hd : TopologicalSpace.IsCompatibleMetric d) {ε ε' : ℝ} (hε : 0 < ε) (hε' : ε < ε') :
    spanScaleEntropy T d ε' ≤ ENNReal.ofReal (partScaleEntropy T d ε) ∧
      ENNReal.ofReal (partScaleEntropy T d ε) ≤ spanScaleEntropy T d (ε / 2) := by
  have hlim_eq : limsup (fun n : ℕ ↦
      ENNReal.ofReal (Real.log (partEps (Dynamics.dynDist T d n) ε : ℝ) / (n : ℝ))) atTop =
      ENNReal.ofReal (partScaleEntropy T d ε) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_log_partEps_dynDist_div_atTop hT hd hε)).limsup_eq
  rw [← hlim_eq, spanScaleEntropy_def, spanScaleEntropy_def]
  refine ⟨limsup_le_limsup ?_, limsup_le_limsup ?_⟩ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn <;>
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
  · rcases isEmpty_or_nonempty X with _ | _
    · obtain ⟨A, _, hcard⟩ := exists_finset_isEpsSpanningSet_card_eq (hd.dynDist hT hn)
        (hε.trans hε')
      rw [← hcard, Finset.eq_empty_of_isEmpty A, Finset.card_empty, partEps_of_isEmpty]
    · exact Real.log_le_log (Nat.cast_pos.mpr (spanEps_pos (hd.dynDist hT hn) (hε.trans hε')))
        (by exact_mod_cast spanEps_le_partEps_of_lt (hd.dynDist hT hn) hε hε')
  · rcases isEmpty_or_nonempty X with _ | _
    · obtain ⟨A, _, hcard⟩ := exists_finset_isEpsSpanningSet_card_eq (hd.dynDist hT hn)
        (half_pos hε)
      rw [← hcard, Finset.eq_empty_of_isEmpty A, Finset.card_empty, partEps_of_isEmpty]
    · exact Real.log_le_log (Nat.cast_pos.mpr (partEps_pos (hd.dynDist hT hn) hε))
        (by exact_mod_cast partEps_le_spanEps_half (hd.dynDist hT hn) hε)

/-- **Equivalence of Bowen spanning topological entropy and partition topological entropy**. -/
theorem topEntropyHomeo_eq_sSup_spanScaleEntropy {X : Type u} [TopologicalSpace X]
    [CompactSpace X] (T : X ≃ₜ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) :
    topEntropyHomeo T = sSup (spanScaleEntropy (⇑T) d '' Ioi 0) := by
  rw [topEntropyHomeo_eq_sSup_partScaleEntropy T hd]
  refine le_antisymm
    (sSup_le fun _ ⟨ε, hε, h⟩ ↦ h ▸
      (spanScaleEntropy_le_and_partScaleEntropy_le_half T.continuous hd hε
        (lt_two_mul_self hε)).2.trans (le_sSup ⟨ε / 2, half_pos hε, rfl⟩))
    (sSup_le fun _ ⟨ε', hε', h⟩ ↦ h ▸
      (spanScaleEntropy_le_and_partScaleEntropy_le_half T.continuous hd (half_pos hε')
        (half_lt_self hε')).1.trans (le_sSup ⟨ε' / 2, half_pos hε', rfl⟩))

/-- **Small-scale convergence of Bowen spanning scale entropy** as $\varepsilon \to 0^+$. -/
theorem tendsto_spanScaleEntropy_nhdsGT_zero {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) :
    Tendsto (spanScaleEntropy (⇑T) d) (𝓝[>] 0) (𝓝 (topEntropyHomeo T)) := by
  rw [topEntropyHomeo_eq_sSup_spanScaleEntropy T hd]
  exact AntitoneOn.tendsto_nhdsGT
    (fun a ha _ _ hab ↦ spanScaleEntropy_anti T.continuous hd ha hab) (OrderTop.bddAbove _)

private lemma spanEps_dist_eq_metricSpanMincard {X : Type u} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    (spanEps (Dynamics.dynDist T dist n) ε : ℕ∞) = Dynamics.metricSpanMincard T Set.univ n ε := by
  have hequiv : ∀ A : Finset X, IsEpsSpanningSet (Dynamics.dynDist T dist n) ε (A : Set X) ↔
      Dynamics.IsMetricSpanning T Set.univ n ε (A : Set X) := fun A ↦ by
    simp only [isEpsSpanningSet_iff, Dynamics.isMetricSpanning_iff, mem_univ, true_implies,
      Dynamics.mem_bowenBall_iff, Dynamics.dynDist_lt_iff hn]
    exact forall_congr' fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun _ _ ↦ by rw [dist_comm]
  obtain ⟨A₀, hA₀, hcard₀⟩ := exists_finset_isEpsSpanningSet_card_eq
    (TopologicalSpace.isCompatibleMetric_dist.dynDist hT hn) hε
  exact le_antisymm
    (le_iInf₂ fun A hA ↦
      Nat.cast_le.mpr (spanEps_le_card_of_isEpsSpanningSet ((hequiv A).mpr hA)))
    (hcard₀ ▸ iInf₂_le A₀ ((hequiv A₀).mp hA₀))

private lemma toEReal_topEntropyHomeo_eq_coverEntropy_metric {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] (T : X ≃ₜ X) :
    (topEntropyHomeo T).toEReal = Dynamics.coverEntropy (⇑T) Set.univ := by
  have hd : TopologicalSpace.IsCompatibleMetric (dist : X → X → ℝ) :=
    TopologicalSpace.isCompatibleMetric_dist
  have hpart_lim : Tendsto (fun ε : ℝ ↦ (ENNReal.ofReal (partScaleEntropy (⇑T) dist ε)).toEReal)
      (𝓝[>] 0) (𝓝 (topEntropyHomeo T).toEReal) :=
    continuous_coe_ennreal_ereal.continuousAt.tendsto.comp
      (tendsto_partScaleEntropy_nhdsGT_zero T hd)
  have hspan_lim := Dynamics.tendsto_metricSpan_coverEntropy (⇑T) Set.univ
  have hsnd : ∀ {ε : ℝ}, 0 < ε →
      ExpGrowth.expGrowthSup
          (fun n ↦ (Dynamics.metricSpanMincard (⇑T) Set.univ n (2 * ε) : ℝ≥0∞)) ≤
        (ENNReal.ofReal (partScaleEntropy (⇑T) dist ε)).toEReal ∧
      (ENNReal.ofReal (partScaleEntropy (⇑T) dist ε)).toEReal ≤
        ExpGrowth.expGrowthSup
          (fun n ↦ (Dynamics.metricSpanMincard (⇑T) Set.univ n (ε / 2) : ℝ≥0∞)) :=
    fun {ε} hε ↦ by
      have hp_eq : (ENNReal.ofReal (partScaleEntropy (⇑T) dist ε)).toEReal =
          limsup (fun n : ℕ ↦
            ((Real.log (partEps (Dynamics.dynDist (⇑T) dist n) ε : ℝ) / (n : ℝ) : ℝ) : EReal))
            atTop := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (partScaleEntropy_nonneg (⇑T) dist ε)]
        exact (EReal.tendsto_coe.mpr
          (tendsto_log_partEps_dynDist_div_atTop T.continuous hd hε)).limsup_eq.symm
      have heq_span : ∀ {δ : ℝ}, 0 < δ →
          ExpGrowth.expGrowthSup
              (fun n ↦ (Dynamics.metricSpanMincard (⇑T) Set.univ n δ : ℝ≥0∞)) =
            limsup (fun n : ℕ ↦
              ((Real.log (spanEps (Dynamics.dynDist (⇑T) dist n) δ : ℝ) / (n : ℝ) : ℝ) : EReal))
              atTop := fun {δ} hδ ↦ by
        rw [ExpGrowth.expGrowthSup]
        refine Filter.limsup_congr <| (eventually_gt_atTop 0).mono fun n hn ↦ ?_
        have hs_pos : 0 < spanEps (Dynamics.dynDist (⇑T) dist n) δ :=
          spanEps_pos (hd.dynDist T.continuous hn) hδ
        rw [← spanEps_dist_eq_metricSpanMincard T.continuous hn hδ, ENat.toENNReal_coe,
          ← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr hs_pos),
          EReal.coe_div, EReal.coe_natCast]
      rw [hp_eq, heq_span (mul_pos two_pos hε), heq_span (half_pos hε)]
      refine ⟨limsup_le_limsup ?_, limsup_le_limsup ?_⟩
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hc : (spanEps (Dynamics.dynDist (⇑T) dist n) (2 * ε) : ℝ) ≤
            partEps (Dynamics.dynDist (⇑T) dist n) ε := by
          exact_mod_cast spanEps_le_partEps_of_lt (hd.dynDist T.continuous hn) hε
            (lt_two_mul_self hε)
        exact EReal.coe_le_coe_iff.mpr <| div_le_div_of_nonneg_right
          (Real.log_le_log (Nat.cast_pos.mpr (spanEps_pos (hd.dynDist T.continuous hn)
            (mul_pos two_pos hε))) hc) (Nat.cast_nonneg n)
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hc : (partEps (Dynamics.dynDist (⇑T) dist n) ε : ℝ) ≤
            spanEps (Dynamics.dynDist (⇑T) dist n) (ε / 2) := by
          exact_mod_cast partEps_le_spanEps_half (hd.dynDist T.continuous hn) hε
        exact EReal.coe_le_coe_iff.mpr <| div_le_div_of_nonneg_right
          (Real.log_le_log (Nat.cast_pos.mpr (partEps_pos (hd.dynDist T.continuous hn) hε)) hc)
          (Nat.cast_nonneg n)
  have hmul2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
        Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦ mul_pos two_pos hε⟩
  have hdiv2 : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using
          (((continuous_id : Continuous fun x : ℝ ↦ x).div_const 2).tendsto 0).mono_left
            nhdsWithin_le_nhds,
        Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦ half_pos hε⟩
  exact le_antisymm
    (le_of_tendsto_of_tendsto hpart_lim (hspan_lim.comp hdiv2)
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦ (hsnd hε).2))
    (le_of_tendsto_of_tendsto (hspan_lim.comp hmul2) hpart_lim
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦ (hsnd hε).1))

/-- **Exact bridge to `Dynamics.coverEntropy`** on nonempty compact metrizable uniform spaces. -/
theorem toEReal_topEntropyHomeo_eq_coverEntropy {X : Type u} [UniformSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [Nonempty X] (T : X ≃ₜ X) :
    (topEntropyHomeo T).toEReal = Dynamics.coverEntropy (⇑T) Set.univ := by
  let m : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hunif : ‹UniformSpace X› = m.toUniformSpace := unique_uniformity_of_compact rfl rfl
  exact (@toEReal_topEntropyHomeo_eq_coverEntropy_metric X m ‹_› ‹_› T).trans
    (congrArg (fun u' ↦ @Dynamics.coverEntropy X u' (⇑T) Set.univ) hunif.symm)

end HomeoEntropy

end Papers.arxiv_2602_22643
