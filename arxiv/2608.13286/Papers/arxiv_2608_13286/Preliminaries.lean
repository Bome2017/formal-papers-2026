module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hezekiah Seun Adewinbi, Oluwatosin Temitope
   Mewomo, "Fixed Point Theorems for Hardy--Rogers Type Multivalued Mappings in b-Metric
   Spaces", arXiv:2608.13286 (v2), https://arxiv.org/abs/2608.13286v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.Contraction
public import PaperLib.Topology.BMetricSpace.Lipschitz
public import PaperLib.Topology.FixedPoint.MultivaluedPicard
public import Mathlib.Order.LiminfLimsup

import Mathlib.Tactic

/-!
# Preliminaries on $b$-Metric Spaces and Generalized Hausdorff $b$-Metrics

This module formalizes Section 2 (and Definition 4.1) of Adewinbi and Mewomo
(`arXiv:2608.13286v2`) on top of the canonical $b$-metric and multivalued fixed-point carriers in
`PaperLib.Topology.BMetricSpace`, `PaperLib.Topology.FixedPoint.MultivaluedWellPosed`, and
`PaperLib.Topology.FixedPoint.MultivaluedPicard`:

1. **Multivalued families and fixed-point sets**: nonempty closed subsets $\mathcal{C}(X)$
   (`IsNonemptyClosedSet`), and via `PaperLib.Topology.FixedPoint.MultivaluedWellPosed`,
   multivalued fixed points $\mathrm{Fix}(T)$ (`Function.multivaluedFixedPoints`), strict fixed
   points $\mathrm{SFix}(T)$ (`Function.IsStrictMultivaluedFixedPt`,
   `Function.strictMultivaluedFixedPoints`), and the inclusion
   `Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints`.
2. **Generalized Hausdorff $b$-metric $H$ on $\mathcal{C}(X)$**: extended point-to-set distance
   (`ptSetEDist`), directed excess $\delta(A, B)$ (`directedExcessEDist`), and the generalized
   Hausdorff $b$-metric $H(A, B) \in [0, \infty]$ (`genHausdorffBDist`), together with exact
   agreement with `BMetric.hausdorffPompeiuDist` on nonempty closed bounded sets $\mathcal{CB}(X)$,
   definiteness, symmetry, the relaxed $b$-triangle inequality, and explicit pair-set formulas
   (`FiniteSetHelpers`).
3. **Continuity, $h$-upper semicontinuity, and selection/Cauchy lemmas**: `IsHContinuous`,
   `IsHUpperSemicontinuous` (Remark 2.10), selection bounds (Lemma 2.11), distance inequalities
   (Lemma 2.12), the Miculescu--Mihail Cauchy criterion (Lemma 2.13), and the snowflake $b$-metric
   construction (Example 2.2).

## Main declarations

- `IsNonemptyClosedSet`, `IsNonemptyClosedMap` (with canonical fixed-point sets
  `Function.multivaluedFixedPoints`, `Function.IsStrictMultivaluedFixedPt`,
  `Function.strictMultivaluedFixedPoints`, and
  `Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints` imported from
  `PaperLib.Topology.FixedPoint.MultivaluedWellPosed`).
- `ptSetEDist`, `directedExcessEDist`, `genHausdorffBDist`,
  `genHausdorffBDist_eq_ofReal_hausdorffPompeiuDist`, `genHausdorffBDist_eq_zero_iff`,
  `genHausdorffBDist_triangle`.
- `IsHContinuous`, `IsHUpperSemicontinuous`, `IsHContinuous.isHUpperSemicontinuous`.
- `exists_dist_le_mul_genHausdorffBDist`, `exists_dist_le_mul_of_le_ofReal`,
  `isCauchySeq_of_ratio_lt_one`, `snowflake_isBMetric`.
- `ptSetDist_pair`, `directedExcessEDist_pair_left`, `genHausdorffBDist_singleton_pair`,
  `genHausdorffBDist_pair_pair`, `isNonemptyClosedSet_pair`.

## Source correspondence

- `Adewinbi-Mewomo-04072026.tex`, Section 2 and Definition 4.1
  (`arXiv:2608.13286v2`):
  - Definition 2.1: `BMetric.IsBMetric`.
  - Example 2.2 (Snowflake): `snowflake_isBMetric`.
  - Definitions 2.3--2.6 (multivalued maps, Remark 2.4, $\mathrm{Fix}(T)$, generalized Hausdorff
    $b$-metric) & Remark 2.7: `IsNonemptyClosedSet`, `IsNonemptyClosedMap`,
    `Function.multivaluedFixedPoints`, `ptSetEDist`, `directedExcessEDist`, `genHausdorffBDist`,
    `genHausdorffBDist_eq_ofReal_hausdorffPompeiuDist`.
  - Definitions 2.8--2.9 & Remark 2.10:
    `IsHContinuous`, `IsHUpperSemicontinuous`, `IsHContinuous.isHUpperSemicontinuous`.
  - Lemma 2.11: `exists_dist_le_mul_genHausdorffBDist`,
    `exists_dist_le_mul_of_le_ofReal`.
  - Lemma 2.12: `ptSetDist_le_of_mem`,
    `ofReal_ptSetDist_le_genHausdorffBDist`, `genHausdorffBDist_triangle`, `ptSetDist_le_mul_add`.
  - Lemma 2.13: `isCauchySeq_of_ratio_lt_one`.
  - Definition 4.1 (strict fixed point): `Function.IsStrictMultivaluedFixedPt`,
    `Function.strictMultivaluedFixedPoints`,
    `Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13286

section ClosedFamilies

variable {X : Type*}

/-- A subset $A \subseteq X$ belongs to $\mathcal{C}(X)$ if it is nonempty and closed in the
topology induced by $d$. -/
def IsNonemptyClosedSet (d : X → X → ℝ) (A : Set X) : Prop :=
  A.Nonempty ∧ BMetric.IsClosedSet d A

/-- Definitional unfolding of `IsNonemptyClosedSet`. -/
lemma isNonemptyClosedSet_def (d : X → X → ℝ) (A : Set X) :
    IsNonemptyClosedSet d A = (A.Nonempty ∧ BMetric.IsClosedSet d A) := rfl

/-- Unfolding characterization of `IsNonemptyClosedSet`. -/
@[simp, grind =]
lemma isNonemptyClosedSet_iff {d : X → X → ℝ} {A : Set X} :
    IsNonemptyClosedSet d A ↔ A.Nonempty ∧ BMetric.IsClosedSet d A := Iff.rfl

/-- Every set in $\mathcal{C}(X)$ is nonempty. -/
lemma IsNonemptyClosedSet.nonempty {d : X → X → ℝ} {A : Set X} (hA : IsNonemptyClosedSet d A) :
    A.Nonempty := hA.1

/-- Every set in $\mathcal{C}(X)$ is closed in `BMetric.inducedTopology d`. -/
lemma IsNonemptyClosedSet.isClosedSet {d : X → X → ℝ} {A : Set X} (hA : IsNonemptyClosedSet d A) :
    BMetric.IsClosedSet d A := hA.2

/-- Every set in $\mathcal{CB}(X)$ (`BMetric.IsClosedBoundedSet d A`) lies in $\mathcal{C}(X)$. -/
lemma IsNonemptyClosedSet.of_isClosedBoundedSet {d : X → X → ℝ} {A : Set X}
    (hA : BMetric.IsClosedBoundedSet d A) : IsNonemptyClosedSet d A :=
  ⟨hA.nonempty, hA.isClosedSet⟩

/-- Every singleton $\{x\}$ in a $b$-metric space belongs to $\mathcal{C}(X)$. -/
lemma isNonemptyClosedSet_singleton {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) (x : X) :
    IsNonemptyClosedSet d ({x} : Set X) :=
  ⟨singleton_nonempty x, hd.isClosedSet_singleton x⟩

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ maps into $\mathcal{C}(X)$ if $T(x)$ is
nonempty and closed for every $x \in X$. -/
def IsNonemptyClosedMap (d : X → X → ℝ) (T : X → Set X) : Prop :=
  ∀ x, IsNonemptyClosedSet d (T x)

/-- Definitional unfolding of `IsNonemptyClosedMap`. -/
lemma isNonemptyClosedMap_def (d : X → X → ℝ) (T : X → Set X) :
    IsNonemptyClosedMap d T = (∀ x, IsNonemptyClosedSet d (T x)) := rfl

/-- Unfolding characterization of `IsNonemptyClosedMap`. -/
@[simp, grind =]
lemma isNonemptyClosedMap_iff {d : X → X → ℝ} {T : X → Set X} :
    IsNonemptyClosedMap d T ↔ ∀ x, IsNonemptyClosedSet d (T x) := Iff.rfl

/-- Every closed-bounded-valued mapping (`BMetric.IsClosedBoundedMap d T`) maps into
$\mathcal{C}(X)$. -/
lemma IsNonemptyClosedMap.of_isClosedBoundedMap {d : X → X → ℝ} {T : X → Set X}
    (hT : BMetric.IsClosedBoundedMap d T) : IsNonemptyClosedMap d T :=
  fun x ↦ IsNonemptyClosedSet.of_isClosedBoundedSet (hT x)

/-- Every singleton-valued map $x \mapsto \{f(x)\}$ on a $b$-metric space maps into
$\mathcal{C}(X)$. -/
lemma isNonemptyClosedMap_singleton {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    (f : X → X) : IsNonemptyClosedMap d (fun x ↦ ({f x} : Set X)) :=
  fun x ↦ isNonemptyClosedSet_singleton hd (f x)

end ClosedFamilies

section GeneralizedHausdorff

variable {X : Type*}

/-- Extended point-to-set distance $D_\infty(x, B) = \inf_{b \in B} d(x, b) \in [0, \infty]$. -/
noncomputable def ptSetEDist (d : X → X → ℝ) (x : X) (B : Set X) : ℝ≥0∞ :=
  ⨅ b ∈ B, ENNReal.ofReal (d x b)

/-- Definitional unfolding of `ptSetEDist`. -/
lemma ptSetEDist_def (d : X → X → ℝ) (x : X) (B : Set X) :
    ptSetEDist d x B = ⨅ b ∈ B, ENNReal.ofReal (d x b) := rfl

/-- Directed excess $\delta(A, B) = \sup_{a \in A} D(a, B) \in [0, \infty]$. -/
noncomputable def directedExcessEDist (d : X → X → ℝ) (A B : Set X) : ℝ≥0∞ :=
  ⨆ a ∈ A, ptSetEDist d a B

/-- Definitional unfolding of `directedExcessEDist`. -/
lemma directedExcessEDist_def (d : X → X → ℝ) (A B : Set X) :
    directedExcessEDist d A B = ⨆ a ∈ A, ptSetEDist d a B := rfl

/-- The generalized Hausdorff $b$-metric $H(A, B) = \max\{\delta(A, B), \delta(B, A)\} \in
[0, \infty]$ on subsets of $(X, d)$. -/
noncomputable def genHausdorffBDist (d : X → X → ℝ) (A B : Set X) : ℝ≥0∞ :=
  max (directedExcessEDist d A B) (directedExcessEDist d B A)

/-- Definitional unfolding of `genHausdorffBDist`. -/
lemma genHausdorffBDist_def (d : X → X → ℝ) (A B : Set X) :
    genHausdorffBDist d A B = max (directedExcessEDist d A B) (directedExcessEDist d B A) := rfl

/-- Symmetry of the generalized Hausdorff $b$-metric. -/
theorem genHausdorffBDist_symm (d : X → X → ℝ) (A B : Set X) :
    genHausdorffBDist d A B = genHausdorffBDist d B A :=
  max_comm _ _

/-- For nonempty $B \subseteq X$ in a $b$-metric space, `ptSetEDist d x B` equals
`ENNReal.ofReal (BMetric.ptSetDist d x B)`. -/
theorem ptSetEDist_eq_ofReal_ptSetDist {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    (x : X) {B : Set X} (hB : B.Nonempty) :
    ptSetEDist d x B = ENNReal.ofReal (BMetric.ptSetDist d x B) := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : BMetric.ptSetDist d x B < BMetric.ptSetDist d x B + (ε : ℝ) :=
      lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε)
    rcases hd.exists_dist_lt_of_ptSetDist_lt hB hlt with ⟨b, hbB, hxb⟩
    calc
      ptSetEDist d x B ≤ ENNReal.ofReal (d x b) := iInf₂_le b hbB
      _ ≤ ENNReal.ofReal (BMetric.ptSetDist d x B + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hxb.le
      _ = ENNReal.ofReal (BMetric.ptSetDist d x B) + ε := by
          rw [ENNReal.ofReal_add (hd.ptSetDist_nonneg x hB) (NNReal.coe_nonneg ε),
            ENNReal.ofReal_coe_nnreal]
  · refine le_iInf₂ fun b hbB ↦ ENNReal.ofReal_le_ofReal (hd.ptSetDist_le_of_mem x hbB)

/-- Upper-bound characterization of `directedExcessEDist d A B ≤ ENNReal.ofReal r` for nonempty
$B \subseteq X$ and $r \ge 0$. -/
theorem directedExcessEDist_le_ofReal_iff {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {A B : Set X} (hB : B.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    directedExcessEDist d A B ≤ ENNReal.ofReal r ↔ ∀ a ∈ A, BMetric.ptSetDist d a B ≤ r := by
  simp only [directedExcessEDist_def, iSup₂_le_iff, ptSetEDist_eq_ofReal_ptSetDist hd _ hB]
  refine forall₂_congr fun a _ ↦ ?_
  exact ENNReal.ofReal_le_ofReal_iff hr

/-- Upper-bound characterization of `genHausdorffBDist d A B ≤ ENNReal.ofReal r` for nonempty
$A, B \subseteq X$ and $r \ge 0$. -/
theorem genHausdorffBDist_le_ofReal_iff {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    genHausdorffBDist d A B ≤ ENNReal.ofReal r ↔
      (∀ a ∈ A, BMetric.ptSetDist d a B ≤ r) ∧ (∀ b ∈ B, BMetric.ptSetDist d b A ≤ r) := by
  rw [genHausdorffBDist_def, max_le_iff, directedExcessEDist_le_ofReal_iff hd hB hr,
    directedExcessEDist_le_ofReal_iff hd hA hr]

/-- For nonempty $d$-bounded sets $A, B \subseteq X$, `directedExcessEDist d A B` equals
`ENNReal.ofReal (sSup ((fun a ↦ BMetric.ptSetDist d a B) '' A))`. -/
theorem directedExcessEDist_eq_ofReal_sSup {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {A B : Set X} (hA : A.Nonempty) (hAbdd : BMetric.IsBoundedSet d A) (hB : B.Nonempty) :
    directedExcessEDist d A B =
      ENNReal.ofReal (sSup ((fun a ↦ BMetric.ptSetDist d a B) '' A)) := by
  have hnonneg : 0 ≤ sSup ((fun a ↦ BMetric.ptSetDist d a B) '' A) := by
    rcases hA with ⟨a₀, ha₀⟩
    exact (hd.ptSetDist_nonneg a₀ hB).trans
      (le_csSup (hd.bddAbove_image_ptSetDist hAbdd hB) ⟨a₀, ha₀, rfl⟩)
  have hbound :
      directedExcessEDist d A B ≤
        ENNReal.ofReal (sSup ((fun a ↦ BMetric.ptSetDist d a B) '' A)) := by
    rw [directedExcessEDist_le_ofReal_iff hd hB hnonneg]
    intro a ha
    exact le_csSup (hd.bddAbove_image_ptSetDist hAbdd hB) ⟨a, ha, rfl⟩
  have hne_top : directedExcessEDist d A B ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  refine le_antisymm hbound ((ENNReal.ofReal_le_iff_le_toReal hne_top).mpr ?_)
  rw [csSup_le_iff (hd.bddAbove_image_ptSetDist hAbdd hB) (hA.image _)]
  rintro _ ⟨a, haA, rfl⟩
  have hle : ENNReal.ofReal (BMetric.ptSetDist d a B) ≤ directedExcessEDist d A B := by
    rw [← ptSetEDist_eq_ofReal_ptSetDist hd a hB]
    exact le_iSup₂ (f := fun x (_ : x ∈ A) ↦ ptSetEDist d x B) a haA
  exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle

/-- On nonempty closed bounded subsets $A, B \in \mathcal{CB}(X)$, the generalized Hausdorff
$b$-metric `genHausdorffBDist d A B` agrees with
`ENNReal.ofReal (BMetric.hausdorffPompeiuDist d A B)`. -/
theorem genHausdorffBDist_eq_ofReal_hausdorffPompeiuDist {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {A B : Set X}
    (hA : BMetric.IsClosedBoundedSet d A) (hB : BMetric.IsClosedBoundedSet d B) :
    genHausdorffBDist d A B = ENNReal.ofReal (BMetric.hausdorffPompeiuDist d A B) := by
  rw [genHausdorffBDist_def,
    directedExcessEDist_eq_ofReal_sSup hd hA.nonempty hA.isBoundedSet hB.nonempty,
    directedExcessEDist_eq_ofReal_sSup hd hB.nonempty hB.isBoundedSet hA.nonempty,
    BMetric.hausdorffPompeiuDist_def, ENNReal.ofReal_max]

/-- Point-to-set distance monotonicity: $d(x, B) \le d(x, b)$ for any $b \in B$. -/
theorem ptSetDist_le_of_mem {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) (x : X)
    {B : Set X} {b : X} (hb : b ∈ B) : BMetric.ptSetDist d x B ≤ d x b :=
  hd.ptSetDist_le_of_mem x hb

/-- For nonempty $A, B \subseteq X$ and $x \in A$, $D(x, B) \le \delta(A, B) \le H(A, B)$. -/
theorem ofReal_ptSetDist_le_genHausdorffBDist {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {A B : Set X} (hB : B.Nonempty) {x : X} (hx : x ∈ A) :
    ENNReal.ofReal (BMetric.ptSetDist d x B) ≤ genHausdorffBDist d A B := by
  rw [← ptSetEDist_eq_ofReal_ptSetDist hd x hB]
  exact (le_iSup₂ (f := fun a (_ : a ∈ A) ↦ ptSetEDist d a B) x hx).trans (le_max_left _ _)

/-- Relaxed $b$-triangle inequality $D(x, A) \le s (d(x, y) + D(y, A))$ for nonempty
$A \subseteq X$. -/
theorem ptSetDist_le_mul_add {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) (x y : X)
    {A : Set X} (hA : A.Nonempty) :
    BMetric.ptSetDist d x A ≤ s * (d x y + BMetric.ptSetDist d y A) :=
  hd.ptSetDist_le_mul_add x y hA

/-- Self-distance vanishes: $H(A, A) = 0$ for any $A \subseteq X$. -/
theorem genHausdorffBDist_self {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) (A : Set X) :
    genHausdorffBDist d A A = 0 := by
  have hdir : directedExcessEDist d A A = 0 := by
    refine le_antisymm (iSup₂_le fun a ha ↦ ?_) zero_le
    rw [ptSetEDist_eq_ofReal_ptSetDist hd a ⟨a, ha⟩]
    have h0 : BMetric.ptSetDist d a A = 0 :=
      le_antisymm ((hd.ptSetDist_le_of_mem a ha).trans_eq (hd.self a))
        (hd.ptSetDist_nonneg a ⟨a, ha⟩)
    simp [h0]
  simp [genHausdorffBDist_def, hdir]

/-- Generalized Hausdorff $b$-metric between singletons equals `ENNReal.ofReal (d x y)`. -/
theorem genHausdorffBDist_singleton {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    (x y : X) :
    genHausdorffBDist d ({x} : Set X) ({y} : Set X) = ENNReal.ofReal (d x y) := by
  simp [genHausdorffBDist_def, directedExcessEDist_def, ptSetEDist_def, hd.symm y x]

/-- Definiteness on $\mathcal{C}(X)$: for $A, B \in \mathcal{C}(X)$, $H(A, B) = 0 \iff A = B$. -/
theorem genHausdorffBDist_eq_zero_iff {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {A B : Set X} (hA : IsNonemptyClosedSet d A) (hB : IsNonemptyClosedSet d B) :
    genHausdorffBDist d A B = 0 ↔ A = B := by
  constructor
  · intro h0
    have hle : genHausdorffBDist d A B ≤ ENNReal.ofReal 0 := by simp [h0]
    rw [genHausdorffBDist_le_ofReal_iff hd hA.nonempty hB.nonempty le_rfl] at hle
    refine Subset.antisymm (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · rw [hd.mem_iff_ptSetDist_eq_zero hB.nonempty hB.isClosedSet]
      exact le_antisymm (hle.1 a ha) (hd.ptSetDist_nonneg a hB.nonempty)
    · rw [hd.mem_iff_ptSetDist_eq_zero hA.nonempty hA.isClosedSet]
      exact le_antisymm (hle.2 b hb) (hd.ptSetDist_nonneg b hA.nonempty)
  · rintro rfl
    exact genHausdorffBDist_self hd A

/-- Relaxed $b$-triangle inequality $H(A, C) \le s (H(A, B) + H(B, C))$ on nonempty subsets
$A, B, C \subseteq X$. -/
theorem genHausdorffBDist_triangle {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {A B C : Set X} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    genHausdorffBDist d A C ≤
      ENNReal.ofReal s * (genHausdorffBDist d A B + genHausdorffBDist d B C) := by
  have dir : ∀ {U V W : Set X}, U.Nonempty → V.Nonempty → W.Nonempty →
      directedExcessEDist d U W ≤
        ENNReal.ofReal s * (genHausdorffBDist d U V + genHausdorffBDist d V W) := by
    intro U V W _ hV hW
    rw [directedExcessEDist_def, iSup₂_le_iff]
    intro u hu
    by_cases htop : genHausdorffBDist d U V + genHausdorffBDist d V W = ⊤
    · rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hd.pos))]
      exact le_top
    · rcases ENNReal.add_ne_top.mp htop with ⟨hUV_ne, hVW_ne⟩
      have huV_le : BMetric.ptSetDist d u V ≤ (genHausdorffBDist d U V).toReal := by
        rw [← ENNReal.ofReal_le_iff_le_toReal hUV_ne]
        exact ofReal_ptSetDist_le_genHausdorffBDist hd hV hu
      have hvW_le : ∀ v ∈ V, BMetric.ptSetDist d v W ≤ (genHausdorffBDist d V W).toReal := by
        intro v hv
        rw [← ENNReal.ofReal_le_iff_le_toReal hVW_ne]
        exact ofReal_ptSetDist_le_genHausdorffBDist hd hW hv
      have huW_le : BMetric.ptSetDist d u W ≤
          s * ((genHausdorffBDist d U V).toReal + (genHausdorffBDist d V W).toReal) := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hδ : 0 < ε / s := div_pos hε hd.pos
        have hlt : BMetric.ptSetDist d u V < (genHausdorffBDist d U V).toReal + ε / s :=
          lt_of_le_of_lt huV_le (by linarith)
        rcases hd.exists_dist_lt_of_ptSetDist_lt hV hlt with ⟨v, hvV, huv⟩
        have htri := hd.ptSetDist_le_mul_add u v hW
        have hvW := hvW_le v hvV
        have hmul : s * (d u v + BMetric.ptSetDist d v W) ≤
            s * ((genHausdorffBDist d U V).toReal + ε / s + (genHausdorffBDist d V W).toReal) :=
          mul_le_mul_of_nonneg_left (by linarith) hd.s_nonneg
        have hsne : s ≠ 0 := hd.pos.ne'
        have heq : s * ((genHausdorffBDist d U V).toReal + ε / s +
            (genHausdorffBDist d V W).toReal) =
            s * ((genHausdorffBDist d U V).toReal + (genHausdorffBDist d V W).toReal) + ε := by
          field_simp [hsne]
          ring
        linarith
      rw [ptSetEDist_eq_ofReal_ptSetDist hd u hW]
      calc
        ENNReal.ofReal (BMetric.ptSetDist d u W)
          ≤ ENNReal.ofReal
              (s * ((genHausdorffBDist d U V).toReal + (genHausdorffBDist d V W).toReal)) :=
            ENNReal.ofReal_le_ofReal huW_le
        _ = ENNReal.ofReal s *
              ENNReal.ofReal
                ((genHausdorffBDist d U V).toReal + (genHausdorffBDist d V W).toReal) :=
            ENNReal.ofReal_mul hd.s_nonneg
        _ = ENNReal.ofReal s * (genHausdorffBDist d U V + genHausdorffBDist d V W) := by
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hUV_ne, ENNReal.ofReal_toReal hVW_ne]
  rw [genHausdorffBDist_def, max_le_iff]
  refine ⟨dir hA hB hC, ?_⟩
  rw [genHausdorffBDist_symm d A B, genHausdorffBDist_symm d B C, add_comm]
  exact dir hC hB hA

end GeneralizedHausdorff

section ContinuityAndSelection

variable {X : Type*}

/-- A multivalued mapping $T : X \to \mathcal{C}(X)$ is *Hausdorff continuous* if
$d(x_n, x) \to 0$ implies $H(T(x_n), T(x)) \to 0$. -/
def IsHContinuous (d : X → X → ℝ) (T : X → Set X) : Prop :=
  ∀ (x : X) (u : ℕ → X), BMetric.ConvergesTo d u x →
    Tendsto (fun n ↦ genHausdorffBDist d (T (u n)) (T x)) atTop (nhds 0)

/-- Definitional unfolding of `IsHContinuous`. -/
lemma isHContinuous_def (d : X → X → ℝ) (T : X → Set X) :
    IsHContinuous d T =
      (∀ (x : X) (u : ℕ → X), BMetric.ConvergesTo d u x →
        Tendsto (fun n ↦ genHausdorffBDist d (T (u n)) (T x)) atTop (nhds 0)) := rfl

/-- Unfolding characterization of `IsHContinuous`. -/
@[grind =]
lemma isHContinuous_iff {d : X → X → ℝ} {T : X → Set X} :
    IsHContinuous d T ↔
      ∀ (x : X) (u : ℕ → X), BMetric.ConvergesTo d u x →
        Tendsto (fun n ↦ genHausdorffBDist d (T (u n)) (T x)) atTop (nhds 0) := Iff.rfl

/-- A multivalued mapping $T : X \to \mathcal{C}(X)$ is *$h$-upper semicontinuous* if
$d(x_n, x) \to 0$ implies $\delta(T(x_n), T(x)) \to 0$. -/
def IsHUpperSemicontinuous (d : X → X → ℝ) (T : X → Set X) : Prop :=
  ∀ (x : X) (u : ℕ → X), BMetric.ConvergesTo d u x →
    Tendsto (fun n ↦ directedExcessEDist d (T (u n)) (T x)) atTop (nhds 0)

/-- Definitional unfolding of `IsHUpperSemicontinuous`. -/
lemma isHUpperSemicontinuous_def (d : X → X → ℝ) (T : X → Set X) :
    IsHUpperSemicontinuous d T =
      (∀ (x : X) (u : ℕ → X), BMetric.ConvergesTo d u x →
        Tendsto (fun n ↦ directedExcessEDist d (T (u n)) (T x)) atTop (nhds 0)) := rfl

/-- Unfolding characterization of `IsHUpperSemicontinuous`. -/
@[grind =]
lemma isHUpperSemicontinuous_iff {d : X → X → ℝ} {T : X → Set X} :
    IsHUpperSemicontinuous d T ↔
      ∀ (x : X) (u : ℕ → X), BMetric.ConvergesTo d u x →
        Tendsto (fun n ↦ directedExcessEDist d (T (u n)) (T x)) atTop (nhds 0) := Iff.rfl

/-- Every Hausdorff continuous multivalued mapping is $h$-upper semicontinuous. -/
theorem IsHContinuous.isHUpperSemicontinuous {d : X → X → ℝ} {T : X → Set X}
    (hT : IsHContinuous d T) : IsHUpperSemicontinuous d T := by
  intro x u hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hT x u hu)
    (fun _ ↦ zero_le) (fun n ↦ le_max_left _ _)

/-- Selection bound in generalized Hausdorff $b$-metric: for distinct $A, B \in \mathcal{C}(X)$,
$x \in A$, and $\alpha > 1$, there exists $y \in B$ with
$\mathrm{ofReal}(d(x, y)) \le \alpha H(A, B)$. -/
theorem exists_dist_le_mul_genHausdorffBDist {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {A B : Set X} (hA : IsNonemptyClosedSet d A) (hB : IsNonemptyClosedSet d B)
    (hne : A ≠ B) {x : X} (hx : x ∈ A) {α : ℝ} (hα : 1 < α) :
    ∃ y ∈ B, ENNReal.ofReal (d x y) ≤ ENNReal.ofReal α * genHausdorffBDist d A B := by
  by_cases htop : genHausdorffBDist d A B = ⊤
  · rcases hB.nonempty with ⟨y, hy⟩
    have hα_pos : 0 < α := zero_lt_one.trans hα
    rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hα_pos))]
    exact ⟨y, hy, le_top⟩
  · have hpos : 0 < (genHausdorffBDist d A B).toReal := by
      refine ENNReal.toReal_pos ?_ htop
      intro h0
      exact hne ((genHausdorffBDist_eq_zero_iff hd hA hB).mp h0)
    have hxB : BMetric.ptSetDist d x B ≤ (genHausdorffBDist d A B).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal htop]
      exact ofReal_ptSetDist_le_genHausdorffBDist hd hB.nonempty hx
    have hlt : BMetric.ptSetDist d x B < α * (genHausdorffBDist d A B).toReal :=
      lt_of_le_of_lt hxB (lt_mul_of_one_lt_left hpos hα)
    rcases hd.exists_dist_lt_of_ptSetDist_lt hB.nonempty hlt with ⟨y, hyB, hxy⟩
    refine ⟨y, hyB, ?_⟩
    calc
      ENNReal.ofReal (d x y) ≤ ENNReal.ofReal (α * (genHausdorffBDist d A B).toReal) :=
        ENNReal.ofReal_le_ofReal hxy.le
      _ = ENNReal.ofReal α * ENNReal.ofReal (genHausdorffBDist d A B).toReal :=
        ENNReal.ofReal_mul (zero_lt_one.trans hα).le
      _ = ENNReal.ofReal α * genHausdorffBDist d A B := by
        rw [ENNReal.ofReal_toReal htop]

/-- Finite-bound selection principle: if $A, B \in \mathcal{C}(X)$, $x \in A$, $\alpha > 1$, and
$H(A, B) \le \mathrm{ofReal}(M)$ with $M \ge 0$, then there exists $y \in B$ with
$d(x, y) \le \alpha M$ (without requiring $A \neq B$). -/
theorem exists_dist_le_mul_of_le_ofReal {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {A B : Set X} (hA : IsNonemptyClosedSet d A) (hB : IsNonemptyClosedSet d B)
    {x : X} (hx : x ∈ A) {α M : ℝ} (hα : 1 < α) (hM : 0 ≤ M)
    (hH : genHausdorffBDist d A B ≤ ENNReal.ofReal M) :
    ∃ y ∈ B, d x y ≤ α * M := by
  by_cases hAB : A = B
  · subst hAB
    refine ⟨x, hx, ?_⟩
    rw [hd.self x]
    exact mul_nonneg (zero_lt_one.trans hα).le hM
  · rcases exists_dist_le_mul_genHausdorffBDist hd hA hB hAB hx hα with ⟨y, hyB, hxy⟩
    refine ⟨y, hyB, ?_⟩
    have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
    have hle : ENNReal.ofReal (d x y) ≤ ENNReal.ofReal (α * M) := by
      rw [ENNReal.ofReal_mul hα0]
      exact hxy.trans (mul_le_mul_right hH _)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hα0 hM)).mp hle

/-- Miculescu--Mihail Cauchy criterion: any sequence $(x_n)_{n \in \mathbb{N}}$ in a $b$-metric
space satisfying $d(x_{n+1}, x_{n+2}) \le r\, d(x_n, x_{n+1})$ for all $n \in \mathbb{N}$ with
$0 \le r < 1$ is Cauchy. -/
theorem isCauchySeq_of_ratio_lt_one {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {x : ℕ → X}
    (hratio : ∀ n : ℕ, d (x (n + 1)) (x (n + 2)) ≤ r * d (x n) (x (n + 1))) :
    BMetric.IsCauchySeq d x := by
  refine hd.isCauchySeq_of_ratio_lt_one hr0 hr1 fun n ↦ ?_
  rw [hd.symm (x (n + 2)) (x (n + 1)), hd.symm (x (n + 1)) (x n)]
  exact hratio n

/-- Snowflake $b$-metric: on any metric space $(X, d_0)$ and any exponent $r > 1$,
$d(x, y) = d_0(x, y)^r$ defines a $b$-metric with constant $s = 2^{r - 1}$. -/
theorem snowflake_isBMetric [MetricSpace X] {r : ℝ} (hr : 1 < r) :
    BMetric.IsBMetric (2 ^ (r - 1)) (BMetric.rpowDist r : X → X → ℝ) :=
  BMetric.isBMetric_rpowDist hr.le

end ContinuityAndSelection

section FiniteSetHelpers

/-- Point-to-set distance to a two-element set $\{a, b\}$. -/
lemma ptSetDist_pair {X : Type*} {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    (x a b : X) :
    BMetric.ptSetDist d x ({a, b} : Set X) = min (d x a) (d x b) := by
  refine le_antisymm ?_ ?_
  · exact le_min (hd.ptSetDist_le_of_mem x (by simp)) (hd.ptSetDist_le_of_mem x (by simp))
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : BMetric.ptSetDist d x ({a, b} : Set X) <
        BMetric.ptSetDist d x ({a, b} : Set X) + ε := lt_add_of_pos_right _ hε
    rcases hd.exists_dist_lt_of_ptSetDist_lt (by simp) hlt with ⟨y, hy, hxy⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact (min_le_left _ _).trans hxy.le
    · exact (min_le_right _ _).trans hxy.le

/-- Directed excess from a two-element set $\{a, b\}$ to a nonempty set $B$. -/
lemma directedExcessEDist_pair_left {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (a b : X) {B : Set X} (hB : B.Nonempty) :
    directedExcessEDist d ({a, b} : Set X) B =
      ENNReal.ofReal (max (BMetric.ptSetDist d a B) (BMetric.ptSetDist d b B)) := by
  rw [directedExcessEDist_def, iSup_pair, ptSetEDist_eq_ofReal_ptSetDist hd a hB,
    ptSetEDist_eq_ofReal_ptSetDist hd b hB, ← ENNReal.ofReal_max]

/-- Generalized Hausdorff $b$-metric between a singleton $\{a\}$ and a pair $\{b, c\}$. -/
lemma genHausdorffBDist_singleton_pair {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (a b c : X) :
    genHausdorffBDist d ({a} : Set X) ({b, c} : Set X) =
      ENNReal.ofReal (max (min (d a b) (d a c)) (max (d b a) (d c a))) := by
  have h1 : directedExcessEDist d ({a} : Set X) ({b, c} : Set X) =
      ENNReal.ofReal (min (d a b) (d a c)) := by
    rw [directedExcessEDist_def, iSup_singleton, ptSetEDist_eq_ofReal_ptSetDist hd a (by simp),
      ptSetDist_pair hd]
  have h2 : directedExcessEDist d ({b, c} : Set X) ({a} : Set X) =
      ENNReal.ofReal (max (d b a) (d c a)) := by
    rw [directedExcessEDist_pair_left hd b c (singleton_nonempty a), BMetric.ptSetDist_singleton,
      BMetric.ptSetDist_singleton]
  rw [genHausdorffBDist_def, h1, h2, ← ENNReal.ofReal_max]

/-- Generalized Hausdorff $b$-metric between two pairs $\{a, b\}$ and $\{c, e\}$. -/
lemma genHausdorffBDist_pair_pair {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (a b c e : X) :
    genHausdorffBDist d ({a, b} : Set X) ({c, e} : Set X) =
      ENNReal.ofReal
        (max (max (min (d a c) (d a e)) (min (d b c) (d b e)))
          (max (min (d c a) (d c b)) (min (d e a) (d e b)))) := by
  have h1 : directedExcessEDist d ({a, b} : Set X) ({c, e} : Set X) =
      ENNReal.ofReal (max (min (d a c) (d a e)) (min (d b c) (d b e))) := by
    rw [directedExcessEDist_pair_left hd a b (by simp), ptSetDist_pair hd, ptSetDist_pair hd]
  have h2 : directedExcessEDist d ({c, e} : Set X) ({a, b} : Set X) =
      ENNReal.ofReal (max (min (d c a) (d c b)) (min (d e a) (d e b))) := by
    rw [directedExcessEDist_pair_left hd c e (by simp), ptSetDist_pair hd, ptSetDist_pair hd]
  rw [genHausdorffBDist_def, h1, h2, ← ENNReal.ofReal_max]

/-- Every two-element set $\{a, b\}$ in a $b$-metric space belongs to $\mathcal{C}(X)$. -/
lemma isNonemptyClosedSet_pair {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (a b : X) :
    IsNonemptyClosedSet d ({a, b} : Set X) := by
  refine ⟨by simp, ?_⟩
  have heq : ({a, b} : Set X) = {a} ∪ {b} := by ext z; simp [or_comm]
  rw [heq]
  let : TopologicalSpace X := BMetric.inducedTopology d
  exact IsClosed.union (hd.isClosedSet_singleton a) (hd.isClosedSet_singleton b)

end FiniteSetHelpers

end Papers.arxiv_2608_13286
