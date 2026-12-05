module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "A criterion for Cauchy
   sequences in db-metric spaces", arXiv:2604.14173v1, https://arxiv.org/abs/2604.14173v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_14173/README.md.
-/

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.MetricLike.PartialMetric
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# Dislocated $b$-Metric Spaces, Hierarchy Bridges, and Zero-Cauchy Sequences

This module formalizes the foundational definitions, generalized-metric hierarchy comparisons,
sequential zero-Cauchy and convergence theory, and non-degenerate completeness witnesses for Lech
Pasicki, *"A criterion for Cauchy sequences in db-metric spaces"* (`arXiv:2604.14173v1`), proved
in standard Lean axioms:

1. **Symmetric relaxed-triangle mappings**: `IsSymmetricRelaxedTriangle` capturing nonnegativity,
   symmetry, and the relaxed triangle inequality
   $\varrho(x, z) \le s (\varrho(x, y) + \varrho(y, z))$ for $s \ge 1$, together with the
   self-distance bound $\varrho(x, x) \le 2 s \varrho(x, y)$ and restriction to arbitrary subsets
   $S \subseteq X$ (including $\mathrm{range}(x)$).
2. **Dislocated $b$-metric spaces ($db$-metrics)**: `IsDbMetric` and the bundled carrier
   `DbMetricSpace`, adding point separation $\varrho(x, y) = 0 \implies x = y$ while permitting
   nonzero self-distances $\varrho(x, x) > 0$.
3. **Generalized-metric hierarchy bridges**:
   - Exact equivalence at $s = 1$ with Hitzler–Seda dislocated metrics (`Metric.IsMetricLike`):
     `isDbMetric_one_iff_isMetricLike`.
   - Inclusion of Matthews partial metrics (`Metric.IsPartialMetric`):
     `isDbMetric_one_of_isPartialMetric` and `isDbMetric_of_isPartialMetric`.
   - Exact characterization of Bakhtin–Czerwik $b$-metrics (`BMetric.IsBMetric`) via vanishing
     self-distances $\forall x, \varrho(x, x) = 0$: `isBMetric_iff_isDbMetric_and_self_eq_zero`,
     `IsBMetric.isDbMetric`, `isDbMetric_dist`, and `isDbMetric_two_sqDist`.
4. **Zero-Cauchy sequences, convergence, uniqueness of limits, and completeness**:
   - Equivalence between the product-filter double limit
     $\lim_{m, n \to \infty} \varrho(x_n, x_m) = 0$, `BMetric.IsCauchySeq`, strict threshold
     quantification $m, n > n_0$, and range restriction:
     `tendsto_prod_atTop_nhds_zero_iff_isCauchySeq`, `isCauchySeq_iff_gt`, and
     `isCauchySeq_range_iff`.
   - Vanishing limit self-distance $\varrho(l, l) = 0$, uniqueness of sequential limits, and
     zero-Cauchyness of convergent sequences in $db$-metric spaces:
     `IsDbMetric.self_eq_zero_of_convergesTo`, `IsDbMetric.convergesTo_unique`, and
     `IsDbMetric.isCauchySeq_of_convergesTo`.
5. **Non-degenerate complete $db$-metric witness**: `dislocatedSqDist` on
   $\mathbb{R} \times \mathbb{R}$ given by
   $\varrho((x_1, x_2), (y_1, y_2)) = (x_1 - y_1)^2 + (\max\{|x_2|, |y_2|\})^2$, a complete
   $db$-metric with $s = 2$ (`isDbMetric_two_dislocatedSqDist`, `isComplete_dislocatedSqDist`)
   that is neither a Hitzler–Seda dislocated metric at $s = 1$
   (`not_isDbMetric_one_dislocatedSqDist`) nor a Czerwik $b$-metric for any $s \in \mathbb{R}$
   (`not_isBMetric_dislocatedSqDist`).

## Main declarations

- `Papers.arxiv_2604_14173.IsSymmetricRelaxedTriangle`,
  `Papers.arxiv_2604_14173.IsDbMetric`, `Papers.arxiv_2604_14173.DbMetricSpace`.
- `Papers.arxiv_2604_14173.isDbMetric_one_iff_isMetricLike`,
  `Papers.arxiv_2604_14173.isDbMetric_one_of_isPartialMetric`,
  `Papers.arxiv_2604_14173.isDbMetric_of_isPartialMetric`,
  `Papers.arxiv_2604_14173.isBMetric_iff_isDbMetric_and_self_eq_zero`,
  `Papers.arxiv_2604_14173.IsBMetric.isDbMetric`.
- `Papers.arxiv_2604_14173.tendsto_prod_atTop_nhds_zero_iff_isCauchySeq`,
  `Papers.arxiv_2604_14173.isCauchySeq_iff_gt`,
  `Papers.arxiv_2604_14173.isCauchySeq_range_iff`,
  `Papers.arxiv_2604_14173.IsDbMetric.self_eq_zero_of_convergesTo`,
  `Papers.arxiv_2604_14173.IsDbMetric.convergesTo_unique`,
  `Papers.arxiv_2604_14173.IsDbMetric.isCauchySeq_of_convergesTo`.
- `Papers.arxiv_2604_14173.dislocatedSqDist`,
  `Papers.arxiv_2604_14173.isDbMetric_two_dislocatedSqDist`,
  `Papers.arxiv_2604_14173.dbMetricSpaceDislocatedSqDist`,
  `Papers.arxiv_2604_14173.not_isDbMetric_one_dislocatedSqDist`,
  `Papers.arxiv_2604_14173.not_isBMetric_dislocatedSqDist`,
  `Papers.arxiv_2604_14173.isComplete_dislocatedSqDist`.

## Source correspondence

- Definition 1 and conditions (1a)–(1c): `IsDbMetric`, `DbMetricSpace`,
  `IsSymmetricRelaxedTriangle` (capturing (1b) and (1c) on $X \times X \to [0, \infty)$ as
  assumed in Lemma 2), and `IsSymmetricRelaxedTriangle.self_le_two_mul` (the inequality
  $\varrho(x_n, x_n) \le 2 s \varrho(x_{n+1}, x_n)$ used in the proof of Lemma 2).
- Post-Definition-1 comparison remarks (citing Hitzler–Seda, Matthews, and Czerwik):
  `isDbMetric_one_iff_isMetricLike`, `isDbMetric_one_of_isPartialMetric`,
  `isDbMetric_of_isPartialMetric`, `isBMetric_iff_isDbMetric_and_self_eq_zero`,
  `IsBMetric.isDbMetric`, `isDbMetric_dist`, `isDbMetric_two_sqDist`.
- Double-limit Cauchy notation $\lim_{m, n \to \infty} \varrho(x_n, x_m) = 0$ and sequential
  completeness foundations for Lemma 2 and the Banach contraction corollary:
  `tendsto_prod_atTop_nhds_zero_iff_isCauchySeq`, `isCauchySeq_iff_gt`, `isCauchySeq_range_iff`,
  `IsDbMetric.convergesTo_unique`, `IsDbMetric.self_eq_zero_of_convergesTo`,
  `IsDbMetric.isCauchySeq_of_convergesTo`, and `dislocatedSqDist`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2604_14173

/-! ### Symmetric Relaxed-Triangle Mappings -/

section SymmetricRelaxedTriangle

variable {X : Type*}

/-- A mapping $\varrho : X \times X \to \mathbb{R}$ satisfies the symmetric relaxed-triangle axioms
with constant $s$ if $s \ge 1$, $\varrho$ is nonnegative and symmetric, and
$\varrho(x, z) \le s (\varrho(x, y) + \varrho(y, z))$ for all $x, y, z \in X$. -/
def IsSymmetricRelaxedTriangle (s : ℝ) (ϱ : X → X → ℝ) : Prop :=
  1 ≤ s ∧ (∀ x y, 0 ≤ ϱ x y) ∧ (∀ x y, ϱ x y = ϱ y x) ∧
    ∀ x y z, ϱ x z ≤ s * (ϱ x y + ϱ y z)

/-- Definitional unfolding of `IsSymmetricRelaxedTriangle`. -/
lemma isSymmetricRelaxedTriangle_def (s : ℝ) (ϱ : X → X → ℝ) :
    IsSymmetricRelaxedTriangle s ϱ =
      (1 ≤ s ∧ (∀ x y, 0 ≤ ϱ x y) ∧ (∀ x y, ϱ x y = ϱ y x) ∧
        ∀ x y z, ϱ x z ≤ s * (ϱ x y + ϱ y z)) := rfl

/-- Unfolding characterization of `IsSymmetricRelaxedTriangle`. -/
@[grind =]
lemma isSymmetricRelaxedTriangle_iff {s : ℝ} {ϱ : X → X → ℝ} :
    IsSymmetricRelaxedTriangle s ϱ ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ ϱ x y) ∧ (∀ x y, ϱ x y = ϱ y x) ∧
        ∀ x y z, ϱ x z ≤ s * (ϱ x y + ϱ y z) := Iff.rfl

/-- Lower bound $1 \le s$ on the relaxed-triangle constant. -/
lemma IsSymmetricRelaxedTriangle.one_le {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) : 1 ≤ s := h.1

/-- Strict positivity $0 < s$ of the relaxed-triangle constant. -/
lemma IsSymmetricRelaxedTriangle.pos {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) : 0 < s :=
  zero_lt_one.trans_le h.one_le

/-- Nonnegativity $0 \le s$ of the relaxed-triangle constant. -/
lemma IsSymmetricRelaxedTriangle.s_nonneg {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) : 0 ≤ s := h.pos.le

/-- Nonnegativity $\varrho(x, y) \ge 0$ of a symmetric relaxed-triangle mapping. -/
lemma IsSymmetricRelaxedTriangle.nonneg {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) (x y : X) : 0 ≤ ϱ x y := h.2.1 x y

/-- Symmetry $\varrho(x, y) = \varrho(y, x)$ of a symmetric relaxed-triangle mapping. -/
lemma IsSymmetricRelaxedTriangle.symm {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) (x y : X) : ϱ x y = ϱ y x := h.2.2.1 x y

/-- Relaxed triangle inequality $\varrho(x, z) \le s (\varrho(x, y) + \varrho(y, z))$. -/
lemma IsSymmetricRelaxedTriangle.triangle {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) (x y z : X) :
    ϱ x z ≤ s * (ϱ x y + ϱ y z) := h.2.2.2 x y z

/-- Monotonicity in the relaxed-triangle constant: if $s \le s'$, any symmetric relaxed-triangle
mapping with constant $s$ also satisfies the condition with constant $s'$. -/
theorem IsSymmetricRelaxedTriangle.mono_const {s s' : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) (hss' : s ≤ s') :
    IsSymmetricRelaxedTriangle s' ϱ := by
  refine ⟨h.one_le.trans hss', h.nonneg, h.symm, fun x y z ↦ ?_⟩
  calc
    ϱ x z ≤ s * (ϱ x y + ϱ y z) := h.triangle x y z
    _ ≤ s' * (ϱ x y + ϱ y z) :=
      mul_le_mul_of_nonneg_right hss' (add_nonneg (h.nonneg x y) (h.nonneg y z))

/-- Self-distance bound $\varrho(x, x) \le 2 s \varrho(x, y)$ obtained from symmetry and the
relaxed triangle inequality with intermediate point $y$. -/
theorem IsSymmetricRelaxedTriangle.self_le_two_mul {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) (x y : X) :
    ϱ x x ≤ 2 * s * ϱ x y := by
  have htri := h.triangle x y x
  rw [h.symm y x] at htri
  linarith

/-- Symmetric variant $\varrho(x, x) \le 2 s \varrho(y, x)$ of the self-distance bound. -/
theorem IsSymmetricRelaxedTriangle.self_le_two_mul_right {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) (x y : X) :
    ϱ x x ≤ 2 * s * ϱ y x := by
  rw [h.symm y x]
  exact h.self_le_two_mul x y

/-- Restricting a symmetric relaxed-triangle mapping to any subset $S \subseteq X$ preserves the
symmetric relaxed-triangle axioms with the same constant $s$. -/
theorem IsSymmetricRelaxedTriangle.subtype {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) (S : Set X) :
    IsSymmetricRelaxedTriangle s (fun a b : S ↦ ϱ a.1 b.1) :=
  ⟨h.one_le, fun a b ↦ h.nonneg a.1 b.1, fun a b ↦ h.symm a.1 b.1,
    fun a b c ↦ h.triangle a.1 b.1 c.1⟩

end SymmetricRelaxedTriangle

/-! ### Dislocated $b$-Metric Spaces (`IsDbMetric` and `DbMetricSpace`) -/

section DbMetric

variable {X : Type*}

/-- A mapping $\varrho : X \times X \to \mathbb{R}$ is a *dislocated $b$-metric* (*$db$-metric*)
with constant $s$ if $s \ge 1$, $\varrho$ is nonnegative, $\varrho(x, y) = 0 \implies x = y$,
$\varrho$ is symmetric, and $\varrho(x, z) \le s (\varrho(x, y) + \varrho(y, z))$ for all
$x, y, z \in X$. -/
def IsDbMetric (s : ℝ) (ϱ : X → X → ℝ) : Prop :=
  1 ≤ s ∧ (∀ x y, 0 ≤ ϱ x y) ∧ (∀ x y, ϱ x y = 0 → x = y) ∧
    (∀ x y, ϱ x y = ϱ y x) ∧ ∀ x y z, ϱ x z ≤ s * (ϱ x y + ϱ y z)

/-- Definitional unfolding of `IsDbMetric`. -/
lemma isDbMetric_def (s : ℝ) (ϱ : X → X → ℝ) :
    IsDbMetric s ϱ =
      (1 ≤ s ∧ (∀ x y, 0 ≤ ϱ x y) ∧ (∀ x y, ϱ x y = 0 → x = y) ∧
        (∀ x y, ϱ x y = ϱ y x) ∧ ∀ x y z, ϱ x z ≤ s * (ϱ x y + ϱ y z)) := rfl

/-- Unfolding characterization of `IsDbMetric`. -/
@[grind =]
lemma isDbMetric_iff {s : ℝ} {ϱ : X → X → ℝ} :
    IsDbMetric s ϱ ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ ϱ x y) ∧ (∀ x y, ϱ x y = 0 → x = y) ∧
        (∀ x y, ϱ x y = ϱ y x) ∧ ∀ x y z, ϱ x z ≤ s * (ϱ x y + ϱ y z) := Iff.rfl

/-- Every $db$-metric satisfies `IsSymmetricRelaxedTriangle`. -/
lemma IsDbMetric.isSymmetricRelaxedTriangle {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) :
    IsSymmetricRelaxedTriangle s ϱ :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Characterization of `IsDbMetric` as `IsSymmetricRelaxedTriangle` plus point separation
$\varrho(x, y) = 0 \implies x = y$. -/
lemma isDbMetric_iff_isSymmetricRelaxedTriangle {s : ℝ} {ϱ : X → X → ℝ} :
    IsDbMetric s ϱ ↔ IsSymmetricRelaxedTriangle s ϱ ∧ ∀ x y, ϱ x y = 0 → x = y := by
  rw [isDbMetric_iff, isSymmetricRelaxedTriangle_iff]
  tauto

/-- Lower bound $1 \le s$ on the $db$-metric constant. -/
lemma IsDbMetric.one_le {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) : 1 ≤ s := h.1

/-- Strict positivity $0 < s$ of the $db$-metric constant. -/
lemma IsDbMetric.pos {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) : 0 < s :=
  h.isSymmetricRelaxedTriangle.pos

/-- Nonnegativity $0 \le s$ of the $db$-metric constant. -/
lemma IsDbMetric.s_nonneg {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) : 0 ≤ s :=
  h.isSymmetricRelaxedTriangle.s_nonneg

/-- Nonnegativity $\varrho(x, y) \ge 0$ of a $db$-metric. -/
lemma IsDbMetric.nonneg {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) (x y : X) : 0 ≤ ϱ x y :=
  h.2.1 x y

/-- Point separation $\varrho(x, y) = 0 \implies x = y$ in a $db$-metric space. -/
lemma IsDbMetric.eq_of_eq_zero {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) {x y : X}
    (hxy : ϱ x y = 0) : x = y :=
  h.2.2.1 x y hxy

/-- Distinct points in a $db$-metric space have strictly positive distance $\varrho(x, y) > 0$. -/
lemma IsDbMetric.pos_of_ne {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) {x y : X}
    (hxy : x ≠ y) : 0 < ϱ x y :=
  lt_of_le_of_ne (h.nonneg x y) (Ne.symm (mt h.eq_of_eq_zero hxy))

/-- Symmetry $\varrho(x, y) = \varrho(y, x)$ of a $db$-metric. -/
lemma IsDbMetric.symm {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) (x y : X) : ϱ x y = ϱ y x :=
  h.2.2.2.1 x y

/-- Relaxed triangle inequality $\varrho(x, z) \le s (\varrho(x, y) + \varrho(y, z))$ of a
$db$-metric. -/
lemma IsDbMetric.triangle {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) (x y z : X) :
    ϱ x z ≤ s * (ϱ x y + ϱ y z) :=
  h.2.2.2.2 x y z

/-- Self-distance bound $\varrho(x, x) \le 2 s \varrho(x, y)$ in a $db$-metric space. -/
theorem IsDbMetric.self_le_two_mul {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) (x y : X) :
    ϱ x x ≤ 2 * s * ϱ x y :=
  h.isSymmetricRelaxedTriangle.self_le_two_mul x y

/-- Monotonicity in the $db$-metric constant: if $s \le s'$, any $db$-metric with constant $s$ is
also a $db$-metric with constant $s'$. -/
theorem IsDbMetric.mono_const {s s' : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) (hss' : s ≤ s') :
    IsDbMetric s' ϱ := by
  rw [isDbMetric_iff_isSymmetricRelaxedTriangle]
  exact ⟨h.isSymmetricRelaxedTriangle.mono_const hss', fun _ _ h0 ↦ h.eq_of_eq_zero h0⟩

/-- Restricting a $db$-metric to any subset $S \subseteq X$ yields a $db$-metric on $S$ with the
same constant $s$. -/
theorem IsDbMetric.subtype {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) (S : Set X) :
    IsDbMetric s (fun a b : S ↦ ϱ a.1 b.1) :=
  ⟨h.one_le, fun a b ↦ h.nonneg a.1 b.1, fun _ _ h0 ↦ Subtype.ext (h.eq_of_eq_zero h0),
    fun a b ↦ h.symm a.1 b.1, fun a b c ↦ h.triangle a.1 b.1 c.1⟩

/-- Bundled dislocated $b$-metric space structure on a carrier `X`, packaging the constant
$s \ge 1$, the mapping $\varrho : X \times X \to \mathbb{R}$, and the $db$-metric axioms. -/
@[ext]
structure DbMetricSpace (X : Type*) where
  /-- Relaxed triangle constant $s \ge 1$. -/
  s : ℝ
  /-- Distance-like mapping $\varrho : X \times X \to [0, \infty)$. -/
  ϱ : X → X → ℝ
  /-- Lower bound $1 \le s$. -/
  one_le : 1 ≤ s
  /-- Nonnegativity $\varrho(x, y) \ge 0$. -/
  nonneg : ∀ x y, 0 ≤ ϱ x y
  /-- Point separation $\varrho(x, y) = 0 \implies x = y$. -/
  eq_of_eq_zero : ∀ {x y}, ϱ x y = 0 → x = y
  /-- Symmetry $\varrho(x, y) = \varrho(y, x)$. -/
  symm : ∀ x y, ϱ x y = ϱ y x
  /-- Relaxed triangle inequality $\varrho(x, z) \le s (\varrho(x, y) + \varrho(y, z))$. -/
  triangle : ∀ x y z, ϱ x z ≤ s * (ϱ x y + ϱ y z)

/-- The underlying `(s, ϱ)` of any `DbMetricSpace` satisfies `IsDbMetric`. -/
lemma DbMetricSpace.isDbMetric (M : DbMetricSpace X) : IsDbMetric M.s M.ϱ :=
  ⟨M.one_le, M.nonneg, fun _ _ h0 ↦ M.eq_of_eq_zero h0, M.symm, M.triangle⟩

/-- The underlying `(s, ϱ)` of any `DbMetricSpace` satisfies `IsSymmetricRelaxedTriangle`. -/
lemma DbMetricSpace.isSymmetricRelaxedTriangle (M : DbMetricSpace X) :
    IsSymmetricRelaxedTriangle M.s M.ϱ :=
  M.isDbMetric.isSymmetricRelaxedTriangle

/-- Bundle a proof of `IsDbMetric s ϱ` into a `DbMetricSpace X`. -/
def IsDbMetric.toDbMetricSpace {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) : DbMetricSpace X where
  s := s
  ϱ := ϱ
  one_le := by exact h.one_le
  nonneg := by exact h.nonneg
  eq_of_eq_zero := by exact fun h0 ↦ h.eq_of_eq_zero h0
  symm := by exact h.symm
  triangle := by exact h.triangle

/-- Constant projection for `IsDbMetric.toDbMetricSpace`. -/
@[simp, grind =]
lemma IsDbMetric.toDbMetricSpace_s {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) :
    h.toDbMetricSpace.s = s := rfl

/-- Mapping projection for `IsDbMetric.toDbMetricSpace`. -/
@[simp, grind =]
lemma IsDbMetric.toDbMetricSpace_ϱ {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ) :
    h.toDbMetricSpace.ϱ = ϱ := rfl

end DbMetric

/-! ### Bridges to Dislocated Metrics, Partial Metrics, and $b$-Metrics -/

section HierarchyBridges

variable {X : Type*}

/-- A mapping $\varrho : X \times X \to \mathbb{R}$ is a $db$-metric with constant $s = 1$ if and
only if it is a Hitzler–Seda dislocated metric (`Metric.IsMetricLike`). -/
theorem isDbMetric_one_iff_isMetricLike {ϱ : X → X → ℝ} :
    IsDbMetric 1 ϱ ↔ Metric.IsMetricLike ϱ := by
  rw [isDbMetric_iff, Metric.isMetricLike_iff]
  constructor
  · rintro ⟨_, hnn, hsep, hsymm, htri⟩
    refine ⟨hnn, hsep, hsymm, fun x y z ↦ ?_⟩
    simpa using htri x z y
  · rintro ⟨hnn, hsep, hsymm, htri⟩
    refine ⟨le_rfl, hnn, hsep, hsymm, fun x y z ↦ ?_⟩
    simpa using htri x z y

/-- Every Hitzler–Seda dislocated metric (`Metric.IsMetricLike`) is a $db$-metric for any constant
$s \ge 1$. -/
theorem isDbMetric_of_isMetricLike {s : ℝ} {ϱ : X → X → ℝ} (hs : 1 ≤ s)
    (h : Metric.IsMetricLike ϱ) : IsDbMetric s ϱ :=
  (isDbMetric_one_iff_isMetricLike.mpr h).mono_const hs

/-- Every Matthews partial metric (`Metric.IsPartialMetric`) is a $db$-metric with constant
$s = 1$ (a dislocated metric). -/
theorem isDbMetric_one_of_isPartialMetric {p : X → X → ℝ} (hp : Metric.IsPartialMetric p) :
    IsDbMetric 1 p :=
  isDbMetric_one_iff_isMetricLike.mpr hp.isMetricLike

/-- Every Matthews partial metric (`Metric.IsPartialMetric`) is a $db$-metric for any constant
$s \ge 1$. -/
theorem isDbMetric_of_isPartialMetric {s : ℝ} {p : X → X → ℝ} (hs : 1 ≤ s)
    (hp : Metric.IsPartialMetric p) : IsDbMetric s p :=
  (isDbMetric_one_of_isPartialMetric hp).mono_const hs

/-- Matthews' canonical partial metric $\max\{x, y\}$ on $[0, \infty)$ is a $db$-metric with
constant $s = 1$. -/
theorem isDbMetric_one_maxNonneg : IsDbMetric 1 Metric.maxNonneg :=
  isDbMetric_one_of_isPartialMetric Metric.isPartialMetric_maxNonneg

/-- Bundled `DbMetricSpace` on $[0, \infty)$ induced by Matthews' partial metric
`Metric.maxNonneg`. -/
def dbMetricSpaceMaxNonneg : DbMetricSpace (Set.Ici (0 : ℝ)) :=
  isDbMetric_one_maxNonneg.toDbMetricSpace

/-- Every Bakhtin–Czerwik $b$-metric (`BMetric.IsBMetric`) is a $db$-metric with the same constant
$s$. -/
theorem IsBMetric.isDbMetric {s : ℝ} {ϱ : X → X → ℝ} (h : BMetric.IsBMetric s ϱ) :
    IsDbMetric s ϱ :=
  ⟨h.one_le, h.nonneg, fun _ _ h0 ↦ h.eq_zero_iff.mp h0, h.symm,
    fun x y z ↦ h.triangle x z y⟩

/-- Alias of `IsBMetric.isDbMetric`: every $b$-metric is a $db$-metric with the same constant
$s$. -/
theorem isDbMetric_of_isBMetric {s : ℝ} {ϱ : X → X → ℝ} (h : BMetric.IsBMetric s ϱ) :
    IsDbMetric s ϱ :=
  IsBMetric.isDbMetric h

/-- A mapping $\varrho : X \times X \to \mathbb{R}$ is a $b$-metric (`BMetric.IsBMetric`) with
constant $s$ if and only if it is a $db$-metric with constant $s$ whose self-distances all vanish
($\forall x, \varrho(x, x) = 0$, i.e. $\varrho(x, y) = 0 \iff x = y$). -/
theorem isBMetric_iff_isDbMetric_and_self_eq_zero {s : ℝ} {ϱ : X → X → ℝ} :
    BMetric.IsBMetric s ϱ ↔ IsDbMetric s ϱ ∧ ∀ x, ϱ x x = 0 := by
  constructor
  · intro h
    exact ⟨IsBMetric.isDbMetric h, h.self⟩
  · rintro ⟨hdb, hself⟩
    refine ⟨hdb.one_le, hdb.nonneg, fun x y ↦ ⟨hdb.eq_of_eq_zero, ?_⟩, hdb.symm,
      fun x y z ↦ hdb.triangle x z y⟩
    rintro rfl
    exact hself x

/-- Every ordinary metric space `(X, dist)` is a $db$-metric space with constant $s = 1$. -/
theorem isDbMetric_dist [MetricSpace X] : IsDbMetric 1 (dist : X → X → ℝ) :=
  IsBMetric.isDbMetric BMetric.isBMetric_dist

/-- Bundled `DbMetricSpace` induced by any `MetricSpace X` with constant $s = 1$. -/
def dbMetricSpaceDist (X : Type*) [MetricSpace X] : DbMetricSpace X :=
  isDbMetric_dist.toDbMetricSpace

/-- Czerwik's squared Euclidean distance $\varrho(x, y) = (x - y)^2$ on $\mathbb{R}$ is a
$db$-metric with constant $s = 2$. -/
theorem isDbMetric_two_sqDist : IsDbMetric 2 BMetric.sqDist :=
  IsBMetric.isDbMetric BMetric.isBMetric_two_sqDist

/-- Czerwik's squared distance $\varrho(x, y) = (x - y)^2$ on $\mathbb{R}$ fails to be a
$db$-metric with constant $s = 1$. -/
theorem not_isDbMetric_one_sqDist : ¬ IsDbMetric 1 BMetric.sqDist := by
  intro h
  exact BMetric.not_isBMetric_one_sqDist
    (isBMetric_iff_isDbMetric_and_self_eq_zero.mpr ⟨h, BMetric.isBMetric_two_sqDist.self⟩)

/-- Bundled `DbMetricSpace` on $\mathbb{R}$ for Czerwik's $s = 2$ squared distance
`BMetric.sqDist`. -/
def dbMetricSpaceSqDist : DbMetricSpace ℝ :=
  isDbMetric_two_sqDist.toDbMetricSpace

end HierarchyBridges

/-! ### Zero-Cauchy Sequences, Sequential Convergence, and Completeness in $db$-Metric Spaces -/

section Sequences

variable {X : Type*}

/-- Under pointwise nonnegativity on sequence terms, the double filter limit
$\lim_{m, n \to \infty} \varrho(x_m, x_n) = 0$ along `atTop ×ˢ atTop` coincides with
`BMetric.IsCauchySeq ϱ x`. -/
theorem tendsto_prod_atTop_nhds_zero_iff_isCauchySeq {ϱ : X → X → ℝ} {x : ℕ → X}
    (hnonneg : ∀ m n, 0 ≤ ϱ (x n) (x m)) :
    Tendsto (fun p : ℕ × ℕ ↦ ϱ (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds 0) ↔
      BMetric.IsCauchySeq ϱ x := by
  rw [BMetric.isCauchySeq_iff]
  constructor
  · intro ht ε hε
    have hmem : {p : ℕ × ℕ | dist (ϱ (x p.1) (x p.2)) 0 < ε} ∈ atTop ×ˢ atTop :=
      ht (Metric.ball_mem_nhds 0 hε)
    rcases Filter.mem_prod_iff.mp hmem with ⟨A, hA, B, hB, hAB⟩
    rcases mem_atTop_sets.mp hA with ⟨N₁, hN₁⟩
    rcases mem_atTop_sets.mp hB with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hp : dist (ϱ (x m) (x n)) 0 < ε :=
      hAB (mk_mem_prod (hN₁ m ((le_max_left N₁ N₂).trans hm))
        (hN₂ n ((le_max_right N₁ N₂).trans hn)))
    simpa [Real.dist_eq, abs_of_nonneg (hnonneg n m)] using hp
  · intro hc
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases hc ε hε with ⟨N, hN⟩
    refine Filter.mem_prod_iff.mpr
      ⟨Ici N, Ici_mem_atTop N, Ici N, Ici_mem_atTop N, fun p hp ↦ ?_⟩
    have hlt := hN p.1 hp.1 p.2 hp.2
    simpa [Real.dist_eq, abs_of_nonneg (hnonneg p.2 p.1)] using hlt

/-- Swapped-index variant of `tendsto_prod_atTop_nhds_zero_iff_isCauchySeq` matching the index
order $(m, n) \mapsto \varrho(x_n, x_m)$. -/
theorem tendsto_prod_atTop_nhds_zero_swap_iff_isCauchySeq {ϱ : X → X → ℝ} {x : ℕ → X}
    (hnonneg : ∀ m n, 0 ≤ ϱ (x n) (x m)) :
    Tendsto (fun p : ℕ × ℕ ↦ ϱ (x p.2) (x p.1)) (atTop ×ˢ atTop) (nhds 0) ↔
      BMetric.IsCauchySeq ϱ x := by
  have hswap : BMetric.IsCauchySeq (fun a b ↦ ϱ b a) x ↔ BMetric.IsCauchySeq ϱ x := by
    simp only [BMetric.isCauchySeq_iff]
    exact ⟨fun h ε hε ↦ let ⟨N, hN⟩ := h ε hε; ⟨N, fun m hm n hn ↦ hN n hn m hm⟩,
      fun h ε hε ↦ let ⟨N, hN⟩ := h ε hε; ⟨N, fun m hm n hn ↦ hN n hn m hm⟩⟩
  exact (tendsto_prod_atTop_nhds_zero_iff_isCauchySeq
    (ϱ := fun a b ↦ ϱ b a) (fun m n ↦ hnonneg n m)).trans hswap

/-- Equivalence between `BMetric.IsCauchySeq ϱ x` (quantified with $\ge N$) and strict threshold
quantification $\forall \varepsilon > 0, \exists n_0, \forall m > n_0, \forall n > n_0,
\varrho(x_n, x_m) < \varepsilon$. -/
theorem isCauchySeq_iff_gt {ϱ : X → X → ℝ} {x : ℕ → X} :
    BMetric.IsCauchySeq ϱ x ↔
      ∀ ε > 0, ∃ n₀ : ℕ, ∀ m > n₀, ∀ n > n₀, ϱ (x n) (x m) < ε := by
  rw [BMetric.isCauchySeq_iff]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ hN n hn.le m hm.le⟩
  · intro h ε hε
    rcases h ε hε with ⟨n₀, hn₀⟩
    exact ⟨n₀ + 1, fun m hm n hn ↦ hn₀ n (Nat.lt_of_succ_le hn) m (Nat.lt_of_succ_le hm)⟩

/-- Direct equivalence between the double filter limit
$\lim_{m, n \to \infty} \varrho(x_m, x_n) = 0$ and strict threshold quantification $m, n > n_0$. -/
theorem tendsto_prod_atTop_nhds_zero_iff_gt {ϱ : X → X → ℝ} {x : ℕ → X}
    (hnonneg : ∀ m n, 0 ≤ ϱ (x n) (x m)) :
    Tendsto (fun p : ℕ × ℕ ↦ ϱ (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds 0) ↔
      ∀ ε > 0, ∃ n₀ : ℕ, ∀ m > n₀, ∀ n > n₀, ϱ (x n) (x m) < ε :=
  (tendsto_prod_atTop_nhds_zero_iff_isCauchySeq hnonneg).trans isCauchySeq_iff_gt

/-- Restricting a sequence $x : \mathbb{N} \to X$ to its range `Set.range x` preserves
`BMetric.IsCauchySeq` definitionally. -/
lemma isCauchySeq_range_iff {ϱ : X → X → ℝ} {x : ℕ → X} :
    BMetric.IsCauchySeq (fun a b : Set.range x ↦ ϱ a.1 b.1)
      (fun n ↦ ⟨x n, Set.mem_range_self n⟩) ↔ BMetric.IsCauchySeq ϱ x :=
  Iff.rfl

/-- $\varepsilon$-$N$ characterization of sequential convergence `BMetric.ConvergesTo ϱ x l` under
`IsSymmetricRelaxedTriangle`. -/
theorem IsSymmetricRelaxedTriangle.convergesTo_iff_eps {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) {x : ℕ → X} {l : X} :
    BMetric.ConvergesTo ϱ x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ϱ (x n) l < ε := by
  rw [BMetric.convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun ht ε hε ↦ ?_, fun ht ε hε ↦ ?_⟩
  · rcases ht ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (h.nonneg (x n) l)] at hd
  · rcases ht ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.nonneg (x n) l)]
    exact hN n hn

/-- $\varepsilon$-$N$ characterization of sequential convergence `BMetric.ConvergesTo ϱ x l` in a
$db$-metric space. -/
theorem IsDbMetric.convergesTo_iff_eps {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ)
    {x : ℕ → X} {l : X} :
    BMetric.ConvergesTo ϱ x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ϱ (x n) l < ε :=
  h.isSymmetricRelaxedTriangle.convergesTo_iff_eps

/-- Consecutive distances $\varrho(x_{n+1}, x_n)$ tend to $0$ along any Cauchy sequence under
`IsSymmetricRelaxedTriangle`. -/
theorem IsSymmetricRelaxedTriangle.tendsto_succ_of_isCauchySeq {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) {x : ℕ → X} (hx : BMetric.IsCauchySeq ϱ x) :
    Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.nonneg _ _)]
  exact hN (n + 1) (Nat.le_succ_of_le hn) n hn

/-- Consecutive distances $\varrho(x_{n+1}, x_n)$ tend to $0$ along any Cauchy sequence in a
$db$-metric space. -/
theorem IsDbMetric.tendsto_succ_of_isCauchySeq {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ)
    {x : ℕ → X} (hx : BMetric.IsCauchySeq ϱ x) :
    Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0) :=
  h.isSymmetricRelaxedTriangle.tendsto_succ_of_isCauchySeq hx

/-- If a sequence converges to $l$ in the sense $\lim_{n \to \infty} \varrho(x_n, l) = 0$ under
`IsSymmetricRelaxedTriangle`, then the limit point has vanishing self-distance
$\varrho(l, l) = 0$. -/
theorem IsSymmetricRelaxedTriangle.self_eq_zero_of_convergesTo {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) {x : ℕ → X} {l : X}
    (hx : BMetric.ConvergesTo ϱ x l) : ϱ l l = 0 := by
  have hupper : Tendsto (fun n ↦ 2 * s * ϱ (x n) l) atTop (nhds 0) := by
    simpa using hx.const_mul (2 * s)
  have hconst : Tendsto (fun _ : ℕ ↦ ϱ l l) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ h.nonneg l l) (fun n ↦ h.self_le_two_mul_right l (x n))
  exact tendsto_nhds_unique tendsto_const_nhds hconst

/-- If a sequence converges to $l$ in a $db$-metric space
($\lim_{n \to \infty} \varrho(x_n, l) = 0$), then the limit point has vanishing self-distance
$\varrho(l, l) = 0$. -/
theorem IsDbMetric.self_eq_zero_of_convergesTo {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ)
    {x : ℕ → X} {l : X} (hx : BMetric.ConvergesTo ϱ x l) : ϱ l l = 0 :=
  h.isSymmetricRelaxedTriangle.self_eq_zero_of_convergesTo hx

/-- In a $db$-metric space, the constant sequence at $c$ converges to $c$ under
`BMetric.ConvergesTo ϱ` if and only if $\varrho(c, c) = 0$. -/
theorem IsDbMetric.convergesTo_const_iff_self_eq_zero {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsDbMetric s ϱ) (c : X) :
    BMetric.ConvergesTo ϱ (fun _ ↦ c) c ↔ ϱ c c = 0 := by
  constructor
  · exact h.self_eq_zero_of_convergesTo
  · intro hc
    rw [BMetric.convergesTo_iff]
    simp [hc]

/-- Uniqueness of limits in a $db$-metric space: if $\lim_{n \to \infty} \varrho(x_n, l_1) = 0$ and
$\lim_{n \to \infty} \varrho(x_n, l_2) = 0$, then $l_1 = l_2$. -/
theorem IsDbMetric.convergesTo_unique {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ)
    {x : ℕ → X} {l₁ l₂ : X} (hl₁ : BMetric.ConvergesTo ϱ x l₁)
    (hl₂ : BMetric.ConvergesTo ϱ x l₂) : l₁ = l₂ := by
  have hupper : Tendsto (fun n ↦ s * (ϱ (x n) l₁ + ϱ (x n) l₂)) atTop (nhds 0) := by
    simpa using (hl₁.add hl₂).const_mul s
  have hconst : Tendsto (fun _ : ℕ ↦ ϱ l₁ l₂) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ h.nonneg l₁ l₂) (fun n ↦ by
        rw [← h.symm l₁ (x n)]
        exact h.triangle l₁ (x n) l₂)
  exact h.eq_of_eq_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- Every convergent sequence under `IsSymmetricRelaxedTriangle` is zero-Cauchy
(`BMetric.IsCauchySeq`). -/
theorem IsSymmetricRelaxedTriangle.isCauchySeq_of_convergesTo {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsSymmetricRelaxedTriangle s ϱ) {x : ℕ → X} {l : X}
    (hx : BMetric.ConvergesTo ϱ x l) : BMetric.IsCauchySeq ϱ x := by
  intro ε hε
  have hδ : 0 < ε / (2 * s) := div_pos hε (mul_pos (by norm_num) h.pos)
  rcases (h.convergesTo_iff_eps.mp hx) _ hδ with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm' : ϱ (x m) l < ε / (2 * s) := hN m hm
  have hn' : ϱ (x n) l < ε / (2 * s) := hN n hn
  have htri : ϱ (x m) (x n) ≤ s * (ϱ (x m) l + ϱ (x n) l) := by
    simpa [h.symm l (x n)] using h.triangle (x m) l (x n)
  have hmul : s * (ϱ (x m) l + ϱ (x n) l) < s * (2 * (ε / (2 * s))) :=
    mul_lt_mul_of_pos_left (by linarith) h.pos
  have hsne : s ≠ 0 := h.pos.ne'
  have heq : s * (2 * (ε / (2 * s))) = ε := by field_simp [hsne]
  linarith

/-- Every convergent sequence in a $db$-metric space is zero-Cauchy (`BMetric.IsCauchySeq`). -/
theorem IsDbMetric.isCauchySeq_of_convergesTo {s : ℝ} {ϱ : X → X → ℝ} (h : IsDbMetric s ϱ)
    {x : ℕ → X} {l : X} (hx : BMetric.ConvergesTo ϱ x l) : BMetric.IsCauchySeq ϱ x :=
  h.isSymmetricRelaxedTriangle.isCauchySeq_of_convergesTo hx

/-- Every convergent sequence in a $db$-metric space satisfies
$\lim_{m, n \to \infty} \varrho(x_m, x_n) = 0$. -/
theorem IsDbMetric.tendsto_prod_atTop_nhds_zero_of_convergesTo {s : ℝ} {ϱ : X → X → ℝ}
    (h : IsDbMetric s ϱ) {x : ℕ → X} {l : X} (hx : BMetric.ConvergesTo ϱ x l) :
    Tendsto (fun p : ℕ × ℕ ↦ ϱ (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds 0) :=
  (tendsto_prod_atTop_nhds_zero_iff_isCauchySeq (fun m n ↦ h.nonneg (x n) (x m))).mpr
    (h.isCauchySeq_of_convergesTo hx)

end Sequences

/-! ### Complete Non-Degenerate $db$-Metric Space Witness ($s = 2$, Strictly Dislocated) -/

section DislocatedSqDist

/-- Canonical strictly dislocated $s = 2$ $db$-metric on $\mathbb{R} \times \mathbb{R}$ defined by
$\varrho((p_1, p_2), (q_1, q_2)) = (p_1 - q_1)^2 + (\max\{|p_2|, |q_2|\})^2$. -/
def dislocatedSqDist (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (max |p.2| |q.2|) ^ 2

/-- Definitional unfolding of `dislocatedSqDist`. -/
lemma dislocatedSqDist_def (p q : ℝ × ℝ) :
    dislocatedSqDist p q = (p.1 - q.1) ^ 2 + (max |p.2| |q.2|) ^ 2 := rfl

/-- Pointwise evaluation formula for `dislocatedSqDist`. -/
@[simp, grind =]
lemma dislocatedSqDist_apply (p q : ℝ × ℝ) :
    dislocatedSqDist p q = (p.1 - q.1) ^ 2 + (max |p.2| |q.2|) ^ 2 := rfl

/-- `dislocatedSqDist` is a $db$-metric on $\mathbb{R} \times \mathbb{R}$ with constant $s = 2$. -/
theorem isDbMetric_two_dislocatedSqDist : IsDbMetric 2 dislocatedSqDist := by
  refine ⟨by norm_num, fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _), fun p q h0 ↦ ?_,
    fun p q ↦ ?_, fun p q r ↦ ?_⟩
  · simp only [dislocatedSqDist_apply] at h0
    have hsq1 : (p.1 - q.1) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (max |p.2| |q.2|)]) (sq_nonneg _)
    have hsq2 : (max |p.2| |q.2|) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (p.1 - q.1)]) (sq_nonneg _)
    have hpq1 : p.1 = q.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1)
    have hmax0 : max |p.2| |q.2| = 0 := sq_eq_zero_iff.mp hsq2
    have hp2 : p.2 = 0 :=
      abs_eq_zero.mp (le_antisymm ((le_max_left |p.2| |q.2|).trans_eq hmax0) (abs_nonneg _))
    have hq2 : q.2 = 0 :=
      abs_eq_zero.mp (le_antisymm ((le_max_right |p.2| |q.2|).trans_eq hmax0) (abs_nonneg _))
    exact Prod.ext hpq1 (hp2.trans hq2.symm)
  · simp only [dislocatedSqDist_apply, max_comm |p.2| |q.2|]
    ring
  · simp only [dislocatedSqDist_apply]
    have h1 : (p.1 - r.1) ^ 2 ≤ 2 * ((p.1 - q.1) ^ 2 + (q.1 - r.1) ^ 2) := by
      have hdiff : 0 ≤ ((p.1 - q.1) - (q.1 - r.1)) ^ 2 := sq_nonneg _
      linarith
    have h2 : (max |p.2| |r.2|) ^ 2 ≤ (max |p.2| |q.2|) ^ 2 + (max |q.2| |r.2|) ^ 2 := by
      rcases le_total |p.2| |r.2| with hpr | hrp
      · rw [max_eq_right hpr]
        have hle : |r.2| ^ 2 ≤ (max |q.2| |r.2|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_right |q.2| |r.2|) 2
        linarith [sq_nonneg (max |p.2| |q.2|)]
      · rw [max_eq_left hrp]
        have hle : |p.2| ^ 2 ≤ (max |p.2| |q.2|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_left |p.2| |q.2|) 2
        linarith [sq_nonneg (max |q.2| |r.2|)]
    linarith [sq_nonneg (max |p.2| |q.2|), sq_nonneg (max |q.2| |r.2|)]

/-- Bundled `DbMetricSpace` on $\mathbb{R} \times \mathbb{R}$ equipped with `dislocatedSqDist` and
constant $s = 2$. -/
def dbMetricSpaceDislocatedSqDist : DbMetricSpace (ℝ × ℝ) :=
  isDbMetric_two_dislocatedSqDist.toDbMetricSpace

/-- Constant projection for `dbMetricSpaceDislocatedSqDist`. -/
@[simp, grind =]
lemma dbMetricSpaceDislocatedSqDist_s : dbMetricSpaceDislocatedSqDist.s = 2 := rfl

/-- Mapping projection for `dbMetricSpaceDislocatedSqDist`. -/
@[simp, grind =]
lemma dbMetricSpaceDislocatedSqDist_ϱ : dbMetricSpaceDislocatedSqDist.ϱ = dislocatedSqDist := rfl

/-- `dislocatedSqDist` is not a $db$-metric with constant $s = 1$, separating $db$-metrics with
$s > 1$ from Hitzler–Seda dislocated metrics. -/
theorem not_isDbMetric_one_dislocatedSqDist : ¬ IsDbMetric 1 dislocatedSqDist := by
  intro h
  have htri := h.triangle (0, 0) (1, 0) (2, 0)
  norm_num [dislocatedSqDist_apply] at htri

/-- `dislocatedSqDist` is not a Hitzler–Seda dislocated metric (`Metric.IsMetricLike`). -/
theorem not_isMetricLike_dislocatedSqDist : ¬ Metric.IsMetricLike dislocatedSqDist :=
  mt isDbMetric_one_iff_isMetricLike.mpr not_isDbMetric_one_dislocatedSqDist

/-- `dislocatedSqDist` is not a Matthews partial metric (`Metric.IsPartialMetric`). -/
theorem not_isPartialMetric_dislocatedSqDist : ¬ Metric.IsPartialMetric dislocatedSqDist :=
  mt isDbMetric_one_of_isPartialMetric not_isDbMetric_one_dislocatedSqDist

/-- `dislocatedSqDist` is not a Bakhtin–Czerwik $b$-metric for any constant $s \in \mathbb{R}$,
because points off the horizontal axis have strictly positive self-distance
(e.g. $\varrho((0, 1), (0, 1)) = 1$). -/
theorem not_isBMetric_dislocatedSqDist (s : ℝ) : ¬ BMetric.IsBMetric s dislocatedSqDist := by
  intro h
  have hself := h.self (0, 1)
  norm_num [dislocatedSqDist_apply] at hself

/-- The strictly dislocated $s = 2$ $db$-metric space $(\mathbb{R} \times \mathbb{R},
\mathrm{dislocatedSqDist})$ is complete (`BMetric.IsComplete`). -/
theorem isComplete_dislocatedSqDist : BMetric.IsComplete dislocatedSqDist := by
  intro p hp
  have hcauchy₁ : CauchySeq (fun n ↦ (p n).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hp (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    simp only [dislocatedSqDist_apply] at hlt
    have hsq : ((p m).1 - (p n).1) ^ 2 < ε ^ 2 := by
      linarith [sq_nonneg (max |(p m).2| |(p n).2|)]
    rw [Real.dist_eq]
    simpa [abs_of_pos hε] using sq_lt_sq.mp hsq
  rcases cauchySeq_tendsto_of_complete hcauchy₁ with ⟨l₁, hl₁⟩
  have hdiag₂ : Tendsto (fun n ↦ |(p n).2| ^ 2) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hp ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnn := hN n hn n hn
    simp only [dislocatedSqDist_apply, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      max_self] at hnn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  refine ⟨(l₁, 0), ?_⟩
  rw [BMetric.convergesTo_iff]
  have hsub₁ : Tendsto (fun n ↦ ((p n).1 - l₁) ^ 2) atTop (nhds 0) := by
    simpa using (hl₁.sub_const l₁).pow 2
  have hsum : Tendsto (fun n ↦ ((p n).1 - l₁) ^ 2 + |(p n).2| ^ 2) atTop (nhds 0) := by
    simpa using hsub₁.add hdiag₂
  refine hsum.congr fun n ↦ ?_
  simp [dislocatedSqDist_apply]

/-- Non-degenerate harmonic sequence $p_n = ((n + 1)^{-1}, (n + 1)^{-1})$ in
$\mathbb{R} \times \mathbb{R}$ whose terms all have strictly positive self-distance under
`dislocatedSqDist`. -/
noncomputable def invSuccPairSeq (n : ℕ) : ℝ × ℝ :=
  (1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1))

/-- Every term of `invSuccPairSeq` has strictly positive self-distance under `dislocatedSqDist`. -/
theorem dislocatedSqDist_invSuccPairSeq_self_pos (n : ℕ) :
    0 < dislocatedSqDist (invSuccPairSeq n) (invSuccPairSeq n) := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  simp only [invSuccPairSeq, dislocatedSqDist_apply, sub_self, max_self, abs_of_pos hpos]
  positivity

/-- The strictly dislocated sequence `invSuccPairSeq` converges to $(0, 0)$ under
`dislocatedSqDist`. -/
theorem convergesTo_dislocatedSqDist_invSuccPairSeq :
    BMetric.ConvergesTo dislocatedSqDist invSuccPairSeq (0, 0) := by
  rw [BMetric.convergesTo_iff]
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
    simpa using hinv.pow 2
  have htwo : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)
      atTop (nhds 0) := by
    simpa using hsq.add hsq
  refine htwo.congr fun n ↦ ?_
  simp [invSuccPairSeq, dislocatedSqDist_apply]

/-- The strictly dislocated sequence `invSuccPairSeq` is zero-Cauchy under `dislocatedSqDist`. -/
theorem isCauchySeq_dislocatedSqDist_invSuccPairSeq :
    BMetric.IsCauchySeq dislocatedSqDist invSuccPairSeq :=
  isDbMetric_two_dislocatedSqDist.isCauchySeq_of_convergesTo
    convergesTo_dislocatedSqDist_invSuccPairSeq

end DislocatedSqDist

end Papers.arxiv_2604_14173
