module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Notes on q-normed
   Spaces in Constructive Analysis", arXiv:2606.25236, https://arxiv.org/abs/2606.25236.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.UniformFilterBasis

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Foundations of q-Normed Spaces

Foundational definitions, canonical benchmarks, topological and sequential structures, locally
convex bridges, bounded linear mappings, and finite locatedness properties of real q-normed spaces
from the "Introduction" section of Douglas S. Bridges, *Notes on q-normed Spaces in Constructive
Analysis* (`arXiv:2606.25236v1`), proved under standard Lean axioms while preserving constructive
trisection and locatedness bridges.

## Main declarations

* `IsOrderLocatedAbove`, `exists_isLUB_of_isOrderLocatedAbove`, `IsLUB.isOrderLocatedAbove`:
  order-locatedness above and interval-trisection proof of the constructive LUB principle.
* `IsQNorm`, `IsNormable`, `qnorm`, `QNormedAsNormed`, `normQNormFamily`, `linftyCoordQNorm`,
  `seqCoordSeminorm`: q-normed space mixin, normability, supremum norm, normed wrapper, and
  canonical positive/negative benchmarks.
* `openBall`, `closedBall`, `unitBall`, `IsQOpen`, `qnormTopology`, `qClosure`, `IsQClosed`,
  `IsQDenseIn`, `IsQSeparable`, `literalOpenBall`, `asympUnitRealQNorm`: balls, `τ_{qX}` topology,
  and open-ball discrepancy counterexample.
* `IsQContinuousAt`, `IsQUniformContinuousOn`, `IsQBiUniformContinuousOn`,
  `isQContinuousAt_of_locConvex_continuousAt`,
  `isQUniformContinuousOn_of_locConvex_uniformContinuous`, `IsQConvergent`, `IsQCauchy`,
  `IsQCompleteSet`, `IsQComplete`: continuity, locally convex bridges, sequences, and completeness.
* `IsQBoundFor`, `IsQBoundedLinear`, `linear_continuous_bounded_tfae`: bounded linear mappings.
* `IsFinitelyEnumerable`, `IsQLocatedIn`, `IsQLocated`, `located_zero_normable_tfae`: locatedness.

## Source correspondence

* Constructive LUB (`BVtech` 2.1.18): `exists_isLUB_of_isOrderLocatedAbove`,
  `IsLUB.isOrderLocatedAbove`.
* Equation `\label{ab1}` and "Introduction" definitions: `IsQNorm`, `IsNormable`, `qnorm`,
  `QNormedAsNormed`, `normQNormFamily`, `linftyCoordQNorm`, `openBall`, `closedBall`, `unitBall`,
  `qnormTopology`, `qClosure`, `IsQClosed`, `IsQDenseIn`, `IsQSeparable`.
* Proposition 1 (`\label{mar31p1}`): `isQContinuousAt_of_locConvex_continuousAt`,
  `isQContinuousAt_of_finset_sum_lt`.
* Proposition 2 (`\label{apr08p1}`): `isQUniformContinuousOn_of_locConvex_uniformContinuous`,
  `isQUniformContinuousOn_of_finset_sum_lt`.
* "Introduction" sequential properties: `IsQConvergent.unique`,
  `IsQContinuousAt.isQConvergent_comp`, `IsQUniformContinuousOn.isQCauchy_comp`,
  `IsQBiUniformContinuousOn.isQCompleteSet_range`.
* Proposition 3 (`\label{feb13p1}`): `isQBoundFor_apply_iff_le_mul_qnorm`,
  `linear_continuous_bounded_tfae`.
* Proposition 5 (`\label{mar03p2}`): `isQLocated_singleton_iff_forall_sub_isNormable`,
  `located_zero_normable_tfae`.
-/

public section

open scoped NNReal ENNReal Topology Uniformity

namespace Papers.arxiv_2606_25236

/-! ### 1. Constructive Least-Upper-Bound Principle -/

section OrderLocatedAbove

/-- A subset `A ⊆ ℝ` is order-located above if for every `α < β`, either `β` strictly bounds `A`
from above or `A` contains an element strictly above `α`. -/
def IsOrderLocatedAbove (A : Set ℝ) : Prop :=
  ∀ α β : ℝ, α < β → (∀ a ∈ A, a < β) ∨ (∃ a ∈ A, α < a)
theorem isOrderLocatedAbove_def (A : Set ℝ) :
    IsOrderLocatedAbove A = ∀ α β : ℝ, α < β → (∀ a ∈ A, a < β) ∨ (∃ a ∈ A, α < a) := by rfl
@[simp, grind =] theorem isOrderLocatedAbove_iff {A : Set ℝ} :
    IsOrderLocatedAbove A ↔ ∀ α β : ℝ, α < β → (∀ a ∈ A, a < β) ∨ (∃ a ∈ A, α < a) := by rfl

/-- Any subset of `ℝ` admitting a least upper bound is order-located above. -/
theorem IsLUB.isOrderLocatedAbove {A : Set ℝ} {s : ℝ} (hs : IsLUB A s) :
    IsOrderLocatedAbove A := by
  intro α β hαβ
  by_cases hsβ : s < β
  · exact Or.inl fun a ha ↦ (hs.1 ha).trans_lt hsβ
  · exact Or.inr (by by_contra! hle; linarith [hs.2 hle])

private noncomputable def trisectStep (A : Set ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if ∀ a ∈ A, a < (p.1 + 2 * p.2) / 3 then (p.1, (p.1 + 2 * p.2) / 3)
  else ((2 * p.1 + p.2) / 3, p.2)

private noncomputable def trisectSeq (A : Set ℝ) (a₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, b₀)
  | n + 1 => trisectStep A (trisectSeq A a₀ b₀ n)

/-- Constructive least-upper-bound principle proved by explicit interval trisection and Cauchy
completeness of `ℝ`, using nonemptiness, boundedness above, and order-locatedness above. -/
theorem exists_isLUB_of_isOrderLocatedAbove {A : Set ℝ} (hA : A.Nonempty) (hbdd : BddAbove A)
    (hloc : IsOrderLocatedAbove A) : ∃ s : ℝ, IsLUB A s := by
  classical
  let a₀ : ℝ := hA.choose
  have ha₀ : a₀ ∈ A := hA.choose_spec
  let b₀ : ℝ := max a₀ hbdd.choose + 1
  have hb₀ : ∀ a ∈ A, a ≤ b₀ := fun a ha ↦ by
    linarith [hbdd.choose_spec ha, le_max_right a₀ hbdd.choose]
  have ha₀b₀ : 0 < b₀ - a₀ := by linarith [le_max_left a₀ hbdd.choose]
  let seq := trisectSeq A a₀ b₀
  have hinv : ∀ n : ℕ, (seq n).2 - (seq n).1 = (2 / 3 : ℝ) ^ n * (b₀ - a₀) ∧
      (∃ a ∈ A, (seq n).1 ≤ a) ∧ (∀ a ∈ A, a ≤ (seq n).2) := by
    intro n; induction n with
    | zero => exact ⟨by simp [seq, trisectSeq], ⟨a₀, ha₀, le_rfl⟩, hb₀⟩
    | succ n ih =>
      rcases ih with ⟨hlen, hlo, hhi⟩
      have hpos : 0 < (seq n).2 - (seq n).1 := by rw [hlen]; positivity
      set lo := (seq n).1; set hi := (seq n).2
      have huv : (2 * lo + hi) / 3 < (lo + 2 * hi) / 3 := by linarith
      change (trisectStep A (lo, hi)).2 - (trisectStep A (lo, hi)).1 =
          (2 / 3 : ℝ) ^ (n + 1) * (b₀ - a₀) ∧
        (∃ a ∈ A, (trisectStep A (lo, hi)).1 ≤ a) ∧ (∀ a ∈ A, a ≤ (trisectStep A (lo, hi)).2)
      dsimp [trisectStep]; split_ifs with hlt
      · refine ⟨by rw [show (lo + 2 * hi) / 3 - lo = (2 / 3 : ℝ) * (hi - lo) by ring, hlen]; ring,
          hlo, fun a ha ↦ (hlt a ha).le⟩
      · obtain ⟨a, haA, hua⟩ := (hloc ((2 * lo + hi) / 3) ((lo + 2 * hi) / 3) huv).resolve_left hlt
        refine ⟨by rw [show hi - (2 * lo + hi) / 3 = (2 / 3 : ℝ) * (hi - lo) by ring, hlen]; ring,
          ⟨a, haA, hua.le⟩, hhi⟩
  have hstep : ∀ n : ℕ, (seq n).1 ≤ (seq (n + 1)).1 ∧ (seq (n + 1)).2 ≤ (seq n).2 := fun n ↦ by
    have hpos : 0 < (seq n).2 - (seq n).1 := by rw [(hinv n).1]; positivity
    change (seq n).1 ≤ (trisectStep A (seq n)).1 ∧ (trisectStep A (seq n)).2 ≤ (seq n).2
    dsimp [trisectStep]; split_ifs <;> constructor <;> linarith
  have hmono_lo : Monotone fun n ↦ (seq n).1 := monotone_nat_of_le_succ fun n ↦ (hstep n).1
  have hanti_hi : Antitone fun n ↦ (seq n).2 := antitone_nat_of_succ_le fun n ↦ (hstep n).2
  have hlo_le_hi : ∀ n : ℕ, (seq n).1 ≤ (seq n).2 := fun n ↦ by
    have hpos : 0 < (seq n).2 - (seq n).1 := by rw [(hinv n).1]; positivity
    linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n * (b₀ - a₀)) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const
      (b₀ - a₀)
  have hcauchy : CauchySeq fun n ↦ (seq n).1 := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hN' : (2 / 3 : ℝ) ^ N * (b₀ - a₀) < ε := by
      have hdist := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hinv N).1, hmono_lo hm, hmono_lo hn,
      (hlo_le_hi m).trans (hanti_hi hm), (hlo_le_hi n).trans (hanti_hi hn)]
  obtain ⟨s, hs_lo⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hs_hi : Filter.Tendsto (fun n ↦ (seq n).2) Filter.atTop (𝓝 s) := by
    have heq : (fun n ↦ (seq n).2) = fun n ↦ (seq n).1 + (2 / 3 : ℝ) ^ n * (b₀ - a₀) := by
      ext n; linarith [(hinv n).1]
    rw [heq]; simpa using hs_lo.add htend
  refine ⟨s, fun a ha ↦ ge_of_tendsto hs_hi (.of_forall fun n ↦ (hinv n).2.2 a ha), fun c hc ↦ ?_⟩
  refine le_of_tendsto hs_lo (.of_forall fun n ↦ ?_)
  obtain ⟨a, haA, hloa⟩ := (hinv n).2.1; exact hloa.trans (hc haA)

end OrderLocatedAbove

/-! ### 2. q-Normed Spaces, Normability & Canonical Benchmark Instances -/

section QNormedSpace

/-- A real q-norm on `X` is a nonempty family `p : SeminormFamily ℝ X I` of seminorms that is
pointwise bounded above and separates points. -/
class IsQNorm {I X : Type*} [AddCommGroup X] [Module ℝ X]
    (p : SeminormFamily ℝ X I) : Prop where
  /-- The seminorm index type is nonempty. -/
  nonempty_index : Nonempty I
  /-- For each vector `x`, the set `{p i x | i : I}` is bounded above in `ℝ`. -/
  bddAbove_range : ∀ x : X, BddAbove (Set.range fun i ↦ p i x)
  /-- A vector annihilated by every seminorm in the family is zero. -/
  eq_zero_of_forall_apply_eq_zero : ∀ x : X, (∀ i : I, p i x = 0) → x = 0

section BasicAPI

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {p : SeminormFamily ℝ X I}

/-- Extracts nonemptiness of the index type `I` from `[IsQNorm p]`. -/
theorem IsQNorm.index_nonempty (p : SeminormFamily ℝ X I) [IsQNorm p] : Nonempty I :=
  IsQNorm.nonempty_index (p := p)

/-- In a q-normed space, `x = 0` iff every seminorm of `x` is zero. -/
theorem eq_zero_iff_forall_apply_eq_zero [IsQNorm p] {x : X} : x = 0 ↔ ∀ i : I, p i x = 0 :=
  ⟨by rintro rfl i; simp, IsQNorm.eq_zero_of_forall_apply_eq_zero x⟩

/-- In a q-normed space, `x ≠ 0` iff some seminorm of `x` is strictly positive. -/
theorem ne_zero_iff_exists_apply_pos [IsQNorm p] {x : X} : x ≠ 0 ↔ ∃ i : I, 0 < p i x := by
  rw [ne_eq, eq_zero_iff_forall_apply_eq_zero (p := p)]; push Not
  exact exists_congr fun i ↦ ⟨fun h ↦ lt_of_le_of_ne (apply_nonneg (p i) x) (Ne.symm h), ne_of_gt⟩

/-- Equality characterization in a q-normed space: `x = y` iff `p i (x - y) = 0` for all `i`. -/
theorem eq_iff_forall_sub_eq_zero [IsQNorm p] {x y : X} : x = y ↔ ∀ i : I, p i (x - y) = 0 := by
  rw [← sub_eq_zero, eq_zero_iff_forall_apply_eq_zero (p := p)]

/-- Inequality characterization in a q-normed space: `x ≠ y` iff `0 < p i (x - y)` for some `i`. -/
theorem ne_iff_exists_sub_pos [IsQNorm p] {x y : X} : x ≠ y ↔ ∃ i : I, 0 < p i (x - y) := by
  rw [ne_eq, eq_iff_forall_sub_eq_zero (p := p)]; push Not
  exact exists_congr fun i ↦
    ⟨fun h ↦ lt_of_le_of_ne (apply_nonneg (p i) (x - y)) (Ne.symm h), ne_of_gt⟩

/-- An element `x : X` is normable with respect to `p` if `{p i x | i : I}` admits a least upper
bound in `ℝ`. -/
def IsNormable (p : SeminormFamily ℝ X I) (x : X) : Prop :=
  ∃ s : ℝ, IsLUB (Set.range fun i ↦ p i x) s
theorem isNormable_def (p : SeminormFamily ℝ X I) (x : X) :
    IsNormable p x = ∃ s : ℝ, IsLUB (Set.range fun i ↦ p i x) s := by rfl
@[simp, grind =] theorem isNormable_iff {x : X} :
    IsNormable p x ↔ ∃ s : ℝ, IsLUB (Set.range fun i ↦ p i x) s := by rfl

/-- The supremum norm `⨆ i : I, p i x` associated with a seminorm family `p`. -/
noncomputable def qnorm (p : SeminormFamily ℝ X I) (x : X) : ℝ := ⨆ i : I, p i x
theorem qnorm_def (p : SeminormFamily ℝ X I) (x : X) : qnorm p x = ⨆ i : I, p i x := by rfl

/-- If `x` is normable with respect to `p`, the index type `I` is nonempty. -/
theorem IsNormable.nonempty_index {x : X} (hx : IsNormable p x) : Nonempty I := by
  obtain ⟨s, hs⟩ := hx; by_contra hI; rw [not_nonempty_iff] at hI
  have hub : s - 1 ∈ upperBounds (Set.range fun i : I ↦ p i x) := fun _ ⟨i, _⟩ ↦ isEmptyElim i
  linarith [hs.2 hub]

/-- If `x` is normable with respect to `p`, `qnorm p x` is the least upper bound of `{p i x}`. -/
theorem IsNormable.isLUB_qnorm {x : X} (hx : IsNormable p x) :
    IsLUB (Set.range fun i ↦ p i x) (qnorm p x) := by
  have : Nonempty I := hx.nonempty_index; obtain ⟨s, hs⟩ := hx; rwa [qnorm, hs.ciSup_eq]

/-- Each seminorm is bounded above by `qnorm p x` when `x` is normable. -/
theorem IsNormable.apply_le_qnorm {x : X} (hx : IsNormable p x) (i : I) :
    p i x ≤ qnorm p x := hx.isLUB_qnorm.1 ⟨i, rfl⟩

/-- Upper-bound characterization of `qnorm p x` for a normable element `x`. -/
theorem IsNormable.qnorm_le_iff {x : X} (hx : IsNormable p x) {c : ℝ} :
    qnorm p x ≤ c ↔ ∀ i : I, p i x ≤ c :=
  ⟨fun hc i ↦ (hx.apply_le_qnorm i).trans hc,
    fun hc ↦ hx.isLUB_qnorm.2 (by rintro _ ⟨i, rfl⟩; exact hc i)⟩

/-- Under standard Lean axioms, every element of a q-normed space is normable via completeness of
`ℝ` (whereas constructively normability of all elements is strictly stronger in spaces such as
`L_∞`). -/
theorem isNormable_of_isQNorm [IsQNorm p] (x : X) : IsNormable p x := by
  have : Nonempty I := IsQNorm.index_nonempty p
  exact ⟨qnorm p x, isLUB_ciSup (IsQNorm.bddAbove_range x)⟩

/-- Each seminorm in a q-normed space is bounded above by `qnorm p x`. -/
theorem apply_le_qnorm [IsQNorm p] (x : X) (i : I) : p i x ≤ qnorm p x :=
  (isNormable_of_isQNorm x).apply_le_qnorm i

/-- Upper-bound characterization `qnorm p x ≤ c ↔ ∀ i, p i x ≤ c` in a q-normed space. -/
theorem qnorm_le_iff [IsQNorm p] {x : X} {c : ℝ} : qnorm p x ≤ c ↔ ∀ i : I, p i x ≤ c :=
  (isNormable_of_isQNorm x).qnorm_le_iff

/-- Strict lower-bound characterization `c < qnorm p x ↔ ∃ i, c < p i x` in a q-normed space. -/
theorem lt_qnorm_iff [IsQNorm p] {x : X} {c : ℝ} : c < qnorm p x ↔ ∃ i : I, c < p i x := by
  rw [← not_le, qnorm_le_iff]; push Not; rfl

/-- `qnorm p x` is nonnegative for every `p` and `x`. -/
theorem qnorm_nonneg (p : SeminormFamily ℝ X I) (x : X) : 0 ≤ qnorm p x :=
  Real.iSup_nonneg fun i ↦ apply_nonneg (p i) x

@[simp] theorem qnorm_zero (p : SeminormFamily ℝ X I) : qnorm p 0 = 0 := by simp [qnorm]
@[simp] theorem qnorm_neg (p : SeminormFamily ℝ X I) (x : X) : qnorm p (-x) = qnorm p x := by
  simp_rw [qnorm, map_neg_eq_map]

/-- Symmetry of `qnorm` on differences: `qnorm p (x - y) = qnorm p (y - x)`. -/
theorem qnorm_sub_comm (p : SeminormFamily ℝ X I) (x y : X) :
    qnorm p (x - y) = qnorm p (y - x) := by rw [← neg_sub, qnorm_neg]

/-- Homogeneous scaling of `qnorm` under real scalar multiplication. -/
theorem qnorm_smul (p : SeminormFamily ℝ X I) (c : ℝ) (x : X) :
    qnorm p (c • x) = ‖c‖ * qnorm p x := by
  simp_rw [qnorm, map_smul_eq_mul]
  exact (Real.mul_iSup_of_nonneg (norm_nonneg c) fun i ↦ p i x).symm

/-- Triangle inequality for `qnorm` on a q-normed space. -/
theorem qnorm_add_le [IsQNorm p] (x y : X) : qnorm p (x + y) ≤ qnorm p x + qnorm p y :=
  qnorm_le_iff.mpr fun i ↦
    (map_add_le_add (p i) x y).trans (add_le_add (apply_le_qnorm x i) (apply_le_qnorm y i))

/-- Subadditive difference bound for `qnorm` on a q-normed space. -/
theorem qnorm_sub_le [IsQNorm p] (x y z : X) :
    qnorm p (x - z) ≤ qnorm p (x - y) + qnorm p (y - z) := by
  simpa [sub_add_sub_cancel] using qnorm_add_le (p := p) (x - y) (y - z)

/-- `qnorm p x = 0` iff `x = 0` on a q-normed space. -/
theorem qnorm_eq_zero_iff [IsQNorm p] {x : X} : qnorm p x = 0 ↔ x = 0 :=
  ⟨fun hx ↦ (eq_zero_iff_forall_apply_eq_zero (p := p)).mpr fun i ↦
      le_antisymm (hx ▸ apply_le_qnorm (p := p) x i) (apply_nonneg (p i) x),
    by rintro rfl; exact qnorm_zero p⟩

/-- `0 < qnorm p x` iff `x ≠ 0` on a q-normed space. -/
theorem qnorm_pos_iff [IsQNorm p] {x : X} : 0 < qnorm p x ↔ x ≠ 0 := by
  rw [ne_eq, ← qnorm_eq_zero_iff (p := p)]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (qnorm_nonneg p x) (Ne.symm h)⟩

end BasicAPI

/-! #### Wrapper `QNormedAsNormed p` -/

/-- One-field wrapper equipping `X` with the norm `qnorm p` without clashing with pre-existing
topological or norm instances on `X`. -/
@[ext]
structure QNormedAsNormed {I X : Type*} [AddCommGroup X] [Module ℝ X]
    (p : SeminormFamily ℝ X I) where
  /-- Wraps a vector of `X` in `QNormedAsNormed p`. -/
  ofVal ::
  /-- The underlying vector in `X`. -/
  val : X

namespace QNormedAsNormed

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {p : SeminormFamily ℝ X I}

/-- Zero element of `QNormedAsNormed p`. -/
instance instZero : Zero (QNormedAsNormed p) := ⟨⟨0⟩⟩
/-- Addition on `QNormedAsNormed p`. -/
instance instAdd : Add (QNormedAsNormed p) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `QNormedAsNormed p`. -/
instance instNeg : Neg (QNormedAsNormed p) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `QNormedAsNormed p`. -/
instance instSub : Sub (QNormedAsNormed p) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar multiplication on `QNormedAsNormed p`. -/
instance instSMul {R : Type*} [SMul R X] : SMul R (QNormedAsNormed p) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp] theorem val_zero : (0 : QNormedAsNormed p).val = 0 := by rfl
@[simp] theorem val_add (x y : QNormedAsNormed p) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem val_neg (x : QNormedAsNormed p) : (-x).val = -x.val := by rfl
@[simp] theorem val_sub (x y : QNormedAsNormed p) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem val_smul {R : Type*} [SMul R X] (r : R) (x : QNormedAsNormed p) :
    (r • x).val = r • x.val := by rfl
@[simp] theorem ofVal_zero : ofVal (p := p) 0 = 0 := by rfl
@[simp] theorem ofVal_add (x y : X) : ofVal (p := p) (x + y) = ofVal x + ofVal y := by rfl
@[simp] theorem ofVal_neg (x : X) : ofVal (p := p) (-x) = -ofVal x := by rfl
@[simp] theorem ofVal_sub (x y : X) : ofVal (p := p) (x - y) = ofVal x - ofVal y := by rfl
@[simp] theorem ofVal_smul {R : Type*} [SMul R X] (r : R) (x : X) :
    ofVal (p := p) (r • x) = r • ofVal x := by rfl

/-- Additive commutative group structure on `QNormedAsNormed p` transported from `X`. -/
instance instAddCommGroup : AddCommGroup (QNormedAsNormed p) where
  add_assoc _ _ _ := QNormedAsNormed.ext (add_assoc _ _ _)
  zero_add _ := QNormedAsNormed.ext (zero_add _)
  add_zero _ := QNormedAsNormed.ext (add_zero _)
  nsmul n x := n • x
  nsmul_zero _ := QNormedAsNormed.ext (zero_smul ℕ _)
  nsmul_succ n x := QNormedAsNormed.ext (succ_nsmul x.val n)
  zsmul z x := z • x
  zsmul_zero' _ := QNormedAsNormed.ext (zero_zsmul _)
  zsmul_succ' n x := QNormedAsNormed.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := QNormedAsNormed.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := QNormedAsNormed.ext (neg_add_cancel _)
  add_comm _ _ := QNormedAsNormed.ext (add_comm _ _)
  sub_eq_add_neg _ _ := QNormedAsNormed.ext (sub_eq_add_neg _ _)

/-- Real module structure on `QNormedAsNormed p` transported from `X`. -/
instance instModuleReal : Module ℝ (QNormedAsNormed p) where
  one_smul _ := QNormedAsNormed.ext (one_smul ℝ _)
  mul_smul _ _ _ := QNormedAsNormed.ext (mul_smul _ _ _)
  smul_zero _ := QNormedAsNormed.ext (smul_zero _)
  smul_add _ _ _ := QNormedAsNormed.ext (smul_add _ _ _)
  add_smul _ _ _ := QNormedAsNormed.ext (add_smul _ _ _)
  zero_smul _ := QNormedAsNormed.ext (zero_smul ℝ _)

/-- Canonical `ℝ`-linear equivalence between `X` and `QNormedAsNormed p`. -/
def linearEquiv (p : SeminormFamily ℝ X I) : X ≃ₗ[ℝ] QNormedAsNormed p where
  toFun := ofVal; invFun := val; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem linearEquiv_apply (x : X) : linearEquiv p x = ofVal x := by rfl
@[simp] theorem linearEquiv_symm_apply (x : QNormedAsNormed p) :
    (linearEquiv p).symm x = x.val := by rfl

/-- Normed additive commutative group structure on `QNormedAsNormed p` induced by `qnorm p`. -/
noncomputable instance instNormedAddCommGroup [IsQNorm p] :
    NormedAddCommGroup (QNormedAsNormed p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ qnorm p x.val
      map_zero' := qnorm_zero p
      add_le' := fun x y ↦ qnorm_add_le x.val y.val
      neg' := fun x ↦ qnorm_neg p x.val
      eq_zero_of_map_eq_zero' := fun _ hx ↦
        QNormedAsNormed.ext ((qnorm_eq_zero_iff (p := p)).mp hx) }

/-- Real normed space structure on `QNormedAsNormed p` induced by `qnorm p`. -/
noncomputable instance instNormedSpaceReal [IsQNorm p] : NormedSpace ℝ (QNormedAsNormed p) where
  norm_smul_le c x := (qnorm_smul p c x.val).le

@[simp] theorem norm_ofVal [IsQNorm p] (x : X) : ‖ofVal (p := p) x‖ = qnorm p x := by rfl
theorem norm_eq_qnorm_val [IsQNorm p] (x : QNormedAsNormed p) : ‖x‖ = qnorm p x.val := by rfl
@[simp] theorem dist_ofVal [IsQNorm p] (x y : X) :
    dist (ofVal (p := p) x) (ofVal (p := p) y) = qnorm p (x - y) := dist_eq_norm (ofVal x) (ofVal y)

end QNormedAsNormed

/-! #### Canonical Benchmark Instances -/

/-- Any real seminormed space `E` carries the singleton seminorm family indexed by `Unit`. -/
noncomputable def normQNormFamily (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    SeminormFamily ℝ E Unit := fun _ ↦ normSeminorm ℝ E
@[simp] theorem normQNormFamily_apply (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Unit) (x : E) : normQNormFamily E u x = ‖x‖ := by rfl

/-- Every real normed space `(E, ‖·‖)` is a q-normed space via `normQNormFamily E`. -/
instance instIsQNormNormQNormFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsQNorm (normQNormFamily E) where
  nonempty_index := ⟨()⟩
  bddAbove_range x := ⟨‖x‖, by rintro _ ⟨⟨⟩, rfl⟩; exact le_rfl⟩
  eq_zero_of_forall_apply_eq_zero x hx := norm_eq_zero.mp (hx ())

@[simp] theorem qnorm_normQNormFamily {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : qnorm (normQNormFamily E) x = ‖x‖ := by simp [qnorm, normQNormFamily]

/-- Countable coordinate seminorm family `x ↦ |x n|` on `ℓ^∞(ℕ, ℝ)`. -/
noncomputable def linftyCoordQNorm : SeminormFamily ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) ℕ :=
  fun n ↦ (normSeminorm ℝ ℝ).comp (lp.evalₗ (fun _ : ℕ ↦ ℝ) ⊤ n)
@[simp] theorem linftyCoordQNorm_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    linftyCoordQNorm n x = ‖x n‖ := by rfl

/-- `ℓ^∞(ℕ, ℝ)` equipped with `linftyCoordQNorm` is an infinite-dimensional q-normed space. -/
instance instIsQNormLinftyCoordQNorm : IsQNorm linftyCoordQNorm where
  nonempty_index := ⟨0⟩
  bddAbove_range x := (lp.memℓp x).bddAbove
  eq_zero_of_forall_apply_eq_zero x hx := by ext n; exact norm_eq_zero.mp (hx n)

@[simp] theorem qnorm_linftyCoordQNorm (x : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    qnorm linftyCoordQNorm x = ‖x‖ := by rw [qnorm, lp.norm_eq_ciSup]; rfl

/-- Coordinate seminorm family on the unrestricted sequence space `ℕ → ℝ`. -/
noncomputable def seqCoordSeminorm : SeminormFamily ℝ (ℕ → ℝ) ℕ :=
  fun n ↦ (normSeminorm ℝ ℝ).comp (LinearMap.proj n)
@[simp] theorem seqCoordSeminorm_apply (n : ℕ) (x : ℕ → ℝ) : seqCoordSeminorm n x = ‖x n‖ := by rfl

/-- Negative benchmark: the unbounded sequence `n ↦ (n : ℝ)` is not normable in `ℕ → ℝ`. -/
theorem not_isNormable_seqCoordSeminorm_natCast :
    ¬ IsNormable seqCoordSeminorm (fun n : ℕ ↦ (n : ℝ)) := by
  rintro ⟨s, hs⟩; obtain ⟨n, hn⟩ := exists_nat_gt s
  have hle : seqCoordSeminorm n (fun k : ℕ ↦ (k : ℝ)) ≤ s := hs.1 ⟨n, rfl⟩
  simp only [seqCoordSeminorm_apply, Real.norm_natCast] at hle; linarith

end QNormedSpace

/-! ### 3. Balls, `τ_{qX}` Topology, Closure/Density/Separability & Open-Ball Discrepancy -/

section BallsAndTopology

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {p : SeminormFamily ℝ X I}

/-- Open q-ball at `a` of radius `r`, requiring `0 < r' < r` with `∀ i, p i (x - a) < r'`. -/
def openBall (p : SeminormFamily ℝ X I) (a : X) (r : ℝ) : Set X :=
  {x : X | ∃ r' : ℝ, 0 < r' ∧ r' < r ∧ ∀ i : I, p i (x - a) < r'}
theorem openBall_def (p : SeminormFamily ℝ X I) (a : X) (r : ℝ) :
    openBall p a r = {x : X | ∃ r' : ℝ, 0 < r' ∧ r' < r ∧ ∀ i : I, p i (x - a) < r'} := by rfl
@[simp, grind =] theorem mem_openBall_iff {a x : X} {r : ℝ} :
    x ∈ openBall p a r ↔ ∃ r' : ℝ, 0 < r' ∧ r' < r ∧ ∀ i : I, p i (x - a) < r' := by rfl

/-- Closed q-ball centered at `a` of radius `r`, defined by `∀ i, p i (x - a) ≤ r`. -/
def closedBall (p : SeminormFamily ℝ X I) (a : X) (r : ℝ) : Set X :=
  {x : X | ∀ i : I, p i (x - a) ≤ r}
theorem closedBall_def (p : SeminormFamily ℝ X I) (a : X) (r : ℝ) :
    closedBall p a r = {x : X | ∀ i : I, p i (x - a) ≤ r} := by rfl
@[simp, grind =] theorem mem_closedBall_iff {a x : X} {r : ℝ} :
    x ∈ closedBall p a r ↔ ∀ i : I, p i (x - a) ≤ r := by rfl

/-- Closed unit ball `B_X = closedBall p 0 1` of `(X, p)`. -/
def unitBall (p : SeminormFamily ℝ X I) : Set X := closedBall p 0 1
theorem unitBall_def (p : SeminormFamily ℝ X I) : unitBall p = closedBall p 0 1 := by rfl
@[simp, grind =] theorem mem_unitBall_iff {x : X} :
    x ∈ unitBall p ↔ ∀ i : I, p i x ≤ 1 := by simp [unitBall]

/-- `0` belongs to `unitBall p`. -/
theorem zero_mem_unitBall (p : SeminormFamily ℝ X I) : (0 : X) ∈ unitBall p := by simp

/-- `unitBall p` is symmetric under negation. -/
theorem neg_mem_unitBall {x : X} (hx : x ∈ unitBall p) : -x ∈ unitBall p := by
  rw [mem_unitBall_iff] at hx ⊢; intro i; rw [map_neg_eq_map]; exact hx i

/-- `unitBall p` is closed under scalar multiplication by scalars of norm at most `1`. -/
theorem smul_mem_unitBall {c : ℝ} {x : X} (hc : ‖c‖ ≤ 1) (hx : x ∈ unitBall p) :
    c • x ∈ unitBall p := by
  rw [mem_unitBall_iff] at hx ⊢; intro i; rw [map_smul_eq_mul]
  exact (mul_le_mul hc (hx i) (apply_nonneg _ _) zero_le_one).trans_eq (one_mul 1)

/-- The center `a` belongs to `openBall p a r` whenever `0 < r`. -/
theorem mem_openBall_self {a : X} {r : ℝ} (hr : 0 < r) : a ∈ openBall p a r :=
  ⟨r / 2, half_pos hr, half_lt_self hr, fun _ ↦ by simp [half_pos hr]⟩

/-- Monotonicity of `openBall` in the radius. -/
theorem openBall_mono {a : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : openBall p a r₁ ⊆ openBall p a r₂ :=
  fun _ ⟨r', hr'0, hr'1, hx⟩ ↦ ⟨r', hr'0, hr'1.trans_le hr, hx⟩

/-- For `r ≤ 0`, `openBall p a r` is empty. -/
theorem openBall_eq_empty_of_nonpos {a : X} {r : ℝ} (hr : r ≤ 0) : openBall p a r = ∅ := by
  ext x; simp only [mem_openBall_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨r', hr'0, hr'r, _⟩; linarith

/-- Every open q-ball is contained in the corresponding closed q-ball. -/
theorem openBall_subset_closedBall (p : SeminormFamily ℝ X I) (a : X) (r : ℝ) :
    openBall p a r ⊆ closedBall p a r :=
  fun _ ⟨_, _, hr'r, hx⟩ i ↦ ((hx i).trans hr'r).le

/-- On a q-normed space, `x ∈ openBall p a r ↔ qnorm p (x - a) < r` for every `r : ℝ`. -/
theorem mem_openBall_iff_qnorm_lt [IsQNorm p] {a x : X} {r : ℝ} :
    x ∈ openBall p a r ↔ qnorm p (x - a) < r := by
  refine ⟨fun ⟨r', _, hr'r, hx⟩ ↦ (qnorm_le_iff.mpr fun i ↦ (hx i).le).trans_lt hr'r, fun hlt ↦ ?_⟩
  refine ⟨(qnorm p (x - a) + r) / 2, by linarith [qnorm_nonneg p (x - a)], by linarith, fun i ↦ ?_⟩
  linarith [apply_le_qnorm (p := p) (x - a) i]

/-- On a q-normed space, `x ∈ closedBall p a r ↔ qnorm p (x - a) ≤ r`. -/
theorem mem_closedBall_iff_qnorm_le [IsQNorm p] {a x : X} {r : ℝ} :
    x ∈ closedBall p a r ↔ qnorm p (x - a) ≤ r := qnorm_le_iff.symm

/-- On a q-normed space, `x ∈ unitBall p ↔ qnorm p x ≤ 1`. -/
theorem mem_unitBall_iff_qnorm_le_one [IsQNorm p] {x : X} : x ∈ unitBall p ↔ qnorm p x ≤ 1 := by
  rw [mem_unitBall_iff, qnorm_le_iff]

/-- On a normed space, `openBall (normQNormFamily E) a r = Metric.ball a r` for every `r : ℝ`. -/
theorem openBall_normQNormFamily {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (r : ℝ) : openBall (normQNormFamily E) a r = Metric.ball a r := by
  ext x; simp only [mem_openBall_iff, normQNormFamily_apply, Unique.forall_iff, Metric.mem_ball,
    dist_eq_norm]
  refine ⟨fun ⟨_, _, hr'r, hx⟩ ↦ hx.trans hr'r, fun hx ↦ ?_⟩
  exact ⟨(‖x - a‖ + r) / 2, by linarith [norm_nonneg (x - a)], by linarith, by linarith⟩

/-- On a normed space, `closedBall (normQNormFamily E) a r = Metric.closedBall a r`. -/
theorem closedBall_normQNormFamily {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (r : ℝ) : closedBall (normQNormFamily E) a r = Metric.closedBall a r := by
  ext x; simp [closedBall, Metric.mem_closedBall, dist_eq_norm]

/-- A subset `S ⊆ X` is `τ_{qX}`-open if every `x ∈ S` has an `openBall p x r ⊆ S` with `r > 0`. -/
def IsQOpen (p : SeminormFamily ℝ X I) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ r > 0, openBall p x r ⊆ S
theorem isQOpen_def (p : SeminormFamily ℝ X I) (S : Set X) :
    IsQOpen p S = ∀ x ∈ S, ∃ r > 0, openBall p x r ⊆ S := by rfl
@[simp, grind =] theorem isQOpen_iff {S : Set X} :
    IsQOpen p S ↔ ∀ x ∈ S, ∃ r > 0, openBall p x r ⊆ S := by rfl

/-- Every open q-ball `openBall p a r` is `τ_{qX}`-open (for all `r : ℝ`, vacuously if `r ≤ 0`). -/
theorem isQOpen_openBall (p : SeminormFamily ℝ X I) (a : X) (r : ℝ) :
    IsQOpen p (openBall p a r) := by
  rintro x ⟨r', hr'0, hr'r, hx⟩
  refine ⟨r - r', sub_pos.mpr hr'r, fun y ⟨s', hs'0, hs's, hy⟩ ↦ ?_⟩
  refine ⟨r' + s', add_pos hr'0 hs'0, by linarith, fun i ↦ ?_⟩
  calc p i (y - a) = p i ((y - x) + (x - a)) := by rw [sub_add_sub_cancel]
    _ ≤ p i (y - x) + p i (x - a) := map_add_le_add (p i) (y - x) (x - a)
    _ < r' + s' := by linarith [hy i, hx i]

/-- The q-norm topology `τ_{qX}` on `X`, whose open sets are precisely `IsQOpen p`. -/
@[instance_reducible]
def qnormTopology (p : SeminormFamily ℝ X I) : TopologicalSpace X where
  IsOpen := IsQOpen p
  isOpen_univ := fun _ _ ↦ ⟨1, one_pos, Set.subset_univ _⟩
  isOpen_inter := fun _ _ hS hT x hx ↦
    let ⟨r₁, hr₁, h₁⟩ := hS x hx.1; let ⟨r₂, hr₂, h₂⟩ := hT x hx.2
    ⟨min r₁ r₂, lt_min hr₁ hr₂, Set.subset_inter
      ((openBall_mono (min_le_left r₁ r₂)).trans h₁)
      ((openBall_mono (min_le_right r₁ r₂)).trans h₂)⟩
  isOpen_sUnion := fun _ hs x hx ↦
    let ⟨S, hSs, hxS⟩ := Set.mem_sUnion.mp hx; let ⟨r, hr, hsub⟩ := hs S hSs x hxS
    ⟨r, hr, hsub.trans (Set.subset_sUnion_of_mem hSs)⟩

@[simp] theorem isOpen_qnormTopology_iff {S : Set X} :
    @IsOpen X (qnormTopology p) S ↔ IsQOpen p S := by rfl

/-- The `τ_{qX}`-closure `S^c` of `S ⊆ X`: points whose every positive-radius q-ball meets `S`. -/
def qClosure (p : SeminormFamily ℝ X I) (S : Set X) : Set X :=
  {x : X | ∀ r > 0, (openBall p x r ∩ S).Nonempty}
theorem qClosure_def (p : SeminormFamily ℝ X I) (S : Set X) :
    qClosure p S = {x : X | ∀ r > 0, (openBall p x r ∩ S).Nonempty} := by rfl
@[simp, grind =] theorem mem_qClosure_iff {S : Set X} {x : X} :
    x ∈ qClosure p S ↔ ∀ r > 0, (openBall p x r ∩ S).Nonempty := by rfl

/-- Every set is contained in its `τ_{qX}`-closure. -/
theorem subset_qClosure (p : SeminormFamily ℝ X I) (S : Set X) : S ⊆ qClosure p S :=
  fun x hx _ hr ↦ ⟨x, mem_openBall_self hr, hx⟩

/-- `qClosure p S` coincides with the topological closure of `S` in `qnormTopology p`. -/
theorem qClosure_eq_closure_qnormTopology (p : SeminormFamily ℝ X I) (S : Set X) :
    qClosure p S = @closure X (qnormTopology p) S := by
  let _ : TopologicalSpace X := qnormTopology p
  ext x; rw [mem_qClosure_iff, @mem_closure_iff X (qnormTopology p)]
  refine ⟨fun hx U hU hxU ↦ ?_, fun hx r hr ↦
    hx (openBall p x r) (isQOpen_openBall p x r) (mem_openBall_self hr)⟩
  obtain ⟨r, hr, hsub⟩ := hU x hxU
  exact (hx r hr).mono (Set.inter_subset_inter_left S hsub)

/-- A subset `S ⊆ X` is `τ_{qX}`-closed if `S = qClosure p S`. -/
def IsQClosed (p : SeminormFamily ℝ X I) (S : Set X) : Prop := S = qClosure p S
@[simp, grind =] theorem isQClosed_iff {S : Set X} : IsQClosed p S ↔ S = qClosure p S := by rfl

/-- `IsQClosed p S` agrees with `@IsClosed X (qnormTopology p) S`. -/
theorem isQClosed_iff_isClosed_qnormTopology {S : Set X} :
    IsQClosed p S ↔ @IsClosed X (qnormTopology p) S := by
  rw [isQClosed_iff, qClosure_eq_closure_qnormTopology,
    ← @closure_eq_iff_isClosed X (qnormTopology p), eq_comm]

/-- A subset `T ⊆ X` is `τ_{qX}`-dense in `S` if `qClosure p T = S`. -/
def IsQDenseIn (p : SeminormFamily ℝ X I) (T S : Set X) : Prop := qClosure p T = S
@[simp, grind =] theorem isQDenseIn_iff {T S : Set X} : IsQDenseIn p T S ↔ qClosure p T = S := by
  rfl

/-- A subset `S ⊆ X` is `τ_{qX}`-separable if it admits a countable subset `T` dense in `S`. -/
def IsQSeparable (p : SeminormFamily ℝ X I) (S : Set X) : Prop :=
  ∃ T : Set X, T.Countable ∧ IsQDenseIn p T S
@[simp, grind =] theorem isQSeparable_iff {S : Set X} :
    IsQSeparable p S ↔ ∃ T : Set X, T.Countable ∧ IsQDenseIn p T S := by rfl

/-! #### Open-Ball Discrepancy Counterexample -/

/-- Literal unprimed ball formula `{x | ∃ r', 0 < r' ∧ r' < r ∧ ∀ i, p i (x - a) < r}`, defined to
formalize the boundary-inclusion and non-openness counterexample when `< r` replaces `< r'`. -/
def literalOpenBall (p : SeminormFamily ℝ X I) (a : X) (r : ℝ) : Set X :=
  {x : X | ∃ r' : ℝ, 0 < r' ∧ r' < r ∧ ∀ i : I, p i (x - a) < r}
theorem literalOpenBall_def (p : SeminormFamily ℝ X I) (a : X) (r : ℝ) :
    literalOpenBall p a r = {x : X | ∃ r' : ℝ, 0 < r' ∧ r' < r ∧ ∀ i : I, p i (x - a) < r} := by
  rfl
@[simp, grind =] theorem mem_literalOpenBall_iff {a x : X} {r : ℝ} :
    x ∈ literalOpenBall p a r ↔ ∃ r' : ℝ, 0 < r' ∧ r' < r ∧ ∀ i : I, p i (x - a) < r := by rfl

private lemma asympWeight_nonneg (n : ℕ) : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith [div_le_one_of_le₀ h1 (by positivity)]

/-- Asymptotic unit q-norm on `ℝ` indexed by `ℕ`, given by `(1 - 1 / (n + 2)) * |x|`. -/
noncomputable def asympUnitRealQNorm : SeminormFamily ℝ ℝ ℕ :=
  fun n ↦ Real.toNNReal (1 - 1 / ((n : ℝ) + 2)) • normSeminorm ℝ ℝ
@[simp] theorem asympUnitRealQNorm_apply (n : ℕ) (x : ℝ) :
    asympUnitRealQNorm n x = (1 - 1 / ((n : ℝ) + 2)) * |x| := by
  change ↑(Real.toNNReal (1 - 1 / ((n : ℝ) + 2))) * ‖x‖ = (1 - 1 / ((n : ℝ) + 2)) * |x|
  rw [Real.coe_toNNReal _ (asympWeight_nonneg n), Real.norm_eq_abs]

/-- `asympUnitRealQNorm` is a q-norm on `ℝ`. -/
instance instIsQNormAsympUnitRealQNorm : IsQNorm asympUnitRealQNorm where
  nonempty_index := ⟨0⟩
  bddAbove_range x := ⟨|x|, by
    rintro _ ⟨n, rfl⟩; change asympUnitRealQNorm n x ≤ |x|; rw [asympUnitRealQNorm_apply]
    nlinarith [abs_nonneg x, (by positivity : 0 < 1 / ((n : ℝ) + 2))]⟩
  eq_zero_of_forall_apply_eq_zero x hx := by
    have h0 := hx 0; rw [asympUnitRealQNorm_apply] at h0; norm_num at h0; exact h0

/-- The supremum norm of `asympUnitRealQNorm` on `ℝ` equals `|x|`. -/
@[simp] theorem qnorm_asympUnitRealQNorm (x : ℝ) : qnorm asympUnitRealQNorm x = |x| := by
  refine le_antisymm (qnorm_le_iff.mpr fun n ↦ ?_) ?_
  · rw [asympUnitRealQNorm_apply]
    nlinarith [abs_nonneg x, (by positivity : 0 < 1 / ((n : ℝ) + 2))]
  · by_cases hx : x = 0
    · simp [hx]
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (|x| / ε)
      have hn2 : |x| / ε < (n : ℝ) + 2 := by linarith
      have hdiv : |x| / ((n : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hn2; linarith
      have hle := apply_le_qnorm (p := asympUnitRealQNorm) x n
      rw [asympUnitRealQNorm_apply] at hle
      have hring : (1 - 1 / ((n : ℝ) + 2)) * |x| = |x| - |x| / ((n : ℝ) + 2) := by ring
      linarith

/-- Under `asympUnitRealQNorm`, the boundary point `1` belongs to `literalOpenBall ... 0 1`. -/
theorem one_mem_literalOpenBall_asympUnitRealQNorm :
    (1 : ℝ) ∈ literalOpenBall asympUnitRealQNorm 0 1 := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun n ↦ ?_⟩
  rw [sub_zero, asympUnitRealQNorm_apply, abs_one, mul_one]
  linarith [(by positivity : 0 < 1 / ((n : ℝ) + 2))]

/-- By contrast, `1` does not belong to `openBall asympUnitRealQNorm 0 1`. -/
theorem one_notMem_openBall_asympUnitRealQNorm :
    (1 : ℝ) ∉ openBall asympUnitRealQNorm 0 1 := by
  rw [mem_openBall_iff_qnorm_lt, sub_zero, qnorm_asympUnitRealQNorm, abs_one]
  exact lt_irrefl 1

private lemma not_mem_literalOpenBall_asympUnitRealQNorm_of_gt_one {x : ℝ} (hx : 1 < x) :
    x ∉ literalOpenBall asympUnitRealQNorm 0 1 := by
  rintro ⟨_, _, _, hlt⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (x / (x - 1))
  have hn2 : x / (x - 1) < (n : ℝ) + 2 := by linarith
  have hdiv : x / ((n : ℝ) + 2) < x - 1 := by
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ (by linarith)] at hn2; linarith
  have hn_lt := hlt n
  rw [sub_zero, asympUnitRealQNorm_apply, abs_of_pos (by linarith)] at hn_lt
  have hring : (1 - 1 / ((n : ℝ) + 2)) * x = x - x / ((n : ℝ) + 2) := by ring
  linarith

/-- `literalOpenBall asympUnitRealQNorm 0 1` is not open in `qnormTopology asympUnitRealQNorm`. -/
theorem not_isQOpen_literalOpenBall_asympUnitRealQNorm :
    ¬ IsQOpen asympUnitRealQNorm (literalOpenBall asympUnitRealQNorm 0 1) := by
  intro hopen
  obtain ⟨r, hr, hsub⟩ := hopen 1 one_mem_literalOpenBall_asympUnitRealQNorm
  have hmem : 1 + r / 2 ∈ openBall asympUnitRealQNorm 1 r := by
    rw [mem_openBall_iff_qnorm_lt, qnorm_asympUnitRealQNorm, show 1 + r / 2 - 1 = r / 2 by ring,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  exact not_mem_literalOpenBall_asympUnitRealQNorm_of_gt_one (by linarith) (hsub hmem)

/-- No positive-radius `literalOpenBall` around `1` is contained in
`literalOpenBall asympUnitRealQNorm 0 1`. -/
theorem not_exists_literalOpenBall_subset_asympUnitRealQNorm :
    ¬ ∃ r > 0,
      literalOpenBall asympUnitRealQNorm 1 r ⊆ literalOpenBall asympUnitRealQNorm 0 1 := by
  rintro ⟨r, hr, hsub⟩
  have hmem : 1 + r / 2 ∈ literalOpenBall asympUnitRealQNorm 1 r := by
    refine ⟨r / 2, half_pos hr, half_lt_self hr, fun n ↦ ?_⟩
    rw [asympUnitRealQNorm_apply, show 1 + r / 2 - 1 = r / 2 by ring, abs_of_pos (half_pos hr)]
    nlinarith [(by positivity : 0 < 1 / ((n : ℝ) + 2))]
  exact not_mem_literalOpenBall_asympUnitRealQNorm_of_gt_one (by linarith) (hsub hmem)

end BallsAndTopology

/-! ### 4. Continuity, Uniform Continuity, Locally Convex Bridge, Sequences & Completeness -/

section ContinuityAndCompleteness

variable {I J X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {p : SeminormFamily ℝ X I} {pX : SeminormFamily ℝ X I} {pY : SeminormFamily ℝ Y J}

/-- The locally convex uniform structure on `X` induced by a seminorm family `p`. -/
@[instance_reducible]
noncomputable def locConvexUniformSpace (p : SeminormFamily ℝ X I) : UniformSpace X :=
  p.addGroupFilterBasis.uniformSpace

/-- The locally convex topology on `X` induced by a seminorm family `p`. -/
@[instance_reducible]
noncomputable def locConvexTopology (p : SeminormFamily ℝ X I) : TopologicalSpace X :=
  p.moduleFilterBasis.topology

/-- The topology underlying `locConvexUniformSpace p` equals `locConvexTopology p`. -/
theorem locConvexUniformSpace_toTopologicalSpace (p : SeminormFamily ℝ X I) :
    (locConvexUniformSpace p).toTopologicalSpace = locConvexTopology p := by rfl

/-- `locConvexTopology p` satisfies `WithSeminorms p`. -/
theorem withSeminorms_locConvexTopology (p : SeminormFamily ℝ X I) :
    @WithSeminorms ℝ X I _ _ _ p (locConvexTopology p) := by
  let _ : TopologicalSpace X := locConvexTopology p; exact ⟨rfl⟩

/-- Contrapositive q-continuity of `f : S → Y` at `a : S`. -/
def IsQContinuousAt (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J) {S : Set X}
    (f : S → Y) (a : S) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : S, (∃ j : J, ε < pY j (f x - f a)) → ∃ i : I, δ < pX i (x.1 - a.1)
@[simp, grind =] theorem isQContinuousAt_iff {S : Set X} {f : S → Y} {a : S} :
    IsQContinuousAt pX pY f a ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : S,
      (∃ j : J, ε < pY j (f x - f a)) → ∃ i : I, δ < pX i (x.1 - a.1) := by rfl

/-- `δ` is a continuity associate for `ε` and `f : S → Y`. -/
def IsContinuityAssociate (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J) {S : Set X}
    (f : S → Y) (ε δ : ℝ) : Prop :=
  0 < δ ∧ ∀ x x' : S, (∃ j : J, ε < pY j (f x - f x')) → ∃ i : I, δ < pX i (x.1 - x'.1)
@[simp, grind =] theorem isContinuityAssociate_iff {S : Set X} {f : S → Y} {ε δ : ℝ} :
    IsContinuityAssociate pX pY f ε δ ↔
      0 < δ ∧ ∀ x x' : S, (∃ j : J, ε < pY j (f x - f x')) → ∃ i : I, δ < pX i (x.1 - x'.1) := by
  rfl

/-- Uniform q-continuity of `f : S → Y` on `S`: every `ε > 0` admits a continuity associate `δ`. -/
def IsQUniformContinuousOn (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J) {S : Set X}
    (f : S → Y) : Prop := ∀ ε > 0, ∃ δ : ℝ, IsContinuityAssociate pX pY f ε δ
@[simp, grind =] theorem isQUniformContinuousOn_iff {S : Set X} {f : S → Y} :
    IsQUniformContinuousOn pX pY f ↔ ∀ ε > 0, ∃ δ : ℝ, IsContinuityAssociate pX pY f ε δ := by rfl

/-- Uniform q-continuity on `S` implies q-continuity at every point `a : S`. -/
theorem IsQUniformContinuousOn.isQContinuousAt {S : Set X} {f : S → Y}
    (hf : IsQUniformContinuousOn pX pY f) (a : S) : IsQContinuousAt pX pY f a :=
  fun ε hε ↦ let ⟨δ, hδ, h⟩ := hf ε hε; ⟨δ, hδ, fun x hx ↦ h x a hx⟩

/-- Bi-uniform q-continuity of `f : S → Y`: injective, uniformly q-continuous, with uniformly
q-continuous inverse on `Set.range f`. -/
def IsQBiUniformContinuousOn (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J) {S : Set X}
    (f : S → Y) : Prop :=
  ∃ hf : Function.Injective f, IsQUniformContinuousOn pX pY f ∧
    IsQUniformContinuousOn pY pX (fun y : Set.range f ↦ ((Equiv.ofInjective f hf).symm y : X))
@[simp, grind =] theorem isQBiUniformContinuousOn_iff {S : Set X} {f : S → Y} :
    IsQBiUniformContinuousOn pX pY f ↔ ∃ hf : Function.Injective f,
      IsQUniformContinuousOn pX pY f ∧
        IsQUniformContinuousOn pY pX
          (fun y : Set.range f ↦ ((Equiv.ofInjective f hf).symm y : X)) := by rfl

/-- Whole-space q-continuity of `g : X → Y` at `a : X`. -/
def IsQContinuousAtUniv (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J)
    (g : X → Y) (a : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : X, (∃ j : J, ε < pY j (g x - g a)) → ∃ i : I, δ < pX i (x - a)
@[simp, grind =] theorem isQContinuousAtUniv_iff {g : X → Y} {a : X} :
    IsQContinuousAtUniv pX pY g a ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : X,
      (∃ j : J, ε < pY j (g x - g a)) → ∃ i : I, δ < pX i (x - a) := by rfl

/-- Whole-space q-continuity of `g : X → Y` at every point of `X`. -/
def IsQContinuousUniv (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J) (g : X → Y) : Prop :=
  ∀ a : X, IsQContinuousAtUniv pX pY g a
@[simp, grind =] theorem isQContinuousUniv_iff {g : X → Y} :
    IsQContinuousUniv pX pY g ↔ ∀ a : X, IsQContinuousAtUniv pX pY g a := by rfl

/-- Whole-space uniform q-continuity of `g : X → Y`. -/
def IsQUniformContinuousUniv (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J)
    (g : X → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x x' : X, (∃ j : J, ε < pY j (g x - g x')) → ∃ i : I, δ < pX i (x - x')
@[simp, grind =] theorem isQUniformContinuousUniv_iff {g : X → Y} :
    IsQUniformContinuousUniv pX pY g ↔ ∀ ε > 0, ∃ δ > 0, ∀ x x' : X,
      (∃ j : J, ε < pY j (g x - g x')) → ∃ i : I, δ < pX i (x - x') := by rfl

/-- Whole-space bi-uniform q-continuity of `g : X → Y`. -/
def IsQBiUniformContinuousUniv (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J)
    (g : X → Y) : Prop :=
  ∃ hg : Function.Injective g, IsQUniformContinuousUniv pX pY g ∧
    IsQUniformContinuousOn pY pX (fun y : Set.range g ↦ (Equiv.ofInjective g hg).symm y)
@[simp, grind =] theorem isQBiUniformContinuousUniv_iff {g : X → Y} :
    IsQBiUniformContinuousUniv pX pY g ↔ ∃ hg : Function.Injective g,
      IsQUniformContinuousUniv pX pY g ∧
        IsQUniformContinuousOn pY pX (fun y : Set.range g ↦ (Equiv.ofInjective g hg).symm y) := by
  rfl

/-- Equivalence between `IsQContinuousAtUniv` and `IsQContinuousAt` on `Set.univ.domRestrict g`. -/
theorem isQContinuousAtUniv_iff_domRestrict {g : X → Y} {a : X} :
    IsQContinuousAtUniv pX pY g a ↔
      IsQContinuousAt pX pY (Set.univ.domRestrict g) ⟨a, Set.mem_univ a⟩ := by
  simp [IsQContinuousAtUniv, IsQContinuousAt]

/-- Equivalence between `IsQUniformContinuousUniv` and `IsQUniformContinuousOn` on
`Set.univ.domRestrict g`. -/
theorem isQUniformContinuousUniv_iff_domRestrict {g : X → Y} :
    IsQUniformContinuousUniv pX pY g ↔ IsQUniformContinuousOn pX pY (Set.univ.domRestrict g) := by
  simp [IsQUniformContinuousUniv, IsQUniformContinuousOn, IsContinuityAssociate]

/-- Equivalence between `IsQBiUniformContinuousUniv` and `IsQBiUniformContinuousOn` on
`Set.univ.domRestrict g`. -/
theorem isQBiUniformContinuousUniv_iff_domRestrict {g : X → Y} :
    IsQBiUniformContinuousUniv pX pY g ↔
      IsQBiUniformContinuousOn pX pY (Set.univ.domRestrict g) := by
  have hrange : Set.range (Set.univ.domRestrict g) = Set.range g := by ext y; simp
  constructor
  · rintro ⟨hg, huc, hinv⟩
    have hrest : Function.Injective (Set.univ.domRestrict g) := fun _ _ hxy ↦ Subtype.ext (hg hxy)
    refine ⟨hrest, isQUniformContinuousUniv_iff_domRestrict.mp huc, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, h⟩ := hinv ε hε; refine ⟨δ, hδ, fun y y' hy ↦ ?_⟩
    let z : Set.range g := ⟨y.1, hrange ▸ y.2⟩; let z' : Set.range g := ⟨y'.1, hrange ▸ y'.2⟩
    have hz : ((Equiv.ofInjective (Set.univ.domRestrict g) hrest).symm y : X) =
        (Equiv.ofInjective g hg).symm z :=
      hg ((Equiv.apply_ofInjective_symm hrest y).trans (Equiv.apply_ofInjective_symm hg z).symm)
    have hz' : ((Equiv.ofInjective (Set.univ.domRestrict g) hrest).symm y' : X) =
        (Equiv.ofInjective g hg).symm z' :=
      hg ((Equiv.apply_ofInjective_symm hrest y').trans (Equiv.apply_ofInjective_symm hg z').symm)
    dsimp only at hy; rw [hz, hz'] at hy; exact h z z' hy
  · rintro ⟨hrest, huc, hinv⟩
    have hg : Function.Injective g := fun x y hxy ↦
      congrArg Subtype.val (hrest (a₁ := ⟨x, Set.mem_univ x⟩) (a₂ := ⟨y, Set.mem_univ y⟩) hxy)
    refine ⟨hg, isQUniformContinuousUniv_iff_domRestrict.mpr huc, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, h⟩ := hinv ε hε; refine ⟨δ, hδ, fun y y' hy ↦ ?_⟩
    let z : Set.range (Set.univ.domRestrict g) := ⟨y.1, hrange.symm ▸ y.2⟩
    let z' : Set.range (Set.univ.domRestrict g) := ⟨y'.1, hrange.symm ▸ y'.2⟩
    have hz : (Equiv.ofInjective g hg).symm y =
        ((Equiv.ofInjective (Set.univ.domRestrict g) hrest).symm z : X) :=
      hg ((Equiv.apply_ofInjective_symm hg y).trans (Equiv.apply_ofInjective_symm hrest z).symm)
    have hz' : (Equiv.ofInjective g hg).symm y' =
        ((Equiv.ofInjective (Set.univ.domRestrict g) hrest).symm z' : X) :=
      hg ((Equiv.apply_ofInjective_symm hg y').trans (Equiv.apply_ofInjective_symm hrest z').symm)
    dsimp only at hy; rw [hz, hz'] at hy; exact h z z' hy

private lemma exists_gt_of_finset_sum_ge {F : Finset I} (hFne : F.Nonempty) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) {v : X} (hge : δ₀ ≤ ∑ i ∈ F, pX i v) :
    ∃ i : I, δ₀ / (2 * F.card) < pX i v := by
  have hcard : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFne.card_pos
  let δ : ℝ := δ₀ / (2 * F.card)
  by_contra! hle
  have hle_sum : ∑ i ∈ F, pX i v ≤ ∑ _i ∈ F, δ := Finset.sum_le_sum fun i _ ↦ hle i
  rw [Finset.sum_const, nsmul_eq_mul] at hle_sum
  have hmul : (F.card : ℝ) * δ = δ₀ / 2 := by dsimp [δ]; field_simp
  linarith

/-- Explicit finite-sum locally convex continuity bridge at `a : S`. -/
theorem isQContinuousAt_of_finset_sum_lt {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Set X} {f : S → Z} {a : S}
    (h : ∀ ε > 0, ∃ F : Finset I, F.Nonempty ∧ ∃ δ₀ > 0,
      ∀ x : S, (∑ i ∈ F, pX i (x.1 - a.1)) < δ₀ → ‖f x - f a‖ < ε) :
    IsQContinuousAt pX (normQNormFamily Z) f a := by
  intro ε hε; obtain ⟨F, hFne, δ₀, hδ₀, hsum⟩ := h ε hε
  have hcard : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFne.card_pos
  refine ⟨δ₀ / (2 * F.card), by positivity, fun x ⟨_, hj⟩ ↦ ?_⟩
  simp only [normQNormFamily_apply] at hj
  exact exists_gt_of_finset_sum_ge hFne hδ₀ (by by_contra! hlt; exact hj.not_gt (hsum x hlt))

/-- Continuity at `a : S` in `locConvexTopology pX` into a normed space implies q-continuity. -/
theorem isQContinuousAt_of_locConvex_continuousAt [IsQNorm pX] {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {S : Set X} {f : S → Z} {a : S}
    (hf : @ContinuousAt S Z (@instTopologicalSpaceSubtype X (· ∈ S) (locConvexTopology pX))
      _ f a) : IsQContinuousAt pX (normQNormFamily Z) f a := by
  refine isQContinuousAt_of_finset_sum_lt fun ε hε ↦ ?_
  let _ : TopologicalSpace X := locConvexTopology pX
  have hws : WithSeminorms pX := withSeminorms_locConvexTopology pX
  have hmem : f ⁻¹' Metric.ball (f a) ε ∈ 𝓝 a := hf (Metric.ball_mem_nhds (f a) hε)
  rw [nhds_subtype_eq_comap] at hmem
  rcases Filter.mem_comap.mp hmem with ⟨U, hU, hsub⟩
  rcases (hws.mem_nhds_iff a.1 U).mp hU with ⟨F₀, δ₀, hδ₀, hball⟩
  obtain ⟨i₀⟩ := IsQNorm.index_nonempty pX; classical
  refine ⟨insert i₀ F₀, Finset.insert_nonempty i₀ F₀, δ₀, hδ₀, fun x hx ↦ ?_⟩
  have hxU : x.1 ∈ (F₀.sup pX).ball a.1 δ₀ := by
    rw [Seminorm.mem_ball]
    exact Seminorm.finset_sup_apply_lt hδ₀ fun i hi ↦
      (Finset.single_le_sum (fun j _ ↦ apply_nonneg (pX j) _)
        (Finset.mem_insert_of_mem hi)).trans_lt hx
  simpa [Metric.mem_ball, dist_eq_norm] using hsub (hball hxU)

/-- Explicit finite-sum locally convex uniform continuity bridge on `S ⊆ X`. -/
theorem isQUniformContinuousOn_of_finset_sum_lt {Z : Type*} [SeminormedAddCommGroup Z]
    [NormedSpace ℝ Z] {S : Set X} {f : S → Z}
    (h : ∀ ε > 0, ∃ F : Finset I, F.Nonempty ∧ ∃ δ₀ > 0,
      ∀ x x' : S, (∑ i ∈ F, pX i (x.1 - x'.1)) < δ₀ → ‖f x - f x'‖ < ε) :
    IsQUniformContinuousOn pX (normQNormFamily Z) f := by
  intro ε hε; obtain ⟨F, hFne, δ₀, hδ₀, hsum⟩ := h ε hε
  have hcard : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFne.card_pos
  refine ⟨δ₀ / (2 * F.card), by positivity, fun x x' ⟨_, hj⟩ ↦ ?_⟩
  simp only [normQNormFamily_apply] at hj
  exact exists_gt_of_finset_sum_ge hFne hδ₀ (by by_contra! hlt; exact hj.not_gt (hsum x x' hlt))

/-- Uniform continuity on `S` in `locConvexUniformSpace pX` into a normed space implies uniform
q-continuity on `S`. -/
theorem isQUniformContinuousOn_of_locConvex_uniformContinuous [IsQNorm pX] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set X} {f : S → Z}
    (hf : @UniformContinuous S Z (@instUniformSpaceSubtype X (· ∈ S) (locConvexUniformSpace pX))
      _ f) : IsQUniformContinuousOn pX (normQNormFamily Z) f := by
  refine isQUniformContinuousOn_of_finset_sum_lt fun ε hε ↦ ?_
  let _ : UniformSpace X := locConvexUniformSpace pX
  have huag : IsUniformAddGroup X := pX.addGroupFilterBasis.isUniformAddGroup
  have hws : WithSeminorms pX := withSeminorms_locConvexTopology pX
  have hent : {q : S × S | dist (f q.1) (f q.2) < ε} ∈ 𝓤 S := hf (Metric.dist_mem_uniformity hε)
  rw [uniformity_subtype, Filter.mem_comap] at hent; rcases hent with ⟨V, hV, hVsub⟩
  rw [uniformity_eq_comap_nhds_zero X, Filter.mem_comap] at hV; rcases hV with ⟨U, hU, hUsub⟩
  rcases (hws.mem_nhds_iff 0 U).mp hU with ⟨F₀, δ₀, hδ₀, hball⟩
  obtain ⟨i₀⟩ := IsQNorm.index_nonempty pX; classical
  refine ⟨insert i₀ F₀, Finset.insert_nonempty i₀ F₀, δ₀, hδ₀, fun x x' hx ↦ ?_⟩
  have hdiff : x'.1 - x.1 ∈ (F₀.sup pX).ball 0 δ₀ := by
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hδ₀ fun i hi ↦ ?_
    rw [map_sub_rev]
    exact (Finset.single_le_sum (fun j _ ↦ apply_nonneg (pX j) _)
      (Finset.mem_insert_of_mem hi)).trans_lt hx
  have hVmem : (x.1, x'.1) ∈ V := hUsub (hball hdiff)
  simpa [dist_eq_norm] using (hVsub hVmem : (x, x') ∈ {q : S × S | dist (f q.1) (f q.2) < ε})

/-- A sequence `xseq : ℕ → X` q-converges to `x : X`. -/
def IsQConvergent (p : SeminormFamily ℝ X I) (xseq : ℕ → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i : I, p i (x - xseq n) < ε
@[simp, grind =] theorem isQConvergent_iff {xseq : ℕ → X} {x : X} :
    IsQConvergent p xseq x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i : I, p i (x - xseq n) < ε := by rfl

/-- Uniqueness of q-limits in a q-normed space. -/
theorem IsQConvergent.unique [IsQNorm p] {xseq : ℕ → X} {x y : X}
    (hx : IsQConvergent p xseq x) (hy : IsQConvergent p xseq y) : x = y := by
  rw [eq_iff_forall_sub_eq_zero (p := p)]; intro i
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (apply_nonneg (p i) (x - y))
  rw [zero_add]
  obtain ⟨N₁, hN₁⟩ := hx (ε / 2) (half_pos hε); obtain ⟨N₂, hN₂⟩ := hy (ε / 2) (half_pos hε)
  let n := max N₁ N₂
  have h1 : p i (x - xseq n) < ε / 2 := hN₁ n (le_max_left N₁ N₂) i
  have h2 : p i (xseq n - y) < ε / 2 := by rw [map_sub_rev]; exact hN₂ n (le_max_right N₁ N₂) i
  calc p i (x - y) = p i ((x - xseq n) + (xseq n - y)) := by rw [sub_add_sub_cancel]
    _ ≤ p i (x - xseq n) + p i (xseq n - y) := map_add_le_add (p i) _ _
    _ ≤ ε := by linarith

/-- A sequence `xseq : ℕ → X` is q-Cauchy. -/
def IsQCauchy (p : SeminormFamily ℝ X I) (xseq : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i : I, p i (xseq m - xseq n) < ε
@[simp, grind =] theorem isQCauchy_iff {xseq : ℕ → X} :
    IsQCauchy p xseq ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i : I, p i (xseq m - xseq n) < ε := by
  rfl

/-- Every q-convergent sequence is q-Cauchy. -/
theorem IsQConvergent.isQCauchy {xseq : ℕ → X} {x : X} (hx : IsQConvergent p xseq x) :
    IsQCauchy p xseq := by
  intro ε hε; obtain ⟨N, hN⟩ := hx (ε / 2) (half_pos hε); refine ⟨N, fun m hm n hn i ↦ ?_⟩
  calc p i (xseq m - xseq n) = p i ((xseq m - x) + (x - xseq n)) := by rw [sub_add_sub_cancel]
    _ ≤ p i (xseq m - x) + p i (x - xseq n) := map_add_le_add (p i) _ _
    _ = p i (x - xseq m) + p i (x - xseq n) := by rw [map_sub_rev (p i) (xseq m) x]
    _ < ε := by linarith [hN m hm i, hN n hn i]

/-- A subset `S ⊆ X` is q-complete if every q-Cauchy sequence in `S` q-converges in `S`. -/
def IsQCompleteSet (p : SeminormFamily ℝ X I) (S : Set X) : Prop :=
  ∀ xseq : ℕ → X, (∀ n, xseq n ∈ S) → IsQCauchy p xseq → ∃ x ∈ S, IsQConvergent p xseq x
@[simp, grind =] theorem isQCompleteSet_iff {S : Set X} : IsQCompleteSet p S ↔
    ∀ xseq : ℕ → X, (∀ n, xseq n ∈ S) → IsQCauchy p xseq → ∃ x ∈ S, IsQConvergent p xseq x := by
  rfl

/-- Typeclass asserting that `(X, p)` is complete as a q-normed space (`Set.univ` is q-complete). -/
class IsQComplete (p : SeminormFamily ℝ X I) : Prop where
  /-- Every q-Cauchy sequence in `X` q-converges to an element of `X`. -/
  isQComplete_univ : IsQCompleteSet p Set.univ

/-- Equivalence between `IsQConvergent p xseq x` and norm convergence in `QNormedAsNormed p`. -/
theorem isQConvergent_iff_tendsto_qNormedAsNormed [IsQNorm p] {xseq : ℕ → X} {x : X} :
    IsQConvergent p xseq x ↔
      Filter.Tendsto (fun n ↦ QNormedAsNormed.ofVal (p := p) (xseq n))
        Filter.atTop (𝓝 (QNormedAsNormed.ofVal (p := p) x)) := by
  rw [Metric.tendsto_atTop]; constructor
  · intro hx ε hε; obtain ⟨N, hN⟩ := hx (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [QNormedAsNormed.dist_ofVal, qnorm_sub_comm]
    exact (qnorm_le_iff.mpr fun i ↦ (hN n hn i).le).trans_lt (half_lt_self hε)
  · intro hx ε hε; obtain ⟨N, hN⟩ := hx ε hε; refine ⟨N, fun n hn i ↦ ?_⟩
    have hdist := hN n hn; rw [QNormedAsNormed.dist_ofVal, qnorm_sub_comm] at hdist
    exact (apply_le_qnorm (x - xseq n) i).trans_lt hdist

/-- Equivalence between `IsQCauchy p xseq` and `CauchySeq` in `QNormedAsNormed p`. -/
theorem isQCauchy_iff_cauchySeq_qNormedAsNormed [IsQNorm p] {xseq : ℕ → X} :
    IsQCauchy p xseq ↔ CauchySeq (fun n ↦ QNormedAsNormed.ofVal (p := p) (xseq n)) := by
  rw [Metric.cauchySeq_iff]; constructor
  · intro hx ε hε; obtain ⟨N, hN⟩ := hx (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [QNormedAsNormed.dist_ofVal]
    exact (qnorm_le_iff.mpr fun i ↦ (hN m hm n hn i).le).trans_lt (half_lt_self hε)
  · intro hx ε hε; obtain ⟨N, hN⟩ := hx ε hε; refine ⟨N, fun m hm n hn i ↦ ?_⟩
    have hdist := hN m hm n hn; rw [QNormedAsNormed.dist_ofVal] at hdist
    exact (apply_le_qnorm (xseq m - xseq n) i).trans_lt hdist

/-- On a q-normed space, `IsQComplete p` holds iff `QNormedAsNormed p` is a `CompleteSpace`. -/
theorem isQComplete_iff_completeSpace_qNormedAsNormed [IsQNorm p] :
    IsQComplete p ↔ CompleteSpace (QNormedAsNormed p) := by
  constructor
  · intro hcomp; refine Metric.complete_of_cauchySeq_tendsto fun yseq hy ↦ ?_
    obtain ⟨x, _, hx⟩ := hcomp.isQComplete_univ (fun n ↦ (yseq n).val) (fun _ ↦ trivial)
      (isQCauchy_iff_cauchySeq_qNormedAsNormed.mpr hy)
    exact ⟨QNormedAsNormed.ofVal x, isQConvergent_iff_tendsto_qNormedAsNormed.mp hx⟩
  · intro hcomp; refine ⟨fun xseq _ hcauchy ↦ ?_⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
      (isQCauchy_iff_cauchySeq_qNormedAsNormed.mp hcauchy)
    exact ⟨y.val, Set.mem_univ _, isQConvergent_iff_tendsto_qNormedAsNormed.mpr hy⟩

/-- Every real Banach space `(E, ‖·‖)` is q-complete via `normQNormFamily E`. -/
instance instIsQCompleteNormQNormFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : IsQComplete (normQNormFamily E) := by
  rw [isQComplete_iff_completeSpace_qNormedAsNormed]
  let e : E ≃ₗᵢ[ℝ] QNormedAsNormed (normQNormFamily E) :=
    { QNormedAsNormed.linearEquiv (normQNormFamily E) with norm_map' := fun _ ↦ by simp }
  exact e.symm.toIsometryEquiv.completeSpace

/-- `ℓ^∞(ℕ, ℝ)` is q-complete with respect to its coordinate seminorms `linftyCoordQNorm`. -/
instance instIsQCompleteLinftyCoordQNorm : IsQComplete linftyCoordQNorm := by
  rw [isQComplete_iff_completeSpace_qNormedAsNormed]
  let e : lp (fun _ : ℕ ↦ ℝ) ⊤ ≃ₗᵢ[ℝ] QNormedAsNormed linftyCoordQNorm :=
    { QNormedAsNormed.linearEquiv linftyCoordQNorm with norm_map' := fun _ ↦ by simp }
  exact e.symm.toIsometryEquiv.completeSpace

/-- Sequential preservation of q-convergence under a map `f : S → Y` q-continuous at `a`. -/
theorem IsQContinuousAt.isQConvergent_comp {S : Set X} {f : S → Y} {a : S}
    (hf : IsQContinuousAt pX pY f a) {xseq : ℕ → S}
    (hx : IsQConvergent pX (fun n ↦ (xseq n).1) a.1) :
    IsQConvergent pY (fun n ↦ f (xseq n)) (f a) := by
  intro ε hε; obtain ⟨δ, hδ, hcont⟩ := hf (ε / 2) (half_pos hε); obtain ⟨N, hN⟩ := hx δ hδ
  refine ⟨N, fun n hn j ↦ (?_ : pY j (f a - f (xseq n)) ≤ ε / 2).trans_lt (half_lt_self hε)⟩
  by_contra! hgt; rw [map_sub_rev] at hgt; obtain ⟨i, hi⟩ := hcont (xseq n) ⟨j, hgt⟩
  rw [map_sub_rev] at hi; exact hi.not_gt (hN n hn i)

/-- Sequential preservation of q-Cauchy sequences under a uniformly q-continuous map `f : S → Y`. -/
theorem IsQUniformContinuousOn.isQCauchy_comp {S : Set X} {f : S → Y}
    (hf : IsQUniformContinuousOn pX pY f) {xseq : ℕ → S}
    (hx : IsQCauchy pX (fun n ↦ (xseq n).1)) :
    IsQCauchy pY (fun n ↦ f (xseq n)) ∧ ∀ n : ℕ, f (xseq n) ∈ Set.range f := by
  refine ⟨fun ε hε ↦ ?_, fun n ↦ ⟨xseq n, rfl⟩⟩
  obtain ⟨δ, hδ, huc⟩ := hf (ε / 2) (half_pos hε); obtain ⟨N, hN⟩ := hx δ hδ
  refine ⟨N, fun m hm n hn j ↦
    (?_ : pY j (f (xseq m) - f (xseq n)) ≤ ε / 2).trans_lt (half_lt_self hε)⟩
  by_contra! hgt; obtain ⟨i, hi⟩ := huc (xseq m) (xseq n) ⟨j, hgt⟩
  exact hi.not_gt (hN m hm n hn i)

/-- Image of a q-complete set `S` under a bi-uniformly q-continuous map `f : S → Y` is
q-complete. -/
theorem IsQBiUniformContinuousOn.isQCompleteSet_range {S : Set X} {f : S → Y}
    (hf : IsQBiUniformContinuousOn pX pY f) (hS : IsQCompleteSet pX S) :
    IsQCompleteSet pY (Set.range f) := by
  rcases hf with ⟨hinj, hf_uc, hfinv_uc⟩; intro yseq hy_mem hy_cauchy
  let g : Set.range f → S := (Equiv.ofInjective f hinj).symm
  let yseq' : ℕ → Set.range f := fun n ↦ ⟨yseq n, hy_mem n⟩
  obtain ⟨x, hxS, hx_conv⟩ := hS (fun n ↦ (g (yseq' n)).1) (fun n ↦ (g (yseq' n)).2)
    (hfinv_uc.isQCauchy_comp hy_cauchy).1
  let a : S := ⟨x, hxS⟩
  have hf_conv : IsQConvergent pY (fun n ↦ f (g (yseq' n))) (f a) :=
    (hf_uc.isQContinuousAt a).isQConvergent_comp hx_conv
  have hfg : (fun n ↦ f (g (yseq' n))) = yseq := by
    ext n; exact Equiv.apply_ofInjective_symm hinj (yseq' n)
  rw [hfg] at hf_conv; exact ⟨f a, ⟨a, rfl⟩, hf_conv⟩

end ContinuityAndCompleteness

/-! ### 5. Bounded Linear Mappings -/

section BoundedLinear

variable {I J X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {pX : SeminormFamily ℝ X I} {pY : SeminormFamily ℝ Y J}

/-- `c : ℝ` is a q-bound for `T : X →ₗ[ℝ] Y` if `0 < c` and `∀ x j, ε > 0 → ∃ i, pY j (T x) - ε <
c * pX i x`. -/
def IsQBoundFor (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J)
    (T : X →ₗ[ℝ] Y) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (x : X) (j : J) {ε : ℝ}, 0 < ε → ∃ i : I, pY j (T x) - ε < c * pX i x
@[simp, grind =] theorem isQBoundFor_iff {T : X →ₗ[ℝ] Y} {c : ℝ} :
    IsQBoundFor pX pY T c ↔
      0 < c ∧ ∀ (x : X) (j : J) {ε : ℝ}, 0 < ε → ∃ i : I, pY j (T x) - ε < c * pX i x := by rfl

/-- A linear mapping `T : X →ₗ[ℝ] Y` is q-bounded if it admits some q-bound `c > 0`. -/
def IsQBoundedLinear (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J)
    (T : X →ₗ[ℝ] Y) : Prop := ∃ c : ℝ, IsQBoundFor pX pY T c
@[simp, grind =] theorem isQBoundedLinear_iff {T : X →ₗ[ℝ] Y} :
    IsQBoundedLinear pX pY T ↔ ∃ c : ℝ, IsQBoundFor pX pY T c := by rfl

/-- At a normable element `x : X` and for `0 < c`, `pY j (T x) ≤ c * qnorm pX x` for all `j` is
equivalent to the constructive q-bound condition at `x`. -/
theorem isQBoundFor_apply_iff_le_mul_qnorm {T : X →ₗ[ℝ] Y} {x : X} {c : ℝ}
    (hx : IsNormable pX x) (hc : 0 < c) :
    (∀ (j : J) {ε : ℝ}, 0 < ε → ∃ i : I, pY j (T x) - ε < c * pX i x) ↔
      ∀ j : J, pY j (T x) ≤ c * qnorm pX x := by
  have hs : IsLUB (Set.range fun i ↦ pX i x) (qnorm pX x) := hx.isLUB_qnorm
  constructor
  · intro h j; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨i, hi⟩ := h j hε; linarith [mul_le_mul_of_nonneg_left (hs.1 ⟨i, rfl⟩) hc.le]
  · intro h j ε hε
    have hex : ∃ i : I, qnorm pX x - ε / c < pX i x := by
      by_contra! hle
      have hub : qnorm pX x - ε / c ∈ upperBounds (Set.range fun i ↦ pX i x) := by
        rintro _ ⟨i, rfl⟩; exact hle i
      linarith [hs.2 hub, div_pos hε hc]
    obtain ⟨i, hi⟩ := hex; refine ⟨i, ?_⟩
    have hmul : c * (qnorm pX x - ε / c) < c * pX i x := mul_lt_mul_of_pos_left hi hc
    have hring : c * (qnorm pX x - ε / c) = c * qnorm pX x - ε := by field_simp
    linarith [h j]

/-- Equivalence between uniform q-continuity and q-boundedness for a linear map `u : X →ₗ[ℝ] Y`
from a q-normed space `(X, pX)` into `(Y, pY)`. -/
theorem isQUniformContinuousUniv_iff_isQBoundedLinear [IsQNorm pX] {u : X →ₗ[ℝ] Y} :
    IsQUniformContinuousUniv pX pY u ↔ IsQBoundedLinear pX pY u := by
  constructor
  · intro huc; obtain ⟨δ, hδ, h0⟩ := huc 1 one_pos
    refine ⟨1 / δ, one_div_pos.mpr hδ, fun x j {ε} hε ↦ ?_⟩
    by_cases hlt : pY j (u x) < ε
    · obtain ⟨i⟩ := IsQNorm.index_nonempty pX
      exact ⟨i, by linarith [mul_nonneg (one_div_nonneg.mpr hδ.le) (apply_nonneg (pX i) x)]⟩
    · push Not at hlt
      let s : ℝ := pY j (u x) - ε / 2
      have hs_pos : 0 < s := by dsimp [s]; linarith
      have h1 : 1 < pY j (u (s⁻¹ • x) - u 0) := by
        rw [map_zero, sub_zero, map_smul, map_smul_eq_mul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hs_pos)]
        exact (one_lt_inv_mul₀ hs_pos).mpr (by dsimp [s]; linarith)
      obtain ⟨i, hi⟩ := h0 (s⁻¹ • x) 0 ⟨j, h1⟩
      rw [sub_zero, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)] at hi
      refine ⟨i, ?_⟩
      have hmul : δ * s < pX i x := by
        have := mul_lt_mul_of_pos_left hi hs_pos
        rwa [mul_comm s δ, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at this
      have hs_div : s < (1 / δ) * pX i x := by rw [one_div_mul_eq_div, lt_div_iff₀ hδ]; linarith
      dsimp [s] at hs_div; linarith
  · rintro ⟨c, hc, hbound⟩ ε hε
    refine ⟨ε / (2 * c), by positivity, fun x x' ⟨j, hj⟩ ↦ ?_⟩
    rw [← map_sub] at hj; obtain ⟨i, hi⟩ := hbound (x - x') j (half_pos hε)
    refine ⟨i, lt_of_mul_lt_mul_left ?_ hc.le⟩
    have hring : c * (ε / (2 * c)) = ε / 2 := by field_simp
    linarith

/-- For a linear mapping `u : X →ₗ[ℝ] Y` from a q-normed space `(X, pX)` into `(Y, pY)`,
q-continuity at `0`, whole-space q-continuity, whole-space uniform q-continuity, and q-boundedness
are all equivalent. -/
theorem linear_continuous_bounded_tfae [IsQNorm pX] (u : X →ₗ[ℝ] Y) :
    List.TFAE [IsQContinuousAtUniv pX pY u 0, IsQContinuousUniv pX pY u,
      IsQUniformContinuousUniv pX pY u, IsQBoundedLinear pX pY u] := by
  tfae_have 1 → 3 := by
    intro h0 ε hε; obtain ⟨δ, hδ, h⟩ := h0 ε hε
    refine ⟨δ, hδ, fun x x' ⟨j, hj⟩ ↦ ?_⟩
    have hj' : ε < pY j (u (x - x') - u 0) := by rwa [map_zero, sub_zero, map_sub]
    obtain ⟨i, hi⟩ := h (x - x') ⟨j, hj'⟩
    exact ⟨i, by simpa only [sub_zero] using hi⟩
  tfae_have 3 → 2 := fun huc a ε hε ↦ let ⟨δ, hδ, h⟩ := huc ε hε; ⟨δ, hδ, fun x hx ↦ h x a hx⟩
  tfae_have 2 → 1 := fun hcont ↦ hcont 0
  tfae_have 3 ↔ 4 := isQUniformContinuousUniv_iff_isQBoundedLinear
  tfae_finish

/-- Equivalence between q-continuity at `0` and q-boundedness for `u : X →ₗ[ℝ] Y` on a q-normed
domain `(X, pX)`. -/
theorem isQContinuousAtUniv_zero_iff_isQBoundedLinear [IsQNorm pX] {u : X →ₗ[ℝ] Y} :
    IsQContinuousAtUniv pX pY u 0 ↔ IsQBoundedLinear pX pY u := by
  exact (linear_continuous_bounded_tfae (pX := pX) (pY := pY) u).out 1 4

/-- Equivalence between whole-space q-continuity and q-boundedness for `u : X →ₗ[ℝ] Y` on a
q-normed domain `(X, pX)`. -/
theorem isQContinuousUniv_iff_isQBoundedLinear [IsQNorm pX] {u : X →ₗ[ℝ] Y} :
    IsQContinuousUniv pX pY u ↔ IsQBoundedLinear pX pY u := by
  exact (linear_continuous_bounded_tfae (pX := pX) (pY := pY) u).out 2 4

end BoundedLinear

/-! ### 6. Locatedness & Finite Locatedness Equivalence -/

section Locatedness

/-- A subset `S ⊆ X` is finitely enumerable if it is nonempty and finite. -/
def IsFinitelyEnumerable {X : Type*} (S : Set X) : Prop := S.Nonempty ∧ S.Finite
theorem isFinitelyEnumerable_def {X : Type*} (S : Set X) :
    IsFinitelyEnumerable S = (S.Nonempty ∧ S.Finite) := by rfl
@[simp, grind =] theorem isFinitelyEnumerable_iff {X : Type*} {S : Set X} :
    IsFinitelyEnumerable S ↔ S.Nonempty ∧ S.Finite := by rfl

/-- Every singleton `{a}` is finitely enumerable. -/
theorem isFinitelyEnumerable_singleton {X : Type*} (a : X) :
    IsFinitelyEnumerable ({a} : Set X) := ⟨Set.singleton_nonempty a, Set.finite_singleton a⟩

/-- Inserting an element into a finite set yields a finitely enumerable set. -/
theorem isFinitelyEnumerable_insert {X : Type*} (a : X) {S : Set X} (hS : S.Finite) :
    IsFinitelyEnumerable (insert a S) := ⟨Set.insert_nonempty a S, hS.insert a⟩

/-- Image of a finitely enumerable set under any function is finitely enumerable. -/
theorem IsFinitelyEnumerable.image {X Z : Type*} {S : Set X} (hS : IsFinitelyEnumerable S)
    (f : X → Z) : IsFinitelyEnumerable (f '' S) := ⟨hS.1.image f, hS.2.image f⟩

/-- Induction principle for `IsFinitelyEnumerable` from singletons and `insert`. -/
theorem IsFinitelyEnumerable.induction_on {X : Type*} {P : Set X → Prop} {S : Set X}
    (hS : IsFinitelyEnumerable S) (singleton : ∀ a : X, P {a})
    (insert_step : ∀ (a : X) (T : Set X), IsFinitelyEnumerable T → P T → P (insert a T)) :
    P S := by
  rcases hS with ⟨hSne, hSfin⟩; revert hSne
  refine Set.Finite.induction_on S hSfin (fun hne ↦ absurd rfl hne.ne_empty) ?_
  intro a T _ hTfin ih _
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simpa using singleton a
  · exact insert_step a T ⟨hTne, hTfin⟩ (ih hTne)

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {p : SeminormFamily ℝ X I}

/-- Relative locatedness of `S` in `K`: `S` is nonempty and for every `x ∈ K` and `α < β`, either
every `s ∈ S` has `p i (x - s) > α` for some `i`, or some `s ∈ S` has `p i (x - s) < β` for all
`i`. -/
def IsQLocatedIn (p : SeminormFamily ℝ X I) (K S : Set X) : Prop :=
  S.Nonempty ∧ ∀ x ∈ K, ∀ α β : ℝ, α < β →
    (∀ s ∈ S, ∃ i : I, α < p i (x - s)) ∨ (∃ s ∈ S, ∀ i : I, p i (x - s) < β)
@[simp, grind =] theorem isQLocatedIn_iff {K S : Set X} :
    IsQLocatedIn p K S ↔ S.Nonempty ∧ ∀ x ∈ K, ∀ α β : ℝ, α < β →
      (∀ s ∈ S, ∃ i : I, α < p i (x - s)) ∨ (∃ s ∈ S, ∀ i : I, p i (x - s) < β) := by rfl

/-- Whole-space locatedness of `S ⊆ X` (`IsQLocatedIn p Set.univ S`). -/
def IsQLocated (p : SeminormFamily ℝ X I) (S : Set X) : Prop := IsQLocatedIn p Set.univ S
@[simp, grind =] theorem isQLocated_iff {S : Set X} :
    IsQLocated p S ↔ S.Nonempty ∧ ∀ x : X, ∀ α β : ℝ, α < β →
      (∀ s ∈ S, ∃ i : I, α < p i (x - s)) ∨ (∃ s ∈ S, ∀ i : I, p i (x - s) < β) := by
  simp [IsQLocated, IsQLocatedIn]

/-- A singleton `{a}` is located iff `{p i (x - a) | i : I}` is order-located above for every
`x : X`. -/
theorem isQLocated_singleton_iff_forall_sub_isOrderLocatedAbove {a : X} :
    IsQLocated p {a} ↔ ∀ x : X, IsOrderLocatedAbove (Set.range fun i ↦ p i (x - a)) := by
  simp only [isQLocated_iff, Set.singleton_nonempty, true_and, Set.mem_singleton_iff, forall_eq,
    exists_eq_left, isOrderLocatedAbove_iff, Set.forall_mem_range]
  refine forall_congr' fun x ↦ forall_congr' fun α ↦ forall_congr' fun β ↦ imp_congr_right fun _ ↦
    ⟨?_, ?_⟩
  · rintro (⟨i, hi⟩ | hlt); exacts [Or.inr ⟨p i (x - a), ⟨i, rfl⟩, hi⟩, Or.inl hlt]
  · rintro (hlt | ⟨_, ⟨i, rfl⟩, hi⟩); exacts [Or.inr hlt, Or.inl ⟨i, hi⟩]

/-- Constructive equivalence between singleton locatedness of `{a}` and normability of `x - a` for
all `x : X`, proved via `exists_isLUB_of_isOrderLocatedAbove` and `IsLUB.isOrderLocatedAbove`. -/
theorem isQLocated_singleton_iff_forall_sub_isNormable_of_bddAbove [Nonempty I]
    (hbdd : ∀ z : X, BddAbove (Set.range fun i ↦ p i z)) {a : X} :
    IsQLocated p {a} ↔ ∀ x : X, IsNormable p (x - a) := by
  rw [isQLocated_singleton_iff_forall_sub_isOrderLocatedAbove]
  exact ⟨fun hloc x ↦
      exists_isLUB_of_isOrderLocatedAbove (Set.range_nonempty _) (hbdd (x - a)) (hloc x),
    fun hnorm x ↦ let ⟨_, hs⟩ := hnorm x; IsLUB.isOrderLocatedAbove hs⟩

/-- On a q-normed space, `{a}` is located iff `x - a` is normable for every `x : X`. -/
theorem isQLocated_singleton_iff_forall_sub_isNormable [IsQNorm p] {a : X} :
    IsQLocated p {a} ↔ ∀ x : X, IsNormable p (x - a) := by
  have : Nonempty I := IsQNorm.index_nonempty p
  exact isQLocated_singleton_iff_forall_sub_isNormable_of_bddAbove IsQNorm.bddAbove_range

/-- Constructive implication `(i) → (ii)`: locatedness of `{0}` with pointwise boundedness implies
normability of all elements. -/
theorem isNormable_of_isQLocated_zero [Nonempty I]
    (hbdd : ∀ z : X, BddAbove (Set.range fun i ↦ p i z)) (h0 : IsQLocated p {0}) (x : X) :
    IsNormable p x := by
  simpa only [sub_zero] using
    (isQLocated_singleton_iff_forall_sub_isNormable_of_bddAbove hbdd (a := 0)).mp h0 x

/-- Constructive implication `(ii) → (iii)`: if every element is normable, every singleton is
located. -/
theorem isQLocated_singleton_of_forall_isNormable (hnorm : ∀ x : X, IsNormable p x) (a : X) :
    IsQLocated p {a} := by
  rw [isQLocated_singleton_iff_forall_sub_isOrderLocatedAbove]
  exact fun x ↦ let ⟨_, hs⟩ := hnorm (x - a); IsLUB.isOrderLocatedAbove hs

/-- Constructive implication `(iii) → (iv)`: singleton locatedness implies locatedness of all
finitely enumerable subsets. -/
theorem isQLocated_of_isFinitelyEnumerable (hsing : ∀ a : X, IsQLocated p {a}) {S : Set X}
    (hS : IsFinitelyEnumerable S) : IsQLocated p S := by
  refine hS.induction_on hsing fun a T _ ih ↦ ?_
  rw [isQLocated_iff]; refine ⟨Set.insert_nonempty a T, fun x α β hαβ ↦ ?_⟩
  have ha := (isQLocated_iff.mp (hsing a)).2 x α β hαβ
  simp only [Set.mem_singleton_iff, forall_eq, exists_eq_left] at ha
  rcases ha with ha_gt | ha_lt
  · rcases (isQLocated_iff.mp ih).2 x α β hαβ with hT_gt | ⟨t, htT, ht_lt⟩
    · refine Or.inl ?_; rintro s (rfl | hsT); exacts [ha_gt, hT_gt s hsT]
    · exact Or.inr ⟨t, Set.mem_insert_of_mem a htT, ht_lt⟩
  · exact Or.inr ⟨a, Set.mem_insert a T, ha_lt⟩

/-- Constructive implication `(iv) → (i)`: locatedness of all finitely enumerable subsets implies
locatedness of `{0}`. -/
theorem isQLocated_zero_of_forall_isFinitelyEnumerable
    (hfin : ∀ S : Set X, IsFinitelyEnumerable S → IsQLocated p S) : IsQLocated p {0} :=
  hfin {0} (isFinitelyEnumerable_singleton 0)

/-- General constructive four-way equivalence on any nonempty pointwise bounded seminorm family. -/
theorem located_zero_normable_tfae_of_bddAbove [Nonempty I]
    (hbdd : ∀ z : X, BddAbove (Set.range fun i ↦ p i z)) :
    List.TFAE [IsQLocated p {0}, ∀ x : X, IsNormable p x, ∀ a : X, IsQLocated p {a},
      ∀ S : Set X, IsFinitelyEnumerable S → IsQLocated p S] := by
  tfae_have 1 → 2 := isNormable_of_isQLocated_zero hbdd
  tfae_have 2 → 3 := isQLocated_singleton_of_forall_isNormable
  tfae_have 3 → 4 := fun hsing _ hS ↦ isQLocated_of_isFinitelyEnumerable hsing hS
  tfae_have 4 → 1 := isQLocated_zero_of_forall_isFinitelyEnumerable
  tfae_finish

/-- On a q-normed space, locatedness of `{0}`, normability of all elements, locatedness of all
singletons, and locatedness of all finitely enumerable subsets are all equivalent. -/
theorem located_zero_normable_tfae [IsQNorm p] :
    List.TFAE [IsQLocated p {0}, ∀ x : X, IsNormable p x, ∀ a : X, IsQLocated p {a},
      ∀ S : Set X, IsFinitelyEnumerable S → IsQLocated p S] := by
  have : Nonempty I := IsQNorm.index_nonempty p
  exact located_zero_normable_tfae_of_bddAbove IsQNorm.bddAbove_range

end Locatedness

end Papers.arxiv_2606_25236
