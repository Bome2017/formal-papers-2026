module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Martin Kružík, Stephan Weis,
   "Extreme points and faces in the moment problem", arXiv:2606.21391 (v1),
   https://arxiv.org/abs/2606.21391v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.VectorMeasure.Order
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Papers.arxiv_2606_21391.Simplices

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Probability Simplex, Finitely Atomic Measures, and Topological Measure Faces

This module formalizes under standard Lean axioms the measure-theoretic convex geometry of the
probability simplex $P$ on a measurable space $(X, \mathcal{F})$ and its distinguished facial
subsimplices of finitely atomic, $\tau$-smooth, and Radon probability measures:

1. **`SignedMeasure` ↔ `Measure` bridge, probability simplex, Dirac measures, and finite atoms**:
   `probSimplex X` inside `MeasureTheory.SignedMeasure X`, bridged order-isomorphically with finite
   measures via `toMeasureOfNonneg` and `Measure.toSignedMeasure`, point measures
   (`diracSignedMeasure`, `pointMeasures`), concentration (`IsConcentratedOn`), and $k$-atomic /
   finitely atomic probability measures (`IsKAtomic`, `IsFinitelyAtomic`, `finAtomicProbSet`,
   `finAtomicProbSet_eq_convexHull_pointMeasures`).
2. **Convex geometry of $P$ and $P_{\mathrm{fin}}$**: Yosida–Hewitt theorem
   (`isChoquetSimplex_probSimplex`), two-valued extreme points (`IsTwoValuedSignedProb`,
   `mem_extremePoints_probSimplex_iff_twoValued`), and facial / Choquet-simplex geometry of
   `finAtomicProbSet X`.
3. **Two-valued extreme points versus point measures**: the co-countable $\sigma$-algebra on
   $\mathbb{R}$ (`cocountableMeasurableSpace`, `cocountableSignedMeasure`,
   `example_cocountable_extreme_not_pointMeasure`) and equality $\mathrm{ext}(P) = P_1$ on
   countably generated spaces (`extremePoints_probSimplex_eq_pointMeasures_of_countablyGenerated`,
   `extremePoints_probSimplex_eq_pointMeasures_of_secondCountable`).
4. **Increasing-net supremum criterion for faces of $P$**: `IncreasingNetPair`, `netSupremumFace`,
   and `isConvexFace_probSimplex_netSupremumFace`.
5. **Radon and $\tau$-smooth Borel probability simplices and Topsøe's theorem**:
   `radonProbSet`, `tauSmoothProbSet`, faciality and Choquet-simplex properties, inclusion
   `radonProbSet X ⊆ tauSmoothProbSet X`, Topsøe's theorem
   `(tauSmoothProbSet X).extremePoints ℝ = (radonProbSet X).extremePoints ℝ = pointMeasures X`, and
   the Polish-space identity `radonProbSet X = tauSmoothProbSet X = probSimplex X`.

## Main declarations

* `Papers.arxiv_2606_21391.probSimplex`, `Papers.arxiv_2606_21391.toMeasureOfNonneg`,
  `Papers.arxiv_2606_21391.diracSignedMeasure`, `Papers.arxiv_2606_21391.pointMeasures`,
  `Papers.arxiv_2606_21391.IsConcentratedOn`, `Papers.arxiv_2606_21391.IsKAtomic`,
  `Papers.arxiv_2606_21391.IsFinitelyAtomic`, `Papers.arxiv_2606_21391.finAtomicProbSet`,
  `Papers.arxiv_2606_21391.finAtomicProbSet_eq_convexHull_pointMeasures`
* `Papers.arxiv_2606_21391.isChoquetSimplex_probSimplex`,
  `Papers.arxiv_2606_21391.IsTwoValuedSignedProb`,
  `Papers.arxiv_2606_21391.mem_extremePoints_probSimplex_iff_twoValued`,
  `Papers.arxiv_2606_21391.isConvexFace_probSimplex_finAtomicProbSet`,
  `Papers.arxiv_2606_21391.extremePoints_finAtomicProbSet_eq_pointMeasures`,
  `Papers.arxiv_2606_21391.isChoquetSimplex_finAtomicProbSet`
* `Papers.arxiv_2606_21391.cocountableMeasurableSpace`,
  `Papers.arxiv_2606_21391.cocountableSignedMeasure`,
  `Papers.arxiv_2606_21391.example_cocountable_extreme_not_pointMeasure`,
  `Papers.arxiv_2606_21391.extremePoints_probSimplex_eq_pointMeasures_of_countablyGenerated`,
  `Papers.arxiv_2606_21391.extremePoints_probSimplex_eq_pointMeasures_of_secondCountable`
* `Papers.arxiv_2606_21391.IncreasingNetPair`, `Papers.arxiv_2606_21391.netSupremumFace`,
  `Papers.arxiv_2606_21391.isConvexFace_probSimplex_netSupremumFace`
* `Papers.arxiv_2606_21391.radonProbSet`, `Papers.arxiv_2606_21391.tauSmoothProbSet`,
  `Papers.arxiv_2606_21391.isConvexFace_probSimplex_radonProbSet`,
  `Papers.arxiv_2606_21391.isConvexFace_probSimplex_tauSmoothProbSet`,
  `Papers.arxiv_2606_21391.radonProbSet_subset_tauSmoothProbSet`,
  `Papers.arxiv_2606_21391.extremePoints_tauSmoothProbSet_eq_pointMeasures`,
  `Papers.arxiv_2606_21391.extremePoints_radonProbSet_eq_pointMeasures`,
  `Papers.arxiv_2606_21391.radonProbSet_eq_probSimplex_of_polish`,
  `Papers.arxiv_2606_21391.tauSmoothProbSet_eq_probSimplex_of_polish`

## Source correspondence

Read against Section 4.1 (`\label{sec:ex-moment}`, lines 753–815 and 953–1101) of
`2026-06-19T15-Extreme-points-and-faces-in-the-moment-problem.tex`:
* Unlabeled definition at lines 753–777: `probSimplex`, `toMeasureOfNonneg`, `diracSignedMeasure`,
  `pointMeasures`, `IsConcentratedOn`, `IsKAtomic`, `IsFinitelyAtomic`, `finAtomicProbSet`,
  `finAtomicProbSet_eq_convexHull_pointMeasures`, `IsFinitelyAtomic.exists_finite_isConcentratedOn`.
* Remark `\label{rem:measures-basics}` (lines 780–806): (1) `isChoquetSimplex_probSimplex`,
  `isLinearlyCompact_probSimplex`, `isNeighborly_probSimplex`; (2) `IsTwoValuedSignedProb`,
  `mem_extremePoints_probSimplex_iff_twoValued`, `pointMeasures_subset_extremePoints_probSimplex`;
  (3) `isConvexFace_probSimplex_finAtomicProbSet`,
  `extremePoints_finAtomicProbSet_eq_pointMeasures`, `isChoquetSimplex_finAtomicProbSet`,
  `isLinearlyCompact_finAtomicProbSet`, `isNeighborly_finAtomicProbSet`.
* Example `\label{rem:co-countable}` (lines 808–815): `cocountableMeasurableSpace`,
  `cocountableSignedMeasure`, `example_cocountable_extreme_not_pointMeasure`.
* Definition `\label{def:Borel}` and Remark `\label{rem:two-valued}` (lines 953–975):
  `extremePoints_probSimplex_eq_pointMeasures_of_countablyGenerated`,
  `extremePoints_probSimplex_eq_pointMeasures_of_secondCountable`.
* Proposition `\label{pro:face-crit}` (lines 1007–1031): `IncreasingNetPair`, `netSupremumFace`,
  `isConvexFace_probSimplex_netSupremumFace`.
* Definition `\label{def:spec-Borel}` and Corollary `\label{cor:Borel-faces}` (1)–(2) with Polish
  specialization (lines 1033–1101): `radonProbSet`, `mem_radonProbSet_iff_sSup_isCompact`,
  `tauSmoothProbSet`, `mem_tauSmoothProbSet_iff_iSup_toMeasureOfNonneg`,
  `isConvexFace_probSimplex_radonProbSet`, `isConvexFace_probSimplex_tauSmoothProbSet`,
  `isChoquetSimplex_radonProbSet`, `isLinearlyCompact_radonProbSet`, `isNeighborly_radonProbSet`,
  `isChoquetSimplex_tauSmoothProbSet`, `isLinearlyCompact_tauSmoothProbSet`,
  `isNeighborly_tauSmoothProbSet`, `radonProbSet_subset_tauSmoothProbSet`,
  `isConvexFace_tauSmoothProbSet_radonProbSet`, `extremePoints_tauSmoothProbSet_eq_pointMeasures`,
  `extremePoints_radonProbSet_eq_pointMeasures`, `radonProbSet_eq_probSimplex_of_polish`,
  `tauSmoothProbSet_eq_probSimplex_of_polish`.

## Formalization Notes

None.
-/

public section

open Set MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_21391

universe u

/-! ### Section 1: `SignedMeasure` ↔ `Measure` Bridge, `probSimplex`, and Finite Atoms -/

section ProbabilitySimplexDefs

variable {X : Type*} [MeasurableSpace X]

/-- Nonnegative scalar multiplication preserves nonnegativity of signed measures. -/
theorem signedMeasure_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {s : SignedMeasure X} (hs : 0 ≤ s) :
    0 ≤ c • s := fun A hA ↦ by
  rw [smul_apply, zero_apply, smul_eq_mul]; exact mul_nonneg hc (hs A hA)

private lemma signedMeasure_sum_apply {ι : Type*} (F : Finset ι) (f : ι → SignedMeasure X)
    (A : Set X) : (∑ i ∈ F, f i) A = ∑ i ∈ F, f i A := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a G haG ih => simp [Finset.sum_insert haG, ih]

private lemma apply_nonneg_of_nonneg {s : SignedMeasure X} (hs : 0 ≤ s) (A : Set X) : 0 ≤ s A := by
  simpa only [zero_apply] using (VectorMeasure.le_iff'.mp hs) A

private lemma apply_mono_of_nonneg {s : SignedMeasure X} (hs : 0 ≤ s) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) : s A ≤ s B := by
  linarith [s.of_add_of_sdiff hA hB hAB, apply_nonneg_of_nonneg hs (B \ A)]

private lemma apply_le_univ_of_nonneg {s : SignedMeasure X} (hs : 0 ≤ s) (A : Set X) :
    s A ≤ s Set.univ := by
  by_cases hA : MeasurableSet A
  · exact apply_mono_of_nonneg hs hA MeasurableSet.univ (subset_univ A)
  · rw [s.not_measurable hA]; exact apply_nonneg_of_nonneg hs Set.univ

private lemma eq_zero_of_nonneg_of_univ_eq_zero {s : SignedMeasure X} (hs : 0 ≤ s)
    (huniv : s Set.univ = 0) : s = 0 := by
  ext A _; rw [zero_apply]
  exact le_antisymm ((apply_le_univ_of_nonneg hs A).trans_eq huniv) (apply_nonneg_of_nonneg hs A)

variable (X) in
/-- The *probability simplex* $P$ on a measurable space $X$, realized inside the real vector space
`SignedMeasure X` as the set of nonnegative signed measures of total mass $1$. -/
@[expose] def probSimplex : Set (SignedMeasure X) := {s | 0 ≤ s ∧ s Set.univ = 1}

variable (X) in
theorem probSimplex_def : probSimplex X = {s | 0 ≤ s ∧ s Set.univ = 1} := rfl

@[simp, grind =] theorem mem_probSimplex_iff {s : SignedMeasure X} :
    s ∈ probSimplex X ↔ 0 ≤ s ∧ s Set.univ = 1 := Iff.rfl

/-- When $X$ is empty, the probability simplex on $X$ is empty. -/
theorem probSimplex_eq_empty_of_isEmpty [IsEmpty X] : probSimplex X = ∅ := by
  ext s; simp only [mem_probSimplex_iff, mem_empty_iff_false, iff_false, not_and]; intro _
  rw [VectorMeasure.apply_eq_zero_of_isEmpty]; exact zero_ne_one

/-- The probability simplex `probSimplex X` is convex in `SignedMeasure X`. -/
theorem convex_probSimplex : Convex ℝ (probSimplex X) := fun _ hs₁ _ hs₂ _ _ ha hb hab ↦
  ⟨add_nonneg (signedMeasure_smul_nonneg ha hs₁.1) (signedMeasure_smul_nonneg hb hs₂.1),
    by simp only [add_apply, smul_apply, smul_eq_mul, hs₁.2, hs₂.2, mul_one]; exact hab⟩

/-- Canonical conversion of a nonnegative signed measure $s \ge 0$ into a finite `Measure X`. -/
@[expose] noncomputable def toMeasureOfNonneg (s : SignedMeasure X) (hs : 0 ≤ s) : Measure X :=
  s.toMeasureOfZeroLE Set.univ MeasurableSet.univ
    ((VectorMeasure.le_restrict_univ_iff_le 0 s).mpr hs)

theorem toMeasureOfNonneg_def (s : SignedMeasure X) (hs : 0 ≤ s) :
    toMeasureOfNonneg s hs = s.toMeasureOfZeroLE Set.univ MeasurableSet.univ
      ((VectorMeasure.le_restrict_univ_iff_le 0 s).mpr hs) := rfl

/-- Every measure obtained via `toMeasureOfNonneg` is a finite measure. -/
instance isFiniteMeasure_toMeasureOfNonneg (s : SignedMeasure X) (hs : 0 ≤ s) :
    IsFiniteMeasure (toMeasureOfNonneg s hs) :=
  SignedMeasure.toMeasureOfZeroLE_finite s _ MeasurableSet.univ

/-- Converting `toMeasureOfNonneg s hs` back to a signed measure recovers `s`. -/
@[simp] theorem toSignedMeasure_toMeasureOfNonneg {s : SignedMeasure X} (hs : 0 ≤ s) :
    (toMeasureOfNonneg s hs).toSignedMeasure = s :=
  SignedMeasure.toMeasureOfZeroLE_toSignedMeasure s
    ((VectorMeasure.le_restrict_univ_iff_le 0 s).mpr hs)

/-- Converting `μ.toSignedMeasure` for a finite measure `μ` via `toMeasureOfNonneg` recovers `μ`. -/
@[simp] theorem toMeasureOfNonneg_toSignedMeasure (μ : Measure X) [IsFiniteMeasure μ]
    (h : 0 ≤ μ.toSignedMeasure := Measure.zero_le_toSignedMeasure μ) :
    toMeasureOfNonneg μ.toSignedMeasure h = μ :=
  Measure.toSignedMeasure_toMeasureOfZeroLE μ

/-- On measurable sets, the real-valued evaluation of `toMeasureOfNonneg s hs` agrees with `s`. -/
theorem toMeasureOfNonneg_real_apply {s : SignedMeasure X} (hs : 0 ≤ s) {A : Set X}
    (hA : MeasurableSet A) : (toMeasureOfNonneg s hs).real A = s A := by
  rw [toMeasureOfNonneg, SignedMeasure.toMeasureOfZeroLE_real_apply _ _ MeasurableSet.univ hA,
    Set.univ_inter]

/-- On measurable sets, `toMeasureOfNonneg s hs A` equals `ENNReal.ofReal (s A)`. -/
theorem toMeasureOfNonneg_apply {s : SignedMeasure X} (hs : 0 ≤ s) {A : Set X}
    (hA : MeasurableSet A) : toMeasureOfNonneg s hs A = ENNReal.ofReal (s A) := by
  rw [← toMeasureOfNonneg_real_apply hs hA, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ A)]

/-- For $s \in P$, `toMeasureOfNonneg s hs.1` is a probability measure. -/
theorem isProbabilityMeasure_toMeasureOfNonneg {s : SignedMeasure X} (hs : s ∈ probSimplex X) :
    IsProbabilityMeasure (toMeasureOfNonneg s hs.1) :=
  isProbabilityMeasure_iff_real.mpr
    ((toMeasureOfNonneg_real_apply hs.1 MeasurableSet.univ).trans hs.2)

/-- Every `Measure` with `IsProbabilityMeasure` maps into `probSimplex X` under
`Measure.toSignedMeasure`. -/
theorem toSignedMeasure_mem_probSimplex (μ : Measure X) [IsProbabilityMeasure μ] :
    μ.toSignedMeasure ∈ probSimplex X :=
  ⟨Measure.zero_le_toSignedMeasure μ,
    by rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ]⟩

/-- Characterization of `probSimplex X` as the image of probability measures on $X$ under
`Measure.toSignedMeasure`. -/
theorem mem_probSimplex_iff_exists_probMeasure {s : SignedMeasure X} :
    s ∈ probSimplex X ↔ ∃ (μ : Measure X) (hμ : IsProbabilityMeasure μ),
      (let _ := hμ; μ.toSignedMeasure) = s := by
  refine ⟨fun hs ↦ ⟨toMeasureOfNonneg s hs.1, isProbabilityMeasure_toMeasureOfNonneg hs,
      toSignedMeasure_toMeasureOfNonneg hs.1⟩, fun ⟨μ, hμ, h_eq⟩ ↦ ?_⟩
  let _ : IsProbabilityMeasure μ := hμ; exact h_eq ▸ toSignedMeasure_mem_probSimplex μ

@[simp] theorem toMeasureOfNonneg_zero (h : 0 ≤ (0 : SignedMeasure X) := le_rfl) :
    toMeasureOfNonneg (0 : SignedMeasure X) h = 0 := by
  ext A hA; simp [toMeasureOfNonneg_apply h hA]

/-- Additivity of `toMeasureOfNonneg` on nonnegative signed measures. -/
theorem toMeasureOfNonneg_add {s₁ s₂ : SignedMeasure X} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs₁₂ : 0 ≤ s₁ + s₂ := add_nonneg hs₁ hs₂) :
    toMeasureOfNonneg (s₁ + s₂) hs₁₂ = toMeasureOfNonneg s₁ hs₁ + toMeasureOfNonneg s₂ hs₂ := by
  rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
    toSignedMeasure_toMeasureOfNonneg, toSignedMeasure_toMeasureOfNonneg,
    toSignedMeasure_toMeasureOfNonneg]

/-- Nonnegative scalar homogeneity of `toMeasureOfNonneg`. -/
theorem toMeasureOfNonneg_smul {c : ℝ} (hc : 0 ≤ c) {s : SignedMeasure X} (hs : 0 ≤ s)
    (hcs : 0 ≤ c • s := signedMeasure_smul_nonneg hc hs) :
    toMeasureOfNonneg (c • s) hcs = ENNReal.ofReal c • toMeasureOfNonneg s hs := by
  ext A hA
  rw [toMeasureOfNonneg_apply hcs hA, smul_apply, smul_apply, toMeasureOfNonneg_apply hs hA,
    smul_eq_mul, smul_eq_mul, ENNReal.ofReal_mul hc]

/-- Order isomorphism property of `toMeasureOfNonneg`. -/
theorem toMeasureOfNonneg_le_iff {s₁ s₂ : SignedMeasure X} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    toMeasureOfNonneg s₁ hs₁ ≤ toMeasureOfNonneg s₂ hs₂ ↔ s₁ ≤ s₂ := by
  rw [← Measure.toSignedMeasure_le_toSignedMeasure_iff, toSignedMeasure_toMeasureOfNonneg,
    toSignedMeasure_toMeasureOfNonneg]

/-- The point (Dirac) probability measure $\delta_x$ at $x \in X$, viewed as an element of
`SignedMeasure X`. -/
@[expose] noncomputable def diracSignedMeasure (x : X) : SignedMeasure X :=
  (Measure.dirac x).toSignedMeasure

theorem diracSignedMeasure_def (x : X) :
    diracSignedMeasure x = (Measure.dirac x).toSignedMeasure := rfl

/-- Evaluation of `diracSignedMeasure x` on a measurable set $A \subseteq X$. -/
theorem diracSignedMeasure_apply (x : X) {A : Set X} (hA : MeasurableSet A) :
    diracSignedMeasure x A = A.indicator 1 x := by
  rw [diracSignedMeasure, Measure.toSignedMeasure_apply_measurable hA, measureReal_def,
    Measure.dirac_apply' x hA]
  by_cases hx : x ∈ A <;> simp [hx]

theorem diracSignedMeasure_apply_of_mem {x : X} {A : Set X} (hA : MeasurableSet A) (hx : x ∈ A) :
    diracSignedMeasure x A = 1 := by
  rw [diracSignedMeasure_apply x hA, Set.indicator_of_mem hx, Pi.one_apply]

theorem diracSignedMeasure_apply_of_notMem {x : X} {A : Set X} (hA : MeasurableSet A)
    (hx : x ∉ A) : diracSignedMeasure x A = 0 := by
  rw [diracSignedMeasure_apply x hA, Set.indicator_of_notMem hx]

@[simp] theorem diracSignedMeasure_univ (x : X) : diracSignedMeasure x Set.univ = 1 :=
  diracSignedMeasure_apply_of_mem MeasurableSet.univ (mem_univ x)

theorem diracSignedMeasure_nonneg (x : X) : 0 ≤ diracSignedMeasure x :=
  Measure.zero_le_toSignedMeasure (Measure.dirac x)

/-- Every point measure `diracSignedMeasure x` belongs to `probSimplex X`. -/
theorem diracSignedMeasure_mem_probSimplex (x : X) : diracSignedMeasure x ∈ probSimplex X :=
  toSignedMeasure_mem_probSimplex (Measure.dirac x)

@[simp] theorem toMeasureOfNonneg_diracSignedMeasure (x : X)
    (h : 0 ≤ diracSignedMeasure x := diracSignedMeasure_nonneg x) :
    toMeasureOfNonneg (diracSignedMeasure x) h = Measure.dirac x :=
  toMeasureOfNonneg_toSignedMeasure (Measure.dirac x) h

/-- When singletons in $X$ are measurable, $x \mapsto \delta_x$ is injective. -/
theorem diracSignedMeasure_injective [MeasurableSingletonClass X] :
    Function.Injective (diracSignedMeasure (X := X)) := by
  intro x y hxy; by_contra hne
  have h1 := diracSignedMeasure_apply_of_mem (measurableSet_singleton x) (mem_singleton x)
  have h0 := diracSignedMeasure_apply_of_notMem (measurableSet_singleton x)
    (fun hyx : y ∈ ({x} : Set X) ↦ hne (mem_singleton_iff.mp hyx).symm)
  rw [hxy, h0] at h1; exact zero_ne_one h1

variable (X) in
/-- The set $P_1 = \{\delta_x \mid x \in X\}$ of point (Dirac) measures on $X$. -/
@[expose] noncomputable def pointMeasures : Set (SignedMeasure X) :=
  Set.range (diracSignedMeasure (X := X))

variable (X) in
theorem pointMeasures_def : pointMeasures X = Set.range (diracSignedMeasure (X := X)) := rfl

@[simp, grind =] theorem mem_pointMeasures_iff {s : SignedMeasure X} :
    s ∈ pointMeasures X ↔ ∃ x : X, diracSignedMeasure x = s := Iff.rfl

theorem diracSignedMeasure_mem_pointMeasures (x : X) :
    diracSignedMeasure x ∈ pointMeasures X := ⟨x, rfl⟩

/-- Every point measure belongs to the probability simplex: $P_1 \subseteq P$. -/
theorem pointMeasures_subset_probSimplex : pointMeasures X ⊆ probSimplex X := by
  rintro _ ⟨x, rfl⟩; exact diracSignedMeasure_mem_probSimplex x

/-- A nonnegative signed measure $s$ is *concentrated* on a measurable set $A \subseteq X$ if
$s(X \setminus A) = 0$. -/
@[expose] def IsConcentratedOn (s : SignedMeasure X) (A : Set X) : Prop :=
  MeasurableSet A ∧ 0 ≤ s ∧ s Aᶜ = 0

theorem isConcentratedOn_def {s : SignedMeasure X} {A : Set X} :
    IsConcentratedOn s A ↔ MeasurableSet A ∧ 0 ≤ s ∧ s Aᶜ = 0 := Iff.rfl

@[simp, grind =] theorem isConcentratedOn_iff {s : SignedMeasure X} {A : Set X} :
    IsConcentratedOn s A ↔ MeasurableSet A ∧ 0 ≤ s ∧ s Aᶜ = 0 := Iff.rfl

/-- Equivalence of `IsConcentratedOn s A` with `(toMeasureOfNonneg s hs) Aᶜ = 0`. -/
theorem isConcentratedOn_iff_toMeasureOfNonneg {s : SignedMeasure X} (hs : 0 ≤ s) {A : Set X} :
    IsConcentratedOn s A ↔ MeasurableSet A ∧ toMeasureOfNonneg s hs Aᶜ = 0 := by
  refine ⟨fun ⟨hA, _, h0⟩ ↦
      ⟨hA, by rw [toMeasureOfNonneg_apply hs hA.compl, h0, ENNReal.ofReal_zero]⟩,
    fun ⟨hA, h0⟩ ↦ ⟨hA, hs, ?_⟩⟩
  rw [toMeasureOfNonneg_apply hs hA.compl, ENNReal.ofReal_eq_zero] at h0
  exact le_antisymm h0 (apply_nonneg_of_nonneg hs Aᶜ)

/-- A signed measure $s$ is *$k$-atomic* ($k \in \mathbb{N}$) if $s = \sum_{i=1}^k w_i \delta_{x_i}$
for mutually distinct points $x_1, \dots, x_k \in X$ and strictly positive weights $w_i > 0$. -/
@[expose] def IsKAtomic (k : ℕ) (s : SignedMeasure X) : Prop :=
  ∃ (x : Fin k → X) (w : Fin k → ℝ),
    Function.Injective x ∧ (∀ i, 0 < w i) ∧ s = ∑ i, w i • diracSignedMeasure (x i)

theorem isKAtomic_def {k : ℕ} {s : SignedMeasure X} :
    IsKAtomic k s ↔ ∃ (x : Fin k → X) (w : Fin k → ℝ),
      Function.Injective x ∧ (∀ i, 0 < w i) ∧ s = ∑ i, w i • diracSignedMeasure (x i) := Iff.rfl

@[simp, grind =] theorem isKAtomic_iff {k : ℕ} {s : SignedMeasure X} :
    IsKAtomic k s ↔ ∃ (x : Fin k → X) (w : Fin k → ℝ),
      Function.Injective x ∧ (∀ i, 0 < w i) ∧ s = ∑ i, w i • diracSignedMeasure (x i) := Iff.rfl

/-- A signed measure is *finitely atomic* if it is $k$-atomic for some $k \in \mathbb{N}$. -/
@[expose] def IsFinitelyAtomic (s : SignedMeasure X) : Prop := ∃ k : ℕ, IsKAtomic k s

theorem isFinitelyAtomic_def {s : SignedMeasure X} :
    IsFinitelyAtomic s ↔ ∃ k : ℕ, IsKAtomic k s := Iff.rfl

@[simp, grind =] theorem isFinitelyAtomic_iff {s : SignedMeasure X} :
    IsFinitelyAtomic s ↔ ∃ k : ℕ, IsKAtomic k s := Iff.rfl

/-- When singletons in $X$ are measurable, every finitely atomic measure is concentrated on a finite
set each of whose points has strictly positive measure. -/
theorem IsFinitelyAtomic.exists_finite_isConcentratedOn [MeasurableSingletonClass X]
    {s : SignedMeasure X} (hs : IsFinitelyAtomic s) :
    ∃ A : Set X, A.Finite ∧ IsConcentratedOn s A ∧ ∀ a ∈ A, 0 < s {a} := by
  obtain ⟨k, x, w, hx_inj, hw_pos, rfl⟩ := hs
  have hA_meas : MeasurableSet (Set.range x) := (Set.finite_range x).measurableSet
  have hs_nn : 0 ≤ ∑ i, w i • diracSignedMeasure (x i) := Finset.sum_nonneg fun i _ ↦
    signedMeasure_smul_nonneg (hw_pos i).le (diracSignedMeasure_nonneg (x i))
  refine ⟨Set.range x, Set.finite_range x, ⟨hA_meas, hs_nn, ?_⟩, ?_⟩
  · rw [signedMeasure_sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_apply, diracSignedMeasure_apply_of_notMem hA_meas.compl (not_not.mpr ⟨i, rfl⟩),
      smul_zero]
  · rintro _ ⟨i, rfl⟩; rw [signedMeasure_sum_apply, Finset.sum_eq_single i]
    · rw [smul_apply,
        diracSignedMeasure_apply_of_mem (measurableSet_singleton (x i)) (mem_singleton (x i)),
        smul_eq_mul, mul_one]; exact hw_pos i
    · intro j _ hji
      rw [smul_apply, diracSignedMeasure_apply_of_notMem (measurableSet_singleton (x i))
        (fun hmem ↦ hji (hx_inj (mem_singleton_iff.mp hmem))), smul_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

variable (X) in
/-- The set $P_{\mathrm{fin}}$ of finitely atomic probability measures on $X$. -/
@[expose] def finAtomicProbSet : Set (SignedMeasure X) := {s ∈ probSimplex X | IsFinitelyAtomic s}

variable (X) in
theorem finAtomicProbSet_def : finAtomicProbSet X = {s ∈ probSimplex X | IsFinitelyAtomic s} := rfl

@[simp, grind =] theorem mem_finAtomicProbSet_iff {s : SignedMeasure X} :
    s ∈ finAtomicProbSet X ↔ s ∈ probSimplex X ∧ IsFinitelyAtomic s := Iff.rfl

/-- Inclusion $P_{\mathrm{fin}} \subseteq P$. -/
theorem finAtomicProbSet_subset_probSimplex : finAtomicProbSet X ⊆ probSimplex X :=
  fun _ hs ↦ hs.1

/-- Explicit positive-weight characterization of $P_{\mathrm{fin}}$: $s \in P_{\mathrm{fin}}$ if and
only if $s = \sum_{i=1}^k w_i \delta_{x_i}$ with injective $x$, $w_i > 0$, and $\sum_i w_i = 1$. -/
theorem mem_finAtomicProbSet_iff_exists_pos_atoms {s : SignedMeasure X} :
    s ∈ finAtomicProbSet X ↔
      ∃ (k : ℕ) (x : Fin k → X) (w : Fin k → ℝ),
        Function.Injective x ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        s = ∑ i, w i • diracSignedMeasure (x i) := by
  refine ⟨fun ⟨hs_prob, k, x, w, hx, hw, hs_eq⟩ ↦ ⟨k, x, w, hx, hw, ?_, hs_eq⟩,
    fun ⟨k, x, w, hx, hw, hw_sum, hs_eq⟩ ↦ ?_⟩
  · have huniv := hs_prob.2
    rw [hs_eq, signedMeasure_sum_apply] at huniv
    simpa only [smul_apply, diracSignedMeasure_univ, smul_eq_mul, mul_one] using huniv
  · refine ⟨⟨?_, ?_⟩, k, x, w, hx, hw, hs_eq⟩
    · rw [hs_eq]
      exact Finset.sum_nonneg fun i _ ↦
        signedMeasure_smul_nonneg (hw i).le (diracSignedMeasure_nonneg (x i))
    · rw [hs_eq, signedMeasure_sum_apply]
      simpa only [smul_apply, diracSignedMeasure_univ, smul_eq_mul, mul_one] using hw_sum

/-- Inclusion $P_1 \subseteq P_{\mathrm{fin}}$. -/
theorem pointMeasures_subset_finAtomicProbSet : pointMeasures X ⊆ finAtomicProbSet X := by
  rintro _ ⟨x₀, rfl⟩; rw [mem_finAtomicProbSet_iff_exists_pos_atoms]
  exact ⟨1, fun _ ↦ x₀, fun _ ↦ 1, Function.injective_of_subsingleton _,
    fun _ ↦ zero_lt_one, by simp, by simp⟩

/-- Conversion of a nonnegative linear combination of Dirac signed measures via `toMeasureOfNonneg`
into the corresponding combination of `Measure.dirac` measures. -/
theorem toMeasureOfNonneg_sum_diracSignedMeasure {k : ℕ} (x : Fin k → X) {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hs : 0 ≤ ∑ i, w i • diracSignedMeasure (x i) := Finset.sum_nonneg fun i _ ↦
      signedMeasure_smul_nonneg (hw i) (diracSignedMeasure_nonneg (x i))) :
    toMeasureOfNonneg (∑ i, w i • diracSignedMeasure (x i)) hs =
      ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i) := by
  have hfinset : ∀ (F : Finset (Fin k)) (hF : 0 ≤ ∑ i ∈ F, w i • diracSignedMeasure (x i)),
      toMeasureOfNonneg (∑ i ∈ F, w i • diracSignedMeasure (x i)) hF =
        ∑ i ∈ F, ENNReal.ofReal (w i) • Measure.dirac (x i) := by
    intro F; induction F using Finset.induction_on with
    | empty => intro hF; simp only [Finset.sum_empty, toMeasureOfNonneg_zero]
    | insert a F haF ih =>
      intro hF
      have ha_nn := signedMeasure_smul_nonneg (hw a) (diracSignedMeasure_nonneg (x a))
      have hF_nn : 0 ≤ ∑ i ∈ F, w i • diracSignedMeasure (x i) := Finset.sum_nonneg fun i _ ↦
        signedMeasure_smul_nonneg (hw i) (diracSignedMeasure_nonneg (x i))
      simp only [Finset.sum_insert haF]
      rw [toMeasureOfNonneg_add ha_nn hF_nn, toMeasureOfNonneg_smul (hw a)
        (diracSignedMeasure_nonneg (x a)), toMeasureOfNonneg_diracSignedMeasure, ih hF_nn]
  exact hfinset Finset.univ hs

/-- The set $P_{\mathrm{fin}}$ of finitely atomic probability measures equals the convex hull of the
set $P_1$ of point measures. -/
theorem finAtomicProbSet_eq_convexHull_pointMeasures :
    finAtomicProbSet X = convexHull ℝ (pointMeasures X) := by
  refine Subset.antisymm (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · obtain ⟨k, x, w, _, hw_pos, hw_sum, rfl⟩ := mem_finAtomicProbSet_iff_exists_pos_atoms.mp hs
    exact (convex_convexHull ℝ (pointMeasures X)).sum_mem (fun i _ ↦ (hw_pos i).le) hw_sum
      (fun i _ ↦ subset_convexHull ℝ _ (diracSignedMeasure_mem_pointMeasures (x i)))
  · rw [mem_convexHull_iff_exists_fintype] at hs
    obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hs_sum⟩ := hs
    classical
    choose y hy using hz_mem
    let J : Finset ι := Finset.univ.filter fun j ↦ 0 < w j
    have hJ_sum : ∑ j ∈ J, w j = 1 := by
      rw [Finset.sum_filter]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hw_sum
      split_ifs with hpos <;> [rfl; exact (le_antisymm (not_lt.mp hpos) (hw_nn j)).symm]
    have hJ_comb : ∑ j ∈ J, w j • diracSignedMeasure (y j) = s := by
      rw [Finset.sum_filter]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hs_sum
      split_ifs with hpos <;> [rw [hy j]; rw [le_antisymm (not_lt.mp hpos) (hw_nn j), zero_smul]]
    let S : Finset X := J.image y
    let u : X → ℝ := fun a ↦ ∑ j ∈ J with y j = a, w j
    have hu_pos : ∀ a ∈ S, 0 < u a := fun a haS ↦ by
      obtain ⟨j₀, hj₀J, rfl⟩ := Finset.mem_image.mp haS
      exact lt_of_lt_of_le (Finset.mem_filter.mp hj₀J).2
        (Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_filter.mpr ⟨hj₀J, rfl⟩))
    have hu_sum : ∑ a ∈ S, u a = 1 :=
      (Finset.sum_fiberwise_of_maps_to (fun j hj ↦ Finset.mem_image_of_mem y hj) w).trans hJ_sum
    have hu_comb : ∑ a ∈ S, u a • diracSignedMeasure a = s := by
      have h1 : ∀ a ∈ S, u a • diracSignedMeasure a =
          ∑ j ∈ J with y j = a, w j • diracSignedMeasure (y j) := fun a _ ↦ by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl h1,
        Finset.sum_fiberwise_of_maps_to (fun j hj ↦ Finset.mem_image_of_mem y hj), hJ_comb]
    let e : Fin S.card ≃ S := S.equivFin.symm
    rw [mem_finAtomicProbSet_iff_exists_pos_atoms]
    refine ⟨S.card, fun i ↦ (e i).1, fun i ↦ u (e i).1,
      Subtype.val_injective.comp e.injective, fun i ↦ hu_pos (e i).1 (e i).2, ?_, ?_⟩
    · rw [e.sum_comp (fun a : S ↦ u a.1), Finset.sum_coe_sort S, hu_sum]
    · rw [← hu_comb, e.sum_comp (fun a : S ↦ u a.1 • diracSignedMeasure a.1)]
      exact (Finset.sum_coe_sort S (fun a ↦ u a • diracSignedMeasure a)).symm

end ProbabilitySimplexDefs

/-! ### Section 2: Yosida–Hewitt Theorem, Two-Valued Extreme Points, and $P_{\mathrm{fin}}$ -/

section ProbabilitySimplexGeometry

variable {X : Type*} [MeasurableSpace X]

private lemma mem_homogenizedCone_probSimplex_iff [Nonempty X] {u : SignedMeasure X × ℝ} :
    u ∈ homogenizedCone (probSimplex X) ↔ 0 ≤ u.1 ∧ u.2 = u.1 Set.univ := by
  rw [mem_homogenizedCone_iff]; refine ⟨?_, fun ⟨hu₁, hu₂⟩ ↦ ?_⟩
  · rintro ⟨r, hr, s, hs, rfl⟩; refine ⟨signedMeasure_smul_nonneg hr hs.1, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_apply, smul_eq_mul, hs.2, mul_one]
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    rcases (apply_nonneg_of_nonneg hu₁ Set.univ).eq_or_lt with hr0 | hr_pos
    · have hu0 : u.1 = 0 := eq_zero_of_nonneg_of_univ_eq_zero hu₁ hr0.symm
      refine ⟨0, le_rfl, diracSignedMeasure x₀, diracSignedMeasure_mem_probSimplex x₀, ?_⟩
      ext <;> simp [hu0, hu₂]
    · let r : ℝ := u.1 Set.univ; let s : SignedMeasure X := r⁻¹ • u.1
      have hs : s ∈ probSimplex X := ⟨signedMeasure_smul_nonneg (inv_nonneg.mpr hr_pos.le) hu₁,
        by dsimp only [s, r]; rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ hr_pos.ne']⟩
      refine ⟨r, hr_pos.le, s, hs, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, s, r, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      · simp only [Prod.smul_snd, smul_eq_mul, mul_one, hu₂, r]

/-- **Yosida–Hewitt Theorem**: the probability simplex `probSimplex X` on any measurable space $X$
is a Choquet simplex. -/
theorem isChoquetSimplex_probSimplex : IsChoquetSimplex (probSimplex X) := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [probSimplex_eq_empty_of_isEmpty]; exact isChoquetSimplex_empty
  have hle_iff : ∀ {a b : SignedMeasure X × ℝ},
      a ∈ homogenizedCone (probSimplex X) → b ∈ homogenizedCone (probSimplex X) →
        (coneLe (homogenizedCone (probSimplex X)) a b ↔ a.1 ≤ b.1) := by
    intro a b ha hb
    obtain ⟨_, ha₂⟩ := mem_homogenizedCone_probSimplex_iff.mp ha
    obtain ⟨_, hb₂⟩ := mem_homogenizedCone_probSimplex_iff.mp hb
    rw [coneLe_iff, mem_homogenizedCone_probSimplex_iff]
    refine ⟨fun ⟨hdiff, _⟩ A hA ↦
        sub_nonneg.mp (by simpa only [Prod.fst_sub, sub_apply, zero_apply] using hdiff A hA),
      fun hle ↦ ⟨fun A hA ↦ ?_, by simp only [Prod.snd_sub, Prod.fst_sub, sub_apply, ha₂, hb₂]⟩⟩
    simp only [Prod.fst_sub, sub_apply, zero_apply, sub_nonneg]; exact hle A hA
  rw [isChoquetSimplex_iff]; refine ⟨convex_probSimplex, fun a ha b hb ↦ ?_⟩
  obtain ⟨ha₁, _⟩ := mem_homogenizedCone_probSimplex_iff.mp ha
  obtain ⟨hb₁, _⟩ := mem_homogenizedCone_probSimplex_iff.mp hb
  let μ₁ : Measure X := toMeasureOfNonneg a.1 ha₁
  let μ₂ : Measure X := toMeasureOfNonneg b.1 hb₁
  let μ_sup : Measure X := μ₁ ⊔ μ₂
  let _ : IsFiniteMeasure μ_sup := ⟨lt_of_le_of_lt
    ((sup_le (Measure.le_add_right le_rfl) (Measure.le_add_left le_rfl) : μ_sup ≤ μ₁ + μ₂) Set.univ)
    (measure_lt_top (μ₁ + μ₂) Set.univ)⟩
  let s_sup : SignedMeasure X := μ_sup.toSignedMeasure
  let u_sup : SignedMeasure X × ℝ := (s_sup, s_sup Set.univ)
  have hu_sup : u_sup ∈ homogenizedCone (probSimplex X) :=
    mem_homogenizedCone_probSimplex_iff.mpr ⟨Measure.zero_le_toSignedMeasure μ_sup, rfl⟩
  let μ_inf : Measure X := μ₁ ⊓ μ₂
  let _ : IsFiniteMeasure μ_inf :=
    ⟨lt_of_le_of_lt ((inf_le_left : μ_inf ≤ μ₁) Set.univ) (measure_lt_top μ₁ Set.univ)⟩
  let s_inf : SignedMeasure X := μ_inf.toSignedMeasure
  let u_inf : SignedMeasure X × ℝ := (s_inf, s_inf Set.univ)
  have hu_inf : u_inf ∈ homogenizedCone (probSimplex X) :=
    mem_homogenizedCone_probSimplex_iff.mpr ⟨Measure.zero_le_toSignedMeasure μ_inf, rfl⟩
  have hord : ∀ {w : SignedMeasure X × ℝ} (hw : 0 ≤ w.1) (ν : Measure X) [IsFiniteMeasure ν],
      (w.1 ≤ ν.toSignedMeasure ↔ toMeasureOfNonneg w.1 hw ≤ ν) ∧
        (ν.toSignedMeasure ≤ w.1 ↔ ν ≤ toMeasureOfNonneg w.1 hw) := fun hw ν ↦
    ⟨by rw [← toMeasureOfNonneg_le_iff hw (Measure.zero_le_toSignedMeasure ν),
          toMeasureOfNonneg_toSignedMeasure ν],
     by rw [← toMeasureOfNonneg_le_iff (Measure.zero_le_toSignedMeasure ν) hw,
          toMeasureOfNonneg_toSignedMeasure ν]⟩
  refine ⟨⟨u_sup, isConeLUB_iff.mpr ⟨hu_sup, ?_, ?_, ?_⟩⟩,
    ⟨u_inf, isConeGLB_iff.mpr ⟨hu_inf, ?_, ?_, ?_⟩⟩⟩
  · rw [hle_iff ha hu_sup, (hord ha₁ μ_sup).1]; exact le_sup_left
  · rw [hle_iff hb hu_sup, (hord hb₁ μ_sup).1]; exact le_sup_right
  · intro w hw haw hbw; obtain ⟨hw₁, _⟩ := mem_homogenizedCone_probSimplex_iff.mp hw
    rw [hle_iff ha hw, ← toMeasureOfNonneg_le_iff ha₁ hw₁] at haw
    rw [hle_iff hb hw, ← toMeasureOfNonneg_le_iff hb₁ hw₁] at hbw
    rw [hle_iff hu_sup hw, (hord hw₁ μ_sup).2]; exact sup_le haw hbw
  · rw [hle_iff hu_inf ha, (hord ha₁ μ_inf).2]; exact inf_le_left
  · rw [hle_iff hu_inf hb, (hord hb₁ μ_inf).2]; exact inf_le_right
  · intro w hw hwa hwb; obtain ⟨hw₁, _⟩ := mem_homogenizedCone_probSimplex_iff.mp hw
    rw [hle_iff hw ha, ← toMeasureOfNonneg_le_iff hw₁ ha₁] at hwa
    rw [hle_iff hw hb, ← toMeasureOfNonneg_le_iff hw₁ hb₁] at hwb
    rw [hle_iff hw hu_inf, (hord hw₁ μ_inf).1]; exact le_inf hwa hwb

/-- The probability simplex `probSimplex X` is linearly compact. -/
theorem isLinearlyCompact_probSimplex : IsLinearlyCompact (probSimplex X) :=
  isChoquetSimplex_probSimplex.isLinearlyCompact

/-- The probability simplex `probSimplex X` is $k$-neighborly for every $k \in \mathbb{N}$. -/
theorem isNeighborly_probSimplex (k : ℕ) : IsNeighborly k (probSimplex X) :=
  isChoquetSimplex_probSimplex.isNeighborly k

/-- A signed measure $s$ is a *two-valued probability measure* if $s \in P$ and $s(A) \in \{0, 1\}$
for every measurable set $A \subseteq X$. -/
@[expose] def IsTwoValuedSignedProb (s : SignedMeasure X) : Prop :=
  s ∈ probSimplex X ∧ ∀ A, MeasurableSet A → s A = 0 ∨ s A = 1

theorem isTwoValuedSignedProb_def {s : SignedMeasure X} :
    IsTwoValuedSignedProb s ↔ s ∈ probSimplex X ∧ ∀ A, MeasurableSet A → s A = 0 ∨ s A = 1 :=
  Iff.rfl

@[simp, grind =] theorem isTwoValuedSignedProb_iff {s : SignedMeasure X} :
    IsTwoValuedSignedProb s ↔ s ∈ probSimplex X ∧ ∀ A, MeasurableSet A → s A = 0 ∨ s A = 1 :=
  Iff.rfl

/-- Extreme points of `probSimplex X` are precisely the $\{0, 1\}$-valued probability measures. -/
theorem mem_extremePoints_probSimplex_iff_twoValued {s : SignedMeasure X} :
    s ∈ (probSimplex X).extremePoints ℝ ↔ IsTwoValuedSignedProb s := by
  refine ⟨fun hs_ext ↦ ⟨hs_ext.1, fun A hA ↦ ?_⟩, fun ⟨hs_prob, htwo⟩ ↦ ⟨hs_prob, ?_⟩⟩
  · have hs_prob : s ∈ probSimplex X := hs_ext.1
    by_contra hnot; push Not at hnot; obtain ⟨hne0, hne1⟩ := hnot
    have hp_pos : 0 < s A := (apply_nonneg_of_nonneg hs_prob.1 A).lt_of_ne' hne0
    have hq_pos : 0 < 1 - s A :=
      sub_pos.mpr (((apply_le_univ_of_nonneg hs_prob.1 A).trans_eq hs_prob.2).lt_of_ne hne1)
    have hsAc : s Aᶜ = 1 - s A := by rw [s.of_compl hA, hs_prob.2]
    let p : ℝ := s A; let q : ℝ := 1 - s A
    let s₁ : SignedMeasure X := p⁻¹ • s.restrict A
    let s₂ : SignedMeasure X := q⁻¹ • s.restrict Aᶜ
    have hs_restr_nn : ∀ {B : Set X}, MeasurableSet B → 0 ≤ s.restrict B := fun {B} hB E hE ↦ by
      rw [VectorMeasure.restrict_apply _ hB hE, zero_apply]
      exact apply_nonneg_of_nonneg hs_prob.1 (E ∩ B)
    have hs₁_prob : s₁ ∈ probSimplex X := ⟨signedMeasure_smul_nonneg (inv_nonneg.mpr hp_pos.le)
      (hs_restr_nn hA), by
        dsimp only [s₁, p]; rw [smul_apply, VectorMeasure.restrict_apply _ hA MeasurableSet.univ,
          Set.univ_inter, smul_eq_mul, inv_mul_cancel₀ hp_pos.ne']⟩
    have hs₂_prob : s₂ ∈ probSimplex X := ⟨signedMeasure_smul_nonneg (inv_nonneg.mpr hq_pos.le)
      (hs_restr_nn hA.compl), by
        dsimp only [s₂, q]; rw [smul_apply, VectorMeasure.restrict_apply _ hA.compl
          MeasurableSet.univ, Set.univ_inter, hsAc, smul_eq_mul, inv_mul_cancel₀ hq_pos.ne']⟩
    have hcomb : p • s₁ + q • s₂ = s := by
      dsimp only [s₁, s₂]; rw [smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul, smul_smul,
        mul_inv_cancel₀ hq_pos.ne', one_smul]; ext E hE
      rw [add_apply, VectorMeasure.restrict_apply _ hA hE,
        VectorMeasure.restrict_apply _ hA.compl hE,
        ← s.of_union (disjoint_compl_right.mono inf_le_right inf_le_right)
          (hE.inter hA) (hE.inter hA.compl), Set.inter_union_compl]
    have hs₁_eq : s₁ = s :=
      hs_ext.2 hs₁_prob hs₂_prob ⟨p, q, hp_pos, hq_pos, add_sub_cancel _ _, hcomb⟩
    have hs₁A : s₁ A = 1 := by
      dsimp only [s₁, p]; rw [smul_apply, VectorMeasure.restrict_apply _ hA hA, Set.inter_self,
        smul_eq_mul, inv_mul_cancel₀ hp_pos.ne']
    exact hne1 (hs₁_eq ▸ hs₁A)
  · intro s₁ hs₁ s₂ hs₂ ⟨a, b, ha, hb, hab, hcomb⟩; ext A hA
    have hs₁A_nn := apply_nonneg_of_nonneg hs₁.1 A
    have hs₂A_nn := apply_nonneg_of_nonneg hs₂.1 A
    have hs₁A_le : s₁ A ≤ 1 := (apply_le_univ_of_nonneg hs₁.1 A).trans_eq hs₁.2
    have hs₂A_le : s₂ A ≤ 1 := (apply_le_univ_of_nonneg hs₂.1 A).trans_eq hs₂.2
    have hcombA : a * s₁ A + b * s₂ A = s A := by
      simpa only [add_apply, smul_apply, smul_eq_mul] using congr_arg (fun m ↦ m A) hcomb
    rcases htwo A hA with hs0 | hs1 <;> [rw [hs0] at hcombA ⊢; rw [hs1] at hcombA ⊢] <;> nlinarith

/-- Every point measure is an extreme point of the probability simplex: $P_1 \subseteq
\mathrm{ext}(P)$. -/
theorem pointMeasures_subset_extremePoints_probSimplex :
    pointMeasures X ⊆ (probSimplex X).extremePoints ℝ := by
  rintro _ ⟨x, rfl⟩; rw [mem_extremePoints_probSimplex_iff_twoValued]
  refine ⟨diracSignedMeasure_mem_probSimplex x, fun A hA ↦ ?_⟩
  by_cases hx : x ∈ A
  · exact Or.inr (diracSignedMeasure_apply_of_mem hA hx)
  · exact Or.inl (diracSignedMeasure_apply_of_notMem hA hx)

/-- The set $P_{\mathrm{fin}}$ of finitely atomic probability measures is a convex face of the
probability simplex $P$. -/
theorem isConvexFace_probSimplex_finAtomicProbSet :
    Set.IsConvexFace (probSimplex X) (finAtomicProbSet X) := by
  rw [finAtomicProbSet_eq_convexHull_pointMeasures]
  exact isChoquetSimplex_probSimplex.isConvexFace_convexHull_of_subset_extremePoints
    pointMeasures_subset_extremePoints_probSimplex

/-- The extreme points of $P_{\mathrm{fin}}$ are precisely the point measures $P_1$. -/
theorem extremePoints_finAtomicProbSet_eq_pointMeasures :
    (finAtomicProbSet X).extremePoints ℝ = pointMeasures X := by
  refine Subset.antisymm ?_ (fun _ hs ↦ ⟨pointMeasures_subset_finAtomicProbSet hs,
    fun _ hx₁ _ hx₂ hxseg ↦ (pointMeasures_subset_extremePoints_probSimplex hs).2
      (finAtomicProbSet_subset_probSimplex hx₁) (finAtomicProbSet_subset_probSimplex hx₂) hxseg⟩)
  rw [finAtomicProbSet_eq_convexHull_pointMeasures]; exact extremePoints_convexHull_subset

/-- $P_{\mathrm{fin}}$ is a Choquet simplex. -/
theorem isChoquetSimplex_finAtomicProbSet : IsChoquetSimplex (finAtomicProbSet X) :=
  isChoquetSimplex_probSimplex.of_isConvexFace isConvexFace_probSimplex_finAtomicProbSet

/-- $P_{\mathrm{fin}}$ is linearly compact. -/
theorem isLinearlyCompact_finAtomicProbSet : IsLinearlyCompact (finAtomicProbSet X) :=
  isChoquetSimplex_finAtomicProbSet.isLinearlyCompact

/-- $P_{\mathrm{fin}}$ is $k$-neighborly for every $k \in \mathbb{N}$. -/
theorem isNeighborly_finAtomicProbSet (k : ℕ) : IsNeighborly k (finAtomicProbSet X) :=
  isChoquetSimplex_finAtomicProbSet.isNeighborly k

end ProbabilitySimplexGeometry

/-! ### Section 3: Co-Countable $\sigma$-Algebra Counterexample and Countably Generated Spaces -/

section TwoValuedVsPointMeasures

/-- The *co-countable $\sigma$-algebra* on $\mathbb{R}$, whose measurable sets are subsets
$A \subseteq \mathbb{R}$ such that either $A$ or $\mathbb{R} \setminus A$ is countable. -/
@[instance_reducible] def cocountableMeasurableSpace : MeasurableSpace ℝ where
  MeasurableSet' A := A.Countable ∨ Aᶜ.Countable
  measurableSet_empty := Or.inl Set.countable_empty
  measurableSet_compl _ hA := by rwa [compl_compl, or_comm]
  measurableSet_iUnion f hf := by
    by_cases hall : ∀ n, (f n).Countable
    · exact Or.inl (Set.countable_iUnion hall)
    · push Not at hall; obtain ⟨n₀, hn₀⟩ := hall
      exact Or.inr (((hf n₀).resolve_left hn₀).mono
        (by rw [compl_iUnion]; exact Set.iInter_subset _ n₀))

/-- All singletons in $\mathbb{R}$ are measurable in `cocountableMeasurableSpace`. -/
theorem measurableSingletonClass_cocountableMeasurableSpace :
    @MeasurableSingletonClass ℝ cocountableMeasurableSpace :=
  let _ : MeasurableSpace ℝ := cocountableMeasurableSpace
  ⟨fun x ↦ Or.inl (Set.countable_singleton x)⟩

private lemma not_countable_and_compl_countable_real (A : Set ℝ) :
    ¬ (A.Countable ∧ Aᶜ.Countable) := fun ⟨hA, hAc⟩ ↦
  not_countable_univ (Set.union_compl_self A ▸ hA.union hAc)

private noncomputable def cocountableSetFun (A : Set ℝ) : ℝ := by
  classical exact if Aᶜ.Countable then 1 else 0

private lemma cocountableSetFun_of_countable {A : Set ℝ} (hA : A.Countable) :
    cocountableSetFun A = 0 := by
  classical exact ite_eq_right fun hAc ↦ not_countable_and_compl_countable_real A ⟨hA, hAc⟩

private lemma cocountableSetFun_of_compl_countable {A : Set ℝ} (hAc : Aᶜ.Countable) :
    cocountableSetFun A = 1 := by
  classical exact ite_eq_left hAc

/-- The $\{0, 1\}$-valued signed probability measure on $(\mathbb{R}, \text{co-countable})$
assigning $0$ to countable sets and $1$ to co-countable sets. -/
noncomputable def cocountableSignedMeasure : @SignedMeasure ℝ cocountableMeasurableSpace :=
  let _ : MeasurableSpace ℝ := cocountableMeasurableSpace
  { measureOf' := cocountableSetFun
    empty' := cocountableSetFun_of_countable Set.countable_empty
    not_measurable' := fun _ hA ↦ by classical exact ite_eq_right fun hAc ↦ hA (Or.inr hAc)
    m_iUnion' := fun f hf hdisj ↦ by
      by_cases hall : ∀ n, (f n).Countable
      · have h0 : ∀ n, cocountableSetFun (f n) = 0 := fun n ↦
          cocountableSetFun_of_countable (hall n)
        rw [cocountableSetFun_of_countable (Set.countable_iUnion hall)]
        simpa only [h0] using hasSum_zero
      · push Not at hall; obtain ⟨n₀, hn₀⟩ := hall
        have hn₀_compl : (f n₀)ᶜ.Countable := (hf n₀).resolve_left hn₀
        have hiUnion_compl : (⋃ n, f n)ᶜ.Countable :=
          hn₀_compl.mono (by rw [compl_iUnion]; exact Set.iInter_subset _ n₀)
        rw [cocountableSetFun_of_compl_countable hiUnion_compl]
        refine cocountableSetFun_of_compl_countable hn₀_compl ▸ hasSum_single n₀ fun m hmn₀ ↦
          cocountableSetFun_of_countable (hn₀_compl.mono ((hdisj hmn₀).subset_compl_right)) }

/-- On the co-countable $\sigma$-algebra on $\mathbb{R}$, `cocountableSignedMeasure` is an extreme
point of the probability simplex that is not a point measure. -/
theorem example_cocountable_extreme_not_pointMeasure :
    cocountableSignedMeasure ∈
      (@probSimplex ℝ cocountableMeasurableSpace).extremePoints ℝ \
        @pointMeasures ℝ cocountableMeasurableSpace := by
  let _ : MeasurableSpace ℝ := cocountableMeasurableSpace
  refine ⟨?_, ?_⟩
  · rw [mem_extremePoints_probSimplex_iff_twoValued]
    refine ⟨⟨fun A _ ↦ ?_, cocountableSetFun_of_compl_countable (by simp)⟩, fun A hA ↦ ?_⟩
    · classical change (0 : ℝ) ≤ if Aᶜ.Countable then 1 else 0; split_ifs <;> norm_num
    · rcases hA with hcnt | hccnt
      · exact Or.inl (cocountableSetFun_of_countable hcnt)
      · exact Or.inr (cocountableSetFun_of_compl_countable hccnt)
  · rintro ⟨x, hx⟩
    have h1 := @diracSignedMeasure_apply_of_mem ℝ cocountableMeasurableSpace x {x}
      (Or.inl (Set.countable_singleton x)) (mem_singleton x)
    have h0 := cocountableSetFun_of_countable (Set.countable_singleton x)
    exact one_ne_zero (h1.symm.trans ((congr_arg (fun m ↦ m {x}) hx).trans h0))

/-- If a measurable space $(X, \mathcal{F})$ is countably generated, every extreme point of the
probability simplex `probSimplex X` is a point measure: $\mathrm{ext}(P) = P_1$. -/
theorem extremePoints_probSimplex_eq_pointMeasures_of_countablyGenerated
    {X : Type*} [mX : MeasurableSpace X]
    (hC : ∃ C : Set (Set X), C.Countable ∧ mX = MeasurableSpace.generateFrom C) :
    (probSimplex X).extremePoints ℝ = pointMeasures X := by
  refine Subset.antisymm (fun s hs_ext ↦ ?_) pointMeasures_subset_extremePoints_probSimplex
  obtain ⟨hs_prob, htwo⟩ := mem_extremePoints_probSimplex_iff_twoValued.mp hs_ext
  obtain ⟨C, hC_cnt, hmX⟩ := hC
  let _ : Countable C := hC_cnt.to_subtype
  let μ : Measure X := toMeasureOfNonneg s hs_prob.1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_toMeasureOfNonneg hs_prob
  have hC_meas : ∀ S : C, MeasurableSet S.1 := fun S ↦
    hmX ▸ MeasurableSpace.measurableSet_generateFrom S.2
  let B : C → Set X := fun S ↦ @ite _ (s S.1 = 1) (Classical.propDecidable _) S.1 S.1ᶜ
  have hB_pos : ∀ S : C, s S.1 = 1 → B S = S.1 := fun S h1 ↦ ite_eq_left h1
  have hB_neg : ∀ S : C, s S.1 ≠ 1 → B S = S.1ᶜ := fun S h1 ↦ ite_eq_right h1
  have hB_meas : ∀ S : C, MeasurableSet (B S) := fun S ↦ by
    by_cases h1 : s S.1 = 1
    · rw [hB_pos S h1]; exact hC_meas S
    · rw [hB_neg S h1]; exact (hC_meas S).compl
  have hB_compl_zero : ∀ S : C, μ (B S)ᶜ = 0 := fun S ↦ by
    have hsBS : s (B S) = 1 := by
      by_cases h1 : s S.1 = 1
      · rw [hB_pos S h1, h1]
      · rw [hB_neg S h1, s.of_compl (hC_meas S), hs_prob.2,
          (htwo S.1 (hC_meas S)).resolve_right h1, sub_zero]
    rw [toMeasureOfNonneg_apply hs_prob.1 (hB_meas S).compl, s.of_compl (hB_meas S),
      hs_prob.2, hsBS, sub_self, ENNReal.ofReal_zero]
  let A₀ : Set X := ⋂ S : C, B S
  have hA₀_meas : MeasurableSet A₀ := MeasurableSet.iInter hB_meas
  have hA₀_compl_zero : μ A₀ᶜ = 0 := by
    rw [← nonpos_iff_eq_zero, compl_iInter]
    exact (measure_iUnion_le _).trans_eq (by simp [hB_compl_zero])
  have hA₀_one : μ A₀ = 1 := (prob_compl_eq_zero_iff hA₀_meas).mp hA₀_compl_zero
  obtain ⟨x₀, hx₀⟩ : A₀.Nonempty := by
    rcases A₀.eq_empty_or_nonempty with h_emp | h_ne
    · rw [h_emp, measure_empty] at hA₀_one; exact False.elim (zero_ne_one hA₀_one)
    · exact h_ne
  refine ⟨x₀, ?_⟩
  ext E hE
  have hgen : MeasurableSpace.GenerateMeasurable C E := by rwa [hmX] at hE
  clear hE
  have hagree : MeasurableSet E ∧ s E = diracSignedMeasure x₀ E := by
    induction hgen with
    | basic T hTC =>
      let S : C := ⟨T, hTC⟩
      have hxBS : x₀ ∈ B S := mem_iInter.mp hx₀ S
      refine ⟨hC_meas S, ?_⟩
      by_cases hs1 : s T = 1
      · rw [hB_pos S hs1] at hxBS; rw [hs1, diracSignedMeasure_apply_of_mem (hC_meas S) hxBS]
      · rw [hB_neg S hs1] at hxBS
        rw [(htwo T (hC_meas S)).resolve_right hs1,
          diracSignedMeasure_apply_of_notMem (hC_meas S) hxBS]
    | empty => exact ⟨MeasurableSet.empty, by simp⟩
    | compl _ _ ih =>
      exact ⟨ih.1.compl, by
        rw [s.of_compl ih.1, (diracSignedMeasure x₀).of_compl ih.1, hs_prob.2,
          diracSignedMeasure_univ, ih.2]⟩
    | iUnion f _ ih =>
      have hf_meas : ∀ n, MeasurableSet (f n) := fun n ↦ (ih n).1
      have hU_meas : MeasurableSet (⋃ n, f n) := MeasurableSet.iUnion hf_meas
      refine ⟨hU_meas, ?_⟩
      by_cases hx_mem : x₀ ∈ ⋃ n, f n
      · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx_mem
        have hfn₀ : s (f n₀) = 1 := by
          rw [(ih n₀).2, diracSignedMeasure_apply_of_mem (hf_meas n₀) hn₀]
        have hle1 : s (⋃ n, f n) ≤ 1 := (apply_le_univ_of_nonneg hs_prob.1 _).trans_eq hs_prob.2
        have hge1 : 1 ≤ s (⋃ n, f n) :=
          hfn₀ ▸ apply_mono_of_nonneg hs_prob.1 (hf_meas n₀) hU_meas (subset_iUnion f n₀)
        rw [le_antisymm hle1 hge1, diracSignedMeasure_apply_of_mem hU_meas hx_mem]
      · have hfn_zero : ∀ n, μ (f n) = 0 := fun n ↦ by
          have hs0 : s (f n) = 0 := by
            rw [(ih n).2, diracSignedMeasure_apply_of_notMem (hf_meas n)
              (fun h ↦ hx_mem (mem_iUnion.mpr ⟨n, h⟩))]
          rw [toMeasureOfNonneg_apply hs_prob.1 (hf_meas n), hs0, ENNReal.ofReal_zero]
        have hμU_zero : μ (⋃ n, f n) = 0 :=
          nonpos_iff_eq_zero.mp ((measure_iUnion_le f).trans_eq (by simp [hfn_zero]))
        have hsU_zero : s (⋃ n, f n) = 0 := by
          rw [← toMeasureOfNonneg_real_apply hs_prob.1 hU_meas, measureReal_def, hμU_zero,
            ENNReal.toReal_zero]
        rw [hsU_zero, diracSignedMeasure_apply_of_notMem hU_meas hx_mem]
  exact hagree.2.symm

/-- On any second-countable topological space equipped with its Borel $\sigma$-algebra, the extreme
points of the probability simplex are precisely the point measures: $\mathrm{ext}(P) = P_1$. -/
theorem extremePoints_probSimplex_eq_pointMeasures_of_secondCountable
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    (probSimplex X).extremePoints ℝ = pointMeasures X :=
  extremePoints_probSimplex_eq_pointMeasures_of_countablyGenerated
    (MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := X))

/-- The extreme points of `probSimplex X` coincide with `pointMeasures X` if and only if every
two-valued probability measure on $X$ is a point measure. -/
theorem extremePoints_probSimplex_eq_pointMeasures_iff {X : Type*} [MeasurableSpace X] :
    (probSimplex X).extremePoints ℝ = pointMeasures X ↔
      ∀ s : SignedMeasure X, IsTwoValuedSignedProb s → s ∈ pointMeasures X := by
  refine ⟨fun h s hs ↦ h ▸ (mem_extremePoints_probSimplex_iff_twoValued.mpr hs),
    fun h ↦ Subset.antisymm (fun s hs ↦ h s (mem_extremePoints_probSimplex_iff_twoValued.mp hs))
      pointMeasures_subset_extremePoints_probSimplex⟩

/-- On any separable metric space equipped with its Borel $\sigma$-algebra, the extreme points of
the probability simplex are precisely the point measures: $\mathrm{ext}(P) = P_1$. -/
theorem extremePoints_probSimplex_eq_pointMeasures_of_separable_metric
    {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    (probSimplex X).extremePoints ℝ = pointMeasures X :=
  extremePoints_probSimplex_eq_pointMeasures_of_secondCountable

/-- The co-countable topology on $\mathbb{R}$, whose proper closed subsets are at most countable
(open sets are $\emptyset$ or have countable complement). -/
@[instance_reducible] def cocountableTopologicalSpace : TopologicalSpace ℝ where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hUc
    · exact Or.inl (Set.empty_inter V)
    · rcases hV with rfl | hVc
      · exact Or.inl (Set.inter_empty U)
      · exact Or.inr (by rw [Set.compl_inter]; exact hUc.union hVc)
  isOpen_sUnion S hS := by
    by_cases hall : ∀ U ∈ S, U = ∅
    · exact Or.inl (Set.sUnion_eq_empty.mpr hall)
    · push Not at hall
      obtain ⟨U₀, hU₀S, hU₀_ne⟩ := hall
      exact Or.inr (((hS U₀ hU₀S).resolve_left (Set.nonempty_iff_ne_empty.mp hU₀_ne)).mono
        (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hU₀S)))

/-- The Borel $\sigma$-algebra of `cocountableTopologicalSpace` on $\mathbb{R}$ coincides with
`cocountableMeasurableSpace`, making `cocountableSignedMeasure` a Borel probability measure for
this topology. -/
theorem borel_cocountableTopologicalSpace :
    @borel ℝ cocountableTopologicalSpace = cocountableMeasurableSpace := by
  apply le_antisymm
  · rw [borel, MeasurableSpace.generateFrom_le_iff]
    rintro U (rfl | hUc)
    · exact Or.inl Set.countable_empty
    · exact Or.inr hUc
  · intro A hA
    rw [borel]
    rcases hA with hcnt | hccnt
    · exact @MeasurableSet.of_compl ℝ A _
        (MeasurableSpace.measurableSet_generateFrom (Or.inr (by simpa using hcnt)))
    · exact MeasurableSpace.measurableSet_generateFrom (Or.inr hccnt)

/-- The co-countable topology on $\mathbb{R}$ is not Hausdorff (`T2Space`). -/
theorem not_t2Space_cocountableTopologicalSpace :
    ¬ @T2Space ℝ cocountableTopologicalSpace := by
  intro hT2
  obtain ⟨U, V, hU, hV, h0U, h1V, hUV⟩ :=
    @T2Space.t2 ℝ cocountableTopologicalSpace hT2 0 1 zero_ne_one
  have hUc : Uᶜ.Countable := hU.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0U⟩)
  have hVc : Vᶜ.Countable := hV.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, h1V⟩)
  have huniv : (Set.univ : Set ℝ) = Uᶜ ∪ Vᶜ := by
    rw [← Set.compl_inter, hUV.inter_eq, Set.compl_empty]
  exact not_countable_univ (huniv ▸ hUc.union hVc)

end TwoValuedVsPointMeasures

/-! ### Section 4: Increasing-Net Supremum Face Criterion -/

section NetSupremumFace

/-- A pair $((A_i)_{i \in I}, A)$ consisting of an increasing net of measurable sets in $X$ indexed
by a nonempty directed preorder $I$ together with a measurable upper bound $A \supseteq A_i$. -/
structure IncreasingNetPair (X : Type u) [MeasurableSpace X] : Type (u + 1) where
  /-- Index type of the net. -/
  {I : Type u}
  /-- Preorder structure on the index type `I`. -/
  [instPreorder : Preorder I]
  /-- Upward directedness of the index type `I`. -/
  [instDirected : IsDirectedOrder I]
  /-- Nonemptiness of the index type `I`. -/
  [instNonempty : Nonempty I]
  /-- The net $(A_i)_{i \in I}$ of subsets of `X`. -/
  seq : I → Set X
  /-- The upper-bound subset $A \subseteq X$. -/
  upper : Set X
  /-- Every set $A_i$ in the net is measurable. -/
  measurable_seq : ∀ i, MeasurableSet (seq i)
  /-- The upper bound $A$ is measurable. -/
  measurable_upper : MeasurableSet upper
  /-- Monotonicity $i \le j \implies A_i \subseteq A_j$ of the net. -/
  monotone_seq : Monotone seq
  /-- Inclusion $A_i \subseteq A$ for every $i \in I$. -/
  seq_subset_upper : ∀ i, seq i ⊆ upper

attribute [instance] IncreasingNetPair.instPreorder IncreasingNetPair.instDirected
  IncreasingNetPair.instNonempty

private lemma csSup_range_linear_comb_of_directed {I : Type u} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] {f g : I → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hbf : BddAbove (Set.range f)) (hbg : BddAbove (Set.range g))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sSup (Set.range fun i ↦ a * f i + b * g i) =
      a * sSup (Set.range f) + b * sSup (Set.range g) := by
  have hcomb_le : ∀ i : I,
      a * f i + b * g i ≤ a * sSup (Set.range f) + b * sSup (Set.range g) := fun i ↦
    add_le_add (mul_le_mul_of_nonneg_left (le_csSup hbf (mem_range_self i)) ha)
      (mul_le_mul_of_nonneg_left (le_csSup hbg (mem_range_self i)) hb)
  have hb_comb : BddAbove (Set.range fun i ↦ a * f i + b * g i) :=
    ⟨a * sSup (Set.range f) + b * sSup (Set.range g), by rintro _ ⟨i, rfl⟩; exact hcomb_le i⟩
  refine le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact hcomb_le i))
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hden : 0 < a + b + 1 := by positivity
  let δ : ℝ := ε / (a + b + 1)
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨_, ⟨i₁, rfl⟩, hi₁⟩ :=
    exists_lt_of_lt_csSup (range_nonempty f) (sub_lt_self (sSup (Set.range f)) hδ)
  obtain ⟨_, ⟨i₂, rfl⟩, hi₂⟩ :=
    exists_lt_of_lt_csSup (range_nonempty g) (sub_lt_self (sSup (Set.range g)) hδ)
  obtain ⟨k, hi₁k, hi₂k⟩ := exists_ge_ge i₁ i₂
  have hfk : sSup (Set.range f) - δ ≤ f k := hi₁.le.trans (hf hi₁k)
  have hgk : sSup (Set.range g) - δ ≤ g k := hi₂.le.trans (hg hi₂k)
  have hk_le : a * f k + b * g k ≤ sSup (Set.range fun i ↦ a * f i + b * g i) :=
    le_csSup hb_comb (mem_range_self k)
  have hδ_lt : (a + b) * δ < ε := by
    dsimp only [δ]; rw [← mul_div_assoc, div_lt_iff₀ hden]; linarith
  nlinarith

/-- Subset of `probSimplex X` consisting of all probability measures $s \in P$ satisfying
$s(A) = \sup_{i \in I} s(A_i)$ for every pair $((A_i)_{i \in I}, A) \in \mathcal{N}$. -/
@[expose] def netSupremumFace {X : Type u} [MeasurableSpace X] (N : Set (IncreasingNetPair X)) :
    Set (SignedMeasure X) :=
  {s ∈ probSimplex X | ∀ p ∈ N, s p.upper = sSup (Set.range fun i ↦ s (p.seq i))}

theorem netSupremumFace_def {X : Type u} [MeasurableSpace X] (N : Set (IncreasingNetPair X)) :
    netSupremumFace N =
      {s ∈ probSimplex X | ∀ p ∈ N, s p.upper = sSup (Set.range fun i ↦ s (p.seq i))} := rfl

@[simp, grind =] theorem mem_netSupremumFace_iff {X : Type u} [MeasurableSpace X]
    {N : Set (IncreasingNetPair X)} {s : SignedMeasure X} :
    s ∈ netSupremumFace N ↔
      s ∈ probSimplex X ∧ ∀ p ∈ N, s p.upper = sSup (Set.range fun i ↦ s (p.seq i)) := Iff.rfl

theorem netSupremumFace_subset_probSimplex {X : Type u} [MeasurableSpace X]
    (N : Set (IncreasingNetPair X)) : netSupremumFace N ⊆ probSimplex X := fun _ hs ↦ hs.1

/-- **Increasing-Net Face Criterion**: for any family $\mathcal{N}$ of increasing measurable net
pairs on $X$, `netSupremumFace N` is a convex face of `probSimplex X`. -/
theorem isConvexFace_probSimplex_netSupremumFace {X : Type u} [MeasurableSpace X]
    (N : Set (IncreasingNetPair X)) :
    Set.IsConvexFace (probSimplex X) (netSupremumFace N) := by
  have hmono_net : ∀ {s : SignedMeasure X}, 0 ≤ s → ∀ p : IncreasingNetPair X,
      Monotone (fun i ↦ s (p.seq i)) := fun hs p i j hij ↦
    apply_mono_of_nonneg hs (p.measurable_seq i) (p.measurable_seq j) (p.monotone_seq hij)
  have hbdd_net : ∀ {s : SignedMeasure X}, 0 ≤ s → ∀ p : IncreasingNetPair X,
      BddAbove (Set.range fun i ↦ s (p.seq i)) := fun {s} hs p ↦ ⟨s p.upper, by
    rintro _ ⟨i, rfl⟩
    exact apply_mono_of_nonneg hs (p.measurable_seq i) p.measurable_upper (p.seq_subset_upper i)⟩
  have hsup_le : ∀ {s : SignedMeasure X}, 0 ≤ s → ∀ p : IncreasingNetPair X,
      sSup (Set.range fun i ↦ s (p.seq i)) ≤ s p.upper := fun hs p ↦ csSup_le (range_nonempty _) (by
    rintro _ ⟨i, rfl⟩
    exact apply_mono_of_nonneg hs (p.measurable_seq i) p.measurable_upper (p.seq_subset_upper i))
  rw [Set.isConvexFace_iff]
  refine ⟨?_, netSupremumFace_subset_probSimplex N, ?_⟩
  · intro η hη ξ hξ a b ha hb hab
    refine ⟨convex_probSimplex hη.1 hξ.1 ha hb hab, fun p hp ↦ ?_⟩
    have hcomb_fun : (fun i ↦ (a • η + b • ξ) (p.seq i)) =
        fun i ↦ a * η (p.seq i) + b * ξ (p.seq i) := by
      ext i; simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hcomb_fun, csSup_range_linear_comb_of_directed (hmono_net hη.1.1 p) (hmono_net hξ.1.1 p)
      (hbdd_net hη.1.1 p) (hbdd_net hξ.1.1 p) ha hb, ← hη.2 p hp, ← hξ.2 p hp]
    simp only [add_apply, smul_apply, smul_eq_mul]
  · intro η hη ξ hξ μ hμ ⟨a, b, ha, hb, hab, hcomb⟩
    refine ⟨hη, fun p hp ↦ ?_⟩
    have hcomb_upper : a * η p.upper + b * ξ p.upper = μ p.upper := by
      simpa only [add_apply, smul_apply, smul_eq_mul] using congr_arg (fun m ↦ m p.upper) hcomb
    have hcomb_fun : (fun i ↦ μ (p.seq i)) = fun i ↦ a * η (p.seq i) + b * ξ (p.seq i) := by
      ext i; simpa only [add_apply, smul_apply, smul_eq_mul] using
        (congr_arg (fun m ↦ m (p.seq i)) hcomb).symm
    have hμ_sup : μ p.upper = a * sSup (Set.range fun i ↦ η (p.seq i)) +
        b * sSup (Set.range fun i ↦ ξ (p.seq i)) := by
      rw [hμ.2 p hp, hcomb_fun]
      exact csSup_range_linear_comb_of_directed (hmono_net hη.1 p) (hmono_net hξ.1 p)
        (hbdd_net hη.1 p) (hbdd_net hξ.1 p) ha.le hb.le
    nlinarith [hsup_le hη.1 p, hsup_le hξ.1 p]

end NetSupremumFace

/-! ### Section 5: Radon and $\tau$-Smooth Borel Probability Measures and Topsøe's Theorem -/

section RadonAndTauSmooth

/-- The set $R$ of *Radon* (inner regular on compact sets) probability measures on $X$. -/
@[expose] def radonProbSet (X : Type u) [TopologicalSpace X] [MeasurableSpace X] :
    Set (SignedMeasure X) :=
  {s ∈ probSimplex X | ∀ hs : 0 ≤ s, (toMeasureOfNonneg s hs).InnerRegular}

theorem radonProbSet_def (X : Type u) [TopologicalSpace X] [MeasurableSpace X] :
    radonProbSet X =
      {s ∈ probSimplex X | ∀ hs : 0 ≤ s, (toMeasureOfNonneg s hs).InnerRegular} := rfl

@[simp, grind =] theorem mem_radonProbSet_iff {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    {s : SignedMeasure X} :
    s ∈ radonProbSet X ↔
      s ∈ probSimplex X ∧ ∀ hs : 0 ≤ s, (toMeasureOfNonneg s hs).InnerRegular := Iff.rfl

theorem radonProbSet_subset_probSimplex {X : Type u} [TopologicalSpace X] [MeasurableSpace X] :
    radonProbSet X ⊆ probSimplex X := fun _ hs ↦ hs.1

/-- Every point measure is inner regular on compact sets: $P_1 \subseteq R$. -/
theorem pointMeasures_subset_radonProbSet {X : Type u} [TopologicalSpace X] [MeasurableSpace X] :
    pointMeasures X ⊆ radonProbSet X := by
  rintro _ ⟨x, rfl⟩; refine ⟨diracSignedMeasure_mem_probSimplex x, fun hs ↦ ?_⟩
  rw [toMeasureOfNonneg_diracSignedMeasure x hs]; refine ⟨fun A hA r hr ↦ ?_⟩
  have hxA : x ∈ A := by
    by_contra hxnot
    rw [Measure.dirac_apply' x hA, Set.indicator_of_notMem hxnot] at hr; exact not_lt_zero hr
  rw [Measure.dirac_apply_of_mem hxA] at hr
  exact ⟨{x}, singleton_subset_iff.mpr hxA, isCompact_singleton,
    by rwa [Measure.dirac_apply_of_mem (mem_singleton x)]⟩

/-- On a Hausdorff Borel space, $s \in R$ if and only if $s \in P$ and every Borel set $A$ satisfies
$s(A) = \sup \{s(K) \mid K \subseteq A,\ K \text{ compact}\}$. -/
theorem mem_radonProbSet_iff_sSup_isCompact {X : Type u} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {s : SignedMeasure X} :
    s ∈ radonProbSet X ↔ s ∈ probSimplex X ∧
      ∀ A, MeasurableSet A →
        s A = sSup (Set.range fun K : {K : Set X // K ⊆ A ∧ IsCompact K} ↦ s K.1) := by
  refine ⟨fun ⟨hs_prob, hIR_all⟩ ↦ ⟨hs_prob, fun A hA ↦ ?_⟩, fun ⟨hs_prob, hsup⟩ ↦ ⟨hs_prob, ?_⟩⟩
  · have hIR := hIR_all hs_prob.1
    let ℐ := {K : Set X // K ⊆ A ∧ IsCompact K}
    have h0_mem : (0 : ℝ) ∈ Set.range (fun K : ℐ ↦ s K.1) :=
      ⟨⟨∅, empty_subset A, isCompact_empty⟩, s.empty⟩
    have hle_sA : ∀ K : ℐ, s K.1 ≤ s A := fun K ↦
      apply_mono_of_nonneg hs_prob.1 K.2.2.isClosed.measurableSet hA K.2.1
    have hbdd : BddAbove (Set.range fun K : ℐ ↦ s K.1) :=
      ⟨s A, by rintro _ ⟨K, rfl⟩; exact hle_sA K⟩
    refine le_antisymm (le_of_forall_lt fun r hr ↦ ?_)
      (csSup_le ⟨0, h0_mem⟩ (by rintro _ ⟨K, rfl⟩; exact hle_sA K))
    rcases lt_or_ge r 0 with hr_neg | hr_nn
    · exact lt_of_lt_of_le hr_neg (le_csSup hbdd h0_mem)
    · let μ := toMeasureOfNonneg s hs_prob.1
      have hr_μ : ENNReal.ofReal r < μ A := by
        rw [toMeasureOfNonneg_apply hs_prob.1 hA]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hr_nn hr)).mpr hr
      obtain ⟨K, hKA, hKc, hrK⟩ := hIR.innerRegular hA (ENNReal.ofReal r) hr_μ
      rw [toMeasureOfNonneg_apply hs_prob.1 hKc.isClosed.measurableSet] at hrK
      have hsK_pos : 0 < s K := by
        by_contra hle0; rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle0)] at hrK
        exact not_lt_zero hrK
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hsK_pos).mp hrK)
        (le_csSup hbdd (mem_range_self (⟨K, hKA, hKc⟩ : ℐ)))
  · intro hs; let μ := toMeasureOfNonneg s hs; refine ⟨fun A hA r hr ↦ ?_⟩
    have hr_top : r ≠ ⊤ := ne_top_of_lt hr
    have hr_real : r.toReal < s A := by
      rw [← toMeasureOfNonneg_real_apply hs hA, measureReal_def]
      exact (ENNReal.toReal_lt_toReal hr_top (measure_ne_top μ A)).mpr hr
    let ℐ := {K : Set X // K ⊆ A ∧ IsCompact K}
    have hne : (Set.range fun K : ℐ ↦ s K.1).Nonempty :=
      ⟨0, ⟨∅, empty_subset A, isCompact_empty⟩, s.empty⟩
    rw [hsup A hA] at hr_real
    obtain ⟨_, ⟨K, rfl⟩, hrK⟩ := exists_lt_of_lt_csSup hne hr_real
    refine ⟨K.1, K.2.1, K.2.2, ?_⟩
    rw [toMeasureOfNonneg_apply hs K.2.2.isClosed.measurableSet]
    exact (ENNReal.toReal_lt_toReal hr_top ENNReal.ofReal_ne_top).mp
      (by rwa [ENNReal.toReal_ofReal (apply_nonneg_of_nonneg hs K.1)])

/-- The set $P_\tau$ of *$\tau$-smooth* probability measures on $X$: probability measures $s \in P$
satisfying $s(\bigcup_{i \in I} U_i) = \sup_{i \in I} s(U_i)$ for every nonempty increasing net of
open sets $(U_i)_{i \in I}$. -/
@[expose] def tauSmoothProbSet (X : Type u) [TopologicalSpace X] [MeasurableSpace X] :
    Set (SignedMeasure X) :=
  {s ∈ probSimplex X |
    ∀ (I : Type u) [Preorder I] [IsDirectedOrder I] [Nonempty I] (U : I → Set X),
      (∀ i, IsOpen (U i)) → Monotone U → s (⋃ i, U i) = sSup (Set.range fun i ↦ s (U i))}

theorem tauSmoothProbSet_def (X : Type u) [TopologicalSpace X] [MeasurableSpace X] :
    tauSmoothProbSet X = {s ∈ probSimplex X |
      ∀ (I : Type u) [Preorder I] [IsDirectedOrder I] [Nonempty I] (U : I → Set X),
        (∀ i, IsOpen (U i)) → Monotone U → s (⋃ i, U i) = sSup (Set.range fun i ↦ s (U i))} := rfl

@[simp, grind =] theorem mem_tauSmoothProbSet_iff {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] {s : SignedMeasure X} :
    s ∈ tauSmoothProbSet X ↔ s ∈ probSimplex X ∧
      ∀ (I : Type u) [Preorder I] [IsDirectedOrder I] [Nonempty I] (U : I → Set X),
        (∀ i, IsOpen (U i)) → Monotone U → s (⋃ i, U i) = sSup (Set.range fun i ↦ s (U i)) :=
  Iff.rfl

theorem tauSmoothProbSet_subset_probSimplex {X : Type u} [TopologicalSpace X] [MeasurableSpace X] :
    tauSmoothProbSet X ⊆ probSimplex X := fun _ hs ↦ hs.1

/-- `Measure`-level `⨆` characterization of `tauSmoothProbSet X` over arbitrary (possibly empty)
increasing directed families of open sets. -/
theorem mem_tauSmoothProbSet_iff_iSup_toMeasureOfNonneg {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : SignedMeasure X} :
    s ∈ tauSmoothProbSet X ↔ ∃ hs : s ∈ probSimplex X,
      ∀ (I : Type u) [Preorder I] [IsDirectedOrder I] (U : I → Set X),
        (∀ i, IsOpen (U i)) → Monotone U →
          toMeasureOfNonneg s hs.1 (⋃ i, U i) = ⨆ i, toMeasureOfNonneg s hs.1 (U i) := by
  refine ⟨fun ⟨hs_prob, htau⟩ ↦ ⟨hs_prob, fun I _ _ U hU hmono ↦ ?_⟩,
    fun ⟨hs_prob, hiSup⟩ ↦ ⟨hs_prob, fun I _ _ _ U hU hmono ↦ ?_⟩⟩
  · rcases isEmpty_or_nonempty I with _ | _
    · simp
    · let μ := toMeasureOfNonneg s hs_prob.1
      have hU_meas : ∀ i, MeasurableSet (U i) := fun i ↦ (hU i).measurableSet
      have hW_meas : MeasurableSet (⋃ i, U i) := (isOpen_iUnion hU).measurableSet
      refine le_antisymm ?_ (iSup_le fun i ↦ measure_mono (subset_iUnion U i))
      rw [show μ (⋃ i, U i) = ENNReal.ofReal (s (⋃ i, U i)) from
        toMeasureOfNonneg_apply hs_prob.1 hW_meas, htau I U hU hmono]
      refine (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top (measure_ne_top μ (⋃ i, U i))
        (iSup_le fun i ↦ measure_mono (subset_iUnion U i)))).mpr (csSup_le (range_nonempty _) ?_)
      rintro _ ⟨i, rfl⟩; dsimp only
      rw [← toMeasureOfNonneg_real_apply hs_prob.1 (hU_meas i), measureReal_def]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top μ (⋃ i, U i))
        (iSup_le fun j ↦ measure_mono (subset_iUnion U j))) (le_iSup (fun j ↦ μ (U j)) i)
  · let μ := toMeasureOfNonneg s hs_prob.1
    have hU_meas : ∀ i, MeasurableSet (U i) := fun i ↦ (hU i).measurableSet
    have hW_meas : MeasurableSet (⋃ i, U i) := (isOpen_iUnion hU).measurableSet
    have hbdd : BddAbove (Set.range fun i ↦ s (U i)) := ⟨s (⋃ i, U i), by
      rintro _ ⟨i, rfl⟩
      exact apply_mono_of_nonneg hs_prob.1 (hU_meas i) hW_meas (subset_iUnion U i)⟩
    refine le_antisymm ?_ (csSup_le (range_nonempty _) (by
      rintro _ ⟨i, rfl⟩
      exact apply_mono_of_nonneg hs_prob.1 (hU_meas i) hW_meas (subset_iUnion U i)))
    have hμ_le : μ (⋃ i, U i) ≤ ENNReal.ofReal (sSup (Set.range fun i ↦ s (U i))) := by
      rw [hiSup I U hU hmono]; refine iSup_le fun i ↦ ?_
      rw [toMeasureOfNonneg_apply hs_prob.1 (hU_meas i)]
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd (mem_range_self i))
    rw [toMeasureOfNonneg_apply hs_prob.1 hW_meas] at hμ_le
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact (ENNReal.ofReal_le_ofReal_iff
      ((apply_nonneg_of_nonneg hs_prob.1 (U i₀)).trans (le_csSup hbdd (mem_range_self i₀)))).mp
      hμ_le

/-- The set $P_\tau$ of $\tau$-smooth probability measures is a convex face of `probSimplex X`. -/
theorem isConvexFace_probSimplex_tauSmoothProbSet {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    Set.IsConvexFace (probSimplex X) (tauSmoothProbSet X) := by
  let N : Set (IncreasingNetPair X) :=
    {p : IncreasingNetPair X | (∀ i, IsOpen (p.seq i)) ∧ p.upper = ⋃ i, p.seq i}
  have heq : tauSmoothProbSet X = netSupremumFace N := by
    ext s; simp only [mem_tauSmoothProbSet_iff, mem_netSupremumFace_iff]
    refine and_congr_right fun _ ↦ ⟨fun h p ⟨hopen, hup⟩ ↦ hup ▸ h p.I p.seq hopen p.monotone_seq,
      fun h I _ _ _ U hU hmono ↦ h
        { I := I, seq := U, upper := ⋃ i, U i, measurable_seq := fun i ↦ (hU i).measurableSet
          measurable_upper := (isOpen_iUnion hU).measurableSet, monotone_seq := hmono
          seq_subset_upper := subset_iUnion U } ⟨hU, rfl⟩⟩
  exact heq ▸ isConvexFace_probSimplex_netSupremumFace N

/-- $P_\tau$ is a Choquet simplex. -/
theorem isChoquetSimplex_tauSmoothProbSet {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] : IsChoquetSimplex (tauSmoothProbSet X) :=
  isChoquetSimplex_probSimplex.of_isConvexFace isConvexFace_probSimplex_tauSmoothProbSet

/-- $P_\tau$ is linearly compact. -/
theorem isLinearlyCompact_tauSmoothProbSet {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] : IsLinearlyCompact (tauSmoothProbSet X) :=
  isChoquetSimplex_tauSmoothProbSet.isLinearlyCompact

/-- $P_\tau$ is $k$-neighborly for every $k \in \mathbb{N}$. -/
theorem isNeighborly_tauSmoothProbSet {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (k : ℕ) : IsNeighborly k (tauSmoothProbSet X) :=
  isChoquetSimplex_tauSmoothProbSet.isNeighborly k

/-- The set $R$ of Radon probability measures on a Hausdorff Borel space is a convex face of
`probSimplex X`. -/
theorem isConvexFace_probSimplex_radonProbSet {X : Type u} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] :
    Set.IsConvexFace (probSimplex X) (radonProbSet X) := by
  let mkPair : {A : Set X // MeasurableSet A} → IncreasingNetPair X := fun A ↦
    let ℐ : Type u := {K : Set X // K ⊆ A.1 ∧ IsCompact K}
    have hDir : IsDirectedOrder ℐ :=
      ⟨fun K₁ K₂ ↦ ⟨⟨K₁.1 ∪ K₂.1, union_subset K₁.2.1 K₂.2.1, K₁.2.2.union K₂.2.2⟩,
        subset_union_left, subset_union_right⟩⟩
    have hNe : Nonempty ℐ := ⟨⟨∅, empty_subset A.1, isCompact_empty⟩⟩
    { I := ℐ, instDirected := hDir, instNonempty := hNe, seq := Subtype.val, upper := A.1
      measurable_seq := fun K ↦ K.2.2.isClosed.measurableSet
      measurable_upper := A.2, monotone_seq := fun _ _ h ↦ h, seq_subset_upper := fun K ↦ K.2.1 }
  have heq : radonProbSet X = netSupremumFace (Set.range mkPair) := by
    ext s; rw [mem_radonProbSet_iff_sSup_isCompact, mem_netSupremumFace_iff]
    refine and_congr_right fun _ ↦ ⟨?_, fun h A hA ↦ h (mkPair ⟨A, hA⟩) ⟨⟨A, hA⟩, rfl⟩⟩
    rintro h _ ⟨⟨A, hA⟩, rfl⟩; exact h A hA
  exact heq ▸ isConvexFace_probSimplex_netSupremumFace (Set.range mkPair)

/-- $R$ is a Choquet simplex on any Hausdorff Borel space. -/
theorem isChoquetSimplex_radonProbSet {X : Type u} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] : IsChoquetSimplex (radonProbSet X) :=
  isChoquetSimplex_probSimplex.of_isConvexFace isConvexFace_probSimplex_radonProbSet

/-- $R$ is linearly compact on any Hausdorff Borel space. -/
theorem isLinearlyCompact_radonProbSet {X : Type u} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] : IsLinearlyCompact (radonProbSet X) :=
  isChoquetSimplex_radonProbSet.isLinearlyCompact

/-- $R$ is $k$-neighborly for every $k \in \mathbb{N}$ on any Hausdorff Borel space. -/
theorem isNeighborly_radonProbSet {X : Type u} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) : IsNeighborly k (radonProbSet X) :=
  isChoquetSimplex_radonProbSet.isNeighborly k

/-- Every Radon probability measure is $\tau$-smooth: $R \subseteq P_\tau$. -/
theorem radonProbSet_subset_tauSmoothProbSet {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    radonProbSet X ⊆ tauSmoothProbSet X := by
  intro s ⟨hs_prob, hIR_all⟩; have hIR := hIR_all hs_prob.1
  rw [mem_tauSmoothProbSet_iff_iSup_toMeasureOfNonneg]
  refine ⟨hs_prob, fun I _ _ U hU hmono ↦ ?_⟩
  rcases isEmpty_or_nonempty I with _ | hNe
  · simp
  · have hfin_dir : ∀ F : Finset I, ∃ i₀ : I, ∀ i ∈ F, i ≤ i₀ := fun F ↦ by
      classical
      induction F using Finset.induction_on with
      | empty => obtain ⟨i₀⟩ := hNe; exact ⟨i₀, by simp⟩
      | insert a G _ ih =>
        obtain ⟨i₁, hi₁⟩ := ih; obtain ⟨i₀, hai₀, hi₁i₀⟩ := exists_ge_ge a i₁
        exact ⟨i₀, fun b hb ↦ (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ hai₀)
          fun hbG ↦ (hi₁ b hbG).trans hi₁i₀⟩
    let μ := toMeasureOfNonneg s hs_prob.1
    refine le_antisymm (le_of_forall_lt fun r hr ↦ ?_)
      (iSup_le fun i ↦ measure_mono (subset_iUnion U i))
    obtain ⟨K, hKU, hKc, hrK⟩ := hIR.innerRegular (isOpen_iUnion hU).measurableSet r hr
    obtain ⟨F, hKF⟩ := hKc.elim_finite_subcover U hU hKU
    obtain ⟨i₀, hi₀⟩ := hfin_dir F
    have hKUi₀ : K ⊆ U i₀ := hKF.trans (iUnion₂_subset fun i hi ↦ hmono (hi₀ i hi))
    exact lt_of_lt_of_le hrK ((measure_mono hKUi₀).trans (le_iSup (fun j ↦ μ (U j)) i₀))

/-- Inclusion $P_1 \subseteq P_\tau$. -/
theorem pointMeasures_subset_tauSmoothProbSet {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] : pointMeasures X ⊆ tauSmoothProbSet X :=
  pointMeasures_subset_radonProbSet.trans radonProbSet_subset_tauSmoothProbSet

/-- On any Hausdorff Borel space, $R$ is a convex face of $P_\tau$. -/
theorem isConvexFace_tauSmoothProbSet_radonProbSet {X : Type u} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] :
    Set.IsConvexFace (tauSmoothProbSet X) (radonProbSet X) := by
  rw [Set.isConvexFace_iff]
  exact ⟨isConvexFace_probSimplex_radonProbSet.convex, radonProbSet_subset_tauSmoothProbSet,
    fun _ hx₁ _ hx₂ _ hxR hxseg ↦ isConvexFace_probSimplex_radonProbSet.isExtreme.2
      (tauSmoothProbSet_subset_probSimplex hx₁) (tauSmoothProbSet_subset_probSimplex hx₂) hxR hxseg⟩

/-- **Topsøe's Theorem** for $\tau$-smooth probability measures: on any Hausdorff space where open
sets are measurable, the extreme points of $P_\tau$ are precisely the point measures $P_1$. -/
theorem extremePoints_tauSmoothProbSet_eq_pointMeasures {X : Type u} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    (tauSmoothProbSet X).extremePoints ℝ = pointMeasures X := by
  refine Subset.antisymm (fun s hs_ext ↦ ?_) (fun _ hs ↦ ⟨pointMeasures_subset_tauSmoothProbSet hs,
    fun _ hx₁ _ hx₂ hxseg ↦ (pointMeasures_subset_extremePoints_probSimplex hs).2
      (tauSmoothProbSet_subset_probSimplex hx₁) (tauSmoothProbSet_subset_probSimplex hx₂) hxseg⟩)
  have hs_extP : s ∈ (probSimplex X).extremePoints ℝ :=
    isConvexFace_probSimplex_tauSmoothProbSet.isExtreme.extremePoints_subset_extremePoints hs_ext
  obtain ⟨hs_prob, htwo⟩ := mem_extremePoints_probSimplex_iff_twoValued.mp hs_extP
  have htau := hs_ext.1.2
  let μ := toMeasureOfNonneg s hs_prob.1
  let ℐ : Type u := {U : Set X // IsOpen U ∧ s U = 0}
  have hNe : Nonempty ℐ := ⟨⟨∅, isOpen_empty, s.empty⟩⟩
  have hDir : IsDirectedOrder ℐ :=
    { directed := fun U₁ U₂ ↦ by
        have hU₁₂_open : IsOpen (U₁.1 ∪ U₂.1) := U₁.2.1.union U₂.2.1
        have hμ₁ : μ U₁.1 = 0 := by
          rw [toMeasureOfNonneg_apply hs_prob.1 U₁.2.1.measurableSet, U₁.2.2, ENNReal.ofReal_zero]
        have hμ₂ : μ U₂.1 = 0 := by
          rw [toMeasureOfNonneg_apply hs_prob.1 U₂.2.1.measurableSet, U₂.2.2, ENNReal.ofReal_zero]
        have hμ₁₂ : μ (U₁.1 ∪ U₂.1) = 0 :=
          nonpos_iff_eq_zero.mp ((measure_union_le U₁.1 U₂.1).trans_eq (by simp [hμ₁, hμ₂]))
        have hs₁₂ : s (U₁.1 ∪ U₂.1) = 0 := by
          rw [← toMeasureOfNonneg_real_apply hs_prob.1 hU₁₂_open.measurableSet, measureReal_def,
            hμ₁₂, ENNReal.toReal_zero]
        exact ⟨⟨U₁.1 ∪ U₂.1, hU₁₂_open, hs₁₂⟩, subset_union_left, subset_union_right⟩ }
  let W : Set X := ⋃ U : ℐ, U.1
  have hW_open : IsOpen W := isOpen_iUnion fun U ↦ U.2.1
  have hsW : s W = 0 := by
    have h := @htau ℐ _ hDir hNe Subtype.val (fun U ↦ U.2.1) (fun _ _ hle ↦ hle)
    have hrange : (Set.range fun U : ℐ ↦ s U.1) = {0} :=
      Subset.antisymm (by rintro _ ⟨U, rfl⟩; exact mem_singleton_iff.mpr U.2.2)
        (singleton_subset_iff.mpr ⟨⟨∅, isOpen_empty, s.empty⟩, s.empty⟩)
    rwa [hrange, csSup_singleton] at h
  let F : Set X := Wᶜ
  have hF_meas : MeasurableSet F := hW_open.measurableSet.compl
  have hsF : s F = 1 := by rw [s.of_compl hW_open.measurableSet, hs_prob.2, hsW, sub_zero]
  obtain ⟨x₀, hx₀F⟩ : F.Nonempty := by
    rcases F.eq_empty_or_nonempty with h_emp | h_ne
    · rw [h_emp, s.empty] at hsF; exact False.elim (zero_ne_one hsF)
    · exact h_ne
  have hF_eq : F = {x₀} := by
    refine Subset.antisymm (fun y hyF ↦ mem_singleton_iff.mpr ?_)
      (singleton_subset_iff.mpr hx₀F)
    by_contra hyx
    obtain ⟨Uy, Ux, hUy_open, hUx_open, hyUy, hxUx, hdisj⟩ := t2_separation hyx
    have hsUy1 : s Uy = 1 := (htwo Uy hUy_open.measurableSet).resolve_left
      fun h0 ↦ hyF (mem_iUnion.mpr ⟨⟨Uy, hUy_open, h0⟩, hyUy⟩)
    have hsUx1 : s Ux = 1 := (htwo Ux hUx_open.measurableSet).resolve_left
      fun h0 ↦ hx₀F (mem_iUnion.mpr ⟨⟨Ux, hUx_open, h0⟩, hxUx⟩)
    have hsum2 : s (Uy ∪ Ux) = 2 := by
      rw [s.of_union hdisj hUy_open.measurableSet hUx_open.measurableSet, hsUy1, hsUx1]; norm_num
    linarith [(apply_le_univ_of_nonneg hs_prob.1 (Uy ∪ Ux)).trans_eq hs_prob.2]
  refine ⟨x₀, ?_⟩; ext A hA
  have hsAW : s (A ∩ W) = 0 := le_antisymm
    ((apply_mono_of_nonneg hs_prob.1 (hA.inter hW_open.measurableSet)
      hW_open.measurableSet inter_subset_right).trans_eq hsW)
    (apply_nonneg_of_nonneg hs_prob.1 (A ∩ W))
  have hsA_split : s A = s (A ∩ F) := by
    calc
      s A = s ((A ∩ W) ∪ (A ∩ F)) := congr_arg s (Set.inter_union_compl A W).symm
      _ = s (A ∩ W) + s (A ∩ F) := s.of_union
        (disjoint_compl_right.mono inf_le_right inf_le_right)
        (hA.inter hW_open.measurableSet) (hA.inter hF_meas)
      _ = s (A ∩ F) := by rw [hsAW, zero_add]
  rw [hsA_split, hF_eq]
  by_cases hxA : x₀ ∈ A
  · rw [Set.inter_eq_right.mpr (singleton_subset_iff.mpr hxA), ← hF_eq, hsF,
      diracSignedMeasure_apply_of_mem hA hxA]
  · rw [inter_singleton_eq_empty.mpr hxA, s.empty, diracSignedMeasure_apply_of_notMem hA hxA]

/-- **Topsøe's Theorem** for Radon probability measures: on any Hausdorff Borel space, the extreme
points of $R$ are precisely the point measures $P_1$. -/
theorem extremePoints_radonProbSet_eq_pointMeasures {X : Type u} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] :
    (radonProbSet X).extremePoints ℝ = pointMeasures X :=
  Subset.antisymm
    (isConvexFace_tauSmoothProbSet_radonProbSet.isExtreme.extremePoints_subset_extremePoints
      |>.trans_eq extremePoints_tauSmoothProbSet_eq_pointMeasures)
    (fun _ hs ↦ ⟨pointMeasures_subset_radonProbSet hs,
      fun _ hx₁ _ hx₂ hxseg ↦ (pointMeasures_subset_extremePoints_probSimplex hs).2
        (radonProbSet_subset_probSimplex hx₁) (radonProbSet_subset_probSimplex hx₂) hxseg⟩)

/-- On any Polish space (second-countable completely pseudo-metrizable Borel space), every Borel
probability measure is Radon: $R = P$. -/
theorem radonProbSet_eq_probSimplex_of_polish {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] [IsCompletelyPseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    radonProbSet X = probSimplex X :=
  Subset.antisymm radonProbSet_subset_probSimplex fun _ hs ↦ ⟨hs, fun _ ↦ inferInstance⟩

/-- On any Polish space (second-countable completely pseudo-metrizable Borel space), every Borel
probability measure is $\tau$-smooth: $P_\tau = P$. -/
theorem tauSmoothProbSet_eq_probSimplex_of_polish {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] [IsCompletelyPseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    tauSmoothProbSet X = probSimplex X :=
  Subset.antisymm tauSmoothProbSet_subset_probSimplex
    (radonProbSet_eq_probSimplex_of_polish.symm.trans_subset radonProbSet_subset_tauSmoothProbSet)

end RadonAndTauSmooth

end Papers.arxiv_2606_21391
