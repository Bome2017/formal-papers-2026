

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daksh Pandey, "Metric preservation under
   approximate algebraic laws", arXiv:2610.24927, https://arxiv.org/abs/2610.24927. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2610_24927.AssociativityObstruction
public import Papers.arxiv_2610_24927.FreeRealization

import Mathlib.Topology.MetricSpace.Isometry
import TauCeti.Analysis.Normed.Module.Convex

/-!
# Exact Preservation and Distance Truncation for $\alpha$-Averaging

Formalization of Section 5 (`\label{sec:truncation}`) of Daksh Pandey, *Metric preservation under
approximate algebraic laws* (`arXiv:2610.24927v1`), in `namespace Papers.arxiv_2610_24927`,
connecting the general free complete metric realization theory (`FreeRealization.lean`) and the
associativity obstruction bounds (`AssociativityObstruction.lean`) with the Kuratowski embedding
into $\ell^\infty(X, \mathbb{R})$ and its closed convex hull.

## Main declarations

* `AvgLang`, `avgTerm`, `avgStructureOfOp`, `avgOp`, `avgSignature`, `avgIdemLaw`, `avgAssocLaw`,
  `avgPresentation`: binary algebraic language, weighted averaging signature, idempotence and
  $\alpha$-associativity quantitative laws, and presentation.
* `FreeAvg`, `freeAvgEta`, `isAdmissibleModel_avgPresentation_iff`,
  `mul_diam_le_assocDefect_le_of_admissible_avg`, `diam_le_div_of_admissible_avg`,
  `dist_freeAvgEta_le_min`: free complete $\alpha$-averaging realization, admissibility
  characterization, and upper distance-truncation bound.
* `TruncatedSpace`, `TruncatedSpace.diam_truncatedSpace_le`, `truncatedKuratowski`,
  `norm_truncatedKuratowski_sub`, `dist_truncatedKuratowski_eq`, `isometry_truncatedKuratowski`,
  `TruncatedKuratowskiHull`, `diam_truncatedKuratowskiHull_le`,
  `isAdmissibleModel_truncatedKuratowskiHull`, `isAdmissibleAssignment_truncatedKuratowskiToHull`:
  truncated metric $d_L$, Kuratowski isometry into $\ell^\infty(X, \mathbb{R})$, and closed convex
  hull witness algebra.
* `dist_freeAvgEta_eq_min`: exact generator-distance truncation theorem
  `dist (freeAvgEta ... x) (freeAvgEta ... y) = min (dist x y) (α / (a * b))`.
* `subsingleton_freeAvg_zero`, `nonempty_unique_freeAvg_zero`, `injective_freeAvgEta_of_pos`,
  `isometry_freeAvgEta_iff`: exact preservation thresholds for collapse, injectivity, and isometry.
* `exists_admissible_avg_preserving_iff`: exact error-budget threshold for simultaneous
  preservation of an arbitrary family of protected generator distances.
* `MidpointTwoPt`, `MidpointTwoPt.dist_freeAvgEta_midpointTwoPt`, and
  `unitInterval_truncation_witness`: two-point midpoint threshold benchmark and infinite
  diameter-one witness on `Set.Icc (0 : ℝ) 1`.

## Source correspondence

* `main.tex` (`arXiv:2610.24927v1`), Section 5
  (`\label{sec:truncation}`, in `namespace Papers.arxiv_2610_24927`):
  - `\label{eq:alpha-law}`, `\label{eq:truncation-upper}`: `AvgLang`, `avgSignature`, `avgIdemLaw`,
    `avgAssocLaw`, `avgPresentation`, `FreeAvg`, `freeAvgEta`,
    `isAdmissibleModel_avgPresentation_iff`, `diam_le_div_of_admissible_avg`,
    `dist_freeAvgEta_le_min`.
  - `\label{eq:truncated-metric}`–`\label{eq:convex-hull-diameter}`: `TruncatedSpace`,
    `TruncatedSpace.diam_truncatedSpace_le`, `truncatedKuratowski`, `norm_truncatedKuratowski_sub`,
    `dist_truncatedKuratowski_eq`, `isometry_truncatedKuratowski`, `TruncatedKuratowskiHull`,
    `diam_truncatedKuratowskiHull_le`, `isAdmissibleModel_truncatedKuratowskiHull`,
    `isAdmissibleAssignment_truncatedKuratowskiToHull`.
  - Theorem 5.1 (`\label{thm:distance-truncation}`, `\label{eq:exact-truncation}`):
    `dist_freeAvgEta_eq_min`.
  - Corollary 5.2 (`\label{cor:preservation-thresholds}`, `\label{eq:isometry-threshold}`):
    `subsingleton_freeAvg_zero`, `nonempty_unique_freeAvg_zero`, `injective_freeAvgEta_of_pos`,
    `isometry_freeAvgEta_iff`.
  - Corollary 5.3 (`\label{cor:optimal-protected-budget}`, `\label{eq:protected-alpha-threshold}`):
    `exists_admissible_avg_preserving_iff`.
  - Example 5.4 (`\label{ex:midpoint-threshold}`): `MidpointTwoPt`,
    `MidpointTwoPt.dist_freeAvgEta_midpointTwoPt`,
    `MidpointTwoPt.dist_freeAvgEta_midpointTwoPt_zero`,
    `MidpointTwoPt.dist_freeAvgEta_midpointTwoPt_one_twentieth`,
    `MidpointTwoPt.dist_freeAvgEta_midpointTwoPt_ge_one_fifth`.
-/

@[expose] public section

namespace Papers.arxiv_2610_24927

open Filter FirstOrder FirstOrder.Language Set
open scoped ENNReal

universe u

/-! ### Binary Averaging Language and Quantitative Specification -/

section AvgSpec

/-- First-order algebraic language with a single binary operation symbol. -/
def AvgLang : FirstOrder.Language.{0, 0} where
  Functions
    | 2 => Unit
    | _ => Empty
  Relations _ := Empty

/-- `AvgLang` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicAvgLang : AvgLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The unique binary operation symbol in `AvgLang`. -/
def avgFun : AvgLang.Functions 2 := Unit.unit

/-- Binary term application in `AvgLang`. -/
def avgTerm {V : Type*} (s t : AvgLang.Term V) : AvgLang.Term V :=
  Term.func (L := AvgLang) avgFun ![s, t]

/-- Definitional unfolding of `avgTerm`. -/
theorem avgTerm_def {V : Type*} (s t : AvgLang.Term V) :
    avgTerm s t = Term.func (L := AvgLang) avgFun ![s, t] := rfl

/-- Builds an `AvgLang.Structure` on `M` from a binary operation `m : M → M → M`. -/
@[instance_reducible]
def avgStructureOfOp {M : Type*} (m : M → M → M) : AvgLang.Structure M where
  funMap {n} := match n with
    | 2 => fun _ u ↦ m (u 0) (u 1)
    | 0 => Empty.elim
    | 1 => Empty.elim
    | _ + 3 => Empty.elim
  RelMap {_} := Empty.elim

/-- Extracts the binary operation from an `AvgLang.Structure M`. -/
def avgOp (M : Type*) [AvgLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := AvgLang) avgFun ![x, y]

/-- Definitional unfolding of `avgOp`. -/
theorem avgOp_def (M : Type*) [AvgLang.Structure M] (x y : M) :
    avgOp M x y = Structure.funMap (L := AvgLang) avgFun ![x, y] := rfl

@[simp, grind =]
theorem funMap_avgLang_two {M : Type*} [AvgLang.Structure M]
    (σ : AvgLang.Functions 2) (u : Fin 2 → M) :
    Structure.funMap (L := AvgLang) σ u = avgOp M (u 0) (u 1) := by
  cases σ
  rw [show u = ![u 0, u 1] from by ext i; fin_cases i <;> rfl]
  rfl

/-- Evaluating `avgOp` on `avgStructureOfOp m` recovers `m`. -/
theorem avgOp_avgStructureOfOp {M : Type*} (m : M → M → M) (x y : M) :
    @avgOp M (avgStructureOfOp m) x y = m x y := rfl

@[simp, grind =]
theorem realize_avgTerm {V M : Type*} [AvgLang.Structure M] (v : V → M)
    (s t : AvgLang.Term V) :
    (avgTerm s t).realize v = avgOp M (s.realize v) (t.realize v) := by
  rw [avgTerm_def, Term.realize_func, funMap_avgLang_two]
  rfl

/-- Weighted signature on `AvgLang` assigning weights `a` and `b` to the two inputs of the binary
averaging operation. -/
def avgSignature (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : WeightedSignature AvgLang where
  weight {n} := match n with
    | 2 => fun _ i ↦ ![a, b] i
    | 0 => Empty.elim
    | 1 => Empty.elim
    | _ + 3 => Empty.elim
  weight_nonneg {n} σ i := match n, σ with
    | 2, _ => by fin_cases i <;> simp [ha, hb]
    | 0, σ => Empty.elim σ
    | 1, σ => Empty.elim σ
    | _ + 3, σ => Empty.elim σ

/-- Definitional unfolding of `avgSignature`. -/
theorem avgSignature_def (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    avgSignature a b ha hb =
      { weight := fun {n} ↦ match n with
          | 2 => fun _ i ↦ ![a, b] i
          | 0 => Empty.elim
          | 1 => Empty.elim
          | _ + 3 => Empty.elim
        weight_nonneg := fun {n} σ i ↦ match n, σ with
          | 2, _ => by fin_cases i <;> simp [ha, hb]
          | 0, σ => Empty.elim σ
          | 1, σ => Empty.elim σ
          | _ + 3, σ => Empty.elim σ } := rfl

@[simp, grind =]
theorem avgSignature_weight_zero (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (σ : AvgLang.Functions 2) : (avgSignature a b ha hb).weight σ 0 = a := rfl

@[simp, grind =]
theorem avgSignature_weight_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (σ : AvgLang.Functions 2) : (avgSignature a b ha hb).weight σ 1 = b := rfl

/-- Exact idempotence law `m(x₀, x₀) ≈ x₀` with tolerance `0`. -/
def avgIdemLaw : QuantLaw AvgLang where
  arity := 1
  lhs := avgTerm (Term.var 0) (Term.var 0)
  rhs := Term.var 0
  tol := 0
  tol_nonneg := le_rfl

/-- Definitional unfolding of `avgIdemLaw`. -/
theorem avgIdemLaw_def :
    avgIdemLaw =
      { arity := 1
        lhs := avgTerm (Term.var 0) (Term.var 0)
        rhs := Term.var 0
        tol := 0
        tol_nonneg := le_rfl } := rfl

theorem avgIdemLaw_holdsIn_iff (M : Type*) [MetricSpace M] [AvgLang.Structure M] :
    avgIdemLaw.HoldsIn M ↔ ∀ x : M, avgOp M x x = x := by
  rw [QuantLaw.holdsIn_iff, avgIdemLaw_def]
  refine ⟨fun h x ↦ ?_, fun h u ↦ ?_⟩
  · have hx := h (fun _ : Fin 1 ↦ x)
    simp only [realize_avgTerm, Term.realize_var] at hx
    exact dist_le_zero.mp hx
  · simp only [realize_avgTerm, Term.realize_var, h (u 0), dist_self, le_refl]

/-- Approximate associativity law `m(m(x₀, x₁), x₂) ≈ m(x₀, m(x₁, x₂))` with tolerance `α ≥ 0`. -/
def avgAssocLaw (α : ℝ) (hα : 0 ≤ α) : QuantLaw AvgLang where
  arity := 3
  lhs := avgTerm (avgTerm (Term.var 0) (Term.var 1)) (Term.var 2)
  rhs := avgTerm (Term.var 0) (avgTerm (Term.var 1) (Term.var 2))
  tol := α
  tol_nonneg := hα

/-- Definitional unfolding of `avgAssocLaw`. -/
theorem avgAssocLaw_def (α : ℝ) (hα : 0 ≤ α) :
    avgAssocLaw α hα =
      { arity := 3
        lhs := avgTerm (avgTerm (Term.var 0) (Term.var 1)) (Term.var 2)
        rhs := avgTerm (Term.var 0) (avgTerm (Term.var 1) (Term.var 2))
        tol := α
        tol_nonneg := hα } := rfl

theorem avgAssocLaw_holdsIn_iff (M : Type*) [PseudoMetricSpace M] [AvgLang.Structure M]
    (α : ℝ) (hα : 0 ≤ α) :
    (avgAssocLaw α hα).HoldsIn M ↔
      ∀ x y z : M, dist (avgOp M (avgOp M x y) z) (avgOp M x (avgOp M y z)) ≤ α := by
  rw [QuantLaw.holdsIn_iff, avgAssocLaw_def]
  refine ⟨fun h x y z ↦ ?_, fun h u ↦ ?_⟩
  · have hxyz := h ![x, y, z]
    simp only [realize_avgTerm, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue] at hxyz
    exact hxyz
  · simp only [realize_avgTerm, Term.realize_var]
    exact h (u 0) (u 1) (u 2)

/-- Quantitative algebraic presentation for `(a, b)`-weighted averaging with exact idempotence and
`α`-approximate associativity over generator type `X`. -/
def avgPresentation (X : Type u) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (α : ℝ) (hα : 0 ≤ α) :
    QuantPresentation AvgLang X Bool Empty where
  sig := avgSignature a b ha hb
  laws
    | false => avgIdemLaw
    | true => avgAssocLaw α hα
  grounds := Empty.elim

@[simp]
theorem avgPresentation_sig (X : Type u) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (α : ℝ) (hα : 0 ≤ α) :
    (avgPresentation X a b ha hb α hα).sig = avgSignature a b ha hb := rfl

@[simp]
theorem avgPresentation_laws_false (X : Type u) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (α : ℝ) (hα : 0 ≤ α) :
    (avgPresentation X a b ha hb α hα).laws false = avgIdemLaw := rfl

@[simp]
theorem avgPresentation_laws_true (X : Type u) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (α : ℝ) (hα : 0 ≤ α) :
    (avgPresentation X a b ha hb α hα).laws true = avgAssocLaw α hα := rfl

@[simp]
theorem avgPresentation_grounds (X : Type u) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (α : ℝ) (hα : 0 ≤ α) (g : Empty) :
    (avgPresentation X a b ha hb α hα).grounds g = Empty.elim g := rfl

/-- Characterization of `IsWeightedAlgebra` for the averaging signature `avgSignature`. -/
@[simp, grind =]
theorem isWeightedAlgebra_avgSignature_iff {M : Type*} [PseudoMetricSpace M] [AvgLang.Structure M]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsWeightedAlgebra (avgSignature a b ha hb) M ↔
      ∀ x y x' y' : M,
        dist (avgOp M x y) (avgOp M x' y') ≤ a * dist x x' + b * dist y y' := by
  rw [isWeightedAlgebra_iff]
  refine ⟨fun h x y x' y' ↦ ?_, fun h {n} σ u v ↦ ?_⟩
  · have h2 := h (n := 2) avgFun ![x, y] ![x', y']
    simpa [Fin.sum_univ_two, funMap_avgLang_two] using h2
  · match n with
    | 2 =>
      simpa [Fin.sum_univ_two, funMap_avgLang_two] using h (u 0) (u 1) (v 0) (v 1)
    | 0 => exact Empty.elim σ
    | 1 => exact Empty.elim σ
    | _ + 3 => exact Empty.elim σ

/-- Characterization of admissible generator assignments for `avgPresentation` as nonexpansive
maps out of `X`. -/
theorem isAdmissibleAssignment_avgPresentation_iff (X : Type u) [PseudoMetricSpace X]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {α : ℝ} (hα : 0 ≤ α)
    {M : Type*} [PseudoMetricSpace M] [AvgLang.Structure M] (f : X → M) :
    (avgPresentation X a b ha hb α hα).IsAdmissibleAssignment f ↔
      ∀ x y : X, dist (f x) (f y) ≤ dist x y := by
  rw [QuantPresentation.isAdmissibleAssignment_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun g ↦ Empty.elim g⟩⟩

/-- Characterization of admissible models of `avgPresentation` in terms of `IsWeightedAvgOp` and
`assocDefect`. -/
theorem isAdmissibleModel_avgPresentation_iff (X : Type u) (M : Type*)
    [MetricSpace M] [AvgLang.Structure M] {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 ≤ α) :
    (avgPresentation X a b ha.le hb.le α hα).IsAdmissibleModel M ↔
      CompleteSpace M ∧ Nonempty M ∧ BoundedSpace M ∧ Metric.diam (Set.univ : Set M) ≤ 1 ∧
        IsWeightedAvgOp a b (avgOp M) ∧ assocDefect (avgOp M) ≤ α := by
  rw [QuantPresentation.isAdmissibleModel_iff, isAdmissibleRealization_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hComp, hNe, hBdd, hDiam, hAlg, hLaws⟩
    have hIdem : ∀ x : M, avgOp M x x = x :=
      (avgIdemLaw_holdsIn_iff M).mp (by simpa using hLaws false)
    have hLip : ∀ x y x' y' : M,
        dist (avgOp M x y) (avgOp M x' y') ≤ a * dist x x' + b * dist y y' :=
      (isWeightedAlgebra_avgSignature_iff ha.le hb.le).mp (by simpa using hAlg)
    have hAssoc : ∀ x y z : M,
        dist (avgOp M (avgOp M x y) z) (avgOp M x (avgOp M y z)) ≤ α :=
      (avgAssocLaw_holdsIn_iff M α hα).mp (by simpa using hLaws true)
    refine ⟨hComp, hNe, hBdd, hDiam, isWeightedAvgOp_iff.mpr ⟨ha, hb, hab, hIdem, hLip⟩, ?_⟩
    exact (assocDefect_le_iff (avgOp M)).mpr hAssoc
  · rintro ⟨hComp, hNe, hBdd, hDiam, hAvg, hAssoc⟩
    rw [isWeightedAvgOp_iff] at hAvg
    rcases hAvg with ⟨_, _, _, hIdem, hLip⟩
    refine ⟨hComp, hNe, hBdd, hDiam, ?_, ?_⟩
    · simpa using (isWeightedAlgebra_avgSignature_iff ha.le hb.le).mpr hLip
    · intro j
      cases j with
      | false => simpa using (avgIdemLaw_holdsIn_iff M).mpr hIdem
      | true =>
        simpa using (avgAssocLaw_holdsIn_iff M α hα).mpr
          ((assocDefect_le_iff (avgOp M)).mp hAssoc)

/-- Every admissible model `M` of `avgPresentation` satisfies
`a * b * Metric.diam (Set.univ : Set M) ≤ assocDefect (avgOp M) ≤ α`. -/
theorem mul_diam_le_assocDefect_le_of_admissible_avg {X : Type u} {M : Type*}
    [MetricSpace M] [AvgLang.Structure M] {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 ≤ α)
    (hM : (avgPresentation X a b ha.le hb.le α hα).IsAdmissibleModel M) :
    a * b * Metric.diam (Set.univ : Set M) ≤ assocDefect (avgOp M) ∧
      assocDefect (avgOp M) ≤ α := by
  rw [isAdmissibleModel_avgPresentation_iff X M ha hb hab hα] at hM
  rcases hM with ⟨_, _, hBdd, _, hAvg, hAssoc⟩
  exact ⟨mul_diam_le_assocDefect hAvg, hAssoc⟩

/-- Every admissible model `M` of `avgPresentation` has diameter at most `α / (a * b)`. -/
theorem diam_le_div_of_admissible_avg {X : Type u} {M : Type*}
    [MetricSpace M] [AvgLang.Structure M] {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 ≤ α)
    (hM : (avgPresentation X a b ha.le hb.le α hα).IsAdmissibleModel M) :
    Metric.diam (Set.univ : Set M) ≤ α / (a * b) := by
  have h := mul_diam_le_assocDefect_le_of_admissible_avg ha hb hab hα hM
  exact (le_div_iff₀' (mul_pos ha hb)).mpr (h.1.trans h.2)

/-- Free complete metric realization `F_α(X)` of the `(a, b)`-weighted averaging specification
with associativity tolerance `α`. -/
noncomputable def FreeAvg (X : Type u) [PseudoMetricSpace X] (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (α : ℝ) (hα : 0 ≤ α) : Type u :=
  FreeRealization (avgPresentation X a b ha hb α hα)

section FreeAvgAPI

/-- Metric space structure on `FreeAvg X a b ha hb α hα`. -/
noncomputable instance instMetricSpaceFreeAvg {X : Type u} [PseudoMetricSpace X] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {α : ℝ} (hα : 0 ≤ α) :
    MetricSpace (FreeAvg X a b ha hb α hα) :=
  inferInstanceAs <| MetricSpace (FreeRealization (avgPresentation X a b ha hb α hα))

/-- Completeness of `FreeAvg X a b ha hb α hα`. -/
instance instCompleteSpaceFreeAvg {X : Type u} [PseudoMetricSpace X] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {α : ℝ} (hα : 0 ≤ α) :
    CompleteSpace (FreeAvg X a b ha hb α hα) :=
  inferInstanceAs <| CompleteSpace (FreeRealization (avgPresentation X a b ha hb α hα))

/-- Boundedness of `FreeAvg X a b ha hb α hα`. -/
instance instBoundedSpaceFreeAvg {X : Type u} [PseudoMetricSpace X] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {α : ℝ} (hα : 0 ≤ α) :
    BoundedSpace (FreeAvg X a b ha hb α hα) :=
  inferInstanceAs <| BoundedSpace (FreeRealization (avgPresentation X a b ha hb α hα))

/-- Nonemptiness of `FreeAvg X a b ha hb α hα` when `X` is nonempty. -/
instance instNonemptyFreeAvg {X : Type u} [PseudoMetricSpace X] [Nonempty X] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {α : ℝ} (hα : 0 ≤ α) :
    Nonempty (FreeAvg X a b ha hb α hα) :=
  inferInstanceAs <| Nonempty (FreeRealization (avgPresentation X a b ha hb α hα))

/-- `AvgLang`-structure on `FreeAvg X a b ha hb α hα`. -/
noncomputable instance instStructureFreeAvg {X : Type u} [PseudoMetricSpace X] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {α : ℝ} (hα : 0 ≤ α) :
    AvgLang.Structure (FreeAvg X a b ha hb α hα) :=
  inferInstanceAs <| AvgLang.Structure (FreeRealization (avgPresentation X a b ha hb α hα))

/-- Weighted algebra instance on `FreeAvg X a b ha hb α hα`. -/
instance instIsWeightedAlgebraFreeAvg {X : Type u} [PseudoMetricSpace X] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {α : ℝ} (hα : 0 ≤ α) :
    IsWeightedAlgebra (avgSignature a b ha hb) (FreeAvg X a b ha hb α hα) :=
  inferInstanceAs <|
    IsWeightedAlgebra (avgPresentation X a b ha hb α hα).sig
      (FreeRealization (avgPresentation X a b ha hb α hα))

/-- Canonical generator map `η_α : X → FreeAvg X a b ha hb α hα`. -/
noncomputable def freeAvgEta (X : Type u) [PseudoMetricSpace X] (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (α : ℝ) (hα : 0 ≤ α) : X → FreeAvg X a b ha hb α hα :=
  freeEta (avgPresentation X a b ha hb α hα)

/-- Definitional unfolding of `freeAvgEta`. -/
theorem freeAvgEta_def (X : Type u) [PseudoMetricSpace X] (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (α : ℝ) (hα : 0 ≤ α) :
    freeAvgEta X a b ha hb α hα = freeEta (avgPresentation X a b ha hb α hα) := rfl

@[simp, grind =]
theorem dist_freeAvgEta_eq_pathDist {X : Type u} [PseudoMetricSpace X] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {α : ℝ} (hα : 0 ≤ α) (x y : X) :
    dist (freeAvgEta X a b ha hb α hα x) (freeAvgEta X a b ha hb α hα y) =
      (avgPresentation X a b ha hb α hα).pathDist (Term.var x) (Term.var y) :=
  dist_freeEta_eq_pathDist (avgPresentation X a b ha hb α hα) x y

@[simp]
theorem freeLift_freeAvgEta {X : Type u} [PseudoMetricSpace X] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {α : ℝ} (hα : 0 ≤ α)
    (M : Type*) [MetricSpace M] [AvgLang.Structure M]
    (hM : (avgPresentation X a b ha hb α hα).IsAdmissibleModel M)
    (f : X → M) (hf : (avgPresentation X a b ha hb α hα).IsAdmissibleAssignment f) (x : X) :
    freeLift (avgPresentation X a b ha hb α hα) M hM f hf (freeAvgEta X a b ha hb α hα x) = f x :=
  freeLift_freeEta (avgPresentation X a b ha hb α hα) M hM f hf x

/-- `freeAvgEta` is nonexpansive. -/
theorem dist_freeAvgEta_le {X : Type u} [PseudoMetricSpace X] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {α : ℝ} (hα : 0 ≤ α) (x y : X) :
    dist (freeAvgEta X a b ha hb α hα x) (freeAvgEta X a b ha hb α hα y) ≤ dist x y :=
  dist_freeEta_le (avgPresentation X a b ha hb α hα) x y

/-- The diameter of `FreeAvg` is at most `1`. -/
theorem diam_freeAvg_le_one (X : Type u) [PseudoMetricSpace X] (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (α : ℝ) (hα : 0 ≤ α) :
    Metric.diam (Set.univ : Set (FreeAvg X a b ha hb α hα)) ≤ 1 :=
  diam_freeRealization_le_one (avgPresentation X a b ha hb α hα)

/-- When `X` is nonempty, `FreeAvg` is an admissible model of `avgPresentation`. -/
theorem isAdmissibleModel_freeAvg (X : Type u) [PseudoMetricSpace X] [Nonempty X] (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (α : ℝ) (hα : 0 ≤ α) :
    (avgPresentation X a b ha hb α hα).IsAdmissibleModel (FreeAvg X a b ha hb α hα) :=
  isAdmissibleModel_freeRealization (avgPresentation X a b ha hb α hα)

/-- The canonical map `freeAvgEta` is an admissible generator assignment. -/
theorem isAdmissibleAssignment_freeAvgEta (X : Type u) [PseudoMetricSpace X] (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (α : ℝ) (hα : 0 ≤ α) :
    (avgPresentation X a b ha hb α hα).IsAdmissibleAssignment (freeAvgEta X a b ha hb α hα) :=
  isAdmissibleAssignment_freeEta (avgPresentation X a b ha hb α hα)

/-- When `X` is nonempty and `0 < a, b` with `a + b = 1`, the binary operation on `FreeAvg` is a
weighted averaging operation with weights `(a, b)`. -/
theorem isWeightedAvgOp_freeAvg (X : Type u) [PseudoMetricSpace X] [Nonempty X] {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 ≤ α) :
    IsWeightedAvgOp a b (avgOp (FreeAvg X a b ha.le hb.le α hα)) := by
  have hM := isAdmissibleModel_freeAvg X a b ha.le hb.le α hα
  rw [isAdmissibleModel_avgPresentation_iff X (FreeAvg X a b ha.le hb.le α hα) ha hb hab hα] at hM
  exact hM.2.2.2.2.1

/-- When `X` is nonempty and `0 < a, b` with `a + b = 1`, the uniform associativity defect of
`FreeAvg` is at most `α`. -/
theorem assocDefect_freeAvg_le (X : Type u) [PseudoMetricSpace X] [Nonempty X] {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 ≤ α) :
    assocDefect (avgOp (FreeAvg X a b ha.le hb.le α hα)) ≤ α := by
  have hM := isAdmissibleModel_freeAvg X a b ha.le hb.le α hα
  rw [isAdmissibleModel_avgPresentation_iff X (FreeAvg X a b ha.le hb.le α hα) ha hb hab hα] at hM
  exact hM.2.2.2.2.2

end FreeAvgAPI

/-- Upper distance-truncation bound: generator distances in `FreeAvg` are bounded above by
`min (dist x y) (α / (a * b))`. -/
theorem dist_freeAvgEta_le_min {X : Type u} [PseudoMetricSpace X] {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 ≤ α) (x y : X) :
    dist (freeAvgEta X a b ha.le hb.le α hα x) (freeAvgEta X a b ha.le hb.le α hα y) ≤
      min (dist x y) (α / (a * b)) := by
  have : Nonempty X := ⟨x⟩
  have hdiam : Metric.diam (Set.univ : Set (FreeAvg X a b ha.le hb.le α hα)) ≤ α / (a * b) :=
    diam_le_div_of_admissible_avg ha hb hab hα
      (isAdmissibleModel_freeAvg X a b ha.le hb.le α hα)
  have hdiv : dist (freeAvgEta X a b ha.le hb.le α hα x)
      (freeAvgEta X a b ha.le hb.le α hα y) ≤ α / (a * b) :=
    (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ _)
      (Set.mem_univ _)).trans hdiam
  exact le_min (dist_freeAvgEta_le ha.le hb.le hα x y) hdiv

end AvgSpec

/-! ### Truncated Metric, Kuratowski Embedding, and Closed Convex Hull -/

section TruncatedKuratowski

/-- Type synonym for `X` equipped with the truncated metric `d_L(x, y) = min (dist x y) L`. -/
@[ext]
structure TruncatedSpace (X : Type u) (L : ℝ) : Type u where
  /-- Wraps a point `x : X` in `TruncatedSpace X L`. -/
  ofBase ::
  /-- Underlying point in `X`. -/
  toBase : X

namespace TruncatedSpace

variable {X : Type u} {L : ℝ}

@[simp]
theorem toBase_ofBase (x : X) : (ofBase x : TruncatedSpace X L).toBase = x := rfl

@[simp]
theorem ofBase_toBase (x : TruncatedSpace X L) : ofBase x.toBase = x := rfl

/-- Nonemptiness of `TruncatedSpace X L` when `X` is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (TruncatedSpace X L) :=
  Nonempty.map ofBase inferInstance

/-- Truncated metric space structure on `TruncatedSpace X L` for `0 < L`. -/
instance instMetricSpace [MetricSpace X] [Fact (0 < L)] :
    MetricSpace (TruncatedSpace X L) where
  dist x y := min (dist x.toBase y.toBase) L
  dist_self x := by simp [(Fact.out : 0 < L).le]
  dist_comm _ _ := by simp only [dist_comm]
  dist_triangle x y z := by
    have hL : (0 : ℝ) ≤ L := (Fact.out : 0 < L).le
    refine (min_le_min_right L (dist_triangle x.toBase y.toBase z.toBase)).trans ?_
    rcases le_total (dist x.toBase y.toBase) L with hr | hr <;>
      rcases le_total (dist y.toBase z.toBase) L with hs | hs
    · rw [min_eq_left hr, min_eq_left hs]
      exact min_le_left _ _
    · rw [min_eq_left hr, min_eq_right hs]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left dist_nonneg)
    · rw [min_eq_right hr, min_eq_left hs]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right dist_nonneg)
    · rw [min_eq_right hr, min_eq_right hs]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right hL)
  eq_of_dist_eq_zero {x y} h := by
    have hL : (0 : ℝ) < L := Fact.out
    rcases min_cases (dist x.toBase y.toBase) L with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact TruncatedSpace.ext (eq_of_dist_eq_zero (h1.symm.trans h))
    · exfalso; linarith

@[simp, grind =]
theorem dist_eq [MetricSpace X] [Fact (0 < L)] (x y : TruncatedSpace X L) :
    dist x y = min (dist x.toBase y.toBase) L := rfl

@[simp, grind =]
theorem dist_ofBase [MetricSpace X] [Fact (0 < L)] (x y : X) :
    dist (ofBase x : TruncatedSpace X L) (ofBase y) = min (dist x y) L := rfl

/-- `TruncatedSpace X L` is bounded with all distances at most `L`. -/
instance instBoundedSpace [MetricSpace X] [Fact (0 < L)] :
    BoundedSpace (TruncatedSpace X L) :=
  Metric.boundedSpace_iff.mpr ⟨L, fun _ _ ↦ min_le_right _ _⟩

/-- The diameter of `TruncatedSpace X L` is at most `min (Metric.diam (Set.univ : Set X)) L`. -/
theorem diam_truncatedSpace_le (X : Type u) [MetricSpace X] [BoundedSpace X]
    (L : ℝ) [Fact (0 < L)] :
    Metric.diam (Set.univ : Set (TruncatedSpace X L)) ≤ min (Metric.diam (Set.univ : Set X)) L := by
  have h0 : 0 ≤ min (Metric.diam (Set.univ : Set X)) L :=
    le_min Metric.diam_nonneg (Fact.out : 0 < L).le
  refine Metric.diam_le_of_forall_dist_le h0 fun x _ y _ ↦ ?_
  rw [dist_eq]
  exact min_le_min_right L
    (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _)
      (Set.mem_univ x.toBase) (Set.mem_univ y.toBase))

end TruncatedSpace

/-- Truncated Kuratowski distance-function map `ι : X → ℓ^∞(X, ℝ)` sending `x` to
`z ↦ min (dist x z) L`. -/
noncomputable def truncatedKuratowski {X : Type u} [MetricSpace X] (L : ℝ) (hL : 0 < L) (x : X) :
    lp (fun _ : X ↦ ℝ) ∞ :=
  ⟨fun z ↦ min (dist x z) L, by
    refine memℓp_infty ⟨L, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (le_min dist_nonneg hL.le)]
    exact min_le_right _ _⟩

/-- Definitional unfolding of `truncatedKuratowski`. -/
theorem truncatedKuratowski_def {X : Type u} [MetricSpace X] (L : ℝ) (hL : 0 < L) (x : X) :
    truncatedKuratowski L hL x =
      ⟨fun z ↦ min (dist x z) L, by
        refine memℓp_infty ⟨L, ?_⟩
        rintro _ ⟨z, rfl⟩
        dsimp only
        rw [Real.norm_of_nonneg (le_min dist_nonneg hL.le)]
        exact min_le_right _ _⟩ := rfl

@[simp, grind =]
theorem truncatedKuratowski_apply {X : Type u} [MetricSpace X] (L : ℝ) (hL : 0 < L) (x z : X) :
    truncatedKuratowski L hL x z = min (dist x z) L := rfl

/-- Exact norm identity for differences of Kuratowski distance functions:
`‖truncatedKuratowski L hL x - truncatedKuratowski L hL y‖ = min (dist x y) L`. -/
theorem norm_truncatedKuratowski_sub {X : Type u} [MetricSpace X] (L : ℝ) (hL : 0 < L) (x y : X) :
    ‖truncatedKuratowski L hL x - truncatedKuratowski L hL y‖ = min (dist x y) L := by
  let _ : Fact (0 < L) := ⟨hL⟩
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le (le_min dist_nonneg hL.le) fun z ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, truncatedKuratowski_apply, truncatedKuratowski_apply]
    exact abs_dist_sub_le (TruncatedSpace.ofBase x : TruncatedSpace X L)
      (TruncatedSpace.ofBase y) (TruncatedSpace.ofBase z)
  · have hx := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (truncatedKuratowski L hL x - truncatedKuratowski L hL y) x
    rw [lp.coeFn_sub, Pi.sub_apply, truncatedKuratowski_apply, truncatedKuratowski_apply,
      dist_self, min_eq_left hL.le, zero_sub, norm_neg,
      Real.norm_of_nonneg (le_min dist_nonneg hL.le), dist_comm] at hx
    exact hx

/-- Exact distance identity for the truncated Kuratowski map:
`dist (truncatedKuratowski L hL x) (truncatedKuratowski L hL y) = min (dist x y) L`. -/
@[simp, grind =]
theorem dist_truncatedKuratowski_eq {X : Type u} [MetricSpace X] (L : ℝ) (hL : 0 < L) (x y : X) :
    dist (truncatedKuratowski L hL x) (truncatedKuratowski L hL y) = min (dist x y) L := by
  rw [dist_eq_norm, norm_truncatedKuratowski_sub]

/-- The truncated Kuratowski map is nonexpansive from `X` into `ℓ^∞(X, ℝ)`. -/
theorem dist_truncatedKuratowski_le {X : Type u} [MetricSpace X] (L : ℝ) (hL : 0 < L) (x y : X) :
    dist (truncatedKuratowski L hL x) (truncatedKuratowski L hL y) ≤ dist x y := by
  rw [dist_truncatedKuratowski_eq]
  exact min_le_left _ _

/-- The truncated Kuratowski map is an isometric embedding from `TruncatedSpace X L` into
`ℓ^∞(X, ℝ)`. -/
theorem isometry_truncatedKuratowski {X : Type u} [MetricSpace X] (L : ℝ) [Fact (0 < L)] :
    Isometry (fun x : TruncatedSpace X L ↦ truncatedKuratowski L Fact.out x.toBase) :=
  Isometry.of_dist_eq fun x y ↦ dist_truncatedKuratowski_eq L Fact.out x.toBase y.toBase

/-- Closed convex hull `K = \overline{\mathrm{conv}}(\iota(X))` inside `ℓ^∞(X, ℝ)`. -/
noncomputable def TruncatedKuratowskiHull (X : Type u) [MetricSpace X] (L : ℝ) (hL : 0 < L) :
    Set (lp (fun _ : X ↦ ℝ) ∞) :=
  closedConvexHull ℝ (Set.range (truncatedKuratowski L hL))

/-- Definitional unfolding of `TruncatedKuratowskiHull`. -/
theorem truncatedKuratowskiHull_def (X : Type u) [MetricSpace X] (L : ℝ) (hL : 0 < L) :
    TruncatedKuratowskiHull X L hL = closedConvexHull ℝ (Set.range (truncatedKuratowski L hL)) :=
  rfl

/-- Completeness of `TruncatedKuratowskiHull X L hL` as a closed subspace of `ℓ^∞(X, ℝ)`. -/
instance instCompleteSpaceTruncatedKuratowskiHull (X : Type u) [MetricSpace X]
    (L : ℝ) (hL : 0 < L) :
    CompleteSpace (TruncatedKuratowskiHull X L hL) :=
  isClosed_closedConvexHull.completeSpace_coe

/-- Nonemptiness of `TruncatedKuratowskiHull X L hL` when `X` is nonempty. -/
instance instNonemptyTruncatedKuratowskiHull (X : Type u) [MetricSpace X] [Nonempty X]
    (L : ℝ) (hL : 0 < L) :
    Nonempty (TruncatedKuratowskiHull X L hL) :=
  ⟨⟨truncatedKuratowski L hL (Classical.arbitrary X),
    subset_closedConvexHull ⟨Classical.arbitrary X, rfl⟩⟩⟩

/-- Boundedness of `TruncatedKuratowskiHull X L hL` as a set in `ℓ^∞(X, ℝ)`. -/
theorem isBounded_truncatedKuratowskiHull (X : Type u) [MetricSpace X] (L : ℝ) (hL : 0 < L) :
    Bornology.IsBounded (TruncatedKuratowskiHull X L hL) := by
  rw [truncatedKuratowskiHull_def, TauCeti.isBounded_closedConvexHull, Metric.isBounded_iff]
  refine ⟨L, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [dist_truncatedKuratowski_eq]
  exact min_le_right _ _

/-- Boundedness of the subtype `TruncatedKuratowskiHull X L hL`. -/
instance instBoundedSpaceTruncatedKuratowskiHull (X : Type u) [MetricSpace X]
    (L : ℝ) (hL : 0 < L) :
    BoundedSpace (TruncatedKuratowskiHull X L hL) :=
  boundedSpace_coe_of_isBounded (isBounded_truncatedKuratowskiHull X L hL)

/-- Diameter bound `Metric.diam K ≤ min 1 L` for the closed convex hull of the truncated
Kuratowski image when `Metric.diam (Set.univ : Set X) ≤ 1`. -/
theorem diam_truncatedKuratowskiHull_le (X : Type u) [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) ≤ 1) (L : ℝ) (hL : 0 < L) :
    Metric.diam (Set.univ : Set (TruncatedKuratowskiHull X L hL)) ≤ min 1 L := by
  rw [diam_univ_subtype, truncatedKuratowskiHull_def, TauCeti.diam_closedConvexHull]
  refine Metric.diam_le_of_forall_dist_le (le_min zero_le_one hL.le) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [dist_truncatedKuratowski_eq]
  have hxy : dist x y ≤ 1 :=
    (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ x)
      (Set.mem_univ y)).trans hdiam
  exact min_le_min_right L hxy

/-- Convexity of `TruncatedKuratowskiHull X L hL`. -/
theorem convex_truncatedKuratowskiHull (X : Type u) [MetricSpace X] (L : ℝ) (hL : 0 < L) :
    Convex ℝ (TruncatedKuratowskiHull X L hL) :=
  convex_closedConvexHull

/-- Equips `TruncatedKuratowskiHull X L hL` with the `AvgLang`-structure induced by
`normedConvexAvg (convex_truncatedKuratowskiHull X L hL) ha hb hab`. -/
@[instance_reducible]
noncomputable def truncatedKuratowskiHullStructure (X : Type u) [MetricSpace X]
    (L : ℝ) (hL : 0 < L) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    AvgLang.Structure (TruncatedKuratowskiHull X L hL) :=
  avgStructureOfOp (normedConvexAvg (convex_truncatedKuratowskiHull X L hL) ha hb hab)

/-- Canonical inclusion of `X` into `TruncatedKuratowskiHull X L hL` via `truncatedKuratowski`. -/
noncomputable def truncatedKuratowskiToHull {X : Type u} [MetricSpace X]
    (L : ℝ) (hL : 0 < L) (x : X) : TruncatedKuratowskiHull X L hL :=
  ⟨truncatedKuratowski L hL x, subset_closedConvexHull ⟨x, rfl⟩⟩

/-- Definitional unfolding of `truncatedKuratowskiToHull`. -/
theorem truncatedKuratowskiToHull_def {X : Type u} [MetricSpace X] (L : ℝ) (hL : 0 < L) (x : X) :
    truncatedKuratowskiToHull L hL x =
      ⟨truncatedKuratowski L hL x, subset_closedConvexHull ⟨x, rfl⟩⟩ := rfl

@[simp, grind =]
theorem coe_truncatedKuratowskiToHull {X : Type u} [MetricSpace X] (L : ℝ) (hL : 0 < L) (x : X) :
    (truncatedKuratowskiToHull L hL x : lp (fun _ : X ↦ ℝ) ∞) = truncatedKuratowski L hL x := rfl

@[simp, grind =]
theorem dist_truncatedKuratowskiToHull_eq {X : Type u} [MetricSpace X]
    (L : ℝ) (hL : 0 < L) (x y : X) :
    dist (truncatedKuratowskiToHull L hL x) (truncatedKuratowskiToHull L hL y) =
      min (dist x y) L := by
  change dist (truncatedKuratowski L hL x) (truncatedKuratowski L hL y) = min (dist x y) L
  exact dist_truncatedKuratowski_eq L hL x y

/-- Exact associativity defect bound `assocDefect ≤ a * b * min 1 L` for weighted affine averaging
on `TruncatedKuratowskiHull X L hL`. -/
theorem assocDefect_truncatedKuratowskiHull_le (X : Type u) [MetricSpace X] [Nonempty X]
    [BoundedSpace X] (hdiam : Metric.diam (Set.univ : Set X) ≤ 1) (L : ℝ) (hL : 0 < L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    assocDefect
        (normedConvexAvg (convex_truncatedKuratowskiHull X L hL) ha.le hb.le hab) ≤
      a * b * min 1 L := by
  have hKne : (TruncatedKuratowskiHull X L hL).Nonempty :=
    ⟨truncatedKuratowski L hL (Classical.arbitrary X),
      subset_closedConvexHull ⟨Classical.arbitrary X, rfl⟩⟩
  rw [assocDefect_normedConvexAvg_eq hKne (isBounded_truncatedKuratowskiHull X L hL)
    (convex_truncatedKuratowskiHull X L hL) ha hb hab]
  exact mul_le_mul_of_nonneg_left (diam_truncatedKuratowskiHull_le X hdiam L hL)
    (mul_pos ha hb).le

/-- For `L = α / (a * b)` (`0 < α`), `TruncatedKuratowskiHull X L hL` with weighted affine averaging
is an admissible model of `avgPresentation`. -/
theorem isAdmissibleModel_truncatedKuratowskiHull (X : Type u) [MetricSpace X] [Nonempty X]
    [BoundedSpace X] (hdiam : Metric.diam (Set.univ : Set X) ≤ 1)
    {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 < α) :
    @QuantPresentation.IsAdmissibleModel AvgLang X Bool Empty
      (avgPresentation X a b ha.le hb.le α hα.le)
      (TruncatedKuratowskiHull X (α / (a * b)) (div_pos hα (mul_pos ha hb)))
      inferInstance
      (truncatedKuratowskiHullStructure X (α / (a * b)) (div_pos hα (mul_pos ha hb))
        a b ha.le hb.le hab) := by
  let L : ℝ := α / (a * b)
  have hL : 0 < L := div_pos hα (mul_pos ha hb)
  let _ : AvgLang.Structure (TruncatedKuratowskiHull X L hL) :=
    truncatedKuratowskiHullStructure X L hL a b ha.le hb.le hab
  rw [isAdmissibleModel_avgPresentation_iff X (TruncatedKuratowskiHull X L hL) ha hb hab hα.le]
  have hdiam_le : Metric.diam (Set.univ : Set (TruncatedKuratowskiHull X L hL)) ≤ 1 :=
    (diam_truncatedKuratowskiHull_le X hdiam L hL).trans (min_le_left 1 L)
  have hOp : avgOp (TruncatedKuratowskiHull X L hL) =
      normedConvexAvg (convex_truncatedKuratowskiHull X L hL) ha.le hb.le hab := by
    ext u v
    rfl
  have hAvg : IsWeightedAvgOp a b (avgOp (TruncatedKuratowskiHull X L hL)) := by
    rw [hOp]
    exact isWeightedAvgOp_normedConvexAvg (convex_truncatedKuratowskiHull X L hL) ha hb hab
  have hAssoc : assocDefect (avgOp (TruncatedKuratowskiHull X L hL)) ≤ α := by
    rw [hOp]
    have hle := assocDefect_truncatedKuratowskiHull_le X hdiam L hL ha hb hab
    have hmin : a * b * min 1 L ≤ a * b * L :=
      mul_le_mul_of_nonneg_left (min_le_right 1 L) (mul_pos ha hb).le
    have heq : a * b * L = α := mul_div_cancel₀ α (mul_pos ha hb).ne'
    exact hle.trans (hmin.trans_eq heq)
  exact ⟨inferInstance, inferInstance, inferInstance, hdiam_le, hAvg, hAssoc⟩

/-- The canonical inclusion `truncatedKuratowskiToHull L hL` is an admissible generator assignment
for `avgPresentation`. -/
theorem isAdmissibleAssignment_truncatedKuratowskiToHull (X : Type u) [MetricSpace X]
    (L : ℝ) (hL : 0 < L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {α : ℝ} (hα : 0 ≤ α) :
    @QuantPresentation.IsAdmissibleAssignment AvgLang X Bool Empty
      (avgPresentation X a b ha hb α hα) inferInstance (TruncatedKuratowskiHull X L hL)
      inferInstance (truncatedKuratowskiHullStructure X L hL a b ha hb hab)
      (truncatedKuratowskiToHull L hL) := by
  rw [isAdmissibleAssignment_avgPresentation_iff]
  intro x y
  rw [dist_truncatedKuratowskiToHull_eq]
  exact min_le_left _ _

end TruncatedKuratowski

/-! ### Exact Distance-Truncation Theorem and Preservation Corollaries -/

section MainTheorems

/-- Exact generator-distance truncation: for every nonempty bounded metric space `X` of diameter at
most `1`, weights `a, b > 0` with `a + b = 1`, associativity tolerance `α ≥ 0`, and `x, y : X`,
`dist (freeAvgEta ... x) (freeAvgEta ... y) = min (dist x y) (α / (a * b))`. -/
theorem dist_freeAvgEta_eq_min {X : Type u} [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) ≤ 1) {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 ≤ α) (x y : X) :
    dist (freeAvgEta X a b ha.le hb.le α hα x) (freeAvgEta X a b ha.le hb.le α hα y) =
      min (dist x y) (α / (a * b)) := by
  refine le_antisymm (dist_freeAvgEta_le_min ha hb hab hα x y) ?_
  rcases hα.eq_or_lt with rfl | hα_pos
  · rw [zero_div, min_eq_right dist_nonneg]
    exact dist_nonneg
  · let L : ℝ := α / (a * b)
    have hL : 0 < L := div_pos hα_pos (mul_pos ha hb)
    let _ : AvgLang.Structure (TruncatedKuratowskiHull X L hL) :=
      truncatedKuratowskiHullStructure X L hL a b ha.le hb.le hab
    have hM := isAdmissibleModel_truncatedKuratowskiHull X hdiam ha hb hab hα_pos
    have hf := isAdmissibleAssignment_truncatedKuratowskiToHull X L hL ha.le hb.le hab hα_pos.le
    let φ := freeLift (avgPresentation X a b ha.le hb.le α hα_pos.le)
      (TruncatedKuratowskiHull X L hL) hM (truncatedKuratowskiToHull L hL) hf
    calc min (dist x y) (α / (a * b))
        = dist (truncatedKuratowskiToHull L hL x) (truncatedKuratowskiToHull L hL y) :=
          (dist_truncatedKuratowskiToHull_eq L hL x y).symm
      _ = dist (φ (freeAvgEta X a b ha.le hb.le α hα x))
            (φ (freeAvgEta X a b ha.le hb.le α hα y)) := by
          rw [freeAvgEta_def, freeLift_freeEta, freeLift_freeEta]
      _ ≤ dist (freeAvgEta X a b ha.le hb.le α hα x)
            (freeAvgEta X a b ha.le hb.le α hα y) :=
          dist_freeLift_le _ _ hM _ hf _ _

/-- At associativity tolerance `α = 0`, the entire free realization `FreeAvg` is a subsingleton. -/
theorem subsingleton_freeAvg_zero {X : Type u} [PseudoMetricSpace X] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Subsingleton (FreeAvg X a b ha.le hb.le 0 le_rfl) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have hEmptyTerm : IsEmpty (AvgLang.Term X) := ⟨fun t ↦ by
      induction t with
      | var x => exact isEmptyElim x
      | func σ ts ih =>
        rename_i n
        match n with
        | 2 => exact ih 0
        | 0 => exact Empty.elim σ
        | 1 => exact Empty.elim σ
        | _ + 3 => exact Empty.elim σ⟩
    have hRangeEmpty : Set.range (freeTermCoe (avgPresentation X a b ha.le hb.le 0 le_rfl)) = ∅ :=
      Set.range_eq_empty _
    have hcl := (denseRange_freeTermCoe (avgPresentation X a b ha.le hb.le 0 le_rfl)).closure_eq
    rw [hRangeEmpty, closure_empty] at hcl
    have hEmptyFree : IsEmpty (FreeAvg X a b ha.le hb.le 0 le_rfl) :=
      ⟨fun u ↦ by
        have hu : u ∈ (∅ : Set (FreeRealization (avgPresentation X a b ha.le hb.le 0 le_rfl))) := by
          rw [hcl]; exact Set.mem_univ u
        exact hu⟩
    infer_instance
  · have hdiam : Metric.diam (Set.univ : Set (FreeAvg X a b ha.le hb.le 0 le_rfl)) ≤ 0 := by
      simpa only [zero_div] using
        diam_le_div_of_admissible_avg ha hb hab le_rfl
          (isAdmissibleModel_freeAvg X a b ha.le hb.le 0 le_rfl)
    refine ⟨fun u v ↦ eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)⟩
    exact (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _)
      (Set.mem_univ u) (Set.mem_univ v)).trans hdiam

/-- When `X` is nonempty, at associativity tolerance `α = 0`, `FreeAvg` is a one-point space
(`Nonempty (Unique ...)`). -/
theorem nonempty_unique_freeAvg_zero {X : Type u} [PseudoMetricSpace X] [Nonempty X] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Nonempty (Unique (FreeAvg X a b ha.le hb.le 0 le_rfl)) := by
  have hsub : Subsingleton (FreeAvg X a b ha.le hb.le 0 le_rfl) :=
    subsingleton_freeAvg_zero ha hb hab
  exact ⟨⟨⟨Classical.arbitrary _⟩, fun u ↦ hsub.elim u _⟩⟩

/-- For every positive associativity tolerance `α > 0`, the canonical generator map `freeAvgEta` is
injective. -/
theorem injective_freeAvgEta_of_pos {X : Type u} [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) ≤ 1) {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 < α) :
    Function.Injective (freeAvgEta X a b ha.le hb.le α hα.le) := by
  intro x y hxy
  have hdist : dist (freeAvgEta X a b ha.le hb.le α hα.le x)
      (freeAvgEta X a b ha.le hb.le α hα.le y) = 0 := by
    rw [hxy, dist_self]
  rw [dist_freeAvgEta_eq_min hdiam ha hb hab hα.le x y] at hdist
  have hL : 0 < α / (a * b) := div_pos hα (mul_pos ha hb)
  rcases min_cases (dist x y) (α / (a * b)) with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact eq_of_dist_eq_zero (h1.symm.trans hdist)
  · exfalso; linarith

/-- Isometric preservation threshold: `freeAvgEta` is an isometry if and only if
`a * b * Metric.diam (Set.univ : Set X) ≤ α`. -/
theorem isometry_freeAvgEta_iff {X : Type u} [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) ≤ 1) {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 ≤ α) :
    Isometry (freeAvgEta X a b ha.le hb.le α hα) ↔
      a * b * Metric.diam (Set.univ : Set X) ≤ α := by
  have habpos : 0 < a * b := mul_pos ha hb
  refine ⟨fun hiso ↦ ?_, fun hthresh ↦ ?_⟩
  · have hpair : ∀ x y : X, dist x y ≤ α / (a * b) := fun x y ↦ by
      rw [← hiso.dist_eq x y, dist_freeAvgEta_eq_min hdiam ha hb hab hα x y]
      exact min_le_right _ _
    have hdiam_le : Metric.diam (Set.univ : Set X) ≤ α / (a * b) :=
      Metric.diam_le_of_forall_dist_le (div_nonneg hα habpos.le) fun x _ y _ ↦ hpair x y
    exact (le_div_iff₀' habpos).mp hdiam_le
  · refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_freeAvgEta_eq_min hdiam ha hb hab hα x y]
    have hxy : dist x y ≤ α / (a * b) :=
      (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ x)
        (Set.mem_univ y)).trans ((le_div_iff₀' habpos).mpr hthresh)
    exact min_eq_left hxy

/-- Exact error-budget threshold for protecting a family of generator distances: there exists a
complete admissible realization `M` and nonexpansive generator map `f : X → M` satisfying
`r i ≤ dist (f (x i)) (f (y i))` for all `i : I` if and only if `a * b * sSup (Set.range r) ≤ α`. -/
theorem exists_admissible_avg_preserving_iff {X : Type u} [MetricSpace X] [Nonempty X]
    [BoundedSpace X] (hdiam : Metric.diam (Set.univ : Set X) ≤ 1) {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hα : 0 ≤ α)
    {I : Type*} (x y : I → X) (r : I → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hrd : ∀ i, r i ≤ dist (x i) (y i)) :
    (∃ (M : Type u) (_ : MetricSpace M) (_ : AvgLang.Structure M) (f : X → M),
      (avgPresentation X a b ha.le hb.le α hα).IsAdmissibleModel M ∧
        (∀ u v : X, dist (f u) (f v) ≤ dist u v) ∧
        ∀ i : I, r i ≤ dist (f (x i)) (f (y i))) ↔
      a * b * sSup (Set.range r) ≤ α := by
  have habpos : 0 < a * b := mul_pos ha hb
  have hBdd : BddAbove (Set.range r) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (hrd i).trans
      ((Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ _)
        (Set.mem_univ _)).trans hdiam)
  refine ⟨?_, ?_⟩
  · rintro ⟨M, _, _, f, hM, _, hprot⟩
    rcases isEmpty_or_nonempty I with hI | hI
    · simp only [Set.range_eq_empty, Real.sSup_empty, mul_zero, hα]
    · have hdiamM : Metric.diam (Set.univ : Set M) ≤ α / (a * b) :=
        diam_le_div_of_admissible_avg ha hb hab hα hM
      have hM_bdd : BoundedSpace M := by
        rw [isAdmissibleModel_avgPresentation_iff X M ha hb hab hα] at hM
        exact hM.2.2.1
      have hsup : sSup (Set.range r) ≤ α / (a * b) := by
        refine csSup_le (Set.range_nonempty r) ?_
        rintro _ ⟨i, rfl⟩
        exact (hprot i).trans
          ((Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ _)
            (Set.mem_univ _)).trans hdiamM)
      exact (le_div_iff₀' habpos).mp hsup
  · intro hthresh
    refine ⟨FreeAvg X a b ha.le hb.le α hα, inferInstance, inferInstance,
      freeAvgEta X a b ha.le hb.le α hα, isAdmissibleModel_freeAvg X a b ha.le hb.le α hα,
      dist_freeAvgEta_le ha.le hb.le hα, fun i ↦ ?_⟩
    rw [dist_freeAvgEta_eq_min hdiam ha hb hab hα (x i) (y i)]
    have hmul : a * b * r i ≤ α :=
      (mul_le_mul (le_refl (a * b)) (le_csSup hBdd ⟨i, rfl⟩) (hr₀ i) habpos.le).trans hthresh
    have hri : r i ≤ α / (a * b) := (le_div_iff₀' habpos).mpr hmul
    exact le_min (hrd i) hri

end MainTheorems

/-! ### Midpoint Two-Point Example and Continuum Witness -/

section ExamplesAndWitnesses

/-- Two-point metric space `{p, q}` at distance `4 / 5`. -/
@[ext]
structure MidpointTwoPt : Type where
  /-- Constructs a point of `MidpointTwoPt` from a Boolean (`false` for `p`, `true` for `q`). -/
  ofBool ::
  /-- Underlying Boolean tag. -/
  toBool : Bool
  deriving DecidableEq

namespace MidpointTwoPt

/-- Metric space structure on `MidpointTwoPt` with `dist p q = 4 / 5`. -/
noncomputable instance instMetricSpace : MetricSpace MidpointTwoPt where
  dist x y := if x.toBool = y.toBool then 0 else (4 / 5 : ℝ)
  dist_self x := by simp
  dist_comm x y := by cases x.toBool <;> cases y.toBool <;> simp
  dist_triangle x y z := by
    cases x.toBool <;> cases y.toBool <;> cases z.toBool <;> norm_num
  eq_of_dist_eq_zero {x y} h := by
    cases hx : x.toBool <;> cases hy : y.toBool <;> simp_all [MidpointTwoPt.ext_iff]

/-- `MidpointTwoPt` is bounded. -/
instance instBoundedSpace : BoundedSpace MidpointTwoPt :=
  Metric.boundedSpace_iff.mpr
    ⟨4 / 5, fun x y ↦ by
      change (if x.toBool = y.toBool then (0 : ℝ) else 4 / 5) ≤ 4 / 5
      cases x.toBool <;> cases y.toBool <;> norm_num⟩

/-- `MidpointTwoPt` is nonempty. -/
instance instNonempty : Nonempty MidpointTwoPt := ⟨.ofBool false⟩

/-- `MidpointTwoPt` has two distinct points. -/
instance instNontrivial : Nontrivial MidpointTwoPt :=
  ⟨⟨.ofBool false, .ofBool true, by decide⟩⟩

/-- Distance between the two distinct points of `MidpointTwoPt` is `4 / 5`. -/
@[simp, grind =]
theorem dist_ofBool_false_true :
    dist (ofBool false) (ofBool true) = (4 / 5 : ℝ) := by
  change (if false = true then (0 : ℝ) else 4 / 5) = 4 / 5
  norm_num

/-- Diameter of `MidpointTwoPt` is `4 / 5`. -/
theorem diam_univ_midpointTwoPt : Metric.diam (Set.univ : Set MidpointTwoPt) = 4 / 5 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x _ y _ ↦ ?_
    change (if x.toBool = y.toBool then (0 : ℝ) else 4 / 5) ≤ 4 / 5
    cases x.toBool <;> cases y.toBool <;> norm_num
  · rw [← dist_ofBool_false_true]
    exact Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ _) (Set.mem_univ _)

/-- Exact distance truncation in `MidpointTwoPt` for midpoint weights `a = b = 1 / 2`:
`dist (η_α p) (η_α q) = min (4 / 5) (4 * α)`. -/
theorem dist_freeAvgEta_midpointTwoPt {α : ℝ} (hα : 0 ≤ α) :
    dist (freeAvgEta MidpointTwoPt (1 / 2) (1 / 2) (by norm_num) (by norm_num) α hα
        (.ofBool false))
      (freeAvgEta MidpointTwoPt (1 / 2) (1 / 2) (by norm_num) (by norm_num) α hα
        (.ofBool true)) =
      min (4 / 5 : ℝ) (4 * α) := by
  have hdiam : Metric.diam (Set.univ : Set MidpointTwoPt) ≤ 1 := by
    rw [diam_univ_midpointTwoPt]; norm_num
  rw [dist_freeAvgEta_eq_min hdiam (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hα (.ofBool false) (.ofBool true),
    dist_ofBool_false_true]
  ring_nf

/-- At `α = 0`, the two generators of `MidpointTwoPt` coincide. -/
theorem dist_freeAvgEta_midpointTwoPt_zero :
    dist (freeAvgEta MidpointTwoPt (1 / 2) (1 / 2) (by norm_num) (by norm_num) 0 le_rfl
        (.ofBool false))
      (freeAvgEta MidpointTwoPt (1 / 2) (1 / 2) (by norm_num) (by norm_num) 0 le_rfl
        (.ofBool true)) = 0 := by
  rw [dist_freeAvgEta_midpointTwoPt le_rfl]
  norm_num

/-- At `α = 1 / 20`, the two generators of `MidpointTwoPt` have distance `1 / 5`. -/
theorem dist_freeAvgEta_midpointTwoPt_one_twentieth :
    dist (freeAvgEta MidpointTwoPt (1 / 2) (1 / 2) (by norm_num) (by norm_num) (1 / 20)
        (by norm_num) (.ofBool false))
      (freeAvgEta MidpointTwoPt (1 / 2) (1 / 2) (by norm_num) (by norm_num) (1 / 20)
        (by norm_num) (.ofBool true)) = 1 / 5 := by
  rw [dist_freeAvgEta_midpointTwoPt (by norm_num)]
  norm_num

/-- For `1 / 5 ≤ α`, the distance `4 / 5` in `MidpointTwoPt` is completely preserved. -/
theorem dist_freeAvgEta_midpointTwoPt_ge_one_fifth {α : ℝ} (hα : 1 / 5 ≤ α) :
    dist (freeAvgEta MidpointTwoPt (1 / 2) (1 / 2) (by norm_num) (by norm_num) α
        (by linarith) (.ofBool false))
      (freeAvgEta MidpointTwoPt (1 / 2) (1 / 2) (by norm_num) (by norm_num) α
        (by linarith) (.ofBool true)) = 4 / 5 := by
  rw [dist_freeAvgEta_midpointTwoPt (by linarith)]
  exact min_eq_left (by linarith)

/-- On `MidpointTwoPt` with `a = b = 1 / 2`, `freeAvgEta` is an isometry iff `1 / 5 ≤ α`. -/
theorem isometry_freeAvgEta_midpointTwoPt_iff {α : ℝ} (hα : 0 ≤ α) :
    Isometry (freeAvgEta MidpointTwoPt (1 / 2) (1 / 2) (by norm_num) (by norm_num) α hα) ↔
      1 / 5 ≤ α := by
  have hdiam : Metric.diam (Set.univ : Set MidpointTwoPt) ≤ 1 := by
    rw [diam_univ_midpointTwoPt]; norm_num
  rw [isometry_freeAvgEta_iff hdiam (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hα, diam_univ_midpointTwoPt]
  norm_num

end MidpointTwoPt

section ContinuumWitness

/-- Continuum non-vacuity witness on `Set.Icc (0 : ℝ) 1` (an infinite metric space of diameter `1`):
jointly witnesses exact distance truncation, collapse at `α = 0`, injective non-isometric
truncation at `α = 1 / 8`, isometric preservation at `α = 1 / 4`, and the protected-family
budget threshold `1 / 8 ≤ α` for all intervals `[0, t]` (`0 ≤ t ≤ 1 / 2`). -/
theorem unitInterval_truncation_witness :
    Infinite (Set.Icc (0 : ℝ) 1) ∧
    Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 ∧
    Subsingleton
      (FreeAvg (Set.Icc (0 : ℝ) 1) (1 / 2) (1 / 2) (by norm_num) (by norm_num) 0 le_rfl) ∧
    (Function.Injective
        (freeAvgEta (Set.Icc (0 : ℝ) 1) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (1 / 8)
          (by norm_num)) ∧
      ¬ Isometry
        (freeAvgEta (Set.Icc (0 : ℝ) 1) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (1 / 8)
          (by norm_num)) ∧
      dist (freeAvgEta (Set.Icc (0 : ℝ) 1) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (1 / 8)
          (by norm_num) ⟨0, left_mem_Icc.mpr zero_le_one⟩)
        (freeAvgEta (Set.Icc (0 : ℝ) 1) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (1 / 8)
          (by norm_num) ⟨1, right_mem_Icc.mpr zero_le_one⟩) = 1 / 2) ∧
    Isometry
      (freeAvgEta (Set.Icc (0 : ℝ) 1) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (1 / 4)
        (by norm_num)) ∧
    (∀ α : ℝ, (hα : 0 ≤ α) →
      (∃ (M : Type) (_ : MetricSpace M) (_ : AvgLang.Structure M) (f : Set.Icc (0 : ℝ) 1 → M),
        (avgPresentation (Set.Icc (0 : ℝ) 1) (1 / 2) (1 / 2) (by norm_num)
            (by norm_num) α hα).IsAdmissibleModel M ∧
          (∀ u v : Set.Icc (0 : ℝ) 1, dist (f u) (f v) ≤ dist u v) ∧
          ∀ t : Set.Icc (0 : ℝ) (1 / 2),
            (t : ℝ) ≤ dist (f ⟨0, left_mem_Icc.mpr zero_le_one⟩)
              (f ⟨(t : ℝ), t.2.1, t.2.2.trans (by norm_num)⟩)) ↔
        1 / 8 ≤ α) := by
  have hne : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have hbdd : BoundedSpace (Set.Icc (0 : ℝ) 1) :=
    boundedSpace_coe_of_isBounded (Metric.isBounded_Icc 0 1)
  have hdiam_eq : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := diam_univ_unitInterval
  have hdiam : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ≤ 1 := hdiam_eq.le
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  refine ⟨Set.infinite_coe_iff.mpr (Set.Icc_infinite zero_lt_one), hdiam_eq,
    subsingleton_freeAvg_zero ha hb hab, ?_, ?_, ?_⟩
  · refine ⟨injective_freeAvgEta_of_pos hdiam ha hb hab (by norm_num : (0 : ℝ) < 1 / 8), ?_, ?_⟩
    · rw [isometry_freeAvgEta_iff hdiam ha hb hab (by norm_num : (0 : ℝ) ≤ 1 / 8), hdiam_eq]
      norm_num
    · rw [dist_freeAvgEta_eq_min hdiam ha hb hab (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      change min |(0 : ℝ) - 1| ((1 / 8 : ℝ) / ((1 / 2) * (1 / 2))) = 1 / 2
      norm_num
  · rw [isometry_freeAvgEta_iff hdiam ha hb hab (by norm_num : (0 : ℝ) ≤ 1 / 4), hdiam_eq]
    norm_num
  · intro α hα
    let x : Set.Icc (0 : ℝ) (1 / 2) → Set.Icc (0 : ℝ) 1 :=
      fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let y : Set.Icc (0 : ℝ) (1 / 2) → Set.Icc (0 : ℝ) 1 :=
      fun t ↦ ⟨(t : ℝ), t.2.1, t.2.2.trans (by norm_num)⟩
    let r : Set.Icc (0 : ℝ) (1 / 2) → ℝ := fun t ↦ (t : ℝ)
    have hr₀ : ∀ t : Set.Icc (0 : ℝ) (1 / 2), 0 ≤ r t := fun t ↦ t.2.1
    have hrd : ∀ t : Set.Icc (0 : ℝ) (1 / 2), r t ≤ dist (x t) (y t) := fun t ↦ by
      change (t : ℝ) ≤ |(0 : ℝ) - (t : ℝ)|
      rw [zero_sub, abs_neg, abs_of_nonneg t.2.1]
    have hsup : sSup (Set.range r) = 1 / 2 := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨0, ⟨0, left_mem_Icc.mpr (by norm_num)⟩, rfl⟩ ?_
        rintro _ ⟨t, rfl⟩
        exact t.2.2
      · exact le_csSup ⟨1 / 2, by rintro _ ⟨t, rfl⟩; exact t.2.2⟩
          ⟨⟨1 / 2, by norm_num, le_rfl⟩, rfl⟩
    rw [exists_admissible_avg_preserving_iff hdiam ha hb hab hα x y r hr₀ hrd, hsup]
    constructor <;> intro h <;> linarith

end ContinuumWitness

end ExamplesAndWitnesses

end Papers.arxiv_2610_24927
