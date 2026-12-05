module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Dylan King, Clayton Mizgerd,
   "The online monotone array completion problem", arXiv:2606.32015 (v1),
   https://arxiv.org/abs/2606.32015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
import Mathlib.Data.ENat.Lattice
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Online Monotone Array Completion: States, Strategies, and Completion Time

Foundational definitions for the online monotone array completion game (both without replacement
and with replacement) on arrays of length $n$ with i.i.d. $\mathrm{Unif}[0, 1]$ observations:

- `PartialArray n`: monotone partial array state in $([0, 1] \cup \{\ast\})^n$, with canonical
  measurable structure, filled/empty counts, completeness predicate, and legal placement updates.
- `Move n`: single-step player action (`discard` or `place pos`).
- `unif01`, `sampleLaw`: the standard $\mathrm{Unif}[0, 1]$ probability measure and its countable
  i.i.d. product law on $\mathbb{N} \to \mathbb{R}$.
- `Strategy n`, `DetStrategy n`, `stateSeq`, `completionTime`, `expectedTime`, `optimalValue`:
  possibly randomized adaptive strategies (using arbitrary measurable auxiliary randomness),
  deterministic strategies, the induced completion time in $\mathbb{N}^\infty$, expected completion
  time in $[0, \infty]$, and the optimal value $v_n = \inf_S T_S(n)$, together with $n \le v_n$.
- `RepStrategy n`, `DetRepStrategy n`, `repStateSeq`, `repCompletionTime`, `repExpectedTime`,
  `optimalRepValue`: the with-replacement counterparts and $v_n^{\mathrm{rep}} \ge n$.
- `strategyFiltration`, `stateSeqHist`, `indep_eval_strategyFiltration`: canonical filtration and
  step-independence bridge for adaptive play.

## Main declarations

- `Papers.arxiv_2606_32015.PartialArray`, `Papers.arxiv_2606_32015.Move`,
  `Papers.arxiv_2606_32015.IsOneStepUpdate`, `Papers.arxiv_2606_32015.unif01`,
  `Papers.arxiv_2606_32015.sampleLaw`, `Papers.arxiv_2606_32015.Strategy`,
  `Papers.arxiv_2606_32015.DetStrategy`, `Papers.arxiv_2606_32015.completionTime`,
  `Papers.arxiv_2606_32015.expectedTime`, `Papers.arxiv_2606_32015.optimalValue`,
  `Papers.arxiv_2606_32015.RepStrategy`, `Papers.arxiv_2606_32015.DetRepStrategy`,
  `Papers.arxiv_2606_32015.repCompletionTime`, `Papers.arxiv_2606_32015.repExpectedTime`,
  `Papers.arxiv_2606_32015.optimalRepValue`, `Papers.arxiv_2606_32015.natCast_le_optimalValue`,
  `Papers.arxiv_2606_32015.natCast_le_optimalRepValue`.

## Source correspondence

Corresponds to the formal problem setup in `main.tex`
(`arXiv:2606.32015v1`, Section 1 and Section 1.1).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2606_32015

/-! ### Partial Array States and Moves -/

/-- A partial array state of length `n` with entries in `[0, 1] ∪ {*}` whose occupied entries
are nondecreasing from left to right. -/
@[ext]
structure PartialArray (n : ℕ) where
  /-- Coordinate values, where `none` represents an empty cell `*`. -/
  entries : Fin n → Option ℝ
  /-- Every occupied entry lies in `[0, 1]`. -/
  mem_Icc : ∀ i x, entries i = some x → x ∈ Icc (0 : ℝ) 1
  /-- Occupied entries are nondecreasing from left to right. -/
  monotone : ∀ ⦃i j : Fin n⦄, i < j → ∀ x y, entries i = some x → entries j = some y → x ≤ y

namespace PartialArray

variable {n : ℕ}

/-- Canonical coordinatewise encoding of a partial array into `Fin n → Bool × ℝ` used to endow
`PartialArray n` with its standard Borel measurable structure. -/
def toBoolReal (a : PartialArray n) (i : Fin n) : Bool × ℝ :=
  ((a.entries i).isSome, (a.entries i).getD 0)

lemma toBoolReal_def (a : PartialArray n) (i : Fin n) :
    a.toBoolReal i = ((a.entries i).isSome, (a.entries i).getD 0) := rfl

lemma toBoolReal_injective : Function.Injective (toBoolReal (n := n)) := by
  intro a b hab
  ext i
  have hi := congrFun hab i
  simp only [toBoolReal_def, Prod.mk.injEq] at hi
  cases ha : a.entries i <;> cases hb : b.entries i <;> simp_all

instance instMeasurableSpacePartialArray : MeasurableSpace (PartialArray n) :=
  MeasurableSpace.comap toBoolReal inferInstance

lemma measurable_toBoolReal : Measurable (toBoolReal (n := n)) :=
  measurable_iff_comap_le.mpr le_rfl

lemma measurable_iff_toBoolReal {α : Type*} [MeasurableSpace α] {f : α → PartialArray n} :
    Measurable f ↔ ∀ i : Fin n,
      Measurable (fun x ↦ ((f x).entries i).isSome) ∧
        Measurable (fun x ↦ ((f x).entries i).getD 0) := by
  have hcomp : Measurable (toBoolReal (n := n) ∘ f) ↔ Measurable f := by
    refine ⟨fun h ↦ measurable_iff_comap_le.mpr ?_, fun h ↦ measurable_toBoolReal.comp h⟩
    change MeasurableSpace.comap f (MeasurableSpace.comap (toBoolReal (n := n)) inferInstance) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp h
  rw [← hcomp, measurable_pi_iff]
  refine forall_congr' fun i ↦ ?_
  exact measurable_fun_prod

/-- The all-empty partial array state of length `n`. -/
def empty (n : ℕ) : PartialArray n where
  entries := fun _ ↦ none
  mem_Icc := fun _ _ h ↦ by simp at h
  monotone := fun _ _ _ _ _ h ↦ by simp at h

@[simp, grind =]
lemma empty_entries (n : ℕ) (i : Fin n) : (empty n).entries i = none := rfl

/-- Predicate asserting that all `n` coordinates of `a` are occupied. -/
def isComplete (a : PartialArray n) : Prop :=
  ∀ i : Fin n, (a.entries i).isSome = true

lemma isComplete_def (a : PartialArray n) :
    a.isComplete = ∀ i : Fin n, (a.entries i).isSome = true := rfl

@[simp, grind =]
lemma isComplete_iff (a : PartialArray n) :
    a.isComplete ↔ ∀ i : Fin n, (a.entries i).isSome = true := Iff.rfl

instance (a : PartialArray n) : Decidable a.isComplete :=
  inferInstanceAs (Decidable (∀ i : Fin n, (a.entries i).isSome = true))

lemma isComplete_iff_forall_ne_none (a : PartialArray n) :
    a.isComplete ↔ ∀ i : Fin n, a.entries i ≠ none := by
  simp [isComplete_iff, Option.isSome_iff_ne_none]

lemma measurableSet_isComplete : MeasurableSet {a : PartialArray n | a.isComplete} := by
  rw [show {a : PartialArray n | a.isComplete} =
      ⋂ i : Fin n, (fun a : PartialArray n ↦ (a.entries i).isSome) ⁻¹' {true} by
    ext a; simp [isComplete_iff]]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hm : Measurable (fun a : PartialArray n ↦ (a.entries i).isSome) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_toBoolReal)
  exact hm (measurableSet_singleton true)

/-- The number of occupied coordinates in `a`. -/
def filledCount (a : PartialArray n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (a.entries i).isSome).card

lemma filledCount_def (a : PartialArray n) :
    a.filledCount = (Finset.univ.filter fun i : Fin n ↦ (a.entries i).isSome).card := rfl

lemma filledCount_le (a : PartialArray n) : a.filledCount ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

lemma isComplete_iff_filledCount (a : PartialArray n) :
    a.isComplete ↔ a.filledCount = n := by
  rw [isComplete_iff, filledCount_def]
  have hlen : n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
  conv_rhs => rhs; rw [hlen]
  rw [Finset.card_filter_eq_iff]
  simp

@[simp]
lemma filledCount_empty (n : ℕ) : (empty n).filledCount = 0 := by
  simp [filledCount_def]

/-- The number of empty coordinates in `a`. -/
def emptyCount (a : PartialArray n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (a.entries i).isNone).card

lemma emptyCount_def (a : PartialArray n) :
    a.emptyCount = (Finset.univ.filter fun i : Fin n ↦ (a.entries i).isNone).card := rfl

lemma filledCount_add_emptyCount (a : PartialArray n) :
    a.filledCount + a.emptyCount = n := by
  rw [filledCount_def, emptyCount_def]
  have hcompl : (Finset.univ.filter fun i : Fin n ↦ (a.entries i).isNone) =
      (Finset.univ.filter fun i : Fin n ↦ (a.entries i).isSome)ᶜ := by
    ext i; simp
  rw [hcompl, Finset.card_add_card_compl]
  simp

end PartialArray

/-- A single-step player action in the online array completion game: either discard the current
sample or place it at coordinate `pos`. -/
inductive Move (n : ℕ) where
  | discard
  | place (pos : Fin n)
  deriving DecidableEq

namespace Move

instance instFintype (n : ℕ) : Fintype (Move n) where
  elems := insert discard (Finset.univ.map ⟨place, fun _ _ h ↦ by cases h; rfl⟩)
  complete x := by
    cases x with
    | discard => simp
    | place p =>
      refine Finset.mem_insert_of_mem ?_
      rw [Finset.mem_map]
      exact ⟨p, Finset.mem_univ p, rfl⟩

instance instMeasurableSpace (n : ℕ) : MeasurableSpace (Move n) := ⊤

instance instMeasurableSingletonClass (n : ℕ) : MeasurableSingletonClass (Move n) :=
  ⟨fun _ ↦ trivial⟩

end Move

namespace PartialArray

variable {n : ℕ}

/-- Monotonicity check for placing value `x` at coordinate `j` in partial array `a` (used for both
without-replacement and with-replacement placements). -/
def CanPlaceAt (a : PartialArray n) (x : ℝ) (j : Fin n) : Prop :=
  x ∈ Icc (0 : ℝ) 1 ∧
    (∀ i : Fin n, i < j → ∀ y, a.entries i = some y → y ≤ x) ∧
    (∀ k : Fin n, j < k → ∀ z, a.entries k = some z → x ≤ z)

lemma canPlaceAt_def (a : PartialArray n) (x : ℝ) (j : Fin n) :
    a.CanPlaceAt x j = (x ∈ Icc (0 : ℝ) 1 ∧
      (∀ i : Fin n, i < j → ∀ y, a.entries i = some y → y ≤ x) ∧
      (∀ k : Fin n, j < k → ∀ z, a.entries k = some z → x ≤ z)) := rfl

lemma canPlaceAt_iff (a : PartialArray n) (x : ℝ) (j : Fin n) :
    a.CanPlaceAt x j ↔
      (0 ≤ x ∧ x ≤ 1) ∧
      (∀ i : Fin n, i < j → (a.entries i).isSome → (a.entries i).getD 0 ≤ x) ∧
      (∀ k : Fin n, j < k → (a.entries k).isSome → x ≤ (a.entries k).getD 0) := by
  simp only [canPlaceAt_def]
  constructor
  · rintro ⟨hx, hl, hr⟩
    refine ⟨hx, fun i hij hi ↦ ?_, fun k hjk hk ↦ ?_⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hi
      simpa [hy] using hl i hij y hy
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hk
      simpa [hz] using hr k hjk z hz
  · rintro ⟨hx, hl, hr⟩
    refine ⟨hx, fun i hij y hy ↦ ?_, fun k hjk z hz ↦ ?_⟩
    · simpa [hy] using hl i hij (by simp [hy])
    · simpa [hz] using hr k hjk (by simp [hz])

noncomputable instance (a : PartialArray n) (x : ℝ) (j : Fin n) : Decidable (a.CanPlaceAt x j) :=
  decidable_of_iff _ (a.canPlaceAt_iff x j).symm

/-- Predicate stating that `mv` is a legal without-replacement move from `a` upon seeing `x`. -/
def IsLegalMove (a : PartialArray n) (x : ℝ) (mv : Move n) : Prop :=
  match mv with
  | .discard => True
  | .place j => a.entries j = none ∧ a.CanPlaceAt x j

@[simp]
lemma isLegalMove_discard (a : PartialArray n) (x : ℝ) :
    a.IsLegalMove x .discard := trivial

@[simp]
lemma isLegalMove_place (a : PartialArray n) (x : ℝ) (j : Fin n) :
    a.IsLegalMove x (.place j) ↔ a.entries j = none ∧ a.CanPlaceAt x j := Iff.rfl

/-- Predicate stating that `mv` is a legal with-replacement move from `a` upon seeing `x`. -/
def IsLegalRepMove (a : PartialArray n) (x : ℝ) (mv : Move n) : Prop :=
  match mv with
  | .discard => True
  | .place j => a.CanPlaceAt x j

@[simp]
lemma isLegalRepMove_discard (a : PartialArray n) (x : ℝ) :
    a.IsLegalRepMove x .discard := trivial

@[simp]
lemma isLegalRepMove_place (a : PartialArray n) (x : ℝ) (j : Fin n) :
    a.IsLegalRepMove x (.place j) ↔ a.CanPlaceAt x j := Iff.rfl

/-- Unconditionally place `x` at coordinate `j` in `a` given `a.CanPlaceAt x j`. -/
def place (a : PartialArray n) (x : ℝ) (j : Fin n) (h : a.CanPlaceAt x j) : PartialArray n where
  entries := Function.update a.entries j (some x)
  mem_Icc i y hy := by
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, Option.some.injEq] at hy
      exact hy ▸ h.1
    · rw [Function.update_of_ne hij] at hy
      exact a.mem_Icc i y hy
  monotone i k hik y z hy hz := by
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self, Option.some.injEq] at hy
      rw [Function.update_of_ne hik.ne'] at hz
      exact hy ▸ h.2.2 k hik z hz
    · by_cases hk : k = j
      · subst hk
        rw [Function.update_of_ne hi] at hy
        simp only [Function.update_self, Option.some.injEq] at hz
        exact hz ▸ h.2.1 i hik y hy
      · rw [Function.update_of_ne hi] at hy
        rw [Function.update_of_ne hk] at hz
        exact a.monotone hik y z hy hz

@[simp, grind =]
lemma place_entries (a : PartialArray n) (x : ℝ) (j : Fin n) (h : a.CanPlaceAt x j) :
    (a.place x j h).entries = Function.update a.entries j (some x) := rfl

/-- Totalized transition function for the without-replacement game: performs `mv` if it is a legal
without-replacement move from `a` on sample `x`, and leaves `a` unchanged otherwise. -/
noncomputable def applyMove (a : PartialArray n) (x : ℝ) (mv : Move n) : PartialArray n :=
  match mv with
  | .discard => a
  | .place j =>
      if h : a.entries j = none ∧ a.CanPlaceAt x j then a.place x j h.2 else a

/-- Totalized transition function for the with-replacement game: performs `mv` if it is a legal
with-replacement move from `a` on sample `x`, and leaves `a` unchanged otherwise. -/
noncomputable def applyRepMove (a : PartialArray n) (x : ℝ) (mv : Move n) : PartialArray n :=
  match mv with
  | .discard => a
  | .place j =>
      if h : a.CanPlaceAt x j then a.place x j h else a

lemma applyMove_of_legal {a : PartialArray n} {x : ℝ} {j : Fin n}
    (h1 : a.entries j = none) (h2 : a.CanPlaceAt x j) :
    a.applyMove x (.place j) = a.place x j h2 := by
  simp [applyMove, h1, h2]

lemma applyRepMove_of_legal {a : PartialArray n} {x : ℝ} {j : Fin n}
    (h : a.CanPlaceAt x j) :
    a.applyRepMove x (.place j) = a.place x j h := by
  simp [applyRepMove, h]

lemma applyMove_discard (a : PartialArray n) (x : ℝ) : a.applyMove x .discard = a := rfl
lemma applyRepMove_discard (a : PartialArray n) (x : ℝ) : a.applyRepMove x .discard = a := rfl

lemma filledCount_place_of_none {a : PartialArray n} {x : ℝ} {j : Fin n}
    (hj : a.entries j = none) (h : a.CanPlaceAt x j) :
    (a.place x j h).filledCount = a.filledCount + 1 := by
  have hset : (Finset.univ.filter fun i : Fin n ↦ ((a.place x j h).entries i).isSome) =
      insert j (Finset.univ.filter fun i : Fin n ↦ (a.entries i).isSome) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [place_entries]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hjnot : j ∉ Finset.univ.filter fun i : Fin n ↦ (a.entries i).isSome := by
    simp [hj]
  rw [filledCount_def, hset, Finset.card_insert_of_notMem hjnot, filledCount_def]

lemma filledCount_applyMove_le (a : PartialArray n) (x : ℝ) (mv : Move n) :
    (a.applyMove x mv).filledCount ≤ a.filledCount + 1 := by
  cases mv with
  | discard => simp [applyMove]
  | place j =>
    dsimp only [applyMove]
    split_ifs with h
    · rw [filledCount_place_of_none h.1 h.2]
    · exact Nat.le_succ _

lemma filledCount_applyRepMove_le (a : PartialArray n) (x : ℝ) (mv : Move n) :
    (a.applyRepMove x mv).filledCount ≤ a.filledCount + 1 := by
  cases mv with
  | discard => simp [applyRepMove]
  | place j =>
    dsimp only [applyRepMove]
    split_ifs with h
    · simp only [filledCount_def, place_entries]
      have hsub : (Finset.univ.filter fun i : Fin n ↦
          (Function.update a.entries j (some x) i).isSome) ⊆
          insert j (Finset.univ.filter fun i : Fin n ↦ (a.entries i).isSome) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
        by_cases hij : i = j
        · exact Or.inl hij
        · exact Or.inr (by simpa [Function.update_of_ne hij] using hi)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · exact Nat.le_succ _

lemma isComplete_applyMove {a : PartialArray n} {x : ℝ} {mv : Move n}
    (ha : a.isComplete) : (a.applyMove x mv).isComplete := by
  cases mv with
  | discard => exact ha
  | place j =>
    dsimp only [applyMove]
    split_ifs with h
    · rw [isComplete_iff_forall_ne_none] at ha
      exact (ha j h.1).elim
    · exact ha

lemma isComplete_applyRepMove {a : PartialArray n} {x : ℝ} {mv : Move n}
    (ha : a.isComplete) : (a.applyRepMove x mv).isComplete := by
  cases mv with
  | discard => exact ha
  | place j =>
    dsimp only [applyRepMove]
    split_ifs with h
    · intro i
      by_cases hij : i = j
      · subst hij; simp
      · simpa [Function.update_of_ne hij] using ha i
    · exact ha

/-- Single-step without-replacement update relation: either `a' = a` (discard) or `a'` places `x`
into a single previously empty coordinate of `a`. -/
def IsOneStepUpdate (a : PartialArray n) (x : ℝ) (a' : PartialArray n) : Prop :=
  a' = a ∨ ∃ j : Fin n, a.entries j = none ∧ x ∈ Icc (0 : ℝ) 1 ∧
    a'.entries = Function.update a.entries j (some x)

lemma isOneStepUpdate_def (a : PartialArray n) (x : ℝ) (a' : PartialArray n) :
    IsOneStepUpdate a x a' ↔
      a' = a ∨ ∃ j : Fin n, a.entries j = none ∧ x ∈ Icc (0 : ℝ) 1 ∧
        a'.entries = Function.update a.entries j (some x) := Iff.rfl

lemma isOneStepUpdate_applyMove (a : PartialArray n) (x : ℝ) (mv : Move n) :
    IsOneStepUpdate a x (a.applyMove x mv) := by
  cases mv with
  | discard => exact Or.inl rfl
  | place j =>
    dsimp only [applyMove]
    split_ifs with h
    · exact Or.inr ⟨j, h.1, h.2.1, rfl⟩
    · exact Or.inl rfl

end PartialArray

/-! ### Uniform Sample Space and Online Strategies -/

section SampleMeasure

/-- The standard $\mathrm{Unif}[0, 1]$ probability measure on `ℝ`, realized via
`TauCeti.Probability.uniformMeasure 0 1` (supported on `(0, 1] ⊆ [0, 1]`). -/
noncomputable def unif01 : Measure ℝ :=
  TauCeti.Probability.uniformMeasure 0 1

lemma unif01_def : unif01 = TauCeti.Probability.uniformMeasure 0 1 := rfl

instance instIsProbabilityMeasureUnif01 : IsProbabilityMeasure unif01 :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one

instance instNullSingletonClassUnif01 : NullSingletonClass unif01 := by
  have h : unif01 = volume.restrict (Ioc (0 : ℝ) 1) := by
    rw [unif01_def, TauCeti.Probability.uniformMeasure_eq_smul]
    simp
  rw [h]
  exact ⟨fun x ↦
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans Real.volume_singleton.le)⟩

lemma ae_mem_Icc_unif01 : ∀ᵐ x ∂unif01, x ∈ Icc (0 : ℝ) 1 := by
  rw [unif01_def, TauCeti.Probability.uniformMeasure_eq_smul]
  have h1 : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by norm_num
  rw [h1, one_smul, ae_iff]
  have hsub : {x : ℝ | x ∉ Icc (0 : ℝ) 1} ∩ Ioc (0 : ℝ) 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ioc, mem_empty_iff_false, iff_false]
    intro ⟨h, h0, h1'⟩
    exact h ⟨h0.le, h1'⟩
  rw [Measure.restrict_apply' measurableSet_Ioc, hsub, measure_empty]

lemma unif01_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (_hab : a ≤ b) :
    unif01 (Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [unif01_def, TauCeti.Probability.uniformMeasure_apply]
  have hlen : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by norm_num
  have hinter : Ioc a b ∩ Ioc (0 : ℝ) 1 = Ioc a b := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, and_iff_left_iff_imp]
    intro hx
    exact ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  rw [hlen, one_mul, hinter, Real.volume_Ioc]

lemma unif01_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    unif01 (Icc a b) = ENNReal.ofReal (b - a) := by
  have heq : Icc a b = Ioc a b ∪ {a} := by
    ext x
    simp only [mem_Icc, mem_union, mem_Ioc, mem_singleton_iff]
    constructor
    · intro h
      rcases h.1.eq_or_lt with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hlt, h.2⟩
    · rintro (h | rfl)
      · exact ⟨h.1.le, h.2⟩
      · exact ⟨le_rfl, hab⟩
  have hle : unif01 (Icc a b) ≤ unif01 (Ioc a b) + unif01 {a} := by
    rw [heq]; exact measure_union_le _ _
  simp only [measure_singleton, add_zero] at hle
  exact le_antisymm (hle.trans_eq (unif01_Ioc ha hb hab))
    ((unif01_Ioc ha hb hab).symm.trans_le (measure_mono Ioc_subset_Icc_self))

lemma unif01_real_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    unif01.real (Icc a b) = b - a := by
  rw [measureReal_def, unif01_Icc ha hb hab, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

lemma unif01_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    unif01 (Ico a b) = ENNReal.ofReal (b - a) := by
  have heq : Icc a b = Ico a b ∪ {b} := by
    ext x
    simp only [mem_Icc, mem_union, mem_Ico, mem_singleton_iff]
    constructor
    · intro h
      rcases h.2.eq_or_lt with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨h.1, hlt⟩
    · rintro (h | rfl)
      · exact ⟨h.1, h.2.le⟩
      · exact ⟨hab, le_rfl⟩
  have hle : unif01 (Icc a b) ≤ unif01 (Ico a b) + unif01 {b} := by
    rw [heq]; exact measure_union_le _ _
  simp only [measure_singleton, add_zero] at hle
  exact le_antisymm ((measure_mono Ico_subset_Icc_self).trans_eq (unif01_Icc ha hb hab))
    ((unif01_Icc ha hb hab).symm.trans_le hle)

lemma unif01_real_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    unif01.real (Ico a b) = b - a := by
  rw [measureReal_def, unif01_Ico ha hb hab, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

lemma unif01_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    unif01 (Ioo a b) = ENNReal.ofReal (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have heq' : Ioc a b = Ioo a b ∪ {b} := by
      ext x
      simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · intro h
        rcases h.2.eq_or_lt with rfl | hx
        · exact Or.inr rfl
        · exact Or.inl ⟨h.1, hx⟩
      · rintro (h | rfl)
        · exact ⟨h.1, h.2.le⟩
        · exact ⟨hlt, le_rfl⟩
    have hle : unif01 (Ioc a b) ≤ unif01 (Ioo a b) + unif01 {b} := by
      rw [heq']; exact measure_union_le _ _
    simp only [measure_singleton, add_zero] at hle
    exact le_antisymm ((measure_mono Ioo_subset_Ioc_self).trans_eq (unif01_Ioc ha hb hab))
      ((unif01_Ioc ha hb hab).symm.trans_le hle)

lemma unif01_Icc_zero_one : unif01 (Icc (0 : ℝ) 1) = 1 := by
  rw [unif01_Icc le_rfl le_rfl zero_le_one]; norm_num

/-- The canonical i.i.d. $\mathrm{Unif}[0, 1]$ sample sequence law on `ℕ → ℝ`. -/
noncomputable def sampleLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ unif01

lemma sampleLaw_def : sampleLaw = Measure.infinitePi fun _ : ℕ ↦ unif01 := rfl

instance instIsProbabilityMeasureSampleLaw : IsProbabilityMeasure sampleLaw := by
  rw [sampleLaw_def]
  infer_instance

end SampleMeasure

/-- A possibly randomized adaptive strategy for the without-replacement online monotone array
completion game of length `n`. It carries a probability space `(Υ, ν)` of auxiliary randomness
and measurable history-dependent move choices `decide t u hist x`. -/
structure Strategy (n : ℕ) where
  /-- Auxiliary randomness space. -/
  Υ : Type
  /-- Measurable structure on `Υ`. -/
  [mΥ : MeasurableSpace Υ]
  /-- Law of the auxiliary randomness. -/
  ν : Measure Υ
  /-- `ν` is a probability measure. -/
  [hν : IsProbabilityMeasure ν]
  /-- Decision rule at step `t` given auxiliary seed `u`, past samples `hist`, and current `x`. -/
  decide : ∀ t : ℕ, Υ → (Fin t → ℝ) → ℝ → Move n
  /-- Joint measurability of the decision rule at step `t`. -/
  measurable_decide : ∀ t : ℕ,
    Measurable (fun p : Υ × (Fin t → ℝ) × ℝ ↦ decide t p.1 p.2.1 p.2.2)

attribute [instance] Strategy.mΥ Strategy.hν

/-- A deterministic adaptive strategy for the without-replacement online monotone array completion
game of length `n`. -/
structure DetStrategy (n : ℕ) where
  /-- Decision rule at step `t` given past samples `hist` and current sample `x`. -/
  decide : ∀ t : ℕ, (Fin t → ℝ) → ℝ → Move n
  /-- Joint measurability of the decision rule at step `t`. -/
  measurable_decide : ∀ t : ℕ,
    Measurable (fun p : (Fin t → ℝ) × ℝ ↦ decide t p.1 p.2)

/-- Embed a deterministic strategy as a randomized strategy with trivial auxiliary randomness. -/
noncomputable def DetStrategy.toStrategy {n : ℕ} (D : DetStrategy n) : Strategy n where
  Υ := Unit
  ν := Measure.dirac ()
  decide t _ hist x := D.decide t hist x
  measurable_decide t := (D.measurable_decide t).comp measurable_snd

/-- A possibly randomized adaptive strategy for the with-replacement online monotone array
completion game of length `n`. -/
structure RepStrategy (n : ℕ) where
  /-- Auxiliary randomness space. -/
  Υ : Type
  /-- Measurable structure on `Υ`. -/
  [mΥ : MeasurableSpace Υ]
  /-- Law of the auxiliary randomness. -/
  ν : Measure Υ
  /-- `ν` is a probability measure. -/
  [hν : IsProbabilityMeasure ν]
  /-- Decision rule at step `t` given auxiliary seed `u`, past samples `hist`, and current `x`. -/
  decide : ∀ t : ℕ, Υ → (Fin t → ℝ) → ℝ → Move n
  /-- Joint measurability of the decision rule at step `t`. -/
  measurable_decide : ∀ t : ℕ,
    Measurable (fun p : Υ × (Fin t → ℝ) × ℝ ↦ decide t p.1 p.2.1 p.2.2)

attribute [instance] RepStrategy.mΥ RepStrategy.hν

/-- A deterministic adaptive strategy for the with-replacement game of length `n`. -/
structure DetRepStrategy (n : ℕ) where
  /-- Decision rule at step `t` given past samples `hist` and current sample `x`. -/
  decide : ∀ t : ℕ, (Fin t → ℝ) → ℝ → Move n
  /-- Joint measurability of the decision rule at step `t`. -/
  measurable_decide : ∀ t : ℕ,
    Measurable (fun p : (Fin t → ℝ) × ℝ ↦ decide t p.1 p.2)

/-- Embed a deterministic with-replacement strategy as a randomized one. -/
noncomputable def DetRepStrategy.toStrategy {n : ℕ} (D : DetRepStrategy n) : RepStrategy n where
  Υ := Unit
  ν := Measure.dirac ()
  decide t _ hist x := D.decide t hist x
  measurable_decide t := (D.measurable_decide t).comp measurable_snd

section Dynamics

variable {n : ℕ}

/-- Prefix restriction `Fin t → ℝ` of an infinite sample sequence `ℕ → ℝ`. -/
def prefixHist (t : ℕ) (x : ℕ → ℝ) : Fin t → ℝ :=
  fun i ↦ x i.val

lemma prefixHist_def (t : ℕ) (x : ℕ → ℝ) : prefixHist t x = fun i : Fin t ↦ x i.val := rfl

@[simp, grind =]
lemma prefixHist_apply (t : ℕ) (x : ℕ → ℝ) (i : Fin t) : prefixHist t x i = x i.val := rfl

lemma measurable_prefixHist (t : ℕ) : Measurable (prefixHist t) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val

/-- The partial array state reached by without-replacement strategy `S` after `t` steps on
auxiliary seed `u` and sample trajectory `x`. -/
noncomputable def stateSeq (S : Strategy n) : ℕ → S.Υ → (ℕ → ℝ) → PartialArray n
  | 0, _, _ => PartialArray.empty n
  | t + 1, u, x =>
      (stateSeq S t u x).applyMove (x t) (S.decide t u (prefixHist t x) (x t))

@[simp]
lemma stateSeq_zero (S : Strategy n) (u : S.Υ) (x : ℕ → ℝ) :
    stateSeq S 0 u x = PartialArray.empty n := rfl

lemma stateSeq_succ (S : Strategy n) (t : ℕ) (u : S.Υ) (x : ℕ → ℝ) :
    stateSeq S (t + 1) u x =
      (stateSeq S t u x).applyMove (x t) (S.decide t u (prefixHist t x) (x t)) := rfl

lemma isOneStepUpdate_stateSeq (S : Strategy n) (t : ℕ) (u : S.Υ) (x : ℕ → ℝ) :
    PartialArray.IsOneStepUpdate (stateSeq S t u x) (x t) (stateSeq S (t + 1) u x) :=
  PartialArray.isOneStepUpdate_applyMove _ _ _

lemma filledCount_stateSeq_le (S : Strategy n) (t : ℕ) (u : S.Υ) (x : ℕ → ℝ) :
    (stateSeq S t u x).filledCount ≤ t := by
  induction t with
  | zero => simp [stateSeq_zero]
  | succ t ih =>
    rw [stateSeq_succ]
    exact (PartialArray.filledCount_applyMove_le _ _ _).trans (Nat.add_le_add_right ih 1)

lemma isComplete_stateSeq_mono (S : Strategy n) {s t : ℕ} (hst : s ≤ t) (u : S.Υ) (x : ℕ → ℝ)
    (hs : (stateSeq S s u x).isComplete) : (stateSeq S t u x).isComplete := by
  induction hst with
  | refl => exact hs
  | step _ ih =>
    rw [stateSeq_succ]
    exact PartialArray.isComplete_applyMove ih

/-- The partial array state reached by with-replacement strategy `S` after `t` steps. -/
noncomputable def repStateSeq (S : RepStrategy n) : ℕ → S.Υ → (ℕ → ℝ) → PartialArray n
  | 0, _, _ => PartialArray.empty n
  | t + 1, u, x =>
      (repStateSeq S t u x).applyRepMove (x t) (S.decide t u (prefixHist t x) (x t))

@[simp]
lemma repStateSeq_zero (S : RepStrategy n) (u : S.Υ) (x : ℕ → ℝ) :
    repStateSeq S 0 u x = PartialArray.empty n := rfl

lemma repStateSeq_succ (S : RepStrategy n) (t : ℕ) (u : S.Υ) (x : ℕ → ℝ) :
    repStateSeq S (t + 1) u x =
      (repStateSeq S t u x).applyRepMove (x t) (S.decide t u (prefixHist t x) (x t)) := rfl

lemma filledCount_repStateSeq_le (S : RepStrategy n) (t : ℕ) (u : S.Υ) (x : ℕ → ℝ) :
    (repStateSeq S t u x).filledCount ≤ t := by
  induction t with
  | zero => simp [repStateSeq_zero]
  | succ t ih =>
    rw [repStateSeq_succ]
    exact (PartialArray.filledCount_applyRepMove_le _ _ _).trans (Nat.add_le_add_right ih 1)

lemma isComplete_repStateSeq_mono (S : RepStrategy n) {s t : ℕ} (hst : s ≤ t) (u : S.Υ)
    (x : ℕ → ℝ) (hs : (repStateSeq S s u x).isComplete) : (repStateSeq S t u x).isComplete := by
  induction hst with
  | refl => exact hs
  | step _ ih =>
    rw [repStateSeq_succ]
    exact PartialArray.isComplete_applyRepMove ih

/-- The natural filtration `ℱ_t = σ(u, x_0, ..., x_{t-1})` on `Υ × (ℕ → ℝ)`. -/
def strategyFiltration (Υ : Type*) [MeasurableSpace Υ] :
    Filtration ℕ (inferInstance : MeasurableSpace (Υ × (ℕ → ℝ))) where
  seq t := MeasurableSpace.comap
    (fun z : Υ × (ℕ → ℝ) ↦ (z.1, prefixHist t z.2)) inferInstance
  mono' s t hst := by
    let proj : Υ × (Fin t → ℝ) → Υ × (Fin s → ℝ) :=
      fun p ↦ (p.1, fun i : Fin s ↦ p.2 (Fin.castLE hst i))
    have hproj : Measurable proj := measurable_fst.prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp measurable_snd)
    have h1 : @Measurable (Υ × (ℕ → ℝ)) (Υ × (Fin t → ℝ))
        (MeasurableSpace.comap (fun z : Υ × (ℕ → ℝ) ↦ (z.1, prefixHist t z.2)) inferInstance)
        inferInstance (fun z : Υ × (ℕ → ℝ) ↦ (z.1, prefixHist t z.2)) :=
      Measurable.of_comap_le le_rfl
    exact (hproj.comp h1).comap_le
  le' t := (measurable_fst.prodMk ((measurable_prefixHist t).comp measurable_snd)).comap_le

private lemma measurableSet_canPlaceAt_comp {α : Type*} [MeasurableSpace α]
    {a : α → PartialArray n} {x : α → ℝ}
    (ha : Measurable a) (hx : Measurable x) (j : Fin n) :
    MeasurableSet {z | (a z).CanPlaceAt (x z) j} := by
  rw [PartialArray.measurable_iff_toBoolReal] at ha
  have hm_isSome : ∀ k : Fin n, Measurable (fun z ↦ ((a z).entries k).isSome) := fun k ↦ (ha k).1
  have hm_getD : ∀ k : Fin n, Measurable (fun z ↦ ((a z).entries k).getD 0) := fun k ↦ (ha k).2
  have hset : {z | (a z).CanPlaceAt (x z) j} =
      ({z | 0 ≤ x z} ∩ {z | x z ≤ 1}) ∩
      ((⋂ k : Fin n, ⋂ (_ : k < j),
        ({z | ((a z).entries k).isSome = false} ∪ {z | ((a z).entries k).getD 0 ≤ x z})) ∩
      (⋂ k : Fin n, ⋂ (_ : j < k),
        ({z | ((a z).entries k).isSome = false} ∪ {z | x z ≤ ((a z).entries k).getD 0}))) := by
    ext z
    simp only [mem_ofPred_eq, PartialArray.canPlaceAt_iff, mem_inter_iff, mem_iInter,
      mem_union, Bool.eq_false_iff, imp_iff_not_or]
  rw [hset]
  refine ((measurableSet_le measurable_const hx).inter (measurableSet_le hx measurable_const)).inter
    ((MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_).inter
     (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_))
  · exact ((hm_isSome k) (measurableSet_singleton false)).union
      (measurableSet_le (hm_getD k) hx)
  · exact ((hm_isSome k) (measurableSet_singleton false)).union
      (measurableSet_le hx (hm_getD k))

private lemma measurable_applyMove_comp {α : Type*} [MeasurableSpace α]
    {a : α → PartialArray n} {x : α → ℝ} {mv : α → Move n}
    (ha : Measurable a) (hx : Measurable x) (hmv : Measurable mv) :
    Measurable (fun z ↦ (a z).applyMove (x z) (mv z)) := by
  have ha' := PartialArray.measurable_iff_toBoolReal.mp ha
  rw [PartialArray.measurable_iff_toBoolReal]
  intro i
  have hm_isSome : ∀ k : Fin n, Measurable (fun z ↦ ((a z).entries k).isSome) := fun k ↦ (ha' k).1
  have hm_getD : ∀ k : Fin n, Measurable (fun z ↦ ((a z).entries k).getD 0) := fun k ↦ (ha' k).2
  have hnone : MeasurableSet {z | (a z).entries i = none} := by
    have hs : {z | (a z).entries i = none} = (fun z ↦ ((a z).entries i).isSome) ⁻¹' {false} := by
      ext z; simp [Option.isSome_eq_false_iff]
    rw [hs]; exact (hm_isSome i) (measurableSet_singleton false)
  have hm_hit : MeasurableSet {z | mv z = Move.place i ∧
      (a z).entries i = none ∧ (a z).CanPlaceAt (x z) i} :=
    (hmv (measurableSet_singleton (Move.place i))).inter
      (hnone.inter (measurableSet_canPlaceAt_comp ha hx i))
  constructor
  · have heq : (fun z ↦ (((a z).applyMove (x z) (mv z)).entries i).isSome) =
        fun z ↦ if mv z = Move.place i ∧ (a z).entries i = none ∧ (a z).CanPlaceAt (x z) i
          then true else ((a z).entries i).isSome := by
      funext z
      cases mv z with
      | discard => simp [PartialArray.applyMove]
      | place j =>
        by_cases hij : i = j
        · subst hij
          by_cases hleg : (a z).entries i = none ∧ (a z).CanPlaceAt (x z) i <;>
            simp [PartialArray.applyMove, hleg]
        · by_cases hleg : (a z).entries j = none ∧ (a z).CanPlaceAt (x z) j <;>
            simp [PartialArray.applyMove, hleg, hij, Ne.symm hij]
    rw [heq]
    exact Measurable.ite hm_hit measurable_const (hm_isSome i)
  · have heq : (fun z ↦ (((a z).applyMove (x z) (mv z)).entries i).getD 0) =
        fun z ↦ if mv z = Move.place i ∧ (a z).entries i = none ∧ (a z).CanPlaceAt (x z) i
          then x z else ((a z).entries i).getD 0 := by
      funext z
      cases mv z with
      | discard => simp [PartialArray.applyMove]
      | place j =>
        by_cases hij : i = j
        · subst hij
          by_cases hleg : (a z).entries i = none ∧ (a z).CanPlaceAt (x z) i <;>
            simp [PartialArray.applyMove, hleg]
        · by_cases hleg : (a z).entries j = none ∧ (a z).CanPlaceAt (x z) j <;>
            simp [PartialArray.applyMove, hleg, hij, Ne.symm hij]
    rw [heq]
    exact Measurable.ite hm_hit hx (hm_getD i)

private lemma measurable_applyRepMove_comp {α : Type*} [MeasurableSpace α]
    {a : α → PartialArray n} {x : α → ℝ} {mv : α → Move n}
    (ha : Measurable a) (hx : Measurable x) (hmv : Measurable mv) :
    Measurable (fun z ↦ (a z).applyRepMove (x z) (mv z)) := by
  have ha' := PartialArray.measurable_iff_toBoolReal.mp ha
  rw [PartialArray.measurable_iff_toBoolReal]
  intro i
  have hm_isSome : ∀ k : Fin n, Measurable (fun z ↦ ((a z).entries k).isSome) := fun k ↦ (ha' k).1
  have hm_getD : ∀ k : Fin n, Measurable (fun z ↦ ((a z).entries k).getD 0) := fun k ↦ (ha' k).2
  have hm_hit : MeasurableSet {z | mv z = Move.place i ∧ (a z).CanPlaceAt (x z) i} :=
    (hmv (measurableSet_singleton (Move.place i))).inter (measurableSet_canPlaceAt_comp ha hx i)
  constructor
  · have heq : (fun z ↦ (((a z).applyRepMove (x z) (mv z)).entries i).isSome) =
        fun z ↦ if mv z = Move.place i ∧ (a z).CanPlaceAt (x z) i
          then true else ((a z).entries i).isSome := by
      funext z
      cases mv z with
      | discard => simp [PartialArray.applyRepMove]
      | place j =>
        by_cases hij : i = j
        · subst hij
          by_cases hleg : (a z).CanPlaceAt (x z) i <;>
            simp [PartialArray.applyRepMove, hleg]
        · by_cases hleg : (a z).CanPlaceAt (x z) j <;>
            simp [PartialArray.applyRepMove, hleg, hij, Ne.symm hij]
    rw [heq]
    exact Measurable.ite hm_hit measurable_const (hm_isSome i)
  · have heq : (fun z ↦ (((a z).applyRepMove (x z) (mv z)).entries i).getD 0) =
        fun z ↦ if mv z = Move.place i ∧ (a z).CanPlaceAt (x z) i
          then x z else ((a z).entries i).getD 0 := by
      funext z
      cases mv z with
      | discard => simp [PartialArray.applyRepMove]
      | place j =>
        by_cases hij : i = j
        · subst hij
          by_cases hleg : (a z).CanPlaceAt (x z) i <;>
            simp [PartialArray.applyRepMove, hleg]
        · by_cases hleg : (a z).CanPlaceAt (x z) j <;>
            simp [PartialArray.applyRepMove, hleg, hij, Ne.symm hij]
    rw [heq]
    exact Measurable.ite hm_hit hx (hm_getD i)

private lemma measurable_init {t : ℕ} :
    Measurable (Fin.init : (Fin (t + 1) → ℝ) → Fin t → ℝ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc

private lemma init_prefixHist (t : ℕ) (x : ℕ → ℝ) :
    Fin.init (prefixHist (t + 1) x) = prefixHist t x := rfl

/-- The without-replacement array state after `t` steps expressed as a measurable function of the
auxiliary seed and finite sample prefix `(u, x_0, ..., x_{t-1})`. -/
noncomputable def stateSeqHist (S : Strategy n) :
    ∀ t : ℕ, S.Υ × (Fin t → ℝ) → PartialArray n
  | 0, _ => PartialArray.empty n
  | t + 1, p =>
      (stateSeqHist S t (p.1, Fin.init p.2)).applyMove (p.2 (Fin.last t))
        (S.decide t p.1 (Fin.init p.2) (p.2 (Fin.last t)))

lemma stateSeqHist_apply (S : Strategy n) (t : ℕ) (u : S.Υ) (x : ℕ → ℝ) :
    stateSeqHist S t (u, prefixHist t x) = stateSeq S t u x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (stateSeqHist S t (u, Fin.init (prefixHist (t + 1) x))).applyMove
        (prefixHist (t + 1) x (Fin.last t))
        (S.decide t u (Fin.init (prefixHist (t + 1) x)) (prefixHist (t + 1) x (Fin.last t))) =
      (stateSeq S t u x).applyMove (x t) (S.decide t u (prefixHist t x) (x t))
    rw [init_prefixHist, ih]
    rfl

lemma measurable_stateSeqHist (S : Strategy n) (t : ℕ) :
    Measurable (stateSeqHist S t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hprev : Measurable fun p : S.Υ × (Fin (t + 1) → ℝ) ↦
        stateSeqHist S t (p.1, Fin.init p.2) :=
      ih.comp (measurable_fst.prodMk (measurable_init.comp measurable_snd))
    have hlast : Measurable fun p : S.Υ × (Fin (t + 1) → ℝ) ↦ p.2 (Fin.last t) :=
      (measurable_pi_apply (Fin.last t)).comp measurable_snd
    have htriple : Measurable fun p : S.Υ × (Fin (t + 1) → ℝ) ↦
        (p.1, (Fin.init p.2, p.2 (Fin.last t))) :=
      measurable_fst.prodMk ((measurable_init.comp measurable_snd).prodMk hlast)
    exact measurable_applyMove_comp hprev hlast ((S.measurable_decide t).comp htriple)

/-- The with-replacement array state after `t` steps as a function of `(u, x_0, ..., x_{t-1})`. -/
noncomputable def repStateSeqHist (S : RepStrategy n) :
    ∀ t : ℕ, S.Υ × (Fin t → ℝ) → PartialArray n
  | 0, _ => PartialArray.empty n
  | t + 1, p =>
      (repStateSeqHist S t (p.1, Fin.init p.2)).applyRepMove (p.2 (Fin.last t))
        (S.decide t p.1 (Fin.init p.2) (p.2 (Fin.last t)))

lemma repStateSeqHist_apply (S : RepStrategy n) (t : ℕ) (u : S.Υ) (x : ℕ → ℝ) :
    repStateSeqHist S t (u, prefixHist t x) = repStateSeq S t u x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (repStateSeqHist S t (u, Fin.init (prefixHist (t + 1) x))).applyRepMove
        (prefixHist (t + 1) x (Fin.last t))
        (S.decide t u (Fin.init (prefixHist (t + 1) x)) (prefixHist (t + 1) x (Fin.last t))) =
      (repStateSeq S t u x).applyRepMove (x t) (S.decide t u (prefixHist t x) (x t))
    rw [init_prefixHist, ih]
    rfl

lemma measurable_repStateSeqHist (S : RepStrategy n) (t : ℕ) :
    Measurable (repStateSeqHist S t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hprev : Measurable fun p : S.Υ × (Fin (t + 1) → ℝ) ↦
        repStateSeqHist S t (p.1, Fin.init p.2) :=
      ih.comp (measurable_fst.prodMk (measurable_init.comp measurable_snd))
    have hlast : Measurable fun p : S.Υ × (Fin (t + 1) → ℝ) ↦ p.2 (Fin.last t) :=
      (measurable_pi_apply (Fin.last t)).comp measurable_snd
    have htriple : Measurable fun p : S.Υ × (Fin (t + 1) → ℝ) ↦
        (p.1, (Fin.init p.2, p.2 (Fin.last t))) :=
      measurable_fst.prodMk ((measurable_init.comp measurable_snd).prodMk hlast)
    exact measurable_applyRepMove_comp hprev hlast ((S.measurable_decide t).comp htriple)

lemma measurable_stateSeq (S : Strategy n) (t : ℕ) :
    Measurable[(strategyFiltration S.Υ).seq t] (fun z : S.Υ × (ℕ → ℝ) ↦ stateSeq S t z.1 z.2) := by
  have heq : (fun z : S.Υ × (ℕ → ℝ) ↦ stateSeq S t z.1 z.2) =
      stateSeqHist S t ∘ fun z ↦ (z.1, prefixHist t z.2) := by
    funext z; exact (stateSeqHist_apply S t z.1 z.2).symm
  rw [heq]
  exact (measurable_stateSeqHist S t).comp
    (@Measurable.of_comap_le _ _ ((strategyFiltration S.Υ).seq t) inferInstance
      (fun z : S.Υ × (ℕ → ℝ) ↦ (z.1, prefixHist t z.2)) le_rfl)

lemma measurable_repStateSeq (S : RepStrategy n) (t : ℕ) :
    Measurable[(strategyFiltration S.Υ).seq t]
      (fun z : S.Υ × (ℕ → ℝ) ↦ repStateSeq S t z.1 z.2) := by
  have heq : (fun z : S.Υ × (ℕ → ℝ) ↦ repStateSeq S t z.1 z.2) =
      repStateSeqHist S t ∘ fun z ↦ (z.1, prefixHist t z.2) := by
    funext z; exact (repStateSeqHist_apply S t z.1 z.2).symm
  rw [heq]
  exact (measurable_repStateSeqHist S t).comp
    (@Measurable.of_comap_le _ _ ((strategyFiltration S.Υ).seq t) inferInstance
      (fun z : S.Υ × (ℕ → ℝ) ↦ (z.1, prefixHist t z.2)) le_rfl)

/-- The completion time $\tau_S \in \mathbb{N}^\infty$ of without-replacement strategy `S`. -/
noncomputable def completionTime (S : Strategy n) (z : S.Υ × (ℕ → ℝ)) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : (stateSeq S t z.1 z.2).isComplete), (t : ℕ∞)

lemma completionTime_def (S : Strategy n) (z : S.Υ × (ℕ → ℝ)) :
    completionTime S z = ⨅ (t : ℕ) (_ : (stateSeq S t z.1 z.2).isComplete), (t : ℕ∞) := rfl

lemma completionTime_le_iff (S : Strategy n) (z : S.Υ × (ℕ → ℝ)) (t : ℕ) :
    completionTime S z ≤ (t : ℕ∞) ↔ (stateSeq S t z.1 z.2).isComplete := by
  rw [completionTime_def]
  constructor
  · intro h
    by_contra hnot
    have hge : ((t + 1 : ℕ) : ℕ∞) ≤
        ⨅ (s : ℕ) (_ : (stateSeq S s z.1 z.2).isComplete), (s : ℕ∞) := by
      refine le_iInf fun s ↦ le_iInf fun hs ↦ ?_
      have hst : t + 1 ≤ s := by
        by_contra hlt
        exact hnot (isComplete_stateSeq_mono S (by omega) z.1 z.2 hs)
      exact Nat.cast_le.mpr hst
    exact absurd (ENat.natCast_le_natCast.mp (hge.trans h)) (by omega)
  · intro ht
    exact iInf₂_le t ht

lemma isComplete_stateSeq_of_ge_completionTime {S : Strategy n} {z : S.Υ × (ℕ → ℝ)} {t : ℕ}
    (ht : completionTime S z ≤ (t : ℕ∞)) : (stateSeq S t z.1 z.2).isComplete :=
  (completionTime_le_iff S z t).mp ht

lemma isStoppingTime_completionTime (S : Strategy n) :
    IsStoppingTime (strategyFiltration S.Υ) (completionTime S) := by
  intro t
  change MeasurableSet[(strategyFiltration S.Υ).seq t]
    {z : S.Υ × (ℕ → ℝ) | completionTime S z ≤ (t : ℕ∞)}
  have hset : {z : S.Υ × (ℕ → ℝ) | completionTime S z ≤ (t : ℕ∞)} =
      (fun z ↦ stateSeq S t z.1 z.2) ⁻¹' {a : PartialArray n | a.isComplete} := by
    ext z; simp [completionTime_le_iff]
  rw [hset]
  exact PartialArray.measurableSet_isComplete.preimage (measurable_stateSeq S t)

lemma measurable_completionTime (S : Strategy n) :
    Measurable (fun z : S.Υ × (ℕ → ℝ) ↦ (completionTime S z : ℝ≥0∞)) :=
  MeasureTheory.measurable_toENNReal_stoppingTime (isStoppingTime_completionTime S)

/-- The completion time $\tau_S \in \mathbb{N}^\infty$ of with-replacement strategy `S`. -/
noncomputable def repCompletionTime (S : RepStrategy n) (z : S.Υ × (ℕ → ℝ)) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : (repStateSeq S t z.1 z.2).isComplete), (t : ℕ∞)

lemma repCompletionTime_def (S : RepStrategy n) (z : S.Υ × (ℕ → ℝ)) :
    repCompletionTime S z = ⨅ (t : ℕ) (_ : (repStateSeq S t z.1 z.2).isComplete), (t : ℕ∞) := rfl

lemma repCompletionTime_le_iff (S : RepStrategy n) (z : S.Υ × (ℕ → ℝ)) (t : ℕ) :
    repCompletionTime S z ≤ (t : ℕ∞) ↔ (repStateSeq S t z.1 z.2).isComplete := by
  rw [repCompletionTime_def]
  constructor
  · intro h
    by_contra hnot
    have hge : ((t + 1 : ℕ) : ℕ∞) ≤
        ⨅ (s : ℕ) (_ : (repStateSeq S s z.1 z.2).isComplete), (s : ℕ∞) := by
      refine le_iInf fun s ↦ le_iInf fun hs ↦ ?_
      have hst : t + 1 ≤ s := by
        by_contra hlt
        exact hnot (isComplete_repStateSeq_mono S (by omega) z.1 z.2 hs)
      exact Nat.cast_le.mpr hst
    exact absurd (ENat.natCast_le_natCast.mp (hge.trans h)) (by omega)
  · intro ht
    exact iInf₂_le t ht

lemma isStoppingTime_repCompletionTime (S : RepStrategy n) :
    IsStoppingTime (strategyFiltration S.Υ) (repCompletionTime S) := by
  intro t
  change MeasurableSet[(strategyFiltration S.Υ).seq t]
    {z : S.Υ × (ℕ → ℝ) | repCompletionTime S z ≤ (t : ℕ∞)}
  have hset : {z : S.Υ × (ℕ → ℝ) | repCompletionTime S z ≤ (t : ℕ∞)} =
      (fun z ↦ repStateSeq S t z.1 z.2) ⁻¹' {a : PartialArray n | a.isComplete} := by
    ext z; simp [repCompletionTime_le_iff]
  rw [hset]
  exact PartialArray.measurableSet_isComplete.preimage (measurable_repStateSeq S t)

lemma measurable_repCompletionTime (S : RepStrategy n) :
    Measurable (fun z : S.Υ × (ℕ → ℝ) ↦ (repCompletionTime S z : ℝ≥0∞)) :=
  MeasureTheory.measurable_toENNReal_stoppingTime (isStoppingTime_repCompletionTime S)

end Dynamics

/-! ### Expected Completion Times, Optimal Values, and Elementary Lower Bounds -/

section ExpectedAndOptimal

variable {n : ℕ}

/-- The expected completion time $T_S(n) = \mathbb{E}[\tau_S] \in [0, \infty]$ of a
without-replacement strategy `S`. -/
noncomputable def expectedTime (S : Strategy n) : ℝ≥0∞ :=
  ∫⁻ z : S.Υ × (ℕ → ℝ), (completionTime S z : ℝ≥0∞) ∂(S.ν.prod sampleLaw)

lemma expectedTime_def (S : Strategy n) :
    expectedTime S = ∫⁻ z : S.Υ × (ℕ → ℝ), (completionTime S z : ℝ≥0∞) ∂(S.ν.prod sampleLaw) :=
  rfl

/-- The optimal expected completion time $v_n = \inf_S T_S(n) \in [0, \infty]$ over all possibly
randomized adaptive without-replacement strategies on an array of length `n`. -/
noncomputable def optimalValue (n : ℕ) : ℝ≥0∞ :=
  ⨅ S : Strategy n, expectedTime S

lemma optimalValue_def (n : ℕ) :
    optimalValue n = ⨅ S : Strategy n, expectedTime S := rfl

lemma optimalValue_le (S : Strategy n) : optimalValue n ≤ expectedTime S :=
  iInf_le _ S

/-- The expected completion time $\mathbb{E}[\tau_S] \in [0, \infty]$ of a with-replacement
strategy `S`. -/
noncomputable def repExpectedTime (S : RepStrategy n) : ℝ≥0∞ :=
  ∫⁻ z : S.Υ × (ℕ → ℝ), (repCompletionTime S z : ℝ≥0∞) ∂(S.ν.prod sampleLaw)

lemma repExpectedTime_def (S : RepStrategy n) :
    repExpectedTime S =
      ∫⁻ z : S.Υ × (ℕ → ℝ), (repCompletionTime S z : ℝ≥0∞) ∂(S.ν.prod sampleLaw) := rfl

/-- The optimal expected completion time $v_n^{\mathrm{rep}} \in [0, \infty]$ for the
with-replacement game on an array of length `n`. -/
noncomputable def optimalRepValue (n : ℕ) : ℝ≥0∞ :=
  ⨅ S : RepStrategy n, repExpectedTime S

lemma optimalRepValue_def (n : ℕ) :
    optimalRepValue n = ⨅ S : RepStrategy n, repExpectedTime S := rfl

lemma optimalRepValue_le (S : RepStrategy n) : optimalRepValue n ≤ repExpectedTime S :=
  iInf_le _ S

lemma prod_dirac_unit_eq_map_prodMk {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    (Measure.dirac ()).prod μ = μ.map (Prod.mk ()) := by
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [Measure.map_apply measurable_prodMk_left (hA.prod hB), Measure.dirac_apply' () hA]
  by_cases hu : () ∈ A
  · have hpre : Prod.mk () ⁻¹' (A ×ˢ B) = B := by
      ext x; simp [hu]
    rw [Set.indicator_of_mem hu, Pi.one_apply, one_mul, hpre]
  · have hpre : Prod.mk () ⁻¹' (A ×ˢ B) = ∅ := by
      ext x; simp [hu]
    rw [Set.indicator_of_notMem hu, zero_mul, hpre, measure_empty]

lemma expectedTime_toStrategy (D : DetStrategy n) :
    expectedTime D.toStrategy =
      ∫⁻ x : ℕ → ℝ, (completionTime D.toStrategy ((), x) : ℝ≥0∞) ∂sampleLaw := by
  rw [expectedTime_def]
  change ∫⁻ z : Unit × (ℕ → ℝ), (completionTime D.toStrategy z : ℝ≥0∞)
      ∂((Measure.dirac ()).prod sampleLaw) = _
  have hm : Measurable (fun z : Unit × (ℕ → ℝ) ↦ (completionTime D.toStrategy z : ℝ≥0∞)) :=
    measurable_completionTime D.toStrategy
  rw [prod_dirac_unit_eq_map_prodMk sampleLaw, lintegral_map hm measurable_prodMk_left]
  rfl

lemma repExpectedTime_toStrategy (D : DetRepStrategy n) :
    repExpectedTime D.toStrategy =
      ∫⁻ x : ℕ → ℝ, (repCompletionTime D.toStrategy ((), x) : ℝ≥0∞) ∂sampleLaw := by
  rw [repExpectedTime_def]
  change ∫⁻ z : Unit × (ℕ → ℝ), (repCompletionTime D.toStrategy z : ℝ≥0∞)
      ∂((Measure.dirac ()).prod sampleLaw) = _
  have hm : Measurable (fun z : Unit × (ℕ → ℝ) ↦ (repCompletionTime D.toStrategy z : ℝ≥0∞)) :=
    measurable_repCompletionTime D.toStrategy
  rw [prod_dirac_unit_eq_map_prodMk sampleLaw, lintegral_map hm measurable_prodMk_left]
  rfl

lemma le_completionTime (S : Strategy n) (z : S.Υ × (ℕ → ℝ)) :
    (n : ℕ∞) ≤ completionTime S z := by
  rw [completionTime_def]
  refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
  rw [ENat.natCast_le_natCast]
  calc
    n = (stateSeq S t z.1 z.2).filledCount :=
      ((PartialArray.isComplete_iff_filledCount _).mp ht).symm
    _ ≤ t := filledCount_stateSeq_le S t z.1 z.2

/-- Elementary lower bound $n \le T_S(n)$ for every without-replacement strategy `S`. -/
theorem natCast_le_expectedTime (S : Strategy n) : (n : ℝ≥0∞) ≤ expectedTime S := by
  rw [expectedTime_def]
  calc
    (n : ℝ≥0∞) = ∫⁻ _ : S.Υ × (ℕ → ℝ), (n : ℝ≥0∞) ∂(S.ν.prod sampleLaw) := by
      simp
    _ ≤ ∫⁻ z : S.Υ × (ℕ → ℝ), (completionTime S z : ℝ≥0∞) ∂(S.ν.prod sampleLaw) :=
      lintegral_mono fun z ↦ by
        simpa using ENat.toENNReal_mono (le_completionTime S z)

/-- Elementary lower bound $n \le v_n$ for the optimal without-replacement completion time. -/
theorem natCast_le_optimalValue (n : ℕ) : (n : ℝ≥0∞) ≤ optimalValue n :=
  le_iInf natCast_le_expectedTime

lemma le_repCompletionTime (S : RepStrategy n) (z : S.Υ × (ℕ → ℝ)) :
    (n : ℕ∞) ≤ repCompletionTime S z := by
  rw [repCompletionTime_def]
  refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
  rw [ENat.natCast_le_natCast]
  calc
    n = (repStateSeq S t z.1 z.2).filledCount :=
      ((PartialArray.isComplete_iff_filledCount _).mp ht).symm
    _ ≤ t := filledCount_repStateSeq_le S t z.1 z.2

/-- Elementary lower bound $n \le \mathbb{E}[\tau_S]$ for every with-replacement strategy `S`. -/
theorem natCast_le_repExpectedTime (S : RepStrategy n) : (n : ℝ≥0∞) ≤ repExpectedTime S := by
  rw [repExpectedTime_def]
  calc
    (n : ℝ≥0∞) = ∫⁻ _ : S.Υ × (ℕ → ℝ), (n : ℝ≥0∞) ∂(S.ν.prod sampleLaw) := by
      simp
    _ ≤ ∫⁻ z : S.Υ × (ℕ → ℝ), (repCompletionTime S z : ℝ≥0∞) ∂(S.ν.prod sampleLaw) :=
      lintegral_mono fun z ↦ by
        simpa using ENat.toENNReal_mono (le_repCompletionTime S z)

/-- Elementary lower bound $n \le v_n^{\mathrm{rep}}$ for the with-replacement optimal value. -/
theorem natCast_le_optimalRepValue (n : ℕ) : (n : ℝ≥0∞) ≤ optimalRepValue n :=
  le_iInf natCast_le_repExpectedTime

end ExpectedAndOptimal

/-! ### Step-Independence Bridge for the Strategy Filtration -/

section FiltrationIndependence

lemma indepFun_eval_prefixHist (t : ℕ) :
    IndepFun (fun x : ℕ → ℝ ↦ x t) (prefixHist t) sampleLaw := by
  let S : Set ℕ := {t}
  let T : Set ℕ := {k : ℕ | k < t}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun k hk1 hk2 ↦ by
    simp only [S, mem_singleton_iff] at hk1
    simp only [T, mem_ofPred_eq] at hk2
    omega
  have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ unif01) hST
  have hm1 : Measurable (fun f : S → ℝ ↦ f ⟨t, rfl⟩) := measurable_pi_apply _
  have hm2 : Measurable (fun f : T → ℝ ↦ fun i : Fin t ↦ f ⟨i.val, i.isLt⟩) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hind' : IndepFun (fun x : ℕ → ℝ ↦ x t) (prefixHist t) (Measure.infinitePi fun _ ↦ unif01) :=
    hind.comp hm1 hm2
  simpa [sampleLaw_def] using hind'

lemma map_eval_sampleLaw (t : ℕ) :
    sampleLaw.map (fun x : ℕ → ℝ ↦ x t) = unif01 := by
  rw [sampleLaw_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ unif01) t

lemma map_eval_prod_sampleLaw (Υ : Type*) [MeasurableSpace Υ] (ν : Measure Υ)
    [IsProbabilityMeasure ν] (t : ℕ) :
    (ν.prod sampleLaw).map (fun z : Υ × (ℕ → ℝ) ↦ z.2 t) = unif01 := by
  have hcomp : (fun z : Υ × (ℕ → ℝ) ↦ z.2 t) = (fun x : ℕ → ℝ ↦ x t) ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply t) measurable_snd]
  change (ν.prod sampleLaw).snd.map (fun x : ℕ → ℝ ↦ x t) = unif01
  rw [Measure.snd_prod, map_eval_sampleLaw]

lemma indep_eval_strategyFiltration (Υ : Type*) [MeasurableSpace Υ] (ν : Measure Υ)
    [IsProbabilityMeasure ν] (t : ℕ) :
    Indep (MeasurableSpace.comap (fun z : Υ × (ℕ → ℝ) ↦ z.2 t) inferInstance)
      ((strategyFiltration Υ).seq t) (ν.prod sampleLaw) := by
  rw [Indep_iff]
  intro A B hA hB
  rcases hA with ⟨s, hs, rfl⟩
  change MeasurableSet[MeasurableSpace.comap (fun z : Υ × (ℕ → ℝ) ↦ (z.1, prefixHist t z.2))
      inferInstance] B at hB
  rcases hB with ⟨C, hC, rfl⟩
  have hE1 : MeasurableSet ((fun z : Υ × (ℕ → ℝ) ↦ z.2 t) ⁻¹' s) :=
    ((measurable_pi_apply t).comp measurable_snd) hs
  have hE2 : MeasurableSet ((fun z : Υ × (ℕ → ℝ) ↦ (z.1, prefixHist t z.2)) ⁻¹' C) :=
    (measurable_fst.prodMk ((measurable_prefixHist t).comp measurable_snd)) hC
  rw [Measure.prod_apply (hE1.inter hE2), Measure.prod_apply hE1, Measure.prod_apply hE2]
  have hslice : ∀ u : Υ,
      sampleLaw (Prod.mk u ⁻¹' (((fun z : Υ × (ℕ → ℝ) ↦ z.2 t) ⁻¹' s) ∩
        ((fun z : Υ × (ℕ → ℝ) ↦ (z.1, prefixHist t z.2)) ⁻¹' C))) =
      sampleLaw ((fun x : ℕ → ℝ ↦ x t) ⁻¹' s) *
        sampleLaw (Prod.mk u ⁻¹' ((fun z : Υ × (ℕ → ℝ) ↦ (z.1, prefixHist t z.2)) ⁻¹' C)) :=
    fun u ↦ by
      have hCu : MeasurableSet (Prod.mk u ⁻¹' C) := hC.preimage measurable_prodMk_left
      exact (indepFun_eval_prefixHist t).measure_inter_preimage_eq_mul s (Prod.mk u ⁻¹' C) hs hCu
  simp_rw [hslice]
  rw [lintegral_const_mul' _ _ (measure_ne_top _ _)]
  congr 1
  simp only [preimage_preimage, lintegral_const, measure_univ, mul_one]

end FiltrationIndependence

end Papers.arxiv_2606_32015
