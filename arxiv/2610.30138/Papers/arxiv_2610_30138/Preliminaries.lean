module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio F. Alonso, Susana Montes, Susana
   Diaz-Vazquez, "On the formal definition of average function for interval data",
   arXiv:2610.30138 (v1), https://arxiv.org/abs/2610.30138v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.Basic
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Admissible Interval Orders, Numerical Averages, and Separable Operators

This module formalizes the foundational interval carriers, order structures, numerical averaging
theory, core interval averaging definitions, and separable-operator characterizations from
Alonso, Montes, and Diaz-Vazquez (`arXiv:2610.30138v1`) under standard Lean axioms.

## Main declarations

* **Interval carriers and arithmetic**:
  `PosInterval`, `SubInterval`, `SubInterval.botInterval`, `SubInterval.topInterval`,
  `SubInterval.fullInterval`, `coe_add_eq_setOf`, `coe_smul_eq_setOf`.
* **Lattice-inducing, admissible, and generated admissible orders**:
  `IsRelBinInf`, `IsRelBinSup`, `InducesLattice`, `latticeLe`, `lex1Le`, `lex2Le`, `xuYagerLe`,
  `IsAdmissibleOrder`, `pairLexLe`, `IsGeneratedAdmissibleOrder`, `atanassovK`, `alphaBetaLe`,
  `alphaPlusLe`, `alphaMinusLe`, `alphaBetaLe_eq_alphaPlusLe`, `alphaBetaLe_eq_alphaMinusLe`.
* **Numerical average functions and classical real operators**:
  `IsInternalNum`, `IsIncreasingNum`, `IsStrictlyIncreasingNum`, `cauchyExample`,
  `IsNumAggregation`, `diagonalSection`, `IsIdempotizable`, `IsIdempotentNum`, `prodUnitSquare`,
  `IsGrabischAverage`, `numAverage_tfae`, `realNthRoot`, `realPowerMean`, `realMin`, `realMax`,
  `realMedian`.
* **Core interval averaging and separable functions**:
  `IsIdempotent`, `IsOrderIncreasing`, `IsStrictOrderIncreasing`, `IsIntervalAggregation`,
  `IsIntervalAverage`, `IsSeparableWith`, `IsSeparable`, `mkSeparable`,
  `isIdempotent_iff_components`, `isOrderIncreasing_latticeLe_iff_components`,
  `isOrderIncreasing_lex1Le_of_components`, `isOrderIncreasing_lex2Le_of_components`.

## Source correspondence

From `251209_main_AveragesID.tex` (`arXiv:2610.30138v1`):

* Section 2 (`\label{sec:preliminaries}`, lines 226–339):
  `PosInterval`, `SubInterval`, `interval_add_endpoints`, `interval_smul_endpoints_of_nonneg`,
  `interval_smul_endpoints_of_neg`, `coe_add_eq_setOf`, `coe_smul_eq_setOf`, `IsRelBinInf`,
  `IsRelBinSup`, `InducesLattice`, `instInducesLatticeOfIsLinearOrder`,
  `not_rel_iff_of_isLinearOrder`, `latticeLe`, `not_latticeLe_two_fifty_fortynine`, `lex1Le`,
  `lex2Le`, `xuYagerLe`, `IsAdmissibleOrder`, `pairLexLe`, `IsGeneratedAdmissibleOrder`,
  `atanassovK`, `alphaBetaLe`, `alphaPlusLe`, `alphaMinusLe`, `isAdmissibleOrder_alphaBetaLe`,
  `alphaBetaLe_eq_alphaPlusLe`, `alphaBetaLe_eq_alphaMinusLe`, `lex1Le_eq_alphaPlusLe_zero`,
  `lex2Le_eq_alphaMinusLe_one`, `xuYagerLe_eq_alphaPlusLe_half`.
* Section 3 (`\label{sec:average_number}`, lines 340–506):
  `IsInternalNum`, `IsIncreasingNum`, `IsStrictlyIncreasingNum`, `cauchyExample`,
  `isInternalNum_cauchyExample`, `not_isIncreasingNum_cauchyExample`, `IsNumAggregation`,
  `diagonalSection`, `IsIdempotizable`, `IsIdempotentNum`, `prodUnitSquare`,
  `IsGrabischAverage`, `numAverage_tfae`, `realNthRoot`, `realPowerMean`, `realMin`, `realMax`,
  `realMedian`, `realMedian_example_odd`, `realMedian_example_even`.
* Section 4 core definitions (lines 520–558) and Section 5.1 (lines 720–856):
  `IsIdempotent`, `IsOrderIncreasing`, `IsStrictOrderIncreasing`, `IsIntervalAggregation`,
  `IsIntervalAverage`, `IsSeparableWith`, `IsSeparable`, `mkSeparable`,
  `isIdempotent_iff_components`, `isOrderIncreasing_latticeLe_iff_components`,
  `isOrderIncreasing_lex1Le_of_components`, `isOrderIncreasing_lex2Le_of_components`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30138

/-! ### Section 2: Interval carriers and interval arithmetic -/

/-- Closed bounded real intervals with non-negative lower endpoint, modeling
$\mathcal{L}(\mathbb{R}^+) = \{[\underline{a}, \overline{a}] \in \mathcal{L}(\mathbb{R}) \mid
0 \le \underline{a}\}$. -/
def PosInterval : Type := {a : NonemptyInterval ℝ // 0 ≤ a.fst}
theorem posInterval_def : PosInterval = {a : NonemptyInterval ℝ // 0 ≤ a.fst} := rfl

/-- Underlying compact real interval of a `PosInterval`. -/
def PosInterval.val (a : PosInterval) : NonemptyInterval ℝ := a.1
theorem PosInterval.val_def (a : PosInterval) : a.val = a.1 := rfl

/-- Constructs a `PosInterval` from an interval with non-negative lower endpoint. -/
def PosInterval.mk' (a : NonemptyInterval ℝ) (ha : 0 ≤ a.fst) : PosInterval := ⟨a, ha⟩
theorem PosInterval.mk'_def (a : NonemptyInterval ℝ) (ha : 0 ≤ a.fst) :
    PosInterval.mk' a ha = ⟨a, ha⟩ := rfl

@[simp, grind =] theorem PosInterval.val_mk' (a : NonemptyInterval ℝ) (ha : 0 ≤ a.fst) :
    (PosInterval.mk' a ha).val = a := rfl
@[ext] theorem PosInterval.ext {a b : PosInterval} (h : a.1 = b.1) : a = b := Subtype.ext h

/-- The lower endpoint of a `PosInterval` is non-negative. -/
theorem PosInterval.fst_nonneg (a : PosInterval) : 0 ≤ a.1.fst := a.2

/-- The upper endpoint of a `PosInterval` is non-negative. -/
theorem PosInterval.snd_nonneg (a : PosInterval) : 0 ≤ a.1.snd := a.2.trans a.1.fst_le_snd

/-- Degenerate non-negative interval `[x, x]` as a `PosInterval`. -/
def PosInterval.pure (x : ℝ) (hx : 0 ≤ x) : PosInterval := ⟨NonemptyInterval.pure x, hx⟩
theorem PosInterval.pure_def (x : ℝ) (hx : 0 ≤ x) :
    PosInterval.pure x hx = ⟨NonemptyInterval.pure x, hx⟩ := rfl

@[simp, grind =] theorem PosInterval.val_pure (x : ℝ) (hx : 0 ≤ x) :
    (PosInterval.pure x hx).1 = NonemptyInterval.pure x := rfl
/-- Lower endpoint of `PosInterval.pure x hx`. -/
@[grind =] theorem PosInterval.fst_pure (x : ℝ) (hx : 0 ≤ x) :
    (PosInterval.pure x hx).1.fst = x := rfl
/-- Upper endpoint of `PosInterval.pure x hx`. -/
@[grind =] theorem PosInterval.snd_pure (x : ℝ) (hx : 0 ≤ x) :
    (PosInterval.pure x hx).1.snd = x := rfl

/-- Inhabited instance for `PosInterval` witnessed by `[0, 0]`. -/
instance instInhabitedPosInterval : Inhabited PosInterval := ⟨PosInterval.pure 0 le_rfl⟩

/-- Closed subintervals of a fixed ambient interval $I = [\mathbf{0}_I, \mathbf{1}_I]$, modeling
$\mathcal{L}(I) = \{[\underline{a}, \overline{a}] \in \mathcal{L}(\mathbb{R}) \mid
\mathbf{0}_I \le \underline{a} \le \overline{a} \le \mathbf{1}_I\}$. -/
def SubInterval (I : NonemptyInterval ℝ) : Type :=
  {a : NonemptyInterval ℝ // I.fst ≤ a.fst ∧ a.snd ≤ I.snd}
theorem subInterval_def (I : NonemptyInterval ℝ) :
    SubInterval I = {a : NonemptyInterval ℝ // I.fst ≤ a.fst ∧ a.snd ≤ I.snd} := rfl

/-- Underlying compact real interval of a `SubInterval I`. -/
def SubInterval.val {I : NonemptyInterval ℝ} (a : SubInterval I) : NonemptyInterval ℝ := a.1
theorem SubInterval.val_def {I : NonemptyInterval ℝ} (a : SubInterval I) : a.val = a.1 := rfl

@[ext] theorem SubInterval.ext {I : NonemptyInterval ℝ} {a b : SubInterval I} (h : a.1 = b.1) :
    a = b := Subtype.ext h

/-- The lower endpoint of `a : SubInterval I` is bounded below by `I.fst`. -/
theorem SubInterval.fst_ge {I : NonemptyInterval ℝ} (a : SubInterval I) : I.fst ≤ a.1.fst := a.2.1

/-- The upper endpoint of `a : SubInterval I` is bounded above by `I.snd`. -/
theorem SubInterval.snd_le {I : NonemptyInterval ℝ} (a : SubInterval I) : a.1.snd ≤ I.snd := a.2.2

/-- Degenerate lower-endpoint subinterval $[\mathbf{0}_I, \mathbf{0}_I]$ of $I$. -/
def SubInterval.botInterval (I : NonemptyInterval ℝ) : SubInterval I :=
  ⟨NonemptyInterval.pure I.fst, le_rfl, I.fst_le_snd⟩
theorem SubInterval.botInterval_def (I : NonemptyInterval ℝ) :
    SubInterval.botInterval I = ⟨NonemptyInterval.pure I.fst, le_rfl, I.fst_le_snd⟩ := rfl
@[simp, grind =] theorem SubInterval.coe_botInterval (I : NonemptyInterval ℝ) :
    (SubInterval.botInterval I).1 = NonemptyInterval.pure I.fst := rfl

/-- Degenerate upper-endpoint subinterval $[\mathbf{1}_I, \mathbf{1}_I]$ of $I$. -/
def SubInterval.topInterval (I : NonemptyInterval ℝ) : SubInterval I :=
  ⟨NonemptyInterval.pure I.snd, I.fst_le_snd, le_rfl⟩
theorem SubInterval.topInterval_def (I : NonemptyInterval ℝ) :
    SubInterval.topInterval I = ⟨NonemptyInterval.pure I.snd, I.fst_le_snd, le_rfl⟩ := rfl
@[simp, grind =] theorem SubInterval.coe_topInterval (I : NonemptyInterval ℝ) :
    (SubInterval.topInterval I).1 = NonemptyInterval.pure I.snd := rfl

/-- The full ambient interval $[\mathbf{0}_I, \mathbf{1}_I]$ as an element of `SubInterval I`. -/
def SubInterval.fullInterval (I : NonemptyInterval ℝ) : SubInterval I := ⟨I, le_rfl, le_rfl⟩
theorem SubInterval.fullInterval_def (I : NonemptyInterval ℝ) :
    SubInterval.fullInterval I = ⟨I, le_rfl, le_rfl⟩ := rfl
@[simp, grind =] theorem SubInterval.coe_fullInterval (I : NonemptyInterval ℝ) :
    (SubInterval.fullInterval I).1 = I := rfl

/-- Inhabited instance for `SubInterval I` witnessed by `fullInterval I`. -/
instance instInhabitedSubInterval (I : NonemptyInterval ℝ) : Inhabited (SubInterval I) :=
  ⟨SubInterval.fullInterval I⟩

/-- Endpoint formula for Minkowski addition of compact real intervals. -/
theorem interval_add_endpoints (a b : NonemptyInterval ℝ) :
    (a + b).fst = a.fst + b.fst ∧ (a + b).snd = a.snd + b.snd := ⟨rfl, rfl⟩

/-- Endpoint formula for non-negative scalar multiplication of a compact real interval. -/
theorem interval_smul_endpoints_of_nonneg {k : ℝ} (hk : 0 ≤ k) (a : NonemptyInterval ℝ) :
    (k • a).fst = k * a.fst ∧ (k • a).snd = k * a.snd := by
  rw [NonemptyInterval.smul_of_nonneg hk]; exact ⟨rfl, rfl⟩

/-- Endpoint formula for negative scalar multiplication of a compact real interval. -/
theorem interval_smul_endpoints_of_neg {k : ℝ} (hk : k < 0) (a : NonemptyInterval ℝ) :
    (k • a).fst = k * a.snd ∧ (k • a).snd = k * a.fst := by
  rw [NonemptyInterval.smul_of_nonpos hk.le]; exact ⟨rfl, rfl⟩

/-- Setwise characterization of Minkowski addition on `NonemptyInterval ℝ`. -/
theorem coe_add_eq_setOf (a b : NonemptyInterval ℝ) :
    ((a + b : NonemptyInterval ℝ) : Set ℝ) = {z | ∃ x ∈ a, ∃ y ∈ b, z = x + y} := by
  ext z
  simp only [NonemptyInterval.coe_def, NonemptyInterval.fst_add, NonemptyInterval.snd_add,
    Set.mem_Icc, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hz1, hz2⟩ ↦ ⟨min a.snd (z - b.fst), ⟨le_min a.fst_le_snd (by linarith),
      min_le_left _ _⟩, z - min a.snd (z - b.fst), ⟨?_, ?_⟩, by ring⟩,
    fun ⟨x, ⟨hx1, hx2⟩, y, ⟨hy1, hy2⟩, h⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · linarith [min_le_right a.snd (z - b.fst)]
  · rcases le_total a.snd (z - b.fst) with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;>
      linarith [b.fst_le_snd]

/-- Setwise characterization of scalar multiplication on `NonemptyInterval ℝ`. -/
theorem coe_smul_eq_setOf (k : ℝ) (a : NonemptyInterval ℝ) :
    ((k • a : NonemptyInterval ℝ) : Set ℝ) = {z | ∃ x ∈ a, z = k * x} := by
  ext z; simp [NonemptyInterval.coe_smul, eq_comm]

/-! ### Section 2: Binary bounds, lattice-inducing orders, and admissible interval orders -/

/-- Binary infimum (greatest lower bound) of `x` and `y` with respect to a relation `r`. -/
def IsRelBinInf {X : Type*} (r : X → X → Prop) (x y m : X) : Prop :=
  r m x ∧ r m y ∧ ∀ z, r z x → r z y → r z m
theorem isRelBinInf_def {X : Type*} (r : X → X → Prop) (x y m : X) :
    IsRelBinInf r x y m = (r m x ∧ r m y ∧ ∀ z, r z x → r z y → r z m) := rfl
@[simp, grind =] theorem isRelBinInf_iff {X : Type*} {r : X → X → Prop} {x y m : X} :
    IsRelBinInf r x y m ↔ r m x ∧ r m y ∧ ∀ z, r z x → r z y → r z m := Iff.rfl

/-- Binary supremum (least upper bound) of `x` and `y` with respect to a relation `r`. -/
def IsRelBinSup {X : Type*} (r : X → X → Prop) (x y s : X) : Prop :=
  r x s ∧ r y s ∧ ∀ z, r x z → r y z → r s z
theorem isRelBinSup_def {X : Type*} (r : X → X → Prop) (x y s : X) :
    IsRelBinSup r x y s = (r x s ∧ r y s ∧ ∀ z, r x z → r y z → r s z) := rfl
@[simp, grind =] theorem isRelBinSup_iff {X : Type*} {r : X → X → Prop} {x y s : X} :
    IsRelBinSup r x y s ↔ r x s ∧ r y s ∧ ∀ z, r x z → r y z → r s z := Iff.rfl

/-- Under a partial order, the binary infimum of two elements is unique when it exists. -/
theorem IsRelBinInf.unique {X : Type*} {r : X → X → Prop} [IsPartialOrder X r]
    {x y m₁ m₂ : X} (h₁ : IsRelBinInf r x y m₁) (h₂ : IsRelBinInf r x y m₂) : m₁ = m₂ :=
  antisymm (h₂.2.2 m₁ h₁.1 h₁.2.1) (h₁.2.2 m₂ h₂.1 h₂.2.1)

/-- Under a partial order, the binary supremum of two elements is unique when it exists. -/
theorem IsRelBinSup.unique {X : Type*} {r : X → X → Prop} [IsPartialOrder X r]
    {x y s₁ s₂ : X} (h₁ : IsRelBinSup r x y s₁) (h₂ : IsRelBinSup r x y s₂) : s₁ = s₂ :=
  antisymm (h₁.2.2 s₂ h₂.1 h₂.2.1) (h₂.2.2 s₁ h₁.1 h₁.2.1)

/-- In a total order, every pair of elements has binary infimum and supremum equal to the two
elements themselves. -/
theorem exists_isRelBinInf_sup_pair_of_isLinearOrder {X : Type*} (r : X → X → Prop)
    [IsLinearOrder X r] (x y : X) :
    (IsRelBinInf r x y x ∧ IsRelBinSup r x y y) ∨
      (IsRelBinInf r x y y ∧ IsRelBinSup r x y x) :=
  (total_of r x y).elim
    (fun hxy ↦ .inl ⟨⟨refl_of r x, hxy, fun _ hz _ ↦ hz⟩, ⟨hxy, refl_of r y, fun _ _ hz ↦ hz⟩⟩)
    (fun hyx ↦ .inr ⟨⟨hyx, refl_of r y, fun _ _ hz ↦ hz⟩, ⟨refl_of r x, hyx, fun _ hz _ ↦ hz⟩⟩)

/-- An order relation `r` on `X` induces a lattice structure if `(X, r)` is a partial order in
which every pair of elements admits both a binary infimum and a binary supremum. -/
class InducesLattice {X : Type*} (r : X → X → Prop) : Prop extends IsPartialOrder X r where
  /-- Every pair of elements admits a greatest lower bound with respect to `r`. -/
  exists_binInf : ∀ x y : X, ∃ m : X, IsRelBinInf r x y m
  /-- Every pair of elements admits a least upper bound with respect to `r`. -/
  exists_binSup : ∀ x y : X, ∃ s : X, IsRelBinSup r x y s

/-- Every total order induces a lattice structure, with binary infima and suprema realized by one
of the two compared elements. -/
instance instInducesLatticeOfIsLinearOrder {X : Type*} (r : X → X → Prop) [IsLinearOrder X r] :
    InducesLattice r where
  exists_binInf x y := (exists_isRelBinInf_sup_pair_of_isLinearOrder r x y).elim
    (fun h ↦ ⟨x, h.1⟩) (fun h ↦ ⟨y, h.1⟩)
  exists_binSup x y := (exists_isRelBinInf_sup_pair_of_isLinearOrder r x y).elim
    (fun h ↦ ⟨y, h.2⟩) (fun h ↦ ⟨x, h.2⟩)

/-- In a total order `r`, `¬ r a b` holds if and only if `r b a` and `a ≠ b`. -/
theorem not_rel_iff_of_isLinearOrder {X : Type*} {r : X → X → Prop} [IsLinearOrder X r]
    {a b : X} : ¬ r a b ↔ r b a ∧ a ≠ b :=
  ⟨fun h ↦ ⟨(total_of r a b).resolve_left h, fun e ↦ h (e ▸ refl_of r a)⟩,
    fun ⟨hba, hne⟩ hab ↦ hne (antisymm hab hba)⟩

/-- Componentwise lattice order $\preceq_{Lo}$ on compact real intervals. -/
def latticeLe (a b : NonemptyInterval ℝ) : Prop := a.fst ≤ b.fst ∧ a.snd ≤ b.snd
theorem latticeLe_def (a b : NonemptyInterval ℝ) :
    latticeLe a b = (a.fst ≤ b.fst ∧ a.snd ≤ b.snd) := rfl
@[simp, grind =] theorem latticeLe_iff {a b : NonemptyInterval ℝ} :
    latticeLe a b ↔ a.fst ≤ b.fst ∧ a.snd ≤ b.snd := Iff.rfl

/-- Agreement between `latticeLe` and `NonemptyInterval.compLe`. -/
theorem latticeLe_eq_compLe : latticeLe = NonemptyInterval.compLe := rfl

/-- Componentwise partial-order instance for `latticeLe`. -/
instance instIsPartialOrderLatticeLe : IsPartialOrder (NonemptyInterval ℝ) latticeLe where
  refl _ := ⟨le_rfl, le_rfl⟩
  trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  antisymm _ _ hab hba := by ext <;> [exact le_antisymm hab.1 hba.1; exact le_antisymm hab.2 hba.2]

/-- Componentwise lattice-inducing instance for `latticeLe`. -/
instance instInducesLatticeLatticeLe : InducesLattice latticeLe where
  exists_binInf a b :=
    ⟨⟨(min a.fst b.fst, min a.snd b.snd), min_le_min a.fst_le_snd b.fst_le_snd⟩,
      ⟨min_le_left _ _, min_le_left _ _⟩, ⟨min_le_right _ _, min_le_right _ _⟩,
      fun _ hza hzb ↦ ⟨le_min hza.1 hzb.1, le_min hza.2 hzb.2⟩⟩
  exists_binSup a b :=
    ⟨⟨(max a.fst b.fst, max a.snd b.snd), max_le_max a.fst_le_snd b.fst_le_snd⟩,
      ⟨le_max_left _ _, le_max_left _ _⟩, ⟨le_max_right _ _, le_max_right _ _⟩,
      fun _ haz hbz ↦ ⟨max_le haz.1 hbz.1, max_le haz.2 hbz.2⟩⟩

/-- Non-totality witness for `latticeLe`: `[2, 50]` and `[49, 49.5]` are incomparable. -/
theorem not_latticeLe_two_fifty_fortynine :
    ¬ latticeLe ⟨(2, 50), by norm_num⟩ ⟨(49, 49.5), by norm_num⟩ ∧
      ¬ latticeLe ⟨(49, 49.5), by norm_num⟩ ⟨(2, 50), by norm_num⟩ := by
  simp only [latticeLe_iff]; constructor <;> intro h <;> norm_num at h

/-- Lexicographic order of type 1 on `NonemptyInterval ℝ`. -/
def lex1Le (a b : NonemptyInterval ℝ) : Prop :=
  a.fst < b.fst ∨ (a.fst = b.fst ∧ a.snd ≤ b.snd)
theorem lex1Le_def (a b : NonemptyInterval ℝ) :
    lex1Le a b = (a.fst < b.fst ∨ (a.fst = b.fst ∧ a.snd ≤ b.snd)) := rfl
@[simp, grind =] theorem lex1Le_iff {a b : NonemptyInterval ℝ} :
    lex1Le a b ↔ a.fst < b.fst ∨ (a.fst = b.fst ∧ a.snd ≤ b.snd) := Iff.rfl

/-- Negated characterization of `lex1Le`. -/
theorem not_lex1Le_iff {a b : NonemptyInterval ℝ} :
    ¬ lex1Le a b ↔ b.fst < a.fst ∨ (b.fst = a.fst ∧ b.snd < a.snd) := by
  rw [lex1Le_iff]; refine ⟨fun h ↦ ?_, ?_⟩
  · rcases lt_trichotomy a.fst b.fst with hlt | heq | hgt
    · exact absurd (.inl hlt) h
    · exact .inr ⟨heq.symm, lt_of_not_ge fun hle ↦ h (.inr ⟨heq, hle⟩)⟩
    · exact .inl hgt
  · rintro (hgt | ⟨heq, hgt⟩) (hlt | ⟨heq', hle⟩) <;> linarith

/-- Lexicographic order of type 2 on `NonemptyInterval ℝ`. -/
def lex2Le (a b : NonemptyInterval ℝ) : Prop :=
  a.snd < b.snd ∨ (a.snd = b.snd ∧ a.fst ≤ b.fst)
theorem lex2Le_def (a b : NonemptyInterval ℝ) :
    lex2Le a b = (a.snd < b.snd ∨ (a.snd = b.snd ∧ a.fst ≤ b.fst)) := rfl
@[simp, grind =] theorem lex2Le_iff {a b : NonemptyInterval ℝ} :
    lex2Le a b ↔ a.snd < b.snd ∨ (a.snd = b.snd ∧ a.fst ≤ b.fst) := Iff.rfl

/-- Negated characterization of `lex2Le`. -/
theorem not_lex2Le_iff {a b : NonemptyInterval ℝ} :
    ¬ lex2Le a b ↔ b.snd < a.snd ∨ (b.snd = a.snd ∧ b.fst < a.fst) := by
  rw [lex2Le_iff]; refine ⟨fun h ↦ ?_, ?_⟩
  · rcases lt_trichotomy a.snd b.snd with hlt | heq | hgt
    · exact absurd (.inl hlt) h
    · exact .inr ⟨heq.symm, lt_of_not_ge fun hle ↦ h (.inr ⟨heq, hle⟩)⟩
    · exact .inl hgt
  · rintro (hgt | ⟨heq, hgt⟩) (hlt | ⟨heq', hle⟩) <;> linarith

/-- Xu and Yager order on `NonemptyInterval ℝ`, comparing endpoint sums first and lengths second. -/
def xuYagerLe (a b : NonemptyInterval ℝ) : Prop :=
  a.fst + a.snd < b.fst + b.snd ∨
    (a.fst + a.snd = b.fst + b.snd ∧ a.snd - a.fst ≤ b.snd - b.fst)
theorem xuYagerLe_def (a b : NonemptyInterval ℝ) :
    xuYagerLe a b = (a.fst + a.snd < b.fst + b.snd ∨
      (a.fst + a.snd = b.fst + b.snd ∧ a.snd - a.fst ≤ b.snd - b.fst)) := rfl
@[simp, grind =] theorem xuYagerLe_iff {a b : NonemptyInterval ℝ} :
    xuYagerLe a b ↔ a.fst + a.snd < b.fst + b.snd ∨
      (a.fst + a.snd = b.fst + b.snd ∧ a.snd - a.fst ≤ b.snd - b.fst) := Iff.rfl

/-- Negated characterization of `xuYagerLe`. -/
theorem not_xuYagerLe_iff {a b : NonemptyInterval ℝ} :
    ¬ xuYagerLe a b ↔ b.fst + b.snd < a.fst + a.snd ∨
      (b.fst + b.snd = a.fst + a.snd ∧ b.snd - b.fst < a.snd - a.fst) := by
  rw [xuYagerLe_iff]; refine ⟨fun h ↦ ?_, ?_⟩
  · rcases lt_trichotomy (a.fst + a.snd) (b.fst + b.snd) with hlt | heq | hgt
    · exact absurd (.inl hlt) h
    · exact .inr ⟨heq.symm, lt_of_not_ge fun hle ↦ h (.inr ⟨heq, hle⟩)⟩
    · exact .inl hgt
  · rintro (hgt | ⟨heq, hgt⟩) (hlt | ⟨heq', hle⟩) <;> linarith

/-- Standard lexicographic weak order on `ℝ × ℝ`. -/
def pairLexLe (p q : ℝ × ℝ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)
theorem pairLexLe_def (p q : ℝ × ℝ) : pairLexLe p q = (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)) := rfl
@[simp, grind =] theorem pairLexLe_iff {p q : ℝ × ℝ} :
    pairLexLe p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) := Iff.rfl

/-- Total-order instance for `pairLexLe` on `ℝ × ℝ`. -/
instance instIsLinearOrderPairLexLe : IsLinearOrder (ℝ × ℝ) pairLexLe where
  refl _ := .inr ⟨rfl, le_rfl⟩
  trans _ _ _ hpq hqs := by
    rcases hpq with h1 | ⟨e1, h2⟩ <;> rcases hqs with h3 | ⟨e2, h4⟩
    · exact .inl (h1.trans h3)
    · exact .inl (e2 ▸ h1)
    · exact .inl (e1.symm ▸ h3)
    · exact .inr ⟨e1.trans e2, h2.trans h4⟩
  antisymm _ _ hpq hqp := by
    ext <;> rcases hpq with h1 | ⟨e1, h2⟩ <;> rcases hqp with h3 | ⟨e2, h4⟩ <;> linarith
  total p q := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact .inl (.inl h)
    · exact (le_total p.2 q.2).elim (fun h2 ↦ .inl (.inr ⟨h, h2⟩))
        (fun h2 ↦ .inr (.inr ⟨h.symm, h2⟩))
    · exact .inr (.inl h)

/-- Total-order instance for `lex1Le`. -/
instance instIsLinearOrderLex1Le : IsLinearOrder (NonemptyInterval ℝ) lex1Le :=
  InvImage.isLinearOrder (r := pairLexLe) (f := NonemptyInterval.toProd)
    NonemptyInterval.toProd_injective

/-- Total-order instance for `lex2Le`. -/
instance instIsLinearOrderLex2Le : IsLinearOrder (NonemptyInterval ℝ) lex2Le :=
  InvImage.isLinearOrder (r := pairLexLe) (f := fun a : NonemptyInterval ℝ ↦ (a.snd, a.fst))
    fun _ _ h ↦ by ext <;> [exact (Prod.mk.inj h).2; exact (Prod.mk.inj h).1]

/-- Total-order instance for `xuYagerLe`. -/
instance instIsLinearOrderXuYagerLe : IsLinearOrder (NonemptyInterval ℝ) xuYagerLe :=
  InvImage.isLinearOrder (r := pairLexLe)
    (f := fun a : NonemptyInterval ℝ ↦ (a.fst + a.snd, a.snd - a.fst))
    fun _ _ h ↦ by rcases Prod.mk.inj h with ⟨h1, h2⟩; ext <;> linarith

/-- An admissible order on `NonemptyInterval ℝ` is a total order that extends `latticeLe`. -/
class IsAdmissibleOrder (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) : Prop
    extends IsLinearOrder (NonemptyInterval ℝ) r where
  /-- An admissible order extends the componentwise lattice order `latticeLe`. -/
  of_latticeLe : ∀ ⦃a b : NonemptyInterval ℝ⦄, latticeLe a b → r a b

/-- Admissible-order instance for `lex1Le`. -/
instance instIsAdmissibleOrderLex1Le : IsAdmissibleOrder lex1Le where
  of_latticeLe _ _ h := h.1.lt_or_eq.elim .inl fun heq ↦ .inr ⟨heq, h.2⟩

/-- Admissible-order instance for `lex2Le`. -/
instance instIsAdmissibleOrderLex2Le : IsAdmissibleOrder lex2Le where
  of_latticeLe _ _ h := h.2.lt_or_eq.elim .inl fun heq ↦ .inr ⟨heq, h.1⟩

/-- Admissible-order instance for `xuYagerLe`. -/
instance instIsAdmissibleOrderXuYagerLe : IsAdmissibleOrder xuYagerLe where
  of_latticeLe _ _ h :=
    (add_le_add h.1 h.2).lt_or_eq.elim .inl fun heq ↦ .inr ⟨heq, by linarith [h.1, h.2]⟩

/-- If `r` is an admissible order, `latticeLe a b`, and `a ≠ b`, then `r a b ∧ ¬ r b a`. -/
theorem IsAdmissibleOrder.strict_of_latticeLe_of_ne
    {r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop} [IsAdmissibleOrder r]
    {a b : NonemptyInterval ℝ} (h : latticeLe a b) (hne : a ≠ b) : r a b ∧ ¬ r b a :=
  have hab : r a b := IsAdmissibleOrder.of_latticeLe h
  ⟨hab, fun hba ↦ hne (antisymm hab hba)⟩

/-- Every admissible order restricts on degenerate intervals `[x, x]` and `[y, y]` to `x ≤ y`. -/
theorem IsAdmissibleOrder.rel_pure_iff
    {r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop} [IsAdmissibleOrder r] {x y : ℝ} :
    r (NonemptyInterval.pure x) (NonemptyInterval.pure y) ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsAdmissibleOrder.of_latticeLe ⟨h, h⟩⟩
  by_contra hxy; push Not at hxy
  have hne : NonemptyInterval.pure y ≠ NonemptyInterval.pure x := fun heq ↦
    hxy.ne (NonemptyInterval.pure_injective heq)
  exact (IsAdmissibleOrder.strict_of_latticeLe_of_ne (r := r) ⟨hxy.le, hxy.le⟩ hne).2 h

/-- Under any admissible order, `botInterval I` and `topInterval I` bound `SubInterval I`. -/
theorem IsAdmissibleOrder.botInterval_le_and_le_topInterval
    {r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop} [IsAdmissibleOrder r]
    (I : NonemptyInterval ℝ) (x : SubInterval I) :
    r (SubInterval.botInterval I).1 x.1 ∧ r x.1 (SubInterval.topInterval I).1 :=
  ⟨IsAdmissibleOrder.of_latticeLe ⟨x.2.1, x.2.1.trans x.1.fst_le_snd⟩,
    IsAdmissibleOrder.of_latticeLe ⟨x.1.fst_le_snd.trans x.2.2, x.2.2⟩⟩

/-- An admissible order `r` on `NonemptyInterval ℝ` is generated if there exist continuous maps
`c₁, c₂ : ℝ × ℝ → ℝ` whose lexicographic pair order agrees with `r` on subintervals of `[0, 1]`. -/
def IsGeneratedAdmissibleOrder (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) : Prop :=
  IsAdmissibleOrder r ∧ ∃ c₁ c₂ : ℝ × ℝ → ℝ, Continuous c₁ ∧ Continuous c₂ ∧
    ∀ a b : NonemptyInterval ℝ, 0 ≤ a.fst → a.snd ≤ 1 → 0 ≤ b.fst → b.snd ≤ 1 →
      (r a b ↔ pairLexLe (c₁ a.toProd, c₂ a.toProd) (c₁ b.toProd, c₂ b.toProd))
theorem isGeneratedAdmissibleOrder_def
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) :
    IsGeneratedAdmissibleOrder r =
      (IsAdmissibleOrder r ∧ ∃ c₁ c₂ : ℝ × ℝ → ℝ, Continuous c₁ ∧ Continuous c₂ ∧
        ∀ a b : NonemptyInterval ℝ, 0 ≤ a.fst → a.snd ≤ 1 → 0 ≤ b.fst → b.snd ≤ 1 →
          (r a b ↔ pairLexLe (c₁ a.toProd, c₂ a.toProd) (c₁ b.toProd, c₂ b.toProd))) := rfl
@[simp, grind =] theorem isGeneratedAdmissibleOrder_iff
    {r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop} :
    IsGeneratedAdmissibleOrder r ↔
      IsAdmissibleOrder r ∧ ∃ c₁ c₂ : ℝ × ℝ → ℝ, Continuous c₁ ∧ Continuous c₂ ∧
        ∀ a b : NonemptyInterval ℝ, 0 ≤ a.fst → a.snd ≤ 1 → 0 ≤ b.fst → b.snd ≤ 1 →
          (r a b ↔ pairLexLe (c₁ a.toProd, c₂ a.toProd) (c₁ b.toProd, c₂ b.toProd)) := Iff.rfl

/-- `lex1Le` is a generated admissible order via coordinate projections. -/
theorem isGeneratedAdmissibleOrder_lex1Le : IsGeneratedAdmissibleOrder lex1Le :=
  ⟨inferInstance, Prod.fst, Prod.snd, continuous_fst, continuous_snd, fun _ _ _ _ _ _ ↦ Iff.rfl⟩

/-- `lex2Le` is a generated admissible order via swapped coordinate projections. -/
theorem isGeneratedAdmissibleOrder_lex2Le : IsGeneratedAdmissibleOrder lex2Le :=
  ⟨inferInstance, Prod.snd, Prod.fst, continuous_snd, continuous_fst, fun _ _ _ _ _ _ ↦ Iff.rfl⟩

/-- `xuYagerLe` is a generated admissible order via midpoint and interval length. -/
theorem isGeneratedAdmissibleOrder_xuYagerLe : IsGeneratedAdmissibleOrder xuYagerLe := by
  refine ⟨inferInstance, fun p ↦ (p.1 + p.2) / 2, fun p ↦ p.2 - p.1,
    (continuous_fst.add continuous_snd).div_const 2, continuous_snd.sub continuous_fst,
    fun a b _ _ _ _ ↦ ?_⟩
  simp only [xuYagerLe_iff, pairLexLe_iff]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;> [exact .inl (by linarith);
    exact .inr ⟨by linarith, h2⟩; exact .inl (by linarith); exact .inr ⟨by linarith, h2⟩]

/-- Atanassov's convex-combination functional $K_\alpha(x, y) = (1 - \alpha) x + \alpha y$. -/
def atanassovK (α x y : ℝ) : ℝ := (1 - α) * x + α * y
theorem atanassovK_def (α x y : ℝ) : atanassovK α x y = (1 - α) * x + α * y := rfl
@[simp, grind =] theorem atanassovK_apply (α x y : ℝ) : atanassovK α x y = (1 - α) * x + α * y :=
  rfl
/-- Idempotency of `atanassovK` on equal endpoints: $K_\alpha(x, x) = x$. -/
@[grind =] theorem atanassovK_self (α x : ℝ) : atanassovK α x x = x := by
  rw [atanassovK_def]; ring

/-- Additivity of `atanassovK` in `(x, y)`. -/
theorem atanassovK_add (α x₁ y₁ x₂ y₂ : ℝ) :
    atanassovK α (x₁ + x₂) (y₁ + y₂) = atanassovK α x₁ y₁ + atanassovK α x₂ y₂ := by
  simp only [atanassovK_def]; ring

/-- Homogeneity of `atanassovK` in `(x, y)`. -/
theorem atanassovK_smul (α k x y : ℝ) :
    atanassovK α (k * x) (k * y) = k * atanassovK α x y := by simp only [atanassovK_def]; ring

/-- Difference identity $K_\beta(x, y) - K_\alpha(x, y) = (\beta - \alpha)(y - x)$. -/
theorem atanassovK_sub_atanassovK (α β x y : ℝ) :
    atanassovK β x y - atanassovK α x y = (β - α) * (y - x) := by simp only [atanassovK_def]; ring

/-- The interval order $\preceq_{\alpha,\beta}$ generated lexicographically by $(K_\alpha, K_\beta)$
on interval endpoints. -/
def alphaBetaLe (α β : ℝ) (a b : NonemptyInterval ℝ) : Prop :=
  pairLexLe (atanassovK α a.fst a.snd, atanassovK β a.fst a.snd)
    (atanassovK α b.fst b.snd, atanassovK β b.fst b.snd)
theorem alphaBetaLe_def (α β : ℝ) (a b : NonemptyInterval ℝ) :
    alphaBetaLe α β a b = pairLexLe (atanassovK α a.fst a.snd, atanassovK β a.fst a.snd)
      (atanassovK α b.fst b.snd, atanassovK β b.fst b.snd) := rfl
@[simp, grind =] theorem alphaBetaLe_iff {α β : ℝ} {a b : NonemptyInterval ℝ} :
    alphaBetaLe α β a b ↔ pairLexLe (atanassovK α a.fst a.snd, atanassovK β a.fst a.snd)
      (atanassovK α b.fst b.snd, atanassovK β b.fst b.snd) := Iff.rfl

/-- For any distinct real parameters `α ≠ β`, `alphaBetaLe α β` is a total order. -/
theorem isLinearOrder_alphaBetaLe {α β : ℝ} (hne : α ≠ β) :
    IsLinearOrder (NonemptyInterval ℝ) (alphaBetaLe α β) := by
  refine InvImage.isLinearOrder (r := pairLexLe)
    (f := fun a : NonemptyInterval ℝ ↦ (atanassovK α a.fst a.snd, atanassovK β a.fst a.snd)) ?_
  intro a b h
  rcases Prod.mk.inj h with ⟨hα, hβ⟩
  have hsub : (β - α) * (a.snd - a.fst) = (β - α) * (b.snd - b.fst) := by
    linarith [atanassovK_sub_atanassovK α β a.fst a.snd, atanassovK_sub_atanassovK α β b.fst b.snd]
  have hlen : a.snd - a.fst = b.snd - b.fst := mul_left_cancel₀ (sub_ne_zero.mpr hne.symm) hsub
  have hα' : a.fst + α * (a.snd - a.fst) = b.fst + α * (b.snd - b.fst) := by
    simp only [atanassovK_def] at hα; ring_nf at hα ⊢; exact hα
  rw [hlen] at hα'
  have hfst : a.fst = b.fst := by linarith
  ext <;> [exact hfst; linarith]

/-- For `α, β ∈ [0, 1]` with `α ≠ β`, `alphaBetaLe α β` is an admissible order. -/
theorem isAdmissibleOrder_alphaBetaLe {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    (hne : α ≠ β) : IsAdmissibleOrder (alphaBetaLe α β) := by
  let _ := isLinearOrder_alphaBetaLe hne
  refine { of_latticeLe := fun a b hab ↦ ?_ }
  rcases hα with ⟨hα0, hα1⟩; rcases hβ with ⟨hβ0, hβ1⟩; rcases hab with ⟨h1, h2⟩
  have hkα : atanassovK α a.fst a.snd ≤ atanassovK α b.fst b.snd := by
    simp only [atanassovK_def]; nlinarith
  have hkβ : atanassovK β a.fst a.snd ≤ atanassovK β b.fst b.snd := by
    simp only [atanassovK_def]; nlinarith
  rw [alphaBetaLe_iff, pairLexLe_iff]
  exact hkα.lt_or_eq.elim .inl fun heq ↦ .inr ⟨heq, hkβ⟩

/-- For `α, β ∈ [0, 1]` with `α ≠ β`, `alphaBetaLe α β` is a generated admissible order. -/
theorem isGeneratedAdmissibleOrder_alphaBetaLe {α β : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hβ : β ∈ Set.Icc 0 1) (hne : α ≠ β) :
    IsGeneratedAdmissibleOrder (alphaBetaLe α β) :=
  ⟨isAdmissibleOrder_alphaBetaLe hα hβ hne,
    fun p ↦ atanassovK α p.1 p.2, fun p ↦ atanassovK β p.1 p.2,
    (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd),
    (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd),
    fun _ _ _ _ _ _ ↦ Iff.rfl⟩

/-- Bustince's upper-tie-breaking order $\preceq_{\alpha+}$, comparing $K_\alpha(\underline{a},
\overline{a})$ first and interval length $\overline{a} - \underline{a}$ second. -/
def alphaPlusLe (α : ℝ) (a b : NonemptyInterval ℝ) : Prop :=
  pairLexLe (atanassovK α a.fst a.snd, a.snd - a.fst)
    (atanassovK α b.fst b.snd, b.snd - b.fst)
theorem alphaPlusLe_def (α : ℝ) (a b : NonemptyInterval ℝ) :
    alphaPlusLe α a b = pairLexLe (atanassovK α a.fst a.snd, a.snd - a.fst)
      (atanassovK α b.fst b.snd, b.snd - b.fst) := rfl
@[simp, grind =] theorem alphaPlusLe_iff {α : ℝ} {a b : NonemptyInterval ℝ} :
    alphaPlusLe α a b ↔ pairLexLe (atanassovK α a.fst a.snd, a.snd - a.fst)
      (atanassovK α b.fst b.snd, b.snd - b.fst) := Iff.rfl

/-- Bustince's lower-tie-breaking order $\preceq_{\alpha-}$, comparing $K_\alpha(\underline{a},
\overline{a})$ first and reverse interval length second. -/
def alphaMinusLe (α : ℝ) (a b : NonemptyInterval ℝ) : Prop :=
  pairLexLe (atanassovK α a.fst a.snd, b.snd - b.fst)
    (atanassovK α b.fst b.snd, a.snd - a.fst)
theorem alphaMinusLe_def (α : ℝ) (a b : NonemptyInterval ℝ) :
    alphaMinusLe α a b = pairLexLe (atanassovK α a.fst a.snd, b.snd - b.fst)
      (atanassovK α b.fst b.snd, a.snd - a.fst) := rfl
@[simp, grind =] theorem alphaMinusLe_iff {α : ℝ} {a b : NonemptyInterval ℝ} :
    alphaMinusLe α a b ↔ pairLexLe (atanassovK α a.fst a.snd, b.snd - b.fst)
      (atanassovK α b.fst b.snd, a.snd - a.fst) := Iff.rfl

/-- Whenever `α < β`, `alphaBetaLe α β` coincides with `alphaPlusLe α`. -/
theorem alphaBetaLe_eq_alphaPlusLe {α β : ℝ} (h : α < β) :
    alphaBetaLe α β = alphaPlusLe α := by
  ext a b; simp only [alphaBetaLe_iff, alphaPlusLe_iff, pairLexLe_iff]
  have hpos : 0 < β - α := sub_pos.mpr h
  have hsub_a := atanassovK_sub_atanassovK α β a.fst a.snd
  have hsub_b := atanassovK_sub_atanassovK α β b.fst b.snd
  constructor <;> rintro (hlt | ⟨heq, hle⟩)
  · exact .inl hlt
  · exact .inr ⟨heq, le_of_mul_le_mul_left (by linarith) hpos⟩
  · exact .inl hlt
  · exact .inr ⟨heq, by linarith [mul_le_mul_of_nonneg_left hle hpos.le]⟩

/-- Whenever `β < α`, `alphaBetaLe α β` coincides with `alphaMinusLe α`. -/
theorem alphaBetaLe_eq_alphaMinusLe {α β : ℝ} (h : β < α) :
    alphaBetaLe α β = alphaMinusLe α := by
  ext a b; simp only [alphaBetaLe_iff, alphaMinusLe_iff, pairLexLe_iff]
  have hpos : 0 < α - β := sub_pos.mpr h
  have hsub_a := atanassovK_sub_atanassovK α β a.fst a.snd
  have hsub_b := atanassovK_sub_atanassovK α β b.fst b.snd
  constructor <;> rintro (hlt | ⟨heq, hle⟩)
  · exact .inl hlt
  · exact .inr ⟨heq, le_of_mul_le_mul_left (by linarith) hpos⟩
  · exact .inl hlt
  · exact .inr ⟨heq, by linarith [mul_le_mul_of_nonneg_left hle hpos.le]⟩

/-- For every `α ∈ [0, 1)`, `alphaPlusLe α` is an admissible order. -/
theorem isAdmissibleOrder_alphaPlusLe {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    IsAdmissibleOrder (alphaPlusLe α) :=
  alphaBetaLe_eq_alphaPlusLe hα.2 ▸
    isAdmissibleOrder_alphaBetaLe ⟨hα.1, hα.2.le⟩ ⟨zero_le_one, le_rfl⟩ hα.2.ne

/-- For every `α ∈ (0, 1]`, `alphaMinusLe α` is an admissible order. -/
theorem isAdmissibleOrder_alphaMinusLe {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    IsAdmissibleOrder (alphaMinusLe α) :=
  alphaBetaLe_eq_alphaMinusLe hα.1 ▸
    isAdmissibleOrder_alphaBetaLe ⟨hα.1.le, hα.2⟩ ⟨le_rfl, zero_le_one⟩ hα.1.ne'

/-- The type 1 lexicographic order coincides with $\preceq_{0+}$. -/
theorem lex1Le_eq_alphaPlusLe_zero : lex1Le = alphaPlusLe 0 := by
  ext a b; simp only [lex1Le_iff, alphaPlusLe_iff, pairLexLe_iff, atanassovK_apply]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;> [exact .inl (by linarith);
    exact .inr ⟨by linarith, by linarith⟩; exact .inl (by linarith);
    exact .inr ⟨by linarith, by linarith⟩]

/-- The type 2 lexicographic order coincides with $\preceq_{1-}$. -/
theorem lex2Le_eq_alphaMinusLe_one : lex2Le = alphaMinusLe 1 := by
  ext a b; simp only [lex2Le_iff, alphaMinusLe_iff, pairLexLe_iff, atanassovK_apply]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;> [exact .inl (by linarith);
    exact .inr ⟨by linarith, by linarith⟩; exact .inl (by linarith);
    exact .inr ⟨by linarith, by linarith⟩]

/-- The Xu and Yager order coincides with $\preceq_{(1/2)+}$. -/
theorem xuYagerLe_eq_alphaPlusLe_half : xuYagerLe = alphaPlusLe (1 / 2) := by
  ext a b; simp only [xuYagerLe_iff, alphaPlusLe_iff, pairLexLe_iff, atanassovK_apply]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;> [exact .inl (by linarith);
    exact .inr ⟨by linarith, h2⟩; exact .inl (by linarith); exact .inr ⟨by linarith, h2⟩]

/-- For `0 < β`, `lex1Le` coincides with `alphaBetaLe 0 β`. -/
theorem lex1Le_eq_alphaBetaLe {β : ℝ} (hβ : 0 < β) : lex1Le = alphaBetaLe 0 β := by
  rw [lex1Le_eq_alphaPlusLe_zero, alphaBetaLe_eq_alphaPlusLe hβ]

/-- For `β < 1`, `lex2Le` coincides with `alphaBetaLe 1 β`. -/
theorem lex2Le_eq_alphaBetaLe {β : ℝ} (hβ : β < 1) : lex2Le = alphaBetaLe 1 β := by
  rw [lex2Le_eq_alphaMinusLe_one, alphaBetaLe_eq_alphaMinusLe hβ]

/-- For `1 / 2 < β`, `xuYagerLe` coincides with `alphaBetaLe (1 / 2) β`. -/
theorem xuYagerLe_eq_alphaBetaLe {β : ℝ} (hβ : 1 / 2 < β) :
    xuYagerLe = alphaBetaLe (1 / 2) β := by
  rw [xuYagerLe_eq_alphaPlusLe_half, alphaBetaLe_eq_alphaPlusLe hβ]

/-! ### Private coordinatewise stepping helper -/

private lemma rel_of_coord_step {X : Type*} {n : ℕ} {r : X → X → Prop} [IsPreorder X r]
    {h : (Fin n → X) → X}
    (hstep : ∀ (a : Fin n → X) (i : Fin n) (b : X),
      r (a i) b → r (h a) (h (Function.update a i b)))
    (a b : Fin n → X) (hab : ∀ i, r (a i) (b i)) : r (h a) (h b) := by
  let c : ℕ → Fin n → X := fun k j ↦ if (j : ℕ) < k then b j else a j
  have hc0 : c 0 = a := by ext j; simp [c]
  have hcn : c n = b := by ext j; simp [c, j.isLt]
  have hchain : ∀ k : ℕ, k ≤ n → r (h (c 0)) (h (c k)) := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ refl_of r _
    | succ k ih =>
      intro hk
      let ik : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have hck : c k ik = a ik := by simp [c, ik]
      have hupd : Function.update (c k) ik (b ik) = c (k + 1) := by
        ext j; by_cases hj : j = ik
        · subst hj; simp [c, ik]
        · have hjne : (j : ℕ) ≠ k := fun heq ↦ hj (Fin.ext heq)
          have hiff : ((j : ℕ) < k) ↔ ((j : ℕ) < k + 1) := by omega
          simp [Function.update_of_ne hj, c, hiff]
      exact trans_of r (ih (Nat.le_of_succ_le hk))
        (hupd ▸ hstep (c k) ik (b ik) (hck ▸ hab ik))
  rw [← hc0, ← hcn]; exact hchain n le_rfl

/-! ### Section 3: Average functions for numbers -/

/-- Lower endpoint $\mathbf{0}_I$ of $I$ as an element of `↥(I : Set ℝ)`. -/
def intervalBot (I : NonemptyInterval ℝ) : ↥(I : Set ℝ) :=
  ⟨I.fst, Set.left_mem_Icc.mpr I.fst_le_snd⟩
theorem intervalBot_def (I : NonemptyInterval ℝ) :
    intervalBot I = ⟨I.fst, Set.left_mem_Icc.mpr I.fst_le_snd⟩ := rfl
@[simp, grind =] theorem coe_intervalBot (I : NonemptyInterval ℝ) :
    ((intervalBot I : ↥(I : Set ℝ)) : ℝ) = I.fst := rfl

/-- Upper endpoint $\mathbf{1}_I$ of $I$ as an element of `↥(I : Set ℝ)`. -/
def intervalTop (I : NonemptyInterval ℝ) : ↥(I : Set ℝ) :=
  ⟨I.snd, Set.right_mem_Icc.mpr I.fst_le_snd⟩
theorem intervalTop_def (I : NonemptyInterval ℝ) :
    intervalTop I = ⟨I.snd, Set.right_mem_Icc.mpr I.fst_le_snd⟩ := rfl
@[simp, grind =] theorem coe_intervalTop (I : NonemptyInterval ℝ) :
    ((intervalTop I : ↥(I : Set ℝ)) : ℝ) = I.snd := rfl

/-- A numerical operator $f : I^n \to I$ is internal if every output lies between the minimum and
maximum of its inputs. -/
def IsInternalNum {n : ℕ} [NeZero n] (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) : Prop :=
  ∀ x, Finset.univ.inf' Finset.univ_nonempty x ≤ f x ∧
    f x ≤ Finset.univ.sup' Finset.univ_nonempty x
theorem isInternalNum_def {n : ℕ} [NeZero n] (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) :
    IsInternalNum I f = ∀ x, Finset.univ.inf' Finset.univ_nonempty x ≤ f x ∧
      f x ≤ Finset.univ.sup' Finset.univ_nonempty x := rfl
@[simp, grind =] theorem isInternalNum_iff {n : ℕ} [NeZero n] {I : NonemptyInterval ℝ}
    {f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)} :
    IsInternalNum I f ↔ ∀ x, Finset.univ.inf' Finset.univ_nonempty x ≤ f x ∧
      f x ≤ Finset.univ.sup' Finset.univ_nonempty x := Iff.rfl

/-- A numerical operator $f : I^n \to I$ is increasing under single-coordinate increases. -/
def IsIncreasingNum {n : ℕ} (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) : Prop :=
  ∀ (x : Fin n → ↥(I : Set ℝ)) (i : Fin n) (y : ↥(I : Set ℝ)),
    x i < y → f x ≤ f (Function.update x i y)
theorem isIncreasingNum_def {n : ℕ} (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) :
    IsIncreasingNum I f = ∀ (x : Fin n → ↥(I : Set ℝ)) (i : Fin n) (y : ↥(I : Set ℝ)),
      x i < y → f x ≤ f (Function.update x i y) := rfl
@[simp, grind =] theorem isIncreasingNum_iff {n : ℕ} {I : NonemptyInterval ℝ}
    {f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)} :
    IsIncreasingNum I f ↔ ∀ (x : Fin n → ↥(I : Set ℝ)) (i : Fin n) (y : ↥(I : Set ℝ)),
      x i < y → f x ≤ f (Function.update x i y) := Iff.rfl

/-- A numerical operator $f : I^n \to I$ is strictly increasing under single-coordinate increases.
-/
def IsStrictlyIncreasingNum {n : ℕ} (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) : Prop :=
  ∀ (x : Fin n → ↥(I : Set ℝ)) (i : Fin n) (y : ↥(I : Set ℝ)),
    x i < y → f x < f (Function.update x i y)
theorem isStrictlyIncreasingNum_def {n : ℕ} (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) :
    IsStrictlyIncreasingNum I f = ∀ (x : Fin n → ↥(I : Set ℝ)) (i : Fin n) (y : ↥(I : Set ℝ)),
      x i < y → f x < f (Function.update x i y) := rfl
@[simp, grind =] theorem isStrictlyIncreasingNum_iff {n : ℕ} {I : NonemptyInterval ℝ}
    {f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)} :
    IsStrictlyIncreasingNum I f ↔ ∀ (x : Fin n → ↥(I : Set ℝ)) (i : Fin n) (y : ↥(I : Set ℝ)),
      x i < y → f x < f (Function.update x i y) := Iff.rfl

/-- Equivalence between `IsIncreasingNum` and tuplewise `Monotone` on $I^n$. -/
theorem isIncreasingNum_iff_monotone {n : ℕ} {I : NonemptyInterval ℝ}
    {f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)} :
    IsIncreasingNum I f ↔ Monotone f := by
  refine ⟨fun hf a b hab ↦ rel_of_coord_step (r := (· ≤ ·)) (fun x i y hxy ↦ ?_) a b hab,
    fun hf x i y hxy ↦ hf fun j ↦ ?_⟩
  · exact hxy.lt_or_eq.elim (hf x i y) fun e ↦ by subst e; simp
  · by_cases hj : j = i <;> [subst hj; skip] <;> simp [*, hxy.le]

/-- The standard unit closed interval `[0, 1]` as a `NonemptyInterval ℝ`. -/
def unitClosedInterval : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
theorem unitClosedInterval_def : unitClosedInterval = ⟨(0, 1), by norm_num⟩ := rfl
@[simp, grind =] theorem fst_unitClosedInterval : unitClosedInterval.fst = 0 := rfl
@[simp, grind =] theorem snd_unitClosedInterval : unitClosedInterval.snd = 1 := rfl
@[simp] theorem coe_unitClosedInterval : (unitClosedInterval : Set ℝ) = Set.Icc 0 1 := rfl

/-- Cauchy-type internal binary operator on `[0, 1]^2` that takes `max` on
`([0, 1/2] × [0, 1/2]) ∪ ([1/2, 1] × [1/2, 1])` and `min` otherwise. -/
noncomputable def cauchyExample
    (x : Fin 2 → ↥(unitClosedInterval : Set ℝ)) : ↥(unitClosedInterval : Set ℝ) :=
  if ((x 0 : ℝ) ≤ 1 / 2 ∧ (x 1 : ℝ) ≤ 1 / 2) ∨ (1 / 2 ≤ (x 0 : ℝ) ∧ 1 / 2 ≤ (x 1 : ℝ)) then
    max (x 0) (x 1) else min (x 0) (x 1)
theorem cauchyExample_def (x : Fin 2 → ↥(unitClosedInterval : Set ℝ)) :
    cauchyExample x =
      if ((x 0 : ℝ) ≤ 1 / 2 ∧ (x 1 : ℝ) ≤ 1 / 2) ∨ (1 / 2 ≤ (x 0 : ℝ) ∧ 1 / 2 ≤ (x 1 : ℝ)) then
        max (x 0) (x 1) else min (x 0) (x 1) := rfl

/-- The operator `cauchyExample` is internal on `[0, 1]^2`. -/
theorem isInternalNum_cauchyExample : IsInternalNum unitClosedInterval cauchyExample := fun x ↦ by
  have hinf : Finset.univ.inf' Finset.univ_nonempty x ≤ min (x 0) (x 1) :=
    le_min (Finset.inf'_le x (Finset.mem_univ 0)) (Finset.inf'_le x (Finset.mem_univ 1))
  have hsup : max (x 0) (x 1) ≤ Finset.univ.sup' Finset.univ_nonempty x :=
    max_le (Finset.le_sup' x (Finset.mem_univ 0)) (Finset.le_sup' x (Finset.mem_univ 1))
  rw [cauchyExample_def]; split_ifs
  · exact ⟨hinf.trans min_le_max, hsup⟩
  · exact ⟨hinf, min_le_max.trans hsup⟩

/-- Explicit non-monotonicity evaluation for `cauchyExample`:
`cauchyExample (0.2, 0.45) = 0.45 > 0.2 = cauchyExample (0.2, 0.6)`. -/
theorem cauchyExample_eval_witness :
    (cauchyExample ![⟨0.2, by norm_num⟩, ⟨0.45, by norm_num⟩] : ℝ) = 0.45 ∧
      (cauchyExample ![⟨0.2, by norm_num⟩, ⟨0.6, by norm_num⟩] : ℝ) = 0.2 := by
  constructor <;> rw [cauchyExample_def] <;> split_ifs with h
  · change max (0.2 : ℝ) 0.45 = 0.45; norm_num
  · exfalso; exact h (.inl (by norm_num))
  · exfalso; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · change (0.6 : ℝ) ≤ 1 / 2 at h2; norm_num at h2
    · change 1 / 2 ≤ (0.2 : ℝ) at h1; norm_num at h1
  · change min (0.2 : ℝ) 0.6 = 0.2; norm_num

/-- Despite being internal, `cauchyExample` is not increasing on `[0, 1]^2`. -/
theorem not_isIncreasingNum_cauchyExample : ¬ IsIncreasingNum unitClosedInterval cauchyExample := by
  intro hinc
  have hlt : (⟨0.45, by norm_num⟩ : ↥(unitClosedInterval : Set ℝ)) < ⟨0.6, by norm_num⟩ := by
    change (0.45 : ℝ) < 0.6; norm_num
  have hle := hinc ![⟨0.2, by norm_num⟩, ⟨0.45, by norm_num⟩] 1 ⟨0.6, by norm_num⟩ hlt
  have hupd : Function.update (![⟨0.2, by norm_num⟩, ⟨0.45, by norm_num⟩] :
      Fin 2 → ↥(unitClosedInterval : Set ℝ)) 1 ⟨0.6, by norm_num⟩ =
      ![⟨0.2, by norm_num⟩, ⟨0.6, by norm_num⟩] := by ext i; fin_cases i <;> rfl
  rw [hupd] at hle
  have hle_real : (cauchyExample ![⟨0.2, by norm_num⟩, ⟨0.45, by norm_num⟩] : ℝ) ≤
      (cauchyExample ![⟨0.2, by norm_num⟩, ⟨0.6, by norm_num⟩] : ℝ) := hle
  rcases cauchyExample_eval_witness with ⟨he1, he2⟩
  rw [he1, he2] at hle_real; norm_num at hle_real

/-- A numerical operator $f : I^n \to I$ is an aggregation function if it is increasing and fixes
both boundary constants $\mathbf{0}_I$ and $\mathbf{1}_I$. -/
def IsNumAggregation {n : ℕ} (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) : Prop :=
  IsIncreasingNum I f ∧
    f (fun _ ↦ intervalBot I) = intervalBot I ∧ f (fun _ ↦ intervalTop I) = intervalTop I
theorem isNumAggregation_def {n : ℕ} (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) :
    IsNumAggregation I f = (IsIncreasingNum I f ∧
      f (fun _ ↦ intervalBot I) = intervalBot I ∧
      f (fun _ ↦ intervalTop I) = intervalTop I) := rfl
@[simp, grind =] theorem isNumAggregation_iff {n : ℕ} {I : NonemptyInterval ℝ}
    {f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)} :
    IsNumAggregation I f ↔ IsIncreasingNum I f ∧
      f (fun _ ↦ intervalBot I) = intervalBot I ∧
      f (fun _ ↦ intervalTop I) = intervalTop I := Iff.rfl

/-- Diagonal section $\delta_F(x) = F(x, \dots, x)$ of an $n$-ary function $F$ on $I^n$. -/
def diagonalSection {n : ℕ} (I : NonemptyInterval ℝ) {α : Type*}
    (F : (Fin n → ↥(I : Set ℝ)) → α) (x : ↥(I : Set ℝ)) : α := F (fun _ ↦ x)
theorem diagonalSection_def {n : ℕ} (I : NonemptyInterval ℝ) {α : Type*}
    (F : (Fin n → ↥(I : Set ℝ)) → α) (x : ↥(I : Set ℝ)) :
    diagonalSection I F x = F (fun _ ↦ x) := rfl
@[simp, grind =] theorem diagonalSection_apply {n : ℕ} (I : NonemptyInterval ℝ) {α : Type*}
    (F : (Fin n → ↥(I : Set ℝ)) → α) (x : ↥(I : Set ℝ)) :
    diagonalSection I F x = F (fun _ ↦ x) := rfl

/-- A function $F : I^n \to \alpha$ into a preordered codomain is idempotizable if its diagonal
section is strictly increasing and has the same range as $F$. -/
def IsIdempotizable {n : ℕ} (I : NonemptyInterval ℝ) {α : Type*} [Preorder α]
    (F : (Fin n → ↥(I : Set ℝ)) → α) : Prop :=
  StrictMono (diagonalSection I F) ∧ Set.range (diagonalSection I F) = Set.range F
theorem isIdempotizable_def {n : ℕ} (I : NonemptyInterval ℝ) {α : Type*} [Preorder α]
    (F : (Fin n → ↥(I : Set ℝ)) → α) :
    IsIdempotizable I F =
      (StrictMono (diagonalSection I F) ∧ Set.range (diagonalSection I F) = Set.range F) := rfl
@[simp, grind =] theorem isIdempotizable_iff {n : ℕ} {I : NonemptyInterval ℝ} {α : Type*}
    [Preorder α] {F : (Fin n → ↥(I : Set ℝ)) → α} :
    IsIdempotizable I F ↔
      StrictMono (diagonalSection I F) ∧ Set.range (diagonalSection I F) = Set.range F := Iff.rfl

/-- A numerical operator $f : I^n \to I$ is idempotent if $f(x, \dots, x) = x$ for every $x \in I$.
-/
def IsIdempotentNum {n : ℕ} (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) : Prop := ∀ x, f (fun _ ↦ x) = x
theorem isIdempotentNum_def {n : ℕ} (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) :
    IsIdempotentNum I f = ∀ x, f (fun _ ↦ x) = x := rfl
@[simp, grind =] theorem isIdempotentNum_iff {n : ℕ} {I : NonemptyInterval ℝ}
    {f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)} :
    IsIdempotentNum I f ↔ ∀ x, f (fun _ ↦ x) = x := Iff.rfl

/-- Binary product operator $g(x, y) = x y$ on `[0, 1]^2`. -/
def prodUnitSquare
    (x : Fin 2 → ↥(unitClosedInterval : Set ℝ)) : ↥(unitClosedInterval : Set ℝ) :=
  ⟨(x 0 : ℝ) * (x 1 : ℝ), mul_nonneg (x 0).2.1 (x 1).2.1,
    (mul_le_mul_of_nonneg_left (x 1).2.2 (x 0).2.1).trans (by simpa using (x 0).2.2)⟩
theorem prodUnitSquare_def (x : Fin 2 → ↥(unitClosedInterval : Set ℝ)) :
    (prodUnitSquare x : ℝ) = (x 0 : ℝ) * (x 1 : ℝ) := rfl
@[simp, grind =] theorem coe_prodUnitSquare (x : Fin 2 → ↥(unitClosedInterval : Set ℝ)) :
    (prodUnitSquare x : ℝ) = (x 0 : ℝ) * (x 1 : ℝ) := rfl

/-- The product operator on `[0, 1]^2` is idempotizable (into `ℝ` and `EReal`), yet not idempotent.
-/
theorem isIdempotizable_and_not_idempotent_prodUnitSquare :
    IsIdempotizable unitClosedInterval (fun x ↦ (prodUnitSquare x : ℝ)) ∧
      IsIdempotizable unitClosedInterval (fun x ↦ ((prodUnitSquare x : ℝ) : EReal)) ∧
      ¬ IsIdempotentNum unitClosedInterval prodUnitSquare := by
  have hstrict : StrictMono
      (diagonalSection unitClosedInterval fun x ↦ (prodUnitSquare x : ℝ)) :=
    fun a _ hab ↦ mul_self_lt_mul_self a.2.1 hab
  have hrange : Set.range (diagonalSection unitClosedInterval fun x ↦ (prodUnitSquare x : ℝ)) =
      Set.range (fun x ↦ (prodUnitSquare x : ℝ)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨a, rfl⟩; exact ⟨fun _ ↦ a, rfl⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨⟨Real.sqrt (prodUnitSquare x : ℝ), Real.sqrt_nonneg _,
        Real.sqrt_le_one.mpr (prodUnitSquare x).2.2⟩, Real.mul_self_sqrt (prodUnitSquare x).2.1⟩
  refine ⟨⟨hstrict, hrange⟩, ⟨fun _ _ hab ↦ EReal.coe_lt_coe_iff.mpr (hstrict hab), ?_⟩, ?_⟩
  · ext z; simp only [Set.mem_range, diagonalSection_apply]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, ha⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    have hmem : (prodUnitSquare x : ℝ) ∈
        Set.range (diagonalSection unitClosedInterval fun y ↦ (prodUnitSquare y : ℝ)) := by
      rw [hrange]; exact ⟨x, rfl⟩
    rcases hmem with ⟨a, ha⟩
    exact ⟨a, (congrArg (fun t : ℝ ↦ (t : EReal)) ha).trans hx⟩
  · intro hidem
    have hhalf := congrArg Subtype.val (hidem ⟨1 / 2, by norm_num⟩)
    simp only [coe_prodUnitSquare] at hhalf; norm_num at hhalf

/-- Grabisch's characterization of a numerical average function on $I^n$: $f$ factors an
increasing idempotizable function $F : I^n \to \mathbb{R}$ as $F = \delta_F \circ f$. -/
def IsGrabischAverage {n : ℕ} (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) : Prop :=
  ∃ F : (Fin n → ↥(I : Set ℝ)) → ℝ,
    Monotone F ∧ IsIdempotizable I F ∧ F = diagonalSection I F ∘ f
theorem isGrabischAverage_def {n : ℕ} (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) :
    IsGrabischAverage I f = ∃ F : (Fin n → ↥(I : Set ℝ)) → ℝ,
      Monotone F ∧ IsIdempotizable I F ∧ F = diagonalSection I F ∘ f := rfl
@[simp, grind =] theorem isGrabischAverage_iff {n : ℕ} {I : NonemptyInterval ℝ}
    {f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)} :
    IsGrabischAverage I f ↔ ∃ F : (Fin n → ↥(I : Set ℝ)) → ℝ,
      Monotone F ∧ IsIdempotizable I F ∧ F = diagonalSection I F ∘ f := Iff.rfl

/-- Three-way equivalence of numerical average definitions on $I^n$:
(1) idempotent and increasing, (2) internal and increasing, and (3) Grabisch average. -/
theorem numAverage_tfae {n : ℕ} [NeZero n] (I : NonemptyInterval ℝ)
    (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) :
    List.TFAE [IsIdempotentNum I f ∧ IsIncreasingNum I f,
      IsInternalNum I f ∧ IsIncreasingNum I f, IsGrabischAverage I f] := by
  tfae_have 1 → 2 := by
    rintro ⟨hidem, hinc⟩
    have hmono : Monotone f := isIncreasingNum_iff_monotone.mp hinc
    refine ⟨fun x ↦ ?_, hinc⟩
    let m := Finset.univ.inf' Finset.univ_nonempty x
    let M := Finset.univ.sup' Finset.univ_nonempty x
    exact ⟨(hidem m).symm.trans_le (hmono fun i ↦ Finset.inf'_le x (Finset.mem_univ i)),
      (hmono fun i ↦ Finset.le_sup' x (Finset.mem_univ i)).trans_eq (hidem M)⟩
  tfae_have 2 → 1 := by
    rintro ⟨hint, hinc⟩; refine ⟨fun a ↦ ?_, hinc⟩
    rcases hint (fun _ ↦ a) with ⟨h1, h2⟩
    simp only [Finset.inf'_const, Finset.sup'_const] at h1 h2; exact le_antisymm h2 h1
  tfae_have 1 → 3 := by
    rintro ⟨hidem, hinc⟩; rw [isIdempotentNum_iff] at hidem
    have hmono : Monotone f := isIncreasingNum_iff_monotone.mp hinc
    refine ⟨fun x ↦ (f x : ℝ), fun _ _ hab ↦ hmono hab, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab; change (f (fun _ ↦ a) : ℝ) < (f (fun _ ↦ b) : ℝ)
      rw [hidem a, hidem b]; exact hab
    · ext y; simp only [Set.mem_range, diagonalSection_apply, hidem]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, by rw [hidem a, ha]⟩, fun ⟨x, hx⟩ ↦ ⟨f x, hx⟩⟩
    · ext x; simp [diagonalSection_apply, hidem (f x)]
  tfae_have 3 → 1 := by
    rintro ⟨F, hFmono, ⟨hstrict, _⟩, hFeq⟩
    have hidem : IsIdempotentNum I f := fun a ↦
      (hstrict.injective (congrFun hFeq (fun _ ↦ a))).symm
    have hmono : Monotone f := fun x y hxy ↦ by
      have hFxy : F x ≤ F y := hFmono hxy
      rw [congrFun hFeq x, congrFun hFeq y] at hFxy; exact hstrict.le_iff_le.mp hFxy
    exact ⟨hidem, isIncreasingNum_iff_monotone.mpr hmono⟩
  tfae_finish

/-- Pairwise equivalence between Grabisch averages and idempotent increasing operators on $I^n$. -/
theorem isGrabischAverage_iff_idempotent_and_increasing {n : ℕ} [NeZero n]
    (I : NonemptyInterval ℝ) (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) :
    IsGrabischAverage I f ↔ IsIdempotentNum I f ∧ IsIncreasingNum I f :=
  (numAverage_tfae I f).out 3 1

/-- Pairwise equivalence between idempotent increasing and internal increasing operators on $I^n$.
-/
theorem isIdempotentNum_and_increasing_iff_internal_and_increasing {n : ℕ} [NeZero n]
    (I : NonemptyInterval ℝ) (f : (Fin n → ↥(I : Set ℝ)) → ↥(I : Set ℝ)) :
    IsIdempotentNum I f ∧ IsIncreasingNum I f ↔ IsInternalNum I f ∧ IsIncreasingNum I f :=
  (numAverage_tfae I f).out 1 2

/-! ### Section 3: Classical real operators ($m$-th root, power mean, extrema, median) -/

/-- Real $m$-th root operator extending the principal non-negative $m$-th root odd-symmetrically to
negative arguments. -/
noncomputable def realNthRoot (m : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1 / (m : ℝ)) else -((-x) ^ (1 / (m : ℝ)))
theorem realNthRoot_def (m : ℕ) (x : ℝ) :
    realNthRoot m x = if 0 ≤ x then x ^ (1 / (m : ℝ)) else -((-x) ^ (1 / (m : ℝ))) := rfl

/-- Evaluation of `realNthRoot` on non-negative arguments. -/
theorem realNthRoot_of_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    realNthRoot m x = x ^ (1 / (m : ℝ)) := by rw [realNthRoot_def]; split_ifs; rfl

/-- Evaluation of `realNthRoot` on strictly negative arguments. -/
theorem realNthRoot_of_neg (m : ℕ) {x : ℝ} (hx : x < 0) :
    realNthRoot m x = -((-x) ^ (1 / (m : ℝ))) := by
  rw [realNthRoot_def]; split_ifs with h <;> [linarith; rfl]

@[simp, grind =] theorem realNthRoot_zero {m : ℕ} (hm : 1 ≤ m) : realNthRoot m 0 = 0 := by
  rw [realNthRoot_of_nonneg m le_rfl]
  exact Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))

@[simp, grind =] theorem realNthRoot_one_right (m : ℕ) : realNthRoot m 1 = 1 := by
  rw [realNthRoot_of_nonneg m zero_le_one, Real.one_rpow]

@[simp, grind =] theorem realNthRoot_one_left (x : ℝ) : realNthRoot 1 x = x := by
  rw [realNthRoot_def]; split_ifs <;> simp

/-- Odd symmetry of `realNthRoot` for `1 ≤ m`. -/
theorem realNthRoot_neg {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    realNthRoot m (-x) = -realNthRoot m x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realNthRoot_of_nonneg m (by linarith), realNthRoot_of_neg m hx, neg_neg]
  · simp [realNthRoot_zero hm]
  · rw [realNthRoot_of_neg m (by linarith), realNthRoot_of_nonneg m hx.le, neg_neg]

/-- Non-negativity of `realNthRoot` on non-negative reals. -/
theorem realNthRoot_nonneg {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ realNthRoot m x := by
  rw [realNthRoot_of_nonneg m hx]; exact Real.rpow_nonneg hx _

/-- Strict monotonicity of `realNthRoot m` on all of `ℝ` for `1 ≤ m`. -/
theorem realNthRoot_strictMono {m : ℕ} (hm : 1 ≤ m) : StrictMono (realNthRoot m) := by
  have hexp : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · rw [realNthRoot_of_nonneg m hx, realNthRoot_of_nonneg m (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy hexp
  · rcases le_or_gt 0 y with hy | hy
    · rw [realNthRoot_of_neg m hx, realNthRoot_of_nonneg m hy]
      linarith [Real.rpow_pos_of_pos (neg_pos.mpr hx) (1 / (m : ℝ)),
        Real.rpow_nonneg hy (1 / (m : ℝ))]
    · rw [realNthRoot_of_neg m hx, realNthRoot_of_neg m hy]
      linarith [Real.rpow_lt_rpow (by linarith : 0 ≤ -y) (by linarith : -y < -x) hexp]

/-- Monotonicity of `realNthRoot m` on `ℝ` for `1 ≤ m`. -/
theorem realNthRoot_mono {m : ℕ} (hm : 1 ≤ m) : Monotone (realNthRoot m) :=
  (realNthRoot_strictMono hm).monotone

/-- Left-inverse identity $\sqrt[m]{x^m} = x$ for $x \ge 0$ and $m \ge 1$. -/
theorem realNthRoot_pow_of_nonneg {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    realNthRoot m (x ^ m) = x := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [realNthRoot_of_nonneg m (pow_nonneg hx m), ← Real.rpow_natCast,
    ← Real.rpow_mul hx, mul_one_div_cancel hm0, Real.rpow_one]

/-- Right-inverse identity $(\sqrt[m]{x})^m = x$ for $x \ge 0$ and $m \ge 1$. -/
theorem pow_realNthRoot_of_nonneg {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (realNthRoot m x) ^ m = x := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [realNthRoot_of_nonneg m hx, ← Real.rpow_natCast,
    ← Real.rpow_mul hx, one_div_mul_cancel hm0, Real.rpow_one]

/-- For odd `m`, `realNthRoot m (x ^ m) = x` holds for every real `x`. -/
theorem Odd.realNthRoot_pow {m : ℕ} (hm : Odd m) (x : ℝ) : realNthRoot m (x ^ m) = x := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  rcases le_or_gt 0 x with hx | hx
  · exact realNthRoot_pow_of_nonneg hm1 hx
  · have hxeq : x ^ m = -((-x) ^ m) := by linarith [hm.neg_pow x]
    rw [hxeq, realNthRoot_neg hm1, realNthRoot_pow_of_nonneg hm1 (by linarith), neg_neg]

/-- For odd `m`, `(realNthRoot m x) ^ m = x` holds for every real `x`. -/
theorem Odd.pow_realNthRoot {m : ℕ} (hm : Odd m) (x : ℝ) : (realNthRoot m x) ^ m = x := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  rcases le_or_gt 0 x with hx | hx
  · exact pow_realNthRoot_of_nonneg hm1 hx
  · conv_lhs => rw [← neg_neg x]
    rw [realNthRoot_neg hm1, hm.neg_pow, pow_realNthRoot_of_nonneg hm1 (by linarith), neg_neg]

/-- Classical generalized real power mean of order $m$:
$m\mathrm{pm}(x_1, \dots, x_n) = \sqrt[m]{\frac{1}{n} \sum_{i=1}^n x_i^m}$. -/
noncomputable def realPowerMean (m : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  realNthRoot m ((∑ i : Fin n, x i ^ m) / (n : ℝ))
theorem realPowerMean_def (m : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    realPowerMean m x = realNthRoot m ((∑ i : Fin n, x i ^ m) / (n : ℝ)) := rfl
@[simp, grind =] theorem realPowerMean_apply (m : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    realPowerMean m x = realNthRoot m ((∑ i : Fin n, x i ^ m) / (n : ℝ)) := rfl

/-- For `m = 1`, `realPowerMean 1` coincides with `ProbabilityTheory.sampleMean`. -/
theorem realPowerMean_one_eq_sampleMean {n : ℕ} (x : Fin n → ℝ) :
    realPowerMean 1 x = ProbabilityTheory.sampleMean x := by
  simp [ProbabilityTheory.sampleMean_apply]

/-- Minimum operator on a nonempty finite real tuple. -/
def realMin {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty x
theorem realMin_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    realMin x = Finset.univ.inf' Finset.univ_nonempty x := rfl
@[simp, grind =] theorem realMin_apply {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    realMin x = Finset.univ.inf' Finset.univ_nonempty x := rfl

/-- Maximum operator on a nonempty finite real tuple. -/
def realMax {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty x
theorem realMax_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    realMax x = Finset.univ.sup' Finset.univ_nonempty x := rfl
@[simp, grind =] theorem realMax_apply {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    realMax x = Finset.univ.sup' Finset.univ_nonempty x := rfl

/-- Central sample median operator on a nonempty finite real tuple. -/
noncomputable def realMedian {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.centralSampleMedian x
theorem realMedian_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    realMedian x = ProbabilityTheory.centralSampleMedian x := rfl
@[simp, grind =] theorem realMedian_apply {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    realMedian x = ProbabilityTheory.centralSampleMedian x := rfl

private theorem orderStatistic_eq_iff_card {n : ℕ} {α : Type*} [LinearOrder α] (k : Fin n)
    (x : Fin n → α) (v : α) :
    TauCeti.orderStatistic k x = v ↔
      (k : ℕ) < (Finset.univ.filter fun i : Fin n ↦ x i ≤ v).card ∧
        (Finset.univ.filter fun i : Fin n ↦ x i < v).card ≤ (k : ℕ) := by
  rw [le_antisymm_iff, TauCeti.orderStatistic_le_iff, ← not_lt, TauCeti.orderStatistic_lt_iff,
    not_lt]

/-- Odd-length median benchmark example: $\mathrm{Me}(1, 8, 3, 5, 4) = 4$. -/
theorem realMedian_example_odd : realMedian ![1, 8, 3, 5, 4] = 4 := by
  let x : Fin 5 → ℝ := ![1, 8, 3, 5, 4]
  change ProbabilityTheory.centralSampleMedian x = 4
  rw [ProbabilityTheory.centralSampleMedian_two_mul_add_one 2 x, orderStatistic_eq_iff_card]
  have hle : (Finset.univ.filter fun i : Fin 5 ↦ x i ≤ 4) = {0, 2, 4} := by
    ext i; fin_cases i <;> norm_num [x]
  have hlt : (Finset.univ.filter fun i : Fin 5 ↦ x i < 4) = {0, 2} := by
    ext i; fin_cases i <;> norm_num [x]
  rw [hle, hlt]; decide

/-- Even-length median benchmark example: $\mathrm{Me}(5, 2, 8, 9, 3, 12) = 6.5$. -/
theorem realMedian_example_even : realMedian ![5, 2, 8, 9, 3, 12] = 6.5 := by
  let x : Fin 6 → ℝ := ![5, 2, 8, 9, 3, 12]
  change ProbabilityTheory.centralSampleMedian x = 6.5
  rw [ProbabilityTheory.centralSampleMedian_two_mul 3 x]
  have h2 : TauCeti.orderStatistic (⟨3 - 1, by omega⟩ : Fin 6) x = 5 := by
    rw [orderStatistic_eq_iff_card]
    have hle : (Finset.univ.filter fun i : Fin 6 ↦ x i ≤ 5) = {0, 1, 4} := by
      ext i; fin_cases i <;> norm_num [x]
    have hlt : (Finset.univ.filter fun i : Fin 6 ↦ x i < 5) = {1, 4} := by
      ext i; fin_cases i <;> norm_num [x]
    rw [hle, hlt]; decide
  have h3 : TauCeti.orderStatistic (⟨3, by omega⟩ : Fin 6) x = 8 := by
    rw [orderStatistic_eq_iff_card]
    have hle : (Finset.univ.filter fun i : Fin 6 ↦ x i ≤ 8) = {0, 1, 2, 4} := by
      ext i; fin_cases i <;> norm_num [x]
    have hlt : (Finset.univ.filter fun i : Fin 6 ↦ x i < 8) = {0, 1, 4} := by
      ext i; fin_cases i <;> norm_num [x]
    rw [hle, hlt]; decide
  rw [h2, h3]; norm_num

/-! ### Section 4 & Section 5.1: Polymorphic idempotency, order-monotonicity, and separability -/

/-- Polymorphic idempotency of an $n$-ary operator $h : X^n \to X$. -/
def IsIdempotent {X : Type*} {n : ℕ} (h : (Fin n → X) → X) : Prop := ∀ a : X, h (fun _ ↦ a) = a
theorem isIdempotent_def {X : Type*} {n : ℕ} (h : (Fin n → X) → X) :
    IsIdempotent h = ∀ a : X, h (fun _ ↦ a) = a := rfl
@[simp, grind =] theorem isIdempotent_iff {X : Type*} {n : ℕ} {h : (Fin n → X) → X} :
    IsIdempotent h ↔ ∀ a : X, h (fun _ ↦ a) = a := Iff.rfl

/-- Single-coordinate order monotonicity of an $n$-ary operator $h : X^n \to X$ with respect to
`r`. -/
def IsOrderIncreasing {X : Type*} {n : ℕ} (r : X → X → Prop) (h : (Fin n → X) → X) : Prop :=
  ∀ (a : Fin n → X) (i : Fin n) (b : X), r (a i) b → r (h a) (h (Function.update a i b))
theorem isOrderIncreasing_def {X : Type*} {n : ℕ} (r : X → X → Prop) (h : (Fin n → X) → X) :
    IsOrderIncreasing r h =
      ∀ (a : Fin n → X) (i : Fin n) (b : X), r (a i) b → r (h a) (h (Function.update a i b)) := rfl
@[simp, grind =] theorem isOrderIncreasing_iff {X : Type*} {n : ℕ} {r : X → X → Prop}
    {h : (Fin n → X) → X} :
    IsOrderIncreasing r h ↔
      ∀ (a : Fin n → X) (i : Fin n) (b : X), r (a i) b → r (h a) (h (Function.update a i b)) :=
  Iff.rfl

/-- Under a preorder `r`, single-coordinate `r`-monotonicity is equivalent to full tuplewise
`r`-monotonicity. -/
theorem isOrderIncreasing_iff_forall_rel {X : Type*} {n : ℕ} {r : X → X → Prop} [IsPreorder X r]
    {h : (Fin n → X) → X} :
    IsOrderIncreasing r h ↔ ∀ a b : Fin n → X, (∀ i, r (a i) (b i)) → r (h a) (h b) := by
  refine ⟨fun hh a b hab ↦ rel_of_coord_step hh a b hab, fun hh a i b hab ↦ ?_⟩
  refine hh a (Function.update a i b) fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa using hab
  · rw [Function.update_of_ne hj]; exact refl_of r (a j)

/-- Strict single-coordinate monotonicity of $h : X^n \to X$ with respect to `lt`. -/
def IsStrictOrderIncreasing {X : Type*} {n : ℕ} (lt : X → X → Prop)
    (h : (Fin n → X) → X) : Prop :=
  ∀ (a : Fin n → X) (i : Fin n) (b : X), lt (a i) b → lt (h a) (h (Function.update a i b))
theorem isStrictOrderIncreasing_def {X : Type*} {n : ℕ} (lt : X → X → Prop)
    (h : (Fin n → X) → X) :
    IsStrictOrderIncreasing lt h =
      ∀ (a : Fin n → X) (i : Fin n) (b : X),
        lt (a i) b → lt (h a) (h (Function.update a i b)) := rfl
@[simp, grind =] theorem isStrictOrderIncreasing_iff {X : Type*} {n : ℕ} {lt : X → X → Prop}
    {h : (Fin n → X) → X} :
    IsStrictOrderIncreasing lt h ↔
      ∀ (a : Fin n → X) (i : Fin n) (b : X), lt (a i) b → lt (h a) (h (Function.update a i b)) :=
  Iff.rfl

/-- On `ℝ`, `IsOrderIncreasing (· ≤ ·) f` is equivalent to weak output growth under `x i < y`. -/
theorem isOrderIncreasing_real_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    IsOrderIncreasing (· ≤ ·) f ↔
      ∀ (x : Fin n → ℝ) (i : Fin n) (y : ℝ), x i < y → f x ≤ f (Function.update x i y) := by
  refine ⟨fun hf x i y hxy ↦ hf x i y hxy.le, fun hf x i y hxy ↦ ?_⟩
  exact hxy.lt_or_eq.elim (hf x i y) fun e ↦ by subst e; simp

/-- Strict coordinatewise monotonicity on a linear order implies weak coordinatewise monotonicity.
-/
theorem IsStrictOrderIncreasing.isOrderIncreasing {X : Type*} [LinearOrder X] {n : ℕ}
    {f : (Fin n → X) → X} (hf : IsStrictOrderIncreasing (· < ·) f) :
    IsOrderIncreasing (· ≤ ·) f :=
  fun x i y hxy ↦ hxy.lt_or_eq.elim (fun hlt ↦ (hf x i y hlt).le) fun e ↦ by subst e; simp

/-- For any odd natural exponent `m` and nonempty arity `n`, `realPowerMean m` is idempotent. -/
theorem isIdempotent_realPowerMean_of_odd {m n : ℕ} [NeZero n] (hm : Odd m) :
    IsIdempotent (realPowerMean m (n := n)) := fun a ↦ by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [hn, Odd.realNthRoot_pow hm]

/-- For any odd natural exponent `m`, `realPowerMean m` is strictly increasing on `ℝ^n`. -/
theorem isStrictOrderIncreasing_realPowerMean_of_odd {m n : ℕ} (hm : Odd m) :
    IsStrictOrderIncreasing (· < ·) (realPowerMean m (n := n)) := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  have hpow : StrictMono (fun t : ℝ ↦ t ^ m) := hm.strictMono_pow
  intro x i y hxy
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [realPowerMean_def, realPowerMean_def]
  refine realNthRoot_strictMono hm1 ((div_lt_div_iff_of_pos_right hn).mpr ?_)
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, by simpa using hpow hxy⟩
  by_cases hj : j = i
  · subst hj; simpa using (hpow hxy).le
  · simp [Function.update_of_ne hj]

/-- For any odd natural exponent `m`, `realPowerMean m` is increasing on `ℝ^n`. -/
theorem isOrderIncreasing_realPowerMean_of_odd {m n : ℕ} (hm : Odd m) :
    IsOrderIncreasing (· ≤ ·) (realPowerMean m (n := n)) :=
  (isStrictOrderIncreasing_realPowerMean_of_odd hm).isOrderIncreasing

/-- Restriction of the $m$-th real power mean to non-negative real tuples `{t : ℝ // 0 ≤ t}`. -/
noncomputable def nonnegRealPowerMean (m : ℕ) {n : ℕ}
    (x : Fin n → {t : ℝ // 0 ≤ t}) : {t : ℝ // 0 ≤ t} :=
  ⟨realPowerMean m (fun i ↦ (x i : ℝ)),
    realNthRoot_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ pow_nonneg (x i).2 m)
      (Nat.cast_nonneg n))⟩
theorem nonnegRealPowerMean_def (m : ℕ) {n : ℕ} (x : Fin n → {t : ℝ // 0 ≤ t}) :
    (nonnegRealPowerMean m x : ℝ) = realPowerMean m (fun i ↦ (x i : ℝ)) := rfl
@[simp, grind =] theorem coe_nonnegRealPowerMean (m : ℕ) {n : ℕ}
    (x : Fin n → {t : ℝ // 0 ≤ t}) :
    (nonnegRealPowerMean m x : ℝ) = realPowerMean m (fun i ↦ (x i : ℝ)) := rfl

/-- For every `1 ≤ m` and nonempty arity `n`, `nonnegRealPowerMean m` is idempotent. -/
theorem isIdempotent_nonnegRealPowerMean {m n : ℕ} [NeZero n] (hm : 1 ≤ m) :
    IsIdempotent (nonnegRealPowerMean m (n := n)) := fun a ↦ by
  ext; have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [hn, realNthRoot_pow_of_nonneg hm a.2]

/-- For every `1 ≤ m`, `nonnegRealPowerMean m` is strictly increasing on `{t : ℝ // 0 ≤ t}^n`. -/
theorem isStrictOrderIncreasing_nonnegRealPowerMean {m n : ℕ} (hm : 1 ≤ m) :
    IsStrictOrderIncreasing (· < ·) (nonnegRealPowerMean m (n := n)) := by
  have hm0 : m ≠ 0 := by omega
  intro x i y hxy
  have hxy' : (x i : ℝ) < (y : ℝ) := hxy
  change (nonnegRealPowerMean m x : ℝ) < (nonnegRealPowerMean m (Function.update x i y) : ℝ)
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [coe_nonnegRealPowerMean, coe_nonnegRealPowerMean, realPowerMean_def, realPowerMean_def]
  refine realNthRoot_strictMono hm ((div_lt_div_iff_of_pos_right hn).mpr ?_)
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · by_cases hj : j = i
    · subst hj
      have hlt : (x j : ℝ) ^ m < (y : ℝ) ^ m := pow_lt_pow_left₀ hxy' (x j).2 hm0
      simpa using hlt.le
    · simp [Function.update_of_ne hj]
  · simpa using pow_lt_pow_left₀ hxy' (x i).2 hm0

/-- For every `1 ≤ m`, `nonnegRealPowerMean m` is increasing on `{t : ℝ // 0 ≤ t}^n`. -/
theorem isOrderIncreasing_nonnegRealPowerMean {m n : ℕ} (hm : 1 ≤ m) :
    IsOrderIncreasing (· ≤ ·) (nonnegRealPowerMean m (n := n)) :=
  (isStrictOrderIncreasing_nonnegRealPowerMean hm).isOrderIncreasing

/-- Idempotency of `realMin` on nonempty finite real tuples. -/
theorem isIdempotent_realMin {n : ℕ} [NeZero n] : IsIdempotent (realMin (n := n)) :=
  fun _ ↦ by simp

/-- Monotonicity of `realMin` on nonempty finite real tuples. -/
theorem isOrderIncreasing_realMin {n : ℕ} [NeZero n] :
    IsOrderIncreasing (· ≤ ·) (realMin (n := n)) := by
  rw [isOrderIncreasing_iff_forall_rel]; intro a b hab; simp only [realMin_def, Finset.le_inf'_iff]
  exact fun i _ ↦ (Finset.inf'_le a (Finset.mem_univ i)).trans (hab i)

/-- Idempotency of `realMax` on nonempty finite real tuples. -/
theorem isIdempotent_realMax {n : ℕ} [NeZero n] : IsIdempotent (realMax (n := n)) :=
  fun _ ↦ by simp

/-- Monotonicity of `realMax` on nonempty finite real tuples. -/
theorem isOrderIncreasing_realMax {n : ℕ} [NeZero n] :
    IsOrderIncreasing (· ≤ ·) (realMax (n := n)) := by
  rw [isOrderIncreasing_iff_forall_rel]; intro a b hab; simp only [realMax_def, Finset.sup'_le_iff]
  exact fun i _ ↦ (hab i).trans (Finset.le_sup' b (Finset.mem_univ i))

/-- Idempotency of `realMedian` on nonempty finite real tuples. -/
theorem isIdempotent_realMedian {n : ℕ} [NeZero n] : IsIdempotent (realMedian (n := n)) :=
  fun a ↦ ProbabilityTheory.centralSampleMedian_const a

/-- Monotonicity of `realMedian` on nonempty finite real tuples. -/
theorem isOrderIncreasing_realMedian {n : ℕ} [NeZero n] :
    IsOrderIncreasing (· ≤ ·) (realMedian (n := n)) := by
  rw [isOrderIncreasing_iff_forall_rel]
  exact fun _ _ hab ↦ ProbabilityTheory.centralSampleMedian_mono hab

/-- Interval `r`-aggregation function on $\mathcal{L}(I)$ with respect to designated bottom and
top elements `botI, topI : SubInterval I`. -/
def IsIntervalAggregation {n : ℕ} (I : NonemptyInterval ℝ)
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    (botI topI : SubInterval I)
    (h : (Fin n → SubInterval I) → SubInterval I) : Prop :=
  (∀ x : SubInterval I, r botI.1 x.1 ∧ r x.1 topI.1) ∧
    IsOrderIncreasing (fun x y : SubInterval I ↦ r x.1 y.1) h ∧
    h (fun _ ↦ botI) = botI ∧ h (fun _ ↦ topI) = topI
theorem isIntervalAggregation_def {n : ℕ} (I : NonemptyInterval ℝ)
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    (botI topI : SubInterval I) (h : (Fin n → SubInterval I) → SubInterval I) :
    IsIntervalAggregation I r botI topI h =
      ((∀ x : SubInterval I, r botI.1 x.1 ∧ r x.1 topI.1) ∧
        IsOrderIncreasing (fun x y : SubInterval I ↦ r x.1 y.1) h ∧
        h (fun _ ↦ botI) = botI ∧ h (fun _ ↦ topI) = topI) := rfl
@[simp, grind =] theorem isIntervalAggregation_iff {n : ℕ} {I : NonemptyInterval ℝ}
    {r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop} {botI topI : SubInterval I}
    {h : (Fin n → SubInterval I) → SubInterval I} :
    IsIntervalAggregation I r botI topI h ↔
      (∀ x : SubInterval I, r botI.1 x.1 ∧ r x.1 topI.1) ∧
        IsOrderIncreasing (fun x y : SubInterval I ↦ r x.1 y.1) h ∧
        h (fun _ ↦ botI) = botI ∧ h (fun _ ↦ topI) = topI := Iff.rfl

/-- An $n$-ary operator $h : X^n \to X$ is an average function with respect to `r` (`r`-average)
if it is idempotent and `r`-increasing. -/
def IsIntervalAverage {X : Type*} {n : ℕ} (r : X → X → Prop) (h : (Fin n → X) → X) : Prop :=
  IsIdempotent h ∧ IsOrderIncreasing r h
theorem isIntervalAverage_def {X : Type*} {n : ℕ} (r : X → X → Prop) (h : (Fin n → X) → X) :
    IsIntervalAverage r h = (IsIdempotent h ∧ IsOrderIncreasing r h) := rfl
@[simp, grind =] theorem isIntervalAverage_iff {X : Type*} {n : ℕ} {r : X → X → Prop}
    {h : (Fin n → X) → X} :
    IsIntervalAverage r h ↔ IsIdempotent h ∧ IsOrderIncreasing r h := Iff.rfl

/-- Every interval average on `SubInterval I` under an admissible order `r` is an
`IsIntervalAggregation` with respect to `botInterval I` and `topInterval I`. -/
theorem IsIntervalAverage.isIntervalAggregation {n : ℕ} (I : NonemptyInterval ℝ)
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) [IsAdmissibleOrder r]
    {h : (Fin n → SubInterval I) → SubInterval I}
    (hh : IsIntervalAverage (fun x y : SubInterval I ↦ r x.1 y.1) h) :
    IsIntervalAggregation I r (SubInterval.botInterval I) (SubInterval.topInterval I) h :=
  ⟨IsAdmissibleOrder.botInterval_le_and_le_topInterval I, hh.2, hh.1 _, hh.1 _⟩

/-- Separability of an interval operator `h` with lower and upper real component functions `f`
and `g`. -/
def IsSeparableWith {n : ℕ} (h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (f g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ a : Fin n → NonemptyInterval ℝ,
    (h a).fst = f (fun i ↦ (a i).fst) ∧ (h a).snd = g (fun i ↦ (a i).snd)
theorem isSeparableWith_def {n : ℕ} (h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (f g : (Fin n → ℝ) → ℝ) :
    IsSeparableWith h f g = ∀ a : Fin n → NonemptyInterval ℝ,
      (h a).fst = f (fun i ↦ (a i).fst) ∧ (h a).snd = g (fun i ↦ (a i).snd) := rfl
@[simp, grind =] theorem isSeparableWith_iff {n : ℕ}
    {h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ} {f g : (Fin n → ℝ) → ℝ} :
    IsSeparableWith h f g ↔ ∀ a : Fin n → NonemptyInterval ℝ,
      (h a).fst = f (fun i ↦ (a i).fst) ∧ (h a).snd = g (fun i ↦ (a i).snd) := Iff.rfl

/-- An interval operator `h` is separable if it admits lower and upper real component functions. -/
def IsSeparable {n : ℕ} (h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ) : Prop :=
  ∃ f g : (Fin n → ℝ) → ℝ, IsSeparableWith h f g
theorem isSeparable_def {n : ℕ} (h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ) :
    IsSeparable h = ∃ f g : (Fin n → ℝ) → ℝ, IsSeparableWith h f g := rfl
@[simp, grind =] theorem isSeparable_iff {n : ℕ}
    {h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ} :
    IsSeparable h ↔ ∃ f g : (Fin n → ℝ) → ℝ, IsSeparableWith h f g := Iff.rfl

/-- Uniqueness of the lower and upper component functions of a separable interval operator. -/
theorem IsSeparableWith.unique {n : ℕ} {h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {f₁ g₁ f₂ g₂ : (Fin n → ℝ) → ℝ}
    (h₁ : IsSeparableWith h f₁ g₁) (h₂ : IsSeparableWith h f₂ g₂) : f₁ = f₂ ∧ g₁ = g₂ :=
  ⟨funext fun x ↦ (h₁ (fun i ↦ NonemptyInterval.pure (x i))).1.symm.trans
      (h₂ (fun i ↦ NonemptyInterval.pure (x i))).1,
    funext fun x ↦ (h₁ (fun i ↦ NonemptyInterval.pure (x i))).2.symm.trans
      (h₂ (fun i ↦ NonemptyInterval.pure (x i))).2⟩

/-- Constructs a separable interval operator from real component functions `f` and `g` satisfying
`f x ≤ g y` whenever `∀ i, x i ≤ y i`. -/
def mkSeparable {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (hfg : ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → f x ≤ g y)
    (a : Fin n → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(f (fun i ↦ (a i).fst), g (fun i ↦ (a i).snd)), hfg _ _ fun i ↦ (a i).fst_le_snd⟩
theorem mkSeparable_def {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (hfg : ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → f x ≤ g y)
    (a : Fin n → NonemptyInterval ℝ) :
    mkSeparable f g hfg a =
      ⟨(f (fun i ↦ (a i).fst), g (fun i ↦ (a i).snd)), hfg _ _ fun i ↦ (a i).fst_le_snd⟩ := rfl

@[simp, grind =] theorem fst_mkSeparable {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (hfg : ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → f x ≤ g y) (a : Fin n → NonemptyInterval ℝ) :
    (mkSeparable f g hfg a).fst = f (fun i ↦ (a i).fst) := rfl
@[simp, grind =] theorem snd_mkSeparable {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (hfg : ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → f x ≤ g y) (a : Fin n → NonemptyInterval ℝ) :
    (mkSeparable f g hfg a).snd = g (fun i ↦ (a i).snd) := rfl

/-- `mkSeparable f g hfg` is separable with component functions `f` and `g`. -/
theorem isSeparableWith_mkSeparable {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (hfg : ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → f x ≤ g y) :
    IsSeparableWith (mkSeparable f g hfg) f g := fun _ ↦ ⟨rfl, rfl⟩

/-- `mkSeparable f g hfg` is separable. -/
theorem isSeparable_mkSeparable {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (hfg : ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → f x ≤ g y) :
    IsSeparable (mkSeparable f g hfg) := ⟨f, g, isSeparableWith_mkSeparable f g hfg⟩

private lemma fst_comp_update {n : ℕ} (a : Fin n → NonemptyInterval ℝ) (i : Fin n)
    (b : NonemptyInterval ℝ) :
    (fun j ↦ (Function.update a i b j).fst) = Function.update (fun j ↦ (a j).fst) i b.fst := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

private lemma snd_comp_update {n : ℕ} (a : Fin n → NonemptyInterval ℝ) (i : Fin n)
    (b : NonemptyInterval ℝ) :
    (fun j ↦ (Function.update a i b j).snd) = Function.update (fun j ↦ (a j).snd) i b.snd := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- A separable interval operator `h` with component functions `f` and `g` is idempotent if and
only if both `f` and `g` are idempotent on `ℝ`. -/
theorem isIdempotent_iff_components {n : ℕ}
    {h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ} {f g : (Fin n → ℝ) → ℝ}
    (hsep : IsSeparableWith h f g) :
    IsIdempotent h ↔ IsIdempotent f ∧ IsIdempotent g := by
  refine ⟨fun hh ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun ⟨hf, hg⟩ a ↦ ?_⟩
  · simpa [hh (NonemptyInterval.pure x)] using (hsep (fun _ ↦ NonemptyInterval.pure x)).1.symm
  · simpa [hh (NonemptyInterval.pure x)] using (hsep (fun _ ↦ NonemptyInterval.pure x)).2.symm
  · ext <;> [rw [(hsep (fun _ ↦ a)).1, hf a.fst]; rw [(hsep (fun _ ↦ a)).2, hg a.snd]]

/-- A separable interval operator `h` with component functions `f` and `g` is `latticeLe`-increasing
if and only if both `f` and `g` are increasing on `ℝ`. -/
theorem isOrderIncreasing_latticeLe_iff_components {n : ℕ}
    {h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ} {f g : (Fin n → ℝ) → ℝ}
    (hsep : IsSeparableWith h f g) :
    IsOrderIncreasing latticeLe h ↔
      IsOrderIncreasing (· ≤ ·) f ∧ IsOrderIncreasing (· ≤ ·) g := by
  refine ⟨fun hh ↦ ⟨fun x i y hxy ↦ ?_, fun x i y hxy ↦ ?_⟩,
    fun ⟨hf, hg⟩ a i b ⟨h1, h2⟩ ↦ ?_⟩
  · let a : Fin n → NonemptyInterval ℝ := fun j ↦ NonemptyInterval.pure (x j)
    let b : NonemptyInterval ℝ := NonemptyInterval.pure y
    have hlat := (hh a i b ⟨hxy, hxy⟩).1
    rwa [(hsep a).1, (hsep (Function.update a i b)).1, fst_comp_update] at hlat
  · let a : Fin n → NonemptyInterval ℝ := fun j ↦ NonemptyInterval.pure (x j)
    let b : NonemptyInterval ℝ := NonemptyInterval.pure y
    have hlat := (hh a i b ⟨hxy, hxy⟩).2
    rwa [(hsep a).2, (hsep (Function.update a i b)).2, snd_comp_update] at hlat
  · rw [latticeLe_iff, (hsep a).1, (hsep (Function.update a i b)).1, fst_comp_update,
      (hsep a).2, (hsep (Function.update a i b)).2, snd_comp_update]
    exact ⟨hf _ i b.fst h1, hg _ i b.snd h2⟩

/-- A separable interval operator `h` is a `latticeLe`-average if and only if both component
functions `f` and `g` are real averages. -/
theorem isIntervalAverage_latticeLe_iff_components {n : ℕ}
    {h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ} {f g : (Fin n → ℝ) → ℝ}
    (hsep : IsSeparableWith h f g) :
    IsIntervalAverage latticeLe h ↔
      IsIntervalAverage (· ≤ ·) f ∧ IsIntervalAverage (· ≤ ·) g := by
  rw [isIntervalAverage_iff, isIntervalAverage_iff, isIntervalAverage_iff,
    isIdempotent_iff_components hsep, isOrderIncreasing_latticeLe_iff_components hsep]
  tauto

/-- If `h` is separable with strictly increasing lower component `f` and increasing upper component
`g`, then `h` is `lex1Le`-increasing. -/
theorem isOrderIncreasing_lex1Le_of_components {n : ℕ}
    {h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ} {f g : (Fin n → ℝ) → ℝ}
    (hsep : IsSeparableWith h f g) (hf : IsStrictOrderIncreasing (· < ·) f)
    (hg : IsOrderIncreasing (· ≤ ·) g) : IsOrderIncreasing lex1Le h := by
  intro a i b hab
  rw [lex1Le_iff, (hsep a).1, (hsep (Function.update a i b)).1, fst_comp_update,
    (hsep a).2, (hsep (Function.update a i b)).2, snd_comp_update]
  rcases hab with hlt | ⟨heq, hle⟩
  · exact .inl (hf _ i b.fst hlt)
  · refine .inr ⟨?_, hg _ i b.snd hle⟩
    have hupd : Function.update (fun j ↦ (a j).fst) i b.fst = fun j ↦ (a j).fst := by
      ext j; by_cases hj : j = i
      · subst hj; simpa using heq.symm
      · simp [Function.update_of_ne hj]
    rw [hupd]

/-- If `h` is separable with strictly increasing upper component `g` and increasing lower component
`f`, then `h` is `lex2Le`-increasing. -/
theorem isOrderIncreasing_lex2Le_of_components {n : ℕ}
    {h : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ} {f g : (Fin n → ℝ) → ℝ}
    (hsep : IsSeparableWith h f g) (hg : IsStrictOrderIncreasing (· < ·) g)
    (hf : IsOrderIncreasing (· ≤ ·) f) : IsOrderIncreasing lex2Le h := by
  intro a i b hab
  rw [lex2Le_iff, (hsep a).2, (hsep (Function.update a i b)).2, snd_comp_update,
    (hsep a).1, (hsep (Function.update a i b)).1, fst_comp_update]
  rcases hab with hlt | ⟨heq, hle⟩
  · exact .inl (hg _ i b.snd hlt)
  · refine .inr ⟨?_, hf _ i b.fst hle⟩
    have hupd : Function.update (fun j ↦ (a j).snd) i b.snd = fun j ↦ (a j).snd := by
      ext j; by_cases hj : j = i
      · subst hj; simpa using heq.symm
      · simp [Function.update_of_ne hj]
    rw [hupd]

end Papers.arxiv_2610_30138
