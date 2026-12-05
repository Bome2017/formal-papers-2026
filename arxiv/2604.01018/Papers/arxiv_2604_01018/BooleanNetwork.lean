module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyungduk Moon, Kangbok Lee, Loïc Paulevé,
   "A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem",
   arXiv:2604.01018, https://arxiv.org/abs/2604.01018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Synchronous Boolean Networks, Controls, Attractors, and Trap Spaces (`arXiv:2604.01018`)

Formalizes control vectors, synchronous Boolean networks, controlled update maps, periodic
attractor orbits, and trap spaces from Sections 1.1–1.2, 2.1, and 3.2 of Kyungduk Moon, Kangbok
Lee, and Loïc Paulevé, *A Bilevel Integer Programming Approach for the Synchronous Attractor
Control Problem* (`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **Controls**: `IsBinaryControl`, `IsExclusiveControl`, `IsControl`, `zeroControl`,
  `controlSize`, `IsSubcontrol`, `one_le_minimalityCut_iff_not_isSubcontrol`, `finite_isControl`,
  `ncard_isControl_le`.
- **Networks & attractors**: `BooleanNetwork`, `BooleanNetwork.controlledUpdate`,
  `attractorOrbit`, `IsAttractor`, `attractorOrbit_eq_range_iterate`, `attractorOrbit_ncard`,
  `minimalPeriod_le_card_of_finite`, `minimalPeriod_le_two_pow`,
  `exists_iterate_mem_periodicPts_of_finite`.
- **Trap spaces**: `IsSubspaceVec`, `InSubspace`, `nonempty_inSubspace_of_isSubspaceVec`,
  `IsTrapSpace`, `exists_attractor_subset_of_isTrapSpace`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 1.1: `BooleanNetwork`, `attractorOrbit`, `IsAttractor`,
  `attractorOrbit_eq_range_iterate`, `attractorOrbit_ncard`, `minimalPeriod_le_card_of_finite`,
  `minimalPeriod_le_two_pow`, `exists_iterate_mem_periodicPts_of_finite`, `IsSubspaceVec`,
  `InSubspace`, `IsTrapSpace`, `exists_attractor_subset_of_isTrapSpace`.
- Section 1.2 & Section 2.1: `BooleanNetwork.controlledUpdate`,
  `IsBinaryControl`, `IsExclusiveControl`, `IsControl`, `zeroControl`, `controlSize`,
  `IsSubcontrol`, `one_le_minimalityCut_iff_not_isSubcontrol`, `finite_isControl`,
  `ncard_isControl_le`.
- Section 3.2: `IsSubspaceVec`, `InSubspace`,
  `nonempty_inSubspace_of_isSubspaceVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Controls -/

section Controls

variable {Ctrl : Type*}

/-- A control vector `d : Ctrl → Bool → ℝ` is binary if `d j k ∈ {0, 1}` for all `j, k`. -/
def IsBinaryControl (d : Ctrl → Bool → ℝ) : Prop :=
  ∀ j k, Optimization.IsBinary (d j k)
lemma isBinaryControl_def (d : Ctrl → Bool → ℝ) :
    IsBinaryControl d = ∀ j k, Optimization.IsBinary (d j k) := rfl
@[simp, grind =] lemma isBinaryControl_iff {d : Ctrl → Bool → ℝ} :
    IsBinaryControl d ↔ ∀ j k, Optimization.IsBinary (d j k) := Iff.rfl

/-- A control vector `d` satisfies exclusivity if `d j false + d j true ≤ 1` for all `j`. -/
def IsExclusiveControl (d : Ctrl → Bool → ℝ) : Prop :=
  ∀ j, d j false + d j true ≤ 1
lemma isExclusiveControl_def (d : Ctrl → Bool → ℝ) :
    IsExclusiveControl d = ∀ j, d j false + d j true ≤ 1 := rfl
@[simp, grind =] lemma isExclusiveControl_iff {d : Ctrl → Bool → ℝ} :
    IsExclusiveControl d ↔ ∀ j, d j false + d j true ≤ 1 := Iff.rfl

/-- A control vector `d` is valid if it is binary and satisfies exclusivity. -/
def IsControl (d : Ctrl → Bool → ℝ) : Prop :=
  IsBinaryControl d ∧ IsExclusiveControl d
lemma isControl_def (d : Ctrl → Bool → ℝ) :
    IsControl d = (IsBinaryControl d ∧ IsExclusiveControl d) := rfl
@[simp, grind =] lemma isControl_iff {d : Ctrl → Bool → ℝ} :
    IsControl d ↔ IsBinaryControl d ∧ IsExclusiveControl d := Iff.rfl

/-- Every coordinate of a control `d` satisfying `IsControl` is binary (`0` or `1`). -/
lemma IsControl.binary {d : Ctrl → Bool → ℝ} (hd : IsControl d) (j : Ctrl) (k : Bool) :
    Optimization.IsBinary (d j k) := hd.1 j k
/-- Every control `d` satisfying `IsControl` satisfies exclusivity `d j false + d j true ≤ 1`. -/
lemma IsControl.exclusive {d : Ctrl → Bool → ℝ} (hd : IsControl d) (j : Ctrl) :
    d j false + d j true ≤ 1 := hd.2 j

/-- Under `IsControl d`, if `d j k = 1`, then the opposite entry `d j (!k)` is `0`. -/
lemma IsControl.eq_zero_of_eq_one {d : Ctrl → Bool → ℝ} (hd : IsControl d) {j : Ctrl} {k : Bool}
    (hjk : d j k = 1) : d j (!k) = 0 := by
  have hex := hd.exclusive j
  cases k
  · have hnonneg : 0 ≤ d j true := (hd.binary j true).nonneg
    change d j true = 0
    rw [hjk] at hex
    linarith
  · have hnonneg : 0 ≤ d j false := (hd.binary j false).nonneg
    change d j false = 0
    rw [hjk] at hex
    linarith

/-- Under `IsControl d`, `d j false + d j true` is binary (`0` or `1`). -/
lemma IsControl.sum_isBinary {d : Ctrl → Bool → ℝ} (hd : IsControl d) (j : Ctrl) :
    Optimization.IsBinary (d j false + d j true) := by
  rcases (Optimization.isBinary_iff _).mp (hd.binary j false) with h0 | h0 <;>
    rcases (Optimization.isBinary_iff _).mp (hd.binary j true) with h1 | h1
  · rw [h0, h1, add_zero]; exact Optimization.isBinary_zero
  · rw [h0, h1, zero_add]; exact Optimization.isBinary_one
  · rw [h0, h1, add_zero]; exact Optimization.isBinary_one
  · exfalso; have hex := hd.exclusive j; rw [h0, h1] at hex; norm_num at hex

/-- The zero control fixing no genes. -/
def zeroControl : Ctrl → Bool → ℝ := fun _ _ ↦ 0
lemma zeroControl_def : (zeroControl : Ctrl → Bool → ℝ) = fun _ _ ↦ 0 := rfl
@[simp, grind =] lemma zeroControl_apply (j : Ctrl) (k : Bool) :
    (zeroControl : Ctrl → Bool → ℝ) j k = 0 := rfl

/-- The zero control satisfies `IsControl`. -/
theorem isControl_zeroControl : IsControl (zeroControl : Ctrl → Bool → ℝ) :=
  ⟨fun _ _ ↦ Optimization.isBinary_zero, fun _ ↦ by norm_num [zeroControl_apply]⟩

/-- The size of a control `d`: `∑ j, (d j false + d j true)`. -/
def controlSize [Fintype Ctrl] (d : Ctrl → Bool → ℝ) : ℝ :=
  ∑ j : Ctrl, (d j false + d j true)
lemma controlSize_def [Fintype Ctrl] (d : Ctrl → Bool → ℝ) :
    controlSize d = ∑ j : Ctrl, (d j false + d j true) := rfl
@[simp, grind =] lemma controlSize_apply [Fintype Ctrl] (d : Ctrl → Bool → ℝ) :
    controlSize d = ∑ j : Ctrl, (d j false + d j true) := rfl
lemma controlSize_zeroControl [Fintype Ctrl] :
    controlSize (zeroControl : Ctrl → Bool → ℝ) = 0 := by simp [controlSize_apply]

/-- `d₁` is a subcontrol of `d₂` if `d₁ j k ≤ d₂ j k` for all `j` and `k`. -/
def IsSubcontrol (d₁ d₂ : Ctrl → Bool → ℝ) : Prop := ∀ j k, d₁ j k ≤ d₂ j k
lemma isSubcontrol_def (d₁ d₂ : Ctrl → Bool → ℝ) :
    IsSubcontrol d₁ d₂ = ∀ j k, d₁ j k ≤ d₂ j k := rfl
@[simp, grind =] lemma isSubcontrol_iff {d₁ d₂ : Ctrl → Bool → ℝ} :
    IsSubcontrol d₁ d₂ ↔ ∀ j k, d₁ j k ≤ d₂ j k := Iff.rfl
lemma isSubcontrol_refl (d : Ctrl → Bool → ℝ) : IsSubcontrol d d := fun _ _ ↦ le_rfl
lemma isSubcontrol_trans {d₁ d₂ d₃ : Ctrl → Bool → ℝ}
    (h₁₂ : IsSubcontrol d₁ d₂) (h₂₃ : IsSubcontrol d₂ d₃) : IsSubcontrol d₁ d₃ :=
  fun j k ↦ le_trans (h₁₂ j k) (h₂₃ j k)
lemma isSubcontrol_antisymm {d₁ d₂ : Ctrl → Bool → ℝ}
    (h₁₂ : IsSubcontrol d₁ d₂) (h₂₁ : IsSubcontrol d₂ d₁) : d₁ = d₂ :=
  funext fun j ↦ funext fun k ↦ le_antisymm (h₁₂ j k) (h₂₁ j k)
lemma zeroControl_isSubcontrol {d : Ctrl → Bool → ℝ} (hd : IsBinaryControl d) :
    IsSubcontrol zeroControl d := fun j k ↦ (hd j k).nonneg
lemma controlSize_le_of_isSubcontrol [Fintype Ctrl] {d₁ d₂ : Ctrl → Bool → ℝ}
    (h : IsSubcontrol d₁ d₂) : controlSize d₁ ≤ controlSize d₂ :=
  Finset.sum_le_sum fun j _ ↦ add_le_add (h j false) (h j true)

/-- Minimality cut equivalence: for binary controls `dHat` and `d`,
`1 ≤ ∑ j, ∑ k, dHat j k * (1 - d j k)` holds iff `dHat` is not a subcontrol of `d`. -/
theorem one_le_minimalityCut_iff_not_isSubcontrol [Fintype Ctrl]
    {dHat d : Ctrl → Bool → ℝ} (hdHat : IsBinaryControl dHat) (hd : IsBinaryControl d) :
    1 ≤ ∑ j : Ctrl, ∑ k : Bool, dHat j k * (1 - d j k) ↔ ¬ IsSubcontrol dHat d := by
  have hterm_nonneg : ∀ j : Ctrl, ∀ k : Bool, 0 ≤ dHat j k * (1 - d j k) := fun j k ↦
    mul_nonneg (hdHat j k).nonneg (hd j k).one_sub.nonneg
  constructor
  · intro hsum hsub
    have hzero : ∑ j : Ctrl, ∑ k : Bool, dHat j k * (1 - d j k) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      have hle := hsub j k
      rcases (Optimization.isBinary_iff _).mp (hdHat j k) with h0 | h1 <;>
        rcases (Optimization.isBinary_iff _).mp (hd j k) with d0 | d1
      · simp [h0]
      · simp [h0]
      · rw [h1, d0] at hle; norm_num at hle
      · simp [d1]
    linarith
  · intro hnot
    rw [isSubcontrol_iff] at hnot
    push Not at hnot
    obtain ⟨j₀, k₀, hgt⟩ := hnot
    have hj₀ : dHat j₀ k₀ = 1 := by
      rcases (Optimization.isBinary_iff _).mp (hdHat j₀ k₀) with h0 | h1
      · linarith [(hd j₀ k₀).nonneg]
      · exact h1
    have hk₀ : d j₀ k₀ = 0 := by
      rcases (Optimization.isBinary_iff _).mp (hd j₀ k₀) with d0 | d1
      · exact d0
      · linarith [(hdHat j₀ k₀).le_one]
    have hterm_one : dHat j₀ k₀ * (1 - d j₀ k₀) = 1 := by rw [hj₀, hk₀]; norm_num
    have hinner : dHat j₀ k₀ * (1 - d j₀ k₀) ≤ ∑ k : Bool, dHat j₀ k * (1 - d j₀ k) :=
      Finset.single_le_sum (fun k _ ↦ hterm_nonneg j₀ k) (Finset.mem_univ k₀)
    have houter : (∑ k : Bool, dHat j₀ k * (1 - d j₀ k)) ≤
        ∑ j : Ctrl, ∑ k : Bool, dHat j k * (1 - d j k) :=
      Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hterm_nonneg j k)
        (Finset.mem_univ j₀)
    linarith

private noncomputable def controlToOptionFun (d : Ctrl → Bool → ℝ) (j : Ctrl) : Option Bool := by
  classical
  exact if d j false = 1 then some false else if d j true = 1 then some true else none

private lemma eq_ite_controlToOptionFun {d : Ctrl → Bool → ℝ} (hd : IsControl d)
    (j : Ctrl) (k : Bool) :
    d j k = by classical exact if controlToOptionFun d j = some k then 1 else 0 := by
  classical
  have h0 := (Optimization.isBinary_iff _).mp (hd.binary j false)
  have h1 := (Optimization.isBinary_iff _).mp (hd.binary j true)
  have hex := hd.exclusive j
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · cases k <;> simp [controlToOptionFun, h0, h1]
  · cases k <;> simp [controlToOptionFun, h0, h1]
  · cases k <;> simp [controlToOptionFun, h0, h1]
  · exfalso; rw [h0, h1] at hex; norm_num at hex

private lemma injOn_controlToOptionFun :
    Set.InjOn (controlToOptionFun : (Ctrl → Bool → ℝ) → Ctrl → Option Bool)
      {d : Ctrl → Bool → ℝ | IsControl d} := by
  intro d₁ hd₁ d₂ hd₂ heq
  ext j k
  rw [eq_ite_controlToOptionFun hd₁, eq_ite_controlToOptionFun hd₂, heq]

/-- On any finite controllable gene set `Ctrl`, the set of valid controls is finite. -/
theorem finite_isControl {Ctrl : Type*} [Finite Ctrl] :
    {d : Ctrl → Bool → ℝ | IsControl d}.Finite := by
  have hfin : Finite {d : Ctrl → Bool → ℝ | IsControl d} :=
    Finite.of_injective (fun d ↦ controlToOptionFun d.1) fun d₁ d₂ h ↦
      Subtype.ext (injOn_controlToOptionFun d₁.2 d₂.2 h)
  exact Set.toFinite _

/-- On any finite controllable gene set `Ctrl`, there are at most `3 ^ Fintype.card Ctrl` valid
controls. -/
theorem ncard_isControl_le [Fintype Ctrl] :
    {d : Ctrl → Bool → ℝ | IsControl d}.ncard ≤ 3 ^ Fintype.card Ctrl := by
  classical
  have hle : {d : Ctrl → Bool → ℝ | IsControl d}.ncard ≤
      (Set.univ : Set (Ctrl → Option Bool)).ncard :=
    Set.ncard_le_ncard_of_injOn controlToOptionFun (fun _ _ ↦ Set.mem_univ _)
      injOn_controlToOptionFun Set.finite_univ
  have huniv : (Set.univ : Set (Ctrl → Option Bool)).ncard = 3 ^ Fintype.card Ctrl := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option,
      Fintype.card_bool]
  exact hle.trans_eq huniv

end Controls

/-! ### Synchronous Boolean Networks and Controlled Dynamics -/

section BooleanNetworks

/-- A synchronous Boolean network over gene index type `Gene`. -/
@[ext]
structure BooleanNetwork (Gene : Type*) where
  /-- Finset of controllable genes. -/
  ctrl : Finset Gene
  /-- Synchronous state-transition function. -/
  update : (Gene → Bool) → (Gene → Bool)
  /-- Phenotype evaluation function on network states. -/
  phenotype : (Gene → Bool) → Bool

namespace BooleanNetwork

variable {Gene : Type*} [DecidableEq Gene]

/-- Synchronous transition map of `bn` under control `d`. Controllable gene `i ∈ bn.ctrl` is
fixed to `true` if `d ⟨i, hi⟩ true = 1`, to `false` if `d ⟨i, hi⟩ false = 1` (and not `true`),
and otherwise follows `bn.update x i`. -/
noncomputable def controlledUpdate (bn : BooleanNetwork Gene)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) (x : Gene → Bool) (i : Gene) : Bool :=
  if hi : i ∈ bn.ctrl then
    @ite _ (d ⟨i, hi⟩ true = 1) (Classical.propDecidable _) true
      (@ite _ (d ⟨i, hi⟩ false = 1) (Classical.propDecidable _) false (bn.update x i))
  else bn.update x i

lemma controlledUpdate_def (bn : BooleanNetwork Gene)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) (x : Gene → Bool) (i : Gene) :
    bn.controlledUpdate d x i =
      if hi : i ∈ bn.ctrl then
        @ite _ (d ⟨i, hi⟩ true = 1) (Classical.propDecidable _) true
          (@ite _ (d ⟨i, hi⟩ false = 1) (Classical.propDecidable _) false (bn.update x i))
      else bn.update x i := rfl

@[simp]
lemma controlledUpdate_of_not_mem {bn : BooleanNetwork Gene}
    {d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ} {x : Gene → Bool} {i : Gene}
    (hi : i ∉ bn.ctrl) : bn.controlledUpdate d x i = bn.update x i := by
  simp [controlledUpdate, hi]

lemma controlledUpdate_of_eq_one {bn : BooleanNetwork Gene}
    {d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ} (hd : IsControl d) {x : Gene → Bool}
    {i : Gene} (hi : i ∈ bn.ctrl) {k : Bool} (hdk : d ⟨i, hi⟩ k = 1) :
    bn.controlledUpdate d x i = k := by
  cases k
  · have htrue : d ⟨i, hi⟩ true = 0 := hd.eq_zero_of_eq_one hdk
    simp [controlledUpdate, hi, hdk, htrue]
  · simp [controlledUpdate, hi, hdk]

lemma controlledUpdate_of_eq_zero {bn : BooleanNetwork Gene}
    {d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ} {x : Gene → Bool} {i : Gene}
    (hi : i ∈ bn.ctrl) (hd0 : d ⟨i, hi⟩ false = 0) (hd1 : d ⟨i, hi⟩ true = 0) :
    bn.controlledUpdate d x i = bn.update x i := by
  simp [controlledUpdate, hi, hd0, hd1]

@[simp]
lemma controlledUpdate_zeroControl (bn : BooleanNetwork Gene) :
    bn.controlledUpdate zeroControl = bn.update := by
  ext x i
  by_cases hi : i ∈ bn.ctrl
  · exact controlledUpdate_of_eq_zero hi (zeroControl_apply _ false) (zeroControl_apply _ true)
  · exact controlledUpdate_of_not_mem hi

end BooleanNetwork

end BooleanNetworks

/-! ### Attractors and Periodic Orbits -/

section Attractors

variable {S : Type*}

/-- The attractor orbit `{g^[k] x | 1 ≤ k ≤ minimalPeriod g x}` of `x` under `g`. -/
def attractorOrbit (g : S → S) (x : S) : Set S :=
  {y | ∃ k ∈ Finset.Icc 1 (Function.minimalPeriod g x), (g^[k]) x = y}
lemma attractorOrbit_def (g : S → S) (x : S) :
    attractorOrbit g x =
      {y | ∃ k ∈ Finset.Icc 1 (Function.minimalPeriod g x), (g^[k]) x = y} := rfl
@[simp, grind =] lemma mem_attractorOrbit_iff {g : S → S} {x y : S} :
    y ∈ attractorOrbit g x ↔
      ∃ k ∈ Finset.Icc 1 (Function.minimalPeriod g x), (g^[k]) x = y := Iff.rfl

/-- A set `A` is an attractor of `g` if it is `attractorOrbit g x` for some periodic `x`. -/
def IsAttractor (g : S → S) (A : Set S) : Prop :=
  ∃ x ∈ Function.periodicPts g, A = attractorOrbit g x
lemma isAttractor_def (g : S → S) (A : Set S) :
    IsAttractor g A = ∃ x ∈ Function.periodicPts g, A = attractorOrbit g x := rfl
@[simp, grind =] lemma isAttractor_iff {g : S → S} {A : Set S} :
    IsAttractor g A ↔ ∃ x ∈ Function.periodicPts g, A = attractorOrbit g x := Iff.rfl

lemma mem_attractorOrbit_self {g : S → S} {x : S} (hx : x ∈ Function.periodicPts g) :
    x ∈ attractorOrbit g x :=
  ⟨Function.minimalPeriod g x,
    Finset.mem_Icc.mpr ⟨Function.minimalPeriod_pos_of_mem_periodicPts hx, le_rfl⟩,
    Function.iterate_minimalPeriod⟩

lemma attractorOrbit_nonempty {g : S → S} {x : S} (hx : x ∈ Function.periodicPts g) :
    (attractorOrbit g x).Nonempty := ⟨x, mem_attractorOrbit_self hx⟩

lemma attractorOrbit_finite (g : S → S) (x : S) : (attractorOrbit g x).Finite := by
  have heq : attractorOrbit g x =
      (fun k ↦ (g^[k]) x) '' ((Finset.Icc 1 (Function.minimalPeriod g x) : Finset ℕ) : Set ℕ) := by
    ext y; simp
  rw [heq]
  exact (Finset.finite_toSet _).image _

lemma attractorOrbit_mapsTo {g : S → S} {x : S} (hx : x ∈ Function.periodicPts g) :
    Set.MapsTo g (attractorOrbit g x) (attractorOrbit g x) := by
  rintro y ⟨k, hk, rfl⟩
  rw [Finset.mem_Icc] at hk
  rcases eq_or_lt_of_le hk.2 with hkt | hlt
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Function.minimalPeriod_pos_of_mem_periodicPts hx⟩, ?_⟩
    rw [Function.iterate_one, ← Function.iterate_succ_apply' g k x, hkt,
      Function.iterate_succ_apply', Function.iterate_minimalPeriod]
  · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, hlt⟩, Function.iterate_succ_apply' g k x⟩

lemma iterate_mem_attractorOrbit {g : S → S} {x : S} (hx : x ∈ Function.periodicPts g) (k : ℕ) :
    (g^[k]) x ∈ attractorOrbit g x := by
  induction k with
  | zero => exact mem_attractorOrbit_self hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact attractorOrbit_mapsTo hx ih

/-- For periodic `x`, `attractorOrbit g x` equals `Set.range (fun k : ℕ ↦ (g^[k]) x)`. -/
theorem attractorOrbit_eq_range_iterate {g : S → S} {x : S} (hx : x ∈ Function.periodicPts g) :
    attractorOrbit g x = Set.range (fun k : ℕ ↦ (g^[k]) x) := by
  ext y
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ hk ▸ iterate_mem_attractorOrbit hx k⟩

lemma attractorOrbit_eq_image_Iio (g : S → S) (x : S) :
    attractorOrbit g x = (fun k ↦ (g^[k]) x) '' Set.Iio (Function.minimalPeriod g x) := by
  by_cases hx : x ∈ Function.periodicPts g
  · ext y
    simp only [mem_attractorOrbit_iff, Finset.mem_Icc, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨k, ⟨_, hkt⟩, rfl⟩
      rcases eq_or_lt_of_le hkt with rfl | hlt
      · exact ⟨0, Function.minimalPeriod_pos_of_mem_periodicPts hx,
          by simp [Function.iterate_minimalPeriod]⟩
      · exact ⟨k, hlt, rfl⟩
    · rintro ⟨k, hkt, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact ⟨Function.minimalPeriod g x,
          ⟨Function.minimalPeriod_pos_of_mem_periodicPts hx, le_rfl⟩,
          Function.iterate_minimalPeriod⟩
      · exact ⟨k, ⟨hkpos, hkt.le⟩, rfl⟩
  · have h0 : Function.minimalPeriod g x = 0 :=
      Function.minimalPeriod_eq_zero_of_notMem_periodicPts hx
    ext y; simp [h0]

/-- The cardinality of `attractorOrbit g x` equals `Function.minimalPeriod g x`. -/
theorem attractorOrbit_ncard (g : S → S) (x : S) :
    (attractorOrbit g x).ncard = Function.minimalPeriod g x := by
  rw [attractorOrbit_eq_image_Iio, Function.iterate_injOn_Iio_minimalPeriod.ncard_image]
  have hIio : Set.Iio (Function.minimalPeriod g x) =
      ((Finset.range (Function.minimalPeriod g x) : Finset ℕ) : Set ℕ) := by
    ext k; simp
  rw [hIio, Set.ncard_coe_finset, Finset.card_range]

lemma mem_periodicPts_of_mem_attractorOrbit {g : S → S} {x y : S}
    (hx : x ∈ Function.periodicPts g) (hy : y ∈ attractorOrbit g x) :
    y ∈ Function.periodicPts g := by
  obtain ⟨k, _, rfl⟩ := hy
  rcases hx with ⟨n, hn, hper⟩
  exact ⟨n, hn, hper.apply_iterate k⟩

/-- Every state in `attractorOrbit g x` has the same minimal period as `x`. -/
theorem minimalPeriod_eq_of_mem_attractorOrbit {g : S → S} {x y : S}
    (hx : x ∈ Function.periodicPts g) (hy : y ∈ attractorOrbit g x) :
    Function.minimalPeriod g y = Function.minimalPeriod g x := by
  obtain ⟨k, _, rfl⟩ := hy
  exact Function.minimalPeriod_apply_iterate hx k

lemma attractorOrbit_eq_of_mem_attractorOrbit {g : S → S} {x y : S}
    (hx : x ∈ Function.periodicPts g) (hy : y ∈ attractorOrbit g x) :
    attractorOrbit g y = attractorOrbit g x := by
  have hy_per := mem_periodicPts_of_mem_attractorOrbit hx hy
  rw [attractorOrbit_eq_range_iterate hy_per, attractorOrbit_eq_range_iterate hx]
  obtain ⟨k, hk, rfl⟩ := hy
  rw [Finset.mem_Icc] at hk
  ext z
  simp only [Set.mem_range]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m + k, hm ▸ Function.iterate_add_apply g m k x⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  refine ⟨m + (Function.minimalPeriod g x - k), ?_⟩
  rw [← Function.iterate_add_apply, add_assoc, Nat.sub_add_cancel hk.2,
    Function.iterate_add_apply, Function.iterate_minimalPeriod, hm]

lemma exists_apply_eq_of_mem_attractorOrbit {g : S → S} {x y : S}
    (hx : x ∈ Function.periodicPts g) (hy : y ∈ attractorOrbit g x) :
    ∃ z ∈ attractorOrbit g x, g z = y := by
  obtain ⟨k, hk, rfl⟩ := hy
  rw [Finset.mem_Icc] at hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk.1)
  exact ⟨(g^[m]) x, iterate_mem_attractorOrbit hx m, (Function.iterate_succ_apply' g m x).symm⟩

/-- On a finite state space `S`, the minimal period of every point is at most `Nat.card S`. -/
theorem minimalPeriod_le_card_of_finite [Finite S] (g : S → S) (x : S) :
    Function.minimalPeriod g x ≤ Nat.card S := by
  rw [← attractorOrbit_ncard g x]
  exact Set.ncard_le_card (attractorOrbit g x)

/-- On `Gene → Bool` with `Fintype Gene`, every minimal period is at most `2 ^ Fintype.card Gene`.
-/
theorem minimalPeriod_le_two_pow {Gene : Type*} [Fintype Gene]
    (g : (Gene → Bool) → (Gene → Bool)) (x : Gene → Bool) :
    Function.minimalPeriod g x ≤ 2 ^ Fintype.card Gene := by
  classical
  have hle := Function.minimalPeriod_le_card (f := g) (x := x)
  rw [Fintype.card_fun, Fintype.card_bool] at hle
  exact hle

/-- On any finite type `S`, every initial state `x` eventually enters `Function.periodicPts g`. -/
theorem exists_iterate_mem_periodicPts_of_finite [Finite S] (g : S → S) (x : S) :
    ∃ m : ℕ, (g^[m]) x ∈ Function.periodicPts g := by
  have hx : x ∈ Dynamics.singlePreperiodicSet g := by
    rw [Dynamics.singlePreperiodicSet_eq_univ_of_finite g]
    trivial
  exact (Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts g x).mp hx

end Attractors

/-! ### Trap Spaces -/

section TrapSpaces

variable {Gene : Type*}

/-- A Boolean subspace indicator vector `h : Gene → Bool → ℝ` satisfies binarity and
exclusivity. -/
def IsSubspaceVec (h : Gene → Bool → ℝ) : Prop :=
  (∀ i k, Optimization.IsBinary (h i k)) ∧ (∀ i, h i false + h i true ≤ 1)
lemma isSubspaceVec_def (h : Gene → Bool → ℝ) :
    IsSubspaceVec h =
      ((∀ i k, Optimization.IsBinary (h i k)) ∧ (∀ i, h i false + h i true ≤ 1)) := rfl
@[simp, grind =] lemma isSubspaceVec_iff {h : Gene → Bool → ℝ} :
    IsSubspaceVec h ↔
      (∀ i k, Optimization.IsBinary (h i k)) ∧ (∀ i, h i false + h i true ≤ 1) := Iff.rfl
lemma isSubspaceVec_iff_isControl (h : Gene → Bool → ℝ) : IsSubspaceVec h ↔ IsControl h := Iff.rfl

/-- A state `x` belongs to the subspace `h` if every fixed coordinate `h i k = 1` has `x i = k`. -/
def InSubspace (h : Gene → Bool → ℝ) (x : Gene → Bool) : Prop :=
  ∀ i k, h i k = 1 → x i = k
lemma inSubspace_def (h : Gene → Bool → ℝ) (x : Gene → Bool) :
    InSubspace h x = ∀ i k, h i k = 1 → x i = k := rfl
@[simp, grind =] lemma inSubspace_iff {h : Gene → Bool → ℝ} {x : Gene → Bool} :
    InSubspace h x ↔ ∀ i k, h i k = 1 → x i = k := Iff.rfl

lemma nonempty_inSubspace_of_isSubspaceVec {h : Gene → Bool → ℝ} (hh : IsSubspaceVec h) :
    {x : Gene → Bool | InSubspace h x}.Nonempty := by
  classical
  refine ⟨fun i ↦ if h i true = 1 then true else false, ?_⟩
  intro i k hik
  cases k
  · have ht : h i true = 0 := ((isSubspaceVec_iff_isControl h).mp hh).eq_zero_of_eq_one hik
    simp [ht]
  · simp [hik]

/-- `h` defines a trap space for `g` if `IsSubspaceVec h` holds and `g` preserves `InSubspace h`.
-/
def IsTrapSpace (g : (Gene → Bool) → (Gene → Bool)) (h : Gene → Bool → ℝ) : Prop :=
  IsSubspaceVec h ∧ ∀ x, InSubspace h x → InSubspace h (g x)
lemma isTrapSpace_def (g : (Gene → Bool) → (Gene → Bool)) (h : Gene → Bool → ℝ) :
    IsTrapSpace g h = (IsSubspaceVec h ∧ ∀ x, InSubspace h x → InSubspace h (g x)) := rfl
@[simp, grind =] lemma isTrapSpace_iff {g : (Gene → Bool) → (Gene → Bool)} {h : Gene → Bool → ℝ} :
    IsTrapSpace g h ↔ IsSubspaceVec h ∧ ∀ x, InSubspace h x → InSubspace h (g x) := Iff.rfl

lemma IsTrapSpace.iterate {g : (Gene → Bool) → (Gene → Bool)} {h : Gene → Bool → ℝ}
    (hh : IsTrapSpace g h) {x : Gene → Bool} (hx : InSubspace h x) (n : ℕ) :
    InSubspace h ((g^[n]) x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hh.2 _ ih

/-- Every trap space on a finite gene set `Gene` contains at least one attractor of `g`. -/
theorem exists_attractor_subset_of_isTrapSpace [Finite Gene]
    {g : (Gene → Bool) → (Gene → Bool)} {h : Gene → Bool → ℝ} (hh : IsTrapSpace g h) :
    ∃ A, IsAttractor g A ∧ A ⊆ {x | InSubspace h x} := by
  obtain ⟨x₀, hx₀⟩ := nonempty_inSubspace_of_isSubspaceVec hh.1
  obtain ⟨m, hm⟩ := exists_iterate_mem_periodicPts_of_finite g x₀
  refine ⟨attractorOrbit g ((g^[m]) x₀), ⟨(g^[m]) x₀, hm, rfl⟩, ?_⟩
  rintro y ⟨k, _, rfl⟩
  exact hh.iterate (hh.iterate hx₀ m) k

end TrapSpaces

end Papers.arxiv_2604_01018
