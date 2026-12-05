module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anja Hellander, Daniel Axehill,
   "Multi-Agent Motion Planning for Simultaneous Arrival using Time-Reversed Search and
   Distributed Optimal Control", arXiv:2605.02019, https://arxiv.org/abs/2605.02019. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SIPP-IP Motion Primitives and Time-Reversal

Formalization of the SIPP-IP swept-cell motion primitive representation and its time-reversal
construction from Hellander and Axehill (`arXiv:2605.02019`).

Each swept cell `(dx, dy, ftt, swt, isEndCell)` records a relative grid cell offset `(dx, dy)`,
first-touch time `ftt`, sweep duration `swt`, and terminal contact flag `isEndCell`. For a
primitive of relative displacement `(δx, δy)` and duration `t_p`, time-reversal replaces each
swept cell by `(dx - δx, dy - δy, t_p - ftt - swt, swt, decide (ftt = 0))`, preserves world-cell
coordinates and well-formedness, reflects sweep intervals via `τ ↦ t_p - τ`, is an involution
whenever `isEndCell = true ↔ ftt + swt = t_p`, and preserves pairwise swept-cell time-interval
disjointness across a common planning horizon `T`.

## Main declarations

- `SweptCell`, `SweptCell.sweepInterval`, `SweptCell.WellFormed`, `SweptCell.worldPos`,
  `SweptCell.worldSweepInterval`, `SweptCell.reverse`: swept-cell records, occupancy intervals,
  well-formedness predicate, world coordinates, and time-reversal operator.
- `SweptCell.reverse_wellFormed`, `SweptCell.worldPos_reverse`,
  `SweptCell.mem_reverse_sweepInterval_iff`, `SweptCell.reverse_reverse`: preservation of
  well-formedness, world-coordinate invariance, sweep-interval time-reflection equivalence, and
  involution property (plus sharpness witness `SweptCell.exists_not_reverse_reverse`).
- `MotionPrimitive`, `MotionPrimitive.WellFormed`, `MotionPrimitive.reverse`,
  `MotionPrimitive.reverse_reverse`: continuous-state/control motion primitives in
  `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` and their reversal.
- `MotionPrimitive.disjoint_swept_reverse_iff`, `MotionPrimitive.SweptCellCollisionFree`,
  `MotionPrimitive.sweptCellCollisionFree_reverse_iff`: equivalence between forward and
  time-reversed pairwise swept-cell disjointness over a common horizon `T`.
- `MotionPrimitive.examplePrimitive`, `MotionPrimitive.examplePrimitive_reverse_reverse`,
  `MotionPrimitive.exampleDisjoint_reverse_iff`: concrete non-degenerate `MotionPrimitive 2 1`
  witnesses.

## Source correspondence

Formalizes Section III.A (`search.tex`, lines 11–24, eq. `(6)`).
-/

@[expose] public section

namespace Papers.arxiv_2605_02019

/-- A swept-cell occupancy entry of a SIPP-IP motion primitive, recording relative cell
coordinates `(dx, dy)`, time of first touch `ftt`, sweep duration `swt`, and whether the cell
remains touched at the end of the primitive execution. -/
@[ext]
structure SweptCell where
  /-- Relative x-offset of the swept cell with respect to the primitive's start state. -/
  dx : ℝ
  /-- Relative y-offset of the swept cell with respect to the primitive's start state. -/
  dy : ℝ
  /-- Time of first touch within the primitive's local time domain. -/
  ftt : ℝ
  /-- Duration during which the cell remains swept. -/
  swt : ℝ
  /-- Flag indicating whether the cell is still touched at the end of the primitive. -/
  isEndCell : Bool

namespace SweptCell

/-- Closed local time interval `[ftt, ftt + swt]` during which `c` is swept. -/
def sweepInterval (c : SweptCell) : Set ℝ :=
  Set.Icc c.ftt (c.ftt + c.swt)

/-- Definitional unfolding of `SweptCell.sweepInterval`. -/
theorem sweepInterval_def (c : SweptCell) : c.sweepInterval = Set.Icc c.ftt (c.ftt + c.swt) := rfl

/-- Membership characterization for `SweptCell.sweepInterval`. -/
@[simp]
theorem mem_sweepInterval_iff (c : SweptCell) (τ : ℝ) :
    τ ∈ c.sweepInterval ↔ c.ftt ≤ τ ∧ τ ≤ c.ftt + c.swt := Iff.rfl

/-- Well-formedness of a swept cell relative to a primitive of duration `t_p`: non-negative
first-touch time and sweep duration, containment within `[0, t_p]`, and consistency of the
`isEndCell` flag with `ftt + swt = t_p`. -/
def WellFormed (t_p : ℝ) (c : SweptCell) : Prop :=
  0 ≤ c.ftt ∧ 0 ≤ c.swt ∧ c.ftt + c.swt ≤ t_p ∧ (c.isEndCell = true ↔ c.ftt + c.swt = t_p)

/-- Definitional unfolding of `SweptCell.WellFormed`. -/
theorem wellFormed_def (t_p : ℝ) (c : SweptCell) :
    c.WellFormed t_p ↔
      0 ≤ c.ftt ∧ 0 ≤ c.swt ∧ c.ftt + c.swt ≤ t_p ∧ (c.isEndCell = true ↔ c.ftt + c.swt = t_p) :=
  Iff.rfl

/-- Non-negativity of `ftt` for a well-formed swept cell. -/
theorem WellFormed.ftt_nonneg {t_p : ℝ} {c : SweptCell} (hc : c.WellFormed t_p) : 0 ≤ c.ftt := hc.1

/-- Non-negativity of `swt` for a well-formed swept cell. -/
theorem WellFormed.swt_nonneg {t_p : ℝ} {c : SweptCell} (hc : c.WellFormed t_p) :
  0 ≤ c.swt := hc.2.1

/-- Terminal sweep bound `ftt + swt ≤ t_p` for a well-formed swept cell. -/
theorem WellFormed.end_le {t_p : ℝ} {c : SweptCell} (hc : c.WellFormed t_p) :
    c.ftt + c.swt ≤ t_p := hc.2.2.1

/-- Consistency of `isEndCell` with `ftt + swt = t_p` for a well-formed swept cell. -/
theorem WellFormed.isEndCell_iff {t_p : ℝ} {c : SweptCell} (hc : c.WellFormed t_p) :
    c.isEndCell = true ↔ c.ftt + c.swt = t_p := hc.2.2.2

/-- Any well-formed swept cell forces a non-negative primitive duration `0 ≤ t_p`. -/
theorem WellFormed.duration_nonneg {t_p : ℝ} {c : SweptCell} (hc : c.WellFormed t_p) : 0 ≤ t_p := by
  linarith [hc.ftt_nonneg, hc.swt_nonneg, hc.end_le]

/-- A well-formed swept cell has a nonempty sweep interval. -/
theorem WellFormed.sweepInterval_nonempty {t_p : ℝ} {c : SweptCell} (hc : c.WellFormed t_p) :
    c.sweepInterval.Nonempty := by
  simp [sweepInterval_def, hc.swt_nonneg]

/-- A well-formed swept cell's sweep interval is contained in `[0, t_p]`. -/
theorem WellFormed.sweepInterval_subset {t_p : ℝ} {c : SweptCell} (hc : c.WellFormed t_p) :
    c.sweepInterval ⊆ Set.Icc 0 t_p := by
  intro τ hτ
  rw [mem_sweepInterval_iff] at hτ
  exact ⟨hc.ftt_nonneg.trans hτ.1, hτ.2.trans hc.end_le⟩

/-- World-frame cell coordinates obtained by shifting `(dx, dy)` by `(x₀, y₀)`. -/
def worldPos (x₀ y₀ : ℝ) (c : SweptCell) : ℝ × ℝ := (x₀ + c.dx, y₀ + c.dy)

/-- Definitional unfolding of `SweptCell.worldPos`. -/
theorem worldPos_def (x₀ y₀ : ℝ) (c : SweptCell) :
    c.worldPos x₀ y₀ = (x₀ + c.dx, y₀ + c.dy) := rfl

/-- World-frame sweep time interval `[start + ftt, start + ftt + swt]` when the primitive begins
at global time `start`. -/
def worldSweepInterval (start : ℝ) (c : SweptCell) : Set ℝ :=
  Set.Icc (start + c.ftt) (start + c.ftt + c.swt)

/-- Definitional unfolding of `SweptCell.worldSweepInterval`. -/
theorem worldSweepInterval_def (start : ℝ) (c : SweptCell) :
    c.worldSweepInterval start = Set.Icc (start + c.ftt) (start + c.ftt + c.swt) := rfl

/-- Membership characterization for `SweptCell.worldSweepInterval`. -/
theorem mem_worldSweepInterval_iff (start t : ℝ) (c : SweptCell) :
    t ∈ c.worldSweepInterval start ↔ start + c.ftt ≤ t ∧ t ≤ start + c.ftt + c.swt := Iff.rfl

/-- Membership in `c.worldSweepInterval start` via shift into `c.sweepInterval`. -/
theorem mem_worldSweepInterval_iff_sub (start t : ℝ) (c : SweptCell) :
    t ∈ c.worldSweepInterval start ↔ t - start ∈ c.sweepInterval := by
  rw [mem_worldSweepInterval_iff, mem_sweepInterval_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- Time-reversal of a swept cell with respect to total relative displacement `(δx, δy)` and
primitive duration `t_p`. -/
noncomputable def reverse (δx δy t_p : ℝ) (c : SweptCell) : SweptCell where
  dx := c.dx - δx
  dy := c.dy - δy
  ftt := t_p - c.ftt - c.swt
  swt := c.swt
  isEndCell := @decide (c.ftt = 0) (Classical.propDecidable _)

/-- Definitional unfolding of `SweptCell.reverse`. -/
theorem reverse_def (δx δy t_p : ℝ) (c : SweptCell) :
    c.reverse δx δy t_p =
      ⟨c.dx - δx, c.dy - δy, t_p - c.ftt - c.swt, c.swt,
        @decide (c.ftt = 0) (Classical.propDecidable _)⟩ :=
  rfl

/-- Relative x-offset of a time-reversed swept cell. -/
@[simp, grind =]
theorem reverse_dx (δx δy t_p : ℝ) (c : SweptCell) :
    (c.reverse δx δy t_p).dx = c.dx - δx := rfl

/-- Relative y-offset of a time-reversed swept cell. -/
@[simp, grind =]
theorem reverse_dy (δx δy t_p : ℝ) (c : SweptCell) :
    (c.reverse δx δy t_p).dy = c.dy - δy := rfl

/-- First-touch time of a time-reversed swept cell. -/
@[simp, grind =]
theorem reverse_ftt (δx δy t_p : ℝ) (c : SweptCell) :
    (c.reverse δx δy t_p).ftt = t_p - c.ftt - c.swt := rfl

/-- Sweep duration of a time-reversed swept cell. -/
@[simp, grind =]
theorem reverse_swt (δx δy t_p : ℝ) (c : SweptCell) :
    (c.reverse δx δy t_p).swt = c.swt := rfl

/-- End-cell flag of a time-reversed swept cell. -/
@[simp, grind =]
theorem reverse_isEndCell (δx δy t_p : ℝ) (c : SweptCell) :
    (c.reverse δx δy t_p).isEndCell = @decide (c.ftt = 0) (Classical.propDecidable _) := rfl

/-- The reversed cell is an end cell iff the forward cell starts touching at `ftt = 0`. -/
theorem reverse_isEndCell_eq_true_iff (δx δy t_p : ℝ) (c : SweptCell) :
    (c.reverse δx δy t_p).isEndCell = true ↔ c.ftt = 0 := by
  simp

/-- Time-reversal preserves `SweptCell.WellFormed`. -/
theorem reverse_wellFormed {t_p : ℝ} {c : SweptCell} (δx δy : ℝ) (hc : c.WellFormed t_p) :
    (c.reverse δx δy t_p).WellFormed t_p := by
  refine ⟨?_, hc.swt_nonneg, ?_, ?_⟩
  · simp only [reverse_ftt]
    linarith [hc.end_le]
  · simp only [reverse_ftt, reverse_swt]
    linarith [hc.ftt_nonneg]
  · rw [reverse_isEndCell, decide_eq_true_eq, reverse_ftt, reverse_swt]
    constructor <;> intro h <;> linarith

/-- Reversing a cell relative to the forward endpoint `(x₀ + δx, y₀ + δy)` recovers the original
world cell coordinates `(x₀ + c.dx, y₀ + c.dy)`. -/
theorem worldPos_reverse (x₀ y₀ δx δy t_p : ℝ) (c : SweptCell) :
    (x₀ + δx) + (c.reverse δx δy t_p).dx = x₀ + c.dx ∧
      (y₀ + δy) + (c.reverse δx δy t_p).dy = y₀ + c.dy := by
  simp only [reverse_dx, reverse_dy]
  constructor <;> ring

/-- Product-valued world-coordinate invariance under `SweptCell.reverse`. -/
theorem worldPos_reverse_eq (x₀ y₀ δx δy t_p : ℝ) (c : SweptCell) :
    (c.reverse δx δy t_p).worldPos (x₀ + δx) (y₀ + δy) = c.worldPos x₀ y₀ := by
  simp only [worldPos_def, reverse_dx, reverse_dy]
  ext <;> ring

/-- Local time `τ` lies in the reversed sweep interval iff `t_p - τ` lies in the forward sweep
interval. -/
theorem mem_reverse_sweepInterval_iff (δx δy t_p τ : ℝ) (c : SweptCell) :
    τ ∈ (c.reverse δx δy t_p).sweepInterval ↔ t_p - τ ∈ c.sweepInterval := by
  simp only [mem_sweepInterval_iff, reverse_ftt, reverse_swt]
  constructor <;> intro h <;> constructor <;> linarith

/-- Global time `s` lies in the reversed cell's world sweep interval aligned to horizon `T` iff
`T - s` lies in the forward cell's world sweep interval. -/
theorem mem_reverse_worldSweepInterval_iff (δx δy t_p start T s : ℝ) (c : SweptCell) :
    s ∈ (c.reverse δx δy t_p).worldSweepInterval (T - (start + t_p)) ↔
      T - s ∈ c.worldSweepInterval start := by
  rw [mem_worldSweepInterval_iff_sub, mem_reverse_sweepInterval_iff, mem_worldSweepInterval_iff_sub]
  have htime : t_p - (s - (T - (start + t_p))) = (T - s) - start := by ring
  rw [htime]

/-- Disjointness of two swept cells' world sweep intervals is preserved under simultaneous
reversal over a common planning horizon `T`. -/
theorem disjoint_reverse_worldSweepInterval_iff
    (δx₁ δy₁ t₁ δx₂ δy₂ t₂ start₁ start₂ T : ℝ) (c₁ c₂ : SweptCell) :
    Disjoint
        ((c₁.reverse δx₁ δy₁ t₁).worldSweepInterval (T - (start₁ + t₁)))
        ((c₂.reverse δx₂ δy₂ t₂).worldSweepInterval (T - (start₂ + t₂))) ↔
      Disjoint (c₁.worldSweepInterval start₁) (c₂.worldSweepInterval start₂) := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro hrev t ht₁ ht₂
    have hmem₁ := (mem_reverse_worldSweepInterval_iff δx₁ δy₁ t₁ start₁ T (T - t) c₁).mpr
      (by simpa [sub_sub_cancel] using ht₁)
    have hmem₂ := (mem_reverse_worldSweepInterval_iff δx₂ δy₂ t₂ start₂ T (T - t) c₂).mpr
      (by simpa [sub_sub_cancel] using ht₂)
    exact hrev hmem₁ hmem₂
  · intro hfwd s hs₁ hs₂
    rw [mem_reverse_worldSweepInterval_iff] at hs₁ hs₂
    exact hfwd hs₁ hs₂

/-- Double reversal unconditionally restores `dx`. -/
theorem reverse_reverse_dx (δx δy t_p : ℝ) (c : SweptCell) :
    ((c.reverse δx δy t_p).reverse (-δx) (-δy) t_p).dx = c.dx := by
  simp [sub_neg_eq_add]

/-- Double reversal unconditionally restores `dy`. -/
theorem reverse_reverse_dy (δx δy t_p : ℝ) (c : SweptCell) :
    ((c.reverse δx δy t_p).reverse (-δx) (-δy) t_p).dy = c.dy := by
  simp [sub_neg_eq_add]

/-- Double reversal unconditionally restores `ftt`. -/
theorem reverse_reverse_ftt (δx δy t_p : ℝ) (c : SweptCell) :
    ((c.reverse δx δy t_p).reverse (-δx) (-δy) t_p).ftt = c.ftt := by
  simp only [reverse_ftt, reverse_swt]
  ring

/-- Double reversal unconditionally restores `swt`. -/
theorem reverse_reverse_swt (δx δy t_p : ℝ) (c : SweptCell) :
    ((c.reverse δx δy t_p).reverse (-δx) (-δy) t_p).swt = c.swt :=
  rfl

/-- Time-reversal is an involution on any swept cell satisfying the end-cell consistency condition
`c.isEndCell = true ↔ c.ftt + c.swt = t_p`. -/
theorem reverse_reverse (δx δy t_p : ℝ) (c : SweptCell)
    (hend : c.isEndCell = true ↔ c.ftt + c.swt = t_p) :
    (c.reverse δx δy t_p).reverse (-δx) (-δy) t_p = c := by
  ext
  · exact reverse_reverse_dx δx δy t_p c
  · exact reverse_reverse_dy δx δy t_p c
  · exact reverse_reverse_ftt δx δy t_p c
  · exact reverse_reverse_swt δx δy t_p c
  · rw [Bool.eq_iff_iff, reverse_isEndCell, decide_eq_true_eq, reverse_ftt, hend]
    constructor <;> intro h <;> linarith

/-- Time-reversal is an involution on every well-formed swept cell. -/
theorem reverse_reverse_of_wellFormed {t_p : ℝ} {c : SweptCell} (δx δy : ℝ)
    (hc : c.WellFormed t_p) :
    (c.reverse δx δy t_p).reverse (-δx) (-δy) t_p = c :=
  c.reverse_reverse δx δy t_p hc.isEndCell_iff

/-- Sharpness witness showing that the `isEndCell` consistency hypothesis is necessary for
`SweptCell.reverse_reverse`: if `ftt + swt = t_p` while `isEndCell = false`, double reversal
flips `isEndCell` to `true`. -/
theorem exists_not_reverse_reverse :
    ∃ (δx δy t_p : ℝ) (c : SweptCell),
      0 ≤ c.ftt ∧ 0 ≤ c.swt ∧ c.ftt + c.swt ≤ t_p ∧
        (c.reverse δx δy t_p).reverse (-δx) (-δy) t_p ≠ c := by
  refine ⟨0, 0, 2, ⟨0, 0, 0, 2, false⟩, by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  have his := congrArg SweptCell.isEndCell h
  simp at his

end SweptCell

/-- A SIPP-IP motion primitive in state dimension `n` and control dimension `m`, carrying its
net planar displacement `(δx, δy)`, non-negative duration, swept-cell occupancy list, state and
control trajectories, and execution cost. -/
@[ext]
structure MotionPrimitive (n m : ℕ) where
  /-- Total relative x-displacement from start to end of the primitive. -/
  δx : ℝ
  /-- Total relative y-displacement from start to end of the primitive. -/
  δy : ℝ
  /-- Total duration of the primitive execution. -/
  duration : ℝ
  /-- Proof that the primitive duration is non-negative. -/
  duration_nonneg : 0 ≤ duration
  /-- Swept cells traversed during the primitive execution. -/
  cells : List SweptCell
  /-- Reference state trajectory over `[0, duration]`. -/
  stateTraj : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Reference control trajectory over `[0, duration]`. -/
  ctrlTraj : ℝ → EuclideanSpace ℝ (Fin m)
  /-- Cost of executing the motion primitive. -/
  cost : ℝ

namespace MotionPrimitive

/-- A motion primitive is well-formed if every swept cell in its occupancy list is well-formed
with respect to its duration. -/
def WellFormed {n m : ℕ} (p : MotionPrimitive n m) : Prop :=
  ∀ c ∈ p.cells, c.WellFormed p.duration

/-- Definitional unfolding of `MotionPrimitive.WellFormed`. -/
theorem wellFormed_def {n m : ℕ} (p : MotionPrimitive n m) :
    p.WellFormed ↔ ∀ c ∈ p.cells, c.WellFormed p.duration :=
  Iff.rfl

/-- Time-reversal of a SIPP-IP motion primitive: negates `(δx, δy)`, retains duration and cost,
reverses every swept cell via `SweptCell.reverse`, and reverses both trajectories on
`[0, duration]` via `τ ↦ duration - τ`. -/
noncomputable def reverse {n m : ℕ} (p : MotionPrimitive n m) : MotionPrimitive n m where
  δx := -p.δx
  δy := -p.δy
  duration := p.duration
  duration_nonneg := p.duration_nonneg
  cells := p.cells.map (SweptCell.reverse p.δx p.δy p.duration)
  stateTraj := fun τ ↦ p.stateTraj (p.duration - τ)
  ctrlTraj := fun τ ↦ p.ctrlTraj (p.duration - τ)
  cost := p.cost

/-- Definitional unfolding of `MotionPrimitive.reverse`. -/
theorem reverse_def {n m : ℕ} (p : MotionPrimitive n m) :
    p.reverse =
      { δx := -p.δx
        δy := -p.δy
        duration := p.duration
        duration_nonneg := p.duration_nonneg
        cells := p.cells.map (SweptCell.reverse p.δx p.δy p.duration)
        stateTraj := fun τ ↦ p.stateTraj (p.duration - τ)
        ctrlTraj := fun τ ↦ p.ctrlTraj (p.duration - τ)
        cost := p.cost } :=
  rfl

/-- Relative x-displacement of a time-reversed motion primitive. -/
@[simp, grind =]
theorem reverse_δx {n m : ℕ} (p : MotionPrimitive n m) : p.reverse.δx = -p.δx := rfl

/-- Relative y-displacement of a time-reversed motion primitive. -/
@[simp, grind =]
theorem reverse_δy {n m : ℕ} (p : MotionPrimitive n m) : p.reverse.δy = -p.δy := rfl

/-- Duration of a time-reversed motion primitive. -/
@[simp, grind =]
theorem reverse_duration {n m : ℕ} (p : MotionPrimitive n m) : p.reverse.duration = p.duration :=
  rfl

/-- Swept-cell list of a time-reversed motion primitive. -/
@[simp, grind =]
theorem reverse_cells {n m : ℕ} (p : MotionPrimitive n m) :
    p.reverse.cells = p.cells.map (SweptCell.reverse p.δx p.δy p.duration) := rfl

/-- State trajectory of a time-reversed motion primitive. -/
@[simp, grind =]
theorem reverse_stateTraj {n m : ℕ} (p : MotionPrimitive n m) :
    p.reverse.stateTraj = fun τ ↦ p.stateTraj (p.duration - τ) := rfl

/-- Pointwise evaluation of the reversed state trajectory. -/
theorem reverse_stateTraj_apply {n m : ℕ} (p : MotionPrimitive n m) (τ : ℝ) :
    p.reverse.stateTraj τ = p.stateTraj (p.duration - τ) := rfl

/-- Control trajectory of a time-reversed motion primitive. -/
@[simp, grind =]
theorem reverse_ctrlTraj {n m : ℕ} (p : MotionPrimitive n m) :
    p.reverse.ctrlTraj = fun τ ↦ p.ctrlTraj (p.duration - τ) := rfl

/-- Pointwise evaluation of the reversed control trajectory. -/
theorem reverse_ctrlTraj_apply {n m : ℕ} (p : MotionPrimitive n m) (τ : ℝ) :
    p.reverse.ctrlTraj τ = p.ctrlTraj (p.duration - τ) := rfl

/-- Cost of a time-reversed motion primitive. -/
@[simp, grind =]
theorem reverse_cost {n m : ℕ} (p : MotionPrimitive n m) : p.reverse.cost = p.cost := rfl

/-- The reversed state trajectory starts at the forward terminal state. -/
theorem reverse_stateTraj_zero {n m : ℕ} (p : MotionPrimitive n m) :
    p.reverse.stateTraj 0 = p.stateTraj p.duration := by simp

/-- The reversed state trajectory ends at the forward initial state. -/
theorem reverse_stateTraj_duration {n m : ℕ} (p : MotionPrimitive n m) :
    p.reverse.stateTraj p.duration = p.stateTraj 0 := by simp

/-- Horizon-aligned trajectory identity: evaluating the reversed state trajectory at reversed
offset `s - (T - (start + p.duration))` matches evaluating the forward trajectory at
`(T - s) - start`. -/
theorem reverse_stateTraj_aligned {n m : ℕ} (p : MotionPrimitive n m) (start T s : ℝ) :
    p.reverse.stateTraj (s - (T - (start + p.duration))) = p.stateTraj ((T - s) - start) := by
  simp only [reverse_stateTraj]
  congr 1
  ring

/-- Time-reversal preserves `MotionPrimitive.WellFormed`. -/
theorem reverse_wellFormed {n m : ℕ} {p : MotionPrimitive n m} (hp : p.WellFormed) :
    p.reverse.WellFormed := by
  intro c' hc'
  rw [reverse_cells, List.mem_map] at hc'
  obtain ⟨c, hc, rfl⟩ := hc'
  exact SweptCell.reverse_wellFormed p.δx p.δy (hp c hc)

/-- Time-reversal is an involution on any motion primitive whose swept cells satisfy the
end-cell consistency condition `c.isEndCell = true ↔ c.ftt + c.swt = p.duration`. -/
theorem reverse_reverse {n m : ℕ} (p : MotionPrimitive n m)
    (hend : ∀ c ∈ p.cells, c.isEndCell = true ↔ c.ftt + c.swt = p.duration) :
    p.reverse.reverse = p := by
  ext : 1
  · simp
  · simp
  · rfl
  · simp only [reverse_cells, reverse_δx, reverse_δy, reverse_duration, List.map_map]
    rw [List.map_congr_left (g := id) fun c hc ↦ by
      simpa [Function.comp_apply] using
        SweptCell.reverse_reverse p.δx p.δy p.duration c (hend c hc), List.map_id]
  · ext τ i
    simp
  · ext τ i
    simp
  · rfl

/-- Time-reversal is an involution on every well-formed motion primitive. -/
theorem reverse_reverse_of_wellFormed {n m : ℕ} {p : MotionPrimitive n m} (hp : p.WellFormed) :
    p.reverse.reverse = p :=
  p.reverse_reverse fun c hc ↦ (hp c hc).isEndCell_iff

/-- Pairwise swept-cell time-interval disjointness between two primitive executions
`(p₁, start₁)` and `(p₂, start₂)` is equivalent to pairwise swept-cell time-interval disjointness
between their time-reversed primitives aligned to any common horizon `T`. -/
theorem disjoint_swept_reverse_iff {n₁ m₁ n₂ m₂ : ℕ}
    (p₁ : MotionPrimitive n₁ m₁) (p₂ : MotionPrimitive n₂ m₂) (start₁ start₂ T : ℝ) :
    (∀ c₁ ∈ p₁.cells, ∀ c₂ ∈ p₂.cells,
      Disjoint (c₁.worldSweepInterval start₁) (c₂.worldSweepInterval start₂)) ↔
      (∀ c₁' ∈ p₁.reverse.cells, ∀ c₂' ∈ p₂.reverse.cells,
        Disjoint
          (c₁'.worldSweepInterval (T - (start₁ + p₁.duration)))
          (c₂'.worldSweepInterval (T - (start₂ + p₂.duration)))) := by
  simp only [reverse_cells, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h c₁ hc₁ c₂ hc₂
    exact (SweptCell.disjoint_reverse_worldSweepInterval_iff
      p₁.δx p₁.δy p₁.duration p₂.δx p₂.δy p₂.duration start₁ start₂ T c₁ c₂).mpr (h c₁ hc₁ c₂ hc₂)
  · intro h c₁ hc₁ c₂ hc₂
    exact (SweptCell.disjoint_reverse_worldSweepInterval_iff
      p₁.δx p₁.δy p₁.duration p₂.δx p₂.δy p₂.duration start₁ start₂ T c₁ c₂).mp (h c₁ hc₁ c₂ hc₂)

/-- Spatio-temporal swept-cell collision-freeness between two primitive executions: whenever two
swept cells map to the same world cell coordinates, their global sweep intervals are disjoint. -/
def SweptCellCollisionFree {n₁ m₁ n₂ m₂ : ℕ}
    (p₁ : MotionPrimitive n₁ m₁) (x₁ y₁ start₁ : ℝ)
    (p₂ : MotionPrimitive n₂ m₂) (x₂ y₂ start₂ : ℝ) : Prop :=
  ∀ c₁ ∈ p₁.cells, ∀ c₂ ∈ p₂.cells,
    c₁.worldPos x₁ y₁ = c₂.worldPos x₂ y₂ →
      Disjoint (c₁.worldSweepInterval start₁) (c₂.worldSweepInterval start₂)

/-- Definitional unfolding of `MotionPrimitive.SweptCellCollisionFree`. -/
theorem sweptCellCollisionFree_def {n₁ m₁ n₂ m₂ : ℕ}
    (p₁ : MotionPrimitive n₁ m₁) (x₁ y₁ start₁ : ℝ)
    (p₂ : MotionPrimitive n₂ m₂) (x₂ y₂ start₂ : ℝ) :
    SweptCellCollisionFree p₁ x₁ y₁ start₁ p₂ x₂ y₂ start₂ ↔
      ∀ c₁ ∈ p₁.cells, ∀ c₂ ∈ p₂.cells,
        c₁.worldPos x₁ y₁ = c₂.worldPos x₂ y₂ →
          Disjoint (c₁.worldSweepInterval start₁) (c₂.worldSweepInterval start₂) := Iff.rfl

/-- Two primitive executions are spatio-temporally collision-free in the reversed planning problem
aligned to horizon `T` iff they are collision-free in the original forward problem. -/
theorem sweptCellCollisionFree_reverse_iff {n₁ m₁ n₂ m₂ : ℕ}
    (p₁ : MotionPrimitive n₁ m₁) (p₂ : MotionPrimitive n₂ m₂)
    (x₁ y₁ start₁ x₂ y₂ start₂ T : ℝ) :
    SweptCellCollisionFree p₁.reverse (x₁ + p₁.δx) (y₁ + p₁.δy) (T - (start₁ + p₁.duration))
        p₂.reverse (x₂ + p₂.δx) (y₂ + p₂.δy) (T - (start₂ + p₂.duration)) ↔
      SweptCellCollisionFree p₁ x₁ y₁ start₁ p₂ x₂ y₂ start₂ := by
  simp only [sweptCellCollisionFree_def, reverse_cells, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, SweptCell.worldPos_reverse_eq,
    SweptCell.disjoint_reverse_worldSweepInterval_iff]

/-- Non-degenerate `MotionPrimitive 2 1` example with displacement `(2, 1)`, duration `4`,
three well-formed swept cells (covering `ftt = 0`, an interior cell, and an end cell), and
non-constant state and control trajectories. -/
noncomputable def examplePrimitive : MotionPrimitive 2 1 where
  δx := 2
  δy := 1
  duration := 4
  duration_nonneg := by norm_num
  cells :=
    [ ⟨0, 0, 0, 2, false⟩,
      ⟨1, 0, 1, 2, false⟩,
      ⟨2, 1, 2, 2, true⟩ ]
  stateTraj := fun τ ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then τ / 2 else τ / 4
  ctrlTraj := fun τ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ 1 + τ / 4
  cost := 5

/-- The concrete witness `examplePrimitive` is well-formed. -/
theorem examplePrimitive_wellFormed : examplePrimitive.WellFormed := by
  intro c hc
  simp only [examplePrimitive, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp [SweptCell.WellFormed, examplePrimitive] <;> norm_num

/-- Explicit cell list produced by reversing `examplePrimitive`. -/
theorem examplePrimitive_reverse_cells :
    examplePrimitive.reverse.cells =
      [ ⟨-2, -1, 2, 2, true⟩,
        ⟨-1, -1, 1, 2, false⟩,
        ⟨0, 0, 0, 2, false⟩ ] := by
  simp [reverse_cells, examplePrimitive, SweptCell.reverse]
  norm_num

/-- Double reversal recovers `examplePrimitive` identically. -/
theorem examplePrimitive_reverse_reverse :
    examplePrimitive.reverse.reverse = examplePrimitive :=
  examplePrimitive.reverse_reverse_of_wellFormed examplePrimitive_wellFormed

/-- Second non-degenerate `MotionPrimitive 2 1` witness translating vertically by `(0, 2)` over
duration `3`. -/
noncomputable def examplePartnerPrimitive : MotionPrimitive 2 1 where
  δx := 0
  δy := 2
  duration := 3
  duration_nonneg := by norm_num
  cells :=
    [ ⟨0, 0, 0, 1, false⟩,
      ⟨0, 1, 1, 1, false⟩,
      ⟨0, 2, 2, 1, true⟩ ]
  stateTraj := fun τ ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 2 * τ / 3
  ctrlTraj := fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ 2 / 3
  cost := 4

/-- Concrete two-agent witness verifying that `examplePrimitive` starting at `0` and
`examplePartnerPrimitive` starting at `5` remain pairwise sweep-disjoint after horizon-`10`
time-reversal. -/
theorem exampleDisjoint_reverse_iff :
    ∀ c₁' ∈ examplePrimitive.reverse.cells,
      ∀ c₂' ∈ examplePartnerPrimitive.reverse.cells,
        Disjoint
          (c₁'.worldSweepInterval (10 - (0 + examplePrimitive.duration)))
          (c₂'.worldSweepInterval (10 - (5 + examplePartnerPrimitive.duration))) := by
  rw [← disjoint_swept_reverse_iff examplePrimitive examplePartnerPrimitive 0 5 10]
  intro c₁ hc₁ c₂ hc₂
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rw [SweptCell.mem_worldSweepInterval_iff] at ht₁ ht₂
  simp only [examplePrimitive, List.mem_cons, List.not_mem_nil, or_false] at hc₁
  simp only [examplePartnerPrimitive, List.mem_cons, List.not_mem_nil, or_false] at hc₂
  rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl <;> linarith

/-- Concrete shared-cell collision-freeness witness: `examplePrimitive` starting at `(0, 0)` at
time `0` and `examplePartnerPrimitive` starting at `(1, -1)` at time `4` both visit world cell
`(1, 0)` at disjoint times (`[1, 3]` vs `[5, 6]`), while touching in time at `t = 4` on distinct
cells `(2, 1)` and `(1, -1)`; their horizon-`10` reversals remain collision-free. -/
theorem exampleCollisionFree_reverse_iff :
    SweptCellCollisionFree
      examplePrimitive.reverse (0 + examplePrimitive.δx) (0 + examplePrimitive.δy)
        (10 - (0 + examplePrimitive.duration))
      examplePartnerPrimitive.reverse (1 + examplePartnerPrimitive.δx)
        (-1 + examplePartnerPrimitive.δy) (10 - (4 + examplePartnerPrimitive.duration)) := by
  rw [sweptCellCollisionFree_reverse_iff]
  intro c₁ hc₁ c₂ hc₂ hpos
  simp only [examplePrimitive, List.mem_cons, List.not_mem_nil, or_false] at hc₁
  simp only [examplePartnerPrimitive, List.mem_cons, List.not_mem_nil, or_false] at hc₂
  simp only [SweptCell.worldPos_def, Prod.mk.injEq] at hpos
  rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl <;>
    first
    | (norm_num at hpos; done)
    | (rw [Set.disjoint_left]
       intro t ht₁ ht₂
       rw [SweptCell.mem_worldSweepInterval_iff] at ht₁ ht₂
       linarith)

end MotionPrimitive

end Papers.arxiv_2605_02019
