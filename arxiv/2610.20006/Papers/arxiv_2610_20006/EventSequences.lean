module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20006.Quantization
public import Papers.arxiv_2610_20006.TransferMatrix
public import Mathlib.Data.List.Rotate

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Closed Event Sequences, Count Identities, and Cyclic Symmetry

Formalizes the combinatorial structure of closed multi-instanton event sequences from Sections
7.2--7.3 of Behtash and Kamata (`arXiv:2610.20006v1`):

* Closed event sequences (`ClosedEventSeq N`), bion grade $k \ge 1$, barrier multiplicities
  $k_e(w)$, attractive reflection counts $R_v(w)$, and repulsive transmission counts $X_v(w)$
  (`eq:word`--`eq:Xv`).
* Parity of transmission counts $X_v(w)$ and total reflection count $R(w)$, the arrival identity
  $R_v(w) + X_v(w) = k_{v-1}(w) + k_v(w)$, and $R(w) + X(w) = 2k(w)$ (`eq:arrivalIdentity`,
  `eq:RXtotal`, `eq:reducedWordWeight`).
* Invariance of the count signature $(\mathbf{k}(w), \mathbf{R}(w), \mathbf{X}(w))$ under cyclic
  rotation and time/order reversal (`subsec:wordWeights`).
* Cyclic stabilizer $\mathsf{s}(w)$, primitivity, orbit-stabilizer identity
  $|\mathrm{cyc}(w)| \mathsf{s}(w) = 2k(w)$, rooting factor derivation
  $-\frac{1}{2k}|\mathrm{cyc}(w)| = -\frac{1}{\mathsf{s}(w)}$, and the finite grade-bounded set
  $\mathcal{W}_{\le K}$ (`eq:rootingFactorDerivation`, `eq:gradeWiseQZIModulesPhysics`).

## Source correspondence

`arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`: Section 7.2 (`subsec:wordWeights`,
Eqs. `eq:word`--`eq:RXtotal`) and Section 7.3 (`subsec:projection`,
Eqs. `eq:rootingFactorDerivation`--`eq:gradeWiseQZIModulesPhysics`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20006

open Finset

/-! ### Part 0: Cyclic `Fin L` Indexing Helpers -/

section CyclicShiftHelpers

private def shiftFin {L : ℕ} (hL : 0 < L) (m : ℕ) (j : Fin L) : Fin L :=
  ⟨(j.val + m) % L, Nat.mod_lt _ hL⟩

private theorem shiftFin_val {L : ℕ} (hL : 0 < L) (m : ℕ) (j : Fin L) :
    (shiftFin hL m j).val = (j.val + m) % L := rfl

private theorem shiftFin_add {L : ℕ} (hL : 0 < L) (m₁ m₂ : ℕ) (j : Fin L) :
    shiftFin hL m₁ (shiftFin hL m₂ j) = shiftFin hL (m₂ + m₁) j := by
  ext; simp [shiftFin, Nat.add_assoc]

private theorem shiftFin_mod {L : ℕ} (hL : 0 < L) (m : ℕ) (j : Fin L) :
    shiftFin hL (m % L) j = shiftFin hL m j := by
  ext; simp [shiftFin, Nat.add_mod]

private theorem shiftFin_zero {L : ℕ} (hL : 0 < L) (j : Fin L) :
    shiftFin hL 0 j = j := by
  ext; simp [shiftFin, Nat.mod_eq_of_lt j.isLt]

private theorem shiftFin_length {L : ℕ} (hL : 0 < L) (j : Fin L) :
    shiftFin hL L j = j := by
  ext; simp [shiftFin, Nat.mod_eq_of_lt j.isLt]

private theorem shiftFin_cancel_left {L : ℕ} (hL : 0 < L) (m : ℕ) (j : Fin L) :
    shiftFin hL (L - m % L) (shiftFin hL m j) = j := by
  rw [shiftFin_add, ← shiftFin_mod, ← Nat.mod_add_mod m L (L - m % L),
    show m % L + (L - m % L) = L by have := Nat.mod_lt m hL; omega,
    Nat.mod_self, shiftFin_zero]

private theorem shiftFin_cancel_right {L : ℕ} (hL : 0 < L) (m : ℕ) (j : Fin L) :
    shiftFin hL m (shiftFin hL (L - m % L) j) = j := by
  rw [shiftFin_add, ← shiftFin_mod, Nat.add_comm, ← Nat.mod_add_mod m L (L - m % L),
    show m % L + (L - m % L) = L by have := Nat.mod_lt m hL; omega,
    Nat.mod_self, shiftFin_zero]

private theorem shiftFin_inj {L : ℕ} (hL : 0 < L) (m : ℕ) :
    Function.Injective (shiftFin hL m) := fun a b h ↦ by
  have := congrArg (shiftFin hL (L - m % L)) h
  simpa [shiftFin_cancel_left] using this

private theorem shiftFin_surj {L : ℕ} (hL : 0 < L) (m : ℕ) :
    Function.Surjective (shiftFin hL m) := fun i ↦
  ⟨shiftFin hL (L - m % L) i, shiftFin_cancel_right hL m i⟩

end CyclicShiftHelpers

/-! ### Part 1: Closed Event Sequences (`eq:word`--`eq:Xv`) -/

section ClosedEventSeqDefs

/-- A closed event sequence $w = (v_0, v_1, \dots, v_{2k-1})$ in an $N$-well chain, satisfying
$|v_{j+1} - v_j| = 1$ with cyclic indices (`eq:word`). -/
@[ext]
structure ClosedEventSeq (N : ℕ) where
  /-- Cyclic list of visited wells. -/
  wells : List (Fin N)
  /-- Nonemptiness of the closed sequence ($k \ge 1$). -/
  nonempty : wells ≠ []
  /-- Nearest-neighbor tunneling condition $|v_{j+1} - v_j| = 1$ modulo sequence length. -/
  step_adj : ∀ j : Fin wells.length,
    let v₁ := wells[j]
    let v₂ := wells[(j.val + 1) % wells.length]'(
      Nat.mod_lt _ (List.length_pos_of_ne_nil nonempty))
    v₁.val + 1 = v₂.val ∨ v₂.val + 1 = v₁.val
  deriving DecidableEq

namespace ClosedEventSeq

variable {N : ℕ}

/-- Positive length of the well list. -/
theorem length_pos (w : ClosedEventSeq N) : 0 < w.wells.length :=
  List.length_pos_of_ne_nil w.nonempty

/-- Cyclic indexing `w.wellAt i` into `w.wells` modulo `w.wells.length`. -/
@[expose]
def wellAt (w : ClosedEventSeq N) (i : ℕ) : Fin N :=
  w.wells[i % w.wells.length]'(Nat.mod_lt _ w.length_pos)

theorem wellAt_def (w : ClosedEventSeq N) (i : ℕ) :
    w.wellAt i = w.wells[i % w.wells.length]'(Nat.mod_lt _ w.length_pos) := rfl

@[simp]
theorem wellAt_mod (w : ClosedEventSeq N) (i : ℕ) :
    w.wellAt (i % w.wells.length) = w.wellAt i := by
  simp [wellAt_def]

@[simp]
theorem wellAt_add_length (w : ClosedEventSeq N) (i : ℕ) :
    w.wellAt (i + w.wells.length) = w.wellAt i := by
  simp [wellAt_def]

@[simp]
theorem wellAt_length (w : ClosedEventSeq N) :
    w.wellAt w.wells.length = w.wellAt 0 := by
  simpa [zero_add] using w.wellAt_add_length 0

theorem wellAt_fin (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    w.wellAt j.val = w.wells[j] := by
  simp [wellAt_def, Nat.mod_eq_of_lt j.isLt]

theorem step_adj_wellAt (w : ClosedEventSeq N) (i : ℕ) :
    (w.wellAt i).val + 1 = (w.wellAt (i + 1)).val ∨
      (w.wellAt (i + 1)).val + 1 = (w.wellAt i).val := by
  have h := w.step_adj ⟨i % w.wells.length, Nat.mod_lt _ w.length_pos⟩
  simp only [Fin.getElem_fin, Nat.mod_add_mod] at h
  simpa only [wellAt_def] using h

/-- Parity alternation along steps forces `Even w.wells.length`. -/
theorem even_length (w : ClosedEventSeq N) : Even w.wells.length := by
  have hpar : ∀ k : ℕ, (w.wellAt k).val % 2 = ((w.wellAt 0).val + k) % 2 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rcases w.step_adj_wellAt k with h | h <;> omega
  have hwrap := hpar w.wells.length
  rw [wellAt_length] at hwrap
  rw [even_iff_two_dvd]
  omega

/-- Bion grade $k(w) = L / 2$ (`eq:word`). -/
@[expose]
def grade (w : ClosedEventSeq N) : ℕ := w.wells.length / 2

theorem grade_def (w : ClosedEventSeq N) : w.grade = w.wells.length / 2 := rfl

@[simp]
theorem two_mul_grade (w : ClosedEventSeq N) : 2 * w.grade = w.wells.length := by
  obtain ⟨m, hm⟩ := w.even_length
  rw [grade_def]; omega

theorem grade_pos (w : ClosedEventSeq N) : 0 < w.grade := by
  have h1 := w.length_pos; have h2 := w.two_mul_grade; omega

/-- Oriented tunneling event at step `j`: $(v_j \to v_{j+1})$. -/
@[expose]
def eventAt (w : ClosedEventSeq N) (j : Fin w.wells.length) : OrientedEvent N :=
  let v₁ := w.wellAt j.val
  let v₂ := w.wellAt (j.val + 1)
  if h : v₁.val + 1 = v₂.val then ⟨⟨v₁.val, by have := v₂.isLt; omega⟩, true⟩
  else ⟨⟨v₂.val, by have := v₁.isLt; have := w.step_adj_wellAt j.val; omega⟩, false⟩

theorem eventAt_def (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    w.eventAt j =
      let v₁ := w.wellAt j.val
      let v₂ := w.wellAt (j.val + 1)
      if h : v₁.val + 1 = v₂.val then ⟨⟨v₁.val, by have := v₂.isLt; omega⟩, true⟩
      else ⟨⟨v₂.val, by have := v₁.isLt; have := w.step_adj_wellAt j.val; omega⟩, false⟩ :=
  rfl

@[simp]
theorem sourceWell_eventAt (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    (w.eventAt j).sourceWell = w.wellAt j.val := by
  dsimp only [eventAt]; split_ifs with h
  · ext; simp
  · ext; have := w.step_adj_wellAt j.val; simp; omega

@[simp]
theorem targetWell_eventAt (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    (w.eventAt j).targetWell = w.wellAt (j.val + 1) := by
  dsimp only [eventAt]; split_ifs with h
  · ext; simp [h]
  · ext; simp

theorem eventAt_eq_true_iff (w : ClosedEventSeq N) (j : Fin w.wells.length)
    (e : Fin (N - 1)) :
    w.eventAt j = ⟨e, true⟩ ↔
      (w.wellAt j.val).val = e.val ∧ (w.wellAt (j.val + 1)).val = e.val + 1 := by
  dsimp only [eventAt]; split_ifs with h
  · simp only [OrientedEvent.ext_iff, Fin.ext_iff, and_true]
    exact ⟨fun hv ↦ ⟨hv, by omega⟩, fun hv ↦ hv.1⟩
  · simp only [OrientedEvent.ext_iff, Bool.false_eq_true, and_false, false_iff, not_and]
    intro hv1 hv2; exact h (by omega)

theorem eventAt_eq_false_iff (w : ClosedEventSeq N) (j : Fin w.wells.length)
    (e : Fin (N - 1)) :
    w.eventAt j = ⟨e, false⟩ ↔
      (w.wellAt j.val).val = e.val + 1 ∧ (w.wellAt (j.val + 1)).val = e.val := by
  dsimp only [eventAt]; split_ifs with h
  · simp only [OrientedEvent.ext_iff, Bool.true_eq_false, and_false, false_iff, not_and]
    intro hv1 hv2; omega
  · simp only [OrientedEvent.ext_iff, Fin.ext_iff, and_true]
    have hadj := w.step_adj_wellAt j.val
    exact ⟨fun hv2 ↦ ⟨by omega, hv2⟩, fun hv ↦ hv.2⟩

/-- Consecutive event list `(d₀, ..., d_{2k-1})`. -/
@[expose]
def events (w : ClosedEventSeq N) : List (OrientedEvent N) :=
  List.ofFn w.eventAt

theorem events_def (w : ClosedEventSeq N) : w.events = List.ofFn w.eventAt := rfl

/-- Initial oriented tunneling event `d₀` of `w`. -/
@[expose]
def firstEvent (w : ClosedEventSeq N) : OrientedEvent N :=
  w.eventAt ⟨0, w.length_pos⟩

theorem firstEvent_def (w : ClosedEventSeq N) :
    w.firstEvent = w.eventAt ⟨0, w.length_pos⟩ := rfl

/-- Cycle tail passed to `channelOpProd`/`eventPathWeight` starting and ending at
`w.firstEvent`. -/
@[expose]
def eventCycleTail (w : ClosedEventSeq N) : List (OrientedEvent N) :=
  w.events.tail ++ [w.firstEvent]

theorem eventCycleTail_def (w : ClosedEventSeq N) :
    w.eventCycleTail = w.events.tail ++ [w.firstEvent] := rfl

/-- Previous cyclic index `(j - 1) mod L`. -/
@[expose]
def prevIdx (w : ClosedEventSeq N) (j : Fin w.wells.length) : Fin w.wells.length :=
  ⟨(j.val + (w.wells.length - 1)) % w.wells.length, Nat.mod_lt _ w.length_pos⟩

theorem prevIdx_def (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    w.prevIdx j =
      ⟨(j.val + (w.wells.length - 1)) % w.wells.length, Nat.mod_lt _ w.length_pos⟩ := rfl

theorem prevIdx_val (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    (w.prevIdx j).val = (j.val + (w.wells.length - 1)) % w.wells.length := rfl

/-- Next cyclic index `(j + 1) mod L`. -/
@[expose]
def nextIdx (w : ClosedEventSeq N) (j : Fin w.wells.length) : Fin w.wells.length :=
  ⟨(j.val + 1) % w.wells.length, Nat.mod_lt _ w.length_pos⟩

theorem nextIdx_def (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    w.nextIdx j = ⟨(j.val + 1) % w.wells.length, Nat.mod_lt _ w.length_pos⟩ := rfl

@[simp]
theorem nextIdx_val (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    (w.nextIdx j).val = (j.val + 1) % w.wells.length := rfl

private theorem prevIdx_eq_shiftFin (w : ClosedEventSeq N) :
    w.prevIdx = shiftFin w.length_pos (w.wells.length - 1) := rfl

private theorem nextIdx_eq_shiftFin (w : ClosedEventSeq N) :
    w.nextIdx = shiftFin w.length_pos 1 := rfl

theorem prevIdx_nextIdx (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    w.prevIdx (w.nextIdx j) = j := by
  rw [prevIdx_eq_shiftFin, nextIdx_eq_shiftFin, shiftFin_add,
    Nat.add_comm 1, Nat.sub_add_cancel w.length_pos, shiftFin_length]

theorem nextIdx_prevIdx (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    w.nextIdx (w.prevIdx j) = j := by
  rw [prevIdx_eq_shiftFin, nextIdx_eq_shiftFin, shiftFin_add,
    Nat.sub_add_cancel w.length_pos, shiftFin_length]

@[simp]
theorem wellAt_prevIdx_add_one (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    w.wellAt ((w.prevIdx j).val + 1) = w.wellAt j.val := by
  have h := congrArg (fun k : Fin w.wells.length ↦ w.wellAt k.val) (w.nextIdx_prevIdx j)
  simpa [nextIdx, wellAt_def] using h

theorem wellAt_nextIdx (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    w.wellAt (w.nextIdx j).val = w.wellAt (j.val + 1) := by
  simp [wellAt_def, nextIdx]

theorem eventAt_consecutive (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    (w.eventAt (w.prevIdx j)).IsConsecutive (w.eventAt j) := by
  rw [OrientedEvent.isConsecutive_def, targetWell_eventAt, sourceWell_eventAt,
    wellAt_prevIdx_add_one]

/-- Forward crossing multiplicity of barrier $e$. -/
@[expose]
def forwardBarrierCount (w : ClosedEventSeq N) (e : Fin (N - 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin w.wells.length ↦ w.eventAt j = ⟨e, true⟩).card

theorem forwardBarrierCount_def (w : ClosedEventSeq N) (e : Fin (N - 1)) :
    w.forwardBarrierCount e =
      (Finset.univ.filter fun j : Fin w.wells.length ↦ w.eventAt j = ⟨e, true⟩).card := rfl

/-- Backward crossing multiplicity of barrier $e$. -/
@[expose]
def backwardBarrierCount (w : ClosedEventSeq N) (e : Fin (N - 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin w.wells.length ↦ w.eventAt j = ⟨e, false⟩).card

/-- Total crossings of barrier $e$ (`# {j : {v_j, v_{j+1}} = e}`). -/
@[expose]
def totalBarrierCrossings (w : ClosedEventSeq N) (e : Fin (N - 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin w.wells.length ↦ (w.eventAt j).barrier = e).card

/-- Barrier multiplicity $k_e(w)$ (`eq:ke`), equal to half the total crossings of barrier $e$. -/
@[expose]
def barrierCount (w : ClosedEventSeq N) (e : Fin (N - 1)) : ℕ :=
  w.forwardBarrierCount e

theorem barrierCount_def (w : ClosedEventSeq N) (e : Fin (N - 1)) :
    w.barrierCount e = w.forwardBarrierCount e := rfl

/-- Predicate recording an $\mathcal{I}\bar{\mathcal{I}}$ reflection ($v_{j-1} = v_{j+1}$) at
index `j`. -/
@[expose]
def IsReflAt (w : ClosedEventSeq N) (j : Fin w.wells.length) : Prop :=
  w.wellAt (w.prevIdx j).val = w.wellAt (j.val + 1)

theorem isReflAt_def (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    w.IsReflAt j ↔ w.wellAt (w.prevIdx j).val = w.wellAt (j.val + 1) := Iff.rfl

instance instDecidableIsReflAt (w : ClosedEventSeq N) : DecidablePred w.IsReflAt :=
  fun j ↦ inferInstanceAs (Decidable (w.wellAt (w.prevIdx j).val = w.wellAt (j.val + 1)))

theorem isReflAt_iff_event_reverse (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    w.IsReflAt j ↔ w.eventAt j = (w.eventAt (w.prevIdx j)).reverse := by
  rw [← OrientedEvent.isConsecutive_targetWell_eq_sourceWell_iff (w.eventAt_consecutive j),
    targetWell_eventAt, sourceWell_eventAt]
  exact eq_comm

/-- $\mathcal{I}\bar{\mathcal{I}}$ reflection count $R_v(w)$ at well $v$ (`eq:Rv`). -/
@[expose]
def reflCount (w : ClosedEventSeq N) (v : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin w.wells.length ↦ w.wellAt j.val = v ∧ w.IsReflAt j).card

theorem reflCount_def (w : ClosedEventSeq N) (v : Fin N) :
    w.reflCount v =
      (Finset.univ.filter fun j : Fin w.wells.length ↦
        w.wellAt j.val = v ∧ w.IsReflAt j).card := rfl

/-- $\mathcal{I}\mathcal{I}$/$\bar{\mathcal{I}}\bar{\mathcal{I}}$ transmission count $X_v(w)$
at well $v$ (`eq:Xv`). -/
@[expose]
def transCount (w : ClosedEventSeq N) (v : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin w.wells.length ↦ w.wellAt j.val = v ∧ ¬ w.IsReflAt j).card

theorem transCount_def (w : ClosedEventSeq N) (v : Fin N) :
    w.transCount v =
      (Finset.univ.filter fun j : Fin w.wells.length ↦
        w.wellAt j.val = v ∧ ¬ w.IsReflAt j).card := rfl

/-- Total number of $\mathcal{I}\bar{\mathcal{I}}$ pairs $R(w) = \sum_v R_v(w)$
(`eq:rawWordWeight`). -/
@[expose]
def totalReflCount (w : ClosedEventSeq N) : ℕ :=
  ∑ v : Fin N, w.reflCount v

theorem totalReflCount_def (w : ClosedEventSeq N) :
    w.totalReflCount = ∑ v : Fin N, w.reflCount v := rfl

/-- Total number of $\mathcal{I}\mathcal{I}$/$\bar{\mathcal{I}}\bar{\mathcal{I}}$ pairs
$X(w) = \sum_v X_v(w)$ (`eq:RXtotal`). -/
@[expose]
def totalTransCount (w : ClosedEventSeq N) : ℕ :=
  ∑ v : Fin N, w.transCount v

theorem totalTransCount_def (w : ClosedEventSeq N) :
    w.totalTransCount = ∑ v : Fin N, w.transCount v := rfl

/-- Count signature $(\mathbf{k}(w), \mathbf{R}(w), \mathbf{X}(w))$ (`eq:ke`--`eq:Xv`). -/
@[ext]
structure CountSignature (N : ℕ) where
  /-- Barrier multiplicities $k_e$. -/
  barriers : Fin (N - 1) → ℕ
  /-- Attractive reflection counts $R_v$. -/
  refls : Fin N → ℕ
  /-- Repulsive transmission counts $X_v$. -/
  trans : Fin N → ℕ
  deriving DecidableEq

/-- The count signature $(\mathbf{k}(w), \mathbf{R}(w), \mathbf{X}(w))$ attached to `w`. -/
@[expose]
def countSignature (w : ClosedEventSeq N) : CountSignature N :=
  ⟨w.barrierCount, w.reflCount, w.transCount⟩

theorem countSignature_def (w : ClosedEventSeq N) :
    w.countSignature = ⟨w.barrierCount, w.reflCount, w.transCount⟩ := rfl

theorem countSignature_barriers (w : ClosedEventSeq N) :
    w.countSignature.barriers = w.barrierCount := rfl

theorem countSignature_refls (w : ClosedEventSeq N) :
    w.countSignature.refls = w.reflCount := rfl

theorem countSignature_trans (w : ClosedEventSeq N) :
    w.countSignature.trans = w.transCount := rfl

theorem barrierCount_eq_of_countSignature {w₁ w₂ : ClosedEventSeq N}
    (h : w₁.countSignature = w₂.countSignature) :
    w₁.barrierCount = w₂.barrierCount :=
  congrArg CountSignature.barriers h

theorem reflCount_eq_of_countSignature {w₁ w₂ : ClosedEventSeq N}
    (h : w₁.countSignature = w₂.countSignature) :
    w₁.reflCount = w₂.reflCount :=
  congrArg CountSignature.refls h

theorem transCount_eq_of_countSignature {w₁ w₂ : ClosedEventSeq N}
    (h : w₁.countSignature = w₂.countSignature) :
    w₁.transCount = w₂.transCount :=
  congrArg CountSignature.trans h

end ClosedEventSeq

end ClosedEventSeqDefs

/-! #### Count identities: parity, arrival identity, and rotation/reversal invariance -/

section CountIdentities

namespace ClosedEventSeq

variable {N : ℕ}

theorem forwardBarrierCount_eq_backwardBarrierCount (w : ClosedEventSeq N)
    (e : Fin (N - 1)) :
    w.forwardBarrierCount e = w.backwardBarrierCount e := by
  let ind : Fin N → ℤ := fun v ↦ if v.val ≤ e.val then 0 else 1
  have hstep : ∀ j : Fin w.wells.length,
      ind (w.wellAt (j.val + 1)) - ind (w.wellAt j.val) =
        (if w.eventAt j = ⟨e, true⟩ then (1 : ℤ) else 0) -
          (if w.eventAt j = ⟨e, false⟩ then (1 : ℤ) else 0) := fun j ↦ by
    have hadj := w.step_adj_wellAt j.val
    have hT := w.eventAt_eq_true_iff j e
    have hF := w.eventAt_eq_false_iff j e
    have he := e.isLt
    have hj0 := (w.wellAt j.val).isLt
    have hj1 := (w.wellAt (j.val + 1)).isLt
    dsimp only [ind]
    by_cases heT : w.eventAt j = ⟨e, true⟩
    · have hTe := hT.mp heT
      simp only [heT, OrientedEvent.ext_iff, Bool.true_eq_false, and_false, ↓reduceIte]
      split_ifs <;> omega
    · by_cases heF : w.eventAt j = ⟨e, false⟩
      · have hFe := hF.mp heF
        simp only [heF, OrientedEvent.ext_iff, Bool.false_eq_true, and_false, ↓reduceIte]
        split_ifs <;> omega
      · simp only [heT, heF, ↓reduceIte]
        rcases hadj with h | h <;> split_ifs <;>
          first
          | omega
          | exact absurd (hT.mpr ⟨by omega, by omega⟩) heT
          | exact absurd (hF.mpr ⟨by omega, by omega⟩) heF
  have htel : (∑ j : Fin w.wells.length,
      (ind (w.wellAt (j.val + 1)) - ind (w.wellAt j.val))) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    refine Finset.sum_bij (fun j _ ↦ w.nextIdx j) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ by simpa [w.prevIdx_nextIdx] using congrArg w.prevIdx h)
      (fun j _ ↦ ⟨w.prevIdx j, Finset.mem_univ _, w.nextIdx_prevIdx j⟩)
      (fun j _ ↦ by rw [w.wellAt_nextIdx])
  have hsum_eq : (∑ j : Fin w.wells.length,
      ((if w.eventAt j = ⟨e, true⟩ then (1 : ℤ) else 0) -
        (if w.eventAt j = ⟨e, false⟩ then (1 : ℤ) else 0))) =
      (w.forwardBarrierCount e : ℤ) - (w.backwardBarrierCount e : ℤ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_boole, forwardBarrierCount, backwardBarrierCount]
  have hz : (w.forwardBarrierCount e : ℤ) - (w.backwardBarrierCount e : ℤ) = 0 := by
    calc (w.forwardBarrierCount e : ℤ) - (w.backwardBarrierCount e : ℤ)
        = ∑ j : Fin w.wells.length,
            ((if w.eventAt j = ⟨e, true⟩ then (1 : ℤ) else 0) -
              (if w.eventAt j = ⟨e, false⟩ then (1 : ℤ) else 0)) := hsum_eq.symm
      _ = ∑ j : Fin w.wells.length, (ind (w.wellAt (j.val + 1)) - ind (w.wellAt j.val)) :=
          Finset.sum_congr rfl fun j _ ↦ (hstep j).symm
      _ = 0 := htel
  omega

@[simp]
theorem backwardBarrierCount_eq_barrierCount (w : ClosedEventSeq N) (e : Fin (N - 1)) :
    w.backwardBarrierCount e = w.barrierCount e :=
  (w.forwardBarrierCount_eq_backwardBarrierCount e).symm

/-- Exact barrier-crossing formula `2 * k_e(w) = #{j : {v_j, v_{j+1}} = e}` (`eq:ke`). -/
theorem two_mul_barrierCount_eq_total (w : ClosedEventSeq N) (e : Fin (N - 1)) :
    2 * w.barrierCount e = w.totalBarrierCrossings e := by
  have hsplit : (Finset.univ.filter fun j : Fin w.wells.length ↦ (w.eventAt j).barrier = e) =
      (Finset.univ.filter fun j : Fin w.wells.length ↦ w.eventAt j = ⟨e, true⟩) ∪
      (Finset.univ.filter fun j : Fin w.wells.length ↦ w.eventAt j = ⟨e, false⟩) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases w.eventAt j with ⟨b, dir⟩; cases dir <;> simp [OrientedEvent.ext_iff]
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin w.wells.length ↦ w.eventAt j = ⟨e, true⟩)
      (Finset.univ.filter fun j : Fin w.wells.length ↦ w.eventAt j = ⟨e, false⟩) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
  rw [totalBarrierCrossings, hsplit, Finset.card_union_of_disjoint hdisj]
  change _ = w.forwardBarrierCount e + w.backwardBarrierCount e
  rw [backwardBarrierCount_eq_barrierCount]; change 2 * w.barrierCount e = w.barrierCount e + _
  omega

/-- Total bion grade equals sum of barrier multiplicities: $\sum_e k_e(w) = k(w)$
(`eq:RXtotal`). -/
theorem sum_barrierCount_eq_grade (w : ClosedEventSeq N) :
    (∑ e : Fin (N - 1), w.barrierCount e) = w.grade := by
  have h2 : 2 * (∑ e : Fin (N - 1), w.barrierCount e) = 2 * w.grade := by
    rw [Finset.mul_sum]
    simp_rw [two_mul_barrierCount_eq_total, totalBarrierCrossings]
    rw [← Finset.card_biUnion (fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2))]
    have huniv : Finset.univ.biUnion
        (fun e : Fin (N - 1) ↦ Finset.univ.filter fun j : Fin w.wells.length ↦
          (w.eventAt j).barrier = e) = Finset.univ := by
      ext j; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin, two_mul_grade]
  omega

private theorem card_filter_wellAt_outgoing (w : ClosedEventSeq N) (v : Fin N) (dir : Bool) :
    (Finset.univ.filter fun j : Fin w.wells.length ↦
        w.wellAt j.val = v ∧ (w.eventAt j).dir = dir).card =
      if dir then barrierRight w.barrierCount v else barrierLeft w.barrierCount v := by
  cases dir with
  | true =>
    rw [ite_eq_left rfl, barrierRight_def]
    split_ifs with hv
    · let e : Fin (N - 1) := ⟨v.val, hv⟩
      change _ = w.forwardBarrierCount e
      rw [forwardBarrierCount]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvj, hdir⟩
        rcases hev : w.eventAt j with ⟨b, d⟩
        rw [hev] at hdir; dsimp only at hdir; subst d
        have hs := w.sourceWell_eventAt j
        rw [hev, OrientedEvent.sourceWell_true, hvj] at hs
        have hb : b = e := Fin.ext (by have := congrArg Fin.val hs; dsimp [e] at *; omega)
        exact OrientedEvent.ext hb rfl
      · intro hev
        refine ⟨?_, by rw [hev]⟩
        have hs := w.sourceWell_eventAt j
        rw [hev, OrientedEvent.sourceWell_true] at hs
        exact Fin.ext (by have := congrArg Fin.val hs; dsimp [e] at *; omega)
    · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        not_and, true_implies]
      intro j hvj hdir
      rcases hev : w.eventAt j with ⟨b, d⟩
      rw [hev] at hdir; dsimp only at hdir; subst d
      have hs := w.sourceWell_eventAt j
      rw [hev, OrientedEvent.sourceWell_true, hvj] at hs
      have hblt := b.isLt; have hveq := congrArg Fin.val hs; dsimp at hveq; omega
  | false =>
    rw [ite_eq_right (by decide), barrierLeft_def]
    split_ifs with hv
    · let e : Fin (N - 1) := ⟨v.val - 1, by omega⟩
      rw [← backwardBarrierCount_eq_barrierCount, backwardBarrierCount]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvj, hdir⟩
        rcases hev : w.eventAt j with ⟨b, d⟩
        rw [hev] at hdir; dsimp only at hdir; subst d
        have hs := w.sourceWell_eventAt j
        rw [hev, OrientedEvent.sourceWell_false, hvj] at hs
        have hveq := congrArg Fin.val hs; dsimp at hveq
        have hb : b = e := Fin.ext (by dsimp [e]; omega)
        exact OrientedEvent.ext hb rfl
      · intro hev
        refine ⟨?_, by rw [hev]⟩
        have hs := w.sourceWell_eventAt j
        rw [hev, OrientedEvent.sourceWell_false] at hs
        exact Fin.ext (by have hveq := congrArg Fin.val hs; dsimp [e] at hveq; omega)
    · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        not_and, true_implies]
      intro j hvj hdir
      rcases hev : w.eventAt j with ⟨b, d⟩
      rw [hev] at hdir; dsimp only at hdir; subst d
      have hs := w.sourceWell_eventAt j
      rw [hev, OrientedEvent.sourceWell_false, hvj] at hs
      have hveq := congrArg Fin.val hs; dsimp at hveq; omega

private theorem card_filter_wellAt_incoming (w : ClosedEventSeq N) (v : Fin N) (dir : Bool) :
    (Finset.univ.filter fun j : Fin w.wells.length ↦
        w.wellAt j.val = v ∧ (w.eventAt (w.prevIdx j)).dir = dir).card =
      if dir then barrierLeft w.barrierCount v else barrierRight w.barrierCount v := by
  have hbij : (Finset.univ.filter fun j : Fin w.wells.length ↦
      w.wellAt j.val = v ∧ (w.eventAt (w.prevIdx j)).dir = dir).card =
      (Finset.univ.filter fun i : Fin w.wells.length ↦
        w.wellAt (i.val + 1) = v ∧ (w.eventAt i).dir = dir).card := by
    refine Finset.card_bij (fun j _ ↦ w.prevIdx j)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨by rw [w.wellAt_prevIdx_add_one, hj.1], hj.2⟩)
      (fun j₁ _ j₂ _ h ↦ by simpa [w.nextIdx_prevIdx] using congrArg w.nextIdx h)
      (fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨w.nextIdx i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, w.prevIdx_nextIdx i⟩
    rw [w.prevIdx_nextIdx, w.wellAt_nextIdx]; exact hi
  rw [hbij]
  cases dir with
  | true =>
    rw [ite_eq_left rfl, barrierLeft_def]
    split_ifs with hv
    · let e : Fin (N - 1) := ⟨v.val - 1, by omega⟩
      change _ = w.forwardBarrierCount e
      rw [forwardBarrierCount]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvi, hdir⟩
        rcases hev : w.eventAt i with ⟨b, d⟩
        rw [hev] at hdir; dsimp only at hdir; subst d
        have ht := w.targetWell_eventAt i
        rw [hev, OrientedEvent.targetWell_true, hvi] at ht
        have hb : b = e := Fin.ext (by have := congrArg Fin.val ht; dsimp [e] at *; omega)
        exact OrientedEvent.ext hb rfl
      · intro hev
        refine ⟨?_, by rw [hev]⟩
        have ht := w.targetWell_eventAt i
        rw [hev, OrientedEvent.targetWell_true] at ht
        exact Fin.ext (by have := congrArg Fin.val ht; dsimp [e] at *; omega)
    · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        not_and, true_implies]
      intro i hvi hdir
      rcases hev : w.eventAt i with ⟨b, d⟩
      rw [hev] at hdir; dsimp only at hdir; subst d
      have ht := w.targetWell_eventAt i
      rw [hev, OrientedEvent.targetWell_true, hvi] at ht
      have hveq := congrArg Fin.val ht; dsimp at hveq; omega
  | false =>
    rw [ite_eq_right (by decide), barrierRight_def]
    split_ifs with hv
    · let e : Fin (N - 1) := ⟨v.val, hv⟩
      rw [← backwardBarrierCount_eq_barrierCount, backwardBarrierCount]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvi, hdir⟩
        rcases hev : w.eventAt i with ⟨b, d⟩
        rw [hev] at hdir; dsimp only at hdir; subst d
        have ht := w.targetWell_eventAt i
        rw [hev, OrientedEvent.targetWell_false, hvi] at ht
        have hb : b = e := Fin.ext (by have := congrArg Fin.val ht; dsimp [e] at *; omega)
        exact OrientedEvent.ext hb rfl
      · intro hev
        refine ⟨?_, by rw [hev]⟩
        have ht := w.targetWell_eventAt i
        rw [hev, OrientedEvent.targetWell_false] at ht
        exact Fin.ext (by have := congrArg Fin.val ht; dsimp [e] at *; omega)
    · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        not_and, true_implies]
      intro i hvi hdir
      rcases hev : w.eventAt i with ⟨b, d⟩
      rw [hev] at hdir; dsimp only at hdir; subst d
      have ht := w.targetWell_eventAt i
      rw [hev, OrientedEvent.targetWell_false, hvi] at ht
      have hblt := b.isLt; have hveq := congrArg Fin.val ht; dsimp at hveq; omega

private theorem refl_vs_trans_dir_iff (w : ClosedEventSeq N) (j : Fin w.wells.length) :
    (w.IsReflAt j ↔ (w.eventAt j).dir ≠ (w.eventAt (w.prevIdx j)).dir) ∧
      (¬ w.IsReflAt j ↔ (w.eventAt j).dir = (w.eventAt (w.prevIdx j)).dir) := by
  have h1 : w.IsReflAt j ↔ (w.eventAt j).dir ≠ (w.eventAt (w.prevIdx j)).dir := by
    rw [isReflAt_iff_event_reverse]
    constructor
    · intro h heq
      have hdir := congrArg OrientedEvent.dir h
      rw [OrientedEvent.reverse_def, heq] at hdir
      cases h' : (w.eventAt (w.prevIdx j)).dir <;> simp [h'] at hdir
    · intro hne
      have hc := w.eventAt_consecutive j
      rw [OrientedEvent.isConsecutive_def] at hc
      rcases he1 : w.eventAt (w.prevIdx j) with ⟨b1, d1⟩
      rcases he2 : w.eventAt j with ⟨b2, d2⟩
      rw [he1, he2] at hne hc; dsimp only at hne
      have hb1 := b1.isLt; have hb2 := b2.isLt
      cases d1 <;> cases d2 <;>
        simp only [ne_eq, not_true_eq_false, Bool.false_eq_true] at hne
      · simp only [OrientedEvent.targetWell_false, OrientedEvent.sourceWell_true,
          Fin.mk.injEq] at hc
        rw [OrientedEvent.reverse_def, Bool.not_false]
        exact OrientedEvent.ext (Fin.ext (by dsimp; omega)) rfl
      · simp only [OrientedEvent.targetWell_true, OrientedEvent.sourceWell_false,
          Fin.mk.injEq] at hc
        rw [OrientedEvent.reverse_def, Bool.not_true]
        exact OrientedEvent.ext (Fin.ext (by dsimp; omega)) rfl
  exact ⟨h1, by rw [h1, not_ne_iff]⟩

/-- Parity of transmission count: $X_v(w)$ is even for every well $v$
(`eq:reducedWordWeight`). -/
theorem even_transCount (w : ClosedEventSeq N) (v : Fin N) : Even (w.transCount v) := by
  let sTT := Finset.univ.filter fun j : Fin w.wells.length ↦
    w.wellAt j.val = v ∧ (w.eventAt (w.prevIdx j)).dir = true ∧ (w.eventAt j).dir = true
  let sFF := Finset.univ.filter fun j : Fin w.wells.length ↦
    w.wellAt j.val = v ∧ (w.eventAt (w.prevIdx j)).dir = false ∧ (w.eventAt j).dir = false
  let sTF := Finset.univ.filter fun j : Fin w.wells.length ↦
    w.wellAt j.val = v ∧ (w.eventAt (w.prevIdx j)).dir = true ∧ (w.eventAt j).dir = false
  have hL_in : sTT.card + sTF.card = barrierLeft w.barrierCount v := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [sTT, sTF, Finset.mem_filter] at h1 h2; rw [h1.2.2.2] at h2; cases h2.2.2.2)]
    have hcard := w.card_filter_wellAt_incoming v true
    simp only [↓reduceIte] at hcard
    rw [← hcard]; congr 1; ext j
    simp only [sTT, sTF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases (w.eventAt j).dir <;> tauto
  have hL_out : sFF.card + sTF.card = barrierLeft w.barrierCount v := by
    rw [add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [sTF, sFF, Finset.mem_filter] at h1 h2; rw [h1.2.2.1] at h2; cases h2.2.2.1)]
    have hcard := w.card_filter_wellAt_outgoing v false
    simp only [Bool.false_eq_true, ↓reduceIte] at hcard
    rw [← hcard]; congr 1; ext j
    simp only [sTF, sFF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases (w.eventAt (w.prevIdx j)).dir <;> tauto
  have hTT_eq_FF : sTT.card = sFF.card := by omega
  have hX_split : (Finset.univ.filter fun j : Fin w.wells.length ↦
      w.wellAt j.val = v ∧ ¬ w.IsReflAt j) = sTT ∪ sFF := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sTT, sFF,
      (w.refl_vs_trans_dir_iff j).2]
    cases (w.eventAt j).dir <;> cases (w.eventAt (w.prevIdx j)).dir <;> simp
  have hX_disj : Disjoint sTT sFF := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [sTT, sFF, Finset.mem_filter] at h1 h2; rw [h1.2.2.1] at h2; cases h2.2.2.1
  rw [transCount, hX_split, Finset.card_union_of_disjoint hX_disj, ← hTT_eq_FF]
  exact ⟨sTT.card, rfl⟩

/-- Arrival identity $R_v(w) + X_v(w) = k_{v-1}(w) + k_v(w)$ (`eq:arrivalIdentity`). -/
theorem reflCount_add_transCount (w : ClosedEventSeq N) (v : Fin N) :
    w.reflCount v + w.transCount v =
      barrierLeft w.barrierCount v + barrierRight w.barrierCount v := by
  have hsplit1 : (Finset.univ.filter fun j : Fin w.wells.length ↦ w.wellAt j.val = v) =
      (Finset.univ.filter fun j : Fin w.wells.length ↦ w.wellAt j.val = v ∧ w.IsReflAt j) ∪
      (Finset.univ.filter fun j : Fin w.wells.length ↦ w.wellAt j.val = v ∧ ¬ w.IsReflAt j) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
  have hdisj1 : Disjoint
      (Finset.univ.filter fun j : Fin w.wells.length ↦ w.wellAt j.val = v ∧ w.IsReflAt j)
      (Finset.univ.filter fun j : Fin w.wells.length ↦ w.wellAt j.val = v ∧ ¬ w.IsReflAt j) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
  have hsplit2 : (Finset.univ.filter fun j : Fin w.wells.length ↦ w.wellAt j.val = v) =
      (Finset.univ.filter fun j : Fin w.wells.length ↦
        w.wellAt j.val = v ∧ (w.eventAt j).dir = false) ∪
      (Finset.univ.filter fun j : Fin w.wells.length ↦
        w.wellAt j.val = v ∧ (w.eventAt j).dir = true) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases (w.eventAt j).dir <;> simp
  have hdisj2 : Disjoint
      (Finset.univ.filter fun j : Fin w.wells.length ↦
        w.wellAt j.val = v ∧ (w.eventAt j).dir = false)
      (Finset.univ.filter fun j : Fin w.wells.length ↦
        w.wellAt j.val = v ∧ (w.eventAt j).dir = true) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2] at h2; cases h2.2.2
  have hc1 : (Finset.univ.filter fun j : Fin w.wells.length ↦ w.wellAt j.val = v).card =
      w.reflCount v + w.transCount v := by
    rw [hsplit1, Finset.card_union_of_disjoint hdisj1]; rfl
  have hc2 : (Finset.univ.filter fun j : Fin w.wells.length ↦ w.wellAt j.val = v).card =
      barrierLeft w.barrierCount v + barrierRight w.barrierCount v := by
    rw [hsplit2, Finset.card_union_of_disjoint hdisj2,
      w.card_filter_wellAt_outgoing v false, w.card_filter_wellAt_outgoing v true]
    simp
  omega

/-- Sum of boundary-extended barrier counts equals twice total grade. -/
theorem sum_barrierLeft_add_barrierRight {M : Type*} [AddCommMonoid M]
    (f : Fin (N - 1) → M) :
    (∑ v : Fin N, (barrierLeft f v + barrierRight f v)) =
      (∑ e : Fin (N - 1), f e) + (∑ e : Fin (N - 1), f e) := by
  rw [Finset.sum_add_distrib]; congr 1
  · cases N with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_succ, barrierLeft_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [barrierLeft_def]
  · cases N with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_castSucc, barrierRight_last _ _ (by simp), add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [barrierRight_def]

/-- Total pair identity $R(w) + X(w) = 2|\mathbf{k}(w)| = 2k(w)$ (`eq:RXtotal`). -/
theorem totalReflCount_add_totalTransCount (w : ClosedEventSeq N) :
    w.totalReflCount + w.totalTransCount = 2 * w.grade := by
  rw [totalReflCount, totalTransCount, ← Finset.sum_add_distrib]
  simp_rw [reflCount_add_transCount]
  rw [sum_barrierLeft_add_barrierRight, sum_barrierCount_eq_grade]
  omega

/-- Parity of total reflection count: $R(w)$ is even (`eq:reducedWordWeight`,
`eq:lowerOrientationCancellation`). -/
theorem even_totalReflCount (w : ClosedEventSeq N) : Even w.totalReflCount := by
  have hX : Even w.totalTransCount :=
    Finset.sum_induction w.transCount Even (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩
      fun v _ ↦ w.even_transCount v
  obtain ⟨x, hx⟩ := hX
  have htot := w.totalReflCount_add_totalTransCount
  refine ⟨w.grade - x, ?_⟩
  omega

/-- Cyclic rotation of a closed event sequence by `m` steps. -/
@[expose]
def rotate (w : ClosedEventSeq N) (m : ℕ) : ClosedEventSeq N where
  wells := w.wells.rotate m
  nonempty := by simpa [List.rotate_eq_nil_iff] using w.nonempty
  step_adj j := by
    have hm_len : (w.wells.rotate m).length = w.wells.length := List.length_rotate _ _
    let j0 : Fin w.wells.length := ⟨(j.val + m) % w.wells.length, Nat.mod_lt _ w.length_pos⟩
    have hj1 : (w.wells.rotate m)[j.val] = w.wells[j0.val] := by rw [List.getElem_rotate]
    have hj2 : (w.wells.rotate m)[(j.val + 1) % (w.wells.rotate m).length]'(
        Nat.mod_lt _ (by simp [w.length_pos])) =
        w.wells[(j0.val + 1) % w.wells.length]'(Nat.mod_lt _ w.length_pos) := by
      rw [List.getElem_rotate]
      congr 1
      dsimp only [j0]
      rw [congrArg ((j.val + 1) % ·) hm_len, Nat.mod_add_mod, Nat.mod_add_mod (j.val + m),
        Nat.add_right_comm]
    have hstep := w.step_adj j0
    simp only [Fin.getElem_fin] at hstep ⊢
    rw [hj1, hj2]; exact hstep

/-- Time/order reversal of a closed event sequence. -/
@[expose]
def rev (w : ClosedEventSeq N) : ClosedEventSeq N where
  wells := w.wells.reverse
  nonempty := by simpa using w.nonempty
  step_adj j := by
    have hlen : w.wells.reverse.length = w.wells.length := List.length_reverse
    let L := w.wells.length
    have hjlt : j.val < L := Nat.lt_of_lt_of_eq j.isLt hlen
    let jcurr : Fin L := ⟨L - 1 - j.val, by omega⟩
    let jprev := w.prevIdx jcurr
    have h1 : w.wells.reverse[j.val] = w.wells[jcurr.val] := List.getElem_reverse (by omega)
    have h2 : w.wells.reverse[(j.val + 1) % w.wells.reverse.length]'(
        Nat.mod_lt _ (by simp [w.length_pos])) = w.wells[jprev.val] := by
      rw [List.getElem_reverse]
      congr 1
      dsimp only [jprev, prevIdx, jcurr]
      rw [congrArg ((j.val + 1) % ·) hlen]
      by_cases hj : j.val + 1 < L
      · rw [Nat.mod_eq_of_lt hj,
          show L - 1 - (j.val + 1) = L - 2 - j.val by omega,
          show L - 1 - j.val + (L - 1) = (L - 2 - j.val) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hj' : j.val + 1 = L := by omega
        rw [hj', Nat.mod_self, Nat.sub_zero,
          show L - 1 - j.val = 0 by omega, zero_add, Nat.mod_eq_of_lt (by omega)]
    have hstep := w.step_adj jprev
    simp only [Fin.getElem_fin] at hstep ⊢
    have hnext : (jprev.val + 1) % w.wells.length = jcurr.val := by
      have hn := congrArg Fin.val (w.nextIdx_prevIdx jcurr)
      simpa [nextIdx] using hn
    have hstep' : (w.wells[jprev.val]).val + 1 = (w.wells[jcurr.val]).val ∨
        (w.wells[jcurr.val]).val + 1 = (w.wells[jprev.val]).val := by
      simpa only [hnext] using hstep
    rw [h1, h2]; exact hstep'.symm

@[simp]
theorem rev_wells (w : ClosedEventSeq N) : w.rev.wells = w.wells.reverse := rfl

private theorem isRotated_wellAt_shift {w₁ w₂ : ClosedEventSeq N}
    (hrot : w₁.wells.IsRotated w₂.wells) :
    ∃ m : ℕ, w₂.wells.length = w₁.wells.length ∧
      ∀ i : ℕ, w₂.wellAt i = w₁.wellAt (i + m) := by
  obtain ⟨m, hm⟩ := hrot
  refine ⟨m, hm ▸ List.length_rotate _ _, fun i ↦ ?_⟩
  simp only [wellAt_def, ← hm, List.length_rotate, List.getElem_rotate, Nat.mod_add_mod]

/-- Cyclic rotations preserve the count signature $(\mathbf{k}, \mathbf{R}, \mathbf{X})$. -/
theorem countSignature_eq_of_isRotated {w₁ w₂ : ClosedEventSeq N}
    (hrot : w₁.wells.IsRotated w₂.wells) :
    w₁.countSignature = w₂.countSignature := by
  obtain ⟨m, hlen, hshift⟩ := isRotated_wellAt_shift hrot
  let φ : Fin w₂.wells.length → Fin w₁.wells.length :=
    fun j ↦ shiftFin w₁.length_pos m ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen⟩
  have hφ_inj : Function.Injective φ := fun a b h ↦
    Fin.ext (congrArg (Fin.val : Fin w₁.wells.length → ℕ) (shiftFin_inj w₁.length_pos m h))
  have hφ_surj : Function.Surjective φ := fun i ↦ by
    obtain ⟨k, hk⟩ := shiftFin_surj w₁.length_pos m i
    exact ⟨⟨k.val, Nat.lt_of_lt_of_eq k.isLt hlen.symm⟩, hk⟩
  have hev : ∀ j : Fin w₂.wells.length, w₂.eventAt j = w₁.eventAt (φ j) := fun j ↦ by
    have h0 : w₂.wellAt j.val = w₁.wellAt (φ j).val := by
      rw [hshift j.val, shiftFin_val]; rw [← wellAt_mod w₁ (j.val + m)]
    have h1 : w₂.wellAt (j.val + 1) = w₁.wellAt ((φ j).val + 1) := by
      rw [hshift (j.val + 1), shiftFin_val]
      simp only [wellAt_def, Nat.mod_add_mod, Nat.add_right_comm]
    have h0' := congrArg Fin.val h0
    have h1' := congrArg Fin.val h1
    rcases he2 : w₂.eventAt j with ⟨b2, d2⟩
    rcases he1 : w₁.eventAt (φ j) with ⟨b1, d1⟩
    have hb1 := b1.isLt; have hb2 := b2.isLt
    cases d2 <;> cases d1
    · have ha := (w₂.eventAt_eq_false_iff j b2).mp he2
      have hb := (w₁.eventAt_eq_false_iff (φ j) b1).mp he1
      exact OrientedEvent.ext (Fin.ext (by dsimp; omega)) rfl
    · have ha := (w₂.eventAt_eq_false_iff j b2).mp he2
      have hb := (w₁.eventAt_eq_true_iff (φ j) b1).mp he1
      omega
    · have ha := (w₂.eventAt_eq_true_iff j b2).mp he2
      have hb := (w₁.eventAt_eq_false_iff (φ j) b1).mp he1
      omega
    · have ha := (w₂.eventAt_eq_true_iff j b2).mp he2
      have hb := (w₁.eventAt_eq_true_iff (φ j) b1).mp he1
      exact OrientedEvent.ext (Fin.ext (by dsimp; omega)) rfl
  have hrefl : ∀ j : Fin w₂.wells.length, w₂.IsReflAt j ↔ w₁.IsReflAt (φ j) := fun j ↦ by
    rw [w₂.isReflAt_iff_event_reverse, w₁.isReflAt_iff_event_reverse]
    have hp1 : (j.val + (w₂.wells.length - 1)) % w₂.wells.length =
        (j.val + (w₁.wells.length - 1)) % w₁.wells.length :=
      congrArg (fun n ↦ (j.val + (n - 1)) % n) hlen
    have hp : φ (w₂.prevIdx j) = w₁.prevIdx (φ j) := by
      ext; simp only [φ, prevIdx, shiftFin_val]
      rw [hp1, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
    rw [hev j, hev (w₂.prevIdx j), hp]
  ext x
  · dsimp only [countSignature, barrierCount, forwardBarrierCount]
    symm; refine Finset.card_bij (fun j _ ↦ φ j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hev j]; exact (Finset.mem_filter.mp hj).2⟩)
      (fun a _ b _ h ↦ hφ_inj h)
      (fun i hi ↦ let ⟨j, hj⟩ := hφ_surj i
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hev j, hj]; exact (Finset.mem_filter.mp hi).2⟩, hj⟩)
  · dsimp only [countSignature, reflCount]
    symm; refine Finset.card_bij (fun j _ ↦ φ j)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨by rw [← wellAt_mod w₁ (φ j).val, show (φ j).val % w₁.wells.length =
          (j.val + m) % w₁.wells.length from Nat.mod_eq_of_lt (φ j).isLt, wellAt_mod,
          ← hshift j.val, hj.1], (hrefl j).mp hj.2⟩)
      (fun a _ b _ h ↦ hφ_inj h)
      (fun i hi ↦ let ⟨j, hj⟩ := hφ_surj i
        Finset.mem_filter.mp hi |> fun h' ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by rw [hshift j.val]
              have hv : w₁.wellAt (φ j).val = x := hj ▸ h'.2.1
              simpa [φ, shiftFin_val] using hv,
            (hrefl j).mpr (hj ▸ h'.2.2)⟩⟩, hj⟩)
  · dsimp only [countSignature, transCount]
    symm; refine Finset.card_bij (fun j _ ↦ φ j)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨by have hv := hj.1; rw [hshift j.val] at hv; simpa [φ, shiftFin_val] using hv,
          mt (hrefl j).mpr hj.2⟩)
      (fun a _ b _ h ↦ hφ_inj h)
      (fun i hi ↦ let ⟨j, hj⟩ := hφ_surj i
        Finset.mem_filter.mp hi |> fun h' ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by rw [hshift j.val]
              have hv : w₁.wellAt (φ j).val = x := hj ▸ h'.2.1
              simpa [φ, shiftFin_val] using hv,
            mt (hrefl j).mp (hj ▸ h'.2.2)⟩⟩, hj⟩)

/-- Time reversal preserves the count signature $(\mathbf{k}, \mathbf{R}, \mathbf{X})$. -/
theorem rev_countSignature (w : ClosedEventSeq N) :
    w.rev.countSignature = w.countSignature := by
  have hlen : w.rev.wells.length = w.wells.length := List.length_reverse
  let L := w.wells.length
  have hL : 0 < L := w.length_pos
  let φ : Fin w.rev.wells.length → Fin L :=
    fun j ↦ ⟨L - 1 - j.val, by have := Nat.lt_of_lt_of_eq j.isLt hlen; omega⟩
  have hφ_inj : Function.Injective φ := fun a b h ↦ by
    have hv := congrArg Fin.val h; dsimp [φ] at hv
    have ha := Nat.lt_of_lt_of_eq a.isLt hlen
    have hb := Nat.lt_of_lt_of_eq b.isLt hlen
    exact Fin.ext (by omega)
  have hφ_surj : Function.Surjective φ := fun i ↦
    ⟨⟨L - 1 - i.val, Nat.lt_of_lt_of_eq (by omega) hlen.symm⟩, Fin.ext (by dsimp [φ]; omega)⟩
  have hrev_at : ∀ t : ℕ, w.rev.wellAt t = w.wellAt (L - 1 - t % L) := fun t ↦ by
    have ht : t % w.rev.wells.length = t % L := congrArg (t % ·) hlen
    have hlt_rev : t % w.rev.wells.length < w.wells.reverse.length := Nat.mod_lt t w.rev.length_pos
    have h1 : w.rev.wellAt t = w.wells.reverse[t % w.rev.wells.length]'hlt_rev := rfl
    have h2 := List.getElem_reverse (l := w.wells) hlt_rev
    have hlt_L : L - 1 - t % L < L := by have := Nat.mod_lt t hL; omega
    have h3 : w.wells[w.wells.length - 1 - t % w.rev.wells.length]'(by omega) =
        w.wellAt (L - 1 - t % L) := by
      rw [wellAt_def]; congr 1; rw [ht, Nat.mod_eq_of_lt hlt_L]
    exact h1.trans (h2.trans h3)
  have hwell_rev : ∀ j : Fin w.rev.wells.length, w.rev.wellAt j.val = w.wellAt (φ j).val :=
    fun j ↦ by
      have hj : j.val < L := Nat.lt_of_lt_of_eq j.isLt hlen
      rw [hrev_at j.val, Nat.mod_eq_of_lt hj]
  have hnext_rev : ∀ j : Fin w.rev.wells.length,
      w.rev.wellAt (j.val + 1) = w.wellAt (w.prevIdx (φ j)).val := fun j ↦ by
    have hj : j.val < L := Nat.lt_of_lt_of_eq j.isLt hlen
    rw [hrev_at (j.val + 1)]
    congr 1
    dsimp only [prevIdx, φ]
    by_cases hj1 : j.val + 1 < L
    · rw [Nat.mod_eq_of_lt hj1,
        show L - 1 - (j.val + 1) = L - 2 - j.val by omega,
        show L - 1 - j.val + (L - 1) = (L - 2 - j.val) + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hj' : j.val + 1 = L := by omega
      rw [hj', Nat.mod_self, Nat.sub_zero,
        show L - 1 - j.val = 0 by omega, zero_add,
        Nat.mod_eq_of_lt (show w.wells.length - 1 < w.wells.length by omega)]
  have hprev_rev : ∀ j : Fin w.rev.wells.length,
      w.rev.wellAt (w.rev.prevIdx j).val = w.wellAt ((φ j).val + 1) := fun j ↦ by
    have hj : j.val < L := Nat.lt_of_lt_of_eq j.isLt hlen
    rw [hrev_at (w.rev.prevIdx j).val]
    have hmod_prev : (w.rev.prevIdx j).val % L = (j.val + (L - 1)) % L := by
      dsimp only [prevIdx]
      rw [congrArg (fun n ↦ (j.val + (n - 1)) % n) hlen, Nat.mod_mod]
    rw [hmod_prev]
    by_cases hj0 : j.val = 0
    · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega),
        show L - 1 - (L - 1) = 0 by omega]
      dsimp only [φ]; rw [hj0, Nat.sub_zero, Nat.sub_add_cancel hL, wellAt_length]
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      rw [show j.val + (L - 1) = (j.val - 1) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      congr 1; dsimp [φ]; omega
  have hrefl : ∀ j : Fin w.rev.wells.length, w.rev.IsReflAt j ↔ w.IsReflAt (φ j) := fun j ↦ by
    simp only [IsReflAt]
    rw [hprev_rev, hnext_rev]
    exact eq_comm
  ext x
  · dsimp only [countSignature]
    suffices h2 : 2 * w.rev.barrierCount x = 2 * w.barrierCount x by omega
    rw [w.rev.two_mul_barrierCount_eq_total, w.two_mul_barrierCount_eq_total]
    refine Finset.card_bij (fun j _ ↦ w.prevIdx (φ j)) ?_ (fun a _ b _ h ↦ hφ_inj (by
        simpa [w.nextIdx_prevIdx] using congrArg w.nextIdx h)) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hs := w.rev.sourceWell_eventAt j; have ht := w.rev.targetWell_eventAt j
      have hs' := w.sourceWell_eventAt (w.prevIdx (φ j))
      have ht' := w.targetWell_eventAt (w.prevIdx (φ j))
      rw [hwell_rev j] at hs; rw [hnext_rev j] at ht; rw [w.wellAt_prevIdx_add_one] at ht'
      rcases he1 : w.rev.eventAt j with ⟨b1, d1⟩
      rcases he2 : w.eventAt (w.prevIdx (φ j)) with ⟨b2, d2⟩
      rw [he1] at hs ht hj; rw [he2] at hs' ht'
      dsimp only at hj ⊢
      have hb1 := b1.isLt; have hb2 := b2.isLt
      cases d1 <;> cases d2 <;>
        simp only [OrientedEvent.sourceWell_true, OrientedEvent.sourceWell_false,
          OrientedEvent.targetWell_true, OrientedEvent.targetWell_false, Fin.ext_iff]
          at hs ht hs' ht'
      · exfalso; omega
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
      · exfalso; omega
    · intro i hi
      obtain ⟨j, hj⟩ := hφ_surj (w.nextIdx i)
      have hpi : w.prevIdx (φ j) = i := by rw [hj, w.prevIdx_nextIdx]
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hs := w.rev.sourceWell_eventAt j; have ht := w.rev.targetWell_eventAt j
      have hs' := w.sourceWell_eventAt i; have ht' := w.targetWell_eventAt i
      rw [hwell_rev j, hj, w.wellAt_nextIdx] at hs
      rw [hnext_rev j, hpi] at ht
      rcases he1 : w.rev.eventAt j with ⟨b1, d1⟩; rcases he2 : w.eventAt i with ⟨b2, d2⟩
      rw [he1] at hs ht; rw [he2] at hs' ht' hi; dsimp only at hi ⊢
      have hb1 := b1.isLt; have hb2 := b2.isLt
      cases d1 <;> cases d2 <;>
        simp only [OrientedEvent.sourceWell_true, OrientedEvent.sourceWell_false,
          OrientedEvent.targetWell_true, OrientedEvent.targetWell_false, Fin.ext_iff]
          at hs ht hs' ht'
      · exfalso; omega
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
      · exfalso; omega
  · dsimp only [countSignature, reflCount]
    refine Finset.card_bij (fun j _ ↦ φ j)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨(hwell_rev j).symm.trans hj.1, (hrefl j).mp hj.2⟩)
      (fun a _ b _ h ↦ hφ_inj h)
      (fun i hi ↦ let ⟨j, hj⟩ := hφ_surj i
        Finset.mem_filter.mp hi |> fun h' ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨(hwell_rev j).trans (hj ▸ h'.2.1), (hrefl j).mpr (hj ▸ h'.2.2)⟩⟩, hj⟩)
  · dsimp only [countSignature, transCount]
    refine Finset.card_bij (fun j _ ↦ φ j)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨(hwell_rev j).symm.trans hj.1, mt (hrefl j).mpr hj.2⟩)
      (fun a _ b _ h ↦ hφ_inj h)
      (fun i hi ↦ let ⟨j, hj⟩ := hφ_surj i
        Finset.mem_filter.mp hi |> fun h' ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨(hwell_rev j).trans (hj ▸ h'.2.1), mt (hrefl j).mp (hj ▸ h'.2.2)⟩⟩, hj⟩)

/-- Cyclic symmetry factor $\mathsf{s}(w)$: number of cyclic shifts fixing `w.wells`
(`eq:rootingFactorDerivation`). -/
@[expose]
def cyclicSymmetry (w : ClosedEventSeq N) : ℕ :=
  (Finset.univ.filter fun m : Fin w.wells.length ↦ w.wells.rotate m.val = w.wells).card

theorem cyclicSymmetry_def (w : ClosedEventSeq N) :
    w.cyclicSymmetry =
      (Finset.univ.filter fun m : Fin w.wells.length ↦
        w.wells.rotate m.val = w.wells).card := rfl

theorem cyclicSymmetry_pos (w : ClosedEventSeq N) : 0 < w.cyclicSymmetry := by
  refine Finset.card_pos.mpr ⟨⟨0, w.length_pos⟩, ?_⟩
  simp

/-- Predicate expressing that `w` is primitive ($\mathsf{s}(w) = 1$, no nontrivial cyclic
periodicity). -/
@[expose]
def IsPrimitive (w : ClosedEventSeq N) : Prop := w.cyclicSymmetry = 1

instance instDecidableIsPrimitive (w : ClosedEventSeq N) : Decidable w.IsPrimitive :=
  inferInstanceAs (Decidable (w.cyclicSymmetry = 1))

/-- Finite set of distinct cyclic rotations of `w.wells`. -/
@[expose]
def cyclicClass (w : ClosedEventSeq N) : Finset (List (Fin N)) :=
  (Finset.univ : Finset (Fin w.wells.length)).image fun m ↦ w.wells.rotate m.val

private theorem rotate_cancel_left {α : Type*} (l u : List α) (m : ℕ)
    (h : l.rotate m = u.rotate m) : l = u := by
  rcases Nat.eq_zero_or_pos l.length with hl0 | hlpos
  · have hu0 : u.length = 0 := by
      have hlen := congrArg List.length h
      rw [List.length_rotate, List.length_rotate, hl0] at hlen; exact hlen.symm
    rw [List.length_eq_zero_iff.mp hl0, List.length_eq_zero_iff.mp hu0]
  · have hu : u.length = l.length := by
      have hlen := congrArg List.length h
      rw [List.length_rotate, List.length_rotate] at hlen; exact hlen.symm
    have h2 := congrArg (fun x ↦ x.rotate (l.length - m % l.length)) h
    rw [List.rotate_rotate, List.rotate_rotate] at h2
    have hm1 : l.rotate (m + (l.length - m % l.length)) = l := by
      rw [← List.rotate_mod l, ← Nat.mod_add_mod m l.length (l.length - m % l.length),
        show m % l.length + (l.length - m % l.length) = l.length by
          have := Nat.mod_lt m hlpos; omega,
        Nat.mod_self, List.rotate_zero]
    have hm2 : u.rotate (m + (l.length - m % l.length)) = u := by
      rw [← List.rotate_mod u, hu, ← Nat.mod_add_mod m l.length (l.length - m % l.length),
        show m % l.length + (l.length - m % l.length) = l.length by
          have := Nat.mod_lt m hlpos; omega,
        Nat.mod_self, List.rotate_zero]
    rw [hm1, hm2] at h2; exact h2

/-- Exact orbit-stabilizer identity `#(cyclic class of w) * s(w) = 2 * k(w)`
(`eq:rootingFactorDerivation`). -/
theorem cyclicClass_card_mul_cyclicSymmetry (w : ClosedEventSeq N) :
    w.cyclicClass.card * w.cyclicSymmetry = 2 * w.grade := by
  set L := w.wells.length
  have hL : 0 < L := w.length_pos
  have hfiber : ∀ u ∈ w.cyclicClass,
      (Finset.univ.filter fun m : Fin L ↦ w.wells.rotate m.val = u).card = w.cyclicSymmetry := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m₀, _, rfl⟩
    refine Finset.card_bij (fun m _ ↦ shiftFin hL (L - m₀.val) m)
      (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ shiftFin_inj hL (L - m₀.val) h) (fun s hs ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, shiftFin_val] at hm ⊢
      have hrot : (w.wells.rotate ((m.val + (L - m₀.val)) % L)).rotate m₀.val =
          w.wells.rotate m₀.val := by
        rw [List.rotate_rotate, ← List.rotate_mod w.wells,
          Nat.mod_add_mod, show m.val + (L - m₀.val) + m₀.val = m.val + L by
            have := m₀.isLt; omega,
          Nat.add_mod_right, List.rotate_mod, hm]
      exact rotate_cancel_left _ _ m₀.val hrot
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨shiftFin hL m₀.val s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [shiftFin_val, ← List.rotate_mod w.wells, Nat.mod_mod, List.rotate_mod,
          ← List.rotate_rotate, hs]
      · rw [shiftFin_add, show m₀.val + (L - m₀.val) = L by have := m₀.isLt; omega,
          shiftFin_length]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun m : Fin L ↦ w.wells.rotate m.val)
    (s := Finset.univ) (t := w.cyclicClass)
    (fun m _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ m))
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  rw [w.two_mul_grade]; change w.cyclicClass.card * w.cyclicSymmetry = L
  rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- Trace symmetry factor derivation
$-\frac{1}{2k} \frac{2k}{\mathsf{s}(w)} = -\frac{1}{\mathsf{s}(w)}$
(`eq:rootingFactorDerivation`). -/
theorem rootingFactor_mul_cyclicClass_card (w : ClosedEventSeq N) :
    -(1 / (2 * (w.grade : ℚ))) * (w.cyclicClass.card : ℚ) = -(1 / (w.cyclicSymmetry : ℚ)) := by
  have hk : (w.grade : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.grade_pos.ne'
  have hs : (w.cyclicSymmetry : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.cyclicSymmetry_pos.ne'
  have hcard : (w.cyclicClass.card : ℚ) * (w.cyclicSymmetry : ℚ) = 2 * (w.grade : ℚ) := by
    exact_mod_cast w.cyclicClass_card_mul_cyclicSymmetry
  field_simp [hk, hs]
  linarith [hcard]

end ClosedEventSeq

/-- Closed event sequences of bion grade at most $K$ ($\mathcal{W}_{\le K}$,
`eq:gradeWiseQZIModulesPhysics`). -/
@[expose]
def ClosedEventSeqLe (N K : ℕ) : Type :=
  {w : ClosedEventSeq N // w.grade ≤ K}

instance instDecidableEqClosedEventSeqLe (N K : ℕ) : DecidableEq (ClosedEventSeqLe N K) :=
  inferInstanceAs (DecidableEq {w : ClosedEventSeq N // w.grade ≤ K})

noncomputable instance instFintypeClosedEventSeqLe (N K : ℕ) : Fintype (ClosedEventSeqLe N K) := by
  let enc : ClosedEventSeqLe N K → (Fin (2 * K) → Option (Fin N)) :=
    fun w i ↦ w.1.wells[i.val]?
  have henc_inj : Function.Injective enc := fun w₁ w₂ h ↦ by
    apply Subtype.ext; apply ClosedEventSeq.ext
    refine List.ext_getElem? fun i ↦ ?_
    by_cases hi : i < 2 * K
    · exact congrFun h ⟨i, hi⟩
    · have h1 : w₁.1.wells.length ≤ i := by have := w₁.1.two_mul_grade; have := w₁.2; omega
      have h2 : w₂.1.wells.length ≤ i := by have := w₂.1.two_mul_grade; have := w₂.2; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  have : Finite (ClosedEventSeqLe N K) := Finite.of_injective enc henc_inj
  exact Fintype.ofFinite (ClosedEventSeqLe N K)

end CountIdentities

end Papers.arxiv_2610_20006
