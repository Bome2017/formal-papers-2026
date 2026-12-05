module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, Masakiyo Miyazawa,
   Yutaka Sakuma, "Diffusion limit for the stationary distribution of a history-dependent
   two-level M/M/1 queue", arXiv:2601.02705, https://arxiv.org/abs/2601.02705. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# History-Dependent Two-Level M/M/1 Queue: State Space, Generator, and Balance Equations

This module formalizes the state space, partition, continuous-time transition rate matrix $Q$,
traffic parameters, auxiliary geometric-sum function $\phi$, and global balance equations of the
history-dependent two-level $M/M/1$ queue (`arXiv:2601.02705`).

## Main declarations

- `Papers.arxiv_2601_02705.BackgroundState`: two-element background phase $\{1, 2\}$.
- `Papers.arxiv_2601_02705.QueueState`: state space
  $S = (\{0, \dots, \ell_u\} \times \{1\}) \cup (\{\ell_d, \ell_d + 1, \dots\} \times \{2\})$.
- `Papers.arxiv_2601_02705.S11Set`, `Papers.arxiv_2601_02705.S21Set`,
  `Papers.arxiv_2601_02705.S12Set`, `Papers.arxiv_2601_02705.S22Set`: four-subset partition of
  the state space.
- `Papers.arxiv_2601_02705.rateMatrix`: conservative CTMC generator $Q$ on `QueueState`.
- `Papers.arxiv_2601_02705.hasSum_rateMatrix_right`: row-sum conservativity $\sum_y Q(x, y) = 0$.
- `Papers.arxiv_2601_02705.IsStationaryBalance`: global balance equation $\nu Q = 0$, bridged to
  the explicit balance equations via `balanceResidual`, `balanceResidual_def`, and interior
  evaluation lemmas `balanceResidual_mk1_interior`, `balanceResidual_mk2_interior`,
  `balanceResidual_of_notMem_boundarySet_one`, and `balanceResidual_of_notMem_boundarySet_two`.
- `Papers.arxiv_2601_02705.rho1`, `Papers.arxiv_2601_02705.rho2`,
  `Papers.arxiv_2601_02705.rho12`, `Papers.arxiv_2601_02705.phiAux`: traffic intensities and
  auxiliary partial geometric sum.
-/

@[expose] public section

namespace Papers.arxiv_2601_02705

open Finset

/-! ### State space and partitions -/

/-- Background phase taking values in $\{1, 2\}$, tracking whether the queue last exited level $1$
above $\ell_u$ or level $2$ below $\ell_d$. -/
inductive BackgroundState : Type
  | one
  | two
  deriving DecidableEq, Repr

instance : Fintype BackgroundState where
  elems := {.one, .two}
  complete x := by cases x <;> simp

instance : MeasurableSpace BackgroundState := ⊤

instance : MeasurableSingletonClass BackgroundState := ⟨fun _ ↦ trivial⟩

/-- Membership predicate defining the state space
$S = (\{0, \dots, \ell_u\} \times \{1\}) \cup (\{\ell_d, \ell_d + 1, \dots\} \times \{2\})$. -/
def inStateSpace (ℓd ℓu : ℕ) (p : ℕ × BackgroundState) : Prop :=
  (p.2 = .one ∧ p.1 ≤ ℓu) ∨ (p.2 = .two ∧ ℓd ≤ p.1)

/-- Unfolding lemma for `inStateSpace`. -/
lemma inStateSpace_def (ℓd ℓu : ℕ) (p : ℕ × BackgroundState) :
    inStateSpace ℓd ℓu p = ((p.2 = .one ∧ p.1 ≤ ℓu) ∨ (p.2 = .two ∧ ℓd ≤ p.1)) := rfl

/-- Evaluation of `inStateSpace` in background state `one`. -/
@[simp, grind =] lemma inStateSpace_one (ℓd ℓu ℓ : ℕ) :
    inStateSpace ℓd ℓu (ℓ, .one) ↔ ℓ ≤ ℓu := by
  simp [inStateSpace_def]

/-- Evaluation of `inStateSpace` in background state `two`. -/
@[simp, grind =] lemma inStateSpace_two (ℓd ℓu ℓ : ℕ) :
    inStateSpace ℓd ℓu (ℓ, .two) ↔ ℓd ≤ ℓ := by
  simp [inStateSpace_def]

/-- Joint state space $S = S_1 \cup S_2$ of $(L(t), B(t))$. -/
abbrev QueueState (ℓd ℓu : ℕ) : Type := { p : ℕ × BackgroundState // inStateSpace ℓd ℓu p }

instance (ℓd ℓu : ℕ) : MeasurableSpace (QueueState ℓd ℓu) := ⊤

instance (ℓd ℓu : ℕ) : MeasurableSingletonClass (QueueState ℓd ℓu) := ⟨fun _ ↦ trivial⟩

/-- Queue length coordinate $\ell$ of a joint state $(\ell, k) \in S$. -/
def QueueState.level {ℓd ℓu : ℕ} (x : QueueState ℓd ℓu) : ℕ := x.1.1

/-- Background phase coordinate $k \in \{1, 2\}$ of a joint state $(\ell, k) \in S$. -/
def QueueState.bg {ℓd ℓu : ℕ} (x : QueueState ℓd ℓu) : BackgroundState := x.1.2

/-- Evaluational lemma for `QueueState.level`. -/
@[simp, grind =] lemma QueueState.level_eq {ℓd ℓu : ℕ} (x : QueueState ℓd ℓu) :
    x.level = x.1.1 := rfl

/-- Evaluational lemma for `QueueState.bg`. -/
@[simp, grind =] lemma QueueState.bg_eq {ℓd ℓu : ℕ} (x : QueueState ℓd ℓu) :
    x.bg = x.1.2 := rfl

/-- Smart constructor for states $(\ell, 1) \in S_1$ with $\ell \le \ell_u$. -/
def QueueState.mk1 {ℓd ℓu : ℕ} (ℓ : ℕ) (h : ℓ ≤ ℓu) : QueueState ℓd ℓu :=
  ⟨(ℓ, .one), Or.inl ⟨rfl, h⟩⟩

/-- Smart constructor for states $(\ell, 2) \in S_2$ with $\ell_d \le \ell$. -/
def QueueState.mk2 {ℓd ℓu : ℕ} (ℓ : ℕ) (h : ℓd ≤ ℓ) : QueueState ℓd ℓu :=
  ⟨(ℓ, .two), Or.inr ⟨rfl, h⟩⟩

@[simp, grind =] lemma QueueState.mk1_level {ℓd ℓu : ℕ} (ℓ : ℕ) (h : ℓ ≤ ℓu) :
    (QueueState.mk1 (ℓd := ℓd) ℓ h).level = ℓ := rfl

@[simp, grind =] lemma QueueState.mk1_bg {ℓd ℓu : ℕ} (ℓ : ℕ) (h : ℓ ≤ ℓu) :
    (QueueState.mk1 (ℓd := ℓd) ℓ h).bg = .one := rfl

@[simp, grind =] lemma QueueState.mk2_level {ℓd ℓu : ℕ} (ℓ : ℕ) (h : ℓd ≤ ℓ) :
    (QueueState.mk2 (ℓu := ℓu) ℓ h).level = ℓ := rfl

@[simp, grind =] lemma QueueState.mk2_bg {ℓd ℓu : ℕ} (ℓ : ℕ) (h : ℓd ≤ ℓ) :
    (QueueState.mk2 (ℓu := ℓu) ℓ h).bg = .two := rfl

@[simp] lemma QueueState.mk1_val_fst {ℓd ℓu : ℕ} (ℓ : ℕ) (h : ℓ ≤ ℓu) :
    (QueueState.mk1 (ℓd := ℓd) ℓ h).1.1 = ℓ := rfl

@[simp] lemma QueueState.mk1_val_snd {ℓd ℓu : ℕ} (ℓ : ℕ) (h : ℓ ≤ ℓu) :
    (QueueState.mk1 (ℓd := ℓd) ℓ h).1.2 = .one := rfl

@[simp] lemma QueueState.mk2_val_fst {ℓd ℓu : ℕ} (ℓ : ℕ) (h : ℓd ≤ ℓ) :
    (QueueState.mk2 (ℓu := ℓu) ℓ h).1.1 = ℓ := rfl

@[simp] lemma QueueState.mk2_val_snd {ℓd ℓu : ℕ} (ℓ : ℕ) (h : ℓd ≤ ℓ) :
    (QueueState.mk2 (ℓu := ℓu) ℓ h).1.2 = .two := rfl

/-- Extensionality for `QueueState` in terms of `level` and `bg`. -/
@[ext] lemma QueueState.ext {ℓd ℓu : ℕ} {x y : QueueState ℓd ℓu}
    (hl : x.level = y.level) (hb : x.bg = y.bg) : x = y :=
  Subtype.ext (Prod.ext hl hb)

/-- Lower non-overlapping region $S_{1,1} = \{0, \dots, \ell_d - 1\} \times \{1\}$. -/
def S11Set (ℓd ℓu : ℕ) : Set (QueueState ℓd ℓu) :=
  { x | x.bg = .one ∧ x.level < ℓd }

/-- Upper overlapping region in phase $1$: $S_{2,1} = \{\ell_d, \dots, \ell_u\} \times \{1\}$. -/
def S21Set (ℓd ℓu : ℕ) : Set (QueueState ℓd ℓu) :=
  { x | x.bg = .one ∧ ℓd ≤ x.level }

/-- Lower overlapping region in phase $2$: $S_{1,2} = \{\ell_d, \dots, \ell_u\} \times \{2\}$. -/
def S12Set (ℓd ℓu : ℕ) : Set (QueueState ℓd ℓu) :=
  { x | x.bg = .two ∧ x.level ≤ ℓu }

/-- Tail region in phase $2$: $S_{2,2} = \{\ell_u + 1, \ell_u + 2, \dots\} \times \{2\}$. -/
def S22Set (ℓd ℓu : ℕ) : Set (QueueState ℓd ℓu) :=
  { x | x.bg = .two ∧ ℓu < x.level }

@[simp, grind =] lemma mem_S11Set {ℓd ℓu : ℕ} {x : QueueState ℓd ℓu} :
    x ∈ S11Set ℓd ℓu ↔ x.bg = .one ∧ x.level < ℓd := Iff.rfl

@[simp, grind =] lemma mem_S21Set {ℓd ℓu : ℕ} {x : QueueState ℓd ℓu} :
    x ∈ S21Set ℓd ℓu ↔ x.bg = .one ∧ ℓd ≤ x.level := Iff.rfl

@[simp, grind =] lemma mem_S12Set {ℓd ℓu : ℕ} {x : QueueState ℓd ℓu} :
    x ∈ S12Set ℓd ℓu ↔ x.bg = .two ∧ x.level ≤ ℓu := Iff.rfl

@[simp, grind =] lemma mem_S22Set {ℓd ℓu : ℕ} {x : QueueState ℓd ℓu} :
    x ∈ S22Set ℓd ℓu ↔ x.bg = .two ∧ ℓu < x.level := Iff.rfl

/-- `S11Set` and `S21Set` are disjoint. -/
lemma disjoint_S11Set_S21Set (ℓd ℓu : ℕ) : Disjoint (S11Set ℓd ℓu) (S21Set ℓd ℓu) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rw [mem_S11Set] at hx1; rw [mem_S21Set] at hx2; omega

/-- `S11Set` and `S12Set` are disjoint. -/
lemma disjoint_S11Set_S12Set (ℓd ℓu : ℕ) : Disjoint (S11Set ℓd ℓu) (S12Set ℓd ℓu) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rw [mem_S11Set] at hx1; rw [mem_S12Set] at hx2; cases hx1.1.symm.trans hx2.1

/-- `S11Set` and `S22Set` are disjoint. -/
lemma disjoint_S11Set_S22Set (ℓd ℓu : ℕ) : Disjoint (S11Set ℓd ℓu) (S22Set ℓd ℓu) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rw [mem_S11Set] at hx1; rw [mem_S22Set] at hx2; cases hx1.1.symm.trans hx2.1

/-- `S21Set` and `S12Set` are disjoint. -/
lemma disjoint_S21Set_S12Set (ℓd ℓu : ℕ) : Disjoint (S21Set ℓd ℓu) (S12Set ℓd ℓu) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rw [mem_S21Set] at hx1; rw [mem_S12Set] at hx2; cases hx1.1.symm.trans hx2.1

/-- `S21Set` and `S22Set` are disjoint. -/
lemma disjoint_S21Set_S22Set (ℓd ℓu : ℕ) : Disjoint (S21Set ℓd ℓu) (S22Set ℓd ℓu) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rw [mem_S21Set] at hx1; rw [mem_S22Set] at hx2; cases hx1.1.symm.trans hx2.1

/-- `S12Set` and `S22Set` are disjoint. -/
lemma disjoint_S12Set_S22Set (ℓd ℓu : ℕ) : Disjoint (S12Set ℓd ℓu) (S22Set ℓd ℓu) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rw [mem_S12Set] at hx1; rw [mem_S22Set] at hx2; omega

/-- The four subsets $S_{1,1}, S_{2,1}, S_{1,2}, S_{2,2}$ cover `QueueState ℓd ℓu`. -/
lemma s11_union_s21_union_s12_union_s22 (ℓd ℓu : ℕ) :
    S11Set ℓd ℓu ∪ S21Set ℓd ℓu ∪ S12Set ℓd ℓu ∪ S22Set ℓd ℓu = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_S11Set, mem_S21Set, mem_S12Set, mem_S22Set, Set.mem_univ,
    iff_true]
  rcases hbg : x.bg with _ | _
  · by_cases h : x.level < ℓd
    · exact Or.inl (Or.inl (Or.inl ⟨rfl, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨rfl, le_of_not_gt h⟩))
  · by_cases h : x.level ≤ ℓu
    · exact Or.inl (Or.inr ⟨rfl, h⟩)
    · exact Or.inr ⟨rfl, lt_of_not_ge h⟩

/-- Boundary subset $\partial S = \{(0, 1), (\ell_d - 1, 1), (\ell_d, 2), (\ell_u, 1),
(\ell_u + 1, 2)\}$. -/
def boundarySet (ℓd ℓu : ℕ) : Set (QueueState ℓd ℓu) :=
  { x | (x.bg = .one ∧ (x.level = 0 ∨ x.level = ℓd - 1 ∨ x.level = ℓu)) ∨
        (x.bg = .two ∧ (x.level = ℓd ∨ x.level = ℓu + 1)) }

@[simp, grind =] lemma mem_boundarySet {ℓd ℓu : ℕ} {x : QueueState ℓd ℓu} :
    x ∈ boundarySet ℓd ℓu ↔
      (x.bg = .one ∧ (x.level = 0 ∨ x.level = ℓd - 1 ∨ x.level = ℓu)) ∨
      (x.bg = .two ∧ (x.level = ℓd ∨ x.level = ℓu + 1)) := Iff.rfl

/-! ### Transition rate matrix $Q$ and conservativity -/

/-- Off-diagonal transition rates $q_{(\ell, k), (\ell', k')}$ of the history-dependent
two-level $M/M/1$ queue. -/
def offDiagRate (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) (x y : QueueState ℓd ℓu) : ℝ :=
  if x.bg = .one ∧ y.bg = .one ∧ y.level = x.level + 1 then lam1
  else if x.bg = .one ∧ y.bg = .one ∧ x.level = y.level + 1 then mu1
  else if x.bg = .two ∧ y.bg = .two ∧ y.level = x.level + 1 then lam2
  else if x.bg = .two ∧ y.bg = .two ∧ x.level = y.level + 1 then mu2
  else if x.bg = .one ∧ y.bg = .two ∧ x.level = ℓu ∧ y.level = ℓu + 1 then lam1
  else if x.bg = .two ∧ y.bg = .one ∧ x.level = ℓd ∧ x.level = y.level + 1 then mu2
  else 0

/-- Total outgoing jump rate out of state $x \in S$. -/
def outgoingRate (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) (x : QueueState ℓd ℓu) : ℝ :=
  match x.bg with
  | .one => if x.level = 0 then lam1 else lam1 + mu1
  | .two => lam2 + mu2

/-- Transition rate matrix $Q$ on `QueueState ℓd ℓu`, with diagonal entries set to the negative
total outgoing rate. -/
def rateMatrix (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) (x y : QueueState ℓd ℓu) : ℝ :=
  if x = y then -outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 x
  else offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 x y

lemma offDiagRate_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) (x y : QueueState ℓd ℓu) :
    offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 x y =
      if x.bg = .one ∧ y.bg = .one ∧ y.level = x.level + 1 then lam1
      else if x.bg = .one ∧ y.bg = .one ∧ x.level = y.level + 1 then mu1
      else if x.bg = .two ∧ y.bg = .two ∧ y.level = x.level + 1 then lam2
      else if x.bg = .two ∧ y.bg = .two ∧ x.level = y.level + 1 then mu2
      else if x.bg = .one ∧ y.bg = .two ∧ x.level = ℓu ∧ y.level = ℓu + 1 then lam1
      else if x.bg = .two ∧ y.bg = .one ∧ x.level = ℓd ∧ x.level = y.level + 1 then mu2
      else 0 := rfl

lemma outgoingRate_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) (x : QueueState ℓd ℓu) :
    outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 x =
      match x.bg with
      | .one => if x.level = 0 then lam1 else lam1 + mu1
      | .two => lam2 + mu2 := rfl

lemma rateMatrix_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) (x y : QueueState ℓd ℓu) :
    rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 x y =
      if x = y then -outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 x
      else offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 x y := rfl

@[simp, grind =] lemma outgoingRate_mk1 {ℓd ℓu : ℕ} (lam1 lam2 mu1 mu2 : ℝ) (ℓ : ℕ) (h : ℓ ≤ ℓu) :
    outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 ℓ h) =
      if ℓ = 0 then lam1 else lam1 + mu1 := rfl

@[simp, grind =] lemma outgoingRate_mk2 {ℓd ℓu : ℕ} (lam1 lam2 mu1 mu2 : ℝ) (ℓ : ℕ) (h : ℓd ≤ ℓ) :
    outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 ℓ h) = lam2 + mu2 := rfl

@[simp, grind =] lemma offDiagRate_mk1_mk1 {ℓd ℓu : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (m ℓ : ℕ) (hm : m ≤ ℓu) (hℓ : ℓ ≤ ℓu) :
    offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 m hm) (QueueState.mk1 ℓ hℓ) =
      if ℓ = m + 1 then lam1 else if m = ℓ + 1 then mu1 else 0 := by
  simp only [offDiagRate_def, QueueState.mk1_bg, QueueState.mk1_level]
  have h12 : ¬ (BackgroundState.one = BackgroundState.two) := by decide
  simp only [h12, false_and, true_and, ↓reduceIte]

@[simp, grind =] lemma offDiagRate_mk1_mk2 {ℓd ℓu : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (m ℓ : ℕ) (hm : m ≤ ℓu) (hℓ : ℓd ≤ ℓ) :
    offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 m hm) (QueueState.mk2 ℓ hℓ) =
      if m = ℓu ∧ ℓ = ℓu + 1 then lam1 else 0 := by
  simp only [offDiagRate_def, QueueState.mk1_bg, QueueState.mk1_level, QueueState.mk2_bg,
    QueueState.mk2_level]
  have h12 : ¬ (BackgroundState.one = BackgroundState.two) := by decide
  have h21 : ¬ (BackgroundState.two = BackgroundState.one) := by decide
  simp only [h12, h21, false_and, and_false, true_and, ↓reduceIte]

@[simp, grind =] lemma offDiagRate_mk2_mk1 {ℓd ℓu : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (m ℓ : ℕ) (hm : ℓd ≤ m) (hℓ : ℓ ≤ ℓu) :
    offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 m hm) (QueueState.mk1 ℓ hℓ) =
      if m = ℓd ∧ m = ℓ + 1 then mu2 else 0 := by
  simp only [offDiagRate_def, QueueState.mk2_bg, QueueState.mk2_level, QueueState.mk1_bg,
    QueueState.mk1_level]
  have h12 : ¬ (BackgroundState.one = BackgroundState.two) := by decide
  have h21 : ¬ (BackgroundState.two = BackgroundState.one) := by decide
  simp only [h12, h21, false_and, and_false, true_and, ↓reduceIte]

@[simp, grind =] lemma offDiagRate_mk2_mk2 {ℓd ℓu : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (m ℓ : ℕ) (hm : ℓd ≤ m) (hℓ : ℓd ≤ ℓ) :
    offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 m hm) (QueueState.mk2 ℓ hℓ) =
      if ℓ = m + 1 then lam2 else if m = ℓ + 1 then mu2 else 0 := by
  simp only [offDiagRate_def, QueueState.mk2_bg, QueueState.mk2_level]
  have h21 : ¬ (BackgroundState.two = BackgroundState.one) := by decide
  simp only [h21, false_and, and_false, true_and, ↓reduceIte]

@[simp, grind =] lemma offDiagRate_self (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ)
    (x : QueueState ℓd ℓu) :
    offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 x x = 0 := by
  simp only [offDiagRate_def, Nat.ne_of_lt (Nat.lt_succ_self _), and_false, ↓reduceIte]
  rcases h : x.bg <;> simp

@[simp, grind =] lemma rateMatrix_self (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ)
    (x : QueueState ℓd ℓu) :
    rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 x x = -outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 x := by
  simp [rateMatrix_def]

@[grind =] lemma rateMatrix_of_ne (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) {x y : QueueState ℓd ℓu}
    (hxy : x ≠ y) :
    rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 x y = offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 x y := by
  simp [rateMatrix_def, hxy]

/-- Every off-diagonal entry of `rateMatrix` is nonnegative when the transition rates are
nonnegative. -/
theorem rateMatrix_nonneg_of_ne {ℓd ℓu : ℕ} {lam1 lam2 mu1 mu2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hmu1 : 0 ≤ mu1) (hmu2 : 0 ≤ mu2)
    {x y : QueueState ℓd ℓu} (hxy : x ≠ y) :
    0 ≤ rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 x y := by
  rw [rateMatrix_of_ne ℓd ℓu lam1 lam2 mu1 mu2 hxy, offDiagRate_def]
  split_ifs <;> first | assumption | exact le_rfl

private lemma hasSum_of_support_subset_pair {α : Type*} (f : α → ℝ) {a b : α}
    (hab : a ≠ b) (hz : ∀ z, z ≠ a → z ≠ b → f z = 0) :
    HasSum f (f a + f b) := by
  classical
  have hs := hasSum_sum_of_ne_finset_zero (L := .unconditional α) (s := {a, b}) fun z hz' ↦
    hz z (fun h ↦ hz' (by simp [h])) (fun h ↦ hz' (by simp [h]))
  rwa [sum_pair hab] at hs

private lemma hasSum_of_support_subset_triple {α : Type*} (f : α → ℝ) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hz : ∀ z, z ≠ a → z ≠ b → z ≠ c → f z = 0) :
    HasSum f (f a + f b + f c) := by
  classical
  have hs := hasSum_sum_of_ne_finset_zero (L := .unconditional α) (s := {a, b, c}) fun z hz' ↦
    hz z (fun h ↦ hz' (by simp [h])) (fun h ↦ hz' (by simp [h])) (fun h ↦ hz' (by simp [h]))
  rwa [sum_insert (by simp [hab, hac]), sum_pair hbc, ← add_assoc] at hs

/-- Conservativity of `rateMatrix`: every row sums unconditionally to $0$ whenever
$0 < \ell_d < \ell_u$. -/
theorem hasSum_rateMatrix_right {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    (lam1 lam2 mu1 mu2 : ℝ) (x : QueueState ℓd ℓu) :
    HasSum (rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 x) 0 := by
  rcases x with ⟨⟨ℓ, bg⟩, hx⟩
  rcases bg with _ | _
  · have hx_le : ℓ ≤ ℓu := (inStateSpace_one ℓd ℓu ℓ).mp hx
    let xself : QueueState ℓd ℓu := ⟨(ℓ, .one), hx⟩
    by_cases h0 : ℓ = 0
    · subst h0
      let y1 : QueueState ℓd ℓu := QueueState.mk1 1 (by omega)
      have hne : xself ≠ y1 := by
        intro h; have := congrArg QueueState.level h
        simp [QueueState.level, xself, y1] at this
      have hs := hasSum_of_support_subset_pair
        (rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 xself) hne fun z hz1 hz2 ↦ by
        rw [rateMatrix_of_ne _ _ _ _ _ _ (Ne.symm hz1), offDiagRate_def]
        rcases z with ⟨⟨m, bgz⟩, hxz⟩
        rcases bgz with _ | _
        · have hm : m ≠ 1 := fun hm1 ↦ hz2 (QueueState.ext hm1 rfl)
          simp [QueueState.level, QueueState.bg, xself, hm]
        · have hm_ge : ℓd ≤ m := (inStateSpace_two ℓd ℓu m).mp hxz
          simp [QueueState.level, QueueState.bg, xself, show (0 : ℕ) ≠ ℓu by omega]
      have hself : rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 xself xself = -lam1 := by
        simp [outgoingRate_def, QueueState.bg, QueueState.level, xself]
      have hy1 : rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 xself y1 = lam1 := by
        rw [rateMatrix_of_ne _ _ _ _ _ _ hne, offDiagRate_def]
        simp [QueueState.level, QueueState.bg, xself, y1]
      rwa [hself, hy1, neg_add_cancel] at hs
    · have hpos : 0 < ℓ := Nat.pos_of_ne_zero h0
      let ydown : QueueState ℓd ℓu := QueueState.mk1 (ℓ - 1) (by omega)
      let yup : QueueState ℓd ℓu :=
        if hlt : ℓ < ℓu then QueueState.mk1 (ℓ + 1) hlt else QueueState.mk2 (ℓu + 1) (by omega)
      have h12 : xself ≠ ydown := by
        intro h; have := congrArg QueueState.level h
        simp only [QueueState.level, QueueState.mk1_val_fst, xself, ydown] at this; omega
      have h13 : xself ≠ yup := by
        intro h
        by_cases hlt : ℓ < ℓu
        · have := congrArg QueueState.level h
          simp only [yup, hlt, ↓reduceDIte, QueueState.level, QueueState.mk1_val_fst, xself] at this
          omega
        · have := congrArg QueueState.bg h
          simp only [yup, hlt, ↓reduceDIte, QueueState.bg, QueueState.mk2_val_snd, xself] at this
          cases this
      have h23 : ydown ≠ yup := by
        intro h
        by_cases hlt : ℓ < ℓu
        · have := congrArg QueueState.level h
          simp only [yup, hlt, ↓reduceDIte, QueueState.level, QueueState.mk1_val_fst,
            ydown] at this
          omega
        · have := congrArg QueueState.bg h
          simp only [yup, hlt, ↓reduceDIte, QueueState.bg, QueueState.mk1_val_snd,
            QueueState.mk2_val_snd, ydown] at this
          cases this
      have hs := hasSum_of_support_subset_triple
        (rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 xself) h12 h13 h23 fun z hz1 hz2 hz3 ↦ by
        rw [rateMatrix_of_ne _ _ _ _ _ _ (Ne.symm hz1), offDiagRate_def]
        rcases z with ⟨⟨m, bgz⟩, hxz⟩
        rcases bgz with _ | _
        · have hm_le : m ≤ ℓu := (inStateSpace_one ℓd ℓu m).mp hxz
          have hm_up : m ≠ ℓ + 1 := fun hm ↦ by
            by_cases hlt : ℓ < ℓu
            · exact hz3 (QueueState.ext (by simp [yup, hlt, hm]) (by simp [yup, hlt]))
            · omega
          have hm_dn : ℓ ≠ m + 1 := fun hm ↦
            hz2 (QueueState.ext (by simp [ydown]; omega) (by simp [ydown]))
          simp [QueueState.level, QueueState.bg, xself, hm_up, hm_dn]
        · have hnot : ¬ (ℓ = ℓu ∧ m = ℓu + 1) := fun ⟨hlu, hm⟩ ↦ by
            have hlt : ¬ (ℓ < ℓu) := by omega
            exact hz3 (QueueState.ext (by simp [yup, hlt, hm]) (by simp [yup, hlt]))
          simp [QueueState.level, QueueState.bg, xself, hnot]
      have hself : rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 xself xself = -(lam1 + mu1) := by
        simp [outgoingRate_def, QueueState.bg, QueueState.level, xself, h0]
      have hydown : rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 xself ydown = mu1 := by
        rw [rateMatrix_of_ne _ _ _ _ _ _ h12]
        change offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 ℓ hx_le)
          (QueueState.mk1 (ℓ - 1) (by omega)) = mu1
        rw [offDiagRate_mk1_mk1, ite_eq_right (by omega), ite_eq_left (by omega)]
      have hyup : rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 xself yup = lam1 := by
        rw [rateMatrix_of_ne _ _ _ _ _ _ h13]
        by_cases hlt : ℓ < ℓu
        · have hy_eq : yup = QueueState.mk1 (ℓ + 1) hlt := by simp [yup, hlt]
          change offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 ℓ hx_le) yup = lam1
          rw [hy_eq, offDiagRate_mk1_mk1, ite_eq_left rfl]
        · have hlu : ℓ = ℓu := by omega
          have hy_eq : yup = QueueState.mk2 (ℓu + 1) (by omega) := by simp [yup, hlt]
          change offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 ℓ hx_le) yup = lam1
          rw [hy_eq, offDiagRate_mk1_mk2, ite_eq_left ⟨hlu, rfl⟩]
      rwa [hself, hydown, hyup, show -(lam1 + mu1) + mu1 + lam1 = 0 by ring] at hs
  · have hx_ge : ℓd ≤ ℓ := (inStateSpace_two ℓd ℓu ℓ).mp hx
    let xself : QueueState ℓd ℓu := ⟨(ℓ, .two), hx⟩
    let yup : QueueState ℓd ℓu := QueueState.mk2 (ℓ + 1) (by omega)
    let ydown : QueueState ℓd ℓu :=
      if hgt : ℓd < ℓ then QueueState.mk2 (ℓ - 1) (by omega)
      else QueueState.mk1 (ℓd - 1) (by omega)
    have h12 : xself ≠ yup := by
      intro h; have := congrArg QueueState.level h
      simp only [QueueState.level, QueueState.mk2_val_fst, xself, yup] at this; omega
    have h13 : xself ≠ ydown := by
      intro h
      by_cases hgt : ℓd < ℓ
      · have := congrArg QueueState.level h
        simp only [ydown, hgt, ↓reduceDIte, QueueState.level, QueueState.mk2_val_fst, xself] at this
        omega
      · have := congrArg QueueState.bg h
        simp only [ydown, hgt, ↓reduceDIte, QueueState.bg, QueueState.mk1_val_snd, xself] at this
        cases this
    have h23 : yup ≠ ydown := by
      intro h
      by_cases hgt : ℓd < ℓ
      · have := congrArg QueueState.level h
        simp only [ydown, hgt, ↓reduceDIte, QueueState.level, QueueState.mk2_val_fst, yup] at this
        omega
      · have := congrArg QueueState.bg h
        simp only [ydown, hgt, ↓reduceDIte, QueueState.bg, QueueState.mk1_val_snd,
          QueueState.mk2_val_snd, yup] at this
        cases this
    have hs := hasSum_of_support_subset_triple
      (rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 xself) h12 h13 h23 fun z hz1 hz2 hz3 ↦ by
      rw [rateMatrix_of_ne _ _ _ _ _ _ (Ne.symm hz1), offDiagRate_def]
      rcases z with ⟨⟨m, bgz⟩, hxz⟩
      rcases bgz with _ | _
      · have hnot : ¬ (ℓ = ℓd ∧ ℓ = m + 1) := fun ⟨hld, hm⟩ ↦ by
          have hgt : ¬ (ℓd < ℓ) := by omega
          exact hz3 (QueueState.ext (by simp [ydown, hgt]; omega) (by simp [ydown, hgt]))
        simp [QueueState.level, QueueState.bg, xself, hnot]
      · have hm_ge : ℓd ≤ m := (inStateSpace_two ℓd ℓu m).mp hxz
        have hm_up : m ≠ ℓ + 1 := fun hm ↦
          hz2 (QueueState.ext (by simp [yup, hm]) (by simp [yup]))
        have hm_dn : ℓ ≠ m + 1 := fun hm ↦ by
          by_cases hgt : ℓd < ℓ
          · exact hz3 (QueueState.ext (by simp [ydown, hgt]; omega) (by simp [ydown, hgt]))
          · omega
        simp [QueueState.level, QueueState.bg, xself, hm_up, hm_dn]
    have hself : rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 xself xself = -(lam2 + mu2) := by
      simp [outgoingRate_def, QueueState.bg, xself]
    have hyup : rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 xself yup = lam2 := by
      rw [rateMatrix_of_ne _ _ _ _ _ _ h12]
      change offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 ℓ hx_ge)
        (QueueState.mk2 (ℓ + 1) (by omega)) = lam2
      rw [offDiagRate_mk2_mk2, ite_eq_left rfl]
    have hydown : rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 xself ydown = mu2 := by
      rw [rateMatrix_of_ne _ _ _ _ _ _ h13]
      change offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 ℓ hx_ge) ydown = mu2
      by_cases hgt : ℓd < ℓ
      · have hy_eq : ydown = QueueState.mk2 (ℓ - 1) (by omega) := by simp [ydown, hgt]
        rw [hy_eq, offDiagRate_mk2_mk2, ite_eq_right (by omega), ite_eq_left (by omega)]
      · have hld : ℓ = ℓd := by omega
        have hy_eq : ydown = QueueState.mk1 (ℓd - 1) (by omega) := by simp [ydown, hgt]
        rw [hy_eq, offDiagRate_mk2_mk1, ite_eq_left ⟨hld, by omega⟩]
    rwa [hself, hyup, hydown, show -(lam2 + mu2) + lam2 + mu2 = 0 by ring] at hs

/-! ### Global balance residual and balance equations -/

/-- Incoming flux minus outgoing flux $(\nu Q)(y)$ at state $y \in S$ for any measure/weight
function $\nu : S \to \mathbb{R}$. -/
def balanceResidual (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ)
    (y : QueueState ℓd ℓu) : ℝ :=
  if hbg : y.bg = .one then
      (if h : 0 < y.level then lam1 * ν (QueueState.mk1 (y.level - 1) (by
        rcases y.2 with ⟨_, h1⟩ | ⟨h2, _⟩
        · exact Nat.le_trans (Nat.sub_le _ _) h1
        · exact absurd (hbg.symm.trans h2) (by decide))) else 0) +
      (if h : y.level < ℓu then mu1 * ν (QueueState.mk1 (y.level + 1) h) else 0) +
      (if h : y.level + 1 = ℓd then mu2 * ν (QueueState.mk2 ℓd le_rfl) else 0) -
      outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 y * ν y
  else
      (if h : ℓd < y.level then lam2 * ν (QueueState.mk2 (y.level - 1) (by omega)) else 0) +
      mu2 * ν (QueueState.mk2 (y.level + 1) (by
        rcases y.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hbg
        · exact Nat.le_trans h2 (Nat.le_succ _))) +
      (if h : y.level = ℓu + 1 then lam1 * ν (QueueState.mk1 ℓu le_rfl) else 0) -
      outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 y * ν y

/-- Unfolding lemma for `balanceResidual`. -/
lemma balanceResidual_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ)
    (y : QueueState ℓd ℓu) :
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν y =
      if hbg : y.bg = .one then
          (if _h : 0 < y.level then lam1 * ν (QueueState.mk1 (y.level - 1) (by
            rcases y.2 with ⟨_, h1⟩ | ⟨h2, _⟩
            · exact Nat.le_trans (Nat.sub_le _ _) h1
            · exact absurd (hbg.symm.trans h2) (by decide))) else 0) +
          (if h : y.level < ℓu then mu1 * ν (QueueState.mk1 (y.level + 1) h) else 0) +
          (if _h : y.level + 1 = ℓd then mu2 * ν (QueueState.mk2 ℓd le_rfl) else 0) -
          outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 y * ν y
      else
          (if h : ℓd < y.level then lam2 * ν (QueueState.mk2 (y.level - 1) (by omega)) else 0) +
          mu2 * ν (QueueState.mk2 (y.level + 1) (by
            rcases y.2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 hbg
            · exact Nat.le_trans h2 (Nat.le_succ _))) +
          (if _h : y.level = ℓu + 1 then lam1 * ν (QueueState.mk1 ℓu le_rfl) else 0) -
          outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 y * ν y := rfl

private lemma hasSum_ite_single {α : Type*} [DecidableEq α] (P : Prop) [Decidable P]
    (a : P → α) (v : P → ℝ) :
    HasSum (fun x : α ↦ if h : P then if x = a h then v h else 0 else 0)
      (if h : P then v h else 0) := by
  by_cases h : P
  · simpa [h] using hasSum_ite_eq (a h) (v h)
  · simp [h, hasSum_zero]

private lemma dite_ite_eq_zero_of_ne {α : Type*} [DecidableEq α] {P : Prop} [Decidable P]
    (a : P → α) (v : P → ℝ) {x : α} (hne : ∀ h : P, x ≠ a h) :
    (if h : P then if x = a h then v h else 0 else 0) = 0 := by
  by_cases h : P
  · rw [dite_eq_left h, ite_eq_right (hne h)]
  · rw [dite_eq_right h]

private lemma dite_ite_eq_self {α : Type*} [DecidableEq α] {P : Prop} [Decidable P]
    (a : P → α) (v : P → ℝ) {x : α} (hp : P) (hx : x = a hp) :
    (if h : P then if x = a h then v h else 0 else 0) = v hp := by
  rw [dite_eq_left hp, ite_eq_left hx]

/-- Explicit column-sum identity $\sum_x \nu(x) Q(x, y) = \mathrm{balanceResidual}(\nu, y)$ for
every state $y \in S$. -/
theorem hasSum_mul_rateMatrix {ℓd ℓu : ℕ}
    (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ) (y : QueueState ℓd ℓu) :
    HasSum (fun x : QueueState ℓd ℓu ↦ ν x * rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 x y)
      (balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν y) := by
  classical
  rcases y with ⟨⟨ℓ, bg⟩, hy⟩
  rcases bg with _ | _
  · have hy_le : ℓ ≤ ℓu := (inStateSpace_one ℓd ℓu ℓ).mp hy
    let yself : QueueState ℓd ℓu := QueueState.mk1 ℓ hy_le
    have h0 : HasSum (fun x ↦ if x = yself then -(outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 yself *
        ν yself) else 0) (-(outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 yself * ν yself)) :=
      hasSum_ite_eq yself _
    have h1 : HasSum (fun x : QueueState ℓd ℓu ↦ if h : 0 < ℓ then
        if x = QueueState.mk1 (ℓ - 1) (Nat.le_trans (Nat.sub_le _ _) hy_le) then
          lam1 * ν (QueueState.mk1 (ℓ - 1) (Nat.le_trans (Nat.sub_le _ _) hy_le)) else 0 else 0)
        (if h : 0 < ℓ then
          lam1 * ν (QueueState.mk1 (ℓ - 1) (Nat.le_trans (Nat.sub_le _ _) hy_le)) else 0) :=
      hasSum_ite_single (0 < ℓ)
        (fun _ ↦ QueueState.mk1 (ℓ - 1) (Nat.le_trans (Nat.sub_le _ _) hy_le)) _
    have h2 : HasSum (fun x : QueueState ℓd ℓu ↦ if h : ℓ < ℓu then
        if x = QueueState.mk1 (ℓ + 1) h then mu1 * ν (QueueState.mk1 (ℓ + 1) h) else 0 else 0)
        (if h : ℓ < ℓu then mu1 * ν (QueueState.mk1 (ℓ + 1) h) else 0) :=
      hasSum_ite_single (ℓ < ℓu) (fun h ↦ QueueState.mk1 (ℓ + 1) h) _
    have h3 : HasSum (fun x : QueueState ℓd ℓu ↦ if h : ℓ + 1 = ℓd then
        if x = QueueState.mk2 ℓd le_rfl then mu2 * ν (QueueState.mk2 ℓd le_rfl) else 0 else 0)
        (if h : ℓ + 1 = ℓd then mu2 * ν (QueueState.mk2 ℓd le_rfl) else 0) :=
      hasSum_ite_single (ℓ + 1 = ℓd) (fun _ ↦ QueueState.mk2 ℓd le_rfl) _
    have hsum := ((h1.add h2).add h3).add h0
    have hres : (if h : 0 < ℓ then
          lam1 * ν (QueueState.mk1 (ℓ - 1) (Nat.le_trans (Nat.sub_le _ _) hy_le)) else 0) +
        (if h : ℓ < ℓu then mu1 * ν (QueueState.mk1 (ℓ + 1) h) else 0) +
        (if h : ℓ + 1 = ℓd then mu2 * ν (QueueState.mk2 ℓd le_rfl) else 0) +
        -(outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 yself * ν yself) =
        balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν yself := by
      have hbg : (QueueState.mk1 (ℓd := ℓd) ℓ hy_le).bg = .one := rfl
      dsimp only [balanceResidual, yself]
      rw [dite_eq_left_of_eq_true (eq_true hbg), ← sub_eq_add_neg]
      rfl
    rw [hres] at hsum
    change HasSum (fun x : QueueState ℓd ℓu ↦ ν x * rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 x yself)
      (balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν yself)
    refine hsum.congr_fun fun x ↦ ?_
    by_cases hxy : x = yself
    · subst hxy
      have hn1 : ∀ h : 0 < ℓ, yself ≠ QueueState.mk1 (ℓ - 1)
          (Nat.le_trans (Nat.sub_le _ _) hy_le) := fun h heq ↦ by
        have := congrArg QueueState.level heq; simp [yself] at this; omega
      have hn2 : ∀ h : ℓ < ℓu, yself ≠ QueueState.mk1 (ℓ + 1) h := fun h heq ↦ by
        have := congrArg QueueState.level heq; simp [yself] at this
      have hn3 : ∀ h : ℓ + 1 = ℓd, yself ≠ QueueState.mk2 ℓd le_rfl := fun h heq ↦ by
        have := congrArg QueueState.bg heq; simp [yself] at this
      rw [dite_ite_eq_zero_of_ne _ _ hn1, dite_ite_eq_zero_of_ne _ _ hn2,
        dite_ite_eq_zero_of_ne _ _ hn3, ite_eq_left rfl, rateMatrix_self]
      ring
    · rw [rateMatrix_of_ne _ _ _ _ _ _ hxy]
      have h0_val : (if x = yself then -(outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 yself * ν yself)
          else 0) = 0 := ite_eq_right hxy
      rcases x with ⟨⟨m, bgx⟩, hx⟩
      rcases bgx with _ | _
      · have hx_le : m ≤ ℓu := (inStateSpace_one ℓd ℓu m).mp hx
        let xpt : QueueState ℓd ℓu := QueueState.mk1 m hx_le
        have hx_eq : (⟨(m, BackgroundState.one), hx⟩ : QueueState ℓd ℓu) = xpt := rfl
        rw [hx_eq] at hxy h0_val ⊢
        change ν xpt * offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 xpt yself = _
        have hxne3 : ∀ h : ℓ + 1 = ℓd, xpt ≠ QueueState.mk2 ℓd le_rfl := fun _ heq ↦ by
          have := congrArg QueueState.bg heq; simp [xpt] at this
        rw [offDiagRate_mk1_mk1, h0_val, dite_ite_eq_zero_of_ne _ _ hxne3]
        by_cases hm1 : ℓ = m + 1
        · have hpos : 0 < ℓ := by omega
          have heq1 : xpt = QueueState.mk1 (ℓ - 1) (Nat.le_trans (Nat.sub_le _ _) hy_le) :=
            QueueState.ext (by simp [xpt]; omega) rfl
          have hxne2 : ∀ h : ℓ < ℓu, xpt ≠ QueueState.mk1 (ℓ + 1) h := fun _ heq ↦ by
            have := congrArg QueueState.level heq; simp [xpt] at this; omega
          rw [dite_ite_eq_self _ _ hpos heq1, dite_ite_eq_zero_of_ne _ _ hxne2,
            ite_eq_left hm1, ← heq1]
          ring
        · by_cases hm2 : m = ℓ + 1
          · have hlt : ℓ < ℓu := by omega
            have heq2 : xpt = QueueState.mk1 (ℓ + 1) hlt := QueueState.ext hm2 rfl
            have hxne1 : ∀ h : 0 < ℓ, xpt ≠ QueueState.mk1 (ℓ - 1)
                (Nat.le_trans (Nat.sub_le _ _) hy_le) := fun _ heq ↦ by
              have := congrArg QueueState.level heq; simp [xpt] at this; omega
            rw [dite_ite_eq_zero_of_ne _ _ hxne1, dite_ite_eq_self _ _ hlt heq2,
              ite_eq_right hm1, ite_eq_left hm2, ← heq2]
            ring
          · have hxne1 : ∀ h : 0 < ℓ, xpt ≠ QueueState.mk1 (ℓ - 1)
                (Nat.le_trans (Nat.sub_le _ _) hy_le) := fun _ heq ↦
              hm1 (by have := congrArg QueueState.level heq; simp [xpt] at this; omega)
            have hxne2 : ∀ h : ℓ < ℓu, xpt ≠ QueueState.mk1 (ℓ + 1) h := fun _ heq ↦ by
              have hlev := congrArg QueueState.level heq
              simp only [xpt, QueueState.mk1_level] at hlev
              exact hm2 hlev
            rw [dite_ite_eq_zero_of_ne _ _ hxne1, dite_ite_eq_zero_of_ne _ _ hxne2,
              ite_eq_right hm1, ite_eq_right hm2]
            ring
      · have hx_ge : ℓd ≤ m := (inStateSpace_two ℓd ℓu m).mp hx
        let xpt : QueueState ℓd ℓu := QueueState.mk2 m hx_ge
        have hx_eq : (⟨(m, BackgroundState.two), hx⟩ : QueueState ℓd ℓu) = xpt := rfl
        rw [hx_eq] at hxy h0_val ⊢
        change ν xpt * offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 xpt yself = _
        have hxne1 : ∀ h : 0 < ℓ, xpt ≠ QueueState.mk1 (ℓ - 1)
            (Nat.le_trans (Nat.sub_le _ _) hy_le) := fun _ heq ↦ by
          have := congrArg QueueState.bg heq; simp [xpt] at this
        have hxne2 : ∀ h : ℓ < ℓu, xpt ≠ QueueState.mk1 (ℓ + 1) h := fun _ heq ↦ by
          have := congrArg QueueState.bg heq; simp [xpt] at this
        rw [offDiagRate_mk2_mk1, h0_val, dite_ite_eq_zero_of_ne _ _ hxne1,
          dite_ite_eq_zero_of_ne _ _ hxne2]
        by_cases hcr : m = ℓd ∧ m = ℓ + 1
        · have heq3 : xpt = QueueState.mk2 ℓd le_rfl := QueueState.ext hcr.1 rfl
          rw [dite_ite_eq_self _ _ (by omega : ℓ + 1 = ℓd) heq3, ite_eq_left hcr, ← heq3]
          ring
        · have hxne3 : ∀ h : ℓ + 1 = ℓd, xpt ≠ QueueState.mk2 ℓd le_rfl := fun h heq ↦ by
            have hlev := congrArg QueueState.level heq
            simp only [xpt, QueueState.mk2_level] at hlev
            exact hcr ⟨hlev, by omega⟩
          rw [dite_ite_eq_zero_of_ne _ _ hxne3, ite_eq_right hcr]
          ring
  · have hy_ge : ℓd ≤ ℓ := (inStateSpace_two ℓd ℓu ℓ).mp hy
    let yself : QueueState ℓd ℓu := QueueState.mk2 ℓ hy_ge
    have h0 : HasSum (fun x ↦ if x = yself then -(outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 yself *
        ν yself) else 0) (-(outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 yself * ν yself)) :=
      hasSum_ite_eq yself _
    have h1 : HasSum (fun x : QueueState ℓd ℓu ↦ if h : ℓd < ℓ then
        if x = QueueState.mk2 (ℓ - 1) (by omega) then
          lam2 * ν (QueueState.mk2 (ℓ - 1) (by omega)) else 0 else 0)
        (if h : ℓd < ℓ then lam2 * ν (QueueState.mk2 (ℓ - 1) (by omega)) else 0) :=
      hasSum_ite_single (ℓd < ℓ) (fun _ ↦ QueueState.mk2 (ℓ - 1) (by omega)) _
    have h2 : HasSum (fun x : QueueState ℓd ℓu ↦ if x = QueueState.mk2 (ℓ + 1)
        (Nat.le_trans hy_ge (Nat.le_succ _)) then
        mu2 * ν (QueueState.mk2 (ℓ + 1) (Nat.le_trans hy_ge (Nat.le_succ _))) else 0)
        (mu2 * ν (QueueState.mk2 (ℓ + 1) (Nat.le_trans hy_ge (Nat.le_succ _)))) :=
      hasSum_ite_eq (QueueState.mk2 (ℓ + 1) (Nat.le_trans hy_ge (Nat.le_succ _))) _
    have h3 : HasSum (fun x : QueueState ℓd ℓu ↦ if h : ℓ = ℓu + 1 then
        if x = QueueState.mk1 ℓu le_rfl then lam1 * ν (QueueState.mk1 ℓu le_rfl) else 0 else 0)
        (if h : ℓ = ℓu + 1 then lam1 * ν (QueueState.mk1 ℓu le_rfl) else 0) :=
      hasSum_ite_single (ℓ = ℓu + 1) (fun _ ↦ QueueState.mk1 ℓu le_rfl) _
    have hsum := ((h1.add h2).add h3).add h0
    have hres : (if h : ℓd < ℓ then lam2 * ν (QueueState.mk2 (ℓ - 1) (by omega)) else 0) +
        mu2 * ν (QueueState.mk2 (ℓ + 1) (Nat.le_trans hy_ge (Nat.le_succ _))) +
        (if h : ℓ = ℓu + 1 then lam1 * ν (QueueState.mk1 ℓu le_rfl) else 0) +
        -(outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 yself * ν yself) =
        balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν yself := by
      have hbg : (QueueState.mk2 (ℓu := ℓu) ℓ hy_ge).bg ≠ .one := fun h ↦ by cases h
      dsimp only [balanceResidual, yself]
      rw [dite_eq_right hbg, ← sub_eq_add_neg]
      rfl
    rw [hres] at hsum
    change HasSum (fun x : QueueState ℓd ℓu ↦ ν x * rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 x yself)
      (balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν yself)
    refine hsum.congr_fun fun x ↦ ?_
    by_cases hxy : x = yself
    · subst hxy
      have hn1 : ∀ h : ℓd < ℓ, yself ≠ QueueState.mk2 (ℓ - 1) (by omega) := fun h heq ↦ by
        have := congrArg QueueState.level heq; simp [yself] at this; omega
      have hn2 : yself ≠ QueueState.mk2 (ℓ + 1) (Nat.le_trans hy_ge (Nat.le_succ _)) :=
          fun heq ↦ by
        have := congrArg QueueState.level heq; simp [yself] at this
      have hn3 : ∀ h : ℓ = ℓu + 1, yself ≠ QueueState.mk1 ℓu le_rfl := fun h heq ↦ by
        have := congrArg QueueState.bg heq; simp [yself] at this
      rw [dite_ite_eq_zero_of_ne _ _ hn1, ite_eq_right hn2,
        dite_ite_eq_zero_of_ne _ _ hn3, ite_eq_left rfl, rateMatrix_self]
      ring
    · rw [rateMatrix_of_ne _ _ _ _ _ _ hxy]
      have h0_val : (if x = yself then -(outgoingRate ℓd ℓu lam1 lam2 mu1 mu2 yself * ν yself)
          else 0) = 0 := ite_eq_right hxy
      rcases x with ⟨⟨m, bgx⟩, hx⟩
      rcases bgx with _ | _
      · have hx_le : m ≤ ℓu := (inStateSpace_one ℓd ℓu m).mp hx
        let xpt : QueueState ℓd ℓu := QueueState.mk1 m hx_le
        have hx_eq : (⟨(m, BackgroundState.one), hx⟩ : QueueState ℓd ℓu) = xpt := rfl
        rw [hx_eq] at hxy h0_val ⊢
        change ν xpt * offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 xpt yself = _
        have hxne1 : ∀ h : ℓd < ℓ, xpt ≠ QueueState.mk2 (ℓ - 1) (by omega) := fun _ heq ↦ by
          have := congrArg QueueState.bg heq; simp [xpt] at this
        have hxne2 : xpt ≠ QueueState.mk2 (ℓ + 1) (Nat.le_trans hy_ge (Nat.le_succ _)) :=
            fun heq ↦ by
          have := congrArg QueueState.bg heq; simp [xpt] at this
        rw [offDiagRate_mk1_mk2, h0_val, dite_ite_eq_zero_of_ne _ _ hxne1, ite_eq_right hxne2]
        by_cases hcr : m = ℓu ∧ ℓ = ℓu + 1
        · have heq3 : xpt = QueueState.mk1 ℓu le_rfl := QueueState.ext hcr.1 rfl
          rw [dite_ite_eq_self _ _ hcr.2 heq3, ite_eq_left hcr, ← heq3]
          ring
        · have hxne3 : ∀ h : ℓ = ℓu + 1, xpt ≠ QueueState.mk1 ℓu le_rfl := fun h heq ↦ by
            have hlev := congrArg QueueState.level heq
            simp only [xpt, QueueState.mk1_level] at hlev
            exact hcr ⟨hlev, h⟩
          rw [dite_ite_eq_zero_of_ne _ _ hxne3, ite_eq_right hcr]
          ring
      · have hx_ge2 : ℓd ≤ m := (inStateSpace_two ℓd ℓu m).mp hx
        let xpt : QueueState ℓd ℓu := QueueState.mk2 m hx_ge2
        have hx_eq : (⟨(m, BackgroundState.two), hx⟩ : QueueState ℓd ℓu) = xpt := rfl
        rw [hx_eq] at hxy h0_val ⊢
        change ν xpt * offDiagRate ℓd ℓu lam1 lam2 mu1 mu2 xpt yself = _
        have hxne3 : ∀ h : ℓ = ℓu + 1, xpt ≠ QueueState.mk1 ℓu le_rfl := fun _ heq ↦ by
          have := congrArg QueueState.bg heq; simp [xpt] at this
        rw [offDiagRate_mk2_mk2, h0_val, dite_ite_eq_zero_of_ne _ _ hxne3]
        by_cases hm1 : ℓ = m + 1
        · have hgt : ℓd < ℓ := by omega
          have heq1 : xpt = QueueState.mk2 (ℓ - 1) (by omega) :=
            QueueState.ext (by simp [xpt]; omega) rfl
          have hxne2 : xpt ≠ QueueState.mk2 (ℓ + 1) (Nat.le_trans hy_ge (Nat.le_succ _)) :=
              fun heq ↦ by
            have := congrArg QueueState.level heq; simp [xpt] at this; omega
          rw [dite_ite_eq_self _ _ hgt heq1, ite_eq_right hxne2, ite_eq_left hm1, ← heq1]
          ring
        · by_cases hm2 : m = ℓ + 1
          · have heq2 : xpt = QueueState.mk2 (ℓ + 1) (Nat.le_trans hy_ge (Nat.le_succ _)) :=
              QueueState.ext hm2 rfl
            have hxne1 : ∀ h : ℓd < ℓ, xpt ≠ QueueState.mk2 (ℓ - 1) (by omega) := fun _ heq ↦ by
              have := congrArg QueueState.level heq; simp [xpt] at this; omega
            rw [dite_ite_eq_zero_of_ne _ _ hxne1, ite_eq_left heq2, ite_eq_right hm1,
              ite_eq_left hm2, ← heq2]
            ring
          · have hxne1 : ∀ h : ℓd < ℓ, xpt ≠ QueueState.mk2 (ℓ - 1) (by omega) := fun _ heq ↦
              hm1 (by have := congrArg QueueState.level heq; simp [xpt] at this; omega)
            have hxne2 : xpt ≠ QueueState.mk2 (ℓ + 1) (Nat.le_trans hy_ge (Nat.le_succ _)) :=
                fun heq ↦ by
              have hlev := congrArg QueueState.level heq
              simp only [xpt, QueueState.mk2_level] at hlev
              exact hm2 hlev
            rw [dite_ite_eq_zero_of_ne _ _ hxne1, ite_eq_right hxne2, ite_eq_right hm1,
              ite_eq_right hm2]
            ring

/-- Global balance predicate $\sum_{x \in S} \nu(x) Q(x, y) = 0$ for every $y \in S$. -/
def IsStationaryBalance (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ) : Prop :=
  ∀ y : QueueState ℓd ℓu,
    HasSum (fun x : QueueState ℓd ℓu ↦ ν x * rateMatrix ℓd ℓu lam1 lam2 mu1 mu2 x y) 0

/-- Equivalence between `IsStationaryBalance` and pointwise vanishing of `balanceResidual`. -/
lemma isStationaryBalance_iff_balanceResidual {ℓd ℓu : ℕ}
    {lam1 lam2 mu1 mu2 : ℝ} {ν : QueueState ℓd ℓu → ℝ} :
    IsStationaryBalance ℓd ℓu lam1 lam2 mu1 mu2 ν ↔
      ∀ y : QueueState ℓd ℓu, balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν y = 0 :=
  ⟨fun h y ↦ (hasSum_mul_rateMatrix lam1 lam2 mu1 mu2 ν y).unique (h y),
    fun h y ↦ h y ▸ hasSum_mul_rateMatrix lam1 lam2 mu1 mu2 ν y⟩

/-- Explicit balance equation at $(0, 1)$ for $\ell_d \ge 2$:
$\lambda_1 \nu(0, 1) = \mu_1 \nu(1, 1)$. -/
lemma balanceResidual_zero_one_eq_of_two_le {ℓd ℓu : ℕ} (hℓd : 2 ≤ ℓd) (hℓ : ℓd < ℓu)
    (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ) :
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν (QueueState.mk1 0 (by omega)) =
      mu1 * ν (QueueState.mk1 1 (by omega)) - lam1 * ν (QueueState.mk1 0 (by omega)) := by
  have h1 : 0 < ℓu := by omega
  have h2 : ¬ ((0 : ℕ) + 1 = ℓd) := by omega
  simp only [balanceResidual, outgoingRate_def, QueueState.mk1_bg, QueueState.mk1_level,
    lt_irrefl, ↓reduceDIte, h1, h2, ↓reduceIte, zero_add, add_zero]

/-- Explicit balance equation at $(0, 1)$ when $\ell_d = 1$:
$\lambda_1 \nu(0, 1) = \mu_1 \nu(1, 1) + \mu_2 \nu(1, 2)$. -/
lemma balanceResidual_zero_one_eq_of_eq_one {ℓu : ℕ} (hℓ : 1 < ℓu)
    (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState 1 ℓu → ℝ) :
    balanceResidual 1 ℓu lam1 lam2 mu1 mu2 ν (QueueState.mk1 0 (by omega)) =
      mu1 * ν (QueueState.mk1 1 (by omega)) + mu2 * ν (QueueState.mk2 1 le_rfl) -
        lam1 * ν (QueueState.mk1 0 (by omega)) := by
  have h1 : 0 < ℓu := by omega
  simp only [balanceResidual, outgoingRate_def, QueueState.mk1_bg, QueueState.mk1_level,
    lt_irrefl, ↓reduceDIte, h1, ↓reduceIte, zero_add]

/-- Explicit balance equation at $(\ell_d - 1, 1)$ for $\ell_d \ge 2$:
$(\lambda_1 + \mu_1) \nu(\ell_d - 1, 1) = \lambda_1 \nu(\ell_d - 2, 1) +
\mu_1 \nu(\ell_d, 1) + \mu_2 \nu(\ell_d, 2)$. -/
lemma balanceResidual_ld_sub_one_eq {ℓd ℓu : ℕ} (hℓd : 2 ≤ ℓd) (hℓ : ℓd < ℓu)
    (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ) :
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν (QueueState.mk1 (ℓd - 1) (by omega)) =
      lam1 * ν (QueueState.mk1 (ℓd - 2) (by omega)) +
        mu1 * ν (QueueState.mk1 ℓd (by omega)) +
        mu2 * ν (QueueState.mk2 ℓd le_rfl) -
        (lam1 + mu1) * ν (QueueState.mk1 (ℓd - 1) (by omega)) := by
  have h1 : 0 < ℓd - 1 := by omega
  have h2 : ℓd - 1 < ℓu := by omega
  have h3 : ℓd - 1 + 1 = ℓd := by omega
  have h4 : ℓd - 1 ≠ 0 := by omega
  have h5 : ℓd - 1 - 1 = ℓd - 2 := by omega
  simp only [balanceResidual, outgoingRate_def, QueueState.mk1_bg, QueueState.mk1_level,
    h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, h5]

/-- Explicit balance equation at $(\ell_d, 2)$:
$(\lambda_2 + \mu_2) \nu(\ell_d, 2) = \mu_2 \nu(\ell_d + 1, 2)$. -/
lemma balanceResidual_ld_two_eq {ℓd ℓu : ℕ} (hℓ : ℓd < ℓu)
    (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ) :
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν (QueueState.mk2 ℓd le_rfl) =
      mu2 * ν (QueueState.mk2 (ℓd + 1) (by omega)) -
        (lam2 + mu2) * ν (QueueState.mk2 ℓd le_rfl) := by
  have h1 : ¬ (ℓd < ℓd) := lt_irrefl ℓd
  have h2 : ℓd ≠ ℓu + 1 := by omega
  have hbg : BackgroundState.two ≠ BackgroundState.one := by decide
  simp only [balanceResidual, outgoingRate_def, QueueState.mk2_bg, QueueState.mk2_level,
    hbg, h1, h2, ↓reduceDIte, zero_add, add_zero]

/-- Explicit balance equation at $(\ell_u, 1)$:
$(\lambda_1 + \mu_1) \nu(\ell_u, 1) = \lambda_1 \nu(\ell_u - 1, 1)$. -/
lemma balanceResidual_lu_one_eq {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ) :
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν (QueueState.mk1 ℓu le_rfl) =
      lam1 * ν (QueueState.mk1 (ℓu - 1) (by omega)) -
        (lam1 + mu1) * ν (QueueState.mk1 ℓu le_rfl) := by
  have h1 : 0 < ℓu := by omega
  have h2 : ¬ (ℓu < ℓu) := lt_irrefl ℓu
  have h3 : ℓu + 1 ≠ ℓd := by omega
  have h4 : ℓu ≠ 0 := by omega
  simp only [balanceResidual, outgoingRate_def, QueueState.mk1_bg, QueueState.mk1_level,
    h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, add_zero]

/-- Explicit balance equation at $(\ell_u + 1, 2)$:
$(\lambda_2 + \mu_2) \nu(\ell_u + 1, 2) = \lambda_2 \nu(\ell_u, 2) +
\mu_2 \nu(\ell_u + 2, 2) + \lambda_1 \nu(\ell_u, 1)$. -/
lemma balanceResidual_lu_succ_two_eq {ℓd ℓu : ℕ} (hℓ : ℓd < ℓu)
    (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ) :
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν (QueueState.mk2 (ℓu + 1) (by omega)) =
      lam2 * ν (QueueState.mk2 ℓu (by omega)) +
        mu2 * ν (QueueState.mk2 (ℓu + 2) (by omega)) +
        lam1 * ν (QueueState.mk1 ℓu le_rfl) -
        (lam2 + mu2) * ν (QueueState.mk2 (ℓu + 1) (by omega)) := by
  have h1 : ℓd < ℓu + 1 := by omega
  have hbg : BackgroundState.two ≠ BackgroundState.one := by decide
  simp only [balanceResidual, outgoingRate_def, QueueState.mk2_bg, QueueState.mk2_level,
    hbg, h1, ↓reduceDIte, Nat.add_sub_cancel, Nat.add_assoc]

/-- Explicit interior balance equation at $(\ell, 1) \in S \setminus \partial S$:
$(\lambda_1 + \mu_1) \nu(\ell, 1) = \lambda_1 \nu(\ell - 1, 1) + \mu_1 \nu(\ell + 1, 1)$. -/
lemma balanceResidual_mk1_interior {ℓd ℓu ℓ : ℕ} (hpos : 0 < ℓ) (hlt : ℓ < ℓu)
    (hcr : ℓ + 1 ≠ ℓd) (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ) :
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν (QueueState.mk1 ℓ hlt.le) =
      lam1 * ν (QueueState.mk1 (ℓ - 1) (by omega)) +
        mu1 * ν (QueueState.mk1 (ℓ + 1) hlt) -
        (lam1 + mu1) * ν (QueueState.mk1 ℓ hlt.le) := by
  have hnz : ℓ ≠ 0 := hpos.ne'
  simp only [balanceResidual, outgoingRate_def, QueueState.mk1_bg, QueueState.mk1_level,
    hpos, hlt, hcr, hnz, ↓reduceDIte, ↓reduceIte, add_zero]

/-- Explicit interior balance equation at $(\ell, 2) \in S \setminus \partial S$:
$(\lambda_2 + \mu_2) \nu(\ell, 2) = \lambda_2 \nu(\ell - 1, 2) + \mu_2 \nu(\ell + 1, 2)$. -/
lemma balanceResidual_mk2_interior {ℓd ℓu ℓ : ℕ} (hgt : ℓd < ℓ) (hne : ℓ ≠ ℓu + 1)
    (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ) :
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν (QueueState.mk2 ℓ hgt.le) =
      lam2 * ν (QueueState.mk2 (ℓ - 1) (by omega)) +
        mu2 * ν (QueueState.mk2 (ℓ + 1) (by omega)) -
        (lam2 + mu2) * ν (QueueState.mk2 ℓ hgt.le) := by
  have hbg : BackgroundState.two ≠ BackgroundState.one := by decide
  simp only [balanceResidual, outgoingRate_def, QueueState.mk2_bg, QueueState.mk2_level,
    hbg, hgt, hne, ↓reduceDIte, add_zero]

/-- Interior balance equation on $S_1 \setminus \partial S$ expressed directly from membership
outside `boundarySet`. -/
lemma balanceResidual_of_notMem_boundarySet_one {ℓd ℓu : ℕ}
    (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ)
    {y : QueueState ℓd ℓu} (hy : y ∉ boundarySet ℓd ℓu) (hbg : y.bg = .one) :
    let hle : y.level ≤ ℓu := by
      rcases y.2 with ⟨_, h1⟩ | ⟨h2, _⟩
      · exact h1
      · exact absurd (hbg.symm.trans h2) (by decide)
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν y =
      lam1 * ν (QueueState.mk1 (y.level - 1) (Nat.le_trans (Nat.sub_le _ _) hle)) +
        mu1 * ν (QueueState.mk1 (y.level + 1) (lt_of_le_of_ne hle fun heq ↦
          hy (Or.inl ⟨hbg, Or.inr (Or.inr heq)⟩))) -
        (lam1 + mu1) * ν y := by
  intro hle
  have h0 : 0 < y.level := Nat.pos_of_ne_zero fun h ↦ hy (Or.inl ⟨hbg, Or.inl h⟩)
  have hlt : y.level < ℓu :=
    lt_of_le_of_ne hle fun heq ↦ hy (Or.inl ⟨hbg, Or.inr (Or.inr heq)⟩)
  have hcr : y.level + 1 ≠ ℓd := fun heq ↦
    hy (Or.inl ⟨hbg, Or.inr (Or.inl (by omega))⟩)
  have hy_eq : y = QueueState.mk1 y.level hlt.le := QueueState.ext rfl hbg
  conv_lhs => rw [hy_eq]
  rw [balanceResidual_mk1_interior h0 hlt hcr, ← hy_eq]

/-- Interior balance equation on $S_2 \setminus \partial S$ expressed directly from membership
outside `boundarySet`. -/
lemma balanceResidual_of_notMem_boundarySet_two {ℓd ℓu : ℕ}
    (lam1 lam2 mu1 mu2 : ℝ) (ν : QueueState ℓd ℓu → ℝ)
    {y : QueueState ℓd ℓu} (hy : y ∉ boundarySet ℓd ℓu) (hbg : y.bg = .two) :
    let hge : ℓd ≤ y.level := by
      rcases y.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (hbg.symm.trans h1) (by decide)
      · exact h2
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2 ν y =
      lam2 * ν (QueueState.mk2 (y.level - 1) (Nat.le_of_lt_succ (by
        have hne : y.level ≠ ℓd := fun heq ↦ hy (Or.inr ⟨hbg, Or.inl heq⟩)
        have hgt : ℓd < y.level := lt_of_le_of_ne hge (Ne.symm hne)
        omega))) +
        mu2 * ν (QueueState.mk2 (y.level + 1) (Nat.le_trans hge (Nat.le_succ _))) -
        (lam2 + mu2) * ν y := by
  intro hge
  have hgt : ℓd < y.level :=
    lt_of_le_of_ne hge fun heq ↦ hy (Or.inr ⟨hbg, Or.inl heq.symm⟩)
  have hne : y.level ≠ ℓu + 1 := fun heq ↦ hy (Or.inr ⟨hbg, Or.inr heq⟩)
  have hy_eq : y = QueueState.mk2 y.level hgt.le := QueueState.ext rfl hbg
  conv_lhs => rw [hy_eq]
  rw [balanceResidual_mk2_interior hgt hne, ← hy_eq]

/-! ### Traffic intensities and auxiliary function $\phi$ -/

/-- Traffic intensity $\rho_1 = \lambda_1 / \mu_1$ in background state $1$. -/
noncomputable def rho1 (lam1 mu1 : ℝ) : ℝ := lam1 / mu1

/-- Traffic intensity $\rho_2 = \lambda_2 / \mu_2$ in background state $2$. -/
noncomputable def rho2 (lam2 mu2 : ℝ) : ℝ := lam2 / mu2

/-- Cross traffic ratio $\rho_{12} = \lambda_1 / \mu_2$. -/
noncomputable def rho12 (lam1 mu2 : ℝ) : ℝ := lam1 / mu2

@[simp, grind =] lemma rho1_apply (lam1 mu1 : ℝ) : rho1 lam1 mu1 = lam1 / mu1 := rfl

@[simp, grind =] lemma rho2_apply (lam2 mu2 : ℝ) : rho2 lam2 mu2 = lam2 / mu2 := rfl

@[simp, grind =] lemma rho12_apply (lam1 mu2 : ℝ) : rho12 lam1 mu2 = lam1 / mu2 := rfl

/-- Auxiliary partial geometric sum $\phi(i) = \sum_{j = 0}^i \rho_1^j$ for $i \in \mathbb{Z}_+$. -/
def phiAux (r : ℝ) (i : ℕ) : ℝ := ∑ j ∈ range (i + 1), r ^ j

lemma phiAux_def (r : ℝ) (i : ℕ) : phiAux r i = ∑ j ∈ range (i + 1), r ^ j := rfl

@[simp, grind =] lemma phiAux_zero (r : ℝ) : phiAux r 0 = 1 := by
  simp [phiAux_def]

lemma phiAux_succ (r : ℝ) (i : ℕ) : phiAux r (i + 1) = phiAux r i + r ^ (i + 1) := by
  simp [phiAux_def, sum_range_succ]

/-- Strict positivity of `phiAux r i` whenever $0 \le r$. -/
lemma phiAux_pos {r : ℝ} (hr : 0 ≤ r) (i : ℕ) : 0 < phiAux r i := by
  rw [phiAux_def, sum_range_succ']
  have hrest : 0 ≤ ∑ j ∈ range i, r ^ (j + 1) := sum_nonneg fun j _ ↦ pow_nonneg hr _
  linarith

/-- Closed-form evaluation of `phiAux r i` matching $(1 - r^{i + 1})/(1 - r)$ when $r \ne 1$ and
$i + 1$ when $r = 1$. -/
lemma phiAux_eq_closed (r : ℝ) (i : ℕ) :
    phiAux r i = if r ≠ 1 then (1 - r ^ (i + 1)) / (1 - r) else (i : ℝ) + 1 := by
  rw [phiAux_def]
  split_ifs with h
  · rw [geom_sum_eq h]
    have hsub : r - 1 = -(1 - r) := by ring
    have hnum : r ^ (i + 1) - 1 = -(1 - r ^ (i + 1)) := by ring
    rw [hnum, hsub, neg_div_neg_eq]
  · push Not at h
    subst h
    simp [Nat.cast_add]

/-- Difference of `phiAux` values: $\phi(i) - \phi(k) = \sum_{j = k + 1}^i \rho_1^j$ for
$k \le i$. -/
lemma phiAux_sub_eq_sum {r : ℝ} {k i : ℕ} (hki : k ≤ i) :
    phiAux r i - phiAux r k = ∑ j ∈ Ioc k i, r ^ j := by
  rw [phiAux_def, phiAux_def, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
  have hsplit := sum_Ico_consecutive (f := fun j ↦ r ^ j) (Nat.zero_le (k + 1))
    (Nat.succ_le_succ hki)
  rw [← hsplit, add_sub_cancel_left]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [mem_Ico, mem_Ioc]
  omega

/-- Strict positivity of $\phi(\ell_u) - \phi(\ell - 1)$ for $1 \le \ell \le \ell_u$ when
$0 < r$. -/
lemma phiAux_sub_pos {r : ℝ} (hr : 0 < r) {k i : ℕ} (hki : k < i) :
    0 < phiAux r i - phiAux r k := by
  rw [phiAux_sub_eq_sum hki.le]
  exact sum_pos (fun j _ ↦ pow_pos hr j) (nonempty_Ioc.mpr hki)

end Papers.arxiv_2601_02705
