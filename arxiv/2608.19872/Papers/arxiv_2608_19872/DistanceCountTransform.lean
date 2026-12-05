module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márk Marosi, "New upper and lower bounds on
   covering codes K_q(n,R) for alphabets of size 5 <= q <= 21", arXiv:2608.19872 (v3),
   https://arxiv.org/abs/2608.19872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19872.CoveringBounds
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Distance-Count Transform for Large Neighbourhood Search

Formalizes the coordinate-wise distance-count transform (`prop:dct`), its descending-grade
axis-pass invariant, its $\Theta(n R q^n)$ operation count, and its gain/loss applications from
Márk Marosi, *New upper and lower bounds on covering codes $K_q(n,R)$ for alphabets of size
$5 \le q \le 21$* (`arXiv:2608.19872v3`, Section 5).

## Main declarations
- `distanceCount`: exact count $N_d^S(x) = \#\{u \in S : d(x, u) = d\}$.
- `TransformState`, `dctInit`, `fiberSum`, `gradeStep`, `axisPass`, `dctPrefix`,
  `distanceCountTransform`: coordinate-wise Yates-style distance-count transform with descending
  grade updates $d = R, R - 1, \dots, 1$.
- `dctPrefix_spec`, `distanceCountTransform_eq_distanceCount`: correctness invariant after $k$
  axes and full transform identity $A_d = N_d^S$ for $0 \le d \le R$.
- `dctAdditionsPerFiberGrade`, `dctTotalOps`, `dctTotalOps_theta`: $\Theta(n R q^n)$ operation
  count.
- `sum_distanceCount_uncovered_eq_gain`, `sum_distanceCount_soleCovered_eq_loss`: gain $g(x)$
  and loss $\ell(c)$ formulas for large neighbourhood search.

## Source correspondence
- `main.tex` (`\label{sec:lns}`, `\label{prop:dct}`).
-/

public section

namespace Papers.arxiv_2608_19872

open Finset Function

/-! ### Distance count function -/

section DistanceCount

variable {n : ℕ} {α : Type*} [DecidableEq α]

/-- The exact distance count $N_d^S(x) = \#\{u \in S : d(x, u) = d\}$. -/
def distanceCount (S : Finset (Fin n → α)) (d : ℕ) (x : Fin n → α) : ℕ :=
  (S.filter fun u ↦ hammingDist x u = d).card

/-- Definitional expansion of `distanceCount`. -/
theorem distanceCount_def (S : Finset (Fin n → α)) (d : ℕ) (x : Fin n → α) :
    distanceCount S d x = (S.filter fun u ↦ hammingDist x u = d).card := by
  unfold distanceCount; rfl

/-- `distanceCount` expressed as the cardinality of the distance-`d` filter of `S`. -/
@[simp]
theorem distanceCount_eq_filter_card (S : Finset (Fin n → α)) (d : ℕ) (x : Fin n → α) :
    distanceCount S d x = (S.filter fun u ↦ hammingDist x u = d).card :=
  distanceCount_def S d x

/-- The distance count of the empty set is zero. -/
theorem distanceCount_empty (d : ℕ) (x : Fin n → α) :
    distanceCount (∅ : Finset (Fin n → α)) d x = 0 := by simp

/-- No word in `Fin n → α` has Hamming distance greater than `n` from `x`. -/
theorem distanceCount_eq_zero_of_lt (S : Finset (Fin n → α)) {d : ℕ} (hd : n < d)
    (x : Fin n → α) : distanceCount S d x = 0 := by
  rw [distanceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hu
  have hle : hammingDist x u ≤ n := by
    simpa [Fintype.card_fin] using (hammingDist_le_card_fintype (x := x) (y := u))
  omega

/-- Summing `distanceCount S d x` over `0 ≤ d ≤ R` counts words in `S` within distance `R`
of `x`. -/
theorem sum_distanceCount_range_eq_card_filter (S : Finset (Fin n → α)) (R : ℕ)
    (x : Fin n → α) :
    ∑ d ∈ Finset.range (R + 1), distanceCount S d x =
      (S.filter fun u ↦ hammingDist x u ≤ R).card := by
  simp_rw [distanceCount_def]; symm
  have hmaps : Set.MapsTo (fun u ↦ hammingDist x u)
      ↑(S.filter fun u ↦ hammingDist x u ≤ R) ↑(Finset.range (R + 1)) := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu ⊢
    exact Nat.lt_succ_of_le hu.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hd
  congr 1; ext u; simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨huS, _⟩, hud⟩ ↦ ⟨huS, hud⟩, fun ⟨huS, hud⟩ ↦ ⟨⟨huS, hud ▸ hd⟩, hud⟩⟩

/-- Summing `distanceCount S d.1 x` over `d : Fin (R + 1)` counts words in `S` within distance
`R` of `x`. -/
theorem sum_fin_distanceCount_eq_card_filter (S : Finset (Fin n → α)) (R : ℕ)
    (x : Fin n → α) :
    ∑ d : Fin (R + 1), distanceCount S d.1 x =
      (S.filter fun u ↦ hammingDist x u ≤ R).card := by
  rw [Fin.sum_univ_eq_sum_range (fun d ↦ distanceCount S d x) (R + 1)]
  exact sum_distanceCount_range_eq_card_filter S R x

end DistanceCount

/-! ### Transform state, fiber update, and descending axis pass -/

section TransformState

/-- Array of distance-grade counters `A₀, …, A_R : (Fin n → α) → ℕ`. -/
abbrev TransformState (n R : ℕ) (α : Type*) : Type _ :=
  Fin (R + 1) → (Fin n → α) → ℕ

/-- Initial array state for `S`: grade `0` is the indicator of `S`, and higher grades are `0`. -/
def dctInit {n : ℕ} {α : Type*} [DecidableEq α]
    (S : Finset (Fin n → α)) (R : ℕ) : TransformState n R α :=
  fun d x ↦ if d = 0 then (if x ∈ S then 1 else 0) else 0

/-- Definitional expansion of `dctInit`. -/
theorem dctInit_def {n : ℕ} {α : Type*} [DecidableEq α]
    (S : Finset (Fin n → α)) (R : ℕ) :
    dctInit S R = fun d x ↦ if d = 0 then (if x ∈ S then 1 else 0) else 0 := by
  unfold dctInit; rfl

/-- Grade `0` of `dctInit S R` is the indicator of `S`. -/
@[simp]
theorem dctInit_zero {n : ℕ} {α : Type*} [DecidableEq α]
    (S : Finset (Fin n → α)) (R : ℕ) (x : Fin n → α) :
    dctInit S R 0 x = if x ∈ S then 1 else 0 := by simp [dctInit_def]

/-- Every positive grade `d.succ` of `dctInit S R` is identically `0`. -/
@[simp]
theorem dctInit_succ {n : ℕ} {α : Type*} [DecidableEq α]
    (S : Finset (Fin n → α)) {R : ℕ} (d : Fin R) (x : Fin n → α) :
    dctInit S R d.succ x = 0 := by simp [dctInit_def, Fin.succ_ne_zero]

/-- Sum of `f` along the one-dimensional fiber through `x` parallel to coordinate `j`. -/
def fiberSum {n : ℕ} {α : Type*} [Fintype α]
    (f : (Fin n → α) → ℕ) (j : Fin n) (x : Fin n → α) : ℕ :=
  ∑ b : α, f (Function.update x j b)

/-- Definitional expansion of `fiberSum`. -/
theorem fiberSum_def {n : ℕ} {α : Type*} [Fintype α]
    (f : (Fin n → α) → ℕ) (j : Fin n) (x : Fin n → α) :
    fiberSum f j x = ∑ b : α, f (Function.update x j b) := by unfold fiberSum; rfl

/-- `fiberSum` is constant along each fiber parallel to coordinate `j`. -/
@[simp]
theorem fiberSum_update {n : ℕ} {α : Type*} [Fintype α]
    (f : (Fin n → α) → ℕ) (j : Fin n) (x : Fin n → α) (a : α) :
    fiberSum f j (Function.update x j a) = fiberSum f j x := by
  classical
  simp only [fiberSum_def]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Function.update_idem]

/-- Each entry along a fiber is bounded above by the fiber sum, guaranteeing exact natural
subtraction without underflow. -/
theorem le_fiberSum {n : ℕ} {α : Type*} [Fintype α]
    (f : (Fin n → α) → ℕ) (j : Fin n) (x : Fin n → α) : f x ≤ fiberSum f j x := by
  classical
  rw [fiberSum_def]
  have hmem : f (Function.update x j (x j)) ≤ ∑ b : α, f (Function.update x j b) :=
    Finset.single_le_sum (f := fun b ↦ f (Function.update x j b))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (x j))
  simpa [Function.update_eq_self] using hmem

/-- Subtracting `f x` from `fiberSum f j x` leaves the sum over all other coordinates
`b ≠ x j` on the fiber. -/
theorem fiberSum_sub_self {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (f : (Fin n → α) → ℕ) (j : Fin n) (x : Fin n → α) :
    fiberSum f j x - f x = ∑ b ∈ Finset.univ.erase (x j), f (Function.update x j b) := by
  rw [fiberSum_def]
  have hadd := Finset.add_sum_erase Finset.univ (fun b ↦ f (Function.update x j b))
    (Finset.mem_univ (x j))
  rw [Function.update_eq_self] at hadd; omega

/-- Single grade update `A_{d+1}[x] ← A_{d+1}[x] + (∑_b A_d[b]) - A_d[x]` along coordinate
`j`, modifying only grade `d.succ`. -/
def gradeStep {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (d : Fin R) (A : TransformState n R α) : TransformState n R α :=
  Function.update A d.succ
    fun x ↦ A d.succ x + fiberSum (A d.castSucc) j x - A d.castSucc x

/-- Definitional expansion of `gradeStep`. -/
theorem gradeStep_def {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (d : Fin R) (A : TransformState n R α) :
    gradeStep j d A = Function.update A d.succ
      fun x ↦ A d.succ x + fiberSum (A d.castSucc) j x - A d.castSucc x := by
  unfold gradeStep; rfl

/-- Evaluating `gradeStep j d A` at the updated grade `d.succ`. -/
@[simp]
theorem gradeStep_succ_self {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (d : Fin R) (A : TransformState n R α) (x : Fin n → α) :
    gradeStep j d A d.succ x = A d.succ x + fiberSum (A d.castSucc) j x - A d.castSucc x := by
  rw [gradeStep_def, Function.update_self]

/-- `gradeStep j d A` leaves every grade `k ≠ d.succ` unchanged. -/
theorem gradeStep_of_ne {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (d : Fin R) (A : TransformState n R α) {k : Fin (R + 1)} (hk : k ≠ d.succ) :
    gradeStep j d A k = A k := by rw [gradeStep_def, Function.update_of_ne hk]

/-- `gradeStep` never modifies grade `0`. -/
@[simp]
theorem gradeStep_zero {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (d : Fin R) (A : TransformState n R α) (x : Fin n → α) :
    gradeStep j d A 0 x = A 0 x := by rw [gradeStep_of_ne j d A (Fin.succ_ne_zero d).symm]

/-- One full coordinate pass along axis `j`, updating grades `d = R, R - 1, …, 1` in
descending order. -/
def axisPass {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (A : TransformState n R α) : TransformState n R α :=
  (List.finRange R).reverse.foldl (fun st d ↦ gradeStep j d st) A

/-- Definitional expansion of `axisPass`. -/
theorem axisPass_def {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (A : TransformState n R α) :
    axisPass j A = (List.finRange R).reverse.foldl (fun st d ↦ gradeStep j d st) A := by
  unfold axisPass; rfl

private theorem foldl_gradeStep_zero {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (L : List (Fin R)) (A : TransformState n R α) (x : Fin n → α) :
    (L.foldl (fun st d ↦ gradeStep j d st) A) 0 x = A 0 x := by
  induction L generalizing A with
  | nil => rfl
  | cons a L ih => simp only [List.foldl_cons]; rw [ih (gradeStep j a A), gradeStep_zero]

private theorem foldl_gradeStep_of_notMem {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (L : List (Fin R)) (A : TransformState n R α) {d : Fin R} (hd : d ∉ L) :
    (L.foldl (fun st c ↦ gradeStep j c st) A) d.succ = A d.succ := by
  induction L generalizing A with
  | nil => rfl
  | cons a L ih =>
    simp only [List.mem_cons, not_or, List.foldl_cons] at hd ⊢
    rw [ih (gradeStep j a A) hd.2, gradeStep_of_ne j a A (fun h ↦ hd.1 (Fin.succ_inj.mp h))]

private theorem foldl_gradeStep_of_pairwise_gt {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (L : List (Fin R)) (hL : L.Pairwise fun a b ↦ b < a)
    (A : TransformState n R α) {d : Fin R} (hd : d ∈ L) (x : Fin n → α) :
    (L.foldl (fun st c ↦ gradeStep j c st) A) d.succ x =
      A d.succ x + fiberSum (A d.castSucc) j x - A d.castSucc x := by
  induction L generalizing A with
  | nil => cases hd
  | cons a L ih =>
    rw [List.pairwise_cons] at hL; simp only [List.foldl_cons]
    rcases List.mem_cons.mp hd with rfl | hdL
    · rw [foldl_gradeStep_of_notMem j L (gradeStep j d A) (fun h ↦ lt_irrefl d (hL.1 d h))]
      exact gradeStep_succ_self j d A x
    · have hlt : d < a := hL.1 d hdL
      have hsucc_ne : d.succ ≠ a.succ := fun h ↦ hlt.ne (Fin.succ_inj.mp h)
      have hcast_ne : d.castSucc ≠ a.succ := fun h ↦ by
        have hval := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at hval; omega
      rw [ih hL.2 (gradeStep j a A) hdL,
        gradeStep_of_ne j a A hsucc_ne, gradeStep_of_ne j a A hcast_ne]

private theorem pairwise_gt_reverse_finRange (R : ℕ) :
    (List.finRange R).reverse.Pairwise fun a b ↦ b < a := by
  rw [List.pairwise_reverse, List.pairwise_iff_getElem]
  intro i j hi hj hij; rw [List.getElem_finRange, List.getElem_finRange]; exact hij

/-- `axisPass` leaves grade `0` unchanged. -/
@[simp]
theorem axisPass_zero {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (A : TransformState n R α) (x : Fin n → α) :
    axisPass j A 0 x = A 0 x := by
  rw [axisPass_def]; exact foldl_gradeStep_zero j (List.finRange R).reverse A x

/-- Because `axisPass` updates grades `d = R, R - 1, …, 1` in descending order, every
grade `d.succ` reads the pre-pass values of `A d.succ` and `A d.castSucc`. -/
@[simp]
theorem axisPass_succ {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (A : TransformState n R α) (d : Fin R) (x : Fin n → α) :
    axisPass j A d.succ x = A d.succ x + fiberSum (A d.castSucc) j x - A d.castSucc x := by
  rw [axisPass_def]
  exact foldl_gradeStep_of_pairwise_gt j (List.finRange R).reverse
    (pairwise_gt_reverse_finRange R) A (List.mem_reverse.mpr (List.mem_finRange d)) x

/-- `axisPass j` at `x` depends only on the pre-pass values along the one-dimensional fiber
`{Function.update x j b | b : α}` through `x`, so all `q^(n - 1)` fibers along axis `j` execute
independently. -/
theorem axisPass_fiber_indep {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (j : Fin n) (A B : TransformState n R α) (x : Fin n → α)
    (hfib : ∀ (d : Fin (R + 1)) (b : α), A d (Function.update x j b) = B d (Function.update x j b))
    (d : Fin (R + 1)) :
    axisPass j A d x = axisPass j B d x := by
  classical
  have hx : ∀ k : Fin (R + 1), A k x = B k x := fun k ↦ by
    simpa [Function.update_eq_self] using hfib k (x j)
  refine Fin.cases ?_ ?_ d
  · simp [hx 0]
  · intro d₀
    have hsum : fiberSum (A d₀.castSucc) j x = fiberSum (B d₀.castSucc) j x := by
      simp only [fiberSum_def]
      exact Finset.sum_congr rfl fun b _ ↦ hfib d₀.castSucc b
    simp [hx d₀.succ, hx d₀.castSucc, hsum]

/-- Prefix of the coordinate-wise transform over the first `min k n` axes `0, …, min k n - 1`. -/
def dctPrefix {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (k : ℕ) (A : TransformState n R α) : TransformState n R α :=
  ((List.finRange n).take k).foldl (fun st j ↦ axisPass j st) A

/-- Definitional expansion of `dctPrefix`. -/
theorem dctPrefix_def {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (k : ℕ) (A : TransformState n R α) :
    dctPrefix k A = ((List.finRange n).take k).foldl (fun st j ↦ axisPass j st) A := by
  unfold dctPrefix; rfl

/-- Applying zero coordinate passes leaves the state unchanged. -/
@[simp]
theorem dctPrefix_zero {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (A : TransformState n R α) : dctPrefix 0 A = A := by simp [dctPrefix_def]

/-- Advancing from `k` to `k + 1` coordinate passes applies `axisPass ⟨k, hk⟩` when `k < n`. -/
theorem dctPrefix_succ {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    {k : ℕ} (hk : k < n) (A : TransformState n R α) :
    dctPrefix (k + 1) A = axisPass ⟨k, hk⟩ (dctPrefix k A) := by
  have hklen : k < (List.finRange n).length := by simpa [List.length_finRange] using hk
  rw [dctPrefix_def, dctPrefix_def, List.take_succ_eq_append_getElem hklen, List.foldl_append]
  simp [List.getElem_finRange]

/-- After `n` steps, `dctPrefix n` folds `axisPass` over all axes `List.finRange n`. -/
theorem dctPrefix_eq_foldl {n : ℕ} {α : Type*} [Fintype α] {R : ℕ}
    (A : TransformState n R α) :
    dctPrefix n A = (List.finRange n).foldl (fun st j ↦ axisPass j st) A := by
  have htake : (List.finRange n).take n = List.finRange n := by simp
  rw [dctPrefix_def, htake]

/-- The full coordinate-wise distance-count transform of `S` truncated at grade `R`. -/
def distanceCountTransform {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Fin n → α)) (R : ℕ) : TransformState n R α :=
  dctPrefix n (dctInit S R)

/-- Definitional expansion of `distanceCountTransform`. -/
theorem distanceCountTransform_def {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Fin n → α)) (R : ℕ) :
    distanceCountTransform S R = dctPrefix n (dctInit S R) := by
  unfold distanceCountTransform; rfl

/-- `distanceCountTransform` expressed directly as the `List.finRange n` fold of `axisPass`. -/
theorem distanceCountTransform_eq_foldl {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Fin n → α)) (R : ℕ) :
    distanceCountTransform S R =
      (List.finRange n).foldl (fun st j ↦ axisPass j st) (dctInit S R) := by
  rw [distanceCountTransform_def, dctPrefix_eq_foldl]

end TransformState

/-! ### Correctness invariant and Proposition `prop:dct` -/

section PropositionDCT

private theorem card_filter_lt_succ_of_eq {n : ℕ} {α : Type*} [DecidableEq α]
    (k : ℕ) (hk : k < n) (u x : Fin n → α) (heq : u ⟨k, hk⟩ = x ⟨k, hk⟩) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1 ∧ u i ≠ x i).card =
      (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ u i ≠ x i).card := by
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hi, hne⟩ ↦ ⟨?_, hne⟩, fun ⟨hi, hne⟩ ↦ ⟨Nat.lt_succ_of_lt hi, hne⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heqi
  · exact hlt
  · exact absurd ((Fin.ext heqi : i = ⟨k, hk⟩) ▸ heq) hne

private theorem card_filter_lt_succ_of_ne {n : ℕ} {α : Type*} [DecidableEq α]
    (k : ℕ) (hk : k < n) (u x : Fin n → α) (hne : u ⟨k, hk⟩ ≠ x ⟨k, hk⟩) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1 ∧ u i ≠ x i).card =
      (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ u i ≠ x i).card + 1 := by
  let j : Fin n := ⟨k, hk⟩
  have hins : (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1 ∧ u i ≠ x i) =
      insert j (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ u i ≠ x i) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hne_i⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heqi
      · exact Or.inr ⟨hlt, hne_i⟩
      · exact Or.inl (Fin.ext heqi)
    · rintro (rfl | ⟨hi, hne_i⟩)
      · exact ⟨Nat.lt_succ_self k, hne⟩
      · exact ⟨Nat.lt_succ_of_lt hi, hne_i⟩
  have hjnot : j ∉ (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ u i ≠ x i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, j]
    exact fun hlt ↦ (Nat.lt_irrefl k hlt).elim
  rw [hins, Finset.card_insert_of_notMem hjnot]

/-- Loop invariant after `k ≤ n` coordinate passes: entry `(d, x)` counts the `u ∈ S` that
agree with `x` on coordinates `i ≥ k` and differ from `x` in exactly `d` of the first `k`
coordinates. -/
theorem dctPrefix_spec {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Fin n → α)) (R : ℕ) {k : ℕ} (hk : k ≤ n)
    (d : Fin (R + 1)) (x : Fin n → α) :
    dctPrefix k (dctInit S R) d x =
      (S.filter fun u ↦ (∀ i : Fin n, k ≤ i.1 → u i = x i) ∧
        (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ u i ≠ x i).card = d.1).card := by
  induction k generalizing d x with
  | zero =>
    rw [dctPrefix_zero, dctInit_def]
    have hfilt : (S.filter fun u ↦ (∀ i : Fin n, 0 ≤ i.1 → u i = x i) ∧
        (Finset.univ.filter fun i : Fin n ↦ i.1 < 0 ∧ u i ≠ x i).card = d.1) =
        if d = 0 ∧ x ∈ S then {x} else ∅ := by
      ext u
      have hzero : (Finset.univ.filter fun i : Fin n ↦ i.1 < 0 ∧ u i ≠ x i) = ∅ := by
        ext i; simp
      rw [Finset.mem_filter, hzero, Finset.card_empty]
      split_ifs with hdx
      · simp only [Finset.mem_singleton]
        exact ⟨fun ⟨_, hux, _⟩ ↦ funext fun i ↦ hux i (Nat.zero_le _),
          fun h ↦ by subst h; exact ⟨hdx.2, fun _ _ ↦ rfl, by simp [hdx.1]⟩⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]
        intro huS hux hd0
        exact hdx ⟨Fin.ext hd0.symm, (funext fun i ↦ hux i (Nat.zero_le _)) ▸ huS⟩
    rw [hfilt]; split_ifs <;> simp_all
  | succ k ih =>
    have hkn : k < n := hk
    have hk_le : k ≤ n := Nat.le_of_lt hk
    let j : Fin n := ⟨k, hkn⟩
    rw [dctPrefix_succ hkn]
    refine Fin.cases ?_ ?_ d
    · rw [axisPass_zero, ih hk_le 0 x]; congr 1; ext u
      simp only [Finset.mem_filter, Fin.val_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_and, Classical.not_not]
      constructor
      · rintro ⟨huS, hge, hlt⟩
        have hlt' : ∀ i : Fin n, i.1 < k → u i = x i := hlt
        refine ⟨huS, fun i hi ↦ hge i (Nat.le_of_succ_le hi), fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_k | heq_k
        · exact hlt' i hlt_k
        · exact hge i (Nat.le_of_eq heq_k.symm)
      · rintro ⟨huS, hge, hlt⟩
        have hlt' : ∀ i : Fin n, i.1 < k + 1 → u i = x i := hlt
        refine ⟨huS, fun i hi ↦ ?_, fun i hi ↦ hlt' i (Nat.lt_succ_of_lt hi)⟩
        rcases Nat.eq_or_lt_of_le hi with heq_k | hlt_k
        · exact hlt' i (Nat.lt_succ_iff.mpr (Nat.le_of_eq heq_k.symm))
        · exact hge i hlt_k
    · intro d₀
      rw [axisPass_succ, Nat.add_sub_assoc (le_fiberSum _ j x), fiberSum_sub_self]
      let P : (Fin n → α) → Prop := fun u ↦
        (∀ i : Fin n, k + 1 ≤ i.1 → u i = x i) ∧
          (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1 ∧ u i ≠ x i).card = d₀.succ.1
      have hsame : dctPrefix k (dctInit S R) d₀.succ x =
          ((S.filter P).filter fun u ↦ u j = x j).card := by
        rw [ih hk_le d₀.succ x]; congr 1; ext u; simp only [Finset.mem_filter, P]
        constructor
        · rintro ⟨huS, hge, hcard⟩
          have huj : u j = x j := hge j (le_refl k)
          rw [← card_filter_lt_succ_of_eq k hkn u x huj] at hcard
          exact ⟨⟨huS, fun i hi ↦ hge i (Nat.le_of_succ_le hi), hcard⟩, huj⟩
        · rintro ⟨⟨huS, hge, hcard⟩, huj⟩
          rw [card_filter_lt_succ_of_eq k hkn u x huj] at hcard
          refine ⟨huS, fun i hi ↦ ?_, hcard⟩
          rcases Nat.eq_or_lt_of_le hi with heq_k | hlt_k
          · exact (Fin.ext heq_k.symm : i = j) ▸ huj
          · exact hge i hlt_k
      have hdiff_b : ∀ b ∈ Finset.univ.erase (x j),
          dctPrefix k (dctInit S R) d₀.castSucc (Function.update x j b) =
            ((S.filter P).filter fun u ↦ u j = b).card := by
        intro b hb
        have hbx : b ≠ x j := (Finset.mem_erase.mp hb).1
        rw [ih hk_le d₀.castSucc (Function.update x j b)]; congr 1; ext u
        simp only [Finset.mem_filter, P, Fin.val_castSucc, Fin.val_succ]
        have hne_j : ∀ {i : Fin n}, i.1 ≠ k → i ≠ j :=
          fun hne h ↦ hne (congrArg Fin.val h)
        have hlt_eq (u' : Fin n → α) :
            (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ u' i ≠ Function.update x j b i) =
              (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ u' i ≠ x i) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr_right fun hi ↦ ?_
          rw [Function.update_of_ne (hne_j (Nat.ne_of_lt hi))]
        constructor
        · rintro ⟨huS, hge, hcard⟩
          have huj : u j = b := by simpa [Function.update_self] using hge j (le_refl k)
          rw [hlt_eq u] at hcard
          have hcard' : (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1 ∧ u i ≠ x i).card =
              d₀.1 + 1 := by
            rw [card_filter_lt_succ_of_ne k hkn u x (huj ▸ hbx), hcard]
          refine ⟨⟨huS, fun i hi ↦ ?_, hcard'⟩, huj⟩
          rw [← Function.update_of_ne (hne_j (by omega)) (v := b) x]
          exact hge i (Nat.le_of_succ_le hi)
        · rintro ⟨⟨huS, hge, hcard⟩, huj⟩
          rw [card_filter_lt_succ_of_ne k hkn u x (huj ▸ hbx)] at hcard
          rw [hlt_eq u]
          refine ⟨huS, fun i hi ↦ ?_, Nat.succ.inj hcard⟩
          rcases Nat.eq_or_lt_of_le hi with heq_k | hlt_k
          · rw [(Fin.ext heq_k.symm : i = j), Function.update_self]; exact huj
          · rw [Function.update_of_ne (hne_j (by omega))]; exact hge i hlt_k
      have hsum_diff : (∑ b ∈ Finset.univ.erase (x j),
            dctPrefix k (dctInit S R) d₀.castSucc (Function.update x j b)) =
          ((S.filter P).filter fun u ↦ u j ≠ x j).card := by
        rw [Finset.sum_congr rfl hdiff_b]; symm
        have hmaps : Set.MapsTo (fun u : Fin n → α ↦ u j)
            ↑((S.filter P).filter fun u ↦ u j ≠ x j) ↑(Finset.univ.erase (x j)) := by
          intro u hu
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            and_true] at hu ⊢
          exact hu.2
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hbx : b ≠ x j := (Finset.mem_erase.mp hb).1
        congr 1; ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hu, _⟩, hub⟩ ↦ ⟨hu, hub⟩, fun ⟨hu, hub⟩ ↦ ⟨⟨hu, hub ▸ hbx⟩, hub⟩⟩
      rw [hsame, hsum_diff]
      exact Finset.card_filter_add_card_filter_not (fun u : Fin n → α ↦ u j = x j)

/-- After all `n` coordinate passes, entry `(d, x)` of `distanceCountTransform S R` equals
$N_d^S(x) = \#\{u \in S : d(x, u) = d\}$ for every `d : Fin (R + 1)` and `x : Fin n → α`. -/
theorem distanceCountTransform_eq_distanceCount {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Fin n → α)) (R : ℕ) (d : Fin (R + 1))
    (x : Fin n → α) : distanceCountTransform S R d x = distanceCount S d.1 x := by
  rw [distanceCountTransform_def, dctPrefix_spec S R (le_refl n) d x, distanceCount_def]
  congr 1; ext u; simp only [Finset.mem_filter]
  have hvac : ∀ i : Fin n, n ≤ i.1 → u i = x i := fun i hi ↦ (Nat.not_le_of_gt i.2 hi).elim
  have hdist : (Finset.univ.filter fun i : Fin n ↦ i.1 < n ∧ u i ≠ x i).card =
      hammingDist x u := by rw [hammingDist_comm, hammingDist]; congr 1; ext i; simp
  rw [hdist]
  exact ⟨fun ⟨huS, _, hc⟩ ↦ ⟨huS, hc⟩, fun ⟨huS, hc⟩ ↦ ⟨huS, hvac, hc⟩⟩

/-- Summing `distanceCountTransform S R d x` over `d : Fin (R + 1)` counts words in `S` within
Hamming distance `R` of `x`. -/
theorem sum_distanceCountTransform_eq_card_filter {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Fin n → α)) (R : ℕ) (x : Fin n → α) :
    ∑ d : Fin (R + 1), distanceCountTransform S R d x =
      (S.filter fun u ↦ hammingDist x u ≤ R).card := by
  simp_rw [distanceCountTransform_eq_distanceCount]
  exact sum_fin_distanceCount_eq_card_filter S R x

end PropositionDCT

/-! ### Operation count $\Theta(n R q^n)$ -/

section OperationCount

/-- Arithmetic operations per fiber and grade: `(q - 1)` additions for the fiber sum plus
`2 * q` update additions/subtractions. -/
def dctAdditionsPerFiberGrade (q : ℕ) : ℕ := (q - 1) + 2 * q

/-- Definitional expansion of `dctAdditionsPerFiberGrade`. -/
theorem dctAdditionsPerFiberGrade_def (q : ℕ) :
    dctAdditionsPerFiberGrade q = (q - 1) + 2 * q := by unfold dctAdditionsPerFiberGrade; rfl

/-- Pure additions per fiber and grade: `(q - 1)` additions for the fiber sum plus `q` additions
in the grade updates. -/
def dctPureAdditionsPerFiberGrade (q : ℕ) : ℕ := (q - 1) + q

/-- Definitional expansion of `dctPureAdditionsPerFiberGrade`. -/
theorem dctPureAdditionsPerFiberGrade_def (q : ℕ) :
    dctPureAdditionsPerFiberGrade q = (q - 1) + q := by unfold dctPureAdditionsPerFiberGrade; rfl

/-- Total arithmetic operations (`n` axes × `R` grades × `q ^ (n - 1)` fibers per axis ×
`(q - 1) + 2 * q` operations per fiber and grade). -/
def dctTotalOps (q n R : ℕ) : ℕ := n * R * q ^ (n - 1) * dctAdditionsPerFiberGrade q

/-- Definitional expansion of `dctTotalOps`. -/
theorem dctTotalOps_def (q n R : ℕ) :
    dctTotalOps q n R = n * R * q ^ (n - 1) * dctAdditionsPerFiberGrade q := by
  unfold dctTotalOps; rfl

private theorem theta_scale_bounds {q n R m k : ℕ} (hn : 1 ≤ n)
    (hlow : q ≤ m) (hhigh : m ≤ k * q) :
    n * R * q ^ n ≤ n * R * q ^ (n - 1) * m ∧
      n * R * q ^ (n - 1) * m ≤ k * (n * R * q ^ n) := by
  have hpow : q ^ n = q ^ (n - 1) * q := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow]; refine ⟨?_, ?_⟩
  · calc n * R * (q ^ (n - 1) * q) = n * R * q ^ (n - 1) * q := by ring
      _ ≤ n * R * q ^ (n - 1) * m := Nat.mul_le_mul_left _ hlow
  · calc n * R * q ^ (n - 1) * m ≤ n * R * q ^ (n - 1) * (k * q) := Nat.mul_le_mul_left _ hhigh
      _ = k * (n * R * (q ^ (n - 1) * q)) := by ring

/-- The total operation count of the distance-count transform satisfies the explicit
$\Theta(n R q^n)$ bounds `n * R * q ^ n ≤ dctTotalOps q n R ≤ 3 * (n * R * q ^ n)` whenever
`1 ≤ n` and `2 ≤ q`. -/
theorem dctTotalOps_theta {q n R : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    n * R * q ^ n ≤ dctTotalOps q n R ∧ dctTotalOps q n R ≤ 3 * (n * R * q ^ n) := by
  rw [dctTotalOps_def]
  exact theta_scale_bounds hn (by rw [dctAdditionsPerFiberGrade_def]; omega)
    (by rw [dctAdditionsPerFiberGrade_def]; omega)

/-- The pure addition count `n * R * q ^ (n - 1) * dctPureAdditionsPerFiberGrade q` satisfies
`n * R * q ^ n ≤ ... ≤ 2 * (n * R * q ^ n)` for `1 ≤ n` and `2 ≤ q`. -/
theorem dctPureAdditions_theta {q n R : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    n * R * q ^ n ≤ n * R * q ^ (n - 1) * dctPureAdditionsPerFiberGrade q ∧
      n * R * q ^ (n - 1) * dctPureAdditionsPerFiberGrade q ≤ 2 * (n * R * q ^ n) :=
  theta_scale_bounds hn (by rw [dctPureAdditionsPerFiberGrade_def]; omega)
    (by rw [dctPureAdditionsPerFiberGrade_def]; omega)

/-- `dctTotalOps` equals the product of the axis loop length, descending grade loop length,
number of off-axis fibers, and per-fiber-grade operations. -/
theorem dctTotalOps_eq_loop_product {n R : ℕ} (α : Type*) [Fintype α] :
    dctTotalOps (Fintype.card α) n R =
      (List.finRange n).length * (List.finRange R).reverse.length *
        Fintype.card (Fin (n - 1) → α) * dctAdditionsPerFiberGrade (Fintype.card α) := by
  rw [dctTotalOps_def]; simp [List.length_finRange, Fintype.card_pi]

end OperationCount

/-! ### Gain and loss applications (`sec:lns`) -/

section GainAndLoss

private theorem coverageCountFinset_eq_erase_add_ite {n : ℕ} {α : Type*} [DecidableEq α]
    {C : Finset (Fin n → α)} {c : Fin n → α} (hc : c ∈ C) (R : ℕ) (w : Fin n → α) :
    coverageCountFinset C R w =
      coverageCountFinset (C.erase c) R w + if hammingDist w c ≤ R then 1 else 0 := by
  rw [coverageCountFinset_def, coverageCountFinset_def]
  conv_lhs => rw [← Finset.insert_erase hc, Finset.filter_insert]
  split_ifs with hdist
  · rw [Finset.card_insert_of_notMem
      (fun h ↦ Finset.notMem_erase c C (Finset.mem_filter.mp h).1)]
  · simp

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- Gain $g(x)$: applying `distanceCountTransform` to the finset `uncovered` of words with
`cnt(w) = 0` and summing grades `0 ≤ d ≤ R` yields the number of uncovered words that a codeword
placed at `x` would newly cover. -/
theorem sum_distanceCount_uncovered_eq_gain (C : Finset (Fin n → α)) (R : ℕ) (x : Fin n → α) :
    let uncovered := Finset.univ.filter fun w : Fin n → α ↦ coverageCountFinset C R w = 0
    ∑ d : Fin (R + 1), distanceCountTransform uncovered R d x =
      (uncovered.filter fun w ↦ hammingDist w x ≤ R).card := by
  intro uncovered; rw [sum_distanceCountTransform_eq_card_filter]
  congr 1; ext w; simp [hammingDist_comm]

/-- Semantic equivalence for `g(x)`: the gain equals the exact number of words uncovered by `C`
that become covered after inserting `x` into `C`. -/
theorem sum_distanceCount_uncovered_eq_newlyCovered (C : Finset (Fin n → α)) (R : ℕ)
    (x : Fin n → α) :
    let uncovered := Finset.univ.filter fun w : Fin n → α ↦ coverageCountFinset C R w = 0
    ∑ d : Fin (R + 1), distanceCountTransform uncovered R d x =
      (Finset.univ.filter fun w : Fin n → α ↦
        coverageCountFinset C R w = 0 ∧ 0 < coverageCountFinset (insert x C) R w).card := by
  intro uncovered; rw [sum_distanceCount_uncovered_eq_gain]; congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, coverageCountFinset_pos_iff,
    Finset.mem_insert]
  refine ⟨fun ⟨hw0, hdist⟩ ↦ ⟨hw0, ⟨x, Or.inl rfl, hdist⟩⟩, ?_⟩
  rintro ⟨hw0, ⟨c, rfl | hcC, hdist⟩⟩
  · exact ⟨hw0, hdist⟩
  · have hpos : 0 < coverageCountFinset C R w := coverageCountFinset_pos_iff.mpr ⟨c, hcC, hdist⟩
    omega

/-- Loss $\ell(c)$: for any codeword `c ∈ C`, applying `distanceCountTransform` to the finset
`soleCovered` of words with `cnt(w) = 1` and summing grades `0 ≤ d ≤ R` yields the exact number
of words that deleting `c` from `C` uncovers. -/
theorem sum_distanceCount_soleCovered_eq_loss (C : Finset (Fin n → α)) (R : ℕ) {c : Fin n → α}
    (hc : c ∈ C) :
    let soleCovered := Finset.univ.filter fun w : Fin n → α ↦ coverageCountFinset C R w = 1
    ∑ d : Fin (R + 1), distanceCountTransform soleCovered R d c =
      (Finset.univ.filter fun w : Fin n → α ↦
        0 < coverageCountFinset C R w ∧ coverageCountFinset (C.erase c) R w = 0).card := by
  intro soleCovered; rw [sum_distanceCountTransform_eq_card_filter]; congr 1; ext w
  have hrel := coverageCountFinset_eq_erase_add_ite hc R w
  simp only [soleCovered, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hammingDist_comm]
  split_ifs at hrel with hdist
  · exact ⟨fun ⟨hw1, _⟩ ↦ by omega, fun ⟨_, hw0⟩ ↦ ⟨by omega, hdist⟩⟩
  · exact ⟨fun ⟨_, hbad⟩ ↦ (hdist hbad).elim, fun ⟨hpos, hw0⟩ ↦ by omega⟩

end GainAndLoss

end Papers.arxiv_2608_19872
