module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Optimal Non-Binary
   Single-Track Gray Code", arXiv:2607.13588 (v1), https://arxiv.org/abs/2607.13588v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13588.RecursiveLift
public import Papers.arxiv_2607_13588.CycleSplice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Newton Difference Grid, Coordinate Span, and Base Cycles for Recursive Lifting

This module develops the algebraic and combinatorial grid infrastructure for the general odd-prime
recursive seed-lifting theorem in Tuvi Etzion, *"Optimal Non-Binary Single-Track Gray Code"*
(`arXiv:2607.13588v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_13588.Grid`, `Papers.arxiv_2607_13588.LiftState`,
  `Papers.arxiv_2607_13588.evalLiftState`, `Papers.arxiv_2607_13588.liftAdj`:
  the `(Z, Y)` Newton parameter grid, lifted state `(g, i)`, lifted word evaluation, and unit
  Hamming-distance adjacency relation.
* `Papers.arxiv_2607_13588.newtonVec`, `Papers.arxiv_2607_13588.liftAdj_newton_jump`,
  `Papers.arxiv_2607_13588.liftAdj_fixed_step`:
  grid-shift vectors realizing single-coordinate Newton jumps and fixed-`(Z, Y)` transitions.
* `Papers.arxiv_2607_13588.evalFull`, `Papers.arxiv_2607_13588.InSpan`,
  `Papers.arxiv_2607_13588.ne_add_smul_evalAxis_of_inSpan`,
  `Papers.arxiv_2607_13588.eq_add_smul_evalAxis_inj`:
  injective Newton-basis parameterization, axis-span invariant, and disjointness of translates.
* `Papers.arxiv_2607_13588.zeroSlice_mem_of_nodup_length`,
  `Papers.arxiv_2607_13588.baseCycle`:
  pigeonhole coverage for the codimension-two slice `Z (L - 1) = 0, Y 0 (L - 1) = 0` and base
  cycle construction.
-/

public section

namespace Papers.arxiv_2607_13588

open InformationTheory.Coding

section GridHelpers

/-- Under `3 ≤ p`, `2 ≤ t`, and `4 ≤ p ^ (t - 1)`, the strict bound `t < p ^ (t - 1)` holds. -/
theorem lt_pow_pred_of_three_le {p t : ℕ} (hp : 3 ≤ p) (ht : 2 ≤ t) (hL4 : 4 ≤ p ^ (t - 1)) :
    t < p ^ (t - 1) := by
  rcases Nat.eq_or_lt_of_le ht with rfl | ht3
  · rw [show 2 - 1 = 1 by decide, pow_one] at hL4 ⊢; omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht3
    simp only [show m + 3 - 1 = m + 2 by omega]
    have hbase : ∀ k : ℕ, k + 3 < p ^ (k + 2) := fun k ↦ by
      induction k with
      | zero =>
        calc (3 : ℕ) < 9 := by decide
          _ = 3 ^ 2 := by decide
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
      | succ k ih =>
        calc k + 1 + 3 < 3 * (k + 3) := by omega
          _ ≤ p * p ^ (k + 2) := Nat.mul_le_mul hp (le_of_lt ih)
          _ = p ^ (k + 2 + 1) := by rw [← pow_succ']
    exact hbase m

/-- Over `ZMod p` with `3 ≤ p`, `(2 : ZMod p) ≠ 0`. -/
theorem zmod_two_ne_zero {p : ℕ} (hp3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Over `ZMod p` with `3 ≤ p`, `(1 : ZMod p) ≠ 2`. -/
theorem zmod_one_ne_two {p : ℕ} (hp3 : 3 ≤ p) : (1 : ZMod p) ≠ (2 : ZMod p) := by
  intro h
  have h1 : ((1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_one]
    linear_combination -h
  have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp h1
  have hle : p ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  omega

/-- Casting the domain length preserves `hammingDist`. -/
theorem hammingDist_cast {M N p : ℕ} (h : M = N) (f g : Fin N → ZMod p) :
    hammingDist (fun j : Fin M ↦ f (j.cast h)) (fun j : Fin M ↦ g (j.cast h)) =
      hammingDist f g := by
  subst h; rfl

/-- Necklace equality across `Fin.cast` preserves `Necklace.mk (sdsExtend p _)`. -/
theorem necklace_sdsExtend_cast_inj {p M N : ℕ} (h : M = N) (f g : Fin N → ZMod p)
    (heq : Necklace.mk (sdsExtend p (fun j : Fin M ↦ f (j.cast h))) =
      Necklace.mk (sdsExtend p (fun j : Fin M ↦ g (j.cast h)))) :
    Necklace.mk (sdsExtend p f) = Necklace.mk (sdsExtend p g) := by
  subst h; exact heq

/-- Flattening a list of `Nodup` pairwise-disjoint lists yields a `Nodup` list. -/
theorem nodup_flatten_of_nodup_and_disjoint {α : Type*} {l : List (List α)}
    (hn : ∀ b ∈ l, b.Nodup)
    (hpw : l.Pairwise fun b₁ b₂ ↦ ∀ x ∈ b₁, x ∉ b₂) : l.flatten.Nodup := by
  induction l with
  | nil => simp
  | cons b tl ih =>
    rw [List.flatten_cons, List.nodup_append]
    rw [List.pairwise_cons] at hpw
    refine ⟨hn b (by simp), ih (fun b' hb' ↦ hn b' (by simp [hb'])) hpw.2,
      fun x hx y hy heq ↦ ?_⟩
    subst heq
    obtain ⟨b', hb', hxb'⟩ := List.mem_flatten.mp hy
    exact hpw.1 b' hb' x hx hxb'

/-- Any pair `[⟨m, _⟩, ⟨m + 1, _⟩]` (`m + 1 < r`) is an infix of `List.finRange r`. -/
theorem finRange_infix_pair {r m : ℕ} (hm : m + 1 < r) :
    [⟨m, Nat.lt_of_succ_lt hm⟩, ⟨m + 1, hm⟩] <:+: List.finRange r := by
  have hm_len : m < (List.finRange r).length := by simp; omega
  have hm1_len : m + 1 < (List.finRange r).length := by simp [hm]
  have h1 : List.finRange r = (List.finRange r).take m ++ (List.finRange r).drop m :=
    (List.take_append_drop m (List.finRange r)).symm
  have hdrop1 : (List.finRange r).drop m =
      (List.finRange r)[m] :: (List.finRange r).drop (m + 1) :=
    List.drop_eq_getElem_cons hm_len
  have hdrop2 : (List.finRange r).drop (m + 1) =
      (List.finRange r)[m + 1] :: (List.finRange r).drop (m + 2) :=
    List.drop_eq_getElem_cons hm1_len
  have hg1 : (List.finRange r)[m] = ⟨m, Nat.lt_of_succ_lt hm⟩ := by simp
  have hg2 : (List.finRange r)[m + 1] = ⟨m + 1, hm⟩ := by simp
  refine ⟨(List.finRange r).take m, (List.finRange r).drop (m + 2), ?_⟩
  conv_rhs => rw [h1, hdrop1, hdrop2, hg1, hg2]
  simp [List.append_assoc]

/-- Any triple `[⟨a, _⟩, ⟨a + 1, _⟩, ⟨a + 2, _⟩]` (`a + 2 < r`) is an infix of
`List.finRange r`. -/
theorem finRange_infix_triple {r a : ℕ} (ha : a + 2 < r) :
    [⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨a + 2, ha⟩] <:+: List.finRange r := by
  have ha0 : a < (List.finRange r).length := by simp; omega
  have ha1 : a + 1 < (List.finRange r).length := by simp; omega
  have ha2 : a + 2 < (List.finRange r).length := by simp [ha]
  have h1 : List.finRange r = (List.finRange r).take a ++ (List.finRange r).drop a :=
    (List.take_append_drop a (List.finRange r)).symm
  have hdrop1 : (List.finRange r).drop a =
      (List.finRange r)[a] :: (List.finRange r).drop (a + 1) :=
    List.drop_eq_getElem_cons ha0
  have hdrop2 : (List.finRange r).drop (a + 1) =
      (List.finRange r)[a + 1] :: (List.finRange r).drop (a + 2) :=
    List.drop_eq_getElem_cons ha1
  have hdrop3 : (List.finRange r).drop (a + 2) =
      (List.finRange r)[a + 2] :: (List.finRange r).drop (a + 3) :=
    List.drop_eq_getElem_cons ha2
  have hg0 : (List.finRange r)[a] = ⟨a, by omega⟩ := by simp
  have hg1 : (List.finRange r)[a + 1] = ⟨a + 1, by omega⟩ := by simp
  have hg2 : (List.finRange r)[a + 2] = ⟨a + 2, ha⟩ := by simp
  refine ⟨(List.finRange r).take a, (List.finRange r).drop (a + 3), ?_⟩
  conv_rhs => rw [h1, hdrop1, hdrop2, hdrop3, hg0, hg1, hg2]
  simp [List.append_assoc]

/-- If cyclic neighbors `(X i, X (i + 1))` have Hamming distance `1`, two transitions changing
distinct coordinates `c₁ ≠ c₂` must occur at distinct indices `m₁ ≠ m₂`. -/
theorem hm_unique_coord {p L r : ℕ} {X : Fin r → Fin L → ZMod p} (hr : 0 < r)
    (hstep : ∀ i : Fin r,
      hammingDist (X i) (X ⟨(i.1 + 1) % r, Nat.mod_lt _ hr⟩) = 1)
    {m₁ m₂ : ℕ} (hm₁ : m₁ + 1 < r) (hm₂ : m₂ + 1 < r) {c₁ c₂ : Fin L} (hc : c₁ ≠ c₂)
    (h1 : X ⟨m₁, Nat.lt_of_succ_lt hm₁⟩ c₁ ≠ X ⟨m₁ + 1, hm₁⟩ c₁)
    (h2 : X ⟨m₂, Nat.lt_of_succ_lt hm₂⟩ c₂ ≠ X ⟨m₂ + 1, hm₂⟩ c₂) :
    m₁ ≠ m₂ := by
  intro heq
  subst heq
  have hfin1 : (⟨m₁, Nat.lt_of_succ_lt hm₁⟩ : Fin r) = ⟨m₁, Nat.lt_of_succ_lt hm₂⟩ := rfl
  have hfin2 : (⟨m₁ + 1, hm₁⟩ : Fin r) = ⟨m₁ + 1, hm₂⟩ := rfl
  have hdist : hammingDist (X ⟨m₁, Nat.lt_of_succ_lt hm₂⟩) (X ⟨m₁ + 1, hm₂⟩) = 1 := by
    have h := hstep ⟨m₁, Nat.lt_of_succ_lt hm₂⟩
    have hnext : (⟨(m₁ + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨m₁ + 1, hm₂⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hm₂)
    rwa [hnext] at h
  obtain ⟨c_uniq, hc_uniq⟩ := Finset.card_eq_one.mp (hdist : (Finset.univ.filter _).card = 1)
  have hc1_mem : c₁ ∈ Finset.univ.filter (fun c ↦
      X ⟨m₁, Nat.lt_of_succ_lt hm₂⟩ c ≠ X ⟨m₁ + 1, hm₂⟩ c) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  have hc2_mem : c₂ ∈ Finset.univ.filter (fun c ↦
      X ⟨m₁, Nat.lt_of_succ_lt hm₂⟩ c ≠ X ⟨m₁ + 1, hm₂⟩ c) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  rw [hc_uniq, Finset.mem_singleton] at hc1_mem hc2_mem
  exact hc (hc1_mem.trans hc2_mem.symm)

/-- When a coordinate `c ≠ L - 1` changes at an interior step outside `{a, a + 1}` and all
non-`{a, a + 1}` boundary values vanish on `c`, at least two distinct interior transitions
outside `{a, a + 1}` flip coordinate `c`. -/
theorem two_interior_edges_of_lt_last {p L r a : ℕ} (hr : a + 2 < r)
    {X : Fin r → Fin L → ZMod p} {step : ZMod p}
    (hX0 : X ⟨0, by omega⟩ = 0)
    (hXlast : ∀ c : Fin L, X ⟨r - 1, by omega⟩ c =
      if c.1 = L - 1 then ((p - 1 : ℕ) : ZMod p) else 0)
    (ha1 : ∀ c : Fin L, X ⟨a + 1, by omega⟩ c =
      X ⟨a, by omega⟩ c + if c.1 = L - 1 then step else 0)
    (ha2 : ∀ c : Fin L, X ⟨a + 2, hr⟩ c =
      X ⟨a + 1, by omega⟩ c + if c.1 = L - 1 then step else 0)
    (hcov : ∀ c : Fin L, ∃ (m : ℕ) (hm : m + 1 < r),
      m ≠ a ∧ m ≠ a + 1 ∧ X ⟨m, Nat.lt_of_succ_lt hm⟩ c ≠ X ⟨m + 1, hm⟩ c)
    {c : Fin L} (hc : c.1 ≠ L - 1) :
    ∃ (m₁ m₂ : ℕ) (hm₁ : m₁ + 1 < r) (hm₂ : m₂ + 1 < r),
      m₁ ≠ m₂ ∧ m₁ ≠ a ∧ m₁ ≠ a + 1 ∧ m₂ ≠ a ∧ m₂ ≠ a + 1 ∧
      X ⟨m₁, Nat.lt_of_succ_lt hm₁⟩ c ≠ X ⟨m₁ + 1, hm₁⟩ c ∧
      X ⟨m₂, Nat.lt_of_succ_lt hm₂⟩ c ≠ X ⟨m₂ + 1, hm₂⟩ c := by
  obtain ⟨m₁, hm₁, hm₁a, hm₁a1, hne₁⟩ := hcov c
  by_contra hall
  push Not at hall
  let f : ℕ → ZMod p := fun m ↦ if h : m < r then X ⟨m, h⟩ c else 0
  have htele := Finset.sum_range_sub f (r - 1)
  have hrhs : f (r - 1) - f 0 = 0 := by
    dsimp [f]
    rw [dite_eq_left (by omega : r - 1 < r), dite_eq_left (by omega : 0 < r),
      hXlast c, ite_eq_right_iff.mpr fun h ↦ absurd h hc, congrFun hX0 c, Pi.zero_apply, sub_self]
  rw [hrhs] at htele
  have hsingle : ∑ m ∈ Finset.range (r - 1), (f (m + 1) - f m) = f (m₁ + 1) - f m₁ := by
    refine Finset.sum_eq_single m₁ (fun m hm hne_m ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)
    have hm_lt : m + 1 < r := by have := Finset.mem_range.mp hm; omega
    dsimp [f]; rw [dite_eq_left hm_lt, dite_eq_left (Nat.lt_of_succ_lt hm_lt)]
    by_cases hma : m = a
    · subst hma; simp [ha1 c, hc]
    · by_cases hma1 : m = a + 1
      · subst hma1; simp [ha2 c, hc]
      · rw [hall m₁ m hm₁ hm_lt hne_m.symm hm₁a hm₁a1 hma hma1 hne₁, sub_self]
  rw [hsingle] at htele
  dsimp [f] at htele
  rw [dite_eq_left hm₁, dite_eq_left (Nat.lt_of_succ_lt hm₁)] at htele
  exact hne₁ (sub_eq_zero.mp htele).symm

end GridHelpers

section GridAndStates

/-- Parameter grid `(Z, Y)` for recursive polynomial-difference lifting of words of length `L`
over `ZMod p`. -/
abbrev Grid (p L : ℕ) :=
  (Fin L → ZMod p) × (Fin (p - 2) → Fin L → ZMod p)

/-- Lifted state pairing a grid point `(Z, Y) : Grid p L` with a seed index `i : Fin r`. -/
abbrev LiftState (p L r : ℕ) := Grid p L × Fin r

/-- Word evaluation `polyDiffLift p L Z Y (X i)` at a lifted state `((Z, Y), i)`. -/
def evalLiftState {p L r : ℕ} (X : Fin r → Fin L → ZMod p) (s : LiftState p L r) :
    Fin (p * L) → ZMod p :=
  polyDiffLift p L s.1.1 s.1.2 (X s.2)

/-- Defining equation for `evalLiftState`. -/
theorem evalLiftState_def {p L r : ℕ} (X : Fin r → Fin L → ZMod p) (s : LiftState p L r) :
    evalLiftState X s = polyDiffLift p L s.1.1 s.1.2 (X s.2) := by rfl

/-- Evaluation of `evalLiftState` at an explicit pair `(g, i)`. -/
@[simp]
theorem evalLiftState_apply {p L r : ℕ} (X : Fin r → Fin L → ZMod p) (g : Grid p L)
    (i : Fin r) : evalLiftState X (g, i) = polyDiffLift p L g.1 g.2 (X i) := by rfl

/-- Unit Hamming-distance adjacency on `LiftState p L r` with respect to `evalLiftState X`. -/
def liftAdj {p L r : ℕ} (X : Fin r → Fin L → ZMod p) (s₁ s₂ : LiftState p L r) : Prop :=
  hammingDist (evalLiftState X s₁) (evalLiftState X s₂) = 1

/-- Defining equation for `liftAdj`. -/
theorem liftAdj_def {p L r : ℕ} (X : Fin r → Fin L → ZMod p) (s₁ s₂ : LiftState p L r) :
    liftAdj X s₁ s₂ = (hammingDist (evalLiftState X s₁) (evalLiftState X s₂) = 1) := by rfl

/-- Symmetry of `liftAdj`. -/
theorem liftAdj_symm {p L r : ℕ} {X : Fin r → Fin L → ZMod p}
    {s₁ s₂ : LiftState p L r} (h : liftAdj X s₁ s₂) : liftAdj X s₂ s₁ := by
  rwa [liftAdj_def, hammingDist_comm]

/-- Translation of a lifted state by a grid offset `g : Grid p L`. -/
def shiftState {p L r : ℕ} (g : Grid p L) (s : LiftState p L r) : LiftState p L r :=
  (s.1 + g, s.2)

/-- Defining equation for `shiftState`. -/
theorem shiftState_def {p L r : ℕ} (g : Grid p L) (s : LiftState p L r) :
    shiftState g s = (s.1 + g, s.2) := by rfl

/-- Evaluation of `shiftState` on `(u, i)`. -/
@[simp]
theorem shiftState_apply {p L r : ℕ} (g u : Grid p L) (i : Fin r) :
    shiftState g (u, i) = (u + g, i) := by rfl

/-- Canonical projection normalizing the `Z`-component via `normLastZ`. -/
def stateProj {p L r : ℕ} (s : LiftState p L r) : Grid p L × Fin r :=
  ((normLastZ s.1.1, s.1.2), s.2)

/-- Defining equation for `stateProj`. -/
theorem stateProj_def {p L r : ℕ} (s : LiftState p L r) :
    stateProj s = ((normLastZ s.1.1, s.1.2), s.2) := by rfl

/-- Evaluation of `stateProj` on `(g, i)`. -/
@[simp]
theorem stateProj_apply {p L r : ℕ} (g : Grid p L) (i : Fin r) :
    stateProj (g, i) = ((normLastZ g.1, g.2), i) := by rfl

/-- When `g.1 ⟨L - 1, _⟩ = 0`, `stateProj (g, i) = (g, i)`. -/
theorem stateProj_shift_zero_last {p L r : ℕ} (hL : 0 < L) {g : Grid p L}
    (hg : g.1 ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0) (i : Fin r) :
    stateProj ((g, i) : LiftState p L r) = (g, i) := by
  simp [normLastZ_eq_self_of_last_zero hL hg]

/-- If `X ⟨0, hr⟩ = 0`, then `evalLiftState X (0, ⟨0, hr⟩) = 0`. -/
theorem evalLiftState_zero_zero {p L r : ℕ} (hr : 0 < r) {X : Fin r → Fin L → ZMod p}
    (hX0 : ∀ c : Fin L, X ⟨0, hr⟩ c = 0) :
    evalLiftState X ((0 : Grid p L), ⟨0, hr⟩) = 0 := by
  ext j; rw [evalLiftState_apply, polyDiffLift_apply]
  by_cases hL : 0 < L
  · simp [hL, hX0]
  · simp [hL]

private lemma evalLiftState_sub_shiftState {p L r : ℕ} (X : Fin r → Fin L → ZMod p)
    (dg : Grid p L) (s₁ s₂ : LiftState p L r) :
    evalLiftState X (shiftState dg s₂) - evalLiftState X (shiftState dg s₁) =
      evalLiftState X s₂ - evalLiftState X s₁ := by
  dsimp [evalLiftState, shiftState]
  rw [polyDiffLift_sub, polyDiffLift_sub, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- Grid translation `shiftState dg` preserves `liftAdj X`. -/
theorem liftAdj_shiftState_iff {p L r : ℕ} (X : Fin r → Fin L → ZMod p)
    (dg : Grid p L) (s₁ s₂ : LiftState p L r) :
    liftAdj X (shiftState dg s₁) (shiftState dg s₂) ↔ liftAdj X s₁ s₂ := by
  have hsub := evalLiftState_sub_shiftState X dg s₁ s₂
  change (Finset.univ.filter (fun j ↦ evalLiftState X (shiftState dg s₁) j ≠
      evalLiftState X (shiftState dg s₂) j)).card = 1 ↔
    (Finset.univ.filter (fun j ↦ evalLiftState X s₁ j ≠ evalLiftState X s₂ j)).card = 1
  suffices hset : Finset.univ.filter (fun j ↦ evalLiftState X (shiftState dg s₁) j ≠
      evalLiftState X (shiftState dg s₂) j) =
      Finset.univ.filter (fun j ↦ evalLiftState X s₁ j ≠ evalLiftState X s₂ j) by rw [hset]
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hj := congrFun hsub j; rw [Pi.sub_apply, Pi.sub_apply] at hj
  rw [ne_comm, ← sub_ne_zero, hj, sub_ne_zero, ne_comm]

/-- Mapping `shiftState dg` over a valid `liftAdj X`-cycle yields a valid `liftAdj X`-cycle. -/
theorem isValidCycle_map_shiftState {p L r : ℕ} {X : Fin r → Fin L → ZMod p}
    (dg : Grid p L) {C : List (LiftState p L r)} (hC : IsValidCycle (liftAdj X) C) :
    IsValidCycle (liftAdj X) (C.map (shiftState dg)) := by
  rw [isValidCycle_iff] at hC ⊢
  obtain ⟨hne, hch, hwrap⟩ := hC
  refine ⟨by simp [hne], ?_, ?_⟩
  · rw [List.isChain_map]
    exact hch.imp fun _ _ h ↦ (liftAdj_shiftState_iff X dg _ _).mpr h
  · rw [List.getLast_map, List.head_map]
    exact (liftAdj_shiftState_iff X dg _ _).mpr hwrap

/-- Newton basis vector in `Grid p L` isolating block `k₀` and coordinate `c` with scalar
weight `α : ZMod p`. -/
def newtonVec (p L k₀ : ℕ) (c : Fin L) (α : ZMod p) : Grid p L :=
  (Pi.single c (newtonBlockZ k₀ α), fun s ↦ Pi.single c (newtonBlockY k₀ α s))

/-- Defining equation for `newtonVec`. -/
theorem newtonVec_def (p L k₀ : ℕ) (c : Fin L) (α : ZMod p) :
    newtonVec p L k₀ c α =
      (Pi.single c (newtonBlockZ k₀ α), fun s ↦ Pi.single c (newtonBlockY k₀ α s)) := by rfl

/-- First (`Z`) component of `newtonVec`. -/
@[simp]
theorem newtonVec_fst (p L k₀ : ℕ) (c : Fin L) (α : ZMod p) :
    (newtonVec p L k₀ c α).1 = Pi.single c (newtonBlockZ k₀ α) := by rfl

/-- Second (`Y`) component of `newtonVec`. -/
@[simp]
theorem newtonVec_snd (p L k₀ : ℕ) (c : Fin L) (α : ZMod p) :
    (newtonVec p L k₀ c α).2 = fun s ↦ Pi.single c (newtonBlockY k₀ α s) := by rfl

/-- Scalar linearity of `newtonVec`. -/
theorem newtonVec_smul {p L k₀ : ℕ} (c : Fin L) (a α : ZMod p) :
    newtonVec p L k₀ c (a * α) = a • newtonVec p L k₀ c α := by
  refine Prod.ext (funext fun c' ↦ ?_) (funext fun s ↦ funext fun c' ↦ ?_)
  · dsimp [newtonVec]; by_cases h : c' = c <;> simp [h]
  · dsimp [newtonVec]; by_cases h : c' = c <;> simp [h]

/-- Negation equivariance of `newtonVec`. -/
theorem newtonVec_neg {p L k₀ : ℕ} (c : Fin L) (α : ZMod p) :
    newtonVec p L k₀ c (-α) = -newtonVec p L k₀ c α := by
  refine Prod.ext (funext fun c' ↦ ?_) (funext fun s ↦ funext fun c' ↦ ?_)
  · dsimp [newtonVec]; by_cases h : c' = c <;> simp [h]
  · dsimp [newtonVec]; by_cases h : c' = c <;> simp [h]

/-- A single-coordinate transition `X i₁ → X i₂` at `c` lifts along `newtonVec p L k₀ c α`
(`α = X i₂ c - X i₁ c`) to a `liftAdj X`-step flipping only position `k₀ * L + c.1`. -/
theorem liftAdj_newton_jump {p L r k₀ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hL : 0 < L) (hk₀ : k₀ < p - 1) {X : Fin r → Fin L → ZMod p}
    {i₁ i₂ : Fin r} {c : Fin L} (hdist : hammingDist (X i₁) (X i₂) = 1) (hne : X i₁ c ≠ X i₂ c)
    (g : Grid p L) :
    let α := X i₂ c - X i₁ c
    let s₁ : LiftState p L r := (g, i₁)
    let s₂ : LiftState p L r := (g + newtonVec p L k₀ c α, i₂)
    let j : Fin (p * L) := ⟨k₀ * L + c.1, by
      calc k₀ * L + c.1 < (k₀ + 1) * L := by rw [Nat.succ_mul]; linarith [c.2]
        _ ≤ p * L := Nat.mul_le_mul_right L (by omega)⟩
    liftAdj X s₁ s₂ ∧ evalLiftState X s₁ j ≠ evalLiftState X s₂ j := by
  obtain ⟨hsubX, hα⟩ := sub_eq_single_of_hammingDist_eq_one hdist hne
  intro α s₁ s₂ j
  have hsub : evalLiftState X s₂ - evalLiftState X s₁ = Pi.single j α := by
    dsimp [evalLiftState, s₁, s₂, α, newtonVec]
    rw [polyDiffLift_sub, add_sub_cancel_left, add_sub_cancel_left, hsubX]
    exact polyDiffLift_newton_step hp hp3 hL hk₀ c (X i₂ c - X i₁ c)
  exact hammingDist_eq_one_of_sub_eq_single hsub hα

/-- Fixing `g : Grid p L` while changing `X i₁ → X i₂` (`hammingDist = 1`) gives a `liftAdj X`
step. -/
theorem liftAdj_fixed_step {p L r : ℕ} (hp3 : 3 ≤ p) (hL : 0 < L)
    {X : Fin r → Fin L → ZMod p} {i₁ i₂ : Fin r}
    (hdist : hammingDist (X i₁) (X i₂) = 1) (g : Grid p L) :
    liftAdj X (g, i₁) (g, i₂) := by
  have hdist' : (Finset.univ.filter (fun c : Fin L ↦ X i₁ c ≠ X i₂ c)).card = 1 := hdist
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdist'
  have hne : X i₁ c ≠ X i₂ c :=
    (Finset.mem_filter.mp (by simp [hc] : c ∈ Finset.univ.filter (fun q ↦ X i₁ q ≠ X i₂ q))).2
  obtain ⟨hsubX, hα⟩ := sub_eq_single_of_hammingDist_eq_one hdist hne
  have hsub0 : evalLiftState X (0, i₂) - evalLiftState X (0, i₁) =
      Pi.single ⟨(p - 1) * L + c.1, by
        calc (p - 1) * L + c.1 < ((p - 1) + 1) * L := by rw [Nat.succ_mul]; linarith [c.2]
          _ = p * L := by rw [Nat.sub_add_cancel (by omega)]⟩ (X i₂ c - X i₁ c) := by
    dsimp [evalLiftState]
    rw [polyDiffLift_sub, sub_self, sub_self, hsubX]
    exact polyDiffLift_fixed_step hp3 hL c _
  have hadj0 : liftAdj X (0, i₁) (0, i₂) :=
    (hammingDist_eq_one_of_sub_eq_single hsub0 hα).1
  simpa [shiftState] using (liftAdj_shiftState_iff X g (0, i₁) (0, i₂)).mpr hadj0

end GridAndStates

section SpanAndCoverage

private lemma fst_finset_sum {α β γ : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset γ) (f : γ → α × β) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private lemma snd_finset_sum {α β γ : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset γ) (f : γ → α × β) : (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- Linear combination of the `(L - 1) + (p - 2) * L` Newton basis vectors spanning all grid
points `g : Grid p L` with `g.1 (L - 1) = 0`. -/
def evalFull {p L : ℕ} (a : Fin (L - 1) → ZMod p)
    (b : Fin (p - 2) → Fin L → ZMod p) : Grid p L :=
  (∑ c : Fin (L - 1), a c • newtonVec p L 0 (c.castLE (Nat.sub_le L 1)) 1) +
    ∑ s₀ : Fin (p - 2), ∑ c : Fin L, b s₀ c • newtonVec p L (s₀.1 + 1) c 1

/-- Defining equation for `evalFull`. -/
theorem evalFull_def {p L : ℕ} (a : Fin (L - 1) → ZMod p)
    (b : Fin (p - 2) → Fin L → ZMod p) :
    evalFull a b =
      (∑ c : Fin (L - 1), a c • newtonVec p L 0 (c.castLE (Nat.sub_le L 1)) 1) +
        ∑ s₀ : Fin (p - 2), ∑ c : Fin L, b s₀ c • newtonVec p L (s₀.1 + 1) c 1 := by rfl

/-- Additivity of `evalFull`. -/
theorem evalFull_add {p L : ℕ} (a₁ a₂ : Fin (L - 1) → ZMod p)
    (b₁ b₂ : Fin (p - 2) → Fin L → ZMod p) :
    evalFull (a₁ + a₂) (b₁ + b₂) = evalFull a₁ b₁ + evalFull a₂ b₂ := by
  dsimp [evalFull]
  simp only [add_smul, Finset.sum_add_distrib]
  abel

/-- Subtraction equivariance of `evalFull`. -/
theorem evalFull_sub {p L : ℕ} (a₁ a₂ : Fin (L - 1) → ZMod p)
    (b₁ b₂ : Fin (p - 2) → Fin L → ZMod p) :
    evalFull (a₁ - a₂) (b₁ - b₂) = evalFull a₁ b₁ - evalFull a₂ b₂ := by
  dsimp [evalFull]
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

/-- Coordinate formula for `(evalFull a b).1`. -/
theorem evalFull_fst_sum {p L : ℕ} (a : Fin (L - 1) → ZMod p)
    (b : Fin (p - 2) → Fin L → ZMod p) (c' : Fin L) :
    (evalFull a b).1 c' =
      ∑ c : Fin (L - 1),
        a c * (Pi.single (c.castLE (Nat.sub_le L 1)) (1 : ZMod p) : Fin L → ZMod p) c' := by
  dsimp [evalFull]
  rw [fst_finset_sum, fst_finset_sum, Finset.sum_apply, Finset.sum_apply]
  have h2 :
      (∑ x : Fin (p - 2),
        (∑ c : Fin L, b x c • newtonVec p L (x.1 + 1) c 1).1 c') = 0 := by
    refine Finset.sum_eq_zero fun s₀ _ ↦ ?_
    rw [fst_finset_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    change b s₀ c * (Pi.single c (newtonBlockZ (s₀.1 + 1) (1 : ZMod p)) : Fin L → ZMod p) c' = 0
    simp
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change a c * (Pi.single (c.castLE (Nat.sub_le L 1)) (newtonBlockZ 0 (1 : ZMod p)) :
    Fin L → ZMod p) c' = _
  simp

/-- Vanishing of `(evalFull a b).1` at coordinate `L - 1`. -/
theorem evalFull_fst_last {p L : ℕ} (hL : 0 < L) (a : Fin (L - 1) → ZMod p)
    (b : Fin (p - 2) → Fin L → ZMod p) :
    (evalFull a b).1 ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0 := by
  rw [evalFull_fst_sum]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hne : (⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L) ≠ c.castLE (Nat.sub_le L 1) :=
    fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega
  simp [Pi.single_eq_of_ne hne]

/-- Extraction of `a c` from `(evalFull a b).1 (c.castLE _)`. -/
theorem evalFull_fst_castLE {p L : ℕ} (a : Fin (L - 1) → ZMod p)
    (b : Fin (p - 2) → Fin L → ZMod p) (c : Fin (L - 1)) :
    (evalFull a b).1 (c.castLE (Nat.sub_le L 1)) = a c := by
  rw [evalFull_fst_sum, Finset.sum_eq_single c]
  · simp
  · intro c' _ hne
    have hne' : c.castLE (Nat.sub_le L 1) ≠ c'.castLE (Nat.sub_le L 1) :=
      (Fin.castLE_injective (Nat.sub_le L 1)).ne hne.symm
    simp [Pi.single_eq_of_ne hne']
  · intro hnot; exact absurd (Finset.mem_univ c) hnot

/-- Coordinate formula for `(evalFull a b).2`. -/
theorem evalFull_snd_sum {p L : ℕ} (a : Fin (L - 1) → ZMod p)
    (b : Fin (p - 2) → Fin L → ZMod p) (s : Fin (p - 2)) (c' : Fin L) :
    (evalFull a b).2 s c' =
      (∑ c : Fin (L - 1),
        a c * (Pi.single (c.castLE (Nat.sub_le L 1))
          (newtonBlockY 0 (1 : ZMod p) s) : Fin L → ZMod p) c') +
      ∑ s₀ : Fin (p - 2), ∑ c : Fin L,
        b s₀ c * (Pi.single c (newtonBlockY (s₀.1 + 1) (1 : ZMod p) s) : Fin L → ZMod p) c' := by
  dsimp [evalFull]
  rw [snd_finset_sum, snd_finset_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [snd_finset_sum, Finset.sum_apply, Finset.sum_apply]
  rfl

/-- Extraction of `b ⟨0, _⟩ ⟨L - 1, _⟩` from `(evalFull a b).2 ⟨0, _⟩ ⟨L - 1, _⟩`. -/
theorem evalFull_snd_zero_last {p L : ℕ} (hp3 : 3 ≤ p) (hL : 0 < L)
    (a : Fin (L - 1) → ZMod p) (b : Fin (p - 2) → Fin L → ZMod p) :
    (evalFull a b).2 ⟨0, by omega⟩ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ =
      b ⟨0, by omega⟩ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ := by
  rw [evalFull_snd_sum]
  set lastC : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  have h1 : (∑ c : Fin (L - 1),
      a c * (Pi.single (c.castLE (Nat.sub_le L 1))
        (newtonBlockY 0 (1 : ZMod p) ⟨0, by omega⟩) : Fin L → ZMod p) lastC) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      have hne : lastC ≠ c.castLE (Nat.sub_le L 1) :=
        fun heq ↦ by have := congrArg Fin.val heq; simp [lastC] at this; omega
      simp [Pi.single_eq_of_ne hne]
  rw [h1, zero_add, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (p - 2))]
  · rw [Finset.sum_eq_single lastC]
    · have hself : newtonBlockY ((⟨0, by omega⟩ : Fin (p - 2)).1 + 1) (1 : ZMod p)
          ⟨0, by omega⟩ = 1 := newtonBlockY_self 1 ⟨0, by omega⟩
      simp only [hself, Pi.single_eq_same, mul_one]
    · intro c' _ hne; simp [Pi.single_eq_of_ne hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ lastC) hnot
  · intro s₀ _ hne
    refine Finset.sum_eq_zero fun c' _ ↦ ?_
    have hs₀_pos : 0 < s₀.1 := by
      by_contra h0
      exact hne (Fin.ext (by dsimp only; omega))
    have hlt : (⟨0, by omega⟩ : Fin (p - 2)).1 + 1 < s₀.1 + 1 := by dsimp; omega
    have h0 : newtonBlockY (s₀.1 + 1) (1 : ZMod p) ⟨0, by omega⟩ = 0 :=
      newtonBlockY_eq_zero_of_lt 1 hlt
    by_cases hcc : c' = lastC <;> simp [hcc, h0]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- `evalFull a b = 0` if and only if `a = 0 ∧ b = 0`. -/
theorem evalFull_eq_zero_iff {p L : ℕ} {a : Fin (L - 1) → ZMod p}
    {b : Fin (p - 2) → Fin L → ZMod p} :
    evalFull a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : a = 0 := funext fun c ↦ by
      have h1 := congrFun (congrArg Prod.fst h) (c.castLE (Nat.sub_le L 1))
      simpa [evalFull_fst_castLE] using h1
    subst ha
    have hb_ind : ∀ k : ℕ, ∀ hk : k < p - 2, ∀ c : Fin L, b ⟨k, hk⟩ c = 0 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk c
        have hy := congrFun (congrFun (congrArg Prod.snd h) ⟨k, hk⟩) c
        rw [evalFull_snd_sum] at hy
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hy
        have hsum_s :
            (∑ s₀ : Fin (p - 2), ∑ c' : Fin L,
              b s₀ c' * (Pi.single c' (newtonBlockY (s₀.1 + 1) 1 ⟨k, hk⟩) :
                Fin L → ZMod p) c) =
              b ⟨k, hk⟩ c := by
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · rw [Finset.sum_eq_single c]
            · rw [show (⟨k, hk⟩ : Fin (p - 2)).1 + 1 = (⟨k, hk⟩ : Fin (p - 2)).1 + 1 from rfl,
                newtonBlockY_self]
              simp
            · intro c' _ hne; simp [Pi.single_eq_of_ne hne.symm]
            · intro hnot; exact absurd (Finset.mem_univ c) hnot
          · intro s₀ _ hne
            rcases Nat.lt_trichotomy s₀.1 k with hlt | heq | hgt
            · refine Finset.sum_eq_zero fun c' _ ↦ ?_
              have hfin : s₀ = ⟨s₀.1, s₀.2⟩ := rfl
              rw [hfin, ih s₀.1 hlt s₀.2 c', zero_mul]
            · exact absurd (Fin.ext heq) hne
            · refine Finset.sum_eq_zero fun c' _ ↦ ?_
              have h0 : newtonBlockY (s₀.1 + 1) (1 : ZMod p) ⟨k, hk⟩ = 0 :=
                newtonBlockY_eq_zero_of_lt 1 (by dsimp; omega)
              by_cases hcc : c' = c <;> simp [hcc, h0]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rwa [hsum_s] at hy
    refine ⟨rfl, funext fun s₀ ↦ funext fun c ↦ hb_ind s₀.1 s₀.2 c⟩
  · rintro ⟨rfl, rfl⟩; dsimp [evalFull]; simp

/-- Injectivity of `evalFull`. -/
theorem evalFull_injective {p L : ℕ} {a₁ a₂ : Fin (L - 1) → ZMod p}
    {b₁ b₂ : Fin (p - 2) → Fin L → ZMod p}
    (heq : evalFull a₁ b₁ = evalFull a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hsub : evalFull (a₁ - a₂) (b₁ - b₂) = 0 := by
    rw [evalFull_sub]; exact sub_eq_zero.mpr heq
  obtain ⟨ha, hb⟩ := evalFull_eq_zero_iff.mp hsub
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩

/-- Admissible coordinate axes `(k₀, c)` in the spanning set: either `k₀ = 0, c < L - 1` or
`1 ≤ k₀ < p - 1`. -/
def isValidAxis (p L : ℕ) (ax : ℕ × Fin L) : Prop :=
  (ax.1 = 0 ∧ ax.2.1 < L - 1) ∨ (1 ≤ ax.1 ∧ ax.1 < p - 1)

/-- Defining equation for `isValidAxis`. -/
theorem isValidAxis_def (p L : ℕ) (ax : ℕ × Fin L) :
    isValidAxis p L ax =
      ((ax.1 = 0 ∧ ax.2.1 < L - 1) ∨ (1 ≤ ax.1 ∧ ax.1 < p - 1)) := by rfl

/-- Unit Newton basis grid vector along axis `ax`. -/
def evalAxis {p L : ℕ} (ax : ℕ × Fin L) : Grid p L :=
  newtonVec p L ax.1 ax.2 1

/-- Defining equation for `evalAxis`. -/
theorem evalAxis_def {p L : ℕ} (ax : ℕ × Fin L) :
    evalAxis ax = newtonVec p L ax.1 ax.2 (1 : ZMod p) := by rfl

private def axisA {p L : ℕ} (ax : ℕ × Fin L) : Fin (L - 1) → ZMod p :=
  if ax.1 = 0 then if h : ax.2.1 < L - 1 then Pi.single ⟨ax.2.1, h⟩ 1 else 0 else 0

private def axisB {p L : ℕ} (ax : ℕ × Fin L) : Fin (p - 2) → Fin L → ZMod p :=
  match ax.1 with
  | 0 => 0
  | s + 1 => if h : s < p - 2 then fun s' ↦ if s' = ⟨s, h⟩ then Pi.single ax.2 1 else 0 else 0

private lemma evalFull_axisAB {p L : ℕ} (ax : ℕ × Fin L) (hvalid : isValidAxis p L ax) :
    evalFull (p := p) (L := L) (axisA ax) (axisB ax) = evalAxis ax := by
  rcases ax with ⟨k₀, c⟩
  rcases hvalid with ⟨rfl, hc⟩ | ⟨hk1, hk2⟩
  · dsimp [evalFull, axisA, axisB, evalAxis]
    simp only [hc, ↓reduceDIte, zero_smul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single ⟨c.1, hc⟩]
    · have hcast : (⟨c.1, hc⟩ : Fin (L - 1)).castLE (Nat.sub_le L 1) = c := Fin.ext rfl
      simp [hcast]
    · intro c' _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀ ≠ 0)
    have hs : s < p - 2 := by omega
    dsimp [evalFull, axisA, axisB, evalAxis]
    simp only [zero_smul, Finset.sum_const_zero, zero_add, hs, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨s, hs⟩]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact absurd (Finset.mem_univ c) hnot
    · intro s' _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Extract the coordinate corresponding to axis `ax` from `(a, b)`. -/
def evalCoord {p L : ℕ} (ax : ℕ × Fin L) (a : Fin (L - 1) → ZMod p)
    (b : Fin (p - 2) → Fin L → ZMod p) : ZMod p :=
  match ax.1 with
  | 0 => if h : ax.2.1 < L - 1 then a ⟨ax.2.1, h⟩ else 0
  | s + 1 => if h : s < p - 2 then b ⟨s, h⟩ ax.2 else 0

/-- Defining equation for `evalCoord`. -/
theorem evalCoord_def {p L : ℕ} (ax : ℕ × Fin L) (a : Fin (L - 1) → ZMod p)
    (b : Fin (p - 2) → Fin L → ZMod p) :
    evalCoord ax a b =
      match ax.1 with
      | 0 => if h : ax.2.1 < L - 1 then a ⟨ax.2.1, h⟩ else 0
      | s + 1 => if h : s < p - 2 then b ⟨s, h⟩ ax.2 else 0 := by rfl

private lemma evalCoord_add {p L : ℕ} (ax : ℕ × Fin L)
    (a₁ a₂ : Fin (L - 1) → ZMod p) (b₁ b₂ : Fin (p - 2) → Fin L → ZMod p) :
    evalCoord ax (a₁ + a₂) (b₁ + b₂) = evalCoord ax a₁ b₁ + evalCoord ax a₂ b₂ := by
  rcases ax with ⟨k₀, c⟩
  cases k₀ with
  | zero => dsimp [evalCoord]; split_ifs <;> simp
  | succ s => dsimp [evalCoord]; split_ifs <;> simp

private lemma evalCoord_sub {p L : ℕ} (ax : ℕ × Fin L)
    (a₁ a₂ : Fin (L - 1) → ZMod p) (b₁ b₂ : Fin (p - 2) → Fin L → ZMod p) :
    evalCoord ax (a₁ - a₂) (b₁ - b₂) = evalCoord ax a₁ b₁ - evalCoord ax a₂ b₂ := by
  rcases ax with ⟨k₀, c⟩
  cases k₀ with
  | zero => dsimp [evalCoord]; split_ifs <;> simp
  | succ s => dsimp [evalCoord]; split_ifs <;> simp

private lemma evalCoord_smul {p L : ℕ} (ax : ℕ × Fin L) (α : ZMod p)
    (a : Fin (L - 1) → ZMod p) (b : Fin (p - 2) → Fin L → ZMod p) :
    evalCoord ax (fun c ↦ α * a c) (fun s c ↦ α * b s c) = α * evalCoord ax a b := by
  rcases ax with ⟨k₀, c⟩
  cases k₀ with
  | zero => dsimp [evalCoord]; split_ifs <;> simp
  | succ s => dsimp [evalCoord]; split_ifs <;> simp

private lemma evalCoord_axisAB_self {p L : ℕ} (ax : ℕ × Fin L) (hvalid : isValidAxis p L ax) :
    evalCoord ax (axisA (p := p) (L := L) ax) (axisB (p := p) (L := L) ax) = 1 := by
  rcases ax with ⟨k₀, c⟩
  rcases hvalid with ⟨rfl, hc⟩ | ⟨hk1, hk2⟩
  · simp [evalCoord, axisA, hc]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀ ≠ 0)
    have hs : s < p - 2 := by omega
    simp [evalCoord, axisB, hs]

/-- Predicate asserting that `v : Grid p L` lies in the span of the Newton basis axes in `done`. -/
def InSpan {p L : ℕ} (done : List (ℕ × Fin L)) (v : Grid p L) : Prop :=
  ∃ (a : Fin (L - 1) → ZMod p) (b : Fin (p - 2) → Fin L → ZMod p),
    v = evalFull a b ∧
    ∀ ax : ℕ × Fin L, isValidAxis p L ax → ax ∉ done → evalCoord ax a b = 0

/-- Defining equation for `InSpan`. -/
theorem inSpan_def {p L : ℕ} (done : List (ℕ × Fin L)) (v : Grid p L) :
    InSpan done v =
      (∃ (a : Fin (L - 1) → ZMod p) (b : Fin (p - 2) → Fin L → ZMod p),
        v = evalFull a b ∧
        ∀ ax : ℕ × Fin L, isValidAxis p L ax → ax ∉ done → evalCoord ax a b = 0) := by rfl

/-- Zero always belongs to `InSpan done`. -/
theorem zero_inSpan {p L : ℕ} (done : List (ℕ × Fin L)) :
    InSpan (p := p) (L := L) done 0 :=
  ⟨0, 0, by rw [eq_comm, evalFull_eq_zero_iff]; exact ⟨rfl, rfl⟩, fun ⟨k, c⟩ _ _ ↦ by
    cases k <;> simp [evalCoord]⟩

/-- Adding `α • evalAxis ax` extends `InSpan done` to `InSpan (ax :: done)`. -/
theorem add_smul_evalAxis_inSpan {p L : ℕ} {done : List (ℕ × Fin L)} {v : Grid p L}
    {ax : ℕ × Fin L} (hv : InSpan done v) (hvalid : isValidAxis p L ax) (α : ZMod p) :
    InSpan (ax :: done) (v + α • evalAxis ax) := by
  obtain ⟨a, b, rfl, hzero⟩ := hv
  refine ⟨fun c ↦ a c + α * axisA ax c, fun s c ↦ b s c + α * axisB ax s c, ?_, ?_⟩
  · change evalFull a b + α • evalAxis ax =
      evalFull (a + fun c ↦ α * axisA ax c) (b + fun s c ↦ α * axisB ax s c)
    rw [evalFull_add, ← evalFull_axisAB ax hvalid]
    dsimp [evalFull]
    simp only [smul_add, Finset.smul_sum, smul_smul]
  · intro ax' hvalid' hnot
    have hne : ax' ≠ ax := fun h ↦ hnot (by simp [h])
    have hndone : ax' ∉ done := fun h ↦ hnot (by simp [h])
    change evalCoord ax' (a + fun c ↦ α * axisA ax c) (b + fun s c ↦ α * axisB ax s c) = 0
    rw [evalCoord_add, evalCoord_smul, hzero ax' hvalid' hndone, zero_add]
    rcases ax with ⟨k₀, c⟩; rcases ax' with ⟨k₀', c'⟩
    rcases hvalid with ⟨rfl, hc⟩ | ⟨hk1, hk2⟩
    · cases k₀' with
      | zero =>
        dsimp [evalCoord, axisA]
        split_ifs with hlt
        · have hc_ne : (⟨c'.1, hlt⟩ : Fin (L - 1)) ≠ ⟨c.1, hc⟩ :=
            fun heq ↦ hne (Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val heq)))
          simp [Pi.single_eq_of_ne hc_ne]
        · simp
      | succ _ => dsimp [evalCoord, axisB]; split_ifs <;> simp
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀ ≠ 0)
      have hs : s < p - 2 := by omega
      cases k₀' with
      | zero => dsimp [evalCoord, axisA]; split_ifs <;> simp
      | succ s' =>
        dsimp [evalCoord, axisB]
        split_ifs with hs'
        · by_cases heq_s : (⟨s', hs'⟩ : Fin (p - 2)) = ⟨s, hs⟩
          · have hs_eq : s' = s := congrArg Fin.val heq_s
            have hc_ne : c' ≠ c := fun hcc ↦ hne (Prod.ext (by rw [hs_eq]) hcc)
            simp [heq_s, Pi.single_eq_of_ne hc_ne]
          · simp [heq_s]
        · simp

/-- Shifting a vector in `InSpan done` by a nonzero multiple along a fresh axis `ax ∉ done` leaves
`InSpan done`. -/
theorem ne_add_smul_evalAxis_of_inSpan {p L : ℕ} {done : List (ℕ × Fin L)}
    {v w : Grid p L} {ax : ℕ × Fin L}
    (hv : InSpan done v) (hw : InSpan done w) (hvalid : isValidAxis p L ax)
    (hnot : ax ∉ done) {α : ZMod p} (hα : α ≠ 0) :
    v ≠ w + α • evalAxis ax := by
  intro heq
  obtain ⟨a₁, b₁, rfl, hz₁⟩ := hv
  obtain ⟨a₂, b₂, rfl, hz₂⟩ := hw
  have heq' : evalFull a₁ b₁ =
      evalFull (a₂ + fun c ↦ α * axisA ax c) (b₂ + fun s c ↦ α * axisB ax s c) := by
    rw [heq, evalFull_add, ← evalFull_axisAB ax hvalid]
    dsimp [evalFull]
    simp only [smul_add, Finset.smul_sum, smul_smul]
  obtain ⟨ha, hb⟩ := evalFull_injective heq'
  have hc₁ := hz₁ ax hvalid hnot
  have hc₂ := hz₂ ax hvalid hnot
  have hcoord : evalCoord ax a₁ b₁ =
      evalCoord ax (a₂ + fun c ↦ α * axisA ax c) (b₂ + fun s c ↦ α * axisB ax s c) := by
    rw [ha, hb]
  rw [hc₁, evalCoord_add, evalCoord_smul, hc₂, evalCoord_axisAB_self ax hvalid, zero_add,
    mul_one] at hcoord
  exact hα hcoord.symm

/-- Monotonicity of `InSpan` under list inclusion. -/
theorem inSpan_mono {p L : ℕ} {d₁ d₂ : List (ℕ × Fin L)} {v : Grid p L}
    (hsub : ∀ x ∈ d₁, x ∈ d₂) (hv : InSpan d₁ v) : InSpan d₂ v := by
  obtain ⟨a, b, rfl, hzero⟩ := hv
  exact ⟨a, b, rfl, fun ax hvalid hnot ↦ hzero ax hvalid fun h ↦ hnot (hsub ax h)⟩

/-- Any multiple `α • evalAxis ax` with `ax ∈ done` lies in `InSpan done`. -/
theorem inSpan_evalAxis {p L : ℕ} {done : List (ℕ × Fin L)} {ax : ℕ × Fin L}
    (hvalid : isValidAxis p L ax) (hmem : ax ∈ done) (α : ZMod p) :
    InSpan done (α • evalAxis (p := p) (L := L) ax) := by
  have h := add_smul_evalAxis_inSpan (zero_inSpan (p := p) (L := L) done) hvalid α
  rw [zero_add] at h
  exact inSpan_mono (fun x hx ↦ by rcases List.mem_cons.mp hx with rfl | hx <;> assumption) h

/-- Translating `InSpan done` by multiples `(q : ZMod p) * α` (`q < p`, `α ≠ 0`) along a fresh
axis `ax ∉ done` is injective over `ZMod p` for prime `p`. -/
theorem eq_add_smul_evalAxis_inj {p L : ℕ} (hp : p.Prime) {done : List (ℕ × Fin L)}
    {v₁ v₂ : Grid p L} {ax : ℕ × Fin L}
    (hv₁ : InSpan done v₁) (hv₂ : InSpan done v₂) (hvalid : isValidAxis p L ax)
    (hnot : ax ∉ done) {α : ZMod p} (hα : α ≠ 0) {q₁ q₂ : ℕ} (hq₁ : q₁ < p) (hq₂ : q₂ < p)
    (heq : v₁ + ((q₁ : ZMod p) * α) • evalAxis ax =
      v₂ + ((q₂ : ZMod p) * α) • evalAxis ax) :
    q₁ = q₂ ∧ v₁ = v₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hsub : v₁ - v₂ = (((q₂ : ZMod p) - (q₁ : ZMod p)) * α) • evalAxis ax := by
    rw [sub_mul]
    calc v₁ - v₂ = (v₁ + ((q₁ : ZMod p) * α) • evalAxis ax) - v₂ -
          ((q₁ : ZMod p) * α) • evalAxis ax := by abel
      _ = (v₂ + ((q₂ : ZMod p) * α) • evalAxis ax) - v₂ -
          ((q₁ : ZMod p) * α) • evalAxis ax := by rw [heq]
      _ = ((q₂ : ZMod p) * α) • evalAxis ax - ((q₁ : ZMod p) * α) • evalAxis ax := by abel
      _ = ((q₂ : ZMod p) * α - (q₁ : ZMod p) * α) • evalAxis ax := by rw [sub_smul]
  have hqeq : (q₁ : ZMod p) = (q₂ : ZMod p) := by
    by_contra hne
    have hcoeff : ((q₂ : ZMod p) - (q₁ : ZMod p)) * α ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) hα
    have hvsub : InSpan done (v₁ - v₂) := by
      obtain ⟨a₁, b₁, rfl, hz₁⟩ := hv₁
      obtain ⟨a₂, b₂, rfl, hz₂⟩ := hv₂
      refine ⟨a₁ - a₂, b₁ - b₂, (evalFull_sub a₁ a₂ b₁ b₂).symm, fun ax' hvalid' hnot' ↦ ?_⟩
      rw [evalCoord_sub, hz₁ ax' hvalid' hnot', hz₂ ax' hvalid' hnot', sub_zero]
    exact ne_add_smul_evalAxis_of_inSpan hvsub (zero_inSpan done) hvalid hnot hcoeff
      (by rwa [zero_add])
  have hval : q₁ = q₂ := by
    have := congrArg ZMod.val hqeq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] at this
  subst hval
  exact ⟨rfl, add_right_cancel heq⟩

/-- Any `Nodup` list `vecs : List (Grid p L)` contained in the zero slice
`{u : Grid p L | u.1 (L - 1) = 0 ∧ u.2 0 (L - 1) = 0}` of size `p ^ ((L - 1) + ((p - 2) * L - 1))`
contains every vector in that slice. -/
theorem zeroSlice_mem_of_nodup_length {p L : ℕ} (hp3 : 3 ≤ p) (hL : 0 < L)
    {vecs : List (Grid p L)} (hnodup : vecs.Nodup)
    (hslice : ∀ u ∈ vecs,
      u.1 ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0 ∧
      u.2 ⟨0, by omega⟩ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0)
    (hlen : vecs.length = p ^ ((L - 1) + ((p - 2) * L - 1)))
    {u : Grid p L}
    (hu1 : u.1 ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0)
    (hu2 : u.2 ⟨0, by omega⟩ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0) :
    u ∈ vecs := by
  have : NeZero p := ⟨by omega⟩
  let lastC : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  let SubZ := {Z : Fin L → ZMod p // Z lastC = 0}
  let p0 : Fin (p - 2) × Fin L := (⟨0, by omega⟩, lastC)
  let SubY := {Y : Fin (p - 2) → Fin L → ZMod p // Y ⟨0, by omega⟩ lastC = 0}
  let SubGrid := SubZ × SubY
  let eZ : SubZ ≃ (Fin (L - 1) → ZMod p) :=
    { toFun := fun Z c ↦ Z.1 (c.castLE (Nat.sub_le L 1))
      invFun := fun a ↦ ⟨fun c ↦ if h : c.1 < L - 1 then a ⟨c.1, h⟩ else 0, by simp [lastC]⟩
      left_inv := fun Z ↦ Subtype.ext (funext fun c ↦ by
        by_cases h : c.1 < L - 1
        · simp [h]
        · have hc : c = lastC := Fin.ext (by dsimp [lastC]; omega)
          subst hc; simp [h, Z.2])
      right_inv := fun a ↦ funext fun c ↦ by simp [c.2] }
  let eY : SubY ≃ ({q : Fin (p - 2) × Fin L // q ≠ p0} → ZMod p) :=
    { toFun := fun Y q ↦ Y.1 q.1.1 q.1.2
      invFun := fun f ↦
        ⟨fun s c ↦ if h : (s, c) = p0 then 0 else f ⟨(s, c), h⟩, by simp [p0]⟩
      left_inv := fun Y ↦ Subtype.ext (funext fun s ↦ funext fun c ↦ by
        by_cases h : (s, c) = p0
        · have hs : s = ⟨0, by omega⟩ := congrArg Prod.fst h
          have hc : c = lastC := congrArg Prod.snd h
          subst hs hc; simp [h, Y.2]
        · simp [h])
      right_inv := fun f ↦ funext fun q ↦ by simp [q.2] }
  have hcard_idx : Fintype.card {q : Fin (p - 2) × Fin L // q ≠ p0} = (p - 2) * L - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simp [Fintype.card_unique]
  have hcard_sub : Fintype.card SubGrid = p ^ ((L - 1) + ((p - 2) * L - 1)) := by
    rw [Fintype.card_prod, Fintype.card_congr eZ, Fintype.card_congr eY,
      Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, hcard_idx, pow_add]
  let toSub : Grid p L → SubGrid := fun v ↦
    if h : v.1 lastC = 0 ∧ v.2 ⟨0, by omega⟩ lastC = 0 then (⟨v.1, h.1⟩, ⟨v.2, h.2⟩)
    else (eZ.symm 0, eY.symm 0)
  let S : Finset SubGrid := (vecs.map toSub).toFinset
  have hnodup_map : (vecs.map toSub).Nodup := by
    refine hnodup.map_on fun x hx y hy heq ↦ ?_
    have hxs := hslice x hx
    have hys := hslice y hy
    have heq' := heq
    dsimp [toSub] at heq'
    rw [dite_eq_left hxs, dite_eq_left hys] at heq'
    exact Prod.ext (congrArg (fun p : SubGrid ↦ p.1.1) heq')
      (congrArg (fun p : SubGrid ↦ p.2.1) heq')
  have hScard : S.card = Fintype.card SubGrid := by
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map, hlen, hcard_sub]
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hScard
  have hmemS : (⟨u.1, hu1⟩, ⟨u.2, hu2⟩) ∈ S := hSuniv ▸ Finset.mem_univ _
  obtain ⟨v, hv, hveq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmemS)
  have hvs := hslice v hv
  dsimp [toSub] at hveq
  rw [dite_eq_left hvs] at hveq
  have hu_eq : v = u :=
    Prod.ext (congrArg (fun p : SubGrid ↦ p.1.1) hveq)
      (congrArg (fun p : SubGrid ↦ p.2.1) hveq)
  rwa [← hu_eq]

/-- The base `r`-cycle `(u, 0), (u, 1), …, (u, r - 1)` for a fixed grid point `u : Grid p L`. -/
def baseCycle {p L r : ℕ} (u : Grid p L) : List (LiftState p L r) :=
  (List.finRange r).map (fun i ↦ (u, i))

/-- Defining equation for `baseCycle`. -/
theorem baseCycle_def {p L r : ℕ} (u : Grid p L) :
    baseCycle (p := p) (L := L) (r := r) u = (List.finRange r).map (fun i ↦ (u, i)) := by rfl

/-- Length of `baseCycle`. -/
@[simp]
theorem baseCycle_length {p L r : ℕ} (u : Grid p L) :
    (baseCycle (p := p) (L := L) (r := r) u).length = r := by
  simp [baseCycle]

/-- Shifting `baseCycle u` by `dg` gives `baseCycle (u + dg)`. -/
@[simp]
theorem baseCycle_map_shiftState {p L r : ℕ} (u dg : Grid p L) :
    (baseCycle (r := r) u).map (shiftState dg) = baseCycle (r := r) (u + dg) := by
  dsimp [baseCycle, shiftState]; rw [List.map_map]; rfl

/-- Head element of `baseCycle u`. -/
theorem baseCycle_head {p L r : ℕ} (hr : 0 < r) (u : Grid p L)
    (hne : baseCycle (r := r) u ≠ []) :
    (baseCycle (r := r) u).head hne = (u, ⟨0, hr⟩) := by
  change ((List.finRange r).map (fun i ↦ (u, i))).head
    (by intro h; have := congrArg List.length h; simp at this; omega) = (u, ⟨0, hr⟩)
  rw [List.head_map]
  refine Prod.ext rfl ?_
  rw [List.head_eq_getElem]
  simp [List.getElem_finRange]

/-- Last element of `baseCycle u`. -/
theorem baseCycle_getLast {p L r : ℕ} (hr : 0 < r) (u : Grid p L)
    (hne : baseCycle (r := r) u ≠ []) :
    (baseCycle (r := r) u).getLast hne = (u, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) := by
  change ((List.finRange r).map (fun i ↦ (u, i))).getLast
    (by intro h; have := congrArg List.length h; simp at this; omega) =
    (u, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
  rw [List.getLast_map, List.getLast_eq_getElem]
  simp [List.getElem_finRange]

/-- Any adjacent pair `[(u, m), (u, m + 1)]` (`m + 1 < r`) is an infix of `baseCycle u`. -/
theorem baseCycle_pair {p L r : ℕ} (u : Grid p L) {m : ℕ} (hm : m + 1 < r) :
    [(u, ⟨m, Nat.lt_of_succ_lt hm⟩), (u, ⟨m + 1, hm⟩)] <:+: baseCycle u := by
  obtain ⟨l₁, l₂, hl⟩ := finRange_infix_pair hm
  refine ⟨l₁.map (fun i ↦ (u, i)), l₂.map (fun i ↦ (u, i)), ?_⟩
  have hl' := congrArg (List.map fun i : Fin r ↦ (u, i)) hl
  simpa [baseCycle, List.map_append] using hl'

/-- Any consecutive triple `[(u, a), (u, a + 1), (u, a + 2)]` (`a + 2 < r`) is an infix of
`baseCycle u`. -/
theorem baseCycle_triple {p L r : ℕ} (u : Grid p L) {a : ℕ} (ha : a + 2 < r) :
    [(u, ⟨a, by omega⟩), (u, ⟨a + 1, by omega⟩), (u, ⟨a + 2, ha⟩)] <:+: baseCycle u := by
  obtain ⟨l₁, l₂, hl⟩ := finRange_infix_triple ha
  refine ⟨l₁.map (fun i ↦ (u, i)), l₂.map (fun i ↦ (u, i)), ?_⟩
  have hl' := congrArg (List.map fun i : Fin r ↦ (u, i)) hl
  simpa [baseCycle, List.map_append] using hl'

/-- Validity of `baseCycle u` as a `liftAdj X`-cycle when `X` has cyclic unit Hamming steps. -/
theorem baseCycle_valid {p L r : ℕ} (hp3 : 3 ≤ p) (hL : 0 < L) (hr : 0 < r)
    {X : Fin r → Fin L → ZMod p}
    (hstep : ∀ i : Fin r,
      hammingDist (X i) (X ⟨(i.1 + 1) % r, Nat.mod_lt _ hr⟩) = 1)
    (u : Grid p L) :
    IsValidCycle (liftAdj X) (baseCycle u) := by
  have hne : baseCycle (r := r) u ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [baseCycle] at hlen
    omega
  rw [isValidCycle_iff]
  refine ⟨hne, ?_, ?_⟩
  · dsimp [baseCycle]; rw [List.isChain_map]
    refine List.isChain_iff_getElem.mpr fun i hi ↦ ?_
    simp only [List.length_finRange] at hi
    simp only [List.getElem_finRange]
    have h := hstep ⟨i, Nat.lt_of_succ_lt hi⟩
    have hnext : (⟨(i + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨i + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [hnext] at h
    exact liftAdj_fixed_step hp3 hL h u
  · rw [baseCycle_getLast hr u hne, baseCycle_head hr u hne]
    have h := hstep ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    have hnext : (⟨(r - 1 + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨0, hr⟩ :=
      Fin.ext (by dsimp; rw [Nat.sub_add_cancel hr, Nat.mod_self])
    rw [hnext] at h
    exact liftAdj_fixed_step hp3 hL h u

end SpanAndCoverage

end Papers.arxiv_2607_13588
