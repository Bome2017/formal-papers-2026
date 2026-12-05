module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_15836.Defs
public import Papers.arxiv_2608_15836.Knapsack

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat Binary Encoding and PolyTime Knapsack Primitives (Theorem 1, Part 1a)

Defines the binary-encodable list representation `FlatRRRS` of rational RR-RS instances,
optional-minimum folding helpers, common-denominator rational bit-length bounds, and the
deterministic multi-tape Turing-machine polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`)
sorting and greedy continuous-knapsack primitives used by `PolyTimeBase`.

## Main definitions
* `FlatItem`, `FlatGroup`, `FlatRRRS`, `encFlatItem`, `encFlatGroup`, `encFlatRRRS`, `encFlatOut`.
* `toFlatRRRS`, `flatOptMin`, `insertFlatPiece`, `sortFlatPieces`, `flatGreedyStep`,
  `flatGreedyCost`.

## Main results
* `sortFlatPieces_perm`, `sortFlatPieces_sorted`, `sortFlatPieces_polyTime`.
* `flatGreedyCost_eq_greedyCost`, `flatGreedyCost_polyTime`.
* `foldl_flatOptMin_polyTime`, `length_encRat_le_of_den_dvd`.
-/

public section

namespace Papers.arxiv_2608_15836

open Turing.MultiTapeTM

section FlatEncoding

/-- Binary-encodable flat item triple `((C_{ij}, cNom_{ij}), Δ_{ij})`. -/
abbrev FlatItem := (ℚ × ℚ) × ℚ

/-- Binary-encodable flat item group. -/
abbrev FlatGroup := List FlatItem

/-- Binary-encodable flat rational RR-RS instance `((groups, r), Γ)`. -/
abbrev FlatRRRS := (List FlatGroup × ℕ) × ℚ

/-- Binary encoding of a `FlatItem` using `encRat`. -/
abbrev encFlatItem : FlatItem ↪ List Bool :=
  encPair (encPair encRat encRat) encRat

/-- Binary encoding of a `FlatGroup` using framed lists. -/
abbrev encFlatGroup : FlatGroup ↪ List Bool :=
  encList encFlatItem

/-- Binary encoding of `FlatRRRS`: all rationals in `encRat`, `r` in binary `encNat`. -/
abbrev encFlatRRRS : FlatRRRS ↪ List Bool :=
  encPair (encPair (encList encFlatGroup) encNat) encRat

/-- Output encoding for `(v*, choices)`: optimal value in `encRat`, choices in `encList encUnary`.
-/
abbrev encFlatOut : (ℚ × List ℕ) ↪ List Bool :=
  encPair encRat (encList encUnary)

/-- The encoded length of a `FlatItem` dominates the sum of its three rational lengths. -/
theorem sum_length_encRat_le_encFlatItem (it : FlatItem) :
    (encRat it.1.1).length + (encRat it.1.2).length + (encRat it.2).length ≤
      (encFlatItem it).length := by
  simp only [encFlatItem, length_encPair]
  omega

/-- Encoded length of a cons `FlatGroup` is at least the head length plus tail length. -/
theorem length_encFlatGroup_cons_ge (it : FlatItem) (g : FlatGroup) :
    (encFlatItem it).length + (encFlatGroup g).length ≤ (encFlatGroup (it :: g)).length := by
  simp only [encFlatGroup, encList_cons, List.length_append, length_frame]
  omega

/-- Encoded length of a `FlatRRRS` dominates the group-list length plus budget length. -/
theorem length_encFlatRRRS_ge (x : FlatRRRS) :
    (encList encFlatGroup x.1.1).length + (encRat x.2).length ≤ (encFlatRRRS x).length := by
  simp only [encFlatRRRS, length_encPair]
  omega

/-- Exact encoded length of a `FlatOut` pair `(c, ch)`. -/
theorem length_encFlatOut (c : ℚ) (ch : List ℕ) :
    (encFlatOut (c, ch)).length = 2 * (encRat c).length + 1 + (encList encUnary ch).length := by
  simp only [encFlatOut, length_encPair]

/-- Canonical embedding of a rational `RRRSInstance ℚ` into `FlatRRRS`. -/
def toFlatRRRS (inst : RRRSInstance ℚ) : FlatRRRS :=
  (((List.finRange inst.n).map fun i ↦
      (List.finRange (inst.m i)).map fun j ↦ ((inst.C i j, inst.cNom i j), inst.delta i j),
    inst.r), inst.gamma)

/-- Length of `(toFlatRRRS inst).1.1` equals `inst.n`. -/
theorem toFlatRRRS_length (inst : RRRSInstance ℚ) : (toFlatRRRS inst).1.1.length = inst.n := by
  simp [toFlatRRRS]

/-- Second component `(toFlatRRRS inst).1.2` equals `inst.r`. -/
theorem toFlatRRRS_r (inst : RRRSInstance ℚ) : (toFlatRRRS inst).1.2 = inst.r := by
  unfold toFlatRRRS; rfl

/-- Budget component `(toFlatRRRS inst).2` equals `inst.gamma`. -/
theorem toFlatRRRS_gamma (inst : RRRSInstance ℚ) : (toFlatRRRS inst).2 = inst.gamma := by
  unfold toFlatRRRS; rfl

/-- Group-`i` entry of `(toFlatRRRS inst).1.1`. -/
theorem toFlatRRRS_getD (inst : RRRSInstance ℚ) (i : Fin inst.n) :
    (toFlatRRRS inst).1.1.getD i.1 [] =
      (List.finRange (inst.m i)).map fun j ↦ ((inst.C i j, inst.cNom i j), inst.delta i j) := by
  unfold toFlatRRRS
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  have hcast : Fin.cast (List.length_finRange (n := inst.n)) ⟨i.1, by simp⟩ = i := Fin.ext rfl
  rw [hcast]

/-- Updating `r` in `RRRSInstance ℚ` updates only the `r` field of `toFlatRRRS`. -/
theorem toFlatRRRS_with_r (inst : RRRSInstance ℚ) (r' : ℕ) (hr' : r' ≤ inst.n) :
    toFlatRRRS { inst with r := r', hr := hr' } =
      (((toFlatRRRS inst).1.1, r'), (toFlatRRRS inst).2) := by
  unfold toFlatRRRS; rfl

end FlatEncoding

section FlatOptMin

/-- Optional minimum of `(cost, payload)` pairs for `ℚ` costs. -/
def flatOptMin {α : Type} : Option (ℚ × α) → Option (ℚ × α) → Option (ℚ × α)
  | none, y => y
  | x, none => x
  | some (cx, ax), some (cy, ay) => if decide (cx ≤ cy) then some (cx, ax) else some (cy, ay)

/-- `flatOptMin` with `none` on the left. -/
@[simp]
theorem flatOptMin_none_left {α : Type} (y : Option (ℚ × α)) : flatOptMin none y = y := by
  cases y <;> rfl

/-- `flatOptMin` with `none` on the right. -/
@[simp]
theorem flatOptMin_none_right {α : Type} (x : Option (ℚ × α)) : flatOptMin x none = x := by
  cases x <;> rfl

/-- Left upper bound for `flatOptMin`. -/
theorem flatOptMin_le_left {α : Type} {x y : Option (ℚ × α)} {c : ℚ} {a : α}
    (hx : x = some (c, a)) : ∃ p, flatOptMin x y = some p ∧ p.1 ≤ c := by
  subst hx
  cases y with
  | none => exact ⟨(c, a), rfl, le_rfl⟩
  | some q =>
    rcases q with ⟨cy, ay⟩
    simp only [flatOptMin]
    split_ifs with h
    · exact ⟨(c, a), rfl, le_rfl⟩
    · exact ⟨(cy, ay), rfl, le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h))⟩

/-- Right upper bound for `flatOptMin`. -/
theorem flatOptMin_le_right {α : Type} {x y : Option (ℚ × α)} {c : ℚ} {a : α}
    (hy : y = some (c, a)) : ∃ p, flatOptMin x y = some p ∧ p.1 ≤ c := by
  subst hy
  cases x with
  | none => exact ⟨(c, a), rfl, le_rfl⟩
  | some q =>
    rcases q with ⟨cx, ax⟩
    simp only [flatOptMin]
    split_ifs with h
    · exact ⟨(cx, ax), rfl, of_decide_eq_true h⟩
    · exact ⟨(c, a), rfl, le_rfl⟩

/-- Any `some p` returned by `flatOptMin x y` originates from either `x` or `y`. -/
theorem flatOptMin_eq_some_or {α : Type} {x y : Option (ℚ × α)} {p : ℚ × α}
    (h : flatOptMin x y = some p) : x = some p ∨ y = some p := by
  cases x with
  | none => exact Or.inr (by simpa using h)
  | some qx =>
    cases y with
    | none => exact Or.inl (by simpa using h)
    | some qy =>
      rcases qx with ⟨cx, ax⟩
      rcases qy with ⟨cy, ay⟩
      simp only [flatOptMin] at h
      split_ifs at h
      · exact Or.inl h
      · exact Or.inr h

end FlatOptMin

section DenomAndSizeHelpers

private theorem rat_den_dvd_of_eq_div (q : ℚ) (z : ℤ) {D : ℕ} (hD : 0 < D)
    (hq : q = (z : ℚ) / (D : ℚ)) : q.den ∣ D := by
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.den_pos)
  have h1 : (q.num : ℚ) / (q.den : ℚ) = (z : ℚ) / (D : ℚ) := by
    rw [Rat.num_div_den]; exact hq
  have h2 : (q.num : ℚ) * (D : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    rwa [div_eq_div_iff hq_den hDq] at h1
  have h3 : q.num * (D : ℤ) = z * (q.den : ℤ) := by exact_mod_cast h2
  have h4 : q.num.natAbs * D = z.natAbs * q.den := by
    have := congrArg Int.natAbs h3
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdvd : q.den ∣ q.num.natAbs * D := ⟨z.natAbs, by linarith⟩
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd

/-- Common-denominator preservation under rational addition. -/
theorem den_dvd_add {a b : ℚ} {D : ℕ} (hD : 0 < D)
    (ha : a.den ∣ D) (hb : b.den ∣ D) : (a + b).den ∣ D := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  refine rat_den_dvd_of_eq_div (a + b) (a.num * (ka : ℤ) + b.num * (kb : ℤ)) hD ?_
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have haq : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt a.den_pos)
  have hbq : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hkaq : (D : ℚ) = (a.den : ℚ) * (ka : ℚ) := by exact_mod_cast hka
  have hkbq : (D : ℚ) = (b.den : ℚ) * (kb : ℚ) := by exact_mod_cast hkb
  have ha_eq : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
  have hb_eq : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
  conv_lhs => rw [ha_eq, hb_eq]
  field_simp [hDq, haq, hbq]
  push_cast
  have h1 : (a.num : ℚ) * (b.den : ℚ) * (D : ℚ) =
      (a.num : ℚ) * (ka : ℚ) * ((a.den : ℚ) * (b.den : ℚ)) := by rw [hkaq]; ring
  have h2 : (a.den : ℚ) * (b.num : ℚ) * (D : ℚ) =
      (b.num : ℚ) * (kb : ℚ) * ((a.den : ℚ) * (b.den : ℚ)) := by rw [hkbq]; ring
  linear_combination h1 + h2

/-- Common-denominator preservation under rational subtraction. -/
theorem den_dvd_sub {a b : ℚ} {D : ℕ} (hD : 0 < D)
    (ha : a.den ∣ D) (hb : b.den ∣ D) : (a - b).den ∣ D := by
  rw [sub_eq_add_neg]
  exact den_dvd_add hD ha (by simpa [Rat.den_neg_eq_den] using hb)

/-- Denominator divisibility under rational multiplication. -/
theorem den_dvd_mul {a b : ℚ} {D₁ D₂ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (ha : a.den ∣ D₁) (hb : b.den ∣ D₂) : (a * b).den ∣ D₁ * D₂ := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  refine rat_den_dvd_of_eq_div (a * b) (a.num * b.num * (ka : ℤ) * (kb : ℤ))
    (Nat.mul_pos hD₁ hD₂) ?_
  have haq : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt a.den_pos)
  have hbq : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hkaq : (D₁ : ℚ) = (a.den : ℚ) * (ka : ℚ) := by exact_mod_cast hka
  have hkbq : (D₂ : ℚ) = (b.den : ℚ) * (kb : ℚ) := by exact_mod_cast hkb
  have hDq : ((D₁ * D₂ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hD₁ hD₂))
  have ha_eq : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
  have hb_eq : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
  conv_lhs => rw [ha_eq, hb_eq]
  field_simp [hDq, haq, hbq]
  push_cast
  rw [hkaq, hkbq]; ring

private theorem abs_rat_eq_natAbs_div_den (q : ℚ) :
    |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  conv_lhs => rw [hq]
  rw [abs_div, Nat.abs_cast]
  congr 1
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Magnitude bound `|q| ≤ 2 ^ (encRat q).length` for any binary-encoded rational `q`. -/
theorem rat_abs_le_two_pow_enc (q : ℚ) : |q| ≤ (2 ^ (encRat q).length : ℚ) := by
  have hnum : (q.num.natAbs : ℚ) < (2 ^ (encRat q).length : ℚ) := by
    exact_mod_cast natAbs_num_lt_two_pow_length_encRat q
  have hden : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  rw [abs_rat_eq_natAbs_div_den]
  exact (div_le_self (by positivity) hden).trans hnum.le

/-- Bit-length bound on `encRat q` from a common denominator `D ≤ 2 ^ dExp` and magnitude bound. -/
theorem length_encRat_le_of_den_dvd {q : ℚ} {D C mExp dExp : ℕ}
    (hD : 0 < D) (hdvd : q.den ∣ D) (hD_le : D ≤ 2 ^ dExp)
    (habs : |q| ≤ (C : ℚ) * (2 ^ mExp : ℚ)) :
    (encRat q).length ≤ 2 * C + 2 * mExp + 3 * dExp + 9 := by
  have hden_le : q.den ≤ D := Nat.le_of_dvd hD hdvd
  have hden_pow : q.den ≤ 2 ^ dExp := hden_le.trans hD_le
  have hnum_q : (q.num.natAbs : ℚ) ≤ ((C * 2 ^ (mExp + dExp) : ℕ) : ℚ) := by
    have hden_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
    have habs_eq : |q| * (q.den : ℚ) = (q.num.natAbs : ℚ) := by
      rw [abs_rat_eq_natAbs_div_den, div_mul_cancel₀ _ hden_pos.ne']
    have hden_q : (q.den : ℚ) ≤ (2 ^ dExp : ℚ) := by exact_mod_cast hden_pow
    rw [← habs_eq]
    calc |q| * (q.den : ℚ)
        ≤ ((C : ℚ) * (2 ^ mExp : ℚ)) * (2 ^ dExp : ℚ) :=
          mul_le_mul habs hden_q (by positivity) (by positivity)
      _ = ((C * 2 ^ (mExp + dExp) : ℕ) : ℚ) := by push_cast [pow_add]; ring
  have hnum_le : q.num.natAbs ≤ C * 2 ^ (mExp + dExp) := by exact_mod_cast hnum_q
  have hlen := length_encRat_le q hnum_le hden_pow
  have hs1 : (C * 2 ^ (mExp + dExp)).size ≤ C.size + (2 ^ (mExp + dExp)).size :=
    Nat.size_mul_le _ _
  have hs2 : (2 ^ (mExp + dExp)).size ≤ mExp + dExp + 1 :=
    Nat.size_le.2 (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
  have hs3 : (2 ^ dExp).size ≤ dExp + 1 :=
    Nat.size_le.2 (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
  have hs4 : C.size ≤ C := Nat.size_le_self C
  omega

private theorem encList_length_perm {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (encList enc l₁).length = (encList enc l₂).length := by
  have hlen : ∀ l : List α,
      (encList enc l).length = (l.map fun a ↦ 2 * (enc a).length + 1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [encList_cons, length_frame, ih]
  rw [hlen l₁, hlen l₂]
  exact (hp.map _).sum_eq

private theorem encList_sum_elem_length_le {α : Type} (enc : α ↪ List Bool) (l : List α) :
    (l.map fun a ↦ (enc a).length).sum ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame]
    omega

/-- Positivity of the product of denominators along any list of rationals. -/
theorem list_prod_den_pos (l : List ℚ) : 0 < (l.map (·.den)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_pos a.den_pos ih

/-- Upper bound on the product of denominators by `2 ^ ∑ (encRat q).length`. -/
theorem list_prod_den_le_two_pow (l : List ℚ) :
    (l.map (·.den)).prod ≤ 2 ^ (l.map fun q ↦ (encRat q).length).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (den_lt_two_pow_length_encRat a).le ih

/-- Length bound on `encOption enc o` from a bound on the payload when `o = some a`. -/
theorem encOption_length_le {α : Type} (enc : α ↪ List Bool) (o : Option α) {b : ℕ}
    (h : ∀ a, o = some a → (enc a).length ≤ b) : (encOption enc o).length ≤ b + 1 := by
  cases o with
  | none => simp [encOption_none]
  | some a =>
    simp only [encOption_some, List.length_cons]
    exact Nat.add_le_add_right (h a rfl) 1

private theorem flatOptMin_polyTime {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : Option (ℚ × α) × Option (ℚ × α) ↦ flatOptMin p.1 p.2)
      (encPair (encOption (encPair encRat encA)) (encOption (encPair encRat encA)))
      (encOption (encPair encRat encA)) := by
  let encO := encOption (encPair encRat encA)
  have heq : (fun p : Option (ℚ × α) × Option (ℚ × α) ↦ flatOptMin p.1 p.2) =
      fun p ↦ p.1.elim p.2 fun x ↦
        p.2.elim (some x) fun y ↦ if decide (x.1 ≤ y.1) then some x else some y := by
    funext ⟨o1, o2⟩
    cases o1 <;> cases o2 <;> simp [flatOptMin]
  rw [heq]
  refine ComputableInPolyTime.optionElimWithInput
    (ComputableInPolyTime.fst encO encO) (ComputableInPolyTime.snd encO encO) ?_
  refine ComputableInPolyTime.optionElimWithInput
    ((ComputableInPolyTime.snd encO encO).comp
      (ComputableInPolyTime.fst (encPair encO encO) (encPair encRat encA)))
    ((ComputableInPolyTime.optionSome (encPair encRat encA)).comp
      (ComputableInPolyTime.snd (encPair encO encO) (encPair encRat encA))) ?_
  let encBody := encPair (encPair (encPair encO encO) (encPair encRat encA)) (encPair encRat encA)
  have hx : ComputableInPolyTime
      (fun q : ((Option (ℚ × α) × Option (ℚ × α)) × (ℚ × α)) × (ℚ × α) ↦ q.1.2)
      encBody (encPair encRat encA) :=
    (ComputableInPolyTime.snd (encPair encO encO) (encPair encRat encA)).comp
      (ComputableInPolyTime.fst _ (encPair encRat encA))
  have hy : ComputableInPolyTime
      (fun q : ((Option (ℚ × α) × Option (ℚ × α)) × (ℚ × α)) × (ℚ × α) ↦ q.2)
      encBody (encPair encRat encA) :=
    ComputableInPolyTime.snd _ (encPair encRat encA)
  have hle : ComputableInPolyTime
      (fun q : ((Option (ℚ × α) × Option (ℚ × α)) × (ℚ × α)) × (ℚ × α) ↦
        decide (q.1.2.1 ≤ q.2.1)) encBody encBool :=
    ComputableInPolyTime.rat_le'
      ((ComputableInPolyTime.fst encRat encA).comp hx)
      ((ComputableInPolyTime.fst encRat encA).comp hy)
  exact ComputableInPolyTime.ite hle
    ((ComputableInPolyTime.optionSome (encPair encRat encA)).comp hx)
    ((ComputableInPolyTime.optionSome (encPair encRat encA)).comp hy)

/-- Folding `flatOptMin` over a polynomial-time list of optional `(cost, payload)` pairs runs in
polynomial time. -/
theorem foldl_flatOptMin_polyTime {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {l : γ → List (Option (ℚ × α))}
    (hl : ComputableInPolyTime l encIn (encList (encOption (encPair encRat encA)))) :
    ComputableInPolyTime (fun x ↦ (l x).foldl flatOptMin none) encIn
      (encOption (encPair encRat encA)) := by
  let encO := encOption (encPair encRat encA)
  refine (ComputableInPolyTime.foldl_spec (encA := encO) (encB := encO) (encL := encList encO)
    hl (ComputableInPolyTime.const none) (flatOptMin_polyTime encA)
    (fun x _ st ↦ st = none ∨ st ∈ l x)
    (fun _ ↦ Or.inl rfl)
    (fun x consumed st v hpref hst ↦ ?_)
    (size := fun x ↦ (encList encO (l x)).length)
    hl.polyBounded_length
    (fun x _ st _ hst ↦ ?_)).1
  · have hv_mem : v ∈ l x := hpref.subset (by simp)
    cases hst' : flatOptMin st v with
    | none => exact Or.inl rfl
    | some p =>
      rcases flatOptMin_eq_some_or hst' with h1 | h2
      · rcases hst with hnone | hmem
        · rw [hnone] at h1; cases h1
        · exact Or.inr (h1 ▸ hmem)
      · exact Or.inr (h2 ▸ hv_mem)
  · rcases hst with rfl | hmem
    · simp [encO, encOption_none]
    · exact SizedListEncoding.length_elem_le (encA := encO) (encL := encList encO) (l x) st hmem

end DenomAndSizeHelpers

section FlatKnapsack

attribute [local irreducible] encRat encIntBin encNat encUnary encBool

private theorem filter_append_filter_not_perm {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter (fun x ↦ !p x)).Perm l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (ih.cons a)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a

/-- Insert a `(cost, cap)` pair into a cost-sorted list preserving sortedness and multiplicity. -/
def insertFlatPiece (acc : List (ℚ × ℚ)) (p : ℚ × ℚ) : List (ℚ × ℚ) :=
  acc.filter (fun q ↦ decide (q.1 ≤ p.1)) ++ [p] ++ acc.filter (fun q ↦ decide (p.1 < q.1))

/-- Sort a list of `(cost, cap)` pairs in nondecreasing order of `cost`. -/
def sortFlatPieces (ps : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  ps.foldl insertFlatPiece []

private theorem insertFlatPiece_perm (acc : List (ℚ × ℚ)) (p : ℚ × ℚ) :
    (insertFlatPiece acc p).Perm (p :: acc) := by
  have hsplit : (acc.filter (fun q ↦ decide (q.1 ≤ p.1)) ++
      acc.filter (fun q ↦ decide (p.1 < q.1))).Perm acc := by
    have hneg : (fun q : ℚ × ℚ ↦ decide (p.1 < q.1)) =
        (fun q : ℚ × ℚ ↦ !decide (q.1 ≤ p.1)) := by
      funext q
      by_cases h : q.1 ≤ p.1
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    rw [hneg]
    exact filter_append_filter_not_perm (fun q : ℚ × ℚ ↦ decide (q.1 ≤ p.1)) acc
  have h1 : insertFlatPiece acc p =
      acc.filter (fun q ↦ decide (q.1 ≤ p.1)) ++
        (p :: acc.filter (fun q ↦ decide (p.1 < q.1))) := by
    simp [insertFlatPiece, List.append_assoc]
  rw [h1]
  exact List.perm_middle.trans (hsplit.cons p)

private theorem insertFlatPiece_sorted {acc : List (ℚ × ℚ)}
    (hs : acc.Pairwise (fun a b ↦ a.1 ≤ b.1)) (p : ℚ × ℚ) :
    (insertFlatPiece acc p).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  have h1 : insertFlatPiece acc p =
      acc.filter (fun q ↦ decide (q.1 ≤ p.1)) ++
        (p :: acc.filter (fun q ↦ decide (p.1 < q.1))) := by
    simp [insertFlatPiece, List.append_assoc]
  rw [h1, List.pairwise_append]
  refine ⟨hs.filter _, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hs.filter _⟩, fun a ha b hb ↦ ?_⟩
  · exact le_of_lt (of_decide_eq_true (List.mem_filter.mp hb).2)
  · have ha' : a.1 ≤ p.1 := of_decide_eq_true (List.mem_filter.mp ha).2
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ha'
    · exact ha'.trans (le_of_lt (of_decide_eq_true (List.mem_filter.mp hb').2))

/-- `sortFlatPieces ps` is a permutation of `ps`. -/
theorem sortFlatPieces_perm (ps : List (ℚ × ℚ)) : (sortFlatPieces ps).Perm ps := by
  have hgen : ∀ (l acc : List (ℚ × ℚ)), (l.foldl insertFlatPiece acc).Perm (l ++ acc) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p l ih =>
      intro acc
      simp only [List.foldl_cons, List.cons_append]
      exact (ih _).trans (((insertFlatPiece_perm acc p).append_left l).trans List.perm_middle)
  simpa [sortFlatPieces] using hgen ps []

/-- `sortFlatPieces ps` is sorted in nondecreasing order of `cost`. -/
theorem sortFlatPieces_sorted (ps : List (ℚ × ℚ)) :
    (sortFlatPieces ps).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  have hgen : ∀ (l acc : List (ℚ × ℚ)), acc.Pairwise (fun a b ↦ a.1 ≤ b.1) →
      (l.foldl insertFlatPiece acc).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons p l ih => intro acc h; exact ih _ (insertFlatPiece_sorted h p)
  exact hgen ps [] List.Pairwise.nil

/-- `sortFlatPieces` runs in deterministic multi-tape Turing-machine polynomial time. -/
theorem sortFlatPieces_polyTime :
    ComputableInPolyTime sortFlatPieces
      (encList (encPair encRat encRat)) (encList (encPair encRat encRat)) := by
  let encP := encPair encRat encRat
  let encIn := encPair (encList encP) encP
  have hstep : ComputableInPolyTime (fun q : List (ℚ × ℚ) × (ℚ × ℚ) ↦ insertFlatPiece q.1 q.2)
      encIn (encList encP) := by
    have h1 : ComputableInPolyTime
        (fun q : List (ℚ × ℚ) × (ℚ × ℚ) ↦ q.1.filter fun r ↦ decide (r.1 ≤ q.2.1))
        encIn (encList encP) :=
      ComputableInPolyTime.filterWithInput (encA := encP)
        (ComputableInPolyTime.fst (encList encP) encP)
        (ComputableInPolyTime.rat_le'
          ((ComputableInPolyTime.fst encRat encRat).comp (ComputableInPolyTime.snd encIn encP))
          ((ComputableInPolyTime.fst encRat encRat).comp
            ((ComputableInPolyTime.snd (encList encP) encP).comp
              (ComputableInPolyTime.fst encIn encP))))
    have h2 : ComputableInPolyTime
        (fun q : List (ℚ × ℚ) × (ℚ × ℚ) ↦ q.1.filter fun r ↦ decide (q.2.1 < r.1))
        encIn (encList encP) :=
      ComputableInPolyTime.filterWithInput (encA := encP)
        (ComputableInPolyTime.fst (encList encP) encP)
        (ComputableInPolyTime.rat_lt'
          ((ComputableInPolyTime.fst encRat encRat).comp
            ((ComputableInPolyTime.snd (encList encP) encP).comp
              (ComputableInPolyTime.fst encIn encP)))
          ((ComputableInPolyTime.fst encRat encRat).comp (ComputableInPolyTime.snd encIn encP)))
    have hnil : ComputableInPolyTime
        (fun _ : List (ℚ × ℚ) × (ℚ × ℚ) ↦ ([] : List (ℚ × ℚ))) encIn (encList encP) :=
      ComputableInPolyTime.const []
    have h3 : ComputableInPolyTime (fun q : List (ℚ × ℚ) × (ℚ × ℚ) ↦ [q.2])
        encIn (encList encP) :=
      ComputableInPolyTime.cons' (ComputableInPolyTime.snd (encList encP) encP) hnil
    have h13 : ComputableInPolyTime
        (fun q : List (ℚ × ℚ) × (ℚ × ℚ) ↦
          q.1.filter (fun r ↦ decide (r.1 ≤ q.2.1)) ++ [q.2])
        encIn (encList encP) :=
      ComputableInPolyTime.listAppend' h1 h3
    exact (ComputableInPolyTime.listAppend' h13 h2).of_enc_eq fun _ ↦ rfl
  have hnil0 : ComputableInPolyTime (fun _ : List (ℚ × ℚ) ↦ ([] : List (ℚ × ℚ)))
      (encList encP) (encList encP) := ComputableInPolyTime.const []
  refine (ComputableInPolyTime.foldl_spec (encA := encP) (encB := encList encP)
    (encL := encList encP) ComputableInPolyTime.id' hnil0 hstep
    (fun _ consumed st ↦ st.Perm consumed)
    (fun _ ↦ List.Perm.refl [])
    (fun _ consumed st v _ hst ↦
      (insertFlatPiece_perm st v).trans
        ((hst.cons v).trans (List.perm_append_singleton v consumed).symm))
    (size := fun ps ↦ (encList encP ps).length)
    PolyBounded.self
    (fun ps consumed st hpref hst ↦ by
      rw [encList_length_perm encP hst]
      exact length_encList_sublist encP hpref.sublist)).1

/-- One greedy continuous-knapsack step on `(rem, acc)` and piece `(cost, cap)`. -/
def flatGreedyStep (st : ℚ × ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  let a := if decide (st.1 ≤ p.2) then st.1 else p.2
  (st.1 - a, st.2 + p.1 * a)

/-- Unfolding equation for `flatGreedyStep`. -/
theorem flatGreedyStep_eq (st p : ℚ × ℚ) :
    flatGreedyStep st p =
      let a := if decide (st.1 ≤ p.2) then st.1 else p.2
      (st.1 - a, st.2 + p.1 * a) := by
  unfold flatGreedyStep; rfl

/-- Flat list-based greedy continuous knapsack cost on sorted `(cost, cap)` pairs. -/
def flatGreedyCost (sortedPieces : List (ℚ × ℚ)) (rem : ℚ) : ℚ :=
  (sortedPieces.foldl flatGreedyStep (rem, 0)).2

/-- Unfolding equation for `flatGreedyCost`. -/
theorem flatGreedyCost_eq (sortedPieces : List (ℚ × ℚ)) (rem : ℚ) :
    flatGreedyCost sortedPieces rem = (sortedPieces.foldl flatGreedyStep (rem, 0)).2 := by
  unfold flatGreedyCost; rfl

/-- `flatGreedyCost` agrees identically with `Knapsack.greedyCost`. -/
theorem flatGreedyCost_eq_greedyCost (ps : List (ℚ × ℚ)) (rem : ℚ) :
    flatGreedyCost ps rem = greedyCost (ps.map fun p ↦ ⟨p.1, p.2⟩) rem := by
  have hgen : ∀ (l : List (ℚ × ℚ)) (r acc : ℚ),
      (l.foldl flatGreedyStep (r, acc)).2 = acc + greedyCost (l.map fun p ↦ ⟨p.1, p.2⟩) r := by
    intro l
    induction l with
    | nil => intro r acc; simp
    | cons p l ih =>
      intro r acc
      simp only [List.foldl_cons, flatGreedyStep, List.map_cons, greedyCost_cons]
      have hmin : (if decide (r ≤ p.2) then r else p.2) = min r p.2 := by
        by_cases h : r ≤ p.2
        · simp [h]
        · simp [h, le_of_not_ge h]
      rw [hmin, ih]
      ring
  simpa [flatGreedyCost] using hgen ps rem 0

/-- `flatGreedyCost` runs in deterministic multi-tape Turing-machine polynomial time. -/
theorem flatGreedyCost_polyTime :
    ComputableInPolyTime (fun p : List (ℚ × ℚ) × ℚ ↦ flatGreedyCost p.1 p.2)
      (encPair (encList (encPair encRat encRat)) encRat) encRat := by
  let encP := encPair encRat encRat
  let encIn := encPair (encList encP) encRat
  have hstep : ComputableInPolyTime (fun q : (ℚ × ℚ) × (ℚ × ℚ) ↦ flatGreedyStep q.1 q.2)
      (encPair encP encP) encP := by
    unfold flatGreedyStep
    have hr : ComputableInPolyTime (fun q : (ℚ × ℚ) × (ℚ × ℚ) ↦ q.1.1) (encPair encP encP) encRat :=
      (ComputableInPolyTime.fst encRat encRat).comp (ComputableInPolyTime.fst encP encP)
    have hacc : ComputableInPolyTime (fun q : (ℚ × ℚ) × (ℚ × ℚ) ↦ q.1.2)
        (encPair encP encP) encRat :=
      (ComputableInPolyTime.snd encRat encRat).comp (ComputableInPolyTime.fst encP encP)
    have hcost : ComputableInPolyTime (fun q : (ℚ × ℚ) × (ℚ × ℚ) ↦ q.2.1)
        (encPair encP encP) encRat :=
      (ComputableInPolyTime.fst encRat encRat).comp (ComputableInPolyTime.snd encP encP)
    have hcap : ComputableInPolyTime (fun q : (ℚ × ℚ) × (ℚ × ℚ) ↦ q.2.2)
        (encPair encP encP) encRat :=
      (ComputableInPolyTime.snd encRat encRat).comp (ComputableInPolyTime.snd encP encP)
    have ha := ComputableInPolyTime.ite (ComputableInPolyTime.rat_le' hr hcap) hr hcap
    exact (ComputableInPolyTime.rat_sub' hr ha).prod
      (ComputableInPolyTime.rat_add' hacc (ComputableInPolyTime.rat_mul' hcost ha))
  let Dcap : List (ℚ × ℚ) × ℚ → ℕ := fun x ↦ x.2.den * ((x.1.map Prod.snd).map (·.den)).prod
  let Dcost : List (ℚ × ℚ) × ℚ → ℕ := fun x ↦ ((x.1.map Prod.fst).map (·.den)).prod
  let L : List (ℚ × ℚ) × ℚ → ℕ := fun x ↦ (encIn x).length
  have hDcap_pos : ∀ x, 0 < Dcap x := fun x ↦
    Nat.mul_pos x.2.den_pos (list_prod_den_pos (x.1.map Prod.snd))
  have hDcost_pos : ∀ x, 0 < Dcost x := fun x ↦ list_prod_den_pos (x.1.map Prod.fst)
  have hDcap_le : ∀ x, Dcap x ≤ 2 ^ L x := by
    intro x
    have h1 : x.2.den ≤ 2 ^ (encRat x.2).length := (den_lt_two_pow_length_encRat x.2).le
    have h2 : ((x.1.map Prod.snd).map (·.den)).prod ≤ 2 ^ (encList encP x.1).length := by
      refine (list_prod_den_le_two_pow (x.1.map Prod.snd)).trans
        (Nat.pow_le_pow_right (by omega) ?_)
      rw [List.map_map]
      have hsum : (x.1.map fun p ↦ (encRat p.2).length).sum ≤
          (x.1.map fun p ↦ (encP p).length).sum :=
        List.sum_le_sum fun p _ ↦ length_le_encPair_right encRat encRat p
      exact hsum.trans (encList_sum_elem_length_le encP x.1)
    have hlen : (encRat x.2).length + (encList encP x.1).length ≤ L x := by
      simp only [L, encIn, length_encPair]; omega
    calc Dcap x ≤ 2 ^ (encRat x.2).length * 2 ^ (encList encP x.1).length := Nat.mul_le_mul h1 h2
      _ = 2 ^ ((encRat x.2).length + (encList encP x.1).length) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ L x := Nat.pow_le_pow_right (by omega) hlen
  have hDcost_le : ∀ x, Dcost x ≤ 2 ^ L x := by
    intro x
    refine (list_prod_den_le_two_pow (x.1.map Prod.fst)).trans (Nat.pow_le_pow_right (by omega) ?_)
    rw [List.map_map]
    have hsum : (x.1.map fun p ↦ (encRat p.1).length).sum ≤
        (x.1.map fun p ↦ (encP p).length).sum :=
      List.sum_le_sum fun p _ ↦ length_le_encPair_left encRat encRat p
    exact (hsum.trans (encList_sum_elem_length_le encP x.1)).trans
      (length_le_encPair_left (encList encP) encRat x)
  have hrem_abs : ∀ x, |x.2| ≤ (2 ^ L x : ℚ) := fun x ↦
    (rat_abs_le_two_pow_enc x.2).trans (by
      exact_mod_cast Nat.pow_le_pow_right (by omega)
        (length_le_encPair_right (encList encP) encRat x))
  have hmem_abs : ∀ x (p : ℚ × ℚ), p ∈ x.1 →
      |p.1| ≤ (2 ^ L x : ℚ) ∧ |p.2| ≤ (2 ^ L x : ℚ) := by
    intro x p hp
    have hpL : (encP p).length ≤ L x :=
      (SizedListEncoding.length_elem_le (encA := encP) (encL := encList encP) x.1 p hp).trans
        (length_le_encPair_left (encList encP) encRat x)
    constructor
    · exact (rat_abs_le_two_pow_enc p.1).trans (by
        exact_mod_cast Nat.pow_le_pow_right (by omega)
          ((length_le_encPair_left encRat encRat p).trans hpL))
    · exact (rat_abs_le_two_pow_enc p.2).trans (by
        exact_mod_cast Nat.pow_le_pow_right (by omega)
          ((length_le_encPair_right encRat encRat p).trans hpL))
  have hfold := ComputableInPolyTime.foldl_spec (encIn := encIn) (encA := encP) (encB := encP)
    (encL := encList encP)
    (list := Prod.fst) (init := fun x ↦ (x.2, (0 : ℚ))) (step := flatGreedyStep)
    (ComputableInPolyTime.fst (encList encP) encRat)
    ((ComputableInPolyTime.snd (encList encP) encRat).prod (ComputableInPolyTime.const (0 : ℚ)))
    hstep
    (fun x consumed st ↦
      st.1.den ∣ Dcap x ∧
      |st.1| ≤ ((consumed.length + 1 : ℕ) : ℚ) * (2 ^ L x : ℚ) ∧
      st.2.den ∣ Dcost x * Dcap x ∧
      |st.2| ≤ ((consumed.length * (consumed.length + 1) : ℕ) : ℚ) * (2 ^ (2 * L x) : ℚ))
    (fun x ↦ ⟨dvd_mul_right _ _, by simpa using hrem_abs x, by simp, by simp⟩)
    (fun x consumed st p hpref hinv ↦ by
      obtain ⟨hr_den, hr_abs, ha_den, ha_abs⟩ := hinv
      have hp_mem : p ∈ x.1 := hpref.subset (by simp)
      have hp_abs := hmem_abs x p hp_mem
      have hp2_den : p.2.den ∣ Dcap x :=
        dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.mpr
          ⟨p.2, List.mem_map.mpr ⟨p, hp_mem, rfl⟩, rfl⟩)) _
      have hp1_den : p.1.den ∣ Dcost x :=
        List.dvd_prod (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp_mem, rfl⟩, rfl⟩)
      let a := if decide (st.1 ≤ p.2) then st.1 else p.2
      have ha_den' : a.den ∣ Dcap x := by dsimp only [a]; split_ifs <;> assumption
      have ha_abs' : |a| ≤ ((consumed.length + 1 : ℕ) : ℚ) * (2 ^ L x : ℚ) := by
        dsimp only [a]; split_ifs
        · exact hr_abs
        · have h1 : (1 : ℚ) ≤ ((consumed.length + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos _
          calc |p.2| ≤ (2 ^ L x : ℚ) := hp_abs.2
            _ = 1 * (2 ^ L x : ℚ) := (one_mul _).symm
            _ ≤ ((consumed.length + 1 : ℕ) : ℚ) * (2 ^ L x : ℚ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
      simp only [flatGreedyStep, List.length_append, List.length_singleton]
      refine ⟨den_dvd_sub (hDcap_pos x) hr_den ha_den', ?_,
        den_dvd_add (Nat.mul_pos (hDcost_pos x) (hDcap_pos x)) ha_den
          (den_dvd_mul (hDcost_pos x) (hDcap_pos x) hp1_den ha_den'), ?_⟩
      · dsimp only [a] at *
        split_ifs
        · rw [sub_self, abs_zero]; positivity
        · calc |st.1 - p.2| ≤ |st.1| + |p.2| := abs_sub _ _
            _ ≤ ((consumed.length + 1 : ℕ) : ℚ) * (2 ^ L x : ℚ) + (2 ^ L x : ℚ) :=
              add_le_add hr_abs hp_abs.2
            _ = ((consumed.length + 1 + 1 : ℕ) : ℚ) * (2 ^ L x : ℚ) := by push_cast; ring
      · have hmul_abs : |p.1 * a| ≤
            ((consumed.length + 1 : ℕ) : ℚ) * (2 ^ (2 * L x) : ℚ) := by
          rw [abs_mul]
          calc |p.1| * |a|
              ≤ (2 ^ L x : ℚ) * (((consumed.length + 1 : ℕ) : ℚ) * (2 ^ L x : ℚ)) :=
                mul_le_mul hp_abs.1 ha_abs' (abs_nonneg _) (by positivity)
            _ = ((consumed.length + 1 : ℕ) : ℚ) * (2 ^ (2 * L x) : ℚ) := by
                rw [two_mul, pow_add]; ring
        calc |st.2 + p.1 * a| ≤ |st.2| + |p.1 * a| := abs_add_le _ _
          _ ≤ ((consumed.length * (consumed.length + 1) : ℕ) : ℚ) * (2 ^ (2 * L x) : ℚ) +
              ((consumed.length + 1 : ℕ) : ℚ) * (2 ^ (2 * L x) : ℚ) :=
            add_le_add ha_abs hmul_abs
          _ = (((consumed.length + 1) * (consumed.length + 1) : ℕ) : ℚ) * (2 ^ (2 * L x) : ℚ) := by
            push_cast; ring
          _ ≤ (((consumed.length + 1) * (consumed.length + 1 + 1) : ℕ) : ℚ) *
              (2 ^ (2 * L x) : ℚ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_succ _))
    (size := fun x ↦ 6 * (L x + 1) * (L x + 2) + 25 * L x + 45)
    (by
      have hL : PolyBounded (fun x : List (ℚ × ℚ) × ℚ ↦ (encIn x).length) L := PolyBounded.self
      have h1 := hL.add (PolyBounded.const 1)
      have h2 := hL.add (PolyBounded.const 2)
      exact ((((PolyBounded.const 6).mul h1).mul h2).add ((PolyBounded.const 25).mul hL)).add
        (PolyBounded.const 45))
    (fun x consumed st hpref hinv ↦ by
      obtain ⟨hr_den, hr_abs, ha_den, ha_abs⟩ := hinv
      have hk_le : consumed.length ≤ L x :=
        (hpref.length_le.trans
          (SizedListEncoding.length_le (encA := encP) (encL := encList encP) x.1)).trans
          (length_le_encPair_left (encList encP) encRat x)
      have hr_abs' : |st.1| ≤ ((L x + 1 : ℕ) : ℚ) * (2 ^ L x : ℚ) :=
        hr_abs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hk_le 1)
          (by positivity))
      have hmul_nat : consumed.length * (consumed.length + 1) ≤ (L x + 1) * (L x + 2) :=
        Nat.mul_le_mul (hk_le.trans (Nat.le_succ _)) (by omega)
      have ha_abs' : |st.2| ≤ (((L x + 1) * (L x + 2) : ℕ) : ℚ) * (2 ^ (2 * L x) : ℚ) :=
        ha_abs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmul_nat) (by positivity))
      have hDprod : Dcost x * Dcap x ≤ 2 ^ (2 * L x) := by
        rw [two_mul, pow_add]; exact Nat.mul_le_mul (hDcost_le x) (hDcap_le x)
      have hl1 := length_encRat_le_of_den_dvd (hDcap_pos x) hr_den (hDcap_le x) hr_abs'
      have hl2 := length_encRat_le_of_den_dvd (Nat.mul_pos (hDcost_pos x) (hDcap_pos x))
        ha_den hDprod ha_abs'
      have hprod_ge : L x + 1 ≤ (L x + 1) * (L x + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hmul6 : 6 * (L x + 1) * (L x + 2) = 6 * ((L x + 1) * (L x + 2)) := by ring
      simp only [encP, length_encPair]
      omega)
  exact (ComputableInPolyTime.snd encRat encRat).comp hfold.1

end FlatKnapsack

end Papers.arxiv_2608_15836
