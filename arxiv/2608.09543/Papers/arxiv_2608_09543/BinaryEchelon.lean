module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Khazaei, "Separating Abelian and
   Homomorphic Entropy Cones", arXiv:2608.09543 (v1), https://arxiv.org/abs/2608.09543v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Verified `BitVec` Echelon and Zassenhaus Elimination Engine

This module provides the `BitVec`-to-`F_2^n` bridges (`bvToVec`, `vecToBV`), verified row-echelon
reduction (`reduceBV`, `echelonOfListBV`), and left-zero / Zassenhaus intersection elimination
(`reducePairBV`, `elimLeftBV`, `zassenhausInterBV`) used to verify the finite binary-linear
certificates in Appendix A of Shahram Khazaei, *Separating Abelian and Homomorphic Entropy Cones*
(`arXiv:2608.09543v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_09543

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) a

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

private lemma bv_xor_cancel_left {n : ℕ} (a b c : BitVec n) :
    a ^^^ ((b ^^^ a) ^^^ c) = b ^^^ c := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm b a, ← BitVec.xor_assoc, BitVec.xor_self,
    BitVec.zero_xor]

/-! ## Binary Vector Bridges (`BitVec n` and `Fin n → ZMod 2`) -/

/-- Convert a `BitVec n` into a binary vector in `Fin n → ZMod 2`. -/
@[expose] def bvToVec {n : ℕ} (x : BitVec n) : Fin n → ZMod 2 :=
  fun i ↦ if x.getLsbD i.val then 1 else 0

/-- Convert a binary vector in `Fin n → ZMod 2` into a `BitVec n`. -/
@[expose] def vecToBV {n : ℕ} (v : Fin n → ZMod 2) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin n ↦ decide (v i = 1))).cast (by simp)

private lemma vecToBV_getLsbD {n : ℕ} (v : Fin n → ZMod 2) {j : ℕ} (hj : j < n) :
    (vecToBV v).getLsbD j = decide (v ⟨j, hj⟩ = 1) := by
  rw [vecToBV, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp [hj]

@[simp] theorem bvToVec_zero (n : ℕ) : bvToVec (0#n) = 0 := funext fun _ ↦ by simp [bvToVec]

@[simp] theorem bvToVec_xor {n : ℕ} (x y : BitVec n) :
    bvToVec (x ^^^ y) = bvToVec x + bvToVec y := funext fun i ↦ by
  simp only [bvToVec, Pi.add_apply, BitVec.getLsbD_xor]
  cases x.getLsbD i.val <;> cases y.getLsbD i.val <;> decide

@[simp] theorem bvToVec_vecToBV {n : ℕ} (v : Fin n → ZMod 2) : bvToVec (vecToBV v) = v :=
  funext fun i ↦ by
    simp only [bvToVec, vecToBV_getLsbD v i.isLt]
    rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [h]

@[simp] theorem vecToBV_bvToVec {n : ℕ} (x : BitVec n) : vecToBV (bvToVec x) = x :=
  BitVec.eq_of_getLsbD_eq fun j hj ↦ by
    rw [vecToBV_getLsbD _ hj]; cases h : x.getLsbD j <;> simp [bvToVec, h]

/-- Injectivity of `bvToVec`. -/
theorem bvToVec_injective (n : ℕ) : Function.Injective (bvToVec (n := n)) :=
  fun _ _ h ↦ by simpa using congrArg vecToBV h

theorem bvToVec_def {n : ℕ} (x : BitVec n) :
    bvToVec x = fun i ↦ if x.getLsbD i.val then 1 else 0 := by rfl

theorem bvToVec_apply {n : ℕ} (x : BitVec n) (i : Fin n) :
    bvToVec x i = if x.getLsbD i.val then 1 else 0 := by rfl

/-- Explicit bijection between `Fin n → ZMod 2` and `BitVec n`. -/
@[expose] def vecEquivBV (n : ℕ) : (Fin n → ZMod 2) ≃ BitVec n :=
  ⟨vecToBV, bvToVec, bvToVec_vecToBV, vecToBV_bvToVec⟩

@[simp] theorem vecToBV_zero (n : ℕ) : vecToBV (0 : Fin n → ZMod 2) = 0#n :=
  bvToVec_injective n (by simp)

@[simp] theorem vecToBV_add {n : ℕ} (u v : Fin n → ZMod 2) :
    vecToBV (u + v) = vecToBV u ^^^ vecToBV v := bvToVec_injective n (by simp)

/-! ## Verified `BitVec` Echelon and Reduction Engine -/

/-- A row-echelon basis of `BitVec n` vectors tagged with pivot indices in `Fin n`. -/
abbrev EchelonBV (n : ℕ) := List (Fin n × BitVec n)

/-- Strict append helper for fast kernel evaluation on echelon lists. -/
@[expose] def snocStrict {α : Type*} : List α → α → List α
  | [], a => [a]
  | x :: xs, a => match snocStrict xs a with | [] => [x] | y :: ys => x :: y :: ys

@[simp] theorem snocStrict_eq_append {α : Type*} (xs : List α) (a : α) :
    snocStrict xs a = xs ++ [a] := by
  induction xs with
  | nil => rfl
  | cons x rest ih => dsimp [snocStrict]; rw [ih]; cases rest <;> rfl

/-- Structural search for the least set bit of a natural number via halving. -/
@[expose] def findPivotAux {n : ℕ} : ℕ → ℕ → ℕ → Option (Fin n)
  | 0, _, _ => none
  | _, 0, _ => none
  | fuel + 1, m, k =>
    if hk : k < n then
      if m % 2 = 1 then some ⟨k, hk⟩ else findPivotAux fuel (m / 2) (k + 1)
    else none

/-- Least set bit of `x : BitVec n`, if `x ≠ 0#n`. -/
@[expose] def findPivot {n : ℕ} (x : BitVec n) : Option (Fin n) := findPivotAux n x.toNat 0

/-- Reduce `x : BitVec n` modulo an echelon list `B : EchelonBV n`. -/
@[expose] def reduceBV {n : ℕ} : EchelonBV n → BitVec n → BitVec n
  | [], x => x
  | row :: rest, x =>
    if x.getLsbD row.1.val then
      match x ^^^ row.2 with | ⟨⟨v, hv⟩⟩ => reduceBV rest ⟨⟨v, hv⟩⟩
    else reduceBV rest x

/-- Check that `B : EchelonBV n` has each pivot bit set and cleared in all subsequent rows. -/
@[expose] def isEchelonBV {n : ℕ} : EchelonBV n → Bool
  | [] => true
  | (p, v) :: rest =>
    v.getLsbD p.val && rest.all (fun r ↦ !r.2.getLsbD p.val) && isEchelonBV rest

@[simp] theorem isEchelonBV_nil {n : ℕ} : isEchelonBV ([] : EchelonBV n) = true := rfl

@[simp] theorem isEchelonBV_cons {n : ℕ} (p : Fin n) (v : BitVec n) (rest : EchelonBV n) :
    isEchelonBV ((p, v) :: rest) =
      (v.getLsbD p.val && rest.all (fun r ↦ !r.2.getLsbD p.val) && isEchelonBV rest) := rfl

/-- Insert `x : BitVec n` into an echelon basis `B : EchelonBV n`. -/
@[expose] def insertBV {n : ℕ} (B : EchelonBV n) (x : BitVec n) : EchelonBV n :=
  let y := reduceBV B x
  match findPivot y with | none => B | some p => snocStrict B (p, y)

/-- Compute an echelon basis for the span of `xs : List (BitVec n)`. -/
@[expose] def echelonFoldBV {n : ℕ} : List (BitVec n) → EchelonBV n → EchelonBV n
  | [], B => B
  | x :: xs, B =>
    match insertBV B x with
    | [] => echelonFoldBV xs []
    | r :: rs => echelonFoldBV xs (r :: rs)

/-- Compute an echelon basis for the span of `xs : List (BitVec n)`. -/
@[expose] def echelonOfListBV {n : ℕ} (xs : List (BitVec n)) : EchelonBV n := echelonFoldBV xs []

/-- Submodule of `Fin n → ZMod 2` spanned by the rows of `B : EchelonBV n`. -/
def toSubmoduleBV {n : ℕ} (B : EchelonBV n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ r ∈ B, bvToVec r.2 = v}

theorem toSubmoduleBV_def {n : ℕ} (B : EchelonBV n) :
    toSubmoduleBV B = Submodule.span (ZMod 2) {v | ∃ r ∈ B, bvToVec r.2 = v} := by rfl

/-- Submodule of `Fin n → ZMod 2` spanned by `xs : List (BitVec n)`. -/
def spanBV {n : ℕ} (xs : List (BitVec n)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ x ∈ xs, bvToVec x = v}

theorem spanBV_def {n : ℕ} (xs : List (BitVec n)) :
    spanBV xs = Submodule.span (ZMod 2) {v | ∃ x ∈ xs, bvToVec x = v} := by rfl

private lemma findPivotAux_spec {n : ℕ} (fuel m k : ℕ) :
    (∀ p, findPivotAux (n := n) fuel m k = some p → m.testBit (p.val - k) = true ∧
      k ≤ p.val ∧ ∀ j, k ≤ j → j < p.val → m.testBit (j - k) = false) ∧
    (findPivotAux (n := n) fuel m k = none → ∀ j, k ≤ j → j < k + fuel → j < n →
      m.testBit (j - k) = false) := by
  induction fuel generalizing m k with
  | zero => exact ⟨fun _ hp ↦ by simp [findPivotAux] at hp, fun _ _ _ _ ↦ by omega⟩
  | succ fuel ih =>
    cases m with
    | zero =>
      exact ⟨fun _ hp ↦ by simp [findPivotAux] at hp, fun _ j _ _ _ ↦ Nat.zero_testBit (j - k)⟩
    | succ m' =>
      constructor
      · intro p hp; simp only [findPivotAux] at hp; split_ifs at hp with hk hbit
        · injection hp with hp'; subst hp'
          exact ⟨by simp [Nat.testBit_zero, hbit], le_rfl,
            fun j hkj hjk ↦ False.elim (Nat.not_le_of_gt hjk hkj)⟩
        · rcases (ih ((m' + 1) / 2) (k + 1)).1 p hp with ⟨hpbit, hkp, hprev⟩
          have hsub : p.val - k = (p.val - (k + 1)) + 1 := by omega
          have hm2 : (m' + 1) % 2 = 0 := by omega
          refine ⟨by rw [hsub, ← Nat.testBit_div_two]; exact hpbit, by omega, fun j hkj hjk ↦ ?_⟩
          rcases eq_or_lt_of_le hkj with rfl | hlt
          · simp [Nat.testBit_zero, hm2]
          · have hj : j - k = (j - (k + 1)) + 1 := by omega
            rw [hj, ← Nat.testBit_div_two]; exact hprev j hlt hjk
      · intro hnone j hkj hjk hjn
        simp only [findPivotAux] at hnone; split_ifs at hnone with hk hbit
        · have hm2 : (m' + 1) % 2 = 0 := by omega
          rcases eq_or_lt_of_le hkj with rfl | hlt
          · simp [Nat.testBit_zero, hm2]
          · have hj : j - k = (j - (k + 1)) + 1 := by omega
            rw [hj, ← Nat.testBit_div_two]
            exact (ih ((m' + 1) / 2) (k + 1)).2 hnone j hlt (by omega) hjn
        · omega

/-- Pivot found by `findPivot` is the least set bit of `x`. -/
theorem findPivot_some {n : ℕ} {x : BitVec n} {p : Fin n} (hp : findPivot x = some p) :
    x.getLsbD p.val = true ∧ ∀ j < p.val, x.getLsbD j = false := by
  have hs := (findPivotAux_spec (n := n) n x.toNat 0).1 p hp
  exact ⟨by simpa [BitVec.testBit_toNat] using hs.1,
    fun j hj ↦ by simpa [BitVec.testBit_toNat] using hs.2.2 j (Nat.zero_le j) hj⟩

/-- `findPivot x = none` implies `x = 0#n`. -/
theorem findPivot_none {n : ℕ} {x : BitVec n} (hnone : findPivot x = none) : x = 0#n :=
  BitVec.eq_of_getLsbD_eq fun j hj ↦ by
    rw [BitVec.getLsbD_zero, ← BitVec.testBit_toNat]
    exact (findPivotAux_spec (n := n) n x.toNat 0).2 hnone j (Nat.zero_le j) (by omega) hj

@[simp] theorem reduceBV_nil {n : ℕ} (x : BitVec n) : reduceBV [] x = x := rfl

@[simp] theorem reduceBV_cons {n : ℕ} (r : Fin n × BitVec n) (rest : EchelonBV n) (x : BitVec n) :
    reduceBV (r :: rest) x = reduceBV rest (if x.getLsbD r.1.val then x ^^^ r.2 else x) := by
  dsimp [reduceBV]; split_ifs <;> rfl

/-- Reduction error `x ^^^ reduceBV B x` lies in `toSubmoduleBV B`. -/
theorem reduceBV_xor_mem {n : ℕ} (B : EchelonBV n) (x : BitVec n) :
    bvToVec (x ^^^ reduceBV B x) ∈ toSubmoduleBV B := by
  induction B generalizing x with
  | nil => simp [toSubmoduleBV]
  | cons r rest ih =>
    rw [reduceBV_cons]
    have hsub : toSubmoduleBV rest ≤ toSubmoduleBV (r :: rest) :=
      Submodule.span_mono fun _ ⟨q, hq, hv⟩ ↦ ⟨q, List.mem_cons_of_mem r hq, hv⟩
    by_cases hb : x.getLsbD r.1.val
    · simp only [hb, ↓reduceIte]
      rw [← bv_xor_cancel_left r.2 x (reduceBV rest (x ^^^ r.2)), bvToVec_xor]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨r, List.mem_cons_self, rfl⟩)
        (hsub (ih (x ^^^ r.2)))
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hsub (ih x)

/-- Every pivot bit in a valid echelon list `B` is cleared in `reduceBV B x`. -/
theorem getLsbD_reduceBV_mem {n : ℕ} {B : EchelonBV n} (hB : isEchelonBV B = true)
    (x : BitVec n) {r : Fin n × BitVec n} (hr : r ∈ B) :
    (reduceBV B x).getLsbD r.1.val = false := by
  have hkeep : ∀ (E : EchelonBV n) (y : BitVec n) (k : ℕ), y.getLsbD k = false →
      (∀ q ∈ E, q.2.getLsbD k = false) → (reduceBV E y).getLsbD k = false := fun E ↦ by
    induction E with
    | nil => exact fun _ _ hy _ ↦ hy
    | cons q rest ih =>
      intro y k hy hE; rw [reduceBV_cons]
      refine ih _ k ?_ (fun s hs ↦ hE s (List.mem_cons_of_mem q hs))
      by_cases hb : y.getLsbD q.1.val
      · simp only [hb, ↓reduceIte, BitVec.getLsbD_xor, hy, hE q List.mem_cons_self]; rfl
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hy
  induction B generalizing x with
  | nil => cases hr
  | cons q rest ih =>
    simp only [isEchelonBV, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hB
    rcases hB with ⟨⟨hqbit, hrest0⟩, hrest_ech⟩; rw [reduceBV_cons]
    rcases List.mem_cons.mp hr with rfl | hrmem
    · apply hkeep rest _ _ _ hrest0
      by_cases hx : x.getLsbD r.1.val
      · simp only [hx, ↓reduceIte, BitVec.getLsbD_xor, hqbit]; rfl
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
    · exact ih hrest_ech _ hrmem

private lemma toSubmoduleBV_cons {n : ℕ} (r : Fin n × BitVec n) (rest : EchelonBV n) :
    toSubmoduleBV (r :: rest) = Submodule.span (ZMod 2) {bvToVec r.2} ⊔ toSubmoduleBV rest := by
  simp only [toSubmoduleBV, List.mem_cons]; rw [← Submodule.span_union]; congr 1; ext v
  simp [eq_comm]

private lemma toSubmoduleBV_append {n : ℕ} (B₁ B₂ : EchelonBV n) :
    toSubmoduleBV (B₁ ++ B₂) = toSubmoduleBV B₁ ⊔ toSubmoduleBV B₂ := by
  induction B₁ with
  | nil => simp [toSubmoduleBV]
  | cons r rest ih => simp [toSubmoduleBV_cons, ih, sup_assoc]

private lemma getLsbD_zero_of_mem_toSubmoduleBV {n : ℕ} {B : EchelonBV n} (k : Fin n)
    (hB : ∀ r ∈ B, r.2.getLsbD k.val = false) {v : Fin n → ZMod 2}
    (hv : v ∈ toSubmoduleBV B) : v k = 0 := by
  change v ∈ Submodule.span (ZMod 2) {w | ∃ r ∈ B, bvToVec r.2 = w} at hv
  induction hv using Submodule.span_induction with
  | mem _ hw => rcases hw with ⟨r, hr, rfl⟩; simp only [bvToVec, hB r hr]; rfl
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

/-- `reduceBV B x = 0#n` if and only if `bvToVec x` lies in `toSubmoduleBV B`. -/
theorem reduceBV_eq_zero_iff {n : ℕ} {B : EchelonBV n} (hB : isEchelonBV B = true)
    (x : BitVec n) : reduceBV B x = 0#n ↔ bvToVec x ∈ toSubmoduleBV B := by
  constructor
  · intro hzero; have hmem := reduceBV_xor_mem B x; rwa [hzero, BitVec.xor_zero] at hmem
  · intro hx; induction B generalizing x with
    | nil =>
      simp only [toSubmoduleBV, List.not_mem_nil, false_and, exists_false,
        Set.ofPred_false, Submodule.span_empty, Submodule.mem_bot] at hx
      rw [reduceBV_nil]; exact bvToVec_injective n (by simpa using hx)
    | cons r rest ih =>
      simp only [isEchelonBV, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hB
      rcases hB with ⟨⟨hrbit, hrest0⟩, hrest_ech⟩
      rw [toSubmoduleBV_cons, Submodule.mem_sup] at hx
      rcases hx with ⟨_, hv₁, v₂, hv₂, hsum⟩
      rcases Submodule.mem_span_singleton.mp hv₁ with ⟨c, rfl⟩
      have hv₂p : v₂ r.1 = 0 := getLsbD_zero_of_mem_toSubmoduleBV r.1 hrest0 hv₂
      have hrp : bvToVec r.2 r.1 = 1 := by simp [bvToVec, hrbit]
      have hxp : bvToVec x r.1 = c := by simpa [hrp, hv₂p] using (congrFun hsum r.1).symm
      rw [reduceBV_cons]; rcases zmod2_eq_zero_or_one c with rfl | rfl
      · have hxbit : x.getLsbD r.1.val = false :=
          Bool.eq_false_iff.mpr fun h ↦ by simp [bvToVec, h] at hxp
        simp only [hxbit, Bool.false_eq_true, ↓reduceIte, zero_smul, zero_add] at hsum ⊢
        exact ih hrest_ech _ (hsum ▸ hv₂)
      · have hxbit : x.getLsbD r.1.val = true := by simp only [bvToVec] at hxp; split_ifs at hxp <;>
          first | assumption | exact absurd hxp.symm one_ne_zero
        simp only [hxbit, ↓reduceIte]; apply ih hrest_ech
        have hxr : bvToVec (x ^^^ r.2) = v₂ := by
          rw [bvToVec_xor, ← hsum]; funext j; simp [zmod2_add_self, add_comm, add_left_comm]
        rwa [hxr]

/-- Appending a pivot-cleared row preserves `isEchelonBV`. -/
theorem isEchelonBV_append_singleton {n : ℕ} {B : EchelonBV n}
    (hB : isEchelonBV B = true) {p : Fin n} {y : BitVec n}
    (hyp : y.getLsbD p.val = true) (hy0 : ∀ r ∈ B, y.getLsbD r.1.val = false) :
    isEchelonBV (B ++ [(p, y)]) = true := by
  induction B with
  | nil => simp [isEchelonBV, hyp]
  | cons q rest ih =>
    simp only [List.cons_append, isEchelonBV, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at hB ⊢
    rcases hB with ⟨⟨hq, hrest0⟩, hrest_ech⟩
    refine ⟨⟨hq, fun r hr ↦ ?_⟩, ih hrest_ech (fun r hr ↦ hy0 r (List.mem_cons_of_mem q hr))⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hrest0 r hr
    · rw [List.mem_singleton.mp hr]; exact hy0 q List.mem_cons_self

/-- Inserting any vector preserves `isEchelonBV`. -/
theorem isEchelonBV_insertBV {n : ℕ} {B : EchelonBV n} (hB : isEchelonBV B = true)
    (x : BitVec n) : isEchelonBV (insertBV B x) = true := by
  dsimp only [insertBV]; cases hp : findPivot (reduceBV B x) with
  | none => exact hB
  | some p =>
    simp only [snocStrict_eq_append]
    exact isEchelonBV_append_singleton hB (findPivot_some hp).1
      (fun _ hr ↦ getLsbD_reduceBV_mem hB x hr)

private lemma echelonFoldBV_eq {n : ℕ} (ys : List (BitVec n)) (B : EchelonBV n) :
    echelonFoldBV ys B = ys.foldl insertBV B := by
  induction ys generalizing B with
  | nil => rfl
  | cons y rest ih => dsimp [echelonFoldBV]; cases h : insertBV B y <;> simp [ih]

/-- `echelonOfListBV xs` always produces a valid echelon list. -/
theorem isEchelonBV_echelonOfListBV {n : ℕ} (xs : List (BitVec n)) :
    isEchelonBV (echelonOfListBV xs) = true := by
  rw [echelonOfListBV, echelonFoldBV_eq]
  have step : ∀ (ys : List (BitVec n)) (B : EchelonBV n),
      isEchelonBV B = true → isEchelonBV (ys.foldl insertBV B) = true := fun ys ↦ by
    induction ys with
    | nil => exact fun _ h ↦ h
    | cons y rest ih => exact fun B hB ↦ ih _ (isEchelonBV_insertBV hB y)
  exact step xs [] rfl

/-- Inserting `x` adds `bvToVec x` to `toSubmoduleBV B`. -/
theorem toSubmoduleBV_insertBV {n : ℕ} {B : EchelonBV n} (hB : isEchelonBV B = true)
    (x : BitVec n) :
    toSubmoduleBV (insertBV B x) = toSubmoduleBV B ⊔ Submodule.span (ZMod 2) {bvToVec x} := by
  dsimp only [insertBV]; have hxy := reduceBV_xor_mem B x
  cases hp : findPivot (reduceBV B x) with
  | none =>
    symm; exact sup_of_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ((reduceBV_eq_zero_iff hB x).mp (findPivot_none hp))))
  | some p =>
    simp only [snocStrict_eq_append, toSubmoduleBV_append, toSubmoduleBV_cons]
    simp only [toSubmoduleBV, List.not_mem_nil, false_and, exists_false, Set.ofPred_false,
      Submodule.span_empty, sup_bot_eq]
    apply le_antisymm <;> refine sup_le le_sup_left (Submodule.span_le.mpr fun _ h ↦ ?_) <;>
      rw [Set.mem_singleton_iff.mp h]
    · rw [show bvToVec (reduceBV B x) = bvToVec x + bvToVec (x ^^^ reduceBV B x) from by
        rw [← bvToVec_xor, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]]
      exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left hxy)
    · rw [show bvToVec x = bvToVec (x ^^^ reduceBV B x) + bvToVec (reduceBV B x) from by
        rw [← bvToVec_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hxy)
        (Submodule.mem_sup_right (Submodule.subset_span rfl))

/-- `echelonOfListBV xs` spans the exact same subspace as `xs`. -/
theorem toSubmoduleBV_echelonOfListBV {n : ℕ} (xs : List (BitVec n)) :
    toSubmoduleBV (echelonOfListBV xs) = spanBV xs := by
  rw [echelonOfListBV, echelonFoldBV_eq]
  have step : ∀ (ys : List (BitVec n)) (B : EchelonBV n), isEchelonBV B = true →
      toSubmoduleBV (ys.foldl insertBV B) = toSubmoduleBV B ⊔ spanBV ys := fun ys ↦ by
    induction ys with
    | nil => intro B _; simp [spanBV]
    | cons y rest ih =>
      intro B hB
      rw [List.foldl_cons, ih _ (isEchelonBV_insertBV hB y), toSubmoduleBV_insertBV hB y,
        sup_assoc]
      congr 1; simp only [spanBV, List.mem_cons]; rw [← Submodule.span_union]; congr 1; ext v
      simp [eq_comm]
  simpa [toSubmoduleBV] using step xs [] rfl

/-- Dimension of `toSubmoduleBV B` equals `B.length` when `isEchelonBV B = true`. -/
theorem finrank_toSubmoduleBV {n : ℕ} {B : EchelonBV n} (hB : isEchelonBV B = true) :
    Module.finrank (ZMod 2) (toSubmoduleBV B) = B.length := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction B with
  | nil =>
    rw [show toSubmoduleBV ([] : EchelonBV n) = ⊥ from by simp [toSubmoduleBV, Set.ofPred_false],
      finrank_bot]; rfl
  | cons r rest ih =>
    simp only [isEchelonBV, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hB
    rcases hB with ⟨⟨hrbit, hrest0⟩, hrest_ech⟩
    have hrne : bvToVec r.2 ≠ 0 := fun h0 ↦ by
      have := congrFun h0 r.1; simp [bvToVec, hrbit] at this
    have hdisj : Submodule.span (ZMod 2) {bvToVec r.2} ⊓ toSubmoduleBV rest = ⊥ := by
      rw [eq_bot_iff]; rintro v ⟨hv1, hv2⟩
      rcases Submodule.mem_span_singleton.mp hv1 with ⟨c, rfl⟩
      have hc0 := getLsbD_zero_of_mem_toSubmoduleBV r.1 hrest0 hv2
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp_all [bvToVec]
    have hrank := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod 2) {bvToVec r.2}) (toSubmoduleBV rest)
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hrne, ih hrest_ech] at hrank
    rw [toSubmoduleBV_cons]; simpa [Nat.add_comm] using hrank

/-- Cardinality of `toSubmoduleBV B` equals `2 ^ B.length`. -/
theorem card_toSubmoduleBV {n : ℕ} {B : EchelonBV n} (hB : isEchelonBV B = true) :
    Nat.card (toSubmoduleBV B) = 2 ^ B.length := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card,
    finrank_toSubmoduleBV hB]

/-- Linear independence of the rows of a valid echelon list. -/
theorem eq_zero_of_sum_isEchelonBV {n : ℕ} {B : EchelonBV n} (hB : isEchelonBV B = true)
    (a : Fin B.length → ZMod 2) (hsum : ∑ i : Fin B.length, a i • bvToVec (B[i]).2 = 0) :
    a = 0 := by
  induction B with
  | nil => exact funext fun i ↦ i.elim0
  | cons r rest ih =>
    simp only [isEchelonBV, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hB
    rcases hB with ⟨⟨hrbit, hrest0⟩, hrest_ech⟩
    have hsum' := hsum; erw [Fin.sum_univ_succ] at hsum'
    have ha0 : a 0 = 0 := by
      have h0 := congrFun hsum' r.1
      have hrest_z : ∀ j : Fin rest.length, bvToVec (rest[j]).2 r.1 = 0 := fun j ↦ by
        have hmem : (rest[j.val]).2.getLsbD r.1.val = false :=
          hrest0 (rest[j.val]) (List.getElem_mem j.isLt)
        simp only [bvToVec]
        change (if (rest[j.val]).2.getLsbD r.1.val = true then (1 : ZMod 2) else 0) = 0
        rw [hmem]; rfl
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      have hsum0 : (∑ x : Fin rest.length, a x.succ * bvToVec ((r :: rest)[x.succ]).2 r.1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          change a x.succ * bvToVec (rest[x]).2 r.1 = 0; rw [hrest_z x, mul_zero]
      change a 0 * bvToVec r.2 r.1 + _ = 0 at h0
      rw [hsum0, add_zero] at h0
      have h1 : bvToVec r.2 r.1 = 1 := by simp [bvToVec, hrbit]
      rwa [h1, mul_one] at h0
    have ha_rest := ih hrest_ech (fun j ↦ a j.succ) (by simpa [ha0] using hsum')
    funext i; exact Fin.cases ha0 (fun j ↦ congrFun ha_rest j) i

/-- A list whose mapped vectors form a valid echelon list has no duplicate elements. -/
theorem isEchelonBV_map_nodup {n : ℕ} {α : Type*} {L : List α} {f : α → Fin n × BitVec n}
    (h : isEchelonBV (L.map f) = true) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [List.map_cons, isEchelonBV, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true', List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at h
    refine List.nodup_cons.mpr ⟨fun ha ↦ ?_, ih h.2⟩
    exact Bool.false_ne_true ((h.1.2 a ha).symm.trans h.1.1)

/-! ### Left-Zero Elimination (`elimLeftBV`) and Zassenhaus Intersection -/

/-- Reduce `(k, v) : BitVec k × BitVec n` modulo a left-echelon pair list `E`. -/
@[expose] def reducePairBV {k n : ℕ} :
    List (Fin k × BitVec k × BitVec n) → BitVec k × BitVec n → BitVec k × BitVec n
  | [], kv => kv
  | row :: rest, kv =>
    if kv.1.getLsbD row.1.val then
      match kv.1 ^^^ row.2.1 with
      | ⟨⟨a, ha⟩⟩ => match kv.2 ^^^ row.2.2 with
        | ⟨⟨b, hb⟩⟩ => reducePairBV rest (⟨⟨a, ha⟩⟩, ⟨⟨b, hb⟩⟩)
    else reducePairBV rest kv

/-- Eliminate the left `k` bits of `pairs`, accumulating `(leftEchelonWithTags, rightKernel)`. -/
@[expose] def elimLeftAux {k n : ℕ} : List (BitVec k × BitVec n) →
    List (Fin k × BitVec k × BitVec n) → EchelonBV n →
    List (Fin k × BitVec k × BitVec n) × EchelonBV n
  | [], E, K => (E, K)
  | kv :: rest, E, K =>
    let rw := reducePairBV E kv
    match findPivot rw.1 with
    | none => match insertBV K rw.2 with
      | [] => elimLeftAux rest E [] | r :: rs => elimLeftAux rest E (r :: rs)
    | some p => match snocStrict E (p, rw.1, rw.2) with
      | [] => elimLeftAux rest [] K | r :: rs => elimLeftAux rest (r :: rs) K

/-- Eliminate the left `k` bits of `pairs`, returning `(leftEchelonWithTags, rightKernel)`. -/
@[expose] def elimLeftBV {k n : ℕ} (pairs : List (BitVec k × BitVec n)) :
    List (Fin k × BitVec k × BitVec n) × EchelonBV n := elimLeftAux pairs [] []

/-- Zassenhaus intersection of `spanBV A` and `spanBV B` as an `EchelonBV n`. -/
@[expose] def zassenhausInterBV {n : ℕ} (A B : List (BitVec n)) : EchelonBV n :=
  (elimLeftBV ((A.map fun a ↦ (a, a)) ++ (B.map fun b ↦ (b, 0#n)))).2

/-- Submodule of `(Fin k → ZMod 2) × (Fin n → ZMod 2)` spanned by `xs`. -/
def pairSpanBV {k n : ℕ} (xs : List (BitVec k × BitVec n)) :
    Submodule (ZMod 2) ((Fin k → ZMod 2) × (Fin n → ZMod 2)) :=
  Submodule.span (ZMod 2) {z | ∃ p ∈ xs, (bvToVec p.1, bvToVec p.2) = z}

theorem pairSpanBV_def {k n : ℕ} (xs : List (BitVec k × BitVec n)) :
    pairSpanBV xs = Submodule.span (ZMod 2) {z | ∃ p ∈ xs, (bvToVec p.1, bvToVec p.2) = z} := by
  rfl

@[simp] theorem reducePairBV_cons {k n : ℕ} (row : Fin k × BitVec k × BitVec n)
    (rest : List (Fin k × BitVec k × BitVec n)) (kv : BitVec k × BitVec n) :
    reducePairBV (row :: rest) kv =
      if kv.1.getLsbD row.1.val then
        reducePairBV rest (kv.1 ^^^ row.2.1, kv.2 ^^^ row.2.2) else reducePairBV rest kv := by
  dsimp [reducePairBV]; split_ifs <;> rfl

/-- Left coordinate of `reducePairBV` agrees with `reduceBV` on the left projections. -/
theorem reducePairBV_fst {k n : ℕ} (E : List (Fin k × BitVec k × BitVec n))
    (kv : BitVec k × BitVec n) :
    (reducePairBV E kv).1 = reduceBV (E.map fun r ↦ (r.1, r.2.1)) kv.1 := by
  induction E generalizing kv with
  | nil => rfl
  | cons row rest ih =>
    rw [reducePairBV_cons, List.map_cons, reduceBV_cons]
    by_cases hb : kv.1.getLsbD row.1.val
    · simp only [hb, ↓reduceIte]; exact ih (kv.1 ^^^ row.2.1, kv.2 ^^^ row.2.2)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ih kv

/-- Reduction difference of `reducePairBV` lies in `pairSpanBV (E.map Prod.snd)`. -/
theorem reducePairBV_xor_mem {k n : ℕ} (E : List (Fin k × BitVec k × BitVec n))
    (kv : BitVec k × BitVec n) :
    (bvToVec (kv.1 ^^^ (reducePairBV E kv).1), bvToVec (kv.2 ^^^ (reducePairBV E kv).2)) ∈
      pairSpanBV (E.map Prod.snd) := by
  induction E generalizing kv with
  | nil => simp [reducePairBV, pairSpanBV, BitVec.xor_self]
  | cons row rest ih =>
    have hsub : pairSpanBV (rest.map Prod.snd) ≤ pairSpanBV ((row :: rest).map Prod.snd) :=
      Submodule.span_mono fun _ ⟨q, hq, h⟩ ↦ ⟨q, List.mem_cons_of_mem row.2 hq, h⟩
    rw [reducePairBV_cons]
    by_cases hb : kv.1.getLsbD row.1.val
    · simp only [hb, ↓reduceIte]
      have hmem := hsub (ih (kv.1 ^^^ row.2.1, kv.2 ^^^ row.2.2))
      rw [show (bvToVec (kv.1 ^^^ (reducePairBV rest (kv.1 ^^^ row.2.1, kv.2 ^^^ row.2.2)).1),
          bvToVec (kv.2 ^^^ (reducePairBV rest (kv.1 ^^^ row.2.1, kv.2 ^^^ row.2.2)).2)) =
          (bvToVec row.2.1, bvToVec row.2.2) +
          (bvToVec ((kv.1 ^^^ row.2.1) ^^^
            (reducePairBV rest (kv.1 ^^^ row.2.1, kv.2 ^^^ row.2.2)).1),
           bvToVec ((kv.2 ^^^ row.2.2) ^^^
            (reducePairBV rest (kv.1 ^^^ row.2.1, kv.2 ^^^ row.2.2)).2)) from by
        ext j <;> simp [← bvToVec_xor, bv_xor_cancel_left]]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨row.2, List.mem_map_of_mem
        List.mem_cons_self, rfl⟩) hmem
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hsub (ih kv)

/-- Full specification of `elimLeftBV`. -/
theorem elimLeftBV_spec {k n : ℕ} (pairs : List (BitVec k × BitVec n)) :
    let st := elimLeftBV pairs
    isEchelonBV (st.1.map fun r ↦ (r.1, r.2.1)) = true ∧ isEchelonBV st.2 = true ∧
    pairSpanBV (st.1.map Prod.snd) ≤ pairSpanBV pairs ∧
    (toSubmoduleBV st.2).map (LinearMap.inr (ZMod 2) (Fin k → ZMod 2) (Fin n → ZMod 2)) ≤
      pairSpanBV pairs ∧
    (∀ z ∈ pairSpanBV pairs,
      ∃ r ∈ pairSpanBV (st.1.map Prod.snd), ∃ v ∈ toSubmoduleBV st.2, z = r + (0, v)) := by
  have elimLeftAux_none : ∀ (kv : BitVec k × BitVec n) (rest) (E) (K : EchelonBV n),
      findPivot (reducePairBV E kv).1 = none →
      elimLeftAux (kv :: rest) E K = elimLeftAux rest E (insertBV K (reducePairBV E kv).2) := by
    intro kv rest E K hp; dsimp [elimLeftAux]; rw [hp]
    cases insertBV K (reducePairBV E kv).2 <;> rfl
  have elimLeftAux_some : ∀ (kv : BitVec k × BitVec n) (rest) (E) (K : EchelonBV n) {p : Fin k},
      findPivot (reducePairBV E kv).1 = some p →
      elimLeftAux (kv :: rest) E K =
        elimLeftAux rest (E ++ [(p, (reducePairBV E kv).1, (reducePairBV E kv).2)]) K := by
    intro kv rest E K p hp; dsimp [elimLeftAux]; rw [hp]; dsimp only
    rw [snocStrict_eq_append]; cases E <;> rfl
  have hstep : ∀ (ys : List (BitVec k × BitVec n))
      (E : List (Fin k × BitVec k × BitVec n)) (K : EchelonBV n),
      isEchelonBV (E.map fun r ↦ (r.1, r.2.1)) = true → isEchelonBV K = true →
      pairSpanBV (E.map Prod.snd) ≤ pairSpanBV pairs →
      (toSubmoduleBV K).map (LinearMap.inr (ZMod 2) (Fin k → ZMod 2) (Fin n → ZMod 2)) ≤
        pairSpanBV pairs →
      pairSpanBV ys ≤ pairSpanBV pairs →
      let st := elimLeftAux ys E K
      isEchelonBV (st.1.map fun r ↦ (r.1, r.2.1)) = true ∧ isEchelonBV st.2 = true ∧
      pairSpanBV (st.1.map Prod.snd) ≤ pairSpanBV pairs ∧
      (toSubmoduleBV st.2).map (LinearMap.inr (ZMod 2) (Fin k → ZMod 2) (Fin n → ZMod 2)) ≤
        pairSpanBV pairs ∧
      (∀ z ∈ pairSpanBV ys ⊔ pairSpanBV (E.map Prod.snd) ⊔
          (toSubmoduleBV K).map (LinearMap.inr (ZMod 2) (Fin k → ZMod 2) (Fin n → ZMod 2)),
        ∃ r ∈ pairSpanBV (st.1.map Prod.snd), ∃ v ∈ toSubmoduleBV st.2, z = r + (0, v)) := by
    intro ys; induction ys with
    | nil =>
      intro E K he1 he2 h1 h2 _; refine ⟨he1, he2, h1, h2, fun z hz ↦ ?_⟩
      simp only [pairSpanBV, List.not_mem_nil, false_and, exists_false, Set.ofPred_false,
        Submodule.span_empty, bot_sup_eq] at hz
      rcases Submodule.mem_sup.mp hz with ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨r, hr, v, hv, rfl⟩
    | cons kv rest ih =>
      intro E K he1 he2 h1 h2 hys; set rw := reducePairBV E kv
      have hkv_in : (bvToVec kv.1, bvToVec kv.2) ∈ pairSpanBV pairs :=
        hys (Submodule.subset_span ⟨kv, List.mem_cons_self, rfl⟩)
      have hrw_in : (bvToVec rw.1, bvToVec rw.2) ∈ pairSpanBV pairs := by
        rw [show (bvToVec rw.1, bvToVec rw.2) = (bvToVec kv.1, bvToVec kv.2) +
            (bvToVec (kv.1 ^^^ rw.1), bvToVec (kv.2 ^^^ rw.2)) from by
          ext j <;> simp [← bvToVec_xor, ← BitVec.xor_assoc, BitVec.xor_self]]
        exact Submodule.add_mem _ hkv_in (h1 (reducePairBV_xor_mem E kv))
      have hrest_sub : pairSpanBV rest ≤ pairSpanBV pairs := by
        refine le_trans ?_ hys
        rw [pairSpanBV, pairSpanBV, Submodule.span_le]
        exact fun _ ⟨p, hp, h⟩ ↦ Submodule.subset_span ⟨p, List.mem_cons_of_mem kv hp, h⟩
      have hcons : pairSpanBV (kv :: rest) =
          Submodule.span (ZMod 2) {(bvToVec kv.1, bvToVec kv.2)} ⊔ pairSpanBV rest := by
        simp only [pairSpanBV, List.mem_cons]; rw [← Submodule.span_union]; congr 1; ext v
        simp [eq_comm]
      have hkv_eq : (bvToVec kv.1, bvToVec kv.2) =
          (bvToVec (kv.1 ^^^ rw.1), bvToVec (kv.2 ^^^ rw.2)) + (bvToVec rw.1, bvToVec rw.2) := by
        ext j <;> simp [← bvToVec_xor, BitVec.xor_assoc, BitVec.xor_self]
      cases hp : findPivot rw.1 with
      | none =>
        rw [elimLeftAux_none kv rest E K hp]
        have hrw0 : rw.1 = 0#k := findPivot_none hp
        have h2' : (toSubmoduleBV (insertBV K rw.2)).map
            (LinearMap.inr (ZMod 2) (Fin k → ZMod 2) (Fin n → ZMod 2)) ≤ pairSpanBV pairs := by
          rw [toSubmoduleBV_insertBV he2, Submodule.map_sup, sup_le_iff]; refine ⟨h2, ?_⟩
          rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, hq, rfl⟩
          rw [Set.mem_singleton_iff.mp hq]; simpa [hrw0] using hrw_in
        rcases ih E (insertBV K rw.2) he1 (isEchelonBV_insertBV he2 rw.2) h1 h2' hrest_sub with
          ⟨he1', he2', h1', h2'', hdecomp⟩
        refine ⟨he1', he2', h1', h2'', fun z hz ↦ hdecomp z ?_⟩
        rw [hcons] at hz
        have hle2 : (toSubmoduleBV K).map
            (LinearMap.inr (ZMod 2) (Fin k → ZMod 2) (Fin n → ZMod 2)) ≤
            (toSubmoduleBV (insertBV K rw.2)).map
              (LinearMap.inr (ZMod 2) (Fin k → ZMod 2) (Fin n → ZMod 2)) :=
          Submodule.map_mono ((toSubmoduleBV_insertBV he2 rw.2).symm ▸ le_sup_left)
        refine (sup_le (sup_le (sup_le ?_ (le_sup_of_le_left le_sup_left))
          (le_sup_of_le_left le_sup_right)) (le_sup_of_le_right hle2)) hz
        rw [Submodule.span_le]; rintro _ hq; rw [Set.mem_singleton_iff.mp hq, hkv_eq]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right
          (reducePairBV_xor_mem E kv)))
          (Submodule.mem_sup_right ⟨bvToVec rw.2, ?_, by simp [hrw0]⟩)
        exact (toSubmoduleBV_insertBV he2 rw.2).symm ▸
          Submodule.mem_sup_right (Submodule.subset_span rfl)
      | some p =>
        rw [elimLeftAux_some kv rest E K hp]
        have he1' : isEchelonBV ((E ++ [(p, rw.1, rw.2)]).map fun r ↦ (r.1, r.2.1)) = true := by
          rw [List.map_append, List.map_singleton]
          exact isEchelonBV_append_singleton he1 (findPivot_some hp).1 (fun r hr ↦ by
            have := getLsbD_reduceBV_mem he1 kv.1 hr; rwa [← reducePairBV_fst] at this)
        have h1' : pairSpanBV ((E ++ [(p, rw.1, rw.2)]).map Prod.snd) ≤ pairSpanBV pairs := by
          rw [List.map_append, List.map_singleton]
          simp only [pairSpanBV, List.mem_append, List.mem_singleton]
          rw [Submodule.span_le]; rintro _ ⟨q, hq | rfl, rfl⟩
          · exact h1 (Submodule.subset_span ⟨q, hq, rfl⟩)
          · exact hrw_in
        rcases ih (E ++ [(p, rw.1, rw.2)]) K he1' he2 h1' h2 hrest_sub with
          ⟨he1'', he2'', h1'', h2'', hdecomp⟩
        refine ⟨he1'', he2'', h1'', h2'', fun z hz ↦ hdecomp z ?_⟩
        rw [hcons] at hz
        have hacc_le : pairSpanBV (E.map Prod.snd) ≤
            pairSpanBV ((E ++ [(p, rw.1, rw.2)]).map Prod.snd) :=
          Submodule.span_mono fun _ ⟨q, hq, h⟩ ↦ ⟨q, by simp [hq], h⟩
        refine (sup_le (sup_le (sup_le ?_ (le_sup_of_le_left le_sup_left))
          (le_sup_of_le_left (le_sup_of_le_right hacc_le))) le_sup_right) hz
        rw [Submodule.span_le]; rintro _ hq; rw [Set.mem_singleton_iff.mp hq, hkv_eq]
        refine Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.add_mem _
          (hacc_le (reducePairBV_xor_mem E kv)) (Submodule.subset_span ⟨rw, by simp, rfl⟩)))
  rcases hstep pairs [] [] rfl rfl (by simp [pairSpanBV]) (by simp [toSubmoduleBV]) le_rfl with
    ⟨he1, he2, h1, h2, hdecomp⟩
  exact ⟨he1, he2, h1, h2, fun z hz ↦
    hdecomp z (Submodule.mem_sup_left (Submodule.mem_sup_left hz))⟩

/-- Membership of `(0, v)` in `pairSpanBV pairs` is equivalent to `v ∈ toSubmoduleBV K`. -/
theorem pairSpanBV_fst_zero_mem_elimLeftBV {k n : ℕ} (pairs : List (BitVec k × BitVec n))
    {v : Fin n → ZMod 2} :
    ((0 : Fin k → ZMod 2), v) ∈ pairSpanBV pairs ↔ v ∈ toSubmoduleBV (elimLeftBV pairs).2 := by
  rcases elimLeftBV_spec pairs with ⟨he1, _, _, h2, hdecomp⟩
  constructor
  · intro hv; rcases hdecomp ((0 : Fin k → ZMod 2), v) hv with ⟨r, hr, w, hw, heq⟩
    have hr_sum : ∀ z ∈ pairSpanBV ((elimLeftBV pairs).1.map Prod.snd),
        ∃ a : Fin ((elimLeftBV pairs).1.map fun q ↦ (q.1, q.2.1)).length → ZMod 2,
          z.1 = ∑ i, a i • bvToVec (((elimLeftBV pairs).1.map fun q ↦ (q.1, q.2.1))[i]).2 ∧
          z.2 = ∑ i, a i • bvToVec ((elimLeftBV pairs).1[i.val]).2.2 := fun z hz ↦ by
      rw [pairSpanBV] at hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        rcases List.getElem_of_mem hq with ⟨idx, hlt, rfl⟩
        let i0 : Fin ((elimLeftBV pairs).1.map fun q ↦ (q.1, q.2.1)).length :=
          ⟨idx, by simpa using hlt⟩
        refine ⟨Pi.single i0 1, ?_, ?_⟩
        · rw [Finset.sum_eq_single i0]
          · simp [i0]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · simp
        · rw [Finset.sum_eq_single i0]
          · simp [i0]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · simp
      | zero => exact ⟨0, by simp, by simp⟩
      | add _ _ _ _ ha hb =>
        rcases ha with ⟨a, ha1, ha2⟩; rcases hb with ⟨b, hb1, hb2⟩
        exact ⟨a + b, by simp [ha1, hb1, add_smul, Finset.sum_add_distrib],
          by simp [ha2, hb2, add_smul, Finset.sum_add_distrib]⟩
      | smul s _ _ ha =>
        rcases ha with ⟨a, ha1, ha2⟩
        exact ⟨s • a, by simp [ha1, smul_smul, Finset.smul_sum],
          by simp [ha2, smul_smul, Finset.smul_sum]⟩
    rcases hr_sum r hr with ⟨a, hr1, hr2⟩
    have hr1_zero : r.1 = 0 := by simpa using congrArg Prod.fst heq.symm
    have ha0 := eq_zero_of_sum_isEchelonBV he1 a (hr1.symm.trans hr1_zero)
    have hr2_zero : r.2 = 0 := by simp [hr2, ha0]
    have hvw : v = w := by simpa [hr2_zero] using congrArg Prod.snd heq
    rwa [hvw]
  · intro hv; exact h2 (Submodule.mem_map_of_mem hv)

/-- Zassenhaus intersection `zassenhausInterBV A B` is a valid echelon list. -/
theorem isEchelonBV_zassenhausInterBV {n : ℕ} (A B : List (BitVec n)) :
    isEchelonBV (zassenhausInterBV A B) = true := (elimLeftBV_spec _).2.1

private lemma pairSpanBV_zassenhaus_subset {n : ℕ} (A B : List (BitVec n)) :
    pairSpanBV ((A.map fun a ↦ (a, a)) ++ (B.map fun b ↦ (b, 0#n))) ≤
      (spanBV A).comap (LinearMap.snd _ _ _) ⊓
        (spanBV B).comap (LinearMap.fst _ _ _ + LinearMap.snd _ _ _) := by
  rw [pairSpanBV, Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩
  rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
  · refine ⟨Submodule.subset_span ⟨x, hx, rfl⟩, ?_⟩
    change bvToVec x + bvToVec x ∈ spanBV B
    rw [show bvToVec x + bvToVec x = 0 from funext fun _ ↦ zmod2_add_self _]
    exact (spanBV B).zero_mem
  · refine ⟨by simp [(spanBV A).zero_mem], ?_⟩
    change bvToVec x + bvToVec (0#n) ∈ spanBV B
    rw [bvToVec_zero, add_zero]; exact Submodule.subset_span ⟨x, hx, rfl⟩

/-- Zassenhaus intersection computes the intersection `spanBV A ⊓ spanBV B`. -/
theorem toSubmoduleBV_zassenhausInterBV {n : ℕ} (A B : List (BitVec n)) :
    toSubmoduleBV (zassenhausInterBV A B) = spanBV A ⊓ spanBV B := by
  ext u; rw [zassenhausInterBV, ← pairSpanBV_fst_zero_mem_elimLeftBV]; constructor
  · intro hu; have hp := pairSpanBV_zassenhaus_subset A B hu; exact ⟨hp.1, by simpa using hp.2⟩
  · rintro ⟨huA, huB⟩
    have hA : (u, u) ∈ pairSpanBV ((A.map fun a ↦ (a, a)) ++ (B.map fun b ↦ (b, 0#n))) := by
      have hmap : (spanBV A).map (LinearMap.id.prod LinearMap.id) ≤
          pairSpanBV ((A.map fun a ↦ (a, a)) ++ (B.map fun b ↦ (b, 0#n))) := by
        rw [spanBV, LinearMap.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨(a, a), List.mem_append_left _ (List.mem_map_of_mem ha), rfl⟩
      exact hmap (Submodule.mem_map_of_mem huA)
    have hB : (u, (0 : Fin n → ZMod 2)) ∈
        pairSpanBV ((A.map fun a ↦ (a, a)) ++ (B.map fun b ↦ (b, 0#n))) := by
      have hmap : (spanBV B).map (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) ≤
          pairSpanBV ((A.map fun a ↦ (a, a)) ++ (B.map fun b ↦ (b, 0#n))) := by
        rw [spanBV, LinearMap.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨(b, 0#n), List.mem_append_right _ (List.mem_map_of_mem hb),
          by simp⟩
      exact hmap (Submodule.mem_map_of_mem huB)
    have hsum := Submodule.add_mem _ hA hB
    rwa [show (u, u) + (u, (0 : Fin n → ZMod 2)) = (0, u) from by
      ext j <;> simp [zmod2_add_self]] at hsum

/-- Left-echelon decomposition for `spanBV A ⊔ spanBV B` via `elimLeftBV`: reducing `(d, 0#n)`
yields `0#n` on the left iff `bvToVec d ∈ spanBV A ⊔ spanBV B`, with witness `b` in `spanBV A` and
`d ^^^ b` in `spanBV B`. -/
theorem reducePairBV_zassenhaus_sum_spec {n : ℕ} (A B : List (BitVec n)) (d : BitVec n) :
    let E := (elimLeftBV ((A.map fun a ↦ (a, a)) ++ (B.map fun b ↦ (b, 0#n)))).1
    let res := reducePairBV E (d, 0#n)
    (res.1 = 0#n ↔ bvToVec d ∈ spanBV A ⊔ spanBV B) ∧
    (res.1 = 0#n → bvToVec res.2 ∈ spanBV A ∧ bvToVec (d ^^^ res.2) ∈ spanBV B) := by
  let pairs := (A.map fun a ↦ (a, a)) ++ (B.map fun b ↦ (b, 0#n))
  let st := elimLeftBV pairs
  rcases elimLeftBV_spec pairs with ⟨he1, _, h1, _, hdecomp⟩
  have hleft_eq : toSubmoduleBV (st.1.map fun r ↦ (r.1, r.2.1)) = spanBV A ⊔ spanBV B := by
    apply le_antisymm
    · rw [toSubmoduleBV, Submodule.span_le]; rintro v ⟨r, hr, rfl⟩
      rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
      have hqmem : (bvToVec q.2.1, bvToVec q.2.2) ∈ pairSpanBV pairs :=
        h1 (Submodule.subset_span ⟨q.2, List.mem_map_of_mem hq, rfl⟩)
      have hp := pairSpanBV_zassenhaus_subset A B hqmem
      have hsumB : bvToVec q.2.1 + bvToVec q.2.2 ∈ spanBV B := hp.2
      have hqA : bvToVec q.2.2 ∈ spanBV A := hp.1
      rw [show bvToVec q.2.1 = bvToVec q.2.2 + (bvToVec q.2.1 + bvToVec q.2.2) from by
        funext j; simp [zmod2_add_self, add_comm, add_left_comm]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hqA) (Submodule.mem_sup_right hsumB)
    · have hfst_in : ∀ r ∈ pairSpanBV (st.1.map Prod.snd),
          r.1 ∈ toSubmoduleBV (st.1.map fun q ↦ (q.1, q.2.1)) := fun r hr ↦ by
        rw [pairSpanBV] at hr
        induction hr using Submodule.span_induction with
        | mem _ hz =>
          rcases hz with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
          exact Submodule.subset_span ⟨(q.1, q.2.1), List.mem_map_of_mem hq, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
        | smul s _ _ ha => exact Submodule.smul_mem _ s ha
      refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨a, ha, rfl⟩
        have hmem : (bvToVec a, bvToVec a) ∈ pairSpanBV pairs :=
          Submodule.subset_span ⟨(a, a), List.mem_append_left _ (List.mem_map_of_mem ha), rfl⟩
        rcases hdecomp _ hmem with ⟨r, hr, _, _, heq⟩
        rw [show bvToVec a = r.1 from by simpa using congrArg Prod.fst heq]
        exact hfst_in r hr
      · rintro _ ⟨b, hb, rfl⟩
        have hmem : (bvToVec b, (0 : Fin n → ZMod 2)) ∈ pairSpanBV pairs :=
          Submodule.subset_span ⟨(b, 0#n), List.mem_append_right _ (List.mem_map_of_mem hb),
            by simp⟩
        rcases hdecomp _ hmem with ⟨r, hr, _, _, heq⟩
        rw [show bvToVec b = r.1 from by simpa using congrArg Prod.fst heq]
        exact hfst_in r hr
  dsimp only
  constructor
  · rw [reducePairBV_fst, reduceBV_eq_zero_iff he1, hleft_eq]
  · intro h0
    have hx := h1 (reducePairBV_xor_mem st.1 (d, 0#n))
    have hp := pairSpanBV_zassenhaus_subset A B hx
    have hA : bvToVec (0#n ^^^ (reducePairBV st.1 (d, 0#n)).2) ∈ spanBV A := hp.1
    have hB : bvToVec (d ^^^ (reducePairBV st.1 (d, 0#n)).1) +
        bvToVec (0#n ^^^ (reducePairBV st.1 (d, 0#n)).2) ∈ spanBV B := hp.2
    rw [BitVec.zero_xor] at hA hB
    rw [h0, BitVec.xor_zero, ← bvToVec_xor] at hB
    exact ⟨hA, hB⟩

end Papers.arxiv_2608_09543

end
