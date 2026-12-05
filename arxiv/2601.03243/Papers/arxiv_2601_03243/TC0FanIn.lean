module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.Defs
public import Papers.arxiv_2601_03243.Muroga
public import CslibFrontier.Computability.Circuit.Boolean.TC0
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial Fan-In Normalization for $\mathsf{TC}^0$ over Symmetric Gates

In `Cslib.Circuits`, circuit size counts gates without bounding wire multiplicity, so a single
`Threshold.Op.threshold m j` gate may repeat input wires arbitrarily many times (simulating
arbitrary positive integer weights in size `1`). To feed $\mathsf{TC}^0$ circuits into
fan-in-sensitive simulations such as `thm:tc0_in_qac0_copy` and `thm:poly_copies` of
`arXiv:2601.03243`, this module combines `muroga_small_weights` with block-sum carry-save /
carry-lookahead addition to prove that every language in `Cslib.Circuits.Boolean.TC0` is decided
by constant-depth, polynomial-size, **polynomial-fan-in** circuits over `symSignature`.

## Main results

* `Papers.arxiv_2601_03243.weighted_threshold_sym_circuit`: depth-5 polynomial-fan-in
  `symSignature` circuit for bounded-bit-length weighted thresholds.
* `Papers.arxiv_2601_03243.threshold_circuit_to_polyFanIn_sym`: circuit-level normalization of
  `Threshold.signature` circuits to bounded-fan-in `symSignature` circuits.
* `Papers.arxiv_2601_03243.TC0_subset_constDepth_polyFanIn_sym`: every language in
  `Cslib.Circuits.Boolean.TC0` has constant-depth, polynomial-size, polynomial-fan-in
  `symSignature` circuits.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Part 1: Binary Arithmetic & Carry-Lookahead Helpers -/

/-- Exact reconstruction of a natural number `< 2 ^ W` from its `W` low bits. -/
private theorem sum_testBit_mul_two_pow {W n : ℕ} (hn : n < 2 ^ W) :
    ∑ j : Fin W, (n.testBit j.1).toNat * 2 ^ j.1 = n := by
  induction W generalizing n with
  | zero => simp at hn; simp [hn]
  | succ W ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ← mul_assoc]
    have hdiv_lt : n / 2 < 2 ^ W := by
      have : n < 2 * 2 ^ W := by simpa [pow_succ'] using hn
      omega
    have hshift : ∀ j : Fin W, n.testBit (j.1 + 1) = (n / 2).testBit j.1 := fun j => by
      rw [Nat.testBit_succ]
    simp_rw [hshift]
    have hfactor : ∑ j : Fin W, ((n / 2).testBit j.1).toNat * 2 * 2 ^ j.1 =
        2 * ∑ j : Fin W, ((n / 2).testBit j.1).toNat * 2 ^ j.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hfactor, ih hdiv_lt, Nat.testBit_zero]
    have hmod : (decide (n % 2 = 1)).toNat = n % 2 := by
      have h2 : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
      rcases h2 with h | h <;> simp [h]
    rw [hmod]
    have := Nat.div_add_mod n 2
    omega

/-- Base-`2 ^ b` digit expansion of a natural number `< 2 ^ (L * b)`. -/
private theorem sum_base_pow_digits {L b n : ℕ} (hn : n < 2 ^ (L * b)) :
    ∑ r : Fin L, ((n / 2 ^ (r.1 * b)) % 2 ^ b) * 2 ^ (r.1 * b) = n := by
  induction L generalizing n with
  | zero => simp at hn; simp [hn]
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_mul, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv_lt : n / 2 ^ b < 2 ^ (L * b) := by
      have hpow : 2 ^ ((L + 1) * b) = 2 ^ b * 2 ^ (L * b) := by
        rw [← pow_add, show (L + 1) * b = b + L * b by ring]
      rw [hpow] at hn
      exact Nat.div_lt_of_lt_mul hn
    have hstep : ∀ r : Fin L,
        ((n / 2 ^ ((r.1 + 1) * b)) % 2 ^ b) * 2 ^ ((r.1 + 1) * b) =
        2 ^ b * ((((n / 2 ^ b) / 2 ^ (r.1 * b)) % 2 ^ b) * 2 ^ (r.1 * b)) := fun r => by
      have heq : (r.1 + 1) * b = b + r.1 * b := by ring
      rw [heq, pow_add, ← Nat.div_div_eq_div_mul]; ring
    simp_rw [hstep, ← Finset.mul_sum, ih hdiv_lt]
    have := Nat.div_add_mod n (2 ^ b)
    omega

/-- Carry-lookahead characterization of binary addition overflow: two `W`-bit numbers satisfy
`U + V ≥ 2 ^ W` iff there is a generating bit position `j` (`u_j ∧ v_j`) with all higher positions
propagating (`u_l ∨ v_l`). -/
private theorem carry_lookahead_iff {W : ℕ} (u v : Fin W → Bool) :
    2 ^ W ≤ (∑ j : Fin W, (u j).toNat * 2 ^ j.1) + (∑ j : Fin W, (v j).toNat * 2 ^ j.1) ↔
      ∃ j : Fin W, (u j = true ∧ v j = true) ∧
        ∀ l : Fin W, j.1 < l.1 → (u l = true ∨ v l = true) := by
  induction W with
  | zero => simp
  | succ W ih =>
    let u' : Fin W → Bool := fun j => u j.castSucc
    let v' : Fin W → Bool := fun j => v j.castSucc
    have hU : ∑ j : Fin (W + 1), (u j).toNat * 2 ^ j.1 =
        (∑ j : Fin W, (u' j).toNat * 2 ^ j.1) + (u (Fin.last W)).toNat * 2 ^ W := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hV : ∑ j : Fin (W + 1), (v j).toNat * 2 ^ j.1 =
        (∑ j : Fin W, (v' j).toNat * 2 ^ j.1) + (v (Fin.last W)).toNat * 2 ^ W := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hgeom : ∀ m : ℕ, ∑ j : Fin m, 2 ^ j.1 < 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, pow_succ]; omega
    have hU_lt : ∑ j : Fin W, (u' j).toNat * 2 ^ j.1 < 2 ^ W :=
      lt_of_le_of_lt (Finset.sum_le_sum fun j _ => by cases u' j <;> simp) (hgeom W)
    have hV_lt : ∑ j : Fin W, (v' j).toNat * 2 ^ j.1 < 2 ^ W :=
      lt_of_le_of_lt (Finset.sum_le_sum fun j _ => by cases v' j <;> simp) (hgeom W)
    rw [hU, hV, pow_succ]
    cases huL : u (Fin.last W) <;> cases hvL : v (Fin.last W)
    · simp only [Bool.toNat_false, zero_mul, add_zero]
      constructor
      · intro h; omega
      · rintro ⟨j, hj, hprop⟩
        induction j using Fin.lastCases with
        | last => rw [huL] at hj; exact absurd hj.1 Bool.false_ne_true
        | cast j' =>
          have := hprop (Fin.last W) j'.2
          rw [huL, hvL] at this; simp at this
    · simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero]
      have harith : 2 ^ W * 2 ≤ (∑ j : Fin W, (u' j).toNat * 2 ^ j.1) +
            ((∑ j : Fin W, (v' j).toNat * 2 ^ j.1) + 2 ^ W) ↔
          2 ^ W ≤ (∑ j : Fin W, (u' j).toNat * 2 ^ j.1) +
            (∑ j : Fin W, (v' j).toNat * 2 ^ j.1) := by omega
      rw [harith, ih u' v']
      constructor
      · rintro ⟨j, hj, hprop⟩
        refine ⟨j.castSucc, hj, fun l hl => ?_⟩
        induction l using Fin.lastCases with
        | last => exact Or.inr hvL
        | cast l' => exact hprop l' hl
      · rintro ⟨j, hj, hprop⟩
        induction j using Fin.lastCases with
        | last => rw [huL] at hj; exact absurd hj.1 Bool.false_ne_true
        | cast j' => exact ⟨j', hj, fun l hl => hprop l.castSucc hl⟩
    · simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero]
      have harith : 2 ^ W * 2 ≤ ((∑ j : Fin W, (u' j).toNat * 2 ^ j.1) + 2 ^ W) +
            (∑ j : Fin W, (v' j).toNat * 2 ^ j.1) ↔
          2 ^ W ≤ (∑ j : Fin W, (u' j).toNat * 2 ^ j.1) +
            (∑ j : Fin W, (v' j).toNat * 2 ^ j.1) := by omega
      rw [harith, ih u' v']
      constructor
      · rintro ⟨j, hj, hprop⟩
        refine ⟨j.castSucc, hj, fun l hl => ?_⟩
        induction l using Fin.lastCases with
        | last => exact Or.inl huL
        | cast l' => exact hprop l' hl
      · rintro ⟨j, hj, hprop⟩
        induction j using Fin.lastCases with
        | last => rw [hvL] at hj; exact absurd hj.2 Bool.false_ne_true
        | cast j' => exact ⟨j', hj, fun l hl => hprop l.castSucc hl⟩
    · simp only [Bool.toNat_true, one_mul]
      constructor
      · intro _
        refine ⟨Fin.last W, ⟨huL, hvL⟩, fun l hl => by have := l.2; simp at hl; omega⟩
      · intro _; omega

/-! ### Part 2: Depth-5 Polynomial-Fan-In `symSignature` Circuit for Weighted Thresholds -/

/-- A `SymOp` constant gate (arity `0`) outputting `b`. -/
private abbrev symConst (b : Bool) : SymOp := ⟨0, fun _ => b⟩

/-- A `SymOp` `AND` gate of arity `m`. -/
private abbrev symAnd (m : ℕ) : SymOp := ⟨m, fun w => decide (w.1 = m)⟩

/-- A `SymOp` `OR` gate of arity `m`. -/
private abbrev symOr (m : ℕ) : SymOp := ⟨m, fun w => decide (1 ≤ w.1)⟩

/-- A `SymOp` `NOT` gate of arity `1`. -/
private abbrev symNot : SymOp := ⟨1, fun w => decide (w.1 = 0)⟩

/-- A `SymOp` carry-save sum bit `a ^^ c ^^ t` on two inputs `(a, c)` with hardwired `t`. -/
private abbrev symCSA_sum (t : Bool) : SymOp :=
  ⟨2, fun w => if w.1 = 1 then !t else t⟩

/-- A `SymOp` carry-save carry bit `maj₃(a, c, t)` on two inputs `(a, c)` with hardwired `t`. -/
private abbrev symCSA_carry (t : Bool) : SymOp :=
  ⟨2, fun w => decide (2 ≤ w.1 + t.toNat)⟩

/-- Construct a `SymOp` circuit of depth `≤ 5`, size `≤ 7 * W + 4`, and fan-in
`≤ max (2 * k * (k + 1)) (W + 1)` computing the weighted threshold function
`decide (T ≤ ∑ i : Fin k, w i * (x i).toNat)` whenever `w i < 2 ^ B` and `T < 2 ^ B`. -/
theorem weighted_threshold_sym_circuit {k B : ℕ} (w : Fin k → ℕ) (T : ℕ)
    (hw : ∀ i, w i < 2 ^ B) (hT : T < 2 ^ B) :
    let b := Nat.log 2 (k + 1) + 1
    let L := B / b + 1
    let W := (L + 1) * b
    ∃ C : Circuit symSignature k 1,
      C.Computes symInterpretation (single fun x => decide (T ≤ ∑ i : Fin k, w i * (x i).toNat)) ∧
      C.depth ≤ 5 ∧
      C.size ≤ 7 * W + 4 ∧
      C.FanInAtMost (max (2 * k * (k + 1)) (W + 1)) := by
  intro b L W
  have hb_pos : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have h2b_gt : k + 1 < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num) (k + 1)
  have h2b_le : 2 ^ b ≤ 2 * (k + 1) := by
    dsimp only [b]
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k))
  have hB_le_Lb : B ≤ L * b := by
    have hlt : B < b * (B / b + 1) := by
      have hdm := Nat.div_add_mod B b
      have hmod := Nat.mod_lt B hb_pos
      nlinarith
    dsimp only [L]; nlinarith
  have hLb_lt_W : L * b < W := by dsimp only [W]; nlinarith
  by_cases hT0 : T = 0
  · refine ⟨Circuit.oneGate (symConst true) Fin.elim0, ?_, by simp, by simp, ?_⟩
    · intro x; funext j; rw [Subsingleton.elim j 0]
      simp [Circuit.eval_oneGate, symConst, hT0]
    · rw [Circuit.fanInAtMost_oneGate]; exact Nat.zero_le _
  -- Nonzero threshold `0 < T < 2^B ≤ 2^(L*b) < 2^W`.
  have hT_pos : 0 < T := Nat.pos_of_ne_zero hT0
  have hT_lt_W : T < 2 ^ W := lt_of_lt_of_le hT (Nat.pow_le_pow_right (by norm_num) (by omega))
  let Tcomp : ℕ := 2 ^ W - T
  have hTcomp_lt : Tcomp < 2 ^ W := by dsimp only [Tcomp]; omega
  -- Base-`2^b` digits of each weight `w i` for block `r : Fin L`.
  let dig (r : Fin L) (i : Fin k) : ℕ := (w i / 2 ^ (r.1 * b)) % 2 ^ b
  have hdig_lt : ∀ r i, dig r i < 2 ^ b := fun r i => Nat.mod_lt _ (Nat.two_pow_pos b)
  let repList (r : Fin L) : List (Fin k) :=
    (List.finRange k).flatMap fun i => List.replicate (dig r i) i
  have hrep_len : ∀ r : Fin L, (repList r).length = ∑ i : Fin k, dig r i := fun r => by
    dsimp only [repList]
    rw [List.length_flatMap]
    have hmap : ((List.finRange k).map fun i => (List.replicate (dig r i) i).length) =
        (List.finRange k).map fun i => dig r i :=
      List.map_congr_left fun i _ => List.length_replicate
    rw [hmap, Finset.sum_eq_multiset_sum]; rfl
  have hrep_le : ∀ r : Fin L, (repList r).length ≤ 2 * k * (k + 1) := fun r => by
    rw [hrep_len r]
    calc ∑ i : Fin k, dig r i ≤ ∑ _i : Fin k, 2 ^ b := Finset.sum_le_sum fun i _ => (hdig_lt r i).le
      _ = k * 2 ^ b := by simp
      _ ≤ k * (2 * (k + 1)) := Nat.mul_le_mul_left k h2b_le
      _ = 2 * k * (k + 1) := by ring
  let blockWire (r : Fin L) : Fin (repList r).length → Fin k := fun a => (repList r)[a.1]'a.2
  have hblock_wt : ∀ (r : Fin L) (x : BitString k),
      weight (fun a : Fin (repList r).length => x (blockWire r a)) =
        ∑ i : Fin k, dig r i * (x i).toNat := by
    intro r x
    have hgen : ∀ (xs : List (Fin k)),
        weight (fun a : Fin xs.length => x (xs[a.1]'a.2)) =
          (xs.map fun i => (x i).toNat).sum := by
      intro xs
      induction xs with
      | nil => simp [weight]
      | cons i xs ih =>
        rw [List.map_cons, List.sum_cons, ← ih]
        rw [weight, weight]
        have h0 : (Finset.univ.filter fun a : Fin (i :: xs).length => x ((i :: xs)[a.1]'a.2) =
          true) =
            (if x i = true then {(0 : Fin (xs.length + 1))} else ∅) ∪
              (Finset.univ.filter fun a : Fin xs.length => x (xs[a.1]'a.2) =
                true).image Fin.succ := by
          ext a
          refine Fin.cases ?_ (fun a' => ?_) a
          · cases hxi : x i <;> simp [hxi]
          · cases hxi : x i <;> simp [Fin.succ_ne_zero]
        have hdisj : Disjoint (if x i = true then {(0 : Fin (xs.length + 1))} else ∅)
            ((Finset.univ.filter fun a : Fin xs.length => x (xs[a.1]'a.2) =
              true).image Fin.succ) := by
          cases hxi : x i <;> simp
        rw [h0, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (Fin.succ_injective _)]
        cases x i <;> simp
    rw [hgen (repList r)]
    dsimp only [repList]
    have hflat : ∀ (xs : List (Fin k)),
        ((xs.flatMap fun i => List.replicate (dig r i) i).map fun i => (x i).toNat).sum =
          (xs.map fun i => dig r i * (x i).toNat).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons i xs ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
        congr 1
        rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
    rw [hflat (List.finRange k), Finset.sum_eq_multiset_sum]; rfl
  let Fmax : ℕ := max (2 * k * (k + 1)) (W + 1)
  have hW_pos : 1 ≤ W := Nat.mul_pos (Nat.succ_pos L) hb_pos
  have h2le : 2 ≤ Fmax := le_trans (by omega : 2 ≤ W + 1) (le_max_right _ _)
  -- Layer 1 (depth 1, size `2 * W`, fan-in `≤ 2 * k * (k + 1)`):
  -- outputs `0..W-1` are bits of `A`, outputs `W..2W-1` are bits of `C`.
  let aBitGate (j : Fin W) : Circuit symSignature k 1 :=
    if hj : j.1 < L * b then
      let r : Fin L := ⟨j.1 / b, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      Circuit.oneGate ⟨(repList r).length, fun wt => wt.1.testBit (j.1 % b)⟩ (blockWire r)
    else
      Circuit.oneGate (symConst false) Fin.elim0
  let cBitGate (j : Fin W) : Circuit symSignature k 1 :=
    if hj : b ≤ j.1 then
      let r : Fin L := ⟨(j.1 - b) / b, Nat.div_lt_of_lt_mul (by
        have hjW : j.1 < (L + 1) * b := j.2
        have hWexp : (L + 1) * b = b * L + b := by ring
        omega)⟩
      Circuit.oneGate ⟨(repList r).length, fun wt => wt.1.testBit (b + (j.1 - b) % b)⟩ (blockWire r)
    else
      Circuit.oneGate (symConst false) Fin.elim0
  let layer1 : Circuit symSignature k (W + W) :=
    (Circuit.pi aBitGate).append (Circuit.pi cBitGate)
  have hL1_depth : layer1.depth ≤ 1 := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · refine Circuit.depth_pi_le _ fun j => ?_
      dsimp only [aBitGate]; split_ifs <;> simp
    · refine Circuit.depth_pi_le _ fun j => ?_
      dsimp only [cBitGate]; split_ifs <;> simp
  have hL1_size : layer1.size = 2 * W := by
    rw [Circuit.size_append, Circuit.size_pi, Circuit.size_pi]
    have ha : ∑ j : Fin W, (aBitGate j).size = W := by
      have : ∀ j : Fin W, (aBitGate j).size = 1 := fun j => by
        dsimp only [aBitGate]; split_ifs <;> simp
      simp [this]
    have hc : ∑ j : Fin W, (cBitGate j).size = W := by
      have : ∀ j : Fin W, (cBitGate j).size = 1 := fun j => by
        dsimp only [cBitGate]; split_ifs <;> simp
      simp [this]
    rw [ha, hc]; omega
  have hL1_fan : layer1.FanInAtMost Fmax := by
    refine Circuit.FanInAtMost.append (Circuit.fanInAtMost_pi fun j => ?_)
      (Circuit.fanInAtMost_pi fun j => ?_)
    · dsimp only [aBitGate]; split_ifs
      · rw [Circuit.fanInAtMost_oneGate]; exact (hrep_le _).trans (le_max_left _ _)
      · rw [Circuit.fanInAtMost_oneGate]; exact Nat.zero_le _
    · dsimp only [cBitGate]; split_ifs
      · rw [Circuit.fanInAtMost_oneGate]; exact (hrep_le _).trans (le_max_left _ _)
      · rw [Circuit.fanInAtMost_oneGate]; exact Nat.zero_le _
  -- Layer 2 (depth 1, size `2 * W + 1`, fan-in `≤ 2`):
  -- maps `(a_0..a_{W-1}, c_0..c_{W-1})` to `(u_0..u_{W-1}, v_0..v_W)`.
  let uGate (j : Fin W) : Circuit symSignature (W + W) 1 :=
    Circuit.oneGate (symCSA_sum (Tcomp.testBit j.1))
      (fun s : Fin 2 => if s = 0 then Fin.castAdd W j else Fin.natAdd W j)
  let vGate (j : Fin (W + 1)) : Circuit symSignature (W + W) 1 :=
    if hj : j.1 = 0 then
      Circuit.oneGate (symConst false) Fin.elim0
    else
      let j' : Fin W := ⟨j.1 - 1, by omega⟩
      Circuit.oneGate (symCSA_carry (Tcomp.testBit j'.1))
        (fun s : Fin 2 => if s = 0 then Fin.castAdd W j' else Fin.natAdd W j')
  let layer2 : Circuit symSignature (W + W) (W + (W + 1)) :=
    (Circuit.pi uGate).append (Circuit.pi vGate)
  have hL2_depth : layer2.depth ≤ 1 := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · exact Circuit.depth_pi_le _ fun _ => by simp [uGate]
    · refine Circuit.depth_pi_le _ fun j => ?_; dsimp only [vGate]; split_ifs <;> simp
  have hL2_size : layer2.size = 2 * W + 1 := by
    rw [Circuit.size_append, Circuit.size_pi, Circuit.size_pi]
    have hu : ∑ j : Fin W, (uGate j).size = W := by simp [uGate]
    have hv : ∑ j : Fin (W + 1), (vGate j).size = W + 1 := by
      have : ∀ j : Fin (W + 1), (vGate j).size = 1 := fun j => by
        dsimp only [vGate]; split_ifs <;> simp
      simp [this]
    rw [hu, hv]; omega
  have hL2_fan : layer2.FanInAtMost Fmax := by
    refine Circuit.FanInAtMost.append (Circuit.fanInAtMost_pi fun _ => ?_)
      (Circuit.fanInAtMost_pi fun j => ?_)
    · rw [Circuit.fanInAtMost_oneGate]; exact h2le
    · dsimp only [vGate]; split_ifs
      · rw [Circuit.fanInAtMost_oneGate]; exact Nat.zero_le _
      · rw [Circuit.fanInAtMost_oneGate]; exact h2le
  -- Layer 3 (depth 1, size `2 * W`, fan-in `≤ 2`):
  -- maps `(u_0..u_{W-1}, v_0..v_W)` to `(g_0..g_{W-1}, p_0..p_{W-1}, v_W)`.
  let gGate (j : Fin W) : Circuit symSignature (W + (W + 1)) 1 :=
    Circuit.oneGate (symAnd 2)
      (fun s : Fin 2 => if s = 0 then Fin.castAdd (W + 1) j else Fin.natAdd W j.castSucc)
  let pGate (j : Fin W) : Circuit symSignature (W + (W + 1)) 1 :=
    Circuit.oneGate (symOr 2)
      (fun s : Fin 2 => if s = 0 then Fin.castAdd (W + 1) j else Fin.natAdd W j.castSucc)
  let vWPass : Circuit symSignature (W + (W + 1)) 1 :=
    Circuit.wiring symSignature (fun _ => Fin.natAdd W (Fin.last W))
  let layer3 : Circuit symSignature (W + (W + 1)) ((W + W) + 1) :=
    ((Circuit.pi gGate).append (Circuit.pi pGate)).append vWPass
  have hL3_depth : layer3.depth ≤ 1 := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ (by simp [vWPass]))
    exact (Circuit.depth_append_le _ _).trans
      (max_le (Circuit.depth_pi_le _ fun _ => by simp [gGate])
        (Circuit.depth_pi_le _ fun _ => by simp [pGate]))
  have hL3_size : layer3.size = 2 * W := by
    rw [Circuit.size_append, Circuit.size_append, Circuit.size_pi, Circuit.size_pi]
    simp [gGate, pGate, vWPass]; omega
  have hL3_fan : layer3.FanInAtMost Fmax := by
    refine Circuit.FanInAtMost.append
      (Circuit.FanInAtMost.append
        (Circuit.fanInAtMost_pi fun _ => by rw [Circuit.fanInAtMost_oneGate]; exact h2le)
        (Circuit.fanInAtMost_pi fun _ => by rw [Circuit.fanInAtMost_oneGate]; exact h2le))
      (Circuit.fanInAtMost_wiring _ _)
  -- Layer 4 (depth 1, size `W`, fan-in `≤ W`):
  -- maps `(g_0..g_{W-1}, p_0..p_{W-1}, v_W)` to `(q_0..q_{W-1}, v_W)` where
  -- `q_j = g_j ∧ ⋀_{l > j} p_l`.
  let qGate (j : Fin W) : Circuit symSignature ((W + W) + 1) 1 :=
    Circuit.oneGate (symAnd (W - j.1)) fun s : Fin (W - j.1) =>
      if h0 : s.1 = 0 then Fin.castAdd 1 (Fin.castAdd W j)
      else Fin.castAdd 1 (Fin.natAdd W ⟨j.1 + s.1, by omega⟩)
  let vWPass4 : Circuit symSignature ((W + W) + 1) 1 :=
    Circuit.wiring symSignature (fun _ => Fin.natAdd (W + W) 0)
  let layer4 : Circuit symSignature ((W + W) + 1) (W + 1) :=
    (Circuit.pi qGate).append vWPass4
  have hL4_depth : layer4.depth ≤ 1 :=
    (Circuit.depth_append_le _ _).trans
      (max_le (Circuit.depth_pi_le _ fun _ => by simp [qGate]) (by simp [vWPass4]))
  have hL4_size : layer4.size = W := by
    rw [Circuit.size_append, Circuit.size_pi]; simp [qGate, vWPass4]
  have hL4_fan : layer4.FanInAtMost Fmax := by
    refine Circuit.FanInAtMost.append (Circuit.fanInAtMost_pi fun j => ?_)
      (Circuit.fanInAtMost_wiring _ _)
    rw [Circuit.fanInAtMost_oneGate]
    exact le_trans (Nat.sub_le W j.1) (le_trans (Nat.le_succ W) (le_max_right _ _))
  -- Layer 5 (depth 1, size `1`, fan-in `W + 1`): `OR` of `(q_0..q_{W-1}, v_W)`.
  let layer5 : Circuit symSignature (W + 1) 1 :=
    Circuit.oneGate (symOr (W + 1)) id
  have hL5_depth : layer5.depth = 1 := Circuit.depth_oneGate _ _
  have hL5_size : layer5.size = 1 := Circuit.size_oneGate _ _
  have hL5_fan : layer5.FanInAtMost Fmax := by
    rw [Circuit.fanInAtMost_oneGate]; exact le_max_right _ _
  let C : Circuit symSignature k 1 :=
    layer5.comp (layer4.comp (layer3.comp (layer2.comp layer1)))
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro x
    funext o
    rw [Subsingleton.elim o 0]
    let S (r : Fin L) : ℕ := ∑ i : Fin k, dig r i * (x i).toNat
    have hS_lt : ∀ r : Fin L, S r < 2 ^ (2 * b) := fun r => by
      have hk_le : k ≤ 2 ^ b - 1 := by omega
      have h1 : S r ≤ ∑ _i : Fin k, (2 ^ b - 1) :=
        Finset.sum_le_sum fun i _ => by
          have := hdig_lt r i
          cases x i
          · simp
          · simp; omega
      have h2 : ∑ _i : Fin k, (2 ^ b - 1) = k * (2 ^ b - 1) := by simp
      have h3 : k * (2 ^ b - 1) ≤ (2 ^ b - 1) * (2 ^ b - 1) := Nat.mul_le_mul_right _ hk_le
      have h4 : (2 ^ b - 1) * (2 ^ b - 1) < 2 ^ b * 2 ^ b := by
        have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        have hsub : 2 ^ b - 1 + 1 = 2 ^ b := by omega
        nlinarith
      have h5 : 2 ^ b * 2 ^ b = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
      omega
    let aBits : Fin W → Bool := (Circuit.pi aBitGate).eval symInterpretation x
    let cBits : Fin W → Bool := (Circuit.pi cBitGate).eval symInterpretation x
    have hA_val : ∑ j : Fin W, (aBits j).toNat * 2 ^ j.1 =
        ∑ r : Fin L, (S r % 2 ^ b) * 2 ^ (r.1 * b) := by
      have ha_eq : ∀ j : Fin W, aBits j =
          if hj : j.1 < L * b then
            (S ⟨j.1 / b, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩).testBit (j.1 % b)
          else false := fun j => by
        dsimp only [aBits]; rw [Circuit.eval_pi]
        dsimp only [aBitGate]
        split_ifs with hj
        · rw [Circuit.eval_oneGate, symInterpretation_apply]; dsimp only; rw [hblock_wt]
        · rw [Circuit.eval_oneGate, symInterpretation_apply]
      have hzero : ∀ j : Fin W, ¬(j.1 < L * b) → (aBits j).toNat * 2 ^ j.1 = 0 := fun j hj => by
        rw [ha_eq j, dite_eq_right hj]; simp
      have hfilt : ∑ j : Fin W, (aBits j).toNat * 2 ^ j.1 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin W => j.1 < L * b), (aBits j).toNat * 2 ^ j.1 := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin W => j.1 < L * b) Finset.univ)]
        intro j _ hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hzero j hj
      rw [hfilt]
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin W => j.1 < L * b),
            (aBits j).toNat * 2 ^ j.1 =
          ∑ p : Fin L × Fin b, ((S p.1).testBit p.2.1).toNat * 2 ^ (p.1.1 * b + p.2.1) := by
        refine Finset.sum_bij (fun j hj => (⟨j.1 / b, Nat.div_lt_of_lt_mul (by
              have := (Finset.mem_filter.mp hj).2; rwa [mul_comm])⟩,
            ⟨j.1 % b, Nat.mod_lt j.1 hb_pos⟩))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ h => by
            have h1 := congrArg (fun p : Fin L × Fin b => p.1.1) h
            have h2 := congrArg (fun p : Fin L × Fin b => p.2.1) h
            dsimp at h1 h2
            have hdm1 := Nat.div_add_mod j₁.1 b
            have hdm2 := Nat.div_add_mod j₂.1 b
            rw [h1, h2] at hdm1
            exact Fin.ext (by omega))
          (fun p _ => ⟨⟨p.1.1 * b + p.2.1, by
              have h1 := Nat.mul_le_mul_right b (show p.1.1 + 1 ≤ L by omega)
              rw [add_mul, one_mul] at h1; dsimp only [W]; rw [add_mul, one_mul]
              have := p.2.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change p.1.1 * b + p.2.1 < L * b
              have h1 := Nat.mul_le_mul_right b (show p.1.1 + 1 ≤ L by omega)
              rw [add_mul, one_mul] at h1; have := p.2.2; omega⟩, by
            ext
            · change (p.1.1 * b + p.2.1) / b = p.1.1
              rw [mul_comm p.1.1 b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt p.2.2, add_zero]
            · change (p.1.1 * b + p.2.1) % b = p.2.1
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.2]⟩)
          (fun j hj => by
            have hlt : j.1 < L * b := (Finset.mem_filter.mp hj).2
            rw [ha_eq j, dite_eq_left hlt]
            congr 2
            have hdm := Nat.div_add_mod j.1 b
            rw [mul_comm]; exact hdm.symm)
      rw [hbij, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hfactor : ∑ t : Fin b, ((S r).testBit t.1).toNat * 2 ^ (r.1 * b + t.1) =
          (∑ t : Fin b, (((S r % 2 ^ b).testBit t.1).toNat * 2 ^ t.1)) * 2 ^ (r.1 * b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.testBit_mod_two_pow, decide_eq_true t.2, Bool.true_and, pow_add]; ring
      rw [hfactor, sum_testBit_mul_two_pow (Nat.mod_lt (S r) (Nat.two_pow_pos b))]
    have hC_val : ∑ j : Fin W, (cBits j).toNat * 2 ^ j.1 =
        ∑ r : Fin L, (S r / 2 ^ b) * 2 ^ ((r.1 + 1) * b) := by
      have hc_eq : ∀ j : Fin W, cBits j =
          if hj : b ≤ j.1 then
            (S ⟨(j.1 - b) / b, Nat.div_lt_of_lt_mul (by
              have hjW : j.1 < (L + 1) * b := j.2
              have hWexp : (L + 1) * b = b * L + b := by ring
              omega)⟩).testBit (b + (j.1 - b) % b)
          else false := fun j => by
        dsimp only [cBits]; rw [Circuit.eval_pi]
        dsimp only [cBitGate]
        split_ifs with hj
        · rw [Circuit.eval_oneGate, symInterpretation_apply]; dsimp only; rw [hblock_wt]
        · rw [Circuit.eval_oneGate, symInterpretation_apply]
      have hzero : ∀ j : Fin W, ¬(b ≤ j.1) → (cBits j).toNat * 2 ^ j.1 = 0 := fun j hj => by
        rw [hc_eq j, dite_eq_right hj]; simp
      have hfilt : ∑ j : Fin W, (cBits j).toNat * 2 ^ j.1 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin W => b ≤ j.1), (cBits j).toNat * 2 ^ j.1 := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin W => b ≤ j.1) Finset.univ)]
        intro j _ hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hzero j hj
      rw [hfilt]
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin W => b ≤ j.1),
            (cBits j).toNat * 2 ^ j.1 =
          ∑ p : Fin L × Fin b,
            ((S p.1).testBit (b + p.2.1)).toNat * 2 ^ ((p.1.1 + 1) * b + p.2.1) := by
        refine Finset.sum_bij (fun j hj => (⟨(j.1 - b) / b, Nat.div_lt_of_lt_mul (by
              have hjW : j.1 < (L + 1) * b := j.2
              have hge : b ≤ j.1 := (Finset.mem_filter.mp hj).2
              have hWexp : (L + 1) * b = b * L + b := by ring
              omega)⟩,
            ⟨(j.1 - b) % b, Nat.mod_lt _ hb_pos⟩))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h => by
            have h1 := congrArg (fun p : Fin L × Fin b => p.1.1) h
            have h2 := congrArg (fun p : Fin L × Fin b => p.2.1) h
            have hb1 := (Finset.mem_filter.mp hj₁).2
            have hb2 := (Finset.mem_filter.mp hj₂).2
            dsimp at h1 h2
            have hdm1 := Nat.div_add_mod (j₁.1 - b) b
            have hdm2 := Nat.div_add_mod (j₂.1 - b) b
            rw [h1, h2] at hdm1
            exact Fin.ext (by omega))
          (fun p _ => ⟨⟨(p.1.1 + 1) * b + p.2.1, by
              have h1 := Nat.mul_le_mul_right b (show p.1.1 + 1 + 1 ≤ L + 1 by omega)
              rw [add_mul, one_mul] at h1; dsimp only [W]; have := p.2.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change b ≤ (p.1.1 + 1) * b + p.2.1; rw [add_mul, one_mul]; omega⟩, by
            ext
            · change ((p.1.1 + 1) * b + p.2.1 - b) / b = p.1.1
              have hsub : (p.1.1 + 1) * b + p.2.1 - b = b * p.1.1 + p.2.1 := by
                have : (p.1.1 + 1) * b = b * p.1.1 + b := by ring
                omega
              rw [hsub, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt p.2.2, add_zero]
            · change ((p.1.1 + 1) * b + p.2.1 - b) % b = p.2.1
              have hsub : (p.1.1 + 1) * b + p.2.1 - b = p.1.1 * b + p.2.1 := by
                have : (p.1.1 + 1) * b = p.1.1 * b + b := by ring
                omega
              rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.2]⟩)
          (fun j hj => by
            have hge : b ≤ j.1 := (Finset.mem_filter.mp hj).2
            rw [hc_eq j, dite_eq_left hge]
            congr 2; dsimp only
            have hdm := Nat.div_add_mod (j.1 - b) b
            have hmul : ((j.1 - b) / b + 1) * b = b * ((j.1 - b) / b) + b := by ring
            omega)
      rw [hbij, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hdiv_lt : S r / 2 ^ b < 2 ^ b := by
        have hlt := hS_lt r
        rw [two_mul, pow_add] at hlt
        exact Nat.div_lt_of_lt_mul hlt
      have hfactor : ∑ t : Fin b, ((S r).testBit (b + t.1)).toNat * 2 ^ ((r.1 + 1) * b + t.1) =
          (∑ t : Fin b, (((S r / 2 ^ b).testBit t.1).toNat * 2 ^ t.1)) * 2 ^ ((r.1 + 1) * b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.testBit_div_two_pow, add_comm t.1 b, pow_add]; ring
      rw [hfactor, sum_testBit_mul_two_pow hdiv_lt]
    have hAC_sum : (∑ j : Fin W, (aBits j).toNat * 2 ^ j.1) +
        (∑ j : Fin W, (cBits j).toNat * 2 ^ j.1) = ∑ i : Fin k, w i * (x i).toNat := by
      rw [hA_val, hC_val, ← Finset.sum_add_distrib]
      have hblk : ∀ r : Fin L, (S r % 2 ^ b) * 2 ^ (r.1 * b) +
          (S r / 2 ^ b) * 2 ^ ((r.1 + 1) * b) = S r * 2 ^ (r.1 * b) := fun r => by
        have hpow : 2 ^ ((r.1 + 1) * b) = 2 ^ b * 2 ^ (r.1 * b) := by
          rw [← pow_add, show (r.1 + 1) * b = b + r.1 * b by ring]
        rw [hpow, ← mul_assoc, ← add_mul]
        congr 1
        rw [mul_comm (S r / 2 ^ b) (2 ^ b), add_comm, Nat.div_add_mod]
      simp_rw [hblk]
      have hswap : ∑ r : Fin L, S r * 2 ^ (r.1 * b) =
          ∑ i : Fin k, (∑ r : Fin L, dig r i * 2 ^ (r.1 * b)) * (x i).toNat := by
        have h1 : ∀ r : Fin L, S r * 2 ^ (r.1 * b) =
            ∑ i : Fin k, dig r i * (x i).toNat * 2 ^ (r.1 * b) := fun r => Finset.sum_mul ..
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hwi : w i < 2 ^ (L * b) :=
        lt_of_lt_of_le (hw i) (Nat.pow_le_pow_right (by norm_num) hB_le_Lb)
      rw [sum_base_pow_digits hwi]
    -- Trace layers 1 through 5!
    let l1 := layer1.eval symInterpretation x
    let l2 := layer2.eval symInterpretation l1
    let l3 := layer3.eval symInterpretation l2
    let l4 := layer4.eval symInterpretation l3
    have hl1_eq : l1 = Fin.append aBits cBits := by
      dsimp only [l1, layer1]; rw [Circuit.eval_append]
    let uBits : Fin W → Bool := fun j => l2 (Fin.castAdd (W + 1) j)
    let vBits : Fin (W + 1) → Bool := fun j => l2 (Fin.natAdd W j)
    have hu_eq : ∀ j : Fin W,
        uBits j = (symCSA_sum (Tcomp.testBit j.1)).table
          ⟨(aBits j).toNat + (cBits j).toNat, by cases aBits j <;> cases cBits j <;> simp⟩ := by
      intro j
      dsimp only [uBits, l2, layer2]
      rw [Circuit.eval_append, Fin.append_left, Circuit.eval_pi]
      dsimp only [uGate]
      rw [Circuit.eval_oneGate, symInterpretation_apply]
      have hwt : weight (fun s : Fin 2 =>
            l1 (if s = 0 then Fin.castAdd W j else Fin.natAdd W j)) =
          (aBits j).toNat + (cBits j).toNat := by
        rw [weight_eq_sum_toNat, Fin.sum_univ_two, hl1_eq]
        simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Fin.append_left,
          Fin.append_right]
      dsimp only [symCSA_sum]
      change (if weight _ = 1 then !Tcomp.testBit j.1 else Tcomp.testBit j.1) = _
      rw [hwt]
    have hv0_eq : vBits 0 = false := by
      dsimp only [vBits, l2, layer2]
      rw [Circuit.eval_append, Fin.append_right, Circuit.eval_pi]
      dsimp only [vGate]
      rw [dite_eq_left (by simp), Circuit.eval_oneGate, symInterpretation_apply]
    have hv_succ : ∀ j : Fin W,
        vBits j.succ =
          decide (2 ≤ (aBits j).toNat + (cBits j).toNat + (Tcomp.testBit j.1).toNat) := by
      intro j
      dsimp only [vBits, l2, layer2]
      rw [Circuit.eval_append, Fin.append_right, Circuit.eval_pi]
      dsimp only [vGate]
      have hnz : ¬(j.succ.1 = 0) := by simp
      rw [dite_eq_right hnz, Circuit.eval_oneGate, symInterpretation_apply]
      have hj' : (⟨j.succ.1 - 1, by omega⟩ : Fin W) = j := Fin.ext (by simp)
      have hwt : weight (fun s : Fin 2 =>
            l1 (if s = 0 then Fin.castAdd W (⟨j.succ.1 - 1, by omega⟩ : Fin W)
              else Fin.natAdd W ⟨j.succ.1 - 1, by omega⟩)) =
          (aBits j).toNat + (cBits j).toNat := by
        rw [weight_eq_sum_toNat, Fin.sum_univ_two, hl1_eq, hj']
        simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Fin.append_left,
          Fin.append_right]
      dsimp only [symCSA_carry]
      change decide (2 ≤ weight _ + (Tcomp.testBit (j.succ.1 - 1)).toNat) = _
      rw [hwt, show j.succ.1 - 1 = j.1 by simp]
    have hcsa : (∑ j : Fin W, (aBits j).toNat * 2 ^ j.1) +
        (∑ j : Fin W, (cBits j).toNat * 2 ^ j.1) + Tcomp =
        (∑ j : Fin W, (uBits j).toNat * 2 ^ j.1) +
        (∑ j : Fin W, (vBits j.castSucc).toNat * 2 ^ j.1) +
        (vBits (Fin.last W)).toNat * 2 ^ W := by
      have hbit : ∀ j : Fin W,
          (aBits j).toNat + (cBits j).toNat + (Tcomp.testBit j.1).toNat =
            (uBits j).toNat + 2 * (vBits j.succ).toNat := fun j => by
        rw [hu_eq j, hv_succ j]; dsimp only [symCSA_sum]
        cases aBits j <;> cases cBits j <;> cases Tcomp.testBit j.1 <;> decide
      have hsum_eq : ∑ j : Fin W,
            ((aBits j).toNat + (cBits j).toNat + (Tcomp.testBit j.1).toNat) * 2 ^ j.1 =
          ∑ j : Fin W, ((uBits j).toNat + 2 * (vBits j.succ).toNat) * 2 ^ j.1 :=
        Finset.sum_congr rfl fun j _ => by rw [hbit j]
      have hTsum : ∑ j : Fin W, (Tcomp.testBit j.1).toNat * 2 ^ j.1 = Tcomp :=
        sum_testBit_mul_two_pow hTcomp_lt
      have hlhs : ∑ j : Fin W,
            ((aBits j).toNat + (cBits j).toNat + (Tcomp.testBit j.1).toNat) * 2 ^ j.1 =
          (∑ j : Fin W, (aBits j).toNat * 2 ^ j.1) +
          (∑ j : Fin W, (cBits j).toNat * 2 ^ j.1) + Tcomp := by
        simp_rw [add_mul, Finset.sum_add_distrib, hTsum]
      have hv_shift : ∑ j : Fin W, 2 * (vBits j.succ).toNat * 2 ^ j.1 =
          (∑ j : Fin W, (vBits j.castSucc).toNat * 2 ^ j.1) +
          (vBits (Fin.last W)).toNat * 2 ^ W := by
        have h1 : ∑ j : Fin (W + 1), (vBits j).toNat * 2 ^ j.1 =
            (∑ j : Fin W, (vBits j.castSucc).toNat * 2 ^ j.1) +
            (vBits (Fin.last W)).toNat * 2 ^ W := Fin.sum_univ_castSucc _
        have h2 : ∑ j : Fin (W + 1), (vBits j).toNat * 2 ^ j.1 =
            (vBits 0).toNat * 2 ^ 0 + ∑ j : Fin W, (vBits j.succ).toNat * 2 ^ (j.1 + 1) :=
          Fin.sum_univ_succ _
        rw [hv0_eq, Bool.toNat_false, zero_mul, zero_add] at h2
        rw [← h1, h2]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
      have hrhs : ∑ j : Fin W, ((uBits j).toNat + 2 * (vBits j.succ).toNat) * 2 ^ j.1 =
          (∑ j : Fin W, (uBits j).toNat * 2 ^ j.1) +
          (∑ j : Fin W, (vBits j.castSucc).toNat * 2 ^ j.1) +
          (vBits (Fin.last W)).toNat * 2 ^ W := by
        simp_rw [add_mul, Finset.sum_add_distrib, hv_shift, add_assoc]
      omega
    have hg_eq : ∀ j : Fin W, l3 (Fin.castAdd 1 (Fin.castAdd W j)) =
      (uBits j && vBits j.castSucc) :=
      fun j => by
        dsimp only [l3, layer3]
        rw [Circuit.eval_append, Fin.append_left, Circuit.eval_append, Fin.append_left,
          Circuit.eval_pi]
        dsimp only [gGate]
        rw [Circuit.eval_oneGate, symInterpretation_apply]
        have hwt : weight (fun s : Fin 2 =>
              l2 (if s = 0 then Fin.castAdd (W + 1) j else Fin.natAdd W j.castSucc)) =
            (uBits j).toNat + (vBits j.castSucc).toNat := by
          rw [weight_eq_sum_toNat, Fin.sum_univ_two]; simp [uBits, vBits]
        dsimp only [symAnd]
        change decide (weight _ = 2) = _
        rw [hwt]
        cases uBits j <;> cases vBits j.castSucc <;> decide
    have hp_eq : ∀ j : Fin W, l3 (Fin.castAdd 1 (Fin.natAdd W j)) = (uBits j || vBits j.castSucc) :=
      fun j => by
        dsimp only [l3, layer3]
        rw [Circuit.eval_append, Fin.append_left, Circuit.eval_append, Fin.append_right,
          Circuit.eval_pi]
        dsimp only [pGate]
        rw [Circuit.eval_oneGate, symInterpretation_apply]
        have hwt : weight (fun s : Fin 2 =>
              l2 (if s = 0 then Fin.castAdd (W + 1) j else Fin.natAdd W j.castSucc)) =
            (uBits j).toNat + (vBits j.castSucc).toNat := by
          rw [weight_eq_sum_toNat, Fin.sum_univ_two]; simp [uBits, vBits]
        dsimp only [symOr]
        change decide (1 ≤ weight _) = _
        rw [hwt]
        cases uBits j <;> cases vBits j.castSucc <;> decide
    have hvW3 : l3 (Fin.natAdd (W + W) 0) = vBits (Fin.last W) := by
      dsimp only [l3, layer3]
      rw [Circuit.eval_append, Fin.append_right]
      simp [vWPass, Circuit.eval_wiring, vBits]
    have hq_eq : ∀ j : Fin W, l4 j.castSucc =
        decide ((uBits j = true ∧ vBits j.castSucc = true) ∧
          ∀ l : Fin W, j.1 < l.1 → (uBits l = true ∨ vBits l.castSucc = true)) := fun j => by
      dsimp only [l4, layer4]
      conv_lhs => rw [show j.castSucc = Fin.castAdd 1 j from rfl]
      rw [Circuit.eval_append, Fin.append_left, Circuit.eval_pi]
      dsimp only [qGate]
      rw [Circuit.eval_oneGate, symInterpretation_apply]
      dsimp only [symAnd]
      apply Bool.eq_iff_iff.mpr
      change decide (weight _ = W - j.1) = true ↔ _
      rw [decide_eq_true_eq, decide_eq_true_eq]
      have hwt_all : ∀ {m : ℕ} (y : BitString m), weight y = m ↔ ∀ s : Fin m, y s = true := by
        intro m y
        rw [weight]
        constructor
        · intro hcard s
          have hsub := Finset.filter_subset (fun i : Fin m => y i = true) Finset.univ
          have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
          have hmem : s ∈ Finset.univ.filter fun i : Fin m => y i = true := by
            rw [heq]; exact Finset.mem_univ s
          exact (Finset.mem_filter.mp hmem).2
        · intro hall
          have heq : Finset.univ.filter (fun i : Fin m => y i = true) = Finset.univ := by
            ext s; simp [hall s]
          rw [heq]; simp
      rw [hwt_all]
      constructor
      · intro hall
        refine ⟨?_, fun l hl => ?_⟩
        · have h0 := hall ⟨0, by omega⟩
          simp only [↓reduceDIte, hg_eq, Bool.and_eq_true] at h0
          exact h0
        · have hl' := hall ⟨l.1 - j.1, by omega⟩
          have hnz : ¬(l.1 - j.1 = 0) := by omega
          simp only [hnz, ↓reduceDIte] at hl'
          have hidx : (⟨j.1 + (l.1 - j.1), by have := l.2; omega⟩ : Fin W) = l :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, hp_eq, Bool.or_eq_true] at hl'
          exact hl'
      · rintro ⟨⟨hu, hv⟩, hprop⟩ s
        by_cases h0 : s.1 = 0
        · simp [h0, hg_eq, hu, hv]
        · simp only [h0, ↓reduceDIte, hp_eq, Bool.or_eq_true]
          exact hprop ⟨j.1 + s.1, by have := s.2; omega⟩ (by dsimp; omega)
    have hvW4 : l4 (Fin.last W) = vBits (Fin.last W) := by
      dsimp only [l4, layer4]
      conv_lhs => rw [show Fin.last W = Fin.natAdd W 0 from Fin.ext (by simp)]
      rw [Circuit.eval_append, Fin.append_right]
      simp [vWPass4, Circuit.eval_wiring, hvW3]
    have hC_eval : C.eval symInterpretation x 0 =
        decide (vBits (Fin.last W) = true ∨
          ∃ j : Fin W, (uBits j = true ∧ vBits j.castSucc = true) ∧
            ∀ l : Fin W, j.1 < l.1 → (uBits l = true ∨ vBits l.castSucc = true)) := by
      dsimp only [C]
      rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_comp]
      change layer5.eval symInterpretation l4 0 = _
      dsimp only [layer5]
      rw [Circuit.eval_oneGate, symInterpretation_apply]
      dsimp only [symOr]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, decide_eq_true_eq]
      have hpos : 1 ≤ weight l4 ↔ ∃ s : Fin (W + 1), l4 s = true := by
        rw [weight, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
        simp [Finset.Nonempty]
      change (1 ≤ weight l4) ↔ _
      rw [hpos]
      constructor
      · rintro ⟨s, hs⟩
        induction s using Fin.lastCases with
        | last => exact Or.inl (by rwa [hvW4] at hs)
        | cast j =>
          rw [hq_eq j, decide_eq_true_eq] at hs
          exact Or.inr ⟨j, hs⟩
      · rintro (hlast | ⟨j, hj⟩)
        · exact ⟨Fin.last W, by rwa [hvW4]⟩
        · exact ⟨j.castSucc, by rw [hq_eq j, decide_eq_true_eq]; exact hj⟩
    rw [hC_eval, single_apply]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq,
      ← carry_lookahead_iff uBits (fun j => vBits j.castSucc)]
    have hgeom : ∀ m : ℕ, ∑ j : Fin m, 2 ^ j.1 < 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, pow_succ]; omega
    have hU_lt : ∑ j : Fin W, (uBits j).toNat * 2 ^ j.1 < 2 ^ W :=
      lt_of_le_of_lt (Finset.sum_le_sum fun j _ => by cases uBits j <;> simp) (hgeom W)
    have hV_lt : ∑ j : Fin W, (vBits j.castSucc).toNat * 2 ^ j.1 < 2 ^ W :=
      lt_of_le_of_lt (Finset.sum_le_sum fun j _ => by cases vBits j.castSucc <;> simp) (hgeom W)
    cases hvL : vBits (Fin.last W) <;>
      simp only [hvL, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero,
        Bool.false_eq_true, false_or, true_or, true_iff] at hcsa ⊢
    · dsimp only [Tcomp] at hcsa; omega
    · dsimp only [Tcomp] at hcsa; omega
  · dsimp only [C]
    calc (layer5.comp (layer4.comp (layer3.comp (layer2.comp layer1)))).depth
        ≤ layer5.depth + (layer4.comp (layer3.comp (layer2.comp layer1))).depth :=
          Circuit.depth_comp_le _ _
      _ ≤ layer5.depth + (layer4.depth + (layer3.comp (layer2.comp layer1)).depth) := by
          gcongr; exact Circuit.depth_comp_le _ _
      _ ≤ layer5.depth + (layer4.depth + (layer3.depth + (layer2.comp layer1).depth)) := by
          gcongr; exact Circuit.depth_comp_le _ _
      _ ≤ layer5.depth + (layer4.depth + (layer3.depth + (layer2.depth + layer1.depth))) := by
          gcongr; exact Circuit.depth_comp_le _ _
      _ ≤ 5 := by omega
  · dsimp only [C]
    simp only [Circuit.size_comp, hL1_size, hL2_size, hL3_size, hL4_size, hL5_size]
    omega
  · exact hL5_fan.comp (hL4_fan.comp (hL3_fan.comp (hL2_fan.comp hL1_fan)))

/-! ### Part 3: Compiling Arbitrary `Threshold.signature` Circuits to `symSignature` -/

/-- Uniform bound for compiling a single `Threshold.Op` gate reading `k` distinct wires into a
depth-`≤ 5` `symSignature` circuit with fan-in `≤ 3 * (k + 2)^2 + 2` and size
`≤ 25 * (k + 2)^2 + 10`. -/
private theorem threshold_gate_to_polyFanIn_sym {k m : ℕ} (j : ℕ) (feed : Fin m → Fin k) :
    ∃ C : Circuit symSignature k 1,
      C.Computes symInterpretation (single fun x => Cslib.threshold m j (x ∘ feed)) ∧
      C.depth ≤ 5 ∧
      C.size ≤ 25 * (k + 2) ^ 2 + 10 ∧
      C.FanInAtMost (3 * (k + 2) ^ 2 + 2) := by
  let w (i : Fin k) : ℕ := #{a : Fin m | feed a = i}
  have hwt : ∀ x : BitString k, weight (x ∘ feed) = ∑ i : Fin k, w i * (x i).toNat := fun x => by
    rw [weight]
    simp only [Function.comp_apply]
    have hpart : (Finset.univ.filter fun a : Fin m => x (feed a) = true) =
        Finset.univ.biUnion fun i : Fin k =>
          Finset.univ.filter fun a : Fin m => feed a = i ∧ x i = true := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h; exact ⟨feed a, rfl, h⟩
      · rintro ⟨i, rfl, h⟩; exact h
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> simp [w]
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro a h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  obtain ⟨w', T', hw', hT', heq⟩ := muroga_small_weights w j
  let B : ℕ := (k + 1) ^ 2
  have hfac : (k + 1).factorial < 2 ^ B := factorial_succ_lt_two_pow_sq k
  obtain ⟨C, hComp, hD, hS, hF⟩ := weighted_threshold_sym_circuit (B := B) w' T'
    (fun i => lt_of_le_of_lt (hw' i) hfac) (lt_of_le_of_lt hT' hfac)
  let b := Nat.log 2 (k + 1) + 1
  let L := B / b + 1
  let W := (L + 1) * b
  change C.size ≤ 7 * W + 4 at hS
  change C.FanInAtMost (max (2 * k * (k + 1)) (W + 1)) at hF
  have hb_le : b ≤ k + 2 := by
    have := Nat.log_le_self 2 (k + 1); dsimp only [b]; omega
  have hW_le : W ≤ 3 * (k + 2) ^ 2 := by
    have hLb : B / b * b ≤ B := Nat.div_mul_le_self B b
    have hW_exp : W = B / b * b + 2 * b := by dsimp only [W, L]; ring
    have hB_eq : B = (k + 1) ^ 2 := rfl
    nlinarith
  refine ⟨C, ?_, hD, by omega, hF.mono (max_le (by nlinarith) (by omega))⟩
  intro x
  rw [hComp x]
  funext o; rw [Subsingleton.elim o 0]
  simp only [single_apply, Cslib.threshold_apply, hwt x, heq x]

/-- Convert any `Threshold.signature` straight-line program of `g` gates on `n` inputs into a
`symSignature` circuit outputting all `n + g` wire values with depth multiplied by at most `5`,
polynomial size, and polynomial fan-in `≤ 3 * (n + g + 2)^2 + 2`. -/
private theorem threshold_program_to_polyFanIn_sym {n g : ℕ}
    (p : Program Threshold.signature n g) :
    ∃ C : Circuit symSignature n (n + g),
      (∀ (x : BitString n) (i : Fin n), C.eval symInterpretation x (Fin.castAdd g i) = x i) ∧
      (∀ (x : BitString n) (j : Fin g),
        C.eval symInterpretation x (Fin.natAdd n j) = p.eval Threshold.interpretation x j) ∧
      (∀ i : Fin n, C.outputDepths (Fin.castAdd g i) = 0) ∧
      (∀ j : Fin g, C.outputDepths (Fin.natAdd n j) ≤ 5 * p.depths j) ∧
      C.size ≤ g * (25 * (n + g + 2) ^ 2 + 10) ∧
      C.FanInAtMost (3 * (n + g + 2) ^ 2 + 2) := by
  induction p with
  | empty =>
    refine ⟨Circuit.id symSignature n,
      fun x i => by simp [Circuit.eval_wiring],
      fun _ j => Fin.elim0 j,
      fun i => rfl,
      fun j => Fin.elim0 j,
      by simp, Circuit.fanInAtMost_wiring _ _⟩
  | @gate g p line ih =>
    obtain ⟨Cp, hIn, hGate, hDIn, hDGate, hSz, hFan⟩ := ih
    let wireIdx : Wire n g → Fin (n + g) := fun w =>
      match w with
      | .input i => Fin.castAdd g i
      | .gate j => Fin.natAdd n j
    have hCp_trace : ∀ (x : BitString n) (w : Wire n g),
        Cp.eval symInterpretation x (wireIdx w) = p.trace Threshold.interpretation x w := by
      intro x w; cases w with
      | input i => exact hIn x i
      | gate j => exact hGate x j
    have hCp_depth : ∀ w : Wire n g,
        Cp.outputDepths (wireIdx w) ≤ 5 * p.wireDepths w := by
      intro w; cases w with
      | input i => simp [wireIdx, hDIn i]
      | gate j => exact hDGate j
    -- Build a small `symSignature` circuit `G` for `line` fed ONLY by the wires actually read by
    -- `line`.
    let m : ℕ := Threshold.signature.Arity line.op
    let usedList : List (Wire n g) := ((List.finRange m).map line.wires).dedup
    let k' : ℕ := usedList.length
    have hk'_le : k' ≤ n + g := by
      have hnd : usedList.Nodup := List.nodup_dedup _
      calc k' = usedList.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ Fintype.card (Wire n g) := Finset.card_le_univ _
        _ = n + g := by
            have heq : Wire n g ≃ Fin n ⊕ Fin g :=
              { toFun := fun | .input i => Sum.inl i | .gate j => Sum.inr j
                invFun := fun | Sum.inl i => .input i | Sum.inr j => .gate j
                left_inv := fun w => by cases w <;> rfl
                right_inv := fun w => by cases w <;> rfl }
            rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hused_mem : ∀ a : Fin m, line.wires a ∈ usedList := fun a =>
      List.mem_dedup.mpr (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)
    let feedIdx (a : Fin m) : Fin k' :=
      ⟨usedList.idxOf (line.wires a), List.idxOf_lt_length_of_mem (hused_mem a)⟩
    have hfeed_eq : ∀ a : Fin m, usedList[(feedIdx a).1]'(feedIdx a).2 = line.wires a := fun a =>
      List.getElem_idxOf (List.idxOf_lt_length_of_mem (hused_mem a))
    have hused_from_line : ∀ r : Fin k', ∃ a : Fin m, line.wires a = usedList[r.1]'r.2 :=
      fun r => by
      have hmem : usedList[r.1]'r.2 ∈ ((List.finRange m).map line.wires) :=
        List.mem_dedup.mp (List.getElem_mem r.2)
      rcases List.mem_map.mp hmem with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    have hG_gen : ∀ (op : Threshold.Op) (feed : Fin (Threshold.signature.Arity op) → Fin k'),
        ∃ G : Circuit symSignature k' 1,
          G.Computes symInterpretation (single fun y : BitString k' =>
            Threshold.interpretation op (fun a => y (feed a))) ∧
          G.depth ≤ 5 ∧
          G.size ≤ 25 * (n + (g + 1) + 2) ^ 2 + 10 ∧
          G.FanInAtMost (3 * (n + (g + 1) + 2) ^ 2 + 2) := by
      intro op feed
      cases op with
      | not =>
        refine ⟨Circuit.oneGate symNot (fun _ => feed 0), ?_, by simp, by simp, ?_⟩
        · intro y; funext o; rw [Subsingleton.elim o 0]
          rw [Circuit.eval_oneGate, symInterpretation_apply, single_apply]
          have hwt : weight (fun _ : Fin 1 => y (feed 0)) = (y (feed 0)).toNat := by
            rw [weight_eq_sum_toNat, Fin.sum_univ_one]
          have hfin : (⟨weight (fun _ : Fin 1 => y (feed 0)),
                Nat.lt_succ_of_le (weight_le_length _)⟩ : Fin 2) =
              ⟨(y (feed 0)).toNat, by cases y (feed 0) <;> decide⟩ := Fin.ext hwt
          change (symNot.table ⟨weight (fun _ : Fin 1 => y (feed 0)),
            Nat.lt_succ_of_le (weight_le_length _)⟩) = !(y (feed 0))
          rw [hfin]
          cases y (feed 0) <;> decide
        · rw [Circuit.fanInAtMost_oneGate]; change 1 ≤ 3 * (n + (g + 1) + 2) ^ 2 + 2; omega
      | threshold ar thr =>
        obtain ⟨G, hGc, hGd, hGs, hGf⟩ := threshold_gate_to_polyFanIn_sym thr feed
        have hk_sq : (k' + 2) ^ 2 ≤ (n + (g + 1) + 2) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        refine ⟨G, hGc, hGd, hGs.trans (by nlinarith), hGf.mono (by nlinarith)⟩
    obtain ⟨G, hGc, hGd, hGs, hGf⟩ := hG_gen line.op feedIdx
    let feedWires : Fin k' → Wire n Cp.size := fun r => Cp.outputs (wireIdx (usedList[r.1]'r.2))
    let prog' : Program symSignature n (Cp.size + G.size) :=
      Cp.program.append feedWires G.program
    let out' : Fin (n + (g + 1)) → Wire n (Cp.size + G.size) := fun q =>
      if hq : q.1 < n + g then
        (Cp.outputs ⟨q.1, hq⟩).castAdd G.size
      else
        Program.appendedWire feedWires (G.outputs 0)
    let C' : Circuit symSignature n (n + (g + 1)) := ⟨prog', out'⟩
    have hD_feed : ∀ r : Fin k', Cp.program.wireDepths (feedWires r) ≤
      5 * (p.gate line).depths (Fin.last g) - 5 := by
      intro r
      obtain ⟨a, ha⟩ := hused_from_line r
      have h1 : Cp.program.wireDepths (feedWires r) ≤ 5 * p.wireDepths (line.wires a) := by
        change Cp.outputDepths (wireIdx (usedList[r.1]'r.2)) ≤ 5 * p.wireDepths (line.wires a)
        rw [← ha]; exact hCp_depth (line.wires a)
      have h2 : p.wireDepths (line.wires a) + 1 ≤ (p.gate line).depths (Fin.last g) := by
        simp only [Program.depths_gate_last, Line.depth]
        have hfold : ∀ (N : ℕ) (f : Fin N → ℕ) (init : ℕ) (i : Fin N),
            f i ≤ Fin.foldl N (fun acc j => max acc (f j)) init := by
          intro N
          induction N with
          | zero => intro _ _ i; exact Fin.elim0 i
          | succ N ihN =>
            intro f init i
            rw [Fin.foldl_succ]
            refine Fin.cases ?_ (fun i' => ?_) i
            · have hmono : ∀ (M : ℕ) (h : Fin M → ℕ) (a : ℕ),
                  a ≤ Fin.foldl M (fun acc j => max acc (h j)) a := by
                intro M; induction M with
                | zero => intro _ a; exact le_rfl
                | succ M ihM =>
                  intro h a; rw [Fin.foldl_succ]
                  exact (le_max_left a _).trans (ihM (fun j => h j.succ) (max a (h 0)))
              exact (le_max_right init (f 0)).trans (hmono N _ _)
            · exact ihN (fun j => f j.succ) _ i'
        have hle := hfold m (fun i => p.wireDepths (line.wires i)) 0 a
        dsimp only [m] at hle
        omega
      omega
    have hsq_step : (n + g + 2) ^ 2 ≤ (n + (g + 1) + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    refine ⟨C', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x i
      dsimp only [C', Circuit.eval, Function.comp_apply, out', prog']
      have hlt : (Fin.castAdd (g + 1) i : ℕ) < n + g := by simp; omega
      rw [dite_eq_left hlt, Program.trace_append_castAdd]
      exact hIn x i
    · intro x j
      dsimp only [C', Circuit.eval, Function.comp_apply, out', prog']
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hnot : ¬((Fin.natAdd n (Fin.last g) : ℕ) < n + g) := by simp
        rw [dite_eq_right hnot, Program.trace_append_appendedWire]
        have hGev : G.program.trace symInterpretation
            (fun r => Cp.program.trace symInterpretation x (feedWires r)) (G.outputs 0) =
            G.eval symInterpretation
              (fun r => Cp.eval symInterpretation x (wireIdx (usedList[r.1]'r.2))) 0 := rfl
        rw [hGev, hGc]
        simp only [single_apply, Program.eval_gate_last, Line.eval]
        congr 1; funext a
        rw [hCp_trace x _, hfeed_eq a]; rfl
      · have hlt : (Fin.natAdd n j'.castSucc : ℕ) < n + g := by simp
        rw [dite_eq_left hlt, Program.trace_append_castAdd, Program.eval_gate_castSucc]
        exact hGate x j'
    · intro i
      dsimp only [C', Circuit.outputDepths, Function.comp_apply, out', prog']
      have hlt : (Fin.castAdd (g + 1) i : ℕ) < n + g := by simp; omega
      rw [dite_eq_left hlt, Program.wireDepths_append_castAdd]
      exact hDIn i
    · intro j
      dsimp only [C', Circuit.outputDepths, Function.comp_apply, out', prog']
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hnot : ¬((Fin.natAdd n (Fin.last g) : ℕ) < n + g) := by simp
        rw [dite_eq_right hnot]
        have h1 := Program.wireDepths_append_appendedWire_le (P := Cp.program)
          (feed := feedWires) hD_feed G.program (G.outputs 0)
        have h2 : G.program.wireDepths (G.outputs 0) ≤ G.depth := Circuit.outputDepths_le_depth G 0
        have h3 : 1 ≤ (p.gate line).depths (Fin.last g) := by
          simp [Program.depths_gate_last, Line.depth]
        omega
      · have hlt : (Fin.natAdd n j'.castSucc : ℕ) < n + g := by simp
        rw [dite_eq_left hlt, Program.wireDepths_append_castAdd, Program.depths_gate_castSucc]
        exact hDGate j'
    · change Cp.size + G.size ≤ (g + 1) * (25 * (n + (g + 1) + 2) ^ 2 + 10)
      have hmono : g * (25 * (n + g + 2) ^ 2 + 10) ≤ g * (25 * (n + (g + 1) + 2) ^ 2 + 10) :=
        Nat.mul_le_mul_left g (by omega)
      have h1 := hSz.trans hmono
      rw [add_mul, one_mul]; omega
    · exact Program.FanInAtMost.append
        (hFan.mono (show 3 * (n + g + 2) ^ 2 + 2 ≤ 3 * (n + (g + 1) + 2) ^ 2 + 2 by omega)) hGf

/-- Compile any `Threshold.signature` circuit `C` of size `s` and depth `d` on `n` inputs into a
`symSignature` circuit computing the same function with depth `≤ 5 * d`, size
`≤ s * (25 * (n + s + 2)^2 + 10)`, and fan-in `≤ 3 * (n + s + 2)^2 + 2`. -/
theorem threshold_circuit_to_polyFanIn_sym {n m : ℕ} (C : Circuit Threshold.signature n m) :
    ∃ D : Circuit symSignature n m,
      D.eval symInterpretation = C.eval Threshold.interpretation ∧
      D.depth ≤ 5 * C.depth ∧
      D.size ≤ C.size * (25 * (n + C.size + 2) ^ 2 + 10) ∧
      D.FanInAtMost (3 * (n + C.size + 2) ^ 2 + 2) := by
  obtain ⟨P, hIn, hGate, hDIn, hDGate, hSz, hFan⟩ :=
    threshold_program_to_polyFanIn_sym C.program
  let wireIdx : Wire n C.size → Fin (n + C.size) := fun w =>
    match w with
    | .input i => Fin.castAdd C.size i
    | .gate j => Fin.natAdd n j
  let D : Circuit symSignature n m := P.comapOutputs (fun o => wireIdx (C.outputs o))
  refine ⟨D, ?_, ?_, hSz, hFan⟩
  · funext x o
    dsimp only [D, Circuit.eval, Circuit.comapOutputs, Function.comp_apply]
    cases hw : C.outputs o with
    | input i => exact hIn x i
    | gate j => exact hGate x j
  · rw [Circuit.depth_le_iff]
    intro o
    have ho : C.outputDepths o ≤ C.depth := Circuit.outputDepths_le_depth C o
    dsimp only [D, Circuit.outputDepths, Circuit.comapOutputs, Function.comp_apply] at ho ⊢
    cases hw : C.outputs o with
    | input i =>
      change P.outputDepths (Fin.castAdd C.size i) ≤ 5 * C.depth
      rw [hDIn i]; exact Nat.zero_le _
    | gate j =>
      rw [hw] at ho
      exact (hDGate j).trans (Nat.mul_le_mul_left 5 ho)

/-- **Polynomial-Fan-In Characterization of $\mathsf{TC}^0$ over Symmetric Gates**:
every language `L ∈ Cslib.Circuits.Boolean.TC0` is decided by a family of constant-depth,
polynomial-size, **polynomial-fan-in** circuits over `symSignature`. -/
theorem TC0_subset_constDepth_polyFanIn_sym {L : Language Bool} (hL : L ∈ TC0) :
    ∃ (d : ℕ) (s F : ℕ → ℕ), PolynomiallyBounded s ∧ PolynomiallyBounded F ∧
      ∀ n, ∃ C : Circuit symSignature n 1,
        C.Computes symInterpretation (single (L.slice n)) ∧
        C.depth ≤ d ∧ C.size ≤ s n ∧ C.FanInAtMost (F n) := by
  rw [TC0_eq_constDepth_threshold, ConstDepth.mem_iff] at hL
  obtain ⟨d, s₀, hs₀_poly, hC⟩ := hL
  let s (n : ℕ) : ℕ := s₀ n * (25 * (n + s₀ n + 2) ^ 2 + 10)
  let F (n : ℕ) : ℕ := 3 * (n + s₀ n + 2) ^ 2 + 2
  have hbase : PolynomiallyBounded (fun n => n + s₀ n + 2) :=
    (PolynomiallyBounded.id.add hs₀_poly).add (PolynomiallyBounded.const 2)
  have hs_poly : PolynomiallyBounded s :=
    hs₀_poly.mul (((PolynomiallyBounded.const 25).mul (hbase.pow 2)).add
      (PolynomiallyBounded.const 10))
  have hF_poly : PolynomiallyBounded F :=
    ((PolynomiallyBounded.const 3).mul (hbase.pow 2)).add (PolynomiallyBounded.const 2)
  refine ⟨5 * d, s, F, hs_poly, hF_poly, fun n => ?_⟩
  obtain ⟨C, hComp, hD, hS⟩ := hC n
  obtain ⟨D, hDeval, hDd, hDs, hDf⟩ := threshold_circuit_to_polyFanIn_sym C
  have hsq : (n + C.size + 2) ^ 2 ≤ (n + s₀ n + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  refine ⟨D, fun x => by rw [hDeval, hComp x], by omega, ?_, ?_⟩
  · have h1 : C.size * (25 * (n + C.size + 2) ^ 2 + 10) ≤ s n := by
      dsimp only [s]
      exact Nat.mul_le_mul hS (by nlinarith)
    exact hDs.trans h1
  · exact hDf.mono (by dsimp only [F]; nlinarith)

end Papers.arxiv_2601_03243
