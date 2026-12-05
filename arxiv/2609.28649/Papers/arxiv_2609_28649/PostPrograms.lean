module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_28649.ArithSLP
public import Papers.arxiv_2609_28649.Counting
public import Papers.arxiv_2609_28649.PackingSubroutines
public import Papers.arxiv_2609_28649.Reconstruction
public import Papers.arxiv_2609_28649.Subroutines

import Mathlib.Tactic.Positivity

/-!
# Compositional Blocks, Post-HW Tails, and Parameter Prefixes

This module provides reusable straight-line program composition helpers, intermediate `bitLen`
estimates, small arithmetic building-block subroutines, the eight post-Hamming-weight extraction and
reconstruction tails (`SC`, `QC`, `SO`, `QO`, `QT`, and their precomputed-parameter and smaller-`e`
variants), and the four smaller-`e` Hamming-weight parameter prefixes (`HW-C`, `HW-O`, `HW-T`).

## Main declarations

- **Arithmetic and `bitLen` bounds**: `div_lt_imp_lt_mul`, `two_mul_sq_le_pow_four`,
  `bitLen_mul_two_pow_lt`, `bitLen_gPair_bound`, `bitLen_gTriple_bound`, `bitLen_coord_pow_le`,
  `bitLen_twenty_K_pow_four_le`.
- **Compositional `ArithSLP.call` helpers**: `call_chain`, `run_call_new_val`, `run_call_old_val`,
  `run_input_val`, `le_maxStepVal_of_run`, `wire1_eq`, `wire2_eq`, `wire3_eq`, `wire4_eq`,
  `wire5_eq`, `wire6_eq`, `wire7_eq`, `wire8_eq`, `wire9_eq`, `wire10_eq`.
- **Small building-block subroutines**: `sqOneProg`, `sqOneProg_spec`, `divSubOneProg`,
  `divSubOneProg_spec`, `divSubOnePairProg`, `divSubOnePairProg_spec`.
- **Post-HW tails**: `scPostProg`, `scPostProg_spec`, `scPostProg_evalPair`, `scPostGivenCProg`,
  `scPostGivenCProg_spec`, `scPostGivenCProg_evalPair`, `scSmallEPostProg`,
  `scSmallEPostProg_spec`, `scSmallEPostProg_evalPair`, `soPostProg`, `soPostProg_spec`,
  `soPostProg_evalPair`, `soPostGivenHProg`, `soPostGivenHProg_spec`, `soPostGivenHProg_evalPair`,
  `soSmallEPostProg`, `soSmallEPostProg_spec`, `soSmallEPostProg_evalPair`, `qtPostProg`,
  `qtPostProg_spec`, `qtPostProg_evalPair`, `qtSmallEPostProg`, `qtSmallEPostProg_spec`,
  `qtSmallEPostProg_evalPair`.
- **Smaller-`e` parameter prefixes**: `hwCParamProg`, `hwCParamProg_spec`, `hwCParamGivenCProg`,
  `hwCParamGivenCProg_spec`, `hwOParamProg`, `hwOParamProg_spec`, `hwOParamGivenHProg`,
  `hwOParamGivenHProg_spec`.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- Section `\label{sec:sc}` and Section `\label{sec:qc}`:
  `scPostProg`, `scPostGivenCProg`.
- Section `\label{sec:so}` and Section `\label{sec:qo}`:
  `soPostProg`, `soPostGivenHProg`.
- Section `\label{sec:qt}`: `qtPostProg`.
- Section `\label{sec:expanded-size}` (`\label{prop:expanded-size}`, `HW-C`, `HW-O`, `HW-T`):
  `scSmallEPostProg`, `soSmallEPostProg`, `qtSmallEPostProg`, `hwCParamProg`,
  `hwCParamGivenCProg`, `hwOParamProg`, `hwOParamGivenHProg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

/-! ### Reusable arithmetic and `bitLen` bounds -/

/-- If `0 < D` and the floor quotient `T / D` is strictly less than `B`, then `T < D * B`. -/
theorem div_lt_imp_lt_mul {T D B : ℕ} (hD : 0 < D) (h : T / D < B) : T < D * B := by
  have h1 := Nat.div_add_mod T D
  have h2 := Nat.mod_lt T hD
  have h3 : T / D + 1 ≤ B := h
  have h4 := Nat.mul_le_mul_left D h3
  rw [mul_add, mul_one] at h4
  omega

/-- For `K ≥ 3`, `2 * K ^ 2 ≤ K ^ 4`. -/
theorem two_mul_sq_le_pow_four {K : ℕ} (hK : 3 ≤ K) : 2 * K ^ 2 ≤ K ^ 4 := by
  have h1 : 2 ≤ K ^ 2 := by nlinarith
  calc 2 * K ^ 2 ≤ K ^ 2 * K ^ 2 := Nat.mul_le_mul_right _ h1
    _ = K ^ 4 := by ring

/-- If `a < (2 ^ (m * w)) ^ E`, then `bitLen a ≤ m * w * E`. -/
theorem bitLen_mul_two_pow_lt {a m w E : ℕ} (h : a < (2 ^ (m * w)) ^ E) :
    bitLen a ≤ m * w * E := by
  rw [bitLen_le_iff, show 2 ^ (m * w * E) = (2 ^ (m * w)) ^ E by rw [← pow_mul]]
  exact h

/-- Upper bound `m * w * E` on `bitLen (Q ^ K * (2 * Q ^ 2 * K ^ 2))` when `Q = (2 ^ (m * w)) ^ e`,
`2 * K ^ 2 < 2 ^ (m * w)`, and `e * (K + 2) + 1 ≤ E`. -/
theorem bitLen_gPair_bound {Q K m w e E : ℕ} (hQ : Q = (2 ^ (m * w)) ^ e)
    (h2K2 : 2 * K ^ 2 < 2 ^ (m * w)) (hE : e * (K + 2) + 1 ≤ E) :
    bitLen (Q ^ K * (2 * Q ^ 2 * K ^ 2)) ≤ m * w * E := by
  refine bitLen_mul_two_pow_lt ?_
  calc Q ^ K * (2 * Q ^ 2 * K ^ 2) = (2 ^ (m * w)) ^ (e * (K + 2)) * (2 * K ^ 2) := by
        rw [hQ, ← pow_mul, ← pow_mul]; ring
    _ < (2 ^ (m * w)) ^ (e * (K + 2)) * 2 ^ (m * w) :=
        Nat.mul_lt_mul_of_pos_left h2K2 (by positivity)
    _ = (2 ^ (m * w)) ^ (e * (K + 2) + 1) := by rw [← pow_succ]
    _ ≤ (2 ^ (m * w)) ^ E := Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) hE

/-- Upper bound `m * w * E` on `bitLen (Q ^ K * (8 * Q ^ 4 * K ^ 4))` when `Q = (2 ^ (m * w)) ^ e`,
`8 * K ^ 4 < 2 ^ (m * w)`, and `e * (K + 4) + 1 ≤ E`. -/
theorem bitLen_gTriple_bound {Q K m w e E : ℕ} (hQ : Q = (2 ^ (m * w)) ^ e)
    (h8K4 : 8 * K ^ 4 < 2 ^ (m * w)) (hE : e * (K + 4) + 1 ≤ E) :
    bitLen (Q ^ K * (8 * Q ^ 4 * K ^ 4)) ≤ m * w * E := by
  refine bitLen_mul_two_pow_lt ?_
  calc Q ^ K * (8 * Q ^ 4 * K ^ 4) = (2 ^ (m * w)) ^ (e * (K + 4)) * (8 * K ^ 4) := by
        rw [hQ, ← pow_mul, ← pow_mul]; ring
    _ < (2 ^ (m * w)) ^ (e * (K + 4)) * 2 ^ (m * w) :=
        Nat.mul_lt_mul_of_pos_left h8K4 (by positivity)
    _ = (2 ^ (m * w)) ^ (e * (K + 4) + 1) := by rw [← pow_succ]
    _ ≤ (2 ^ (m * w)) ^ E := Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) hE

/-- For `2 ≤ d`, `3 ≤ K`, `1 ≤ m`, and `1 ≤ w`, the coordinate-recovery binomial power
`(2 ^ (m * w * K) + 1) ^ (2 * d * K)` has binary digit length at most `(2 * m + 1) * w * d * K ^ 2`.
-/
theorem bitLen_coord_pow_le {d K m w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hm : 1 ≤ m)
    (hw : 1 ≤ w) :
    bitLen ((2 ^ (m * w * K) + 1) ^ (2 * d * K)) ≤ (2 * m + 1) * w * d * K ^ 2 := by
  have h1 := bitLen_pow_le (a := 2 ^ (m * w * K) + 1) (k := 2 * d * K) (by nlinarith)
  have h2 : bitLen (2 ^ (m * w * K) + 1) ≤ m * w * K + 1 := by
    rw [bitLen_le_iff, pow_succ]
    have hmw : 1 ≤ m * w * K := Nat.mul_pos (Nat.mul_pos hm hw) (by omega)
    have hge : 2 ≤ 2 ^ (m * w * K) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hmw)
    omega
  have h3 : (2 * d * K) * (m * w * K + 1) ≤ (2 * m + 1) * w * d * K ^ 2 := by
    have hK2 : 2 * K ≤ K ^ 2 := by nlinarith
    have h1' : 2 * d * K ≤ d * K ^ 2 := by nlinarith
    have h2' : d * K ^ 2 ≤ w * d * K ^ 2 := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left (d * K ^ 2) hw
    have hmul : 2 * d * K * (m * w * K) = 2 * m * w * d * K ^ 2 := by ring
    nlinarith
  exact h1.trans ((Nat.mul_le_mul_left _ h2).trans h3)

/-- For `K ≥ 3`, `bitLen (20 * K ^ 4) ≤ 2 * K ^ 3`. -/
theorem bitLen_twenty_K_pow_four_le {K : ℕ} (hK : 3 ≤ K) :
    bitLen (20 * K ^ 4) ≤ 2 * K ^ 3 := by
  rw [bitLen_le_iff]
  have h4 : K ^ 4 < 2 ^ (4 * K) := by
    calc K ^ 4 < (2 ^ K) ^ 4 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
      _ = 2 ^ (4 * K) := by rw [← pow_mul, mul_comm]
  have h5 : 20 * K ^ 4 < 2 ^ (4 * K + 5) := by
    rw [pow_add, mul_comm (2 ^ (4 * K))]
    exact Nat.mul_lt_mul_of_lt_of_lt (by decide : 20 < 2 ^ 5) h4
  exact lt_of_lt_of_le h5 (Nat.pow_le_pow_right (by decide) (by nlinarith [sq_nonneg K]))

/-! ### Compositional `ArithSLP.call` helpers -/

/-- Combines `SafeDiv`, `ExactSub`, and a uniform `bitLen (maxStepVal _) ≤ B` bound across a
subroutine call `p.call sub wire` whose wired inputs evaluate to `sub_inp`. -/
theorem call_chain {k m k' m' B : ℕ} (p : ArithSLP k m) (sub : ArithSLP k' m')
    (wire : Fin k' → Operand (k + m)) (inp : Fin k → ℕ) (sub_inp : Fin k' → ℕ)
    (hwire : (fun i ↦ (wire i).eval (p.run inp)) = sub_inp)
    (hp : p.SafeDiv inp ∧ p.ExactSub inp ∧ bitLen (p.maxStepVal inp) ≤ B)
    (hs : sub.SafeDiv sub_inp ∧ sub.ExactSub sub_inp ∧ bitLen (sub.maxStepVal sub_inp) ≤ B) :
    (p.call sub wire).SafeDiv inp ∧ (p.call sub wire).ExactSub inp ∧
      bitLen ((p.call sub wire).maxStepVal inp) ≤ B := by
  rw [ArithSLP.safeDiv_call_iff, ArithSLP.exactSub_call_iff, ArithSLP.maxStepVal_call,
    hwire, bitLen_max, max_le_iff]
  exact ⟨⟨hp.1, hs.1⟩, ⟨hp.2.1, hs.2.1⟩, ⟨hp.2.2, hs.2.2⟩⟩

/-- Evaluates a newly appended register `r = k + m + j` (`j < m'`) of `p.call sub wire` from the
corresponding evaluation of `sub` at register `k' + j`. -/
theorem run_call_new_val {k m k' m' : ℕ} {p : ArithSLP k m} {sub : ArithSLP k' m'}
    {wire : Fin k' → Operand (k + m)} {inp : Fin k → ℕ} {sub_inp : Fin k' → ℕ}
    (hwire : (fun i ↦ (wire i).eval (p.run inp)) = sub_inp) {j : ℕ} (hj : j < m')
    {r : ℕ} (hr : r = k + m + j) {v : ℕ} (hv : sub.run sub_inp ⟨k' + j, by omega⟩ = v) :
    (p.call sub wire).run inp ⟨r, by omega⟩ = v := by
  subst hr
  rw [ArithSLP.run_call_new_mk p sub wire inp hj, hwire]
  exact hv

/-- Preserves the value `v` of a host register `i < k + m` across a subroutine call
`p.call sub wire`. -/
theorem run_call_old_val {k m k' m' : ℕ} {p : ArithSLP k m} {sub : ArithSLP k' m'}
    {wire : Fin k' → Operand (k + m)} {inp : Fin k → ℕ} {i : ℕ} (hi : i < k + m)
    {v : ℕ} (hv : p.run inp ⟨i, hi⟩ = v) :
    (p.call sub wire).run inp ⟨i, by omega⟩ = v := by
  rw [ArithSLP.run_call_old_mk p sub wire inp hi]
  exact hv

/-- Reads an input register `i < k` of `p.run inp` from `inp ⟨i, hi⟩ = v`. -/
theorem run_input_val {k m : ℕ} (p : ArithSLP k m) (inp : Fin k → ℕ)
    {i : ℕ} (hi : i < k) {v : ℕ} (hv : inp ⟨i, hi⟩ = v) :
    p.run inp ⟨i, by omega⟩ = v := by
  rw [p.run_input inp hi, hv]

/-- Any value `v` computed in a step register `k ≤ r < k + m` of `p.run inp` is bounded above by
`p.maxStepVal inp`. -/
theorem le_maxStepVal_of_run {k m : ℕ} (p : ArithSLP k m) (inp : Fin k → ℕ)
    {r : ℕ} (hlo : k ≤ r) (hhi : r < k + m) {v : ℕ} (hv : p.run inp ⟨r, hhi⟩ = v) :
    v ≤ p.maxStepVal inp := by
  have hr : (⟨r, hhi⟩ : Fin (k + m)) = ⟨k + (r - k), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [← hv, hr]
  exact p.le_maxStepVal_run inp ⟨r - k, by omega⟩

/-- Evaluates a `1`-register wiring vector `![.reg a]` against `regs`. -/
theorem wire1_eq {n : ℕ} {regs : Fin n → ℕ} {a : Fin n} {va : ℕ} (ha : regs a = va) :
    (fun i : Fin 1 ↦ ((![Operand.reg a] : Fin 1 → Operand n) i).eval regs) = ![va] := by
  funext i; fin_cases i; exact ha

/-- Evaluates a `2`-register wiring vector `![.reg a, .reg b]` against `regs`. -/
theorem wire2_eq {n : ℕ} {regs : Fin n → ℕ} {a b : Fin n} {va vb : ℕ}
    (ha : regs a = va) (hb : regs b = vb) :
    (fun i : Fin 2 ↦ ((![Operand.reg a, .reg b] : Fin 2 → Operand n) i).eval regs) = ![va, vb] := by
  funext i; fin_cases i
  · exact ha
  · exact hb

/-- Evaluates a `3`-register wiring vector `![.reg a, .reg b, .reg c]` against `regs`. -/
theorem wire3_eq {n : ℕ} {regs : Fin n → ℕ} {a b c : Fin n} {va vb vc : ℕ}
    (ha : regs a = va) (hb : regs b = vb) (hc : regs c = vc) :
    (fun i : Fin 3 ↦ ((![Operand.reg a, .reg b, .reg c] : Fin 3 → Operand n) i).eval regs) =
      ![va, vb, vc] := by
  funext i; fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- Evaluates a `4`-register wiring vector `![.reg a, .reg b, .reg c, .reg d]` against `regs`. -/
theorem wire4_eq {n : ℕ} {regs : Fin n → ℕ} {a b c d : Fin n} {va vb vc vd : ℕ}
    (ha : regs a = va) (hb : regs b = vb) (hc : regs c = vc) (hd : regs d = vd) :
    (fun i : Fin 4 ↦
      ((![Operand.reg a, .reg b, .reg c, .reg d] : Fin 4 → Operand n) i).eval regs) =
      ![va, vb, vc, vd] := by
  funext i; fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- Evaluates a `5`-register wiring vector `![.reg a, ..., .reg e]` against `regs`. -/
theorem wire5_eq {n : ℕ} {regs : Fin n → ℕ} {a b c d e : Fin n} {va vb vc vd ve : ℕ}
    (ha : regs a = va) (hb : regs b = vb) (hc : regs c = vc) (hd : regs d = vd) (he : regs e = ve) :
    (fun i : Fin 5 ↦
      ((![Operand.reg a, .reg b, .reg c, .reg d, .reg e] : Fin 5 → Operand n) i).eval regs) =
      ![va, vb, vc, vd, ve] := by
  funext i; fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

/-- Evaluates a `6`-register wiring vector `![.reg a, ..., .reg f]` against `regs`. -/
theorem wire6_eq {n : ℕ} {regs : Fin n → ℕ} {a b c d e f : Fin n} {va vb vc vd ve vf : ℕ}
    (ha : regs a = va) (hb : regs b = vb) (hc : regs c = vc) (hd : regs d = vd)
    (he : regs e = ve) (hf : regs f = vf) :
    (fun i : Fin 6 ↦
      ((![Operand.reg a, .reg b, .reg c, .reg d, .reg e, .reg f] :
        Fin 6 → Operand n) i).eval regs) = ![va, vb, vc, vd, ve, vf] := by
  funext i; fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

/-- Evaluates a `7`-register wiring vector `![.reg a, ..., .reg g]` against `regs`. -/
theorem wire7_eq {n : ℕ} {regs : Fin n → ℕ} {a b c d e f g : Fin n}
    {va vb vc vd ve vf vg : ℕ}
    (ha : regs a = va) (hb : regs b = vb) (hc : regs c = vc) (hd : regs d = vd)
    (he : regs e = ve) (hf : regs f = vf) (hg : regs g = vg) :
    (fun i : Fin 7 ↦
      ((![Operand.reg a, .reg b, .reg c, .reg d, .reg e, .reg f, .reg g] :
        Fin 7 → Operand n) i).eval regs) = ![va, vb, vc, vd, ve, vf, vg] := by
  funext i; fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  · exact hg

/-- Evaluates an `8`-register wiring vector `![.reg a, ..., .reg h]` against `regs`. -/
theorem wire8_eq {n : ℕ} {regs : Fin n → ℕ} {a b c d e f g h : Fin n}
    {va vb vc vd ve vf vg vh : ℕ}
    (ha : regs a = va) (hb : regs b = vb) (hc : regs c = vc) (hd : regs d = vd)
    (he : regs e = ve) (hf : regs f = vf) (hg : regs g = vg) (hh : regs h = vh) :
    (fun i : Fin 8 ↦
      ((![Operand.reg a, .reg b, .reg c, .reg d, .reg e, .reg f, .reg g, .reg h] :
        Fin 8 → Operand n) i).eval regs) = ![va, vb, vc, vd, ve, vf, vg, vh] := by
  funext i; fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  · exact hg
  · exact hh

/-- Evaluates a `9`-register wiring vector `![.reg a, ..., .reg k]` against `regs`. -/
theorem wire9_eq {n : ℕ} {regs : Fin n → ℕ} {a b c d e f g h k : Fin n}
    {va vb vc vd ve vf vg vh vk : ℕ}
    (ha : regs a = va) (hb : regs b = vb) (hc : regs c = vc) (hd : regs d = vd)
    (he : regs e = ve) (hf : regs f = vf) (hg : regs g = vg) (hh : regs h = vh)
    (hk : regs k = vk) :
    (fun i : Fin 9 ↦
      ((![Operand.reg a, .reg b, .reg c, .reg d, .reg e, .reg f, .reg g, .reg h, .reg k] :
        Fin 9 → Operand n) i).eval regs) = ![va, vb, vc, vd, ve, vf, vg, vh, vk] := by
  funext i; fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  · exact hg
  · exact hh
  · exact hk

/-- Evaluates a `10`-register wiring vector `![.reg a, ..., .reg l]` against `regs`. -/
theorem wire10_eq {n : ℕ} {regs : Fin n → ℕ} {a b c d e f g h k l : Fin n}
    {va vb vc vd ve vf vg vh vk vl : ℕ}
    (ha : regs a = va) (hb : regs b = vb) (hc : regs c = vc) (hd : regs d = vd)
    (he : regs e = ve) (hf : regs f = vf) (hg : regs g = vg) (hh : regs h = vh)
    (hk : regs k = vk) (hl : regs l = vl) :
    (fun i : Fin 10 ↦
      ((![Operand.reg a, .reg b, .reg c, .reg d, .reg e, .reg f, .reg g, .reg h, .reg k,
        .reg l] : Fin 10 → Operand n) i).eval regs) =
      ![va, vb, vc, vd, ve, vf, vg, vh, vk, vl] := by
  funext i; fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  · exact hg
  · exact hh
  · exact hk
  · exact hl

/-! ### Small building-block subroutines -/

/-- One-operation squaring subroutine (`a ↦ a * a`) returning `a ^ 2` in register `1`. -/
def sqOneProg : ArithSLP 1 1 := ArithSLP.nil.step .mul (.reg 0) (.reg 0)

/-- Output evaluation, positive-divisor safety, exact subtraction, and `maxStepVal` of `sqOneProg`
on `![a]`. -/
theorem sqOneProg_spec (a : ℕ) :
    sqOneProg.run ![a] ⟨1, by decide⟩ = a ^ 2 ∧ sqOneProg.SafeDiv ![a] ∧
      sqOneProg.ExactSub ![a] ∧ sqOneProg.maxStepVal ![a] = a ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sqOneProg, ArithSLP.run_snoc_apply, sq]

/-- Two-operation quotient subroutine `(T, D) ↦ ⌊T / (D ∸ 1)⌋` returning the quotient in register
`3`. -/
def divSubOneProg : ArithSLP 2 2 :=
  ArithSLP.nil |>.step .tsub (.reg 1) (.const 1) |>.step .div (.reg 0) (.reg 2)

/-- For `2 ≤ D`, `divSubOneProg` on `![T, D]` returns `T / (D - 1)` in register `3`, satisfies
`SafeDiv` and `ExactSub`, and has `maxStepVal` at most `max T D`. -/
theorem divSubOneProg_spec {T D : ℕ} (hD : 2 ≤ D) :
    divSubOneProg.run ![T, D] ⟨3, by decide⟩ = T / (D - 1) ∧ divSubOneProg.SafeDiv ![T, D] ∧
      divSubOneProg.ExactSub ![T, D] ∧ divSubOneProg.maxStepVal ![T, D] ≤ max T D := by
  have hpos : 0 < D - 1 := by omega
  have h1 : 1 ≤ D := by omega
  refine ⟨by simp [divSubOneProg, ArithSLP.run_snoc_apply],
    by simp [divSubOneProg, ArithSLP.run_snoc_apply, hpos],
    by simp [divSubOneProg, ArithSLP.run_snoc_apply, h1], ?_⟩
  rw [ArithSLP.maxStepVal_le_iff]
  intro j; fin_cases j
  · have h : divSubOneProg.run ![T, D] ⟨2, by decide⟩ = D - 1 := by
      simp [divSubOneProg, ArithSLP.run_snoc_apply]
    exact h ▸ (Nat.sub_le D 1).trans (le_max_right T D)
  · have h : divSubOneProg.run ![T, D] ⟨3, by decide⟩ = T / (D - 1) := by
      simp [divSubOneProg, ArithSLP.run_snoc_apply]
    exact h ▸ (Nat.div_le_self T _).trans (le_max_left T D)

/-- Three-operation paired-quotient subroutine `(Tx, Ty, D) ↦ (⌊Tx / (D ∸ 1)⌋, ⌊Ty / (D ∸ 1)⌋)`
returning the two quotients in registers `4` and `5`. -/
def divSubOnePairProg : ArithSLP 3 3 :=
  ArithSLP.nil |>.step .tsub (.reg 2) (.const 1) |>.step .div (.reg 0) (.reg 3)
    |>.step .div (.reg 1) (.reg 3)

/-- For `2 ≤ D`, `divSubOnePairProg` on `![Tx, Ty, D]` returns `(Tx / (D - 1), Ty / (D - 1))` in
registers `(4, 5)`, satisfies `SafeDiv` and `ExactSub`, and has `maxStepVal` at most
`max (max Tx Ty) D`. -/
theorem divSubOnePairProg_spec {Tx Ty D : ℕ} (hD : 2 ≤ D) :
    divSubOnePairProg.run ![Tx, Ty, D] ⟨4, by decide⟩ = Tx / (D - 1) ∧
      divSubOnePairProg.run ![Tx, Ty, D] ⟨5, by decide⟩ = Ty / (D - 1) ∧
      divSubOnePairProg.SafeDiv ![Tx, Ty, D] ∧ divSubOnePairProg.ExactSub ![Tx, Ty, D] ∧
      divSubOnePairProg.maxStepVal ![Tx, Ty, D] ≤ max (max Tx Ty) D := by
  have hpos : 0 < D - 1 := by omega
  have h1 : 1 ≤ D := by omega
  refine ⟨by simp [divSubOnePairProg, ArithSLP.run_snoc_apply],
    by simp [divSubOnePairProg, ArithSLP.run_snoc_apply],
    by simp [divSubOnePairProg, ArithSLP.run_snoc_apply, hpos],
    by simp [divSubOnePairProg, ArithSLP.run_snoc_apply, h1], ?_⟩
  rw [ArithSLP.maxStepVal_le_iff]
  intro j; fin_cases j
  · have h : divSubOnePairProg.run ![Tx, Ty, D] ⟨3, by decide⟩ = D - 1 := by
      simp [divSubOnePairProg, ArithSLP.run_snoc_apply]
    exact h ▸ (Nat.sub_le D 1).trans (le_max_right _ _)
  · have h : divSubOnePairProg.run ![Tx, Ty, D] ⟨4, by decide⟩ = Tx / (D - 1) := by
      simp [divSubOnePairProg, ArithSLP.run_snoc_apply]
    exact h ▸ (Nat.div_le_self Tx _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have h : divSubOnePairProg.run ![Tx, Ty, D] ⟨5, by decide⟩ = Ty / (D - 1) := by
      simp [divSubOnePairProg, ArithSLP.run_snoc_apply]
    exact h ▸ (Nat.div_le_self Ty _).trans ((le_max_right _ _).trans (le_max_left _ _))

/-! ### Private helpers for Post-HW tails and parameter prefixes -/

private lemma three_le_K_of_pellX {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) : 3 ≤ K := by
  have := two_le_pellX_one hd hns
  omega

private lemma bitLen_combined_post_val {K A B : ℕ} (hK : 3 ≤ K) (hA : A < 2 * K) (hB : B < 2 * K) :
    bitLen ((2 * K + 1) * boxWeightSum K + (A + 2 * K * B)) ≤ 2 * K ^ 3 := by
  have h1 : (2 * K + 1) * boxWeightSum K + (A + 2 * K * B) ≤ 20 * K ^ 4 := by
    rw [boxWeightSum_def]
    have hK3 : K ^ 2 * (K - 1) ≤ K ^ 3 := by
      calc K ^ 2 * (K - 1) ≤ K ^ 2 * K := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = K ^ 3 := by ring
    have hσ : K ^ 2 * (K - 1) / 2 ≤ K ^ 3 := (Nat.div_le_self _ _).trans hK3
    have h34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hK4 : K * K ^ 3 = K ^ 4 := by ring
    have h24 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  exact (bitLen_le_bitLen h1).trans (bitLen_twenty_K_pow_four_le hK)

private lemma bitLen_single_post_val {K A : ℕ} (hK : 3 ≤ K) (hA : A < 2 * K) :
    bitLen (max (K ^ 2 * (K - 1)) (boxWeightSum K + A)) ≤ 2 * K ^ 3 := by
  have h1 : max (K ^ 2 * (K - 1)) (boxWeightSum K + A) ≤ 20 * K ^ 4 := by
    rw [boxWeightSum_def]
    have hK3 : K ^ 2 * (K - 1) ≤ K ^ 3 := by
      calc K ^ 2 * (K - 1) ≤ K ^ 2 * K := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = K ^ 3 := by ring
    have hσ : K ^ 2 * (K - 1) / 2 ≤ K ^ 3 := (Nat.div_le_self _ _).trans hK3
    have h34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h14 : K ≤ K ^ 4 := Nat.le_self_pow (by decide) K
    exact max_le (by omega) (by omega)
  exact (bitLen_le_bitLen h1).trans (bitLen_twenty_K_pow_four_le hK)

private lemma recoverProg_post_triple_le {d K B : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hB : 2 * K ^ 3 ≤ B) :
    let sub_inp := ![d, pellSumX d K, pellSumY d K]
    recoverProg.SafeDiv sub_inp ∧ recoverProg.ExactSub sub_inp ∧
      bitLen (recoverProg.maxStepVal sub_inp) ≤ B :=
  ⟨recoverProg_safeDiv hd hns hK, recoverProg_exactSub hd hns hK,
    ((bitLen_le_bitLen (recoverProg_maxStepVal_le hd hns hK)).trans
      (bitLen_twenty_K_pow_four_le (three_le_K_of_pellX hd hns hK))).trans hB⟩

private lemma call_recover_post {k m B : ℕ} {p : ArithSLP k m} {inp : Fin k → ℕ}
    {d K : ℕ} {rd rA rB rx ry : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K)
    (hB : 2 * K ^ 3 ≤ B)
    (hrd : rd < k + m) (hrA : rA < k + m) (hrB : rB < k + m)
    (hvd : p.run inp ⟨rd, hrd⟩ = d)
    (hvA : p.run inp ⟨rA, hrA⟩ = pellSumX d K)
    (hvB : p.run inp ⟨rB, hrB⟩ = pellSumY d K)
    (hrx : rx = k + m + 8) (hry : ry = k + m + 11)
    (hp : p.SafeDiv inp ∧ p.ExactSub inp ∧ bitLen (p.maxStepVal inp) ≤ B) :
    let prog := p.call recoverProg ![.reg ⟨rd, hrd⟩, .reg ⟨rA, hrA⟩, .reg ⟨rB, hrB⟩]
    prog.run inp ⟨rx, by omega⟩ = pellX d 1 ∧
      prog.run inp ⟨ry, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv inp ∧ prog.ExactSub inp ∧ bitLen (prog.maxStepVal inp) ≤ B := by
  have hw := wire3_eq hvd hvA hvB
  have hs := call_chain p recoverProg _ inp ![d, pellSumX d K, pellSumY d K] hw hp
    (recoverProg_post_triple_le hd hns hK hB)
  exact ⟨run_call_new_val hw (j := 8) (by decide) hrx (recoverProg_run_x hd hns hK),
    run_call_new_val hw (j := 11) (by decide) hry (recoverProg_run_y hd hns hK),
    hs.1, hs.2.1, hs.2.2⟩

private lemma extractOProg_post_triple {d K w H B : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w)
    (hA : pellSumX d K < 2 * K) (hH : H / w = boxWeightSum K + pellSumX d K)
    (hB : 2 * K ^ 3 ≤ B) :
    let sub := ![K, w, K - 1, H]
    extractOProg.run sub ⟨8, by decide⟩ = pellSumX d K ∧
      extractOProg.SafeDiv sub ∧ extractOProg.ExactSub sub ∧
      bitLen (extractOProg.maxStepVal sub) ≤ B := by
  set sub : Fin 4 → ℕ := ![K, w, K - 1, H]
  have hr : extractOProg.run sub ⟨8, by decide⟩ = pellSumX d K :=
    extractOProg_evalAt_eq sub rfl hH
  have hs : extractOProg.SafeDiv sub := (extractOProg_safeDiv_iff sub).mpr hw
  have he : extractOProg.ExactSub sub :=
    (extractOProg_exactSub_iff sub).mpr (by
      change K ^ 2 * (K - 1) / 2 ≤ H / w
      rw [← boxWeightSum_def, hH]
      exact Nat.le_add_right _ _)
  have hbl : bitLen (extractOProg.maxStepVal sub) ≤ B := by
    have ht : 1 ≤ sub 2 := by change 1 ≤ K - 1; omega
    rw [extractOProg_maxStepVal_of_le sub ht]
    change bitLen (max (K ^ 2 * (K - 1)) (H / w)) ≤ B
    rw [hH]
    exact (bitLen_single_post_val hK hA).trans hB
  exact ⟨hr, hs, he, hbl⟩

private lemma extractOGivenSigma_post_triple {K w H A B : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w)
    (hA : A < 2 * K) (hH : H / w = boxWeightSum K + A) (hB : 2 * K ^ 3 ≤ B) :
    let sub_inp := ![w, H, boxWeightSum K]
    extractOGivenSigmaProg.run sub_inp ⟨4, by decide⟩ = A ∧
      extractOGivenSigmaProg.SafeDiv sub_inp ∧ extractOGivenSigmaProg.ExactSub sub_inp ∧
      bitLen (extractOGivenSigmaProg.maxStepVal sub_inp) ≤ B := by
  set sub_inp : Fin 3 → ℕ := ![w, H, boxWeightSum K]
  have hr : extractOGivenSigmaProg.run sub_inp ⟨4, by decide⟩ = A :=
    extractOGivenSigmaProg_evalAt_eq sub_inp hH
  have hs : extractOGivenSigmaProg.SafeDiv sub_inp :=
    (extractOGivenSigmaProg_safeDiv_iff sub_inp).mpr hw
  have he : extractOGivenSigmaProg.ExactSub sub_inp :=
    (extractOGivenSigmaProg_exactSub_iff sub_inp).mpr (by
      change boxWeightSum K ≤ H / w
      rw [hH]
      exact Nat.le_add_right _ _)
  have hbl : bitLen (extractOGivenSigmaProg.maxStepVal sub_inp) ≤ B := by
    rw [extractOGivenSigmaProg_maxStepVal sub_inp]
    change bitLen (H / w) ≤ B
    rw [hH]
    exact ((bitLen_le_bitLen (le_max_right (K ^ 2 * (K - 1)) _)).trans
      (bitLen_single_post_val hK hA)).trans hB
  exact ⟨hr, hs, he, hbl⟩

private lemma coord_pow_setup {d K m w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hm : 1 ≤ m) (hw : 1 ≤ w)
    (hmw : 2 * d ≤ m * w) :
    let p := (2 ^ (m * w)) ^ K
    (2 ^ (m * w)) ^ (K ^ 2) = p ^ K ∧ 2 ^ (2 * d * K) ≤ p ∧
      bitLen ((p + 1) ^ (2 * d * K)) ≤
        max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2) := by
  set p := (2 ^ (m * w)) ^ K
  have hp_eq : p = 2 ^ (m * w * K) := (pow_mul 2 (m * w) K).symm
  have hpK : (2 ^ (m * w)) ^ (K ^ 2) = p ^ K := by
    dsimp only [p]; rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hp_ge : 2 ^ (2 * d * K) ≤ p := by
    rw [hp_eq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right K hmw)
  have hbl : bitLen ((p + 1) ^ (2 * d * K)) ≤
      max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2) := by
    rw [hp_eq]
    exact (bitLen_coord_pow_le hd hK hm hw).trans (le_max_right _ _)
  exact ⟨hpK, hp_ge, hbl⟩

private lemma call_coordGivenH_recover_post {k m : ℕ} {p0 : ArithSLP k m} {inp : Fin k → ℕ}
    {d K m0 w : ℕ} {rd rK rA rp rv rh rx ry : ℕ}
    (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) (hm : 1 ≤ m0) (hw : 1 ≤ w)
    (hmw : 2 * d ≤ m0 * w)
    (hrd : rd < k + m) (hrK : rK < k + m) (hrA : rA < k + m)
    (hrp : rp < k + m) (hrv : rv < k + m) (hrh : rh < k + m)
    (hvd : p0.run inp ⟨rd, hrd⟩ = d) (hvK : p0.run inp ⟨rK, hrK⟩ = K)
    (hvA : p0.run inp ⟨rA, hrA⟩ = pellSumX d K)
    (hvp : p0.run inp ⟨rp, hrp⟩ = (2 ^ (m0 * w)) ^ K)
    (hvv : p0.run inp ⟨rv, hrv⟩ = (2 ^ (m0 * w)) ^ (K ^ 2))
    (hvh : p0.run inp ⟨rh, hrh⟩ = 2 * K)
    (hrx : rx = k + m + 14 + 8) (hry : ry = k + m + 14 + 11)
    (hs0 : p0.SafeDiv inp ∧ p0.ExactSub inp ∧
      bitLen (p0.maxStepVal inp) ≤ max (2 * K ^ 3) ((2 * m0 + 1) * w * d * K ^ 2)) :
    let p1 := p0.call coordGivenHProg
      ![.reg ⟨rd, hrd⟩, .reg ⟨rK, hrK⟩, .reg ⟨rA, hrA⟩,
        .reg ⟨rp, hrp⟩, .reg ⟨rv, hrv⟩, .reg ⟨rh, hrh⟩]
    let prog := p1.call recoverProg
      ![.reg ⟨rd, by omega⟩, .reg ⟨rA, by omega⟩, .reg ⟨k + m + 13, by omega⟩]
    prog.run inp ⟨rx, by omega⟩ = pellX d 1 ∧
      prog.run inp ⟨ry, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv inp ∧ prog.ExactSub inp ∧
      bitLen (prog.maxStepVal inp) ≤ max (2 * K ^ 3) ((2 * m0 + 1) * w * d * K ^ 2) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  obtain ⟨hpK, hp_ge, hcoord_bl⟩ := coord_pow_setup hd hK3 hm hw hmw
  set p := (2 ^ (m0 * w)) ^ K
  set p1 := p0.call coordGivenHProg
    ![.reg ⟨rd, hrd⟩, .reg ⟨rK, hrK⟩, .reg ⟨rA, hrA⟩,
      .reg ⟨rp, hrp⟩, .reg ⟨rv, hrv⟩, .reg ⟨rh, hrh⟩]
  have hw1 := wire6_eq hvd hvK hvA hvp (hvv.trans hpK) hvh
  have hB1 : p1.run inp ⟨k + m + 13, by omega⟩ = pellSumY d K :=
    run_call_new_val hw1 (j := 13) (by decide) rfl (coordGivenHProg_run hd hns hK hp_ge)
  have hs1 := call_chain p0 coordGivenHProg _ inp ![d, K, pellSumX d K, p, p ^ K, 2 * K] hw1 hs0
    ⟨coordGivenHProg_safeDiv hd hns hK hp_ge, coordGivenHProg_exactSub hd,
      (bitLen_le_bitLen (coordGivenHProg_maxStepVal_le hd hns hK hp_ge)).trans hcoord_bl⟩
  exact call_recover_post hd hns hK (le_max_left _ _) (by omega) (by omega) (by omega)
    (run_call_old_val hrd hvd) (run_call_old_val hrA hvA) hB1 hrx hry hs1

/-! ### Post-HW tail programs and specifications -/

/-- Post-HW tail (`22` operations) for combined-weight programs on `(d, K, w, t, H_M)`, returning
`(X_1, Y_1)` in registers `(23, 26)`. -/
def scPostProg : ArithSLP 5 22 :=
  ((ArithSLP.nil : ArithSLP 5 0).call extractCProg ![.reg 1, .reg 2, .reg 3, .reg 4])
    |>.call recoverProg ![.reg 0, .reg 13, .reg 14]

/-- On `![d, K, w, K - 1, H_M]` when `2 ≤ d` is nonsquare, `pellX d 1 < K`, `1 ≤ w`, and
`H_M / w = (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)`, `scPostProg`
outputs `(pellX d 1, pellY d 1)` in registers `(23, 26)`, satisfies `SafeDiv` and `ExactSub`, and
has `bitLen (maxStepVal) ≤ 2 * K ^ 3`. -/
theorem scPostProg_spec {d K w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hH : H_M / w = (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)) :
    scPostProg.run ![d, K, w, K - 1, H_M] ⟨23, by decide⟩ = pellX d 1 ∧
      scPostProg.run ![d, K, w, K - 1, H_M] ⟨26, by decide⟩ = pellY d 1 ∧
      scPostProg.SafeDiv ![d, K, w, K - 1, H_M] ∧
      scPostProg.ExactSub ![d, K, w, K - 1, H_M] ∧
      bitLen (scPostProg.maxStepVal ![d, K, w, K - 1, H_M]) ≤ 2 * K ^ 3 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hA := pellSumX_lt_two_mul hd hns hK
  have hB := pellSumY_lt_two_mul hd hns hK
  set inp : Fin 5 → ℕ := ![d, K, w, K - 1, H_M]
  set sub0 : Fin 4 → ℕ := ![K, w, K - 1, H_M]
  set p0 := (ArithSLP.nil : ArithSLP 5 0).call extractCProg ![.reg 1, .reg 2, .reg 3, .reg 4]
  have hw0 := wire4_eq (regs := (ArithSLP.nil : ArithSLP 5 0).run inp)
    (a := 1) (b := 2) (c := 3) (d := 4) (va := K) (vb := w) (vc := K - 1) (vd := H_M)
    rfl rfl rfl rfl
  have hev := extractCProg_evalPair sub0 hA rfl hH
  rw [ArithSLP.evalPair_def, Prod.mk.injEq] at hev
  have hA0 : p0.run inp ⟨13, by decide⟩ = pellSumX d K :=
    run_call_new_val hw0 (j := 8) (by decide) rfl hev.1
  have hB0 : p0.run inp ⟨14, by decide⟩ = pellSumY d K :=
    run_call_new_val hw0 (j := 9) (by decide) rfl hev.2
  have hex0 : extractCProg.ExactSub sub0 :=
    (extractCProg_exactSub_iff sub0).mpr (by
      change (2 * K + 1) * (K ^ 2 * (K - 1) / 2) ≤ H_M / w
      rw [← boxWeightSum_def, hH]; exact Nat.le_add_right _ _)
  have hbl0 : bitLen (extractCProg.maxStepVal sub0) ≤ 2 * K ^ 3 := by
    have hk2 : 2 ≤ sub0 0 := by change 2 ≤ K; omega
    have ht1 : 1 ≤ sub0 2 := by change 1 ≤ K - 1; omega
    rw [extractCProg_maxStepVal_eq sub0 hk2 ht1 hex0]
    change bitLen (H_M / w) ≤ 2 * K ^ 3
    rw [hH]; exact bitLen_combined_post_val hK3 hA hB
  have hs0 := call_chain (p := (ArithSLP.nil : ArithSLP 5 0)) (sub := extractCProg)
    (B := 2 * K ^ 3) _ inp sub0 hw0 ⟨trivial, trivial, by simp⟩
    ⟨(extractCProg_safeDiv_iff sub0).mpr ⟨by change 1 ≤ K; omega, hw⟩, hex0, hbl0⟩
  exact call_recover_post hd hns hK le_rfl (by decide) (by decide) (by decide)
    (run_input_val p0 inp (i := 0) (by decide) (v := d) rfl) hA0 hB0 rfl rfl hs0

/-- Bundled `evalPair` form of `scPostProg_spec` at output registers `(23, 26)`. -/
theorem scPostProg_evalPair {d K w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hH : H_M / w = (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)) :
    scPostProg.evalPair ⟨23, by decide⟩ ⟨26, by decide⟩ ![d, K, w, K - 1, H_M] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx, hy, -, -, -⟩ := scPostProg_spec hd hns hK hw hH
  rw [ArithSLP.evalPair_def, hx, hy]

/-- Post-HW tail (`21` operations) for combined-weight programs with precomputed `C = 2 * K` on
`(d, K, w, t, H_M, C)`, returning `(X_1, Y_1)` in registers `(23, 26)`. -/
def scPostGivenCProg : ArithSLP 6 21 :=
  ((ArithSLP.nil : ArithSLP 6 0).call extractCGivenCProg ![.reg 1, .reg 2, .reg 3, .reg 4, .reg 5])
    |>.call recoverProg ![.reg 0, .reg 13, .reg 14]

/-- On `![d, K, w, K - 1, H_M, 2 * K]` when `2 ≤ d` is nonsquare, `pellX d 1 < K`, `1 ≤ w`, and
`H_M / w = (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)`,
`scPostGivenCProg` outputs `(pellX d 1, pellY d 1)` in registers `(23, 26)`, satisfies `SafeDiv`
and `ExactSub`, and has `bitLen (maxStepVal) ≤ 2 * K ^ 3`. -/
theorem scPostGivenCProg_spec {d K w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hH : H_M / w = (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)) :
    scPostGivenCProg.run ![d, K, w, K - 1, H_M, 2 * K] ⟨23, by decide⟩ = pellX d 1 ∧
      scPostGivenCProg.run ![d, K, w, K - 1, H_M, 2 * K] ⟨26, by decide⟩ = pellY d 1 ∧
      scPostGivenCProg.SafeDiv ![d, K, w, K - 1, H_M, 2 * K] ∧
      scPostGivenCProg.ExactSub ![d, K, w, K - 1, H_M, 2 * K] ∧
      bitLen (scPostGivenCProg.maxStepVal ![d, K, w, K - 1, H_M, 2 * K]) ≤ 2 * K ^ 3 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hA := pellSumX_lt_two_mul hd hns hK
  have hB := pellSumY_lt_two_mul hd hns hK
  set inp : Fin 6 → ℕ := ![d, K, w, K - 1, H_M, 2 * K]
  set sub0 : Fin 5 → ℕ := ![K, w, K - 1, H_M, 2 * K]
  set p0 :=
    (ArithSLP.nil : ArithSLP 6 0).call extractCGivenCProg ![.reg 1, .reg 2, .reg 3, .reg 4, .reg 5]
  have hw0 := wire5_eq (regs := (ArithSLP.nil : ArithSLP 6 0).run inp)
    (a := 1) (b := 2) (c := 3) (d := 4) (e := 5)
    (va := K) (vb := w) (vc := K - 1) (vd := H_M) (ve := 2 * K) rfl rfl rfl rfl rfl
  have hev := extractCGivenCProg_evalPair sub0 hA rfl hH
  rw [ArithSLP.evalPair_def, Prod.mk.injEq] at hev
  have hA0 : p0.run inp ⟨13, by decide⟩ = pellSumX d K :=
    run_call_new_val hw0 (j := 7) (by decide) rfl hev.1
  have hB0 : p0.run inp ⟨14, by decide⟩ = pellSumY d K :=
    run_call_new_val hw0 (j := 8) (by decide) rfl hev.2
  have hex0 : extractCGivenCProg.ExactSub sub0 :=
    (extractCGivenCProg_exactSub_iff sub0).mpr (by
      change (2 * K + 1) * (K ^ 2 * (K - 1) / 2) ≤ H_M / w
      rw [← boxWeightSum_def, hH]; exact Nat.le_add_right _ _)
  have hbl0 : bitLen (extractCGivenCProg.maxStepVal sub0) ≤ 2 * K ^ 3 := by
    have hk2 : 2 ≤ sub0 0 := by change 2 ≤ K; omega
    have ht1 : 1 ≤ sub0 2 := by change 1 ≤ K - 1; omega
    have hc2 : 2 ≤ sub0 4 := by change 2 ≤ 2 * K; omega
    rw [extractCGivenCProg_maxStepVal_eq sub0 hk2 ht1 hc2 hex0]
    change bitLen (H_M / w) ≤ 2 * K ^ 3
    rw [hH]; exact bitLen_combined_post_val hK3 hA hB
  have hs0 := call_chain (p := (ArithSLP.nil : ArithSLP 6 0)) (sub := extractCGivenCProg)
    (B := 2 * K ^ 3) _ inp sub0 hw0 ⟨trivial, trivial, by simp⟩
    ⟨(extractCGivenCProg_safeDiv_iff sub0).mpr ⟨hw, by change 1 ≤ 2 * K; omega⟩, hex0, hbl0⟩
  exact call_recover_post hd hns hK le_rfl (by decide) (by decide) (by decide)
    (run_input_val p0 inp (i := 0) (by decide) (v := d) rfl) hA0 hB0 rfl rfl hs0

/-- Bundled `evalPair` form of `scPostGivenCProg_spec` at output registers `(23, 26)`. -/
theorem scPostGivenCProg_evalPair {d K w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hH : H_M / w = (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)) :
    scPostGivenCProg.evalPair ⟨23, by decide⟩ ⟨26, by decide⟩ ![d, K, w, K - 1, H_M, 2 * K] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx, hy, -, -, -⟩ := scPostGivenCProg_spec hd hns hK hw hH
  rw [ArithSLP.evalPair_def, hx, hy]

/-- Post-HW tail (`17` operations) for smaller-`e` combined-weight programs on
`(d, w, H_M, C, C_+, σ)`, returning `(X_1, Y_1)` in registers `(19, 22)`. -/
def scSmallEPostProg : ArithSLP 6 17 :=
  ((ArithSLP.nil : ArithSLP 6 0).call extractCRestProg ![.reg 1, .reg 2, .reg 3, .reg 4, .reg 5])
    |>.call recoverProg ![.reg 0, .reg 9, .reg 10]

/-- On `![d, w, H_M, 2 * K, 2 * K + 1, boxWeightSum K]` when `2 ≤ d` is nonsquare, `pellX d 1 < K`,
`1 ≤ w`, and `H_M / w = (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)`,
`scSmallEPostProg` outputs `(pellX d 1, pellY d 1)` in registers `(19, 22)`, satisfies `SafeDiv`
and `ExactSub`, and has `bitLen (maxStepVal) ≤ 2 * K ^ 3`. -/
theorem scSmallEPostProg_spec {d K w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hH : H_M / w = (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)) :
    scSmallEPostProg.run ![d, w, H_M, 2 * K, 2 * K + 1, boxWeightSum K] ⟨19, by decide⟩ =
        pellX d 1 ∧
      scSmallEPostProg.run ![d, w, H_M, 2 * K, 2 * K + 1, boxWeightSum K] ⟨22, by decide⟩ =
        pellY d 1 ∧
      scSmallEPostProg.SafeDiv ![d, w, H_M, 2 * K, 2 * K + 1, boxWeightSum K] ∧
      scSmallEPostProg.ExactSub ![d, w, H_M, 2 * K, 2 * K + 1, boxWeightSum K] ∧
      bitLen (scSmallEPostProg.maxStepVal ![d, w, H_M, 2 * K, 2 * K + 1, boxWeightSum K]) ≤
        2 * K ^ 3 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hA := pellSumX_lt_two_mul hd hns hK
  have hB := pellSumY_lt_two_mul hd hns hK
  set inp : Fin 6 → ℕ := ![d, w, H_M, 2 * K, 2 * K + 1, boxWeightSum K]
  set sub0 : Fin 5 → ℕ := ![w, H_M, 2 * K, 2 * K + 1, boxWeightSum K]
  set p0 :=
    (ArithSLP.nil : ArithSLP 6 0).call extractCRestProg ![.reg 1, .reg 2, .reg 3, .reg 4, .reg 5]
  have hw0 := wire5_eq (regs := (ArithSLP.nil : ArithSLP 6 0).run inp)
    (a := 1) (b := 2) (c := 3) (d := 4) (e := 5)
    (va := w) (vb := H_M) (vc := 2 * K) (vd := 2 * K + 1) (ve := boxWeightSum K)
    rfl rfl rfl rfl rfl
  have hev := extractCRestProg_evalPair sub0 hA hH
  rw [ArithSLP.evalPair_def, Prod.mk.injEq] at hev
  have hA0 : p0.run inp ⟨9, by decide⟩ = pellSumX d K :=
    run_call_new_val hw0 (j := 3) (by decide) rfl hev.1
  have hB0 : p0.run inp ⟨10, by decide⟩ = pellSumY d K :=
    run_call_new_val hw0 (j := 4) (by decide) rfl hev.2
  have hex0 : extractCRestProg.ExactSub sub0 :=
    (extractCRestProg_exactSub_iff sub0).mpr (by
      change (2 * K + 1) * boxWeightSum K ≤ H_M / w
      rw [hH]; exact Nat.le_add_right _ _)
  have hbl0 : bitLen (extractCRestProg.maxStepVal sub0) ≤ 2 * K ^ 3 := by
    rw [extractCRestProg_maxStepVal_eq sub0 hex0]
    change bitLen (H_M / w) ≤ 2 * K ^ 3
    rw [hH]; exact bitLen_combined_post_val hK3 hA hB
  have hs0 := call_chain (p := (ArithSLP.nil : ArithSLP 6 0)) (sub := extractCRestProg)
    (B := 2 * K ^ 3) _ inp sub0 hw0 ⟨trivial, trivial, by simp⟩
    ⟨(extractCRestProg_safeDiv_iff sub0).mpr ⟨hw, by change 1 ≤ 2 * K; omega⟩, hex0, hbl0⟩
  exact call_recover_post hd hns hK le_rfl (by decide) (by decide) (by decide)
    (run_input_val p0 inp (i := 0) (by decide) (v := d) rfl) hA0 hB0 rfl rfl hs0

/-- Bundled `evalPair` form of `scSmallEPostProg_spec` at output registers `(19, 22)`. -/
theorem scSmallEPostProg_evalPair {d K w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hH : H_M / w = (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)) :
    scSmallEPostProg.evalPair ⟨19, by decide⟩ ⟨22, by decide⟩
        ![d, w, H_M, 2 * K, 2 * K + 1, boxWeightSum K] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx, hy, -, -, -⟩ := scSmallEPostProg_spec hd hns hK hw hH
  rw [ArithSLP.evalPair_def, hx, hy]

/-- Post-HW tail (`32` operations) for single-weight programs on `(d, K, w, t, H_M, q_1, q_2)`,
returning `(X_1, Y_1)` in registers `(35, 38)`. -/
def soPostProg : ArithSLP 7 32 :=
  (((ArithSLP.nil : ArithSLP 7 0).call extractOProg ![.reg 1, .reg 2, .reg 3, .reg 4])
    |>.call coordProg ![.reg 0, .reg 1, .reg 11, .reg 5, .reg 6])
    |>.call recoverProg ![.reg 0, .reg 11, .reg 26]

/-- On `![d, K, w, K - 1, H_M, (2 ^ (m * w)) ^ K, (2 ^ (m * w)) ^ (K ^ 2)]` when `2 ≤ d` is
nonsquare, `pellX d 1 < K`, `1 ≤ m`, `1 ≤ w`, `2 * d ≤ m * w`, and
`H_M / w = boxWeightSum K + pellSumX d K`, `soPostProg` outputs `(pellX d 1, pellY d 1)` in
registers `(35, 38)`, satisfies `SafeDiv` and `ExactSub`, and has `bitLen (maxStepVal)` at most
`max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2)`. -/
theorem soPostProg_spec {d K m w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hm : 1 ≤ m) (hw : 1 ≤ w) (hmw : 2 * d ≤ m * w)
    (hH : H_M / w = boxWeightSum K + pellSumX d K) :
    let inp := ![d, K, w, K - 1, H_M, (2 ^ (m * w)) ^ K, (2 ^ (m * w)) ^ (K ^ 2)]
    soPostProg.run inp ⟨35, by decide⟩ = pellX d 1 ∧
      soPostProg.run inp ⟨38, by decide⟩ = pellY d 1 ∧
      soPostProg.SafeDiv inp ∧ soPostProg.ExactSub inp ∧
      bitLen (soPostProg.maxStepVal inp) ≤ max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hA := pellSumX_lt_two_mul hd hns hK
  obtain ⟨hpK, hp_ge, hcoord_bl⟩ := coord_pow_setup hd hK3 hm hw hmw
  set p := (2 ^ (m * w)) ^ K
  set B := max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2)
  set inp : Fin 7 → ℕ := ![d, K, w, K - 1, H_M, p, (2 ^ (m * w)) ^ (K ^ 2)]
  set p0 := (ArithSLP.nil : ArithSLP 7 0).call extractOProg ![.reg 1, .reg 2, .reg 3, .reg 4]
  set p1 := p0.call coordProg ![.reg 0, .reg 1, .reg 11, .reg 5, .reg 6]
  have hw0 := wire4_eq (regs := (ArithSLP.nil : ArithSLP 7 0).run inp)
    (a := 1) (b := 2) (c := 3) (d := 4) (va := K) (vb := w) (vc := K - 1) (vd := H_M)
    rfl rfl rfl rfl
  obtain ⟨hr0, hs0_s, hs0_e, hs0_bl⟩ :=
    extractOProg_post_triple (d := d) hK3 hw hA hH (B := B) (le_max_left _ _)
  have hA0 : p0.run inp ⟨11, by decide⟩ = pellSumX d K :=
    run_call_new_val hw0 (j := 4) (by decide) rfl hr0
  have hs0 := call_chain (p := (ArithSLP.nil : ArithSLP 7 0)) (sub := extractOProg) (B := B)
    _ inp _ hw0 ⟨trivial, trivial, by simp⟩ ⟨hs0_s, hs0_e, hs0_bl⟩
  have hq2 : inp ⟨6, by decide⟩ = p ^ K := hpK
  have hw1 := wire5_eq
    (run_input_val p0 inp (i := 0) (by decide) (v := d) rfl)
    (run_input_val p0 inp (i := 1) (by decide) (v := K) rfl)
    hA0
    (run_input_val p0 inp (i := 5) (by decide) (v := p) rfl)
    (run_input_val p0 inp (i := 6) (by decide) (v := p ^ K) hq2)
  have hB1 : p1.run inp ⟨26, by decide⟩ = pellSumY d K :=
    run_call_new_val hw1 (j := 14) (by decide) rfl (coordProg_run hd hns hK hp_ge)
  have hs1 := call_chain p0 coordProg _ inp ![d, K, pellSumX d K, p, p ^ K] hw1 hs0
    ⟨coordProg_safeDiv hd hns hK hp_ge, coordProg_exactSub hd,
      (bitLen_le_bitLen (coordProg_maxStepVal_le hd hns hK hp_ge)).trans hcoord_bl⟩
  exact call_recover_post hd hns hK (le_max_left _ _) (by decide) (by decide) (by decide)
    (run_input_val p1 inp (i := 0) (by decide) (v := d) rfl)
    (run_call_old_val (by decide) hA0) hB1 rfl rfl hs1

/-- Bundled `evalPair` form of `soPostProg_spec` at output registers `(35, 38)`. -/
theorem soPostProg_evalPair {d K m w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hm : 1 ≤ m) (hw : 1 ≤ w) (hmw : 2 * d ≤ m * w)
    (hH : H_M / w = boxWeightSum K + pellSumX d K) :
    soPostProg.evalPair ⟨35, by decide⟩ ⟨38, by decide⟩
        ![d, K, w, K - 1, H_M, (2 ^ (m * w)) ^ K, (2 ^ (m * w)) ^ (K ^ 2)] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx, hy, -, -, -⟩ := soPostProg_spec hd hns hK hm hw hmw hH
  rw [ArithSLP.evalPair_def, hx, hy]

/-- Post-HW tail (`31` operations) for single-weight programs with precomputed `h = 2 * K` on
`(d, K, w, t, H_M, q_1, q_2, h)`, returning `(X_1, Y_1)` in registers `(35, 38)`. -/
def soPostGivenHProg : ArithSLP 8 31 :=
  (((ArithSLP.nil : ArithSLP 8 0).call extractOProg ![.reg 1, .reg 2, .reg 3, .reg 4])
    |>.call coordGivenHProg ![.reg 0, .reg 1, .reg 12, .reg 5, .reg 6, .reg 7])
    |>.call recoverProg ![.reg 0, .reg 12, .reg 26]

/-- On `![d, K, w, K - 1, H_M, (2 ^ (m * w)) ^ K, (2 ^ (m * w)) ^ (K ^ 2), 2 * K]` when `2 ≤ d` is
nonsquare, `pellX d 1 < K`, `1 ≤ m`, `1 ≤ w`, `2 * d ≤ m * w`, and
`H_M / w = boxWeightSum K + pellSumX d K`, `soPostGivenHProg` outputs `(pellX d 1, pellY d 1)` in
registers `(35, 38)`, satisfies `SafeDiv` and `ExactSub`, and has `bitLen (maxStepVal)` at most
`max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2)`. -/
theorem soPostGivenHProg_spec {d K m w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hm : 1 ≤ m) (hw : 1 ≤ w) (hmw : 2 * d ≤ m * w)
    (hH : H_M / w = boxWeightSum K + pellSumX d K) :
    let inp := ![d, K, w, K - 1, H_M, (2 ^ (m * w)) ^ K, (2 ^ (m * w)) ^ (K ^ 2), 2 * K]
    soPostGivenHProg.run inp ⟨35, by decide⟩ = pellX d 1 ∧
      soPostGivenHProg.run inp ⟨38, by decide⟩ = pellY d 1 ∧
      soPostGivenHProg.SafeDiv inp ∧ soPostGivenHProg.ExactSub inp ∧
      bitLen (soPostGivenHProg.maxStepVal inp) ≤ max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2) := by
  set B := max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2)
  set inp : Fin 8 → ℕ :=
    ![d, K, w, K - 1, H_M, (2 ^ (m * w)) ^ K, (2 ^ (m * w)) ^ (K ^ 2), 2 * K]
  set p0 := (ArithSLP.nil : ArithSLP 8 0).call extractOProg ![.reg 1, .reg 2, .reg 3, .reg 4]
  have hw0 := wire4_eq (regs := (ArithSLP.nil : ArithSLP 8 0).run inp)
    (a := 1) (b := 2) (c := 3) (d := 4) (va := K) (vb := w) (vc := K - 1) (vd := H_M)
    rfl rfl rfl rfl
  obtain ⟨hr0, hs0_s, hs0_e, hs0_bl⟩ := extractOProg_post_triple (d := d)
    (three_le_K_of_pellX hd hns hK) hw (pellSumX_lt_two_mul hd hns hK) hH (B := B) (le_max_left _ _)
  have hs0 := call_chain (p := (ArithSLP.nil : ArithSLP 8 0)) (sub := extractOProg) (B := B)
    _ inp _ hw0 ⟨trivial, trivial, by simp⟩ ⟨hs0_s, hs0_e, hs0_bl⟩
  exact call_coordGivenH_recover_post hd hns hK hm hw hmw
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (run_input_val p0 inp (i := 0) (by decide) rfl)
    (run_input_val p0 inp (i := 1) (by decide) rfl)
    (run_call_new_val hw0 (j := 4) (by decide) rfl hr0)
    (run_input_val p0 inp (i := 5) (by decide) rfl)
    (run_input_val p0 inp (i := 6) (by decide) rfl)
    (run_input_val p0 inp (i := 7) (by decide) rfl)
    rfl rfl hs0

/-- Bundled `evalPair` form of `soPostGivenHProg_spec` at output registers `(35, 38)`. -/
theorem soPostGivenHProg_evalPair {d K m w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hm : 1 ≤ m) (hw : 1 ≤ w) (hmw : 2 * d ≤ m * w)
    (hH : H_M / w = boxWeightSum K + pellSumX d K) :
    soPostGivenHProg.evalPair ⟨35, by decide⟩ ⟨38, by decide⟩
        ![d, K, w, K - 1, H_M, (2 ^ (m * w)) ^ K, (2 ^ (m * w)) ^ (K ^ 2), 2 * K] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx, hy, -, -, -⟩ := soPostGivenHProg_spec hd hns hK hm hw hmw hH
  rw [ArithSLP.evalPair_def, hx, hy]

/-- Post-HW tail (`28` operations) for smaller-`e` single-weight programs on
`(d, K, w, H_M, q_1, q_2, h, σ)`, returning `(X_1, Y_1)` in registers `(32, 35)`. -/
def soSmallEPostProg : ArithSLP 8 28 :=
  (((ArithSLP.nil : ArithSLP 8 0).call extractOGivenSigmaProg ![.reg 2, .reg 3, .reg 7])
    |>.call coordGivenHProg ![.reg 0, .reg 1, .reg 9, .reg 4, .reg 5, .reg 6])
    |>.call recoverProg ![.reg 0, .reg 9, .reg 23]

/-- On `![d, K, w, H_M, (2 ^ (m * w)) ^ K, (2 ^ (m * w)) ^ (K ^ 2), 2 * K, boxWeightSum K]` when
`2 ≤ d` is nonsquare, `pellX d 1 < K`, `1 ≤ m`, `1 ≤ w`, `2 * d ≤ m * w`, and
`H_M / w = boxWeightSum K + pellSumX d K`, `soSmallEPostProg` outputs `(pellX d 1, pellY d 1)` in
registers `(32, 35)`, satisfies `SafeDiv` and `ExactSub`, and has `bitLen (maxStepVal)` at most
`max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2)`. -/
theorem soSmallEPostProg_spec {d K m w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hm : 1 ≤ m) (hw : 1 ≤ w) (hmw : 2 * d ≤ m * w)
    (hH : H_M / w = boxWeightSum K + pellSumX d K) :
    let inp := ![d, K, w, H_M, (2 ^ (m * w)) ^ K, (2 ^ (m * w)) ^ (K ^ 2), 2 * K, boxWeightSum K]
    soSmallEPostProg.run inp ⟨32, by decide⟩ = pellX d 1 ∧
      soSmallEPostProg.run inp ⟨35, by decide⟩ = pellY d 1 ∧
      soSmallEPostProg.SafeDiv inp ∧ soSmallEPostProg.ExactSub inp ∧
      bitLen (soSmallEPostProg.maxStepVal inp) ≤ max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2) := by
  set B := max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2)
  set inp : Fin 8 → ℕ :=
    ![d, K, w, H_M, (2 ^ (m * w)) ^ K, (2 ^ (m * w)) ^ (K ^ 2), 2 * K, boxWeightSum K]
  set p0 := (ArithSLP.nil : ArithSLP 8 0).call extractOGivenSigmaProg ![.reg 2, .reg 3, .reg 7]
  have hw0 := wire3_eq (regs := (ArithSLP.nil : ArithSLP 8 0).run inp)
    (a := 2) (b := 3) (c := 7) (va := w) (vb := H_M) (vc := boxWeightSum K) rfl rfl rfl
  obtain ⟨hr0, hs0_s, hs0_e, hs0_bl⟩ := extractOGivenSigma_post_triple
    (three_le_K_of_pellX hd hns hK) hw (pellSumX_lt_two_mul hd hns hK) hH (B := B) (le_max_left _ _)
  have hs0 := call_chain (p := (ArithSLP.nil : ArithSLP 8 0)) (sub := extractOGivenSigmaProg)
    (B := B) _ inp _ hw0 ⟨trivial, trivial, by simp⟩ ⟨hs0_s, hs0_e, hs0_bl⟩
  exact call_coordGivenH_recover_post hd hns hK hm hw hmw
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (run_input_val p0 inp (i := 0) (by decide) rfl)
    (run_input_val p0 inp (i := 1) (by decide) rfl)
    (run_call_new_val hw0 (j := 1) (by decide) rfl hr0)
    (run_input_val p0 inp (i := 4) (by decide) rfl)
    (run_input_val p0 inp (i := 5) (by decide) rfl)
    (run_input_val p0 inp (i := 6) (by decide) rfl)
    rfl rfl hs0

/-- Bundled `evalPair` form of `soSmallEPostProg_spec` at output registers `(32, 35)`. -/
theorem soSmallEPostProg_evalPair {d K m w H_M : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hm : 1 ≤ m) (hw : 1 ≤ w) (hmw : 2 * d ≤ m * w)
    (hH : H_M / w = boxWeightSum K + pellSumX d K) :
    soSmallEPostProg.evalPair ⟨32, by decide⟩ ⟨35, by decide⟩
        ![d, K, w, H_M, (2 ^ (m * w)) ^ K, (2 ^ (m * w)) ^ (K ^ 2), 2 * K, boxWeightSum K] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx, hy, -, -, -⟩ := soSmallEPostProg_spec hd hns hK hm hw hmw hH
  rw [ArithSLP.evalPair_def, hx, hy]

/-- Post-HW tail (`19` operations) for paired-weight programs on `(d, K, w, t, H_x, H_y)`,
returning `(X_1, Y_1)` in registers `(21, 24)`. -/
def qtPostProg : ArithSLP 6 19 :=
  ((((ArithSLP.nil : ArithSLP 6 0).call sigmaProg ![.reg 1, .reg 3])
    |>.call extractOGivenSigmaProg ![.reg 2, .reg 4, .reg 8])
    |>.call extractOGivenSigmaProg ![.reg 2, .reg 5, .reg 8])
    |>.call recoverProg ![.reg 0, .reg 10, .reg 12]

/-- On `![d, K, w, K - 1, H_x, H_y]` when `2 ≤ d` is nonsquare, `pellX d 1 < K`, `1 ≤ w`,
`H_x / w = boxWeightSum K + pellSumX d K`, and `H_y / w = boxWeightSum K + pellSumY d K`,
`qtPostProg` outputs `(pellX d 1, pellY d 1)` in registers `(21, 24)`, satisfies `SafeDiv` and
`ExactSub`, and has `bitLen (maxStepVal) ≤ 2 * K ^ 3`. -/
theorem qtPostProg_spec {d K w H_x H_y : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hx : H_x / w = boxWeightSum K + pellSumX d K)
    (hy : H_y / w = boxWeightSum K + pellSumY d K) :
    qtPostProg.run ![d, K, w, K - 1, H_x, H_y] ⟨21, by decide⟩ = pellX d 1 ∧
      qtPostProg.run ![d, K, w, K - 1, H_x, H_y] ⟨24, by decide⟩ = pellY d 1 ∧
      qtPostProg.SafeDiv ![d, K, w, K - 1, H_x, H_y] ∧
      qtPostProg.ExactSub ![d, K, w, K - 1, H_x, H_y] ∧
      bitLen (qtPostProg.maxStepVal ![d, K, w, K - 1, H_x, H_y]) ≤ 2 * K ^ 3 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hA := pellSumX_lt_two_mul hd hns hK
  have hB := pellSumY_lt_two_mul hd hns hK
  set inp : Fin 6 → ℕ := ![d, K, w, K - 1, H_x, H_y]
  set p0 := (ArithSLP.nil : ArithSLP 6 0).call sigmaProg ![.reg 1, .reg 3]
  set p1 := p0.call extractOGivenSigmaProg ![.reg 2, .reg 4, .reg 8]
  set p2 := p1.call extractOGivenSigmaProg ![.reg 2, .reg 5, .reg 8]
  have hw0 := wire2_eq (regs := (ArithSLP.nil : ArithSLP 6 0).run inp)
    (a := 1) (b := 3) (va := K) (vb := K - 1) rfl rfl
  have hσ0 : p0.run inp ⟨8, by decide⟩ = boxWeightSum K :=
    run_call_new_val hw0 (j := 2) (by decide) rfl (sigmaProg_eq_boxWeightSum ![K, K - 1] rfl rfl)
  have hbl0 : bitLen (sigmaProg.maxStepVal ![K, K - 1]) ≤ 2 * K ^ 3 := by
    have ht1 : 1 ≤ (![K, K - 1] : Fin 2 → ℕ) 1 := by change 1 ≤ K - 1; omega
    rw [sigmaProg_maxStepVal_of_le ![K, K - 1] ht1]
    change bitLen (K ^ 2 * (K - 1)) ≤ 2 * K ^ 3
    exact (bitLen_le_bitLen (le_max_left _ _)).trans (bitLen_single_post_val hK3 hA)
  have hs0 := call_chain (p := (ArithSLP.nil : ArithSLP 6 0)) (sub := sigmaProg)
    (B := 2 * K ^ 3) _ inp ![K, K - 1] hw0 ⟨trivial, trivial, by simp⟩
    ⟨sigmaProg_safeDiv _, sigmaProg_exactSub _, hbl0⟩
  have hw1 := wire3_eq
    (run_input_val p0 inp (i := 2) (by decide) (v := w) rfl)
    (run_input_val p0 inp (i := 4) (by decide) (v := H_x) rfl) hσ0
  obtain ⟨hr1, hs1_s, hs1_e, hs1_bl⟩ :=
    extractOGivenSigma_post_triple hK3 hw hA hx (B := 2 * K ^ 3) le_rfl
  have hA1 : p1.run inp ⟨10, by decide⟩ = pellSumX d K :=
    run_call_new_val hw1 (j := 1) (by decide) rfl hr1
  have hs1 := call_chain p0 extractOGivenSigmaProg _ inp _ hw1 hs0 ⟨hs1_s, hs1_e, hs1_bl⟩
  have hw2 := wire3_eq
    (run_input_val p1 inp (i := 2) (by decide) (v := w) rfl)
    (run_input_val p1 inp (i := 5) (by decide) (v := H_y) rfl)
    (run_call_old_val (by decide) hσ0)
  obtain ⟨hr2, hs2_s, hs2_e, hs2_bl⟩ :=
    extractOGivenSigma_post_triple hK3 hw hB hy (B := 2 * K ^ 3) le_rfl
  have hB2 : p2.run inp ⟨12, by decide⟩ = pellSumY d K :=
    run_call_new_val hw2 (j := 1) (by decide) rfl hr2
  have hs2 := call_chain p1 extractOGivenSigmaProg _ inp _ hw2 hs1 ⟨hs2_s, hs2_e, hs2_bl⟩
  exact call_recover_post hd hns hK le_rfl (by decide) (by decide) (by decide)
    (run_input_val p2 inp (i := 0) (by decide) (v := d) rfl)
    (run_call_old_val (by decide) hA1) hB2 rfl rfl hs2

/-- Bundled `evalPair` form of `qtPostProg_spec` at output registers `(21, 24)`. -/
theorem qtPostProg_evalPair {d K w H_x H_y : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hx : H_x / w = boxWeightSum K + pellSumX d K)
    (hy : H_y / w = boxWeightSum K + pellSumY d K) :
    qtPostProg.evalPair ⟨21, by decide⟩ ⟨24, by decide⟩ ![d, K, w, K - 1, H_x, H_y] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hrx, hry, -, -, -⟩ := qtPostProg_spec hd hns hK hw hx hy
  rw [ArithSLP.evalPair_def, hrx, hry]

/-- Post-HW tail (`16` operations) for smaller-`e` paired-weight programs on
`(d, w, H_x, H_y, σ)`, returning `(X_1, Y_1)` in registers `(17, 20)`. -/
def qtSmallEPostProg : ArithSLP 5 16 :=
  (((ArithSLP.nil : ArithSLP 5 0).call extractOGivenSigmaProg ![.reg 1, .reg 2, .reg 4])
    |>.call extractOGivenSigmaProg ![.reg 1, .reg 3, .reg 4])
    |>.call recoverProg ![.reg 0, .reg 6, .reg 8]

/-- On `![d, w, H_x, H_y, boxWeightSum K]` when `2 ≤ d` is nonsquare, `pellX d 1 < K`, `1 ≤ w`,
`H_x / w = boxWeightSum K + pellSumX d K`, and `H_y / w = boxWeightSum K + pellSumY d K`,
`qtSmallEPostProg` outputs `(pellX d 1, pellY d 1)` in registers `(17, 20)`, satisfies `SafeDiv` and
`ExactSub`, and has `bitLen (maxStepVal) ≤ 2 * K ^ 3`. -/
theorem qtSmallEPostProg_spec {d K w H_x H_y : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hx : H_x / w = boxWeightSum K + pellSumX d K)
    (hy : H_y / w = boxWeightSum K + pellSumY d K) :
    qtSmallEPostProg.run ![d, w, H_x, H_y, boxWeightSum K] ⟨17, by decide⟩ = pellX d 1 ∧
      qtSmallEPostProg.run ![d, w, H_x, H_y, boxWeightSum K] ⟨20, by decide⟩ = pellY d 1 ∧
      qtSmallEPostProg.SafeDiv ![d, w, H_x, H_y, boxWeightSum K] ∧
      qtSmallEPostProg.ExactSub ![d, w, H_x, H_y, boxWeightSum K] ∧
      bitLen (qtSmallEPostProg.maxStepVal ![d, w, H_x, H_y, boxWeightSum K]) ≤ 2 * K ^ 3 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hA := pellSumX_lt_two_mul hd hns hK
  have hB := pellSumY_lt_two_mul hd hns hK
  set inp : Fin 5 → ℕ := ![d, w, H_x, H_y, boxWeightSum K]
  set p0 := (ArithSLP.nil : ArithSLP 5 0).call extractOGivenSigmaProg ![.reg 1, .reg 2, .reg 4]
  set p1 := p0.call extractOGivenSigmaProg ![.reg 1, .reg 3, .reg 4]
  have hw0 := wire3_eq (regs := (ArithSLP.nil : ArithSLP 5 0).run inp)
    (a := 1) (b := 2) (c := 4) (va := w) (vb := H_x) (vc := boxWeightSum K) rfl rfl rfl
  obtain ⟨hr0, hs0_s, hs0_e, hs0_bl⟩ :=
    extractOGivenSigma_post_triple hK3 hw hA hx (B := 2 * K ^ 3) le_rfl
  have hA0 : p0.run inp ⟨6, by decide⟩ = pellSumX d K :=
    run_call_new_val hw0 (j := 1) (by decide) rfl hr0
  have hs0 := call_chain (p := (ArithSLP.nil : ArithSLP 5 0)) (sub := extractOGivenSigmaProg)
    (B := 2 * K ^ 3) _ inp _ hw0 ⟨trivial, trivial, by simp⟩ ⟨hs0_s, hs0_e, hs0_bl⟩
  have hw1 := wire3_eq
    (run_input_val p0 inp (i := 1) (by decide) (v := w) rfl)
    (run_input_val p0 inp (i := 3) (by decide) (v := H_y) rfl)
    (run_input_val p0 inp (i := 4) (by decide) (v := boxWeightSum K) rfl)
  obtain ⟨hr1, hs1_s, hs1_e, hs1_bl⟩ :=
    extractOGivenSigma_post_triple hK3 hw hB hy (B := 2 * K ^ 3) le_rfl
  have hB1 : p1.run inp ⟨8, by decide⟩ = pellSumY d K :=
    run_call_new_val hw1 (j := 1) (by decide) rfl hr1
  have hs1 := call_chain p0 extractOGivenSigmaProg _ inp _ hw1 hs0 ⟨hs1_s, hs1_e, hs1_bl⟩
  exact call_recover_post hd hns hK le_rfl (by decide) (by decide) (by decide)
    (run_input_val p1 inp (i := 0) (by decide) (v := d) rfl)
    (run_call_old_val (by decide) hA0) hB1 rfl rfl hs1

/-- Bundled `evalPair` form of `qtSmallEPostProg_spec` at output registers `(17, 20)`. -/
theorem qtSmallEPostProg_evalPair {d K w H_x H_y : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hx : H_x / w = boxWeightSum K + pellSumX d K)
    (hy : H_y / w = boxWeightSum K + pellSumY d K) :
    qtSmallEPostProg.evalPair ⟨17, by decide⟩ ⟨20, by decide⟩
        ![d, w, H_x, H_y, boxWeightSum K] = (pellX d 1, pellY d 1) := by
  obtain ⟨hrx, hry, -, -, -⟩ := qtSmallEPostProg_spec hd hns hK hw hx hy
  rw [ArithSLP.evalPair_def, hrx, hry]

/-! ### Smaller-`e` parameter prefix subroutines -/

private lemma param_steps_le_ec {K w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w) :
    let ec := (2 * K + 1) * (boxWeightSum K + 2 * K)
    2 * K ≤ w * ec ∧ K ^ 2 ≤ w * ec ∧ K ^ 2 * (K - 1) ≤ w * ec ∧
      boxWeightSum K ≤ w * ec ∧ 2 * K + 1 ≤ w * ec ∧ boxWeightSum K + 2 * K ≤ w * ec ∧
      ec ≤ w * ec ∧ w * (boxWeightSum K + 2 * K) ≤ w * ec ∧
      bitLen (w * ec) ≤ bitLen w + 2 * K ^ 3 := by
  set σ := boxWeightSum K
  set ec := (2 * K + 1) * (σ + 2 * K)
  have hec_le : ec ≤ w * ec := Nat.le_mul_of_pos_left ec hw
  have hσ_def : σ = K ^ 2 * (K - 1) / 2 := boxWeightSum_def K
  have hdiv := Nat.div_add_mod (K ^ 2 * (K - 1)) 2
  have hmod := Nat.mod_lt (K ^ 2 * (K - 1)) (by decide : 0 < 2)
  have hK2t_le : K ^ 2 * (K - 1) ≤ ec := by
    have h2σ : K ^ 2 * (K - 1) ≤ 2 * σ + 1 := by rw [hσ_def]; omega
    exact h2σ.trans (by dsimp [ec]; nlinarith)
  have hK2_le : K ^ 2 ≤ K ^ 2 * (K - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsum_le : σ + 2 * K ≤ ec := Nat.le_mul_of_pos_left _ (by omega)
  have h2K1_le : 2 * K + 1 ≤ ec := Nat.le_mul_of_pos_right _ (by omega)
  have hec_20 : ec ≤ 20 * K ^ 4 := by
    dsimp [ec]
    rw [hσ_def]
    have hK3 : K ^ 2 * (K - 1) ≤ K ^ 3 := by
      calc K ^ 2 * (K - 1) ≤ K ^ 2 * K := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = K ^ 3 := by ring
    have hσ_le : K ^ 2 * (K - 1) / 2 ≤ K ^ 3 := (Nat.div_le_self _ _).trans hK3
    have h34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hK4 : K * K ^ 3 = K ^ 4 := by ring
    have h24 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hbl : bitLen (w * ec) ≤ bitLen w + 2 * K ^ 3 :=
    (bitLen_mul_le w ec).trans (Nat.add_le_add_left
      ((bitLen_le_bitLen hec_20).trans (bitLen_twenty_K_pow_four_le hK)) _)
  exact ⟨(Nat.le_add_left _ _).trans (hsum_le.trans hec_le),
    hK2_le.trans (hK2t_le.trans hec_le),
    hK2t_le.trans hec_le,
    (Nat.le_add_right _ _).trans (hsum_le.trans hec_le),
    h2K1_le.trans hec_le,
    hsum_le.trans hec_le,
    hec_le,
    Nat.mul_le_mul_left w hsum_le,
    hbl⟩

/-- Smaller-`e` combined-weight parameter prefix (`8` operations) on `(K, w, t)`, computing
`C = 2 * K` in register `3`, `σ` in register `6`, `C_+ = 2 * K + 1` in register `7`, and
`e_C = w * (2 * K + 1) * (σ + 2 * K)` in register `10`. -/
def hwCParamProg : ArithSLP 3 8 :=
  ArithSLP.nil
    |>.step .mul (.const 2) (.reg 0) |>.step .mul (.reg 0) (.reg 0)
    |>.step .mul (.reg 4) (.reg 2) |>.step .div (.reg 5) (.const 2)
    |>.step .add (.reg 3) (.const 1) |>.step .add (.reg 6) (.reg 3)
    |>.step .mul (.reg 7) (.reg 8) |>.step .mul (.reg 1) (.reg 9)

/-- For `3 ≤ K` and `1 ≤ w`, `hwCParamProg` on `![K, w, K - 1]` computes `2 * K` (`3`),
`boxWeightSum K` (`6`), `2 * K + 1` (`7`), and `w * (2 * K + 1) * (boxWeightSum K + 2 * K)` (`10`),
satisfies `SafeDiv` and `ExactSub`, and has `bitLen (maxStepVal) ≤ bitLen w + 2 * K ^ 3`. -/
theorem hwCParamProg_spec {K w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w) :
    hwCParamProg.run ![K, w, K - 1] ⟨3, by decide⟩ = 2 * K ∧
      hwCParamProg.run ![K, w, K - 1] ⟨6, by decide⟩ = boxWeightSum K ∧
      hwCParamProg.run ![K, w, K - 1] ⟨7, by decide⟩ = 2 * K + 1 ∧
      hwCParamProg.run ![K, w, K - 1] ⟨10, by decide⟩ =
        w * (2 * K + 1) * (boxWeightSum K + 2 * K) ∧
      hwCParamProg.SafeDiv ![K, w, K - 1] ∧
      hwCParamProg.ExactSub ![K, w, K - 1] ∧
      bitLen (hwCParamProg.maxStepVal ![K, w, K - 1]) ≤ bitLen w + 2 * K ^ 3 := by
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, -, hbl⟩ := param_steps_le_ec hK hw
  set inp : Fin 3 → ℕ := ![K, w, K - 1]
  have ⟨hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10⟩ :
      hwCParamProg.run inp ⟨3, by decide⟩ = 2 * K ∧
        hwCParamProg.run inp ⟨4, by decide⟩ = K ^ 2 ∧
        hwCParamProg.run inp ⟨5, by decide⟩ = K ^ 2 * (K - 1) ∧
        hwCParamProg.run inp ⟨6, by decide⟩ = boxWeightSum K ∧
        hwCParamProg.run inp ⟨7, by decide⟩ = 2 * K + 1 ∧
        hwCParamProg.run inp ⟨8, by decide⟩ = boxWeightSum K + 2 * K ∧
        hwCParamProg.run inp ⟨9, by decide⟩ = (2 * K + 1) * (boxWeightSum K + 2 * K) ∧
        hwCParamProg.run inp ⟨10, by decide⟩ = w * ((2 * K + 1) * (boxWeightSum K + 2 * K)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [inp, hwCParamProg, ArithSLP.run_snoc_apply, ← sq, ← boxWeightSum_def]
  have hmax : hwCParamProg.maxStepVal inp ≤ w * ((2 * K + 1) * (boxWeightSum K + 2 * K)) := by
    rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
    · rw [hr3]; exact hb0
    · rw [hr4]; exact hb1
    · rw [hr5]; exact hb2
    · rw [hr6]; exact hb3
    · rw [hr7]; exact hb4
    · rw [hr8]; exact hb5
    · rw [hr9]; exact hb6
    · rw [hr10]
  exact ⟨hr3, hr6, hr7, hr10.trans (mul_assoc _ _ _).symm,
    by simp [hwCParamProg], by simp [hwCParamProg], (bitLen_le_bitLen hmax).trans hbl⟩

/-- Smaller-`e` combined-weight parameter prefix (`7` operations) with precomputed `C = 2 * K` on
`(K, w, t, C)`, computing `σ` in register `6`, `C_+ = C + 1` in register `7`, and `e_C` in register
`10`. -/
def hwCParamGivenCProg : ArithSLP 4 7 :=
  ArithSLP.nil
    |>.step .mul (.reg 0) (.reg 0) |>.step .mul (.reg 4) (.reg 2)
    |>.step .div (.reg 5) (.const 2) |>.step .add (.reg 3) (.const 1)
    |>.step .add (.reg 6) (.reg 3) |>.step .mul (.reg 7) (.reg 8)
    |>.step .mul (.reg 1) (.reg 9)

/-- For `3 ≤ K` and `1 ≤ w`, `hwCParamGivenCProg` on `![K, w, K - 1, 2 * K]` computes
`boxWeightSum K` (`6`), `2 * K + 1` (`7`), and `w * (2 * K + 1) * (boxWeightSum K + 2 * K)` (`10`),
satisfies `SafeDiv` and `ExactSub`, and has `bitLen (maxStepVal) ≤ bitLen w + 2 * K ^ 3`. -/
theorem hwCParamGivenCProg_spec {K w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w) :
    hwCParamGivenCProg.run ![K, w, K - 1, 2 * K] ⟨6, by decide⟩ = boxWeightSum K ∧
      hwCParamGivenCProg.run ![K, w, K - 1, 2 * K] ⟨7, by decide⟩ = 2 * K + 1 ∧
      hwCParamGivenCProg.run ![K, w, K - 1, 2 * K] ⟨10, by decide⟩ =
        w * (2 * K + 1) * (boxWeightSum K + 2 * K) ∧
      hwCParamGivenCProg.SafeDiv ![K, w, K - 1, 2 * K] ∧
      hwCParamGivenCProg.ExactSub ![K, w, K - 1, 2 * K] ∧
      bitLen (hwCParamGivenCProg.maxStepVal ![K, w, K - 1, 2 * K]) ≤ bitLen w + 2 * K ^ 3 := by
  obtain ⟨-, hb1, hb2, hb3, hb4, hb5, hb6, -, hbl⟩ := param_steps_le_ec hK hw
  set inp : Fin 4 → ℕ := ![K, w, K - 1, 2 * K]
  have ⟨hr4, hr5, hr6, hr7, hr8, hr9, hr10⟩ :
      hwCParamGivenCProg.run inp ⟨4, by decide⟩ = K ^ 2 ∧
        hwCParamGivenCProg.run inp ⟨5, by decide⟩ = K ^ 2 * (K - 1) ∧
        hwCParamGivenCProg.run inp ⟨6, by decide⟩ = boxWeightSum K ∧
        hwCParamGivenCProg.run inp ⟨7, by decide⟩ = 2 * K + 1 ∧
        hwCParamGivenCProg.run inp ⟨8, by decide⟩ = boxWeightSum K + 2 * K ∧
        hwCParamGivenCProg.run inp ⟨9, by decide⟩ = (2 * K + 1) * (boxWeightSum K + 2 * K) ∧
        hwCParamGivenCProg.run inp ⟨10, by decide⟩ =
          w * ((2 * K + 1) * (boxWeightSum K + 2 * K)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [inp, hwCParamGivenCProg, ArithSLP.run_snoc_apply, ← sq, ← boxWeightSum_def]
  have hmax : hwCParamGivenCProg.maxStepVal inp ≤
      w * ((2 * K + 1) * (boxWeightSum K + 2 * K)) := by
    rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
    · rw [hr4]; exact hb1
    · rw [hr5]; exact hb2
    · rw [hr6]; exact hb3
    · rw [hr7]; exact hb4
    · rw [hr8]; exact hb5
    · rw [hr9]; exact hb6
    · rw [hr10]
  exact ⟨hr6, hr7, hr10.trans (mul_assoc _ _ _).symm,
    by simp [hwCParamGivenCProg], by simp [hwCParamGivenCProg], (bitLen_le_bitLen hmax).trans hbl⟩

/-- Smaller-`e` single- and paired-weight parameter prefix (`6` operations) on `(K, w, t)`,
computing `h = 2 * K` in register `3`, `σ` in register `6`, and `e_O = w * (σ + 2 * K)` in register
`8`. -/
def hwOParamProg : ArithSLP 3 6 :=
  ArithSLP.nil
    |>.step .mul (.const 2) (.reg 0) |>.step .mul (.reg 0) (.reg 0)
    |>.step .mul (.reg 4) (.reg 2) |>.step .div (.reg 5) (.const 2)
    |>.step .add (.reg 6) (.reg 3) |>.step .mul (.reg 1) (.reg 7)

/-- For `3 ≤ K` and `1 ≤ w`, `hwOParamProg` on `![K, w, K - 1]` computes `2 * K` (`3`),
`boxWeightSum K` (`6`), and `w * (boxWeightSum K + 2 * K)` (`8`), satisfies `SafeDiv` and
`ExactSub`, and has `bitLen (maxStepVal) ≤ bitLen w + 2 * K ^ 3`. -/
theorem hwOParamProg_spec {K w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w) :
    hwOParamProg.run ![K, w, K - 1] ⟨3, by decide⟩ = 2 * K ∧
      hwOParamProg.run ![K, w, K - 1] ⟨6, by decide⟩ = boxWeightSum K ∧
      hwOParamProg.run ![K, w, K - 1] ⟨8, by decide⟩ = w * (boxWeightSum K + 2 * K) ∧
      hwOParamProg.SafeDiv ![K, w, K - 1] ∧
      hwOParamProg.ExactSub ![K, w, K - 1] ∧
      bitLen (hwOParamProg.maxStepVal ![K, w, K - 1]) ≤ bitLen w + 2 * K ^ 3 := by
  obtain ⟨hb0, hb1, hb2, hb3, -, hb5, -, hb7, hbl⟩ := param_steps_le_ec hK hw
  set inp : Fin 3 → ℕ := ![K, w, K - 1]
  have ⟨hr3, hr4, hr5, hr6, hr7, hr8⟩ :
      hwOParamProg.run inp ⟨3, by decide⟩ = 2 * K ∧
        hwOParamProg.run inp ⟨4, by decide⟩ = K ^ 2 ∧
        hwOParamProg.run inp ⟨5, by decide⟩ = K ^ 2 * (K - 1) ∧
        hwOParamProg.run inp ⟨6, by decide⟩ = boxWeightSum K ∧
        hwOParamProg.run inp ⟨7, by decide⟩ = boxWeightSum K + 2 * K ∧
        hwOParamProg.run inp ⟨8, by decide⟩ = w * (boxWeightSum K + 2 * K) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [inp, hwOParamProg, ArithSLP.run_snoc_apply, ← sq, ← boxWeightSum_def]
  have hmax : hwOParamProg.maxStepVal inp ≤ w * ((2 * K + 1) * (boxWeightSum K + 2 * K)) := by
    rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
    · rw [hr3]; exact hb0
    · rw [hr4]; exact hb1
    · rw [hr5]; exact hb2
    · rw [hr6]; exact hb3
    · rw [hr7]; exact hb5
    · rw [hr8]; exact hb7
  exact ⟨hr3, hr6, hr8,
    by simp [hwOParamProg], by simp [hwOParamProg], (bitLen_le_bitLen hmax).trans hbl⟩

/-- Smaller-`e` single-weight parameter prefix (`5` operations) with precomputed `h = 2 * K` on
`(K, w, t, h)`, computing `σ` in register `6` and `e_O = w * (σ + h)` in register `8`. -/
def hwOParamGivenHProg : ArithSLP 4 5 :=
  ArithSLP.nil
    |>.step .mul (.reg 0) (.reg 0) |>.step .mul (.reg 4) (.reg 2)
    |>.step .div (.reg 5) (.const 2) |>.step .add (.reg 6) (.reg 3)
    |>.step .mul (.reg 1) (.reg 7)

/-- For `3 ≤ K` and `1 ≤ w`, `hwOParamGivenHProg` on `![K, w, K - 1, 2 * K]` computes
`boxWeightSum K` (`6`) and `w * (boxWeightSum K + 2 * K)` (`8`), satisfies `SafeDiv` and `ExactSub`,
and has `bitLen (maxStepVal) ≤ bitLen w + 2 * K ^ 3`. -/
theorem hwOParamGivenHProg_spec {K w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w) :
    hwOParamGivenHProg.run ![K, w, K - 1, 2 * K] ⟨6, by decide⟩ = boxWeightSum K ∧
      hwOParamGivenHProg.run ![K, w, K - 1, 2 * K] ⟨8, by decide⟩ =
        w * (boxWeightSum K + 2 * K) ∧
      hwOParamGivenHProg.SafeDiv ![K, w, K - 1, 2 * K] ∧
      hwOParamGivenHProg.ExactSub ![K, w, K - 1, 2 * K] ∧
      bitLen (hwOParamGivenHProg.maxStepVal ![K, w, K - 1, 2 * K]) ≤ bitLen w + 2 * K ^ 3 := by
  obtain ⟨-, hb1, hb2, hb3, -, hb5, -, hb7, hbl⟩ := param_steps_le_ec hK hw
  set inp : Fin 4 → ℕ := ![K, w, K - 1, 2 * K]
  have ⟨hr4, hr5, hr6, hr7, hr8⟩ :
      hwOParamGivenHProg.run inp ⟨4, by decide⟩ = K ^ 2 ∧
        hwOParamGivenHProg.run inp ⟨5, by decide⟩ = K ^ 2 * (K - 1) ∧
        hwOParamGivenHProg.run inp ⟨6, by decide⟩ = boxWeightSum K ∧
        hwOParamGivenHProg.run inp ⟨7, by decide⟩ = boxWeightSum K + 2 * K ∧
        hwOParamGivenHProg.run inp ⟨8, by decide⟩ = w * (boxWeightSum K + 2 * K) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [inp, hwOParamGivenHProg, ArithSLP.run_snoc_apply, ← sq, ← boxWeightSum_def]
  have hmax : hwOParamGivenHProg.maxStepVal inp ≤
      w * ((2 * K + 1) * (boxWeightSum K + 2 * K)) := by
    rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
    · rw [hr4]; exact hb1
    · rw [hr5]; exact hb2
    · rw [hr6]; exact hb3
    · rw [hr7]; exact hb5
    · rw [hr8]; exact hb7
  exact ⟨hr6, hr8,
    by simp [hwOParamGivenHProg], by simp [hwOParamGivenHProg], (bitLen_le_bitLen hmax).trans hbl⟩

end Papers.arxiv_2609_28649.SLP
