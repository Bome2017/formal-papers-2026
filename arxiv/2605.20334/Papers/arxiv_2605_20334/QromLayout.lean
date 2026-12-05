module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Matthew Pocrnic, "Halving
   the cost of QROM", arXiv:2605.20334, https://arxiv.org/abs/2605.20334. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20334.UnaryIteration
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log

/-!
# QROM Register Layout, Primitive Gadgets, and Exact Toffoli Counts

This module defines the flat qubit-register layout `QromLayout`, multi-target Clifford/Toffoli
gadgets (`cnotList`, `toffoliList`, `tempAndFanout`), the sequential bit-packet QROM circuit
`bitPacketQromCircuit` of `arXiv:2605.20334`, and its exact Toffoli gate count matching
Equation (A1) (`eq:non_2_cost`).

## Main definitions

- `Papers.arxiv_2605_20334.QromLayout`: wire layout allocating `⌈log₂ N⌉` address qubits,
  `b` clean output qubits, `μ * (λ - 1)` dirty ancillas, `max ⌈log₂(N/λ)⌉ (log₂ λ)` clean
  ancillas, and an optional external control qubit.
- `Papers.arxiv_2605_20334.qromToffoliFormula`: Equation (A1) (`eq:non_2_cost`) evaluated in `ℤ`.
- `Papers.arxiv_2605_20334.bitPacketQromCircuit`: sequential bit-packet QROM circuit.

## Main results

- `Papers.arxiv_2605_20334.quotientBits_add_eq_clog`,
  `Papers.arxiv_2605_20334.cleanAncillaCount_eq_real`: exact address-split and clean-ancilla
  logarithm identities.
- `Papers.arxiv_2605_20334.toffoliCount_bitPacketQromCircuit_le_formula`,
  `Papers.arxiv_2605_20334.toffoliCount_controlled_bitPacketQromCircuit_eq`: exact Toffoli
  cost bounds matching Theorem 1 (`eq:non_2_cost`).
-/

public section

namespace Papers.arxiv_2605_20334

open Cslib.Quantum

/-! ### Arithmetic helpers for ceiling division and binary logarithms -/

/-- Ceiling quotient `⌈a / d⌉` for natural numbers (`0` when `d = 0`). -/
@[expose] def ceilDiv (a d : ℕ) : ℕ :=
  if d = 0 then 0 else (a + d - 1) / d

/-- Number of quotient blocks `⌈N / 2 ^ k_r⌉`. -/
@[expose] def numBlocks (N k_r : ℕ) : ℕ := ceilDiv N (2 ^ k_r)

/-- Number of quotient address qubits `⌈log₂(N / 2 ^ k_r)⌉ = ⌈log₂ ⌈N / 2 ^ k_r⌉⌉`. -/
@[expose] def quotientBits (N k_r : ℕ) : ℕ := Nat.clog 2 (numBlocks N k_r)

/-- Number of clean ancilla qubits `max ⌈log₂(N / λ)⌉ (log₂ λ)` of Theorem 1. -/
@[expose] def cleanAncillaCount (N k_r : ℕ) : ℕ := max (quotientBits N k_r) k_r

/-- Number of dirty ancilla qubits `μ * (λ - 1)` of Theorem 1. -/
@[expose] def dirtyAncillaCount (μ k_r : ℕ) : ℕ := μ * (2 ^ k_r - 1)

/-- The Toffoli gate cost expression of Equation (A1) (`eq:non_2_cost`) of `arXiv:2605.20334`,
evaluated in `ℤ` to avoid natural-number truncated subtraction. -/
@[expose] def qromToffoliFormula (N b μ lam : ℕ) : ℤ :=
  ((ceilDiv b μ + 1 : ℕ) : ℤ) * ((ceilDiv N lam : ℤ) + (lam : ℤ) - 3) +
    ((lam : ℤ) - 1) * ((μ : ℤ) * ((b / μ + 1 : ℕ) : ℤ) + (b % μ : ℤ))

/-- Algebraic simplification of the second factor of Equation (A1):
`μ * (⌊b / μ⌋ + 1) + (b mod μ) = b + μ`. -/
theorem mul_div_succ_add_mod (b μ : ℕ) : μ * (b / μ + 1) + b % μ = b + μ := by
  have h := Nat.div_add_mod b μ
  linarith

/-- When `1 < 2 ^ k_r < N`, the ceiling quotient `⌈N / 2 ^ k_r⌉` is at least `2`. -/
theorem two_le_numBlocks {N k_r : ℕ} (hN : 2 ^ k_r < N) : 2 ≤ numBlocks N k_r := by
  have hpos : 0 < 2 ^ k_r := by positivity
  unfold numBlocks ceilDiv
  rw [ite_eq_right (Nat.ne_of_gt hpos)]
  rw [Nat.le_div_iff_mul_le hpos]
  omega

/-- Every valid index `x < N` has quotient `x / 2 ^ k_r < ⌈N / 2 ^ k_r⌉`. -/
theorem div_lt_numBlocks {N k_r x : ℕ} (hx : x < N) : x / 2 ^ k_r < numBlocks N k_r := by
  have hpos : 0 < 2 ^ k_r := by positivity
  unfold numBlocks ceilDiv
  rw [ite_eq_right (Nat.ne_of_gt hpos)]
  rw [Nat.div_lt_iff_lt_mul hpos]
  have h := Nat.div_add_mod (N + 2 ^ k_r - 1) (2 ^ k_r)
  have hmod : (N + 2 ^ k_r - 1) % 2 ^ k_r < 2 ^ k_r := Nat.mod_lt _ hpos
  have hmul : N ≤ ((N + 2 ^ k_r - 1) / 2 ^ k_r) * 2 ^ k_r := by
    rw [mul_comm]; omega
  omega

/-- `⌈N / 2 ^ k_r⌉ ≤ 2 ^ quotientBits N k_r`. -/
theorem numBlocks_le_two_pow_quotientBits (N k_r : ℕ) :
    numBlocks N k_r ≤ 2 ^ quotientBits N k_r :=
  Nat.le_pow_clog (by omega) _

/-- Address register split: `⌈log₂(N / 2 ^ k_r)⌉ + k_r = ⌈log₂ N⌉` for all `2 ^ k_r < N`. -/
theorem quotientBits_add_eq_clog {N k_r : ℕ} (hN : 2 ^ k_r < N) :
    quotientBits N k_r + k_r = Nat.clog 2 N := by
  have hpos : 0 < 2 ^ k_r := by positivity
  apply le_antisymm
  · have hle : numBlocks N k_r ≤ 2 ^ (Nat.clog 2 N - k_r) := by
      have hclog : k_r < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (b := 2) (by omega)).mpr hN
      have hpow : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by omega) N
      have hsplit : 2 ^ Nat.clog 2 N = 2 ^ (Nat.clog 2 N - k_r) * 2 ^ k_r := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      unfold numBlocks ceilDiv
      rw [ite_eq_right (Nat.ne_of_gt hpos), Nat.div_le_iff_le_mul_add_pred hpos,
        mul_comm (2 ^ k_r)]
      omega
    have h1 : quotientBits N k_r ≤ Nat.clog 2 N - k_r := Nat.clog_le_of_le_pow hle
    have hclog : k_r < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (b := 2) (by omega)).mpr hN
    omega
  · refine Nat.clog_le_of_le_pow ?_
    rw [pow_add]
    have h1 : numBlocks N k_r ≤ 2 ^ quotientBits N k_r := numBlocks_le_two_pow_quotientBits N k_r
    have h2 : N ≤ numBlocks N k_r * 2 ^ k_r := by
      unfold numBlocks ceilDiv
      rw [ite_eq_right (Nat.ne_of_gt hpos)]
      have h := Nat.div_add_mod (N + 2 ^ k_r - 1) (2 ^ k_r)
      have hmod : (N + 2 ^ k_r - 1) % 2 ^ k_r < 2 ^ k_r := Nat.mod_lt _ hpos
      rw [mul_comm]; omega
    exact le_trans h2 (Nat.mul_le_mul_right _ h1)

/-- Link between `quotientBits N k_r` and the real ceiling `⌈log₂(N / 2 ^ k_r)⌉₊`. -/
theorem quotientBits_eq_natCeil_logb {N k_r : ℕ} (hN : 2 ^ k_r < N) :
    quotientBits N k_r = ⌈Real.logb 2 ((N : ℝ) / (2 ^ k_r : ℝ))⌉₊ := by
  have hpos : (0 : ℝ) < (2 ^ k_r : ℝ) := by positivity
  have hdiv_gt1 : (1 : ℝ) < (N : ℝ) / (2 ^ k_r : ℝ) := by
    rw [one_lt_div hpos]
    exact_mod_cast hN
  have hlog_pos : 0 < Real.logb 2 ((N : ℝ) / (2 ^ k_r : ℝ)) :=
    Real.logb_pos (by norm_num) hdiv_gt1
  have hiff : ∀ m : ℕ, ⌈Real.logb 2 ((N : ℝ) / (2 ^ k_r : ℝ))⌉₊ ≤ m ↔ N ≤ 2 ^ m * 2 ^ k_r := by
    intro m
    rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) (by linarith),
      div_le_iff₀ hpos, Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  have hiff2 : ∀ m : ℕ, quotientBits N k_r ≤ m ↔ N ≤ 2 ^ m * 2 ^ k_r := by
    intro m
    rw [quotientBits, Nat.clog_le_iff_le_pow (by omega)]
    unfold numBlocks ceilDiv
    have hposN : 0 < 2 ^ k_r := by positivity
    rw [ite_eq_right (Nat.ne_of_gt hposN)]
    constructor
    · intro h
      have hdiv := Nat.div_add_mod (N + 2 ^ k_r - 1) (2 ^ k_r)
      have hmod := Nat.mod_lt (N + 2 ^ k_r - 1) hposN
      have hmul : N ≤ ((N + 2 ^ k_r - 1) / 2 ^ k_r) * 2 ^ k_r := by rw [mul_comm]; omega
      exact le_trans hmul (Nat.mul_le_mul_right _ h)
    · intro h
      rw [Nat.div_le_iff_le_mul_add_pred hposN, mul_comm (2 ^ k_r)]
      omega
  apply le_antisymm
  · exact (hiff2 _).mpr ((hiff _).mp (le_refl _))
  · exact (hiff _).mpr ((hiff2 _).mp (le_refl _))

/-- Exact real-logarithm characterization of `cleanAncillaCount N k_r`:
`max ⌈log₂(N / λ)⌉₊ (log₂ λ)` for `λ = 2 ^ k_r < N`. -/
theorem cleanAncillaCount_eq_real {N k_r : ℕ} (hN : 2 ^ k_r < N) :
    (cleanAncillaCount N k_r : ℝ) =
      max (⌈Real.logb 2 ((N : ℝ) / ((2 ^ k_r : ℕ) : ℝ))⌉₊ : ℝ)
        (Real.logb 2 ((2 ^ k_r : ℕ) : ℝ)) := by
  have h1 : quotientBits N k_r = ⌈Real.logb 2 ((N : ℝ) / ((2 ^ k_r : ℕ) : ℝ))⌉₊ := by
    simpa [Nat.cast_pow] using quotientBits_eq_natCeil_logb hN
  have h2 : Real.logb 2 ((2 ^ k_r : ℕ) : ℝ) = (k_r : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [cleanAncillaCount, Nat.cast_max, h1, h2]

/-! ### Primitive multi-target Clifford and Toffoli gadgets -/

/-- Apply CNOT from control `c` to every target wire in `targets` (ignoring `c` if present,
though callers supply `c ∉ targets`). Uses `0` Toffolis. -/
def cnotList {n : ℕ} (c : Fin n) (targets : List (Fin n)) : AdaptiveCircuit n :=
  targets.flatMap fun t ↦ if h : c ≠ t then [.cnot c t h] else []

@[simp] theorem toffoliCount_cnotList {n : ℕ} (c : Fin n) (targets : List (Fin n)) :
    toffoliCount (cnotList c targets) = 0 := by
  unfold cnotList
  rw [toffoliCount_flatMap]
  have h0 : (targets.map fun t ↦ toffoliCount (if h : c ≠ t then [.cnot c t h] else [])) =
      List.replicate targets.length 0 := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.getElem_map, List.getElem_replicate]
    split_ifs <;> simp
  rw [h0, List.sum_replicate, smul_zero]

/-- Realization of `cnotList c targets` when `targets` is duplicate-free and does not contain `c`:
flips every wire `t ∈ targets` iff `x c = true`. -/
theorem realizesOn_cnotList {n : ℕ} (c : Fin n) (targets : List (Fin n))
    (hc : c ∉ targets) (hnd : targets.Nodup) (P : (Fin n → Bool) → Prop) :
    RealizesOn (cnotList c targets) P (fun _ ↦ 1)
      (fun x i ↦ if i ∈ targets then x i ^^ x c else x i) := by
  induction targets generalizing P with
  | nil =>
    refine (realizesOn_nil P).congr (fun _ _ ↦ rfl) (fun x _ ↦ by funext i; simp)
  | cons t ts ih =>
    have hct : c ≠ t := fun h ↦ hc (h ▸ List.mem_cons_self ..)
    have hcts : c ∉ ts := fun h ↦ hc (List.mem_cons_of_mem _ h)
    have ht_ts : t ∉ ts := (List.nodup_cons.mp hnd).1
    have hnd_ts : ts.Nodup := (List.nodup_cons.mp hnd).2
    have hdef : cnotList c (t :: ts) = [.cnot c t hct] ++ cnotList c ts := by
      simp [cnotList, hct]
    rw [hdef]
    have h1 := realizesOn_cnot c t hct P
    have h2 := ih hcts hnd_ts (fun _ ↦ True)
    refine (h1.append h2 (fun _ _ ↦ trivial)).congr (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
    funext i
    simp only [Function.comp_apply, Function.update_apply, hct, ite_false]
    by_cases hit : i = t
    · subst hit
      simp [ht_ts]
    · by_cases hits : i ∈ ts <;> simp [hit, hits]

/-- Apply Toffoli gates controlled on `(c, d)` to target `o` for each `(d, o)` in `pairs`.
Uses `pairs.length` Toffolis when all triples `(c, d, o)` are pairwise distinct. -/
def toffoliList {n : ℕ} (c : Fin n) (pairs : List (Fin n × Fin n)) : AdaptiveCircuit n :=
  pairs.flatMap fun p ↦
    if h : c ≠ p.1 ∧ c ≠ p.2 ∧ p.1 ≠ p.2 then [.toffoli c p.1 p.2 h.1 h.2.1 h.2.2] else []

/-- Exact Toffoli count of `toffoliList` when every triple `(c, d, o)` is pairwise distinct. -/
theorem toffoliCount_toffoliList {n : ℕ} (c : Fin n) (pairs : List (Fin n × Fin n))
    (hvalid : ∀ p ∈ pairs, c ≠ p.1 ∧ c ≠ p.2 ∧ p.1 ≠ p.2) :
    toffoliCount (toffoliList c pairs) = pairs.length := by
  unfold toffoliList
  rw [toffoliCount_flatMap]
  have h1 : (pairs.map fun p ↦
      toffoliCount (if h : c ≠ p.1 ∧ c ≠ p.2 ∧ p.1 ≠ p.2 then
        [.toffoli c p.1 p.2 h.1 h.2.1 h.2.2] else [])) =
      List.replicate pairs.length 1 := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map] at hi
    simp only [List.getElem_map, List.getElem_replicate]
    have hp := hvalid pairs[i] (List.getElem_mem hi)
    simp [hp]
  rw [h1, List.sum_replicate, smul_eq_mul, mul_one]

/-- Realization of `toffoliList c pairs` when targets are pairwise distinct and disjoint from `c`
and from all source wires `d`. -/
theorem realizesOn_toffoliList {n : ℕ} (c : Fin n) (pairs : List (Fin n × Fin n))
    (hvalid : ∀ p ∈ pairs, c ≠ p.1 ∧ c ≠ p.2 ∧ p.1 ≠ p.2)
    (hnd : (pairs.map Prod.snd).Nodup)
    (hdisj : ∀ p ∈ pairs, ∀ q ∈ pairs, p.2 ≠ q.1)
    (P : (Fin n → Bool) → Prop) :
    RealizesOn (toffoliList c pairs) P (fun _ ↦ 1)
      (fun x i ↦
        match pairs.find? (fun p ↦ decide (p.2 = i)) with
        | some p => x i ^^ (x c && x p.1)
        | none => x i) := by
  induction pairs generalizing P with
  | nil =>
    refine (realizesOn_nil P).congr (fun _ _ ↦ rfl) (fun x _ ↦ by funext i; simp)
  | cons p ps ih =>
    have hp := hvalid p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, c ≠ q.1 ∧ c ≠ q.2 ∧ q.1 ≠ q.2 :=
      fun q hq ↦ hvalid q (List.mem_cons_of_mem _ hq)
    have hnd_ps : (ps.map Prod.snd).Nodup := (List.nodup_cons.mp hnd).2
    have hp2_not_ps : p.2 ∉ ps.map Prod.snd := (List.nodup_cons.mp hnd).1
    have hdisj_ps : ∀ q₁ ∈ ps, ∀ q₂ ∈ ps, q₁.2 ≠ q₂.1 :=
      fun q₁ h₁ q₂ h₂ ↦ hdisj q₁ (List.mem_cons_of_mem _ h₁) q₂ (List.mem_cons_of_mem _ h₂)
    have hdef : toffoliList c (p :: ps) =
        [.toffoli c p.1 p.2 hp.1 hp.2.1 hp.2.2] ++ toffoliList c ps := by
      simp [toffoliList, hp]
    rw [hdef]
    have h1 := realizesOn_toffoli c p.1 p.2 hp.1 hp.2.1 hp.2.2 P
    have h2 := ih hps hnd_ps hdisj_ps (fun _ ↦ True)
    refine (h1.append h2 (fun _ _ ↦ trivial)).congr (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
    funext i
    simp only [Function.comp_apply, List.find?_cons]
    by_cases hip : p.2 = i
    · subst hip
      have hnone : ps.find? (fun q ↦ decide (q.2 = p.2)) = none := by
        rw [List.find?_eq_none]
        intro q hq hdec
        exact hp2_not_ps (List.mem_map.mpr ⟨q, hq, of_decide_eq_true hdec⟩)
      simp [hnone]
    · simp only [decide_eq_false hip]
      cases hf : ps.find? (fun q ↦ decide (q.2 = i)) with
      | none =>
        simp [Function.update_of_ne (Ne.symm hip)]
      | some q =>
        have hq_mem : q ∈ ps := List.mem_of_find?_eq_some hf
        have hq1_ne : q.1 ≠ p.2 := (hdisj p (List.mem_cons_self ..) q
          (List.mem_cons_of_mem _ hq_mem)).symm
        simp [Function.update_of_ne (Ne.symm hip), Function.update_of_ne hp.2.1,
          Function.update_of_ne hq1_ne]

/-- Temp-AND fan-out gadget used in `Restore` (Appendix B, Fig. 4):
computes `tmp = c ∧ d` (1 Toffoli), applies CNOT from `tmp` to every wire in `targets`
(0 Toffolis), and uncomputes `tmp` via Gidney measurement-based uncomputation (0 Toffolis). -/
def tempAndFanout {n : ℕ} (c d tmp : Fin n) (targets : List (Fin n))
    (hcd : c ≠ d) (hct : c ≠ tmp) (hdt : d ≠ tmp) : AdaptiveCircuit n :=
  computeAnd c true d true tmp hcd hct hdt ++
  cnotList tmp targets ++
  uncomputeAnd c true d true tmp hcd

/-- `tempAndFanout` uses exactly `1` Toffoli gate regardless of how many targets it fans out to. -/
@[simp] theorem toffoliCount_tempAndFanout {n : ℕ} (c d tmp : Fin n) (targets : List (Fin n))
    (hcd : c ≠ d) (hct : c ≠ tmp) (hdt : d ≠ tmp) :
    toffoliCount (tempAndFanout c d tmp targets hcd hct hdt) = 1 := by
  simp [tempAndFanout]

/-- Realization of `tempAndFanout`: when `x tmp = false` and `targets` is duplicate-free and
disjoint from `{c, d, tmp}`, flips every `t ∈ targets` by `x c && x d` and restores `tmp` to
`false`. -/
theorem realizesOn_tempAndFanout {n : ℕ} (c d tmp : Fin n) (targets : List (Fin n))
    (hcd : c ≠ d) (hct : c ≠ tmp) (hdt : d ≠ tmp)
    (hc : c ∉ targets) (hd : d ∉ targets) (ht : tmp ∉ targets) (hnd : targets.Nodup) :
    RealizesOn (tempAndFanout c d tmp targets hcd hct hdt)
      (fun x ↦ x tmp = false) (fun _ ↦ 1)
      (fun x i ↦ if i ∈ targets then x i ^^ (x c && x d) else x i) := by
  unfold tempAndFanout
  have h1 := realizesOn_computeAnd c true d true tmp hcd hct hdt (fun x ↦ x tmp = false)
  have h2 := realizesOn_cnotList tmp targets ht hnd (fun _ ↦ True)
  have h3 := realizesOn_uncomputeAnd c true d true tmp hcd hct hdt
  have h12 := h1.append h2 (fun _ _ ↦ trivial)
  have h123 := h12.append h3 (fun x hx ↦ by
    simp only [Function.comp_apply, ht, hc, hd, ite_false, Function.update_self,
      Function.update_of_ne hct, Function.update_of_ne hdt, hx, Bool.false_xor])
  refine h123.congr (fun _ _ ↦ by simp) (fun x hx ↦ ?_)
  funext i
  simp only [Function.comp_apply, Function.update_apply]
  by_cases hi : i = tmp
  · subst hi; simp [ht, hx]
  · simp only [hi, ite_false]
    by_cases hit : i ∈ targets
    · simp [hit, hx]
    · simp [hit]

/-! ### Register layout for sequential bit-packet QROM -/

/-- Concrete flat-register layout for the sequential bit-packet QROM with parameters
`(N, b, μ, k_r)` (where `λ = 2 ^ k_r`) and optional external control qubit (`hasCtrl`). -/
structure QromLayout (N b μ k_r : ℕ) (hasCtrl : Bool) : Type where

namespace QromLayout

variable {N b μ k_r : ℕ} {hasCtrl : Bool}

/-- Starting index of the quotient address register `|q⟩` (length `quotientBits N k_r`). -/
@[expose] def qStart : ℕ := 0

/-- Starting index of the remainder address register `|r⟩` (length `k_r`). -/
@[expose] def rStart (N k_r : ℕ) : ℕ := quotientBits N k_r

/-- Starting index of the `b`-qubit clean output register. -/
@[expose] def outStart (N k_r : ℕ) : ℕ := quotientBits N k_r + k_r

/-- Starting index of the `μ * (2 ^ k_r - 1)`-qubit dirty ancilla register. -/
@[expose] def dirtyStart (N b k_r : ℕ) : ℕ := quotientBits N k_r + k_r + b

/-- Starting index of the `max (quotientBits N k_r) k_r`-qubit clean ancilla register. -/
@[expose] def ancStart (N b μ k_r : ℕ) : ℕ :=
  quotientBits N k_r + k_r + b + dirtyAncillaCount μ k_r

/-- Total qubits without an external control qubit. -/
@[expose] def baseWidth (N b μ k_r : ℕ) : ℕ := ancStart N b μ k_r + cleanAncillaCount N k_r

/-- Total register width (adding `1` external control qubit iff `hasCtrl = true`). -/
@[expose] def width (N b μ k_r : ℕ) (hasCtrl : Bool) : ℕ :=
  baseWidth N b μ k_r + if hasCtrl then 1 else 0

/-- Wire `i` of the quotient address register `|q⟩`. -/
@[expose] def qWire (N b μ k_r : ℕ) (hasCtrl : Bool) (i : Fin (quotientBits N k_r)) :
    Fin (width N b μ k_r hasCtrl) :=
  ⟨i.val, by unfold width baseWidth ancStart; omega⟩

/-- Wire `i` of the remainder address register `|r⟩`. -/
@[expose] def rWire (N b μ k_r : ℕ) (hasCtrl : Bool) (i : Fin k_r) :
    Fin (width N b μ k_r hasCtrl) :=
  ⟨rStart N k_r + i.val, by unfold width baseWidth ancStart rStart; omega⟩

/-- Wire `t` of the `b`-qubit clean output register. -/
@[expose] def outWire (N b μ k_r : ℕ) (hasCtrl : Bool) (t : Fin b) :
    Fin (width N b μ k_r hasCtrl) :=
  ⟨outStart N k_r + t.val, by unfold width baseWidth ancStart outStart; omega⟩

/-- Dirty ancilla wire `(l, j)` for `1 ≤ l < 2 ^ k_r` and `0 ≤ j < μ`. -/
@[expose] def dirtyWire (N b μ k_r : ℕ) (hasCtrl : Bool) (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l < 2 ^ k_r)
    (j : ℕ) (hj : j < μ) : Fin (width N b μ k_r hasCtrl) :=
  ⟨dirtyStart N b k_r + (l - 1) * μ + j, by
    have hlt : (l - 1) * μ + j < dirtyAncillaCount μ k_r := by
      unfold dirtyAncillaCount
      have h1 : l - 1 + 1 ≤ 2 ^ k_r - 1 := by omega
      have h2 : (l - 1) * μ + μ = (l - 1 + 1) * μ := by ring
      have h3 : (l - 1 + 1) * μ ≤ (2 ^ k_r - 1) * μ := Nat.mul_le_mul_right μ h1
      rw [mul_comm μ (2 ^ k_r - 1)]
      omega
    unfold width baseWidth ancStart dirtyStart
    omega⟩

/-- Clean ancilla wire `i` (`0 ≤ i < max (quotientBits N k_r) k_r`). -/
@[expose] def ancWire (N b μ k_r : ℕ) (hasCtrl : Bool) (i : Fin (cleanAncillaCount N k_r)) :
    Fin (width N b μ k_r hasCtrl) :=
  ⟨ancStart N b μ k_r + i.val, by unfold width baseWidth; omega⟩

/-- External control wire when `hasCtrl = true`. -/
@[expose] def ctrlWire (N b μ k_r : ℕ) : Fin (width N b μ k_r true) :=
  ⟨baseWidth N b μ k_r, by unfold width; simp⟩

/-- List of quotient address wires `|q⟩` (MSB-first). -/
@[expose] def qAddr (N b μ k_r : ℕ) (hasCtrl : Bool) : List (Fin (width N b μ k_r hasCtrl)) :=
  List.ofFn (qWire N b μ k_r hasCtrl)

/-- List of remainder address wires `|r⟩` (MSB-first). -/
@[expose] def rAddr (N b μ k_r : ℕ) (hasCtrl : Bool) : List (Fin (width N b μ k_r hasCtrl)) :=
  List.ofFn (rWire N b μ k_r hasCtrl)

/-- Full address register `|x⟩ = |q⟩|r⟩` of length `quotientBits N k_r + k_r = ⌈log₂ N⌉`. -/
@[expose] def fullAddr (N b μ k_r : ℕ) (hasCtrl : Bool) : List (Fin (width N b μ k_r hasCtrl)) :=
  qAddr N b μ k_r hasCtrl ++ rAddr N b μ k_r hasCtrl

/-- List of all `max (quotientBits N k_r) k_r` clean ancilla wires. -/
@[expose] def cleanAncs (N b μ k_r : ℕ) (hasCtrl : Bool) : List (Fin (width N b μ k_r hasCtrl)) :=
  List.ofFn (ancWire N b μ k_r hasCtrl)

/-- Reserved wire set for `\textsc{Sel}` (address quotient, all clean ancillas, and external
control if present). -/
@[expose] def selReserved (N b μ k_r : ℕ) (hasCtrl : Bool) :
    Finset (Fin (width N b μ k_r hasCtrl)) :=
  Finset.univ.filter fun w ↦
    w.val < quotientBits N k_r ∨ ancStart N b μ k_r ≤ w.val

/-- Reserved wire set for `\textsc{Copy}` and `\textsc{Restore}` unary iteration over `|r⟩`
(remainder address wires and the first `k_r - 1` clean ancillas, leaving ancilla `k_r - 1`
free for the `Restore` temp-AND). -/
@[expose] def copyReserved (N b μ k_r : ℕ) (hasCtrl : Bool) :
    Finset (Fin (width N b μ k_r hasCtrl)) :=
  Finset.univ.filter fun w ↦
    (rStart N k_r ≤ w.val ∧ w.val < outStart N k_r) ∨
    (ancStart N b μ k_r ≤ w.val ∧ w.val < ancStart N b μ k_r + (k_r - 1))

@[simp] theorem length_qAddr (N b μ k_r : ℕ) (hasCtrl : Bool) :
    (qAddr N b μ k_r hasCtrl).length = quotientBits N k_r := by
  simp [qAddr]

@[simp] theorem length_rAddr (N b μ k_r : ℕ) (hasCtrl : Bool) :
    (rAddr N b μ k_r hasCtrl).length = k_r := by
  simp [rAddr]

@[simp] theorem length_cleanAncs (N b μ k_r : ℕ) (hasCtrl : Bool) :
    (cleanAncs N b μ k_r hasCtrl).length = cleanAncillaCount N k_r := by
  simp [cleanAncs]

theorem mem_qAddr_val {w : Fin (width N b μ k_r hasCtrl)}
    (hw : w ∈ qAddr N b μ k_r hasCtrl) : w.val < quotientBits N k_r := by
  rw [qAddr, List.mem_ofFn] at hw
  obtain ⟨i, rfl⟩ := hw
  exact i.isLt

theorem mem_rAddr_val {w : Fin (width N b μ k_r hasCtrl)}
    (hw : w ∈ rAddr N b μ k_r hasCtrl) :
    rStart N k_r ≤ w.val ∧ w.val < outStart N k_r := by
  rw [rAddr, List.mem_ofFn] at hw
  obtain ⟨i, rfl⟩ := hw
  simp only [rWire, rStart, outStart]
  omega

theorem mem_cleanAncs_val {w : Fin (width N b μ k_r hasCtrl)}
    (hw : w ∈ cleanAncs N b μ k_r hasCtrl) :
    ancStart N b μ k_r ≤ w.val ∧ w.val < baseWidth N b μ k_r := by
  rw [cleanAncs, List.mem_ofFn] at hw
  obtain ⟨i, rfl⟩ := hw
  simp only [ancWire, baseWidth]
  omega

theorem mem_cleanAncs_take_val {m : ℕ} {w : Fin (width N b μ k_r hasCtrl)}
    (hw : w ∈ (cleanAncs N b μ k_r hasCtrl).take m) :
    ancStart N b μ k_r ≤ w.val ∧ w.val < ancStart N b μ k_r + m := by
  rw [List.mem_iff_getElem] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  simp only [List.length_take, length_cleanAncs, lt_min_iff] at hi
  simp only [List.getElem_take, cleanAncs, List.getElem_ofFn, ancWire]
  omega

theorem nodup_qAddr_cleanAncs (N b μ k_r : ℕ) (hasCtrl : Bool) :
    (qAddr N b μ k_r hasCtrl ++ cleanAncs N b μ k_r hasCtrl).Nodup := by
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [qAddr, List.nodup_ofFn]
    intro i j hij
    exact Fin.ext (by simpa [qWire] using congrArg Fin.val hij)
  · rw [cleanAncs, List.nodup_ofFn]
    intro i j hij
    have hval := congrArg Fin.val hij
    simp only [ancWire] at hval
    exact Fin.ext (by omega)
  · intro u hu v hv heq
    have h1 := mem_qAddr_val hu
    have h2 := (mem_cleanAncs_val hv).1
    have hval := congrArg Fin.val heq
    unfold ancStart at h2
    omega

theorem nodup_ctrl_qAddr_cleanAncs (N b μ k_r : ℕ) :
    (ctrlWire N b μ k_r :: qAddr N b μ k_r true ++ cleanAncs N b μ k_r true).Nodup := by
  rw [List.cons_append, List.nodup_cons]
  refine ⟨?_, nodup_qAddr_cleanAncs N b μ k_r true⟩
  intro hmem
  rw [List.mem_append] at hmem
  rcases hmem with hq | ha
  · have h1 := mem_qAddr_val hq
    simp only [ctrlWire, baseWidth, ancStart] at h1
    omega
  · have h2 := (mem_cleanAncs_val ha).2
    simp only [ctrlWire] at h2
    omega

theorem nodup_rAddr_copyAncs (N b μ k_r : ℕ) (hasCtrl : Bool) :
    (rAddr N b μ k_r hasCtrl ++ (cleanAncs N b μ k_r hasCtrl).take (k_r - 1)).Nodup := by
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [rAddr, List.nodup_ofFn]
    intro i j hij
    have hval := congrArg Fin.val hij
    simp only [rWire] at hval
    exact Fin.ext (by omega)
  · exact (List.nodup_ofFn (f := ancWire N b μ k_r hasCtrl) |>.mpr fun i j hij ↦ by
      have hval := congrArg Fin.val hij
      simp only [ancWire] at hval
      exact Fin.ext (by omega)).take
  · intro u hu v hv heq
    have h1 := (mem_rAddr_val hu).2
    have h2 := (mem_cleanAncs_take_val hv).1
    have hval := congrArg Fin.val heq
    unfold outStart at h1
    unfold ancStart at h2
    omega

end QromLayout

/-! ### Bit-packet data functions and differential XOR masks -/

section BitPacketConstruction

variable {N b μ k_r : ℕ}

/-- Extended boolean lookup `f(x)_j`, padded by `false` when `x ≥ N` or `j ≥ b`. -/
@[expose] def fBit (f : Fin N → (Fin b → Bool)) (x j : ℕ) : Bool :=
  if hx : x < N then if hj : j < b then f ⟨x, hx⟩ ⟨j, hj⟩ else false else false

/-- Differential bit `c_{q·λ + l, j} = f(q·λ + l)_j ⊕ f(q·λ)_j`. -/
@[expose] def cBit (f : Fin N → (Fin b → Bool)) (k_r q l j : ℕ) : Bool :=
  fBit f (q * 2 ^ k_r + l) j ^^ fBit f (q * 2 ^ k_r) j

/-- Width of packet `s` (`μ` for full packets, `b mod μ` for the final partial packet). -/
@[expose] def packetLen (b μ s : ℕ) : ℕ := min μ (b - s * μ)

/-- Sum of packet widths over all `⌈b / μ⌉` packets equals `b`. -/
theorem sum_packetLen {b μ : ℕ} (hμ : 0 < μ) :
    ∑ s ∈ Finset.range (ceilDiv b μ), packetLen b μ s = b := by
  have hdef : ceilDiv b μ = (b + μ - 1) / μ := by simp [ceilDiv, Nat.ne_of_gt hμ]
  rw [hdef]
  have hdiv := Nat.div_add_mod b μ
  have hmod := Nat.mod_lt b hμ
  by_cases hrem : b % μ = 0
  · have hq : (b + μ - 1) / μ = b / μ := by
      have hb : b = μ * (b / μ) := by omega
      conv_lhs => rw [hb]
      have : (μ * (b / μ) + (μ - 1)) / μ = b / μ + (μ - 1) / μ :=
        Nat.mul_add_div hμ (b / μ) (μ - 1)
      have hlt : (μ - 1) / μ = 0 := Nat.div_eq_of_lt (by omega)
      have h1 : μ * (b / μ) + μ - 1 = μ * (b / μ) + (μ - 1) := by omega
      rw [h1, this, hlt, add_zero]
    rw [hq]
    have hterm : ∀ s ∈ Finset.range (b / μ), packetLen b μ s = μ := by
      intro s hs
      rw [Finset.mem_range] at hs
      unfold packetLen
      have hle : (s + 1) * μ ≤ (b / μ) * μ := Nat.mul_le_mul_right μ hs
      have : s * μ + μ ≤ b := by linarith [Nat.mul_comm (b / μ) μ]
      exact Nat.min_eq_left (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    linarith [Nat.mul_comm (b / μ) μ]
  · have hq : (b + μ - 1) / μ = b / μ + 1 := by
      have hbm1 : 1 ≤ b % μ := Nat.pos_of_ne_zero hrem
      have h1 : b + μ - 1 = μ * (b / μ + 1) + (b % μ - 1) := by
        zify [hbm1, show 1 ≤ b + μ by omega]
        have hdivZ : (μ : ℤ) * (b / μ : ℕ) + (b % μ : ℕ) = (b : ℤ) := by exact_mod_cast hdiv
        linarith
      rw [h1, Nat.mul_add_div hμ, Nat.div_eq_of_lt (show b % μ - 1 < μ by omega), add_zero]
    rw [hq, Finset.sum_range_succ]
    have hterm : ∀ s ∈ Finset.range (b / μ), packetLen b μ s = μ := by
      intro s hs
      rw [Finset.mem_range] at hs
      unfold packetLen
      have hle : (s + 1) * μ ≤ (b / μ) * μ := Nat.mul_le_mul_right μ hs
      have hmul : (b / μ) * μ ≤ b := by rw [Nat.mul_comm]; omega
      have : s * μ + μ ≤ b := by linarith
      exact Nat.min_eq_left (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    unfold packetLen
    have hlast : b - (b / μ) * μ = b % μ := by rw [Nat.mul_comm]; omega
    rw [hlast, Nat.min_eq_right (by omega)]
    linarith [Nat.mul_comm (b / μ) μ]

/-- Mask bit currently stored in dirty qubit `(l, j)` after `s` `\textsc{Sel}` stages
(`0` before any `\textsc{Sel}`, `c_{q·λ+l, (s-1)μ + j}` when `1 ≤ s` and `j < packetLen (s - 1)`,
and `false` for unused tail dirty qubits). -/
@[expose] def loadedMask (f : Fin N → (Fin b → Bool)) (μ k_r s q l j : ℕ) : Bool :=
  match s with
  | 0 => false
  | s' + 1 => if j < packetLen b μ s' then cBit f k_r q l (s' * μ + j) else false

/-- Target output wires for `\textsc{Sel}_{s+1}` at quotient `q`. -/
@[expose] def selOutTargets (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ) (hasCtrl : Bool) (s q : ℕ) :
    List (Fin (QromLayout.width N b μ k_r hasCtrl)) :=
  ((List.finRange b).filter fun t ↦
    decide (s * μ ≤ t.val ∧ t.val < s * μ + packetLen b μ s) &&
      fBit f (q * 2 ^ k_r) t.val).map (QromLayout.outWire N b μ k_r hasCtrl)

/-- Target dirty wires for differential `\textsc{Sel}` transitioning dirty-qubit mask from
`prevMask` to `nextMask` at quotient `q`. -/
@[expose] def selDirtyTargets (N b μ k_r : ℕ) (hasCtrl : Bool)
    (prevMask nextMask : ℕ → ℕ → Bool) :
    List (Fin (QromLayout.width N b μ k_r hasCtrl)) :=
  (List.finRange (2 ^ k_r - 1)).flatMap fun l' ↦
    (List.finRange μ).filterMap fun j ↦
      if prevMask (l'.val + 1) j.val ^^ nextMask (l'.val + 1) j.val then
        some (QromLayout.dirtyWire N b μ k_r hasCtrl (l'.val + 1) (by omega)
          (by have := l'.isLt; omega) j.val j.isLt)
      else none

/-- Body circuit for `\textsc{Sel}_{s+1}` at quotient `q` and control wire `w` (`0` Toffolis). -/
@[expose] def selBody (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ) (hasCtrl : Bool) (s q : ℕ)
    (w : Fin (QromLayout.width N b μ k_r hasCtrl)) :
    AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl) :=
  cnotList w (selOutTargets f μ k_r hasCtrl s q ++
    selDirtyTargets N b μ k_r hasCtrl (loadedMask f μ k_r s q) (loadedMask f μ k_r (s + 1) q))

/-- Body circuit for `\textsc{Sel}†` unloading the final dirty mask (`0` Toffolis). -/
@[expose] def selUnloadBody (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ) (hasCtrl : Bool) (q : ℕ)
    (w : Fin (QromLayout.width N b μ k_r hasCtrl)) :
    AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl) :=
  cnotList w (selDirtyTargets N b μ k_r hasCtrl
    (loadedMask f μ k_r (ceilDiv b μ) q) (fun _ _ ↦ false))

/-- `\textsc{Sel}` wrapper: controlled on `ctrlWire` iff `hasCtrl = true`. -/
@[expose] def runSel (N b μ k_r : ℕ) : (hasCtrl : Bool) →
    (ℕ → Fin (QromLayout.width N b μ k_r hasCtrl) →
      AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl)) →
    AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl)
  | true, body =>
    controlledUnaryIter 0 (numBlocks N k_r) (QromLayout.ctrlWire N b μ k_r)
      (QromLayout.qAddr N b μ k_r true) (QromLayout.cleanAncs N b μ k_r true) body
  | false, body =>
    uncontrolledUnaryIter 0 (numBlocks N k_r)
      (QromLayout.qAddr N b μ k_r false) (QromLayout.cleanAncs N b μ k_r false) body

/-- `(dirty, output)` wire pairs for `\textsc{Copy}` at packet `s` and remainder `r ≥ 1`. -/
@[expose] def copyPairs (N b μ k_r : ℕ) (hasCtrl : Bool) (s r : ℕ) :
    List (Fin (QromLayout.width N b μ k_r hasCtrl) × Fin (QromLayout.width N b μ k_r hasCtrl)) :=
  if hr : 1 ≤ r ∧ r < 2 ^ k_r then
    (List.finRange (packetLen b μ s)).map fun j ↦
      (QromLayout.dirtyWire N b μ k_r hasCtrl r hr.1 hr.2 j.val (by
        have := j.isLt; unfold packetLen at this; omega),
       QromLayout.outWire N b μ k_r hasCtrl ⟨s * μ + j.val, by
        have := j.isLt; unfold packetLen at this; omega⟩)
  else []

/-- Body circuit for `\textsc{Copy}_s` at remainder `r` and leaf control wire `w`. -/
@[expose] def copyBody (N b μ k_r : ℕ) (hasCtrl : Bool) (s r : ℕ)
    (w : Fin (QromLayout.width N b μ k_r hasCtrl)) :
    AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl) :=
  toffoliList w (copyPairs N b μ k_r hasCtrl s r)

/-- `\textsc{Copy}_s` circuit iterating over `r ∈ {1, ..., 2 ^ k_r - 1}` via uncontrolled unary
iteration. -/
@[expose] def copyStep (N b μ k_r : ℕ) (hasCtrl : Bool) (s : ℕ) :
    AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl) :=
  uncontrolledUnaryIterPos (QromLayout.rAddr N b μ k_r hasCtrl)
    ((QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1))
    (copyBody N b μ k_r hasCtrl s)

/-- Output wires with residue `j (mod μ)`, targeted by `Restore` fan-out (Appendix B). -/
@[expose] def restoreTargets (N b μ k_r : ℕ) (hasCtrl : Bool) (j : ℕ) :
    List (Fin (QromLayout.width N b μ k_r hasCtrl)) :=
  ((List.finRange b).filter fun t ↦ decide (t.val % μ = j)).map
    (QromLayout.outWire N b μ k_r hasCtrl)

/-- Temp-AND clean ancilla wire `cleanAncs[k_r - 1]` used by `Restore` (`1 ≤ k_r`). -/
@[expose] def restoreTmpWire (N b μ k_r : ℕ) (hasCtrl : Bool) (hkr : 1 ≤ k_r) :
    Fin (QromLayout.width N b μ k_r hasCtrl) :=
  QromLayout.ancWire N b μ k_r hasCtrl ⟨k_r - 1, by
    unfold cleanAncillaCount; omega⟩

/-- Body circuit for `Restore` `\textsc{Copy}` at remainder `r` and leaf control wire `w`:
for each `j < min μ b`, computes temp-AND `(w ∧ φ_{r,j})` into `restoreTmpWire`, fans out CNOTs
to all output bits `t ≡ j (mod μ)`, and uncomputes `restoreTmpWire` with `0` Toffolis. -/
@[expose] def restoreCopyBody (N b μ k_r : ℕ) (hasCtrl : Bool) (hkr : 1 ≤ k_r) (r : ℕ)
    (w : Fin (QromLayout.width N b μ k_r hasCtrl)) :
    AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl) :=
  if hr : 1 ≤ r ∧ r < 2 ^ k_r then
    let tmp := restoreTmpWire N b μ k_r hasCtrl hkr
    (List.finRange (min μ b)).flatMap fun j ↦
      let d := QromLayout.dirtyWire N b μ k_r hasCtrl r hr.1 hr.2 j.val (by
        have := j.isLt; omega)
      if h : w ≠ d ∧ w ≠ tmp ∧ d ≠ tmp then
        tempAndFanout w d tmp (restoreTargets N b μ k_r hasCtrl j.val) h.1 h.2.1 h.2.2
      else []
  else []

/-- The final `Restore` `\textsc{Copy}` operation of Appendix B (Fig. 4). -/
@[expose] def restoreCopy (N b μ k_r : ℕ) (hasCtrl : Bool) (hkr : 1 ≤ k_r) :
    AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl) :=
  uncontrolledUnaryIterPos (QromLayout.rAddr N b μ k_r hasCtrl)
    ((QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1))
    (restoreCopyBody N b μ k_r hasCtrl hkr)

/-- The `⌈b / μ⌉` loading-and-copying iterations (`\textsc{Copy}_s ∘ \textsc{Sel}_{s+1}`)
prior to `\textsc{Restore}`. -/
@[expose] def loadPhasesCircuit (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ) (hasCtrl : Bool) :
    AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl) :=
  (List.range (ceilDiv b μ)).flatMap fun s ↦
    runSel N b μ k_r hasCtrl (selBody f μ k_r hasCtrl s) ++
    copyStep N b μ k_r hasCtrl s

/-- The `\textsc{Restore}` circuit (`\textsc{Sel}†` followed by temp-AND `\textsc{Copy}`). -/
@[expose] def restoreCircuit (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ) (hasCtrl : Bool)
    (hkr : 1 ≤ k_r) :
    AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl) :=
  runSel N b μ k_r hasCtrl (selUnloadBody f μ k_r hasCtrl) ++
  restoreCopy N b μ k_r hasCtrl hkr

/-- Complete sequential bit-packet QROM circuit of `arXiv:2605.20334` (Theorem 1, Appendix A/B). -/
@[expose] def bitPacketQromCircuit (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ) (hasCtrl : Bool)
    (hkr : 1 ≤ k_r) :
    AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl) :=
  loadPhasesCircuit f μ k_r hasCtrl ++ restoreCircuit f μ k_r hasCtrl hkr

/-! ### Exact Toffoli gate counts -/

/-- Exact Toffoli count of `runSel` when every leaf body uses `0` Toffolis. -/
theorem toffoliCount_runSel_zero {hasCtrl : Bool}
    (body : ℕ → Fin (QromLayout.width N b μ k_r hasCtrl) →
      AdaptiveCircuit (QromLayout.width N b μ k_r hasCtrl))
    (hN : 2 ^ k_r < N)
    (hzero : ∀ q w, toffoliCount (body q w) = 0) :
    toffoliCount (runSel N b μ k_r hasCtrl body) =
      if hasCtrl then numBlocks N k_r - 1 else numBlocks N k_r - 2 := by
  have hQ2 : 2 ≤ numBlocks N k_r := two_le_numBlocks hN
  have hQpow : numBlocks N k_r ≤ 2 ^ quotientBits N k_r := numBlocks_le_two_pow_quotientBits N k_r
  cases hasCtrl
  · simp only [runSel, Bool.false_eq_true, ite_false]
    have hanc : Nat.clog 2 (numBlocks N k_r) - 1 ≤
        (QromLayout.cleanAncs N b μ k_r false).length := by
      rw [QromLayout.length_cleanAncs]; unfold cleanAncillaCount quotientBits; omega
    have hR : ∀ u ∈ QromLayout.qAddr N b μ k_r false ++ QromLayout.cleanAncs N b μ k_r false,
        u ∈ QromLayout.selReserved N b μ k_r false := by
      intro u hu
      rw [List.mem_append] at hu
      simp only [QromLayout.selReserved, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with hq | ha
      · exact Or.inl (QromLayout.mem_qAddr_val hq)
      · exact Or.inr (QromLayout.mem_cleanAncs_val ha).1
    have hc := toffoliCount_uncontrolledUnaryIter (R := QromLayout.selReserved N b μ k_r false)
      0 (numBlocks N k_r) (QromLayout.qAddr N b μ k_r false)
      (QromLayout.cleanAncs N b μ k_r false) body (fun _ ↦ 0) hQ2
      (by simpa using hQpow) hanc (QromLayout.nodup_qAddr_cleanAncs N b μ k_r false) hR
      (fun j _ _ w _ ↦ hzero j w)
    simpa using hc
  · simp only [runSel, ite_true]
    have hanc : Nat.clog 2 (numBlocks N k_r) ≤ (QromLayout.cleanAncs N b μ k_r true).length := by
      rw [QromLayout.length_cleanAncs]; unfold cleanAncillaCount quotientBits; omega
    have hR : ∀ u ∈ QromLayout.ctrlWire N b μ k_r :: QromLayout.qAddr N b μ k_r true ++
        QromLayout.cleanAncs N b μ k_r true, u ∈ QromLayout.selReserved N b μ k_r true := by
      intro u hu
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hu
      simp only [QromLayout.selReserved, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with rfl | hq | ha
      · exact Or.inr (by simp [QromLayout.ctrlWire, QromLayout.baseWidth])
      · exact Or.inl (QromLayout.mem_qAddr_val hq)
      · exact Or.inr (QromLayout.mem_cleanAncs_val ha).1
    have hc := toffoliCount_controlledUnaryIter (R := QromLayout.selReserved N b μ k_r true)
      0 (numBlocks N k_r) (QromLayout.ctrlWire N b μ k_r) (QromLayout.qAddr N b μ k_r true)
      (QromLayout.cleanAncs N b μ k_r true) body (fun _ ↦ 0) (by omega)
      (by simpa using hQpow) hanc (QromLayout.nodup_ctrl_qAddr_cleanAncs N b μ k_r) hR
      (fun j _ _ w _ ↦ hzero j w)
    simpa using hc

/-- Wires in `copyReserved` are disjoint from all output and dirty-ancilla wires. -/
theorem copyReserved_disjoint_out_dirty {hasCtrl : Bool}
    {w : Fin (QromLayout.width N b μ k_r hasCtrl)}
    (hw : w ∈ QromLayout.copyReserved N b μ k_r hasCtrl) :
    (∀ t : Fin b, w ≠ QromLayout.outWire N b μ k_r hasCtrl t) ∧
    (∀ l hl1 hl2 j hj, w ≠ QromLayout.dirtyWire N b μ k_r hasCtrl l hl1 hl2 j hj) := by
  simp only [QromLayout.copyReserved, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  refine ⟨fun t heq ↦ ?_, fun l hl1 hl2 j hj heq ↦ ?_⟩
  · have hval := congrArg Fin.val heq
    simp only [QromLayout.outWire, QromLayout.outStart] at hval
    unfold QromLayout.rStart QromLayout.outStart QromLayout.ancStart at hw
    omega
  · have hval := congrArg Fin.val heq
    simp only [QromLayout.dirtyWire] at hval
    have hlt : (l - 1) * μ + j < dirtyAncillaCount μ k_r := by
      unfold dirtyAncillaCount
      have h1 : l - 1 + 1 ≤ 2 ^ k_r - 1 := by omega
      have h2 : (l - 1) * μ + μ = (l - 1 + 1) * μ := by ring
      have h3 : (l - 1 + 1) * μ ≤ (2 ^ k_r - 1) * μ := Nat.mul_le_mul_right μ h1
      rw [mul_comm μ (2 ^ k_r - 1)]
      omega
    unfold QromLayout.rStart QromLayout.outStart QromLayout.ancStart at hw
    unfold QromLayout.dirtyStart at hval
    omega

/-- Exact Toffoli count of a single `copyStep` stage. -/
theorem toffoliCount_copyStep {hasCtrl : Bool} (hkr : 1 ≤ k_r) (s : ℕ) :
    toffoliCount (copyStep N b μ k_r hasCtrl s) =
      (2 ^ k_r - 2) + (2 ^ k_r - 1) * packetLen b μ s := by
  have hanc : (QromLayout.rAddr N b μ k_r hasCtrl).length - 1 ≤
      ((QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1)).length := by
    simp only [QromLayout.length_rAddr, List.length_take, QromLayout.length_cleanAncs]
    unfold cleanAncillaCount
    omega
  have hR : ∀ u ∈ QromLayout.rAddr N b μ k_r hasCtrl ++
      (QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1),
      u ∈ QromLayout.copyReserved N b μ k_r hasCtrl := by
    intro u hu
    rw [List.mem_append] at hu
    simp only [QromLayout.copyReserved, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hu with hr | ha
    · exact Or.inl (QromLayout.mem_rAddr_val hr)
    · exact Or.inr (QromLayout.mem_cleanAncs_take_val ha)
  have hc := toffoliCount_uncontrolledUnaryIterPos (R := QromLayout.copyReserved N b μ k_r hasCtrl)
    (QromLayout.rAddr N b μ k_r hasCtrl)
    ((QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1))
    (copyBody N b μ k_r hasCtrl s) (fun _ ↦ packetLen b μ s)
    (by simp [hkr]) hanc (QromLayout.nodup_rAddr_copyAncs N b μ k_r hasCtrl) hR
    (fun r hr1 hr2 w hw ↦ by
      simp only [QromLayout.length_rAddr] at hr2
      unfold copyBody
      have hvalid : ∀ p ∈ copyPairs N b μ k_r hasCtrl s r, w ≠ p.1 ∧ w ≠ p.2 ∧ p.1 ≠ p.2 := by
        intro p hp
        simp only [copyPairs, hr1, hr2, and_self, ↓reduceDIte, List.mem_map] at hp
        obtain ⟨j, _, rfl⟩ := hp
        obtain ⟨hwo, hwd⟩ := copyReserved_disjoint_out_dirty hw
        refine ⟨hwd r hr1 hr2 j.val (by have := j.isLt; unfold packetLen at this; omega),
          hwo _, fun heq ↦ ?_⟩
        have hval := congrArg Fin.val heq
        simp only [QromLayout.dirtyWire, QromLayout.outWire, QromLayout.dirtyStart,
          QromLayout.outStart] at hval
        have hjlt := j.isLt
        unfold packetLen at hjlt
        omega
      rw [toffoliCount_toffoliList w _ hvalid]
      simp [copyPairs, hr1, hr2])
  simp only [QromLayout.length_rAddr, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hc
  exact hc

/-- Exact Toffoli count of the `Restore` copy stage. -/
theorem toffoliCount_restoreCopy {hasCtrl : Bool} (hkr : 1 ≤ k_r) :
    toffoliCount (restoreCopy N b μ k_r hasCtrl hkr) =
      (2 ^ k_r - 2) + (2 ^ k_r - 1) * min μ b := by
  have hanc : (QromLayout.rAddr N b μ k_r hasCtrl).length - 1 ≤
      ((QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1)).length := by
    simp only [QromLayout.length_rAddr, List.length_take, QromLayout.length_cleanAncs]
    unfold cleanAncillaCount
    omega
  have hR : ∀ u ∈ QromLayout.rAddr N b μ k_r hasCtrl ++
      (QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1),
      u ∈ QromLayout.copyReserved N b μ k_r hasCtrl := by
    intro u hu
    rw [List.mem_append] at hu
    simp only [QromLayout.copyReserved, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hu with hr | ha
    · exact Or.inl (QromLayout.mem_rAddr_val hr)
    · exact Or.inr (QromLayout.mem_cleanAncs_take_val ha)
  have hc := toffoliCount_uncontrolledUnaryIterPos (R := QromLayout.copyReserved N b μ k_r hasCtrl)
    (QromLayout.rAddr N b μ k_r hasCtrl)
    ((QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1))
    (restoreCopyBody N b μ k_r hasCtrl hkr) (fun _ ↦ min μ b)
    (by simp [hkr]) hanc (QromLayout.nodup_rAddr_copyAncs N b μ k_r hasCtrl) hR
    (fun r hr1 hr2 w hw ↦ by
      simp only [QromLayout.length_rAddr] at hr2
      unfold restoreCopyBody
      simp only [hr1, hr2, and_self, ↓reduceDIte]
      rw [toffoliCount_flatMap]
      have h1 : ((List.finRange (min μ b)).map fun j ↦
          toffoliCount (if h : w ≠ QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 j.val (by
              have := j.isLt; omega) ∧ w ≠ restoreTmpWire N b μ k_r hasCtrl hkr ∧
              QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 j.val (by
                have := j.isLt; omega) ≠ restoreTmpWire N b μ k_r hasCtrl hkr then
            tempAndFanout w _ (restoreTmpWire N b μ k_r hasCtrl hkr)
              (restoreTargets N b μ k_r hasCtrl j.val) h.1 h.2.1 h.2.2 else [])) =
          List.replicate (min μ b) 1 := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        simp only [List.getElem_map, List.getElem_replicate, List.getElem_finRange]
        obtain ⟨_, hwd⟩ := copyReserved_disjoint_out_dirty hw
        have hwt : w ≠ restoreTmpWire N b μ k_r hasCtrl hkr := by
          intro heq
          have hval := congrArg Fin.val heq
          simp only [restoreTmpWire, QromLayout.ancWire] at hval
          simp only [QromLayout.copyReserved, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          unfold QromLayout.rStart QromLayout.outStart QromLayout.ancStart at hw
          unfold QromLayout.ancStart at hval
          omega
        have hi' : i < min μ b := by simpa only [List.length_map, List.length_finRange] using hi
        have hdt : QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 i (by omega) ≠
            restoreTmpWire N b μ k_r hasCtrl hkr := by
          intro heq
          have hval := congrArg Fin.val heq
          simp only [QromLayout.dirtyWire, restoreTmpWire, QromLayout.ancWire] at hval
          have hlt : (r - 1) * μ + i < dirtyAncillaCount μ k_r := by
            unfold dirtyAncillaCount
            have h1 : r - 1 + 1 ≤ 2 ^ k_r - 1 := by omega
            have h2 : (r - 1) * μ + μ = (r - 1 + 1) * μ := by ring
            have h3 : (r - 1 + 1) * μ ≤ (2 ^ k_r - 1) * μ := Nat.mul_le_mul_right μ h1
            rw [mul_comm μ (2 ^ k_r - 1)]
            omega
          unfold QromLayout.dirtyStart QromLayout.ancStart at hval
          omega
        have hall : w ≠ QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 i (by omega) ∧
            w ≠ restoreTmpWire N b μ k_r hasCtrl hkr ∧
            QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 i (by omega) ≠
              restoreTmpWire N b μ k_r hasCtrl hkr :=
          ⟨hwd r hr1 hr2 i (by omega), hwt, hdt⟩
        simp [hall]
      rw [h1, List.sum_replicate, smul_eq_mul, mul_one])
  simp only [QromLayout.length_rAddr, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hc
  exact hc

/-- Exact Toffoli count of `bitPacketQromCircuit` for both controlled (`hasCtrl = true`) and
uncontrolled (`hasCtrl = false`) modes. -/
theorem toffoliCount_bitPacketQromCircuit (f : Fin N → (Fin b → Bool))
    (hasCtrl : Bool) (hμ : 0 < μ) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    toffoliCount (bitPacketQromCircuit f μ k_r hasCtrl hkr) =
      (ceilDiv b μ + 1) * ((if hasCtrl then numBlocks N k_r - 1 else numBlocks N k_r - 2) +
        (2 ^ k_r - 2)) + (2 ^ k_r - 1) * (b + min μ b) := by
  unfold bitPacketQromCircuit loadPhasesCircuit restoreCircuit
  rw [toffoliCount_append, toffoliCount_flatMap, toffoliCount_append,
    toffoliCount_runSel_zero (selUnloadBody f μ k_r hasCtrl) hN
      (fun q w ↦ by unfold selUnloadBody; exact toffoliCount_cnotList w _),
    toffoliCount_restoreCopy hkr]
  have hmap : ((List.range (ceilDiv b μ)).map fun s ↦
      toffoliCount (runSel N b μ k_r hasCtrl (selBody f μ k_r hasCtrl s) ++
        copyStep N b μ k_r hasCtrl s)) =
      (List.range (ceilDiv b μ)).map fun s ↦
        (if hasCtrl then numBlocks N k_r - 1 else numBlocks N k_r - 2) +
        (2 ^ k_r - 2) + (2 ^ k_r - 1) * packetLen b μ s := by
    refine List.map_congr_left fun s _ ↦ ?_
    rw [toffoliCount_append,
      toffoliCount_runSel_zero (selBody f μ k_r hasCtrl s) hN
        (fun q w ↦ by unfold selBody; exact toffoliCount_cnotList w _),
      toffoliCount_copyStep hkr s]
    omega
  have hlist_sum : ∀ (m : ℕ) (g : ℕ → ℕ),
      ((List.range m).map g).sum = ∑ s ∈ Finset.range m, g s := by
    intro m g
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
  rw [hmap, hlist_sum]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum, sum_packetLen hμ]
  ring

/-- Upper bound matching Theorem 1 (`eq:non_2_cost`) for all `μ > 0`, `1 < 2 ^ k_r < N`, in both
uncontrolled and controlled modes. -/
theorem toffoliCount_bitPacketQromCircuit_le_formula (f : Fin N → (Fin b → Bool))
    (hasCtrl : Bool) (hμ : 0 < μ) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    (toffoliCount (bitPacketQromCircuit f μ k_r hasCtrl hkr) : ℤ) ≤
      qromToffoliFormula N b μ (2 ^ k_r) := by
  rw [toffoliCount_bitPacketQromCircuit f hasCtrl hμ hkr hN]
  have hQ2 : 2 ≤ numBlocks N k_r := two_le_numBlocks hN
  have hpow2 : 2 ≤ 2 ^ k_r := Nat.le_self_pow (by omega) 2
  have hmin : min μ b ≤ μ := Nat.min_le_left μ b
  have hbm : μ * (b / μ + 1) + b % μ = b + μ := mul_div_succ_add_mod b μ
  unfold qromToffoliFormula numBlocks at hQ2 ⊢
  have hbmZ : ((μ : ℤ) * ((b / μ + 1 : ℕ) : ℤ) + (b % μ : ℤ)) = (b : ℤ) + (μ : ℤ) := by
    exact_mod_cast hbm
  rw [hbmZ]
  have hsub2 : ((2 ^ k_r - 2 : ℕ) : ℤ) = (2 : ℤ) ^ k_r - 2 := by
    rw [Nat.cast_sub hpow2]; push_cast; rfl
  have hsub3 : ((2 ^ k_r - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k_r - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k_r)]; push_cast; rfl
  cases hasCtrl
  · simp only [Bool.false_eq_true, ite_false]
    have hsub1 : ((ceilDiv N (2 ^ k_r) - 2 : ℕ) : ℤ) = (ceilDiv N (2 ^ k_r) : ℤ) - 2 := by omega
    push_cast
    rw [hsub1, hsub2, hsub3]
    have hminZ : min (μ : ℤ) (b : ℤ) ≤ (μ : ℤ) := min_le_left _ _
    have hpos1 : (0 : ℤ) ≤ (ceilDiv b μ : ℤ) + 1 := by positivity
    have hpos2 : (0 : ℤ) ≤ (2 : ℤ) ^ k_r - 1 := by
      have : (2 : ℤ) ≤ (2 : ℤ) ^ k_r := by exact_mod_cast hpow2
      linarith
    nlinarith
  · simp only [ite_true]
    have hsub1 : ((ceilDiv N (2 ^ k_r) - 1 : ℕ) : ℤ) = (ceilDiv N (2 ^ k_r) : ℤ) - 1 := by omega
    push_cast
    rw [hsub1, hsub2, hsub3]
    have hminZ : min (μ : ℤ) (b : ℤ) ≤ (μ : ℤ) := min_le_left _ _
    have hpos2 : (0 : ℤ) ≤ (2 : ℤ) ^ k_r - 1 := by
      have : (2 : ℤ) ≤ (2 : ℤ) ^ k_r := by exact_mod_cast hpow2
      linarith
    nlinarith

/-- Exact equality with Theorem 1 (`eq:non_2_cost`) for the controlled-`\textsc{Sel}` circuit
whenever `1 ≤ μ ≤ b` and `1 < 2 ^ k_r < N`. -/
theorem toffoliCount_controlled_bitPacketQromCircuit_eq (f : Fin N → (Fin b → Bool))
    (hμ : 0 < μ) (hμb : μ ≤ b) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    (toffoliCount (bitPacketQromCircuit f μ k_r true hkr) : ℤ) =
      qromToffoliFormula N b μ (2 ^ k_r) := by
  rw [toffoliCount_bitPacketQromCircuit f true hμ hkr hN, Nat.min_eq_left hμb]
  have hQ2 : 2 ≤ numBlocks N k_r := two_le_numBlocks hN
  have hpow2 : 2 ≤ 2 ^ k_r := Nat.le_self_pow (by omega) 2
  have hbm : μ * (b / μ + 1) + b % μ = b + μ := mul_div_succ_add_mod b μ
  unfold qromToffoliFormula numBlocks at hQ2 ⊢
  have hbmZ : ((μ : ℤ) * ((b / μ + 1 : ℕ) : ℤ) + (b % μ : ℤ)) = (b : ℤ) + (μ : ℤ) := by
    exact_mod_cast hbm
  rw [hbmZ]
  simp only [ite_true]
  have hsub1 : ((ceilDiv N (2 ^ k_r) - 1 : ℕ) : ℤ) = (ceilDiv N (2 ^ k_r) : ℤ) - 1 := by omega
  have hsub2 : ((2 ^ k_r - 2 : ℕ) : ℤ) = (2 : ℤ) ^ k_r - 2 := by
    rw [Nat.cast_sub hpow2]; push_cast; rfl
  have hsub3 : ((2 ^ k_r - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k_r - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k_r)]; push_cast; rfl
  push_cast
  rw [hsub1, hsub2, hsub3]
  ring

end BitPacketConstruction

/-! ### Semantic API lemmas for layout offsets, wires, and circuit components -/

theorem ceilDiv_of_pos {a d : ℕ} (hd : 0 < d) : ceilDiv a d = (a + d - 1) / d := by
  unfold ceilDiv; simp [Nat.ne_of_gt hd]

theorem numBlocks_eq_ceilDiv (N k_r : ℕ) : numBlocks N k_r = ceilDiv N (2 ^ k_r) := rfl

theorem quotientBits_eq_clog (N k_r : ℕ) : quotientBits N k_r = Nat.clog 2 (numBlocks N k_r) := rfl

theorem cleanAncillaCount_eq_max (N k_r : ℕ) :
    cleanAncillaCount N k_r = max (quotientBits N k_r) k_r := rfl

theorem quotientBits_le_cleanAncillaCount (N k_r : ℕ) :
    quotientBits N k_r ≤ cleanAncillaCount N k_r :=
  le_max_left _ _

theorem le_cleanAncillaCount (N k_r : ℕ) : k_r ≤ cleanAncillaCount N k_r :=
  le_max_right _ _

theorem dirtyAncillaCount_eq_mul (μ k_r : ℕ) : dirtyAncillaCount μ k_r = μ * (2 ^ k_r - 1) := rfl

theorem qromToffoliFormula_eq_sum (N b μ lam : ℕ) :
    qromToffoliFormula N b μ lam =
      ((ceilDiv b μ + 1 : ℕ) : ℤ) * ((ceilDiv N lam : ℤ) + (lam : ℤ) - 3) +
        ((lam : ℤ) - 1) * ((μ : ℤ) * ((b / μ + 1 : ℕ) : ℤ) + (b % μ : ℤ)) :=
  rfl

theorem packetLen_eq_min (b μ s : ℕ) : packetLen b μ s = min μ (b - s * μ) := rfl

theorem packetLen_le_left (b μ s : ℕ) : packetLen b μ s ≤ μ := Nat.min_le_left _ _

theorem packetLen_le_sub (b μ s : ℕ) : packetLen b μ s ≤ b - s * μ := Nat.min_le_right _ _

namespace QromLayout

theorem rStart_eq_quotientBits (N k_r : ℕ) : rStart N k_r = quotientBits N k_r := rfl

theorem outStart_eq_rStart_add (N k_r : ℕ) : outStart N k_r = rStart N k_r + k_r := rfl

theorem dirtyStart_eq_outStart_add (N b k_r : ℕ) :
    dirtyStart N b k_r = outStart N k_r + b := rfl

theorem ancStart_eq_dirtyStart_add (N b μ k_r : ℕ) :
    ancStart N b μ k_r = dirtyStart N b k_r + dirtyAncillaCount μ k_r := rfl

theorem baseWidth_eq_ancStart_add (N b μ k_r : ℕ) :
    baseWidth N b μ k_r = ancStart N b μ k_r + cleanAncillaCount N k_r := rfl

theorem width_eq_baseWidth_add (N b μ k_r : ℕ) (hasCtrl : Bool) :
    width N b μ k_r hasCtrl = baseWidth N b μ k_r + if hasCtrl then 1 else 0 := rfl

theorem val_qWire (N b μ k_r : ℕ) (hasCtrl : Bool) (i : Fin (quotientBits N k_r)) :
    (qWire N b μ k_r hasCtrl i).val = i.val := rfl

theorem val_rWire (N b μ k_r : ℕ) (hasCtrl : Bool) (i : Fin k_r) :
    (rWire N b μ k_r hasCtrl i).val = rStart N k_r + i.val := rfl

theorem val_outWire (N b μ k_r : ℕ) (hasCtrl : Bool) (t : Fin b) :
    (outWire N b μ k_r hasCtrl t).val = outStart N k_r + t.val := rfl

theorem val_dirtyWire (N b μ k_r : ℕ) (hasCtrl : Bool) (l : ℕ) (h1 : 1 ≤ l) (h2 : l < 2 ^ k_r)
    (j : ℕ) (hj : j < μ) :
    (dirtyWire N b μ k_r hasCtrl l h1 h2 j hj).val =
      dirtyStart N b k_r + (l - 1) * μ + j := rfl

theorem val_ancWire (N b μ k_r : ℕ) (hasCtrl : Bool) (i : Fin (cleanAncillaCount N k_r)) :
    (ancWire N b μ k_r hasCtrl i).val = ancStart N b μ k_r + i.val := rfl

theorem val_ctrlWire (N b μ k_r : ℕ) :
    (ctrlWire N b μ k_r).val = baseWidth N b μ k_r := rfl

theorem qAddr_eq_ofFn (N b μ k_r : ℕ) (hasCtrl : Bool) :
    qAddr N b μ k_r hasCtrl = List.ofFn (qWire N b μ k_r hasCtrl) := rfl

theorem rAddr_eq_ofFn (N b μ k_r : ℕ) (hasCtrl : Bool) :
    rAddr N b μ k_r hasCtrl = List.ofFn (rWire N b μ k_r hasCtrl) := rfl

theorem fullAddr_eq_append (N b μ k_r : ℕ) (hasCtrl : Bool) :
    fullAddr N b μ k_r hasCtrl = qAddr N b μ k_r hasCtrl ++ rAddr N b μ k_r hasCtrl := rfl

theorem cleanAncs_eq_ofFn (N b μ k_r : ℕ) (hasCtrl : Bool) :
    cleanAncs N b μ k_r hasCtrl = List.ofFn (ancWire N b μ k_r hasCtrl) := rfl

theorem mem_selReserved_iff (N b μ k_r : ℕ) (hasCtrl : Bool)
    (w : Fin (width N b μ k_r hasCtrl)) :
    w ∈ selReserved N b μ k_r hasCtrl ↔
      w.val < quotientBits N k_r ∨ ancStart N b μ k_r ≤ w.val := by
  simp [selReserved]

theorem mem_copyReserved_iff (N b μ k_r : ℕ) (hasCtrl : Bool)
    (w : Fin (width N b μ k_r hasCtrl)) :
    w ∈ copyReserved N b μ k_r hasCtrl ↔
      (rStart N k_r ≤ w.val ∧ w.val < outStart N k_r) ∨
      (ancStart N b μ k_r ≤ w.val ∧ w.val < ancStart N b μ k_r + (k_r - 1)) := by
  simp [copyReserved]

end QromLayout

theorem fBit_eq_dite {N b : ℕ} (f : Fin N → (Fin b → Bool)) (x t : ℕ) :
    fBit f x t = if hx : x < N then if ht : t < b then f ⟨x, hx⟩ ⟨t, ht⟩ else false else false :=
  rfl

theorem cBit_eq_xor {N b : ℕ} (f : Fin N → (Fin b → Bool)) (k_r q l t : ℕ) :
    cBit f k_r q l t = (fBit f (q * 2 ^ k_r + l) t ^^ fBit f (q * 2 ^ k_r) t) := rfl

theorem loadedMask_zero {N b : ℕ} (f : Fin N → (Fin b → Bool)) (μ k_r q l j : ℕ) :
    loadedMask f μ k_r 0 q l j = false := rfl

theorem loadedMask_succ {N b : ℕ} (f : Fin N → (Fin b → Bool)) (μ k_r s q l j : ℕ) :
    loadedMask f μ k_r (s + 1) q l j =
      if j < packetLen b μ s then cBit f k_r q l (s * μ + j) else false := rfl

theorem selOutTargets_eq_map {N b : ℕ} (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ) (hasCtrl : Bool)
    (s q : ℕ) :
    selOutTargets f μ k_r hasCtrl s q =
      ((List.finRange b).filter fun t ↦
        decide (s * μ ≤ t.val ∧ t.val < s * μ + packetLen b μ s) &&
          fBit f (q * 2 ^ k_r) t.val).map (QromLayout.outWire N b μ k_r hasCtrl) := rfl

theorem selDirtyTargets_eq_flatMap (N b μ k_r : ℕ) (hasCtrl : Bool)
    (prevMask nextMask : ℕ → ℕ → Bool) :
    selDirtyTargets N b μ k_r hasCtrl prevMask nextMask =
      (List.finRange (2 ^ k_r - 1)).flatMap fun l' ↦
        (List.finRange μ).filterMap fun j ↦
          if prevMask (l'.val + 1) j.val ^^ nextMask (l'.val + 1) j.val then
            some (QromLayout.dirtyWire N b μ k_r hasCtrl (l'.val + 1) (by omega)
              (by have := l'.isLt; omega) j.val j.isLt)
          else none := rfl

theorem selBody_eq_cnotList {N b : ℕ} (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ) (hasCtrl : Bool)
    (s q : ℕ) (w : Fin (QromLayout.width N b μ k_r hasCtrl)) :
    selBody f μ k_r hasCtrl s q w =
      cnotList w (selOutTargets f μ k_r hasCtrl s q ++
        selDirtyTargets N b μ k_r hasCtrl (loadedMask f μ k_r s q)
          (loadedMask f μ k_r (s + 1) q)) := rfl

theorem runSel_false (N b μ k_r : ℕ)
    (body : ℕ → Fin (QromLayout.width N b μ k_r false) →
      AdaptiveCircuit (QromLayout.width N b μ k_r false)) :
    runSel N b μ k_r false body =
      uncontrolledUnaryIter 0 (numBlocks N k_r)
        (QromLayout.qAddr N b μ k_r false) (QromLayout.cleanAncs N b μ k_r false) body := rfl

theorem runSel_true (N b μ k_r : ℕ)
    (body : ℕ → Fin (QromLayout.width N b μ k_r true) →
      AdaptiveCircuit (QromLayout.width N b μ k_r true)) :
    runSel N b μ k_r true body =
      controlledUnaryIter 0 (numBlocks N k_r) (QromLayout.ctrlWire N b μ k_r)
        (QromLayout.qAddr N b μ k_r true) (QromLayout.cleanAncs N b μ k_r true) body := rfl

theorem copyPairs_of_mem (N b μ k_r : ℕ) (hasCtrl : Bool) (s r : ℕ) (hr1 : 1 ≤ r)
    (hr2 : r < 2 ^ k_r) :
    copyPairs N b μ k_r hasCtrl s r =
      (List.finRange (packetLen b μ s)).map fun j ↦
        (QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 j.val (by
          have := j.isLt; unfold packetLen at this; omega),
         QromLayout.outWire N b μ k_r hasCtrl ⟨s * μ + j.val, by
          have := j.isLt; unfold packetLen at this; omega⟩) := by
  unfold copyPairs
  simp only [hr1, hr2, and_self, ↓reduceDIte]

theorem copyBody_eq_toffoliList (N b μ k_r : ℕ) (hasCtrl : Bool) (s r : ℕ)
    (w : Fin (QromLayout.width N b μ k_r hasCtrl)) :
    copyBody N b μ k_r hasCtrl s r w = toffoliList w (copyPairs N b μ k_r hasCtrl s r) := rfl

theorem restoreTargets_eq_map (N b μ k_r : ℕ) (hasCtrl : Bool) (j : ℕ) :
    restoreTargets N b μ k_r hasCtrl j =
      ((List.finRange b).filter fun t ↦ decide (t.val % μ = j)).map
        (QromLayout.outWire N b μ k_r hasCtrl) := rfl

theorem restoreTmpWire_eq_ancWire (N b μ k_r : ℕ) (hasCtrl : Bool) (hkr : 1 ≤ k_r) :
    restoreTmpWire N b μ k_r hasCtrl hkr =
      QromLayout.ancWire N b μ k_r hasCtrl ⟨k_r - 1, by unfold cleanAncillaCount; omega⟩ := rfl

theorem val_restoreTmpWire (N b μ k_r : ℕ) (hasCtrl : Bool) (hkr : 1 ≤ k_r) :
    (restoreTmpWire N b μ k_r hasCtrl hkr).val = QromLayout.ancStart N b μ k_r + (k_r - 1) := rfl

theorem restoreCopyBody_of_mem (N b μ k_r : ℕ) (hasCtrl : Bool) (hkr : 1 ≤ k_r) (r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r < 2 ^ k_r) (w : Fin (QromLayout.width N b μ k_r hasCtrl)) :
    restoreCopyBody N b μ k_r hasCtrl hkr r w =
      let tmp := restoreTmpWire N b μ k_r hasCtrl hkr
      (List.finRange (min μ b)).flatMap fun j ↦
        let d := QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 j.val (by
          have := j.isLt; omega)
        if h : w ≠ d ∧ w ≠ tmp ∧ d ≠ tmp then
          tempAndFanout w d tmp (restoreTargets N b μ k_r hasCtrl j.val) h.1 h.2.1 h.2.2
        else [] := by
  unfold restoreCopyBody
  simp only [hr1, hr2, and_self, ↓reduceDIte]

theorem restoreCircuit_eq_append {N b : ℕ} (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ)
    (hasCtrl : Bool) (hkr : 1 ≤ k_r) :
    restoreCircuit f μ k_r hasCtrl hkr =
      runSel N b μ k_r hasCtrl (selUnloadBody f μ k_r hasCtrl) ++
        restoreCopy N b μ k_r hasCtrl hkr := rfl

theorem bitPacketQromCircuit_eq_append {N b : ℕ} (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ)
    (hasCtrl : Bool) (hkr : 1 ≤ k_r) :
    bitPacketQromCircuit f μ k_r hasCtrl hkr =
      loadPhasesCircuit f μ k_r hasCtrl ++ restoreCircuit f μ k_r hasCtrl hkr := rfl

end Papers.arxiv_2605_20334
