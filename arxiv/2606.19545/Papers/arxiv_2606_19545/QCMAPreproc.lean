/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, "Complexity of
   detecting large coefficients in the Pauli basis", arXiv:2606.19545,
   https://arxiv.org/abs/2606.19545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19545.QCMASimProb
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Polynomial-Time Preprocessor for `LPCBounded ∈ PromiseQCMA` (`Prop 4.1`)

Defines the paired instance-plus-witness encoding `LPCWithWitness` / `encLPCWithWitness`, the
dyadic threshold precision `qcmaKPrec` and numerator `qcmaThresholdM`, the validity checks
`checkCircuitWF`, `checkEpsValid`, and `checkPauliNonTriv`, and the flat read-only classical flag
vector `qcmaFlagBits` matching `SimLayout`. Proves exact matching (`simFlagsMatch_of_qcmaFlagBits`)
and polynomial-time computability (`computableInPolyTime_qcmaFlagBits`).
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib.Quantum Turing.MultiTapeTM

/-! ### Elementary `List.getD` helpers -/

private theorem getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getD_of_ge {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private theorem getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [getD_of_lt _ _ (by simp; omega), List.getElem_append_left hi, getD_of_lt _ _ hi]

private theorem getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases h2 : i - l₁.length < l₂.length
  · rw [getD_of_lt _ _ (by simp; omega), List.getElem_append_right hi, getD_of_lt _ _ h2]
  · rw [getD_of_ge _ _ (by simp; omega), getD_of_ge _ _ (by omega)]

private theorem getD_flatMap_const_len {α β : Type*} {l : List α} {f : α → List β} {c : ℕ}
    (hc : ∀ a ∈ l, (f a).length = c) (d : β) {s r : ℕ} (hs : s < l.length) (hr : r < c) :
    (l.flatMap f).getD (s * c + r) d = (f l[s]).getD r d := by
  induction l generalizing s with
  | nil => simp at hs
  | cons a l ih =>
    rw [List.flatMap_cons]
    have ha : (f a).length = c := hc a List.mem_cons_self
    cases s with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact getD_append_left _ _ d (by omega)
    | succ s =>
      have hge : (f a).length ≤ (s + 1) * c + r := by
        rw [ha, Nat.add_mul, Nat.one_mul]; omega
      rw [getD_append_right _ _ d hge, ha,
        show (s + 1) * c + r - c = s * c + r by rw [Nat.add_mul, Nat.one_mul]; omega]
      exact ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (by simpa using hs)

/-! ### Explicit polynomial-time combinators -/

private theorem cpt_not {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => !f x) enc encBool :=
  (ComputableInPolyTime.of_finite not (encIn := encBool) (encOut := encBool)).comp hf

private theorem cpt_and {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x && g x) enc encBool :=
  (ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 && p.2)
    (encIn := encPair encBool encBool) (encOut := encBool)).comp (hf.prod hg)

private theorem cpt_or {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x || g x) enc encBool :=
  (ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 || p.2)
    (encIn := encPair encBool encBool) (encOut := encBool)).comp (hf.prod hg)

private theorem cpt_ite_bool {α : Type} {enc : α ↪ List Bool} {c t e : α → Bool}
    (hc : ComputableInPolyTime c enc encBool) (ht : ComputableInPolyTime t enc encBool)
    (he : ComputableInPolyTime e enc encBool) :
    ComputableInPolyTime (fun x => if c x then t x else e x) enc encBool :=
  (ComputableInPolyTime.of_finite (fun p : Bool × Bool × Bool => if p.1 then p.2.1 else p.2.2)
    (encIn := encPair encBool (encPair encBool encBool)) (encOut := encBool)).comp
    (hc.prod (ht.prod he))

private theorem cpt_unary_lt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) enc encBool :=
  ComputableInPolyTime.unary_lt.comp (hf.prod hg)

private theorem cpt_unary_le {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) enc encBool :=
  ComputableInPolyTime.unary_le.comp (hf.prod hg)

private theorem cpt_unary_eq {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) enc encBool :=
  (ComputableInPolyTime.unary_beq hf hg).of_enc_eq fun x =>
    congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))

private theorem cpt_unary_add {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => f x + g x) enc encUnary :=
  ComputableInPolyTime.unary_add.comp (hf.prod hg)

private theorem cpt_unary_mul {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => f x * g x) enc encUnary :=
  ComputableInPolyTime.unary_mul.comp (hf.prod hg)

theorem computableInPolyTime_poly_eval (q : Polynomial ℕ) :
    ComputableInPolyTime (fun n : ℕ => q.eval n) encUnary encUnary := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simpa only [Polynomial.eval_add] using cpt_unary_add h₁ h₂
  | monomial d c =>
    simpa only [Polynomial.eval_monomial] using
      cpt_unary_mul (ComputableInPolyTime.const c) (ComputableInPolyTime.unary_pow d)

/-! ### Instance-plus-witness domain and length bounds -/

/-- Paired `(I, w)` carrying an `LPC` instance `I` and a classical witness of length
`2 * |encLPCInstance I| + 1`. -/
abbrev LPCWithWitness :=
  Σ I : LPCInstance, Fin (2 * (encLPCInstance I).length + 1) → Bool

/-- Concatenated bit-string encoding of `LPCWithWitness`: `encLPCInstance I ++ List.ofFn w`, which
has exact length `3 * |encLPCInstance I| + 1` and is therefore self-delimiting. -/
def encLPCWithWitness : LPCWithWitness ↪ List Bool where
  toFun x := encLPCInstance x.1 ++ List.ofFn x.2
  inj' x y h := by
    rcases x with ⟨I₁, w₁⟩
    rcases y with ⟨I₂, w₂⟩
    have hlen : (encLPCInstance I₁ ++ List.ofFn w₁).length =
        (encLPCInstance I₂ ++ List.ofFn w₂).length := congrArg List.length h
    simp only [List.length_append, List.length_ofFn] at hlen
    have hIlen : (encLPCInstance I₁).length = (encLPCInstance I₂).length := by omega
    have hIenc : encLPCInstance I₁ = encLPCInstance I₂ := by
      have htake := congrArg (List.take (encLPCInstance I₁).length) h
      rw [List.take_left' rfl, hIlen, List.take_left' rfl] at htake
      exact htake
    have hI : I₁ = I₂ := encLPCInstance.injective hIenc
    subst hI
    have hw : List.ofFn w₁ = List.ofFn w₂ := List.append_cancel_left h
    exact Sigma.ext rfl (heq_of_eq (List.ofFn_injective hw))

theorem encLPCWithWitness_apply (x : LPCWithWitness) :
    encLPCWithWitness x = encLPCInstance x.1 ++ List.ofFn x.2 := by rfl

theorem length_encLPCWithWitness (x : LPCWithWitness) :
    (encLPCWithWitness x).length = 3 * (encLPCInstance x.1).length + 1 := by
  rw [encLPCWithWitness_apply, List.length_append, List.length_ofFn]
  omega

theorem length_circuit_le_instance (I : LPCInstance) :
    (encStatePrepCircuit I.circuit).length ≤ (encLPCInstance I).length := by
  simpa only [encLPCInstance_apply] using
    length_le_encPair_left encStatePrepCircuit encRat (I.circuit, I.eps)

theorem totalQubits_le_encStatePrepCircuit (C : StatePrepCircuit) :
    C.totalQubits ≤ (encStatePrepCircuit C).length := by
  rw [encStatePrepCircuit_apply, length_encPair, length_encPair]
  dsimp only
  rw [encUnary_apply, encUnary_apply, List.length_replicate, List.length_replicate]
  change C.outQubits + C.auxQubits ≤ _
  omega

theorem gates_length_le_encStatePrepCircuit (C : StatePrepCircuit) :
    C.gates.length ≤ (encStatePrepCircuit C).length := by
  have hg := length_le_length_encList encGateCode C.gates
  rw [encStatePrepCircuit_apply, length_encPair, length_encPair]
  dsimp only
  rw [encUnary_apply, encUnary_apply, List.length_replicate, List.length_replicate]
  omega

theorem outQubits_le_instance (I : LPCInstance) :
    I.circuit.outQubits ≤ (encLPCInstance I).length := by
  have h1 : I.circuit.outQubits + I.circuit.auxQubits ≤ (encStatePrepCircuit I.circuit).length :=
    totalQubits_le_encStatePrepCircuit I.circuit
  have h2 := length_circuit_le_instance I
  omega

theorem totalQubits_le_instance (I : LPCInstance) :
    I.circuit.totalQubits ≤ (encLPCInstance I).length :=
  (totalQubits_le_encStatePrepCircuit I.circuit).trans (length_circuit_le_instance I)

theorem gates_length_le_instance (I : LPCInstance) :
    I.circuit.gates.length ≤ (encLPCInstance I).length :=
  (gates_length_le_encStatePrepCircuit I.circuit).trans (length_circuit_le_instance I)

theorem poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add h₁ h₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

private theorem computableInPolyTime_lpcWithWitness_inst :
    ComputableInPolyTime (fun x : LPCWithWitness => x.1) encLPCWithWitness encLPCInstance := by
  have hraw : ComputableInPolyTime (fun x : LPCWithWitness => encLPCWithWitness x)
      encLPCWithWitness encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun x : LPCWithWitness => (encLPCWithWitness x).length / 3)
      encLPCWithWitness encUnary :=
    (ComputableInPolyTime.unary_div_const 3).comp (ComputableInPolyTime.length_bits.comp hraw)
  exact (ComputableInPolyTime.bitsTakeWithInput hraw hn).of_enc_eq fun x => by
    change encLPCInstance x.1 =
      (encLPCWithWitness x).take ((encLPCWithWitness x).length / 3)
    rw [length_encLPCWithWitness, encLPCWithWitness_apply,
      show (3 * (encLPCInstance x.1).length + 1) / 3 = (encLPCInstance x.1).length by omega,
      List.take_left' rfl]

private theorem computableInPolyTime_lpcWithWitness_wit :
    ComputableInPolyTime (fun x : LPCWithWitness => List.ofFn x.2) encLPCWithWitness encBits := by
  have hraw : ComputableInPolyTime (fun x : LPCWithWitness => encLPCWithWitness x)
      encLPCWithWitness encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun x : LPCWithWitness => (encLPCWithWitness x).length / 3)
      encLPCWithWitness encUnary :=
    (ComputableInPolyTime.unary_div_const 3).comp (ComputableInPolyTime.length_bits.comp hraw)
  exact (ComputableInPolyTime.bitsDropWithInput hraw hn).of_enc_eq fun x => by
    change List.ofFn x.2 =
      (encLPCWithWitness x).drop ((encLPCWithWitness x).length / 3)
    rw [length_encLPCWithWitness, encLPCWithWitness_apply,
      show (3 * (encLPCInstance x.1).length + 1) / 3 = (encLPCInstance x.1).length by omega,
      List.drop_left' rfl]

/-! ### Dyadic precision, threshold `M`, and validity checks -/

/-- Dyadic coin bit-precision `kPrec(n) = size(16 * (q(n) + 1)) + 2`, ensuring
`64 * (q(n) + 1) < 2 ^ kPrec(n)`. -/
@[expose] def qcmaKPrec (q : Polynomial ℕ) (n : ℕ) : ℕ :=
  Nat.size (16 * (q.eval n + 1)) + 2

theorem two_le_qcmaKPrec (q : Polynomial ℕ) (n : ℕ) : 2 ≤ qcmaKPrec q n := by
  unfold qcmaKPrec; omega

theorem sixtyfour_mul_lt_two_pow_qcmaKPrec (q : Polynomial ℕ) (n : ℕ) :
    64 * (q.eval n + 1) < 2 ^ qcmaKPrec q n := by
  unfold qcmaKPrec
  have hlt := Nat.lt_size_self (16 * (q.eval n + 1))
  rw [Nat.pow_add]
  omega

/-- Integer dyadic threshold `M = ⌊2^(kPrec - 1) * (4 den - 3 |num|) / (4 den)⌋`, approximating
`2^kPrec * (1 / 2 - 3 ε / 8)` from below. -/
@[expose] def qcmaThresholdM (q : Polynomial ℕ) (n : ℕ) (eps : ℚ) : ℕ :=
  (2 ^ (qcmaKPrec q n - 1) * (4 * eps.den - 3 * eps.num.natAbs)) / (4 * eps.den)

theorem qcmaThresholdM_bounds (q : Polynomial ℕ) (n : ℕ) {eps : ℚ}
    (hpos : (0 : ℚ) < eps) (hle1 : eps ≤ 1) :
    qcmaThresholdM q n eps < 2 ^ qcmaKPrec q n ∧
    ((qcmaThresholdM q n eps : ℝ) / ((2 ^ qcmaKPrec q n : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) - 3 * (eps : ℝ) / 8 ∧
    (1 / 2 : ℝ) - 3 * (eps : ℝ) / 8 - (((2 ^ qcmaKPrec q n : ℕ) : ℝ)⁻¹) <
      ((qcmaThresholdM q n eps : ℝ) / ((2 ^ qcmaKPrec q n : ℕ) : ℝ)) := by
  have hden_pos : 0 < eps.den := eps.pos
  have hnum_pos : 0 < eps.num := Rat.num_pos.mpr hpos
  have hnum_eq : (eps.num.natAbs : ℤ) = eps.num := Int.natAbs_of_nonneg hnum_pos.le
  have hnum_le_den : eps.num.natAbs ≤ eps.den := by
    have hq : (eps.num : ℚ) / (eps.den : ℚ) ≤ 1 := by rwa [Rat.num_div_den]
    have hden_q : (0 : ℚ) < (eps.den : ℚ) := by exact_mod_cast hden_pos
    have hnum_le : (eps.num : ℚ) ≤ (eps.den : ℚ) := (div_le_one hden_q).mp hq
    have hnum_z : eps.num ≤ (eps.den : ℤ) := by exact_mod_cast hnum_le
    omega
  have hk2 : 2 ≤ qcmaKPrec q n := two_le_qcmaKPrec q n
  have hpow_eq : 2 ^ qcmaKPrec q n = 2 * 2 ^ (qcmaKPrec q n - 1) := by
    conv_lhs => rw [show qcmaKPrec q n = (qcmaKPrec q n - 1) + 1 by omega, Nat.pow_succ]
    omega
  have hM_lt_half : qcmaThresholdM q n eps < 2 ^ (qcmaKPrec q n - 1) := by
    unfold qcmaThresholdM
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * eps.den)]
    have hlt : 4 * eps.den - 3 * eps.num.natAbs < 4 * eps.den := by omega
    have hpow_pos : 0 < 2 ^ (qcmaKPrec q n - 1) := Nat.pos_of_ne_zero (by positivity)
    exact Nat.mul_lt_mul_of_pos_left hlt hpow_pos
  have hM_lt : qcmaThresholdM q n eps < 2 ^ qcmaKPrec q n := by omega
  have heps_eq : (eps : ℝ) = (eps.num.natAbs : ℝ) / (eps.den : ℝ) := by
    rw [Rat.cast_def]
    conv_lhs => rw [← hnum_eq]
    rw [Int.cast_natCast]
  have hmul_le : qcmaThresholdM q n eps * (4 * eps.den) ≤
      2 ^ (qcmaKPrec q n - 1) * (4 * eps.den - 3 * eps.num.natAbs) :=
    Nat.div_mul_le_self _ _
  have hlt_mul : 2 ^ (qcmaKPrec q n - 1) * (4 * eps.den - 3 * eps.num.natAbs) <
      (qcmaThresholdM q n eps + 1) * (4 * eps.den) := by
    have h := Nat.lt_div_mul_add (a := 2 ^ (qcmaKPrec q n - 1) * (4 * eps.den - 3 * eps.num.natAbs))
      (b := 4 * eps.den) (by omega)
    unfold qcmaThresholdM
    linarith
  have hsub_cast : ((4 * eps.den - 3 * eps.num.natAbs : ℕ) : ℝ) =
      4 * (eps.den : ℝ) - 3 * (eps.num.natAbs : ℝ) := by
    have hle : 3 * eps.num.natAbs ≤ 4 * eps.den := by omega
    rw [Nat.cast_sub hle]; push_cast; ring
  have hmul_le_r : (qcmaThresholdM q n eps : ℝ) * (4 * (eps.den : ℝ)) ≤
      ((2 ^ (qcmaKPrec q n - 1) : ℕ) : ℝ) * (4 * (eps.den : ℝ) - 3 * (eps.num.natAbs : ℝ)) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hmul_le
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hsub_cast, Nat.cast_ofNat] at h
    exact h
  have hlt_mul_r : ((2 ^ (qcmaKPrec q n - 1) : ℕ) : ℝ) *
      (4 * (eps.den : ℝ) - 3 * (eps.num.natAbs : ℝ)) <
      ((qcmaThresholdM q n eps : ℝ) + 1) * (4 * (eps.den : ℝ)) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hlt_mul
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hsub_cast, Nat.cast_one,
      Nat.cast_ofNat] at h
    exact h
  have hpow_r : ((2 ^ qcmaKPrec q n : ℕ) : ℝ) = 2 * ((2 ^ (qcmaKPrec q n - 1) : ℕ) : ℝ) := by
    exact_mod_cast hpow_eq
  have hden_r : (0 : ℝ) < (eps.den : ℝ) := by exact_mod_cast hden_pos
  have hpow_pos : (0 : ℝ) < ((2 ^ (qcmaKPrec q n - 1) : ℕ) : ℝ) := by positivity
  refine ⟨hM_lt, ?_, ?_⟩
  · rw [heps_eq, hpow_r]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((2 ^ (qcmaKPrec q n - 1) : ℕ) : ℝ))]
    have hdiv : ((1 / 2 : ℝ) - 3 * ((eps.num.natAbs : ℝ) / (eps.den : ℝ)) / 8) *
        (2 * ((2 ^ (qcmaKPrec q n - 1) : ℕ) : ℝ)) * (4 * (eps.den : ℝ)) =
        ((2 ^ (qcmaKPrec q n - 1) : ℕ) : ℝ) * (4 * (eps.den : ℝ) - 3 * (eps.num.natAbs : ℝ)) := by
      field_simp; ring
    nlinarith
  · rw [heps_eq, hpow_r]
    have hdenom : (0 : ℝ) < 2 * ((2 ^ (qcmaKPrec q n - 1) : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ hdenom]
    have hdiv : ((1 / 2 : ℝ) - 3 * ((eps.num.natAbs : ℝ) / (eps.den : ℝ)) / 8 -
        (2 * ((2 ^ (qcmaKPrec q n - 1) : ℕ) : ℝ))⁻¹) *
        (2 * ((2 ^ (qcmaKPrec q n - 1) : ℕ) : ℝ)) * (4 * (eps.den : ℝ)) =
        ((2 ^ (qcmaKPrec q n - 1) : ℕ) : ℝ) * (4 * (eps.den : ℝ) - 3 * (eps.num.natAbs : ℝ)) -
          4 * (eps.den : ℝ) := by
      field_simp; ring
    nlinarith

/-- Decidable check for `GateCode.WellFormed W g` written with polynomial-time primitives. -/
@[expose] def checkGateWF (W : ℕ) (g : GateCode) : Bool :=
  let t := g.2.1
  let cs := g.2.2
  if g.1 then
    decide (t < W) && decide (cs.length = 0)
  else
    decide (t < W) && decide (cs.length ≤ 2) &&
    (decide (cs.length < 1) || (decide (cs.getD 0 0 < W) && !(decide (cs.getD 0 0 = t)))) &&
    (decide (cs.length < 2) ||
      (decide (cs.getD 1 0 < W) && !(decide (cs.getD 1 0 = t)) &&
       !(decide (cs.getD 1 0 = cs.getD 0 0))))

theorem checkGateWF_eq_true_iff (W : ℕ) (g : GateCode) :
    checkGateWF W g = true ↔ g.WellFormed W := by
  rcases g with ⟨h, t, cs⟩
  cases h
  · match cs with
    | [] => simp [checkGateWF, GateCode.WellFormed]
    | [c] =>
      simp only [checkGateWF, GateCode.WellFormed, List.length_singleton, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true,
        forall_eq_or_imp, forall_eq, List.getD, List.getElem?_cons_zero, Option.getD_some,
        Bool.false_eq_true, ↓reduceIte]
      grind
    | [c₁, c₂] =>
      simp only [checkGateWF, GateCode.WellFormed, List.length_cons, List.length_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Bool.false_eq_true,
        ↓reduceIte]
      grind
    | c₁ :: c₂ :: c₃ :: cs =>
      simp only [checkGateWF, GateCode.WellFormed, List.length_cons, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> intro h <;> omega
  · simp [checkGateWF, GateCode.WellFormed]

/-- Decidable check for `C.WellFormed` using `List.all`. -/
@[expose] def checkCircuitWF (C : StatePrepCircuit) : Bool :=
  C.gates.all (checkGateWF C.totalQubits)

theorem checkCircuitWF_eq_true_iff (C : StatePrepCircuit) :
    checkCircuitWF C = true ↔ C.WellFormed := by
  rw [checkCircuitWF, List.all_eq_true, StatePrepCircuit.wellFormed_iff]
  exact forall₂_congr fun g _ => checkGateWF_eq_true_iff C.totalQubits g

/-- Decidable check for `0 < I.eps ≤ 1` and `1 ≤ q(|encStatePrepCircuit I.circuit|) · I.eps`. -/
@[expose] def checkEpsValid (q : Polynomial ℕ) (I : LPCInstance) : Bool :=
  !(decide (I.eps.num < 0)) &&
  decide (0 < I.eps.num.natAbs) &&
  decide (I.eps.num.natAbs ≤ I.eps.den) &&
  decide (I.eps.den ≤ q.eval (encStatePrepCircuit I.circuit).length * I.eps.num.natAbs)

theorem checkEpsValid_eq_true_iff (q : Polynomial ℕ) (I : LPCInstance) :
    checkEpsValid q I = true ↔
      (0 : ℚ) < I.eps ∧ I.eps ≤ 1 ∧
      (1 : ℝ) ≤ ((q.eval (encStatePrepCircuit I.circuit).length : ℕ) : ℝ) * (I.eps : ℝ) := by
  simp only [checkEpsValid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  have hden_pos : 0 < I.eps.den := I.eps.pos
  constructor
  · rintro ⟨⟨⟨hnn, hna⟩, hle⟩, hbd⟩
    have hnum_pos : 0 < I.eps.num := by omega
    have hnum_eq : (I.eps.num.natAbs : ℤ) = I.eps.num := Int.natAbs_of_nonneg hnum_pos.le
    have hpos : (0 : ℚ) < I.eps := Rat.num_pos.mp hnum_pos
    have hle1 : I.eps ≤ 1 := by
      rw [← Rat.num_div_den I.eps, div_le_one (by exact_mod_cast hden_pos : (0 : ℚ) < I.eps.den)]
      have hnum_le : I.eps.num ≤ (I.eps.den : ℤ) := by omega
      exact_mod_cast hnum_le
    have hinv :
        (1 : ℝ) ≤ ((q.eval (encStatePrepCircuit I.circuit).length : ℕ) : ℝ) * (I.eps : ℝ) := by
      have heps : (I.eps : ℝ) = (I.eps.num.natAbs : ℝ) / (I.eps.den : ℝ) := by
        rw [Rat.cast_def]
        conv_lhs => rw [← hnum_eq]
        rw [Int.cast_natCast]
      rw [heps, mul_div_assoc', one_le_div (by exact_mod_cast hden_pos : (0 : ℝ) < I.eps.den)]
      exact_mod_cast hbd
    exact ⟨hpos, hle1, hinv⟩
  · rintro ⟨hpos, hle1, hinv⟩
    have hnum_pos : 0 < I.eps.num := Rat.num_pos.mpr hpos
    have hnum_eq : (I.eps.num.natAbs : ℤ) = I.eps.num := Int.natAbs_of_nonneg hnum_pos.le
    have hle : I.eps.num.natAbs ≤ I.eps.den := by
      have hq : (I.eps.num : ℚ) / (I.eps.den : ℚ) ≤ 1 := by rwa [Rat.num_div_den]
      have hnum_le : (I.eps.num : ℚ) ≤ (I.eps.den : ℚ) :=
        (div_le_one (by exact_mod_cast hden_pos : (0 : ℚ) < I.eps.den)).mp hq
      have hnum_z : I.eps.num ≤ (I.eps.den : ℤ) := by exact_mod_cast hnum_le
      omega
    have hbd : I.eps.den ≤ q.eval (encStatePrepCircuit I.circuit).length * I.eps.num.natAbs := by
      have heps : (I.eps : ℝ) = (I.eps.num.natAbs : ℝ) / (I.eps.den : ℝ) := by
        rw [Rat.cast_def]
        conv_lhs => rw [← hnum_eq]
        rw [Int.cast_natCast]
      rw [heps, mul_div_assoc', one_le_div (by exact_mod_cast hden_pos : (0 : ℝ) < I.eps.den)]
        at hinv
      exact_mod_cast hinv
    exact ⟨⟨⟨by omega, by omega⟩, hle⟩, hbd⟩

/-- Decode a Pauli string `P : PauliString m` from witness bits `w` (2 bits per output qubit,
starting at index `1`). -/
@[expose] def decodePauli (m : ℕ) (w : List Bool) : PauliString m :=
  fun i =>
    match w.getD (2 * i.val + 1) false, w.getD (2 * i.val + 2) false with
    | false, false => .I
    | false, true => .Z
    | true, false => .X
    | true, true => .Y

/-- Encode `(signBit, P)` into a witness bit vector of length `2 * n + 1`. -/
@[expose] def encodeWitness {m n : ℕ} (signBit : Bool) (P : PauliString m) :
    Fin (2 * n + 1) → Bool :=
  fun k =>
    if k.val = 0 then signBit
    else
      let i := (k.val - 1) / 2
      if hi : i < m then
        if (k.val - 1) % 2 = 0 then
          decide (P ⟨i, hi⟩ = .X ∨ P ⟨i, hi⟩ = .Y)
        else
          decide (P ⟨i, hi⟩ = .Y ∨ P ⟨i, hi⟩ = .Z)
      else false

theorem decodePauli_encodeWitness {m n : ℕ} (hmn : m ≤ n) (signBit : Bool)
    (P : PauliString m) :
    (List.ofFn (encodeWitness (n := n) signBit P)).getD 0 false = signBit ∧
    decodePauli m (List.ofFn (encodeWitness (n := n) signBit P)) = P := by
  constructor
  · rw [getD_of_lt _ _ (by simp), List.getElem_ofFn]
    simp [encodeWitness]
  · funext i
    have h1 : 2 * i.val + 1 < (List.ofFn (encodeWitness (n := n) signBit P)).length := by
      simp only [List.length_ofFn]; omega
    have h2 : 2 * i.val + 2 < (List.ofFn (encodeWitness (n := n) signBit P)).length := by
      simp only [List.length_ofFn]; omega
    dsimp only [decodePauli]
    rw [getD_of_lt _ _ h1, getD_of_lt _ _ h2, List.getElem_ofFn, List.getElem_ofFn]
    dsimp only [encodeWitness]
    have hm1 : (2 * i.val + 1 - 1) / 2 = i.val := by omega
    have hr1 : (2 * i.val + 1 - 1) % 2 = 0 := by omega
    have hm2 : (2 * i.val + 2 - 1) / 2 = i.val := by omega
    have hr2 : (2 * i.val + 2 - 1) % 2 = 1 := by omega
    simp only [Nat.succ_ne_zero, ↓reduceIte, hm1, hm2, hr1, hr2, i.isLt, ↓reduceDIte, one_ne_zero]
    cases P i <;> rfl

/-- Check whether `decodePauli m w ≠ pauliIdentity m`. -/
@[expose] def checkPauliNonTriv (m : ℕ) (w : List Bool) : Bool :=
  (List.range m).any fun i => w.getD (2 * i + 1) false || w.getD (2 * i + 2) false

theorem checkPauliNonTriv_eq_true_iff (m : ℕ) (w : List Bool) :
    checkPauliNonTriv m w = true ↔ decodePauli m w ≠ pauliIdentity m := by
  simp only [checkPauliNonTriv, List.any_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨i, hi, hne⟩ heq
    have hi' := congrFun heq ⟨i, hi⟩
    rw [pauliIdentity_apply] at hi'
    dsimp only [decodePauli] at hi'
    rcases hne with h1 | h2
    · rw [h1] at hi'
      cases h2 : w.getD (2 * i + 2) false <;> rw [h2] at hi' <;> simp at hi'
    · rw [h2] at hi'
      cases h1 : w.getD (2 * i + 1) false <;> rw [h1] at hi' <;> simp at hi'
  · intro hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨i.val, i.isLt, ?_⟩
    rw [pauliIdentity_apply] at hi
    dsimp only [decodePauli] at hi
    cases h1 : w.getD (2 * i.val + 1) false <;> cases h2 : w.getD (2 * i.val + 2) false
    · rw [h1, h2] at hi; exact absurd rfl hi
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

/-! ### Flat flag vector in exact `SimLayout` wire order -/

/-- Slot flags for gate slot `s` in exact `SimLayout.slotBase s` order:
`[hasC1, hasC2] ++ hFlags ++ c1Flags ++ c2Flags ++ tFlags`. -/
@[expose] def slotFlagBits (n : ℕ) (C : StatePrepCircuit) (s : ℕ) : List Bool :=
  let hasG := decide (s < C.gates.length)
  let g := C.gates.getD s (false, 0, [])
  let isH := hasG && g.1 && decide (g.2.2.length = 0)
  let isCl := hasG && !g.1
  [isCl && decide (1 ≤ g.2.2.length), isCl && decide (2 ≤ g.2.2.length)] ++
  ((List.range n).map fun i => isH && decide (i = g.2.1)) ++
  ((List.range n).map fun i => isCl && decide (1 ≤ g.2.2.length) && decide (g.2.2.getD 0 0 = i)) ++
  ((List.range n).map fun i => isCl && decide (2 ≤ g.2.2.length) && decide (g.2.2.getD 1 0 = i)) ++
  ((List.range n).map fun i => isCl && decide (i = g.2.1))

theorem length_slotFlagBits (n : ℕ) (C : StatePrepCircuit) (s : ℕ) :
    (slotFlagBits n C s).length = slotFlagStride n := by
  simp only [slotFlagBits, slotFlagStride_eq, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  omega

/-- Full read-only classical flag vector emitted by the preprocessor in exact `SimLayout` wire
order (`valid`, `sign`, `pSdag`, `pH`, `pPar`, `mBit`, and `n` gate slots). -/
@[expose] def qcmaFlagBits (q : Polynomial ℕ) (I : LPCInstance) (w : List Bool) : List Bool :=
  let n := (encLPCInstance I).length
  let k := qcmaKPrec q n
  let M := qcmaThresholdM q n I.eps
  let valid :=
    checkCircuitWF I.circuit && checkEpsValid q I && checkPauliNonTriv I.circuit.outQubits w
  let signBit := w.getD 0 false
  [valid, signBit] ++
  ((List.range n).map fun i =>
    decide (i < I.circuit.outQubits) &&
      (w.getD (2 * i + 1) false && w.getD (2 * i + 2) false)) ++
  ((List.range n).map fun i =>
    decide (i < I.circuit.outQubits) && w.getD (2 * i + 1) false) ++
  ((List.range n).map fun i =>
    decide (i < I.circuit.outQubits) &&
      (w.getD (2 * i + 1) false || w.getD (2 * i + 2) false)) ++
  ((List.range k).map fun b => M.bits.getD b false) ++
  ((List.range n).flatMap fun s => slotFlagBits n I.circuit s)

theorem qcmaFlagBits_getD_valid (q : Polynomial ℕ) (I : LPCInstance) (w : List Bool) :
    (qcmaFlagBits q I w).getD 0 false =
      (checkCircuitWF I.circuit && checkEpsValid q I &&
        checkPauliNonTriv I.circuit.outQubits w) := by
  simp [qcmaFlagBits]

theorem qcmaFlagBits_getD_sign (q : Polynomial ℕ) (I : LPCInstance) (w : List Bool) :
    (qcmaFlagBits q I w).getD 1 false = w.getD 0 false := by
  simp [qcmaFlagBits]

/-- When the read-only flag wires of `X₀` hold `qcmaFlagBits q I w` and the `valid` bit is `true`,
they satisfy `SimFlagsMatch L X₀ I.circuit (decodePauli I.circuit.outQubits w) (w.getD 0 false) M`.
-/
theorem simFlagsMatch_of_qcmaFlagBits (q : Polynomial ℕ) (I : LPCInstance) (w : List Bool)
    {L : SimLayout}
    (hn : L.n = (encLPCInstance I).length)
    (hk : L.kPrec = qcmaKPrec q (encLPCInstance I).length)
    (X₀ : Fin L.width → Bool)
    (hflags : ∀ j < numSimFlags L.n L.kPrec,
      readBit X₀ (L.flagBase + j) = (qcmaFlagBits q I w).getD j false)
    (hvalid : (qcmaFlagBits q I w).getD 0 false = true) :
    SimFlagsMatch L X₀ I.circuit (decodePauli I.circuit.outQubits w) (w.getD 0 false)
      (qcmaThresholdM q (encLPCInstance I).length I.eps) := by
  set n := (encLPCInstance I).length
  set k := qcmaKPrec q n
  set M := qcmaThresholdM q n I.eps
  set P := decodePauli I.circuit.outQubits w
  set b0 := [checkCircuitWF I.circuit && checkEpsValid q I &&
      checkPauliNonTriv I.circuit.outQubits w, w.getD 0 false]
  set b1 := (List.range n).map fun i =>
    decide (i < I.circuit.outQubits) && (w.getD (2 * i + 1) false && w.getD (2 * i + 2) false)
  set b2 := (List.range n).map fun i =>
    decide (i < I.circuit.outQubits) && w.getD (2 * i + 1) false
  set b3 := (List.range n).map fun i =>
    decide (i < I.circuit.outQubits) && (w.getD (2 * i + 1) false || w.getD (2 * i + 2) false)
  set b4 := (List.range k).map fun b => M.bits.getD b false
  set b5 := (List.range n).flatMap fun s => slotFlagBits n I.circuit s
  have hfl_eq : qcmaFlagBits q I w = ((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5 := rfl
  have hl0 : b0.length = 2 := rfl
  have hl1 : b1.length = n := by simp [b1]
  have hl2 : b2.length = n := by simp [b2]
  have hl3 : b3.length = n := by simp [b3]
  have hl4 : b4.length = k := by simp [b4]
  have hnum : numSimFlags L.n L.kPrec = 2 + 3 * n + k + n * (4 * n + 2) := by
    rw [hn, hk]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hflags 0 (by rw [hnum]; omega)
    rw [SimLayout.validWire_eq, show L.flagBase = L.flagBase + 0 by omega, h, hvalid]
  · have h := hflags 1 (by rw [hnum]; omega)
    rw [SimLayout.signWire_eq, h, qcmaFlagBits_getD_sign]
  · intro i hi
    have hi' : i < n := by omega
    refine ⟨?_, ?_, ?_⟩
    · have h := hflags (2 + i) (by rw [hnum]; omega)
      rw [show L.pSdagWire i = L.flagBase + (2 + i) by rw [SimLayout.pSdagWire_eq]; omega,
        h, hfl_eq]
      rw [getD_append_left _ _ _ (by simp [hl0, hl1, hl2, hl3, hl4]; omega),
        getD_append_left _ _ _ (by simp [hl0, hl1, hl2, hl3]; omega),
        getD_append_left _ _ _ (by simp [hl0, hl1, hl2]; omega),
        getD_append_left _ _ _ (by simp [hl0, hl1]; omega),
        getD_append_right _ _ _ (by omega), hl0, show 2 + i - 2 = i by omega,
        getD_of_lt _ _ (by omega)]
      simp only [b1, List.getElem_map, List.getElem_range]
      by_cases hio : i < I.circuit.outQubits
      · simp only [hio, decide_true, Bool.true_and, ↓reduceDIte, P, decodePauli]
        cases w.getD (2 * i + 1) false <;> cases w.getD (2 * i + 2) false <;> rfl
      · simp [hio]
    · have h := hflags (2 + n + i) (by rw [hnum]; omega)
      rw [show L.pHWire i = L.flagBase + (2 + n + i) by rw [SimLayout.pHWire_eq, hn]; omega,
        h, hfl_eq]
      rw [getD_append_left _ _ _ (by simp [hl0, hl1, hl2, hl3, hl4]; omega),
        getD_append_left _ _ _ (by simp [hl0, hl1, hl2, hl3]; omega),
        getD_append_left _ _ _ (by simp [hl0, hl1, hl2]; omega),
        getD_append_right _ _ _ (by simp [hl0, hl1]),
        show (b0 ++ b1).length = 2 + n by simp [hl0, hl1],
        show 2 + n + i - (2 + n) = i by omega, getD_of_lt _ _ (by omega)]
      simp only [b2, List.getElem_map, List.getElem_range]
      by_cases hio : i < I.circuit.outQubits
      · simp only [hio, decide_true, Bool.true_and, ↓reduceDIte, P, decodePauli]
        cases w.getD (2 * i + 1) false <;> cases w.getD (2 * i + 2) false <;> rfl
      · simp [hio]
    · have h := hflags (2 + 2 * n + i) (by rw [hnum]; omega)
      rw [show L.pParWire i = L.flagBase + (2 + 2 * n + i) by
        rw [SimLayout.pParWire_eq, hn]; omega, h, hfl_eq]
      rw [getD_append_left _ _ _ (by simp [hl0, hl1, hl2, hl3, hl4]; omega),
        getD_append_left _ _ _ (by simp [hl0, hl1, hl2, hl3]; omega),
        getD_append_right _ _ _ (by simp [hl0, hl1, hl2]; omega),
        show ((b0 ++ b1) ++ b2).length = 2 + 2 * n by simp [hl0, hl1, hl2]; omega,
        show 2 + 2 * n + i - (2 + 2 * n) = i by omega, getD_of_lt _ _ (by omega)]
      simp only [b3, List.getElem_map, List.getElem_range]
      by_cases hio : i < I.circuit.outQubits
      · simp only [hio, decide_true, Bool.true_and, ↓reduceDIte, P, decodePauli]
        cases w.getD (2 * i + 1) false <;> cases w.getD (2 * i + 2) false <;> rfl
      · simp [hio]
  · intro b hb
    have hb' : b < k := by omega
    have h := hflags (2 + 3 * n + b) (by rw [hnum]; omega)
    rw [show L.mBitWire b = L.flagBase + (2 + 3 * n + b) by
      rw [SimLayout.mBitWire_eq, hn]; omega, h, hfl_eq]
    rw [getD_append_left _ _ _ (by simp [hl0, hl1, hl2, hl3, hl4]; omega),
      getD_append_right _ _ _ (by simp [hl0, hl1, hl2, hl3]; omega),
      show (((b0 ++ b1) ++ b2) ++ b3).length = 2 + 3 * n by simp [hl0, hl1, hl2, hl3]; omega,
      show 2 + 3 * n + b - (2 + 3 * n) = b by omega, getD_of_lt _ _ (by omega)]
    simp only [b4, List.getElem_map, List.getElem_range]
    exact BinarySub.bits_getD M b
  · intro s hs
    have hs' : s < n := by omega
    have hslot (r : ℕ) (hr : r < 4 * n + 2) :
        readBit X₀ (L.slotBase s + r) = (slotFlagBits n I.circuit s).getD r false := by
      have hmul : (s + 1) * (4 * n + 2) ≤ n * (4 * n + 2) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hidx : 2 + 3 * n + k + (s * (4 * n + 2) + r) < numSimFlags L.n L.kPrec := by
        rw [hnum]; omega
      have h := hflags (2 + 3 * n + k + (s * (4 * n + 2) + r)) hidx
      have hw : L.slotBase s + r =
          L.flagBase + (2 + 3 * n + k + (s * (4 * n + 2) + r)) := by
        rw [SimLayout.slotBase_eq, slotFlagStride_eq, hn, hk]; omega
      rw [hw, h, hfl_eq, getD_append_right _ _ _ (by simp [hl0, hl1, hl2, hl3, hl4]; omega)]
      have hpref : ((((b0 ++ b1) ++ b2) ++ b3) ++ b4).length = 2 + 3 * n + k := by
        simp [hl0, hl1, hl2, hl3, hl4]; omega
      rw [hpref, show 2 + 3 * n + k + (s * (4 * n + 2) + r) - (2 + 3 * n + k) =
        s * (4 * n + 2) + r by omega]
      have hfm := getD_flatMap_const_len (l := List.range n)
        (f := fun s => slotFlagBits n I.circuit s) (c := 4 * n + 2)
        (fun a _ => length_slotFlagBits n I.circuit a) false (s := s) (r := r) (by simp [hs']) hr
      simpa [b5] using hfm
    have hslot_get :
        let hasG := decide (s < I.circuit.gates.length)
        let g := I.circuit.gates.getD s (false, 0, [])
        let isH := hasG && g.1 && decide (g.2.2.length = 0)
        let isCl := hasG && !g.1
        readBit X₀ (L.hasC1Wire s) = (isCl && decide (1 ≤ g.2.2.length)) ∧
        readBit X₀ (L.hasC2Wire s) = (isCl && decide (2 ≤ g.2.2.length)) ∧
        (∀ i < L.n, readBit X₀ (L.hFlagWire s i) = (isH && decide (i = g.2.1))) ∧
        (∀ i < L.n, readBit X₀ (L.c1FlagWire s i) =
          (isCl && decide (1 ≤ g.2.2.length) && decide (g.2.2.getD 0 0 = i))) ∧
        (∀ i < L.n, readBit X₀ (L.c2FlagWire s i) =
          (isCl && decide (2 ≤ g.2.2.length) && decide (g.2.2.getD 1 0 = i))) ∧
        (∀ i < L.n, readBit X₀ (L.tFlagWire s i) = (isCl && decide (i = g.2.1))) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [SimLayout.hasC1Wire_eq, slotFlagBits] using hslot 0 (by omega)
      · simpa [SimLayout.hasC2Wire_eq, slotFlagBits] using hslot 1 (by omega)
      · intro i hi
        have h := hslot (2 + i) (by omega)
        rw [show L.hFlagWire s i = L.slotBase s + (2 + i) by rw [SimLayout.hFlagWire_eq]; omega, h]
        unfold slotFlagBits
        rw [getD_append_left _ _ _ (by simp; omega), getD_append_left _ _ _ (by simp; omega),
          getD_append_left _ _ _ (by simp; omega), getD_append_right _ _ _ (by simp),
          show ([_, _] : List Bool).length = 2 from rfl, show 2 + i - 2 = i by omega,
          getD_of_lt _ _ (by simp; omega)]
        simp
      · intro i hi
        have h := hslot (2 + n + i) (by omega)
        rw [show L.c1FlagWire s i = L.slotBase s + (2 + n + i) by
          rw [SimLayout.c1FlagWire_eq, hn]; omega, h]
        unfold slotFlagBits
        rw [getD_append_left _ _ _ (by simp; omega), getD_append_left _ _ _ (by simp; omega),
          getD_append_right _ _ _ (by simp; omega),
          show ([_, _] ++ _).length = 2 + n by simp; omega,
          show 2 + n + i - (2 + n) = i by omega, getD_of_lt _ _ (by simp; omega)]
        simp
      · intro i hi
        have h := hslot (2 + 2 * n + i) (by omega)
        rw [show L.c2FlagWire s i = L.slotBase s + (2 + 2 * n + i) by
          rw [SimLayout.c2FlagWire_eq, hn]; omega, h]
        unfold slotFlagBits
        rw [getD_append_left _ _ _ (by simp; omega), getD_append_right _ _ _ (by simp; omega),
          show (([_, _] ++ _) ++ _).length = 2 + 2 * n by simp; omega,
          show 2 + 2 * n + i - (2 + 2 * n) = i by omega, getD_of_lt _ _ (by simp; omega)]
        simp
      · intro i hi
        have h := hslot (2 + 3 * n + i) (by omega)
        rw [show L.tFlagWire s i = L.slotBase s + (2 + 3 * n + i) by
          rw [SimLayout.tFlagWire_eq, hn]; omega, h]
        unfold slotFlagBits
        rw [getD_append_right _ _ _ (by simp; omega),
          show ((([_, _] ++ _) ++ _) ++ _).length = 2 + 3 * n by simp; omega,
          show 2 + 3 * n + i - (2 + 3 * n) = i by omega, getD_of_lt _ _ (by simp; omega)]
        simp
    obtain ⟨hh1, hh2, hhH, hhC1, hhC2, hhT⟩ := hslot_get
    by_cases hsg : s < I.circuit.gates.length
    · rw [List.getElem?_eq_getElem hsg]
      have hgetD : I.circuit.gates.getD s (false, 0, []) = I.circuit.gates[s] :=
        getD_of_lt _ _ hsg
      simp only [hsg, decide_true, Bool.true_and, hgetD] at hh1 hh2 hhH hhC1 hhC2 hhT
      rcases hgs_eq : I.circuit.gates[s] with ⟨isH, t, cs⟩
      simp only [hgs_eq] at hh1 hh2 hhH hhC1 hhC2 hhT
      cases isH
      · simp only [Bool.not_false, Bool.false_and, Bool.true_and] at hh1 hh2 hhH hhC1 hhC2 hhT
        refine ⟨hh1, hh2, hhH, fun i hi => ?_, fun i hi => ?_, hhT⟩
        · rw [hhC1 i hi]
          by_cases h1 : 1 ≤ cs.length
          · have h0 : cs.getD 0 0 = cs.getD 0 L.n := by
              rw [getD_of_lt _ _ (by omega), getD_of_lt _ _ (by omega)]
            rw [h0]
            simp [h1]
          · simp [h1]
        · rw [hhC2 i hi]
          by_cases h2 : 2 ≤ cs.length
          · have h1 : cs.getD 1 0 = cs.getD 1 L.n := by
              rw [getD_of_lt _ _ (by omega), getD_of_lt _ _ (by omega)]
            rw [h1]
            simp [h2]
          · simp [h2]
      · cases cs with
        | nil =>
          simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_and,
            Bool.true_and] at hh1 hh2 hhH hhC1 hhC2 hhT
          exact ⟨hh1, hh2, hhH, hhC1, hhC2, hhT⟩
        | cons c cs' =>
          simp only [List.length_cons, Nat.succ_ne_zero, decide_false, Bool.not_true,
            Bool.false_and, Bool.and_false] at hh1 hh2 hhH hhC1 hhC2 hhT
          exact ⟨hh1, hh2, hhH, hhC1, hhC2, hhT⟩
    · rw [List.getElem?_eq_none (by omega)]
      simp only [hsg, decide_false, Bool.false_and] at hh1 hh2 hhH hhC1 hhC2 hhT
      exact ⟨hh1, hh2, hhH, hhC1, hhC2, hhT⟩

/-! ### Polynomial-time computability of `qcmaFlagBits` -/

theorem computableInPolyTime_qcmaKPrec (q : Polynomial ℕ) :
    ComputableInPolyTime (qcmaKPrec q) encUnary encUnary := by
  unfold qcmaKPrec
  have hq := computableInPolyTime_poly_eval q
  have h1 := cpt_unary_mul (ComputableInPolyTime.const 16)
    (cpt_unary_add hq (ComputableInPolyTime.const 1))
  have h2 := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp h1)
  exact cpt_unary_add h2 (ComputableInPolyTime.const 2)

private theorem computableInPolyTime_rat_num_neg :
    ComputableInPolyTime (fun r : ℚ => decide (r.num < 0)) encRat encBool := by
  have hpair : ComputableInPolyTime (fun r : ℚ => (r.num, r.den))
      encRat (encPair encIntBin encNat) :=
    ComputableInPolyTime.of_eq fun r => (encRat_apply r).symm
  have hnumBits : ComputableInPolyTime (fun r : ℚ => encIntBin r.num) encRat encBits :=
    ComputableInPolyTime.encoding_comp ((ComputableInPolyTime.fst encIntBin encNat).comp hpair)
  exact (ComputableInPolyTime.bitsGetDWithInput hnumBits (ComputableInPolyTime.const 0)
    false).of_enc_eq fun r => by simp [encIntBin_apply]

private theorem computableInPolyTime_rat_num_natAbs :
    ComputableInPolyTime (fun r : ℚ => r.num.natAbs) encRat encNat := by
  have hpair : ComputableInPolyTime (fun r : ℚ => (r.num, r.den))
      encRat (encPair encIntBin encNat) :=
    ComputableInPolyTime.of_eq fun r => (encRat_apply r).symm
  have hnumBits : ComputableInPolyTime (fun r : ℚ => encIntBin r.num) encRat encBits :=
    ComputableInPolyTime.encoding_comp ((ComputableInPolyTime.fst encIntBin encNat).comp hpair)
  exact (ComputableInPolyTime.bitsDropWithInput hnumBits (ComputableInPolyTime.const 1)).of_enc_eq
    fun r => by simp [encIntBin_apply, encNat_apply]

private theorem computableInPolyTime_rat_den :
    ComputableInPolyTime (fun r : ℚ => r.den) encRat encNat := by
  have hpair : ComputableInPolyTime (fun r : ℚ => (r.num, r.den))
      encRat (encPair encIntBin encNat) :=
    ComputableInPolyTime.of_eq fun r => (encRat_apply r).symm
  exact (ComputableInPolyTime.snd encIntBin encNat).comp hpair

private theorem computableInPolyTime_qcmaThresholdM (q : Polynomial ℕ) :
    ComputableInPolyTime (fun I : LPCInstance => qcmaThresholdM q (encLPCInstance I).length I.eps)
      encLPCInstance encNat := by
  unfold qcmaThresholdM
  have hn : ComputableInPolyTime (fun I : LPCInstance => (encLPCInstance I).length)
      encLPCInstance encUnary := ComputableInPolyTime.encoding_length encLPCInstance
  have hk1 : ComputableInPolyTime (fun I : LPCInstance => qcmaKPrec q (encLPCInstance I).length - 1)
      encLPCInstance encUnary :=
    ComputableInPolyTime.unary_sub' ((computableInPolyTime_qcmaKPrec q).comp hn)
      (ComputableInPolyTime.const 1)
  have hpow : ComputableInPolyTime
      (fun I : LPCInstance => 2 ^ (qcmaKPrec q (encLPCInstance I).length - 1))
      encLPCInstance encNat :=
    ComputableInPolyTime.binary_two_pow.comp hk1
  have hden : ComputableInPolyTime (fun I : LPCInstance => I.eps.den) encLPCInstance encNat :=
    computableInPolyTime_rat_den.comp computableInPolyTime_LPCInstance_eps
  have hna : ComputableInPolyTime (fun I : LPCInstance => I.eps.num.natAbs)
      encLPCInstance encNat :=
    computableInPolyTime_rat_num_natAbs.comp computableInPolyTime_LPCInstance_eps
  have h4den : ComputableInPolyTime (fun I : LPCInstance => 4 * I.eps.den) encLPCInstance encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hden
  have h3na : ComputableInPolyTime (fun I : LPCInstance => 3 * I.eps.num.natAbs)
      encLPCInstance encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hna
  have hsub : ComputableInPolyTime (fun I : LPCInstance => 4 * I.eps.den - 3 * I.eps.num.natAbs)
      encLPCInstance encNat :=
    ComputableInPolyTime.binary_sub' h4den h3na
  have hnum : ComputableInPolyTime
      (fun I : LPCInstance =>
        2 ^ (qcmaKPrec q (encLPCInstance I).length - 1) * (4 * I.eps.den - 3 * I.eps.num.natAbs))
      encLPCInstance encNat :=
    ComputableInPolyTime.binary_mul' hpow hsub
  exact ComputableInPolyTime.binary_div' hnum h4den

private theorem computableInPolyTime_checkGateWF :
    ComputableInPolyTime (fun p : ℕ × GateCode => checkGateWF p.1 p.2)
      (encPair encUnary encGateCode) encBool := by
  have hW : ComputableInPolyTime (fun p : ℕ × GateCode => p.1)
      (encPair encUnary encGateCode) encUnary := ComputableInPolyTime.fst _ _
  have hg : ComputableInPolyTime (fun p : ℕ × GateCode => p.2)
      (encPair encUnary encGateCode) encGateCode := ComputableInPolyTime.snd _ _
  have hflag := hg.fst'
  have ht := hg.snd'.fst'
  have hcs := hg.snd'.snd'
  have hlen := (ComputableInPolyTime.length_list encUnary).comp hcs
  have hc0 := ComputableInPolyTime.listGetDWithInput hcs (ComputableInPolyTime.const 0) 0
  have hc1 := ComputableInPolyTime.listGetDWithInput hcs (ComputableInPolyTime.const 1) 0
  have htlt := cpt_unary_lt ht hW
  have hlen0 := cpt_unary_eq hlen (ComputableInPolyTime.const 0)
  have hlen2 := cpt_unary_le hlen (ComputableInPolyTime.const 2)
  have hlenlt1 := cpt_unary_lt hlen (ComputableInPolyTime.const 1)
  have hlenlt2 := cpt_unary_lt hlen (ComputableInPolyTime.const 2)
  have hc0lt := cpt_unary_lt hc0 hW
  have hc1lt := cpt_unary_lt hc1 hW
  have hc0t := cpt_unary_eq hc0 ht
  have hc1t := cpt_unary_eq hc1 ht
  have hc10 := cpt_unary_eq hc1 hc0
  unfold checkGateWF
  exact cpt_ite_bool hflag (cpt_and htlt hlen0)
    (cpt_and (cpt_and (cpt_and htlt hlen2) (cpt_or hlenlt1 (cpt_and hc0lt (cpt_not hc0t))))
      (cpt_or hlenlt2 (cpt_and (cpt_and hc1lt (cpt_not hc1t)) (cpt_not hc10))))

private theorem computableInPolyTime_checkCircuitWF :
    ComputableInPolyTime checkCircuitWF encStatePrepCircuit encBool := by
  unfold checkCircuitWF
  have hgates := computableInPolyTime_StatePrepCircuit_gates
  have htot : ComputableInPolyTime StatePrepCircuit.totalQubits encStatePrepCircuit encUnary :=
    cpt_unary_add computableInPolyTime_StatePrepCircuit_outQubits
      computableInPolyTime_StatePrepCircuit_auxQubits
  exact ComputableInPolyTime.allWithInput hgates
    (computableInPolyTime_checkGateWF.comp
      ((htot.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))

private theorem computableInPolyTime_checkEpsValid (q : Polynomial ℕ) :
    ComputableInPolyTime (checkEpsValid q) encLPCInstance encBool := by
  unfold checkEpsValid
  have hneg : ComputableInPolyTime (fun I : LPCInstance => decide (I.eps.num < 0))
      encLPCInstance encBool :=
    computableInPolyTime_rat_num_neg.comp computableInPolyTime_LPCInstance_eps
  have hna : ComputableInPolyTime (fun I : LPCInstance => I.eps.num.natAbs)
      encLPCInstance encNat :=
    computableInPolyTime_rat_num_natAbs.comp computableInPolyTime_LPCInstance_eps
  have hden : ComputableInPolyTime (fun I : LPCInstance => I.eps.den) encLPCInstance encNat :=
    computableInPolyTime_rat_den.comp computableInPolyTime_LPCInstance_eps
  have hclen : ComputableInPolyTime (fun I : LPCInstance => (encStatePrepCircuit I.circuit).length)
      encLPCInstance encUnary :=
    (ComputableInPolyTime.encoding_length encStatePrepCircuit).comp
      computableInPolyTime_LPCInstance_circuit
  have hqbin : ComputableInPolyTime
      (fun I : LPCInstance => q.eval (encStatePrepCircuit I.circuit).length)
      encLPCInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((computableInPolyTime_poly_eval q).comp hclen)
  have hprod := ComputableInPolyTime.binary_mul' hqbin hna
  have hpos := ComputableInPolyTime.binary_lt.comp ((ComputableInPolyTime.const 0).prod hna)
  have hle1 := ComputableInPolyTime.binary_le' hna hden
  have hbd := ComputableInPolyTime.binary_le' hden hprod
  exact cpt_and (cpt_and (cpt_and (cpt_not hneg) hpos) hle1) hbd

private theorem computableInPolyTime_slotFlagBits :
    ComputableInPolyTime
      (fun p : LPCInstance × ℕ => slotFlagBits (encLPCInstance p.1).length p.1.circuit p.2)
      (encPair encLPCInstance encUnary) encBits := by
  let encP := encPair encLPCInstance encUnary
  have hI : ComputableInPolyTime (fun p : LPCInstance × ℕ => p.1) encP encLPCInstance :=
    ComputableInPolyTime.fst _ _
  have hn : ComputableInPolyTime (fun p : LPCInstance × ℕ => (encLPCInstance p.1).length)
      encP encUnary := (ComputableInPolyTime.encoding_length encLPCInstance).comp hI
  have hC : ComputableInPolyTime (fun p : LPCInstance × ℕ => p.1.circuit)
      encP encStatePrepCircuit := computableInPolyTime_LPCInstance_circuit.comp hI
  have hs : ComputableInPolyTime (fun p : LPCInstance × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hgates := computableInPolyTime_StatePrepCircuit_gates.comp hC
  have hg := ComputableInPolyTime.listGetDWithInput hgates hs (false, 0, [])
  have hgl := (ComputableInPolyTime.length_list encGateCode).comp hgates
  have hhasG := cpt_unary_lt hs hgl
  have hg1 := hg.fst'
  have hgt := hg.snd'.fst'
  have hgcs := hg.snd'.snd'
  have hgcslen := (ComputableInPolyTime.length_list encUnary).comp hgcs
  have hc0 := ComputableInPolyTime.listGetDWithInput hgcs (ComputableInPolyTime.const 0) 0
  have hc1 := ComputableInPolyTime.listGetDWithInput hgcs (ComputableInPolyTime.const 1) 0
  have hcs0 := cpt_unary_eq hgcslen (ComputableInPolyTime.const 0)
  have hisH := cpt_and (cpt_and hhasG hg1) hcs0
  have hisCl := cpt_and hhasG (cpt_not hg1)
  have h1le := cpt_unary_le (ComputableInPolyTime.const 1) hgcslen
  have h2le := cpt_unary_le (ComputableInPolyTime.const 2) hgcslen
  have hpair2 : ComputableInPolyTime
      (fun p : LPCInstance × ℕ =>
        [ (decide (p.2 < p.1.circuit.gates.length) &&
            !(p.1.circuit.gates.getD p.2 (false, 0, [])).1) &&
            decide (1 ≤ (p.1.circuit.gates.getD p.2 (false, 0, [])).2.2.length)
        , (decide (p.2 < p.1.circuit.gates.length) &&
            !(p.1.circuit.gates.getD p.2 (false, 0, [])).1) &&
            decide (2 ≤ (p.1.circuit.gates.getD p.2 (false, 0, [])).2.2.length) ])
      encP encBits :=
    (ComputableInPolyTime.of_finite (fun p : Bool × Bool => [p.1, p.2])
      (encIn := encPair encBool encBool) (encOut := encBits)).comp
      ((cpt_and hisCl h1le).prod (cpt_and hisCl h2le))
  have hrange := ComputableInPolyTime.range.comp hn
  have hf1 := ComputableInPolyTime.fst encP encUnary
  have hf2 := ComputableInPolyTime.snd encP encUnary
  have hmapH : ComputableInPolyTime
      (fun p : LPCInstance × ℕ => (List.range (encLPCInstance p.1).length).map fun i =>
        (decide (p.2 < p.1.circuit.gates.length) && (p.1.circuit.gates.getD p.2 (false, 0, [])).1 &&
          decide ((p.1.circuit.gates.getD p.2 (false, 0, [])).2.2.length = 0)) &&
          decide (i = (p.1.circuit.gates.getD p.2 (false, 0, [])).2.1))
      encP encBits :=
    ComputableInPolyTime.mapToBitsWithInput hrange
      (cpt_and (hisH.comp hf1) (cpt_unary_eq hf2 (hgt.comp hf1)))
  have hmapC1 : ComputableInPolyTime
      (fun p : LPCInstance × ℕ => (List.range (encLPCInstance p.1).length).map fun i =>
        (decide (p.2 < p.1.circuit.gates.length) &&
          !(p.1.circuit.gates.getD p.2 (false, 0, [])).1) &&
          decide (1 ≤ (p.1.circuit.gates.getD p.2 (false, 0, [])).2.2.length) &&
          decide ((p.1.circuit.gates.getD p.2 (false, 0, [])).2.2.getD 0 0 = i))
      encP encBits :=
    ComputableInPolyTime.mapToBitsWithInput hrange
      (cpt_and (cpt_and (hisCl.comp hf1) (h1le.comp hf1)) (cpt_unary_eq (hc0.comp hf1) hf2))
  have hmapC2 : ComputableInPolyTime
      (fun p : LPCInstance × ℕ => (List.range (encLPCInstance p.1).length).map fun i =>
        (decide (p.2 < p.1.circuit.gates.length) &&
          !(p.1.circuit.gates.getD p.2 (false, 0, [])).1) &&
          decide (2 ≤ (p.1.circuit.gates.getD p.2 (false, 0, [])).2.2.length) &&
          decide ((p.1.circuit.gates.getD p.2 (false, 0, [])).2.2.getD 1 0 = i))
      encP encBits :=
    ComputableInPolyTime.mapToBitsWithInput hrange
      (cpt_and (cpt_and (hisCl.comp hf1) (h2le.comp hf1)) (cpt_unary_eq (hc1.comp hf1) hf2))
  have hmapT : ComputableInPolyTime
      (fun p : LPCInstance × ℕ => (List.range (encLPCInstance p.1).length).map fun i =>
        (decide (p.2 < p.1.circuit.gates.length) &&
          !(p.1.circuit.gates.getD p.2 (false, 0, [])).1) &&
          decide (i = (p.1.circuit.gates.getD p.2 (false, 0, [])).2.1))
      encP encBits :=
    ComputableInPolyTime.mapToBitsWithInput hrange
      (cpt_and (hisCl.comp hf1) (cpt_unary_eq hf2 (hgt.comp hf1)))
  unfold slotFlagBits
  exact (((hpair2.bitsAppend hmapH).bitsAppend hmapC1).bitsAppend hmapC2).bitsAppend hmapT

private theorem cpt_qcma_head (q : Polynomial ℕ) :
    ComputableInPolyTime
      (fun x : LPCWithWitness =>
        [checkCircuitWF x.1.circuit && checkEpsValid q x.1 &&
          checkPauliNonTriv x.1.circuit.outQubits (List.ofFn x.2),
         (List.ofFn x.2).getD 0 false])
      encLPCWithWitness encBits := by
  have hI : ComputableInPolyTime (fun x : LPCWithWitness => x.1)
      encLPCWithWitness encLPCInstance := computableInPolyTime_lpcWithWitness_inst
  have hw : ComputableInPolyTime (fun x : LPCWithWitness => List.ofFn x.2)
      encLPCWithWitness encBits := computableInPolyTime_lpcWithWitness_wit
  have hC : ComputableInPolyTime (fun x : LPCWithWitness => x.1.circuit)
      encLPCWithWitness encStatePrepCircuit := computableInPolyTime_LPCInstance_circuit.comp hI
  have hout : ComputableInPolyTime (fun x : LPCWithWitness => x.1.circuit.outQubits)
      encLPCWithWitness encUnary := computableInPolyTime_StatePrepCircuit_outQubits.comp hC
  have hw1 : ComputableInPolyTime (fun p : LPCWithWitness × ℕ => List.ofFn p.1.2)
      (encPair encLPCWithWitness encUnary) encBits :=
    hw.comp (ComputableInPolyTime.fst encLPCWithWitness encUnary)
  have hf2 : ComputableInPolyTime (fun p : LPCWithWitness × ℕ => p.2)
      (encPair encLPCWithWitness encUnary) encUnary :=
    ComputableInPolyTime.snd encLPCWithWitness encUnary
  have h2i1 : ComputableInPolyTime (fun p : LPCWithWitness × ℕ => 2 * p.2 + 1)
      (encPair encLPCWithWitness encUnary) encUnary :=
    cpt_unary_add (cpt_unary_mul (ComputableInPolyTime.const 2) hf2) (ComputableInPolyTime.const 1)
  have h2i2 : ComputableInPolyTime (fun p : LPCWithWitness × ℕ => 2 * p.2 + 2)
      (encPair encLPCWithWitness encUnary) encUnary :=
    cpt_unary_add (cpt_unary_mul (ComputableInPolyTime.const 2) hf2) (ComputableInPolyTime.const 2)
  have hwa : ComputableInPolyTime
      (fun p : LPCWithWitness × ℕ => (List.ofFn p.1.2).getD (2 * p.2 + 1) false)
      (encPair encLPCWithWitness encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hw1 h2i1 false
  have hwb : ComputableInPolyTime
      (fun p : LPCWithWitness × ℕ => (List.ofFn p.1.2).getD (2 * p.2 + 2) false)
      (encPair encLPCWithWitness encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hw1 h2i2 false
  have hnt : ComputableInPolyTime
      (fun x : LPCWithWitness => checkPauliNonTriv x.1.circuit.outQubits (List.ofFn x.2))
      encLPCWithWitness encBool := by
    unfold checkPauliNonTriv
    exact ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hout) (cpt_or hwa hwb)
  have hwf : ComputableInPolyTime (fun x : LPCWithWitness => checkCircuitWF x.1.circuit)
      encLPCWithWitness encBool := computableInPolyTime_checkCircuitWF.comp hC
  have heps : ComputableInPolyTime (fun x : LPCWithWitness => checkEpsValid q x.1)
      encLPCWithWitness encBool := (computableInPolyTime_checkEpsValid q).comp hI
  have hvalid : ComputableInPolyTime
      (fun x : LPCWithWitness =>
        checkCircuitWF x.1.circuit && checkEpsValid q x.1 &&
          checkPauliNonTriv x.1.circuit.outQubits (List.ofFn x.2))
      encLPCWithWitness encBool := cpt_and (cpt_and hwf heps) hnt
  have hsign : ComputableInPolyTime (fun x : LPCWithWitness => (List.ofFn x.2).getD 0 false)
      encLPCWithWitness encBool :=
    ComputableInPolyTime.bitsGetDWithInput hw (ComputableInPolyTime.const 0) false
  exact (ComputableInPolyTime.of_finite (fun p : Bool × Bool => [p.1, p.2])
    (encIn := encPair encBool encBool) (encOut := encBits)).comp (hvalid.prod hsign)

private theorem cpt_qcma_pauliFlags :
    ComputableInPolyTime
      (fun x : LPCWithWitness =>
        ((List.range (encLPCInstance x.1).length).map fun i =>
          decide (i < x.1.circuit.outQubits) &&
            ((List.ofFn x.2).getD (2 * i + 1) false && (List.ofFn x.2).getD (2 * i + 2) false)) ++
        ((List.range (encLPCInstance x.1).length).map fun i =>
          decide (i < x.1.circuit.outQubits) && (List.ofFn x.2).getD (2 * i + 1) false) ++
        ((List.range (encLPCInstance x.1).length).map fun i =>
          decide (i < x.1.circuit.outQubits) &&
            ((List.ofFn x.2).getD (2 * i + 1) false || (List.ofFn x.2).getD (2 * i + 2) false)))
      encLPCWithWitness encBits := by
  have hI := computableInPolyTime_lpcWithWitness_inst
  have hw := computableInPolyTime_lpcWithWitness_wit
  have hC : ComputableInPolyTime (fun x : LPCWithWitness => x.1.circuit)
      encLPCWithWitness encStatePrepCircuit := computableInPolyTime_LPCInstance_circuit.comp hI
  have hout : ComputableInPolyTime (fun x : LPCWithWitness => x.1.circuit.outQubits)
      encLPCWithWitness encUnary := computableInPolyTime_StatePrepCircuit_outQubits.comp hC
  have hn : ComputableInPolyTime (fun x : LPCWithWitness => (encLPCInstance x.1).length)
      encLPCWithWitness encUnary := (ComputableInPolyTime.encoding_length encLPCInstance).comp hI
  have hrangeN : ComputableInPolyTime
      (fun x : LPCWithWitness => List.range (encLPCInstance x.1).length)
      encLPCWithWitness (encList encUnary) := ComputableInPolyTime.range.comp hn
  have hf1 := ComputableInPolyTime.fst encLPCWithWitness encUnary
  have hf2 : ComputableInPolyTime (fun p : LPCWithWitness × ℕ => p.2)
      (encPair encLPCWithWitness encUnary) encUnary :=
    ComputableInPolyTime.snd encLPCWithWitness encUnary
  have hout1 : ComputableInPolyTime (fun p : LPCWithWitness × ℕ => p.1.1.circuit.outQubits)
      (encPair encLPCWithWitness encUnary) encUnary := hout.comp hf1
  have hw1 : ComputableInPolyTime (fun p : LPCWithWitness × ℕ => List.ofFn p.1.2)
      (encPair encLPCWithWitness encUnary) encBits := hw.comp hf1
  have h2i1 : ComputableInPolyTime (fun p : LPCWithWitness × ℕ => 2 * p.2 + 1)
      (encPair encLPCWithWitness encUnary) encUnary :=
    cpt_unary_add (cpt_unary_mul (ComputableInPolyTime.const 2) hf2) (ComputableInPolyTime.const 1)
  have h2i2 : ComputableInPolyTime (fun p : LPCWithWitness × ℕ => 2 * p.2 + 2)
      (encPair encLPCWithWitness encUnary) encUnary :=
    cpt_unary_add (cpt_unary_mul (ComputableInPolyTime.const 2) hf2) (ComputableInPolyTime.const 2)
  have hwa : ComputableInPolyTime
      (fun p : LPCWithWitness × ℕ => (List.ofFn p.1.2).getD (2 * p.2 + 1) false)
      (encPair encLPCWithWitness encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hw1 h2i1 false
  have hwb : ComputableInPolyTime
      (fun p : LPCWithWitness × ℕ => (List.ofFn p.1.2).getD (2 * p.2 + 2) false)
      (encPair encLPCWithWitness encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hw1 h2i2 false
  have hltOut : ComputableInPolyTime
      (fun p : LPCWithWitness × ℕ => decide (p.2 < p.1.1.circuit.outQubits))
      (encPair encLPCWithWitness encUnary) encBool := cpt_unary_lt hf2 hout1
  have hb1 := ComputableInPolyTime.mapToBitsWithInput
    (f := fun (x : LPCWithWitness) (i : ℕ) =>
      decide (i < x.1.circuit.outQubits) &&
        ((List.ofFn x.2).getD (2 * i + 1) false && (List.ofFn x.2).getD (2 * i + 2) false))
    hrangeN (cpt_and hltOut (cpt_and hwa hwb))
  have hb2 := ComputableInPolyTime.mapToBitsWithInput
    (f := fun (x : LPCWithWitness) (i : ℕ) =>
      decide (i < x.1.circuit.outQubits) && (List.ofFn x.2).getD (2 * i + 1) false)
    hrangeN (cpt_and hltOut hwa)
  have hb3 := ComputableInPolyTime.mapToBitsWithInput
    (f := fun (x : LPCWithWitness) (i : ℕ) =>
      decide (i < x.1.circuit.outQubits) &&
        ((List.ofFn x.2).getD (2 * i + 1) false || (List.ofFn x.2).getD (2 * i + 2) false))
    hrangeN (cpt_and hltOut (cpt_or hwa hwb))
  exact (hb1.bitsAppend hb2).bitsAppend hb3

private theorem cpt_qcma_mBits (q : Polynomial ℕ) :
    ComputableInPolyTime
      (fun x : LPCWithWitness =>
        (List.range (qcmaKPrec q (encLPCInstance x.1).length)).map fun b =>
          (qcmaThresholdM q (encLPCInstance x.1).length x.1.eps).bits.getD b false)
      encLPCWithWitness encBits := by
  have hI := computableInPolyTime_lpcWithWitness_inst
  have hn : ComputableInPolyTime (fun x : LPCWithWitness => (encLPCInstance x.1).length)
      encLPCWithWitness encUnary := (ComputableInPolyTime.encoding_length encLPCInstance).comp hI
  have hk : ComputableInPolyTime
      (fun x : LPCWithWitness => qcmaKPrec q (encLPCInstance x.1).length)
      encLPCWithWitness encUnary := (computableInPolyTime_qcmaKPrec q).comp hn
  have hrangeK : ComputableInPolyTime
      (fun x : LPCWithWitness => List.range (qcmaKPrec q (encLPCInstance x.1).length))
      encLPCWithWitness (encList encUnary) := ComputableInPolyTime.range.comp hk
  have hMbits : ComputableInPolyTime
      (fun x : LPCWithWitness => (qcmaThresholdM q (encLPCInstance x.1).length x.1.eps).bits)
      encLPCWithWitness encBits :=
    ComputableInPolyTime.natBits.comp ((computableInPolyTime_qcmaThresholdM q).comp hI)
  have hf1 := ComputableInPolyTime.fst encLPCWithWitness encUnary
  have hf2 : ComputableInPolyTime (fun p : LPCWithWitness × ℕ => p.2)
      (encPair encLPCWithWitness encUnary) encUnary :=
    ComputableInPolyTime.snd encLPCWithWitness encUnary
  have hMbits1 : ComputableInPolyTime
      (fun p : LPCWithWitness × ℕ =>
        (qcmaThresholdM q (encLPCInstance p.1.1).length p.1.1.eps).bits)
      (encPair encLPCWithWitness encUnary) encBits := hMbits.comp hf1
  exact ComputableInPolyTime.mapToBitsWithInput
    (f := fun (x : LPCWithWitness) (b : ℕ) =>
      (qcmaThresholdM q (encLPCInstance x.1).length x.1.eps).bits.getD b false)
    hrangeK (ComputableInPolyTime.bitsGetDWithInput hMbits1 hf2 false)

private theorem cpt_qcma_slotFlags :
    ComputableInPolyTime
      (fun x : LPCWithWitness =>
        (List.range (encLPCInstance x.1).length).flatMap fun s =>
          slotFlagBits (encLPCInstance x.1).length x.1.circuit s)
      encLPCWithWitness encBits := by
  have hlpc : ComputableInPolyTime
      (fun I : LPCInstance =>
        (List.range (encLPCInstance I).length).flatMap fun s =>
          slotFlagBits (encLPCInstance I).length I.circuit s)
      encLPCInstance encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput
      (f := fun (I : LPCInstance) (s : ℕ) => slotFlagBits (encLPCInstance I).length I.circuit s)
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.encoding_length encLPCInstance))
      computableInPolyTime_slotFlagBits
  exact hlpc.comp computableInPolyTime_lpcWithWitness_inst

theorem computableInPolyTime_qcmaFlagBits (q : Polynomial ℕ) :
    ComputableInPolyTime (fun x : LPCWithWitness => qcmaFlagBits q x.1 (List.ofFn x.2))
      encLPCWithWitness encBits := by
  have h := (((cpt_qcma_head q).bitsAppend cpt_qcma_pauliFlags).bitsAppend
    (cpt_qcma_mBits q)).bitsAppend cpt_qcma_slotFlags
  refine h.of_enc_eq fun x => congrArg encBits ?_
  simp only [qcmaFlagBits, List.append_assoc]

end Papers.arxiv_2606_19545
