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

public import Papers.arxiv_2606_19545.Defs
public import Papers.arxiv_2606_19545.GaussElim
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit `GateCode` Pauli-flat encoding for pure-state hardness (Proposition 5.1)

This module constructs, for every target `η > 0`, an explicit ancilla-free `GateCode` circuit
`flatEncCodes c hc` on a constant number of qubits `c ≥ 3` over `{H, NOT, CNOT, Toffoli}` that
prepares a Pauli-flat encoding of a single bit (`|x 0^{c-1}⟩ ↦ |ψ_x⟩`, `x ∈ {0, 1}`): for every
non-identity Pauli string `P ∈ 𝒫_c \ {I^{⊗ c}}` and all `x, y ∈ {0, 1}`,
`‖⟨ψ_x | P | ψ_y⟩‖ ≤ 8 · 2^{-c / 2} ≤ η`.

The circuit prepares `|ψ_x⟩ = 2^{-c/2} ∑_{z ∈ 𝔽₂^c} (-1)^{x z_0 + x Tr(z'^3) + Tr(z^7)} |z⟩`
using the power basis of `𝔽_{2^c} = Cslib.BinaryField c` and degree-`≤ 3` diagonal phase gadgets
(`Z`, `CZ`, `CCZ` realized via `H · X · H`, `H · CNOT · H`, `H · Toffoli · H`). Every non-identity
Pauli matrix element reduces by Weyl squaring on the hyperplane `H = {z_0 = 0}` to a degree-`≤ 16`
polynomial equation over `𝔽_{2^c}` with kernel size at most `32`.
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib Cslib.Quantum Cslib.BitString Finset Polynomial
open scoped BigOperators InnerProductSpace

/-! ### Part 1: Diagonal `Z`, `CZ`, `CCZ` phase gadgets in `GateCode` -/

/-- A diagonal phase gadget `H_t · C^k X_{cs, t} · H_t` applying `-1` when wire `t` and all control
wires in `cs` are `true`. -/
def phaseDiagCodes (t : ℕ) (cs : List ℕ) : List GateCode :=
  [(true, t, []), (false, t, cs), (true, t, [])]

private theorem wellFormed_phaseDiagCodes {c t : ℕ} {cs : List ℕ}
    (h : GateCode.WellFormed c (false, t, cs)) :
    ∀ g ∈ phaseDiagCodes t cs, g.WellFormed c := by
  intro g hg
  have ht : t < c := h.2.2 t List.mem_cons_self
  simp only [phaseDiagCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨ht, rfl⟩
  · exact h
  · exact ⟨ht, rfl⟩

private theorem eval_hadamard_single_ket {c t : ℕ} (ht : t < c) (z : Fin c → Bool) :
    Circuit.eval (Circuit.ofCodes c [(true, t, [])]) (ket z) =
      ∑ b : Bool, ((if z ⟨t, ht⟩ && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update z ⟨t, ht⟩ b) := by
  obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? c (true, t, []) = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
  have hC : Circuit.ofCodes c [(true, t, [])] = [g] := by simp [Circuit.ofCodes, hg]
  rw [hC, Circuit.eval_cons, Circuit.eval_nil, GateCode.eval_toPlacedGate_hadamard_ket hg ht]

private theorem eval_phaseDiagCodes_ket {c t : ℕ} {cs : List ℕ}
    (h : GateCode.WellFormed c (false, t, cs)) (z : Fin c → Bool) :
    Circuit.eval (Circuit.ofCodes c (phaseDiagCodes t cs)) (ket z) =
      (if z ⟨t, h.2.2 t List.mem_cons_self⟩ && cs.all fun i => readBit z i then (-1 : ℂ) else 1) •
        ket z := by
  have ht : t < c := h.2.2 t List.mem_cons_self
  have ht_notMem : t ∉ cs := (List.nodup_cons.mp h.2.1).1
  have hcl : GateCode.IsClassical c [(false, t, cs)] := fun g hg => by
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, h⟩
  have hsplit : phaseDiagCodes t cs = [(true, t, [])] ++ [(false, t, cs)] ++ [(true, t, [])] := rfl
  rw [hsplit, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.eval_append, eval_hadamard_single_ket ht z, map_sum, map_sum]
  have hrun (b : Bool) :
      GateCode.classicalRun [(false, t, cs)] (Function.update z ⟨t, ht⟩ b) =
        Function.update z ⟨t, ht⟩ (xor b (cs.all fun i => readBit z i)) := by
    refine funext_readBit fun p => ?_
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    simp only [GateCode.target_mk, GateCode.controls_mk]
    have hall : (cs.all fun i => readBit (Function.update z ⟨t, ht⟩ b) i) =
        cs.all fun i => readBit z i := by
      have hcongr : ∀ {l : List ℕ} {f₁ f₂ : ℕ → Bool}, (∀ x ∈ l, f₁ x = f₂ x) →
          l.all f₁ = l.all f₂ := by
        intro l f₁ f₂ hf
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp [hf x List.mem_cons_self, ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]
      refine hcongr fun i hi => ?_
      have hne : i ≠ t := fun heq => ht_notMem (heq ▸ hi)
      by_cases hic : i < c
      · rw [readBit_of_lt _ hic, readBit_of_lt _ hic,
          Function.update_of_ne (fun heq => hne (congrArg Fin.val heq))]
      · rw [readBit_of_le _ (not_lt.mp hic), readBit_of_le _ (not_lt.mp hic)]
    rw [hall]
    by_cases hp : p < c
    · rw [readBit_of_lt _ hp, readBit_of_lt _ hp]
      by_cases hpt : p = t
      · subst hpt
        have heq : (⟨p, hp⟩ : Fin c) = ⟨p, ht⟩ := rfl
        simp [heq, hp]
      · simp [hpt]
    · rw [readBit_of_le _ (not_lt.mp hp), readBit_of_le _ (not_lt.mp hp)]
      have hpt : p ≠ t := by omega
      simp [hpt]
  have hstep (b : Bool) :
      Circuit.eval (Circuit.ofCodes c [(true, t, [])])
        (Circuit.eval (Circuit.ofCodes c [(false, t, cs)])
          (((if z ⟨t, ht⟩ && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            ket (Function.update z ⟨t, ht⟩ b))) =
      ∑ d : Bool,
        ((if z ⟨t, ht⟩ && b then (-1 : ℂ) else 1) *
          (if xor b (cs.all fun i => readBit z i) && d then (-1 : ℂ) else 1) * (1 / 2 : ℂ)) •
        ket (Function.update z ⟨t, ht⟩ d) := by
    rw [map_smul, map_smul, Circuit.eval_ofCodes_ket hcl, hrun b, eval_hadamard_single_ket ht,
      smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Function.update_self, Function.update_idem, smul_smul]
    congr 1
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; ring
    linear_combination ((if z ⟨t, ht⟩ && b then (-1 : ℂ) else 1) *
      (if xor b (cs.all fun i => readBit z i) && d then (-1 : ℂ) else 1)) * hsq
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hinner (d : Bool) :
      (∑ b : Bool,
        ((if z ⟨t, ht⟩ && b then (-1 : ℂ) else 1) *
          (if xor b (cs.all fun i => readBit z i) && d then (-1 : ℂ) else 1) * (1 / 2 : ℂ)) •
        ket (Function.update z ⟨t, ht⟩ d)) =
      (if d = z ⟨t, ht⟩ then
        (if z ⟨t, ht⟩ && cs.all fun i => readBit z i then (-1 : ℂ) else 1) else 0) •
        ket (Function.update z ⟨t, ht⟩ d) := by
    rw [← Finset.sum_smul]
    congr 1
    rw [Fintype.sum_bool]
    cases z ⟨t, ht⟩ <;> cases cs.all fun i => readBit z i <;> cases d <;> simp <;> ring
  simp_rw [hinner]
  rw [Finset.sum_eq_single (z ⟨t, ht⟩)]
  · simp [Function.update_eq_self]
  · intro d _ hd; simp [hd]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Deduplicated diagonal phase gadget implementing `|z⟩ ↦ (-1)^{z_i ∧ z_j ∧ z_k} |z⟩`. -/
def triplePhaseCodes (i j k : ℕ) : List GateCode :=
  if i = j then
    if j = k then phaseDiagCodes i [] else phaseDiagCodes i [k]
  else if i = k then phaseDiagCodes i [j]
  else if j = k then phaseDiagCodes i [j]
  else phaseDiagCodes i [j, k]

private theorem wellFormed_triplePhaseCodes {c : ℕ} {i j k : Fin c} :
    ∀ g ∈ triplePhaseCodes i.val j.val k.val, g.WellFormed c := by
  unfold triplePhaseCodes
  split_ifs with h1 h2 h3 h4
  · exact wellFormed_phaseDiagCodes ⟨by simp, by simp, fun x hx => by
      obtain rfl := List.mem_singleton.mp hx; exact i.isLt⟩
  · exact wellFormed_phaseDiagCodes ⟨by simp, by simp [show i.val ≠ k.val by omega], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> [exact i.isLt; exact k.isLt]⟩
  · exact wellFormed_phaseDiagCodes ⟨by simp, by simp [h1], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> [exact i.isLt; exact j.isLt]⟩
  · exact wellFormed_phaseDiagCodes ⟨by simp, by simp [h1], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> [exact i.isLt; exact j.isLt]⟩
  · exact wellFormed_phaseDiagCodes ⟨by simp, by simp [h1, h3, h4], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact i.isLt; exact j.isLt; exact k.isLt]⟩

private theorem eval_triplePhaseCodes_ket {c : ℕ} (i j k : Fin c) (z : Fin c → Bool) :
    Circuit.eval (Circuit.ofCodes c (triplePhaseCodes i.val j.val k.val)) (ket z) =
      (-1 : ℂ) ^ (boolToZMod2 (z i && z j && z k)).val • ket z := by
  have hsign (b : Bool) : (if b then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (boolToZMod2 b).val := by
    cases b <;> simp [boolToZMod2_false, boolToZMod2_true, ZMod.val_one]
  unfold triplePhaseCodes
  split_ifs with h1 h2 h3 h4
  · have hij : i = j := Fin.ext h1
    have hjk : j = k := Fin.ext h2
    subst hij; subst hjk
    rw [eval_phaseDiagCodes_ket ⟨by simp, by simp, fun x hx => by
      obtain rfl := List.mem_singleton.mp hx; exact i.isLt⟩, hsign]
    simp [Bool.and_self]
  · have hij : i = j := Fin.ext h1
    subst hij
    rw [eval_phaseDiagCodes_ket ⟨by simp, by simp [show i.val ≠ k.val by omega], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> [exact i.isLt; exact k.isLt]⟩, hsign]
    simp [readBit_of_lt _ k.isLt, Bool.and_self]
  · have hik : i = k := Fin.ext h3
    subst hik
    rw [eval_phaseDiagCodes_ket ⟨by simp, by simp [h1], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> [exact i.isLt; exact j.isLt]⟩, hsign]
    simp [readBit_of_lt _ j.isLt]
    congr 2; cases z i <;> cases z j <;> rfl
  · have hjk : j = k := Fin.ext h4
    subst hjk
    rw [eval_phaseDiagCodes_ket ⟨by simp, by simp [h1], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> [exact i.isLt; exact j.isLt]⟩, hsign]
    simp [readBit_of_lt _ j.isLt]
  · rw [eval_phaseDiagCodes_ket ⟨by simp, by simp [h1, h3, h4], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact i.isLt; exact j.isLt; exact k.isLt]⟩, hsign]
    simp [readBit_of_lt _ j.isLt, readBit_of_lt _ k.isLt, Bool.and_assoc]

private theorem eval_diagFlatMap_ket {c : ℕ} {α : Type*} (L : List α)
    (codes : α → List GateCode) (phase : α → (Fin c → Bool) → ℂ)
    (hstep : ∀ a ∈ L, ∀ z : Fin c → Bool,
      Circuit.eval (Circuit.ofCodes c (codes a)) (ket z) = phase a z • ket z)
    (z : Fin c → Bool) :
    Circuit.eval (Circuit.ofCodes c (L.flatMap codes)) (ket z) =
      (L.map fun a => phase a z).prod • ket z := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, Circuit.ofCodes_append, Circuit.eval_append,
      hstep a List.mem_cons_self z, map_smul,
      ih fun b hb => hstep b (List.mem_cons_of_mem _ hb), smul_smul, List.map_cons, List.prod_cons,
      mul_comm]

/-! ### Part 2: Binary field trace and the explicit `flatEncCodes` circuit -/

/-- Absolute trace `Tr(w) = ∑_{k < c} w^{2^k}` in `𝔽_{2^c} = Cslib.BinaryField c`. -/
private noncomputable def fieldTraceF (c : ℕ) (w : BinaryField c) : BinaryField c :=
  ∑ k : Fin c, w ^ (2 ^ k.val)

private theorem binaryField_add_self {c : ℕ} (w : BinaryField c) : w + w = 0 := by
  have h2 : (2 : BinaryField c) = 0 := CharP.cast_eq_zero (BinaryField c) 2
  simpa [two_mul] using mul_eq_zero_of_left h2 w

private theorem sum_sq_char2 {c : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BinaryField c) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char (f a) _ 2, ih]

private theorem fieldTraceF_zero (c : ℕ) : fieldTraceF c 0 = 0 := by
  unfold fieldTraceF
  refine Finset.sum_eq_zero fun k _ => zero_pow (pow_ne_zero k.val (by decide : (2 : ℕ) ≠ 0))

private theorem fieldTraceF_add (c : ℕ) (u v : BinaryField c) :
    fieldTraceF c (u + v) = fieldTraceF c u + fieldTraceF c v := by
  unfold fieldTraceF
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => add_pow_char_pow u v 2 k.val

private theorem fieldTraceF_pow_two {c : ℕ} (hc : c ≠ 0) (w : BinaryField c) :
    fieldTraceF c (w ^ 2) = fieldTraceF c w := by
  unfold fieldTraceF
  have hcard : Fintype.card (BinaryField c) = 2 ^ c := BinaryField.card hc
  have hpow : w ^ (2 ^ c) = w := by
    rw [← hcard]; exact FiniteField.pow_card w
  have hterm (k : Fin c) : (w ^ 2) ^ (2 ^ k.val) = w ^ (2 ^ (k.val + 1)) := by
    rw [← pow_mul, pow_succ']
  simp_rw [hterm]
  let e : Fin c ≃ Fin c :=
    { toFun := fun k => ⟨(k.val + 1) % c, Nat.mod_lt _ (Nat.pos_of_ne_zero hc)⟩
      invFun := fun k => ⟨(k.val + (c - 1)) % c, Nat.mod_lt _ (Nat.pos_of_ne_zero hc)⟩
      left_inv := fun k => Fin.ext (by
        dsimp only
        have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc
        have h1 : ((k.val + 1) % c + (c - 1)) % c = (k.val + 1 + (c - 1)) % c := by
          rw [Nat.mod_add_mod]
        rw [h1, show k.val + 1 + (c - 1) = k.val + c by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt k.isLt])
      right_inv := fun k => Fin.ext (by
        dsimp only
        have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc
        have h1 : ((k.val + (c - 1)) % c + 1) % c = (k.val + (c - 1) + 1) % c := by
          rw [Nat.mod_add_mod]
        rw [h1, show k.val + (c - 1) + 1 = k.val + c by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt k.isLt]) }
  refine Fintype.sum_equiv e _ _ fun k => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  by_cases hk : k.val + 1 < c
  · rw [Nat.mod_eq_of_lt hk]
  · have hkeq : k.val + 1 = c := by omega
    rw [hkeq, Nat.mod_self, pow_zero, pow_one, hpow]

private theorem fieldTraceF_sq {c : ℕ} (hc : c ≠ 0) (w : BinaryField c) :
    (fieldTraceF c w) ^ 2 = fieldTraceF c w := by
  have h1 : (fieldTraceF c w) ^ 2 = ∑ k : Fin c, (w ^ (2 ^ k.val)) ^ 2 := by
    unfold fieldTraceF
    exact sum_sq_char2 Finset.univ fun k : Fin c => w ^ (2 ^ k.val)
  rw [h1]
  have h2 : (∑ k : Fin c, (w ^ (2 ^ k.val)) ^ 2) = fieldTraceF c (w ^ 2) := by
    unfold fieldTraceF
    refine Finset.sum_congr rfl fun k _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h2, fieldTraceF_pow_two hc]

private theorem fieldTraceF_zero_or_one {c : ℕ} (hc : c ≠ 0) (w : BinaryField c) :
    fieldTraceF c w = 0 ∨ fieldTraceF c w = 1 := by
  have hsq := fieldTraceF_sq hc w
  have hfac : fieldTraceF c w * (fieldTraceF c w - 1) = 0 := by
    rw [mul_sub, mul_one, ← sq, hsq, sub_self]
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- `ZMod 2`-valued absolute field trace `Tr : 𝔽_{2^c} → 𝔽₂`. -/
private noncomputable def fieldTraceZ (c : ℕ) (w : BinaryField c) : ZMod 2 :=
  if fieldTraceF c w = 0 then 0 else 1

private theorem fieldTraceZ_zero (c : ℕ) : fieldTraceZ c 0 = 0 := by
  simp [fieldTraceZ, fieldTraceF_zero]

private theorem fieldTraceZ_add {c : ℕ} (hc : c ≠ 0) (u v : BinaryField c) :
    fieldTraceZ c (u + v) = fieldTraceZ c u + fieldTraceZ c v := by
  have hchar : (1 : BinaryField c) + 1 = 0 := binaryField_add_self 1
  rcases fieldTraceF_zero_or_one hc u with hu | hu <;>
    rcases fieldTraceF_zero_or_one hc v with hv | hv
  · simp [fieldTraceZ, fieldTraceF_add, hu, hv]
  · simp [fieldTraceZ, fieldTraceF_add, hu, hv]
  · simp [fieldTraceZ, fieldTraceF_add, hu, hv]
  · simp only [fieldTraceZ, fieldTraceF_add, hu, hv, hchar, ↓reduceIte, one_ne_zero]
    exact (zmod2_add_self 1).symm

private theorem fieldTraceZ_pow_two {c : ℕ} (hc : c ≠ 0) (w : BinaryField c) :
    fieldTraceZ c (w ^ 2) = fieldTraceZ c w := by
  simp [fieldTraceZ, fieldTraceF_pow_two hc]

private theorem fieldTraceZ_pow_four {c : ℕ} (hc : c ≠ 0) (w : BinaryField c) :
    fieldTraceZ c (w ^ 4) = fieldTraceZ c w := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, fieldTraceZ_pow_two hc, fieldTraceZ_pow_two hc]

private theorem fieldTraceZ_sum {c : ℕ} (hc : c ≠ 0) {ι : Type*} (s : Finset ι)
    (f : ι → BinaryField c) :
    fieldTraceZ c (∑ i ∈ s, f i) = ∑ i ∈ s, fieldTraceZ c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fieldTraceZ_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fieldTraceZ_add hc, ih]

private theorem fieldTraceZ_smul {c : ℕ} (a : ZMod 2) (w : BinaryField c) :
    fieldTraceZ c (a • w) = a * fieldTraceZ c w := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp [fieldTraceZ_zero]
  · simp

private theorem exists_fieldTraceZ_eq_one {c : ℕ} (hc : c ≠ 0) :
    ∃ w : BinaryField c, fieldTraceZ c w = 1 := by
  let P : (BinaryField c)[X] := ∑ k : Fin c, X ^ (2 ^ k.val)
  have hP_eval (w : BinaryField c) : P.eval w = fieldTraceF c w := by
    dsimp only [P, fieldTraceF]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [Polynomial.eval_pow, Polynomial.eval_X]
  have hP_coeff : P.coeff 1 = 1 := by
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (⟨0, Nat.pos_of_ne_zero hc⟩ : Fin c)]
    · simp
    · intro k _ hk
      have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h0 => hk (Fin.ext h0)
      have hgt : 1 < 2 ^ k.val := Nat.one_lt_pow hkpos.ne' (by decide)
      rw [ite_eq_right (by omega)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_ne : P ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hP_coeff; exact zero_ne_one hP_coeff
  have hP_deg : P.natDegree ≤ 2 ^ (c - 1) := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ => ?_⟩
    dsimp only [Function.comp_apply]
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hroots_lt : P.roots.toFinset.card < Fintype.card (BinaryField c) := by
    have h1 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    have h2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    have h3 : 2 ^ (c - 1) < 2 ^ c := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [BinaryField.card hc]
    omega
  have hex : ∃ w : BinaryField c, w ∉ P.roots.toFinset := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (BinaryField c)) ⊆ P.roots.toFinset := fun w _ => hall w
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, ?_⟩
  have hne : fieldTraceF c w ≠ 0 := by
    intro h0
    apply hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
    exact h0
  simp [fieldTraceZ, hne]

/-- Input computational basis state `|x 0^{c-1}⟩` for encoding a single bit `x : Bool`. -/
def flatInput (c : ℕ) (x : Bool) : Fin c → Bool :=
  fun i => if i.val = 0 then x else false

theorem flatInput_apply (c : ℕ) (x : Bool) (i : Fin c) :
    flatInput c x i = if i.val = 0 then x else false := by rfl

/-- The `GateCode` block applying diagonal phase `(-1)^{z_0 · Tr(φ_H(z)^3)}` on `c` qubits. -/
private noncomputable def quadPhaseCodes (c : ℕ) (hc : 3 ≤ c) : List GateCode :=
  let hc0 : c ≠ 0 := by omega
  let b := BinaryField.basis hc0
  ((List.finRange (c - 1)).product (List.finRange (c - 1))).flatMap fun p =>
    let j : Fin c := ⟨p.1.val + 1, by omega⟩
    let k : Fin c := ⟨p.2.val + 1, by omega⟩
    if fieldTraceZ c (b j * b k ^ 2) = 1 then triplePhaseCodes 0 j.val k.val else []

/-- The `GateCode` block applying diagonal phase `(-1)^{Tr(φ(z)^7)}` on `c` qubits. -/
private noncomputable def cubicPhaseCodes (c : ℕ) (hc : 3 ≤ c) : List GateCode :=
  let hc0 : c ≠ 0 := by omega
  let b := BinaryField.basis hc0
  (((List.finRange c).product (List.finRange c)).product (List.finRange c)).flatMap fun p =>
    let i := p.1.1
    let j := p.1.2
    let k := p.2
    if fieldTraceZ c (b i * b j ^ 2 * b k ^ 4) = 1 then
      triplePhaseCodes i.val j.val k.val
    else []

/-- Explicit ancilla-free `GateCode` circuit implementing the Pauli-flat encoding `C_U` on `c ≥ 3`
qubits. -/
noncomputable def flatEncCodes (c : ℕ) (hc : 3 ≤ c) : List GateCode :=
  hadamardCodes 1 (c - 1) ++ quadPhaseCodes c hc ++ [(true, 0, [])] ++ cubicPhaseCodes c hc

theorem wellFormed_flatEncCodes {c : ℕ} (hc : 3 ≤ c) :
    ∀ g ∈ flatEncCodes c hc, g.WellFormed c := by
  intro g hg
  simp only [flatEncCodes, List.mem_append, List.mem_singleton] at hg
  rcases hg with ((hg | hg) | rfl) | hg
  · exact wellFormed_hadamardCodes (by omega) g hg
  · simp only [quadPhaseCodes, List.mem_flatMap] at hg
    obtain ⟨p, _, hgp⟩ := hg
    split_ifs at hgp
    · exact wellFormed_triplePhaseCodes (i := ⟨0, by omega⟩)
        (j := ⟨p.1.val + 1, by omega⟩) (k := ⟨p.2.val + 1, by omega⟩) g hgp
    · simp at hgp
  · exact ⟨by omega, rfl⟩
  · simp only [cubicPhaseCodes, List.mem_flatMap] at hg
    obtain ⟨p, _, hgp⟩ := hg
    split_ifs at hgp
    · exact wellFormed_triplePhaseCodes (i := p.1.1) (j := p.1.2) (k := p.2) g hgp
    · simp at hgp

private theorem bitEquiv_symm_eq_boolToZMod2 (b : Bool) : bitEquiv.symm b = boolToZMod2 b := by
  cases b
  · rw [bitEquiv_symm_false, boolToZMod2_false]
  · rw [bitEquiv_symm_true, boolToZMod2_true]

private theorem eval_quadPhaseCodes_ket {c : ℕ} (hc : 3 ≤ c) (z : Fin c → Bool) :
    let hc0 : c ≠ 0 := by omega
    let zH : Fin c → Bool := Function.update z ⟨0, by omega⟩ false
    Circuit.eval (Circuit.ofCodes c (quadPhaseCodes c hc)) (ket z) =
      (-1 : ℂ) ^ (boolToZMod2 (z ⟨0, by omega⟩) *
        fieldTraceZ c ((BinaryField.equivBits hc0).symm zH ^ 3)).val • ket z := by
  intro hc0 zH
  let b := BinaryField.basis hc0
  let L := (List.finRange (c - 1)).product (List.finRange (c - 1))
  have hstep : ∀ p ∈ L, ∀ y : Fin c → Bool,
      Circuit.eval (Circuit.ofCodes c
        (if fieldTraceZ c (b ⟨p.1.val + 1, by omega⟩ * b ⟨p.2.val + 1, by omega⟩ ^ 2) = 1
          then triplePhaseCodes 0 (p.1.val + 1) (p.2.val + 1) else [])) (ket y) =
      (-1 : ℂ) ^ (boolToZMod2 (y ⟨0, by omega⟩ && y ⟨p.1.val + 1, by omega⟩ &&
        y ⟨p.2.val + 1, by omega⟩) *
        fieldTraceZ c (b ⟨p.1.val + 1, by omega⟩ * b ⟨p.2.val + 1, by omega⟩ ^ 2)).val • ket y := by
    intro p _ y
    rcases zmod2_eq_zero_or_one
      (fieldTraceZ c (b ⟨p.1.val + 1, by omega⟩ * b ⟨p.2.val + 1, by omega⟩ ^ 2)) with h0 | h1
    · rw [ite_eq_right (by rw [h0]; decide), h0, mul_zero]; simp
    · rw [ite_eq_left h1, h1, mul_one]
      exact eval_triplePhaseCodes_ket ⟨0, by omega⟩ ⟨p.1.val + 1, by omega⟩
        ⟨p.2.val + 1, by omega⟩ y
  change Circuit.eval (Circuit.ofCodes c (L.flatMap fun p =>
    if fieldTraceZ c (b ⟨p.1.val + 1, by omega⟩ * b ⟨p.2.val + 1, by omega⟩ ^ 2) = 1
      then triplePhaseCodes 0 (p.1.val + 1) (p.2.val + 1) else [])) (ket z) = _
  rw [eval_diagFlatMap_ket L _ _ hstep z]
  congr 1
  -- Convert the list product of `(-1)^(...)` into a `Finset` product and simplify via `b`.
  have hL_nodup : L.Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  have hL_mem : ∀ p : Fin (c - 1) × Fin (c - 1), p ∈ L := fun p =>
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  have hprod : (L.map fun p => (-1 : ℂ) ^ (boolToZMod2 (z ⟨0, by omega⟩ &&
      z ⟨p.1.val + 1, by omega⟩ && z ⟨p.2.val + 1, by omega⟩) *
      fieldTraceZ c (b ⟨p.1.val + 1, by omega⟩ * b ⟨p.2.val + 1, by omega⟩ ^ 2)).val).prod =
      ∏ p : Fin (c - 1) × Fin (c - 1),
        (-1 : ℂ) ^ (boolToZMod2 (z ⟨0, by omega⟩ && z ⟨p.1.val + 1, by omega⟩ &&
          z ⟨p.2.val + 1, by omega⟩) *
          fieldTraceZ c (b ⟨p.1.val + 1, by omega⟩ * b ⟨p.2.val + 1, by omega⟩ ^ 2)).val := by
    rw [← List.prod_toFinset _ hL_nodup]
    congr 1
    ext p; simp [hL_mem p]
  rw [hprod, ← neg_one_pow_zmod2_sum]
  congr 2
  -- Expand `(equivBits.symm zH)^3 = (∑_{j} zH_j b_j) * (∑_{k} zH_k b_k^2)`.
  have hzH_sum : (BinaryField.equivBits hc0).symm zH =
      ∑ j : Fin (c - 1), boolToZMod2 (z ⟨j.val + 1, by omega⟩) • b ⟨j.val + 1, by omega⟩ := by
    rw [BinaryField.equivBits_symm_apply]
    simp_rw [bitEquiv_symm_eq_boolToZMod2]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin c))]
    have h0 : zH ⟨0, by omega⟩ = false := Function.update_self _ _ _
    simp only [h0, boolToZMod2_false, zero_smul, zero_add]
    refine Finset.sum_bij (fun i hi => (⟨i.val - 1, by
        have hne : i ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hi
        have : i.val ≠ 0 := fun h => hne (Fin.ext h)
        omega⟩ : Fin (c - 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have h1 : i₁.val ≠ 0 := fun h => Finset.ne_of_mem_erase hi₁ (Fin.ext h)
        have h2 : i₂.val ≠ 0 := fun h => Finset.ne_of_mem_erase hi₂ (Fin.ext h)
        have hv := congrArg Fin.val heq
        exact Fin.ext (by dsimp only at hv; omega))
      (fun j _ => ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩,
        Fin.ext (by simp)⟩)
      (fun i hi => by
        have hne : i ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hi
        have h1 : i.val ≠ 0 := fun h => hne (Fin.ext h)
        have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin c) = i := Fin.ext (by dsimp only; omega)
        simp only [zH, Function.update_of_ne hne, heq, b])
  have hzH_sq : ((BinaryField.equivBits hc0).symm zH) ^ 2 =
      ∑ k : Fin (c - 1), boolToZMod2 (z ⟨k.val + 1, by omega⟩) • b ⟨k.val + 1, by omega⟩ ^ 2 := by
    rw [hzH_sum, sum_sq_char2]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases z ⟨k.val + 1, by omega⟩ <;> simp [boolToZMod2_false, boolToZMod2_true]
  have hcube : (BinaryField.equivBits hc0).symm zH ^ 3 =
      ∑ p : Fin (c - 1) × Fin (c - 1),
        (boolToZMod2 (z ⟨p.1.val + 1, by omega⟩) * boolToZMod2 (z ⟨p.2.val + 1, by omega⟩)) •
          (b ⟨p.1.val + 1, by omega⟩ * b ⟨p.2.val + 1, by omega⟩ ^ 2) := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, hzH_sq, hzH_sum,
      Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_mul_smul_comm]
  rw [hcube, fieldTraceZ_sum hc0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fieldTraceZ_smul]
  have hand : boolToZMod2 (z ⟨0, by omega⟩ && z ⟨p.1.val + 1, by omega⟩ &&
      z ⟨p.2.val + 1, by omega⟩) =
      boolToZMod2 (z ⟨0, by omega⟩) *
        (boolToZMod2 (z ⟨p.1.val + 1, by omega⟩) * boolToZMod2 (z ⟨p.2.val + 1, by omega⟩)) := by
    cases z ⟨0, by omega⟩ <;> cases z ⟨p.1.val + 1, by omega⟩ <;>
      cases z ⟨p.2.val + 1, by omega⟩ <;> simp [boolToZMod2_false, boolToZMod2_true]
  rw [hand, mul_assoc]

private theorem eval_cubicPhaseCodes_ket {c : ℕ} (hc : 3 ≤ c) (z : Fin c → Bool) :
    let hc0 : c ≠ 0 := by omega
    Circuit.eval (Circuit.ofCodes c (cubicPhaseCodes c hc)) (ket z) =
      (-1 : ℂ) ^ (fieldTraceZ c ((BinaryField.equivBits hc0).symm z ^ 7)).val • ket z := by
  intro hc0
  let b := BinaryField.basis hc0
  let L := ((List.finRange c).product (List.finRange c)).product (List.finRange c)
  have hstep : ∀ p ∈ L, ∀ y : Fin c → Bool,
      Circuit.eval (Circuit.ofCodes c
        (if fieldTraceZ c (b p.1.1 * b p.1.2 ^ 2 * b p.2 ^ 4) = 1
          then triplePhaseCodes p.1.1.val p.1.2.val p.2.val else [])) (ket y) =
      (-1 : ℂ) ^ (boolToZMod2 (y p.1.1 && y p.1.2 && y p.2) *
        fieldTraceZ c (b p.1.1 * b p.1.2 ^ 2 * b p.2 ^ 4)).val • ket y := by
    intro p _ y
    rcases zmod2_eq_zero_or_one (fieldTraceZ c (b p.1.1 * b p.1.2 ^ 2 * b p.2 ^ 4)) with h0 | h1
    · rw [ite_eq_right (by rw [h0]; decide), h0, mul_zero]; simp
    · rw [ite_eq_left h1, h1, mul_one]
      exact eval_triplePhaseCodes_ket p.1.1 p.1.2 p.2 y
  change Circuit.eval (Circuit.ofCodes c (L.flatMap fun p =>
    if fieldTraceZ c (b p.1.1 * b p.1.2 ^ 2 * b p.2 ^ 4) = 1
      then triplePhaseCodes p.1.1.val p.1.2.val p.2.val else [])) (ket z) = _
  rw [eval_diagFlatMap_ket L _ _ hstep z]
  congr 1
  have hL_nodup : L.Nodup :=
    ((List.nodup_finRange _).product (List.nodup_finRange _)).product (List.nodup_finRange _)
  have hL_mem : ∀ p : (Fin c × Fin c) × Fin c, p ∈ L := fun p =>
    List.mem_product.mpr ⟨List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩,
      List.mem_finRange _⟩
  have hprod : (L.map fun p => (-1 : ℂ) ^ (boolToZMod2 (z p.1.1 && z p.1.2 && z p.2) *
      fieldTraceZ c (b p.1.1 * b p.1.2 ^ 2 * b p.2 ^ 4)).val).prod =
      ∏ p : (Fin c × Fin c) × Fin c,
        (-1 : ℂ) ^ (boolToZMod2 (z p.1.1 && z p.1.2 && z p.2) *
          fieldTraceZ c (b p.1.1 * b p.1.2 ^ 2 * b p.2 ^ 4)).val := by
    rw [← List.prod_toFinset _ hL_nodup]
    congr 1
    ext p; simp [hL_mem p]
  rw [hprod, ← neg_one_pow_zmod2_sum]
  congr 2
  have hz1 : (BinaryField.equivBits hc0).symm z = ∑ i : Fin c, boolToZMod2 (z i) • b i := by
    rw [BinaryField.equivBits_symm_apply]
    simp_rw [bitEquiv_symm_eq_boolToZMod2]
    rfl
  have hz2 : ((BinaryField.equivBits hc0).symm z) ^ 2 =
      ∑ j : Fin c, boolToZMod2 (z j) • b j ^ 2 := by
    rw [hz1, sum_sq_char2]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases z j <;> simp [boolToZMod2_false, boolToZMod2_true]
  have hz4 : ((BinaryField.equivBits hc0).symm z) ^ 4 =
      ∑ k : Fin c, boolToZMod2 (z k) • b k ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hz2, sum_sq_char2]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases z k <;> simp [boolToZMod2_false, boolToZMod2_true, ← pow_mul]
  have h7 : (BinaryField.equivBits hc0).symm z ^ 7 =
      ∑ p : (Fin c × Fin c) × Fin c,
        boolToZMod2 (z p.1.1 && z p.1.2 && z p.2) • (b p.1.1 * b p.1.2 ^ 2 * b p.2 ^ 4) := by
    rw [show (7 : ℕ) = (1 + 2) + 4 from rfl, pow_add, pow_add, pow_one, hz4, hz2, hz1]
    have h12 : (∑ i : Fin c, boolToZMod2 (z i) • b i) *
        (∑ j : Fin c, boolToZMod2 (z j) • b j ^ 2) =
        ∑ q : Fin c × Fin c, (boolToZMod2 (z q.1) • b q.1) * (boolToZMod2 (z q.2) • b q.2 ^ 2) := by
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    rw [h12, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm]
    congr 1
    cases z p.1.1 <;> cases z p.1.2 <;> cases z p.2 <;> simp [boolToZMod2_false, boolToZMod2_true]
  rw [h7, fieldTraceZ_sum hc0]
  refine Finset.sum_congr rfl fun p _ => by rw [fieldTraceZ_smul]

/-- Exact state vector prepared by `flatEncCodes c hc` on `|x 0^{c-1}⟩`. -/
private theorem flatEnc_run_eq {c : ℕ} (hc : 3 ≤ c) (x : Bool) :
    let hc0 : c ≠ 0 := by omega
    Circuit.run (Circuit.ofCodes c (flatEncCodes c hc)) (flatInput c x) =
      ∑ z : Fin c → Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ c *
          (-1 : ℂ) ^ (boolToZMod2 (x && z ⟨0, by omega⟩) +
            boolToZMod2 x *
              fieldTraceZ c ((BinaryField.equivBits hc0).symm
                (Function.update z ⟨0, by omega⟩ false) ^ 3) +
            fieldTraceZ c ((BinaryField.equivBits hc0).symm z ^ 7)).val) • ket z := by
  intro hc0
  have h1c : 1 + (c - 1) ≤ c := by omega
  have h0c : 0 < c := by omega
  dsimp only [Circuit.run, flatEncCodes]
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_append]
  have hzero : ∀ i : Fin (c - 1), flatInput c x (blockEmb 1 h1c i) = false := fun i => by
    simp [flatInput, blockEmb]
  rw [eval_hadamardCodes_ket h1c (flatInput c x) hzero, map_sum, map_sum, map_sum]
  have hterm (r : Fin (c - 1) → Bool) :
      Circuit.eval (Circuit.ofCodes c (cubicPhaseCodes c hc))
        (Circuit.eval (Circuit.ofCodes c [(true, 0, [])])
          (Circuit.eval (Circuit.ofCodes c (quadPhaseCodes c hc))
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (c - 1) •
              ket (glue (blockEmb 1 h1c) r (flatInput c x))))) =
      ∑ b0 : Bool,
        let z := Function.update (glue (blockEmb 1 h1c) r (flatInput c x)) ⟨0, h0c⟩ b0
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ c *
          (-1 : ℂ) ^ (boolToZMod2 (x && z ⟨0, h0c⟩) +
            boolToZMod2 x *
              fieldTraceZ c ((BinaryField.equivBits hc0).symm
                (Function.update z ⟨0, h0c⟩ false) ^ 3) +
            fieldTraceZ c ((BinaryField.equivBits hc0).symm z ^ 7)).val) • ket z := by
    let w := glue (blockEmb 1 h1c) r (flatInput c x)
    have hw0 : w ⟨0, h0c⟩ = x := by
      have hne : ∀ i : Fin (c - 1), blockEmb 1 h1c i ≠ ⟨0, h0c⟩ := fun i hi => by
        have := congrArg Fin.val hi; simp [blockEmb] at this
      rw [show w = glue (blockEmb 1 h1c) r (flatInput c x) from rfl, glue_of_not _ _ _ hne]
      simp [flatInput]
    rw [map_smul, map_smul, map_smul, eval_quadPhaseCodes_ket hc w, map_smul, map_smul,
      eval_hadamard_single_ket h0c w, map_sum, smul_sum, smul_sum]
    refine Finset.sum_congr rfl fun b0 _ => ?_
    rw [map_smul, eval_cubicPhaseCodes_ket hc, smul_smul, smul_smul, smul_smul]
    congr 1
    have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (c - 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ c := by
      rw [← pow_succ, show c - 1 + 1 = c by omega]
    have hsign : (if w ⟨0, h0c⟩ && b0 then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (boolToZMod2 (x && Function.update w ⟨0, h0c⟩ b0 ⟨0, h0c⟩)).val := by
      rw [hw0, Function.update_self]
      cases x <;> cases b0 <;> simp [boolToZMod2_false, boolToZMod2_true, ZMod.val_one]
    rw [Function.update_idem, hsign, hw0, neg_one_pow_zmod2_add, neg_one_pow_zmod2_add]
    linear_combination
      ((-1 : ℂ) ^ (boolToZMod2 (x && Function.update w ⟨0, h0c⟩ b0 ⟨0, h0c⟩)).val *
        (-1 : ℂ) ^ (boolToZMod2 x *
          fieldTraceZ c ((BinaryField.equivBits hc0).symm
            (Function.update w ⟨0, h0c⟩ false) ^ 3)).val *
        (-1 : ℂ) ^ (fieldTraceZ c ((BinaryField.equivBits hc0).symm
          (Function.update w ⟨0, h0c⟩ b0) ^ 7)).val) * hpow
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type']
  let e : ((Fin (c - 1) → Bool) × Bool) ≃ (Fin c → Bool) :=
    { toFun := fun p => Function.update (glue (blockEmb 1 h1c) p.1 (flatInput c x)) ⟨0, h0c⟩ p.2
      invFun := fun z => (fun i => z ⟨i.val + 1, by omega⟩, z ⟨0, h0c⟩)
      left_inv := fun ⟨r, b0⟩ => by
        ext i
        · dsimp only
          have hne : (⟨i.val + 1, by omega⟩ : Fin c) ≠ ⟨0, h0c⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          rw [Function.update_of_ne hne]
          have heq : (⟨i.val + 1, by omega⟩ : Fin c) = blockEmb 1 h1c i :=
            Fin.ext (by rw [blockEmb_apply_val])
          rw [heq, glue_apply_emb]
        · dsimp only; exact Function.update_self _ _ _
      right_inv := fun z => by
        funext i
        dsimp only
        by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, h0c⟩ := Fin.ext hi
          subst hi0; exact Function.update_self _ _ _
        · have hne : i ≠ ⟨0, h0c⟩ := fun h => hi (congrArg Fin.val h)
          rw [Function.update_of_ne hne]
          have heq : i = blockEmb 1 h1c ⟨i.val - 1, by omega⟩ :=
            Fin.ext (by rw [blockEmb_apply_val]; dsimp only; omega)
          rw [heq, glue_apply_emb]
          rfl }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-! ### Part 3: Pauli matrix factorization, Weyl squaring, and kernel bound `≤ 32` -/

private def pauliXBit : SinglePauli → Bool
  | .I => false
  | .X => true
  | .Y => true
  | .Z => false

private def pauliZBit : SinglePauli → Bool
  | .I => false
  | .X => false
  | .Y => true
  | .Z => true

private def pauliCoeff : SinglePauli → ℂ
  | .I => 1
  | .X => 1
  | .Y => Complex.I
  | .Z => 1

private theorem norm_pauliCoeff (p : SinglePauli) : ‖pauliCoeff p‖ = 1 := by
  cases p <;> simp [pauliCoeff]

private theorem singlePauliMatrix_eq_factor (p : SinglePauli) (y x : Bool) :
    singlePauliMatrix p y x =
      if y = xor x (pauliXBit p) then
        pauliCoeff p * (-1 : ℂ) ^ (boolToZMod2 (pauliZBit p && x)).val
      else 0 := by
  cases p <;> cases y <;> cases x <;>
    simp [singlePauliMatrix_I, singlePauliMatrix_X, singlePauliMatrix_Y, singlePauliMatrix_Z,
      pauliX_apply, pauliY_apply, pauliZ_apply, pauliXBit, pauliZBit, pauliCoeff,
      boolToZMod2_false, boolToZMod2_true, ZMod.val_one]

/-- Weyl squaring bound for a Boolean function `Q` on an `𝔽₂`-vector space `H`:
`‖∑_{h ∈ H} (-1)^{Q(h)}‖² ≤ |H| · |{v ∈ H | ∀ u ∈ H, Q(u + v) + Q(u) + Q(v) + Q(0) = 0}|`
when `Q(u + v) + Q(u) + Q(v) + Q(0)` is bilinear in `u`. -/
private theorem weyl_squaring_bound {H : Type*} [Fintype H] [AddCommGroup H]
    (Q : H → ZMod 2)
    (hbilin : ∀ u₁ u₂ v : H,
      (Q (u₁ + u₂ + v) + Q (u₁ + u₂) + Q v + Q 0) =
        (Q (u₁ + v) + Q u₁ + Q v + Q 0) + (Q (u₂ + v) + Q u₂ + Q v + Q 0)) :
    ‖∑ h : H, (-1 : ℂ) ^ (Q h).val‖ ^ 2 ≤
      (Fintype.card H : ℝ) *
        ((Finset.univ.filter fun v : H =>
          ∀ u : H, Q (u + v) + Q u + Q v + Q 0 = 0).card : ℝ) := by
  classical
  let S : ℂ := ∑ h : H, (-1 : ℂ) ^ (Q h).val
  have hS_real : star S = S := by
    simp only [S, star_sum, star_pow, star_neg, star_one]
  have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * S := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, hS_real]
  have hSS : S * S = ∑ v : H, (-1 : ℂ) ^ (Q v + Q 0).val *
      ∑ u : H, (-1 : ℂ) ^ (Q (u + v) + Q u + Q v + Q 0).val := by
    dsimp only [S]
    rw [Finset.sum_mul_sum]
    have hre : (∑ u : H, ∑ w : H, (-1 : ℂ) ^ (Q u).val * (-1 : ℂ) ^ (Q w).val) =
        ∑ u : H, ∑ v : H, (-1 : ℂ) ^ (Q u).val * (-1 : ℂ) ^ (Q (u + v)).val := by
      refine Finset.sum_congr rfl fun u _ => ?_
      exact (Fintype.sum_equiv (Equiv.addLeft u) _ _ fun _ => rfl).symm
    rw [hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add]
    congr 2
    have h1 : Q v + Q 0 + (Q (u + v) + Q u + Q v + Q 0) = Q u + Q (u + v) := by
      have hv := zmod2_add_self (Q v)
      have h0 := zmod2_add_self (Q 0)
      calc
        Q v + Q 0 + (Q (u + v) + Q u + Q v + Q 0)
            = Q u + Q (u + v) + (Q v + Q v) + (Q 0 + Q 0) := by ring
        _ = Q u + Q (u + v) := by rw [hv, h0, add_zero, add_zero]
    rw [h1]
  have hinner (v : H) :
      (∑ u : H, (-1 : ℂ) ^ (Q (u + v) + Q u + Q v + Q 0).val) =
        if ∀ u : H, Q (u + v) + Q u + Q v + Q 0 = 0 then (Fintype.card H : ℂ) else 0 := by
    by_cases hv : ∀ u : H, Q (u + v) + Q u + Q v + Q 0 = 0
    · rw [ite_eq_left hv]
      simp [hv]
    · rw [ite_eq_right hv]
      push Not at hv
      obtain ⟨u₀, hu₀⟩ := hv
      have hu₀1 : Q (u₀ + v) + Q u₀ + Q v + Q 0 = 1 := by
        rcases zmod2_eq_zero_or_one (Q (u₀ + v) + Q u₀ + Q v + Q 0) with h0 | h1
        · exact absurd h0 hu₀
        · exact h1
      have hshift :
          (∑ u : H, (-1 : ℂ) ^ (Q (u + v) + Q u + Q v + Q 0).val) =
          -(∑ u : H, (-1 : ℂ) ^ (Q (u + v) + Q u + Q v + Q 0).val) := by
        rw [← Finset.sum_neg_distrib]
        refine (Fintype.sum_equiv (Equiv.addRight u₀) _ _ fun u => ?_).symm
        dsimp only [Equiv.coe_addRight]
        rw [hbilin u u₀ v, hu₀1,
          neg_one_pow_zmod2_add (Q (u + v) + Q u + Q v + Q 0) 1,
          ZMod.val_one, pow_one, mul_neg_one]
      have h2 : (2 : ℂ) * ∑ u : H, (-1 : ℂ) ^ (Q (u + v) + Q u + Q v + Q 0).val = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm : ‖S‖ ^ 2 = ‖S * S‖ := by
    rw [← hsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hnorm, hSS]
  simp_rw [hinner]
  refine (norm_sum_le _ _).trans ?_
  have hterm (v : H) :
      ‖(-1 : ℂ) ^ (Q v + Q 0).val *
        (if ∀ u : H, Q (u + v) + Q u + Q v + Q 0 = 0 then (Fintype.card H : ℂ) else 0)‖ =
      if ∀ u : H, Q (u + v) + Q u + Q v + Q 0 = 0 then (Fintype.card H : ℝ) else 0 := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact le_rfl

/-- Explicit Pauli-flatness bound for `flatEncCodes c hc`: for every `x, y ∈ {0, 1}` and every
non-identity Pauli string `P ∈ 𝒫_c \ {I^{⊗ c}}`,
`‖⟨ψ_x | P | ψ_y⟩‖ ≤ 8 / (√2)^c`. -/
theorem pauli_flat_inner_bound {c : ℕ} (hc : 3 ≤ c) (x y : Bool)
    {P : PauliString c} (hP : P ≠ pauliIdentity c) :
    ‖⟪Circuit.run (Circuit.ofCodes c (flatEncCodes c hc)) (flatInput c x),
        Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix P)
          (Circuit.run (Circuit.ofCodes c (flatEncCodes c hc)) (flatInput c y))⟫_ℂ‖ ≤
      8 / (Real.sqrt 2) ^ c := by
  have hc0 : c ≠ 0 := by omega
  have h0c : 0 < c := by omega
  let φ : (Fin c → Bool) ≃+ BinaryField c := (BinaryField.equivBits hc0).symm
  let ψx := Circuit.run (Circuit.ofCodes c (flatEncCodes c hc)) (flatInput c x)
  let ψy := Circuit.run (Circuit.ofCodes c (flatEncCodes c hc)) (flatInput c y)
  let α : Fin c → Bool := fun i => pauliXBit (P i)
  let β : Fin c → Bool := fun i => pauliZBit (P i)
  let ph (b : Bool) (z : Fin c → Bool) : ZMod 2 :=
    boolToZMod2 (b && z ⟨0, h0c⟩) +
      boolToZMod2 b * fieldTraceZ c (φ (Function.update z ⟨0, h0c⟩ false) ^ 3) +
      fieldTraceZ c (φ z ^ 7)
  have hamp_apply (b : Bool) (z : Fin c → Bool) :
      (Circuit.run (Circuit.ofCodes c (flatEncCodes c hc)) (flatInput c b)).ofLp z =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ c * (-1 : ℂ) ^ (ph b z).val := by
    rw [flatEnc_run_eq hc b, WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single z]
    · simp [ket_apply, ph, φ]
    · intro w _ hw; simp [ket_apply, Ne.symm hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Rewrite the inner product as a normalized character sum `2^{-c} · ω · ∑_z (-1)^{Φ(z)}`.
  have hinner_eq :
      ⟪ψx, Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix P) ψy⟫_ℂ =
        (((2 : ℝ) ^ c)⁻¹ : ℂ) * (∏ i : Fin c, pauliCoeff (P i)) *
          ∑ z : Fin c → Bool,
            (-1 : ℂ) ^ (ph x (z + α) + ph y z +
              ∑ i : Fin c, boolToZMod2 (β i && z i)).val := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (Matrix.mulVec (pauliMatrix P) ψy.ofLp) ⬝ᵥ star ψx.ofLp = _
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hmul_amp : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ c * star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ c) =
        (((2 : ℝ) ^ c)⁻¹ : ℂ) := by
      have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
          (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [star_pow, ← mul_pow, h1, ← Complex.ofReal_pow, inv_pow]
      push_cast; rfl
    have hrow (z : Fin c → Bool) :
        (∑ w : Fin c → Bool, pauliMatrix P w z * ψy.ofLp z * star (ψx.ofLp w)) =
          (((2 : ℝ) ^ c)⁻¹ : ℂ) * (∏ i : Fin c, pauliCoeff (P i)) *
            (-1 : ℂ) ^ (ph x (z + α) + ph y z + ∑ i : Fin c, boolToZMod2 (β i && z i)).val := by
      have hpmat (w : Fin c → Bool) :
          pauliMatrix P w z =
            if w = z + α then
              (∏ i : Fin c, pauliCoeff (P i)) *
                (-1 : ℂ) ^ (∑ i : Fin c, boolToZMod2 (β i && z i)).val
            else 0 := by
        rw [pauliMatrix_apply]
        simp_rw [singlePauliMatrix_eq_factor]
        by_cases hw : w = z + α
        · rw [ite_eq_left hw]
          have hwi (i : Fin c) : w i = xor (z i) (pauliXBit (P i)) := by
            rw [hw, Pi.add_apply, Bool.add_eq_xor]
          simp_rw [hwi, ite_true, Finset.prod_mul_distrib, neg_one_pow_zmod2_sum]
          rfl
        · rw [ite_eq_right hw]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          have hne : w i ≠ xor (z i) (pauliXBit (P i)) := by
            simpa [Pi.add_apply, Bool.add_eq_xor, α] using hi
          rw [ite_eq_right hne]
      simp_rw [hpmat]
      rw [Finset.sum_eq_single (z + α)]
      · rw [ite_eq_left rfl, hamp_apply y z, hamp_apply x (z + α), star_mul']
        have hst : star ((-1 : ℂ) ^ (ph x (z + α)).val) = (-1 : ℂ) ^ (ph x (z + α)).val := by
          rw [star_pow, star_neg, star_one]
        rw [hst, neg_one_pow_zmod2_add (ph x (z + α) + ph y z),
          neg_one_pow_zmod2_add (ph x (z + α))]
        linear_combination
          ((∏ i : Fin c, pauliCoeff (P i)) *
            (-1 : ℂ) ^ (∑ i : Fin c, boolToZMod2 (β i && z i)).val *
            (-1 : ℂ) ^ (ph y z).val * (-1 : ℂ) ^ (ph x (z + α)).val) * hmul_amp
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hrow, ← Finset.mul_sum]
  rw [hinner_eq, norm_mul, norm_mul, norm_prod]
  simp_rw [norm_pauliCoeff, Finset.prod_const_one, mul_one]
  have hnorm_inv : ‖((((2 : ℝ) ^ c)⁻¹ : ℝ) : ℂ)‖ = ((2 : ℝ) ^ c)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2pow_eq : ((2 : ℝ) ^ c) = ((Real.sqrt 2) ^ c) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  -- Convert `((2 : ℝ) ^ c)⁻¹ : ℂ` cast.
  have hnorm_inv' : ‖(((2 : ℝ) ^ c)⁻¹ : ℂ)‖ = ((2 : ℝ) ^ c)⁻¹ := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] using hnorm_inv
  rw [hnorm_inv']
  -- Now split into Case 3 (`α = 0 ∧ x = y`, sum = 0) vs Cases 1 & 2 (`α ≠ 0 ∨ x ≠ y`, Weyl bound).
  by_cases hcase3 : α = 0 ∧ x = y
  · obtain ⟨hα0, rfl⟩ := hcase3
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      apply hP
      funext i
      have hαi := congrFun hα0 i
      have hβi := congrFun hβ0 i
      cases hPi : P i <;>
        simp [α, β, pauliXBit, pauliZBit, hPi, pauliIdentity_apply] at hαi hβi ⊢
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin c, β i₀ = true := by
      by_contra hall
      push Not at hall
      apply hβ_ne
      funext i
      exact Bool.eq_false_iff.mpr (hall i)
    have hsum0 :
        (∑ z : Fin c → Bool,
          (-1 : ℂ) ^ (ph x (z + α) + ph x z + ∑ i : Fin c, boolToZMod2 (β i && z i)).val) = 0 := by
      have hsimp (z : Fin c → Bool) :
          ph x (z + α) + ph x z + ∑ i : Fin c, boolToZMod2 (β i && z i) =
            ∑ i : Fin c, boolToZMod2 (β i && z i) := by
        rw [hα0, add_zero, zmod2_add_self, zero_add]
      simp_rw [hsimp]
      let flip : (Fin c → Bool) ≃ (Fin c → Bool) :=
        Equiv.addRight (fun i => decide (i = i₀))
      have hneg :
          (∑ z : Fin c → Bool, (-1 : ℂ) ^ (∑ i : Fin c, boolToZMod2 (β i && z i)).val) =
          -(∑ z : Fin c → Bool, (-1 : ℂ) ^ (∑ i : Fin c, boolToZMod2 (β i && z i)).val) := by
        rw [← Finset.sum_neg_distrib]
        refine (Fintype.sum_equiv flip _ _ fun z => ?_).symm
        simp only [flip, Equiv.coe_addRight, neg_one_pow_zmod2_sum]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hrest :
            (∏ i ∈ Finset.univ.erase i₀,
              (-1 : ℂ) ^ (boolToZMod2 (β i && (z + fun j => decide (j = i₀)) i)).val) =
            ∏ i ∈ Finset.univ.erase i₀, (-1 : ℂ) ^ (boolToZMod2 (β i && z i)).val := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          simp [Pi.add_apply, Bool.add_eq_xor, hne]
        rw [hrest]
        have hflip_i0 :
            (-1 : ℂ) ^ (boolToZMod2 (β i₀ && (z + fun j => decide (j = i₀)) i₀)).val =
            -((-1 : ℂ) ^ (boolToZMod2 (β i₀ && z i₀)).val) := by
          simp only [hi₀, Pi.add_apply, Bool.add_eq_xor, decide_true, Bool.true_and]
          cases z i₀ <;> simp [boolToZMod2_false, boolToZMod2_true, ZMod.val_one]
        rw [hflip_i0, neg_mul]
      have h2 : (2 : ℂ) *
          ∑ z : Fin c → Bool, (-1 : ℂ) ^ (∑ i : Fin c, boolToZMod2 (β i && z i)).val = 0 := by
        linear_combination hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hsum0, norm_zero, mul_zero]
    positivity
  · -- Cases 1 & 2: `α ≠ 0 ∨ x ≠ y`. Split `z = (z_0, h)` into `z_0 = false` and `z_0 = true`.
    have hor : α ≠ 0 ∨ x ≠ y := not_and_or.mp hcase3
    let a : BinaryField c := φ α
    let δ : BinaryField c := if x = y then 0 else 1
    have haδ : a ≠ 0 ∨ δ ≠ 0 := by
      rcases hor with hα | hxy
      · exact Or.inl fun h0 => hα (φ.injective (by change a = φ 0; rw [h0, map_zero]))
      · exact Or.inr (by simp [δ, hxy])
    -- Define the hyperplane `H = Fin (c - 1) → Bool` embedded at coordinates `1 .. c - 1`.
    let embH (h : Fin (c - 1) → Bool) : Fin c → Bool :=
      fun i => if hi : i.val = 0 then false else h ⟨i.val - 1, by omega⟩
    let φH : (Fin (c - 1) → Bool) →+ BinaryField c :=
      { toFun := fun h => φ (embH h)
        map_zero' := by
          have : embH 0 = 0 := funext fun i => by simp [embH]
          rw [this, map_zero]
        map_add' := fun h₁ h₂ => by
          have : embH (h₁ + h₂) = embH h₁ + embH h₂ := funext fun i => by
            by_cases hi : i.val = 0 <;> simp [embH, hi, Bool.zero_eq_false]
          rw [this, map_add] }
    have hφH_inj : Function.Injective φH := fun h₁ h₂ heq => by
      have hemb := φ.injective heq
      funext i
      have hi := congrFun hemb ⟨i.val + 1, by omega⟩
      simpa [embH] using hi
    -- For each fixed `z0 : Bool`, bound `‖∑_{h : H} (-1)^{Q_{z0}(h)}‖ ≤ 4 * (√2)^c`.
    let zOf (z0 : Bool) (h : Fin (c - 1) → Bool) : Fin c → Bool :=
      Function.update (embH h) ⟨0, h0c⟩ z0
    have hsplit_sum :
        (∑ z : Fin c → Bool,
          (-1 : ℂ) ^ (ph x (z + α) + ph y z + ∑ i : Fin c, boolToZMod2 (β i && z i)).val) =
        ∑ z0 : Bool, ∑ h : Fin (c - 1) → Bool,
          (-1 : ℂ) ^ (ph x (zOf z0 h + α) + ph y (zOf z0 h) +
            ∑ i : Fin c, boolToZMod2 (β i && zOf z0 h i)).val := by
      let eZ : (Bool × (Fin (c - 1) → Bool)) ≃ (Fin c → Bool) :=
        { toFun := fun p => zOf p.1 p.2
          invFun := fun z => (z ⟨0, h0c⟩, fun i => z ⟨i.val + 1, by omega⟩)
          left_inv := fun ⟨z0, h⟩ => by
            ext i
            · dsimp only; exact Function.update_self _ _ _
            · dsimp only; simp [zOf, embH]
          right_inv := fun z => by
            funext i
            dsimp only
            by_cases hi : i.val = 0
            · have hi0 : i = ⟨0, h0c⟩ := Fin.ext hi
              subst hi0; exact Function.update_self _ _ _
            · have hne : i ≠ ⟨0, h0c⟩ := fun he => hi (congrArg Fin.val he)
              simp only [zOf, Function.update_of_ne hne, embH, hi, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp only; omega) }
      rw [← Fintype.sum_equiv eZ _ _ fun _ => rfl, Fintype.sum_prod_type]
      rfl
    -- Compute the bilinearization `Δ_u Δ_v Q_{z0}` cleanly via `P_{a, δ}(v)`.
    let Ppoly : (BinaryField c)[X] :=
      C (a ^ 8) * X ^ 16 + C (a ^ 2 + a ^ 16 + δ) * X ^ 8 +
        C (a + a ^ 8 + δ) * X ^ 2 + C (a ^ 2) * X
    have hPpoly_deg : Ppoly.natDegree ≤ 16 := by
      have hle1 : (C (a ^ 8) * X ^ 16).natDegree ≤ 16 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hle2 : (C (a ^ 2 + a ^ 16 + δ) * X ^ 8).natDegree ≤ 16 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hle3 : (C (a + a ^ 8 + δ) * X ^ 2).natDegree ≤ 16 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hle4 : (C (a ^ 2) * X).natDegree ≤ 16 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      dsimp only [Ppoly]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le hle1 hle2)) hle3)) hle4)
    have hPpoly_eval (w : BinaryField c) :
        Ppoly.eval w = a ^ 8 * w ^ 16 + (a ^ 2 + a ^ 16 + δ) * w ^ 8 +
          (a + a ^ 8 + δ) * w ^ 2 + a ^ 2 * w := by
      simp [Ppoly]
    -- Bound the orthogonal complement `{w : F | ∀ u : H, Tr(φH(u)^4 * w) = 0}` to size `≤ 2`.
    have horth_card :
        (Finset.univ.filter fun w : BinaryField c =>
          ∀ u : Fin (c - 1) → Bool, fieldTraceZ c (φH u ^ 4 * w) = 0).card ≤ 2 := by
      let W := Finset.univ.filter fun w : BinaryField c =>
        ∀ u : Fin (c - 1) → Bool, fieldTraceZ c (φH u ^ 4 * w) = 0
      -- `f(w) = fieldTraceZ c (1 * w)` is injective on `W`? Wait: `φH(H)` has codimension 1 in `F`,
      -- and `u ↦ u^4` is a bijection on `F`, so `φH(H)^4` is a hyperplane missing some `r₀`.
      have hH4_card : (Finset.univ.image fun u : Fin (c - 1) → Bool => φH u ^ 4).card =
          2 ^ (c - 1) := by
        have hinj : Function.Injective (fun u : Fin (c - 1) → Bool => φH u ^ 4) := by
          intro u₁ u₂ heq
          dsimp only at heq
          have hsub : (φH u₁ + φH u₂) ^ 4 = 0 := by
            rw [show (4 : ℕ) = 2 ^ 2 from rfl, add_pow_char_pow (φH u₁) (φH u₂) 2 2,
              show (2 : ℕ) ^ 2 = 4 from rfl, heq, binaryField_add_self]
          have hadd0 : φH u₁ + φH u₂ = 0 := eq_zero_of_pow_eq_zero hsub
          have hadd_eq : φH (u₁ + u₂) = 0 := by rwa [map_add]
          have hu_eq : u₁ + u₂ = 0 := hφH_inj (by rw [hadd_eq, map_zero])
          funext i
          have hi := congrFun hu_eq i
          simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor, Bool.zero_eq_false] at hi
          cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp [h1, h2] at hi ⊢
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      -- Pick `r₀ ∈ F \ image (φH · ^ 4)`. Then `w ↦ fieldTraceZ c (r₀ * w)` is injective on `W`.
      have hex_r0 : ∃ r₀ : BinaryField c, ∀ u : Fin (c - 1) → Bool, φH u ^ 4 ≠ r₀ := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (BinaryField c)) ⊆
            Finset.univ.image (fun u : Fin (c - 1) → Bool => φH u ^ 4) := fun w _ => by
          obtain ⟨u, hu⟩ := hall w
          exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, BinaryField.card hc0, hH4_card] at hle
        have hlt : 2 ^ (c - 1) < 2 ^ c := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      obtain ⟨r₀, hr₀⟩ := hex_r0
      have hspan_F (z : BinaryField c) :
          ∃ u : Fin (c - 1) → Bool, z = φH u ^ 4 ∨ z = φH u ^ 4 + r₀ := by
        let S0 := Finset.univ.image (fun u : Fin (c - 1) → Bool => φH u ^ 4)
        let S1 := S0.image (· + r₀)
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro y hy0 hy1
          obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hy0
          obtain ⟨y', hy', hy1'⟩ := Finset.mem_image.mp hy1
          obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hy'
          have hsum : φH (u₁ + u₂) ^ 4 = r₀ := by
            rw [map_add, show (4 : ℕ) = 2 ^ 2 from rfl, add_pow_char_pow (φH u₁) (φH u₂) 2 2,
              show (2 : ℕ) ^ 2 = 4 from rfl]
            calc
              φH u₁ ^ 4 + φH u₂ ^ 4 = (φH u₂ ^ 4 + r₀) + φH u₂ ^ 4 := by rw [← hy1']
              _ = (φH u₂ ^ 4 + φH u₂ ^ 4) + r₀ := by ring
              _ = r₀ := by rw [binaryField_add_self, zero_add]
          exact hr₀ (u₁ + u₂) hsum
        have hcard_union : (S0 ∪ S1).card = Fintype.card (BinaryField c) := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
            (add_left_injective r₀), hH4_card, BinaryField.card hc0, ← two_mul, ← pow_succ',
            show c - 1 + 1 = c by omega]
        have huniv : S0 ∪ S1 = Finset.univ := Finset.eq_univ_of_card _ hcard_union
        have hz : z ∈ S0 ∪ S1 := by rw [huniv]; exact Finset.mem_univ z
        rcases Finset.mem_union.mp hz with h0 | h1
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h0
          exact ⟨u, Or.inl rfl⟩
        · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy'
          exact ⟨u, Or.inr rfl⟩
      have hcard_map : W.card ≤ (Finset.univ : Finset (ZMod 2)).card := by
        refine Finset.card_le_card_of_injOn (fun w => fieldTraceZ c (r₀ * w))
          (fun _ _ => Finset.mem_univ _) ?_
        intro w₁ hw₁ w₂ hw₂ htr
        rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
        by_contra hne
        have hdiff_ne : w₁ + w₂ ≠ 0 := by
          intro h0
          apply hne
          calc w₁ = w₁ + (w₂ + w₂) := by rw [binaryField_add_self, add_zero]
            _ = (w₁ + w₂) + w₂ := by ring
            _ = w₂ := by rw [h0, zero_add]
        obtain ⟨t₀, ht₀⟩ := exists_fieldTraceZ_eq_one hc0
        let z := t₀ * (w₁ + w₂)⁻¹
        have htr_z : fieldTraceZ c (z * (w₁ + w₂)) = 1 := by
          simp [z, mul_assoc, inv_mul_cancel₀ hdiff_ne, ht₀]
        obtain ⟨u, hu | hu⟩ := hspan_F z
        · have h0 : fieldTraceZ c (z * (w₁ + w₂)) = 0 := by
            rw [hu, mul_add, fieldTraceZ_add hc0, hw₁.2 u, hw₂.2 u, add_zero]
          rw [h0] at htr_z; exact zero_ne_one htr_z
        · have h0 : fieldTraceZ c (z * (w₁ + w₂)) = 0 := by
            dsimp only at htr
            rw [hu, add_mul, mul_add, mul_add, fieldTraceZ_add hc0, fieldTraceZ_add hc0,
              fieldTraceZ_add hc0, hw₁.2 u, hw₂.2 u, zero_add, zero_add, htr, zmod2_add_self]
          rw [h0] at htr_z; exact zero_ne_one htr_z
      simpa using hcard_map
    -- Bound each slice `z0 : Bool` by `4 * (√2)^c`.
    have hslice (z0 : Bool) :
        ‖∑ h : Fin (c - 1) → Bool,
          (-1 : ℂ) ^ (ph x (zOf z0 h + α) + ph y (zOf z0 h) +
            ∑ i : Fin c, boolToZMod2 (β i && zOf z0 h i)).val‖ ≤
          4 * (Real.sqrt 2) ^ c := by
      let Q (h : Fin (c - 1) → Bool) : ZMod 2 :=
        ph x (zOf z0 h + α) + ph y (zOf z0 h) + ∑ i : Fin c, boolToZMod2 (β i && zOf z0 h i)
      -- Prove `Q(u+v) + Q(u) + Q(v) + Q(0) = Tr(φH(u)^4 * Ppoly(φH(v)))`.
      have hB_eq (u v : Fin (c - 1) → Bool) :
          Q (u + v) + Q u + Q v + Q 0 = fieldTraceZ c (φH u ^ 4 * Ppoly.eval (φH v)) := by
        have hsq_add (r s : BinaryField c) : (r + s) ^ 2 = r ^ 2 + s ^ 2 :=
          add_pow_char r s 2
        have h4_add (r s : BinaryField c) : (r + s) ^ 4 = r ^ 4 + s ^ 4 := by
          rw [show (4 : ℕ) = 2 ^ 2 from rfl]; exact add_pow_char_pow r s 2 2
        have hdd_const (K : ZMod 2) : K + K + K + K = 0 := by
          calc K + K + K + K = (K + K) + (K + K) := by ring
            _ = 0 := by rw [zmod2_add_self]
        have hzOf_0 (h : Fin (c - 1) → Bool) : zOf z0 h ⟨0, h0c⟩ = z0 :=
          Function.update_self _ _ _
        have hzOf_add (h : Fin (c - 1) → Bool) : zOf z0 h = embH h + zOf z0 0 := by
          funext i
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, h0c⟩ := Fin.ext hi
            subst hi0
            simp [zOf, embH, Pi.add_apply, Bool.add_eq_xor]
          · have hne : i ≠ ⟨0, h0c⟩ := fun he => hi (congrArg Fin.val he)
            simp [zOf, Function.update_of_ne hne, embH, hi, Pi.add_apply]
        have hφ_zOf (h : Fin (c - 1) → Bool) : φ (zOf z0 h) = φH h + φ (zOf z0 0) := by
          rw [hzOf_add, map_add]; rfl
        have hupd_zOf (h : Fin (c - 1) → Bool) :
            Function.update (zOf z0 h) ⟨0, h0c⟩ false = embH h := by
          funext i
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, h0c⟩ := Fin.ext hi
            subst hi0; simp [zOf, embH]
          · have hne : i ≠ ⟨0, h0c⟩ := fun he => hi (congrArg Fin.val he)
            simp [zOf, Function.update_of_ne hne]
        have hupd_zOf_α (h : Fin (c - 1) → Bool) :
            Function.update (zOf z0 h + α) ⟨0, h0c⟩ false =
              embH h + Function.update α ⟨0, h0c⟩ false := by
          funext i
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, h0c⟩ := Fin.ext hi
            subst hi0; simp [embH, Pi.add_apply, Bool.add_eq_xor]
          · have hne : i ≠ ⟨0, h0c⟩ := fun he => hi (congrArg Fin.val he)
            simp [zOf, Function.update_of_ne hne, Pi.add_apply]
        -- Cubic difference `(w + a)^7 + w^7` at `w = φH h + c₀`.
        let c₀ : BinaryField c := φ (zOf z0 0)
        have h7_dd :
            fieldTraceZ c ((φH (u + v) + c₀ + a) ^ 7) + fieldTraceZ c ((φH (u + v) + c₀) ^ 7) +
            (fieldTraceZ c ((φH u + c₀ + a) ^ 7) + fieldTraceZ c ((φH u + c₀) ^ 7)) +
            (fieldTraceZ c ((φH v + c₀ + a) ^ 7) + fieldTraceZ c ((φH v + c₀) ^ 7)) +
            (fieldTraceZ c ((φH 0 + c₀ + a) ^ 7) + fieldTraceZ c ((φH 0 + c₀) ^ 7)) =
            fieldTraceZ c (φH u ^ 4 * (a ^ 8 * φH v ^ 16 + (a ^ 2 + a ^ 16) * φH v ^ 8 +
              (a + a ^ 8) * φH v ^ 2 + a ^ 2 * φH v)) := by
          have hexp7 (r : BinaryField c) :
              (r + a) ^ 7 + r ^ 7 =
                a * (r ^ 4 * r ^ 2) + a ^ 2 * (r ^ 4 * r) + a ^ 4 * (r ^ 2 * r) +
                a ^ 3 * r ^ 4 + a ^ 5 * r ^ 2 + a ^ 6 * r + a ^ 7 := by
            have hstep : (r + a) ^ 7 = (r + a) * (r ^ 2 + a ^ 2) * (r ^ 4 + a ^ 4) := by
              rw [← hsq_add, ← h4_add]; ring
            rw [hstep]
            have hchar7 : r ^ 7 + r ^ 7 = 0 := binaryField_add_self (r ^ 7)
            linear_combination hchar7
          rw [← fieldTraceZ_add hc0, ← fieldTraceZ_add hc0, ← fieldTraceZ_add hc0,
            ← fieldTraceZ_add hc0, ← fieldTraceZ_add hc0, ← fieldTraceZ_add hc0,
            ← fieldTraceZ_add hc0, hexp7, hexp7, hexp7, hexp7, map_zero, zero_add, map_add]
          let U := φH u
          let V := φH v
          have hbin :
              (a * ((U + V + c₀) ^ 4 * (U + V + c₀) ^ 2) +
                a ^ 2 * ((U + V + c₀) ^ 4 * (U + V + c₀)) +
                a ^ 4 * ((U + V + c₀) ^ 2 * (U + V + c₀)) + a ^ 3 * (U + V + c₀) ^ 4 +
                a ^ 5 * (U + V + c₀) ^ 2 + a ^ 6 * (U + V + c₀) + a ^ 7) +
              (a * ((U + c₀) ^ 4 * (U + c₀) ^ 2) + a ^ 2 * ((U + c₀) ^ 4 * (U + c₀)) +
                a ^ 4 * ((U + c₀) ^ 2 * (U + c₀)) + a ^ 3 * (U + c₀) ^ 4 +
                a ^ 5 * (U + c₀) ^ 2 + a ^ 6 * (U + c₀) + a ^ 7) +
              ((a * ((V + c₀) ^ 4 * (V + c₀) ^ 2) + a ^ 2 * ((V + c₀) ^ 4 * (V + c₀)) +
                a ^ 4 * ((V + c₀) ^ 2 * (V + c₀)) + a ^ 3 * (V + c₀) ^ 4 +
                a ^ 5 * (V + c₀) ^ 2 + a ^ 6 * (V + c₀) + a ^ 7)) +
              (a * (c₀ ^ 4 * c₀ ^ 2) + a ^ 2 * (c₀ ^ 4 * c₀) +
                a ^ 4 * (c₀ ^ 2 * c₀) + a ^ 3 * c₀ ^ 4 +
                a ^ 5 * c₀ ^ 2 + a ^ 6 * c₀ + a ^ 7) =
              a * (U ^ 4 * V ^ 2) + a * (U ^ 2 * V ^ 4) +
              a ^ 2 * (U ^ 4 * V) + a ^ 2 * (U * V ^ 4) +
              a ^ 4 * (U ^ 2 * V) + a ^ 4 * (U * V ^ 2) := by
            have h2 := hsq_add
            have h4 := h4_add
            simp only [h4 (U + V) c₀, h4 U V, h4 U c₀, h4 V c₀,
              h2 (U + V) c₀, h2 U V, h2 U c₀, h2 V c₀]
            have htwo : (2 : BinaryField c) = 0 := CharP.cast_eq_zero (BinaryField c) 2
            have hfour : (4 : BinaryField c) = 0 := by
              rw [show (4 : BinaryField c) = 2 * 2 by ring, htwo, zero_mul]
            ring_nf
            linear_combination
              (a * U ^ 6 + a * U ^ 4 * c₀ ^ 2 + a * U ^ 2 * c₀ ^ 4 + a * V ^ 6 +
                a * V ^ 4 * c₀ ^ 2 + a * V ^ 2 * c₀ ^ 4 + a ^ 2 * U ^ 5 + a ^ 2 * U ^ 4 * c₀ +
                a ^ 2 * U * c₀ ^ 4 + a ^ 2 * V ^ 5 + a ^ 2 * V ^ 4 * c₀ + a ^ 2 * V * c₀ ^ 4 +
                a ^ 3 * U ^ 4 + a ^ 3 * V ^ 4 + a ^ 4 * U ^ 3 + a ^ 4 * U ^ 2 * c₀ +
                a ^ 4 * U * c₀ ^ 2 + a ^ 4 * V ^ 3 + a ^ 4 * V ^ 2 * c₀ + a ^ 4 * V * c₀ ^ 2 +
                a ^ 5 * U ^ 2 + a ^ 5 * V ^ 2 + a ^ 6 * U + a ^ 6 * V) * htwo +
              (a * c₀ ^ 6 + a ^ 2 * c₀ ^ 5 + a ^ 3 * c₀ ^ 4 + a ^ 4 * c₀ ^ 3 + a ^ 5 * c₀ ^ 2 +
                a ^ 6 * c₀ + a ^ 7) * hfour
          rw [hbin]
          simp only [fieldTraceZ_add hc0]
          have ht1 : fieldTraceZ c (a * (U ^ 2 * V ^ 4)) =
              fieldTraceZ c (U ^ 4 * (a ^ 2 * V ^ 8)) := by
            rw [← fieldTraceZ_pow_two hc0]; congr 1; ring
          have ht2 : fieldTraceZ c (a ^ 2 * (U * V ^ 4)) =
              fieldTraceZ c (U ^ 4 * (a ^ 8 * V ^ 16)) := by
            rw [← fieldTraceZ_pow_four hc0]; congr 1; ring
          have ht3 : fieldTraceZ c (a ^ 4 * (U ^ 2 * V)) =
              fieldTraceZ c (U ^ 4 * (a ^ 8 * V ^ 2)) := by
            rw [← fieldTraceZ_pow_two hc0]; congr 1; ring
          have ht4 : fieldTraceZ c (a ^ 4 * (U * V ^ 2)) =
              fieldTraceZ c (U ^ 4 * (a ^ 16 * V ^ 8)) := by
            rw [← fieldTraceZ_pow_four hc0]; congr 1; ring
          rw [ht1, ht2, ht3, ht4]
          simp only [← fieldTraceZ_add hc0]
          congr 1; ring
        -- Quadratic difference `(φH h + a')^3` with `x` plus `φH h^3` with `y`.
        let a' : BinaryField c := φ (Function.update α ⟨0, h0c⟩ false)
        have h3_dd (s : BinaryField c) :
            fieldTraceZ c ((φH (u + v) + s) ^ 3) + fieldTraceZ c ((φH u + s) ^ 3) +
            fieldTraceZ c ((φH v + s) ^ 3) + fieldTraceZ c ((φH 0 + s) ^ 3) =
            fieldTraceZ c (φH u ^ 4 * (φH v ^ 8 + φH v ^ 2)) := by
          rw [← fieldTraceZ_add hc0, ← fieldTraceZ_add hc0, ← fieldTraceZ_add hc0, map_zero,
            zero_add, map_add]
          let U := φH u
          let V := φH v
          have hbin :
              (U + V + s) ^ 3 + (U + s) ^ 3 + (V + s) ^ 3 + s ^ 3 =
                U ^ 2 * V + U * V ^ 2 := by
            have htwo : (2 : BinaryField c) = 0 := CharP.cast_eq_zero (BinaryField c) 2
            have hfour : (4 : BinaryField c) = 0 := by
              rw [show (4 : BinaryField c) = 2 * 2 by ring, htwo, zero_mul]
            have h3 (w : BinaryField c) : (w + s) ^ 3 = (w + s) * (w ^ 2 + s ^ 2) := by
              rw [← hsq_add]; ring
            rw [h3 (U + V), h3 U, h3 V, hsq_add U V]
            ring_nf
            linear_combination (U ^ 3 + U ^ 2 * s + U * s ^ 2 + V ^ 3 + V ^ 2 * s + V * s ^ 2) *
              htwo + s ^ 3 * hfour
          rw [hbin, fieldTraceZ_add hc0]
          have ht1 : fieldTraceZ c (U ^ 2 * V) = fieldTraceZ c (U ^ 4 * V ^ 2) := by
            rw [← fieldTraceZ_pow_two hc0]; congr 1; ring
          have ht2 : fieldTraceZ c (U * V ^ 2) = fieldTraceZ c (U ^ 4 * V ^ 8) := by
            rw [← fieldTraceZ_pow_four hc0]; congr 1; ring
          rw [ht1, ht2, ← fieldTraceZ_add hc0]
          congr 1; ring
        have hq_dd :
            boolToZMod2 x * (fieldTraceZ c ((φH (u + v) + a') ^ 3) +
              fieldTraceZ c ((φH u + a') ^ 3) + fieldTraceZ c ((φH v + a') ^ 3) +
              fieldTraceZ c ((φH 0 + a') ^ 3)) +
            boolToZMod2 y * (fieldTraceZ c ((φH (u + v) + 0) ^ 3) +
              fieldTraceZ c ((φH u + 0) ^ 3) + fieldTraceZ c ((φH v + 0) ^ 3) +
              fieldTraceZ c ((φH 0 + 0) ^ 3)) =
            fieldTraceZ c (φH u ^ 4 * (δ * φH v ^ 8 + δ * φH v ^ 2)) := by
          rw [h3_dd a', h3_dd 0, ← add_mul]
          cases x <;> cases y <;>
            simp [δ, boolToZMod2_false, boolToZMod2_true, zmod2_add_self, fieldTraceZ_zero]
        -- Linear `β ⋅ zOf z0 h` part vanishes under `Δ_u Δ_v`.
        have hlin_dd :
            (∑ i : Fin c, boolToZMod2 (β i && zOf z0 (u + v) i)) +
            (∑ i : Fin c, boolToZMod2 (β i && zOf z0 u i)) +
            (∑ i : Fin c, boolToZMod2 (β i && zOf z0 v i)) +
            (∑ i : Fin c, boolToZMod2 (β i && zOf z0 0 i)) = 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, h0c⟩ := Fin.ext hi
            subst hi0
            simp only [hzOf_0]
            exact hdd_const _
          · have hne : i ≠ ⟨0, h0c⟩ := fun he => hi (congrArg Fin.val he)
            simp only [zOf, Function.update_of_ne hne, embH, hi, ↓reduceDIte, Pi.add_apply,
              Pi.zero_apply, Bool.add_eq_xor, Bool.zero_eq_false, Bool.and_false, boolToZMod2_false,
              add_zero]
            cases β i <;> cases u ⟨i.val - 1, by omega⟩ <;> cases v ⟨i.val - 1, by omega⟩ <;>
              simp [boolToZMod2_false, boolToZMod2_true, zmod2_add_self]
        -- Constant `z0` terms vanish under `Δ_u Δ_v`.
        have hconst_x : boolToZMod2 (x && (zOf z0 (u + v) + α) ⟨0, h0c⟩) +
            boolToZMod2 (x && (zOf z0 u + α) ⟨0, h0c⟩) +
            boolToZMod2 (x && (zOf z0 v + α) ⟨0, h0c⟩) +
            boolToZMod2 (x && (zOf z0 0 + α) ⟨0, h0c⟩) = 0 := by
          simp only [Pi.add_apply, hzOf_0]; exact hdd_const _
        have hconst_y : boolToZMod2 (y && zOf z0 (u + v) ⟨0, h0c⟩) +
            boolToZMod2 (y && zOf z0 u ⟨0, h0c⟩) +
            boolToZMod2 (y && zOf z0 v ⟨0, h0c⟩) +
            boolToZMod2 (y && zOf z0 0 ⟨0, h0c⟩) = 0 := by
          simp only [hzOf_0]; exact hdd_const _
        -- Assemble all pieces!
        have hφ_shift (h : Fin (c - 1) → Bool) : φ (zOf z0 h + α) = φH h + c₀ + a := by
          rw [map_add, hφ_zOf]
        have hφ_upd_shift (h : Fin (c - 1) → Bool) :
            φ (Function.update (zOf z0 h + α) ⟨0, h0c⟩ false) = φH h + a' := by
          rw [hupd_zOf_α, map_add]; rfl
        have hφ_upd (h : Fin (c - 1) → Bool) :
            φ (Function.update (zOf z0 h) ⟨0, h0c⟩ false) = φH h + 0 := by
          rw [hupd_zOf, add_zero]; rfl
        have hsum : Q (u + v) + Q u + Q v + Q 0 =
            fieldTraceZ c (φH u ^ 4 * (δ * φH v ^ 8 + δ * φH v ^ 2)) +
            fieldTraceZ c (φH u ^ 4 * (a ^ 8 * φH v ^ 16 + (a ^ 2 + a ^ 16) * φH v ^ 8 +
              (a + a ^ 8) * φH v ^ 2 + a ^ 2 * φH v)) := by
          have h7_0 : fieldTraceZ c (φ (zOf z0 0) ^ 7) = fieldTraceZ c ((φH 0 + c₀) ^ 7) := by
            simp [c₀]
          have h7_uv : fieldTraceZ c (φ (zOf z0 (u + v)) ^ 7) =
              fieldTraceZ c ((φH (u + v) + c₀) ^ 7) := by rw [hφ_zOf]
          have h7_u : fieldTraceZ c (φ (zOf z0 u) ^ 7) =
              fieldTraceZ c ((φH u + c₀) ^ 7) := by rw [hφ_zOf]
          have h7_v : fieldTraceZ c (φ (zOf z0 v) ^ 7) =
              fieldTraceZ c ((φH v + c₀) ^ 7) := by rw [hφ_zOf]
          dsimp only [Q, ph]
          rw [hφ_shift (u + v), hφ_shift u, hφ_shift v, hφ_shift 0,
            hφ_upd_shift (u + v), hφ_upd_shift u, hφ_upd_shift v, hφ_upd_shift 0,
            hφ_upd (u + v), hφ_upd u, hφ_upd v, hφ_upd 0, h7_uv, h7_u, h7_v, h7_0]
          linear_combination hconst_x + hconst_y + hlin_dd + hq_dd + h7_dd
        rw [hsum, ← fieldTraceZ_add hc0, hPpoly_eval]
        congr 1; ring
      have hbilin (u₁ u₂ v : Fin (c - 1) → Bool) :
          (Q (u₁ + u₂ + v) + Q (u₁ + u₂) + Q v + Q 0) =
            (Q (u₁ + v) + Q u₁ + Q v + Q 0) + (Q (u₂ + v) + Q u₂ + Q v + Q 0) := by
        rw [hB_eq, hB_eq, hB_eq, map_add, show (4 : ℕ) = 2 ^ 2 from rfl,
          add_pow_char_pow (φH u₁) (φH u₂) 2 2, add_mul, fieldTraceZ_add hc0]
      have hweyl := weyl_squaring_bound Q hbilin
      -- Bound kernel size by `2 * 16 = 32`.
      let W := Finset.univ.filter fun w : BinaryField c =>
        ∀ u : Fin (c - 1) → Bool, fieldTraceZ c (φH u ^ 4 * w) = 0
      have hW_le : W.card ≤ 2 := horth_card
      have hker_le : (Finset.univ.filter fun v : Fin (c - 1) → Bool =>
          ∀ u : Fin (c - 1) → Bool, Q (u + v) + Q u + Q v + Q 0 = 0).card ≤ 32 := by
        let K := Finset.univ.filter fun v : Fin (c - 1) → Bool =>
          ∀ u : Fin (c - 1) → Bool, Q (u + v) + Q u + Q v + Q 0 = 0
        change K.card ≤ 32
        have hsub : K.image φH ⊆ W.biUnion fun w => (Ppoly - C w).roots.toFinset := by
          intro x hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_filter] at hv
          rw [Finset.mem_biUnion]
          refine ⟨Ppoly.eval (φH v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => by
            rw [← hB_eq u v]; exact hv.2 u⟩, ?_⟩
          have hne_sub : Ppoly - C (Ppoly.eval (φH v)) ≠ 0 := by
            intro h0
            have heq : Ppoly = C (Ppoly.eval (φH v)) := sub_eq_zero.mp h0
            have h16 := congrArg (fun q => q.coeff 16) heq
            have h8 := congrArg (fun q => q.coeff 8) heq
            simp only [Ppoly, Polynomial.coeff_C, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, Polynomial.coeff_X, ↓reduceIte, mul_one,
              show (16 : ℕ) ≠ 0 by decide, show (16 : ℕ) ≠ 8 by decide,
              show (16 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 16 by decide,
              show (8 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 16 by decide,
              show (8 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 8 by decide,
              mul_zero, add_zero] at h16 h8
            rcases haδ with ha | hδ
            · exact pow_ne_zero 8 ha h16
            · have ha0 : a = 0 := by
                by_contra hane; exact pow_ne_zero 8 hane h16
              have hδ0 : δ = 0 := by simpa [ha0] using h8
              exact hδ hδ0
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_sub, Polynomial.IsRoot.def,
            Polynomial.eval_sub, Polynomial.eval_C, sub_self]
        have hcard1 : K.card ≤ (W.biUnion fun w => (Ppoly - C w).roots.toFinset).card := by
          rw [← Finset.card_image_of_injective K hφH_inj]
          exact Finset.card_le_card hsub
        have hcard2 : (W.biUnion fun w => (Ppoly - C w).roots.toFinset).card ≤
            ∑ w ∈ W, (Ppoly - C w).roots.toFinset.card := Finset.card_biUnion_le
        have hcard3 : ∑ w ∈ W, (Ppoly - C w).roots.toFinset.card ≤ ∑ _w ∈ W, 16 := by
          refine Finset.sum_le_sum fun w _ => ?_
          have h1 : (Ppoly - C w).roots.toFinset.card ≤ (Ppoly - C w).roots.card :=
            Multiset.toFinset_card_le _
          have h2 : (Ppoly - C w).roots.card ≤ (Ppoly - C w).natDegree :=
            Polynomial.card_roots' _
          have h3 : (Ppoly - C w).natDegree ≤ 16 := by
            rw [sub_eq_add_neg]
            exact (Polynomial.natDegree_add_le _ _).trans
              (max_le hPpoly_deg (by simp [Polynomial.natDegree_neg]))
          omega
        simp only [Finset.sum_const, smul_eq_mul] at hcard3
        have : W.card * 16 ≤ 32 := by omega
        omega
      have hcardH : (Fintype.card (Fin (c - 1) → Bool) : ℝ) = (2 : ℝ) ^ (c - 1) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
      have hker_r : ((Finset.univ.filter fun v : Fin (c - 1) → Bool =>
          ∀ u : Fin (c - 1) → Bool, Q (u + v) + Q u + Q v + Q 0 = 0).card : ℝ) ≤ 32 := by
        exact_mod_cast hker_le
      have hsq_le : ‖∑ h : Fin (c - 1) → Bool, (-1 : ℂ) ^ (Q h).val‖ ^ 2 ≤
          (4 * (Real.sqrt 2) ^ c) ^ 2 := by
        have h1 : ‖∑ h : Fin (c - 1) → Bool, (-1 : ℂ) ^ (Q h).val‖ ^ 2 ≤
            (2 : ℝ) ^ (c - 1) * 32 := by
          rw [hcardH] at hweyl
          exact hweyl.trans (mul_le_mul_of_nonneg_left hker_r (by positivity))
        have h2 : (2 : ℝ) ^ (c - 1) * 32 = (4 * (Real.sqrt 2) ^ c) ^ 2 := by
          rw [mul_pow, ← h2pow_eq, show (4 : ℝ) ^ 2 = 16 by norm_num,
            show (32 : ℝ) = 2 * 16 by norm_num, ← mul_assoc, ← pow_succ,
            show c - 1 + 1 = c by omega, mul_comm]
        linarith
      have hnn : 0 ≤ 4 * (Real.sqrt 2) ^ c := by positivity
      nlinarith [norm_nonneg (∑ h : Fin (c - 1) → Bool, (-1 : ℂ) ^ (Q h).val)]
    rw [hsplit_sum, Fintype.sum_bool]
    have htri : ‖(∑ h : Fin (c - 1) → Bool,
          (-1 : ℂ) ^ (ph x (zOf true h + α) + ph y (zOf true h) +
            ∑ i : Fin c, boolToZMod2 (β i && zOf true h i)).val) +
        (∑ h : Fin (c - 1) → Bool,
          (-1 : ℂ) ^ (ph x (zOf false h + α) + ph y (zOf false h) +
            ∑ i : Fin c, boolToZMod2 (β i && zOf false h i)).val)‖ ≤
        8 * (Real.sqrt 2) ^ c := by
      have h := norm_add_le
        (∑ h : Fin (c - 1) → Bool,
          (-1 : ℂ) ^ (ph x (zOf true h + α) + ph y (zOf true h) +
            ∑ i : Fin c, boolToZMod2 (β i && zOf true h i)).val)
        (∑ h : Fin (c - 1) → Bool,
          (-1 : ℂ) ^ (ph x (zOf false h + α) + ph y (zOf false h) +
            ∑ i : Fin c, boolToZMod2 (β i && zOf false h i)).val)
      linarith [hslice true, hslice false]
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ c)⁻¹)
    have heq : ((2 : ℝ) ^ c)⁻¹ * (8 * (Real.sqrt 2) ^ c) = 8 / (Real.sqrt 2) ^ c := by
      have hpos : (Real.sqrt 2) ^ c ≠ 0 := by positivity
      rw [h2pow_eq]
      field_simp [hpos]
    linarith

/-- **Explicit `GateCode` Pauli-flat encoding**: for every `η > 0`, there exist `c ≥ 3` and a
well-formed ancilla-free `GateCode` circuit `gs` on `c` qubits whose encodings `|ψ_0⟩, |ψ_1⟩`
satisfy `‖⟨ψ_x | P | ψ_y⟩‖ ≤ η` for all `x, y ∈ {0, 1}` and all `P ≠ I^{⊗ c}`. -/
theorem exists_gateCode_pauli_flat_encoding {η : ℝ} (hη : 0 < η) :
    ∃ (c : ℕ) (gs : List GateCode), 3 ≤ c ∧ (∀ g ∈ gs, g.WellFormed c) ∧
      ∀ (x y : Bool) (P : PauliString c), P ≠ pauliIdentity c →
        ‖⟪Circuit.run (Circuit.ofCodes c gs) (flatInput c x),
            Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix P)
              (Circuit.run (Circuit.ofCodes c gs) (flatInput c y))⟫_ℂ‖ ≤ η := by
  let m : ℕ := max 2 (Nat.ceil (8 / η))
  let c : ℕ := 2 * m
  have hc : 3 ≤ c := by omega
  refine ⟨c, flatEncCodes c hc, hc, wellFormed_flatEncCodes hc, fun x y P hP => ?_⟩
  refine (pauli_flat_inner_bound hc x y hP).trans ?_
  have hpow : (Real.sqrt 2) ^ c = (2 : ℝ) ^ m := by
    dsimp only [c]
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hpow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  have hm_ge : 8 / η ≤ (m : ℝ) := by
    have h1 : 8 / η ≤ (Nat.ceil (8 / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 / η) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 _
    linarith
  have hm_lt_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    exact_mod_cast hnat
  have h8 : 8 ≤ (m : ℝ) * η := (div_le_iff₀ hη).mp hm_ge
  nlinarith

end Papers.arxiv_2606_19545
