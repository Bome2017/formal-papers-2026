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
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indexing and Juntas Require Large Classical Fanout

This module formalizes Appendix B of `arXiv:2601.03243` (`thm:junta_needs_fanout` and
`cor:indexing_needs_fanout`): any constant-depth classical circuit over the threshold gate set
`{¬, (Th_{≥ k})_{k ≥ 0}}` computing all `log(n)`-bit Boolean functions (or computing the
indexing function `Ind : {0,1}^n × {0,1}^{log n} → {0,1}`) must have polynomial fanout
`r = n^{Ω(1)}`.

## Main definitions

* `Papers.arxiv_2601_03243.wireFanout`: number of gate-argument slots reading a given wire.
* `Papers.arxiv_2601_03243.FanoutAtMost`: every wire in a circuit has fanout at most `r`.

## Main results

* `Papers.arxiv_2601_03243.thm_junta_needs_fanout`: existence of an `ℓ`-bit Boolean function
  requiring fanout `r = (2^ℓ)^{Ω(1)}` in constant-depth threshold circuits.
* `Papers.arxiv_2601_03243.cor_indexing_needs_fanout`: any constant-depth threshold circuit
  computing `indFunc ℓ` has fanout `r = (2^ℓ)^{Ω(1)}`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Finset

/-! ### Wire Fanout of Classical Circuits -/

/-- The fanout of wire `w` in circuit `C`: the total number of gate-argument slots across
`C.program` that read wire `w`. -/
def wireFanout {σ : Signature} {n o : ℕ} (C : Circuit σ n o) (w : Wire n C.size) : ℕ :=
  ∑ k : Fin C.size, #{a : Fin (σ.Arity (C.program.lines k).op) | (C.program.lines k).wires a = w}

/-- Every input and internal-gate wire of `C` has fanout at most `r`. -/
def FanoutAtMost {σ : Signature} {n o : ℕ} (C : Circuit σ n o) (r : ℕ) : Prop :=
  ∀ w : Wire n C.size, wireFanout C w ≤ r

/-! ### Counting Threshold Circuits of Bounded Depth and Fanout -/

/-- The code type capturing the active (input-reachable) subcircuit of a depth-`≤ d`, fanout-`≤ r`
threshold circuit on `ℓ` inputs, where `M` upper-bounds the number of active gates. -/
private structure ActiveThresholdCode (ℓ r M : ℕ) where
  /-- Either a constant output (`Sum.inl b`) or an active wire index `Fin (ℓ + M)`. -/
  output : Bool ⊕ Fin (ℓ + M)
  /-- For each active wire `w : Fin (ℓ + M)`, up to `r` target active gates it feeds into
  (with multiplicity). -/
  outgoing : Fin (ℓ + M) → Fin r → Option (Fin M)
  /-- For each active gate `g : Fin M`, either negation (`none`) or a threshold cutoff
  in `Fin (r * (ℓ + M) + 2)`. -/
  gateSpec : Fin M → Option (Fin (r * (ℓ + M) + 2))

private instance (ℓ r M : ℕ) : Fintype (ActiveThresholdCode ℓ r M) :=
  Fintype.ofEquiv
    ((Bool ⊕ Fin (ℓ + M)) × (Fin (ℓ + M) → Fin r → Option (Fin M)) ×
      (Fin M → Option (Fin (r * (ℓ + M) + 2))))
    { toFun := fun ⟨o, out, gs⟩ => ⟨o, out, gs⟩
      invFun := fun c => (c.output, c.outgoing, c.gateSpec)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private theorem card_activeThresholdCode (ℓ r M : ℕ) :
    Fintype.card (ActiveThresholdCode ℓ r M) =
      (2 + (ℓ + M)) * (M + 1) ^ (r * (ℓ + M)) * (r * (ℓ + M) + 3) ^ M := by
  have heqv : ActiveThresholdCode ℓ r M ≃
      (Bool ⊕ Fin (ℓ + M)) × (Fin (ℓ + M) → Fin r → Option (Fin M)) ×
        (Fin M → Option (Fin (r * (ℓ + M) + 2))) :=
    { toFun := fun c => (c.output, c.outgoing, c.gateSpec)
      invFun := fun ⟨o, out, gs⟩ => ⟨o, out, gs⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Fintype.card_congr heqv, Fintype.card_prod, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_option, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  ring

/-- Evaluate an `ActiveThresholdCode` on input `x : BitString ℓ` by structural recursion on the
topological gate index `g < M`. -/
private def evalActiveWire {ℓ r M : ℕ} (code : ActiveThresholdCode ℓ r M) (x : BitString ℓ) :
    ∀ idx : ℕ, idx < ℓ + M → Bool
  | idx, hidx =>
    if hlt : idx < ℓ then x ⟨idx, hlt⟩
    else
      let g : Fin M := ⟨idx - ℓ, by omega⟩
      match code.gateSpec g with
      | none =>
        -- Negation gate: find the unique active wire `w < idx` feeding into `g` (if any).
        match (List.finRange (ℓ + M)).find? (fun w =>
            w.1 < idx ∧ ∃ slot : Fin r, code.outgoing w slot = some g) with
        | some w =>
          if hw : w.1 < idx then !evalActiveWire code x w.1 (by omega) else false
        | none => false
      | some cutoff =>
        -- Threshold gate: count active wires `w < idx` weighted by how many slots feed `g`.
        let totalTrue : ℕ :=
          ∑ w : Fin (ℓ + M),
            if hw : w.1 < idx then
              if evalActiveWire code x w.1 (by omega) then
                #{slot : Fin r | code.outgoing w slot = some g}
              else 0
            else 0
        decide (cutoff.1 ≤ totalTrue)
termination_by idx => idx

/-- Evaluate the output of an `ActiveThresholdCode` on `x : BitString ℓ`. -/
private def evalActiveCode {ℓ r M : ℕ} (code : ActiveThresholdCode ℓ r M) (x : BitString ℓ) :
    Bool :=
  match code.output with
  | Sum.inl b => b
  | Sum.inr w => evalActiveWire code x w.1 w.2

/-- Wires reachable from the inputs in exactly `t` gate hops. -/
private def levelWires {ℓ : ℕ} (C : Circuit Threshold.signature ℓ 1) : ℕ → Finset (Wire ℓ C.size)
  | 0 => Finset.univ.image Wire.input
  | t + 1 =>
    (Finset.univ.filter fun k : Fin C.size =>
      ∃ a : Fin (Threshold.signature.Arity (C.program.lines k).op),
        (C.program.lines k).wires a ∈ levelWires C t).image Wire.gate

/-- Every depth-`≤ d`, fanout-`≤ r` threshold circuit on `ℓ` inputs computes the same function as
some `ActiveThresholdCode ℓ r (ℓ * d * (r + 1) ^ d)`. -/
private theorem exists_activeThresholdCode_of_circuit {ℓ d r : ℕ}
    (C : Circuit Threshold.signature ℓ 1) (hd : C.depth ≤ d) (hr : FanoutAtMost C r) :
    ∃ code : ActiveThresholdCode ℓ r (ℓ * d * (r + 1) ^ d),
      ∀ x : BitString ℓ, C.eval Threshold.interpretation x 0 = evalActiveCode code x := by
  classical
  let isActiveGate (k : Fin C.size) : Prop :=
    C.program.depths k ≤ d ∧ (C.program.wireSupport (.gate k)).Nonempty
  let actGates : Finset (Fin C.size) := Finset.univ.filter isActiveGate
  have hlevel_card : ∀ t : ℕ, #(levelWires C t) ≤ ℓ * r ^ t := by
    intro t
    induction t with
    | zero =>
      simp only [levelWires]
      exact (Finset.card_image_le).trans (by simp)
    | succ t ih =>
      have hsub : (Finset.univ.filter fun k : Fin C.size =>
          ∃ a : Fin (Threshold.signature.Arity (C.program.lines k).op),
            (C.program.lines k).wires a ∈ levelWires C t).card ≤
          ∑ w ∈ levelWires C t, wireFanout C w := by
        have hstep : ∀ k ∈ Finset.univ.filter (fun k : Fin C.size =>
            ∃ a : Fin (Threshold.signature.Arity (C.program.lines k).op),
              (C.program.lines k).wires a ∈ levelWires C t),
            1 ≤ ∑ w ∈ levelWires C t,
              #{a : Fin (Threshold.signature.Arity (C.program.lines k).op) |
                (C.program.lines k).wires a = w} := by
          intro k hk
          obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hk).2
          have h1 : 1 ≤ #{b : Fin (Threshold.signature.Arity (C.program.lines k).op) |
              (C.program.lines k).wires b = (C.program.lines k).wires a} :=
            Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
          exact h1.trans (Finset.single_le_sum
            (f := fun w => #{b : Fin (Threshold.signature.Arity (C.program.lines k).op) |
              (C.program.lines k).wires b = w})
            (fun _ _ => Nat.zero_le _) ha)
        calc (Finset.univ.filter fun k : Fin C.size =>
              ∃ a : Fin (Threshold.signature.Arity (C.program.lines k).op),
                (C.program.lines k).wires a ∈ levelWires C t).card
            = ∑ _k ∈ Finset.univ.filter (fun k : Fin C.size =>
                ∃ a : Fin (Threshold.signature.Arity (C.program.lines k).op),
                  (C.program.lines k).wires a ∈ levelWires C t), 1 := by simp
          _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin C.size =>
                ∃ a : Fin (Threshold.signature.Arity (C.program.lines k).op),
                  (C.program.lines k).wires a ∈ levelWires C t),
                ∑ w ∈ levelWires C t,
                  #{a : Fin (Threshold.signature.Arity (C.program.lines k).op) |
                    (C.program.lines k).wires a = w} := Finset.sum_le_sum hstep
          _ ≤ ∑ k : Fin C.size, ∑ w ∈ levelWires C t,
                #{a : Fin (Threshold.signature.Arity (C.program.lines k).op) |
                  (C.program.lines k).wires a = w} :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = ∑ w ∈ levelWires C t, wireFanout C w := by
                rw [Finset.sum_comm]; rfl
      have hbound : ∑ w ∈ levelWires C t, wireFanout C w ≤ #(levelWires C t) * r := by
        calc ∑ w ∈ levelWires C t, wireFanout C w
            ≤ ∑ _w ∈ levelWires C t, r := Finset.sum_le_sum fun w _ => hr w
          _ = #(levelWires C t) * r := by simp
      calc #(levelWires C (t + 1))
          ≤ (Finset.univ.filter fun k : Fin C.size =>
              ∃ a : Fin (Threshold.signature.Arity (C.program.lines k).op),
                (C.program.lines k).wires a ∈ levelWires C t).card := Finset.card_image_le
        _ ≤ #(levelWires C t) * r := hsub.trans hbound
        _ ≤ (ℓ * r ^ t) * r := Nat.mul_le_mul_right r ih
        _ = ℓ * r ^ (t + 1) := by rw [pow_succ, mul_assoc]
  have hsub_supp : ∀ {g : ℕ} (p : Program Threshold.signature ℓ g) (k : Fin g),
      p.wireSupport (.gate k) ⊆
        Finset.univ.biUnion fun a : Fin (Threshold.signature.Arity (p.lines k).op) =>
          p.wireSupport ((p.lines k).wires a) := by
    intro g p
    induction p with
    | empty => intro k; exact Fin.elim0 k
    | @gate g q line ihp =>
      intro k
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · intro i hi
        rw [Program.wireSupport_gate_last, Line.mem_inputSupport] at hi
        obtain ⟨a, ha⟩ := hi
        have hbi : (Finset.univ.biUnion fun a' :
            Fin (Threshold.signature.Arity ((Program.gate q line).lines (Fin.last g)).op) =>
              (Program.gate q line).wireSupport
                (((Program.gate q line).lines (Fin.last g)).wires a')) =
            Finset.univ.biUnion fun a' : Fin (Threshold.signature.Arity line.op) =>
              (Program.gate q line).wireSupport ((line.wires a').castSucc) := by
          rw [Program.lines_gate_last]; rfl
        rw [hbi, Finset.mem_biUnion]
        refine ⟨a, Finset.mem_univ a, ?_⟩
        simpa [Program.wireSupport] using ha
      · intro i hi
        have hi' : i ∈ q.wireSupport (.gate k') := by
          simpa [Program.wireSupport] using hi
        have hsub' := ihp k' hi'
        rw [Finset.mem_biUnion] at hsub'
        obtain ⟨a, _, ha⟩ := hsub'
        have hbi : (Finset.univ.biUnion fun a' :
            Fin (Threshold.signature.Arity ((Program.gate q line).lines k'.castSucc).op) =>
              (Program.gate q line).wireSupport
                (((Program.gate q line).lines k'.castSucc).wires a')) =
            Finset.univ.biUnion fun a' : Fin (Threshold.signature.Arity (q.lines k').op) =>
              (Program.gate q line).wireSupport (((q.lines k').wires a').castSucc) := by
          rw [Program.lines_gate_castSucc]; rfl
        rw [hbi, Finset.mem_biUnion]
        refine ⟨a, Finset.mem_univ a, ?_⟩
        simpa [Program.wireSupport] using ha
  have hmem_level : ∀ (w : Wire ℓ C.size), (C.program.wireSupport w).Nonempty →
      ∃ t ≤ C.program.wireDepths w, w ∈ levelWires C t := by
    intro w
    generalize hdep : C.program.wireDepths w = dep
    induction dep using Nat.strong_induction_on generalizing w with
    | ind dep ih =>
      intro hne
      cases w with
      | input i =>
        exact ⟨0, Nat.zero_le _, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      | gate k =>
        have harg : ∃ a : Fin (Threshold.signature.Arity (C.program.lines k).op),
            (C.program.wireSupport ((C.program.lines k).wires a)).Nonempty := by
          obtain ⟨i, hi⟩ := hne
          by_contra hall
          push Not at hall
          have hzero : ∀ a, C.program.wireSupport ((C.program.lines k).wires a) = ∅ := hall
          have hi' := hsub_supp C.program k hi
          rw [Finset.mem_biUnion] at hi'
          obtain ⟨a, _, ha⟩ := hi'
          rw [hzero a] at ha
          exact Finset.notMem_empty i ha
        obtain ⟨a, ha⟩ := harg
        have hlt : C.program.wireDepths ((C.program.lines k).wires a) < dep := by
          rw [← hdep, Program.wireDepths_gateWire]
          exact C.program.wireDepths_lines_lt k a
        obtain ⟨t, ht_le, ht_mem⟩ := ih _ hlt _ rfl ha
        refine ⟨t + 1, by omega, Finset.mem_image.mpr ⟨k, ?_, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, a, ht_mem⟩
  let M : ℕ := ℓ * d * (r + 1) ^ d
  have hact_card : #actGates ≤ M := by
    have hsub : actGates.image Wire.gate ⊆
        (Finset.range d).biUnion fun t => levelWires C (t + 1) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
      obtain ⟨hdk, hne⟩ := (Finset.mem_filter.mp hk).2
      obtain ⟨t, ht_le, ht_mem⟩ := hmem_level (.gate k) hne
      rw [Program.wireDepths_gateWire] at ht_le
      have ht_pos : 0 < t := by
        cases t with
        | zero =>
          simp only [levelWires] at ht_mem
          rcases Finset.mem_image.mp ht_mem with ⟨i, _, hi⟩
          cases hi
        | succ s => omega
      rw [Finset.mem_biUnion]
      refine ⟨t - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rwa [show t - 1 + 1 = t by omega]
    have hcard_img : #(actGates.image (Wire.gate (inputCount := ℓ))) = #actGates :=
      Finset.card_image_of_injective _ fun _ _ h => by cases h; rfl
    rw [← hcard_img]
    calc #(actGates.image Wire.gate)
        ≤ #((Finset.range d).biUnion fun t => levelWires C (t + 1)) := Finset.card_le_card hsub
      _ ≤ ∑ t ∈ Finset.range d, #(levelWires C (t + 1)) := Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.range d, ℓ * r ^ (t + 1) := Finset.sum_le_sum fun t _ => hlevel_card (t + 1)
      _ ≤ ∑ _t ∈ Finset.range d, ℓ * (r + 1) ^ d := by
            refine Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left ℓ ?_
            have ht' : t + 1 ≤ d := Finset.mem_range.mp ht
            calc r ^ (t + 1) ≤ (r + 1) ^ (t + 1) := Nat.pow_le_pow_left (by omega) _
              _ ≤ (r + 1) ^ d := Nat.pow_le_pow_right (by omega) ht'
      _ = M := by simp [M]; ring
  let gList : List (Fin C.size) := actGates.sort (· ≤ ·)
  have hgList_len : gList.length = #actGates := Finset.length_sort _
  have hgList_mem : ∀ k : Fin C.size, k ∈ gList ↔ k ∈ actGates := fun k => Finset.mem_sort _
  have hgList_sorted : gList.Pairwise (· < ·) := (Finset.sortedLT_sort actGates).pairwise
  let K : ℕ := #actGates
  have hKM : K ≤ M := hact_card
  let gateOf (g : Fin K) : Fin C.size := gList[g.1]'(by omega)
  have hgateOf_mem : ∀ g : Fin K, gateOf g ∈ actGates := fun g =>
    (hgList_mem _).mp (List.getElem_mem _)
  have hgateOf_mono : ∀ {g₁ g₂ : Fin K}, g₁ < g₂ → gateOf g₁ < gateOf g₂ := fun h =>
    List.pairwise_iff_getElem.mp hgList_sorted _ _ _ _ h
  have hgateOf_inj : Function.Injective gateOf := fun g₁ g₂ h => by
    rcases lt_trichotomy g₁ g₂ with hlt | heq | hgt
    · exact absurd h (ne_of_lt (hgateOf_mono hlt))
    · exact heq
    · exact absurd h.symm (ne_of_lt (hgateOf_mono hgt))
  let wireOf (w : Fin (ℓ + K)) : Wire ℓ C.size :=
    if hw : w.1 < ℓ then Wire.input ⟨w.1, hw⟩ else Wire.gate (gateOf ⟨w.1 - ℓ, by omega⟩)
  have hwireOf_inj : Function.Injective wireOf := by
    intro w₁ w₂ h; dsimp only [wireOf] at h
    by_cases h1 : w₁.1 < ℓ <;> by_cases h2 : w₂.1 < ℓ <;> simp only [h1, h2, ↓reduceDIte] at h
    · injection h with h'; exact Fin.ext (by simpa using congrArg Fin.val h')
    · cases h
    · cases h
    · injection h with h'
      have := hgateOf_inj h'
      exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
  let constVal (w : Wire ℓ C.size) : Bool :=
    C.program.trace Threshold.interpretation (fun _ => false) w
  have hconst_eq : ∀ (w : Wire ℓ C.size), C.program.wireSupport w = ∅ →
      ∀ x : BitString ℓ, C.program.trace Threshold.interpretation x w = constVal w := fun w hw x =>
    C.program.trace_congr Threshold.interpretation x (fun _ => false) w fun i hi => by
      rw [hw] at hi; exact absurd hi (Finset.notMem_empty i)
  have harg_class : ∀ (g : Fin K)
      (a : Fin (Threshold.signature.Arity (C.program.lines (gateOf g)).op)),
      (C.program.wireSupport ((C.program.lines (gateOf g)).wires a) = ∅) ∨
      ∃ w : Fin (ℓ + K), w.1 < ℓ + g.1 ∧ wireOf w = (C.program.lines (gateOf g)).wires a := by
    intro g a
    let w := (C.program.lines (gateOf g)).wires a
    by_cases hsupp : C.program.wireSupport w = ∅
    · exact Or.inl hsupp
    · right
      cases hw : w with
      | input i =>
        have hi := i.2
        refine ⟨⟨i.1, by omega⟩, by dsimp; omega, ?_⟩
        simpa [wireOf, hi] using hw.symm
      | gate k =>
        have hk_dep : C.program.depths k ≤ d := by
          have hlt : C.program.wireDepths w < C.program.depths (gateOf g) :=
            C.program.wireDepths_lines_lt (gateOf g) a
          rw [hw, Program.wireDepths_gateWire] at hlt
          have hg_dep := (Finset.mem_filter.mp (hgateOf_mem g)).2.1
          omega
        have hk_act : k ∈ actGates :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_dep,
            Finset.nonempty_iff_ne_empty.mpr (hw ▸ hsupp)⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((hgList_mem k).mpr hk_act)
        let g' : Fin K := ⟨idx, by omega⟩
        have hgate_eq : gateOf g' = k := hidx_eq
        have hk_lt : k < gateOf g := C.program.lt_of_lines_wires_eq_gate (gateOf g) a k hw
        have hg'_lt : g' < g := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · rw [hgate_eq] at hk_lt; exact lt_irrefl _ hk_lt
          · have := hgateOf_mono hgt; rw [hgate_eq] at this; exact lt_asymm hk_lt this
        have hg'_val : g'.1 < g.1 := hg'_lt
        refine ⟨⟨ℓ + g'.1, by omega⟩, by dsimp; omega, ?_⟩
        have hnot : ¬(ℓ + g'.1 < ℓ) := by omega
        simpa [wireOf, hnot, hgate_eq] using hw.symm
  let fanList (w : Fin (ℓ + K)) : List (Fin M) :=
    (List.finRange K).flatMap fun g =>
      ((List.finRange (Threshold.signature.Arity (C.program.lines (gateOf g)).op)).filter fun a =>
        decide ((C.program.lines (gateOf g)).wires a = wireOf w)).map fun _ => ⟨g.1, by omega⟩
  have hfanList_len : ∀ w : Fin (ℓ + K), (fanList w).length ≤ r := by
    intro w
    have h1 : (fanList w).length =
        ∑ g : Fin K, #{a : Fin (Threshold.signature.Arity (C.program.lines (gateOf g)).op) |
          (C.program.lines (gateOf g)).wires a = wireOf w} := by
      dsimp only [fanList]
      rw [List.length_flatMap]
      have hmap : ∀ g : Fin K,
          (((List.finRange _).filter fun a =>
            decide ((C.program.lines (gateOf g)).wires a = wireOf w)).map fun _ =>
              (⟨g.1, by omega⟩ : Fin M)).length =
          #{a : Fin (Threshold.signature.Arity (C.program.lines (gateOf g)).op) |
            (C.program.lines (gateOf g)).wires a = wireOf w} := by
        intro g
        rw [List.length_map, ← Multiset.coe_card, Finset.card_def]
        congr 1
      rw [List.map_congr_left fun g _ => hmap g, Finset.sum_eq_multiset_sum]
      change ((List.finRange K).map _).sum = _
      rw [← Multiset.sum_coe]; rfl
    rw [h1]
    have hsub : ∑ g : Fin K, #{a | (C.program.lines (gateOf g)).wires a = wireOf w} ≤
        wireFanout C (wireOf w) := by
      rw [wireFanout]
      have himg : ∑ g : Fin K, #{a | (C.program.lines (gateOf g)).wires a = wireOf w} =
          ∑ k ∈ Finset.univ.image gateOf, #{a | (C.program.lines k).wires a = wireOf w} :=
        (Finset.sum_image (f := fun k => #{a | (C.program.lines k).wires a = wireOf w})
          fun _ _ _ _ h => hgateOf_inj h).symm
      rw [himg]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact hsub.trans (hr (wireOf w))
  let outgoing : Fin (ℓ + M) → Fin r → Option (Fin M) := fun w slot =>
    if hw : w.1 < ℓ + K then (fanList ⟨w.1, hw⟩)[slot.1]? else none
  have hcount_outgoing : ∀ (w : Fin (ℓ + K)) (g : Fin K),
      #{slot : Fin r | outgoing ⟨w.1, by omega⟩ slot = some ⟨g.1, by omega⟩} =
        #{a : Fin (Threshold.signature.Arity (C.program.lines (gateOf g)).op) |
          (C.program.lines (gateOf g)).wires a = wireOf w} := by
    intro w g
    have hcount_list : (fanList w).count (⟨g.1, by omega⟩ : Fin M) =
        #{a : Fin (Threshold.signature.Arity (C.program.lines (gateOf g)).op) |
          (C.program.lines (gateOf g)).wires a = wireOf w} := by
      dsimp only [fanList]
      rw [List.count_flatMap]
      have hterm : ∀ g' : Fin K,
          (((List.finRange _).filter fun a =>
              decide ((C.program.lines (gateOf g')).wires a = wireOf w)).map fun _ =>
                (⟨g'.1, by omega⟩ : Fin M)).count (⟨g.1, by omega⟩ : Fin M) =
            if g' = g then #{a | (C.program.lines (gateOf g')).wires a = wireOf w} else 0 := by
        intro g'
        by_cases hgg : g' = g
        · subst hgg; rw [ite_eq_left rfl]
          have hall : ∀ x ∈ ((List.finRange _).filter fun a =>
              decide ((C.program.lines (gateOf g')).wires a = wireOf w)).map
                (fun _ => (⟨g'.1, by omega⟩ : Fin M)), x = ⟨g'.1, by omega⟩ := by
            intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
          rw [List.count_eq_length.mpr (by intro b hb; exact (hall b hb).symm), List.length_map,
            ← Multiset.coe_card, Finset.card_def]
          congr 1
        · rw [ite_eq_right hgg, List.count_eq_zero]
          intro hmem; rcases List.mem_map.mp hmem with ⟨_, _, heq⟩
          exact hgg (Fin.ext (by simpa using congrArg Fin.val heq))
      have hmap_eq : List.map
          (List.count ⟨g.1, by omega⟩ ∘ fun g' : Fin K =>
            List.map (fun _ => (⟨g'.1, by omega⟩ : Fin M))
              (List.filter (fun a => decide ((C.program.lines (gateOf g')).wires a = wireOf w))
                (List.finRange (Threshold.signature.Arity (C.program.lines (gateOf g')).op))))
          (List.finRange K) =
          List.map (fun g' : Fin K =>
            if g' = g then #{a | (C.program.lines (gateOf g')).wires a = wireOf w} else 0)
            (List.finRange K) :=
        List.map_congr_left fun g' _ => hterm g'
      rw [hmap_eq]
      change ((List.finRange K).map _).sum = _
      rw [← Multiset.sum_coe]
      change ∑ g' : Fin K, (if g' = g then _ else 0) = _
      simp
    rw [← hcount_list]
    have hlen := hfanList_len w
    let L := fanList w
    let target : Fin M := ⟨g.1, by omega⟩
    have hbij : #{slot : Fin r | outgoing ⟨w.1, by omega⟩ slot = some target} =
        #{i : Fin L.length | L[i.1] = target} := by
      refine Finset.card_bij (fun (slot : Fin r) (hslot : slot ∈ _) =>
        ⟨slot.1, by
          have hs := (Finset.mem_filter.mp hslot).2
          simp only [outgoing, show w.1 < ℓ + K from w.2, ↓reduceDIte] at hs
          by_contra hge; push Not at hge
          rw [List.getElem?_eq_none hge] at hs; cases hs⟩)
        (fun slot hslot => by
          have hs := (Finset.mem_filter.mp hslot).2
          simp only [outgoing, show w.1 < ℓ + K from w.2, ↓reduceDIte] at hs
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hlt : slot.1 < L.length := by
            by_contra hge; push Not at hge
            rw [List.getElem?_eq_none hge] at hs; cases hs
          rw [List.getElem?_eq_getElem hlt] at hs; exact Option.some.inj hs)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => by
          have hi_r : i.1 < r := lt_of_lt_of_le i.2 hlen
          refine ⟨⟨i.1, hi_r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
          simp only [outgoing, show w.1 < ℓ + K from w.2, ↓reduceDIte]
          have hw_eq : (⟨w.1, w.2⟩ : Fin (ℓ + K)) = w := Fin.eta w w.2
          rw [hw_eq]
          change L[i.1]? = some target
          rw [List.getElem?_eq_getElem i.2, (Finset.mem_filter.mp hi).2])
    rw [hbij]
    have hcount_fin : ∀ (xs : List (Fin M)),
        #{i : Fin xs.length | xs[i.1] = target} = xs.count target := by
      intro xs; induction xs with
      | nil => simp
      | cons a xs ih =>
        rw [List.count_cons, Finset.card_filter]
        change (∑ i : Fin (xs.length + 1), if (a :: xs)[i.1] = target then 1 else 0) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
          ← Finset.card_filter]
        by_cases h : a = target <;> simp [h, beq_iff_eq, add_comm, ih]
    exact hcount_fin L
  -- Build `gateSpec` for each `g : Fin M`!
  let gateSpecOf : ∀ (op : Threshold.Op),
      (Fin (Threshold.signature.Arity op) → Wire ℓ C.size) → Option (Fin (r * (ℓ + M) + 2))
    | .not, _ => none
    | .threshold m j, wires =>
      let c1 : ℕ :=
        #{a : Fin m | C.program.wireSupport (wires a) = ∅ ∧ constVal (wires a) = true}
      some ⟨min (j - c1) (r * (ℓ + M) + 1), by omega⟩
  have hgateSpecOf_not : ∀ {op : Threshold.Op} (hop : op = .not)
      (wires : Fin (Threshold.signature.Arity op) → Wire ℓ C.size),
      gateSpecOf op wires = none := by
    intro op hop wires; subst hop; rfl
  have hgateSpecOf_threshold : ∀ {op : Threshold.Op} {m j : ℕ} (hop : op = .threshold m j)
      (wires : Fin (Threshold.signature.Arity op) → Wire ℓ C.size),
      gateSpecOf op wires =
        some ⟨min (j - #{a : Fin m |
            C.program.wireSupport
              (wires (Fin.cast (congrArg Threshold.signature.Arity hop.symm) a)) = ∅ ∧
            constVal (wires (Fin.cast (congrArg Threshold.signature.Arity hop.symm) a)) = true})
          (r * (ℓ + M) + 1), by omega⟩ := by
    intro op m j hop wires; subst hop; rfl
  have hnot_interp : ∀ {op : Threshold.Op} (hop : op = .not)
      (v : Fin (Threshold.signature.Arity op) → Bool),
      Threshold.interpretation op v =
        !(v (Fin.cast (congrArg Threshold.signature.Arity hop.symm) 0)) := by
    intro op hop v; subst hop; rfl
  have hthres_interp : ∀ {op : Threshold.Op} {m j : ℕ} (hop : op = .threshold m j)
      (v : Fin (Threshold.signature.Arity op) → Bool),
      Threshold.interpretation op v =
        decide (j ≤ weight fun a : Fin m =>
          v (Fin.cast (congrArg Threshold.signature.Arity hop.symm) a)) := by
    intro op m j hop v; subst hop; rfl
  let gateSpec : Fin M → Option (Fin (r * (ℓ + M) + 2)) := fun g =>
    if hg : g.1 < K then
      let k := gateOf ⟨g.1, hg⟩
      gateSpecOf (C.program.lines k).op (C.program.lines k).wires
    else none
  -- Output specification:
  let outputOf (w : Wire ℓ C.size) (hdep : C.program.wireDepths w ≤ d) : Bool ⊕ Fin (ℓ + M) :=
    if hsupp : C.program.wireSupport w = ∅ then
      Sum.inl (constVal w)
    else
      match w with
      | .input i => Sum.inr ⟨i.1, by omega⟩
      | .gate k =>
        have hk_act : k ∈ actGates := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_,
            Finset.nonempty_iff_ne_empty.mpr hsupp⟩
          rw [Program.wireDepths_gateWire] at hdep
          exact hdep
        let idx := (List.getElem_of_mem ((hgList_mem k).mpr hk_act)).choose
        have hidx : idx < gList.length :=
          (List.getElem_of_mem ((hgList_mem k).mpr hk_act)).choose_spec.1
        Sum.inr ⟨ℓ + idx, by omega⟩
  have hout_dep : C.program.wireDepths (C.outputs 0) ≤ d :=
    (C.outputDepths_le_depth 0).trans hd
  let output : Bool ⊕ Fin (ℓ + M) := outputOf (C.outputs 0) hout_dep
  let code : ActiveThresholdCode ℓ r M := ⟨output, outgoing, gateSpec⟩
  -- Prove `evalActiveWire code x w.1 (by omega)` equals
  -- `C.program.trace Threshold.interpretation x (wireOf w)`
  -- for all `w : Fin (ℓ + K)` by strong induction on `w.1`!
  have heval_wire : ∀ (x : BitString ℓ) (idx : ℕ) (hidx : idx < ℓ + K),
      evalActiveWire code x idx (by omega) =
        C.program.trace Threshold.interpretation x (wireOf ⟨idx, hidx⟩) := by
    intro x idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      rw [evalActiveWire]
      by_cases hlt : idx < ℓ
      · simp [hlt, wireOf]
      · simp only [hlt, ↓reduceDIte]
        let g : Fin K := ⟨idx - ℓ, by omega⟩
        let gM : Fin M := ⟨idx - ℓ, by omega⟩
        have hg_val : g.1 = idx - ℓ := rfl
        have hgM_val : gM.1 = idx - ℓ := rfl
        let k : Fin C.size := gateOf g
        have hwire_eq : wireOf ⟨idx, hidx⟩ = .gate k := by
          simp [wireOf, hlt, k, g]
        rw [hwire_eq, Program.trace_gateWire, Program.gateFunction_apply,
          ← Program.lines_eval]
        change _ = Threshold.interpretation (C.program.lines k).op
          (fun a => C.program.trace Threshold.interpretation x ((C.program.lines k).wires a))
        have hop_cases : (C.program.lines k).op = .not ∨
            ∃ m j, (C.program.lines k).op = .threshold m j := by
          cases (C.program.lines k).op with
          | not => exact Or.inl rfl
          | threshold m j => exact Or.inr ⟨m, j, rfl⟩
        rcases hop_cases with hop | ⟨m, j, hop⟩
        · have hgs : code.gateSpec gM = none := by
            have hltK : gM.1 < K := by omega
            simp only [code, gateSpec, hltK, ↓reduceDIte]
            have hgk : gateOf ⟨gM.1, hltK⟩ = k := rfl
            rw [hgk]
            exact hgateSpecOf_not hop _
          rw [hgs]
          let a0 : Fin (Threshold.signature.Arity (C.program.lines k).op) :=
            Fin.cast (congrArg Threshold.signature.Arity hop.symm) 0
          have ha_uniq : ∀ a : Fin (Threshold.signature.Arity (C.program.lines k).op), a = a0 := by
            intro a
            have h1 : Threshold.signature.Arity (C.program.lines k).op = 1 := by rw [hop]
            exact Fin.ext (by omega)
          -- Single argument wire `a0` must be active (`w0 < idx`) since `k ∈ actGates`!
          have harg0 := harg_class g a0
          have hne0 : C.program.wireSupport ((C.program.lines k).wires a0) ≠ ∅ := by
            intro h0
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (hgateOf_mem g)).2.2
            have hi' := hsub_supp C.program k hi
            rw [Finset.mem_biUnion] at hi'
            obtain ⟨a, _, ha⟩ := hi'
            rw [ha_uniq a, h0] at ha
            exact Finset.notMem_empty i ha
          rcases harg0 with h0 | ⟨w0, hw0_lt, hw0_eq⟩
          · exact absurd h0 hne0
          · -- Show `find?` finds `w0` (the unique `w` with `outgoing w slot = some gM`)!
            have hpred_iff : ∀ w : Fin (ℓ + M),
                (w.1 < idx ∧ ∃ slot : Fin r, code.outgoing w slot = some gM) ↔
                  w.1 = w0.1 := by
              intro w
              constructor
              · rintro ⟨_, slot, hslot⟩
                have hwK : w.1 < ℓ + K := by
                  by_contra hge; simp [code, outgoing, hge] at hslot
                have hpos : 0 < #{s : Fin r | outgoing ⟨w.1, by omega⟩ s = some gM} :=
                  Finset.card_pos.mpr ⟨slot, Finset.mem_filter.mpr ⟨Finset.mem_univ slot, hslot⟩⟩
                rw [hcount_outgoing ⟨w.1, hwK⟩ g] at hpos
                obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
                have ha_eq := (Finset.mem_filter.mp ha).2
                rw [ha_uniq a] at ha_eq
                have := hwireOf_inj (ha_eq.symm.trans hw0_eq.symm)
                exact congrArg Fin.val this
              · intro hweq
                refine ⟨by omega, ?_⟩
                have hwK : w.1 < ℓ + K := by omega
                have hcnt := hcount_outgoing ⟨w.1, hwK⟩ g
                have hpos : 0 < #{a | (C.program.lines k).wires a = wireOf ⟨w.1, hwK⟩} := by
                  refine Finset.card_pos.mpr ⟨a0, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, ?_⟩⟩
                  have : (⟨w.1, hwK⟩ : Fin (ℓ + K)) = w0 := Fin.ext hweq
                  rw [this, hw0_eq]
                rw [← hcnt] at hpos
                obtain ⟨slot, hslot⟩ := Finset.card_pos.mp hpos
                exact ⟨slot, (Finset.mem_filter.mp hslot).2⟩
            have hfind_some : ∃ w : Fin (ℓ + M),
                (List.finRange (ℓ + M)).find? (fun w =>
                  decide (w.1 < idx ∧ ∃ slot : Fin r, code.outgoing w slot = some gM)) =
                  some w := by
              rw [Option.isSome_iff_exists.symm, List.find?_isSome]
              refine ⟨⟨w0.1, by omega⟩, List.mem_finRange _, ?_⟩
              simp [(hpred_iff ⟨w0.1, by omega⟩).mpr rfl]
            obtain ⟨wf, hwf⟩ := hfind_some
            have hwf_prop := List.find?_some hwf
            have hwf_eq : wf.1 = w0.1 := (hpred_iff wf).mp (of_decide_eq_true hwf_prop)
            have hwf_lt : wf.1 < idx := by omega
            dsimp only [gM] at hwf
            simp only [hwf, hwf_lt, ↓reduceDIte]
            rw [ih wf.1 hwf_lt (by omega)]
            have hwf_w0 : (⟨wf.1, by omega⟩ : Fin (ℓ + K)) = w0 := Fin.ext hwf_eq
            rw [hwf_w0, hw0_eq, hnot_interp hop]
        · let castA (a : Fin m) : Fin (Threshold.signature.Arity (C.program.lines k).op) :=
            Fin.cast (congrArg Threshold.signature.Arity hop.symm) a
          let castAInv (a : Fin (Threshold.signature.Arity (C.program.lines k).op)) : Fin m :=
            Fin.cast (congrArg Threshold.signature.Arity hop) a
          have hcast_lr : ∀ a, castAInv (castA a) = a := fun _ => Fin.ext rfl
          have hcast_rl : ∀ a, castA (castAInv a) = a := fun _ => Fin.ext rfl
          let c1 : ℕ :=
            #{a : Fin m |
              C.program.wireSupport ((C.program.lines k).wires (castA a)) = ∅ ∧
              constVal ((C.program.lines k).wires (castA a)) = true}
          let jeff : ℕ := min (j - c1) (r * (ℓ + M) + 1)
          have hgs : code.gateSpec gM = some ⟨jeff, by omega⟩ := by
            have hltK : gM.1 < K := by omega
            simp only [code, gateSpec, hltK, ↓reduceDIte]
            have hgk : gateOf ⟨gM.1, hltK⟩ = k := rfl
            rw [hgk]
            exact hgateSpecOf_threshold hop _
          rw [hgs]
          -- Compute `totalTrue` and compare with `Cslib.threshold m j`!
          let totalTrue : ℕ :=
            ∑ w : Fin (ℓ + M),
              if hw : w.1 < idx then
                if evalActiveWire code x w.1 (by omega) then
                  #{slot : Fin r | code.outgoing w slot = some gM}
                else 0
              else 0
          have htot_eq : totalTrue =
              #{a : Fin m |
                C.program.wireSupport ((C.program.lines k).wires (castA a)) ≠ ∅ ∧
                C.program.trace Threshold.interpretation x ((C.program.lines k).wires (castA a)) =
                  true} := by
            -- Partition `{a : Fin m | support ≠ ∅ ∧ trace = true}` by which active wire `w < idx`
            -- it reads!
            let activeTrue : Finset (Fin m) :=
              Finset.univ.filter fun a =>
                C.program.wireSupport ((C.program.lines k).wires (castA a)) ≠ ∅ ∧
                C.program.trace Threshold.interpretation x ((C.program.lines k).wires (castA a)) =
                  true
            have hsum_w : totalTrue =
                ∑ w : Fin (ℓ + K),
                  if w.1 < idx then
                    if C.program.trace Threshold.interpretation x (wireOf w) = true then
                      #{a : Fin (Threshold.signature.Arity (C.program.lines k).op) |
                        (C.program.lines k).wires a = wireOf w}
                    else 0
                  else 0 := by
              dsimp only [totalTrue]
              rw [← Finset.sum_filter_ne_zero]
              have hsub1 : (Finset.univ.filter fun w : Fin (ℓ + M) =>
                  (if hw : w.1 < idx then
                    if evalActiveWire code x w.1 (by omega) then
                      #{slot : Fin r | code.outgoing w slot = some gM}
                    else 0
                  else 0) ≠ 0) ⊆ Finset.univ.filter (fun w : Fin (ℓ + M) => w.1 < ℓ + K) := by
                intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                by_contra hge
                have : ¬(w.1 < idx) := by omega
                simp [this] at hw
              rw [Finset.sum_subset hsub1 (fun w _ hw => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw; exact hw)]
              refine Finset.sum_bij (fun (w : Fin (ℓ + M)) (hw : w ∈ _) =>
                (⟨w.1, (Finset.mem_filter.mp hw).2⟩ : Fin (ℓ + K)))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun w _ => ⟨⟨w.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩,
                  Fin.ext rfl⟩)
                (fun w hw => ?_)
              have hwK : w.1 < ℓ + K := (Finset.mem_filter.mp hw).2
              by_cases hwi : w.1 < idx
              · simp only [hwi, ↓reduceDIte, ↓reduceIte]
                rw [ih w.1 hwi hwK]
                by_cases htr : C.program.trace Threshold.interpretation x (wireOf ⟨w.1, hwK⟩) = true
                · simp only [htr, ↓reduceIte]
                  exact hcount_outgoing ⟨w.1, hwK⟩ g
                · simp [htr]
              · simp [hwi]
            rw [hsum_w]
            -- Now show each `a ∈ activeTrue` corresponds uniquely to its wire `w : Fin (ℓ + K)`
            -- with `w.1 < idx`!
            have hbi : ∑ w : Fin (ℓ + K),
                (if w.1 < idx then
                  if C.program.trace Threshold.interpretation x (wireOf w) = true then
                    #{a : Fin (Threshold.signature.Arity (C.program.lines k).op) |
                      (C.program.lines k).wires a = wireOf w}
                  else 0
                else 0) = #activeTrue := by
              have hcard_each : ∀ w : Fin (ℓ + K),
                  (if w.1 < idx then
                    if C.program.trace Threshold.interpretation x (wireOf w) = true then
                      #{a : Fin (Threshold.signature.Arity (C.program.lines k).op) |
                        (C.program.lines k).wires a = wireOf w}
                    else 0
                  else 0) =
                  #{a ∈ activeTrue | (C.program.lines k).wires (castA a) = wireOf w} := by
                intro w
                by_cases hwi : w.1 < idx
                · rw [ite_eq_left hwi]
                  by_cases htr : C.program.trace Threshold.interpretation x (wireOf w) = true
                  · rw [ite_eq_left htr]
                    refine Finset.card_bij
                      (fun (a : Fin (Threshold.signature.Arity (C.program.lines k).op))
                        (_ : a ∈ _) => castAInv a)
                      (fun a ha => by
                        have ha' := (Finset.mem_filter.mp ha).2
                        have hsupp_ne : C.program.wireSupport (wireOf w) ≠ ∅ := by
                          dsimp only [wireOf]
                          split_ifs with hwℓ
                          · exact Finset.nonempty_iff_ne_empty.mp ⟨⟨w.1, hwℓ⟩, by simp⟩
                          · exact Finset.nonempty_iff_ne_empty.mp
                              (Finset.mem_filter.mp (hgateOf_mem ⟨w.1 - ℓ, by omega⟩)).2.2
                        refine Finset.mem_filter.mpr
                          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
                        · rw [hcast_rl, ha']; exact hsupp_ne
                        · rw [hcast_rl, ha']; exact htr
                        · rw [hcast_rl]; exact ha')
                      (fun a₁ _ a₂ _ h => by
                        have := congrArg castA h
                        simpa [hcast_rl] using this)
                      (fun a ha => by
                        refine ⟨castA a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                          (Finset.mem_filter.mp ha).2⟩, hcast_lr a⟩)
                  · rw [ite_eq_right htr]; symm
                    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro a ha heq
                    exact htr (heq ▸ (Finset.mem_filter.mp ha).2.2)
                · rw [ite_eq_right hwi]; symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro a ha heq
                  rcases harg_class g (castA a) with h0 | ⟨w', hw'_lt, hw'_eq⟩
                  · exact (Finset.mem_filter.mp ha).2.1 h0
                  · have := hwireOf_inj (heq.symm.trans hw'_eq.symm)
                    subst this; exact hwi (by omega)
              simp_rw [hcard_each]
              rw [← Finset.card_biUnion]
              · congr 1; ext a
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
                constructor
                · rintro ⟨_, ha, _⟩; exact ha
                · intro ha
                  rcases harg_class g (castA a) with h0 | ⟨w', _, hw'_eq⟩
                  · exact absurd h0 (Finset.mem_filter.mp ha).2.1
                  · exact ⟨w', ha, hw'_eq.symm⟩
              · intro w₁ _ w₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro a ha₁ ha₂
                have h1 := (Finset.mem_filter.mp ha₁).2
                have h2 := (Finset.mem_filter.mp ha₂).2
                exact hne (hwireOf_inj (h1.symm.trans h2))
            exact hbi
          have htot_le : totalTrue ≤ r * (ℓ + M) := by
            dsimp only [totalTrue]
            calc ∑ w : Fin (ℓ + M), _
                ≤ ∑ _w : Fin (ℓ + M), r := by
                  refine Finset.sum_le_sum fun w _ => ?_
                  split_ifs
                  · exact (Finset.card_filter_le _ _).trans (by simp)
                  · exact Nat.zero_le r
                  · exact Nat.zero_le r
              _ = r * (ℓ + M) := by simp [mul_comm]
          -- Total weight of inputs to threshold gate `k` = `totalTrue + c1`!
          have hweight_eq :
              weight (fun a : Fin m =>
                C.program.trace Threshold.interpretation x ((C.program.lines k).wires (castA a))) =
                totalTrue + c1 := by
            rw [htot_eq, weight]
            have hdisj : Disjoint
                (Finset.univ.filter fun a : Fin m =>
                  C.program.wireSupport ((C.program.lines k).wires (castA a)) ≠ ∅ ∧
                  C.program.trace Threshold.interpretation x ((C.program.lines k).wires (castA a)) =
                    true)
                (Finset.univ.filter fun a : Fin m =>
                  C.program.wireSupport ((C.program.lines k).wires (castA a)) = ∅ ∧
                  constVal ((C.program.lines k).wires (castA a)) = true) := by
              rw [Finset.disjoint_left]
              intro a ha1 ha2
              exact (Finset.mem_filter.mp ha1).2.1 (Finset.mem_filter.mp ha2).2.1
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            by_cases h0 : C.program.wireSupport ((C.program.lines k).wires (castA a)) = ∅
            · simp [h0, hconst_eq _ h0 x]
            · simp [h0]
          dsimp only [castA] at hweight_eq
          rw [hthres_interp hop, hweight_eq]
          refine decide_eq_decide.mpr ?_
          change jeff ≤ totalTrue ↔ j ≤ totalTrue + c1
          dsimp only [jeff]
          omega
  have heval_out : ∀ (w : Wire ℓ C.size) (hdep : C.program.wireDepths w ≤ d) (x : BitString ℓ),
      C.program.trace Threshold.interpretation x w =
        match outputOf w hdep with
        | Sum.inl b => b
        | Sum.inr u => evalActiveWire code x u.1 u.2 := by
    intro w hdep x
    dsimp only [outputOf]
    by_cases hsupp : C.program.wireSupport w = ∅
    · simp only [hsupp, ↓reduceDIte]
      exact hconst_eq w hsupp x
    · simp only [hsupp, ↓reduceDIte]
      cases w with
      | input i =>
        dsimp only
        rw [heval_wire x i.1 (by omega)]
        simp [wireOf, i.2]
      | gate k =>
        have hk_act : k ∈ actGates := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_,
            Finset.nonempty_iff_ne_empty.mpr hsupp⟩
          rw [Program.wireDepths_gateWire] at hdep
          exact hdep
        let idx := (List.getElem_of_mem ((hgList_mem k).mpr hk_act)).choose
        have hidx_lt : idx < gList.length :=
          (List.getElem_of_mem ((hgList_mem k).mpr hk_act)).choose_spec.1
        have hidx_eq : gList[idx]'hidx_lt = k :=
          (List.getElem_of_mem ((hgList_mem k).mpr hk_act)).choose_spec.2
        change C.program.trace Threshold.interpretation x (.gate k) =
          evalActiveWire code x (ℓ + idx) _
        rw [heval_wire x (ℓ + idx) (by omega)]
        have hnot : ¬(ℓ + idx < ℓ) := by omega
        simp only [wireOf, hnot, ↓reduceDIte, gateOf]
        congr 1; simpa [Nat.add_sub_cancel_left] using hidx_eq.symm
  exact ⟨code, fun x => heval_out (C.outputs 0) hout_dep x⟩

/-! ### Junta and Indexing Fanout Lower Bounds (Appendix B) -/

/-- Quantitative counting bound: if every `ℓ`-bit Boolean function is computed by a depth-`≤ d`,
fanout-`≤ r` threshold circuit, then `2^ℓ` is bounded by `O_d(ℓ^2 (r + 1)^{d + 2})`. -/
private theorem two_pow_le_of_all_juntas {ℓ d r : ℕ}
    (hall : ∀ f : BitString ℓ → Bool,
      ∃ C : Circuit Threshold.signature ℓ 1,
        C.Computes Threshold.interpretation (single f) ∧ C.depth ≤ d ∧ FanoutAtMost C r) :
    2 ^ (2 ^ ℓ) ≤
      (2 + (ℓ + ℓ * d * (r + 1) ^ d)) *
        (ℓ * d * (r + 1) ^ d + 1) ^ (r * (ℓ + ℓ * d * (r + 1) ^ d)) *
        (r * (ℓ + ℓ * d * (r + 1) ^ d) + 3) ^ (ℓ * d * (r + 1) ^ d) := by
  let M := ℓ * d * (r + 1) ^ d
  have hsurj : Function.Surjective (evalActiveCode (ℓ := ℓ) (r := r) (M := M)) := by
    intro f
    obtain ⟨C, hC, hCd, hCr⟩ := hall f
    obtain ⟨code, hcode⟩ := exists_activeThresholdCode_of_circuit C hCd hCr
    refine ⟨code, funext fun x => ?_⟩
    have hfx := congrFun (hC x) 0
    simp only [single_apply] at hfx
    rw [← hcode x, hfx]
  have hcard_le := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    card_activeThresholdCode] at hcard_le
  exact hcard_le

/-- Elementary upper bound: `a ^ b ≤ 2 ^ (a * b)` for all natural numbers `a, b`. -/
private theorem pow_le_two_pow_mul (a b : ℕ) : a ^ b ≤ 2 ^ (a * b) := by
  have ha : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left ha b
    _ = 2 ^ (a * b) := by rw [← pow_mul]

/-- **Theorem `thm:junta_needs_fanout`** (`arXiv:2601.03243`, Appendix B):
For every constant depth `d ≥ 1`, there is a constant `c > 0` such that for every `ℓ ≥ 1`,
there exists a Boolean function `f : {0,1}^ℓ → {0,1}` (on `log(n)` bits, where `n = 2^ℓ`)
such that any depth-`≤ d` threshold circuit over `{¬, (Th_{≥ k})_{k ≥ 0}}` computing `f` has
fanout `r` satisfying `c · (r + 1) ^ (2 * d + 2) * (ℓ + 1) ^ 2 ≥ 2 ^ ℓ` (hence `r = n^{Ω(1)}`). -/
theorem thm_junta_needs_fanout (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℕ, 0 < c ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∃ f : BitString ℓ → Bool, ∀ (C : Circuit Threshold.signature ℓ 1) (r : ℕ),
        C.Computes Threshold.interpretation (single f) → C.depth ≤ d → FanoutAtMost C r →
        2 ^ ℓ ≤ c * (ℓ + 1) ^ 2 * (r + 1) ^ (2 * d + 2) := by
  refine ⟨100 * d ^ 2, by positivity, fun ℓ hℓ => ?_⟩
  by_contra hnot
  push Not at hnot
  -- Pick the smallest `r`? Even simpler: pick `r` achieving `2^ℓ > 100 d^2 (ℓ+1)^2 (r+1)^(2d+2)`!
  -- Wait: `r` can depend on `f`, so take the MAXIMUM over all `f : BitString ℓ → Bool` of the
  -- counterexample `r(f)`! Since every `r(f)` satisfies the strict upper bound, their max `R` ALSO
  -- satisfies `2^ℓ > 100 d^2 (ℓ+1)^2 (R+1)^(2d+2)`!
  choose C_f r_f hCf hCdf hCrf hltf using hnot
  let R : ℕ := Finset.univ.sup r_f
  have hR_lt : 100 * d ^ 2 * (ℓ + 1) ^ 2 * (R + 1) ^ (2 * d + 2) < 2 ^ ℓ := by
    have hne : (Finset.univ : Finset (BitString ℓ → Bool)).Nonempty :=
      ⟨fun _ => false, Finset.mem_univ _⟩
    obtain ⟨f₀, _, hf₀⟩ := Finset.exists_mem_eq_sup _ hne r_f
    rw [show R = r_f f₀ from hf₀]
    exact hltf f₀
  have hall : ∀ f : BitString ℓ → Bool,
      ∃ C : Circuit Threshold.signature ℓ 1,
        C.Computes Threshold.interpretation (single f) ∧ C.depth ≤ d ∧ FanoutAtMost C R := by
    intro f
    refine ⟨C_f f, hCf f, hCdf f, fun w => (hCrf f w).trans ?_⟩
    exact Finset.le_sup (f := r_f) (Finset.mem_univ f)
  have hcnt := two_pow_le_of_all_juntas hall
  let M := ℓ * d * (R + 1) ^ d
  -- Bound the RHS of `hcnt` by `2 ^ (100 * d^2 * (ℓ+1)^2 * (R+1)^(2*d+2))`!
  have hM_le : ℓ + M ≤ 2 * d * ℓ * (R + 1) ^ d := by
    have h1 : 1 ≤ d * (R + 1) ^ d := Nat.mul_pos hd (Nat.pow_pos (Nat.succ_pos R))
    dsimp only [M]; nlinarith
  have hA : 2 + (ℓ + M) ≤ 2 ^ (2 + (ℓ + M)) := Nat.lt_two_pow_self.le
  have hB : (M + 1) ^ (R * (ℓ + M)) ≤ 2 ^ ((M + 1) * (R * (ℓ + M))) := pow_le_two_pow_mul _ _
  have hC : (R * (ℓ + M) + 3) ^ M ≤ 2 ^ ((R * (ℓ + M) + 3) * M) := pow_le_two_pow_mul _ _
  have hpow : 2 ^ (2 ^ ℓ) ≤
      2 ^ ((2 + (ℓ + M)) + (M + 1) * (R * (ℓ + M)) + (R * (ℓ + M) + 3) * M) := by
    calc 2 ^ (2 ^ ℓ)
        ≤ (2 + (ℓ + M)) * (M + 1) ^ (R * (ℓ + M)) * (R * (ℓ + M) + 3) ^ M := hcnt
      _ ≤ 2 ^ (2 + (ℓ + M)) * 2 ^ ((M + 1) * (R * (ℓ + M))) *
            2 ^ ((R * (ℓ + M) + 3) * M) := Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC
      _ = 2 ^ ((2 + (ℓ + M)) + (M + 1) * (R * (ℓ + M)) + (R * (ℓ + M) + 3) * M) := by
            rw [← pow_add, ← pow_add]
  have hexp : 2 ^ ℓ ≤ (2 + (ℓ + M)) + (M + 1) * (R * (ℓ + M)) + (R * (ℓ + M) + 3) * M :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  -- Bound the exponent cleanly by `100 * d^2 * (ℓ + 1)^2 * (R + 1)^(2*d + 2)`:
  have hP : 1 ≤ (R + 1) ^ d := Nat.pow_pos (Nat.succ_pos R)
  have hP2 : (R + 1) ^ d * (R + 1) ^ d * (R + 1) ≤ (R + 1) ^ (2 * d + 2) := by
    calc (R + 1) ^ d * (R + 1) ^ d * (R + 1)
        = (R + 1) ^ (2 * d + 1) := by rw [← pow_add, ← pow_succ]; ring_nf
      _ ≤ (R + 1) ^ (2 * d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdP : 1 ≤ d * (R + 1) ^ d := Nat.mul_pos hd hP
  have hM1 : M + 1 ≤ 2 * d * (ℓ + 1) * (R + 1) ^ d := by dsimp only [M]; nlinarith
  have hlM : ℓ + M ≤ 2 * d * (ℓ + 1) * (R + 1) ^ d := by dsimp only [M]; nlinarith
  have hR_le : R ≤ R + 1 := Nat.le_succ R
  have hterm1 : 2 + (ℓ + M) ≤ 4 * d ^ 2 * (ℓ + 1) ^ 2 * (R + 1) ^ (2 * d + 2) := by
    have hPd : (R + 1) ^ d ≤ (R + 1) ^ (2 * d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hd2 : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
    have hl2 : ℓ + 1 ≤ (ℓ + 1) ^ 2 := Nat.le_self_pow (by norm_num) (ℓ + 1)
    have hprod : d * (ℓ + 1) * (R + 1) ^ d ≤ d ^ 2 * (ℓ + 1) ^ 2 * (R + 1) ^ (2 * d + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hd2 hl2) hPd
    have hpos : 1 ≤ d * (ℓ + 1) * (R + 1) ^ d :=
      Nat.mul_pos (Nat.mul_pos hd (by omega)) hP
    linarith
  have hterm2 : (M + 1) * (R * (ℓ + M)) ≤ 4 * d ^ 2 * (ℓ + 1) ^ 2 * (R + 1) ^ (2 * d + 2) := by
    calc (M + 1) * (R * (ℓ + M))
        ≤ (2 * d * (ℓ + 1) * (R + 1) ^ d) * ((R + 1) * (2 * d * (ℓ + 1) * (R + 1) ^ d)) :=
          Nat.mul_le_mul hM1 (Nat.mul_le_mul hR_le hlM)
      _ = 4 * d ^ 2 * (ℓ + 1) ^ 2 * ((R + 1) ^ d * (R + 1) ^ d * (R + 1)) := by ring
      _ ≤ 4 * d ^ 2 * (ℓ + 1) ^ 2 * (R + 1) ^ (2 * d + 2) := Nat.mul_le_mul_left _ hP2
  have hterm3 : (R * (ℓ + M) + 3) * M ≤ 16 * d ^ 2 * (ℓ + 1) ^ 2 * (R + 1) ^ (2 * d + 2) := by
    have h1 : R * (ℓ + M) + 3 ≤ 5 * d * (ℓ + 1) * ((R + 1) ^ d * (R + 1)) := by
      have hRM : R * (ℓ + M) ≤ (R + 1) * (2 * d * (ℓ + 1) * (R + 1) ^ d) :=
        Nat.mul_le_mul hR_le hlM
      have hpos : 1 ≤ d * (ℓ + 1) * ((R + 1) ^ d * (R + 1)) :=
        Nat.mul_pos (Nat.mul_pos hd (by omega)) (Nat.mul_pos hP (by omega))
      linarith
    calc (R * (ℓ + M) + 3) * M
        ≤ (5 * d * (ℓ + 1) * ((R + 1) ^ d * (R + 1))) * (2 * d * (ℓ + 1) * (R + 1) ^ d) :=
          Nat.mul_le_mul h1 (by omega)
      _ = 10 * d ^ 2 * (ℓ + 1) ^ 2 * ((R + 1) ^ d * (R + 1) ^ d * (R + 1)) := by ring
      _ ≤ 10 * d ^ 2 * (ℓ + 1) ^ 2 * (R + 1) ^ (2 * d + 2) := Nat.mul_le_mul_left _ hP2
      _ ≤ 16 * d ^ 2 * (ℓ + 1) ^ 2 * (R + 1) ^ (2 * d + 2) := by
          have := Nat.zero_le (d ^ 2 * (ℓ + 1) ^ 2 * (R + 1) ^ (2 * d + 2)); linarith
  linarith

/-- Wire renaming mapping the first `m` inputs of `Wire (m + ℓ) g` to the first `m` constant gates
and shifting remaining inputs and gates accordingly. -/
private def restrictWire {m ℓ g : ℕ} (w : Wire (m + ℓ) g) : Wire ℓ (m + g) :=
  match w with
  | .input i =>
    if hi : i.1 < m then .gate ⟨i.1, by omega⟩
    else .input ⟨i.1 - m, by omega⟩
  | .gate k => .gate ⟨m + k.1, by omega⟩

private theorem fin_foldl_max_le {n : ℕ} (f g : Fin n → ℕ) (a b : ℕ)
    (hab : a ≤ b) (hfg : ∀ i, f i ≤ g i) :
    Fin.foldl n (fun acc i => max acc (f i)) a ≤
      Fin.foldl n (fun acc i => max acc (g i)) b := by
  induction n generalizing a b with
  | zero => simpa using hab
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ]
    exact ih (fun i => f i.succ) (fun i => g i.succ) (max a (f 0)) (max b (g 0))
      (max_le_max hab (hfg 0)) (fun i => hfg i.succ)

private theorem fin_foldl_max_add_right {n : ℕ} (g : Fin n → ℕ) (a c : ℕ) :
    Fin.foldl n (fun acc i => max acc (g i + c)) (a + c) =
      Fin.foldl n (fun acc i => max acc (g i)) a + c := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ]
    have hmax : max (a + c) (g 0 + c) = max a (g 0) + c := by omega
    rw [hmax]
    exact ih (fun i => g i.succ) (max a (g 0))

/-- Hardwire the first `m` inputs of a threshold circuit to fixed bits `x : BitString m` using
`m` arity-0 constant gates, preserving fanout and increasing depth by at most `1`. -/
private def restrictThresholdCircuit {m ℓ : ℕ} (C : Circuit Threshold.signature (m + ℓ) 1)
    (x : BitString m) : Circuit Threshold.signature ℓ 1 :=
  let rec constProg : (k : ℕ) → (Fin k → Bool) → Program Threshold.signature ℓ k
    | 0, _ => .empty
    | k + 1, v =>
      (constProg k (fun i => v i.castSucc)).gate
        ⟨.threshold 0 (if v (Fin.last k) then 0 else 1), Fin.elim0⟩
  let rec appendProg {g : ℕ} (p : Program Threshold.signature (m + ℓ) g) :
      Program Threshold.signature ℓ (m + g) :=
    match p with
    | .empty => constProg m x
    | .gate q line => (appendProg q).gate (line.mapWires restrictWire)
  { size := m + C.size
    program := appendProg C.program
    outputs := fun o => restrictWire (C.outputs o) }

/-- **Corollary `cor:indexing_needs_fanout`** (`arXiv:2601.03243`, Appendix B):
For every constant depth `d ≥ 1`, there is a constant `c > 0` such that for every `ℓ ≥ 1`
(so `n = 2^ℓ`), any depth-`≤ d` threshold circuit over `{¬, (Th_{≥ k})_{k ≥ 0}}` computing
`indFunc ℓ : {0,1}^{2^ℓ + ℓ} → {0,1}` has fanout `r` satisfying
`c · (ℓ + 1)^2 · (r + 1)^{2 * (d + 1) + 2} ≥ 2^ℓ` (hence `r = n^{Ω(1)}`). -/
theorem cor_indexing_needs_fanout (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℕ, 0 < c ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ (C : Circuit Threshold.signature (2 ^ ℓ + ℓ) 1) (r : ℕ),
        C.Computes Threshold.interpretation (single (indFunc ℓ)) →
        C.depth ≤ d → FanoutAtMost C r →
        2 ^ ℓ ≤ c * (ℓ + 1) ^ 2 * (r + 1) ^ (2 * (d + 1) + 2) := by
  obtain ⟨c, hc, hjunta⟩ := thm_junta_needs_fanout (d + 1) (by omega)
  refine ⟨c, hc, fun ℓ hℓ C r hC hCd hCr => ?_⟩
  obtain ⟨f, hf⟩ := hjunta ℓ hℓ
  let tab : BitString (2 ^ ℓ) := fun i => f (fun j => Nat.testBit i.1 j.1)
  let Cf : Circuit Threshold.signature ℓ 1 := restrictThresholdCircuit C tab
  have hconst_eval : ∀ (k : ℕ) (v : Fin k → Bool) (y : BitString ℓ) (i : Fin k),
      (restrictThresholdCircuit.constProg (ℓ := ℓ) k v).eval Threshold.interpretation y i =
        v i := by
    intro k v y
    induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [restrictThresholdCircuit.constProg, Program.eval_gate_last, Line.eval,
          Threshold.interpretation_threshold]
        cases v (Fin.last k) <;> simp [Cslib.threshold, weight]
      · simp only [restrictThresholdCircuit.constProg, Program.eval_gate_castSucc]
        exact ih _ i'
  have hconst_depth : ∀ (k : ℕ) (v : Fin k → Bool) (i : Fin k),
      (restrictThresholdCircuit.constProg (ℓ := ℓ) k v).depths i = 1 := by
    intro k v
    induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [restrictThresholdCircuit.constProg, Program.depths_gate_last, Line.depth]
      · simp only [restrictThresholdCircuit.constProg, Program.depths_gate_castSucc]
        exact ih _ i'
  have hcs : ∀ {g : ℕ} (w' : Wire (2 ^ ℓ + ℓ) g),
      restrictWire (m := 2 ^ ℓ) (ℓ := ℓ) w'.castSucc =
        (restrictWire (m := 2 ^ ℓ) (ℓ := ℓ) w').castSucc := by
    intro g w'
    cases w' with
    | input i => dsimp only [restrictWire, Wire.castSucc]; split_ifs <;> rfl
    | gate k => rfl
  have hmapW_trace : ∀ {g : ℕ} (p : Program Threshold.signature (2 ^ ℓ + ℓ) g)
      (y : BitString ℓ) (w : Wire (2 ^ ℓ + ℓ) g),
      (restrictThresholdCircuit.appendProg tab p).trace Threshold.interpretation y
          (restrictWire w) =
        p.trace Threshold.interpretation (joinBits tab y) w := by
    intro g p y
    induction p with
    | empty =>
      intro w
      cases w with
      | input i =>
        dsimp only [restrictWire, restrictThresholdCircuit.appendProg]
        by_cases hi : i.1 < 2 ^ ℓ
        · simp only [hi, ↓reduceDIte, Program.trace_gateWire, Program.gateFunction_apply,
            Program.trace_input]
          rw [hconst_eval (2 ^ ℓ) tab y ⟨i.1, hi⟩]
          have heq : i = Fin.castAdd ℓ ⟨i.1, hi⟩ := Fin.ext rfl
          conv_rhs => rw [heq]
          rw [joinBits_castAdd]
        · simp only [hi, ↓reduceDIte, Program.trace_input]
          have heq : i = Fin.natAdd (2 ^ ℓ) ⟨i.1 - 2 ^ ℓ, by omega⟩ := Fin.ext (by dsimp; omega)
          conv_rhs => rw [heq]
          rw [joinBits_natAdd]
      | gate k => exact Fin.elim0 k
    | @gate g q line ih =>
      intro w
      induction w using Wire.lastCases with
      | last =>
        have hlast : restrictWire (m := 2 ^ ℓ) (ℓ := ℓ) (.gate (Fin.last g)) =
            .gate (Fin.last (2 ^ ℓ + g)) := by
          simp [restrictWire]; rfl
        rw [hlast]
        simp only [restrictThresholdCircuit.appendProg, Program.trace_gateWire,
          Program.gateFunction_apply, Program.eval_gate_last, Line.eval, Line.mapWires_op]
        congr 1; funext a
        exact ih (line.wires a)
      | castSucc w' =>
        rw [hcs w']
        simp only [restrictThresholdCircuit.appendProg, Program.trace_gate_castSucc]
        exact ih w'
  have hmapW_depth : ∀ {g : ℕ} (p : Program Threshold.signature (2 ^ ℓ + ℓ) g)
      (w : Wire (2 ^ ℓ + ℓ) g),
      (restrictThresholdCircuit.appendProg tab p).wireDepths (restrictWire w) ≤
        p.wireDepths w + 1 := by
    intro g p
    induction p with
    | empty =>
      intro w
      cases w with
      | input i =>
        dsimp only [restrictWire, restrictThresholdCircuit.appendProg]
        split_ifs with hi
        · simp [Program.wireDepths_gateWire, hconst_depth]
        · simp
      | gate k => exact Fin.elim0 k
    | @gate g q line ih =>
      intro w
      induction w using Wire.lastCases with
      | last =>
        have hlast : restrictWire (m := 2 ^ ℓ) (ℓ := ℓ) (.gate (Fin.last g)) =
            .gate (Fin.last (2 ^ ℓ + g)) := by
          simp [restrictWire]; rfl
        rw [hlast]
        simp only [restrictThresholdCircuit.appendProg, Program.wireDepths_gateWire,
          Program.depths_gate_last, Line.depth, Line.mapWires_op, Line.mapWires_wires]
        have hle := fin_foldl_max_le (n := Threshold.Op.arity line.op)
          (fun a => (restrictThresholdCircuit.appendProg tab q).wireDepths
            (restrictWire (line.wires a)))
          (fun a => q.wireDepths (line.wires a) + 1) 0 (0 + 1) (by omega)
          (fun a => ih (line.wires a))
        rw [fin_foldl_max_add_right] at hle
        omega
      | castSucc w' =>
        rw [hcs w']
        simp only [restrictThresholdCircuit.appendProg, Program.wireDepths_gate_castSucc]
        exact ih w'
  have hCf_comp : Cf.Computes Threshold.interpretation (single f) := by
    intro y; funext o; rw [Subsingleton.elim o 0, single_apply]
    change (restrictThresholdCircuit.appendProg tab C.program).trace Threshold.interpretation y
      (restrictWire (C.outputs 0)) = f y
    rw [hmapW_trace]
    have hCy := congrFun (hC (joinBits tab y)) 0
    simp only [Circuit.eval, Function.comp_apply, single_apply] at hCy
    rw [hCy]
    have hidx_lt : ∑ k : Fin ℓ, (y k).toNat * 2 ^ k.1 < 2 ^ ℓ := by
      have hle : ∑ k : Fin ℓ, (y k).toNat * 2 ^ k.1 ≤ ∑ k : Fin ℓ, 2 ^ k.1 :=
        Finset.sum_le_sum fun k _ => by cases y k <;> simp
      have hgeom : ∀ m : ℕ, ∑ k : Fin m, 2 ^ k.1 < 2 ^ m := fun m => by
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega
      have := hgeom ℓ
      omega
    rw [indFunc_joinBits tab y hidx_lt]
    dsimp only [tab]
    congr 1; funext j
    have hbin : ∀ (m : ℕ) (v : Fin m → Bool) (j : Fin m),
        Nat.testBit (∑ k : Fin m, (v k).toNat * 2 ^ k.1) j.1 = v j := by
      intro m
      induction m with
      | zero => intro _ j; exact Fin.elim0 j
      | succ m ihm =>
        intro v j
        rw [Fin.sum_univ_succ]
        have hshift : (∑ k : Fin m, (v k.succ).toNat * 2 ^ (k.succ : ℕ)) =
            2 * ∑ k : Fin m, (v k.succ).toNat * 2 ^ k.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Fin.val_succ, pow_succ]; ring
        rw [hshift]
        simp only [Fin.val_zero, pow_zero, mul_one]
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Fin.val_zero, Nat.testBit_zero]
          cases v 0 <;> simp [Nat.add_mod]
        · simp only [Fin.val_succ, Nat.testBit_succ]
          have hdiv : ((v 0).toNat + 2 * ∑ k : Fin m, (v k.succ).toNat * 2 ^ k.1) / 2 =
              ∑ k : Fin m, (v k.succ).toNat * 2 ^ k.1 := by
            cases v 0
            · simp
            · simp; omega
          rw [hdiv]
          exact ihm (fun k => v k.succ) j'
    exact hbin ℓ y j
  have hCf_depth : Cf.depth ≤ d + 1 := by
    simp only [Circuit.depth, Fin.foldl_succ_last, Fin.foldl_zero, Nat.zero_max]
    have h1 := hmapW_depth C.program (C.outputs 0)
    have h2 : C.program.wireDepths (C.outputs 0) ≤ C.depth := C.outputDepths_le_depth 0
    change (restrictThresholdCircuit.appendProg tab C.program).wireDepths
      (restrictWire (C.outputs 0)) ≤ d + 1
    omega
  have hCf_fanout : FanoutAtMost Cf r := by
    change ∀ w : Wire ℓ (2 ^ ℓ + C.size), wireFanout Cf w ≤ r
    intro w
    let w₀ : Wire (2 ^ ℓ + ℓ) C.size :=
      match w with
      | .input j => .input ⟨2 ^ ℓ + j.1, by omega⟩
      | .gate k =>
        if hk : k.1 < 2 ^ ℓ then .input ⟨k.1, by omega⟩
        else .gate ⟨k.1 - 2 ^ ℓ, by omega⟩
    have hw₀ : restrictWire w₀ = w := by
      cases w with
      | input j =>
        dsimp only [w₀, restrictWire]
        have hnot : ¬(2 ^ ℓ + j.1 < 2 ^ ℓ) := by omega
        simp [hnot]
      | gate k =>
        dsimp only [w₀, restrictWire]
        by_cases hk : k.1 < 2 ^ ℓ
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          exact congrArg Wire.gate (Fin.ext (by dsimp; omega))
    have hmapW_inj : ∀ {g : ℕ},
        Function.Injective (restrictWire (m := 2 ^ ℓ) (ℓ := ℓ) (g := g)) := by
      intro g a b h
      cases a with
      | input ia =>
        cases b with
        | input ib =>
          dsimp only [restrictWire] at h
          by_cases ha : ia.1 < 2 ^ ℓ <;> by_cases hb : ib.1 < 2 ^ ℓ <;>
            simp only [ha, hb, ↓reduceDIte] at h
          · injection h with h'
            exact congrArg Wire.input (Fin.ext (by simpa using congrArg Fin.val h'))
          · cases h
          · cases h
          · injection h with h'
            exact congrArg Wire.input
              (Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega))
        | gate kb =>
          dsimp only [restrictWire] at h
          by_cases ha : ia.1 < 2 ^ ℓ <;> simp only [ha, ↓reduceDIte] at h
          · injection h with h'; have := congrArg Fin.val h'; dsimp at this; omega
          · cases h
      | gate ka =>
        cases b with
        | input ib =>
          dsimp only [restrictWire] at h
          by_cases hb : ib.1 < 2 ^ ℓ <;> simp only [hb, ↓reduceDIte] at h
          · injection h with h'; have := congrArg Fin.val h'; dsimp at this; omega
          · cases h
        | gate kb =>
          dsimp only [restrictWire] at h
          injection h with h'
          exact congrArg Wire.gate (Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega))
    have hlines_lt : ∀ {g : ℕ} (p : Program Threshold.signature (2 ^ ℓ + ℓ) g)
        (k : Fin (2 ^ ℓ + g)), k.1 < 2 ^ ℓ →
          Threshold.signature.Arity
            ((restrictThresholdCircuit.appendProg tab p).lines k).op = 0 := by
      intro g p
      induction p with
      | empty =>
        intro k _
        have hcl : ∀ (m : ℕ) (v : Fin m → Bool) (i : Fin m),
            Threshold.signature.Arity
              ((restrictThresholdCircuit.constProg (ℓ := ℓ) m v).lines i).op = 0 := by
          intro m v; induction m with
          | zero => intro i; exact Fin.elim0 i
          | succ m ihm =>
            intro i; refine Fin.lastCases ?_ (fun i' => ?_) i
            · simp [restrictThresholdCircuit.constProg]
            · simp only [restrictThresholdCircuit.constProg, Program.lines_gate_castSucc,
                Line.mapWires_op]
              exact ihm _ i'
        exact hcl (2 ^ ℓ) tab k
      | @gate g q line ih =>
        intro k hk
        refine Fin.lastCases ?_ (fun k' => ?_) k hk
        · intro hk'; simp at hk'
        · intro hk'
          simp only [restrictThresholdCircuit.appendProg, Program.lines_gate_castSucc,
            Line.mapWires_op]
          exact ih k' hk'
    have hlines_ge : ∀ {g : ℕ} (p : Program Threshold.signature (2 ^ ℓ + ℓ) g) (k : Fin g),
        (restrictThresholdCircuit.appendProg tab p).lines ⟨2 ^ ℓ + k.1, by omega⟩ =
          (p.lines k).mapWires restrictWire := by
      intro g p
      induction p with
      | empty => intro k; exact Fin.elim0 k
      | @gate g q line ih =>
        intro k
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · have heq : (⟨2 ^ ℓ + (Fin.last g).1, by omega⟩ : Fin (2 ^ ℓ + g + 1)) =
              Fin.last (2 ^ ℓ + g) := Fin.ext rfl
          rw [heq]
          simp only [restrictThresholdCircuit.appendProg, Program.lines_gate_last]
          exact Line.ext rfl (funext fun a => (hcs (line.wires a)).symm)
        · have heq : (⟨2 ^ ℓ + k'.castSucc.1, by omega⟩ : Fin (2 ^ ℓ + g + 1)) =
              (⟨2 ^ ℓ + k'.1, by omega⟩ : Fin (2 ^ ℓ + g)).castSucc := Fin.ext rfl
          rw [heq]
          simp only [restrictThresholdCircuit.appendProg, Program.lines_gate_castSucc, ih k']
          exact Line.ext rfl (funext fun a => (hcs ((q.lines k').wires a)).symm)
    have hfan_eq : wireFanout Cf w = wireFanout C w₀ := by
      dsimp only [wireFanout, Cf, restrictThresholdCircuit]
      rw [← hw₀]
      have hsplit : ∑ k : Fin (2 ^ ℓ + C.size),
            #{a : Fin (Threshold.signature.Arity
                ((restrictThresholdCircuit.appendProg tab C.program).lines k).op) |
              ((restrictThresholdCircuit.appendProg tab C.program).lines k).wires a =
                restrictWire w₀} =
          ∑ k : Fin C.size,
            #{a : Fin (Threshold.signature.Arity
                ((restrictThresholdCircuit.appendProg tab C.program).lines
                  ⟨2 ^ ℓ + k.1, by omega⟩).op) |
              ((restrictThresholdCircuit.appendProg tab C.program).lines
                ⟨2 ^ ℓ + k.1, by omega⟩).wires a = restrictWire w₀} := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun k : Fin C.size =>
            (⟨2 ^ ℓ + k.1, by omega⟩ : Fin (2 ^ ℓ + C.size))))]
        · rw [Finset.sum_image (fun a _ b _ h =>
            Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
        · intro k _ hk
          have hlt : k.1 < 2 ^ ℓ := by
            by_contra hge; push Not at hge; apply hk
            rw [Finset.mem_image]
            exact ⟨⟨k.1 - 2 ^ ℓ, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          have har := hlines_lt C.program k hlt
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a _; exact absurd a.2 (by omega)
      rw [hsplit]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlines_ge C.program k]
      simp only [Line.mapWires_op, Line.mapWires_wires, hmapW_inj.eq_iff]
      rfl
    rw [hfan_eq]
    exact hCr w₀
  exact hf Cf r hCf_comp hCf_depth hCf_fanout

end Papers.arxiv_2601_03243
