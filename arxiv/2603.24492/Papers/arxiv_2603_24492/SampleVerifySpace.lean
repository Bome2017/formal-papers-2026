module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24492.Defs
public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Space
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PairSampler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Space-Preserving Sample-and-Verify Compiler and Isomorphism Invariance

This module upgrades `Cslib.Complexity.exists_machine_sampleVerify_of_bound` to preserve explicit
all-prefix, all-branch workspace bounds (`toNTM.RunsInSpace`), wraps it into a factored-time
polynomial-space Monte-Carlo compiler (`exists_monteCarlo_of_verifier`), and records graph
isomorphism invariance of `HasPartialCycleCover`.

## Main results

* `Papers.arxiv_2603_24492.exists_machine_sampleVerify_of_bound_space`: sample-and-verify
  fair-coin multi-tape PTM preserving both per-instance halting time `O(B a)` and all-branch
  workspace `toNTM.RunsInSpace (enc a) (O(S_bound a))`.
* `Papers.arxiv_2603_24492.exists_monteCarlo_of_verifier`: compiles any poly-time random-bit
  budget and `FactorTimePolySpace (fun p => 4 ^ tau p.1)` deterministic verifier into a single
  fair-coin multi-tape PTM running in time `C · 4 ^ (tau a) · (|input| + 1) ^ E` and space
  `C · (|input| + 1) ^ E`.
* `Papers.arxiv_2603_24492.hasPartialCycleCover_iff_of_iso`: `HasPartialCycleCover` is
  invariant under graph isomorphism `G ≃g H`.
-/

public section

namespace Papers.arxiv_2603_24492

open Cslib Cslib.Complexity Cslib.GenericRAM
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Space-preserving sample-and-verify compiler -/

private theorem ofDeterministic_halted_mc {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {t : ℕ} {input : List Bool} {cfg : MultiTapeMachine.Config k Bool State Empty input}
    (h : (tm.runFrom cfg.tapes t).state = none) :
    ∀ final ∈ (ProbComp.eval ((MultiTapePTM.ofDeterministic tm).runClosedConfigFrom t cfg)).support,
      final.tapes.state = none := by
  intro final hfinal
  rw [MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic, PMF.mem_support_pure_iff] at hfinal
  exact hfinal ▸ h

private theorem pairSampler_runsInSpace_zero (word : List Bool) :
    MultiTapePTM.pairSampler.toNTM.RunsInSpace word 0 :=
  MultiTapeNTM.runsInSpace_zero_tapes MultiTapePTM.pairSampler.toNTM word 0

/-- **Space-preserving sample and verify within per-instance time and space bounds.**
Extends `Cslib.Complexity.exists_machine_sampleVerify_of_bound` with an explicit all-prefix,
all-branch workspace bound `machine.toNTM.RunsInSpace (enc a) (c * S_bound a + c)` via
`Turing.MultiTapePTM.runsInSpace_toNTM_comp` and `Turing.MultiTapePTM.toNTM_ofDeterministic`. -/
theorem exists_machine_sampleVerify_of_bound_space {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} {ℓ : α → ℕ}
    {Tℓ Sℓ : α → ℕ} {T S : α × List Bool → ℕ} {B S_bound : α → ℕ}
    (hℓ : ComputableInO ℓ enc encUnary Tℓ Sℓ)
    (hV : ComputableInO V (encPair enc encBits) encBool T S)
    (hB : ∀ a w, w.length = ℓ a → (enc a).length + Tℓ a + T (a, w) ≤ B a)
    (hS : ∀ a w, w.length = ℓ a → (enc a).length + Sℓ a + S (a, w) + ℓ a ≤ S_bound a) :
    ∃ (c k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ a,
        (∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom (c * B a + c)
          (machine.initialConfig (enc a)))).support, final.tapes.state = none) ∧
        machine.toNTM.RunsInSpace (enc a) (c * S_bound a + c) ∧
        ProbComp.eval (machine.runClosed (c * B a + c) (enc a)) =
          (Cslib.BitString.uniformList (ℓ a)).map fun w => [V (a, w)] := by
  obtain ⟨c₁, ⟨k₁, Q₁, _, tm₁, h₁⟩, -⟩ :=
    (ComputableInO.of_eq (f := fun a : α => a) (encIn := enc) (encMid := enc) fun _ => rfl).prod hℓ
  obtain ⟨c₃, ⟨k₃, Q₃, _, tm₃, h₃⟩, -⟩ := hV
  let u (a : α) : List Bool := frame (enc a) ++ List.replicate (ℓ a) true
  let t₁ (a : α) : ℕ := c₁ * ((enc a).length + Tℓ a + 1)
  let t₂ (a : α) : ℕ := (u a).length + 1
  let t₃ (a : α) : ℕ := c₃ * (B a + 1)
  have hrun₁ (a : α) := (h₁ a).runFrom_of_le (le_refl (t₁ a))
  have hlen₁ (a : α) : (u a).length ≤ t₁ a := (h₁ a).length_output_le
  let M₁ : MultiTapePTM k₁ Bool Q₁ := MultiTapePTM.ofDeterministic tm₁
  have hfirst₁ (a : α) :=
    ofDeterministic_halted_mc tm₁ (cfg := M₁.initialConfig (enc a)) (hrun₁ a).1
  have hout₁ (a : α) : ProbComp.eval (M₁.runClosed (t₁ a) (enc a)) = PMF.pure (u a) := by
    rw [MultiTapePTM.eval_runClosed_ofDeterministic, (hrun₁ a).2]; rfl
  have hsecond₁ (a : α) : ∀ word ∈ (ProbComp.eval (M₁.runClosed (t₁ a) (enc a))).support,
      ∀ final ∈ (ProbComp.eval (MultiTapePTM.pairSampler.runClosedConfigFrom (t₂ a)
        (MultiTapePTM.pairSampler.initialConfig word))).support, final.tapes.state = none := by
    intro word hword
    rw [hout₁ a, PMF.mem_support_pure_iff] at hword
    subst hword
    exact MultiTapePTM.pairSampler_halted (enc a) (List.replicate (ℓ a) true)
  let P₁₂ := MultiTapePTM.pairSampler.comp M₁ false
  let t₁₂ (a : α) : ℕ := t₁ a + (t₁ a + 4 + t₂ a)
  have heval₁₂ (a : α) : ProbComp.eval (P₁₂.runClosed (t₁₂ a) (enc a)) =
      (Cslib.BitString.uniformList (ℓ a)).map (frame (enc a) ++ ·) := by
    rw [MultiTapePTM.eval_comp M₁ MultiTapePTM.pairSampler false (enc a) (t₁ a) (t₂ a)
      (hfirst₁ a) (hsecond₁ a), hout₁ a, Cslib.Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
    simpa only [List.length_replicate, u] using
      MultiTapePTM.eval_pairSampler (enc a) (List.replicate (ℓ a) true)
  have hhalt₁₂ (a : α) := MultiTapePTM.comp_halted M₁ MultiTapePTM.pairSampler false (enc a)
    (t₁ a) (t₂ a) (hfirst₁ a) (hsecond₁ a)
  let M₃ : MultiTapePTM k₃ Bool Q₃ := MultiTapePTM.ofDeterministic tm₃
  have hrun₃ (a : α) (w : List Bool) (hw : w.length = ℓ a) :=
    (h₃ (a, w)).runFrom_of_le (J := t₃ a) (Nat.mul_le_mul_left c₃ (by have := hB a w hw; omega))
  have hsecond₂ (a : α) : ∀ word ∈ (ProbComp.eval (P₁₂.runClosed (t₁₂ a) (enc a))).support,
      ∀ final ∈ (ProbComp.eval (M₃.runClosedConfigFrom (t₃ a) (M₃.initialConfig word))).support,
      final.tapes.state = none := by
    intro word hw
    rw [heval₁₂ a] at hw
    obtain ⟨w, hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    exact ofDeterministic_halted_mc tm₃
      (hrun₃ a w (Cslib.BitString.mem_support_uniformList_iff.mp hw')).1
  let P := M₃.comp P₁₂ false
  let total (a : α) : ℕ := t₁₂ a + (t₁₂ a + 4 + t₃ a)
  have hhalt (a : α) := MultiTapePTM.comp_halted P₁₂ M₃ false (enc a) (t₁₂ a) (t₃ a) (hhalt₁₂ a)
    (hsecond₂ a)
  have heval (a : α) : ProbComp.eval (P.runClosed (total a) (enc a)) =
      (Cslib.BitString.uniformList (ℓ a)).map fun w => [V (a, w)] := by
    rw [MultiTapePTM.eval_comp P₁₂ M₃ false (enc a) (t₁₂ a) (t₃ a) (hhalt₁₂ a) (hsecond₂ a),
      Cslib.Probability.PMF.monad_bind_eq_bind, heval₁₂ a, PMF.bind_map, ← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun w hw => ?_
    simp only [Function.comp_apply]
    rw [MultiTapePTM.eval_runClosed_ofDeterministic]
    exact congrArg PMF.pure (hrun₃ a w (Cslib.BitString.mem_support_uniformList_iff.mp hw)).2
  have hS_base (a : α) : (enc a).length + Sℓ a + ℓ a ≤ S_bound a := by
    have := hS a (List.replicate (ℓ a) false) (List.length_replicate ..)
    omega
  have hu_len (a : α) : (u a).length ≤ 2 * S_bound a + 1 := by
    have := hS_base a
    simp only [u, List.length_append, length_frame, List.length_replicate]
    omega
  have hspace₁₂ (a : α) : P₁₂.toNTM.RunsInSpace (enc a)
      ((0 + k₁ + 2) * (2 * max (max (c₁ * (S_bound a + 1)) 0)
        ((2 * S_bound a + 1) + 2) + 1)) := by
    refine MultiTapePTM.runsInSpace_toNTM_comp M₁ MultiTapePTM.pairSampler false
      (hfirst₁ a) ?_ ?_ ?_
    · rw [MultiTapePTM.toNTM_ofDeterministic]
      exact (h₁ a).2.2.mono (Nat.mul_le_mul_left c₁ (by dsimp only; have := hS_base a; omega))
    · intro word hw
      rw [hout₁ a, PMF.mem_support_pure_iff] at hw
      exact hw ▸ hu_len a
    · intro word _
      exact pairSampler_runsInSpace_zero word
  let K₁₂ : ℕ := (k₁ + 2) * (2 * (c₁ + 2) + 6)
  have hspace₁₂' (a : α) : P₁₂.toNTM.RunsInSpace (enc a) (K₁₂ * S_bound a + K₁₂) := by
    refine (hspace₁₂ a).mono ?_
    have hmax1 : max (max (c₁ * (S_bound a + 1)) 0) ((2 * S_bound a + 1) + 2) ≤
        (c₁ + 2) * S_bound a + (c₁ + 3) := by
      have : c₁ * (S_bound a + 1) = c₁ * S_bound a + c₁ := by ring
      have : (c₁ + 2) * S_bound a = c₁ * S_bound a + 2 * S_bound a := by ring
      omega
    have h2 : 2 * max (max (c₁ * (S_bound a + 1)) 0) ((2 * S_bound a + 1) + 2) + 1 ≤
        (2 * (c₁ + 2) + 6) * S_bound a + (2 * (c₁ + 2) + 6) := by
      have : (2 * (c₁ + 2) + 6) * S_bound a =
          2 * ((c₁ + 2) * S_bound a) + 6 * S_bound a := by ring
      omega
    have hmul := Nat.mul_le_mul_left (k₁ + 2) h2
    have heq : (k₁ + 2) * ((2 * (c₁ + 2) + 6) * S_bound a + (2 * (c₁ + 2) + 6)) =
        K₁₂ * S_bound a + K₁₂ := by dsimp only [K₁₂]; ring
    simpa only [zero_add, heq] using hmul
  have hspaceP (a : α) : P.toNTM.RunsInSpace (enc a)
      ((k₃ + (0 + k₁ + 2) + 2) * (2 * max (max (K₁₂ * S_bound a + K₁₂) (c₃ * (S_bound a + 1)))
        ((2 * S_bound a + 1) + 2) + 1)) := by
    refine MultiTapePTM.runsInSpace_toNTM_comp P₁₂ M₃ false (hhalt₁₂ a) (hspace₁₂' a) ?_ ?_
    · intro word hw
      rw [heval₁₂ a] at hw
      obtain ⟨w, hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
      have hwl := Cslib.BitString.mem_support_uniformList_iff.mp hw'
      have := hS_base a
      simp only [List.length_append, length_frame, hwl]
      omega
    · intro word hw
      rw [heval₁₂ a] at hw
      obtain ⟨w, hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
      have hwl := Cslib.BitString.mem_support_uniformList_iff.mp hw'
      rw [MultiTapePTM.toNTM_ofDeterministic]
      have hrunSp : tm₃.toMultiTapeNTM.RunsInSpace (encPair enc encBits (a, w))
          (c₃ * (S (a, w) + 1)) := (h₃ (a, w)).2.2
      exact hrunSp.mono (Nat.mul_le_mul_left c₃ (by have := hS a w hwl; omega))
  let cTime : ℕ := 6 * c₁ + c₃ + 14
  let cSpace : ℕ := (k₃ + k₁ + 4) * (2 * (K₁₂ + c₃ + 2) + 6)
  let c : ℕ := max cTime cSpace
  have hleTime (a : α) : total a ≤ c * B a + c := by
    have ht₁ : t₁ a ≤ c₁ * (B a + 1) := Nat.mul_le_mul_left c₁ (by
      have := hB a (List.replicate (ℓ a) false) (List.length_replicate ..); omega)
    have hlen := hlen₁ a
    have h1 : total a ≤ cTime * B a + cTime := by
      calc total a ≤ 6 * t₁ a + 14 + t₃ a := by simp only [total, t₁₂, t₂]; omega
        _ ≤ 6 * (c₁ * (B a + 1)) + 14 + c₃ * (B a + 1) := by gcongr
        _ ≤ cTime * B a + cTime := by
          have : cTime * B a + cTime =
              6 * (c₁ * (B a + 1)) + 14 + c₃ * (B a + 1) + 14 * B a := by dsimp only [cTime]; ring
          omega
    have hleC : cTime ≤ c := le_max_left _ _
    exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hleC) hleC)
  have hleSpace (a : α) : P.toNTM.RunsInSpace (enc a) (c * S_bound a + c) := by
    refine (hspaceP a).mono ?_
    have hmax1 : max (max (K₁₂ * S_bound a + K₁₂) (c₃ * (S_bound a + 1)))
        ((2 * S_bound a + 1) + 2) ≤ (K₁₂ + c₃ + 2) * S_bound a + (K₁₂ + c₃ + 3) := by
      have : c₃ * (S_bound a + 1) = c₃ * S_bound a + c₃ := by ring
      have : (K₁₂ + c₃ + 2) * S_bound a =
          K₁₂ * S_bound a + c₃ * S_bound a + 2 * S_bound a := by ring
      omega
    have h2 : 2 * max (max (K₁₂ * S_bound a + K₁₂) (c₃ * (S_bound a + 1)))
        ((2 * S_bound a + 1) + 2) + 1 ≤
        (2 * (K₁₂ + c₃ + 2) + 6) * S_bound a + (2 * (K₁₂ + c₃ + 2) + 6) := by
      have : (2 * (K₁₂ + c₃ + 2) + 6) * S_bound a =
          2 * ((K₁₂ + c₃ + 2) * S_bound a) + 6 * S_bound a := by ring
      omega
    have hmul := Nat.mul_le_mul_left (k₃ + k₁ + 4) h2
    have h1 : (k₃ + (0 + k₁ + 2) + 2) * (2 * max (max (K₁₂ * S_bound a + K₁₂)
        (c₃ * (S_bound a + 1))) ((2 * S_bound a + 1) + 2) + 1) ≤ cSpace * S_bound a + cSpace := by
      have hk : k₃ + (0 + k₁ + 2) + 2 = k₃ + k₁ + 4 := by omega
      have heq : (k₃ + k₁ + 4) * ((2 * (K₁₂ + c₃ + 2) + 6) * S_bound a +
          (2 * (K₁₂ + c₃ + 2) + 6)) = cSpace * S_bound a + cSpace := by dsimp only [cSpace]; ring
      rw [hk, ← heq]
      exact hmul
    have hleC : cSpace ≤ c := le_max_right _ _
    exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hleC) hleC)
  refine ⟨c, _, _, inferInstance, P, fun a => ⟨?_, hleSpace a, ?_⟩⟩
  · rw [P.eval_runClosedConfigFrom_eq_of_halted _ (hleTime a) (hhalt a)]
    exact hhalt a
  · rw [P.eval_runClosed_eq_of_halted _ (hleTime a) (hhalt a)]
    exact heval a

/-- **Factored-time polynomial-space Monte-Carlo compiler.**
Given a poly-time random-bit budget `randLen : α → ℕ` and a seeded deterministic verifier `V`
certified in `FactorTimePolySpace (fun p => 4 ^ tau p.1)`, produces a single fair-coin multi-tape
PTM halting in worst-case time `C · 4 ^ (tau a) · (|enc a| + 1) ^ E`, using all-branch workspace
`C · (|enc a| + 1) ^ E`, with exact output distribution `(uniformList (randLen a)).map [V (a, ·)]`.
-/
theorem exists_monteCarlo_of_verifier {α : Type} {enc : α ↪ List Bool}
    {tau : α → ℕ} {randLen : α → ℕ} {V : α × List Bool → Bool}
    {cV : NativeCertificate V (encPair enc encBits) encBool}
    (hℓ_poly : ComputableInPolyTime randLen enc encUnary)
    (hV_ftps : cV.FactorTimePolySpace (fun p => 4 ^ tau p.1)) :
    ∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ a : α,
        let Tbound := C * 4 ^ tau a * ((enc a).length + 1) ^ E
        let Sbound := C * ((enc a).length + 1) ^ E
        (∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom Tbound
          (machine.initialConfig (enc a)))).support, final.tapes.state = none) ∧
        machine.toNTM.RunsInSpace (enc a) Sbound ∧
        ProbComp.eval (machine.runClosed Tbound (enc a)) =
          (Cslib.BitString.uniformList (randLen a)).map fun w => [V (a, w)] := by
  obtain ⟨eℓ, hℓ_inO⟩ := (NativeCertificate.FactorTimePolySpace.ofPolyTime hℓ_poly).computableInO
  obtain ⟨eV, hV_inO⟩ := hV_ftps.computableInO
  have hℓ_bd : PolyBounded (fun a : α => (enc a).length) randLen := by
    simpa [encUnary_apply] using hℓ_poly.polyBounded_length
  obtain ⟨cR, dR, hcR⟩ := hℓ_bd.exists_le
  let La (a : α) : ℕ := (enc a).length + 1
  let P_len (a : α) : ℕ := (cR + 3) * (La a) ^ (dR + 1)
  have hpair_le : ∀ (a : α) (w : List Bool), w.length = randLen a →
      (encPair enc encBits (a, w)).length + 1 ≤ P_len a := by
    intro a w hw
    rw [length_encPair, encBits_apply, hw]
    have h1 := hcR a
    have hL1 : 1 ≤ La a := Nat.succ_pos _
    have hpow1 : La a ≤ (La a) ^ (dR + 1) := by
      simpa using Nat.pow_le_pow_right hL1 (by omega : 1 ≤ dR + 1)
    have hpow2 : (La a) ^ dR ≤ (La a) ^ (dR + 1) :=
      Nat.pow_le_pow_right hL1 (Nat.le_succ dR)
    have hmul : cR * (La a) ^ dR ≤ cR * (La a) ^ (dR + 1) := Nat.mul_le_mul_left cR hpow2
    have hmul3 : (cR + 3) * (La a) ^ (dR + 1) =
        cR * (La a) ^ (dR + 1) + 3 * (La a) ^ (dR + 1) := by ring
    dsimp only [P_len, La] at *
    omega
  let E : ℕ := max (max (eℓ + 1) (dR + 1)) ((dR + 1) * eV + 1)
  let K0 : ℕ := (cR + 3) ^ eV + cR + 4
  let B (a : α) : ℕ := K0 * 4 ^ tau a * (La a) ^ E
  let S_bound (a : α) : ℕ := K0 * (La a) ^ E
  have hB : ∀ a w, w.length = randLen a →
      (enc a).length + (1 * (La a) ^ eℓ) +
        (4 ^ tau a * ((encPair enc encBits (a, w)).length + 1) ^ eV) ≤ B a := by
    intro a w hw
    have hL1 : 1 ≤ La a := Nat.succ_pos _
    have h4pos : 1 ≤ 4 ^ tau a := Nat.one_le_pow _ _ (by omega)
    have hLa_le : La a ≤ (La a) ^ E := by
      simpa using Nat.pow_le_pow_right hL1 (by dsimp only [E]; omega : 1 ≤ E)
    have hp1 : (enc a).length ≤ (La a) ^ E := (Nat.le_succ _).trans hLa_le
    have hp2 : (La a) ^ eℓ ≤ (La a) ^ E := Nat.pow_le_pow_right hL1 (by dsimp only [E]; omega)
    have hp3 : ((encPair enc encBits (a, w)).length + 1) ^ eV ≤ (cR + 3) ^ eV * (La a) ^ E := by
      calc ((encPair enc encBits (a, w)).length + 1) ^ eV
          ≤ (P_len a) ^ eV := Nat.pow_le_pow_left (hpair_le a w hw) eV
        _ = (cR + 3) ^ eV * (La a) ^ ((dR + 1) * eV) := by
            dsimp only [P_len]; rw [Nat.mul_pow, ← pow_mul]
        _ ≤ (cR + 3) ^ eV * (La a) ^ E :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by dsimp only [E]; omega))
    have hmul3 : 4 ^ tau a * ((encPair enc encBits (a, w)).length + 1) ^ eV ≤
        (cR + 3) ^ eV * 4 ^ tau a * (La a) ^ E := by
      have := Nat.mul_le_mul_left (4 ^ tau a) hp3
      linarith
    have h12 : (enc a).length + 1 * (La a) ^ eℓ ≤ 2 * 4 ^ tau a * (La a) ^ E := by nlinarith
    have hK : ((cR + 3) ^ eV + 2) * 4 ^ tau a * (La a) ^ E ≤ B a := by
      dsimp only [B, K0]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    nlinarith
  have hS : ∀ a w, w.length = randLen a →
      (enc a).length + (La a) ^ eℓ + ((encPair enc encBits (a, w)).length + 1) ^ eV +
        randLen a ≤ S_bound a := by
    intro a w hw
    have hL1 : 1 ≤ La a := Nat.succ_pos _
    have hLa_le : La a ≤ (La a) ^ E := by
      simpa using Nat.pow_le_pow_right hL1 (by dsimp only [E]; omega : 1 ≤ E)
    have hp1 : (enc a).length ≤ (La a) ^ E := (Nat.le_succ _).trans hLa_le
    have hp2 : (La a) ^ eℓ ≤ (La a) ^ E := Nat.pow_le_pow_right hL1 (by dsimp only [E]; omega)
    have hp3 : ((encPair enc encBits (a, w)).length + 1) ^ eV ≤ (cR + 3) ^ eV * (La a) ^ E := by
      calc ((encPair enc encBits (a, w)).length + 1) ^ eV
          ≤ (P_len a) ^ eV := Nat.pow_le_pow_left (hpair_le a w hw) eV
        _ = (cR + 3) ^ eV * (La a) ^ ((dR + 1) * eV) := by
            dsimp only [P_len]; rw [Nat.mul_pow, ← pow_mul]
        _ ≤ (cR + 3) ^ eV * (La a) ^ E :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by dsimp only [E]; omega))
    have hp4 : randLen a ≤ cR * (La a) ^ E :=
      (hcR a).trans (Nat.mul_le_mul_left cR (Nat.pow_le_pow_right hL1 (by dsimp only [E]; omega)))
    dsimp only [S_bound, K0]
    nlinarith
  obtain ⟨c, k, State, hFin, machine, hmach⟩ :=
    exists_machine_sampleVerify_of_bound_space hℓ_inO hV_inO hB hS
  refine ⟨c * K0 + c, E, k, State, hFin, machine, fun a => ?_⟩
  obtain ⟨hhalt, hspace, heval⟩ := hmach a
  have hL1 : 1 ≤ (La a) ^ E := Nat.one_le_pow E (La a) (Nat.succ_pos _)
  have h4pos : 1 ≤ 4 ^ tau a := Nat.one_le_pow _ _ (by omega)
  have hTle : c * B a + c ≤ (c * K0 + c) * 4 ^ tau a * (La a) ^ E := by
    dsimp only [B]
    have hmul : (c * K0 + c) * 4 ^ tau a * (La a) ^ E =
        c * (K0 * 4 ^ tau a * (La a) ^ E) + c * (4 ^ tau a * (La a) ^ E) := by ring
    have h1 : 1 ≤ 4 ^ tau a * (La a) ^ E := Nat.mul_pos h4pos hL1
    nlinarith
  have hSle : c * S_bound a + c ≤ (c * K0 + c) * (La a) ^ E := by
    dsimp only [S_bound]
    have hmul : (c * K0 + c) * (La a) ^ E = c * (K0 * (La a) ^ E) + c * (La a) ^ E := by ring
    nlinarith
  refine ⟨?_, hspace.mono hSle, ?_⟩
  · rw [machine.eval_runClosedConfigFrom_eq_of_halted _ hTle hhalt]
    exact hhalt
  · rw [machine.eval_runClosed_eq_of_halted _ hTle hhalt]
    exact heval

/-! ### Graph-isomorphism invariance for `HasPartialCycleCover` -/

private theorem hasPartialCycleCover_of_iso {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (f : G₁ ≃g G₂) {k ℓ : ℕ}
    (h : HasPartialCycleCover G₁ k ℓ) : HasPartialCycleCover G₂ k ℓ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨⟨hsub, hdeg⟩, hnum, hcard⟩ := mem_partialCycleCovers.mp hC
  let C' : Finset (Sym2 B) := C.image (Sym2.map f)
  have hmap_inj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  have hsub' : C' ⊆ G₂.edgeFinset := by
    intro ed hed
    obtain ⟨ed0, hed0, rfl⟩ := Finset.mem_image.mp hed
    induction ed0 using Sym2.ind with
    | _ u v =>
      exact SimpleGraph.mem_edgeFinset.mpr
        (f.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp (hsub hed0)))
  have hverts : edgeVerts C' = (edgeVerts C).image f := by
    ext y
    simp only [mem_edgeVerts, Finset.mem_image, C']
    constructor
    · rintro ⟨_, ⟨ed0, hed0, rfl⟩, hy⟩
      obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hy
      exact ⟨x, ⟨ed0, hed0, hx⟩, rfl⟩
    · rintro ⟨x, ⟨ed0, hed0, hx⟩, rfl⟩
      exact ⟨Sym2.map f ed0, ⟨ed0, hed0, rfl⟩, Sym2.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have hdeg_eq : ∀ x : A, edgeDeg C' (f x) = edgeDeg C x := by
    intro x
    rw [edgeDeg_eq_card_filter, edgeDeg_eq_card_filter]
    have hfilt :
        C'.filter (fun ed => f x ∈ ed) = (C.filter (fun ed => x ∈ ed)).image (Sym2.map f) := by
      ext ed
      simp only [Finset.mem_filter, Finset.mem_image, C']
      constructor
      · rintro ⟨⟨ed0, hed0, rfl⟩, hfx⟩
        refine ⟨ed0, ⟨hed0, ?_⟩, rfl⟩
        obtain ⟨z, hz, hfz⟩ := Sym2.mem_map.mp hfx
        exact f.injective hfz ▸ hz
      · rintro ⟨ed0, ⟨hed0, hx0⟩, rfl⟩
        exact ⟨⟨ed0, hed0, rfl⟩, Sym2.mem_map.mpr ⟨x, hx0, rfl⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ hmap_inj]
  have hdeg' : ∀ y : B, edgeDeg C' y = 0 ∨ edgeDeg C' y = 2 := by
    intro y
    have hy : y = f (f.symm y) := (f.apply_symm_apply y).symm
    rw [hy, hdeg_eq (f.symm y)]
    exact hdeg (f.symm y)
  have hcov' : IsPartialCycleCover G₂ C' := ⟨hsub', hdeg'⟩
  have hcard' : (edgeVerts C').card = ℓ := by
    rw [hverts, Finset.card_image_of_injective _ f.injective, hcard]
  have hnum' : partialCycleCoverNumCycles C' ≤ k := by
    let eV : edgeVerts C ≃ edgeVerts C' :=
      { toFun := fun x => ⟨f x.1, by rw [hverts]; exact Finset.mem_image_of_mem f x.2⟩
        invFun := fun y =>
          ⟨f.symm y.1, by
            have hy : y.1 ∈ (edgeVerts C).image f := hverts ▸ y.2
            obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hy
            simpa [← hfx] using hx⟩
        left_inv := fun x => Subtype.ext (f.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (f.apply_symm_apply y.1) }
    let isoCov : coverGraph C ≃g coverGraph C' :=
      { toEquiv := eV
        map_rel_iff' := by
          intro x y
          rw [coverGraph_adj, coverGraph_adj]
          have hne_iff : (eV x).1 ≠ (eV y).1 ↔ x.1 ≠ y.1 := by
            change f x.1 ≠ f y.1 ↔ x.1 ≠ y.1
            exact f.injective.ne_iff
          have hmem_iff : s((eV x).1, (eV y).1) ∈ C' ↔ s(x.1, y.1) ∈ C := by
            change s(f x.1, f y.1) ∈ C' ↔ s(x.1, y.1) ∈ C
            simp only [C', Finset.mem_image]
            constructor
            · rintro ⟨ed0, hed0, heq⟩
              have : Sym2.map f ed0 = Sym2.map f s(x.1, y.1) := heq
              exact hmap_inj this ▸ hed0
            · intro hmem
              exact ⟨s(x.1, y.1), hmem, rfl⟩
          exact and_congr hmem_iff hne_iff }
    have hcard_cc : Nat.card (coverGraph C').ConnectedComponent =
        Nat.card (coverGraph C).ConnectedComponent :=
      Nat.card_congr isoCov.symm.connectedComponentEquiv
    rw [partialCycleCoverNumCycles_eq, hcard_cc, ← partialCycleCoverNumCycles_eq]
    exact hnum
  exact ⟨C', mem_partialCycleCovers.mpr ⟨hcov', hnum', hcard'⟩⟩

/-- `HasPartialCycleCover` is invariant under graph isomorphism `G ≃g H`. -/
theorem hasPartialCycleCover_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k ℓ : ℕ) :
    HasPartialCycleCover G k ℓ ↔ HasPartialCycleCover H k ℓ :=
  ⟨hasPartialCycleCover_of_iso e, hasPartialCycleCover_of_iso e.symm⟩

end Papers.arxiv_2603_24492
