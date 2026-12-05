module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.PauliExp
public import Papers.arxiv_2603_09580.ZXFlow
public import Papers.arxiv_2603_09580.CliffordWebs

import Papers.arxiv_2603_09580.GraphState
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

/-!
# Circuit Interpretation via Pauli Exponentials (Theorem 5.3)

This module formalizes Theorem 5.3 (`thm:circuit-interp`) of Aleks Kissinger and John van de
Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams"*
(`arXiv:2603.09580`):

## Main definitions

- `ZXDiagram.withPhase`: modifying the phase of a single spider in a ZX-diagram.

## Main results

- `ZXDiagram.eval_eq_euler_withPhase`: matrix-level Euler decomposition of `D.eval` at a single
  spider in terms of its phase-`0` and phase-`π` modifications.
- `ZXDiagram.exists_consistent_ordering`: every `ZXFlow` admits a linear ordering of its
  non-Clifford spiders consistent with `≤`.
- `ZXDiagram.circuit_interpretation`: **Theorem 5.3 (`thm:circuit-interp`)** — any ZX-diagram `D`
  with a focused ZX-flow evaluates, up to a scalar (nonzero whenever `D.eval ≠ 0`), to a Clifford
  isometry `C` (with logical operators `± D.outputPauli (F.lZ i)` and `± D.outputPauli (F.lX i)`)
  followed by the ordered sequence of Pauli exponentials `P_k[α_k]` along any `≤`-consistent
  ordering of the non-Clifford spiders.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 5.
-/

public section

namespace Papers.arxiv_2603_09580

open Complex Finset Matrix
open InformationTheory.Coding
open scoped BigOperators Matrix

universe u

namespace ZXDiagram

variable {n m : ℕ}

/-- Replace the phase of a single spider `ν₀` in `D` with `φ`, keeping all nodes, wires,
adjacency, node types, inputs, outputs, and scalar unchanged. -/
abbrev withPhase (D : ZXDiagram.{u} n m) (ν₀ : D.Node) (φ : ℝ) (hsp : D.IsSpider ν₀) :
    ZXDiagram.{u} n m where
  Node := D.Node
  Wire := D.Wire
  fintypeNode := D.fintypeNode
  decEqNode := D.decEqNode
  fintypeWire := D.fintypeWire
  decEqWire := D.decEqWire
  adj := D.adj
  decAdj := D.decAdj
  nodeType := D.nodeType
  phase := Function.update D.phase ν₀ φ
  inputs := D.inputs
  outputs := D.outputs
  scalar := D.scalar
  phase_H ν hH := by
    have hne : ν ≠ ν₀ := fun h ↦
      D.not_isSpider_and_isHGate ν ⟨h ▸ hsp, (D.isHGate_iff ν).mpr hH⟩
    rw [Function.update_of_ne hne]; exact D.phase_H ν hH
  card_adj_H := D.card_adj_H
  wire_endpoints := D.wire_endpoints

/-- `withPhase` preserves `adjWires`. -/
private theorem withPhase_adjWires (D : ZXDiagram.{u} n m) (ν₀ : D.Node) (φ : ℝ)
    (hsp : D.IsSpider ν₀) (ν : D.Node) :
    (D.withPhase ν₀ φ hsp).adjWires ν = D.adjWires ν := by
  ext w; rw [(D.withPhase ν₀ φ hsp).mem_adjWires_iff, D.mem_adjWires_iff]

/-- `withPhase` preserves `outputPauli`. -/
private theorem withPhase_outputPauli (D : ZXDiagram.{u} n m) (ν₀ : D.Node) (φ : ℝ)
    (hsp : D.IsSpider ν₀) (w : PauliOp D.Wire) :
    (D.withPhase ν₀ φ hsp).outputPauli w = D.outputPauli w := by
  ext j
  · rw [outputPauli_phase, outputPauli_phase]
  · rw [outputPauli_xVec, outputPauli_xVec]
  · rw [outputPauli_zVec, outputPauli_zVec]

/-- `withPhase` preserves `localAmp` at every node `ν ≠ ν₀`. -/
private theorem withPhase_localAmp_of_ne (D : ZXDiagram.{u} n m) (ν₀ : D.Node) (φ : ℝ)
    (hsp : D.IsSpider ν₀) {ν : D.Node} (hne : ν ≠ ν₀) (c : D.Wire → ZMod 2) :
    (D.withPhase ν₀ φ hsp).localAmp ν c = D.localAmp ν c := by
  have hph : (D.withPhase ν₀ φ hsp).phase ν = D.phase ν := Function.update_of_ne hne _ _
  have hadj : (D.withPhase ν₀ φ hsp).adjWires ν = D.adjWires ν :=
    D.withPhase_adjWires ν₀ φ hsp ν
  cases hnt : D.nodeType ν with
  | Z =>
    rw [(D.withPhase ν₀ φ hsp).localAmp_Z hnt, D.localAmp_Z hnt, hph, hadj]
  | X =>
    rw [(D.withPhase ν₀ φ hsp).localAmp_X hnt, D.localAmp_X hnt, hph, hadj]
  | H =>
    have hh : D.IsHGate ν := (D.isHGate_iff ν).mpr hnt
    obtain ⟨w₁, w₂, hwne, hpair⟩ := D.exists_pair_adj_H hh
    rw [(D.withPhase ν₀ φ hsp).localAmp_H_pair hnt hwne (hadj.trans hpair),
      D.localAmp_H_pair hnt hwne hpair]

/-- Local Euler decomposition of a spider's amplitude in terms of its phase-`0` and phase-`π`
versions. -/
private theorem localAmp_eq_euler_withPhase (D : ZXDiagram.{u} n m) (ν₀ : D.Node)
    (hsp : D.IsSpider ν₀) (c : D.Wire → ZMod 2) :
    D.localAmp ν₀ c =
      Complex.exp (Complex.I * ((D.phase ν₀ / 2 : ℝ) : ℂ)) *
        (Complex.cos ((D.phase ν₀ / 2 : ℝ) : ℂ) * (D.withPhase ν₀ 0 hsp).localAmp ν₀ c -
          Complex.I * Complex.sin ((D.phase ν₀ / 2 : ℝ) : ℂ) *
            (D.withPhase ν₀ Real.pi hsp).localAmp ν₀ c) := by
  let α : ℝ := D.phase ν₀
  let z : ℂ := ((α / 2 : ℝ) : ℂ)
  have hph0 : (D.withPhase ν₀ 0 hsp).phase ν₀ = 0 := Function.update_self _ _ _
  have hphPi : (D.withPhase ν₀ Real.pi hsp).phase ν₀ = Real.pi := Function.update_self _ _ _
  have hadj0 : (D.withPhase ν₀ 0 hsp).adjWires ν₀ = D.adjWires ν₀ :=
    D.withPhase_adjWires ν₀ 0 hsp ν₀
  have hadjPi : (D.withPhase ν₀ Real.pi hsp).adjWires ν₀ = D.adjWires ν₀ :=
    D.withPhase_adjWires ν₀ Real.pi hsp ν₀
  have hexpPi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have h1 : Complex.exp (Complex.I * z) * (Complex.cos z - Complex.I * Complex.sin z) = 1 := by
    have hneg : Complex.cos z - Complex.I * Complex.sin z = Complex.exp (-(Complex.I * z)) := by
      have : -(Complex.I * z) = (-z) * Complex.I := by ring
      rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [hneg, ← Complex.exp_add]; simp
  have h2 : Complex.exp (Complex.I * z) * (Complex.cos z + Complex.I * Complex.sin z) =
      Complex.exp (Complex.I * (α : ℂ)) := by
    have hpos : Complex.cos z + Complex.I * Complex.sin z = Complex.exp (Complex.I * z) := by
      rw [mul_comm Complex.I z, Complex.exp_mul_I]; ring
    rw [hpos, ← Complex.exp_add]
    congr 1; dsimp only [z]; push_cast; ring
  rcases (D.isSpider_iff ν₀).mp hsp with hZ | hX
  · rw [D.localAmp_Z hZ, (D.withPhase ν₀ 0 hsp).localAmp_Z hZ,
      (D.withPhase ν₀ Real.pi hsp).localAmp_Z hZ, hph0, hphPi, hadj0, hadjPi,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hexpPi]
    change (if ∀ w ∈ D.adjWires ν₀, c w = 0 then (1 : ℂ) else 0) +
        Complex.exp (Complex.I * (α : ℂ)) *
          (if ∀ w ∈ D.adjWires ν₀, c w = 1 then (1 : ℂ) else 0) = _
    calc
      (if ∀ w ∈ D.adjWires ν₀, c w = 0 then (1 : ℂ) else 0) +
          Complex.exp (Complex.I * (α : ℂ)) *
            (if ∀ w ∈ D.adjWires ν₀, c w = 1 then (1 : ℂ) else 0)
        = (Complex.exp (Complex.I * z) * (Complex.cos z - Complex.I * Complex.sin z)) *
            (if ∀ w ∈ D.adjWires ν₀, c w = 0 then (1 : ℂ) else 0) +
          (Complex.exp (Complex.I * z) * (Complex.cos z + Complex.I * Complex.sin z)) *
            (if ∀ w ∈ D.adjWires ν₀, c w = 1 then (1 : ℂ) else 0) := by rw [h1, h2, one_mul]
      _ = _ := by dsimp only [z, α]; ring
  · rw [D.localAmp_X hX, (D.withPhase ν₀ 0 hsp).localAmp_X hX,
      (D.withPhase ν₀ Real.pi hsp).localAmp_X hX, hph0, hphPi, hadj0, hadjPi,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hexpPi]
    change ((Real.sqrt 2 : ℂ)⁻¹) ^ (D.adjWires ν₀).card *
        (1 + Complex.exp (Complex.I * (α : ℂ)) * (-1 : ℂ) ^ (∑ w ∈ D.adjWires ν₀, c w).val) = _
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) ^ (D.adjWires ν₀).card *
          (1 + Complex.exp (Complex.I * (α : ℂ)) * (-1 : ℂ) ^ (∑ w ∈ D.adjWires ν₀, c w).val)
        = ((Real.sqrt 2 : ℂ)⁻¹) ^ (D.adjWires ν₀).card *
            ((Complex.exp (Complex.I * z) * (Complex.cos z - Complex.I * Complex.sin z)) +
             (Complex.exp (Complex.I * z) * (Complex.cos z + Complex.I * Complex.sin z)) *
               (-1 : ℂ) ^ (∑ w ∈ D.adjWires ν₀, c w).val) := by rw [h1, h2]
      _ = _ := by dsimp only [z, α]; ring

/-- Matrix-level Euler decomposition of `D.eval` at a spider `ν₀`. -/
theorem eval_eq_euler_withPhase (D : ZXDiagram.{u} n m) (ν₀ : D.Node) (hsp : D.IsSpider ν₀) :
    D.eval =
      Complex.exp (Complex.I * ((D.phase ν₀ / 2 : ℝ) : ℂ)) •
        (Complex.cos ((D.phase ν₀ / 2 : ℝ) : ℂ) • (D.withPhase ν₀ 0 hsp).eval -
          (Complex.I * Complex.sin ((D.phase ν₀ / 2 : ℝ) : ℂ)) •
            (D.withPhase ν₀ Real.pi hsp).eval) := by
  ext y x
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, eval_apply]
  change D.scalar * ∑ c : D.Wire → ZMod 2,
      (if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
        ∏ ν : D.Node, D.localAmp ν c else 0) =
    Complex.exp (Complex.I * ((D.phase ν₀ / 2 : ℝ) : ℂ)) *
      (Complex.cos ((D.phase ν₀ / 2 : ℝ) : ℂ) * (D.scalar * ∑ c : D.Wire → ZMod 2,
        (if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
          ∏ ν : D.Node, (D.withPhase ν₀ 0 hsp).localAmp ν c else 0)) -
      Complex.I * Complex.sin ((D.phase ν₀ / 2 : ℝ) : ℂ) * (D.scalar * ∑ c : D.Wire → ZMod 2,
        (if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
          ∏ ν : D.Node, (D.withPhase ν₀ Real.pi hsp).localAmp ν c else 0)))
  have hRHS :
      Complex.cos ((D.phase ν₀ / 2 : ℝ) : ℂ) * (D.scalar * ∑ c : D.Wire → ZMod 2,
        (if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
          ∏ ν : D.Node, (D.withPhase ν₀ 0 hsp).localAmp ν c else 0)) -
      Complex.I * Complex.sin ((D.phase ν₀ / 2 : ℝ) : ℂ) * (D.scalar * ∑ c : D.Wire → ZMod 2,
        (if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
          ∏ ν : D.Node, (D.withPhase ν₀ Real.pi hsp).localAmp ν c else 0)) =
      D.scalar * ∑ c : D.Wire → ZMod 2,
        (Complex.cos ((D.phase ν₀ / 2 : ℝ) : ℂ) *
          (if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
            ∏ ν : D.Node, (D.withPhase ν₀ 0 hsp).localAmp ν c else 0) -
        Complex.I * Complex.sin ((D.phase ν₀ / 2 : ℝ) : ℂ) *
          (if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
            ∏ ν : D.Node, (D.withPhase ν₀ Real.pi hsp).localAmp ν c else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [hRHS, ← mul_assoc, mul_comm (Complex.exp _) D.scalar, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with hIO
  · rw [← Finset.mul_prod_erase Finset.univ (fun ν ↦ D.localAmp ν c) (Finset.mem_univ ν₀),
      ← Finset.mul_prod_erase Finset.univ (fun ν ↦ (D.withPhase ν₀ 0 hsp).localAmp ν c)
        (Finset.mem_univ ν₀),
      ← Finset.mul_prod_erase Finset.univ (fun ν ↦ (D.withPhase ν₀ Real.pi hsp).localAmp ν c)
        (Finset.mem_univ ν₀)]
    have hrest0 : (∏ ν ∈ Finset.univ.erase ν₀, (D.withPhase ν₀ 0 hsp).localAmp ν c) =
        ∏ ν ∈ Finset.univ.erase ν₀, D.localAmp ν c :=
      Finset.prod_congr rfl fun ν hν ↦
        D.withPhase_localAmp_of_ne ν₀ 0 hsp (Finset.mem_erase.mp hν).1 c
    have hrestPi : (∏ ν ∈ Finset.univ.erase ν₀, (D.withPhase ν₀ Real.pi hsp).localAmp ν c) =
        ∏ ν ∈ Finset.univ.erase ν₀, D.localAmp ν c :=
      Finset.prod_congr rfl fun ν hν ↦
        D.withPhase_localAmp_of_ne ν₀ Real.pi hsp (Finset.mem_erase.mp hν).1 c
    rw [hrest0, hrestPi, D.localAmp_eq_euler_withPhase ν₀ hsp c]
    ring
  · ring

/-- Pushing a phase-`π` spider flip along a maximal focused flow semiweb `w` (no input support,
`π`-defect at non-Clifford `ν₀`, and defect-free at all `ν ≠ ν₀`) multiplies `(D.withPhase ν₀ 0)`
on the left by `± (D.outputPauli w).toMatrix`. -/
private theorem withPhase_pi_eval_eq_outputPauli_mul_zero (D : ZXDiagram.{u} n m)
    (ν₀ : D.Node) (hnc : D.IsNonCliffordSpider ν₀) {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) (hnoI : D.noInputSupport w)
    (hpi : D.HasPiDefect w ν₀) (hother : ∀ ν : D.Node, ν ≠ ν₀ → ¬ D.HasDefect w ν) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (D.withPhase ν₀ Real.pi ((D.isNonCliffordSpider_iff ν₀).mp hnc).1).eval =
        s • ((D.outputPauli w).toMatrix *
          (D.withPhase ν₀ 0 ((D.isNonCliffordSpider_iff ν₀).mp hnc).1).eval) := by
  classical
  have hsp : D.IsSpider ν₀ := ((D.isNonCliffordSpider_iff ν₀).mp hnc).1
  have hnotCl : ¬ IsCliffordPhase (D.phase ν₀) := ((D.isNonCliffordSpider_iff ν₀).mp hnc).2
  let D0 := D.withPhase ν₀ 0 hsp
  let Dpi := D.withPhase ν₀ Real.pi hsp
  have hpiC := (D.hasPiDefect_iff_of_semiweb hsw hsp).mp hpi
  have hnoOpp : ∀ e ∈ D.adjWires ν₀, ¬ D.hasOppSupport ν₀ w e :=
    hpiC.2.2.resolve_left hnotCl
  have hnotEv : ¬ Even ((D.adjWires ν₀).filter (D.hasSameSupport ν₀ w)).card := by
    intro hev
    apply hpiC.2.1
    rw [D.condParityAt_iff]
    exact ⟨fun _ ↦ ⟨fun _ ↦ hnoOpp, fun _ ↦ hev⟩, fun _ ↦ hev⟩
  -- At ν₀, `w_ν₀ |ν₀(0)⟩ = |ν₀(π)⟩` (with coefficient +1)
  have hnode0 : ∀ c : D.Wire → ZMod 2,
      Dpi.localAmp ν₀ c =
        Complex.I ^ (D.restrictToNode ν₀ w).phase.val *
          (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν₀, w.zVec e * (c e + w.xVec e)).val *
          D0.localAmp ν₀ (c + w.xVec) := by
    intro c
    have hadj0 : D0.adjWires ν₀ = D.adjWires ν₀ := D.withPhase_adjWires ν₀ 0 hsp ν₀
    have hnoOpp0 : ∀ e ∈ D0.adjWires ν₀, ¬ D0.hasOppSupport ν₀ w e := fun e he ↦ by
      rw [hadj0] at he
      rcases (D.isSpider_iff ν₀).mp hsp with hZ | hX
      · rw [D0.hasOppSupport_Z hZ]; exact fun hx ↦ hnoOpp e he ((D.hasOppSupport_Z hZ w e).mpr hx)
      · rw [D0.hasOppSupport_X hX]; exact fun hz ↦ hnoOpp e he ((D.hasOppSupport_X hX w e).mpr hz)
    have hnotEv0 : ¬ Even ((D0.adjWires ν₀).filter (D0.hasSameSupport ν₀ w)).card := by
      have hf : (D0.adjWires ν₀).filter (D0.hasSameSupport ν₀ w) =
          (D.adjWires ν₀).filter (D.hasSameSupport ν₀ w) := by
        ext e
        simp only [Finset.mem_filter, hadj0]
        rcases (D.isSpider_iff ν₀).mp hsp with hZ | hX
        · simp only [D0.hasSameSupport_Z hZ, D.hasSameSupport_Z hZ]
        · simp only [D0.hasSameSupport_X hX, D.hasSameSupport_X hX]
      rwa [hf]
    have hmul : (D0.restrictToNode ν₀ w).toMatrix *ᵥ D0.localState ν₀ =
        D0.twistedLocalState ν₀ Real.pi := by
      rcases (D.isSpider_iff ν₀).mp hsp with hZ | hX
      · rw [D0.mulVec_localState_Z_of_noOpp hZ hnoOpp0,
          ite_eq_right_iff.mpr fun h ↦ (hnotEv0 h).elim]
      · rw [D0.mulVec_localState_X_of_noOpp hX hnoOpp0,
          ite_eq_right_iff.mpr fun h ↦ (hnotEv0 h).elim]
    have htw_eq : D0.twistedLocalState ν₀ Real.pi (fun e ↦ c e.1) = Dpi.localAmp ν₀ c := by
      have hph0 : D0.phase ν₀ = 0 := Function.update_self _ _ _
      have hphPi : Dpi.phase ν₀ = Real.pi := Function.update_self _ _ _
      have hadjPi : Dpi.adjWires ν₀ = D.adjWires ν₀ := D.withPhase_adjWires ν₀ Real.pi hsp ν₀
      rcases (D.isSpider_iff ν₀).mp hsp with hZ | hX
      · rw [D0.twistedLocalState_Z hZ, Dpi.localAmp_Z hZ, hph0, zero_add, hphPi]
        have hiff0 : (∀ e : {w : D0.Wire // w ∈ D0.adjWires ν₀}, c e.1 = 0) ↔
            ∀ e ∈ Dpi.adjWires ν₀, c e = 0 := by
          simp only [Subtype.forall, hadj0, hadjPi]
          rfl
        have hiff1 : (∀ e : {w : D0.Wire // w ∈ D0.adjWires ν₀}, c e.1 = 1) ↔
            ∀ e ∈ Dpi.adjWires ν₀, c e = 1 := by
          simp only [Subtype.forall, hadj0, hadjPi]
          rfl
        simp only [hiff0, hiff1]
      · rw [D0.twistedLocalState_X hX, Dpi.localAmp_X hX, hph0, zero_add, hphPi]
        have hsum : (∑ e : {w : D0.Wire // w ∈ D0.adjWires ν₀}, c e.1) =
            ∑ e ∈ Dpi.adjWires ν₀, c e := by
          rw [Finset.sum_coe_sort (D0.adjWires ν₀) c, hadj0, hadjPi]
        rw [hsum, hadj0, hadjPi]
    have h := congrFun hmul (fun e ↦ c e.1)
    rw [pauliOp_toMatrix_mulVec, htw_eq] at h
    have hsum : (∑ q : {e : D0.Wire // e ∈ D0.adjWires ν₀},
        (D0.restrictToNode ν₀ w).zVec q * (c q.1 + (D0.restrictToNode ν₀ w).xVec q)) =
        ∑ e ∈ D.adjWires ν₀, w.zVec e * (c e + w.xVec e) := by
      have h1 : (∑ q : {e : D0.Wire // e ∈ D0.adjWires ν₀},
          (D0.restrictToNode ν₀ w).zVec q * (c q.1 + (D0.restrictToNode ν₀ w).xVec q)) =
          ∑ e ∈ D0.adjWires ν₀, w.zVec e * (c e + w.xVec e) := by
        simpa [restrictToNode_zVec, restrictToNode_xVec] using
          Finset.sum_coe_sort (D0.adjWires ν₀) (fun e ↦ w.zVec e * (c e + w.xVec e))
      rw [h1, hadj0]
    have hph_r : (D0.restrictToNode ν₀ w).phase = (D.restrictToNode ν₀ w).phase := by
      rw [restrictToNode_phase, restrictToNode_phase]
      calc
        (∑ e : {e : D0.Wire // e ∈ D0.adjWires ν₀}, ((w.xVec e.1 * w.zVec e.1).val : ZMod 4))
          = ∑ e ∈ D0.adjWires ν₀, ((w.xVec e * w.zVec e).val : ZMod 4) :=
            Finset.sum_coe_sort (D0.adjWires ν₀) (fun e ↦ ((w.xVec e * w.zVec e).val : ZMod 4))
        _ = ∑ e ∈ D.adjWires ν₀, ((w.xVec e * w.zVec e).val : ZMod 4) := by rw [hadj0]
        _ = ∑ e : {e : D.Wire // e ∈ D.adjWires ν₀}, ((w.xVec e.1 * w.zVec e.1).val : ZMod 4) :=
            (Finset.sum_coe_sort (D.adjWires ν₀)
              (fun e ↦ ((w.xVec e * w.zVec e).val : ZMod 4))).symm
    have hamp2 : D0.localAmp ν₀ (c + w.xVec) =
        D0.localState ν₀ ((fun e ↦ c e.1) + (D0.restrictToNode ν₀ w).xVec) := by
      rw [D0.localAmp_eq_localState]; congr 1; funext e; simp [restrictToNode_xVec]
    rw [hsum, hph_r, ← hamp2] at h
    exact h.symm
  -- At every `ν ≠ ν₀`, `ν` is an eigenstate of `w_ν` with eigenvalue `σ₀ ν ∈ {±1}`; set `σ ν₀ = 1`
  have hσ_ex : ∀ ν : D.Node, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (ν ≠ ν₀ → (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν = s • D.localState ν) := by
    intro ν
    by_cases hEq : ν = ν₀
    · exact ⟨1, .inl rfl, fun hne ↦ (hne hEq).elim⟩
    · have heig : D.IsNodeEigenstate ν w :=
        not_not.mp fun hne' ↦ hother ν hEq ((D.hasDefect_iff w ν).mpr hne')
      obtain ⟨s, hs, heq⟩ := (D.isNodeEigenstate_iff ν w).mp heig
      exact ⟨s, hs, fun _ ↦ heq⟩
  choose σ₀ hσ₀_sign hσ₀_eq using hσ_ex
  let σ : D.Node → ℂ := fun ν ↦ if ν = ν₀ then 1 else σ₀ ν
  have hσ_sign : ∀ ν : D.Node, σ ν = 1 ∨ σ ν = -1 := fun ν ↦ by
    dsimp only [σ]; split_ifs
    · exact .inl rfl
    · exact hσ₀_sign ν
  let kNeg : ℕ := (Finset.univ.filter fun ν : D.Node ↦ σ ν = -1).card
  let kY : ℕ := (Finset.univ.filter fun e : D.Wire ↦
    w.xVec e = 1 ∧ w.zVec e = 1 ∧ e ∉ D.outputSet).card
  have hprodσ : (∏ ν : D.Node, σ ν) = (-1 : ℂ) ^ kNeg := by
    have hval : ∀ ν : D.Node, σ ν = if σ ν = -1 then -1 else 1 := fun ν ↦ by
      rcases hσ_sign ν with h1 | h1
      · rw [h1]; norm_num
      · simp [h1]
    calc
      (∏ ν : D.Node, σ ν) = ∏ ν : D.Node, if σ ν = -1 then (-1 : ℂ) else 1 :=
        Finset.prod_congr rfl fun ν _ ↦ hval ν
      _ = ∏ _ν ∈ Finset.univ.filter (fun ν : D.Node ↦ σ ν = -1), (-1 : ℂ) :=
        (Finset.prod_filter _ _).symm
      _ = (-1 : ℂ) ^ kNeg := Finset.prod_const _
  let Q := D.outputPauli w
  let P := D.inputPauli w
  have hP1 : P = 1 := by
    ext i
    · rw [inputPauli_phase, PauliOp.phase_one]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hk := (D.noInputSupport_iff w).mp hnoI k
        rw [PauliOp.symplecticVec_apply] at hk
        have hxk : w.xVec (D.inputs k) = 0 := congrArg Prod.fst hk
        rw [hxk]; simp
    · rw [inputPauli_xVec, PauliOp.xVec_one, Pi.zero_apply]
      have hi := (D.noInputSupport_iff w).mp hnoI i
      rw [PauliOp.symplecticVec_apply] at hi
      exact congrArg Prod.fst hi
    · rw [inputPauli_zVec, PauliOp.zVec_one, Pi.zero_apply]
      have hi := (D.noInputSupport_iff w).mp hnoI i
      rw [PauliOp.symplecticVec_apply] at hi
      exact congrArg Prod.snd hi
  have hmain : Dpi.eval = ((-1 : ℂ) ^ (kNeg + kY)) • (Q.toMatrix * D0.eval) := by
    have hmulP : Q.toMatrix * D0.eval = Q.toMatrix * D0.eval * P.toMatrix := by
      rw [hP1, PauliOp.toMatrix_one, Matrix.mul_one]
    rw [hmulP]
    ext y x
    rw [Matrix.smul_apply, smul_eq_mul, Dpi.eval_apply]
    have hQx : (Q.toMatrix * D0.eval * P.toMatrix) y x =
        (Complex.I ^ Q.phase.val *
            (-1 : ℂ) ^ (∑ j : Fin m, Q.zVec j * (y j + Q.xVec j)).val) *
          (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ i : Fin n, P.zVec i * x i).val) *
          D0.eval (y + Q.xVec) (x + P.xVec) := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single (x + P.xVec)]
      · rw [PauliOp.toMatrix_apply, ite_eq_left rfl, prod_neg_one_pow_zmod2]
        rw [Matrix.mul_apply, Fintype.sum_eq_single (y + Q.xVec)]
        · have hy : y = y + Q.xVec + Q.xVec := by
            funext j; simp [add_assoc, zmod2_add_self]
          rw [PauliOp.toMatrix_apply, ite_eq_left hy, prod_neg_one_pow_zmod2]
          have hsumQ : (∑ j : Fin m, Q.zVec j * (y + Q.xVec) j) =
              ∑ j : Fin m, Q.zVec j * (y j + Q.xVec j) :=
            Finset.sum_congr rfl fun _ _ ↦ rfl
          rw [hsumQ]; ring
        · intro y' hne
          have hy : y ≠ y' + Q.xVec := fun h ↦ hne (by
            funext j; have hj := congrFun h j; simp only [Pi.add_apply] at hj
            calc y' j = (y' j + Q.xVec j) + Q.xVec j := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = y j + Q.xVec j := by rw [← hj])
          simp [PauliOp.toMatrix_apply, hy]
      · intro x' hne
        have hx : x' ≠ x + P.xVec := hne
        simp [PauliOp.toMatrix_apply, hx]
    rw [hQx, D0.eval_apply]
    have hshift :
        (∑ c : D.Wire → ZMod 2,
          if (∀ i, c (D.inputs i) = (x + P.xVec) i) ∧
              (∀ j, c (D.outputs j) = (y + Q.xVec) j) then
            ∏ ν : D.Node, D0.localAmp ν c else 0) =
        ∑ c : D.Wire → ZMod 2,
          if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
            ∏ ν : D.Node, D0.localAmp ν (c + w.xVec) else 0 := by
      refine (Fintype.sum_equiv (Equiv.addRight w.xVec) _ _ fun c ↦ ?_).symm
      have hcond : ((∀ i, (c + w.xVec) (D.inputs i) = (x + P.xVec) i) ∧
          (∀ j, (c + w.xVec) (D.outputs j) = (y + Q.xVec) j)) ↔
          ((∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j)) := by
        constructor
        · rintro ⟨hI, hO⟩
          refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · have hi := hI i
            simp only [Pi.add_apply, P, inputPauli_xVec] at hi
            exact add_right_cancel hi
          · have hj := hO j
            simp only [Pi.add_apply, Q, outputPauli_xVec] at hj
            exact add_right_cancel hj
        · rintro ⟨hI, hO⟩
          exact ⟨fun i ↦ by simp [P, hI i], fun j ↦ by simp [Q, hO j]⟩
      exact ite_congr (propext hcond.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
    change D.scalar * ∑ c : D.Wire → ZMod 2,
        (if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
          ∏ ν : D.Node, Dpi.localAmp ν c else 0) =
      (-1 : ℂ) ^ (kNeg + kY) *
        ((Complex.I ^ Q.phase.val *
            (-1 : ℂ) ^ (∑ j : Fin m, Q.zVec j * (y j + Q.xVec j)).val) *
          (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ i : Fin n, P.zVec i * x i).val) *
          (D.scalar * ∑ c : D.Wire → ZMod 2,
            if (∀ i, c (D.inputs i) = (x + P.xVec) i) ∧
                (∀ j, c (D.outputs j) = (y + Q.xVec) j) then
              ∏ ν : D.Node, D0.localAmp ν c else 0))
    rw [hshift]
    let Cfac : ℂ := (-1 : ℂ) ^ (kNeg + kY) *
      ((Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (∑ j : Fin m, Q.zVec j * (y j + Q.xVec j)).val) *
        (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ i : Fin n, P.zVec i * x i).val))
    have hrhs : (-1 : ℂ) ^ (kNeg + kY) *
        ((Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (∑ j : Fin m, Q.zVec j * (y j + Q.xVec j)).val) *
          (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ i : Fin n, P.zVec i * x i).val) *
          (D.scalar * ∑ c : D.Wire → ZMod 2,
            if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
              ∏ ν : D.Node, D0.localAmp ν (c + w.xVec) else 0)) =
        D.scalar * ∑ c : D.Wire → ZMod 2, Cfac *
          (if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
            ∏ ν : D.Node, D0.localAmp ν (c + w.xVec) else 0) := by
      rw [← Finset.mul_sum]; simp only [Cfac]; ring
    rw [hrhs]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs with hIO
    · rcases hIO with ⟨hI, hO⟩
      have hnode : ∀ ν : D.Node,
          σ ν * Dpi.localAmp ν c =
            Complex.I ^ (D.restrictToNode ν w).phase.val *
              (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val *
              D0.localAmp ν (c + w.xVec) := fun ν ↦ by
        by_cases hEq : ν = ν₀
        · subst hEq
          have hσ1 : σ ν = 1 := by simp [σ]
          rw [hσ1, one_mul]
          exact hnode0 c
        · have hσv : σ ν = σ₀ ν := by simp [σ, hEq]
          rw [hσv, D.withPhase_localAmp_of_ne ν₀ Real.pi hsp hEq c,
            D.withPhase_localAmp_of_ne ν₀ 0 hsp hEq (c + w.xVec)]
          have h := congrFun (hσ₀_eq ν hEq) (fun e ↦ c e.1)
          rw [pauliOp_toMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at h
          have hsum : (∑ q : {e : D.Wire // e ∈ D.adjWires ν},
              (D.restrictToNode ν w).zVec q * (c q.1 + (D.restrictToNode ν w).xVec q)) =
              ∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e) := by
            simpa [restrictToNode_zVec, restrictToNode_xVec] using
              Finset.sum_attach (D.adjWires ν) (fun e ↦ w.zVec e * (c e + w.xVec e))
          have hamp1 : D.localAmp ν c = D.localState ν (fun e ↦ c e.1) :=
            D.localAmp_eq_localState ν c
          have hamp2 : D.localAmp ν (c + w.xVec) =
              D.localState ν ((fun e ↦ c e.1) + (D.restrictToNode ν w).xVec) := by
            rw [D.localAmp_eq_localState]; congr 1; funext e; simp [restrictToNode_xVec]
          rw [hsum, ← hamp1, ← hamp2] at h
          exact h.symm
      have hprod_all :
          (∏ ν : D.Node, σ ν) * (∏ ν : D.Node, Dpi.localAmp ν c) =
            (∏ ν : D.Node, Complex.I ^ (D.restrictToNode ν w).phase.val) *
            (∏ ν : D.Node, (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val) *
            (∏ ν : D.Node, D0.localAmp ν (c + w.xVec)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun ν _ ↦ hnode ν
      have hZ_phase_wire :
          (∏ ν : D.Node, Complex.I ^ (D.restrictToNode ν w).phase.val) *
            (∏ ν : D.Node, (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val) =
          (-1 : ℂ) ^ kY *
            ((Complex.I ^ Q.phase.val *
                (-1 : ℂ) ^ (∑ j : Fin m, Q.zVec j * (y j + Q.xVec j)).val) *
              (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ i : Fin n, P.zVec i * x i).val)) := by
        have hnodeI : (∏ ν : D.Node, Complex.I ^ (D.restrictToNode ν w).phase.val) =
            ∏ e : D.Wire, (Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val) ^
              (D.adjNodes e).card := by
          have h1 : ∀ ν : D.Node, Complex.I ^ (D.restrictToNode ν w).phase.val =
              ∏ e ∈ D.adjWires ν, Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val := fun ν ↦ by
            rw [restrictToNode_phase, ← prod_I_pow_zmod4]
            exact Finset.prod_attach (D.adjWires ν)
              (fun e ↦ Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val)
          simp_rw [h1]
          have hswap : (∏ ν : D.Node, ∏ e ∈ D.adjWires ν,
              Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val) =
              ∏ e : D.Wire, ∏ _ν ∈ D.adjNodes e,
                Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val := by
            trans ∏ ν : D.Node, ∏ e : D.Wire,
                if D.adj ν e then Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val else 1
            · refine Finset.prod_congr rfl fun ν _ ↦ ?_
              rw [← Finset.prod_filter]; congr 1; ext e; simp
            · rw [Finset.prod_comm]
              refine Finset.prod_congr rfl fun e _ ↦ ?_
              rw [← Finset.prod_filter]; congr 1; ext ν; simp
          rw [hswap]
          exact Finset.prod_congr rfl fun e _ ↦ Finset.prod_const _
        have hnodeZ :
            (∏ ν : D.Node, (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val) =
            ∏ e : D.Wire, ((-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val) ^ (D.adjNodes e).card := by
          have h1 : ∀ ν : D.Node,
              (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val =
              ∏ e ∈ D.adjWires ν, (-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val := fun ν ↦
            (prod_neg_one_pow_zmod2 _ _).symm
          simp_rw [h1]
          have hswap : (∏ ν : D.Node, ∏ e ∈ D.adjWires ν,
              (-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val) =
              ∏ e : D.Wire, ∏ _ν ∈ D.adjNodes e,
                (-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val := by
            trans ∏ ν : D.Node, ∏ e : D.Wire,
                if D.adj ν e then (-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val else 1
            · refine Finset.prod_congr rfl fun ν _ ↦ ?_
              rw [← Finset.prod_filter]; congr 1; ext e; simp
            · rw [Finset.prod_comm]
              refine Finset.prod_congr rfl fun e _ ↦ ?_
              rw [← Finset.prod_filter]; congr 1; ext ν; simp
          rw [hswap]
          exact Finset.prod_congr rfl fun e _ ↦ Finset.prod_const _
        have hQI : Complex.I ^ Q.phase.val =
            ∏ e : D.Wire, if e ∈ D.outputSet then
              Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val else 1 := by
          rw [outputPauli_phase, ← prod_I_pow_zmod4, ← Finset.prod_filter]
          have hf : Finset.univ.filter (fun e ↦ e ∈ D.outputSet) = Finset.univ.map D.outputs := by
            ext e; simp [mem_outputSet_iff]
          rw [hf, Finset.prod_map]
        have hPI : Complex.I ^ P.phase.val =
            ∏ e : D.Wire, if e ∈ D.inputSet then
              Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val else 1 := by
          rw [inputPauli_phase, ← prod_I_pow_zmod4, ← Finset.prod_filter]
          have hf : Finset.univ.filter (fun e ↦ e ∈ D.inputSet) = Finset.univ.map D.inputs := by
            ext e; simp [mem_inputSet_iff]
          rw [hf, Finset.prod_map]
        have hQZ : (-1 : ℂ) ^ (∑ j : Fin m, Q.zVec j * (y j + Q.xVec j)).val =
            ∏ e : D.Wire, if e ∈ D.outputSet then
              (-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val else 1 := by
          rw [← prod_neg_one_pow_zmod2, ← Finset.prod_filter]
          have hf : Finset.univ.filter (fun e ↦ e ∈ D.outputSet) = Finset.univ.map D.outputs := by
            ext e; simp [mem_outputSet_iff]
          rw [hf, Finset.prod_map]
          exact Finset.prod_congr rfl fun j _ ↦ by
            simp [Q, outputPauli_zVec, outputPauli_xVec, hO j]
        have hPZ : (-1 : ℂ) ^ (∑ i : Fin n, P.zVec i * x i).val =
            ∏ e : D.Wire, if e ∈ D.inputSet then
              (-1 : ℂ) ^ (w.zVec e * c e).val else 1 := by
          rw [← prod_neg_one_pow_zmod2, ← Finset.prod_filter]
          have hf : Finset.univ.filter (fun e ↦ e ∈ D.inputSet) = Finset.univ.map D.inputs := by
            ext e; simp [mem_inputSet_iff]
          rw [hf, Finset.prod_map]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [P, inputPauli_zVec, hI i]
        have hkY_prod : (-1 : ℂ) ^ kY =
            ∏ e : D.Wire,
              if w.xVec e = 1 ∧ w.zVec e = 1 ∧ e ∉ D.outputSet then (-1 : ℂ) else 1 := by
          rw [← Finset.prod_filter, Finset.prod_const]
        rw [hnodeI, hnodeZ, hQI, hPI, hQZ, hPZ, hkY_prod]
        simp only [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        have hI_iff : e ∈ Set.range D.inputs ↔ e ∈ D.inputSet := by simp [mem_inputSet_iff]
        have hO_iff : e ∈ Set.range D.outputs ↔ e ∈ D.outputSet := by simp [mem_outputSet_iff]
        have hend : (D.adjNodes e).card + (if e ∈ D.inputSet then 1 else 0) +
            (if e ∈ D.outputSet then 1 else 0) = 2 := by
          have h1 : (D.adjNodes e).card = (Finset.univ.filter fun ν : D.Node ↦ D.adj ν e).card := by
            congr 1; ext ν; simp
          have h2 : (if e ∈ D.inputSet then (1 : ℕ) else 0) =
              if e ∈ Set.range D.inputs then 1 else 0 :=
            ite_congr (propext hI_iff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
          have h3 : (if e ∈ D.outputSet then (1 : ℕ) else 0) =
              if e ∈ Set.range D.outputs then 1 else 0 :=
            ite_congr (propext hO_iff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
          rw [h1, h2, h3]; exact D.wire_endpoints e
        have h14 : ((1 : ZMod 4)).val = 1 := rfl
        have h22 : ((2 : ZMod 2)).val = 0 := rfl
        by_cases heI : e ∈ D.inputSet <;> by_cases heO : e ∈ D.outputSet
        · have hdeg : (D.adjNodes e).card = 0 := by
            simp only [heI, heO, ↓reduceIte] at hend; omega
          simp only [heI, heO, hdeg, ↓reduceIte, pow_zero, one_mul, not_true_eq_false, and_false]
          rcases zmod2_cases (w.xVec e) with hx | hx <;>
            rcases zmod2_cases (w.zVec e) with hz | hz <;>
            rcases zmod2_cases (c e) with hc | hc <;>
            rw [hx, hz, hc] <;> norm_num [ZMod.val_zero, ZMod.val_one, h14, h22, Complex.I_sq]
        · have hdeg : (D.adjNodes e).card = 1 := by
            simp only [heI, heO, ↓reduceIte] at hend; omega
          simp only [heI, heO, hdeg, ↓reduceIte, pow_one, one_mul, mul_one, not_false_eq_true,
            and_true]
          rcases zmod2_cases (w.xVec e) with hx | hx <;>
            rcases zmod2_cases (w.zVec e) with hz | hz <;>
            rcases zmod2_cases (c e) with hc | hc <;>
            rw [hx, hz, hc] <;> norm_num [ZMod.val_zero, ZMod.val_one, h14, h22, Complex.I_sq]
        · have hdeg : (D.adjNodes e).card = 1 := by
            simp only [heI, heO, ↓reduceIte] at hend; omega
          simp only [heI, heO, hdeg, ↓reduceIte, pow_one, one_mul, mul_one, not_true_eq_false,
            and_false]
        · have hdeg : (D.adjNodes e).card = 2 := by
            simp only [heI, heO, ↓reduceIte] at hend; omega
          simp only [heI, heO, hdeg, ↓reduceIte, mul_one, not_false_eq_true, and_true]
          rcases zmod2_cases (w.xVec e) with hx | hx <;>
            rcases zmod2_cases (w.zVec e) with hz | hz <;>
            rcases zmod2_cases (c e) with hc | hc <;>
            rw [hx, hz, hc] <;> norm_num [ZMod.val_zero, ZMod.val_one, h14, h22, Complex.I_sq]
      have hpow2 : (-1 : ℂ) ^ kNeg * (-1 : ℂ) ^ kNeg = 1 := by rw [← mul_pow]; simp
      rw [hprodσ] at hprod_all
      calc
        ∏ ν : D.Node, Dpi.localAmp ν c
          = ((-1 : ℂ) ^ kNeg * (-1 : ℂ) ^ kNeg) * ∏ ν : D.Node, Dpi.localAmp ν c := by
              rw [hpow2, one_mul]
        _ = (-1 : ℂ) ^ kNeg * ((-1 : ℂ) ^ kNeg * ∏ ν : D.Node, Dpi.localAmp ν c) := by ring
        _ = (-1 : ℂ) ^ kNeg *
              (((∏ ν : D.Node, Complex.I ^ (D.restrictToNode ν w).phase.val) *
                (∏ ν : D.Node, (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val)) *
                (∏ ν : D.Node, D0.localAmp ν (c + w.xVec))) := by
              rw [hprod_all]
        _ = Cfac * ∏ ν : D.Node, D0.localAmp ν (c + w.xVec) := by
              rw [hZ_phase_wire]; simp only [Cfac, pow_add]; ring
    · simp
  rcases Nat.even_or_odd (kNeg + kY) with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨1, .inl rfl, ?_⟩
    rw [hmain, hr]; simp [pow_add, ← mul_pow, Q, D0]
  · refine ⟨-1, .inr rfl, ?_⟩
    rw [hmain, hr]; simp [pow_succ, pow_mul, Q, D0]

/-- Zeroing the phase of a non-Clifford spider `ν₀` preserves a focused `ZXFlow` (with identical
`le`, `lZ`, `lX`, `flow` on all remaining non-Clifford spiders). -/
private theorem withPhase_zero_focusedZXFlow (D : ZXDiagram.{u} n m) (F : ZXFlow D)
    (hFoc : F.IsFocused) (ν₀ : D.Node) (hnc : D.IsNonCliffordSpider ν₀) :
    let hsp := ((D.isNonCliffordSpider_iff ν₀).mp hnc).1
    let D0 := D.withPhase ν₀ 0 hsp
    ∃ F0 : ZXFlow D0,
      F0.IsFocused ∧
      F0.le = F.le ∧
      F0.lZ = F.lZ ∧
      F0.lX = F.lX ∧
      F0.flow = F.flow := by
  have hsp : D.IsSpider ν₀ := ((D.isNonCliffordSpider_iff ν₀).mp hnc).1
  have hnotCl : ¬ IsCliffordPhase (D.phase ν₀) := ((D.isNonCliffordSpider_iff ν₀).mp hnc).2
  let D0 := D.withPhase ν₀ 0 hsp
  have hsp_iff : ∀ ν : D.Node, D0.IsSpider ν ↔ D.IsSpider ν := fun ν ↦ by
    rw [D0.isSpider_iff, D.isSpider_iff]
  have hH_iff : ∀ ν : D.Node, D0.IsHGate ν ↔ D.IsHGate ν := fun ν ↦ by
    rw [D0.isHGate_iff, D.isHGate_iff]
  have hinZ_iff : ∀ i w, D0.isInputZ i w ↔ D.isInputZ i w := fun i w ↦ by
    rw [D0.isInputZ_iff, D.isInputZ_iff]
  have hinX_iff : ∀ i w, D0.isInputX i w ↔ D.isInputX i w := fun i w ↦ by
    rw [D0.isInputX_iff, D.isInputX_iff]
  have hnoI_iff : ∀ w, D0.noInputSupport w ↔ D.noInputSupport w := fun w ↦ by
    rw [D0.noInputSupport_iff, D.noInputSupport_iff]
  have hnc0_iff : ∀ ν : D.Node, D0.IsNonCliffordSpider ν ↔ D.IsNonCliffordSpider ν ∧ ν ≠ ν₀ := by
    intro ν
    rw [D0.isNonCliffordSpider_iff, D.isNonCliffordSpider_iff]
    by_cases hEq : ν = ν₀
    · subst hEq
      have hph : D0.phase ν = 0 := Function.update_self _ _ _
      simp [hph, isCliffordPhase_zero]
    · have hph : D0.phase ν = D.phase ν := Function.update_of_ne hEq _ _
      simp only [hEq, ne_eq, not_false_eq_true, and_true, hph, hsp_iff]
  have hsw_iff : ∀ w : PauliOp D.Wire, D0.IsPauliSemiweb w ↔ D.IsPauliSemiweb w := fun w ↦ by
    rw [D0.isPauliSemiweb_iff_conds, D.isPauliSemiweb_iff_conds, D0.condH_iff, D.condH_iff,
      D0.condAllOrNothing_iff, D.condAllOrNothing_iff]
    have hadj : ∀ ν, D0.adjWires ν = D.adjWires ν := D.withPhase_adjWires ν₀ 0 hsp
    have hopp : ∀ ν e, D0.hasOppSupport ν w e ↔ D.hasOppSupport ν w e := fun ν e ↦ by
      cases h : D.nodeType ν with
      | Z => simp [D0.hasOppSupport_Z h, D.hasOppSupport_Z h]
      | X => simp [D0.hasOppSupport_X h, D.hasOppSupport_X h]
      | H => simp [D0.hasOppSupport_H h, D.hasOppSupport_H h]
    simp only [hadj, hopp, hsp_iff, hH_iff]
    rfl
  have hpar_iff : ∀ (ν : D.Node) (w : PauliOp D.Wire),
      D0.CondParityAt ν w ↔ D.CondParityAt ν w := by
    intro ν w
    have hadj : D0.adjWires ν = D.adjWires ν := D.withPhase_adjWires ν₀ 0 hsp ν
    have hsame : ∀ e, D0.hasSameSupport ν w e ↔ D.hasSameSupport ν w e := fun e ↦ by
      cases h : D.nodeType ν with
      | Z => simp [D0.hasSameSupport_Z h, D.hasSameSupport_Z h]
      | X => simp [D0.hasSameSupport_X h, D.hasSameSupport_X h]
      | H => simp [D0.hasSameSupport_H h, D.hasSameSupport_H h]
    have hopp : ∀ e, D0.hasOppSupport ν w e ↔ D.hasOppSupport ν w e := fun e ↦ by
      cases h : D.nodeType ν with
      | Z => simp [D0.hasOppSupport_Z h, D.hasOppSupport_Z h]
      | X => simp [D0.hasOppSupport_X h, D.hasOppSupport_X h]
      | H => simp [D0.hasOppSupport_H h, D.hasOppSupport_H h]
    have hodd_iff : IsOddHalfPiMultiple (D0.phase ν) ↔ IsOddHalfPiMultiple (D.phase ν) := by
      by_cases hEq : ν = ν₀
      · subst hEq
        have hph : D0.phase ν = 0 := Function.update_self _ _ _
        have h1 : ¬ IsOddHalfPiMultiple (D0.phase ν) := fun h ↦
          not_isPiMultiple_and_isOddHalfPiMultiple 0 ⟨isPiMultiple_zero, hph ▸ h⟩
        have h2 : ¬ IsOddHalfPiMultiple (D.phase ν) := fun h ↦
          hnotCl ((isCliffordPhase_iff _).mpr (.inr h))
        exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
      · have hph : D0.phase ν = D.phase ν := Function.update_of_ne hEq _ _
        rw [hph]
    rw [D0.condParityAt_iff, D.condParityAt_iff]
    have hf : (D0.adjWires ν).filter (D0.hasSameSupport ν w) =
        (D.adjWires ν).filter (D.hasSameSupport ν w) := by
      ext e; simp [hadj, hsame]
    rw [hf]
    simp only [hadj, hopp, hodd_iff]
    rfl
  have hdef_ne : ∀ (w : PauliOp D.Wire), D.IsPauliSemiweb w → ∀ (ν : D.Node),
      ν ≠ ν₀ → (D0.HasDefect w ν ↔ D.HasDefect w ν) := fun w hsw ν hne ↦ by
    rcases D.isSpider_or_isHGate ν with hspν | hhν
    · rw [D0.hasDefect_iff_of_semiweb ((hsw_iff w).mpr hsw) ((hsp_iff ν).mpr hspν),
        D.hasDefect_iff_of_semiweb hsw hspν]
      have hadj : D0.adjWires ν = D.adjWires ν := D.withPhase_adjWires ν₀ 0 hsp ν
      have hph : D0.phase ν = D.phase ν := Function.update_of_ne hne _ _
      have hopp : ∀ e, D0.hasOppSupport ν w e ↔ D.hasOppSupport ν w e := fun e ↦ by
        cases h : D.nodeType ν with
        | Z => simp [D0.hasOppSupport_Z h, D.hasOppSupport_Z h]
        | X => simp [D0.hasOppSupport_X h, D.hasOppSupport_X h]
        | H => simp [D0.hasOppSupport_H h, D.hasOppSupport_H h]
      simp only [hadj, hpar_iff, hopp, hph]
      rfl
    · exact ⟨fun h ↦ (D0.not_hasDefect_H_of_semiweb ((hsw_iff w).mpr hsw)
          ((hH_iff ν).mpr hhν) h).elim,
        fun h ↦ (D.not_hasDefect_H_of_semiweb hsw hhν h).elim⟩
  have hnoDef0 : ∀ (w : PauliOp D.Wire), D.IsPauliSemiweb w → D.CondParityAt ν₀ w →
      ¬ D0.HasDefect w ν₀ := fun w hsw hpar hd ↦ by
    have h := (D0.hasDefect_iff_of_semiweb ((hsw_iff w).mpr hsw) ((hsp_iff ν₀).mpr hsp)).mp hd
    have hph : D0.phase ν₀ = 0 := Function.update_self _ _ _
    rcases h.2 with hnotPar | ⟨_, hnotCl0⟩
    · exact hnotPar ((hpar_iff ν₀ w).mpr hpar)
    · exact hnotCl0 (hph ▸ isCliffordPhase_zero)
  obtain ⟨hFocZ, hFocX, hFocF⟩ := (F.isFocused_iff).mp hFoc
  refine ⟨{
    le := F.le
    le_refl := fun ν hν ↦ F.le_refl ν ((hnc0_iff ν).mp hν).1
    le_trans := fun a b c ha hb hc hab hbc ↦
      F.le_trans a b c ((hnc0_iff a).mp ha).1 ((hnc0_iff b).mp hb).1 ((hnc0_iff c).mp hc).1 hab hbc
    le_antisymm := fun a b ha hb hab hba ↦
      F.le_antisymm a b ((hnc0_iff a).mp ha).1 ((hnc0_iff b).mp hb).1 hab hba
    lZ := F.lZ
    lX := F.lX
    flow := F.flow
    lZ_semiweb := fun i ↦ (hsw_iff _).mpr (F.lZ_semiweb i)
    lZ_input := fun i ↦ (hinZ_iff i _).mpr (F.lZ_input i)
    lZ_defects := fun i ν hd ↦ by
      by_cases hEq : ν = ν₀
      · rw [hEq] at hd; exact (hnoDef0 (F.lZ i) (F.lZ_semiweb i) (hFocZ i ν₀ hsp) hd).elim
      · exact (hnc0_iff ν).mpr ⟨F.lZ_defects i ν ((hdef_ne _ (F.lZ_semiweb i) ν hEq).mp hd), hEq⟩
    lX_semiweb := fun i ↦ (hsw_iff _).mpr (F.lX_semiweb i)
    lX_input := fun i ↦ (hinX_iff i _).mpr (F.lX_input i)
    lX_defects := fun i ν hd ↦ by
      by_cases hEq : ν = ν₀
      · rw [hEq] at hd; exact (hnoDef0 (F.lX i) (F.lX_semiweb i) (hFocX i ν₀ hsp) hd).elim
      · exact (hnc0_iff ν).mpr ⟨F.lX_defects i ν ((hdef_ne _ (F.lX_semiweb i) ν hEq).mp hd), hEq⟩
    flow_semiweb := fun ν hν ↦ (hsw_iff _).mpr (F.flow_semiweb ν ((hnc0_iff ν).mp hν).1)
    flow_noInput := fun ν hν ↦ (hnoI_iff _).mpr (F.flow_noInput ν ((hnc0_iff ν).mp hν).1)
    flow_piDefect := fun ν hν ↦ by
      obtain ⟨hncν, hne⟩ := (hnc0_iff ν).mp hν
      have hspν := ((D.isNonCliffordSpider_iff ν).mp hncν).1
      have hsw := F.flow_semiweb ν hncν
      have hpi := (D.hasPiDefect_iff_of_semiweb hsw hspν).mp (F.flow_piDefect ν hncν)
      rw [D0.hasPiDefect_iff_of_semiweb ((hsw_iff _).mpr hsw) ((hsp_iff ν).mpr hspν)]
      have hadj : D0.adjWires ν = D.adjWires ν := D.withPhase_adjWires ν₀ 0 hsp ν
      have hph : D0.phase ν = D.phase ν := Function.update_of_ne hne _ _
      have hopp : ∀ e, D0.hasOppSupport ν (F.flow ν) e ↔ D.hasOppSupport ν (F.flow ν) e := by
        intro e
        cases h : D.nodeType ν with
        | Z => simp [D0.hasOppSupport_Z h, D.hasOppSupport_Z h]
        | X => simp [D0.hasOppSupport_X h, D.hasOppSupport_X h]
        | H => simp [D0.hasOppSupport_H h, D.hasOppSupport_H h]
      refine ⟨hadj ▸ hpi.1, fun hp ↦ hpi.2.1 ((hpar_iff ν _).mp hp), ?_⟩
      rcases hpi.2.2 with hcl | hno
      · exact .inl (hph ▸ hcl)
      · exact .inr fun e he ↦ (hopp e).not.mpr (hno e (hadj ▸ he))
    flow_defects := fun ν hν ν' hd ↦ by
      obtain ⟨hncν, hne⟩ := (hnc0_iff ν).mp hν
      by_cases hEq : ν' = ν₀
      · rw [hEq] at hd
        exact (hnoDef0 (F.flow ν) (F.flow_semiweb ν hncν) (hFocF ν hncν ν₀ hsp hne.symm) hd).elim
      · obtain ⟨hnc', hle⟩ :=
          F.flow_defects ν hncν ν' ((hdef_ne _ (F.flow_semiweb ν hncν) ν' hEq).mp hd)
        exact ⟨(hnc0_iff ν').mpr ⟨hnc', hEq⟩, hle⟩ },
    (ZXFlow.isFocused_iff _).mpr
      ⟨fun i ν hspν ↦ (hpar_iff ν _).mpr (hFocZ i ν ((hsp_iff ν).mp hspν)),
       fun i ν hspν ↦ (hpar_iff ν _).mpr (hFocX i ν ((hsp_iff ν).mp hspν)),
       fun ν hν ν' hsp' hne' ↦
         (hpar_iff ν' _).mpr (hFocF ν ((hnc0_iff ν).mp hν).1 ν' ((hsp_iff ν').mp hsp') hne')⟩,
    rfl, rfl, rfl, rfl⟩

/-- Every `ZXFlow` admits a topological linear extension of its non-Clifford spiders consistent
with `F.le`. -/
theorem exists_consistent_ordering (D : ZXDiagram.{u} n m) (F : ZXFlow D) :
    ∃ L : List D.Node,
      L.Nodup ∧
      (∀ ν, ν ∈ L ↔ D.IsNonCliffordSpider ν) ∧
      (∀ (i j : Fin L.length), i < j → ¬ F.le (L.get j) (L.get i)) := by
  classical
  have haux : ∀ k : ℕ, ∀ S : Finset D.Node,
      (∀ ν ∈ S, D.IsNonCliffordSpider ν) → S.card = k →
      ∃ L : List D.Node, L.Nodup ∧ (∀ ν, ν ∈ L ↔ ν ∈ S) ∧
        (∀ (i j : Fin L.length), i < j → ¬ F.le (L.get j) (L.get i)) := by
    intro k
    induction k with
    | zero =>
      intro S _ hcard
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact ⟨[], List.nodup_nil, by simp, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro S hSnc hcard
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick a maximal element `m₀ ∈ S` with respect to `F.le`
      have hex_max : ∃ m₀ ∈ S, ∀ x ∈ S, F.le m₀ x → x = m₀ := by
        by_contra hno
        push Not at hno
        have hstep : ∀ x : {a : D.Node // a ∈ S}, ∃ y : {a : D.Node // a ∈ S},
            F.le x.1 y.1 ∧ y ≠ x := fun x ↦ by
          obtain ⟨y, hyS, hle, hne⟩ := hno x.1 x.2
          exact ⟨⟨y, hyS⟩, hle, fun hEq ↦ hne (congrArg Subtype.val hEq)⟩
        choose g hg_le hg_ne using hstep
        obtain ⟨x₀, hx₀⟩ := hne
        let f : ℕ → {a : D.Node // a ∈ S} := fun t ↦ g^[t] ⟨x₀, hx₀⟩
        have hf_le : ∀ a b : ℕ, a ≤ b → F.le (f a).1 (f b).1 := by
          intro a b hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          induction d with
          | zero => exact F.le_refl _ (hSnc _ (f a).2)
          | succ d ihd =>
            have h1 : f (a + (d + 1)) = g (f (a + d)) := Function.iterate_succ_apply' g (a + d) _
            rw [h1]
            exact F.le_trans _ _ _ (hSnc _ (f a).2) (hSnc _ (f (a + d)).2)
              (hSnc _ (g (f (a + d))).2) (ihd (Nat.le_add_right a d)) (hg_le _)
        have hnotInj : ¬ Function.Injective f := by
          intro hinj
          have : Finite ℕ := Finite.of_injective f hinj
          exact not_finite ℕ
        rw [Function.Injective] at hnotInj
        push Not at hnotInj
        obtain ⟨a, b, hfab, hab_ne⟩ := hnotInj
        wlog hlt : a < b generalizing a b
        · exact this b a hfab.symm hab_ne.symm (lt_of_le_of_ne (not_lt.mp hlt) hab_ne.symm)
        have h1 : F.le (f a).1 (f (a + 1)).1 := hf_le a (a + 1) (Nat.le_succ a)
        have h2 : F.le (f (a + 1)).1 (f a).1 := by
          rw [hfab]; exact hf_le (a + 1) b hlt
        have hEq : (f (a + 1)).1 = (f a).1 :=
          F.le_antisymm _ _ (hSnc _ (f (a + 1)).2) (hSnc _ (f a).2) h2 h1
        have hf1 : f (a + 1) = g (f a) := Function.iterate_succ_apply' g a _
        exact hg_ne (f a) (Subtype.ext (by rw [← hf1]; exact hEq))
      obtain ⟨m₀, hm₀S, hm₀_max⟩ := hex_max
      have hcard' : (S.erase m₀).card = k := by
        rw [Finset.card_erase_of_mem hm₀S, hcard]; omega
      obtain ⟨L', hNodup', hMem', hOrd'⟩ :=
        ih (S.erase m₀) (fun ν hν ↦ hSnc ν (Finset.mem_of_mem_erase hν)) hcard'
      have hm₀_notMem : m₀ ∉ L' := fun hm ↦
        (Finset.notMem_erase m₀ S) ((hMem' m₀).mp hm)
      refine ⟨L' ++ [m₀], List.nodup_append.mpr ⟨hNodup', List.nodup_singleton _, fun x hx y hy ↦ by
          rw [List.mem_singleton] at hy; subst hy; exact fun hEq ↦ hm₀_notMem (hEq ▸ hx)⟩,
        fun ν ↦ ?_, fun i j hij hle ↦ ?_⟩
      · rw [List.mem_append, List.mem_singleton, hMem', Finset.mem_erase]
        by_cases hEq : ν = m₀
        · subst hEq; simp [hm₀S]
        · simp [hEq]
      · have hlen : (L' ++ [m₀]).length = L'.length + 1 := by simp
        by_cases hj : j.1 < L'.length
        · have hi : i.1 < L'.length := lt_trans hij hj
          have hgi : (L' ++ [m₀]).get i = L'.get ⟨i.1, hi⟩ := by
            simp [List.get_eq_getElem, List.getElem_append_left hi]
          have hgj : (L' ++ [m₀]).get j = L'.get ⟨j.1, hj⟩ := by
            simp [List.get_eq_getElem, List.getElem_append_left hj]
          rw [hgi, hgj] at hle
          exact hOrd' ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij hle
        · have hjEq : j.1 = L'.length := by have := j.2; omega
          have hi : i.1 < L'.length := by omega
          have hgi : (L' ++ [m₀]).get i = L'.get ⟨i.1, hi⟩ := by
            simp [List.get_eq_getElem, List.getElem_append_left hi]
          have hgj : (L' ++ [m₀]).get j = m₀ := by
            simp [List.get_eq_getElem, hjEq]
          rw [hgi, hgj] at hle
          have hmem_i : L'.get ⟨i.1, hi⟩ ∈ S.erase m₀ := (hMem' _).mp (List.get_mem L' ⟨i.1, hi⟩)
          have hEq := hm₀_max _ (Finset.mem_of_mem_erase hmem_i) hle
          exact (Finset.mem_erase.mp hmem_i).1 hEq
  let S : Finset D.Node := Finset.univ.filter D.IsNonCliffordSpider
  obtain ⟨L, hN, hM, hO⟩ := haux S.card S (fun ν hν ↦ (Finset.mem_filter.mp hν).2) rfl
  exact ⟨L, hN, fun ν ↦ (hM ν).trans (by simp [S]), hO⟩

/-- Helper: every `graphStateDiagram` with scalar `1` has nonzero semantics. -/
private theorem eval_graphStateDiagram_one_ne_zero {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool) (ph : Fin (n + m) → ℝ)
    (Hbd : Fin (n + m) → Bool) :
    (graphStateDiagram n m adj ph Hbd 1).eval ≠ 0 := by
  intro h0
  rw [eval_graphStateDiagram_eq_hadamardLayer] at h0
  let HL := hadamardLayer (fun j : Fin m ↦ Hbd (finSumFinEquiv (.inr j)))
  let HR := hadamardLayer (fun i : Fin n ↦ Hbd (finSumFinEquiv (.inl i)))
  have h1 : (graphStateDiagram n m adj ph (fun _ ↦ false) 1).eval = 0 := by
    calc
      (graphStateDiagram n m adj ph (fun _ ↦ false) 1).eval
        = (HL * HL) * (graphStateDiagram n m adj ph (fun _ ↦ false) 1).eval * (HR * HR) := by
            rw [hadamardLayer_mul_self, hadamardLayer_mul_self, Matrix.one_mul, Matrix.mul_one]
      _ = HL * (HL * (graphStateDiagram n m adj ph (fun _ ↦ false) 1).eval * HR) * HR := by
            simp only [Matrix.mul_assoc]
      _ = HL * (0 : Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ) * HR := by rw [h0]
      _ = 0 := by simp
  have hne := eval_graphStateDiagram_noH_ne_zero adj ph 0 0
  rw [h1] at hne
  exact hne rfl

/-- Replace the global scalar of a ZX-diagram `D` with `c`. -/
private abbrev withScalar (D : ZXDiagram.{u} n m) (c : ℂ) : ZXDiagram.{u} n m where
  Node := D.Node
  Wire := D.Wire
  fintypeNode := D.fintypeNode
  decEqNode := D.decEqNode
  fintypeWire := D.fintypeWire
  decEqWire := D.decEqWire
  adj := D.adj
  decAdj := D.decAdj
  nodeType := D.nodeType
  phase := D.phase
  inputs := D.inputs
  outputs := D.outputs
  scalar := c
  phase_H := D.phase_H
  card_adj_H := D.card_adj_H
  wire_endpoints := D.wire_endpoints

/-- Replacing the global scalar preserves `boundaryWebSubspace`. -/
private theorem withScalar_boundaryWebSubspace (D : ZXDiagram.{u} n m) (c : ℂ) :
    (D.withScalar c).boundaryWebSubspace = D.boundaryWebSubspace := by
  let Dc := D.withScalar c
  have hadj : ∀ ν : D.Node, Dc.adjWires ν = D.adjWires ν := fun ν ↦ by
    ext e; rw [Dc.mem_adjWires_iff, D.mem_adjWires_iff]
  have hopp : ∀ (ν : D.Node) (w : PauliOp D.Wire) (e : D.Wire),
      Dc.hasOppSupport ν w e ↔ D.hasOppSupport ν w e := fun ν w e ↦ by
    cases h : D.nodeType ν with
    | Z => rw [Dc.hasOppSupport_Z h, D.hasOppSupport_Z h]
    | X => rw [Dc.hasOppSupport_X h, D.hasOppSupport_X h]
    | H => rw [Dc.hasOppSupport_H h, D.hasOppSupport_H h]
  have hsame : ∀ (ν : D.Node) (w : PauliOp D.Wire) (e : D.Wire),
      Dc.hasSameSupport ν w e ↔ D.hasSameSupport ν w e := fun ν w e ↦ by
    cases h : D.nodeType ν with
    | Z => rw [Dc.hasSameSupport_Z h, D.hasSameSupport_Z h]
    | X => rw [Dc.hasSameSupport_X h, D.hasSameSupport_X h]
    | H => rw [Dc.hasSameSupport_H h, D.hasSameSupport_H h]
  have hsp : ∀ ν : D.Node, Dc.IsSpider ν ↔ D.IsSpider ν := fun ν ↦ by
    rw [Dc.isSpider_iff, D.isSpider_iff]
  have hH : ∀ ν : D.Node, Dc.IsHGate ν ↔ D.IsHGate ν := fun ν ↦ by
    rw [Dc.isHGate_iff, D.isHGate_iff]
  have hweb : ∀ w : PauliOp D.Wire, Dc.IsPauliWeb w ↔ D.IsPauliWeb w := fun w ↦ by
    rw [Dc.isPauliWeb_iff_conds, D.isPauliWeb_iff_conds,
      Dc.condH_iff, D.condH_iff, Dc.condAllOrNothing_iff, D.condAllOrNothing_iff,
      Dc.condParity_iff, D.condParity_iff, Dc.condClifford_iff, D.condClifford_iff]
    have hpar : ∀ ν : D.Node, Dc.CondParityAt ν w ↔ D.CondParityAt ν w := fun ν ↦ by
      rw [Dc.condParityAt_iff, D.condParityAt_iff]
      have hf : (Dc.adjWires ν).filter (Dc.hasSameSupport ν w) =
          (D.adjWires ν).filter (D.hasSameSupport ν w) := by
        ext e; simp only [Finset.mem_filter, hadj, hsame]
      rw [hf]; simp only [hadj, hopp]; rfl
    simp only [hsp, hH, hadj, hopp, hpar]; rfl
  have hbd : ∀ w : PauliOp D.Wire, Dc.boundarySymplectic w = D.boundarySymplectic w := fun w ↦ by
    funext q; cases q with
    | inl i => rw [Dc.boundarySymplectic_inl, D.boundarySymplectic_inl]
    | inr j => rw [Dc.boundarySymplectic_inr, D.boundarySymplectic_inr]
  ext v
  rw [Dc.mem_boundaryWebSubspace_iff, D.mem_boundaryWebSubspace_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, (hweb w).mp hw, (hbd w).symm⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, (hweb w).mpr hw, hbd w⟩

/-- Replacing the global scalar preserves `IsClifford`. -/
private theorem withScalar_isClifford {D : ZXDiagram.{u} n m} (hC : D.IsClifford) (c : ℂ) :
    (D.withScalar c).IsClifford := by
  rw [(D.withScalar c).isClifford_iff]
  intro ν hsp
  exact (D.isClifford_iff).mp hC ν
    ((D.isSpider_iff ν).mpr (((D.withScalar c).isSpider_iff ν).mp hsp))

/-- `eval` of `(graphStateDiagram ... c₂).withScalar c₁` equals `eval` of
`graphStateDiagram ... c₁`. -/
private theorem eval_graphStateDiagram_withScalar {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool) (ph : Fin (n + m) → ℝ)
    (Hbd : Fin (n + m) → Bool) (c₁ c₂ : ℂ) :
    ((graphStateDiagram n m adj ph Hbd c₂).withScalar c₁).eval =
      (graphStateDiagram n m adj ph Hbd c₁).eval := by
  let iso : DiagramIso ((graphStateDiagram n m adj ph Hbd c₂).withScalar c₁)
      (graphStateDiagram n m adj ph Hbd c₁) :=
    { nodeEquiv := Equiv.refl _
      wireEquiv := Equiv.refl _
      adj_iff := fun _ _ ↦ Iff.rfl
      nodeType_eq := fun _ ↦ rfl
      phase_eq := fun _ ↦ rfl
      inputs_eq := fun _ ↦ rfl
      outputs_eq := fun _ ↦ rfl
      scalar_eq := rfl }
  exact iso.eval_eq

/-- **Theorem 5.3 (`thm:circuit-interp`)**: for any ZX-diagram `D` with a focused ZX-flow `F` and
any linear ordering `L` of the non-Clifford spiders of `D` consistent with `F.le`, `D.eval`
equals (up to a scalar `lam`, nonzero whenever `D.eval ≠ 0`) the product of the Clifford isometry
`C` (whose logical operators are `± D.outputPauli (F.lZ i)` and `± D.outputPauli (F.lX i)`)
followed by the ordered sequence of Pauli exponentials `P_k[α_k]` whose Pauli colourings match
`D.outputPauli (F.flow (L.get k))` up to sign `±1`. -/
theorem circuit_interpretation (D : ZXDiagram.{u} n m) (F : ZXFlow D) (hFoc : F.IsFocused)
    (L : List D.Node) (hNodup : L.Nodup)
    (hMem : ∀ ν, ν ∈ L ↔ D.IsNonCliffordSpider ν)
    (hOrd : ∀ (i j : Fin L.length), i < j → ¬ F.le (L.get j) (L.get i)) :
    ∃ (C : Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ)
      (P : Fin L.length → PauliOp (Fin m)) (lam : ℂ),
      C.conjTranspose * C = 1 ∧
      (∃ D_C : ZXDiagram.{0} n m, D_C.IsClifford ∧ ∃ κ : ℂ, κ ≠ 0 ∧ D_C.eval = κ • C) ∧
      (∀ i : Fin n,
        (∃ sZ : ℂ, (sZ = 1 ∨ sZ = -1) ∧
          C * (singleZ i).toMatrix = (sZ • (D.outputPauli (F.lZ i)).toMatrix) * C) ∧
        (∃ sX : ℂ, (sX = 1 ∨ sX = -1) ∧
          C * (singleX i).toMatrix = (sX • (D.outputPauli (F.lX i)).toMatrix) * C)) ∧
      (∀ j : Fin L.length,
        (P j).symplecticVec = (D.outputPauli (F.flow (L.get j))).symplecticVec ∧
        ((P j).toMatrix = (D.outputPauli (F.flow (L.get j))).toMatrix ∨
          (P j).toMatrix = -(D.outputPauli (F.flow (L.get j))).toMatrix) ∧
        (P j) * (P j) = 1) ∧
      (D.eval ≠ 0 → lam ≠ 0) ∧
      D.eval = lam •
        ((List.ofFn fun j : Fin L.length ↦
            pauliExp (P j) (D.phase (L.get j))).reverse.prod * C) := by
  suffices hall : ∀ k : ℕ, ∀ (D : ZXDiagram.{u} n m) (F : ZXFlow D), F.IsFocused →
      ∀ (L : List D.Node), L.length = k → L.Nodup →
      (∀ ν, ν ∈ L ↔ D.IsNonCliffordSpider ν) →
      (∀ (i j : Fin L.length), i < j → ¬ F.le (L.get j) (L.get i)) →
      ∃ (C : Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ)
        (P : Fin L.length → PauliOp (Fin m)) (lam : ℂ),
        C.conjTranspose * C = 1 ∧
        (∃ D_C : ZXDiagram.{0} n m, D_C.IsClifford ∧ ∃ κ : ℂ, κ ≠ 0 ∧ D_C.eval = κ • C) ∧
        (∀ i : Fin n,
          (∃ sZ : ℂ, (sZ = 1 ∨ sZ = -1) ∧
            C * (singleZ i).toMatrix = (sZ • (D.outputPauli (F.lZ i)).toMatrix) * C) ∧
          (∃ sX : ℂ, (sX = 1 ∨ sX = -1) ∧
            C * (singleX i).toMatrix = (sX • (D.outputPauli (F.lX i)).toMatrix) * C)) ∧
        (∀ j : Fin L.length,
          (P j).symplecticVec = (D.outputPauli (F.flow (L.get j))).symplecticVec ∧
          ((P j).toMatrix = (D.outputPauli (F.flow (L.get j))).toMatrix ∨
            (P j).toMatrix = -(D.outputPauli (F.flow (L.get j))).toMatrix) ∧
          (P j) * (P j) = 1) ∧
        (D.eval ≠ 0 → lam ≠ 0) ∧
        D.eval = lam •
          ((List.ofFn fun j : Fin L.length ↦
              pauliExp (P j) (D.phase (L.get j))).reverse.prod * C) from
    hall L.length D F hFoc L rfl hNodup hMem hOrd
  intro k
  induction k with
  | zero =>
    intro D F _ L hlen _ hMem _
    have hLnil : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst hLnil
    have hC : D.IsClifford := by
      rw [D.isClifford_iff]
      intro ν hsp
      by_contra hnotCl
      have hm : ν ∈ ([] : List D.Node) :=
        (hMem ν).mpr ((D.isNonCliffordSpider_iff ν).mpr ⟨hsp, hnotCl⟩)
      exact List.not_mem_nil hm
    have hlZ_web : ∀ i : Fin n, D.IsPauliWeb (F.lZ i) := fun i ↦
      (D.isPauliWeb_iff_semiweb_and_no_defects _).mpr ⟨F.lZ_semiweb i, fun ν hd ↦
        List.not_mem_nil ((hMem ν).mpr (F.lZ_defects i ν hd))⟩
    have hlX_web : ∀ i : Fin n, D.IsPauliWeb (F.lX i) := fun i ↦
      (D.isPauliWeb_iff_semiweb_and_no_defects _).mpr ⟨F.lX_semiweb i, fun ν hd ↦
        List.not_mem_nil ((hMem ν).mpr (F.lX_defects i ν hd))⟩
    obtain ⟨adj, ph, Hbd, sc, _, _, hph_cl, hevalG, hbdG⟩ :=
      exists_graphStateDiagram_eq_clifford D hC
    -- Choose a nonzero Clifford diagram `G1` sharing `D.boundaryWebSubspace`
    let G0 : ZXDiagram.{0} n m := graphStateDiagram n m adj ph Hbd sc
    let G1 : ZXDiagram.{0} n m := if D.eval = 0 then G0.withScalar 1 else G0
    have hG1_cl : G1.IsClifford := by
      dsimp only [G1]
      split_ifs
      · exact withScalar_isClifford (isClifford_graphStateDiagram adj ph Hbd sc hph_cl) 1
      · exact isClifford_graphStateDiagram adj ph Hbd sc hph_cl
    have hG1_ne : G1.eval ≠ 0 := by
      dsimp only [G1]
      split_ifs with h0
      · rw [eval_graphStateDiagram_withScalar]
        exact eval_graphStateDiagram_one_ne_zero adj ph Hbd
      · rw [hevalG]; exact h0
    have hG1_bd : G1.boundaryWebSubspace = D.boundaryWebSubspace := by
      dsimp only [G1]
      split_ifs with h0
      · exact (G0.withScalar_boundaryWebSubspace 1).trans hbdG
      · exact hbdG
    have hG1_lZ : ∀ i : Fin n, ∃ w : PauliOp G1.Wire,
        G1.IsPauliWeb w ∧ G1.boundarySymplectic w = D.boundarySymplectic (F.lZ i) := fun i ↦ by
      have hm : D.boundarySymplectic (F.lZ i) ∈ G1.boundaryWebSubspace := by
        rw [hG1_bd]; exact (D.mem_boundaryWebSubspace_iff _).mpr ⟨F.lZ i, hlZ_web i, rfl⟩
      exact (G1.mem_boundaryWebSubspace_iff _).mp hm
    have hG1_lX : ∀ i : Fin n, ∃ w : PauliOp G1.Wire,
        G1.IsPauliWeb w ∧ G1.boundarySymplectic w = D.boundarySymplectic (F.lX i) := fun i ↦ by
      have hm : D.boundarySymplectic (F.lX i) ∈ G1.boundaryWebSubspace := by
        rw [hG1_bd]; exact (D.mem_boundaryWebSubspace_iff _).mpr ⟨F.lX i, hlX_web i, rfl⟩
      exact (G1.mem_boundaryWebSubspace_iff _).mp hm
    choose wZ hwZ_web hwZ_bd using hG1_lZ
    choose wX hwX_web hwX_bd using hG1_lX
    have hG1_iso : G1.IsProportionalIsometry := by
      rw [G1.clifford_isProportionalIsometry_iff_logicalPauliWebs hG1_cl hG1_ne]
      refine ⟨wZ, wX, fun i ↦ ⟨hwZ_web i, ?_⟩, fun i ↦ ⟨hwX_web i, ?_⟩⟩
      · rw [G1.isInputZ_iff]
        intro i'
        have h := congrFun (hwZ_bd i) (.inl i')
        rw [G1.boundarySymplectic_inl, D.boundarySymplectic_inl] at h
        exact h.trans ((D.isInputZ_iff i _).mp (F.lZ_input i) i')
      · rw [G1.isInputX_iff]
        intro i'
        have h := congrFun (hwX_bd i) (.inl i')
        rw [G1.boundarySymplectic_inl, D.boundarySymplectic_inl] at h
        exact h.trans ((D.isInputX_iff i _).mp (F.lX_input i) i')
    obtain ⟨r, hr_pos, hr_eq⟩ := (G1.isProportionalIsometry_iff).mp hG1_iso
    let κ : ℂ := (Real.sqrt r : ℂ)
    have hκ_ne : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hr_pos))
    let C : Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ := κ⁻¹ • G1.eval
    have hC_iso : C.conjTranspose * C = 1 := by
      have hκ_star : star κ⁻¹ = κ⁻¹ := by
        dsimp only [κ]; rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hsq : κ⁻¹ * κ⁻¹ * (r : ℂ) = 1 := by
        dsimp only [κ]
        have hr_sq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (le_of_lt hr_pos)
        calc
          (Real.sqrt r : ℂ)⁻¹ * (Real.sqrt r : ℂ)⁻¹ * (r : ℂ)
            = ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ))⁻¹ *
                ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) := by rw [mul_inv, hr_sq]
          _ = 1 := inv_mul_cancel₀ (mul_ne_zero hκ_ne hκ_ne)
      dsimp only [C]
      rw [Matrix.conjTranspose_smul, hκ_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hr_eq, smul_smul, hsq, one_smul]
    have hG1_eq_κC : G1.eval = κ • C := by
      dsimp only [C]; rw [smul_smul, mul_inv_cancel₀ hκ_ne, one_smul]
    have hlog : ∀ i : Fin n,
        (∃ sZ : ℂ, (sZ = 1 ∨ sZ = -1) ∧
          C * (singleZ i).toMatrix = (sZ • (D.outputPauli (F.lZ i)).toMatrix) * C) ∧
        (∃ sX : ℂ, (sX = 1 ∨ sX = -1) ∧
          C * (singleX i).toMatrix = (sX • (D.outputPauli (F.lX i)).toMatrix) * C) := by
      intro i
      constructor
      · obtain ⟨s, hs, hst⟩ := G1.pauliWeb_stabilizes_eval_sign (hwZ_web i)
        have hIn : G1.inputPauli (wZ i) = singleZ i := by
          rw [G1.inputPauli_eq_ofLocalFactors_boundary, hwZ_bd i]
          exact ofLocalFactors_zero_eq_singleZ fun i' ↦ by
            rw [D.boundarySymplectic_inl]
            exact (D.isInputZ_iff i _).mp (F.lZ_input i) i'
        have hOut : G1.outputPauli (wZ i) = D.outputPauli (F.lZ i) := by
          rw [G1.outputPauli_eq_ofLocalFactors_boundary, D.outputPauli_eq_ofLocalFactors_boundary,
            hwZ_bd i]
        rw [hIn, hOut, hG1_eq_κC] at hst
        refine ⟨s, hs, ?_⟩
        have hC_st : C = s • ((D.outputPauli (F.lZ i)).toMatrix * C * (singleZ i).toMatrix) := by
          have h1 : κ • C =
              κ • (s • ((D.outputPauli (F.lZ i)).toMatrix * C * (singleZ i).toMatrix)) := by
            simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm κ s] using hst
          exact smul_right_injective _ hκ_ne h1
        calc
          C * (singleZ i).toMatrix
            = (s • ((D.outputPauli (F.lZ i)).toMatrix * C * (singleZ i).toMatrix)) *
                (singleZ i).toMatrix := by conv_lhs => rw [hC_st]
          _ = s • ((D.outputPauli (F.lZ i)).toMatrix * C *
                ((singleZ i).toMatrix * (singleZ i).toMatrix)) := by
                simp only [Matrix.smul_mul, Matrix.mul_assoc]
          _ = s • ((D.outputPauli (F.lZ i)).toMatrix * C) := by
                rw [← PauliOp.toMatrix_mul, singleZ_mul_self, PauliOp.toMatrix_one, Matrix.mul_one]
          _ = (s • (D.outputPauli (F.lZ i)).toMatrix) * C := by rw [Matrix.smul_mul]
      · obtain ⟨s, hs, hst⟩ := G1.pauliWeb_stabilizes_eval_sign (hwX_web i)
        have hIn : G1.inputPauli (wX i) = singleX i := by
          rw [G1.inputPauli_eq_ofLocalFactors_boundary, hwX_bd i]
          exact ofLocalFactors_zero_eq_singleX fun i' ↦ by
            rw [D.boundarySymplectic_inl]
            exact (D.isInputX_iff i _).mp (F.lX_input i) i'
        have hOut : G1.outputPauli (wX i) = D.outputPauli (F.lX i) := by
          rw [G1.outputPauli_eq_ofLocalFactors_boundary, D.outputPauli_eq_ofLocalFactors_boundary,
            hwX_bd i]
        rw [hIn, hOut, hG1_eq_κC] at hst
        refine ⟨s, hs, ?_⟩
        have hC_st : C = s • ((D.outputPauli (F.lX i)).toMatrix * C * (singleX i).toMatrix) := by
          have h1 : κ • C =
              κ • (s • ((D.outputPauli (F.lX i)).toMatrix * C * (singleX i).toMatrix)) := by
            simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm κ s] using hst
          exact smul_right_injective _ hκ_ne h1
        calc
          C * (singleX i).toMatrix
            = (s • ((D.outputPauli (F.lX i)).toMatrix * C * (singleX i).toMatrix)) *
                (singleX i).toMatrix := by conv_lhs => rw [hC_st]
          _ = s • ((D.outputPauli (F.lX i)).toMatrix * C *
                ((singleX i).toMatrix * (singleX i).toMatrix)) := by
                simp only [Matrix.smul_mul, Matrix.mul_assoc]
          _ = s • ((D.outputPauli (F.lX i)).toMatrix * C) := by
                rw [← PauliOp.toMatrix_mul, singleX_mul_self, PauliOp.toMatrix_one, Matrix.mul_one]
          _ = (s • (D.outputPauli (F.lX i)).toMatrix) * C := by rw [Matrix.smul_mul]
    let lam : ℂ := if D.eval = 0 then 0 else κ
    refine ⟨C, fun j ↦ j.elim0, lam, hC_iso, ⟨G1, hG1_cl, κ, hκ_ne, hG1_eq_κC⟩, hlog,
      fun j ↦ j.elim0, ?_, ?_⟩
    · intro hne; dsimp only [lam]; rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; exact hκ_ne
    · simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil, Matrix.one_mul]
      dsimp only [lam, G1] at hG1_eq_κC ⊢
      split_ifs with h0
      · rw [h0, zero_smul]
      · simp only [h0, ↓reduceIte] at hG1_eq_κC
        rw [← hevalG]; exact hG1_eq_κC
  | succ k ih =>
    intro D F hFoc L hlen hNodup hMem hOrd
    have hLne : L ≠ [] := fun h ↦ by simp [h] at hlen
    let L' := L.dropLast
    let ν₀ := L.getLast hLne
    have hL_eq : L = L' ++ [ν₀] := (List.dropLast_append_getLast hLne).symm
    have hlen' : L'.length = k := by
      have := congrArg List.length hL_eq; simp [hlen] at this; omega
    have hν₀_mem : ν₀ ∈ L := List.getLast_mem hLne
    have hν₀_nc : D.IsNonCliffordSpider ν₀ := (hMem ν₀).mp hν₀_mem
    have hν₀_sp : D.IsSpider ν₀ := ((D.isNonCliffordSpider_iff ν₀).mp hν₀_nc).1
    have hν₀_notMem' : ν₀ ∉ L' := by
      have hnd := hNodup
      rw [hL_eq, List.nodup_append] at hnd
      intro hm; exact hnd.2.2 ν₀ hm ν₀ (List.mem_singleton_self ν₀) rfl
    have hNodup' : L'.Nodup := by
      have hnd := hNodup; rw [hL_eq, List.nodup_append] at hnd; exact hnd.1
    -- `ν₀` is maximal in `F.le`, so `F.flow ν₀` has no defect at any `ν ≠ ν₀`
    have hother : ∀ ν : D.Node, ν ≠ ν₀ → ¬ D.HasDefect (F.flow ν₀) ν := by
      intro ν hne hd
      obtain ⟨hncν, hle⟩ := F.flow_defects ν₀ hν₀_nc ν hd
      have hν_mem : ν ∈ L := (hMem ν).mpr hncν
      rw [hL_eq, List.mem_append, List.mem_singleton] at hν_mem
      rcases hν_mem with hmem' | rfl
      · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem'
        have hiL : i.1 < L.length := by rw [hlen]; omega
        have hjL : L'.length < L.length := by rw [hlen, hlen']; omega
        have hgi : L.get ⟨i.1, hiL⟩ = ν := by
          have : L[i.1] = L'[i.1] := by
            conv_lhs => simp only [hL_eq]
            exact List.getElem_append_left i.2
          rw [List.get_eq_getElem] at hi ⊢
          exact this.trans hi
        have hgj : L.get ⟨L'.length, hjL⟩ = ν₀ := by
          have : L[L'.length] = ν₀ := by
            conv_lhs => simp only [hL_eq]
            simp
          simpa [List.get_eq_getElem] using this
        exact hOrd ⟨i.1, hiL⟩ ⟨L'.length, hjL⟩ i.2 (by rw [hgi, hgj]; exact hle)
      · exact hne rfl
    obtain ⟨s, hs, hpi_eval⟩ := D.withPhase_pi_eval_eq_outputPauli_mul_zero ν₀ hν₀_nc
      (F.flow_semiweb ν₀ hν₀_nc) (F.flow_noInput ν₀ hν₀_nc) (F.flow_piDefect ν₀ hν₀_nc) hother
    let P₀ : PauliOp (Fin m) :=
      PauliOp.ofLocalFactors (if s = 1 then 0 else 2)
        (fun j ↦ (F.flow ν₀).symplecticVec (D.outputs j))
    have hP₀_symp : P₀.symplecticVec = (D.outputPauli (F.flow ν₀)).symplecticVec := by
      funext j
      simp only [P₀, PauliOp.symplecticVec_apply, ofLocalFactors_xVec, ofLocalFactors_zVec,
        D.outputPauli_xVec, D.outputPauli_zVec]
    have hP₀_mat : P₀.toMatrix = s • (D.outputPauli (F.flow ν₀)).toMatrix := by
      ext y x
      rw [Matrix.smul_apply, smul_eq_mul, PauliOp.toMatrix_apply, PauliOp.toMatrix_apply]
      have hx : P₀.xVec = (D.outputPauli (F.flow ν₀)).xVec := by
        funext j
        rw [D.outputPauli_xVec]
        dsimp only [P₀]
        rw [ofLocalFactors_xVec, PauliOp.symplecticVec_apply]
      have hz : P₀.zVec = (D.outputPauli (F.flow ν₀)).zVec := by
        funext j
        rw [D.outputPauli_zVec]
        dsimp only [P₀]
        rw [ofLocalFactors_zVec, PauliOp.symplecticVec_apply]
      rw [hx, hz]
      split_ifs
      · have hph : P₀.phase = (if s = 1 then (0 : ZMod 4) else 2) +
            (D.outputPauli (F.flow ν₀)).phase := by
          dsimp only [P₀]
          rw [ofLocalFactors_phase, D.outputPauli_phase]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [PauliOp.symplecticVec_apply]
        rw [hph, I_pow_zmod4_add]
        have hsI : Complex.I ^ (if s = 1 then (0 : ZMod 4) else 2).val = s := by
          rcases hs with rfl | rfl
          · norm_num [ZMod.val_zero]
          · have hne : (-1 : ℂ) ≠ 1 := by norm_num
            have h2 : ((2 : ZMod 4)).val = 2 := rfl
            simp only [hne, ↓reduceIte, h2, Complex.I_sq]
        rw [hsI]; ring
      · simp
    have hP₀_sq : P₀ * P₀ = 1 := by
      apply PauliOp.toMatrix_injective
      rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_one, hP₀_mat, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← PauliOp.toMatrix_mul]
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [hs2, one_smul, D.outputPauli_eq_ofLocalFactors_boundary,
        PauliOp.ofLocalFactors_zero_mul_self, PauliOp.toMatrix_one]
    have hP₀_sq_mat : P₀.toMatrix ^ 2 = 1 := (pauliOp_toMatrix_sq_and_hermitian hP₀_sq).1
    let D0 := D.withPhase ν₀ 0 hν₀_sp
    have hD_eval_step : D.eval =
        Complex.exp (Complex.I * ((D.phase ν₀ / 2 : ℝ) : ℂ)) •
          (pauliExp P₀ (D.phase ν₀) * D0.eval) := by
      rw [D.eval_eq_euler_withPhase ν₀ hν₀_sp, hpi_eval,
        pauliExp_eq_cos_sub_sin hP₀_sq_mat (D.phase ν₀), hP₀_mat, Matrix.sub_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, smul_smul,
        mul_comm (Complex.I * Complex.sin _) s]
    obtain ⟨F0, hFoc0, hle0, hlZ0, hlX0, hfl0⟩ := D.withPhase_zero_focusedZXFlow F hFoc ν₀ hν₀_nc
    have hMem0 : ∀ ν, ν ∈ L' ↔ D0.IsNonCliffordSpider ν := fun ν ↦ by
      rw [D0.isNonCliffordSpider_iff]
      by_cases hEq : ν = ν₀
      · subst hEq
        have hph : D0.phase ν₀ = 0 := Function.update_self _ _ _
        simp [hν₀_notMem', hph, isCliffordPhase_zero]
      · have hph : D0.phase ν = D.phase ν := Function.update_of_ne hEq _ _
        have hsp_eq : D0.IsSpider ν ↔ D.IsSpider ν := by rw [D0.isSpider_iff, D.isSpider_iff]
        have h1 : ν ∈ L' ↔ ν ∈ L := by
          rw [hL_eq, List.mem_append, List.mem_singleton]; simp [hEq]
        rw [h1, hMem ν, D.isNonCliffordSpider_iff, hph, hsp_eq]
    have hOrd0 : ∀ (i j : Fin L'.length), i < j → ¬ F0.le (L'.get j) (L'.get i) := by
      intro i j hij hle
      rw [hle0] at hle
      have hiL : i.1 < L.length := by have := i.2; omega
      have hjL : j.1 < L.length := by have := j.2; omega
      have hgi : L.get ⟨i.1, hiL⟩ = L'.get i := by
        have : L[i.1] = L'[i.1] := by
          conv_lhs => simp only [hL_eq]
          exact List.getElem_append_left i.2
        simpa [List.get_eq_getElem] using this
      have hgj : L.get ⟨j.1, hjL⟩ = L'.get j := by
        have : L[j.1] = L'[j.1] := by
          conv_lhs => simp only [hL_eq]
          exact List.getElem_append_left j.2
        simpa [List.get_eq_getElem] using this
      exact hOrd ⟨i.1, hiL⟩ ⟨j.1, hjL⟩ hij (by rw [hgi, hgj]; exact hle)
    obtain ⟨C, P', lam', hC_iso, hC_cl, hlog', hP'_spec, hlam'_ne, hD0_eval⟩ :=
      ih D0 F0 hFoc0 L' hlen' hNodup' hMem0 hOrd0
    let P : Fin L.length → PauliOp (Fin m) := fun j ↦
      if hj : j.1 < L'.length then P' ⟨j.1, hj⟩ else P₀
    let lam : ℂ := Complex.exp (Complex.I * ((D.phase ν₀ / 2 : ℝ) : ℂ)) * lam'
    refine ⟨C, P, lam, hC_iso, hC_cl, ?_, ?_, ?_, ?_⟩
    · intro i
      simpa only [D0, hlZ0, hlX0, D.withPhase_outputPauli ν₀ 0 hν₀_sp] using hlog' i
    · intro j
      dsimp only [P]
      by_cases hj : j.1 < L'.length
      · simp only [hj, ↓reduceDIte]
        have hgj : L.get j = L'.get ⟨j.1, hj⟩ := by
          have : L[j.1] = L'[j.1] := by
            conv_lhs => simp only [hL_eq]
            exact List.getElem_append_left hj
          simpa [List.get_eq_getElem] using this
        rw [hgj]
        simpa only [D0, hfl0, D.withPhase_outputPauli ν₀ 0 hν₀_sp] using hP'_spec ⟨j.1, hj⟩
      · simp only [hj, ↓reduceDIte]
        have hjEq : j.1 = L'.length := by have := j.2; omega
        have hgj : L.get j = ν₀ := by
          have : L[j.1] = ν₀ := by
            conv_lhs => simp only [hL_eq]
            simp [hjEq]
          simpa [List.get_eq_getElem] using this
        rw [hgj]
        refine ⟨hP₀_symp, ?_, hP₀_sq⟩
        rcases hs with rfl | rfl
        · left; simpa using hP₀_mat
        · right; simpa using hP₀_mat
    · intro hDne
      apply mul_ne_zero (Complex.exp_ne_zero _)
      apply hlam'_ne
      intro h0
      rw [h0, Matrix.mul_zero, smul_zero] at hD_eval_step
      exact hDne hD_eval_step
    · have hlist :
          (List.ofFn fun j : Fin L.length ↦ pauliExp (P j) (D.phase (L.get j))) =
          (List.ofFn fun j : Fin L'.length ↦ pauliExp (P' j) (D0.phase (L'.get j))) ++
            [pauliExp P₀ (D.phase ν₀)] := by
        apply List.ext_getElem
        · simp [hlen, hlen']
        · intro idx h1 h2
          simp only [List.length_ofFn] at h1
          by_cases hidx : idx < L'.length
          · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hidx]), List.getElem_ofFn]
            have hgj : L.get ⟨idx, h1⟩ = L'.get ⟨idx, hidx⟩ := by
              have : L[idx] = L'[idx] := by
                conv_lhs => simp only [hL_eq]
                exact List.getElem_append_left hidx
              simpa [List.get_eq_getElem] using this
            have hne : L'.get ⟨idx, hidx⟩ ≠ ν₀ := fun h ↦
              hν₀_notMem' (h ▸ List.get_mem L' ⟨idx, hidx⟩)
            have hph : D0.phase (L'.get ⟨idx, hidx⟩) = D.phase (L'.get ⟨idx, hidx⟩) :=
              Function.update_of_ne hne _ _
            simp only [P, hidx, ↓reduceDIte, hgj, hph]
          · have hidxEq : idx = L'.length := by omega
            rw [List.getElem_ofFn, List.getElem_append_right (by simp [hidxEq])]
            have hLidx : L[L'.length]'(by omega) = ν₀ := by
              conv_lhs => simp only [hL_eq]
              simp
            simp [P, hidxEq, hLidx]
      rw [hlist, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.prod_cons, Matrix.mul_assoc, hD_eval_step, hD0_eval, Matrix.mul_smul, smul_smul]

end ZXDiagram

end Papers.arxiv_2603_09580
