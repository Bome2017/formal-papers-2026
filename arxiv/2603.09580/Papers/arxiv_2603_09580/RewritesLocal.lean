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

public import Papers.arxiv_2603_09580.RulesSpCc
public import Papers.arxiv_2603_09580.RulesPiSc

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Semiweb Transfers for Extended Clifford Rules and Spider Fusion

This module provides reusable local Pauli semiweb transport lemmas used to prove Theorems 4.8 and
4.9 of Kissinger & van de Wetering, `arXiv:2603.09580`:

* `PlugData.transfer_semiweb_of_sub`: general transfer of a Pauli semiweb across a subdiagram
  replacement given a boundary-matching semiweb on the replacement subdiagram.
* Universe-lifting semiweb equivalence (`pushforwardUlift` / `pullbackUlift`).
* Local semiweb transfers for `(s2)`, `(cc)`, and `(π)` (see `RewritesSpider.lean` for `(sp)`).

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.1 and Appendix D.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u

namespace ZXDiagram

variable {n m p q : ℕ}

/-! ### 1. General semiweb transfer across `PlugData` and `ulift` -/

/-- First coordinate of `w.symplecticVec e` is `w.xVec e`. -/
private theorem xVec_eq_fst {α : Type*} (w : PauliOp α) (e : α) :
    w.xVec e = (w.symplecticVec e).1 := by
  rw [PauliOp.symplecticVec_apply]

/-- Second coordinate of `w.symplecticVec e` is `w.zVec e`. -/
private theorem zVec_eq_snd {α : Type*} (w : PauliOp α) (e : α) :
    w.zVec e = (w.symplecticVec e).2 := by
  rw [PauliOp.symplecticVec_apply]

/-- Two Pauli operators with identical symplectic vectors have proportional matrices. -/
private theorem toMatrix_eq_smul_of_symplecticVec_eq {ι : Type*} [Fintype ι]
    (P Q : PauliOp ι) (h : P.symplecticVec = Q.symplecticVec) :
    ∃ c : ℂ, c ≠ 0 ∧ P.toMatrix = c • Q.toMatrix := by
  classical
  have hx : P.xVec = Q.xVec := funext fun q ↦ by
    simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun h q)
  have hz : P.zVec = Q.zVec := funext fun q ↦ by
    simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun h q)
  refine ⟨Complex.I ^ ((P.phase.val : ℤ) - Q.phase.val), zpow_ne_zero _ Complex.I_ne_zero, ?_⟩
  ext u v
  simp only [Matrix.smul_apply, smul_eq_mul, PauliOp.toMatrix_apply, hx, hz]
  split_ifs with hcond
  · rw [← mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ Complex.I_ne_zero]
    congr 1
    omega
  · simp

/-- Two Pauli operators with the exact same symplectic vector on all wires agree on
`IsPauliSemiweb`, `CondParityAt`, `HasDefect`, and `HasPiDefect`. -/
theorem semiweb_defect_piDefect_congr {D : ZXDiagram.{u} n m} {w₁ w₂ : PauliOp D.Wire}
    (h : ∀ e, w₁.symplecticVec e = w₂.symplecticVec e) :
    (D.IsPauliSemiweb w₁ ↔ D.IsPauliSemiweb w₂) ∧
    (∀ ν, D.CondParityAt ν w₁ ↔ D.CondParityAt ν w₂) ∧
    (∀ ν, D.HasDefect w₁ ν ↔ D.HasDefect w₂ ν) ∧
    (∀ ν, D.IsSpider ν → (D.HasPiDefect w₁ ν ↔ D.HasPiDefect w₂ ν)) := by
  have hx : ∀ e, w₁.xVec e = w₂.xVec e := fun e ↦ by
    rw [xVec_eq_fst, xVec_eq_fst, h]
  have hz : ∀ e, w₁.zVec e = w₂.zVec e := fun e ↦ by
    rw [zVec_eq_snd, zVec_eq_snd, h]
  have hsame : ∀ ν e, D.hasSameSupport ν w₁ e ↔ D.hasSameSupport ν w₂ e := fun ν e ↦ by
    cases ht : D.nodeType ν with
    | Z => simp [D.hasSameSupport_Z ht, hasZSupport_iff_ne_zero, hz]
    | X => simp [D.hasSameSupport_X ht, hasXSupport_iff_ne_zero, hx]
    | H => simp [D.hasSameSupport_H ht]
  have hopp : ∀ ν e, D.hasOppSupport ν w₁ e ↔ D.hasOppSupport ν w₂ e := fun ν e ↦ by
    cases ht : D.nodeType ν with
    | Z => simp [D.hasOppSupport_Z ht, hasXSupport_iff_ne_zero, hx]
    | X => simp [D.hasOppSupport_X ht, hasZSupport_iff_ne_zero, hz]
    | H => simp [D.hasOppSupport_H ht]
  have hsw : D.IsPauliSemiweb w₁ ↔ D.IsPauliSemiweb w₂ := by
    rw [D.isPauliSemiweb_iff_conds, D.isPauliSemiweb_iff_conds, D.condH_iff, D.condH_iff,
      D.condAllOrNothing_iff, D.condAllOrNothing_iff]
    simp only [hx, hz, hopp]
  have hpar : ∀ ν, D.CondParityAt ν w₁ ↔ D.CondParityAt ν w₂ := fun ν ↦ by
    rw [D.condParityAt_iff, D.condParityAt_iff]
    have hf : (D.adjWires ν).filter (D.hasSameSupport ν w₁) =
        (D.adjWires ν).filter (D.hasSameSupport ν w₂) := by ext e; simp [hsame]
    rw [hf]; simp only [hopp]
  have hmat : ∀ ν, ∃ c : ℂ, c ≠ 0 ∧ (D.restrictToNode ν w₁).toMatrix =
      c • (D.restrictToNode ν w₂).toMatrix := fun ν ↦
    toMatrix_eq_smul_of_symplecticVec_eq _ _ (funext fun e ↦ by
      simp [PauliOp.symplecticVec_apply, restrictToNode_xVec, restrictToNode_zVec, hx, hz])
  have hdef : ∀ ν, D.HasDefect w₁ ν ↔ D.HasDefect w₂ ν := fun ν ↦ by
    obtain ⟨c, hc, hm⟩ := hmat ν
    rw [D.hasDefect_iff, D.hasDefect_iff, D.isNodeEigenstate_iff_exists_ne_zero,
      D.isNodeEigenstate_iff_exists_ne_zero]
    constructor <;> intro hnot ⟨μ, hμ, heq⟩ <;> apply hnot
    · refine ⟨c * μ, mul_ne_zero hc hμ, ?_⟩
      rw [hm, Matrix.smul_mulVec, heq, smul_smul]
    · refine ⟨c⁻¹ * μ, mul_ne_zero (inv_ne_zero hc) hμ, ?_⟩
      rw [mul_smul, ← heq, hm, Matrix.smul_mulVec, inv_smul_smul₀ hc]
  have hpi : ∀ ν, D.IsSpider ν → (D.HasPiDefect w₁ ν ↔ D.HasPiDefect w₂ ν) := fun ν _ ↦ by
    obtain ⟨c, hc, hm⟩ := hmat ν
    rw [D.hasPiDefect_iff, D.hasPiDefect_iff]
    constructor <;> rintro ⟨hsp, hne, μ, hμ, heq⟩
    · refine ⟨hsp, hne, c⁻¹ * μ, mul_ne_zero (inv_ne_zero hc) hμ, ?_⟩
      rw [mul_smul, ← heq, hm, Matrix.smul_mulVec, inv_smul_smul₀ hc]
    · refine ⟨hsp, hne, c * μ, mul_ne_zero hc hμ, ?_⟩
      rw [hm, Matrix.smul_mulVec, heq, smul_smul]
  exact ⟨hsw, hpar, hdef, hpi⟩

/-- General transfer of a Pauli semiweb `w₁` on `D₁` to `D₂` across `PlugData`, given any
boundary-matching Pauli semiweb `wB` on `B`. Preserves all boundary colourings and defects outside
the hole, while matching defects inside the hole to those of `wB` on `B`. -/
theorem PlugData.transfer_semiweb_of_sub {D₁ D₂ : ZXDiagram.{u} n m}
    {C : ZXDiagram.{u} (n + q) (m + p)} {A B : ZXDiagram.{u} p q}
    (P₁ : PlugData D₁ C A) (P₂ : PlugData D₂ C B)
    {w₁ : PauliOp D₁.Wire} (hsw₁ : D₁.IsPauliSemiweb w₁)
    {wB : PauliOp B.Wire} (hswB : B.IsPauliSemiweb wB)
    (hbd : B.boundarySymplectic wB = A.boundarySymplectic (P₁.pullbackA w₁)) :
    ∃ w₂ : PauliOp D₂.Wire,
      D₂.IsPauliSemiweb w₂ ∧
      (∀ e : C.Wire, (P₂.pullbackC w₂).symplecticVec e = (P₁.pullbackC w₁).symplecticVec e) ∧
      (∀ i : Fin n, w₂.symplecticVec (D₂.inputs i) = w₁.symplecticVec (D₁.inputs i)) ∧
      (∀ j : Fin m, w₂.symplecticVec (D₂.outputs j) = w₁.symplecticVec (D₁.outputs j)) ∧
      (∀ ν : C.Node, D₂.HasDefect w₂ (P₂.nodeEquiv (.inl ν)) ↔
        D₁.HasDefect w₁ (P₁.nodeEquiv (.inl ν))) ∧
      (∀ ν : C.Node, C.IsSpider ν →
        (D₂.HasPiDefect w₂ (P₂.nodeEquiv (.inl ν)) ↔
          D₁.HasPiDefect w₁ (P₁.nodeEquiv (.inl ν)))) ∧
      (∀ ν : B.Node, D₂.HasDefect w₂ (P₂.nodeEquiv (.inr ν)) ↔ B.HasDefect wB ν) ∧
      (∀ ν : B.Node, B.IsSpider ν →
        (D₂.HasPiDefect w₂ (P₂.nodeEquiv (.inr ν)) ↔ B.HasPiDefect wB ν)) := by
  have hIn : ∀ i : Fin p,
      (P₁.pullbackC w₁).symplecticVec (C.outputs (Fin.natAdd m i)) =
        wB.symplecticVec (B.inputs i) := by
    intro i
    rw [P₁.pullback_match_in w₁ i]
    have h := congrFun hbd (.inl i)
    rw [B.boundarySymplectic_inl, A.boundarySymplectic_inl] at h
    exact h.symm
  have hOut : ∀ j : Fin q,
      (P₁.pullbackC w₁).symplecticVec (C.inputs (Fin.natAdd n j)) =
        wB.symplecticVec (B.outputs j) := by
    intro j
    rw [P₁.pullback_match_out w₁ j]
    have h := congrFun hbd (.inr j)
    rw [B.boundarySymplectic_inr, A.boundarySymplectic_inr] at h
    exact h.symm
  let w₂ := P₂.gluePauli (P₁.pullbackC w₁) wB hIn hOut
  have hC_symp : ∀ e : C.Wire,
      (P₂.pullbackC w₂).symplecticVec e = (P₁.pullbackC w₁).symplecticVec e := fun e ↦ by
    rw [P₂.symplecticVec_pullbackC, P₂.symplecticVec_gluePauli_wireC _ _ hIn hOut e]
  have hB_symp : ∀ e : B.Wire, (P₂.pullbackA w₂).symplecticVec e = wB.symplecticVec e := fun e ↦ by
    rw [P₂.symplecticVec_pullbackA, P₂.symplecticVec_gluePauli_wireA _ _ hIn hOut e]
  have hC_congr := semiweb_defect_piDefect_congr hC_symp
  have hB_congr := semiweb_defect_piDefect_congr hB_symp
  have hswC : C.IsPauliSemiweb (P₁.pullbackC w₁) := ((P₁.isPauliSemiweb_iff w₁).mp hsw₁).1
  have hsw₂ : D₂.IsPauliSemiweb w₂ :=
    (P₂.isPauliSemiweb_iff w₂).mpr ⟨hC_congr.1.mpr hswC, hB_congr.1.mpr hswB⟩
  refine ⟨w₂, hsw₂, hC_symp, fun i ↦ ?_, fun j ↦ ?_, fun ν ↦ ?_, fun ν hsp ↦ ?_,
    fun ν ↦ (P₂.hasDefect_inr_iff hsw₂ ν).trans (hB_congr.2.2.1 ν),
    fun ν hsp ↦ (P₂.hasPiDefect_inr_iff hsw₂ hsp).trans (hB_congr.2.2.2 ν hsp)⟩
  · rw [← P₂.ext_in i, ← P₁.ext_in i, P₂.symplecticVec_gluePauli_wireC _ _ hIn hOut,
      P₁.symplecticVec_pullbackC]
  · rw [← P₂.ext_out j, ← P₁.ext_out j, P₂.symplecticVec_gluePauli_wireC _ _ hIn hOut,
      P₁.symplecticVec_pullbackC]
  · rw [P₂.hasDefect_inl_iff hsw₂ ν, P₁.hasDefect_inl_iff hsw₁ ν]
    exact hC_congr.2.2.1 ν
  · rw [P₂.hasPiDefect_inl_iff hsw₂ hsp, P₁.hasPiDefect_inl_iff hsw₁ hsp]
    exact hC_congr.2.2.2 ν hsp

/-- Lift a Pauli operator on `A.Wire` to `A.ulift.Wire`. -/
def pushforwardUlift {A : ZXDiagram.{0} p q} (w : PauliOp A.Wire) :
    PauliOp (A.ulift.{0, u}).Wire :=
  PauliOp.ofLocalFactors 0 (fun e ↦ w.symplecticVec e.down)

/-- Pull back a Pauli operator on `A.ulift.Wire` to `A.Wire`. -/
def pullbackUlift {A : ZXDiagram.{0} p q} (w : PauliOp (A.ulift.{0, u}).Wire) :
    PauliOp A.Wire :=
  PauliOp.ofLocalFactors 0 (fun e ↦ w.symplecticVec ⟨e⟩)

private def upN {A : ZXDiagram.{0} p q} : A.Node ≃ (A.ulift.{0, u}).Node :=
  Equiv.ulift.symm

private def upW {A : ZXDiagram.{0} p q} : A.Wire ≃ (A.ulift.{0, u}).Wire :=
  Equiv.ulift.symm

theorem symplecticVec_pushforwardUlift {A : ZXDiagram.{0} p q} (w : PauliOp A.Wire)
    (e : (A.ulift.{0, u}).Wire) :
    (pushforwardUlift.{u} w).symplecticVec e = w.symplecticVec e.down :=
  congrFun (PauliOp.symplecticVec_ofLocalFactors 0 (fun e : (A.ulift.{0, u}).Wire ↦
    w.symplecticVec e.down)) e

theorem symplecticVec_pullbackUlift {A : ZXDiagram.{0} p q}
    (w : PauliOp (A.ulift.{0, u}).Wire) (e : A.Wire) :
    (pullbackUlift.{u} w).symplecticVec e = w.symplecticVec ⟨e⟩ :=
  congrFun (PauliOp.symplecticVec_ofLocalFactors 0 (fun e : A.Wire ↦ w.symplecticVec ⟨e⟩)) e

private theorem xVec_pushforwardUlift {A : ZXDiagram.{0} p q} (w : PauliOp A.Wire)
    (e : (A.ulift.{0, u}).Wire) : (pushforwardUlift.{u} w).xVec e = w.xVec e.down := by
  simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (symplecticVec_pushforwardUlift w e)

private theorem zVec_pushforwardUlift {A : ZXDiagram.{0} p q} (w : PauliOp A.Wire)
    (e : (A.ulift.{0, u}).Wire) : (pushforwardUlift.{u} w).zVec e = w.zVec e.down := by
  simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (symplecticVec_pushforwardUlift w e)

private theorem xVec_pullbackUlift {A : ZXDiagram.{0} p q}
    (w : PauliOp (A.ulift.{0, u}).Wire) (e : A.Wire) :
    (pullbackUlift.{u} w).xVec e = w.xVec (upW.{u} e) := by
  rw [xVec_eq_fst, symplecticVec_pullbackUlift]; exact (xVec_eq_fst w (upW.{u} e)).symm

private theorem zVec_pullbackUlift {A : ZXDiagram.{0} p q}
    (w : PauliOp (A.ulift.{0, u}).Wire) (e : A.Wire) :
    (pullbackUlift.{u} w).zVec e = w.zVec (upW.{u} e) := by
  rw [zVec_eq_snd, symplecticVec_pullbackUlift]; exact (zVec_eq_snd w (upW.{u} e)).symm

theorem boundarySymplectic_pushforwardUlift {A : ZXDiagram.{0} p q} (w : PauliOp A.Wire) :
    (A.ulift.{0, u}).boundarySymplectic (pushforwardUlift.{u} w) = A.boundarySymplectic w := by
  funext s
  cases s with
  | inl i =>
    rw [boundarySymplectic_inl, boundarySymplectic_inl]
    exact symplecticVec_pushforwardUlift w _
  | inr j =>
    rw [boundarySymplectic_inr, boundarySymplectic_inr]
    exact symplecticVec_pushforwardUlift w _

theorem boundarySymplectic_pullbackUlift {A : ZXDiagram.{0} p q}
    (w : PauliOp (A.ulift.{0, u}).Wire) :
    A.boundarySymplectic (pullbackUlift.{u} w) = (A.ulift.{0, u}).boundarySymplectic w := by
  funext s
  cases s with
  | inl i =>
    rw [boundarySymplectic_inl, boundarySymplectic_inl]
    exact symplecticVec_pullbackUlift w _
  | inr j =>
    rw [boundarySymplectic_inr, boundarySymplectic_inr]
    exact symplecticVec_pullbackUlift w _

private theorem ulift_adjWires {A : ZXDiagram.{0} p q} (ν : A.Node) :
    (A.ulift.{0, u}).adjWires (upN.{u} ν) = (A.adjWires ν).map (upW.{u}).toEmbedding := by
  ext w
  rw [(A.ulift.{0, u}).mem_adjWires_iff, Finset.mem_map]
  constructor
  · intro h
    refine ⟨(upW.{u}).symm w, (A.mem_adjWires_iff ν _).mpr h, by simp⟩
  · rintro ⟨w', hw', rfl⟩
    exact (A.mem_adjWires_iff ν w').mp hw'

private theorem ulift_hasSameSupport_pushforward {A : ZXDiagram.{0} p q} (w : PauliOp A.Wire)
    (ν : A.Node) (e : A.Wire) :
    (A.ulift.{0, u}).hasSameSupport (upN.{u} ν) (pushforwardUlift.{u} w) (upW.{u} e) ↔
      A.hasSameSupport ν w e := by
  cases ht : A.nodeType ν with
  | Z =>
    have ht' : (A.ulift.{0, u}).nodeType (upN.{u} ν) = .Z := ht
    rw [A.hasSameSupport_Z ht, (A.ulift.{0, u}).hasSameSupport_Z ht', hasZSupport_iff_ne_zero,
      hasZSupport_iff_ne_zero, zVec_pushforwardUlift]; rfl
  | X =>
    have ht' : (A.ulift.{0, u}).nodeType (upN.{u} ν) = .X := ht
    rw [A.hasSameSupport_X ht, (A.ulift.{0, u}).hasSameSupport_X ht', hasXSupport_iff_ne_zero,
      hasXSupport_iff_ne_zero, xVec_pushforwardUlift]; rfl
  | H =>
    have ht' : (A.ulift.{0, u}).nodeType (upN.{u} ν) = .H := ht
    rw [A.hasSameSupport_H ht, (A.ulift.{0, u}).hasSameSupport_H ht']

private theorem ulift_hasOppSupport_pushforward {A : ZXDiagram.{0} p q} (w : PauliOp A.Wire)
    (ν : A.Node) (e : A.Wire) :
    (A.ulift.{0, u}).hasOppSupport (upN.{u} ν) (pushforwardUlift.{u} w) (upW.{u} e) ↔
      A.hasOppSupport ν w e := by
  cases ht : A.nodeType ν with
  | Z =>
    have ht' : (A.ulift.{0, u}).nodeType (upN.{u} ν) = .Z := ht
    rw [A.hasOppSupport_Z ht, (A.ulift.{0, u}).hasOppSupport_Z ht', hasXSupport_iff_ne_zero,
      hasXSupport_iff_ne_zero, xVec_pushforwardUlift]; rfl
  | X =>
    have ht' : (A.ulift.{0, u}).nodeType (upN.{u} ν) = .X := ht
    rw [A.hasOppSupport_X ht, (A.ulift.{0, u}).hasOppSupport_X ht', hasZSupport_iff_ne_zero,
      hasZSupport_iff_ne_zero, zVec_pushforwardUlift]; rfl
  | H =>
    have ht' : (A.ulift.{0, u}).nodeType (upN.{u} ν) = .H := ht
    rw [A.hasOppSupport_H ht, (A.ulift.{0, u}).hasOppSupport_H ht']

theorem ulift_isPauliSemiweb_pushforward {A : ZXDiagram.{0} p q} {w : PauliOp A.Wire}
    (hsw : A.IsPauliSemiweb w) :
    (A.ulift.{0, u}).IsPauliSemiweb (pushforwardUlift.{u} w) := by
  rw [isPauliSemiweb_iff_conds, condH_iff, condAllOrNothing_iff] at hsw ⊢
  refine ⟨fun h w₁ w₂ hh hne hpair ↦ ?_, fun ν hsp ↦ ?_⟩
  · have hhA : A.IsHGate ((upN.{u}).symm h) :=
      (A.isHGate_iff _).mpr (((A.ulift.{0, u}).isHGate_iff h).mp hh)
    have hneA : (upW.{u}).symm w₁ ≠ (upW.{u}).symm w₂ := (upW.{u}).symm.injective.ne hne
    have hpairA : A.adjWires ((upN.{u}).symm h) = {(upW.{u}).symm w₁, (upW.{u}).symm w₂} := by
      ext e
      have hmem := Finset.ext_iff.mp hpair (upW.{u} e)
      rw [← (upN.{u}).apply_symm_apply h, ulift_adjWires] at hmem
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
        exists_eq_right, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rw [hmem]
      constructor
      · rintro (h1 | h2)
        · left; rw [← h1, Equiv.symm_apply_apply]
        · right; rw [← h2, Equiv.symm_apply_apply]
      · rintro (rfl | rfl) <;> simp
    have hH := hsw.1 ((upN.{u}).symm h) ((upW.{u}).symm w₁) ((upW.{u}).symm w₂) hhA hneA hpairA
    rw [xVec_pushforwardUlift, zVec_pushforwardUlift, zVec_pushforwardUlift, xVec_pushforwardUlift]
    exact hH
  · have hspA : A.IsSpider ((upN.{u}).symm ν) :=
      (A.isSpider_iff _).mpr (((A.ulift.{0, u}).isSpider_iff ν).mp hsp)
    rw [← (upN.{u}).apply_symm_apply ν, ulift_adjWires]
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, ulift_hasOppSupport_pushforward]
    exact hsw.2 ((upN.{u}).symm ν) hspA

theorem ulift_isPauliSemiweb_pullback {A : ZXDiagram.{0} p q}
    {w : PauliOp (A.ulift.{0, u}).Wire} (hsw : (A.ulift.{0, u}).IsPauliSemiweb w) :
    A.IsPauliSemiweb (pullbackUlift.{u} w) := by
  rw [isPauliSemiweb_iff_conds, condH_iff, condAllOrNothing_iff] at hsw ⊢
  refine ⟨fun h e₁ e₂ hh hne hpair ↦ ?_, fun ν hsp ↦ ?_⟩
  · have hh' : (A.ulift.{0, u}).IsHGate (upN.{u} h) :=
      ((A.ulift.{0, u}).isHGate_iff _).mpr ((A.isHGate_iff h).mp hh)
    have hpair' : (A.ulift.{0, u}).adjWires (upN.{u} h) = {upW.{u} e₁, upW.{u} e₂} := by
      rw [ulift_adjWires, hpair]; simp
    have hH := hsw.1 (upN.{u} h) (upW.{u} e₁) (upW.{u} e₂) hh' ((upW.{u}).injective.ne hne) hpair'
    simpa [xVec_pullbackUlift, zVec_pullbackUlift] using hH
  · have hopp : ∀ e, A.hasOppSupport ν (pullbackUlift.{u} w) e ↔
        (A.ulift.{0, u}).hasOppSupport (upN.{u} ν) w (upW.{u} e) := fun e ↦ by
      rcases (A.isSpider_iff ν).mp hsp with hZ | hX
      · have hZ' : (A.ulift.{0, u}).nodeType (upN.{u} ν) = .Z := hZ
        rw [A.hasOppSupport_Z hZ, (A.ulift.{0, u}).hasOppSupport_Z hZ', hasXSupport_iff_ne_zero,
          hasXSupport_iff_ne_zero, xVec_pullbackUlift]
      · have hX' : (A.ulift.{0, u}).nodeType (upN.{u} ν) = .X := hX
        rw [A.hasOppSupport_X hX, (A.ulift.{0, u}).hasOppSupport_X hX', hasZSupport_iff_ne_zero,
          hasZSupport_iff_ne_zero, zVec_pullbackUlift]
    have hsp' : (A.ulift.{0, u}).IsSpider (upN.{u} ν) :=
      ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff ν).mp hsp)
    have hAON := hsw.2 (upN.{u} ν) hsp'
    rw [ulift_adjWires] at hAON
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, ← hopp] at hAON
    exact hAON

theorem ulift_condParityAt_pushforward {A : ZXDiagram.{0} p q} (w : PauliOp A.Wire) (ν : A.Node) :
    (A.ulift.{0, u}).CondParityAt ⟨ν⟩ (pushforwardUlift.{u} w) ↔ A.CondParityAt ν w := by
  change (A.ulift.{0, u}).CondParityAt (upN.{u} ν) (pushforwardUlift.{u} w) ↔ A.CondParityAt ν w
  rw [condParityAt_iff, condParityAt_iff, ulift_adjWires]
  have hcard : (((A.adjWires ν).map (upW.{u}).toEmbedding).filter
      ((A.ulift.{0, u}).hasSameSupport (upN.{u} ν) (pushforwardUlift.{u} w))).card =
      ((A.adjWires ν).filter (A.hasSameSupport ν w)).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1; ext e
    simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding,
      ulift_hasSameSupport_pushforward]
  have hph : (A.ulift.{0, u}).phase (upN.{u} ν) = A.phase ν := rfl
  rw [hph, hcard]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ulift_hasOppSupport_pushforward]

theorem ulift_condParityAt_pullback {A : ZXDiagram.{0} p q}
    (w : PauliOp (A.ulift.{0, u}).Wire) (ν : A.Node) :
    A.CondParityAt ν (pullbackUlift.{u} w) ↔ (A.ulift.{0, u}).CondParityAt ⟨ν⟩ w := by
  have h1 : ∀ e, (pushforwardUlift.{u} (pullbackUlift.{u} w)).symplecticVec e =
      w.symplecticVec e := fun e ↦ by
    rw [symplecticVec_pushforwardUlift, symplecticVec_pullbackUlift]; rfl
  rw [← ulift_condParityAt_pushforward.{u} (pullbackUlift.{u} w) ν]
  exact (semiweb_defect_piDefect_congr h1).2.1 (upN.{u} ν)

theorem ulift_hasDefect_pushforward {A : ZXDiagram.{0} p q} {w : PauliOp A.Wire}
    (hsw : A.IsPauliSemiweb w) (ν : A.Node) :
    (A.ulift.{0, u}).HasDefect (pushforwardUlift.{u} w) ⟨ν⟩ ↔ A.HasDefect w ν := by
  change (A.ulift.{0, u}).HasDefect (pushforwardUlift.{u} w) (upN.{u} ν) ↔ A.HasDefect w ν
  have hsw' := ulift_isPauliSemiweb_pushforward.{u} hsw
  rcases A.isSpider_or_isHGate ν with hsp | hh
  · have hsp' : (A.ulift.{0, u}).IsSpider (upN.{u} ν) :=
      ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff ν).mp hsp)
    rw [hasDefect_iff_of_semiweb hsw' hsp', hasDefect_iff_of_semiweb hsw hsp]
    have hpar : (A.ulift.{0, u}).CondParityAt (upN.{u} ν) (pushforwardUlift.{u} w) ↔
        A.CondParityAt ν w := ulift_condParityAt_pushforward.{u} w ν
    rw [hpar, ulift_adjWires]
    have hph : (A.ulift.{0, u}).phase (upN.{u} ν) = A.phase ν := rfl
    rw [hph]
    simp only [Finset.map_nonempty, Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, ulift_hasOppSupport_pushforward]
  · have hh' : (A.ulift.{0, u}).IsHGate (upN.{u} ν) :=
      ((A.ulift.{0, u}).isHGate_iff _).mpr ((A.isHGate_iff ν).mp hh)
    simp [not_hasDefect_H_of_semiweb hsw' hh', not_hasDefect_H_of_semiweb hsw hh]

theorem ulift_hasPiDefect_pushforward {A : ZXDiagram.{0} p q} {w : PauliOp A.Wire}
    (hsw : A.IsPauliSemiweb w) {ν : A.Node} (hsp : A.IsSpider ν) :
    (A.ulift.{0, u}).HasPiDefect (pushforwardUlift.{u} w) ⟨ν⟩ ↔ A.HasPiDefect w ν := by
  change (A.ulift.{0, u}).HasPiDefect (pushforwardUlift.{u} w) (upN.{u} ν) ↔ A.HasPiDefect w ν
  have hsw' := ulift_isPauliSemiweb_pushforward.{u} hsw
  have hsp' : (A.ulift.{0, u}).IsSpider (upN.{u} ν) :=
    ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff ν).mp hsp)
  rw [hasPiDefect_iff_of_semiweb hsw' hsp', hasPiDefect_iff_of_semiweb hsw hsp]
  have hpar : (A.ulift.{0, u}).CondParityAt (upN.{u} ν) (pushforwardUlift.{u} w) ↔
      A.CondParityAt ν w := ulift_condParityAt_pushforward.{u} w ν
  rw [hpar, ulift_adjWires]
  have hph : (A.ulift.{0, u}).phase (upN.{u} ν) = A.phase ν := rfl
  rw [hph]
  simp only [Finset.map_nonempty, Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, ulift_hasOppSupport_pushforward]

theorem ulift_hasDefect_pullback {A : ZXDiagram.{0} p q}
    {w : PauliOp (A.ulift.{0, u}).Wire} (hsw : (A.ulift.{0, u}).IsPauliSemiweb w) (ν : A.Node) :
    A.HasDefect (pullbackUlift.{u} w) ν ↔ (A.ulift.{0, u}).HasDefect w ⟨ν⟩ := by
  have hsw' := ulift_isPauliSemiweb_pullback.{u} hsw
  have h1 : ∀ e, (pushforwardUlift.{u} (pullbackUlift.{u} w)).symplecticVec e =
      w.symplecticVec e := fun e ↦ by
    rw [symplecticVec_pushforwardUlift, symplecticVec_pullbackUlift]; rfl
  rw [← ulift_hasDefect_pushforward.{u} hsw' ν]
  exact (semiweb_defect_piDefect_congr h1).2.2.1 (upN.{u} ν)

theorem ulift_hasPiDefect_pullback {A : ZXDiagram.{0} p q}
    {w : PauliOp (A.ulift.{0, u}).Wire} (hsw : (A.ulift.{0, u}).IsPauliSemiweb w)
    {ν : A.Node} (hsp : A.IsSpider ν) :
    A.HasPiDefect (pullbackUlift.{u} w) ν ↔ (A.ulift.{0, u}).HasPiDefect w ⟨ν⟩ := by
  have hsw' := ulift_isPauliSemiweb_pullback.{u} hsw
  have hsp' : (A.ulift.{0, u}).IsSpider (upN.{u} ν) :=
    ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff ν).mp hsp)
  have h1 : ∀ e, (pushforwardUlift.{u} (pullbackUlift.{u} w)).symplecticVec e =
      w.symplecticVec e := fun e ↦ by
    rw [symplecticVec_pushforwardUlift, symplecticVec_pullbackUlift]; rfl
  rw [← ulift_hasPiDefect_pushforward.{u} hsw' hsp]
  exact (semiweb_defect_piDefect_congr h1).2.2.2 (upN.{u} ν) hsp'

/-! ### 2. Colour-polymorphic Pauli bit helpers and defect product lemmas -/

/-- The `col`-colour bit (`zVec` for `Z`, `xVec` for `X`) of a Pauli operator on a wire. -/
@[expose] def SpiderColor.sameBit (col : SpiderColor) {α : Type*} (w : PauliOp α) (e : α) :
    ZMod 2 :=
  match col with
  | .Z => w.zVec e
  | .X => w.xVec e

/-- The opposite-colour bit (`xVec` for `Z`, `zVec` for `X`) of a Pauli operator on a wire. -/
@[expose] def SpiderColor.oppBit (col : SpiderColor) {α : Type*} (w : PauliOp α) (e : α) :
    ZMod 2 :=
  match col with
  | .Z => w.xVec e
  | .X => w.zVec e

/-- Build a symplectic pair `(x, z)` from `(same, opp)` bits relative to colour `col`. -/
@[expose] def SpiderColor.mkSymp (col : SpiderColor) (same opp : ZMod 2) : ZMod 2 × ZMod 2 :=
  match col with
  | .Z => (opp, same)
  | .X => (same, opp)

/-- Indicator bit (`1` iff `φ` is an odd multiple of `π / 2`). -/
noncomputable def oddHalfPiBit (φ : ℝ) : ZMod 2 := by
  classical
  exact if IsOddHalfPiMultiple φ then 1 else 0

/-- `oddHalfPiBit φ = 1` when `φ` is an odd multiple of `π / 2`. -/
theorem oddHalfPiBit_of_isOddHalfPiMultiple {φ : ℝ} (h : IsOddHalfPiMultiple φ) :
    oddHalfPiBit φ = 1 := by
  classical simp [oddHalfPiBit, h]

/-- `oddHalfPiBit φ = 0` when `φ` is not an odd multiple of `π / 2`. -/
theorem oddHalfPiBit_of_not_isOddHalfPiMultiple {φ : ℝ} (h : ¬ IsOddHalfPiMultiple φ) :
    oddHalfPiBit φ = 0 := by
  classical simp [oddHalfPiBit, h]

/-- For Clifford phases `α, β`, `oddHalfPiBit` is additive mod 2. -/
theorem oddHalfPiBit_add {α β : ℝ} (hα : IsCliffordPhase α) (hβ : IsCliffordPhase β) :
    oddHalfPiBit (α + β) = oddHalfPiBit α + oddHalfPiBit β := by
  classical
  have hchar : ∀ k : ℤ, IsOddHalfPiMultiple ((k : ℝ) * (Real.pi / 2)) ↔ Odd k := fun k ↦ by
    rw [isOddHalfPiMultiple_iff]
    constructor
    · rintro ⟨m, hm⟩
      have hpi : Real.pi / 2 ≠ 0 := div_ne_zero Real.pi_ne_zero two_ne_zero
      have hr : (k : ℝ) = 2 * (m : ℝ) + 1 := mul_right_cancel₀ hpi hm
      have hi : k = 2 * m + 1 := by exact_mod_cast hr
      exact ⟨m, hi⟩
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_⟩; push_cast; ring
  rcases (isCliffordPhase_iff_exists α).mp hα with ⟨a, rfl⟩
  rcases (isCliffordPhase_iff_exists β).mp hβ with ⟨b, rfl⟩
  have hab : (a : ℝ) * (Real.pi / 2) + (b : ℝ) * (Real.pi / 2) =
      ((a + b : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; ring
  rw [oddHalfPiBit, oddHalfPiBit, oddHalfPiBit, hab, hchar (a + b), hchar a, hchar b]
  rcases Int.even_or_odd a with ⟨ka, rfl⟩ | ⟨ka, rfl⟩ <;>
    rcases Int.even_or_odd b with ⟨kb, rfl⟩ | ⟨kb, rfl⟩
  · have h1 : ¬ Odd (ka + ka) := by rintro ⟨m, hm⟩; omega
    have h2 : ¬ Odd (kb + kb) := by rintro ⟨m, hm⟩; omega
    have h3 : ¬ Odd (ka + ka + (kb + kb)) := by rintro ⟨m, hm⟩; omega
    simp [h1, h2, h3]
  · have h1 : ¬ Odd (ka + ka) := by rintro ⟨m, hm⟩; omega
    have h2 : Odd (2 * kb + 1) := ⟨kb, rfl⟩
    have h3 : Odd (ka + ka + (2 * kb + 1)) := ⟨ka + kb, by omega⟩
    simp [h1, h2, h3]
  · have h1 : Odd (2 * ka + 1) := ⟨ka, rfl⟩
    have h2 : ¬ Odd (kb + kb) := by rintro ⟨m, hm⟩; omega
    have h3 : Odd (2 * ka + 1 + (kb + kb)) := ⟨ka + kb, by omega⟩
    simp [h1, h2, h3]
  · have h1 : Odd (2 * ka + 1) := ⟨ka, rfl⟩
    have h2 : Odd (2 * kb + 1) := ⟨kb, rfl⟩
    have h3 : ¬ Odd (2 * ka + 1 + (2 * kb + 1)) := by rintro ⟨m, hm⟩; omega
    simp only [h1, h2, h3, ↓reduceIte]; decide

/-- If `D` has no defect at `ν` for both `w₁` and `w₂`, then `w₁ * w₂` has no defect at `ν`. -/
theorem hasDefect_mul_imp {D : ZXDiagram.{u} n m} {w₁ w₂ : PauliOp D.Wire} {ν : D.Node}
    (hdef : D.HasDefect (w₁ * w₂) ν) : D.HasDefect w₁ ν ∨ D.HasDefect w₂ ν := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rw [D.hasDefect_iff, not_not] at h1 h2
  rw [D.hasDefect_iff] at hdef
  apply hdef
  obtain ⟨σ₁, hσ₁, heq₁⟩ := (D.isNodeEigenstate_iff ν w₁).mp h1
  obtain ⟨σ₂, hσ₂, heq₂⟩ := (D.isNodeEigenstate_iff ν w₂).mp h2
  have hσ₁_ne : σ₁ ≠ 0 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hσ₂_ne : σ₂ ≠ 0 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hsymp : (D.restrictToNode ν (w₁ * w₂)).symplecticVec =
      (D.restrictToNode ν w₁ * D.restrictToNode ν w₂).symplecticVec := by
    funext e
    simp [PauliOp.symplecticVec_apply, restrictToNode_xVec, restrictToNode_zVec,
      PauliOp.xVec_mul, PauliOp.zVec_mul]
  obtain ⟨c, hc, hmat⟩ := toMatrix_eq_smul_of_symplecticVec_eq _ _ hsymp
  rw [PauliOp.toMatrix_mul] at hmat
  rw [D.isNodeEigenstate_iff_exists_ne_zero]
  refine ⟨c * (σ₁ * σ₂), mul_ne_zero hc (mul_ne_zero hσ₁_ne hσ₂_ne), ?_⟩
  rw [hmat, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, heq₂, Matrix.mulVec_smul, heq₁,
    smul_smul, smul_smul, mul_assoc, mul_comm σ₂ σ₁]

/-! ### 3. Local semiweb transfers for `(s2)`, `(cc)`, and `(π)` -/

/-- On `s2Lhs col α`, putting the `col`-colour Pauli on the unique wire gives a Pauli semiweb
with a `π`-defect at `false` (`col(α)`) and no defect at `true` (`col.flip(0)`). -/
theorem s2Lhs_flow_semiweb (col : SpiderColor) (α : ℝ) :
    ∃ w : PauliOp (s2Lhs col α).Wire,
      (s2Lhs col α).IsPauliSemiweb w ∧
      (s2Lhs col α).HasPiDefect w false ∧
      ¬ (s2Lhs col α).HasDefect w true := by
  let D := s2Lhs col α
  let νF : D.Node := false
  let νT : D.Node := true
  let e0 : D.Wire := ()
  let w : PauliOp D.Wire := PauliOp.ofLocalFactors 0 (fun _ ↦ col.mkSymp 1 0)
  have hadjF : D.adjWires νF = {e0} := by
    ext e; rw [D.mem_adjWires_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim (α := Unit) e e0, fun _ ↦ trivial⟩
  have hadjT : D.adjWires νT = {e0} := by
    ext e; rw [D.mem_adjWires_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim (α := Unit) e e0, fun _ ↦ trivial⟩
  have hF_opp : ¬ D.hasOppSupport νF w e0 := by
    cases col with
    | Z =>
      have ht : D.nodeType νF = .Z := rfl
      rw [D.hasOppSupport_Z ht, hasXSupport_iff_ne_zero]; simp [w, SpiderColor.mkSymp]
    | X =>
      have ht : D.nodeType νF = .X := rfl
      rw [D.hasOppSupport_X ht, hasZSupport_iff_ne_zero]; simp [w, SpiderColor.mkSymp]
  have hF_same : D.hasSameSupport νF w e0 := by
    cases col with
    | Z =>
      have ht : D.nodeType νF = .Z := rfl
      rw [D.hasSameSupport_Z ht, hasZSupport_iff_ne_zero]; simp [w, SpiderColor.mkSymp]
    | X =>
      have ht : D.nodeType νF = .X := rfl
      rw [D.hasSameSupport_X ht, hasXSupport_iff_ne_zero]; simp [w, SpiderColor.mkSymp]
  have hT_opp : D.hasOppSupport νT w e0 := by
    cases col with
    | Z =>
      have ht : D.nodeType νT = .X := rfl
      rw [D.hasOppSupport_X ht, hasZSupport_iff_ne_zero]; simp [w, SpiderColor.mkSymp]
    | X =>
      have ht : D.nodeType νT = .Z := rfl
      rw [D.hasOppSupport_Z ht, hasXSupport_iff_ne_zero]; simp [w, SpiderColor.mkSymp]
  have hT_same : ¬ D.hasSameSupport νT w e0 := by
    cases col with
    | Z =>
      have ht : D.nodeType νT = .X := rfl
      rw [D.hasSameSupport_X ht, hasXSupport_iff_ne_zero]; simp [w, SpiderColor.mkSymp]
    | X =>
      have ht : D.nodeType νT = .Z := rfl
      rw [D.hasSameSupport_Z ht, hasZSupport_iff_ne_zero]; simp [w, SpiderColor.mkSymp]
  have hsw : D.IsPauliSemiweb w := by
    rw [D.isPauliSemiweb_iff_conds, D.condH_iff, D.condAllOrNothing_iff]
    refine ⟨(fun h _ _ hh _ _ ↦ by
        have hh' := (D.isHGate_iff h).mp hh; cases h <;> cases col <;> cases hh'),
      fun ν _ ↦ ?_⟩
    cases ν with
    | false =>
      left; intro e he
      rw [hadjF, Finset.mem_singleton] at he; subst he; exact hF_opp
    | true =>
      right; intro e he
      rw [hadjT, Finset.mem_singleton] at he; subst he; exact hT_opp
  refine ⟨w, hsw, ?_, ?_⟩
  · have hspF : D.IsSpider νF :=
      (D.isSpider_iff νF).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    rw [D.hasPiDefect_iff_of_semiweb hsw hspF, D.condParityAt_iff]
    have hfilt : (D.adjWires νF).filter (D.hasSameSupport νF w) = {e0} := by
      rw [hadjF]; simp [hF_same]
    refine ⟨⟨e0, by rw [hadjF]; exact Finset.mem_singleton_self _⟩, ?_, .inr ?_⟩
    · intro ⟨h1, h2⟩
      have hcard : ((D.adjWires νF).filter (D.hasSameSupport νF w)).card = 1 := by
        rw [hfilt, Finset.card_singleton]
      have hno : ∀ e ∈ D.adjWires νF, ¬ D.hasOppSupport νF w e := fun e he ↦ by
        rw [hadjF, Finset.mem_singleton] at he; subst he; exact hF_opp
      have hev : Even 1 := by
        rw [← hcard]
        by_cases hodd : IsOddHalfPiMultiple (D.phase νF)
        · exact (h1 hodd).mpr hno
        · exact h2 hodd
      exact Nat.not_even_one hev
    · intro e he; rw [hadjF, Finset.mem_singleton] at he; subst he; exact hF_opp
  · have hspT : D.IsSpider νT :=
      (D.isSpider_iff νT).mpr (by cases col <;> [exact .inr rfl; exact .inl rfl])
    rw [D.hasDefect_iff_of_semiweb hsw hspT, D.condParityAt_iff]
    have hphT : D.phase νT = 0 := rfl
    have hclT : IsCliffordPhase (D.phase νT) := hphT ▸ isCliffordPhase_zero
    have hnotOdd : ¬ IsOddHalfPiMultiple (D.phase νT) :=
      fun h ↦ not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨hphT ▸ isPiMultiple_zero, h⟩
    have hfilt : (D.adjWires νT).filter (D.hasSameSupport νT w) = ∅ := by
      rw [hadjT]; simp [hT_same]
    rintro ⟨_, hpar | ⟨_, hnc⟩⟩
    · apply hpar
      exact ⟨fun h ↦ (hnotOdd h).elim, fun _ ↦ by rw [hfilt, Finset.card_empty]; exact Even.zero⟩
    · exact hnc hclT

private theorem cc_adjWires_spider (col : SpiderColor) (p q : ℕ) (α : ℝ) :
    let A := hSurroundedSpiderDiagram col p q α
    let νC : A.Node := .inl ()
    A.adjWires νC =
      Finset.univ.map (⟨fun b ↦ (true, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ :
        Fin p ⊕ Fin q ↪ A.Wire) := by
  intro A νC
  ext w; rw [A.mem_adjWires_iff, Finset.mem_map]
  rcases w with ⟨t, b⟩
  cases t with
  | false =>
    exact ⟨fun h ↦ (Bool.false_ne_true h).elim,
      fun ⟨_, _, h⟩ ↦ (Bool.false_ne_true (Prod.mk.inj h).1.symm).elim⟩
  | true => exact ⟨fun _ ↦ ⟨b, Finset.mem_univ _, rfl⟩, fun _ ↦ rfl⟩

private theorem cc_adjWires_H (col : SpiderColor) (p q : ℕ) (α : ℝ) (b : Fin p ⊕ Fin q) :
    let A := hSurroundedSpiderDiagram col p q α
    let νH : A.Node := .inr b
    let wF : A.Wire := (false, b)
    let wT : A.Wire := (true, b)
    A.adjWires νH = {wF, wT} := by
  intro A νH wF wT
  ext w; rw [A.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
  exact hSurroundedSpiderDiagram_adj_H col p q α b w

/-- All wires of `spiderDiagram col p q α` are adjacent to its unique spider `()`. -/
theorem spiderDiagram_adjWires (col : SpiderColor) (p q : ℕ) (α : ℝ) :
    (spiderDiagram col p q α).adjWires () = Finset.univ := by
  let B := spiderDiagram col p q α
  let νB : B.Node := ()
  change B.adjWires νB = Finset.univ
  ext w; rw [B.mem_adjWires_iff]
  exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ trivial⟩

/-- Local semiweb transfer for `(cc)` (both directions): a semiweb on `hSurroundedSpiderDiagram`
corresponds 1:1 with a semiweb on `spiderDiagram col.flip` having the exact same boundary
colouring and identical defect/`π`-defect status at the central spider. -/
theorem cc_semiweb_lr (col : SpiderColor) (p q : ℕ) (α : ℝ)
    {w₁ : PauliOp (hSurroundedSpiderDiagram col p q α).Wire}
    (hsw₁ : (hSurroundedSpiderDiagram col p q α).IsPauliSemiweb w₁) :
    ∃ w₂ : PauliOp (spiderDiagram col.flip p q α).Wire,
      (spiderDiagram col.flip p q α).IsPauliSemiweb w₂ ∧
      (spiderDiagram col.flip p q α).boundarySymplectic w₂ =
        (hSurroundedSpiderDiagram col p q α).boundarySymplectic w₁ ∧
      ((spiderDiagram col.flip p q α).HasDefect w₂ () ↔
        (hSurroundedSpiderDiagram col p q α).HasDefect w₁ (.inl ())) ∧
      ((spiderDiagram col.flip p q α).HasPiDefect w₂ () ↔
        (hSurroundedSpiderDiagram col p q α).HasPiDefect w₁ (.inl ())) := by
  let A := hSurroundedSpiderDiagram col p q α
  let B := spiderDiagram col.flip p q α
  let νA : A.Node := .inl ()
  let νB : B.Node := ()
  let embF : B.Wire ↪ A.Wire := ⟨fun b ↦ (false, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let embT : B.Wire ↪ A.Wire := ⟨fun b ↦ (true, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hadjA : A.adjWires νA = Finset.univ.map embT := cc_adjWires_spider col p q α
  have hH : ∀ b : B.Wire,
      w₁.xVec (embF b) = w₁.zVec (embT b) ∧ w₁.zVec (embF b) = w₁.xVec (embT b) := by
    intro b
    let νH : A.Node := .inr b
    have hHcond := ((A.isPauliSemiweb_iff_conds w₁).mp hsw₁).1
    have hh : A.IsHGate νH := (A.isHGate_iff νH).mpr rfl
    exact (A.condH_iff w₁).mp hHcond νH (embF b) (embT b) hh
      (fun h ↦ Bool.false_ne_true (Prod.mk.inj h).1) (cc_adjWires_H col p q α b)
  let w₂ : PauliOp B.Wire := PauliOp.ofLocalFactors 0 (fun b ↦ w₁.symplecticVec (embF b))
  have hw₂_symp : ∀ b : B.Wire, w₂.symplecticVec b = w₁.symplecticVec (embF b) :=
    fun b ↦ congrFun (PauliOp.symplecticVec_ofLocalFactors 0 _) b
  have hw₂_x : ∀ b : B.Wire, w₂.xVec b = w₁.zVec (embT b) := fun b ↦ by
    rw [xVec_eq_fst, hw₂_symp, ← xVec_eq_fst]; exact (hH b).1
  have hw₂_z : ∀ b : B.Wire, w₂.zVec b = w₁.xVec (embT b) := fun b ↦ by
    rw [zVec_eq_snd, hw₂_symp, ← zVec_eq_snd]; exact (hH b).2
  have hsame : ∀ b : B.Wire,
      B.hasSameSupport νB w₂ b ↔ A.hasSameSupport νA w₁ (embT b) := fun b ↦ by
    cases col with
    | Z =>
      have hB : B.nodeType νB = .X := rfl
      have hA : A.nodeType νA = .Z := rfl
      rw [B.hasSameSupport_X hB, A.hasSameSupport_Z hA, hasXSupport_iff_ne_zero,
        hasZSupport_iff_ne_zero, hw₂_x]
    | X =>
      have hB : B.nodeType νB = .Z := rfl
      have hA : A.nodeType νA = .X := rfl
      rw [B.hasSameSupport_Z hB, A.hasSameSupport_X hA, hasXSupport_iff_ne_zero,
        hasZSupport_iff_ne_zero, hw₂_z]
  have hopp : ∀ b : B.Wire,
      B.hasOppSupport νB w₂ b ↔ A.hasOppSupport νA w₁ (embT b) := fun b ↦ by
    cases col with
    | Z =>
      have hB : B.nodeType νB = .X := rfl
      have hA : A.nodeType νA = .Z := rfl
      rw [B.hasOppSupport_X hB, A.hasOppSupport_Z hA, hasXSupport_iff_ne_zero,
        hasZSupport_iff_ne_zero, hw₂_z]
    | X =>
      have hB : B.nodeType νB = .Z := rfl
      have hA : A.nodeType νA = .X := rfl
      rw [B.hasOppSupport_Z hB, A.hasOppSupport_X hA, hasXSupport_iff_ne_zero,
        hasZSupport_iff_ne_zero, hw₂_x]
  have hspA : A.IsSpider νA :=
    (A.isSpider_iff νA).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hspB : B.IsSpider νB :=
    (B.isSpider_iff νB).mpr (by cases col <;> [exact .inr rfl; exact .inl rfl])
  have hsw₂ : B.IsPauliSemiweb w₂ := by
    rw [B.isPauliSemiweb_iff_conds, B.condH_iff, B.condAllOrNothing_iff]
    refine ⟨(fun h _ _ hh _ _ ↦ by
        have hh' := (B.isHGate_iff h).mp hh; cases col <;> cases hh'),
      fun ν _ ↦ ?_⟩
    have hAON := (A.condAllOrNothing_iff w₁).mp ((A.isPauliSemiweb_iff_conds w₁).mp hsw₁).2
      νA hspA
    rw [hadjA] at hAON
    simp only [Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, ← hopp] at hAON
    have hν : ν = νB := Subsingleton.elim (α := Unit) ν νB
    subst hν
    rw [spiderDiagram_adjWires]
    simpa using hAON
  have hnoOpp_iff : (∀ e ∈ B.adjWires νB, ¬ B.hasOppSupport νB w₂ e) ↔
      (∀ e ∈ A.adjWires νA, ¬ A.hasOppSupport νA w₁ e) := by
    rw [spiderDiagram_adjWires, hadjA]
    simp only [Finset.mem_univ, true_implies, Finset.mem_map, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, hopp]
  have hfullOpp_iff : (∀ e ∈ B.adjWires νB, B.hasOppSupport νB w₂ e) ↔
      (∀ e ∈ A.adjWires νA, A.hasOppSupport νA w₁ e) := by
    rw [spiderDiagram_adjWires, hadjA]
    simp only [Finset.mem_univ, true_implies, Finset.mem_map, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, hopp]
  have hpar : B.CondParityAt νB w₂ ↔ A.CondParityAt νA w₁ := by
    rw [B.condParityAt_iff, A.condParityAt_iff, hnoOpp_iff]
    have hphB : B.phase νB = α := rfl
    have hphA : A.phase νA = α := rfl
    have hcard : ((B.adjWires νB).filter (B.hasSameSupport νB w₂)).card =
        ((A.adjWires νA).filter (A.hasSameSupport νA w₁)).card := by
      rw [spiderDiagram_adjWires, hadjA, Finset.filter_map, Finset.card_map]
      congr 1; ext b; simp [hsame]
    rw [hphB, hphA, hcard]
  have hne_iff : (B.adjWires νB).Nonempty ↔ (A.adjWires νA).Nonempty := by
    rw [spiderDiagram_adjWires, hadjA, Finset.map_nonempty]
  have hbd : B.boundarySymplectic w₂ = A.boundarySymplectic w₁ := by
    funext s; cases s with
    | inl i => rw [B.boundarySymplectic_inl, A.boundarySymplectic_inl]; exact hw₂_symp (.inl i)
    | inr j => rw [B.boundarySymplectic_inr, A.boundarySymplectic_inr]; exact hw₂_symp (.inr j)
  refine ⟨w₂, hsw₂, hbd, ?_, ?_⟩
  · change B.HasDefect w₂ νB ↔ A.HasDefect w₁ νA
    rw [B.hasDefect_iff_of_semiweb hsw₂ hspB, A.hasDefect_iff_of_semiweb hsw₁ hspA,
      hne_iff, hpar, hfullOpp_iff]
    rfl
  · change B.HasPiDefect w₂ νB ↔ A.HasPiDefect w₁ νA
    rw [B.hasPiDefect_iff_of_semiweb hsw₂ hspB, A.hasPiDefect_iff_of_semiweb hsw₁ hspA,
      hne_iff, hpar, hnoOpp_iff]
    rfl

/-- Right-to-left local semiweb transfer for `(cc)`. -/
theorem cc_semiweb_rl (col : SpiderColor) (p q : ℕ) (α : ℝ)
    {w₂ : PauliOp (spiderDiagram col.flip p q α).Wire}
    (hsw₂ : (spiderDiagram col.flip p q α).IsPauliSemiweb w₂) :
    ∃ w₁ : PauliOp (hSurroundedSpiderDiagram col p q α).Wire,
      (hSurroundedSpiderDiagram col p q α).IsPauliSemiweb w₁ ∧
      (hSurroundedSpiderDiagram col p q α).boundarySymplectic w₁ =
        (spiderDiagram col.flip p q α).boundarySymplectic w₂ ∧
      ((hSurroundedSpiderDiagram col p q α).HasDefect w₁ (.inl ()) ↔
        (spiderDiagram col.flip p q α).HasDefect w₂ ()) ∧
      ((hSurroundedSpiderDiagram col p q α).HasPiDefect w₁ (.inl ()) ↔
        (spiderDiagram col.flip p q α).HasPiDefect w₂ ()) ∧
      (∀ b : Fin p ⊕ Fin q, ¬ (hSurroundedSpiderDiagram col p q α).HasDefect w₁ (.inr b)) := by
  let A := hSurroundedSpiderDiagram col p q α
  let B := spiderDiagram col.flip p q α
  let νA : A.Node := .inl ()
  let νB : B.Node := ()
  let embF : B.Wire ↪ A.Wire := ⟨fun b ↦ (false, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let embT : B.Wire ↪ A.Wire := ⟨fun b ↦ (true, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hadjA : A.adjWires νA = Finset.univ.map embT := cc_adjWires_spider col p q α
  let w₁ : PauliOp A.Wire := PauliOp.ofLocalFactors 0 fun tb ↦
    match tb with
    | (false, b) => w₂.symplecticVec b
    | (true, b) => (w₂.zVec b, w₂.xVec b)
  have hw₁_F : ∀ b : B.Wire, w₁.symplecticVec (embF b) = w₂.symplecticVec b :=
    fun b ↦ congrFun (PauliOp.symplecticVec_ofLocalFactors 0 _) (embF b)
  have hw₁_T : ∀ b : B.Wire, w₁.symplecticVec (embT b) = (w₂.zVec b, w₂.xVec b) :=
    fun b ↦ congrFun (PauliOp.symplecticVec_ofLocalFactors 0 _) (embT b)
  have hw₁_Fx : ∀ b : B.Wire, w₁.xVec (embF b) = w₂.xVec b := fun b ↦ by
    rw [xVec_eq_fst, hw₁_F, ← xVec_eq_fst]
  have hw₁_Fz : ∀ b : B.Wire, w₁.zVec (embF b) = w₂.zVec b := fun b ↦ by
    rw [zVec_eq_snd, hw₁_F, ← zVec_eq_snd]
  have hw₁_Tx : ∀ b : B.Wire, w₁.xVec (embT b) = w₂.zVec b := fun b ↦ by
    rw [xVec_eq_fst, hw₁_T]
  have hw₁_Tz : ∀ b : B.Wire, w₁.zVec (embT b) = w₂.xVec b := fun b ↦ by
    rw [zVec_eq_snd, hw₁_T]
  have hopp : ∀ b : B.Wire,
      A.hasOppSupport νA w₁ (embT b) ↔ B.hasOppSupport νB w₂ b := fun b ↦ by
    cases col with
    | Z =>
      have hA : A.nodeType νA = .Z := rfl
      have hB : B.nodeType νB = .X := rfl
      rw [A.hasOppSupport_Z hA, B.hasOppSupport_X hB, hasXSupport_iff_ne_zero,
        hasZSupport_iff_ne_zero, hw₁_Tx]
    | X =>
      have hA : A.nodeType νA = .X := rfl
      have hB : B.nodeType νB = .Z := rfl
      rw [A.hasOppSupport_X hA, B.hasOppSupport_Z hB, hasXSupport_iff_ne_zero,
        hasZSupport_iff_ne_zero, hw₁_Tz]
  have hspB : B.IsSpider νB :=
    (B.isSpider_iff νB).mpr (by cases col <;> [exact .inr rfl; exact .inl rfl])
  have hsw₁ : A.IsPauliSemiweb w₁ := by
    rw [A.isPauliSemiweb_iff_conds, A.condH_iff, A.condAllOrNothing_iff]
    refine ⟨fun h e₁ e₂ hh hne hpair ↦ ?_, fun ν hsp ↦ ?_⟩
    · cases h with
      | inl _ =>
        have hh' := (A.isHGate_iff _).mp hh; cases col <;> cases hh'
      | inr b =>
        let νH : A.Node := .inr b
        have hp : A.adjWires νH = {embF b, embT b} := cc_adjWires_H col p q α b
        have heq : ({e₁, e₂} : Finset A.Wire) = {embF b, embT b} := hpair.symm.trans hp
        have hm1 : e₁ ∈ ({embF b, embT b} : Finset A.Wire) := by rw [← heq]; simp
        have hm2 : e₂ ∈ ({embF b, embT b} : Finset A.Wire) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
        · exact (hne rfl).elim
        · exact ⟨(hw₁_Fx b).trans (hw₁_Tz b).symm, (hw₁_Fz b).trans (hw₁_Tx b).symm⟩
        · exact ⟨(hw₁_Tx b).trans (hw₁_Fz b).symm, (hw₁_Tz b).trans (hw₁_Fx b).symm⟩
        · exact (hne rfl).elim
    · cases ν with
      | inr _ =>
        rcases (A.isSpider_iff _).mp hsp with h | h <;> cases h
      | inl u =>
        have hu : u = () := Subsingleton.elim u ()
        subst hu
        have hAON := (B.condAllOrNothing_iff w₂).mp ((B.isPauliSemiweb_iff_conds w₂).mp hsw₂).2
          νB hspB
        rw [spiderDiagram_adjWires] at hAON
        change (∀ e ∈ A.adjWires νA, ¬ A.hasOppSupport νA w₁ e) ∨
          (∀ e ∈ A.adjWires νA, A.hasOppSupport νA w₁ e)
        rw [hadjA]
        simp only [Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index,
          forall_apply_eq_imp_iff, hopp]
        simpa using hAON
  obtain ⟨w₂', hsw₂', hbd', hdef', hpi'⟩ := cc_semiweb_lr col p q α hsw₁
  have hbd12 : A.boundarySymplectic w₁ = B.boundarySymplectic w₂ := by
    funext s; cases s with
    | inl i => rw [A.boundarySymplectic_inl, B.boundarySymplectic_inl]; exact hw₁_F (.inl i)
    | inr j => rw [A.boundarySymplectic_inr, B.boundarySymplectic_inr]; exact hw₁_F (.inr j)
  have hw2_eq : ∀ b : B.Wire, w₂'.symplecticVec b = w₂.symplecticVec b := fun b ↦ by
    cases b with
    | inl i =>
      have h := congrFun (hbd'.trans hbd12) (.inl i)
      rwa [B.boundarySymplectic_inl, B.boundarySymplectic_inl] at h
    | inr j =>
      have h := congrFun (hbd'.trans hbd12) (.inr j)
      rwa [B.boundarySymplectic_inr, B.boundarySymplectic_inr] at h
  have hcongr := semiweb_defect_piDefect_congr hw2_eq
  exact ⟨w₁, hsw₁, hbd12, hdef'.symm.trans (hcongr.2.2.1 νB),
    hpi'.symm.trans (hcongr.2.2.2 νB hspB),
    fun b ↦ A.not_hasDefect_H_of_semiweb hsw₁ ((A.isHGate_iff (.inr b : A.Node)).mpr rfl)⟩

/-- A 2-legged `π`-spider has no defect under a semiweb `w` iff its two wires carry identical
symplectic vectors. -/
private theorem twoLeg_pi_noDefect_iff {D : ZXDiagram.{u} n m} {ν : D.Node}
    (hsp : D.IsSpider ν) (hph : D.phase ν = Real.pi)
    {e₁ e₂ : D.Wire} (hne : e₁ ≠ e₂) (hpair : D.adjWires ν = {e₁, e₂})
    {w : PauliOp D.Wire} (hsw : D.IsPauliSemiweb w) :
    ¬ D.HasDefect w ν ↔ w.symplecticVec e₁ = w.symplecticVec e₂ := by
  have hcl : IsCliffordPhase (D.phase ν) := hph ▸ (isCliffordPhase_iff _).mpr (.inl isPiMultiple_pi)
  have hnotOdd : ¬ IsOddHalfPiMultiple (D.phase ν) :=
    fun h ↦ not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨hph ▸ isPiMultiple_pi, h⟩
  rw [D.hasDefect_iff_of_semiweb hsw hsp, D.condParityAt_iff]
  have hneW : (D.adjWires ν).Nonempty := ⟨e₁, by rw [hpair]; simp⟩
  have hAON := (D.condAllOrNothing_iff w).mp ((D.isPauliSemiweb_iff_conds w).mp hsw).2 ν hsp
  have hadd_zero : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := fun a b ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
  have hsupp_eq : ∀ a b : ZMod 2, ((a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ b ≠ 0)) → a = b := by
    intro a b h
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp_all
  rcases (D.isSpider_iff ν).mp hsp with hZ | hX
  · have hx_eq : w.xVec e₁ = w.xVec e₂ := by
      apply hsupp_eq
      rcases hAON with hno | hfull
      · left
        have h1 := hno e₁ (by rw [hpair]; simp); have h2 := hno e₂ (by rw [hpair]; simp)
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, not_not] at h1 h2
        exact ⟨h1, h2⟩
      · right
        have h1 := hfull e₁ (by rw [hpair]; simp); have h2 := hfull e₂ (by rw [hpair]; simp)
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero] at h1 h2
        exact ⟨h1, h2⟩
    have hev : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
        w.zVec e₁ = w.zVec e₂ := by
      have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
          (D.adjWires ν).filter (fun e ↦ w.zVec e ≠ 0) := by
        ext e; simp [D.hasSameSupport_Z hZ, hasZSupport_iff_ne_zero]
      rw [hf, card_filter_ne_zero_even_iff, hpair, Finset.sum_pair hne, hadd_zero]
    simp only [hcl, not_true_eq_false, and_false, or_false, hneW, true_and, not_not, hnotOdd,
      false_implies, not_false_eq_true, true_implies, true_and, hev, Prod.ext_iff,
      PauliOp.symplecticVec_apply, hx_eq, true_and]
  · have hz_eq : w.zVec e₁ = w.zVec e₂ := by
      apply hsupp_eq
      rcases hAON with hno | hfull
      · left
        have h1 := hno e₁ (by rw [hpair]; simp); have h2 := hno e₂ (by rw [hpair]; simp)
        rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, not_not] at h1 h2
        exact ⟨h1, h2⟩
      · right
        have h1 := hfull e₁ (by rw [hpair]; simp); have h2 := hfull e₂ (by rw [hpair]; simp)
        rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero] at h1 h2
        exact ⟨h1, h2⟩
    have hev : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
        w.xVec e₁ = w.xVec e₂ := by
      have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
          (D.adjWires ν).filter (fun e ↦ w.xVec e ≠ 0) := by
        ext e; simp [D.hasSameSupport_X hX, hasXSupport_iff_ne_zero]
      rw [hf, card_filter_ne_zero_even_iff, hpair, Finset.sum_pair hne, hadd_zero]
    simp only [hcl, not_true_eq_false, and_false, or_false, hneW, true_and, not_not, hnotOdd,
      false_implies, not_false_eq_true, true_implies, true_and, hev, Prod.ext_iff,
      PauliOp.symplecticVec_apply, hz_eq, and_true]

/-- Local semiweb transfer for `(π)` left-to-right. -/
theorem piComm_semiweb_lr (col : SpiderColor) (p q : ℕ) (b₀ : Fin p ⊕ Fin q) (α : ℝ)
    {w₁ : PauliOp (piCommLhs col p q b₀ α).Wire}
    (hsw₁ : (piCommLhs col p q b₀ α).IsPauliSemiweb w₁)
    (hnoT : ¬ (piCommLhs col p q b₀ α).HasDefect w₁ true) :
    ∃ w₂ : PauliOp (piCommRhs col p q b₀ α).Wire,
      (piCommRhs col p q b₀ α).IsPauliSemiweb w₂ ∧
      (piCommRhs col p q b₀ α).boundarySymplectic w₂ =
        (piCommLhs col p q b₀ α).boundarySymplectic w₁ ∧
      ((piCommRhs col p q b₀ α).HasDefect w₂ (.inl ()) ↔
        (piCommLhs col p q b₀ α).HasDefect w₁ false) ∧
      ((piCommRhs col p q b₀ α).HasPiDefect w₂ (.inl ()) ↔
        (piCommLhs col p q b₀ α).HasPiDefect w₁ false) ∧
      (∀ b : {b : Fin p ⊕ Fin q // b ≠ b₀},
        ¬ (piCommRhs col p q b₀ α).HasDefect w₂ (.inr b)) := by
  let A := piCommLhs col p q b₀ α
  let B := piCommRhs col p q b₀ α
  let νLF : A.Node := false
  let νLT : A.Node := true
  let νRC : B.Node := .inl ()
  have hLpair : A.adjWires νLT = {(none : A.Wire), (some b₀ : A.Wire)} := by
    let w0 : A.Wire := none; let w1 : A.Wire := some b₀
    change A.adjWires νLT = {w0, w1}
    ext w; rw [A.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | none => exact ⟨fun _ ↦ .inl rfl, fun _ ↦ trivial⟩
    | some b =>
      change (b = b₀) ↔ some b = none ∨ some b = some b₀
      exact ⟨fun h ↦ .inr (congrArg some h), fun h ↦ h.elim (fun h ↦ by cases h) Option.some.inj⟩
  have hspLT : A.IsSpider νLT :=
    (A.isSpider_iff νLT).mpr (by cases col <;> [exact .inr rfl; exact .inl rfl])
  have hnone_eq : w₁.symplecticVec (none : A.Wire) = w₁.symplecticVec (some b₀ : A.Wire) :=
    (twoLeg_pi_noDefect_iff hspLT rfl (by intro h; cases h) hLpair hsw₁).mp hnoT
  let w₂ : PauliOp B.Wire := PauliOp.ofLocalFactors 0 fun e ↦
    match e with
    | .inl b => w₁.symplecticVec (some b)
    | .inr b => w₁.symplecticVec (some b.1)
  have hw₂_inl : ∀ b : Fin p ⊕ Fin q, w₂.symplecticVec (.inl b) = w₁.symplecticVec (some b) :=
    fun b ↦ congrFun (PauliOp.symplecticVec_ofLocalFactors 0 _) (Sum.inl b : B.Wire)
  have hw₂_inr : ∀ b : {b : Fin p ⊕ Fin q // b ≠ b₀},
      w₂.symplecticVec (.inr b) = w₁.symplecticVec (some b.1) :=
    fun b ↦ congrFun (PauliOp.symplecticVec_ofLocalFactors 0 _) (Sum.inr b : B.Wire)
  let eL : (Fin p ⊕ Fin q) ≃ A.adjWires νLF :=
    { toFun := fun b ↦ if h : b = b₀ then ⟨none, (A.mem_adjWires_iff _ _).mpr trivial⟩
        else ⟨some b, (A.mem_adjWires_iff _ _).mpr h⟩
      invFun := fun w ↦ match w with | ⟨none, _⟩ => b₀ | ⟨some b, _⟩ => b
      left_inv := fun b ↦ by by_cases h : b = b₀ <;> simp [h]
      right_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | none => simp
        | some b =>
          have hb : b ≠ b₀ := (A.mem_adjWires_iff _ _).mp hw
          simp [hb] }
  let eR : (Fin p ⊕ Fin q) ≃ B.adjWires νRC :=
    { toFun := fun b ↦ if h : b = b₀ then ⟨.inl b₀, (B.mem_adjWires_iff _ _).mpr rfl⟩
        else ⟨.inr ⟨b, h⟩, (B.mem_adjWires_iff _ _).mpr trivial⟩
      invFun := fun w ↦ match w with | ⟨.inl b, _⟩ => b | ⟨.inr b, _⟩ => b.1
      left_inv := fun b ↦ by by_cases h : b = b₀ <;> simp [h]
      right_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | inl b =>
          have hb : b = b₀ := (B.mem_adjWires_iff _ _).mp hw
          subst hb; simp
        | inr b => simp [b.2] }
  have hsymp_eq : ∀ b : Fin p ⊕ Fin q,
      w₂.symplecticVec (eR b).1 = w₁.symplecticVec (eL b).1 := fun b ↦ by
    dsimp only [eR, eL, Equiv.coe_fn_mk]
    split_ifs with h
    · subst h; rw [hw₂_inl, hnone_eq]
    · rw [hw₂_inr]
  have hx_eq : ∀ b : Fin p ⊕ Fin q, w₂.xVec (eR b).1 = w₁.xVec (eL b).1 := fun b ↦ by
    simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (hsymp_eq b)
  have hz_eq : ∀ b : Fin p ⊕ Fin q, w₂.zVec (eR b).1 = w₁.zVec (eL b).1 := fun b ↦ by
    simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (hsymp_eq b)
  have hsame : ∀ b : Fin p ⊕ Fin q,
      B.hasSameSupport νRC w₂ (eR b).1 ↔ A.hasSameSupport νLF w₁ (eL b).1 := fun b ↦ by
    cases col with
    | Z =>
      have hB : B.nodeType νRC = .Z := rfl; have hA : A.nodeType νLF = .Z := rfl
      rw [B.hasSameSupport_Z hB, A.hasSameSupport_Z hA, hasZSupport_iff_ne_zero,
        hasZSupport_iff_ne_zero, hz_eq]
    | X =>
      have hB : B.nodeType νRC = .X := rfl; have hA : A.nodeType νLF = .X := rfl
      rw [B.hasSameSupport_X hB, A.hasSameSupport_X hA, hasXSupport_iff_ne_zero,
        hasXSupport_iff_ne_zero, hx_eq]
  have hopp : ∀ b : Fin p ⊕ Fin q,
      B.hasOppSupport νRC w₂ (eR b).1 ↔ A.hasOppSupport νLF w₁ (eL b).1 := fun b ↦ by
    cases col with
    | Z =>
      have hB : B.nodeType νRC = .Z := rfl; have hA : A.nodeType νLF = .Z := rfl
      rw [B.hasOppSupport_Z hB, A.hasOppSupport_Z hA, hasXSupport_iff_ne_zero,
        hasXSupport_iff_ne_zero, hx_eq]
    | X =>
      have hB : B.nodeType νRC = .X := rfl; have hA : A.nodeType νLF = .X := rfl
      rw [B.hasOppSupport_X hB, A.hasOppSupport_X hA, hasZSupport_iff_ne_zero,
        hasZSupport_iff_ne_zero, hz_eq]
  have hRpair : ∀ b : {b : Fin p ⊕ Fin q // b ≠ b₀},
      B.adjWires (.inr b) = {(.inl b.1 : B.Wire), (.inr b : B.Wire)} := by
    intro b
    let νb : B.Node := .inr b
    let w0 : B.Wire := .inl b.1; let w1 : B.Wire := .inr b
    change B.adjWires νb = {w0, w1}
    ext w; rw [B.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | inl b' =>
      change (b' = b.1) ↔ Sum.inl b' = Sum.inl b.1 ∨ Sum.inl b' = Sum.inr b
      exact ⟨fun h ↦ .inl (congrArg Sum.inl h),
        fun h ↦ h.elim Sum.inl.inj (fun h ↦ (Sum.inl_ne_inr h).elim)⟩
    | inr b' =>
      change (b' = b) ↔ Sum.inr b' = Sum.inl b.1 ∨ Sum.inr b' = Sum.inr b
      exact ⟨fun h ↦ .inr (congrArg Sum.inr h),
        fun h ↦ h.elim (fun h ↦ (Sum.inr_ne_inl h).elim) Sum.inr.inj⟩
  have hspLF : A.IsSpider νLF :=
    (A.isSpider_iff νLF).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hspRC : B.IsSpider νRC :=
    (B.isSpider_iff νRC).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hsw₂ : B.IsPauliSemiweb w₂ := by
    rw [B.isPauliSemiweb_iff_conds, B.condH_iff, B.condAllOrNothing_iff]
    refine ⟨(fun h _ _ hh _ _ ↦ by
        have hh' := (B.isHGate_iff h).mp hh; cases h <;> cases col <;> cases hh'),
      fun ν _ ↦ ?_⟩
    cases ν with
    | inl u =>
      have hu : u = () := Subsingleton.elim u ()
      subst hu
      have hAON := (A.condAllOrNothing_iff w₁).mp ((A.isPauliSemiweb_iff_conds w₁).mp hsw₁).2
        νLF hspLF
      change (∀ e ∈ B.adjWires νRC, ¬ B.hasOppSupport νRC w₂ e) ∨
        (∀ e ∈ B.adjWires νRC, B.hasOppSupport νRC w₂ e)
      rcases hAON with hno | hfull
      · left; intro e he
        have he' := (eR.apply_symm_apply ⟨e, he⟩)
        have h1 := (hopp (eR.symm ⟨e, he⟩)).mp
        rw [congrArg Subtype.val he'] at h1
        exact fun h ↦ hno (eL (eR.symm ⟨e, he⟩)).1 (eL (eR.symm ⟨e, he⟩)).2 (h1 h)
      · right; intro e he
        have he' := (eR.apply_symm_apply ⟨e, he⟩)
        have h1 := (hopp (eR.symm ⟨e, he⟩)).mpr (hfull (eL (eR.symm ⟨e, he⟩)).1
          (eL (eR.symm ⟨e, he⟩)).2)
        rwa [congrArg Subtype.val he'] at h1
    | inr b =>
      let νb : B.Node := .inr b
      let w0 : B.Wire := .inl b.1; let w1 : B.Wire := .inr b
      change (∀ e ∈ B.adjWires νb, ¬ B.hasOppSupport νb w₂ e) ∨
        (∀ e ∈ B.adjWires νb, B.hasOppSupport νb w₂ e)
      have hp : B.adjWires νb = {w0, w1} := hRpair b
      rw [hp]
      have hEq : w₂.symplecticVec w0 = w₂.symplecticVec w1 := by
        exact (hw₂_inl b.1).trans (hw₂_inr b).symm
      have hEqx : w₂.xVec w0 = w₂.xVec w1 := by rw [xVec_eq_fst, xVec_eq_fst, hEq]
      have hEqz : w₂.zVec w0 = w₂.zVec w1 := by rw [zVec_eq_snd, zVec_eq_snd, hEq]
      by_cases h : B.hasOppSupport νb w₂ w0
      · right; intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact h
        · cases col with
          | Z =>
            have ht : B.nodeType νb = .X := rfl
            rw [B.hasOppSupport_X ht, hasZSupport_iff_ne_zero] at h ⊢
            rwa [← hEqz]
          | X =>
            have ht : B.nodeType νb = .Z := rfl
            rw [B.hasOppSupport_Z ht, hasXSupport_iff_ne_zero] at h ⊢
            rwa [← hEqx]
      · left; intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact h
        · cases col with
          | Z =>
            have ht : B.nodeType νb = .X := rfl
            rw [B.hasOppSupport_X ht, hasZSupport_iff_ne_zero] at h ⊢
            rwa [← hEqz]
          | X =>
            have ht : B.nodeType νb = .Z := rfl
            rw [B.hasOppSupport_Z ht, hasXSupport_iff_ne_zero] at h ⊢
            rwa [← hEqx]
  have hpar : B.CondParityAt νRC w₂ ↔ A.CondParityAt νLF w₁ := by
    rw [B.condParityAt_iff, A.condParityAt_iff]
    have hphR : B.phase νRC = -α := rfl
    have hphL : A.phase νLF = α := rfl
    have hcard : ((B.adjWires νRC).filter (B.hasSameSupport νRC w₂)).card =
        ((A.adjWires νLF).filter (A.hasSameSupport νLF w₁)).card := by
      refine Finset.card_bij (fun e he ↦ (eL (eR.symm ⟨e, (Finset.mem_filter.mp he).1⟩)).1)
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_) (fun e he ↦ ?_)
      · refine Finset.mem_filter.mpr ⟨(eL _).2, (hsame _).mp ?_⟩
        have he' := congrArg Subtype.val (eR.apply_symm_apply ⟨e, (Finset.mem_filter.mp he).1⟩)
        rw [he']; exact (Finset.mem_filter.mp he).2
      · have h1 := eL.injective (Subtype.ext hEq)
        have h2 := eR.symm.injective h1
        exact congrArg Subtype.val h2
      · refine ⟨(eR (eL.symm ⟨e, (Finset.mem_filter.mp he).1⟩)).1, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨(eR _).2, (hsame _).mpr ?_⟩
          have he' := congrArg Subtype.val (eL.apply_symm_apply ⟨e, (Finset.mem_filter.mp he).1⟩)
          rw [he']; exact (Finset.mem_filter.mp he).2
        · simp
    have hnoOpp : (∀ e ∈ B.adjWires νRC, ¬ B.hasOppSupport νRC w₂ e) ↔
        (∀ e ∈ A.adjWires νLF, ¬ A.hasOppSupport νLF w₁ e) := by
      constructor
      · intro h e he hop
        have h' := (hopp (eL.symm ⟨e, he⟩)).mpr
        rw [congrArg Subtype.val (eL.apply_symm_apply ⟨e, he⟩)] at h'
        exact h (eR (eL.symm ⟨e, he⟩)).1 (eR _).2 (h' hop)
      · intro h e he hop
        have h' := (hopp (eR.symm ⟨e, he⟩)).mp
        rw [congrArg Subtype.val (eR.apply_symm_apply ⟨e, he⟩)] at h'
        exact h (eL (eR.symm ⟨e, he⟩)).1 (eL _).2 (h' hop)
    rw [hphR, hphL, isOddHalfPiMultiple_neg_iff, hcard, hnoOpp]
  have hfullOpp : (∀ e ∈ B.adjWires νRC, B.hasOppSupport νRC w₂ e) ↔
      (∀ e ∈ A.adjWires νLF, A.hasOppSupport νLF w₁ e) := by
    constructor
    · intro h e he
      have h' := (hopp (eL.symm ⟨e, he⟩)).mp (h (eR (eL.symm ⟨e, he⟩)).1 (eR _).2)
      rwa [congrArg Subtype.val (eL.apply_symm_apply ⟨e, he⟩)] at h'
    · intro h e he
      have h' := (hopp (eR.symm ⟨e, he⟩)).mpr (h (eL (eR.symm ⟨e, he⟩)).1 (eL _).2)
      rwa [congrArg Subtype.val (eR.apply_symm_apply ⟨e, he⟩)] at h'
  have hnoOpp : (∀ e ∈ B.adjWires νRC, ¬ B.hasOppSupport νRC w₂ e) ↔
      (∀ e ∈ A.adjWires νLF, ¬ A.hasOppSupport νLF w₁ e) := by
    constructor
    · intro h e he hop
      have h' := (hopp (eL.symm ⟨e, he⟩)).mpr
      rw [congrArg Subtype.val (eL.apply_symm_apply ⟨e, he⟩)] at h'
      exact h (eR (eL.symm ⟨e, he⟩)).1 (eR _).2 (h' hop)
    · intro h e he hop
      have h' := (hopp (eR.symm ⟨e, he⟩)).mp
      rw [congrArg Subtype.val (eR.apply_symm_apply ⟨e, he⟩)] at h'
      exact h (eL (eR.symm ⟨e, he⟩)).1 (eL _).2 (h' hop)
  have hneB : (B.adjWires νRC).Nonempty := ⟨(eR b₀).1, (eR b₀).2⟩
  have hneA : (A.adjWires νLF).Nonempty := ⟨(eL b₀).1, (eL b₀).2⟩
  have hphR : B.phase νRC = -α := rfl
  have hphL : A.phase νLF = α := rfl
  refine ⟨w₂, hsw₂, ?_, ?_, ?_, fun b ↦ ?_⟩
  · funext s; cases s with
    | inl i => rw [B.boundarySymplectic_inl, A.boundarySymplectic_inl]; exact hw₂_inl (.inl i)
    | inr j => rw [B.boundarySymplectic_inr, A.boundarySymplectic_inr]; exact hw₂_inl (.inr j)
  · rw [B.hasDefect_iff_of_semiweb hsw₂ hspRC, A.hasDefect_iff_of_semiweb hsw₁ hspLF,
      hpar, hfullOpp, hphR, hphL, isCliffordPhase_neg_iff]
    simp [hneB, hneA]
  · rw [B.hasPiDefect_iff_of_semiweb hsw₂ hspRC, A.hasPiDefect_iff_of_semiweb hsw₁ hspLF,
      hpar, hnoOpp, hphR, hphL, isCliffordPhase_neg_iff]
    simp [hneB, hneA]
  · have hspb : B.IsSpider (.inr b : B.Node) :=
      (B.isSpider_iff _).mpr (by cases col <;> [exact .inr rfl; exact .inl rfl])
    exact (twoLeg_pi_noDefect_iff hspb rfl (fun h ↦ Sum.inl_ne_inr h) (hRpair b) hsw₂).mpr
      (by rw [hw₂_inl, hw₂_inr])

/-- Local semiweb transfer for `(π)` right-to-left. -/
theorem piComm_semiweb_rl (col : SpiderColor) (p q : ℕ) (b₀ : Fin p ⊕ Fin q) (α : ℝ)
    {w₂ : PauliOp (piCommRhs col p q b₀ α).Wire}
    (hsw₂ : (piCommRhs col p q b₀ α).IsPauliSemiweb w₂)
    (hnoR : ∀ b : {b : Fin p ⊕ Fin q // b ≠ b₀},
      ¬ (piCommRhs col p q b₀ α).HasDefect w₂ (.inr b)) :
    ∃ w₁ : PauliOp (piCommLhs col p q b₀ α).Wire,
      (piCommLhs col p q b₀ α).IsPauliSemiweb w₁ ∧
      (piCommLhs col p q b₀ α).boundarySymplectic w₁ =
        (piCommRhs col p q b₀ α).boundarySymplectic w₂ ∧
      ((piCommLhs col p q b₀ α).HasDefect w₁ false ↔
        (piCommRhs col p q b₀ α).HasDefect w₂ (.inl ())) ∧
      ((piCommLhs col p q b₀ α).HasPiDefect w₁ false ↔
        (piCommRhs col p q b₀ α).HasPiDefect w₂ (.inl ())) ∧
      ¬ (piCommLhs col p q b₀ α).HasDefect w₁ true := by
  let A := piCommLhs col p q b₀ α
  let B := piCommRhs col p q b₀ α
  let νLF : A.Node := false
  let νLT : A.Node := true
  let νRC : B.Node := .inl ()
  have hRpair : ∀ b : {b : Fin p ⊕ Fin q // b ≠ b₀},
      B.adjWires (.inr b) = {(.inl b.1 : B.Wire), (.inr b : B.Wire)} := by
    intro b
    let νb : B.Node := .inr b
    let w0 : B.Wire := .inl b.1; let w1 : B.Wire := .inr b
    change B.adjWires νb = {w0, w1}
    ext w; rw [B.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | inl b' =>
      change (b' = b.1) ↔ Sum.inl b' = Sum.inl b.1 ∨ Sum.inl b' = Sum.inr b
      exact ⟨fun h ↦ .inl (congrArg Sum.inl h),
        fun h ↦ h.elim Sum.inl.inj (fun h ↦ (Sum.inl_ne_inr h).elim)⟩
    | inr b' =>
      change (b' = b) ↔ Sum.inr b' = Sum.inl b.1 ∨ Sum.inr b' = Sum.inr b
      exact ⟨fun h ↦ .inr (congrArg Sum.inr h),
        fun h ↦ h.elim (fun h ↦ (Sum.inr_ne_inl h).elim) Sum.inr.inj⟩
  have hR_eq : ∀ b : {b : Fin p ⊕ Fin q // b ≠ b₀},
      w₂.symplecticVec (.inl b.1) = w₂.symplecticVec (.inr b) := fun b ↦ by
    have hspb : B.IsSpider (.inr b : B.Node) :=
      (B.isSpider_iff _).mpr (by cases col <;> [exact .inr rfl; exact .inl rfl])
    exact (twoLeg_pi_noDefect_iff hspb rfl (fun h ↦ Sum.inl_ne_inr h) (hRpair b) hsw₂).mp (hnoR b)
  let w₁ : PauliOp A.Wire := PauliOp.ofLocalFactors 0 fun e ↦
    match e with
    | none => w₂.symplecticVec (.inl b₀)
    | some b => w₂.symplecticVec (.inl b)
  have hw₁_none : w₁.symplecticVec (none : A.Wire) = w₂.symplecticVec (.inl b₀) :=
    congrFun (PauliOp.symplecticVec_ofLocalFactors 0 _) none
  have hw₁_some : ∀ b : Fin p ⊕ Fin q, w₁.symplecticVec (some b) = w₂.symplecticVec (.inl b) :=
    fun b ↦ congrFun (PauliOp.symplecticVec_ofLocalFactors 0 _) (some b)
  have hLpair : A.adjWires νLT = {(none : A.Wire), (some b₀ : A.Wire)} := by
    let w0 : A.Wire := none; let w1 : A.Wire := some b₀
    change A.adjWires νLT = {w0, w1}
    ext w; rw [A.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | none => exact ⟨fun _ ↦ .inl rfl, fun _ ↦ trivial⟩
    | some b =>
      change (b = b₀) ↔ some b = none ∨ some b = some b₀
      exact ⟨fun h ↦ .inr (congrArg some h), fun h ↦ h.elim (fun h ↦ by cases h) Option.some.inj⟩
  let eL : (Fin p ⊕ Fin q) ≃ A.adjWires νLF :=
    { toFun := fun b ↦ if h : b = b₀ then ⟨none, (A.mem_adjWires_iff _ _).mpr trivial⟩
        else ⟨some b, (A.mem_adjWires_iff _ _).mpr h⟩
      invFun := fun w ↦ match w with | ⟨none, _⟩ => b₀ | ⟨some b, _⟩ => b
      left_inv := fun b ↦ by by_cases h : b = b₀ <;> simp [h]
      right_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | none => simp
        | some b =>
          have hb : b ≠ b₀ := (A.mem_adjWires_iff _ _).mp hw
          simp [hb] }
  let eR : (Fin p ⊕ Fin q) ≃ B.adjWires νRC :=
    { toFun := fun b ↦ if h : b = b₀ then ⟨.inl b₀, (B.mem_adjWires_iff _ _).mpr rfl⟩
        else ⟨.inr ⟨b, h⟩, (B.mem_adjWires_iff _ _).mpr trivial⟩
      invFun := fun w ↦ match w with | ⟨.inl b, _⟩ => b | ⟨.inr b, _⟩ => b.1
      left_inv := fun b ↦ by by_cases h : b = b₀ <;> simp [h]
      right_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | inl b =>
          have hb : b = b₀ := (B.mem_adjWires_iff _ _).mp hw
          subst hb; simp
        | inr b => simp [b.2] }
  have hsymp_eq : ∀ b : Fin p ⊕ Fin q,
      w₁.symplecticVec (eL b).1 = w₂.symplecticVec (eR b).1 := fun b ↦ by
    dsimp only [eL, eR, Equiv.coe_fn_mk]
    split_ifs with h
    · subst h; rw [hw₁_none]
    · rw [hw₁_some, hR_eq ⟨b, h⟩]
  have hx_eq : ∀ b : Fin p ⊕ Fin q, w₁.xVec (eL b).1 = w₂.xVec (eR b).1 := fun b ↦ by
    simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (hsymp_eq b)
  have hz_eq : ∀ b : Fin p ⊕ Fin q, w₁.zVec (eL b).1 = w₂.zVec (eR b).1 := fun b ↦ by
    simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (hsymp_eq b)
  have hopp : ∀ b : Fin p ⊕ Fin q,
      A.hasOppSupport νLF w₁ (eL b).1 ↔ B.hasOppSupport νRC w₂ (eR b).1 := fun b ↦ by
    cases col with
    | Z =>
      have hA : A.nodeType νLF = .Z := rfl; have hB : B.nodeType νRC = .Z := rfl
      rw [A.hasOppSupport_Z hA, B.hasOppSupport_Z hB, hasXSupport_iff_ne_zero,
        hasXSupport_iff_ne_zero, hx_eq]
    | X =>
      have hA : A.nodeType νLF = .X := rfl; have hB : B.nodeType νRC = .X := rfl
      rw [A.hasOppSupport_X hA, B.hasOppSupport_X hB, hasZSupport_iff_ne_zero,
        hasZSupport_iff_ne_zero, hz_eq]
  have hspRC : B.IsSpider νRC :=
    (B.isSpider_iff νRC).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hspLT : A.IsSpider νLT :=
    (A.isSpider_iff νLT).mpr (by cases col <;> [exact .inr rfl; exact .inl rfl])
  have hsw₁ : A.IsPauliSemiweb w₁ := by
    rw [A.isPauliSemiweb_iff_conds, A.condH_iff, A.condAllOrNothing_iff]
    refine ⟨(fun h _ _ hh _ _ ↦ by
        have hh' := (A.isHGate_iff h).mp hh; cases h <;> cases col <;> cases hh'),
      fun ν _ ↦ ?_⟩
    cases ν with
    | false =>
      have hAON := (B.condAllOrNothing_iff w₂).mp ((B.isPauliSemiweb_iff_conds w₂).mp hsw₂).2
        νRC hspRC
      change (∀ e ∈ A.adjWires νLF, ¬ A.hasOppSupport νLF w₁ e) ∨
        (∀ e ∈ A.adjWires νLF, A.hasOppSupport νLF w₁ e)
      rcases hAON with hno | hfull
      · left; intro e he
        have h' := (hopp (eL.symm ⟨e, he⟩)).mp
        rw [congrArg Subtype.val (eL.apply_symm_apply ⟨e, he⟩)] at h'
        exact fun h ↦ hno (eR (eL.symm ⟨e, he⟩)).1 (eR _).2 (h' h)
      · right; intro e he
        have h' := (hopp (eL.symm ⟨e, he⟩)).mpr (hfull (eR (eL.symm ⟨e, he⟩)).1 (eR _).2)
        rwa [congrArg Subtype.val (eL.apply_symm_apply ⟨e, he⟩)] at h'
    | true =>
      let w0 : A.Wire := none; let w1 : A.Wire := some b₀
      change (∀ e ∈ A.adjWires νLT, ¬ A.hasOppSupport νLT w₁ e) ∨
        (∀ e ∈ A.adjWires νLT, A.hasOppSupport νLT w₁ e)
      have hp : A.adjWires νLT = {w0, w1} := hLpair
      rw [hp]
      have hEq : w₁.symplecticVec w0 = w₁.symplecticVec w1 := by
        exact hw₁_none.trans (hw₁_some b₀).symm
      have hEqx : w₁.xVec w0 = w₁.xVec w1 := by rw [xVec_eq_fst, xVec_eq_fst, hEq]
      have hEqz : w₁.zVec w0 = w₁.zVec w1 := by rw [zVec_eq_snd, zVec_eq_snd, hEq]
      by_cases h : A.hasOppSupport νLT w₁ w0
      · right; intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact h
        · cases col with
          | Z =>
            have ht : A.nodeType νLT = .X := rfl
            rw [A.hasOppSupport_X ht, hasZSupport_iff_ne_zero] at h ⊢
            rwa [← hEqz]
          | X =>
            have ht : A.nodeType νLT = .Z := rfl
            rw [A.hasOppSupport_Z ht, hasXSupport_iff_ne_zero] at h ⊢
            rwa [← hEqx]
      · left; intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact h
        · cases col with
          | Z =>
            have ht : A.nodeType νLT = .X := rfl
            rw [A.hasOppSupport_X ht, hasZSupport_iff_ne_zero] at h ⊢
            rwa [← hEqz]
          | X =>
            have ht : A.nodeType νLT = .Z := rfl
            rw [A.hasOppSupport_Z ht, hasXSupport_iff_ne_zero] at h ⊢
            rwa [← hEqx]
  have hnoT : ¬ A.HasDefect w₁ νLT :=
    (twoLeg_pi_noDefect_iff hspLT rfl (by intro h; cases h) hLpair hsw₁).mpr
      (by rw [hw₁_none, hw₁_some])
  obtain ⟨w₂', hsw₂', hbd', hdef', hpi', hno'⟩ := piComm_semiweb_lr col p q b₀ α hsw₁ hnoT
  have hbd12 : A.boundarySymplectic w₁ = B.boundarySymplectic w₂ := by
    funext s; cases s with
    | inl i => rw [A.boundarySymplectic_inl, B.boundarySymplectic_inl]; exact hw₁_some (.inl i)
    | inr j => rw [A.boundarySymplectic_inr, B.boundarySymplectic_inr]; exact hw₁_some (.inr j)
  have hw2_eq : ∀ e : B.Wire, w₂'.symplecticVec e = w₂.symplecticVec e := fun e ↦ by
    cases e with
    | inl b =>
      cases b with
      | inl i =>
        have h := congrFun (hbd'.trans hbd12) (.inl i)
        rwa [B.boundarySymplectic_inl, B.boundarySymplectic_inl] at h
      | inr j =>
        have h := congrFun (hbd'.trans hbd12) (.inr j)
        rwa [B.boundarySymplectic_inr, B.boundarySymplectic_inr] at h
    | inr b =>
      have hspb : B.IsSpider (.inr b : B.Node) :=
        (B.isSpider_iff _).mpr (by cases col <;> [exact .inr rfl; exact .inl rfl])
      have hEq' : w₂'.symplecticVec (.inl b.1) = w₂'.symplecticVec (.inr b) :=
        (twoLeg_pi_noDefect_iff hspb rfl (fun h ↦ Sum.inl_ne_inr h) (hRpair b) hsw₂').mp (hno' b)
      rw [← hEq', ← hR_eq b]
      cases h : b.1 with
      | inl i =>
        have hb := congrFun (hbd'.trans hbd12) (.inl i)
        rwa [B.boundarySymplectic_inl, B.boundarySymplectic_inl] at hb
      | inr j =>
        have hb := congrFun (hbd'.trans hbd12) (.inr j)
        rwa [B.boundarySymplectic_inr, B.boundarySymplectic_inr] at hb
  have hcongr := semiweb_defect_piDefect_congr hw2_eq
  exact ⟨w₁, hsw₁, hbd12, hdef'.symm.trans (hcongr.2.2.1 νRC),
    hpi'.symm.trans (hcongr.2.2.2 νRC hspRC), hnoT⟩

end ZXDiagram

end Papers.arxiv_2603_09580
